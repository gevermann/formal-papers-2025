module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.DivisorConjectures
public import PaperLib.NumberTheory.Divisor.WigertBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.ModEq

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Primorial

/-!
# Arithmetic Progressions and Divisor-Covering Difference Sets

This module formalizes the elementary divisor-covering constructions, arithmetic-progression
splitting reductions, two-progression generalized arithmetic progression combination, Chinese
Remainder Theorem primorial characterization, explicit Wigert divisor bound, and divisor-embedding
counting lower bounds of Chris Umans and Siki Wang, `arXiv:2511.10851` (Section 3 and Section 6),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.hasDivisorProperty_Icc_one`,
  `Papers.arxiv_2511_10851.card_Icc_half_succ`,
  `Papers.arxiv_2511_10851.hasDivisorProperty_Icc_half_succ`: full-interval and upper-half
  interval `{⌊n / 2⌋ + 1, ..., n}` (`⌈n / 2⌉` elements) instances of `HasDivisorProperty n`.
* `Papers.arxiv_2511_10851.partitionBlockProds`,
  `Papers.arxiv_2511_10851.hasDivisorProperty_partitionBlockProds`,
  `Papers.arxiv_2511_10851.divisorConjecture_one_sub_add_pos`: residue-class block products and
  unconditional proof of `DivisorConjecture (1 - β + ε) β` for all `0 ≤ β ≤ 1` and `ε > 0`.
* `Papers.arxiv_2511_10851.arithProg_fixed_n_four_counterexample`,
  `Papers.arxiv_2511_10851.arithProgSplitLeft`,
  `Papers.arxiv_2511_10851.arithProgSplitRight`,
  `Papers.arxiv_2511_10851.arithProg_split_strong_pair`,
  `Papers.arxiv_2511_10851.strongDivisorConjecture_add_eps_of_arithProg`,
  `Papers.arxiv_2511_10851.strongDivisorConjecture_half`: fixed-`n = 4` positivity/magnitude
  counterexample, shifted 1D arithmetic-progression splitting into `Nat.GeneralizedAP` pairs,
  repaired `(α + ε, β + ε)` reduction, and unconditional `StrongDivisorConjecture α (1 / 2)`
  for all `α > 0`.
* `Papers.arxiv_2511_10851.combine_two_arithProg_int`,
  `Papers.arxiv_2511_10851.combineArithProgGAP`,
  `Papers.arxiv_2511_10851.combineArithProgGAP_spec`: two-dimensional generalized arithmetic
  progression combining two arithmetic progressions while preserving multiples.
* `Papers.arxiv_2511_10851.crtIdempotent`,
  `Papers.arxiv_2511_10851.arithProg_prime_divisors_iff_crt`: Chinese Remainder Theorem
  idempotents and necessary-and-sufficient primorial factorization congruence for covering all
  primes `p ≤ n` by an arithmetic progression of length `ℓ`.
* `Papers.arxiv_2511_10851.wigertThreshold`,
  `Papers.arxiv_2511_10851.wigertGlobalConst`,
  `Papers.arxiv_2511_10851.card_divisors_le_exp_four_fifths_log_div_log_log`,
  `Papers.arxiv_2511_10851.card_divisors_le_exp_global`: explicit Wigert-type upper bounds on
  `x.divisors.card`.
* `Papers.arxiv_2511_10851.ap_divisor_embedding_counterexample_ell_two`,
  `Papers.arxiv_2511_10851.ap_divisor_embedding_card_le`,
  `Papers.arxiv_2511_10851.ap_divisor_embedding_lower_bound`: small-`ℓ = 2` counterexample,
  exact finite double-counting inequality, and sharp `ℓ ≥ ⌈20 * log (log M)⌉₊` lower bound forcing
  `M ^ (1 / 10) ≤ ℓ'` or `M ^ (log (log M)) ≤ M'`.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Elementary divisor-covering sets and `(1 - β + o(1), β)` construction (Section 3, lines
    126–137): `hasDivisorProperty_Icc_one`, `card_Icc_half_succ`,
    `hasDivisorProperty_Icc_half_succ`, `partitionBlockProds`, `partitionBlockProds_def`,
    `hasDivisorProperty_partitionBlockProds`, `divisorConjecture_one_sub_add_pos`.
  * Proposition 3.4 and `β = 1 / 2` specialization (`\label{prop:arith-prog-version}`, lines
    153–161): `arithProg_fixed_n_four_counterexample`, `arithProgSplitLeft`,
    `arithProgSplitLeft_def`, `arithProgSplitRight`, `arithProgSplitRight_def`,
    `arithProg_split_strong_pair`, `strongDivisorConjecture_add_eps_of_arithProg`,
    `strongDivisorConjecture_half`.
  * Lemma 6.1 two-progression combination (Section 6, lines 543–550):
    `combine_two_arithProg_int`, `combineArithProgGAP`, `combineArithProgGAP_def`,
    `combineArithProgGAP_spec`.
  * Lemma 6.2 primorial CRT characterization (`\label{lem:prime_char}`, lines 555–576):
    `crtIdempotent`, `crtIdempotent_def`, `arithProg_prime_divisors_iff_crt`.
  * Lemma 6.3 divisor-embedding counting lower bound and Wigert divisor bound (Section 6, lines
    584–594): `wigertThreshold`, `wigertThreshold_def`, `wigertGlobalConst`,
    `wigertGlobalConst_def`, `card_divisors_le_exp_four_fifths_log_div_log_log`,
    `card_divisors_le_exp_global`, `ap_divisor_embedding_counterexample_ell_two`,
    `ap_divisor_embedding_card_le`, `ap_divisor_embedding_lower_bound`.

## Formalization notes

* Proposition 3.4 (`\label{prop:arith-prog-version}`, lines 153–160 of `arXiv:2511.10851`)
  writes `T = {i * c : 0 ≤ i ≤ n ^ β}` (`0 ∈ T`, outside `ℤ⁺`), uses `⌈n ^ β⌉` without absorbing
  the `1 + ⌈n ^ β⌉ ^ 2 ≤ O(n ^ (2 * β))` shift factor into an `α + ε` / `β + ε` exponent slack, and
  omits positive shifting of `S, T ⊆ ℤ⁺`: at fixed `n = 4`, `β = 1 / 2`, and `exp(4 ^ α) = 4`,
  `arithProg_fixed_n_four_counterexample` shows no subsets `S, T ⊆ ℤ⁺ ∩ [1, 4]` can have `S - T`
  cover multiples of `4`. Shifting `S` and `T` into `ℤ⁺` (`arithProg_split_strong_pair`) establishes
  `StrongDivisorConjecture (α + ε) (β + ε)` for every `ε > 0`
  (`strongDivisorConjecture_add_eps_of_arithProg`) and `StrongDivisorConjecture α (1 / 2)` with
  zero `ε` loss on `β = 1 / 2` along square degrees `n = k ^ 2` (`strongDivisorConjecture_half`).
* Lemma 6.3 (Section 6, lines 584–594 of `arXiv:2511.10851`) omits the lower-bound regime
  `ℓ = Ω(log log M)` needed for `2 * log₂ M'` in the counting exponent to be absorbed by
  `ℓ * log₂ M`: at `ℓ = 2`, `ap_divisor_embedding_counterexample_ell_two` embeds every pair in
  `[1, M]` into a positive 2-term arithmetic progression in `[1, 4 * M]` (`ℓ' = 2 < M ^ c` and
  `M' = 4 * M < M ^ (log log M)`). Under `ℓ ≥ ⌈20 * log (log M)⌉₊` (matching the paper's intended
  application `ℓ = n ^ (1 - 2 * β)`), `ap_divisor_embedding_lower_bound` proves the sharp
  disjunction `M ^ (1 / 10) ≤ ℓ' ∨ M ^ (log (log M)) ≤ M'`.
-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib

open scoped BigOperators

/-! ### Elementary Divisor-Covering Sets and Unconditional `(1 - β + ε, β)`-Divisor Conjecture -/

section ElementaryDivisorCovering

/-- The full integer interval `{1, ..., n}` satisfies `HasDivisorProperty n`. -/
theorem hasDivisorProperty_Icc_one (n : ℕ) :
    HasDivisorProperty n (((Finset.Icc 1 n : Finset ℕ) : Set ℕ).image (Nat.cast : ℕ → ℤ)) :=
  hasDivisorProperty_iff.mpr
    ⟨by rintro _ ⟨a, ha, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at ha; omega,
     fun i hi₁ hi₂ ↦ ⟨(i : ℤ), ⟨i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩), rfl⟩,
       dvd_rfl⟩⟩

/-- The upper-half interval `{⌊n / 2⌋ + 1, ..., n}` has cardinality `n - n / 2` (`= ⌈n / 2⌉`). -/
theorem card_Icc_half_succ (n : ℕ) : (Finset.Icc (n / 2 + 1) n).card = n - n / 2 := by
  rw [Nat.card_Icc]; omega

/-- The upper-half interval `{⌊n / 2⌋ + 1, ..., n}` satisfies `HasDivisorProperty n`:
multiplying any `i ∈ {1, ..., n}` by `2 ^ ⌊log₂ (n / i)⌋` lands in `{⌊n / 2⌋ + 1, ..., n}`. -/
theorem hasDivisorProperty_Icc_half_succ (n : ℕ) :
    HasDivisorProperty n
      (((Finset.Icc (n / 2 + 1) n : Finset ℕ) : Set ℕ).image (Nat.cast : ℕ → ℤ)) := by
  rw [hasDivisorProperty_iff]
  refine ⟨by rintro _ ⟨a, ha, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at ha; omega,
    fun i hi₁ hi₂ ↦ ?_⟩
  let k : ℕ := Nat.log 2 (n / i)
  have hmul_le : i * 2 ^ k ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hi₁).mp (Nat.pow_log_le_self 2 (Nat.div_pos hi₂ hi₁).ne')
  have hgt_half : n < 2 * (i * 2 ^ k) := by
    have hlt := (Nat.div_lt_iff_lt_mul hi₁).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / i))
    calc n < 2 ^ (k + 1) * i := hlt
      _ = 2 * (i * 2 ^ k) := by rw [pow_succ]; ring
  exact ⟨((i * 2 ^ k : ℕ) : ℤ), ⟨i * 2 ^ k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)),
    rfl⟩, Int.ofNat_dvd.mpr (dvd_mul_right i (2 ^ k))⟩

/-- Partition of `{1, ..., n}` into `m` residue classes modulo `m`, returning the finite set of
block products `∏_{i ∈ [1, n], (i - 1) % m = j} i` for `0 ≤ j < m`. -/
def partitionBlockProds (n m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun j ↦
    ∏ i ∈ (Finset.Icc 1 n).filter (fun i ↦ (i - 1) % m = j), i

/-- Unfolding identity for `partitionBlockProds`. -/
theorem partitionBlockProds_def (n m : ℕ) :
    partitionBlockProds n m =
      (Finset.range m).image fun j ↦
        ∏ i ∈ (Finset.Icc 1 n).filter (fun i ↦ (i - 1) % m = j), i := by
  rfl

private lemma card_filter_residue_block_le {n m j : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 n).filter (fun i ↦ (i - 1) % m = j)).card ≤ (n + m - 1) / m := by
  let B := (Finset.Icc 1 n).filter (fun i ↦ (i - 1) % m = j)
  have hsub : B.image (fun i ↦ (i - 1) / m) ⊆ Finset.range ((n + m - 1) / m) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1 with ⟨hi₁, hi₂⟩
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hm]
    have := Nat.div_add_mod (n + m - 1) m
    have := Nat.mod_lt (n + m - 1) hm
    have : m * ((n + m - 1) / m) = ((n + m - 1) / m) * m := mul_comm _ _
    omega
  have hinj : Set.InjOn (fun i ↦ (i - 1) / m) (B : Set ℕ) := by
    intro x hx y hy hxy
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hx) with ⟨hx_icc, hxm⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hy) with ⟨hy_icc, hym⟩
    have hx₁ := (Finset.mem_Icc.mp hx_icc).1; have hy₁ := (Finset.mem_Icc.mp hy_icc).1
    have hx_eq := Nat.div_add_mod (x - 1) m; have hy_eq := Nat.div_add_mod (y - 1) m
    dsimp at hxy; rw [hxy, hxm, ← hym] at hx_eq; omega
  calc B.card = (B.image (fun i ↦ (i - 1) / m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((n + m - 1) / m)).card := Finset.card_le_card hsub
    _ = (n + m - 1) / m := Finset.card_range _

/-- Cardinality, magnitude, and `n`-divisor property of `partitionBlockProds n m` for `1 ≤ m`. -/
theorem hasDivisorProperty_partitionBlockProds {n m : ℕ} (hm : 1 ≤ m) :
    (partitionBlockProds n m).card ≤ m ∧
      (∀ a ∈ partitionBlockProds n m, 1 ≤ a ∧ a ≤ (max n 1) ^ ((n + m - 1) / m)) ∧
      HasDivisorProperty n (((partitionBlockProds n m : Set ℕ).image (Nat.cast : ℕ → ℤ))) := by
  refine ⟨Finset.card_image_le.trans (by simp), ?_, hasDivisorProperty_iff.mpr ⟨?_, ?_⟩⟩
  · rintro _ ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    let B := (Finset.Icc 1 n).filter (fun i ↦ (i - 1) % m = j)
    refine ⟨Finset.one_le_prod fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1, ?_⟩
    calc ∏ i ∈ B, i ≤ ∏ _i ∈ B, max n 1 :=
          Finset.prod_le_prod fun i hi ↦
            ((Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2).trans (le_max_left n 1)
      _ = (max n 1) ^ B.card := Finset.prod_const _
      _ ≤ (max n 1) ^ ((n + m - 1) / m) :=
          Nat.pow_le_pow_right (lt_of_lt_of_le zero_lt_one (le_max_right n 1))
            (card_filter_residue_block_le hm)
  · rintro _ ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨j, _, rfl⟩
    have h1 : 1 ≤ ∏ i ∈ (Finset.Icc 1 n).filter (fun i ↦ (i - 1) % m = j), i :=
      Finset.one_le_prod fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    omega
  · intro i hi₁ hi₂
    let j := (i - 1) % m
    let P := ∏ k ∈ (Finset.Icc 1 n).filter (fun k ↦ (k - 1) % m = j), k
    exact ⟨(P : ℤ), ⟨P, Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ hm), rfl⟩), rfl⟩,
      Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, rfl⟩))⟩

private lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
  rw [Real.log_rpow hx_pos] at h
  exact (le_div_iff₀ hδ).mpr (by linarith)

private lemma rpow_ge_of_floor_add_one_le {C δ : ℝ} {n : ℕ} (hC : 0 < C) (hδ : 0 < δ)
    (hn : ⌊C ^ (1 / δ)⌋₊ + 1 ≤ n) : C ≤ (n : ℝ) ^ δ := by
  have hlt : C ^ (1 / δ) < (n : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
  calc C = (C ^ (1 / δ)) ^ δ := by
        rw [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
    _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hlt.le hδ.le

/-- Unconditional `(1 - β + ε, β)`-Divisor Conjecture: for every `0 ≤ β ≤ 1` and `ε > 0`,
partitioning `{1, ..., n}` into `m = ⌊n ^ β⌋` blocks and shifting by `+ 1` against `T = {1}`
establishes `DivisorConjecture (1 - β + ε) β`. -/
theorem divisorConjecture_one_sub_add_pos {β ε : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hε : 0 < ε) :
    DivisorConjecture (1 - β + ε) β := by
  rw [divisorConjecture_iff]
  intro N
  let C : ℝ := 6 / ε + 2
  have hε2 : 0 < ε / 2 := by positivity
  let n : ℕ := max (max N 3) (⌊C ^ (1 / (ε / 2))⌋₊ + 1)
  have hnN : N ≤ n := (le_max_left N 3).trans (le_max_left _ _)
  have hn3 : 3 ≤ n := (le_max_right N 3).trans (le_max_left _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let m : ℕ := ⌊(n : ℝ) ^ β⌋₊
  have hrβ_ge_one : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ₀
  have hm1 : 1 ≤ m := (Nat.one_le_floor_iff _).mpr hrβ_ge_one
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
  have hm_half : (n : ℝ) ^ β / 2 ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ β)]
  obtain ⟨hcard_part, hmag_part, hdiv_part⟩ := hasDivisorProperty_partitionBlockProds (n := n) hm1
  let S : Finset ℕ := (partitionBlockProds n m).image (· + 1)
  let T : Finset ℕ := {1}
  have hq_le : (((n + m - 1) / m : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ (1 - β) := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
    have hdiv_le : (((n + m - 1) / m : ℕ) : ℝ) ≤ ((n + m - 1 : ℕ) : ℝ) / (m : ℝ) :=
      (le_div_iff₀ hm_pos_r).mpr (by exact_mod_cast Nat.div_mul_le_self (n + m - 1) m)
    have hnum_le : ((n + m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ (n : ℝ) / (m : ℝ) + 1 := by
      rw [div_add_one hm_pos_r.ne', div_le_div_iff_of_pos_right hm_pos_r]
      exact_mod_cast Nat.sub_le (n + m) 1
    have hratio : (n : ℝ) / (m : ℝ) ≤ 2 * (n : ℝ) ^ (1 - β) := by
      have h1 := div_le_div_of_nonneg_left hn_pos.le (by positivity : 0 < (n : ℝ) ^ β / 2) hm_half
      have h2 : (n : ℝ) / ((n : ℝ) ^ β / 2) = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-β)) := by
        rw [Real.rpow_one, Real.rpow_neg hn_pos.le]; ring
      rw [h2, ← Real.rpow_add hn_pos, ← sub_eq_add_neg] at h1; exact h1
    have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - β) := Real.one_le_rpow hn1 (by linarith)
    linarith
  have hexp_bound : 3 * (n : ℝ) ^ (1 - β) * Real.log (n : ℝ) + 1 ≤ (n : ℝ) ^ (1 - β + ε) := by
    have hlog_le : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
      have := log_le_rpow_div hn1 hε2; linarith [show (n : ℝ) ^ (ε / 2) / (ε / 2) =
        (2 / ε) * (n : ℝ) ^ (ε / 2) by ring]
    have hC_le : C ≤ (n : ℝ) ^ (ε / 2) :=
      rpow_ge_of_floor_add_one_le (by positivity) hε2 (le_max_right _ _)
    have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - β + ε / 2) := Real.one_le_rpow hn1 (by linarith)
    calc 3 * (n : ℝ) ^ (1 - β) * Real.log (n : ℝ) + 1
        ≤ 3 * (n : ℝ) ^ (1 - β) * ((2 / ε) * (n : ℝ) ^ (ε / 2)) + 1 := by gcongr
      _ = (6 / ε) * ((n : ℝ) ^ (1 - β) * (n : ℝ) ^ (ε / 2)) + 1 := by ring
      _ = (6 / ε) * (n : ℝ) ^ (1 - β + ε / 2) + 1 := by rw [← Real.rpow_add hn_pos]
      _ ≤ C * (n : ℝ) ^ (1 - β + ε / 2) := by dsimp [C]; linarith
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 - β + ε / 2) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (n : ℝ) ^ (1 - β + ε) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 - β + ε)) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ (1 - β + ε) := Real.one_le_rpow hn1 (by linarith)
    linarith [Real.add_one_le_exp ((n : ℝ) ^ (1 - β + ε))]
  refine ⟨n, hnN, S, T, ?_, ?_, ?_, by simp [T, hrβ_ge_one], ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
    obtain ⟨ha1, ha_max⟩ := hmag_part a ha
    rw [Nat.max_eq_left (by omega)] at ha_max
    refine ⟨by omega, ?_⟩
    let U : ℝ := 3 * (n : ℝ) ^ (1 - β) * Real.log (n : ℝ)
    have ha_real : (a : ℝ) ≤ Real.exp U := by
      let q : ℕ := (n + m - 1) / m
      calc (a : ℝ) ≤ ((n ^ q : ℕ) : ℝ) := by exact_mod_cast ha_max
        _ = (Real.exp (Real.log (n : ℝ))) ^ (q : ℝ) := by
            rw [Real.exp_log hn_pos, Real.rpow_natCast, Nat.cast_pow]
        _ = Real.exp ((q : ℝ) * Real.log (n : ℝ)) := by rw [← Real.exp_mul, mul_comm]
        _ ≤ Real.exp U :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hq_le (Real.log_natCast_nonneg n))
    have hU1 : Real.exp U + 1 ≤ Real.exp (U + 1) := by
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp (by positivity : 0 ≤ U)]
    calc ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      _ ≤ Real.exp (U + 1) := by linarith
      _ ≤ Real.exp ((n : ℝ) ^ (1 - β + ε)) := Real.exp_le_exp.mpr hexp_bound
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact ⟨by decide, by push_cast; linarith⟩
  · exact (by exact_mod_cast Finset.card_image_le.trans hcard_part : (S.card : ℝ) ≤ m).trans hm_le
  · have hdiff_eq :
        { a : ℤ | ∃ s ∈ S, ∃ t ∈ T, a = (s : ℤ) - (t : ℤ) } =
          ((partitionBlockProds n m : Set ℕ).image (Nat.cast : ℕ → ℤ)) := by
      ext z
      simp only [S, T, Finset.mem_image, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_image,
        Finset.mem_coe]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, rfl, h⟩ ↦ ⟨a, ha, by push_cast at h; omega⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨a + 1, ⟨a, ha, rfl⟩, 1, rfl, by push_cast; omega⟩⟩
    rwa [hdiff_eq]

end ElementaryDivisorCovering

/-! ### Arithmetic-Progression Splitting Reduction and Unconditional `β = 1/2` Case -/

section ArithProgSplitting

/-- Fixed-`n` positivity and magnitude counterexample at `n = 4`, `β = 1 / 2`, and
`α = log (log 4) / log 4` (`exp (4 ^ α) = 4`): the progression `p = {1, 2, 3, 4}` satisfies all
fixed-`n` hypotheses of the unshifted reduction, yet no subsets `S, T ⊆ ℕ ∩ (0, exp (4 ^ α)]` can
have `S - T` satisfy `HasDivisorProperty 4` (because every positive difference is at most
`4 - 1 = 3`, so `4` divides no positive difference). -/
theorem arithProg_fixed_n_four_counterexample :
    let p : Nat.ArithProg := ⟨1, 1, 3⟩
    let β : ℝ := 1 / 2
    let α : ℝ := Real.log (Real.log 4) / Real.log 4
    0 < α ∧
      0 < p.step ∧
      (p.toFinset.card : ℝ) ≤ (4 : ℝ) ^ (2 * β) ∧
      (∀ a ∈ p.toFinset, 0 < a ∧ (a : ℝ) ≤ Real.exp ((4 : ℝ) ^ α)) ∧
      HasDivisorProperty 4 ((p.toFinset : Set ℕ).image (Nat.cast : ℕ → ℤ)) ∧
      ¬ ∃ S T : Finset ℕ,
          (∀ s ∈ S, 0 < s ∧ (s : ℝ) ≤ Real.exp ((4 : ℝ) ^ α)) ∧
          (∀ t ∈ T, 0 < t ∧ (t : ℝ) ≤ Real.exp ((4 : ℝ) ^ α)) ∧
          HasDivisorProperty 4 { a : ℤ | ∃ s ∈ S, ∃ t ∈ T, a = (s : ℤ) - (t : ℤ) } := by
  dsimp only
  let α : ℝ := Real.log (Real.log 4) / Real.log 4
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
    linarith [Real.log_two_gt_d9]
  have hlog4_pos : 0 < Real.log 4 := by linarith
  have hexp_eq : Real.exp ((4 : ℝ) ^ α) = 4 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      show Real.log 4 * α = Real.log (Real.log 4) from mul_div_cancel₀ _ hlog4_pos.ne',
      Real.exp_log hlog4_pos, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hp_finset : (⟨1, 1, 3⟩ : Nat.ArithProg).toFinset = Finset.Icc 1 4 := by
    ext x; simp only [Nat.ArithProg.mem_toFinset, Finset.mem_Icc]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ by omega, fun hx ↦ ⟨x - 1, by omega, by omega⟩⟩
  refine ⟨div_pos (Real.log_pos hlog4_gt1) hlog4_pos, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hp_finset, show (Finset.Icc 1 4).card = 4 by decide,
      show (4 : ℝ) ^ (2 * (1 / 2 : ℝ)) = 4 by norm_num]; norm_num
  · intro a ha; rw [hp_finset, Finset.mem_Icc] at ha; rw [hexp_eq]
    exact ⟨by omega, by exact_mod_cast ha.2⟩
  · rw [hp_finset]; exact hasDivisorProperty_Icc_one 4
  · rintro ⟨S, T, hS, hT, hdiv⟩
    obtain ⟨a, ha, hdvd⟩ := hdiv.exists_dvd (by decide : 1 ≤ 4) (le_refl 4)
    have ha_pos := hdiv.pos ha
    rcases ha with ⟨s, hs, t, ht, rfl⟩
    have hs4 : s ≤ 4 := by exact_mod_cast (hexp_eq ▸ (hS s hs).2)
    have ht4 : t ≤ 4 := by exact_mod_cast (hexp_eq ▸ (hT t ht).2)
    have hs1 := (hS s hs).1; have ht1 := (hT t ht).1
    omega

/-- Left 1D generalized arithmetic progression `S = {b + m * c + j * (m * c) | 0 ≤ j ≤ m - 1}`
for positive shifted AP splitting. -/
def arithProgSplitLeft (p : Nat.ArithProg) (m : ℕ) : Nat.GeneralizedAP :=
  ⟨[⟨p.start + m * p.step, m * p.step, m - 1⟩]⟩

/-- Unfolding identity for `arithProgSplitLeft`. -/
theorem arithProgSplitLeft_def (p : Nat.ArithProg) (m : ℕ) :
    arithProgSplitLeft p m = ⟨[⟨p.start + m * p.step, m * p.step, m - 1⟩]⟩ := by
  rfl

/-- Right 1D generalized arithmetic progression `T = {c + k * c | 0 ≤ k ≤ m - 1}` for positive
shifted AP splitting. -/
def arithProgSplitRight (p : Nat.ArithProg) (m : ℕ) : Nat.GeneralizedAP :=
  ⟨[⟨p.step, p.step, m - 1⟩]⟩

/-- Unfolding identity for `arithProgSplitRight`. -/
theorem arithProgSplitRight_def (p : Nat.ArithProg) (m : ℕ) :
    arithProgSplitRight p m = ⟨[⟨p.step, p.step, m - 1⟩]⟩ := by
  rfl

/-- Core shifted 1D arithmetic-progression splitting lemma: for any `p : Nat.ArithProg` with
`1 ≤ p.start`, `1 ≤ p.step`, and `p.bound + 1 ≤ m ^ 2` (`1 ≤ m`), the 1D generalized arithmetic
progressions `S = arithProgSplitLeft p m` and `T = arithProgSplitRight p m` each have dimension `1`
and formal product size `m`, strictly positive terms bounded by `p.start + m ^ 2 * p.step` and
`m * p.step`, and difference set `S - T` equal to `{p.start + r * p.step | 0 ≤ r ≤ m ^ 2 - 1}`,
which contains `p.toFinset`. -/
theorem arithProg_split_strong_pair {p : Nat.ArithProg} {m : ℕ}
    (hb : 1 ≤ p.start) (hc : 1 ≤ p.step) (hm : 1 ≤ m) (hL : p.bound + 1 ≤ m ^ 2) :
    let S := arithProgSplitLeft p m
    let T := arithProgSplitRight p m
    S.dim = 1 ∧ T.dim = 1 ∧
      S.prodSize = m ∧ T.prodSize = m ∧
      (∀ s ∈ S.toFinset, 0 < s ∧ s ≤ p.start + m ^ 2 * p.step) ∧
      (∀ t ∈ T.toFinset, 0 < t ∧ t ≤ m * p.step) ∧
      { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) } =
        ((({ start := p.start, step := p.step, bound := m ^ 2 - 1 } : Nat.ArithProg).toFinset :
          Set ℕ).image (Nat.cast : ℕ → ℤ)) ∧
      p.toFinset ⊆ ({ start := p.start, step := p.step, bound := m ^ 2 - 1 } :
        Nat.ArithProg).toFinset := by
  dsimp only
  have hm_pos : 0 < m ^ 2 := by positivity
  refine ⟨by simp [arithProgSplitLeft], by simp [arithProgSplitRight],
    by simp [arithProgSplitLeft]; omega, by simp [arithProgSplitRight]; omega,
    ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [arithProgSplitLeft_def, Nat.GeneralizedAP.toFinset_singleton,
      Nat.ArithProg.mem_toFinset] at hs
    rcases hs with ⟨j, hj, rfl⟩; dsimp only at hj
    rw [show p.start + m * p.step + j * (m * p.step) = p.start + (j + 1) * m * p.step by ring]
    refine ⟨by omega, Nat.add_le_add_left ?_ _⟩
    calc (j + 1) * m * p.step ≤ m * m * p.step :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m (by omega))
      _ = m ^ 2 * p.step := by ring
  · intro t ht
    rw [arithProgSplitRight_def, Nat.GeneralizedAP.toFinset_singleton,
      Nat.ArithProg.mem_toFinset] at ht
    rcases ht with ⟨k, hk, rfl⟩; dsimp only at hk
    rw [show p.step + k * p.step = (k + 1) * p.step by ring]
    exact ⟨Nat.mul_pos (by omega) hc, Nat.mul_le_mul_right _ (by omega)⟩
  · ext z
    simp only [arithProgSplitLeft_def, arithProgSplitRight_def,
      Nat.GeneralizedAP.toFinset_singleton, Nat.ArithProg.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
      let r : ℕ := j * m + (m - 1 - k)
      have hr_le : r ≤ m ^ 2 - 1 := by
        have h1 : j * m ≤ (m - 1) * m := Nat.mul_le_mul_right m hj
        have h3 : (m - 1) * m + (m - 1) = m ^ 2 - 1 := by
          cases m with
          | zero => omega
          | succ m' => simp only [Nat.add_sub_cancel]; ring_nf; omega
        dsimp [r]; omega
      refine ⟨p.start + r * p.step, ⟨r, hr_le, rfl⟩, ?_⟩
      have hr_z : (r : ℤ) = (j : ℤ) * (m : ℤ) + ((m : ℤ) - 1 - (k : ℤ)) := by
        dsimp [r]; have : k ≤ m - 1 := hk; omega
      push_cast; rw [hr_z]; ring
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hr_lt : r < m * m := by
        have : m * m = m ^ 2 := by ring
        omega
      let j : ℕ := r / m; let q : ℕ := r % m; let k : ℕ := m - 1 - q
      have hj_lt : j < m := (Nat.div_lt_iff_lt_mul hm).mpr hr_lt
      have hq_lt : q < m := Nat.mod_lt r hm
      have hr_eq : m * j + q = r := Nat.div_add_mod r m
      refine ⟨p.start + m * p.step + j * (m * p.step), ⟨j, by omega, rfl⟩,
        p.step + k * p.step, ⟨k, Nat.sub_le _ _, rfl⟩, ?_⟩
      have hr_z : (r : ℤ) = (j : ℤ) * (m : ℤ) + ((m : ℤ) - 1 - (k : ℤ)) := by
        have : r = j * m + (m - 1 - k) := by
          have : q = m - 1 - k := by dsimp [k]; omega
          rw [← this, mul_comm]; exact hr_eq.symm
        omega
      push_cast; rw [hr_z]; ring
  · intro a ha
    rcases Nat.ArithProg.mem_toFinset.mp ha with ⟨j, hj, rfl⟩
    exact Nat.ArithProg.mem_toFinset.mpr ⟨j, by dsimp only; omega, rfl⟩

/-- Repaired asymptotic arithmetic-progression-to-Strong-Divisor-Conjecture reduction: if `0 ≤ α`,
`0 ≤ β`, and for infinitely many `n` there exists a positive-step arithmetic progression `p` of
cardinality at most `n ^ (2 * β)` in `(0, exp(n ^ α)]` satisfying `HasDivisorProperty n`, then
`StrongDivisorConjecture (α + ε) (β + ε)` holds for every `ε > 0`. -/
theorem strongDivisorConjecture_add_eps_of_arithProg {α β ε : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hap : ∀ N : ℕ, ∃ n ≥ N, ∃ p : Nat.ArithProg,
      0 < p.step ∧
      (p.toFinset.card : ℝ) ≤ (n : ℝ) ^ (2 * β) ∧
      (∀ a ∈ p.toFinset, 0 < a ∧ (a : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) ∧
      HasDivisorProperty n ((p.toFinset : Set ℕ).image (Nat.cast : ℕ → ℤ))) :
    StrongDivisorConjecture (α + ε) (β + ε) := by
  rw [strongDivisorConjecture_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ le_refl 0, tendsto_const_nhds, fun N ↦ ?_⟩
  let K : ℝ := 8 * (β + 1) / ε + 10
  have hε2 : 0 < ε / 2 := by positivity
  let N₁ : ℕ := max (max N 4) (max (⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1) (⌊K ^ (1 / (ε / 2))⌋₊ + 1))
  obtain ⟨n, hnN₁, p, hp_step, hp_card, hp_mag, hp_div⟩ := hap N₁
  have hnN : N ≤ n := ((le_max_left N 4).trans (le_max_left _ _)).trans hnN₁
  have hn4 : 4 ≤ n := ((le_max_right N 4).trans (le_max_left _ _)).trans hnN₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrε_two : (2 : ℝ) ≤ (n : ℝ) ^ ε := rpow_ge_of_floor_add_one_le (by norm_num) hε
    (((le_max_left _ _).trans (le_max_right _ _)).trans hnN₁)
  have hrα_one : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
  have hrβ_one : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ
  have hexp_slack :
      (n : ℝ) ^ α + 2 * (β + 1) * Real.log (n : ℝ) + 4 ≤ (n : ℝ) ^ (α + ε) := by
    have hlog_le : Real.log (n : ℝ) ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := by
      have := log_le_rpow_div hn1 hε2; linarith [show (n : ℝ) ^ (ε / 2) / (ε / 2) =
        (2 / ε) * (n : ℝ) ^ (ε / 2) by ring]
    have hK_le : K ≤ (n : ℝ) ^ (ε / 2) := rpow_ge_of_floor_add_one_le (by positivity) hε2
      (((le_max_right _ _).trans (le_max_right _ _)).trans hnN₁)
    have hrε2_one : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn1 hε2.le
    have hterm_le : 2 * (β + 1) * Real.log (n : ℝ) + 4 ≤ (1 / 2) * (n : ℝ) ^ ε := by
      have hK_half : 4 * (β + 1) / ε + 4 ≤ K / 2 := by
        have hK_div : K / 2 = 4 * (β + 1) / ε + 5 := by dsimp [K]; ring
        linarith
      calc 2 * (β + 1) * Real.log (n : ℝ) + 4
          ≤ 2 * (β + 1) * ((2 / ε) * (n : ℝ) ^ (ε / 2)) + 4 := by gcongr
        _ ≤ (4 * (β + 1) / ε + 4) * (n : ℝ) ^ (ε / 2) := by
            linarith [show 2 * (β + 1) * ((2 / ε) * (n : ℝ) ^ (ε / 2)) =
              (4 * (β + 1) / ε) * (n : ℝ) ^ (ε / 2) by ring]
        _ ≤ (K / 2) * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right hK_half (by positivity)
        _ ≤ ((n : ℝ) ^ (ε / 2) / 2) * (n : ℝ) ^ (ε / 2) := by gcongr
        _ = (1 / 2) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
        _ = (1 / 2) * (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos]; congr 2; ring
    rw [Real.rpow_add hn_pos]; nlinarith
  obtain ⟨hstart_pos, hstart_le⟩ := hp_mag p.start p.start_mem_toFinset
  rcases Nat.eq_zero_or_pos p.bound with hb0 | hb_pos
  · let S : Nat.GeneralizedAP := ⟨[⟨p.start + 1, 1, 0⟩]⟩
    let T : Nat.GeneralizedAP := ⟨[⟨1, 1, 0⟩]⟩
    have hstart1_le : ((p.start + 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) ^ (α + ε)) := by
      have hsum : Real.exp ((n : ℝ) ^ α) + 1 ≤ Real.exp ((n : ℝ) ^ α + 1) := by
        rw [Real.exp_add]
        nlinarith [Real.add_one_le_exp (1 : ℝ), Real.one_le_exp (by positivity : 0 ≤ (n : ℝ) ^ α)]
      have hlog_nn := Real.log_natCast_nonneg n
      calc ((p.start + 1 : ℕ) : ℝ) = (p.start : ℝ) + 1 := by push_cast; ring
        _ ≤ Real.exp ((n : ℝ) ^ α + 1) := by linarith
        _ ≤ Real.exp ((n : ℝ) ^ (α + ε)) := Real.exp_le_exp.mpr (by nlinarith)
    have hone_le_exp : (1 : ℝ) ≤ Real.exp ((n : ℝ) ^ (α + ε)) := Real.one_le_exp (by positivity)
    have hone_le_rβ : (1 : ℝ) ≤ (n : ℝ) ^ (β + ε) := Real.one_le_rpow hn1 (by linarith)
    refine ⟨n, hnN, S, T, (isStrongDivisorPair_iff).mpr
      ⟨by simp [S], by simp [T], by simp [S], by simp [T], ?_, ?_, ?_, ?_,
        by simpa [S] using hone_le_rβ, by simpa [T] using hone_le_rβ, ?_⟩⟩
    · intro q hq; simp only [S, List.mem_singleton] at hq; subst hq; dsimp only
      exact ⟨zero_lt_one, hstart1_le, by push_cast; exact hone_le_exp⟩
    · intro q hq; simp only [T, List.mem_singleton] at hq; subst hq; dsimp only
      exact ⟨zero_lt_one, by push_cast; exact hone_le_exp, by push_cast; exact hone_le_exp⟩
    · intro s hs
      have hs_eq : s = p.start + 1 := by
        simpa [S, Nat.ArithProg.toFinset_of_bound_eq_zero] using hs
      subst hs_eq; exact ⟨by omega, hstart1_le⟩
    · intro t ht
      have ht_eq : t = 1 := by simpa [T, Nat.ArithProg.toFinset_of_bound_eq_zero] using ht
      subst ht_eq; exact ⟨zero_lt_one, by push_cast; exact hone_le_exp⟩
    · have hdiff : { a : ℤ | ∃ s ∈ S.toFinset, ∃ t ∈ T.toFinset, a = (s : ℤ) - (t : ℤ) } =
          ((p.toFinset : Set ℕ).image (Nat.cast : ℕ → ℤ)) := by
        ext z; simp [S, T, p.toFinset_of_bound_eq_zero hb0, Nat.ArithProg.toFinset_of_bound_eq_zero]
      rwa [hdiff]
  · let m : ℕ := ⌈(n : ℝ) ^ β⌉₊
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hm_two : (m : ℝ) ≤ 2 * (n : ℝ) ^ β := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ β)]
    have hm_rpow : (m : ℝ) ≤ (n : ℝ) ^ (β + ε) := by
      calc (m : ℝ) ≤ 2 * (n : ℝ) ^ β := hm_two
        _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ β := mul_le_mul_of_nonneg_right hrε_two (by positivity)
        _ = (n : ℝ) ^ (β + ε) := by rw [← Real.rpow_add hn_pos, add_comm]
    have hrpow_two : (n : ℝ) ^ (2 * β) = ((n : ℝ) ^ β) ^ (2 : ℕ) := by
      rw [mul_comm 2 β, Real.rpow_mul hn_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ β) 2]; norm_num
    have hL_le : p.bound + 1 ≤ m ^ 2 := by
      have hreal : ((p.bound + 1 : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
        calc ((p.bound + 1 : ℕ) : ℝ) = (p.toFinset.card : ℝ) := by
              rw [p.card_toFinset_of_step_pos hp_step]
          _ ≤ (n : ℝ) ^ (2 * β) := hp_card
          _ = ((n : ℝ) ^ β) ^ (2 : ℕ) := hrpow_two
          _ ≤ (m : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
          _ = ((m ^ 2 : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hreal
    obtain ⟨_, hend_le⟩ := hp_mag (p.start + p.bound * p.step) p.end_mem_toFinset
    have hstep_le : (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := by
      have hstep_nat : p.step ≤ p.start + p.bound * p.step := by
        have := Nat.mul_le_mul_right p.step hb_pos; omega
      exact (by exact_mod_cast hstep_nat : (p.step : ℝ) ≤ _).trans hend_le
    have htop_le : ((p.start + m ^ 2 * p.step : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) ^ (α + ε)) := by
      have hm2_le : ((m ^ 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (2 * β) := by
        calc ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ (2 : ℕ) := by push_cast; ring
          _ ≤ (2 * (n : ℝ) ^ β) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hm_two 2
          _ = 4 * (n : ℝ) ^ (2 * β) := by rw [hrpow_two]; ring
      have hcoef : 1 + 4 * (n : ℝ) ^ (2 * β) ≤
          Real.exp (2 * (β + 1) * Real.log (n : ℝ) + 4) := by
        have hr2β : (n : ℝ) ^ (2 * β) = Real.exp (2 * β * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        have hlog_nn := Real.log_natCast_nonneg n
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * β * Real.log (n : ℝ)) :=
          Real.one_le_exp (by positivity)
        calc 1 + 4 * (n : ℝ) ^ (2 * β)
            ≤ 5 * Real.exp (2 * β * Real.log (n : ℝ)) := by rw [hr2β]; linarith
          _ ≤ Real.exp 4 * Real.exp (2 * β * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 : ℝ)]) (by positivity)
          _ = Real.exp (2 * β * Real.log (n : ℝ) + 4) := by rw [← Real.exp_add, add_comm]
          _ ≤ Real.exp (2 * (β + 1) * Real.log (n : ℝ) + 4) := Real.exp_le_exp.mpr (by nlinarith)
      calc ((p.start + m ^ 2 * p.step : ℕ) : ℝ)
          = (p.start : ℝ) + ((m ^ 2 : ℕ) : ℝ) * (p.step : ℝ) := by push_cast; ring
        _ ≤ Real.exp ((n : ℝ) ^ α) + (4 * (n : ℝ) ^ (2 * β)) * Real.exp ((n : ℝ) ^ α) := by gcongr
        _ = (1 + 4 * (n : ℝ) ^ (2 * β)) * Real.exp ((n : ℝ) ^ α) := by ring
        _ ≤ Real.exp (2 * (β + 1) * Real.log (n : ℝ) + 4) * Real.exp ((n : ℝ) ^ α) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = Real.exp ((n : ℝ) ^ α + 2 * (β + 1) * Real.log (n : ℝ) + 4) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((n : ℝ) ^ (α + ε)) := Real.exp_le_exp.mpr hexp_slack
    obtain ⟨_, _, hszS, hszT, hvS, hvT, hdiff, hsub⟩ :=
      arithProg_split_strong_pair hstart_pos hp_step hm1 hL_le
    let S := arithProgSplitLeft p m; let T := arithProgSplitRight p m
    have hm_le_sq : m ≤ m ^ 2 := by nlinarith
    refine ⟨n, hnN, S, T, (isStrongDivisorPair_iff).mpr
      ⟨by simp [S, arithProgSplitLeft], by simp [T, arithProgSplitRight],
       by simp [S, arithProgSplitLeft], by simp [T, arithProgSplitRight],
       ?_, ?_, ?_, ?_, by rwa [hszS], by rwa [hszT], ?_⟩⟩
    · intro q hq; simp only [S, arithProgSplitLeft, List.mem_singleton] at hq; subst hq; dsimp only
      have hle1 : p.start + m * p.step ≤ p.start + m ^ 2 * p.step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hm_le_sq) _
      exact ⟨Nat.mul_pos hm1 hp_step,
        (by exact_mod_cast hle1 : ((p.start + m * p.step : ℕ) : ℝ) ≤ _).trans htop_le,
        (by exact_mod_cast (by omega : m * p.step ≤ p.start + m ^ 2 * p.step) :
          ((m * p.step : ℕ) : ℝ) ≤ _).trans htop_le⟩
    · intro q hq; simp only [T, arithProgSplitRight, List.mem_singleton] at hq; subst hq; dsimp only
      have hle : p.step ≤ p.start + m ^ 2 * p.step := by
        have := Nat.mul_le_mul_right p.step (Nat.pow_pos hm1 (n := 2)); omega
      have hs := (by exact_mod_cast hle : (p.step : ℝ) ≤ _).trans htop_le
      exact ⟨hp_step, hs, hs⟩
    · intro s hs; obtain ⟨hs0, hs_top⟩ := hvS s hs
      exact ⟨hs0, (by exact_mod_cast hs_top : (s : ℝ) ≤ _).trans htop_le⟩
    · intro t ht; obtain ⟨ht0, ht_top⟩ := hvT t ht
      have hle : m * p.step ≤ p.start + m ^ 2 * p.step :=
        (Nat.mul_le_mul_right p.step hm_le_sq).trans (Nat.le_add_left _ _)
      exact ⟨ht0, (by exact_mod_cast (ht_top.trans hle) : (t : ℝ) ≤ _).trans htop_le⟩
    · rw [hdiff]
      refine hp_div.subset (Set.image_mono (Finset.coe_subset.mpr hsub)) ?_
      rintro _ ⟨a, ha, rfl⟩
      rcases Nat.ArithProg.mem_toFinset.mp (Finset.mem_coe.mp ha) with ⟨j, _, rfl⟩
      dsimp only; omega

/-- Unconditional `β = 1 / 2` Strong Divisor Conjecture: for every `α > 0`, splitting
`{1, ..., k ^ 2}` into `k` blocks of size `k` along square degrees `n = k ^ 2` establishes
`StrongDivisorConjecture α (1 / 2)` with zero `ε` loss on `β = 1 / 2`. -/
theorem strongDivisorConjecture_half {α : ℝ} (hα : 0 < α) :
    StrongDivisorConjecture α (1 / 2) := by
  rw [strongDivisorConjecture_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ le_refl 0, tendsto_const_nhds, fun N ↦ ?_⟩
  let C : ℝ := 2 / α + 2
  let k : ℕ := max (max N 2) (⌊C ^ (1 / α)⌋₊ + 1)
  have hkN : N ≤ k := (le_max_left N 2).trans (le_max_left _ _)
  have hk2 : 2 ≤ k := (le_max_right N 2).trans (le_max_left _ _)
  let n : ℕ := k ^ 2
  have hnN : N ≤ n := hkN.trans (by dsimp [n]; nlinarith)
  have hn4 : 4 ≤ n := by dsimp [n]; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_cast : (n : ℝ) = (k : ℝ) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; dsimp [n]; push_cast; ring
  have htop_exp : ((n + 1 : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) ^ α) := by
    have hα2 : 0 < α / 2 := by positivity
    have hC_le_kα : C ≤ (k : ℝ) ^ α :=
      rpow_ge_of_floor_add_one_le (by positivity) hα (le_max_right _ _)
    have hkα_eq : (k : ℝ) ^ α = (n : ℝ) ^ (α / 2) := by
      rw [hn_cast, ← Real.rpow_mul hk_pos.le]; congr 1; ring
    have hlog_n : Real.log (n : ℝ) ≤ (2 / α) * (n : ℝ) ^ (α / 2) := by
      have := log_le_rpow_div hn1 hα2; linarith [show (n : ℝ) ^ (α / 2) / (α / 2) =
        (2 / α) * (n : ℝ) ^ (α / 2) by ring]
    have hr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (α / 2) := Real.one_le_rpow hn1 hα2.le
    have hlog_n1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
      calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
            Real.log_le_log (by positivity) (by push_cast; linarith)
        _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) hn_pos.ne'
        _ ≤ 1 + (2 / α) * (n : ℝ) ^ (α / 2) := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ C * (n : ℝ) ^ (α / 2) := by dsimp [C]; linarith
        _ ≤ (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) :=
            mul_le_mul_of_nonneg_right (hkα_eq ▸ hC_le_kα) (by positivity)
        _ = (n : ℝ) ^ α := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc ((n + 1 : ℕ) : ℝ) = Real.exp (Real.log ((n + 1 : ℕ) : ℝ)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((n : ℝ) ^ α) := Real.exp_le_exp.mpr hlog_n1
  let p : Nat.ArithProg := ⟨1, 1, n - 1⟩
  obtain ⟨_, _, hszS, hszT, hvS, hvT, hdiff, _⟩ :=
    arithProg_split_strong_pair (p := p) (m := k) (le_refl 1) (le_refl 1) (by omega)
      (by dsimp [p, n]; omega)
  let S := arithProgSplitLeft p k; let T := arithProgSplitRight p k
  have hk_rpow : (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hn_cast, ← Real.rpow_mul hk_pos.le]; norm_num
  refine ⟨n, hnN, S, T, (isStrongDivisorPair_iff).mpr
    ⟨by simp [S, arithProgSplitLeft], by simp [T, arithProgSplitRight],
     by simp [S, arithProgSplitLeft], by simp [T, arithProgSplitRight],
     ?_, ?_, ?_, ?_, by rwa [hszS], by rwa [hszT], ?_⟩⟩
  · intro q hq; simp only [S, arithProgSplitLeft, p, List.mem_singleton] at hq; subst hq; dsimp only
    exact ⟨by omega,
      (by exact_mod_cast (by dsimp [n]; nlinarith : 1 + k * 1 ≤ n + 1) :
        ((1 + k * 1 : ℕ) : ℝ) ≤ _).trans htop_exp,
      (by exact_mod_cast (by dsimp [n]; nlinarith : k * 1 ≤ n + 1) :
        ((k * 1 : ℕ) : ℝ) ≤ _).trans htop_exp⟩
  · intro q hq
    simp only [T, arithProgSplitRight, p, List.mem_singleton] at hq
    subst hq; dsimp only
    have h1 := (by exact_mod_cast (by omega : 1 ≤ n + 1) : ((1 : ℕ) : ℝ) ≤ _).trans htop_exp
    exact ⟨zero_lt_one, h1, h1⟩
  · intro s hs; obtain ⟨hs0, hs_le⟩ := hvS s hs
    rw [show p.start + k ^ 2 * p.step = n + 1 by dsimp [p, n]; ring] at hs_le
    exact ⟨hs0, (by exact_mod_cast hs_le : (s : ℝ) ≤ _).trans htop_exp⟩
  · intro t ht; obtain ⟨ht0, ht_le⟩ := hvT t ht
    exact ⟨ht0, (by exact_mod_cast (ht_le.trans (by dsimp [p, n]; nlinarith)) :
      (t : ℝ) ≤ _).trans htop_exp⟩
  · rw [hdiff]
    have hfinset_eq :
        ({ start := p.start, step := p.step, bound := k ^ 2 - 1 } : Nat.ArithProg).toFinset =
          Finset.Icc 1 n := by
      ext x; simp only [p, n, Nat.ArithProg.mem_toFinset, Finset.mem_Icc]
      exact ⟨fun ⟨j, hj, hx⟩ ↦ by omega, fun hx ↦ ⟨x - 1, by omega, by omega⟩⟩
    rw [hfinset_eq]; exact hasDivisorProperty_Icc_one n

end ArithProgSplitting

/-! ### Combining Two Arithmetic Progressions and CRT Primorial Characterization -/

section CombineAndCRT

/-- Combining two integer arithmetic progressions `{b₁ + i * c₁ | 1 ≤ i ≤ ℓ₁}` and
`{b₂ + i * c₂ | 1 ≤ i ≤ ℓ₂}` into the two-dimensional generalized arithmetic progression
`{c₁ * b₂ + i * (c₁ * c₂) + j * (c₂ * b₁ - c₁ * b₂) | 1 ≤ i ≤ max ℓ₁ ℓ₂, 0 ≤ j ≤ 1}` preserves
multiples of any integer `x`. -/
theorem combine_two_arithProg_int (b₁ c₁ b₂ c₂ x : ℤ) (ℓ₁ ℓ₂ : ℕ)
    (h : (∃ i ∈ Finset.Icc 1 ℓ₁, x ∣ b₁ + (i : ℤ) * c₁) ∨
      (∃ i ∈ Finset.Icc 1 ℓ₂, x ∣ b₂ + (i : ℤ) * c₂)) :
    ∃ i ∈ Finset.Icc 1 (max ℓ₁ ℓ₂), ∃ j ∈ Finset.Icc (0 : ℕ) 1,
      x ∣ c₁ * b₂ + (i : ℤ) * (c₁ * c₂) + (j : ℤ) * (c₂ * b₁ - c₁ * b₂) := by
  rcases h with ⟨i, hi, hdvd⟩ | ⟨i, hi, hdvd⟩
  · rw [Finset.mem_Icc] at hi
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans (le_max_left ℓ₁ ℓ₂)⟩,
      1, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    have heq : c₁ * b₂ + (i : ℤ) * (c₁ * c₂) + ((1 : ℕ) : ℤ) * (c₂ * b₁ - c₁ * b₂) =
        c₂ * (b₁ + (i : ℤ) * c₁) := by push_cast; ring
    rw [heq]
    exact dvd_mul_of_dvd_right hdvd c₂
  · rw [Finset.mem_Icc] at hi
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans (le_max_right ℓ₁ ℓ₂)⟩,
      0, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    have heq : c₁ * b₂ + (i : ℤ) * (c₁ * c₂) + ((0 : ℕ) : ℤ) * (c₂ * b₁ - c₁ * b₂) =
        c₁ * (b₂ + (i : ℤ) * c₂) := by push_cast; ring
    rw [heq]
    exact dvd_mul_of_dvd_right hdvd c₁

/-- Two-dimensional `Nat.GeneralizedAP` combining `p₁ p₂ : Nat.ArithProg` via a length-`max`
progression of step `p₁.step * p₂.step` and a two-term switch component. -/
def combineArithProgGAP (p₁ p₂ : Nat.ArithProg) : Nat.GeneralizedAP :=
  let a₁ := p₁.step * p₂.start
  let a₂ := p₂.step * p₁.start
  ⟨[⟨min a₁ a₂, p₁.step * p₂.step, max p₁.bound p₂.bound⟩,
    ⟨0, max a₁ a₂ - min a₁ a₂, 1⟩]⟩

/-- Unfolding identity for `combineArithProgGAP`. -/
theorem combineArithProgGAP_def (p₁ p₂ : Nat.ArithProg) :
    combineArithProgGAP p₁ p₂ =
      ⟨[⟨min (p₁.step * p₂.start) (p₂.step * p₁.start),
          p₁.step * p₂.step, max p₁.bound p₂.bound⟩,
        ⟨0, max (p₁.step * p₂.start) (p₂.step * p₁.start) -
          min (p₁.step * p₂.start) (p₂.step * p₁.start), 1⟩]⟩ := by
  rfl

/-- `combineArithProgGAP p₁ p₂` has dimension `2`, formal product size
`2 * max (p₁.bound + 1) (p₂.bound + 1)`, and contains a multiple of every `x` dividing a member of
`p₁.toFinset` or `p₂.toFinset`. -/
theorem combineArithProgGAP_spec (p₁ p₂ : Nat.ArithProg) :
    (combineArithProgGAP p₁ p₂).dim = 2 ∧
      (combineArithProgGAP p₁ p₂).prodSize = 2 * max (p₁.bound + 1) (p₂.bound + 1) ∧
      ∀ x : ℕ, ((∃ a ∈ p₁.toFinset, x ∣ a) ∨ (∃ a ∈ p₂.toFinset, x ∣ a)) →
        ∃ b ∈ (combineArithProgGAP p₁ p₂).toFinset, x ∣ b := by
  refine ⟨by simp [combineArithProgGAP], ?_, ?_⟩
  · simp only [combineArithProgGAP, Nat.GeneralizedAP.prodSize_cons,
      Nat.GeneralizedAP.prodSize_nil, mul_one]
    have hmax : max p₁.bound p₂.bound + 1 = max (p₁.bound + 1) (p₂.bound + 1) := by omega
    rw [hmax, mul_comm]
  · intro x hx
    let a₁ := p₁.step * p₂.start
    let a₂ := p₂.step * p₁.start
    have hmem_pair : ∀ (i : ℕ) (_ : i ≤ max p₁.bound p₂.bound) (j : ℕ) (_ : j ≤ 1),
        min a₁ a₂ + i * (p₁.step * p₂.step) + j * (max a₁ a₂ - min a₁ a₂) ∈
          (combineArithProgGAP p₁ p₂).toFinset := by
      intro i hi j hj
      rw [combineArithProgGAP_def, Nat.GeneralizedAP.mem_toFinset_cons,
        Nat.GeneralizedAP.toFinset_singleton]
      exact ⟨min a₁ a₂ + i * (p₁.step * p₂.step),
        Nat.ArithProg.mem_toFinset.mpr ⟨i, hi, rfl⟩,
        0 + j * (max a₁ a₂ - min a₁ a₂),
        Nat.ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩, by omega⟩
    rcases hx with ⟨a, ha, hdvd⟩ | ⟨a, ha, hdvd⟩
    · rcases Nat.ArithProg.mem_toFinset.mp ha with ⟨i, hi, rfl⟩
      have hi_max : i ≤ max p₁.bound p₂.bound := hi.trans (le_max_left _ _)
      rcases le_total a₁ a₂ with hle | hge
      · refine ⟨_, hmem_pair i hi_max 1 (le_refl 1), ?_⟩
        rw [show min a₁ a₂ + i * (p₁.step * p₂.step) + 1 * (max a₁ a₂ - min a₁ a₂) =
            p₂.step * (p₁.start + i * p₁.step) by
          rw [min_eq_left hle, max_eq_right hle, one_mul, add_right_comm, Nat.add_sub_of_le hle]
          dsimp [a₂]; ring]
        exact dvd_mul_of_dvd_right hdvd p₂.step
      · refine ⟨_, hmem_pair i hi_max 0 (by decide), ?_⟩
        rw [show min a₁ a₂ + i * (p₁.step * p₂.step) + 0 * (max a₁ a₂ - min a₁ a₂) =
            p₂.step * (p₁.start + i * p₁.step) by rw [min_eq_right hge]; dsimp [a₂]; ring]
        exact dvd_mul_of_dvd_right hdvd p₂.step
    · rcases Nat.ArithProg.mem_toFinset.mp ha with ⟨i, hi, rfl⟩
      have hi_max : i ≤ max p₁.bound p₂.bound := hi.trans (le_max_right _ _)
      rcases le_total a₁ a₂ with hle | hge
      · refine ⟨_, hmem_pair i hi_max 0 (by decide), ?_⟩
        rw [show min a₁ a₂ + i * (p₁.step * p₂.step) + 0 * (max a₁ a₂ - min a₁ a₂) =
            p₁.step * (p₂.start + i * p₂.step) by rw [min_eq_left hle]; dsimp [a₁]; ring]
        exact dvd_mul_of_dvd_right hdvd p₁.step
      · refine ⟨_, hmem_pair i hi_max 1 (le_refl 1), ?_⟩
        rw [show min a₁ a₂ + i * (p₁.step * p₂.step) + 1 * (max a₁ a₂ - min a₁ a₂) =
            p₁.step * (p₂.start + i * p₂.step) by
          rw [min_eq_right hge, max_eq_left hge, one_mul, add_right_comm, Nat.add_sub_of_le hge]
          dsimp [a₁]; ring]
        exact dvd_mul_of_dvd_right hdvd p₁.step

/-- Chinese Remainder Theorem idempotent `V_i = (U / U_i) * (U / U_i)⁻¹_mod_U_i` associated to a
factorization `U = ∏ i, U_part i`, realized canonically via Bézout coefficient `Nat.gcdA`. -/
def crtIdempotent {ℓ : ℕ} (U : ℕ) (U_part : Fin ℓ → ℕ) (i : Fin ℓ) : ℤ :=
  let Q : ℕ := U / U_part i
  (Q : ℤ) * Nat.gcdA Q (U_part i)

/-- Unfolding identity for `crtIdempotent`. -/
theorem crtIdempotent_def {ℓ : ℕ} (U : ℕ) (U_part : Fin ℓ → ℕ) (i : Fin ℓ) :
    crtIdempotent U U_part i =
      ((U / U_part i : ℕ) : ℤ) * Nat.gcdA (U / U_part i) (U_part i) := by
  rfl

private lemma crtIdempotent_modEq_self {ℓ : ℕ} {U : ℕ} {U_part : Fin ℓ → ℕ}
    (hsq : Squarefree U) (hprod : ∏ j : Fin ℓ, U_part j = U) (i : Fin ℓ) :
    crtIdempotent U U_part i ≡ 1 [ZMOD (U_part i : ℤ)] := by
  have hdvd : U_part i ∣ U := hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let Q : ℕ := U / U_part i
  have hQU : Q * U_part i = U := Nat.div_mul_cancel hdvd
  have hcop : Nat.Coprime Q (U_part i) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hp.not_isUnit (hsq p (hQU ▸ mul_dvd_mul (hpdvd.trans (Nat.gcd_dvd_left _ _))
      (hpdvd.trans (Nat.gcd_dvd_right _ _))))
  have hbez := Nat.gcd_eq_gcd_ab Q (U_part i)
  rw [hcop, Nat.cast_one] at hbez
  rw [Int.modEq_iff_dvd, crtIdempotent_def, show U / U_part i = Q from rfl]
  exact ⟨Nat.gcdB Q (U_part i), by linarith⟩

private lemma crtIdempotent_modEq_zero_of_ne {ℓ : ℕ} {U : ℕ} {U_part : Fin ℓ → ℕ}
    (hsq : Squarefree U) (hprod : ∏ j : Fin ℓ, U_part j = U) {i j : Fin ℓ} (hij : i ≠ j) :
    crtIdempotent U U_part j ≡ 0 [ZMOD (U_part i : ℤ)] := by
  have hUj_pos : 0 < U_part j := Nat.pos_of_ne_zero fun h0 ↦
    hsq.ne_zero (hprod.symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) h0))
  have hsplit : U = U_part j * ∏ k ∈ Finset.univ.erase j, U_part k := by
    rw [← hprod, ← Finset.mul_prod_erase Finset.univ U_part (Finset.mem_univ j)]
  have hdvd_Q : U_part i ∣ U / U_part j := by
    rw [hsplit, Nat.mul_div_cancel_left _ hUj_pos]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  rw [Int.modEq_zero_iff_dvd, crtIdempotent_def]
  exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdvd_Q) _

private lemma sum_crtIdempotent_modEq {ℓ : ℕ} {U : ℕ} {U_part : Fin ℓ → ℕ}
    (hsq : Squarefree U) (hprod : ∏ j : Fin ℓ, U_part j = U) (i : Fin ℓ) :
    (∑ j : Fin ℓ, ((j.val + 1 : ℕ) : ℤ) * crtIdempotent U U_part j) ≡
      ((i.val + 1 : ℕ) : ℤ) [ZMOD (U_part i : ℤ)] := by
  have hsum_erase :
      ∑ j ∈ Finset.univ.erase i, ((j.val + 1 : ℕ) : ℤ) * crtIdempotent U U_part j ≡
        0 [ZMOD (U_part i : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [← Int.modEq_zero_iff_dvd]
    simpa using (crtIdempotent_modEq_zero_of_ne hsq hprod
      (Finset.mem_erase.mp hj).1.symm).mul_left ((j.val + 1 : ℕ) : ℤ)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simpa using
    ((crtIdempotent_modEq_self hsq hprod i).mul_left ((i.val + 1 : ℕ) : ℤ)).add hsum_erase

/-- Chinese Remainder Theorem primorial characterization: the arithmetic progression
`{b + i * c | 1 ≤ i ≤ ℓ}` contains a multiple of every prime `p ≤ n` if and only if there exists
an `ℓ`-part factorization `∏ i, U_part i = primorial n` such that
`c * (∑ i, (i + 1) * V_i) + b ≡ 0 [ZMOD primorial n]`. -/
theorem arithProg_prime_divisors_iff_crt (n ℓ : ℕ) (b c : ℤ) :
    (∀ p : ℕ, p.Prime → p ≤ n → ∃ i ∈ Finset.Icc 1 ℓ, (p : ℤ) ∣ b + (i : ℤ) * c) ↔
      ∃ U_part : Fin ℓ → ℕ,
        (∏ i : Fin ℓ, U_part i = primorial n) ∧
        (c * (∑ i : Fin ℓ,
          ((i.val + 1 : ℕ) : ℤ) * crtIdempotent (primorial n) U_part i) + b ≡
          0 [ZMOD (primorial n : ℤ)]) := by
  have hsq : Squarefree (primorial n) := squarefree_primorial n
  constructor
  · intro hall
    rcases eq_or_ne ℓ 0 with rfl | hℓ_ne
    · have hno_primes : Nat.primesLE n = ∅ := by
        ext p; simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
        intro hpn hp; obtain ⟨i, hi, _⟩ := hall p hp hpn; rw [Finset.mem_Icc] at hi; omega
      refine ⟨fun i ↦ i.elim0, by simp [primorial_eq_prod_primesLE, hno_primes], ?_⟩
      rw [show primorial n = 1 by simp [primorial_eq_prod_primesLE, hno_primes], Nat.cast_one]
      exact Int.modEq_one
    · have hchoose : ∀ p ∈ Nat.primesLE n, ∃ idx : Fin ℓ,
          (p : ℤ) ∣ b + ((idx.val + 1 : ℕ) : ℤ) * c := by
        intro p hp
        rcases Nat.mem_primesLE.mp hp with ⟨hpn, hp_prime⟩
        obtain ⟨i, hi, hdvd⟩ := hall p hp_prime hpn
        rcases Finset.mem_Icc.mp hi with ⟨hi₁, hi₂⟩
        exact ⟨⟨i - 1, by omega⟩, by simpa [show i - 1 + 1 = i by omega] using hdvd⟩
      classical
      let idxOf : (p : ℕ) → p ∈ Nat.primesLE n → Fin ℓ := fun p hp ↦ (hchoose p hp).choose
      let U_part : Fin ℓ → ℕ := fun i ↦
        ∏ q ∈ (Nat.primesLE n).attach.filter (fun q ↦ idxOf q.1 q.2 = i), q.1
      have hprod : ∏ i : Fin ℓ, U_part i = primorial n := by
        dsimp [U_part]
        rw [Finset.prod_fiberwise (Nat.primesLE n).attach
          (fun q : {p // p ∈ Nat.primesLE n} ↦ idxOf q.1 q.2) (fun q ↦ q.1),
          Finset.prod_attach (Nat.primesLE n) (fun p ↦ p)]
        rfl
      refine ⟨U_part, hprod, ?_⟩
      rw [Int.modEq_zero_iff_dvd, primorial_eq_prod_primesLE, Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime
        (fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
          (Nat.prime_of_mem_primesLE hq)).mpr hpq).isCoprime)
        fun p hp ↦ ?_
      let i : Fin ℓ := idxOf p hp
      have hmem : (⟨p, hp⟩ : {q // q ∈ Nat.primesLE n}) ∈
          (Nat.primesLE n).attach.filter (fun q ↦ idxOf q.1 q.2 = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
      have hp_Ui : p ∣ U_part i :=
        Finset.dvd_prod_of_mem (fun q : {q // q ∈ Nat.primesLE n} ↦ q.1) hmem
      have hmod_p := (((sum_crtIdempotent_modEq hsq hprod i).mul_left c).add_right b).of_dvd
        (Int.ofNat_dvd.mpr hp_Ui)
      have hdvd_term : (p : ℤ) ∣ c * ((i.val + 1 : ℕ) : ℤ) + b := by
        rw [show c * ((i.val + 1 : ℕ) : ℤ) + b = b + ((i.val + 1 : ℕ) : ℤ) * c by ring]
        exact (hchoose p hp).choose_spec
      exact (Int.ModEq.dvd_iff hmod_p.symm).mp hdvd_term
  · rintro ⟨U_part, hprod, hmod⟩ p hp hpn
    have hpU : p ∣ ∏ i : Fin ℓ, U_part i := hprod.symm ▸ hp.dvd_primorial_iff.mpr hpn
    obtain ⟨i, _, hp_Ui⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpU
    refine ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod_Ui := hmod.of_dvd
      (Int.ofNat_dvd.mpr (hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    have hterm_Ui := (((sum_crtIdempotent_modEq hsq hprod i).mul_left c).add_right b).symm.trans
      hmod_Ui
    have hdvd_Ui : (U_part i : ℤ) ∣ b + ((i.val + 1 : ℕ) : ℤ) * c := by
      rw [show b + ((i.val + 1 : ℕ) : ℤ) * c = c * ((i.val + 1 : ℕ) : ℤ) + b by ring,
        ← Int.modEq_zero_iff_dvd]
      exact hterm_Ui
    exact (Int.ofNat_dvd.mpr hp_Ui).trans hdvd_Ui

end CombineAndCRT

/-! ### Explicit Wigert Divisor Bound and Divisor-Embedding Counting Lower Bound -/

section WigertAndDivisorEmbedding

/-- Explicit threshold `X₀ := ⌈exp (exp 400)⌉₊` above which the divisor-counting function obeys
`τ(x) ≤ exp ((4 / 5) * log x / log (log x))`. -/
noncomputable abbrev wigertThreshold : ℕ := PaperLib.Nat.wigertThreshold

/-- Unfolding identity for `wigertThreshold`. -/
theorem wigertThreshold_def : wigertThreshold = ⌈Real.exp (Real.exp 400)⌉₊ :=
  PaperLib.Nat.wigertThreshold_eq

/-- Explicit constant `C_wig := 400` for the global all-`x ≥ 3` Wigert-type divisor bound
`τ(x) ≤ exp (C_wig * log x / log (log x))`. -/
abbrev wigertGlobalConst : ℝ := PaperLib.Nat.wigertGlobalConst

/-- Unfolding identity for `wigertGlobalConst`. -/
theorem wigertGlobalConst_def : wigertGlobalConst = 400 :=
  PaperLib.Nat.wigertGlobalConst_eq

/-- Explicit Wigert divisor bound for `x ≥ wigertThreshold`:
`(x.divisors.card : ℝ) ≤ Real.exp ((4 / 5) * Real.log x / Real.log (Real.log x))`. -/
theorem card_divisors_le_exp_four_fifths_log_div_log_log {x : ℕ} (hx : wigertThreshold ≤ x) :
    (x.divisors.card : ℝ) ≤
      Real.exp ((4 / 5 : ℝ) * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
  PaperLib.Nat.card_divisors_le_exp_four_fifths_log_div_log_log hx

/-- Global all-`x ≥ 3` Wigert-type divisor bound with explicit constant `wigertGlobalConst = 400`:
`(x.divisors.card : ℝ) ≤ Real.exp (wigertGlobalConst * Real.log x / Real.log (Real.log x))`. -/
theorem card_divisors_le_exp_global {x : ℕ} (hx : 3 ≤ x) :
    (x.divisors.card : ℝ) ≤
      Real.exp (wigertGlobalConst * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
  PaperLib.Nat.card_divisors_le_exp_global hx

/-- Small-`ℓ` counterexample to the unguarded divisor-embedding lower bound at `ℓ = 2`, `ℓ' = 2`,
and `M' = 4 * M`: for every `c > 0`, there exists `M ≥ 2048` such that every pair `A : Fin 2 → ℕ`
in `[1, M]` embeds into a two-term positive arithmetic progression `b + d, b + 2 * d` in `[1, 4M]`
while both `ℓ' < M ^ c` and `M' < M ^ (log (log M))`. -/
theorem ap_divisor_embedding_counterexample_ell_two {c : ℝ} (hc : 0 < c) :
    ∃ M : ℕ, 2048 ≤ M ∧
      let ℓ' : ℕ := 2
      let M' : ℕ := 4 * M
      (∀ A : Fin 2 → ℕ, (∀ i, 1 ≤ A i ∧ A i ≤ M) →
        ∃ b d : ℕ, 1 ≤ b ∧ 1 ≤ d ∧
          let A' : Fin 2 → ℕ := fun j ↦ b + (j.val + 1) * d
          (∀ j, 1 ≤ A' j ∧ A' j ≤ M') ∧ (∀ i : Fin 2, ∃ j : Fin 2, A i ∣ A' j)) ∧
      (ℓ' : ℝ) < (M : ℝ) ^ c ∧
      (M' : ℝ) < (M : ℝ) ^ (Real.log (Real.log (M : ℝ))) := by
  let M : ℕ := max 2048 (⌊(2 : ℝ) ^ (1 / c)⌋₊ + 1)
  have hM2048 : 2048 ≤ M := le_max_left _ _
  refine ⟨M, hM2048, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨hA0_pos, hA0_le⟩ := hA 0; obtain ⟨hA1_pos, hA1_le⟩ := hA 1
    let X : ℕ := ((3 * M) / A 0) * A 0; let Y : ℕ := ((4 * M) / A 1) * A 1
    have hX_le : X ≤ 3 * M := Nat.div_mul_le_self (3 * M) (A 0)
    have hX_gt : 2 * M < X := by
      have := Nat.mod_lt (3 * M) hA0_pos; have := Nat.div_add_mod (3 * M) (A 0)
      have : X = A 0 * ((3 * M) / A 0) := mul_comm _ _; omega
    have hY_le : Y ≤ 4 * M := Nat.div_mul_le_self (4 * M) (A 1)
    have hY_gt : 3 * M < Y := by
      have := Nat.mod_lt (4 * M) hA1_pos; have := Nat.div_add_mod (4 * M) (A 1)
      have : Y = A 1 * ((4 * M) / A 1) := mul_comm _ _; omega
    let b : ℕ := 2 * X - Y; let d : ℕ := Y - X
    refine ⟨b, d, by dsimp [b]; omega, by dsimp [d]; omega,
      fun j ↦ by fin_cases j <;> dsimp [b, d] <;> omega, fun i ↦ ?_⟩
    fin_cases i
    · refine ⟨0, ?_⟩
      change A 0 ∣ b + (0 + 1) * d
      rw [show b + (0 + 1) * d = X by dsimp [b, d]; omega]
      exact dvd_mul_left (A 0) ((3 * M) / A 0)
    · refine ⟨1, ?_⟩
      change A 1 ∣ b + (1 + 1) * d
      rw [show b + (1 + 1) * d = Y by dsimp [b, d]; omega]
      exact dvd_mul_left (A 1) ((4 * M) / A 1)
  · have hlt : (2 : ℝ) ^ (1 / c) < (M : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast le_max_right 2048 _)
    calc ((2 : ℕ) : ℝ) = ((2 : ℝ) ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc.ne', Real.rpow_one]; norm_num
      _ < (M : ℝ) ^ c := Real.rpow_lt_rpow (by positivity) hlt hc
  · have hM_real : (2048 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2048
    have hlogM : (7.5 : ℝ) < Real.log (M : ℝ) := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2048) hM_real
      rw [show (2048 : ℝ) = 2 ^ (11 : ℕ) by norm_num, Real.log_pow] at h1
      push_cast at h1; linarith [Real.log_two_gt_d9]
    have hloglogM : (2 : ℝ) < Real.log (Real.log (M : ℝ)) := by
      have he2 : Real.exp 2 < (7.5 : ℝ) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
      have h1 := Real.log_lt_log (Real.exp_pos 2) (he2.trans hlogM)
      rwa [Real.log_exp] at h1
    have h4M_lt : ((4 * M : ℕ) : ℝ) < (M : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; nlinarith
    exact h4M_lt.trans (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hloglogM)

/-- Exact finite double-counting inequality for divisor embeddings into arithmetic progressions:
for all `ℓ, M, M'` and `1 ≤ ℓ'`, if every `A : Fin ℓ → {1, ..., M}` embeds by divisibility into
some arithmetic progression `A' : Fin ℓ' → {1, ..., M'}`, then
`M ^ ℓ ≤ (M') ^ 2 * (ℓ' * max_{1 ≤ x ≤ M'} τ(x)) ^ ℓ`. -/
theorem ap_divisor_embedding_card_le {ℓ ℓ' M M' : ℕ} (hℓ' : 1 ≤ ℓ')
    (hemb : ∀ A : Fin ℓ → ℕ, (∀ i, 1 ≤ A i ∧ A i ≤ M) →
      ∃ A' : Fin ℓ' → ℕ,
        (∃ b d : ℤ, ∀ j : Fin ℓ', (A' j : ℤ) = b + ((j.val + 1 : ℕ) : ℤ) * d) ∧
        (∀ j, 1 ≤ A' j ∧ A' j ≤ M') ∧ (∀ i, ∃ j, A i ∣ A' j)) :
    M ^ ℓ ≤ (M') ^ 2 * (ℓ' * ((Finset.Icc 1 M').sup fun x ↦ x.divisors.card)) ^ ℓ := by
  classical
  let Dmax : ℕ := (Finset.Icc 1 M').sup fun x ↦ x.divisors.card
  let dom : Finset (Fin ℓ → ℕ) := Fintype.piFinset fun _ : Fin ℓ ↦ Finset.Icc 1 M
  have hdom_card : dom.card = M ^ ℓ := by
    rw [Fintype.card_piFinset_const, Nat.card_Icc, Nat.add_sub_cancel]
  let apVal (a₁ a₂ : ℕ) (j : Fin ℓ') : ℕ :=
    ((a₁ : ℤ) + (j.val : ℤ) * ((a₂ : ℤ) - (a₁ : ℤ))).toNat
  let termDivs (p : ℕ × ℕ) (j : Fin ℓ') : Finset ℕ :=
    if apVal p.1 p.2 j ≤ M' then (apVal p.1 p.2 j).divisors else ∅
  let apDivSet (p : ℕ × ℕ) : Finset ℕ := (Finset.univ : Finset (Fin ℓ')).biUnion (termDivs p)
  let params : Finset (ℕ × ℕ) := Finset.Icc 1 M' ×ˢ Finset.Icc 1 M'
  let cover : Finset (Fin ℓ → ℕ) :=
    params.biUnion fun p ↦ Fintype.piFinset fun _ : Fin ℓ ↦ apDivSet p
  have hsub : dom ⊆ cover := by
    intro A hA
    obtain ⟨A', ⟨b, d, hAP⟩, hA'_bounds, hdvd⟩ :=
      hemb A fun i ↦ Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hA) i)
    let j0 : Fin ℓ' := ⟨0, by omega⟩
    let a₁ : ℕ := A' j0
    let a₂ : ℕ := if h2 : 1 < ℓ' then A' ⟨1, h2⟩ else a₁
    have hp_mem : (a₁, a₂) ∈ params := by
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hA'_bounds j0), ?_⟩
      dsimp [a₂]; split_ifs with h2
      · exact Finset.mem_Icc.mpr (hA'_bounds ⟨1, h2⟩)
      · exact Finset.mem_Icc.mpr (hA'_bounds j0)
    have hval_eq : ∀ j : Fin ℓ', apVal a₁ a₂ j = A' j := by
      intro j; dsimp [apVal]
      by_cases h2 : 1 < ℓ'
      · have ha₁ : (a₁ : ℤ) = b + 1 * d := by simpa [a₁, j0] using hAP j0
        have ha₂ : (a₂ : ℤ) = b + 2 * d := by simpa [a₂, h2] using hAP ⟨1, h2⟩
        rw [show (a₁ : ℤ) + (j.val : ℤ) * ((a₂ : ℤ) - (a₁ : ℤ)) = (A' j : ℤ) by
          rw [ha₁, ha₂, hAP j]; push_cast; ring]
        exact Int.toNat_natCast (A' j)
      · have hj0 : j = j0 := Fin.ext (by omega)
        subst hj0; simp [a₁, j0]
    refine Finset.mem_biUnion.mpr ⟨(a₁, a₂), hp_mem, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    obtain ⟨j, hij⟩ := hdvd i
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    dsimp [termDivs]; rw [hval_eq j]
    split_ifs with hle
    · exact Nat.mem_divisors.mpr ⟨hij, by have := (hA'_bounds j).1; omega⟩
    · exact absurd (hA'_bounds j).2 hle
  have hcover_card : cover.card ≤ (M') ^ 2 * (ℓ' * Dmax) ^ ℓ := by
    have hfiber : ∀ p ∈ params,
        (Fintype.piFinset fun _ : Fin ℓ ↦ apDivSet p).card ≤ (ℓ' * Dmax) ^ ℓ := by
      intro p _
      rw [Fintype.card_piFinset_const]
      refine Nat.pow_le_pow_left ?_ ℓ
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin ℓ')), (termDivs p j).card ≤ Dmax := by
        intro j _; dsimp [termDivs]
        split_ifs with hle
        · by_cases hpos : 1 ≤ apVal p.1 p.2 j
          · exact Finset.le_sup (f := fun x ↦ x.divisors.card) (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
          · simp [show apVal p.1 p.2 j = 0 by omega]
        · simp
      simpa [apDivSet] using
        Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin ℓ')) (termDivs p) Dmax hterm
    calc cover.card ≤ params.card * (ℓ' * Dmax) ^ ℓ :=
          Finset.card_biUnion_le_card_mul params _ _ hfiber
      _ = (M') ^ 2 * (ℓ' * Dmax) ^ ℓ := by simp [params, Nat.card_Icc, sq]
  rw [← hdom_card]
  exact (Finset.card_le_card hsub).trans hcover_card

/-- Sharp repaired counting lower bound for divisor embeddings into arithmetic progressions:
for all `M ≥ wigertThreshold`, all `ℓ ≥ ⌈20 * Real.log (Real.log M)⌉₊`, and all `1 ≤ ℓ'`,
`1 ≤ M'`, if every `A : Fin ℓ → {1, ..., M}` embeds by divisibility into some length-`ℓ'`
arithmetic progression in `{1, ..., M'}`, then either `(M : ℝ) ^ (1 / 10 : ℝ) ≤ ℓ'` or
`(M : ℝ) ^ (Real.log (Real.log M)) ≤ M'`. -/
theorem ap_divisor_embedding_lower_bound {ℓ ℓ' M M' : ℕ}
    (hM : wigertThreshold ≤ M)
    (hℓ : ⌈20 * Real.log (Real.log (M : ℝ))⌉₊ ≤ ℓ)
    (hℓ' : 1 ≤ ℓ') (hM' : 1 ≤ M')
    (hemb : ∀ A : Fin ℓ → ℕ, (∀ i, 1 ≤ A i ∧ A i ≤ M) →
      ∃ A' : Fin ℓ' → ℕ,
        (∃ b d : ℤ, ∀ j : Fin ℓ', (A' j : ℤ) = b + ((j.val + 1 : ℕ) : ℤ) * d) ∧
        (∀ j, 1 ≤ A' j ∧ A' j ≤ M') ∧ (∀ i, ∃ j, A i ∣ A' j)) :
    (M : ℝ) ^ (1 / 10 : ℝ) ≤ (ℓ' : ℝ) ∨ (M : ℝ) ^ (Real.log (Real.log (M : ℝ))) ≤ (M' : ℝ) := by
  have hloglog400 : ∀ {x : ℕ}, wigertThreshold ≤ x →
      (400 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
    intro x hx; rw [wigertThreshold_def] at hx
    have hx_ge : Real.exp (Real.exp 400) ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hx)
    have h1 := Real.log_le_log (Real.exp_pos _) hx_ge; rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hu400 : (400 : ℝ) ≤ Real.log (Real.log (M : ℝ)) := hloglog400 hM
  have hM_ge : Real.exp (Real.exp 400) ≤ (M : ℝ) := by
    have hx := hM; rw [wigertThreshold_def] at hx
    exact (Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by
      linarith [Real.add_one_le_exp (Real.exp 400), Real.exp_pos (400 : ℝ)]
    exact_mod_cast this.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hM_ge
    rw [Real.log_exp] at h1; linarith [Real.exp_pos (400 : ℝ)]
  have hℓ_pos : 1 ≤ ℓ := by
    have := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
      (by linarith : (0 : ℝ) < 20 * Real.log (Real.log (M : ℝ)))).ne'
    omega
  have hMM' : M ≤ M' := by
    obtain ⟨A', _, hA'_b, hdvd⟩ := hemb (fun _ ↦ M) (fun _ ↦ ⟨hM1, le_refl M⟩)
    obtain ⟨j, hMj⟩ := hdvd ⟨0, by omega⟩
    exact (Nat.le_of_dvd (hA'_b j).1 hMj).trans (hA'_b j).2
  have hM'_ge : wigertThreshold ≤ M' := hM.trans hMM'
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
  have hu'_400 := hloglog400 hM'_ge
  by_cases hbig : (M : ℝ) ^ (Real.log (Real.log (M : ℝ))) ≤ (M' : ℝ)
  · exact Or.inr hbig
  · left
    push Not at hbig
    set u' : ℝ := Real.log (Real.log (M' : ℝ))
    have hDmax_le :
        (((Finset.Icc 1 M').sup fun x ↦ x.divisors.card : ℕ) : ℝ) ≤
          Real.exp ((4 / 5 : ℝ) * Real.log (M' : ℝ) / u') := by
      obtain ⟨x, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 M')
        ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hM'⟩⟩ (fun x ↦ x.divisors.card)
      rw [hx_eq]; exact PaperLib.Nat.card_divisors_le_exp_of_le (Finset.mem_Icc.mp hx_mem).2 hM'_ge
    have hcount_r : ((M : ℝ) ^ ℓ) ≤
        (M' : ℝ) ^ 2 *
          ((ℓ' : ℝ) * (((Finset.Icc 1 M').sup fun x ↦ x.divisors.card : ℕ) : ℝ)) ^ ℓ := by
      exact_mod_cast ap_divisor_embedding_card_le hℓ' hemb
    have hlogM'_lt : Real.log (M' : ℝ) < Real.log (Real.log (M : ℝ)) * Real.log (M : ℝ) := by
      have h1 := Real.log_lt_log hM'_pos hbig; rwa [Real.log_rpow hM_pos] at h1
    have hloglogM'_ge : Real.log (Real.log (M : ℝ)) ≤ u' :=
      Real.log_le_log hlogM_pos (Real.log_le_log hM_pos (by exact_mod_cast hMM'))
    have hD_log : (4 / 5 : ℝ) * Real.log (M' : ℝ) / u' ≤ (4 / 5 : ℝ) * Real.log (M : ℝ) := by
      rw [div_le_iff₀ (by linarith : 0 < u')]
      have := mul_le_mul_of_nonneg_left hloglogM'_ge
        (by positivity : 0 ≤ (4 / 5 : ℝ) * Real.log (M : ℝ))
      linarith
    have hrhs_le : (M : ℝ) ^ ℓ ≤
        (M' : ℝ) ^ 2 * ((ℓ' : ℝ) * Real.exp ((4 / 5 : ℝ) * Real.log (M : ℝ))) ^ ℓ :=
      hcount_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (hDmax_le.trans (Real.exp_le_exp.mpr hD_log)) (by positivity)) ℓ)
        (by positivity))
    have hlog_ineq : (ℓ : ℝ) * Real.log (M : ℝ) ≤
        2 * Real.log (M' : ℝ) +
          (ℓ : ℝ) * (Real.log (ℓ' : ℝ) + (4 / 5 : ℝ) * Real.log (M : ℝ)) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (M : ℝ) ^ ℓ) hrhs_le
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_exp] at h1
      linarith
    have hℓ_ge : 20 * Real.log (Real.log (M : ℝ)) ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hℓ)
    have h2M'_le : 2 * Real.log (M' : ℝ) ≤ (1 / 10 : ℝ) * (ℓ : ℝ) * Real.log (M : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : 2 * Real.log (Real.log (M : ℝ)) ≤
        (1 / 10 : ℝ) * (ℓ : ℝ)) hlogM_pos.le
      linarith
    have hlog_ℓ' : (1 / 10 : ℝ) * Real.log (M : ℝ) ≤ Real.log (ℓ' : ℝ) :=
      le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (ℓ : ℝ))
    rw [Real.rpow_def_of_pos hM_pos]
    calc Real.exp (Real.log (M : ℝ) * (1 / 10 : ℝ))
        ≤ Real.exp (Real.log (ℓ' : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (ℓ' : ℝ) := Real.exp_log (by positivity)

end WigertAndDivisorEmbedding

end Papers.arxiv_2511_10851
