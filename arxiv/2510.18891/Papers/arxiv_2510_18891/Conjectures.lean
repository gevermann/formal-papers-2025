module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Primes in LCM
   recurrences", arXiv:2510.18891 (v3), https://arxiv.org/abs/2510.18891v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18891.Basic
public import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution

import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Conditional Results Beyond Density One and the Three Conjectures

Formalization of Section 7 of Benoît Cloitre, *Primes in LCM
recurrences* (`arXiv:2510.18891v3`), covering the conditional disappearance of large-prime
obstructions under Elliott–Halberstam, the three open conjectures
`\label{conj:SQ2}`, and `\label{conj:DS}` with concrete small-prime witnesses
and quadratic-residue characterization, and the conditional elimination of
cases (C1), (C3), and eventually all composite multiplicative increments `b_n` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_18891.eventually_no_large_prime_sq_or_two_large_of_gt_half`,
  `Papers.arxiv_2510_18891.exists_no_large_prime_sq_or_two_large_of_gt_half`,
  `Papers.arxiv_2510_18891.exists_eh_threshold_large_prime_empty_and_bv_bound`: threshold
  disappearance of squared-large-prime and two-large-prime obstructions above
  `Q_{\mathrm{EH}}(x) = x^\vartheta / (\log x)^B` for `\vartheta > 1 / 2`, paired with the
  Elliott–Halberstam average bound `Nat.ElliottHalberstamAt ϑ`.
- `Papers.arxiv_2510_18891.ConjectureSQ2`,
  `Papers.arxiv_2510_18891.primeCountingMod_sq_five_lt_two`,
  `Papers.arxiv_2510_18891.primeCountingMod_sq_thirteen_lt_two`,
  `Papers.arxiv_2510_18891.primeCountingMod_sq_seventeen_ge_three`,
  `Papers.arxiv_2510_18891.oneHitStock_ge_two_of_conjectureSQ2`,
  `Papers.arxiv_2510_18891.oneHitDeficit_eq_zero_of_sq_dvd_of_conjectureSQ2`: square-window
  second-prime conjecture `\pi(p^2; p, -1) \ge 2` for primes `p \ge 17`, sharpness witnesses at
  `p = 5, 13, 17`, and conditional elimination of case (C1).
- `Papers.arxiv_2510_18891.squareWindowRatio`,
  `Papers.arxiv_2510_18891.chebyshevModFourAvg`, `Papers.arxiv_2510_18891.ConjectureCB`,
  `Papers.arxiv_2510_18891.isSquare_neg_one_zmod_iff`: square-window ratio `R_p`, mod-`4`
  Chebyshev bias conjecture, and quadratic-residue characterization
  `-1 \in (\mathbb{Z}/p\mathbb{Z})^{\times 2} \iff p \equiv 1 \pmod 4`.
- `Papers.arxiv_2510_18891.ConjectureDSAt`, `Papers.arxiv_2510_18891.ConjectureDS`,
  `Papers.arxiv_2510_18891.exists_oneHitDeficit_eq_zero_of_conjectureDSAt`,
  `Papers.arxiv_2510_18891.exists_eventually_lcmInc_prime_or_one_of_conjectureDSAt`: pointwise
  divisor progression error conjecture at level `\vartheta \in (0, 1)`, conditional vanishing of
  the `1`-hit deficit up to `n^\vartheta / (\log n)^B`, and eventual implication of
  `MainConjecture` when `\vartheta \in (1 / 2, 1)`.

## Source correspondence

- `Primes_LCM_V3.tex` (`arXiv:2510.18891v3`, Section 7):
  - `\label{prop:EH}`: `eventually_no_large_prime_sq_or_two_large_of_gt_half`,
    `exists_no_large_prime_sq_or_two_large_of_gt_half`,
    `exists_eh_threshold_large_prime_empty_and_bv_bound`,
    `exists_eh_threshold_large_prime_empty_and_bv_bound_of_conjecture`.
  - `\label{conj:SQ2}`: `ConjectureSQ2`, `conjectureSQ2_def`, `conjectureSQ2_iff`,
    `primeCountingMod_sq_five_eq_one`, `primeCountingMod_sq_five_lt_two`,
    `primeCountingMod_sq_thirteen_eq_one`, `primeCountingMod_sq_thirteen_lt_two`,
    `primeCountingMod_sq_seventeen_ge_three`, `oneHitStock_ge_two_of_conjectureSQ2`,
    `oneHitDeficit_eq_zero_of_sq_dvd_of_conjectureSQ2`,
    `oneHitDeficit_eq_zero_of_factorization_eq_two_of_conjectureSQ2`.
  - `\label{rem:cramer}` and `\label{conj:CB}`: `squareWindowRatio`, `chebyshevModFourAvg`,
    `ConjectureCB`, `isSquare_neg_one_zmod_iff`, `isSquare_neg_one_zmod_iff_modEq`.
  - `\label{conj:DS}` and eventual `MainConjecture`: `ConjectureDSAt`, `ConjectureDS`,
    `ConjectureDSAt.mono`, `exists_oneHitDeficit_eq_zero_of_conjectureDSAt`,
    `exists_two_large_primes_of_not_one_or_prime_of_conjectureSQ2_of_conjectureDSAt_half`,
    `exists_eventually_lcmInc_prime_or_one_of_conjectureDSAt`,
    `exists_eventually_lcmInc_prime_or_one_of_conjectureDS`,
    `exists_eh_bv_and_eventually_lcmInc_prime_or_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_18891

open Finset Filter Topology

/-! ### Section 7.2: Conditional Disappearance of Large-Prime Obstructions -/

private lemma exists_threshold_eh_rpow_div_log_sq_gt {ϑ : ℝ} (hϑ : 1 / 2 < ϑ) (B : ℝ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      0 < x ^ ϑ / (Real.log x) ^ B ∧ x < (x ^ ϑ / (Real.log x) ^ B) ^ 2 := by
  let δ : ℝ := (ϑ - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨X₁, hX₁, hlog_le⟩ := Real.exists_threshold_rpow_log_le B δ hδ
  have hX₁_ge2 : 2 ≤ X₁ :=
    (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20))).trans hX₁
  refine ⟨X₁, hX₁_ge2, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := (by linarith [hX₁_ge2.trans hx] : 1 < x)
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlogB_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hlogx_pos B
  have hQ_pos : 0 < x ^ ϑ / (Real.log x) ^ B :=
    div_pos (Real.rpow_pos_of_pos hx_pos ϑ) hlogB_pos
  have hxδ_gt1 : 1 < x ^ δ := Real.one_lt_rpow hx1 hδ
  have hlogB_lt : (Real.log x) ^ B < x ^ (ϑ - 1 / 2) := by
    calc (Real.log x) ^ B ≤ x ^ δ := hlog_le x hx
      _ = x ^ δ * 1 := (mul_one _).symm
      _ < x ^ δ * x ^ δ := mul_lt_mul_of_pos_left hxδ_gt1 (Real.rpow_pos_of_pos hx_pos δ)
      _ = x ^ (ϑ - 1 / 2) := by
          rw [← Real.rpow_add hx_pos]; congr 1; dsimp [δ]; ring
  have hsqrt_lt : Real.sqrt x < x ^ ϑ / (Real.log x) ^ B := by
    rw [lt_div_iff₀ hlogB_pos, Real.sqrt_eq_rpow]
    calc x ^ (1 / 2 : ℝ) * (Real.log x) ^ B
        < x ^ (1 / 2 : ℝ) * x ^ (ϑ - 1 / 2) :=
          mul_lt_mul_of_pos_left hlogB_lt (Real.rpow_pos_of_pos hx_pos _)
      _ = x ^ ϑ := by rw [← Real.rpow_add hx_pos]; congr 1; ring
  have hsq_gt : x < (x ^ ϑ / (Real.log x) ^ B) ^ 2 := by
    calc x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
      _ < (x ^ ϑ / (Real.log x) ^ B) ^ 2 :=
          pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg x) (by norm_num)
  exact ⟨hQ_pos, hsq_gt⟩

/-- Unconditional threshold disappearance of large-prime obstruction sets (explicit `X₀` form):
for `\vartheta > 1 / 2` and any `B : ℝ`, for all sufficiently large `x`, no positive integer
`n \le x` can be divisible by `p^2` with `p > Q_{\mathrm{EH}}(x)` or by `p_1 p_2` with distinct
primes `p_1, p_2 > Q_{\mathrm{EH}}(x)`, where `Q_{\mathrm{EH}}(x) = x^\vartheta / (\log x)^B`. -/
theorem exists_no_large_prime_sq_or_two_large_of_gt_half {ϑ : ℝ} (hϑ : 1 / 2 < ϑ) (B : ℝ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      let Q_EH : ℝ := x ^ ϑ / (Real.log x) ^ B
      (∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ¬ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n) ∧
      (∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) := by
  obtain ⟨X₀, hX₀, hgt⟩ := exists_threshold_eh_rpow_div_log_sq_gt hϑ B
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  obtain ⟨hQ_pos, hx_sq⟩ := hgt x hx
  have hx_nn : 0 ≤ x := (by linarith : (0 : ℝ) ≤ 2).trans (hX₀.trans hx)
  constructor
  · rintro n hn ⟨p, _, hQp, hp2⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx_nn)
    have h1 : (x ^ ϑ / (Real.log x) ^ B) ^ 2 < (p : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hQp hQ_pos.le (by norm_num)
    have h2 : (p : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn1 hp2
    linarith
  · rintro n hn ⟨p₁, p₂, _, _, _, hQp₁, hQp₂, hp12⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnx).trans (Nat.floor_le hx_nn)
    have h1 : (x ^ ϑ / (Real.log x) ^ B) ^ 2 < (p₁ : ℝ) * (p₂ : ℝ) := by
      rw [sq]
      exact mul_lt_mul'' hQp₁ hQp₂ hQ_pos.le hQ_pos.le
    have h2 : (p₁ : ℝ) * (p₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn1 hp12
    linarith

/-- Asymptotic (`Filter.atTop`) form of the threshold disappearance of large-prime obstruction
sets above `Q_{\mathrm{EH}}(x) = x^\vartheta / (\log x)^B` when `\vartheta > 1 / 2`. -/
theorem eventually_no_large_prime_sq_or_two_large_of_gt_half {ϑ : ℝ} (hϑ : 1 / 2 < ϑ) (B : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop,
      let Q_EH : ℝ := x ^ ϑ / (Real.log x) ^ B
      (∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ¬ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n) ∧
      (∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) := by
  obtain ⟨X₀, _, hmain⟩ := exists_no_large_prime_sq_or_two_large_of_gt_half hϑ B
  exact Filter.eventually_atTop.mpr ⟨X₀, hmain⟩

/-- Conditional threshold result under Elliott–Halberstam at level `\vartheta > 1 / 2`: for every
`A > 0` and `B > 0`, there exist `C > 0` and `X₀ \ge 2` such that for all `x \ge X₀`, with
`Q_{\mathrm{EH}} = x^\vartheta / (\log x)^B`, the Bombieri–Vinogradov-type average error sum up
to `Q_{\mathrm{EH}}` is at most `C x / (\log x)^A` while both large-prime obstruction sets (squared
large primes and products of two distinct large primes) on `[1, x]` are empty. -/
theorem exists_eh_threshold_large_prime_empty_and_bv_bound {ϑ : ℝ} (hϑ : 1 / 2 < ϑ)
    (hEH : Nat.ElliottHalberstamAt ϑ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C > 0, ∃ X₀ ≥ 2, ∀ x : ℝ, X₀ ≤ x →
      let Q_EH : ℝ := x ^ ϑ / (Real.log x) ^ B
      (∑ q ∈ Finset.Icc 1 ⌊Q_EH⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C * x / (Real.log x) ^ A) ∧
      (∀ [DecidablePred (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n)],
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n) = ∅) ∧
      (∀ [DecidablePred (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)],
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
            Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) = ∅) := by
  obtain ⟨C, hC, hBV⟩ := hEH.sum_le_of_le_div_rpow_log hA hB.le
  obtain ⟨X₀, hX₀, hno⟩ := exists_no_large_prime_sq_or_two_large_of_gt_half hϑ B
  refine ⟨C, hC, X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  obtain ⟨hsq, htwo⟩ := hno x hx
  refine ⟨hBV x hx2 _ le_rfl, ?_, ?_⟩
  · intro _
    rw [Finset.filter_eq_empty_iff]
    exact hsq
  · intro _
    rw [Finset.filter_eq_empty_iff]
    exact htwo

/-- Variant of the Elliott–Halberstam threshold theorem taking `Nat.ElliottHalberstamConjecture`
and any level `\vartheta \in (1 / 2, 1)`. -/
theorem exists_eh_threshold_large_prime_empty_and_bv_bound_of_conjecture {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hEH : Nat.ElliottHalberstamConjecture)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C > 0, ∃ X₀ ≥ 2, ∀ x : ℝ, X₀ ≤ x →
      let Q_EH : ℝ := x ^ ϑ / (Real.log x) ^ B
      (∑ q ∈ Finset.Icc 1 ⌊Q_EH⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C * x / (Real.log x) ^ A) ∧
      (∀ [DecidablePred (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n)],
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n) = ∅) ∧
      (∀ [DecidablePred (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)],
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
            Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) = ∅) :=
  exists_eh_threshold_large_prime_empty_and_bv_bound hϑ.1
    (hEH.elliottHalberstamAt ⟨by linarith [hϑ.1], hϑ.2⟩) hA hB

/-! ### Section 7.3: Three Conjectures and Conditional Obstruction Elimination -/

/-- The square-window second-prime conjecture: for every prime `p \ge 17`, there are at least
two primes `q \le p^2` satisfying `q \equiv -1 \pmod p`. -/
@[expose] def ConjectureSQ2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → 2 ≤ Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1)

/-- Definitional equation for `ConjectureSQ2`. -/
lemma conjectureSQ2_def :
    ConjectureSQ2 =
      (∀ p : ℕ, p.Prime → 17 ≤ p → 2 ≤ Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1)) := rfl

/-- Characterization of `ConjectureSQ2`. -/
@[simp, grind =]
theorem conjectureSQ2_iff :
    ConjectureSQ2 ↔
      ∀ p : ℕ, p.Prime → 17 ≤ p → 2 ≤ Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1) := Iff.rfl

/-- Concrete small-prime exception witness at `p = 5`: `\pi(25; 5, -1) = 1` (only `19`). -/
theorem primeCountingMod_sq_five_eq_one :
    Nat.primeCountingMod ((5 ^ 2 : ℕ) : ℝ) 5 (-1) = 1 := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]
  decide

/-- Concrete small-prime exception witness at `p = 5`: `\pi(5^2; 5, -1) < 2`. -/
theorem primeCountingMod_sq_five_lt_two :
    Nat.primeCountingMod ((5 ^ 2 : ℕ) : ℝ) 5 (-1) < 2 := by
  rw [primeCountingMod_sq_five_eq_one]
  norm_num

/-- Concrete small-prime exception witness at `p = 13`: `\pi(169; 13, -1) = 1` (only `103`). -/
theorem primeCountingMod_sq_thirteen_eq_one :
    Nat.primeCountingMod ((13 ^ 2 : ℕ) : ℝ) 13 (-1) = 1 := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]
  have hset : (Finset.Icc 1 (13 ^ 2)).filter
      (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -1 [ZMOD ((13 : ℕ) : ℤ)]) = {103} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq1, hq169⟩, hqp, hmod⟩
      have hdvd : (13 : ℤ) ∣ (q : ℤ) + 1 := by
        have hd := Int.ModEq.dvd hmod.symm
        have heq : (q : ℤ) - (-1 : ℤ) = (q : ℤ) + 1 := by ring
        rwa [heq] at hd
      have h13_dvd : 13 ∣ q + 1 := by exact_mod_cast hdvd
      rcases h13_dvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hk13 : k ≤ 13 := by omega
      have hq_eq : q = 13 * k - 1 := by omega
      interval_cases k <;>
        (norm_num at hq_eq; subst hq_eq; first | rfl | exact absurd hqp (by norm_num))
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
      decide
  rw [hset, Finset.card_singleton]

/-- Concrete small-prime exception witness at `p = 13`: `\pi(13^2; 13, -1) < 2`. -/
theorem primeCountingMod_sq_thirteen_lt_two :
    Nat.primeCountingMod ((13 ^ 2 : ℕ) : ℝ) 13 (-1) < 2 := by
  rw [primeCountingMod_sq_thirteen_eq_one]
  norm_num

/-- Concrete threshold witness at `p = 17`: `3 \le \pi(17^2; 17, -1)` via `67, 101, 271`. -/
theorem primeCountingMod_sq_seventeen_ge_three :
    3 ≤ Nat.primeCountingMod ((17 ^ 2 : ℕ) : ℝ) 17 (-1) := by
  rw [Nat.primeCountingMod_def, Nat.floor_natCast]
  have hsub : ({67, 101, 271} : Finset ℕ) ⊆ (Finset.Icc 1 (17 ^ 2)).filter
      (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -1 [ZMOD ((17 : ℕ) : ℤ)]) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩,
        by norm_num, by decide⟩
  have hcard : ({67, 101, 271} : Finset ℕ).card = 3 := by decide
  exact hcard ▸ Finset.card_le_card hsub

/-- Conditional `1`-hit stock lower bound under `ConjectureSQ2`: for every prime `p \ge 17` and
every `n \ge 1` divisible by `p^2`, `2 \le S^{(1)}_p(n - 1)`. -/
theorem oneHitStock_ge_two_of_conjectureSQ2 (hSQ2 : ConjectureSQ2) {p n : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hn : 1 ≤ n) (hp2 : p ^ 2 ∣ n) :
    2 ≤ oneHitStock p (n - 1) := by
  have hp2_le_n : p ^ 2 ≤ n := Nat.le_of_dvd hn hp2
  have hmono : oneHitStock p (p ^ 2 - 1) ≤ oneHitStock p (n - 1) :=
    oneHitStock_mono p (Nat.sub_le_sub_right hp2_le_n 1)
  have hndvd4 : ¬ p ∣ 4 := fun h4 ↦ by
    have := Nat.le_of_dvd (by decide) h4
    omega
  have hstock_eq : oneHitStock p (p ^ 2 - 1) =
      Nat.primeCountingMod ((p ^ 2 - 1 : ℕ) : ℝ) p (-1) :=
    oneHitStock_eq_primeCountingMod_of_not_dvd_four hndvd4 (p ^ 2 - 1)
  have hpi_eq : Nat.primeCountingMod ((p ^ 2 - 1 : ℕ) : ℝ) p (-1) =
      Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1) := by
    rw [Nat.primeCountingMod_def, Nat.primeCountingMod_def, Nat.floor_natCast, Nat.floor_natCast]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hq1, hq_le⟩, hqp, hmod⟩
      exact ⟨⟨hq1, hq_le.trans (Nat.sub_le _ 1)⟩, hqp, hmod⟩
    · rintro ⟨⟨hq1, hq_le⟩, hqp, hmod⟩
      refine ⟨⟨hq1, ?_⟩, hqp, hmod⟩
      have hq_ne : q ≠ p ^ 2 := by
        intro hq_sq
        rw [hq_sq, sq] at hqp
        exact Nat.not_prime_mul hp.ne_one hp.ne_one hqp
      omega
  have h2 : 2 ≤ Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1) := hSQ2 p hp hp17
  omega

/-- Conditional elimination of case (C1) under `ConjectureSQ2`: for any prime `p \ge 17` and any
`n \ge 1` with `p^2 \mid n` and `v_p(n) \le 2`, the `1`-hit deficit `\delta^{(1)}_p(n)` vanishes. -/
theorem oneHitDeficit_eq_zero_of_sq_dvd_of_conjectureSQ2 (hSQ2 : ConjectureSQ2) {p n : ℕ}
    (hp : p.Prime) (hp17 : 17 ≤ p) (hn : 1 ≤ n) (hp2 : p ^ 2 ∣ n)
    (hfac : n.factorization p ≤ 2) :
    oneHitDeficit p n = 0 := by
  have hstock := oneHitStock_ge_two_of_conjectureSQ2 hSQ2 hp hp17 hn hp2
  rw [oneHitDeficit_def]
  omega

/-- Exact-square version of case (C1) elimination under `ConjectureSQ2`: if `p \ge 17` is prime
and `v_p(n) = 2`, then `\delta^{(1)}_p(n) = 0`. -/
theorem oneHitDeficit_eq_zero_of_factorization_eq_two_of_conjectureSQ2 (hSQ2 : ConjectureSQ2)
    {p n : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (hfac : n.factorization p = 2) :
    oneHitDeficit p n = 0 := by
  have hn0 : n ≠ 0 := fun h0 ↦ by rw [h0, Nat.factorization_zero] at hfac; simp at hfac
  have hp2 : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  exact oneHitDeficit_eq_zero_of_sq_dvd_of_conjectureSQ2 hSQ2 hp hp17 (Nat.pos_of_ne_zero hn0)
    hp2 hfac.le

/-- The square-window prime count ratio
`R_p = \pi(p^2; p, -1) / (p / (2 \log p))`. -/
@[expose] noncomputable def squareWindowRatio (p : ℕ) : ℝ :=
  (Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1) : ℝ) / ((p : ℝ) / (2 * Real.log p))

/-- Definitional equation for `squareWindowRatio`. -/
lemma squareWindowRatio_def (p : ℕ) :
    squareWindowRatio p =
      (Nat.primeCountingMod ((p ^ 2 : ℕ) : ℝ) p (-1) : ℝ) / ((p : ℝ) / (2 * Real.log p)) := rfl

/-- Nonnegativity of `squareWindowRatio p` for all `p : ℕ`. -/
lemma squareWindowRatio_nonneg (p : ℕ) : 0 ≤ squareWindowRatio p := by
  rw [squareWindowRatio_def]
  refine div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) ?_)
  exact mul_nonneg zero_le_two (Real.log_natCast_nonneg p)

/-- The mod-`4` average of the square-window ratios `R_p` over odd primes `3 \le p \le P` with
`p \equiv r \pmod 4`. -/
@[expose] noncomputable def chebyshevModFourAvg (P : ℝ) (r : ℤ) : ℝ :=
  (∑ p ∈ (Finset.Icc 3 ⌊P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD 4]),
    squareWindowRatio p) / (Nat.primeCountingMod P 4 r : ℝ)

/-- Definitional equation for `chebyshevModFourAvg`. -/
lemma chebyshevModFourAvg_def (P : ℝ) (r : ℤ) :
    chebyshevModFourAvg P r =
      (∑ p ∈ (Finset.Icc 3 ⌊P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD 4]),
        squareWindowRatio p) / (Nat.primeCountingMod P 4 r : ℝ) := rfl

/-- Nonnegativity of `chebyshevModFourAvg P r`. -/
lemma chebyshevModFourAvg_nonneg (P : ℝ) (r : ℤ) : 0 ≤ chebyshevModFourAvg P r := by
  rw [chebyshevModFourAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun p _ ↦ squareWindowRatio_nonneg p) (Nat.cast_nonneg _)

/-- For `r \in \{1, 3\}`, every prime `p \equiv r \pmod 4` is odd (`p \ge 3`), so filtering
`Finset.Icc 3 ⌊P⌋₊` coincides with filtering `Finset.Icc 1 ⌊P⌋₊`. -/
lemma prime_mod_four_filter_Icc_three_eq_Icc_one {P : ℝ} {r : ℤ} (hr : r = 1 ∨ r = 3) :
    (Finset.Icc 3 ⌊P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD 4]) =
      (Finset.Icc 1 ⌊P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD 4]) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp3, hpP⟩, hqp, hmod⟩
    exact ⟨⟨by omega, hpP⟩, hqp, hmod⟩
  · rintro ⟨⟨_, hpP⟩, hqp, hmod⟩
    have hp2_ne : p ≠ 2 := by
      rintro rfl
      rcases hr with rfl | rfl
      · exact absurd hmod (by decide)
      · exact absurd hmod (by decide)
    have hp3 : 3 ≤ p := by
      rcases hqp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2_ne
      · have := hqp.two_le; omega
    exact ⟨⟨hp3, hpP⟩, hqp, hmod⟩

/-- For `r \in \{1, 3\}`, `chebyshevModFourAvg P r` equals the arithmetic mean of
`squareWindowRatio` over the primes `3 \le p \le P` with `p \equiv r \pmod 4`. -/
lemma chebyshevModFourAvg_eq_sum_div_card (P : ℝ) {r : ℤ} (hr : r = 1 ∨ r = 3) :
    let S := (Finset.Icc 3 ⌊P⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ r [ZMOD 4])
    chebyshevModFourAvg P r = (∑ p ∈ S, squareWindowRatio p) / (S.card : ℝ) := by
  intro S
  simp only [chebyshevModFourAvg_def, Nat.primeCountingMod_def, Nat.cast_ofNat]
  rw [← prime_mod_four_filter_Icc_three_eq_Icc_one hr]

/-- The Chebyshev bias conjecture for square-window ratios: for sufficiently large `P`, the
average of `R_p` over primes `3 \le p \le P` with `p \equiv 1 \pmod 4` is strictly smaller than
over `p \equiv 3 \pmod 4`, and both averages tend to `1` as `P \to \infty`. -/
@[expose] def ConjectureCB : Prop :=
  (∀ᶠ P : ℝ in Filter.atTop, chebyshevModFourAvg P 1 < chebyshevModFourAvg P 3) ∧
    Filter.Tendsto (fun P : ℝ ↦ chebyshevModFourAvg P 1) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun P : ℝ ↦ chebyshevModFourAvg P 3) Filter.atTop (nhds 1)

/-- Definitional equation for `ConjectureCB`. -/
lemma conjectureCB_def :
    ConjectureCB =
      ((∀ᶠ P : ℝ in Filter.atTop, chebyshevModFourAvg P 1 < chebyshevModFourAvg P 3) ∧
        Filter.Tendsto (fun P : ℝ ↦ chebyshevModFourAvg P 1) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun P : ℝ ↦ chebyshevModFourAvg P 3) Filter.atTop (nhds 1)) := rfl

/-- Characterization of `ConjectureCB`. -/
@[simp, grind =]
theorem conjectureCB_iff :
    ConjectureCB ↔
      (∀ᶠ P : ℝ in Filter.atTop, chebyshevModFourAvg P 1 < chebyshevModFourAvg P 3) ∧
        Filter.Tendsto (fun P : ℝ ↦ chebyshevModFourAvg P 1) Filter.atTop (nhds 1) ∧
        Filter.Tendsto (fun P : ℝ ↦ chebyshevModFourAvg P 3) Filter.atTop (nhds 1) := Iff.rfl

/-- Quadratic-residue characterization underlying Chebyshev's bias on the residue class `-1`:
for every odd prime `p`, `-1` is a square modulo `p` if and only if `p \equiv 1 \pmod 4`. -/
theorem isSquare_neg_one_zmod_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

/-- Integer-congruence form of the quadratic-residue characterization at `-1`: for every odd
prime `p`, `-1` is a square in `ZMod p` if and only if `(p : ℤ) \equiv 1 \pmod 4`. -/
theorem isSquare_neg_one_zmod_iff_modEq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSquare (-1 : ZMod p) ↔ (p : ℤ) ≡ 1 [ZMOD 4] := by
  rw [isSquare_neg_one_zmod_iff hp hp2, Int.ModEq]
  omega

/-- Level-`\vartheta` divisor-prime equidistribution conjecture: for every `A > 0`, there exist
`B > 0` and `N₀ : ℕ` such that for all `n \ge N₀` and every prime `p \mid n` with
`p \le n^\vartheta / (\log n)^B`,
`|E(n - 1; p, -1)| \le \mathrm{Li}(n) / ((p - 1) (\log n)^A)`. -/
@[expose] def ConjectureDSAt (ϑ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (n : ℝ) ^ ϑ / (Real.log n) ^ B →
      |primeModError ((n - 1 : ℕ) : ℝ) p (-1)| ≤
        TauCeti.Real.logIntegral n / (((p - 1 : ℕ) : ℝ) * (Real.log n) ^ A)

/-- Definitional equation for `ConjectureDSAt`. -/
lemma conjectureDSAt_def (ϑ : ℝ) :
    ConjectureDSAt ϑ =
      (∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (n : ℝ) ^ ϑ / (Real.log n) ^ B →
          |primeModError ((n - 1 : ℕ) : ℝ) p (-1)| ≤
            TauCeti.Real.logIntegral n / (((p - 1 : ℕ) : ℝ) * (Real.log n) ^ A)) := rfl

/-- Characterization of `ConjectureDSAt`. -/
@[simp, grind =]
theorem conjectureDSAt_iff (ϑ : ℝ) :
    ConjectureDSAt ϑ ↔
      ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (n : ℝ) ^ ϑ / (Real.log n) ^ B →
          |primeModError ((n - 1 : ℕ) : ℝ) p (-1)| ≤
            TauCeti.Real.logIntegral n / (((p - 1 : ℕ) : ℝ) * (Real.log n) ^ A) := Iff.rfl

/-- Monotonicity of `ConjectureDSAt`: if level `\vartheta_2` holds and
`\vartheta_1 \le \vartheta_2`, then level `\vartheta_1` holds. -/
theorem ConjectureDSAt.mono {ϑ₁ ϑ₂ : ℝ} (h : ϑ₁ ≤ ϑ₂) (h₂ : ConjectureDSAt ϑ₂) :
    ConjectureDSAt ϑ₁ := by
  intro A hA
  obtain ⟨B, hB, N₀, hbound⟩ := h₂ A hA
  refine ⟨B, hB, max N₀ 1, fun n hn p hp hpdvd hp_le ↦ ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hpow : (n : ℝ) ^ ϑ₁ ≤ (n : ℝ) ^ ϑ₂ := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hlogB_nn : 0 ≤ (Real.log n) ^ B := Real.rpow_nonneg (Real.log_natCast_nonneg n) B
  have hp_le' : (p : ℝ) ≤ (n : ℝ) ^ ϑ₂ / (Real.log n) ^ B :=
    hp_le.trans (div_le_div_of_nonneg_right hpow hlogB_nn)
  exact hbound n hn₀ p hp hpdvd hp_le'

/-- Full divisor-prime equidistribution conjecture: `ConjectureDSAt ϑ` holds for every
`\vartheta \in (0, 1)`. -/
@[expose] def ConjectureDS : Prop :=
  ∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, ConjectureDSAt ϑ

/-- Definitional equation for `ConjectureDS`. -/
lemma conjectureDS_def :
    ConjectureDS = (∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, ConjectureDSAt ϑ) := rfl

/-- Characterization of `ConjectureDS`. -/
@[simp, grind =]
theorem conjectureDS_iff :
    ConjectureDS ↔ ∀ ϑ ∈ Set.Ioo (0 : ℝ) 1, ConjectureDSAt ϑ := Iff.rfl

/-- Projection from `ConjectureDS` to `ConjectureDSAt ϑ` for `\vartheta \in (0, 1)`. -/
theorem ConjectureDS.conjectureDSAt (h : ConjectureDS) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1) :
    ConjectureDSAt ϑ :=
  h ϑ hϑ

private lemma logIntegral_le_two_mul {x : ℝ} (hx : 2 ≤ x) :
    TauCeti.Real.logIntegral x ≤ 2 * x := by
  have h1 : TauCeti.Real.logIntegral x ≤ (x - 2) / Real.log 2 := by
    rw [TauCeti.Real.logIntegral_def]
    simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := Real.half_le_log_two
  have h2 : (x - 2) / Real.log 2 ≤ 2 * x := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact h1.trans h2

/-- Conditional elimination of small and medium prime deficits at any level `\vartheta \in (0, 1)`:
under `ConjectureDSAt ϑ`, there exist `B > 0` and `N₁ \ge 2` such that for all `n \ge N₁` and every
prime divisor `p \mid n` with `p \le n^\vartheta / (\log n)^B`, the `1`-hit deficit
`\delta^{(1)}_p(n)` vanishes. -/
theorem exists_oneHitDeficit_eq_zero_of_conjectureDSAt {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ioo (0 : ℝ) 1)
    (hDS : ConjectureDSAt ϑ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (n : ℝ) ^ ϑ / (Real.log n) ^ B →
        oneHitDeficit p n = 0 := by
  obtain ⟨B, hB, N₀, hbound⟩ := hDS 2 (by norm_num)
  let δ : ℝ := (1 - ϑ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hϑ.2]
  obtain ⟨X₁, hX₁, hlog_le⟩ := Real.exists_threshold_rpow_log_le 2 δ hδ
  let X_cut : ℝ := max X₁ (max 6 ((24 : ℝ) ^ (1 / δ)))
  let N₁ : ℕ := max N₀ (Nat.ceil X_cut)
  have hN₁_ge6 : 6 ≤ N₁ := by
    have h1 : (6 : ℝ) ≤ X_cut := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : (6 : ℝ) ≤ (Nat.ceil X_cut : ℝ) := h1.trans (Nat.le_ceil X_cut)
    have h3 : 6 ≤ Nat.ceil X_cut := by exact_mod_cast h2
    exact h3.trans (le_max_right _ _)
  refine ⟨B, hB, N₁, by omega, fun n hn p hp hpdvd hp_le ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn6 : 6 ≤ n := hN₁_ge6.trans hn
  have hn_Xcut : X_cut ≤ (n : ℝ) :=
    (Nat.le_ceil X_cut).trans (by exact_mod_cast (le_max_right N₀ _).trans hn)
  have hn_X₁ : X₁ ≤ (n : ℝ) := (le_max_left _ _).trans hn_Xcut
  have hexp20 : Real.exp 20 ≤ (n : ℝ) := hX₁.trans hn_X₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge20 : 20 ≤ Real.log n := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hexp20
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlogn_ge1 : 1 ≤ Real.log n := by linarith
  have hlogB_ge1 : 1 ≤ (Real.log n) ^ B := Real.one_le_rpow hlogn_ge1 hB.le
  have hp_rpow : (p : ℝ) ≤ (n : ℝ) ^ ϑ :=
    hp_le.trans (_root_.div_le_self (Real.rpow_nonneg hn_pos.le ϑ) hlogB_ge1)
  let k : ℕ := n.factorization p
  have hk_le_log : (k : ℝ) ≤ 2 * Real.log n := by
    have hpk_le : 2 ^ k ≤ n :=
      (Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
    have hreal : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpk_le
    have hlog_pow : (k : ℝ) * Real.log 2 ≤ Real.log n := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hreal
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := Real.half_le_log_two
    nlinarith
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have := hp.two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ϑ := by
    have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    exact this.trans hp_rpow
  have h24_le : (24 : ℝ) ≤ (n : ℝ) ^ δ := by
    have hbase : (24 : ℝ) ^ (1 / δ) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hn_Xcut
    have hpow := Real.rpow_le_rpow (by positivity) hbase hδ.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have h24_log : 24 * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 - ϑ) := by
    have h1 : (Real.log n) ^ 2 ≤ (n : ℝ) ^ δ := by
      simpa [Real.rpow_natCast] using hlog_le (n : ℝ) hn_X₁
    calc 24 * (Real.log n) ^ 2 ≤ (n : ℝ) ^ δ * (n : ℝ) ^ δ :=
          mul_le_mul h24_le h1 (sq_nonneg _) (Real.rpow_nonneg hn_pos.le δ)
      _ = (n : ℝ) ^ (1 - ϑ) := by rw [← Real.rpow_add hn_pos]; congr 1; dsimp [δ]; ring
  have hterm1 : ((k : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) ≤ (n : ℝ) / (8 * Real.log n) := by
    have hk1_le : (k : ℝ) + 1 ≤ 3 * Real.log n := by linarith
    have hprod1 : ((k : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) ≤ (3 * Real.log n) * (n : ℝ) ^ ϑ :=
      mul_le_mul hk1_le hp1_le hp1_pos.le (by positivity)
    have hprod2 : (3 * Real.log n) * (n : ℝ) ^ ϑ ≤ (n : ℝ) / (8 * Real.log n) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((3 * Real.log n) * (n : ℝ) ^ ϑ) * (8 * Real.log n)
          = (24 * (Real.log n) ^ 2) * (n : ℝ) ^ ϑ := by ring
        _ ≤ (n : ℝ) ^ (1 - ϑ) * (n : ℝ) ^ ϑ :=
            mul_le_mul_of_nonneg_right h24_log (Real.rpow_nonneg hn_pos.le ϑ)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    exact hprod1.trans hprod2
  have hterm2 : TauCeti.Real.logIntegral n / (Real.log n) ^ 2 ≤ (n : ℝ) / (8 * Real.log n) := by
    have hli_ub : TauCeti.Real.logIntegral n ≤ 2 * (n : ℝ) :=
      logIntegral_le_two_mul (by exact_mod_cast (by omega : 2 ≤ n))
    calc TauCeti.Real.logIntegral n / (Real.log n) ^ 2
        ≤ (2 * (n : ℝ)) / (Real.log n) ^ 2 := div_le_div_of_nonneg_right hli_ub (sq_nonneg _)
      _ = (2 / Real.log n) * ((n : ℝ) / Real.log n) := by ring
      _ ≤ (1 / 8 : ℝ) * ((n : ℝ) / Real.log n) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hn_pos.le hlogn_pos.le)
          rw [div_le_iff₀ hlogn_pos]
          linarith
      _ = (n : ℝ) / (8 * Real.log n) := by ring
  have hli_lb : (n : ℝ) / (2 * Real.log n) ≤ TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := by
    have hn1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    have hn1_le_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hlog_n1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlog_n1_le : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n :=
      Real.log_le_log (by linarith) hn1_le_n
    have hhalf_n : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
      linarith
    calc (n : ℝ) / (2 * Real.log n)
        = ((n : ℝ) / 2) / Real.log n := by ring
      _ ≤ (((n - 1 : ℕ) : ℝ) - 2) / Real.log ((n - 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) hhalf_n hlog_n1_pos hlog_n1_le
      _ ≤ TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := TauCeti.Real.le_logIntegral hn1_ge2
  have hcomb : ((k : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) +
      TauCeti.Real.logIntegral n / (Real.log n) ^ 2 ≤
      TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := by
    calc ((k : ℝ) + 1) * ((p - 1 : ℕ) : ℝ) + TauCeti.Real.logIntegral n / (Real.log n) ^ 2
        ≤ (n : ℝ) / (8 * Real.log n) + (n : ℝ) / (8 * Real.log n) := add_le_add hterm1 hterm2
      _ = (n : ℝ) / (4 * Real.log n) := by ring
      _ ≤ (n : ℝ) / (2 * Real.log n) := by
          gcongr
          linarith
      _ ≤ TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := hli_lb
  have herr := hbound n hn0 p hp hpdvd hp_le
  rw [primeModError_def, Nat.totient_prime hp] at herr
  have herr_lb : TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) -
      TauCeti.Real.logIntegral n / (((p - 1 : ℕ) : ℝ) * (Real.log n) ^ 2) ≤
      (Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) : ℝ) := by
    have h1 := (abs_le.mp herr).1
    have h2 : ((Real.log n) ^ (2 : ℝ)) = (Real.log n) ^ (2 : ℕ) := Real.rpow_two (Real.log n)
    rw [h2] at h1
    linarith
  have hdiv_comb : (k : ℝ) + 1 ≤
      TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) -
        TauCeti.Real.logIntegral n / (((p - 1 : ℕ) : ℝ) * (Real.log n) ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hcomb hp1_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hp1_pos.ne', div_div, mul_comm (Real.log n ^ 2) _] at hdiv
    linarith
  have hpi_ge : (k : ℝ) + 1 ≤ (Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) : ℝ) :=
    hdiv_comb.trans herr_lb
  have hstock_ge : (k : ℝ) ≤ (oneHitStock p (n - 1) : ℝ) := by
    have h1 : (Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) : ℝ) ≤
        (oneHitStock p (n - 1) : ℝ) + 1 := by
      exact_mod_cast primeCountingMod_le_oneHitStock_add_one p (n - 1)
    linarith
  have hk_le_stock : k ≤ oneHitStock p (n - 1) := by exact_mod_cast hstock_ge
  rw [oneHitDeficit_def]
  exact Nat.sub_eq_zero_of_le hk_le_stock

/-- Combining `ConjectureSQ2` (eliminating case (C1)) and `ConjectureDSAt (1 / 2)` (eliminating
case (C3)) leaves only case (C2): for sufficiently large `n`, any counterexample to
`b_n \in \{1\} \cup \mathbb{P}` must be divisible by two distinct primes exceeding
`n^{1/2} / (\log n)^B`. -/
theorem exists_two_large_primes_of_not_one_or_prime_of_conjectureSQ2_of_conjectureDSAt_half
    (hSQ2 : ConjectureSQ2) (hDS : ConjectureDSAt (1 / 2)) :
    ∃ B : ℝ, 0 < B ∧ ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ¬ (lcmInc n = 1 ∨ (lcmInc n).Prime) →
        ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p₁ ∣ n ∧ p₂ ∣ n ∧
          (n : ℝ) ^ (1 / 2 : ℝ) / (Real.log n) ^ B < (p₁ : ℝ) ∧
          (n : ℝ) ^ (1 / 2 : ℝ) / (Real.log n) ^ B < (p₂ : ℝ) := by
  classical
  obtain ⟨B, hB, N₀, hN₀, hzero⟩ := exists_oneHitDeficit_eq_zero_of_conjectureDSAt
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hDS
  obtain ⟨X_B, _, hlog_le⟩ := Real.exists_threshold_rpow_log_le B (1 / 8) (by norm_num)
  let X_cut : ℝ := max X_B ((17 : ℝ) ^ (8 / 3 : ℝ))
  let N₁ : ℕ := max N₀ (Nat.ceil X_cut)
  refine ⟨B, hB, N₁, hN₀.trans (le_max_left _ _), fun n hn hnot ↦ ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN₀.trans hn₀
  have hn_Xcut : X_cut ≤ (n : ℝ) :=
    (Nat.le_ceil X_cut).trans (by exact_mod_cast (le_max_right N₀ _).trans hn)
  have hn_XB : X_B ≤ (n : ℝ) := (le_max_left _ _).trans hn_Xcut
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos hn_gt1
  have hlogB_pos : 0 < (Real.log n) ^ B := Real.rpow_pos_of_pos hlogn_pos B
  let Q : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) / (Real.log n) ^ B
  have hQ_lb : (n : ℝ) ^ (3 / 8 : ℝ) ≤ Q := by
    have hlogB_le : (Real.log n) ^ B ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hlog_le (n : ℝ) hn_XB
    dsimp [Q]
    rw [le_div_iff₀ hlogB_pos]
    calc (n : ℝ) ^ (3 / 8 : ℝ) * (Real.log n) ^ B
        ≤ (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogB_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have h17_le_Q : (17 : ℝ) ≤ Q := by
    have h17_base : (17 : ℝ) ^ (8 / 3 : ℝ) ≤ (n : ℝ) := (le_max_right _ _).trans hn_Xcut
    have h17_pow : (17 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) h17_base (by norm_num : (0 : ℝ) ≤ 3 / 8)
      rwa [← Real.rpow_mul (by norm_num), show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num,
        Real.rpow_one] at hp
    exact h17_pow.trans hQ_lb
  have hn_lt_Q3 : (n : ℝ) < Q ^ 3 := by
    have hpow3 : (n : ℝ) ^ (9 / 8 : ℝ) ≤ Q ^ 3 := by
      calc (n : ℝ) ^ (9 / 8 : ℝ) = ((n : ℝ) ^ (3 / 8 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        _ ≤ Q ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hQ_lb 3
    have hn_lt : (n : ℝ) < (n : ℝ) ^ (9 / 8 : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by norm_num : (1 : ℝ) < 9 / 8)
    exact hn_lt.trans_le hpow3
  let S_large := n.primeFactors.filter (fun p : ℕ ↦ Q < (p : ℝ))
  have hlarge_le1 : ∀ p ∈ S_large, oneHitDeficit p n ≤ 1 := by
    intro p hp_mem
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_pf, hQp⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp17 : 17 ≤ p := by
      have : (17 : ℝ) < (p : ℝ) := h17_le_Q.trans_lt hQp
      have hceil : (17 : ℝ) ≤ (p : ℝ) := this.le
      exact_mod_cast hceil
    have hfac_lt3 : n.factorization p ≤ 2 := by
      by_contra! h3
      have hp3_dvd : p ^ 3 ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h3
      have hp3_le : (p : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hp3_dvd
      have hQ3_lt : Q ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hQp (by linarith) (by norm_num)
      linarith
    rcases Nat.le_of_lt_succ (by omega : n.factorization p < 3) |>.eq_or_lt with hfac2 | hfac1
    · rw [oneHitDeficit_eq_zero_of_factorization_eq_two_of_conjectureSQ2 hSQ2 hp hp17 hfac2]
      exact Nat.zero_le 1
    · exact (oneHitDeficit_le_factorization p n).trans (by omega)
  have hsmall_zero : ∀ p ∈ n.primeFactors \ S_large, oneHitDeficit p n = 0 := by
    intro p hp_mem
    rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_pf, hp_not⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_le : (p : ℝ) ≤ Q := by
      by_contra! hQp
      exact hp_not (Finset.mem_filter.mpr ⟨hp_pf, hQp⟩)
    exact hzero n hn₀ p hp hpdvd hp_le
  have htot_le : totalDeficit n ≤ S_large.card := by
    have hsub : S_large ⊆ n.primeFactors := Finset.filter_subset _ _
    have hs1 : ∑ p ∈ n.primeFactors \ S_large, oneHitDeficit p n = 0 :=
      Finset.sum_eq_zero hsmall_zero
    have hs2 : ∑ p ∈ S_large, oneHitDeficit p n ≤ S_large.card := by
      calc ∑ p ∈ S_large, oneHitDeficit p n
          ≤ ∑ _p ∈ S_large, 1 := Finset.sum_le_sum hlarge_le1
        _ = S_large.card := by simp
    calc totalDeficit n
        = ∑ p ∈ n.primeFactors \ S_large, oneHitDeficit p n +
            ∑ p ∈ S_large, oneHitDeficit p n := by
          rw [totalDeficit_def, Finset.sum_sdiff hsub]
      _ ≤ S_large.card := by omega
  have htot_gt1 : 1 < totalDeficit n := by
    by_contra! hle1
    exact hnot (lcmInc_eq_one_or_prime_of_totalDeficit_le_one hn2 hle1)
  have hcard_gt1 : 1 < S_large.card := htot_gt1.trans_le htot_le
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hcard_gt1
  rcases Finset.mem_filter.mp hp₁ with ⟨hp1_pf, hQp1⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hp2_pf, hQp2⟩
  exact ⟨p₁, p₂, Nat.prime_of_mem_primeFactors hp1_pf, Nat.prime_of_mem_primeFactors hp2_pf,
    hne, Nat.dvd_of_mem_primeFactors hp1_pf, Nat.dvd_of_mem_primeFactors hp2_pf, hQp1, hQp2⟩

/-- Conditional eventual `MainConjecture` under `ConjectureDSAt ϑ` for any
`\vartheta \in (1 / 2, 1)`: for all sufficiently large `n`, `totalDeficit n \le 1` and
`b_n \in \{1\} \cup \mathbb{P}`. -/
theorem exists_eventually_lcmInc_prime_or_one_of_conjectureDSAt {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hDS : ConjectureDSAt ϑ) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      totalDeficit n ≤ 1 ∧ (lcmInc n = 1 ∨ (lcmInc n).Prime) := by
  classical
  have hϑ01 : ϑ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hϑ.1], hϑ.2⟩
  obtain ⟨B, _, N₀, hN₀, hzero⟩ := exists_oneHitDeficit_eq_zero_of_conjectureDSAt hϑ01 hDS
  obtain ⟨X_EH, _, hEH_sq⟩ := exists_threshold_eh_rpow_div_log_sq_gt hϑ.1 B
  let N₁ : ℕ := max N₀ (Nat.ceil X_EH)
  refine ⟨N₁, hN₀.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hN₀.trans hn₀
  have hn_EH : X_EH ≤ (n : ℝ) :=
    (Nat.le_ceil X_EH).trans (by exact_mod_cast (le_max_right N₀ _).trans hn)
  obtain ⟨hQ_pos, hn_lt_Q2⟩ := hEH_sq (n : ℝ) hn_EH
  let Q : ℝ := (n : ℝ) ^ ϑ / (Real.log n) ^ B
  let S_large := n.primeFactors.filter (fun p : ℕ ↦ Q < (p : ℝ))
  have hS_card : S_large.card ≤ 1 := by
    by_contra! hgt1
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hgt1
    rcases Finset.mem_filter.mp hp₁ with ⟨hp1_pf, hQp1⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp2_pf, hQp2⟩
    have hp1_pr := Nat.prime_of_mem_primeFactors hp1_pf
    have hp2_pr := Nat.prime_of_mem_primeFactors hp2_pf
    have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hp1_pr hp2_pr).mpr hne
    have hp12_dvd : p₁ * p₂ ∣ n :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp1_pf)
        (Nat.dvd_of_mem_primeFactors hp2_pf)
    have hp12_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) hp12_dvd
    have hQ2_lt : Q ^ 2 < (p₁ : ℝ) * (p₂ : ℝ) := by
      rw [sq]
      exact mul_lt_mul'' hQp1 hQp2 hQ_pos.le hQ_pos.le
    linarith
  have hlarge_le1 : ∀ p ∈ S_large, oneHitDeficit p n ≤ 1 := by
    intro p hp_mem
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_pf, hQp⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hfac_le1 : n.factorization p ≤ 1 := by
      by_contra! h2
      have hp2_dvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h2
      have hp2_le : (p : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hp2_dvd
      have hQ2_lt : Q ^ 2 < (p : ℝ) ^ 2 := pow_lt_pow_left₀ hQp hQ_pos.le (by norm_num)
      linarith
    exact (oneHitDeficit_le_factorization p n).trans hfac_le1
  have hsmall_zero : ∀ p ∈ n.primeFactors \ S_large, oneHitDeficit p n = 0 := by
    intro p hp_mem
    rcases Finset.mem_sdiff.mp hp_mem with ⟨hp_pf, hp_not⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_le : (p : ℝ) ≤ Q := by
      by_contra! hQp
      exact hp_not (Finset.mem_filter.mpr ⟨hp_pf, hQp⟩)
    exact hzero n hn₀ p hp hpdvd hp_le
  have htot_le1 : totalDeficit n ≤ 1 := by
    have hsub : S_large ⊆ n.primeFactors := Finset.filter_subset _ _
    have hs1 : ∑ p ∈ n.primeFactors \ S_large, oneHitDeficit p n = 0 :=
      Finset.sum_eq_zero hsmall_zero
    have hs2 : ∑ p ∈ S_large, oneHitDeficit p n ≤ S_large.card := by
      calc ∑ p ∈ S_large, oneHitDeficit p n
          ≤ ∑ _p ∈ S_large, 1 := Finset.sum_le_sum hlarge_le1
        _ = S_large.card := by simp
    calc totalDeficit n
        = ∑ p ∈ n.primeFactors \ S_large, oneHitDeficit p n +
            ∑ p ∈ S_large, oneHitDeficit p n := by
          rw [totalDeficit_def, Finset.sum_sdiff hsub]
      _ ≤ 1 := by omega
  exact ⟨htot_le1, lcmInc_eq_one_or_prime_of_totalDeficit_le_one hn2 htot_le1⟩

/-- Conditional eventual `MainConjecture` under the full conjecture `ConjectureDS`. -/
theorem exists_eventually_lcmInc_prime_or_one_of_conjectureDS (hDS : ConjectureDS) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      totalDeficit n ≤ 1 ∧ (lcmInc n = 1 ∨ (lcmInc n).Prime) :=
  exists_eventually_lcmInc_prime_or_one_of_conjectureDSAt (ϑ := 3 / 4) (by norm_num)
    (hDS.conjectureDSAt (by norm_num))

/-- Combined conditional theorem under both `Nat.ElliottHalberstamAt ϑ` and `ConjectureDSAt ϑ`
for `\vartheta \in (1 / 2, 1)`: simultaneously yields the enlarged Bombieri–Vinogradov-type
average bound with empty large-prime obstruction sets up to `x^\vartheta / (\log x)^B` and
`b_n \in \{1\} \cup \mathbb{P}` for all sufficiently large `n`. -/
theorem exists_eh_bv_and_eventually_lcmInc_prime_or_one {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hEH : Nat.ElliottHalberstamAt ϑ)
    (hDS : ConjectureDSAt ϑ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∃ C > 0, ∃ X₀ ≥ 2, ∀ x : ℝ, X₀ ≤ x →
      let Q_EH : ℝ := x ^ ϑ / (Real.log x) ^ B
      (∑ q ∈ Finset.Icc 1 ⌊Q_EH⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C * x / (Real.log x) ^ A) ∧
      (∀ [DecidablePred (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n)],
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q_EH < (p : ℝ) ∧ p ^ 2 ∣ n) = ∅) ∧
      (∀ [DecidablePred (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)],
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
            Q_EH < (p₁ : ℝ) ∧ Q_EH < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) = ∅)) ∧
      (∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
        totalDeficit n ≤ 1 ∧ (lcmInc n = 1 ∨ (lcmInc n).Prime)) :=
  ⟨exists_eh_threshold_large_prime_empty_and_bv_bound hϑ.1 hEH hA hB,
    exists_eventually_lcmInc_prime_or_one_of_conjectureDSAt hϑ hDS⟩

end Papers.arxiv_2510_18891
