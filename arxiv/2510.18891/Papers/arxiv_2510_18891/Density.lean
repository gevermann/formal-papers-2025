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

public import PaperLib.NumberTheory.RomanoffSumset.Basic
public import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
public import Mathlib.Computability.Partrec
public import Papers.arxiv_2510_18891.Basic

import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Asymptotic Density One and Effective Finite Reduction for LCM Recurrences

Formalization of Section 2.3 (`thm:BV`), Section 4 (`lem:bad`, `lem:good`, `thm:density1`,
`thm:density1-intro`), and Section 5 (`def:checkpoint`, `lem:t0-exists`, `prop:Nstar`,
`rem:computation`, `cor:finite-reduction`, `thm:finite-intro`, `prop:thin`) of Benoît Cloitre,
*Primes in LCM recurrences* (`arXiv:2510.18891v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_18891.maxNegOneError`,
  `Papers.arxiv_2510_18891.exists_bombieri_vinogradov_primeModError`: interval-supremum error
  $\max_{2 \le y \le x} |E(y; p, -1)|$ and Bombieri–Vinogradov for `primeModError`.
- `Papers.arxiv_2510_18891.badMediumPrimes`, `Papers.arxiv_2510_18891.badMediumSet`,
  `Papers.arxiv_2510_18891.exists_badMediumPrimes_sum_inv_le_and_card_isLittleO`: bad medium
  primes, bad integers, reciprocal sum $\ll (\log x)^{-4}$, and
  $|\mathcal{E}_{\mathrm{bad}}| = o(x)$.
- `Papers.arxiv_2510_18891.goodMediumExceptionalSet`,
  `Papers.arxiv_2510_18891.card_goodMediumExceptionalSet_le`: good medium exceptional set and
  bound $|\mathcal{E}_{\mathrm{good}}(x)| \ll x (\log x)^{-5}$.
- `Papers.arxiv_2510_18891.hasAsymptoticDensity_one_lcmInc_prime_or_one`,
  `Papers.arxiv_2510_18891.hasAsymptoticDensity_one_lcmInc_prime_or_one_all`: unconditional
  asymptotic density $1$ for $\{n \ge 2 : b_n \in \{1\} \cup \mathbb{P}\}$ and all $n$.
- `Papers.arxiv_2510_18891.checkpoint`, `Papers.arxiv_2510_18891.thresholdNStar`,
  `Papers.arxiv_2510_18891.primrec_checkpoint`, `Papers.arxiv_2510_18891.computable_checkpoint`,
  `Papers.arxiv_2510_18891.primrec_thresholdNStar`,
  `Papers.arxiv_2510_18891.computable_thresholdNStar`: prime checkpoints $t_0(p)$, finite
  threshold $N^*(P_0)$, and primitive-recursiveness / computability.
- `Papers.arxiv_2510_18891.oneHitDeficit_eq_zero_of_thresholdNStar_le`,
  `Papers.arxiv_2510_18891.mem_primeFactors_lcmInc_gt_of_thresholdNStar_le`,
  `Papers.arxiv_2510_18891.finite_reduction_intro`,
  `Papers.arxiv_2510_18891.exists_residual_one_lt_totalDeficit_isLittleO`: small-prime deficit
  elimination above $N^*(P_0)$, concrete checkpoints, and thinness of the residual set.

## Source correspondence

- `Primes_LCM_V3.tex` (`arXiv:2510.18891v3`):
  - `\label{thm:BV}`: `exists_bombieri_vinogradov_primeModError`.
  - `\label{lem:bad}`: `badMediumPrimes`, `badMediumSet`,
    `exists_badMediumPrimes_sum_inv_le_and_card_isLittleO`.
  - `\label{lem:good}`: `goodMediumExceptionalSet`, `card_goodMediumExceptionalSet_le`.
  - `\label{thm:density1}`: `hasAsymptoticDensity_one_lcmInc_prime_or_one`.
  - `\label{thm:density1-intro}`: `hasAsymptoticDensity_one_lcmInc_prime_or_one_all`.
  - `\label{def:checkpoint}`: `checkpoint`, `thresholdNStar`.
  - `\label{lem:t0-exists}`: `exists_checkpoint_bound_mul`, `exists_checkpoint_prime`,
    `primrec_checkpoint`, `computable_checkpoint`.
  - `\label{prop:Nstar}`: `oneHitDeficit_eq_zero_of_thresholdNStar_le`.
  - `\label{rem:computation}`: `four_le_checkpoint_two`, `one_le_oneHitStock_three_two`,
    `three_le_checkpoint_five`, `two_le_checkpoint_seven`, `two_le_checkpoint_eleven`,
    `three_le_checkpoint_thirteen`.
  - `\label{cor:finite-reduction}`: `mem_primeFactors_lcmInc_gt_of_thresholdNStar_le`,
    `prime_dvd_lcmInc_gt_of_thresholdNStar_le`.
  - `\label{thm:finite-intro}`: `finite_reduction_intro`.
  - `\label{prop:thin}`: `exists_residual_one_lt_totalDeficit_isLittleO`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2510_18891

open Finset Filter
open scoped Topology symmDiff

/-! ### Section 2.3: Bombieri–Vinogradov Theorem for Progression Errors -/

/-- Interval-supremum progression error `\max_{2 \le y \le x} |E(y; p, -1)|` (`0` for `x < 2`). -/
@[expose] noncomputable def maxNegOneError (x : ℝ) (p : ℕ) : ℝ :=
  if 2 ≤ x then sSup ((fun y : ℝ ↦ |primeModError y p (-1)|) '' Set.Icc 2 x) else 0

/-- Definitional formula for `maxNegOneError`. -/
lemma maxNegOneError_def (x : ℝ) (p : ℕ) :
    maxNegOneError x p =
      if 2 ≤ x then sSup ((fun y : ℝ ↦ |primeModError y p (-1)|) '' Set.Icc 2 x) else 0 := rfl

private lemma bddAbove_abs_primeModError_Icc (x : ℝ) (q : ℕ) (a : ℤ) :
    BddAbove ((fun y : ℝ ↦ |primeModError y q a|) '' Set.Icc 2 x) := by
  simpa [primeModError_def] using Nat.bddAbove_abs_primeCountingMod_sub_logIntegral_Icc x q a

/-- Nonnegativity of `maxNegOneError`. -/
@[simp]
lemma maxNegOneError_nonneg (x : ℝ) (p : ℕ) : 0 ≤ maxNegOneError x p := by
  rw [maxNegOneError_def]; split_ifs with hx
  · exact (abs_nonneg _).trans
      (le_csSup (bddAbove_abs_primeModError_Icc x p (-1)) ⟨2, ⟨le_rfl, hx⟩, rfl⟩)
  · exact le_rfl

/-- Pointwise bound `|E(y; p, -1)| \le \max_{2 \le t \le x} |E(t; p, -1)|` for
`2 \le y \le x`. -/
lemma abs_primeModError_neg_one_le_maxNegOneError {x y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x)
    (p : ℕ) : |primeModError y p (-1)| ≤ maxNegOneError x p := by
  rw [maxNegOneError_def, ite_eq_left (hy2.trans hyx)]
  exact le_csSup (bddAbove_abs_primeModError_Icc x p (-1)) ⟨y, ⟨hy2, hyx⟩, rfl⟩

/-- Pointwise bound `|E(y; q, a)| \le E_\pi^*(x; q)` for `2 \le y \le x`, `1 \le q`, and `a`
coprime to `q`. -/
lemma abs_primeModError_le_maxPrimeCountingLiModErrorInterval {x y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : IsCoprime a (q : ℤ)) :
    |primeModError y q a| ≤ Nat.maxPrimeCountingLiModErrorInterval x q := by
  rw [primeModError_def]
  exact Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval hy2 hyx hq ha

/-- Comparison `maxNegOneError x q \le Nat.maxPrimeCountingLiModErrorInterval x q` for
`1 \le q`. -/
lemma maxNegOneError_le_maxPrimeCountingLiModErrorInterval (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    maxNegOneError x q ≤ Nat.maxPrimeCountingLiModErrorInterval x q := by
  rw [maxNegOneError_def]; split_ifs with hx
  · refine csSup_le ((Set.nonempty_Icc.mpr hx).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    exact abs_primeModError_le_maxPrimeCountingLiModErrorInterval hy2 hyx hq
      isCoprime_one_left.neg_left
  · exact Nat.maxPrimeCountingLiModErrorInterval_nonneg x q

/-- **Bombieri–Vinogradov theorem** in interval-supremum `primeModError` /
`Nat.maxPrimeCountingLiModErrorInterval` form. -/
theorem exists_bombieri_vinogradov_primeModError (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      let Q := Real.sqrt x / (Real.log x) ^ B
      (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
          C * x / (Real.log x) ^ A) ∧
        (∀ (a : ℕ → ℤ) (y : ℕ → ℝ),
          (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊, IsCoprime (a q) (q : ℤ) ∧ y q ∈ Set.Icc 2 x) →
          ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, |primeModError (y q) q (a q)| ≤
            C * x / (Real.log x) ^ A) := by
  obtain ⟨B, hB, C, hC, hBV⟩ := Nat.exists_bombieri_vinogradov_primeCountingMod A hA
  refine ⟨B, hB, C, hC, fun x hx ↦ ?_⟩; dsimp only
  have hmain := hBV x hx (Real.sqrt x / (Real.log x) ^ B) le_rfl
  refine ⟨hmain, fun a y hay ↦ (Finset.sum_le_sum fun q hq ↦ ?_).trans hmain⟩
  obtain ⟨hcop, hy2, hyx⟩ := hay q hq
  exact abs_primeModError_le_maxPrimeCountingLiModErrorInterval hy2 hyx
    (Finset.mem_Icc.mp hq).1 hcop

/-! ### Section 4: Medium-Prime Exceptional Sets and Unconditional Density-1 Theorem -/

/-- Bad medium primes `\mathcal{P}_{\mathrm{bad}}` at level `B` and cutoff `x`. -/
@[expose] noncomputable def badMediumPrimes (B x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊).filter (fun (p : ℕ) ↦
    p.Prime ∧ (Real.log x) ^ (2 * B + 10) < (p : ℝ) ∧
      ((1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ)) <
        maxNegOneError x p)

/-- Definitional formula for `badMediumPrimes`. -/
lemma badMediumPrimes_def (B x : ℝ) :
    badMediumPrimes B x =
      (Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊).filter (fun (p : ℕ) ↦
        p.Prime ∧ (Real.log x) ^ (2 * B + 10) < (p : ℝ) ∧
          ((1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ)) <
            maxNegOneError x p) := rfl

/-- Membership characterization for `badMediumPrimes`. -/
lemma mem_badMediumPrimes {B x : ℝ} {p : ℕ} :
    p ∈ badMediumPrimes B x ↔
      1 ≤ p ∧ p ≤ ⌊Real.sqrt x / (Real.log x) ^ B⌋₊ ∧ p.Prime ∧
        (Real.log x) ^ (2 * B + 10) < (p : ℝ) ∧
        ((1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ)) <
          maxNegOneError x p := by
  rw [badMediumPrimes_def, Finset.mem_filter, Finset.mem_Icc]; tauto

/-- Bad medium exceptional integers `\mathcal{E}_{\mathrm{bad}}(x)` in `[1, x]`. -/
@[expose] noncomputable def badMediumSet (B x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∃ p ∈ badMediumPrimes B x, p ∣ n)

/-- Definitional formula for `badMediumSet`. -/
lemma badMediumSet_def (B x : ℝ) :
    badMediumSet B x =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∃ p ∈ badMediumPrimes B x, p ∣ n) := rfl

/-- Membership characterization for `badMediumSet`. -/
lemma mem_badMediumSet {B x : ℝ} {n : ℕ} :
    n ∈ badMediumSet B x ↔ 1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ ∃ p ∈ badMediumPrimes B x, p ∣ n := by
  rw [badMediumSet_def, Finset.mem_filter, Finset.mem_Icc]; tauto

/-- Good medium exceptional integers `\mathcal{E}_{\mathrm{good}}(x)`. -/
@[expose] noncomputable def goodMediumExceptionalSet (B x : ℝ) : Finset ℕ :=
  ((Finset.Icc ⌈Real.sqrt x⌉₊ ⌊x⌋₊) \ badMediumSet B x).filter (fun n : ℕ ↦
    ∃ p : ℕ, p ∈ n.primeFactors ∧ (Real.log x) ^ (2 * B + 10) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B ∧ 0 < oneHitDeficit p n)

/-- Definitional formula for `goodMediumExceptionalSet`. -/
lemma goodMediumExceptionalSet_def (B x : ℝ) :
    goodMediumExceptionalSet B x =
      ((Finset.Icc ⌈Real.sqrt x⌉₊ ⌊x⌋₊) \ badMediumSet B x).filter (fun n : ℕ ↦
        ∃ p : ℕ, p ∈ n.primeFactors ∧ (Real.log x) ^ (2 * B + 10) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B ∧ 0 < oneHitDeficit p n) := rfl

/-- Membership characterization for `goodMediumExceptionalSet`. -/
lemma mem_goodMediumExceptionalSet {B x : ℝ} {n : ℕ} :
    n ∈ goodMediumExceptionalSet B x ↔
      n ∈ Finset.Icc ⌈Real.sqrt x⌉₊ ⌊x⌋₊ ∧ n ∉ badMediumSet B x ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (Real.log x) ^ (2 * B + 10) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B ∧ 0 < oneHitDeficit p n := by
  rw [goodMediumExceptionalSet_def, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hn1, hn2⟩, p, hp_mem, hp_lo, hp_hi, hp_def⟩
    exact ⟨hn1, hn2, p, Nat.prime_of_mem_primeFactors hp_mem,
      Nat.dvd_of_mem_primeFactors hp_mem, hp_lo, hp_hi, hp_def⟩
  · rintro ⟨hn1, hn2, p, _, _, hp_lo, hp_hi, hp_def⟩
    have hp_mem : p ∈ n.primeFactors := by
      by_contra hnot; have := oneHitDeficit_eq_zero_of_not_mem_primeFactors hnot; omega
    exact ⟨⟨hn1, hn2⟩, p, hp_mem, hp_lo, hp_hi, hp_def⟩

private lemma div_two_mul_log_le_logIntegral {x : ℝ} (hx : 4 ≤ x) :
    x / (2 * Real.log x) ≤ TauCeti.Real.logIntegral x := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  calc x / (2 * Real.log x) = (x / 2) / Real.log x := by ring
    _ ≤ (x - 2) / Real.log x := div_le_div_of_nonneg_right (by linarith) hlogx.le
    _ ≤ TauCeti.Real.logIntegral x := TauCeti.Real.le_logIntegral (by linarith)

private lemma badMediumPrimes_sum_inv_le_of_bv {B C_bv x : ℝ} (hx : 4 ≤ x)
    (hBV : ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
      Nat.maxPrimeCountingLiModErrorInterval x q ≤ C_bv * x / (Real.log x) ^ (10 : ℝ)) :
    ∑ p ∈ badMediumPrimes B x, (p : ℝ)⁻¹ ≤ (2 * C_bv) / (Real.log x) ^ 4 := by
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hli := div_two_mul_log_le_logIntegral hx
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg (by linarith)
  have hcoef_pos : 0 < x / (2 * (Real.log x) ^ 6) := by positivity
  have hpt : ∀ p ∈ badMediumPrimes B x,
      (x / (2 * (Real.log x) ^ 6)) * (p : ℝ)⁻¹ ≤
        Nat.maxPrimeCountingLiModErrorInterval x p := fun p hp ↦ by
    rcases mem_badMediumPrimes.mp hp with ⟨hp1, _, hprime, _, hbad⟩
    have hp2 := hprime.two_le
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    have hinv_le : (p : ℝ)⁻¹ ≤ (((p - 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ hpm1_pos (by exact_mod_cast Nat.sub_le p 1)
    have hli_mul : x / (2 * (Real.log x) ^ 6) ≤
        (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x := by
      calc x / (2 * (Real.log x) ^ 6) = (1 / (Real.log x) ^ 5) * (x / (2 * Real.log x)) := by ring
        _ ≤ (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x :=
            mul_le_mul_of_nonneg_left hli (by positivity)
    calc (x / (2 * (Real.log x) ^ 6)) * (p : ℝ)⁻¹
        ≤ ((1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x) * (((p - 1 : ℕ) : ℝ))⁻¹ :=
          mul_le_mul hli_mul hinv_le (by positivity) (mul_nonneg (by positivity) hli_nn)
      _ = (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ) := by ring
      _ ≤ maxNegOneError x p := hbad.le
      _ ≤ Nat.maxPrimeCountingLiModErrorInterval x p :=
          maxNegOneError_le_maxPrimeCountingLiModErrorInterval x hp1
  have hsum : (x / (2 * (Real.log x) ^ 6)) * ∑ p ∈ badMediumPrimes B x, (p : ℝ)⁻¹ ≤
      C_bv * x / (Real.log x) ^ 10 := by
    calc (x / (2 * (Real.log x) ^ 6)) * ∑ p ∈ badMediumPrimes B x, (p : ℝ)⁻¹
        = ∑ p ∈ badMediumPrimes B x, (x / (2 * (Real.log x) ^ 6)) * (p : ℝ)⁻¹ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ badMediumPrimes B x, Nat.maxPrimeCountingLiModErrorInterval x p :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
            Nat.maxPrimeCountingLiModErrorInterval x q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.maxPrimeCountingLiModErrorInterval_nonneg x _
      _ ≤ C_bv * x / (Real.log x) ^ 10 := by simpa [Real.rpow_natCast] using hBV
  rw [← le_div_iff₀' hcoef_pos] at hsum
  refine hsum.trans_eq ?_; field_simp [hlogx.ne', (by linarith : x ≠ 0)]

private lemma badMediumSet_card_le_of_bv {B C_bv x : ℝ} (hx : 4 ≤ x)
    (hBV : ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
      Nat.maxPrimeCountingLiModErrorInterval x q ≤ C_bv * x / (Real.log x) ^ (10 : ℝ)) :
    ((badMediumSet B x).card : ℝ) ≤ (2 * C_bv) * x / (Real.log x) ^ 4 := by
  have hcov : badMediumSet B x ⊆ (badMediumPrimes B x).biUnion
      (fun p ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ∣ n)) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, p, hp, hpn⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hnIcc, hpn⟩⟩
  have hcard_le : ((badMediumSet B x).card : ℝ) ≤
      ∑ p ∈ badMediumPrimes B x, (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ p ∣ n)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc ((badMediumSet B x).card : ℝ)
      ≤ ∑ p ∈ badMediumPrimes B x, x / (p : ℝ) :=
        hcard_le.trans (Finset.sum_le_sum fun p hp ↦
          Nat.card_filter_dvd_Icc_le (mem_badMediumPrimes.mp hp).1 (by linarith))
    _ = x * ∑ p ∈ badMediumPrimes B x, (p : ℝ)⁻¹ := by
        simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]
    _ ≤ x * ((2 * C_bv) / (Real.log x) ^ 4) :=
        mul_le_mul_of_nonneg_left (badMediumPrimes_sum_inv_le_of_bv hx hBV) (by linarith)
    _ = (2 * C_bv) * x / (Real.log x) ^ 4 := by ring

private lemma badMediumSet_tendsto_of_bv {B C_bv : ℝ}
    (hBV : ∀ x : ℝ, 2 ≤ x →
      ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊,
        Nat.maxPrimeCountingLiModErrorInterval x q ≤ C_bv * x / (Real.log x) ^ (10 : ℝ)) :
    Tendsto (fun x : ℝ ↦ ((badMediumSet B x).card : ℝ) / x) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := 2 * C_bv)).div_atTop
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp Real.tendsto_log_atTop))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    calc ((badMediumSet B x).card : ℝ) / x
        ≤ ((2 * C_bv) * x / (Real.log x) ^ 4) / x :=
          div_le_div_of_nonneg_right (badMediumSet_card_le_of_bv hx (hBV x (by linarith))) hx_pos.le
      _ = (2 * C_bv) / (Real.log x) ^ 4 := by field_simp [hx_pos.ne']

/-- Bad medium-prime estimate: choosing `B > 0` from Bombieri–Vinogradov at level `10`, there
exists `C > 0` such that `\sum_{p \in \mathcal{P}_{\mathrm{bad}}} p^{-1} \le C / (\log x)^4` for
all `x \ge 4`, and `|\mathcal{E}_{\mathrm{bad}}(x)| / x \to 0` as `x \to \infty`. -/
theorem exists_badMediumPrimes_sum_inv_le_and_card_isLittleO :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 4 ≤ x → ∑ p ∈ badMediumPrimes B x, (p : ℝ)⁻¹ ≤ C / (Real.log x) ^ 4) ∧
      Tendsto (fun x : ℝ ↦ ((badMediumSet B x).card : ℝ) / x) atTop (nhds 0) := by
  obtain ⟨B, hB, C_bv, _, hBV⟩ := exists_bombieri_vinogradov_primeModError 10 (by norm_num)
  exact ⟨B, hB, 2 * C_bv, by positivity,
    fun x hx ↦ badMediumPrimes_sum_inv_le_of_bv hx (hBV x (by linarith)).1,
    badMediumSet_tendsto_of_bv fun x hx ↦ (hBV x hx).1⟩

private lemma logIntegral_eventually_le_two_mul_div_log :
    ∃ X : ℝ, 4 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      TauCeti.Real.logIntegral x ≤ 2 * x / Real.log x := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop.eventually
      (eventually_le_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨max 4 X₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith [(le_max_left _ _).trans hx]
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith [(le_max_left _ _).trans hx])
  calc TauCeti.Real.logIntegral x
      = (TauCeti.Real.logIntegral x * Real.log x / x) * (x / Real.log x) := by
        field_simp [hx0.ne', hlogx.ne']
    _ ≤ 2 * (x / Real.log x) :=
        mul_le_mul_of_nonneg_right (hX₀ x ((le_max_right _ _).trans hx)) (by positivity)
    _ = 2 * x / Real.log x := by ring

private lemma factorization_le_two_mul_log {p n : ℕ} {x : ℝ} (hp : p.Prime)
    (hnx : (n : ℝ) ≤ x) (hx1 : 1 ≤ x) : (n.factorization p : ℝ) ≤ 2 * Real.log x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp; linarith [Real.log_nonneg hx1]
  have hpow : (2 : ℝ) ^ n.factorization p ≤ x := by
    have hnat : 2 ^ n.factorization p ≤ n :=
      (Nat.pow_le_pow_left hp.two_le _).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p))
    exact (by exact_mod_cast hnat : (2 : ℝ) ^ n.factorization p ≤ n).trans hnx
  have hlog : (n.factorization p : ℝ) * Real.log 2 ≤ Real.log x := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hhalf : (n.factorization p : ℝ) * (1 / 2) ≤ (n.factorization p : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left Real.half_le_log_two (Nat.cast_nonneg _)
  linarith

private lemma rpow_add_one_eq {t : ℝ} (ht : 0 < t) (a : ℝ) : t ^ (a + 1) = t ^ a * t := by
  rw [Real.rpow_add ht, Real.rpow_one]

private lemma log_mul_log_pow_six_div_rpow {x B : ℝ} (h : 0 < Real.log x) :
    Real.log x * (Real.log x) ^ (6 : ℕ) / (Real.log x) ^ B = (Real.log x) ^ (7 - B) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg h.le, ← Real.rpow_natCast (Real.log x) 6]
  nth_rw 1 [← Real.rpow_one (Real.log x)]; rw [← Real.rpow_add h, ← Real.rpow_add h]
  congr 1; ring

/-- Good medium-prime exceptional bound: for any fixed `B > 0`, there exists `C > 0` such that
`|\mathcal{E}_{\mathrm{good}}(x)| \le C x / (\log x)^5` for all `x \ge 4`. -/
theorem card_goodMediumExceptionalSet_le {B : ℝ} (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x →
      ((goodMediumExceptionalSet B x).card : ℝ) ≤ C * x / (Real.log x) ^ 5 := by
  obtain ⟨X_li, _, hli_ub⟩ := logIntegral_eventually_le_two_mul_div_log
  obtain ⟨X_log, _, hlog_thr⟩ := Real.exists_threshold_rpow_log_le (7 - B) (1 / 4) (by norm_num)
  let X₀ : ℝ := max (max 36 X_li) X_log
  let C : ℝ := max 6 ((Real.log X₀) ^ 5)
  refine ⟨C, lt_max_of_lt_left (by norm_num), fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hbig : X₀ ≤ x
  · have hx36 : 36 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hbig
    have hx_li : X_li ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hbig
    have hx_log : X_log ≤ x := (le_max_right _ _).trans hbig
    have hx_pos : 0 < x := by linarith
    have hpt : ∀ n ∈ goodMediumExceptionalSet B x,
        n ∈ Finset.Icc 1 ⌊6 * x / (Real.log x) ^ 5⌋₊ := fun n hn ↦ by
      rcases mem_goodMediumExceptionalSet.mp hn with
        ⟨hnIcc, hnot_bad, p, hp, hpdvd, hp_lo, hp_hi, hdef_pos⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn_lo, hn_hi⟩
      have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_hi).trans (Nat.floor_le hx_pos.le)
      have h6_sqrt : (6 : ℝ) ≤ Real.sqrt x := by
        simpa [show (36 : ℝ) = 6 ^ 2 by norm_num] using Real.sqrt_le_sqrt hx36
      have hn6 : 6 ≤ n := by exact_mod_cast h6_sqrt.trans (Nat.ceil_le.mp hn_lo)
      have hk_gt : oneHitStock p (n - 1) < n.factorization p := by
        rw [oneHitDeficit_def] at hdef_pos; omega
      have hpi_le_k : (Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) : ℝ) ≤
          (n.factorization p : ℝ) := by
        exact_mod_cast (primeCountingMod_le_oneHitStock_add_one p (n - 1)).trans (by omega)
      have hgood_bd : maxNegOneError x p ≤
          (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x / ((p - 1 : ℕ) : ℝ) := by
        by_contra! hlt
        exact hnot_bad (mem_badMediumSet.mpr ⟨by omega, hn_hi, p,
          mem_badMediumPrimes.mpr ⟨hp.one_le, Nat.le_floor hp_hi, hp, hp_lo, hlt⟩, hpdvd⟩)
      have hnm1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
      have hnm1_le_x : ((n - 1 : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast Nat.sub_le n 1 : ((n - 1 : ℕ) : ℝ) ≤ n).trans hn_le_x
      have herr_bd := abs_primeModError_neg_one_le_maxNegOneError hnm1_ge2 hnm1_le_x p
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
      have hli_nm1_sub : TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) -
          (n.factorization p : ℝ) ≤ maxNegOneError x p := by
        have htot : (p.totient : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.totient_prime hp]
        have h1 : TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) / (p.totient : ℝ) -
            (Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) : ℝ) ≤
            |primeModError ((n - 1 : ℕ) : ℝ) p (-1)| := by
          rw [primeModError_def]
          linarith [neg_le_abs ((Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) : ℝ) -
            TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) / (p.totient : ℝ))]
        rw [htot] at h1; linarith
      have hli_nm1_le : TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) ≤
          (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) +
            (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x := by
        have hmul := mul_le_mul_of_nonneg_right (hli_nm1_sub.trans hgood_bd) hpm1_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hpm1_pos.ne', div_mul_cancel₀ _ hpm1_pos.ne'] at hmul
        linarith
      have hterm1 : (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ x / (Real.log x) ^ 6 := by
        have hk_le := factorization_le_two_mul_log hp hn_le_x (by linarith)
        have hpm1_le_Q : ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B :=
          (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ p).trans hp_hi
        have h4_rpow : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
          refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
          rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
          norm_num; linarith
        have h2log_le_sqrt : 2 * (Real.log x) ^ (7 - B) ≤ Real.sqrt x := by
          rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hx_pos]
          exact mul_le_mul h4_rpow (hlog_thr x hx_log) (by positivity) (by positivity)
        calc (n.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ)
            ≤ (2 * Real.log x) * (Real.sqrt x / (Real.log x) ^ B) :=
              mul_le_mul hk_le hpm1_le_Q hpm1_pos.le (by positivity)
          _ = (2 * (Real.log x * (Real.log x) ^ (6 : ℕ) / (Real.log x) ^ B) *
                Real.sqrt x) / (Real.log x) ^ 6 := by field_simp [hlogx_pos.ne']
          _ = (2 * (Real.log x) ^ (7 - B) * Real.sqrt x) / (Real.log x) ^ 6 := by
              rw [log_mul_log_pow_six_div_rpow hlogx_pos]
          _ ≤ (Real.sqrt x * Real.sqrt x) / (Real.log x) ^ 6 := by gcongr
          _ = x / (Real.log x) ^ 6 := by rw [Real.mul_self_sqrt hx_pos.le]
      have hterm2 : (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x ≤
          2 * x / (Real.log x) ^ 6 := by
        calc (1 / (Real.log x) ^ 5) * TauCeti.Real.logIntegral x
            ≤ (1 / (Real.log x) ^ 5) * (2 * x / Real.log x) :=
              mul_le_mul_of_nonneg_left (hli_ub x hx_li) (by positivity)
          _ = 2 * x / (Real.log x) ^ 6 := by ring
      have hli_nm1_lb : (n : ℝ) / (2 * Real.log x) ≤
          TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := by
        have hlog_nm1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
        have hnum_le : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) - 2 := by
          have hn6_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
        calc (n : ℝ) / (2 * Real.log x) = (n / 2 : ℝ) / Real.log x := by ring
          _ ≤ (((n - 1 : ℕ) : ℝ) - 2) / Real.log ((n - 1 : ℕ) : ℝ) :=
              div_le_div₀ (by positivity) hnum_le hlog_nm1_pos
                (Real.log_le_log (by linarith) hnm1_le_x)
          _ ≤ TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := TauCeti.Real.le_logIntegral hnm1_ge2
      have hdiv_le : (n : ℝ) / (2 * Real.log x) ≤ 3 * x / (Real.log x) ^ 6 := by
        calc (n : ℝ) / (2 * Real.log x) ≤ TauCeti.Real.logIntegral ((n - 1 : ℕ) : ℝ) := hli_nm1_lb
          _ ≤ x / (Real.log x) ^ 6 + 2 * x / (Real.log x) ^ 6 :=
              hli_nm1_le.trans (add_le_add hterm1 hterm2)
          _ = 3 * x / (Real.log x) ^ 6 := by ring
      have hn_le6 : (n : ℝ) ≤ 6 * x / (Real.log x) ^ 5 := by
        have hmul := mul_le_mul_of_nonneg_right hdiv_le (by positivity : 0 ≤ 2 * Real.log x)
        calc (n : ℝ) = (n : ℝ) / (2 * Real.log x) * (2 * Real.log x) := by
              field_simp [hlogx_pos.ne']
          _ ≤ (3 * x / (Real.log x) ^ 6) * (2 * Real.log x) := hmul
          _ = 6 * x / (Real.log x) ^ 5 := by field_simp [hlogx_pos.ne']; ring
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hn_le6⟩
    have hcard : ((goodMediumExceptionalSet B x).card : ℝ) ≤ 6 * x / (Real.log x) ^ 5 :=
      (Nat.cast_le.mpr (by simpa using Finset.card_le_card hpt)).trans
        (Nat.floor_le (by positivity))
    exact hcard.trans (by gcongr; exact le_max_left _ _)
  · push Not at hbig
    have hsub : goodMediumExceptionalSet B x ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦ by
      rcases mem_goodMediumExceptionalSet.mp hn with ⟨hnIcc, _⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hn2⟩
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt x := by
        simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt hx
      have hceil2 : 2 ≤ ⌈Real.sqrt x⌉₊ := by exact_mod_cast hsqrt2.trans (Nat.le_ceil _)
      exact Finset.mem_Icc.mpr ⟨by omega, hn2⟩
    have hcard : ((goodMediumExceptionalSet B x).card : ℝ) ≤ x :=
      (Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)).trans
        (Nat.floor_le (by linarith))
    have hlog_le : (Real.log x) ^ 5 ≤ (Real.log X₀) ^ 5 :=
      pow_le_pow_left₀ hlogx_pos.le (Real.log_le_log (by linarith) hbig.le) 5
    calc ((goodMediumExceptionalSet B x).card : ℝ) ≤ x := hcard
      _ = (Real.log x) ^ 5 * x / (Real.log x) ^ 5 := by field_simp [hlogx_pos.ne']
      _ ≤ C * x / (Real.log x) ^ 5 := by gcongr; exact hlog_le.trans (le_max_right _ _)

private lemma exists_rpow_log_mul_exp_neg_sqrt_le (K c M : ℝ) (hc : 0 < c) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      M * (Real.log y) ^ K * Real.exp (-c * Real.sqrt (Real.log y)) ≤ 1 := by
  let m : ℕ := Nat.ceil (max (2 * K) 0) + 1
  let U₀ : ℝ := max 1 (max M 0 * (m.factorial : ℝ) / c ^ m)
  refine ⟨max 4 (Real.exp (U₀ ^ 2)), le_max_left _ _, fun y hy ↦ ?_⟩
  have hy4 : 4 ≤ y := (le_max_left _ _).trans hy
  have hlog_ge : U₀ ^ 2 ≤ Real.log y := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hy)
  have hu_ge_U₀ : U₀ ≤ Real.sqrt (Real.log y) := Real.le_sqrt_of_sq_le hlog_ge
  let u := Real.sqrt (Real.log y)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu_ge_U₀
  have hu_pos : 0 < u := by linarith
  have hm_sub : m - 1 = Nat.ceil (max (2 * K) 0) := rfl
  have h2K_le : 2 * K ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [hm_sub]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hlogK_le : (Real.log y) ^ K ≤ u ^ (m - 1) := by
    have hu2 : Real.log y = u ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.sq_sqrt (Real.log_nonneg (by linarith))]
    rw [hu2, ← Real.rpow_mul hu_pos.le, ← Real.rpow_natCast u (m - 1)]
    exact Real.rpow_le_rpow_of_exponent_le hu1 h2K_le
  have hexp_le : Real.exp (-c * u) ≤ (m.factorial : ℝ) / (c * u) ^ m := by
    have ht := Real.pow_div_factorial_le_exp (c * u) (by positivity) m
    rw [show -c * u = -(c * u) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by simpa [one_div, inv_div] using ht)
  have hM_le : M * (Real.log y) ^ K * Real.exp (-c * u) ≤
      (max M 0 * (m.factorial : ℝ) / c ^ m) / u := by
    have hlogK_nn : 0 ≤ (Real.log y) ^ K := Real.rpow_nonneg (Real.log_nonneg (by linarith)) K
    have h1 : M * (Real.log y) ^ K ≤ max M 0 * u ^ (m - 1) :=
      mul_le_mul (le_max_left _ _) hlogK_le hlogK_nn (by positivity)
    calc M * (Real.log y) ^ K * Real.exp (-c * u)
        ≤ (max M 0 * u ^ (m - 1)) * ((m.factorial : ℝ) / (c * u) ^ m) :=
          mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (max M 0 * (m.factorial : ℝ) / c ^ m) / u := by
          have hum : u ^ m = u ^ (m - 1) * u := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ]
          rw [mul_pow, hum]; field_simp [hc.ne', hu_pos.ne']
  exact hM_le.trans ((div_le_one hu_pos).mpr ((le_max_right _ _).trans hu_ge_U₀))

private lemma exists_small_primes_oneHitDeficit_eq_zero (B : ℝ) (hB : 0 < B) :
    ∃ X_sw : ℝ, 256 ≤ X_sw ∧ ∀ x : ℝ, X_sw ≤ x →
      ∀ n ∈ Finset.Icc ⌈Real.sqrt x⌉₊ ⌊x⌋₊,
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log x) ^ (2 * B + 10) →
        oneHitDeficit p n = 0 := by
  obtain ⟨C_sw, _, c_sw, hc_sw, hSW⟩ :=
    exists_siegel_walfisz_primeError (2 * B + 11) (by positivity)
  obtain ⟨Y₁, hY₁, hsw_exp⟩ := exists_rpow_log_mul_exp_neg_sqrt_le (2 * B + 11) c_sw
    (4 * C_sw * 4 ^ (2 * B + 11)) hc_sw
  obtain ⟨Y₂, _, hlog_thr⟩ := Real.exists_threshold_rpow_log_le (2 * B + 12) (1 / 2) (by norm_num)
  let M₂ : ℝ := 36 * (4 : ℝ) ^ (2 * B + 11)
  let Y₀ : ℝ := max (max Y₁ Y₂) (max (Real.exp 20) (M₂ ^ 2))
  let X_sw : ℝ := max 256 (max (Real.exp ((4 : ℝ) ^ (2 * B + 11))) (Y₀ ^ 4))
  refine ⟨X_sw, le_max_left _ _, fun x hx n hnIcc p hp hp_small ↦ ?_⟩
  have hx256 : 256 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_exp4 : Real.exp ((4 : ℝ) ^ (2 * B + 11)) ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_Y₀ : Y₀ ^ 4 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  rcases Finset.mem_Icc.mp hnIcc with ⟨hn_lo, hn_hi⟩
  have hn_le_x : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_hi).trans (Nat.floor_le hx_pos.le)
  have hxr4 : 4 ≤ x ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]; norm_num; exact hx256
  have hn_sub_ge_rpow : x ^ (1 / 4 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have hsq : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = Real.sqrt x := by
      rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]; norm_num
    have h2 : x ^ (1 / 4 : ℝ) + 1 ≤ Real.sqrt x := by nlinarith
    have hsqrt_le : Real.sqrt x ≤ (n : ℝ) := Nat.ceil_le.mp hn_lo
    have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
    rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
  have hY₀_le_rpow : Y₀ ≤ x ^ (1 / 4 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]; norm_num; exact hx_Y₀
  let y : ℝ := ((n - 1 : ℕ) : ℝ)
  have hy_ge_Y₀ : Y₀ ≤ y := hY₀_le_rpow.trans hn_sub_ge_rpow
  have hy_ge4 : 4 ≤ y := (hY₁.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hy_ge_Y₀
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 4 * Real.log y := by
    have h1 := Real.log_le_log (by positivity) hn_sub_ge_rpow
    rw [Real.log_rpow hx_pos] at h1; linarith
  have hlogx_ge4 : (4 : ℝ) ^ (2 * B + 11) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp4
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hlogx_ge4
  have hp_le_logy : (p : ℝ) ≤ (Real.log y) ^ (2 * B + 11) := by
    have hdiv1 : 1 ≤ Real.log x / (4 : ℝ) ^ (2 * B + 11) :=
      (one_le_div (by positivity)).mpr hlogx_ge4
    have h1 : (Real.log x) ^ (2 * B + 10) ≤ (Real.log y) ^ (2 * B + 11) := by
      calc (Real.log x) ^ (2 * B + 10)
          ≤ (Real.log x) ^ (2 * B + 10) * (Real.log x / (4 : ℝ) ^ (2 * B + 11)) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hlogx_pos.le _) hdiv1
        _ = (Real.log x / 4) ^ (2 * B + 11) := by
            rw [Real.div_rpow hlogx_pos.le (by norm_num),
              show (2 * B + 11 : ℝ) = (2 * B + 10) + 1 by ring,
              rpow_add_one_eq hlogx_pos, rpow_add_one_eq (by norm_num : (0 : ℝ) < 4)]; ring
        _ ≤ (Real.log y) ^ (2 * B + 11) := by gcongr; linarith
    exact hp_small.trans h1
  have hsw_err := hSW y (by linarith) p hp.one_le hp_le_logy (-1) isCoprime_one_left.neg_left
  have herr_small : C_sw * y * Real.exp (-c_sw * Real.sqrt (Real.log y)) ≤
      y / (4 * (4 * Real.log y) ^ (2 * B + 11)) := by
    have h1 := hsw_exp y (((le_max_left _ _).trans (le_max_left _ _)).trans hy_ge_Y₀)
    have h4pow : (4 * Real.log y) ^ (2 * B + 11) =
        (4 : ℝ) ^ (2 * B + 11) * (Real.log y) ^ (2 * B + 11) :=
      Real.mul_rpow (by norm_num) hlogy_pos.le
    rw [le_div_iff₀ (by positivity)]
    calc C_sw * y * Real.exp (-c_sw * Real.sqrt (Real.log y)) *
          (4 * (4 * Real.log y) ^ (2 * B + 11))
        = y * (4 * C_sw * 4 ^ (2 * B + 11) * (Real.log y) ^ (2 * B + 11) *
            Real.exp (-c_sw * Real.sqrt (Real.log y))) := by rw [h4pow]; ring
      _ ≤ y * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = y := mul_one y
  have hli_lb : y / (2 * (4 * Real.log y) ^ (2 * B + 11)) ≤
      TauCeti.Real.logIntegral y / (p.totient : ℝ) := by
    have hpm1_pos : (0 : ℝ) < (p.totient : ℝ) := by
      rw [Nat.totient_prime hp]; have := hp.two_le; exact_mod_cast (by omega : 0 < p - 1)
    have hpm1_le : (p.totient : ℝ) ≤ (4 * Real.log y) ^ (2 * B + 10) := by
      rw [Nat.totient_prime hp]
      exact (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ p).trans
        (hp_small.trans (Real.rpow_le_rpow hlogx_pos.le hlogx_le (by positivity)))
    calc y / (2 * (4 * Real.log y) ^ (2 * B + 11))
        = (y / (2 * Real.log y)) / ((4 * Real.log y) ^ (2 * B + 10) * 4) := by
          rw [show (2 * B + 11 : ℝ) = (2 * B + 10) + 1 by ring,
            rpow_add_one_eq (by positivity)]; ring
      _ ≤ (y / (2 * Real.log y)) / (4 * Real.log y) ^ (2 * B + 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_mul_of_one_le_right (by positivity) (by norm_num))
      _ ≤ TauCeti.Real.logIntegral y / (p.totient : ℝ) :=
          div_le_div₀ (TauCeti.Real.logIntegral_nonneg (by linarith))
            (div_two_mul_log_le_logIntegral hy_ge4) hpm1_pos hpm1_le
  have hy_main_lb : 8 * Real.log y + 1 ≤ y / (4 * (4 * Real.log y) ^ (2 * B + 11)) := by
    have hy20 : Real.exp 20 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge_Y₀
    have hlog_bd := hlog_thr y (((le_max_right _ _).trans (le_max_left _ _)).trans hy_ge_Y₀)
    have hM₂_le : M₂ ≤ y ^ (1 / 2 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]
      norm_num; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hy_ge_Y₀
    have hlogy1 : 1 ≤ Real.log y := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20)).trans hy20)
    have h4pow : (4 * Real.log y) ^ (2 * B + 11) =
        (4 : ℝ) ^ (2 * B + 11) * (Real.log y) ^ (2 * B + 11) :=
      Real.mul_rpow (by norm_num) hlogy_pos.le
    rw [le_div_iff₀ (by positivity)]
    calc (8 * Real.log y + 1) * (4 * (4 * Real.log y) ^ (2 * B + 11))
        ≤ (9 * Real.log y) * (4 * (4 * Real.log y) ^ (2 * B + 11)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = M₂ * (Real.log y) ^ (2 * B + 12) := by
          dsimp [M₂]; rw [h4pow, show (2 * B + 12 : ℝ) = (2 * B + 11) + 1 by ring,
            rpow_add_one_eq hlogy_pos]; ring
      _ ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) :=
          mul_le_mul hM₂_le hlog_bd (by positivity) (by positivity)
      _ = y := by rw [← Real.rpow_add (by linarith)]; norm_num
  have hpi_ge_k : (n.factorization p : ℝ) + 1 ≤ (Nat.primeCountingMod y p (-1) : ℝ) := by
    have hk_le : (n.factorization p : ℝ) ≤ 8 * Real.log y :=
      (factorization_le_two_mul_log hp hn_le_x (by linarith)).trans (by linarith)
    have h1 : TauCeti.Real.logIntegral y / (p.totient : ℝ) -
        (Nat.primeCountingMod y p (-1) : ℝ) ≤ |primeModError y p (-1)| := by
      rw [primeModError_def]
      linarith [neg_le_abs ((Nat.primeCountingMod y p (-1) : ℝ) -
        TauCeti.Real.logIntegral y / (p.totient : ℝ))]
    have hdiff_id : y / (2 * (4 * Real.log y) ^ (2 * B + 11)) -
        y / (4 * (4 * Real.log y) ^ (2 * B + 11)) = y / (4 * (4 * Real.log y) ^ (2 * B + 11)) := by
      ring
    linarith
  have hpi_nat : n.factorization p + 1 ≤ Nat.primeCountingMod ((n - 1 : ℕ) : ℝ) p (-1) := by
    exact_mod_cast hpi_ge_k
  have h1 := primeCountingMod_le_oneHitStock_add_one p (n - 1)
  rw [oneHitDeficit_def]; omega

private lemma mem_exceptional_union_of_one_lt_totalDeficit {B x X_sw : ℝ} (hx_sw : X_sw ≤ x)
    (hSmall : ∀ x : ℝ, X_sw ≤ x → ∀ n ∈ Finset.Icc ⌈Real.sqrt x⌉₊ ⌊x⌋₊,
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (Real.log x) ^ (2 * B + 10) → oneHitDeficit p n = 0)
    {n : ℕ} (hn_Icc : n ∈ Finset.Icc 1 ⌊x⌋₊) (hdef : 1 < totalDeficit n) :
    let Q := Real.sqrt x / (Real.log x) ^ B
    (n : ℝ) < Real.sqrt x ∨ (∃ p : ℕ, p.Prime ∧ Q < (p : ℝ) ∧ p ^ 2 ∣ n) ∨
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) ∨
      n ∈ badMediumSet B x ∨ n ∈ goodMediumExceptionalSet B x := by
  intro Q
  by_cases hsqrt : (n : ℝ) < Real.sqrt x
  · exact Or.inl hsqrt
  push Not at hsqrt
  have hn_Icc2 : n ∈ Finset.Icc ⌈Real.sqrt x⌉₊ ⌊x⌋₊ :=
    Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hsqrt, (Finset.mem_Icc.mp hn_Icc).2⟩
  by_cases hbad : n ∈ badMediumSet B x
  · exact Or.inr (Or.inr (Or.inr (Or.inl hbad)))
  by_cases hgood : n ∈ goodMediumExceptionalSet B x
  · exact Or.inr (Or.inr (Or.inr (Or.inr hgood)))
  have hnonlarge_zero : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ Q → oneHitDeficit p n = 0 := by
    intro p hp hpQ
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hp_small : (p : ℝ) ≤ (Real.log x) ^ (2 * B + 10)
    · exact hSmall x hx_sw n hn_Icc2 p hprime hp_small
    · by_contra hpos
      exact hgood (mem_goodMediumExceptionalSet.mpr ⟨hn_Icc2, hbad, p, hprime,
        Nat.dvd_of_mem_primeFactors hp, not_le.mp hp_small, hpQ, Nat.pos_of_ne_zero hpos⟩)
  let L := n.primeFactors.filter (fun p : ℕ ↦ Q < (p : ℝ))
  let Lpos := L.filter (fun p : ℕ ↦ 0 < oneHitDeficit p n)
  have htot_eq : totalDeficit n = ∑ p ∈ L, oneHitDeficit p n := by
    rw [totalDeficit_def, ← Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun p : ℕ ↦ Q < (p : ℝ))]
    have hzero : ∑ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ Q < (p : ℝ)), oneHitDeficit p n = 0 :=
      Finset.sum_eq_zero fun p hp ↦
        hnonlarge_zero p (Finset.mem_filter.mp hp).1 (not_lt.mp (Finset.mem_filter.mp hp).2)
    rw [hzero, add_zero]
  have hsum_pos : 1 < ∑ p ∈ Lpos, oneHitDeficit p n := by
    rw [htot_eq] at hdef
    have heq : ∑ p ∈ L, oneHitDeficit p n = ∑ p ∈ Lpos, oneHitDeficit p n := by
      rw [← Finset.sum_filter_add_sum_filter_not L (fun p ↦ 0 < oneHitDeficit p n)]
      have hz : ∑ p ∈ L.filter (fun p ↦ ¬ 0 < oneHitDeficit p n), oneHitDeficit p n = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega
      rw [hz, add_zero]
    linarith
  by_cases hcard1 : Lpos.card ≤ 1
  · have hLpos_ne : Lpos.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; simp [hempty] at hsum_pos
    obtain ⟨p, hp_uniq⟩ := Finset.card_eq_one.mp (le_antisymm hcard1 (Finset.card_pos.mpr hLpos_ne))
    have hdef_ge2 : 2 ≤ oneHitDeficit p n := by
      rw [hp_uniq, Finset.sum_singleton] at hsum_pos; omega
    have hpL := (Finset.mem_filter.mp (hp_uniq ▸ Finset.mem_singleton_self p)).1
    have hp_pf := (Finset.mem_filter.mp hpL).1
    exact Or.inr (Or.inl ⟨p, Nat.prime_of_mem_primeFactors hp_pf, (Finset.mem_filter.mp hpL).2,
      (Nat.pow_dvd_pow p (hdef_ge2.trans (oneHitDeficit_le_factorization p n))).trans
        (Nat.ordProj_dvd n p)⟩)
  · obtain ⟨p₁, hp1, p₂, hp2, hne⟩ := Finset.one_lt_card.mp (not_le.mp hcard1)
    have hp1L := (Finset.mem_filter.mp hp1).1
    have hp2L := (Finset.mem_filter.mp hp2).1
    have hpr1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1L).1
    have hpr2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp2L).1
    exact Or.inr (Or.inr (Or.inl ⟨p₁, p₂, hpr1, hpr2, hne, (Finset.mem_filter.mp hp1L).2,
      (Finset.mem_filter.mp hp2L).2, ((Nat.coprime_primes hpr1 hpr2).mpr hne).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp1L).1)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp2L).1)⟩))

private lemma tendsto_rpow_log_div_sqrt_zero (B : ℝ) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ B / Real.sqrt x) atTop (nhds 0) := by
  obtain ⟨X_thr, _, hthr⟩ := Real.exists_threshold_rpow_log_le B (1 / 4) (by norm_num)
  refine squeeze_zero' ?_ ?_
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) B) (Real.sqrt_nonneg x)
  · filter_upwards [eventually_ge_atTop (max 1 X_thr)] with x hx
    have hx_pos : 0 < x := by linarith [(le_max_left _ _).trans hx]
    have hbd := hthr x ((le_max_right _ _).trans hx)
    have hsq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    calc (Real.log x) ^ B / Real.sqrt x
        ≤ x ^ (1 / 4 : ℝ) / (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by rw [hsq]; gcongr
      _ = (x ^ (1 / 4 : ℝ))⁻¹ := by
          have hp : x ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
          field_simp [hp]

private lemma tendsto_one_lt_totalDeficit_card_div_zero :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun x : ℝ ↦
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n)).card : ℝ) / x)
        atTop (nhds 0) := by
  obtain ⟨B, hB, _, _, hBV⟩ := exists_bombieri_vinogradov_primeModError 10 (by norm_num)
  obtain ⟨C_good, _, hGood⟩ := card_goodMediumExceptionalSet_le hB
  obtain ⟨C_two, _, hTwo⟩ := exists_card_filter_two_large_primes_dvd_le hB
  obtain ⟨X_sw, _, hSmall⟩ := exists_small_primes_oneHitDeficit_eq_zero B hB
  obtain ⟨X_q, _, hQ_thr⟩ := Real.exists_threshold_rpow_log_le B (1 / 4) (by norm_num)
  let X_thresh : ℝ := max (max X_sw (Real.exp (Real.exp 1))) (max X_q 256)
  refine ⟨B, hB, squeeze_zero'
    (g := fun x : ℝ ↦ Real.sqrt x / x + ((badMediumSet B x).card : ℝ) / x +
      C_good / (Real.log x) ^ 5 + (Real.log x) ^ B / Real.sqrt x +
      C_two * (Real.log (Real.log x) / Real.log x) ^ 2) ?_ ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop X_thresh] with x hx
    classical
    have hx_sw : X_sw ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
    have hx_ee : Real.exp (Real.exp 1) ≤ x :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hx
    have hx_q : X_q ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx256 : 256 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hx_pos : 0 < x := by linarith
    let Q := Real.sqrt x / (Real.log x) ^ B
    let E_init := Finset.Icc 1 (⌈Real.sqrt x⌉₊ - 1)
    let E_sq := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q < (p : ℝ) ∧ p ^ 2 ∣ n)
    let E_two := (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)
    have hcov : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n) ⊆
        E_init ∪ E_sq ∪ E_two ∪ badMediumSet B x ∪ goodMediumExceptionalSet B x := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdef⟩
      rcases mem_exceptional_union_of_one_lt_totalDeficit hx_sw hSmall hnIcc hdef with
        hlt | hsq | h2 | hbad | hgood
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hnIcc).1, by have := Nat.lt_ceil.mpr hlt; omega⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, hsq⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, h2⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hbad)
      · exact Finset.mem_union_right _ hgood
    have hcard_union : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n)).card : ℝ) ≤
        (E_init.card : ℝ) + (E_sq.card : ℝ) + (E_two.card : ℝ) +
          ((badMediumSet B x).card : ℝ) + ((goodMediumExceptionalSet B x).card : ℝ) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := h1.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h3 := h2.trans
        (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
      exact_mod_cast h3.trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _)
    have hE_init_bd : (E_init.card : ℝ) ≤ Real.sqrt x := by
      have hc : E_init.card ≤ ⌈Real.sqrt x⌉₊ - 1 := by dsimp [E_init]; rw [Nat.card_Icc]; omega
      by_cases h0 : ⌈Real.sqrt x⌉₊ = 0
      · have : E_init.card = 0 := by omega
        rw [this, Nat.cast_zero]; exact Real.sqrt_nonneg x
      · have hcast : ((⌈Real.sqrt x⌉₊ - 1 : ℕ) : ℝ) < Real.sqrt x := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg x)]
        exact (Nat.cast_le.mpr hc).trans hcast.le
    have hlogx_pos : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos (Real.exp 1)) hx_ee
      rw [Real.log_exp] at this; exact (Real.exp_pos 1).trans_le this
    have hQ2 : 2 ≤ Q := by
      have h4_rpow : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
        rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
        norm_num; exact hx256
      have hsqrt_eq : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
      dsimp [Q]; rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos B)]
      calc 2 * (Real.log x) ^ B ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
            mul_le_mul (by linarith) (hQ_thr x hx_q) (by positivity) (by positivity)
        _ = Real.sqrt x := hsqrt_eq.symm
    have hE_sq_bd : (E_sq.card : ℝ) ≤ x / Q := card_filter_large_prime_sq_dvd_le hx_pos.le hQ2
    have hE_two_bd := hTwo hx_ee
    have hGood_bd := hGood x (by linarith)
    rw [div_le_iff₀ hx_pos]
    have hmul_tot :
        (Real.sqrt x / x + ((badMediumSet B x).card : ℝ) / x + C_good / (Real.log x) ^ 5 +
          (Real.log x) ^ B / Real.sqrt x +
          C_two * (Real.log (Real.log x) / Real.log x) ^ 2) * x =
        Real.sqrt x + ((badMediumSet B x).card : ℝ) + C_good * x / (Real.log x) ^ 5 +
          (x / Q) + C_two * x * (Real.log (Real.log x) / Real.log x) ^ 2 := by
      dsimp [Q]; field_simp [hx_pos.ne', hlogx_pos.ne']
    linarith
  · have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (nhds 0) := by
      refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc (Real.sqrt x)⁻¹ = Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by
            field_simp [(Real.sqrt_pos.mpr hx).ne']
        _ = Real.sqrt x / x := by rw [Real.mul_self_sqrt hx.le]
    have h2 := badMediumSet_tendsto_of_bv fun x hx ↦ (hBV x hx).1
    have h3 : Tendsto (fun x : ℝ ↦ C_good / (Real.log x) ^ 5) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 5 ≠ 0)).comp Real.tendsto_log_atTop)
    have h4 := tendsto_rpow_log_div_sqrt_zero B
    have h5 : Tendsto (fun x : ℝ ↦ C_two * (Real.log (Real.log x) / Real.log x) ^ 2)
        atTop (nhds 0) := by
      simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        Real.tendsto_log_atTop).pow 2).const_mul C_two
    simpa using (((h1.add h2).add h3).add h4).add h5

/-- **Unconditional density-1 theorem**: `{n ≥ 2 : b_n ∈ {1} ∪ ℙ}` has asymptotic natural
density `1` under standard Lean axioms. -/
theorem hasAsymptoticDensity_one_lcmInc_prime_or_one :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 2 ≤ n ∧ (lcmInc n = 1 ∨ (lcmInc n).Prime)} 1 := by
  classical
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc_div]
  let S : Set ℕ := {n : ℕ | 2 ≤ n ∧ (lcmInc n = 1 ∨ (lcmInc n).Prime)}
  obtain ⟨_, _, ht_def⟩ := tendsto_one_lt_totalDeficit_card_div_zero
  have hE_zero : Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) / x) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_
      (by simpa using ht_def.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S) ⊆
          insert 1 ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n)) := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnS⟩
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hnIcc).1 with rfl | hn2
        · exact Finset.mem_insert_self 1 _
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hnIcc, ?_⟩)
          by_contra! hle
          exact hnS ⟨hn2, lcmInc_eq_one_or_prime_of_totalDeficit_le_one hn2 hle⟩
      have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) ≤
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n)).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      calc (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) / x
          ≤ ((((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n)).card : ℝ) + 1) / x :=
            div_le_div_of_nonneg_right hcard hx_pos.le
        _ = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n)).card : ℝ) / x + x⁻¹ := by
            rw [add_div, one_div]
  have hlo : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hfloor_one : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      calc 1 - 1 / x = (x - 1) / x := by field_simp [hx_pos.ne']
        _ ≤ (⌊x⌋₊ : ℝ) / x :=
            div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hx_pos.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact (div_le_one (by linarith)).mpr (Nat.floor_le (by linarith))
  have hdiff : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x -
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card : ℝ) / x) atTop (nhds 1) := by
    simpa using hfloor_one.sub hE_zero
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 ⌊x⌋₊)
    (p := fun n ↦ n ∈ S)
  rw [Nat.card_Icc] at hpart
  have hnat : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ S)).card =
      ⌊x⌋₊ - ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card := by omega
  have hle : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∉ S)).card ≤ ⌊x⌋₊ := by omega
  rw [Dynamics.prefixCardIcc_eq_card_filter, hnat, Nat.cast_sub hle, sub_div]

/-- **Introductory density-1 theorem**: `{n : ℕ | b_n ∈ {1} ∪ ℙ}` has asymptotic natural density
`1` under standard Lean axioms. -/
theorem hasAsymptoticDensity_one_lcmInc_prime_or_one_all :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | lcmInc n = 1 ∨ (lcmInc n).Prime} 1 := by
  let S : Set ℕ := {n : ℕ | 2 ≤ n ∧ (lcmInc n = 1 ∨ (lcmInc n).Prime)}
  let T : Set ℕ := {n : ℕ | lcmInc n = 1 ∨ (lcmInc n).Prime}
  have hfin : (S ∆ T).Finite := by
    refine ((Set.finite_singleton 0).insert 1).subset fun n hn ↦ ?_
    rcases hn with ⟨hnS, hnT⟩ | ⟨hnT, hnS⟩
    · exact absurd hnS.2 hnT
    · have : ¬ 2 ≤ n := fun h2 ↦ hnS ⟨h2, hnT⟩
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl <;> simp
  exact hasAsymptoticDensity_one_lcmInc_prime_or_one.congr_symmDiff hfin

/-! ### Section 5: Effective Finite Reduction, Computability, and Residual Thinness -/

private lemma four_mul_succ_pow_five_le_two_pow_sub_one :
    ∀ k : ℕ, 36 ≤ k → 4 * (k + 1) ^ 5 ≤ 2 ^ k - 1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow5 : 10 ^ 5 * (m + 2) ^ 5 ≤ 11 ^ 5 * (m + 1) ^ 5 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) 5
    have h11 : 11 ^ 5 ≤ 2 * 10 ^ 5 := by norm_num
    have hmul : 10 ^ 5 * (m + 2) ^ 5 ≤ 10 ^ 5 * (2 * (m + 1) ^ 5) :=
      hpow5.trans (by nlinarith [Nat.mul_le_mul_right ((m + 1) ^ 5) h11])
    have hstep : (m + 2) ^ 5 ≤ 2 * (m + 1) ^ 5 := Nat.le_of_mul_le_mul_left hmul (by positivity)
    set t := 2 ^ m
    have h2m : 1 ≤ t := Nat.one_le_pow m 2 (by norm_num)
    have h2succ : 2 ^ (m + 1) = 2 * t := by dsimp [t]; rw [pow_succ']
    change 4 * (m + 2) ^ 5 ≤ 2 ^ (m + 1) - 1
    rw [h2succ]; omega

private lemma exp_le_two_pow_two_mul_add_one (p : ℕ) :
    Real.exp (p : ℝ) ≤ ((2 ^ (2 * p + 1) : ℕ) : ℝ) := by
  have he3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (p : ℝ) = (Real.exp 1) ^ p := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ p := pow_le_pow_left₀ (Real.exp_pos 1).le he3 p
    _ ≤ (4 : ℝ) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
    _ = ((2 ^ (2 * p) : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]; norm_num
    _ ≤ ((2 ^ (2 * p + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Uniform effective linear threshold for `1`-hit abundance: there exists `M₀ \ge 1` such that
`k \le S^{(1)}_p(p^k - 1)` for every prime `p` and every `k \ge M₀ * p`. -/
theorem exists_checkpoint_bound_mul :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, M₀ * p ≤ k →
      k ≤ oneHitStock p (p ^ k - 1) := by
  obtain ⟨C_sw, _, c_sw, hc_sw, hSW⟩ := exists_siegel_walfisz_primeError 1 (by norm_num)
  obtain ⟨Y₀, _, hsw_exp⟩ := exists_rpow_log_mul_exp_neg_sqrt_le 2 c_sw (4 * C_sw) hc_sw
  let K₀ : ℕ := max 36 (Nat.ceil (2 * Real.log Y₀) + 2)
  let M₀ : ℕ := K₀ + 2
  refine ⟨M₀, by omega, fun {p} hp k hk ↦ ?_⟩
  have hp2 := hp.two_le
  have hk_K₀ : K₀ ≤ k := (show K₀ ≤ M₀ * p by dsimp [M₀]; nlinarith).trans hk
  have hk36 : 36 ≤ k := (le_max_left _ _).trans hk_K₀
  have hk_ceil : Nat.ceil (2 * Real.log Y₀) + 2 ≤ k := (le_max_right _ _).trans hk_K₀
  have hk_2p : 2 * p + 2 ≤ k := by
    have h38 : 38 ≤ M₀ := by dsimp [M₀, K₀]; omega
    exact (by nlinarith : 2 * p + 2 ≤ M₀ * p).trans hk
  let m : ℕ := p ^ k - 1
  let x : ℝ := (m : ℝ)
  have h2pow_le_m : 2 ^ (2 * p + 1) ≤ m := by
    have hpow_le : 2 ^ (2 * p + 2) ≤ p ^ k :=
      (Nat.pow_le_pow_right (by norm_num) hk_2p).trans (Nat.pow_le_pow_left hp2 k)
    have hsplit : 2 ^ (2 * p + 2) = 2 ^ (2 * p + 1) + 2 ^ (2 * p + 1) := by rw [pow_succ]; ring
    dsimp [m]; omega
  have h2powk_le_m : 2 ^ k - 1 ≤ m := by
    have hpow_le : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
    dsimp [m]; omega
  have hx_ge_32 : (32 : ℝ) ≤ x := by
    have h32 : 32 ≤ 2 ^ (2 * p + 1) :=
      (by norm_num : 32 = 2 ^ (2 * 2 + 1)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact show ((32 : ℕ) : ℝ) ≤ (m : ℝ) from by exact_mod_cast h32.trans h2pow_le_m
  have hx4 : 4 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hp_le_logx : (p : ℝ) ≤ Real.log x := by
    have h2p_x : ((2 ^ (2 * p + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2pow_le_m
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
      ((exp_le_two_pow_two_mul_add_one p).trans h2p_x)
  have hm_ge_2km1 : 2 ^ (k - 1) ≤ m := by
    have h2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
      ring
    omega
  have hY₀_le_x : Y₀ ≤ x := by
    have h2pow_real : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_2km1
    have hlog_ge : ((k - 1 : ℕ) : ℝ) * (1 / 2) ≤ Real.log x := by
      have h1 : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h2pow_real
      nlinarith [Real.half_le_log_two, show (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) by positivity]
    have hceil_le : 2 * Real.log Y₀ ≤ ((k - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * Real.log Y₀) ≤ k - 1))
    exact (Real.log_le_log_iff (by linarith) hx_pos).mp (by linarith)
  have hsw_err := hSW x (by linarith) p hp.one_le (by simpa using hp_le_logx) (-1)
    isCoprime_one_left.neg_left
  have herr_ub : C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) ≤
      x / (4 * (Real.log x) ^ 2) := by
    have h1 := hsw_exp x hY₀_le_x
    rw [Real.rpow_two] at h1
    rw [le_div_iff₀ (by positivity)]
    calc C_sw * x * Real.exp (-c_sw * Real.sqrt (Real.log x)) * (4 * (Real.log x) ^ 2)
        = x * (4 * C_sw * (Real.log x) ^ 2 * Real.exp (-c_sw * Real.sqrt (Real.log x))) := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx_pos.le
      _ = x := mul_one x
  have hli_lb : x / (2 * (Real.log x) ^ 2) ≤ TauCeti.Real.logIntegral x / (p.totient : ℝ) := by
    have hpm1_pos : (0 : ℝ) < (p.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
    have hpm1_le : (p.totient : ℝ) ≤ Real.log x := by
      rw [Nat.totient_prime hp]
      exact (by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ p).trans hp_le_logx
    calc x / (2 * (Real.log x) ^ 2) = (x / (2 * Real.log x)) / Real.log x := by ring
      _ ≤ TauCeti.Real.logIntegral x / (p.totient : ℝ) :=
          div_le_div₀ (TauCeti.Real.logIntegral_nonneg (by linarith))
            (div_two_mul_log_le_logIntegral hx4) hpm1_pos hpm1_le
  have hk_add_one_le : (k : ℝ) + 1 ≤ x / (4 * (Real.log x) ^ 2) := by
    have hlogx_le_ksq : Real.log x ≤ (k : ℝ) ^ 2 := by
      have hx_le_pk : x ≤ (p : ℝ) ^ k := by
        dsimp [x, m]; rw [← Nat.cast_pow]; exact_mod_cast Nat.sub_le (p ^ k) 1
      have hlog_p : Real.log (p : ℝ) ≤ (p : ℝ) :=
        (Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos)).trans (by linarith)
      calc Real.log x ≤ Real.log ((p : ℝ) ^ k) := Real.log_le_log hx_pos hx_le_pk
        _ = (k : ℝ) * Real.log (p : ℝ) := Real.log_pow p k
        _ ≤ (k : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (hlog_p.trans (by exact_mod_cast (by omega : p ≤ k)))
              (Nat.cast_nonneg k)
        _ = (k : ℝ) ^ 2 := (sq _).symm
    have hlogx4 : (Real.log x) ^ 2 ≤ (k : ℝ) ^ 4 := by
      calc (Real.log x) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hlogx_pos.le hlogx_le_ksq 2
        _ = (k : ℝ) ^ 4 := by ring
    have hnat5 : 4 * ((k : ℝ) + 1) ^ 5 ≤ x := by
      rw [show (4 : ℝ) * ((k : ℝ) + 1) ^ 5 = ((4 * (k + 1) ^ 5 : ℕ) : ℝ) by push_cast; ring]
      dsimp [x, m]
      exact_mod_cast (four_mul_succ_pow_five_le_two_pow_sub_one k hk36).trans h2powk_le_m
    rw [le_div_iff₀ (by positivity)]
    calc ((k : ℝ) + 1) * (4 * (Real.log x) ^ 2) ≤ ((k : ℝ) + 1) * (4 * (k : ℝ) ^ 4) := by gcongr
      _ ≤ ((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 4) := by gcongr; linarith
      _ = 4 * ((k : ℝ) + 1) ^ 5 := by ring
      _ ≤ x := hnat5
  have hpi_ge : (k : ℝ) + 1 ≤ (Nat.primeCountingMod x p (-1) : ℝ) := by
    have h1 : TauCeti.Real.logIntegral x / (p.totient : ℝ) -
        (Nat.primeCountingMod x p (-1) : ℝ) ≤ |primeModError x p (-1)| := by
      rw [primeModError_def]
      linarith [neg_le_abs ((Nat.primeCountingMod x p (-1) : ℝ) -
        TauCeti.Real.logIntegral x / (p.totient : ℝ))]
    have hdiff_id : x / (2 * (Real.log x) ^ 2) - x / (4 * (Real.log x) ^ 2) =
        x / (4 * (Real.log x) ^ 2) := by ring
    linarith
  have hpi_nat : k + 1 ≤ Nat.primeCountingMod ((p ^ k - 1 : ℕ) : ℝ) p (-1) := by
    exact_mod_cast hpi_ge
  have h2 := primeCountingMod_le_oneHitStock_add_one p (p ^ k - 1)
  omega

/-- Existence of the checkpoint `t_0(p)` for every prime `p`. -/
theorem exists_checkpoint_prime {p : ℕ} (hp : p.Prime) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ k : ℕ, t ≤ k → k ≤ oneHitStock p (p ^ k - 1) := by
  obtain ⟨M₀, _, hbound⟩ := exists_checkpoint_bound_mul
  exact ⟨M₀ * p, by have := hp.two_le; nlinarith, fun k hk ↦ hbound hp k hk⟩

/-- The prime checkpoint `t_0(p)`: least `t \ge 1` with `S^{(1)}_p(p^k - 1) \ge k` for all
`k \ge t` (and `0` if `p` is not prime). -/
@[expose] noncomputable def checkpoint (p : ℕ) : ℕ :=
  if hp : p.Prime then
    @Nat.find (fun t ↦ 1 ≤ t ∧ ∀ k : ℕ, t ≤ k → k ≤ oneHitStock p (p ^ k - 1))
      (Classical.decPred _) (exists_checkpoint_prime hp)
  else 0

/-- Definitional formula for `checkpoint`. -/
lemma checkpoint_def (p : ℕ) :
    checkpoint p = if hp : p.Prime then
      @Nat.find (fun t ↦ 1 ≤ t ∧ ∀ k : ℕ, t ≤ k → k ≤ oneHitStock p (p ^ k - 1))
        (Classical.decPred _) (exists_checkpoint_prime hp)
    else 0 := rfl

/-- At non-prime inputs, `checkpoint` takes the default value `0`. -/
@[simp, grind =]
lemma checkpoint_eq_zero_of_not_prime {p : ℕ} (hp : ¬ p.Prime) : checkpoint p = 0 := by
  rw [checkpoint_def]; split_ifs; rfl

/-- Lower bound `1 \le t_0(p)` for every prime `p`. -/
lemma one_le_checkpoint {p : ℕ} (hp : p.Prime) : 1 ≤ checkpoint p := by
  classical
  rw [checkpoint_def]; split_ifs
  exact (@Nat.find_spec (fun t ↦ 1 ≤ t ∧ ∀ k : ℕ, t ≤ k → k ≤ oneHitStock p (p ^ k - 1))
    (Classical.decPred _) (exists_checkpoint_prime hp)).1

/-- Abundance property of the checkpoint: `k \le S^{(1)}_p(p^k - 1)` for all `k \ge t_0(p)`. -/
theorem le_oneHitStock_of_checkpoint_le {p k : ℕ} (hp : p.Prime) (hk : checkpoint p ≤ k) :
    k ≤ oneHitStock p (p ^ k - 1) := by
  classical
  rw [checkpoint_def] at hk; split_ifs at hk
  exact (@Nat.find_spec (fun t ↦ 1 ≤ t ∧ ∀ j : ℕ, t ≤ j → j ≤ oneHitStock p (p ^ j - 1))
    (Classical.decPred _) (exists_checkpoint_prime hp)).2 k hk

/-- Minimality of the checkpoint `t_0(p)`. -/
theorem checkpoint_le_of_forall {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (h : ∀ k : ℕ, t ≤ k → k ≤ oneHitStock p (p ^ k - 1)) : checkpoint p ≤ t := by
  classical
  rw [checkpoint_def]; split_ifs
  exact @Nat.find_min' (fun s ↦ 1 ≤ s ∧ ∀ k : ℕ, s ≤ k → k ≤ oneHitStock p (p ^ k - 1))
    (Classical.decPred _) (exists_checkpoint_prime hp) t ⟨ht, h⟩

/-- Lower-bound criterion: if `oneHitStock p (p^k - 1) < k`, then `k + 1 \le checkpoint p`. -/
theorem succ_le_checkpoint_of_oneHitStock_lt {p k : ℕ} (hp : p.Prime)
    (hlt : oneHitStock p (p ^ k - 1) < k) : k + 1 ≤ checkpoint p := by
  by_contra! hle
  have hcp : checkpoint p ≤ k := by omega
  have := le_oneHitStock_of_checkpoint_le hp hcp; omega

private lemma primrecPred_prime : PrimrecPred Nat.Prime := by
  let R : ℕ → ℕ → Prop := fun d q ↦ ¬ (2 ≤ d) ∨ q % d ≠ 0
  have hR : PrimrecRel R :=
    PrimrecPred.or (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst).not
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not
  have hforall : PrimrecPred (fun q : ℕ ↦ ∀ d < q, R d q) :=
    (PrimrecRel.forall_lt hR).comp Primrec.id Primrec.id
  refine (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.id) hforall).of_eq
    fun q ↦ ?_
  dsimp only [id_eq]; constructor
  · rintro ⟨hq2, hdiv⟩; by_contra hnp
    have hmin := Nat.minFac_prime (by omega : q ≠ 1)
    have hlt : q.minFac < q := by
      rcases lt_or_eq_of_le (Nat.minFac_le (by omega : 0 < q)) with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ hmin) hnp
    rcases hdiv q.minFac hlt with hbad | hmod
    · exact hbad hmin.two_le
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd q))
  · intro hq; refine ⟨hq.two_le, fun d hdq ↦ ?_⟩
    by_cases hd2 : 2 ≤ d
    · right; intro hmod
      rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr hmod) with rfl | rfl <;> omega
    · exact Or.inl hd2

private lemma oneHitStock_eq_list_filter_length (p m : ℕ) :
    oneHitStock p m = ((List.range (m + 1)).filter
      (fun q : ℕ ↦ 1 ≤ q ∧ q.Prime ∧ q ≠ 3 ∧ (q + 1) % p = 0)).length := by
  rw [oneHitStock_eq_card_filter_dvd]
  have hnodup : ((List.range (m + 1)).filter
      (fun q : ℕ ↦ 1 ≤ q ∧ q.Prime ∧ q ≠ 3 ∧ (q + 1) % p = 0)).Nodup :=
    (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext q
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨Nat.lt_succ_iff.mpr h2, h1, h3, h4, Nat.dvd_iff_mod_eq_zero.mp h5⟩
  · rintro ⟨hq, h1, h2, h3, h4⟩
    exact ⟨⟨h1, Nat.lt_succ_iff.mp hq⟩, h2, h3, Nat.dvd_iff_mod_eq_zero.mpr h4⟩

private lemma primrec₂_oneHitStock : Primrec₂ oneHitStock := by
  let R : ℕ → ℕ → Prop := fun q p ↦ 1 ≤ q ∧ q.Prime ∧ q ≠ 3 ∧ (q + 1) % p = 0
  have hR : PrimrecRel R :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 1) Primrec.fst)
      (PrimrecPred.and (primrecPred_prime.comp Primrec.fst)
        (PrimrecPred.and (Primrec.eq.comp Primrec.fst (Primrec.const 3)).not
          (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
            (Primrec.const 0))))
  have hfilt : Primrec₂ fun (m p : ℕ) ↦
      ((List.range (m + 1)).filter (fun q ↦ decide (R q p))).length :=
    Primrec.list_length.comp₂
      (hR.listFilter.comp₂ (Primrec.list_range.comp (Primrec.succ.comp Primrec₂.left))
        Primrec₂.right)
  exact (hfilt.swap).of_eq fun p m ↦ by simpa [R] using (oneHitStock_eq_list_filter_length p m).symm

private lemma list_range_findIdx_spec {p : ℕ → Bool} {n k : ℕ} (hk : k < n) (hpk : p k = true) :
    let idx := (List.range n).findIdx p
    idx ≤ k ∧ p idx = true ∧ ∀ j < idx, p j = false := by
  have hlen : (List.range n).findIdx p < (List.range n).length :=
    List.findIdx_lt_length_of_exists ⟨k, List.mem_range.mpr hk, hpk⟩
  have hspec : p (List.range n)[(List.range n).findIdx p] = true := List.findIdx_getElem
  have hle : (List.range n).findIdx p ≤ k := by
    by_contra! hlt
    have hnot : p (List.range n)[k] = false := List.not_of_lt_findIdx hlt
    simp only [List.getElem_range] at hnot; rw [hpk] at hnot; contradiction
  refine ⟨hle, ?_, fun j hj ↦ ?_⟩
  · simpa [List.getElem_range] using hspec
  · simpa [List.getElem_range] using List.not_of_lt_findIdx hj

/-- Primitive recursiveness of the prime checkpoint function `p \mapsto t_0(p)`. -/
theorem primrec_checkpoint : Primrec checkpoint := by
  classical
  obtain ⟨M₀, hM₀, hbound⟩ := exists_checkpoint_bound_mul
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let P : ℕ → ℕ × ℕ → Prop := fun k pt ↦ ¬ (pt.2 ≤ k) ∨ k ≤ oneHitStock pt.1 (pt.1 ^ k - 1)
  have hP : PrimrecRel P :=
    PrimrecPred.or (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).not
      (Primrec.nat_le.comp Primrec.fst
        (primrec₂_oneHitStock.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.nat_sub.comp (hpow.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
            (Primrec.const 1))))
  let Q_pred : ℕ → ℕ → Prop := fun p t ↦ 1 ≤ t ∧ ∀ k ∈ List.range (M₀ * p), P k (p, t)
  have hQ : PrimrecRel Q_pred :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd)
      ((PrimrecRel.forall_mem_list hP).comp
        (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const M₀) Primrec.fst))
        (Primrec.pair Primrec.fst Primrec.snd))
  let algo : ℕ → ℕ := fun p ↦
    if p.Prime then (List.range (M₀ * p + 1)).findIdx (fun t ↦ decide (Q_pred p t)) else 0
  have halgo : Primrec algo :=
    Primrec.ite primrecPred_prime
      (Primrec.list_findIdx (Primrec.list_range.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const M₀) Primrec.id))) hQ.decide)
      (Primrec.const 0)
  refine halgo.of_eq fun p ↦ ?_
  dsimp [algo]; split_ifs with hp
  · have hM₀p : 1 ≤ M₀ * p := by nlinarith [hp.two_le]
    have htrue : decide (Q_pred p (M₀ * p)) = true := by
      simp only [decide_eq_true_eq, Q_pred, hM₀p, true_and]
      intro k hk; rw [List.mem_range] at hk; left; omega
    obtain ⟨_, ht₀_spec, ht₀_min⟩ := list_range_findIdx_spec
      (p := fun t ↦ decide (Q_pred p t)) (n := M₀ * p + 1) (k := M₀ * p) (by omega) htrue
    set t₀ := (List.range (M₀ * p + 1)).findIdx (fun t ↦ decide (Q_pred p t))
    have ht₀_prop : 1 ≤ t₀ ∧ ∀ k : ℕ, t₀ ≤ k → k ≤ oneHitStock p (p ^ k - 1) := by
      rw [decide_eq_true_eq] at ht₀_spec
      refine ⟨ht₀_spec.1, fun k hk ↦ ?_⟩
      by_cases hk_lt : k < M₀ * p
      · rcases ht₀_spec.2 k (List.mem_range.mpr hk_lt) with hnot | hok
        · exact absurd hk hnot
        · exact hok
      · exact hbound hp k (not_lt.mp hk_lt)
    refine le_antisymm ?_ (checkpoint_le_of_forall hp ht₀_prop.1 ht₀_prop.2)
    by_contra! hlt_cp
    have hfalse := ht₀_min (checkpoint p) hlt_cp
    rw [decide_eq_false_iff_not] at hfalse
    apply hfalse; refine ⟨one_le_checkpoint hp, fun k _ ↦ ?_⟩
    by_cases hck : checkpoint p ≤ k
    · exact Or.inr (le_oneHitStock_of_checkpoint_le hp hck)
    · exact Or.inl hck
  · exact (checkpoint_eq_zero_of_not_prime hp).symm

/-- Turing computability of the prime checkpoint function `p \mapsto t_0(p)`. -/
theorem computable_checkpoint : Computable checkpoint := primrec_checkpoint.to_comp

/-- Effective finite threshold `N^*(P_0) = \max_{p \le P_0,\, p \in \mathbb{P}} p^{t_0(p)}`. -/
@[expose] noncomputable def thresholdNStar (P₀ : ℕ) : ℕ :=
  ((Finset.Icc 1 P₀).filter Nat.Prime).sup (fun p ↦ p ^ checkpoint p)

/-- Definitional formula for `thresholdNStar`. -/
lemma thresholdNStar_def (P₀ : ℕ) :
    thresholdNStar P₀ = ((Finset.Icc 1 P₀).filter Nat.Prime).sup (fun p ↦ p ^ checkpoint p) := rfl

/-- Bound `p^{t_0(p)} \le N^*(P_0)` for every prime `p \le P_0`. -/
lemma pow_checkpoint_le_thresholdNStar {P₀ p : ℕ} (hp : p.Prime) (hpP₀ : p ≤ P₀) :
    p ^ checkpoint p ≤ thresholdNStar P₀ := by
  rw [thresholdNStar_def]
  exact Finset.le_sup (f := fun q ↦ q ^ checkpoint q)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpP₀⟩, hp⟩)

/-- Lower bound `2 \le N^*(P_0)` for `2 \le P_0`. -/
lemma two_le_thresholdNStar {P₀ : ℕ} (hP₀ : 2 ≤ P₀) : 2 ≤ thresholdNStar P₀ := by
  have h2p : Nat.Prime 2 := by decide
  have hne : checkpoint 2 ≠ 0 := by have := one_le_checkpoint h2p; omega
  exact (Nat.le_self_pow hne 2).trans (pow_checkpoint_le_thresholdNStar h2p hP₀)

private lemma foldl_max_eq_sup (f : ℕ → ℕ) (l : List ℕ) (acc : ℕ) :
    l.foldl (fun a p ↦ max a (f p)) acc = max acc (l.toFinset.sup f) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert]
    exact max_assoc acc (f a) _

/-- Primitive recursiveness of `P_0 \mapsto N^*(P_0)`. -/
theorem primrec_thresholdNStar : Primrec thresholdNStar := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  let algo : ℕ → ℕ := fun P₀ ↦
    ((List.range (P₀ + 1)).filter (fun p ↦ decide (p.Prime))).foldl
      (fun acc p ↦ max acc (p ^ checkpoint p)) 0
  have halgo : Primrec algo :=
    Primrec.list_foldl
      ((Primrec.listFilter primrecPred_prime).comp (Primrec.list_range.comp Primrec.succ))
      (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (hpow.comp (Primrec.snd.comp Primrec.snd)
          (primrec_checkpoint.comp (Primrec.snd.comp Primrec.snd)))).to₂
  refine halgo.of_eq fun P₀ ↦ ?_
  dsimp [algo]
  rw [foldl_max_eq_sup (fun p ↦ p ^ checkpoint p), thresholdNStar_def, Nat.zero_max]
  congr 1; ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp_lt, hp⟩ ↦ ⟨⟨hp.one_le, by omega⟩, hp⟩, fun ⟨⟨_, hpP₀⟩, hp⟩ ↦ ⟨by omega, hp⟩⟩

/-- Turing computability of `P_0 \mapsto N^*(P_0)`. -/
theorem computable_thresholdNStar : Computable thresholdNStar := primrec_thresholdNStar.to_comp

/-- Elimination of small-prime deficits above `N^*(P_0)`. -/
theorem oneHitDeficit_eq_zero_of_thresholdNStar_le {P₀ n p : ℕ} (hn : thresholdNStar P₀ ≤ n)
    (hp : p.Prime) (hpP₀ : p ≤ P₀) : oneHitDeficit p n = 0 := by
  have hpow_le : p ^ checkpoint p ≤ n := (pow_checkpoint_le_thresholdNStar hp hpP₀).trans hn
  have hne : checkpoint p ≠ 0 := by have := one_le_checkpoint hp; omega
  have hn2 : 2 ≤ n := (hp.two_le.trans (Nat.le_self_pow hne p)).trans hpow_le
  let k := n.factorization p
  have hk_le_stock : k ≤ oneHitStock p (n - 1) := by
    by_cases hkc : k ≤ checkpoint p
    · have : 1 ≤ p ^ checkpoint p := Nat.one_le_pow _ _ hp.pos
      exact hkc.trans
        ((le_oneHitStock_of_checkpoint_le hp le_rfl).trans (oneHitStock_mono p (by omega)))
    · have hpk_le : p ^ k ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      exact (le_oneHitStock_of_checkpoint_le hp (not_le.mp hkc).le).trans
        (oneHitStock_mono p (by omega))
  rw [oneHitDeficit_def]
  change k - oneHitStock p (n - 1) = 0; omega

private lemma oneHitStock_ge_of_witnesses {p m : ℕ} (s : Finset ℕ)
    (hs : ∀ q ∈ s, q ≤ m ∧ q.Prime ∧ q ≠ 3 ∧ p ∣ q + 1) : s.card ≤ oneHitStock p m := by
  rw [oneHitStock_eq_card_filter_dvd]
  refine Finset.card_le_card fun q hq ↦ ?_
  rcases hs q hq with ⟨hqm, hqp, hq3, hdvd⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, hqm⟩, hqp, hq3, hdvd⟩

/-- Concrete small-prime verification (`p = 2`, `k = 3`): `S^{(1)}_2(7) = 2`. -/
theorem oneHitStock_two_seven : oneHitStock 2 (2 ^ 3 - 1) = 2 := by
  rw [oneHitStock_eq_card_filter_dvd]; decide

/-- Concrete checkpoint lower bound (`p = 2`): `4 \le t_0(2)`. -/
theorem four_le_checkpoint_two : 4 ≤ checkpoint 2 :=
  succ_le_checkpoint_of_oneHitStock_lt Nat.prime_two
    (oneHitStock_two_seven.trans_lt (by norm_num : 2 < 3))

/-- Concrete abundance check (`p = 2`, `k = 4`): `4 \le S^{(1)}_2(15)`. -/
theorem four_le_oneHitStock_two_fifteen : 4 ≤ oneHitStock 2 (2 ^ 4 - 1) := by
  rw [oneHitStock_eq_card_filter_dvd]; decide

/-- Concrete small-prime verification (`p = 3`, `k = 1`): `S^{(1)}_3(2) = 1`. -/
theorem oneHitStock_three_two : oneHitStock 3 (3 ^ 1 - 1) = 1 := by
  rw [oneHitStock_eq_card_filter_dvd]; decide

/-- Concrete abundance check (`p = 3`, `k = 1`): `1 \le S^{(1)}_3(2)`. -/
theorem one_le_oneHitStock_three_two : 1 ≤ oneHitStock 3 (3 ^ 1 - 1) := by
  rw [oneHitStock_three_two]

/-- Concrete small-prime verification (`p = 5`, `k = 2`): `S^{(1)}_5(24) = 1`. -/
theorem oneHitStock_five_24 : oneHitStock 5 (5 ^ 2 - 1) = 1 := by
  rw [oneHitStock_eq_card_filter_dvd]; decide

/-- Concrete checkpoint lower bound (`p = 5`): `3 \le t_0(5)`. -/
theorem three_le_checkpoint_five : 3 ≤ checkpoint 5 :=
  succ_le_checkpoint_of_oneHitStock_lt (by norm_num)
    (oneHitStock_five_24.trans_lt (by norm_num : 1 < 2))

/-- Concrete abundance check (`p = 5`, `k = 3`): `3 \le S^{(1)}_5(124)`. -/
theorem three_le_oneHitStock_five_124 : 3 ≤ oneHitStock 5 (5 ^ 3 - 1) := by
  refine (by norm_num : 3 ≤ ({19, 29, 59} : Finset ℕ).card).trans
    (oneHitStock_ge_of_witnesses {19, 29, 59} fun q hq ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete small-prime verification (`p = 7`, `k = 1`): `S^{(1)}_7(6) = 0`. -/
theorem oneHitStock_seven_six : oneHitStock 7 (7 ^ 1 - 1) = 0 := by
  rw [oneHitStock_eq_card_filter_dvd]; decide

/-- Concrete checkpoint lower bound (`p = 7`): `2 \le t_0(7)`. -/
theorem two_le_checkpoint_seven : 2 ≤ checkpoint 7 :=
  succ_le_checkpoint_of_oneHitStock_lt (by norm_num)
    (oneHitStock_seven_six.trans_lt (by norm_num : 0 < 1))

/-- Concrete abundance check (`p = 7`, `k = 2`): `2 \le S^{(1)}_7(48)`. -/
theorem two_le_oneHitStock_seven_48 : 2 ≤ oneHitStock 7 (7 ^ 2 - 1) := by
  refine (by norm_num : 2 ≤ ({13, 41} : Finset ℕ).card).trans
    (oneHitStock_ge_of_witnesses {13, 41} fun q hq ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete small-prime verification (`p = 11`, `k = 1`): `S^{(1)}_{11}(10) = 0`. -/
theorem oneHitStock_eleven_ten : oneHitStock 11 (11 ^ 1 - 1) = 0 := by
  rw [oneHitStock_eq_card_filter_dvd]; decide

/-- Concrete checkpoint lower bound (`p = 11`): `2 \le t_0(11)`. -/
theorem two_le_checkpoint_eleven : 2 ≤ checkpoint 11 :=
  succ_le_checkpoint_of_oneHitStock_lt (by norm_num)
    (oneHitStock_eleven_ten.trans_lt (by norm_num : 0 < 1))

/-- Concrete abundance check (`p = 11`, `k = 2`): `2 \le S^{(1)}_{11}(120)`. -/
theorem two_le_oneHitStock_eleven_120 : 2 ≤ oneHitStock 11 (11 ^ 2 - 1) := by
  refine (by norm_num : 2 ≤ ({43, 109} : Finset ℕ).card).trans
    (oneHitStock_ge_of_witnesses {43, 109} fun q hq ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete small-prime verification (`p = 13`, `k = 2`): `S^{(1)}_{13}(168) = 1`. -/
theorem oneHitStock_thirteen_168 : oneHitStock 13 (13 ^ 2 - 1) = 1 := by
  rw [oneHitStock_eq_card_filter_dvd]
  have heq : (Finset.Icc 1 (13 ^ 2 - 1)).filter
      (fun q : ℕ ↦ q.Prime ∧ q ≠ 3 ∧ 13 ∣ q + 1) = {103} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩⟩
    rintro ⟨⟨_, _⟩, hqp, _, ⟨m, hm⟩⟩
    have hm1 : 1 ≤ m := by omega
    have hm13 : m ≤ 13 := by omega
    have hq_eq : q = 13 * m - 1 := by omega
    by_cases hm8 : m = 8
    · omega
    · rw [hq_eq] at hqp
      interval_cases m <;> first | exact absurd rfl hm8 | norm_num at hqp
  rw [heq, Finset.card_singleton]

/-- Concrete checkpoint lower bound (`p = 13`): `3 \le t_0(13)`. -/
theorem three_le_checkpoint_thirteen : 3 ≤ checkpoint 13 :=
  succ_le_checkpoint_of_oneHitStock_lt (by norm_num)
    (oneHitStock_thirteen_168.trans_lt (by norm_num : 1 < 2))

/-- Concrete abundance check (`p = 13`, `k = 3`): `3 \le S^{(1)}_{13}(2196)`. -/
theorem three_le_oneHitStock_thirteen_2196 : 3 ≤ oneHitStock 13 (13 ^ 3 - 1) := by
  refine (by norm_num : 3 ≤ ({103, 181, 233} : Finset ℕ).card).trans
    (oneHitStock_ge_of_witnesses {103, 181, 233} fun q hq ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Effective finite reduction** (prime-divisor form): for `P₀ \ge 2` and `n \ge N^*(P₀)`,
every prime divisor `p \mid b_n` satisfies `p > P₀` (regardless of whether `b_n` is prime or
composite). -/
theorem prime_dvd_lcmInc_gt_of_thresholdNStar_le {P₀ n p : ℕ} (hP₀ : 2 ≤ P₀)
    (hn : thresholdNStar P₀ ≤ n) (hp : p.Prime) (hpdvd : p ∣ lcmInc n) : P₀ < p := by
  have hn2 : 2 ≤ n := (two_le_thresholdNStar hP₀).trans hn
  have hpos_def : 0 < oneHitDeficit p n := by
    rw [← factorization_oneHitCompanion n p]
    exact hp.factorization_pos_of_dvd (oneHitCompanion_pos n).ne'
      (hpdvd.trans (lcmInc_dvd_oneHitCompanion hn2))
  by_contra! hp_le
  have := oneHitDeficit_eq_zero_of_thresholdNStar_le hn hp hp_le; omega

/-- **Effective finite reduction** (`primeFactors` form): for `P₀ \ge 2` and `n \ge N^*(P₀)`, if
`b_n \notin \{1\} \cup \mathbb{P}`, then `(b_n).\mathrm{primeFactors}` is nonempty (in fact has
at least two prime factors, counting multiplicity) and every `p \in (b_n).\mathrm{primeFactors}`
satisfies `p > P₀`. -/
theorem mem_primeFactors_lcmInc_gt_of_thresholdNStar_le {P₀ n : ℕ} (hP₀ : 2 ≤ P₀)
    (hn : thresholdNStar P₀ ≤ n) (hnot : ¬ (lcmInc n = 1 ∨ (lcmInc n).Prime)) :
    (lcmInc n).primeFactors.Nonempty ∧ ∀ p ∈ (lcmInc n).primeFactors, P₀ < p := by
  have hn2 : 2 ≤ n := (two_le_thresholdNStar hP₀).trans hn
  have hne1 : lcmInc n ≠ 1 := fun h1 ↦ hnot (Or.inl h1)
  have hgt1 : 1 < lcmInc n := lt_of_le_of_ne (one_le_lcmInc hn2) hne1.symm
  refine ⟨⟨(lcmInc n).minFac, Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hne1, Nat.minFac_dvd _, by omega⟩⟩,
    fun p hp ↦ prime_dvd_lcmInc_gt_of_thresholdNStar_le hP₀ hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

/-- **Introductory effective finite reduction theorem**: `N^*` is computable, and for `P₀ \ge 2`
and `n \ge N^*(P₀)`, any counterexample `b_n \notin \{1\} \cup \mathbb{P}` has a nonempty set of
prime factors, all of which exceed `P₀`. -/
theorem finite_reduction_intro :
    Computable thresholdNStar ∧
      ∀ P₀ : ℕ, 2 ≤ P₀ → ∀ n : ℕ, thresholdNStar P₀ ≤ n →
        ¬ (lcmInc n = 1 ∨ (lcmInc n).Prime) →
          (lcmInc n).primeFactors.Nonempty ∧ ∀ p ∈ (lcmInc n).primeFactors, P₀ < p :=
  ⟨computable_thresholdNStar, fun _ hP₀ _ hn hnot ↦
    mem_primeFactors_lcmInc_gt_of_thresholdNStar_le hP₀ hn hnot⟩

/-- **Residual thinness above `N^*(P_0)`**: for fixed `P₀ \ge 2`, integers `n \in [N^*(P_0), x]`
with `\sum_p \delta^{(1)}_p(n) > 1` have size `o(x)` and decompose for large `x` into small `n`,
large squared primes, two distinct large primes, `badMediumSet`, and
`goodMediumExceptionalSet`. -/
theorem exists_residual_one_lt_totalDeficit_isLittleO {P₀ : ℕ} (hP₀ : 2 ≤ P₀) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun x : ℝ ↦
          (((Finset.Icc (thresholdNStar P₀) ⌊x⌋₊).filter
            (fun n ↦ 1 < totalDeficit n)).card : ℝ) / x)
        atTop (nhds 0) ∧
      ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
        ∀ n ∈ (Finset.Icc (thresholdNStar P₀) ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n),
          (n : ℝ) < Real.sqrt x ∨
            (∃ p : ℕ, p.Prime ∧ Real.sqrt x / (Real.log x) ^ B < (p : ℝ) ∧ p ^ 2 ∣ n) ∨
            (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
              Real.sqrt x / (Real.log x) ^ B < (p₁ : ℝ) ∧
              Real.sqrt x / (Real.log x) ^ B < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) ∨
            n ∈ badMediumSet B x ∨ n ∈ goodMediumExceptionalSet B x := by
  obtain ⟨B, hB, ht_def⟩ := tendsto_one_lt_totalDeficit_card_div_zero
  obtain ⟨X_sw, _, hSmall⟩ := exists_small_primes_oneHitDeficit_eq_zero B hB
  have hN1 : 1 ≤ thresholdNStar P₀ := le_trans (by omega) (two_le_thresholdNStar hP₀)
  refine ⟨B, hB, ?_, max X_sw 4, fun x hx n hn ↦ ?_⟩
  · refine squeeze_zero' ?_ ?_ ht_def
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hsub : (Finset.Icc (thresholdNStar P₀) ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n) ⊆
          (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 1 < totalDeficit n) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_left hN1)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by linarith)
  · rcases Finset.mem_filter.mp hn with ⟨hnIcc, hdef⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn_N, hn_x⟩
    exact mem_exceptional_union_of_one_lt_totalDeficit ((le_max_left _ _).trans hx) hSmall
      (Finset.mem_Icc.mpr ⟨hN1.trans hn_N, hn_x⟩) hdef

end Papers.arxiv_2510_18891
