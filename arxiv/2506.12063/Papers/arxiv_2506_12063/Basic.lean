module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "On the Density of
   Prime Imbalances in the Unit Interval", arXiv:2506.12063 (v1),
   https://arxiv.org/abs/2506.12063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prime Imbalances: Basic Definitions, Algebraic Bounds, and Preliminary Prime Estimates

This module formalizes the foundational definitions, algebraic approximation bounds, Bertrand's
postulate, and the elementary lower bound on the prime counting function from
Paul Alexander Bilokon, *On the Density of Prime Imbalances in the Unit Interval*
(`arXiv:2506.12063v1`).

## Main declarations

- `Papers.arxiv_2506_12063.primeImbalance`: normalized difference `(p - q) / (p + q)` of two
  natural numbers
- `Papers.arxiv_2506_12063.primeImbalances`: the set
  `S = {(p - q) / (p + q) : p, q prime, p > q}` of prime imbalances in `(0, 1)`
- `Papers.arxiv_2506_12063.truncatedPrimeImbalances`: finite approximation `S_N` restricting
  primes to `p, q ≤ N`
- `Papers.arxiv_2506_12063.targetPrimeRatio`: target ratio `r = (1 + t) / (1 - t)` for
  `t ∈ (0, 1)`
- `Papers.arxiv_2506_12063.abs_primeImbalance_sub_target_lt`: quantitative error bound
  `|(p - q) / (p + q) - t| < 3 * δ` when `|p - q * r| ≤ δ * q * r` with `δ > 0`
- `Papers.arxiv_2506_12063.bertrand_postulate`: strict Bertrand's postulate `n < p < 2 * n` for
  every `n ≥ 2`
- `Papers.arxiv_2506_12063.primeCounting_ge_div_two_mul_log`: prime counting lower bound
  `π(x) ≥ x / (2 * log x)` for all `x ≥ 25`
- `Papers.arxiv_2506_12063.truncatedPrimeImbalances_finite`: finiteness of each truncated set
  `S_N`

## Source correspondence

- Equation (1), `main__2_.tex` lines 26–29
- Theorem 2, `main__2_.tex` lines 43–45
- Lemma 1, `main__2_.tex` lines 47–53
- Algebraic error identity and estimate in the proof of Lemma 2, `main__2_.tex` lines 66 and 71–78
- Truncated set `S_N` in the proof of Lemma 3, `main__2_.tex` line 86

## Formalization notes

- `main__2_.tex` lines 73–74 contain algebraic typos in the intermediate expressions of the proof
  of Lemma 2, which do not equal `|(p - q) / (p + q) - t|` (whose exact numerator is
  `2 * q * (p - q * r)`). These intermediate expressions are refuted in
  `Papers.arxiv_2506_12063.lemma2_proof_algebra_counterexample` and repaired in
  `Papers.arxiv_2506_12063.primeImbalance_sub_target_eq` and
  `Papers.arxiv_2506_12063.abs_primeImbalance_sub_target_lt`.
-/

public section

namespace Papers.arxiv_2506_12063

/-- Normalized difference `(p - q) / (p + q)` measuring the imbalance between `p` and `q`. -/
@[expose] noncomputable def primeImbalance (p q : ℕ) : ℝ :=
  ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))

/-- Definitional unfolding of `primeImbalance`. -/
theorem primeImbalance_def (p q : ℕ) :
    primeImbalance p q = ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) :=
  rfl

@[simp]
theorem primeImbalance_apply (p q : ℕ) :
    primeImbalance p q = ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) :=
  rfl

/-- If `0 < q < p`, then the normalized imbalance `(p - q) / (p + q)` is strictly positive. -/
theorem primeImbalance_pos {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    0 < primeImbalance p q := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqp' : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
  rw [primeImbalance_def]
  positivity

/-- If `0 < q < p`, then the normalized imbalance `(p - q) / (p + q)` is strictly less than `1`. -/
theorem primeImbalance_lt_one {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    primeImbalance p q < 1 := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqp' : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
  rw [primeImbalance_def, div_lt_one (by linarith)]
  linarith

/-- If `0 < q < p`, then `primeImbalance p q` lies in the open unit interval `(0, 1)`. -/
theorem primeImbalance_mem_Ioo {p q : ℕ} (hq : 0 < q) (hqp : q < p) :
    primeImbalance p q ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨primeImbalance_pos hq hqp, primeImbalance_lt_one hq hqp⟩

/-- The set `S = {(p - q) / (p + q) : p, q prime, p > q}` of normalized prime differences. -/
@[expose] def primeImbalances : Set ℝ :=
  {x : ℝ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ x = primeImbalance p q}

/-- Definitional unfolding of `primeImbalances`. -/
theorem primeImbalances_def :
    primeImbalances = {x : ℝ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ x = primeImbalance p q} :=
  rfl

@[simp]
theorem mem_primeImbalances_iff {x : ℝ} :
    x ∈ primeImbalances ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ x = primeImbalance p q :=
  Iff.rfl

/-- Every pair of primes `q < p` produces an element of `primeImbalances`. -/
theorem primeImbalance_mem_primeImbalances {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    primeImbalance p q ∈ primeImbalances :=
  ⟨p, q, hp, hq, hqp, rfl⟩

/-- Every element of `primeImbalances` lies in the open unit interval `(0, 1)`. -/
theorem primeImbalances_subset_Ioo : primeImbalances ⊆ Set.Ioo (0 : ℝ) 1 := by
  rintro x ⟨p, q, _, hq, hqp, rfl⟩
  exact primeImbalance_mem_Ioo hq.pos hqp

/-- The set `primeImbalances` is nonempty (witnessed by the prime pair `(3, 2)`). -/
theorem primeImbalances_nonempty : primeImbalances.Nonempty :=
  ⟨primeImbalance 3 2, primeImbalance_mem_primeImbalances Nat.prime_three Nat.prime_two (by decide)⟩

/-- The truncated set `S_N = {(p - q) / (p + q) : p, q ≤ N prime, p > q}`. -/
@[expose] def truncatedPrimeImbalances (N : ℕ) : Set ℝ :=
  {x : ℝ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ N ∧ q ≤ N ∧ q < p ∧ x = primeImbalance p q}

/-- Definitional unfolding of `truncatedPrimeImbalances`. -/
theorem truncatedPrimeImbalances_def (N : ℕ) :
    truncatedPrimeImbalances N =
      {x : ℝ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ N ∧ q ≤ N ∧ q < p ∧ x = primeImbalance p q} :=
  rfl

@[simp]
theorem mem_truncatedPrimeImbalances_iff {N : ℕ} {x : ℝ} :
    x ∈ truncatedPrimeImbalances N ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ N ∧ q ≤ N ∧ q < p ∧ x = primeImbalance p q :=
  Iff.rfl

/-- The truncated sets `S_N` are monotone in the bound `N`. -/
theorem truncatedPrimeImbalances_mono {M N : ℕ} (hMN : M ≤ N) :
    truncatedPrimeImbalances M ⊆ truncatedPrimeImbalances N := by
  rintro x ⟨p, q, hp, hq, hpM, hqM, hqp, rfl⟩
  exact ⟨p, q, hp, hq, hpM.trans hMN, hqM.trans hMN, hqp, rfl⟩

/-- Every truncated set `S_N` is contained in `primeImbalances`. -/
theorem truncatedPrimeImbalances_subset_primeImbalances (N : ℕ) :
    truncatedPrimeImbalances N ⊆ primeImbalances := by
  rintro x ⟨p, q, hp, hq, _, _, hqp, rfl⟩
  exact primeImbalance_mem_primeImbalances hp hq hqp

/-- Every truncated set `S_N` is finite. -/
theorem truncatedPrimeImbalances_finite (N : ℕ) : (truncatedPrimeImbalances N).Finite := by
  have hsub : truncatedPrimeImbalances N ⊆
      (fun pq : ℕ × ℕ ↦ primeImbalance pq.1 pq.2) ''
        ↑((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))) := by
    rintro x ⟨p, q, _, _, hpN, hqN, _, rfl⟩
    exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpN),
       Finset.mem_range.mpr (Nat.lt_succ_of_le hqN)⟩), rfl⟩
  exact ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).finite_toSet.image _ |>.subset hsub

/-- The target ratio `r = (1 + t) / (1 - t)` solving `(p - q) / (p + q) = t` for `p / q`. -/
@[expose] noncomputable def targetPrimeRatio (t : ℝ) : ℝ :=
  (1 + t) / (1 - t)

/-- Definitional unfolding of `targetPrimeRatio`. -/
theorem targetPrimeRatio_def (t : ℝ) :
    targetPrimeRatio t = (1 + t) / (1 - t) :=
  rfl

@[simp]
theorem targetPrimeRatio_apply (t : ℝ) :
    targetPrimeRatio t = (1 + t) / (1 - t) :=
  rfl

/-- For `t ∈ (0, 1)`, the target ratio `r = (1 + t) / (1 - t)` satisfies `1 < r`. -/
theorem one_lt_targetPrimeRatio {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    1 < targetPrimeRatio t := by
  rw [targetPrimeRatio_def, one_lt_div (by linarith [ht.2])]
  linarith [ht.1]

/-- For `t ∈ (0, 1)`, the target ratio `r = (1 + t) / (1 - t)` is strictly positive. -/
theorem targetPrimeRatio_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < targetPrimeRatio t :=
  zero_lt_one.trans (one_lt_targetPrimeRatio ht)

/-- Exact identity `(q * r - q) / (q * r + q) = t` for `r = (1 + t) / (1 - t)` and `t ≠ 1`,
`q ≠ 0`. -/
theorem imbalance_eq_target_of_mul {t : ℝ} (ht : t ≠ 1) {q : ℝ} (hq : q ≠ 0) :
    (q * targetPrimeRatio t - q) / (q * targetPrimeRatio t + q) = t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [targetPrimeRatio_def]
  field_simp
  ring

/-- Exact algebraic decomposition of the approximation error `(p - q) / (p + q) - t` in terms
of `p - q * r`. -/
theorem primeImbalance_sub_target_eq {p q : ℕ} (hq : 0 < q) {t : ℝ} (ht : t ≠ 1) :
    primeImbalance p q - t =
      2 * (q : ℝ) * ((p : ℝ) - (q : ℝ) * targetPrimeRatio t) /
        (((p : ℝ) + (q : ℝ)) * ((q : ℝ) * targetPrimeRatio t + (q : ℝ))) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hpq : (p : ℝ) + (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    positivity
  have hrq : (q : ℝ) * targetPrimeRatio t + (q : ℝ) ≠ 0 := by
    rw [targetPrimeRatio_def]
    have : (q : ℝ) * ((1 + t) / (1 - t)) + (q : ℝ) = 2 * (q : ℝ) / (1 - t) := by
      field_simp
      ring
    rw [this]
    exact div_ne_zero (mul_ne_zero two_ne_zero hq') h1t
  rw [primeImbalance_def, targetPrimeRatio_def]
  field_simp
  ring

/-- If `|p - q * r| ≤ δ * (q * r)` with `t ∈ (0, 1)`, `q > 0`, and `δ > 0`, then
`|(p - q) / (p + q) - t| ≤ 2 * δ < 3 * δ`. -/
theorem abs_primeImbalance_sub_target_lt {p q : ℕ} (hq : 0 < q) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hp : |(p : ℝ) - (q : ℝ) * targetPrimeRatio t| ≤ δ * ((q : ℝ) * targetPrimeRatio t)) :
    |primeImbalance p q - t| < 3 * δ := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr : 0 < targetPrimeRatio t := targetPrimeRatio_pos ht
  have hpq : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
  have hrq : (0 : ℝ) < (q : ℝ) * targetPrimeRatio t + (q : ℝ) := by positivity
  rw [primeImbalance_sub_target_eq hq ht.2.ne, abs_div, abs_of_pos (mul_pos hpq hrq),
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (q : ℝ))]
  have hnum : 2 * (q : ℝ) * |(p : ℝ) - (q : ℝ) * targetPrimeRatio t| ≤
      2 * (q : ℝ) * (δ * ((q : ℝ) * targetPrimeRatio t)) := by
    gcongr
  have hden : (q : ℝ) * ((q : ℝ) * targetPrimeRatio t) ≤
      ((p : ℝ) + (q : ℝ)) * ((q : ℝ) * targetPrimeRatio t + (q : ℝ)) := by
    have h1 : (q : ℝ) ≤ (p : ℝ) + (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have h2 : (q : ℝ) * targetPrimeRatio t ≤ (q : ℝ) * targetPrimeRatio t + (q : ℝ) := by linarith
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hle : 2 * (q : ℝ) * |(p : ℝ) - (q : ℝ) * targetPrimeRatio t| /
      (((p : ℝ) + (q : ℝ)) * ((q : ℝ) * targetPrimeRatio t + (q : ℝ))) ≤ 2 * δ := by
    calc
      2 * (q : ℝ) * |(p : ℝ) - (q : ℝ) * targetPrimeRatio t| /
          (((p : ℝ) + (q : ℝ)) * ((q : ℝ) * targetPrimeRatio t + (q : ℝ)))
        ≤ 2 * (q : ℝ) * (δ * ((q : ℝ) * targetPrimeRatio t)) /
            ((q : ℝ) * ((q : ℝ) * targetPrimeRatio t)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * δ := by
          have hqne : (q : ℝ) ≠ 0 := hq'.ne'
          have hrne : targetPrimeRatio t ≠ 0 := hr.ne'
          field_simp
  linarith

/-- **Bertrand's Postulate** (`Theorem 2`): for every integer `n ≥ 2`, there
exists a prime `p` such that `n < p < 2 * n`. -/
theorem bertrand_postulate {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n := by
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, hnp, lt_of_le_of_ne hp2n ?_⟩
  intro hpeq
  have h2dvd : 2 ∣ p := ⟨n, hpeq⟩
  have h2eq : 2 = p := (hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by decide)
  omega

/-- **Prime Counting Estimate** (`Lemma 1`): for every real
`x ≥ 25`, the number of primes up to `x` satisfies `π(x) ≥ x / (2 * log x)`. -/
theorem primeCounting_ge_div_two_mul_log {x : ℝ} (hx : 25 ≤ x) :
    x / (2 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  set n : ℕ := ⌊x⌋₊
  have hn25 : 25 ≤ n := Nat.le_floor hx
  have hn4 : 4 ≤ n := by omega
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hnx
  have hlog2 : (13 : ℝ) / 25 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hx_half : x / 2 ≤ (n : ℝ) * Real.log 2 := by
    have hn25' : (25 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn25
    nlinarith
  have hcheb : (n : ℝ) * Real.log 2 / Real.log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) :=
    Chebyshev.pi_ge_of_four_le hn4
  calc
    x / (2 * Real.log x) = (x / 2) / Real.log x := by ring
    _ ≤ ((n : ℝ) * Real.log 2) / Real.log (n : ℝ) :=
        div_le_div₀ (by positivity) hx_half hlog_n_pos hlog_le
    _ ≤ (Nat.primeCounting n : ℝ) := hcheb

end Papers.arxiv_2506_12063
