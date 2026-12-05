module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11595.BackwardTree
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.PNat.Defs

import Mathlib.Data.PNat.Basic

/-!
# Backward $x$-Continued Fractions and Theorem 3.1 (`arXiv:2512.11595`)

Formalizes the backward $x$-continued fraction convergents, Proposition 3.2
(`\label{prop:convergenceback}`), Proposition 3.3 (`\label{prop:finiteback}`), and
Theorem 3.1 (`\label{th:backwardcf}`) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`),
under standard Lean axioms.

## Main declarations

* `backwardDigitSeq`, `backwardContinuantPair`, `backwardNumSeq`, `backwardDenSeq`,
  `backwardNumPrev`, `backwardDenPrev`: Partial quotient sequence `aₙ(t)` and backward
  continuants `pₙ, qₙ` (`\label{eq:rec for pn and qn backward}`).
* `backwardNumSeq_mul_denPrev_sub`, `backwardNumSeq_mul_den_sub`: Determinant identities
  `pₙ qₙ₋₁ - qₙ pₙ₋₁ = -xⁿ`.
* `pow_le_backwardDenSeq_sub`, `sum_pow_le_backwardDenSeq`: Denominator difference lower
  bounds `qₙ - qₙ₋₁ ≥ xⁿ` and `qₙ ≥ ∑_{j=0}^n xʲ`.
* `eq_backwardConvergent_mobius`, `abs_sub_backwardNum_div_backwardDen_le`: Möbius relation
  and approximation inequality `|t - pₙ / qₙ| ≤ xⁿ / (qₙ (qₙ - qₙ₋₁))`.
* `tendsto_backwardNum_div_backwardDen_of_one_le`,
  `not_tendsto_backwardNum_div_backwardDen_of_lt_one`,
  `tendsto_backwardNum_div_backwardDen_iff`: Proposition 3.2.
* `finite_backwardExpansion_rat_iff_pnat`: Proposition 3.3.
* `backwardRootConvergent`, `backwardRootConvergent_mem_range`,
  `backwardTree_thm3_1_part1_ge_one`, `backwardTree_thm3_1_part1`,
  `backwardTree_thm3_1_part2`: Theorem 3.1.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Set Metric
open scoped Topology

/-! ### Backward continuants, determinant, and denominator lower bounds -/

/-- The `n`-th backward partial quotient `aₙ(t)` (`a₀ = 0`, `aₙ₊₁ = backwardDigit x (Tₓⁿ t)`). -/
noncomputable def backwardDigitSeq (x t : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else backwardDigit x ((backwardGaussMap x)^[n - 1] t)

theorem backwardDigitSeq_def :
    backwardDigitSeq = fun x t n ↦
      if n = 0 then 0 else backwardDigit x ((backwardGaussMap x)^[n - 1] t) := by rfl

theorem backwardDigitSeq_apply (x t : ℝ) (n : ℕ) :
    backwardDigitSeq x t n =
      if n = 0 then 0 else backwardDigit x ((backwardGaussMap x)^[n - 1] t) := by rfl

@[simp] theorem backwardDigitSeq_zero (x t : ℝ) : backwardDigitSeq x t 0 = 0 := by
  rw [backwardDigitSeq_apply, ite_eq_left_iff]; intro h; exact absurd rfl h

@[simp] theorem backwardDigitSeq_succ (x t : ℝ) (n : ℕ) :
    backwardDigitSeq x t (n + 1) = backwardDigit x ((backwardGaussMap x)^[n] t) := by
  rw [backwardDigitSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
    Nat.add_sub_cancel]

/-- General backward continuant pair `(pₙ, qₙ)` for a digit sequence `a : ℕ → ℕ` with
`p₋₁ = 1, p₀ = 1` and `q₋₁ = 0, q₀ = 1` (shifted by `+1` internally so the recurrence
`rₙ = (x + aₙ) rₙ₋₁ - x rₙ₋₂` holds uniformly from `n = 1`). -/
noncomputable def backwardContinuantPair (x : ℝ) (a : ℕ → ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | n + 2 =>
    let curr := backwardContinuantPair x a (n + 1)
    let prev := backwardContinuantPair x a n
    let w := x + (a (n + 1) : ℝ)
    (w * curr.1 - x * prev.1, w * curr.2 - x * prev.2)

theorem backwardContinuantPair_def (x : ℝ) (a : ℕ → ℕ) :
    backwardContinuantPair x a = fun n ↦ match n with
      | 0 => (1, 0)
      | 1 => (1, 1)
      | m + 2 =>
        let curr := backwardContinuantPair x a (m + 1)
        let prev := backwardContinuantPair x a m
        let w := x + (a (m + 1) : ℝ)
        (w * curr.1 - x * prev.1, w * curr.2 - x * prev.2) := by
  funext n; rcases n with _ | _ | m <;> rfl

@[simp] theorem backwardContinuantPair_zero (x : ℝ) (a : ℕ → ℕ) :
    backwardContinuantPair x a 0 = (1, 0) := by rfl

@[simp] theorem backwardContinuantPair_one (x : ℝ) (a : ℕ → ℕ) :
    backwardContinuantPair x a 1 = (1, 1) := by rfl

theorem backwardContinuantPair_succ_succ (x : ℝ) (a : ℕ → ℕ) (n : ℕ) :
    backwardContinuantPair x a (n + 2) =
      let curr := backwardContinuantPair x a (n + 1)
      let prev := backwardContinuantPair x a n
      let w := x + (a (n + 1) : ℝ)
      (w * curr.1 - x * prev.1, w * curr.2 - x * prev.2) := by rfl

/-- Numerator `pₙ` of the `n`-th backward convergent (`p₀ = 1, p₁ = a₁`). -/
noncomputable def backwardNumSeq (x t : ℝ) (n : ℕ) : ℝ :=
  (backwardContinuantPair x (backwardDigitSeq x t) (n + 1)).1

/-- Denominator `qₙ` of the `n`-th backward convergent (`q₀ = 1, q₁ = a₁ + x`). -/
noncomputable def backwardDenSeq (x t : ℝ) (n : ℕ) : ℝ :=
  (backwardContinuantPair x (backwardDigitSeq x t) (n + 1)).2

/-- Shifted predecessor numerator `pₙ₋₁` (`p₋₁ = 1`, `pₙ₋₁ = backwardNumSeq x t (n - 1)`). -/
noncomputable def backwardNumPrev (x t : ℝ) (n : ℕ) : ℝ :=
  (backwardContinuantPair x (backwardDigitSeq x t) n).1

/-- Shifted predecessor denominator `qₙ₋₁` (`q₋₁ = 0`, `qₙ₋₁ = backwardDenSeq x t (n - 1)`). -/
noncomputable def backwardDenPrev (x t : ℝ) (n : ℕ) : ℝ :=
  (backwardContinuantPair x (backwardDigitSeq x t) n).2

theorem backwardNumSeq_def :
    backwardNumSeq = fun x t n ↦ (backwardContinuantPair x (backwardDigitSeq x t) (n + 1)).1 := by
  rfl

theorem backwardDenSeq_def :
    backwardDenSeq = fun x t n ↦ (backwardContinuantPair x (backwardDigitSeq x t) (n + 1)).2 := by
  rfl

theorem backwardNumPrev_def :
    backwardNumPrev = fun x t n ↦ (backwardContinuantPair x (backwardDigitSeq x t) n).1 := by
  rfl

theorem backwardDenPrev_def :
    backwardDenPrev = fun x t n ↦ (backwardContinuantPair x (backwardDigitSeq x t) n).2 := by
  rfl

@[simp] theorem backwardNumPrev_zero (x t : ℝ) : backwardNumPrev x t 0 = 1 := by
  simp only [backwardNumPrev_def, backwardContinuantPair_zero]

@[simp] theorem backwardDenPrev_zero (x t : ℝ) : backwardDenPrev x t 0 = 0 := by
  simp only [backwardDenPrev_def, backwardContinuantPair_zero]

@[simp] theorem backwardNumPrev_succ (x t : ℝ) (n : ℕ) :
    backwardNumPrev x t (n + 1) = backwardNumSeq x t n := by
  simp only [backwardNumPrev_def, backwardNumSeq_def]

@[simp] theorem backwardDenPrev_succ (x t : ℝ) (n : ℕ) :
    backwardDenPrev x t (n + 1) = backwardDenSeq x t n := by
  simp only [backwardDenPrev_def, backwardDenSeq_def]

theorem backwardNumPrev_eq_sub_one (x t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    backwardNumPrev x t n = backwardNumSeq x t (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp

theorem backwardDenPrev_eq_sub_one (x t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    backwardDenPrev x t n = backwardDenSeq x t (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp

@[simp] theorem backwardNumSeq_zero (x t : ℝ) : backwardNumSeq x t 0 = 1 := by
  simp only [backwardNumSeq_def, Nat.zero_add, backwardContinuantPair_one]

@[simp] theorem backwardDenSeq_zero (x t : ℝ) : backwardDenSeq x t 0 = 1 := by
  simp only [backwardDenSeq_def, Nat.zero_add, backwardContinuantPair_one]

theorem backwardNumSeq_succ (x t : ℝ) (n : ℕ) :
    backwardNumSeq x t (n + 1) =
      (x + (backwardDigitSeq x t (n + 1) : ℝ)) * backwardNumSeq x t n -
        x * backwardNumPrev x t n := by
  simp only [backwardNumSeq_def, backwardNumPrev_def, backwardContinuantPair_succ_succ]

theorem backwardDenSeq_succ (x t : ℝ) (n : ℕ) :
    backwardDenSeq x t (n + 1) =
      (x + (backwardDigitSeq x t (n + 1) : ℝ)) * backwardDenSeq x t n -
        x * backwardDenPrev x t n := by
  simp only [backwardDenSeq_def, backwardDenPrev_def, backwardContinuantPair_succ_succ]

@[simp] theorem backwardNumSeq_one (x t : ℝ) :
    backwardNumSeq x t 1 = (backwardDigitSeq x t 1 : ℝ) := by
  rw [backwardNumSeq_succ x t 0, backwardNumSeq_zero, backwardNumPrev_zero]; ring

@[simp] theorem backwardDenSeq_one (x t : ℝ) :
    backwardDenSeq x t 1 = (backwardDigitSeq x t 1 : ℝ) + x := by
  rw [backwardDenSeq_succ x t 0, backwardDenSeq_zero, backwardDenPrev_zero]; ring

theorem backwardNumSeq_succ_succ (x t : ℝ) (n : ℕ) :
    backwardNumSeq x t (n + 2) =
      (x + (backwardDigitSeq x t (n + 2) : ℝ)) * backwardNumSeq x t (n + 1) -
        x * backwardNumSeq x t n := by
  rw [backwardNumSeq_succ, backwardNumPrev_succ]

theorem backwardDenSeq_succ_succ (x t : ℝ) (n : ℕ) :
    backwardDenSeq x t (n + 2) =
      (x + (backwardDigitSeq x t (n + 2) : ℝ)) * backwardDenSeq x t (n + 1) -
        x * backwardDenSeq x t n := by
  rw [backwardDenSeq_succ, backwardDenPrev_succ]

/-- Determinant identity for predecessors: `pₙ qₙ₋₁ - qₙ pₙ₋₁ = -xⁿ`. -/
theorem backwardNumSeq_mul_denPrev_sub (x t : ℝ) (n : ℕ) :
    backwardNumSeq x t n * backwardDenPrev x t n -
      backwardDenSeq x t n * backwardNumPrev x t n = -x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [backwardNumSeq_succ, backwardDenSeq_succ, backwardNumPrev_succ, backwardDenPrev_succ]
    calc ((x + (backwardDigitSeq x t (n + 1) : ℝ)) * backwardNumSeq x t n -
            x * backwardNumPrev x t n) * backwardDenSeq x t n -
          ((x + (backwardDigitSeq x t (n + 1) : ℝ)) * backwardDenSeq x t n -
            x * backwardDenPrev x t n) * backwardNumSeq x t n
        = x * (backwardNumSeq x t n * backwardDenPrev x t n -
            backwardDenSeq x t n * backwardNumPrev x t n) := by ring
      _ = x * (-x ^ n) := by rw [ih]
      _ = -x ^ (n + 1) := by ring

/-- Determinant identity (`pₙ₊₁ qₙ - qₙ₊₁ pₙ = -xⁿ⁺¹`). -/
theorem backwardNumSeq_mul_den_sub (x t : ℝ) (n : ℕ) :
    backwardNumSeq x t (n + 1) * backwardDenSeq x t n -
      backwardDenSeq x t (n + 1) * backwardNumSeq x t n = -x ^ (n + 1) := by
  have h := backwardNumSeq_mul_denPrev_sub x t (n + 1)
  rwa [backwardNumPrev_succ, backwardDenPrev_succ] at h

private theorem iterate_backwardGaussMap_nonneg {x t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    0 ≤ (backwardGaussMap x)^[n] t := by
  cases n with
  | zero => simpa using ht0
  | succ j => rw [Function.iterate_succ_apply']; exact backwardGaussMap_nonneg _ _

private theorem iterate_backwardGaussMap_lt_one {x t : ℝ} (ht1 : t < 1) (n : ℕ) :
    (backwardGaussMap x)^[n] t < 1 := by
  cases n with
  | zero => simpa using ht1
  | succ j => rw [Function.iterate_succ_apply']; exact backwardGaussMap_lt_one _ _

/-- Digit lower bound `1 ≤ backwardDigitSeq x t k` for `t < 1` and `k ≥ 1`. -/
theorem one_le_backwardDigitSeq {x t : ℝ} (ht1 : t < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ backwardDigitSeq x t k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [backwardDigitSeq_succ]
  exact backwardDigit_pos (iterate_backwardGaussMap_lt_one ht1 m)

/-- Denominator difference lower bound `xⁿ ≤ qₙ - qₙ₋₁` and positivity `0 < qₙ` for `x > 0`
and `t < 1`. -/
theorem pow_le_backwardDenSeq_sub_denPrev {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (n : ℕ) :
    x ^ n ≤ backwardDenSeq x t n - backwardDenPrev x t n ∧ 0 < backwardDenSeq x t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hd_le, hq_pos⟩ := ih
    have ha : (1 : ℝ) ≤ (backwardDigitSeq x t (n + 1) : ℝ) := by
      exact_mod_cast one_le_backwardDigitSeq ht1 (Nat.succ_pos n)
    have hdiff_eq : backwardDenSeq x t (n + 1) - backwardDenPrev x t (n + 1) =
        ((backwardDigitSeq x t (n + 1) : ℝ) - 1) * backwardDenSeq x t n +
          x * (backwardDenSeq x t n - backwardDenPrev x t n) := by
      rw [backwardDenSeq_succ, backwardDenPrev_succ]; ring
    have hd_succ : x ^ (n + 1) ≤ backwardDenSeq x t (n + 1) - backwardDenPrev x t (n + 1) := by
      rw [hdiff_eq, pow_succ']
      nlinarith
    have hq_succ : 0 < backwardDenSeq x t (n + 1) := by
      have hxpow : 0 < x ^ (n + 1) := pow_pos hx (n + 1)
      rw [backwardDenPrev_succ] at hd_succ
      linarith
    exact ⟨hd_succ, hq_succ⟩

/-- Denominator difference lower bound `xⁿ ≤ qₙ - qₙ₋₁` for `n ≥ 1`. -/
theorem pow_le_backwardDenSeq_sub {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n ≤ backwardDenSeq x t n - backwardDenSeq x t (n - 1) := by
  rw [← backwardDenPrev_eq_sub_one x t hn]
  exact (pow_le_backwardDenSeq_sub_denPrev hx ht1 n).1

theorem backwardDenSeq_pos {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (n : ℕ) :
    0 < backwardDenSeq x t n :=
  (pow_le_backwardDenSeq_sub_denPrev hx ht1 n).2

theorem backwardDenPrev_nonneg {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (n : ℕ) :
    0 ≤ backwardDenPrev x t n := by
  cases n with
  | zero => simp
  | succ n => rw [backwardDenPrev_succ]; exact (backwardDenSeq_pos hx ht1 n).le

theorem backwardDenPrev_lt_backwardDenSeq {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (n : ℕ) :
    backwardDenPrev x t n < backwardDenSeq x t n := by
  have hd := (pow_le_backwardDenSeq_sub_denPrev hx ht1 n).1
  linarith [pow_pos hx n]

/-- Geometric sum lower bound `∑_{j=0}^n xʲ ≤ qₙ` for `x > 0` and `t < 1`. -/
theorem sum_pow_le_backwardDenSeq {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), x ^ j) ≤ backwardDenSeq x t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hd := (pow_le_backwardDenSeq_sub_denPrev hx ht1 (n + 1)).1
    rw [backwardDenPrev_succ] at hd
    linarith

/-- Linear lower bound `(n : ℝ) + 1 ≤ qₙ` when `x ≥ 1` and `t < 1`. -/
theorem nat_succ_le_backwardDenSeq {x t : ℝ} (hx : 1 ≤ x) (ht1 : t < 1) (n : ℕ) :
    (n : ℝ) + 1 ≤ backwardDenSeq x t n := by
  have hx0 : 0 < x := by linarith
  have hsum : (n : ℝ) + 1 ≤ ∑ j ∈ Finset.range (n + 1), x ^ j := by
    have h1 : ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), x ^ j :=
      Finset.sum_le_sum fun j _ ↦ one_le_pow₀ hx
    simpa [Nat.cast_add, Nat.cast_one] using h1
  exact hsum.trans (sum_pow_le_backwardDenSeq hx0 ht1 n)

/-! ### Möbius relation and approximation error bound -/

private theorem backward_mobius_of_step {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (m : ℕ)
    {u : ℝ} (hu : u ≤ 1) (f : ℕ → ℝ) (hfm : 1 - f m = u)
    (hstep : ∀ k < m, 1 - f k = x / (x + (backwardDigitSeq x t (k + 1) : ℝ) - (1 - f (k + 1)))) :
    f 0 = (backwardNumSeq x t m - u * backwardNumPrev x t m) /
      (backwardDenSeq x t m - u * backwardDenPrev x t m) := by
  induction m generalizing u with
  | zero =>
    simp only [backwardNumSeq_zero, backwardNumPrev_zero, backwardDenSeq_zero,
      backwardDenPrev_zero, mul_one, mul_zero, sub_zero, div_one]
    linarith [hfm]
  | succ m ih =>
    have ha : (1 : ℝ) ≤ (backwardDigitSeq x t (m + 1) : ℝ) := by
      exact_mod_cast one_le_backwardDigitSeq ht1 (Nat.succ_pos m)
    have hD : 0 < x + (backwardDigitSeq x t (m + 1) : ℝ) - u := by linarith
    have hfm_val : 1 - f m = x / (x + (backwardDigitSeq x t (m + 1) : ℝ) - u) := by
      rw [← hfm]; exact hstep m (Nat.lt_succ_self m)
    set u' : ℝ := x / (x + (backwardDigitSeq x t (m + 1) : ℝ) - u)
    have hu' : u' ≤ 1 := by
      rw [div_le_one hD]; linarith
    have hih := ih hu' hfm_val (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    rw [hih]
    have hden_m : 0 < backwardDenSeq x t m - u' * backwardDenPrev x t m := by
      have hqprev := backwardDenPrev_nonneg hx ht1 m
      have hd := (pow_le_backwardDenSeq_sub_denPrev hx ht1 m).1
      nlinarith [pow_pos hx m]
    have hden_next : 0 < backwardDenSeq x t (m + 1) - u * backwardDenPrev x t (m + 1) := by
      have hqprev := backwardDenPrev_nonneg hx ht1 (m + 1)
      have hd := (pow_le_backwardDenSeq_sub_denPrev hx ht1 (m + 1)).1
      nlinarith [pow_pos hx (m + 1)]
    rw [div_eq_div_iff hden_m.ne' hden_next.ne', backwardNumSeq_succ, backwardDenSeq_succ,
      backwardNumPrev_succ, backwardDenPrev_succ]
    dsimp only [u']
    field_simp [hD.ne']
    ring

/-- Möbius identity connecting `t ∈ [0, 1)` to its `n`-th backward convergent and
`1 - Tₓⁿ(t)`. -/
theorem eq_backwardConvergent_mobiusPrev {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (n : ℕ) :
    t = (backwardNumSeq x t n - (1 - (backwardGaussMap x)^[n] t) * backwardNumPrev x t n) /
      (backwardDenSeq x t n - (1 - (backwardGaussMap x)^[n] t) * backwardDenPrev x t n) := by
  have hun : 1 - (backwardGaussMap x)^[n] t ≤ 1 := by
    linarith [iterate_backwardGaussMap_nonneg (x := x) ht0 n]
  refine backward_mobius_of_step hx ht1 n hun (fun k ↦ (backwardGaussMap x)^[k] t) rfl ?_
  intro k _
  have htk0 : 0 ≤ (backwardGaussMap x)^[k] t := iterate_backwardGaussMap_nonneg ht0 k
  have htk1 : (backwardGaussMap x)^[k] t < 1 := iterate_backwardGaussMap_lt_one ht1 k
  rw [backwardDigitSeq_succ, Function.iterate_succ_apply']
  have heq := one_sub_eq_div_add_backwardDigit_add_backwardGaussMap hx htk0 htk1
  convert heq using 2
  ring

/-- Möbius identity for `n ≥ 1` using `backwardNumSeq x t (n - 1)` and
`backwardDenSeq x t (n - 1)`. -/
theorem eq_backwardConvergent_mobius {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    t = (backwardNumSeq x t n - (1 - (backwardGaussMap x)^[n] t) * backwardNumSeq x t (n - 1)) /
      (backwardDenSeq x t n - (1 - (backwardGaussMap x)^[n] t) * backwardDenSeq x t (n - 1)) := by
  rw [← backwardNumPrev_eq_sub_one x t hn, ← backwardDenPrev_eq_sub_one x t hn]
  exact eq_backwardConvergent_mobiusPrev hx ht0 ht1 n

/-- Fundamental backward approximation inequality:
`|t - pₙ / qₙ| ≤ xⁿ / (qₙ (qₙ - qₙ₋₁))` (`FirstDraft.tex:935`), stated with `backwardDenPrev`. -/
theorem abs_sub_backwardNum_div_backwardDen_le_prev {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (n : ℕ) :
    |t - backwardNumSeq x t n / backwardDenSeq x t n| ≤
      x ^ n / (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n)) := by
  set w : ℝ := 1 - (backwardGaussMap x)^[n] t
  have hw0 : 0 < w := sub_pos.mpr (iterate_backwardGaussMap_lt_one ht1 n)
  have hw1 : w ≤ 1 := by linarith [iterate_backwardGaussMap_nonneg (x := x) ht0 n]
  have hq : 0 < backwardDenSeq x t n := backwardDenSeq_pos hx ht1 n
  have hqprev : 0 ≤ backwardDenPrev x t n := backwardDenPrev_nonneg hx ht1 n
  have hdiff_pos : 0 < backwardDenSeq x t n - backwardDenPrev x t n :=
    sub_pos.mpr (backwardDenPrev_lt_backwardDenSeq hx ht1 n)
  have hden_w : backwardDenSeq x t n - backwardDenPrev x t n ≤
      backwardDenSeq x t n - w * backwardDenPrev x t n := by nlinarith
  have hden_w_pos : 0 < backwardDenSeq x t n - w * backwardDenPrev x t n :=
    lt_of_lt_of_le hdiff_pos hden_w
  have hm := eq_backwardConvergent_mobiusPrev hx ht0 ht1 n
  have hsub : t - backwardNumSeq x t n / backwardDenSeq x t n =
      -(w * x ^ n) /
        (backwardDenSeq x t n * (backwardDenSeq x t n - w * backwardDenPrev x t n)) := by
    conv_lhs => arg 1; rw [hm]
    have hdet := backwardNumSeq_mul_denPrev_sub x t n
    have halg : (backwardNumSeq x t n - w * backwardNumPrev x t n) /
          (backwardDenSeq x t n - w * backwardDenPrev x t n) -
          backwardNumSeq x t n / backwardDenSeq x t n =
        w * (backwardNumSeq x t n * backwardDenPrev x t n -
          backwardDenSeq x t n * backwardNumPrev x t n) /
          (backwardDenSeq x t n * (backwardDenSeq x t n - w * backwardDenPrev x t n)) := by
      field_simp [hq.ne', hden_w_pos.ne']; ring
    rw [halg, hdet]; ring
  rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hw0 (pow_pos hx n)),
    abs_of_pos (mul_pos hq hden_w_pos)]
  have hnum_le : w * x ^ n ≤ x ^ n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 (pow_nonneg hx.le n)
  have hden_le : backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n) ≤
      backwardDenSeq x t n * (backwardDenSeq x t n - w * backwardDenPrev x t n) :=
    mul_le_mul_of_nonneg_left hden_w hq.le
  exact div_le_div₀ (pow_nonneg hx.le n) hnum_le (mul_pos hq hdiff_pos) hden_le

/-- Fundamental backward approximation inequality (`FirstDraft.tex:935`) for `n ≥ 1`:
`|t - pₙ / qₙ| ≤ xⁿ / (qₙ (qₙ - qₙ₋₁))`. -/
theorem abs_sub_backwardNum_div_backwardDen_le {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) {n : ℕ} (hn : 1 ≤ n) :
    |t - backwardNumSeq x t n / backwardDenSeq x t n| ≤
      x ^ n / (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenSeq x t (n - 1))) := by
  rw [← backwardDenPrev_eq_sub_one x t hn]
  exact abs_sub_backwardNum_div_backwardDen_le_prev hx ht0 ht1 n

/-- Geometric-sum error bound `|t - pₙ / qₙ| ≤ 1 / ∑_{j=0}^n xʲ` for `x > 0` and `t ∈ [0, 1)`. -/
theorem abs_sub_backwardNum_div_backwardDen_le_one_div_sum {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (n : ℕ) :
    |t - backwardNumSeq x t n / backwardDenSeq x t n| ≤
      1 / (∑ j ∈ Finset.range (n + 1), x ^ j) := by
  have hq : 0 < backwardDenSeq x t n := backwardDenSeq_pos hx ht1 n
  have hd := (pow_le_backwardDenSeq_sub_denPrev hx ht1 n).1
  have hsum_pos : 0 < ∑ j ∈ Finset.range (n + 1), x ^ j := by
    have : (1 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), x ^ j := by
      rw [Finset.sum_range_succ']
      have : 0 ≤ ∑ k ∈ Finset.range n, x ^ (k + 1) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx.le _
      linarith [pow_zero x]
    linarith
  have h1 := abs_sub_backwardNum_div_backwardDen_le_prev hx ht0 ht1 n
  have h2 : x ^ n / (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n)) ≤
      x ^ n / (backwardDenSeq x t n * x ^ n) :=
    div_le_div_of_nonneg_left (pow_nonneg hx.le n) (mul_pos hq (pow_pos hx n))
      (mul_le_mul_of_nonneg_left hd hq.le)
  have h3 : x ^ n / (backwardDenSeq x t n * x ^ n) = 1 / backwardDenSeq x t n := by
    field_simp [(pow_pos hx n).ne', hq.ne']
  have h4 : 1 / backwardDenSeq x t n ≤ 1 / (∑ j ∈ Finset.range (n + 1), x ^ j) :=
    div_le_div_of_nonneg_left zero_le_one hsum_pos (sum_pow_le_backwardDenSeq hx ht1 n)
  linarith

/-- Linear-rate error bound `|t - pₙ / qₙ| ≤ 1 / (n + 1)` when `x ≥ 1` and `t ∈ [0, 1)`. -/
theorem abs_sub_backwardNum_div_backwardDen_le_one_div_succ {x t : ℝ} (hx : 1 ≤ x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (n : ℕ) :
    |t - backwardNumSeq x t n / backwardDenSeq x t n| ≤ 1 / ((n : ℝ) + 1) := by
  have hx0 : 0 < x := by linarith
  have hsum : (n : ℝ) + 1 ≤ ∑ j ∈ Finset.range (n + 1), x ^ j := by
    have h1 : ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), x ^ j :=
      Finset.sum_le_sum fun j _ ↦ one_le_pow₀ hx
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have h1 := abs_sub_backwardNum_div_backwardDen_le_one_div_sum hx0 ht0 ht1 n
  have h2 : 1 / (∑ j ∈ Finset.range (n + 1), x ^ j) ≤ 1 / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hsum
  exact h1.trans h2

/-! ### Proposition 3.2: Convergence iff `x ≥ 1` -/

/-- Convergence of backward convergents for `x ≥ 1` (`Proposition 3.2`, sufficient direction). -/
theorem tendsto_backwardNum_div_backwardDen_of_one_le {x t : ℝ} (hx : 1 ≤ x) (ht0 : 0 < t)
    (ht1 : t < 1) :
    Tendsto (fun n ↦ backwardNumSeq x t n / backwardDenSeq x t n) atTop (𝓝 t) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiv ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := abs_sub_backwardNum_div_backwardDen_le_one_div_succ hx ht0.le ht1 n
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at h2
  rw [Real.dist_eq, abs_sub_comm]
  exact h1.trans_lt h2

private theorem backwardGaussMap_mem_Ioo_one_sub {x s : ℝ} (hx0 : 0 < x)
    (hs0 : 0 < s) (hs1 : s < 1 - x) :
    backwardGaussMap x s ∈ Set.Ioo 0 (1 - x) ∧ backwardDigit x s = 1 := by
  have hs_lt1 : s < 1 := by linarith
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
  have harg_pos : 0 < x / (1 - s) - x := by
    rw [sub_pos, lt_div_iff₀ h1s_pos]; nlinarith
  have harg_lt : x / (1 - s) - x < 1 - x := by
    have hgt : x < 1 - s := by linarith
    have hlt1 : x / (1 - s) < 1 := (div_lt_one h1s_pos).mpr hgt
    linarith
  have harg_lt1 : x / (1 - s) - x < 1 := by linarith
  have hfl : ⌊x / (1 - s) - x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨harg_pos.le, harg_lt1⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [backwardGaussMap_of_ne_one hs_lt1.ne, hfl]; simpa using harg_pos
  · rw [backwardGaussMap_of_ne_one hs_lt1.ne, hfl]; simpa using harg_lt
  · simp [backwardDigit_apply, hs_lt1.ne, hfl]

/-- For `0 < x < 1` and `t ∈ (0, 1 - x)`, all backward digits satisfy `aₙ(t) = 1`. -/
theorem backwardDigitSeq_eq_one_of_mem_Ioo_one_sub {x t : ℝ} (hx0 : 0 < x)
    (ht0 : 0 < t) (ht1 : t < 1 - x) (n : ℕ) :
    backwardDigitSeq x t (n + 1) = 1 := by
  have horbit : ∀ k : ℕ, (backwardGaussMap x)^[k] t ∈ Set.Ioo 0 (1 - x) := by
    intro k
    induction k with
    | zero => exact ⟨ht0, ht1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (backwardGaussMap_mem_Ioo_one_sub hx0 ih.1 ih.2).1
  rw [backwardDigitSeq_succ]
  exact (backwardGaussMap_mem_Ioo_one_sub hx0 (horbit n).1 (horbit n).2).2

/-- Failure of convergence on `(0, 1 - x)` when `0 < x < 1` (`Proposition 3.2`):
`aₙ(t) = 1`, `pₙ(t) = 1`, `qₙ(t) = ∑_{j=0}^n xʲ`, so `pₙ / qₙ → 1 - x ≠ t`. -/
theorem not_tendsto_backwardNum_div_backwardDen_of_lt_one {x t : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (ht0 : 0 < t) (ht1 : t < 1 - x) :
    ¬ Tendsto (fun n ↦ backwardNumSeq x t n / backwardDenSeq x t n) atTop (𝓝 t) := by
  have ha : ∀ n : ℕ, backwardDigitSeq x t (n + 1) = 1 :=
    backwardDigitSeq_eq_one_of_mem_Ioo_one_sub hx0 ht0 ht1
  have hp : ∀ n : ℕ, backwardNumSeq x t n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp
      · rw [backwardNumSeq_one, ← zero_add 1, ha 0]; norm_num
      · rw [backwardNumSeq_succ_succ, ha (m + 1), ih (m + 1) (by omega), ih m (by omega)]
        push_cast; ring
  have hq : ∀ n : ℕ, backwardDenSeq x t n = ∑ j ∈ Finset.range (n + 1), x ^ j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp
      · rw [backwardDenSeq_one, ← zero_add 1, ha 0,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        push_cast; ring
      · rw [backwardDenSeq_succ_succ, ha (m + 1), ih (m + 1) (by omega), ih m (by omega)]
        have hs2 : ∑ j ∈ Finset.range (m + 3), x ^ j =
            (∑ j ∈ Finset.range (m + 2), x ^ j) + x ^ (m + 2) := Finset.sum_range_succ _ _
        have hs1 : ∑ j ∈ Finset.range (m + 2), x ^ j =
            (∑ j ∈ Finset.range (m + 1), x ^ j) + x ^ (m + 1) := Finset.sum_range_succ _ _
        rw [hs2, hs1]; push_cast; ring
  have hratio : ∀ n : ℕ,
      backwardNumSeq x t n / backwardDenSeq x t n = (1 - x) / (1 - x ^ (n + 1)) := by
    intro n
    rw [hp n, hq n, geom_sum_eq hx1.ne (n + 1)]
    have h1x : 1 - x ≠ 0 := by linarith
    have h1xp : 1 - x ^ (n + 1) ≠ 0 := by
      have : x ^ (n + 1) < 1 := pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero n)
      linarith
    have hx1' : x - 1 ≠ 0 := by linarith
    have hxpn : x ^ (n + 1) - 1 ≠ 0 := by
      have : x ^ (n + 1) < 1 := pow_lt_one₀ hx0.le hx1 (Nat.succ_ne_zero n)
      linarith
    field_simp [h1x, h1xp, hx1', hxpn]; ring
  have htend_pow : Tendsto (fun n : ℕ ↦ x ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1).comp (tendsto_add_atTop_nat 1)
  have htend_den : Tendsto (fun n : ℕ ↦ 1 - x ^ (n + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htend_pow
  have htend_lim : Tendsto (fun n ↦ backwardNumSeq x t n / backwardDenSeq x t n) atTop
      (𝓝 (1 - x)) := by
    have hdiv : Tendsto (fun n ↦ (1 - x) / (1 - x ^ (n + 1))) atTop (𝓝 ((1 - x) / 1)) :=
      tendsto_const_nhds.div htend_den one_ne_zero
    simpa only [hratio, div_one] using hdiv
  intro htend_t
  have heq : 1 - x = t := tendsto_nhds_unique htend_lim htend_t
  linarith

/-- Proposition 3.2 (`\label{prop:convergenceback}`): for `x > 0`, `pₙ(t) / qₙ(t) → t` for
all `t ∈ (0, 1)` if and only if `1 ≤ x`. -/
theorem tendsto_backwardNum_div_backwardDen_iff {x : ℝ} (hx : 0 < x) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ backwardNumSeq x t n / backwardDenSeq x t n) atTop (𝓝 t)) ↔ 1 ≤ x := by
  constructor
  · intro hall
    by_contra hx_lt
    rw [not_le] at hx_lt
    let t : ℝ := (1 - x) / 2
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < 1 - x := by dsimp [t]; linarith
    have ht_lt1 : t < 1 := by dsimp [t]; linarith
    exact not_tendsto_backwardNum_div_backwardDen_of_lt_one hx hx_lt ht0 ht1
      (hall t ⟨ht0, ht_lt1⟩)
  · intro hx1 t ht
    exact tendsto_backwardNum_div_backwardDen_of_one_le hx1 ht.1 ht.2

/-! ### Proposition 3.3: Finite backward expansions on rationals iff `x ∈ ℕ⁺` -/

private theorem floor_nat_div_nat {a b : ℕ} (hb : 0 < b) :
    ⌊(a : ℝ) / (b : ℝ)⌋ = ((a / b : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hb_r]; exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb_r]
    have hdm := Nat.div_add_mod a b
    have hm := Nat.mod_lt a hb
    exact_mod_cast (by nlinarith : a < (a / b + 1) * b)

private theorem finite_backwardExpansion_of_pnat {N : ℕ+} :
    ∀ den num : ℕ, 0 < num → num < den →
      ∃ m ≥ 1, (backwardGaussMap (N : ℝ))^[m] ((num : ℝ) / (den : ℝ)) = 0 := by
  intro den
  induction den using Nat.strong_induction_on with
  | ind den ih =>
    intro num hnum hlt
    set s : ℕ := den - num
    have hs_pos : 0 < s := by omega
    have hs_lt : s < den := by omega
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    have hnum_r : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
    have hfrac_ne : (num : ℝ) / (den : ℝ) ≠ 1 :=
      ne_of_lt ((div_lt_one hden_r).mpr (by exact_mod_cast hlt))
    have hs_cast : (den : ℝ) - (num : ℝ) = (s : ℝ) := by
      have : s + num = den := by omega
      have : (s : ℝ) + (num : ℝ) = (den : ℝ) := by exact_mod_cast this
      linarith
    have hstep : backwardGaussMap (N : ℝ) ((num : ℝ) / (den : ℝ)) =
        (((num * (N : ℕ)) % s : ℕ) : ℝ) / (s : ℝ) := by
      rw [backwardGaussMap_of_ne_one hfrac_ne]
      have harg : (N : ℝ) / (1 - (num : ℝ) / (den : ℝ)) - (N : ℝ) =
          ((num * (N : ℕ) : ℕ) : ℝ) / (s : ℝ) := by
        have hN_cast : (N : ℝ) = ((N : ℕ) : ℝ) := rfl
        rw [hN_cast]
        push_cast
        rw [show (1 : ℝ) - (num : ℝ) / (den : ℝ) = (s : ℝ) / (den : ℝ) by
          field_simp [hden_r.ne']; linarith [hs_cast]]
        field_simp [hden_r.ne', hs_r.ne']
        nlinarith [hs_cast]
      rw [harg, floor_nat_div_nat hs_pos]
      set qn : ℕ := num * (N : ℕ) / s
      set rn : ℕ := num * (N : ℕ) % s
      have hdm : qn * s + rn = num * (N : ℕ) := by
        dsimp only [qn, rn]; rw [mul_comm qn s]; exact Nat.div_add_mod _ _
      have hdm_r : ((num * (N : ℕ) : ℕ) : ℝ) = (qn : ℝ) * (s : ℝ) + (rn : ℝ) := by
        exact_mod_cast hdm.symm
      have hfl_r : (((((num * (N : ℕ) / s : ℕ) : ℤ)) : ℝ)) = (qn : ℝ) := by
        push_cast; rfl
      rw [hfl_r, hdm_r]
      field_simp [hs_r.ne']
      ring
    by_cases hmod : (num * (N : ℕ)) % s = 0
    · refine ⟨1, le_rfl, ?_⟩
      simpa [hmod] using hstep
    · have hmod_pos : 0 < (num * (N : ℕ)) % s := Nat.pos_of_ne_zero hmod
      have hmod_lt : (num * (N : ℕ)) % s < s := Nat.mod_lt _ hs_pos
      obtain ⟨m, hm1, hm⟩ := ih s hs_lt ((num * (N : ℕ)) % s) hmod_pos hmod_lt
      refine ⟨m + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      exact hm

/-- Proposition 3.3 (`\label{prop:finiteback}`): for `x₀ ∈ ℚ_{>0}`, every rational in `(0, 1)`
has a finite backward `T_{x₀}`-expansion if and only if `x₀ ∈ ℕ⁺`. -/
theorem finite_backwardExpansion_rat_iff_pnat {x₀ : ℚ} (hx₀ : 0 < x₀) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∈ Set.range ((↑) : ℚ → ℝ) →
      ∃ n ≥ 1, (backwardGaussMap (x₀ : ℝ))^[n] t = 0) ↔
    (x₀ : ℝ) ∈ Set.range ((↑) : ℕ+ → ℝ) := by
  constructor
  · intro hall
    by_contra hnot
    have hden2 : 2 ≤ x₀.den := by
      by_contra hle1
      have hd1 : x₀.den = 1 := by have := x₀.den_nz; omega
      have hx_num : 0 < x₀.num := Rat.num_pos.mpr hx₀
      have hx_eq : x₀ = (x₀.num : ℚ) := Rat.num_div_den x₀ ▸ by simp [hd1]
      let xₙ : ℕ+ := ⟨x₀.num.toNat, by omega⟩
      refine hnot ⟨xₙ, ?_⟩
      have hcoe : ((xₙ : ℕ) : ℤ) = x₀.num := Int.toNat_of_nonneg hx_num.le
      have hcoe_r : (xₙ : ℝ) = ((x₀.num : ℤ) : ℝ) := by exact_mod_cast hcoe
      change (xₙ : ℝ) = (x₀ : ℝ)
      rw [hcoe_r]
      exact_mod_cast hx_eq.symm
    let p : ℕ := x₀.num.natAbs
    let q : ℕ := x₀.den
    have hp_pos : 0 < p := Int.natAbs_pos.mpr (Rat.num_pos.mpr hx₀).ne'
    have hcop : Nat.Coprime q p := x₀.reduced.symm
    have hxq : (x₀ : ℝ) = (p : ℝ) / (q : ℝ) := by
      have hp_z : (p : ℤ) = x₀.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hx₀).le
      have hnum : (x₀.num : ℝ) = (p : ℝ) := by rw [← hp_z]; push_cast; rfl
      rw [← Rat.num_div_den x₀]; push_cast; rw [hnum]
    have hinv : ∀ n : ℕ, ∃ tn sn : ℕ, 0 < tn ∧ tn < sn ∧ q ∣ sn ∧ ¬(q ∣ tn) ∧
        (backwardGaussMap (x₀ : ℝ))^[n] (1 / (q : ℝ)) = (tn : ℝ) / (sn : ℝ) := by
      intro n
      induction n with
      | zero =>
        refine ⟨1, q, Nat.one_pos, by omega, dvd_refl q, ?_, by simp⟩
        exact fun hq1 ↦ by have := Nat.le_of_dvd Nat.one_pos hq1; omega
      | succ n ih =>
        obtain ⟨tn, sn, htn0, hlt, _hqsn, hqtn, hn_eq⟩ := ih
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have htn_r : (0 : ℝ) < (tn : ℝ) := by exact_mod_cast htn0
        have hsn_r : (0 : ℝ) < (sn : ℝ) := by exact_mod_cast (by omega : 0 < sn)
        have hfrac_ne : (tn : ℝ) / (sn : ℝ) ≠ 1 :=
          ne_of_lt ((div_lt_one hsn_r).mpr (by exact_mod_cast hlt))
        let d : ℕ := sn - tn
        have hd_pos : 0 < d := by omega
        have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hd_cast : (sn : ℝ) - (tn : ℝ) = (d : ℝ) := by
          have : d + tn = sn := by omega
          have : (d : ℝ) + (tn : ℝ) = (sn : ℝ) := by exact_mod_cast this
          linarith
        have harg_nn : 0 ≤ (x₀ : ℝ) / (1 - (tn : ℝ) / (sn : ℝ)) - (x₀ : ℝ) := by
          have h1sub : 0 < 1 - (tn : ℝ) / (sn : ℝ) :=
            sub_pos.mpr ((div_lt_one hsn_r).mpr (by exact_mod_cast hlt))
          have hx_r : (0 : ℝ) < (x₀ : ℝ) := by exact_mod_cast hx₀
          rw [sub_nonneg, le_div_iff₀ h1sub]
          nlinarith [div_pos htn_r hsn_r]
        let m : ℕ := Int.toNat ⌊(x₀ : ℝ) / (1 - (tn : ℝ) / (sn : ℝ)) - (x₀ : ℝ)⌋
        have hm_eq : (m : ℤ) = ⌊(x₀ : ℝ) / (1 - (tn : ℝ) / (sn : ℝ)) - (x₀ : ℝ)⌋ :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr harg_nn)
        let z : ℤ := (tn : ℤ) * (p : ℤ) - (m : ℤ) * (d : ℤ) * (q : ℤ)
        let sn' : ℕ := d * q
        have hsn'_pos : 0 < sn' := Nat.mul_pos hd_pos (by omega)
        have hsn'_r : (0 : ℝ) < (sn' : ℝ) := by exact_mod_cast hsn'_pos
        have hmap_eq :
            backwardGaussMap (x₀ : ℝ) ((tn : ℝ) / (sn : ℝ)) = (z : ℝ) / (sn' : ℝ) := by
          rw [backwardGaussMap_of_ne_one hfrac_ne, ← hm_eq, hxq]
          have h1sub : 1 - (tn : ℝ) / (sn : ℝ) = (d : ℝ) / (sn : ℝ) := by
            field_simp [hsn_r.ne']; linarith [hd_cast]
          rw [h1sub]
          push_cast [z, sn']
          field_simp [hq_pos.ne', hsn_r.ne', hd_r.ne']
          nlinarith [hd_cast]
        have hge0 : 0 ≤ backwardGaussMap (x₀ : ℝ) ((tn : ℝ) / (sn : ℝ)) :=
          backwardGaussMap_nonneg _ _
        have hlt1 : backwardGaussMap (x₀ : ℝ) ((tn : ℝ) / (sn : ℝ)) < 1 :=
          backwardGaussMap_lt_one _ _
        rw [hmap_eq] at hge0 hlt1
        have hz_nn : 0 ≤ z := by
          have : (0 : ℝ) ≤ (z : ℝ) := (div_nonneg_iff.mp hge0).elim (fun h ↦ h.1)
            (fun h ↦ by linarith)
          exact_mod_cast this
        have hz_lt : z < (sn' : ℤ) := by
          have : (z : ℝ) < (sn' : ℝ) := (div_lt_one hsn'_r).mp hlt1
          exact_mod_cast this
        have hz_dvd : ¬((q : ℤ) ∣ z) := by
          intro hqz
          have hq_tp : (q : ℤ) ∣ (tn : ℤ) * (p : ℤ) := by
            have h1 : (q : ℤ) ∣ z + (m : ℤ) * (d : ℤ) * (q : ℤ) :=
              dvd_add hqz (dvd_mul_left _ _)
            rwa [show z + (m : ℤ) * (d : ℤ) * (q : ℤ) = (tn : ℤ) * (p : ℤ) by
              dsimp [z]; ring] at h1
          have hq_tp_nat : q ∣ tn * p := by exact_mod_cast hq_tp
          rw [mul_comm] at hq_tp_nat
          exact hqtn (hcop.dvd_of_dvd_mul_left hq_tp_nat)
        have hz_ne : z ≠ 0 := fun h0 ↦ hz_dvd (h0 ▸ dvd_zero _)
        have hz_pos : 0 < z := lt_of_le_of_ne hz_nn hz_ne.symm
        let tn' : ℕ := z.toNat
        have htn'_eq : (tn' : ℤ) = z := Int.toNat_of_nonneg hz_nn
        refine ⟨tn', sn', by omega, by omega, dvd_mul_left q d, ?_, ?_⟩
        · intro hqtn'
          exact hz_dvd (htn'_eq ▸ Int.natCast_dvd_natCast.mpr hqtn')
        · rw [Function.iterate_succ_apply', hn_eq, hmap_eq]
          have htn'_r : (tn' : ℝ) = (z : ℝ) := by exact_mod_cast htn'_eq
          rw [htn'_r]
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hmem : 1 / (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos one_pos hq_r, (div_lt_one hq_r).mpr ?_⟩
      exact_mod_cast (by omega : 1 < q)
    have hrat : 1 / (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) :=
      ⟨1 / (q : ℚ), by push_cast; rfl⟩
    obtain ⟨n, _, hzero⟩ := hall (1 / (q : ℝ)) hmem hrat
    obtain ⟨tn, sn, htn0, hlt, _, _, hn_eq⟩ := hinv n
    have hpos : 0 < (tn : ℝ) / (sn : ℝ) :=
      div_pos (by exact_mod_cast htn0) (by exact_mod_cast (by omega : 0 < sn))
    linarith [hzero, hn_eq, hpos]
  · rintro ⟨N, hN⟩ t ⟨ht0, ht1⟩ ⟨q, rfl⟩
    have hq0 : 0 < q := by exact_mod_cast ht0
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
    let a : ℕ := q.num.natAbs
    let b : ℕ := q.den
    have ha_pos : 0 < a := Int.natAbs_pos.mpr hnum_pos.ne'
    have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      have ha_z : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
      have ha_eq : (q.num : ℝ) = (a : ℝ) := by rw [← ha_z]; push_cast; rfl
      rw [← Rat.num_div_den q]; push_cast; rw [ha_eq]
    have hab : a < b := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero q.den_nz
      have hlt : (a : ℝ) / (b : ℝ) < 1 := hq_eq ▸ ht1
      exact_mod_cast (div_lt_one hb_pos).mp hlt
    rw [← hN, hq_eq]
    exact finite_backwardExpansion_of_pnat (N := N) b a ha_pos hab

/-! ### Theorem 3.1: Tree approximants, density for `x ≥ 1`, and rational bijection -/

/-- The `s = 1 / (x + 1)` (`w' = x / (x + 1)`) backward continuant approximant
`vₙ(t) = (pₙ - (x / (x + 1)) pₙ₋₁) / (qₙ - (x / (x + 1)) qₙ₋₁)`. -/
noncomputable def backwardRootConvergent (x t : ℝ) (n : ℕ) : ℝ :=
  (backwardNumSeq x t n - (x / (x + 1)) * backwardNumPrev x t n) /
    (backwardDenSeq x t n - (x / (x + 1)) * backwardDenPrev x t n)

theorem backwardRootConvergent_def :
    backwardRootConvergent = fun x t n ↦
      (backwardNumSeq x t n - (x / (x + 1)) * backwardNumPrev x t n) /
        (backwardDenSeq x t n - (x / (x + 1)) * backwardDenPrev x t n) := by rfl

@[simp] theorem backwardRootConvergent_apply (x t : ℝ) (n : ℕ) :
    backwardRootConvergent x t n =
      (backwardNumSeq x t n - (x / (x + 1)) * backwardNumPrev x t n) /
        (backwardDenSeq x t n - (x / (x + 1)) * backwardDenPrev x t n) := by rfl

private theorem evalBackwardTree_replicate_false (x : ℝ) (m : ℕ) (w : List Bool) :
    evalBackwardTree x (List.replicate m false ++ w) =
      (backwardInv0 x)^[m] (evalBackwardTree x w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, evalBackwardTree_cons_false, ih,
      Function.iterate_succ_apply']

private theorem backwardInv0_iter_backwardInv1_rel {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y)
    (hy1 : y < 1) (m : ℕ) :
    let z := (backwardInv0 x)^[m] (backwardInv1 x y)
    z ∈ Set.Ioo 0 1 ∧ 1 - z = x / (x + ((m + 1 : ℕ) : ℝ) - (1 - y)) := by
  induction m with
  | zero =>
    have h1 := backwardInv1_mem_Ioo hx hy0 hy1
    have h1x : 1 / (x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨⟨h1.1, lt_trans h1.2 h1x⟩, ?_⟩
    simp only [Function.iterate_zero_apply, backwardInv1_apply]
    have hden : x + y ≠ 0 := by linarith
    have hden2 : x + ((0 + 1 : ℕ) : ℝ) - (1 - y) = x + y := by push_cast; ring
    rw [hden2]; field_simp [hden]; ring
  | succ m ih =>
    obtain ⟨hz_ioo, hz_eq⟩ := ih
    set z := (backwardInv0 x)^[m] (backwardInv1 x y)
    have h0 := backwardInv0_mem_Ioo hx hz_ioo.1 hz_ioo.2
    have hx1_pos : 0 < 1 / (x + 1) := one_div_pos.mpr (by linarith)
    rw [Function.iterate_succ_apply']
    refine ⟨⟨lt_trans hx1_pos h0.1, h0.2⟩, ?_⟩
    have hden_z : x + 1 - z ≠ 0 := by linarith [hz_ioo.2]
    have hsub_z : 1 - backwardInv0 x z = x * (1 - z) / (x + 1 - z) := by
      rw [backwardInv0_apply]; field_simp [hden_z]; ring
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hD1_eq : x + ((m + 1 : ℕ) : ℝ) - (1 - y) = (m : ℝ) + x + y := by push_cast; ring
    have hD2_eq : x + ((m + 1 + 1 : ℕ) : ℝ) - (1 - y) = (m : ℝ) + 1 + x + y := by
      push_cast; ring
    have hD1 : (m : ℝ) + x + y ≠ 0 := by linarith
    have hD2 : (m : ℝ) + 1 + x + y ≠ 0 := by linarith
    have hden_z' : x + 1 - z = x * ((m : ℝ) + 1 + x + y) / ((m : ℝ) + x + y) := by
      rw [show z = 1 - (1 - z) by ring, hz_eq, hD1_eq]
      field_simp [hD1]; ring
    have hden_z'_ne : x * ((m : ℝ) + 1 + x + y) / ((m : ℝ) + x + y) ≠ 0 := by positivity
    rw [hD2_eq, hsub_z, hden_z', show z = 1 - (1 - z) by ring, hz_eq, hD1_eq]
    field_simp [hx.ne', hD1, hD2, hden_z'_ne]
    ring

private noncomputable def approxWordAux (x t : ℝ) (n : ℕ) : ℕ → List Bool
  | 0 => []
  | r + 1 =>
    let k := n - (r + 1)
    let a := backwardDigitSeq x t (k + 1)
    List.replicate (a - 1) false ++ true :: approxWordAux x t n r

private theorem approxWordAux_zero (x t : ℝ) (n : ℕ) : approxWordAux x t n 0 = [] := by rfl

private theorem approxWordAux_succ (x t : ℝ) (n r : ℕ) :
    approxWordAux x t n (r + 1) =
      List.replicate (backwardDigitSeq x t (n - (r + 1) + 1) - 1) false ++
        true :: approxWordAux x t n r := by rfl

/-- Every `s = 1 / (x + 1)` continuant approximant `backwardRootConvergent x t n` lies in the
image of `evalBackwardTree x`. -/
theorem backwardRootConvergent_mem_range {x t : ℝ} (hx : 0 < x) (ht1 : t < 1) (n : ℕ) :
    backwardRootConvergent x t n ∈ Set.range (evalBackwardTree x) := by
  have hstep : ∀ k < n,
      1 - evalBackwardTree x (approxWordAux x t n (n - k)) =
        x / (x + (backwardDigitSeq x t (k + 1) : ℝ) -
          (1 - evalBackwardTree x (approxWordAux x t n (n - (k + 1))))) := by
    intro k hk
    set r : ℕ := n - (k + 1)
    have hr_eq : n - k = r + 1 := by omega
    have hk_eq : n - (r + 1) + 1 = k + 1 := by omega
    rw [hr_eq, approxWordAux_succ, hk_eq, evalBackwardTree_replicate_false,
      evalBackwardTree_cons_true]
    have hgr := evalBackwardTree_mem_Ioo hx (approxWordAux x t n r)
    have ha1 : 1 ≤ backwardDigitSeq x t (k + 1) :=
      one_le_backwardDigitSeq ht1 (Nat.succ_pos k)
    have ha_eq : backwardDigitSeq x t (k + 1) - 1 + 1 = backwardDigitSeq x t (k + 1) := by omega
    have hrel := (backwardInv0_iter_backwardInv1_rel hx hgr.1 hgr.2
      (backwardDigitSeq x t (k + 1) - 1)).2
    rwa [ha_eq] at hrel
  have hu : x / (x + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hfn : 1 - evalBackwardTree x (approxWordAux x t n (n - n)) = x / (x + 1) := by
    rw [Nat.sub_self, approxWordAux_zero, evalBackwardTree_nil]
    have hx1 : x + 1 ≠ 0 := by linarith
    field_simp [hx1]; ring
  have hmob := backward_mobius_of_step hx ht1 n hu
    (fun k ↦ evalBackwardTree x (approxWordAux x t n (n - k))) hfn hstep
  rw [Nat.sub_zero] at hmob
  exact ⟨approxWordAux x t n n, by rw [backwardRootConvergent_apply, ← hmob]⟩

/-- Approximation bound for `backwardRootConvergent x t n` (`Theorem 3.1`):
`|t - vₙ| ≤ (x + 1) * xⁿ / (qₙ (qₙ - qₙ₋₁))`. -/
theorem abs_sub_backwardRootConvergent_le_prev {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (n : ℕ) :
    |t - backwardRootConvergent x t n| ≤
      (x + 1) * x ^ n /
        (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n)) := by
  set w : ℝ := 1 - (backwardGaussMap x)^[n] t
  set w' : ℝ := x / (x + 1)
  have hx1_pos : 0 < x + 1 := by linarith
  have hw0 : 0 < w := sub_pos.mpr (iterate_backwardGaussMap_lt_one ht1 n)
  have hw1 : w ≤ 1 := by linarith [iterate_backwardGaussMap_nonneg (x := x) ht0 n]
  have hw'0 : 0 < w' := div_pos hx hx1_pos
  have hw'1 : w' < 1 := (div_lt_one hx1_pos).mpr (by linarith)
  have hq : 0 < backwardDenSeq x t n := backwardDenSeq_pos hx ht1 n
  have hqprev : 0 ≤ backwardDenPrev x t n := backwardDenPrev_nonneg hx ht1 n
  have hdiff_pos : 0 < backwardDenSeq x t n - backwardDenPrev x t n :=
    sub_pos.mpr (backwardDenPrev_lt_backwardDenSeq hx ht1 n)
  have hden_w : backwardDenSeq x t n - backwardDenPrev x t n ≤
      backwardDenSeq x t n - w * backwardDenPrev x t n := by nlinarith
  have hden_w_pos : 0 < backwardDenSeq x t n - w * backwardDenPrev x t n :=
    lt_of_lt_of_le hdiff_pos hden_w
  have hden_w'_mul : backwardDenSeq x t n ≤
      (x + 1) * (backwardDenSeq x t n - w' * backwardDenPrev x t n) := by
    have heq : (x + 1) * (backwardDenSeq x t n - w' * backwardDenPrev x t n) =
        backwardDenSeq x t n + x * (backwardDenSeq x t n - backwardDenPrev x t n) := by
      dsimp [w']; field_simp [hx1_pos.ne']; ring
    rw [heq]
    linarith [mul_pos hx hdiff_pos]
  have hden_w'_le : backwardDenSeq x t n / (x + 1) ≤
      backwardDenSeq x t n - w' * backwardDenPrev x t n :=
    (div_le_iff₀' hx1_pos).mpr hden_w'_mul
  have hden_w'_pos : 0 < backwardDenSeq x t n - w' * backwardDenPrev x t n :=
    lt_of_lt_of_le (div_pos hq hx1_pos) hden_w'_le
  have hm := eq_backwardConvergent_mobiusPrev hx ht0 ht1 n
  have hsub : t - backwardRootConvergent x t n =
      -((w - w') * x ^ n) /
        ((backwardDenSeq x t n - w * backwardDenPrev x t n) *
          (backwardDenSeq x t n - w' * backwardDenPrev x t n)) := by
    conv_lhs => arg 1; rw [hm]
    rw [backwardRootConvergent_apply]
    have hdet := backwardNumSeq_mul_denPrev_sub x t n
    have halg : (backwardNumSeq x t n - w * backwardNumPrev x t n) /
          (backwardDenSeq x t n - w * backwardDenPrev x t n) -
          (backwardNumSeq x t n - w' * backwardNumPrev x t n) /
          (backwardDenSeq x t n - w' * backwardDenPrev x t n) =
        (w - w') * (backwardNumSeq x t n * backwardDenPrev x t n -
          backwardDenSeq x t n * backwardNumPrev x t n) /
          ((backwardDenSeq x t n - w * backwardDenPrev x t n) *
            (backwardDenSeq x t n - w' * backwardDenPrev x t n)) := by
      rw [div_sub_div _ _ hden_w_pos.ne' hden_w'_pos.ne']
      congr 1; ring
    rw [halg, hdet]; ring
  rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos hx n),
    abs_of_pos (mul_pos hden_w_pos hden_w'_pos)]
  have hww' : |w - w'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnum_le : |w - w'| * x ^ n ≤ x ^ n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hww' (pow_nonneg hx.le n)
  have hden_prod : backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n) /
        (x + 1) ≤
      (backwardDenSeq x t n - w * backwardDenPrev x t n) *
        (backwardDenSeq x t n - w' * backwardDenPrev x t n) := by
    have hmul := mul_le_mul hden_w hden_w'_le (div_pos hq hx1_pos).le hden_w_pos.le
    have hswap : (backwardDenSeq x t n - backwardDenPrev x t n) * (backwardDenSeq x t n / (x + 1)) =
        backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n) / (x + 1) := by
      ring
    linarith
  have hden_lhs_pos :
      0 < backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n) / (x + 1) :=
    div_pos (mul_pos hq hdiff_pos) hx1_pos
  have hdiv_le : |w - w'| * x ^ n /
        ((backwardDenSeq x t n - w * backwardDenPrev x t n) *
          (backwardDenSeq x t n - w' * backwardDenPrev x t n)) ≤
      x ^ n / (backwardDenSeq x t n *
        (backwardDenSeq x t n - backwardDenPrev x t n) / (x + 1)) :=
    div_le_div₀ (pow_nonneg hx.le n) hnum_le hden_lhs_pos hden_prod
  have heq_rhs : x ^ n / (backwardDenSeq x t n *
        (backwardDenSeq x t n - backwardDenPrev x t n) / (x + 1)) =
      (x + 1) * x ^ n /
        (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n)) := by
    field_simp [hx1_pos.ne', hq.ne', hdiff_pos.ne']
  exact hdiv_le.trans_eq heq_rhs

/-- Approximation bound for `backwardRootConvergent x t n` (`n ≥ 1`):
`|t - vₙ| ≤ (x + 1) * xⁿ / (qₙ (qₙ - qₙ₋₁))`. -/
theorem abs_sub_backwardRootConvergent_le {x t : ℝ} (hx : 0 < x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) {n : ℕ} (hn : 1 ≤ n) :
    |t - backwardRootConvergent x t n| ≤
      (x + 1) * x ^ n /
        (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenSeq x t (n - 1))) := by
  rw [← backwardDenPrev_eq_sub_one x t hn]
  exact abs_sub_backwardRootConvergent_le_prev hx ht0 ht1 n

/-- Linear error bound `|t - vₙ| ≤ (x + 1) / (n + 1)` when `x ≥ 1` and `t ∈ [0, 1)`. -/
theorem abs_sub_backwardRootConvergent_le_one_div_succ {x t : ℝ} (hx : 1 ≤ x) (ht0 : 0 ≤ t)
    (ht1 : t < 1) (n : ℕ) :
    |t - backwardRootConvergent x t n| ≤ (x + 1) / ((n : ℝ) + 1) := by
  have hx0 : 0 < x := by linarith
  have h1 := abs_sub_backwardRootConvergent_le_prev hx0 ht0 ht1 n
  have hq : ((n : ℝ) + 1) ≤ backwardDenSeq x t n := nat_succ_le_backwardDenSeq hx ht1 n
  have hd := (pow_le_backwardDenSeq_sub_denPrev hx0 ht1 n).1
  have hden_le : ((n : ℝ) + 1) * x ^ n ≤
      backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n) :=
    mul_le_mul hq hd (pow_pos hx0 n).le (backwardDenSeq_pos hx0 ht1 n).le
  have h2 : (x + 1) * x ^ n /
        (backwardDenSeq x t n * (backwardDenSeq x t n - backwardDenPrev x t n)) ≤
      (x + 1) * x ^ n / (((n : ℝ) + 1) * x ^ n) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have h3 : (x + 1) * x ^ n / (((n : ℝ) + 1) * x ^ n) = (x + 1) / ((n : ℝ) + 1) := by
    field_simp [(pow_pos hx0 n).ne']
  exact h1.trans (h2.trans_eq h3)

/-- Density of `Set.range (evalBackwardTree x)` in `(0, 1)` for `x ≥ 1` (`Theorem 3.1(1)`). -/
theorem Ioo_subset_closure_range_evalBackwardTree {x : ℝ} (hx : 1 ≤ x) :
    Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range (evalBackwardTree x)) := by
  have hx0 : 0 < x := by linarith
  intro t ⟨ht0, ht1⟩
  have htend : Tendsto (fun n : ℕ ↦ (x + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (x + 1)).comp (tendsto_add_atTop_nat 1)
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨backwardRootConvergent x t N,
    backwardRootConvergent_mem_range hx0 ht1 N, ?_⟩
  have h1 := abs_sub_backwardRootConvergent_le_one_div_succ hx ht0.le ht1 N
  have h2 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (x + 1) / ((N : ℝ) + 1))]
    at h2
  rw [Real.dist_eq]
  exact h1.trans_lt h2

/-- Theorem 3.1(1) (`\label{th:backwardcf}`), `x ≥ 1` branch: `evalBackwardTree x` is injective
into `(0, 1)` with dense image. -/
theorem backwardTree_thm3_1_part1_ge_one {x : ℝ} (hx : 1 ≤ x) :
    Function.Injective (evalBackwardTree x) ∧
      (∀ w : List Bool, evalBackwardTree x w ∈ Set.Ioo 0 1) ∧
      Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range (evalBackwardTree x)) := by
  have hx0 : 0 < x := by linarith
  exact ⟨evalBackwardTree_injective hx0, evalBackwardTree_mem_Ioo hx0,
    Ioo_subset_closure_range_evalBackwardTree hx⟩

/-- Theorem 3.1(1) (`\label{th:backwardcf}`), combined for all `x > 0`: `evalBackwardTree x`
injectively maps into `(0, 1)`, with dense image for `x ≥ 1` and non-dense image for
`0 < x < 1`. -/
theorem backwardTree_thm3_1_part1 {x : ℝ} (hx : 0 < x) :
    Function.Injective (evalBackwardTree x) ∧
      (∀ w : List Bool, evalBackwardTree x w ∈ Set.Ioo 0 1) ∧
      (1 ≤ x → Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range (evalBackwardTree x))) ∧
      (x < 1 → ¬ Set.Ioo (0 : ℝ) 1 ⊆ closure (Set.range (evalBackwardTree x))) :=
  ⟨evalBackwardTree_injective hx, evalBackwardTree_mem_Ioo hx,
    fun hx1 ↦ Ioo_subset_closure_range_evalBackwardTree hx1,
    fun hx1 ↦ (thm_backwardcf_part1_lt_one hx hx1).2.2⟩

/-- Theorem 3.1(2) (`\label{th:backwardcf}`): for `x ≥ 1`, `evalBackwardTree x` bijectively maps
the tree to `ℚ ∩ (0, 1)` if and only if `x ∈ ℕ⁺`. -/
theorem backwardTree_thm3_1_part2 {x : ℝ} (hx : 1 ≤ x) :
    Set.BijOn (evalBackwardTree x) Set.univ
        {y : ℝ | y ∈ Set.Ioo 0 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)} ↔
      x ∈ Set.range ((↑) : ℕ+ → ℝ) := by
  have hx0 : 0 < x := by linarith
  constructor
  · intro hbij
    have hroot : evalBackwardTree x [] ∈
        {y : ℝ | y ∈ Set.Ioo 0 1 ∧ y ∈ Set.range ((↑) : ℚ → ℝ)} :=
      hbij.mapsTo (Set.mem_univ [])
    obtain ⟨r, hr⟩ := hroot.2
    rw [evalBackwardTree_nil] at hr
    have hr0 : 0 < r := by
      have : 0 < 1 / (x + 1) := one_div_pos.mpr (by linarith)
      exact_mod_cast hr ▸ this
    have hr1 : r < 1 := by
      have : 1 / (x + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      exact_mod_cast hr ▸ this
    let x₀ : ℚ := (1 - r) / r
    have hx₀_pos : 0 < x₀ := div_pos (sub_pos.mpr hr1) hr0
    have hx_eq : (x₀ : ℝ) = x := by
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
      have hx1_ne : x + 1 ≠ 0 := by linarith
      have hmul : (r : ℝ) * (x + 1) = 1 := by rw [hr, one_div_mul_cancel hx1_ne]
      push_cast [x₀]; rw [div_eq_iff hr_ne]; linarith
    rw [← hx_eq] at hx0 ⊢
    refine (finite_backwardExpansion_rat_iff_pnat hx₀_pos).mp fun t ht htrat ↦ ?_
    obtain ⟨w, _, hw⟩ := hbij.surjOn ⟨ht, htrat⟩
    rw [← hx_eq] at hw
    rw [← hw]
    exact exists_iterate_backwardGaussMap_eq_zero_of_mem_range hx0 ⟨w, rfl⟩
  · rintro ⟨N, rfl⟩
    have hxN : 0 < ((N : ℕ+) : ℚ) := by exact_mod_cast N.pos
    refine ⟨fun w _ ↦ ⟨evalBackwardTree_mem_Ioo hx0 w,
        evalBackwardTree_mem_range_rat hx0 ⟨(N : ℚ), by push_cast; rfl⟩ w⟩,
      (evalBackwardTree_injective hx0).injOn, ?_⟩
    rintro y ⟨hy_ioo, hy_rat⟩
    obtain ⟨n, hn1, hz⟩ :=
      (finite_backwardExpansion_rat_iff_pnat hxN).mpr ⟨N, by push_cast; rfl⟩ y hy_ioo hy_rat
    obtain ⟨w, hw⟩ :=
      (exists_iterate_backwardGaussMap_eq_zero_iff_mem_range hx0 hy_ioo.1 hy_ioo.2).mp
        ⟨n, hn1, hz⟩
    exact ⟨w, Set.mem_univ w, hw⟩

end Papers.arxiv_2512_11595
