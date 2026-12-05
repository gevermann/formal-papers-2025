module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hala King, Victor Pambuccian, "Generalized
   Schatunowsky theorem in a weak arithmetic", arXiv:2506.08256,
   https://arxiv.org/abs/2506.08256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08256.Schatunowsky

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.Factorial
import TauCeti.NumberTheory.Chebyshev.LogFactorial

/-!
# Elementary Proof of Axiom A19 in `ℕ` and the Standard Model of `Σ'`

This module proves Axiom `A19` unconditionally in the standard model `ℕ` (cited from Kaneko–Nakai
[2, p. 445, (6)] in Section 3 of `arXiv:2506.08256`): for any three consecutive primes `r < p < q`
with `17 < q`, we have `q² < 2 · p · r`.

The proof is completely elementary under standard Lean axioms:
1. Using Chebyshev's 30-identity
   `U(x) = log ⌊x⌋! - log ⌊x/2⌋! - log ⌊x/3⌋! - log ⌊x/5⌋! + log ⌊x/30⌋!` together with
   `TauCeti.NumberTheory.Chebyshev.LogFactorial`, `TauCeti.Analysis.SpecialFunctions.Log.Factorial`,
   and the Costa–Pereira bound `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`, we prove
   `0 < θ(5x / 4) - θ(x)` for all `x ≥ 160000`.
2. A 43-prime ladder extends the existence of a prime in `(n, 5n / 4)` down to all `n ≥ 24`.
3. For `r ≥ 24`, two applications yield `q² < (125 / 64) p r < 2 p r`; the four small triples
   `(13, 17, 19)`, `(17, 19, 23)`, `(19, 23, 29)`, `(23, 29, 31)` are checked directly.

We then verify `ℕ ⊨ theorySigmaPrime` (establishing non-vacuity of `Σ` and `Σ'`, and feeding into
the nonstandard countermodels of Sections 5–6), and record compiling counterexamples in `ℕ` for
the literal-source variants documented in `README.md` (`## Formalization Notes`).

## Main results

* `Papers.arxiv_2506_08256.exists_prime_in_five_fourths`: for all `n ≥ 24`, there exists a prime
  `p` with `n < p` and `4 * p < 5 * n`.
* `Papers.arxiv_2506_08256.nat_ax19`: for consecutive primes `r < p < q` in `ℕ` with `17 < q`,
  `q * q < 2 * p * r`.
* `Papers.arxiv_2506_08256.nat_models_theorySigmaPrime`: `ℕ ⊨ theorySigmaPrime`.
-/

public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language Finset ArithmeticFunction
open scoped Chebyshev Nat

section ChebyshevPrimeGap

/-- Chebyshev's linear combination of log-factorials at modulus `30`:
`U(x) = log ⌊x⌋! - log ⌊x/2⌋! - log ⌊x/3⌋! - log ⌊x/5⌋! + log ⌊x/30⌋!`. -/
private noncomputable def chebyshevU (x : ℝ) : ℝ :=
  Real.log (⌊x⌋₊ ! : ℝ) - Real.log (⌊x / 2⌋₊ ! : ℝ) - Real.log (⌊x / 3⌋₊ ! : ℝ) -
    Real.log (⌊x / 5⌋₊ ! : ℝ) + Real.log (⌊x / 30⌋₊ ! : ℝ)

/-- Periodic weight `k - ⌊k/2⌋ - ⌊k/3⌋ - ⌊k/5⌋ + ⌊k/30⌋` of Chebyshev's 30-identity. -/
private def chebyshevWeight (k : ℕ) : ℤ :=
  (k : ℤ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ) + (k / 30 : ℕ)

private theorem chebyshevWeight_bounds (k : ℕ) :
    0 ≤ chebyshevWeight k ∧ chebyshevWeight k ≤ 1 := by
  dsimp [chebyshevWeight]
  omega

private theorem chebyshevWeight_eq_one {k : ℕ} (h1 : 1 ≤ k) (h5 : k ≤ 5) :
    chebyshevWeight k = 1 := by
  dsimp [chebyshevWeight]
  omega

private theorem floor_div_nat_eq_div {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
    have h1 : (⌊x / (d : ℝ)⌋₊ : ℝ) ≤ x / (d : ℝ) := Nat.floor_le (div_nonneg hx hd_pos.le)
    have h2 : (⌊x / (d : ℝ)⌋₊ * d : ℝ) ≤ x := (le_div_iff₀ hd_pos).1 h1
    exact (Nat.le_floor_iff hx).2 (by exact_mod_cast h2)
  · apply (Nat.le_floor_iff (div_nonneg hx hd_pos.le)).2
    rw [le_div_iff₀ hd_pos]
    have h1 : (⌊x⌋₊ / d * d : ℕ) ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
    have h2 : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    push_cast at h2
    linarith

private theorem sum_vonMangoldt_floor_extend {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ∑ n ∈ Ioc 0 ⌊x / d⌋₊, Λ n * (⌊x / d / n⌋₊ : ℝ) =
      ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ((⌊x / n⌋₊ / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hle : ⌊x / d⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (div_le_self hx (by exact_mod_cast hd))
  have hsub : Ioc 0 ⌊x / d⌋₊ ⊆ Ioc 0 ⌊x⌋₊ := Ioc_subset_Ioc_right hle
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun n _ ↦ ?_
    congr 1
    have hdiv : x / (d : ℝ) / (n : ℝ) = x / (n : ℝ) / (d : ℝ) := div_right_comm x d n
    rw [hdiv, floor_div_nat_eq_div (div_nonneg hx (Nat.cast_nonneg n)) hd]
  · intro n hn hnot
    have hlt : ⌊x / d⌋₊ < n := by
      simp only [mem_Ioc] at hn hnot
      omega
    have hzero : ⌊x / n⌋₊ / d = 0 := by
      rw [← floor_div_nat_eq_div (div_nonneg hx (Nat.cast_nonneg n)) hd, div_right_comm]
      apply Nat.floor_eq_zero.2
      have h1 : x / (d : ℝ) < (n : ℝ) := (Nat.floor_lt (div_nonneg hx hd_pos.le)).1 hlt
      exact (div_lt_one (by exact_mod_cast (mem_Ioc.1 hn).1 : (0 : ℝ) < n)).2 h1
    simp only [hzero, Nat.cast_zero, mul_zero]

private theorem chebyshevU_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    chebyshevU x = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (chebyshevWeight ⌊x / n⌋₊ : ℝ) := by
  unfold chebyshevU
  rw [Chebyshev.log_floor_factorial_eq_sum_vonMangoldt x,
    Chebyshev.log_floor_factorial_eq_sum_vonMangoldt (x / 2),
    Chebyshev.log_floor_factorial_eq_sum_vonMangoldt (x / 3),
    Chebyshev.log_floor_factorial_eq_sum_vonMangoldt (x / 5),
    Chebyshev.log_floor_factorial_eq_sum_vonMangoldt (x / 30)]
  have h2 := sum_vonMangoldt_floor_extend hx (d := 2) (by omega)
  have h3 := sum_vonMangoldt_floor_extend hx (d := 3) (by omega)
  have h5 := sum_vonMangoldt_floor_extend hx (d := 5) (by omega)
  have h30 := sum_vonMangoldt_floor_extend hx (d := 30) (by omega)
  norm_num at h2 h3 h5 h30
  rw [h2, h3, h5, h30, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [chebyshevWeight, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private theorem chebyshevU_le_psi {x : ℝ} (hx : 0 ≤ x) : chebyshevU x ≤ ψ x := by
  rw [chebyshevU_eq_sum hx, Chebyshev.psi]
  refine sum_le_sum fun n _ ↦ ?_
  have hw : (chebyshevWeight ⌊x / n⌋₊ : ℝ) ≤ 1 := by
    exact_mod_cast (chebyshevWeight_bounds ⌊x / n⌋₊).2
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

private theorem psi_sub_psi_div_six_le_chebyshevU {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) ≤ chebyshevU x := by
  rw [chebyshevU_eq_sum hx, Chebyshev.psi, Chebyshev.psi]
  have hsub : Ioc 0 ⌊x / 6⌋₊ ⊆ Ioc 0 ⌊x⌋₊ :=
    Ioc_subset_Ioc_right (Nat.floor_mono (div_le_self hx (by norm_num)))
  rw [← sum_sdiff hsub, add_sub_cancel_right]
  calc
    ∑ n ∈ Ioc 0 ⌊x⌋₊ \ Ioc 0 ⌊x / 6⌋₊, Λ n
      = ∑ n ∈ Ioc 0 ⌊x⌋₊ \ Ioc 0 ⌊x / 6⌋₊, Λ n * (chebyshevWeight ⌊x / n⌋₊ : ℝ) := by
        refine sum_congr rfl fun n hn ↦ ?_
        simp only [mem_sdiff, mem_Ioc, not_and, not_le] at hn
        have hn1 : 1 ≤ n := hn.1.1
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).1 hn.1.2
        have hgt : x / 6 < (n : ℝ) := (Nat.floor_lt (by positivity)).1 (hn.2 hn.1.1)
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hge1 : 1 ≤ ⌊x / n⌋₊ := (Nat.one_le_floor_iff (x / n)).2 ((one_le_div hnpos).2 hnx)
        have hle5 : ⌊x / n⌋₊ ≤ 5 := by
          have h6 : x < ((6 : ℕ) : ℝ) * (n : ℝ) := by push_cast; linarith
          have hlt6 : ⌊x / n⌋₊ < 6 := (Nat.floor_lt (div_nonneg hx hnpos.le)).2
            ((div_lt_iff₀ hnpos).2 h6)
          omega
        rw [chebyshevWeight_eq_one hge1 hle5, Int.cast_one, mul_one]
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (chebyshevWeight ⌊x / n⌋₊ : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun n _ _ ↦ ?_
        have hw : (0 : ℝ) ≤ chebyshevWeight ⌊x / n⌋₊ := by
          exact_mod_cast (chebyshevWeight_bounds ⌊x / n⌋₊).1
        exact mul_nonneg vonMangoldt_nonneg hw

/-- Chebyshev's asymptotic constant `A = (7/15) log 2 + (3/10) log 3 + (1/6) log 5`. -/
private noncomputable def chebyshevA : ℝ :=
  (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5

private theorem chebyshevA_identity (x : ℝ) (hx : 0 < x) :
    (x * Real.log x - x) - (x / 2 * Real.log (x / 2) - x / 2) -
      (x / 3 * Real.log (x / 3) - x / 3) - (x / 5 * Real.log (x / 5) - x / 5) +
      (x / 30 * Real.log (x / 30) - x / 30) = chebyshevA * x := by
  have hx0 : x ≠ 0 := hx.ne'
  rw [Real.log_div hx0 (by norm_num), Real.log_div hx0 (by norm_num),
    Real.log_div hx0 (by norm_num), Real.log_div hx0 (by norm_num)]
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = (2 * 3) * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [h30, chebyshevA]
  ring

private theorem abs_chebyshevU_sub_le {x : ℝ} (hx : 30 ≤ x) :
    |chebyshevU x - chebyshevA * x| ≤ (5 / 2 : ℝ) * Real.log x + 5 := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.abs_log_floor_factorial_sub_le (x := x) (by linarith)
  have h2 := Real.abs_log_floor_factorial_sub_le (x := x / 2) (by linarith)
  have h3 := Real.abs_log_floor_factorial_sub_le (x := x / 3) (by linarith)
  have h5 := Real.abs_log_floor_factorial_sub_le (x := x / 5) (by linarith)
  have h30 := Real.abs_log_floor_factorial_sub_le (x := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  rw [abs_le] at h1 h2 h3 h5 h30 ⊢
  have hid := chebyshevA_identity x hx0
  unfold chebyshevU
  constructor <;> linarith

private theorem chebyshevA_gt : (91 / 100 : ℝ) < chebyshevA := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3 : (13 / 12 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : (Real.exp (13 / 12 : ℝ)) ^ 12 < (3 : ℝ) ^ 12 := by
      rw [← Real.exp_nat_mul]
      have h13 : (12 : ℕ) * (13 / 12 : ℝ) = (13 : ℕ) * (1 : ℝ) := by norm_num
      rw [h13, Real.exp_nat_mul]
      have hlt : (Real.exp 1) ^ 13 < (2.72 : ℝ) ^ 13 := by
        gcongr
      have hnum : (2.72 : ℝ) ^ 13 < (3 : ℝ) ^ 12 := by norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 12 (by positivity) hpow
  have hlog5 : (8 / 5 : ℝ) < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : (Real.exp (8 / 5 : ℝ)) ^ 5 < (5 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have h8 : (5 : ℕ) * (8 / 5 : ℝ) = (8 : ℕ) * (1 : ℝ) := by norm_num
      rw [h8, Real.exp_nat_mul]
      have hlt : (Real.exp 1) ^ 8 < (2.72 : ℝ) ^ 8 := by
        gcongr
      have hnum : (2.72 : ℝ) ^ 8 < (5 : ℝ) ^ 5 := by norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow
  unfold chebyshevA
  linarith

private theorem theta_five_fourths_sub_pos {x : ℝ} (hx : 160000 ≤ x) :
    0 < θ ((5 / 4 : ℝ) * x) - θ x := by
  set y : ℝ := (5 / 4 : ℝ) * x
  have hy : 200000 ≤ y := by dsimp [y]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 < y := by linarith
  -- Step 1: Upper bound on ψ(x) via 4 Chebyshev steps + Mathlib's psi_le_const_mul_self.
  have hstep1 := psi_sub_psi_div_six_le_chebyshevU (x := x) (by linarith)
  have hstep2 := psi_sub_psi_div_six_le_chebyshevU (x := x / 6) (by linarith)
  have hstep3 := psi_sub_psi_div_six_le_chebyshevU (x := x / 36) (by linarith)
  have hstep4 := psi_sub_psi_div_six_le_chebyshevU (x := x / 216) (by linarith)
  have hrem := Chebyshev.psi_le_const_mul_self (x := x / 1296) (by linarith)
  have hdiv2 : x / 6 / 6 = x / 36 := by ring
  have hdiv3 : x / 36 / 6 = x / 216 := by ring
  have hdiv4 : x / 216 / 6 = x / 1296 := by ring
  rw [hdiv2] at hstep2
  rw [hdiv3] at hstep3
  rw [hdiv4] at hstep4
  have hu0 := (abs_le.1 (abs_chebyshevU_sub_le (x := x) (by linarith))).2
  have hu1 := (abs_le.1 (abs_chebyshevU_sub_le (x := x / 6) (by linarith))).2
  have hu2 := (abs_le.1 (abs_chebyshevU_sub_le (x := x / 36) (by linarith))).2
  have hu3 := (abs_le.1 (abs_chebyshevU_sub_le (x := x / 216) (by linarith))).2
  have hl0 : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) (by dsimp [y]; linarith)
  have hl1 : Real.log (x / 6) ≤ Real.log y :=
    Real.log_le_log (by linarith) (by dsimp [y]; linarith)
  have hl2 : Real.log (x / 36) ≤ Real.log y :=
    Real.log_le_log (by linarith) (by dsimp [y]; linarith)
  have hl3 : Real.log (x / 216) ≤ Real.log y :=
    Real.log_le_log (by linarith) (by dsimp [y]; linarith)
  have hlog4 : Real.log 4 < 7 / 5 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hpsi_x_le : ψ x ≤ (259 / 216 : ℝ) * chebyshevA * x + (27 / 5 : ℝ) * (x / 1296) +
      10 * Real.log y + 20 := by
    have hrem' : ψ (x / 1296) ≤ (27 / 5 : ℝ) * (x / 1296) := by nlinarith
    linarith
  -- Step 2: Lower bound on ψ(y) = ψ(5x/4).
  have hpsi_y_ge : chebyshevA * y - (5 / 2 : ℝ) * Real.log y - 5 ≤ ψ y := by
    have huy := (abs_le.1 (abs_chebyshevU_sub_le (x := y) (by linarith))).1
    have hle := chebyshevU_le_psi (x := y) (by linarith)
    linarith
  -- Step 3: Upper bound on ψ(y) - θ(y) using Mathlib's Costa-Pereira inequality.
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi y
  have hcp2 : ψ (y ^ (2 : ℝ)⁻¹) ≤ (27 / 5 : ℝ) * y ^ (2 : ℝ)⁻¹ := by
    have h := Chebyshev.psi_le_const_mul_self (x := y ^ (2 : ℝ)⁻¹) (by positivity)
    have hp : 0 ≤ y ^ (2 : ℝ)⁻¹ := by positivity
    nlinarith
  have hcp3 : ψ (y ^ (3 : ℝ)⁻¹) ≤ (27 / 5 : ℝ) * y ^ (3 : ℝ)⁻¹ := by
    have h := Chebyshev.psi_le_const_mul_self (x := y ^ (3 : ℝ)⁻¹) (by positivity)
    have hp : 0 ≤ y ^ (3 : ℝ)⁻¹ := by positivity
    nlinarith
  have hcp5 : ψ (y ^ (5 : ℝ)⁻¹) ≤ (27 / 5 : ℝ) * y ^ (3 : ℝ)⁻¹ := by
    have h := Chebyshev.psi_le_const_mul_self (x := y ^ (5 : ℝ)⁻¹) (by positivity)
    have hle : y ^ (5 : ℝ)⁻¹ ≤ y ^ (3 : ℝ)⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hp : 0 ≤ y ^ (5 : ℝ)⁻¹ := by positivity
    nlinarith
  -- Step 4: Bound log y, y^(1/4), y^(1/3), and 25 in terms of y^(1/2) = √y.
  have hlogy : Real.log y ≤ 4 * y ^ (4 : ℝ)⁻¹ := by
    have h := Real.log_le_rpow_div (x := y) (ε := (4 : ℝ)⁻¹) (by linarith) (by norm_num)
    rw [div_inv_eq_mul, mul_comm] at h
    exact h
  have hy14 : 20 * y ^ (4 : ℝ)⁻¹ ≤ y ^ (2 : ℝ)⁻¹ := by
    have h1 : (20 : ℝ) ≤ y ^ (4 : ℝ)⁻¹ := by
      have hp : (20 : ℝ) ^ (4 : ℝ) ≤ y := by norm_num; linarith
      calc
        (20 : ℝ) = ((20 : ℝ) ^ (4 : ℝ)) ^ (4 : ℝ)⁻¹ := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y ^ (4 : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hp (by norm_num)
    have hmul : y ^ (4 : ℝ)⁻¹ * y ^ (4 : ℝ)⁻¹ = y ^ (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add hy0]; norm_num
    calc
      20 * y ^ (4 : ℝ)⁻¹ ≤ y ^ (4 : ℝ)⁻¹ * y ^ (4 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy0.le _)
      _ = y ^ (2 : ℝ)⁻¹ := hmul
  have hy13 : 7 * y ^ (3 : ℝ)⁻¹ ≤ y ^ (2 : ℝ)⁻¹ := by
    have h1 : (7 : ℝ) ≤ y ^ (6 : ℝ)⁻¹ := by
      have hp : (7 : ℝ) ^ (6 : ℝ) ≤ y := by norm_num; linarith
      calc
        (7 : ℝ) = ((7 : ℝ) ^ (6 : ℝ)) ^ (6 : ℝ)⁻¹ := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ y ^ (6 : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hp (by norm_num)
    have hmul : y ^ (6 : ℝ)⁻¹ * y ^ (3 : ℝ)⁻¹ = y ^ (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add hy0]; norm_num
    calc
      7 * y ^ (3 : ℝ)⁻¹ ≤ y ^ (6 : ℝ)⁻¹ * y ^ (3 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy0.le _)
      _ = y ^ (2 : ℝ)⁻¹ := hmul
  have h25 : (250 : ℝ) ≤ y ^ (2 : ℝ)⁻¹ := by
    have hp : (250 : ℝ) ^ (2 : ℝ) ≤ y := by norm_num; linarith
    calc
      (250 : ℝ) = ((250 : ℝ) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ y ^ (2 : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have hsqrt_y : y ^ (2 : ℝ)⁻¹ ≤ (3 / 1000 : ℝ) * x := by
    have hsq : (y ^ (2 : ℝ)⁻¹) ^ 2 ≤ ((3 / 1000 : ℝ) * x) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
      norm_num
      dsimp [y]
      nlinarith only [hx]
    have hnonneg : 0 ≤ (3 / 1000 : ℝ) * x := by positivity
    have hrnn : 0 ≤ y ^ (2 : ℝ)⁻¹ := Real.rpow_nonneg hy0.le _
    nlinarith only [hsq, hnonneg, hrnn]
  -- Step 5: Combine everything using θ(x) ≤ ψ(x) and chebyshevA > 0.91.
  have hth_le : θ x ≤ ψ x := Chebyshev.theta_le_psi x
  have hA : (91 / 100 : ℝ) * x < chebyshevA * x :=
    mul_lt_mul_of_pos_right chebyshevA_gt (by linarith only [hx])
  have hy_def : y = (5 / 4 : ℝ) * x := rfl
  have hAy : chebyshevA * y = (5 / 4 : ℝ) * (chebyshevA * x) := by rw [hy_def]; ring
  linarith only [hth_le, hpsi_x_le, hpsi_y_ge, hcp, hcp2, hcp3, hcp5, hlogy, hy14, hy13, h25,
    hsqrt_y, hA, hAy]

/-- For every `n ≥ 160000`, there exists a prime `p` with `n < p` and `4 * p < 5 * n`. -/
private theorem exists_prime_in_five_fourths_large {n : ℕ} (hn : 160000 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ 4 * p < 5 * n := by
  have hpos : 0 < θ ((5 / 4 : ℝ) * n) - θ n :=
    theta_five_fourths_sub_pos (by exact_mod_cast hn)
  have hne : θ ((5 / 4 : ℝ) * n) ≠ θ n := by linarith
  have hsub : Nat.primesLE n ⊆ Nat.primesLE ⌊(5 / 4 : ℝ) * n⌋₊ := by
    apply Nat.primesLE_mono
    exact (Nat.le_floor_iff (by positivity)).2 (by linarith)
  have hex : ∃ p ∈ Nat.primesLE ⌊(5 / 4 : ℝ) * n⌋₊, p ∉ Nat.primesLE n := by
    by_contra h
    push Not at h
    have heq : Nat.primesLE ⌊(5 / 4 : ℝ) * n⌋₊ = Nat.primesLE n :=
      Subset.antisymm h hsub
    have hth : θ ((5 / 4 : ℝ) * n) = θ n := by
      rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, heq,
        Nat.floor_natCast]
    exact hne hth
  obtain ⟨p, hp_in, hp_out⟩ := hex
  rw [Nat.mem_primesLE] at hp_in hp_out
  have hp : Nat.Prime p := hp_in.2
  have hnp : n < p := by
    by_contra hle
    exact hp_out ⟨Nat.le_of_not_lt hle, hp⟩
  have hple : (p : ℝ) ≤ (5 / 4 : ℝ) * n := (Nat.le_floor_iff (by positivity)).1 hp_in.1
  have h4p_le : 4 * p ≤ 5 * n := by
    have : (4 * p : ℝ) ≤ (5 * n : ℝ) := by linarith
    exact_mod_cast this
  have h4p_ne : 4 * p ≠ 5 * n := by
    intro heq
    have h5dvd : 5 ∣ 4 * p := ⟨n, heq⟩
    have h5p : 5 ∣ p := (Nat.Prime.dvd_mul (by decide)).1 h5dvd |>.resolve_left (by decide)
    have hp5 : p = 5 := (hp.eq_one_or_self_of_dvd 5 h5p).resolve_left (by omega) |>.symm
    omega
  exact ⟨p, hp, hnp, by omega⟩

private theorem ladder_step {a b n : ℕ} (hb : Nat.Prime b) (h4b : 4 * b < 5 * a)
    (h1 : a ≤ n) (h2 : n < b) : ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ 4 * p < 5 * n :=
  ⟨b, hb, h2, by omega⟩

private theorem exists_prime_in_five_fourths_chain (L : List ℕ)
    (hprime : ∀ p ∈ L, Nat.Prime p)
    (hstep : L.IsChain (fun a b ↦ 4 * b < 5 * a))
    {a n : ℕ} (ha : L.head? = some a) (han : a ≤ n)
    {z : ℕ} (hz : L.getLast? = some z) (hnz : n < z) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ 4 * p < 5 * n := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hz
      omega
    | cons y ys =>
      have hxy : 4 * y < 5 * x := (List.isChain_cons_cons.1 hstep).1
      have hchain_tail : (y :: ys).IsChain (fun a b ↦ 4 * b < 5 * a) :=
        (List.isChain_cons_cons.1 hstep).2
      have hprime_y : Nat.Prime y := hprime y (by simp)
      by_cases hny : n < y
      · exact ladder_step hprime_y hxy han hny
      · exact ih (fun p hp ↦ hprime p (by simp [hp])) hchain_tail rfl (by omega)
          (by simpa [List.getLast?_cons_cons] using hz)

/-- **Prime in `(n, 5n / 4)` for all `n ≥ 24`**: elementary Chebyshev bound + 43-prime ladder. -/
theorem exists_prime_in_five_fourths {n : ℕ} (hn : 24 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ 4 * p < 5 * n := by
  by_cases hbig : 160000 ≤ n
  · exact exists_prime_in_five_fourths_large hbig
  · by_cases h29 : n < 29
    · exact ⟨29, by norm_num, h29, by omega⟩
    · let L : List ℕ :=
        [29, 31, 37, 43, 53, 61, 73, 89, 109, 131, 163, 199, 241, 293, 359, 443, 547, 683,
         853, 1063, 1327, 1657, 2069, 2579, 3221, 4021, 5023, 6277, 7841, 9791, 12227, 15277,
         19087, 23857, 29819, 37273, 46591, 58237, 72767, 90947, 113683, 142099, 177623]
      have hprime : ∀ p ∈ L, Nat.Prime p := by
        intro p hp
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> norm_num
      have hchain : L.IsChain (fun a b ↦ 4 * b < 5 * a) := by decide
      exact exists_prime_in_five_fourths_chain L hprime hchain (a := 29) rfl (by omega)
        (z := 177623) rfl (by omega)

/-- **Axiom A19 in `ℕ` (Kaneko–Nakai [2, p. 445, (6)])**: for any three consecutive primes
`r < p < q` in `ℕ` with `17 < q`, we have `q² < 2 · p · r`. -/
theorem nat_ax19 {r p q : ℕ} (hq17 : 17 < q)
    (hr : Nat.Prime r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hrp : r < p) (hpq : p < q)
    (hmid1 : ∀ u, r < u → Nat.Prime u → p ≤ u)
    (hmid2 : ∀ u, p < u → Nat.Prime u → q ≤ u) :
    q * q < 2 * p * r := by
  by_cases hr24 : 24 ≤ r
  · obtain ⟨p', hp', hrp', h4p'⟩ := exists_prime_in_five_fourths hr24
    have hp_le : p ≤ p' := hmid1 p' hrp' hp'
    have h4p : 4 * p < 5 * r := by omega
    obtain ⟨q', hq', hpq', h4q'⟩ := exists_prime_in_five_fourths (by omega : 24 ≤ p)
    have hq_le : q ≤ q' := hmid2 q' hpq' hq'
    have h4q : 4 * q < 5 * p := by omega
    nlinarith
  · have hrcases : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 :=
      (by decide : ∀ n < 24, Nat.Prime n →
        n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23)
        r (by omega) hr
    have hnext : ∀ a b : ℕ, Nat.Prime b → a < b → (∀ u, a < u → Nat.Prime u → b ≤ u) →
        ∀ c, a < c → Nat.Prime c → (∀ u < c, a < u → ¬Nat.Prime u) → b = c := by
      intro a b hb hab hmin c hac hc hnone
      have hbc : b ≤ c := hmin c hac hc
      rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
      · rfl
      · exact False.elim (hnone b hlt hab hb)
    rcases hrcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp3 : p = 3 := hnext 2 p hp hrp hmid1 3 (by omega) (by decide) (by decide)
      subst hp3
      have hq5 : q = 5 := hnext 3 q hq hpq hmid2 5 (by omega) (by decide) (by decide)
      omega
    · have hp5 : p = 5 := hnext 3 p hp hrp hmid1 5 (by omega) (by decide) (by decide)
      subst hp5
      have hq7 : q = 7 := hnext 5 q hq hpq hmid2 7 (by omega) (by decide) (by decide)
      omega
    · have hp7 : p = 7 := hnext 5 p hp hrp hmid1 7 (by omega) (by decide) (by decide)
      subst hp7
      have hq11 : q = 11 := hnext 7 q hq hpq hmid2 11 (by omega) (by decide) (by decide)
      omega
    · have hp11 : p = 11 := hnext 7 p hp hrp hmid1 11 (by omega) (by decide) (by decide)
      subst hp11
      have hq13 : q = 13 := hnext 11 q hq hpq hmid2 13 (by omega) (by decide) (by decide)
      omega
    · have hp13 : p = 13 := hnext 11 p hp hrp hmid1 13 (by omega) (by decide) (by decide)
      subst hp13
      have hq17' : q = 17 := hnext 13 q hq hpq hmid2 17 (by omega) (by decide) (by decide)
      omega
    · have hp17 : p = 17 := hnext 13 p hp hrp hmid1 17 (by omega) (by decide) (by decide)
      subst hp17
      have hq19 : q = 19 := hnext 17 q hq hpq hmid2 19 (by omega) (by decide) (by decide)
      subst hq19; decide
    · have hp19 : p = 19 := hnext 17 p hp hrp hmid1 19 (by omega) (by decide) (by decide)
      subst hp19
      have hq23 : q = 23 := hnext 19 q hq hpq hmid2 23 (by omega) (by decide) (by decide)
      subst hq23; decide
    · have hp23 : p = 23 := hnext 19 p hp hrp hmid1 23 (by omega) (by decide) (by decide)
      subst hp23
      have hq29 : q = 29 := hnext 23 q hq hpq hmid2 29 (by omega) (by decide) (by decide)
      subst hq29; decide
    · have hp29 : p = 29 := hnext 23 p hp hrp hmid1 29 (by omega) (by decide) (by decide)
      subst hp29
      have hq31 : q = 31 := hnext 29 q hq hpq hmid2 31 (by omega) (by decide) (by decide)
      subst hq31; decide

end ChebyshevPrimeGap

section StandardModelNat

/-- Canonical `arithmeticLang.Structure` on `ℕ`. -/
instance instNatArithStructure : arithmeticLang.Structure ℕ :=
  arithStructureOf ℕ

/-- Numerals in `ℕ` evaluate to themselves. -/
@[simp]
theorem nat_aNum (n : ℕ) : aNum (M := ℕ) n = n := by
  match n with
  | 0 => simp [aNum_zero]
  | 1 => simp [aNum_one]
  | k + 2 =>
    simp only [aNum_add_two, nat_aNum (k + 1), aAdd_arithStructureOf, aOne_arithStructureOf]
    omega

/-- `aLE` on `ℕ` coincides with `≤`. -/
theorem nat_aLE_iff {x y : ℕ} : aLE x y ↔ x ≤ y := by
  rw [aLE_iff]
  simp only [aLT_arithStructureOf]
  omega

/-- `aDvd` on `ℕ` coincides with `∣`. -/
theorem nat_aDvd_iff {x y : ℕ} : aDvd x y ↔ x ∣ y := by
  rw [aDvd_iff]
  simp only [aMul_arithStructureOf, dvd_iff_exists_eq_mul_right, eq_comm]

/-- `ℕ` is a model of `PA⁻`. -/
theorem nat_models_paMinus : (ℕ : Type) ⊨ paMinus := by
  refine models_paMinus_of_axioms ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y z; simp only [aAdd_arithStructureOf]; exact Nat.add_assoc x y z
  · intro x y; simp only [aAdd_arithStructureOf]; exact Nat.add_comm x y
  · intro x y z; simp only [aMul_arithStructureOf]; exact Nat.mul_assoc x y z
  · intro x y; simp only [aMul_arithStructureOf]; exact Nat.mul_comm x y
  · intro x y z; simp only [aAdd_arithStructureOf, aMul_arithStructureOf]; exact Nat.mul_add x y z
  · intro x; simp only [aAdd_arithStructureOf, aMul_arithStructureOf, aZero_arithStructureOf]
    exact ⟨Nat.add_zero x, Nat.mul_zero x⟩
  · intro x; simp only [aMul_arithStructureOf, aOne_arithStructureOf]; exact Nat.mul_one x
  · intro _ _ _ h; simp only [aLT_arithStructureOf] at h ⊢; exact Nat.lt_trans h.1 h.2
  · intro x; simp only [aLT_arithStructureOf]; exact Nat.lt_irrefl x
  · intro x y; simp only [aLT_arithStructureOf]; exact Nat.lt_trichotomy x y
  · intro _ _ z h; simp only [aLT_arithStructureOf, aAdd_arithStructureOf] at h ⊢
    exact Nat.add_lt_add_right h z
  · intro _ _ _ h; simp only [aLT_arithStructureOf, aMul_arithStructureOf,
      aZero_arithStructureOf] at h ⊢
    exact Nat.mul_lt_mul_of_pos_right h.2 h.1
  · intro x y
    refine ⟨y - x, fun h ↦ ?_⟩
    simp only [aLT_arithStructureOf, aAdd_arithStructureOf] at h ⊢
    exact Nat.add_sub_of_le (Nat.le_of_lt h)
  · intro x
    simp only [aZero_arithStructureOf, aOne_arithStructureOf, aLT_arithStructureOf]
    exact ⟨Nat.zero_lt_one, fun hx ↦ by omega⟩
  · intro x
    simp only [aZero_arithStructureOf, aLT_arithStructureOf]
    omega

/-- `aPi2` on `ℕ` coincides with `Nat.Prime`. -/
theorem nat_aPi2_iff {p : ℕ} : aPi2 p ↔ Nat.Prime p := by
  constructor
  · intro hp
    have : (ℕ : Type) ⊨ paMinus := nat_models_paMinus
    by_contra hnp
    have := pa_not_pi2_aNum_of_not_prime (M := ℕ) hnp
    rw [nat_aNum] at this
    exact this hp
  · intro hp
    rw [aPi2_iff]
    intro a b c
    simp only [aLT_arithStructureOf, aOne_arithStructureOf, aMul_arithStructureOf]
    by_cases hd : p * c = a * b
    · have hdvd : p ∣ a * b := ⟨c, hd.symm⟩
      rcases hp.dvd_mul.1 hdvd with ⟨d, hda⟩ | ⟨d, hdb⟩
      · exact ⟨d, hp.one_lt, fun _ ↦ Or.inl hda.symm⟩
      · exact ⟨d, hp.one_lt, fun _ ↦ Or.inr hdb.symm⟩
    · exact ⟨0, hp.one_lt, fun h ↦ False.elim (hd h)⟩

/-- `aCoprime` on `ℕ` coincides with `Nat.Coprime`. -/
theorem nat_aCoprime_iff {m n : ℕ} : aCoprime m n ↔ Nat.Coprime m n := by
  rw [aCoprime_iff]
  simp only [nat_aDvd_iff, aOne_arithStructureOf]
  constructor
  · intro h
    exact h (Nat.gcd m n) ⟨Nat.gcd_dvd_left m n, Nat.gcd_dvd_right m n⟩
  · intro h d ⟨hdm, hdn⟩
    have hd : d ∣ Nat.gcd m n := Nat.dvd_gcd hdm hdn
    rw [h] at hd
    exact Nat.eq_one_of_dvd_one hd

/-- `aConsecPrime` on `ℕ` characterizes consecutive primes. -/
theorem nat_aConsecPrime_iff {a b : ℕ} :
    aConsecPrime a b ↔
      Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ ∀ u : ℕ, a < u → Nat.Prime u → b ≤ u := by
  constructor
  · intro h
    exact ⟨nat_aPi2_iff.1 h.left_pi2, nat_aPi2_iff.1 h.right_pi2,
      (aLT_arithStructureOf _ _).1 h.lt,
      fun u hau hu ↦ nat_aLE_iff.1
        (h.le_of_lt_pi2 ((aLT_arithStructureOf _ _).2 hau) (nat_aPi2_iff.2 hu))⟩
  · rintro ⟨ha, hb, hab, hmin⟩
    exact aConsecPrime.mk (nat_aPi2_iff.2 ha) (nat_aPi2_iff.2 hb)
      ((aLT_arithStructureOf _ _).2 hab)
      fun u hau hu ↦ nat_aLE_iff.2
        (hmin u ((aLT_arithStructureOf _ _).1 hau) (nat_aPi2_iff.1 hu))

/-- `ℕ` satisfies Axiom `A16`. -/
theorem nat_models_ax16 : (ℕ : Type) ⊨ ax16 := by
  classical
  rw [realize_ax16]
  intro p
  have hex : ∃ q, p < q ∧ Nat.Prime q := by
    obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq⟩
  refine ⟨Nat.find hex, fun u _ ↦ ?_⟩
  have hspec := Nat.find_spec hex
  simp only [aLT_arithStructureOf]
  refine ⟨hspec.1, nat_aPi2_iff.2 hspec.2, fun ⟨hu, hpu⟩ ↦ nat_aLE_iff.2 ?_⟩
  exact Nat.find_min' hex ⟨hpu, nat_aPi2_iff.1 hu⟩

/-- `ℕ` satisfies Axiom `A17`. -/
theorem nat_models_ax17 : (ℕ : Type) ⊨ ax17 := by
  classical
  rw [realize_ax17]
  intro p
  by_cases h : 2 < p
  · let S : Finset ℕ := (Finset.range p).filter Nat.Prime
    have hS : S.Nonempty := ⟨2, Finset.mem_filter.2 ⟨Finset.mem_range.2 h, by decide⟩⟩
    refine ⟨S.max' hS, fun u _ ↦ ?_⟩
    have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    simp only [aLT_arithStructureOf]
    refine ⟨hmem.1, nat_aPi2_iff.2 hmem.2, fun ⟨hu, hup⟩ ↦ nat_aLE_iff.2 ?_⟩
    exact Finset.le_max' S u (Finset.mem_filter.2 ⟨Finset.mem_range.2 hup, nat_aPi2_iff.1 hu⟩)
  · exact ⟨0, fun _ ⟨h2p, _⟩ ↦ False.elim (h (by simpa [aLT_arithStructureOf, nat_aNum] using h2p))⟩

/-- `ℕ` satisfies Axiom `A18`. -/
theorem nat_models_ax18 : (ℕ : Type) ⊨ ax18 := by
  classical
  rw [realize_ax18]
  intro n
  by_cases h4 : 4 < n
  · let S : Finset ℕ := (Finset.range n).filter (fun p ↦ Nat.Prime p ∧ p * p < n)
    have hS : S.Nonempty :=
      ⟨2, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by decide, by omega⟩⟩
    refine ⟨S.max' hS, fun q _ ↦ ?_⟩
    have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
    rw [Finset.mem_filter, Finset.mem_range] at hmem
    simp only [aLT_arithStructureOf, aMul_arithStructureOf]
    refine ⟨nat_aPi2_iff.2 hmem.2.1, hmem.2.2, fun ⟨hlt, hq⟩ ↦ nat_aLE_iff.2 ?_⟩
    by_contra hlt'
    have hqsq : q * q < n := Nat.lt_of_not_le hlt'
    have hq_lt_n : q < n := by nlinarith [(nat_aPi2_iff.1 hq).two_le]
    have hle := Finset.le_max' S q
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq_lt_n, nat_aPi2_iff.1 hq, hqsq⟩)
    exact Nat.not_lt_of_ge hle hlt
  · exact ⟨0, fun _ h4' ↦ False.elim (h4 (by simpa [aLT_arithStructureOf, nat_aNum] using h4'))⟩

/-- `ℕ` satisfies Axiom `A19`. -/
theorem nat_models_ax19 : (ℕ : Type) ⊨ ax19 := by
  rw [realize_ax19]
  intro r p q ⟨hq17, hrp, hpq⟩
  rw [nat_aConsecPrime_iff] at hrp hpq
  simp only [aLT_arithStructureOf, aMul_arithStructureOf, nat_aNum] at hq17 ⊢
  exact nat_ax19 hq17 hrp.1 hrp.2.1 hpq.2.1 hrp.2.2.1 hpq.2.2.1 hrp.2.2.2 hpq.2.2.2

/-- `ℕ` satisfies Axiom `A20`. -/
theorem nat_models_ax20 : (ℕ : Type) ⊨ ax20 := by
  rw [realize_ax20]
  intro n
  by_cases h1 : 1 < n
  · exact ⟨Nat.minFac n, fun _ ↦
      ⟨nat_aPi2_iff.2 (Nat.minFac_prime (by omega)), nat_aDvd_iff.2 (Nat.minFac_dvd n)⟩⟩
  · exact ⟨0, fun h1' ↦
      False.elim (h1 (by simpa [aLT_arithStructureOf, aOne_arithStructureOf] using h1'))⟩

/-- `ℕ` satisfies Axiom `A21`. -/
theorem nat_models_ax21 : (ℕ : Type) ⊨ ax21 := by
  rw [realize_ax21]
  intro p q
  refine ⟨q * q / p, fun h ↦ ?_⟩
  rw [nat_aConsecPrime_iff] at h
  obtain ⟨hp, hq, hpq, _⟩ := h
  have hndvd : ¬p ∣ q * q := by
    intro hdvd
    have hpq_dvd : p ∣ q := hp.dvd_mul.1 hdvd |>.elim id id
    have heq : p = q := (hq.eq_one_or_self_of_dvd p hpq_dvd).resolve_left hp.ne_one
    omega
  have hmod_pos : 0 < q * q % p := Nat.pos_of_ne_zero (fun hm ↦ hndvd (Nat.dvd_of_mod_eq_zero hm))
  have hmod_lt : q * q % p < p := Nat.mod_lt (q * q) hp.pos
  have hdiv : p * (q * q / p) + q * q % p = q * q := Nat.div_add_mod (q * q) p
  simp only [aLT_arithStructureOf, aMul_arithStructureOf, aAdd_arithStructureOf,
    aOne_arithStructureOf]
  constructor <;> nlinarith

/-- `ℕ` is a model of `Σ` (joint non-vacuity witness for Theorem 4.1). -/
theorem nat_models_theorySigma : (ℕ : Type) ⊨ theorySigma :=
  models_theorySigma_of nat_models_paMinus nat_models_ax16 nat_models_ax17 nat_models_ax18
    nat_models_ax19

/-- `ℕ` is a model of `Σ'` (joint non-vacuity witness for Theorem 4.2). -/
theorem nat_models_theorySigmaPrime : (ℕ : Type) ⊨ theorySigmaPrime :=
  models_theorySigmaPrime_of nat_models_theorySigma nat_models_ax20 nat_models_ax21

/-- Consequently, `ℕ` satisfies both `GSʷ` and `GSˢ`. -/
theorem nat_models_gsStrong : (ℕ : Type) ⊨ gsStrong := by
  have : (ℕ : Type) ⊨ theorySigmaPrime := nat_models_theorySigmaPrime
  exact theorem_4_2.realize_sentence ℕ

end StandardModelNat

section FormalizationNoteCounterexamples

/-- **Formalization Note counterexample (`A17` without `2̄ < p`)**:
Omitting `2̄ < p` from `A17` (as displayed on line 72 of `paper.md`, in contrast with the prose
"any prime > 2" on line 69) is refuted in `ℕ` at `p = 2`. -/
theorem not_nat_models_ax17NoGtTwo : ¬((ℕ : Type) ⊨ ax17NoGtTwo) := by
  rw [realize_ax17NoGtTwo]
  intro h
  obtain ⟨q, hq⟩ := h 2
  have ⟨hq2, hq_pi, _⟩ := hq 0 (nat_aPi2_iff.2 (by decide))
  have h2q : 2 ≤ q := (nat_aPi2_iff.1 hq_pi).two_le
  exact Nat.not_lt_of_ge h2q ((aLT_arithStructureOf _ _).1 hq2)

/-- **Formalization Note counterexample (`A19` with hoisted prenex `∀ u`)**:
Hoisting the universal variable `u` of `σ_u` to the outside of `A19` (line 84 of `paper.md`)
is refuted in `ℕ` at `r = 2, p = 3, q = 19, u = 0`. -/
theorem not_nat_models_ax19LiteralPrenexU : ¬((ℕ : Type) ⊨ ax19LiteralPrenexU) := by
  rw [realize_ax19LiteralPrenexU]
  intro h
  have h19 : aConsecPrimeAt (M := ℕ) 3 19 0 := by
    rw [aConsecPrimeAt_iff]
    simp only [aLT_arithStructureOf]
    refine ⟨nat_aPi2_iff.2 (by decide), nat_aPi2_iff.2 (by decide), by decide, ?_⟩
    rintro ⟨h30, _⟩
    exact False.elim (Nat.not_lt_zero 3 h30)
  have h23 : aConsecPrimeAt (M := ℕ) 2 3 0 := by
    rw [aConsecPrimeAt_iff]
    simp only [aLT_arithStructureOf]
    refine ⟨nat_aPi2_iff.2 (by decide), nat_aPi2_iff.2 (by decide), by decide, ?_⟩
    rintro ⟨h20, _⟩
    exact False.elim (Nat.not_lt_zero 2 h20)
  have hlt := h 2 3 19 0 ⟨by simp [aLT_arithStructureOf], h23, h19⟩
  simp only [aLT_arithStructureOf, aMul_arithStructureOf, nat_aNum] at hlt
  exact (by decide : ¬(19 * 19 < 2 * 3 * 2)) hlt

/-- **Formalization Note counterexample (`GSˢ` with `n ≤ m` instead of `n < m`)**:
In the literal display of `GSˢ` (line 99 of `paper.md`), writing `n ≤ m` instead of `n < m`
contradicts the first conjunct at `m = n` in every model containing a prime (in particular `ℕ`). -/
theorem not_nat_models_gsStrongLiteralLe : ¬((ℕ : Type) ⊨ gsStrongLiteralLe) := by
  rw [realize_gsStrongLiteralLe]
  intro h
  obtain ⟨n, hn⟩ := h 2
  obtain ⟨hgood, hnot⟩ := hn (nat_aPi2_iff.2 (by decide))
  have hw := hnot n (nat_aLE_iff.2 le_rfl)
  rw [aNotPGoodWitness_iff] at hw
  obtain ⟨q, hqm, hqn, h1q, hsmall, hnpi⟩ := hw
  exact hnpi (aIsPGood_iff.1 hgood q ⟨h1q, hqn, hqm, hsmall⟩)

/-- Helper: `286 = 2 · 11 · 13` is `7`-good in `ℕ`. -/
private theorem nat_isPGood_286 : aIsPGood (M := ℕ) 7 286 := by
  rw [aIsPGood_iff]
  intro t ⟨h1t, ht286, htcop, hsmall⟩
  simp only [aLT_arithStructureOf, aOne_arithStructureOf] at h1t ht286
  rw [nat_aCoprime_iff] at htcop
  have hcop2 : Nat.Coprime 2 t := nat_aCoprime_iff.1
    (hsmall 2 ⟨nat_aLE_iff.2 (by omega), nat_aPi2_iff.2 (by decide)⟩)
  have hcop3 : Nat.Coprime 3 t := nat_aCoprime_iff.1
    (hsmall 3 ⟨nat_aLE_iff.2 (by omega), nat_aPi2_iff.2 (by decide)⟩)
  have hcop5 : Nat.Coprime 5 t := nat_aCoprime_iff.1
    (hsmall 5 ⟨nat_aLE_iff.2 (by omega), nat_aPi2_iff.2 (by decide)⟩)
  have hcop7 : Nat.Coprime 7 t := nat_aCoprime_iff.1
    (hsmall 7 ⟨nat_aLE_iff.2 (by omega), nat_aPi2_iff.2 (by decide)⟩)
  by_contra hnt
  have hnt' : ¬Nat.Prime t := fun hp ↦ hnt (nat_aPi2_iff.2 hp)
  have hp_min : Nat.Prime (Nat.minFac t) := Nat.minFac_prime (by omega)
  have hsq : Nat.minFac t ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) hnt'
  have hlt17 : Nat.minFac t < 17 := by nlinarith
  have hcases : Nat.minFac t = 2 ∨ Nat.minFac t = 3 ∨ Nat.minFac t = 5 ∨
      Nat.minFac t = 7 ∨ Nat.minFac t = 11 ∨ Nat.minFac t = 13 :=
    (by decide : ∀ k < 17, Nat.Prime k →
      k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13) (Nat.minFac t) hlt17 hp_min
  have hdvd : Nat.minFac t ∣ t := Nat.minFac_dvd t
  rcases hcases with he | he | he | he | he | he <;> rw [he] at hdvd
  · exact (by decide : ¬2 ∣ 1) (hcop2.symm ▸ Nat.dvd_gcd hdvd dvd_rfl)
  · exact (by decide : ¬3 ∣ 1) (hcop3.symm ▸ Nat.dvd_gcd hdvd dvd_rfl)
  · exact (by decide : ¬5 ∣ 1) (hcop5.symm ▸ Nat.dvd_gcd hdvd dvd_rfl)
  · exact (by decide : ¬7 ∣ 1) (hcop7.symm ▸ Nat.dvd_gcd hdvd dvd_rfl)
  · exact (by decide : ¬11 ∣ 1) (htcop ▸ Nat.dvd_gcd hdvd (by decide : 11 ∣ 286))
  · exact (by decide : ¬13 ∣ 1) (htcop ▸ Nat.dvd_gcd hdvd (by decide : 13 ∣ 286))

/-- **Formalization Note counterexample (`GSˢ` with hoisted prenex `∀ v`)**:
Hoisting `∀ v` outside the `p`-goodness implication in `GSˢ` (lines 96–99 of `paper.md`) forces
`n` to have all totatives prime even at `p = 7` (instantiating `v = 0`), contradicting that `286`
is `7`-good while no `n ≥ 286` can have all totatives prime. -/
theorem not_nat_models_gsStrongLiteralPrenexV : ¬((ℕ : Type) ⊨ gsStrongLiteralPrenexV) := by
  rw [realize_gsStrongLiteralPrenexV]
  intro h
  obtain ⟨n, hn⟩ := h 7
  obtain ⟨hgood, hnot⟩ := hn (nat_aPi2_iff.2 (by decide))
  -- Instantiate v = 0: the hypothesis `0 ≤ 7 ∧ π₂(0) → ϱ(0, t)` is vacuously true!
  have hall_totatives_prime : ∀ t : ℕ, 1 < t → t < n → Nat.Coprime t n → Nat.Prime t := by
    intro t h1t htn hcop
    refine nat_aPi2_iff.1 (hgood t 0 ⟨by simpa only [aLT_arithStructureOf,
      aOne_arithStructureOf] using h1t, (aLT_arithStructureOf _ _).2 htn,
      nat_aCoprime_iff.2 hcop, ?_⟩)
    rintro ⟨_, h0pi⟩
    exact False.elim ((nat_aPi2_iff.1 h0pi).ne_zero rfl)
  -- Since 286 is 7-good, the second conjunct forces 286 ≤ n.
  have hn_ge_286 : 286 ≤ n := by
    by_contra hlt
    have hlt' : aLT (M := ℕ) n 286 := (aLT_arithStructureOf _ _).2 (by omega)
    obtain ⟨q, hqm, hqlt, h1q, hsm, hnpi⟩ := aNotPGoodWitness_iff.1 (hnot 286 hlt')
    exact hnpi (aIsPGood_iff.1 nat_isPGood_286 q ⟨h1q, hqlt, hqm, hsm⟩)
  -- Every prime s with s * s < n must divide n (else s * s is a composite totative < n).
  have hsq_dvd : ∀ s : ℕ, Nat.Prime s → s * s < n → s ∣ n := by
    intro s hs hsq
    by_contra hndvd
    have hcop : Nat.Coprime (s * s) n :=
      Nat.Coprime.mul_left (hs.coprime_iff_not_dvd.2 hndvd) (hs.coprime_iff_not_dvd.2 hndvd)
    have hprime_sq : Nat.Prime (s * s) :=
      hall_totatives_prime (s * s) (by nlinarith [hs.two_le]) hsq hcop
    have h1 : s = 1 := (Nat.prime_mul_iff.1 hprime_sq).elim (fun hx ↦ hx.2) (fun hx ↦ hx.2)
    exact hs.ne_one h1
  -- Since 2, 3, 5, 7, 11, 13 all satisfy s² < 286 ≤ n, their product 30030 divides n.
  have hd2 : 2 ∣ n := hsq_dvd 2 (by decide) (by omega)
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by decide) hn_ge_286
  have hn_ge_30030 : 30030 ≤ n := by
    have hd3 : 3 ∣ n := hsq_dvd 3 (by decide) (by omega)
    have hd5 : 5 ∣ n := hsq_dvd 5 (by decide) (by omega)
    have hd7 : 7 ∣ n := hsq_dvd 7 (by decide) (by omega)
    have hd11 : 11 ∣ n := hsq_dvd 11 (by decide) (by omega)
    have hd13 : 13 ∣ n := hsq_dvd 13 (by decide) (by omega)
    have h6 : 6 ∣ n := (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd2 hd3
    have h30 : 30 ∣ n := (by norm_num : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 hd5
    have h210 : 210 ∣ n := (by norm_num : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 hd7
    have h2310 : 2310 ∣ n := (by norm_num : Nat.Coprime 210 11).mul_dvd_of_dvd_of_dvd h210 hd11
    have h30030 : 30030 ∣ n :=
      (by norm_num : Nat.Coprime 2310 13).mul_dvd_of_dvd_of_dvd h2310 hd13
    exact Nat.le_of_dvd hn_pos h30030
  -- Take the largest prime p with p² < n, its predecessor r, and its successor q.
  obtain ⟨p, hp_spec⟩ := realize_ax18.1 nat_models_ax18 n
  have h4n : aLT (M := ℕ) (aNum 4) n := by
    simp only [aLT_arithStructureOf, nat_aNum]; linarith
  obtain ⟨hp_pi, hp2_lt, hp_max⟩ := hp_spec 0 h4n
  simp only [aLT_arithStructureOf, aMul_arithStructureOf] at hp2_lt
  have hpP : Nat.Prime p := nat_aPi2_iff.1 hp_pi
  have hp_ge_17 : 17 ≤ p := by
    by_contra hlt
    have h17_le : n ≤ 17 * 17 := by
      simpa only [aMul_arithStructureOf] using nat_aLE_iff.1 ((hp_spec 17 h4n).2.2
        ⟨(aLT_arithStructureOf _ _).2 (by linarith), nat_aPi2_iff.2 (by decide)⟩)
    linarith
  obtain ⟨q, hq_spec⟩ := realize_ax16.1 nat_models_ax16 p
  have hq0 := hq_spec 0 hp_pi
  have hqP : Nat.Prime q := nat_aPi2_iff.1 hq0.2.1
  have hpq : p < q := (aLT_arithStructureOf _ _).1 hq0.1
  have hmid2 : ∀ u, p < u → Nat.Prime u → q ≤ u := fun u hu hup ↦
    nat_aLE_iff.1 ((hq_spec u hp_pi).2.2 ⟨nat_aPi2_iff.2 hup, (aLT_arithStructureOf _ _).2 hu⟩)
  obtain ⟨r, hr_spec⟩ := realize_ax17.1 nat_models_ax17 p
  have h2p : aLT (M := ℕ) (aNum 2) p := by
    simp only [aLT_arithStructureOf, nat_aNum]; linarith
  have hr0 := hr_spec 0 ⟨h2p, hp_pi⟩
  have hrP : Nat.Prime r := nat_aPi2_iff.1 hr0.2.1
  have hrp : r < p := (aLT_arithStructureOf _ _).1 hr0.1
  have hmid1 : ∀ u, r < u → Nat.Prime u → p ≤ u := by
    intro u hru hup
    by_contra hlt
    have hup' : u < p := Nat.lt_of_not_le hlt
    have hur : u ≤ r := nat_aLE_iff.1 ((hr_spec u ⟨h2p, hp_pi⟩).2.2
      ⟨nat_aPi2_iff.2 hup, (aLT_arithStructureOf _ _).2 hup'⟩)
    linarith
  have hr_gt_2 : 2 < r := by
    by_contra hle
    have h13_le : 13 ≤ r := nat_aLE_iff.1 ((hr_spec 13 ⟨h2p, hp_pi⟩).2.2
      ⟨nat_aPi2_iff.2 (by decide), (aLT_arithStructureOf _ _).2 (by linarith)⟩)
    linarith
  -- 2, r, p are pairwise distinct primes dividing n, so 2 * p * r ≤ n ≤ q * q, contradicting A19.
  have hdp : p ∣ n := hsq_dvd p hpP hp2_lt
  have hdr : r ∣ n := hsq_dvd r hrP (by nlinarith)
  have h2p_cop : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 fun h ↦ by
    have := (hpP.eq_one_or_self_of_dvd 2 h).resolve_left (by decide); linarith
  have h2r_cop : Nat.Coprime 2 r := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 fun h ↦ by
    have := (hrP.eq_one_or_self_of_dvd 2 h).resolve_left (by decide); linarith
  have hpr_cop : Nat.Coprime p r := hpP.coprime_iff_not_dvd.2 fun h ↦ by
    have := (hrP.eq_one_or_self_of_dvd p h).resolve_left hpP.ne_one; linarith
  have h2pr_dvd : 2 * p * r ∣ n := by
    have h2p_dvd : 2 * p ∣ n := h2p_cop.mul_dvd_of_dvd_of_dvd hd2 hdp
    exact (Nat.Coprime.mul_left h2r_cop hpr_cop).mul_dvd_of_dvd_of_dvd h2p_dvd hdr
  have h2pr_le : 2 * p * r ≤ n := Nat.le_of_dvd hn_pos h2pr_dvd
  have hn_le_q2 : n ≤ q * q := by
    simpa only [aMul_arithStructureOf] using nat_aLE_iff.1 ((hp_spec q h4n).2.2
      ⟨(aLT_arithStructureOf _ _).2 hpq, nat_aPi2_iff.2 hqP⟩)
  have hlt := nat_ax19 (by linarith : 17 < q) hrP hpP hqP hrp hpq hmid1 hmid2
  linarith

end FormalizationNoteCounterexamples

end Papers.arxiv_2506_08256
