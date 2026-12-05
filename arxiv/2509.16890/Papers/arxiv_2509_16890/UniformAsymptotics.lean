module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_16890.ModularMainTerm

import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Uniform Asymptotics for Counting `2 × 2` Integer Matrices with Fixed Determinant

This module formalizes the uniform asymptotic formula of Dhanda, Haynes, and Prasala
(`arXiv:2509.16890`, Theorem 1), together with the corollary recovering Afifurrahman's uniform
asymptotic estimate for the number `detSupCount 2 (n : ℤ) X` of `2 × 2` integer matrices with
determinant `n > 0` and elementwise supremum norm at most `X ≥ 1`.

## Main declarations

* `exists_pos_abs_detSupCount_two_sub_le`, `detSupCount_two_isBigO`: uniform asymptotic formula
  `detSupCount 2 (n : ℤ) X = 96 * σ_{-1}(n) / π ^ 2 * X ^ 2 + O_ε(σ_0(n) * X * log X + n * X ^ ε)`
  in both explicit uniform and `Asymptotics.IsBigO` (`=O[⊤]`) forms.
* `exists_pos_abs_detSupCount_two_sub_le_afifurrahman`,
  `detSupCount_two_isBigO_afifurrahman`: deduction under standard Lean axioms of Afifurrahman's
  uniform estimate
  `detSupCount 2 (n : ℤ) X = 96 * σ_{-1}(n) / π ^ 2 * X ^ 2 + O_δ(X ^ δ * max (X ^ (5/3)) n)`
  for all `δ > 0`, `n > 0`, and `X ≥ 1`.

## Source correspondence

* `DetsV1.5.tex`:
  * `\label{thm.Main0}` (lines 97–102 and 189–203):
    `exists_pos_abs_detSupCount_two_sub_le`, `detSupCount_two_isBigO`.
  * `\label{thm.Afif}` (lines 88–93):
    `exists_pos_abs_detSupCount_two_sub_le_afifurrahman`,
    `detSupCount_two_isBigO_afifurrahman`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

/-! ### Uniform asymptotic formula for `S_{2, ‖·‖_∞}(n, X)` (Theorem 1) -/

section MainAsymptotic

private lemma sigma_zero_mul_le_log_add_rpow {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    {X : ℝ} (hX : 1 ≤ X) :
    (ArithmeticFunction.sigma 0 n : ℝ) * X ≤
      (1 / Real.log 2) * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) +
        2 * ((n : ℝ) * X ^ ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsig_nn : (0 : ℝ) ≤ (ArithmeticFunction.sigma 0 n : ℝ) := Nat.cast_nonneg _
  have hX_pos : 0 < X := by linarith
  by_cases hX2 : 2 ≤ X
  · have hlog_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log X := by
      rw [one_div_mul_eq_div, one_le_div hlog2_pos]
      exact hlog_ge
    have h2 : (ArithmeticFunction.sigma 0 n : ℝ) * X ≤
        (1 / Real.log 2) * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) := by
      calc (ArithmeticFunction.sigma 0 n : ℝ) * X
          = ((ArithmeticFunction.sigma 0 n : ℝ) * X) * 1 := by ring
        _ ≤ ((ArithmeticFunction.sigma 0 n : ℝ) * X) * ((1 / Real.log 2) * Real.log X) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / Real.log 2) * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) := by ring
    linarith [show (0 : ℝ) ≤ 2 * ((n : ℝ) * X ^ ε) by positivity]
  · push Not at hX2
    have hsig_le_n : (ArithmeticFunction.sigma 0 n : ℝ) ≤ (n : ℝ) := by
      rw [ArithmeticFunction.sigma_zero_apply]
      exact_mod_cast Nat.card_divisors_le_self n
    have hone_le_Xeps : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 : (ArithmeticFunction.sigma 0 n : ℝ) * X ≤ 2 * ((n : ℝ) * X ^ ε) := by
      nlinarith
    linarith [show (0 : ℝ) ≤ (1 / Real.log 2) *
      ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) by positivity]

/-- **Theorem 1**: For every `ε > 0`, there exists `C > 0` such that for all
positive integers `n > 0` and real bounds `X ≥ 1`, the discrepancy
`|(detSupCount 2 (n : ℤ) X : ℝ) - 96 * σ_{-1}(n) / π ^ 2 * X ^ 2|` is bounded by
`C * (σ_0(n) * X * log X + n * X ^ ε)`. -/
theorem exists_pos_abs_detSupCount_two_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ}, 1 ≤ X →
      |(detSupCount 2 (n : ℤ) X : ℝ) -
          96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2| ≤
        C * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) := by
  obtain ⟨C_leq, hC_leq_pos, hC_leq⟩ := exists_pos_abs_detLeqCount_sub_le hε
  set K₀ : ℝ := 2 * C_leq + 12 + 192 / Real.pi ^ 2
  have hK₀_pos : 0 < K₀ := by positivity
  set C : ℝ := 2 * C_leq + K₀ * (1 / Real.log 2 + 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, fun {n} hn {X} hX ↦ ?_⟩
  have hX_nn : 0 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  set N : ℕ := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_le_X : (N : ℝ) ≤ X := Nat.floor_le hX_nn
  have hX_lt_N1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  rw [detSupCount_eq_natFloor hX_nn, cast_detSupCount_two_nat_eq (n : ℤ) N]
  have hleq := hC_leq hn hN1
  have heq : 0 ≤ (detEqCount (n : ℤ) N : ℝ) ∧
      (detEqCount (n : ℤ) N : ℝ) ≤ 12 * (ArithmeticFunction.sigma 0 n : ℝ) * (N : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast detEqCount_le hn hN1
  have hinterp : |96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
      96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2| ≤
      (192 / Real.pi ^ 2) * (ArithmeticFunction.sigma 0 n : ℝ) * X := by
    have hrec_le : Nat.reciprocalDivisorSum n ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
      rw [ArithmeticFunction.sigma_zero_apply]
      exact reciprocalDivisorSum_le_card_divisors n
    have hrec_nn : 0 ≤ Nat.reciprocalDivisorSum n := Nat.reciprocalDivisorSum_nonneg n
    have hfact : 96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2 =
        -(96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * ((X - (N : ℝ)) * (X + (N : ℝ)))) := by
      ring
    rw [hfact, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    calc 96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * ((X - (N : ℝ)) * (X + (N : ℝ)))
        ≤ 96 * (ArithmeticFunction.sigma 0 n : ℝ) / Real.pi ^ 2 * (1 * (2 * X)) := by
          have h1 : 96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 ≤
              96 * (ArithmeticFunction.sigma 0 n : ℝ) / Real.pi ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h2 : (X - (N : ℝ)) * (X + (N : ℝ)) ≤ 1 * (2 * X) := by nlinarith
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (192 / Real.pi ^ 2) * (ArithmeticFunction.sigma 0 n : ℝ) * X := by ring
  have hsplit : 2 * (detLeqCount (n : ℤ) N : ℝ) - (detEqCount (n : ℤ) N : ℝ) -
      96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2 =
      2 * ((detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2) +
      (-(detEqCount (n : ℤ) N : ℝ)) +
      (96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2) := by ring
  rw [hsplit]
  have htri : |2 * ((detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2) +
      (-(detEqCount (n : ℤ) N : ℝ)) +
      (96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2)| ≤
      2 * |(detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2| +
      (detEqCount (n : ℤ) N : ℝ) +
      |96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2| := by
    have h1 := abs_add_le
      (2 * ((detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2) +
        (-(detEqCount (n : ℤ) N : ℝ)))
      (96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2)
    have h2 := abs_add_le
      (2 * ((detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2))
      (-(detEqCount (n : ℤ) N : ℝ))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg, abs_of_nonneg heq.1] at h2
    linarith
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log X := Real.log_le_log hN_pos hN_le_X
  have hNeps_le : (N : ℝ) ^ ε ≤ X ^ ε := Real.rpow_le_rpow hN_pos.le hN_le_X hε.le
  have hsig_N_le : (ArithmeticFunction.sigma 0 n : ℝ) * (N : ℝ) ≤
      (ArithmeticFunction.sigma 0 n : ℝ) * X :=
    mul_le_mul_of_nonneg_left hN_le_X (Nat.cast_nonneg _)
  have hsig_log_N : (ArithmeticFunction.sigma 0 n : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤
      (ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X :=
    mul_le_mul hsig_N_le hlogN_le (Real.log_nonneg hN_one) (by positivity)
  have hsig_X := sigma_zero_mul_le_log_add_rpow hε hn hX
  have hsum_bound :
      2 * |(detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2| +
      (detEqCount (n : ℤ) N : ℝ) +
      |96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2| ≤
      2 * C_leq * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) +
        K₀ * ((ArithmeticFunction.sigma 0 n : ℝ) * X) := by
    have h1 : 2 * |(detLeqCount (n : ℤ) N : ℝ) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2| ≤
        2 * C_leq * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) +
        2 * C_leq * ((ArithmeticFunction.sigma 0 n : ℝ) * X) := by
      have hexpand : (ArithmeticFunction.sigma 0 n : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) =
          (ArithmeticFunction.sigma 0 n : ℝ) * (N : ℝ) +
            (ArithmeticFunction.sigma 0 n : ℝ) * (N : ℝ) * Real.log (N : ℝ) := by ring
      nlinarith [mul_le_mul_of_nonneg_left hNeps_le (Nat.cast_nonneg n)]
    have h2 : (detEqCount (n : ℤ) N : ℝ) ≤ 12 * ((ArithmeticFunction.sigma 0 n : ℝ) * X) := by
      linarith
    have h3 : |96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (N : ℝ) ^ 2 -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2| ≤
        (192 / Real.pi ^ 2) * ((ArithmeticFunction.sigma 0 n : ℝ) * X) := by
      linarith
    dsimp [K₀]
    linarith
  have hfinal :
      2 * C_leq * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) +
        K₀ * ((ArithmeticFunction.sigma 0 n : ℝ) * X) ≤
      C * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) := by
    have hK₀_step : K₀ * ((ArithmeticFunction.sigma 0 n : ℝ) * X) ≤
        K₀ * (1 / Real.log 2 + 2) *
          ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) := by
      have hlog_nn : 0 ≤ (ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X := by
        have := Real.log_nonneg hX
        positivity
      have hrpow_nn : 0 ≤ (n : ℝ) * X ^ ε := by positivity
      have hexpand_rhs : (1 / Real.log 2 + 2) *
          ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) =
          (1 / Real.log 2) * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) +
            2 * ((n : ℝ) * X ^ ε) +
            ((1 / Real.log 2) * ((n : ℝ) * X ^ ε) +
              2 * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X)) := by
        ring
      have hrem_nn : 0 ≤ (1 / Real.log 2) * ((n : ℝ) * X ^ ε) +
          2 * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) := by
        positivity
      calc K₀ * ((ArithmeticFunction.sigma 0 n : ℝ) * X)
          ≤ K₀ * ((1 / Real.log 2) * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X) +
              2 * ((n : ℝ) * X ^ ε)) :=
            mul_le_mul_of_nonneg_left hsig_X hK₀_pos.le
        _ ≤ K₀ * ((1 / Real.log 2 + 2) *
              ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε)) := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀_pos.le
            linarith
        _ = K₀ * (1 / Real.log 2 + 2) *
              ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) := by ring
    dsimp [C]
    linarith
  exact htri.trans (hsum_bound.trans hfinal)

/-- Asymptotic `Asymptotics.IsBigO` formulation of Theorem 1: for every
`ε > 0`, the error term `(detSupCount 2 n X : ℝ) - 96 * σ_{-1}(n) / π ^ 2 * X ^ 2` is
`O_ε(σ_0(n) * X * log X + n * X ^ ε)` uniformly over `0 < n` and `1 ≤ X`. -/
theorem detSupCount_two_isBigO {ε : ℝ} (hε : 0 < ε) :
    (fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 1 ≤ p.2} ↦
      (detSupCount 2 (p.1.1 : ℤ) p.1.2 : ℝ) -
        96 * Nat.reciprocalDivisorSum p.1.1 / Real.pi ^ 2 * p.1.2 ^ 2) =O[⊤]
    (fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 1 ≤ p.2} ↦
      (ArithmeticFunction.sigma 0 p.1.1 : ℝ) * p.1.2 * Real.log p.1.2 +
        (p.1.1 : ℝ) * p.1.2 ^ ε) := by
  obtain ⟨C, _, hC⟩ := exists_pos_abs_detSupCount_two_sub_le hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hp_nn : 0 ≤ p.1.2 := by linarith [p.2.2]
  have hrhs_nn : 0 ≤ (ArithmeticFunction.sigma 0 p.1.1 : ℝ) * p.1.2 * Real.log p.1.2 +
      (p.1.1 : ℝ) * p.1.2 ^ ε := by
    have hlog := Real.log_nonneg p.2.2
    exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp_nn) hlog)
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hp_nn _))
  rw [abs_of_nonneg hrhs_nn]
  exact hC p.2.1 p.2.2

end MainAsymptotic

/-! ### Afifurrahman's uniform asymptotic theorem -/

section AfifurrahmanCorollary

/-- **Afifurrahman's Theorem**: derived under standard Lean axioms from
`exists_pos_abs_detSupCount_two_sub_le`. For every `δ > 0`, there exists `C > 0` such that for
all `n > 0` and `X ≥ 1`, the discrepancy
`|(detSupCount 2 (n : ℤ) X : ℝ) - 96 * σ_{-1}(n) / π ^ 2 * X ^ 2|` is bounded by
`C * (X ^ δ * max (X ^ (5 / 3)) n)`. -/
theorem exists_pos_abs_detSupCount_two_sub_le_afifurrahman {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ}, 1 ≤ X →
      |(detSupCount 2 (n : ℤ) X : ℝ) -
          96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2| ≤
        C * (X ^ δ * max (X ^ ((5 : ℝ) / 3)) (n : ℝ)) := by
  set ε : ℝ := min (δ / 2) (1 / 3)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_le_half_δ : ε ≤ δ / 2 := min_le_left _ _
  have hε_le_third : ε ≤ 1 / 3 := min_le_right _ _
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_abs_detSupCount_two_sub_le hε_pos
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε_pos
  set C : ℝ := C₀ * (C_div * (4 / δ) + 1)
  refine ⟨C, by positivity, fun {n} hn {X} hX ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set M : ℝ := max (X ^ ((5 : ℝ) / 3)) (n : ℝ)
  have hX53_le_M : X ^ ((5 : ℝ) / 3) ≤ M := le_max_left _ _
  have hn_le_M : (n : ℝ) ≤ M := le_max_right _ _
  have hM_one : 1 ≤ M := hn_one.trans hn_le_M
  have hM_pos : 0 < M := by linarith
  have hterm2 : (n : ℝ) * X ^ ε ≤ X ^ δ * M := by
    have hXeps_le : X ^ ε ≤ X ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    calc (n : ℝ) * X ^ ε ≤ M * X ^ δ :=
          mul_le_mul hn_le_M hXeps_le (by positivity) hM_pos.le
      _ = X ^ δ * M := by ring
  have hterm1 : (ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X ≤
      C_div * (4 / δ) * (X ^ δ * M) := by
    have hsig_le : (ArithmeticFunction.sigma 0 n : ℝ) ≤ C_div * M ^ ((1 : ℝ) / 3) := by
      rw [ArithmeticFunction.sigma_zero_apply]
      calc (n.divisors.card : ℝ)
          ≤ C_div * (n : ℝ) ^ ε := hC_div n
        _ ≤ C_div * M ^ ε :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_M hε_pos.le) hC_div_pos.le
        _ ≤ C_div * M ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hM_one hε_le_third) hC_div_pos.le
    have hlog_le : Real.log X ≤ (4 / δ) * X ^ (δ / 2) := by
      have h1 : Real.log (X ^ (δ / 2)) ≤ X ^ (δ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hX_pos] at h1
      have h2 : (δ / 2) * Real.log X ≤ X ^ (δ / 2) := by linarith
      have h3 : Real.log X ≤ X ^ (δ / 2) / (δ / 2) := (le_div_iff₀' (half_pos hδ)).mpr h2
      have hdiv_eq : X ^ (δ / 2) / (δ / 2) = (2 / δ) * X ^ (δ / 2) := by
        field_simp [hδ.ne']
      rw [hdiv_eq] at h3
      have h2le4 : (2 / δ) * X ^ (δ / 2) ≤ (4 / δ) * X ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) (by positivity)
      exact h3.trans h2le4
    have hX_M13 : X * M ^ ((1 : ℝ) / 3) ≤ M := by
      have hX32_le_M : X ^ ((3 : ℝ) / 2) ≤ M :=
        (Real.rpow_le_rpow_of_exponent_le hX (by norm_num)).trans hX53_le_M
      have hX_le_M23 : X ≤ M ^ ((2 : ℝ) / 3) := by
        have hpow := Real.rpow_le_rpow (by positivity) hX32_le_M (by norm_num : (0 : ℝ) ≤ 2 / 3)
        rw [← Real.rpow_mul hX_pos.le] at hpow
        have hexp : ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 := by norm_num
        rw [hexp, Real.rpow_one] at hpow
        exact hpow
      calc X * M ^ ((1 : ℝ) / 3)
          ≤ M ^ ((2 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hX_le_M23 (by positivity)
        _ = M ^ ((2 : ℝ) / 3 + (1 : ℝ) / 3) := (Real.rpow_add hM_pos _ _).symm
        _ = M := by norm_num
    have hXhalf_le : X ^ (δ / 2) ≤ X ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    calc (ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X
        ≤ (C_div * M ^ ((1 : ℝ) / 3)) * X * ((4 / δ) * X ^ (δ / 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsig_le hX_pos.le)
            hlog_le (Real.log_nonneg hX) (by positivity)
      _ = C_div * (4 / δ) * (X ^ (δ / 2) * (X * M ^ ((1 : ℝ) / 3))) := by ring
      _ ≤ C_div * (4 / δ) * (X ^ δ * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hXhalf_le hX_M13 (by positivity) (by positivity))
            (by positivity)
  calc |(detSupCount 2 (n : ℤ) X : ℝ) -
        96 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * X ^ 2|
      ≤ C₀ * ((ArithmeticFunction.sigma 0 n : ℝ) * X * Real.log X + (n : ℝ) * X ^ ε) :=
        hC₀ hn hX
    _ ≤ C₀ * (C_div * (4 / δ) * (X ^ δ * M) + X ^ δ * M) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₀_pos.le
    _ = C * (X ^ δ * M) := by dsimp [C]; ring

/-- Asymptotic `Asymptotics.IsBigO` formulation of Afifurrahman's Theorem:
for every `δ > 0`, the error term `(detSupCount 2 n X : ℝ) - 96 * σ_{-1}(n) / π ^ 2 * X ^ 2` is
`O_δ(X ^ δ * max (X ^ (5 / 3)) n)` uniformly over `0 < n` and `1 ≤ X`. -/
theorem detSupCount_two_isBigO_afifurrahman {δ : ℝ} (hδ : 0 < δ) :
    (fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 1 ≤ p.2} ↦
      (detSupCount 2 (p.1.1 : ℤ) p.1.2 : ℝ) -
        96 * Nat.reciprocalDivisorSum p.1.1 / Real.pi ^ 2 * p.1.2 ^ 2) =O[⊤]
    (fun p : {p : ℕ × ℝ // 0 < p.1 ∧ 1 ≤ p.2} ↦
      p.1.2 ^ δ * max (p.1.2 ^ ((5 : ℝ) / 3)) (p.1.1 : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_pos_abs_detSupCount_two_sub_le_afifurrahman hδ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hrhs_nn : 0 ≤ p.1.2 ^ δ * max (p.1.2 ^ ((5 : ℝ) / 3)) (p.1.1 : ℝ) := by
    have h1 : 0 ≤ p.1.2 := (zero_le_one : (0 : ℝ) ≤ 1).trans p.2.2
    have h2 : 0 ≤ max (p.1.2 ^ ((5 : ℝ) / 3)) (p.1.1 : ℝ) :=
      le_max_of_le_right (Nat.cast_nonneg p.1.1)
    positivity
  rw [abs_of_nonneg hrhs_nn]
  exact hC p.2.1 p.2.2

end AfifurrahmanCorollary

end Papers.arxiv_2509_16890
