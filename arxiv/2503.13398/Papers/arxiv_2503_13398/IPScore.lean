module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.IPGraph

/-!
# Target Logarithm Identities and Upper-Bound Inequalities (Section 2)

Formalizes the exact base-2 logarithm expansion of the Section 2 threshold `ipReductionTarget`
and the two sharp logarithmic inequalities (`step1_logb_ineq` and `step2_logb_ineq`) used in the
NP-hardness proof (`thm:ip`, Claim at `main.tex:292-398`) of De
Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is
Interesting is Hard").

## Main declarations

- `Papers.arxiv_2503_13398.logb_ipReductionTarget`
- `Papers.arxiv_2503_13398.step1_logb_ineq`
- `Papers.arxiv_2503_13398.step2_logb_ineq`

## Source correspondence

- `main.tex` (`\label{thm:ip}`, lines 292–398):
  `logb_ipReductionTarget`, `step1_logb_ineq`, `step2_logb_ineq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-- Exact base-2 logarithm of `ipReductionTarget Φ`. -/
theorem logb_ipReductionTarget (Φ : ThreeSATInstance) :
    Real.logb 2 (ipReductionTarget Φ : ℝ) =
      (Φ.clauses.length : ℝ) *
        (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
          Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ)) +
        ((Φ.clauses.length * Φ.clauses.length : ℕ) : ℝ) * (87 * Real.logb 2 7) := by
  rw [ipReductionTarget_def, Nat.cast_mul, Real.logb_mul (by positivity) (by positivity),
    Nat.cast_pow, Nat.cast_pow, Real.logb_pow, Real.logb_pow]
  have h1 : Real.logb 2 ((2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3 : ℕ) : ℝ) =
      5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
        Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow]
    norm_num
  have h2 : Real.logb 2 ((7 ^ 87 : ℕ) : ℝ) = 87 * Real.logb 2 7 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  rw [h1, h2]

/-- Step 1 upper-bound inequality showing that missing any `6`-th-position type-$\mathrm{T}$ arc
strictly drops the maximum achievable interestingness score below $\log_2 t$. -/
theorem step1_logb_ineq {m : ℕ} (hm : 1 ≤ m) :
    (3 * (m : ℝ) - 1) * (29 * (m : ℝ)) * Real.logb 2 7 +
        (29 * (m : ℝ)) * Real.logb 2 6 +
        (m : ℝ) * Real.logb 2 ((2 ^ 14 * 3 ^ 15 * 5 ^ 4 : ℕ) : ℝ) <
      (m : ℝ) *
        (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
          Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ)) +
        ((m * m : ℕ) : ℝ) * (87 * Real.logb 2 7) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_nat :
      6 ^ 29 * (2 ^ 14 * 3 ^ 15 * 5 ^ 4) <
        7 ^ 29 * (2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3) := by
    norm_num [Nat.factorial]
  have hlog_lt :
      29 * Real.logb 2 6 + Real.logb 2 ((2 ^ 14 * 3 ^ 15 * 5 ^ 4 : ℕ) : ℝ) <
        29 * Real.logb 2 7 +
          (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
            Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ)) := by
    have hlhs :
        29 * Real.logb 2 6 + Real.logb 2 ((2 ^ 14 * 3 ^ 15 * 5 ^ 4 : ℕ) : ℝ) =
          Real.logb 2 ((6 ^ 29 * (2 ^ 14 * 3 ^ 15 * 5 ^ 4) : ℕ) : ℝ) := by
      rw [Nat.cast_mul (6 ^ 29), Nat.cast_pow,
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      norm_num
    have hrhs :
        29 * Real.logb 2 7 +
          (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
            Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ)) =
          Real.logb 2
            ((7 ^ 29 * (2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3) : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow]
      norm_num
    rw [hlhs, hrhs]
    exact Real.logb_lt_logb (by norm_num) (by positivity) (Nat.cast_lt.mpr hpow_nat)
  have hmul := mul_lt_mul_of_pos_left hlog_lt hm_pos
  rw [Nat.cast_mul m m]
  linarith

/-- Step 2 upper-bound inequality showing that missing a `4`-edge path for any clause strictly
drops the maximum achievable score below $\log_2 t$. -/
theorem step2_logb_ineq (m : ℕ) :
    (3 * (m : ℝ)) * (29 * (m : ℝ)) * Real.logb 2 7 +
        (3 * (m : ℝ)) * Real.logb 2 6 +
        (4 * (m : ℝ) - 1) * Real.logb 2 5 +
        (4 * (m : ℝ) + 1) * Real.logb 2 4 +
        (6 * (m : ℝ)) * Real.logb 2 3 +
        (9 * (m : ℝ)) * Real.logb 2 2 <
      (m : ℝ) *
        (5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
          Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ)) +
        ((m * m : ℕ) : ℝ) * (87 * Real.logb 2 7) := by
  have hid :
      5 * Real.logb 2 2 + 2 * Real.logb 2 3 +
        Real.logb 2 (Nat.factorial 5 : ℝ) + 3 * Real.logb 2 (Nat.factorial 6 : ℝ) =
      3 * Real.logb 2 6 + 4 * Real.logb 2 5 + 4 * Real.logb 2 4 +
        6 * Real.logb 2 3 + 9 * Real.logb 2 2 := by
    have hl :
        Real.logb 2 ((2 ^ 5 * 3 ^ 2 * Nat.factorial 5 * (Nat.factorial 6) ^ 3 : ℕ) : ℝ) =
          Real.logb 2 ((6 ^ 3 * 5 ^ 4 * 4 ^ 4 * 3 ^ 6 * 2 ^ 9 : ℕ) : ℝ) := by
      congr 1
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hl
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow] at hl
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow] at hl
    norm_num at hl ⊢
    linarith
  have h45 : Real.logb 2 4 < Real.logb 2 5 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [hid, Nat.cast_mul m m]
  linarith

end Papers.arxiv_2503_13398
