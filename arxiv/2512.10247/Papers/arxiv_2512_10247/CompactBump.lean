module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2512_10247.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Compactly Supported Bump Functions and Exact Filtering (`arXiv:2512.10247`, Section 4.2)

This module formalizes Section 4.2 ("Exact filters") of Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`):

## Formalization notes on `lem:compact_bump`

In `main.tex` (line 489), the sequence in Lemma `lem:compact_bump` (citing Bachmann–Michalakis–
Nachtergaele–Sims 2012, Lemma 2.3) is printed with `a_n = a_1 / (n ln n)` for `n ≥ 2` and
parameter range `Δ ≥ 0`. Because `∑_{n ≥ 2} 1 / (n ln n)` diverges, no `a_1 : ℝ` makes
`∑_{n ≥ 1} a_n = Δ / 2` for `Δ > 0` (`not_exists_literal_compactBump_a1`), and `Δ = 0` yields a
constant non-integrable function (`not_exists_compactBump_zero`). Restoring the square in
`a_n = a_1 / (n (ln n)^2)` (from BMNS 2012 Lemma 2.3) and `Δ > 0` recovers the exact statement,
normalization, decay bound, and compact Fourier support `[-Δ, Δ]` unconditionally under standard
Lean axioms.

## Main definitions

* `compactBumpSeq`: the convergent sequence `a_n` (`a_0 = a_1`, `a_{k+1} = a_1 / ((k+2) ln(k+2)^2)`)
  summing to `Δ / 2`.
* `compactBumpProd`, `compactBumpConst`, `compactBump`, `compactBumpC`: the infinite-product
  compactly supported frequency bump filter `f_Δ(t) = c_Δ ∏_{n=1}^∞ (sin(a_n t) / (a_n t))^2`.

## Main results

* `not_summable_inv_mul_log`, `not_exists_literal_compactBump_a1`, `not_exists_compactBump_zero`:
  counterexamples documenting the `main.tex:489` transcription discrepancy.
* `compact_bump_properties`: repaired Lemma `lem:compact_bump` (normalization, nonnegativity,
  subexponential decay bound for `t ≥ exp(1 / √2) / Δ`, vanishing Fourier transform on `|ν| ≥ Δ`,
  and `f̂_Δ(0) = 1`).
* `compactBump_lipschitz`, `tail_integral_compactBump_le`: Lipschitz and tail integral bounds used
  in Appendix A (`lem:implement_Af`).
* `exactly_block_diagonal_compactBump`: Lemma "Exactly block-diagonal" (Section 4.2,
  lines 504–517).
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator
open Matrix MeasureTheory

section LiteralCounterexamples

/-- Divergence of the Bertrand series `∑_{n ≥ 2} 1 / (n ln n)`, proved via the elementary
telescoping lower bound `1 / (k ln k) ≥ ln(ln(k+1)) - ln(ln k)`. -/
theorem not_summable_inv_mul_log :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ))) := by
  intro hsum
  have hstep : ∀ n : ℕ,
      Real.log (Real.log ((n + 3 : ℕ) : ℝ)) - Real.log (Real.log ((n + 2 : ℕ) : ℝ)) ≤
        (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ)) := by
    intro n
    have hk_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hk_gt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hlogk_pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos hk_gt1
    have hk1_gt1 : (1 : ℝ) < ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 3)
    have hlogk1_pos : 0 < Real.log ((n + 3 : ℕ) : ℝ) := Real.log_pos hk1_gt1
    have h1 : Real.log (Real.log ((n + 3 : ℕ) : ℝ)) - Real.log (Real.log ((n + 2 : ℕ) : ℝ)) =
        Real.log (Real.log ((n + 3 : ℕ) : ℝ) / Real.log ((n + 2 : ℕ) : ℝ)) :=
      (Real.log_div hlogk1_pos.ne' hlogk_pos.ne').symm
    have h2 : Real.log (Real.log ((n + 3 : ℕ) : ℝ) / Real.log ((n + 2 : ℕ) : ℝ)) ≤
        Real.log ((n + 3 : ℕ) : ℝ) / Real.log ((n + 2 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlogk1_pos hlogk_pos)
    have h3 : Real.log ((n + 3 : ℕ) : ℝ) / Real.log ((n + 2 : ℕ) : ℝ) - 1 =
        Real.log (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) / Real.log ((n + 2 : ℕ) : ℝ) := by
      rw [Real.log_div (by positivity) hk_pos.ne']
      field_simp [hlogk_pos.ne']
    have h4 : Real.log (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
        ((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h5 : ((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = 1 / ((n + 2 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk_pos.ne']
      ring
    calc
      Real.log (Real.log ((n + 3 : ℕ) : ℝ)) - Real.log (Real.log ((n + 2 : ℕ) : ℝ))
        ≤ Real.log (((n + 3 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) / Real.log ((n + 2 : ℕ) : ℝ) := by
          rw [h1, ← h3]; exact h2
      _ ≤ (1 / ((n + 2 : ℕ) : ℝ)) / Real.log ((n + 2 : ℕ) : ℝ) := by
          rw [← h5]; exact div_le_div_of_nonneg_right h4 hlogk_pos.le
      _ = 1 / (((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) := by
          rw [div_div]
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ)) := fun n ↦ by
    have hk_gt1 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hlogk_pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos hk_gt1
    positivity
  have hbound : ∀ N : ℕ,
      Real.log (Real.log ((N + 2 : ℕ) : ℝ)) - Real.log (Real.log (2 : ℝ)) ≤
        ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ)) := by
    intro N
    have htele : ∑ n ∈ Finset.range N,
        (Real.log (Real.log ((n + 3 : ℕ) : ℝ)) - Real.log (Real.log ((n + 2 : ℕ) : ℝ))) =
        Real.log (Real.log ((N + 2 : ℕ) : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by congr 1
        rw [hcast]
        ring
    calc
      Real.log (Real.log ((N + 2 : ℕ) : ℝ)) - Real.log (Real.log (2 : ℝ))
        = ∑ n ∈ Finset.range N,
            (Real.log (Real.log ((n + 3 : ℕ) : ℝ)) - Real.log (Real.log ((n + 2 : ℕ) : ℝ))) :=
          htele.symm
      _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ)) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ ≤ ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ)) :=
          hsum.sum_le_tsum (Finset.range N) (fun n _ ↦ hnonneg n)
  set S : ℝ := ∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ))
  set M : ℝ := Real.exp (Real.exp (S + Real.log (Real.log 2) + 1))
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hN2 : M < ((N + 2 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 2)
    linarith
  have hlog1 : Real.exp (S + Real.log (Real.log 2) + 1) < Real.log ((N + 2 : ℕ) : ℝ) := by
    have hM_pos : 0 < M := Real.exp_pos _
    have hlt := Real.log_lt_log hM_pos hN2
    rwa [Real.log_exp] at hlt
  have hlog2 : S + Real.log (Real.log 2) + 1 < Real.log (Real.log ((N + 2 : ℕ) : ℝ)) := by
    have hlt := Real.log_lt_log (Real.exp_pos _) hlog1
    rwa [Real.log_exp] at hlt
  linarith [hbound N]

/-- Counterexample to the literal sequence printed in `main.tex:489` (`a_n = a_1 / (n ln n)` for
`n ≥ 2`): for any `Δ > 0`, no `a₁ : ℝ` satisfies `∑_{n=1}^∞ a_n = Δ / 2`. -/
theorem not_exists_literal_compactBump_a1 {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∃ a₁ : ℝ, HasSum
        (fun n : ℕ ↦ if n = 0 then a₁ else a₁ / (((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ)))
        (Δ / 2) := by
  rintro ⟨a₁, hhas⟩
  by_cases ha : a₁ = 0
  · subst ha
    have hzero : (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else 0 / (((n + 1 : ℕ) : ℝ) * Real.log (n + 1 : ℕ))) = 0 := by
      funext n; split_ifs <;> simp
    rw [hzero] at hhas
    have h0 : (0 : ℝ) = Δ / 2 := hasSum_zero.unique hhas
    linarith
  · have hshift : Summable (fun n : ℕ ↦
        a₁ * ((1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ)))) := by
      have h1 := (summable_nat_add_iff 1).mpr hhas.summable
      refine h1.congr fun n ↦ ?_
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by congr 1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hcast]
      ring
    have hdiv := hshift.mul_left a₁⁻¹
    have hconv : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * Real.log (n + 2 : ℕ))) := by
      refine hdiv.congr fun n ↦ ?_
      field_simp [ha]
    exact not_summable_inv_mul_log hconv

/-- Counterexample to `Δ = 0` in `main.tex:487`: when all `a_n = 0`, every `sinc(a_n t)^2 = 1`,
so no constant `c : ℝ` satisfies `(2π)^{-1/2} ∫ c dt = 1`. -/
theorem not_exists_compactBump_zero :
    ¬ ∃ c : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * ∫ _t : ℝ, c = 1 := by
  rintro ⟨c, hc⟩
  rw [integral_const] at hc
  simp [Measure.real] at hc

end LiteralCounterexamples

section RepairedSequence

/-- Dimensionless BMNS sequence `b_0 = 1`, `b_{k+1} = 1 / ((k+2) (ln(k+2))^2)` (corresponding to
`a_n / a_1` in Bachmann–Michalakis–Nachtergaele–Sims 2012, Lemma 2.3). -/
noncomputable def compactBumpBaseSeq (n : ℕ) : ℝ :=
  if n = 0 then 1 else 1 / (((n + 1 : ℕ) : ℝ) * (Real.log (n + 1 : ℕ)) ^ 2)

/-- Every term of `compactBumpBaseSeq` is strictly positive. -/
theorem compactBumpBaseSeq_pos (n : ℕ) : 0 < compactBumpBaseSeq n := by
  unfold compactBumpBaseSeq
  split_ifs with h
  · norm_num
  · have hgt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hgt
    positivity

/-- Elementary telescoping bound: for every `k ≥ 3`,
`1 / (k (ln k)^2) ≤ 1 / ln(k - 1) - 1 / ln k`. -/
private theorem inv_mul_log_sq_le_sub (k : ℕ) (hk : 3 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) ≤
      1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogk1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k - 1))
  have hlog_mono : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hk1_pos (by exact_mod_cast (by omega : k - 1 ≤ k))
  have hdiff_lb : 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    have h1 : Real.log (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have h2 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast]
      field_simp [hk_pos.ne']
      ring
    rw [Real.log_div hk1_pos.ne' hk_pos.ne', h2] at h1
    linarith
  have hsub : 1 / Real.log ((k - 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ) =
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
        (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
    field_simp [hlogk1_pos.ne', hlogk_pos.ne']
  rw [hsub]
  calc
    (1 : ℝ) / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)
      = (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log (k : ℝ)) := by
        rw [div_div, sq]
    _ ≤ (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
          (Real.log (k : ℝ) * Real.log (k : ℝ)) := by
        exact div_le_div_of_nonneg_right hdiff_lb (by positivity)
    _ ≤ (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) /
          (Real.log ((k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
        have hnum_nn : 0 ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by linarith
        exact div_le_div_of_nonneg_left hnum_nn (mul_pos hlogk1_pos hlogk_pos)
          (mul_le_mul_of_nonneg_right hlog_mono hlogk_pos.le)

/-- Summability of `compactBumpBaseSeq`. -/
theorem summable_compactBumpBaseSeq : Summable compactBumpBaseSeq := by
  rw [← summable_nat_add_iff 3]
  refine summable_of_sum_range_le (c := 1 / Real.log 3)
    (fun n ↦ (compactBumpBaseSeq_pos _).le) fun N ↦ ?_
  have htele : ∑ n ∈ Finset.range N,
      (1 / Real.log ((n + 3 : ℕ) : ℝ) - 1 / Real.log ((n + 4 : ℕ) : ℝ)) =
      1 / Real.log 3 - 1 / Real.log ((N + 3 : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((m + 1 + 3 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := by congr 1
      rw [hcast]
      ring
  have hle : ∑ n ∈ Finset.range N, compactBumpBaseSeq (n + 3) ≤
      ∑ n ∈ Finset.range N,
        (1 / Real.log ((n + 3 : ℕ) : ℝ) - 1 / Real.log ((n + 4 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h := inv_mul_log_sq_le_sub (n + 4) (by omega)
    have h1 : compactBumpBaseSeq (n + 3) =
        1 / (((n + 4 : ℕ) : ℝ) * (Real.log ((n + 4 : ℕ) : ℝ)) ^ 2) := by
      have hcast : ((n + 3 + 1 : ℕ) : ℝ) = ((n + 4 : ℕ) : ℝ) := by congr 1
      simp only [compactBumpBaseSeq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, hcast]
    have h2 : n + 4 - 1 = n + 3 := by omega
    rw [h1, ← h2]
    exact h
  have hpos_last : 0 ≤ 1 / Real.log ((N + 3 : ℕ) : ℝ) := by
    have hgt : (1 : ℝ) < ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N + 3)
    exact div_nonneg zero_le_one (Real.log_pos hgt).le
  linarith [htele, hle]

/-- Total dimensionless series sum `S = 1 + ∑_{n ≥ 2} 1 / (n (ln n)^2)`. -/
noncomputable def compactBumpBaseSum : ℝ :=
  ∑' n : ℕ, compactBumpBaseSeq n

/-- Lower bound `1 < compactBumpBaseSum`. -/
theorem one_lt_compactBumpBaseSum : 1 < compactBumpBaseSum := by
  have hle : ∑ n ∈ Finset.range 2, compactBumpBaseSeq n ≤ compactBumpBaseSum :=
    summable_compactBumpBaseSeq.sum_le_tsum (Finset.range 2)
      (fun n _ ↦ (compactBumpBaseSeq_pos n).le)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  have h0 : compactBumpBaseSeq 0 = 1 := by simp [compactBumpBaseSeq]
  have h1 : 0 < compactBumpBaseSeq 1 := compactBumpBaseSeq_pos 1
  linarith

/-- Sharp upper bound `compactBumpBaseSum < 67 / 20` (`= 3.35 < 7 / 2`). -/
theorem compactBumpBaseSum_lt : compactBumpBaseSum < 67 / 20 := by
  have hsplit := summable_compactBumpBaseSeq.sum_add_tsum_nat_add 3
  have htail : ∑' n : ℕ, compactBumpBaseSeq (n + 3) ≤ 1 / Real.log 3 := by
    refine Real.tsum_le_of_sum_range_le (fun n ↦ (compactBumpBaseSeq_pos _).le) fun N ↦ ?_
    have htele : ∑ n ∈ Finset.range N,
        (1 / Real.log ((n + 3 : ℕ) : ℝ) - 1 / Real.log ((n + 4 : ℕ) : ℝ)) =
        1 / Real.log 3 - 1 / Real.log ((N + 3 : ℕ) : ℝ) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : ((m + 1 + 3 : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := by congr 1
        rw [hcast]
        ring
    have hle : ∑ n ∈ Finset.range N, compactBumpBaseSeq (n + 3) ≤
        ∑ n ∈ Finset.range N,
          (1 / Real.log ((n + 3 : ℕ) : ℝ) - 1 / Real.log ((n + 4 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have h := inv_mul_log_sq_le_sub (n + 4) (by omega)
      have h1 : compactBumpBaseSeq (n + 3) =
          1 / (((n + 4 : ℕ) : ℝ) * (Real.log ((n + 4 : ℕ) : ℝ)) ^ 2) := by
        have hcast : ((n + 3 + 1 : ℕ) : ℝ) = ((n + 4 : ℕ) : ℝ) := by congr 1
        simp only [compactBumpBaseSeq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
          ↓reduceIte, hcast]
      have h2 : n + 4 - 1 = n + 3 := by omega
      rw [h1, ← h2]
      exact h
    have hpos_last : 0 ≤ 1 / Real.log ((N + 3 : ℕ) : ℝ) := by
      have hgt : (1 : ℝ) < ((N + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < N + 3)
      exact div_nonneg zero_le_one (Real.log_pos hgt).le
    linarith
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog3 : (1026 / 1000 : ℝ) < Real.log 3 := by
    have h32 : Real.log (3 / 2 : ℝ) ≥ 1 / 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      have hinv : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have h3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have h0 : compactBumpBaseSeq 0 = 1 := by simp [compactBumpBaseSeq]
  have h1 : compactBumpBaseSeq 1 < 105 / 100 := by
    simp only [compactBumpBaseSeq, one_ne_zero, ↓reduceIte, Nat.reduceAdd, Nat.cast_ofNat]
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (693 / 1000 : ℝ) ^ 2 < (Real.log 2) ^ 2 := by nlinarith
    nlinarith
  have h2 : compactBumpBaseSeq 2 < 32 / 100 := by
    simp only [compactBumpBaseSeq, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceAdd, Nat.cast_ofNat]
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (1026 / 1000 : ℝ) ^ 2 < (Real.log 3) ^ 2 := by nlinarith
    nlinarith
  have ht : 1 / Real.log 3 < 98 / 100 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hsum3 : ∑ n ∈ Finset.range 3, compactBumpBaseSeq n =
      compactBumpBaseSeq 0 + compactBumpBaseSeq 1 + compactBumpBaseSeq 2 := by
    simp [Finset.sum_range_succ]
  unfold compactBumpBaseSum
  rw [← hsplit, hsum3]
  linarith

/-- Rescaled BMNS frequency sequence `a_n(Δ)` summing to `Δ / 2` (BMNS 2012, Lemma 2.3). -/
noncomputable def compactBumpSeq (Δ : ℝ) (n : ℕ) : ℝ :=
  (Δ / (2 * compactBumpBaseSum)) * compactBumpBaseSeq n

/-- Every term `compactBumpSeq Δ n` is strictly positive for `Δ > 0`. -/
theorem compactBumpSeq_pos {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) : 0 < compactBumpSeq Δ n := by
  have hS : 0 < compactBumpBaseSum := by linarith [one_lt_compactBumpBaseSum]
  exact mul_pos (div_pos hΔ (by positivity)) (compactBumpBaseSeq_pos n)

/-- Scaling property `a_n(Δ) = Δ * a_n(1)`. -/
theorem compactBumpSeq_scale (Δ : ℝ) (n : ℕ) :
    compactBumpSeq Δ n = Δ * compactBumpSeq 1 n := by
  simp only [compactBumpSeq]
  ring

/-- The sequence satisfies `a_{k+1} = a_0 / ((k + 2) (ln (k + 2))^2)` (`a_n = a_1 / (n (ln n)^2)`
in 1-indexed notation). -/
theorem compactBumpSeq_succ (Δ : ℝ) (k : ℕ) :
    compactBumpSeq Δ (k + 1) =
      compactBumpSeq Δ 0 / (((k + 2 : ℕ) : ℝ) * (Real.log (k + 2 : ℕ)) ^ 2) := by
  simp only [compactBumpSeq, compactBumpBaseSeq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, mul_one]
  ring

/-- Exact series sum `∑_{n=0}^∞ compactBumpSeq Δ n = Δ / 2`. -/
theorem hasSum_compactBumpSeq (Δ : ℝ) : HasSum (compactBumpSeq Δ) (Δ / 2) := by
  have hS_ne : compactBumpBaseSum ≠ 0 := by linarith [one_lt_compactBumpBaseSum]
  have h := summable_compactBumpBaseSeq.hasSum.mul_left (Δ / (2 * compactBumpBaseSum))
  have hfun : compactBumpSeq Δ = fun i ↦ Δ / (2 * compactBumpBaseSum) * compactBumpBaseSeq i := rfl
  have hval : Δ / (2 * compactBumpBaseSum) * ∑' (b : ℕ), compactBumpBaseSeq b = Δ / 2 := by
    change Δ / (2 * compactBumpBaseSum) * compactBumpBaseSum = Δ / 2
    field_simp [hS_ne]
  rwa [hfun, ← hval]

/-- Summability of `compactBumpSeq Δ`. -/
theorem summable_compactBumpSeq (Δ : ℝ) : Summable (compactBumpSeq Δ) :=
  (hasSum_compactBumpSeq Δ).summable

/-- Strict lower bound `a_0(1) > 10 / 67` (in particular `7 * a_0(1) > 70 / 67 > 1`). -/
theorem compactBumpSeq_zero_one_gt : (10 / 67 : ℝ) < compactBumpSeq 1 0 := by
  simp only [compactBumpSeq, compactBumpBaseSeq, ↓reduceIte, mul_one]
  have hS_pos : 0 < compactBumpBaseSum := by linarith [one_lt_compactBumpBaseSum]
  have hS_lt := compactBumpBaseSum_lt
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Strict partial-sum bound `2 * ∑_{n ≤ N} a_n(Δ) < Δ` for `Δ > 0`. -/
theorem two_mul_sum_compactBumpSeq_lt {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    2 * ∑ n ∈ Finset.range (N + 1), compactBumpSeq Δ n < Δ := by
  have hle : ∑ n ∈ Finset.range (N + 2), compactBumpSeq Δ n ≤ Δ / 2 := by
    rw [← (hasSum_compactBumpSeq Δ).tsum_eq]
    exact (summable_compactBumpSeq Δ).sum_le_tsum (Finset.range (N + 2))
      (fun n _ ↦ (compactBumpSeq_pos hΔ n).le)
  rw [Finset.sum_range_succ] at hle
  have hpos := compactBumpSeq_pos hΔ (N + 1)
  linarith

/-- Square-summability of `compactBumpSeq Δ`. -/
theorem summable_compactBumpSeq_sq (Δ : ℝ) : Summable (fun n ↦ (compactBumpSeq Δ n) ^ 2) := by
  have h1 : Summable (fun n ↦ |compactBumpSeq Δ n|) := by
    have hS_pos : 0 < compactBumpBaseSum := by linarith [one_lt_compactBumpBaseSum]
    refine (summable_compactBumpBaseSeq.mul_left (|Δ| / (2 * compactBumpBaseSum))).congr fun n ↦ ?_
    have h2S : 0 < 2 * compactBumpBaseSum := by positivity
    simp only [compactBumpSeq, abs_mul, abs_div,
      abs_of_pos (compactBumpBaseSeq_pos n), abs_of_pos h2S]
  have hbound : ∃ C : ℝ, ∀ n : ℕ, |compactBumpSeq Δ n| ≤ C := by
    refine ⟨|Δ| / (2 * compactBumpBaseSum) * 2, fun n ↦ ?_⟩
    have hS_pos : 0 < compactBumpBaseSum := by linarith [one_lt_compactBumpBaseSum]
    have hbn : compactBumpBaseSeq n ≤ 2 := by
      have h1 := summable_compactBumpBaseSeq.le_tsum n (fun m _ ↦ (compactBumpBaseSeq_pos m).le)
      have hlt := compactBumpBaseSum_lt
      unfold compactBumpBaseSum at hlt
      by_cases hn : n = 0
      · subst hn; simp [compactBumpBaseSeq]
      · simp only [compactBumpBaseSeq, hn, ↓reduceIte]
        have hgt : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
        have hlog : (693 / 1000 : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) := by
          have := Real.log_two_gt_d9
          have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hgt
          linarith
        rw [div_le_iff₀ (by positivity)]
        have hsq : (693 / 1000 : ℝ) ^ 2 < (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
        nlinarith
    have h2S : 0 < 2 * compactBumpBaseSum := by positivity
    simp only [compactBumpSeq, abs_mul, abs_div,
      abs_of_pos (compactBumpBaseSeq_pos n), abs_of_pos h2S]
    exact mul_le_mul_of_nonneg_left hbn (by positivity)
  obtain ⟨C, hC⟩ := hbound
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (h1.mul_left C)
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hC n) (abs_nonneg _)

end RepairedSequence

section InfiniteProduct

/-- Elementary bound `1 - sinc(x)^2 ≤ x^2` for all `x : ℝ`. -/
theorem one_sub_sinc_sq_le_sq (x : ℝ) : 1 - (Real.sinc x) ^ 2 ≤ x ^ 2 := by
  by_cases hx : |x| < 1
  · have hpi : |x| < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hcos_pos : 0 ≤ Real.cos x := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> linarith [abs_le.mp hpi.le]
    have hcos_le : Real.cos x ≤ Real.sinc x := Real.cos_le_sinc hpi
    have hsq : (Real.cos x) ^ 2 ≤ (Real.sinc x) ^ 2 := by nlinarith
    have hsin : (Real.sin x) ^ 2 ≤ x ^ 2 := by
      have habs := Real.abs_sin_le_abs (x := x)
      nlinarith [abs_nonneg (Real.sin x), abs_nonneg x, sq_abs (Real.sin x), sq_abs x]
    have hpyth := Real.sin_sq_add_cos_sq x
    linarith
  · push Not at hx
    have hsq : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith
    nlinarith [sq_nonneg (Real.sinc x)]

/-- Elementary product lower bound: for `u i ∈ [0, 1]`, `1 - ∑ u_i ≤ ∏ (1 - u_i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (hu1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ u a := hu0 a (Finset.mem_insert_self a s)
    have ha1 : u a ≤ 1 := hu1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hu0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hu1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi ↦
      hu0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Partial product `P_N(t) = ∏_{n=0}^N sinc(a_n t)^2`. -/
noncomputable def compactBumpPartialProd (Δ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∏ n ∈ Finset.range (N + 1), (Real.sinc (compactBumpSeq Δ n * t)) ^ 2

/-- Finite-product expression for `compactBumpPartialProd`. -/
theorem compactBumpPartialProd_eq_prod (Δ : ℝ) (N : ℕ) (t : ℝ) :
    compactBumpPartialProd Δ N t =
      ∏ n ∈ Finset.range (N + 1), (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 := by
  rfl

/-- Base case `compactBumpPartialProd Δ 0 t = sinc(a_0 t)^2`. -/
theorem compactBumpPartialProd_zero (Δ t : ℝ) :
    compactBumpPartialProd Δ 0 t = (Real.sinc (compactBumpSeq Δ 0 * t)) ^ 2 := by
  simp [compactBumpPartialProd]

/-- Step relation `P_{N+1}(t) = P_N(t) * sinc(a_{N+1} t)^2`. -/
theorem compactBumpPartialProd_succ (Δ : ℝ) (N : ℕ) (t : ℝ) :
    compactBumpPartialProd Δ (N + 1) t =
      compactBumpPartialProd Δ N t * (Real.sinc (compactBumpSeq Δ (N + 1) * t)) ^ 2 := by
  simp only [compactBumpPartialProd, Finset.prod_range_succ]

/-- Nonnegativity of every partial product `compactBumpPartialProd Δ N t`. -/
theorem compactBumpPartialProd_nonneg (Δ : ℝ) (N : ℕ) (t : ℝ) :
    0 ≤ compactBumpPartialProd Δ N t :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- Evenness `compactBumpPartialProd Δ N (-t) = compactBumpPartialProd Δ N t`. -/
theorem compactBumpPartialProd_neg (Δ : ℝ) (N : ℕ) (t : ℝ) :
    compactBumpPartialProd Δ N (-t) = compactBumpPartialProd Δ N t := by
  unfold compactBumpPartialProd
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [mul_neg, Real.sinc_neg]

/-- Continuity of every partial product `compactBumpPartialProd Δ N`. -/
@[fun_prop]
theorem continuous_compactBumpPartialProd (Δ : ℝ) (N : ℕ) :
    Continuous (compactBumpPartialProd Δ N) := by
  unfold compactBumpPartialProd
  fun_prop

/-- Infinite product `P(t) = ∏'_{n=0}^∞ sinc(a_n t)^2`. -/
noncomputable def compactBumpProd (Δ t : ℝ) : ℝ :=
  ∏' n : ℕ, (Real.sinc (compactBumpSeq Δ n * t)) ^ 2

/-- Every factor `sinc(x)^2` lies in `[0, 1]`. -/
theorem sinc_sq_mem_Icc (x : ℝ) : 0 ≤ (Real.sinc x) ^ 2 ∧ (Real.sinc x) ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have habs := Real.abs_sinc_le_one x
  rw [← sq_abs]
  nlinarith [abs_nonneg (Real.sinc x)]

/-- Multipliability of `n ↦ sinc(a_n t)^2` for every `Δ, t : ℝ`. -/
theorem multipliable_compactBumpProd (Δ t : ℝ) :
    Multipliable (fun n : ℕ ↦ (Real.sinc (compactBumpSeq Δ n * t)) ^ 2) := by
  by_cases hzero : ∃ m : ℕ, Real.sinc (compactBumpSeq Δ m * t) = 0
  · obtain ⟨m, hm⟩ := hzero
    refine ⟨0, tendsto_atTop_of_eventually_const (i₀ := {m}) fun s hs ↦ ?_⟩
    exact Finset.prod_eq_zero (hs (Finset.mem_singleton_self m)) (by simp [hm])
  · push Not at hzero
    refine Real.multipliable_of_summable_log (fun n ↦ sq_pos_of_ne_zero (hzero n)) ?_
    have hsq_sum : Summable (fun n : ℕ ↦ 2 * (compactBumpSeq Δ n * t) ^ 2) := by
      have := (summable_compactBumpSeq_sq Δ).mul_left (2 * t ^ 2)
      refine this.congr fun n ↦ ?_
      ring
    have hsmall : ∀ᶠ n : ℕ in Filter.atTop, (compactBumpSeq Δ n * t) ^ 2 ≤ 1 / 2 := by
      have htend : Filter.Tendsto (fun n : ℕ ↦ (compactBumpSeq Δ n * t) ^ 2)
          Filter.atTop (nhds 0) := by
        have h0 := (summable_compactBumpSeq_sq Δ).tendsto_atTop_zero
        have h1 := h0.mul_const (t ^ 2)
        simpa [mul_pow] using h1
      exact htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono fun n hn ↦
        hn.le
    refine Summable.of_norm_bounded_eventually hsq_sum
      (Nat.cofinite_eq_atTop ▸ hsmall.mono fun n hn ↦ ?_)
    have hpos : 0 < (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 := sq_pos_of_ne_zero (hzero n)
    have hle1 : (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 ≤ 1 := (sinc_sq_mem_Icc _).2
    have hlog_nonpos : Real.log ((Real.sinc (compactBumpSeq Δ n * t)) ^ 2) ≤ 0 :=
      Real.log_nonpos hpos.le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos]
    set u : ℝ := 1 - (Real.sinc (compactBumpSeq Δ n * t)) ^ 2
    have hu_le : u ≤ (compactBumpSeq Δ n * t) ^ 2 := one_sub_sinc_sq_le_sq _
    have hu_half : u ≤ 1 / 2 := hu_le.trans hn
    have h1mu : 1 - u = (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 := by simp [u]
    have hlog_inv : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := (Real.log_inv (1 - u)).symm
    have hbound : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
    have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      have hpos' : 0 < 1 - u := by linarith
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos']
      have hu_nn : 0 ≤ u := by simp only [u]; linarith
      nlinarith
    rw [← h1mu, hlog_inv]
    linarith

/-- Partial products `compactBumpPartialProd Δ N t` converge to `compactBumpProd Δ t`. -/
theorem tendsto_compactBumpPartialProd (Δ t : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ compactBumpPartialProd Δ N t)
      Filter.atTop (nhds (compactBumpProd Δ t)) := by
  have hprod := (multipliable_compactBumpProd Δ t).hasProd
  have h1 := hprod.tendsto_prod_nat
  have h2 : (fun N : ℕ ↦ compactBumpPartialProd Δ N t) =
      (fun N : ℕ ↦ ∏ n ∈ Finset.range N, (Real.sinc (compactBumpSeq Δ n * t)) ^ 2) ∘
        (fun N : ℕ ↦ N + 1) := rfl
  rw [h2]
  exact h1.comp (Filter.tendsto_add_atTop_nat 1)

/-- The sequence of partial products is antitone in `N`. -/
theorem antitone_compactBumpPartialProd (Δ t : ℝ) :
    Antitone (fun N : ℕ ↦ compactBumpPartialProd Δ N t) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  unfold compactBumpPartialProd
  rw [Finset.prod_range_succ]
  have hprod_nn : 0 ≤ ∏ n ∈ Finset.range (N + 1), (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  calc
    (∏ n ∈ Finset.range (N + 1), (Real.sinc (compactBumpSeq Δ n * t)) ^ 2) *
        (Real.sinc (compactBumpSeq Δ (N + 1) * t)) ^ 2
      ≤ (∏ n ∈ Finset.range (N + 1), (Real.sinc (compactBumpSeq Δ n * t)) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (sinc_sq_mem_Icc _).2 hprod_nn
    _ = ∏ n ∈ Finset.range (N + 1), (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 := mul_one _

/-- Nonnegativity of `compactBumpProd Δ t`. -/
theorem compactBumpProd_nonneg (Δ t : ℝ) : 0 ≤ compactBumpProd Δ t :=
  ge_of_tendsto' (tendsto_compactBumpPartialProd Δ t) fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- Upper bound by any partial product: `compactBumpProd Δ t ≤ compactBumpPartialProd Δ N t`. -/
theorem compactBumpProd_le_partialProd (Δ : ℝ) (N : ℕ) (t : ℝ) :
    compactBumpProd Δ t ≤ compactBumpPartialProd Δ N t := by
  refine le_of_tendsto (tendsto_compactBumpPartialProd Δ t) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  exact antitone_compactBumpPartialProd Δ t hM

/-- Evenness `compactBumpProd Δ (-t) = compactBumpProd Δ t`. -/
theorem compactBumpProd_neg (Δ t : ℝ) : compactBumpProd Δ (-t) = compactBumpProd Δ t := by
  unfold compactBumpProd
  congr 1
  funext n
  rw [mul_neg, Real.sinc_neg]

/-- Scaling invariance `compactBumpProd Δ t = compactBumpProd 1 (Δ * t)`. -/
theorem compactBumpProd_scale (Δ t : ℝ) :
    compactBumpProd Δ t = compactBumpProd 1 (Δ * t) := by
  unfold compactBumpProd
  congr 1
  funext n
  rw [compactBumpSeq_scale Δ n]
  congr 2
  ring

/-- Difference bound `|P_{N}(t) - P(t)| ≤ t^2 * ∑'_{n ≥ N+1} a_n^2`. -/
theorem compactBumpPartialProd_sub_prod_le (Δ : ℝ) (N : ℕ) (t : ℝ) :
    0 ≤ compactBumpPartialProd Δ N t - compactBumpProd Δ t ∧
      compactBumpPartialProd Δ N t - compactBumpProd Δ t ≤
        t ^ 2 * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 := by
  have hge : compactBumpProd Δ t ≤ compactBumpPartialProd Δ N t :=
    compactBumpProd_le_partialProd Δ N t
  refine ⟨sub_nonneg.mpr hge, ?_⟩
  have hstep : ∀ M : ℕ, N ≤ M →
      compactBumpPartialProd Δ N t - compactBumpPartialProd Δ M t ≤
        t ^ 2 * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 := by
    intro M hNM
    have hsplit : compactBumpPartialProd Δ M t =
        compactBumpPartialProd Δ N t *
          ∏ k ∈ Finset.range (M - N),
            (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2 := by
      unfold compactBumpPartialProd
      have hadd : N + 1 + (M - N) = M + 1 := by omega
      rw [← hadd, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [add_comm]
    have htail_lb : 1 - ∑ k ∈ Finset.range (M - N),
        (1 - (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2) ≤
        ∏ k ∈ Finset.range (M - N),
          (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2 := by
      have h := one_sub_sum_le_prod_one_sub (Finset.range (M - N))
        (fun k ↦ 1 - (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2)
        (fun k _ ↦ sub_nonneg.mpr (sinc_sq_mem_Icc _).2)
        (fun k _ ↦ by linarith [(sinc_sq_mem_Icc (compactBumpSeq Δ (k + (N + 1)) * t)).1])
      simpa using h
    have hPN_le1 : compactBumpPartialProd Δ N t ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ (sinc_sq_mem_Icc _).2)
    have hPN_nn : 0 ≤ compactBumpPartialProd Δ N t :=
      Finset.prod_nonneg fun n _ ↦ sq_nonneg _
    have hsum_le : ∑ k ∈ Finset.range (M - N),
        (1 - (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2) ≤
        t ^ 2 * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 := by
      have hsum_sq : Summable (fun k : ℕ ↦ (compactBumpSeq Δ (k + (N + 1))) ^ 2) :=
        (summable_nat_add_iff (N + 1)).mpr (summable_compactBumpSeq_sq Δ)
      calc
        ∑ k ∈ Finset.range (M - N),
            (1 - (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2)
          ≤ ∑ k ∈ Finset.range (M - N), (compactBumpSeq Δ (k + (N + 1)) * t) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ one_sub_sinc_sq_le_sq _
        _ = t ^ 2 * ∑ k ∈ Finset.range (M - N), (compactBumpSeq Δ (k + (N + 1))) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ t ^ 2 * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (hsum_sq.sum_le_tsum (Finset.range (M - N)) (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
    rw [hsplit]
    have hdiff_le : compactBumpPartialProd Δ N t -
        compactBumpPartialProd Δ N t *
          ∏ k ∈ Finset.range (M - N),
            (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2 =
        compactBumpPartialProd Δ N t *
          (1 - ∏ k ∈ Finset.range (M - N),
            (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2) := by ring
    rw [hdiff_le]
    have h1m_nn : 0 ≤ 1 - ∏ k ∈ Finset.range (M - N),
        (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2 := by
      linarith [Finset.prod_le_one₀ (s := Finset.range (M - N))
        (f := fun k ↦ (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ (sinc_sq_mem_Icc _).2)]
    calc
      compactBumpPartialProd Δ N t *
          (1 - ∏ k ∈ Finset.range (M - N),
            (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2)
        ≤ 1 * (1 - ∏ k ∈ Finset.range (M - N),
            (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2) :=
          mul_le_mul_of_nonneg_right hPN_le1 h1m_nn
      _ ≤ ∑ k ∈ Finset.range (M - N),
            (1 - (Real.sinc (compactBumpSeq Δ (k + (N + 1)) * t)) ^ 2) := by linarith
      _ ≤ t ^ 2 * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 := hsum_le
  refine le_of_tendsto ((tendsto_const_nhds.sub (tendsto_compactBumpPartialProd Δ t))) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  exact hstep M hM

/-- Continuity of `compactBumpProd Δ` via locally uniform convergence of partial products. -/
@[fun_prop]
theorem continuous_compactBumpProd (Δ : ℝ) : Continuous (compactBumpProd Δ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2)
      Filter.atTop (nhds 0) := by
    have h := tendsto_sum_nat_add (fun n ↦ (compactBumpSeq Δ n) ^ 2)
    exact h.comp (Filter.tendsto_add_atTop_nat 1)
  have hU : TendstoUniformlyOn (fun N t ↦ compactBumpPartialProd Δ N t)
      (compactBumpProd Δ) Filter.atTop (Set.Icc (t₀ - 1) (t₀ + 1)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set B : ℝ := max (|t₀ - 1| ^ 2) (|t₀ + 1| ^ 2) + 1
    have hB : 0 < B := by positivity
    have hev := (Metric.tendsto_atTop.mp hlim) (ε / B) (div_pos hε hB)
    obtain ⟨N₀, hN₀⟩ := hev
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN t ht
    have ht_sq : t ^ 2 ≤ B := by
      have h1 : t₀ - 1 ≤ t ∧ t ≤ t₀ + 1 := ht
      have habs : |t| ≤ max |t₀ - 1| |t₀ + 1| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (t₀ - 1), le_max_left |t₀ - 1| |t₀ + 1|]
        · linarith [le_abs_self (t₀ + 1), le_max_right |t₀ - 1| |t₀ + 1|]
      have hsq1 : t ^ 2 ≤ max (|t₀ - 1| ^ 2) (|t₀ + 1| ^ 2) := by
        rcases le_total |t₀ - 1| |t₀ + 1| with hle | hle
        · rw [max_eq_right hle] at habs
          have : t ^ 2 ≤ |t₀ + 1| ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
          exact this.trans (le_max_right _ _)
        · rw [max_eq_left hle] at habs
          have : t ^ 2 ≤ |t₀ - 1| ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
          exact this.trans (le_max_left _ _)
      linarith
    have htail_lt : ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 < ε / B := by
      have hdist := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hdist
      exact hdist
    have hbd := compactBumpPartialProd_sub_prod_le Δ N t
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hbd.1]
    calc
      compactBumpPartialProd Δ N t - compactBumpProd Δ t
        ≤ t ^ 2 * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 := hbd.2
      _ ≤ B * ∑' k : ℕ, (compactBumpSeq Δ (k + (N + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_right ht_sq (tsum_nonneg fun _ ↦ sq_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left htail_lt hB
      _ = ε := mul_div_cancel₀ ε hB.ne'
  have hcontN : ∀ N : ℕ, ContinuousOn (fun t ↦ compactBumpPartialProd Δ N t)
      (Set.Icc (t₀ - 1) (t₀ + 1)) := fun N ↦
    (by
      unfold compactBumpPartialProd
      fun_prop :
      Continuous fun t ↦ compactBumpPartialProd Δ N t).continuousOn
  have hcontOn : ContinuousOn (compactBumpProd Δ) (Set.Icc (t₀ - 1) (t₀ + 1)) :=
    hU.continuousOn (Filter.Eventually.of_forall hcontN).frequently
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Integrability of `t ↦ sinc(a * t)^2` for `a > 0`. -/
theorem integrable_sinc_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ (Real.sinc (a * t)) ^ 2) := by
  have hdom : Integrable (fun t : ℝ ↦ (1 + (a * t) ^ 2)⁻¹ * 2) := by
    have h1 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
    have h2 := h1.comp_mul_left' ha.ne'
    exact h2.mul_const 2
  refine Integrable.mono' hdom
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases ht : |a * t| ≤ 1
  · have h1 : (Real.sinc (a * t)) ^ 2 ≤ 1 := (sinc_sq_mem_Icc _).2
    have h2 : (1 : ℝ) ≤ (1 + (a * t) ^ 2)⁻¹ * 2 := by
      have hsq : (a * t) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (a * t)]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    exact h1.trans h2
  · push Not at ht
    have hne : a * t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht; linarith
    have hs : |Real.sinc (a * t)| ≤ |a * t|⁻¹ := by
      rw [Real.sinc_of_ne_zero hne, abs_div]
      calc
        |Real.sin (a * t)| / |a * t| ≤ 1 / |a * t| :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |a * t|⁻¹ := one_div _
    have hsq : (Real.sinc (a * t)) ^ 2 ≤ ((a * t) ^ 2)⁻¹ := by
      rw [← sq_abs (Real.sinc _), ← sq_abs (a * t), ← inv_pow]
      nlinarith [abs_nonneg (Real.sinc (a * t)), inv_nonneg.mpr (abs_nonneg (a * t))]
    have h2 : ((a * t) ^ 2)⁻¹ ≤ (1 + (a * t) ^ 2)⁻¹ * 2 := by
      have hgt1 : 1 < (a * t) ^ 2 := by rw [← sq_abs]; nlinarith
      rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hsq.trans h2

/-- Integrability of `compactBumpProd Δ` for `Δ > 0`. -/
theorem integrable_compactBumpProd {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (compactBumpProd Δ) := by
  refine Integrable.mono' (integrable_sinc_sq (compactBumpSeq_pos hΔ 0))
    (continuous_compactBumpProd Δ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (compactBumpProd_nonneg Δ t)]
  have h0 := (compactBumpPartialProd_sub_prod_le Δ 0 t).1
  simp only [compactBumpPartialProd, Nat.zero_add, Finset.range_one, Finset.prod_singleton] at h0
  linarith

/-- Lower bound `∫ compactBumpProd 1 ≥ 3 / 2` (since `P(t) ≥ 3/4` on `[-1, 1]`). -/
theorem integral_compactBumpProd_one_ge : (3 / 2 : ℝ) ≤ ∫ t : ℝ, compactBumpProd 1 t := by
  have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (3 / 4 : ℝ) ≤ compactBumpProd 1 t := by
    intro t ht
    have ht_sq : t ^ 2 ≤ 1 := by
      have habs : |t| ≤ 1 := abs_le.mpr ht
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    refine ge_of_tendsto (tendsto_compactBumpPartialProd 1 t)
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have h1 := one_sub_sum_le_prod_one_sub (Finset.range (N + 1))
      (fun n ↦ 1 - (Real.sinc (compactBumpSeq 1 n * t)) ^ 2)
      (fun n _ ↦ sub_nonneg.mpr (sinc_sq_mem_Icc _).2)
      (fun n _ ↦ by linarith [(sinc_sq_mem_Icc (compactBumpSeq 1 n * t)).1])
    have hsum_le : ∑ n ∈ Finset.range (N + 1),
        (1 - (Real.sinc (compactBumpSeq 1 n * t)) ^ 2) ≤ 1 / 4 := by
      have hle_sum : ∑ n ∈ Finset.range (N + 1), compactBumpSeq 1 n ≤ 1 / 2 := by
        rw [← (hasSum_compactBumpSeq 1).tsum_eq]
        exact (summable_compactBumpSeq 1).sum_le_tsum _
          (fun n _ ↦ (compactBumpSeq_pos zero_lt_one n).le)
      have hsq_le : ∑ n ∈ Finset.range (N + 1), (compactBumpSeq 1 n) ^ 2 ≤
          (∑ n ∈ Finset.range (N + 1), compactBumpSeq 1 n) ^ 2 := by
        have hnn : ∀ n ∈ Finset.range (N + 1), 0 ≤ compactBumpSeq 1 n := fun n _ ↦
          (compactBumpSeq_pos zero_lt_one n).le
        exact Finset.sum_sq_le_sq_sum_of_nonneg hnn
      calc
        ∑ n ∈ Finset.range (N + 1), (1 - (Real.sinc (compactBumpSeq 1 n * t)) ^ 2)
          ≤ ∑ n ∈ Finset.range (N + 1), (compactBumpSeq 1 n * t) ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ one_sub_sinc_sq_le_sq _
        _ = t ^ 2 * ∑ n ∈ Finset.range (N + 1), (compactBumpSeq 1 n) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 1 * (∑ n ∈ Finset.range (N + 1), compactBumpSeq 1 n) ^ 2 := by
            gcongr
        _ ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [one_mul]
            have hnn : 0 ≤ ∑ n ∈ Finset.range (N + 1), compactBumpSeq 1 n :=
              Finset.sum_nonneg fun n _ ↦ (compactBumpSeq_pos zero_lt_one n).le
            nlinarith
        _ = 1 / 4 := by norm_num
    have heq : ∏ n ∈ Finset.range (N + 1),
        (1 - (1 - (Real.sinc (compactBumpSeq 1 n * t)) ^ 2)) = compactBumpPartialProd 1 N t := by
      unfold compactBumpPartialProd
      refine Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [heq] at h1
    linarith
  have hint : Integrable (compactBumpProd 1) := integrable_compactBumpProd zero_lt_one
  have hsub : ∫ _t in Set.Icc (-1 : ℝ) 1, (3 / 4 : ℝ) ≤
      ∫ t in Set.Icc (-1 : ℝ) 1, compactBumpProd 1 t :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc hpt
  have hle_full : ∫ t in Set.Icc (-1 : ℝ) 1, compactBumpProd 1 t ≤ ∫ t : ℝ, compactBumpProd 1 t :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall (compactBumpProd_nonneg 1))
  have hconst : ∫ _t in Set.Icc (-1 : ℝ) 1, (3 / 4 : ℝ) = 3 / 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

/-- Normalization constant `c_Δ = √(2π) / ∫ P_Δ(t) dt`. -/
noncomputable def compactBumpConst (Δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) / ∫ t : ℝ, compactBumpProd Δ t

/-- Scaling of the integral: `∫ compactBumpProd Δ t dt = Δ⁻¹ * ∫ compactBumpProd 1 u du`. -/
theorem integral_compactBumpProd_scale {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ t : ℝ, compactBumpProd Δ t = Δ⁻¹ * ∫ u : ℝ, compactBumpProd 1 u := by
  have hfun : compactBumpProd Δ = fun t ↦ compactBumpProd 1 (Δ * t) := by
    funext t; exact compactBumpProd_scale Δ t
  rw [hfun, Measure.integral_comp_mul_left (compactBumpProd 1) Δ, abs_inv, abs_of_pos hΔ,
    smul_eq_mul]

/-- Scaling and upper bound of the normalization constant:
`0 < compactBumpConst Δ = Δ * compactBumpConst 1 ≤ (2 / 3) * √(2π) * Δ`. -/
theorem compactBumpConst_bounds {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < compactBumpConst Δ ∧
      compactBumpConst Δ = Δ * compactBumpConst 1 ∧
      compactBumpConst Δ ≤ (2 / 3) * Real.sqrt (2 * Real.pi) * Δ := by
  have hI1 : (3 / 2 : ℝ) ≤ ∫ u : ℝ, compactBumpProd 1 u := integral_compactBumpProd_one_ge
  have hI1_pos : 0 < ∫ u : ℝ, compactBumpProd 1 u := by linarith
  have hscale : compactBumpConst Δ = Δ * compactBumpConst 1 := by
    unfold compactBumpConst
    rw [integral_compactBumpProd_scale hΔ]
    field_simp [hΔ.ne', hI1_pos.ne']
  have hpos : 0 < compactBumpConst Δ := by
    rw [hscale]
    unfold compactBumpConst
    exact mul_pos hΔ (div_pos (Real.sqrt_pos.mpr (by positivity)) hI1_pos)
  have hub : compactBumpConst Δ ≤ (2 / 3) * Real.sqrt (2 * Real.pi) * Δ := by
    rw [hscale]
    unfold compactBumpConst
    have hinv : Real.sqrt (2 * Real.pi) / (∫ u : ℝ, compactBumpProd 1 u) ≤
        Real.sqrt (2 * Real.pi) / (3 / 2) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hI1
    have hmul := mul_le_mul_of_nonneg_left hinv hΔ.le
    linarith
  exact ⟨hpos, hscale, hub⟩

/-- Repaired BMNS compactly supported frequency bump filter
`f_Δ(t) = c_Δ ∏_{n=1}^∞ (sin(a_n t) / (a_n t))^2` (`lem:compact_bump`, eq. `eq:compact_f`). -/
noncomputable def compactBump (Δ t : ℝ) : ℝ :=
  compactBumpConst Δ * compactBumpProd Δ t

/-- Factorization `compactBump Δ t = compactBumpConst Δ * compactBumpProd Δ t`. -/
theorem compactBump_eq_const_mul_prod (Δ t : ℝ) :
    compactBump Δ t = compactBumpConst Δ * compactBumpProd Δ t := by
  rfl

/-- Complex-valued lift of `compactBump Δ`. -/
noncomputable def compactBumpC (Δ t : ℝ) : ℂ :=
  (compactBump Δ t : ℂ)

/-- Value of `compactBumpC` as a real coercion. -/
theorem compactBumpC_apply (Δ t : ℝ) : compactBumpC Δ t = (compactBump Δ t : ℂ) := by
  rfl

/-- Normalization `(2π)^{-1/2} ∫ f_Δ(t) dt = 1` for `Δ > 0`. -/
theorem integral_compactBump {Δ : ℝ} (hΔ : 0 < Δ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, compactBump Δ t = 1 := by
  unfold compactBump compactBumpConst
  rw [integral_const_mul]
  have hI_pos : 0 < ∫ t : ℝ, compactBumpProd Δ t := by
    rw [integral_compactBumpProd_scale hΔ]
    exact mul_pos (inv_pos.mpr hΔ) (by linarith [integral_compactBumpProd_one_ge])
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hI_pos.ne', hpi]

/-- Nonnegativity `0 ≤ compactBump Δ t` for `Δ > 0`. -/
theorem compactBump_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) : 0 ≤ compactBump Δ t :=
  mul_nonneg (compactBumpConst_bounds hΔ).1.le (compactBumpProd_nonneg Δ t)

/-- Evenness `compactBump Δ (-t) = compactBump Δ t`. -/
theorem compactBump_neg (Δ t : ℝ) : compactBump Δ (-t) = compactBump Δ t := by
  simp [compactBump, compactBumpProd_neg]

/-- Continuity of `compactBump Δ`. -/
@[fun_prop]
theorem continuous_compactBump (Δ : ℝ) : Continuous (compactBump Δ) :=
  continuous_const.mul (continuous_compactBumpProd Δ)

/-- Integrability of `compactBump Δ` for `Δ > 0`. -/
theorem integrable_compactBump {Δ : ℝ} (hΔ : 0 < Δ) : Integrable (compactBump Δ) :=
  (integrable_compactBumpProd hΔ).const_mul _

/-- Integrability of `compactBumpC Δ` for `Δ > 0`. -/
theorem integrable_compactBumpC {Δ : ℝ} (hΔ : 0 < Δ) : Integrable (compactBumpC Δ) :=
  (integrable_compactBump hΔ).ofReal

/-- Uniform amplitude bound `|compactBump Δ t| ≤ (2 / 3) * √(2π) * Δ` for `Δ > 0`. -/
theorem abs_compactBump_le {Δ : ℝ} (hΔ : 0 < Δ) (t : ℝ) :
    |compactBump Δ t| ≤ (2 / 3) * Real.sqrt (2 * Real.pi) * Δ := by
  rw [abs_of_nonneg (compactBump_nonneg hΔ t)]
  have h1 : compactBumpProd Δ t ≤ 1 := by
    have h0 := (compactBumpPartialProd_sub_prod_le Δ 0 t).1
    simp only [compactBumpPartialProd, Nat.zero_add, Finset.range_one, Finset.prod_singleton] at h0
    linarith [(sinc_sq_mem_Icc (compactBumpSeq Δ 0 * t)).2]
  have hbd := compactBumpConst_bounds hΔ
  calc
    compactBumpConst Δ * compactBumpProd Δ t ≤ compactBumpConst Δ * 1 :=
      mul_le_mul_of_nonneg_left h1 hbd.1.le
    _ = compactBumpConst Δ := mul_one _
    _ ≤ (2 / 3) * Real.sqrt (2 * Real.pi) * Δ := hbd.2.2

/-- Elementary Lipschitz bound `|(sinc x)^2 - (sinc y)^2| ≤ 2 |x - y|`. -/
private theorem abs_sinc_sq_sub_le (x y : ℝ) :
    |(Real.sinc x) ^ 2 - (Real.sinc y) ^ 2| ≤ 2 * |x - y| := by
  have hsinc_int : ∀ z : ℝ, Real.sinc z = ∫ s in (0 : ℝ)..1, Real.cos (s * z) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ Real.sin (u * z) / z) (Real.cos (s * z)) s := by
        intro s
        have h1 := ((hasDerivAt_id s).mul_const z).sin.div_const z
        have hfun : (fun u : ℝ ↦ Real.sin (u * z) / z) = fun u : ℝ ↦ Real.sin (id u * z) / z := rfl
        rw [hfun]
        convert h1 using 1
        simp only [id_eq, one_mul]
        field_simp [hz]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
      rw [hftc, Real.sinc_of_ne_zero hz]
      simp
  have hsinc_lip : |Real.sinc x - Real.sinc y| ≤ |x - y| := by
    have hintx : IntervalIntegrable (fun s : ℝ ↦ Real.cos (s * x)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.cos (s * x)).intervalIntegrable 0 1
    have hinty : IntervalIntegrable (fun s : ℝ ↦ Real.cos (s * y)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.cos (s * y)).intervalIntegrable 0 1
    rw [hsinc_int x, hsinc_int y, ← intervalIntegral.integral_sub hintx hinty]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ ↦ Real.cos (s * x) - Real.cos (s * y))
      (a := (0 : ℝ)) (b := 1) (C := |x - y|) fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs]
        have hcos : |Real.cos (s * x) - Real.cos (s * y)| ≤ |s * x - s * y| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (s * x) (s * y)
        calc
          |Real.cos (s * x) - Real.cos (s * y)| ≤ |s * x - s * y| := hcos
          _ = |s| * |x - y| := by rw [← mul_sub, abs_mul]
          _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right
              (by rw [abs_of_pos hs.1]; exact hs.2) (abs_nonneg _)
          _ = |x - y| := one_mul _
    simpa [Real.norm_eq_abs] using hbd
  have hfac : (Real.sinc x) ^ 2 - (Real.sinc y) ^ 2 =
      (Real.sinc x + Real.sinc y) * (Real.sinc x - Real.sinc y) := by ring
  rw [hfac, abs_mul]
  have hsum : |Real.sinc x + Real.sinc y| ≤ 2 := by
    calc
      |Real.sinc x + Real.sinc y| ≤ |Real.sinc x| + |Real.sinc y| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sinc_le_one x) (Real.abs_sinc_le_one y)
      _ = 2 := by norm_num
  calc
    |Real.sinc x + Real.sinc y| * |Real.sinc x - Real.sinc y|
      ≤ 2 * |x - y| := mul_le_mul hsum hsinc_lip (abs_nonneg _) (by norm_num)

/-- Global Lipschitz bound `|compactBump Δ t - compactBump Δ s| ≤ (2 / 3) √(2π) Δ² |t - s|`
for `Δ > 0` (used for the Riemann-sum discretization in Appendix A, `lem:implement_Af`). -/
theorem compactBump_lipschitz {Δ : ℝ} (hΔ : 0 < Δ) (t s : ℝ) :
    |compactBump Δ t - compactBump Δ s| ≤ (2 / 3) * Real.sqrt (2 * Real.pi) * Δ ^ 2 * |t - s| := by
  have hprod_lip : |compactBumpProd Δ t - compactBumpProd Δ s| ≤ Δ * |t - s| := by
    have hN_lip : ∀ N : ℕ, |compactBumpPartialProd Δ N t - compactBumpPartialProd Δ N s| ≤
        Δ * |t - s| := by
      intro N
      have hgen : ∀ k : ℕ,
          |∏ n ∈ Finset.range k, (Real.sinc (compactBumpSeq Δ n * t)) ^ 2 -
            ∏ n ∈ Finset.range k, (Real.sinc (compactBumpSeq Δ n * s)) ^ 2| ≤
          2 * (∑ n ∈ Finset.range k, compactBumpSeq Δ n) * |t - s| := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
          set P₁ := ∏ n ∈ Finset.range m, (Real.sinc (compactBumpSeq Δ n * t)) ^ 2
          set P₂ := ∏ n ∈ Finset.range m, (Real.sinc (compactBumpSeq Δ n * s)) ^ 2
          set q₁ := (Real.sinc (compactBumpSeq Δ m * t)) ^ 2
          set q₂ := (Real.sinc (compactBumpSeq Δ m * s)) ^ 2
          have hP₁ : |P₁| ≤ 1 := by
            rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
            exact Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ (sinc_sq_mem_Icc _).2)
          have hq₂ : |q₂| ≤ 1 := by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact (sinc_sq_mem_Icc _).2
          have hsplit : P₁ * q₁ - P₂ * q₂ = P₁ * (q₁ - q₂) + (P₁ - P₂) * q₂ := by ring
          rw [hsplit]
          calc
            |P₁ * (q₁ - q₂) + (P₁ - P₂) * q₂|
              ≤ |P₁ * (q₁ - q₂)| + |(P₁ - P₂) * q₂| := abs_add_le _ _
            _ = |P₁| * |q₁ - q₂| + |P₁ - P₂| * |q₂| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |q₁ - q₂| + |P₁ - P₂| * 1 := by gcongr
            _ ≤ 2 * |compactBumpSeq Δ m * t - compactBumpSeq Δ m * s| +
                  2 * (∑ n ∈ Finset.range m, compactBumpSeq Δ n) * |t - s| := by
                rw [one_mul, mul_one]
                exact add_le_add (abs_sinc_sq_sub_le _ _) ih
            _ = 2 * (∑ n ∈ Finset.range m, compactBumpSeq Δ n + compactBumpSeq Δ m) * |t - s| := by
                rw [← mul_sub, abs_mul, abs_of_pos (compactBumpSeq_pos hΔ m)]
                ring
      calc
        |compactBumpPartialProd Δ N t - compactBumpPartialProd Δ N s|
          ≤ 2 * (∑ n ∈ Finset.range (N + 1), compactBumpSeq Δ n) * |t - s| := hgen (N + 1)
        _ ≤ Δ * |t - s| := by
            gcongr
            exact (two_mul_sum_compactBumpSeq_lt hΔ N).le
    have htend : Filter.Tendsto
        (fun N : ℕ ↦ |compactBumpPartialProd Δ N t - compactBumpPartialProd Δ N s|)
        Filter.atTop (nhds |compactBumpProd Δ t - compactBumpProd Δ s|) :=
      ((tendsto_compactBumpPartialProd Δ t).sub (tendsto_compactBumpPartialProd Δ s)).abs
    exact le_of_tendsto' htend hN_lip
  have hbd := compactBumpConst_bounds hΔ
  unfold compactBump
  rw [← mul_sub, abs_mul, abs_of_pos hbd.1]
  calc
    compactBumpConst Δ * |compactBumpProd Δ t - compactBumpProd Δ s|
      ≤ ((2 / 3) * Real.sqrt (2 * Real.pi) * Δ) * (Δ * |t - s|) :=
        mul_le_mul hbd.2.2 hprod_lip (abs_nonneg _) (by positivity)
    _ = (2 / 3) * Real.sqrt (2 * Real.pi) * Δ ^ 2 * |t - s| := by ring

end InfiniteProduct

end Papers.arxiv_2512_10247
