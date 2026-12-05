module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2507_23500.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Claim 1 and Exact Harmonic Bounds for the `2e`-Approximation

This module formalizes Claim 1 (`claim:alpha_sum`, `main.tex`, lines 436–441 and Appendix proof,
lines 1113–1141), establishing exact non-asymptotic bounds for monotone subadditive sequences
`α : ℕ → ℝ` weighted by `1 / (t - 1)`.

As noted in `Papers/arxiv_2507_23500/README.md` (`## Formalization Notes`), the true subadditivity
property satisfied by `α_t(i) = E[v_i(O_i^*, s_{A^t}) | i ∈ A^t]` in the proof of Theorem 1
(`main.tex`, line 433) is `α_n ≤ α_t + α_{n - t + 1}` rather than `α_n ≤ α_t + α_{n - t}` (we
include an explicit `n = 3` counterexample to the latter). We prove the exact `1/2` and `1/(2e)`
bounds under **both** hypotheses, giving an exact non-asymptotic `2e`-approximation with zero
asymptotic error term for all `n ≥ 3`.

## Main definitions

* `Papers.arxiv_2507_23500.stepProfile`: symmetric step-function extreme points `s^(r)`.
* `Papers.arxiv_2507_23500.stepWeightedSum`: harmonic sum `∑_{t=k+1}^n s^(r)_t / (t - 1)`.

## Main results

* `Papers.arxiv_2507_23500.harmonic_ge_log_trapezoid`: exact trapezoid lower bound
  `log (n / k) + 1 / (2 k) - 1 / (2 n) ≤ ∑_{u=k}^{n-1} 1 / u`.
* `Papers.arxiv_2507_23500.claim_alpha_sum_half`: `α n / 2 ≤ ∑_{t=k+1}^n α t / (t - 1)` for all
  `n ≥ 3` under `α n ≤ α t + α (n + 1 - t)`.
* `Papers.arxiv_2507_23500.claim_alpha_sum_2e`: `(k / n) * ∑_{t=k+1}^n α t / (t - 1) ≥ α n / (2e)`
  for all `n ≥ 3` with `n ≠ 5` under `α n ≤ α t + α (n + 1 - t)`.
* `Papers.arxiv_2507_23500.claim_alpha_sum_2e_five`: exact `n = 5` bound using 5-singleton
  subadditivity `α 5 ≤ 5 * α 2`.
* `Papers.arxiv_2507_23500.claim_alpha_sum_literal_2e`: exact `2e` bound for all `n ≥ 3` under
  the literal Claim 1 hypothesis `α n ≤ α t + α (n - t)`.
* `Papers.arxiv_2507_23500.counterexample_alpha_subadd_index`: `n = 3` additive-over-signals
  counterexample to `α_3(i) ≤ α_2(i) + α_1(i)`.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset

section AnalyticBounds

/-- Elementary trapezoid inequality for the logarithm: for `0 ≤ x < 1`,
`log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x ^ 2)`. -/
private theorem log_ratio_le_trapezoid {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x ^ 2) := by
  let g : ℝ → ℝ := fun y => 2 * y / (1 - y ^ 2) - Real.log (1 + y) + Real.log (1 - y)
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt g (4 * y ^ 2 / (1 - y ^ 2) ^ 2) y := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 hx1
    have h1p : 1 + y ≠ 0 := by linarith
    have h1m : 1 - y ≠ 0 := by linarith
    have h1sq : 1 - y ^ 2 ≠ 0 := by nlinarith
    have d1 : HasDerivAt (fun z => 2 * z) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have d2 : HasDerivAt (fun z : ℝ => (1 : ℝ) - z ^ 2) (-(2 * y)) y := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      have hsub := (hasDerivAt_const y (1 : ℝ)).sub hsq
      convert hsub using 1
      ring
    have dq : HasDerivAt (fun z => 2 * z / (1 - z ^ 2))
        ((2 * (1 - y ^ 2) - 2 * y * (-(2 * y))) / (1 - y ^ 2) ^ 2) y :=
      d1.div d2 h1sq
    have dl1 : HasDerivAt (fun z => Real.log (1 + z)) (1 / (1 + y)) y := by
      have h := ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).log h1p
      simpa using h
    have dl2 : HasDerivAt (fun z => Real.log (1 - z)) ((-1) / (1 - y)) y := by
      have h := ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).log h1m
      simpa using h
    have dcomb := (dq.sub dl1).add dl2
    convert dcomb using 1
    field_simp [h1p, h1m, h1sq]
    ring
  have hcont : ContinuousOn g (Set.Icc 0 x) :=
    fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont
    · intro y hy
      exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hderiv y (interior_subset hy)).deriv]
      positivity
  have h0x : g 0 ≤ g x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hg0 : g 0 = 0 := by simp [g]
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  dsimp only [g] at h0x hg0
  linarith

/-- For any positive integer `u`, `log ((u + 1) / u) ≤ (1 / u + 1 / (u + 1)) / 2`. -/
theorem log_succ_div_le_trapezoid {u : ℕ} (hu : 1 ≤ u) :
    Real.log (((u + 1 : ℕ) : ℝ) / (u : ℝ)) ≤
      (1 / (u : ℝ) + 1 / ((u + 1 : ℕ) : ℝ)) / 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.2 (by omega)
  have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  let x : ℝ := 1 / (2 * (u : ℝ) + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    dsimp only [x]
    rw [div_lt_one (by linarith)]
    linarith
  have hbound := log_ratio_le_trapezoid hx0 hx1
  have hratio : (1 + x) / (1 - x) = ((u + 1 : ℕ) : ℝ) / (u : ℝ) := by
    dsimp only [x]
    push_cast
    field_simp [hu_pos.ne']
    ring
  have hrhs : 2 * x / (1 - x ^ 2) = (1 / (u : ℝ) + 1 / ((u + 1 : ℕ) : ℝ)) / 2 := by
    dsimp only [x]
    push_cast
    have h2u1 : (2 * (u : ℝ) + 1) ≠ 0 := by linarith
    have hu1_ne : ((u : ℝ) + 1) ≠ 0 := by linarith
    have h1mx : 1 - (1 / (2 * (u : ℝ) + 1)) ^ 2 =
        4 * (u : ℝ) * ((u : ℝ) + 1) / (2 * (u : ℝ) + 1) ^ 2 := by
      field_simp [h2u1]
      ring
    rw [h1mx]
    field_simp [hu_pos.ne', hu1_ne, h2u1]
    ring
  rw [← hratio, ← hrhs]
  exact hbound

/-- Exact trapezoid lower bound on harmonic sums: for `1 ≤ k ≤ n`,
`log (n / k) + 1 / (2 k) - 1 / (2 n) ≤ ∑ u ∈ Ico k n, 1 / u`. -/
theorem harmonic_ge_log_trapezoid {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.log ((n : ℝ) / (k : ℝ)) + 1 / (2 * (k : ℝ)) - 1 / (2 * (n : ℝ)) ≤
      ∑ u ∈ Finset.Ico k n, (1 : ℝ) / (u : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hkm : k ≤ m := Nat.lt_succ_iff.1 hlt
      have hm1 : 1 ≤ m := le_trans hk hkm
      have ihm := ih hkm
      have hstep := log_succ_div_le_trapezoid hm1
      rw [Finset.sum_Ico_succ_top hkm]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hlog_add : Real.log (((m + 1 : ℕ) : ℝ) / (k : ℝ)) =
          Real.log ((m : ℝ) / (k : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        rw [← Real.log_mul (div_pos hm_pos hk_pos).ne' (div_pos hm1_pos hm_pos).ne']
        congr 1
        field_simp [hm_pos.ne', hk_pos.ne']
      rw [hlog_add]
      have hhalves : (1 / (m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ)) / 2 -
          1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      linarith

/-- `log 2` lower bound from `e < 2.72 < 2 ^ (3/2)`? Even simpler: `log 2 > 0.69` from
`exp (69/100) < 2` or `Real.log_two_gt_d9`! -/
private theorem log_two_gt_0693 : (693 / 1000 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Helper bound for `r = 1`: for all `n ≥ 6` and `k = ⌊n / e⌋₊`,
`1 / (2 * e) ≤ (k / n) * ((1 / 2) * ∑_{u=k}^{n-1} (1 / u) + 1 / (2 * (n - 1)))`. -/
private theorem corner_r1_ge_inv_2e {n : ℕ} (hn : 6 ≤ n) :
    let k := Nat.floor ((n : ℝ) / Real.exp 1)
    1 / (2 * Real.exp 1) ≤
      ((k : ℝ) / (n : ℝ)) *
        ((1 / 2) * (∑ u ∈ Finset.Ico k n, (1 : ℝ) / (u : ℝ)) +
          1 / (2 * ((n - 1 : ℕ) : ℝ))) := by
  intro k
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hdiv_ge : (2 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
    rw [le_div_iff₀ he_pos]
    have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hk_ge2 : 2 ≤ k := by
    exact Nat.le_floor hdiv_ge
  have hk1 : 1 ≤ k := by omega
  have hk_le_div : (k : ℝ) ≤ (n : ℝ) / Real.exp 1 :=
    Nat.floor_le (div_nonneg hn_pos.le he_pos.le)
  have hk_gt_div : (n : ℝ) / Real.exp 1 - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.exp 1)]
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := hk_le_div.trans (div_le_self hn_pos.le (by linarith))
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have htrap := harmonic_ge_log_trapezoid hk1 hkn
  -- Lower bound `1 / (2 * (n - 1)) ≥ 1 / (2 * n)` and combine with trapezoid.
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hinv_ge : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsum_lb : (1 / 2) * Real.log ((n : ℝ) / (k : ℝ)) + 1 / (4 * (k : ℝ)) + 1 / (4 * (n : ℝ)) ≤
      (1 / 2) * (∑ u ∈ Finset.Ico k n, (1 : ℝ) / (u : ℝ)) +
        1 / (2 * ((n - 1 : ℕ) : ℝ)) := by
    have h4k : (1 / 2 : ℝ) * (1 / (2 * (k : ℝ))) = 1 / (4 * (k : ℝ)) := by ring
    have h4n : (1 / 2 : ℝ) * (1 / (2 * (n : ℝ))) = 1 / (4 * (n : ℝ)) := by ring
    linarith
  -- Let `y = n / (k * e) ≥ 1`. Then `log (n / k) = 1 + log y ≥ 2 - 1 / y`.
  let y : ℝ := (n : ℝ) / ((k : ℝ) * Real.exp 1)
  have hy_ge1 : 1 ≤ y := by
    dsimp only [y]
    rw [le_div_iff₀ (by positivity)]
    have : (k : ℝ) * Real.exp 1 ≤ (n : ℝ) := (le_div_iff₀ he_pos).1 hk_le_div
    linarith
  have hy_pos : 0 < y := by linarith
  have hlog_inv_y : Real.log (y⁻¹) ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hy_pos)
  rw [Real.log_inv] at hlog_inv_y
  have hlog_nk : Real.log ((n : ℝ) / (k : ℝ)) = 1 + Real.log y := by
    have hsplit : (n : ℝ) / (k : ℝ) = Real.exp 1 * y := by
      dsimp only [y]; field_simp [hk_pos.ne', he_pos.ne']
    rw [hsplit, Real.log_mul he_pos.ne' hy_pos.ne', Real.log_exp]
  -- Hence `(k / n) * (1/2 * log(n/k) + 1/(4k)) ≥ 1/(2e) * (1 - (1 - 1/y)^2) + 1/(4n)`!
  have hkn_eq : (k : ℝ) / (n : ℝ) = 1 / (Real.exp 1 * y) := by
    dsimp only [y]; field_simp [hn_pos.ne', hk_pos.ne', he_pos.ne']
  have h1my : 1 - y⁻¹ = 1 - (k : ℝ) * Real.exp 1 / (n : ℝ) := by
    dsimp only [y]; field_simp [hn_pos.ne', hk_pos.ne', he_pos.ne']
  have h1my_nonneg : 0 ≤ 1 - y⁻¹ := by
    have : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy_ge1
    linarith
  have h1my_lt : 1 - y⁻¹ < Real.exp 1 / (n : ℝ) := by
    rw [h1my]
    have hke : (n : ℝ) - Real.exp 1 < (k : ℝ) * Real.exp 1 := by
      have := mul_lt_mul_of_pos_right hk_gt_div he_pos
      have hcancel : ((n : ℝ) / Real.exp 1 - 1) * Real.exp 1 = (n : ℝ) - Real.exp 1 := by
        field_simp [he_pos.ne']
      linarith
    rw [sub_lt_iff_lt_add, ← add_div]
    rw [lt_div_iff₀ hn_pos]
    linarith
  have hsq_lt : (1 - y⁻¹) ^ 2 < (Real.exp 1 / (n : ℝ)) ^ 2 := by
    nlinarith [h1my_nonneg, h1my_lt]
  have hlog_term : 1 / (2 * Real.exp 1) - (1 / (2 * Real.exp 1)) * (1 - y⁻¹) ^ 2 ≤
      ((k : ℝ) / (n : ℝ)) * ((1 / 2) * Real.log ((n : ℝ) / (k : ℝ))) := by
    rw [hkn_eq, hlog_nk]
    have hid : 1 / (2 * Real.exp 1) - (1 / (2 * Real.exp 1)) * (1 - y⁻¹) ^ 2 =
        1 / (Real.exp 1 * y) * ((1 / 2) * (1 + (1 - y⁻¹))) := by
      field_simp [he_pos.ne', hy_pos.ne']
      ring
    rw [hid]
    have hge : 1 + (1 - y⁻¹) ≤ 1 + Real.log y := by linarith
    have hfac : 0 ≤ 1 / (Real.exp 1 * y) * (1 / 2) := by positivity
    nlinarith
  have herr_le : (1 / (2 * Real.exp 1)) * (1 - y⁻¹) ^ 2 ≤ 1 / (4 * (n : ℝ)) := by
    have h1 : (1 / (2 * Real.exp 1)) * (1 - y⁻¹) ^ 2 ≤
        (1 / (2 * Real.exp 1)) * (Real.exp 1 / (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_lt.le (by positivity)
    have h2 : (1 / (2 * Real.exp 1)) * (Real.exp 1 / (n : ℝ)) ^ 2 =
        Real.exp 1 / (2 * (n : ℝ) ^ 2) := by
      field_simp [he_pos.ne', hn_pos.ne']
    have h3 : Real.exp 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    linarith
  have hkn_quarter : ((k : ℝ) / (n : ℝ)) * (1 / (4 * (k : ℝ)) + 1 / (4 * (n : ℝ))) ≥
      1 / (4 * (n : ℝ)) := by
    have hq : ((k : ℝ) / (n : ℝ)) * (1 / (4 * (k : ℝ))) = 1 / (4 * (n : ℝ)) := by
      field_simp [hk_pos.ne', hn_pos.ne']
    have hpos2 : 0 ≤ ((k : ℝ) / (n : ℝ)) * (1 / (4 * (n : ℝ))) := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_lb (div_nonneg hk_pos.le hn_pos.le)
  linarith

/-- Exact identity for the midpoint step sum `r = n / 2` (for both even and odd `n ≥ 2`):
it equals `∑ u ∈ Ico (n / 2) (2 * (n / 2)), 1 / u`, which is strictly at least `log 2`. -/
private theorem harmonic_half_ge_log_two {m : ℕ} (hm : 1 ≤ m) :
    Real.log 2 ≤ ∑ u ∈ Finset.Ico m (2 * m), (1 : ℝ) / (u : ℝ) := by
  have htrap := harmonic_ge_log_trapezoid hm (by omega : m ≤ 2 * m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hratio : ((2 * m : ℕ) : ℝ) / (m : ℝ) = 2 := by
    push_cast; field_simp [hm_pos.ne']
  rw [hratio] at htrap
  have hdiff : 0 ≤ 1 / (2 * (m : ℝ)) - 1 / (2 * ((2 * m : ℕ) : ℝ)) := by
    push_cast
    have : 1 / (2 * (2 * (m : ℝ))) ≤ 1 / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  linarith

end AnalyticBounds

section StepReduction

/-- Symmetric extreme-point step profile `s^(r)` on `{1, ..., n}` (`1 ≤ r ≤ n / 2`):
`0` for `t ≤ r`, `1 / 2` for `r < t ≤ n - r`, and `1` for `t > n - r`. -/
@[expose] noncomputable def stepProfile (n r t : ℕ) : ℝ :=
  if t ≤ r then 0 else if t ≤ n - r then (1 / 2 : ℝ) else 1

/-- Harmonic-weighted sum of the step profile `s^(r)` over `t ∈ [k + 1, n]`. -/
@[expose] noncomputable def stepWeightedSum (n k r : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (k + 1) n, stepProfile n r t / ((t - 1 : ℕ) : ℝ)

/-- Convex-combination reduction: for any `n ≥ 2`, `1 ≤ k < n`, and monotone nonnegative
`α : ℕ → ℝ` satisfying `α n ≤ α t + α (n + 1 - t)` for all `t ∈ [1, n]`, the weighted sum
`∑_{t=k+1}^n α t / (t - 1)` is bounded below by `α n * min_{1 ≤ r ≤ n/2} stepWeightedSum n k r`. -/
theorem alpha_sum_ge_min_stepWeightedSum {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    {α : ℕ → ℝ} (hnonneg : ∀ t ∈ Finset.Icc 1 n, 0 ≤ α t)
    (hmono : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → α t₁ ≤ α t₂)
    (hsub : ∀ t ∈ Finset.Icc 1 n, α n ≤ α t + α (n + 1 - t))
    {L : ℝ} (hL : ∀ r ∈ Finset.Icc 1 (n / 2), L ≤ stepWeightedSum n k r) :
    α n * L ≤ ∑ t ∈ Finset.Icc (k + 1) n, α t / ((t - 1 : ℕ) : ℝ) := by
  have han_nn : 0 ≤ α n := hnonneg n (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  rcases eq_or_lt_of_le han_nn with han0 | han_pos
  · rw [← han0, zero_mul]
    refine Finset.sum_nonneg fun t ht => ?_
    have ht1 : 1 ≤ t := by rw [Finset.mem_Icc] at ht; omega
    have htn : t ≤ n := (Finset.mem_Icc.1 ht).2
    exact div_nonneg (hnonneg t (Finset.mem_Icc.2 ⟨ht1, htn⟩)) (Nat.cast_nonneg _)
  -- Normalize `β t = α t / α n ∈ [0, 1]` and symmetrize to `γ t ≤ β t` with `γ t + γ (n+1-t) = 1`.
  let M := n / 2
  have hM1 : 1 ≤ M := by omega
  let β : ℕ → ℝ := fun t => α t / α n
  have hβn : β n = 1 := div_self han_pos.ne'
  have hβ_mono : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → β t₁ ≤ β t₂ := fun t₁ t₂ h1 h12 h2 =>
    div_le_div_of_nonneg_right (hmono t₁ t₂ h1 h12 h2) han_pos.le
  have hβ_sub : ∀ t ∈ Finset.Icc 1 n, 1 ≤ β t + β (n + 1 - t) := by
    intro t ht
    dsimp only [β]
    rw [← add_div, one_le_div han_pos]
    exact hsub t ht
  have hβ_le1 : ∀ t, 1 ≤ t → t ≤ n → β t ≤ 1 := fun t h1 h2 => by
    rw [← hβn]; exact hβ_mono t n h1 h2 le_rfl
  let γ : ℕ → ℝ := fun t =>
    if t ≤ M then 1 - β (n + 1 - t)
    else if t ≤ n - M then (1 / 2 : ℝ)
    else β t
  have hγ_le_β : ∀ t ∈ Finset.Icc 1 n, γ t ≤ β t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    dsimp only [γ]
    split_ifs with h1 h2
    · linarith [hβ_sub t (Finset.mem_Icc.2 ht)]
    · -- Only possible when `n` is odd and `t = M + 1 = n + 1 - t`.
      have heq : n + 1 - t = t := by omega
      have hs := hβ_sub t (Finset.mem_Icc.2 ht)
      rw [heq] at hs
      linarith
    · exact le_rfl
  have hγ_mid : (1 / 2 : ℝ) ≤ β (n + 1 - M) := by
    have hsubM := hβ_sub M (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hle := hβ_mono M (n + 1 - M) (by omega) (by omega) (by omega)
    linarith
  -- Define nonnegative convex weights `c r` on `r ∈ Icc 1 M` summing to `1` such that
  -- `γ t = ∑ r ∈ Icc 1 M, c r * stepProfile n r t` for all `t ∈ Icc 1 n`!
  let c : ℕ → ℝ := fun r =>
    if r < M then 2 * (β (n + 1 - r) - β (n - r))
    else 2 * (β (n + 1 - M) - 1 / 2)
  have hc_nn : ∀ r ∈ Finset.Icc 1 M, 0 ≤ c r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    dsimp only [c]
    split_ifs with hlt
    · have := hβ_mono (n - r) (n + 1 - r) (by omega) (by omega) (by omega)
      linarith
    · linarith
  -- Telescoping helper: for `1 ≤ a ≤ M`, `∑ r ∈ Icc a M, c r = 2 * β (n + 1 - a) - 1`.
  have htail : ∀ a, 1 ≤ a → a ≤ M →
      ∑ r ∈ Finset.Icc a M, c r = 2 * β (n + 1 - a) - 1 := by
    intro a ha1 haM
    -- Induct on `d = M - a`!
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le haM
    induction d generalizing a with
    | zero =>
      have haeq : a = M := by omega
      subst haeq
      simp only [Finset.Icc_self, Finset.sum_singleton, c, lt_self_iff_false, ↓reduceIte]
      ring
    | succ d' ih =>
      have halt : a < M := by omega
      have hsplit : Finset.Icc a M = insert a (Finset.Icc (a + 1) M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : a ∉ Finset.Icc (a + 1) M := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih (a + 1) (by omega) (by omega) (by omega)
      rw [hih]
      simp only [c, halt, ↓reduceIte]
      have hsub_eq : n + 1 - (a + 1) = n - a := by omega
      rw [hsub_eq]
      ring
  have hc_sum : ∑ r ∈ Finset.Icc 1 M, c r = 1 := by
    have h1 := htail 1 le_rfl hM1
    have hsub1 : n + 1 - 1 = n := by omega
    rw [hsub1, hβn] at h1
    linarith
  -- Key identity: `γ t = ∑ r ∈ Icc 1 M, c r * stepProfile n r t` for all `t ∈ Icc 1 n`!
  have hγ_repr : ∀ t ∈ Finset.Icc 1 n,
      γ t = ∑ r ∈ Finset.Icc 1 M, c r * stepProfile n r t := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_cases htM : t ≤ M
    · -- `t ≤ M`: `stepProfile n r t = 0` for `t ≤ r` and `1/2` for `r < t` (since `t ≤ M ≤ n - r`).
      have hval : ∀ r ∈ Finset.Icc 1 M,
          c r * stepProfile n r t = if r < t then c r * (1 / 2) else 0 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        unfold stepProfile
        by_cases hrt : r < t
        · have h1 : ¬ (t ≤ r) := by omega
          have h2 : t ≤ n - r := by omega
          simp [hrt, h1, h2]
        · have h1 : t ≤ r := by omega
          simp [hrt, h1]
      rw [Finset.sum_congr rfl hval]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      -- `∑_{r < t} c r = ∑_{r ∈ [1, M]} c r - ∑_{r ∈ [t, M]} c r = 1 - (2 β(n + 1 - t) - 1)`
      have hpart : (Finset.Icc 1 M).filter (fun r => r < t) = Finset.Icc 1 M \ Finset.Icc t M := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff]; omega
      have hsub_icc : Finset.Icc t M ⊆ Finset.Icc 1 M :=
        Finset.Icc_subset_Icc ht.1 le_rfl
      rw [hpart, Finset.sum_sdiff_eq_sub hsub_icc, hc_sum, htail t ht.1 htM]
      simp only [γ, htM, ↓reduceIte]
      ring
    · by_cases htmid : t ≤ n - M
      · -- Odd middle element `t = M + 1 = n - M`: `stepProfile n r t = 1/2` for all `r ∈ [1, M]`.
        have hval : ∀ r ∈ Finset.Icc 1 M, c r * stepProfile n r t = c r * (1 / 2) := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          unfold stepProfile
          have h1 : ¬ (t ≤ r) := by omega
          have h2 : t ≤ n - r := by omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hval, ← Finset.sum_mul, hc_sum]
        simp only [γ, htM, htmid, ↓reduceIte]
        ring
      · -- Upper half `t > n - M`: `stepProfile` is `1` for `r ≥ n + 1 - t` and `1/2` below.
        have ha1 : 1 ≤ n + 1 - t := by omega
        have haM : n + 1 - t ≤ M := by omega
        have hval : ∀ r ∈ Finset.Icc 1 M,
            c r * stepProfile n r t =
              c r * (1 / 2) + if n + 1 - t ≤ r then c r * (1 / 2) else 0 := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          unfold stepProfile
          have h1 : ¬ (t ≤ r) := by omega
          by_cases hge : n + 1 - t ≤ r
          · have h2 : ¬ (t ≤ n - r) := by omega
            simp only [h1, h2, hge, ↓reduceIte]
            ring
          · have h2 : t ≤ n - r := by omega
            simp only [h1, h2, hge, ↓reduceIte]
            ring
        rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, ← Finset.sum_mul, hc_sum,
          ← Finset.sum_filter, ← Finset.sum_mul]
        have hfilt : (Finset.Icc 1 M).filter (fun r => n + 1 - t ≤ r) =
            Finset.Icc (n + 1 - t) M := by
          ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt, htail (n + 1 - t) ha1 haM]
        have hinv : n + 1 - (n + 1 - t) = t := by omega
        rw [hinv]
        simp only [γ, htM, htmid, ↓reduceIte]
        ring
  -- Now finish: `L ≤ ∑ c r * stepWeightedSum n k r = ∑ γ t / (t - 1) ≤ ∑ β t / (t - 1)`!
  have h1 : L ≤ ∑ r ∈ Finset.Icc 1 M, c r * stepWeightedSum n k r := by
    calc
      L = (∑ r ∈ Finset.Icc 1 M, c r) * L := by rw [hc_sum, one_mul]
      _ = ∑ r ∈ Finset.Icc 1 M, c r * L := Finset.sum_mul _ _ _
      _ ≤ ∑ r ∈ Finset.Icc 1 M, c r * stepWeightedSum n k r :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hL r hr) (hc_nn r hr)
  have h2 : ∑ r ∈ Finset.Icc 1 M, c r * stepWeightedSum n k r =
      ∑ t ∈ Finset.Icc (k + 1) n, γ t / ((t - 1 : ℕ) : ℝ) := by
    simp only [stepWeightedSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht1n : t ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc] at ht ⊢; omega
    rw [hγ_repr t ht1n, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  have h3 : ∑ t ∈ Finset.Icc (k + 1) n, γ t / ((t - 1 : ℕ) : ℝ) ≤
      ∑ t ∈ Finset.Icc (k + 1) n, β t / ((t - 1 : ℕ) : ℝ) := by
    refine Finset.sum_le_sum fun t ht => ?_
    have ht1n : t ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc] at ht ⊢; omega
    exact div_le_div_of_nonneg_right (hγ_le_β t ht1n) (Nat.cast_nonneg _)
  have h4 : ∑ t ∈ Finset.Icc (k + 1) n, β t / ((t - 1 : ℕ) : ℝ) =
      (∑ t ∈ Finset.Icc (k + 1) n, α t / ((t - 1 : ℕ) : ℝ)) / α n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => by dsimp only [β]; ring
  have hLle : L ≤ (∑ t ∈ Finset.Icc (k + 1) n, α t / ((t - 1 : ℕ) : ℝ)) / α n := by
    linarith
  have := (le_div_iff₀ han_pos).1 hLle
  linarith

/-- Explicit formula for `stepWeightedSum n k 1` when `1 ≤ k < n`. -/
theorem stepWeightedSum_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    stepWeightedSum n k 1 =
      (1 / 2 : ℝ) * (∑ u ∈ Finset.Ico k n, (1 : ℝ) / (u : ℝ)) +
        1 / (2 * ((n - 1 : ℕ) : ℝ)) := by
  unfold stepWeightedSum
  have hsplit : Finset.Icc (k + 1) n = insert n (Finset.Ico (k + 1) n) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot : n ∉ Finset.Ico (k + 1) n := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have htop : stepProfile n 1 n = 1 := by
    unfold stepProfile
    have h1 : ¬ (n ≤ 1) := by omega
    have h2 : ¬ (n ≤ n - 1) := by omega
    simp [h1, h2]
  rw [htop]
  have hmid : ∑ t ∈ Finset.Ico (k + 1) n, stepProfile n 1 t / ((t - 1 : ℕ) : ℝ) =
      (1 / 2 : ℝ) * ∑ u ∈ Finset.Ico k (n - 1), (1 : ℝ) / (u : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
    · intro t₁ h1 t₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
    · intro u hu; refine ⟨u + 1, ?_, by omega⟩
      simp only [Finset.mem_Ico] at hu ⊢; omega
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      have hp : stepProfile n 1 t = 1 / 2 := by
        unfold stepProfile
        have h1 : ¬ (t ≤ 1) := by omega
        have h2 : t ≤ n - 1 := by omega
        simp [h1, h2]
      rw [hp]; ring
  rw [hmid]
  have hIco : Finset.Ico k n = insert (n - 1) (Finset.Ico k (n - 1)) := by
    ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot2 : n - 1 ∉ Finset.Ico k (n - 1) := by simp
  rw [hIco, Finset.sum_insert hnot2]
  ring

/-- Explicit formula for `stepWeightedSum n k (n / 2)` when `1 ≤ k ≤ n / 2` and `n ≥ 2`:
it equals `∑ u ∈ Ico (n / 2) (2 * (n / 2)), 1 / u`. -/
theorem stepWeightedSum_half {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    stepWeightedSum n k (n / 2) =
      ∑ u ∈ Finset.Ico (n / 2) (2 * (n / 2)), (1 : ℝ) / (u : ℝ) := by
  unfold stepWeightedSum
  let m := n / 2
  have hm : 1 ≤ m := by omega
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · -- Even `n = 2 * r`, `m = r`.
    have hm_eq : m = r := by omega
    have hzero : ∀ t ∈ Finset.Icc (k + 1) (2 * r),
        stepProfile (2 * r) r t / ((t - 1 : ℕ) : ℝ) =
          if r + 1 ≤ t then 1 / ((t - 1 : ℕ) : ℝ) else 0 := by
      intro t _
      unfold stepProfile
      by_cases h : r + 1 ≤ t
      · have h1 : ¬ (t ≤ r) := by omega
        have h2 : ¬ (t ≤ 2 * r - r) := by omega
        simp [h, h1, h2]
      · have h1 : t ≤ r := by omega
        simp [h, h1]
    have hhalf : (2 * r) / 2 = r := by omega
    rw [hhalf]
    rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
    have hfilt : (Finset.Icc (k + 1) (2 * r)).filter (fun t => r + 1 ≤ t) =
        Finset.Icc (r + 1) (2 * r) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega
    · intro t₁ h1 t₂ h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
    · intro u hu; refine ⟨u + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hu ⊢; omega
    · intro _ _; rfl
  · -- Odd `n = 2 * r + 1`, `m = r`.
    have hhalf : (2 * r + 1) / 2 = r := by omega
    rw [hhalf]
    have hzero : ∀ t ∈ Finset.Icc (k + 1) (2 * r + 1),
        stepProfile (2 * r + 1) r t / ((t - 1 : ℕ) : ℝ) =
          if t = r + 1 then (1 / 2 : ℝ) / (r : ℝ)
          else if r + 2 ≤ t then 1 / ((t - 1 : ℕ) : ℝ) else 0 := by
      intro t _
      unfold stepProfile
      by_cases heq : t = r + 1
      · subst heq
        have h1 : ¬ (r + 1 ≤ r) := by omega
        have h2 : r + 1 ≤ 2 * r + 1 - r := by omega
        simp [h1, h2]
      · by_cases hge : r + 2 ≤ t
        · have h1 : ¬ (t ≤ r) := by omega
          have h2 : ¬ (t ≤ 2 * r + 1 - r) := by omega
          simp [heq, hge, h1, h2]
        · have h1 : t ≤ r := by omega
          simp [heq, hge, h1]
    rw [Finset.sum_congr rfl hzero]
    -- Split off `t = r + 1` and `t = 2 * r + 1`, noting `1/(2r) + 1/(2r) = 1/r`!
    have hmem_r1 : r + 1 ∈ Finset.Icc (k + 1) (2 * r + 1) := by
      rw [Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmem_r1]
    simp only [↓reduceIte]
    have hrest : ∑ t ∈ (Finset.Icc (k + 1) (2 * r + 1)).erase (r + 1),
        (if t = r + 1 then (1 / 2 : ℝ) / (r : ℝ)
          else if r + 2 ≤ t then 1 / ((t - 1 : ℕ) : ℝ) else 0) =
        ∑ t ∈ Finset.Icc (r + 2) (2 * r + 1), 1 / ((t - 1 : ℕ) : ℝ) := by
      have hcongr : ∀ t ∈ (Finset.Icc (k + 1) (2 * r + 1)).erase (r + 1),
          (if t = r + 1 then (1 / 2 : ℝ) / (r : ℝ)
            else if r + 2 ≤ t then 1 / ((t - 1 : ℕ) : ℝ) else 0) =
          if r + 2 ≤ t then 1 / ((t - 1 : ℕ) : ℝ) else 0 := by
        intro t ht
        have hne : t ≠ r + 1 := (Finset.mem_erase.1 ht).1
        simp [hne]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [hrest]
    have htop_mem : 2 * r + 1 ∈ Finset.Icc (r + 2) (2 * r + 1) ∨ r = 0 := by
      by_cases hr : r = 0
      · exact Or.inr hr
      · left; rw [Finset.mem_Icc]; omega
    have hr1 : 1 ≤ r := by omega
    have hsplit_top : Finset.Icc (r + 2) (2 * r + 1) =
        insert (2 * r + 1) (Finset.Ico (r + 2) (2 * r + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_top, Finset.sum_insert (by simp)]
    have hshift : ∑ t ∈ Finset.Ico (r + 2) (2 * r + 1), (1 : ℝ) / ((t - 1 : ℕ) : ℝ) =
        ∑ u ∈ Finset.Ico (r + 1) (2 * r), (1 : ℝ) / (u : ℝ) := by
      refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
      · intro t₁ h1 t₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
      · intro u hu; refine ⟨u + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico] at hu ⊢; omega
      · intro _ _; rfl
    rw [hshift]
    have hIco_r : Finset.Ico r (2 * r) = insert r (Finset.Ico (r + 1) (2 * r)) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco_r, Finset.sum_insert (by simp)]
    have h2r : (2 * r + 1 - 1 : ℕ) = 2 * r := by omega
    rw [h2r]
    push_cast
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr1
    field_simp [hr_pos.ne']
    ring

/-- Monotonicity of `stepWeightedSum n k r`:
- increasing on `1 ≤ r ≤ k`,
- decreasing on `k ≤ r ≤ n / 2`.
Hence for all `r ∈ [1, n / 2]`,
`min (stepWeightedSum n k 1) (stepWeightedSum n k (n / 2)) ≤ stepWeightedSum n k r`! -/
theorem min_corners_le_stepWeightedSum {n k r : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hr1 : 1 ≤ r) (hr_half : r ≤ n / 2) :
    min (stepWeightedSum n k 1) (stepWeightedSum n k (n / 2)) ≤ stepWeightedSum n k r := by
  by_cases hrk : r ≤ k
  · -- For `1 ≤ r ≤ k`, `stepProfile n 1 t ≤ stepProfile n r t` for all `t ≥ k + 1`!
    refine (min_le_left _ _).trans ?_
    refine Finset.sum_le_sum fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    unfold stepProfile
    have h1 : ¬ (t ≤ 1) := by omega
    have hr_not : ¬ (t ≤ r) := by omega
    simp only [h1, hr_not, ↓reduceIte]
    split_ifs with ha hb
    · exact le_rfl
    · norm_num
    · omega
    · exact le_rfl
  · -- For `k ≤ r ≤ n / 2`, `stepWeightedSum n k (r + 1) ≤ stepWeightedSum n k r` for `r < n / 2`.
    refine (min_le_right _ _).trans ?_
    have hdec : ∀ s, k ≤ s → s < n / 2 → stepWeightedSum n k (s + 1) ≤ stepWeightedSum n k s := by
      intro s hks hs_lt
      unfold stepWeightedSum
      -- Compare termwise: `s + 1` drops by `1/2` at `t = s + 1`, rises by `1/2` at `t = n - s`,
      -- and agrees everywhere else!
      have hm1 : s + 1 ∈ Finset.Icc (k + 1) n := by rw [Finset.mem_Icc]; omega
      have hm2 : n - s ∈ Finset.Icc (k + 1) n := by rw [Finset.mem_Icc]; omega
      have hne : s + 1 ≠ n - s := by omega
      have hdiff : ∑ t ∈ Finset.Icc (k + 1) n,
          (stepProfile n (s + 1) t / ((t - 1 : ℕ) : ℝ) -
            stepProfile n s t / ((t - 1 : ℕ) : ℝ)) =
          (-(1 / 2 : ℝ)) / (s : ℝ) + (1 / 2 : ℝ) / ((n - s - 1 : ℕ) : ℝ) := by
        have hzero : ∀ t ∈ Finset.Icc (k + 1) n, t ≠ s + 1 → t ≠ n - s →
            stepProfile n (s + 1) t / ((t - 1 : ℕ) : ℝ) -
              stepProfile n s t / ((t - 1 : ℕ) : ℝ) = 0 := by
          intro t _ hne1 hne2
          have hpeq : stepProfile n (s + 1) t = stepProfile n s t := by
            unfold stepProfile
            by_cases h1 : t ≤ s
            · have ha : t ≤ s + 1 := by omega
              simp [h1, ha]
            · have ha : ¬ (t ≤ s + 1) := by omega
              by_cases h2 : t ≤ n - (s + 1)
              · have hb : t ≤ n - s := by omega
                simp [h1, ha, h2, hb]
              · have hb : ¬ (t ≤ n - s) := by omega
                simp [h1, ha, h2, hb]
          rw [hpeq, sub_self]
        rw [Finset.sum_eq_add (s + 1) (n - s) hne
          (fun t ht h => hzero t ht h.1 h.2)
          (fun h => (h hm1).elim) (fun h => (h hm2).elim)]
        have hp1 : stepProfile n (s + 1) (s + 1) = 0 := by
          unfold stepProfile; simp
        have hp2 : stepProfile n s (s + 1) = 1 / 2 := by
          unfold stepProfile
          have ha : ¬ (s + 1 ≤ s) := by omega
          have hb : s + 1 ≤ n - s := by omega
          simp [ha, hb]
        have hp3 : stepProfile n (s + 1) (n - s) = 1 := by
          unfold stepProfile
          have ha : ¬ (n - s ≤ s + 1) := by omega
          have hb : ¬ (n - s ≤ n - (s + 1)) := by omega
          simp [ha, hb]
        have hp4 : stepProfile n s (n - s) = 1 / 2 := by
          unfold stepProfile
          have ha : ¬ (n - s ≤ s) := by omega
          simp [ha]
        rw [hp1, hp2, hp3, hp4]
        have hs1 : (s + 1 - 1 : ℕ) = s := by omega
        rw [hs1]
        ring
      rw [← sub_nonpos, ← Finset.sum_sub_distrib, hdiff]
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
      have hns_ge : (s : ℝ) ≤ ((n - s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ n - s - 1)
      have hinv : 1 / ((n - s - 1 : ℕ) : ℝ) ≤ 1 / (s : ℝ) :=
        one_div_le_one_div_of_le hs_pos hns_ge
      have hre : -(1 / 2 : ℝ) / (s : ℝ) + (1 / 2 : ℝ) / ((n - s - 1 : ℕ) : ℝ) =
          (1 / 2 : ℝ) * (1 / ((n - s - 1 : ℕ) : ℝ) - 1 / (s : ℝ)) := by ring
      linarith
    -- Induct downwards from `n / 2` to `r`.
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr_half
    induction d generalizing r with
    | zero =>
      have : r = n / 2 := by omega
      subst this; exact le_rfl
    | succ d' ih =>
      have h1 : stepWeightedSum n k (r + 1) ≤ stepWeightedSum n k r :=
        hdec r (by omega) (by omega)
      have h2 : stepWeightedSum n k (n / 2) ≤ stepWeightedSum n k (r + 1) :=
        ih (by omega) (by omega) (by omega) (by omega)
      exact h2.trans h1

/-- Helper: `1 ≤ ⌊n / e⌋₊ ≤ n / 2` for all `n ≥ 3`. -/
theorem floor_div_exp_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ Nat.floor ((n : ℝ) / Real.exp 1) ∧ Nat.floor ((n : ℝ) / Real.exp 1) ≤ n / 2 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_one, one_le_div he_pos]
    linarith
  · have hlt : (n : ℝ) / Real.exp 1 < ((n / 2 + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ he_pos]
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hr : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      push_cast
      have hm1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
      nlinarith
    have := (Nat.floor_lt (div_nonneg (by linarith) he_pos.le)).2 hlt
    omega

/-- **Claim 1 (half lower bound, `main.tex`, lines 436–441)** under the true subadditivity
condition `α n ≤ α t + α (n + 1 - t)`: for all `n ≥ 3`, with `k = ⌊n / e⌋₊`,
`α n / 2 ≤ ∑_{t=k+1}^n α t / (t - 1)`. -/
theorem claim_alpha_sum_half {n : ℕ} (hn : 3 ≤ n)
    {α : ℕ → ℝ} (hnonneg : ∀ t ∈ Finset.Icc 1 n, 0 ≤ α t)
    (hmono : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → α t₁ ≤ α t₂)
    (hsub : ∀ t ∈ Finset.Icc 1 n, α n ≤ α t + α (n + 1 - t)) :
    let k := Nat.floor ((n : ℝ) / Real.exp 1)
    α n / 2 ≤ ∑ t ∈ Finset.Icc (k + 1) n, α t / ((t - 1 : ℕ) : ℝ) := by
  intro k
  obtain ⟨hk1, hk_half⟩ := floor_div_exp_bounds hn
  have hk1' : 1 ≤ k := hk1
  have hkn : k < n := by omega
  have h1 : (1 / 2 : ℝ) ≤ stepWeightedSum n k 1 := by
    rw [stepWeightedSum_one hk1' hkn]
    have htrap := harmonic_ge_log_trapezoid hk1' hkn.le
    have hk_le : (k : ℝ) ≤ (n : ℝ) / Real.exp 1 :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (Real.exp_pos 1).le)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1'
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hdiv_ge : Real.exp 1 ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have := (le_div_iff₀ he_pos).1 hk_le
      linarith
    have hlog1 : 1 ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log he_pos hdiv_ge
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * ((n - 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hk_inv : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    have hn_inv : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have h2 : (1 / 2 : ℝ) ≤ stepWeightedSum n k (n / 2) := by
    rw [stepWeightedSum_half (by omega) hk_half]
    have hlog2 := harmonic_half_ge_log_two (by omega : 1 ≤ n / 2)
    linarith [log_two_gt_0693]
  have hmain := alpha_sum_ge_min_stepWeightedSum (by omega) hk1' hkn hnonneg hmono hsub
    (L := 1 / 2) (fun r hr => (le_min h1 h2).trans
      (min_corners_le_stepWeightedSum (by omega) hk1'
        (Finset.mem_Icc.1 hr).1 (Finset.mem_Icc.1 hr).2))
  linarith

private theorem floor_div_exp_small :
    Nat.floor ((3 : ℝ) / Real.exp 1) = 1 ∧
    Nat.floor ((4 : ℝ) / Real.exp 1) = 1 ∧
    Nat.floor ((5 : ℝ) / Real.exp 1) = 1 ∧
    Nat.floor ((6 : ℝ) / Real.exp 1) = 2 ∧
    Nat.floor ((7 : ℝ) / Real.exp 1) = 2 ∧
    Nat.floor ((8 : ℝ) / Real.exp 1) = 2 ∧
    Nat.floor ((9 : ℝ) / Real.exp 1) = 3 := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have mk : ∀ (a q : ℕ), (q : ℝ) * Real.exp 1 ≤ (a : ℝ) →
      (a : ℝ) < ((q + 1 : ℕ) : ℝ) * Real.exp 1 →
      Nat.floor ((a : ℝ) / Real.exp 1) = q := by
    intro a q hlo hhi
    rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) he_pos.le)]
    exact ⟨(le_div_iff₀ he_pos).2 hlo, (div_lt_iff₀ he_pos).2 (by push_cast at hhi; exact hhi)⟩
  refine ⟨mk 3 1 (by norm_num; linarith) (by norm_num; linarith),
    mk 4 1 (by norm_num; linarith) (by norm_num; linarith),
    mk 5 1 (by norm_num; linarith) (by norm_num; linarith),
    mk 6 2 (by norm_num; linarith) (by norm_num; linarith),
    mk 7 2 (by norm_num; linarith) (by norm_num; linarith),
    mk 8 2 (by norm_num; linarith) (by norm_num; linarith),
    mk 9 3 (by norm_num; linarith) (by norm_num; linarith)⟩

/-- **Claim 1 (`2e` lower bound, `main.tex`, lines 436–451)** under the true subadditivity
condition `α n ≤ α t + α (n + 1 - t)`: for all `n ≥ 3` with `n ≠ 5`, with `k = ⌊n / e⌋₊`,
`α n / (2 * e) ≤ (k / n) * ∑_{t=k+1}^n α t / (t - 1)`. -/
theorem claim_alpha_sum_2e {n : ℕ} (hn : 3 ≤ n) (hn5 : n ≠ 5)
    {α : ℕ → ℝ} (hnonneg : ∀ t ∈ Finset.Icc 1 n, 0 ≤ α t)
    (hmono : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → α t₁ ≤ α t₂)
    (hsub : ∀ t ∈ Finset.Icc 1 n, α n ≤ α t + α (n + 1 - t)) :
    let k := Nat.floor ((n : ℝ) / Real.exp 1)
    α n / (2 * Real.exp 1) ≤
      ((k : ℝ) / (n : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) n, α t / ((t - 1 : ℕ) : ℝ) := by
  intro k
  obtain ⟨hk1, hk_half⟩ := floor_div_exp_bounds hn
  have hkn : k < n := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  -- Suffices to check the two corner bounds for `stepWeightedSum n k 1` and `n / 2`.
  suffices hcorners : 1 / (2 * Real.exp 1) ≤ ((k : ℝ) / (n : ℝ)) * stepWeightedSum n k 1 ∧
      1 / (2 * Real.exp 1) ≤ ((k : ℝ) / (n : ℝ)) * stepWeightedSum n k (n / 2) by
    have hL : ∀ r ∈ Finset.Icc 1 (n / 2),
        (n : ℝ) / (2 * Real.exp 1 * (k : ℝ)) ≤ stepWeightedSum n k r := by
      intro r hr
      have h1 : (n : ℝ) / (2 * Real.exp 1 * (k : ℝ)) ≤ stepWeightedSum n k 1 := by
        have h := hcorners.1
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h hn_pos.le
        have hL1 : 1 / (2 * Real.exp 1) * (n : ℝ) = (n : ℝ) / (2 * Real.exp 1) := by ring
        have hR1 : ((k : ℝ) / (n : ℝ)) * stepWeightedSum n k 1 * (n : ℝ) =
            stepWeightedSum n k 1 * (k : ℝ) := by field_simp [hn_pos.ne']
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1)).1 (by linarith :
          (n : ℝ) / (2 * Real.exp 1) ≤ stepWeightedSum n k 1 * (k : ℝ))
        linarith
      have h2 : (n : ℝ) / (2 * Real.exp 1 * (k : ℝ)) ≤ stepWeightedSum n k (n / 2) := by
        have h := hcorners.2
        rw [div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h hn_pos.le
        have hL1 : 1 / (2 * Real.exp 1) * (n : ℝ) = (n : ℝ) / (2 * Real.exp 1) := by ring
        have hR1 : ((k : ℝ) / (n : ℝ)) * stepWeightedSum n k (n / 2) * (n : ℝ) =
            stepWeightedSum n k (n / 2) * (k : ℝ) := by field_simp [hn_pos.ne']
        have h2' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1)).1 (by linarith :
          (n : ℝ) / (2 * Real.exp 1) ≤ stepWeightedSum n k (n / 2) * (k : ℝ))
        linarith
      exact (le_min h1 h2).trans (min_corners_le_stepWeightedSum (by omega) hk1
        (Finset.mem_Icc.1 hr).1 (Finset.mem_Icc.1 hr).2)
    have hmain := alpha_sum_ge_min_stepWeightedSum (by omega) hk1 hkn hnonneg hmono hsub hL
    have hmul := mul_le_mul_of_nonneg_left hmain (div_nonneg hk_pos.le hn_pos.le)
    have hlhs : ((k : ℝ) / (n : ℝ)) * (α n * ((n : ℝ) / (2 * Real.exp 1 * (k : ℝ)))) =
        α n / (2 * Real.exp 1) := by
      field_simp [hn_pos.ne', hk_pos.ne', he_pos.ne']
    linarith
  have hsmall := floor_div_exp_small
  -- Handle `n ≥ 10` analytically and `n ∈ {3, 4, 6, 7, 8, 9}` directly!
  by_cases hn10 : 10 ≤ n
  · constructor
    · rw [stepWeightedSum_one hk1 hkn]
      exact corner_r1_ge_inv_2e (by omega)
    · rw [stepWeightedSum_half (by omega) hk_half]
      have hlog2 := harmonic_half_ge_log_two (by omega : 1 ≤ n / 2)
      have hk_gt : (n : ℝ) / Real.exp 1 - 1 < (k : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) / Real.exp 1)]
      have hkn_lb : 1 / Real.exp 1 - 1 / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have h2 : (1 / Real.exp 1 - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) / Real.exp 1 - 1 := by
          field_simp [hn_pos.ne']
        linarith
      have h10 : 1 / (n : ℝ) ≤ 1 / 10 := by
        rw [one_div_le_one_div hn_pos (by norm_num)]; exact_mod_cast hn10
      have hstep : 1 / (2 * Real.exp 1) ≤ (1 / Real.exp 1 - 1 / 10) * (693 / 1000 : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1)]
        have hmul : (1 / Real.exp 1 - 1 / 10) * (693 / 1000 : ℝ) * (2 * Real.exp 1) =
            (693 / 500 : ℝ) - (693 / 5000 : ℝ) * Real.exp 1 := by
          field_simp [he_pos.ne']; ring
        rw [hmul]; linarith
      have hkn_pos_lb : 0 ≤ 1 / Real.exp 1 - 1 / 10 := by
        rw [sub_nonneg, one_div_le_one_div (by norm_num) he_pos]; linarith
      have hprod : (1 / Real.exp 1 - 1 / 10) * (693 / 1000 : ℝ) ≤
          ((k : ℝ) / (n : ℝ)) * Real.log 2 := by
        have ha : 1 / Real.exp 1 - 1 / 10 ≤ (k : ℝ) / (n : ℝ) := by linarith
        nlinarith [log_two_gt_0693]
      exact hstep.trans (hprod.trans (mul_le_mul_of_nonneg_left hlog2 (by positivity)))
  · -- Small cases `n ∈ {3, 4, 6, 7, 8, 9}`
    have hinv_e : 1 / (2 * Real.exp 1) ≤ (184 / 1000 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hcases : n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [stepWeightedSum_one hk1 hkn]
      simp only [k, Nat.cast_ofNat, hsmall.1]
      exact ⟨hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num),
        hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num)⟩
    · rw [stepWeightedSum_one hk1 hkn, stepWeightedSum_half (by omega) hk_half]
      simp only [k, Nat.cast_ofNat, hsmall.2.1]
      exact ⟨hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num),
        hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num)⟩
    · rw [stepWeightedSum_one hk1 hkn, stepWeightedSum_half (by omega) hk_half]
      simp only [k, Nat.cast_ofNat, hsmall.2.2.2.1]
      exact ⟨hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num),
        hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num)⟩
    · rw [stepWeightedSum_one hk1 hkn, stepWeightedSum_half (by omega) hk_half]
      simp only [k, Nat.cast_ofNat, hsmall.2.2.2.2.1]
      exact ⟨hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num),
        hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num)⟩
    · rw [stepWeightedSum_one hk1 hkn, stepWeightedSum_half (by omega) hk_half]
      simp only [k, Nat.cast_ofNat, hsmall.2.2.2.2.2.1]
      exact ⟨hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num),
        hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num)⟩
    · rw [stepWeightedSum_one hk1 hkn, stepWeightedSum_half (by omega) hk_half]
      simp only [k, Nat.cast_ofNat, hsmall.2.2.2.2.2.2]
      exact ⟨hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num),
        hinv_e.trans (by simp [Finset.sum_Ico_succ_top]; norm_num)⟩

/-- Exact `n = 5` case of the `2e` bound using the 5-singleton subadditivity inequality
`α 5 ≤ 5 * α 2` (which always holds for monotone subadditive-over-signals valuations). -/
theorem claim_alpha_sum_2e_five
    {α : ℕ → ℝ} (hnonneg : ∀ t ∈ Finset.Icc 1 5, 0 ≤ α t)
    (hsub3 : α 5 ≤ α 3 + α 3) (hsub24 : α 5 ≤ α 2 + α 4) (h52 : α 5 ≤ 5 * α 2) :
    let k := Nat.floor ((5 : ℝ) / Real.exp 1)
    α 5 / (2 * Real.exp 1) ≤
      ((k : ℝ) / (5 : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) 5, α t / ((t - 1 : ℕ) : ℝ) := by
  intro k
  have hk : k = 1 := floor_div_exp_small.2.2.1
  rw [hk]
  have hsum : ∑ t ∈ Finset.Icc 2 5, α t / ((t - 1 : ℕ) : ℝ) =
      α 2 / 1 + α 3 / 2 + α 4 / 3 + α 5 / 4 := by
    have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
    rw [hIcc]
    simp [Finset.sum_insert]
    ring
  rw [hsum]
  have h29 : (29 / 150 : ℝ) * α 5 ≤
      ((1 : ℕ) : ℝ) / 5 * (α 2 / 1 + α 3 / 2 + α 4 / 3 + α 5 / 4) := by
    push_cast; linarith
  have ha5_nn : 0 ≤ α 5 := hnonneg 5 (by simp)
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hinv_e : 1 / (2 * Real.exp 1) ≤ 29 / 150 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have : α 5 / (2 * Real.exp 1) = α 5 * (1 / (2 * Real.exp 1)) := by ring
  rw [this]
  nlinarith

/-- **Claim 1 (literal statement, `main.tex`, lines 436–441)**: for ALL `n ≥ 3` (including `n = 5`),
under the literal Claim 1 hypothesis `α n ≤ α t + α (n - t)` for all `1 ≤ t < n`,
`α n / (2 * e) ≤ (⌊n / e⌋ / n) * ∑_{t=⌊n/e⌋+1}^n α t / (t - 1)`. -/
theorem claim_alpha_sum_literal_2e {n : ℕ} (hn : 3 ≤ n)
    {α : ℕ → ℝ} (hnonneg : ∀ t ∈ Finset.Icc 1 n, 0 ≤ α t)
    (hmono : ∀ t₁ t₂, 1 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ n → α t₁ ≤ α t₂)
    (hsub : ∀ t ∈ Finset.Icc 1 (n - 1), α n ≤ α t + α (n - t)) :
    let k := Nat.floor ((n : ℝ) / Real.exp 1)
    α n / (2 * Real.exp 1) ≤
      ((k : ℝ) / (n : ℝ)) * ∑ t ∈ Finset.Icc (k + 1) n, α t / ((t - 1 : ℕ) : ℝ) := by
  by_cases hn5 : n = 5
  · subst hn5
    intro k
    have hk : k = 1 := floor_div_exp_small.2.2.1
    rw [hk]
    have hsum : ∑ t ∈ Finset.Icc 2 5, α t / ((t - 1 : ℕ) : ℝ) =
        α 2 / 1 + α 3 / 2 + α 4 / 3 + α 5 / 4 := by
      have hIcc : Finset.Icc 2 5 = {2, 3, 4, 5} := by decide
      rw [hIcc]
      simp [Finset.sum_insert]
      ring
    rw [hsum]
    have h23 := hsub 2 (by simp)
    have hm23 := hmono 2 3 (by omega) (by omega) (by omega)
    have hm34 := hmono 3 4 (by omega) (by omega) (by omega)
    have ha2_nn := hnonneg 2 (by simp)
    have ha5_nn := hnonneg 5 (by simp)
    have h13 : (13 / 60 : ℝ) * α 5 ≤
        ((1 : ℕ) : ℝ) / 5 * (α 2 / 1 + α 3 / 2 + α 4 / 3 + α 5 / 4) := by
      push_cast; linarith
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hinv_e : 1 / (2 * Real.exp 1) ≤ 13 / 60 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : α 5 / (2 * Real.exp 1) = α 5 * (1 / (2 * Real.exp 1)) := by ring
    rw [this]
    nlinarith
  · apply claim_alpha_sum_2e hn hn5 hnonneg hmono
    intro t ht
    rw [Finset.mem_Icc] at ht
    by_cases htn : t = n
    · rw [htn]
      have h1 := hnonneg 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      have hsub1 : n + 1 - n = 1 := by omega
      rw [hsub1]; linarith
    · have hlt : t ≤ n - 1 := by omega
      have hst := hsub t (Finset.mem_Icc.2 ⟨ht.1, hlt⟩)
      have hm := hmono (n - t) (n + 1 - t) (by omega) (by omega) (by omega)
      linarith

/-- Witness for `## Formalization Notes`: for `n = 3`, the additive-over-signals valuation
`v(s) = s 1 + s 2` on signal profile `s = (0, 1, 1)` is monotone and subadditive over signals,
yet its conditional average `α_t = E[v(s_A) | 0 ∈ A, |A| = t]` has `α_1 = 0`, `α_2 = 1`, `α_3 = 2`,
violating `α_3 ≤ α_2 + α_1` (`main.tex`, line 433) while satisfying `α_3 ≤ α_t + α_{4 - t}`. -/
theorem counterexample_alpha_subadd_index :
    ∃ (v : (Fin 3 → ℝ) → ℝ) (s : Fin 3 → ℝ),
      IsNonnegSignal s ∧
      IsMonotoneOverSignals v ∧
      IsSubadditiveOverSignals v ∧
      let α : ℕ → ℝ := fun t =>
        (((2 : ℕ).choose (t - 1) : ℝ)⁻¹) *
          ∑ B ∈ (Finset.univ.erase (0 : Fin 3)).powersetCard (t - 1),
            v (restrictSignal s (insert (0 : Fin 3) B))
      α 2 + α 1 < α 3 := by
  let v : (Fin 3 → ℝ) → ℝ := fun x => x 1 + x 2
  let s : Fin 3 → ℝ := ![0, 1, 1]
  refine ⟨v, s, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [s]
  · intro x y _ hxy; dsimp only [v]; linarith [hxy 1, hxy 2]
  · intro x hx X
    dsimp only [v]
    have hx1 : 0 ≤ x 1 := hx 1
    have hx2 : 0 ≤ x 2 := hx 2
    by_cases h1 : (1 : Fin 3) ∈ X <;> by_cases h2 : (2 : Fin 3) ∈ X <;>
      simp [h1, h2]
    linarith
  · dsimp only
    have hpow0 : (Finset.univ.erase (0 : Fin 3)).powersetCard 0 = {∅} := by decide
    have hpow1 : (Finset.univ.erase (0 : Fin 3)).powersetCard 1 = {{1}, {2}} := by decide
    have hpow2 : (Finset.univ.erase (0 : Fin 3)).powersetCard 2 = {{1, 2}} := by decide
    rw [show (1 - 1 : ℕ) = 0 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
      show (3 - 1 : ℕ) = 2 from rfl, hpow0, hpow1, hpow2]
    norm_num [v, s]

end StepReduction

end Papers.arxiv_2507_23500
