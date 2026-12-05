module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19933.StochasticTimeVarying

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polynomial Parameter Schedules and Accumulated Momentum Error Bounds

Parameter-agnostic polynomial step-size and momentum schedules
$\gamma_k = \gamma / (k + 1)^{3/4}$ and $\alpha_k = \alpha / (k + 1)^{1/2}$, explicit finite-horizon
$p$-series bounds, and the repaired non-asymptotic accumulated momentum-error bound for the
stochastic inexact Linear Minimization Oracle (LMO) method under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.19933».polyStepSchedule`, `Papers.«arxiv-2510.19933».polyMomentumSchedule`:
  polynomial time-varying step-size and momentum schedules.
* `Papers.«arxiv-2510.19933».rpow_quarter_le_sum_inv_rpow_three_quarters`,
  `Papers.«arxiv-2510.19933».summable_inv_rpow_three_halves`,
  `Papers.«arxiv-2510.19933».sum_inv_rpow_three_halves_le_three`: lower bound on the progress-weight
  sum and summability / uniform bound on the $p = 3/2$ squared step-size series.
* `Papers.«arxiv-2510.19933».repaired_momentum_sum_poly_schedule_le`: non-asymptotic accumulated
  momentum-error bound retaining the explicit $5 \gamma \rho \sigma / \alpha$ initial-error decay
  term alongside logarithmic noise and drift terms.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Theorem `\ref{thm:time_varying_rate_final}` schedules, step-size sum bounds, and accumulated
  momentum-error step (Appendix B.4, lines 1079–1110):
  `polyStepSchedule`, `polyMomentumSchedule`, `rpow_quarter_le_sum_inv_rpow_three_quarters`,
  `summable_inv_rpow_three_halves`, `sum_inv_rpow_three_halves_le_three`,
  `repaired_momentum_sum_poly_schedule_le`. Note that in the intermediate display inequality at
  line 1108 of the proof of Theorem `\ref{thm:time_varying_rate_final}`, summing the unrolled
  momentum bound omits the initial-error contribution
  $\sum_{k=0}^{K-1} \gamma_k \bigl(\prod_{t=0}^k (1 - \alpha_t)\bigr) \rho \sigma$ (documented in
  `Papers/arxiv-2510.19933/Errata.lean` and `README.md#formalization-notes`);
  `repaired_momentum_sum_poly_schedule_le` proves the sharp non-asymptotic bound with the explicit
  $5 \gamma \rho \sigma / \alpha$ initial-error term.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Polynomial schedules, p-series bounds, and repaired momentum sum bound -/

section PolynomialSchedules

/-- Polynomial time-varying step-size schedule `γ / (k + 1) ^ (3 / 4)`. -/
def polyStepSchedule (γ : ℝ) (k : ℕ) : ℝ :=
  γ / ((k : ℝ) + 1) ^ (3 / 4 : ℝ)

/-- Unapplied defining formula of `polyStepSchedule`. -/
theorem polyStepSchedule_def (γ : ℝ) :
    polyStepSchedule γ = fun (k : ℕ) ↦ γ / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  rfl

/-- Pointwise evaluation formula of `polyStepSchedule`. -/
@[simp, grind =]
theorem polyStepSchedule_apply (γ : ℝ) (k : ℕ) :
    polyStepSchedule γ k = γ / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  rfl

/-- Polynomial time-varying momentum schedule `α / (k + 1) ^ (1 / 2)`. -/
def polyMomentumSchedule (α : ℝ) (k : ℕ) : ℝ :=
  α / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)

/-- Unapplied defining formula of `polyMomentumSchedule`. -/
theorem polyMomentumSchedule_def (α : ℝ) :
    polyMomentumSchedule α = fun (k : ℕ) ↦ α / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation formula of `polyMomentumSchedule`. -/
@[simp, grind =]
theorem polyMomentumSchedule_apply (α : ℝ) (k : ℕ) :
    polyMomentumSchedule α k = α / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  rfl

/-- Lower bound `K ^ (1 / 4) ≤ ∑ k ∈ range K, 1 / (k + 1) ^ (3 / 4)` for `1 ≤ K`. -/
theorem rpow_quarter_le_sum_inv_rpow_three_quarters {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) ^ (1 / 4 : ℝ) ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
  have hterm : ∀ k ∈ Finset.range K,
      (1 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) := by
    intro k hk
    have hk_le : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.1 hk
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) ?_
    exact Real.rpow_le_rpow (by positivity) hk_le (by norm_num)
  calc (K : ℝ) ^ (1 / 4 : ℝ)
      = (K : ℝ) * ((1 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) := by
        have hmul : (K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) = (K : ℝ) := by
          rw [← Real.rpow_add hK_pos]; norm_num
        field_simp [(Real.rpow_pos_of_pos hK_pos (3 / 4 : ℝ)).ne']
        exact hmul
    _ = ∑ _k ∈ Finset.range K, (1 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ (3 / 4 : ℝ) := Finset.sum_le_sum hterm

/-- Summability of the convergent `p = 3 / 2` series `∑' k, 1 / (k + 1) ^ (3 / 2)`. -/
theorem summable_inv_rpow_three_halves :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
  have h := (Real.summable_one_div_nat_rpow (p := (3 / 2 : ℝ))).2 (by norm_num)
  refine ((summable_nat_add_iff 1).2 h).congr fun k ↦ ?_
  push_cast
  rfl

/-- Explicit uniform upper bound `∑ k ∈ range K, 1 / (k + 1) ^ (3 / 2) ≤ 3` for every `K`. -/
theorem sum_inv_rpow_three_halves_le_three (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 3 := by
  have hstep : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ (3 / 2 : ℝ) ≤
      2 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) := by
    intro k
    set a : ℝ := Real.sqrt ((k : ℝ) + 1)
    set b : ℝ := Real.sqrt ((k : ℝ) + 2)
    have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb_pos : 0 < b := Real.sqrt_pos.2 (by positivity)
    have ha2 : a ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hpow : ((k : ℝ) + 2) ^ (3 / 2 : ℝ) = b ^ 3 := by
      have h1 : (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
      rw [h1, Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [hpow]
    have hdiff : b ^ 2 - a ^ 2 = 1 := by linarith
    have h_id : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
      field_simp [ha_pos.ne', hb_pos.ne', (add_pos ha_pos hb_pos).ne']
      linarith
    rw [h_id]
    have hden : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith
    have h1 : 1 / (2 * b ^ 3) ≤ 1 / (a * b * (a + b)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have h2 := mul_le_mul_of_nonneg_left h1 zero_le_two
    rwa [show 2 * (1 / (2 * b ^ 3)) = 1 / b ^ 3 by ring] at h2
  cases K with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ (3 / 2 : ℝ) = 1 := by norm_num
    have hsum : ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ (3 / 2 : ℝ) ≤
        2 * ∑ k ∈ Finset.range n,
          (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hk]
      exact hstep k
    have htele : ∑ k ∈ Finset.range n,
        (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) =
        1 / Real.sqrt ((0 : ℕ) + 1 : ℝ) - 1 / Real.sqrt ((n : ℝ) + 1) := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) n
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    have hsqrt0 : (1 : ℝ) / Real.sqrt ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
    have hsqrt_nn : 0 ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by positivity
    linarith

private lemma sum_inv_rpow_five_quarters_le_five (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ (5 / 4 : ℝ) ≤ 5 := by
  have hstep : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) ^ (5 / 4 : ℝ) ≤
      4 * (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) - 1 / ((k : ℝ) + 2) ^ (1 / 4 : ℝ)) := by
    intro k
    set a : ℝ := ((k : ℝ) + 1) ^ (1 / 4 : ℝ)
    set b : ℝ := ((k : ℝ) + 2) ^ (1 / 4 : ℝ)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
    have ha4 : a ^ 4 = (k : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hb4 : b ^ 4 = (k : ℝ) + 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hab : a ≤ b := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hpow : ((k : ℝ) + 2) ^ (5 / 4 : ℝ) = b ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hpow]
    have hdiff : b ^ 4 - a ^ 4 = 1 := by linarith
    have hfac : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = 1 := by
      have : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = b ^ 4 - a ^ 4 := by ring
      linarith
    have hsum_pos : 0 < b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by positivity
    have h_id : 1 / a - 1 / b = 1 / (a * b * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) := by
      field_simp [ha_pos.ne', hb_pos.ne', hsum_pos.ne']
      linarith
    rw [h_id]
    have hden : a * b * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) ≤ 4 * b ^ 5 := by
      have h1 : a * b ^ 4 ≤ b ^ 5 := by nlinarith [pow_nonneg hb_pos.le 4]
      have h2 : a ^ 2 * b ^ 3 ≤ b ^ 5 := by
        have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith [pow_nonneg hb_pos.le 3]
      have h3 : a ^ 3 * b ^ 2 ≤ b ^ 5 := by
        have ha3 : a ^ 3 ≤ b ^ 3 := by nlinarith [sq_nonneg a, sq_nonneg b]
        nlinarith [pow_nonneg hb_pos.le 2]
      have h4 : a ^ 4 * b ≤ b ^ 5 := by
        have ha4_le : a ^ 4 ≤ b ^ 4 := by linarith
        nlinarith
      linarith
    have h1 : 1 / (4 * b ^ 5) ≤ 1 / (a * b * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
    rwa [show 4 * (1 / (4 * b ^ 5)) = 1 / b ^ 5 by ring] at h2
  cases K with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ (5 / 4 : ℝ) = 1 := by norm_num
    have hsum : ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ (5 / 4 : ℝ) ≤
        4 * ∑ k ∈ Finset.range n,
          (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) - 1 / ((k : ℝ) + 2) ^ (1 / 4 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hk]
      exact hstep k
    have htele : ∑ k ∈ Finset.range n,
        (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) - 1 / ((k : ℝ) + 2) ^ (1 / 4 : ℝ)) =
        1 / ((0 : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ) - 1 / ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ)) n
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
    have hzero : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ) = 1 := by norm_num
    have hnn : 0 ≤ 1 / ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by positivity
    linarith

private lemma harmonic_sum_le_three_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ t ∈ Finset.range K, (1 : ℝ) / ((t : ℝ) + 1) ≤ 3 * Real.log ((K : ℝ) + 1) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogK : Real.log 2 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_succ hK)
  have hsplit : ∑ t ∈ Finset.range K, (1 : ℝ) / ((t : ℝ) + 1) =
      1 + ∑ t ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / ((t : ℝ) + 1) := by
    cases K with
    | zero => omega
    | succ n =>
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, div_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_Icc]
        have := Finset.mem_range.1 ht
        omega
      · intro _ _ _ _ h; omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro t _; push_cast; rfl
  have htail := Optimization.sum_inv_succ_le_log (K - 1)
  have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
    rw [Nat.cast_sub hK, Nat.cast_one]; ring
  rw [hcast] at htail
  have hlog_mono : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.2 (by omega)) (by linarith)
  linarith

private lemma prod_one_sub_sum_le_one {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) (m K : ℕ) :
    ∑ k ∈ Finset.Ico m K, a k * ∏ τ ∈ Finset.Ico m k, (1 - a τ) ≤ 1 := by
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.Ico m (m + n), a k * ∏ τ ∈ Finset.Ico m k, (1 - a τ) =
      1 - ∏ τ ∈ Finset.Ico m (m + n), (1 - a τ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show m + (n + 1) = (m + n) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : m ≤ m + n), ih,
        Finset.prod_Ico_succ_top (by omega : m ≤ m + n)]
      ring
  by_cases hmK : m ≤ K
  · have hKeq : K = m + (K - m) := (Nat.add_sub_of_le hmK).symm
    rw [hKeq, htele (K - m)]
    have hprod_nn : 0 ≤ ∏ τ ∈ Finset.Ico m (m + (K - m)), (1 - a τ) :=
      Finset.prod_nonneg fun τ _ ↦ sub_nonneg.2 (ha τ).2
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact zero_le_one

private lemma sum_range_sum_range_succ (φ : ℕ → ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∑ t ∈ Finset.range (k + 1), φ k t =
      ∑ t ∈ Finset.range K, ∑ k ∈ Finset.Ico t K, φ k t := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hsplit : ∑ t ∈ Finset.range n, ∑ k ∈ Finset.Ico t (n + 1), φ k t =
        ∑ t ∈ Finset.range n, ((∑ k ∈ Finset.Ico t n, φ k t) + φ n t) :=
      Finset.sum_congr rfl fun t ht ↦
        Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 ht)) (fun k ↦ φ k t)
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_range_succ (fun t ↦ φ n t) n]
    ring

private lemma polyMomentumSchedule_mem_Icc {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    polyMomentumSchedule α k ∈ Set.Icc (0 : ℝ) 1 := by
  have hα0 : 0 < α := hα.1
  rw [polyMomentumSchedule_apply]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
  have hge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  linarith [hα.2]

private lemma finset_prod_le_prod_of_nonneg (s : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_mem : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ Finset.mem_insert_of_mem hi
    exact mul_le_mul (huv a ha_mem) (ih (fun i hi ↦ hu i (hs_mem i hi))
      (fun i hi ↦ huv i (hs_mem i hi)))
      (Finset.prod_nonneg fun i hi ↦ hu i (hs_mem i hi))
      ((hu a ha_mem).trans (huv a ha_mem))

private lemma prod_one_sub_polyMomentum_le {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    ∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t) ≤
      1 / (α * Real.sqrt ((k : ℝ) + 1)) := by
  have h1 : ∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t) ≤
      ∏ t ∈ Finset.range (k + 1), Real.exp (-polyMomentumSchedule α t) :=
    finset_prod_le_prod_of_nonneg _ _ _
      (fun t _ ↦ sub_nonneg.2 (polyMomentumSchedule_mem_Icc hα t).2)
      (fun t _ ↦ by linarith [Real.add_one_le_exp (-polyMomentumSchedule α t)])
  rw [← Real.exp_sum] at h1
  have hsum_ge : α * Real.sqrt ((k : ℝ) + 1) ≤
      ∑ t ∈ Finset.range (k + 1), polyMomentumSchedule α t := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hterm : ∀ t ∈ Finset.range (k + 1),
        α / Real.sqrt ((k : ℝ) + 1) ≤ polyMomentumSchedule α t := fun t ht ↦ by
      rw [polyMomentumSchedule_apply, ← Real.sqrt_eq_rpow]
      refine div_le_div_of_nonneg_left hα.1.le (Real.sqrt_pos.2 (by positivity)) ?_
      refine Real.sqrt_le_sqrt ?_
      have ht_le : t + 1 ≤ k + 1 := Finset.mem_range.1 ht
      exact_mod_cast ht_le
    calc α * Real.sqrt ((k : ℝ) + 1)
        = ((k : ℝ) + 1) * (α / Real.sqrt ((k : ℝ) + 1)) := by
          field_simp [(Real.sqrt_pos.2 hk1_pos).ne']
          rw [Real.sq_sqrt hk1_pos.le, mul_comm]
      _ = ∑ _t ∈ Finset.range (k + 1), α / Real.sqrt ((k : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ t ∈ Finset.range (k + 1), polyMomentumSchedule α t := Finset.sum_le_sum hterm
  have hsum_neg : ∑ t ∈ Finset.range (k + 1), -polyMomentumSchedule α t ≤
      -(α * Real.sqrt ((k : ℝ) + 1)) := by
    rw [Finset.sum_neg_distrib]; linarith
  have h2 : Real.exp (-(α * Real.sqrt ((k : ℝ) + 1))) ≤ 1 / (α * Real.sqrt ((k : ℝ) + 1)) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (mul_pos hα.1 (Real.sqrt_pos.2 (by positivity))) ?_
    have := Real.add_one_le_exp (α * Real.sqrt ((k : ℝ) + 1))
    linarith
  exact (h1.trans (Real.exp_le_exp.2 hsum_neg)).trans h2

private lemma sum_poly_init_le {γ α ρ σ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (K : ℕ) :
    ∑ k ∈ Finset.range K,
        polyStepSchedule γ k * (∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t)) *
          (ρ * σ) ≤
      5 * γ * ρ * σ / α := by
  have hα0 : 0 < α := hα.1
  have hterm : ∀ k ∈ Finset.range K,
      polyStepSchedule γ k * (∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t)) *
        (ρ * σ) ≤
      (γ * ρ * σ / α) * (1 / ((k : ℝ) + 1) ^ (5 / 4 : ℝ)) := fun k _ ↦ by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hprod := prod_one_sub_polyMomentum_le hα k
    have hstep_nn : 0 ≤ polyStepSchedule γ k := by rw [polyStepSchedule_apply]; positivity
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod hstep_nn) (mul_nonneg hρ hσ)
    refine h1.trans_eq ?_
    rw [polyStepSchedule_apply, Real.sqrt_eq_rpow]
    set A : ℝ := ((k : ℝ) + 1) ^ (3 / 4 : ℝ)
    set B : ℝ := ((k : ℝ) + 1) ^ (1 / 2 : ℝ)
    have hrpow : ((k : ℝ) + 1) ^ (5 / 4 : ℝ) = A * B := by
      dsimp only [A, B]
      rw [← Real.rpow_add hk1_pos]
      norm_num
    have hA : A ≠ 0 := by positivity
    have hB : B ≠ 0 := by positivity
    have hα_ne : α ≠ 0 := hα0.ne'
    rw [hrpow]
    field_simp
  calc ∑ k ∈ Finset.range K,
        polyStepSchedule γ k * (∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t)) *
          (ρ * σ)
      ≤ ∑ k ∈ Finset.range K, (γ * ρ * σ / α) * (1 / ((k : ℝ) + 1) ^ (5 / 4 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (γ * ρ * σ / α) * ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) ^ (5 / 4 : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (γ * ρ * σ / α) * 5 :=
        mul_le_mul_of_nonneg_left (sum_inv_rpow_five_quarters_le_five K) (by positivity)
    _ = 5 * γ * ρ * σ / α := by ring

private lemma sum_poly_drift_le {L γ α δ : ℝ} (hL : 0 ≤ L) (hγ : 0 < γ)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hδ : 0 ≤ 1 + δ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K,
        polyStepSchedule γ k *
          (L * ∑ t ∈ Finset.range (k + 1),
            polyStepSchedule γ t * (1 + δ) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) ≤
      6 * L * (1 + δ) * (γ ^ 2 / α) * Real.log ((K : ℝ) + 1) := by
  have hα0 : 0 < α := hα.1
  have hrewrite : ∑ k ∈ Finset.range K,
        polyStepSchedule γ k *
          (L * ∑ t ∈ Finset.range (k + 1),
            polyStepSchedule γ t * (1 + δ) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) =
      L * (1 + δ) * ∑ t ∈ Finset.range K,
        polyStepSchedule γ t * ∑ k ∈ Finset.Ico t K,
          polyStepSchedule γ k *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) := by
    rw [Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range K,
        polyStepSchedule γ k *
          (L * ∑ t ∈ Finset.range (k + 1),
            polyStepSchedule γ t * (1 + δ) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) =
        ∑ t ∈ Finset.range (k + 1),
          L * (1 + δ) * (polyStepSchedule γ t * (polyStepSchedule γ k *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ))) := fun k _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl h1, sum_range_sum_range_succ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  rw [hrewrite]
  have hinner : ∀ t ∈ Finset.range K,
      polyStepSchedule γ t * ∑ k ∈ Finset.Ico t K,
          polyStepSchedule γ k * ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤
        2 * (γ ^ 2 / α) * (1 / ((t : ℝ) + 1)) := by
    intro t ht
    have htK : t < K := Finset.mem_range.1 ht
    rw [Finset.sum_eq_sum_Ico_succ_bot htK, Finset.Ico_self, Finset.prod_empty, mul_one]
    have htail : ∑ k ∈ Finset.Ico (t + 1) K,
          polyStepSchedule γ k * ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤
        γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
      have hterm_le : ∀ k ∈ Finset.Ico (t + 1) K,
          polyStepSchedule γ k *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤
            (γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ))) *
              (polyMomentumSchedule α k *
                ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) := by
        intro k hk
        have htk : t + 1 ≤ k := (Finset.mem_Ico.1 hk).1
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        rw [Finset.prod_Ico_succ_top htk]
        have h1mk : 1 - polyMomentumSchedule α k ≤ 1 := by
          linarith [(polyMomentumSchedule_mem_Icc hα k).1]
        have hprod_nn : 0 ≤ ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) :=
          Finset.prod_nonneg fun τ _ ↦ sub_nonneg.2 (polyMomentumSchedule_mem_Icc hα τ).2
        have hstep_le : polyStepSchedule γ k ≤
            (γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ))) * polyMomentumSchedule α k := by
          rw [polyStepSchedule_apply, polyMomentumSchedule_apply]
          have hrpow : ((k : ℝ) + 1) ^ (3 / 4 : ℝ) =
              ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hk1_pos]; norm_num
          have htk_rpow : ((t : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow ht1_pos.le (by exact_mod_cast (by omega : t + 1 ≤ k + 1))
              (by norm_num)
          rw [hrpow]
          have h_id : γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ)) *
              (α / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) =
              γ / (((t : ℝ) + 1) ^ (1 / 4 : ℝ) * ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
            field_simp [hα0.ne', (Real.rpow_pos_of_pos ht1_pos (1 / 4 : ℝ)).ne',
              (Real.rpow_pos_of_pos hk1_pos (1 / 2 : ℝ)).ne']
          rw [h_id]
          exact div_le_div_of_nonneg_left hγ.le (by positivity)
            (mul_le_mul_of_nonneg_right htk_rpow (Real.rpow_nonneg hk1_pos.le _))
        have hstep_nn : 0 ≤ polyStepSchedule γ k := by rw [polyStepSchedule_apply]; positivity
        calc polyStepSchedule γ k *
              ((∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) *
                (1 - polyMomentumSchedule α k))
            ≤ polyStepSchedule γ k *
              ((∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mk hprod_nn) hstep_nn
          _ = polyStepSchedule γ k *
              ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) := by rw [mul_one]
          _ ≤ ((γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ))) * polyMomentumSchedule α k) *
              ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) :=
              mul_le_mul_of_nonneg_right hstep_le hprod_nn
          _ = _ := by ring
      calc ∑ k ∈ Finset.Ico (t + 1) K,
            polyStepSchedule γ k *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)
          ≤ (γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ))) *
              ∑ k ∈ Finset.Ico (t + 1) K, polyMomentumSchedule α k *
                ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum hterm_le
        _ ≤ (γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ))) * 1 :=
            mul_le_mul_of_nonneg_left
              (prod_one_sub_sum_le_one (polyMomentumSchedule_mem_Icc hα) (t + 1) K) (by positivity)
        _ = γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ)) := mul_one _
    have hhead : polyStepSchedule γ t ≤ γ / (α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
      rw [polyStepSchedule_apply]
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hrpow_ge : ((t : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ ((t : ℝ) + 1) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by norm_num)
      have hden : α * ((t : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ ((t : ℝ) + 1) ^ (3 / 4 : ℝ) :=
        (mul_le_of_le_one_left (Real.rpow_nonneg ht1_pos.le _) hα.2).trans hrpow_ge
      exact div_le_div_of_nonneg_left hγ.le (by positivity) hden
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hstep_nn : 0 ≤ polyStepSchedule γ t := by rw [polyStepSchedule_apply]; positivity
    have hsum2 := mul_le_mul_of_nonneg_left (add_le_add hhead htail) hstep_nn
    refine hsum2.trans_eq ?_
    rw [polyStepSchedule_apply]
    set A : ℝ := ((t : ℝ) + 1) ^ (3 / 4 : ℝ)
    set B : ℝ := ((t : ℝ) + 1) ^ (1 / 4 : ℝ)
    have hrpow : (t : ℝ) + 1 = A * B := by
      dsimp only [A, B]
      rw [← Real.rpow_add ht1_pos]
      norm_num
    have hA : A ≠ 0 := by positivity
    have hB : B ≠ 0 := by positivity
    have hα_ne : α ≠ 0 := hα0.ne'
    rw [hrpow]
    field_simp
    ring
  calc L * (1 + δ) * ∑ t ∈ Finset.range K,
        polyStepSchedule γ t * ∑ k ∈ Finset.Ico t K,
          polyStepSchedule γ k * ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)
      ≤ L * (1 + δ) * ∑ t ∈ Finset.range K, 2 * (γ ^ 2 / α) * (1 / ((t : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (mul_nonneg hL hδ)
    _ = L * (1 + δ) * (2 * (γ ^ 2 / α) * ∑ t ∈ Finset.range K, 1 / ((t : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ L * (1 + δ) * (2 * (γ ^ 2 / α) * (3 * Real.log ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (harmonic_sum_le_three_log hK) (by positivity))
          (mul_nonneg hL hδ)
    _ = 6 * L * (1 + δ) * (γ ^ 2 / α) * Real.log ((K : ℝ) + 1) := by ring

private lemma sum_poly_noise_le {γ α ρ σ : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K,
        polyStepSchedule γ k *
          (Real.sqrt (∑ t ∈ Finset.range (k + 1),
            polyMomentumSchedule α t ^ 2 *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) * (ρ * σ)) ≤
      3 * Real.sqrt 2 * ρ * σ * γ * Real.sqrt α * Real.log ((K : ℝ) + 1) := by
  have hα0 : 0 < α := hα.1
  let S : ℕ → ℝ := fun k ↦ ∑ t ∈ Finset.range (k + 1),
    polyMomentumSchedule α t ^ 2 *
      ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ Finset.sum_nonneg fun t _ ↦
    mul_nonneg (sq_nonneg _)
      (Finset.prod_nonneg fun τ _ ↦ sub_nonneg.2 (polyMomentumSchedule_mem_Icc hα τ).2)
  have hfactor : ∑ k ∈ Finset.range K,
        polyStepSchedule γ k * (Real.sqrt (S k) * (ρ * σ)) =
      ρ * σ * γ * ∑ k ∈ Finset.range K,
        (1 / Real.sqrt ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [polyStepSchedule_apply]
    have hrpow : ((k : ℝ) + 1) ^ (3 / 4 : ℝ) =
        Real.sqrt ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk1_pos]; norm_num
    rw [hrpow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hfactor]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range K)
    (fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1))
    (fun k ↦ 1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k))
  have hleft_sq : ∑ k ∈ Finset.range K, (1 / Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
      3 * Real.log ((K : ℝ) + 1) := by
    have heq : ∑ k ∈ Finset.range K, (1 / Real.sqrt ((k : ℝ) + 1)) ^ 2 =
        ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [heq]
    exact harmonic_sum_le_three_log hK
  have hright_sq : ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k)) ^ 2 ≤
      6 * α * Real.log ((K : ℝ) + 1) := by
    have hsimp : ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k)) ^ 2 =
        ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) * S k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (hS_nn k), ← Real.rpow_natCast,
        ← Real.rpow_mul hk1_pos.le]
      norm_num
    rw [hsimp]
    have hre : ∑ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) * S k =
        ∑ t ∈ Finset.range K, polyMomentumSchedule α t ^ 2 *
          ∑ k ∈ Finset.Ico t K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) := by
      have h1 : ∀ k ∈ Finset.range K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) * S k =
          ∑ t ∈ Finset.range (k + 1), polyMomentumSchedule α t ^ 2 *
            ((1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) := fun k _ ↦ by
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [Finset.sum_congr rfl h1, sum_range_sum_range_succ]
      refine Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hre]
    have hinner : ∀ t ∈ Finset.range K,
        ∑ k ∈ Finset.Ico t K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤ 2 / α := by
      intro t ht
      have htK : t < K := Finset.mem_range.1 ht
      rw [Finset.sum_eq_sum_Ico_succ_bot htK, Finset.Ico_self, Finset.prod_empty, mul_one]
      have hhead : 1 / ((t : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 1 / α := by
        have h1 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by norm_num)
        exact div_le_div_of_nonneg_left zero_le_one hα0 (hα.2.trans h1)
      have htail : ∑ k ∈ Finset.Ico (t + 1) K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤ 1 / α := by
        have hle : ∀ k ∈ Finset.Ico (t + 1) K,
            (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
                ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤
              (1 / α) * (polyMomentumSchedule α k *
                ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) := by
          intro k hk
          have htk : t + 1 ≤ k := (Finset.mem_Ico.1 hk).1
          have h1mk : 1 - polyMomentumSchedule α k ≤ 1 := by
            linarith [(polyMomentumSchedule_mem_Icc hα k).1]
          have hprod_nn : 0 ≤ ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) :=
            Finset.prod_nonneg fun τ _ ↦ sub_nonneg.2 (polyMomentumSchedule_mem_Icc hα τ).2
          have ha_eq : (1 / α) * polyMomentumSchedule α k = 1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
            rw [polyMomentumSchedule_apply]
            field_simp [hα0.ne']
          calc (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
                ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)
              = (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
                ((∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) *
                  (1 - polyMomentumSchedule α k)) := by
                rw [Finset.prod_Ico_succ_top htk]
            _ ≤ (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
                ((∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1mk hprod_nn) (by positivity)
            _ = ((1 / α) * polyMomentumSchedule α k) *
                ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) := by
                rw [mul_one, ha_eq]
            _ = (1 / α) * (polyMomentumSchedule α k *
                ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ)) := mul_assoc _ _ _
        calc ∑ k ∈ Finset.Ico (t + 1) K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)
            ≤ (1 / α) * ∑ k ∈ Finset.Ico (t + 1) K, polyMomentumSchedule α k *
                ∏ τ ∈ Finset.Ico (t + 1) k, (1 - polyMomentumSchedule α τ) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hle
          _ ≤ (1 / α) * 1 := mul_le_mul_of_nonneg_left
              (prod_one_sub_sum_le_one (polyMomentumSchedule_mem_Icc hα) (t + 1) K) (by positivity)
          _ = 1 / α := mul_one _
      have h2α : 1 / α + 1 / α = 2 / α := by ring
      linarith
    have hsum_t : ∑ t ∈ Finset.range K, polyMomentumSchedule α t ^ 2 * (2 / α) =
        2 * α * ∑ t ∈ Finset.range K, 1 / ((t : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hsq : (((t : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 = (t : ℝ) + 1 := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ht1_pos.le]
      rw [polyMomentumSchedule_apply, div_pow, hsq]
      field_simp [hα0.ne', ht1_pos.ne']
    calc ∑ t ∈ Finset.range K, polyMomentumSchedule α t ^ 2 *
          ∑ k ∈ Finset.Ico t K, (1 / ((k : ℝ) + 1) ^ (1 / 2 : ℝ)) *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)
        ≤ ∑ t ∈ Finset.range K, polyMomentumSchedule α t ^ 2 * (2 / α) :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hinner t ht) (sq_nonneg _)
      _ = 2 * α * ∑ t ∈ Finset.range K, 1 / ((t : ℝ) + 1) := hsum_t
      _ ≤ 2 * α * (3 * Real.log ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_three_log hK) (by positivity)
      _ = 6 * α * Real.log ((K : ℝ) + 1) := by ring
  have hlog_nn : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
  have hprod_sqrt : Real.sqrt (3 * Real.log ((K : ℝ) + 1)) *
      Real.sqrt (6 * α * Real.log ((K : ℝ) + 1)) =
      3 * Real.sqrt 2 * Real.sqrt α * Real.log ((K : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : 3 * Real.log ((K : ℝ) + 1) * (6 * α * Real.log ((K : ℝ) + 1)) =
        (3 * Real.log ((K : ℝ) + 1)) ^ 2 * (2 * α) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_mul zero_le_two]
    ring
  have hcs_bound : ∑ k ∈ Finset.range K,
      (1 / Real.sqrt ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k)) ≤
      3 * Real.sqrt 2 * Real.sqrt α * Real.log ((K : ℝ) + 1) := by
    calc _ ≤ Real.sqrt (∑ k ∈ Finset.range K, (1 / Real.sqrt ((k : ℝ) + 1)) ^ 2) *
            Real.sqrt (∑ k ∈ Finset.range K,
              (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k)) ^ 2) := hcs
      _ ≤ Real.sqrt (3 * Real.log ((K : ℝ) + 1)) *
            Real.sqrt (6 * α * Real.log ((K : ℝ) + 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt hleft_sq) (Real.sqrt_le_sqrt hright_sq)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 3 * Real.sqrt 2 * Real.sqrt α * Real.log ((K : ℝ) + 1) := hprod_sqrt
  calc ρ * σ * γ * ∑ k ∈ Finset.range K,
        (1 / Real.sqrt ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1) ^ (1 / 4 : ℝ) * Real.sqrt (S k))
      ≤ ρ * σ * γ * (3 * Real.sqrt 2 * Real.sqrt α * Real.log ((K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hcs_bound (by positivity)
    _ = 3 * Real.sqrt 2 * ρ * σ * γ * Real.sqrt α * Real.log ((K : ℝ) + 1) := by ring

/-- **Repaired non-asymptotic accumulated momentum-error bound** for polynomial schedules
`γ_k = γ / (k + 1) ^ (3 / 4)` and `α_k = α / (k + 1) ^ (1 / 2)`: valid for all `1 ≤ K`,
`0 < γ`, `α ∈ (0, 1]`, and `δSeq k ≤ δ`, retaining the explicit `5 * γ * ρ * σ / α`
initial-error contribution alongside the logarithmic noise and drift terms. -/
theorem repaired_momentum_sum_poly_schedule_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ γ α δ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {δSeq : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hK : 1 ≤ K) (hγ : 0 < γ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hδ_nonneg : 0 ≤ 1 + δ) (hδSeq : ∀ k < K, δSeq k ≤ δ)
    (hm0 : m 0 = gStoch 0)
    (hm : ∀ k < K, ∀ ω, m (k + 1) ω =
      (1 - polyMomentumSchedule α k) • m k ω + polyMomentumSchedule α k • gStoch k ω)
    (hlmo : ∀ k < K, ∀ ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δSeq k))
    (hx : ∀ k < K, ∀ ω, x (k + 1) ω = x k ω + polyStepSchedule γ k • dHat k ω) :
    ∑ k ∈ Finset.range K,
        polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ ≤
      5 * γ * ρ * σ / α +
        (3 * Real.sqrt 2 * ρ * σ * γ * Real.sqrt α +
          6 * L * (1 + δ) * (γ ^ 2 / α)) * Real.log ((K : ℝ) + 1) := by
  have hterm : ∀ k ∈ Finset.range K,
      polyStepSchedule γ k * ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ ≤
        polyStepSchedule γ k *
          (∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t)) * (ρ * σ) +
        polyStepSchedule γ k *
          (Real.sqrt (∑ t ∈ Finset.range (k + 1),
            polyMomentumSchedule α t ^ 2 *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) * (ρ * σ)) +
        polyStepSchedule γ k *
          (L * ∑ t ∈ Finset.range (k + 1),
            polyStepSchedule γ t * (1 + δ) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) := by
    intro k hk
    have hkK : k < K := Finset.mem_range.1 hk
    have hstep_nn : 0 ≤ polyStepSchedule γ k := by rw [polyStepSchedule_apply]; positivity
    have hsymm : ∫ ω, q (g (x k ω) - m (k + 1) ω) ∂μ =
        ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        isDualNormPair_sub_comm_right hd _ _)
    rw [hsymm]
    have hlem := momentum_error_time_varying_le (T := k + 1) hd hρ hcompat hf hg_cont hx_adapt
      horacle (Nat.succ_le_succ (Nat.zero_le k)) hm0
      (fun t _ ↦ polyMomentumSchedule_mem_Icc hα t)
      (fun t _ ↦ by rw [polyStepSchedule_apply]; positivity)
      (fun t ht ω ↦ hm t (by omega) ω)
      (fun t ht ω ↦ hlmo t (by omega) ω)
      (fun t ht ω ↦ hx t (by omega) ω)
    simp only [Nat.add_sub_cancel] at hlem
    have hdrift_mono :
        ∑ t ∈ Finset.range (k + 1),
          polyStepSchedule γ t * (1 + δSeq t) *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) ≤
        ∑ t ∈ Finset.range (k + 1),
          polyStepSchedule γ t * (1 + δ) *
            ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have htK : t < K := by have := Finset.mem_range.1 ht; omega
      have hprod_nn : 0 ≤ ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) :=
        Finset.prod_nonneg fun τ _ ↦ sub_nonneg.2 (polyMomentumSchedule_mem_Icc hα τ).2
      have hgt_nn : 0 ≤ polyStepSchedule γ t := by rw [polyStepSchedule_apply]; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hδSeq t htK]) hgt_nn) hprod_nn
    have hlem' : ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ ≤
        (∏ t ∈ Finset.range (k + 1), (1 - polyMomentumSchedule α t)) * (ρ * σ) +
          Real.sqrt (∑ t ∈ Finset.range (k + 1),
            polyMomentumSchedule α t ^ 2 *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ)) * (ρ * σ) +
          L * ∑ t ∈ Finset.range (k + 1),
            polyStepSchedule γ t * (1 + δ) *
              ∏ τ ∈ Finset.Ico (t + 1) (k + 1), (1 - polyMomentumSchedule α τ) :=
      hlem.trans (by linarith [mul_le_mul_of_nonneg_left hdrift_mono hf.nonneg])
    have hmul := mul_le_mul_of_nonneg_left hlem' hstep_nn
    linarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib] at hsum
  have h1 := sum_poly_init_le hγ hα hρ.le horacle.nonneg K
  have h2 := sum_poly_noise_le hγ hα hρ.le horacle.nonneg hK
  have h3 := sum_poly_drift_le hf.nonneg hγ hα hδ_nonneg hK
  linarith

end PolynomialSchedules

end Papers.arxiv_2510_19933
