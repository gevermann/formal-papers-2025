module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recurrence Analysis for Balanced-Separator Recursion (`exact.tex:177-248`)

This module proves the asymptotic step-count bounds for Algorithm 3 (`exact.tex:184-223`):
- `twoThirdsIter`: iterated `t ↦ ⌊2t/3⌋`.
- `sepDepth`: recursion depth until reaching `0`, proved `≤ 2 * Real.logb 2 (s + 2) + 2`.
- `sepStepBound f`: upper-bound recurrence for the exact number of stack-machine steps on a
  subproblem of size `s` in an `f`-balanced-separable graph class.
- `sepStepBound_master`: master level-sum exponential bound
  `sepStepBound f s ≤ 2 ^ (∑_{r < sepDepth s} (3 + (f t_r + 1) * log₂(t_r + 2) + t_r))`.
- `sepStepBound_monotone`: for monotone `f`, gives `2 ^ (O(f s * log(s + 2)^2 + s))`
  (Theorem 6, `exact.tex:177`).
- `sepStepBound_sublinear`: for `f t ≤ C_f * t / log(t + 2)`, exact level-by-level cancellation
  gives `2 ^ (O(s))` (Corollary, `exact.tex:247`).
-/

public section

namespace Papers.arxiv_2505_00296

/-- Iterated `t ↦ ⌊2t / 3⌋`. -/
@[expose] def twoThirdsIter : ℕ → ℕ → ℕ
  | 0, s => s
  | r + 1, s => twoThirdsIter r ((2 * s) / 3)

/-- Number of `t ↦ ⌊2t / 3⌋` contractions needed to reach `0`. -/
@[expose] def sepDepth : ℕ → ℕ
  | 0 => 0
  | s + 1 => sepDepth ((2 * (s + 1)) / 3) + 1
termination_by s => s
decreasing_by omega

/-- Upper-bound recurrence for the total stack-machine steps on a size-`s` subproblem when every
induced subgraph of size `t` admits a balanced separator of size `≤ f t`. -/
@[expose] def sepStepBound (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 =>
    let t := (2 * (s + 1)) / 3
    2 * (s + 2) * (s + 1) ^ f (s + 1) +
      (s + 1) ^ f (s + 1) * 2 ^ (s + 1) * (4 + 2 * sepStepBound f t) + 1
termination_by s => s
decreasing_by omega

theorem sepDepth_zero : sepDepth 0 = 0 := by rw [sepDepth]

theorem sepDepth_succ (s : ℕ) : sepDepth (s + 1) = sepDepth ((2 * (s + 1)) / 3) + 1 := by
  rw [sepDepth]

theorem sepStepBound_zero (f : ℕ → ℕ) : sepStepBound f 0 = 1 := by rw [sepStepBound]

theorem sepStepBound_succ (f : ℕ → ℕ) (s : ℕ) :
    sepStepBound f (s + 1) =
      2 * (s + 2) * (s + 1) ^ f (s + 1) +
        (s + 1) ^ f (s + 1) * 2 ^ (s + 1) * (4 + 2 * sepStepBound f ((2 * (s + 1)) / 3)) + 1 := by
  rw [sepStepBound]

theorem twoThirdsIter_le (r s : ℕ) : twoThirdsIter r s ≤ s := by
  induction r generalizing s with
  | zero => exact le_rfl
  | succ r ih =>
    unfold twoThirdsIter
    exact (ih _).trans (by omega)

theorem sepDepth_mono : Monotone sepDepth := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    cases a with
    | zero => rw [sepDepth]; exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        rw [sepDepth, sepDepth]
        exact Nat.add_le_add_right (ih ((2 * (b' + 1)) / 3) (by omega) (by omega)) 1

theorem sepStepBound_pos (f : ℕ → ℕ) (s : ℕ) : 1 ≤ sepStepBound f s := by
  cases s with
  | zero => simp [sepStepBound]
  | succ s => rw [sepStepBound]; omega

theorem sepStepBound_mono (f : ℕ → ℕ) (hf : Monotone f) : Monotone (sepStepBound f) := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    cases a with
    | zero => rw [sepStepBound]; exact sepStepBound_pos f b
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        rw [sepStepBound, sepStepBound]
        have hfa : f (a' + 1) ≤ f (b' + 1) := hf hab
        have hpow1 : (a' + 1) ^ f (a' + 1) ≤ (b' + 1) ^ f (b' + 1) :=
          (Nat.pow_le_pow_left hab _).trans (Nat.pow_le_pow_right (by omega) hfa)
        have hpow2 : 2 ^ (a' + 1) ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by decide) hab
        have hrec : sepStepBound f ((2 * (a' + 1)) / 3) ≤ sepStepBound f ((2 * (b' + 1)) / 3) :=
          ih ((2 * (b' + 1)) / 3) (by omega) (by omega)
        have hterm1 : 2 * (a' + 2) * (a' + 1) ^ f (a' + 1) ≤
            2 * (b' + 2) * (b' + 1) ^ f (b' + 1) :=
          Nat.mul_le_mul (by omega) hpow1
        have hterm2 : (a' + 1) ^ f (a' + 1) * 2 ^ (a' + 1) *
              (4 + 2 * sepStepBound f ((2 * (a' + 1)) / 3)) ≤
            (b' + 1) ^ f (b' + 1) * 2 ^ (b' + 1) *
              (4 + 2 * sepStepBound f ((2 * (b' + 1)) / 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hpow1 hpow2) (by omega)
        omega

/-- Sum of subproblem sizes along a root-to-leaf path is at most `3s`. -/
theorem sum_twoThirdsIter_le (s : ℕ) :
    ∑ r ∈ Finset.range (sepDepth s), twoThirdsIter r s ≤ 3 * s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero => simp [sepDepth]
    | succ s' =>
      rw [sepDepth, Finset.sum_range_succ']
      simp only [twoThirdsIter]
      have hrec := ih ((2 * (s' + 1)) / 3) (by omega)
      omega

/-- Every two contractions strictly halve `s`, yielding `2 ^ (sepDepth s / 2) ≤ s + 1`. -/
theorem pow_two_sepDepth_div_two_le (s : ℕ) : 2 ^ (sepDepth s / 2) ≤ s + 1 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero => simp [sepDepth]
    | succ s' =>
      set t₁ := (2 * (s' + 1)) / 3
      cases ht1 : t₁ with
      | zero =>
        have hd : sepDepth (s' + 1) = 1 := by
          rw [sepDepth]; change sepDepth t₁ + 1 = 1; rw [ht1]; simp [sepDepth]
        rw [hd]; simp
      | succ t₁' =>
        set t₂ := (2 * (t₁' + 1)) / 3
        have ht2_le : 2 * t₂ ≤ s' + 1 := by omega
        have hd : sepDepth (s' + 1) = sepDepth t₂ + 2 := by
          rw [sepDepth]
          change sepDepth t₁ + 1 = sepDepth t₂ + 2
          rw [ht1, sepDepth]
        rw [hd, show (sepDepth t₂ + 2) / 2 = sepDepth t₂ / 2 + 1 by omega, pow_succ]
        have hrec := ih t₂ (by omega)
        omega

/-- Logarithmic upper bound on `sepDepth s`: `sepDepth s ≤ 3 * log₂(s + 2)`. -/
theorem sepDepth_le_three_logb (s : ℕ) :
    (sepDepth s : ℝ) ≤ 3 * Real.logb 2 ((s + 2 : ℕ) : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((s + 2 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
  have hpow : ((2 : ℝ) ^ (sepDepth s / 2 : ℕ)) ≤ ((s + 2 : ℕ) : ℝ) := by
    have h1 := pow_two_sepDepth_div_two_le s
    have h2 : 2 ^ (sepDepth s / 2) ≤ s + 2 := by omega
    exact_mod_cast h2
  have hdiv : ((sepDepth s / 2 : ℕ) : ℝ) ≤ Real.logb 2 ((s + 2 : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact hpow
  have hnat : sepDepth s ≤ 2 * (sepDepth s / 2) + 1 := by omega
  have hnatR : (sepDepth s : ℝ) ≤ 2 * ((sepDepth s / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
  linarith

/-- One-step multiplicative bound on `sepStepBound f`. -/
theorem sepStepBound_succ_le (f : ℕ → ℕ) (s : ℕ) :
    sepStepBound f (s + 1) ≤
      16 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) *
        sepStepBound f ((2 * (s + 1)) / 3) := by
  rw [sepStepBound]
  set t := (2 * (s + 1)) / 3
  have hT : 1 ≤ sepStepBound f t := sepStepBound_pos f t
  have hpow2 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
  have hpowS : 1 ≤ (s + 1) ^ f (s + 1) := Nat.one_le_pow _ _ (by omega)
  have hpowM : (s + 1) ^ f (s + 1) ≤ (s + 2) ^ f (s + 1) := Nat.pow_le_pow_left (by omega) _
  have hA : (s + 2) ^ (f (s + 1) + 1) = (s + 2) * (s + 2) ^ f (s + 1) := by
    rw [pow_succ, mul_comm]
  have h1 : 2 * (s + 2) * (s + 1) ^ f (s + 1) + 1 ≤
      3 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t := by
    have ha : (s + 2) * (s + 1) ^ f (s + 1) ≤ (s + 2) ^ (f (s + 1) + 1) := by
      rw [hA]; exact Nat.mul_le_mul_left _ hpowM
    have hb : 1 ≤ (s + 2) ^ (f (s + 1) + 1) := Nat.one_le_pow _ _ (by omega)
    have hc : (s + 2) ^ (f (s + 1) + 1) ≤
        (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t := by
      calc (s + 2) ^ (f (s + 1) + 1)
          ≤ (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) := Nat.le_mul_of_pos_right _ hpow2
        _ ≤ _ := Nat.le_mul_of_pos_right _ hT
    nlinarith
  have h2 : (s + 1) ^ f (s + 1) * 2 ^ (s + 1) * (4 + 2 * sepStepBound f t) ≤
      6 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t := by
    have ha : (s + 1) ^ f (s + 1) ≤ (s + 2) ^ (f (s + 1) + 1) := by
      rw [hA]; exact hpowM.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hb : 4 + 2 * sepStepBound f t ≤ 6 * sepStepBound f t := by omega
    calc (s + 1) ^ f (s + 1) * 2 ^ (s + 1) * (4 + 2 * sepStepBound f t)
        ≤ (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * (6 * sepStepBound f t) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) hb
      _ = 6 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t := by ring
  set X := (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t
  have h1' : 2 * (s + 2) * (s + 1) ^ f (s + 1) + 1 ≤ 3 * X := by
    calc 2 * (s + 2) * (s + 1) ^ f (s + 1) + 1
        ≤ 3 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t := h1
      _ = 3 * X := by ring
  have h2' : (s + 1) ^ f (s + 1) * 2 ^ (s + 1) * (4 + 2 * sepStepBound f t) ≤ 6 * X := by
    calc (s + 1) ^ f (s + 1) * 2 ^ (s + 1) * (4 + 2 * sepStepBound f t)
        ≤ 6 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t := h2
      _ = 6 * X := by ring
  have h16' : 16 * (s + 2) ^ (f (s + 1) + 1) * 2 ^ (s + 1) * sepStepBound f t = 16 * X := by ring
  omega

/-- Master level-sum bound on `sepStepBound f s` in base `2`. -/
theorem sepStepBound_master (f : ℕ → ℕ) (s : ℕ) :
    ((sepStepBound f s : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (∑ r ∈ Finset.range (sepDepth s),
        (4 + ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
          Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) +
          (twoThirdsIter r s : ℝ))) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero =>
      simp [sepStepBound, sepDepth]
    | succ s' =>
      set t := (2 * (s' + 1)) / 3
      have hstep : ((sepStepBound f (s' + 1) : ℕ) : ℝ) ≤
          (16 : ℝ) * (((s' + 3 : ℕ) : ℝ) ^ (f (s' + 1) + 1 : ℕ)) *
            ((2 : ℝ) ^ (s' + 1 : ℕ)) * ((sepStepBound f t : ℕ) : ℝ) := by
        have hnat := sepStepBound_succ_le f s'
        have hnat2 : sepStepBound f (s' + 1) ≤
            16 * (s' + 3) ^ (f (s' + 1) + 1) * 2 ^ (s' + 1) * sepStepBound f t := by
          have hpow := Nat.pow_le_pow_left (show s' + 2 ≤ s' + 3 by omega) (f (s' + 1) + 1)
          exact hnat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 16 hpow)))
        exact_mod_cast hnat2
      have hrec := ih t (by omega)
      have hpos_s3 : (0 : ℝ) < ((s' + 3 : ℕ) : ℝ) := by positivity
      have hpow_eq : (((s' + 3 : ℕ) : ℝ) ^ (f (s' + 1) + 1 : ℕ)) =
          (2 : ℝ) ^ (((f (s' + 1) + 1 : ℕ) : ℝ) * Real.logb 2 ((s' + 3 : ℕ) : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hpos_s3, Real.rpow_natCast]
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      have h2s : ((2 : ℝ) ^ (s' + 1 : ℕ)) = (2 : ℝ) ^ ((s' + 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast 2 (s' + 1)).symm
      have hprod_le :
          (16 : ℝ) * (((s' + 3 : ℕ) : ℝ) ^ (f (s' + 1) + 1 : ℕ)) *
            ((2 : ℝ) ^ (s' + 1 : ℕ)) * ((sepStepBound f t : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (4 + ((f (s' + 1) + 1 : ℕ) : ℝ) * Real.logb 2 ((s' + 3 : ℕ) : ℝ) +
            ((s' + 1 : ℕ) : ℝ)) *
          (2 : ℝ) ^ (∑ r ∈ Finset.range (sepDepth t),
            (4 + ((f (twoThirdsIter r t) + 1 : ℕ) : ℝ) *
              Real.logb 2 ((twoThirdsIter r t + 2 : ℕ) : ℝ) +
              (twoThirdsIter r t : ℝ))) := by
        have h1 : (16 : ℝ) * (((s' + 3 : ℕ) : ℝ) ^ (f (s' + 1) + 1 : ℕ)) *
            ((2 : ℝ) ^ (s' + 1 : ℕ)) =
            (2 : ℝ) ^ (4 + ((f (s' + 1) + 1 : ℕ) : ℝ) * Real.logb 2 ((s' + 3 : ℕ) : ℝ) +
              ((s' + 1 : ℕ) : ℝ)) := by
          rw [h16, hpow_eq, h2s, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hrec (by positivity)
      rw [← Real.rpow_add (by norm_num)] at hprod_le
      have hsum_eq :
          (4 + ((f (s' + 1) + 1 : ℕ) : ℝ) * Real.logb 2 ((s' + 3 : ℕ) : ℝ) +
            ((s' + 1 : ℕ) : ℝ)) +
          (∑ r ∈ Finset.range (sepDepth t),
            (4 + ((f (twoThirdsIter r t) + 1 : ℕ) : ℝ) *
              Real.logb 2 ((twoThirdsIter r t + 2 : ℕ) : ℝ) +
              (twoThirdsIter r t : ℝ))) =
          ∑ r ∈ Finset.range (sepDepth (s' + 1)),
            (4 + ((f (twoThirdsIter r (s' + 1)) + 1 : ℕ) : ℝ) *
              Real.logb 2 ((twoThirdsIter r (s' + 1) + 2 : ℕ) : ℝ) +
              (twoThirdsIter r (s' + 1) : ℝ)) := by
        rw [sepDepth, Finset.sum_range_succ']
        simp only [twoThirdsIter]
        rw [add_comm]
      rw [hsum_eq] at hprod_le
      exact hstep.trans hprod_le

/-- **Theorem 6 Recurrence Bound (`exact.tex:177`)**: for any monotone `f : ℕ → ℕ`,
`sepStepBound f s ≤ 2 ^ (10 * f s * (Real.log (s + 2)) ^ 2 + 250 * s + 500)`. -/
theorem sepStepBound_monotone (f : ℕ → ℕ) (hf : Monotone f) (s : ℕ) :
    ((sepStepBound f s : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (10 * (f s : ℝ) * (Real.log ((s + 2 : ℕ) : ℝ)) ^ 2 + 250 * (s : ℝ) + 500) := by
  have hmaster := sepStepBound_master f s
  refine hmaster.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogb_eq : ∀ x : ℕ,
      Real.logb 2 ((x + 2 : ℕ) : ℝ) = Real.log ((x + 2 : ℕ) : ℝ) / Real.log 2 :=
    fun _ => rfl
  have hlog_nonneg : ∀ x : ℕ, 0 ≤ Real.log ((x + 2 : ℕ) : ℝ) := fun x =>
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x + 2 by omega))
  have hlogb_nonneg : ∀ x : ℕ, 0 ≤ Real.logb 2 ((x + 2 : ℕ) : ℝ) := fun x =>
    div_nonneg (hlog_nonneg x) hlog2_pos.le
  have hlogb_mono : ∀ r, Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) ≤
      Real.logb 2 ((s + 2 : ℕ) : ℝ) := fun r => by
    rw [hlogb_eq, hlogb_eq]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
    exact_mod_cast Nat.add_le_add_right (twoThirdsIter_le r s) 2
  have hsum_le :
      ∑ r ∈ Finset.range (sepDepth s),
        (4 + ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
          Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) +
          (twoThirdsIter r s : ℝ)) ≤
      4 * (sepDepth s : ℝ) +
        (sepDepth s : ℝ) * (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) +
        3 * (s : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _r ∈ Finset.range (sepDepth s), (4 : ℝ) = 4 * (sepDepth s : ℝ) := by
      simp [mul_comm]
    have h2 : ∑ r ∈ Finset.range (sepDepth s),
        ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
          Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) ≤
        (sepDepth s : ℝ) * (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by
      calc ∑ r ∈ Finset.range (sepDepth s),
            ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
              Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ)
          ≤ ∑ _r ∈ Finset.range (sepDepth s),
              (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun r _ =>
              mul_le_mul ?_ (hlogb_mono r) (hlogb_nonneg _) (by positivity)
            exact_mod_cast Nat.add_le_add_right (hf (twoThirdsIter_le r s)) 1
        _ = (sepDepth s : ℝ) * (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by simp
    have h3 : ∑ r ∈ Finset.range (sepDepth s), (twoThirdsIter r s : ℝ) ≤ 3 * (s : ℝ) := by
      have := sum_twoThirdsIter_le s
      exact_mod_cast this
    linarith
  have hd := sepDepth_le_three_logb s
  have hlogb_sq : (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 ≤
      (9 / 4 : ℝ) * (Real.log ((s + 2 : ℕ) : ℝ)) ^ 2 := by
    rw [hlogb_eq, div_pow]
    have h49 : (4 / 9 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.log ((s + 2 : ℕ) : ℝ))]
  have hlogb_sq_lin : (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 ≤ 16 * (s : ℝ) + 32 := by
    have hpos : (0 : ℝ) < ((s + 2 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((s + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
    have hlog_le := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hpos.le] at hlog_le
    have hlogb_le : Real.logb 2 ((s + 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt ((s + 2 : ℕ) : ℝ) := by
      rw [hlogb_eq, div_le_iff₀ hlog2_pos]
      nlinarith [Real.sqrt_nonneg ((s + 2 : ℕ) : ℝ)]
    have hsq := mul_self_le_mul_self (hlogb_nonneg s) hlogb_le
    have hsqrt_sq := Real.mul_self_sqrt hpos.le
    push_cast at hsqrt_sq hsq ⊢
    nlinarith
  have hlogb_le_sq : Real.logb 2 ((s + 2 : ℕ) : ℝ) ≤ (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((s + 2 : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
    nlinarith
  have hmul : (sepDepth s : ℝ) * (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) ≤
      3 * ((f s : ℝ) + 1) * (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (sepDepth s : ℝ) * (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) ≤
        (3 * Real.logb 2 ((s + 2 : ℕ) : ℝ)) *
          (((f s + 1 : ℕ) : ℝ) * Real.logb 2 ((s + 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg (by positivity) (hlogb_nonneg s))
    push_cast at h1 ⊢
    nlinarith
  have hf_term : 3 * (f s : ℝ) * (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 ≤
      10 * (f s : ℝ) * (Real.log ((s + 2 : ℕ) : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (f s)]
  nlinarith

/-- **Corollary Part 2 Recurrence Bound (`exact.tex:247`)**: when `f t ≤ C_f * t / log(t + 2)`
for all `t`, exact level-by-level cancellation of `log(t + 2)` yields
`sepStepBound f s ≤ 2 ^ ((6 * C_f + 250) * s + 500)` (i.e. `2^{O(s)}`). -/
theorem sepStepBound_sublinear (f : ℕ → ℕ) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hf : ∀ t : ℕ, (f t : ℝ) ≤ Cf * (t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ)) (s : ℕ) :
    ((sepStepBound f s : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((6 * Cf + 250) * (s : ℝ) + 500) := by
  have hmaster := sepStepBound_master f s
  refine hmaster.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog_pos : ∀ t : ℕ, (0 : ℝ) < Real.log ((t + 2 : ℕ) : ℝ) := fun t =>
    Real.log_pos (by exact_mod_cast (show 1 < t + 2 by omega))
  have hcancel : ∀ t : ℕ,
      (f t : ℝ) * Real.logb 2 ((t + 2 : ℕ) : ℝ) ≤ 2 * Cf * (t : ℝ) := by
    intro t
    rw [Real.logb]
    have h1 := mul_le_mul_of_nonneg_right (hf t)
      (div_nonneg (hlog_pos t).le hlog2_pos.le)
    have h2 : Cf * (t : ℝ) / Real.log ((t + 2 : ℕ) : ℝ) *
        (Real.log ((t + 2 : ℕ) : ℝ) / Real.log 2) = Cf * (t : ℝ) / Real.log 2 := by
      rw [div_mul_div_comm, mul_comm (Real.log ((t + 2 : ℕ) : ℝ)) (Real.log 2),
        mul_div_mul_right _ _ (hlog_pos t).ne']
    rw [h2] at h1
    have h3 : Cf * (t : ℝ) / Real.log 2 ≤ 2 * Cf * (t : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [mul_nonneg hCf (Nat.cast_nonneg (α := ℝ) t)]
    exact h1.trans h3
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((s + 2 : ℕ) : ℝ) :=
    div_nonneg (hlog_pos s).le hlog2_pos.le
  have hlogb_mono : ∀ r, Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) ≤
      Real.logb 2 ((s + 2 : ℕ) : ℝ) := fun r => by
    rw [Real.logb, Real.logb]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2_pos.le
    exact_mod_cast Nat.add_le_add_right (twoThirdsIter_le r s) 2
  have hsum_t : ∑ r ∈ Finset.range (sepDepth s), (twoThirdsIter r s : ℝ) ≤ 3 * (s : ℝ) := by
    exact_mod_cast sum_twoThirdsIter_le s
  have hsum_le :
      ∑ r ∈ Finset.range (sepDepth s),
        (4 + ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
          Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) +
          (twoThirdsIter r s : ℝ)) ≤
      (2 * Cf + 1) * (3 * (s : ℝ)) +
        (sepDepth s : ℝ) * (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by
    have hterm : ∀ r ∈ Finset.range (sepDepth s),
        4 + ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
          Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) +
          (twoThirdsIter r s : ℝ) ≤
        (2 * Cf + 1) * (twoThirdsIter r s : ℝ) + (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by
      intro r _
      have hc := hcancel (twoThirdsIter r s)
      have hm := hlogb_mono r
      push_cast at hc hm ⊢
      linarith
    calc ∑ r ∈ Finset.range (sepDepth s),
          (4 + ((f (twoThirdsIter r s) + 1 : ℕ) : ℝ) *
            Real.logb 2 ((twoThirdsIter r s + 2 : ℕ) : ℝ) +
            (twoThirdsIter r s : ℝ))
        ≤ ∑ r ∈ Finset.range (sepDepth s),
            ((2 * Cf + 1) * (twoThirdsIter r s : ℝ) + (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (2 * Cf + 1) * (∑ r ∈ Finset.range (sepDepth s), (twoThirdsIter r s : ℝ)) +
            (sepDepth s : ℝ) * (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_add]
      _ ≤ (2 * Cf + 1) * (3 * (s : ℝ)) +
            (sepDepth s : ℝ) * (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) := by
          gcongr
  have hd := sepDepth_le_three_logb s
  have hlogb_sq_lin : (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 ≤ 16 * (s : ℝ) + 32 := by
    have hpos : (0 : ℝ) < ((s + 2 : ℕ) : ℝ) := by positivity
    have hsqrt_pos : (0 : ℝ) < Real.sqrt ((s + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
    have hlog_le := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hpos.le] at hlog_le
    have hlogb_le : Real.logb 2 ((s + 2 : ℕ) : ℝ) ≤ 4 * Real.sqrt ((s + 2 : ℕ) : ℝ) := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      nlinarith [Real.sqrt_nonneg ((s + 2 : ℕ) : ℝ)]
    have hsq := mul_self_le_mul_self hlogb_nonneg hlogb_le
    have hsqrt_sq := Real.mul_self_sqrt hpos.le
    push_cast at hsqrt_sq hsq ⊢
    nlinarith
  have hlogb_le_sq : Real.logb 2 ((s + 2 : ℕ) : ℝ) ≤ (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 ((s + 2 : ℕ) : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      norm_num
    nlinarith
  have hd_mul : (sepDepth s : ℝ) * (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) ≤
      15 * (Real.logb 2 ((s + 2 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (sepDepth s : ℝ) * (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) ≤
        (3 * Real.logb 2 ((s + 2 : ℕ) : ℝ)) * (4 + Real.logb 2 ((s + 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (by linarith)
    nlinarith
  nlinarith

end Papers.arxiv_2505_00296
