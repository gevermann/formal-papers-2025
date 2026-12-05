module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.Defs

import PaperLib.Combinatorics.Enumerative.FubiniPolynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Basic Properties of Durrmeyer Coefficients and the MKZ-GS Operator (`arXiv:2506.14392`)

Establishes the Euler beta integral, moment formulas, bounds, and recurrence for the Durrmeyer
coefficients `u_{n,k}(f)`, the MKZ basis summation and differential identities, termwise
differentiability of `M_n f` on `(-1, 1)`, and pointwise Korovkin convergence `M_s f x → f x`.
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ### 1. Binomial Helpers, Beta Integral, and Durrmeyer Coefficients `u_{n,k}(f)` -/

private theorem choose_mul_factorial_eq (n k : ℕ) :
    ((n + k).choose k : ℝ) * (k.factorial : ℝ) * (n.factorial : ℝ) = ((n + k).factorial : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast h

private theorem binom_step_k (n k : ℕ) :
    ((k : ℝ) + 1) * ((n + (k + 1)).choose (k + 1) : ℝ) =
      ((n : ℝ) + (k : ℝ) + 1) * ((n + k).choose k : ℝ) := by
  have h1 := choose_mul_factorial_eq n (k + 1)
  have h2 := choose_mul_factorial_eq n k
  have h3 : n + (k + 1) = n + k + 1 := by omega
  rw [h3, Nat.factorial_succ (n + k), Nat.factorial_succ k] at h1
  push_cast at h1 ⊢
  have hne : (k.factorial : ℝ) * (n.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  apply mul_right_cancel₀ hne
  rw [h3]
  calc
    ((k : ℝ) + 1) * ((n + k + 1).choose (k + 1) : ℝ) * ((k.factorial : ℝ) * (n.factorial : ℝ))
        = ((n + k + 1).choose (k + 1) : ℝ) * (((k : ℝ) + 1) * (k.factorial : ℝ)) *
            (n.factorial : ℝ) := by ring
    _ = ((n : ℝ) + (k : ℝ) + 1) * ((n + k).factorial : ℝ) := by linear_combination h1
    _ = ((n : ℝ) + (k : ℝ) + 1) * (((n + k).choose k : ℝ) * (k.factorial : ℝ) *
            (n.factorial : ℝ)) := by rw [← h2]
    _ = ((n : ℝ) + (k : ℝ) + 1) * ((n + k).choose k : ℝ) *
            ((k.factorial : ℝ) * (n.factorial : ℝ)) := by ring

private theorem binom_step_n (n k : ℕ) :
    ((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ) =
      ((n : ℝ) + (k : ℝ) + 1) * ((n + k).choose k : ℝ) := by
  have h1 := choose_mul_factorial_eq (n + 1) k
  have h2 := choose_mul_factorial_eq n k
  have h3 : n + 1 + k = n + k + 1 := by omega
  rw [h3, Nat.factorial_succ (n + k), Nat.factorial_succ n] at h1
  push_cast at h1 ⊢
  have hne : (k.factorial : ℝ) * (n.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  apply mul_right_cancel₀ hne
  rw [h3]
  calc
    ((n : ℝ) + 1) * ((n + k + 1).choose k : ℝ) * ((k.factorial : ℝ) * (n.factorial : ℝ))
        = ((n + k + 1).choose k : ℝ) * (k.factorial : ℝ) *
            (((n : ℝ) + 1) * (n.factorial : ℝ)) := by ring
    _ = ((n : ℝ) + (k : ℝ) + 1) * ((n + k).factorial : ℝ) := by linear_combination h1
    _ = ((n : ℝ) + (k : ℝ) + 1) * (((n + k).choose k : ℝ) * (k.factorial : ℝ) *
            (n.factorial : ℝ)) := by rw [← h2]
    _ = ((n : ℝ) + (k : ℝ) + 1) * ((n + k).choose k : ℝ) *
            ((k.factorial : ℝ) * (n.factorial : ℝ)) := by ring

private theorem binom_swap (n k : ℕ) :
    ((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ) =
      ((k : ℝ) + 1) * ((n + (k + 1)).choose (k + 1) : ℝ) := by
  rw [binom_step_n, binom_step_k]

private theorem hasDerivAt_one_sub_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ m) (-((m : ℝ) * (1 - x) ^ (m - 1))) x := by
  have h := ((hasDerivAt_id x).const_sub (1 : ℝ)).pow m
  convert h using 1
  · ext t; simp
  · simp only [id]; ring

theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp [ha]
  | succ b ih =>
    have h_deriv : ∀ t : ℝ, HasDerivAt
        (fun s => (s ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) * (1 - s) ^ (b + 1))
        (t ^ a * (1 - t) ^ (b + 1) -
          ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * (t ^ (a + 1) * (1 - t) ^ b)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) (t ^ a) t := by
        convert (hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ) using 1
        have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
        push_cast; field_simp [ha1]
      have h2 := hasDerivAt_one_sub_pow (b + 1) t
      simp only [Nat.add_sub_cancel] at h2
      convert h1.mul h2 using 1; ring
    have h_int : ∫ t in (0 : ℝ)..1,
        (t ^ a * (1 - t) ^ (b + 1) -
          ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * (t ^ (a + 1) * (1 - t) ^ b)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h_deriv t)]
      · simp [zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
      · exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul] at h_int
    have heq : ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1) =
        ((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      linarith
    rw [heq, ih (a + 1)]
    have hsum : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha1]

theorem mkzDurrmeyerCoeff_eq_integral_mkzBasis {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (f : ℝ → ℝ) :
    mkzDurrmeyerCoeff n k f =
      (n : ℝ) * ∫ t in (0 : ℝ)..1, mkzBasis n (k - 1) t * (1 - t) ^ (-2 : ℤ) * f t := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [mkzDurrmeyerCoeff_succ, Nat.add_sub_cancel]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht _
    have h1t : (1 - t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    rw [mkzBasis_apply]
    have hpow : (1 - t) ^ (n + 1) * (1 - t) ^ (-2 : ℤ) = (1 - t) ^ (n - 1) := by
      rw [← zpow_natCast (1 - t) (n + 1), ← zpow_add₀ h1t, ← zpow_natCast (1 - t) (n - 1)]
      congr 1; omega
    calc
      ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t
          = ((n + k).choose k : ℝ) * t ^ k *
              ((1 - t) ^ (n + 1) * (1 - t) ^ (-2 : ℤ)) * f t := by rw [hpow]
      _ = ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n + 1) *
              (1 - t) ^ (-2 : ℤ) * f t := by ring

theorem mkzDurrmeyerCoeff_one {n k : ℕ} (hn : 1 ≤ n) :
    mkzDurrmeyerCoeff n k (fun _ => 1) = 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [mkzDurrmeyerCoeff_succ]
    simp only [mul_one]
    rw [show (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1)) =
        (fun t : ℝ => ((n + k).choose k : ℝ) * (t ^ k * (1 - t) ^ (n - 1))) by ext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hsum : k + (n - 1) + 1 = n + k := by omega
    rw [hsum]
    have hfac := choose_mul_factorial_eq n k
    have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hdenom : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hdenom]
    linear_combination hfac - ((n + k).choose k : ℝ) * (k.factorial : ℝ) * hn_fac

theorem mkzDurrmeyerCoeff_id {n k : ℕ} (hn : 1 ≤ n) :
    mkzDurrmeyerCoeff n k id = (k : ℝ) / ((n : ℝ) + k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [mkzDurrmeyerCoeff_succ]
    rw [show (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * id t) =
        (fun t : ℝ => ((n + k).choose k : ℝ) * (t ^ (k + 1) * (1 - t) ^ (n - 1))) by
      ext t; simp [pow_succ]; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hsum : k + 1 + (n - 1) + 1 = n + k + 1 := by omega
    rw [hsum, Nat.factorial_succ (n + k), Nat.factorial_succ k]
    have hfac := choose_mul_factorial_eq n k
    have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hdenom1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdenom2 : ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hdenom1, hdenom2]
    linear_combination ((n : ℝ) + (k : ℝ) + 1) *
      (hfac - ((n + k).choose k : ℝ) * (k.factorial : ℝ) * hn_fac)

theorem mkzDurrmeyerCoeff_sq {n k : ℕ} (hn : 1 ≤ n) :
    mkzDurrmeyerCoeff n k (fun t => t ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) / (((n : ℝ) + k) * ((n : ℝ) + k + 1)) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [mkzDurrmeyerCoeff_succ]
    rw [show (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * t ^ 2) =
        (fun t : ℝ => ((n + k).choose k : ℝ) * (t ^ (k + 2) * (1 - t) ^ (n - 1))) by
      ext t; rw [pow_add]; ring]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hsum : k + 2 + (n - 1) + 1 = n + k + 2 := by omega
    rw [hsum, Nat.factorial_succ (n + k + 1), Nat.factorial_succ (n + k),
      Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    have hfac := choose_mul_factorial_eq n k
    have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hdenom1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdenom2 : ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
    have hdenom3 : ((n : ℝ) + (k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hdenom1, hdenom2, hdenom3]
    linear_combination ((n : ℝ) + (k : ℝ) + 1) * ((n : ℝ) + (k : ℝ) + 2) *
      (hfac - ((n + k).choose k : ℝ) * (k.factorial : ℝ) * hn_fac)

theorem intervalIntegrable_weight_mul {n k : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable
      (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t) volume 0 1 :=
  hf.continuousOn_mul (by fun_prop)

theorem mkzDurrmeyerCoeff_congr_Ico {n k : ℕ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x = g x) :
    mkzDurrmeyerCoeff n k f = mkzDurrmeyerCoeff n k g := by
  cases k with
  | zero => simp only [mkzDurrmeyerCoeff_zero]; exact h 0 ⟨le_rfl, zero_lt_one⟩
  | succ k =>
    simp only [mkzDurrmeyerCoeff_succ]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hmem
    rw [h t ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩]

theorem mkzDurrmeyerCoeff_nonneg {n k : ℕ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f t) :
    0 ≤ mkzDurrmeyerCoeff n k f := by
  cases k with
  | zero => simp only [mkzDurrmeyerCoeff_zero]; exact hf 0 ⟨le_rfl, zero_lt_one⟩
  | succ k =>
    rw [mkzDurrmeyerCoeff_succ]
    refine mul_nonneg (Nat.cast_nonneg n) ?_
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioo
    intro t ht
    refine mul_nonneg ?_ (hf t ⟨ht.1.le, ht.2⟩)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))
      (pow_nonneg (sub_nonneg.mpr ht.2.le) _)

theorem mkzDurrmeyerCoeff_add {n k : ℕ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    mkzDurrmeyerCoeff n k (fun t => f t + g t) =
      mkzDurrmeyerCoeff n k f + mkzDurrmeyerCoeff n k g := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [mkzDurrmeyerCoeff_succ]
    rw [show (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * (f t + g t)) =
        (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t +
          ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * g t) by ext t; ring]
    rw [intervalIntegral.integral_add (intervalIntegrable_weight_mul hf)
      (intervalIntegrable_weight_mul hg), mul_add]

theorem mkzDurrmeyerCoeff_smul {n k : ℕ} (c : ℝ) (f : ℝ → ℝ) :
    mkzDurrmeyerCoeff n k (fun t => c * f t) = c * mkzDurrmeyerCoeff n k f := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [mkzDurrmeyerCoeff_succ]
    rw [show (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * (c * f t)) =
        (fun t : ℝ => c * (((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t)) by
      ext t; ring]
    rw [intervalIntegral.integral_const_mul]; ring

theorem mkzDurrmeyerCoeff_sub {n k : ℕ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    mkzDurrmeyerCoeff n k (fun t => f t - g t) =
      mkzDurrmeyerCoeff n k f - mkzDurrmeyerCoeff n k g := by
  have := mkzDurrmeyerCoeff_add (n := n) (k := k) hf (hg.const_mul (-1))
  rw [mkzDurrmeyerCoeff_smul] at this
  simpa [sub_eq_add_neg] using this

theorem mkzDurrmeyerCoeff_mono {n k : ℕ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ t ∈ Set.Ico (0 : ℝ) 1, f t ≤ g t) :
    mkzDurrmeyerCoeff n k f ≤ mkzDurrmeyerCoeff n k g := by
  have h0 : 0 ≤ mkzDurrmeyerCoeff n k (fun t => g t - f t) :=
    mkzDurrmeyerCoeff_nonneg (fun t ht => sub_nonneg.mpr (hfg t ht))
  rw [mkzDurrmeyerCoeff_sub hg hf] at h0
  linarith

theorem abs_mkzDurrmeyerCoeff_le_of_bdd {n k : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {M : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hM : ∀ t ∈ Set.Ico (0 : ℝ) 1, |f t| ≤ M) :
    |mkzDurrmeyerCoeff n k f| ≤ M := by
  have hle : mkzDurrmeyerCoeff n k f ≤ M := by
    calc
      mkzDurrmeyerCoeff n k f ≤ mkzDurrmeyerCoeff n k (fun _ => M) :=
        mkzDurrmeyerCoeff_mono hf intervalIntegrable_const
          (fun t ht => (le_abs_self (f t)).trans (hM t ht))
      _ = M * mkzDurrmeyerCoeff n k (fun _ => 1) := by
        simpa using mkzDurrmeyerCoeff_smul (n := n) (k := k) M (fun _ => 1)
      _ = M := by rw [mkzDurrmeyerCoeff_one hn, mul_one]
  have hge : -M ≤ mkzDurrmeyerCoeff n k f := by
    calc
      -M = (-M) * mkzDurrmeyerCoeff n k (fun _ => 1) := by rw [mkzDurrmeyerCoeff_one hn, mul_one]
      _ = mkzDurrmeyerCoeff n k (fun _ => -M) := by
        simpa using (mkzDurrmeyerCoeff_smul (n := n) (k := k) (-M) (fun _ => 1)).symm
      _ ≤ mkzDurrmeyerCoeff n k f :=
        mkzDurrmeyerCoeff_mono intervalIntegrable_const hf
          (fun t ht => neg_le.mp ((neg_le_abs (f t)).trans (hM t ht)))
  exact abs_le.mpr ⟨hge, hle⟩

theorem intervalIntegrable_of_memLp_top_Ico {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    IntervalIntegrable f volume 0 1 := by
  have hfin : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
    (hf.mono_exponent (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrable le_rfl
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact h1.congr_set_ae (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc).symm

theorem abs_mkzDurrmeyerCoeff_le_essSupIco {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    |mkzDurrmeyerCoeff n k f| ≤ essSupIco f := by
  cases k with
  | zero => omega
  | succ k =>
    rw [mkzDurrmeyerCoeff_succ, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), |f t| ≤ essSupIco f := by
      have hne : eLpNormEssSup f (volume.restrict (Set.Ico (0 : ℝ) 1)) ≠ ⊤ := by
        have h1 := hf.eLpNorm_lt_top.ne
        rw [eLpNorm_exponent_top] at h1
        · exact h1
        · exact hf.aestronglyMeasurable
      have hess : essSupIco f = (eLpNormEssSup f (volume.restrict (Set.Ico (0 : ℝ) 1))).toReal := by
        rw [essSupIco_def, eLpNorm_exponent_top]
        exact hf.aestronglyMeasurable
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Set.Ico (0 : ℝ) 1))]
        with t ht
      rw [hess]
      exact (ENNReal.ofReal_le_iff_le_toReal hne).mp
        (by simpa [Real.eNorm_eq_ofReal_abs] using ht)
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), |f t| ≤ essSupIco f := by
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Ico]
    have hwint : IntegrableOn
        (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hi := intervalIntegrable_weight_mul (n := n) (k := k)
        (intervalIntegrable_of_memLp_top_Ico hf)
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hi
    have hconst_int : IntegrableOn
        (fun t : ℝ => ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * essSupIco f)
        (Set.Ioo (0 : ℝ) 1) volume := by
      have hi := intervalIntegrable_weight_mul (n := n) (k := k)
        (intervalIntegrable_const (c := essSupIco f))
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hi
    have hbound : |∫ t in (0 : ℝ)..1,
        ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t| ≤
        ∫ t in (0 : ℝ)..1,
          ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * essSupIco f := by
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine abs_integral_le_integral_abs.trans ?_
      apply MeasureTheory.integral_mono_ae hwint.abs hconst_int
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_Ioo] with t ht hft
      have hw0 : 0 ≤ ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))
          (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left hft hw0
    calc
      (n : ℝ) * |∫ t in (0 : ℝ)..1,
          ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t|
          ≤ (n : ℝ) * ∫ t in (0 : ℝ)..1,
              ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * essSupIco f :=
        mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)
      _ = mkzDurrmeyerCoeff n (k + 1) (fun _ => essSupIco f) := by rw [mkzDurrmeyerCoeff_succ]
      _ = essSupIco f * mkzDurrmeyerCoeff n (k + 1) (fun _ => 1) := by
        simpa using mkzDurrmeyerCoeff_smul (n := n) (k := k + 1) (essSupIco f) (fun _ => 1)
      _ = essSupIco f := by rw [mkzDurrmeyerCoeff_one hn, mul_one]

theorem mkzDurrmeyerCoeff_succ_n {n k : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    mkzDurrmeyerCoeff (n + 1) k f =
      (((n : ℝ) + k) / n) * mkzDurrmeyerCoeff n k f -
      ((k : ℝ) / n) * mkzDurrmeyerCoeff n (k + 1) f := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  cases k with
  | zero => simp [div_self hn0]
  | succ k =>
    simp only [mkzDurrmeyerCoeff_succ, Nat.add_sub_cancel]
    have hpow : ∀ t : ℝ, (1 - t) ^ n = (1 - t) ^ (n - 1) - t * (1 - t) ^ (n - 1) := by
      intro t
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hb1 := binom_step_n n k
    have hb2 := binom_swap n k
    have hfun : (fun t : ℝ => ((n + 1 : ℕ) : ℝ) *
        (((n + 1 + k).choose k : ℝ) * t ^ k * (1 - t) ^ n * f t)) =
        (fun t : ℝ => (((n : ℝ) + (k + 1 : ℕ)) / n) * ((n : ℝ) *
          (((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t)) -
        (((k + 1 : ℕ) : ℝ) / n) * ((n : ℝ) *
          (((n + (k + 1)).choose (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - 1) * f t))) := by
      ext t
      rw [hpow t, pow_succ]
      push_cast
      field_simp [hn0]
      linear_combination t ^ k * (1 - t) ^ (n - 1) * f t * hb1 -
        t ^ k * t * (1 - t) ^ (n - 1) * f t * hb2
    rw [← intervalIntegral.integral_const_mul, hfun]
    have hi1 : IntervalIntegrable
        (fun t : ℝ => (((n : ℝ) + (k + 1 : ℕ)) / n) * ((n : ℝ) *
          (((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * f t))) volume 0 1 :=
      ((intervalIntegrable_weight_mul (n := n) (k := k) hf).const_mul _).const_mul _
    have hi2 : IntervalIntegrable
        (fun t : ℝ => (((k + 1 : ℕ) : ℝ) / n) * ((n : ℝ) *
          (((n + (k + 1)).choose (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - 1) * f t)))
        volume 0 1 :=
      ((intervalIntegrable_weight_mul (n := n) (k := k + 1) hf).const_mul _).const_mul _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]

theorem mkzDurrmeyerCoeff_div_one_sub {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) (g : ℝ → ℝ) :
    mkzDurrmeyerCoeff s k (fun t => g t / (1 - t)) =
      (((s : ℝ) + k - 1) / ((s : ℝ) - 1)) * mkzDurrmeyerCoeff (s - 1) k g := by
  cases k with
  | zero => omega
  | succ k =>
    rcases s with _ | _ | m
    · omega
    · omega
    · simp only [mkzDurrmeyerCoeff_succ, Nat.add_sub_cancel]
      have hcongr : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
          ((m + 2 + k).choose k : ℝ) * t ^ k * (1 - t) ^ (m + 1) * (g t / (1 - t)) =
          ((m + 2 + k).choose k : ℝ) * (t ^ k * (1 - t) ^ m * g t) := by
        have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with t ht _
        have h1t : (1 - t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        rw [pow_succ]; field_simp [h1t]
      have hb := binom_step_n (m + 1) k
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
        show (fun t : ℝ => ((m + 1 + k).choose k : ℝ) * t ^ k * (1 - t) ^ m * g t) =
          (fun t : ℝ => ((m + 1 + k).choose k : ℝ) * (t ^ k * (1 - t) ^ m * g t)) by ext t; ring,
        intervalIntegral.integral_const_mul]
      push_cast at hb ⊢
      have hm_eq : m + 2 + k = m + 1 + 1 + k := by omega
      rw [hm_eq]
      field_simp [hm1]
      linear_combination ((m : ℝ) + 1) * (∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ m * g t) * hb

/-! ### 2. MKZ Basis Properties, Sums, and Differential Identities -/

theorem mkzBasis_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ mkzBasis n k x := by
  rw [mkzBasis_apply]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem hasSum_mkzBasis {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k => mkzBasis n k x) 1 := by
  have hxabs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hmul := (Real.hasSum_choose_add_mul_pow n hxabs).mul_right ((1 - x) ^ (n + 1))
  have h1x : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
  have hval : (1 - x)⁻¹ ^ (n + 1) * (1 - x) ^ (n + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h1x, one_pow]
  rw [hval] at hmul
  convert hmul using 1
  ext k
  rw [mkzBasis_apply, Nat.add_comm n k]

theorem tsum_mkzBasis {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∑' k, mkzBasis n k x = 1 :=
  (hasSum_mkzBasis hx).tsum_eq

private theorem hasDerivAt_mkzBasis (n k : ℕ) (x : ℝ) :
    HasDerivAt (mkzBasis n k)
      (((n + k).choose k : ℝ) *
        ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1) -
          ((n : ℝ) + 1) * x ^ k * (1 - x) ^ n)) x := by
  have hfun : mkzBasis n k = fun t => ((n + k).choose k : ℝ) * (t ^ k * (1 - t) ^ (n + 1)) := by
    ext t; simp [mkzBasis_apply]; ring
  rw [hfun]
  have h1 := hasDerivAt_pow k x
  have h2 := hasDerivAt_one_sub_pow (n + 1) x
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h2
  convert (h1.mul h2).const_mul ((n + k).choose k : ℝ) using 1; ring

private theorem deriv_mkzBasis_eq (n k : ℕ) (x : ℝ) :
    deriv (mkzBasis n k) x =
      ((n + k).choose k : ℝ) *
        ((k : ℝ) * x ^ (k - 1) * (1 - x) ^ (n + 1) -
          ((n : ℝ) + 1) * x ^ k * (1 - x) ^ n) :=
  (hasDerivAt_mkzBasis n k x).deriv

private theorem hasDerivAt_deriv_mkzBasis (n k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (mkzBasis n k))
      (((n + k).choose k : ℝ) *
        ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * x ^ (k - 2) * (1 - x) ^ (n + 1) -
          2 * (k : ℝ) * ((n : ℝ) + 1) * x ^ (k - 1) * (1 - x) ^ n +
          ((n : ℝ) + 1) * (n : ℝ) * x ^ k * (1 - x) ^ (n - 1))) x := by
  have hfun : deriv (mkzBasis n k) = fun t => ((n + k).choose k : ℝ) *
      ((k : ℝ) * (t ^ (k - 1) * (1 - t) ^ (n + 1)) -
        ((n : ℝ) + 1) * (t ^ k * (1 - t) ^ n)) := by
    ext t; rw [deriv_mkzBasis_eq]; ring
  rw [hfun]
  have h1a : HasDerivAt (fun t : ℝ => t ^ (k - 1)) (((k - 1 : ℕ) : ℝ) * x ^ (k - 2)) x := by
    simpa [Nat.sub_sub] using hasDerivAt_pow (k - 1) x
  have h1b := hasDerivAt_one_sub_pow (n + 1) x
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h1b
  have h2a := hasDerivAt_pow k x
  have h2b := hasDerivAt_one_sub_pow n x
  convert (((h1a.mul h1b).const_mul (k : ℝ)).sub ((h2a.mul h2b).const_mul ((n : ℝ) + 1))).const_mul
      ((n + k).choose k : ℝ) using 1; ring

private theorem deriv_deriv_mkzBasis_eq (n k : ℕ) (x : ℝ) :
    deriv (deriv (mkzBasis n k)) x =
      ((n + k).choose k : ℝ) *
        ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * x ^ (k - 2) * (1 - x) ^ (n + 1) -
          2 * (k : ℝ) * ((n : ℝ) + 1) * x ^ (k - 1) * (1 - x) ^ n +
          ((n : ℝ) + 1) * (n : ℝ) * x ^ k * (1 - x) ^ (n - 1)) :=
  (hasDerivAt_deriv_mkzBasis n k x).deriv

theorem wD_mkzBasis_eq {n k : ℕ} (x : ℝ) :
    wD (mkzBasis n k) x =
      (if k = 0 then 0 else ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzBasis n (k - 1) x) -
      2 * (k : ℝ) * ((n : ℝ) + k) * mkzBasis n k x +
      ((k : ℝ) + 1) * ((n : ℝ) + k) * mkzBasis n (k + 1) x := by
  rw [wD_apply, phiWeight_apply, deriv_deriv_mkzBasis_eq]
  have h1x_n : (n : ℝ) * (1 - x) ^ (n - 1) * (1 - x) ^ 2 = (n : ℝ) * (1 - x) ^ (n + 1) := by
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
  cases k with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, zero_add, one_mul, add_zero,
      mkzBasis_apply, pow_zero, pow_one, mul_one, Nat.choose_zero_right, Nat.cast_one,
      Nat.choose_one_right, mul_zero]
    push_cast
    linear_combination ((n : ℝ) + 1) * x * h1x_n
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mkzBasis_apply]
    have hxk : (k : ℝ) * x ^ (k - 1) * x = (k : ℝ) * x ^ k := by
      cases k with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel, pow_succ]; ring
    have hx_sub : k + 1 - 2 = k - 1 := by omega
    rw [hx_sub]
    have hb_dn := binom_step_k n k
    have hb_up := binom_step_k n (k + 1)
    have hpow_k1 : x ^ (k + 1) = x ^ k * x := by rw [pow_succ]
    have hpow_k2 : x ^ (k + 2) = x ^ k * x ^ 2 := by rw [pow_add]
    have hpow_n1 : (1 - x) ^ (n + 1) = (1 - x) ^ n * (1 - x) := by rw [pow_succ]
    rw [hpow_k1, hpow_k2]
    push_cast at hb_dn hb_up ⊢
    linear_combination
      ((n + (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * (1 - x) ^ (n + 1) * (1 - x) ^ 2 * hxk +
      ((n + (k + 1)).choose (k + 1) : ℝ) * ((n : ℝ) + 1) * (x ^ k * x * x) * h1x_n -
      2 * ((n + (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) + 1) * (x ^ k * x) *
        (1 - x) * hpow_n1 +
      (k : ℝ) * x ^ k * (1 - x) ^ (n + 1) * hb_dn -
      ((n : ℝ) + (k : ℝ) + 1) * (x ^ k * x ^ 2) * (1 - x) ^ (n + 1) * hb_up

theorem mkzBasis_sub_recurrence {n k : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    mkzBasis n k x - (((n : ℝ) + k) / n) * mkzBasis (n + 1) k x +
      (if k = 0 then 0 else (((k : ℝ) - 1) / n) * mkzBasis (n + 1) (k - 1) x) =
      (1 / ((n : ℝ) * ((n : ℝ) + 1))) * wD (mkzBasis n k) x := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [wD_mkzBasis_eq]
  cases k with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, add_zero, zero_add, one_mul,
      mkzBasis_apply, pow_zero, pow_one, mul_one, Nat.choose_zero_right, Nat.cast_one,
      Nat.choose_one_right]
    rw [show (1 - x) ^ (n + 1 + 1) = (1 - x) ^ (n + 1) * (1 - x) by rw [pow_succ]]
    push_cast; field_simp [hn0, hn1]; ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      mkzBasis_apply]
    have hb1 := binom_step_n n (k + 1)
    have hb2 := binom_step_k n (k + 1)
    have hb3 := binom_step_n n k
    have hb4 := binom_step_k n k
    have hpow_n2 : (1 - x) ^ (n + 1 + 1) = (1 - x) ^ (n + 1) * (1 - x) := by rw [pow_succ]
    have hpow_k1 : x ^ (k + 1) = x ^ k * x := by rw [pow_succ]
    have hpow_k2 : x ^ (k + 2) = x ^ k * x ^ 2 := by rw [pow_add]
    rw [hpow_n2, hpow_k1, hpow_k2]
    push_cast at hb1 hb2 hb3 hb4 ⊢
    field_simp [hn0, hn1]
    linear_combination
      -((n : ℝ) + (k : ℝ) + 1) * (x ^ k * x) * (1 - x) ^ (n + 1) * (1 - x) * hb1 +
      (k : ℝ) * x ^ k * (1 - x) ^ (n + 1) * (1 - x) * hb3 -
      ((n : ℝ) + (k : ℝ) + 1) * (x ^ k * x ^ 2) * (1 - x) ^ (n + 1) * hb2 +
      (k : ℝ) * (x ^ k * x) * (1 - x) ^ (n + 1) * hb4

/-! ### 3. Summability, Termwise Differentiability, and Korovkin Convergence -/

private theorem summable_choose_mul_pow_mul_rpow (n d : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ((n + k).choose k : ℝ) * ((k : ℝ) + 1) ^ d * r ^ k) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
    simp only [Finset.mem_singleton] at hk
    simp [zero_pow hk]
  · refine summable_of_ratio_test_tendsto_lt_one hr1 ?_ ?_
    · filter_upwards with k
      have hc : (0 : ℝ) < ((n + k).choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left k n))
      positivity
    · have hratio : ∀ k : ℕ,
          ‖((n + (k + 1)).choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ^ d * r ^ (k + 1)‖ /
            ‖((n + k).choose k : ℝ) * ((k : ℝ) + 1) ^ d * r ^ k‖ =
          (((n : ℝ) + (k : ℝ) + 1) / ((k : ℝ) + 1)) *
            ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ d) * r := by
        intro k
        have hc1 : (0 : ℝ) < ((n + (k + 1)).choose (k + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left (k + 1) n))
        have hc0 : (0 : ℝ) < ((n + k).choose k : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left k n))
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        have hchoose_div : ((n + (k + 1)).choose (k + 1) : ℝ) / ((n + k).choose k : ℝ) =
            ((n : ℝ) + (k : ℝ) + 1) / ((k : ℝ) + 1) := by
          rw [div_eq_div_iff hc0.ne' hk1.ne']
          linarith [binom_step_k n k]
        rw [pow_succ, Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
          div_pow]
        have hrk : r ^ k ≠ 0 := pow_ne_zero k hr_pos.ne'
        have hkd : ((k : ℝ) + 1) ^ d ≠ 0 := pow_ne_zero d hk1.ne'
        rw [← hchoose_div]
        field_simp [hc0.ne', hrk, hkd]
      simp_rw [hratio]
      have hlim_inv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim1 : Tendsto (fun k : ℕ => ((n : ℝ) + (k : ℝ) + 1) / ((k : ℝ) + 1))
          atTop (𝓝 1) := by
        have h : (fun k : ℕ => ((n : ℝ) + (k : ℝ) + 1) / ((k : ℝ) + 1)) =
            (fun k : ℕ => 1 + (n : ℝ) * (1 / ((k : ℝ) + 1))) := by
          ext k; have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hk1]; ring
        rw [h]
        simpa using tendsto_const_nhds.add (hlim_inv.const_mul (n : ℝ))
      have hlim2 : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have h : (fun k : ℕ => ((k : ℝ) + 2) / ((k : ℝ) + 1)) =
            (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) := by
          ext k; have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hk1]; ring
        rw [h]
        simpa using tendsto_const_nhds.add hlim_inv
      simpa using (hlim1.mul (hlim2.pow d)).mul_const r

theorem summable_mul_mkzBasis {n : ℕ} {a : ℕ → ℝ} {d : ℕ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k => a k * mkzBasis n k x) := by
  have hC : 0 ≤ C := by
    have h0 := ha 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg (a 0)).trans h0
  refine Summable.of_norm_bounded
    ((summable_choose_mul_pow_mul_rpow n d (abs_nonneg x) hx).mul_left
      (C * |1 - x| ^ (n + 1))) (fun k => ?_)
  rw [Real.norm_eq_abs, mkzBasis_apply, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((n + k).choose k))]
  calc
    |a k| * (((n + k).choose k : ℝ) * |x| ^ k * |1 - x| ^ (n + 1))
        ≤ (C * ((k : ℝ) + 1) ^ d) * (((n + k).choose k : ℝ) * |x| ^ k * |1 - x| ^ (n + 1)) :=
      mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ = C * |1 - x| ^ (n + 1) * (((n + k).choose k : ℝ) * ((k : ℝ) + 1) ^ d * |x| ^ k) := by ring

theorem hasDerivAt_tsum_mul_mkzBasis {n : ℕ} {a : ℕ → ℝ} {d : ℕ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => ∑' k, a k * mkzBasis n k z)
      (∑' k, a k * deriv (mkzBasis n k) x) x := by
  have hxabs : |x| < 1 := abs_lt.mpr hx
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [abs_nonneg x]
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hC : 0 ≤ C := by
    have h0 := ha 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg (a 0)).trans h0
  let M : ℝ := C * (2 ^ (n + 1) / r + ((n : ℝ) + 1) * 2 ^ n)
  let u : ℕ → ℝ := fun k => M * (((n + k).choose k : ℝ) * ((k : ℝ) + 1) ^ (d + 1) * r ^ k)
  have hu : Summable u := (summable_choose_mul_pow_mul_rpow n (d + 1) hr0.le hr1).mul_left M
  refine hasDerivAt_tsum_of_isPreconnected (g' := fun k z => a k * deriv (mkzBasis n k) z)
    hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
    (fun k z _ => ((hasDerivAt_mkzBasis n k z).const_mul (a k)).congr_deriv
      (by rw [deriv_mkzBasis_eq]))
    ?_ ⟨by linarith, hr0⟩ (summable_mul_mkzBasis ha (by simp)) (abs_lt.mp hxr)
  intro k z hz
  have hzabs : |z| ≤ r := (abs_lt.mpr hz).le
  have h1z : |1 - z| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hz.1, hz.2, hr1], by linarith [hz.1, hz.2, hr1]⟩
  rw [Real.norm_eq_abs, deriv_mkzBasis_eq, abs_mul, abs_mul]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((n + k).choose k))]
  have hterm1 : |(k : ℝ) * z ^ (k - 1) * (1 - z) ^ (n + 1)| ≤
      (2 ^ (n + 1) / r) * ((k : ℝ) + 1) * r ^ k := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, abs_zero, zero_add, pow_zero, mul_one]
      positivity
    | succ j =>
      simp only [Nat.add_sub_cancel]
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
      have hprod : |z| ^ j * |1 - z| ^ (n + 1) ≤ r ^ j * 2 ^ (n + 1) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hzabs j)
          (pow_le_pow_left₀ (abs_nonneg _) h1z (n + 1)) (by positivity) (by positivity)
      have hEq : (2 ^ (n + 1) / r) * (((j + 1 : ℕ) : ℝ) + 1) * r ^ (j + 1) =
          (((j + 1 : ℕ) : ℝ) + 1) * (r ^ j * 2 ^ (n + 1)) := by
        rw [pow_succ]; field_simp [hr0.ne']; ring
      rw [hEq]
      calc
        ((j + 1 : ℕ) : ℝ) * |z| ^ j * |1 - z| ^ (n + 1)
            = ((j + 1 : ℕ) : ℝ) * (|z| ^ j * |1 - z| ^ (n + 1)) := by ring
        _ ≤ (((j + 1 : ℕ) : ℝ) + 1) * (r ^ j * 2 ^ (n + 1)) :=
          mul_le_mul (by linarith) hprod (by positivity) (by positivity)
  have hterm2 : |((n : ℝ) + 1) * z ^ k * (1 - z) ^ n| ≤
      ((n : ℝ) + 1) * 2 ^ n * ((k : ℝ) + 1) * r ^ k := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_pow]
    have hprod : |z| ^ k * |1 - z| ^ n ≤ r ^ k * 2 ^ n :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hzabs k)
        (pow_le_pow_left₀ (abs_nonneg _) h1z n) (by positivity) (by positivity)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      ((n : ℝ) + 1) * |z| ^ k * |1 - z| ^ n
          = ((n : ℝ) + 1) * (|z| ^ k * |1 - z| ^ n) := by ring
      _ ≤ ((n : ℝ) + 1) * (r ^ k * 2 ^ n) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((n : ℝ) + 1) * 2 ^ n * 1 * r ^ k := by ring
      _ ≤ ((n : ℝ) + 1) * 2 ^ n * ((k : ℝ) + 1) * r ^ k := by gcongr
  have hinner : |(k : ℝ) * z ^ (k - 1) * (1 - z) ^ (n + 1) -
      ((n : ℝ) + 1) * z ^ k * (1 - z) ^ n| ≤
      (2 ^ (n + 1) / r + ((n : ℝ) + 1) * 2 ^ n) * ((k : ℝ) + 1) * r ^ k :=
    (abs_sub _ _).trans (by linarith)
  calc
    |a k| * (((n + k).choose k : ℝ) *
        |(k : ℝ) * z ^ (k - 1) * (1 - z) ^ (n + 1) - ((n : ℝ) + 1) * z ^ k * (1 - z) ^ n|)
        ≤ (C * ((k : ℝ) + 1) ^ d) * (((n + k).choose k : ℝ) *
            ((2 ^ (n + 1) / r + ((n : ℝ) + 1) * 2 ^ n) * ((k : ℝ) + 1) * r ^ k)) :=
      mul_le_mul (ha k) (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _))
        (by positivity) (by positivity)
    _ = u k := by simp only [u, M, pow_succ]; ring

theorem hasDerivAt_deriv_tsum_mul_mkzBasis {n : ℕ} {a : ℕ → ℝ} {d : ℕ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (fun z => ∑' k, a k * mkzBasis n k z))
      (∑' k, a k * deriv (deriv (mkzBasis n k)) x) x := by
  have hxabs : |x| < 1 := abs_lt.mpr hx
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [abs_nonneg x]
  have hxr : |x| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hC : 0 ≤ C := by
    have h0 := ha 0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg (a 0)).trans h0
  let M : ℝ := C * (2 ^ (n + 1) / r ^ 2 + 2 * ((n : ℝ) + 1) * 2 ^ n / r +
    ((n : ℝ) + 1) * (n : ℝ) * 2 ^ (n - 1))
  let u : ℕ → ℝ := fun k => M * (((n + k).choose k : ℝ) * ((k : ℝ) + 1) ^ (d + 2) * r ^ k)
  have hu : Summable u := (summable_choose_mul_pow_mul_rpow n (d + 2) hr0.le hr1).mul_left M
  have hsum0 : Summable (fun k => a k * deriv (mkzBasis n k) 0) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) (fun k hk => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [deriv_mkzBasis_eq]
    have h1 : k - 1 ≠ 0 := by omega
    simp [zero_pow hk.1, zero_pow h1]
  have hderiv_tsum : HasDerivAt (fun z => ∑' k, a k * deriv (mkzBasis n k) z)
      (∑' k, a k * deriv (deriv (mkzBasis n k)) x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := fun k z => a k * deriv (deriv (mkzBasis n k)) z)
      hu isOpen_Ioo (convex_Ioo (-r) r).isPreconnected
      (fun k z _ => ((hasDerivAt_deriv_mkzBasis n k z).const_mul (a k)).congr_deriv
        (by rw [deriv_deriv_mkzBasis_eq]))
      ?_ ⟨by linarith, hr0⟩ hsum0 (abs_lt.mp hxr)
    intro k z hz
    have hzabs : |z| ≤ r := (abs_lt.mpr hz).le
    have h1z : |1 - z| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hz.1, hz.2, hr1], by linarith [hz.1, hz.2, hr1]⟩
    rw [Real.norm_eq_abs, deriv_deriv_mkzBasis_eq, abs_mul, abs_mul]
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((n + k).choose k))]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht1 : |(k : ℝ) * ((k - 1 : ℕ) : ℝ) * z ^ (k - 2) * (1 - z) ^ (n + 1)| ≤
        (2 ^ (n + 1) / r ^ 2) * ((k : ℝ) + 1) ^ 2 * r ^ k := by
      rcases k with _ | _ | j
      · simp only [Nat.cast_zero, zero_mul, abs_zero, zero_add, one_pow, pow_zero, mul_one]
        positivity
      · simp only [tsub_self, Nat.cast_zero, mul_zero, zero_mul, abs_zero]
        positivity
      · simp only [Nat.add_sub_cancel]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
        have hprod : |z| ^ j * |1 - z| ^ (n + 1) ≤ r ^ j * 2 ^ (n + 1) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hzabs j)
            (pow_le_pow_left₀ (abs_nonneg _) h1z (n + 1)) (by positivity) (by positivity)
        have hEq : (2 ^ (n + 1) / r ^ 2) * (((j + 2 : ℕ) : ℝ) + 1) ^ 2 * r ^ (j + 2) =
            (((j + 2 : ℕ) : ℝ) + 1) ^ 2 * (r ^ j * 2 ^ (n + 1)) := by
          rw [pow_add]; field_simp [hr0.ne']; ring
        rw [hEq]
        have hkk : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (((j + 2 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        calc
          ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * |z| ^ j * |1 - z| ^ (n + 1)
              = (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (|z| ^ j * |1 - z| ^ (n + 1)) := by ring
          _ ≤ (((j + 2 : ℕ) : ℝ) + 1) ^ 2 * (r ^ j * 2 ^ (n + 1)) :=
            mul_le_mul hkk hprod (by positivity) (by positivity)
    have ht2 : |2 * (k : ℝ) * ((n : ℝ) + 1) * z ^ (k - 1) * (1 - z) ^ n| ≤
        (2 * ((n : ℝ) + 1) * 2 ^ n / r) * ((k : ℝ) + 1) ^ 2 * r ^ k := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, abs_zero, zero_add, one_pow, pow_zero,
          mul_one]
        positivity
      | succ j =>
        simp only [Nat.add_sub_cancel]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), abs_pow, abs_pow]
        have hprod : |z| ^ j * |1 - z| ^ n ≤ r ^ j * 2 ^ n :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hzabs j)
            (pow_le_pow_left₀ (abs_nonneg _) h1z n) (by positivity) (by positivity)
        have hEq : (2 * ((n : ℝ) + 1) * 2 ^ n / r) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ (j + 1) =
            2 * ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 * (r ^ j * 2 ^ n) := by
          rw [pow_succ]; field_simp [hr0.ne']; ring
        rw [hEq]
        have hkj : ((j + 1 : ℕ) : ℝ) ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
        calc
          2 * ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) * |z| ^ j * |1 - z| ^ n
              = 2 * ((n : ℝ) + 1) * ((j + 1 : ℕ) : ℝ) * (|z| ^ j * |1 - z| ^ n) := by ring
          _ ≤ 2 * ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 * (r ^ j * 2 ^ n) := by gcongr
    have ht3 : |((n : ℝ) + 1) * (n : ℝ) * z ^ k * (1 - z) ^ (n - 1)| ≤
        (((n : ℝ) + 1) * (n : ℝ) * 2 ^ (n - 1)) * ((k : ℝ) + 1) ^ 2 * r ^ k := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
      have hprod : |z| ^ k * |1 - z| ^ (n - 1) ≤ r ^ k * 2 ^ (n - 1) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hzabs k)
          (pow_le_pow_left₀ (abs_nonneg _) h1z (n - 1)) (by positivity) (by positivity)
      have hk2 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      calc
        ((n : ℝ) + 1) * (n : ℝ) * |z| ^ k * |1 - z| ^ (n - 1)
            = ((n : ℝ) + 1) * (n : ℝ) * (|z| ^ k * |1 - z| ^ (n - 1)) := by ring
        _ ≤ ((n : ℝ) + 1) * (n : ℝ) * (r ^ k * 2 ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = ((n : ℝ) + 1) * (n : ℝ) * 2 ^ (n - 1) * 1 * r ^ k := by ring
        _ ≤ ((n : ℝ) + 1) * (n : ℝ) * 2 ^ (n - 1) * ((k : ℝ) + 1) ^ 2 * r ^ k := by gcongr
    have hinner : |(k : ℝ) * ((k - 1 : ℕ) : ℝ) * z ^ (k - 2) * (1 - z) ^ (n + 1) -
        2 * (k : ℝ) * ((n : ℝ) + 1) * z ^ (k - 1) * (1 - z) ^ n +
        ((n : ℝ) + 1) * (n : ℝ) * z ^ k * (1 - z) ^ (n - 1)| ≤
        (2 ^ (n + 1) / r ^ 2 + 2 * ((n : ℝ) + 1) * 2 ^ n / r +
          ((n : ℝ) + 1) * (n : ℝ) * 2 ^ (n - 1)) * ((k : ℝ) + 1) ^ 2 * r ^ k :=
      ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith)
    calc
      |a k| * (((n + k).choose k : ℝ) *
          |(k : ℝ) * ((k - 1 : ℕ) : ℝ) * z ^ (k - 2) * (1 - z) ^ (n + 1) -
            2 * (k : ℝ) * ((n : ℝ) + 1) * z ^ (k - 1) * (1 - z) ^ n +
            ((n : ℝ) + 1) * (n : ℝ) * z ^ k * (1 - z) ^ (n - 1)|)
          ≤ (C * ((k : ℝ) + 1) ^ d) * (((n + k).choose k : ℝ) *
              ((2 ^ (n + 1) / r ^ 2 + 2 * ((n : ℝ) + 1) * 2 ^ n / r +
                ((n : ℝ) + 1) * (n : ℝ) * 2 ^ (n - 1)) * ((k : ℝ) + 1) ^ 2 * r ^ k)) :=
        mul_le_mul (ha k) (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _))
          (by positivity) (by positivity)
      _ = u k := by simp only [u, M, pow_add]; ring
  refine hderiv_tsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  exact (hasDerivAt_tsum_mul_mkzBasis ha hz).deriv

theorem continuousOn_tsum_mul_mkzBasis {n : ℕ} {a : ℕ → ℝ} {d : ℕ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) :
    ContinuousOn (fun z => ∑' k, a k * mkzBasis n k z) (Set.Ioo (-1 : ℝ) 1) :=
  fun _ hx => (hasDerivAt_tsum_mul_mkzBasis ha hx).continuousAt.continuousWithinAt

theorem wD_tsum_mul_mkzBasis {n : ℕ} {a : ℕ → ℝ} {d : ℕ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    wD (fun z => ∑' k, a k * mkzBasis n k z) x = ∑' k, a k * wD (mkzBasis n k) x := by
  rw [wD_apply, (hasDerivAt_deriv_tsum_mul_mkzBasis ha hx).deriv, ← tsum_mul_left]
  congr 1; ext k; rw [wD_apply]; ring

theorem mkzGSOp_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (fun _ => 1) x = 1 := by
  rw [mkzGSOp_def]
  simp_rw [mkzDurrmeyerCoeff_one hn, one_mul]
  exact tsum_mkzBasis hx

theorem mkzGSOp_id {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n id x = x := by
  rw [mkzGSOp_def]
  simp_rw [mkzDurrmeyerCoeff_id hn]
  have hsum : HasSum (fun k : ℕ => ((k : ℝ) / ((n : ℝ) + k)) * mkzBasis n k x) x := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, zero_mul, sub_zero]
    have hmul := (hasSum_mkzBasis (n := n) hx).mul_left x
    rw [mul_one] at hmul
    convert hmul using 1
    ext k
    rw [mkzBasis_apply, mkzBasis_apply, pow_succ]
    have hb := binom_step_k n k
    have hden : ((n : ℝ) + (k + 1 : ℕ)) ≠ 0 := by positivity
    push_cast
    field_simp [hden]
    linear_combination x ^ k * x * (1 - x) ^ (n + 1) * hb
  exact hsum.tsum_eq

private theorem hasSum_nat_mul_mkzBasis {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (k : ℝ) * mkzBasis n k x) (((n : ℝ) + 1) * (x / (1 - x))) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have hmul := (hasSum_mkzBasis (n := n + 1) hx).mul_left (((n : ℝ) + 1) * (x / (1 - x)))
  rw [mul_one] at hmul
  convert hmul using 1
  ext k
  rw [mkzBasis_apply, mkzBasis_apply, pow_succ x k, pow_succ (1 - x) (n + 1)]
  have h1x : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
  have hb := binom_swap n k
  push_cast
  field_simp [h1x]
  linear_combination -(x ^ k * x) * hb

private theorem mkzDurrmeyerCoeff_sub_sq_div_one_sub {s k : ℕ} (hs : 2 ≤ s) (x : ℝ) :
    mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t)) =
      x ^ 2 + (1 - x) ^ 2 * ((k : ℝ) / ((s : ℝ) - 1)) - (k : ℝ) / ((s : ℝ) + k) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : ((s : ℝ) - 1) ≠ 0 := by linarith
  cases k with
  | zero => simp
  | succ k =>
    rw [mkzDurrmeyerCoeff_div_one_sub hs (Nat.succ_pos k)]
    have hsm : 1 ≤ s - 1 := by omega
    have hexp : (fun t : ℝ => (t - x) ^ 2) = fun t => t ^ 2 - 2 * x * id t + x ^ 2 * 1 := by
      ext t; simp [id]; ring
    rw [hexp, mkzDurrmeyerCoeff_add ((Continuous.intervalIntegrable (by fun_prop) 0 1).sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1)) intervalIntegrable_const,
      mkzDurrmeyerCoeff_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      mkzDurrmeyerCoeff_smul, mkzDurrmeyerCoeff_smul,
      mkzDurrmeyerCoeff_sq hsm, mkzDurrmeyerCoeff_id hsm, mkzDurrmeyerCoeff_one hsm]
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    rw [hcast]
    have hd1 : ((s : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) ≠ 0 := by
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hd2 : ((s : ℝ) + ((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hd3 : ((s : ℝ) - 1 + ((k + 1 : ℕ) : ℝ) + 1) = (s : ℝ) + ((k + 1 : ℕ) : ℝ) := by ring
    rw [hd3]
    field_simp [hs1, hd1, hd2]
    ring

private theorem mkzGSOp_sub_sq_div_one_sub {s : ℕ} (hs : 2 ≤ s) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp s (fun t => (t - x) ^ 2 / (1 - t)) x = 2 * x * (1 - x) / ((s : ℝ) - 1) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : ((s : ℝ) - 1) ≠ 0 := by linarith
  have h1x : (1 - x : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
  rw [mkzGSOp_def]
  simp_rw [mkzDurrmeyerCoeff_sub_sq_div_one_sub hs x]
  have hs_one : HasSum (fun k : ℕ => x ^ 2 * mkzBasis s k x) (x ^ 2) := by
    simpa using (hasSum_mkzBasis (n := s) hx).mul_left (x ^ 2)
  have hs_k : HasSum (fun k : ℕ => ((1 - x) ^ 2 / ((s : ℝ) - 1)) * ((k : ℝ) * mkzBasis s k x))
      (((1 - x) ^ 2 / ((s : ℝ) - 1)) * (((s : ℝ) + 1) * (x / (1 - x)))) :=
    (hasSum_nat_mul_mkzBasis (n := s) hx).mul_left ((1 - x) ^ 2 / ((s : ℝ) - 1))
  have hs_id : HasSum (fun k : ℕ => ((k : ℝ) / ((s : ℝ) + k)) * mkzBasis s k x) x := by
    have hxabs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hsum : Summable (fun k : ℕ => ((k : ℝ) / ((s : ℝ) + k)) * mkzBasis s k x) :=
      summable_mul_mkzBasis (d := 0) (C := 1) (fun k => by
        rw [pow_zero, mul_one, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by positivity)) hxabs
    have heq : ∑' k : ℕ, ((k : ℝ) / ((s : ℝ) + k)) * mkzBasis s k x = x := by
      simpa [mkzGSOp_def, mkzDurrmeyerCoeff_id (n := s) (by omega)] using
        mkzGSOp_id (n := s) (by omega) hx
    have hhs := hsum.hasSum
    rwa [heq] at hhs
  have hcomb := (hs_one.add hs_k).sub hs_id
  convert hcomb.tsum_eq using 1
  · congr 1; ext k; ring
  · field_simp [hs1, h1x]; ring

private theorem mkzDurrmeyerCoeff_sub_sq_div_one_sub_le {s k : ℕ} (hs : 2 ≤ s)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t)) ≤ 2 * ((k : ℝ) + 1) := by
  rw [mkzDurrmeyerCoeff_sub_sq_div_one_sub hs x]
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ (s : ℝ) - 1 := by linarith
  have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have h2 : (1 - x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have h3 : (k : ℝ) / ((s : ℝ) - 1) ≤ (k : ℝ) := by
    calc (k : ℝ) / ((s : ℝ) - 1) ≤ (k : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) zero_lt_one hs1
      _ = (k : ℝ) := div_one _
  have h4 : (0 : ℝ) ≤ (k : ℝ) / ((s : ℝ) + k) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem mkzGSOp_sub_sq_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    mkzGSOp n (fun t => (t - x) ^ 2) x ≤ 2 / (n : ℝ) := by
  have hxabs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hsq_bdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, |(t - x) ^ 2| ≤ 1 := by
    intro t ht
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : |t - x| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hx.2], by linarith [ht.2, hx.1]⟩
    have h2 : |t - x| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs] using h2
  have hsum1 : Summable (fun k => mkzDurrmeyerCoeff n k (fun t => (t - x) ^ 2) * mkzBasis n k x) :=
    summable_mul_mkzBasis (d := 0) (C := 1) (fun k => by
      simpa using abs_mkzDurrmeyerCoeff_le_of_bdd hn
        (Continuous.intervalIntegrable (by fun_prop) 0 1) hsq_bdd) hxabs
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hle1 : mkzGSOp 1 (fun t => (t - x) ^ 2) x ≤ 1 := by
      rw [mkzGSOp_def, ← tsum_mkzBasis (n := 1) hx]
      refine hsum1.tsum_le_tsum (fun k => ?_) (hasSum_mkzBasis hx).summable
      have hc := (le_abs_self _).trans (abs_mkzDurrmeyerCoeff_le_of_bdd le_rfl
        (Continuous.intervalIntegrable (by fun_prop) 0 1) hsq_bdd (k := k))
      simpa using mul_le_mul_of_nonneg_right hc (mkzBasis_nonneg (n := 1) (k := k) hx)
    norm_num; linarith
  · have hn2' : 2 ≤ n := hn2
    have hterm : ∀ k : ℕ, mkzDurrmeyerCoeff n k (fun t => (t - x) ^ 2) ≤
        mkzDurrmeyerCoeff n k (fun t => (t - x) ^ 2 / (1 - t)) := by
      intro k
      cases k with
      | zero => simp
      | succ k =>
        rw [mkzDurrmeyerCoeff_div_one_sub hn2' (Nat.succ_pos k)]
        rw [mkzDurrmeyerCoeff_succ, mkzDurrmeyerCoeff_succ]
        have hcongr : (n : ℝ) * ∫ t in (0 : ℝ)..1,
            ((n + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1) * (t - x) ^ 2 ≤
            (((n : ℝ) + (k + 1 : ℕ) - 1) / ((n : ℝ) - 1)) * (((n - 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1,
              ((n - 1 + k).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1 - 1) * (t - x) ^ 2) := by
          rcases n with _ | _ | m
          · omega
          · omega
          · simp only [Nat.add_sub_cancel]
            have hb := binom_step_n (m + 1) k
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hcoeff : ((m + 2 : ℕ) : ℝ) * ((m + 2 + k).choose k : ℝ) =
                (((m + 2 : ℕ) : ℝ) + (k + 1 : ℕ) - 1) / (((m + 2 : ℕ) : ℝ) - 1) *
                  ((m + 1 : ℕ) : ℝ) * ((m + 1 + k).choose k : ℝ) := by
              push_cast at hb ⊢
              have hmeq : m + 2 + k = m + 1 + 1 + k := by omega
              rw [hmeq]
              have hsub : ((m : ℝ) + 2 - 1) = (m : ℝ) + 1 := by ring
              rw [hsub]
              field_simp [hm1]
              linear_combination hb
            rw [show (fun t : ℝ => ((m + 2 + k).choose k : ℝ) * t ^ k * (1 - t) ^ (m + 1) *
                (t - x) ^ 2) = (fun t : ℝ => ((m + 2 + k).choose k : ℝ) *
                (t ^ k * (1 - t) ^ (m + 1) * (t - x) ^ 2)) by ext t; ring,
              show (fun t : ℝ => ((m + 1 + k).choose k : ℝ) * t ^ k * (1 - t) ^ m *
                (t - x) ^ 2) = (fun t : ℝ => ((m + 1 + k).choose k : ℝ) *
                (t ^ k * (1 - t) ^ m * (t - x) ^ 2)) by ext t; ring,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              ← mul_assoc, ← mul_assoc, ← mul_assoc]
            have hfac_nonneg : 0 ≤ ((m + 2 : ℕ) : ℝ) * ((m + 2 + k).choose k : ℝ) := by
              positivity
            rw [← hcoeff]
            refine mul_le_mul_of_nonneg_left ?_ hfac_nonneg
            apply intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
              (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) 1)
              (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) 1)
            intro t ht
            rw [pow_succ (1 - t) m]
            have hbase : 0 ≤ t ^ k * (1 - t) ^ m * (t - x) ^ 2 :=
              mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))
                (sq_nonneg _)
            nlinarith [ht.1]
        exact hcongr
    have hsum2 : Summable (fun k => mkzDurrmeyerCoeff n k (fun t => (t - x) ^ 2 / (1 - t)) *
        mkzBasis n k x) :=
      summable_mul_mkzBasis (d := 1) (C := 2) (fun k => by
        have h0 : 0 ≤ mkzDurrmeyerCoeff n k (fun t => (t - x) ^ 2 / (1 - t)) :=
          mkzDurrmeyerCoeff_nonneg (fun t ht => div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2.le))
        rw [abs_of_nonneg h0, pow_one]
        exact mkzDurrmeyerCoeff_sub_sq_div_one_sub_le hn2' hx) hxabs
    have hle : mkzGSOp n (fun t => (t - x) ^ 2) x ≤ 2 * x * (1 - x) / ((n : ℝ) - 1) := by
      rw [← mkzGSOp_sub_sq_div_one_sub hn2' hx, mkzGSOp_def, mkzGSOp_def]
      exact hsum1.tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_right (hterm k) (mkzBasis_nonneg hx)) hsum2
    have hquad : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < n := by positivity
    calc
      mkzGSOp n (fun t => (t - x) ^ 2) x ≤ 2 * x * (1 - x) / ((n : ℝ) - 1) := hle
      _ ≤ (1 / 2) / ((n : ℝ) - 1) := div_le_div_of_nonneg_right (by linarith) hn1_pos.le
      _ ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1_pos hn_pos]
        linarith

theorem tendsto_mkzGSOp_of_continuousOn_inv_bound {f : ℝ → ℝ} {C B : ℝ}
    (hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1)
    (hf_bdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, |f t| ≤ C + B / (1 - t))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun s : ℕ => mkzGSOp s f x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp (hf_cont x hx) (ε / 2) (half_pos hε)
  set K : ℝ := (|C| + |f x| + |B|) / δ ^ 2 + 1
  have hK : 0 < K := by positivity
  have hpoint : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      |f t - f x| ≤ ε / 2 + K * ((t - x) ^ 2 / (1 - t)) := by
    intro t ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_le : (1 : ℝ) ≤ 1 / (1 - t) := (le_div_iff₀ h1t_pos).mpr (by linarith [ht.1])
    by_cases htx : dist t x < δ
    · have h1 := (hδ_lt ht htx).le
      rw [Real.dist_eq] at h1
      have h2 : 0 ≤ K * ((t - x) ^ 2 / (1 - t)) :=
        mul_nonneg hK.le (div_nonneg (sq_nonneg _) h1t_pos.le)
      linarith
    · rw [not_lt, Real.dist_eq] at htx
      have hsq : δ ^ 2 ≤ (t - x) ^ 2 := by nlinarith [sq_abs (t - x), abs_nonneg (t - x)]
      have hdiv : 1 ≤ (t - x) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr hsq
      have hfx : |f t - f x| ≤ (|C| + |f x| + |B|) / (1 - t) := by
        calc
          |f t - f x| ≤ |f t| + |f x| := abs_sub _ _
          _ ≤ (C + B / (1 - t)) + |f x| := add_le_add_left (hf_bdd t ht) |f x|
          _ ≤ |C| + |B| / (1 - t) + |f x| := by
            gcongr
            · exact le_abs_self C
            · exact le_abs_self B
          _ = (|C| + |f x|) * 1 + |B| / (1 - t) := by ring
          _ ≤ (|C| + |f x|) * (1 / (1 - t)) + |B| / (1 - t) := by gcongr
          _ = (|C| + |f x| + |B|) / (1 - t) := by ring
      have h2 : (|C| + |f x| + |B|) / (1 - t) ≤ K * ((t - x) ^ 2 / (1 - t)) := by
        calc
          (|C| + |f x| + |B|) / (1 - t)
              = ((|C| + |f x| + |B|) / (1 - t)) * 1 := (mul_one _).symm
          _ ≤ ((|C| + |f x| + |B|) / (1 - t)) * ((t - x) ^ 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = ((|C| + |f x| + |B|) / δ ^ 2) * ((t - x) ^ 2 / (1 - t)) := by ring
          _ ≤ K * ((t - x) ^ 2 / (1 - t)) :=
            mul_le_mul_of_nonneg_right (by simp only [K]; linarith)
              (div_nonneg (sq_nonneg _) h1t_pos.le)
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * K / ε + 2)
  refine ⟨max N 2, fun s hs => ?_⟩
  have hs2 : 2 ≤ s := (le_max_right N 2).trans hs
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hsN : (N : ℝ) ≤ s := by exact_mod_cast (le_max_left N 2).trans hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hcoeff_bound : ∀ k : ℕ, |mkzDurrmeyerCoeff s k f - f x| ≤
      ε / 2 + K * mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t)) := by
    intro k
    have hsub : mkzDurrmeyerCoeff s k f - f x = mkzDurrmeyerCoeff s k (fun t => f t - f x) := by
      rw [mkzDurrmeyerCoeff_sub hf_int intervalIntegrable_const]
      have : mkzDurrmeyerCoeff s k (fun _ => f x) = f x := by
        simpa [mkzDurrmeyerCoeff_one (by omega : 1 ≤ s)] using
          mkzDurrmeyerCoeff_smul (n := s) (k := k) (f x) (fun _ => 1)
      rw [this]
    rw [hsub]
    cases k with
    | zero => simp only [mkzDurrmeyerCoeff_zero]; exact hpoint 0 ⟨le_rfl, zero_lt_one⟩
    | succ k =>
      rw [mkzDurrmeyerCoeff_succ, abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
      have hw_int : IntegrableOn
          (fun t : ℝ => ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (f t - f x))
          (Set.Ioo (0 : ℝ) 1) volume := by
        have hi := intervalIntegrable_weight_mul (n := s) (k := k)
          (hf_int.sub (intervalIntegrable_const (c := f x)))
        rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hi
      have hrhs_int : IntegrableOn
          (fun t : ℝ => ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2) +
            K * (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2))
          (Set.Ioo (0 : ℝ) 1) volume := by
        have hi : IntervalIntegrable
            (fun t : ℝ => ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2) +
              K * (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2))
            volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
        rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hi
      have hint_le : |∫ t in (0 : ℝ)..1,
          ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (f t - f x)| ≤
          ∫ t in (0 : ℝ)..1,
            (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2) +
              K * (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2)) := by
        rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine abs_integral_le_integral_abs.trans ?_
        apply MeasureTheory.integral_mono_ae hw_int.abs hrhs_int
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hw0 : 0 ≤ ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _))
            (pow_nonneg (sub_nonneg.mpr ht.2.le) _)
        rw [abs_mul, abs_of_nonneg hw0]
        have h1t : (1 - t : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
        have hsp : s - 1 = (s - 2) + 1 := by omega
        calc
          ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * |f t - f x|
              ≤ ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) *
                  (ε / 2 + K * ((t - x) ^ 2 / (1 - t))) :=
            mul_le_mul_of_nonneg_left (hpoint t ⟨ht.1.le, ht.2⟩) hw0
          _ = ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2) +
              K * (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2) := by
            rw [hsp, pow_succ]; field_simp [h1t]
      have hcongr_rhs : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
          ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * ((t - x) ^ 2 / (1 - t)) =
          ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2 := by
        have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with t ht _
        have h1t : (1 - t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsp : s - 1 = (s - 2) + 1 := by omega
        rw [hsp, pow_succ]; field_simp [h1t]
      calc
        (s : ℝ) * |∫ t in (0 : ℝ)..1,
            ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (f t - f x)|
            ≤ (s : ℝ) * ∫ t in (0 : ℝ)..1,
                (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2) +
                  K * (((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg s)
        _ = (s : ℝ) * (∫ t in (0 : ℝ)..1,
                ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2)) +
              K * ((s : ℝ) * ∫ t in (0 : ℝ)..1,
                ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 2) * (t - x) ^ 2) := by
          rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
            (Continuous.intervalIntegrable (by fun_prop) 0 1),
            intervalIntegral.integral_const_mul]; ring
        _ = ε / 2 + K * mkzDurrmeyerCoeff s (k + 1) (fun t => (t - x) ^ 2 / (1 - t)) := by
          have h1 : (s : ℝ) * (∫ t in (0 : ℝ)..1,
              ((s + k).choose k : ℝ) * t ^ k * (1 - t) ^ (s - 1) * (ε / 2)) = ε / 2 := by
            rw [← mkzDurrmeyerCoeff_succ]
            simpa [mkzDurrmeyerCoeff_one (by omega : 1 ≤ s)] using
              mkzDurrmeyerCoeff_smul (n := s) (k := k + 1) (ε / 2) (fun _ => 1)
          rw [h1, mkzDurrmeyerCoeff_succ, intervalIntegral.integral_congr_ae hcongr_rhs]
  have hxabs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hsum_rhs : Summable (fun k =>
      (ε / 2 + K * mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t))) * mkzBasis s k x) :=
    summable_mul_mkzBasis (d := 1) (C := ε / 2 + K * 2) (fun k => by
      have h0 : 0 ≤ mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t)) :=
        mkzDurrmeyerCoeff_nonneg (fun t ht => div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2.le))
      rw [abs_of_nonneg (by positivity), pow_one]
      have hle := mkzDurrmeyerCoeff_sub_sq_div_one_sub_le hs2 hx (k := k)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [hK, hε]) hxabs
  have hsum_diff : Summable (fun k => (mkzDurrmeyerCoeff s k f - f x) * mkzBasis s k x) :=
    Summable.of_norm_bounded hsum_rhs (fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mkzBasis_nonneg hx)]
      exact mul_le_mul_of_nonneg_right (hcoeff_bound k) (mkzBasis_nonneg hx))
  have hsum_fx : Summable (fun k => f x * mkzBasis s k x) :=
    (hasSum_mkzBasis hx).summable.mul_left (f x)
  have hsum_f : Summable (fun k => mkzDurrmeyerCoeff s k f * mkzBasis s k x) := by
    convert hsum_diff.add hsum_fx using 1; ext k; ring
  have hdiff_eq : mkzGSOp s f x - f x =
      ∑' k, (mkzDurrmeyerCoeff s k f - f x) * mkzBasis s k x := by
    have hfx_eq : f x = ∑' k, f x * mkzBasis s k x := by
      rw [tsum_mul_left, tsum_mkzBasis hx, mul_one]
    conv_lhs => rw [mkzGSOp_def, hfx_eq, ← hsum_f.tsum_sub hsum_fx]
    congr 1; ext k; ring
  rw [Real.dist_eq, hdiff_eq]
  have habs_le : |∑' k, (mkzDurrmeyerCoeff s k f - f x) * mkzBasis s k x| ≤
      ∑' k, (ε / 2 + K * mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t))) *
        mkzBasis s k x := by
    have hnorm := norm_tsum_le_tsum_norm hsum_diff.norm
    simp_rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans (hsum_diff.abs.tsum_le_tsum (fun k => ?_) hsum_rhs)
    rw [abs_mul, abs_of_nonneg (mkzBasis_nonneg hx)]
    exact mul_le_mul_of_nonneg_right (hcoeff_bound k) (mkzBasis_nonneg hx)
  have hrhs_val : ∑' k, (ε / 2 + K * mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t))) *
      mkzBasis s k x = ε / 2 + K * (2 * x * (1 - x) / ((s : ℝ) - 1)) := by
    have hs1 : Summable (fun k => (ε / 2) * mkzBasis s k x) :=
      (hasSum_mkzBasis hx).summable.mul_left (ε / 2)
    have hs2' : Summable (fun k =>
        K * (mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t)) * mkzBasis s k x)) := by
      convert hsum_rhs.sub hs1 using 1; ext k; ring
    have heq : (fun k => (ε / 2 + K * mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t))) *
        mkzBasis s k x) =
        (fun k => (ε / 2) * mkzBasis s k x +
          K * (mkzDurrmeyerCoeff s k (fun t => (t - x) ^ 2 / (1 - t)) * mkzBasis s k x)) := by
      ext k; ring
    rw [heq, hs1.tsum_add hs2', tsum_mul_left, tsum_mkzBasis hx, mul_one, tsum_mul_left,
      ← mkzGSOp_def, mkzGSOp_sub_sq_div_one_sub hs2 hx]
  have hquad : 2 * x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have htail : K * (2 * x * (1 - x) / ((s : ℝ) - 1)) < ε / 2 := by
    have h1 : 2 * x * (1 - x) / ((s : ℝ) - 1) ≤ 1 / ((s : ℝ) - 1) :=
      div_le_div_of_nonneg_right hquad hs1_pos.le
    have h2 : K / ((s : ℝ) - 1) < ε / 2 := by
      rw [div_lt_iff₀ hs1_pos]
      have hgt : 4 * K / ε < (s : ℝ) - 1 := by linarith
      have hgt2 : 4 * K < ((s : ℝ) - 1) * ε := (div_lt_iff₀ hε).mp hgt
      linarith
    calc
      K * (2 * x * (1 - x) / ((s : ℝ) - 1)) ≤ K * (1 / ((s : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h1 hK.le
      _ = K / ((s : ℝ) - 1) := by ring
      _ < ε / 2 := h2
  linarith

theorem intervalIntegrable_extendIco (f : CB01) :
    IntervalIntegrable (extendIco f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hbdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖extendIco f t‖ ≤ ‖f‖ := fun t _ => by
    rw [Real.norm_eq_abs]; exact abs_extendIco_le f t
  have hmeas : AEStronglyMeasurable (extendIco f) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (extendIco_continuousOn f).aestronglyMeasurable measurableSet_Ico
  have hfin : volume (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hIco : IntegrableOn (extendIco f) (Set.Ico (0 : ℝ) 1) volume :=
    MeasureTheory.IntegrableOn.of_bound hfin hmeas ‖f‖ (ae_restrict_of_forall_mem measurableSet_Ico
      hbdd)
  exact hIco.congr_set_ae (Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc).symm

theorem tendsto_mkzGSOp_of_continuousOn (f : CB01) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun s : ℕ => mkzGSOp s (extendIco f) x) atTop (𝓝 (extendIco f x)) :=
  tendsto_mkzGSOp_of_continuousOn_inv_bound (C := ‖f‖) (B := 0) (extendIco_continuousOn f)
    (intervalIntegrable_extendIco f) (fun t _ => by simpa using abs_extendIco_le f t) hx

end

end Papers.arxiv_2506_14392
