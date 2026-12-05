module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Gabriella Escobar, Valentin Garcia,
   Anastasiia Minenkova, "Early State Exclusion in 7-Qubit Spin Chains", arXiv:2507.18767 (v1),
   https://arxiv.org/abs/2507.18767. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Papers.arxiv_2507_18767.SpinChain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Infinite Family of `7 × 7` Jacobi Matrices Without Early State Exclusion

Formalization of Lemma `sinelemma` (Chebyshev Sine Lemma) and Section 3.2 (`Theorem 3.2`) of
Escobar, Garcia, and Minenkova, *Early State Exclusion in 7-Qubit Spin Chains*
(`arXiv:2507.18767v1`), under standard Lean axioms: for every integer `m ≥ 1`, any `7 × 7` real
Jacobi matrix realizing PST with symmetric spectrum `{0, ±1, ±2m, ±(2m + 1)}` (and its positive
affine rescalings and translations) has no early state exclusion.
-/

@[expose] public section

namespace Papers.arxiv_2507_18767

open Polynomial
open scoped Nat

/-! ### 1. Chebyshev Sine Lemma -/

section ChebyshevSineLemma

/-- Chebyshev recurrence identity `2 T_n = U_n - U_{n - 2}` over any commutative ring. -/
theorem two_mul_chebyshev_T_eq_U_sub_U (R : Type*) [CommRing R] (n : ℤ) :
    2 * Polynomial.Chebyshev.T R n =
      Polynomial.Chebyshev.U R n - Polynomial.Chebyshev.U R (n - 2) := by
  have hT := Polynomial.Chebyshev.T_eq_U_sub_X_mul_U R n
  have hU := Polynomial.Chebyshev.U_add_two R (n - 2)
  rw [show n - 2 + 2 = n by ring, show n - 2 + 1 = n - 1 by ring] at hU
  linear_combination 2 * hT + hU

/-- Absolute Chebyshev sine bound `|sin (2ms) - sin ((2m + 1)s)| ≤ 2 |sin (s / 2)|`. -/
theorem sinelemma_abs (m : ℕ) (s : ℝ) :
    |Real.sin (2 * (m : ℝ) * s) - Real.sin ((2 * (m : ℝ) + 1) * s)| ≤
      2 * |Real.sin (s / 2)| := by
  set n : ℤ := 4 * (m : ℤ) + 1
  have hpoly := congrArg (Polynomial.eval (Real.cos (s / 2)))
    (two_mul_chebyshev_T_eq_U_sub_U ℝ n)
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub,
    Polynomial.Chebyshev.T_real_cos] at hpoly
  have hmul := congrArg (· * Real.sin (s / 2)) hpoly
  simp only [sub_mul, Polynomial.Chebyshev.U_real_cos] at hmul
  have hn1 : ((n : ℝ) + 1) * (s / 2) = (2 * (m : ℝ) + 1) * s := by
    dsimp only [n]; push_cast; ring
  have hn2 : (((n - 2 : ℤ) : ℝ) + 1) * (s / 2) = 2 * (m : ℝ) * s := by
    dsimp only [n]; push_cast; ring
  rw [hn1, hn2] at hmul
  have hdiff : Real.sin (2 * (m : ℝ) * s) - Real.sin ((2 * (m : ℝ) + 1) * s) =
      -(2 * Real.cos ((n : ℝ) * (s / 2)) * Real.sin (s / 2)) := by
    linarith
  rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos]
  calc
    2 * |Real.cos ((n : ℝ) * (s / 2))| * |Real.sin (s / 2)|
        ≤ 2 * 1 * |Real.sin (s / 2)| := by
          gcongr; exact Real.abs_cos_le_one _
    _ = 2 * |Real.sin (s / 2)| := by ring

/-- Chebyshev sine inequality when `0 ≤ sin (s / 2)`. -/
theorem sinelemma (m : ℕ) {s : ℝ} (hsin : 0 ≤ Real.sin (s / 2)) :
    -2 * Real.sin (s / 2) ≤ Real.sin (2 * (m : ℝ) * s) - Real.sin ((2 * (m : ℝ) + 1) * s) ∧
      Real.sin (2 * (m : ℝ) * s) - Real.sin ((2 * (m : ℝ) + 1) * s) ≤
        2 * Real.sin (s / 2) := by
  have habs := abs_le.mp (sinelemma_abs m s)
  rw [abs_of_nonneg hsin] at habs
  exact ⟨by linarith [habs.1], habs.2⟩

/-- Chebyshev sine inequality on `[0, 2π]`. -/
theorem sinelemma_of_mem_Icc (m : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 (2 * Real.pi)) :
    -2 * Real.sin (s / 2) ≤ Real.sin (2 * (m : ℝ) * s) - Real.sin ((2 * (m : ℝ) + 1) * s) ∧
      Real.sin (2 * (m : ℝ) * s) - Real.sin ((2 * (m : ℝ) + 1) * s) ≤
        2 * Real.sin (s / 2) :=
  sinelemma m (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩)

end ChebyshevSineLemma

/-! ### 2. Amplitude Splitting `f - g` and Small Cases `m = 1, 2, 3` -/

section DecompositionAndSmallCases

/-- Auxiliary function `f(t)` in the amplitude splitting `A(t) = (f(t) - g(t)) / (16 m² (1 + m))`.
-/
noncomputable def noESEF (m : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ)) * (Real.cos t + 1) +
    (m : ℝ) * (2 * (m : ℝ) - 1) * (Real.cos ((2 * (m : ℝ) + 1) * t) + 1)

/-- Definitional expansion of `noESEF`. -/
theorem noESEF_def (m : ℕ) (t : ℝ) :
    noESEF m t =
      (m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ)) * (Real.cos t + 1) +
        (m : ℝ) * (2 * (m : ℝ) - 1) * (Real.cos ((2 * (m : ℝ) + 1) * t) + 1) := rfl

/-- Auxiliary function `g(t)` in the amplitude splitting `A(t) = (f(t) - g(t)) / (16 m² (1 + m))`.
-/
noncomputable def noESEG (m : ℕ) (t : ℝ) : ℝ :=
  -(1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) * (Real.cos (2 * (m : ℝ) * t) - 1)

/-- Definitional expansion of `noESEG`. -/
theorem noESEG_def (m : ℕ) (t : ℝ) :
    noESEG m t = -(1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) * (Real.cos (2 * (m : ℝ) * t) - 1) := rfl

/-- Exact amplitude decomposition `amp7 1 (2m) (2m + 1) t = (noESEF m t - noESEG m t) / ...`. -/
theorem amp7_noESE_eq {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t =
      (noESEF m t - noESEG m t) / (16 * (m : ℝ) ^ 2 * (1 + m)) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hdiff1 : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 - 1 ^ 2 := by nlinarith
  have hdiff2 : (0 : ℝ) < 1 ^ 2 - (2 * (m : ℝ)) ^ 2 + (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
  rw [amp7_def, one_mul, noESEF_def, noESEG_def, div_eq_div_iff]
  · ring
  · positivity
  · positivity

private lemma chebyshev_T_eval_two (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 2).eval x = 2 * x ^ 2 - 1 := by
  rw [Polynomial.Chebyshev.T_two]; simp

private lemma chebyshev_T_eval_three (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 3).eval x = 4 * x ^ 3 - 3 * x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ 1)
  simp only [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    eval_sub, eval_mul, eval_ofNat, eval_X, Polynomial.Chebyshev.T_one,
    chebyshev_T_eval_two] at h
  linarith

private lemma chebyshev_T_eval_four (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 4).eval x = 8 * x ^ 4 - 8 * x ^ 2 + 1 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ 2)
  simp only [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
    eval_sub, eval_mul, eval_ofNat, eval_X, chebyshev_T_eval_two, chebyshev_T_eval_three] at h
  linarith

private lemma chebyshev_T_eval_five (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 5).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ 3)
  simp only [show (3 : ℤ) + 2 = 5 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num,
    eval_sub, eval_mul, eval_ofNat, eval_X, chebyshev_T_eval_three, chebyshev_T_eval_four] at h
  linarith

private lemma chebyshev_T_eval_six (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 6).eval x = 32 * x ^ 6 - 48 * x ^ 4 + 18 * x ^ 2 - 1 := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ 4)
  simp only [show (4 : ℤ) + 2 = 6 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num,
    eval_sub, eval_mul, eval_ofNat, eval_X, chebyshev_T_eval_four, chebyshev_T_eval_five] at h
  linarith

private lemma chebyshev_T_eval_seven (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ 7).eval x = 64 * x ^ 7 - 112 * x ^ 5 + 56 * x ^ 3 - 7 * x := by
  have h := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.T_add_two ℝ 5)
  simp only [show (5 : ℤ) + 2 = 7 by norm_num, show (5 : ℤ) + 1 = 6 by norm_num,
    eval_sub, eval_mul, eval_ofNat, eval_X, chebyshev_T_eval_five, chebyshev_T_eval_six] at h
  linarith

private lemma cos_nat_mul_eq_T (k : ℕ) (t : ℝ) :
    Real.cos ((k : ℝ) * t) = (Polynomial.Chebyshev.T ℝ k).eval (Real.cos t) := by
  simp

/-- Closed-form polynomial expression in `cos t` for `m = 1`. -/
theorem amp7_noESE_eq_one (t : ℝ) : amp7 1 2 3 t = (Real.cos t + 1) ^ 3 / 8 := by
  rw [amp7_def]
  have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := by
    simpa [Nat.cast_ofNat] using (cos_nat_mul_eq_T 2 t).trans (chebyshev_T_eval_two (Real.cos t))
  have h3 : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := by
    simpa [Nat.cast_ofNat] using (cos_nat_mul_eq_T 3 t).trans (chebyshev_T_eval_three (Real.cos t))
  rw [one_mul, h2, h3]; ring

/-- Closed-form polynomial expression in `cos t` for `m = 2`. -/
theorem amp7_noESE_eq_two (t : ℝ) :
    amp7 1 4 5 t = (Real.cos t + 1) ^ 3 * (4 * Real.cos t ^ 2 - 7 * Real.cos t + 4) / 8 := by
  rw [amp7_def]
  have h4 : Real.cos (4 * t) = 8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1 := by
    simpa [Nat.cast_ofNat] using (cos_nat_mul_eq_T 4 t).trans (chebyshev_T_eval_four (Real.cos t))
  have h5 : Real.cos (5 * t) = 16 * Real.cos t ^ 5 - 20 * Real.cos t ^ 3 + 5 * Real.cos t := by
    simpa [Nat.cast_ofNat] using (cos_nat_mul_eq_T 5 t).trans (chebyshev_T_eval_five (Real.cos t))
  rw [one_mul, h4, h5]; ring

/-- Closed-form polynomial expression in `cos t` for `m = 3`. -/
theorem amp7_noESE_eq_three (t : ℝ) :
    amp7 1 6 7 t = (Real.cos t + 1) ^ 3 *
      (120 * Real.cos t ^ 4 - 248 * Real.cos t ^ 3 + 174 * Real.cos t ^ 2 -
        66 * Real.cos t + 29) / 72 := by
  rw [amp7_def]
  have h6 : Real.cos (6 * t) = 32 * Real.cos t ^ 6 - 48 * Real.cos t ^ 4 +
      18 * Real.cos t ^ 2 - 1 := by
    simpa [Nat.cast_ofNat] using (cos_nat_mul_eq_T 6 t).trans (chebyshev_T_eval_six (Real.cos t))
  have h7 : Real.cos (7 * t) = 64 * Real.cos t ^ 7 - 112 * Real.cos t ^ 5 +
      56 * Real.cos t ^ 3 - 7 * Real.cos t := by
    simpa [Nat.cast_ofNat] using (cos_nat_mul_eq_T 7 t).trans (chebyshev_T_eval_seven (Real.cos t))
  rw [one_mul, h6, h7]; ring

/-- Positivity of `amp7 1 (2m) (2m + 1) t` on `(0, π)` for `m ∈ {1, 2, 3}`. -/
theorem amp7_noESE_pos_of_le_three {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    0 < amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t := by
  have hcos_gt : -1 < Real.cos t := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht.2
  have hcos1 : 0 < Real.cos t + 1 := by linarith
  rcases hm with rfl | rfl | rfl
  · norm_num; rw [amp7_noESE_eq_one]; positivity
  · norm_num; rw [amp7_noESE_eq_two]
    have hq : 0 < 4 * Real.cos t ^ 2 - 7 * Real.cos t + 4 := by
      have hid : 4 * Real.cos t ^ 2 - 7 * Real.cos t + 4 =
          (2 * Real.cos t - 7 / 4) ^ 2 + 15 / 16 := by ring
      rw [hid]; positivity
    positivity
  · norm_num; rw [amp7_noESE_eq_three]
    have hq : 0 < 120 * Real.cos t ^ 4 - 248 * Real.cos t ^ 3 + 174 * Real.cos t ^ 2 -
        66 * Real.cos t + 29 := by
      have hid : 120 * Real.cos t ^ 4 - 248 * Real.cos t ^ 3 + 174 * Real.cos t ^ 2 -
          66 * Real.cos t + 29 = 120 * Real.cos t ^ 2 * (Real.cos t - 31 / 30) ^ 2 +
          45 * (Real.cos t - 11 / 15) ^ 2 + 13 / 15 * Real.cos t ^ 2 + 24 / 5 := by ring
      rw [hid]; positivity
    positivity

end DecompositionAndSmallCases

/-! ### 3. Regions 1 and 2 (`m ≥ 4`) -/

section RegionsOneAndTwo

/-- Global upper bound `noESEG m t ≤ 2 (1 + m) (1 + 2m)`. -/
theorem noESEG_le (m : ℕ) (t : ℝ) :
    noESEG m t ≤ 2 * (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) := by
  rw [noESEG_def]
  have h1 : 1 - Real.cos (2 * (m : ℝ) * t) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * (m : ℝ) * t)]
  have hm : 0 ≤ (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) := by positivity
  calc
    -(1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) * (Real.cos (2 * (m : ℝ) * t) - 1)
        = (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) * (1 - Real.cos (2 * (m : ℝ) * t)) := by ring
    _ ≤ (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) * 2 := by gcongr
    _ = 2 * (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) := by ring

/-- Region 1 lower bound: for `m ≥ 4` and `t ∈ (0, (2m - 1)π / (2m) - 1 / √m]`,
`2 (1 + m) (1 + 2m) < noESEF m t`. -/
theorem noESEF_gt_region1 {m : ℕ} (hm : 4 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 ((2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) - 1 / Real.sqrt m)) :
    2 * (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) < noESEF m t := by
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt m := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt hmR
  have hsqrt_pos : 0 < Real.sqrt m := by linarith
  have hm_ge_sqrt : Real.sqrt m ≤ m := by
    calc
      Real.sqrt m ≤ Real.sqrt m * (Real.sqrt m / 2) := by
        nlinarith [hsqrt_ge, hsqrt_pos]
      _ = (Real.sqrt m) ^ 2 / 2 := by ring
      _ = (m : ℝ) / 2 := by rw [Real.sq_sqrt hm_pos.le]
      _ ≤ m := by linarith
  set s := Real.pi - t
  set θ₀ := Real.pi / (4 * (m : ℝ)) + 1 / (2 * Real.sqrt m)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hs_ge : θ₀ ≤ s / 2 := by
    have ht' := ht.2
    have hsplit : (2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) =
        Real.pi - 2 * (Real.pi / (4 * (m : ℝ))) := by
      field_simp [hm_pos.ne']; ring
    have hsqrt_eq : 1 / Real.sqrt m = 2 * (1 / (2 * Real.sqrt m)) := by ring
    rw [hsplit, hsqrt_eq] at ht'
    dsimp only [θ₀, s]; linarith
  have hs_lt : s / 2 < Real.pi / 2 := by dsimp only [s]; linarith [ht.1]
  have hθ₀_lt_inv : θ₀ < 1 / Real.sqrt m := by
    have h1 : Real.pi / (4 * (m : ℝ)) < 1 / (2 * Real.sqrt m) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      calc
        Real.pi * (2 * Real.sqrt m) < 4 * (2 * Real.sqrt m) := by
          gcongr; exact Real.pi_lt_four
        _ ≤ (2 * Real.sqrt m) * (2 * Real.sqrt m) := by gcongr; linarith
        _ = 4 * (Real.sqrt m) ^ 2 := by ring
        _ = 4 * (m : ℝ) := by rw [Real.sq_sqrt hm_pos.le]
        _ = 1 * (4 * (m : ℝ)) := by ring
    dsimp only [θ₀]
    linarith [show 1 / (2 * Real.sqrt m) + 1 / (2 * Real.sqrt m) = 1 / Real.sqrt m by ring]
  have hθ₀_lt_half : θ₀ < 1 / 2 := by
    calc
      θ₀ < 1 / Real.sqrt m := hθ₀_lt_inv
      _ ≤ 1 / 2 := by gcongr
  have hθ₀_lt_pi2 : θ₀ < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin_le : Real.sin θ₀ ≤ Real.sin (s / 2) := by
    rcases eq_or_lt_of_le hs_ge with heq | hlt
    · rw [heq]
    · exact (Real.strictMonoOn_sin ⟨by linarith, hθ₀_lt_pi2.le⟩
        ⟨by linarith, hs_lt.le⟩ hlt).le
  have hsin_lb : θ₀ - θ₀ ^ 3 / 6 < Real.sin (s / 2) :=
    (Real.sin_gt_sub_cube hθ₀_pos).trans_le hsin_le
  have hsin_lb_pos : 0 < θ₀ - θ₀ ^ 3 / 6 := by
    have hsq : θ₀ ^ 2 < 1 / 4 := by nlinarith
    nlinarith
  have h2sin_sq : 2 * θ₀ ^ 2 - 2 / 3 * θ₀ ^ 4 < 2 * Real.sin (s / 2) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hsin_lb hsin_lb_pos.le (by decide : 2 ≠ 0)
    have hpoly : 2 * (θ₀ - θ₀ ^ 3 / 6) ^ 2 = 2 * θ₀ ^ 2 - 2 / 3 * θ₀ ^ 4 + θ₀ ^ 6 / 18 := by
      ring
    nlinarith [show 0 ≤ θ₀ ^ 6 / 18 by positivity]
  have hθ₀_pow4 : θ₀ ^ 4 ≤ 1 / (m : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ hθ₀_pos.le hθ₀_lt_inv.le 4
    rwa [div_pow, one_pow, show (Real.sqrt m) ^ 4 = ((Real.sqrt m) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hm_pos.le] at h
  have h2θ₀_sq : 2 * θ₀ ^ 2 =
      Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) + Real.pi / (2 * (m : ℝ) * Real.sqrt m) +
        1 / (2 * (m : ℝ)) := by
    dsimp only [θ₀]
    have hsq_r : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsqrt_pos.ne']
    nlinarith [hsq_r]
  have hpi_sq : 11 / (24 * (m : ℝ) ^ 2) <
      Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) - 2 / 3 * (1 / (m : ℝ) ^ 2) := by
    have hpi3 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [show Real.pi ^ 2 / (8 * (m : ℝ) ^ 2) - 2 / 3 * (1 / (m : ℝ) ^ 2) =
        (3 * Real.pi ^ 2 - 16) / (24 * (m : ℝ) ^ 2) by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hpi_sqrt : 3 / (2 * (m : ℝ) * Real.sqrt m) < Real.pi / (2 * (m : ℝ) * Real.sqrt m) := by
    gcongr; exact Real.pi_gt_three
  have hgap : 2 * (1 + (m : ℝ)) / ((m : ℝ) * (1 + 4 * (m : ℝ))) <
      1 / (2 * (m : ℝ)) + 3 / (2 * (m : ℝ) * Real.sqrt m) := by
    have hid : 1 / (2 * (m : ℝ)) + 3 / (2 * (m : ℝ) * Real.sqrt m) -
        2 * (1 + (m : ℝ)) / ((m : ℝ) * (1 + 4 * (m : ℝ))) =
        3 * (1 + 4 * (m : ℝ) - Real.sqrt m) /
          (2 * (m : ℝ) * (1 + 4 * (m : ℝ)) * Real.sqrt m) := by
      field_simp [hm_pos.ne', hsqrt_pos.ne', show (1 + 4 * (m : ℝ)) ≠ 0 by linarith]; ring
    have hpos : 0 < 3 * (1 + 4 * (m : ℝ) - Real.sqrt m) /
        (2 * (m : ℝ) * (1 + 4 * (m : ℝ)) * Real.sqrt m) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hsin_final :
      2 * (1 + (m : ℝ)) / ((m : ℝ) * (1 + 4 * (m : ℝ))) < 2 * Real.sin (s / 2) ^ 2 := by
    linarith [show 11 / (24 * (m : ℝ) ^ 2) > 0 by positivity]
  have hcos_eq : Real.cos t + 1 = 2 * Real.sin (s / 2) ^ 2 := by
    have h1 : Real.cos t = -Real.cos s := by
      rw [show t = Real.pi - s by dsimp only [s]; ring, Real.cos_pi_sub]
    have h2 : Real.sin (s / 2) ^ 2 = 1 / 2 - Real.cos s / 2 := by
      rw [Real.sin_sq_eq_half_sub (s / 2), show 2 * (s / 2) = s by ring]
    linarith
  have hsecond : 0 ≤ (m : ℝ) * (2 * (m : ℝ) - 1) * (Real.cos ((2 * (m : ℝ) + 1) * t) + 1) :=
    mul_nonneg (mul_nonneg hm_pos.le (by linarith))
      (by linarith [Real.neg_one_le_cos ((2 * (m : ℝ) + 1) * t)])
  have hmain : 2 * (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) <
      (m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ)) * (Real.cos t + 1) := by
    rw [hcos_eq]
    have hmul := (mul_lt_mul_iff_right₀
      (show 0 < (m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ)) by positivity)).mpr hsin_final
    have hlhs : 2 * (1 + (m : ℝ)) / ((m : ℝ) * (1 + 4 * (m : ℝ))) *
        ((m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ))) =
        2 * (1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) := by
      field_simp [hm_pos.ne', show (1 + 4 * (m : ℝ)) ≠ 0 by linarith]
    linarith
  rw [noESEF_def]; linarith

private lemma sin_nat_mul_pi (k : ℕ) : Real.sin ((k : ℝ) * Real.pi) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add_pi, ih, neg_zero]

private lemma cos_nat_mul_pi (k : ℕ) : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add_pi, ih, pow_succ]; ring

/-- Exact value of `noESEF m t - noESEG m t` at the right endpoint `t₁ = π - 2π / (2m + 1)`. -/
theorem noESEF_sub_noESEG_endpoint {m : ℕ} (hm : 1 ≤ m) :
    let t₁ := Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1)
    noESEF m t₁ - noESEG m t₁ =
      (1 + 2 * (m : ℝ)) * (4 * (m : ℝ) ^ 2 - 1) *
        (1 - Real.cos (2 * Real.pi / (2 * (m : ℝ) + 1))) := by
  dsimp only
  set α := 2 * Real.pi / (2 * (m : ℝ) + 1)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1_ne : (2 * (m : ℝ) + 1) ≠ 0 := by linarith
  have hc1 : Real.cos (Real.pi - α) = -Real.cos α := Real.cos_pi_sub α
  have hc2 : Real.cos ((2 * (m : ℝ) + 1) * (Real.pi - α)) = -1 := by
    have harg : (2 * (m : ℝ) + 1) * (Real.pi - α) =
        ((2 * m - 1 : ℕ) : ℝ) * Real.pi := by
      have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; dsimp only [α]; field_simp [h2m1_ne]; ring
    rw [harg, cos_nat_mul_pi, Odd.neg_one_pow ⟨m - 1, by omega⟩]
  have hc3 : Real.cos (2 * (m : ℝ) * (Real.pi - α)) = Real.cos α := by
    have harg : 2 * (m : ℝ) * (Real.pi - α) =
        ((2 * m - 2 : ℕ) : ℝ) * Real.pi + α := by
      have hcast : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; dsimp only [α]; field_simp [h2m1_ne]; ring
    rw [harg, Real.cos_add, cos_nat_mul_pi, sin_nat_mul_pi,
      Even.neg_one_pow ⟨m - 1, by omega⟩]
    ring
  rw [noESEF_def, noESEG_def, hc1, hc2, hc3]; ring

private lemma hasDerivAt_noESEF_sub_noESEG (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ noESEF m x - noESEG m x)
      (-(m : ℝ) * (1 + 2 * (m : ℝ)) * ((1 + 4 * (m : ℝ)) * Real.sin t +
        (2 * (m : ℝ) - 1) * Real.sin ((2 * (m : ℝ) + 1) * t) +
          (2 * (m : ℝ) + 2) * Real.sin (2 * (m : ℝ) * t))) t := by
  have hd1 : HasDerivAt (fun x ↦ Real.cos x + 1) (-Real.sin t) t := by
    simpa using (Real.hasDerivAt_cos t).add_const 1
  have hd2 : HasDerivAt (fun x ↦ Real.cos ((2 * (m : ℝ) + 1) * x) + 1)
      (-Real.sin ((2 * (m : ℝ) + 1) * t) * (2 * (m : ℝ) + 1)) t := by
    have h := (Real.hasDerivAt_cos ((2 * (m : ℝ) + 1) * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * (m : ℝ) + 1))
    exact h.add_const 1
  have hd3 : HasDerivAt (fun x ↦ Real.cos (2 * (m : ℝ) * x) - 1)
      (-Real.sin (2 * (m : ℝ) * t) * (2 * (m : ℝ))) t := by
    have h := (Real.hasDerivAt_cos (2 * (m : ℝ) * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * (m : ℝ)))
    exact h.sub_const 1
  have hdf := ((hd1.const_mul ((m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ)))).add
    (hd2.const_mul ((m : ℝ) * (2 * (m : ℝ) - 1)))).sub
    (hd3.const_mul (-(1 + (m : ℝ)) * (1 + 2 * (m : ℝ))))
  have heq : (fun x ↦ noESEF m x - noESEG m x) =
      (((fun y ↦ (m : ℝ) * (1 + 2 * (m : ℝ)) * (1 + 4 * (m : ℝ)) * (Real.cos y + 1)) +
        (fun y ↦ (m : ℝ) * (2 * (m : ℝ) - 1) * (Real.cos ((2 * (m : ℝ) + 1) * y) + 1))) -
        (fun y ↦ -(1 + (m : ℝ)) * (1 + 2 * (m : ℝ)) * (Real.cos (2 * (m : ℝ) * y) - 1))) := by
    ext x; simp only [noESEF_def, noESEG_def, Pi.add_apply, Pi.sub_apply]
  rw [heq]
  exact hdf.congr_deriv (by ring)

/-- Negative derivative of `noESEF m - noESEG m` on Region 2 (`m ≥ 4`). -/
theorem noESEF_sub_noESEG_deriv_neg_region2 {m : ℕ} (hm : 4 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc ((2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) - 1 / Real.sqrt m)
      (Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1))) :
    deriv (fun x ↦ noESEF m x - noESEG m x) t < 0 := by
  rw [(hasDerivAt_noESEF_sub_noESEG m t).deriv]
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hsqrt_ge : 2 ≤ Real.sqrt m := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt hmR
  have hsqrt_pos : 0 < Real.sqrt m := by linarith
  set s := Real.pi - t
  have hs_lo : 2 * Real.pi / (2 * (m : ℝ) + 1) ≤ s := by dsimp only [s]; linarith [ht.2]
  have hs_hi : s ≤ Real.pi / (2 * (m : ℝ)) + 1 / Real.sqrt m := by
    have hsplit : (2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) =
        Real.pi - Real.pi / (2 * (m : ℝ)) := by
      field_simp [hm_pos.ne']
    have ht1 := ht.1; rw [hsplit] at ht1; dsimp only [s]; linarith
  have hs_lt_pi : s < Real.pi := by
    have h1 : Real.pi / (2 * (m : ℝ)) + 1 / Real.sqrt m ≤ Real.pi / 8 + 1 / 2 := by
      gcongr; linarith
    have h2 : Real.pi / 8 + 1 / 2 < Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hs2_pos : 0 < s / 2 := by
    have : 0 < 2 * Real.pi / (2 * (m : ℝ) + 1) := by positivity
    linarith
  have hs2_lt_045 : s / 2 < 0.45 := by
    have hs1 : s ≤ 2 * (Real.pi / (4 * (m : ℝ))) + 2 * (1 / (2 * Real.sqrt m)) := by
      linarith [show Real.pi / (2 * (m : ℝ)) = 2 * (Real.pi / (4 * (m : ℝ))) by ring,
        show 1 / Real.sqrt m = 2 * (1 / (2 * Real.sqrt m)) by ring]
    have h1 : s / 2 ≤ Real.pi / (4 * (m : ℝ)) + 1 / (2 * Real.sqrt m) := by linarith
    have h2 : Real.pi / (4 * (m : ℝ)) + 1 / (2 * Real.sqrt m) ≤ Real.pi / 16 + 1 / 4 := by
      gcongr <;> linarith
    linarith [Real.pi_lt_d4]
  have hcos_lb : 1 - (0.45 : ℝ) ^ 2 / 2 ≤ Real.cos (s / 2) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := s / 2)
    have hsq : (s / 2) ^ 2 ≤ (0.45 : ℝ) ^ 2 := by nlinarith [hs2_pos, hs2_lt_045]
    linarith
  have hu_pos : 0 < Real.pi / (2 * (m : ℝ) + 1) := by positivity
  have hu_lt_035 : Real.pi / (2 * (m : ℝ) + 1) < 0.35 := by
    calc
      Real.pi / (2 * (m : ℝ) + 1) ≤ Real.pi / 9 := by gcongr; linarith
      _ < 3.1416 / 9 := by gcongr; exact Real.pi_lt_d4
      _ < 0.35 := by norm_num
  have hsin_half_lb : 3.07 / (2 * (m : ℝ) + 1) < Real.sin (s / 2) := by
    have hs_half : Real.pi / (2 * (m : ℝ) + 1) ≤ s / 2 := by
      linarith [show 2 * Real.pi / (2 * (m : ℝ) + 1) =
        2 * (Real.pi / (2 * (m : ℝ) + 1)) by ring]
    have hsin_mono : Real.sin (Real.pi / (2 * (m : ℝ) + 1)) ≤ Real.sin (s / 2) := by
      rcases eq_or_lt_of_le hs_half with heq | hlt
      · rw [heq]
      · exact (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩ hlt).le
    have hcube := Real.sin_gt_sub_cube hu_pos
    set u := Real.pi / (2 * (m : ℝ) + 1)
    have h1 : u * (1 - (0.35 : ℝ) ^ 2 / 6) < u - u ^ 3 / 6 := by
      have hsq : u ^ 2 < (0.35 : ℝ) ^ 2 := by nlinarith [hu_pos, hu_lt_035]
      nlinarith
    have h2 : 3.07 / (2 * (m : ℝ) + 1) < u * (1 - (0.35 : ℝ) ^ 2 / 6) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith [Real.pi_gt_d4]
    linarith
  have hsin_s2_nonneg : 0 ≤ Real.sin (s / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨hs2_pos.le, by linarith [Real.pi_gt_three]⟩
  have hcomb_lb : 3 < Real.sin (s / 2) *
      ((8 * (m : ℝ) + 2) * Real.cos (s / 2) - (4 * (m : ℝ) + 4)) := by
    have hlin_lb : 3.19 * (m : ℝ) - 2.2025 ≤
        (8 * (m : ℝ) + 2) * Real.cos (s / 2) - (4 * (m : ℝ) + 4) := by
      have h1 : (8 * (m : ℝ) + 2) * (1 - (0.45 : ℝ) ^ 2 / 2) ≤
          (8 * (m : ℝ) + 2) * Real.cos (s / 2) := by gcongr
      linarith
    have hlin_pos : 0 < 3.19 * (m : ℝ) - 2.2025 := by linarith
    have hmul : 3.07 / (2 * (m : ℝ) + 1) * (3.19 * (m : ℝ) - 2.2025) <
        Real.sin (s / 2) * ((8 * (m : ℝ) + 2) * Real.cos (s / 2) - (4 * (m : ℝ) + 4)) := by
      calc
        3.07 / (2 * (m : ℝ) + 1) * (3.19 * (m : ℝ) - 2.2025)
            < Real.sin (s / 2) * (3.19 * (m : ℝ) - 2.2025) :=
              mul_lt_mul_of_pos_right hsin_half_lb hlin_pos
        _ ≤ Real.sin (s / 2) * ((8 * (m : ℝ) + 2) * Real.cos (s / 2) - (4 * (m : ℝ) + 4)) :=
              mul_le_mul_of_nonneg_left hlin_lb hsin_s2_nonneg
    have h3 : 3 < 3.07 / (2 * (m : ℝ) + 1) * (3.19 * (m : ℝ) - 2.2025) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have htrig1 : Real.sin t = Real.sin s := by
    rw [show t = Real.pi - s by dsimp only [s]; ring, Real.sin_pi_sub]
  have htrig2 : Real.sin ((2 * (m : ℝ) + 1) * t) = Real.sin ((2 * (m : ℝ) + 1) * s) := by
    have harg : (2 * (m : ℝ) + 1) * t =
        ((2 * m + 1 : ℕ) : ℝ) * Real.pi - (2 * (m : ℝ) + 1) * s := by
      push_cast; dsimp only [s]; ring
    rw [harg, Real.sin_sub, sin_nat_mul_pi, cos_nat_mul_pi, Odd.neg_one_pow ⟨m, rfl⟩]
    ring
  have htrig3 : Real.sin (2 * (m : ℝ) * t) = -Real.sin (2 * (m : ℝ) * s) := by
    have harg : 2 * (m : ℝ) * t = ((2 * m : ℕ) : ℝ) * Real.pi - 2 * (m : ℝ) * s := by
      push_cast; dsimp only [s]; ring
    rw [harg, Real.sin_sub, sin_nat_mul_pi, cos_nat_mul_pi, Even.neg_one_pow ⟨m, by ring⟩]
    ring
  have hs_dbl : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul (s / 2), show 2 * (s / 2) = s by ring]
  have hsine := (sinelemma m hsin_s2_nonneg).2
  have hsin_le1 := Real.sin_le_one ((2 * (m : ℝ) + 1) * s)
  have hbracket : 0 < (1 + 4 * (m : ℝ)) * Real.sin t +
      (2 * (m : ℝ) - 1) * Real.sin ((2 * (m : ℝ) + 1) * t) +
        (2 * (m : ℝ) + 2) * Real.sin (2 * (m : ℝ) * t) := by
    rw [htrig1, htrig2, htrig3]
    have hsplit : (1 + 4 * (m : ℝ)) * Real.sin s +
        (2 * (m : ℝ) - 1) * Real.sin ((2 * (m : ℝ) + 1) * s) -
          (2 * (m : ℝ) + 2) * Real.sin (2 * (m : ℝ) * s) =
        (1 + 4 * (m : ℝ)) * Real.sin s - 3 * Real.sin ((2 * (m : ℝ) + 1) * s) -
          (2 * (m : ℝ) + 2) * (Real.sin (2 * (m : ℝ) * s) -
            Real.sin ((2 * (m : ℝ) + 1) * s)) := by ring
    have hbound1 : (2 * (m : ℝ) + 2) * (Real.sin (2 * (m : ℝ) * s) -
        Real.sin ((2 * (m : ℝ) + 1) * s)) ≤ (4 * (m : ℝ) + 4) * Real.sin (s / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsine (by linarith : 0 ≤ 2 * (m : ℝ) + 2)]
    rw [hsplit, hs_dbl] at *
    linarith
  have hpref : -(m : ℝ) * (1 + 2 * (m : ℝ)) < 0 := by nlinarith
  nlinarith

/-- Region 2 strict positivity: for `m ≥ 4`, `noESEG m t < noESEF m t` on
`[(2m - 1)π / (2m) - 1 / √m, π - 2π / (2m + 1)]`. -/
theorem noESEF_gt_noESEG_region2 {m : ℕ} (hm : 4 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc ((2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) - 1 / Real.sqrt m)
      (Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1))) :
    noESEG m t < noESEF m t := by
  set t₀ := (2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) - 1 / Real.sqrt m
  set t₁ := Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1)
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hcont : ContinuousOn (fun x ↦ noESEF m x - noESEG m x) (Set.Icc t₀ t₁) := by
    intro x _
    exact (hasDerivAt_noESEF_sub_noESEG m x).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun x ↦ noESEF m x - noESEG m x) (Set.Icc t₀ t₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁) hcont fun x hx ↦
      noESEF_sub_noESEG_deriv_neg_region2 hm (interior_subset hx)
  have hend : 0 < noESEF m t₁ - noESEG m t₁ := by
    rw [noESEF_sub_noESEG_endpoint (by omega)]
    have hα_pos : 0 < 2 * Real.pi / (2 * (m : ℝ) + 1) := by positivity
    have hα_lt : 2 * Real.pi / (2 * (m : ℝ) + 1) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hcos_lt1 : Real.cos (2 * Real.pi / (2 * (m : ℝ) + 1)) < 1 := by
      conv_rhs => rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_pos.le, hα_lt⟩ hα_pos
    have hpos1 : 0 < 1 + 2 * (m : ℝ) := by linarith
    have hpos2 : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
    have hpos3 : 0 < 1 - Real.cos (2 * Real.pi / (2 * (m : ℝ) + 1)) := by linarith
    positivity
  have ht1 : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.1.trans ht.2, le_rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · linarith
  · linarith [hanti ht ht1 hlt]

end RegionsOneAndTwo

/-! ### 4. Region 3: Taylor Lower Bound near `t = π` (`∀ m ≥ 1`) -/

section RegionThree

/-- Cubic polynomial `R(x)` in the 12th-order Taylor lower bound `B(t) = (t - π)⁶ R((t - π)²)`. -/
noncomputable def noESER (m : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv 6 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((6 : ℕ)! : ℝ) +
    iteratedDeriv 8 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((8 : ℕ)! : ℝ) * x +
    iteratedDeriv 10 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((10 : ℕ)! : ℝ) * x ^ 2 +
    iteratedDeriv 12 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((12 : ℕ)! : ℝ) * x ^ 3

/-- Definitional expansion of `noESER`. -/
theorem noESER_def (m : ℕ) (x : ℝ) :
    noESER m x =
      iteratedDeriv 6 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((6 : ℕ)! : ℝ) +
        iteratedDeriv 8 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((8 : ℕ)! : ℝ) * x +
        iteratedDeriv 10 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((10 : ℕ)! : ℝ) *
          x ^ 2 +
        iteratedDeriv 12 (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi / ((12 : ℕ)! : ℝ) *
          x ^ 3 := rfl

/-- 12th-order Taylor lower bound `B(t) = (t - π)⁶ R((t - π)²)` around `t = π`. -/
noncomputable def noESEB (m : ℕ) (t : ℝ) : ℝ :=
  (t - Real.pi) ^ 6 * noESER m ((t - Real.pi) ^ 2)

/-- Definitional expansion of `noESEB`. -/
theorem noESEB_def (m : ℕ) (t : ℝ) :
    noESEB m t = (t - Real.pi) ^ 6 * noESER m ((t - Real.pi) ^ 2) := rfl

private lemma sum_pow_succ_pull (k : ℕ) (a b : ℝ) :
    ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k + 1 - i) =
      b * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

private lemma sub_mul_geom_sum_pow (a b : ℝ) (k : ℕ) :
    (b - a) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) = b ^ (k + 1) - a ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, sum_pow_succ_pull, ← mul_assoc, mul_comm (b - a) b,
      mul_assoc, ih]; simp only [Nat.sub_self, pow_zero, mul_one]; ring

private lemma vandermonde_three_eq_schur3 (k : ℕ) (u v w : ℝ) :
    (w - v) * u ^ (k + 2) - (w - u) * v ^ (k + 2) + (v - u) * w ^ (k + 2) =
      (w - v) * (w - u) * (v - u) * schur3 k u v w := by
  have hinner (a : ℕ) (ha : a ∈ Finset.range (k + 1)) :
      (w - v) * ∑ b ∈ Finset.range (k + 1 - a), u ^ a * v ^ b * w ^ (k - a - b) =
        u ^ a * w ^ (k + 1 - a) - u ^ a * v ^ (k + 1 - a) := by
    have hak := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h1 : ∑ b ∈ Finset.range (k + 1 - a), u ^ a * v ^ b * w ^ (k - a - b) =
        u ^ a * ∑ b ∈ Finset.range ((k - a) + 1), v ^ b * w ^ (k - a - b) := by
      rw [show k + 1 - a = (k - a) + 1 by omega, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← mul_assoc, mul_comm (w - v) (u ^ a), mul_assoc, sub_mul_geom_sum_pow v w (k - a),
      show k - a + 1 = k + 1 - a by omega]; ring
  have hstep1 : (w - v) * schur3 k u v w = ∑ a ∈ Finset.range (k + 1), u ^ a * w ^ (k + 1 - a) -
      ∑ a ∈ Finset.range (k + 1), u ^ a * v ^ (k + 1 - a) := by
    rw [schur3_def, Finset.mul_sum, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hpull (r : ℝ) : (r - u) * ∑ a ∈ Finset.range (k + 1), u ^ a * r ^ (k + 1 - a) =
      r * (r ^ (k + 1) - u ^ (k + 1)) := by
    rw [sum_pow_succ_pull, ← mul_assoc, mul_comm (r - u) r, mul_assoc, sub_mul_geom_sum_pow]
  linear_combination -(w - u) * (v - u) * hstep1 - (v - u) * hpull w + (w - u) * hpull v

private lemma coeff7_noESE_alt_sum_eq_schur3 {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 1 * (1 : ℝ) ^ (2 * (k + 3)) -
        coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 2 * (2 * m : ℝ) ^ (2 * (k + 3)) +
        coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 3 * (2 * m + 1 : ℝ) ^ (2 * (k + 3)) =
      (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4 *
        schur3 k 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < 1 := one_pos
  have hxy : (1 : ℝ) < 2 * (m : ℝ) := by linarith
  have hyz : 2 * (m : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have hpow (r : ℝ) : r ^ (2 * (k + 3)) = r ^ 2 * (r ^ 2) ^ (k + 2) := by rw [pow_mul, pow_succ']
  rw [coeff7_one_eq hx hxy hyz, coeff7_two_eq hx hxy hyz, coeff7_three_eq hx hxy hyz,
    hpow 1, hpow (2 * (m : ℝ)), hpow (2 * (m : ℝ) + 1),
    show ((1 : ℝ) ^ 2) = 1 by norm_num]
  let v : ℝ := (2 * (m : ℝ)) ^ 2
  let w : ℝ := (2 * (m : ℝ) + 1) ^ 2
  let D : ℝ := 2 * v * (w - 1) * (1 - v + w)
  have hnum : v * w * (w - v) / D * (1 * (1 : ℝ) ^ (k + 2)) -
      1 * w * (w - 1) / D * (v * v ^ (k + 2)) +
      1 * v * (v - 1) / D * (w * w ^ (k + 2)) =
      1 * v * w * ((w - v) * (1 : ℝ) ^ (k + 2) - (w - 1) * v ^ (k + 2) +
        (v - 1) * w ^ (k + 2)) / D := by ring
  change v * w * (w - v) / D * (1 * (1 : ℝ) ^ (k + 2)) -
      1 * w * (w - 1) / D * (v * v ^ (k + 2)) +
      1 * v * (v - 1) / D * (w * w ^ (k + 2)) = _
  rw [hnum, vandermonde_three_eq_schur3 k 1 v w]
  have hD_eq : D = 64 * (m : ℝ) ^ 3 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
    dsimp only [D, v, w]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hpref : 1 * v * w * ((w - v) * (w - 1) * (v - 1)) / D =
      (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4 := by
    rw [div_eq_div_iff hD_pos.ne' (by norm_num)]
    dsimp only [D, v, w]; ring
  rw [show 1 * v * w * ((w - v) * (w - 1) * (v - 1) * schur3 k 1 v w) / D =
      (1 * v * w * ((w - v) * (w - 1) * (v - 1)) / D) * schur3 k 1 v w by ring, hpref]

private lemma schur3_nonneg (k : ℕ) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ schur3 k u v w := by
  rw [schur3_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma schur3_succ_le (k : ℕ) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (huv : u ≤ w) (hvw : v ≤ w) :
    schur3 (k + 1) u v w ≤ 3 * w * schur3 k u v w := by
  have hnonneg := schur3_nonneg k hu hv hw
  have h0_le : ∑ b ∈ Finset.range (k + 1), v ^ b * w ^ (k - b) ≤ schur3 k u v w := by
    rw [schur3_def]
    have h0 := Finset.single_le_sum (f := fun a ↦ ∑ b ∈ Finset.range (k + 1 - a),
      u ^ a * v ^ b * w ^ (k - a - b))
      (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity)
      (Finset.mem_range.mpr k.succ_pos)
    simpa only [Nat.sub_zero, pow_zero, one_mul] using h0
  have hw_le : w ^ k ≤ schur3 k u v w := by
    have h1 := Finset.single_le_sum (f := fun b ↦ v ^ b * w ^ (k - b))
      (fun b _ ↦ by positivity) (Finset.mem_range.mpr k.succ_pos)
    simpa only [pow_zero, one_mul, Nat.sub_zero] using h1.trans h0_le
  have hsplit : schur3 (k + 1) u v w =
      (∑ b ∈ Finset.range (k + 2), v ^ b * w ^ (k + 1 - b)) + u * schur3 k u v w := by
    rw [schur3_def, Finset.sum_range_succ', schur3_def, Finset.mul_sum]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]
    simp_rw [Finset.mul_sum]
    rw [add_comm]
  have hsplit0 : ∑ b ∈ Finset.range (k + 2), v ^ b * w ^ (k + 1 - b) =
      w ^ (k + 1) + v * ∑ b ∈ Finset.range (k + 1), v ^ b * w ^ (k - b) := by
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, pow_succ']
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsplit, hsplit0, pow_succ']
  nlinarith [mul_le_mul_of_nonneg_left h0_le hv, mul_le_mul_of_nonneg_left hw_le hw,
    mul_le_mul_of_nonneg_right huv hnonneg, mul_le_mul_of_nonneg_right hvw hnonneg]

private lemma amp7_noESE_deriv_even_eq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    iteratedDeriv (2 * (k + 3)) (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi =
      (-1 : ℝ) ^ k * ((2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4 *
        schur3 k 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)) := by
  have hev := amp7_iteratedDeriv_even_at_pi (x := 1) (y := 2 * m) (z := 2 * m + 1)
    one_pos (by omega) (by omega) ⟨0, rfl⟩ ⟨m, by ring⟩ ⟨m, rfl⟩ (n := k + 3) (by omega)
  push_cast at hev
  rw [hev, coeff7_noESE_alt_sum_eq_schur3 hm k,
    show (-1 : ℝ) ^ (k + 3 + 1) = (-1 : ℝ) ^ k by
      rw [show k + 3 + 1 = k + 2 * 2 by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]]

private lemma schur3_noESE_zero (m : ℕ) :
    schur3 0 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2) = 1 := by
  rw [schur3_def]; simp

private lemma schur3_noESE_one (m : ℕ) :
    let t := (m : ℝ) - 1
    schur3 1 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2) =
      14 + 20 * t + 8 * t ^ 2 := by
  rw [schur3_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private lemma schur3_noESE_two (m : ℕ) :
    let t := (m : ℝ) - 1
    schur3 2 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2) =
      147 + 420 * t + 468 * t ^ 2 + 240 * t ^ 3 + 48 * t ^ 4 := by
  rw [schur3_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private lemma schur3_noESE_three (m : ℕ) :
    let t := (m : ℝ) - 1
    schur3 3 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2) =
      1408 + 6000 * t + 10900 * t ^ 2 + 10800 * t ^ 3 + 6160 * t ^ 4 +
        1920 * t ^ 5 + 256 * t ^ 6 := by
  rw [schur3_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  ring

private lemma noESER_eq_pref_mul {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    let P := (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4
    let h₁ := schur3 1 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
    let h₂ := schur3 2 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
    let h₃ := schur3 3 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
    noESER m x = P * (1 / ((6 : ℕ)! : ℝ) - h₁ / ((8 : ℕ)! : ℝ) * x +
      h₂ / ((10 : ℕ)! : ℝ) * x ^ 2 - h₃ / ((12 : ℕ)! : ℝ) * x ^ 3) := by
  rw [noESER_def,
    show (6 : ℕ) = 2 * (0 + 3) by rfl, amp7_noESE_deriv_even_eq hm 0, schur3_noESE_zero,
    show (8 : ℕ) = 2 * (1 + 3) by rfl, amp7_noESE_deriv_even_eq hm 1,
    show (10 : ℕ) = 2 * (2 + 3) by rfl, amp7_noESE_deriv_even_eq hm 2,
    show (12 : ℕ) = 2 * (3 + 3) by rfl, amp7_noESE_deriv_even_eq hm 3]
  norm_num [pow_zero, pow_one]
  ring

/-- `noESER m` is strictly decreasing on `ℝ` for every `m ≥ 1`. -/
theorem noESER_strictAnti {m : ℕ} (hm : 1 ≤ m) : StrictAnti (noESER m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  set P := (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4
  set h₁ := schur3 1 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
  set h₂ := schur3 2 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
  set h₃ := schur3 3 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
  have hP : 0 < P :=
    div_pos (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) (by norm_num)
  have hh₃ : 0 < h₃ := schur3_pos 3 one_pos (by positivity) (by positivity)
  have hdisc : 0 < 45 * h₁ * h₃ - 22 * h₂ ^ 2 := by
    have ht : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hmR
    dsimp only [h₁, h₂, h₃]
    rw [schur3_noESE_one, schur3_noESE_two, schur3_noESE_three]
    set t := (m : ℝ) - 1
    have hid : 45 * (14 + 20 * t + 8 * t ^ 2) * (1408 + 6000 * t + 10900 * t ^ 2 +
        10800 * t ^ 3 + 6160 * t ^ 4 + 1920 * t ^ 5 + 256 * t ^ 6) -
        22 * (147 + 420 * t + 468 * t ^ 2 + 240 * t ^ 3 + 48 * t ^ 4) ^ 2 =
        411642 + 2330640 * t + 5866056 * t ^ 2 + 8573040 * t ^ 3 + 7960608 * t ^ 4 +
          4812480 * t ^ 5 + 1851264 * t ^ 6 + 414720 * t ^ 7 + 41472 * t ^ 8 := by ring
    rw [hid]; positivity
  have hfun : noESER m = fun x ↦ P * (1 / ((6 : ℕ)! : ℝ) - h₁ / ((8 : ℕ)! : ℝ) * x +
      h₂ / ((10 : ℕ)! : ℝ) * x ^ 2 - h₃ / ((12 : ℕ)! : ℝ) * x ^ 3) := by
    ext x; exact noESER_eq_pref_mul hm x
  have hder : ∀ x : ℝ, HasDerivAt (noESER m)
      (P * (-h₁ / ((8 : ℕ)! : ℝ) + 2 * h₂ / ((10 : ℕ)! : ℝ) * x -
        3 * h₃ / ((12 : ℕ)! : ℝ) * x ^ 2)) x := fun x ↦ by
    rw [hfun]
    have hx1 : HasDerivAt (fun y : ℝ ↦ h₁ / ((8 : ℕ)! : ℝ) * y) (h₁ / ((8 : ℕ)! : ℝ) * 1) x :=
      (hasDerivAt_id x).const_mul (h₁ / ((8 : ℕ)! : ℝ))
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (1 * x + x * 1) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ sq y)
    have hcu : HasDerivAt (fun y : ℝ ↦ y ^ 3) ((1 * x + x * 1) * x + x ^ 2 * 1) x :=
      (hsq.mul (hasDerivAt_id x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ pow_succ y 2)
    have hx2 := hsq.const_mul (h₂ / ((10 : ℕ)! : ℝ))
    have hx3 := hcu.const_mul (h₃ / ((12 : ℕ)! : ℝ))
    have hd := ((((hasDerivAt_const x (1 / ((6 : ℕ)! : ℝ))).sub hx1).add hx2).sub hx3).const_mul P
    exact hd.congr_deriv (by ring)
  refine strictAnti_of_hasDerivAt_neg hder fun x ↦ ?_
  have hquad_pos : 0 < h₃ * x ^ 2 - 88 * h₂ * x + 3960 * h₁ := by
    have hmul : h₃ * (h₃ * x ^ 2 - 88 * h₂ * x + 3960 * h₁) =
        (h₃ * x - 44 * h₂) ^ 2 + 88 * (45 * h₁ * h₃ - 22 * h₂ ^ 2) := by ring
    have hpos : 0 < h₃ * (h₃ * x ^ 2 - 88 * h₂ * x + 3960 * h₁) := by
      rw [hmul]; positivity
    exact pos_of_mul_pos_right (a := h₃) hpos hh₃.le
  have hid : P * (-h₁ / ((8 : ℕ)! : ℝ) + 2 * h₂ / ((10 : ℕ)! : ℝ) * x -
      3 * h₃ / ((12 : ℕ)! : ℝ) * x ^ 2) =
      -(3 * P / ((12 : ℕ)! : ℝ)) * (h₃ * x ^ 2 - 88 * h₂ * x + 3960 * h₁) := by
    norm_num [Nat.factorial]; ring
  rw [hid]
  have h3P : 0 < 3 * P / ((12 : ℕ)! : ℝ) := by positivity
  nlinarith

/-- Strict positivity of `noESER m` at `(2π / (2m + 1))²` for every `m ≥ 1`. -/
theorem noESER_endpoint_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < noESER m ((2 * Real.pi / (2 * (m : ℝ) + 1)) ^ 2) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  rw [noESER_eq_pref_mul hm]
  set P := (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4
  set h₁ := schur3 1 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
  set h₂ := schur3 2 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
  set h₃ := schur3 3 1 ((2 * (m : ℝ)) ^ 2) ((2 * (m : ℝ) + 1) ^ 2)
  set w := (2 * (m : ℝ) + 1) ^ 2
  set p := 4 * Real.pi ^ 2
  have hP : 0 < P :=
    div_pos (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) (by norm_num)
  have hw : 0 < w := by dsimp only [w]; positivity
  have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by linarith
  have hh₁ : 0 < h₁ := schur3_pos 1 one_pos (by positivity) (by positivity)
  have hh₂ : 0 < h₂ := schur3_pos 2 one_pos (by positivity) (by positivity)
  have hh₃ : 0 < h₃ := schur3_pos 3 one_pos (by positivity) (by positivity)
  have hp_lo : 39 < p := by
    have h : 3.14 ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
    dsimp only [p]; linarith
  have hp_hi : p < 40 := by
    have h : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    dsimp only [p]; linarith
  have hpow_eq : (2 * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 = p / w := by
    dsimp only [p, w]; rw [div_pow]; congr 1; ring
  rw [hpow_eq]
  have hlb_poly : 0 < 665280 * w ^ 3 - 11880 * h₁ * w ^ 2 * 40 +
      132 * h₂ * w * 39 ^ 2 - h₃ * 40 ^ 3 := by
    have ht : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr hmR
    dsimp only [h₁, h₂, h₃, w]
    rw [schur3_noESE_one, schur3_noESE_two, schur3_noESE_three]
    set t := (m : ℝ) - 1
    have hwt : (2 * (m : ℝ) + 1) ^ 2 = 9 + 12 * t + 4 * t ^ 2 := by dsimp only [t]; ring
    rw [hwt]
    have hid : 665280 * (9 + 12 * t + 4 * t ^ 2) ^ 3 -
        11880 * (14 + 20 * t + 8 * t ^ 2) * (9 + 12 * t + 4 * t ^ 2) ^ 2 * 40 +
        132 * (147 + 420 * t + 468 * t ^ 2 + 240 * t ^ 3 + 48 * t ^ 4) *
          (9 + 12 * t + 4 * t ^ 2) * 39 ^ 2 -
        (1408 + 6000 * t + 10900 * t ^ 2 + 10800 * t ^ 3 + 6160 * t ^ 4 +
          1920 * t ^ 5 + 256 * t ^ 6) * 40 ^ 3 =
        121621676 + 462207648 * t + 713458880 * t ^ 2 + 568631232 * t ^ 3 +
          243592448 * t ^ 4 + 51689472 * t ^ 5 + 3916544 * t ^ 6 := by ring
    rw [hid]; positivity
  have hlb_p : 0 < 665280 * w ^ 3 - 11880 * h₁ * w ^ 2 * p +
      132 * h₂ * w * p ^ 2 - h₃ * p ^ 3 := by
    have h1 : 11880 * h₁ * w ^ 2 * p < 11880 * h₁ * w ^ 2 * 40 := by gcongr
    have h2 : 132 * h₂ * w * 39 ^ 2 < 132 * h₂ * w * p ^ 2 := by gcongr
    have h3 : h₃ * p ^ 3 < h₃ * 40 ^ 3 := by gcongr
    linarith
  have hident : 1 / ((6 : ℕ)! : ℝ) - h₁ / ((8 : ℕ)! : ℝ) * (p / w) +
      h₂ / ((10 : ℕ)! : ℝ) * (p / w) ^ 2 - h₃ / ((12 : ℕ)! : ℝ) * (p / w) ^ 3 =
      (665280 * w ^ 3 - 11880 * h₁ * w ^ 2 * p + 132 * h₂ * w * p ^ 2 - h₃ * p ^ 3) /
        (((12 : ℕ)! : ℝ) * w ^ 3) := by
    norm_num [Nat.factorial]; field_simp [hw.ne']; ring
  rw [hident]
  exact mul_pos hP (div_pos hlb_p (by positivity))

/-- Strict positivity of `noESEB m t` on `[π - 2π / (2m + 1), π)` for every `m ≥ 1`. -/
theorem noESEB_pos {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ico (Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1)) Real.pi) :
    0 < noESEB m t := by
  rw [noESEB_def]
  have hs_pos : 0 < Real.pi - t := sub_pos.mpr ht.2
  have hs_le : Real.pi - t ≤ 2 * Real.pi / (2 * (m : ℝ) + 1) := by linarith [ht.1]
  have hsq_le : (t - Real.pi) ^ 2 ≤ (2 * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 := by
    rw [show (t - Real.pi) ^ 2 = (Real.pi - t) ^ 2 by ring]
    exact pow_le_pow_left₀ hs_pos.le hs_le 2
  have hR_pos : 0 < noESER m ((t - Real.pi) ^ 2) :=
    (noESER_endpoint_pos hm).trans_le ((noESER_strictAnti hm).antitone hsq_le)
  exact mul_pos (Even.pow_pos (by decide : Even 6) (sub_ne_zero.mpr ht.2.ne)) hR_pos

private lemma noESEB_pair_nonneg {P s h0 h1 : ℝ} (k : ℕ) (hP : 0 ≤ P) (hs : 0 ≤ s)
    (hnum : 0 ≤ (2 * (k : ℝ) + 7) * (2 * (k : ℝ) + 8) * h0 - s ^ 2 * h1) :
    0 ≤ P * h0 / ((2 * (k + 3))! : ℝ) * s ^ (2 * (k + 3)) +
      -(P * h1) / ((2 * (k + 1 + 3))! : ℝ) * s ^ (2 * (k + 1 + 3)) := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfact_rel : ((2 * (k + 1 + 3))! : ℝ) =
      (2 * (k : ℝ) + 8) * (2 * (k : ℝ) + 7) * ((2 * (k + 3))! : ℝ) := by
    rw [show 2 * (k + 1 + 3) = (2 * (k + 3) + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast; ring
  have hpow_rel : s ^ (2 * (k + 1 + 3)) = s ^ (2 * (k + 3)) * s ^ 2 := by
    rw [show 2 * (k + 1 + 3) = 2 * (k + 3) + 2 by omega, pow_add]
  have hid : P * h0 / ((2 * (k + 3))! : ℝ) * s ^ (2 * (k + 3)) +
      -(P * h1) / ((2 * (k + 1 + 3))! : ℝ) * s ^ (2 * (k + 1 + 3)) =
      P * s ^ (2 * (k + 3)) / ((2 * (k + 1 + 3))! : ℝ) *
        ((2 * (k : ℝ) + 7) * (2 * (k : ℝ) + 8) * h0 - s ^ 2 * h1) := by
    rw [hfact_rel, hpow_rel]
    have hf0 : ((2 * (k + 3))! : ℝ) ≠ 0 := by positivity
    have hk7 : 2 * (k : ℝ) + 7 ≠ 0 := by linarith
    have hk8 : 2 * (k : ℝ) + 8 ≠ 0 := by linarith
    field_simp [hf0, hk7, hk8]; ring
  rw [hid]
  exact mul_nonneg (div_nonneg (mul_nonneg hP (pow_nonneg hs _)) (by positivity)) hnum

/-- Region 3 lower bound: `noESEB m t ≤ amp7 1 (2m) (2m + 1) t` on `[π - 2π / (2m + 1), π)`. -/
theorem noESEB_le_amp7 {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Ico (Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1)) Real.pi) :
    noESEB m t ≤ amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : (0 : ℝ) < 1 := one_pos
  have hxy : (1 : ℝ) < 2 * (m : ℝ) := by linarith
  have hyz : 2 * (m : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  set s := Real.pi - t
  have hs_pos : 0 < s := sub_pos.mpr ht.2
  have hs_le : s ≤ 2 * Real.pi / (2 * (m : ℝ) + 1) := by dsimp only [s]; linarith [ht.1]
  set c0 := coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 0
  set c1 := coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 1
  set c2 := coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 2
  set c3 := coeff7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) 3
  have hamp_pi : c0 - c1 + c2 - c3 = 0 := by
    have h0 := amp7_iteratedDeriv_lt_six_eq_zero (x := 1) (y := 2 * m) (z := 2 * m + 1)
      one_pos (by omega) (by omega) ⟨0, rfl⟩ ⟨m, by ring⟩ ⟨m, rfl⟩ (m := 0) (by omega)
    push_cast at h0
    rw [iteratedDeriv_zero, amp7_eq_sum_coeff7 hx hxy hyz] at h0
    have hcos1 : Real.cos (1 * Real.pi) = -1 := by simp
    have hcos2 : Real.cos (2 * (m : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (m : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
        cos_nat_mul_pi, Even.neg_one_pow ⟨m, by ring⟩]
    have hcos3 : Real.cos ((2 * (m : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (m : ℝ) + 1) * Real.pi = ((2 * m + 1 : ℕ) : ℝ) * Real.pi by
          push_cast; ring, cos_nat_mul_pi, Odd.neg_one_pow ⟨m, rfl⟩]
    rw [hcos1, hcos2, hcos3] at h0
    linarith
  have hamp_s : amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t =
      c0 - c1 * Real.cos s + c2 * Real.cos (2 * (m : ℝ) * s) -
        c3 * Real.cos ((2 * (m : ℝ) + 1) * s) := by
    rw [amp7_eq_sum_coeff7 hx hxy hyz]
    have ht1 : Real.cos (1 * t) = -Real.cos s := by
      rw [one_mul, show t = Real.pi - s by dsimp only [s]; ring, Real.cos_pi_sub]
    have ht2 : Real.cos (2 * (m : ℝ) * t) = Real.cos (2 * (m : ℝ) * s) := by
      have harg : 2 * (m : ℝ) * t = ((2 * m : ℕ) : ℝ) * Real.pi - 2 * (m : ℝ) * s := by
        push_cast; dsimp only [s]; ring
      rw [harg, Real.cos_sub, cos_nat_mul_pi, sin_nat_mul_pi, Even.neg_one_pow ⟨m, by ring⟩]
      ring
    have ht3 : Real.cos ((2 * (m : ℝ) + 1) * t) = -Real.cos ((2 * (m : ℝ) + 1) * s) := by
      have harg : (2 * (m : ℝ) + 1) * t =
          ((2 * m + 1 : ℕ) : ℝ) * Real.pi - (2 * (m : ℝ) + 1) * s := by
        push_cast; dsimp only [s]; ring
      rw [harg, Real.cos_sub, cos_nat_mul_pi, sin_nat_mul_pi, Odd.neg_one_pow ⟨m, rfl⟩]
      ring
    rw [ht1, ht2, ht3]; ring
  let a : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ (n + 1) * (c1 * (1 : ℝ) ^ (2 * n) - c2 * (2 * (m : ℝ)) ^ (2 * n) +
      c3 * (2 * (m : ℝ) + 1) ^ (2 * n)) * s ^ (2 * n) / ((2 * n)! : ℝ)
  have hsum_a : HasSum a (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - c0) := by
    have hs1 := (Real.hasSum_cos s).mul_left (-c1)
    have hs2 := (Real.hasSum_cos (2 * (m : ℝ) * s)).mul_left c2
    have hs3 := (Real.hasSum_cos ((2 * (m : ℝ) + 1) * s)).mul_left (-c3)
    have hcomb := (hs1.add hs2).add hs3
    have hsum_eq : -c1 * Real.cos s + c2 * Real.cos (2 * (m : ℝ) * s) +
        -c3 * Real.cos ((2 * (m : ℝ) + 1) * s) =
        amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - c0 := by
      rw [hamp_s]; ring
    rw [← hsum_eq]
    refine hcomb.congr_fun fun n ↦ ?_
    dsimp only [a]
    rw [show (2 * (m : ℝ) * s) ^ (2 * n) = (2 * (m : ℝ)) ^ (2 * n) * s ^ (2 * n) by
        rw [mul_pow],
      show ((2 * (m : ℝ) + 1) * s) ^ (2 * n) = (2 * (m : ℝ) + 1) ^ (2 * n) * s ^ (2 * n) by
        rw [mul_pow],
      pow_succ (-1 : ℝ) n]
    ring
  have ha0 : a 0 = -c0 := by
    dsimp only [a]; norm_num; linarith
  have ha12 (n : ℕ) (hn : n = 1 ∨ n = 2) : a n = 0 := by
    have h0 := amp7_iteratedDeriv_lt_six_eq_zero (x := 1) (y := 2 * m) (z := 2 * m + 1)
      one_pos (by omega) (by omega) ⟨0, rfl⟩ ⟨m, by ring⟩ ⟨m, rfl⟩ (m := 2 * n) (by omega)
    have hev := amp7_iteratedDeriv_even_at_pi (x := 1) (y := 2 * m) (z := 2 * m + 1)
      one_pos (by omega) (by omega) ⟨0, rfl⟩ ⟨m, by ring⟩ ⟨m, rfl⟩ (n := n) (by omega)
    push_cast at h0 hev
    rw [h0] at hev
    have hvan : c1 * (1 : ℝ) ^ (2 * n) - c2 * (2 * (m : ℝ)) ^ (2 * n) +
        c3 * (2 * (m : ℝ) + 1) ^ (2 * n) = 0 := by
      rcases mul_eq_zero.mp hev.symm with hpow | hsum
      · exact absurd hpow (pow_ne_zero _ (by norm_num))
      · exact hsum
    dsimp only [a]; rw [hvan]; ring
  have ha_ge3 (k : ℕ) :
      a (k + 3) = iteratedDeriv (2 * (k + 3)) (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) Real.pi /
        ((2 * (k + 3))! : ℝ) * s ^ (2 * (k + 3)) := by
    have hev := amp7_iteratedDeriv_even_at_pi (x := 1) (y := 2 * m) (z := 2 * m + 1)
      one_pos (by omega) (by omega) ⟨0, rfl⟩ ⟨m, by ring⟩ ⟨m, rfl⟩ (n := k + 3) (by omega)
    push_cast at hev
    dsimp only [a]
    rw [hev]; ring
  have hsum7 : HasSum (fun k ↦ a (k + 7))
      ((amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - c0) - ∑ i ∈ Finset.range 7, a i) :=
    (hasSum_nat_add_iff (f := a) 7).mpr
      (by simpa only [sub_add_cancel] using hsum_a)
  have hprefix : ∑ i ∈ Finset.range 7, a i = -c0 + noESEB m t := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [ha0, ha12 1 (Or.inl rfl), ha12 2 (Or.inr rfl), ha_ge3 0, ha_ge3 1, ha_ge3 2, ha_ge3 3]
    rw [noESEB_def, noESER_def]
    have hs6 : s ^ 6 = (t - Real.pi) ^ 6 := by dsimp only [s]; ring
    have hs8 : s ^ 8 = (t - Real.pi) ^ 6 * (t - Real.pi) ^ 2 := by dsimp only [s]; ring
    have hs10 : s ^ 10 = (t - Real.pi) ^ 6 * ((t - Real.pi) ^ 2) ^ 2 := by dsimp only [s]; ring
    have hs12 : s ^ 12 = (t - Real.pi) ^ 6 * ((t - Real.pi) ^ 2) ^ 3 := by dsimp only [s]; ring
    norm_num at *
    rw [hs6, hs8, hs10, hs12]; ring
  have hsum_tail :
      HasSum (fun k ↦ a (k + 7)) (amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - noESEB m t) := by
    rw [hprefix, show amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - c0 - (-c0 + noESEB m t) =
      amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - noESEB m t by ring] at hsum7
    exact hsum7
  have hpair (j : ℕ) : 0 ≤ a (2 * j + 7) + a (2 * j + 8) := by
    set k := 2 * j + 4
    have hk4 : 4 ≤ k := by omega
    rw [show 2 * j + 7 = k + 3 by omega, show 2 * j + 8 = k + 1 + 3 by omega,
      ha_ge3 k, ha_ge3 (k + 1), amp7_noESE_deriv_even_eq hm k,
      amp7_noESE_deriv_even_eq hm (k + 1)]
    have hev_k : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow ⟨j + 2, by dsimp [k]; ring⟩
    have hodd_k : (-1 : ℝ) ^ (k + 1) = -1 := Odd.neg_one_pow ⟨j + 2, by dsimp [k]; ring⟩
    rw [hev_k, hodd_k, one_mul, neg_one_mul]
    let P : ℝ := (2 * (m : ℝ) - 1) * (2 * (m : ℝ) + 1) ^ 2 * (4 * (m : ℝ) + 1) / 4
    let v : ℝ := (2 * (m : ℝ)) ^ 2
    let w : ℝ := (2 * (m : ℝ) + 1) ^ 2
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hschur_le : schur3 (k + 1) 1 v w ≤ 3 * w * schur3 k 1 v w :=
      schur3_succ_le k zero_le_one (by positivity) (by positivity)
        (by dsimp only [w]; nlinarith) (by dsimp only [v, w]; nlinarith)
    have hsw : s ^ 2 * w ≤ 4 * Real.pi ^ 2 := by
      have hsq : s ^ 2 ≤ (2 * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ hs_pos.le hs_le 2
      have hw_eq : (2 * Real.pi / (2 * (m : ℝ) + 1)) ^ 2 * w = 4 * Real.pi ^ 2 := by
        dsimp only [w]
        rw [div_pow, mul_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (by linarith))]; ring
      nlinarith [show 0 ≤ w by dsimp only [w]; positivity]
    have hpi4 : 4 * Real.pi ^ 2 < 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hprod_ge : (240 : ℝ) ≤ (2 * (k : ℝ) + 7) * (2 * (k : ℝ) + 8) := by
      have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk4
      nlinarith
    have hschur_pos : 0 ≤ schur3 k 1 v w :=
      schur3_nonneg k zero_le_one (by positivity) (by positivity)
    have hnum_nonneg : 0 ≤ (2 * (k : ℝ) + 7) * (2 * (k : ℝ) + 8) * schur3 k 1 v w -
        s ^ 2 * schur3 (k + 1) 1 v w := by
      have h1 : s ^ 2 * schur3 (k + 1) 1 v w ≤ 3 * (s ^ 2 * w) * schur3 k 1 v w := by
        nlinarith [mul_le_mul_of_nonneg_left hschur_le (sq_nonneg s)]
      have h2 : 3 * (s ^ 2 * w) * schur3 k 1 v w ≤ 3 * 64 * schur3 k 1 v w := by
        nlinarith
      nlinarith
    exact noESEB_pair_nonneg k hP hs_pos.le hnum_nonneg
  have hpart (N : ℕ) : 0 ≤ ∑ j ∈ Finset.range (2 * N), a (j + 7) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hp := hpair N
      linarith
  have htend := hsum_tail.tendsto_sum_nat.comp (Filter.tendsto_id.nsmul_atTop (by omega : 0 < 2))
  have htail_nonneg : 0 ≤ amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t - noESEB m t :=
    ge_of_tendsto htend (Filter.Eventually.of_forall hpart)
  linarith

end RegionThree

/-! ### 5. Positivity of `amp7` on `(0, π)` and Main No-ESE Theorems -/

section MainTheorem

/-- Positivity of `amp7 1 (2m) (2m + 1) t` on `(0, π)` for every `m ≥ 1`. -/
theorem amp7_noESE_pos {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < amp7 1 (2 * m : ℝ) (2 * m + 1 : ℝ) t := by
  by_cases hm3 : m ≤ 3
  · have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    exact amp7_noESE_pos_of_le_three hcases ⟨ht0, htpi⟩
  · have hm4 : 4 ≤ m := by omega
    set t₀ := (2 * (m : ℝ) - 1) * Real.pi / (2 * (m : ℝ)) - 1 / Real.sqrt m
    set t₁ := Real.pi - 2 * Real.pi / (2 * (m : ℝ) + 1)
    by_cases h1 : t ≤ t₀
    · rw [amp7_noESE_eq hm t]
      have hfg : noESEG m t < noESEF m t :=
        (noESEG_le m t).trans_lt (noESEF_gt_region1 hm4 ⟨ht0, h1⟩)
      exact div_pos (sub_pos.mpr hfg) (by positivity)
    · by_cases h2 : t ≤ t₁
      · rw [amp7_noESE_eq hm t]
        exact div_pos (sub_pos.mpr (noESEF_gt_noESEG_region2 hm4 ⟨le_of_not_ge h1, h2⟩))
          (by positivity)
      · exact (noESEB_pos hm ⟨le_of_not_ge h2, htpi⟩).trans_le
          (noESEB_le_amp7 hm ⟨le_of_not_ge h2, htpi⟩)

/-- No `7 × 7` real Jacobi matrix realizing PST with symmetric spectrum
`{0, ±1, ±2m, ±(2m + 1)}` (`m ≥ 1`) exhibits early state exclusion. -/
theorem not_hasESE_noESE_family {m : ℕ} (hm : 1 ≤ m) {J : Matrix (Fin 7) (Fin 7) ℝ}
    (hJ : J.IsJacobiMatrix) (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T)
    (hspec : hJ.orderedEigenvalues = symmetricSevenSpectrum 1 (2 * m : ℝ) (2 * m + 1 : ℝ)) :
    ¬ HasESE J := by
  obtain ⟨T, hT, hpstT⟩ := hpst
  have hcent : J.IsCentrosymmetric := ((realizesPST_iff_kay hJ hT).mp hpstT).1
  have hPJ : J.IsPersymmetricJacobiMatrix := ⟨hJ, hcent⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ_eq : J = jacobi7 ((1 : ℕ) : ℝ) ((2 * m : ℕ) : ℝ) ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    exact eq_jacobi7_of_spectrum one_pos (by linarith : (1 : ℝ) < 2 * m) (by linarith) hPJ hspec
  rw [hJ_eq, hasESE_jacobi7_iff (x := 1) (y := 2 * m) (z := 2 * m + 1) one_pos (by omega)
    (by omega) (Nat.gcd_one_left _) ⟨0, rfl⟩ ⟨m, by ring⟩ ⟨m, rfl⟩]
  rintro ⟨τ, ⟨h0, hpi⟩, hzero⟩
  push_cast at hzero
  exact (amp7_noESE_pos hm h0 hpi).ne' hzero

/-- Positive affine rescaling and translation invariance: no `7 × 7` real Jacobi matrix realizing
PST with spectrum `{μ + c λ_k}` (`c > 0`, `λ = symmetricSevenSpectrum 1 (2m) (2m + 1)`) exhibits
early state exclusion. -/
theorem not_hasESE_centered_noESE_family {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (μ : ℝ)
    {J : Matrix (Fin 7) (Fin 7) ℝ} (hJ : J.IsJacobiMatrix)
    (hpst : ∃ T : ℝ, 0 < T ∧ RealizesPST J T)
    (hspec : ∀ k : Fin 7,
      hJ.orderedEigenvalues k = c * symmetricSevenSpectrum 1 (2 * m : ℝ) (2 * m + 1 : ℝ) k + μ) :
    ¬ HasESE J := by
  set J₀ : Matrix (Fin 7) (Fin 7) ℝ := c⁻¹ • J + (-μ / c) • 1
  have hc_ne : c ≠ 0 := hc.ne'
  have hJ₀ : J₀.IsJacobiMatrix := hJ.smul_add_smul_one (inv_pos.mpr hc) (-μ / c)
  have hspec₀ : hJ₀.orderedEigenvalues = symmetricSevenSpectrum 1 (2 * m : ℝ) (2 * m + 1 : ℝ) := by
    ext k
    rw [hJ.orderedEigenvalues_smul_add_smul_one (inv_pos.mpr hc) (-μ / c) k, hspec k]
    field_simp [hc_ne]; ring
  have hJ_eq : J = c • J₀ + μ • 1 := by
    dsimp only [J₀]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul, add_assoc, ← add_smul,
      show c * (-μ / c) + μ = 0 by field_simp [hc_ne]; ring, zero_smul, add_zero]
  have hpst₀ : ∃ T' : ℝ, 0 < T' ∧ RealizesPST J₀ T' := by
    obtain ⟨T, hT, hpstT⟩ := hpst
    rw [hJ_eq, realizesPST_smul_add_smul_one_iff] at hpstT
    exact ⟨c * T, mul_pos hc hT, hpstT⟩
  rw [hJ_eq, hasESE_smul_add_smul_one_iff hc μ]
  exact not_hasESE_noESE_family hm hJ₀ hpst₀ hspec₀

end MainTheorem

end Papers.arxiv_2507_18767
