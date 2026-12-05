module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.Assumptions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential Kernel Functions `phiFn` and Taylor Remainder Bounds

This module defines the exponential kernel family `phiFn γ h k x` (`φ₀`, `φ₁`, `φ₂`),
establishes global nonnegativity, upper bounds, polynomial combination bounds
(`phiFn_sum_prod_abs_le`), semigroup identities, and alternating Taylor remainder estimates up to
order 5 for `φ₀`, `φ₁`, and `φ₂`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».phiFn`: exponential kernel family `φ₀, φ₁, φ₂`.
* `Papers.«arxiv-2508.16485».phiFn_sum_prod_abs_le`: polynomial combination bound.
* `Papers.«arxiv-2508.16485».abs_phiFn_zero_sub_one_le` ..
  `Papers.«arxiv-2508.16485».abs_phiFn_two_sub_quartic_le`: explicit Taylor remainder bounds.

## Source correspondence

* `eq:phi_functions` and `thm:phi_function_bounds` (`eq:phi_functions_bound`) in
  `arXiv:2508.16485v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real

/-- Exponential kernel functions `φ_k(x)` on `[t_n, t_{n+1}]` of step size `h`:
`φ₀(x) = exp(-x γ h)`, `φ₁(x) = (1 - exp(-x γ h)) / γ`,
`φ₂(x) = (exp(-x γ h) + x γ h - 1) / γ²`, and `0` for `k ≥ 3`. -/
noncomputable def phiFn (γ h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then Real.exp (-x * γ * h)
  else if k = 1 then (1 - Real.exp (-x * γ * h)) / γ
  else if k = 2 then (Real.exp (-x * γ * h) + x * γ * h - 1) / γ ^ 2
  else 0

theorem phiFn_def (γ h : ℝ) (k : ℕ) (x : ℝ) :
    phiFn γ h k x =
      if k = 0 then Real.exp (-x * γ * h)
      else if k = 1 then (1 - Real.exp (-x * γ * h)) / γ
      else if k = 2 then (Real.exp (-x * γ * h) + x * γ * h - 1) / γ ^ 2
      else 0 := by
  rw [phiFn]

@[simp]
theorem phiFn_zero (γ h x : ℝ) : phiFn γ h 0 x = Real.exp (-x * γ * h) := by
  rw [phiFn_def]; simp

@[simp]
theorem phiFn_one (γ h x : ℝ) : phiFn γ h 1 x = (1 - Real.exp (-x * γ * h)) / γ := by
  rw [phiFn_def]; simp

@[simp]
theorem phiFn_two (γ h x : ℝ) :
    phiFn γ h 2 x = (Real.exp (-x * γ * h) + x * γ * h - 1) / γ ^ 2 := by
  rw [phiFn_def]; simp

/-- Elementary exponential Taylor bounds on `[0, ∞)`: `0 ≤ 1 - e^{-t} ≤ t`. -/
theorem one_sub_exp_neg_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)), ?_⟩
  linarith [Real.one_sub_le_exp_neg t]

/-- First-order Taylor remainder bound for `e^{-t}` on `[0, ∞)`:
`0 ≤ e^{-t} - (1 - t) ≤ t ^ 2 / 2`. -/
theorem exp_neg_sub_linear_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (-t) - (1 - t) ∧ Real.exp (-t) - (1 - t) ≤ t ^ 2 / 2 := by
  have hint : Real.exp (-t) - (1 - t) = ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ r + Real.exp (-r) - 1) (1 - Real.exp (-s)) s := by
      intro s _
      simpa [sub_eq_add_neg] using
        ((hasDerivAt_id s).add ((hasDerivAt_neg s).exp)).sub_const (1 : ℝ)
    have hcont : IntervalIntegrable (fun s : ℝ ↦ 1 - Real.exp (-s)) volume 0 t :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont
    linarith [show (0 : ℝ) + Real.exp (-0) - 1 = 0 by simp,
      show t + Real.exp (-t) - 1 = Real.exp (-t) - (1 - t) by ring]
  rw [hint]
  refine ⟨intervalIntegral.integral_nonneg ht fun s hs ↦ (one_sub_exp_neg_bounds hs.1).1, ?_⟩
  have hle : ∫ s in (0 : ℝ)..t, (1 - Real.exp (-s)) ≤ ∫ s in (0 : ℝ)..t, s :=
    intervalIntegral.integral_mono_on ht
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t)
      (continuous_id.intervalIntegrable 0 t) fun s hs ↦ (one_sub_exp_neg_bounds hs.1).2
  have hs_int : ∫ s in (0 : ℝ)..t, s = t ^ 2 / 2 := by
    simp
  linarith

/-- Second-order Taylor remainder bound for `e^{-t}` on `[0, ∞)`:
`0 ≤ (1 - t + t ^ 2 / 2) - e^{-t} ≤ t ^ 3 / 6`. -/
theorem quadratic_sub_exp_neg_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) ∧
      (1 - t + t ^ 2 / 2) - Real.exp (-t) ≤ t ^ 3 / 6 := by
  have hint : (1 - t + t ^ 2 / 2) - Real.exp (-t) =
      ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s)) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ 1 - r + r ^ 2 / 2 - Real.exp (-r))
          (Real.exp (-s) - (1 - s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r + r ^ 2 / 2) (-1 + s) s := by
        have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)
        convert h using 1
        · ext r; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
        · ring
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      convert hd1.sub hd2 using 1
      ring
    have hcont : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s) - (1 - s)) volume 0 t :=
      ((Real.continuous_exp.comp continuous_neg).sub
        (continuous_const.sub continuous_id)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont
    simpa using hftc.symm
  rw [hint]
  refine ⟨intervalIntegral.integral_nonneg ht fun s hs ↦
    (exp_neg_sub_linear_bounds hs.1).1, ?_⟩
  have hle : ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s)) ≤ ∫ s in (0 : ℝ)..t, s ^ 2 / 2 :=
    intervalIntegral.integral_mono_on ht
      (((Real.continuous_exp.comp continuous_neg).sub
        (continuous_const.sub continuous_id)).intervalIntegrable 0 t)
      (((continuous_pow 2).div_const 2).intervalIntegrable 0 t)
      fun s hs ↦ (exp_neg_sub_linear_bounds hs.1).2
  have hs_int : ∫ s in (0 : ℝ)..t, s ^ 2 / 2 = t ^ 3 / 6 := by
    rw [intervalIntegral.integral_div, integral_pow]
    ring
  linarith

/-- Third-order Taylor remainder bound for `e^{-t}` on `[0, ∞)`:
`0 ≤ e^{-t} - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ≤ t ^ 4 / 24`. -/
theorem exp_neg_sub_cubic_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ∧
      Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ≤ t ^ 4 / 24 := by
  have hint : Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) =
      ∫ s in (0 : ℝ)..t, ((1 - s + s ^ 2 / 2) - Real.exp (-s)) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6))
          ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      have hd2 : HasDerivAt (fun r : ℝ ↦ 1 - r + r ^ 2 / 2 - r ^ 3 / 6)
          (-1 + s - s ^ 2 / 2) s := by
        have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)
        convert h using 1
        · ext r; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
        · ring
      convert hd1.sub hd2 using 1
      ring
    have hcont : IntervalIntegrable
        (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)) volume 0 t :=
      (((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont
    simpa using hftc.symm
  rw [hint]
  refine ⟨intervalIntegral.integral_nonneg ht fun s hs ↦
    (quadratic_sub_exp_neg_bounds hs.1).1, ?_⟩
  have hle : ∫ s in (0 : ℝ)..t, ((1 - s + s ^ 2 / 2) - Real.exp (-s)) ≤
      ∫ s in (0 : ℝ)..t, s ^ 3 / 6 :=
    intervalIntegral.integral_mono_on ht
      ((((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t)
      (((continuous_pow 3).div_const 6).intervalIntegrable 0 t)
      fun s hs ↦ (quadratic_sub_exp_neg_bounds hs.1).2
  have hs_int : ∫ s in (0 : ℝ)..t, s ^ 3 / 6 = t ^ 4 / 24 := by
    rw [intervalIntegral.integral_div, integral_pow]
    ring
  linarith

/-- Fourth-order Taylor remainder bound for `e^{-t}` on `[0, ∞)`:
`0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - e^{-t} ≤ t ^ 5 / 120`. -/
theorem quartic_sub_exp_neg_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) ∧
      (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) ≤ t ^ 5 / 120 := by
  have hint : (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) =
      ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24 - Real.exp (-r))
          (Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) s := by
      intro s _
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 - r + r ^ 2 / 2 - r ^ 3 / 6 + r ^ 4 / 24)
          (-1 + s - s ^ 2 / 2 + s ^ 3 / 6) s := by
        have h := ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 4 s).div_const 24)
        convert h using 1
        · ext r; simp only [Pi.sub_apply, Pi.add_apply, id_eq]
        · ring
      have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      convert hd1.sub hd2 using 1
      ring
    have hcont : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) volume 0 t :=
      ((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add
          ((continuous_pow 2).div_const 2)).sub
          ((continuous_pow 3).div_const 6))).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont
    simpa using hftc.symm
  rw [hint]
  refine ⟨intervalIntegral.integral_nonneg ht fun s hs ↦
    (exp_neg_sub_cubic_bounds hs.1).1, ?_⟩
  have hle : ∫ s in (0 : ℝ)..t, (Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) ≤
      ∫ s in (0 : ℝ)..t, s ^ 4 / 24 :=
    intervalIntegral.integral_mono_on ht
      (((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add
          ((continuous_pow 2).div_const 2)).sub
          ((continuous_pow 3).div_const 6))).intervalIntegrable 0 t)
      (((continuous_pow 4).div_const 24).intervalIntegrable 0 t)
      fun s hs ↦ (exp_neg_sub_cubic_bounds hs.1).2
  have hs_int : ∫ s in (0 : ℝ)..t, s ^ 4 / 24 = t ^ 5 / 120 := by
    rw [intervalIntegral.integral_div, integral_pow]
    ring
  linarith

/-- Nonnegativity `0 ≤ phiFn γ h k x` for `0 < γ`, `0 ≤ h`, `0 ≤ x`. -/
theorem phiFn_nonneg {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ phiFn γ h k x := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · rw [show -x * γ * h = -(x * γ * h) by ring]
    exact div_nonneg (one_sub_exp_neg_bounds ht).1 hγ.le
  · rw [show -x * γ * h = -(x * γ * h) by ring]
    have h1 := (exp_neg_sub_linear_bounds ht).1
    exact div_nonneg (by linarith) (sq_nonneg _)
  · exact le_rfl

/-- Elementary bounds `|φ₀(x)| ≤ 1`, `|φ₁(x)| ≤ x * h`, `|φ₂(x)| ≤ (1 / 2) * x ^ 2 * h ^ 2`. -/
theorem abs_phiFn_zero_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 0 x| ≤ 1 := by
  rw [phiFn_zero, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hx hγ.le])

theorem abs_phiFn_one_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 1 x| ≤ x * h := by
  have hnn := phiFn_nonneg hγ hh hx 1
  rw [phiFn_one] at hnn ⊢
  rw [abs_of_nonneg hnn, div_le_iff₀ hγ]
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  have hbound := (one_sub_exp_neg_bounds ht).2
  rw [show -x * γ * h = -(x * γ * h) by ring]
  linarith

theorem abs_phiFn_two_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 2 x| ≤ (1 / 2) * x ^ 2 * h ^ 2 := by
  have hnn := phiFn_nonneg hγ hh hx 2
  rw [phiFn_two] at hnn ⊢
  rw [abs_of_nonneg hnn, div_le_iff₀ (sq_pos_of_pos hγ)]
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  have hbound := (exp_neg_sub_linear_bounds ht).2
  have hsq : (x * γ * h) ^ 2 / 2 = (1 / 2) * x ^ 2 * h ^ 2 * γ ^ 2 := by ring
  rw [show -x * γ * h = -(x * γ * h) by ring]
  nlinarith

/-- Unified bound `|phiFn γ h k x| ≤ h ^ k * (if k = 2 then 1 / 2 else 1) * x ^ k` for `k ≤ 2`. -/
theorem abs_phiFn_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ 2) :
    |phiFn γ h k x| ≤ h ^ k * (if k = 2 then (1 / 2 : ℝ) else 1) * x ^ k := by
  interval_cases k
  · simpa using abs_phiFn_zero_le hγ hh hx
  · simpa [mul_comm] using abs_phiFn_one_le hγ hh hx
  · simpa [mul_comm, mul_assoc, mul_left_comm] using abs_phiFn_two_le hγ hh hx

/-- Polynomial combination bound for products of `phiFn` (`thm:phi_function_bounds`). -/
theorem phiFn_sum_prod_abs_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) {n m : ℕ}
    (a : Fin m → ℕ) (ha : ∀ j, a j ≤ 2) (b : Fin n → Fin m → ℝ) (hb : ∀ i j, 0 ≤ b i j) :
    |∑ i : Fin n, ∏ j : Fin m, phiFn γ h (a j) (b i j)| ≤
      h ^ (∑ j : Fin m, a j) * (2 : ℝ) ^ (-(∑ j : Fin m, if a j = 2 then (1 : ℝ) else 0)) *
        ∑ i : Fin n, ∏ j : Fin m, (b i j) ^ (a j) := by
  have htri : |∑ i : Fin n, ∏ j : Fin m, phiFn γ h (a j) (b i j)| ≤
      ∑ i : Fin n, ∏ j : Fin m, |phiFn γ h (a j) (b i j)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.abs_prod _ _
  have hprod : ∀ i : Fin n, ∏ j : Fin m, |phiFn γ h (a j) (b i j)| ≤
      h ^ (∑ j : Fin m, a j) * (2 : ℝ) ^ (-(∑ j : Fin m, if a j = 2 then (1 : ℝ) else 0)) *
        ∏ j : Fin m, (b i j) ^ (a j) := by
    intro i
    have hp1 : ∏ j : Fin m, |phiFn γ h (a j) (b i j)| ≤
        ∏ j : Fin m, (h ^ (a j) * (if a j = 2 then (1 / 2 : ℝ) else 1) * (b i j) ^ (a j)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _)
        (fun j _ ↦ abs_phiFn_le hγ hh (hb i j) (ha j))
    refine hp1.trans_eq ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Real.rpow_neg (by norm_num), Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> norm_num
  refine htri.trans ?_
  calc ∑ i : Fin n, ∏ j : Fin m, |phiFn γ h (a j) (b i j)|
      ≤ ∑ i : Fin n,
          (h ^ (∑ j : Fin m, a j) * (2 : ℝ) ^ (-(∑ j : Fin m, if a j = 2 then (1 : ℝ) else 0)) *
            ∏ j : Fin m, (b i j) ^ (a j)) := Finset.sum_le_sum fun i _ ↦ hprod i
    _ = _ := by rw [← Finset.mul_sum]

/-- Semigroup identities for `phiFn` across `λ₊ + λ₋ = 1`. -/
theorem phiFn_zero_lambda_mul (γ h : ℝ) :
    phiFn γ h 0 lambdaPlus * phiFn γ h 0 lambdaMinus = phiFn γ h 0 1 := by
  simp only [phiFn_zero, ← Real.exp_add]
  congr 1
  linear_combination -γ * h * lambdaPlus_add_lambdaMinus

theorem phiFn_one_lambda_identity (γ h : ℝ) :
    phiFn γ h 1 lambdaPlus + phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus = phiFn γ h 1 1 := by
  simp only [phiFn_zero, phiFn_one]
  by_cases hγ : γ = 0
  · subst hγ; simp
  have hexp : Real.exp (-lambdaPlus * γ * h) * Real.exp (-lambdaMinus * γ * h) =
      Real.exp (-1 * γ * h) := by
    rw [← Real.exp_add]
    congr 1
    linear_combination -γ * h * lambdaPlus_add_lambdaMinus
  have hid : ((1 - Real.exp (-lambdaPlus * γ * h)) / γ +
      Real.exp (-lambdaPlus * γ * h) * ((1 - Real.exp (-lambdaMinus * γ * h)) / γ)) =
      (1 - Real.exp (-lambdaPlus * γ * h) * Real.exp (-lambdaMinus * γ * h)) / γ := by
    field_simp
    ring
  rw [hid, hexp]

/-- Explicit Taylor remainder bounds for `phiFn γ h 0`, `phiFn γ h 1`, and `phiFn γ h 2`. -/
theorem abs_phiFn_zero_sub_one_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 0 x - 1| ≤ x * γ * h := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_zero, show -x * γ * h = -(x * γ * h) by ring, abs_sub_comm,
    abs_of_nonneg (one_sub_exp_neg_bounds ht).1]
  exact (one_sub_exp_neg_bounds ht).2

theorem abs_phiFn_zero_sub_linear_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 0 x - (1 - x * γ * h)| ≤ (1 / 2) * (x * γ * h) ^ 2 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_zero, show -x * γ * h = -(x * γ * h) by ring,
    abs_of_nonneg (exp_neg_sub_linear_bounds ht).1]
  linarith [(exp_neg_sub_linear_bounds ht).2]

theorem abs_phiFn_zero_sub_quad_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 0 x - (1 - x * γ * h + (x * γ * h) ^ 2 / 2)| ≤ (1 / 6) * (x * γ * h) ^ 3 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_zero, show -x * γ * h = -(x * γ * h) by ring, abs_sub_comm,
    abs_of_nonneg (quadratic_sub_exp_neg_bounds ht).1]
  linarith [(quadratic_sub_exp_neg_bounds ht).2]

theorem abs_phiFn_zero_sub_cubic_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 0 x - (1 - x * γ * h + (x * γ * h) ^ 2 / 2 - (x * γ * h) ^ 3 / 6)| ≤
      (1 / 24) * (x * γ * h) ^ 4 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_zero, show -x * γ * h = -(x * γ * h) by ring,
    abs_of_nonneg (exp_neg_sub_cubic_bounds ht).1]
  linarith [(exp_neg_sub_cubic_bounds ht).2]

theorem abs_phiFn_one_sub_linear_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 1 x - x * h| ≤ (1 / 2) * γ * x ^ 2 * h ^ 2 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_one, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (1 - Real.exp (-(x * γ * h))) / γ - x * h =
      -((Real.exp (-(x * γ * h)) - (1 - x * γ * h)) / γ) := by
    field_simp; ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg (exp_neg_sub_linear_bounds ht).1 hγ.le),
    div_le_iff₀ hγ]
  have hb := (exp_neg_sub_linear_bounds ht).2
  linarith [show (x * γ * h) ^ 2 / 2 = (1 / 2) * γ * x ^ 2 * h ^ 2 * γ by ring]

theorem abs_phiFn_one_sub_quad_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 1 x - (x * h - (1 / 2) * γ * x ^ 2 * h ^ 2)| ≤
      (1 / 6) * γ ^ 2 * x ^ 3 * h ^ 3 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_one, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (1 - Real.exp (-(x * γ * h))) / γ - (x * h - 1 / 2 * γ * x ^ 2 * h ^ 2) =
      ((1 - x * γ * h + (x * γ * h) ^ 2 / 2) - Real.exp (-(x * γ * h))) / γ := by
    field_simp; ring
  rw [hid, abs_of_nonneg (div_nonneg (quadratic_sub_exp_neg_bounds ht).1 hγ.le),
    div_le_iff₀ hγ]
  have hb := (quadratic_sub_exp_neg_bounds ht).2
  linarith [show (x * γ * h) ^ 3 / 6 = (1 / 6) * γ ^ 2 * x ^ 3 * h ^ 3 * γ by ring]

theorem abs_phiFn_one_sub_cubic_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 1 x - (x * h - (1 / 2) * γ * x ^ 2 * h ^ 2 + (1 / 6) * γ ^ 2 * x ^ 3 * h ^ 3)| ≤
      (1 / 24) * γ ^ 3 * x ^ 4 * h ^ 4 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_one, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (1 - Real.exp (-(x * γ * h))) / γ -
      (x * h - 1 / 2 * γ * x ^ 2 * h ^ 2 + 1 / 6 * γ ^ 2 * x ^ 3 * h ^ 3) =
      -((Real.exp (-(x * γ * h)) -
        (1 - x * γ * h + (x * γ * h) ^ 2 / 2 - (x * γ * h) ^ 3 / 6)) / γ) := by
    field_simp; ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg (exp_neg_sub_cubic_bounds ht).1 hγ.le),
    div_le_iff₀ hγ]
  have hb := (exp_neg_sub_cubic_bounds ht).2
  linarith [show (x * γ * h) ^ 4 / 24 = (1 / 24) * γ ^ 3 * x ^ 4 * h ^ 4 * γ by ring]

theorem abs_phiFn_one_sub_quartic_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 1 x - (x * h - (1 / 2) * γ * x ^ 2 * h ^ 2 +
        (1 / 6) * γ ^ 2 * x ^ 3 * h ^ 3 - (1 / 24) * γ ^ 3 * x ^ 4 * h ^ 4)| ≤
      (1 / 120) * γ ^ 4 * x ^ 5 * h ^ 5 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_one, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (1 - Real.exp (-(x * γ * h))) / γ -
      (x * h - 1 / 2 * γ * x ^ 2 * h ^ 2 + 1 / 6 * γ ^ 2 * x ^ 3 * h ^ 3 -
        1 / 24 * γ ^ 3 * x ^ 4 * h ^ 4) =
      ((1 - x * γ * h + (x * γ * h) ^ 2 / 2 - (x * γ * h) ^ 3 / 6 + (x * γ * h) ^ 4 / 24) -
        Real.exp (-(x * γ * h))) / γ := by
    field_simp; ring
  rw [hid, abs_of_nonneg (div_nonneg (quartic_sub_exp_neg_bounds ht).1 hγ.le),
    div_le_iff₀ hγ]
  have hb := (quartic_sub_exp_neg_bounds ht).2
  linarith [show (x * γ * h) ^ 5 / 120 = (1 / 120) * γ ^ 4 * x ^ 5 * h ^ 5 * γ by ring]

theorem abs_phiFn_two_sub_quad_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 2 x - (1 / 2) * x ^ 2 * h ^ 2| ≤ (1 / 6) * γ * x ^ 3 * h ^ 3 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_two, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (Real.exp (-(x * γ * h)) + x * γ * h - 1) / γ ^ 2 - 1 / 2 * x ^ 2 * h ^ 2 =
      -(((1 - x * γ * h + (x * γ * h) ^ 2 / 2) - Real.exp (-(x * γ * h))) / γ ^ 2) := by
    field_simp; ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg (quadratic_sub_exp_neg_bounds ht).1 (sq_nonneg _)),
    div_le_iff₀ (sq_pos_of_pos hγ)]
  have hb := (quadratic_sub_exp_neg_bounds ht).2
  linarith [show (x * γ * h) ^ 3 / 6 = (1 / 6) * γ * x ^ 3 * h ^ 3 * γ ^ 2 by ring]

theorem abs_phiFn_two_sub_cubic_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 2 x - ((1 / 2) * x ^ 2 * h ^ 2 - (1 / 6) * γ * x ^ 3 * h ^ 3)| ≤
      (1 / 24) * γ ^ 2 * x ^ 4 * h ^ 4 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_two, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (Real.exp (-(x * γ * h)) + x * γ * h - 1) / γ ^ 2 -
      (1 / 2 * x ^ 2 * h ^ 2 - 1 / 6 * γ * x ^ 3 * h ^ 3) =
      (Real.exp (-(x * γ * h)) -
        (1 - x * γ * h + (x * γ * h) ^ 2 / 2 - (x * γ * h) ^ 3 / 6)) / γ ^ 2 := by
    field_simp; ring
  rw [hid, abs_of_nonneg (div_nonneg (exp_neg_sub_cubic_bounds ht).1 (sq_nonneg _)),
    div_le_iff₀ (sq_pos_of_pos hγ)]
  have hb := (exp_neg_sub_cubic_bounds ht).2
  linarith [show (x * γ * h) ^ 4 / 24 = (1 / 24) * γ ^ 2 * x ^ 4 * h ^ 4 * γ ^ 2 by ring]

theorem abs_phiFn_two_sub_quartic_le {γ h x : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) (hx : 0 ≤ x) :
    |phiFn γ h 2 x - ((1 / 2) * x ^ 2 * h ^ 2 - (1 / 6) * γ * x ^ 3 * h ^ 3 +
        (1 / 24) * γ ^ 2 * x ^ 4 * h ^ 4)| ≤
      (1 / 120) * γ ^ 3 * x ^ 5 * h ^ 5 := by
  have ht : 0 ≤ x * γ * h := mul_nonneg (mul_nonneg hx hγ.le) hh
  rw [phiFn_two, show -x * γ * h = -(x * γ * h) by ring]
  have hid : (Real.exp (-(x * γ * h)) + x * γ * h - 1) / γ ^ 2 -
      (1 / 2 * x ^ 2 * h ^ 2 - 1 / 6 * γ * x ^ 3 * h ^ 3 + 1 / 24 * γ ^ 2 * x ^ 4 * h ^ 4) =
      -(((1 - x * γ * h + (x * γ * h) ^ 2 / 2 - (x * γ * h) ^ 3 / 6 + (x * γ * h) ^ 4 / 24) -
        Real.exp (-(x * γ * h))) / γ ^ 2) := by
    field_simp; ring
  rw [hid, abs_neg, abs_of_nonneg (div_nonneg (quartic_sub_exp_neg_bounds ht).1 (sq_nonneg _)),
    div_le_iff₀ (sq_pos_of_pos hγ)]
  have hb := (quartic_sub_exp_neg_bounds ht).2
  linarith [show (x * γ * h) ^ 5 / 120 = (1 / 120) * γ ^ 3 * x ^ 5 * h ^ 5 * γ ^ 2 by ring]

end Papers.arxiv_2508_16485

end
