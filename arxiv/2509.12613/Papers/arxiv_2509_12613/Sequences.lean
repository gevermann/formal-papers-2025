module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Step-Size Sequence Bounds and Sample-Size Schedule Integrals

Preliminary sequence inequalities, capped step-size ratio bounds, telescoping inverse-square
identities, and integral upper estimates for polynomial and logarithmic sample-size schedules.

## Main declarations

- `rpow_three_halves_eq_mul_sqrt`, `sum_invSqrt_ge`, `sum_invSqrt_sq_le`, `sum_sqrt_ge`,
  `lem_seq`: summation bounds for the diminishing step size `α_k = αbar / √(k + 1)`.
- `cappedStep`, `cappedStep_pos`, `cappedStep_antitone`, `cappedStep_eq_uncapped`,
  `sum_cappedStep_ge`, `sum_cappedStep_sq_le`, `cappedStep_max_div_sum_le`,
  `inv_cappedStep_max_eq`, `inv_cappedStep_sum_ge`, `inv_cappedStep_max_div_sum_le`,
  `inv_cappedStep_max_div_sum_le_div`: bounds for the capped step size
  `min (αbar / √(k + 1)) c` and its reciprocal weights.
- `sum_inv_sq_sub_eq`, `inv_sq_sub_nonneg_of_antitone`, `sum_inv_sq_sub_mul_le`: telescoping
  inverse-square step-size bounds for antitone positive step sizes.
- `sum_sqrt_one_sub_pow_ceil_rpow_le`: Gamma-integral bound for the schedule `N_t = ⌈t^(1/r)⌉`.
- `sum_sqrt_one_sub_pow_ceil_log_le_integral`, `sum_sqrt_one_sub_pow_ceil_log_le`: integral and
  piecewise closed-form bounds for the logarithmic schedule `N_k = ⌈log_m(k + 1)⌉`.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 2: `sum_invSqrt_ge`, `sum_invSqrt_sq_le`, `sum_sqrt_ge`, `lem_seq`.
- Section 5 (`\label{lem_inf_gap_bd}`(ii)): `sum_sqrt_one_sub_pow_ceil_rpow_le`.
- Section 5: `cappedStep`, `sum_cappedStep_ge`, `sum_cappedStep_sq_le`,
  `cappedStep_max_div_sum_le`, `inv_cappedStep_max_eq`, `inv_cappedStep_sum_ge`,
  `inv_cappedStep_max_div_sum_le`, `sum_inv_sq_sub_eq`.
- Section 6 (`\label{thm_Popov}`, logarithmic infeasibility remark):
  `invSqrt_max_div_sum_inv_le`, `sum_sqrt_one_sub_pow_ceil_log_le`.
-/

public section

open scoped BigOperators
open Real Set Finset MeasureTheory

namespace Papers.arxiv_2509_12613

noncomputable section

section DiminishingSequence

/-- Identity `x ^ (3 / 2) = x * √x` for nonnegative real `x`. -/
theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · have h32 : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
    rw [h32, Real.rpow_add hx_pos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Lower bound `αbar * √T / √2 ≤ ∑ k ∈ Icc 1 T, αbar / √(k + 1)` for `αbar > 0` and `1 ≤ T`. -/
theorem sum_invSqrt_ge {αbar : ℝ} (hα : 0 < αbar) {T : ℕ} (hT : 1 ≤ T) :
    αbar * Real.sqrt T / Real.sqrt 2 ≤
      ∑ k ∈ Finset.Icc 1 T, αbar / Real.sqrt ((k : ℝ) + 1) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hterm : ∀ k ∈ Finset.Icc 1 T,
      αbar / Real.sqrt ((T : ℝ) + 1) ≤ αbar / Real.sqrt ((k : ℝ) + 1) := by
    intro k hk
    have hkT : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((T : ℝ) + 1) := by
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.succ_le_succ hkT
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    exact div_le_div_of_nonneg_left hα.le hsqrt_pos hsqrt_le
  have hsum : (T : ℝ) * (αbar / Real.sqrt ((T : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc 1 T, αbar / Real.sqrt ((k : ℝ) + 1) := by
    calc
      (T : ℝ) * (αbar / Real.sqrt ((T : ℝ) + 1))
          = ∑ _k ∈ Finset.Icc 1 T, αbar / Real.sqrt ((T : ℝ) + 1) := by
              rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 T, αbar / Real.sqrt ((k : ℝ) + 1) := Finset.sum_le_sum hterm
  have hle2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hsqrt_T1 : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt T := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hle2
  have hsqrt_T1_pos : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_2T_pos : 0 < Real.sqrt 2 * Real.sqrt T :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hT_pos)
  have hfrac : αbar / (Real.sqrt 2 * Real.sqrt T) ≤ αbar / Real.sqrt ((T : ℝ) + 1) :=
    div_le_div_of_nonneg_left hα.le hsqrt_T1_pos hsqrt_T1
  have hmul : (T : ℝ) * (αbar / (Real.sqrt 2 * Real.sqrt T)) ≤
      (T : ℝ) * (αbar / Real.sqrt ((T : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hfrac hT_pos.le
  have heq : (T : ℝ) * (αbar / (Real.sqrt 2 * Real.sqrt T)) =
      αbar * Real.sqrt T / Real.sqrt 2 := by
    have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc
      (T : ℝ) * (αbar / (Real.sqrt 2 * Real.sqrt T))
          = (Real.sqrt T * Real.sqrt T) * (αbar / (Real.sqrt 2 * Real.sqrt T)) := by rw [hsq]
      _ = αbar * Real.sqrt T / Real.sqrt 2 := by field_simp [hne, hne2]
  exact le_trans (heq ▸ hmul) hsum

/-- Upper bound `∑ k ∈ Icc 1 T, (αbar / √(k + 1)) ^ 2 ≤ αbar ^ 2 * log (T + 1)`. -/
theorem sum_invSqrt_sq_le (αbar : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
      αbar ^ 2 * Real.log ((T : ℝ) + 1) := by
  have hstep : ∀ k ∈ Finset.Icc 1 T,
      (αbar / Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
        αbar ^ 2 * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hsq : (αbar / Real.sqrt ((k : ℝ) + 1)) ^ 2 = αbar ^ 2 * (1 / ((k : ℝ) + 1)) := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    have hlog := Real.one_sub_inv_le_log_of_pos (x := ((k : ℝ) + 1) / (k : ℝ)) (by positivity)
    have hlhs : 1 - (((k : ℝ) + 1) / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne, hk1_ne]
      ring
    have hrhs : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
      Real.log_div (by positivity) hk_pos.ne'
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (hlhs ▸ hrhs ▸ hlog) (sq_nonneg αbar)
  have htele : ∑ k ∈ Finset.Icc 1 T, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) =
      Real.log ((T : ℝ) + 1) := by
    have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hm1, hmT⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨i, hiT, rfl⟩
        omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_succ]
    have hsub := Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((i : ℝ) + 1)) T
    have hmatch : (∑ x ∈ Finset.range T, (Real.log ((x : ℝ) + 1 + 1) - Real.log ((x : ℝ) + 1))) =
        ∑ x ∈ Finset.range T, (Real.log (((x + 1 : ℕ) : ℝ) + 1) - Real.log ((x : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast
      ring_nf
    rw [hmatch, hsub]
    simp
  calc
    ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1)) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 T, αbar ^ 2 * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) :=
          Finset.sum_le_sum hstep
    _ = αbar ^ 2 * ∑ k ∈ Finset.Icc 1 T, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
          rw [← Finset.mul_sum]
    _ = αbar ^ 2 * Real.log ((T : ℝ) + 1) := by rw [htele]

private lemma sqrt_succ_sum_ge (T : ℕ) :
    (2 / 3 : ℝ) * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1) - 2 * Real.sqrt 2) ≤
      ∑ k ∈ Finset.Icc 1 T, Real.sqrt ((k : ℝ) + 1) := by
  induction T with
  | zero =>
      simp only [CharP.cast_eq_zero, zero_add, Real.sqrt_one, mul_one,
        Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty]
      have h1 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
      let x : ℝ := Real.sqrt ((k : ℝ) + 1)
      let y : ℝ := Real.sqrt ((k : ℝ) + 2)
      have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
      have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
      have hx2 : x ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hy2 : y ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
      have hyx_diff : y ^ 2 - x ^ 2 = 1 := by linarith
      have hamgm : 0 ≤ (y - x) ^ 2 * (y + 2 * x) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hcube : 3 * x ^ 2 * y ≤ y ^ 3 + 2 * x ^ 3 := by
        have hid : y ^ 3 + 2 * x ^ 3 - 3 * x ^ 2 * y = (y - x) ^ 2 * (y + 2 * x) := by ring
        linarith
      have hstep : 2 * (y ^ 3 - x ^ 3) ≤ 3 * y := by
        have hid : 3 * y = 3 * y * (y ^ 2 - x ^ 2) := by rw [hyx_diff, mul_one]
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hx3 : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = x ^ 3 := by
        calc
          ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = x ^ 2 * x := by rw [hx2]
          _ = x ^ 3 := by ring
      have hy3 : ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = y ^ 3 := by
        calc
          ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = y ^ 2 * y := by rw [hy2]
          _ = y ^ 3 := by ring
      change _ ≤ ∑ j ∈ Finset.Icc 1 k, Real.sqrt ((j : ℝ) + 1) + y
      linarith

private lemma three_halves_coeff_ineq {T : ℕ} (hT : 2 ≤ T) :
    (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) * Real.sqrt T ≤
      (2 / 3 : ℝ) * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1) - 2 * Real.sqrt 2) := by
  let a : ℝ := (3 / 2 : ℝ) * Real.sqrt (3 / 2) - 1
  suffices h : a * ((T : ℝ) * Real.sqrt T) + 2 * Real.sqrt 2 ≤
      ((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1) by
    have heq : (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) * Real.sqrt T =
        (2 / 3 : ℝ) * (a * ((T : ℝ) * Real.sqrt T)) := by
      dsimp [a]; ring
    linarith
  have ha_nonneg : 0 ≤ a := by
    have hgt : 1 ≤ Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [a]; linarith
  have ha_le_one : a ≤ 1 := by
    have hlt : Real.sqrt (3 / 2) ≤ 4 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp [a]; linarith
  induction T, hT using Nat.le_induction with
  | base =>
      have hmul : Real.sqrt (3 / 2) * Real.sqrt 2 = Real.sqrt 3 := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]
      calc
        a * (2 * Real.sqrt 2) + 2 * Real.sqrt 2
            = 3 * (Real.sqrt (3 / 2) * Real.sqrt 2) := by dsimp [a]; ring
        _ = (2 + 1) * Real.sqrt (2 + 1) := by rw [hmul]; norm_num
        _ ≤ (2 + 1) * Real.sqrt (2 + 1) := le_rfl
  | succ k hk ih =>
      let x : ℝ := Real.sqrt (k : ℝ)
      let y : ℝ := Real.sqrt ((k : ℝ) + 1)
      let z : ℝ := Real.sqrt ((k : ℝ) + 2)
      have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
      have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
      have hz_nonneg : 0 ≤ z := Real.sqrt_nonneg _
      have hx2 : x ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hy2 : y ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hz2 : z ^ 2 = (k : ℝ) + 2 := Real.sq_sqrt (by positivity)
      let u : ℝ := (k : ℝ) + 1
      have hu_ge3 : 3 ≤ u := by dsimp [u]; linarith
      have hu2 : 9 ≤ u ^ 2 := by nlinarith
      have hu3_nonneg : 0 ≤ u ^ 3 - 3 * u := by
        have hfac : u ^ 3 - 3 * u = u * (u ^ 2 - 3) := by ring
        rw [hfac]
        nlinarith
      have hdiff_sq : (u ^ 3 - 3 * u) ^ 2 ≤ (x ^ 3 * z ^ 3) ^ 2 := by
        have hxz2 : x ^ 2 * z ^ 2 = u ^ 2 - 1 := by
          dsimp [u]; rw [hx2, hz2]; ring
        have hxz6 : (x ^ 3 * z ^ 3) ^ 2 = (u ^ 2 - 1) ^ 3 := by
          calc
            (x ^ 3 * z ^ 3) ^ 2 = (x ^ 2 * z ^ 2) ^ 3 := by ring
            _ = (u ^ 2 - 1) ^ 3 := by rw [hxz2]
        rw [hxz6]
        nlinarith [sq_nonneg (u ^ 2 - 1)]
      have hxz3_nonneg : 0 ≤ x ^ 3 * z ^ 3 := by positivity
      have hprod_le : u ^ 3 - 3 * u ≤ x ^ 3 * z ^ 3 := by
        nlinarith [sq_nonneg (x ^ 3 * z ^ 3 - (u ^ 3 - 3 * u))]
      have hsq_le : (2 * y ^ 3) ^ 2 ≤ (x ^ 3 + z ^ 3) ^ 2 := by
        have hy6 : y ^ 6 = u ^ 3 := by
          calc
            y ^ 6 = (y ^ 2) ^ 3 := by ring
            _ = u ^ 3 := by rw [hy2]
        have hx6 : x ^ 6 = (u - 1) ^ 3 := by
          calc
            x ^ 6 = (x ^ 2) ^ 3 := by ring
            _ = (u - 1) ^ 3 := by rw [hx2]; dsimp [u]; ring
        have hz6 : z ^ 6 = (u + 1) ^ 3 := by
          calc
            z ^ 6 = (z ^ 2) ^ 3 := by ring
            _ = (u + 1) ^ 3 := by rw [hz2]; dsimp [u]; ring
        have hpoly : (u - 1) ^ 3 + (u + 1) ^ 3 = 2 * u ^ 3 + 6 * u := by ring
        calc
          (2 * y ^ 3) ^ 2 = 4 * y ^ 6 := by ring
          _ = 4 * u ^ 3 := by rw [hy6]
          _ ≤ (u - 1) ^ 3 + (u + 1) ^ 3 + 2 * (x ^ 3 * z ^ 3) := by linarith
          _ = x ^ 6 + z ^ 6 + 2 * (x ^ 3 * z ^ 3) := by rw [hx6, hz6]
          _ = (x ^ 3 + z ^ 3) ^ 2 := by ring
      have hconv : 2 * y ^ 3 ≤ x ^ 3 + z ^ 3 := by
        have hs1 : 0 ≤ 2 * y ^ 3 := by positivity
        have hs2 : 0 ≤ x ^ 3 + z ^ 3 := by positivity
        nlinarith
      have hmono : x ^ 3 ≤ y ^ 3 := by
        have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
        exact pow_le_pow_left₀ hx_nonneg hxy 3
      have ha_step : a * (y ^ 3 - x ^ 3) ≤ y ^ 3 - x ^ 3 :=
        mul_le_of_le_one_left (sub_nonneg.mpr hmono) ha_le_one
      rw [mul_sub] at ha_step
      have hx_cube : (k : ℝ) * Real.sqrt k = x ^ 3 := by
        calc
          (k : ℝ) * Real.sqrt k = x ^ 2 * x := by rw [hx2]
          _ = x ^ 3 := by ring
      have hy_cube : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = y ^ 3 := by
        calc
          ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = y ^ 2 * y := by rw [hy2]
          _ = y ^ 3 := by ring
      have hz_cube : ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = z ^ 3 := by
        calc
          ((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2) = z ^ 2 * z := by rw [hz2]
          _ = z ^ 3 := by ring
      have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast1, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, hy_cube, hz_cube]
      rw [hx_cube, hy_cube] at ih
      linarith

/-- Reciprocal summation lower bound
`(1 / αbar) * (√(3/2) - 2/3) * T ^ (3/2) ≤ ∑ k ∈ Icc 1 T, (αbar / √(k + 1))⁻¹` for `T ≥ 2`. -/
theorem sum_sqrt_ge {αbar : ℝ} (hα : 0 < αbar) {T : ℕ} (hT : 2 ≤ T) :
    (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
      ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹ := by
  have hsum : ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹ =
      (1 / αbar) * ∑ k ∈ Finset.Icc 1 T, Real.sqrt ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_div, one_div, div_eq_inv_mul]
  rw [hsum, rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg T)]
  have hcomb := le_trans (three_halves_coeff_ineq hT) (sqrt_succ_sum_ge T)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / αbar)
  linarith

/-- **Lemma:** Combined summation bounds for `α_k = αbar / √(k + 1)`
with `αbar > 0`. -/
theorem lem_seq {αbar : ℝ} (hα : 0 < αbar) :
    (∀ {T : ℕ}, 1 ≤ T →
      αbar * Real.sqrt T / Real.sqrt 2 ≤
        ∑ k ∈ Finset.Icc 1 T, αbar / Real.sqrt ((k : ℝ) + 1)) ∧
    (∀ {T : ℕ}, 1 ≤ T →
      ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤
        αbar ^ 2 * Real.log ((T : ℝ) + 1)) ∧
    (∀ {T : ℕ}, 2 ≤ T →
      (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2) ≤
        ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) :=
  ⟨fun hT ↦ sum_invSqrt_ge hα hT, fun {_} _ ↦ sum_invSqrt_sq_le αbar _,
    fun hT ↦ sum_sqrt_ge hα hT⟩

/-- Ratio bound for uncapped `α_k⁻¹` weights:
`max_{1 ≤ k ≤ T} α_k⁻¹ / ∑_{k=1}^T α_k⁻¹ ≤ √3 / (√2 * (√(3/2) - 2/3) * T)` for `2 ≤ T`. -/
theorem invSqrt_max_div_sum_inv_le {αbar : ℝ} (hα : 0 < αbar) {T : ℕ} (hT : 2 ≤ T) :
    (Real.sqrt ((T : ℝ) + 1) / αbar) /
        (∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      Real.sqrt 3 / (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3) * T) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1_le : (T : ℝ) + 1 ≤ (3 / 2 : ℝ) * T := by
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hnum : Real.sqrt ((T : ℝ) + 1) / αbar ≤ Real.sqrt (3 / 2) * Real.sqrt T / αbar := by
    refine div_le_div_of_nonneg_right ?_ hα.le
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hT1_le
  have hcoeff_pos : 0 < Real.sqrt (3 / 2) - 2 / 3 := by
    have hlt : (2 / 3 : ℝ) < Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hden_pos : 0 < (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_pos (mul_pos (one_div_pos.mpr hα) hcoeff_pos) (Real.rpow_pos_of_pos hT_pos _)
  have hden := sum_sqrt_ge hα hT
  have hdiv := div_le_div₀ (by positivity) hnum hden_pos hden
  have hsqrt32 : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num)]
  have hpow : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * Real.sqrt T :=
    rpow_three_halves_eq_mul_sqrt hT_pos.le
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc_ne : Real.sqrt (3 / 2) - 2 / 3 ≠ 0 := hcoeff_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hα_ne : αbar ≠ 0 := hα.ne'
  have heq : (Real.sqrt (3 / 2) * Real.sqrt T / αbar) /
        ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) =
      Real.sqrt 3 / (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3) * T) := by
    rw [hpow, hsqrt32]
    field_simp [hsqrtT_ne, hsqrt2_ne, hc_ne, hT_ne, hα_ne]
  exact hdiv.trans_eq heq

end DiminishingSequence

section CappedStepSize

/-- Capped diminishing step size `min (αbar / √(k + 1)) c`. -/
def cappedStep (αbar c : ℝ) (k : ℕ) : ℝ :=
  min (αbar / Real.sqrt ((k : ℝ) + 1)) c

/-- Definitional unfolding of `cappedStep`. -/
theorem cappedStep_def (αbar c : ℝ) :
    cappedStep αbar c = fun (k : ℕ) ↦ min (αbar / Real.sqrt ((k : ℝ) + 1)) c := by
  unfold cappedStep; rfl

/-- Application formula for `cappedStep`. -/
@[simp, grind =]
theorem cappedStep_apply (αbar c : ℝ) (k : ℕ) :
    cappedStep αbar c k = min (αbar / Real.sqrt ((k : ℝ) + 1)) c := by
  unfold cappedStep; rfl

/-- `cappedStep αbar c k` is positive when `αbar > 0` and `c > 0`. -/
theorem cappedStep_pos {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c) (k : ℕ) :
    0 < cappedStep αbar c k :=
  lt_min (div_pos hα (Real.sqrt_pos.mpr (by positivity))) hc

/-- `cappedStep αbar c k` is nonnegative when `αbar ≥ 0` and `c ≥ 0`. -/
theorem cappedStep_nonneg {αbar c : ℝ} (hα : 0 ≤ αbar) (hc : 0 ≤ c) (k : ℕ) :
    0 ≤ cappedStep αbar c k :=
  le_min (div_nonneg hα (Real.sqrt_nonneg _)) hc

/-- `cappedStep αbar c k ≤ c`. -/
theorem cappedStep_le_cap (αbar c : ℝ) (k : ℕ) :
    cappedStep αbar c k ≤ c :=
  min_le_right _ _

/-- `cappedStep αbar c k ≤ αbar / √(k + 1)`. -/
theorem cappedStep_le_uncapped (αbar c : ℝ) (k : ℕ) :
    cappedStep αbar c k ≤ αbar / Real.sqrt ((k : ℝ) + 1) :=
  min_le_left _ _

/-- `k ↦ cappedStep αbar c k` is antitone when `0 ≤ αbar`. -/
theorem cappedStep_antitone {αbar : ℝ} (hα : 0 ≤ αbar) (c : ℝ) :
    Antitone (cappedStep αbar c) := by
  intro k j hkj
  have hsqrt_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((j : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.succ_le_succ hkj
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  exact min_le_min_right c (div_le_div_of_nonneg_left hα hsqrt_pos hsqrt_le)

/-- When `αbar ≤ c` and `0 ≤ αbar`, `cappedStep αbar c k` equals `αbar / √(k + 1)` for all `k`. -/
theorem cappedStep_eq_uncapped_of_le {αbar c : ℝ} (hα : 0 ≤ αbar) (hle : αbar ≤ c) (k : ℕ) :
    cappedStep αbar c k = αbar / Real.sqrt ((k : ℝ) + 1) := by
  rw [cappedStep_apply, min_eq_left]
  have hge1 : 1 ≤ Real.sqrt ((k : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact le_trans (div_le_self hα hge1) hle

/-- When `1 ≤ k`, `0 ≤ αbar`, and `αbar / √2 ≤ c`, `cappedStep αbar c k = αbar / √(k + 1)`. -/
theorem cappedStep_eq_uncapped {αbar c : ℝ} (hα : 0 ≤ αbar) {k : ℕ} (hk : 1 ≤ k)
    (hle : αbar / Real.sqrt 2 ≤ c) :
    cappedStep αbar c k = αbar / Real.sqrt ((k : ℝ) + 1) := by
  rw [cappedStep_apply, min_eq_left]
  have hge2 : Real.sqrt 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.succ_le_succ hk
  exact le_trans (div_le_div_of_nonneg_left hα (Real.sqrt_pos.mpr (by norm_num)) hge2) hle

/-- Sum of squared capped step sizes is bounded by `αbar ^ 2 * log (T + 1)`. -/
theorem sum_cappedStep_sq_le {αbar c : ℝ} (hα : 0 ≤ αbar) (hc : 0 ≤ c) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k) ^ 2 ≤ αbar ^ 2 * Real.log ((T : ℝ) + 1) := by
  calc
    ∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact pow_le_pow_left₀ (cappedStep_nonneg hα hc k) (cappedStep_le_uncapped αbar c k) 2
    _ ≤ αbar ^ 2 * Real.log ((T : ℝ) + 1) := sum_invSqrt_sq_le αbar T

/-- Lower bound on the sum of capped step sizes:
`min (αbar * √T / √2) (T * c) ≤ ∑ k ∈ Icc 1 T, cappedStep αbar c k`. -/
theorem sum_cappedStep_ge {αbar : ℝ} (hα : 0 < αbar) (c : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    min (αbar * Real.sqrt T / Real.sqrt 2) (T * c) ≤
      ∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hterm : ∀ k ∈ Finset.Icc 1 T, cappedStep αbar c T ≤ cappedStep αbar c k :=
    fun k hk ↦ cappedStep_antitone hα.le c (Finset.mem_Icc.mp hk).2
  have hsum : (T : ℝ) * cappedStep αbar c T ≤ ∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k := by
    calc
      (T : ℝ) * cappedStep αbar c T
          = ∑ _k ∈ Finset.Icc 1 T, cappedStep αbar c T := by
              rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k := Finset.sum_le_sum hterm
  have hmul_min : (T : ℝ) * cappedStep αbar c T =
      min ((T : ℝ) * (αbar / Real.sqrt ((T : ℝ) + 1))) (T * c) := by
    rw [cappedStep_apply, mul_min_of_nonneg _ _ hT_pos.le]
  have hle2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hsqrt_T1 : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt T := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hle2
  have hfrac : αbar * Real.sqrt T / Real.sqrt 2 ≤
      (T : ℝ) * (αbar / Real.sqrt ((T : ℝ) + 1)) := by
    have hdiv := div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (by positivity)) hsqrt_T1
    have hmul := mul_le_mul_of_nonneg_left hdiv hT_pos.le
    have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have heq : (T : ℝ) * (αbar / (Real.sqrt 2 * Real.sqrt T)) =
        αbar * Real.sqrt T / Real.sqrt 2 := by
      calc
        (T : ℝ) * (αbar / (Real.sqrt 2 * Real.sqrt T))
            = (Real.sqrt T * Real.sqrt T) * (αbar / (Real.sqrt 2 * Real.sqrt T)) := by rw [hsq]
        _ = αbar * Real.sqrt T / Real.sqrt 2 := by field_simp [hne, hne2]
    exact heq ▸ hmul
  exact le_trans (min_le_min_right _ hfrac) (hmul_min ▸ hsum)

/-- Maximum of `cappedStep αbar c k` over `k ∈ Icc 1 T` is attained at `k = 1`. -/
theorem cappedStep_sup'_eq {αbar c : ℝ} (hα : 0 ≤ αbar) {T : ℕ} (hT : 1 ≤ T) :
    (Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (fun k ↦ cappedStep αbar c k) =
      cappedStep αbar c 1 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    exact cappedStep_antitone hα c (Finset.mem_Icc.mp hk).1
  · exact Finset.le_sup' (fun k ↦ cappedStep αbar c k) (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)

private lemma cappedStep_max_div_sum_general_ge {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hbranch : (T : ℝ) * c ≤ αbar * Real.sqrt T / Real.sqrt 2) :
    ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
        (fun k ↦ cappedStep αbar c k)) /
        (∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k) ≤
      min (αbar / (Real.sqrt 2 * c)) 1 / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsup : (Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
      (fun k ↦ cappedStep αbar c k) = min (αbar / Real.sqrt 2) c := by
    rw [cappedStep_sup'_eq hα.le hT, cappedStep_apply]
    norm_num
  have hden_ge : (T : ℝ) * c ≤ ∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k := by
    have h := sum_cappedStep_ge hα c hT
    rwa [min_eq_right hbranch] at h
  have hden_pos : 0 < (T : ℝ) * c := mul_pos hT_pos hc
  have hdiv := div_le_div₀ (by positivity) hsup.le hden_pos hden_ge
  have heq : min (αbar / Real.sqrt 2) c / ((T : ℝ) * c) =
      min (αbar / (Real.sqrt 2 * c)) 1 / T := by
    have hc_ne : c ≠ 0 := hc.ne'
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    rcases le_total (αbar / Real.sqrt 2) c with hmin | hmin
    · have hmin' : αbar / (Real.sqrt 2 * c) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hmin |>.trans_eq (mul_comm _ _)
      rw [min_eq_left hmin, min_eq_left hmin']
      field_simp [hc_ne, hT_ne]
    · have hmin' : 1 ≤ αbar / (Real.sqrt 2 * c) := by
        rw [one_le_div (by positivity)]
        exact ((le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hmin).trans_eq' (mul_comm _ _)
      rw [min_eq_right hmin, min_eq_right hmin']
      field_simp [hc_ne, hT_ne]
  exact hdiv.trans_eq heq

private lemma cappedStep_max_div_sum_general_lt {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c)
    {T : ℕ} (hT : 1 ≤ T) (hbranch : αbar * Real.sqrt T / Real.sqrt 2 < (T : ℝ) * c) :
    ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
        (fun k ↦ cappedStep αbar c k)) /
        (∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k) ≤
      min 1 (Real.sqrt 2 * c / αbar) / Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsup : (Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
      (fun k ↦ cappedStep αbar c k) = min (αbar / Real.sqrt 2) c := by
    rw [cappedStep_sup'_eq hα.le hT, cappedStep_apply]
    norm_num
  have hden_ge : αbar * Real.sqrt T / Real.sqrt 2 ≤
      ∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k := by
    have h := sum_cappedStep_ge hα c hT
    rwa [min_eq_left hbranch.le] at h
  have hden_pos : 0 < αbar * Real.sqrt T / Real.sqrt 2 := by positivity
  have hdiv := div_le_div₀ (by positivity) hsup.le hden_pos hden_ge
  have heq : min (αbar / Real.sqrt 2) c / (αbar * Real.sqrt T / Real.sqrt 2) =
      min 1 (Real.sqrt 2 * c / αbar) / Real.sqrt T := by
    have hα_ne : αbar ≠ 0 := hα.ne'
    have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rcases le_total (αbar / Real.sqrt 2) c with hmin | hmin
    · have hmin' : 1 ≤ Real.sqrt 2 * c / αbar := by
        rw [one_le_div hα]
        exact ((div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hmin).trans_eq (mul_comm _ _)
      rw [min_eq_left hmin, min_eq_left hmin']
      field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
    · have hmin' : Real.sqrt 2 * c / αbar ≤ 1 := by
        rw [div_le_one hα]
        exact ((le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp hmin).trans_eq' (mul_comm _ _)
      rw [min_eq_right hmin, min_eq_right hmin']
      field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
  exact hdiv.trans_eq heq

/-- Two-branch ratio bound for `cappedStep` with cap `c = √(1 - w₄) / (√2 * L)`:
- when `√(1 - w₄) * T / (√2 * L) ≤ αbar * √T / √2`, bounded by `min (αbar * L / √(1 - w₄)) 1 / T`;
- when `αbar * √T / √2 < √(1 - w₄) * T / (√2 * L)`, bounded by
  `min 1 (√(1 - w₄) / (αbar * L)) / √T`. -/
theorem cappedStep_max_div_sum_le {αbar L w₄ : ℝ} (hα : 0 < αbar) (hL : 0 < L)
    (hw₁ : w₄ < 1) {T : ℕ} (hT : 1 ≤ T) :
    let c := Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)
    (Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) ≤ αbar * Real.sqrt T / Real.sqrt 2 →
      ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
          (fun k ↦ cappedStep αbar c k)) /
          (∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k) ≤
        min (αbar * L / Real.sqrt (1 - w₄)) 1 / T) ∧
    (αbar * Real.sqrt T / Real.sqrt 2 < Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) →
      ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
          (fun k ↦ cappedStep αbar c k)) /
          (∑ k ∈ Finset.Icc 1 T, cappedStep αbar c k) ≤
        min 1 (Real.sqrt (1 - w₄) / (αbar * L)) / Real.sqrt T) := by
  intro c
  have h1w : 0 < 1 - w₄ := sub_pos.mpr hw₁
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hTc : (T : ℝ) * c = Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) := by
    dsimp [c]; ring
  have hsqrt_ne : Real.sqrt (1 - w₄) ≠ 0 := (Real.sqrt_pos.mpr h1w).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hα_ne : αbar ≠ 0 := hα.ne'
  constructor
  · intro hge
    have h := cappedStep_max_div_sum_general_ge hα hc_pos hT (hTc ▸ hge)
    have heq : αbar / (Real.sqrt 2 * c) = αbar * L / Real.sqrt (1 - w₄) := by
      dsimp [c]
      field_simp [hsqrt_ne, hsqrt2_ne, hL_ne]
    rwa [heq] at h
  · intro hlt
    have h := cappedStep_max_div_sum_general_lt hα hc_pos hT (hTc ▸ hlt)
    have heq : Real.sqrt 2 * c / αbar = Real.sqrt (1 - w₄) / (αbar * L) := by
      dsimp [c]
      field_simp [hsqrt_ne, hsqrt2_ne, hL_ne, hα_ne]
    rwa [heq] at h

/-- Ratio of maximum to sum for any positive constant sequence over `Icc 1 T` (`1 ≤ T`) is
`1 / T`. -/
theorem const_max_div_sum_eq {c : ℝ} (hc : 0 < c) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (fun _ ↦ c)) /
        (∑ _k ∈ Finset.Icc 1 T, c) =
      1 / T := by
  have hsup : (Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (fun _ ↦ c) = c := by
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) ?_
    exact Finset.le_sup' (fun _ ↦ c) (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
  have hsum : ∑ _k ∈ Finset.Icc 1 T, c = (T : ℝ) * c := by
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
  rw [hsup, hsum]
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp [hT_ne, hc_ne]

/-- Maximum of `(cappedStep αbar c k)⁻¹` over `k ∈ Icc 1 T` (`1 ≤ T`) equals
`max (√(T + 1) / αbar) c⁻¹`. -/
theorem inv_cappedStep_max_eq {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c) {T : ℕ} (hT : 1 ≤ T) :
    (Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
        (fun k ↦ (cappedStep αbar c k)⁻¹) =
      max (Real.sqrt ((T : ℝ) + 1) / αbar) c⁻¹ := by
  have hmax : (Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
        (fun k ↦ (cappedStep αbar c k)⁻¹) =
      (cappedStep αbar c T)⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hkT : k ≤ T := (Finset.mem_Icc.mp hk).2
      exact inv_anti₀ (cappedStep_pos hα hc T) (cappedStep_antitone hα.le c hkT)
    · exact Finset.le_sup' (fun k ↦ (cappedStep αbar c k)⁻¹) (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
  rw [hmax, cappedStep_apply]
  have h1pos : 0 < αbar / Real.sqrt ((T : ℝ) + 1) :=
    div_pos hα (Real.sqrt_pos.mpr (by positivity))
  rcases le_total (αbar / Real.sqrt ((T : ℝ) + 1)) c with hle | hle
  · rw [min_eq_left hle, max_eq_left, inv_div]
    calc
      c⁻¹ ≤ (αbar / Real.sqrt ((T : ℝ) + 1))⁻¹ := inv_anti₀ h1pos hle
      _ = Real.sqrt ((T : ℝ) + 1) / αbar := inv_div _ _
  · rw [min_eq_right hle, max_eq_right]
    calc
      Real.sqrt ((T : ℝ) + 1) / αbar = (αbar / Real.sqrt ((T : ℝ) + 1))⁻¹ := (inv_div _ _).symm
      _ ≤ c⁻¹ := inv_anti₀ hc hle

/-- Lower bound on the sum of reciprocal capped step sizes for `2 ≤ T`:
`max ((1 / αbar) * (√(3/2) - 2/3) * T ^ (3/2)) (c⁻¹ * T) ≤ ∑ k ∈ Icc 1 T, (cappedStep αbar c k)⁻¹`.
-/
theorem inv_cappedStep_sum_ge {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c) {T : ℕ} (hT : 2 ≤ T) :
    max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) (c⁻¹ * T) ≤
      ∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k)⁻¹ := by
  refine max_le ?_ ?_
  · calc
      (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)
          ≤ ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹ := sum_sqrt_ge hα hT
      _ ≤ ∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact inv_anti₀ (cappedStep_pos hα hc k) (cappedStep_le_uncapped αbar c k)
  · calc
      c⁻¹ * T = ∑ _k ∈ Finset.Icc 1 T, c⁻¹ := by
          rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact inv_anti₀ (cappedStep_pos hα hc k) (cappedStep_le_cap αbar c k)

/-- Explicit ratio bound for `(cappedStep αbar c k)⁻¹` weights over `Icc 1 T` (`2 ≤ T`). -/
theorem inv_cappedStep_max_div_sum_le {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c)
    {T : ℕ} (hT : 2 ≤ T) :
    ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k ↦ (cappedStep αbar c k)⁻¹)) /
        (∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k)⁻¹) ≤
      max (Real.sqrt ((T : ℝ) + 1) / αbar) c⁻¹ /
        max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) (c⁻¹ * T) := by
  have hT1 : 1 ≤ T := by omega
  rw [inv_cappedStep_max_eq hα hc hT1]
  have hden_pos :
      0 < max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) (c⁻¹ * T) :=
    lt_max_of_lt_right (mul_pos (inv_pos.mpr hc) (Nat.cast_pos.mpr hT1))
  exact div_le_div_of_nonneg_left (by positivity) hden_pos (inv_cappedStep_sum_ge hα hc hT)

/-- Explicit `O(1 / T)` ratio bound for `(cappedStep αbar c k)⁻¹` weights for all `T ≥ 2`. -/
theorem inv_cappedStep_max_div_sum_le_div {αbar c : ℝ} (hα : 0 < αbar) (hc : 0 < c)
    {T : ℕ} (hT : 2 ≤ T) :
    ((Finset.Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        (fun k ↦ (cappedStep αbar c k)⁻¹)) /
        (∑ k ∈ Finset.Icc 1 T, (cappedStep αbar c k)⁻¹) ≤
      (Real.sqrt 2 / (Real.sqrt (3 / 2) - 2 / 3)) / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1 : 1 ≤ T := by omega
  have hcoeff_pos : 0 < Real.sqrt (3 / 2) - 2 / 3 := by
    have hlt : (2 / 3 : ℝ) < Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hratio_ge1 : 1 ≤ Real.sqrt 2 / (Real.sqrt (3 / 2) - 2 / 3) := by
    rw [one_le_div hcoeff_pos]
    have h1 : Real.sqrt (3 / 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    linarith
  refine le_trans (inv_cappedStep_max_div_sum_le hα hc hT) ?_
  rcases le_total (Real.sqrt ((T : ℝ) + 1) / αbar) c⁻¹ with hle | hle
  · rw [max_eq_right hle]
    have hden_pos : 0 < c⁻¹ * T := mul_pos (inv_pos.mpr hc) hT_pos
    have hstep := div_le_div_of_nonneg_left (inv_nonneg.mpr hc.le) hden_pos
      (le_max_right ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
        (c⁻¹ * T))
    have hc_ne : c ≠ 0 := hc.ne'
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have heq : c⁻¹ / (c⁻¹ * T) = 1 / T := by field_simp [hc_ne, hT_ne]
    exact hstep.trans (heq ▸ div_le_div_of_nonneg_right hratio_ge1 hT_pos.le)
  · rw [max_eq_left hle]
    have hden_pos : 0 < (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2) :=
      mul_pos (mul_pos (one_div_pos.mpr hα) hcoeff_pos) (Real.rpow_pos_of_pos hT_pos _)
    have hstep :
        (Real.sqrt ((T : ℝ) + 1) / αbar) /
            max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
              (c⁻¹ * T) ≤
          (Real.sqrt ((T : ℝ) + 1) / αbar) /
            ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (le_max_left _ _)
    have hle2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
      have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
      linarith
    have hnum : Real.sqrt ((T : ℝ) + 1) / αbar ≤ Real.sqrt 2 * Real.sqrt T / αbar := by
      refine div_le_div_of_nonneg_right ?_ hα.le
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hle2
    have hpow : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * Real.sqrt T :=
      rpow_three_halves_eq_mul_sqrt hT_pos.le
    have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hα_ne : αbar ≠ 0 := hα.ne'
    have hc_ne : Real.sqrt (3 / 2) - 2 / 3 ≠ 0 := hcoeff_pos.ne'
    have heq : (Real.sqrt 2 * Real.sqrt T / αbar) /
          ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)) =
        (Real.sqrt 2 / (Real.sqrt (3 / 2) - 2 / 3)) / T := by
      rw [hpow]
      field_simp [hsqrtT_ne, hT_ne, hα_ne, hc_ne]
    exact hstep.trans ((div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq heq)

end CappedStepSize

section TelescopingInverseSquares

/-- Telescoping identity
`∑ k ∈ Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) = (α T)⁻¹ ^ 2 - (α 0)⁻¹ ^ 2`. -/
theorem sum_inv_sq_sub_eq (α : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) = (α T)⁻¹ ^ 2 - (α 0)⁻¹ ^ 2 := by
  have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmT⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨i, hiT, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one]
  exact Finset.sum_range_sub (fun k ↦ (α k)⁻¹ ^ 2) T

/-- Nonnegativity of `(α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2` when `0 < α k ≤ α (k - 1)`. -/
theorem inv_sq_sub_nonneg_of_antitone {α : ℕ → ℝ} {k : ℕ} (hpos : 0 < α k)
    (hle : α k ≤ α (k - 1)) :
    0 ≤ (α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2 := by
  have hinv : (α (k - 1))⁻¹ ≤ (α k)⁻¹ := inv_anti₀ hpos hle
  have hsq : (α (k - 1))⁻¹ ^ 2 ≤ (α k)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hle)) hinv 2
  linarith

/-- Telescoping upper bound for positive antitone step sizes:
`∑ k ∈ Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) * f k ≤ D * ((α T)⁻¹ ^ 2 - (α 0)⁻¹ ^ 2)`. -/
theorem sum_inv_sq_sub_mul_le {α f : ℕ → ℝ} {T : ℕ} {D : ℝ}
    (hpos : ∀ k ∈ Finset.Icc 1 T, 0 < α k) (hant : Antitone α)
    (hf : ∀ k ∈ Finset.Icc 1 T, f k ≤ D) :
    ∑ k ∈ Finset.Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) * f k ≤
      D * ((α T)⁻¹ ^ 2 - (α 0)⁻¹ ^ 2) := by
  calc
    ∑ k ∈ Finset.Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) * f k
        ≤ ∑ k ∈ Finset.Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) * D := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hnn := inv_sq_sub_nonneg_of_antitone (hpos k hk) (hant (Nat.sub_le k 1))
            exact mul_le_mul_of_nonneg_left (hf k hk) hnn
    _ = D * ∑ k ∈ Finset.Icc 1 T, ((α k)⁻¹ ^ 2 - (α (k - 1))⁻¹ ^ 2) := by
          rw [← Finset.sum_mul, mul_comm]
    _ = D * ((α T)⁻¹ ^ 2 - (α 0)⁻¹ ^ 2) := by rw [sum_inv_sq_sub_eq]

end TelescopingInverseSquares

section GammaIntegralBound

/-- Gamma-integral bound for the polynomial sample-size schedule `N_t = ⌈t ^ (1 / r)⌉`:
`∑ t ∈ Icc 1 k, (√(1 - q)) ^ ⌈t ^ (1 / r)⌉ ≤ 2 ^ r * Γ(r + 1) / (log (1 / (1 - q))) ^ r`. -/
theorem sum_sqrt_one_sub_pow_ceil_rpow_le {q r : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hr : 1 ≤ r)
    (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, (Real.sqrt (1 - q)) ^ (Nat.ceil ((t : ℝ) ^ (1 / r))) ≤
      2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  have h1q_lt : 1 - q < 1 := sub_lt_self 1 hq₀
  have hlog_pos : 0 < Real.log (1 / (1 - q)) := Real.log_pos (one_lt_one_div h1q_pos h1q_lt)
  let a : ℝ := (1 / 2 : ℝ) * Real.log (1 / (1 - q))
  have ha_pos : 0 < a := mul_pos (by norm_num) hlog_pos
  have hbase_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q_pos
  have hbase_le : Real.sqrt (1 - q) ≤ 1 := Real.sqrt_le_one.mpr h1q_lt.le
  have hbase_eq : Real.exp (-a) = Real.sqrt (1 - q) := by
    have hlog_b : Real.log (Real.sqrt (1 - q)) = -a := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow h1q_pos]
      dsimp [a]
      rw [one_div (1 - q), Real.log_inv]
      ring
    rw [← hlog_b, Real.exp_log hbase_pos]
  let g : ℝ → ℝ := fun u ↦ Real.exp (-a * u ^ (1 / r))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)))
  have hterm : ∀ t ∈ Finset.Icc 1 k,
      (Real.sqrt (1 - q)) ^ (Nat.ceil ((t : ℝ) ^ (1 / r))) ≤
        ∫ u in ((t : ℝ) - 1)..(t : ℝ), g u := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hceil : (t : ℝ) ^ (1 / r) ≤ (Nat.ceil ((t : ℝ) ^ (1 / r)) : ℝ) := Nat.le_ceil _
    have hpow_le : (Real.sqrt (1 - q)) ^ (Nat.ceil ((t : ℝ) ^ (1 / r))) ≤
        (Real.sqrt (1 - q)) ^ ((t : ℝ) ^ (1 / r)) := by
      rw [← Real.rpow_natCast]
      exact Real.antitone_rpow_of_base_le_one hbase_pos hbase_le hceil
    have hpow_eq : (Real.sqrt (1 - q)) ^ ((t : ℝ) ^ (1 / r)) = g (t : ℝ) := by
      rw [← hbase_eq, ← Real.exp_mul]
    have hle_int : g (t : ℝ) ≤ ∫ u in ((t : ℝ) - 1)..(t : ℝ), g u := by
      have hint_eq : g (t : ℝ) = ∫ _u in ((t : ℝ) - 1)..(t : ℝ), g (t : ℝ) := by
        simp [intervalIntegral.integral_const]
      rw [hint_eq]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) fun u hu ↦ ?_
      have hu_nonneg : 0 ≤ u := by
        have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        linarith [hu.1]
      have hur : u ^ (1 / r) ≤ (t : ℝ) ^ (1 / r) :=
        Real.rpow_le_rpow hu_nonneg hu.2 (by positivity)
      dsimp [g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hur (by linarith))
    exact hpow_le.trans (hpow_eq ▸ hle_int)
  have hsum_int :
      ∑ t ∈ Finset.Icc 1 k, ∫ u in ((t : ℝ) - 1)..(t : ℝ), g u =
        ∫ u in (0 : ℝ)..(k : ℝ), g u := by
    have hIcc : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hm1, hmk⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨i, hik, rfl⟩
        omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_succ, add_sub_cancel_right]
    have hcongr : (∑ i ∈ Finset.range k, ∫ u in (i : ℝ)..((i : ℝ) + 1), g u) =
        ∑ i ∈ Finset.range k, ∫ u in ((Nat.cast i : ℝ))..((Nat.cast (i + 1) : ℝ)), g u := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rfl
    rw [hcongr]
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ ↦ (i : ℝ)) (fun i _ ↦ hg_cont.intervalIntegrable _ _)
  have hint_eval : ∫ u in Ioi (0 : ℝ), g u =
      2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r := by
    have h := integral_exp_neg_mul_rpow (p := 1 / r) (b := a) (by positivity) ha_pos
    have hpow_r : a ^ (-1 / (1 / r)) = 2 ^ r / (Real.log (1 / (1 - q))) ^ r := by
      rw [show (-1 : ℝ) / (1 / r) = -r by field_simp [hr_pos.ne']]
      rw [Real.rpow_neg ha_pos.le]
      dsimp [a]
      rw [one_div_mul_eq_div, Real.div_rpow hlog_pos.le (by norm_num)]
      field_simp
    have hgam : 1 / (1 / r) + 1 = r + 1 := by field_simp [hr_pos.ne']
    rw [hpow_r, hgam] at h
    exact h.trans (by ring)
  have hint_pos : 0 < ∫ u in Ioi (0 : ℝ), g u := by
    rw [hint_eval]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) r)
      (Real.Gamma_pos_of_pos (by positivity))) (Real.rpow_pos_of_pos hlog_pos r)
  have hg_intOn : IntegrableOn g (Ioi (0 : ℝ)) := by
    by_contra hnot
    exact hint_pos.ne' (MeasureTheory.integral_undef hnot)
  have hIoc_le : ∫ u in (0 : ℝ)..(k : ℝ), g u ≤ ∫ u in Ioi (0 : ℝ), g u := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg k)]
    exact MeasureTheory.setIntegral_mono_set hg_intOn
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      Set.Ioc_subset_Ioi_self.eventuallySubset
  calc
    ∑ t ∈ Finset.Icc 1 k, (Real.sqrt (1 - q)) ^ (Nat.ceil ((t : ℝ) ^ (1 / r)))
        ≤ ∑ t ∈ Finset.Icc 1 k, ∫ u in ((t : ℝ) - 1)..(t : ℝ), g u := Finset.sum_le_sum hterm
    _ = ∫ u in (0 : ℝ)..(k : ℝ), g u := hsum_int
    _ ≤ ∫ u in Ioi (0 : ℝ), g u := hIoc_le
    _ = 2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r := hint_eval

end GammaIntegralBound

section LogScheduleBound

/-- Integral upper bound for the logarithmic sample-size schedule `N_k = ⌈log_m (k + 1)⌉`:
`∑ k ∈ Icc 1 T, (√(1 - q)) ^ ⌈log (k + 1) / log m⌉ ≤ ∫ t in 0..T, (t + 1) ^ (-a)` where
`a = log (1 / (1 - q)) / (2 * log m)`. -/
theorem sum_sqrt_one_sub_pow_ceil_log_le_integral {q m : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hm : 1 < m) (T : ℕ) :
    let a := Real.log (1 / (1 - q)) / (2 * Real.log m)
    ∑ k ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
      ∫ t in (0 : ℝ)..(T : ℝ), (t + 1) ^ (-a) := by
  intro a
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  have h1q_lt : 1 - q < 1 := sub_lt_self 1 hq₀
  have hlog_q_pos : 0 < Real.log (1 / (1 - q)) := Real.log_pos (one_lt_one_div h1q_pos h1q_lt)
  have hlog_m_pos : 0 < Real.log m := Real.log_pos hm
  have ha_pos : 0 < a := div_pos hlog_q_pos (mul_pos (by norm_num) hlog_m_pos)
  have hbase_pos : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr h1q_pos
  have hbase_le : Real.sqrt (1 - q) ≤ 1 := Real.sqrt_le_one.mpr h1q_lt.le
  have hlog_b : Real.log (Real.sqrt (1 - q)) = -(1 / 2 : ℝ) * Real.log (1 / (1 - q)) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow h1q_pos, one_div (1 - q), Real.log_inv]
    ring
  let g : ℝ → ℝ := fun t ↦ (t + 1) ^ (-a)
  have hg_cont : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → ContinuousOn g (Set.uIcc c d) := by
    intro c d hc hcd
    rw [Set.uIcc_of_le hcd]
    refine ContinuousOn.rpow_const (continuous_id.add continuous_const).continuousOn ?_
    intro t ht
    left
    linarith [ht.1]
  have hterm : ∀ k ∈ Finset.Icc 1 T,
      (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
        ∫ t in ((k : ℝ) - 1)..(k : ℝ), g t := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hceil : Real.log ((k : ℝ) + 1) / Real.log m ≤
        (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m) : ℝ) := Nat.le_ceil _
    have hpow_le : (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
        (Real.sqrt (1 - q)) ^ (Real.log ((k : ℝ) + 1) / Real.log m) := by
      rw [← Real.rpow_natCast]
      exact Real.antitone_rpow_of_base_le_one hbase_pos hbase_le hceil
    have hpow_eq : (Real.sqrt (1 - q)) ^ (Real.log ((k : ℝ) + 1) / Real.log m) = g (k : ℝ) := by
      dsimp [g]
      rw [Real.rpow_def_of_pos hbase_pos, Real.rpow_def_of_pos hk1_pos, hlog_b]
      congr 1
      dsimp [a]
      have hlm_ne : Real.log m ≠ 0 := hlog_m_pos.ne'
      field_simp [hlm_ne]
    have hle_int : g (k : ℝ) ≤ ∫ t in ((k : ℝ) - 1)..(k : ℝ), g t := by
      have hint_eq : g (k : ℝ) = ∫ _t in ((k : ℝ) - 1)..(k : ℝ), g (k : ℝ) := by
        simp [intervalIntegral.integral_const]
      rw [hint_eq]
      have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hk_sub : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _)
        ((hg_cont hk_sub (by linarith)).intervalIntegrable) fun t ht ↦ ?_
      have ht1_pos : 0 < t + 1 := by linarith [ht.1]
      dsimp [g]
      exact Real.rpow_le_rpow_of_nonpos ht1_pos (by linarith [ht.2]) (by linarith)
    exact hpow_le.trans (hpow_eq ▸ hle_int)
  have hsum_int :
      ∑ k ∈ Finset.Icc 1 T, ∫ t in ((k : ℝ) - 1)..(k : ℝ), g t =
        ∫ t in (0 : ℝ)..(T : ℝ), g t := by
    have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hm1, hmT⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨i, hiT, rfl⟩
        omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.cast_succ, add_sub_cancel_right]
    have hcongr : (∑ i ∈ Finset.range T, ∫ t in (i : ℝ)..((i : ℝ) + 1), g t) =
        ∑ i ∈ Finset.range T, ∫ t in ((Nat.cast i : ℝ))..((Nat.cast (i + 1) : ℝ)), g t := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rfl
    rw [hcongr]
    simpa using intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (i : ℝ))
      fun i _ ↦ (hg_cont (Nat.cast_nonneg i) (by push_cast; linarith)).intervalIntegrable
  exact (Finset.sum_le_sum hterm).trans_eq hsum_int

private lemma integral_add_one_rpow_neg (a : ℝ) (T : ℕ) :
    ∫ t in (0 : ℝ)..(T : ℝ), (t + 1) ^ (-a) = ∫ u in (1 : ℝ)..((T : ℝ) + 1), u ^ (-a) := by
  simpa using intervalIntegral.integral_comp_add_right
    (a := (0 : ℝ)) (b := (T : ℝ)) (fun u : ℝ ↦ u ^ (-a)) 1

/-- Case `1 < a` of the logarithmic sample-size schedule bound. -/
theorem sum_sqrt_one_sub_pow_ceil_log_le_of_one_lt {q m : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hm : 1 < m) (T : ℕ)
    (ha : 1 < Real.log (1 / (1 - q)) / (2 * Real.log m)) :
    let a := Real.log (1 / (1 - q)) / (2 * Real.log m)
    ∑ k ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
      (1 - ((T : ℝ) + 1) ^ (-(a - 1))) / (a - 1) ∧
    (1 - ((T : ℝ) + 1) ^ (-(a - 1))) / (a - 1) ≤ 1 / (a - 1) := by
  intro a
  have h1 := sum_sqrt_one_sub_pow_ceil_log_le_integral hq₀ hq₁ hm T
  dsimp only at h1
  rw [integral_add_one_rpow_neg] at h1
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((T : ℝ) + 1) :=
    Set.notMem_uIcc_of_lt zero_lt_one (by positivity)
  have hint := integral_rpow (a := (1 : ℝ)) (b := (T : ℝ) + 1) (r := -a)
    (Or.inr ⟨by linarith, h0_notMem⟩)
  have hrhs : (((T : ℝ) + 1) ^ (-a + 1) - (1 : ℝ) ^ (-a + 1)) / (-a + 1) =
      (1 - ((T : ℝ) + 1) ^ (-(a - 1))) / (a - 1) := by
    rw [Real.one_rpow, show -a + 1 = -(a - 1) by ring]
    have ha1_ne : a - 1 ≠ 0 := by linarith
    field_simp [ha1_ne]
    ring
  rw [hint, hrhs] at h1
  refine ⟨h1, ?_⟩
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (T : ℝ) + 1) (-(a - 1))]

/-- Case `a < 1` of the logarithmic sample-size schedule bound. -/
theorem sum_sqrt_one_sub_pow_ceil_log_le_of_lt_one {q m : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hm : 1 < m) (T : ℕ)
    (ha : Real.log (1 / (1 - q)) / (2 * Real.log m) < 1) :
    let a := Real.log (1 / (1 - q)) / (2 * Real.log m)
    ∑ k ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
      (((T : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ∧
    (((T : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ≤ ((T : ℝ) + 1) ^ (1 - a) / (1 - a) := by
  intro a
  have h1 := sum_sqrt_one_sub_pow_ceil_log_le_integral hq₀ hq₁ hm T
  dsimp only at h1
  rw [integral_add_one_rpow_neg] at h1
  have hint := integral_rpow (a := (1 : ℝ)) (b := (T : ℝ) + 1) (r := -a) (Or.inl (by linarith))
  have hrhs : (((T : ℝ) + 1) ^ (-a + 1) - (1 : ℝ) ^ (-a + 1)) / (-a + 1) =
      (((T : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) := by
    rw [Real.one_rpow, show -a + 1 = 1 - a by ring]
  rw [hint, hrhs] at h1
  refine ⟨h1, ?_⟩
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Case `a = 1` of the logarithmic sample-size schedule bound. -/
theorem sum_sqrt_one_sub_pow_ceil_log_le_of_eq_one {q m : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hm : 1 < m) (T : ℕ)
    (ha : Real.log (1 / (1 - q)) / (2 * Real.log m) = 1) :
    ∑ k ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
      Real.log ((T : ℝ) + 1) := by
  have h1 := sum_sqrt_one_sub_pow_ceil_log_le_integral hq₀ hq₁ hm T
  dsimp only at h1
  rw [integral_add_one_rpow_neg] at h1
  have hint : ∫ u in (1 : ℝ)..((T : ℝ) + 1), u ^ (-(Real.log (1 / (1 - q)) / (2 * Real.log m))) =
      Real.log ((T : ℝ) + 1) := by
    rw [ha]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos zero_lt_one (by positivity), div_one]
  exact h1.trans_eq hint

/-- Equivalence `1 < log (1 / (1 - q)) / (2 * log m) ↔ 1 - m ^ (-2 : ℝ) < q`. -/
theorem one_lt_logScheduleParam_iff {q m : ℝ} (hq₁ : q < 1) (hm : 1 < m) :
    1 < Real.log (1 / (1 - q)) / (2 * Real.log m) ↔ 1 - m ^ (-2 : ℝ) < q := by
  have hlog_m : 0 < Real.log m := Real.log_pos hm
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  rw [one_lt_div (mul_pos (by norm_num) hlog_m)]
  have h2m : 2 * Real.log m = Real.log (m ^ (2 : ℝ)) := by
    rw [Real.log_rpow hm_pos]
  rw [h2m, Real.log_lt_log_iff (Real.rpow_pos_of_pos hm_pos 2) (one_div_pos.mpr h1q_pos)]
  rw [lt_one_div (Real.rpow_pos_of_pos hm_pos 2) h1q_pos]
  have hneg2 : (1 : ℝ) / m ^ (2 : ℝ) = m ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_neg hm_pos.le]
  rw [hneg2]
  constructor <;> intro h <;> linarith

/-- Equivalence `log (1 / (1 - q)) / (2 * log m) < 1 ↔ q < 1 - m ^ (-2 : ℝ)`. -/
theorem logScheduleParam_lt_one_iff {q m : ℝ} (hq₁ : q < 1) (hm : 1 < m) :
    Real.log (1 / (1 - q)) / (2 * Real.log m) < 1 ↔ q < 1 - m ^ (-2 : ℝ) := by
  have hlog_m : 0 < Real.log m := Real.log_pos hm
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  rw [div_lt_one (mul_pos (by norm_num) hlog_m)]
  have h2m : 2 * Real.log m = Real.log (m ^ (2 : ℝ)) := by
    rw [Real.log_rpow hm_pos]
  rw [h2m, Real.log_lt_log_iff (one_div_pos.mpr h1q_pos) (Real.rpow_pos_of_pos hm_pos 2)]
  rw [one_div_lt h1q_pos (Real.rpow_pos_of_pos hm_pos 2)]
  have hneg2 : (1 : ℝ) / m ^ (2 : ℝ) = m ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_neg hm_pos.le]
  rw [hneg2]
  constructor <;> intro h <;> linarith

/-- Equivalence `log (1 / (1 - q)) / (2 * log m) = 1 ↔ q = 1 - m ^ (-2 : ℝ)`. -/
theorem logScheduleParam_eq_one_iff {q m : ℝ} (hq₁ : q < 1) (hm : 1 < m) :
    Real.log (1 / (1 - q)) / (2 * Real.log m) = 1 ↔ q = 1 - m ^ (-2 : ℝ) := by
  have hlog_m : 0 < Real.log m := Real.log_pos hm
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  rw [div_eq_one_iff_eq (mul_pos (by norm_num) hlog_m).ne']
  have h2m : 2 * Real.log m = Real.log (m ^ (2 : ℝ)) := by
    rw [Real.log_rpow hm_pos]
  rw [h2m, Real.log_injOn_pos.eq_iff (one_div_pos.mpr h1q_pos) (Real.rpow_pos_of_pos hm_pos 2)]
  have hneg2 : (m ^ (2 : ℝ))⁻¹ = m ^ (-2 : ℝ) := (Real.rpow_neg hm_pos.le 2).symm
  rw [one_div, inv_eq_iff_eq_inv, hneg2]
  constructor <;> intro h <;> linarith

/-- Combined logarithmic sample-size schedule bounds for `N_k = ⌈log_m (k + 1)⌉` (`1 < m`,
`0 < q < 1`, `T : ℕ`). -/
theorem sum_sqrt_one_sub_pow_ceil_log_le {q m : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hm : 1 < m)
    (T : ℕ) :
    let a := Real.log (1 / (1 - q)) / (2 * Real.log m)
    (∑ k ∈ Finset.Icc 1 T,
        (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
      ∫ t in (0 : ℝ)..(T : ℝ), (t + 1) ^ (-a)) ∧
    (1 - m ^ (-2 : ℝ) < q →
      ∑ k ∈ Finset.Icc 1 T,
          (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
        (1 - ((T : ℝ) + 1) ^ (-(a - 1))) / (a - 1) ∧
      (1 - ((T : ℝ) + 1) ^ (-(a - 1))) / (a - 1) ≤ 1 / (a - 1)) ∧
    (q < 1 - m ^ (-2 : ℝ) →
      ∑ k ∈ Finset.Icc 1 T,
          (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
        (((T : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ∧
      (((T : ℝ) + 1) ^ (1 - a) - 1) / (1 - a) ≤ ((T : ℝ) + 1) ^ (1 - a) / (1 - a)) ∧
    (q = 1 - m ^ (-2 : ℝ) →
      ∑ k ∈ Finset.Icc 1 T,
          (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)) ≤
        Real.log ((T : ℝ) + 1)) := by
  refine ⟨sum_sqrt_one_sub_pow_ceil_log_le_integral hq₀ hq₁ hm T, ?_, ?_, ?_⟩
  · intro hq
    exact sum_sqrt_one_sub_pow_ceil_log_le_of_one_lt hq₀ hq₁ hm T
      ((one_lt_logScheduleParam_iff hq₁ hm).mpr hq)
  · intro hq
    exact sum_sqrt_one_sub_pow_ceil_log_le_of_lt_one hq₀ hq₁ hm T
      ((logScheduleParam_lt_one_iff hq₁ hm).mpr hq)
  · intro hq
    exact sum_sqrt_one_sub_pow_ceil_log_le_of_eq_one hq₀ hq₁ hm T
      ((logScheduleParam_eq_one_iff hq₁ hm).mpr hq)

end LogScheduleBound

end

end Papers.arxiv_2509_12613
