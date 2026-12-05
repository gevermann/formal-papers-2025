module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Three-parameter
   generalizations of formulas due to Guillera", arXiv:2502.15249,
   https://arxiv.org/abs/2502.15249, DOI: https://doi.org/10.1007/s11139-026-01417-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2502_15249.WilfTelescoping

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Closed-Form Seed Evaluations for Campbell's Bivariate Series

This module establishes the closed-form seed evaluations of `f a b n = ∑' k, F a b n k` used
to obtain series for `1 / π²`, `π²`, and `ζ(3)` in Campbell (`arXiv:2502.15249`):
1. The closed-form partial sum `partialSum_guillera_seed` for `(a, b, n) = (1/2, 0, 3/2)` and its
   asymptotic evaluation `f (1 / 2) 0 (3 / 2) = 8 - 64 / π²`, followed by the shifted values
   `f (1 / 2) 0 (5 / 2)` through `f (1 / 2) 0 (11 / 2)` via `f_add_one_eq_r₁_add_r₂_mul`.
2. The closed-form partial sum `partialSum_one_zero_five_halves` for `(a, b, n) = (1, 0, 5/2)` and
   its asymptotic evaluation `f 1 0 (5 / 2) = 405 / 2 - 81 * π² / 4`, together with
   `f 1 1 (5 / 2) = 200 - 81 * π² / 4` via `f_b_succ`.
3. The rational Pochhammer reductions yielding `f 1 0 2 = 2 * ζ(3)` and
   `f (1 / 2) 0 1 = 7 / 8 * ζ(3)`.

## Main declarations

* `Papers.arxiv_2502_15249.partialSum_guillera_seed`
* `Papers.arxiv_2502_15249.f_half_zero_three_halves`
* `Papers.arxiv_2502_15249.f_half_zero_five_halves`
* `Papers.arxiv_2502_15249.f_half_zero_seven_halves`
* `Papers.arxiv_2502_15249.f_half_zero_nine_halves`
* `Papers.arxiv_2502_15249.f_half_zero_eleven_halves`
* `Papers.arxiv_2502_15249.partialSum_one_zero_five_halves`
* `Papers.arxiv_2502_15249.f_one_zero_five_halves`
* `Papers.arxiv_2502_15249.f_one_one_five_halves`
* `Papers.arxiv_2502_15249.f_one_zero_two`
* `Papers.arxiv_2502_15249.f_half_zero_one`

## Source correspondence

* `main.tex` (`arXiv:2502.15249`):
  - Section 3 (`L472-486`): `partialSum_guillera_seed`,
    `f_half_zero_three_halves`.
  - Section 3 (`L530-564`, `L667-694`): `f_half_zero_five_halves`, `f_half_zero_seven_halves`,
    `f_half_zero_nine_halves`, `f_half_zero_eleven_halves`.
  - Subsection 3.1 (`L696-717`): `f_one_zero_two`, `f_half_zero_one`,
    `partialSum_one_zero_five_halves`, `f_one_zero_five_halves`, `f_one_one_five_halves`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_15249

open Asymptotics Filter
open scoped Topology

private lemma seed1_poly_step (x : ℝ) :
    16 * (x + 2) ^ 4 * (8 * x ^ 2 + 20 * x + 13) - (4 * x + 7) =
      (2 * x + 3) ^ 4 * (8 * (x + 1) ^ 2 + 20 * (x + 1) + 13) := by
  ring

private lemma seed1_combine_alg (A B x : ℝ) (hB : B ≠ 0) (hx2 : 2 + x ≠ 0) :
    (16 - A ^ 4 / B ^ 4 * (8 * x ^ 2 + 20 * x + 13)) +
      ((1 / 2 * A) ^ 4 / ((2 + x) * B) ^ 4 * (4 * (x + 1) + 3)) =
      16 - ((3 / 2 + x) * A) ^ 4 / ((2 + x) * B) ^ 4 *
        (8 * (x + 1) ^ 2 + 20 * (x + 1) + 13) := by
  have hp := seed1_poly_step x
  have h2 : (2 + x) ≠ 0 := hx2
  field_simp
  linear_combination -A ^ 4 * hp

/-- Closed-form partial sums for `(a, b, n) = (1/2, 0, 3/2)` (`main.tex:472-481`). -/
theorem partialSum_guillera_seed (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2] [2, 2, 2, 2] (k : ℝ) *
          (4 * (k : ℝ) + 3) =
      16 - hypergeomBracket [3 / 2, 3 / 2, 3 / 2, 3 / 2] [2, 2, 2, 2] (m : ℝ) *
        (8 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 13) := by
  induction m with
  | zero =>
    have hGh : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG3 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG2 : Real.Gamma (2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, hypergeomBracket_four_four,
      pochhammer_zero_of_ne_zero hGh, pochhammer_zero_of_ne_zero hG3,
      pochhammer_zero_of_ne_zero hG2]
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, hypergeomBracket_four_four,
      hypergeomBracket_four_four, hypergeomBracket_four_four]
    rw [pochhammer_add_one_left (1 / 2) (m : ℝ), show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
    rw [pochhammer_add_one_right (3 / 2) (m : ℝ) (by positivity)]
    rw [pochhammer_add_one_right 2 (m : ℝ) (by positivity)]
    have hB : pochhammer 2 (m : ℝ) ≠ 0 := (pochhammer_pos (by positivity) (by positivity)).ne'
    exact seed1_combine_alg (pochhammer (3 / 2) (m : ℝ)) (pochhammer 2 (m : ℝ)) (m : ℝ)
      hB (by positivity)

private lemma gamma_ratio_isEquivalent_sub_one (a d : ℝ) :
    (fun m : ℕ ↦
        Real.Gamma ((m : ℝ) + 1 + (a - 1)) / Real.Gamma ((m : ℝ) + 1 + (d - 1))) ~[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (a - d) := by
  have h1 := Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)
  have h2 := Real.isEquivalent_Gamma_natCast_add_one_add (d - 1)
  refine (h1.div h2).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Pi.div_apply, mul_div_mul_right _ _ hfac, ← Real.rpow_sub hm_pos,
    show a - 1 - (d - 1) = a - d by ring]

private lemma tendsto_hypergeomBracket_four_four_mul_rpow {a d : ℝ}
    (ha : Real.Gamma a ≠ 0) (hd : 0 < d) :
    Tendsto (fun m : ℕ ↦
        hypergeomBracket [a, a, a, a] [d, d, d, d] (m : ℝ) * (m : ℝ) ^ (4 * (d - a)))
      atTop (𝓝 ((Real.Gamma d / Real.Gamma a) ^ 4)) := by
  have hratio := gamma_ratio_isEquivalent_sub_one a d
  have hne : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (a - d) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _).ne'
  have hdiv :
      Tendsto (fun m : ℕ ↦
          (Real.Gamma ((m : ℝ) + 1 + (a - 1)) / Real.Gamma ((m : ℝ) + 1 + (d - 1))) /
            (m : ℝ) ^ (a - d)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp hratio
  have hmul1 :
      Tendsto (fun m : ℕ ↦
          (Real.Gamma ((m : ℝ) + 1 + (a - 1)) / Real.Gamma ((m : ℝ) + 1 + (d - 1))) *
            (m : ℝ) ^ (d - a)) atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [div_eq_mul_inv, ← Real.rpow_neg hm_nonneg, neg_sub]
  have hpow :
      Tendsto (fun m : ℕ ↦
          (Real.Gamma d / Real.Gamma a) ^ 4 *
            ((Real.Gamma ((m : ℝ) + 1 + (a - 1)) / Real.Gamma ((m : ℝ) + 1 + (d - 1))) *
              (m : ℝ) ^ (d - a)) ^ 4)
        atTop (𝓝 ((Real.Gamma d / Real.Gamma a) ^ 4 * 1 ^ 4)) :=
    (hmul1.pow 4).const_mul ((Real.Gamma d / Real.Gamma a) ^ 4)
  rw [one_pow, mul_one] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hGd : Real.Gamma d ≠ 0 := (Real.Gamma_pos_of_pos hd).ne'
  have hGdm : Real.Gamma ((m : ℝ) + 1 + (d - 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [show (0 : ℝ) < (m : ℝ) from Nat.cast_pos.mpr hm])).ne'
  rw [hypergeomBracket_four_four, pochhammer_def, pochhammer_def,
    show a + (m : ℝ) = (m : ℝ) + 1 + (a - 1) by ring,
    show d + (m : ℝ) = (m : ℝ) + 1 + (d - 1) by ring, mul_pow,
    ← Real.rpow_natCast ((m : ℝ) ^ (d - a)) 4, ← Real.rpow_mul hm_nonneg,
    show (d - a) * (4 : ℕ) = 4 * (d - a) by push_cast; ring]
  field_simp

private lemma tendsto_hypergeomBracket_four_four_mul_poly {a d c : ℝ} {P : ℕ → ℝ}
    (ha : Real.Gamma a ≠ 0) (hd : 0 < d)
    (hP : Tendsto (fun m : ℕ ↦ P m / (m : ℝ) ^ (4 * (d - a))) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ hypergeomBracket [a, a, a, a] [d, d, d, d] (m : ℝ) * P m)
      atTop (𝓝 ((Real.Gamma d / Real.Gamma a) ^ 4 * c)) := by
  refine ((tendsto_hypergeomBracket_four_four_mul_rpow ha hd).mul hP).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hrpow : (m : ℝ) ^ (4 * (d - a)) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _).ne'
  rw [mul_assoc, mul_div_cancel₀ _ hrpow]

private lemma tendsto_natCast_inv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

/-- Closed-form seed evaluation `f (1 / 2) 0 (3 / 2) = 8 - 64 / π²` (`main.tex:482-486`). -/
theorem f_half_zero_three_halves : f (1 / 2) 0 (3 / 2) = 8 - 64 / Real.pi ^ 2 := by
  have hG32_eq : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hG32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hP :
      Tendsto (fun m : ℕ ↦
          (8 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 13) / (m : ℝ) ^ (4 * ((2 : ℝ) - 3 / 2)))
        atTop (𝓝 8) := by
    have hinv :
        Tendsto (fun m : ℕ ↦ 8 + 20 * (m : ℝ)⁻¹ + 13 * ((m : ℝ)⁻¹) ^ 2) atTop
          (𝓝 (8 + 20 * 0 + 13 * 0 ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_natCast_inv.const_mul 20)).add
        ((tendsto_natCast_inv.pow 2).const_mul 13)
    rw [mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [show (4 * ((2 : ℝ) - 3 / 2) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hlim_rem :
      Tendsto (fun m : ℕ ↦
          hypergeomBracket [3 / 2, 3 / 2, 3 / 2, 3 / 2] [2, 2, 2, 2] (m : ℝ) *
            (8 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 13))
        atTop (𝓝 ((Real.Gamma 2 / Real.Gamma (3 / 2)) ^ 4 * 8)) :=
    tendsto_hypergeomBracket_four_four_mul_poly hG32 (by norm_num) hP
  have hconst : (Real.Gamma 2 / Real.Gamma (3 / 2)) ^ 4 * 8 = 128 / Real.pi ^ 2 := by
    rw [Real.Gamma_two, hG32_eq]
    have hpi : √Real.pi ^ 4 = Real.pi ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_nonneg]
    field_simp [Real.pi_ne_zero]
    rw [hpi]
    ring
  rw [hconst] at hlim_rem
  have hlim_rhs :
      Tendsto (fun m : ℕ ↦
          1 / 2 * (16 - hypergeomBracket [3 / 2, 3 / 2, 3 / 2, 3 / 2] [2, 2, 2, 2] (m : ℝ) *
            (8 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 13)))
        atTop (𝓝 (1 / 2 * (16 - 128 / Real.pi ^ 2))) :=
    (tendsto_const_nhds.sub hlim_rem).const_mul (1 / 2)
  have hsum : Summable (F (1 / 2) 0 (3 / 2)) := summable_F (by norm_num)
  have hlim_lhs :
      Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), F (1 / 2) 0 (3 / 2) k) atTop
        (𝓝 (f (1 / 2) 0 (3 / 2))) := by
    rw [f_def]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have heq_sum (m : ℕ) :
      ∑ k ∈ Finset.range (m + 1), F (1 / 2) 0 (3 / 2) k =
        1 / 2 * (16 - hypergeomBracket [3 / 2, 3 / 2, 3 / 2, 3 / 2] [2, 2, 2, 2] (m : ℝ) *
          (8 * (m : ℝ) ^ 2 + 20 * (m : ℝ) + 13)) := by
    rw [← partialSum_guillera_seed m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [F_def, show (1 : ℝ) + 3 / 2 - 1 / 2 = 2 by norm_num,
      show (k : ℝ) + 0 = (k : ℝ) by ring]
    ring
  have hres := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun m ↦ (heq_sum m).symm)
  rw [hres]
  ring

private lemma f_half_zero_succ {n : ℝ} (hn : 1 / 2 < n) :
    f (1 / 2) 0 (n + 1) =
      -((2 * n - 1) * (2 * n + 1) ^ 4) / (8 * n ^ 5) *
        (f (1 / 2) 0 n - (10 * n ^ 2 - 6 * n + 1) / (4 * (2 * n - 1))) := by
  have ha : (1 / 2 : ℝ) < (2 * n + 1) / 4 := by linarith
  have hGhalf : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGab : Real.Gamma (1 / 2 + 0 : ℝ) ≠ 0 := by simpa using hGhalf
  have hGna : Real.Gamma (1 + n - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hrec := f_add_one_eq_r₁_add_r₂_mul ha hGab hGna
  rw [r₁_def, r₂_def, G_def, p₁_def, p₂_def, hypergeomBracket_four_four] at hrec
  simp only [Nat.cast_zero, add_zero, pochhammer_zero_of_ne_zero hGhalf,
    pochhammer_zero_of_ne_zero hGna, one_pow, div_one, one_mul, mul_zero, zero_mul,
    zero_pow two_ne_zero, add_zero, sub_zero] at hrec
  have hr1 :
      -((1 / 2 - n - 1) ^ 4 * (10 * (1 / 2) ^ 2 - 14 * (1 / 2) * n - 6 * (1 / 2) +
          5 * n ^ 2 + 4 * n + 1)) /
        (2 * (4 * (1 / 2) - 2 * n - 1) * (1 / 2 - n - 1) ^ 4) =
        (10 * n ^ 2 - 6 * n + 1) / (4 * (2 * n - 1)) := by
    have h2n1 : 2 * n - 1 ≠ 0 := by linarith
    have h2np1 : 2 * n + 1 ≠ 0 := by linarith
    rw [show (4 * (1 / 2 : ℝ) - 2 * n - 1) = -(2 * n - 1) by ring,
      show (1 / 2 - n - 1 : ℝ) = -(2 * n + 1) / 2 by ring]
    field_simp
    ring
  have hr2 :
      -(2 * (1 / 2) - n - 1) ^ 5 /
        (2 * (4 * (1 / 2) - 2 * n - 1) * (1 / 2 - n - 1) ^ 4) =
        -(8 * n ^ 5) / ((2 * n - 1) * (2 * n + 1) ^ 4) := by
    have h2n1 : 2 * n - 1 ≠ 0 := by linarith
    have h2np1 : 2 * n + 1 ≠ 0 := by linarith
    rw [show (4 * (1 / 2 : ℝ) - 2 * n - 1) = -(2 * n - 1) by ring,
      show (1 / 2 - n - 1 : ℝ) = -(2 * n + 1) / 2 by ring,
      show (2 * (1 / 2 : ℝ) - n - 1) = -n by ring]
    field_simp
    ring
  rw [hr1, hr2] at hrec
  have hn0 : n ≠ 0 := by linarith
  have h2n1 : 2 * n - 1 ≠ 0 := by linarith
  have h2np1 : 2 * n + 1 ≠ 0 := by linarith
  rw [hrec]
  field_simp
  ring

/-- Shifted seed evaluation `f (1 / 2) 0 (5 / 2)` via `f_add_one_eq_r₁_add_r₂_mul`. -/
theorem f_half_zero_five_halves :
    f (1 / 2) 0 (5 / 2) = 131072 / (243 * Real.pi ^ 2) - 1408 / 27 := by
  have h := f_half_zero_succ (n := 3 / 2) (by norm_num)
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, f_half_zero_three_halves] at h
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

/-- Shifted seed evaluation `f (1 / 2) 0 (7 / 2)` via `f_add_one_eq_r₁_add_r₂_mul`. -/
theorem f_half_zero_seven_halves :
    f (1 / 2) 0 (7 / 2) = 45768 / 125 - 33554432 / (9375 * Real.pi ^ 2) := by
  have h := f_half_zero_succ (n := 5 / 2) (by norm_num)
  rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num, f_half_zero_five_halves] at h
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

/-- Shifted seed evaluation `f (1 / 2) 0 (9 / 2)` via `f_add_one_eq_r₁_add_r₂_mul`. -/
theorem f_half_zero_nine_halves :
    f (1 / 2) 0 (9 / 2) = 1099511627776 / (52521875 * Real.pi ^ 2) - 90748928 / 42875 := by
  have h := f_half_zero_succ (n := 7 / 2) (by norm_num)
  rw [show (7 / 2 : ℝ) + 1 = 9 / 2 by norm_num, f_half_zero_seven_halves] at h
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

/-- Shifted seed evaluation `f (1 / 2) 0 (11 / 2)` via `f_add_one_eq_r₁_add_r₂_mul`. -/
theorem f_half_zero_eleven_halves :
    f (1 / 2) 0 (11 / 2) =
      2875588280 / 250047 - 562949953421312 / (4962182715 * Real.pi ^ 2) := by
  have h := f_half_zero_succ (n := 9 / 2) (by norm_num)
  rw [show (9 / 2 : ℝ) + 1 = 11 / 2 by norm_num, f_half_zero_nine_halves] at h
  rw [h]
  field_simp [Real.pi_ne_zero]
  ring

private lemma seed2_poly_step (x : ℝ) :
    (2 * x + 5) ^ 4 * (64 * x ^ 6 + 480 * x ^ 5 + 1480 * x ^ 4 + 2400 * x ^ 3 +
        2160 * x ^ 2 + 1024 * x + 200) -
      16 * (1 + x) ^ 4 * (5 / 2 + 2 * (x + 1)) =
      16 * (1 + x) ^ 4 * (64 * (x + 1) ^ 6 + 480 * (x + 1) ^ 5 + 1480 * (x + 1) ^ 4 +
        2400 * (x + 1) ^ 3 + 2160 * (x + 1) ^ 2 + 1024 * (x + 1) + 200) := by
  ring

private lemma seed2_combine_alg (A B x : ℝ) (hB : B ≠ 0) (hx : 5 / 2 + x ≠ 0) :
    (405 / 2 - A ^ 4 / B ^ 4 * (64 * x ^ 6 + 480 * x ^ 5 + 1480 * x ^ 4 + 2400 * x ^ 3 +
        2160 * x ^ 2 + 1024 * x + 200)) +
      ((1 + x) * A) ^ 4 / ((5 / 2 + x) * B) ^ 4 * (5 / 2 + 2 * (x + 1)) =
      405 / 2 - ((1 + x) * A) ^ 4 / ((5 / 2 + x) * B) ^ 4 *
        (64 * (x + 1) ^ 6 + 480 * (x + 1) ^ 5 + 1480 * (x + 1) ^ 4 + 2400 * (x + 1) ^ 3 +
          2160 * (x + 1) ^ 2 + 1024 * (x + 1) + 200) := by
  have hp := seed2_poly_step x
  have h2x5 : 2 * x + 5 ≠ 0 := by intro h; exact hx (by linarith)
  rw [show (5 / 2 + x : ℝ) = (2 * x + 5) / 2 by ring]
  field_simp
  linear_combination -A ^ 4 * hp

/-- Closed-form partial sums for `(a, b, n) = (1, 0, 5 / 2)`. -/
theorem partialSum_one_zero_five_halves (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), F 1 0 (5 / 2) k =
      405 / 2 - hypergeomBracket [1, 1, 1, 1] [5 / 2, 5 / 2, 5 / 2, 5 / 2] (m : ℝ) *
        (64 * (m : ℝ) ^ 6 + 480 * (m : ℝ) ^ 5 + 1480 * (m : ℝ) ^ 4 + 2400 * (m : ℝ) ^ 3 +
          2160 * (m : ℝ) ^ 2 + 1024 * (m : ℝ) + 200) := by
  induction m with
  | zero =>
    have hG1 : Real.Gamma (1 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG5 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, F_def, add_zero,
      show (1 : ℝ) + 5 / 2 - 1 = 5 / 2 by norm_num, hypergeomBracket_four_four,
      pochhammer_zero_of_ne_zero hG1, pochhammer_zero_of_ne_zero hG5]
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, F_def, show (1 : ℝ) + 5 / 2 - 1 = 5 / 2 by norm_num,
      Nat.cast_succ, add_zero, mul_zero, add_zero, hypergeomBracket_four_four,
      hypergeomBracket_four_four]
    rw [pochhammer_add_one_right 1 (m : ℝ) (by positivity)]
    rw [pochhammer_add_one_right (5 / 2) (m : ℝ) (by positivity)]
    have hB : pochhammer (5 / 2) (m : ℝ) ≠ 0 :=
      (pochhammer_pos (by positivity) (by positivity)).ne'
    exact seed2_combine_alg (pochhammer 1 (m : ℝ)) (pochhammer (5 / 2) (m : ℝ)) (m : ℝ)
      hB (by positivity)

/-- Closed-form seed evaluation `f 1 0 (5 / 2) = 405 / 2 - 81 * π² / 4`. -/
theorem f_one_zero_five_halves : f 1 0 (5 / 2) = 405 / 2 - 81 * Real.pi ^ 2 / 4 := by
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * √Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * √Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]
    ring
  have hG1 : Real.Gamma (1 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hP :
      Tendsto (fun m : ℕ ↦
          (64 * (m : ℝ) ^ 6 + 480 * (m : ℝ) ^ 5 + 1480 * (m : ℝ) ^ 4 + 2400 * (m : ℝ) ^ 3 +
            2160 * (m : ℝ) ^ 2 + 1024 * (m : ℝ) + 200) / (m : ℝ) ^ (4 * ((5 / 2 : ℝ) - 1)))
        atTop (𝓝 64) := by
    have hinv :
        Tendsto (fun m : ℕ ↦
            64 + 480 * (m : ℝ)⁻¹ + 1480 * (m : ℝ)⁻¹ ^ 2 + 2400 * (m : ℝ)⁻¹ ^ 3 +
              2160 * (m : ℝ)⁻¹ ^ 4 + 1024 * (m : ℝ)⁻¹ ^ 5 + 200 * (m : ℝ)⁻¹ ^ 6)
          atTop
          (𝓝 (64 + 480 * 0 + 1480 * 0 ^ 2 + 2400 * 0 ^ 3 +
            2160 * 0 ^ 4 + 1024 * 0 ^ 5 + 200 * 0 ^ 6)) :=
      ((((((tendsto_const_nhds.add (tendsto_natCast_inv.const_mul 480)).add
        ((tendsto_natCast_inv.pow 2).const_mul 1480)).add
        ((tendsto_natCast_inv.pow 3).const_mul 2400)).add
        ((tendsto_natCast_inv.pow 4).const_mul 2160)).add
        ((tendsto_natCast_inv.pow 5).const_mul 1024)).add
        ((tendsto_natCast_inv.pow 6).const_mul 200))
    simp only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_pow (by decide : 6 ≠ 0)] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    rw [show (4 * ((5 / 2 : ℝ) - 1) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hlim_rem :
      Tendsto (fun m : ℕ ↦
          hypergeomBracket [1, 1, 1, 1] [5 / 2, 5 / 2, 5 / 2, 5 / 2] (m : ℝ) *
            (64 * (m : ℝ) ^ 6 + 480 * (m : ℝ) ^ 5 + 1480 * (m : ℝ) ^ 4 + 2400 * (m : ℝ) ^ 3 +
              2160 * (m : ℝ) ^ 2 + 1024 * (m : ℝ) + 200))
        atTop (𝓝 ((Real.Gamma (5 / 2) / Real.Gamma 1) ^ 4 * 64)) :=
    tendsto_hypergeomBracket_four_four_mul_poly hG1 (by norm_num) hP
  have hconst : (Real.Gamma (5 / 2) / Real.Gamma 1) ^ 4 * 64 = 81 * Real.pi ^ 2 / 4 := by
    rw [Real.Gamma_one, hG52, div_one]
    have hpi : √Real.pi ^ 4 = Real.pi ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_nonneg]
    rw [mul_pow, hpi]
    ring
  rw [hconst] at hlim_rem
  have hlim_rhs :
      Tendsto (fun m : ℕ ↦
          405 / 2 - hypergeomBracket [1, 1, 1, 1] [5 / 2, 5 / 2, 5 / 2, 5 / 2] (m : ℝ) *
            (64 * (m : ℝ) ^ 6 + 480 * (m : ℝ) ^ 5 + 1480 * (m : ℝ) ^ 4 + 2400 * (m : ℝ) ^ 3 +
              2160 * (m : ℝ) ^ 2 + 1024 * (m : ℝ) + 200))
        atTop (𝓝 (405 / 2 - 81 * Real.pi ^ 2 / 4)) :=
    tendsto_const_nhds.sub hlim_rem
  have hsum : Summable (F 1 0 (5 / 2)) := summable_F (by norm_num)
  have hlim_lhs :
      Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), F 1 0 (5 / 2) k) atTop
        (𝓝 (f 1 0 (5 / 2))) := by
    rw [f_def]
    exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr fun m ↦ (partialSum_one_zero_five_halves m).symm)

/-- Shifted seed evaluation `f 1 1 (5 / 2) = 200 - 81 * π² / 4` (`main.tex:706-717`). -/
theorem f_one_one_five_halves : f 1 1 (5 / 2) = 200 - 81 * Real.pi ^ 2 / 4 := by
  have h := f_b_succ (a := 1) (b := 0) (n := 5 / 2) (by norm_num)
  rw [zero_add, f_one_zero_five_halves] at h
  have hF0 : F 1 0 (5 / 2) 0 = 5 / 2 := by
    have hG1 : Real.Gamma (1 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG5 : Real.Gamma (5 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    rw [F_def, hypergeomBracket_four_four]
    simp only [Nat.cast_zero, add_zero, show (1 : ℝ) + 5 / 2 - 1 = 5 / 2 by norm_num,
      pochhammer_zero_of_ne_zero hG1, pochhammer_zero_of_ne_zero hG5]
    norm_num
  rw [h, hF0]
  ring

/-- Apéry zeta seed evaluation `f 1 0 2 = 2 * ζ(3)` (`main.tex:696-702`). -/
theorem f_one_zero_two : f 1 0 2 = 2 * (riemannZeta 3).re := by
  have hterm (k : ℕ) : F 1 0 2 k = 2 * (1 / ((k : ℝ) + 1) ^ 3) := by
    rw [F_eq, show (1 : ℝ) + 2 - 1 = 2 by norm_num, add_zero, mul_zero, add_zero]
    have hrel : (1 + (k : ℝ)) * pochhammer 1 (k : ℝ) = pochhammer 2 (k : ℝ) := by
      have hR := pochhammer_add_one_right 1 (k : ℝ) (by positivity)
      have hL := pochhammer_add_one_left 1 (k : ℝ)
      rw [show (1 : ℝ) + 1 = 2 by norm_num, one_mul] at hL
      linarith
    have hden : pochhammer 2 (k : ℝ) ≠ 0 := (pochhammer_pos (by positivity) (by positivity)).ne'
    have hratio : pochhammer 1 (k : ℝ) / pochhammer 2 (k : ℝ) = 1 / ((k : ℝ) + 1) := by
      rw [div_eq_div_iff hden (by positivity)]
      linarith
    rw [← div_pow, hratio]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [f_def]
  simp_rw [hterm]
  rw [tsum_mul_left, Harmonic.tsum_one_div_nat_add_one_pow (n := 3) (by decide)]
  norm_num

/-- Odd-harmonic Apéry zeta seed evaluation `f (1 / 2) 0 1 = 7 / 8 * ζ(3)`
(`main.tex:703-705`). -/
theorem f_half_zero_one : f (1 / 2) 0 1 = 7 / 8 * (riemannZeta 3).re := by
  have hterm (k : ℕ) : F (1 / 2) 0 1 k = 1 / (2 * (k : ℝ) + 1) ^ 3 := by
    rw [F_eq, show (1 : ℝ) + 1 - 1 / 2 = 3 / 2 by norm_num, add_zero, mul_zero, add_zero]
    have hrel : (2 * (k : ℝ) + 1) * pochhammer (1 / 2) (k : ℝ) = pochhammer (3 / 2) (k : ℝ) := by
      have hR := pochhammer_add_one_right (1 / 2) (k : ℝ) (by positivity)
      have hL := pochhammer_add_one_left (1 / 2) (k : ℝ)
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hL
      linarith
    have hden : pochhammer (3 / 2) (k : ℝ) ≠ 0 :=
      (pochhammer_pos (by positivity) (by positivity)).ne'
    have hratio :
        pochhammer (1 / 2) (k : ℝ) / pochhammer (3 / 2) (k : ℝ) = 1 / (2 * (k : ℝ) + 1) := by
      rw [div_eq_div_iff hden (by positivity)]
      linarith
    rw [← div_pow, hratio]
    have hk2 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [f_def]
  simp_rw [hterm]
  rw [Harmonic.tsum_one_div_two_mul_add_one_pow (n := 3) (by decide)]
  norm_num

end Papers.arxiv_2502_15249
