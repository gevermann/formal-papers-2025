module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.PrefactorSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading Local Laurent Expansions and Cubic Cancellation Near `z_s`

This module formalizes the leading local expansions `U₁(z_s + Δ) = -i β² / (2 Δ²) + O(1)` and
`U₂(z_s + Δ) = 3π β² / Δ² + O(1)` (`\eqref{e:Uasymp}`), together with the exact cubic cancellation
`(U₂ - 6π i U₁)(z_s + Δ) = (4i / (5 β³)) Δ³ + O(Δ⁵)` (`\eqref{e:localU}`).

## Main declarations

- `prefactorU1C_laurent_near_singularity`, `prefactorU2C_laurent_near_singularity`: local
  expansions `U₁(z_s + Δ) = -i β² / (2 Δ²) + O(1)` and `U₂(z_s + Δ) = 3π β² / Δ² + O(1)`
  (`\eqref{e:Uasymp}`, line 313).
- `prefactorCombo_laurent_cubic`: cubic local asymptotics `(U₂ - 6π i U₁)(z_s + Δ) =
  (4i / (5 β³)) Δ³ + O(Δ⁵)` (`\eqref{e:localU}`, lines 320–328).

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1
  (`\eqref{e:Uasymp}`–`\eqref{e:localU}`, lines 311–328).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- Local Laurent expansion of `U₁` near `z_s = i β π / 2` (`\eqref{e:Uasymp}`, line 313):
`U₁(z_s + Δ) = -i β² / (2 Δ²) + O(1)` as `Δ → 0`. -/
theorem prefactorU1C_laurent_near_singularity {μ : ℝ} (hμ : -1 / 4 < μ) :
    (fun Δ : ℂ ↦ prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) -
      (-(Complex.I * (beta μ : ℂ) ^ 2) / (2 * Δ ^ 2))) =O[nhds 0]
      fun _ : ℂ ↦ (1 : ℝ) := by
  let b : ℂ := (beta μ : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  let C : ℝ := 4
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_norm_div_le_half b] with Δ hδ_le
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, prefactorU1C_at_singularity_add hμ]
    simp only [zero_div, Complex.sinh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, div_zero, sub_self, norm_zero, norm_one]
    norm_num [C]
  · set δ : ℂ := Δ / b
    have hδ0 : δ ≠ 0 := div_ne_zero hΔ0 hb
    have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
    have hδ1 : ‖δ‖ ≤ 1 := by linarith
    have hlow := sinh_lower_of_norm_le_half hδ_le
    have hsh_ne : Complex.sinh δ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hΔ_eq : Δ = b * δ := by
      dsimp [δ]
      field_simp
    have hident : prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) -
        (-(Complex.I * b ^ 2) / (2 * Δ ^ 2)) =
        -(Complex.I / 2) *
          ((δ ^ 2 * (Complex.cosh δ - 1) - (Complex.sinh δ - δ) * (Complex.sinh δ + δ)) /
            (δ ^ 2 * (Complex.sinh δ) ^ 2)) := by
      rw [prefactorU1C_at_singularity_add hμ]
      change -(Complex.I * Complex.cosh δ) / (2 * (Complex.sinh δ) ^ 2) -
          (-(Complex.I * b ^ 2) / (2 * Δ ^ 2)) = _
      rw [hΔ_eq]
      field_simp
      ring
    have hcosh_le : ‖Complex.cosh δ - 1‖ ≤ ‖δ‖ ^ 2 := by
      have hc := norm_cosh_sub_quad_le hδ1
      have h1 : ‖Complex.cosh δ - 1‖ ≤
          ‖Complex.cosh δ - (1 + δ ^ 2 / 2)‖ + ‖δ ^ 2 / 2‖ := by
        convert norm_add_le (Complex.cosh δ - (1 + δ ^ 2 / 2)) (δ ^ 2 / 2) using 2
        ring
      have h2 : ‖δ ^ 2 / 2‖ = ‖δ‖ ^ 2 / 2 := by rw [norm_div, norm_pow]; norm_num
      have hsq_nn : 0 ≤ ‖δ‖ ^ 2 := sq_nonneg _
      have hsq_le : ‖δ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg δ, hδ1]
      have h42 : ‖δ‖ ^ 4 ≤ ‖δ‖ ^ 2 := by nlinarith [sq_nonneg ‖δ‖]
      linarith
    have hsh_err : ‖Complex.sinh δ - δ‖ ≤ (2 / 9 : ℝ) * ‖δ‖ ^ 3 := norm_sinh_sub_self_le hδ1
    have hsh_up : ‖Complex.sinh δ + δ‖ ≤ 3 * ‖δ‖ := by
      have htri : ‖Complex.sinh δ + δ‖ ≤ ‖Complex.sinh δ - δ‖ + ‖2 * δ‖ := by
        convert norm_add_le (Complex.sinh δ - δ) (2 * δ) using 2
        ring
      have h2n : ‖2 * δ‖ = 2 * ‖δ‖ := by rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hsq_le : ‖δ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg δ, hδ1]
      have h31 : ‖δ‖ ^ 3 ≤ ‖δ‖ := by nlinarith [norm_nonneg δ]
      linarith
    have hnum_le : ‖δ ^ 2 * (Complex.cosh δ - 1) - (Complex.sinh δ - δ) * (Complex.sinh δ + δ)‖ ≤
        (1 + (2 / 3 : ℝ)) * ‖δ‖ ^ 4 := by
      calc
        ‖δ ^ 2 * (Complex.cosh δ - 1) - (Complex.sinh δ - δ) * (Complex.sinh δ + δ)‖ ≤
            ‖δ‖ ^ 2 * ‖Complex.cosh δ - 1‖ + ‖Complex.sinh δ - δ‖ * ‖Complex.sinh δ + δ‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
        _ ≤ ‖δ‖ ^ 2 * (‖δ‖ ^ 2) + ((2 / 9 : ℝ) * ‖δ‖ ^ 3) * (3 * ‖δ‖) := by gcongr
        _ = (1 + (2 / 3 : ℝ)) * ‖δ‖ ^ 4 := by ring
    have hden_ge : (1 / 4 : ℝ) * ‖δ‖ ^ 4 ≤ ‖δ ^ 2 * (Complex.sinh δ) ^ 2‖ := by
      rw [norm_mul, norm_pow, norm_pow]
      calc
        (1 / 4 : ℝ) * ‖δ‖ ^ 4 = ‖δ‖ ^ 2 * ((1 / 2 : ℝ) * ‖δ‖) ^ 2 := by ring
        _ ≤ ‖δ‖ ^ 2 * ‖Complex.sinh δ‖ ^ 2 := by gcongr
    have hden_pos : (0 : ℝ) < (1 / 4 : ℝ) * ‖δ‖ ^ 4 := by positivity
    have hpref_norm : ‖-(Complex.I / 2)‖ = 1 / 2 := by
      rw [norm_neg, norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hratio : ‖δ ^ 2 * (Complex.cosh δ - 1) - (Complex.sinh δ - δ) * (Complex.sinh δ + δ)‖ /
        ‖δ ^ 2 * (Complex.sinh δ) ^ 2‖ ≤ 4 * (1 + (2 / 3 : ℝ)) := by
      calc
        _ ≤ ((1 + (2 / 3 : ℝ)) * ‖δ‖ ^ 4) / ((1 / 4 : ℝ) * ‖δ‖ ^ 4) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
        _ = 4 * (1 + (2 / 3 : ℝ)) := by field_simp
    have hconst : (1 / 2 : ℝ) * (4 * (1 + (2 / 3 : ℝ))) ≤ C := by norm_num [C]
    rw [hident, norm_mul, hpref_norm, norm_one, mul_one]
    calc
      (1 / 2 : ℝ) *
          ‖(δ ^ 2 * (Complex.cosh δ - 1) - (Complex.sinh δ - δ) * (Complex.sinh δ + δ)) /
            (δ ^ 2 * (Complex.sinh δ) ^ 2)‖ =
        (1 / 2 : ℝ) * (‖δ ^ 2 * (Complex.cosh δ - 1) -
            (Complex.sinh δ - δ) * (Complex.sinh δ + δ)‖ / ‖δ ^ 2 * (Complex.sinh δ) ^ 2‖) := by
          rw [norm_div]
      _ ≤ (1 / 2 : ℝ) * (4 * (1 + (2 / 3 : ℝ))) := by gcongr
      _ ≤ C := hconst

private lemma prefactorCombo_poly_rem (δ : ℂ) :
    (6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ) +
        (4 / 5 : ℂ) * δ ^ 5 =
      (6 * δ * (Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24)) -
          (Complex.cosh (2 * δ) - (1 + (2 * δ) ^ 2 / 2 + (2 * δ) ^ 4 / 24)) *
            Complex.sinh δ -
          (6 + 2 * δ ^ 2 + (2 / 3 : ℂ) * δ ^ 4) *
            (Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120))) -
        (23 / 180 : ℂ) * δ ^ 7 - (1 / 180 : ℂ) * δ ^ 9 := by
  ring

private lemma prefactorCombo_rem_bound {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖(6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ) +
        (4 / 5 : ℂ) * δ ^ 5‖ ≤ 2 * ‖δ‖ ^ 7 := by
  have hδ1 : ‖δ‖ ≤ 1 := by linarith
  have h2δ1 : ‖2 * δ‖ ≤ 1 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith
  have hP1 := norm_cosh_sub_quartic_le hδ1
  have hP2 : ‖Complex.cosh (2 * δ) - (1 + (2 * δ) ^ 2 / 2 + (2 * δ) ^ 4 / 24)‖ ≤
      (1 / 500 : ℝ) * (2 * ‖δ‖) ^ 6 := by
    have h := norm_cosh_sub_quartic_le h2δ1
    rwa [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
  have hQ1 := norm_sinh_sub_quintic_le hδ1
  have hsh_up := norm_sinh_le_two_mul hδ1
  have hpoly : ‖6 + 2 * δ ^ 2 + (2 / 3 : ℂ) * δ ^ 4‖ ≤ 9 := by
    have h2 : ‖δ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg δ) hδ1
    have h4 : ‖δ‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg δ) hδ1
    calc
      ‖6 + 2 * δ ^ 2 + (2 / 3 : ℂ) * δ ^ 4‖ ≤
          ‖(6 : ℂ) + 2 * δ ^ 2‖ + ‖(2 / 3 : ℂ) * δ ^ 4‖ := norm_add_le _ _
      _ ≤ (‖(6 : ℂ)‖ + ‖2 * δ ^ 2‖) + ‖(2 / 3 : ℂ) * δ ^ 4‖ := by gcongr; exact norm_add_le _ _
      _ = 6 + 2 * ‖δ‖ ^ 2 + (2 / 3 : ℝ) * ‖δ‖ ^ 4 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num,
          show ‖(2 : ℂ)‖ = 2 by norm_num, show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]
      _ ≤ 9 := by linarith
  have h97 : ‖δ‖ ^ 9 ≤ ‖δ‖ ^ 7 := by
    have h2 : ‖δ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg δ) hδ1
    have h7 : 0 ≤ ‖δ‖ ^ 7 := by positivity
    nlinarith
  rw [prefactorCombo_poly_rem]
  calc
    ‖(_ - _ - _) - (23 / 180 : ℂ) * δ ^ 7 - (1 / 180 : ℂ) * δ ^ 9‖ ≤
        (‖(_ - _ - _)‖ + ‖(23 / 180 : ℂ) * δ ^ 7‖) + ‖(1 / 180 : ℂ) * δ ^ 9‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ ((‖6 * δ * (Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24)) -
            (Complex.cosh (2 * δ) - (1 + (2 * δ) ^ 2 / 2 + (2 * δ) ^ 4 / 24)) *
              Complex.sinh δ‖ +
          ‖(6 + 2 * δ ^ 2 + (2 / 3 : ℂ) * δ ^ 4) *
            (Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120))‖) +
          (23 / 180 : ℝ) * ‖δ‖ ^ 7) + (1 / 180 : ℝ) * ‖δ‖ ^ 9 := by
      gcongr
      · exact norm_sub_le _ _
      · rw [norm_mul, norm_pow, show ‖(23 / 180 : ℂ)‖ = 23 / 180 by norm_num]
      · rw [norm_mul, norm_pow, show ‖(1 / 180 : ℂ)‖ = 1 / 180 by norm_num]
    _ ≤ (((6 * ‖δ‖ * ((1 / 500 : ℝ) * ‖δ‖ ^ 6) +
            ((1 / 500 : ℝ) * (2 * ‖δ‖) ^ 6) * (2 * ‖δ‖)) +
          9 * ((1 / 4000 : ℝ) * ‖δ‖ ^ 7)) + (23 / 180 : ℝ) * ‖δ‖ ^ 7) +
        (1 / 180 : ℝ) * ‖δ‖ ^ 7 := by
      gcongr
      · refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, show ‖(6 : ℂ)‖ = 6 by norm_num]
        gcongr
      · rw [norm_mul]
        gcongr
    _ ≤ 2 * ‖δ‖ ^ 7 := by
      have hpow7 : 0 ≤ ‖δ‖ ^ 7 := by positivity
      nlinarith

private lemma prefactorCombo_num_bound {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ +
        (4 / 5 : ℂ) * δ ^ 5 + (4 / 5 : ℂ) * δ ^ 3 * ((Complex.sinh δ) ^ 2 - δ ^ 2)‖ ≤
      10 * ‖δ‖ ^ 7 := by
  have hδ1 : ‖δ‖ ≤ 1 := by linarith
  have hS2 : ‖(Complex.sinh δ) ^ 2 - δ ^ 2‖ ≤ 2 * ‖δ‖ ^ 4 := by
    have hfac : (Complex.sinh δ) ^ 2 - δ ^ 2 = (Complex.sinh δ - δ) * (Complex.sinh δ + δ) := by
      ring
    have hadd : ‖Complex.sinh δ + δ‖ ≤ 3 * ‖δ‖ := by
      calc
        ‖Complex.sinh δ + δ‖ ≤ ‖Complex.sinh δ‖ + ‖δ‖ := norm_add_le _ _
        _ ≤ 2 * ‖δ‖ + ‖δ‖ := by gcongr; exact norm_sinh_le_two_mul hδ1
        _ = 3 * ‖δ‖ := by ring
    rw [hfac, norm_mul]
    calc
      ‖Complex.sinh δ - δ‖ * ‖Complex.sinh δ + δ‖ ≤
          ((2 / 9 : ℝ) * ‖δ‖ ^ 3) * (3 * ‖δ‖) := by
        gcongr; exact norm_sinh_sub_self_le hδ1
      _ ≤ 2 * ‖δ‖ ^ 4 := by
        have : 0 ≤ ‖δ‖ ^ 4 := by positivity
        nlinarith
  calc
    _ ≤ ‖(6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ) +
          (4 / 5 : ℂ) * δ ^ 5‖ +
        ‖(4 / 5 : ℂ) * δ ^ 3 * ((Complex.sinh δ) ^ 2 - δ ^ 2)‖ := norm_add_le _ _
    _ ≤ 2 * ‖δ‖ ^ 7 + (4 / 5 : ℝ) * ‖δ‖ ^ 3 * (2 * ‖δ‖ ^ 4) := by
      gcongr
      · exact prefactorCombo_rem_bound hδ
      · rw [norm_mul, norm_mul, norm_pow, show ‖(4 / 5 : ℂ)‖ = 4 / 5 by norm_num]
        gcongr
    _ ≤ 10 * ‖δ‖ ^ 7 := by
      have : 0 ≤ ‖δ‖ ^ 7 := by positivity
      nlinarith

/-- Exact cancellation `(U₂ - 6π i U₁)(z_s + Δ) = (4i / (5 β³)) Δ³ + O(Δ⁵)` as `Δ → 0`
(`\eqref{e:Uasymp}`–`\eqref{e:localU}`, lines 313–328). -/
theorem prefactorCombo_laurent_cubic {μ : ℝ} (hμ : -1 / 4 < μ) :
    (fun Δ : ℂ ↦ (prefactorU2C μ (singularityPoint μ 0 true 0 + Δ) -
        6 * (Real.pi : ℂ) * Complex.I * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ)) -
      (4 * Complex.I / (5 * (beta μ : ℂ) ^ 3)) * Δ ^ 3) =O[nhds 0]
      fun Δ : ℂ ↦ Δ ^ 5 := by
  let b : ℂ := (beta μ : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  let C : ℝ := 4 * (10 / ‖b‖ ^ 5)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_norm_div_le_half b] with Δ hδ_le
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, prefactorCombo_at_singularity_add hμ]
    simp
  · set δ : ℂ := Δ / b
    have hδ0 : δ ≠ 0 := div_ne_zero hΔ0 hb
    have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
    have hlow := sinh_lower_of_norm_le_half hδ_le
    have hsh_ne : Complex.sinh δ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hlow; linarith
    have hΔ_eq : Δ = b * δ := by
      dsimp [δ]
      field_simp
    have hident :
        (prefactorU2C μ (singularityPoint μ 0 true 0 + Δ) -
          6 * (Real.pi : ℂ) * Complex.I * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ)) -
          (4 * Complex.I / (5 * b ^ 3)) * Δ ^ 3 =
        (-Complex.I) * ((6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ +
          (4 / 5 : ℂ) * δ ^ 5 + (4 / 5 : ℂ) * δ ^ 3 * ((Complex.sinh δ) ^ 2 - δ ^ 2)) /
          (Complex.sinh δ) ^ 2) := by
      rw [prefactorCombo_at_singularity_add hμ]
      change -Complex.I * (6 * δ * Complex.cosh δ -
          (Complex.cosh (2 * δ) + 5) * Complex.sinh δ) / (Complex.sinh δ) ^ 2 -
          (4 * Complex.I / (5 * b ^ 3)) * Δ ^ 3 = _
      rw [hΔ_eq]
      field_simp
      ring
    have hnum_le := prefactorCombo_num_bound hδ_le
    have hden_ge : (1 / 4 : ℝ) * ‖δ‖ ^ 2 ≤ ‖(Complex.sinh δ) ^ 2‖ := by
      rw [norm_pow]
      calc
        (1 / 4 : ℝ) * ‖δ‖ ^ 2 = ((1 / 2 : ℝ) * ‖δ‖) ^ 2 := by ring
        _ ≤ ‖Complex.sinh δ‖ ^ 2 := by gcongr
    have hden_pos : (0 : ℝ) < (1 / 4 : ℝ) * ‖δ‖ ^ 2 := by positivity
    rw [hident, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div]
    calc
      ‖6 * δ * Complex.cosh δ - (Complex.cosh (2 * δ) + 5) * Complex.sinh δ +
          (4 / 5 : ℂ) * δ ^ 5 + (4 / 5 : ℂ) * δ ^ 3 * ((Complex.sinh δ) ^ 2 - δ ^ 2)‖ /
          ‖(Complex.sinh δ) ^ 2‖ ≤
          (10 * ‖δ‖ ^ 7) / ((1 / 4 : ℝ) * ‖δ‖ ^ 2) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = 40 * ‖δ‖ ^ 5 := by field_simp; norm_num
      _ = C * ‖Δ ^ 5‖ := by
        dsimp [δ, C]
        rw [norm_pow, norm_div, div_pow]
        have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        field_simp
        ring

/-- Local Laurent expansion of `U₂` near `z_s = i β π / 2` (`\eqref{e:Uasymp}`, line 313):
`U₂(z_s + Δ) = 3π β² / Δ² + O(1)` as `Δ → 0`. -/
theorem prefactorU2C_laurent_near_singularity {μ : ℝ} (hμ : -1 / 4 < μ) :
    (fun Δ : ℂ ↦ prefactorU2C μ (singularityPoint μ 0 true 0 + Δ) -
      (3 * (Real.pi : ℂ) * (beta μ : ℂ) ^ 2 / Δ ^ 2)) =O[nhds 0]
      fun _ : ℂ ↦ (1 : ℝ) := by
  have h1 := (prefactorU1C_laurent_near_singularity hμ).const_mul_left
    (6 * (Real.pi : ℂ) * Complex.I)
  have h5_to_1 : (fun Δ : ℂ ↦ Δ ^ 5) =O[nhds 0] fun _ : ℂ ↦ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with Δ hΔ
    rw [mem_ball_zero_iff] at hΔ
    rw [norm_pow, norm_one, one_mul]
    exact pow_le_one₀ (norm_nonneg Δ) hΔ.le
  have h3_to_1 : (fun Δ : ℂ ↦ (4 * Complex.I / (5 * (beta μ : ℂ) ^ 3)) * Δ ^ 3) =O[nhds 0]
      fun _ : ℂ ↦ (1 : ℝ) := by
    have h3 : (fun Δ : ℂ ↦ Δ ^ 3) =O[nhds 0] fun _ : ℂ ↦ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with Δ hΔ
      rw [mem_ball_zero_iff] at hΔ
      rw [norm_pow, norm_one, one_mul]
      exact pow_le_one₀ (norm_nonneg Δ) hΔ.le
    exact h3.const_mul_left _
  have hcombo : (fun Δ : ℂ ↦ prefactorU2C μ (singularityPoint μ 0 true 0 + Δ) -
      6 * (Real.pi : ℂ) * Complex.I * prefactorU1C μ (singularityPoint μ 0 true 0 + Δ)) =O[nhds 0]
      fun _ : ℂ ↦ (1 : ℝ) := by
    have hsub := ((prefactorCombo_laurent_cubic hμ).trans h5_to_1).add h3_to_1
    convert hsub using 1
    ext Δ
    ring
  have hsum := hcombo.add h1
  convert hsum using 1
  ext Δ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpole : 6 * (Real.pi : ℂ) * Complex.I * (-(Complex.I * (beta μ : ℂ) ^ 2) / (2 * Δ ^ 2)) =
      3 * (Real.pi : ℂ) * (beta μ : ℂ) ^ 2 / Δ ^ 2 := by
    ring_nf
    rw [hI2]
    ring
  rw [← hpole]
  ring

end

end Papers.arxiv_2506_21120
