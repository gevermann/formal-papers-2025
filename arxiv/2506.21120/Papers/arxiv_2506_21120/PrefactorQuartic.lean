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
# Quartic Punctured-Neighborhood Laurent Expansion of `U₁`

This module formalizes the punctured-neighborhood quartic Laurent expansion
`U₁(z_s + Δ) = -i β² / (2 Δ²) - i / 12 + (7i / (240 β²)) Δ² + O(Δ⁴)` near `z_s = i β π / 2`.

## Main declarations

- `prefactorU1C_laurent_quartic`: punctured-neighborhood quartic Laurent expansion
  `U₁(z_s + Δ) = -i β² / (2 Δ²) - i / 12 + (7i / (240 β²)) Δ² + O(Δ⁴)` on `nhdsWithin 0 {0}ᶜ`.

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1
  (`\eqref{e:Uasymp}`–`\eqref{e:localU}`, lines 311–328).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

private lemma prefactorU1C_quartic_poly_rem (δ : ℂ) :
    δ ^ 2 * Complex.cosh δ - (1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) * (Complex.sinh δ) ^ 2 =
      δ ^ 2 * (Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24)) -
        (1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) *
          (Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120)) *
          (Complex.sinh δ + (δ + δ ^ 3 / 6 + δ ^ 5 / 120)) +
        ((1 / 108 : ℂ) * δ ^ 8 + (89 / 43200 : ℂ) * δ ^ 10 +
          (13 / 86400 : ℂ) * δ ^ 12 + (7 / 1728000 : ℂ) * δ ^ 14) := by
  ring

private lemma prefactorU1C_quartic_rem_bound {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖(1 / 108 : ℂ) * δ ^ 8 + (89 / 43200 : ℂ) * δ ^ 10 +
        (13 / 86400 : ℂ) * δ ^ 12 + (7 / 1728000 : ℂ) * δ ^ 14‖ ≤
      (1 / 20 : ℝ) * ‖δ‖ ^ 8 := by
  have htri :
      ‖(1 / 108 : ℂ) * δ ^ 8 + (89 / 43200 : ℂ) * δ ^ 10 +
          (13 / 86400 : ℂ) * δ ^ 12 + (7 / 1728000 : ℂ) * δ ^ 14‖ ≤
        ‖(1 / 108 : ℂ) * δ ^ 8‖ + ‖(89 / 43200 : ℂ) * δ ^ 10‖ +
          ‖(13 / 86400 : ℂ) * δ ^ 12‖ + ‖(7 / 1728000 : ℂ) * δ ^ 14‖ :=
    (norm_add_le _ _).trans
      (by gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _))
  have h8n : ‖(1 / 108 : ℂ) * δ ^ 8‖ = (1 / 108 : ℝ) * ‖δ‖ ^ 8 := by
    rw [norm_mul, norm_pow, show ‖(1 / 108 : ℂ)‖ = 1 / 108 by norm_num]
  have h10n : ‖(89 / 43200 : ℂ) * δ ^ 10‖ = (89 / 43200 : ℝ) * ‖δ‖ ^ 10 := by
    rw [norm_mul, norm_pow, show ‖(89 / 43200 : ℂ)‖ = 89 / 43200 by norm_num]
  have h12n : ‖(13 / 86400 : ℂ) * δ ^ 12‖ = (13 / 86400 : ℝ) * ‖δ‖ ^ 12 := by
    rw [norm_mul, norm_pow, show ‖(13 / 86400 : ℂ)‖ = 13 / 86400 by norm_num]
  have h14n : ‖(7 / 1728000 : ℂ) * δ ^ 14‖ = (7 / 1728000 : ℝ) * ‖δ‖ ^ 14 := by
    rw [norm_mul, norm_pow, show ‖(7 / 1728000 : ℂ)‖ = 7 / 1728000 by norm_num]
  rw [h8n, h10n, h12n, h14n] at htri
  have h10_8 : ‖δ‖ ^ 10 ≤ ‖δ‖ ^ 8 := pow_le_pow_of_le_one (norm_nonneg δ) hδ (by norm_num)
  have h12_8 : ‖δ‖ ^ 12 ≤ ‖δ‖ ^ 8 := pow_le_pow_of_le_one (norm_nonneg δ) hδ (by norm_num)
  have h14_8 : ‖δ‖ ^ 14 ≤ ‖δ‖ ^ 8 := pow_le_pow_of_le_one (norm_nonneg δ) hδ (by norm_num)
  have hpow8 : 0 ≤ ‖δ‖ ^ 8 := by positivity
  linarith

private lemma prefactorU1C_quartic_num_bound {δ : ℂ} (hδ : ‖δ‖ ≤ 1) :
    ‖δ ^ 2 * Complex.cosh δ - (1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) * (Complex.sinh δ) ^ 2‖ ≤
      ‖δ‖ ^ 8 := by
  have hP1 := norm_cosh_sub_quartic_le hδ
  have hQ1 := norm_sinh_sub_quintic_le hδ
  have hsh_up := norm_sinh_le_two_mul hδ
  have hS0 : ‖δ + δ ^ 3 / 6 + δ ^ 5 / 120‖ ≤ 2 * ‖δ‖ := by
    have htri : ‖δ + δ ^ 3 / 6 + δ ^ 5 / 120‖ ≤ ‖δ‖ + ‖δ ^ 3 / 6‖ + ‖δ ^ 5 / 120‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have h3 : ‖δ ^ 3 / 6‖ = ‖δ‖ ^ 3 / 6 := by
      rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
    have h5 : ‖δ ^ 5 / 120‖ = ‖δ‖ ^ 5 / 120 := by
      rw [norm_div, norm_pow, show ‖(120 : ℂ)‖ = 120 by norm_num]
    rw [h3, h5] at htri
    have h31 : ‖δ‖ ^ 3 ≤ ‖δ‖ := pow_le_of_le_one (norm_nonneg δ) hδ (by decide)
    have h51 : ‖δ‖ ^ 5 ≤ ‖δ‖ := pow_le_of_le_one (norm_nonneg δ) hδ (by decide)
    linarith [norm_nonneg δ]
  have hpoly : ‖1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4‖ ≤ 2 := by
    have htri : ‖1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4‖ ≤
        ‖(1 : ℂ)‖ + ‖δ ^ 2 / 6‖ + ‖(7 / 120 : ℂ) * δ ^ 4‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    have h1n : ‖(1 : ℂ)‖ = 1 := by norm_num
    have h2n : ‖δ ^ 2 / 6‖ = ‖δ‖ ^ 2 / 6 := by
      rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
    have h4n : ‖(7 / 120 : ℂ) * δ ^ 4‖ = (7 / 120 : ℝ) * ‖δ‖ ^ 4 := by
      rw [norm_mul, norm_pow, show ‖(7 / 120 : ℂ)‖ = 7 / 120 by norm_num]
    rw [h1n, h2n, h4n] at htri
    have h2 : ‖δ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg δ) hδ
    have h4 : ‖δ‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg δ) hδ
    linarith
  have hrem := prefactorU1C_quartic_rem_bound hδ
  rw [prefactorU1C_quartic_poly_rem]
  calc
    ‖_ + _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖δ ^ 2 * (Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24))‖ +
          ‖(1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) *
            (Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120)) *
            (Complex.sinh δ + (δ + δ ^ 3 / 6 + δ ^ 5 / 120))‖) +
        (1 / 20 : ℝ) * ‖δ‖ ^ 8 := by
      gcongr
      exact norm_sub_le _ _
    _ = (‖δ‖ ^ 2 * ‖Complex.cosh δ - (1 + δ ^ 2 / 2 + δ ^ 4 / 24)‖ +
          ‖1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4‖ *
            ‖Complex.sinh δ - (δ + δ ^ 3 / 6 + δ ^ 5 / 120)‖ *
            ‖Complex.sinh δ + (δ + δ ^ 3 / 6 + δ ^ 5 / 120)‖) +
        (1 / 20 : ℝ) * ‖δ‖ ^ 8 := by
      rw [norm_mul, norm_pow, norm_mul, norm_mul]
    _ ≤ (‖δ‖ ^ 2 * ((1 / 500 : ℝ) * ‖δ‖ ^ 6) +
          2 * ((1 / 4000 : ℝ) * ‖δ‖ ^ 7) * (2 * ‖δ‖ + 2 * ‖δ‖)) +
        (1 / 20 : ℝ) * ‖δ‖ ^ 8 := by
      gcongr
      exact (norm_add_le _ _).trans (by gcongr)
    _ = (27 / 500 : ℝ) * ‖δ‖ ^ 8 := by ring
    _ ≤ ‖δ‖ ^ 8 := by
      have hpow8 : 0 ≤ ‖δ‖ ^ 8 := by positivity
      linarith

/-- Punctured-neighborhood quartic Laurent expansion of `U₁` near `z_s = i β π / 2`:
`U₁(z_s + Δ) = -i β² / (2 Δ²) - i / 12 + (7i / (240 β²)) Δ² + O(Δ⁴)` as `Δ → 0`, `Δ ≠ 0`. -/
theorem prefactorU1C_laurent_quartic {μ : ℝ} (hμ : -1 / 4 < μ) :
    (fun Δ : ℂ ↦ prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) -
      (-(Complex.I * (beta μ : ℂ) ^ 2) / (2 * Δ ^ 2) - Complex.I / 12 +
        (7 * Complex.I / (240 * (beta μ : ℂ) ^ 2)) * Δ ^ 2)) =O[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      fun Δ : ℂ ↦ Δ ^ 4 := by
  let b : ℂ := (beta μ : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  let C : ℝ := 2 / ‖b‖ ^ 4
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_norm_div_le_half b] with Δ hδ_le hΔ_mem
  have hΔ0 : Δ ≠ 0 := by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hΔ_mem
    exact hΔ_mem
  set δ : ℂ := Δ / b
  have hδ0 : δ ≠ 0 := div_ne_zero hΔ0 hb
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
  have hδ1 : ‖δ‖ ≤ 1 := by linarith
  have hlow := sinh_lower_of_norm_le_half hδ_le
  have hsh_ne : Complex.sinh δ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlow; linarith
  have hΔ_eq : Δ = b * δ := by
    dsimp [δ]
    field_simp
  have hident :
      prefactorU1C μ (singularityPoint μ 0 true 0 + Δ) -
        (-(Complex.I * b ^ 2) / (2 * Δ ^ 2) - Complex.I / 12 +
          (7 * Complex.I / (240 * b ^ 2)) * Δ ^ 2) =
      -(Complex.I / 2) * ((δ ^ 2 * Complex.cosh δ -
        (1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) * (Complex.sinh δ) ^ 2) /
        (δ ^ 2 * (Complex.sinh δ) ^ 2)) := by
    rw [prefactorU1C_at_singularity_add hμ]
    change -(Complex.I * Complex.cosh δ) / (2 * (Complex.sinh δ) ^ 2) -
        (-(Complex.I * b ^ 2) / (2 * Δ ^ 2) - Complex.I / 12 +
          (7 * Complex.I / (240 * b ^ 2)) * Δ ^ 2) = _
    rw [hΔ_eq]
    field_simp
    ring
  have hM_bound := prefactorU1C_quartic_num_bound hδ1
  have hden_ge : (1 / 4 : ℝ) * ‖δ‖ ^ 4 ≤ ‖δ ^ 2 * (Complex.sinh δ) ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc
      (1 / 4 : ℝ) * ‖δ‖ ^ 4 = ‖δ‖ ^ 2 * ((1 / 2 : ℝ) * ‖δ‖) ^ 2 := by ring
      _ ≤ ‖δ‖ ^ 2 * ‖Complex.sinh δ‖ ^ 2 := by gcongr
  have hden_pos : (0 : ℝ) < (1 / 4 : ℝ) * ‖δ‖ ^ 4 := by positivity
  have hpref_norm : ‖-(Complex.I / 2)‖ = 1 / 2 := by
    rw [norm_neg, norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hratio : ‖δ ^ 2 * Complex.cosh δ -
      (1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) * (Complex.sinh δ) ^ 2‖ /
      ‖δ ^ 2 * (Complex.sinh δ) ^ 2‖ ≤ 4 * ‖δ‖ ^ 4 := by
    calc
      _ ≤ ‖δ‖ ^ 8 / ((1 / 4 : ℝ) * ‖δ‖ ^ 4) :=
        div_le_div₀ (by positivity) hM_bound hden_pos hden_ge
      _ = 4 * ‖δ‖ ^ 4 := by field_simp
  rw [hident, norm_mul, hpref_norm, norm_div]
  calc
    (1 / 2 : ℝ) * (‖δ ^ 2 * Complex.cosh δ -
        (1 + δ ^ 2 / 6 - (7 / 120 : ℂ) * δ ^ 4) * (Complex.sinh δ) ^ 2‖ /
        ‖δ ^ 2 * (Complex.sinh δ) ^ 2‖) ≤
      (1 / 2 : ℝ) * (4 * ‖δ‖ ^ 4) := by gcongr
    _ = C * ‖Δ ^ 4‖ := by
      dsimp [δ, C]
      rw [norm_pow, norm_div, div_pow]
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      field_simp
      ring

end

end Papers.arxiv_2506_21120
