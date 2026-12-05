module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Results
   on Logarithmic Coefficients for the Class of Bounded Turning Functions", arXiv:2502.02898v1,
   https://arxiv.org/abs/2502.02898v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02898.Defs
public import Papers.arxiv_2502_02898.LogarithmicFormulas

import PaperLib.Analysis.UnivalentFunctions.OhnoSugawa
import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Second Hankel Determinants and Inverse Logarithmic Coefficients for $\mathcal{BT}_{\mathfrak{B}}$

This module establishes the sharp upper bounds and extremal witnesses for:

1. The second Hankel determinant $H_{2,1}(F_f/2) = \gamma_1 \gamma_3 - \gamma_2^2$ of logarithmic
   coefficients for functions $f \in \mathcal{BT}_{\mathfrak{B}}$.
2. The first two inverse logarithmic coefficients $\Gamma_1$ and $\Gamma_2$ for functions
   $f \in \mathcal{BT}_{\mathfrak{B}}$.
3. The second Hankel determinant $H_{2,1}(F_{f^{-1}}/2) = \Gamma_1 \Gamma_3 - \Gamma_2^2$ of
   inverse logarithmic coefficients for functions $f \in \mathcal{BT}_{\mathfrak{B}}$.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Theorems 3.2, 4.1, and 4.2 in `arXiv:2502.02898v1`:

- `norm_logHankelTwoOne_le`, `norm_logHankelTwoOne_beanExtremal_two`: Theorem 3.2 (`Th-2.1`).
- `norm_invLogCoeff_one_le`, `norm_invLogCoeff_two_le`, `norm_invLogCoeff_one_beanExtremal_one`,
  `norm_invLogCoeff_two_beanExtremal_two`, `theorem_4_1`, `theorem_4_1_sharp`: Theorem 4.1.
- `norm_invLogHankelTwoOne_le`, `norm_invLogHankelTwoOne_beanExtremal_two`: Theorem 4.2.
-/

public section

namespace Papers.arxiv_2502_02898

open Complex

/-! ### Shared Rotation–Schur Parameterization and Hankel Bound Helper -/

private lemma exists_caratheodory_schur_of_isBeanBoundedTurning {f : ℂ → ℂ}
    (hf : IsBeanBoundedTurning f) :
    ∃ (u : ℂ) (t₁ : ℝ) (t₂ t₃ : ℂ),
      ‖u‖ = 1 ∧ 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧
      let c₁ : ℂ := 2 * (t₁ : ℂ)
      let c₂ : ℂ := 2 * (t₁ : ℂ) ^ 2 + 2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * t₂
      let c₃ : ℂ :=
        2 * (t₁ : ℂ) ^ 3 + 4 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) * t₂ -
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * (t₁ : ℂ) * t₂ ^ 2 +
          2 * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃
      u * taylorCoeffZero f 2 = c₁ / 8 ∧
      u ^ 2 * taylorCoeffZero f 3 = c₂ / 12 - 5 / 96 * c₁ ^ 2 ∧
      u ^ 3 * taylorCoeffZero f 4 = c₃ / 16 - 5 / 64 * c₁ * c₂ + 31 / 1536 * c₁ ^ 3 := by
  set a₂ : ℂ := taylorCoeffZero f 2
  set u : ℂ := if a₂ = 0 then 1 else ((‖a₂‖ : ℝ) : ℂ) / a₂
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a₂),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hg : IsBeanBoundedTurning (rotateFun u f) := hf.rotateFun hu
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := hf.isNormalizedAnalytic.differentiableOn
  have hg2 : taylorCoeffZero (rotateFun u f) 2 = u * a₂ := by
    simpa [a₂] using taylorCoeffZero_rotateFun hf_diff hu (n := 2) (by omega)
  have hg3 : taylorCoeffZero (rotateFun u f) 3 = u ^ 2 * taylorCoeffZero f 3 := by
    simpa using taylorCoeffZero_rotateFun hf_diff hu (n := 3) (by omega)
  have hg4 : taylorCoeffZero (rotateFun u f) 4 = u ^ 3 * taylorCoeffZero f 4 := by
    simpa using taylorCoeffZero_rotateFun hf_diff hu (n := 4) (by omega)
  have hua₂ : u * a₂ = ((‖a₂‖ : ℝ) : ℂ) := by
    dsimp only [u]
    split_ifs with h0
    · simp [h0]
    · exact div_mul_cancel₀ _ h0
  obtain ⟨p, hp, hp2, hp3, hp4, _⟩ := hg.exists_isNormalizedCaratheodory_coeffs
  have hp1_eq : deriv p 0 = ((8 * ‖a₂‖ : ℝ) : ℂ) := by
    have h1 : taylorCoeffZero p 1 = 8 * taylorCoeffZero (rotateFun u f) 2 := by
      linear_combination -8 * hp2
    rw [← taylorCoeffZero_one, h1, hg2, hua₂]
    push_cast
    ring
  have him : (deriv p 0).im = 0 := by rw [hp1_eq, ofReal_im]
  have hre : 0 ≤ (deriv p 0).re := by
    rw [hp1_eq, ofReal_re]
    positivity
  obtain ⟨t₁, t₂, t₃, _, ht₁0, ht₁1, ht₂, ht₃, _, hc1, hc2, hc3, _⟩ :=
    exists_coeff_one_to_four_repr_of_nonneg hp him hre
  refine ⟨u, t₁, t₂, t₃, hu, ht₁0, ht₁1, ht₂, ht₃, ?_, ?_, ?_⟩
  · rw [← hg2, hp2, hc1]
  · rw [← hg3, hp3, hc1, hc2]
  · rw [← hg4, hp4, hc1, hc2, hc3]

private lemma norm_hankel_schur_le {α β : ℝ} (hα0 : 0 ≤ α) (hα_le : α ≤ 256) (hβ0 : 0 ≤ β)
    (hcond : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ 32 - 36 * t + (4 + β / 16) * t ^ 2)
    (hpoly : ∀ t : ℝ, 0 < t → t < 1 →
      α * t ^ 4 + β * t ^ 2 * (1 - t ^ 2) + 32 * (8 + t ^ 2) * (1 - t ^ 2) ≤ 256)
    {t₁ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) {t₂ t₃ : ℂ} (ht₂ : ‖t₂‖ ≤ 1) (ht₃ : ‖t₃‖ ≤ 1) :
    ‖(1 / 36864 : ℂ) *
        (-(α : ℂ) * (t₁ : ℂ) ^ 4 -
          (β : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * ((1 - t₁ ^ 2 : ℝ) : ℂ) -
          32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * ((1 - t₁ ^ 2 : ℝ) : ℂ) +
          288 * (t₁ : ℂ) * t₃ * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
      1 / 144 := by
  rcases ht₁1.eq_or_lt with rfl | ht₁_lt
  · have hsimp :
        (1 / 36864 : ℂ) *
          (-(α : ℂ) * ((1 : ℝ) : ℂ) ^ 4 -
            (β : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * t₂ * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) -
            32 * t₂ ^ 2 * ((8 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) +
            288 * ((1 : ℝ) : ℂ) * t₃ * ((1 - (1 : ℝ) ^ 2 : ℝ) : ℂ) *
              ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)) =
        -((α / 36864 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsimp, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hα0 (by norm_num))]
    linarith
  rcases ht₁0.eq_or_lt with rfl | ht₁_pos
  · have hsimp :
        (1 / 36864 : ℂ) *
          (-(α : ℂ) * ((0 : ℝ) : ℂ) ^ 4 -
            (β : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * t₂ * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) -
            32 * t₂ ^ 2 * ((8 + (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) +
            288 * ((0 : ℝ) : ℂ) * t₃ * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) *
              ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)) =
        -(((1 / 144 : ℝ) : ℂ) * t₂ ^ 2) := by
      push_cast
      ring
    rw [hsimp, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 144)]
    have hsq : ‖t₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg t₂]
    nlinarith
  set s : ℝ := 1 - t₁ ^ 2
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith
  have h1t₂ : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith [norm_nonneg t₂]
  set A : ℝ := α * t₁ ^ 3 / (288 * s)
  set B : ℝ := β * t₁ / 288
  set C : ℝ := (8 + t₁ ^ 2) / (9 * t₁)
  have hA0 : 0 ≤ A := div_nonneg (by positivity) (by positivity)
  have hB0 : 0 ≤ B := div_nonneg (by positivity) (by norm_num)
  have hC0 : 0 ≤ C := div_nonneg (by positivity) (by positivity)
  have hscale : 0 < (1 / 128 : ℝ) * t₁ * s := by positivity
  have htri :
      ‖(1 / 36864 : ℂ) *
          (-(α : ℂ) * (t₁ : ℂ) ^ 4 -
            (β : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * (s : ℂ) -
            32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * (s : ℂ) +
            288 * (t₁ : ℂ) * t₃ * (s : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
        (1 / 128 : ℝ) * t₁ * s *
          (‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2)) := by
    have hquad_eq :
        -(α : ℂ) * (t₁ : ℂ) ^ 4 -
          (β : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * (s : ℂ) -
          32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * (s : ℂ) =
        -(((288 * t₁ * s : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2)) := by
      have ht₁_ne : (t₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht₁_pos.ne'
      have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs_pos.ne'
      dsimp only [A, B, C]
      push_cast
      field_simp [ht₁_ne, hs_ne]
      ring
    have hrem_eq :
        288 * (t₁ : ℂ) * t₃ * (s : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) =
          (((288 * t₁ * s : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)) * t₃ := by
      push_cast
      ring
    have hnorm_c : ‖(1 / 36864 : ℂ)‖ = (1 / 36864 : ℝ) := by norm_num
    have hnorm_fac : ‖((288 * t₁ * s : ℝ) : ℂ)‖ = 288 * t₁ * s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_mul, hnorm_c]
    have hsum_le :
        ‖-(α : ℂ) * (t₁ : ℂ) ^ 4 -
            (β : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * (s : ℂ) -
            32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * (s : ℂ) +
            288 * (t₁ : ℂ) * t₃ * (s : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)‖ ≤
          (288 * t₁ * s) * (‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2)) := by
      calc
        _ ≤ ‖-(α : ℂ) * (t₁ : ℂ) ^ 4 -
              (β : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * (s : ℂ) -
              32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * (s : ℂ)‖ +
            ‖288 * (t₁ : ℂ) * t₃ * (s : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = (288 * t₁ * s) * ‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ +
            (288 * t₁ * s) * (1 - ‖t₂‖ ^ 2) * ‖t₃‖ := by
          rw [hquad_eq, hrem_eq, norm_neg, norm_mul, norm_mul, norm_mul, hnorm_fac,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1t₂]
        _ ≤ (288 * t₁ * s) * ‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ +
            (288 * t₁ * s) * (1 - ‖t₂‖ ^ 2) * 1 := by
          gcongr
        _ = (288 * t₁ * s) *
            (‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2)) := by ring
    calc
      (1 / 36864 : ℝ) * _ ≤ (1 / 36864 : ℝ) *
          ((288 * t₁ * s) *
            (‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2))) := by gcongr
      _ = (1 / 128 : ℝ) * t₁ * s *
          (‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2)) := by ring
  have hbranch : 2 * (1 - |C|) ≤ |B| := by
    rw [abs_of_nonneg hB0, abs_of_nonneg hC0]
    have hdiff : B - 2 * (1 - C) = (32 - 36 * t₁ + (4 + β / 16) * t₁ ^ 2) / (18 * t₁) := by
      dsimp only [B, C]
      field_simp [ht₁_pos.ne']
      ring
    have hnn : 0 ≤ B - 2 * (1 - C) := by
      rw [hdiff]
      exact div_nonneg (hcond t₁ ht₁_pos ht₁_lt) (by positivity)
    linarith
  have hcks : ‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2) ≤ A + B + C := by
    have hle := Complex.le_ohnoSugawaY_of_norm_le_one (a := A) (b := B) (c := C) ht₂
    rw [Complex.ohnoSugawaY_eq_add_abs_of_mul_nonneg (mul_nonneg hA0 hC0) hbranch,
      abs_of_nonneg hA0, abs_of_nonneg hB0, abs_of_nonneg hC0] at hle
    linarith
  have hmul_eq :
      (1 / 128 : ℝ) * t₁ * s * (A + B + C) =
        (α * t₁ ^ 4 + β * t₁ ^ 2 * s + 32 * (8 + t₁ ^ 2) * s) / 36864 := by
    dsimp only [A, B, C]
    field_simp [ht₁_pos.ne', hs_pos.ne']
    ring
  calc
    _ ≤ (1 / 128 : ℝ) * t₁ * s *
          (‖(A : ℂ) + (B : ℂ) * t₂ + (C : ℂ) * t₂ ^ 2‖ + (1 - ‖t₂‖ ^ 2)) := htri
    _ ≤ (1 / 128 : ℝ) * t₁ * s * (A + B + C) := by gcongr
    _ = (α * t₁ ^ 4 + β * t₁ ^ 2 * s + 32 * (8 + t₁ ^ 2) * s) / 36864 := hmul_eq
    _ ≤ 256 / 36864 := by
      have hp := hpoly t₁ ht₁_pos ht₁_lt
      dsimp only [s] at hp ⊢
      linarith
    _ = 1 / 144 := by norm_num

/-! ### Second Hankel Determinant of Logarithmic Coefficients -/

/-- Sharp upper bound on the second Hankel determinant $H_{2,1}(F_f/2) = \gamma_1 \gamma_3 -
\gamma_2^2$ of logarithmic coefficients for functions in $\mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_logHankelTwoOne_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖logHankelTwoOne f‖ ≤ 1 / 144 := by
  obtain ⟨u, t₁, t₂, t₃, hu, ht₁0, ht₁1, ht₂, ht₃, ha2, ha3, ha4⟩ :=
    exists_caratheodory_schur_of_isBeanBoundedTurning hf
  have hrot :
      u ^ 4 * logHankelTwoOne f =
        (1 / 36864 : ℂ) *
          (-((73 : ℝ) : ℂ) * (t₁ : ℂ) ^ 4 -
            ((16 : ℝ) : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * ((1 - t₁ ^ 2 : ℝ) : ℂ) -
            32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * ((1 - t₁ ^ 2 : ℝ) : ℂ) +
            288 * (t₁ : ℂ) * t₃ * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)) := by
    rw [logHankelTwoOne_eq hf.isNormalizedAnalytic]
    have hhom :
        u ^ 4 *
          ((1 / 48 : ℂ) *
            (taylorCoeffZero f 2 ^ 4 - 12 * taylorCoeffZero f 3 ^ 2 +
              12 * taylorCoeffZero f 2 * taylorCoeffZero f 4)) =
        (1 / 48 : ℂ) *
          ((u * taylorCoeffZero f 2) ^ 4 - 12 * (u ^ 2 * taylorCoeffZero f 3) ^ 2 +
            12 * (u * taylorCoeffZero f 2) * (u ^ 3 * taylorCoeffZero f 4)) := by
      ring
    rw [hhom, ha2, ha3, ha4]
    push_cast
    ring
  have hnorm_eq : ‖logHankelTwoOne f‖ = ‖u ^ 4 * logHankelTwoOne f‖ := by
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  rw [hnorm_eq, hrot]
  refine norm_hankel_schur_le (α := 73) (β := 16) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht0 ht1 ↦ ?_) (fun t ht0 ht1 ↦ ?_) ht₁0 ht₁1 ht₂ ht₃
  · have : 32 - 36 * t + (4 + 16 / 16) * t ^ 2 = (1 - t) * (32 - 5 * t) + t := by ring
    nlinarith
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hpoly : 73 * t ^ 4 + 16 * t ^ 2 * (1 - t ^ 2) + 32 * (8 + t ^ 2) * (1 - t ^ 2) =
        256 - t ^ 2 * (208 - 25 * t ^ 2) := by ring
    have hnn : 0 ≤ t ^ 2 * (208 - 25 * t ^ 2) :=
      mul_nonneg (sq_nonneg t) (by linarith)
    linarith

/-- The extremal function `beanExtremal 2` belongs to $\mathcal{BT}_{\mathfrak{B}}$ and attains
equality in the bound on the logarithmic second Hankel determinant $H_{2,1}(F_f/2)$. -/
theorem norm_logHankelTwoOne_beanExtremal_two :
    IsBeanBoundedTurning (beanExtremal 2) ∧ ‖logHankelTwoOne (beanExtremal 2)‖ = 1 / 144 := by
  have hbt : IsBeanBoundedTurning (beanExtremal 2) := isBeanBoundedTurning_beanExtremal (by omega)
  refine ⟨hbt, ?_⟩
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_beanExtremal_two
  rw [logHankelTwoOne_eq hbt.isNormalizedAnalytic, ha2, ha3, ha4]
  norm_num

/-! ### Inverse Logarithmic Coefficients $\Gamma_1$ and $\Gamma_2$ -/

/-- Sharp upper bound on the first inverse logarithmic coefficient $\Gamma_1$ for functions in
$\mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_invLogCoeff_one_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖invLogCoeff f 1‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, ha2, _, _, _⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hc1 : ‖taylorCoeffZero p 1‖ ≤ 2 := by
    simpa [taylorCoeffZero_def] using hp.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  rw [invLogCoeff_one_eq hf.isNormalizedAnalytic, ha2,
    show -(taylorCoeffZero p 1 / 8) / 2 = -(1 / 16 : ℂ) * taylorCoeffZero p 1 by ring,
    norm_mul, norm_neg]
  have hconst : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
  rw [hconst]
  linarith

/-- Sharp upper bound on the second inverse logarithmic coefficient $\Gamma_2$ for functions in
$\mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_invLogCoeff_two_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖invLogCoeff f 2‖ ≤ 1 / 12 := by
  obtain ⟨p, hp, ha2, ha3, _, _⟩ := hf.exists_isNormalizedCaratheodory_coeffs
  have hfs := hp.norm_feketeSzego_le (29 / 32 : ℂ)
  have hmax : max (1 : ℝ) ‖2 * (29 / 32 : ℂ) - 1‖ = 1 := by
    have hval : ‖2 * (29 / 32 : ℂ) - 1‖ = 13 / 16 := by
      rw [show 2 * (29 / 32 : ℂ) - 1 = ((13 / 16 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [hval]
    norm_num
  rw [hmax, mul_one] at hfs
  have hc1 : taylorCoeffZero p 1 = deriv p 0 := taylorCoeffZero_one p
  have hc2 : taylorCoeffZero p 2 = iteratedDeriv 2 p 0 / 2 := by
    rw [taylorCoeffZero_def]
    norm_num [Nat.factorial]
  have hrew :
      invLogCoeff f 2 =
        -(1 / 24 : ℂ) * (iteratedDeriv 2 p 0 / 2 - (29 / 32 : ℂ) * deriv p 0 ^ 2) := by
    rw [invLogCoeff_two_eq hf.isNormalizedAnalytic, ha2, ha3, hc1, hc2]
    ring
  rw [hrew, norm_mul, norm_neg]
  have hconst : ‖(1 / 24 : ℂ)‖ = 1 / 24 := by norm_num
  rw [hconst]
  linarith

/-- The extremal function `beanExtremal 1` belongs to $\mathcal{BT}_{\mathfrak{B}}$ and attains
equality in the bound on the first inverse logarithmic coefficient $\Gamma_1$. -/
theorem norm_invLogCoeff_one_beanExtremal_one :
    IsBeanBoundedTurning (beanExtremal 1) ∧ ‖invLogCoeff (beanExtremal 1) 1‖ = 1 / 8 := by
  have hbt : IsBeanBoundedTurning (beanExtremal 1) := isBeanBoundedTurning_beanExtremal le_rfl
  refine ⟨hbt, ?_⟩
  obtain ⟨ha2, _, _, _⟩ := taylorCoeffZero_beanExtremal_one
  rw [invLogCoeff_one_eq hbt.isNormalizedAnalytic, ha2]
  norm_num

/-- The extremal function `beanExtremal 2` belongs to $\mathcal{BT}_{\mathfrak{B}}$ and attains
equality in the bound on the second inverse logarithmic coefficient $\Gamma_2$. -/
theorem norm_invLogCoeff_two_beanExtremal_two :
    IsBeanBoundedTurning (beanExtremal 2) ∧ ‖invLogCoeff (beanExtremal 2) 2‖ = 1 / 12 := by
  have hbt : IsBeanBoundedTurning (beanExtremal 2) := isBeanBoundedTurning_beanExtremal (by omega)
  refine ⟨hbt, ?_⟩
  obtain ⟨ha2, ha3, _, _⟩ := taylorCoeffZero_beanExtremal_two
  rw [invLogCoeff_two_eq hbt.isNormalizedAnalytic, ha2, ha3]
  norm_num

/-- Combined sharp upper bounds on the first two inverse logarithmic coefficients $\Gamma_1$ and
$\Gamma_2$ for functions in $\mathcal{BT}_{\mathfrak{B}}$. -/
theorem theorem_4_1 {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖invLogCoeff f 1‖ ≤ 1 / 8 ∧ ‖invLogCoeff f 2‖ ≤ 1 / 12 :=
  ⟨norm_invLogCoeff_one_le hf, norm_invLogCoeff_two_le hf⟩

/-- Combined sharpness witnesses for the first two inverse logarithmic coefficient bounds on
$\mathcal{BT}_{\mathfrak{B}}$, attained by `beanExtremal 1` and `beanExtremal 2`. -/
theorem theorem_4_1_sharp :
    (IsBeanBoundedTurning (beanExtremal 1) ∧ ‖invLogCoeff (beanExtremal 1) 1‖ = 1 / 8) ∧
      (IsBeanBoundedTurning (beanExtremal 2) ∧ ‖invLogCoeff (beanExtremal 2) 2‖ = 1 / 12) :=
  ⟨norm_invLogCoeff_one_beanExtremal_one, norm_invLogCoeff_two_beanExtremal_two⟩

/-! ### Second Hankel Determinant of Inverse Logarithmic Coefficients -/

/-- Sharp upper bound on the second Hankel determinant
$H_{2,1}(F_{f^{-1}}/2) = \Gamma_1 \Gamma_3 - \Gamma_2^2$ of inverse logarithmic coefficients for
functions in $\mathcal{BT}_{\mathfrak{B}}$. -/
theorem norm_invLogHankelTwoOne_le {f : ℂ → ℂ} (hf : IsBeanBoundedTurning f) :
    ‖invLogHankelTwoOne f‖ ≤ 1 / 144 := by
  obtain ⟨u, t₁, t₂, t₃, hu, ht₁0, ht₁1, ht₂, ht₃, ha2, ha3, ha4⟩ :=
    exists_caratheodory_schur_of_isBeanBoundedTurning hf
  have hrot :
      u ^ 4 * invLogHankelTwoOne f =
        (1 / 36864 : ℂ) *
          (-((13 : ℝ) : ℂ) * (t₁ : ℂ) ^ 4 -
            ((112 : ℝ) : ℂ) * (t₁ : ℂ) ^ 2 * t₂ * ((1 - t₁ ^ 2 : ℝ) : ℂ) -
            32 * t₂ ^ 2 * ((8 + t₁ ^ 2 : ℝ) : ℂ) * ((1 - t₁ ^ 2 : ℝ) : ℂ) +
            288 * (t₁ : ℂ) * t₃ * ((1 - t₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ)) := by
    rw [invLogHankelTwoOne_eq hf.isNormalizedAnalytic]
    have hhom :
        u ^ 4 *
          ((1 / 48 : ℂ) *
            (13 * taylorCoeffZero f 2 ^ 4 -
              12 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
              12 * taylorCoeffZero f 3 ^ 2 +
              12 * taylorCoeffZero f 2 * taylorCoeffZero f 4)) =
        (1 / 48 : ℂ) *
          (13 * (u * taylorCoeffZero f 2) ^ 4 -
            12 * (u * taylorCoeffZero f 2) ^ 2 * (u ^ 2 * taylorCoeffZero f 3) -
            12 * (u ^ 2 * taylorCoeffZero f 3) ^ 2 +
            12 * (u * taylorCoeffZero f 2) * (u ^ 3 * taylorCoeffZero f 4)) := by
      ring
    rw [hhom, ha2, ha3, ha4]
    push_cast
    ring
  have hnorm_eq : ‖invLogHankelTwoOne f‖ = ‖u ^ 4 * invLogHankelTwoOne f‖ := by
    rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  rw [hnorm_eq, hrot]
  refine norm_hankel_schur_le (α := 13) (β := 112) (by norm_num) (by norm_num) (by norm_num)
    (fun t _ _ ↦ ?_) (fun t ht0 ht1 ↦ ?_) ht₁0 ht₁1 ht₂ ht₃
  · have : 32 - 36 * t + (4 + 112 / 16) * t ^ 2 = ((11 * t - 18) ^ 2 + 28) / 11 := by ring
    nlinarith [sq_nonneg (11 * t - 18)]
  · have : 13 * t ^ 4 + 112 * t ^ 2 * (1 - t ^ 2) + 32 * (8 + t ^ 2) * (1 - t ^ 2) =
        256 - 112 * t ^ 2 - 131 * t ^ 4 := by ring
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]

/-- The extremal function `beanExtremal 2` belongs to $\mathcal{BT}_{\mathfrak{B}}$ and attains
equality in the bound on the inverse logarithmic second Hankel determinant
$H_{2,1}(F_{f^{-1}}/2)$. -/
theorem norm_invLogHankelTwoOne_beanExtremal_two :
    IsBeanBoundedTurning (beanExtremal 2) ∧ ‖invLogHankelTwoOne (beanExtremal 2)‖ = 1 / 144 := by
  have hbt : IsBeanBoundedTurning (beanExtremal 2) := isBeanBoundedTurning_beanExtremal (by omega)
  refine ⟨hbt, ?_⟩
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_beanExtremal_two
  rw [invLogHankelTwoOne_eq hbt.isNormalizedAnalytic, ha2, ha3, ha4]
  norm_num

end Papers.arxiv_2502_02898
