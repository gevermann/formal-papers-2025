module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.StationaryAndSeparable

import PaperLib.Analysis.CylinderFunction.OrderAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spatial Asymptotics of Separable CEV Solutions

Formalization of the spatial large-$x$ asymptotic behavior of the separable CEV solutions
`cevSeparableSol` (`\eqref{sep}`) across the subcritical ($0 \le \alpha < 1$) and supercritical
($\alpha > 1$) regimes from Section 3 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`):

- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_envelope_atTop_of_lt_one`,
  `frequently_cevSeparableSol_pos_and_neg_atTop_of_zero`,
  `frequently_cevSeparableSol_gt_and_lt_atTop_of_lt_one` ($0 \le \alpha < 1$, arbitrary
  $(C_1, C_2) \ne (0, 0)$).
- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_div_self_atTop`,
  `tendsto_cevSeparableSol_div_self_atTop_of_C₂_zero`, `isBigO_cevSeparableSol_atTop_of_one_lt`,
  `tendsto_cevSeparableSol_sub_affine_atTop_of_three_halves_lt`, and
  `tendsto_cevSeparableSol_atTop_of_C₂_zero_natCast` ($\alpha > 1$, all $\nu > 0$).

## Main declarations

- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_envelope_atTop_of_lt_one`
- `Papers.arxiv_2501_18721.frequently_cevSeparableSol_pos_and_neg_atTop_of_zero`
- `Papers.arxiv_2501_18721.frequently_cevSeparableSol_gt_and_lt_atTop_of_lt_one`
- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_div_self_atTop`
- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_div_self_atTop_of_C₂_zero`
- `Papers.arxiv_2501_18721.isBigO_cevSeparableSol_atTop_of_one_lt`
- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_sub_affine_atTop_of_three_halves_lt`
- `Papers.arxiv_2501_18721.tendsto_cevSeparableSol_atTop_of_C₂_zero_natCast`

## Source correspondence

- **Spatial asymptotics of separable CEV solutions** (`main.tex`
  line 295): all eight declarations listed in `## Main declarations`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Asymptotics Filter MeasureTheory Set

/-! ### 1. Subcritical Regime `0 ≤ α < 1`: Growing Envelope and Sign-Changing Oscillation -/

/-- For $0 < \alpha < 1$, the Bessel-envelope scale
$y^{-\nu/2} (\sqrt{2 k y})^{-1/2}$ of `cevSeparableSol` grows like $x^{\alpha/2} \to +\infty$ as
$x \to +\infty$ (`main.tex` line 295). -/
theorem tendsto_cevSeparableSol_envelope_atTop_of_lt_one {σ α k : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1) (hk : 0 < k) :
    Tendsto (fun x : ℝ ↦ (fellerCoord σ α x) ^ (-fellerNu α / 2) *
      (Real.sqrt (2 * k * fellerCoord σ α x)) ^ (-(1 / 2 : ℝ))) atTop atTop := by
  have hα_ne : α ≠ 1 := hα₁.ne
  set A : ℝ := 4 * fellerNu α ^ 2 / σ ^ 2
  have hA : 0 < A := by have := fellerNu_ne_zero hα_ne; positivity
  set C : ℝ := A ^ (-fellerNu α / 2 - 1 / 4) * (2 * k) ^ (-(1 / 4 : ℝ))
  have hexp : (-1 / fellerNu α) * (-fellerNu α / 2 - 1 / 4) = α / 2 := by
    rw [fellerNu_def]; have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα_ne.symm; field_simp; ring
  refine ((tendsto_rpow_atTop (half_pos hα₀)).const_mul_atTop (by positivity : 0 < C)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  set y := fellerCoord σ α x
  have hy : 0 < y := fellerCoord_pos hσ hα_ne hx
  have hsq : (Real.sqrt (2 * k * y)) ^ (-(1 / 2 : ℝ)) =
      (2 * k) ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hy.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hy.le]
    congr 1 <;> congr 1 <;> ring
  have hy_comb : y ^ (-fellerNu α / 2) * y ^ (-(1 / 4 : ℝ)) =
      A ^ (-fellerNu α / 2 - 1 / 4) * x ^ (α / 2) := by
    rw [← Real.rpow_add hy, show -fellerNu α / 2 + -(1 / 4 : ℝ) = -fellerNu α / 2 - 1 / 4 by ring,
      show y = A * x ^ (-1 / fellerNu α) from fellerCoord_eq_nu_form hα_ne,
      Real.mul_rpow hA.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, hexp]
  rw [hsq, mul_left_comm (y ^ (-fellerNu α / 2)), hy_comb]; dsimp only [C]; ring

private lemma polar_coeff_eq (C₁ C₂ : ℝ) :
    Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * Real.cos (Complex.arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)) = C₁ ∧
      Real.sqrt (C₁ ^ 2 + C₂ ^ 2) * Real.sin (Complex.arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)) =
        C₂ := by
  have hc := Complex.norm_mul_cos_arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)
  have hs := Complex.norm_mul_sin_arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)
  rw [Complex.norm_add_mul_I] at hc hs
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add] at hc hs
  exact ⟨hc, hs⟩

private lemma polar_sin_sub_eq (C₁ C₂ θ : ℝ) :
    C₁ * Real.sin θ - C₂ * Real.cos θ =
      Real.sqrt (C₁ ^ 2 + C₂ ^ 2) *
        Real.sin (θ - Complex.arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)) := by
  obtain ⟨hc, hs⟩ := polar_coeff_eq C₁ C₂
  rw [Real.sin_sub]; linear_combination Real.sin θ * hc.symm - Real.cos θ * hs.symm

private lemma polar_cos_add_sin_eq (C₁ C₂ θ : ℝ) :
    C₁ * Real.cos θ + C₂ * Real.sin θ =
      Real.sqrt (C₁ ^ 2 + C₂ ^ 2) *
        Real.cos (θ - Complex.arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)) := by
  obtain ⟨hc, hs⟩ := polar_coeff_eq C₁ C₂
  rw [Real.cos_sub]; linear_combination Real.cos θ * hc.symm + Real.sin θ * hs.symm

/-- In the subcritical case $\alpha = 0$ ($\nu = -1/2$, $K \ne 0$, $k > 0$,
$(C_1, C_2) \ne (0, 0)$), `cevSeparableSol σ 0 K k C₁ C₂ t x` takes strictly positive and
strictly negative values for arbitrarily large $x$ (`main.tex` line 295). -/
theorem frequently_cevSeparableSol_pos_and_neg_atTop_of_zero {σ K k C₁ C₂ : ℝ}
    (hσ : 0 < σ) (hK : K ≠ 0) (hk : 0 < k) (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) (t : ℝ) :
    (∃ᶠ x in atTop, 0 < cevSeparableSol σ 0 K k C₁ C₂ t x) ∧
      (∃ᶠ x in atTop, cevSeparableSol σ 0 K k C₁ C₂ t x < 0) := by
  have hν0 : fellerNu 0 = -(1 / 2 : ℝ) := by rw [fellerNu_def]; norm_num
  set A : ℝ := Real.sqrt (C₁ ^ 2 + C₂ ^ 2)
  set φ : ℝ := Complex.arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)
  have hA : 0 < A := Real.sqrt_pos.mpr (by rcases hC with h1 | h2 <;> positivity)
  set pref : ℝ := K * Real.exp (-k * t) * Real.sqrt (2 / (Real.pi * Real.sqrt (2 * k))) * A
  have hpref_ne : pref ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hK (Real.exp_ne_zero _))
    (Real.sqrt_pos.mpr (by positivity)).ne') hA.ne'
  have hform : ∀ x > 0, cevSeparableSol σ 0 K k C₁ C₂ t x =
      pref * Real.sin (Real.sqrt (2 * k) * x / σ - φ) := fun x hx ↦ by
    have hy : fellerCoord σ 0 x = (x / σ) ^ 2 := by rw [fellerCoord_def]; norm_num; ring
    have hr : Real.sqrt (2 * k * fellerCoord σ 0 x) = Real.sqrt (2 * k) * x / σ := by
      rw [hy, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
    have hypow : (fellerCoord σ 0 x) ^ (-fellerNu 0 / 2) = Real.sqrt (x / σ) := by
      rw [hy, hν0, show -(-(1 / 2 : ℝ)) / 2 = (1 / 4 : ℝ) by norm_num,
        ← Real.rpow_natCast (x / σ) 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hsq_prod : Real.sqrt (x / σ) * Real.sqrt (2 / (Real.pi * (Real.sqrt (2 * k) * x / σ))) =
        Real.sqrt (2 / (Real.pi * Real.sqrt (2 * k))) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hσ.ne', hx.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [cevSeparableSol_def, fellerSeparableSol_def, show (-fellerNu 0 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        rw [hν0]; push_cast; ring, ← Real.besselJ_eq_re, ← Real.besselY_eq_re, hr,
      Real.besselJ_one_half (by positivity), Real.besselY_one_half (by positivity), hypow]
    set r := Real.sqrt (2 * k) * x / σ
    rw [show K * Real.exp (-k * t) * (Real.sqrt (x / σ) *
        (C₁ * (Real.sqrt (2 / (Real.pi * r)) * Real.sin r) + C₂ * (-Real.sqrt (2 / (Real.pi * r)) *
          Real.cos r))) = K * Real.exp (-k * t) * (Real.sqrt (x / σ) *
        Real.sqrt (2 / (Real.pi * r))) * (C₁ * Real.sin r - C₂ * Real.cos r) by ring, hsq_prod,
      polar_sin_sub_eq]; dsimp only [pref, A, φ]; ring
  set s := σ / Real.sqrt (2 * k)
  have hs : 0 < s := div_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hpt : ∀ θ M : ℝ, 0 < θ →
      ∃ x ≥ M, cevSeparableSol σ 0 K k C₁ C₂ t x = pref * Real.sin θ := fun θ M hθ ↦ by
    set n := ⌈max 0 ((max M 1 / s - φ) / (2 * Real.pi))⌉₊
    have h1 : max M 1 / s - φ ≤ (n : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (by positivity)).mp ((le_max_right (0 : ℝ) _).trans (Nat.le_ceil _))
    have hM' : max M 1 ≤ s * (φ + 2 * (n : ℝ) * Real.pi + θ) :=
      (div_le_iff₀ hs).mp (by linarith) |>.trans_eq (mul_comm _ _)
    refine ⟨s * (φ + 2 * (n : ℝ) * Real.pi + θ), (le_max_left M 1).trans hM', ?_⟩
    rw [hform _ (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hM'),
      show Real.sqrt (2 * k) * (s * (φ + 2 * (n : ℝ) * Real.pi + θ)) / σ - φ = θ + (n : ℝ) *
        (2 * Real.pi) by dsimp only [s]; field_simp [hσ.ne', (Real.sqrt_pos.mpr
          (by positivity)).ne']; ring, Real.sin_add_nat_mul_two_pi]
  rw [frequently_atTop, frequently_atTop]; refine ⟨fun M ↦ ?_, fun M ↦ ?_⟩ <;>
  · obtain ⟨x₁, hx₁M, hx₁⟩ := hpt (Real.pi / 2) M (by positivity)
    obtain ⟨x₂, hx₂M, hx₂⟩ := hpt (Real.pi / 2 + Real.pi) M (by positivity)
    rw [Real.sin_pi_div_two, mul_one] at hx₁
    rw [Real.sin_add_pi, Real.sin_pi_div_two, mul_neg, mul_one] at hx₂
    rcases lt_or_gt_of_ne hpref_ne with hneg | hpos <;>
      first | exact ⟨x₁, hx₁M, by linarith⟩ | exact ⟨x₂, hx₂M, by linarith⟩

private lemma abs_bessel_rec_err_le {a r f2 f1 f0 l2 l1 l0 s C₁ C₀ : ℝ}
    (hr : 1 ≤ r) (hs : 0 ≤ s) (hC₁ : 0 ≤ C₁)
    (hrec : f2 = (2 * a / r) * f1 - f0) (hlead : l2 = -l0) (hl1 : |l1| ≤ s)
    (h1 : |f1 - l1| ≤ C₁ * s * r⁻¹) (h0 : |f0 - l0| ≤ C₀ * s * r⁻¹) :
    |f2 - l2| ≤ (2 * |a| * (1 + C₁) + C₀) * s * r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hf1 : |f1| ≤ (1 + C₁) * s := by
    have := mul_le_of_le_one_right (mul_nonneg hC₁ hs) (inv_le_one_of_one_le₀ hr)
    linarith [abs_sub_abs_le_abs_sub f1 l1]
  have hterm1 : |(2 * a / r) * f1| ≤ 2 * |a| * (1 + C₁) * s * r⁻¹ := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hr0, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hf1 (by positivity)).trans_eq (by ring)
  rw [show f2 - l2 = (2 * a / r) * f1 - (f0 - l0) by rw [hrec, hlead]; ring]
  exact (abs_sub _ _).trans ((add_le_add hterm1 h0).trans_eq (by ring))

private lemma exists_abs_besselJ_sub_hankelCosLead_le {μ : ℝ} (hμ : -1 / 2 < μ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |Real.besselJ μ r - Real.sqrt (2 / (Real.pi * r)) * Real.cos (Real.hankelPhase μ r)| ≤
        C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹ := by
  obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le hμ 1
  refine ⟨C₀ * Real.sqrt (Real.pi / 2) + |Real.hankelCoeff μ 1|, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  set sR := Real.sqrt (2 / (Real.pi * r))
  have hsqrt_inv : r ^ (-(1 / 2 : ℝ)) = Real.sqrt (Real.pi / 2) * sR := by
    dsimp only [sR]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
      show Real.pi / 2 * (2 / (Real.pi * r)) = r⁻¹ by field_simp [Real.pi_ne_zero, hr0.ne'],
      Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hr0.le]
  have hr_pow : r ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) ≤ Real.sqrt (Real.pi / 2) * sR * r⁻¹ := by
    rw [show -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + (-2 : ℝ) by norm_num,
      Real.rpow_add hr0, hsqrt_inv, ← Real.rpow_neg_one r]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
      (by positivity)
  have hrem1 : |Real.besselJ μ r - Real.hankelCosApprox μ 1 r| ≤
      C₀ * Real.sqrt (Real.pi / 2) * sR * r⁻¹ :=
    (hbd r hr).trans ((mul_le_mul_of_nonneg_left hr_pow hC₀).trans_eq (by ring))
  have hrem2 : |Real.hankelCosApprox μ 1 r - sR * Real.cos (Real.hankelPhase μ r)| ≤
      |Real.hankelCoeff μ 1| * sR * r⁻¹ := by
    rw [show Real.hankelCosApprox μ 1 r - sR * Real.cos (Real.hankelPhase μ r) =
      -(sR * (Real.sin (Real.hankelPhase μ r) * (Real.hankelCoeff μ 1 * r⁻¹))) by
      dsimp only [sR]; rw [Real.hankelCosApprox_def, Real.hankelEvenPoly_succ,
        Real.hankelOddPoly_succ, Real.hankelEvenPoly_zero, Real.hankelOddPoly_zero,
        Real.hankelCoeff_zero]; norm_num; ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hr0.le)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _)
      (by positivity)) (Real.sqrt_nonneg _)).trans_eq (by ring)
  rw [show Real.besselJ μ r - sR * Real.cos (Real.hankelPhase μ r) =
    (Real.besselJ μ r - Real.hankelCosApprox μ 1 r) +
      (Real.hankelCosApprox μ 1 r - sR * Real.cos (Real.hankelPhase μ r)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hrem1 hrem2).trans_eq (by ring))

private lemma exists_abs_besselJ_sub_hankelCosLead_le_all (κ : ℝ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |Real.besselJ κ r - Real.sqrt (2 / (Real.pi * r)) * Real.cos (Real.hankelPhase κ r)| ≤
        C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹ := by
  have hshift : ∀ n : ℕ, ∀ ν : ℝ, -1 / 2 - (n : ℝ) < ν →
      ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
        |Real.besselJ ν r - Real.sqrt (2 / (Real.pi * r)) * Real.cos (Real.hankelPhase ν r)| ≤
          C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹ := fun n ↦ by
    induction n with
    | zero => exact fun ν hν ↦ exists_abs_besselJ_sub_hankelCosLead_le (by linarith)
    | succ n ih =>
      intro ν hν
      obtain ⟨C₁, hC₁, hbd₁⟩ := ih (ν + 1) (by push_cast at hν ⊢; linarith)
      obtain ⟨C₂, hC₂, hbd₂⟩ := ih (ν + 2) (by push_cast at hν ⊢; linarith)
      refine ⟨2 * |ν + 1| * (1 + C₁) + C₂, by positivity, fun r hr ↦ ?_⟩
      have hr0 : 0 < r := by linarith
      set sR := Real.sqrt (2 / (Real.pi * r))
      have hsq_nn : 0 ≤ sR := Real.sqrt_nonneg _
      have hrec : Real.besselJ ν r =
          (2 * (ν + 1) / r) * Real.besselJ (ν + 1) r - Real.besselJ (ν + 2) r := by
        have h := Real.two_mul_self_mul_besselJ (ν + 1) r
        rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at h
        field_simp [hr0.ne']; linarith
      have hlead : sR * Real.cos (Real.hankelPhase ν r) =
          -(sR * Real.cos (Real.hankelPhase (ν + 2) r)) := by
        rw [Real.hankelPhase_def, Real.hankelPhase_def, show r - (ν + 2) * Real.pi / 2 -
          Real.pi / 4 = (r - ν * Real.pi / 2 - Real.pi / 4) - Real.pi by ring,
          Real.cos_sub_pi]; ring
      have hl1 : |sR * Real.cos (Real.hankelPhase (ν + 1) r)| ≤ sR := by
        rw [abs_mul, abs_of_nonneg hsq_nn]
        exact mul_le_of_le_one_right hsq_nn (Real.abs_cos_le_one _)
      exact abs_bessel_rec_err_le hr hsq_nn hC₁ hrec hlead hl1 (hbd₁ r hr) (hbd₂ r hr)
  exact hshift (Nat.ceil (max 0 (-κ)) + 1) κ (by
    have h1 : -κ ≤ (Nat.ceil (max 0 (-κ)) : ℝ) := (le_max_right 0 (-κ)).trans (Nat.le_ceil _)
    push_cast; linarith)

private lemma integrableOn_exp_neg_mul_rpow {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s) (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := s + 1) (by linarith)).congr_fun
    (fun u _ ↦ by simp [add_sub_cancel_right]) measurableSet_Ioi

private lemma one_add_I_mul_mem_slitPlane (y : ℝ) : 1 + Complex.I * (y : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma norm_one_add_I_mul_cpow_sub_one_le {γ : ℝ} (hγ : |γ| ≤ 1) (hγ1 : γ ≤ 1)
    {v : ℝ} (hv : 0 ≤ v) : ‖(1 + Complex.I * (v : ℂ)) ^ (γ : ℂ) - 1‖ ≤ v := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) v, HasDerivWithinAt
      (fun s : ℝ ↦ (1 + Complex.I * (s : ℂ)) ^ (γ : ℂ))
      (Complex.I * (γ : ℂ) * (1 + Complex.I * (t : ℂ)) ^ (((γ - 1 : ℝ) : ℂ)))
      (Icc (0 : ℝ) v) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (((hasDerivAt_id' t).ofReal_comp).const_mul Complex.I).const_add (1 : ℂ)
    refine (((Complex.hasStrictDerivAt_cpow_const (c := (γ : ℂ))
      (one_add_I_mul_mem_slitPlane t)).hasDerivAt.scomp t hlin).hasDerivWithinAt
      (s := Icc (0 : ℝ) v)).congr_deriv ?_
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hbd : ∀ t ∈ Ico (0 : ℝ) v,
      ‖Complex.I * (γ : ℂ) * (1 + Complex.I * (t : ℂ)) ^ (((γ - 1 : ℝ) : ℂ))‖ ≤ 1 := fun t _ ↦ by
    have h1 : 1 ≤ ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((1 : ℂ) + Complex.I * (t : ℂ))
    have hcp : ‖(1 + Complex.I * (t : ℂ)) ^ (((γ - 1 : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero (one_add_I_mul_mem_slitPlane t)),
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hγ hcp (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd v ⟨hv, le_rfl⟩

private lemma norm_log_one_add_I_mul_le {v : ℝ} (hv : 0 ≤ v) :
    ‖Complex.log (1 + Complex.I * (v : ℂ))‖ ≤ v := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) v, HasDerivWithinAt (fun s : ℝ ↦
      Complex.log (1 + Complex.I * (s : ℂ))) (Complex.I / (1 + Complex.I * (t : ℂ)))
      (Icc (0 : ℝ) v) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (((hasDerivAt_id' t).ofReal_comp).const_mul Complex.I).const_add (1 : ℂ)
    exact (HasDerivAt.clog_real hlin (one_add_I_mul_mem_slitPlane t)).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) v, ‖Complex.I / (1 + Complex.I * (t : ℂ))‖ ≤ 1 := fun t _ ↦ by
    have hge : 1 ≤ ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((1 : ℂ) + Complex.I * (t : ℂ))
    rw [norm_div, Complex.norm_I]; exact div_le_one_of_le₀ hge (norm_nonneg _)
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd v ⟨hv, le_rfl⟩

private lemma abs_mul_log_le {u : ℝ} (hu : 0 < u) : u * |Real.log u| ≤ 1 + u ^ 2 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [abs_of_nonpos (Real.log_nonpos hu.le hu1), ← Real.log_inv]
    have h1 := (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)).trans (by linarith : u⁻¹ - 1 ≤ u⁻¹)
    linarith [mul_le_mul_of_nonneg_left h1 hu.le, mul_inv_cancel₀ hu.ne', sq_nonneg u]
  · rw [abs_of_nonneg (Real.log_pos hu1).le]
    have h1 := (Real.log_le_sub_one_of_pos hu).trans (by linarith : u - 1 ≤ u)
    nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

private lemma exp_neg_mul_cpow_eq {κ u : ℝ} (hu : 0 < u) :
    (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2)) =
      ((Real.exp (-u) * u ^ (κ - 1 / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, show (κ : ℂ) - 1 / 2 = ((κ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hu.le]

private lemma hasDerivAt_hankelAmplitude_order_norm_le {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      DifferentiableAt ℝ (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) k ∧
        ‖deriv (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) k‖ ≤ C * r⁻¹ := by
  let B₀ : ℝ → ℝ := fun u ↦ Real.exp (-u) * u ^ (k + 1 / 2)
  let B₁ : ℝ → ℝ := fun u ↦
    Real.exp (-u) * (u ^ (k - 3 / 4) + u ^ (k - 1 / 4)) * (1 + u + 2 * u ^ 2)
  have hB₀_int : IntegrableOn B₀ (Ioi 0) := integrableOn_exp_neg_mul_rpow (by linarith)
  have hB₁_int : IntegrableOn B₁ (Ioi 0) := by
    have ht : ∀ s : ℝ, -1 < s →
        IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ s * (1 + u + 2 * u ^ 2)) (Ioi 0) :=
      fun s hs ↦ (((integrableOn_exp_neg_mul_rpow hs).add
          (integrableOn_exp_neg_mul_rpow (s := s + 1) (by linarith))).add
          ((integrableOn_exp_neg_mul_rpow (s := s + 2) (by linarith)).const_mul 2)).congr_fun
        (fun u (hu : 0 < u) ↦ by dsimp only [Pi.add_apply]; rw [Real.rpow_add hu, Real.rpow_add hu,
          Real.rpow_one, Real.rpow_two]; ring) measurableSet_Ioi
    exact ((ht (k - 3 / 4) (by linarith)).add (ht (k - 1 / 4) (by linarith))).congr_fun
      (fun u _ ↦ by dsimp only [B₁, Pi.add_apply]; ring) measurableSet_Ioi
  let g : ℝ → ℂ := fun κ ↦ (Complex.Gamma ((κ : ℂ) + 1 / 2))⁻¹
  have hg_diff : HasDerivAt g (deriv g k) k := by
    have hlin : HasDerivAt (fun κ : ℝ ↦ (κ : ℂ) + 1 / 2) 1 k := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).add_const (1 / 2 : ℂ)
    exact ((Complex.differentiable_one_div_Gamma ((k : ℂ) + 1 / 2)).hasDerivAt.scomp
      k hlin).differentiableAt.hasDerivAt
  let I₀ : ℝ := ∫ u in Ioi (0 : ℝ), B₀ u
  let I₁ : ℝ := ∫ u in Ioi (0 : ℝ), B₁ u
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by dsimp [B₀]; positivity
  have hI₁_nn : 0 ≤ I₁ :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by dsimp [B₁]; positivity
  refine ⟨‖deriv g k‖ * I₀ + ‖g k‖ * I₁, by positivity, fun r hr1 ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  let w : ℝ → ℂ := fun u ↦ 1 + Complex.I * ((u / (2 * r) : ℝ) : ℂ)
  have hw_slit : ∀ u : ℝ, w u ∈ Complex.slitPlane := fun u ↦ one_add_I_mul_mem_slitPlane _
  have hw_cont : Continuous w := by dsimp only [w]; fun_prop
  let G : ℝ → ℝ → ℂ := fun κ u ↦
    (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2)) * (w u ^ ((κ : ℂ) - 1 / 2) - 1)
  let G' : ℝ → ℝ → ℂ := fun κ u ↦
    (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2)) *
      ((Real.log u : ℂ) * (w u ^ ((κ : ℂ) - 1 / 2) - 1) +
        w u ^ ((κ : ℂ) - 1 / 2) * Complex.log (w u))
  have hbase_cont : ∀ κ : ℝ, ContinuousOn
      (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2))) (Ioi 0) :=
    fun κ ↦ (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
      ).continuousOn.mul fun u (hu : 0 < u) ↦ ((continuousAt_cpow_const
        (Complex.ofReal_mem_slitPlane.mpr hu)).comp Complex.continuous_ofReal.continuousAt
      ).continuousWithinAt
  have hpow_cont : ∀ κ : ℝ, ContinuousOn (fun u : ℝ ↦ w u ^ ((κ : ℂ) - 1 / 2)) (Ioi 0) :=
    fun κ u _ ↦ (ContinuousAt.cpow hw_cont.continuousAt continuousAt_const
      (hw_slit u)).continuousWithinAt
  have hG_cont : ∀ κ : ℝ, ContinuousOn (G κ) (Ioi 0) :=
    fun κ ↦ (hbase_cont κ).mul ((hpow_cont κ).sub continuousOn_const)
  have hlog_cont : ContinuousOn (fun u : ℝ ↦ (Real.log u : ℂ)) (Ioi 0) := fun u (hu : 0 < u) ↦
    (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu.ne')).continuousWithinAt
  have hG'_cont : ContinuousOn (G' k) (Ioi 0) := (hbase_cont k).mul <|
    (hlog_cont.mul ((hpow_cont k).sub continuousOn_const)).add ((hpow_cont k).mul fun u _ ↦
      ((continuousAt_clog (hw_slit u)).comp hw_cont.continuousAt).continuousWithinAt)
  have hsub_bd : ∀ {κ u : ℝ}, κ ∈ Metric.ball k (1 / 4) → 0 < u →
      ‖w u ^ ((κ : ℂ) - 1 / 2) - 1‖ ≤ u / (2 * r) := fun {κ u} hκ _ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hκ
    rw [show (κ : ℂ) - 1 / 2 = ((κ - 1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact norm_one_add_I_mul_cpow_sub_one_le (γ := κ - 1 / 2)
      (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith) (by positivity)
  have hGk_bd : ∀ u ∈ Ioi (0 : ℝ), ‖G k u‖ ≤ r⁻¹ * B₀ u := fun u (hu : 0 < u) ↦ by
    have hvu : u / (2 * r) ≤ r⁻¹ * u := by
      rw [div_eq_mul_inv, mul_inv]; nlinarith [mul_nonneg hu.le (inv_nonneg.mpr hr0.le)]
    have hpow_comb : u ^ (k - 1 / 2) * u = u ^ (k + 1 / 2) := by
      nth_rw 2 [← Real.rpow_one u]; rw [← Real.rpow_add hu]; congr 1; ring
    dsimp only [G, B₀]
    rw [exp_neg_mul_cpow_eq hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu _))]
    exact (mul_le_mul_of_nonneg_left ((hsub_bd (Metric.mem_ball_self (by norm_num)) hu).trans hvu)
      (by positivity)).trans_eq (by linear_combination r⁻¹ * Real.exp (-u) * hpow_comb)
  have hG'_bd : ∀ u ∈ Ioi (0 : ℝ), ∀ κ ∈ Metric.ball k (1 / 4), ‖G' κ u‖ ≤ r⁻¹ * B₁ u := by
    intro u (hu : 0 < u) κ hκ
    have hsub := hsub_bd hκ hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hκ
    have hupow : u ^ (κ - 1 / 2) ≤ u ^ (k - 3 / 4) + u ^ (k - 1 / 4) := by
      rcases le_or_gt u 1 with hu1 | hu1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith : k - 3 / 4 ≤ κ - 1 / 2),
          Real.rpow_nonneg hu.le (k - 1 / 4)]
      · linarith [Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith : κ - 1 / 2 ≤ k - 1 / 4),
          Real.rpow_nonneg hu.le (k - 3 / 4)]
    have hpow : ‖w u ^ ((κ : ℂ) - 1 / 2)‖ ≤ 1 + u := by
      have h1 : 1 ≤ ‖w u‖ := by
        have := Complex.abs_re_le_norm (w u)
        rwa [show (w u).re = 1 by
          dsimp only [w]
          rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]
          ring, abs_one] at this
      have h2 : ‖w u‖ ≤ 1 + u := by
        have ht := norm_add_le (1 : ℂ) (Complex.I * ((u / (2 * r) : ℝ) : ℂ))
        rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)] at ht
        exact ht.trans (by gcongr; exact div_le_self hu.le (by linarith))
      rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero (hw_slit u)),
        show ((κ : ℂ) - 1 / 2) = ((κ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
      exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : κ - 1 / 2 ≤ 1)).trans
        (by simpa using h2)
    dsimp only [G', B₁]
    rw [exp_neg_mul_cpow_eq hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu _))]
    have hbr : ‖(Real.log u : ℂ) * (w u ^ ((κ : ℂ) - 1 / 2) - 1) +
          w u ^ ((κ : ℂ) - 1 / 2) * Complex.log (w u)‖ ≤ r⁻¹ * (1 + u + 2 * u ^ 2) := by
      have ht1 : ‖(Real.log u : ℂ) * (w u ^ ((κ : ℂ) - 1 / 2) - 1)‖ ≤
          |Real.log u| * (u / (2 * r)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
      have ht2 : ‖w u ^ ((κ : ℂ) - 1 / 2) * Complex.log (w u)‖ ≤ (1 + u) * (u / (2 * r)) := by
        rw [norm_mul]
        exact mul_le_mul hpow (norm_log_one_add_I_mul_le (by positivity))
          (norm_nonneg _) (by positivity)
      have h1 := (norm_add_le _ _).trans (add_le_add ht1 ht2)
      rw [show |Real.log u| * (u / (2 * r)) + (1 + u) * (u / (2 * r)) =
        (1 / 2) * r⁻¹ * (u * |Real.log u| + u + u ^ 2) by ring] at h1
      exact h1.trans (by nlinarith [inv_pos.mpr hr0, abs_mul_log_le hu])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hupow (Real.exp_pos _).le) hbr (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hint_bd : ∀ (F : ℝ → ℂ) (B : ℝ → ℝ), IntegrableOn B (Ioi 0) → ContinuousOn F (Ioi 0) →
      (∀ u ∈ Ioi (0 : ℝ), ‖F u‖ ≤ r⁻¹ * B u) → Integrable F (volume.restrict (Ioi 0)) ∧
        ‖∫ u in Ioi (0 : ℝ), F u‖ ≤ r⁻¹ * ∫ u in Ioi (0 : ℝ), B u := fun F B hB hFc hbd ↦
    have hFi : Integrable F (volume.restrict (Ioi 0)) :=
      (hB.const_mul r⁻¹).mono' (hFc.aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hbd u hu)
    ⟨hFi, (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hFi.norm
      (hB.const_mul r⁻¹) measurableSet_Ioi hbd).trans_eq (integral_const_mul _ _))⟩
  obtain ⟨hGk_int, hnorm_J0⟩ := hint_bd (G k) B₀ hB₀_int (hG_cont k) hGk_bd
  obtain ⟨_, hnorm_J1⟩ := hint_bd (G' k) B₁ hB₁_int hG'_cont fun u hu ↦
    hG'_bd u hu k (Metric.mem_ball_self (by norm_num))
  have hd_int : HasDerivAt (fun κ : ℝ ↦ ∫ u in Ioi (0 : ℝ), G κ u)
      (∫ u in Ioi (0 : ℝ), G' k u) k := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
      (s := Metric.ball k (1 / 4)) (F := G) (F' := G') (bound := fun u ↦ r⁻¹ * B₁ u)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
      (Eventually.of_forall fun κ ↦ (hG_cont κ).aestronglyMeasurable measurableSet_Ioi) hGk_int
      (hG'_cont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu κ hκ; exact hG'_bd u hu κ hκ)
      (hB₁_int.const_mul r⁻¹) ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) κ _
    have hexp_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) - 1 / 2) 1 κ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := κ)).sub_const (1 / 2 : ℂ)
    have hu_d : HasDerivAt (fun t : ℝ ↦ (u : ℂ) ^ ((t : ℂ) - 1 / 2))
        ((u : ℂ) ^ ((κ : ℂ) - 1 / 2) * (Real.log u : ℂ)) κ := by
      simpa [Function.comp_def, Complex.ofReal_log hu.le] using (Complex.hasStrictDerivAt_const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))).hasDerivAt.scomp κ hexp_d
    have hw_d : HasDerivAt (fun t : ℝ ↦ w u ^ ((t : ℂ) - 1 / 2) - 1)
        (w u ^ ((κ : ℂ) - 1 / 2) * Complex.log (w u)) κ := by
      simpa [Function.comp_def] using ((Complex.hasStrictDerivAt_const_cpow
        (Or.inl (Complex.slitPlane_ne_zero (hw_slit u)))).hasDerivAt.scomp κ hexp_d).sub_const 1
    exact ((hu_d.const_mul (Real.exp (-u) : ℂ)).fun_mul hw_d).congr_deriv (by dsimp only [G']; ring)
  have heq : (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) =ᶠ[𝓝 k]
      fun κ : ℝ ↦ 1 + g κ * ∫ u in Ioi (0 : ℝ), G κ u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with κ (hκ : dist κ k < 1 / 4)
    rw [Real.dist_eq, abs_lt] at hκ
    have hA_int := (Complex.hankelAmplitudeIntegrable_def κ r).mp
      (Complex.hankelAmplitudeIntegrable_of_pos (by linarith : -1 / 2 < κ) hr0)
    have hG_base_int : IntegrableOn (fun u : ℝ ↦
        (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow (s := κ - 1 / 2) (by linarith)).ofReal.congr_fun
        (fun u hu ↦ by simpa using (exp_neg_mul_cpow_eq hu).symm) measurableSet_Ioi
    have hgam_int : ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2)) =
        Complex.Gamma ((κ : ℂ) + 1 / 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ exp_neg_mul_cpow_eq hu),
        integral_complex_ofReal, show (κ : ℂ) + 1 / 2 = ((κ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Real.Gamma_eq_integral (by linarith), show κ + 1 / 2 - 1 = κ - 1 / 2
          by ring]
    have hG_int_eq : (∫ u in Ioi (0 : ℝ), G κ u) =
        (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((κ : ℂ) - 1 / 2)) *
          (1 + Complex.I * (u : ℂ) / (2 * (r : ℂ))) ^ ((κ : ℂ) - 1 / 2)) -
          Complex.Gamma ((κ : ℂ) + 1 / 2) := by
      rw [← hgam_int, ← integral_sub hA_int hG_base_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        dsimp only [G, w]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_div_assoc]; ring
    rw [Complex.hankelAmplitude_def, hG_int_eq, mul_sub, inv_mul_cancel₀
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < ((κ : ℂ) + 1 / 2).re)),
      add_sub_cancel]
  have hd_amp : HasDerivAt (fun κ : ℝ ↦ Complex.hankelAmplitude κ r)
      (deriv g k * (∫ u in Ioi (0 : ℝ), G k u) + g k * (∫ u in Ioi (0 : ℝ), G' k u)) k :=
    ((hasDerivAt_const k (1 : ℂ)).add (hg_diff.mul hd_int)).congr_of_eventuallyEq heq
      |>.congr_deriv (by ring)
  refine ⟨hd_amp.differentiableAt, hd_amp.deriv ▸ ?_⟩
  have hadd := norm_add_le (deriv g k * ∫ u in Ioi (0 : ℝ), G k u)
    (g k * ∫ u in Ioi (0 : ℝ), G' k u)
  rw [norm_mul, norm_mul] at hadd
  exact hadd.trans (by nlinarith [norm_nonneg (deriv g k), norm_nonneg (g k), hnorm_J0, hnorm_J1])

private lemma exists_abs_deriv_order_besselJ_sub_hankelSinLead_le {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |deriv (fun t : ℝ ↦ Real.besselJ t r) k -
          (Real.pi / 2) * Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase k r)| ≤
        C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹ := by
  obtain ⟨C₁, hC₁, hA_bd⟩ := Complex.exists_hankelAmplitude_sub_sum_le (ν := k) (by linarith) 1
  obtain ⟨C₂, hC₂, hA'_bd⟩ := hasDerivAt_hankelAmplitude_order_norm_le hk0 hk1
  refine ⟨(Real.pi / 2) * C₁ + C₂, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  set sR := Real.sqrt (2 / (Real.pi * r))
  obtain ⟨hA_diff, hA'_norm⟩ := hA'_bd r hr
  have hphase_d : HasDerivAt (fun κ : ℝ ↦ Complex.I * (Real.hankelPhase κ r : ℂ))
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) k := by
    have hph : HasDerivAt (fun κ : ℝ ↦ Real.hankelPhase κ r) (-(Real.pi / 2)) k := by
      have h : HasDerivAt (fun κ : ℝ ↦ r - κ * Real.pi / 2 - Real.pi / 4) (-(Real.pi / 2)) k :=
        (((hasDerivAt_const k r).fun_sub (((hasDerivAt_id' k).mul_const Real.pi).div_const
          2)).sub_const (Real.pi / 4)).congr_deriv (by ring)
      simpa only [Real.hankelPhase_def] using h
    exact (hph.ofReal_comp.const_mul Complex.I).congr_deriv (by push_cast; ring)
  have hJ_d : HasDerivAt (fun κ : ℝ ↦ Real.besselJ κ r)
      (sR * (Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
            (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.hankelAmplitude k r +
          Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
            deriv (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) k).re) k := by
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt k
      (hphase_d.cexp.mul hA_diff.hasDerivAt)).const_mul sR).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with κ (hκ : dist κ k < 1 / 4)
    rw [Real.dist_eq, abs_lt] at hκ
    exact Real.besselJ_eq_sqrt_mul_re_hankelAmplitude (ν := κ) (by linarith) hr0
  have hlead_re : (Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re =
      (Real.pi / 2) * Real.sin (Real.hankelPhase k r) := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp [Complex.mul_re, Complex.sin_ofReal_re]; ring
  let rem : ℂ := Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (Complex.hankelAmplitude k r - 1) +
    Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
      deriv (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) k
  have hdiff_eq : deriv (fun t : ℝ ↦ Real.besselJ t r) k -
      (Real.pi / 2) * sR * Real.sin (Real.hankelPhase k r) = sR * rem.re := by
    have hsplit : Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
          (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * Complex.hankelAmplitude k r +
        Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
          deriv (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) k =
        Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ)) *
          (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) + rem := by dsimp only [rem]; ring
    rw [hJ_d.deriv, hsplit, Complex.add_re, hlead_re]; ring
  have hA1 := hA_bd r hr
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, neg_zero, zpow_zero,
    Real.hankelCoeff_zero, Complex.ofReal_one, mul_one, Nat.cast_one, Real.rpow_neg_one] at hA1
  have hexp_norm : ‖Complex.exp (Complex.I * (Real.hankelPhase k r : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hnorm_le : |rem.re| ≤ ((Real.pi / 2) * C₁ + C₂) * r⁻¹ := by
    have h1 : ‖rem‖ ≤ (Real.pi / 2) * ‖Complex.hankelAmplitude k r - 1‖ +
        ‖deriv (fun κ : ℝ ↦ Complex.hankelAmplitude κ r) k‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_mul, norm_mul, hexp_norm, one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, hexp_norm,
        one_mul]
    nlinarith [(Complex.abs_re_le_norm rem).trans h1, Real.pi_pos]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma real_besselY_natCast (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.besselY (n : ℝ) r = (1 / Real.pi) *
      (deriv (fun t : ℝ ↦ Real.besselJ t r) n +
        (-1 : ℝ) ^ n * deriv (fun t : ℝ ↦ Real.besselJ t r) (-n)) := by
  have h := congrArg Complex.re
    (Complex.besselY_intCast (n : ℤ) (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [Int.cast_natCast, show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Real.besselY_eq_re] at h
  have hd1 : deriv (fun κ : ℂ ↦ Complex.besselJ κ (r : ℂ)) (n : ℂ) =
      ((deriv (fun t : ℝ ↦ Real.besselJ t r) n : ℝ) : ℂ) := by
    simpa using (Real.deriv_besselJ_order_ofReal hr n).symm
  have hd2 : deriv (fun κ : ℂ ↦ Complex.besselJ κ (r : ℂ)) (-(n : ℂ)) =
      ((deriv (fun t : ℝ ↦ Real.besselJ t r) (-n) : ℝ) : ℂ) := by
    simpa using (Real.deriv_besselJ_order_ofReal hr (-n)).symm
  rwa [show ((n : ℝ) : ℂ) = (n : ℂ) by norm_cast, hd1, hd2,
    show (-1 : ℂ) ^ (n : ℤ) = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h

private lemma exists_abs_besselY_natCast_sub_hankelSinLead_le (m : ℕ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |Real.besselY (m : ℝ) r -
          Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase m r)| ≤
        C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹ := by
  have hbase : ∀ n : ℕ, (∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
        |Real.besselY (n : ℝ) r -
            Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase n r)| ≤
          C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹) ∧
      (∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
        |Real.besselY ((n : ℝ) + 1) r -
            Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase ((n : ℝ) + 1) r)| ≤
          C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · obtain ⟨C₀, hC₀, hbd₀⟩ :=
          exists_abs_deriv_order_besselJ_sub_hankelSinLead_le (k := 0) le_rfl zero_le_one
        refine ⟨(2 / Real.pi) * C₀, by positivity, fun r hr ↦ ?_⟩
        have hY0 : Real.besselY 0 r = (2 / Real.pi) * deriv (fun t : ℝ ↦ Real.besselJ t r) 0 := by
          have h := real_besselY_natCast 0 (by linarith)
          simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul, ← two_mul] at h; rw [h]; ring
        rw [Nat.cast_zero, show Real.besselY 0 r -
            Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase 0 r) =
          (2 / Real.pi) * (deriv (fun t : ℝ ↦ Real.besselJ t r) 0 -
            (Real.pi / 2) * Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase 0 r)) by
          rw [hY0]; field_simp [Real.pi_ne_zero],
          abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
        exact (mul_le_mul_of_nonneg_left (hbd₀ r hr) (by positivity)).trans_eq (by ring)
      · obtain ⟨C₁, hC₁, hbd₁⟩ :=
          exists_abs_deriv_order_besselJ_sub_hankelSinLead_le (k := 1) zero_le_one le_rfl
        obtain ⟨CJ, hCJ, hJ0⟩ := exists_abs_besselJ_sub_hankelCosLead_le (μ := 0) (by norm_num)
        refine ⟨(2 / Real.pi) * C₁ + (2 / Real.pi) * (1 + CJ), by positivity, fun r hr ↦ ?_⟩
        have hr0 : 0 < r := by linarith
        set sR := Real.sqrt (2 / (Real.pi * r))
        have hsq_nn : 0 ≤ sR := Real.sqrt_nonneg _
        have hrec_d : 2 * Real.besselJ 0 r =
            r * deriv (fun t : ℝ ↦ Real.besselJ t r) (-1) +
              r * deriv (fun t : ℝ ↦ Real.besselJ t r) 1 := by
          have hd_lhs : HasDerivAt (fun κ : ℝ ↦ (2 * κ) * Real.besselJ κ r)
              (2 * Real.besselJ 0 r) 0 :=
            ((by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2 :
              HasDerivAt (fun κ : ℝ ↦ 2 * κ) 2 0).fun_mul
              (Real.differentiable_besselJ_order hr0 0).hasDerivAt).congr_deriv (by simp)
          have hd1 : HasDerivAt (fun κ : ℝ ↦ r * Real.besselJ (κ - 1) r)
              (r * deriv (fun t : ℝ ↦ Real.besselJ t r) (-1)) 0 := by
            have h := ((Real.differentiable_besselJ_order hr0 (0 - 1)).hasDerivAt.comp
              (0 : ℝ) ((hasDerivAt_id' 0).sub_const 1)).const_mul r
            simpa [Function.comp_def] using h
          have hd2 : HasDerivAt (fun κ : ℝ ↦ r * Real.besselJ (κ + 1) r)
              (r * deriv (fun t : ℝ ↦ Real.besselJ t r) 1) 0 := by
            have h := ((Real.differentiable_besselJ_order hr0 (0 + 1)).hasDerivAt.comp
              (0 : ℝ) ((hasDerivAt_id' 0).add_const 1)).const_mul r
            simpa [Function.comp_def] using h
          exact (hd_lhs.congr_of_eventuallyEq (Eventually.of_forall fun κ ↦
            (Real.two_mul_self_mul_besselJ κ r).symm)).unique (hd1.fun_add hd2)
        have hY1 : Real.besselY 1 r = (2 / Real.pi) * deriv (fun t : ℝ ↦ Real.besselJ t r) 1 -
            (2 / (Real.pi * r)) * Real.besselJ 0 r := by
          have h1 := real_besselY_natCast 1 hr0
          simp only [Nat.cast_one, pow_one, neg_one_mul] at h1
          have hd_neg : -deriv (fun t : ℝ ↦ Real.besselJ t r) (-1) =
              deriv (fun t : ℝ ↦ Real.besselJ t r) 1 - 2 / r * Real.besselJ 0 r := by
            field_simp [hr0.ne']; linarith
          rw [h1, hd_neg]; field_simp [Real.pi_ne_zero, hr0.ne']; ring
        have hJ0_abs : |Real.besselJ 0 r| ≤ (1 + CJ) * sR := by
          have h2 : |sR * Real.cos (Real.hankelPhase 0 r)| ≤ sR := by
            rw [abs_mul, abs_of_nonneg hsq_nn]
            exact mul_le_of_le_one_right hsq_nn (Real.abs_cos_le_one _)
          have h3 : CJ * sR * r⁻¹ ≤ CJ * sR :=
            mul_le_of_le_one_right (mul_nonneg hCJ hsq_nn) (inv_le_one_of_one_le₀ hr)
          linarith [abs_sub_abs_le_abs_sub (Real.besselJ 0 r)
            (sR * Real.cos (Real.hankelPhase 0 r)), hJ0 r hr]
        rw [Nat.cast_zero, zero_add, show Real.besselY 1 r - sR * Real.sin (Real.hankelPhase 1 r) =
          (2 / Real.pi) * (deriv (fun t : ℝ ↦ Real.besselJ t r) 1 -
            (Real.pi / 2) * sR * Real.sin (Real.hankelPhase 1 r)) -
          (2 / Real.pi * r⁻¹) * Real.besselJ 0 r by
          rw [hY1]; field_simp [Real.pi_ne_zero, hr0.ne']; ring]
        have ht1 : |(2 / Real.pi) * (deriv (fun t : ℝ ↦ Real.besselJ t r) 1 -
            (Real.pi / 2) * sR * Real.sin (Real.hankelPhase 1 r))| ≤
            (2 / Real.pi) * (C₁ * sR * r⁻¹) := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (hbd₁ r hr) (by positivity)
        have ht2 : |(2 / Real.pi * r⁻¹) * Real.besselJ 0 r| ≤
            (2 / Real.pi * r⁻¹) * ((1 + CJ) * sR) := by
          rw [abs_mul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left hJ0_abs (by positivity)
        exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    | succ n ih =>
      obtain ⟨⟨C₀, hC₀, hbd₀⟩, ⟨C₁, hC₁, hbd₁⟩⟩ := ih
      refine ⟨⟨C₁, hC₁, fun r hr ↦ by simpa [Nat.cast_add, Nat.cast_one] using hbd₁ r hr⟩,
        2 * ((n : ℝ) + 1) * (1 + C₁) + C₀, by positivity, fun r hr ↦ ?_⟩
      have hr0 : 0 < r := by linarith
      set sR := Real.sqrt (2 / (Real.pi * r)); have hsq_nn : 0 ≤ sR := Real.sqrt_nonneg _
      have hrec : Real.besselY (((n + 1 : ℕ) : ℝ) + 1) r =
          (2 * ((n : ℝ) + 1) / r) * Real.besselY ((n : ℝ) + 1) r - Real.besselY (n : ℝ) r := by
        have h := Real.two_mul_self_mul_besselY ((n : ℝ) + 1) r
        rw [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, show ((n : ℝ) + 1) + 1 =
          ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at h; field_simp [hr0.ne']; linarith
      have hlead : sR * Real.sin (Real.hankelPhase (((n + 1 : ℕ) : ℝ) + 1) r) =
          -(sR * Real.sin (Real.hankelPhase (n : ℝ) r)) := by
        rw [Real.hankelPhase_def, Real.hankelPhase_def, show r - (((n + 1 : ℕ) : ℝ) + 1) *
          Real.pi / 2 - Real.pi / 4 = (r - (n : ℝ) * Real.pi / 2 - Real.pi / 4) - Real.pi by
          push_cast; ring, Real.sin_sub_pi]; ring
      have hl1 : |sR * Real.sin (Real.hankelPhase ((n : ℝ) + 1) r)| ≤ sR := by
        rw [abs_mul, abs_of_nonneg hsq_nn]
        exact mul_le_of_le_one_right hsq_nn (Real.abs_sin_le_one _)
      exact (abs_bessel_rec_err_le hr hsq_nn hC₁ hrec hlead hl1 (hbd₁ r hr) (hbd₀ r hr)).trans_eq
        (by rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
  exact (hbase m).1

private lemma exists_abs_besselY_sub_hankelSinLead_le {μ : ℝ} (hμ : 1 / 2 < μ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      |Real.besselY μ r - Real.sqrt (2 / (Real.pi * r)) * Real.sin (Real.hankelPhase μ r)| ≤
        C * Real.sqrt (2 / (Real.pi * r)) * r⁻¹ := by
  by_cases hsin : Real.sin (Real.pi * μ) = 0
  · rw [Real.sin_eq_zero_iff] at hsin; obtain ⟨m, hm⟩ := hsin
    have hm_eq : μ = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hm_pos : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
    lift m to ℕ using hm_pos.le; rw [hm_eq]; exact exists_abs_besselY_natCast_sub_hankelSinLead_le m
  · obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_besselJ_sub_hankelCosLead_le_all μ
    obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_besselJ_sub_hankelCosLead_le_all (-μ)
    refine ⟨(|Real.cos (Real.pi * μ)| * C₁ + C₂) / |Real.sin (Real.pi * μ)|, by positivity,
      fun r hr ↦ ?_⟩
    have hr0 : 0 < r := by linarith
    set sR := Real.sqrt (2 / (Real.pi * r))
    have htrig : Real.cos (Real.pi * μ) * Real.cos (Real.hankelPhase μ r) -
          Real.cos (Real.hankelPhase (-μ) r) =
        Real.sin (Real.pi * μ) * Real.sin (Real.hankelPhase μ r) := by
      rw [show Real.hankelPhase (-μ) r = Real.hankelPhase μ r + Real.pi * μ by
        rw [Real.hankelPhase_def, Real.hankelPhase_def]; ring, Real.cos_add]; ring
    have hdiff : Real.besselY μ r - sR * Real.sin (Real.hankelPhase μ r) =
        (Real.cos (Real.pi * μ) * (Real.besselJ μ r - sR * Real.cos (Real.hankelPhase μ r)) -
          (Real.besselJ (-μ) r - sR * Real.cos (Real.hankelPhase (-μ) r))) /
          Real.sin (Real.pi * μ) := by
      rw [Real.besselY_of_sin_ne_zero hsin hr0.ne']; field_simp [hsin]
      linear_combination sR * htrig
    rw [hdiff, abs_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg (Real.sin (Real.pi * μ)))
    have ht1 : |Real.cos (Real.pi * μ) * (Real.besselJ μ r - sR * Real.cos (Real.hankelPhase μ r))|
        ≤ |Real.cos (Real.pi * μ)| * (C₁ * sR * r⁻¹) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd₁ r hr) (abs_nonneg _)
    exact ((abs_sub _ _).trans (add_le_add ht1 (hbd₂ r hr))).trans_eq (by ring)

private lemma exists_bessel_comb_coord_large_pos_and_neg {σ α k C₁ C₂ : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1) (hk : 0 < k) (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) (X₀ B₀ : ℝ) :
    (∃ x ≥ X₀, 0 < x ∧
      B₀ < (fellerCoord σ α x) ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re)) ∧
    (∃ x ≥ X₀, 0 < x ∧
      (fellerCoord σ α x) ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re) <
        -B₀) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  set ν : ℝ := fellerNu α; set μ : ℝ := -ν
  have hμ : 1 / 2 < μ := by have hν := fellerNu_lt_neg_half hα₀ hα₁; dsimp only [μ, ν]; linarith
  obtain ⟨CJ, hCJ, hbdJ⟩ := exists_abs_besselJ_sub_hankelCosLead_le (by linarith : -1 / 2 < μ)
  obtain ⟨CY, hCY, hbdY⟩ := exists_abs_besselY_sub_hankelSinLead_le hμ
  set A₀ : ℝ := Real.sqrt (C₁ ^ 2 + C₂ ^ 2)
  set φ₀ : ℝ := Complex.arg ((C₁ : ℂ) + (C₂ : ℂ) * Complex.I)
  have hA₀ : 0 < A₀ := Real.sqrt_pos.mpr (by rcases hC with h1 | h2 <;> positivity)
  set C : ℝ := (|C₁| * CJ + |C₂| * CY) / A₀
  let env : ℝ → ℝ := fun x ↦ (fellerCoord σ α x) ^ (-ν / 2) *
    (Real.sqrt (2 * k * fellerCoord σ α x)) ^ (-(1 / 2 : ℝ))
  have henv : Tendsto env atTop atTop :=
    tendsto_cevSeparableSol_envelope_atTop_of_lt_one hσ hα₀ hα₁ hk
  set B : ℝ := Real.sqrt (2 * k) / (σ * (1 - α))
  have hB : 0 < B := div_pos (Real.sqrt_pos.mpr (by positivity)) (mul_pos hσ h1α)
  have hr_eq : ∀ x > 0, Real.sqrt (2 * k * fellerCoord σ α x) = B * x ^ (1 - α) := fun x hx ↦ by
    have hsq : (B * x ^ (1 - α)) ^ 2 = 2 * k * fellerCoord σ α x := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 - α)) 2, ← Real.rpow_mul hx.le, fellerCoord_def,
        div_pow, Real.sq_sqrt (by positivity), mul_pow, show (1 - α) * ((2 : ℕ) : ℝ) =
        2 * (1 - α) by push_cast; ring]
      ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  obtain ⟨X_env, hX_env⟩ := eventually_atTop.mp
    (henv.eventually_gt_atTop (2 * (|B₀| + 1) / (A₀ * Real.sqrt (2 / Real.pi))))
  obtain ⟨X_r, hX_r⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop h1α).const_mul_atTop hB).eventually_ge_atTop (max 1 (2 * C)))
  set X₁ : ℝ := max (max X₀ (1 : ℝ)) (max X_env X_r)
  have hX₁_pos : 0 < X₁ :=
    lt_of_lt_of_le zero_lt_one ((le_max_right X₀ (1 : ℝ)).trans (le_max_left _ _))
  set T : ℝ := max (B * X₁ ^ (1 - α)) 1
  set n : ℕ := ⌈max 0 ((T - (φ₀ + μ * Real.pi / 2 + Real.pi / 4)) / (2 * Real.pi))⌉₊
  set R₁ : ℝ := 2 * (n : ℝ) * Real.pi + φ₀ + μ * Real.pi / 2 + Real.pi / 4
  set R₂ : ℝ := (2 * (n : ℝ) + 1) * Real.pi + φ₀ + μ * Real.pi / 2 + Real.pi / 4
  have hT_R₁ : T ≤ R₁ := by
    have h1 : T - (φ₀ + μ * Real.pi / 2 + Real.pi / 4) ≤ (n : ℝ) * (2 * Real.pi) :=
      (div_le_iff₀ (by positivity)).mp ((le_max_right (0 : ℝ) _).trans (Nat.le_ceil _))
    dsimp only [R₁]; linarith
  have hT_R₂ : T ≤ R₂ := by dsimp only [R₁, R₂] at hT_R₁ ⊢; linarith [Real.pi_pos]
  have hbranch : ∀ R s : ℝ, T ≤ R → Real.cos (Real.hankelPhase μ R - φ₀) = s → s ^ 2 = 1 →
      ∃ x ≥ X₀, 0 < x ∧ B₀ < s * ((fellerCoord σ α x) ^ (-ν / 2) *
        (C₁ * (Complex.besselJ (-ν) (Real.sqrt (2 * k * fellerCoord σ α x))).re +
          C₂ * (Complex.besselY (-ν) (Real.sqrt (2 * k * fellerCoord σ α x))).re)) := by
    intro R s hTR hcos hs2
    have hR1 : 1 ≤ R := (le_max_right (B * X₁ ^ (1 - α)) (1 : ℝ)).trans hTR
    have hR0 : 0 < R := by linarith
    set x : ℝ := (R / B) ^ (1 / (1 - α))
    have hx0 : 0 < x := Real.rpow_pos_of_pos (div_pos hR0 hB) _
    have hx_ge : X₁ ≤ x := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hX₁_pos.le _)
        ((le_div_iff₀' hB).mpr ((le_max_left _ 1).trans hTR)) (by positivity : 0 ≤ 1 / (1 - α))
      rwa [← Real.rpow_mul hX₁_pos.le, mul_one_div_cancel h1α.ne', Real.rpow_one] at hpow
    have hrx : Real.sqrt (2 * k * fellerCoord σ α x) = R := by
      rw [hr_eq x hx0]; dsimp only [x]
      rw [← Real.rpow_mul (div_pos hR0 hB).le, one_div_mul_cancel h1α.ne', Real.rpow_one,
        mul_div_cancel₀ R hB.ne']
    have hx_env := hX_env x (((le_max_left X_env X_r).trans (le_max_right _ _)).trans hx_ge)
    have hR_ge_r := hX_r x (((le_max_right X_env X_r).trans (le_max_right _ _)).trans hx_ge)
    rw [← hr_eq x hx0, hrx] at hR_ge_r
    have hCinv : C * R⁻¹ ≤ 1 / 2 := by
      rw [mul_inv_le_iff₀ hR0]; linarith [le_trans (le_max_right 1 (2 * C)) hR_ge_r]
    set sR := Real.sqrt (2 / (Real.pi * R))
    have henv_x : 2 * (|B₀| + 1) < A₀ * ((fellerCoord σ α x) ^ (-ν / 2) * sR) := by
      have hsq : sR = Real.sqrt (2 / Real.pi) * R ^ (-(1 / 2 : ℝ)) := by
        rw [show sR = Real.sqrt ((2 / Real.pi) * R⁻¹) by dsimp [sR]; ring_nf,
          Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow R, Real.rpow_neg hR0.le]
      rw [show A₀ * ((fellerCoord σ α x) ^ (-ν / 2) * sR) = (A₀ * Real.sqrt (2 / Real.pi)) * env x
        by dsimp only [env]; rw [hsq, hrx]; ring]
      exact (div_lt_iff₀' (mul_pos hA₀ (Real.sqrt_pos.mpr (by positivity)))).mp hx_env
    have herr : |(C₁ * Real.besselJ μ R + C₂ * Real.besselY μ R) - A₀ * sR * s| ≤
        A₀ * C * sR * R⁻¹ := by
      have htrig : A₀ * s =
          C₁ * Real.cos (Real.hankelPhase μ R) + C₂ * Real.sin (Real.hankelPhase μ R) :=
        hcos ▸ (polar_cos_add_sin_eq C₁ C₂ (Real.hankelPhase μ R)).symm
      rw [show (C₁ * Real.besselJ μ R + C₂ * Real.besselY μ R) - A₀ * sR * s =
        C₁ * (Real.besselJ μ R - sR * Real.cos (Real.hankelPhase μ R)) +
          C₂ * (Real.besselY μ R - sR * Real.sin (Real.hankelPhase μ R)) by
        rw [mul_right_comm A₀, htrig]; ring,
        show A₀ * C = |C₁| * CJ + |C₂| * CY from mul_div_cancel₀ _ hA₀.ne']
      have hJ : |C₁ * (Real.besselJ μ R - sR * Real.cos (Real.hankelPhase μ R))| ≤
          |C₁| * (CJ * sR * R⁻¹) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdJ R hR1) (abs_nonneg _)
      have hY : |C₂ * (Real.besselY μ R - sR * Real.sin (Real.hankelPhase μ R))| ≤
          |C₂| * (CY * sR * R⁻¹) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdY R hR1) (abs_nonneg _)
      exact ((abs_add_le _ _).trans (add_le_add hJ hY)).trans_eq (by ring)
    have hlow : (A₀ / 2) * sR ≤ s * (C₁ * Real.besselJ μ R + C₂ * Real.besselY μ R) := by
      have hmul := mul_le_mul_of_nonneg_left hCinv
        (mul_nonneg hA₀.le (Real.sqrt_nonneg (2 / (Real.pi * R))))
      rcases eq_or_eq_neg_of_sq_eq_sq s 1 (by linarith) with rfl | rfl <;>
        linarith [(abs_sub_le_iff.mp herr).1, (abs_sub_le_iff.mp herr).2]
    have hres := mul_le_mul_of_nonneg_left hlow
      (Real.rpow_pos_of_pos (fellerCoord_pos hσ hα₁.ne hx0) (-ν / 2)).le
    refine ⟨x, ((le_max_left X₀ (1 : ℝ)).trans (le_max_left _ _)).trans hx_ge, hx0, ?_⟩
    rw [hrx, show (-((ν : ℝ) : ℂ)) = ((μ : ℝ) : ℂ) by dsimp only [μ]; push_cast; ring,
      ← Real.besselJ_eq_re μ R, ← Real.besselY_eq_re μ R]
    dsimp only [μ]; linarith [le_abs_self B₀]
  refine ⟨?_, ?_⟩
  · simpa using hbranch R₁ 1 hT_R₁ (by rw [show Real.hankelPhase μ R₁ - φ₀ =
      0 + (n : ℝ) * (2 * Real.pi) by rw [Real.hankelPhase_def]; dsimp only [R₁]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_zero]) (by norm_num)
  · obtain ⟨x, hxX, hx0, hx⟩ := hbranch R₂ (-1) hT_R₂ (by rw [show Real.hankelPhase μ R₂ - φ₀ =
      Real.pi + (n : ℝ) * (2 * Real.pi) by rw [Real.hankelPhase_def]; dsimp only [R₂]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi]) (by norm_num)
    exact ⟨x, hxX, hx0, by linarith⟩

/-- In the subcritical regime $0 < \alpha < 1$ ($K \ne 0$, $k > 0$, $(C_1, C_2) \ne (0, 0)$),
`cevSeparableSol σ α K k C₁ C₂ t x` attains values strictly above $M$ and strictly below $-M$
frequently as $x \to +\infty$ (`main.tex` line 295). -/
theorem frequently_cevSeparableSol_gt_and_lt_atTop_of_lt_one {σ α K k C₁ C₂ : ℝ}
    (hσ : 0 < σ) (hα₀ : 0 < α) (hα₁ : α < 1) (hK : K ≠ 0) (hk : 0 < k)
    (hC : C₁ ≠ 0 ∨ C₂ ≠ 0) (t M : ℝ) :
    (∃ᶠ x in atTop, M < cevSeparableSol σ α K k C₁ C₂ t x) ∧
      (∃ᶠ x in atTop, cevSeparableSol σ α K k C₁ C₂ t x < -M) := by
  set pref : ℝ := K * Real.exp (-k * t)
  have hpref : pref ≠ 0 := mul_ne_zero hK (Real.exp_ne_zero _)
  have hform : ∀ x : ℝ, cevSeparableSol σ α K k C₁ C₂ t x =
      pref * ((fellerCoord σ α x) ^ (-fellerNu α / 2) *
        (C₁ * (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re +
          C₂ * (Complex.besselY (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re)) :=
    fun x ↦ by rw [cevSeparableSol_def, fellerSeparableSol_def]
  set B₀ : ℝ := (|M| + 1) / |pref|
  have hprefB : |pref| * B₀ = |M| + 1 := mul_div_cancel₀ _ (abs_ne_zero.mpr hpref)
  rw [frequently_atTop, frequently_atTop]; refine ⟨fun X₀ ↦ ?_, fun X₀ ↦ ?_⟩ <;>
  · obtain ⟨⟨x₁, hx₁X, _, hx₁⟩, ⟨x₂, hx₂X, _, hx₂⟩⟩ :=
      exists_bessel_comb_coord_large_pos_and_neg hσ hα₀ hα₁ hk hC X₀ B₀
    rcases lt_or_gt_of_ne hpref with hneg | hpos
    · have hp : -(pref * B₀) = |M| + 1 := by rwa [abs_of_neg hneg, neg_mul] at hprefB
      first
      | exact ⟨x₂, hx₂X, by rw [hform]; linarith [mul_lt_mul_of_neg_left hx₂ hneg, le_abs_self M]⟩
      | exact ⟨x₁, hx₁X, by rw [hform]; linarith [mul_lt_mul_of_neg_left hx₁ hneg, le_abs_self M]⟩
    · have hp : pref * B₀ = |M| + 1 := by rwa [abs_of_pos hpos] at hprefB
      first
      | exact ⟨x₁, hx₁X, by rw [hform]; linarith [mul_lt_mul_of_pos_left hx₁ hpos, le_abs_self M]⟩
      | exact ⟨x₂, hx₂X, by rw [hform]; linarith [mul_lt_mul_of_pos_left hx₂ hpos, le_abs_self M]⟩

/-! ### 2. Supercritical Regime `α > 1`: Asymptotic Linear Growth `O(x)` and Refined Limits -/

private lemma regularizedHGFun_zero_singleton_zero (b : ℂ) :
    Complex.regularizedHGFun 0 {b} 0 = (Complex.Gamma b)⁻¹ := by
  have hs := Complex.hasSum_regularizedHGFun (a := 0) (b := {b}) (by simp) 0
  have hs0 : HasSum (fun j : ℕ ↦ Complex.regularizedHGFunCoeff 0 {b} j * (0 : ℂ) ^ j)
      (Complex.regularizedHGFunCoeff 0 {b} 0) := by
    convert hasSum_ite_eq 0 (Complex.regularizedHGFunCoeff 0 {b} 0) using 1
    ext j; rcases Nat.eq_zero_or_pos j with rfl | hj <;> [simp; simp [hj.ne']]
  rw [hs.unique hs0, Complex.regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero,
    Nat.cast_one, one_mul, Nat.cast_zero, add_zero]

private lemma regularizedHGFun_zero_singleton_lipschitz_near_zero (b : ℂ) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ w : ℂ, ‖w‖ ≤ δ →
      ‖Complex.regularizedHGFun 0 {b} w - (Complex.Gamma b)⁻¹‖ ≤ C * ‖w‖ := by
  let f : ℂ → ℂ := Complex.regularizedHGFun 0 {b}
  have hf0 : f 0 = (Complex.Gamma b)⁻¹ := regularizedHGFun_zero_singleton_zero b
  have hf_d : HasDerivAt f (deriv f 0) 0 :=
    (Complex.analyticAt_regularizedHGFun_zero (b := {b}) 0).differentiableAt.hasDerivAt
  obtain ⟨r, hr0, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope_zero.mp hf_d) 1 zero_lt_one
  refine ⟨‖deriv f 0‖ + 1, by positivity, r / 2, half_pos hr0, fun w hw ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · have hdist := hr hw0 (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
    rw [zero_add, hf0, Complex.dist_eq] at hdist
    have hnorm : ‖w⁻¹ • (f w - (Complex.Gamma b)⁻¹)‖ ≤ ‖deriv f 0‖ + 1 := by
      linarith [norm_sub_norm_le (w⁻¹ • (f w - (Complex.Gamma b)⁻¹)) (deriv f 0)]
    have hmul := mul_le_mul_of_nonneg_left hnorm (norm_pos_iff.mpr hw0).le
    rw [norm_smul, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hw0).ne',
      one_mul] at hmul
    exact hmul.trans_eq (mul_comm _ _)

private lemma tendsto_regularizedHGFun_bessel_arg (k : ℝ) (b : ℂ) :
    Tendsto (fun y : ℝ ↦
        (Complex.regularizedHGFun 0 {b} (-((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2)).re)
      (𝓝[>] 0) (𝓝 (Complex.Gamma b)⁻¹.re) := by
  have hq : Tendsto (fun y : ℝ ↦ -((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (((by fun_prop : Continuous fun y : ℝ ↦
      -((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
      (congrArg 𝓝 (by simp))
  rw [← regularizedHGFun_zero_singleton_zero b]
  exact (Complex.continuous_re.tendsto _).comp
    ((Complex.analyticAt_regularizedHGFun_zero 0).continuousAt.tendsto.comp hq)

private lemma sqrt_two_mul_div_two_rpow {k y : ℝ} (hk : 0 < k) (hy : 0 < y) (a : ℝ) :
    (Real.sqrt (2 * k * y) / 2) ^ a = (k / 2) ^ (a / 2) * y ^ (a / 2) := by
  have hbase : Real.sqrt (2 * k * y) / 2 = (k / 2) ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by
    have hsqrt : Real.sqrt (2 * k * y) = 2 * Real.sqrt (k / 2) * Real.sqrt y := by
      calc Real.sqrt (2 * k * y)
          = Real.sqrt (2 ^ 2 * (k / 2) * y) := by congr 1; ring
        _ = Real.sqrt (2 ^ 2 * (k / 2)) * Real.sqrt y :=
            Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) ^ 2 * (k / 2)) y
        _ = Real.sqrt (2 ^ 2) * Real.sqrt (k / 2) * Real.sqrt y := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) ^ 2)]
        _ = 2 * Real.sqrt (k / 2) * Real.sqrt y := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt]; ring
  rw [hbase, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hy.le]
  congr 1 <;> congr 1 <;> ring

private lemma fellerCoord_rpow_neg {σ α x : ℝ} (hσ : 0 < σ) (hα : 1 < α) (hx : 0 < x) :
    (fellerCoord σ α x) ^ (-fellerNu α) = (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α) * x := by
  simpa [fellerStationarySol_def] using fellerStationarySol_comp_fellerCoord hσ hα.ne' 0 1 hx

private lemma besselJ_neg_coord_eq {ν k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    (Complex.besselJ (-ν) (Real.sqrt (2 * k * y))).re =
      (k / 2) ^ (-ν / 2) * y ^ (-ν / 2) *
        (Complex.regularizedHGFun 0 {1 - (ν : ℂ)} (-((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2)).re := by
  have hhy : 0 < Real.sqrt (2 * k * y) / 2 := by positivity
  have hcp : (((Real.sqrt (2 * k * y) : ℂ) / 2) ^ (-((ν : ℝ) : ℂ))) =
      (((Real.sqrt (2 * k * y) / 2) ^ (-ν) : ℝ) : ℂ) := by
    rw [show (-((ν : ℝ) : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow hhy.le]
  rw [Complex.besselJ_def]; dsimp only
  rw [show (-((ν : ℝ) : ℂ)) + 1 = 1 - (ν : ℂ) by ring, hcp, Complex.re_ofReal_mul,
    sqrt_two_mul_div_two_rpow hk hy (-ν)]

private lemma tendsto_rpow_neg_half_mul_besselJ_neg_div {ν k : ℝ} (hk : 0 < k) :
    Tendsto (fun y : ℝ ↦
        (y ^ (-ν / 2) * (Complex.besselJ (-ν) (Real.sqrt (2 * k * y))).re) / y ^ (-ν))
      (𝓝[>] 0) (𝓝 ((k / 2) ^ (-ν / 2) * (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re)) := by
  refine ((tendsto_regularizedHGFun_bessel_arg k (1 - (ν : ℂ))).const_mul
    ((k / 2) ^ (-ν / 2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hy_split : y ^ (-ν / 2) * y ^ (-ν / 2) = y ^ (-ν) := by rw [← Real.rpow_add hy]; ring_nf
  rw [besselJ_neg_coord_eq hk hy, eq_div_iff (Real.rpow_pos_of_pos hy _).ne']
  linear_combination (k / 2) ^ (-ν / 2) *
    (Complex.regularizedHGFun 0 {1 - (ν : ℂ)} (-((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2)).re *
    hy_split.symm

private lemma tendsto_rpow_neg_half_mul_besselJ_pos {ν k : ℝ} (hk : 0 < k) :
    Tendsto (fun y : ℝ ↦ y ^ (-ν / 2) * (Complex.besselJ ν (Real.sqrt (2 * k * y))).re)
      (𝓝[>] 0) (𝓝 ((k / 2) ^ (ν / 2) * (Complex.Gamma ((ν : ℂ) + 1))⁻¹.re)) := by
  refine ((tendsto_regularizedHGFun_bessel_arg k ((ν : ℂ) + 1)).const_mul
    ((k / 2) ^ (ν / 2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hhy : 0 < Real.sqrt (2 * k * y) / 2 := by positivity
  have hcp : (((Real.sqrt (2 * k * y) : ℂ) / 2) ^ (ν : ℂ)) =
      (((Real.sqrt (2 * k * y) / 2) ^ ν : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow hhy.le]
  have hy_cancel : y ^ (-ν / 2) * y ^ (ν / 2) = 1 := by
    rw [← Real.rpow_add hy, show -ν / 2 + ν / 2 = (0 : ℝ) by ring, Real.rpow_zero]
  rw [Complex.besselJ_def]; dsimp only
  rw [hcp, Complex.re_ofReal_mul, sqrt_two_mul_div_two_rpow hk hy ν]
  linear_combination -(k / 2) ^ (ν / 2) *
    (Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (-((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2)).re *
    hy_cancel

private lemma tendsto_fellerCoord_atTop_nhdsGT_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    Tendsto (fellerCoord σ α) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_atTop.mpr ⟨1, fun x hx ↦ fellerCoord_pos hσ hα.ne' (by linarith)⟩⟩
  rw [show fellerCoord σ α = fun x : ℝ ↦ (4 * fellerNu α ^ 2 / σ ^ 2) * x ^ (-1 / fellerNu α) from
    funext fun _ ↦ fellerCoord_eq_nu_form hα.ne']
  simpa [neg_div] using tendsto_const_nhds.mul
    (tendsto_rpow_neg_atTop (y := 1 / fellerNu α) (one_div_pos.mpr (fellerNu_pos hα)))

private lemma tendsto_besselJ_neg_coord_div_self {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ ↦
      ((fellerCoord σ α x) ^ (-fellerNu α / 2) *
        (Complex.besselJ (-fellerNu α) (Real.sqrt (2 * k * fellerCoord σ α x))).re) / x) atTop
      (𝓝 ((k / 2) ^ (-fellerNu α / 2) * (Complex.Gamma (1 - (fellerNu α : ℂ)))⁻¹.re *
        (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α))) := by
  set ν : ℝ := fellerNu α
  refine (((tendsto_rpow_neg_half_mul_besselJ_neg_div (ν := ν) hk).comp
    (tendsto_fellerCoord_atTop_nhdsGT_zero hσ hα)).mul_const
    ((4 * ν ^ 2 / σ ^ 2) ^ (-ν))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_apply, ν]
  rw [fellerCoord_rpow_neg hσ hα hx, mul_comm ((4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α)) x,
    div_mul_eq_div_div, div_mul_cancel₀ _
      (Real.rpow_pos_of_pos (by have := fellerNu_pos hα; positivity) _).ne']

private lemma harmonic_nonneg_and_le (n : ℕ) : 0 ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    have h2 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨by have := ih.1; positivity, by linarith [ih.2]⟩

private lemma abs_tsum_deriv_order_besselJ_le (m : ℕ) (h : ℕ → ℚ)
    (hh : ∀ n : ℕ, 0 ≤ (h n : ℝ) ∧ (h n : ℝ) ≤ (n : ℝ) + m) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |∑' n : ℕ, (-1 : ℝ) ^ n * u ^ (2 * n + m) / ((n.factorial : ℝ) * (n + m).factorial) *
        (Real.log u + Real.eulerMascheroniConstant - (h n : ℝ))| ≤
      u ^ m * (|Real.log u| + |Real.eulerMascheroniConstant| + m + 1) *
        ∑' n : ℕ, (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  let A : ℝ := |Real.log u| + |Real.eulerMascheroniConstant| + m
  let b : ℕ → ℝ := fun n ↦ u ^ m * (A + 1) * ((2 : ℝ) ^ n / n.factorial)
  have hb_sum : Summable b := (Real.summable_pow_div_factorial 2).mul_left _
  have hterm_le : ∀ n : ℕ,
      ‖(-1 : ℝ) ^ n * u ^ (2 * n + m) / ((n.factorial : ℝ) * (n + m).factorial) *
          (Real.log u + Real.eulerMascheroniConstant - (h n : ℝ))‖ ≤ b n := fun n ↦ by
    have hpow_le : u ^ (2 * n + m) ≤ u ^ m := by
      rw [add_comm (2 * n) m, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hu0.le m) (pow_le_one₀ hu0.le hu1)
    have hfac_le : ((n.factorial : ℝ) * ((n + m).factorial : ℝ))⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)))
    have hlog_le : |Real.log u + Real.eulerMascheroniConstant - (h n : ℝ)| ≤
        (A + 1) * (2 : ℝ) ^ n := by
      have h1 := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl :
        |Real.log u + Real.eulerMascheroniConstant| + |(h n : ℝ)| ≤ _)
      rw [abs_of_nonneg (hh n).1] at h1
      have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
      have h2n_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      nlinarith [(hh n).2]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (pow_nonneg hu0.le _), abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact (mul_le_mul (mul_le_mul hpow_le hfac_le (by positivity) (by positivity)) hlog_le
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [b]; ring)
  rw [← Real.norm_eq_abs]
  have hb_norm : Summable (fun n ↦ ‖(-1 : ℝ) ^ n * u ^ (2 * n + m) / ((n.factorial : ℝ) *
      (n + m).factorial) * (Real.log u + Real.eulerMascheroniConstant - (h n : ℝ))‖) :=
    hb_sum.of_norm_bounded fun n ↦ (norm_norm _).trans_le (hterm_le n)
  exact (norm_tsum_le_tsum_norm hb_norm).trans
    ((Summable.tsum_le_tsum hterm_le hb_norm hb_sum).trans_eq
      (by dsimp only [b]; rw [tsum_mul_left]))

private lemma tendsto_rpow_half_mul_besselY_neg_natCast_nhdsGT_zero {m : ℕ} (hm : 1 ≤ m)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun y : ℝ ↦
        y ^ ((m : ℝ) / 2) * (Complex.besselY (-(m : ℝ)) (Real.sqrt (2 * k * y))).re)
      (𝓝[>] 0) (𝓝 (-(-1 : ℝ) ^ m * Real.Gamma m / Real.pi * (k / 2) ^ (-(m : ℝ) / 2))) := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let S : ℝ := ∑' n : ℕ, (2 : ℝ) ^ n / (n.factorial : ℝ)
  let ufn : ℝ → ℝ := fun y ↦ Real.sqrt (2 * k * y) / 2
  have hu_tend : Tendsto ufn (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨by
      simpa [ufn] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((by dsimp only [ufn]; fun_prop : Continuous ufn).tendsto 0),
    Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) ↦
      div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos⟩
  let termBound : ℝ → ℝ := fun u ↦ (k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) *
    (u ^ (2 * (m₀ + 1)) * (|Real.log u| + |Real.eulerMascheroniConstant| + (m₀ + 1 : ℕ) + 1) * S)
  let Rsum : ℝ → ℝ := fun u ↦ ∑ j ∈ Finset.range m₀,
    ((m₀ - 1 - j).factorial : ℝ) / ((j + 1).factorial : ℝ) *
      (k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * u ^ (2 * (j + 1))
  have hbound_tend : Tendsto termBound (𝓝[>] 0) (𝓝 0) := by
    have hlog_pow : Tendsto (fun u : ℝ ↦ u ^ (2 * (m₀ + 1)) * |Real.log u|) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (tendsto_log_mul_rpow_nhdsGT_zero (r := 2 * ((m₀ : ℝ) + 1))
        (by positivity)).abs
      rw [abs_zero] at h0
      refine h0.congr' (Eventually.mono self_mem_nhdsWithin fun u (hu : 0 < u) ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _),
        show 2 * ((m₀ : ℝ) + 1) = ((2 * (m₀ + 1) : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, mul_comm]
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (2 * (m₀ + 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((continuous_pow (2 * (m₀ + 1))).tendsto 0)
    have h0 := ((hlog_pow.add (hpow.const_mul (|Real.eulerMascheroniConstant| +
        (m₀ + 1 : ℕ) + 1))).mul_const S).const_mul ((k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2))
    simp only [mul_zero, add_zero, zero_mul] at h0
    exact h0.congr (fun u ↦ by dsimp only [termBound]; ring)
  have hy_u : ∀ y > 0, y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) =
      (k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * (ufn y) ^ (m₀ + 1) := fun y hy ↦ by
    have h1 := sqrt_two_mul_div_two_rpow hk hy ((m₀ + 1 : ℕ) : ℝ)
    rw [Real.rpow_natCast] at h1
    dsimp only [ufn]
    rw [h1, ← mul_assoc, ← Real.rpow_add (by positivity),
      show -((m₀ + 1 : ℕ) : ℝ) / 2 + ((m₀ + 1 : ℕ) : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hsum_tend : Tendsto Rsum (𝓝[>] 0) (𝓝 0) := by
    simpa [Rsum] using tendsto_finsetSum (Finset.range m₀) fun j _ ↦
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((continuous_pow (2 * (j + 1))).tendsto 0)).const_mul _
  have hzero_D : Tendsto (fun y : ℝ ↦ y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) *
      (Complex.besselY (-((m₀ + 1 : ℕ) : ℝ)) (Real.sqrt (2 * k * y))).re -
      ((-1 : ℝ) ^ (m₀ + 1) / Real.pi) *
        (-(k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (m₀ + 1 : ℕ))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (((hbound_tend.comp hu_tend).const_mul 2).add
      (hsum_tend.comp hu_tend).abs).const_mul (1 / Real.pi))
    filter_upwards [self_mem_nhdsWithin, hu_tend (Ioc_mem_nhdsGT zero_lt_one)] with y (hy : 0 < y)
      hu1
    have hu0 : 0 < ufn y := hu1.1
    have hr0 : 0 < Real.sqrt (2 * k * y) := by positivity
    let D₁ := ∑' j : ℕ, (-1 : ℝ) ^ j * (ufn y) ^ (2 * j + (m₀ + 1)) /
        ((j.factorial : ℝ) * (j + (m₀ + 1)).factorial) *
      (Real.log (ufn y) + Real.eulerMascheroniConstant - (harmonic (j + (m₀ + 1)) : ℝ))
    let D₂ := ∑' n : ℕ, (-1 : ℝ) ^ n * (ufn y) ^ (2 * n + (m₀ + 1)) /
        ((n.factorial : ℝ) * (n + (m₀ + 1)).factorial) *
      (Real.log (ufn y) + Real.eulerMascheroniConstant - (harmonic n : ℝ))
    have hD₁_eq : deriv (fun t : ℝ ↦ Real.besselJ t (Real.sqrt (2 * k * y)))
        ((m₀ + 1 : ℕ) : ℝ) = D₁ :=
      (Real.hasSum_deriv_order_besselJ_natCast hr0 (m₀ + 1)).tsum_eq.symm
    have hD₂_eq : (-1 : ℝ) ^ (m₀ + 1) *
          deriv (fun t : ℝ ↦ Real.besselJ t (Real.sqrt (2 * k * y))) (-((m₀ + 1 : ℕ) : ℝ)) =
        D₂ - ∑ j ∈ Finset.range (m₀ + 1), (((m₀ + 1) - 1 - j).factorial : ℝ) /
          (j.factorial : ℝ) * (ufn y) ^ (2 * (j : ℤ) - (m₀ + 1 : ℕ)) :=
      eq_sub_of_add_eq (Real.hasSum_deriv_order_besselJ_neg_natCast hr0 (m₀ + 1)).tsum_eq.symm
    have hT₁ := abs_tsum_deriv_order_besselJ_le (m₀ + 1) (fun j ↦ harmonic (j + (m₀ + 1)))
      (fun j ↦ have hh := harmonic_nonneg_and_le (j + (m₀ + 1))
        ⟨hh.1, by push_cast at hh ⊢; linarith⟩) hu0 hu1.2
    have hT₂ := abs_tsum_deriv_order_besselJ_le (m₀ + 1) harmonic (fun n ↦
      have hh := harmonic_nonneg_and_le n; ⟨hh.1, by linarith [Nat.cast_nonneg (α := ℝ) (m₀ + 1)]⟩)
      hu0 hu1.2
    have hY_neg : (Complex.besselY (-((m₀ + 1 : ℕ) : ℝ)) (Real.sqrt (2 * k * y))).re =
        ((-1 : ℝ) ^ (m₀ + 1) / Real.pi) * ((D₁ + D₂) - ∑ j ∈ Finset.range (m₀ + 1),
          ((m₀ - j).factorial : ℝ) / (j.factorial : ℝ) *
            (ufn y) ^ (2 * (j : ℤ) - (m₀ + 1 : ℕ))) := by
      rw [show (-((m₀ + 1 : ℕ) : ℝ) : ℂ) = ((-((m₀ + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Real.besselY_eq_re, Real.besselY_neg_natCast, real_besselY_natCast (m₀ + 1) hr0,
        hD₁_eq, hD₂_eq,
        Finset.sum_congr rfl fun j _ ↦ by rw [show (m₀ + 1) - 1 - j = m₀ - j by omega]]; ring
    have hj0 : y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) * (((m₀ - 0).factorial : ℝ) /
        ((0 : ℕ).factorial : ℝ) * (ufn y) ^ (2 * ((0 : ℕ) : ℤ) - (m₀ + 1 : ℕ))) =
        (k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (m₀ + 1 : ℕ) := by
      rw [hy_u y hy, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        show (2 : ℤ) * ((0 : ℕ) : ℤ) - (m₀ + 1 : ℕ) = -((m₀ + 1 : ℕ) : ℤ) by omega, zpow_neg,
        zpow_natCast, show ((m₀ + 1 : ℕ) : ℝ) = (m₀ : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
      field_simp [pow_ne_zero (m₀ + 1) hu0.ne']
    have hrest : ∀ j ∈ Finset.range m₀, y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) *
          (((m₀ - (j + 1)).factorial : ℝ) / ((j + 1).factorial : ℝ) *
            (ufn y) ^ (2 * ((j + 1 : ℕ) : ℤ) - (m₀ + 1 : ℕ))) =
          ((m₀ - 1 - j).factorial : ℝ) / ((j + 1).factorial : ℝ) *
            (k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * (ufn y) ^ (2 * (j + 1)) := fun j _ ↦ by
      have hz : (ufn y) ^ (m₀ + 1) * (ufn y) ^ (2 * ((j + 1 : ℕ) : ℤ) - (m₀ + 1 : ℕ)) =
          (ufn y) ^ (2 * (j + 1)) := by
        rw [← zpow_natCast (ufn y) (m₀ + 1), ← zpow_add₀ hu0.ne',
          show ((m₀ + 1 : ℕ) : ℤ) + (2 * ((j + 1 : ℕ) : ℤ) - (m₀ + 1 : ℕ)) =
            ((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [hy_u y hy, show m₀ - (j + 1) = m₀ - 1 - j by omega]
      linear_combination ((m₀ - 1 - j).factorial : ℝ) / ((j + 1).factorial : ℝ) *
        (k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * hz
    have hsub_eq : y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) *
          (Complex.besselY (-((m₀ + 1 : ℕ) : ℝ)) (Real.sqrt (2 * k * y))).re -
        ((-1 : ℝ) ^ (m₀ + 1) / Real.pi) *
          (-(k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (m₀ + 1 : ℕ)) =
        ((-1 : ℝ) ^ (m₀ + 1) / Real.pi) *
          (y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) * (D₁ + D₂) - Rsum (ufn y)) := by
      rw [hY_neg, mul_left_comm (y ^ (((m₀ + 1 : ℕ) : ℝ) / 2)), mul_sub, Finset.mul_sum,
        Finset.sum_range_succ', Finset.sum_congr rfl hrest, hj0]
      change ((-1 : ℝ) ^ (m₀ + 1) / Real.pi) * _ - _ = _; dsimp only [Rsum]; ring
    have hT_re : |y ^ (((m₀ + 1 : ℕ) : ℝ) / 2) * (D₁ + D₂)| ≤ 2 * termBound (ufn y) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.le _), hy_u y hy]
      exact (mul_le_mul_of_nonneg_left ((abs_add_le D₁ D₂).trans (add_le_add hT₁ hT₂))
        (by positivity)).trans_eq (by
          dsimp only [termBound]
          rw [show 2 * (m₀ + 1) = (m₀ + 1) + (m₀ + 1) by omega, pow_add]; ring)
    rw [Real.norm_eq_abs, hsub_eq, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos Real.pi_pos, one_div]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hT_re le_rfl)) (by positivity)
  have hres := (hzero_D.add_const ((-1 : ℝ) ^ (m₀ + 1) / Real.pi *
      (-(k / 2) ^ (-((m₀ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (m₀ + 1 : ℕ)))).congr fun _ ↦
    sub_add_cancel _ _
  rw [zero_add] at hres
  exact hres.trans_eq (congrArg 𝓝 (by simp only [Nat.succ_eq_add_one]; push_cast; ring))

private lemma real_sin_cos_gamma_eq (C₁ C₂ ν : ℝ) (hsin : Real.sin (Real.pi * ν) ≠ 0) :
    (C₁ - C₂ * (Real.cos (Real.pi * ν) / Real.sin (Real.pi * ν))) *
        (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re =
      (C₁ * Real.sin (Real.pi * ν) - C₂ * Real.cos (Real.pi * ν)) * Real.Gamma ν / Real.pi := by
  have href := Complex.Gamma_mul_Gamma_one_sub (ν : ℂ)
  have hsinC : Complex.sin (Real.pi * (ν : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  have hinv_C : (Complex.Gamma (1 - (ν : ℂ)))⁻¹ =
      Complex.Gamma (ν : ℂ) * Complex.sin (Real.pi * (ν : ℂ)) / Real.pi :=
    inv_eq_of_mul_eq_one_right <| by
      calc Complex.Gamma (1 - (ν : ℂ)) *
            (Complex.Gamma (ν : ℂ) * Complex.sin (Real.pi * (ν : ℂ)) / Real.pi)
          = (Complex.Gamma (ν : ℂ) * Complex.Gamma (1 - (ν : ℂ))) *
              Complex.sin (Real.pi * (ν : ℂ)) / Real.pi := by ring
        _ = Real.pi / Complex.sin (Real.pi * (ν : ℂ)) *
              Complex.sin (Real.pi * (ν : ℂ)) / Real.pi := by rw [href]
        _ = 1 := by
            rw [div_mul_cancel₀ _ hsinC, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  have hinv_re : (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re =
      Real.Gamma ν * Real.sin (Real.pi * ν) / Real.pi := by
    rw [hinv_C, Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hinv_re]; field_simp [hsin, Real.pi_ne_zero]

private lemma feller_bessel_comb_of_sin_ne_zero {ν k y : ℝ} (hk : 0 < k) (hy : 0 < y)
    (hsin : Real.sin (Real.pi * ν) ≠ 0) (C₁ C₂ : ℝ) :
    y ^ (-ν / 2) * (C₁ * (Complex.besselJ (-ν) (Real.sqrt (2 * k * y))).re +
        C₂ * (Complex.besselY (-ν) (Real.sqrt (2 * k * y))).re) =
      (C₁ - C₂ * (Real.cos (Real.pi * ν) / Real.sin (Real.pi * ν))) *
        (y ^ (-ν / 2) * (Complex.besselJ (-ν) (Real.sqrt (2 * k * y))).re) +
      (C₂ / Real.sin (Real.pi * ν)) *
        (y ^ (-ν / 2) * (Complex.besselJ ν (Real.sqrt (2 * k * y))).re) := by
  have hr0 : Real.sqrt (2 * k * y) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hY := Real.besselY_of_sin_ne_zero (ν := -ν)
    (by rw [mul_neg, Real.sin_neg]; exact neg_ne_zero.mpr hsin) hr0
  rw [neg_neg, mul_neg, Real.cos_neg, Real.sin_neg] at hY
  rw [← Complex.ofReal_neg, ← Real.besselY_eq_re (-ν), ← Real.besselJ_eq_re (-ν),
    ← Real.besselJ_eq_re ν, hY]; field_simp [hsin]; ring

private lemma besselJ_neg_natCast_re (m : ℕ) (r : ℝ) :
    (Complex.besselJ (-(m : ℝ)) r).re = (-1 : ℝ) ^ m * (Complex.besselJ (m : ℝ) r).re := by
  rw [← Complex.ofReal_neg, ← Real.besselJ_eq_re (m : ℝ), ← Real.besselJ_eq_re (-(m : ℝ))]
  exact_mod_cast Real.besselJ_neg_int (m : ℤ) r

/-- Unified asymptotic linear growth slope of `cevSeparableSol` as $x \to +\infty$ for all
supercritical parameters $\alpha > 1$ (`main.tex` line 295):
`cevSeparableSol σ α K k C₁ C₂ t x / x` converges to the exact linear slope for both non-integer
and integer Bessel indices $\nu = \mathrm{fellerNu}\,\alpha > 0$. -/
theorem tendsto_cevSeparableSol_div_self_atTop {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    (K : ℝ) {k : ℝ} (hk : 0 < k) (C₁ C₂ t : ℝ) :
    Tendsto (fun x ↦ cevSeparableSol σ α K k C₁ C₂ t x / x) atTop
      (𝓝 (K * Real.exp (-k * t) *
        (((C₁ * Real.sin (Real.pi * fellerNu α) - C₂ * Real.cos (Real.pi * fellerNu α)) *
            Real.Gamma (fellerNu α) / Real.pi) *
          ((k / 2) ^ (-fellerNu α / 2) *
            (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α))))) := by
  have hα_ne : α ≠ 1 := hα.ne'
  set ν : ℝ := fellerNu α
  have hν_pos : 0 < ν := fellerNu_pos hα
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · rw [Real.sin_eq_zero_iff] at hsin; obtain ⟨m, hm⟩ := hsin
    have hm_eq : ν = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hm_pos : 0 < m := by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
    lift m to ℕ using hm_pos.le; rw [Int.cast_natCast] at hm_eq
    have hm1 : 1 ≤ m := by omega
    have hsin0 : Real.sin (Real.pi * fellerNu α) = 0 := by
      rw [show fellerNu α = (m : ℝ) from hm_eq]; simpa [mul_comm] using Real.sin_nat_mul_pi m
    have hcos_eq : Real.cos (Real.pi * fellerNu α) = (-1 : ℝ) ^ m := by
      rw [show fellerNu α = (m : ℝ) from hm_eq, mul_comm]; exact Real.cos_nat_mul_pi m
    have hcoord_mul : ∀ (F : ℂ → ℝ) (x : ℝ), 0 < x →
        (fellerCoord σ α x) ^ ((m : ℝ) / 2) * F (-((m : ℝ) : ℂ)) * (4 * ν ^ 2 / σ ^ 2) ^ (-ν) =
          (fellerCoord σ α x) ^ (-ν / 2) * F (-(ν : ℂ)) / x := fun F x hx ↦ by
      have hy_rpow := fellerCoord_rpow_neg hσ hα hx
      have hy_split : (fellerCoord σ α x) ^ (-ν / 2) =
          (fellerCoord σ α x) ^ ((m : ℝ) / 2) * (fellerCoord σ α x) ^ (-ν) := by
        rw [← Real.rpow_add (fellerCoord_pos hσ hα_ne hx), hm_eq]; congr 1; ring
      dsimp only [ν] at hm_eq hy_split ⊢; rw [hm_eq] at hy_split hy_rpow ⊢
      rw [hy_split, hy_rpow]; field_simp [hx.ne']
    have hJ_zero : Tendsto (fun x : ℝ ↦ ((fellerCoord σ α x) ^ (-ν / 2) *
        (Complex.besselJ (-ν) (Real.sqrt (2 * k * fellerCoord σ α x))).re) / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ ↦ y ^ ((m : ℝ) / 2) *
          (Complex.besselJ (-(m : ℝ)) (Real.sqrt (2 * k * y))).re) (𝓝[>] 0) (𝓝 0) := by
        have hcomb := ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
          ((continuous_pow m).tendsto 0)).const_mul ((-1 : ℝ) ^ m)).mul
          (tendsto_rpow_neg_half_mul_besselJ_pos (ν := (m : ℝ)) hk)
        rw [zero_pow (by omega), mul_zero, zero_mul] at hcomb
        refine hcomb.congr' (Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) ↦ ?_)
        have hpow : y ^ m * y ^ (-(m : ℝ) / 2) = y ^ ((m : ℝ) / 2) := by
          rw [← Real.rpow_natCast y m, ← Real.rpow_add hy]; congr 1; ring
        dsimp only; rw [besselJ_neg_natCast_re]
        linear_combination (-1 : ℝ) ^ m * (Complex.besselJ (m : ℝ) (Real.sqrt (2 * k * y))).re *
          hpow
      refine (((h1.comp (tendsto_fellerCoord_atTop_nhdsGT_zero hσ hα)).mul_const
        ((4 * ν ^ 2 / σ ^ 2) ^ (-ν))).congr' ?_).trans_eq (congrArg 𝓝 (zero_mul _))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hcoord_mul (fun s ↦ (Complex.besselJ s (Real.sqrt (2 * k * fellerCoord σ α x))).re) x hx
    have hY_lim : Tendsto (fun x : ℝ ↦ ((fellerCoord σ α x) ^ (-ν / 2) *
        (Complex.besselY (-ν) (Real.sqrt (2 * k * fellerCoord σ α x))).re) / x) atTop
        (𝓝 (-(-1 : ℝ) ^ m * Real.Gamma (fellerNu α) / Real.pi *
          ((k / 2) ^ (-fellerNu α / 2) * (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α)))) := by
      have h1 := ((tendsto_rpow_half_mul_besselY_neg_natCast_nhdsGT_zero hm1 hk).comp
        (tendsto_fellerCoord_atTop_nhdsGT_zero hσ hα)).mul_const ((4 * ν ^ 2 / σ ^ 2) ^ (-ν))
      refine (h1.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun x hx ↦
        hcoord_mul (fun s ↦ (Complex.besselY s (Real.sqrt (2 * k * fellerCoord σ α x))).re)
          x hx)).trans_eq ?_
      rw [show ν = (m : ℝ) from hm_eq, show fellerNu α = (m : ℝ) from hm_eq, neg_div]
      congr 1; ring
    have hcomb := ((hJ_zero.const_mul C₁).add (hY_lim.const_mul C₂)).const_mul
      (K * Real.exp (-k * t))
    refine (hcomb.congr' (Eventually.of_forall fun x ↦ by
      rw [cevSeparableSol_def, fellerSeparableSol_def]; dsimp only [ν]; ring)).trans_eq ?_
    rw [hsin0, hcos_eq]; dsimp only [ν]; congr 1; ring
  · have hlim1 := tendsto_besselJ_neg_coord_div_self hσ hα hk
    have hlim2 : Tendsto (fun x : ℝ ↦ ((fellerCoord σ α x) ^ (-ν / 2) *
        (Complex.besselJ ν (Real.sqrt (2 * k * fellerCoord σ α x))).re) / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_rpow_neg_half_mul_besselJ_pos (ν := ν) hk).comp
        (tendsto_fellerCoord_atTop_nhdsGT_zero hσ hα)).mul tendsto_inv_atTop_zero
    have hcomb := ((hlim1.const_mul (C₁ - C₂ * (Real.cos (Real.pi * ν) /
        Real.sin (Real.pi * ν)))).add (hlim2.const_mul (C₂ / Real.sin (Real.pi * ν)))).const_mul
      (K * Real.exp (-k * t))
    refine (hcomb.congr' ?_).trans_eq ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [cevSeparableSol_def, fellerSeparableSol_def,
        feller_bessel_comb_of_sin_ne_zero hk (fellerCoord_pos hσ hα_ne hx) hsin C₁ C₂]
      dsimp only [ν]; ring
    · rw [mul_zero, add_zero]
      have halg := real_sin_cos_gamma_eq C₁ C₂ ν hsin; dsimp only [ν] at halg
      congr 1; linear_combination K * Real.exp (-k * t) *
        ((k / 2) ^ (-fellerNu α / 2) * (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α)) * halg

/-- Specialization of `tendsto_cevSeparableSol_div_self_atTop` to `C₂ = 0`, valid for all
`α > 1` without a non-integrality assumption on `fellerNu α`. -/
theorem tendsto_cevSeparableSol_div_self_atTop_of_C₂_zero {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    (K : ℝ) {k : ℝ} (hk : 0 < k) (C₁ t : ℝ) :
    Tendsto (fun x ↦ cevSeparableSol σ α K k C₁ 0 t x / x) atTop
      (𝓝 (K * Real.exp (-k * t) * (C₁ * ((k / 2) ^ (-fellerNu α / 2) *
        (Complex.Gamma (1 - (fellerNu α : ℂ)))⁻¹.re *
        (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α))))) := by
  refine (((tendsto_besselJ_neg_coord_div_self hσ hα hk).const_mul C₁).const_mul
    (K * Real.exp (-k * t))).congr' ?_
  filter_upwards with x
  rw [cevSeparableSol_def, fellerSeparableSol_def, zero_mul, add_zero]; ring

/-- In the supercritical regime $\alpha > 1$, every separable solution `cevSeparableSol` has at
most linear growth $O(x)$ as $x \to +\infty$ (`main.tex` line 295). -/
theorem isBigO_cevSeparableSol_atTop_of_one_lt {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    (K : ℝ) {k : ℝ} (hk : 0 < k) (C₁ C₂ t : ℝ) :
    cevSeparableSol σ α K k C₁ C₂ t =O[atTop] (fun x : ℝ ↦ x) := by
  have hlim := (tendsto_cevSeparableSol_div_self_atTop hσ hα K hk C₁ C₂ t).isBigO_one ℝ
  refine (hlim.mul (isBigO_refl (fun x : ℝ ↦ x) atTop)).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact div_mul_cancel₀ _ hx.ne'
  · exact Eventually.of_forall fun _ ↦ one_mul _

/-- For $\alpha > 3/2$ (where $0 < \nu < 1$), `cevSeparableSol σ α K k C₁ C₂ t x` approaches the
full affine asymptote $A' + B' x$ (`cevSeparableSol ... t x - (A' + B' * x) → 0`) as
$x \to +\infty$ (`main.tex` line 295). -/
theorem tendsto_cevSeparableSol_sub_affine_atTop_of_three_halves_lt {σ α : ℝ}
    (hσ : 0 < σ) (hα : 3 / 2 < α) (K : ℝ) {k : ℝ} (hk : 0 < k) (C₁ C₂ t : ℝ) :
    Tendsto (fun x ↦ cevSeparableSol σ α K k C₁ C₂ t x -
      (K * Real.exp (-k * t) *
        ((C₂ / Real.sin (Real.pi * fellerNu α)) *
          ((k / 2) ^ (fellerNu α / 2) / Real.Gamma (fellerNu α + 1))) +
       K * Real.exp (-k * t) *
        (((C₁ * Real.sin (Real.pi * fellerNu α) - C₂ * Real.cos (Real.pi * fellerNu α)) *
            Real.Gamma (fellerNu α) / Real.pi) *
          ((k / 2) ^ (-fellerNu α / 2) *
            (4 * fellerNu α ^ 2 / σ ^ 2) ^ (-fellerNu α))) * x))
      atTop (𝓝 0) := by
  have hα1 : 1 < α := by linarith
  have hα_ne : α ≠ 1 := hα1.ne'
  set ν : ℝ := fellerNu α
  have hν_pos : 0 < ν := fellerNu_pos hα1
  have hν_lt : ν < 1 := by
    dsimp only [ν]; rw [fellerNu_def, show (-1 : ℝ) / (2 * (1 - α)) = 1 / (2 * (α - 1)) by
      field_simp [show 1 - α ≠ 0 by linarith]; ring]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hsin : Real.sin (Real.pi * ν) ≠ 0 := fun hs ↦ by
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
    have hm_eq : ν = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have : (0 : ℤ) < m ∧ m < (1 : ℤ) :=
      ⟨by exact_mod_cast hm_eq ▸ hν_pos, by exact_mod_cast hm_eq ▸ hν_lt⟩
    omega
  obtain ⟨C₀, hC₀, δ, hδ, hlip⟩ := regularizedHGFun_zero_singleton_lipschitz_near_zero (1 - (ν : ℂ))
  have hy_tend := tendsto_fellerCoord_atTop_nhdsGT_zero hσ hα1
  have hpart1 : Tendsto (fun x : ℝ ↦ (fellerCoord σ α x) ^ (-ν / 2) *
        (Complex.besselJ (-ν) (Real.sqrt (2 * k * fellerCoord σ α x))).re -
      (k / 2) ^ (-ν / 2) * (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re *
        (4 * ν ^ 2 / σ ^ 2) ^ (-ν) * x) atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun y : ℝ ↦ ((k / 2) ^ (-ν / 2) * (C₀ * (k / 2))) * y ^ (1 - ν))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr hν_lt).ne'] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) (Real.continuousAt_rpow_const 0 (1 - ν)
          (Or.inr (sub_pos.mpr hν_lt).le)).tendsto).const_mul ((k / 2) ^ (-ν / 2) * (C₀ * (k / 2)))
    refine squeeze_zero_norm' ?_ (hpow_lim.comp hy_tend)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hy_tend (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : 0 < 2 * δ / k))))] with x hx hy_mem
    set y := fellerCoord σ α x
    have hy : 0 < y := hy_mem.1
    have hy_split : y ^ (-ν / 2) * y ^ (-ν / 2) = y ^ (-ν) := by rw [← Real.rpow_add hy]; ring_nf
    have hw_eq : -((Real.sqrt (2 * k * y) : ℂ) / 2) ^ 2 = ((-(k * y / 2) : ℝ) : ℂ) := by
      rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hJ_eq : y ^ (-ν / 2) * (Complex.besselJ (-ν) (Real.sqrt (2 * k * y))).re -
          (k / 2) ^ (-ν / 2) * (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re *
            (4 * ν ^ 2 / σ ^ 2) ^ (-ν) * x =
        (k / 2) ^ (-ν / 2) * y ^ (-ν) *
          ((Complex.regularizedHGFun 0 {1 - (ν : ℂ)} ((-(k * y / 2) : ℝ) : ℂ)).re -
            (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re) := by
      rw [besselJ_neg_coord_eq hk hy, hw_eq]
      linear_combination (k / 2) ^ (-ν / 2) *
          (Complex.regularizedHGFun 0 {1 - (ν : ℂ)} ((-(k * y / 2) : ℝ) : ℂ)).re * hy_split +
        (k / 2) ^ (-ν / 2) * (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re * fellerCoord_rpow_neg hσ hα1 hx
    have hw_abs : ‖((-(k * y / 2) : ℝ) : ℂ)‖ = k / 2 * y := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; ring
    have hw_le : k / 2 * y ≤ δ := by
      linarith [mul_lt_mul_of_pos_left hy_mem.2 (half_pos hk),
        show k / 2 * (2 * δ / k) = δ by field_simp [hk.ne']]
    have hdiff_le : |(Complex.regularizedHGFun 0 {1 - (ν : ℂ)} ((-(k * y / 2) : ℝ) : ℂ)).re -
          (Complex.Gamma (1 - (ν : ℂ)))⁻¹.re| ≤ C₀ * (k / 2 * y) :=
      (Complex.sub_re _ _ ▸ Complex.abs_re_le_norm _).trans
        ((hlip _ (hw_abs ▸ hw_le)).trans_eq (by rw [hw_abs]))
    have hy_pow : y ^ (-ν) * y = y ^ (1 - ν) := by
      nth_rw 2 [← Real.rpow_one y]; rw [← Real.rpow_add hy]; congr 1; ring
    rw [Real.norm_eq_abs, hJ_eq, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), abs_of_pos (Real.rpow_pos_of_pos hy _)]
    exact (mul_le_mul_of_nonneg_left hdiff_le (by positivity)).trans_eq
      (by dsimp only [Function.comp_apply]; rw [← hy_pow]; ring)
  have hpart2 : Tendsto (fun x : ℝ ↦ (fellerCoord σ α x) ^ (-ν / 2) *
        (Complex.besselJ ν (Real.sqrt (2 * k * fellerCoord σ α x))).re -
      (k / 2) ^ (ν / 2) / Real.Gamma (ν + 1)) atTop (𝓝 0) := by
    have h0 : (k / 2) ^ (ν / 2) * (Complex.Gamma ((ν : ℂ) + 1))⁻¹.re -
        (k / 2) ^ (ν / 2) / Real.Gamma (ν + 1) = 0 := by
      rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        ← Complex.ofReal_inv, Complex.ofReal_re, ← div_eq_mul_inv, sub_self]
    exact h0 ▸ ((tendsto_rpow_neg_half_mul_besselJ_pos (ν := ν) hk).comp hy_tend).sub_const _
  have hcomb := ((hpart1.const_mul (C₁ - C₂ * (Real.cos (Real.pi * ν) /
      Real.sin (Real.pi * ν)))).add (hpart2.const_mul (C₂ / Real.sin (Real.pi * ν)))).const_mul
    (K * Real.exp (-k * t))
  rw [mul_zero, mul_zero, add_zero, mul_zero] at hcomb
  refine hcomb.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun x hx ↦ ?_)
  dsimp only
  rw [cevSeparableSol_def, fellerSeparableSol_def,
    feller_bessel_comb_of_sin_ne_zero hk (fellerCoord_pos hσ hα_ne hx) hsin C₁ C₂]
  have halg := real_sin_cos_gamma_eq C₁ C₂ ν hsin; dsimp only [ν] at halg ⊢
  linear_combination -K * Real.exp (-k * t) *
    ((k / 2) ^ (-ν / 2) * (4 * ν ^ 2 / σ ^ 2) ^ (-ν) * x) * halg

/-- For $\alpha > 1$ with integer Bessel index $\nu = \mathrm{fellerNu}\,\alpha = m$ ($m \ge 1$)
and $C_2 = 0$, the linear $x$-slope vanishes and `cevSeparableSol σ α K k C₁ 0 t x` converges to
a finite constant limit as $x \to +\infty$ (`main.tex` line 295). -/
theorem tendsto_cevSeparableSol_atTop_of_C₂_zero_natCast {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α)
    {m : ℕ} (hν : fellerNu α = m) (K : ℝ) {k : ℝ} (hk : 0 < k) (C₁ t : ℝ) :
    Tendsto (fun x ↦ cevSeparableSol σ α K k C₁ 0 t x) atTop
      (𝓝 (K * Real.exp (-k * t) * C₁ * (-1 : ℝ) ^ m *
        (k / 2) ^ ((m : ℝ) / 2) / (m.factorial : ℝ))) := by
  refine (((tendsto_rpow_neg_half_mul_besselJ_pos (ν := (m : ℝ)) hk).comp
    (tendsto_fellerCoord_atTop_nhdsGT_zero hσ hα)).const_mul
      (K * Real.exp (-k * t) * C₁ * (-1 : ℝ) ^ m)).congr' ?_ |>.trans_eq ?_
  · filter_upwards with x
    rw [cevSeparableSol_def, fellerSeparableSol_def, zero_mul, add_zero, hν,
      besselJ_neg_natCast_re]
    dsimp only [Function.comp_apply]; ring
  · rw [Complex.ofReal_natCast, Complex.Gamma_nat_eq_factorial, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.ofReal_re]
    congr 1; ring

end Papers.arxiv_2501_18721
