module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.HazardAging
public import Papers.arxiv_2505_14713.MarginalFunctions

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tail Comparison, Normalized Typical Extremes, and Lognormal Hazard Rate

Formalization of Remark `\label{rem:gaussian-limit}` (`κ = 1`), Section 3.5, Supplement S2, and
the lognormal hazard rate results in Section 3.6 of `arXiv:2505.14713v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Remark `\label{rem:gaussian-limit}` (L662–665), Section 3.5 (L1073–1108), Section 3.6
  (L1111–1138), and Supplement S2 (L2811–2837).

## Formalization Notes

None for the results in this module; in Remark `\label{rem:gaussian-limit}` (`κ = 1`), the exact
right-tail limit ratio against `N(2 μ, (2 σ)^2)` is proved to be `Real.exp (1 / (4 * σ ^ 2))`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. Exact `κ = 1` Gaussian right-tail ratio (Remark `\label{rem:gaussian-limit}`) -/

private lemma sqrt_two_pi_sq' (σ : ℝ) (hσ : 0 ≤ σ) :
    √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ]

private lemma sqrt_two_sq' (σ : ℝ) (hσ : 0 ≤ σ) : √(2 * σ ^ 2) = σ * √2 := by
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hσ, mul_comm]

private lemma nnreal_coe_sq_ne_zero' {v : ℝ≥0} {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) (hσ : σ ≠ 0) :
    v ≠ 0 :=
  fun h ↦ hσ (sq_eq_zero_iff.mp (by rw [← hv, h, NNReal.coe_zero]))

private lemma half_one_add_erf_quantile' (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    (1 + TauCeti.Real.erf ((μ + σ * √2 * Real.erfInv (2 * p - 1) - μ) / (σ * √2))) / 2 =
      p := by
  have hden : σ * √2 ≠ 0 := by positivity
  rw [show (μ + σ * √2 * Real.erfInv (2 * p - 1) - μ) / (σ * √2) = Real.erfInv (2 * p - 1) by
    field_simp [hden]; ring, Real.erf_erfInv ⟨by linarith, by linarith⟩]; ring

/-- Asymptotic difference `Real.kappaLog 1 x - x / 2 → 0` as `x → ∞`. -/
theorem tendsto_kappaLog_one_sub_half :
    Tendsto (fun x : ℝ ↦ Real.kappaLog 1 x - x / 2) atTop (𝓝 0) := by
  have hev : (fun x : ℝ ↦ Real.kappaLog 1 x - x / 2) =ᶠ[atTop] fun x ↦ -x⁻¹ / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [Real.kappaLog_of_ne_zero one_ne_zero, Real.rpow_one, Real.rpow_neg_one]; ring
  exact Tendsto.congr' hev.symm (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg.div_const 2)

/-- Asymptotic Jacobian factor limit `x ^ (1 - 1) + x ^ (-1 - 1) → 1` as `x → ∞`. -/
theorem tendsto_kappaLog_one_deriv_factor :
    Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) + x ^ (-(1 : ℝ) - 1)) atTop (𝓝 1) := by
  have hev : (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) + x ^ (-(1 : ℝ) - 1)) =ᶠ[atTop]
      fun x ↦ 1 + x ^ (-(2 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [sub_self, Real.rpow_zero]; norm_num
  exact Tendsto.congr' hev.symm
    (by simpa using tendsto_const_nhds.add (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)))

/-- Asymptotic ratio `1` of the Gaussian quadratic exponents for `κ = 1` vs `N(2 μ, (2 σ) ^ 2)`.
-/
theorem tendsto_kappaLog_one_exponent_ratio (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun x : ℝ ↦
        ((Real.kappaLog 1 x - μ) ^ 2 / (2 * σ ^ 2)) /
          ((x - 2 * μ) ^ 2 / (2 * (2 * σ) ^ 2))) atTop (𝓝 1) := by
  have hev : (fun x : ℝ ↦
        ((Real.kappaLog 1 x - μ) ^ 2 / (2 * σ ^ 2)) /
          ((x - 2 * μ) ^ 2 / (2 * (2 * σ) ^ 2))) =ᶠ[atTop]
      fun x ↦ (1 - x⁻¹ / (x - 2 * μ)) ^ 2 := by
    filter_upwards [eventually_gt_atTop (max 0 (2 * μ))] with x hx
    have hx0 : x ≠ 0 := ((le_max_left 0 (2 * μ)).trans_lt hx).ne'
    have hx2 : x - 2 * μ ≠ 0 := sub_ne_zero.mpr ((le_max_right 0 (2 * μ)).trans_lt hx).ne'
    rw [Real.kappaLog_of_ne_zero one_ne_zero, Real.rpow_one, Real.rpow_neg_one]
    field_simp [hσ, hx0, hx2]; ring
  have hsub : Tendsto (fun x : ℝ ↦ x - 2 * μ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(2 * μ)) tendsto_id
  have hdiv : Tendsto (fun x : ℝ ↦ 1 - x⁻¹ / (x - 2 * μ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).div_atTop hsub)
  exact Tendsto.congr' hev.symm (by simpa using hdiv.pow 2)

/-- Exact right-tail PDF ratio at `κ = 1` relative to `N(2 μ, (2 σ) ^ 2)`:
`kappaLogNormalPDFReal μ σ 1 x / gaussianPDFReal (2 * μ) ⟨(2 * σ) ^ 2, _⟩ x →
Real.exp (1 / (4 * σ ^ 2))`. -/
theorem tendsto_kappaLogNormalPDFReal_one_div_gaussianPDFReal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦
        kappaLogNormalPDFReal μ σ 1 x /
          gaussianPDFReal (2 * μ) ⟨(2 * σ) ^ 2, sq_nonneg (2 * σ)⟩ x)
      atTop (𝓝 (Real.exp (1 / (4 * σ ^ 2)))) := by
  let v2 : ℝ≥0 := ⟨(2 * σ) ^ 2, sq_nonneg (2 * σ)⟩; have hv2 : (v2 : ℝ) = (2 * σ) ^ 2 := rfl
  change Tendsto (fun x : ℝ ↦ kappaLogNormalPDFReal μ σ 1 x / gaussianPDFReal (2 * μ) v2 x)
    atTop (𝓝 (Real.exp (1 / (4 * σ ^ 2))))
  have hev : (fun x : ℝ ↦ kappaLogNormalPDFReal μ σ 1 x / gaussianPDFReal (2 * μ) v2 x) =ᶠ[atTop]
      fun x ↦ Real.exp ((2 - 4 * μ * x⁻¹ - x⁻¹ ^ 2) / (8 * σ ^ 2)) *
        (x ^ ((1 : ℝ) - 1) + x ^ (-(1 : ℝ) - 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [kappaLogNormalPDFReal_of_pos μ σ 1 hx, gaussianPDFReal_def, hv2,
      sqrt_two_pi_sq' (2 * σ) (by positivity), Real.kappaLog_of_ne_zero one_ne_zero,
      Real.rpow_one, Real.rpow_neg_one]
    have hpi : √(2 * Real.pi) ≠ 0 := by positivity
    rw [show (1 / (2 * √(2 * Real.pi) * σ)) *
        Real.exp (-(((x - x⁻¹) / (2 * 1) - μ) ^ 2) / (2 * σ ^ 2)) *
        (x ^ ((1 : ℝ) - 1) + x ^ (-(1 : ℝ) - 1)) /
        ((√(2 * Real.pi) * (2 * σ))⁻¹ * Real.exp (-(x - 2 * μ) ^ 2 / (2 * (2 * σ) ^ 2))) =
      ((1 / (2 * √(2 * Real.pi) * σ)) / (√(2 * Real.pi) * (2 * σ))⁻¹) *
        (Real.exp (-(((x - x⁻¹) / (2 * 1) - μ) ^ 2) / (2 * σ ^ 2)) /
          Real.exp (-(x - 2 * μ) ^ 2 / (2 * (2 * σ) ^ 2))) *
        (x ^ ((1 : ℝ) - 1) + x ^ (-(1 : ℝ) - 1)) by ring,
      show (1 / (2 * √(2 * Real.pi) * σ)) / (√(2 * Real.pi) * (2 * σ))⁻¹ = 1 by
        field_simp [hpi, hσ.ne'], one_mul, ← Real.exp_sub,
      show -(((x - x⁻¹) / (2 * 1) - μ) ^ 2) / (2 * σ ^ 2) -
          (-(x - 2 * μ) ^ 2 / (2 * (2 * σ) ^ 2)) =
        (2 - 4 * μ * x⁻¹ - x⁻¹ ^ 2) / (8 * σ ^ 2) by field_simp [hσ.ne', hx.ne']; ring]
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hnum : Tendsto (fun x : ℝ ↦ 2 - 4 * μ * x⁻¹ - x⁻¹ ^ 2) atTop
      (𝓝 (2 - 4 * μ * 0 - 0 ^ 2)) :=
    ((tendsto_const_nhds : Tendsto (fun _ ↦ (2 : ℝ)) atTop _).sub
      (hinv.const_mul (4 * μ))).sub (hinv.pow 2)
  have hexp := (show (2 - 4 * μ * 0 - (0 : ℝ) ^ 2) / (8 * σ ^ 2) = 1 / (4 * σ ^ 2) by
    field_simp [hσ.ne']; ring) ▸ (Real.continuous_exp.tendsto _).comp (hnum.div_const (8 * σ ^ 2))
  exact Tendsto.congr' hev.symm (by simpa using hexp.mul tendsto_kappaLog_one_deriv_factor)

/-! ### 2. Right-tail comparison and normalized typical extremes (Section 3.5 & S2) -/

private lemma tendsto_rpow_inv_kappaLog_pos {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦ x ^ κ / Real.kappaLog κ x) atTop (𝓝 (2 * κ)) := by
  have hev : (fun x : ℝ ↦ x ^ κ / Real.kappaLog κ x) =ᶠ[atTop]
      fun x ↦ (2 * κ) / (1 - x ^ (-2 * κ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx : 0 < x := zero_lt_one.trans hx1
    rw [Real.kappaLog_of_ne_zero hκ.ne',
      show x ^ (-κ) = x ^ κ * x ^ (-2 * κ) by rw [← Real.rpow_add hx]; congr 1; ring]
    have h1 : 1 - x ^ (-2 * κ) ≠ 0 := by
      linarith [Real.rpow_lt_one_of_one_lt_of_neg hx1 (by linarith : -2 * κ < 0)]
    field_simp [hκ.ne', (Real.rpow_pos_of_pos hx κ).ne', h1]
  have hden : Tendsto (fun x : ℝ ↦ 1 - x ^ (-2 * κ)) atTop (𝓝 1) := by
    simpa [neg_mul] using (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop _).sub
      (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * κ))
  have hres := (tendsto_const_nhds : Tendsto (fun _ ↦ 2 * κ) atTop (𝓝 (2 * κ))).div hden one_ne_zero
  rw [div_one] at hres; exact Tendsto.congr' hev.symm hres

private lemma tendsto_kappaLog_div_of_lt {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκκ' : κ < κ') :
    Tendsto (fun x : ℝ ↦ Real.kappaLog κ x / Real.kappaLog κ' x) atTop (𝓝 0) := by
  have hκ' : 0 < κ' := hκ.trans_lt hκκ'
  have hinv := tendsto_rpow_inv_kappaLog_pos hκ'
  rcases hκ.eq_or_lt with rfl | hκpos
  · have hev : (fun x : ℝ ↦ Real.kappaLog 0 x / Real.kappaLog κ' x) =ᶠ[atTop]
        fun x ↦ (Real.log x / x ^ κ') * (x ^ κ' / Real.kappaLog κ' x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      rw [Real.kappaLog_zero_left]
      field_simp [(Real.rpow_pos_of_pos (zero_lt_one.trans hx1) κ').ne']
    exact Tendsto.congr' hev.symm
      (by simpa using (isLittleO_log_rpow_atTop hκ').tendsto_div_nhds_zero.mul hinv)
  · have hev : (fun x : ℝ ↦ Real.kappaLog κ x / Real.kappaLog κ' x) =ᶠ[atTop]
        fun x ↦ ((1 - x ^ (-2 * κ)) / (2 * κ)) * x ^ (κ - κ') *
          (x ^ κ' / Real.kappaLog κ' x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
      have hx : 0 < x := zero_lt_one.trans hx1
      rw [Real.kappaLog_of_ne_zero hκpos.ne',
        show x ^ (-κ) = x ^ κ * x ^ (-2 * κ) by rw [← Real.rpow_add hx]; congr 1; ring,
        show x ^ κ = x ^ (κ - κ') * x ^ κ' by rw [← Real.rpow_add hx]; congr 1; ring]; ring
    have h1 : Tendsto (fun x : ℝ ↦ (1 - x ^ (-2 * κ)) / (2 * κ)) atTop (𝓝 ((1 - 0) / (2 * κ))) :=
      ((tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop _).sub (by
        simpa [neg_mul] using tendsto_rpow_neg_atTop (by positivity : 0 < 2 * κ))).div_const _
    have h2 : Tendsto (fun x : ℝ ↦ x ^ (κ - κ')) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hκκ')
    exact Tendsto.congr' hev.symm (by simpa using (h1.mul h2).mul hinv)

private lemma tendsto_log_div_kappaLog_sq {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.kappaLog κ x ^ 2) atTop (𝓝 0) := by
  have hev : (fun x : ℝ ↦ Real.log x / Real.kappaLog κ x ^ 2) =ᶠ[atTop]
      fun x ↦ (Real.log x / x ^ (2 * κ)) * (x ^ κ / Real.kappaLog κ x) ^ 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx : 0 < x := zero_lt_one.trans hx1
    have h2 : (x ^ κ) ^ 2 = x ^ (2 * κ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
    rw [div_pow, h2]; field_simp [(Real.rpow_pos_of_pos hx (2 * κ)).ne']
  exact Tendsto.congr' hev.symm <| by
    simpa using ((isLittleO_log_rpow_atTop (by positivity : 0 < 2 * κ)).tendsto_div_nhds_zero).mul
      ((tendsto_rpow_inv_kappaLog_pos hκ).pow 2)

/-- Right-tail PDF decay: for `0 ≤ κ < κ'` and `0 < σ`,
`kappaLogNormalPDFReal μ σ κ' x / kappaLogNormalPDFReal μ σ κ x → 0` as `x → ∞`. -/
theorem tendsto_kappaLogNormalPDFReal_div_of_lt (μ : ℝ) {σ κ κ' : ℝ} (hσ : 0 < σ) (hκ : 0 ≤ κ)
    (hκκ' : κ < κ') :
    Tendsto (fun x : ℝ ↦ kappaLogNormalPDFReal μ σ κ' x / kappaLogNormalPDFReal μ σ κ x)
      atTop (𝓝 0) := by
  have hκ' : 0 < κ' := hκ.trans_lt hκκ'
  let E : ℝ → ℝ := fun x ↦ (κ' - κ) * Real.log x -
    ((Real.kappaLog κ' x - μ) ^ 2 - (Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)
  have hE_lim : Tendsto E atTop atBot := by
    have hev : E =ᶠ[atTop] fun x ↦ -(Real.kappaLog κ' x ^ 2 / (2 * σ ^ 2)) *
        ((1 - μ / Real.kappaLog κ' x) ^ 2 - ((Real.kappaLog κ x - μ) / Real.kappaLog κ' x) ^ 2 -
          2 * σ ^ 2 * (κ' - κ) * (Real.log x / Real.kappaLog κ' x ^ 2)) := by
      filter_upwards [(Real.tendsto_kappaLog_atTop κ').eventually_gt_atTop 0] with x hx
      dsimp [E]; field_simp [hσ.ne', hx.ne']; ring
    have hμ_div : Tendsto (fun x ↦ μ / Real.kappaLog κ' x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_kappaLog_atTop κ')).const_mul μ
    have h1 : Tendsto (fun x ↦ (1 - μ / Real.kappaLog κ' x) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop _).sub hμ_div).pow 2
    have h2 : Tendsto (fun x ↦ ((Real.kappaLog κ x - μ) / Real.kappaLog κ' x) ^ 2) atTop (𝓝 0) :=
      by simpa using (((tendsto_kappaLog_div_of_lt hκ hκκ').sub hμ_div).congr'
        (Eventually.of_forall fun _ ↦ by ring)).pow 2
    have h3 : Tendsto (fun x ↦ 2 * σ ^ 2 * (κ' - κ) * (Real.log x / Real.kappaLog κ' x ^ 2))
        atTop (𝓝 0) := by
      simpa using ((tendsto_log_div_kappaLog_sq hκ').const_mul (2 * σ ^ 2 * (κ' - κ)))
    have hlead : Tendsto (fun x ↦ -(Real.kappaLog κ' x ^ 2 / (2 * σ ^ 2))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Real.tendsto_kappaLog_atTop κ')).atTop_div_const (by positivity))
    exact Tendsto.congr' hev.symm
      (Tendsto.atBot_mul_pos zero_lt_one hlead (by simpa using (h1.sub h2).sub h3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (Real.tendsto_exp_atBot.comp hE_lim).const_mul 2)
    (Eventually.of_forall fun x ↦ div_nonneg (kappaLogNormalPDFReal_nonneg μ hσ.le κ' x)
      (kappaLogNormalPDFReal_nonneg μ hσ.le κ x)) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := zero_lt_one.trans hx1
  rw [kappaLogNormalPDFReal_of_pos μ σ κ' hx, kappaLogNormalPDFReal_of_pos μ σ κ hx]
  have hpref : 1 / (2 * √(2 * Real.pi) * σ) ≠ 0 := by positivity
  have hjac :
      (x ^ (κ' - 1) + x ^ (-κ' - 1)) / (x ^ (κ - 1) + x ^ (-κ - 1)) ≤ 2 * x ^ (κ' - κ) := by
    have hnum : x ^ (κ' - 1) + x ^ (-κ' - 1) ≤ 2 * x ^ (κ' - 1) := by
      linarith [Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : -κ' - 1 ≤ κ' - 1)]
    have hden_ge : x ^ (κ - 1) ≤ x ^ (κ - 1) + x ^ (-κ - 1) := by
      linarith [Real.rpow_pos_of_pos hx (-κ - 1)]
    refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hx _) hden_ge).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hx]; congr 2; ring
  have hexp : Real.exp (-((Real.kappaLog κ' x - μ) ^ 2) / (2 * σ ^ 2)) /
        Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-((Real.kappaLog κ' x - μ) ^ 2 - (Real.kappaLog κ x - μ) ^ 2) /
        (2 * σ ^ 2)) := by rw [← Real.exp_sub]; congr 1; ring
  rw [show (1 / (2 * √(2 * Real.pi) * σ)) *
        Real.exp (-((Real.kappaLog κ' x - μ) ^ 2) / (2 * σ ^ 2)) *
        (x ^ (κ' - 1) + x ^ (-κ' - 1)) /
      ((1 / (2 * √(2 * Real.pi) * σ)) * Real.exp (-((Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) *
        (x ^ (κ - 1) + x ^ (-κ - 1))) =
      Real.exp (-((Real.kappaLog κ' x - μ) ^ 2 - (Real.kappaLog κ x - μ) ^ 2) / (2 * σ ^ 2)) *
        ((x ^ (κ' - 1) + x ^ (-κ' - 1)) / (x ^ (κ - 1) + x ^ (-κ - 1))) by
      rw [← hexp]; field_simp [hpref]]
  refine (mul_le_mul_of_nonneg_left hjac (Real.exp_pos _).le).trans_eq ?_
  dsimp [E]
  rw [Real.rpow_def_of_pos hx, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- For `0 < κ` and `0 < σ`, the `κ`-lognormal PDF decays strictly faster than the lognormal PDF
at `∞`. -/
theorem tendsto_kappaLogNormalPDFReal_div_logNormalPDFReal (μ : ℝ) {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) :
    Tendsto (fun x : ℝ ↦
        kappaLogNormalPDFReal μ σ κ x /
          TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) atTop (𝓝 0) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change Tendsto (fun x : ℝ ↦ kappaLogNormalPDFReal μ σ κ x /
    TauCeti.Probability.logNormalPDFReal μ v x) atTop (𝓝 0)
  simpa only [kappaLogNormalPDFReal_zero μ hσ] using
    tendsto_kappaLogNormalPDFReal_div_of_lt μ hσ le_rfl hκ

/-- Normalized typical extreme `q_*(κ) = Q_X(1 - 1 / N) / μ_{0.5}` of the κ-lognormal
distribution. -/
def kappaLogNormalExtremeRatio (μ σ κ N : ℝ) : ℝ :=
  kappaLogNormalQuantile μ σ κ (1 - 1 / N) / kappaLogNormalMedian μ κ

/-- Definitional unfolding of `kappaLogNormalExtremeRatio`. -/
theorem kappaLogNormalExtremeRatio_def (μ σ κ N : ℝ) :
    kappaLogNormalExtremeRatio μ σ κ N =
      kappaLogNormalQuantile μ σ κ (1 - 1 / N) / kappaLogNormalMedian μ κ := by rfl

/-- At `κ = 0`, `kappaLogNormalExtremeRatio` equals
`Real.exp (√(2 * σ ^ 2) * Real.erfInv (1 - 2 / N))`. -/
theorem kappaLogNormalExtremeRatio_zero (μ σ N : ℝ) :
    kappaLogNormalExtremeRatio μ σ 0 N =
      Real.exp (√(2 * σ ^ 2) * Real.erfInv (1 - 2 / N)) := by
  rw [kappaLogNormalExtremeRatio_def, kappaLogNormalQuantile_def, kappaLogNormalMedian_def,
    Real.kappaExp_zero_left, Real.kappaExp_zero_left, ← Real.exp_sub,
    show 2 * (1 - 1 / N) - 1 = 1 - 2 / N by ring]; ring_nf

private lemma hasDerivAt_log_kappaExp (κ y : ℝ) :
    HasDerivAt (fun t ↦ Real.log (Real.kappaExp κ t)) (1 / √(1 + κ ^ 2 * y ^ 2)) y := by
  have hx : 0 < Real.kappaExp κ y := Real.kappaExp_pos κ y
  refine ((Real.hasDerivAt_kappaExp κ y).log hx.ne').congr_deriv ?_
  rw [div_div, mul_comm (√(1 + κ ^ 2 * y ^ 2)) (Real.kappaExp κ y), ← div_div, div_self hx.ne']

/-- Antitonicity of `kappaLogNormalExtremeRatio` in `κ ≥ 0` for `2 ≤ N`. -/
theorem kappaLogNormalExtremeRatio_antitone_kappa (μ σ : ℝ) {κ κ' : ℝ} (hκ : 0 ≤ κ)
    (hκκ' : κ ≤ κ') {N : ℝ} (hN : 2 ≤ N) :
    kappaLogNormalExtremeRatio μ σ κ' N ≤ kappaLogNormalExtremeRatio μ σ κ N := by
  have hNpos : 0 < N := by linarith
  have herf_nn : 0 ≤ Real.erfInv (1 - 2 / N) := by
    rcases (show 0 ≤ 1 - 2 / N by linarith [(div_le_one hNpos).mpr hN]).eq_or_lt with h0 | hpos
    · rw [← h0, Real.erfInv_zero]
    · exact (Real.erfInv_pos_iff.mpr ⟨hpos, by linarith [div_pos two_pos hNpos]⟩).le
  set a : ℝ := √(2 * σ ^ 2) * Real.erfInv (1 - 2 / N)
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) herf_nn
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.kappaExp κ t) - Real.log (Real.kappaExp κ' t)
  have hg_d (t : ℝ) :
      HasDerivAt g (1 / √(1 + κ ^ 2 * t ^ 2) - 1 / √(1 + κ' ^ 2 * t ^ 2)) t :=
    (hasDerivAt_log_kappaExp κ t).sub (hasDerivAt_log_kappaExp κ' t)
  have hg_mono : Monotone g := monotone_of_deriv_nonneg (fun t ↦ (hg_d t).differentiableAt)
    fun t ↦ by
      rw [(hg_d t).deriv, sub_nonneg]
      have hsq : κ ^ 2 ≤ κ' ^ 2 := sq_le_sq' (by linarith) hκκ'
      exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t]))
  have hle : g μ ≤ g (μ + a) := hg_mono (by linarith)
  have hlog : Real.log (Real.kappaExp κ' (μ + a) / Real.kappaExp κ' μ) ≤
      Real.log (Real.kappaExp κ (μ + a) / Real.kappaExp κ μ) := by
    rw [Real.log_div (Real.kappaExp_pos _ _).ne' (Real.kappaExp_pos _ _).ne',
      Real.log_div (Real.kappaExp_pos _ _).ne' (Real.kappaExp_pos _ _).ne']
    dsimp [g] at hle; linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos (Real.kappaExp_pos _ _) (Real.kappaExp_pos _ _)),
    Real.exp_log (div_pos (Real.kappaExp_pos _ _) (Real.kappaExp_pos _ _))] at hexp
  simpa only [kappaLogNormalExtremeRatio_def, kappaLogNormalQuantile_def,
    kappaLogNormalMedian_def, show 2 * (1 - 1 / N) - 1 = 1 - 2 / N by ring] using hexp

/-- For `2 ≤ N` and any `κ : ℝ`, `kappaLogNormalExtremeRatio μ σ κ N` is bounded above by the
lognormal extreme ratio `kappaLogNormalExtremeRatio μ σ 0 N`. -/
theorem kappaLogNormalExtremeRatio_le_logNormal (μ σ κ : ℝ) {N : ℝ} (hN : 2 ≤ N) :
    kappaLogNormalExtremeRatio μ σ κ N ≤ kappaLogNormalExtremeRatio μ σ 0 N := by
  have heq : kappaLogNormalExtremeRatio μ σ κ N = kappaLogNormalExtremeRatio μ σ |κ| N := by
    simp only [kappaLogNormalExtremeRatio_def, kappaLogNormalQuantile_def, kappaLogNormalMedian_def]
    rcases le_or_gt 0 κ with hκ | hκ
    · rw [abs_of_nonneg hκ]
    · rw [abs_of_neg hκ, Real.kappaExp_neg_param, Real.kappaExp_neg_param]
  rw [heq]; exact kappaLogNormalExtremeRatio_antitone_kappa μ σ le_rfl (abs_nonneg κ) hN

/-- Moment-matching parameter inversion between lognormal parameters `(μ', v')` and prescribed
mean `μ_X > 0` and variance `σSq_X ≥ 0`. -/
theorem logNormal_momentMatch_params_iff {μ_X σSq_X : ℝ} (hμ : 0 < μ_X) (hσ : 0 ≤ σSq_X)
    (μ' : ℝ) (v' : ℝ≥0) :
    (∫ x, x ∂TauCeti.Probability.logNormalMeasure μ' v' = μ_X ∧
        Var[id; TauCeti.Probability.logNormalMeasure μ' v'] = σSq_X) ↔
      ((v' : ℝ) = Real.log (1 + σSq_X / μ_X ^ 2) ∧
        μ' = Real.log μ_X - Real.log √(1 + σSq_X / μ_X ^ 2)) := by
  have h1pos : 0 < 1 + σSq_X / μ_X ^ 2 := by positivity
  have hlog_sqrt : Real.log √(1 + σSq_X / μ_X ^ 2) = Real.log (1 + σSq_X / μ_X ^ 2) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow h1pos]; ring
  rw [TauCeti.Probability.integral_id_logNormalMeasure,
    TauCeti.Probability.variance_id_logNormalMeasure]
  constructor
  · rintro ⟨hm, hv⟩
    have hm2 : Real.exp (2 * μ' + (v' : ℝ)) = μ_X ^ 2 := by
      rw [← hm, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hv_eq : Real.exp (v' : ℝ) = 1 + σSq_X / μ_X ^ 2 := by
      rw [hm2] at hv; linarith [(eq_div_iff (sq_pos_of_pos hμ).ne').mpr hv]
    have hv_log : (v' : ℝ) = Real.log (1 + σSq_X / μ_X ^ 2) := by rw [← hv_eq, Real.log_exp]
    have hμ_log : μ' + (v' : ℝ) / 2 = Real.log μ_X := by rw [← hm, Real.log_exp]
    exact ⟨hv_log, by rw [hlog_sqrt, ← hv_log]; linarith⟩
  · rintro ⟨hv_log, hμ_eq⟩
    have hm_exp : Real.exp (μ' + (v' : ℝ) / 2) = μ_X := by
      rw [show μ' + (v' : ℝ) / 2 = Real.log μ_X by rw [hμ_eq, hv_log, hlog_sqrt]; ring,
        Real.exp_log hμ]
    have hm2 : Real.exp (2 * μ' + (v' : ℝ)) = μ_X ^ 2 := by
      rw [← hm_exp, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine ⟨hm_exp, ?_⟩
    rw [hm2, hv_log, Real.exp_log h1pos]; field_simp [hμ.ne']; ring

/-- Quantile function `μ_X + σ_X * √2 * Real.erfInv (2 * p - 1)` of a normal distribution
`N(μ_X, σ_X ^ 2)`. -/
def normalQuantile (μ_X σ_X p : ℝ) : ℝ := μ_X + σ_X * √2 * Real.erfInv (2 * p - 1)

/-- Definitional unfolding of `normalQuantile`. -/
theorem normalQuantile_def (μ_X σ_X p : ℝ) :
    normalQuantile μ_X σ_X p = μ_X + σ_X * √2 * Real.erfInv (2 * p - 1) := by rfl

/-- At `p = 2⁻¹`, `normalQuantile μ_X σ_X 2⁻¹ = μ_X`. -/
@[simp, grind =]
theorem normalQuantile_inv_two (μ_X σ_X : ℝ) : normalQuantile μ_X σ_X 2⁻¹ = μ_X := by
  rw [normalQuantile_def]; norm_num [Real.erfInv_zero]

/-- At `p = 1 / 2`, `normalQuantile μ_X σ_X (1 / 2) = μ_X`. -/
theorem normalQuantile_half (μ_X σ_X : ℝ) : normalQuantile μ_X σ_X (1 / 2) = μ_X := by
  simpa only [one_div] using normalQuantile_inv_two μ_X σ_X

/-- Right-inversion of `cdf (gaussianReal μ_X ⟨σ_X ^ 2, _⟩)` by `normalQuantile` on `(0, 1)`. -/
theorem cdf_gaussianReal_normalQuantile (μ_X : ℝ) {σ_X : ℝ} (hσ : 0 < σ_X) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    cdf (gaussianReal μ_X ⟨σ_X ^ 2, sq_nonneg σ_X⟩) (normalQuantile μ_X σ_X p) = p := by
  let v : ℝ≥0 := ⟨σ_X ^ 2, sq_nonneg σ_X⟩; have hv : (v : ℝ) = σ_X ^ 2 := rfl
  change cdf (gaussianReal μ_X v) (normalQuantile μ_X σ_X p) = p
  rw [TauCeti.Probability.cdf_gaussianReal_eq μ_X (nnreal_coe_sq_ne_zero' hv hσ.ne'),
    normalQuantile_def, hv, sqrt_two_sq' σ_X hσ.le, half_one_add_erf_quantile' μ_X hσ hp0 hp1]

/-- Normalized typical extreme `Q_N(1 - 1 / N) / Q_N(1 / 2)` for a normal distribution
`N(μ_X, σ_X ^ 2)`. -/
def normalExtremeRatio (μ_X σ_X N : ℝ) : ℝ :=
  normalQuantile μ_X σ_X (1 - 1 / N) / normalQuantile μ_X σ_X (1 / 2)

/-- Definitional unfolding of `normalExtremeRatio`. -/
theorem normalExtremeRatio_def (μ_X σ_X N : ℝ) :
    normalExtremeRatio μ_X σ_X N =
      normalQuantile μ_X σ_X (1 - 1 / N) / normalQuantile μ_X σ_X (1 / 2) := by rfl

/-- Explicit formula for `normalExtremeRatio μ_X σ_X N`. -/
theorem normalExtremeRatio_eq (μ_X σ_X N : ℝ) :
    normalExtremeRatio μ_X σ_X N =
      (μ_X + σ_X * √2 * Real.erfInv (1 - 2 / N)) / μ_X := by
  rw [normalExtremeRatio_def, normalQuantile_half, normalQuantile_def,
    show 2 * (1 - 1 / N) - 1 = 1 - 2 / N by ring]

/-- Explicit formula for `normalExtremeRatio` when `μ_X` and `σ_X` match the lognormal mean and
standard deviation for `(μ, σ)`. -/
theorem normalExtremeRatio_matched_logNormal (μ σ N : ℝ) :
    normalExtremeRatio (Real.exp (μ + σ ^ 2 / 2))
        (Real.exp (μ + σ ^ 2 / 2) * √(Real.exp (σ ^ 2) - 1)) N =
      1 + √(2 * (Real.exp (σ ^ 2) - 1)) * Real.erfInv (1 - 2 / N) := by
  rw [normalExtremeRatio_eq, show √(2 * (Real.exp (σ ^ 2) - 1)) = √(Real.exp (σ ^ 2) - 1) * √2 by
    rw [Real.sqrt_mul (by norm_num), mul_comm]]
  field_simp [(Real.exp_pos (μ + σ ^ 2 / 2)).ne']

/-- Asymptotic tail gap between moment-matched normal and lognormal typical extremes:
`normalExtremeRatio μ_X σ_X N / kappaLogNormalExtremeRatio μ σ 0 N → 0` as `N → ∞`. -/
theorem tendsto_normalExtremeRatio_div_logNormalExtremeRatio (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {μ_X : ℝ} (hμX : μ_X ≠ 0) (σ_X : ℝ) :
    Tendsto (fun N : ℝ ↦ normalExtremeRatio μ_X σ_X N / kappaLogNormalExtremeRatio μ σ 0 N)
      atTop (𝓝 0) := by
  set d : ℝ := √(2 * σ ^ 2); have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  rw [show (fun N : ℝ ↦ normalExtremeRatio μ_X σ_X N / kappaLogNormalExtremeRatio μ σ 0 N) =
      fun N ↦ (1 + (σ_X * √2 / μ_X) * Real.erfInv (1 - 2 / N)) *
        Real.exp (-d * Real.erfInv (1 - 2 / N)) by
    ext N; rw [normalExtremeRatio_eq, kappaLogNormalExtremeRatio_zero, div_eq_mul_inv,
      ← Real.exp_neg, show (μ_X + σ_X * √2 * Real.erfInv (1 - 2 / N)) / μ_X =
        1 + (σ_X * √2 / μ_X) * Real.erfInv (1 - 2 / N) by field_simp [hμX], neg_mul]]
  have harg : Tendsto (fun N : ℝ ↦ 1 - 2 / N) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
        ((tendsto_const_nhds : Tendsto (fun _ ↦ (2 : ℝ)) atTop (𝓝 2)).div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      exact Set.mem_Iio.mpr (by linarith [div_pos two_pos hN])
  have hdy : Tendsto (fun y : ℝ ↦ d * y) atTop atTop :=
    (tendsto_id : Tendsto (fun y : ℝ ↦ y) atTop atTop).const_mul_atTop hd
  have hpow : Tendsto (fun y : ℝ ↦ y * Real.exp (-d * y)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdy
    rw [show (fun y : ℝ ↦ y * Real.exp (-d * y)) =
        fun y ↦ d⁻¹ * ((d * y) ^ 1 * Real.exp (-(d * y))) by
      ext y; rw [pow_one]; field_simp [hd.ne']]
    simpa using hcomp.const_mul d⁻¹
  have hneg : Tendsto (fun y : ℝ ↦ -d * y) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hdy).congr fun y ↦ by dsimp; ring
  have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (-d * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hlim :
      Tendsto (fun y : ℝ ↦ (1 + (σ_X * √2 / μ_X) * y) * Real.exp (-d * y)) atTop (𝓝 0) := by
    simpa [add_mul, mul_assoc] using hexp0.add (hpow.const_mul (σ_X * √2 / μ_X))
  exact hlim.comp (Real.tendsto_erfInv_nhdsLT_one.comp harg)

/-! ### 3. Lognormal hazard rate and shared helpers (Section 3.6) -/

/-- Complementary standard Gaussian CDF expressed via `TauCeti.Real.erfc`. -/
theorem one_sub_cdf_gaussianReal_zero_one (y : ℝ) :
    1 - cdf (gaussianReal 0 1) y = (1 / 2) * TauCeti.Real.erfc (y / √2) := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Real.erfc_def]; ring

/-- Nonvanishing of `1 - cdf (gaussianReal 0 1) y`. -/
theorem one_sub_cdf_std_ne_zero (y : ℝ) : 1 - cdf (gaussianReal 0 1) y ≠ 0 :=
  (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero y)).ne'

private lemma survivalFun_logNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 0 < x) :
    survivalFun (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      1 - cdf (gaussianReal 0 1) ((Real.log x - μ) / σ) := by
  rw [survivalFun_def, cdf_logNormalMeasure_eq_gaussian_cdf μ hσ hx]

/-- For `0 < σ`, the `κ`-lognormal survival function is strictly positive everywhere. -/
theorem survivalFun_kappaLogNormalMeasure_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ x : ℝ) :
    0 < survivalFun (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x :=
  survivalFun_pos_iff_cdf_lt_one.mpr (cdf_kappaLogNormalMeasure_lt_one μ hσ κ x)

/-- Survival function of `kappaLogNormalMeasure μ ⟨σ ^ 2, _⟩ κ` on `(0, ∞)`. -/
theorem survivalFun_kappaLogNormalMeasure_eq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    survivalFun (kappaLogNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ κ) x =
      1 - cdf (gaussianReal 0 1) ((Real.kappaLog κ x - μ) / σ) := by
  rw [survivalFun_def, cdf_kappaLogNormalMeasure_eq μ hσ κ x,
    kappaLogNormalCDFReal_eq_normal_cdf μ σ κ hx]

private lemma hasDerivAt_cdf_logNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩))
      (TauCeti.Probability.logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩ x) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have h := hasDerivAt_cdf_kappaLogNormalMeasure μ hσ 0 hx
  change HasDerivAt (cdf (kappaLogNormalMeasure μ v 0)) (kappaLogNormalPDFReal μ σ 0 x) x at h
  rwa [kappaLogNormalMeasure_zero, kappaLogNormalPDFReal_zero μ hσ] at h

/-- Limit `1 - cdf (gaussianReal 0 1) (f x) → 1` when `f x → -∞`. -/
theorem tendsto_one_sub_cdf_gaussian_atBot {l : Filter ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f l atBot) :
    Tendsto (fun x : ℝ ↦ 1 - cdf (gaussianReal 0 1) (f x)) l (𝓝 1) := by
  have h0 : Tendsto (fun y : ℝ ↦ (1 + TauCeti.Real.erf (y / √2)) / 2) atBot (𝓝 0) := by
    have hadd := (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) atBot _).add
      (TauCeti.Real.tendsto_erf_atBot.comp (tendsto_id.atBot_div_const (Real.sqrt_pos.mpr two_pos)))
    rw [show (1 : ℝ) + -1 = 0 by ring] at hadd; simpa [zero_div] using hadd.div_const 2
  have hcdf : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) (f x)) l (𝓝 0) := by
    simpa only [Function.comp_def, ← TauCeti.Probability.cdf_gaussianReal_zero_one] using h0.comp hf
  simpa using (tendsto_const_nhds : Tendsto (fun _ ↦ (1 : ℝ)) l (𝓝 1)).sub hcdf

private lemma tendsto_exp_neg_log_sub_sq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦ Real.exp (-((Real.log x - μ) / σ) ^ 2 / 2 - Real.log x))
      (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hupper : Tendsto (fun x : ℝ ↦ Real.exp (-((-Real.log x) ^ 2 / (16 * σ ^ 2))))
      (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hu).atTop_div_const (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
  filter_upwards [hu.eventually_ge_atTop (max (2 * |μ|) (16 * σ ^ 2))] with x hx
  set u : ℝ := -Real.log x
  have hu1 : 2 * |μ| ≤ u := (le_max_left _ _).trans hx
  have hu2 : 16 * σ ^ 2 ≤ u := (le_max_right _ _).trans hx
  have h1 : u ^ 2 / 4 ≤ (u + μ) ^ 2 := by
    have hlow : u / 2 ≤ u + μ := by linarith [neg_le_abs μ]
    nlinarith [sq_nonneg (u / 2), abs_nonneg μ]
  have h2 : ((Real.log x - μ) / σ) ^ 2 / 2 = (u + μ) ^ 2 / (2 * σ ^ 2) := by
    dsimp [u]; field_simp [hσ.ne']; ring
  have h3 : u ^ 2 / (8 * σ ^ 2) = (u ^ 2 / 4) / (2 * σ ^ 2) := by ring
  have hsq : u ^ 2 / (8 * σ ^ 2) ≤ ((Real.log x - μ) / σ) ^ 2 / 2 := by
    rw [h2, h3]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hu_le : u ≤ u ^ 2 / (16 * σ ^ 2) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hhalf : u ^ 2 / (16 * σ ^ 2) + u ^ 2 / (16 * σ ^ 2) = u ^ 2 / (8 * σ ^ 2) := by ring
  refine Real.exp_le_exp.mpr ?_; dsimp [u] at hsq hu_le hhalf; rw [neg_div]; linarith

/-- Near-zero ratio `cdf (logNormalMeasure μ ⟨σ ^ 2, _⟩) t / t → 0` as `t → 0⁺`. -/
theorem tendsto_cdf_logNormalMeasure_div_nhdsGT_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦
        cdf (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) t / t)
      (𝓝[>] 0) (𝓝 0) := by
  let z : ℝ → ℝ := fun t ↦ (μ - Real.log t) / σ
  have hz_top : Tendsto z (𝓝[>] 0) atTop := by
    dsimp [z]; simpa only [sub_eq_add_neg, Function.comp_def] using
      (tendsto_const_nhds.add_atTop
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).atTop_div_const hσ
  have hupper : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 (z t) / (t * z t)) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun t : ℝ ↦ gaussianPDFReal 0 1 (z t) / (t * z t)) =ᶠ[𝓝[>] 0]
        fun t ↦ (√(2 * Real.pi))⁻¹ *
          Real.exp (-((Real.log t - μ) / σ) ^ 2 / 2 - Real.log t) * (z t)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hinv : Real.exp (-Real.log t) = t⁻¹ := by rw [Real.exp_neg, Real.exp_log ht]
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -((Real.log t - μ) / σ) ^ 2 / 2 - Real.log t = -(z t ^ 2 / 2) + -Real.log t by
          dsimp [z]; ring, Real.exp_add, div_eq_mul_inv, mul_inv, ← hinv]; ring
    have hmid : Tendsto (fun t : ℝ ↦ (√(2 * Real.pi))⁻¹ *
        Real.exp (-((Real.log t - μ) / σ) ^ 2 / 2 - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_exp_neg_log_sub_sq μ hσ).const_mul (√(2 * Real.pi))⁻¹
    exact Tendsto.congr' hev.symm (by simpa using hmid.mul (tendsto_inv_atTop_zero.comp hz_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact div_nonneg (cdf_nonneg _ _) ht.le) ?_
  filter_upwards [self_mem_nhdsWithin, hz_top.eventually_gt_atTop 0] with t (ht : 0 < t) hzt
  rw [cdf_logNormalMeasure_eq_gaussian_cdf μ hσ ht,
    show (Real.log t - μ) / σ = -z t by dsimp [z]; ring,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  have hq : gaussianQ (z t) ≤ gaussianPDFReal 0 1 (z t) / z t :=
    (le_div_iff₀' hzt).mpr (ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal (z t)).le
  exact (div_le_div_of_nonneg_right hq ht.le).trans_eq (by rw [div_div, mul_comm])

/-- Closed-form hazard rate of `TauCeti.Probability.logNormalMeasure` on `(0, ∞)`. -/
theorem hazardRate_logNormalMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.hazardRate
        (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x =
      gaussianPDFReal 0 1 ((Real.log x - μ) / σ) /
        (x * σ * (1 - cdf (gaussianReal 0 1) ((Real.log x - μ) / σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change ProbabilityTheory.hazardRate (TauCeti.Probability.logNormalMeasure μ v) x = _
  have hS : 0 < survivalFun (TauCeti.Probability.logNormalMeasure μ v) x :=
    survivalFun_pos_iff_cdf_lt_one.mpr
      (TauCeti.Probability.cdf_logNormalMeasure_lt_one μ (nnreal_coe_sq_ne_zero' rfl hσ.ne') x)
  rw [ProbabilityTheory.hazardRate_eq_div_of_hasDerivAt (hasDerivAt_cdf_logNormalMeasure μ hσ hx)
      hS, logNormalPDFReal_eq_div_mul_gaussianPDFReal μ hσ hx,
    survivalFun_logNormalMeasure_eq μ hσ hx]
  field_simp [hx.ne', hσ.ne', one_sub_cdf_std_ne_zero ((Real.log x - μ) / σ)]

/-- Near-zero limit `hazardRate (logNormalMeasure μ ⟨σ ^ 2, _⟩) x → 0` as `x → 0⁺`. -/
theorem tendsto_hazardRate_logNormalMeasure_nhdsGT_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate
          (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x)
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun x : ℝ ↦
        ProbabilityTheory.hazardRate
          (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x) =ᶠ[𝓝[>] 0]
      fun x ↦ ((√(2 * Real.pi) * σ)⁻¹ *
          Real.exp (-((Real.log x - μ) / σ) ^ 2 / 2 - Real.log x)) /
        (1 - cdf (gaussianReal 0 1) ((Real.log x - μ) / σ)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hpi : √(2 * Real.pi) ≠ 0 := by positivity
    have hinv : Real.exp (-Real.log x) = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hx]
    rw [hazardRate_logNormalMeasure μ hσ hx, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((Real.log x - μ) / σ) ^ 2 / 2 - Real.log x =
        -(((Real.log x - μ) / σ) ^ 2 / 2) + -Real.log x by ring, Real.exp_add,
      div_eq_mul_inv (b := x * σ * _), mul_inv, mul_inv, ← hinv]
    field_simp [hpi, hx.ne', hσ.ne', one_sub_cdf_std_ne_zero ((Real.log x - μ) / σ)]
  have hnum : Tendsto (fun x : ℝ ↦ (√(2 * Real.pi) * σ)⁻¹ *
      Real.exp (-((Real.log x - μ) / σ) ^ 2 / 2 - Real.log x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_exp_neg_log_sub_sq μ hσ).const_mul (√(2 * Real.pi) * σ)⁻¹
  have hz : Tendsto (fun x : ℝ ↦ (Real.log x - μ) / σ) (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_atBot_add_const_right (𝓝[>] 0) (-μ) Real.tendsto_log_nhdsGT_zero).atBot_div_const hσ
  have hdiv := hnum.div (tendsto_one_sub_cdf_gaussian_atBot hz) one_ne_zero
  rw [zero_div] at hdiv; exact hdiv.congr' hev.symm

/-- Asymptotic equivalence of the lognormal hazard rate `h(x) ~ (log x - μ) / (x * σ ^ 2)` as
`x → ∞`. -/
theorem tendsto_hazardRate_logNormalMeasure_div_asym (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate
            (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x /
          ((Real.log x - μ) / (x * σ ^ 2)))
      atTop (𝓝 1) := by
  let z : ℝ → ℝ := fun x ↦ (Real.log x - μ) / σ
  have hz : Tendsto z atTop atTop := by
    dsimp [z]; simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-μ) Real.tendsto_log_atTop).atTop_div_const hσ
  have hmills : Tendsto (fun x : ℝ ↦ (z x * ProbabilityTheory.millsRatio (z x))⁻¹)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using
      (ProbabilityTheory.tendsto_mul_millsRatio_atTop.comp hz).inv₀ one_ne_zero
  refine hmills.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hz.eventually_gt_atTop 0] with x hx hzx
  rw [hazardRate_logNormalMeasure μ hσ hx, ← ProbabilityTheory.gaussianQ_eq_one_sub_cdf,
    ProbabilityTheory.millsRatio_def]
  have hq : ProbabilityTheory.gaussianQ (z x) ≠ 0 := ProbabilityTheory.gaussianQ_ne_zero (z x)
  dsimp [z] at hzx ⊢; field_simp [hx.ne', hσ.ne', hzx.ne', hq]

/-- Right-tail decay `hazardRate (logNormalMeasure μ ⟨σ ^ 2, _⟩) x → 0` as `x → ∞`. -/
theorem tendsto_hazardRate_logNormalMeasure_atTop (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : ℝ ↦
        ProbabilityTheory.hazardRate
          (TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) x)
      atTop (𝓝 0) := by
  have hasym : Tendsto (fun x : ℝ ↦ (Real.log x - μ) / (x * σ ^ 2)) atTop (𝓝 0) := by
    have hev : (fun x : ℝ ↦ (Real.log x - μ) / (x * σ ^ 2)) =ᶠ[atTop]
        fun x ↦ (Real.log x / x ^ (1 : ℝ) - μ * x⁻¹) / σ ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.rpow_one]; field_simp [hx.ne', hσ.ne']
    exact Tendsto.congr' hev.symm (by
      simpa using (((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul μ)).div_const _)
  have hprod := (tendsto_hazardRate_logNormalMeasure_div_asym μ hσ).mul hasym
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp μ)] with x hx
  have hlog_ne : Real.log x - μ ≠ 0 := by
    linarith [(Real.lt_log_iff_exp_lt ((Real.exp_pos μ).trans hx)).mpr hx]
  exact div_mul_cancel₀ _ (div_ne_zero hlog_ne (mul_ne_zero ((Real.exp_pos μ).trans hx).ne'
    (pow_ne_zero 2 hσ.ne')))

end Papers.arxiv_2505_14713
