module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2506_19582.BesselProfile

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Estimates for the Radial Profile Function and Variance Threshold Comparisons

Formalization of the explicit bounds and asymptotic estimates for the profile function `g₁` and
its inverse `g₁⁻¹`, together with the blow-up variance thresholds `γ*`, `γ*_{cc}`, `γ*_{ks}`,
`γ**`, and `Γ*_ε` and their near-critical (`M → 8π⁺`) and large-mass (`M → +∞`) comparisons,
proved using standard Lean axioms.

## Main declarations

* `exp_neg_le_gProfile_one`, `log_inv_le_gProfileInv_one`: uniform exponential lower bound
  `e^{-r} ≤ g₁(r)` and inverse bound `log (1 / ρ) ≤ g₁⁻¹(ρ)`.
* `gProfile_one_asymptotic`: large-argument asymptotic `g₁(r) ~ √(π r / 2) e^{-r}` as `r → +∞`.
* `vcFun`, `vcFun_def`, `strictAntiOn_vcFun`, `bijOn_vcFun`, `vcInv`, `vcInv_def`,
  `vcInv_gt_half`, `vcFun_vcInv`, `vcInv_vcFun`, `strictAntiOn_vcInv`, `vcInv_bounds`,
  `vcInv_asymptotic_w`, `vcInv_asymptotic_log`: comparison function `v_c(r) = c √r e^{-r}`, its
  inverse `v_c⁻¹` on `(1 / 2, ∞)`, explicit two-sided bounds, and small-argument asymptotics.
* `gProfileInv_one_bounds`, `gProfileInv_one_asymptotic`: explicit two-sided bounds and leading
  asymptotic `g₁⁻¹(ρ) ~ log (1 / ρ)` as `ρ → 0⁺`.
* `wApprox`, `wApprox_def`, `vcInv_comp_gProfile_one_asymptotic`,
  `gProfile_one_comp_vcInv_asymptotic`, `wApprox_comp_gProfile_one_asymptotic`,
  `gProfile_one_comp_wApprox_asymptotic`, `log_inv_comp_gProfile_one_asymptotic`,
  `tendsto_gProfile_one_comp_log_inv_atTop`, `not_gProfile_one_comp_log_inv_asymptotic`:
  asymptotic-inverse properties for `v⁻¹` and `w`, and failure of `h(ρ) = log (1 / ρ)` to be an
  asymptotic right inverse.
* `gammaStar`, `gammaStarCC`, `gammaStarKS`, `gammaDoubleStar`, `gammaExplicit` (with `*_def`
  and boundary lemmas), `gammaDoubleStar_le_gammaStar`, `exists_gammaExplicit_le_gammaStar`:
  variance blow-up thresholds and explicit lower bounds.
* `proposition_progamcc_lower`, `proposition_progamcc_tendsto`: quantitative lower bound and
  divergence `γ*(α, M) / γ*_{cc}(α, M) → +∞` as `M → 8π⁺`.
* `tendsto_gammaStar_zero`, `tendsto_gammaStarCC_zero`, `tendsto_gammaStarKS_zero`,
  `gammaStarCC_div_gammaStarKS_asymptotic_near_crit`,
  `tendsto_gammaStarCC_div_gammaStarKS_atTop_near_crit`,
  `tendsto_gammaStar_div_gammaStarKS_atTop_near_crit`, `tendsto_gammaStarCC_atTop`,
  `tendsto_gammaStarKS_atTop`, `gammaStar_asymptotic_atTop`, `tendsto_gammaStar_atTop`,
  `tendsto_gammaStar_div_gammaStarCC_atTop`, `tendsto_gammaStar_div_gammaStarKS_atTop`:
  near-critical and large-mass variance threshold comparisons.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - `\label{lowerg1}` (`\eqref{uniflowerg}`, `\eqref{uniflowerginv}`): `exp_neg_le_gProfile_one`,
    `log_inv_le_gProfileInv_one`.
  - `\label{propgun}` (`\eqref{minmaxvc}`, `\eqref{g1inverse}`): `gProfile_one_asymptotic`,
    `vcFun`, `strictAntiOn_vcFun`, `bijOn_vcFun`, `vcInv`, `vcInv_bounds`, `vcInv_asymptotic_w`,
    `vcInv_asymptotic_log`, `gProfileInv_one_bounds`, `gProfileInv_one_asymptotic`, `wApprox`,
    `vcInv_comp_gProfile_one_asymptotic`, `gProfile_one_comp_vcInv_asymptotic`,
    `wApprox_comp_gProfile_one_asymptotic`, `gProfile_one_comp_wApprox_asymptotic`,
    `log_inv_comp_gProfile_one_asymptotic`, `not_gProfile_one_comp_log_inv_asymptotic`.
  - `\label{progamcc}` (`\eqref{minquot}`, `\eqref{gamgamcc}`): `proposition_progamcc_lower`,
    `proposition_progamcc_tendsto`.
  - `\label{known}`, `\label{aim}` (`\eqref{gammacc}`, `\eqref{gammaks}`, `\eqref{eqgamma}`,
    `\eqref{eqgamma**}`, `\eqref{GAMMA}`): `gammaStar`, `gammaStarCC`, `gammaStarKS`,
    `gammaDoubleStar`, `gammaExplicit`, `gammaDoubleStar_le_gammaStar`,
    `exists_gammaExplicit_le_gammaStar`, and all near-critical and large-mass comparison limits.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Private analytic helpers -/

private lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ exp (-s)) (Ioi a) := by
  simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) a

private lemma integral_exp_neg_Ioi (a : ℝ) :
    ∫ s in Ioi a, exp (-s) = exp (-a) := by
  have h := integral_exp_mul_Ioi (a := -1) (by norm_num) a
  simpa [neg_one_mul, div_neg, div_one, neg_neg] using h

private lemma integrableOn_gProfile_one_integrand (r : ℝ) :
    IntegrableOn (fun s : ℝ ↦ exp (-(1 * r ^ 2) / (4 * s)) * exp (-s)) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg r]) (by positivity)))

private lemma tendsto_sqrt_atTop' : Tendsto sqrt atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(max b 0) ^ 2, fun _ hx ↦
    (le_max_left b 0).trans ((sqrt_sq (le_max_right b 0)).symm.trans_le (sqrt_le_sqrt hx))⟩

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 2 / √x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop').const_mul (2 : ℝ)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hxpos : 0 < x := by linarith
    have hsq : 0 < √x := sqrt_pos.mpr hxpos
    have hlog : log x ≤ 2 * √x := by
      have h1 : log (√x) ≤ √x := by linarith [log_le_sub_one_of_pos hsq]
      rw [log_sqrt hxpos.le] at h1
      linarith
    calc log x / x ≤ (2 * √x) / x := div_le_div_of_nonneg_right hlog hxpos.le
      _ = 2 / √x := by
        field_simp [hxpos.ne', hsq.ne']
        rw [sq_sqrt hxpos.le]

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun ρ : ℝ ↦ log ρ⁻¹) (𝓝[>] 0) atTop :=
  tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private lemma tendsto_log_const_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ log (c / ρ)) (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun ρ : ℝ ↦ c / ρ) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  exact tendsto_log_atTop.comp hdiv

private lemma exp_one_lt_div_of_lt_div {c ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < c / exp 1) :
    exp 1 < c / ρ :=
  (lt_div_iff₀ hρ0).mpr (by linarith [(lt_div_iff₀ (exp_pos 1)).mp hρ])

private lemma tendsto_wc_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ log ((c / ρ) * √(log (c / ρ)))) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_const_div_nhdsGT_zero hc)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hc (exp_pos 1))] with ρ hρ
  have h1 : exp 1 < c / ρ := exp_one_lt_div_of_lt_div hρ.1 hρ.2
  have hlog : 1 < log (c / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) h1
  have hsq : 1 ≤ √(log (c / ρ)) := by rw [← sqrt_one]; exact sqrt_le_sqrt hlog.le
  exact log_le_log (div_pos hc hρ.1) (le_mul_of_one_le_right (div_pos hc hρ.1).le hsq)

private lemma tendsto_wc_div_log_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ log ((c / ρ) * √(log (c / ρ))) / log ρ⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ρ : ℝ ↦ 1 + log c / log ρ⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ρ : ℝ ↦ log c / log ρ⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_log_inv_nhdsGT_zero).const_mul (log c)
    simpa using tendsto_const_nhds.add h0
  have h2 : Tendsto (fun ρ : ℝ ↦ log (log (c / ρ)) / log (c / ρ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_div_self_atTop.comp (tendsto_log_const_div_nhdsGT_zero hc)
  have hprod : Tendsto (fun ρ : ℝ ↦
      (1 + log c / log ρ⁻¹) * (1 + (1 / 2) * (log (log (c / ρ)) / log (c / ρ))))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.mul (tendsto_const_nhds.add (h2.const_mul (1 / 2 : ℝ)))
  refine hprod.congr' ?_
  have hδ : 0 < min (1 : ℝ) (c / exp 1) := lt_min zero_lt_one (div_pos hc (exp_pos 1))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ < 1 := lt_of_lt_of_le hρ.2 (min_le_left _ _)
  have hρc : ρ < c / exp 1 := lt_of_lt_of_le hρ.2 (min_le_right _ _)
  have hlogρ : 0 < log ρ⁻¹ := log_pos (one_lt_inv₀ hρ0 |>.mpr hρ1)
  have hce : exp 1 < c / ρ := exp_one_lt_div_of_lt_div hρ0 hρc
  have hlogc : 1 < log (c / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hce
  have hsplit : log (c / ρ) = log c + log ρ⁻¹ := by
    rw [div_eq_mul_inv, log_mul hc.ne' (inv_ne_zero hρ0.ne')]
  rw [log_mul (div_pos hc hρ0).ne' (sqrt_pos.mpr (by linarith)).ne',
    log_sqrt (by linarith), hsplit]
  have hsum_ne : log c + log ρ⁻¹ ≠ 0 := by linarith
  have h1' : 1 + log c / log ρ⁻¹ = (log c + log ρ⁻¹) / log ρ⁻¹ := by
    rw [one_add_div hlogρ.ne', add_comm]
  rw [h1']
  set A : ℝ := log c + log ρ⁻¹
  set B : ℝ := log ρ⁻¹
  have hA : A ≠ 0 := hsum_ne
  have hB : B ≠ 0 := hlogρ.ne'
  field_simp [hA, hB]

/-! ### Uniform exponential lower bounds for `g₁` and `g₁⁻¹` -/

/-- Uniform exponential lower bound for the radial profile function: `e^{-r} ≤ g₁(r)` for all
`r ≥ 0`. -/
theorem exp_neg_le_gProfile_one {r : ℝ} (hr : 0 ≤ r) : exp (-r) ≤ gProfile 1 r := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  · rw [gProfile_def]
    have hsub : Ioi (r / 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (half_pos hrpos).le
    have hint : IntegrableOn (fun s : ℝ ↦ exp (-(1 * r ^ 2) / (4 * s)) * exp (-s)) (Ioi 0) :=
      integrableOn_gProfile_one_integrand r
    have h1 : ∫ s in Ioi (r / 2), exp (-(1 * r ^ 2) / (4 * s)) * exp (-s) ≤
        ∫ s in Ioi (0 : ℝ), exp (-(1 * r ^ 2) / (4 * s)) * exp (-s) := by
      refine setIntegral_mono_set hint ?_ hsub.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _ using by positivity
    have h2 : ∫ s in Ioi (r / 2), exp (-(r / 2)) * exp (-s) ≤
        ∫ s in Ioi (r / 2), exp (-(1 * r ^ 2) / (4 * s)) * exp (-s) := by
      refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi (r / 2)).const_mul _)
        (hint.mono_set hsub) measurableSet_Ioi fun s (hs : r / 2 < s) ↦ ?_
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (exp_pos _).le
      have hs0 : 0 < s := lt_trans (half_pos hrpos) hs
      rw [neg_div, neg_le_neg_iff, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hval : ∫ s in Ioi (r / 2), exp (-(r / 2)) * exp (-s) = exp (-r) := by
      rw [integral_const_mul, integral_exp_neg_Ioi, ← exp_add]
      congr 1; ring
    linarith

/-- Uniform logarithmic lower bound for the inverse profile function: `log (1 / ρ) ≤ g₁⁻¹(ρ)` for
all `ρ ∈ (0, 1]`. -/
theorem log_inv_le_gProfileInv_one {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) :
    log ρ⁻¹ ≤ gProfileInv 1 ρ := by
  have hr : 0 ≤ log ρ⁻¹ := log_nonneg ((one_le_inv₀ hρ.1).mpr hρ.2)
  have hle : ρ ≤ gProfile 1 (log ρ⁻¹) := by
    have hexp : exp (-log ρ⁻¹) = ρ := by
      rw [exp_neg, exp_log (inv_pos.mpr hρ.1), inv_inv]
    calc ρ = exp (-log ρ⁻¹) := hexp.symm
      _ ≤ gProfile 1 (log ρ⁻¹) := exp_neg_le_gProfile_one hr
  have hmem : gProfile 1 (log ρ⁻¹) ∈ Ioc 0 1 := (bijOn_gProfile one_pos).mapsTo hr
  have hanti := (strictAntiOn_gProfileInv one_pos).antitoneOn hρ hmem hle
  rwa [gProfileInv_gProfile one_pos hr] at hanti

/-! ### Large-argument asymptotic of `g₁` and comparison function `v_c` -/

/-- Leading large-argument asymptotic of the profile function:
`g₁(r) / (√(π r / 2) e^{-r}) → 1` as `r → +∞`. -/
theorem gProfile_one_asymptotic :
    Tendsto (fun r ↦ gProfile 1 r / (√(π * r / 2) * exp (-r))) atTop (𝓝 1) := by
  refine (Real.tendsto_sqrt_mul_exp_mul_besselK 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [gProfile_one_eq_mul_besselK hr]
  have hsq : √(2 * r / π) * √(π * r / 2) = r := by
    rw [← sqrt_mul (by positivity : 0 ≤ 2 * r / π),
      show 2 * r / π * (π * r / 2) = r ^ 2 by field_simp [pi_pos.ne'],
      sqrt_sq hr.le]
  have hne : √(π * r / 2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  calc √(2 * r / π) * exp r * besselK 1 r
      = (√(2 * r / π) * √(π * r / 2)) * besselK 1 r / (√(π * r / 2) * exp (-r)) := by
        rw [exp_neg]; field_simp [hne, (exp_pos r).ne']
    _ = r * besselK 1 r / (√(π * r / 2) * exp (-r)) := by rw [hsq]

/-- Comparison function `v_c(r) = c √r e^{-r}` used to estimate `g₁⁻¹`. -/
def vcFun (c r : ℝ) : ℝ := c * √r * exp (-r)

/-- Unfolds `vcFun` to `c * √r * exp (-r)`. -/
theorem vcFun_def (c r : ℝ) : vcFun c r = c * √r * exp (-r) := by rfl

/-- At `c = 0`, `v₀(r) = 0`. -/
@[simp]
theorem vcFun_zero_left (r : ℝ) : vcFun 0 r = 0 := by
  simp [vcFun_def]

/-- At `r = 0`, `v_c(0) = 0`. -/
@[simp]
theorem vcFun_zero_right (c : ℝ) : vcFun c 0 = 0 := by
  simp [vcFun_def]

private lemma vcFun_one (c : ℝ) : vcFun c 1 = c * exp (-1) := by
  simp [vcFun_def]

private lemma exp_one_lt_div_of_lt_vcFun_one {c ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < vcFun c 1) :
    exp 1 < c / ρ := by
  rw [vcFun_one, exp_neg, ← div_eq_mul_inv] at hρ
  exact exp_one_lt_div_of_lt_div hρ0 hρ

private lemma vcFun_pos {c r : ℝ} (hc : 0 < c) (hr : 0 < r) : 0 < vcFun c r := by
  rw [vcFun_def]; positivity

private lemma hasDerivAt_vcFun (c : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vcFun c) (c * ((1 - 2 * r) / (2 * √r)) * exp (-r)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c * √x) (c * (1 / (2 * √r))) r :=
    (hasDerivAt_sqrt hr.ne').const_mul c
  have h2 : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-r)) r :=
    (hasDerivAt_neg r).exp.congr_deriv (by ring)
  have hprod := h1.mul h2
  refine hprod.congr_deriv ?_
  have hsq : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  field_simp [hsq]
  rw [sq_sqrt hr.le]; ring

private lemma strictAntiOn_vcFun_Ici {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (vcFun c) (Ici (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (1 / 2)) ?_ fun r hr ↦ ?_
  · exact ((continuous_const.mul continuous_sqrt).mul
      (continuous_exp.comp continuous_neg)).continuousOn
  · rw [interior_Ici] at hr
    have hr0 : 0 < r := by linarith [mem_Ioi.mp hr]
    rw [(hasDerivAt_vcFun c hr0).deriv]
    have hnum : 1 - 2 * r < 0 := by linarith [mem_Ioi.mp hr]
    have hden : 0 < 2 * √r := by positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos hnum hden))
      (exp_pos _)

/-- For `c > 0`, `v_c` is strictly decreasing on `(1 / 2, ∞)`. -/
theorem strictAntiOn_vcFun {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (vcFun c) (Ioi (1 / 2)) :=
  (strictAntiOn_vcFun_Ici hc).mono Ioi_subset_Ici_self

private lemma tendsto_vcFun_atTop (c : ℝ) : Tendsto (vcFun c) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ |c| * (2 * r⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (2 : ℝ)).const_mul |c|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
    fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := by linarith
  have hsq : √r ≤ r := by
    calc √r ≤ √(r ^ 2) := sqrt_le_sqrt (by nlinarith)
      _ = r := sqrt_sq hr0.le
  have hexp : exp (-r) ≤ 2 / r ^ 2 := by
    have hpow := Real.pow_div_factorial_le_exp r hr0.le 2
    have h2 : (2 : ℕ).factorial = 2 := by decide
    rw [h2] at hpow
    rw [exp_neg]
    calc (exp r)⁻¹ ≤ (r ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = 2 / r ^ 2 := by field_simp [hr0.ne']
  rw [norm_eq_abs, vcFun_def, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg r),
    abs_of_pos (exp_pos _)]
  calc |c| * √r * exp (-r) ≤ |c| * r * (2 / r ^ 2) := by gcongr
    _ = |c| * (2 * r⁻¹) := by field_simp [hr0.ne']

/-- For `c > 0`, `v_c` maps `(1 / 2, ∞)` bijectively onto `(0, v_c(1 / 2))`. -/
theorem bijOn_vcFun {c : ℝ} (hc : 0 < c) :
    BijOn (vcFun c) (Ioi (1 / 2)) (Ioo 0 (vcFun c (1 / 2))) := by
  refine ⟨fun r hr ↦ ⟨vcFun_pos hc (by linarith [mem_Ioi.mp hr]),
      strictAntiOn_vcFun_Ici hc self_mem_Ici (Ioi_subset_Ici_self hr) hr⟩,
    (strictAntiOn_vcFun hc).injOn, fun y hy ↦ ?_⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_vcFun_atTop c).eventually (Iio_mem_nhds hy.1))
  have hle : (1 / 2 : ℝ) ≤ max R (1 / 2) := le_max_right R (1 / 2)
  have hcont : ContinuousOn (vcFun c) (Icc (1 / 2) (max R (1 / 2))) :=
    ((continuous_const.mul continuous_sqrt).mul
      (continuous_exp.comp continuous_neg)).continuousOn
  obtain ⟨r, hr, hvr⟩ := intermediate_value_Icc' hle hcont
    ⟨(hR (max R (1 / 2)) (le_max_left R (1 / 2))).le, hy.2.le⟩
  have hrgt : 1 / 2 < r := lt_of_le_of_ne hr.1 fun heq ↦ hy.2.ne (heq ▸ hvr).symm
  exact ⟨r, hrgt, hvr⟩

/-- Inverse of `v_c` on `(1 / 2, ∞)`, defined via `Function.invFunOn`. -/
def vcInv (c ρ : ℝ) : ℝ := Function.invFunOn (vcFun c) (Ioi (1 / 2)) ρ

/-- Unfolds `vcInv` to `Function.invFunOn (vcFun c) (Ioi (1 / 2))`. -/
theorem vcInv_def (c ρ : ℝ) : vcInv c ρ = Function.invFunOn (vcFun c) (Ioi (1 / 2)) ρ := by rfl

/-- For `c > 0` and `ρ ∈ (0, v_c(1 / 2))`, `v_c⁻¹(ρ) > 1 / 2`. -/
theorem vcInv_gt_half {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Ioo 0 (vcFun c (1 / 2))) :
    1 / 2 < vcInv c ρ :=
  Function.invFunOn_mem ((bijOn_vcFun hc).surjOn hρ)

/-- Right inverse identity: `v_c(v_c⁻¹(ρ)) = ρ` for `c > 0` and `ρ ∈ (0, v_c(1 / 2))`. -/
theorem vcFun_vcInv {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Ioo 0 (vcFun c (1 / 2))) :
    vcFun c (vcInv c ρ) = ρ :=
  Function.invFunOn_eq ((bijOn_vcFun hc).surjOn hρ)

/-- Left inverse identity: `v_c⁻¹(v_c(r)) = r` for `c > 0` and `r > 1 / 2`. -/
theorem vcInv_vcFun {c r : ℝ} (hc : 0 < c) (hr : 1 / 2 < r) :
    vcInv c (vcFun c r) = r := by
  have hy : vcFun c r ∈ Ioo 0 (vcFun c (1 / 2)) := (bijOn_vcFun hc).mapsTo hr
  exact (bijOn_vcFun hc).injOn (vcInv_gt_half hc hy) hr (vcFun_vcInv hc hy)

/-- For `c > 0`, `v_c⁻¹(c e^{-1}) = 1`. -/
@[simp]
theorem vcInv_exp_neg_one {c : ℝ} (hc : 0 < c) : vcInv c (c * exp (-1)) = 1 := by
  rw [← vcFun_one c, vcInv_vcFun hc (by norm_num)]

/-- For `c > 0`, `v_c⁻¹` is strictly decreasing on `(0, v_c(1 / 2))`. -/
theorem strictAntiOn_vcInv {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (vcInv c) (Ioo 0 (vcFun c (1 / 2))) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt'
  · exact hlt.ne (by rw [← vcFun_vcInv hc hy₁, ← vcFun_vcInv hc hy₂, heq])
  · have hanti := strictAntiOn_vcFun hc (vcInv_gt_half hc hy₁) (vcInv_gt_half hc hy₂) hlt'
    rw [vcFun_vcInv hc hy₁, vcFun_vcInv hc hy₂] at hanti
    exact hlt.not_gt hanti

/-- Explicit two-sided bounds for `v_c⁻¹(ρ)` on `(0, v_c(1))`:
`log ((c / ρ) √(log (c / ρ))) ≤ v_c⁻¹(ρ) ≤ log ((c / ρ) √(log (c / ρ))) + log (√(2e / (2e - 1)))`.
-/
theorem vcInv_bounds {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Ioo 0 (vcFun c 1)) :
    log ((c / ρ) * √(log (c / ρ))) ≤ vcInv c ρ ∧
      vcInv c ρ ≤ log ((c / ρ) * √(log (c / ρ))) +
        log (√(2 * exp 1 / (2 * exp 1 - 1))) := by
  have hvc1_lt : vcFun c 1 < vcFun c (1 / 2) :=
    strictAntiOn_vcFun_Ici hc self_mem_Ici (by norm_num) (by norm_num)
  have hρ' : ρ ∈ Ioo 0 (vcFun c (1 / 2)) := ⟨hρ.1, hρ.2.trans hvc1_lt⟩
  set r : ℝ := vcInv c ρ
  have hr_half : 1 / 2 < r := vcInv_gt_half hc hρ'
  have hvr : vcFun c r = ρ := vcFun_vcInv hc hρ'
  have hr1 : 1 < r := by
    have hanti := strictAntiOn_vcInv hc hρ' ⟨vcFun_pos hc one_pos, hvc1_lt⟩ hρ.2
    rwa [vcInv_vcFun hc (by norm_num)] at hanti
  have hr0 : 0 < r := by linarith
  have hce : exp 1 < c / ρ := exp_one_lt_div_of_lt_vcFun_one hρ.1 hρ.2
  have hlogc : 1 < log (c / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hce
  have hr_eq : r = log (c / ρ) + log r / 2 := by
    have hexp : exp r = (c / ρ) * √r := by
      rw [vcFun_def, exp_neg] at hvr
      field_simp [hρ.1.ne', (exp_pos r).ne'] at hvr ⊢
      linarith
    have := congrArg log hexp
    rwa [log_exp, log_mul (div_pos hc hρ.1).ne' (sqrt_pos.mpr hr0).ne', log_sqrt hr0.le] at this
  have hlog_div : log r / r ≤ (exp 1)⁻¹ := by
    have h1 : log r ≤ r * (exp 1)⁻¹ := by
      have := add_one_le_exp (log r - 1)
      rw [sub_add_cancel, exp_sub, exp_log hr0, div_eq_mul_inv] at this
      exact this
    exact (div_le_iff₀ hr0).mpr (by linarith)
  have hlog_pos : 0 < log r / (2 * r) := div_pos (log_pos hr1) (by positivity)
  have he2 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hdenom_pos : 0 < 2 * exp 1 - 1 := by linarith
  have hfac_lo : (2 * exp 1 - 1) / (2 * exp 1) ≤ 1 - log r / (2 * r) := by
    have hhalf : log r / (2 * r) ≤ 1 / (2 * exp 1) := by
      rw [show log r / (2 * r) = (log r / r) / 2 by ring]
      calc (log r / r) / 2 ≤ (exp 1)⁻¹ / 2 := by linarith
        _ = 1 / (2 * exp 1) := by field_simp [(exp_pos 1).ne']
    have heq : (2 * exp 1 - 1) / (2 * exp 1) = 1 - 1 / (2 * exp 1) := by
      field_simp [(exp_pos 1).ne']
    linarith
  have hfac_pos : 0 < 1 - log r / (2 * r) :=
    lt_of_lt_of_le (div_pos hdenom_pos (by positivity)) hfac_lo
  have hfac_lt : 1 - log r / (2 * r) < 1 := by linarith
  have hlogc_eq : log (c / ρ) = r * (1 - log r / (2 * r)) := by
    field_simp [hr0.ne']; linarith
  have hlogr_eq : log r = log (log (c / ρ)) - log (1 - log r / (2 * r)) := by
    have := congrArg log hlogc_eq
    rw [log_mul hr0.ne' hfac_pos.ne'] at this
    linarith
  have hdiff : r - log ((c / ρ) * √(log (c / ρ))) = -(log (1 - log r / (2 * r)) / 2) := by
    rw [log_mul (div_pos hc hρ.1).ne' (sqrt_pos.mpr (by linarith)).ne', log_sqrt (by linarith)]
    linarith
  constructor
  · have hneg : log (1 - log r / (2 * r)) < 0 := log_neg hfac_pos hfac_lt
    linarith
  · have hlog_le : log ((2 * exp 1 - 1) / (2 * exp 1)) ≤ log (1 - log r / (2 * r)) :=
      log_le_log (div_pos hdenom_pos (by positivity)) hfac_lo
    have hconst : -(log ((2 * exp 1 - 1) / (2 * exp 1)) / 2) =
        log (√(2 * exp 1 / (2 * exp 1 - 1))) := by
      rw [log_sqrt (div_nonneg (by positivity) hdenom_pos.le),
        ← inv_div (2 * exp 1 - 1) (2 * exp 1), log_inv]; ring
    linarith

/-- Small-argument asymptotic of `v_c⁻¹` relative to `log ((c / ρ) √(log (c / ρ)))`:
`v_c⁻¹(ρ) / log ((c / ρ) √(log (c / ρ))) → 1` as `ρ → 0⁺`. -/
theorem vcInv_asymptotic_w {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ ↦ vcInv c ρ / log ((c / ρ) * √(log (c / ρ)))) (𝓝[>] 0) (𝓝 1) := by
  set K : ℝ := log (√(2 * exp 1 / (2 * exp 1 - 1)))
  have hhi : Tendsto (fun ρ ↦ 1 + K / log ((c / ρ) * √(log (c / ρ)))) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ρ ↦ K / log ((c / ρ) * √(log (c / ρ)))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_wc_atTop hc)).const_mul K
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (vcFun_pos hc one_pos)] with ρ hρ
    have hce : exp 1 < c / ρ := exp_one_lt_div_of_lt_vcFun_one hρ.1 hρ.2
    have hlogc : 1 < log (c / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hce
    have hwpos : 0 < log ((c / ρ) * √(log (c / ρ))) := by
      rw [log_mul (div_pos hc hρ.1).ne' (sqrt_pos.mpr (by linarith)).ne', log_sqrt (by linarith)]
      linarith [log_nonneg hlogc.le]
    exact (one_le_div hwpos).mpr (vcInv_bounds hc hρ).1
  · filter_upwards [Ioo_mem_nhdsGT (vcFun_pos hc one_pos)] with ρ hρ
    have hce : exp 1 < c / ρ := exp_one_lt_div_of_lt_vcFun_one hρ.1 hρ.2
    have hlogc : 1 < log (c / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hce
    have hwpos : 0 < log ((c / ρ) * √(log (c / ρ))) := by
      rw [log_mul (div_pos hc hρ.1).ne' (sqrt_pos.mpr (by linarith)).ne', log_sqrt (by linarith)]
      linarith [log_nonneg hlogc.le]
    calc vcInv c ρ / log ((c / ρ) * √(log (c / ρ)))
        ≤ (log ((c / ρ) * √(log (c / ρ))) + K) / log ((c / ρ) * √(log (c / ρ))) :=
          div_le_div_of_nonneg_right (vcInv_bounds hc hρ).2 hwpos.le
      _ = 1 + K / log ((c / ρ) * √(log (c / ρ))) := by
          rw [add_div, div_self hwpos.ne']

/-- Small-argument logarithmic asymptotic of `v_c⁻¹`: `v_c⁻¹(ρ) / log (1 / ρ) → 1` as `ρ → 0⁺`. -/
theorem vcInv_asymptotic_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ ↦ vcInv c ρ / log ρ⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hmul : Tendsto (fun ρ ↦
      (vcInv c ρ / log ((c / ρ) * √(log (c / ρ)))) *
        (log ((c / ρ) * √(log (c / ρ))) / log ρ⁻¹)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (vcInv_asymptotic_w hc).mul (tendsto_wc_div_log_inv hc)
  refine hmul.congr' ?_
  filter_upwards [(tendsto_wc_atTop hc).eventually (eventually_gt_atTop (0 : ℝ))] with ρ hw
  exact div_mul_div_cancel₀ hw.ne'

/-! ### Pointwise bounds, asymptotics, and asymptotic inverses for `g₁⁻¹` -/

private lemma exists_vcInv_sandwich {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let cMinus := (1 - ε) * √(π / 2)
    let cPlus := (1 + ε) * √(π / 2)
    ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ρ₀ ≤ vcFun cMinus 1 ∧
      ∀ ρ ∈ Ioo 0 ρ₀, vcInv cMinus ρ ≤ gProfileInv 1 ρ ∧ gProfileInv 1 ρ ≤ vcInv cPlus ρ := by
  intro cMinus cPlus
  have hcMinus : 0 < cMinus := mul_pos (sub_pos.mpr hε1) (sqrt_pos.mpr (half_pos pi_pos))
  have hcPlus : 0 < cPlus := mul_pos (by linarith) (sqrt_pos.mpr (half_pos pi_pos))
  have hmem : Ioo (1 - ε) (1 + ε) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (gProfile_one_asymptotic.eventually hmem)
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hRhalf : 1 / 2 < R := by linarith
  have hbound : ∀ r : ℝ, R ≤ r →
      vcFun cMinus r ≤ gProfile 1 r ∧ gProfile 1 r ≤ vcFun cPlus r := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hq := hR₀ r ((le_max_left R₀ 1).trans hr)
    have hden_pos : 0 < √(π * r / 2) * exp (-r) := by positivity
    have hvc : ∀ a : ℝ, vcFun (a * √(π / 2)) r = a * (√(π * r / 2) * exp (-r)) := fun a ↦ by
      rw [vcFun_def, show π * r / 2 = (π / 2) * r by ring, sqrt_mul (by positivity : 0 ≤ π / 2)]
      ring
    rw [hvc (1 - ε), hvc (1 + ε)]
    exact ⟨(lt_div_iff₀ hden_pos).mp hq.1 |>.le, (div_lt_iff₀ hden_pos).mp hq.2 |>.le⟩
  set ρ₀ : ℝ := vcFun cMinus R
  have hρ₀_pos : 0 < ρ₀ := vcFun_pos hcMinus (by linarith)
  have hρ₀_le_gR : ρ₀ ≤ gProfile 1 R := (hbound R le_rfl).1
  have hgR_lt_one : gProfile 1 R < 1 := by
    simpa only [gProfile_zero_arg] using
      strictAntiOn_gProfile one_pos self_mem_Ici (mem_Ici.mpr (by linarith))
        (by linarith : (0 : ℝ) < R)
  have hρ₀_le_vc1 : ρ₀ ≤ vcFun cMinus 1 :=
    (strictAntiOn_vcFun hcMinus).antitoneOn (by norm_num) hRhalf hR1
  have hvc1_lt_half : ∀ {c : ℝ}, 0 < c → vcFun c 1 < vcFun c (1 / 2) := fun hc ↦
    strictAntiOn_vcFun_Ici hc self_mem_Ici (by norm_num) (by norm_num)
  have hvcMinus_le_Plus : vcFun cMinus 1 ≤ vcFun cPlus 1 := by
    rw [vcFun_one, vcFun_one]
    exact mul_le_mul_of_nonneg_right
      (by dsimp [cMinus, cPlus]; nlinarith [sqrt_pos.mpr (half_pos pi_pos)]) (exp_pos _).le
  refine ⟨ρ₀, ⟨hρ₀_pos, lt_of_le_of_lt hρ₀_le_gR hgR_lt_one⟩, hρ₀_le_vc1, fun ρ hρ ↦ ?_⟩
  have hρ_Ioc : ρ ∈ Ioc 0 1 := ⟨hρ.1, (hρ.2.trans (lt_of_le_of_lt hρ₀_le_gR hgR_lt_one)).le⟩
  have hρ_m : ρ ∈ Ioo 0 (vcFun cMinus (1 / 2)) :=
    ⟨hρ.1, hρ.2.trans_le (hρ₀_le_vc1.trans (hvc1_lt_half hcMinus).le)⟩
  have hρ_p : ρ ∈ Ioo 0 (vcFun cPlus (1 / 2)) :=
    ⟨hρ.1, hρ.2.trans_le (hρ₀_le_vc1.trans (hvcMinus_le_Plus.trans (hvc1_lt_half hcPlus).le))⟩
  constructor
  · have hR_lt : R < vcInv cMinus ρ := by
      have := strictAntiOn_vcInv hcMinus hρ_m ((bijOn_vcFun hcMinus).mapsTo hRhalf) hρ.2
      rwa [vcInv_vcFun hcMinus hRhalf] at this
    have hle : ρ ≤ gProfile 1 (vcInv cMinus ρ) :=
      (vcFun_vcInv hcMinus hρ_m).symm.trans_le (hbound _ hR_lt.le).1
    have hanti := (strictAntiOn_gProfileInv one_pos).antitoneOn hρ_Ioc
      ((bijOn_gProfile one_pos).mapsTo (mem_Ici.mpr (by linarith))) hle
    rwa [gProfileInv_gProfile one_pos (by linarith)] at hanti
  · have hR_lt : R < gProfileInv 1 ρ := by
      have hρ_lt_gR : ρ < gProfile 1 R := lt_of_lt_of_le hρ.2 hρ₀_le_gR
      have := strictAntiOn_gProfileInv one_pos hρ_Ioc
        ((bijOn_gProfile one_pos).mapsTo (mem_Ici.mpr (by linarith))) hρ_lt_gR
      rwa [gProfileInv_gProfile one_pos (by linarith)] at this
    have hle : ρ ≤ vcFun cPlus (gProfileInv 1 ρ) :=
      (gProfile_gProfileInv one_pos hρ_Ioc).symm.trans_le (hbound _ hR_lt.le).2
    have hanti := (strictAntiOn_vcInv hcPlus).antitoneOn hρ_p
      ((bijOn_vcFun hcPlus).mapsTo (mem_Ioi.mpr (by linarith))) hle
    rwa [vcInv_vcFun hcPlus (by linarith)] at hanti

/-- Explicit two-sided pointwise bounds for `g₁⁻¹(ρ)` near `0`: for every `ε ∈ (0, 1)`, there
exists `ρ₀ ∈ (0, 1)` such that on `(0, ρ₀)` the profile inverse `g₁⁻¹(ρ)` is strictly positive and
sandwiched between the explicit logarithmic-iterated-logarithmic bounds with constants
`c_± = (1 ± ε) √(π / 2)`. -/
theorem gProfileInv_one_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ioo 0 ρ₀,
      let cMinus := (1 - ε) * √(π / 2)
      let cPlus := (1 + ε) * √(π / 2)
      0 < log ((cMinus / ρ) * √(log (cMinus / ρ))) ∧
        log ((cMinus / ρ) * √(log (cMinus / ρ))) ≤ gProfileInv 1 ρ ∧
        gProfileInv 1 ρ ≤ log ((cPlus / ρ) * √(log (cPlus / ρ))) +
          log (√(2 * exp 1 / (2 * exp 1 - 1))) := by
  obtain ⟨ρ₀, hρ₀, hρ₀_vc, hsand⟩ := exists_vcInv_sandwich hε0 hε1
  set cMinus : ℝ := (1 - ε) * √(π / 2)
  set cPlus : ℝ := (1 + ε) * √(π / 2)
  have hcMinus : 0 < cMinus := mul_pos (sub_pos.mpr hε1) (sqrt_pos.mpr (half_pos pi_pos))
  have hcPlus : 0 < cPlus := mul_pos (by linarith) (sqrt_pos.mpr (half_pos pi_pos))
  refine ⟨ρ₀, hρ₀, fun ρ hρ ↦ ?_⟩
  have hρ_m : ρ ∈ Ioo 0 (vcFun cMinus 1) := ⟨hρ.1, lt_of_lt_of_le hρ.2 hρ₀_vc⟩
  have hρ_p : ρ ∈ Ioo 0 (vcFun cPlus 1) := ⟨hρ.1, lt_of_lt_of_le hρ_m.2 (by
    rw [vcFun_one, vcFun_one]
    exact mul_le_mul_of_nonneg_right
      (by dsimp [cMinus, cPlus]; nlinarith [sqrt_pos.mpr (half_pos pi_pos)]) (exp_pos _).le)⟩
  have hce : exp 1 < cMinus / ρ := exp_one_lt_div_of_lt_vcFun_one hρ.1 hρ_m.2
  have hlogc : 1 < log (cMinus / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hce
  have hwpos : 0 < log ((cMinus / ρ) * √(log (cMinus / ρ))) := by
    rw [log_mul (div_pos hcMinus hρ.1).ne' (sqrt_pos.mpr (by linarith)).ne',
      log_sqrt (by linarith)]
    linarith [log_nonneg hlogc.le]
  exact ⟨hwpos, (vcInv_bounds hcMinus hρ_m).1.trans (hsand ρ hρ).1,
    (hsand ρ hρ).2.trans (vcInv_bounds hcPlus hρ_p).2⟩

/-- Leading small-argument asymptotic of the inverse profile function:
`g₁⁻¹(ρ) / log (1 / ρ) → 1` as `ρ → 0⁺`. -/
theorem gProfileInv_one_asymptotic :
    Tendsto (fun ρ ↦ gProfileInv 1 ρ / log ρ⁻¹) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨ρ₀, hρ₀, _, hsand⟩ := exists_vcInv_sandwich (ε := 1 / 2) (by norm_num) (by norm_num)
  have hcMinus : 0 < (1 - 1 / 2 : ℝ) * √(π / 2) := by positivity
  have hcPlus : 0 < (1 + 1 / 2 : ℝ) * √(π / 2) := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (vcInv_asymptotic_log hcMinus) (vcInv_asymptotic_log hcPlus) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hρ₀.1] with ρ hρ
    have hlog : 0 < log ρ⁻¹ := log_pos ((one_lt_inv₀ hρ.1).mpr (hρ.2.trans hρ₀.2))
    exact div_le_div_of_nonneg_right (hsand ρ hρ).1 hlog.le
  · filter_upwards [Ioo_mem_nhdsGT hρ₀.1] with ρ hρ
    have hlog : 0 < log ρ⁻¹ := log_pos ((one_lt_inv₀ hρ.1).mpr (hρ.2.trans hρ₀.2))
    exact div_le_div_of_nonneg_right (hsand ρ hρ).2 hlog.le

/-- Explicit two-term asymptotic inverse approximation
`w(ρ) = log ((c / ρ) √(log (c / ρ)))` with `c = √(π / 2)`. -/
def wApprox (ρ : ℝ) : ℝ :=
  let c := √(π / 2)
  log ((c / ρ) * √(log (c / ρ)))

/-- Unfolds `wApprox` to `log ((√(π / 2) / ρ) * √(log (√(π / 2) / ρ)))`. -/
theorem wApprox_def (ρ : ℝ) :
    wApprox ρ = let c := √(π / 2); log ((c / ρ) * √(log (c / ρ))) := by rfl

/-- At `ρ = √(π / 2) e^{-1}`, `w(ρ) = 1`. -/
theorem wApprox_crit : wApprox (√(π / 2) * exp (-1)) = 1 := by
  have hc : 0 < √(π / 2) := sqrt_pos.mpr (half_pos pi_pos)
  rw [wApprox_def]
  have hdiv : √(π / 2) / (√(π / 2) * exp (-1)) = exp 1 := by
    rw [exp_neg]; field_simp [hc.ne', (exp_pos 1).ne']
  dsimp only
  rw [hdiv]
  simp

private lemma tendsto_gProfile_one_nhdsGT : Tendsto (gProfile 1) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_gProfile_atTop one_pos)
    (Eventually.of_forall fun r ↦ gProfile_pos zero_le_one r)

/-- Left asymptotic inverse property for `h(ρ) = log (1 / ρ)`:
`log (1 / g₁(r)) / r → 1` as `r → +∞`. -/
theorem log_inv_comp_gProfile_one_asymptotic :
    Tendsto (fun r ↦ log (gProfile 1 r)⁻¹ / r) atTop (𝓝 1) := by
  have hlog_ratio : Tendsto (fun r ↦ log (gProfile 1 r / (√(π * r / 2) * exp (-r))) / r)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun r ↦ log (gProfile 1 r / (√(π * r / 2) * exp (-r)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuousAt_log one_ne_zero).tendsto.comp gProfile_one_asymptotic
    simpa [div_eq_mul_inv] using h0.mul tendsto_inv_atTop_zero
  have hconst : Tendsto (fun r : ℝ ↦ log (√(π / 2)) / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (log (√(π / 2)))
  have hcomb : Tendsto (fun r : ℝ ↦
      1 - log (gProfile 1 r / (√(π * r / 2) * exp (-r))) / r -
        log (√(π / 2)) / r - (1 / 2) * (log r / r)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.sub hlog_ratio).sub hconst).sub
      (tendsto_log_div_self_atTop.const_mul (1 / 2 : ℝ))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hg : 0 < gProfile 1 r := gProfile_pos zero_le_one r
  have hden : 0 < √(π * r / 2) * exp (-r) := by positivity
  have hlog : log (gProfile 1 r) =
      log (gProfile 1 r / (√(π * r / 2) * exp (-r))) + log (√(π / 2)) + log r / 2 - r := by
    rw [log_div hg.ne' hden.ne', log_mul (sqrt_pos.mpr (by positivity)).ne' (exp_pos _).ne',
      log_exp, show π * r / 2 = (π / 2) * r by ring, sqrt_mul (by positivity : 0 ≤ π / 2),
      log_mul (sqrt_pos.mpr (half_pos pi_pos)).ne' (sqrt_pos.mpr hr).ne', log_sqrt hr.le]
    ring
  rw [log_inv, hlog]
  field_simp [hr.ne']; ring

/-- Left asymptotic inverse property for `v⁻¹`: `v⁻¹(g₁(r)) / r → 1` as `r → +∞`, where
`v(r) = √(π r / 2) e^{-r}`. -/
theorem vcInv_comp_gProfile_one_asymptotic :
    Tendsto (fun r ↦ vcInv (√(π / 2)) (gProfile 1 r) / r) atTop (𝓝 1) := by
  have hc : 0 < √(π / 2) := sqrt_pos.mpr (half_pos pi_pos)
  have hcomp := (vcInv_asymptotic_log hc).comp tendsto_gProfile_one_nhdsGT
  have hmul : Tendsto (fun r ↦
      (vcInv (√(π / 2)) (gProfile 1 r) / log (gProfile 1 r)⁻¹) *
        (log (gProfile 1 r)⁻¹ / r)) atTop (𝓝 1) := by
    simpa using hcomp.mul log_inv_comp_gProfile_one_asymptotic
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hg_lt : gProfile 1 r < 1 := by
    simpa only [gProfile_zero_arg] using strictAntiOn_gProfile one_pos self_mem_Ici hr.le hr
  have hlog : 0 < log (gProfile 1 r)⁻¹ :=
    log_pos ((one_lt_inv₀ (gProfile_pos zero_le_one r)).mpr hg_lt)
  exact div_mul_div_cancel₀ hlog.ne'

/-- Right asymptotic inverse property for `v⁻¹`: `g₁(v⁻¹(ρ)) / ρ → 1` as `ρ → 0⁺`, where
`v(r) = √(π r / 2) e^{-r}`. -/
theorem gProfile_one_comp_vcInv_asymptotic :
    Tendsto (fun ρ ↦ gProfile 1 (vcInv (√(π / 2)) ρ) / ρ) (𝓝[>] 0) (𝓝 1) := by
  have hc : 0 < √(π / 2) := sqrt_pos.mpr (half_pos pi_pos)
  have hvc_atTop : Tendsto (vcInv (√(π / 2))) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_wc_atTop hc)
    filter_upwards [Ioo_mem_nhdsGT (vcFun_pos hc one_pos)] with ρ hρ
    exact (vcInv_bounds hc hρ).1
  refine (gProfile_one_asymptotic.comp hvc_atTop).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (vcFun_pos hc (by norm_num : (0 : ℝ) < 1 / 2))] with ρ hρ
  have hr : 0 < vcInv (√(π / 2)) ρ := by linarith [vcInv_gt_half hc hρ]
  have heq : √(π * vcInv (√(π / 2)) ρ / 2) * exp (-vcInv (√(π / 2)) ρ) = ρ := by
    rw [show π * vcInv (√(π / 2)) ρ / 2 = (π / 2) * vcInv (√(π / 2)) ρ by ring,
      sqrt_mul (by positivity : 0 ≤ π / 2)]
    exact vcFun_vcInv hc hρ
  dsimp only [Function.comp_def]
  rw [heq]

/-- Left asymptotic inverse property for `w`: `w(g₁(r)) / r → 1` as `r → +∞`. -/
theorem wApprox_comp_gProfile_one_asymptotic :
    Tendsto (fun r ↦ wApprox (gProfile 1 r) / r) atTop (𝓝 1) := by
  have hc : 0 < √(π / 2) := sqrt_pos.mpr (half_pos pi_pos)
  have hcomp : Tendsto (fun r ↦ wApprox (gProfile 1 r) / log (gProfile 1 r)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, wApprox_def] using
      (tendsto_wc_div_log_inv hc).comp tendsto_gProfile_one_nhdsGT
  have hmul : Tendsto (fun r ↦
      (wApprox (gProfile 1 r) / log (gProfile 1 r)⁻¹) * (log (gProfile 1 r)⁻¹ / r))
      atTop (𝓝 1) := by
    simpa using hcomp.mul log_inv_comp_gProfile_one_asymptotic
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hg_lt : gProfile 1 r < 1 := by
    simpa only [gProfile_zero_arg] using strictAntiOn_gProfile one_pos self_mem_Ici hr.le hr
  have hlog : 0 < log (gProfile 1 r)⁻¹ :=
    log_pos ((one_lt_inv₀ (gProfile_pos zero_le_one r)).mpr hg_lt)
  exact div_mul_div_cancel₀ hlog.ne'

/-- Right asymptotic inverse property for `w`: `g₁(w(ρ)) / ρ → 1` as `ρ → 0⁺`. -/
theorem gProfile_one_comp_wApprox_asymptotic :
    Tendsto (fun ρ ↦ gProfile 1 (wApprox ρ) / ρ) (𝓝[>] 0) (𝓝 1) := by
  have hc : 0 < √(π / 2) := sqrt_pos.mpr (half_pos pi_pos)
  have hw_atTop : Tendsto wApprox (𝓝[>] 0) atTop := by
    have hw : wApprox = fun ρ ↦ log ((√(π / 2) / ρ) * √(log (√(π / 2) / ρ))) :=
      funext wApprox_def
    rw [hw]
    exact tendsto_wc_atTop hc
  have h1 : Tendsto (fun ρ ↦ gProfile 1 (wApprox ρ) /
      (√(π * wApprox ρ / 2) * exp (-wApprox ρ))) (𝓝[>] 0) (𝓝 1) :=
    gProfile_one_asymptotic.comp hw_atTop
  have h2 : Tendsto (fun ρ ↦ √(π * wApprox ρ / 2) * exp (-wApprox ρ) / ρ) (𝓝[>] 0) (𝓝 1) := by
    have harg : Tendsto (fun ρ ↦
        √(1 + log (log (√(π / 2) / ρ)) / (2 * log (√(π / 2) / ρ)))) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun ρ ↦ log (log (√(π / 2) / ρ)) / (2 * log (√(π / 2) / ρ)))
          (𝓝[>] 0) (𝓝 0) := by
        have h := tendsto_log_div_self_atTop.comp (tendsto_log_const_div_nhdsGT_zero hc)
        simpa [Function.comp_def, div_mul_eq_div_div, div_eq_mul_inv, mul_assoc] using
          h.mul_const (2⁻¹ : ℝ)
      have h1' : Tendsto (fun ρ ↦ 1 + log (log (√(π / 2) / ρ)) / (2 * log (√(π / 2) / ρ)))
          (𝓝[>] 0) (𝓝 1) := by simpa using tendsto_const_nhds.add h0
      simpa [Function.comp_def, sqrt_one] using (continuous_sqrt.tendsto 1).comp h1'
    refine harg.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hc (exp_pos 1))] with ρ hρ
    have hce : exp 1 < √(π / 2) / ρ := exp_one_lt_div_of_lt_div hρ.1 hρ.2
    have hL : 1 < log (√(π / 2) / ρ) := by rw [← log_exp 1]; exact log_lt_log (exp_pos 1) hce
    have hw_eq : wApprox ρ = log (√(π / 2) / ρ) + log (log (√(π / 2) / ρ)) / 2 := by
      rw [wApprox_def, log_mul (div_pos hc hρ.1).ne' (sqrt_pos.mpr (by linarith)).ne',
        log_sqrt (by linarith)]
    have hw_pos : 0 < wApprox ρ := by rw [hw_eq]; linarith [log_nonneg hL.le]
    have hexp : exp (-wApprox ρ) = ρ / (√(π / 2) * √(log (√(π / 2) / ρ))) := by
      rw [wApprox_def, exp_neg, exp_log (mul_pos (div_pos hc hρ.1) (sqrt_pos.mpr (by linarith)))]
      field_simp [hρ.1.ne', hc.ne', (sqrt_pos.mpr (by linarith : 0 < log (√(π / 2) / ρ))).ne']
    rw [show π * wApprox ρ / 2 = (π / 2) * wApprox ρ by ring,
      sqrt_mul (by positivity : 0 ≤ π / 2), hexp]
    have hsimp : √(π / 2) * √(wApprox ρ) * (ρ / (√(π / 2) * √(log (√(π / 2) / ρ)))) / ρ =
        √(wApprox ρ / log (√(π / 2) / ρ)) := by
      rw [sqrt_div hw_pos.le]
      field_simp [hρ.1.ne', hc.ne', (sqrt_pos.mpr (by linarith : 0 < log (√(π / 2) / ρ))).ne']
    rw [hsimp]
    congr 1
    rw [hw_eq]; field_simp [(by linarith : log (√(π / 2) / ρ) ≠ 0)]
  have hmul : Tendsto (fun ρ ↦
      (gProfile 1 (wApprox ρ) / (√(π * wApprox ρ / 2) * exp (-wApprox ρ))) *
        (√(π * wApprox ρ / 2) * exp (-wApprox ρ) / ρ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [hw_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with ρ hw
  exact div_mul_div_cancel₀ (by positivity : √(π * wApprox ρ / 2) * exp (-wApprox ρ) ≠ 0)

/-- Divergence of `g₁(log (1 / ρ)) / ρ` to `+∞` as `ρ → 0⁺`. -/
theorem tendsto_gProfile_one_comp_log_inv_atTop :
    Tendsto (fun ρ ↦ gProfile 1 (log ρ⁻¹) / ρ) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ρ ↦ gProfile 1 (log ρ⁻¹) /
      (√(π * log ρ⁻¹ / 2) * exp (-log ρ⁻¹))) (𝓝[>] 0) (𝓝 1) :=
    gProfile_one_asymptotic.comp tendsto_log_inv_nhdsGT_zero
  have h2 : Tendsto (fun ρ ↦ √(π * log ρ⁻¹ / 2)) (𝓝[>] 0) atTop := by
    have hlin : Tendsto (fun ρ ↦ (π / 2) * log ρ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_log_inv_nhdsGT_zero.const_mul_atTop (half_pos pi_pos)
    refine (tendsto_sqrt_atTop'.comp hlin).congr fun ρ ↦ ?_
    dsimp only [Function.comp_def]
    congr 1; ring
  refine (h1.pos_mul_atTop one_pos h2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  have hlog : 0 < log ρ⁻¹ := log_pos ((one_lt_inv₀ hρ.1).mpr hρ.2)
  have hexp : exp (-log ρ⁻¹) = ρ := by rw [exp_neg, exp_log (inv_pos.mpr hρ.1), inv_inv]
  have hsq_ne : √(π * log ρ⁻¹ / 2) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [hexp, mul_comm _ ρ, ← div_div, div_mul_cancel₀ _ hsq_ne]

/-- Failure of `h(ρ) = log (1 / ρ)` to be an asymptotic right inverse of `g₁`:
`g₁(log (1 / ρ)) / ρ` does not tend to `1` as `ρ → 0⁺`. -/
theorem not_gProfile_one_comp_log_inv_asymptotic :
    ¬ Tendsto (fun ρ ↦ gProfile 1 (log ρ⁻¹) / ρ) (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_nhds_of_tendsto_atTop tendsto_gProfile_one_comp_log_inv_atTop 1

/-! ### Variance blow-up thresholds and explicit lower bounds -/

/-- Main variance blow-up threshold `γ*(α, M) = (1 / (2α)) (g₁⁻¹(8π / M))²`. -/
def gammaStar (α M : ℝ) : ℝ :=
  (1 / (2 * α)) * (gProfileInv 1 (8 * π / M)) ^ 2

/-- Unfolds `gammaStar` to `(1 / (2 * α)) * (gProfileInv 1 (8 * π / M)) ^ 2`. -/
theorem gammaStar_def (α M : ℝ) :
    gammaStar α M = (1 / (2 * α)) * (gProfileInv 1 (8 * π / M)) ^ 2 := by rfl

/-- At the critical mass `M = 8π`, `γ*(α, 8π) = 0`. -/
@[simp]
theorem gammaStar_crit (α : ℝ) : gammaStar α (8 * π) = 0 := by
  simp [gammaStar_def]

/-- Calvez–Corrias variance blow-up threshold
`γ*_{cc}(C, α, M) = (M - 8π)² / (4 α C² M²)`. -/
def gammaStarCC (C α M : ℝ) : ℝ :=
  (M - 8 * π) ^ 2 / (4 * α * C ^ 2 * M ^ 2)

/-- Unfolds `gammaStarCC` to `(M - 8 * π) ^ 2 / (4 * α * C ^ 2 * M ^ 2)`. -/
theorem gammaStarCC_def (C α M : ℝ) :
    gammaStarCC C α M = (M - 8 * π) ^ 2 / (4 * α * C ^ 2 * M ^ 2) := by rfl

/-- At the critical mass `M = 8π`, `γ*_{cc}(C, α, 8π) = 0`. -/
@[simp]
theorem gammaStarCC_crit (C α : ℝ) : gammaStarCC C α (8 * π) = 0 := by
  simp [gammaStarCC_def]

/-- Kozono–Sugiyama variance blow-up threshold
`γ*_{ks}(α, M) = (1 / (8α)) ((M - 8π) / (M + 8π)) (log (2M / (M + 8π)))²`. -/
def gammaStarKS (α M : ℝ) : ℝ :=
  (1 / (8 * α)) * ((M - 8 * π) / (M + 8 * π)) * (log (2 * M / (M + 8 * π))) ^ 2

/-- Unfolds `gammaStarKS` to its explicit logarithmic formula. -/
theorem gammaStarKS_def (α M : ℝ) :
    gammaStarKS α M =
      (1 / (8 * α)) * ((M - 8 * π) / (M + 8 * π)) * (log (2 * M / (M + 8 * π))) ^ 2 := by rfl

/-- At the critical mass `M = 8π`, `γ*_{ks}(α, 8π) = 0`. -/
@[simp]
theorem gammaStarKS_crit (α : ℝ) : gammaStarKS α (8 * π) = 0 := by
  simp [gammaStarKS_def]

/-- Explicit logarithmic variance blow-up threshold
`γ**(α, M) = (1 / (2α)) (log (M / (8π)))²`. -/
def gammaDoubleStar (α M : ℝ) : ℝ :=
  (1 / (2 * α)) * (log (M / (8 * π))) ^ 2

/-- Unfolds `gammaDoubleStar` to `(1 / (2 * α)) * (log (M / (8 * π))) ^ 2`. -/
theorem gammaDoubleStar_def (α M : ℝ) :
    gammaDoubleStar α M = (1 / (2 * α)) * (log (M / (8 * π))) ^ 2 := by rfl

/-- At the critical mass `M = 8π`, `γ**(α, 8π) = 0`. -/
@[simp]
theorem gammaDoubleStar_crit (α : ℝ) : gammaDoubleStar α (8 * π) = 0 := by
  simp [gammaDoubleStar_def]

/-- Explicit large-mass variance blow-up threshold
`Γ*_ε(α, M) = (1 / (2α)) (log ((c_ε M / (8π)) √(log (c_ε M / (8π)))))²`
with `c_ε = (1 - ε) √(π / 2)`. -/
def gammaExplicit (ε α M : ℝ) : ℝ :=
  let cε := (1 - ε) * √(π / 2)
  (1 / (2 * α)) * (log ((cε * M / (8 * π)) * √(log (cε * M / (8 * π))))) ^ 2

/-- Unfolds `gammaExplicit` to its defining expression. -/
theorem gammaExplicit_def (ε α M : ℝ) :
    gammaExplicit ε α M =
      let cε := (1 - ε) * √(π / 2)
      (1 / (2 * α)) * (log ((cε * M / (8 * π)) * √(log (cε * M / (8 * π))))) ^ 2 := by rfl

/-- Uniform threshold comparison: `γ**(α, M) ≤ γ*(α, M)` for all `α > 0` and `M > 8π`. -/
theorem gammaDoubleStar_le_gammaStar {α M : ℝ} (hα : 0 < α) (hM : 8 * π < M) :
    gammaDoubleStar α M ≤ gammaStar α M := by
  have h8π : 0 < 8 * π := by positivity
  have hM0 : 0 < M := lt_trans h8π hM
  have hρ : 8 * π / M ∈ Ioc 0 1 := ⟨div_pos h8π hM0, (div_le_one hM0).mpr hM.le⟩
  have hle : log (M / (8 * π)) ≤ gProfileInv 1 (8 * π / M) := by
    simpa only [inv_div] using log_inv_le_gProfileInv_one hρ
  have hnn : 0 ≤ log (M / (8 * π)) := log_nonneg ((one_le_div h8π).mpr hM.le)
  rw [gammaDoubleStar_def, gammaStar_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) (by positivity)

/-- Large-mass explicit threshold comparison: for every `ε ∈ (0, 1)`, there exists `M_ε > 8π`
such that `Γ*_ε(α, M) ≤ γ*(α, M)` for all `α > 0` and `M > M_ε`. -/
theorem exists_gammaExplicit_le_gammaStar {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Mε > 8 * π, ∀ {α M : ℝ}, 0 < α → Mε < M → gammaExplicit ε α M ≤ gammaStar α M := by
  obtain ⟨ρ₀, hρ₀, hbd⟩ := gProfileInv_one_bounds hε0 hε1
  have h8π : 0 < 8 * π := by positivity
  refine ⟨8 * π / ρ₀, (lt_div_iff₀ hρ₀.1).mpr (by nlinarith [hρ₀.2]), fun {α M} hα hM ↦ ?_⟩
  have hM0 : 0 < M := lt_trans (div_pos h8π hρ₀.1) hM
  have hρ : 8 * π / M ∈ Ioo 0 ρ₀ := ⟨div_pos h8π hM0, (div_lt_iff₀ hM0).mpr
    (((div_lt_iff₀ hρ₀.1).mp hM).trans_eq (mul_comm _ _))⟩
  obtain ⟨hpos, hle, _⟩ := hbd (8 * π / M) hρ
  have hdiv : ((1 - ε) * √(π / 2)) / (8 * π / M) = (1 - ε) * √(π / 2) * M / (8 * π) := by
    field_simp [h8π.ne', hM0.ne']
  rw [hdiv] at hpos hle
  rw [gammaExplicit_def, gammaStar_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hle 2) (by positivity)

/-! ### Quantitative near-critical comparison between `γ*` and `γ*_{cc}` -/

private lemma one_sub_exp_neg_le_rpow {x β : ℝ} (hx : 0 ≤ x) (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 - exp (-x) ≤ x ^ (1 - β) := by
  have hθ0 : 0 ≤ 1 - β := by linarith
  have hθ1 : 1 - β ≤ 1 := by linarith
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp [show (1 - β : ℝ) ≠ 0 by linarith]
    · calc 1 - exp (-x) ≤ x := by linarith [add_one_le_exp (-x)]
        _ = x ^ (1 : ℝ) := (rpow_one x).symm
        _ ≤ x ^ (1 - β) := rpow_le_rpow_of_exponent_ge hxpos hx1 hθ1
  · calc 1 - exp (-x) ≤ 1 := by linarith [exp_pos (-x)]
      _ ≤ x ^ (1 - β) := one_le_rpow hx1.le hθ0

private lemma one_sub_gProfile_one_le {r β : ℝ} (hr : 0 < r) (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 - gProfile 1 r ≤ (4 ^ (β - 1) * Gamma β) * r ^ (2 - 2 * β) := by
  rw [gProfile_def]
  nth_rw 1 [← integral_exp_neg_Ioi_zero]
  rw [← integral_sub (integrableOn_exp_neg_Ioi 0) (integrableOn_gProfile_one_integrand r)]
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ (4 ^ (β - 1) * r ^ (2 - 2 * β)) * (exp (-t) * t ^ (β - 1))) (Ioi 0) :=
    (GammaIntegral_convergent hβ0).const_mul _
  have hmono : ∫ t in Ioi (0 : ℝ), (exp (-t) - exp (-(1 * r ^ 2) / (4 * t)) * exp (-t)) ≤
      ∫ t in Ioi (0 : ℝ), (4 ^ (β - 1) * r ^ (2 - 2 * β)) * (exp (-t) * t ^ (β - 1)) := by
    refine setIntegral_mono_on
      ((integrableOn_exp_neg_Ioi 0).sub (integrableOn_gProfile_one_integrand r))
      hdom_int measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpow : (r ^ 2 / (4 * t)) ^ (1 - β) =
        4 ^ (β - 1) * r ^ (2 - 2 * β) * t ^ (β - 1) := by
      rw [div_rpow (sq_nonneg r) (by positivity), mul_rpow (by norm_num) ht.le,
        ← rpow_two r, ← rpow_mul hr.le, show (2 : ℝ) * (1 - β) = 2 - 2 * β by ring,
        div_eq_mul_inv, mul_inv, ← rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← rpow_neg ht.le,
        show -(1 - β) = β - 1 by ring]
      ring
    calc exp (-t) - exp (-(1 * r ^ 2) / (4 * t)) * exp (-t)
        = (1 - exp (-(r ^ 2 / (4 * t)))) * exp (-t) := by rw [one_mul, neg_div]; ring
      _ ≤ (r ^ 2 / (4 * t)) ^ (1 - β) * exp (-t) :=
          mul_le_mul_of_nonneg_right
            (one_sub_exp_neg_le_rpow (by positivity) hβ0 hβ1) (exp_pos _).le
      _ = (4 ^ (β - 1) * r ^ (2 - 2 * β)) * (exp (-t) * t ^ (β - 1)) := by rw [hpow]; ring
  refine hmono.trans_eq ?_
  rw [integral_const_mul, ← Gamma_eq_integral hβ0]; ring

/-- Quantitative lower bound for `γ*(α, M) / γ*_{cc}(C, α, M)` on `(8π, ∞)`: for every
`β ∈ (0, 1 / 2)`, there exists `C_β > 0` such that
`C_β (g₁⁻¹(8π / M))^{-(2 - 4β)} ≤ γ*(α, M) / γ*_{cc}(C, α, M)` for all `M > 8π`. -/
theorem proposition_progamcc_lower {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) :
    ∃ Cβ > 0, ∀ M : ℝ, 8 * π < M →
      Cβ * (gProfileInv 1 (8 * π / M)) ^ (-(2 - 4 * β)) ≤
        gammaStar α M / gammaStarCC C α M := by
  set Kβ : ℝ := 4 ^ (β - 1) * Gamma β
  have hKβ : 0 < Kβ := mul_pos (rpow_pos_of_pos (by norm_num) _) (Gamma_pos_of_pos hβ0)
  refine ⟨2 * C ^ 2 / Kβ ^ 2, by positivity, fun M hM ↦ ?_⟩
  have h8π : 0 < 8 * π := by positivity
  have hM0 : 0 < M := lt_trans h8π hM
  have hρ : 8 * π / M ∈ Ioo 0 1 := ⟨div_pos h8π hM0, (div_lt_one hM0).mpr hM⟩
  set r : ℝ := gProfileInv 1 (8 * π / M)
  have hr : 0 < r := gProfileInv_pos one_pos hρ
  have hgr : gProfile 1 r = 8 * π / M := gProfile_gProfileInv one_pos ⟨hρ.1, hρ.2.le⟩
  have hratio : gammaStar α M / gammaStarCC C α M = 2 * C ^ 2 * (r / (1 - gProfile 1 r)) ^ 2 := by
    rw [gammaStar_def, gammaStarCC_def, hgr]
    field_simp [hα.ne', hC.ne', hM0.ne', (sub_pos.mpr hM).ne']
    dsimp only [r]
    ring
  have hsub_pos : 0 < 1 - gProfile 1 r := by rw [hgr]; linarith [hρ.2]
  have hsub_le : 1 - gProfile 1 r ≤ Kβ * r ^ (2 - 2 * β) :=
    one_sub_gProfile_one_le hr hβ0 (by linarith)
  have hdiv_le : Kβ⁻¹ * r ^ (-(1 - 2 * β)) ≤ r / (1 - gProfile 1 r) := by
    have h1 : r / (Kβ * r ^ (2 - 2 * β)) ≤ r / (1 - gProfile 1 r) :=
      div_le_div_of_nonneg_left hr.le hsub_pos hsub_le
    refine le_trans (le_of_eq ?_) h1
    rw [div_mul_eq_div_div_swap, show r / r ^ (2 - 2 * β) = r ^ (-(1 - 2 * β)) by
      nth_rw 1 [← rpow_one r]; rw [← rpow_sub hr]; congr 1; ring, div_eq_mul_inv, mul_comm]
  have hsq_le : (Kβ ^ 2)⁻¹ * r ^ (-(2 - 4 * β)) ≤ (r / (1 - gProfile 1 r)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hdiv_le 2
    rw [mul_pow, inv_pow, ← rpow_natCast (r ^ (-(1 - 2 * β))) 2, ← rpow_mul hr.le,
      show -(1 - 2 * β) * ((2 : ℕ) : ℝ) = -(2 - 4 * β) by push_cast; ring] at hsq
    exact hsq
  rw [hratio, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq_le (by positivity)

private lemma tendsto_gProfileInv_eight_pi_div_nhdsGT :
    Tendsto (fun M : ℝ ↦ gProfileInv 1 (8 * π / M)) (𝓝[>] (8 * π)) (𝓝[>] 0) := by
  have h8π : 0 < 8 * π := by positivity
  have hdiv : Tendsto (fun M : ℝ ↦ 8 * π / M) (𝓝[>] (8 * π)) (𝓝[Ioc 0 1] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun M : ℝ ↦ 8 * π / M) (𝓝[>] (8 * π)) (𝓝 ((8 * π) / (8 * π))) :=
        (tendsto_const_nhds (x := 8 * π)).div (tendsto_id.mono_left nhdsWithin_le_nhds) h8π.ne'
      simpa [div_self h8π.ne'] using h
    · filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
      exact ⟨div_pos h8π (lt_trans h8π hM), (div_le_one (lt_trans h8π hM)).mpr hM.le⟩
  have hlim : Tendsto (fun M : ℝ ↦ gProfileInv 1 (8 * π / M)) (𝓝[>] (8 * π)) (𝓝 0) := by
    have hcont := continuousOn_gProfileInv one_pos 1 ⟨zero_lt_one, le_rfl⟩
    simpa [Function.comp_def, gProfileInv_one one_pos] using hcont.tendsto.comp hdiv
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have hM0 : 0 < M := lt_trans h8π hM
  exact gProfileInv_pos one_pos ⟨div_pos h8π hM0, (div_lt_one hM0).mpr hM⟩

/-- Near the critical mass `M → 8π⁺`, `γ*(α, M) / γ*_{cc}(C, α, M) → +∞`. -/
theorem proposition_progamcc_tendsto {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M / gammaStarCC C α M) (𝓝[>] (8 * π)) atTop := by
  obtain ⟨Cβ, hCβ, hbd⟩ := proposition_progamcc_lower hC hα
    (β := 1 / 4) (by norm_num) (by norm_num)
  have hlo : Tendsto (fun M : ℝ ↦ Cβ * (gProfileInv 1 (8 * π / M)) ^ (-(2 - 4 * (1 / 4 : ℝ))))
      (𝓝[>] (8 * π)) atTop := by
    have hinv : Tendsto (fun M : ℝ ↦ Cβ * (gProfileInv 1 (8 * π / M))⁻¹)
        (𝓝[>] (8 * π)) atTop :=
      (tendsto_inv_nhdsGT_zero.comp tendsto_gProfileInv_eight_pi_div_nhdsGT).const_mul_atTop hCβ
    refine hinv.congr fun M ↦ ?_
    rw [show -(2 - 4 * (1 / 4 : ℝ)) = -1 by norm_num, rpow_neg_one]
  exact tendsto_atTop_mono' _ (Filter.mem_of_superset self_mem_nhdsWithin hbd) hlo

/-! ### Near-critical (`M → 8π⁺`) and large-mass (`M → +∞`) threshold comparisons -/

/-- Near the critical mass, `γ*(α, M) → 0` as `M → 8π⁺`. -/
theorem tendsto_gammaStar_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M) (𝓝[>] (8 * π)) (𝓝 0) := by
  have h0 : Tendsto (fun M : ℝ ↦ (gProfileInv 1 (8 * π / M)) ^ 2) (𝓝[>] (8 * π)) (𝓝 0) := by
    simpa using (tendsto_gProfileInv_eight_pi_div_nhdsGT.mono_right nhdsWithin_le_nhds).pow 2
  have hdiv : Tendsto (fun M : ℝ ↦ (gProfileInv 1 (8 * π / M)) ^ 2 / (2 * α))
      (𝓝[>] (8 * π)) (𝓝 (0 / (2 * α))) :=
    h0.div (tendsto_const_nhds (x := 2 * α)) (by positivity)
  rw [zero_div] at hdiv
  refine hdiv.congr fun M ↦ ?_
  rw [gammaStar_def]; ring

/-- Near the critical mass, `γ*_{cc}(C, α, M) → 0` as `M → 8π⁺`. -/
theorem tendsto_gammaStarCC_zero {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStarCC C α M) (𝓝[>] (8 * π)) (𝓝 0) := by
  have hid : Tendsto (fun M : ℝ ↦ M) (𝓝[>] (8 * π)) (𝓝 (8 * π)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun M : ℝ ↦ (M - 8 * π) ^ 2) (𝓝[>] (8 * π)) (𝓝 0) := by
    simpa using (hid.sub (tendsto_const_nhds (x := 8 * π))).pow 2
  have hden : Tendsto (fun M : ℝ ↦ 4 * α * C ^ 2 * M ^ 2) (𝓝[>] (8 * π))
      (𝓝 (4 * α * C ^ 2 * (8 * π) ^ 2)) :=
    (hid.pow 2).const_mul (4 * α * C ^ 2)
  have hdiv : Tendsto (fun M : ℝ ↦ (M - 8 * π) ^ 2 / (4 * α * C ^ 2 * M ^ 2))
      (𝓝[>] (8 * π)) (𝓝 (0 / (4 * α * C ^ 2 * (8 * π) ^ 2))) :=
    hnum.div hden (by positivity)
  simpa [gammaStarCC_def] using hdiv

/-- Near the critical mass, `γ*_{ks}(α, M) → 0` as `M → 8π⁺`. -/
theorem tendsto_gammaStarKS_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStarKS α M) (𝓝[>] (8 * π)) (𝓝 0) := by
  have hid : Tendsto (fun M : ℝ ↦ M) (𝓝[>] (8 * π)) (𝓝 (8 * π)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun M : ℝ ↦ M + 8 * π) (𝓝[>] (8 * π)) (𝓝 (16 * π)) := by
    simpa [show 8 * π + 8 * π = 16 * π by ring] using
      hid.add (tendsto_const_nhds (x := 8 * π))
  have h1 : Tendsto (fun M : ℝ ↦ (M - 8 * π) / (M + 8 * π)) (𝓝[>] (8 * π)) (𝓝 0) := by
    have h : Tendsto (fun M : ℝ ↦ (M - 8 * π) / (M + 8 * π))
        (𝓝[>] (8 * π)) (𝓝 ((8 * π - 8 * π) / (16 * π))) :=
      (hid.sub (tendsto_const_nhds (x := 8 * π))).div hsum (by positivity)
    simpa using h
  have harg : Tendsto (fun M : ℝ ↦ 2 * M / (M + 8 * π)) (𝓝[>] (8 * π)) (𝓝 1) := by
    have h : Tendsto (fun M : ℝ ↦ 2 * M / (M + 8 * π))
        (𝓝[>] (8 * π)) (𝓝 (2 * (8 * π) / (16 * π))) :=
      (hid.const_mul (2 : ℝ)).div hsum (by positivity)
    simpa [show 2 * (8 * π) / (16 * π) = 1 by field_simp [pi_pos.ne']; norm_num] using h
  have h2 : Tendsto (fun M : ℝ ↦ (log (2 * M / (M + 8 * π))) ^ 2) (𝓝[>] (8 * π)) (𝓝 0) := by
    simpa [Function.comp_def] using ((continuousAt_log one_ne_zero).tendsto.comp harg).pow 2
  have hdiv : Tendsto
      (fun M : ℝ ↦ ((M - 8 * π) / (M + 8 * π)) * (log (2 * M / (M + 8 * π))) ^ 2 / (8 * α))
      (𝓝[>] (8 * π)) (𝓝 (0 * 0 / (8 * α))) :=
    (h1.mul h2).div (tendsto_const_nhds (x := 8 * α)) (by positivity)
  rw [mul_zero, zero_div] at hdiv
  refine hdiv.congr fun M ↦ ?_
  rw [gammaStarKS_def]; ring

/-- Near-critical asymptotic of the threshold ratio `γ*_{cc} / γ*_{ks}`:
`(γ*_{cc}(C, α, M) / γ*_{ks}(α, M)) / ((128π / C²) / (M - 8π)) → 1` as `M → 8π⁺`. -/
theorem gammaStarCC_div_gammaStarKS_asymptotic_near_crit {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto
      (fun M ↦ (gammaStarCC C α M / gammaStarKS α M) / ((128 * π / C ^ 2) / (M - 8 * π)))
      (𝓝[>] (8 * π)) (𝓝 1) := by
  have hid : Tendsto (fun M : ℝ ↦ M) (𝓝[>] (8 * π)) (𝓝 (8 * π)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun M : ℝ ↦ M + 8 * π) (𝓝[>] (8 * π)) (𝓝 (16 * π)) := by
    simpa [show 8 * π + 8 * π = 16 * π by ring] using
      hid.add (tendsto_const_nhds (x := 8 * π))
  have harg : Tendsto (fun M : ℝ ↦ 2 * M / (M + 8 * π)) (𝓝[>] (8 * π)) (𝓝 1) := by
    have h : Tendsto (fun M : ℝ ↦ 2 * M / (M + 8 * π))
        (𝓝[>] (8 * π)) (𝓝 (2 * (8 * π) / (16 * π))) :=
      (hid.const_mul (2 : ℝ)).div hsum (by positivity)
    simpa [show 2 * (8 * π) / (16 * π) = 1 by field_simp [pi_pos.ne']; norm_num] using h
  have hrat : Tendsto (fun M : ℝ ↦ ((M - 8 * π) / (M + 8 * π)) / log (2 * M / (M + 8 * π)))
      (𝓝[>] (8 * π)) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds harg ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
      have hsum_pos : 0 < M + 8 * π := by linarith [pi_pos]
      have hgt1 : 1 < 2 * M / (M + 8 * π) := (one_lt_div hsum_pos).mpr (by linarith)
      have hlog_pos : 0 < log (2 * M / (M + 8 * π)) := log_pos hgt1
      have hlog_le : log (2 * M / (M + 8 * π)) ≤ (M - 8 * π) / (M + 8 * π) := by
        have h1 := log_le_sub_one_of_pos (lt_trans zero_lt_one hgt1)
        have h2 : 2 * M / (M + 8 * π) - 1 = (M - 8 * π) / (M + 8 * π) := by
          field_simp [hsum_pos.ne']; ring
        linarith
      exact (one_le_div hlog_pos).mpr hlog_le
    · filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
      have h8π : 0 < 8 * π := by positivity
      have hM0 : 0 < M := lt_trans h8π hM
      have hsum_pos : 0 < M + 8 * π := by positivity
      have hgt1 : 1 < 2 * M / (M + 8 * π) := (one_lt_div hsum_pos).mpr (by linarith)
      have hlog_pos : 0 < log (2 * M / (M + 8 * π)) := log_pos hgt1
      have hinv_le : (M - 8 * π) / (2 * M) ≤ log (2 * M / (M + 8 * π)) := by
        have h1 := log_le_sub_one_of_pos (inv_pos.mpr (lt_trans zero_lt_one hgt1))
        rw [log_inv, inv_div] at h1
        have h2 : 1 - (M + 8 * π) / (2 * M) = (M - 8 * π) / (2 * M) := by
          field_simp [hM0.ne']; ring
        linarith
      rw [div_le_iff₀ hlog_pos]
      calc (M - 8 * π) / (M + 8 * π)
          = (2 * M / (M + 8 * π)) * ((M - 8 * π) / (2 * M)) := by
            field_simp [hM0.ne', hsum_pos.ne']
        _ ≤ (2 * M / (M + 8 * π)) * log (2 * M / (M + 8 * π)) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hpref : Tendsto (fun M : ℝ ↦ (M + 8 * π) ^ 3 / (64 * π * M ^ 2))
      (𝓝[>] (8 * π)) (𝓝 1) := by
    have h : Tendsto (fun M : ℝ ↦ (M + 8 * π) ^ 3 / (64 * π * M ^ 2))
        (𝓝[>] (8 * π)) (𝓝 ((16 * π) ^ 3 / (64 * π * (8 * π) ^ 2))) :=
      (hsum.pow 3).div ((hid.pow 2).const_mul (64 * π)) (by positivity)
    have h1 : (16 * π) ^ 3 / (64 * π * (8 * π) ^ 2) = 1 := by
      field_simp [pi_pos.ne']; ring
    simpa [h1] using h
  have hprod : Tendsto (fun M : ℝ ↦
      ((M + 8 * π) ^ 3 / (64 * π * M ^ 2)) *
        (((M - 8 * π) / (M + 8 * π)) / log (2 * M / (M + 8 * π))) ^ 2)
      (𝓝[>] (8 * π)) (𝓝 1) := by
    simpa using hpref.mul (hrat.pow 2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have h8π : 0 < 8 * π := by positivity
  have hM0 : 0 < M := lt_trans h8π hM
  have hsum_pos : 0 < M + 8 * π := by positivity
  have hdiff : 0 < M - 8 * π := sub_pos.mpr hM
  have hlog_pos : 0 < log (2 * M / (M + 8 * π)) :=
    log_pos ((one_lt_div hsum_pos).mpr (by linarith))
  rw [gammaStarCC_def, gammaStarKS_def]
  field_simp [hα.ne', hC.ne', pi_pos.ne', hM0.ne', hsum_pos.ne', hdiff.ne', hlog_pos.ne']
  ring

/-- Near the critical mass `M → 8π⁺`, `γ*_{cc}(C, α, M) / γ*_{ks}(α, M) → +∞`. -/
theorem tendsto_gammaStarCC_div_gammaStarKS_atTop_near_crit {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStarCC C α M / gammaStarKS α M) (𝓝[>] (8 * π)) atTop := by
  have hid : Tendsto (fun M : ℝ ↦ M) (𝓝[>] (8 * π)) (𝓝 (8 * π)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun M : ℝ ↦ M - 8 * π) (𝓝[>] (8 * π)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hid.sub (tendsto_const_nhds (x := 8 * π)))
      (Filter.mem_of_superset self_mem_nhdsWithin fun M hM ↦ sub_pos.mpr hM)
  have hscale : Tendsto (fun M : ℝ ↦ (128 * π / C ^ 2) / (M - 8 * π)) (𝓝[>] (8 * π)) atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (by positivity : 0 < 128 * π / C ^ 2)
  refine ((gammaStarCC_div_gammaStarKS_asymptotic_near_crit hC hα).pos_mul_atTop
    one_pos hscale).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have hdiff : 0 < M - 8 * π := sub_pos.mpr hM
  exact div_mul_cancel₀ _ (by positivity)

/-- Near the critical mass `M → 8π⁺`, `γ*(α, M) / γ*_{ks}(α, M) → +∞`. -/
theorem tendsto_gammaStar_div_gammaStarKS_atTop_near_crit {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M / gammaStarKS α M) (𝓝[>] (8 * π)) atTop := by
  have h1 := proposition_progamcc_tendsto one_pos hα
  have h2 := tendsto_gammaStarCC_div_gammaStarKS_atTop_near_crit one_pos hα
  refine (h1.atTop_mul_atTop₀ h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 8 * π < M)
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hcc : gammaStarCC 1 α M ≠ 0 := by
    rw [gammaStarCC_def]
    have hdiff : M - 8 * π ≠ 0 := (sub_pos.mpr hM).ne'
    positivity
  exact div_mul_div_cancel₀ hcc

/-- Large-mass limit of the Calvez–Corrias threshold:
`γ*_{cc}(C, α, M) → 1 / (4 α C²)` as `M → +∞`. -/
theorem tendsto_gammaStarCC_atTop {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStarCC C α M) atTop (𝓝 (1 / (4 * α * C ^ 2))) := by
  have h0 : Tendsto (fun M : ℝ ↦ 8 * π / M) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (8 * π)
  have hnum : Tendsto (fun M : ℝ ↦ (1 - 8 * π / M) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow 2
  have hdiv : Tendsto (fun M : ℝ ↦ (1 - 8 * π / M) ^ 2 / (4 * α * C ^ 2)) atTop
      (𝓝 (1 / (4 * α * C ^ 2))) :=
    hnum.div (tendsto_const_nhds (x := 4 * α * C ^ 2)) (by positivity)
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [gammaStarCC_def]
  field_simp [hM.ne', hα.ne', hC.ne']

/-- Large-mass limit of the Kozono–Sugiyama threshold:
`γ*_{ks}(α, M) → (log 2)² / (8α)` as `M → +∞`. -/
theorem tendsto_gammaStarKS_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStarKS α M) atTop (𝓝 ((log 2) ^ 2 / (8 * α))) := by
  have h0 : Tendsto (fun M : ℝ ↦ 8 * π / M) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (8 * π)
  have h1 : Tendsto (fun M : ℝ ↦ (1 - 8 * π / M) / (1 + 8 * π / M)) atTop (𝓝 1) := by
    have h : Tendsto (fun M : ℝ ↦ (1 - 8 * π / M) / (1 + 8 * π / M))
        atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
    simpa using h
  have harg : Tendsto (fun M : ℝ ↦ 2 / (1 + 8 * π / M)) atTop (𝓝 2) := by
    have h : Tendsto (fun M : ℝ ↦ 2 / (1 + 8 * π / M)) atTop (𝓝 (2 / (1 + 0))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
    simpa using h
  have hlog : Tendsto (fun M : ℝ ↦ (log (2 / (1 + 8 * π / M))) ^ 2) atTop (𝓝 ((log 2) ^ 2)) :=
    ((continuousAt_log two_ne_zero).tendsto.comp harg).pow 2
  have hlim : Tendsto (fun M : ℝ ↦
      ((1 - 8 * π / M) / (1 + 8 * π / M)) * (log (2 / (1 + 8 * π / M))) ^ 2 / (8 * α))
      atTop (𝓝 ((log 2) ^ 2 / (8 * α))) := by
    have h : Tendsto (fun M : ℝ ↦
        ((1 - 8 * π / M) / (1 + 8 * π / M)) * (log (2 / (1 + 8 * π / M))) ^ 2 / (8 * α))
        atTop (𝓝 (1 * (log 2) ^ 2 / (8 * α))) :=
      (h1.mul hlog).div (tendsto_const_nhds (x := 8 * α)) (by positivity)
    simpa using h
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hsum : M + 8 * π ≠ 0 := (by positivity : 0 < M + 8 * π).ne'
  have hden : 1 + 8 * π / M ≠ 0 := (by positivity : 0 < 1 + 8 * π / M).ne'
  rw [gammaStarKS_def,
    show (1 - 8 * π / M) / (1 + 8 * π / M) = (M - 8 * π) / (M + 8 * π) by
      field_simp [hM.ne', hsum, hden],
    show 2 / (1 + 8 * π / M) = 2 * M / (M + 8 * π) by field_simp [hM.ne', hsum, hden]]
  ring

/-- Large-mass asymptotic of `γ*(α, M)`: `γ*(α, M) / ((log M)² / (2α)) → 1` as `M → +∞`. -/
theorem gammaStar_asymptotic_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M / ((log M) ^ 2 / (2 * α))) atTop (𝓝 1) := by
  have h8π : 0 < 8 * π := by positivity
  have hinv : Tendsto (fun M : ℝ ↦ 8 * π / M) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (8 * π))
      ((eventually_gt_atTop (0 : ℝ)).mono fun M hM ↦ div_pos h8π hM)
  have h1 : Tendsto (fun M : ℝ ↦ gProfileInv 1 (8 * π / M) / log (8 * π / M)⁻¹) atTop (𝓝 1) :=
    gProfileInv_one_asymptotic.comp hinv
  have h2 : Tendsto (fun M : ℝ ↦ 1 - log (8 * π) / log M) atTop (𝓝 1) := by
    have h0 : Tendsto (fun M : ℝ ↦ log (8 * π) / log M) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_log_atTop).const_mul (log (8 * π))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hsq : Tendsto (fun M : ℝ ↦
      ((gProfileInv 1 (8 * π / M) / log (8 * π / M)⁻¹) * (1 - log (8 * π) / log M)) ^ 2)
      atTop (𝓝 1) := by
    simpa using (h1.mul h2).pow 2
  refine hsq.congr' ?_
  filter_upwards [eventually_gt_atTop (max (8 * π) 1)] with M hM
  have hM8 : 8 * π < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hM1 : 1 < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hM0 : 0 < M := lt_trans zero_lt_one hM1
  have hlogM : 0 < log M := log_pos hM1
  have hlogR : 0 < log (8 * π / M)⁻¹ := by
    rw [inv_div]; exact log_pos ((one_lt_div h8π).mpr hM8)
  have hlog_eq : log (8 * π / M)⁻¹ = log M - log (8 * π) := by
    rw [inv_div, log_div hM0.ne' h8π.ne']
  rw [gammaStar_def]
  have hfrac : 1 - log (8 * π) / log M = log (8 * π / M)⁻¹ / log M := by
    rw [hlog_eq]; field_simp [hlogM.ne']
  rw [hfrac, div_mul_div_cancel₀ hlogR.ne', div_pow]
  field_simp [hα.ne', hlogM.ne']

/-- Unbounded growth of the main variance threshold: `γ*(α, M) → +∞` as `M → +∞`. -/
theorem tendsto_gammaStar_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M) atTop atTop := by
  have h8π : 0 < 8 * π := by positivity
  have hlog : Tendsto (fun M : ℝ ↦ log (M / (8 * π))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const h8π)
  have hds : Tendsto (fun M : ℝ ↦ gammaDoubleStar α M) atTop atTop := by
    have hsq : Tendsto (fun M : ℝ ↦ (log (M / (8 * π))) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog
    exact hsq.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hds
  filter_upwards [eventually_gt_atTop (8 * π)] with M hM
  exact gammaDoubleStar_le_gammaStar hα hM

/-- Large-mass threshold ratio comparison: `γ*(α, M) / γ*_{cc}(C, α, M) → +∞` as `M → +∞`. -/
theorem tendsto_gammaStar_div_gammaStarCC_atTop {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M / gammaStarCC C α M) atTop atTop := by
  have hinv := (tendsto_gammaStarCC_atTop hC hα).inv₀ (by positivity)
  simpa only [div_eq_mul_inv] using
    (tendsto_gammaStar_atTop hα).atTop_mul_pos (by positivity) hinv

/-- Large-mass threshold ratio comparison: `γ*(α, M) / γ*_{ks}(α, M) → +∞` as `M → +∞`. -/
theorem tendsto_gammaStar_div_gammaStarKS_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M ↦ gammaStar α M / gammaStarKS α M) atTop atTop := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hinv := (tendsto_gammaStarKS_atTop hα).inv₀ (by positivity)
  simpa only [div_eq_mul_inv] using
    (tendsto_gammaStar_atTop hα).atTop_mul_pos (by positivity) hinv

end Papers.arxiv_2506_19582

end
