module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.GlobalRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Interval

/-!
# Bilinear Second Variation and Second-Order Fréchet Taylor Expansion

Bilinear second variation $\delta^2 E^*_\varepsilon[\lambda, h; \eta_1, \eta_2]$, uniform and
pointwise second-order Fréchet Taylor remainder bounds for the regularized inverse-deformation
energy $E^*_\varepsilon$, and a formal note on the missing $1/2$ prefactor in `\eqref{frech1}`
(`arXiv:2512.04479v2`, `1D_Dissipation.tex`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2512_04479.secondVariationBilin` (and `secondVariationBilin_def`,
  `secondVariationBilin_self`, `secondVariationBilin_symm`, `secondVariationBilin_add_right`,
  `secondVariation_add`).

## Main results

* `Papers.arxiv_2512_04479.invEnergy_second_order_taylor_uniform`,
  `Papers.arxiv_2512_04479.invEnergy_second_order_taylor`: uniform and pointwise second-order
  Fréchet Taylor remainder estimates with the $\frac{1}{2}$ coefficient.
* `Papers.arxiv_2512_04479.not_frechet_taylor_without_half`: shows that display
  `\eqref{frech1}`, which writes
  $E^*_\varepsilon[\lambda, h + \alpha\eta] - E^*_\varepsilon[\lambda, h] =
  \alpha \delta E^*_\varepsilon[\lambda, h; \eta] +
  \alpha^2 \delta^2 E^*_\varepsilon[\lambda, h; \eta, \eta] + o(\|\alpha\eta\|^2)$
  without the factor $\frac{1}{2}$, fails at `homogeneousBar` with `benchmarkInvPotential`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.1, `\eqref{sv}`–`\eqref{frech1}`: `secondVariationBilin`,
    `invEnergy_second_order_taylor_uniform`, `invEnergy_second_order_taylor`,
    `not_frechet_taylor_without_half`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section SecondOrderTaylor

variable {lam : ℝ}

/-! ### 1. Bilinear Second Variation and Second-Order Fréchet Taylor Expansion -/

/-- Symmetric bilinear second variation
`δ²E*_ε[lam, h; η₁, η₂] = ∫_0^lam (ε^2 η₁''(y) η₂''(y) + M*(h'(y)) η₁'(y) η₂'(y)) dy`. -/
def secondVariationBilin (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h η₁ η₂ : BarH2 lam) : ℝ :=
  ∫ y in (0 : ℝ)..lam,
    (ε ^ 2 * invDefCurv η₁ y * invDefCurv η₂ y +
      invModulus W_star (invDefStrain hlam h y) *
        invDefStrain hlam η₁ y * invDefStrain hlam η₂ y)

theorem secondVariationBilin_def (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    (h η₁ η₂ : BarH2 lam) :
    secondVariationBilin ε W_star hlam h η₁ η₂ =
      ∫ y in (0 : ℝ)..lam,
        (ε ^ 2 * invDefCurv η₁ y * invDefCurv η₂ y +
          invModulus W_star (invDefStrain hlam h y) *
            invDefStrain hlam η₁ y * invDefStrain hlam η₂ y) := by rfl

@[simp, grind =]
theorem secondVariationBilin_self (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h η : BarH2 lam) :
    secondVariationBilin ε W_star hlam h η η = secondVariation ε W_star hlam h η := by
  rw [secondVariationBilin_def, secondVariation_def]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

theorem secondVariationBilin_symm (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam)
    (h η₁ η₂ : BarH2 lam) :
    secondVariationBilin ε W_star hlam h η₁ η₂ = secondVariationBilin ε W_star hlam h η₂ η₁ := by
  rw [secondVariationBilin_def, secondVariationBilin_def]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

private lemma intervalIntegrable_secondVariationBilin (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) (h η₁ η₂ : BarH2 lam) :
    IntervalIntegrable
      (fun y ↦ ε ^ 2 * invDefCurv η₁ y * invDefCurv η₂ y +
        invModulus W_star (invDefStrain hlam h y) *
          invDefStrain hlam η₁ y * invDefStrain hlam η₂ y) volume 0 lam :=
  ((intervalIntegrable_invDefCurv_mul hlam η₁ η₂).const_mul (ε ^ 2) |>.congr fun _ _ ↦ by ring).add
    (((((continuous_invModulus hWs).comp (continuous_invDefStrain hlam h)).mul
      (continuous_invDefStrain hlam η₁)).mul (continuous_invDefStrain hlam η₂)).intervalIntegrable
      0 lam)

theorem secondVariationBilin_add_right (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h η₁ η₂ η₃ : BarH2 lam) :
    secondVariationBilin ε W_star hlam h η₁ (η₂ + η₃) =
      secondVariationBilin ε W_star hlam h η₁ η₂ + secondVariationBilin ε W_star hlam h η₁ η₃ := by
  rw [secondVariationBilin_def, secondVariationBilin_def, secondVariationBilin_def,
    ← intervalIntegral.integral_add
      (intervalIntegrable_secondVariationBilin ε hWs hlam h η₁ η₂)
      (intervalIntegrable_secondVariationBilin ε hWs hlam h η₁ η₃)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_add_ae η₂ η₃),
    Measure.ae_ne volume lam] with y hy hne hyIoc
  rw [uIoc_of_le hlam.le] at hyIoc
  rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩, invDefStrain_add]; ring

theorem secondVariation_add (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h η₁ η₂ : BarH2 lam) :
    secondVariation ε W_star hlam h (η₁ + η₂) =
      secondVariation ε W_star hlam h η₁ + 2 * secondVariationBilin ε W_star hlam h η₁ η₂ +
        secondVariation ε W_star hlam h η₂ := by
  rw [← secondVariationBilin_self, secondVariationBilin_add_right ε hWs,
    secondVariationBilin_symm ε W_star hlam h (η₁ + η₂) η₁,
    secondVariationBilin_add_right ε hWs,
    secondVariationBilin_symm ε W_star hlam h (η₁ + η₂) η₂,
    secondVariationBilin_add_right ε hWs, secondVariationBilin_symm ε W_star hlam h η₂ η₁,
    secondVariationBilin_self, secondVariationBilin_self]
  ring

/-- Scalar 1D MVT bound: if `f 0 = 0`, `f` is continuous on `uIcc 0 u`, and `HasDerivAt f (f' t) t`
with `|f' t| ≤ K` for all `t ∈ Ioo (min 0 u) (max 0 u)`, then `|f u| ≤ K * |u|`. -/
private lemma abs_apply_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {u K : ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (uIcc 0 u))
    (hf_deriv : ∀ t ∈ Ioo (min 0 u) (max 0 u), HasDerivAt f (f' t) t ∧ |f' t| ≤ K) :
    |f u| ≤ K * |u| := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (by simpa [uIcc_of_ge hlt.le] using hf_cont)
      fun t ht ↦ (hf_deriv t (by simpa [min_eq_right hlt.le, max_eq_left hlt.le] using ht)).1
    have hbd := (hf_deriv c (by simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hc)).2
    have hfu : f u = -f' c * (-u) := by
      linarith [hf0, (div_eq_iff (sub_ne_zero.2 hlt.ne')).1 hsl.symm]
    rw [hfu, abs_mul, abs_neg, abs_neg, abs_of_neg hlt]
    exact mul_le_mul_of_nonneg_right hbd (neg_pos.2 hlt).le
  · simp [hf0]
  · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (by simpa [uIcc_of_le hgt.le] using hf_cont)
      fun t ht ↦ (hf_deriv t (by simpa [min_eq_left hgt.le, max_eq_right hgt.le] using ht)).1
    have hbd := (hf_deriv c (by simpa [min_eq_left hgt.le, max_eq_right hgt.le] using hc)).2
    have hfu : f u = f' c * u := by
      linarith [hf0, (div_eq_iff (sub_ne_zero.2 hgt.ne')).1 hsl.symm]
    rw [hfu, abs_mul, abs_of_pos hgt]
    exact mul_le_mul_of_nonneg_right hbd hgt.le

/-- **Uniform second-order Fréchet Taylor expansion of `invEnergy`**: for `W_star ∈ C²(ℝ)`,
`0 < lam`, any strain bound `M_H ≥ 0`, and every `δ > 0`, there exists `r > 0` (independent of
`h` and `w`) such that for all `h, w ∈ BarH2 lam` with `‖h'‖_{L∞(0, lam)} ≤ M_H` and `‖w‖ ≤ r`,
`|E*_ε[lam, h + w] - E*_ε[lam, h] - δE*_ε[lam, h; w] - (1/2) δ²E*_ε[lam, h; w, w]| ≤ δ ‖w‖²`. -/
theorem invEnergy_second_order_taylor_uniform (ε : ℝ) {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {M_H : ℝ} (_hMH : 0 ≤ M_H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ h w : BarH2 lam, (∀ y ∈ Icc 0 lam, |invDefStrain hlam h y| ≤ M_H) →
      ‖w‖ ≤ r →
      |invEnergy ε W_star hlam (h + w) - invEnergy ε W_star hlam h -
        firstVariation ε W_star hlam h w -
        (1 / 2) * secondVariation ε W_star hlam h w| ≤ δ * ‖w‖ ^ 2 := by
  let C_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  let M : ℝ := M_H + 1
  have huc : UniformContinuousOn (invModulus W_star) (Icc (-M) M) :=
    (isCompact_Icc (a := -M) (b := M)).uniformContinuousOn_of_continuous
      (continuous_invModulus hWs).continuousOn
  let omega : ℝ := δ / (lam * C_str ^ 2 + 1)
  have homega_pos : 0 < omega := div_pos hδ (by positivity)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.uniformContinuousOn_iff.1 huc omega homega_pos
  let ρ : ℝ := min 1 (ρ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hρ₀_pos)
  let r : ℝ := ρ / (C_str + 1)
  refine ⟨r, div_pos hρ_pos (by positivity), fun h w hH_le hw ↦ ?_⟩
  let H := invDefStrain hlam h; let W' := invDefStrain hlam w
  have hH_cont : Continuous H := continuous_invDefStrain hlam h
  have hW'_cont : Continuous W' := continuous_invDefStrain hlam w
  have hcurv_expand : ∫ y in (0 : ℝ)..lam, (ε ^ 2 / 2) * invDefCurv (h + w) y ^ 2 =
      (∫ y in (0 : ℝ)..lam, (ε ^ 2 / 2) * invDefCurv h y ^ 2) +
        (∫ y in (0 : ℝ)..lam, ε ^ 2 * invDefCurv h y * invDefCurv w y) +
        (1 / 2) * ∫ y in (0 : ℝ)..lam, ε ^ 2 * invDefCurv w y ^ 2 := by
    have hcongr : ∫ y in (0 : ℝ)..lam, (ε ^ 2 / 2) * invDefCurv (h + w) y ^ 2 =
        ∫ y in (0 : ℝ)..lam, ((ε ^ 2 / 2) * invDefCurv h y ^ 2 +
          ε ^ 2 * invDefCurv h y * invDefCurv w y + (1 / 2) * (ε ^ 2 * invDefCurv w y ^ 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 (invDefCurv_add_ae h w),
        Measure.ae_ne volume lam] with y hy hne hyIoc
      rw [uIoc_of_le hlam.le] at hyIoc
      rw [hy ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩]; ring
    have hi1 : IntervalIntegrable (fun y ↦ (ε ^ 2 / 2) * invDefCurv h y ^ 2) volume 0 lam :=
      (intervalIntegrable_invDefCurv_sq hlam h).const_mul (ε ^ 2 / 2)
    have hi2 : IntervalIntegrable (fun y ↦ ε ^ 2 * invDefCurv h y * invDefCurv w y) volume 0 lam :=
      ((intervalIntegrable_invDefCurv_mul hlam h w).const_mul (ε ^ 2)).congr fun _ _ ↦ by ring
    have hi3 : IntervalIntegrable (fun y ↦ (1 / 2) * (ε ^ 2 * invDefCurv w y ^ 2)) volume 0 lam :=
      ((intervalIntegrable_invDefCurv_sq hlam w).const_mul (ε ^ 2)).const_mul (1 / 2)
    rw [hcongr, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_const_mul (1 / 2) fun y ↦ ε ^ 2 * invDefCurv w y ^ 2
  let rem : ℝ → ℝ := fun y ↦ W_star (H y + W' y) - W_star (H y) -
    invStress W_star (H y) * W' y - (1 / 2) * invModulus W_star (H y) * W' y ^ 2
  have hrem_cont : Continuous rem := by
    dsimp [rem]; have := hWs.continuous; have := continuous_invStress hWs
    have := continuous_invModulus hWs; fun_prop
  have hdiff_eq : invEnergy ε W_star hlam (h + w) - invEnergy ε W_star hlam h -
      firstVariation ε W_star hlam h w - (1 / 2) * secondVariation ε W_star hlam h w =
      ∫ y in (0 : ℝ)..lam, rem y := by
    have hw_hw : IntervalIntegrable (fun y ↦ W_star (H y + W' y)) volume 0 lam :=
      (hWs.continuous.comp (hH_cont.add hW'_cont)).intervalIntegrable 0 lam
    have hw_h : IntervalIntegrable (fun y ↦ W_star (H y)) volume 0 lam :=
      (hWs.continuous.comp hH_cont).intervalIntegrable 0 lam
    have hfv_w : IntervalIntegrable (fun y ↦ invStress W_star (H y) * W' y) volume 0 lam :=
      (((continuous_invStress hWs).comp hH_cont).mul hW'_cont).intervalIntegrable 0 lam
    have hsv_w : IntervalIntegrable (fun y ↦ invModulus W_star (H y) * W' y ^ 2) volume 0 lam :=
      (((continuous_invModulus hWs).comp hH_cont).mul (hW'_cont.pow 2)).intervalIntegrable 0 lam
    have hhw_eq : ∫ y in (0 : ℝ)..lam, W_star (invDefStrain hlam (h + w) y) =
        ∫ y in (0 : ℝ)..lam, W_star (H y + W' y) :=
      intervalIntegral.integral_congr fun y _ ↦ by dsimp [H, W']; rw [invDefStrain_add]
    have hw_hw' : IntervalIntegrable (fun y ↦ W_star (invDefStrain hlam (h + w) y)) volume 0 lam :=
      hw_hw.congr fun y _ ↦ by dsimp [H, W']; rw [invDefStrain_add]
    rw [invEnergy_def, invEnergy_def, firstVariation_def, secondVariation_def,
      intervalIntegral.integral_add
        ((intervalIntegrable_invDefCurv_sq hlam (h + w)).const_mul (ε ^ 2 / 2)) hw_hw',
      intervalIntegral.integral_add
        ((intervalIntegrable_invDefCurv_sq hlam h).const_mul (ε ^ 2 / 2)) hw_h,
      intervalIntegral.integral_add
        (((intervalIntegrable_invDefCurv_mul hlam h w).const_mul (ε ^ 2)).congr
          fun _ _ ↦ by ring) hfv_w,
      intervalIntegral.integral_add
        (((intervalIntegrable_invDefCurv_sq hlam w).const_mul (ε ^ 2)).congr
          fun _ _ ↦ by ring) hsv_w, hcurv_expand, hhw_eq]
    simp only [H, W']
    have hsub1 : (∫ y in (0 : ℝ)..lam, W_star (invDefStrain hlam h y + invDefStrain hlam w y)) -
        (∫ y in (0 : ℝ)..lam, W_star (invDefStrain hlam h y)) -
        (∫ y in (0 : ℝ)..lam, invStress W_star (invDefStrain hlam h y) * invDefStrain hlam w y) -
        (1 / 2) * (∫ y in (0 : ℝ)..lam,
          invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam w y ^ 2) =
        ∫ y in (0 : ℝ)..lam, rem y := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hw_hw hw_h,
        ← intervalIntegral.integral_sub (hw_hw.sub hw_h) hfv_w,
        ← intervalIntegral.integral_sub ((hw_hw.sub hw_h).sub hfv_w) (hsv_w.const_mul (1 / 2))]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [rem, H, W']; ring
    have hdist_half : (1 / 2 : ℝ) * ((∫ y in (0 : ℝ)..lam, ε ^ 2 * invDefCurv w y ^ 2) +
        ∫ y in (0 : ℝ)..lam,
          invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam w y ^ 2) =
        (1 / 2) * (∫ y in (0 : ℝ)..lam, ε ^ 2 * invDefCurv w y ^ 2) +
        (1 / 2) * (∫ y in (0 : ℝ)..lam,
          invModulus W_star (invDefStrain hlam h y) * invDefStrain hlam w y ^ 2) := by ring
    linarith [hsub1, hdist_half]
  have hW'_norm : ∀ y, |W' y| ≤ C_str * ‖w‖ := fun y ↦
    Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam w y
  have hW'_le : ∀ y, |W' y| ≤ ρ := fun y ↦ by
    have h1 := (hW'_norm y).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    have h2 : C_str * r ≤ ρ := by
      dsimp [r]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam)]
    linarith
  have hrem_pt : ∀ y ∈ Icc 0 lam, |rem y| ≤ omega * W' y ^ 2 := fun y hy ↦ by
    let x := H y; let u := W' y
    have hx_le : |x| ≤ M_H := hH_le y hy
    let φ : ℝ → ℝ := fun s ↦ W_star (x + s) - W_star x -
      invStress W_star x * s - (1 / 2) * invModulus W_star x * s ^ 2
    let φ' : ℝ → ℝ := fun s ↦
      invStress W_star (x + s) - invStress W_star x - invModulus W_star x * s
    let φ'' : ℝ → ℝ := fun s ↦ invModulus W_star (x + s) - invModulus W_star x
    have hφ_deriv : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
      refine ((((hasDerivAt_W_star_invStress hWs (x + s)).comp s
        ((hasDerivAt_id s).const_add x)).sub_const (W_star x)).sub
        ((hasDerivAt_id s).const_mul (invStress W_star x))).sub
        ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * invModulus W_star x)) |>.congr_deriv ?_
      dsimp [φ']; simp only [mul_one]; ring
    have hφ'_deriv : ∀ s, HasDerivAt φ' (φ'' s) s := fun s ↦ by
      refine (((hasDerivAt_invStress_invModulus hWs (x + s)).comp s
        ((hasDerivAt_id s).const_add x)).sub_const (invStress W_star x)).sub
        ((hasDerivAt_id s).const_mul (invModulus W_star x)) |>.congr_deriv ?_
      dsimp [φ'']; simp only [mul_one]
    have hφ''_bound : ∀ s, |s| ≤ ρ → |φ'' s| ≤ omega := fun s hs ↦ by
      have hxIcc : x ∈ Icc (-M) M := abs_le.1 (hx_le.trans (by dsimp [M]; linarith))
      have hxsIcc : x + s ∈ Icc (-M) M := abs_le.1 ((abs_add_le x s).trans (by
        dsimp [M, ρ]; linarith [hx_le, hs, min_le_left (1 : ℝ) (ρ₀ / 2)]))
      have hsub := hρ₀ (x + s) hxsIcc x hxIcc
      rw [Real.dist_eq, add_sub_cancel_left] at hsub
      exact (hsub (by dsimp [ρ] at hs; linarith [min_le_right (1 : ℝ) (ρ₀ / 2)])).le
    have hφ'_bound : ∀ s ∈ uIcc 0 u, |φ' s| ≤ omega * |u| := fun s hs ↦ by
      have hs_le_u : |s| ≤ |u| := by
        rcases le_total 0 u with hu0 | hu0
        · rw [uIcc_of_le hu0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg hu0]; exact hs.2
        · rw [uIcc_of_ge hu0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hu0]; linarith [hs.1]
      refine (abs_apply_le_of_hasDerivAt_bound (f := φ') (f' := φ'') (u := s) (K := omega)
        (by simp [φ']) (fun t _ ↦ (hφ'_deriv t).continuousAt.continuousWithinAt)
        fun t ht ↦ ⟨hφ'_deriv t, hφ''_bound t ?_⟩).trans
        (mul_le_mul_of_nonneg_left hs_le_u homega_pos.le)
      have ht_le_s : |t| ≤ |s| := by
        rcases le_total 0 s with hs0 | hs0
        · rw [min_eq_left hs0, max_eq_right hs0] at ht
          rw [abs_of_pos ht.1, abs_of_nonneg hs0]; exact ht.2.le
        · rw [min_eq_right hs0, max_eq_left hs0] at ht
          rw [abs_of_neg ht.2, abs_of_nonpos hs0]; linarith [ht.1]
      exact ht_le_s.trans (hs_le_u.trans (hW'_le y))
    have hstep2 := abs_apply_le_of_hasDerivAt_bound (f := φ) (f' := φ') (u := u) (K := omega * |u|)
      (by simp [φ]) (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      fun t ht ↦ ⟨hφ_deriv t, hφ'_bound t (Ioo_subset_Icc_self ht)⟩
    have hsq : omega * |u| * |u| = omega * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    simpa only [rem, x, u, φ, hsq] using hstep2
  have hint_const := intervalIntegral.integral_mono_on hlam.le
    (hrem_cont.abs.intervalIntegrable (μ := volume) 0 lam) intervalIntegrable_const
    fun y hy ↦ (hrem_pt y (uIcc_of_le hlam.le ▸ hy)).trans (mul_le_mul_of_nonneg_left
      (by rw [← sq_abs (W' y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hW'_norm y) 2)
      homega_pos.le)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_const
  have hfinal : lam * (omega * (C_str * ‖w‖) ^ 2) ≤ δ * ‖w‖ ^ 2 := by
    have hcalc : lam * (omega * (C_str * ‖w‖) ^ 2) =
        δ * ((lam * C_str ^ 2) / (lam * C_str ^ 2 + 1)) * ‖w‖ ^ 2 := by dsimp [omega]; ring
    have hfrac : (lam * C_str ^ 2) / (lam * C_str ^ 2 + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    rw [hcalc]
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hfrac hδ.le) (sq_nonneg ‖w‖)
  have hint_abs : |∫ y in (0 : ℝ)..lam, rem y| ≤ ∫ y in (0 : ℝ)..lam, |rem y| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := rem) (μ := volume) hlam.le
  rw [hdiff_eq]; linarith

/-- **Second-order Fréchet Taylor expansion of `invEnergy`**: for `W_star ∈ C²(ℝ)`, `0 < lam`,
`h ∈ BarH2 lam`, and every `δ > 0`, there exists `r > 0` such that for all `w ∈ BarH2 lam` with
`‖w‖ ≤ r`,
`|E*_ε[lam, h + w] - E*_ε[lam, h] - δE*_ε[lam, h; w] - (1/2) δ²E*_ε[lam, h; w, w]| ≤ δ ‖w‖²`. -/
theorem invEnergy_second_order_taylor (ε : ℝ) {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) (h : BarH2 lam) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ w : BarH2 lam, ‖w‖ ≤ r →
      |invEnergy ε W_star hlam (h + w) - invEnergy ε W_star hlam h -
        firstVariation ε W_star hlam h w -
        (1 / 2) * secondVariation ε W_star hlam h w| ≤ δ * ‖w‖ ^ 2 := by
  let M_H : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * ‖h‖
  obtain ⟨r, hr_pos, hr⟩ := invEnergy_second_order_taylor_uniform ε hWs hlam
    (by positivity : 0 ≤ M_H) hδ
  exact ⟨r, hr_pos, fun w hw ↦ hr h w
    (fun y _ ↦ Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y) hw⟩

/-- **Note on `\eqref{frech1}`**: display `\eqref{frech1}` in Section 4.1 omits the factor
`1 / 2` before `α ^ 2 * δ²E*_ε[lam, h; η, η]`. On `benchmarkInvPotential` at
`h = homogeneousBar` (`lam = 1`, `ε = 1`), `δ²E*_1[1, h; η, η] = 14 / 3 > 0` for
`η(y) = y (1 - y)`, so the remainder without `1 / 2` is `-(7 / 3) α ^ 2 + o(α ^ 2)`, not
`o(α ^ 2)`. -/
theorem not_frechet_taylor_without_half :
    ¬ ∀ (lam ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (h η : BarH2 lam),
      ContDiff ℝ 2 W_star →
      ∀ δ > 0, ∃ r > 0, ∀ α : ℝ, |α| ≤ r →
        |invEnergy ε W_star hlam (h + α • η) - invEnergy ε W_star hlam h -
          α * firstVariation ε W_star hlam h η -
          α ^ 2 * secondVariation ε W_star hlam h η| ≤ δ * ‖α • η‖ ^ 2 := by
  intro hall
  let g : ℝ → ℝ := fun y ↦ id y * ((1 : ℝ) - id y)
  obtain ⟨η, -, hη_strain, hη_curv⟩ := exists_barH2_of_contDiffOn_Icc zero_lt_one
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hd_g : ∀ y, HasDerivAt g (1 - 2 * y) y := fun y ↦
    ((hasDerivAt_id y).mul ((hasDerivAt_id y).const_sub 1)).congr_deriv (by simp; ring)
  have hη_strain_eq : ∀ y ∈ Icc (0 : ℝ) 1, invDefStrain zero_lt_one η y = 1 - 2 * y := fun y hy ↦ by
    rw [hη_strain y hy,
      (hd_g y).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)]
  have hη_curv_ae : invDefCurv η =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ -2 := by
    refine hη_curv.trans (Eventually.of_forall fun y ↦ ?_)
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun t ↦ (hd_g t).deriv]
    exact (by simpa using ((hasDerivAt_id y).const_mul 2).const_sub 1 :
      HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) y).deriv
  have hsv_val : secondVariation 1 benchmarkInvPotential zero_lt_one
      (homogeneousBar zero_lt_one) η = 14 / 3 := by
    rw [secondVariation_def]
    have hc : ∫ y in (0 : ℝ)..1, (1 ^ 2 * invDefCurv η y ^ 2 +
        invModulus benchmarkInvPotential
          (invDefStrain zero_lt_one (homogeneousBar zero_lt_one) y) *
          invDefStrain zero_lt_one η y ^ 2) = ∫ y in (0 : ℝ)..1, (4 + 2 * (1 - 2 * y) ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hη_curv_ae,
        Measure.ae_ne volume (1 : ℝ)] with y hcy hne hyIoc
      rw [uIoc_of_le zero_le_one] at hyIoc
      have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hne⟩
      rw [hcy hyIoo, invDefStrain_homogeneousBar, invModulus_benchmarkInvPotential,
        hη_strain_eq y (Ioo_subset_Icc_self hyIoo)]; ring
    have hprim : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ 4 * t - (1 - 2 * t) ^ 3 / 3) (4 + 2 * (1 - 2 * y) ^ 2) y :=
      fun y _ ↦ (((by simpa using (hasDerivAt_id y).const_mul 4 :
        HasDerivAt (fun t : ℝ ↦ 4 * t) 4 y).sub
        (by simpa using ((((hasDerivAt_id y).const_mul 2).const_sub 1).pow 3).div_const 3 :
          HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) ^ 3 / 3)
            ((↑3 * (1 - 2 * y) ^ (3 - 1) * (-2)) / 3) y)).congr_deriv (by ring))
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous fun x : ℝ ↦ 4 + 2 * (1 - 2 * x) ^ 2).intervalIntegrable 0 1)]
    norm_num
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    have : secondVariation 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one) η = 0 :=
      by rw [h0, ← zero_smul ℝ (0 : BarH2 1), secondVariation_smul_right]; ring
    linarith
  have hη_norm_pos : 0 < ‖η‖ := norm_pos_iff.2 hη_ne
  let δ : ℝ := (14 / 3) / (8 * ‖η‖ ^ 2)
  have hδ_pos : 0 < δ := div_pos (by norm_num) (by positivity)
  have hWs_cd : ContDiff ℝ 2 benchmarkInvPotential :=
    ((isSmoothInversePotential_def benchmarkPotential benchmarkInvPotential).1
      isSmoothInversePotential_benchmark).1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := invEnergy_second_order_taylor 1
    hWs_cd zero_lt_one (homogeneousBar zero_lt_one) hδ_pos
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hall 1 1 benchmarkInvPotential zero_lt_one
    (homogeneousBar zero_lt_one) η hWs_cd δ hδ_pos
  let α : ℝ := min 1 (min (r₁ / (‖η‖ + 1)) r₂)
  have hα_pos : 0 < α := lt_min zero_lt_one (lt_min (div_pos hr₁_pos (by positivity)) hr₂_pos)
  have hα_r₁ : ‖α • η‖ ≤ r₁ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    calc α * ‖η‖ ≤ (r₁ / (‖η‖ + 1)) * ‖η‖ := mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) hη_norm_pos.le
      _ ≤ r₁ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h1 := hr₁ (α • η) hα_r₁
  have h2 := hr₂ α (by rw [abs_of_pos hα_pos]; exact (min_le_right _ _).trans (min_le_right _ _))
  rw [firstVariation_smul_right, secondVariation_smul_right, hsv_val] at h1
  rw [hsv_val] at h2
  have hδ_eq : δ * ‖α • η‖ ^ 2 = (7 / 12) * α ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
    dsimp [δ]; field_simp [hη_norm_pos.ne']; ring
  rw [hδ_eq] at h1 h2
  have htri : |(1 / 2) * (α ^ 2 * (14 / 3))| ≤ (7 / 12) * α ^ 2 + (7 / 12) * α ^ 2 := by
    have hid : (1 / 2) * (α ^ 2 * (14 / 3)) =
        (invEnergy 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one + α • η) -
          invEnergy 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one) -
          α * firstVariation 1 benchmarkInvPotential zero_lt_one
            (homogeneousBar zero_lt_one) η - (1 / 2) * (α ^ 2 * (14 / 3))) -
        (invEnergy 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one + α • η) -
          invEnergy 1 benchmarkInvPotential zero_lt_one (homogeneousBar zero_lt_one) -
          α * firstVariation 1 benchmarkInvPotential zero_lt_one
            (homogeneousBar zero_lt_one) η - α ^ 2 * (14 / 3)) := by ring
    rw [hid]; exact (abs_sub _ _).trans (add_le_add h1 h2)
  rw [abs_of_pos (by positivity)] at htri
  nlinarith [sq_pos_of_pos hα_pos]

end SecondOrderTaylor

end Papers.arxiv_2512_04479

end
