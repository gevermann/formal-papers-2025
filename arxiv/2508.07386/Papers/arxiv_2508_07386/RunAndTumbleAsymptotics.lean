/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.RunAndTumble

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Run-and-Tumble Splitting Asymptotics, Péclet Monotonicity, and Fig. 3b Crossover

Asymptotic, monotonicity, and regime-witness results for Section 4.1 (`\label{ss:RnT_split}`) of
Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi, *Conditional splitting
probabilities for hidden-state inference in drift-diffusive processes* (arXiv:2508.07386):

1. **Péclet and parameter monotonicity (`main.tex:463--465`, Fig. 4)**: strict bounds `(1/2, 1)`
   for `rntCondLeftUniformCenter`, strict monotonicity in `L`, `\mathrm{Pe}`, and `\nu`, and
   strict antitonicity in `D` and `\alpha`.
2. **Asymptotic limits (`main.tex:463--465`, Fig. 4)**: `L \to 0^+`, `L \to \infty`,
   `\mathrm{Pe} \to 0^+`, `\mathrm{Pe} \to \infty`, and `D \to 0^+`.
3. **Fig. 3b crossover and non-vacuity witness (`main.tex:430--436`)**: exact criterion and
   concrete proof of `\pi_+(0, +) < \pi_+(0, -)` at `(\nu = 1, D = 0.1, \alpha = 2, L = 1)` and
   for all sufficiently large `L`.

## Main declarations

* `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_gt_half_and_lt_one`,
  `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_strictMonoOn_L`,
  `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_lt_of_lt`,
  `Papers.«arxiv-2508.07386».rntAsymptote_strictMonoOn_peclet`,
  `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_strictMonoOn_nu`,
  `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_strictAntiOn_D`,
  `Papers.«arxiv-2508.07386».rntCondLeftUniformCenter_strictAntiOn_alpha`.
* `Papers.«arxiv-2508.07386».tendsto_rntCondLeftUniformCenter_L_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».tendsto_rntCondLeftUniformCenter_L_atTop`,
  `Papers.«arxiv-2508.07386».tendsto_rntAsymptote_peclet_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».tendsto_rntAsymptote_peclet_atTop`,
  `Papers.«arxiv-2508.07386».tendsto_rntCondLeftUniformCenter_D_nhdsWithin_zero`.
* `Papers.«arxiv-2508.07386».rntJointLeft_right_center_lt_iff`,
  `Papers.«arxiv-2508.07386».rntJointLeft_right_center_fig3b`,
  `Papers.«arxiv-2508.07386».eventually_rntJointLeft_right_center_lt`,
  `Papers.«arxiv-2508.07386».exists_rnt_splitting_witness`.

## Source correspondence

* `main.tex` (`\label{ss:RnT_split}`, lines 429--478, Figs. 3--4).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_07386

/-! ### 1. Péclet Monotonicity and Asymptotic Limits (Fig. 4) -/

private lemma tanh_eq_one_sub (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq]
  have hexp : Real.exp x = Real.exp (-x) * Real.exp (2 * x) := by rw [← Real.exp_add]; congr 1; ring
  have hpos : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  have hden1 : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hden2 : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  rw [hexp]; field_simp; ring

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [tanh_eq_one_sub]; have h1 : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith [show 2 / (Real.exp (2 * x) + 1) < 1 from (div_lt_one (by linarith)).mpr (by linarith)]

private lemma tanh_strictMono : StrictMono Real.tanh := fun x y _ ↦ by
  rw [tanh_eq_one_sub, tanh_eq_one_sub]
  have hexp : Real.exp (2 * x) < Real.exp (2 * y) := Real.exp_lt_exp.mpr (by linarith)
  have hdiv : 2 / (Real.exp (2 * y) + 1) < 2 / (Real.exp (2 * x) + 1) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  linarith

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from
    funext fun x ↦ Real.tanh_eq_sinh_div_cosh x]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  rw [show Real.tanh = fun x ↦ 1 - 2 / (Real.exp (2 * x) + 1) from funext tanh_eq_one_sub]
  exact by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)).atTop_add
      tendsto_const_nhds))

/-- Strict bounds `1 / 2 < \Pi(y_{\mathrm{exit}} = -1 \mid \text{left exit}, x_0 = 0) < 1` for
`0 < nu`, `0 < D`, `0 < alpha`, `0 < L` (`main.tex:463--465`). -/
theorem rntCondLeftUniformCenter_gt_half_and_lt_one {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) :
    1 / 2 < rntCondLeftUniformCenter nu D alpha L ∧ rntCondLeftUniformCenter nu D alpha L < 1 := by
  rw [rntCondLeftUniformCenter_eq hnu hD halpha hL]
  have hk_pos : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  have hpe_pos : 0 < rntPeclet nu D alpha := rntPeclet_pos hnu hD halpha
  have hsq_pos : 0 < Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq_lt : Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]; linarith
  have ht_pos : 0 < Real.tanh (rntDecayRate nu D alpha * L / 4) :=
    tanh_pos_of_pos (by positivity)
  have hprod_pos : 0 < Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
      Real.tanh (rntDecayRate nu D alpha * L / 4) := mul_pos hsq_pos ht_pos
  have hprod_lt : Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
      Real.tanh (rntDecayRate nu D alpha * L / 4) < 1 :=
    (mul_lt_mul_of_pos_right hsq_lt ht_pos).trans (by simpa using Real.tanh_lt_one _)
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `rntCondLeftUniformCenter` in `L > 0` (Fig. 4a). -/
theorem rntCondLeftUniformCenter_strictMonoOn_L {nu D alpha : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    StrictMonoOn (fun L ↦ rntCondLeftUniformCenter nu D alpha L) (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt; dsimp only
  rw [rntCondLeftUniformCenter_eq hnu hD halpha hL₁, rntCondLeftUniformCenter_eq hnu hD halpha hL₂]
  have hk_pos : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  have hpe_pos : 0 < rntPeclet nu D alpha := rntPeclet_pos hnu hD halpha
  have hsq_pos : 0 < Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  linarith [mul_lt_mul_of_pos_left (tanh_strictMono (by nlinarith :
    rntDecayRate nu D alpha * L₁ / 4 < rntDecayRate nu D alpha * L₂ / 4)) hsq_pos]

/-- Strict monotonicity
`rntCondLeftUniformCenter nu D alpha L₁ < rntCondLeftUniformCenter nu D alpha L₂` for `0 < L₁ < L₂`.
-/
theorem rntCondLeftUniformCenter_lt_of_lt {nu D alpha L₁ L₂ : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL₁ : 0 < L₁) (hlt : L₁ < L₂) :
    rntCondLeftUniformCenter nu D alpha L₁ < rntCondLeftUniformCenter nu D alpha L₂ :=
  rntCondLeftUniformCenter_strictMonoOn_L hnu hD halpha hL₁ (hL₁.trans hlt) hlt

private lemma sqrt_peclet_ratio_strictMonoOn :
    StrictMonoOn (fun Pe : ℝ ↦ Real.sqrt (Pe / (Pe + 2))) (Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt; dsimp only
  have hp1 : (0 : ℝ) ≤ p₁ := hp₁
  have hdiv : p₁ / (p₁ + 2) < p₂ / (p₂ + 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  exact Real.sqrt_lt_sqrt (by positivity) hdiv

/-- Strict monotonicity of the large-`L` asymptote
`\mathrm{Pe} \mapsto (1 + \sqrt{\mathrm{Pe}/(\mathrm{Pe}+2)}) / 2` on `[0, ∞)`
(`main.tex:465`, Fig. 4b). -/
theorem rntAsymptote_strictMonoOn_peclet :
    StrictMonoOn (fun Pe : ℝ ↦ (1 + Real.sqrt (Pe / (Pe + 2))) / 2) (Ici 0) :=
  fun p₁ hp₁ p₂ hp₂ hlt ↦ by linarith [sqrt_peclet_ratio_strictMonoOn hp₁ hp₂ hlt]

private lemma sinh_gt_of_pos {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  have hs := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    (Real.continuous_sinh.sub continuous_id).continuousOn fun x hx ↦ by
      have hx_pos : 0 < x := by simpa [interior_Ici] using hx
      have hderiv : deriv (Real.sinh - id) x = Real.cosh x - 1 :=
        ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).deriv
      rw [hderiv, sub_pos]
      exact Real.one_lt_cosh.mpr hx_pos.ne'
  have h0 : (0 : ℝ) < Real.sinh t - t := by
    simpa [Real.sinh_zero] using hs (by simp) ht.le ht
  linarith

private lemma tanh_div_strictAntiOn : StrictAntiOn (fun u : ℝ ↦ Real.tanh u / u) (Ioi 0) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.tanh u / u) (Ioi 0) :=
    continuous_tanh.continuousOn.div continuousOn_id (fun u hu ↦ (mem_Ioi.mp hu).ne')
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) hcont fun u hu ↦ ?_
  have hu_pos : 0 < u := by simpa [interior_Ioi] using hu
  have htanh_hd : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    refine ((Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u)
      (Real.cosh_pos u).ne').congr_deriv ?_
    rw [show Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 by
      linarith [Real.cosh_sq_sub_sinh_sq u]]
  have hd : deriv (fun t : ℝ ↦ Real.tanh t / t) u = (1 / Real.cosh u ^ 2 * u - Real.tanh u * 1) /
      u ^ 2 := (htanh_hd.fun_div (hasDerivAt_id u) hu_pos.ne').deriv
  have hsinh_gt : 2 * u < Real.sinh (2 * u) := sinh_gt_of_pos (by positivity)
  have hch_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have heq : (1 / Real.cosh u ^ 2 * u - Real.tanh u * 1) / u ^ 2 =
      (2 * u - Real.sinh (2 * u)) / (2 * u ^ 2 * Real.cosh u ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]; field_simp
  rw [hd, heq]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Strict monotonicity of `rntCondLeftUniformCenter` in drift speed `\nu > 0` at fixed
`D, \alpha, L > 0` (`main.tex:463`, Fig. 4). -/
theorem rntCondLeftUniformCenter_strictMonoOn_nu {D alpha L : ℝ}
    (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) :
    StrictMonoOn (fun nu ↦ rntCondLeftUniformCenter nu D alpha L) (Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hlt; dsimp only
  have hpe1 : 0 < rntPeclet ν₁ D alpha := rntPeclet_pos hν₁ hD halpha
  have hpe_lt : rntPeclet ν₁ D alpha < rntPeclet ν₂ D alpha := by
    simp only [rntPeclet_apply]; gcongr; nlinarith [mem_Ioi.mp hν₁]
  have hk_lt : rntDecayRate ν₁ D alpha < rntDecayRate ν₂ D alpha := by
    simp only [rntDecayRate_apply]; apply Real.sqrt_lt_sqrt (by positivity)
    gcongr; nlinarith [mem_Ioi.mp hν₁]
  have hs_lt := sqrt_peclet_ratio_strictMonoOn hpe1.le (rntPeclet_pos hν₂ hD halpha).le hpe_lt
  have ht_lt := tanh_strictMono (by
    nlinarith [hk_lt, hL] : rntDecayRate ν₁ D alpha * L / 4 < rntDecayRate ν₂ D alpha * L / 4)
  have hs_pos : 0 < Real.sqrt (rntPeclet ν₁ D alpha / (rntPeclet ν₁ D alpha + 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have ht_pos : 0 < Real.tanh (rntDecayRate ν₁ D alpha * L / 4) :=
    tanh_pos_of_pos (div_pos (mul_pos (rntDecayRate_pos hD halpha) hL) (by norm_num))
  rw [rntCondLeftUniformCenter_eq hν₁ hD halpha hL, rntCondLeftUniformCenter_eq hν₂ hD halpha hL]
  linarith [mul_lt_mul'' hs_lt ht_lt hs_pos.le ht_pos.le]

/-- Strict antitonicity of `rntCondLeftUniformCenter` in diffusivity `D > 0` (equivalently
strict increase with `\mathrm{Pe}` via decreasing `D`) at fixed `\nu, \alpha, L > 0`
(`main.tex:463`, Fig. 4). -/
theorem rntCondLeftUniformCenter_strictAntiOn_D {nu alpha L : ℝ}
    (hnu : 0 < nu) (halpha : 0 < alpha) (hL : 0 < L) :
    StrictAntiOn (fun D ↦ rntCondLeftUniformCenter nu D alpha L) (Ioi 0) := by
  intro D₁ hD₁ D₂ hD₂ hlt; dsimp only
  have hD1 : 0 < D₁ := mem_Ioi.mp hD₁
  have hD2 : 0 < D₂ := mem_Ioi.mp hD₂
  have hpe2 : 0 < rntPeclet nu D₂ alpha := rntPeclet_pos hnu hD2 halpha
  have hpe_lt : rntPeclet nu D₂ alpha < rntPeclet nu D₁ alpha := by
    simp only [rntPeclet_apply]; exact div_lt_div_of_pos_left (sq_pos_of_pos hnu)
      (mul_pos halpha hD1) (mul_lt_mul_of_pos_left hlt halpha)
  have hk_lt : rntDecayRate nu D₂ alpha < rntDecayRate nu D₁ alpha := by
    simp only [rntDecayRate_apply]; apply Real.sqrt_lt_sqrt (by positivity)
    have h1 : nu ^ 2 / D₂ ^ 2 < nu ^ 2 / D₁ ^ 2 :=
      div_lt_div_of_pos_left (sq_pos_of_pos hnu) (sq_pos_of_pos hD1) (by nlinarith)
    have h2 : 2 * alpha / D₂ < 2 * alpha / D₁ :=
      div_lt_div_of_pos_left (by positivity) hD1 hlt
    linarith
  have hs_lt := sqrt_peclet_ratio_strictMonoOn hpe2.le (rntPeclet_pos hnu hD1 halpha).le hpe_lt
  have ht_lt := tanh_strictMono (by
    nlinarith [hk_lt, hL] : rntDecayRate nu D₂ alpha * L / 4 < rntDecayRate nu D₁ alpha * L / 4)
  have hs_pos : 0 < Real.sqrt (rntPeclet nu D₂ alpha / (rntPeclet nu D₂ alpha + 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have ht_pos : 0 < Real.tanh (rntDecayRate nu D₂ alpha * L / 4) :=
    tanh_pos_of_pos (div_pos (mul_pos (rntDecayRate_pos hD2 halpha) hL) (by norm_num))
  rw [rntCondLeftUniformCenter_eq hnu hD1 halpha hL, rntCondLeftUniformCenter_eq hnu hD2 halpha hL]
  linarith [mul_lt_mul'' hs_lt ht_lt hs_pos.le ht_pos.le]

/-- Strict antitonicity of `rntCondLeftUniformCenter` in tumble rate `\alpha > 0` (equivalently
strict increase with `\mathrm{Pe}` via decreasing `\alpha`) at fixed `\nu, D, L > 0`
(`main.tex:463`, Fig. 4). -/
theorem rntCondLeftUniformCenter_strictAntiOn_alpha {nu D L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (hL : 0 < L) :
    StrictAntiOn (fun alpha ↦ rntCondLeftUniformCenter nu D alpha L) (Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt; dsimp only
  have hα1 : 0 < α₁ := mem_Ioi.mp hα₁
  have hα2 : 0 < α₂ := mem_Ioi.mp hα₂
  have hk1 : 0 < rntDecayRate nu D α₁ := rntDecayRate_pos hD hα1
  have hk2 : 0 < rntDecayRate nu D α₂ := rntDecayRate_pos hD hα2
  have hk_lt : rntDecayRate nu D α₁ < rntDecayRate nu D α₂ := by
    simp only [rntDecayRate_apply]; apply Real.sqrt_lt_sqrt (by positivity)
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt zero_lt_two) hD]
  have hrewrite : ∀ α, 0 < α →
      Real.sqrt (rntPeclet nu D α / (rntPeclet nu D α + 2)) *
        Real.tanh (rntDecayRate nu D α * L / 4) =
      (nu * L / (4 * D)) * (Real.tanh (rntDecayRate nu D α * L / 4) /
        (rntDecayRate nu D α * L / 4)) := fun α hα ↦ by
    have hk : rntDecayRate nu D α ≠ 0 := (rntDecayRate_pos hD hα).ne'
    have hD0 : D ≠ 0 := hD.ne'
    have hL0 : L ≠ 0 := hL.ne'
    rw [← nu_div_mul_rntDecayRate_eq_sqrt hnu hD hα]
    field_simp
  rw [rntCondLeftUniformCenter_eq hnu hD hα1 hL, rntCondLeftUniformCenter_eq hnu hD hα2 hL,
    hrewrite α₁ hα1, hrewrite α₂ hα2]
  have hu1 : 0 < rntDecayRate nu D α₁ * L / 4 := div_pos (mul_pos hk1 hL) (by norm_num)
  have hu2 : 0 < rntDecayRate nu D α₂ * L / 4 := div_pos (mul_pos hk2 hL) (by norm_num)
  have htd := tanh_div_strictAntiOn hu1 hu2 (by nlinarith [hk_lt, hL])
  dsimp only at htd
  linarith [mul_lt_mul_of_pos_left htd (show 0 < nu * L / (4 * D) by positivity)]

/-- Small-interval limit `L → 0⁺`: conditional splitting probability tends to `1 / 2`
(`main.tex:464`). -/
theorem tendsto_rntCondLeftUniformCenter_L_nhdsWithin_zero {nu D alpha : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    Tendsto (fun L ↦ rntCondLeftUniformCenter nu D alpha L) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hev : (fun L ↦ rntCondLeftUniformCenter nu D alpha L) =ᶠ[𝓝[>] 0] fun L ↦
      (1 + Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
        Real.tanh (rntDecayRate nu D alpha * L / 4)) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with L hL
    exact rntCondLeftUniformCenter_eq hnu hD halpha (mem_Ioi.mp hL)
  rw [tendsto_congr' hev]
  have harg : Tendsto (fun L : ℝ ↦ rntDecayRate nu D alpha * L / 4) (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := rntDecayRate nu D alpha)).mul
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).div_const 4)
  have htanh : Tendsto (fun L : ℝ ↦ Real.tanh (rntDecayRate nu D alpha * L / 4)) (𝓝 0) (𝓝 0) :=
    show Tendsto (Real.tanh ∘ fun L : ℝ ↦ rntDecayRate nu D alpha * L / 4) (𝓝 0) (𝓝 0) by
      simpa [Real.tanh_zero] using (continuous_tanh.tendsto 0).comp harg
  exact (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := Real.sqrt (rntPeclet nu D alpha /
      (rntPeclet nu D alpha + 2)))).mul htanh)).div_const 2) : Tendsto (fun L ↦ (1 +
      Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
        Real.tanh (rntDecayRate nu D alpha * L / 4)) / 2) (𝓝 0) (𝓝 (1 / 2))).mono_left
    nhdsWithin_le_nhds

/-- Large-interval asymptote `L → ∞`: conditional splitting probability tends to
`(1 + \sqrt{\mathrm{Pe}/(\mathrm{Pe} + 2)}) / 2`, depending only on `\mathrm{Pe}`
(`main.tex:464--465`, Fig. 4a). -/
theorem tendsto_rntCondLeftUniformCenter_L_atTop {nu D alpha : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    Tendsto (fun L ↦ rntCondLeftUniformCenter nu D alpha L) atTop
      (𝓝 ((1 + Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2))) / 2)) := by
  have hev : (fun L ↦ rntCondLeftUniformCenter nu D alpha L) =ᶠ[atTop] fun L ↦
      (1 + Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
        Real.tanh (rntDecayRate nu D alpha * L / 4)) / 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact rntCondLeftUniformCenter_eq hnu hD halpha hL
  rw [tendsto_congr' hev]
  have htanh : Tendsto (fun L : ℝ ↦ Real.tanh (rntDecayRate nu D alpha * L / 4)) atTop (𝓝 1) :=
    tendsto_tanh_atTop.comp ((tendsto_id.const_mul_atTop
      (rntDecayRate_pos hD halpha)).atTop_div_const (by norm_num))
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := Real.sqrt
    (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)))).mul htanh)).div_const 2

/-- Small-Péclet limit `\mathrm{Pe} \to 0^+` of the large-`L` asymptote:
`(1 + \sqrt{\mathrm{Pe}/(\mathrm{Pe} + 2)}) / 2 \to 1 / 2` (`main.tex:465`, Fig. 4b). -/
theorem tendsto_rntAsymptote_peclet_nhdsWithin_zero :
    Tendsto (fun Pe : ℝ ↦ (1 + Real.sqrt (Pe / (Pe + 2))) / 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hdiv : Tendsto (fun Pe : ℝ ↦ Pe / (Pe + 2)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun Pe : ℝ ↦ Pe / (Pe + 2)) 0 :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa using hc.tendsto
  have hsqrt : Tendsto (fun Pe : ℝ ↦ Real.sqrt (Pe / (Pe + 2))) (𝓝 0) (𝓝 0) :=
    show Tendsto (Real.sqrt ∘ fun Pe : ℝ ↦ Pe / (Pe + 2)) (𝓝 0) (𝓝 0) by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  exact (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt).div_const 2 :
    Tendsto (fun Pe : ℝ ↦ (1 + Real.sqrt (Pe / (Pe + 2))) / 2) (𝓝 0) (𝓝 (1 / 2))).mono_left
    nhdsWithin_le_nhds

private lemma tendsto_sqrt_peclet_ratio_atTop :
    Tendsto (fun Pe : ℝ ↦ Real.sqrt (Pe / (Pe + 2))) atTop (𝓝 1) := by
  have hev : (fun Pe : ℝ ↦ Pe / (Pe + 2)) =ᶠ[atTop] fun Pe : ℝ ↦ 1 - 2 / (Pe + 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Pe hPe; field_simp; ring
  have hratio : Tendsto (fun Pe : ℝ ↦ Pe / (Pe + 2)) atTop (𝓝 1) := by
    rw [tendsto_congr' hev]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  exact show Tendsto (Real.sqrt ∘ fun Pe : ℝ ↦ Pe / (Pe + 2)) atTop (𝓝 1) by
    simpa [Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hratio

/-- Large-Péclet limit `\mathrm{Pe} \to \infty` of the large-`L` asymptote:
`(1 + \sqrt{\mathrm{Pe}/(\mathrm{Pe} + 2)}) / 2 \to 1` (`main.tex:465`, Fig. 4b). -/
theorem tendsto_rntAsymptote_peclet_atTop :
    Tendsto (fun Pe : ℝ ↦ (1 + Real.sqrt (Pe / (Pe + 2))) / 2) atTop (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_sqrt_peclet_ratio_atTop).div_const 2

/-- Zero-diffusivity limit `D \to 0^+` at fixed `L > 0, \nu > 0, \alpha > 0`:
`\Pi(y_{\mathrm{exit}} = -1 \mid \text{left exit}, x_0 = 0) \to 1` (`main.tex:463`). -/
theorem tendsto_rntCondLeftUniformCenter_D_nhdsWithin_zero {nu alpha L : ℝ}
    (hnu : 0 < nu) (halpha : 0 < alpha) (hL : 0 < L) :
    Tendsto (fun D ↦ rntCondLeftUniformCenter nu D alpha L) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun D ↦ rntCondLeftUniformCenter nu D alpha L) =ᶠ[𝓝[>] 0] fun D ↦
      (1 + Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)) *
        Real.tanh (rntDecayRate nu D alpha * L / 4)) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with D hD
    exact rntCondLeftUniformCenter_eq hnu (mem_Ioi.mp hD) halpha hL
  rw [tendsto_congr' hev]
  have hpe : Tendsto (fun D ↦ rntPeclet nu D alpha) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < nu ^ 2 / alpha by positivity)).congr
      fun D ↦ by rw [rntPeclet_apply]; ring
  have hsqrt : Tendsto (fun D ↦ Real.sqrt (rntPeclet nu D alpha / (rntPeclet nu D alpha + 2)))
      (𝓝[>] 0) (𝓝 1) := tendsto_sqrt_peclet_ratio_atTop.comp hpe
  have hk_top : Tendsto (fun D ↦ rntDecayRate nu D alpha * L / 4) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < nu * L / 4 by positivity))
    filter_upwards [self_mem_nhdsWithin] with D hD
    have hD_pos : 0 < D := mem_Ioi.mp hD
    have hle : nu / D ≤ rntDecayRate nu D alpha := by
      rw [rntDecayRate_apply]
      calc nu / D = Real.sqrt (nu ^ 2 / D ^ 2) := by rw [← div_pow, Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (nu ^ 2 / D ^ 2 + 2 * alpha / D) :=
            Real.sqrt_le_sqrt (by linarith [show 0 ≤ 2 * alpha / D by positivity])
    calc (nu * L / 4) * D⁻¹ = (nu / D) * (L / 4) := by ring
      _ ≤ rntDecayRate nu D alpha * (L / 4) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = rntDecayRate nu D alpha * L / 4 := by ring
  have htanh := tendsto_tanh_atTop.comp hk_top
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hsqrt.mul htanh)).div_const 2

/-! ### 2. Fig. 3b Crossover and Non-Vacuity Witness -/

/-- **Fig. 3b crossover criterion (`main.tex:430`)**: at `x_0 = 0`, exiting left as a right mover
is strictly more likely when initialized as a left mover than as a right mover iff
`\alpha L / \nu + 1 < \cosh(k L / 2) - (\nu / (D k)) \sinh(k L / 2)`. -/
theorem rntJointLeft_right_center_lt_iff {nu D alpha L : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) (hL : 0 < L) :
    rntJointLeft nu D alpha L .right 0 .right < rntJointLeft nu D alpha L .right 0 .left ↔
      alpha * L / nu + 1 <
        Real.cosh (rntDecayRate nu D alpha * L / 2) -
          (nu / (D * rntDecayRate nu D alpha)) * Real.sinh (rntDecayRate nu D alpha * L / 2) := by
  have hk : 0 < rntDecayRate nu D alpha := rntDecayRate_pos hD halpha
  have hden : 0 < (alpha * L / nu) * Real.cosh (rntDecayRate nu D alpha * L / 2) +
      (nu / (D * rntDecayRate nu D alpha)) * Real.sinh (rntDecayRate nu D alpha * L / 2) :=
    add_pos (mul_pos (by positivity) (Real.cosh_pos _))
      (mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity)))
  have hdiff : rntJointLeft nu D alpha L .right 0 .left -
      rntJointLeft nu D alpha L .right 0 .right =
      (1 / 2) * (Real.cosh (rntDecayRate nu D alpha * L / 2) -
        (nu / (D * rntDecayRate nu D alpha)) * Real.sinh (rntDecayRate nu D alpha * L / 2) -
        (alpha * L / nu + 1)) /
      ((alpha * L / nu) * Real.cosh (rntDecayRate nu D alpha * L / 2) +
        (nu / (D * rntDecayRate nu D alpha)) * Real.sinh (rntDecayRate nu D alpha * L / 2)) := by
    rw [rntJointLeft_sub_eq_rntSigma, rntSigma_apply, rntConst1_apply, rntConst2_apply,
      rntConst3_apply]
    simp only [SplitSide.sign_right, mul_zero, Real.exp_zero, mul_one]
    ring
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith

/-- **Figure 3b witness (`main.tex:430--435`)**: on the paper's Figure 3 parameter regime
`(\nu = 1, D = 0.1, \alpha = 2, L = 1)` at `x_0 = 0`, `\pi_+(0, +) < \pi_+(0, -)`. -/
theorem rntJointLeft_right_center_fig3b :
    rntJointLeft 1 (1 / 10) 2 1 .right 0 .right <
      rntJointLeft 1 (1 / 10) 2 1 .right 0 .left := by
  have hnu : (0 : ℝ) < 1 := zero_lt_one
  have hD : (0 : ℝ) < 1 / 10 := by norm_num
  have halpha : (0 : ℝ) < 2 := by norm_num
  have hL : (0 : ℝ) < 1 := zero_lt_one
  rw [rntJointLeft_right_center_lt_iff hnu hD halpha hL]
  have hk : rntDecayRate 1 (1 / 10) 2 = Real.sqrt 140 := by
    simp only [rntDecayRate_apply]; norm_num
  have hkL : rntDecayRate 1 (1 / 10) 2 * 1 / 2 = Real.sqrt 35 := by
    rw [hk, mul_one, show (Real.sqrt 140) / 2 = Real.sqrt (140 / 4) by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    norm_num
  have hratio : (1 : ℝ) / (1 / 10 * rntDecayRate 1 (1 / 10) 2) < 6 / 7 := by
    rw [nu_div_mul_rntDecayRate_eq_sqrt hnu hD halpha, rntPeclet_apply, Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5lt : (5 : ℝ) < Real.sqrt 35 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp5 : (50 : ℝ) < Real.exp 5 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h10 := pow_le_pow_left₀ (by norm_num) h1 10
    have hpow : Real.exp (1 / 2) ^ 10 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (50 : ℝ) < (3 / 2 : ℝ) ^ 10 by norm_num]
  have hcosh_gt : (25 : ℝ) < Real.cosh (Real.sqrt 35) := by
    have he := Real.exp_lt_exp.mpr h5lt
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-Real.sqrt 35)]
  have hsh_lt : Real.sinh (Real.sqrt 35) < Real.cosh (Real.sqrt 35) :=
    Real.sinh_lt_cosh (Real.sqrt 35)
  have hsh_pos : 0 < Real.sinh (Real.sqrt 35) :=
    Real.sinh_pos_iff.mpr (by linarith)
  have hrat_nn : 0 ≤ (1 : ℝ) / (1 / 10 * rntDecayRate 1 (1 / 10) 2) :=
    div_nonneg zero_le_one (mul_nonneg hD.le (rntDecayRate_pos hD halpha).le)
  rw [hkL]
  have h1 : (1 : ℝ) / (1 / 10 * rntDecayRate 1 (1 / 10) 2) * Real.sinh (Real.sqrt 35) <
      (6 / 7 : ℝ) * Real.cosh (Real.sqrt 35) :=
    mul_lt_mul'' hratio hsh_lt hrat_nn hsh_pos.le
  linarith

/-- For any positive `\nu, D, \alpha`, the crossover `\pi_+(0, +) < \pi_+(0, -)` occurs for all
sufficiently large domain sizes `L` (`main.tex:430`). -/
theorem eventually_rntJointLeft_right_center_lt {nu D alpha : ℝ}
    (hnu : 0 < nu) (hD : 0 < D) (halpha : 0 < alpha) :
    ∀ᶠ L in atTop, rntJointLeft nu D alpha L .right 0 .right <
      rntJointLeft nu D alpha L .right 0 .left := by
  set k := rntDecayRate nu D alpha
  set r := nu / (D * k)
  have hk : 0 < k := rntDecayRate_pos hD halpha
  have hr_lt : r < 1 := nu_div_mul_rntDecayRate_lt_one hnu hD halpha
  have hc : 0 < (1 - r) / 2 := by linarith
  have hquad : ∀ᶠ L : ℝ in atTop, alpha * L / nu + 1 < ((1 - r) / 2) * ((k * L / 2) ^ 2 / 2) := by
    have hgrow : Tendsto (fun L : ℝ ↦ ((1 - r) / 2) * (k ^ 2 / 8) * L ^ 2 - (alpha / nu) * L - 1)
        atTop atTop := by
      have hfac : (fun L : ℝ ↦ ((1 - r) / 2) * (k ^ 2 / 8) * L ^ 2 - (alpha / nu) * L - 1) =
          fun L ↦ L * (((1 - r) / 2) * (k ^ 2 / 8) * L + -(alpha / nu)) + (-1) := by ext L; ring
      rw [hfac]
      exact (tendsto_id.atTop_mul_atTop₀ ((tendsto_id.const_mul_atTop
        (show 0 < ((1 - r) / 2) * (k ^ 2 / 8) by positivity)).atTop_add
          tendsto_const_nhds)).atTop_add tendsto_const_nhds
    filter_upwards [hgrow.eventually_gt_atTop 0] with L hL
    have hsimp : ((1 - r) / 2) * ((k * L / 2) ^ 2 / 2) - (alpha * L / nu + 1) =
        ((1 - r) / 2) * (k ^ 2 / 8) * L ^ 2 - (alpha / nu) * L - 1 := by ring
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), hquad] with L hL hq
  rw [rntJointLeft_right_center_lt_iff hnu hD halpha hL]
  have hu : 0 ≤ k * L / 2 := by positivity
  have hexp_ge : (k * L / 2) ^ 2 / 2 ≤ Real.exp (k * L / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hcosh_ge : Real.exp (k * L / 2) / 2 < Real.cosh (k * L / 2) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(k * L / 2))]
  have hsh_lt : Real.sinh (k * L / 2) < Real.cosh (k * L / 2) := Real.sinh_lt_cosh _
  have hr_nn : 0 ≤ r := by positivity
  have h1 : (1 - r) * Real.cosh (k * L / 2) ≤
      Real.cosh (k * L / 2) - r * Real.sinh (k * L / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsh_lt.le hr_nn]
  have h2 : ((1 - r) / 2) * ((k * L / 2) ^ 2 / 2) < (1 - r) * Real.cosh (k * L / 2) := by
    have h3 := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (div_le_div_of_nonneg_right hexp_ge zero_le_two) hcosh_ge)
      (show 0 < 1 - r by linarith)
    linarith
  linarith

/-- Non-vacuity witness on the Fig. 3 parameter regime `(\nu = 1, D = 1/10, \alpha = 2, L = 1)`. -/
theorem exists_rnt_splitting_witness :
    let nu : ℝ := 1; let D : ℝ := 1 / 10; let alpha : ℝ := 2; let L : ℝ := 1
    rntPeclet nu D alpha = 5 ∧ rntDecayRate nu D alpha = Real.sqrt 140 ∧
      (rntGenerator alpha).IsMarkovGenerator ∧
      (∀ y₁ y₀, IsDirichletSplitBC (-L / 2) (L / 2) (if y₁ = y₀ then 1 else 0)
        (fun s x ↦ rntJoint nu D alpha L s y₁ x y₀)) ∧
      (∀ x y₀, ∑ s : SplitSide, marginalSplit Measure.count (rntJoint nu D alpha L) s x y₀ = 1) ∧
      rntCondLeftUniformCenter nu D alpha L =
        (1 + Real.sqrt (5 / 7) * Real.tanh (Real.sqrt 140 / 4)) / 2 ∧
      (1 / 2 < rntCondLeftUniformCenter nu D alpha L ∧
        rntCondLeftUniformCenter nu D alpha L < 1) := by
  intro nu D alpha L
  have hnu : 0 < nu := by norm_num
  have hD : 0 < D := by norm_num
  have halpha : 0 < alpha := by norm_num
  have hL : 0 < L := by norm_num
  have hpe : rntPeclet nu D alpha = 5 := by simp only [rntPeclet_apply, nu, D, alpha]; norm_num
  have hk : rntDecayRate nu D alpha = Real.sqrt 140 := by
    simp only [rntDecayRate_apply, nu, D, alpha]; norm_num
  refine ⟨hpe, hk, isMarkovGenerator_rntGenerator halpha.le,
    fun y₁ y₀ ↦ isDirichletSplitBC_rntJoint hnu hD halpha hL y₁ y₀,
    fun x y₀ ↦ sum_marginalSplit_rntJoint_eq_one L x y₀ hnu hD halpha, ?_,
    rntCondLeftUniformCenter_gt_half_and_lt_one hnu hD halpha hL⟩
  rw [rntCondLeftUniformCenter_eq hnu hD halpha hL, hpe, hk]; norm_num

end Papers.arxiv_2508_07386

end
