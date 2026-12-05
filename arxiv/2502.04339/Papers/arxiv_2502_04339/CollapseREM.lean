module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.CollapseMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Appendix REM Tilted Free Energy and Nishimori Derivative Identity

This module formalizes the Appendix (`main.tex:344–358`) of George, Veiga, and Macris
(`arXiv:2502.04339v1`):

- Tilted forward density `tiltedForwardDensity` (`P_{t,λ}^+(x)`, `main.tex:347`) and finite-`d`
  tilted free energy `tiltedFreeEnergy` (`g_t(λ) = d⁻¹ E_{x ~ P_t^+}[log P_{t,λ}^+(x)]`,
  `main.tex:349`).
- Exact finite-`d` Nishimori derivative `hasDerivAt_tiltedFreeEnergy_one` /
  `deriv_tiltedFreeEnergy_one` (`g_t'(1) = -1/2` for every `d ≥ 1` and bounded measurable `φ`,
  `main.tex:351–355`).
- Equivalence of the REM condensation threshold `α + g_t(1) - g_t'(1) = 0` with the collapse
  condition (`appendix_condensation_iff_collapse` and `appendix_condensation_shifted_iff_collapse`,
  `main.tex:357`).

## Source correspondence

- `main.tex` (Appendix, lines 344–358).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal

namespace Papers.arxiv_2502_04339

section AppendixTiltedREM

/-- Tilted forward density `P_{t,λ}^+(x)` in the Appendix REM analysis (`main.tex:347`). -/
@[expose] def tiltedForwardDensity {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t lam : ℝ) (x : Fin d → ℝ) : ℝ :=
  (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
    ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
      Real.exp (-lam * ((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
        (2 * ouNoiseVar t)))

/-- Unfolding lemma for `tiltedForwardDensity`. -/
theorem tiltedForwardDensity_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t lam : ℝ) (x : Fin d → ℝ) :
    tiltedForwardDensity F φ ρ μ t lam x =
      (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
          Real.exp (-lam * ((∑ j : Fin d,
            (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) / (2 * ouNoiseVar t))) := rfl

/-- At `λ = 1`, `P_{t,1}^+(x) = P_t^+(x)`. -/
theorem tiltedForwardDensity_one {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    tiltedForwardDensity F φ ρ μ t 1 x = forwardComponentDensity F φ ρ μ t x := by
  rw [tiltedForwardDensity_def, forwardComponentDensity_def, ← integral_const_mul]
  congr 1; ext ξ; simp only [gaussianVecDensity_def, neg_one_mul]; ring

/-- Finite-`d` tilted free energy `g_t(λ) = d⁻¹ E_{x ∼ P_t^+}[log P_{t,λ}^+(x)]`
(`main.tex:349`). -/
@[expose] def tiltedFreeEnergy {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t lam : ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∫ x : Fin d → ℝ,
    forwardComponentDensity F φ ρ μ t x * Real.log (tiltedForwardDensity F φ ρ μ t lam x)

/-- Unfolding lemma for `tiltedFreeEnergy`. -/
theorem tiltedFreeEnergy_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t lam : ℝ) :
    tiltedFreeEnergy F φ ρ μ t lam =
      (d : ℝ)⁻¹ * ∫ x : Fin d → ℝ,
        forwardComponentDensity F φ ρ μ t x *
          Real.log (tiltedForwardDensity F φ ρ μ t lam x) := rfl

private theorem tiltedForwardDensity_pos_and_continuous {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t lam : ℝ} (ht : 0 < t) (hlam : 0 ≤ lam) :
    (∀ x : Fin d → ℝ, 0 < tiltedForwardDensity F φ ρ μ t lam x) ∧
      Continuous (tiltedForwardDensity F φ ρ μ t lam) := by
  have hh := ouNoiseVar_pos ht
  let G : (Fin d → ℝ) → (Fin p → ℝ) → ℝ := fun x ξ ↦
    latentComponentDensity ρ μ ξ * Real.exp (-lam *
      ((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
        (2 * ouNoiseVar t)))
  have hmeas_x : ∀ x : Fin d → ℝ, Measurable (G x) := fun x ↦
    (latentComponentDensity_measurable ρ μ).mul
      (Real.measurable_exp.comp ((measurable_tiltedQuad_slice F hφ_meas t x).const_mul (-lam)))
  have hdom_x : ∀ x ξ, ‖G x ξ‖ ≤ latentComponentDensity ρ μ ξ := fun x ξ ↦ by
    have hq0 := (latentComponentDensity_pos hρ μ ξ).le
    have hquad0 : 0 ≤ (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
        (2 * ouNoiseVar t) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hq0 (Real.exp_pos _).le)]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hq0
  refine ⟨fun x ↦ ?_, continuous_const.mul (continuous_of_dominated
    (fun x ↦ (hmeas_x x).aestronglyMeasurable) (fun x ↦ Filter.Eventually.of_forall (hdom_x x))
    (integrable_latentComponentDensity hρ μ) (Filter.Eventually.of_forall fun _ ↦ by fun_prop))⟩
  rw [tiltedForwardDensity_def]
  refine mul_pos (by positivity) ?_
  have hint := Integrable.mono' (integrable_latentComponentDensity hρ μ)
    (hmeas_x x).aestronglyMeasurable (Filter.Eventually.of_forall (hdom_x x))
  rw [integral_pos_iff_support_of_nonneg
    (fun ξ ↦ mul_nonneg (latentComponentDensity_pos hρ μ ξ).le (Real.exp_pos _).le) hint]
  have hsupp : Function.support (G x) = Set.univ := by
    ext ξ; simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (mul_pos (latentComponentDensity_pos hρ μ ξ) (Real.exp_pos _)).ne'
  rw [hsupp]; exact Measure.measure_univ_pos.mpr (NeZero.ne _)

private theorem hasDerivAt_tiltedForwardDensity {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ_C : ∀ u, |φ u| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t)
    (x : Fin d → ℝ) {lam : ℝ} (hlam : lam ∈ Metric.ball (1 : ℝ) (1 / 2)) :
    let Q : (Fin d → ℝ) → (Fin p → ℝ) → ℝ := fun x ξ ↦
      (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) / (2 * ouNoiseVar t)
    HasDerivAt (fun r ↦ tiltedForwardDensity F φ ρ μ t r x)
      (-(2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-lam * Q x ξ)) lam := by
  intro Q
  have hh := ouNoiseVar_pos ht
  let Qmax : ℝ := (∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
    ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t
  have hQ_bnd : ∀ ξ, 0 ≤ Q x ξ ∧ Q x ξ ≤ Qmax :=
    fun ξ ↦ tiltedQuad_bounds_of_bdd F φ hC hφ_C ht x ξ
  have hQx_meas : Measurable (Q x) := measurable_tiltedQuad_slice F hφ_meas t x
  let G : ℝ → (Fin p → ℝ) → ℝ := fun r ξ ↦ latentComponentDensity ρ μ ξ * Real.exp (-r * Q x ξ)
  let G' : ℝ → (Fin p → ℝ) → ℝ := fun r ξ ↦
    -latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-r * Q x ξ)
  have hG_meas : ∀ᶠ r in nhds lam, AEStronglyMeasurable (G r) volume :=
    Filter.Eventually.of_forall fun r ↦
      ((latentComponentDensity_measurable ρ μ).mul
        (Real.measurable_exp.comp (hQx_meas.const_mul (-r)))).aestronglyMeasurable
  have hlam0 : 0 ≤ lam := by linarith [(abs_lt.mp (Metric.mem_ball.mp hlam)).1]
  have hG_int : Integrable (G lam) volume :=
    (integrable_tilted_weighted F hφ_meas hC hφ_C hρ μ ht hlam0 x).1
  have hG'_meas : AEStronglyMeasurable (G' lam) volume :=
    (((latentComponentDensity_measurable ρ μ).neg.mul hQx_meas).mul
      (Real.measurable_exp.comp (hQx_meas.const_mul (-lam)))).aestronglyMeasurable
  have hbound : ∀ᵐ ξ ∂volume, ∀ r ∈ Metric.ball (1 : ℝ) (1 / 2),
      ‖G' r ξ‖ ≤ Qmax * latentComponentDensity ρ μ ξ := by
    filter_upwards with ξ; intro r hr
    have hr0 : 0 ≤ r := by linarith [(abs_lt.mp (Metric.mem_ball.mp hr)).1]
    have hq0 := (latentComponentDensity_pos hρ μ ξ).le
    have hexp1 : Real.exp (-r * Q x ξ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(hQ_bnd ξ).1])
    change ‖-latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-r * Q x ξ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hq0,
      abs_of_nonneg (hQ_bnd ξ).1, abs_of_nonneg (Real.exp_pos _).le]
    calc latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-r * Q x ξ)
        ≤ latentComponentDensity ρ μ ξ * Qmax * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hQ_bnd ξ).2 hq0) hexp1 (Real.exp_pos _).le
            (mul_nonneg hq0 ((hQ_bnd ξ).1.trans (hQ_bnd ξ).2))
      _ = Qmax * latentComponentDensity ρ μ ξ := by ring
  have hdiff : ∀ᵐ ξ ∂volume, ∀ r ∈ Metric.ball (1 : ℝ) (1 / 2),
      HasDerivAt (fun r' ↦ G r' ξ) (G' r ξ) r := by
    filter_upwards with ξ; intro r _
    have hexp : HasDerivAt (fun r' : ℝ ↦ Real.exp (-r' * Q x ξ))
        ((-Q x ξ) * Real.exp (-r * Q x ξ)) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).neg.mul_const (Q x ξ)).exp)
    convert hexp.const_mul (latentComponentDensity ρ μ ξ) using 1; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds hlam) hG_meas hG_int hG'_meas hbound
    ((integrable_latentComponentDensity hρ μ).const_mul Qmax) hdiff).2
  have hfun : (fun r ↦ tiltedForwardDensity F φ ρ μ t r x) =
      fun r ↦ (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) * ∫ ξ : Fin p → ℝ, G r ξ := rfl
  rw [hfun]
  convert hmain.const_mul ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)) using 1
  have hneg_pull : (∫ ξ : Fin p → ℝ, G' lam ξ) =
      -(∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-lam * Q x ξ)) := by
    rw [← integral_neg]; congr 1; ext ξ; dsimp [G']; ring
  rw [hneg_pull]; ring

/-- **Exact finite-`d` Appendix Nishimori derivative** (`main.tex:351–355`):
for every dimension `d ≥ 1`, bounded measurable activation `φ`, `ρ > 0`, and `t > 0`,
the tilted free energy satisfies `g_t'(1) = -1/2` identically. -/
theorem hasDerivAt_tiltedFreeEnergy_one {d p : ℕ} (hd : 0 < d) (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ u, |φ u| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (tiltedFreeEnergy F φ ρ μ t) (-(1 / 2 : ℝ)) 1 := by
  rcases hφ_bdd with ⟨C0, hC0⟩
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hφ_C : ∀ u, |φ u| ≤ C := fun u ↦ (hC0 u).trans (le_max_left _ _)
  have hh := ouNoiseVar_pos ht
  let c : ℝ := (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  let Q : (Fin d → ℝ) → (Fin p → ℝ) → ℝ := fun x ξ ↦
    (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) / (2 * ouNoiseVar t)
  let Qmax : (Fin d → ℝ) → ℝ := fun x ↦
    (∑ j : Fin d, x j ^ 2) / ouNoiseVar t + ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t
  have hQ_bnd : ∀ x ξ, 0 ≤ Q x ξ ∧ Q x ξ ≤ Qmax x :=
    fun x ξ ↦ tiltedQuad_bounds_of_bdd F φ hC hφ_C ht x ξ
  have hQ_meas : Measurable (Function.uncurry Q) := measurable_tiltedQuad F hφ_meas t
  let Pderiv : ℝ → (Fin d → ℝ) → ℝ := fun lam x ↦
    -c * ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-lam * Q x ξ)
  let F_int : ℝ → (Fin d → ℝ) → ℝ := fun r x ↦
    forwardComponentDensity F φ ρ μ t x * Real.log (tiltedForwardDensity F φ ρ μ t r x)
  let F'_int : ℝ → (Fin d → ℝ) → ℝ := fun r x ↦
    forwardComponentDensity F φ ρ μ t x * (Pderiv r x / tiltedForwardDensity F φ ρ μ t r x)
  have hQmax_bound_int : Integrable (fun x : Fin d → ℝ ↦
      forwardComponentDensity F φ ρ μ t x * Qmax x) := by
    have hq := integrable_quad_mul_exp_neg_div (d := d) (2 * ouNoiseVar t)
      (ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t) (ouNoiseVar t)⁻¹ (by positivity)
    refine Integrable.mono' (hq.const_mul
        (c * Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)))) ?_ ?_
    · exact ((forwardComponentDensity_measurable F hφ_meas hρ μ ht).mul
        ((Measurable.div_const (Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_pi_apply j).pow_const 2) _).add measurable_const)).aestronglyMeasurable
    · filter_upwards with x
      have hpos := forwardComponentDensity_pos F hφ_meas hρ μ ht x
      have hQ0 : 0 ≤ Qmax x := (hQ_bnd x 0).1.trans (hQ_bnd x 0).2
      rw [Real.norm_of_nonneg (mul_nonneg hpos.le hQ0)]
      have hq_eq : Qmax x = ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t +
          (ouNoiseVar t)⁻¹ * ∑ j : Fin d, x j ^ 2 := by dsimp only [Qmax]; ring
      rw [← hq_eq]
      nlinarith [mul_le_mul_of_nonneg_right
        (forwardComponentDensity_le_gauss F hφ_meas hC hφ_C hρ μ ht x) hQ0]
  have hF_meas : ∀ᶠ r in nhds (1 : ℝ), AEStronglyMeasurable (F_int r) volume := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by positivity : (0 : ℝ) < 1 / 2)] with r hr
    have hr0 : 0 ≤ r := by linarith [(abs_lt.mp (Metric.mem_ball.mp hr)).1]
    exact ((forwardComponentDensity_measurable F hφ_meas hρ μ ht).mul (Real.measurable_log.comp
      (tiltedForwardDensity_pos_and_continuous F hφ_meas hρ μ ht
        hr0).2.measurable)).aestronglyMeasurable
  have hF_int : Integrable (F_int 1) volume := by
    have heq : F_int 1 = fun x ↦ Real.log (forwardComponentDensity F φ ρ μ t x) *
        forwardComponentDensity F φ ρ μ t x := by
      ext x; simp only [F_int, tiltedForwardDensity_one]; ring
    rw [heq]
    have hint_P := integrable_log_forwardComponentDensity_of_bdd F hφ_meas ⟨C0, hC0⟩ hρ μ μ ht
    rw [forwardComponentMeasure_def, integrable_withDensity_iff
      (forwardComponentDensity_measurable F hφ_meas hρ μ ht).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_P
    refine hint_P.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (forwardComponentDensity_pos F hφ_meas hρ μ ht x).le]
  have hF'_meas : AEStronglyMeasurable (F'_int 1) volume := by
    have heq : F'_int 1 = Pderiv 1 := by
      ext x; dsimp only [F'_int]
      rw [tiltedForwardDensity_one,
        mul_div_cancel₀ _ (forwardComponentDensity_pos F hφ_meas hρ μ ht x).ne']
    rw [heq]
    have hm : StronglyMeasurable (Function.uncurry fun x ξ ↦
        latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-1 * Q x ξ)) :=
      ((((latentComponentDensity_measurable ρ μ).comp measurable_snd).mul hQ_meas).mul
        (Real.measurable_exp.comp (hQ_meas.const_mul (-1)))).stronglyMeasurable
    exact (hm.integral_prod_right.const_mul (-c)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball (1 : ℝ) (1 / 2),
      ‖F'_int r x‖ ≤ forwardComponentDensity F φ ρ μ t x * Qmax x := by
    filter_upwards with x; intro r hr
    have hr0 : 0 ≤ r := by linarith [(abs_lt.mp (Metric.mem_ball.mp hr)).1]
    have hpos_p := forwardComponentDensity_pos F hφ_meas hρ μ ht x
    have hpos_t := (tiltedForwardDensity_pos_and_continuous F hφ_meas hρ μ ht hr0).1 x
    have hP_le : |Pderiv r x| ≤ Qmax x * tiltedForwardDensity F φ ρ μ t r x := by
      dsimp only [Pderiv]; rw [abs_mul, abs_neg, abs_of_nonneg hc_pos.le]
      obtain ⟨hint_den, hint_num⟩ :=
        integrable_tilted_weighted F hφ_meas hC hφ_C hρ μ ht hr0 x
      have hi_nn : 0 ≤ ∫ ξ : Fin p → ℝ,
          latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-r * Q x ξ) :=
        integral_nonneg fun ξ ↦
          mul_nonneg (mul_nonneg (latentComponentDensity_pos hρ μ ξ).le (hQ_bnd x ξ).1)
            (Real.exp_pos _).le
      have hi_le := integral_mono hint_num (hint_den.const_mul (Qmax x)) fun ξ ↦ by
        nlinarith [mul_le_mul_of_nonneg_left (hQ_bnd x ξ).2 (latentComponentDensity_pos hρ μ ξ).le,
          Real.exp_pos (-r * Q x ξ)]
      rw [integral_const_mul] at hi_le; rw [abs_of_nonneg hi_nn, tiltedForwardDensity_def]
      calc c * ∫ ξ, latentComponentDensity ρ μ ξ * Q x ξ * Real.exp (-r * Q x ξ)
          ≤ c * (Qmax x * ∫ ξ, latentComponentDensity ρ μ ξ * Real.exp (-r * Q x ξ)) :=
            mul_le_mul_of_nonneg_left hi_le hc_pos.le
        _ = Qmax x * (c * ∫ ξ, latentComponentDensity ρ μ ξ * Real.exp (-r * Q x ξ)) := by ring
    dsimp only [F'_int]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hpos_p.le, abs_of_nonneg hpos_t.le]
    calc forwardComponentDensity F φ ρ μ t x * (|Pderiv r x| / tiltedForwardDensity F φ ρ μ t r x)
        ≤ forwardComponentDensity F φ ρ μ t x *
            ((Qmax x * tiltedForwardDensity F φ ρ μ t r x) /
              tiltedForwardDensity F φ ρ μ t r x) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP_le hpos_t.le) hpos_p.le
      _ = forwardComponentDensity F φ ρ μ t x * Qmax x := by
          rw [mul_div_cancel_right₀ _ hpos_t.ne']
  have hdiff : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball (1 : ℝ) (1 / 2),
      HasDerivAt (fun r' ↦ F_int r' x) (F'_int r x) r := by
    filter_upwards with x; intro r hr
    have hr0 : 0 ≤ r := by linarith [(abs_lt.mp (Metric.mem_ball.mp hr)).1]
    have hpos_t := (tiltedForwardDensity_pos_and_continuous F hφ_meas hρ μ ht hr0).1 x
    simpa [F_int, F'_int, Pderiv, Q, c, mul_comm (forwardComponentDensity F φ ρ μ t x),
      div_eq_mul_inv] using ((hasDerivAt_tiltedForwardDensity F hφ_meas hC hφ_C hρ μ ht x hr).log
        hpos_t.ne').const_mul (forwardComponentDensity F φ ρ μ t x)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (1 : ℝ) (by positivity : (0 : ℝ) < 1 / 2))
    hF_meas hF_int hF'_meas hbound hQmax_bound_int hdiff).2
  have heval : (∫ x : Fin d → ℝ, F'_int 1 x) = -(d : ℝ) / 2 := by
    have heq_f' : F'_int 1 = fun x ↦
        -∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ *
          (Q x ξ * gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
            (ouNoiseVar t) x) := by
      ext x; dsimp only [F'_int]
      rw [tiltedForwardDensity_one,
        mul_div_cancel₀ _ (forwardComponentDensity_pos F hφ_meas hρ μ ht x).ne']
      dsimp only [Pderiv]; rw [neg_mul, ← integral_const_mul]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [Q, gaussianVecDensity_def, c, neg_one_mul]; ring)
    rw [heq_f', integral_neg]
    have hjoint_int : Integrable (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
        latentComponentDensity ρ μ q.2 *
          (Q q.1 q.2 * gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ q.2 j)
            (ouNoiseVar t) q.1)) (volume.prod volume) := by
      have hq := integrable_quad_mul_exp_neg_div (d := d) (2 * ouNoiseVar t)
        (ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t) (ouNoiseVar t)⁻¹ (by positivity)
      have hleft : Integrable (fun x : Fin d → ℝ ↦
          Qmax x * (c * Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) *
            Real.exp (-((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t))))) := by
        refine (hq.const_mul
          (c * Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)))).congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [Qmax]
        rw [show -((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t)) =
          -((∑ j : Fin d, x j ^ 2) / (2 * (2 * ouNoiseVar t))) by ring]; ring
      refine Integrable.mono' (hleft.mul_prod (integrable_latentComponentDensity hρ μ)) ?_ ?_
      · have hm3 : Measurable (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
            gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ q.2 j)
              (ouNoiseVar t) q.1) := by
          rw [show (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
              gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ q.2 j)
                (ouNoiseVar t) q.1) = fun q ↦ c * Real.exp (-Q q.1 q.2) from
            funext fun _ ↦ by simp only [gaussianVecDensity_def, Q, c]]
          exact measurable_const.mul (Real.measurable_exp.comp hQ_meas.neg)
        exact (((latentComponentDensity_measurable ρ μ).comp measurable_snd).mul
          (hQ_meas.mul hm3)).aestronglyMeasurable
      · filter_upwards with ⟨x, ξ⟩
        have hq0 := (latentComponentDensity_pos hρ μ ξ).le
        have hg0 := (gaussianVecDensity_pos (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
          hh x).le
        have hQ0_max : 0 ≤ Qmax x := (hQ_bnd x ξ).1.trans (hQ_bnd x ξ).2
        have hexp_le : gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
            (ouNoiseVar t) x ≤
            c * Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) *
              Real.exp (-((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t))) := by
          rw [gaussianVecDensity_def]
          have hdiv := div_le_div_of_nonneg_right
            (sum_sq_embed_bounds_of_bdd F φ hC hφ_C t x ξ).2 (by positivity : 0 ≤ 2 * ouNoiseVar t)
          have hrw : ((∑ j : Fin d, x j ^ 2) / 2 - ouSignalScale t ^ 2 * d * C ^ 2) /
              (2 * ouNoiseVar t) =
              (∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) -
                ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t) := by
            field_simp [hh.ne']; ring
          have hex := Real.exp_le_exp.mpr (by linarith :
            -((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
              (2 * ouNoiseVar t)) ≤
              ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t) +
                -((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t)))
          rw [Real.exp_add] at hex; dsimp only [c]
          nlinarith [mul_le_mul_of_nonneg_left hex hc_pos.le]
        rw [Real.norm_of_nonneg (mul_nonneg hq0 (mul_nonneg (hQ_bnd x ξ).1 hg0))]
        calc latentComponentDensity ρ μ ξ * (Q x ξ *
              gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
                (ouNoiseVar t) x)
            ≤ latentComponentDensity ρ μ ξ * (Qmax x *
                (c * Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) *
                  Real.exp (-((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hQ_bnd x ξ).2 hexp_le hg0 hQ0_max) hq0
          _ = _ := by ring
    rw [integral_integral_swap hjoint_int]
    have hinner_x : ∀ ξ : Fin p → ℝ,
        (∫ x : Fin d → ℝ, latentComponentDensity ρ μ ξ *
          (Q x ξ * gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
            (ouNoiseVar t) x)) =
        latentComponentDensity ρ μ ξ * ((d : ℝ) / 2) := fun ξ ↦ by
      rw [integral_const_mul]; congr 1
      let m_shift : Fin d → ℝ := fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j
      rw [← integral_add_right_eq_self (fun x : Fin d → ℝ ↦
        Q x ξ * gaussianVecDensity m_shift (ouNoiseVar t) x) m_shift]
      have hshift_eq : (fun y : Fin d → ℝ ↦
          Q (y + m_shift) ξ * gaussianVecDensity m_shift (ouNoiseVar t) (y + m_shift)) =
          fun y : Fin d → ℝ ↦
            (2 * ouNoiseVar t)⁻¹ * ((∑ j : Fin d, y j ^ 2) *
              gaussianVecDensity 0 (ouNoiseVar t) y) := by
        ext y; simp only [Q, gaussianVecDensity_def, Pi.add_apply, Pi.zero_apply, m_shift,
          add_sub_cancel_right, sub_zero]; ring
      rw [hshift_eq, integral_const_mul,
        (integrable_and_integral_sum_sq_mul_gaussianVecDensity (ouNoiseVar t) hh).2]
      field_simp [hh.ne']
    simp_rw [hinner_x, integral_mul_const, integral_latentComponentDensity hρ μ, one_mul]; ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hscaled := hderiv_int.const_mul (d : ℝ)⁻¹
  rw [heval] at hscaled
  change HasDerivAt (fun r ↦ (d : ℝ)⁻¹ * ∫ x : Fin d → ℝ, F_int r x) _ 1
  convert hscaled using 1; field_simp [hd_ne]

/-- Exact derivative value `deriv (tiltedFreeEnergy F φ ρ μ t) 1 = -1/2` (`main.tex:351–355`). -/
theorem deriv_tiltedFreeEnergy_one {d p : ℕ} (hd : 0 < d) (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ C : ℝ, ∀ u, |φ u| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (tiltedFreeEnergy F φ ρ μ t) 1 = -(1 / 2 : ℝ) :=
  (hasDerivAt_tiltedFreeEnergy_one hd F hφ_meas hφ_bdd hρ μ ht).deriv

/-- Equivalence of the Appendix REM condensation condition `α + g_t(1) - g_t'(1) = 0` and the
collapse condition `α + g_t(1) = -1/2` (`main.tex:357`). -/
theorem appendix_condensation_iff_collapse {d p : ℕ} (hd : 0 < d)
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) (α : ℝ) :
    α + tiltedFreeEnergy F φ ρ μ t 1 - deriv (tiltedFreeEnergy F φ ρ μ t) 1 = 0 ↔
      α + tiltedFreeEnergy F φ ρ μ t 1 = -(1 / 2 : ℝ) := by
  rw [deriv_tiltedFreeEnergy_one hd F hφ_meas hφ_bdd hρ μ ht]
  constructor <;> intro h <;> linarith

/-- Equivalence of the REM condensation condition and the collapse condition (`\label{coll}`,
`main.tex:267`) including the `(1/2) log(2π h_t)` normalization offset between `Z_2^+(t)` and
`P_t^+(x)`. -/
theorem appendix_condensation_shifted_iff_collapse {d p : ℕ} (hd : 0 < d)
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) (α : ℝ) :
    α + ((1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        tiltedFreeEnergy F φ ρ μ t 1) - deriv (tiltedFreeEnergy F φ ρ μ t) 1 = 0 ↔
      α + (1 / 2 : ℝ) * Real.log (2 * Real.pi * ouNoiseVar t) +
        tiltedFreeEnergy F φ ρ μ t 1 = -(1 / 2 : ℝ) := by
  rw [deriv_tiltedFreeEnergy_one hd F hφ_meas hφ_bdd hρ μ ht]
  constructor <;> intro h <;> linarith

end AppendixTiltedREM

end Papers.arxiv_2502_04339
