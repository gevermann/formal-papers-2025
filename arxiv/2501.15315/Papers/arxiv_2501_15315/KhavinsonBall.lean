module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2501_15315.Defs

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Liu's Sharp Khavinson Gradient Estimate on the Euclidean Unit Ball

This module proves Congwen Liu's sharp pointwise gradient and directional-derivative estimates for
real-valued bounded harmonic functions on the open Euclidean unit ball `Metric.ball 0 1 ⊆ ℝⁿ`
(`n ≥ 2`), resolving the Khavinson problem on the ball: the optimal pointwise upper bound on the
gradient norm `‖gradient U x‖` coincides with the optimal bound in the radial direction (and holds
in every unit direction `ℓ`).

## Main declarations

* `Papers.arxiv_2501_15315.liu_unitBall_directional_estimate`: for `2 ≤ n`, any real-valued bounded
  harmonic function `U` on `Metric.ball 0 1`, any `x ∈ Metric.ball 0 1`, and any unit vector `ℓ`,
  `|lineDeriv ℝ U x ℓ| ≤ liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' ball 0 1)`.
* `Papers.arxiv_2501_15315.liu_unitBall_radial_estimate`: radial specialization at `x ≠ 0` along
  `r(x) = ‖x‖⁻¹ • x`.
* `Papers.arxiv_2501_15315.liu_unitBall_gradient_estimate`: sharp pointwise gradient estimate
  `‖gradient U x‖ ≤ liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' ball 0 1)`.

## Source correspondence

* Section 2 of `arXiv:2501.15315v1`: Liu's unit-ball Khavinson proposition for real-valued bounded
  harmonic functions on `𝔹ⁿ`, proved unconditionally via the Poisson integral representation,
  planar/complex Möbius substitutions, periodic cosine convexity, and a one-dimensional involution.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Shared kernel integrands, positivity, and continuity of `liuGradientFactor` -/

private def dirKernelIntegrand (n : ℕ) (r c s α : ℝ) : ℝ :=
  |(-2 * r * (1 - 2 * r * c + r ^ 2) + (n : ℝ) * (1 - r ^ 2) * (c - r)) * Real.cos α +
      (n : ℝ) * (1 - r ^ 2) * s * Real.sin α| / (1 - 2 * r * c + r ^ 2) ^ ((n : ℝ) / 2 + 1)
private def poissonDerivKernel (n : ℕ) (x ℓ y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |-2 * ⟪x, ℓ⟫ * ‖x - y‖ ^ 2 + (n : ℝ) * (1 - ‖x‖ ^ 2) * ⟪y - x, ℓ⟫| /
    (‖x - y‖ ^ 2) ^ ((n : ℝ) / 2 + 1)
private theorem poissonQuad_pos {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : c ≤ 1) :
    0 < 1 - 2 * r * c + r ^ 2 := (pow_pos (by linarith : 0 < 1 - r) 2).trans_le (by nlinarith)
private theorem one_sub_sq_mul_sq_pos {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < 1 - r ^ 2 * s ^ 2 := by
  have hr_sq : 0 < 1 - r ^ 2 := by nlinarith
  linarith [mul_le_of_le_one_right (sq_nonneg r) (by nlinarith : s ^ 2 ≤ 1)]
private theorem injOn_and_image_eq_of_inv {α : Type*} {s : Set α} {f g : α → α}
    (hf : MapsTo f s s) (hg : MapsTo g s s) (hl : ∀ x ∈ s, g (f x) = x)
    (hr : ∀ x ∈ s, f (g x) = x) : InjOn f s ∧ f '' s = s :=
  ⟨fun a ha b hb hab ↦ by rw [← hl a ha, hab, hl b hb],
    Subset.antisymm (image_subset_iff.mpr hf) fun y hy ↦ ⟨g y, hg hy, hr y hy⟩⟩
private theorem centered_betaMeasure_density {n : ℕ} (hn : 2 ≤ n) :
    let a : ℝ := ((n : ℝ) - 1) / 2
    let ρ : ℝ → ℝ := (Ioo (-1 : ℝ) 1).indicator fun z ↦ (1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a
    0 < a ∧ Measurable ρ ∧ (0 ≤ᵐ[volume] ρ) ∧ (betaMeasure a a).map (fun x ↦ -1 + 2 * x) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) := by
  intro a ρ; have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hmeas : Measurable ρ :=
    (((continuous_const.sub (continuous_pow 2)).measurable.pow_const _).div_const _).indicator
      measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume] ρ := ae_of_all _ fun z ↦ by
    dsimp [ρ]; by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz]
      exact div_nonneg (Real.rpow_nonneg (by nlinarith [hz.1, hz.2]) _)
        (beta_pos (by norm_num) ha).le
    · rw [indicator_of_notMem hz]
  refine ⟨ha, hmeas, hnn, ?_⟩
  rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity]
  congr 1; funext z; by_cases hz : z ∈ Ioo (-1 : ℝ) 1 <;> simp [ρ, hz]
private theorem integrableOn_one_sub_sq_rpow_ball {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2)) (Ioo (-1 : ℝ) 1) := by
  obtain ⟨ha, hmeas, hnn, hν⟩ := centered_betaMeasure_density hn
  let a : ℝ := ((n : ℝ) - 1) / 2
  have _ : IsProbabilityMeasure (betaMeasure a a) := isProbabilityMeasureBeta ha ha
  have hint := TauCeti.Probability.integrable_of_eq_withDensity hν hmeas.aemeasurable hnn
  rw [integrable_indicator_iff measurableSet_Ioo] at hint
  have hmul : Integrable (fun z : ℝ ↦ (1 - z ^ 2) ^ (a - 1) / beta (1 / 2) a * beta (1 / 2) a)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := hint.mul_const (beta (1 / 2) a)
  refine hmul.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun z _ ↦ ?_)
  dsimp only; rw [div_mul_cancel₀ _ (beta_pos (by norm_num) ha).ne',
    show a - 1 = (n : ℝ) / 2 - 3 / 2 by dsimp [a]; ring]
private theorem liuGradientFactor_nonneg_of_mem_ball {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) : 0 ≤ liuGradientFactor n x := by
  have _hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx; have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  rw [liuGradientFactor_def]
  refine mul_nonneg (mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
    (div_nonneg (by linarith) (by linarith [norm_nonneg x])))
    (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _))
        (Real.rpow_nonneg (by nlinarith [ht.2, norm_nonneg x, sq_nonneg (1 - ‖x‖)]) _))
private theorem continuousOn_liuIntegralAux {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR1 : R < 1) :
    ContinuousOn (fun s : ℝ ↦ ∫ t in Ioo (-1 : ℝ) 1,
      |t - ((n : ℝ) - 2) / (n : ℝ) * s| * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) /
        (1 - 2 * t * s + s ^ 2) ^ ((n : ℝ) / 2 - 1)) (Icc 0 R) := by
  have hn_cast : (2 : ℝ) ≤ n := mod_cast hn
  set p : ℝ := (n : ℝ) / 2 - 3 / 2; set q : ℝ := (n : ℝ) / 2 - 1
  have hq : 0 ≤ q := by dsimp [q]; linarith
  let cR : ℝ := 2 / ((1 - R) ^ 2) ^ q
  have hden_lb : ∀ s ∈ Icc (0 : ℝ) R, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 - R) ^ 2 ≤ 1 - 2 * t * s + s ^ 2 := fun s hs t ht ↦
    (by nlinarith [hs.2, hR1] : (1 - R) ^ 2 ≤ (1 - s) ^ 2).trans (by nlinarith [ht.2, hs.1])
  have hnum_ub : ∀ s ∈ Icc (0 : ℝ) R, ∀ t ∈ Ioo (-1 : ℝ) 1,
      |t - ((n : ℝ) - 2) / (n : ℝ) * s| ≤ 2 := fun s hs t ht ↦ by
    have hc0 : 0 ≤ ((n : ℝ) - 2) / (n : ℝ) := div_nonneg (by linarith) (by positivity)
    have hc1 : ((n : ℝ) - 2) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hp1 := (mul_le_mul hc1 (hs.2.trans hR1.le) hs.1 zero_le_one).trans_eq (one_mul 1)
    exact abs_le.mpr ⟨by linarith [ht.1, hp1], by linarith [ht.2, mul_nonneg hc0 hs.1]⟩
  have hpt_cont : ∀ t ∈ Ioo (-1 : ℝ) 1, ContinuousOn (fun s : ℝ ↦
      |t - ((n : ℝ) - 2) / (n : ℝ) * s| * (1 - t ^ 2) ^ p /
        (1 - 2 * t * s + s ^ 2) ^ q) (Icc 0 R) := fun t ht ↦
    ContinuousOn.div (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
      Or.inl ((pow_pos (by linarith) 2).trans_le (hden_lb s hs t ht)).ne') fun s hs ↦
      (Real.rpow_pos_of_pos ((pow_pos (by linarith) 2).trans_le (hden_lb s hs t ht)) q).ne'
  refine continuousOn_of_dominated
    (bound := fun t ↦ cR * (1 - t ^ 2) ^ p) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    ((integrableOn_one_sub_sq_rpow_ball hn).const_mul cR)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hpt_cont))
  · exact (by fun_prop : Measurable fun t : ℝ ↦
      |t - ((n : ℝ) - 2) / (n : ℝ) * s| * (1 - t ^ 2) ^ p /
        (1 - 2 * t * s + s ^ 2) ^ q).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    have hd_pos : 0 < (1 - R) ^ 2 := pow_pos (by linarith) 2
    have hw_nn : 0 ≤ (1 - t ^ 2) ^ p := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) p
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hw_nn)
      (Real.rpow_nonneg (hd_pos.le.trans (hden_lb s hs t ht)) q))]
    exact (div_le_div₀ (mul_nonneg zero_le_two hw_nn)
      (mul_le_mul_of_nonneg_right (hnum_ub s hs t ht) hw_nn) (Real.rpow_pos_of_pos hd_pos q)
      (Real.rpow_le_rpow hd_pos.le (hden_lb s hs t ht) hq)).trans_eq (by dsimp [cR]; ring)
private theorem continuousOn_liuGradientFactor_ball {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (liuGradientFactor n) (ball 0 1) := by
  intro x hx; have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx; let R : ℝ := (‖x‖ + 1) / 2
  let G : ℝ → ℝ := fun s ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * (((n : ℝ) - 1) / (s + 1)) *
      ∫ t in Ioo (-1 : ℝ) 1,
        |t - ((n : ℝ) - 2) / (n : ℝ) * s| * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) /
          (1 - 2 * t * s + s ^ 2) ^ ((n : ℝ) / 2 - 1)
  have hG_cont : ContinuousOn G (Icc 0 R) :=
    (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs ↦ by linarith [hs.1]))
      |>.mul (continuousOn_liuIntegralAux hn (by dsimp [R]; linarith))
  have hlat : ContinuousOn (liuGradientFactor n) (ball 0 R) :=
    (hG_cont.comp continuous_norm.continuousOn fun y hy ↦
      ⟨norm_nonneg y, (mem_ball_zero_iff.mp hy).le⟩).congr fun y _ ↦ liuGradientFactor_def n y
  exact (hlat.continuousAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by dsimp [R]; linarith)))).continuousWithinAt

/-! ### Zonal coordinate law and one-dimensional involution identity (`α = 0`) -/

private theorem one_div_beta_one_half_eq {n : ℕ} (hn : 2 ≤ n) :
    1 / beta (1 / 2) (((n : ℝ) - 1) / 2) = ((n : ℝ) - 1) / (n : ℝ) *
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn; have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha_pos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := div_pos hn1_pos two_pos
  have hb_pos : (0 : ℝ) < (n : ℝ) / 2 := div_pos hn_pos two_pos
  have hK := harmonicSchwarzConst_eq_gamma (by omega : 1 ≤ n); rw [harmonicSchwarzConst_def] at hK
  rw [show volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      (2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) / 2 by ring,
    hK, show (n : ℝ) / 2 + 1 / 2 = ((n : ℝ) - 1) / 2 + 1 by ring,
    Real.Gamma_add_one hb_pos.ne', Real.Gamma_add_one ha_pos.ne', beta,
    show (1 / 2 : ℝ) + ((n : ℝ) - 1) / 2 = (n : ℝ) / 2 by ring,
    Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hg1 : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  have hg2 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
  have hpi : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hn_pos.ne', hn1_pos.ne']
private theorem integral_uniformSphereMeasure_coord_zero {n : ℕ} (hn : 2 ≤ n)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-1 : ℝ) 1)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h (u.1 ⟨0, by omega⟩)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ((n : ℝ) - 1) / (n : ℝ) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        ∫ t in Ioo (-1 : ℝ) 1, h t * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn; let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨_, hρ_meas, hρ_nn, hdens⟩ := centered_betaMeasure_density hn
  let a : ℝ := ((n : ℝ) - 1) / 2; let h_ext : ℝ → ℝ := fun t ↦ h (max (-1) (min 1 t))
  have hh_ext_cont : Continuous h_ext :=
    hh.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hlhs : (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h (u.1 i₀)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, h_ext (u.1 i₀)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      have hmem : u.1 i₀ ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le u.1 i₀).trans_eq (norm_eq_of_mem_sphere u)
      simp [h_ext, min_eq_right hmem.2, max_eq_right hmem.1])
  rw [hlhs, ← integral_map (by fun_prop) hh_ext_cont.aestronglyMeasurable,
    TauCeti.Probability.map_eval_uniformSphereMeasure i₀, Fintype.card_fin]
  change (∫ z, h_ext z ∂(betaMeasure a a).map (fun x ↦ -1 + 2 * x)) = _
  rw [hdens, TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn]
  have hind : (fun z : ℝ ↦ ((Ioo (-1 : ℝ) 1).indicator
      (fun w ↦ (1 - w ^ 2) ^ (a - 1) / beta (1 / 2) a) z) • h_ext z) =
      (Ioo (-1 : ℝ) 1).indicator fun t ↦
        (1 / beta (1 / 2) a) * (h t * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2)) := by
    funext t; by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · simp only [indicator_of_mem ht, smul_eq_mul, h_ext, min_eq_right ht.2.le,
        max_eq_right ht.1.le, show a - 1 = (n : ℝ) / 2 - 3 / 2 by dsimp [a]; ring]; ring
    · simp [ht]
  rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul, one_div_beta_one_half_eq hn]
private theorem zonal_rat_cancel {c R D R3 D1 D2 D3 A W : ℝ}
    (hR : R ≠ 0) (hD : D ≠ 0) (hR3 : R3 ≠ 0) (hD2 : D2 ≠ 0) (hD3 : D3 ≠ 0)
    (hDp : D ^ 2 * D * D3 = D1 * D2) :
    (R ^ 2 / D ^ 2) * ((c * R ^ 2 / D * A) / ((R ^ 2 * R ^ 2 * R * R3) / D1) *
      (R3 * W / D3)) = c / R * (A * W / D2) := by
  have hp : R ^ 2 * R ^ 2 * R * R3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 hR)) hR) hR3
  field_simp [hR, hD, hR3, hD2, hD3, hp]; linear_combination c * A * W * hDp.symm
private theorem radial_zonal_integral_eq_liuGradientFactor {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        dirKernelIntegrand n ‖x‖ (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      liuGradientFactor n x * (1 - ‖x‖)⁻¹ := by
  set r : ℝ := ‖x‖; have hr0 : 0 < r := norm_pos_iff.mpr hx0
  have hr_sub : 0 < 1 - r := by linarith
  have hr_add : 0 < 1 + r := by linarith
  have hr_sq : 0 < 1 - r ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let h : ℝ → ℝ := fun s ↦
    |-2 * r * (1 - 2 * r * s + r ^ 2) + (n : ℝ) * (1 - r ^ 2) * (s - r)| /
      (1 - 2 * r * s + r ^ 2) ^ ((n : ℝ) / 2 + 1)
  simp_rw [show ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      dirKernelIntegrand n r (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) 0 =
        h (u.1 ⟨0, by omega⟩) from fun _ ↦ by simp [dirKernelIntegrand, h]]
  have hh_cont : ContinuousOn h (Icc (-1 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
      Or.inl (poissonQuad_pos hr0.le hx1 hs.2).ne') fun s hs ↦
      (Real.rpow_pos_of_pos (poissonQuad_pos hr0.le hx1 hs.2) _).ne'
  rw [integral_uniformSphereMeasure_coord_zero hn hh_cont]
  let φ : ℝ → ℝ := fun t ↦ (2 * r - (1 + r ^ 2) * t) / (1 - 2 * r * t + r ^ 2)
  have hφ_maps : MapsTo φ (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) := fun t ht ↦ by
    have hDt : 0 < 1 - 2 * r * t + r ^ 2 := poissonQuad_pos hr0.le hx1 ht.2.le
    exact ⟨(lt_div_iff₀ hDt).mpr (by nlinarith [ht.2, sq_pos_of_pos hr_add]),
      (div_lt_iff₀ hDt).mpr (by nlinarith [ht.1, sq_pos_of_pos hr_sub])⟩
  have hφ_den : ∀ t ∈ Ioo (-1 : ℝ) 1,
      1 - 2 * r * φ t + r ^ 2 = (1 - r ^ 2) ^ 2 / (1 - 2 * r * t + r ^ 2) := fun t ht ↦ by
    have hDt : 1 - 2 * r * t + r ^ 2 ≠ 0 := (poissonQuad_pos hr0.le hx1 ht.2.le).ne'
    dsimp [φ]; field_simp [hDt]; ring
  have hφ_inv : ∀ t ∈ Ioo (-1 : ℝ) 1, φ (φ t) = t := fun t ht ↦ by
    have hDt : 1 - 2 * r * t + r ^ 2 ≠ 0 := (poissonQuad_pos hr0.le hx1 ht.2.le).ne'
    have h1r : (1 - r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr_sq.ne'
    have hnum_φ : 2 * r - (1 + r ^ 2) * φ t = (1 - r ^ 2) ^ 2 * t / (1 - 2 * r * t + r ^ 2) := by
      dsimp [φ]; field_simp [hDt]; ring
    change (2 * r - (1 + r ^ 2) * φ t) / (1 - 2 * r * φ t + r ^ 2) = t; rw [hnum_φ, hφ_den t ht]
    set D := 1 - 2 * r * t + r ^ 2; set R := (1 - r ^ 2) ^ 2; field_simp [hDt, h1r]
  obtain ⟨hφ_inj, hφ_img⟩ := injOn_and_image_eq_of_inv hφ_maps hφ_maps hφ_inv hφ_inv
  have hφ_deriv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivWithinAt φ (-(1 - r ^ 2) ^ 2 / (1 - 2 * r * t + r ^ 2) ^ 2) (Ioo (-1) 1) t := by
    intro t ht
    have hDt : 1 - 2 * r * t + r ^ 2 ≠ 0 := (poissonQuad_pos hr0.le hx1 ht.2.le).ne'
    have hn_d : HasDerivAt (fun t : ℝ ↦ 2 * r - (1 + r ^ 2) * t) (-(1 + r ^ 2)) t :=
      (((hasDerivAt_id t).const_mul (1 + r ^ 2)).const_sub (2 * r)).congr_deriv (by ring)
    have hd_d : HasDerivAt (fun t : ℝ ↦ 1 - 2 * r * t + r ^ 2) (-2 * r) t :=
      ((((hasDerivAt_id t).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)).congr_deriv (by ring)
    exact (hn_d.div hd_d hDt).hasDerivWithinAt.congr_deriv (by field_simp [hDt]; ring)
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
    (fun s ↦ h s * (1 - s ^ 2) ^ ((n : ℝ) / 2 - 3 / 2))
  rw [hφ_img] at hjac
  have hpointwise : EqOn (fun t ↦
      |-(1 - r ^ 2) ^ 2 / (1 - 2 * r * t + r ^ 2) ^ 2| •
        (h (φ t) * (1 - φ t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2)))
      (fun t ↦ (n : ℝ) / (1 - r ^ 2) *
        (|t - ((n : ℝ) - 2) / (n : ℝ) * r| * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) /
          (1 - 2 * t * r + r ^ 2) ^ ((n : ℝ) / 2 - 1))) (Ioo (-1 : ℝ) 1) := by
    intro t ht
    have hDt : 0 < 1 - 2 * r * t + r ^ 2 := poissonQuad_pos hr0.le hx1 ht.2.le
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h_one_sub_sq : 1 - φ t ^ 2 =
        (1 - r ^ 2) ^ 2 * (1 - t ^ 2) / (1 - 2 * r * t + r ^ 2) ^ 2 := by
      dsimp [φ]; field_simp [hDt.ne']; ring
    have h_abs_num : |-2 * r * (1 - 2 * r * φ t + r ^ 2) + (n : ℝ) * (1 - r ^ 2) * (φ t - r)| =
        (n : ℝ) * (1 - r ^ 2) ^ 2 / (1 - 2 * r * t + r ^ 2) *
          |t - ((n : ℝ) - 2) / (n : ℝ) * r| := by
      rw [show -2 * r * (1 - 2 * r * φ t + r ^ 2) + (n : ℝ) * (1 - r ^ 2) * (φ t - r) =
          -((n : ℝ) * (1 - r ^ 2) ^ 2 / (1 - 2 * r * t + r ^ 2) *
            (t - ((n : ℝ) - 2) / (n : ℝ) * r)) by
        rw [hφ_den t ht]; dsimp [φ]; field_simp [hDt.ne', hn_pos.ne']; ring,
        abs_neg, abs_mul, abs_of_pos (by positivity)]
    have hr_rpow1 : ((1 - r ^ 2) ^ 2) ^ ((n : ℝ) / 2 + 1) =
        (1 - r ^ 2) ^ 2 * (1 - r ^ 2) ^ 2 * (1 - r ^ 2) * (1 - r ^ 2) ^ ((n : ℝ) - 3) := by
      conv_lhs =>
        rw [← Real.rpow_natCast (1 - r ^ 2) 2, ← Real.rpow_mul hr_sq.le, Nat.cast_ofNat,
          show (2 : ℝ) * ((n : ℝ) / 2 + 1) = Nat.cast 5 + ((n : ℝ) - 3) by push_cast; ring,
          Real.rpow_add hr_sq, Real.rpow_natCast]
      ring
    have hr_rpow2 : ((1 - r ^ 2) ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) = (1 - r ^ 2) ^ ((n : ℝ) - 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_sq.le, Nat.cast_ofNat]; congr 1; ring
    have hD_rpow2 : ((1 - 2 * r * t + r ^ 2) ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) =
        (1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) - 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hDt.le, Nat.cast_ofNat]; congr 1; ring
    have hD_prod : (1 - 2 * r * t + r ^ 2) ^ 2 * (1 - 2 * r * t + r ^ 2) *
          (1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) - 3) =
        (1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) / 2 + 1) *
          (1 - 2 * r * t + r ^ 2) ^ ((n : ℝ) / 2 - 1) := by
      rw [show (1 - 2 * r * t + r ^ 2) ^ 2 * (1 - 2 * r * t + r ^ 2) =
          (1 - 2 * r * t + r ^ 2) ^ (3 : ℕ) by ring,
        ← Real.rpow_natCast _ 3, ← Real.rpow_add hDt, ← Real.rpow_add hDt, Nat.cast_ofNat]
      congr 1; ring
    dsimp only [h]
    rw [smul_eq_mul, neg_div, abs_neg, abs_of_pos (by positivity), h_abs_num, hφ_den t ht,
      h_one_sub_sq, Real.div_rpow (sq_pos_of_pos hr_sq).le hDt.le,
      Real.div_rpow (mul_pos (sq_pos_of_pos hr_sq) h1t).le (sq_pos_of_pos hDt).le,
      Real.mul_rpow (sq_pos_of_pos hr_sq).le h1t.le,
      hr_rpow1, hr_rpow2, hD_rpow2, show 1 - 2 * t * r + r ^ 2 = 1 - 2 * r * t + r ^ 2 by ring]
    exact zonal_rat_cancel hr_sq.ne' hDt.ne' (Real.rpow_pos_of_pos hr_sq _).ne'
      (Real.rpow_pos_of_pos hDt _).ne' (Real.rpow_pos_of_pos hDt _).ne' hD_prod
  rw [hjac, setIntegral_congr_fun measurableSet_Ioo hpointwise, integral_const_mul,
    liuGradientFactor_def]
  set I := ∫ t in Ioo (-1 : ℝ) 1,
    |t - ((n : ℝ) - 2) / (n : ℝ) * ‖x‖| * (1 - t ^ 2) ^ ((n : ℝ) / 2 - 3 / 2) /
      (1 - 2 * t * ‖x‖ + ‖x‖ ^ 2) ^ ((n : ℝ) / 2 - 1)
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have h1r_fact : 1 - r ^ 2 = (r + 1) * (1 - r) := by ring
  dsimp only [r] at h1r_fact hr_add hr_sub ⊢; rw [h1r_fact]; set rp := ‖x‖ + 1; set rm := 1 - ‖x‖
  have hrp : rp ≠ 0 := by dsimp [rp]; linarith
  field_simp [hn_pos.ne', hrp, hr_sub.ne']

/-! ### Planar case `n = 2`: half-angle Möbius diffeomorphism -/

private theorem integral_uniformSphereMeasure_fin_two
    {h : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ} (hh : Continuous h) :
    ∫ u, h u ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, h (TauCeti.circleSphereHomeomorph θ) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map TauCeti.circleSphereHomeomorph.measurable.aemeasurable hh.aestronglyMeasurable,
    AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul]
private theorem halfAngle_rat_identities {r c s : ℝ} (hc : 0 < c) (hr : 0 < 1 - r)
    (hsc : c ^ 2 + s ^ 2 = 1) (hD : 1 - 2 * r * (2 * c ^ 2 - 1) + r ^ 2 ≠ 0) :
    let lam := (1 + r) / (1 - r)
    let u := lam * (s / c)
    2 * ((1 / (1 + u ^ 2)) * (lam * ((1 / c ^ 2) * (1 / 2)))) =
        (1 - r ^ 2) / (1 - 2 * r * (2 * c ^ 2 - 1) + r ^ 2) ∧
      2 * (1 + u ^ 2)⁻¹ - 1 =
        ((1 + r ^ 2) * (2 * c ^ 2 - 1) - 2 * r) / (1 - 2 * r * (2 * c ^ 2 - 1) + r ^ 2) ∧
      2 * (u / (1 + u ^ 2)) =
        (1 - r ^ 2) * (2 * s * c) / (1 - 2 * r * (2 * c ^ 2 - 1) + r ^ 2) := by
  intro lam u; have hc_ne : c ≠ 0 := hc.ne'; have hr_ne : 1 - r ≠ 0 := hr.ne'
  have hden_eq : 1 + u ^ 2 = (1 - 2 * r * (2 * c ^ 2 - 1) + r ^ 2) / ((1 - r) ^ 2 * c ^ 2) := by
    dsimp [u, lam]; field_simp [hc_ne, hr_ne]; linear_combination (1 + r) ^ 2 * hsc
  rw [hden_eq]; dsimp [u, lam]; refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hc_ne, hr_ne, hD]; ring)
private theorem uniformSphere_directional_le_radial_fin_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dirKernelIntegrand 2 r (u.1 0) (u.1 1) α
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dirKernelIntegrand 2 r (u.1 0) (u.1 1) 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have hr_sub : 0 < 1 - r := by linarith
  have hr_sq : 0 < 1 - r ^ 2 := by nlinarith
  have hcos2_all : ∀ θ : ℝ, Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := fun θ ↦ by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.cos_two_mul (θ / 2)
  have heval : ∀ β : ℝ,
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dirKernelIntegrand 2 r (u.1 0) (u.1 1) β
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
        (Real.pi * (1 - r ^ 2))⁻¹ * ∫ φ in (-Real.pi)..Real.pi, |Real.cos (φ - β)| := by
    intro β
    simp_rw [show ∀ c s : ℝ, dirKernelIntegrand 2 r c s β =
        |(-2 * r * (1 - 2 * r * c + r ^ 2) + 2 * (1 - r ^ 2) * (c - r)) * Real.cos β +
            2 * (1 - r ^ 2) * s * Real.sin β| / (1 - 2 * r * c + r ^ 2) ^ 2 from fun c s ↦ by
      dsimp only [dirKernelIntegrand]
      rw [Nat.cast_ofNat, show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.rpow_two]]
    have hc0 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hc1 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1 1) :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        |(-2 * r * (1 - 2 * r * u.1 0 + r ^ 2) + 2 * (1 - r ^ 2) * (u.1 0 - r)) * Real.cos β +
            2 * (1 - r ^ 2) * u.1 1 * Real.sin β| / (1 - 2 * r * u.1 0 + r ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun u ↦ pow_ne_zero 2
        (poissonQuad_pos hr0.le hr1 ((le_abs_self _).trans <| by
          simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le u.1 0).trans_eq (norm_eq_of_mem_sphere u))).ne'
    rw [integral_uniformSphereMeasure_fin_two hcont,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      integral_Ioc_eq_integral_Ioo]
    let lam : ℝ := (1 + r) / (1 - r); have hlam : 0 < lam := div_pos (by linarith) hr_sub
    let τ : ℝ → ℝ := fun θ ↦ 2 * Real.arctan (lam * Real.tan (θ / 2))
    let τ_inv : ℝ → ℝ := fun φ ↦ 2 * Real.arctan (lam⁻¹ * Real.tan (φ / 2))
    obtain ⟨hτ_inj, hτ_img⟩ :=
      injOn_and_image_eq_of_inv (s := Ioo (-Real.pi) Real.pi) (f := τ) (g := τ_inv)
        (fun θ _ ↦ ⟨by linarith [Real.neg_pi_div_two_lt_arctan (lam * Real.tan (θ / 2))],
          by linarith [Real.arctan_lt_pi_div_two (lam * Real.tan (θ / 2))]⟩)
        (fun φ _ ↦ ⟨by linarith [Real.neg_pi_div_two_lt_arctan (lam⁻¹ * Real.tan (φ / 2))],
          by linarith [Real.arctan_lt_pi_div_two (lam⁻¹ * Real.tan (φ / 2))]⟩)
        (fun θ hθ ↦ by
          dsimp [τ, τ_inv]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan,
            inv_mul_cancel_left₀ hlam.ne',
            Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])]; ring)
        (fun φ hφ ↦ by
          dsimp [τ, τ_inv]; rw [mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan,
            mul_inv_cancel_left₀ hlam.ne',
            Real.arctan_tan (by linarith [hφ.1]) (by linarith [hφ.2])]; ring)
    have hτ_deriv : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        HasDerivWithinAt τ ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2))
          (Ioo (-Real.pi) Real.pi) θ := by
      intro θ hθ
      have hc2_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have htan_d : HasDerivAt (fun x : ℝ ↦ Real.tan (x / 2))
          ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
        exact (Real.hasDerivAt_tan hc2_pos.ne').comp θ ((hasDerivAt_id θ).div_const 2)
      have hfull_d : HasDerivAt τ
          (2 * ((1 / (1 + (lam * Real.tan (θ / 2)) ^ 2)) *
            (lam * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2))))) θ := by
        simpa [τ] using ((htan_d.const_mul lam).arctan).const_mul 2
      have hDθ : 1 - 2 * r * (2 * Real.cos (θ / 2) ^ 2 - 1) + r ^ 2 ≠ 0 := by
        rw [← hcos2_all θ]; exact (poissonQuad_pos hr0.le hr1 (Real.cos_le_one θ)).ne'
      refine hfull_d.hasDerivWithinAt.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, hcos2_all θ]
      exact (halfAngle_rat_identities hc2_pos hr_sub (Real.cos_sq_add_sin_sq (θ / 2)) hDθ).1
    have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hτ_deriv hτ_inj
      (fun φ ↦ (2 / (1 - r ^ 2)) * |Real.cos (φ - β)|)
    rw [hτ_img] at hjac
    have hpt : EqOn
        (fun θ : ℝ ↦ |(-2 * r * (1 - 2 * r * (TauCeti.circleSphereHomeomorph θ).1 0 + r ^ 2) +
            2 * (1 - r ^ 2) * ((TauCeti.circleSphereHomeomorph θ).1 0 - r)) * Real.cos β +
            2 * (1 - r ^ 2) * (TauCeti.circleSphereHomeomorph θ).1 1 * Real.sin β| /
          (1 - 2 * r * (TauCeti.circleSphereHomeomorph θ).1 0 + r ^ 2) ^ 2)
        (fun θ : ℝ ↦ |(1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)| •
          ((2 / (1 - r ^ 2)) * |Real.cos (τ θ - β)|)) (Ioo (-Real.pi) Real.pi) := by
      intro θ hθ; dsimp only
      rw [show (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))).1 0 = Real.cos θ by
          simp [TauCeti.circleSphereHomeomorph_coe],
        show (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))).1 1 = Real.sin θ by
          simp [TauCeti.circleSphereHomeomorph_coe]]
      have hc2_pos : 0 < Real.cos (θ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hDθ : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 :=
        poissonQuad_pos hr0.le hr1 (Real.cos_le_one θ)
      have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring]; exact Real.sin_two_mul (θ / 2)
      obtain ⟨_, hcos_id, hsin_id⟩ := halfAngle_rat_identities hc2_pos hr_sub
        (Real.cos_sq_add_sin_sq (θ / 2)) (by rw [← hcos2_all θ]; exact hDθ.ne')
      set u : ℝ := lam * Real.tan (θ / 2); have hu_pos : 0 < 1 + u ^ 2 := by positivity
      have hcos_τ : Real.cos (τ θ) =
          ((1 + r ^ 2) * Real.cos θ - 2 * r) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
        dsimp [τ]; rw [Real.cos_two_mul, Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt hu_pos.le]
        dsimp [u, lam]; rw [Real.tan_eq_sin_div_cos, hcos2_all θ]; exact hcos_id
      have hsin_τ : Real.sin (τ θ) =
          (1 - r ^ 2) * Real.sin θ / (1 - 2 * r * Real.cos θ + r ^ 2) := by
        dsimp [τ]; rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc,
          mul_one_div, div_div, Real.mul_self_sqrt hu_pos.le]
        dsimp [u, lam]; rw [Real.tan_eq_sin_div_cos, hcos2_all θ, hsin2]; exact hsin_id
      rw [smul_eq_mul, abs_of_pos (div_pos hr_sq hDθ), show Real.cos (τ θ - β) =
          ((-2 * r * (1 - 2 * r * Real.cos θ + r ^ 2) + 2 * (1 - r ^ 2) * (Real.cos θ - r)) *
              Real.cos β + 2 * (1 - r ^ 2) * Real.sin θ * Real.sin β) /
            (2 * (1 - 2 * r * Real.cos θ + r ^ 2)) by
        rw [Real.cos_sub, hcos_τ, hsin_τ]; field_simp [hDθ.ne']; ring,
        abs_div, abs_of_pos (mul_pos two_pos hDθ)]
      set Num := |(-2 * r * (1 - 2 * r * Real.cos θ + r ^ 2) +
        2 * (1 - r ^ 2) * (Real.cos θ - r)) * Real.cos β +
        2 * (1 - r ^ 2) * Real.sin θ * Real.sin β|
      set Den := 1 - 2 * r * Real.cos θ + r ^ 2
      have hDen : Den ≠ 0 := hDθ.ne'; field_simp [hr_sq.ne', hDen]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, ← hjac, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    set J := ∫ φ in (-Real.pi)..Real.pi, |Real.cos (φ - β)|
    field_simp [Real.pi_ne_zero, hr_sq.ne']
  rw [heval α, heval 0]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hr_sq.le))
  simpa using integral_abs_mul_add_cos_le (B := 0) (A := 1) (c := 0) (α := α) (by norm_num)

/-! ### Higher-dimensional case `n ≥ 3`: 2D disk projection and complex Möbius substitution -/

private def planeRotFun {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  WithLp.toLp 2 fun i : Fin n ↦ if i = i₀ then Real.cos θ * x i₀ - Real.sin θ * x i₁
    else if i = i₁ then Real.sin θ * x i₀ + Real.cos θ * x i₁ else x i
@[simp]
private theorem planeRotFun_apply_zero {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : planeRotFun hn θ x ⟨0, by omega⟩ =
      Real.cos θ * x ⟨0, by omega⟩ - Real.sin θ * x ⟨1, by omega⟩ := by simp [planeRotFun]
@[simp]
private theorem planeRotFun_apply_one {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : planeRotFun hn θ x ⟨1, by omega⟩ =
      Real.sin θ * x ⟨0, by omega⟩ + Real.cos θ * x ⟨1, by omega⟩ := by
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp [planeRotFun, h10]
private theorem planeRotFun_apply_other {n : ℕ} (hn : 2 ≤ n) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi0 : i ≠ ⟨0, by omega⟩)
    (hi1 : i ≠ ⟨1, by omega⟩) : planeRotFun hn θ x i = x i := by simp [planeRotFun, hi0, hi1]
private theorem planeRotFun_inv {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planeRotFun hn (-θ) (planeRotFun hn θ x) = x := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hsc := Real.cos_sq_add_sin_sq θ; ext i
  by_cases hi0 : i = i₀
  · subst hi0
    simp only [planeRotFun_apply_zero, planeRotFun_apply_one, Real.cos_neg, Real.sin_neg, i₀]
    linear_combination x ⟨0, by omega⟩ * hsc
  · by_cases hi1 : i = i₁
    · subst hi1
      simp only [planeRotFun_apply_one, planeRotFun_apply_zero, Real.cos_neg, Real.sin_neg, i₁]
      linear_combination x ⟨1, by omega⟩ * hsc
    · rw [planeRotFun_apply_other hn (-θ) _ hi0 hi1, planeRotFun_apply_other hn θ x hi0 hi1]
private def planeRotEquiv {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := planeRotFun hn θ
  invFun := planeRotFun hn (-θ)
  map_add' x y := by
    ext i; simp only [planeRotFun, WithLp.ofLp_toLp, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext i; simp only [planeRotFun, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv x := planeRotFun_inv hn θ x
  right_inv x := by simpa only [neg_neg] using planeRotFun_inv hn (-θ) x
  norm_map' x := by
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
    let s : Finset (Fin n) := {i₀, i₁}; change ‖planeRotFun hn θ x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sdiff (Finset.subset_univ s),
      ← Finset.sum_sdiff (Finset.subset_univ s)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [planeRotFun_apply_other hn θ x
        (fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simp [s, h, i₀]))
        (fun h ↦ (Finset.mem_sdiff.mp hi).2 (by simp [s, h, i₁]))]
    · rw [Finset.sum_pair (f := fun i : Fin n ↦ (planeRotFun hn θ x i) ^ 2) h01,
        Finset.sum_pair (f := fun i : Fin n ↦ (x i) ^ 2) h01]
      simp only [i₀, i₁, planeRotFun_apply_zero, planeRotFun_apply_one]
      linear_combination (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) * Real.cos_sq_add_sin_sq θ
private theorem intervalIntegral_circleMap_mul_eq (f : ℂ → ℝ) (w : ℂ) :
    ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ * w) =
      ∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 ‖w‖ θ) := by
  let k : ℝ → ℝ := fun t ↦ f (circleMap 0 ‖w‖ t)
  have hper : Function.Periodic k (2 * Real.pi) := fun t ↦ by simp [k, periodic_circleMap 0 ‖w‖ t]
  have harg : ∀ θ : ℝ, circleMap 0 1 θ * w = circleMap 0 ‖w‖ (θ + w.arg) := fun θ ↦ by
    calc
      circleMap 0 1 θ * w = Complex.exp ((θ : ℂ) * Complex.I) *
          ((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]; simp [circleMap]
      _ = (‖w‖ : ℂ) * Complex.exp (((θ + w.arg : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_left_comm, ← Complex.exp_add, Complex.ofReal_add, add_mul]
      _ = circleMap 0 ‖w‖ (θ + w.arg) := by simp [circleMap]
  change (∫ θ in (-Real.pi)..Real.pi, f (circleMap 0 1 θ * w)) = ∫ θ in (-Real.pi)..Real.pi, k θ
  simp_rw [harg]
  change (∫ θ in (-Real.pi)..Real.pi, k (θ + w.arg)) = ∫ θ in (-Real.pi)..Real.pi, k θ
  rw [intervalIntegral.integral_comp_add_right k w.arg]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi + w.arg) (-Real.pi)
  rwa [show -Real.pi + w.arg + 2 * Real.pi = Real.pi + w.arg by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
private theorem integrableOn_Ioo_rpow_mul_continuousOn {n : ℕ} (hn : 3 ≤ n)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc 0 1)) :
    IntegrableOn (fun ρ : ℝ ↦ (1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) * S ρ) (Ioo (0 : ℝ) 1) := by
  obtain ⟨CS, hCS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  have hbase := ((integrableOn_one_sub_sq_rpow_ball (n := n - 1) (by omega)).mono_set
    (Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 0) le_rfl)).const_mul CS
  have hexp : ((n - 1 : ℕ) : ℝ) / 2 - 3 / 2 = ((n : ℝ) - 4) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hmaj : IntegrableOn (fun ρ : ℝ ↦ CS * (1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2)) (Ioo (0 : ℝ) 1) :=
    hbase.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ by dsimp only; rw [hexp])
  have hm1 : Measurable (fun ρ : ℝ ↦ (1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2)) := by fun_prop
  refine hmaj.mono' (hm1.aestronglyMeasurable.mul
    ((hS.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_)
  have hw_nn : 0 ≤ (1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) :=
    Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm CS]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using hCS ρ (Ioo_subset_Icc_self hρ)) hw_nn
private theorem integral_ball_one_sub_norm_sq_rpow_mul_eq_polar {n : ℕ} (hn : 3 ≤ n)
    {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ (closedBall 0 1)) :
    ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * ψ w =
      ∫ ρ in Ioo (0 : ℝ) 1, ρ * ((1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) *
        ∫ θ in (-Real.pi)..Real.pi, ψ (circleMap 0 ρ θ)) := by
  set p : ℝ := ((n : ℝ) - 4) / 2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hψ
  have hrad : IntegrableOn (fun ρ : ℝ ↦ ρ * (1 - ρ ^ 2) ^ p) (Ioo (0 : ℝ) 1) :=
    (integrableOn_Ioo_rpow_mul_continuousOn hn continuousOn_id).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ mul_comm _ _)
  have hball := (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure ℂ))
    (f := fun ρ : ℝ ↦ (1 - ρ ^ 2) ^ p) (c := (0 : ℂ)) (r := 1)).mpr
  rw [Complex.finrank_real_complex] at hball; norm_num [smul_eq_mul] at hball
  have hm_w : Measurable (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ p) := by fun_prop
  have hint : IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ p * ψ w) (ball (0 : ℂ) 1) := by
    refine ((hball hrad).const_mul C).mono' (hm_w.aestronglyMeasurable.mul
      ((hψ.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball))
      (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_)
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hrp_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ p := Real.rpow_nonneg (by nlinarith [norm_nonneg w]) p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp_nn, mul_comm C]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using hC w (ball_subset_closedBall hw)) hrp_nn
  let F : ℂ → ℝ := (ball (0 : ℂ) 1).indicator fun w ↦ (1 - ‖w‖ ^ 2) ^ p * ψ w
  rw [← integral_indicator measurableSet_ball,
    (hint.integrable_indicator measurableSet_ball).integral_eq_integral_circleMap 0]
  have hslice : ∀ ρ ∈ Ioi (0 : ℝ), ρ • (∫ θ in (-Real.pi)..Real.pi, F (circleMap 0 ρ θ)) =
        (Iio (1 : ℝ)).indicator (fun ρ ↦ ρ * ((1 - ρ ^ 2) ^ p *
          ∫ θ in (-Real.pi)..Real.pi, ψ (circleMap 0 ρ θ))) ρ := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hρ; by_cases hρ1 : ρ < 1
    · rw [indicator_of_mem (mem_Iio.mpr hρ1), smul_eq_mul]
      have hcongr : ∀ θ : ℝ, F (circleMap 0 ρ θ) = (1 - ρ ^ 2) ^ p * ψ (circleMap 0 ρ θ) := by
        intro θ; have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ1
        simp [F, indicator_of_mem hmem, norm_circleMap_zero, abs_of_pos hρ_pos]
      simp_rw [hcongr, intervalIntegral.integral_const_mul]
    · rw [indicator_of_notMem (by simpa using hρ1), smul_eq_mul]
      have hcongr : ∀ θ : ℝ, F (circleMap 0 ρ θ) = 0 := fun θ ↦ by
        have hnot : circleMap 0 ρ θ ∉ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ1
        simp [F, indicator_of_notMem hnot]
      simp [hcongr]
  rw [setIntegral_congr_fun measurableSet_Ioi hslice, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]
private theorem sphere_proj_two_avg_circleMap {n : ℕ} (hn2 : 2 ≤ n)
    {ψ_ext : ℂ → ℝ} (hψ_cont : Continuous ψ_ext) {C : ℝ} (hψ_bdd : ∀ z, |ψ_ext z| ≤ C) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ψ_ext ⟨u.1 ⟨0, by omega⟩, u.1 ⟨1, by omega⟩⟩
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (2 * Real.pi)⁻¹ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ θ in (-Real.pi)..Real.pi,
          ψ_ext (circleMap 0 ‖(⟨u.1 ⟨0, by omega⟩, u.1 ⟨1, by omega⟩⟩ : ℂ)‖ θ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let π₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ := fun u ↦ ⟨u.1 i₀, u.1 i₁⟩
  have hπ₂_cont : Continuous π₂ := by
    rw [show π₂ = fun u ↦ (u.1 i₀ : ℂ) + (u.1 i₁ : ℂ) * Complex.I from funext fun _ ↦ by
      apply Complex.ext <;> simp [π₂]]
    have hc0 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u.1 i₀) :=
      (PiLp.continuous_apply 2 _ i₀).comp continuous_subtype_val
    have hc1 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u.1 i₁) :=
      (PiLp.continuous_apply 2 _ i₁).comp continuous_subtype_val
    fun_prop
  have hrot : ∀ θ : ℝ, (∫ u, ψ_ext (π₂ u) ∂μ) = ∫ u, ψ_ext (circleMap 0 1 θ * π₂ u) ∂μ := by
    intro θ
    let gθ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subtype.map (planeRotEquiv hn2 θ) fun x hx ↦ by simpa using hx
    have hgθ_meas : Measurable gθ := (planeRotEquiv hn2 θ).continuous.measurable.subtype_map _
    have hcomp_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        π₂ (gθ u) = circleMap 0 1 θ * π₂ u := fun u ↦ by
      rw [show circleMap 0 1 θ = ⟨Real.cos θ, Real.sin θ⟩ by
        apply Complex.ext <;>
          simp [circleMap, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
      apply Complex.ext
      · simp only [π₂, gθ, Subtype.map_coe, i₀, i₁, Complex.mul_re]
        exact planeRotFun_apply_zero hn2 θ u.1
      · simp only [π₂, gθ, Subtype.map_coe, i₀, i₁, Complex.mul_im]
        exact (planeRotFun_apply_one hn2 θ u.1).trans (by ring)
    calc
      (∫ u, ψ_ext (π₂ u) ∂μ) = ∫ u, (ψ_ext ∘ π₂) u ∂(μ.map gθ) := by
        rw [(planeRotEquiv hn2 θ).map_uniformSphereMeasure]; rfl
      _ = ∫ u, ψ_ext (circleMap 0 1 θ * π₂ u) ∂μ := by
        rw [integral_map hgθ_meas.aemeasurable (hψ_cont.comp hπ₂_cont).aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun u ↦ congrArg ψ_ext (hcomp_eq u))
  have hconst : ∫ θ in (-Real.pi)..Real.pi, (∫ u, ψ_ext (π₂ u) ∂μ) =
      (2 * Real.pi) * (∫ u, ψ_ext (π₂ u) ∂μ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcongr_θ : (∫ θ in (-Real.pi)..Real.pi, ∫ u, ψ_ext (π₂ u) ∂μ) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ u, ψ_ext (circleMap 0 1 θ * π₂ u) ∂μ :=
    intervalIntegral.integral_congr fun θ _ ↦ hrot θ
  have hlhs : (∫ u, ψ_ext (π₂ u) ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ∫ u, ψ_ext (circleMap 0 1 θ * π₂ u) ∂μ := by
    rw [← hcongr_θ, hconst]; set I0 := ∫ u, ψ_ext (π₂ u) ∂μ; field_simp [Real.pi_ne_zero]
  rw [hlhs]; congr 1
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  let ν : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have _ : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hjoint_cont : Continuous (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ψ_ext (circleMap 0 1 p.1 * π₂ p.2)) :=
    hψ_cont.comp (Continuous.mul (by simp only [circleMap]; fun_prop)
      (hπ₂_cont.comp continuous_snd))
  have hjoint_int : Integrable (Function.uncurry fun (θ : ℝ) u ↦
      ψ_ext (circleMap 0 1 θ * π₂ u)) (ν.prod μ) :=
    Integrable.of_bound hjoint_cont.aestronglyMeasurable C (ae_of_all _ fun _ ↦ by
      dsimp only [Function.uncurry]; rw [Real.norm_eq_abs]; exact hψ_bdd _)
  change (∫ θ, (∫ u, ψ_ext (circleMap 0 1 θ * π₂ u) ∂μ) ∂ν) = _
  rw [MeasureTheory.integral_integral_swap hjoint_int]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [ν]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  exact intervalIntegral_circleMap_mul_eq ψ_ext (π₂ u)
private theorem integral_uniformSphereMeasure_proj_two {n : ℕ} (hn : 3 ≤ n)
    {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ (closedBall 0 1)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ψ ⟨u.1 ⟨0, by omega⟩, u.1 ⟨1, by omega⟩⟩
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (Real.pi * beta 1 (((n : ℝ) - 2) / 2))⁻¹ *
        ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * ψ w := by
  have hn2 : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let π₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℂ := fun u ↦ ⟨u.1 i₀, u.1 i₁⟩
  have hπ₂_norm_sq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖π₂ u‖ ^ 2 = (u.1 i₀) ^ 2 + (u.1 i₁) ^ 2 := fun _ ↦ by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hπ₂_le : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖π₂ u‖ ≤ 1 := fun u ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, hπ₂_norm_sq u]
    calc
      (u.1 i₀) ^ 2 + (u.1 i₁) ^ 2 = ∑ i ∈ ({i₀, i₁} : Finset (Fin n)), (u.1 i) ^ 2 :=
        (Finset.sum_pair (f := fun i : Fin n ↦ (u.1 i) ^ 2) h01).symm
      _ ≤ ∑ i : Fin n, (u.1 i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u.1 i)
      _ = 1 := by rw [← EuclideanSpace.real_norm_sq_eq u.1, norm_eq_of_mem_sphere u, one_pow]
  let clamp : ℂ → ℂ := fun z ↦ ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hclamp_cont : Continuous clamp :=
    (Continuous.inv₀ (continuous_const.max continuous_norm) fun z ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne').smul continuous_id
  have hclamp_mem : ∀ z : ℂ, clamp z ∈ closedBall (0 : ℂ) 1 := fun z ↦ by
    rw [mem_closedBall_zero_iff]
    have hm : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left 1 ‖z‖)
    change ‖((max 1 ‖z‖)⁻¹ : ℝ) • z‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_one₀ hm]
    exact le_max_right 1 ‖z‖
  have hclamp_eq : ∀ z : ℂ, ‖z‖ ≤ 1 → clamp z = z := fun z hz ↦ by simp [clamp, max_eq_left hz]
  let ψ_ext : ℂ → ℝ := ψ ∘ clamp
  have hψ_ext_cont : Continuous ψ_ext := hψ.comp_continuous hclamp_cont hclamp_mem
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hψ
  have hψ_ext_bdd : ∀ z : ℂ, |ψ_ext z| ≤ C := fun z ↦ by
    simpa [ψ_ext, Real.norm_eq_abs] using hC (clamp z) (hclamp_mem z)
  have hlhs_ext : (∫ u, ψ (π₂ u) ∂μ) = ∫ u, ψ_ext (π₂ u) ∂μ :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only [ψ_ext, Function.comp_apply]; rw [hclamp_eq _ (hπ₂_le u)])
  let Ψ : ℝ → ℝ := fun t ↦ ∫ θ in (-Real.pi)..Real.pi, ψ_ext (circleMap 0 (Real.sqrt t) θ)
  have huc : Continuous (Function.uncurry fun (t : ℝ) (θ : ℝ) ↦
      ψ_ext (circleMap 0 (Real.sqrt t) θ)) := by
    have hcm : Continuous fun p : ℝ × ℝ ↦ circleMap 0 (Real.sqrt p.1) p.2 := by
      simp only [circleMap]; fun_prop
    exact hψ_ext_cont.comp hcm
  have hΨ_cont : Continuous Ψ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ ↦ ψ_ext (circleMap 0 (Real.sqrt t) θ)) huc (-Real.pi) Real.pi
  have hΨ_u : (∫ u, (∫ θ in (-Real.pi)..Real.pi, ψ_ext (circleMap 0 ‖π₂ u‖ θ)) ∂μ) =
      ∫ u, Ψ ((u.1 i₀) ^ 2 + (u.1 i₁) ^ 2) ∂μ :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp [Ψ]; rw [← hπ₂_norm_sq u, Real.sqrt_sq (norm_nonneg _)])
  rw [hlhs_ext, sphere_proj_two_avg_circleMap hn2 hψ_ext_cont hψ_ext_bdd, hΨ_u]
  let s : Finset (Fin n) := {i₀, i₁}
  have hs_card : s.card = 2 := Finset.card_pair h01
  have hsc_card : sᶜ.card = n - 2 := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hsc_pos : 0 < sᶜ.card := by omega
  have hlaw := TauCeti.Probability.map_sum_sq_uniformSphereMeasure (ι := Fin n)
    (Finset.insert_nonempty i₀ {i₁}) (Finset.card_pos.mp hsc_pos)
  rw [hs_card, hsc_card, show (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ∑ i ∈ s, (u.1 i) ^ 2) = fun u ↦ (u.1 i₀) ^ 2 + (u.1 i₁) ^ 2 from
        funext fun u ↦ Finset.sum_pair (f := fun i : Fin n ↦ (u.1 i) ^ 2) h01,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num,
    show ((n - 2 : ℕ) : ℝ) / 2 = ((n : ℝ) - 2) / 2 by rw [Nat.cast_sub hn2, Nat.cast_ofNat]] at hlaw
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn
  have hb_pos : 0 < ((n : ℝ) - 2) / 2 := by linarith
  have hmap_int := integral_map (μ := μ)
    (φ := fun v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (v.1 i₀) ^ 2 + (v.1 i₁) ^ 2)
    (by fun_prop) (f := Ψ) hΨ_cont.aestronglyMeasurable
  dsimp only [μ] at hmap_int ⊢; rw [hlaw] at hmap_int
  rw [← hmap_int, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul one_pos hb_pos]
  let sq_map : ℝ → ℝ := fun ρ ↦ ρ ^ 2
  have hsq_img : sq_map '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext t; simp only [sq_map, mem_image, mem_Ioo]
    exact ⟨fun ⟨ρ, ⟨h0, h1⟩, hρ⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨ht0, ht1⟩ ↦
      ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0,
        (Real.sqrt_lt_sqrt ht0.le ht1).trans_eq Real.sqrt_one⟩, Real.sq_sqrt ht0.le⟩⟩
  have hsq_deriv : ∀ ρ ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt sq_map (2 * ρ) (Ioo 0 1) ρ :=
    fun ρ _ ↦ by simpa [sq_map] using (hasDerivAt_pow 2 ρ).hasDerivWithinAt
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hsq_deriv
    (fun a ha b hb hab ↦ (sq_eq_sq₀ ha.1.le hb.1.le).mp hab)
    (fun t ↦ (t ^ ((1 : ℝ) - 1) * (1 - t) ^ (((n : ℝ) - 2) / 2 - 1)) • Ψ t)
  rw [hsq_img] at hjac
  have hsq_pt : EqOn
      (fun ρ : ℝ ↦ |2 * ρ| •
        (((sq_map ρ) ^ ((1 : ℝ) - 1) * (1 - sq_map ρ) ^ (((n : ℝ) - 2) / 2 - 1)) •
          Ψ (sq_map ρ)))
      (fun ρ : ℝ ↦ 2 * (ρ * ((1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) *
        ∫ θ in (-Real.pi)..Real.pi, ψ (circleMap 0 ρ θ)))) (Ioo (0 : ℝ) 1) := by
    intro ρ hρ; dsimp only [sq_map, Ψ]
    have hψ_eq : ∀ θ : ℝ, ψ_ext (circleMap 0 ρ θ) = ψ (circleMap 0 ρ θ) := fun θ ↦ by
      have hn_cm : ‖circleMap 0 ρ θ‖ ≤ 1 := by
        rw [norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2.le
      dsimp only [ψ_ext, Function.comp_apply]; rw [hclamp_eq _ hn_cm]
    rw [sub_self, Real.rpow_zero, one_mul, show ((n : ℝ) - 2) / 2 - 1 = ((n : ℝ) - 4) / 2 by ring,
      Real.sqrt_sq hρ.1.le, abs_of_pos (by linarith [hρ.1] : 0 < 2 * ρ), smul_eq_mul, smul_eq_mul]
    simp_rw [hψ_eq]; ring
  rw [hjac, setIntegral_congr_fun measurableSet_Ioo hsq_pt, integral_const_mul, smul_eq_mul,
    ← integral_ball_one_sub_norm_sq_rpow_mul_eq_polar hn hψ]
  set J := ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * ψ w
  have hb_ne : beta 1 (((n : ℝ) - 2) / 2) ≠ 0 := (beta_pos one_pos hb_pos).ne'
  field_simp [Real.pi_ne_zero, hb_ne]
private theorem complex_moebius_identities {r : ℝ} (w : ℂ) (hden : 1 - (r : ℂ) * w ≠ 0) :
    let g := ((r : ℂ) - w) / (1 - (r : ℂ) * w)
    ‖1 - (r : ℂ) * w‖ ^ 2 - ‖(r : ℂ) - w‖ ^ 2 = (1 - r ^ 2) * (1 - ‖w‖ ^ 2) ∧
      1 - ‖g‖ ^ 2 = (1 - r ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (r : ℂ) * w‖ ^ 2 ∧
      1 - 2 * r * g.re + r ^ 2 = (1 - r ^ 2) * (1 - r ^ 2 * ‖w‖ ^ 2) / ‖1 - (r : ℂ) * w‖ ^ 2 ∧
      g.re - r = -(1 - r ^ 2) * (w.re - r * ‖w‖ ^ 2) / ‖1 - (r : ℂ) * w‖ ^ 2 ∧
      g.im = -(1 - r ^ 2) * w.im / ‖1 - (r : ℂ) * w‖ ^ 2 := by
  intro g; have hdp : 0 < ‖1 - (r : ℂ) * w‖ := norm_pos_iff.mpr hden
  have hQ : ‖1 - (r : ℂ) * w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hdp.ne'
  have hnsq_exp : ‖1 - (r : ℂ) * w‖ ^ 2 = 1 - 2 * r * w.re + r ^ 2 * ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]; ring
  have hdef : ‖1 - (r : ℂ) * w‖ ^ 2 - ‖(r : ℂ) - w‖ ^ 2 = (1 - r ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [hnsq_exp]; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hgw_mul : g * ((‖1 - (r : ℂ) * w‖ ^ 2 : ℝ) : ℂ) =
      ((r : ℂ) - w) * (starRingEnd ℂ) (1 - (r : ℂ) * w) := by
    have hnsq : ((‖1 - (r : ℂ) * w‖ ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ) (1 - (r : ℂ) * w) * (1 - (r : ℂ) * w) := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul']
    dsimp [g]; rw [div_mul_eq_mul_div, div_eq_iff hden, hnsq, mul_assoc]
  have hre : g.re = (r * (1 + ‖w‖ ^ 2) - (1 + r ^ 2) * w.re) / ‖1 - (r : ℂ) * w‖ ^ 2 := by
    have hr1 := congrArg Complex.re hgw_mul
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr1
    rw [eq_div_iff hQ, hr1, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; ring
  have him : g.im = -(1 - r ^ 2) * w.im / ‖1 - (r : ℂ) * w‖ ^ 2 := by
    have hi1 := congrArg Complex.im hgw_mul
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hi1
    rw [eq_div_iff hQ, hi1]
    simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; ring
  refine ⟨hdef, ?_, ?_, ?_, him⟩
  · dsimp [g]; rw [norm_div, div_pow, eq_div_iff hQ]; field_simp [hdp.ne']; linarith
  · rw [hre]; set Q := ‖1 - (r : ℂ) * w‖ ^ 2; field_simp [hQ]
    linear_combination (1 + r ^ 2) * hnsq_exp
  · rw [hre]; set Q := ‖1 - (r : ℂ) * w‖ ^ 2; field_simp [hQ]
    linear_combination -r * hnsq_exp
private theorem complex_moebius_disk_polar_eq {n : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (β : ℝ) :
    ∫ u in ball (0 : ℂ) 1,
        (1 - ‖u‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * dirKernelIntegrand n r u.re u.im β =
      ∫ ρ in Ioo (0 : ℝ) 1,
        ρ * ((1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) / (1 - r ^ 2 * ρ ^ 2) ^ ((n : ℝ) / 2 + 1) *
          ∫ θ in (-Real.pi)..Real.pi,
            |Real.cos β * (-2 * r * (1 - r ^ 2 * ρ ^ 2) + (n : ℝ) * r * (1 - r ^ 2) * ρ ^ 2) +
              (-(n : ℝ) * (1 - r ^ 2) * ρ) * Real.cos (θ - β)|) := by
  have hr_sq : 0 < 1 - r ^ 2 := by nlinarith
  let g : ℂ → ℂ := fun w ↦ ((r : ℂ) - w) / (1 - (r : ℂ) * w)
  have hg_den_ne : ∀ w ∈ ball (0 : ℂ) 1, 1 - (r : ℂ) * w ≠ 0 := fun w hw hzero ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hn1 := congrArg norm (sub_eq_zero.mp hzero)
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hr0.le] at hn1; nlinarith
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hden_pos : 0 < ‖1 - (r : ℂ) * w‖ := norm_pos_iff.mpr (hg_den_ne w hw)
    rw [mem_ball_zero_iff]; dsimp [g]
    rw [norm_div, div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) hden_pos.le]
    linarith [(complex_moebius_identities w (hg_den_ne w hw)).1,
      mul_pos hr_sq (by nlinarith [norm_nonneg w] : 0 < 1 - ‖w‖ ^ 2)]
  have hg_inv : ∀ w ∈ ball (0 : ℂ) 1, g (g w) = w := fun w hw ↦ by
    have hden : 1 - (r : ℂ) * w ≠ 0 := hg_den_ne w hw
    have hden2 : 1 - (r : ℂ) * g w ≠ 0 := hg_den_ne (g w) (hg_maps hw)
    have h1r_c : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hr_sq.ne'
    dsimp [g] at hden2 ⊢; field_simp [hden, hden2]
    rw [show (r : ℂ) * (1 - (r : ℂ) * w) - ((r : ℂ) - w) = (1 - (r : ℂ) ^ 2) * w by ring,
      show 1 - (r : ℂ) * w - (r : ℂ) * ((r : ℂ) - w) = 1 - (r : ℂ) ^ 2 by ring,
      mul_div_cancel_left₀ _ h1r_c]
  obtain ⟨hg_inj, hg_img⟩ := injOn_and_image_eq_of_inv hg_maps hg_maps hg_inv hg_inv
  have hg_hasDeriv : ∀ w ∈ ball (0 : ℂ) 1,
      HasDerivAt g (-((1 - r ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ) * w) ^ 2) w := fun w hw ↦ by
    have hn_d : HasDerivAt (fun z : ℂ ↦ (r : ℂ) - z) (-1) w :=
      ((hasDerivAt_id w).const_sub (r : ℂ)).congr_deriv (by ring)
    have hd_d : HasDerivAt (fun z : ℂ ↦ 1 - (r : ℂ) * z) (-(r : ℂ)) w :=
      (((hasDerivAt_id w).const_mul (r : ℂ)).const_sub 1).congr_deriv (by ring)
    exact (hn_d.div hd_d (hg_den_ne w hw)).congr_deriv (by congr 1; push_cast; ring)
  let M_β : ℂ → ℝ := fun w ↦
    (-2 * r * (1 - r ^ 2 * ‖w‖ ^ 2) + (n : ℝ) * r * (1 - r ^ 2) * ‖w‖ ^ 2) * Real.cos β -
      (n : ℝ) * (1 - r ^ 2) * (w.re * Real.cos β + w.im * Real.sin β)
  let K_β : ℂ → ℝ := fun w ↦ |M_β w| / (1 - r ^ 2 * ‖w‖ ^ 2) ^ ((n : ℝ) / 2 + 1)
  have hcov := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun w hw ↦ (hg_hasDeriv w hw).differentiableAt) measurableSet_ball hg_inj
    (fun u ↦ (1 - ‖u‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * dirKernelIntegrand n r u.re u.im β)
  rw [hg_img] at hcov
  have hpt : EqOn (fun w : ℂ ↦ ‖deriv g w‖ ^ 2 •
        ((1 - ‖g w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * dirKernelIntegrand n r (g w).re (g w).im β))
      (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) * K_β w) (ball (0 : ℂ) 1) := by
    intro w hw; have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1rw : 0 < 1 - r ^ 2 * ‖w‖ ^ 2 := one_sub_sq_mul_sq_pos hr0.le hr1 (norm_nonneg w) hw1.le
    have hden_pos : 0 < ‖1 - (r : ℂ) * w‖ := norm_pos_iff.mpr (hg_den_ne w hw)
    obtain ⟨_, h1_gw, hden_gw, hsub_r, hgw_im⟩ := complex_moebius_identities w (hg_den_ne w hw)
    have hjac_w : ‖deriv g w‖ ^ 2 = (1 - r ^ 2) ^ 2 / ‖1 - (r : ℂ) * w‖ ^ 4 := by
      rw [(hg_hasDeriv w hw).deriv, norm_div, norm_neg, Complex.norm_of_nonneg hr_sq.le,
        norm_pow, div_pow]; ring
    have habs_gw : |(-2 * r * (1 - 2 * r * (g w).re + r ^ 2) +
          (n : ℝ) * (1 - r ^ 2) * ((g w).re - r)) * Real.cos β +
          (n : ℝ) * (1 - r ^ 2) * (g w).im * Real.sin β| =
        (1 - r ^ 2) / ‖1 - (r : ℂ) * w‖ ^ 2 * |M_β w| := by
      have hnum_gw : (-2 * r * (1 - 2 * r * (g w).re + r ^ 2) +
            (n : ℝ) * (1 - r ^ 2) * ((g w).re - r)) * Real.cos β +
            (n : ℝ) * (1 - r ^ 2) * (g w).im * Real.sin β =
          (1 - r ^ 2) / ‖1 - (r : ℂ) * w‖ ^ 2 * M_β w := by
        rw [hden_gw, hsub_r, hgw_im]; dsimp only [M_β]; set Q := ‖1 - (r : ℂ) * w‖ ^ 2
        have hQ : Q ≠ 0 := pow_ne_zero 2 hden_pos.ne'; field_simp [hQ]; ring
      rw [hnum_gw, abs_mul, abs_of_pos (div_pos hr_sq (pow_pos hden_pos 2))]
    have hQ_rpow1 : (‖1 - (r : ℂ) * w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) =
        ‖1 - (r : ℂ) * w‖ ^ ((n : ℝ) - 4) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le, Nat.cast_ofNat]; congr 1; ring
    have hQ_rpow2 : (‖1 - (r : ℂ) * w‖ ^ 2) ^ ((n : ℝ) / 2 + 1) =
        ‖1 - (r : ℂ) * w‖ ^ 4 * ‖1 - (r : ℂ) * w‖ ^ 2 * ‖1 - (r : ℂ) * w‖ ^ ((n : ℝ) - 4) := by
      conv_lhs =>
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hden_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * ((n : ℝ) / 2 + 1) = Nat.cast 6 + ((n : ℝ) - 4) by push_cast; ring,
          Real.rpow_add hden_pos, Real.rpow_natCast]
      ring
    have hr_prod : (1 - r ^ 2) ^ ((n : ℝ) / 2 + 1) =
        (1 - r ^ 2) ^ 2 * (1 - r ^ 2) * (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) := by
      conv_lhs =>
        rw [show (n : ℝ) / 2 + 1 = Nat.cast 3 + ((n : ℝ) - 4) / 2 by push_cast; ring,
          Real.rpow_add hr_sq, Real.rpow_natCast]
      ring
    dsimp only [dirKernelIntegrand, K_β]
    change ‖deriv g w‖ ^ 2 • ((1 - ‖g w‖ ^ 2) ^ (((n : ℝ) - 4) / 2) *
        (|(-2 * r * (1 - 2 * r * (g w).re + r ^ 2) + (n : ℝ) * (1 - r ^ 2) * ((g w).re - r)) *
            Real.cos β + (n : ℝ) * (1 - r ^ 2) * (g w).im * Real.sin β| /
          (1 - 2 * r * (g w).re + r ^ 2) ^ ((n : ℝ) / 2 + 1))) = _
    rw [smul_eq_mul, hjac_w, h1_gw, habs_gw, hden_gw,
      Real.div_rpow (mul_pos hr_sq h1w).le (pow_pos hden_pos 2).le, Real.mul_rpow hr_sq.le h1w.le,
      Real.div_rpow (mul_pos hr_sq h1rw).le (pow_pos hden_pos 2).le,
      Real.mul_rpow hr_sq.le h1rw.le, hQ_rpow1, hQ_rpow2, hr_prod]
    set W1 := (1 - ‖w‖ ^ 2) ^ (((n : ℝ) - 4) / 2)
    set W2 := (1 - r ^ 2 * ‖w‖ ^ 2) ^ ((n : ℝ) / 2 + 1)
    set Mv := |M_β w|; set R4 := (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2)
    set Q4 := ‖1 - (r : ℂ) * w‖ ^ ((n : ℝ) - 4); set Q0 := ‖1 - (r : ℂ) * w‖; set R0 := 1 - r ^ 2
    have hR4_ne : R4 ≠ 0 := (Real.rpow_pos_of_pos hr_sq _).ne'
    have hQ4_ne : Q4 ≠ 0 := (Real.rpow_pos_of_pos hden_pos _).ne'
    have hW2_ne : W2 ≠ 0 := (Real.rpow_pos_of_pos h1rw _).ne'
    field_simp [hr_sq.ne', hden_pos.ne', hR4_ne, hQ4_ne, hW2_ne]
  have hK_cont : ContinuousOn K_β (closedBall (0 : ℂ) 1) :=
    ContinuousOn.div (by dsimp [M_β]; fun_prop)
      (ContinuousOn.rpow_const (by fun_prop) fun w hw ↦ Or.inl
        (one_sub_sq_mul_sq_pos hr0.le hr1 (norm_nonneg w) (mem_closedBall_zero_iff.mp hw)).ne')
      fun w hw ↦ (Real.rpow_pos_of_pos
        (one_sub_sq_mul_sq_pos hr0.le hr1 (norm_nonneg w) (mem_closedBall_zero_iff.mp hw)) _).ne'
  rw [hcov, setIntegral_congr_fun measurableSet_ball hpt,
    integral_ball_one_sub_norm_sq_rpow_mul_eq_polar hn hK_cont]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_; dsimp only [K_β, M_β]
  have hcm : ∀ θ : ℝ,
      |(-2 * r * (1 - r ^ 2 * ‖circleMap 0 ρ θ‖ ^ 2) +
            (n : ℝ) * r * (1 - r ^ 2) * ‖circleMap 0 ρ θ‖ ^ 2) * Real.cos β -
          (n : ℝ) * (1 - r ^ 2) * ((circleMap 0 ρ θ).re * Real.cos β +
            (circleMap 0 ρ θ).im * Real.sin β)| /
        (1 - r ^ 2 * ‖circleMap 0 ρ θ‖ ^ 2) ^ ((n : ℝ) / 2 + 1) =
      (1 / (1 - r ^ 2 * ρ ^ 2) ^ ((n : ℝ) / 2 + 1)) *
        |Real.cos β * (-2 * r * (1 - r ^ 2 * ρ ^ 2) + (n : ℝ) * r * (1 - r ^ 2) * ρ ^ 2) +
          (-(n : ℝ) * (1 - r ^ 2) * ρ) * Real.cos (θ - β)| := fun θ ↦ by
    rw [norm_circleMap_zero, abs_of_pos hρ.1, show (circleMap 0 ρ θ).re = ρ * Real.cos θ by
        simp [circleMap, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re],
      show (circleMap 0 ρ θ).im = ρ * Real.sin θ by
        simp [circleMap, Complex.exp_ofReal_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re],
      Real.cos_sub, one_div_mul_eq_div]
    congr 2; ring
  simp_rw [hcm, intervalIntegral.integral_const_mul]; ring
private theorem uniformSphere_directional_le_radial_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (α : ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        dirKernelIntegrand n r (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) α
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        dirKernelIntegrand n r (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hD_pos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < 1 - 2 * r * z.re + r ^ 2 := fun z hz ↦
    poissonQuad_pos hr0.le hr1 ((Complex.re_le_norm z).trans (mem_closedBall_zero_iff.mp hz))
  have hψ_cont : ∀ β : ℝ,
      ContinuousOn (fun z : ℂ ↦ dirKernelIntegrand n r z.re z.im β) (closedBall 0 1) := fun _ ↦ by
    simp only [dirKernelIntegrand]; exact ContinuousOn.div (by fun_prop)
      (ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl (hD_pos z hz).ne')
      fun z hz ↦ (Real.rpow_pos_of_pos (hD_pos z hz) _).ne'
  rw [integral_uniformSphereMeasure_proj_two hn (hψ_cont α),
    integral_uniformSphereMeasure_proj_two hn (hψ_cont 0)]
  have hn3 : (3 : ℝ) ≤ n := mod_cast hn; have hb_pos : 0 < ((n : ℝ) - 2) / 2 := by linarith
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (beta_pos one_pos hb_pos).le))
  have hint_disk : ∀ β : ℝ, IntegrableOn (fun ρ : ℝ ↦
      ρ * ((1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) / (1 - r ^ 2 * ρ ^ 2) ^ ((n : ℝ) / 2 + 1) *
        ∫ θ in (-Real.pi)..Real.pi,
          |Real.cos β * (-2 * r * (1 - r ^ 2 * ρ ^ 2) + (n : ℝ) * r * (1 - r ^ 2) * ρ ^ 2) +
            (-(n : ℝ) * (1 - r ^ 2) * ρ) * Real.cos (θ - β)|)) (Ioo (0 : ℝ) 1) := by
    intro β
    let S : ℝ → ℝ := fun ρ ↦ ρ * ((1 - r ^ 2 * ρ ^ 2) ^ (-(((n : ℝ) / 2 + 1))) *
        ∫ θ in (-Real.pi)..Real.pi,
          |Real.cos β * (-2 * r * (1 - r ^ 2 * ρ ^ 2) + (n : ℝ) * r * (1 - r ^ 2) * ρ ^ 2) +
            (-(n : ℝ) * (1 - r ^ 2) * ρ) * Real.cos (θ - β)|)
    have hS_cont : ContinuousOn S (Icc 0 1) :=
      continuousOn_id.mul <| (ContinuousOn.rpow_const (s := Icc (0 : ℝ) 1) (by fun_prop)
        fun ρ hρ ↦ Or.inl (one_sub_sq_mul_sq_pos hr0.le hr1 hρ.1 hρ.2).ne').mul <|
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by fun_prop) (-Real.pi) Real.pi).continuousOn
    refine (integrableOn_Ioo_rpow_mul_continuousOn hn hS_cont).congr_fun (fun ρ hρ ↦ ?_)
      measurableSet_Ioo
    dsimp only [S]
    rw [Real.rpow_neg (one_sub_sq_mul_sq_pos hr0.le hr1 hρ.1.le hρ.2.le).le, div_eq_mul_inv]; ring
  rw [complex_moebius_disk_polar_eq hn hr0 hr1 α, complex_moebius_disk_polar_eq hn hr0 hr1 0]
  refine setIntegral_mono_on (hint_disk α) (hint_disk 0) measurableSet_Ioo fun ρ hρ ↦ ?_
  have hw_nn : 0 ≤ (1 - ρ ^ 2) ^ (((n : ℝ) - 4) / 2) / (1 - r ^ 2 * ρ ^ 2) ^ ((n : ℝ) / 2 + 1) :=
    div_nonneg (Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _)
      (Real.rpow_nonneg (one_sub_sq_mul_sq_pos hr0.le hr1 hρ.1.le hρ.2.le).le _)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hw_nn) hρ.1.le
  simpa only [Real.cos_zero, one_mul, sub_zero] using
    integral_abs_mul_add_cos_le
      (B := -2 * r * (1 - r ^ 2 * ρ ^ 2) + (n : ℝ) * r * (1 - r ^ 2) * ρ ^ 2)
      (A := -(n : ℝ) * (1 - r ^ 2) * ρ) (c := Real.cos α) (α := α) (Real.abs_cos_le_one α)

/-! ### Orthogonal frame alignment and Poisson integral directional bound -/

private theorem inner_single_right_real {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = v i := by
  rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
private theorem single_apply_real {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a) j = if j = i then a else 0 := by simp [EuclideanSpace.single]
private theorem continuous_poissonDerivKernel {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx1 : ‖x‖ < 1) (ℓ : EuclideanSpace ℝ (Fin n)) :
    Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      poissonDerivKernel n x ℓ y.1 := by
  have hx_ne : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, x ≠ y.1 := fun y hxy ↦
    lt_irrefl (1 : ℝ) (by rwa [hxy, norm_eq_of_mem_sphere y] at hx1)
  simp only [poissonDerivKernel]; exact Continuous.div (by fun_prop)
    (Continuous.rpow_const (by fun_prop) fun y ↦
      Or.inl (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne y)))).ne')
    fun y ↦ (Real.rpow_pos_of_pos
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne y)))) _).ne'
private theorem exists_orthoEquiv_align {n : ℕ} (hn : 2 ≤ n)
    {x ℓ : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) (hℓ : ‖ℓ‖ = 1) :
    ∃ (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (α : ℝ),
      f x = ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1 ∧
        f ℓ = Real.cos α • EuclideanSpace.single ⟨0, by omega⟩ 1 +
          Real.sin α • EuclideanSpace.single ⟨1, by omega⟩ 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0; let u₀ : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, hr.ne']
  have hx_u₀ : x = ‖x‖ • u₀ := by simp [u₀, smul_smul, hr.ne']
  let c : ℝ := ⟪u₀, ℓ⟫
  have hc_abs : |c| ≤ 1 := by simpa [c, hu₀_norm, hℓ] using abs_real_inner_le_norm u₀ ℓ
  let w : EuclideanSpace ℝ (Fin n) := ℓ - c • u₀
  have hu₀w : ⟪u₀, w⟫ = 0 := by simp [w, inner_sub_right, inner_smul_right, hu₀_norm, c]
  have hw_norm : ‖w‖ = Real.sqrt (1 - c ^ 2) := by
    have hpyth : ‖ℓ‖ ^ 2 = ‖c • u₀ + w‖ ^ 2 := by congr 2; simp [w]
    rw [hℓ, one_pow, norm_add_sq_real, norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_left, RCLike.conj_to_real, hu₀w, mul_zero, mul_zero, add_zero] at hpyth
    rw [show 1 - c ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w)]
  have hex_u₁ : ∃ u₁ : EuclideanSpace ℝ (Fin n), ‖u₁‖ = 1 ∧ ⟪u₀, u₁⟫ = 0 ∧ ‖w‖ • u₁ = w := by
    rcases eq_or_ne w 0 with hw0 | hw0
    · have hdim : 0 < Module.finrank ℝ (ℝ ∙ u₀)ᗮ := by
        have hsum := (ℝ ∙ u₀).finrank_add_finrank_orthogonal
        rw [finrank_euclideanSpace_fin,
          finrank_span_singleton (by intro h; simp [h] at hu₀_norm)] at hsum; omega
      have : Nontrivial (ℝ ∙ u₀)ᗮ := Module.nontrivial_of_finrank_pos hdim
      obtain ⟨v, hv⟩ := exists_norm_eq (ℝ ∙ u₀)ᗮ zero_le_one
      exact ⟨v.1, hv, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2, by simp [hw0]⟩
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
      exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, hwn], by rw [inner_smul_right, hu₀w, mul_zero],
        by simp [smul_smul, hwn]⟩
  obtain ⟨u₁, hu₁_norm, hu₀₁_orth, hwu₁⟩ := hex_u₁
  let s : Set (Fin n) := {i₀, i₁}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = i₀ then u₀ else u₁
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · dsimp only [Set.domRestrict_apply, v]
      rcases Set.mem_insert_iff.mp j.2 with hj0 | hj1
      · simp only [hj0, ↓reduceIte, hu₀_norm]
      · rw [Set.mem_singleton_iff.mp hj1]; simp only [h01.symm, ↓reduceIte, hu₁_norm]
    · dsimp only [Set.domRestrict_apply, v]
      rcases Set.mem_insert_iff.mp j.2 with hj0 | hj1 <;>
        rcases Set.mem_insert_iff.mp k.2 with hk0 | hk1
      · exact absurd (Subtype.ext (hj0.trans hk0.symm)) hjk
      · rw [hj0, Set.mem_singleton_iff.mp hk1]; simp only [h01.symm, ↓reduceIte, hu₀₁_orth]
      · rw [Set.mem_singleton_iff.mp hj1, hk0]; simp only [h01.symm, ↓reduceIte]
        rw [real_inner_comm, hu₀₁_orth]
      · exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp hj1).trans
          (Set.mem_singleton_iff.mp hk1).symm)) hjk
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
  have hb₀ : b i₀ = u₀ := by simpa [s, v] using hb i₀ (Or.inl rfl)
  have hb₁ : b i₁ = u₁ := by simpa [s, v, h01.symm] using hb i₁ (Or.inr rfl)
  have hrepr : ∀ i : Fin n, b.repr (b i) = EuclideanSpace.single i 1 := fun i ↦ by
    ext j; rw [OrthonormalBasis.repr_apply_apply, single_apply_real]
    by_cases hij : j = i
    · subst hij; simp [b.orthonormal.1]
    · simp [hij, b.orthonormal.2 hij]
  let α : ℝ := Real.arccos c
  have hℓ_decomp : ℓ = Real.cos α • b i₀ + Real.sin α • b i₁ := by
    rw [hb₀, hb₁, Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2,
      Real.sin_arccos c, ← hw_norm, hwu₁]; simp [w]
  refine ⟨b.repr, α, ?_, by rw [hℓ_decomp, map_add, map_smul, map_smul, hrepr i₀, hrepr i₁]⟩
  conv_lhs => rw [hx_u₀, ← hb₀]
  rw [map_smul, hrepr i₀]
private theorem hasFDerivAt_ballPoissonKernel_pole {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    HasFDerivAt (fun z ↦ TauCeti.ballPoissonKernel n z y)
      ((((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹) •
        (((‖x - y‖ ^ 2) ^ (-(n : ℝ) / 2)) • ((-2 : ℝ) • innerSL ℝ x) +
          (1 - ‖x‖ ^ 2) • ((-(n : ℝ) / 2 * (‖x - y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) •
            ((2 : ℝ) • innerSL ℝ (x - y))))) x := by
  have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hfun : (fun z ↦ TauCeti.ballPoissonKernel n z y) =ᶠ[𝓝 x] fun z ↦
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
        ((1 - ‖z‖ ^ 2) * (‖z - y‖ ^ 2) ^ (-(n : ℝ) / 2)) := by
    filter_upwards [eventually_ne_nhds hxy] with z hz
    have hzp : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    rw [TauCeti.ballPoissonKernel_def, show (‖z - y‖ ^ 2) ^ (-(n : ℝ) / 2) = (‖z - y‖ ^ n)⁻¹ by
      rw [← Real.rpow_natCast ‖z - y‖ 2, ← Real.rpow_mul hzp.le,
        show (2 : ℕ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
        Real.rpow_neg hzp.le, Real.rpow_natCast]]; ring
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖z‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ x) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv
      (by ext v; simp)
  have hd_sub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - y)) x := by
    have hc : HasFDerivAt ((fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) ∘ fun z ↦ z - y) _ x :=
      (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    exact hc.congr_fderiv (by ext v; simp [two_smul])
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (‖z - y‖ ^ 2) ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) / 2 * (‖x - y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) •
        ((2 : ℝ) • innerSL ℝ (x - y))) x :=
    (hd_sub.rpow_const (Or.inl hpos.ne')).congr_fderiv (by ext v; simp)
  refine (((hd1.mul hd2).const_mul _).congr_of_eventuallyEq hfun).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring
private theorem lineDeriv_ballPoissonIntegral_le_uniformSphere {n : ℕ} (hn : 2 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : ‖x‖ < 1) (ℓ : EuclideanSpace ℝ (Fin n)) :
    |lineDeriv ℝ (TauCeti.ballPoissonIntegral g) x ℓ| ≤
      M * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, poissonDerivKernel n x ℓ y.1
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hg_int : Integrable g volume.toSphere :=
    hg_cont.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hx_ne : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (x, (y : EuclideanSpace ℝ (Fin n))) ∈
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ≠ p.2} := by
    intro y hxy; have hxeq : x = y.1 := hxy
    exact lt_irrefl (1 : ℝ) (by rwa [hxeq, norm_eq_of_mem_sphere y] at hx1)
  have hP_eq : TauCeti.ballPoissonIntegral g = fun z ↦
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g y • TauCeti.ballPoissonKernel n z y ∂volume.toSphere := funext fun z ↦ by
    rw [TauCeti.ballPoissonIntegral_def]; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg_int continuous_subtype_val
    (isOpen_ne_fun continuous_fst continuous_snd) TauCeti.contDiffOn_ballPoissonKernel hx_ne
  rw [← hP_eq] at hfd
  have hline : lineDeriv ℝ (TauCeti.ballPoissonIntegral g) x ℓ =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g y * (fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel n z y) x ℓ) ∂volume.toSphere := by
    rw [hfd.differentiableAt.lineDeriv_eq_fderiv, hfd.fderiv]
    have hint_clm := TauCeti.integrable_smul_of_continuousOn hg_int continuous_subtype_val
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0)
        (TauCeti.contDiffOn_ballPoissonKernel (n := n) (k := 1))
        (isOpen_ne_fun continuous_fst continuous_snd)).continuousOn hx_ne
    rw [ContinuousLinearMap.integral_apply hint_clm]; rfl
  let c_n : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hc_n_pos : 0 < c_n :=
    inv_pos.mpr (mul_pos (by positivity) (TauCeti.volume_real_unitBall_pos n))
  let K_dir : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦ poissonDerivKernel n x ℓ y.1
  have hK_cont : Continuous K_dir := continuous_poissonDerivKernel hx1 ℓ
  have hfd_val : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel n z y) x ℓ| = c_n * K_dir y := by
    intro y
    have hsub_pos : 0 < ‖x - y.1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne y)))
    rw [(hasFDerivAt_ballPoissonKernel_pole (hx_ne y)).fderiv]
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
    rw [show (‖x - y.1‖ ^ 2) ^ (-(n : ℝ) / 2) =
        ‖x - y.1‖ ^ 2 / (‖x - y.1‖ ^ 2) ^ ((n : ℝ) / 2 + 1) by
      rw [eq_div_iff (Real.rpow_pos_of_pos hsub_pos _).ne', ← Real.rpow_add hsub_pos,
        show -(n : ℝ) / 2 + ((n : ℝ) / 2 + 1) = 1 by ring, Real.rpow_one],
      show (‖x - y.1‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) =
        ((‖x - y.1‖ ^ 2) ^ ((n : ℝ) / 2 + 1))⁻¹ by rw [← Real.rpow_neg hsub_pos.le]; congr 1; ring,
      show ⟪x - y.1, ℓ⟫ = -⟪y.1 - x, ℓ⟫ by rw [← neg_sub y.1 x, inner_neg_left]]
    have halg : c_n * ((‖x - y.1‖ ^ 2 / (‖x - y.1‖ ^ 2) ^ ((n : ℝ) / 2 + 1)) * (-2 * ⟪x, ℓ⟫) +
        (1 - ‖x‖ ^ 2) * (-(n : ℝ) / 2 * ((‖x - y.1‖ ^ 2) ^ ((n : ℝ) / 2 + 1))⁻¹ *
          (2 * -⟪y.1 - x, ℓ⟫))) =
        c_n * ((-2 * ⟪x, ℓ⟫ * ‖x - y.1‖ ^ 2 + (n : ℝ) * (1 - ‖x‖ ^ 2) * ⟪y.1 - x, ℓ⟫) /
          (‖x - y.1‖ ^ 2) ^ ((n : ℝ) / 2 + 1)) := by
      set D := (‖x - y.1‖ ^ 2) ^ ((n : ℝ) / 2 + 1)
      have hD : D ≠ 0 := (Real.rpow_pos_of_pos hsub_pos _).ne'; field_simp [hD]
    change |c_n * _| = c_n * K_dir y; rw [halg, abs_mul, abs_of_pos hc_n_pos, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hsub_pos _)]; rfl
  have hK_int : Integrable K_dir volume.toSphere :=
    hK_cont.integrable_of_hasCompactSupport (.of_compactSpace K_dir)
  have hint_prod : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      |g y * (fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel n z y) x ℓ)|) volume.toSphere := by
    refine (hK_int.const_mul (M * c_n)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have h1 := (continuous_const.mul hK_cont).congr fun y ↦ (hfd_val y).symm
      exact ((hg_cont.abs.mul h1).congr fun _ ↦ (abs_mul _ _).symm).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, hfd_val y, mul_assoc M c_n]
      exact mul_le_mul_of_nonneg_right (hg_bdd y) (mul_nonneg hc_n_pos.le (div_nonneg
        (abs_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)))
  have hunif_eq : ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K_dir y
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      c_n * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K_dir y ∂volume.toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      ← MeasureTheory.measureReal_def, Measure.toSphere_real_apply_univ,
      finrank_euclideanSpace_fin, smul_eq_mul]
  rw [hline]
  calc
    |∫ y, g y * (fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel n z y) x ℓ) ∂volume.toSphere|
        ≤ ∫ y, |g y * (fderiv ℝ (fun z ↦ TauCeti.ballPoissonKernel n z y) x ℓ)|
            ∂volume.toSphere := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * (c_n * K_dir y) ∂volume.toSphere :=
      integral_mono hint_prod ((hK_int.const_mul c_n).const_mul M) fun y ↦ by
        rw [abs_mul, hfd_val y]; exact mul_le_mul_of_nonneg_right (hg_bdd y)
          (mul_nonneg hc_n_pos.le (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)))
    _ = M * ∫ y, K_dir y
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
      rw [integral_const_mul, integral_const_mul, hunif_eq]
private theorem abs_lineDeriv_ballPoissonIntegral_le {n : ℕ} (hn : 2 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM_nn : 0 ≤ M) (hg_bdd : ∀ y, |g y| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ (TauCeti.ballPoissonIntegral g) x ℓ| ≤
      liuGradientFactor n x * (1 - ‖x‖)⁻¹ * M := by
  let K_dir : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦ poissonDerivKernel n x ℓ y.1
  have hK_cont : Continuous K_dir := continuous_poissonDerivKernel hx1 ℓ
  obtain ⟨f, α, hfx, hfℓ⟩ := exists_orthoEquiv_align hn hx0 hℓ
  let fs : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map f.symm fun _ hu ↦ by simpa using hu
  have hfs_meas : Measurable fs := f.symm.continuous.measurable.subtype_map _
  have hrot_int : ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, K_dir y
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        dirKernelIntegrand n ‖x‖ (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) α
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    conv_lhs =>
      rw [← f.symm.map_uniformSphereMeasure,
        integral_map hfs_meas.aemeasurable hK_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    have he₀_norm : ‖(EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))‖ = 1 := by simp
    have hnorm_sub : ‖x - (fs u).1‖ ^ 2 = 1 - 2 * ‖x‖ * u.1 ⟨0, by omega⟩ + ‖x‖ ^ 2 := by
      have hiso : ‖x - f.symm u.1‖ = ‖f x - u.1‖ := by
        simpa using (f.norm_map (x - f.symm u.1)).symm
      rw [Subtype.map_coe, hiso, norm_sub_sq_real, hfx, norm_smul, Real.norm_of_nonneg
        (norm_nonneg x), he₀_norm, mul_one, norm_eq_of_mem_sphere u, one_pow,
        inner_smul_left, EuclideanSpace.inner_single_left]
      simp only [RCLike.conj_to_real, map_one]; ring
    have hinner_xℓ : ⟪x, ℓ⟫ = ‖x‖ * Real.cos α := by
      rw [← f.inner_map_map, hfx, hfℓ]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_single_right_real, single_apply_real, h10, ↓reduceIte]; ring
    have hinner_sub : ⟪(fs u).1 - x, ℓ⟫ =
        (u.1 ⟨0, by omega⟩ - ‖x‖) * Real.cos α + u.1 ⟨1, by omega⟩ * Real.sin α := by
      rw [Subtype.map_coe, ← f.inner_map_map, map_sub, f.apply_symm_apply, hfx, hfℓ]
      simp only [inner_add_right, inner_sub_left, inner_smul_right, inner_smul_left,
        RCLike.conj_to_real, inner_single_right_real, single_apply_real, h10, ↓reduceIte]; ring
    dsimp only [K_dir, poissonDerivKernel, dirKernelIntegrand]
    rw [hnorm_sub, hinner_xℓ, hinner_sub]; congr 2; ring
  have hmax_le : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        dirKernelIntegrand n ‖x‖ (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) α
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        dirKernelIntegrand n ‖x‖ (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · exact uniformSphere_directional_le_radial_fin_two (norm_pos_iff.mpr hx0) hx1 α
    · exact uniformSphere_directional_le_radial_of_three_le hn3 (norm_pos_iff.mpr hx0) hx1 α
  calc
    |lineDeriv ℝ (TauCeti.ballPoissonIntegral g) x ℓ|
        ≤ M * ∫ y, K_dir y
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      lineDeriv_ballPoissonIntegral_le_uniformSphere hn hg_cont hg_bdd hx1 ℓ
    _ = M * ∫ u, dirKernelIntegrand n ‖x‖ (u.1 ⟨0, by omega⟩) (u.1 ⟨1, by omega⟩) α
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by rw [hrot_int]
    _ ≤ M * (liuGradientFactor n x * (1 - ‖x‖)⁻¹) := by
      rw [← radial_zonal_integral_eq_liuGradientFactor hn hx0 hx1]
      exact mul_le_mul_of_nonneg_left hmax_le hM_nn
    _ = liuGradientFactor n x * (1 - ‖x‖)⁻¹ * M := by ring

/-! ### Dilation reduction, origin limit, and Liu's main estimates -/

private theorem liu_directional_of_continuousOn_closedBall {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (ball 0 1))
    (hc : ContinuousOn U (closedBall 0 1)) {M : ℝ} (hM_nn : 0 ≤ M)
    (hbdd : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |U z| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ U x ℓ| ≤ liuGradientFactor n x * (1 - ‖x‖)⁻¹ * M := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun y ↦ U y.1
  have hg_cont : Continuous g :=
    hc.comp_continuous continuous_subtype_val fun y ↦ sphere_subset_closedBall y.2
  have hg_bdd : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |g y| ≤ M :=
    fun y ↦ hbdd y.1 (sphere_subset_closedBall y.2)
  have heq : EqOn U (TauCeti.ballPoissonIntegral g) (ball 0 1) :=
    TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hc hU
  have hev : (fun t : ℝ ↦ U (x + t • ℓ)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ TauCeti.ballPoissonIntegral g (x + t • ℓ) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (sub_pos.mpr hx1)] with t ht
    have ht' : ‖t‖ < 1 - ‖x‖ := mem_ball_zero_iff.mp ht
    refine heq (mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt ?_))
    rw [norm_smul, hℓ, mul_one]; linarith
  rw [lineDeriv, hev.deriv_eq]
  exact abs_lineDeriv_ballPoissonIntegral_le hn hg_cont hM_nn hg_bdd hx0 hx1 hℓ
private theorem bddAbove_abs_image_ball {n : ℕ} {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : Bornology.IsBounded (U '' ball 0 1)) :
    BddAbove ((fun y ↦ |U y|) '' ball 0 1) ∧ 0 ≤ sSup ((fun y ↦ |U y|) '' ball 0 1) := by
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
  have hba : BddAbove ((fun y ↦ |U y|) '' ball 0 1) := ⟨max C 0, fun _ ⟨y, hy, hy_eq⟩ ↦ by
    rw [← hy_eq]
    have hyC : |U y| ≤ C := by
      simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hC (mem_image_of_mem U hy)
    exact hyC.trans (le_max_left C 0)⟩
  exact ⟨hba, (abs_nonneg (U 0)).trans (le_csSup hba ⟨0, mem_ball_self zero_lt_one, rfl⟩)⟩
private theorem liu_directional_of_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (ball 0 1))
    (hbdd : Bornology.IsBounded (U '' ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) (hx0 : x ≠ 0)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ U x ℓ| ≤
      liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' ball 0 1) := by
  obtain ⟨hba, hM_nn⟩ := bddAbove_abs_image_ball hbdd
  set M : ℝ := sSup ((fun y ↦ |U y|) '' ball 0 1)
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx; have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hU_diff : DifferentiableAt ℝ U x := (hU x hx).1.differentiableAt (by norm_num)
  have hρ_est : ∀ ρ ∈ Ioo ‖x‖ 1, ρ * |lineDeriv ℝ U x ℓ| ≤
        liuGradientFactor n (ρ⁻¹ • x) * (1 - ‖ρ⁻¹ • x‖)⁻¹ * M := by
    intro ρ hρ; have hρ0 : 0 < ρ := hr0.trans hρ.1
    let Uρ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ U (ρ • z)
    have hUρ_harm : HarmonicOnNhd Uρ (ball 0 1) := by
      simpa [Uρ] using (TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff (x := 0) hρ0
        (f := U)).mpr (hU.mono (ball_subset_ball hρ.2.le))
    have hmem_cb : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ρ • z ∈ ball 0 1 := by
      intro z hz; rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hρ.2
    have hsmul_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ • z) := by fun_prop
    have hy1 : ‖ρ⁻¹ • x‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
      exact (inv_mul_lt_iff₀ hρ0).mpr (by linarith [hρ.1])
    have hld_scale : lineDeriv ℝ Uρ (ρ⁻¹ • x) ℓ = ρ * lineDeriv ℝ U x ℓ := by
      have hd_base : HasDerivAt (fun s : ℝ ↦ U (x + s • ℓ)) (lineDeriv ℝ U x ℓ) (ρ * 0) := by
        rw [mul_zero]; exact hU_diff.lineDifferentiableAt.hasLineDerivAt
      have hd_mul : HasDerivAt (fun t : ℝ ↦ ρ * t) ρ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ρ
      have hld : HasLineDerivAt ℝ Uρ (lineDeriv ℝ U x ℓ * ρ) (ρ⁻¹ • x) ℓ := by
        rw [HasLineDerivAt, show (fun t : ℝ ↦ Uρ (ρ⁻¹ • x + t • ℓ)) =
          fun t : ℝ ↦ U (x + (ρ * t) • ℓ) from funext fun _ ↦ by simp [Uρ, smul_add, smul_smul,
            hρ0.ne']]
        exact hd_base.comp (0 : ℝ) hd_mul
      rw [hld.lineDeriv, mul_comm]
    have hest := liu_directional_of_continuousOn_closedBall hn hUρ_harm
      (hU.continuousOn.comp hsmul_cont.continuousOn hmem_cb) hM_nn
      (fun z hz ↦ le_csSup hba ⟨ρ • z, hmem_cb z hz, rfl⟩)
      (smul_ne_zero (inv_ne_zero hρ0.ne') hx0) hy1 hℓ
    rwa [hld_scale, abs_mul, abs_of_pos hρ0] at hest
  have htend_pt : Tendsto (fun ρ : ℝ ↦ ρ⁻¹ • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : ContinuousAt (fun ρ : ℝ ↦ ρ⁻¹ • x) 1 :=
      (continuousAt_id.inv₀ one_ne_zero).smul continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htend_ball : Tendsto (fun ρ : ℝ ↦ ρ⁻¹ • x) (𝓝[<] 1) (𝓝[ball 0 1] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_pt ?_
    filter_upwards [Ioo_mem_nhdsLT hx1] with ρ hρ
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr0.trans hρ.1).le)]
    exact (inv_mul_lt_iff₀ (hr0.trans hρ.1)).mpr (by linarith [hρ.1])
  have htend_lhs : Tendsto (fun ρ : ℝ ↦ ρ * |lineDeriv ℝ U x ℓ|) (𝓝[<] 1)
      (𝓝 |lineDeriv ℝ U x ℓ|) := by
    have hid : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_mul] using hid.mul_const |lineDeriv ℝ U x ℓ|
  have htend_rhs : Tendsto
      (fun ρ : ℝ ↦ liuGradientFactor n (ρ⁻¹ • x) * (1 - ‖ρ⁻¹ • x‖)⁻¹ * M)
      (𝓝[<] 1) (𝓝 (liuGradientFactor n x * (1 - ‖x‖)⁻¹ * M)) :=
    (((continuousOn_liuGradientFactor_ball hn x hx).tendsto.comp htend_ball).mul
      ((tendsto_const_nhds.sub (continuous_norm.tendsto x |>.comp htend_pt)).inv₀
        (by linarith))).mul_const M
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [Ioo_mem_nhdsLT hx1] with ρ hρ using hρ_est ρ hρ

/-- **Liu's unit-ball directional derivative estimate.** For `2 ≤ n`, any real-valued bounded
harmonic function `U` on the open unit ball `Metric.ball 0 1 ⊆ ℝⁿ`, any point
`x ∈ Metric.ball 0 1`, and any unit direction `ℓ`,
`|lineDeriv ℝ U x ℓ| ≤ liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' ball 0 1)`. -/
theorem liu_unitBall_directional_estimate {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (Metric.ball 0 1))
    (hbdd : Bornology.IsBounded (U '' Metric.ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {ℓ : EuclideanSpace ℝ (Fin n)} (hℓ : ‖ℓ‖ = 1) :
    |lineDeriv ℝ U x ℓ| ≤
      liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' Metric.ball 0 1) := by
  rcases ne_or_eq x 0 with hx0 | rfl
  · exact liu_directional_of_ne_zero hn hU hbdd hx hx0 hℓ
  set M : ℝ := sSup ((fun y ↦ |U y|) '' ball 0 1)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let xseq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (1 / ((k : ℝ) + 2)) • e₀
  have hxseq_ne : ∀ k : ℕ, xseq k ≠ 0 := fun k ↦
    smul_ne_zero (one_div_ne_zero (by positivity)) fun h ↦
      zero_ne_one (by rw [← he₀_norm, h, norm_zero])
  have hxseq_mem : ∀ k : ℕ, xseq k ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    rw [mem_ball_zero_iff]; dsimp [xseq]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hxseq_tend : Tendsto xseq atTop (𝓝 0) := by
    have hscalar : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [xseq] using hscalar.smul_const e₀
  have hxseq_ball : Tendsto xseq atTop (𝓝[ball 0 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxseq_tend
      (Eventually.of_forall hxseq_mem)
  have htend_lhs : Tendsto (fun k : ℕ ↦ |lineDeriv ℝ U (xseq k) ℓ|) atTop
      (𝓝 |lineDeriv ℝ U 0 ℓ|) := by
    have hcont_fd : ContinuousAt (fun z ↦ (fderiv ℝ U z) ℓ) 0 :=
      (((hU 0 hx).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousAt_fderiv
        one_ne_zero).clm_apply continuousAt_const
    have hk_eq : ∀ k : ℕ, |lineDeriv ℝ U (xseq k) ℓ| = |(fderiv ℝ U (xseq k)) ℓ| := fun k ↦ by
      rw [((hU (xseq k) (hxseq_mem k)).1.differentiableAt (by norm_num)).lineDeriv_eq_fderiv]
    simp_rw [hk_eq, ((hU 0 hx).1.differentiableAt (by norm_num)).lineDeriv_eq_fderiv]
    exact (continuous_abs.continuousAt.comp hcont_fd).tendsto.comp hxseq_tend
  have htend_rhs : Tendsto
      (fun k : ℕ ↦ liuGradientFactor n (xseq k) * (1 - ‖xseq k‖)⁻¹ * M) atTop
      (𝓝 (liuGradientFactor n 0 * (1 - ‖(0 : EuclideanSpace ℝ (Fin n))‖)⁻¹ * M)) :=
    (((continuousOn_liuGradientFactor_ball hn 0 hx).tendsto.comp hxseq_ball).mul
      ((tendsto_const_nhds.sub (continuous_norm.tendsto 0 |>.comp hxseq_tend)).inv₀
        (by simp))).mul_const M
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun k ↦
    liu_directional_of_ne_zero hn hU hbdd (hxseq_mem k) (hxseq_ne k) hℓ)

/-- **Liu's unit-ball radial derivative estimate.** For `2 ≤ n`, any real-valued bounded harmonic
function `U` on `Metric.ball 0 1 ⊆ ℝⁿ`, and any nonzero `x ∈ Metric.ball 0 1`, the radial
derivative along `r(x) = ‖x‖⁻¹ • x` satisfies
`|lineDeriv ℝ U x (‖x‖⁻¹ • x)| ≤
  liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' ball 0 1)`. -/
theorem liu_unitBall_radial_estimate {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (Metric.ball 0 1))
    (hbdd : Bornology.IsBounded (U '' Metric.ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    |lineDeriv ℝ U x (‖x‖⁻¹ • x)| ≤
      liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' Metric.ball 0 1) := by
  have hr : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, norm_ne_zero_iff.mpr hx0]
  exact liu_unitBall_directional_estimate hn hU hbdd hx hr

/-- **Liu's sharp Khavinson gradient estimate on the unit ball.** For `2 ≤ n`, any real-valued
bounded harmonic function `U` on `Metric.ball 0 1 ⊆ ℝⁿ`, and any `x ∈ Metric.ball 0 1`,
`‖gradient U x‖ ≤ liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' ball 0 1)`. -/
theorem liu_unitBall_gradient_estimate {n : ℕ} (hn : 2 ≤ n)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (Metric.ball 0 1))
    (hbdd : Bornology.IsBounded (U '' Metric.ball 0 1))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ‖gradient U x‖ ≤
      liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' Metric.ball 0 1) := by
  let v : EuclideanSpace ℝ (Fin n) := gradient U x
  rcases eq_or_ne v 0 with hv0 | hv0
  · obtain ⟨_, hM_nn⟩ := bddAbove_abs_image_ball hbdd
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    change ‖v‖ ≤ _; rw [hv0, norm_zero]
    exact mul_nonneg (mul_nonneg (liuGradientFactor_nonneg_of_mem_ball hn hx)
      (inv_nonneg.mpr (by linarith))) hM_nn
  · let ℓ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hℓ : ‖ℓ‖ = 1 := by simp [ℓ, norm_smul, hvn]
    have hld : lineDeriv ℝ U x ℓ = ‖v‖ := by
      rw [lineDeriv_eq_inner_gradient ((hU x hx).1.differentiableAt (by norm_num))]
      change ⟪v, ‖v‖⁻¹ • v⟫ = ‖v‖
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hvn]
    calc
      ‖gradient U x‖ = |lineDeriv ℝ U x ℓ| := by rw [hld, abs_of_nonneg (norm_nonneg v)]
      _ ≤ liuGradientFactor n x * (1 - ‖x‖)⁻¹ * sSup ((fun y ↦ |U y|) '' Metric.ball 0 1) :=
        liu_unitBall_directional_estimate hn hU hbdd hx hℓ

end Papers.arxiv_2501_15315

end
