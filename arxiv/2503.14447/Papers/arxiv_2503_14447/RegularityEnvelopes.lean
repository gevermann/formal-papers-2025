module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.BoxLipschitz

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.LogLogistic.Moments

/-!
# Local $L^1$ Regularity Envelopes and Population Score Derivative $-J_\tau(\theta_0)$

This module integrates the compact-box Lipschitz bounds of `BoxLipschitz` against
`TauCeti.Probability.logLogisticMeasure α₀ β₀`, differentiates the population DPD score under the
integral sign to identify $\nabla \Psi_\tau(\theta_0) = -J_\tau(\alpha_0, \beta_0)$, and packages
all local $C^1$ / $L^1$-Lipschitz envelopes into `exists_ball_logLogistic_regularity` for use in
uniform SLLN consistency and Bahadur M/Z-estimator linearization.

## Main declarations

- **Local compact-ball regularity & population Jacobian**: `exists_ball_logLogistic_regularity`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 205–328; Section 4.2, lines 920–935): Fréchet derivative $-J_\tau(\alpha_0, \beta_0)$ of
  the expected DPD score and local dominated-convergence envelopes for the MDPDE and RMDPDE.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix

private lemma integrable_one_add_abs_log_cube_mul_rpow {α₀ β₀ q : ℝ} (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hq : |q| < β₀) :
    Integrable (fun x : ℝ ↦ (1 + |Real.log x|) ^ 3 * x ^ q)
      (TauCeti.Probability.logLogisticMeasure α₀ β₀) := by
  have h0 := (TauCeti.Probability.integrable_rpow_logLogisticMeasure_iff hα₀ hβ₀ q).mpr hq
  have h3 := integrable_abs_log_pow_mul_rpow_logLogisticMeasure hα₀ hβ₀ hq 3
  refine ((h0.add h3).const_mul 4).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
  have hx0 : 0 < x := hx; have hxq := Real.rpow_nonneg hx0.le q
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) 3) hxq)]
  have hcube : (1 + |Real.log x|) ^ 3 ≤ 4 * (1 + |Real.log x| ^ 3) := by
    nlinarith [sq_nonneg (|Real.log x| - 1), abs_nonneg (Real.log x)]
  linarith [mul_le_mul_of_nonneg_right hcube hxq]

private lemma integrableOn_one_add_abs_log_cube_mul_piecewise {p q : ℝ} (hp : -1 < p)
    (hq : q < -1) :
    IntegrableOn (fun x : ℝ ↦ (1 + |Real.log x|) ^ 3 * (if x ≤ 1 then x ^ p else x ^ q))
      (Set.Ioi 0) := by
  have hmeas : Measurable (fun x : ℝ ↦ (1 + |Real.log x|) ^ 3 * (if x ≤ 1 then x ^ p else x ^ q)) :=
    ((measurable_const.add (continuous_abs.measurable.comp Real.measurable_log)).pow_const 3).mul
      (Measurable.ite (measurableSet_le measurable_id measurable_const)
        (measurable_id.pow_const p) (measurable_id.pow_const q))
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt x 1).imp (⟨h, ·⟩) id, fun h ↦ h.elim And.left zero_lt_one.trans⟩
  rw [hunion, integrableOn_union]
  constructor
  · let ε : ℝ := (p + 1) / 6; have hε : 0 < ε := by dsimp only [ε]; linarith
    have hint1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp).1
    have hint2 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (show -1 < p - 3 * ε by dsimp only [ε]; linarith)).1
    refine ((hint1.const_mul 4).add (hint2.const_mul (4 * (ε⁻¹) ^ 3))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 := hx.1; have hx1 := hx.2
    simp only [Pi.add_apply]; rw [ite_eq_left hx1, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (by positivity) 3) (Real.rpow_nonneg hx0.le p))]
    have hcube : (1 + |Real.log x|) ^ 3 ≤ 4 * (1 + |Real.log x| ^ 3) := by
      nlinarith [sq_nonneg (|Real.log x| - 1), abs_nonneg (Real.log x)]
    have hlog3 : |Real.log x| ^ 3 ≤ (ε⁻¹) ^ 3 * x ^ (-(3 * ε)) := by
      simpa using abs_log_pow_le_rpow_of_le_one hx0 hx1 hε 3
    have hxp : x ^ (-(3 * ε)) * x ^ p = x ^ (p - 3 * ε) := by rw [← Real.rpow_add hx0]; ring_nf
    have hcube' : (1 + |Real.log x|) ^ 3 ≤ 4 * (1 + (ε⁻¹) ^ 3 * x ^ (-(3 * ε))) := by
      linarith [hcube, hlog3]
    have hmul := mul_le_mul_of_nonneg_right hcube' (Real.rpow_nonneg hx0.le p)
    have hexp1 : 4 * (1 + (ε⁻¹) ^ 3 * x ^ (-(3 * ε))) * x ^ p =
        4 * x ^ p + 4 * (ε⁻¹) ^ 3 * x ^ (p - 3 * ε) := by
      calc 4 * (1 + (ε⁻¹) ^ 3 * x ^ (-(3 * ε))) * x ^ p
          = 4 * x ^ p + 4 * (ε⁻¹) ^ 3 * (x ^ (-(3 * ε)) * x ^ p) := by ring
        _ = 4 * x ^ p + 4 * (ε⁻¹) ^ 3 * x ^ (p - 3 * ε) := by rw [hxp]
    linarith [hmul, hexp1]
  · let ε : ℝ := (-q - 1) / 6; have hε : 0 < ε := by dsimp only [ε]; linarith
    have hint1 := integrableOn_Ioi_rpow_of_lt hq zero_lt_one
    have hint2 := integrableOn_Ioi_rpow_of_lt (show q + 3 * ε < -1 by dsimp only [ε]; linarith)
      zero_lt_one
    refine ((hint1.const_mul 4).add (hint2.const_mul (4 * (ε⁻¹) ^ 3))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx; have hx0 := zero_lt_one.trans hx1
    simp only [Pi.add_apply]; rw [ite_eq_right hx1.not_ge, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (by positivity) 3) (Real.rpow_nonneg hx0.le q))]
    have hcube : (1 + |Real.log x|) ^ 3 ≤ 4 * (1 + |Real.log x| ^ 3) := by
      nlinarith [sq_nonneg (|Real.log x| - 1), abs_nonneg (Real.log x)]
    have hlog3 : |Real.log x| ^ 3 ≤ (ε⁻¹) ^ 3 * x ^ (3 * ε) := by
      have h1 := abs_log_pow_le_rpow_of_le_one (inv_pos_of_pos hx0) (inv_le_one_of_one_le₀ hx1.le)
        hε 3
      rw [Real.log_inv, abs_neg, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg] at h1
      simpa using h1
    have hxq : x ^ (3 * ε) * x ^ q = x ^ (q + 3 * ε) := by rw [← Real.rpow_add hx0]; ring_nf
    have hcube' : (1 + |Real.log x|) ^ 3 ≤ 4 * (1 + (ε⁻¹) ^ 3 * x ^ (3 * ε)) := by
      linarith [hcube, hlog3]
    have hmul := mul_le_mul_of_nonneg_right hcube' (Real.rpow_nonneg hx0.le q)
    have hexp2 : 4 * (1 + (ε⁻¹) ^ 3 * x ^ (3 * ε)) * x ^ q =
        4 * x ^ q + 4 * (ε⁻¹) ^ 3 * x ^ (q + 3 * ε) := by
      calc 4 * (1 + (ε⁻¹) ^ 3 * x ^ (3 * ε)) * x ^ q
          = 4 * x ^ q + 4 * (ε⁻¹) ^ 3 * (x ^ (3 * ε) * x ^ q) := by ring
        _ = 4 * x ^ q + 4 * (ε⁻¹) ^ 3 * x ^ (q + 3 * ε) := by rw [hxq]
    linarith [hmul, hexp2]

private lemma measurable_toEuclideanCLM_of_entries {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, Measurable (fun x ↦ A x i j)) :
    Measurable (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) := by
  have heq : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) = fun x ↦
      ∑ i : Fin 2, ∑ j : Fin 2,
        A x i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ)) := by
    ext x v k
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      Matrix.toEuclideanCLM_apply_apply]
    fin_cases k <;> simp [Fin.sum_univ_two, Matrix.single, Matrix.mulVec, dotProduct]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (h i j).smul_const _

private lemma integral_toEuclideanCLM_eq {μ : Measure ℝ} {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA_int : Integrable (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) μ)
    (hE_int : ∀ i j, Integrable (fun x ↦ A x i j) μ) :
    ∫ x, Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) ∂μ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (fun i j ↦ ∫ x, A x i j ∂μ) := by
  ext v i
  have h1 := ContinuousLinearMap.integral_comp_comm
    ((llEProj i).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v)) hA_int
  change ((∫ x, Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) ∂μ) v) i =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ ∫ x, A x i j ∂μ) v) i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, PiLp.proj_apply,
    Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, Fin.sum_univ_two] at h1 ⊢
  rw [← h1, integral_add ((hE_int i 0).mul_const _) ((hE_int i 1).mul_const _),
    integral_mul_const, integral_mul_const]

private lemma hasDerivAt_integral_mul_sub_pdf_at_self {p₀ r : ℝ} (hr : 0 < r)
    {s s' f f' : ℝ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hF_meas : ∀ p ∈ Metric.ball p₀ r,
      AEStronglyMeasurable (fun x ↦ s p x * (f p₀ x - f p x)) (volume.restrict (Set.Ioi 0)))
    (hF'_meas : AEStronglyMeasurable (fun x ↦ -(s p₀ x * f' p₀ x)) (volume.restrict (Set.Ioi 0)))
    (hbound_int : IntegrableOn bound (Set.Ioi 0))
    (h_bound : ∀ x > 0, ∀ p ∈ Metric.ball p₀ r,
      |s' p x * (f p₀ x - f p x) - s p x * f' p x| ≤ bound x)
    (h_diff : ∀ x > 0, ∀ p ∈ Metric.ball p₀ r,
      HasDerivAt (fun q ↦ s q x) (s' p x) p ∧ HasDerivAt (fun q ↦ f q x) (f' p x) p) :
    HasDerivAt (fun p ↦ ∫ x in Set.Ioi (0 : ℝ), s p x * (f p₀ x - f p x))
      (-(∫ x in Set.Ioi (0 : ℝ), s p₀ x * f' p₀ x)) p₀ := by
  let F : ℝ → ℝ → ℝ := fun p x ↦ s p x * (f p₀ x - f p x)
  let F' : ℝ → ℝ → ℝ := fun p x ↦ s' p x * (f p₀ x - f p x) - s p x * f' p x
  have hF0_int : Integrable (F p₀) (volume.restrict (Set.Ioi 0)) := by
    simp only [F, sub_self, mul_zero]; exact integrable_zero _ _ _
  have hF'_m0 : AEStronglyMeasurable (F' p₀) (volume.restrict (Set.Ioi 0)) := by
    simpa only [F', sub_self, mul_zero, zero_sub] using hF'_meas
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p₀ hr)
    (by filter_upwards [Metric.ball_mem_nhds p₀ hr] with p hp; exact hF_meas p hp)
    hF0_int hF'_m0
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx p hp ↦ by
      simpa [F', Real.norm_eq_abs] using h_bound x hx p hp)
    hbound_int.integrable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx p hp ↦ by
      obtain ⟨hs, hf⟩ := h_diff x hx p hp
      exact (hs.fun_mul (hf.const_sub (f p₀ x))).congr_deriv (by ring))
  simpa [F, F', integral_neg] using key.2

private lemma popScoreDeriv_at_self_eq_neg_JMat {τ α₀ β₀ r₀ r₁ C₁ C₂ C_u C_raw b₁ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    (hr₀ : 0 < r₀) (hb₁ : 0 < b₁) (hbm : 0 < b₁ + τ * (b₁ - 1))
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂) (hC_u : 0 ≤ C_u) (hC_raw : 0 ≤ C_raw)
    (hball_sub : Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ⊆
      Metric.closedBall !₂[α₀, β₀] r₁)
    (hdom : ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁,
      0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ)
    (hMf_cube_int : Integrable (fun x : ℝ ↦ (1 + |Real.log x|) ^ 3 *
      (C₁ ^ τ * x ^ (τ * min 0 (b₁ - 1)) + C₂ ^ τ))
      (TauCeti.Probability.logLogisticMeasure α₀ β₀))
    (hpt_bd : ∀ x > 0, ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁,
      TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x ≤
        (if x ≤ 1 then C₁ * x ^ (b₁ - 1) else C₂ * x ^ (-b₁ - 1)) ∧
      (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ ≤
        C₁ ^ τ * x ^ (τ * min 0 (b₁ - 1)) + C₂ ^ τ ∧
      |logPdfDerivAlpha (θ 0) (θ 1) x| ≤ C_u * (1 + |Real.log x|) ∧
      |logPdfDerivBeta (θ 0) (θ 1) x| ≤ C_u * (1 + |Real.log x|))
    (hmat_bd : ∀ x > 0, ∀ i j : Fin 2,
      ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁,
        |llRawScoreDerivMat τ (θ 0) (θ 1) x i j| ≤
          C_raw * (1 + |Real.log x|) ^ 3 * (C₁ ^ τ * x ^ (τ * min 0 (b₁ - 1)) + C₂ ^ τ))
    (hscoreVec_int : ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₁,
      Integrable (fun x ↦ llScoreVec τ θ x) (TauCeti.Probability.logLogisticMeasure α₀ β₀))
    (hFD0 : HasFDerivAt (llPopScore τ α₀ β₀) (llPopScoreDeriv τ α₀ β₀ !₂[α₀, β₀]) !₂[α₀, β₀]) :
    llPopScoreDeriv τ α₀ β₀ !₂[α₀, β₀] = Matrix.toEuclideanCLM (𝕜 := ℝ) (-JMat τ α₀ β₀) := by
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα₀ hβ₀
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  let B₁ := Metric.closedBall θ₀ r₁; let μ₀ := TauCeti.Probability.logLogisticMeasure α₀ β₀
  let q : ℝ := τ * min 0 (b₁ - 1)
  let Mf : ℝ → ℝ := fun x ↦ C₁ ^ τ * x ^ q + C₂ ^ τ
  let C_pw : ℝ := max C₁ C₂
  have hq_le : q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ (min_le_left _ _)
  have hC_pw : 0 ≤ C_pw := le_trans hC₁_nn (le_max_left _ _)
  let K_ioi : ℝ := (C_raw + C_u ^ 2) * ((C₁ ^ τ + C₂ ^ τ) * C_pw)
  let B_ioi : ℝ → ℝ := fun x ↦
    (C_raw * (1 + |Real.log x|) ^ 3 * Mf x) * TauCeti.Probability.logLogisticPDFReal α₀ β₀ x +
    K_ioi * ((1 + |Real.log x|) ^ 3 * (if x ≤ 1 then x ^ (q + (b₁ - 1)) else x ^ (-b₁ - 1)))
  have hB_ioi_int : IntegrableOn B_ioi (Set.Ioi 0) := by
    have hp1 : IntegrableOn (fun x ↦ (C_raw * (1 + |Real.log x|) ^ 3 * Mf x) *
        TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) (Set.Ioi 0) :=
      (integrable_logLogisticMeasure_iff _).mp
        (by simpa [mul_assoc] using hMf_cube_int.const_mul C_raw)
    have hqp : -1 < q + (b₁ - 1) := by
      dsimp only [q]; rcases le_or_gt 0 (b₁ - 1) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h.le]; linarith
    exact hp1.add ((integrableOn_one_add_abs_log_cube_mul_piecewise hqp (by linarith)).const_mul
      K_ioi)
  have hB_le : ∀ x > 0, ∀ θ ∈ B₁, ∀ i j : Fin 2, ∀ u v : ℝ,
      |u| ≤ C_u * (1 + |Real.log x|) → |v| ≤ C_u * (1 + |Real.log x|) →
      |llRawScoreDerivMat τ (θ 0) (θ 1) x i j *
          (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
            TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) -
        u * (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ *
          (v * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x)| ≤ B_ioi x := by
    intro x hx θ hθ i j u v hu hv
    have hA : 1 ≤ 1 + |Real.log x| := by linarith [abs_nonneg (Real.log x)]
    have hA23 := pow_le_pow_right₀ hA (show 2 ≤ 3 by norm_num)
    have hf0 := TauCeti.Probability.logLogisticPDFReal_nonneg α₀ β₀ x
    have hfθ := TauCeti.Probability.logLogisticPDFReal_nonneg (θ 0) (θ 1) x
    have hMf0 : 0 ≤ Mf x := add_nonneg (mul_nonneg (Real.rpow_nonneg hC₁_nn τ)
      (Real.rpow_nonneg hx.le q)) (Real.rpow_nonneg hC₂_nn τ)
    have hMf_pdf : Mf x * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x ≤
        (C₁ ^ τ + C₂ ^ τ) * C_pw * (if x ≤ 1 then x ^ (q + (b₁ - 1)) else x ^ (-b₁ - 1)) := by
      have hpdf := (hpt_bd x hx θ hθ).1
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [ite_eq_left hx1] at hpdf ⊢
        have hx1q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 hq_le
        have h1 : Mf x ≤ (C₁ ^ τ + C₂ ^ τ) * x ^ q := by
          dsimp only [Mf]; nlinarith [mul_le_mul_of_nonneg_left hx1q (Real.rpow_nonneg hC₂_nn τ)]
        have h2 : C₁ * x ^ (b₁ - 1) ≤ C_pw * x ^ (b₁ - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _)
        have h3 := mul_le_mul h1 (hpdf.trans h2) hfθ (by positivity)
        rwa [show (C₁ ^ τ + C₂ ^ τ) * x ^ q * (C_pw * x ^ (b₁ - 1)) =
          (C₁ ^ τ + C₂ ^ τ) * C_pw * (x ^ q * x ^ (b₁ - 1)) by ring, ← Real.rpow_add hx] at h3
      · rw [ite_eq_right hx1.not_ge] at hpdf ⊢
        have hx1q := Real.rpow_le_one_of_one_le_of_nonpos hx1.le hq_le
        have h1 : Mf x ≤ C₁ ^ τ + C₂ ^ τ := by
          dsimp only [Mf]; nlinarith [mul_le_mul_of_nonneg_left hx1q (Real.rpow_nonneg hC₁_nn τ)]
        have h2 : C₂ * x ^ (-b₁ - 1) ≤ C_pw * x ^ (-b₁ - 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)
        have h3 := mul_le_mul h1 (hpdf.trans h2) hfθ (by positivity)
        linarith [show (C₁ ^ τ + C₂ ^ τ) * (C_pw * x ^ (-b₁ - 1)) =
          (C₁ ^ τ + C₂ ^ τ) * C_pw * x ^ (-b₁ - 1) by ring]
    have hdiff_le : |TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
        TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x| ≤
        TauCeti.Probability.logLogisticPDFReal α₀ β₀ x +
        TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x := by
      simpa [abs_of_nonneg hf0, abs_of_nonneg hfθ] using abs_sub
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x)
        (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x)
    have ht1 : |llRawScoreDerivMat τ (θ 0) (θ 1) x i j *
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
          TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x)| ≤
        (C_raw * (1 + |Real.log x|) ^ 3 * Mf x) *
          (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x +
            TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) := by
      rw [abs_mul]; exact mul_le_mul (hmat_bd x hx i j θ hθ) hdiff_le (abs_nonneg _) (by positivity)
    have ht2 : |u * (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ *
        (v * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x)| ≤
        C_u ^ 2 * (1 + |Real.log x|) ^ 3 * (Mf x *
          TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) := by
      rw [show u * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x ^ τ *
          (v * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) =
          (u * v) * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x ^ τ *
          TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x by ring,
        abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hfθ τ), abs_of_nonneg hfθ]
      have huv : |u| * |v| ≤ C_u ^ 2 * (1 + |Real.log x|) ^ 3 :=
        (mul_le_mul hu hv (abs_nonneg _) (by positivity)).trans (by
          rw [show C_u * (1 + |Real.log x|) * (C_u * (1 + |Real.log x|)) =
            C_u ^ 2 * (1 + |Real.log x|) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hA23 (sq_nonneg C_u))
      have hprod := mul_le_mul_of_nonneg_right
        (mul_le_mul huv (hpt_bd x hx θ hθ).2.1 (Real.rpow_nonneg hfθ τ) (by positivity)) hfθ
      linarith
    have h3 := mul_le_mul_of_nonneg_left hMf_pdf
      (show 0 ≤ (C_raw + C_u ^ 2) * (1 + |Real.log x|) ^ 3 by positivity)
    have htri := abs_sub
      (llRawScoreDerivMat τ (θ 0) (θ 1) x i j *
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
          TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x))
      (u * (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ *
        (v * TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x))
    dsimp only [B_ioi, K_ioi]; linarith
  -- Line embeddings and score-difference integral formula
  let γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := ![fun a ↦ !₂[a, β₀], fun b ↦ !₂[α₀, b]]
  let p0 : Fin 2 → ℝ := ![α₀, β₀]
  have hγ_ball : ∀ j : Fin 2, ∀ p ∈ Metric.ball (p0 j) r₀, γ j p ∈ B₁ := fun j p hp ↦ by
    refine hball_sub ?_; rw [Metric.mem_ball, dist_eq_norm] at hp ⊢
    fin_cases j
    · have hsq : ‖(!₂[p, β₀] : EuclideanSpace ℝ (Fin 2)) - θ₀‖ ^ 2 = |p - α₀| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θ₀, Real.norm_eq_abs]
      have hnorm : ‖(!₂[p, β₀] : EuclideanSpace ℝ (Fin 2)) - θ₀‖ = |p - α₀| := by
        nlinarith [norm_nonneg ((!₂[p, β₀] : EuclideanSpace ℝ (Fin 2)) - θ₀), abs_nonneg (p - α₀)]
      simpa [γ, p0, θ₀, hnorm, Real.norm_eq_abs] using hp
    · have hsq : ‖(!₂[α₀, p] : EuclideanSpace ℝ (Fin 2)) - θ₀‖ ^ 2 = |p - β₀| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θ₀, Real.norm_eq_abs]
      have hnorm : ‖(!₂[α₀, p] : EuclideanSpace ℝ (Fin 2)) - θ₀‖ = |p - β₀| := by
        nlinarith [norm_nonneg ((!₂[α₀, p] : EuclideanSpace ℝ (Fin 2)) - θ₀), abs_nonneg (p - β₀)]
      simpa [γ, p0, θ₀, hnorm, Real.norm_eq_abs] using hp
  have hγ_deriv : ∀ (j : Fin 2) (p : ℝ),
      HasDerivAt (γ j) (EuclideanSpace.single j 1) p := fun j p ↦ by
    fin_cases j
    · refine ((((hasDerivAt_id p).smul_const !₂[(1 : ℝ), 0]).add_const !₂[0, β₀])
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          ext k; fin_cases k <;> simp [γ])).congr_deriv ?_
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    · refine ((((hasDerivAt_id p).smul_const !₂[(0 : ℝ), 1]).add_const !₂[α₀, 0])
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
          ext k; fin_cases k <;> simp [γ])).congr_deriv ?_
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
  have hpow_self : ∀ x ∈ Set.Ioi (0 : ℝ),
      (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) ^ τ *
          TauCeti.Probability.logLogisticPDFReal α₀ β₀ x =
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) ^ (1 + τ) := fun x hx ↦ by
    rw [Real.rpow_add (TauCeti.Probability.logLogisticPDFReal_pos hα₀ hβ₀ hx), Real.rpow_one,
      mul_comm]
  -- Entrywise identification via 1-D Leibniz rule
  let uFn : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    ![fun θ x ↦ logPdfDerivAlpha (θ 0) (θ 1) x, fun θ x ↦ logPdfDerivBeta (θ 0) (θ 1) x]
  have hentry : ∀ i j : Fin 2, llPopScoreDerivMat τ α₀ β₀ θ₀ i j =
      -(∫ x in Set.Ioi (0 : ℝ), uFn i θ₀ x * uFn j θ₀ x *
        (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) ^ (1 + τ)) := by
    intro i j
    have hγ0 : γ j (p0 j) = θ₀ := by fin_cases j <;> rfl
    have hFDj0 : HasFDerivAt (llPopScore τ α₀ β₀) (llPopScoreDeriv τ α₀ β₀ θ₀) (γ j (p0 j)) := by
      rwa [hγ0]
    have hFDj : HasDerivAt (fun p ↦ (llPopScore τ α₀ β₀ (γ j p)) i)
        (llPopScoreDerivMat τ α₀ β₀ θ₀ i j) (p0 j) := by
      have h1 := (llEProj i).hasFDerivAt.comp_hasDerivAt (p0 j)
        (hFDj0.comp_hasDerivAt (p0 j) (hγ_deriv j (p0 j)))
      refine h1.congr_deriv ?_
      simp [llPopScoreDeriv_def, EuclideanSpace.single]
    have hsub_eq : ∀ p ∈ Metric.ball (p0 j) r₀,
        (llPopScore τ α₀ β₀ (γ j p)) i =
          ∫ x in Set.Ioi (0 : ℝ),
            (uFn i (γ j p) x *
              (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ) *
              (TauCeti.Probability.logLogisticPDFReal ((γ j (p0 j)) 0) ((γ j (p0 j)) 1) x -
                TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) := fun p hp ↦ by
      rw [hγ0]; change (llPopScore τ α₀ β₀ (γ j p)) i =
        ∫ x in Set.Ioi (0 : ℝ), (uFn i (γ j p) x *
          (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ) *
          (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
            TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x)
      have hmem := hγ_ball j p hp
      obtain ⟨h0, h1, hm⟩ := hdom (γ j p) hmem
      have hpowθ : ∀ x ∈ Set.Ioi (0 : ℝ),
          (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ *
              TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x =
            (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ (1 + τ) :=
        fun x hx ↦ by
          rw [Real.rpow_add (TauCeti.Probability.logLogisticPDFReal_pos h0 h1 hx), Real.rpow_one,
            mul_comm]
      fin_cases i
      · dsimp; rw [llPopScore_zero_apply]
        change llPopScoreAlpha τ α₀ β₀ ((γ j p) 0) ((γ j p) 1) =
          ∫ x in Set.Ioi (0 : ℝ), (logPdfDerivAlpha ((γ j p) 0) ((γ j p) 1) x *
            (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ) *
            (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
              TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x)
        have hint1 : Integrable (llRawScoreAlpha τ ((γ j p) 0) ((γ j p) 1)) μ₀ := by
          have hadd := ((llEProj 0).integrable_comp (hscoreVec_int (γ j p) hmem)).add
            (integrable_const (xiAlpha τ ((γ j p) 0) ((γ j p) 1)))
          exact hadd.congr (ae_of_all _ fun x ↦ by
            simp only [Pi.add_apply, PiLp.proj_apply, llScoreVec_zero_apply, sub_add_cancel])
        have hi2 : IntegrableOn (fun x ↦ llRawScoreAlpha τ ((γ j p) 0) ((γ j p) 1) x *
            TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) (Set.Ioi 0) :=
          (integrableOn_logPdfDerivAlpha_mul_rpow h0 h1 hτ hm).congr_fun
            (fun x hx ↦ by rw [llRawScoreAlpha_def, mul_assoc, hpowθ x hx]) measurableSet_Ioi
        have hcongr2 : ∫ x in Set.Ioi (0 : ℝ),
            llRawScoreAlpha τ ((γ j p) 0) ((γ j p) 1) x *
              TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x =
            ∫ x in Set.Ioi (0 : ℝ),
              logPdfDerivAlpha ((γ j p) 0) ((γ j p) 1) x *
                (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ (1 + τ) :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            rw [llRawScoreAlpha_def, mul_assoc, hpowθ x hx]
        rw [llPopScoreAlpha_def, integral_sub hint1 (integrable_const _), integral_const,
          probReal_univ, one_smul, integral_logLogisticMeasure_eq_setIntegral,
          ← integral_logPdfDerivAlpha_mul_rpow h0 h1 hτ hm, ← hcongr2,
          ← integral_sub ((integrable_logLogisticMeasure_iff _).mp hint1).integrable hi2.integrable]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [llRawScoreAlpha_def]; ring
      · dsimp; rw [llPopScore_one_apply]
        change llPopScoreBeta τ α₀ β₀ ((γ j p) 0) ((γ j p) 1) =
          ∫ x in Set.Ioi (0 : ℝ), (logPdfDerivBeta ((γ j p) 0) ((γ j p) 1) x *
            (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ) *
            (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x -
              TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x)
        have hint1 : Integrable (llRawScoreBeta τ ((γ j p) 0) ((γ j p) 1)) μ₀ := by
          have hadd := ((llEProj 1).integrable_comp (hscoreVec_int (γ j p) hmem)).add
            (integrable_const (xiBeta τ ((γ j p) 0) ((γ j p) 1)))
          exact hadd.congr (ae_of_all _ fun x ↦ by
            simp only [Pi.add_apply, PiLp.proj_apply, llScoreVec_one_apply, sub_add_cancel])
        have hi2 : IntegrableOn (fun x ↦ llRawScoreBeta τ ((γ j p) 0) ((γ j p) 1) x *
            TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) (Set.Ioi 0) :=
          (integrableOn_logPdfDerivBeta_mul_rpow h0 h1 hτ hm).congr_fun
            (fun x hx ↦ by rw [llRawScoreBeta_def, mul_assoc, hpowθ x hx]) measurableSet_Ioi
        have hcongr2 : ∫ x in Set.Ioi (0 : ℝ),
            llRawScoreBeta τ ((γ j p) 0) ((γ j p) 1) x *
              TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x =
            ∫ x in Set.Ioi (0 : ℝ),
              logPdfDerivBeta ((γ j p) 0) ((γ j p) 1) x *
                (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ (1 + τ) :=
          setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            rw [llRawScoreBeta_def, mul_assoc, hpowθ x hx]
        rw [llPopScoreBeta_def, integral_sub hint1 (integrable_const _), integral_const,
          probReal_univ, one_smul, integral_logLogisticMeasure_eq_setIntegral,
          ← integral_logPdfDerivBeta_mul_rpow h0 h1 hτ hm, ← hcongr2,
          ← integral_sub ((integrable_logLogisticMeasure_iff _).mp hint1).integrable hi2.integrable]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [llRawScoreBeta_def]; ring
    have hu_meas : ∀ (k : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)), Measurable (uFn k θ) :=
      fun k θ ↦ by
      fin_cases k
      · change Measurable (logPdfDerivAlpha (θ 0) (θ 1))
        rw [show logPdfDerivAlpha (θ 0) (θ 1) = _ from funext (logPdfDerivAlpha_def (θ 0) (θ 1))]
        fun_prop
      · change Measurable (logPdfDerivBeta (θ 0) (θ 1))
        rw [show logPdfDerivBeta (θ 0) (θ 1) = _ from funext (logPdfDerivBeta_def (θ 0) (θ 1))]
        fun_prop
    have hd2 := hasDerivAt_integral_mul_sub_pdf_at_self hr₀
      (s := fun p x ↦ uFn i (γ j p) x *
        (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ)
      (s' := fun p x ↦ llRawScoreDerivMat τ ((γ j p) 0) ((γ j p) 1) x i j)
      (f := fun p x ↦ TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x)
      (f' := fun p x ↦ uFn j (γ j p) x *
        TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x)
      (bound := B_ioi)
      (fun p _ ↦ (((hu_meas i (γ j p)).mul ((TauCeti.Probability.measurable_logLogisticPDFReal
        ((γ j p) 0) ((γ j p) 1)).pow_const τ)).mul
        ((TauCeti.Probability.measurable_logLogisticPDFReal ((γ j (p0 j)) 0) ((γ j (p0 j)) 1)).sub
          (TauCeti.Probability.measurable_logLogisticPDFReal ((γ j p) 0)
            ((γ j p) 1)))).aestronglyMeasurable)
      (((hu_meas i (γ j (p0 j))).mul
        ((TauCeti.Probability.measurable_logLogisticPDFReal _ _).pow_const
        τ)).mul ((hu_meas j (γ j (p0 j))).mul
          (TauCeti.Probability.measurable_logLogisticPDFReal _ _))).neg.aestronglyMeasurable
      hB_ioi_int
      (fun x hx p hp ↦ by
        have hmem := hγ_ball j p hp
        obtain ⟨_, _, hu1, hu2⟩ := hpt_bd x hx (γ j p) hmem
        have hui : |uFn i (γ j p) x| ≤ C_u * (1 + |Real.log x|) := by
          fin_cases i; exacts [hu1, hu2]
        have huj : |uFn j (γ j p) x| ≤ C_u * (1 + |Real.log x|) := by
          fin_cases j; exacts [hu1, hu2]
        have h := hB_le x hx (γ j p) hmem i j (uFn i (γ j p) x) (uFn j (γ j p) x) hui huj
        rwa [hγ0])
      (fun x hx p hp ↦ by
        obtain ⟨h0, h1, _⟩ := hdom (γ j p) (hγ_ball j p hp)
        have hraw := ((llEProj i).hasFDerivAt.comp_hasDerivAt p
          ((hasFDerivAt_llRawScoreVec (τ := τ) h0 h1 hx).comp_hasDerivAt p (hγ_deriv j p)))
        refine ⟨?_, ?_⟩
        · refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
            fin_cases i <;> simp [uFn, llRawScoreAlpha_def, llRawScoreBeta_def])).congr_deriv ?_
          simp [EuclideanSpace.single]
        · fin_cases j
          · exact hasDerivAt_logLogisticPDFReal_alpha (by simpa [γ] using h0) hβ₀ hx
          · exact hasDerivAt_logLogisticPDFReal_beta hα₀ (by simpa [γ] using h1) hx)
    have hev : (fun p ↦ (llPopScore τ α₀ β₀ (γ j p)) i) =ᶠ[𝓝 (p0 j)]
        fun p ↦ ∫ x in Set.Ioi (0 : ℝ),
          (uFn i (γ j p) x *
            (TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) ^ τ) *
            (TauCeti.Probability.logLogisticPDFReal ((γ j (p0 j)) 0) ((γ j (p0 j)) 1) x -
              TauCeti.Probability.logLogisticPDFReal ((γ j p) 0) ((γ j p) 1) x) := by
      filter_upwards [Metric.ball_mem_nhds (p0 j) hr₀] with p hp; exact hsub_eq p hp
    have heq := (hFDj.congr_of_eventuallyEq hev.symm).unique hd2
    rw [heq]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hγ0]; change uFn i θ₀ x * (TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) ^ τ *
      (uFn j θ₀ x * TauCeti.Probability.logLogisticPDFReal α₀ β₀ x) = _
    rw [← hpow_self x hx]; ring
  rw [llPopScoreDeriv_def]; congr 1
  ext i j; fin_cases i <;> fin_cases j
  · change llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0 = -JMat τ α₀ β₀ 0 0
    rw [hentry 0 0, JMat_zero_zero, J11_eq_integral hα₀ hβ₀ hτ hmom]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [uFn, θ₀, sq]
  · change llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1 = -JMat τ α₀ β₀ 0 1
    rw [hentry 0 1, JMat_zero_one, J12_eq_integral hα₀ hβ₀ hτ hmom]; rfl
  · change llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0 = -JMat τ α₀ β₀ 1 0
    rw [hentry 1 0, JMat_one_zero, J12_eq_integral hα₀ hβ₀ hτ hmom]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [uFn, θ₀, mul_comm]
  · change llPopScoreDerivMat τ α₀ β₀ θ₀ 1 1 = -JMat τ α₀ β₀ 1 1
    rw [hentry 1 1, JMat_one_one, J22_eq_integral hα₀ hβ₀ hτ hmom]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [uFn, θ₀, sq]

/-- **Master Local Regularity and Envelope Theorem**: near any valid parameter `θ₀ = (α₀, β₀)`
with `dpdMomentCondition β₀ τ`, there is a closed ball `B = Metric.closedBall θ₀ r₀` (`r₀ > 0`)
and measurable nonnegative `logLogisticMeasure α₀ β₀`-integrable envelopes `env₀, env₁` such that:
1. every `θ ∈ B` lies in the positive quadrant with `dpdMomentCondition (θ 1) τ` and cross-moment
   condition `0 < β₀ + τ * (θ 1 - 1)`;
2. the empirical objective summand (`f_θ(x)^τ` for `τ > 0`, `log f_θ(x)` for `τ = 0`) is
   Lipschitz on `B` with envelope `env₀`;
3. `llScoreVec τ · x` has Fréchet derivative `llScoreDeriv τ θ x` for all `x > 0` and `θ ∈ B`,
   uniformly bounded and Lipschitz on `B` (both in operator norm and entrywise) with envelope
   `env₁`;
4. `llPopScore τ α₀ β₀` is `C¹` on `B` with continuous derivative `llPopScoreDeriv τ α₀ β₀`
   satisfying `llPopScoreDeriv τ α₀ β₀ !₂[α₀, β₀] = Matrix.toEuclideanCLM (𝕜 := ℝ) (-JMat τ α₀ β₀)`.
-/
theorem exists_ball_logLogistic_regularity {τ α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ) :
    ∃ r₀ > 0, ∃ env₀ env₁ : ℝ → ℝ,
      let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
      let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall θ₀ r₀
      let μ₀ : Measure ℝ := TauCeti.Probability.logLogisticMeasure α₀ β₀
      (∀ θ ∈ B, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1)) ∧
      Measurable env₀ ∧ (∀ x, 0 ≤ env₀ x) ∧ Integrable env₀ μ₀ ∧
      (0 < τ → ∀ x, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
        |(TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) ^ τ -
          (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x) ^ τ| ≤
            env₀ x * dist θ₁ θ₂) ∧
      (τ = 0 → ∀ x, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
        |Real.log (TauCeti.Probability.logLogisticPDFReal (θ₁ 0) (θ₁ 1) x) -
          Real.log (TauCeti.Probability.logLogisticPDFReal (θ₂ 0) (θ₂ 1) x)| ≤
            env₀ x * dist θ₁ θ₂) ∧
      Measurable env₁ ∧ (∀ x, 0 ≤ env₁ x) ∧ Integrable env₁ μ₀ ∧
      (∀ θ ∈ B, ∀ i j : Fin 2, Measurable (fun x ↦ llScoreDerivMat τ θ x i j)) ∧
      (∀ θ ∈ B, ∀ x > 0, HasFDerivAt (fun p ↦ llScoreVec τ p x) (llScoreDeriv τ θ x) θ) ∧
      (∀ θ ∈ B, ∀ x, ‖llScoreDeriv τ θ x‖ ≤ env₁ x) ∧
      (∀ θ₁ ∈ B, ∀ θ₂ ∈ B, ∀ x, ‖llScoreDeriv τ θ₁ x - llScoreDeriv τ θ₂ x‖ ≤
        env₁ x * dist θ₁ θ₂) ∧
      (∀ i j : Fin 2, ∀ x, ∀ θ₁ ∈ B, ∀ θ₂ ∈ B,
        |llScoreDerivMat τ θ₁ x i j - llScoreDerivMat τ θ₂ x i j| ≤ env₁ x * dist θ₁ θ₂) ∧
      (∀ θ ∈ B, HasFDerivAt (llPopScore τ α₀ β₀) (llPopScoreDeriv τ α₀ β₀ θ) θ) ∧
      ContinuousOn (llPopScoreDeriv τ α₀ β₀) B ∧
      llPopScoreDeriv τ α₀ β₀ θ₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) (-JMat τ α₀ β₀) := by
  have := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure hα₀ hβ₀
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  let μ₀ := TauCeti.Probability.logLogisticMeasure α₀ β₀
  have hm_pos : 0 < β₀ + τ * (β₀ - 1) := by
    have : β₀ * (1 + τ - τ / β₀) = β₀ + τ * (β₀ - 1) := by field_simp [hβ₀.ne']; ring
    linarith [mul_pos hβ₀ ((dpdMomentCondition_iff β₀ τ).mp hmom)]
  let r₁ := min (min (α₀ / 2) (β₀ / 2)) ((β₀ + τ * (β₀ - 1)) / (2 * (1 + τ)))
  have hr₁ : 0 < r₁ :=
    lt_min (lt_min (half_pos hα₀) (half_pos hβ₀)) (div_pos hm_pos (by positivity))
  let r₀ := r₁ / 2; have hr₀ : 0 < r₀ := half_pos hr₁
  let B₁ := Metric.closedBall θ₀ r₁; let B := Metric.closedBall θ₀ r₀
  have hB_sub : B ⊆ B₁ := Metric.closedBall_subset_closedBall (by dsimp only [r₀]; linarith)
  have hball_sub : ∀ θ ∈ B, Metric.ball θ r₀ ⊆ B₁ := fun θ hθ p hp ↦ by
    rw [Metric.mem_closedBall] at hθ ⊢; rw [Metric.mem_ball] at hp
    calc dist p θ₀ ≤ dist p θ + dist θ θ₀ := dist_triangle _ _ _
      _ ≤ r₀ + r₀ := add_le_add hp.le hθ
      _ = r₁ := by dsimp only [r₀]; ring
  let a₁ := α₀ - r₁; let a₂ := α₀ + r₁; let b₁ := β₀ - r₁; let b₂ := β₀ + r₁
  have ha₁ : 0 < a₁ := by
    have : r₁ ≤ α₀ / 2 := (min_le_left _ _).trans (min_le_left _ _); dsimp only [a₁]; linarith
  have hb₁ : 0 < b₁ := by
    have : r₁ ≤ β₀ / 2 := (min_le_left _ _).trans (min_le_right _ _); dsimp only [b₁]; linarith
  have hbm : 0 < b₁ + τ * (b₁ - 1) := by
    have h1τ : (0 : ℝ) < 1 + τ := by linarith
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right (min (α₀ / 2) (β₀ / 2)) ((β₀ + τ * (β₀ - 1)) / (2 * (1 + τ)))) h1τ.le
    have : (1 + τ) * ((β₀ + τ * (β₀ - 1)) / (2 * (1 + τ))) = (β₀ + τ * (β₀ - 1)) / 2 := by
      field_simp [h1τ.ne']
    dsimp only [b₁, r₁] at hmul ⊢; linarith
  have hbox : ∀ θ ∈ B₁, a₁ ≤ θ 0 ∧ θ 0 ≤ a₂ ∧ b₁ ≤ θ 1 ∧ θ 1 ≤ b₂ := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ
    have h0 := abs_le.mp (show |θ 0 - α₀| ≤ r₁ by
      simpa [θ₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (θ - θ₀) 0).trans hθ)
    have h1 := abs_le.mp (show |θ 1 - β₀| ≤ r₁ by
      simpa [θ₀, Real.norm_eq_abs] using (PiLp.norm_apply_le (θ - θ₀) 1).trans hθ)
    exact ⟨by dsimp only [a₁]; linarith, by dsimp only [a₂]; linarith,
      by dsimp only [b₁]; linarith, by dsimp only [b₂]; linarith⟩
  have hdom : ∀ θ ∈ B₁, 0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1) :=
    fun θ hθ ↦ by
      obtain ⟨h0l, _, h1l, _⟩ := hbox θ hθ
      have h0 := ha₁.trans_le h0l; have h1 := hb₁.trans_le h1l
      have hmulτ : τ * (b₁ - 1) ≤ τ * (θ 1 - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right h1l 1) hτ
      have hb1_le : b₁ ≤ β₀ := by dsimp only [b₁]; linarith
      have hpos1 : 0 < θ 1 + τ * (θ 1 - 1) := by linarith [hbm, hmulτ]
      have hpos2 : 0 < β₀ + τ * (θ 1 - 1) := by linarith [hbm, hmulτ, hb1_le]
      refine ⟨h0, h1, ?_, hpos2⟩
      rw [dpdMomentCondition_iff]
      have : (θ 1 + τ * (θ 1 - 1)) / θ 1 = 1 + τ - τ / θ 1 := by field_simp [h1.ne']; ring
      linarith [div_pos hpos1 h1]
  obtain ⟨C_u, hC_u, C_raw, hC_raw, hpt_bd, hlip_bd, hmat_bd⟩ :=
    rawScoreDerivMat_box_lip (B := B₁) ha₁ (by dsimp only [a₁, a₂]; linarith) hb₁
      (by dsimp only [b₁, b₂]; linarith) hτ (convex_closedBall θ₀ r₁) hbox
  let C₁ := b₂ / min 1 a₁ ^ b₂; let C₂ := b₂ * max 1 a₂ ^ b₂; let q := τ * min 0 (b₁ - 1)
  let Mf : ℝ → ℝ := fun x ↦ C₁ ^ τ * x ^ q + C₂ ^ τ
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (by dsimp only [b₂]; linarith)
    (Real.rpow_nonneg (lt_min one_pos ha₁).le _)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by dsimp only [b₂]; linarith)
    (Real.rpow_nonneg (lt_max_of_lt_left one_pos).le _)
  have hMf_nn : ∀ x > 0, 0 ≤ Mf x := fun x hx ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg hC₁_nn τ) (Real.rpow_nonneg hx.le q))
      (Real.rpow_nonneg hC₂_nn τ)
  have hq_abs : |q| < β₀ := by
    change |τ * min 0 (b₁ - 1)| < β₀
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hτ (min_le_left _ _))]
    rcases le_or_gt 0 (b₁ - 1) with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1.le]
      have hb1_le : b₁ ≤ β₀ := by dsimp only [b₁]; linarith
      linarith [hbm]
  have hMf_cube_int : Integrable (fun x : ℝ ↦ (1 + |Real.log x|) ^ 3 * Mf x) μ₀ := by
    have h1 := integrable_one_add_abs_log_cube_mul_rpow hα₀ hβ₀ hq_abs
    have h0 := integrable_one_add_abs_log_cube_mul_rpow hα₀ hβ₀ (q := 0) (by simpa using hβ₀)
    refine ((h1.const_mul (C₁ ^ τ)).add (h0.const_mul (C₂ ^ τ))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Mf, Real.rpow_zero, mul_one]; ring
  obtain ⟨hxi_diff, C_xi, hC_xi, hxi_bd, hxi_lip⟩ := exists_bound_lip_xiDeriv hτ (θ₀ := θ₀)
    (r₁ := r₁) (fun θ hθ ↦ ⟨(hdom θ hθ).1, (hdom θ hθ).2.1, (hdom θ hθ).2.2.1⟩)
  let c₀ := max (2 * C_u) (2 * τ * C_u)
  have hc₀ : 0 ≤ c₀ := le_trans (by positivity) (le_max_left _ _)
  let env₀ : ℝ → ℝ := fun x ↦ if 0 < x then c₀ * (1 + |Real.log x|) ^ 3 * (Mf x + 1) else 0
  let env₁ : ℝ → ℝ := fun x ↦ if 0 < x then 2 * C_raw * (1 + |Real.log x|) ^ 3 * Mf x + C_xi else 0
  have henv₀_meas : Measurable env₀ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have henv₁_meas : Measurable env₁ :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  have henv₀_nn : ∀ x, 0 ≤ env₀ x := fun x ↦ by
    dsimp only [env₀]; split_ifs with hx; · have := hMf_nn x hx; positivity
    · exact le_rfl
  have henv₁_nn : ∀ x, 0 ≤ env₁ x := fun x ↦ by
    dsimp only [env₁]; split_ifs with hx; · have := hMf_nn x hx; positivity
    · exact le_rfl
  have henv₀_int : Integrable env₀ μ₀ := by
    have h1 := integrable_one_add_abs_log_cube_mul_rpow hα₀ hβ₀ (q := 0) (by simpa using hβ₀)
    refine ((hMf_cube_int.add (by simpa [Real.rpow_zero, mul_one] using h1)).const_mul c₀).congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
    have hx0 : 0 < x := hx
    simp only [Pi.add_apply]; dsimp only [env₀]; rw [ite_eq_left hx0]; ring
  have henv₁_int : Integrable env₁ μ₀ := by
    refine ((hMf_cube_int.const_mul (2 * C_raw)).add (integrable_const C_xi)).congr ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
    have hx0 : 0 < x := hx
    simp only [Pi.add_apply]; dsimp only [env₁]; rw [ite_eq_left hx0]; ring
  have hscore_diff : ∀ θ ∈ B₁, ∀ x > 0,
      HasFDerivAt (fun p ↦ llScoreVec τ p x) (llScoreDeriv τ θ x) θ := fun θ hθ x hx ↦ by
    have hsub := (hasFDerivAt_llRawScoreVec (τ := τ) (hdom θ hθ).1 (hdom θ hθ).2.1 hx).fun_sub
      (hxi_diff θ hθ)
    rw [show (fun p ↦ llScoreVec τ p x) = fun p ↦ !₂[llRawScoreAlpha τ (p 0) (p 1) x,
      llRawScoreBeta τ (p 0) (p 1) x] - xiVec τ (p 0) (p 1) by
      ext p i; fin_cases i <;> simp [llScoreVec_def, xiVec_def]]
    refine hsub.congr_fderiv ?_
    rw [llScoreDeriv_def, llScoreDerivMat_def, ite_eq_left hx, map_sub,
      StarAlgEquiv.apply_symm_apply]
  have hscore_bd : ∀ θ ∈ B₁, ∀ x, ‖llScoreDeriv τ θ x‖ ≤ env₁ x := fun θ hθ x ↦ by
    by_cases hx : 0 < x
    · rw [llScoreDeriv_def, llScoreDerivMat_def, ite_eq_left hx, map_sub,
        StarAlgEquiv.apply_symm_apply]
      have h1 := norm_toEuclideanCLM_le_two_mul (by have := hMf_nn x hx; positivity)
        (fun i j ↦ (hmat_bd x hx i j).1 θ hθ)
      dsimp only [env₁]; rw [ite_eq_left hx]
      linarith [norm_sub_le (Matrix.toEuclideanCLM (𝕜 := ℝ) (llRawScoreDerivMat τ (θ 0) (θ 1) x))
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ), hxi_bd θ hθ]
    · rw [llScoreDeriv_def, llScoreDerivMat_def, ite_eq_right hx, map_zero, norm_zero]
      exact henv₁_nn x
  have hscore_lip : ∀ θ₁ ∈ B₁, ∀ θ₂ ∈ B₁, ∀ x,
      ‖llScoreDeriv τ θ₁ x - llScoreDeriv τ θ₂ x‖ ≤ env₁ x * dist θ₁ θ₂ := fun θ₁ h₁ θ₂ h₂ x ↦ by
    by_cases hx : 0 < x
    · rw [llScoreDeriv_def, llScoreDeriv_def, llScoreDerivMat_def, llScoreDerivMat_def,
        ite_eq_left hx, ite_eq_left hx, map_sub, map_sub, StarAlgEquiv.apply_symm_apply,
        StarAlgEquiv.apply_symm_apply]
      set R₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) (llRawScoreDerivMat τ (θ₁ 0) (θ₁ 1) x)
      set R₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (llRawScoreDerivMat τ (θ₂ 0) (θ₂ 1) x)
      have hR : ‖R₁ - R₂‖ ≤ 2 * (C_raw * (1 + |Real.log x|) ^ 3 * Mf x * dist θ₁ θ₂) := by
        rw [show R₁ - R₂ = Matrix.toEuclideanCLM (𝕜 := ℝ)
          (llRawScoreDerivMat τ (θ₁ 0) (θ₁ 1) x - llRawScoreDerivMat τ (θ₂ 0) (θ₂ 1) x) from
          (map_sub _ _ _).symm]
        exact norm_toEuclideanCLM_le_two_mul (by have := hMf_nn x hx; positivity)
          (fun i j ↦ (hmat_bd x hx i j).2 θ₁ h₁ θ₂ h₂)
      have htri : ‖(R₁ - fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₁) -
          (R₂ - fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₂)‖ ≤
          ‖R₁ - R₂‖ + ‖fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₁ -
            fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₂‖ := by
        rw [show (R₁ - fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₁) -
          (R₂ - fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₂) = (R₁ - R₂) -
          (fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₁ - fderiv ℝ (fun p ↦ xiVec τ (p 0) (p 1)) θ₂)
          by abel]
        exact norm_sub_le _ _
      dsimp only [env₁]; rw [ite_eq_left hx]; linarith [hxi_lip θ₁ h₁ θ₂ h₂]
    · rw [llScoreDeriv_def, llScoreDeriv_def, llScoreDerivMat_def, llScoreDerivMat_def,
        ite_eq_right hx, ite_eq_right hx, map_zero, sub_self, norm_zero]
      exact mul_nonneg (henv₁_nn x) dist_nonneg
  have hscoreMat_meas : ∀ θ ∈ B₁, ∀ i j : Fin 2,
      Measurable (fun x ↦ llScoreDerivMat τ θ x i j) := by
    intro θ _ i j
    have hraw_m : Measurable (fun x ↦ llRawScoreDerivMat τ (θ 0) (θ 1) x i j) := by
      have hm2 : Measurable (fun x : ℝ ↦ Real.sigmoid (θ 1 * Real.log (x / θ 0))) := by
        simp only [Real.sigmoid_def]; fun_prop
      have hm3 := (TauCeti.Probability.measurable_logLogisticPDFReal (θ 0) (θ 1)).pow_const τ
      fin_cases i <;> fin_cases j <;> simp only [llRawScoreDerivMat_def, Matrix.of_apply] <;>
        fun_prop
    rw [show (fun x ↦ llScoreDerivMat τ θ x i j) = fun x ↦ if 0 < x then
      llRawScoreDerivMat τ (θ 0) (θ 1) x i j - ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ xiVec τ (p 0) (p 1)) θ)) i j else 0 from
      funext fun x ↦ by rw [llScoreDerivMat_def]; split_ifs <;> rfl]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hraw_m.sub measurable_const) measurable_const
  have hscoreDeriv_int' : ∀ θ ∈ B₁,
      Integrable (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (llScoreDerivMat τ θ x)) μ₀ :=
    fun θ hθ ↦ henv₁_int.mono'
      (measurable_toEuclideanCLM_of_entries (hscoreMat_meas θ hθ)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [← llScoreDeriv_def]; exact hscore_bd θ hθ x)
  have hscoreDeriv_int : ∀ θ ∈ B₁, Integrable (fun x ↦ llScoreDeriv τ θ x) μ₀ := fun θ hθ ↦ by
    simpa only [llScoreDeriv_def] using hscoreDeriv_int' θ hθ
  have hscoreMat_int : ∀ θ ∈ B₁, ∀ i j : Fin 2, Integrable (fun x ↦ llScoreDerivMat τ θ x i j) μ₀ :=
    fun θ hθ i j ↦ henv₁_int.mono' (hscoreMat_meas θ hθ i j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_entry_le_norm_toEuclideanCLM _ i j).trans
          (by rw [← llScoreDeriv_def]; exact hscore_bd θ hθ x))
  have hscoreVec_meas : ∀ θ : EuclideanSpace ℝ (Fin 2), Measurable (fun x ↦ llScoreVec τ θ x) := by
    intro θ
    have hA : Measurable (fun x ↦ llRawScoreAlpha τ (θ 0) (θ 1) x - xiAlpha τ (θ 0) (θ 1)) := by
      simp only [llRawScoreAlpha_def]
      have hm1 : Measurable (logPdfDerivAlpha (θ 0) (θ 1)) := by
        rw [show logPdfDerivAlpha (θ 0) (θ 1) = _ from funext (logPdfDerivAlpha_def _ _)]; fun_prop
      have hm2 := (TauCeti.Probability.measurable_logLogisticPDFReal (θ 0) (θ 1)).pow_const τ
      exact (hm1.mul hm2).sub measurable_const
    have hB : Measurable (fun x ↦ llRawScoreBeta τ (θ 0) (θ 1) x - xiBeta τ (θ 0) (θ 1)) := by
      simp only [llRawScoreBeta_def]
      have hm1 : Measurable (logPdfDerivBeta (θ 0) (θ 1)) := by
        rw [show logPdfDerivBeta (θ 0) (θ 1) = _ from funext (logPdfDerivBeta_def _ _)]; fun_prop
      have hm2 := (TauCeti.Probability.measurable_logLogisticPDFReal (θ 0) (θ 1)).pow_const τ
      exact (hm1.mul hm2).sub measurable_const
    simp only [llScoreVec_def]
    exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exacts [hA, hB])
  have hscoreVec_int : ∀ θ ∈ B₁, Integrable (fun x ↦ llScoreVec τ θ x) μ₀ := fun θ hθ ↦ by
    refine ((hMf_cube_int.const_mul (2 * C_u)).add
      (integrable_const (|xiAlpha τ (θ 0) (θ 1)| + |xiBeta τ (θ 0) (θ 1)|))).mono'
      (hscoreVec_meas θ).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀] with x hx
    have hx0 : 0 < x := hx; obtain ⟨_, hfbd, hu1, hu2⟩ := hpt_bd x hx0 θ hθ
    have hA13 : 1 + |Real.log x| ≤ (1 + |Real.log x|) ^ 3 := by
      simpa using pow_le_pow_right₀
        (show 1 ≤ 1 + |Real.log x| by linarith [abs_nonneg (Real.log x)])
        (show 1 ≤ 3 by norm_num)
    have hfnn := Real.rpow_nonneg (TauCeti.Probability.logLogisticPDFReal_nonneg (θ 0) (θ 1) x) τ
    have hMf0 := hMf_nn x hx0
    have hnorm : ‖llScoreVec τ θ x‖ ≤ |llScoreVec τ θ x 0| + |llScoreVec τ θ x 1| := by
      have hsq : ‖llScoreVec τ θ x‖ ^ 2 = |llScoreVec τ θ x 0| ^ 2 + |llScoreVec τ θ x 1| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (llScoreVec τ θ x), abs_nonneg (llScoreVec τ θ x 0),
        abs_nonneg (llScoreVec τ θ x 1)]
    have hc : ∀ (u ξ : ℝ), |u| ≤ C_u * (1 + |Real.log x|) →
        |u * (TauCeti.Probability.logLogisticPDFReal (θ 0) (θ 1) x) ^ τ - ξ| ≤
          C_u * (1 + |Real.log x|) ^ 3 * Mf x + |ξ| := fun u ξ hu ↦
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_nonneg hfnn]
        have h1 := mul_le_mul hu hfbd hfnn (by positivity)
        have h2 : C_u * (1 + |Real.log x|) * Mf x ≤ C_u * (1 + |Real.log x|) ^ 3 * Mf x := by gcongr
        linarith)
    rw [llScoreVec_zero_apply, llScoreVec_one_apply, llRawScoreAlpha_def,
      llRawScoreBeta_def] at hnorm
    simp only [Pi.add_apply]; linarith [hc _ (xiAlpha τ (θ 0) (θ 1)) hu1,
      hc _ (xiBeta τ (θ 0) (θ 1)) hu2]
  have hpop_eq_int : ∀ θ ∈ B₁, llPopScore τ α₀ β₀ θ = ∫ x, llScoreVec τ θ x ∂μ₀ := fun θ hθ ↦ by
    ext i; have hi := ContinuousLinearMap.integral_comp_comm (llEProj i) (hscoreVec_int θ hθ)
    fin_cases i <;> simpa [llPopScore_def, llPopScoreAlpha_def, llPopScoreBeta_def,
      llScoreVec_def, μ₀] using hi
  have hpop_fderiv : ∀ θ ∈ B, HasFDerivAt (llPopScore τ α₀ β₀) (llPopScoreDeriv τ α₀ β₀ θ) θ := by
    intro θ hθ; have hsub := hball_sub θ hθ
    have hmeas_d : AEStronglyMeasurable (fun x ↦ llScoreDeriv τ θ x) μ₀ := by
      rw [funext (llScoreDeriv_def τ θ)]
      exact (measurable_toEuclideanCLM_of_entries
        (hscoreMat_meas θ (hB_sub hθ))).aestronglyMeasurable
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds θ hr₀)
      (Filter.Eventually.of_forall fun p ↦ (hscoreVec_meas p).aestronglyMeasurable)
      (hscoreVec_int θ (hB_sub hθ)) hmeas_d
      (ae_of_all _ fun x p hp ↦ hscore_bd p (hsub hp) x) henv₁_int
      ((TauCeti.Probability.ae_mem_Ioi_logLogisticMeasure α₀ β₀).mono fun x hx p hp ↦
        hscore_diff p (hsub hp) x hx)
    refine (hd.congr_of_eventuallyEq (by
      filter_upwards [Metric.ball_mem_nhds θ hr₀] with p hp; exact hpop_eq_int p (hsub hp)))
      |>.congr_fderiv ?_
    rw [llPopScoreDeriv_def, llPopScoreDerivMat_def]
    simpa only [llScoreDeriv_def] using
      integral_toEuclideanCLM_eq (hscoreDeriv_int' θ (hB_sub hθ)) (hscoreMat_int θ (hB_sub hθ))
  have hpop_cont : ContinuousOn (llPopScoreDeriv τ α₀ β₀) B := by
    let L_pop := ∫ x, env₁ x ∂μ₀; have hL_nn : 0 ≤ L_pop := integral_nonneg henv₁_nn
    rw [Metric.continuousOn_iff]; intro θ hθ ε hε
    refine ⟨ε / (L_pop + 1), div_pos hε (by linarith), fun θ' hθ' hdist ↦ ?_⟩
    have he := fun p hp ↦ (integral_toEuclideanCLM_eq (hscoreDeriv_int' p (hB_sub hp))
      (hscoreMat_int p (hB_sub hp))).symm
    rw [dist_eq_norm, llPopScoreDeriv_def, llPopScoreDeriv_def, llPopScoreDerivMat_def,
      llPopScoreDerivMat_def, he θ' hθ', he θ hθ]
    simp only [← llScoreDeriv_def]
    rw [← integral_sub (hscoreDeriv_int θ' (hB_sub hθ')) (hscoreDeriv_int θ (hB_sub hθ))]
    have h1 := (norm_integral_le_integral_norm _).trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (henv₁_int.mul_const _)
        (ae_of_all _ fun x ↦ hscore_lip θ' (hB_sub hθ') θ (hB_sub hθ) x)).trans_eq
        (integral_mul_const _ _))
    calc ‖∫ x, (llScoreDeriv τ θ' x - llScoreDeriv τ θ x) ∂μ₀‖ ≤ L_pop * dist θ' θ := h1
      _ ≤ (L_pop + 1) * dist θ' θ := by gcongr; linarith
      _ < (L_pop + 1) * (ε / (L_pop + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hpop_at_self := popScoreDeriv_at_self_eq_neg_JMat hα₀ hβ₀ hτ hmom hr₀ hb₁ hbm hC₁_nn hC₂_nn
    hC_u hC_raw (hball_sub θ₀ (Metric.mem_closedBall_self hr₀.le))
    (fun θ hθ ↦ ⟨(hdom θ hθ).1, (hdom θ hθ).2.1, (hdom θ hθ).2.2.1⟩) hMf_cube_int hpt_bd
    (fun x hx i j θ hθ ↦ (hmat_bd x hx i j).1 θ hθ) hscoreVec_int
    (hpop_fderiv θ₀ (Metric.mem_closedBall_self hr₀.le))
  refine ⟨r₀, hr₀, env₀, env₁, fun θ hθ ↦ hdom θ (hB_sub hθ), henv₀_meas, henv₀_nn, henv₀_int,
    fun hτpos x θ₁ h₁ θ₂ h₂ ↦ ?_, fun _ x θ₁ h₁ θ₂ h₂ ↦ ?_, henv₁_meas, henv₁_nn, henv₁_int,
    fun θ hθ i j ↦ hscoreMat_meas θ (hB_sub hθ) i j,
    fun θ hθ x hx ↦ hscore_diff θ (hB_sub hθ) x hx, fun θ hθ x ↦ hscore_bd θ (hB_sub hθ) x,
    fun θ₁ h₁ θ₂ h₂ x ↦ hscore_lip θ₁ (hB_sub h₁) θ₂ (hB_sub h₂) x,
    fun i j x θ₁ h₁ θ₂ h₂ ↦ ?_, hpop_fderiv, hpop_cont, hpop_at_self⟩
  · by_cases hx : 0 < x
    · have hA13 : 1 + |Real.log x| ≤ (1 + |Real.log x|) ^ 3 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1 + |Real.log x| by
          linarith [abs_nonneg (Real.log x)]) (show 1 ≤ 3 by norm_num)
      have h1 : 2 * τ * C_u * (1 + |Real.log x|) * Mf x ≤
          c₀ * (1 + |Real.log x|) ^ 3 * (Mf x + 1) :=
        mul_le_mul (mul_le_mul (le_max_right _ _) hA13 (by positivity) hc₀)
          (le_add_of_nonneg_right zero_le_one) (hMf_nn x hx) (by positivity)
      dsimp only [env₀]; rw [ite_eq_left hx]
      exact (hlip_bd x hx θ₁ (hB_sub h₁) θ₂ (hB_sub h₂)).2.trans
        (mul_le_mul_of_nonneg_right h1 dist_nonneg)
    · rw [TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hx),
        TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hx), Real.zero_rpow hτpos.ne',
        sub_self, abs_zero]; exact mul_nonneg (henv₀_nn x) dist_nonneg
  · by_cases hx : 0 < x
    · have hA13 : 1 + |Real.log x| ≤ (1 + |Real.log x|) ^ 3 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1 + |Real.log x| by
          linarith [abs_nonneg (Real.log x)]) (show 1 ≤ 3 by norm_num)
      have h1 : 2 * C_u * (1 + |Real.log x|) ≤ c₀ * (1 + |Real.log x|) ^ 3 * (Mf x + 1) :=
        (mul_le_mul (le_max_left _ _) hA13 (by positivity) hc₀).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [hMf_nn x hx]))
      dsimp only [env₀]; rw [ite_eq_left hx]
      exact (hlip_bd x hx θ₁ (hB_sub h₁) θ₂ (hB_sub h₂)).1.trans
        (mul_le_mul_of_nonneg_right h1 dist_nonneg)
    · rw [TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hx),
        TauCeti.Probability.logLogisticPDFReal_of_nonpos (not_lt.mp hx), Real.log_zero, sub_self,
        abs_zero]; exact mul_nonneg (henv₀_nn x) dist_nonneg
  · have h := abs_entry_le_norm_toEuclideanCLM (llScoreDerivMat τ θ₁ x - llScoreDerivMat τ θ₂ x) i j
    rw [Matrix.sub_apply, map_sub, ← llScoreDeriv_def, ← llScoreDeriv_def] at h
    exact h.trans (hscore_lip θ₁ (hB_sub h₁) θ₂ (hB_sub h₂) x)


end Papers.arxiv_2503_14447

end
