module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_07911.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Statement-Discrepancy Counterexamples for Drift Modes, Noise Regularity, and Cut-Off Scales

This module constructs explicit, machine-checked counterexamples under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for the first four statement
discrepancies in `arXiv:2502.07911v1`, verifying that each standing hypothesis or scaling factor in
the formalization is mathematically necessary. Every witness satisfies all surrounding
non-degeneracy, Hurwitz-stability, centering, continuity, and moment assumptions of the source
text.

## Main declarations

- **Unscaled limiting variance in univariate fractional Ornstein–Uhlenbeck ergodicity**:
  `errata_lemma2_1_unscaled_variance_counterexample`.
- **Unindexed consecutive sign-flip condition on oscillatory angular velocities**:
  `dampedOscillatorMatrix`, `errata_lemma3_1_consecutive_sign_flip_counterexample`.
- **Discrete-law discontinuity of total variation under deterministic shifts and small noise**:
  `rademacherMeasure`, `rademacherVec`, `errata_lemmaB1_iii_discrete_shift_counterexample`,
  `errata_thm3_2_discrete_noise_counterexample`.
- **Subexponential scale separating fixed-shift ratio convergence from cut-off scale regularity**:
  `subexpScale`, `hasFixedShiftRatioOne_subexpScale`, `not_isAsymptoticCutoffScale_subexpScale`,
  `errata_cutoff_scale_exp_sqrt_counterexample`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`):
- Section 2, Lemma 2.1 (`\label{lem:ergasymp}`, line 226):
  `errata_lemma2_1_unscaled_variance_counterexample`.
- Section 3, Lemma 3.1 (`\label{lem:Har}`, lines 432, 441, 449): `dampedOscillatorMatrix`,
  `errata_lemma3_1_consecutive_sign_flip_counterexample`.
- Appendix B, Lemma B.1(iii) (`\label{lem:ptv}`, line 1169) and Section 3.1, Theorem 3.2
  (`\label{th:tvgeneral}`, lines 517–534): `rademacherMeasure`, `rademacherVec`,
  `errata_lemmaB1_iii_discrete_shift_counterexample`,
  `errata_thm3_2_discrete_noise_counterexample`.
- Section 3, Theorems 3.2 and 3.5 and Appendix A (`\label{ec:limt}`, lines 513, 582, 1035):
  `subexpScale`, `hasFixedShiftRatioOne_subexpScale`, `not_isAsymptoticCutoffScale_subexpScale`,
  `errata_cutoff_scale_exp_sqrt_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### Shared Scalar and Diagonal Linear Drift Helpers -/

section SharedDriftHelpers

private lemma hasDerivAt_toLp_fin {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {s : ℝ}
    (hf : ∀ k : Fin m, HasDerivAt (fun u ↦ f u k) (f' k) s) :
    HasDerivAt (fun u ↦ WithLp.toLp 2 (f u)) (WithLp.toLp 2 f') s :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm :
    (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr hf)

private lemma linearDriftFlow_diagonal {m : ℕ} (d : Fin m → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    linearDriftFlow (Matrix.diagonal d) t x =
      WithLp.toLp 2 fun k ↦ Real.exp (-d k * t) * x k := by
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    -Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (Matrix.diagonal d)
  let h : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun s ↦ WithLp.toLp 2 fun k ↦ Real.exp (-d k * s) * x k
  have hsol : ODE.IsLinearSol A 0 h := ODE.isLinearSol_iff.mpr fun s ↦ by
    rw [Pi.zero_apply, add_zero]
    have hA : A (h s) = WithLp.toLp 2 fun k ↦ -d k * (Real.exp (-d k * s) * x k) := by
      ext k; simp [A, h, Matrix.mulVec_diagonal]
    rw [hA]
    exact hasDerivAt_toLp_fin fun k ↦
      (((hasDerivAt_id' s).const_mul (-d k)).exp.mul_const (x k)).congr_deriv (by ring)
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have h0 : h 0 = x := by ext k; simp [h]
  rw [sub_zero, h0, smul_neg, ← neg_smul] at heq
  rw [linearDriftFlow_def]
  exact heq.symm

private lemma linearDriftFlow_one_fin_one (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    linearDriftFlow (1 : Matrix (Fin 1) (Fin 1) ℝ) t x = Real.exp (-t) • x := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [h1, linearDriftFlow_diagonal]
  ext i; fin_cases i; simp

private lemma rvWassersteinDist_one_shift_right {m : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure P]
    (a : EuclideanSpace ℝ (Fin m)) :
    rvWassersteinDist 1 P (fun ω ↦ ω + a) P id = ‖a‖ := by
  rw [rvWassersteinDist_def, wassersteinDist_def, ENNReal.ofReal_one, Measure.map_id,
    TauCeti.wassersteinEDist_comm measurable_edist,
    TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist le_rfl P a]
  simp [eNorm_eq_nnNorm]

end SharedDriftHelpers

/-! ### 1. Univariate Fractional Ornstein–Uhlenbeck Unscaled Limiting Variance -/

section UnscaledFouVariance

private lemma fouStationaryVar_one_half : fouStationaryVar 1 (1 / 2) = 1 / 2 := by
  rw [fouStationaryVar_def, Real.one_rpow, show (2 : ℝ) * (1 / 2) + 1 = 1 + 1 by ring,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

private lemma aemeasurable_uncurry_of_continuous_paths {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB_meas : ∀ r : ℝ≥0, AEMeasurable (B r) P)
    (hB_cont : ∀ ω, Continuous (B · ω)) (ν : Measure ℝ) :
    AEMeasurable (fun p : Ω × ℝ ↦ B p.2.toNNReal p.1) (P.prod ν) := by
  let d (k m : ℕ) : ℝ≥0 := ⟨(m : ℝ) / (2 : ℝ) ^ k, by positivity⟩
  have hex : ∃ fMk : ℕ → ℕ → Ω → ℝ,
      (∀ k m, Measurable (fMk k m)) ∧ ∀ k m, B (d k m) =ᵐ[P] fMk k m :=
    ⟨fun k m ↦ (hB_meas (d k m)).mk (B (d k m)),
      fun k m ↦ (hB_meas (d k m)).measurable_mk,
      fun k m ↦ (hB_meas (d k m)).ae_eq_mk⟩
  obtain ⟨fMk, hf_meas, hae_mk⟩ := hex
  have hae_P : ∀ᵐ ω ∂P, ∀ k m : ℕ, B (d k m) ω = fMk k m ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ hae_mk k m
  let idx (k : ℕ) (s : ℝ) : ℕ := ⌊(2 : ℝ) ^ k * (s.toNNReal : ℝ)⌋₊
  have hidx_meas (k : ℕ) : Measurable (idx k) :=
    (measurable_const.mul (measurable_subtype_coe.comp measurable_real_toNNReal)).nat_floor
  let G (k : ℕ) (p : Ω × ℝ) : ℝ := fMk k (idx k p.2) p.1
  have hG_meas (k : ℕ) : Measurable (G k) := by
    change Measurable ((fun q : Ω × ℕ ↦ fMk k q.2 q.1) ∘ fun p : Ω × ℝ ↦ (p.1, idx k p.2))
    exact (measurable_from_prod_countable_left (fun m ↦ hf_meas k m)).comp
      (measurable_fst.prodMk ((hidx_meas k).comp measurable_snd))
  have hae_prod : ∀ᵐ p : Ω × ℝ ∂P.prod ν, ∀ k m : ℕ, B (d k m) p.1 = fMk k m p.1 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_P
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun k ↦ (hG_meas k).aemeasurable) ?_
  filter_upwards [hae_prod] with p hp
  have hd_tendsto : Tendsto (fun k : ℕ ↦ d k (idx k p.2)) atTop (𝓝 p.2.toNNReal) := by
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k : ℕ ↦ (p.2.toNNReal : ℝ) - ((2 : ℝ) ^ k)⁻¹)
      (h := fun _ : ℕ ↦ (p.2.toNNReal : ℝ)) ?_ tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
    · simpa using (tendsto_const_nhds (x := (p.2.toNNReal : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    · have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlt : (2 : ℝ) ^ k * (p.2.toNNReal : ℝ) - 1 ≤ idx k p.2 := by
        linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * (p.2.toNNReal : ℝ))]
      calc (p.2.toNNReal : ℝ) - ((2 : ℝ) ^ k)⁻¹
          = ((2 : ℝ) ^ k * (p.2.toNNReal : ℝ) - 1) / (2 : ℝ) ^ k := by
              rw [sub_div, mul_div_cancel_left₀ _ h2.ne', one_div]
        _ ≤ (d k (idx k p.2) : ℝ) := div_le_div_of_nonneg_right hlt h2.le
    · have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (d k (idx k p.2) : ℝ)
          ≤ ((2 : ℝ) ^ k * (p.2.toNNReal : ℝ)) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) h2.le
        _ = (p.2.toNNReal : ℝ) := mul_div_cancel_left₀ _ h2.ne'
  have hB_lim : Tendsto (fun k : ℕ ↦ B (d k (idx k p.2)) p.1) atTop (𝓝 (B p.2.toNNReal p.1)) :=
    ((hB_cont p.1).tendsto p.2.toNNReal).comp hd_tendsto
  exact hB_lim.congr fun k ↦ hp k (idx k p.2)

private lemma integral_min_abs_two_gaussianReal_half_ge :
    (21 / 40 : ℝ) ≤
      ∫ y : ℝ, min |y| 2 ∂gaussianReal 0 (Real.toNNReal (fouStationaryVar 1 (1 / 2))) := by
  rw [fouStationaryVar_one_half]
  set v : ℝ≥0 := Real.toNNReal (1 / 2)
  have hv_coe : (v : ℝ) = 1 / 2 := Real.coe_toNNReal _ (by norm_num)
  have hv_ne : v ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hv_coe; norm_num at hv_coe
  let g : ℝ → ℝ := fun y ↦ min |y| 2
  have hg_int_ν : Integrable g (gaussianReal 0 v) :=
    Integrable.of_bound (continuous_abs.min continuous_const).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg y) (by norm_num))]; exact min_le_right _ _)
  have hg_int_leb : Integrable (fun y : ℝ ↦ gaussianPDFReal 0 v y * g y) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne).mp
        hg_int_ν
  have hpdf (y : ℝ) : gaussianPDFReal 0 v y = (Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2) := by
    rw [gaussianPDFReal_def, hv_coe]
    dsimp only
    have h1 : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
    have h2 : -(y - 0) ^ 2 / (2 * (1 / 2)) = -y ^ 2 := by ring
    rw [h1, h2]
  have hpos_int : ∫ y in (0 : ℝ)..2, gaussianPDFReal 0 v y * g y =
      (1 - Real.exp (-4)) / (2 * Real.sqrt Real.pi) := by
    have hcongr : EqOn (fun y : ℝ ↦ gaussianPDFReal 0 v y * g y)
        (fun y : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * (y * Real.exp (-y ^ 2))) (uIcc 0 2) := fun y hy ↦ by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hy
      dsimp only
      rw [hpdf y, show g y = y from by simp [g, abs_of_nonneg hy.1, hy.2]]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun y ↦ -((2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2))
    have hderiv (y : ℝ) (_ : y ∈ uIcc 0 2) :
        HasDerivAt F ((Real.sqrt Real.pi)⁻¹ * (y * Real.exp (-y ^ 2))) y :=
      ((((hasDerivAt_pow 2 y).neg).exp.const_mul (2 * Real.sqrt Real.pi)⁻¹).neg).congr_deriv
        (by simp only [Pi.neg_apply]; field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun y : ℝ ↦
        (Real.sqrt Real.pi)⁻¹ * (y * Real.exp (-y ^ 2))).intervalIntegrable 0 2)]
    dsimp only [F]; norm_num; ring
  have hneg_int : ∫ y in (-2 : ℝ)..0, gaussianPDFReal 0 v y * g y =
      (1 - Real.exp (-4)) / (2 * Real.sqrt Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ gaussianPDFReal 0 v y * g y) (a := -2) (b := 0)
    have heven : (fun y : ℝ ↦ gaussianPDFReal 0 v (-y) * g (-y)) =
        fun y : ℝ ↦ gaussianPDFReal 0 v y * g y := by
      ext y; simp [g, TauCeti.Probability.gaussianPDFReal_zero_neg]
    rw [heven, neg_zero, neg_neg] at hcomp; linarith [hcomp, hpos_int]
  have hsub_le : (1 - Real.exp (-4)) / Real.sqrt Real.pi ≤ ∫ y, g y ∂gaussianReal 0 v := by
    rw [integral_gaussianReal_eq_integral_smul (μ := 0) hv_ne]
    simp only [smul_eq_mul]
    have hmono : ∫ y in Ioc (-2 : ℝ) 2, gaussianPDFReal 0 v y * g y ≤
        ∫ y, gaussianPDFReal 0 v y * g y := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hg_int_leb.integrableOn
        (Filter.Eventually.of_forall fun y ↦ mul_nonneg (gaussianPDFReal_nonneg 0 v y)
          (le_min (abs_nonneg y) (by norm_num : (0 : ℝ) ≤ 2)))
        (Filter.Eventually.of_forall fun _ _ ↦ mem_univ _)
    rw [← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_int_leb.intervalIntegrable (a := -2) (b := 0))
        (hg_int_leb.intervalIntegrable (a := 0) (b := 2)),
      hneg_int, hpos_int] at hmono
    have hhalves : (1 - Real.exp (-4)) / (2 * Real.sqrt Real.pi) +
        (1 - Real.exp (-4)) / (2 * Real.sqrt Real.pi) =
        (1 - Real.exp (-4)) / Real.sqrt Real.pi := by ring
    linarith
  have hexp4 : Real.exp (-4) ≤ 1 / 16 := by
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
    rw [Real.exp_neg]; simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16) he4
  have hsqrt_pi : 21 / 40 * Real.sqrt Real.pi ≤ 15 / 16 := by
    have hsq : (21 / 40 * Real.sqrt Real.pi) ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; nlinarith [Real.pi_lt_d2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  exact ((le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)).mpr (by linarith)).trans hsub_le

private lemma fouProcess_aemeasurable_and_lintegral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion (1 / 2) B P) (hB_cont : ∀ ω, Continuous (B · ω))
    {t : ℝ} (ht : 100 ≤ t) :
    AEMeasurable (fouProcess 1 (1 / 2) B 1 t) P ∧
      ∫⁻ ω, ENNReal.ofReal |fouProcess 1 (1 / 2) B 1 t ω| ∂P ≤ ENNReal.ofReal (515 / 1000) := by
  have ht0 : 0 ≤ t := by linarith
  set μs : Measure ℝ := volume.restrict (Ioc 0 t)
  have hjoint := aemeasurable_uncurry_of_continuous_paths hB.aemeasurable hB_cont μs
  have hexp_snd (c : ℝ) : Measurable (fun p : Ω × ℝ ↦ Real.exp (c * (t - p.2))) :=
    (by fun_prop : Measurable fun s : ℝ ↦ Real.exp (c * (t - s))).comp measurable_snd
  have hint_meas : AEStronglyMeasurable
      (fun ω ↦ ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * B s.toNNReal ω) P := by
    rw [show (fun ω ↦ ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * B s.toNNReal ω) =
        fun ω ↦ ∫ s, Real.exp (-1 * (t - s)) * B s.toNNReal ω ∂μs from
      funext fun _ ↦ intervalIntegral.integral_of_le ht0]
    exact (((hexp_snd (-1)).aemeasurable.mul hjoint).aestronglyMeasurable).integral_prod_right'
  have hX_meas : AEMeasurable (fouProcess 1 (1 / 2) B 1 t) P := by
    rw [show fouProcess 1 (1 / 2) B 1 t = fun ω ↦ fouMean 1 t 1 +
        (1 / 2) * (B t.toNNReal ω -
          1 * ∫ s in (0 : ℝ)..t, Real.exp (-1 * (t - s)) * B s.toNNReal ω) from by
      ext ω; rw [fouProcess_def, fouPathwiseConv_def]]
    exact aemeasurable_const.add (aemeasurable_const.mul
      ((hB.aemeasurable t.toNNReal).sub (aemeasurable_const.mul hint_meas.aemeasurable)))
  refine ⟨hX_meas, ?_⟩
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal |fouProcess 1 (1 / 2) B 1 t ω| ≤
      ENNReal.ofReal (Real.exp (-t) +
        (1 / 4) * Real.exp (-t) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2)) +
      ∫⁻ s, ENNReal.ofReal ((1 / 4) * Real.exp (s - t) *
        (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2)) ∂μs := by
    filter_upwards [hB.eval_zero_ae_eq_zero (by norm_num)] with ω hω0
    have hconv : fouPathwiseConv 1 B t ω = Real.exp (-t) * B t.toNNReal ω +
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) * (B t.toNNReal ω - B s.toNNReal ω) := by
      have hint_exp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s - t)) volume 0 t :=
        (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s - t)).intervalIntegrable 0 t
      have hint_B : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s - t) * B s.toNNReal ω) volume 0 t :=
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s - t)).mul
          ((hB_cont ω).comp continuous_real_toNNReal)).intervalIntegrable 0 t
      have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (s - t) = 1 - Real.exp (-t) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (((hasDerivAt_id' s).sub_const t).exp).congr_deriv (by ring)) hint_exp,
          sub_self, zero_sub, Real.exp_zero]
      rw [show (fun s : ℝ ↦ Real.exp (s - t) * (B t.toNNReal ω - B s.toNNReal ω)) =
          fun s : ℝ ↦ Real.exp (s - t) * B t.toNNReal ω - Real.exp (s - t) * B s.toNNReal ω from
        funext fun s ↦ by ring,
        intervalIntegral.integral_sub (hint_exp.mul_const _) hint_B,
        intervalIntegral.integral_mul_const, hexp_int, fouPathwiseConv_def,
        show (fun s : ℝ ↦ Real.exp (-1 * (t - s)) * B s.toNNReal ω) =
          fun s : ℝ ↦ Real.exp (s - t) * B s.toNNReal ω from funext fun s ↦ by congr 2; ring]
      ring
    rw [fouProcess_def, fouMean_def, hconv]
    have hamgm (z : ℝ) : |z| ≤ (1 + z ^ 2) / 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    have hint_cont : Continuous fun s : ℝ ↦
        (1 / 4 : ℝ) * Real.exp (s - t) * (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2) :=
      (continuous_const.mul (by fun_prop)).mul
        (continuous_const.add ((continuous_const.sub
          ((hB_cont ω).comp continuous_real_toNNReal)).pow 2))
    have hint_abs : (1 / 2 : ℝ) * |∫ s in (0 : ℝ)..t, Real.exp (s - t) *
        (B t.toNNReal ω - B s.toNNReal ω)| ≤
        ∫ s in Ioc 0 t, (1 / 4) * Real.exp (s - t) *
          (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2) := by
      rw [intervalIntegral.integral_of_le ht0]
      refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
      rw [← integral_const_mul (1 / 2 : ℝ)]
      refine integral_mono
        ((((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s - t)).mul
          (continuous_const.sub ((hB_cont ω).comp continuous_real_toNNReal))).abs).const_mul _
            |>.integrableOn_Ioc)
        hint_cont.integrableOn_Ioc fun s ↦ ?_
      dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      nlinarith [hamgm (B t.toNNReal ω - B s.toNNReal ω), Real.exp_pos (s - t)]
    have hbt : |B t.toNNReal ω| ≤ (1 + (B t.toNNReal ω - B 0 ω) ^ 2) / 2 := by
      simpa [hω0] using hamgm (B t.toNNReal ω)
    have h1 := abs_add_le (Real.exp (-1 * t) * 1)
      ((1 / 2) * (Real.exp (-t) * B t.toNNReal ω +
        ∫ s in (0 : ℝ)..t, Real.exp (s - t) * (B t.toNNReal ω - B s.toNNReal ω)))
    have h2 := abs_add_le (Real.exp (-t) * B t.toNNReal ω)
      (∫ s in (0 : ℝ)..t, Real.exp (s - t) * (B t.toNNReal ω - B s.toNNReal ω))
    rw [show -1 * t = -t by ring, mul_one, abs_of_pos (Real.exp_pos _), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at h2
    have habs_all : |Real.exp (-1 * t) * 1 +
        (1 / 2) * (Real.exp (-t) * B t.toNNReal ω +
          ∫ s in (0 : ℝ)..t, Real.exp (s - t) * (B t.toNNReal ω - B s.toNNReal ω))| ≤
        (Real.exp (-t) + (1 / 4) * Real.exp (-t) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2)) +
        ∫ s in Ioc 0 t, (1 / 4) * Real.exp (s - t) *
          (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2) := by
      rw [show -1 * t = -t by ring, mul_one]
      linarith [mul_le_mul_of_nonneg_left hbt (Real.exp_pos (-t)).le]
    exact (ENNReal.ofReal_le_ofReal habs_all).trans_eq
      ((ENNReal.ofReal_add (by positivity) (integral_nonneg fun s ↦ by positivity)).trans
        (congrArg _ (ofReal_integral_eq_lintegral_ofReal hint_cont.integrableOn_Ioc
          (Filter.Eventually.of_forall fun s ↦ by positivity))))
  have hmeas_F : AEMeasurable (fun p : Ω × ℝ ↦
      ENNReal.ofReal ((1 / 4) * Real.exp (p.2 - t) *
        (1 + (B t.toNNReal p.1 - B p.2.toNNReal p.1) ^ 2))) (P.prod μs) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((measurable_const.mul
        ((by fun_prop : Measurable fun s : ℝ ↦ Real.exp (s - t)).comp
          measurable_snd)).aemeasurable).mul
        (aemeasurable_const.add (((hB.aemeasurable t.toNNReal).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).sub hjoint |>.pow_const 2)))
  have hsq_int (r : ℝ≥0) : Integrable (fun ω ↦ (B t.toNNReal ω - B r ω) ^ 2) P :=
    (hB.isGaussianProcess.hasGaussianLaw_sub (s := t.toNNReal) (t := r)).memLp_two.integrable_sq
  have hmoment (r : ℝ≥0) (c : ℝ) (hc : 0 ≤ c) :
      ∫⁻ ω, ENNReal.ofReal (c * (1 + (B t.toNNReal ω - B r ω) ^ 2)) ∂P =
        ENNReal.ofReal (c * (1 + |(t.toNNReal : ℝ) - (r : ℝ)|)) := by
    have hint : Integrable (fun ω ↦ c * (1 + (B t.toNNReal ω - B r ω) ^ 2)) P :=
      ((integrable_const 1).add (hsq_int r)).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg hc (by positivity)),
      integral_const_mul, integral_add (integrable_const 1) (hsq_int r), integral_const,
      probReal_univ, one_smul, hB.integral_sub_sq (by norm_num) r t.toNNReal,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hfirst : ∫⁻ ω, ENNReal.ofReal (Real.exp (-t) +
      (1 / 4) * Real.exp (-t) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2)) ∂P =
      ENNReal.ofReal (Real.exp (-t) + (1 / 4) * Real.exp (-t) * (1 + t)) := by
    have hsplit (ω : Ω) : ENNReal.ofReal (Real.exp (-t) +
        (1 / 4) * Real.exp (-t) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2)) =
        ENNReal.ofReal (Real.exp (-t)) +
        ENNReal.ofReal ((1 / 4 * Real.exp (-t)) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2)) :=
      ENNReal.ofReal_add (by positivity) (by positivity)
    simp_rw [hsplit]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      hmoment 0 _ (by positivity), Real.coe_toNNReal t ht0, NNReal.coe_zero, sub_zero,
      abs_of_nonneg ht0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsecond : ∫⁻ s, (∫⁻ ω, ENNReal.ofReal ((1 / 4) * Real.exp (s - t) *
      (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2)) ∂P) ∂μs ≤ ENNReal.ofReal (1 / 2) := by
    have hinner : ∀ s ∈ Ioc 0 t,
        ∫⁻ ω, ENNReal.ofReal ((1 / 4) * Real.exp (s - t) *
          (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2)) ∂P =
        ENNReal.ofReal ((1 / 4) * Real.exp (s - t) * (1 + (t - s))) := fun s hs ↦ by
      rw [hmoment s.toNNReal _ (by positivity), Real.coe_toNNReal t ht0,
        Real.coe_toNNReal s hs.1.le, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    let φ : ℝ → ℝ := fun s ↦ (1 / 4) * Real.exp (s - t) * (1 + (t - s))
    have hφ_cont : Continuous φ := by fun_prop
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner,
      ← ofReal_integral_eq_lintegral_ofReal (f := φ) hφ_cont.integrableOn_Ioc
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          dsimp only [φ]; exact mul_nonneg (by positivity) (by linarith [hs.2])),
      ← intervalIntegral.integral_of_le ht0]
    let F : ℝ → ℝ := fun s ↦ (1 / 4) * Real.exp (s - t) * (2 + t - s)
    have hderiv (s : ℝ) (_ : s ∈ uIcc 0 t) : HasDerivAt F (φ s) s :=
      (((((hasDerivAt_id' s).sub_const t).exp.const_mul (1 / 4)).mul
        ((hasDerivAt_const s (2 + t)).sub (hasDerivAt_id' s)))).congr_deriv (by dsimp [φ]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hφ_cont.intervalIntegrable 0 t)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [F]; rw [sub_self, Real.exp_zero]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) * Real.exp (0 - t))
      (show (0 : ℝ) ≤ 2 + t - 0 by linarith)]
  have hexp_decay : (Real.exp (-t) + (1 / 4) * Real.exp (-t) * (1 + t)) + 1 / 2 ≤ 515 / 1000 := by
    have hexp_sq : (1 + t / 2) ^ 2 ≤ Real.exp t := by
      calc (1 + t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (t / 2)]) 2
        _ = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2500 : (2500 : ℝ) ≤ Real.exp t := by nlinarith
    have h1 : Real.exp (-t) ≤ 1 / 2500 := by
      rw [Real.exp_neg]
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2500) h2500
    have h2 : Real.exp (-t) * (1 + t) ≤ 1 / 25 := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos t)]; nlinarith
    linarith
  have hmeas1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (-t) +
      (1 / 4) * Real.exp (-t) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_const.add
      (aemeasurable_const.mul (aemeasurable_const.add
        (((hB.aemeasurable t.toNNReal).sub (hB.aemeasurable 0)).pow_const 2))))
  calc ∫⁻ ω, ENNReal.ofReal |fouProcess 1 (1 / 2) B 1 t ω| ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-t) +
          (1 / 4) * Real.exp (-t) * (1 + (B t.toNNReal ω - B 0 ω) ^ 2)) +
        ∫⁻ s, ENNReal.ofReal ((1 / 4) * Real.exp (s - t) *
          (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2)) ∂μs) ∂P := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (-t) + (1 / 4) * Real.exp (-t) * (1 + t)) +
        ∫⁻ s, (∫⁻ ω, ENNReal.ofReal ((1 / 4) * Real.exp (s - t) *
          (1 + (B t.toNNReal ω - B s.toNNReal ω) ^ 2)) ∂P) ∂μs := by
          rw [lintegral_add_left' hmeas1, hfirst, ← lintegral_prod _ hmeas_F,
            lintegral_prod_symm _ hmeas_F]
    _ ≤ ENNReal.ofReal (Real.exp (-t) + (1 / 4) * Real.exp (-t) * (1 + t)) +
        ENNReal.ofReal (1 / 2) := add_le_add_right hsecond _
    _ = ENNReal.ofReal ((Real.exp (-t) + (1 / 4) * Real.exp (-t) * (1 + t)) + 1 / 2) :=
        (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
    _ ≤ ENNReal.ofReal (515 / 1000) := ENNReal.ofReal_le_ofReal hexp_decay

/-- On the canonical path space with Hurst parameter $H = 1 / 2$, positive drift $\lambda = 1$,
small-noise amplitude $\varepsilon = 1 / 2$, and non-zero initial state $x = 1$, the law of the
fractional Ornstein–Uhlenbeck process $X^{\varepsilon, H}_t(x)$ does not converge as $t \to \infty$
in either $1$-Wasserstein distance or total variation distance to the unscaled normal distribution
$\mathcal{N}(0, \mathcal{R}_{U^H}(0))$ (whereas convergence holds toward the scaled limit law
$\mathcal{N}(0, \varepsilon^2 \mathcal{R}_{U^H}(0))$). -/
theorem errata_lemma2_1_unscaled_variance_counterexample :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (1 / 2) B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      ¬ Tendsto (fun t : ℝ ↦
          wassersteinDist 1 (P.map (fouProcess 1 (1 / 2) B 1 t))
            (gaussianReal 0 (Real.toNNReal (fouStationaryVar 1 (1 / 2))))) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t : ℝ ↦
          probTvDist (P.map (fouProcess 1 (1 / 2) B 1 t))
            (gaussianReal 0 (Real.toNNReal (fouStationaryVar 1 (1 / 2))))) atTop (𝓝 0) := by
  obtain ⟨P, hP, B, hB, hB_cont, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 1 / 2) (by norm_num) (by norm_num)
  set ν : Measure ℝ := gaussianReal 0 (Real.toNNReal (fouStationaryVar 1 (1 / 2)))
  let g : ℝ → ℝ := fun y ↦ min |y| 2
  have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, g]
    have hxy := abs_abs_sub_abs_le_abs_sub x y
    rcases le_total |x| 2 with hx | hx <;> rcases le_total |y| 2 with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy]
    · exact hxy
    · rw [abs_le]; constructor <;> linarith [abs_le.mp hxy]
    · rw [abs_le]; constructor <;> linarith [abs_le.mp hxy]
    · simp
  have hg_meas : Measurable g := hg_lip.continuous.measurable
  have hg_nonneg (y : ℝ) : 0 ≤ g y := le_min (abs_nonneg y) (by norm_num)
  have hg_abs_le (y : ℝ) : |g y| ≤ 2 := by
    rw [abs_of_nonneg (hg_nonneg y)]; exact min_le_right |y| 2
  have hg_int (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable g ρ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_abs_le y)
  have hgap (t : ℝ) (ht : 100 ≤ t) :
      (1 / 100 : ℝ) ≤ ∫ y, g y ∂ν - ∫ y, g y ∂P.map (fouProcess 1 (1 / 2) B 1 t) := by
    obtain ⟨hX_meas, hL1⟩ := fouProcess_aemeasurable_and_lintegral_le hB hB_cont ht
    have : IsProbabilityMeasure (P.map (fouProcess 1 (1 / 2) B 1 t)) :=
      (Measure.isProbabilityMeasure_map_iff hX_meas).mpr hP
    have hupper_enn : ENNReal.ofReal (∫ y, g y ∂P.map (fouProcess 1 (1 / 2) B 1 t)) ≤
        ENNReal.ofReal (515 / 1000) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg_int _) (Filter.Eventually.of_forall hg_nonneg),
        lintegral_map' (f := fun x ↦ ENNReal.ofReal (g x))
          (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable hX_meas]
      exact (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hL1
    linarith [(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hupper_enn,
      integral_min_abs_two_gaussianReal_half_ge]
  refine ⟨P, hP, B, hB, hB_cont, ?_, ?_⟩
  · intro hW
    obtain ⟨t, ht_lt, ht_ge⟩ :=
      ((hW.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))).and
        (eventually_ge_atTop (100 : ℝ))).exists
    obtain ⟨hX_meas, hL1⟩ := fouProcess_aemeasurable_and_lintegral_le hB hB_cont ht_ge
    set μt : Measure ℝ := P.map (fouProcess 1 (1 / 2) B 1 t)
    have : IsProbabilityMeasure μt := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr hP
    have hlow_enn : ENNReal.ofReal (1 / 100) ≤ TauCeti.wassersteinEDist 1 μt ν := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact (ENNReal.ofReal_le_ofReal (hgap t ht_ge)).trans
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip (hg_int ν) (hg_int μt))
    have hmom_μ : TauCeti.HasFiniteMoment 1 μt := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one]
      rw [lintegral_map' (measurable_edist_right (x := (0 : ℝ))).aemeasurable hX_meas]
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) hL1)
      exact lintegral_congr fun ω ↦ by simp [edist_dist]
    have hmom_ν : TauCeti.HasFiniteMoment 1 ν := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one]
      have habs_int : Integrable (fun y : ℝ ↦ |y|) ν := by
        dsimp only [ν]
        simpa only [Real.norm_eq_abs, id_eq] using
          ((ProbabilityTheory.memLp_id_gaussianReal' 1 ENNReal.one_ne_top (μ := 0)
            (v := Real.toNNReal (fouStationaryVar 1 (1 / 2)))).integrable le_rfl).norm
      have heq : (∫⁻ y : ℝ, edist 0 y ∂ν) = ENNReal.ofReal (∫ y, |y| ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal habs_int
          (Filter.Eventually.of_forall abs_nonneg)]
        exact lintegral_congr fun y ↦ by simp [edist_dist]
      rw [heq]; exact ENNReal.ofReal_ne_top
    have hfin : TauCeti.wassersteinEDist 1 μt ν ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hmom_μ).mp hmom_ν
    have hle_real : (1 / 100 : ℝ) ≤ wassersteinDist 1 μt ν := by
      rw [wassersteinDist_def, ENNReal.ofReal_one]
      simpa using ENNReal.toReal_mono hfin hlow_enn
    linarith
  · intro hTV
    obtain ⟨t, ht_lt, ht_ge⟩ :=
      ((hTV.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 400))).and
        (eventually_ge_atTop (100 : ℝ))).exists
    obtain ⟨hX_meas, _⟩ := fouProcess_aemeasurable_and_lintegral_le hB hB_cont ht_ge
    set μt : Measure ℝ := P.map (fouProcess 1 (1 / 2) B 1 t)
    have : IsProbabilityMeasure μt := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr hP
    have htv_bd := abs_integral_sub_integral_le_two_mul_probTvDist μt ν hg_meas
      (by norm_num : (0 : ℝ) ≤ 2) (Filter.Eventually.of_forall hg_abs_le)
      (Filter.Eventually.of_forall hg_abs_le)
    have hgap_abs : (1 / 100 : ℝ) ≤ |∫ y, g y ∂μt - ∫ y, g y ∂ν| := by
      rw [abs_sub_comm]; exact (hgap t ht_ge).trans (le_abs_self _)
    linarith

end UnscaledFouVariance

/-! ### 2. Unindexed Consecutive Sign-Flip Condition on Oscillatory Angular Velocities -/

section ConsecutiveSignFlip

/-- Planar damped harmonic oscillator matrix
$\Lambda = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$ whose negated drift $-\Lambda$ is
Hurwitz stable with complex-conjugate eigenvalues $-1 \pm \mathrm{i}$. -/
def dampedOscillatorMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then -1 else 1)

theorem dampedOscillatorMatrix_def :
    dampedOscillatorMatrix = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then -1 else 1) := by rfl

@[simp, grind =]
theorem dampedOscillatorMatrix_apply (i j : Fin 2) :
    dampedOscillatorMatrix i j =
      if i = 0 then (if j = 0 then 1 else 1) else (if j = 0 then -1 else 1) := by rfl

private lemma linearDriftFlow_dampedOscillatorMatrix (t : ℝ) :
    linearDriftFlow dampedOscillatorMatrix t (WithLp.toLp 2 ![1, 0]) =
      WithLp.toLp 2 ![Real.exp (-t) * Real.cos t, Real.exp (-t) * Real.sin t] := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) dampedOscillatorMatrix
  let h : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.exp (-s) * Real.cos s, Real.exp (-s) * Real.sin s]
  have hsol : ODE.IsLinearSol A 0 h := ODE.isLinearSol_iff.mpr fun s ↦ by
    rw [Pi.zero_apply, add_zero]
    have hA : A (h s) = WithLp.toLp 2
        ![-Real.exp (-s) * Real.cos s - Real.exp (-s) * Real.sin s,
          Real.exp (-s) * Real.cos s - Real.exp (-s) * Real.sin s] := by
      ext i
      simp only [A, h, neg_apply, PiLp.neg_apply]
      rw [show (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) dampedOscillatorMatrix
          !₂[Real.exp (-s) * Real.cos s, Real.exp (-s) * Real.sin s]).ofLp =
          dampedOscillatorMatrix *ᵥ ![Real.exp (-s) * Real.cos s, Real.exp (-s) * Real.sin s]
        from Matrix.ofLp_toEuclideanCLM _ _]
      fin_cases i <;>
        simp [dampedOscillatorMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hA]
    refine hasDerivAt_toLp_fin fun i ↦ ?_
    fin_cases i
    · exact ((((hasDerivAt_id' s).neg).exp).mul (Real.hasDerivAt_cos s)).congr_deriv
        (by simp only [Pi.neg_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; ring)
    · exact ((((hasDerivAt_id' s).neg).exp).mul (Real.hasDerivAt_sin s)).congr_deriv
        (by simp only [Pi.neg_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero]; ring)
  have heq := ODE.eq_exp_smul_of_isLinearSol_zero hsol t 0
  have h0 : h 0 = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [h]
  rw [sub_zero, h0, smul_neg, ← neg_smul] at heq
  rw [linearDriftFlow_def]; exact heq.symm

private lemma theta_eq_zero_of_consecutive_neg {mStar : ℕ} {θ : Fin mStar → ℝ}
    (hθ : ∀ j : Fin mStar, θ j ≠ 0 → ∃ h : (j : ℕ) + 1 < mStar, θ ⟨(j : ℕ) + 1, h⟩ = -θ j) :
    ∀ j : Fin mStar, θ j = 0 := by
  have hrec : ∀ k : ℕ, ∀ j : Fin mStar, mStar - (j : ℕ) ≤ k → θ j = 0 := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      by_contra hj0
      obtain ⟨hnext, heq⟩ := hθ j hj0
      exact hj0 (neg_eq_zero.mp (heq.symm.trans (ih ⟨(j : ℕ) + 1, hnext⟩ (by simp; omega))))
  exact fun j ↦ hrec (mStar - (j : ℕ)) j le_rfl

private lemma eq_zero_of_oscillator_coord_tendsto {lam : ℝ} {ℓ : ℕ} {c : Fin 2 → ℂ}
    (hc : ∀ i : Fin 2, Tendsto (fun t : ℝ ↦
      (((Real.exp (lam * t) / t ^ (ℓ - 1)) *
        linearDriftFlow dampedOscillatorMatrix t (WithLp.toLp 2 ![1, 0]) i : ℝ) : ℂ) - c i)
      atTop (𝓝 0)) : c = 0 := by
  have hseq0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hseq1 : Tendsto (fun n : ℕ ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_const_nhds.add_atTop hseq0
  have hc1 : c 1 = 0 := by
    have h1 := (hc 1).comp hseq0
    have hval (n : ℕ) : linearDriftFlow dampedOscillatorMatrix ((n : ℝ) * (2 * Real.pi))
        (WithLp.toLp 2 ![1, 0]) 1 = 0 := by
      rw [linearDriftFlow_dampedOscillatorMatrix]
      have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using Real.sin_nat_mul_pi (2 * n)
      simp [hsin]
    have hcongr : ((fun t : ℝ ↦ (((Real.exp (lam * t) / t ^ (ℓ - 1)) *
          linearDriftFlow dampedOscillatorMatrix t (WithLp.toLp 2 ![1, 0]) 1 : ℝ) : ℂ) - c 1) ∘
        fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) = fun _ : ℕ ↦ -c 1 := by
      ext n; simp [Function.comp_apply, hval n]
    rw [hcongr] at h1
    exact neg_eq_zero.mp (tendsto_nhds_unique h1 tendsto_const_nhds).symm
  have hc0 : c 0 = 0 := by
    have h0 := (hc 0).comp hseq1
    have hval (n : ℕ) : linearDriftFlow dampedOscillatorMatrix
        (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) (WithLp.toLp 2 ![1, 0]) 0 = 0 := by
      rw [linearDriftFlow_dampedOscillatorMatrix]
      have hcos : Real.cos (Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) = 0 := by
        rw [Real.cos_periodic.nat_mul n (Real.pi / 2), Real.cos_pi_div_two]
      simp [hcos]
    have hcongr : ((fun t : ℝ ↦ (((Real.exp (lam * t) / t ^ (ℓ - 1)) *
          linearDriftFlow dampedOscillatorMatrix t (WithLp.toLp 2 ![1, 0]) 0 : ℝ) : ℂ) - c 0) ∘
        fun n : ℕ ↦ Real.pi / 2 + (n : ℝ) * (2 * Real.pi)) = fun _ : ℕ ↦ -c 0 := by
      ext n; simp [Function.comp_apply, hval n]
    rw [hcongr] at h0
    exact neg_eq_zero.mp (tendsto_nhds_unique h0 tendsto_const_nhds).symm
  ext i; fin_cases i <;> assumption

/-- For the Hurwitz-stable planar damped harmonic oscillator $-\Lambda$ with non-zero initial state
$x = (1, 0)^\top$, the unindexed consecutive sign-flip condition ($\theta_j \neq 0 \implies
\theta_{j+1} = -\theta_j$) forces $\theta \equiv 0$, so no linearly independent mode family in
$\mathbb{C}^2$ (nor any real mode trajectory whose $\omega$-limit set avoids $0$) can asymptotically
approximate $(e^{\lambda t} / t^{\ell - 1}) e^{-\Lambda t} x$ as $t \to \infty$. -/
theorem errata_lemma3_1_consecutive_sign_flip_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    (-dampedOscillatorMatrix).IsHurwitzStable ∧
    x ≠ 0 ∧
    (¬ ∃ (lam : ℝ) (ℓ mStar : ℕ) (θ : Fin mStar → ℝ) (v : Fin mStar → Fin 2 → ℂ),
        0 < lam ∧ 1 ≤ ℓ ∧ 1 ≤ mStar ∧
        (∀ j : Fin mStar, θ j ≠ 0 → ∃ h : (j : ℕ) + 1 < mStar, θ ⟨(j : ℕ) + 1, h⟩ = -θ j) ∧
        LinearIndependent ℂ v ∧
        Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (fun i : Fin 2 ↦
          (((Real.exp (lam * t) / t ^ (ℓ - 1)) *
            linearDriftFlow dampedOscillatorMatrix t x i : ℝ) : ℂ) -
            oscillatoryModeSum θ v t i)‖) atTop (𝓝 0)) ∧
    (¬ ∃ (lam : ℝ) (ℓ mStar : ℕ) (θ : Fin mStar → ℝ) (v : Fin mStar → Fin 2 → ℂ),
        0 < lam ∧ 1 ≤ ℓ ∧ 1 ≤ mStar ∧
        (∀ j : Fin mStar, θ j ≠ 0 → ∃ h : (j : ℕ) + 1 < mStar, θ ⟨(j : ℕ) + 1, h⟩ = -θ j) ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ∉ omegaLimitSet (realModeTrajectory θ v) ∧
        Tendsto (fun t : ℝ ↦
          ‖(Real.exp (lam * t) / t ^ (ℓ - 1)) • linearDriftFlow dampedOscillatorMatrix t x -
            realModeTrajectory θ v t‖) atTop (𝓝 0)) := by
  intro x
  have hHurwitz : (-dampedOscillatorMatrix).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  have hx_ne : x ≠ 0 := by
    intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0; simp [x] at this
  refine ⟨hHurwitz, hx_ne, ?_, ?_⟩
  · rintro ⟨lam, ℓ, mStar, θ, v, _, _, hmStar, hθ, hv, hlim⟩
    have hθ0 := theta_eq_zero_of_consecutive_neg hθ
    let c : Fin 2 → ℂ := ∑ j : Fin mStar, v j
    have hosc (t : ℝ) (i : Fin 2) : oscillatoryModeSum θ v t i = c i := by
      simp [oscillatoryModeSum_apply, hθ0, c, Finset.sum_apply]
    have hc_eq : c = 0 := eq_zero_of_oscillator_coord_tendsto (lam := lam) (ℓ := ℓ) fun i ↦ by
      refine squeeze_zero_norm (fun t ↦ ?_) hlim
      have hle := PiLp.norm_apply_le (WithLp.toLp 2 fun k : Fin 2 ↦
        (((Real.exp (lam * t) / t ^ (ℓ - 1)) *
          linearDriftFlow dampedOscillatorMatrix t x k : ℝ) : ℂ) -
          oscillatoryModeSum θ v t k) i
      simpa only [WithLp.ofLp_toLp, hosc t i] using hle
    have hsum0 : ∑ j : Fin mStar, (1 : ℂ) • v j = 0 := by simpa [c] using hc_eq
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hv (fun _ ↦ (1 : ℂ)) hsum0 ⟨0, by omega⟩)
  · rintro ⟨lam, ℓ, mStar, θ, v, _, _, _, hθ, hnozero, hlim⟩
    have hθ0 := theta_eq_zero_of_consecutive_neg hθ
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ (∑ j : Fin mStar, v j i).re
    have hreal (t : ℝ) : realModeTrajectory θ v t = c := by
      ext i; simp [realModeTrajectory_apply, oscillatoryModeSum_apply, hθ0, c]
    have hcC : (fun i : Fin 2 ↦ (c i : ℂ)) = 0 :=
      eq_zero_of_oscillator_coord_tendsto (lam := lam) (ℓ := ℓ) fun i ↦ by
        have hR : Tendsto (fun t : ℝ ↦ (Real.exp (lam * t) / t ^ (ℓ - 1)) *
            linearDriftFlow dampedOscillatorMatrix t x i - c i) atTop (𝓝 0) :=
          squeeze_zero_norm (fun t ↦ by
            simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hreal t] using
              PiLp.norm_apply_le ((Real.exp (lam * t) / t ^ (ℓ - 1)) •
                linearDriftFlow dampedOscillatorMatrix t x - realModeTrajectory θ v t) i) hlim
        have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
        rw [Complex.ofReal_zero] at hC
        exact hC.congr fun t ↦ by simp only [Function.comp_apply, Complex.ofReal_sub, x]
    have hc_eq : c = 0 := by
      ext i; exact Complex.ofReal_eq_zero.mp (congrFun hcC i)
    refine hnozero (mem_omegaLimitSet_iff.mpr ?_)
    have hconst : realModeTrajectory θ v = fun _ ↦ 0 := by ext t i; rw [hreal t, hc_eq]
    rw [hconst]; exact (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 2)))).mapClusterPt

end ConsecutiveSignFlip

/-! ### 3. Missing Absolute Continuity in Total-Variation Shift Continuity and Window Cut-Off -/

section DiscreteShiftTotalVariation

/-- Uniform Rademacher probability measure $\frac{1}{2} \delta_{\mathsf{true}} + \frac{1}{2}
\delta_{\mathsf{false}}$ on `Bool`. -/
def rademacherMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem rademacherMeasure_def :
    rademacherMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- Centered one-dimensional Rademacher random vector sending `true ↦ 1` and `false ↦ -1` in
`EuclideanSpace ℝ (Fin 1)`. -/
def rademacherVec (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![if b then (1 : ℝ) else -1]

theorem rademacherVec_def (b : Bool) :
    rademacherVec b = WithLp.toLp 2 ![if b then (1 : ℝ) else -1] := by rfl

@[simp, grind =]
theorem rademacherVec_true : rademacherVec true = WithLp.toLp 2 ![1] := by rfl

@[simp, grind =]
theorem rademacherVec_false : rademacherVec false = WithLp.toLp 2 ![-1] := by rfl

private lemma isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  rw [isProbabilityMeasure_iff, rademacherMeasure_def]; simp [ENNReal.inv_two_add_inv_two]

private lemma integral_rademacherVec : ∫ b, rademacherVec b ∂rademacherMeasure = 0 := by
  have hint (b₀ : Bool) : Integrable rademacherVec ((1 / 2 : ℝ≥0∞) • Measure.dirac b₀) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [rademacherMeasure_def, integral_add_measure (hint true) (hint false), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  ext i; fin_cases i; simp

private lemma rvTvDist_shift_rademacherVec_eq_one {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 2) :
    rvTvDist rademacherMeasure (fun b ↦ WithLp.toLp 2 ![δ] + rademacherVec b)
      rademacherMeasure rademacherVec = 1 := by
  have := isProbabilityMeasure_rademacherMeasure
  refine le_antisymm (rvTvDist_le_one rademacherMeasure Measurable.of_discrete.aemeasurable
    rademacherMeasure Measurable.of_discrete.aemeasurable) ?_
  rw [rvTvDist_def]
  set μ₁ := rademacherMeasure.map (fun b ↦ WithLp.toLp 2 ![δ] + rademacherVec b)
  set μ₂ := rademacherMeasure.map rademacherVec
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]}
  have hB_meas : MeasurableSet B := (measurableSet_singleton _).union (measurableSet_singleton _)
  have hpre₂ : rademacherVec ⁻¹' B = univ := by ext b; cases b <;> simp [B]
  have hpre₁ : (fun b ↦ WithLp.toLp 2 ![δ] + rademacherVec b) ⁻¹' B = ∅ := by
    ext b
    simp only [mem_preimage, B, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro (h1 | hm1) <;>
      (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ‹_›;
       cases b <;> simp at h0 <;> linarith [hδ.1, hδ.2])
  have hbd := abs_measureReal_sub_le_probTvDist μ₁ μ₂ hB_meas
  rw [map_measureReal_apply Measurable.of_discrete hB_meas, hpre₁, measureReal_empty,
    map_measureReal_apply Measurable.of_discrete hB_meas, hpre₂, probReal_univ] at hbd
  norm_num at hbd; exact hbd

/-- Without absolute continuity of the noise law, total variation distance is discontinuous under
deterministic translations: for the centered Rademacher vector $X_1$ on $\mathbb{R}^1$ and
$v_\varepsilon = (\varepsilon) \to 0$ as $\varepsilon \to 0^+$,
$\mathrm{d}_{\mathrm{TV}}(v_\varepsilon + X_1, X_1) = 1$ for all $\varepsilon \in (0, 2)$ whereas
$\mathrm{d}_{\mathrm{TV}}(0 + X_1, X_1) = 0$. -/
theorem errata_lemmaB1_iii_discrete_shift_counterexample :
    IsProbabilityMeasure rademacherMeasure ∧
    ∫ b, rademacherVec b ∂rademacherMeasure = 0 ∧
    Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 ![ε] - (0 : EuclideanSpace ℝ (Fin 1))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ ε ∈ Ioo (0 : ℝ) 2,
      rvTvDist rademacherMeasure (fun b ↦ WithLp.toLp 2 ![ε] + rademacherVec b)
        rademacherMeasure rademacherVec = 1) ∧
    rvTvDist rademacherMeasure (fun b ↦ (0 : EuclideanSpace ℝ (Fin 1)) + rademacherVec b)
      rademacherMeasure rademacherVec = 0 ∧
    ¬ Tendsto (fun ε : ℝ ↦
        rvTvDist rademacherMeasure (fun b ↦ WithLp.toLp 2 ![ε] + rademacherVec b)
          rademacherMeasure rademacherVec)
      (𝓝[>] (0 : ℝ))
      (𝓝 (rvTvDist rademacherMeasure (fun b ↦ (0 : EuclideanSpace ℝ (Fin 1)) + rademacherVec b)
        rademacherMeasure rademacherVec)) := by
  have htend_v : Tendsto (fun ε : ℝ ↦ ‖WithLp.toLp 2 ![ε] - (0 : EuclideanSpace ℝ (Fin 1))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm (ε : ℝ) : ‖WithLp.toLp 2 ![ε] - (0 : EuclideanSpace ℝ (Fin 1))‖ = |ε| := by
      rw [sub_zero, PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
    simp_rw [hnorm]
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hzero : rvTvDist rademacherMeasure
      (fun b ↦ (0 : EuclideanSpace ℝ (Fin 1)) + rademacherVec b)
      rademacherMeasure rademacherVec = 0 := by simp [zero_add]
  refine ⟨isProbabilityMeasure_rademacherMeasure, integral_rademacherVec, htend_v,
    fun ε hε ↦ rvTvDist_shift_rademacherVec_eq_one hε, hzero, ?_⟩
  rw [hzero]; intro hlim
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      rvTvDist rademacherMeasure (fun b ↦ WithLp.toLp 2 ![ε] + rademacherVec b)
        rademacherMeasure rademacherVec = 1 :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)) fun _ hε ↦
      rvTvDist_shift_rademacherVec_eq_one hε
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev))

/-- For Hurwitz-stable scalar drift $\Lambda = 1$ on $\mathbb{R}^1$, non-zero initial state
$x = (1)$, unit scale $\sigma \equiv 1$, unit window $w \equiv 1$, and stationary centered
Rademacher noise $S_t = Z$ ($\mathrm{d}_{\mathrm{TV}}(S_t / \sigma_t, Z) = 0 \to 0$), the rescaled
process satisfies $\mathrm{d}_{\mathrm{TV}}(X^\varepsilon_{t^{\mathsf{cut}}_\varepsilon + r} /
(\varepsilon \sigma_{t^{\mathsf{cut}}_\varepsilon + r}), Z) = 1$ for all $r > 0$ and
$\varepsilon > 0$, so its upper window profile does not decay to $0$ as $r \to +\infty$. -/
theorem errata_thm3_2_discrete_noise_counterexample :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let σ : ℝ → ℝ := fun _ ↦ 1
    let S : ℝ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ rademacherVec
    let X : ℝ → ℝ → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun ε t b ↦ linearDriftFlow Λ t x + ε • S t b
    let w : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure rademacherMeasure ∧
    (-Λ).IsHurwitzStable ∧
    x ≠ 0 ∧
    HasFixedShiftRatioOne σ ∧
    IsAsymptoticCutoffScale σ ∧
    (∀ t ≥ 0, ∫ b, S t b ∂rademacherMeasure = 0) ∧
    Tendsto (fun t : ℝ ↦ rvTvDist rademacherMeasure (fun b ↦ (σ t)⁻¹ • S t b)
      rademacherMeasure rademacherVec) atTop (𝓝 0) ∧
    HasLinearProcessLaw Λ x rademacherMeasure X rademacherMeasure S ∧
    (∀ r > 0, ∀ ε > 0,
      rvTvDist rademacherMeasure
        (fun b ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) b)
        rademacherMeasure rademacherVec = 1) ∧
    ¬ Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε : ℝ ↦
        rvTvDist rademacherMeasure
          (fun b ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
            X ε (cutoffTime 1 1 σ ε + r * w ε) b)
          rademacherMeasure rademacherVec) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  intro Λ x σ S X w
  have hx_ne : x ≠ 0 := by
    intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0; simp [x] at this
  have hσ_fix : HasFixedShiftRatioOne σ :=
    hasFixedShiftRatioOne_iff.mpr ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ by simp [σ]⟩
  have hσ_asymp : IsAsymptoticCutoffScale σ :=
    isAsymptoticCutoffScale_iff.mpr ⟨fun _ _ ↦ zero_lt_one,
      fun η hη ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by simpa [σ] using hη⟩⟩
  have heval (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
      rvTvDist rademacherMeasure
        (fun b ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) b)
        rademacherMeasure rademacherVec = 1 := by
    have htcut : cutoffTime 1 1 σ ε + r * w ε = -Real.log ε + r := by
      simp [σ, w, cutoffTime_one_const_one, baseCutoffTime_def, Real.log_inv]
    have hshift : (fun b ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) b) =
        fun b ↦ WithLp.toLp 2 ![Real.exp (-r)] + rademacherVec b := by
      ext b i; fin_cases i
      rw [htcut]
      simp only [σ, X, S, Λ, x, mul_one, linearDriftFlow_one_fin_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      rw [show -(-Real.log ε + r) = Real.log ε + (-r) by ring, Real.exp_add, Real.exp_log hε]
      field_simp [hε.ne']
    rw [hshift]
    exact rvTvDist_shift_rademacherVec_eq_one
      ⟨Real.exp_pos (-r), by linarith [Real.exp_lt_one_iff.mpr (show -r < 0 by linarith)]⟩
  refine ⟨isProbabilityMeasure_rademacherMeasure, Matrix.isHurwitzStable_neg_one, hx_ne,
    hσ_fix, hσ_asymp, fun _ _ ↦ integral_rademacherVec, by simp [σ, S],
    hasLinearProcessLaw_iff.mpr fun _ _ _ _ ↦ rfl, heval, ?_⟩
  intro hlim
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hlimsup_one : ∀ᶠ r : ℝ in atTop,
      Filter.limsup (fun ε : ℝ ↦ rvTvDist rademacherMeasure
        (fun b ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) b)
        rademacherMeasure rademacherVec) (𝓝[>] (0 : ℝ)) = 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hev : (fun ε : ℝ ↦ rvTvDist rademacherMeasure
        (fun b ↦ (ε * σ (cutoffTime 1 1 σ ε + r * w ε))⁻¹ •
          X ε (cutoffTime 1 1 σ ε + r * w ε) b)
        rademacherMeasure rademacherVec) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε using heval r hr ε hε
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  exact one_ne_zero (tendsto_nhds_unique (hlim.congr' hlimsup_one) tendsto_const_nhds).symm

end DiscreteShiftTotalVariation

/-! ### 4. Subexponential Scale Separating Fixed-Shift Ratio One from Cut-Off Scale Regularity -/

section SubexponentialCutoffScale

/-- Subexponential scale function $\sigma_t = e^{\sqrt{t}}$ for $t > 0$ (and $1$ for $t \le 0$),
which satisfies fixed-shift ratio convergence $\sigma_t / \sigma_{t+r} \to 1$ while failing
asymptotic equivalence under $O(\sqrt{t})$ perturbations. -/
def subexpScale (t : ℝ) : ℝ :=
  if 0 < t then Real.exp (Real.sqrt t) else 1

theorem subexpScale_def (t : ℝ) :
    subexpScale t = if 0 < t then Real.exp (Real.sqrt t) else 1 := by rfl

@[simp, grind =]
theorem subexpScale_zero : subexpScale 0 = 1 := by
  simp [subexpScale]

/-- The subexponential scale $\sigma_t = e^{\sqrt{t}}$ satisfies fixed-shift ratio convergence
`HasFixedShiftRatioOne subexpScale`. -/
theorem hasFixedShiftRatioOne_subexpScale : HasFixedShiftRatioOne subexpScale := by
  rw [hasFixedShiftRatioOne_iff]
  refine ⟨fun t ht ↦ by simp [subexpScale_def, ht, Real.exp_pos], fun r hr ↦ ?_⟩
  have hdiff : Tendsto (fun t : ℝ ↦ Real.sqrt t - Real.sqrt (t + r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ r / Real.sqrt t) ?_
      ((tendsto_const_nhds (x := r)).div_atTop Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hpos2 : 0 < Real.sqrt (t + r) := Real.sqrt_pos.mpr (by linarith)
    have hconj : Real.sqrt t - Real.sqrt (t + r) = -r / (Real.sqrt t + Real.sqrt (t + r)) := by
      rw [eq_div_iff (by positivity)]
      nlinarith [Real.sq_sqrt ht.le, Real.sq_sqrt (show 0 ≤ t + r by linarith)]
    rw [hconj, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hr, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left hr.le hpos1 (by linarith)
  have hexp := (Real.continuous_exp.tendsto 0).comp hdiff
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htr : 0 < t + r := by linarith
  simp [subexpScale_def, ht, htr, Real.exp_sub]

/-- The subexponential scale $\sigma_t = e^{\sqrt{t}}$ does not satisfy `IsAsymptoticCutoffScale`,
since along $s = (\sqrt{t} + 1)^2$ we have $s / t \to 1$ while $\sigma_t / \sigma_s = e^{-1}$. -/
theorem not_isAsymptoticCutoffScale_subexpScale : ¬ IsAsymptoticCutoffScale subexpScale := by
  rw [isAsymptoticCutoffScale_iff]
  rintro ⟨_, hreg⟩
  obtain ⟨δ, hδ, T, hT, hbound⟩ := hreg (1 / 2) (by norm_num)
  set t : ℝ := max T (max ((3 / δ) ^ 2 + 1) 1)
  have ht_ge_1 : 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht_pos : 0 < t := by linarith
  have ht_gt_sq : (3 / δ) ^ 2 < t := by
    linarith [(le_max_left ((3 / δ) ^ 2 + 1) 1).trans (le_max_right T _)]
  have hsqrt_ge_1 : 1 ≤ Real.sqrt t := (Real.le_sqrt zero_le_one ht_pos.le).mpr (by linarith)
  have hsqrt_gt : 3 / δ < Real.sqrt t := (Real.lt_sqrt (by positivity)).mpr ht_gt_sq
  set s : ℝ := (Real.sqrt t + 1) ^ 2
  have hs_pos : 0 < s := by positivity
  have hst_close : |s / t - 1| < δ := by
    have hnum : s / t - 1 = (2 * Real.sqrt t + 1) / t := by
      dsimp only [s]; field_simp [ht_pos.ne']; nlinarith [Real.sq_sqrt ht_pos.le]
    rw [hnum, abs_of_pos (by positivity)]
    calc (2 * Real.sqrt t + 1) / t
        ≤ (3 * Real.sqrt t) / (Real.sqrt t * Real.sqrt t) := by
          rw [Real.mul_self_sqrt ht_pos.le]
          exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
      _ = 3 / Real.sqrt t := mul_div_mul_right _ _ (by positivity)
      _ < δ := (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hδ).mp hsqrt_gt])
  have h := hbound t (le_max_left _ _) s hst_close
  have hsqrt_s : Real.sqrt s = Real.sqrt t + 1 :=
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt t + 1)
  have hratio : subexpScale t / subexpScale s = Real.exp (-1) := by
    simp only [subexpScale_def, ht_pos, hs_pos, ↓reduceIte, hsqrt_s, ← Real.exp_sub]
    congr 1; ring
  have hexp_inv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa [one_div] using
      inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [hratio, abs_sub_comm, abs_of_nonneg (by linarith)] at h; linarith

/-- Under $\sigma_t = e^{\sqrt{t}}$ (`HasFixedShiftRatioOne`), scalar Hurwitz-stable drift
$\Lambda = 1$, non-zero initial state $x = (1)$, and standard smooth Gaussian noise $Z \sim
\mathcal{N}(0, 1)$ with $S_t = \sigma_t Z$, the cut-off prefactor at $r = 0$ converges as
$\varepsilon \to 0^+$ to $e^{1/2} \neq 1$, and the $1$-Wasserstein window discrepancy at $r = 0$
converges to $e^{1/2}$ rather than $\|v\| = 1$ for $v \in \omega(x) = \{x\}$. -/
theorem errata_cutoff_scale_exp_sqrt_counterexample :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let Z : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let S : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ subexpScale t • Z ω
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun ε t ω ↦ linearDriftFlow Λ t x + ε • S t ω
    (-Λ).IsHurwitzStable ∧
    x ≠ 0 ∧
    HasFixedShiftRatioOne subexpScale ∧
    P ≪ volume ∧
    ∫ ω, Z ω ∂P = 0 ∧
    Tendsto (fun t : ℝ ↦ rvWassersteinDist 1 P (fun ω ↦ (subexpScale t)⁻¹ • S t ω) P Z)
      atTop (𝓝 0) ∧
    HasLinearProcessLaw Λ x P X P S ∧
    Tendsto (fun ε : ℝ ↦
        Real.exp (-cutoffTime 1 1 subexpScale ε) /
          (ε * subexpScale (cutoffTime 1 1 subexpScale ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / 2))) ∧
    Real.exp (1 / 2) ≠ 1 ∧
    Tendsto (fun ε : ℝ ↦
        rvWassersteinDist 1 P
          (fun ω ↦ (ε * subexpScale (cutoffTime 1 1 subexpScale ε))⁻¹ •
            X ε (cutoffTime 1 1 subexpScale ε) ω) P Z)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / 2))) ∧
    omegaLimitSet (realModeTrajectory (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ (_ : Fin 1) ↦ (1 : ℂ))) = {x} ∧
    (∀ v ∈ omegaLimitSet (realModeTrajectory (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ (_ : Fin 1) ↦ (1 : ℂ))), ‖v‖ = 1) := by
  intro Λ x P Z S X
  have hx_ne : x ≠ 0 := by
    intro h0; have := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0; simp [x] at this
  have hx_norm : ‖x‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x]
  have hP_ac : P ≪ volume := by
    dsimp only [P]
    rw [multivariateGaussian_zero_one, TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _
  have hS_W1 : Tendsto (fun t : ℝ ↦ rvWassersteinDist 1 P (fun ω ↦ (subexpScale t)⁻¹ • S t ω) P Z)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hpos : 0 < subexpScale t := by simp [subexpScale_def, ht, Real.exp_pos]
    have hfun : (fun ω ↦ (subexpScale t)⁻¹ • S t ω) = Z := by
      ext ω i; simp [S, Z, smul_smul, inv_mul_cancel₀ hpos.ne']
    simp [hfun]
  have htstar_atTop : Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hsqrt_diff : Tendsto (fun u : ℝ ↦ Real.sqrt u - Real.sqrt (u - Real.sqrt u))
      atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun u : ℝ ↦ 1 / Real.sqrt u) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_sqrt_atTop
    have hsub1 : Tendsto (fun u : ℝ ↦ (1 : ℝ) - 1 / Real.sqrt u) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hden_lim : Tendsto (fun u : ℝ ↦ (1 : ℝ) + Real.sqrt (1 - 1 / Real.sqrt u))
        atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((Real.continuous_sqrt.tendsto 1).comp hsub1)
      rw [Real.sqrt_one, show (1 : ℝ) + 1 = 2 by norm_num] at h
      exact h
    have hinv : Tendsto (fun u : ℝ ↦ (1 : ℝ) / (1 + Real.sqrt (1 - 1 / Real.sqrt u)))
        atTop (𝓝 (1 / 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim (by norm_num)
    refine hinv.congr' ((eventually_gt_atTop (4 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only
    have hu_pos : 0 < u := by linarith
    have hsu_gt : 2 < Real.sqrt u := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hu)
    have hsu_pos : 0 < Real.sqrt u := by linarith
    have husu_pos : 0 ≤ u - Real.sqrt u := by
      nlinarith [Real.mul_self_sqrt hu_pos.le]
    have hfactor : Real.sqrt (u - Real.sqrt u) =
        Real.sqrt u * Real.sqrt (1 - 1 / Real.sqrt u) := by
      have harg : u - Real.sqrt u = u * (1 - 1 / Real.sqrt u) := by
        field_simp [hsu_pos.ne']; nlinarith [Real.mul_self_sqrt hu_pos.le]
      rw [harg, Real.sqrt_mul hu_pos.le]
    have hprod : (Real.sqrt u - Real.sqrt (u - Real.sqrt u)) *
        (Real.sqrt u + Real.sqrt (u - Real.sqrt u)) = Real.sqrt u := by
      nlinarith [Real.sq_sqrt hu_pos.le, Real.sq_sqrt husu_pos]
    symm
    have hden_pos : 0 < Real.sqrt u + Real.sqrt (u - Real.sqrt u) :=
      add_pos_of_pos_of_nonneg hsu_pos (Real.sqrt_nonneg _)
    rw [(eq_div_iff hden_pos.ne').mpr hprod, hfactor,
      show Real.sqrt u + Real.sqrt u * Real.sqrt (1 - 1 / Real.sqrt u) =
        Real.sqrt u * (1 + Real.sqrt (1 - 1 / Real.sqrt u)) by ring,
      div_mul_eq_div_div, div_self hsu_pos.ne']
  have hratio_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp (-cutoffTime 1 1 subexpScale ε) /
        (ε * subexpScale (cutoffTime 1 1 subexpScale ε)) =
        Real.exp (Real.sqrt (-Real.log ε) - Real.sqrt (-Real.log ε - Real.sqrt (-Real.log ε))) ∧
      rvWassersteinDist 1 P
        (fun ω ↦ (ε * subexpScale (cutoffTime 1 1 subexpScale ε))⁻¹ •
          X ε (cutoffTime 1 1 subexpScale ε) ω) P Z =
        Real.exp (-cutoffTime 1 1 subexpScale ε) /
          (ε * subexpScale (cutoffTime 1 1 subexpScale ε)) := by
    filter_upwards [self_mem_nhdsWithin, htstar_atTop.eventually (eventually_gt_atTop (4 : ℝ))]
      with ε hε hu
    have hε_pos : 0 < ε := hε
    set u := -Real.log ε
    have hu_pos : 0 < u := by linarith
    have hsu_gt : 2 < Real.sqrt u := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact hu)
    have htcut_eq : cutoffTime 1 1 subexpScale ε = u - Real.sqrt u := by
      rw [cutoffTime_def, baseCutoffTime_def, inv_one, one_mul, Real.log_inv]
      simp [u, subexpScale_def, hu_pos]
    have htcut_pos : 0 < cutoffTime 1 1 subexpScale ε := by
      rw [htcut_eq]; nlinarith [Real.mul_self_sqrt hu_pos.le]
    have hrat : Real.exp (-cutoffTime 1 1 subexpScale ε) /
        (ε * subexpScale (cutoffTime 1 1 subexpScale ε)) =
        Real.exp (Real.sqrt u - Real.sqrt (u - Real.sqrt u)) := by
      have husu : 0 < u - Real.sqrt u := by rwa [← htcut_eq]
      rw [htcut_eq, subexpScale_def, ite_eq_left_iff.mpr (fun h ↦ absurd husu h),
        show ε = Real.exp (-u) by simp [u, Real.exp_log hε_pos], ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    refine ⟨hrat, ?_⟩
    set c := Real.exp (-cutoffTime 1 1 subexpScale ε) /
      (ε * subexpScale (cutoffTime 1 1 subexpScale ε))
    have hc_pos : 0 < c := by rw [hrat]; exact Real.exp_pos _
    have hsub_ne : subexpScale (cutoffTime 1 1 subexpScale ε) ≠ 0 := by
      simp [subexpScale_def, htcut_pos, (Real.exp_pos _).ne']
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    have hfun : (fun ω ↦ (ε * subexpScale (cutoffTime 1 1 subexpScale ε))⁻¹ •
          X ε (cutoffTime 1 1 subexpScale ε) ω) = fun ω ↦ ω + c • x := by
      ext ω i; fin_cases i
      simp only [X, S, Z, Λ, id_eq, linearDriftFlow_one_fin_one, smul_add, smul_smul,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [c]; field_simp [hε_ne, hsub_ne]; ring
    rw [hfun, rvWassersteinDist_one_shift_right P (c • x), norm_smul, Real.norm_of_nonneg hc_pos.le,
      hx_norm, mul_one]
  have hratio_lim : Tendsto (fun ε : ℝ ↦
      Real.exp (-cutoffTime 1 1 subexpScale ε) /
        (ε * subexpScale (cutoffTime 1 1 subexpScale ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (1 / 2))) :=
    ((Real.continuous_exp.tendsto (1 / 2)).comp (hsqrt_diff.comp htstar_atTop)).congr'
      (hratio_ev.mono fun _ h ↦ h.1.symm)
  have homega : omegaLimitSet
      (realModeTrajectory (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ (_ : Fin 1) ↦ (1 : ℂ))) = {x} := by
    have hconst : realModeTrajectory (fun _ : Fin 1 ↦ (0 : ℝ))
        (fun _ (_ : Fin 1) ↦ (1 : ℂ)) = fun _ ↦ x := by
      ext t i; fin_cases i; simp [realModeTrajectory_apply, oscillatoryModeSum_apply, x]
    rw [omegaLimitSet_def, hconst]
    ext v; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ (tendsto_const_nhds (x := x)).mapClusterPt⟩
    by_contra hne
    obtain ⟨U, V, hU, _, hvx, hxx, hdisj⟩ := t2_separation hne
    obtain ⟨_, hmem⟩ := (hv.frequently (hU.mem_nhds hvx)).exists
    exact Set.disjoint_left.mp hdisj hmem hxx
  exact ⟨Matrix.isHurwitzStable_neg_one, hx_ne, hasFixedShiftRatioOne_subexpScale, hP_ac,
    integral_id_multivariateGaussian, hS_W1, hasLinearProcessLaw_iff.mpr fun _ _ _ _ ↦ rfl,
    hratio_lim, (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne',
    hratio_lim.congr' (hratio_ev.mono fun _ h ↦ h.2.symm), homega,
    fun v hv ↦ by rw [homega, mem_singleton_iff] at hv; rw [hv, hx_norm]⟩

end SubexponentialCutoffScale

end Papers.arxiv_2502_07911

end
