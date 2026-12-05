module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2512_24367.HypersphereCDF
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ChiSquared


/-!
# Expectation and Variance Asymptotics for Distances on Euclidean Spheres

Exact expectation, second-order asymptotic expansion $\sqrt{2} - \frac{1}{4\sqrt{2}(n+2)} +
O((n+2)^{-2})$, asymptotic mean $\sqrt{2}$, exact second moment, exact variance, and variance
scaling $\lim_{n \to \infty} 2(n+2)\mathrm{Var}(\|X - Y\|) = 1$ for two independent uniform
points on $S^{n+1}$ (`20261026_distance.tex`, Section 3, Lemmas `Lem:ExpectedValueHypersphere`
and `Lem:VarianceHypersphere`, lines 610–693).

## Main declarations

- `Papers.arxiv_2512_24367.sphere_dist_expectation`,
  `Papers.arxiv_2512_24367.sphere_dist_expectation_isBigO`,
  `Papers.arxiv_2512_24367.sphere_dist_expectation_stirling`,
  `Papers.arxiv_2512_24367.tendsto_sphere_dist_expectation`.
- `Papers.arxiv_2512_24367.sphere_dist_second_moment`,
  `Papers.arxiv_2512_24367.sphere_dist_variance`,
  `Papers.arxiv_2512_24367.tendsto_two_mul_sphere_dist_variance`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 3, Lemma `Lem:ExpectedValueHypersphere` (lines 610–659):
    `sphere_dist_expectation`, `sphere_dist_expectation_isBigO`,
    `sphere_dist_expectation_stirling`, `tendsto_sphere_dist_expectation`.
  - Section 3, Lemma `Lem:VarianceHypersphere` (lines 663–692):
    `sphere_dist_second_moment`, `sphere_dist_variance`, `tendsto_two_mul_sphere_dist_variance`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367

/-- Exact expectation of the Euclidean distance between two independent uniform points on
$S^{n+1}$ (Lemma `Lem:ExpectedValueHypersphere`, first claim, `20261026_distance.tex`,
lines 610–653). -/
theorem sphere_dist_expectation (n : ℕ) :
    ∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))) =
      (2 : ℝ) ^ (n + 1) * (Real.Gamma ((n + 2 : ℝ) / 2)) ^ 2 /
        (Real.sqrt Real.pi * Real.Gamma ((n + 2 : ℝ) - 1 / 2)) := by
  have hred : (∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))) =
      ∫ y, ‖EuclideanSpace.single 0 1 - y‖ ∂(coneMeasure 2 (n + 2)) :=
    integral_prod_coneMeasure_two_sub_norm n continuous_id
  rw [hred]
  let μ : Measure (EuclideanSpace ℝ (Fin (n + 2))) := coneMeasure 2 (n + 2)
  let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hae_norm : (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖e₀ - y‖) =ᵐ[μ]
      fun y ↦ Real.sqrt (2 * (1 - y 0)) := by
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with y hy
    have hsq : ‖e₀ - y‖ ^ 2 = 2 * (1 - y 0) := by
      rw [norm_sub_sq_real, he₀, hy, EuclideanSpace.inner_single_left]; simp; ring
    rw [← Real.sqrt_sq (norm_nonneg (e₀ - y)), hsq]
  rw [integral_congr_ae hae_norm]
  let π₀ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun y ↦ y 0
  have hπ₀_meas : Measurable π₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable
  have hcont_sqrt : Continuous (fun x : ℝ ↦ Real.sqrt (2 * (1 - x))) :=
    Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [← integral_map hπ₀_meas.aemeasurable hcont_sqrt.aestronglyMeasurable,
    coneMeasure_two_map_coord_zero_eq_withDensity n]
  let C := Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
  let g : ℝ → ℝ := Set.indicator (Set.Ioo (-1 : ℝ) 1)
    (fun x ↦ C * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hg_meas : Measurable g :=
    (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const
      _)).indicator measurableSet_Ioo
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)
    · rw [Set.indicator_of_notMem hx]
  have hofReal : (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ (Real.toNNReal (g x) : ℝ≥0∞) :=
    funext fun x ↦ by
      rw [← Real.coe_toNNReal (g x) (hg_nonneg x), ENNReal.ofReal_coe_nnreal, Real.toNNReal_coe]
  rw [hofReal, integral_withDensity_eq_integral_smul hg_meas.real_toNNReal]
  simp_rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hg_nonneg _), mul_comm (g _)]
  have hmul_ind : (fun x : ℝ ↦ Real.sqrt (2 * (1 - x)) * g x) =
      Set.indicator (Set.Ioo (-1 : ℝ) 1)
        (fun x ↦ C * (Real.sqrt (2 * (1 - x)) * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hx]; ring
    · simp only [g, Set.indicator_of_notMem hx, mul_zero]
  rw [hmul_ind, integral_indicator measurableSet_Ioo, integral_const_mul]
  let φ : ℝ → ℝ := fun u ↦ 1 - 2 * u
  have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x; simp only [Set.mem_image, Set.mem_Ioo, φ]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hux⟩ ↦ hux ▸ ⟨by linarith, by linarith⟩,
      fun ⟨_hx1, _hx2⟩ ↦ ⟨(1 - x) / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hsubst := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo (a := (0 : ℝ)) (b := (1 : ℝ)))
    (fun u _ ↦ by
      have hd : HasDerivAt φ (-2) u := by
        simpa [φ] using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (1 : ℝ)
      exact hd.hasDerivWithinAt)
    (fun u _ v _ huv ↦ by dsimp only [φ] at huv; linarith)
    (fun x : ℝ ↦ Real.sqrt (2 * (1 - x)) * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
  rw [himg] at hsubst
  rw [hsubst]
  have hbeta_eq : (∫ u in Set.Ioo (0 : ℝ) 1,
      |(-2 : ℝ)| • (Real.sqrt (2 * (1 - φ u)) * (1 - φ u ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))) =
      (2 : ℝ) ^ (n + 1) * ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2) := by
    have hα : (0 : ℝ) < (n + 2 : ℝ) / 2 := by positivity
    have hβ : (0 : ℝ) < (n + 1 : ℝ) / 2 := by positivity
    have hb_int : (∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ ((n + 2 : ℝ) / 2 - 1) * (1 - u) ^ ((n + 1 : ℝ) / 2 - 1)) =
        ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2) := by
      have h1 : (ProbabilityTheory.betaMeasure ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2)).real
          (Set.Ioo (0 : ℝ) 1) = 1 := by
        have : IsProbabilityMeasure
            (ProbabilityTheory.betaMeasure ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2)) :=
          ProbabilityTheory.isProbabilityMeasureBeta hα hβ
        have hae := TauCeti.Probability.ae_mem_Ioo_betaMeasure ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2)
        have hfull : (ProbabilityTheory.betaMeasure ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2))
            (Set.Ioo (0 : ℝ) 1) = 1 := by
          rw [← measure_univ
            (μ := ProbabilityTheory.betaMeasure ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2))]
          exact measure_congr (Filter.eventuallyEqSet_iff.mpr (by simpa using hae))
        rw [Measure.real, hfull, ENNReal.toReal_one]
      rw [Measure.real, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_betaPDFReal_volume hα hβ).integrableOn
          (ae_of_all _ fun _ ↦ TauCeti.Probability.betaPDFReal_nonneg hα hβ _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
          TauCeti.Probability.betaPDFReal_nonneg hα hβ x)] at h1
      have hcongr : (∫ u in Set.Ioo (0 : ℝ) 1,
          ProbabilityTheory.betaPDFReal ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2) u) =
          (1 / ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2)) *
            ∫ u in Set.Ioo (0 : ℝ) 1,
              u ^ ((n + 2 : ℝ) / 2 - 1) * (1 - u) ^ ((n + 1 : ℝ) / 2 - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [ProbabilityTheory.betaPDFReal, ite_eq_left (by simpa using hu)]
        ring
      rw [hcongr] at h1
      have hb_ne : ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2) ≠ 0 :=
        (ProbabilityTheory.beta_pos hα hβ).ne'
      calc (∫ u in Set.Ioo (0 : ℝ) 1,
            u ^ ((n + 2 : ℝ) / 2 - 1) * (1 - u) ^ ((n + 1 : ℝ) / 2 - 1))
          = ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2) *
              ((1 / ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2)) *
                ∫ u in Set.Ioo (0 : ℝ) 1,
                  u ^ ((n + 2 : ℝ) / 2 - 1) * (1 - u) ^ ((n + 1 : ℝ) / 2 - 1)) := by
            field_simp [hb_ne]
        _ = ProbabilityTheory.beta ((n + 2 : ℝ) / 2) ((n + 1 : ℝ) / 2) := by rw [h1, mul_one]
    rw [← hb_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have h1φ : 2 * (1 - φ u) = 4 * u := by dsimp only [φ]; ring
    have h2φ : 1 - φ u ^ 2 = (4 * u) * (1 - u) := by dsimp only [φ]; ring
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [smul_eq_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    rw [h1φ, h2φ, Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_eq_rpow,
      Real.mul_rpow (by positivity) hu1.le, Real.mul_rpow (by norm_num) hu0.le]
    have hexp_u : (1 / 2 : ℝ) + ((n + 2 : ℝ) - 3) / 2 = (n + 2 : ℝ) / 2 - 1 := by ring
    have hexp_1u : ((n + 2 : ℝ) - 3) / 2 = (n + 1 : ℝ) / 2 - 1 := by ring
    have h4pow : (4 : ℝ) ^ (((n + 2 : ℝ) - 3) / 2) = (2 : ℝ) ^ ((n + 2 : ℝ) - 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2pow : 2 * (2 * (2 : ℝ) ^ ((n + 2 : ℝ) - 3)) = (2 : ℝ) ^ (n + 1) := by
      calc 2 * (2 * (2 : ℝ) ^ ((n + 2 : ℝ) - 3))
          = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((n + 2 : ℝ) - 3) := by
              rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]; ring
        _ = (2 : ℝ) ^ ((2 : ℝ) + ((n + 2 : ℝ) - 3)) := by rw [← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by congr 1; push_cast; ring
        _ = (2 : ℝ) ^ (n + 1) := Real.rpow_natCast _ _
    calc 2 * (2 * u ^ (1 / 2 : ℝ) *
          ((4 : ℝ) ^ (((n + 2 : ℝ) - 3) / 2) * u ^ (((n + 2 : ℝ) - 3) / 2) *
            (1 - u) ^ (((n + 2 : ℝ) - 3) / 2)))
        = (2 * (2 * (4 : ℝ) ^ (((n + 2 : ℝ) - 3) / 2))) *
            (u ^ (1 / 2 : ℝ) * u ^ (((n + 2 : ℝ) - 3) / 2)) *
            (1 - u) ^ (((n + 2 : ℝ) - 3) / 2) := by ring
      _ = (2 : ℝ) ^ (n + 1) * (u ^ ((n + 2 : ℝ) / 2 - 1) * (1 - u) ^ ((n + 1 : ℝ) / 2 - 1)) := by
          rw [h4pow, h2pow, ← Real.rpow_add hu0, hexp_u, hexp_1u]; ring
  rw [hbeta_eq, ProbabilityTheory.beta]
  have hsum_arg : (n + 2 : ℝ) / 2 + (n + 1 : ℝ) / 2 = (n + 2 : ℝ) - 1 / 2 := by ring
  have hg_ne : Real.Gamma ((n + 1 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp only [C]
  rw [hsum_arg]
  field_simp [hg_ne]

lemma log_factorial_eq_stirling {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) =
      Real.log (Stirling.stirlingSeq k / Real.sqrt Real.pi) + 1 / 2 * Real.log Real.pi +
      1 / 2 * Real.log (2 * (k : ℝ)) + (k : ℝ) * (Real.log (k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hS_pos : 0 < Stirling.stirlingSeq k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  rw [Real.log_div hS_pos.ne' (Real.sqrt_ne_zero'.mpr Real.pi_pos),
    Real.log_sqrt Real.pi_pos.le, Stirling.log_stirlingSeq_formula k,
    Real.log_div hk_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  ring

lemma log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have hd_log : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    simpa [div_eq_mul_inv] using h1.log (by linarith [ht.2] : 1 - t ≠ 0)
  constructor
  · let f : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
    have hd_f : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt f (-1 / (1 - t) + 1 + t + 3 * t ^ 2) t := fun t ht ↦
      ((((hd_log t ht).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).add (hasDerivAt_pow 3 t)).congr_deriv (by ring)
    have hf_mono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t ht ↦ (hd_f t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd_f t (Set.Ioo_subset_Icc_self
          (interior_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) ▸
            ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have ht' : t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        interior_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) ▸ ht
      rw [(hd_f t (Set.Ioo_subset_Icc_self ht')).deriv]
      have h1t : 0 < 1 - t := by linarith [ht'.2]
      have hrewrite : -1 / (1 - t) + 1 + t + 3 * t ^ 2 = (t ^ 2 * (2 - 3 * t)) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [hrewrite]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht'.2])) h1t.le
    have h0 : f 0 ≤ f x := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
    dsimp only [f] at h0
    simp only [sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0
    linarith
  · let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
    have hd_g : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (-1 / (1 - t) + 1 + t) t := fun t ht ↦
      (((hd_log t ht).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by ring)
    have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (fun t ht ↦ (hd_g t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd_g t (Set.Ioo_subset_Icc_self
          (interior_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) ▸
            ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have ht' : t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        interior_Icc (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) ▸ ht
      rw [(hd_g t (Set.Ioo_subset_Icc_self ht')).deriv]
      have h1t : 0 < 1 - t := by linarith [ht'.2]
      have hrewrite : -1 / (1 - t) + 1 + t = (-(t ^ 2)) / (1 - t) := by
        field_simp [h1t.ne']; ring
      rw [hrewrite]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) h1t.le
    have h0 : g x ≤ g 0 := hg_anti ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
    dsimp only [g] at h0
    simp only [sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at h0
    linarith

private lemma log_stirlingSeq_div_sqrt_pi_eq_robbinsRem {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Stirling.stirlingSeq k / Real.sqrt Real.pi) = Real.robbinsRem k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog2k : Real.log (2 * (k : ℝ)) = Real.log 2 + Real.log (k : ℝ) :=
    Real.log_mul two_ne_zero hk_pos.ne'
  have hlog2pik : Real.log (2 * Real.pi * (k : ℝ)) =
      Real.log 2 + Real.log Real.pi + Real.log (k : ℝ) := by
    rw [Real.log_mul (by positivity) hk_pos.ne', Real.log_mul two_ne_zero Real.pi_pos.ne']
  rw [Real.robbinsRem_def, log_factorial_eq_stirling hk, hlog2k, hlog2pik]
  ring

private lemma log_stirlingSeq_div_sqrt_pi_sub_abs_le {k : ℕ} (hk : 1 ≤ k) :
    |Real.log (Stirling.stirlingSeq k / Real.sqrt Real.pi) - 1 / (12 * (k : ℝ))| ≤
      1 / (144 * (k : ℝ) ^ 2) := by
  rw [log_stirlingSeq_div_sqrt_pi_eq_robbinsRem hk]
  exact Real.robbinsRem_sub_inv_twelve_mul_abs_le hk

private lemma log_expectation_even {m : ℕ} (hm : 1 ≤ m) :
    Real.log (((2 : ℝ) ^ (2 * m + 1) * (Real.Gamma (((2 * m : ℕ) + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma (((2 * m : ℕ) + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) =
      2 * Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) +
      Real.log (Stirling.stirlingSeq (2 * m + 1) / Real.sqrt Real.pi) -
      Real.log (Stirling.stirlingSeq (4 * m + 2) / Real.sqrt Real.pi) +
      ((2 * (m : ℝ) + 1) * Real.log (1 - 1 / (2 * (m : ℝ) + 1)) + 1) := by
  have hG1 : Real.Gamma ((((2 * m : ℕ) : ℝ) + 2) / 2) = (m.factorial : ℝ) := by
    have harg : (((2 * m : ℕ) : ℝ) + 2) / 2 = (m : ℝ) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma ((((2 * m : ℕ) : ℝ) + 2) - 1 / 2) =
      ((4 * m + 2).factorial : ℝ) * Real.sqrt Real.pi /
        ((4 : ℝ) ^ (2 * m + 1) * ((2 * m + 1).factorial : ℝ)) := by
    have harg : (((2 * m : ℕ) : ℝ) + 2) - 1 / 2 = ((2 * m + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [harg, Real.Gamma_nat_add_half_eq_factorial, show 2 * (2 * m + 1) = 4 * m + 2 by omega]
  rw [hG1, hG2, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.log_sqrt Real.pi_pos.le,
    log_factorial_eq_stirling hm,
    log_factorial_eq_stirling (by omega : 1 ≤ 2 * m + 1),
    log_factorial_eq_stirling (by omega : 1 ≤ 4 * m + 2)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog_2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul two_ne_zero hm_pos.ne'
  have hlog_22m : Real.log (2 * (2 * (m : ℝ) + 1)) =
      Real.log 2 + Real.log (2 * (m : ℝ) + 1) :=
    Real.log_mul two_ne_zero h2m1_pos.ne'
  have hlog_24m : Real.log (2 * (4 * (m : ℝ) + 2)) =
      2 * Real.log 2 + Real.log (2 * (m : ℝ) + 1) := by
    have heq : 2 * (4 * (m : ℝ) + 2) = 4 * (2 * (m : ℝ) + 1) := by ring
    rw [heq, Real.log_mul (by norm_num) h2m1_pos.ne', hlog4]
  have hlog_4m2 : Real.log (4 * (m : ℝ) + 2) = Real.log 2 + Real.log (2 * (m : ℝ) + 1) := by
    have heq : 4 * (m : ℝ) + 2 = 2 * (2 * (m : ℝ) + 1) := by ring
    rw [heq, Real.log_mul two_ne_zero h2m1_pos.ne']
  have hlog_1sub : Real.log (1 - 1 / (2 * (m : ℝ) + 1)) =
      Real.log 2 + Real.log (m : ℝ) - Real.log (2 * (m : ℝ) + 1) := by
    have heq : 1 - 1 / (2 * (m : ℝ) + 1) = (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) := by
      field_simp [h2m1_pos.ne']; ring
    rw [heq, Real.log_div (by positivity) h2m1_pos.ne', hlog_2m]
  push_cast
  rw [hlog4, hlog_2m, hlog_22m, hlog_24m, hlog_4m2, hlog_1sub]
  ring

private lemma log_expectation_odd (m : ℕ) :
    Real.log (((2 : ℝ) ^ (2 * m + 2) * (Real.Gamma (((2 * m + 1 : ℕ) + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma (((2 * m + 1 : ℕ) + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) =
      3 * Real.log (Stirling.stirlingSeq (2 * m + 2) / Real.sqrt Real.pi) -
      2 * Real.log (Stirling.stirlingSeq (m + 1) / Real.sqrt Real.pi) -
      Real.log (Stirling.stirlingSeq (4 * m + 4) / Real.sqrt Real.pi) := by
  have hG1 : Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 2) / 2) =
      ((2 * m + 2).factorial : ℝ) * Real.sqrt Real.pi /
        ((4 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) := by
    have harg : (((2 * m + 1 : ℕ) : ℝ) + 2) / 2 = ((m + 1 : ℕ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [harg, Real.Gamma_nat_add_half_eq_factorial, show 2 * (m + 1) = 2 * m + 2 by omega]
  have hG2 : Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 2) - 1 / 2) =
      ((4 * m + 4).factorial : ℝ) * Real.sqrt Real.pi /
        ((4 : ℝ) ^ (2 * m + 2) * ((2 * m + 2).factorial : ℝ)) := by
    have harg : (((2 * m + 1 : ℕ) : ℝ) + 2) - 1 / 2 = ((2 * m + 2 : ℕ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [harg, Real.Gamma_nat_add_half_eq_factorial, show 2 * (2 * m + 2) = 4 * m + 4 by omega]
  rw [hG1, hG2, Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.log_sqrt Real.pi_pos.le,
    log_factorial_eq_stirling (by omega : 1 ≤ m + 1),
    log_factorial_eq_stirling (by omega : 1 ≤ 2 * m + 2),
    log_factorial_eq_stirling (by omega : 1 ≤ 4 * m + 4)]
  have hM_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog_2M : Real.log (2 * ((m : ℝ) + 1)) = Real.log 2 + Real.log ((m : ℝ) + 1) :=
    Real.log_mul two_ne_zero hM_pos.ne'
  have hlog_4M : Real.log (2 * (2 * (m : ℝ) + 2)) =
      2 * Real.log 2 + Real.log ((m : ℝ) + 1) := by
    have heq : 2 * (2 * (m : ℝ) + 2) = 4 * ((m : ℝ) + 1) := by ring
    rw [heq, Real.log_mul (by norm_num) hM_pos.ne', hlog4]
  have hlog_8M : Real.log (2 * (4 * (m : ℝ) + 4)) =
      3 * Real.log 2 + Real.log ((m : ℝ) + 1) := by
    have heq : 2 * (4 * (m : ℝ) + 4) = 8 * ((m : ℝ) + 1) := by ring
    rw [heq, Real.log_mul (by norm_num) hM_pos.ne',
      show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog_2M' : Real.log (2 * (m : ℝ) + 2) = Real.log 2 + Real.log ((m : ℝ) + 1) := by
    have heq : 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) := by ring
    rw [heq, Real.log_mul two_ne_zero hM_pos.ne']
  have hlog_4M' : Real.log (4 * (m : ℝ) + 4) =
      2 * Real.log 2 + Real.log ((m : ℝ) + 1) := by
    have heq : 4 * (m : ℝ) + 4 = 4 * ((m : ℝ) + 1) := by ring
    rw [heq, Real.log_mul (by norm_num) hM_pos.ne', hlog4]
  push_cast
  rw [hlog4, hlog_2M, hlog_4M, hlog_8M, hlog_2M', hlog_4M']
  ring

private lemma abs_log_expectation_even_le {m : ℕ} (hm : 1 ≤ m) :
    |Real.log (((2 : ℝ) ^ (2 * m + 1) * (Real.Gamma (((2 * m : ℕ) + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma (((2 * m : ℕ) + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) +
      1 / (8 * ((2 * m : ℕ) + 2 : ℝ))| ≤ 8 / ((2 * m : ℕ) + 2 : ℝ) ^ 2 := by
  let S : ℕ → ℝ := fun k ↦ Real.log (Stirling.stirlingSeq k / Real.sqrt Real.pi)
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h2m2_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have h4m2_pos : (0 : ℝ) < 4 * (m : ℝ) + 2 := by positivity
  have hsplit : Real.log (((2 : ℝ) ^ (2 * m + 1) *
      (Real.Gamma (((2 * m : ℕ) + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma (((2 * m : ℕ) + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) +
      1 / (8 * ((2 * m : ℕ) + 2 : ℝ)) =
      (2 * (S m - 1 / (12 * (m : ℝ))) +
        (S (2 * m + 1) - 1 / (12 * (2 * (m : ℝ) + 1))) -
        (S (4 * m + 2) - 1 / (12 * (4 * (m : ℝ) + 2)))) +
      (((2 * (m : ℝ) + 1) * Real.log (1 - 1 / (2 * (m : ℝ) + 1)) + 1) +
        1 / (2 * (2 * (m : ℝ) + 1))) +
      (5 * (m : ℝ) + 8) / (48 * (m : ℝ) * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1)) := by
    rw [log_expectation_even hm]
    dsimp only [S]
    push_cast
    field_simp [hm_pos.ne', h2m1_pos.ne', h2m2_pos.ne', h4m2_pos.ne']
    ring
  have hs1 : 2 * |S m - 1 / (12 * (m : ℝ))| ≤ 2 / (144 * (m : ℝ) ^ 2) := by
    have h := log_stirlingSeq_div_sqrt_pi_sub_abs_le hm
    linarith [show 2 * (1 / (144 * (m : ℝ) ^ 2)) = 2 / (144 * (m : ℝ) ^ 2) by ring]
  have hs2 : |S (2 * m + 1) - 1 / (12 * (2 * (m : ℝ) + 1))| ≤
      1 / (144 * (2 * (m : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      log_stirlingSeq_div_sqrt_pi_sub_abs_le (by omega : 1 ≤ 2 * m + 1)
  have hs3 : |S (4 * m + 2) - 1 / (12 * (4 * (m : ℝ) + 2))| ≤
      1 / (144 * (4 * (m : ℝ) + 2) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      log_stirlingSeq_div_sqrt_pi_sub_abs_le (by omega : 1 ≤ 4 * m + 2)
  have hlog1sub : |((2 * (m : ℝ) + 1) * Real.log (1 - 1 / (2 * (m : ℝ) + 1)) + 1) +
      1 / (2 * (2 * (m : ℝ) + 1))| ≤ 1 / (2 * (m : ℝ) + 1) ^ 2 := by
    have hL := log_one_sub_bounds (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) + 1))
      (by rw [div_le_div_iff₀ h2m1_pos (by norm_num)]; linarith)
    have hlo : -(1 / (2 * (2 * (m : ℝ) + 1))) - 1 / (2 * (m : ℝ) + 1) ^ 2 ≤
        (2 * (m : ℝ) + 1) * Real.log (1 - 1 / (2 * (m : ℝ) + 1)) + 1 := by
      have h1 := mul_le_mul_of_nonneg_left hL.1 h2m1_pos.le
      have halg : (2 * (m : ℝ) + 1) * (-(1 / (2 * (m : ℝ) + 1)) -
          (1 / (2 * (m : ℝ) + 1)) ^ 2 / 2 - (1 / (2 * (m : ℝ) + 1)) ^ 3) + 1 =
          -(1 / (2 * (2 * (m : ℝ) + 1))) - 1 / (2 * (m : ℝ) + 1) ^ 2 := by
        field_simp [h2m1_pos.ne']; ring
      linarith
    have hhi : (2 * (m : ℝ) + 1) * Real.log (1 - 1 / (2 * (m : ℝ) + 1)) + 1 ≤
        -(1 / (2 * (2 * (m : ℝ) + 1))) := by
      have h1 := mul_le_mul_of_nonneg_left hL.2 h2m1_pos.le
      have halg : (2 * (m : ℝ) + 1) * (-(1 / (2 * (m : ℝ) + 1)) -
          (1 / (2 * (m : ℝ) + 1)) ^ 2 / 2) + 1 = -(1 / (2 * (2 * (m : ℝ) + 1))) := by
        field_simp [h2m1_pos.ne']; ring
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hb1 : 2 / (144 * (m : ℝ) ^ 2) ≤ 1 / (2 * (m : ℝ) + 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm']
  have hb2 : 1 / (144 * (2 * (m : ℝ) + 1) ^ 2) ≤ 1 / (2 * (m : ℝ) + 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm']
  have hb3 : 1 / (144 * (4 * (m : ℝ) + 2) ^ 2) ≤ 1 / (2 * (m : ℝ) + 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm']
  have hb4 : 1 / (2 * (m : ℝ) + 1) ^ 2 ≤ 4 / (2 * (m : ℝ) + 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm']
  have hb5 : |(5 * (m : ℝ) + 8) / (48 * (m : ℝ) * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1))| ≤
      1 / (2 * (m : ℝ) + 2) ^ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (5 * (m : ℝ) + 8) * ((m : ℝ) + 1) ≤ 12 * (m : ℝ) * (2 * (m : ℝ) + 1) := by
      nlinarith only [hm']
    nlinarith only [hm', h1]
  let A := 2 * (S m - 1 / (12 * (m : ℝ))) +
    (S (2 * m + 1) - 1 / (12 * (2 * (m : ℝ) + 1)))
  let B := S (4 * m + 2) - 1 / (12 * (4 * (m : ℝ) + 2))
  let C := ((2 * (m : ℝ) + 1) * Real.log (1 - 1 / (2 * (m : ℝ) + 1)) + 1) +
    1 / (2 * (2 * (m : ℝ) + 1))
  let D := (5 * (m : ℝ) + 8) / (48 * (m : ℝ) * (2 * (m : ℝ) + 1) * ((m : ℝ) + 1))
  have htri : |A - B + C + D| ≤
      2 * |S m - 1 / (12 * (m : ℝ))| +
      |S (2 * m + 1) - 1 / (12 * (2 * (m : ℝ) + 1))| + |B| + |C| + |D| := by
    have h1 := abs_add_le (A - B + C) D
    have h2 := abs_add_le (A - B) C
    have h3 := abs_sub_le A 0 B
    simp only [sub_zero, zero_sub, abs_neg] at h3
    have h4 := abs_add_le (2 * (S m - 1 / (12 * (m : ℝ))))
      (S (2 * m + 1) - 1 / (12 * (2 * (m : ℝ) + 1)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
    linarith
  have hsum : 1 / (2 * (m : ℝ) + 2) ^ 2 + 1 / (2 * (m : ℝ) + 2) ^ 2 +
      1 / (2 * (m : ℝ) + 2) ^ 2 + 4 / (2 * (m : ℝ) + 2) ^ 2 + 1 / (2 * (m : ℝ) + 2) ^ 2 =
      8 / (2 * (m : ℝ) + 2) ^ 2 := by ring
  rw [hsplit]
  push_cast
  calc |A - B + C + D|
      ≤ 2 * |S m - 1 / (12 * (m : ℝ))| +
          |S (2 * m + 1) - 1 / (12 * (2 * (m : ℝ) + 1))| + |B| + |C| + |D| := htri
    _ ≤ 1 / (2 * (m : ℝ) + 2) ^ 2 + 1 / (2 * (m : ℝ) + 2) ^ 2 +
          1 / (2 * (m : ℝ) + 2) ^ 2 + 4 / (2 * (m : ℝ) + 2) ^ 2 +
          1 / (2 * (m : ℝ) + 2) ^ 2 := by
        linarith [hs1.trans hb1, hs2.trans hb2, hs3.trans hb3, hlog1sub.trans hb4, hb5]
    _ = 8 / (2 * (m : ℝ) + 2) ^ 2 := hsum

private lemma abs_log_expectation_odd_le (m : ℕ) :
    |Real.log (((2 : ℝ) ^ ((2 * m + 1) + 1) *
      (Real.Gamma (((2 * m + 1 : ℕ) + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma (((2 * m + 1 : ℕ) + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) +
      1 / (8 * ((2 * m + 1 : ℕ) + 2 : ℝ))| ≤ 8 / ((2 * m + 1 : ℕ) + 2 : ℝ) ^ 2 := by
  let S : ℕ → ℝ := fun k ↦ Real.log (Stirling.stirlingSeq k / Real.sqrt Real.pi)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hM_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2M_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have h4M_pos : (0 : ℝ) < 4 * (m : ℝ) + 4 := by positivity
  have h2M1_pos : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
  have hpow : (2 * m + 1) + 1 = 2 * m + 2 := by omega
  have hsplit : Real.log (((2 : ℝ) ^ ((2 * m + 1) + 1) *
      (Real.Gamma (((2 * m + 1 : ℕ) + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma (((2 * m + 1 : ℕ) + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) +
      1 / (8 * ((2 * m + 1 : ℕ) + 2 : ℝ)) =
      (3 * (S (2 * m + 2) - 1 / (12 * (2 * (m : ℝ) + 2))) -
        2 * (S (m + 1) - 1 / (12 * ((m : ℝ) + 1))) -
        (S (4 * m + 4) - 1 / (12 * (4 * (m : ℝ) + 4)))) -
      1 / (16 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
    rw [hpow, log_expectation_odd m]
    dsimp only [S]
    push_cast
    field_simp [hM_pos.ne', h2M_pos.ne', h4M_pos.ne', h2M1_pos.ne']
    ring
  have hs1 : 3 * |S (2 * m + 2) - 1 / (12 * (2 * (m : ℝ) + 2))| ≤
      3 / (144 * (2 * (m : ℝ) + 2) ^ 2) := by
    have h := log_stirlingSeq_div_sqrt_pi_sub_abs_le (by omega : 1 ≤ 2 * m + 2)
    have h' : |S (2 * m + 2) - 1 / (12 * (2 * (m : ℝ) + 2))| ≤
        1 / (144 * (2 * (m : ℝ) + 2) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h
    linarith [show 3 * (1 / (144 * (2 * (m : ℝ) + 2) ^ 2)) =
      3 / (144 * (2 * (m : ℝ) + 2) ^ 2) by ring]
  have hs2 : 2 * |S (m + 1) - 1 / (12 * ((m : ℝ) + 1))| ≤
      2 / (144 * ((m : ℝ) + 1) ^ 2) := by
    have h := log_stirlingSeq_div_sqrt_pi_sub_abs_le (by omega : 1 ≤ m + 1)
    have h' : |S (m + 1) - 1 / (12 * ((m : ℝ) + 1))| ≤
        1 / (144 * ((m : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    linarith [show 2 * (1 / (144 * ((m : ℝ) + 1) ^ 2)) =
      2 / (144 * ((m : ℝ) + 1) ^ 2) by ring]
  have hs3 : |S (4 * m + 4) - 1 / (12 * (4 * (m : ℝ) + 4))| ≤
      1 / (144 * (4 * (m : ℝ) + 4) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      log_stirlingSeq_div_sqrt_pi_sub_abs_le (by omega : 1 ≤ 4 * m + 4)
  have hb1 : 3 / (144 * (2 * (m : ℝ) + 2) ^ 2) ≤ 1 / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm0]
  have hb2 : 2 / (144 * ((m : ℝ) + 1) ^ 2) ≤ 1 / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm0]
  have hb3 : 1 / (144 * (4 * (m : ℝ) + 4) ^ 2) ≤ 1 / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm0]
  have hb4 : 1 / (16 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) ≤ 1 / (2 * (m : ℝ) + 3) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm0]
  let A := 3 * (S (2 * m + 2) - 1 / (12 * (2 * (m : ℝ) + 2)))
  let B := 2 * (S (m + 1) - 1 / (12 * ((m : ℝ) + 1)))
  let C := S (4 * m + 4) - 1 / (12 * (4 * (m : ℝ) + 4))
  let D := 1 / (16 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))
  have htri : |A - B - C - D| ≤
      3 * |S (2 * m + 2) - 1 / (12 * (2 * (m : ℝ) + 2))| +
      2 * |S (m + 1) - 1 / (12 * ((m : ℝ) + 1))| + |C| + D := by
    have h1 := abs_sub (A - B - C) D
    have h2 := abs_sub (A - B) C
    have h3 := abs_sub A B
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
    have hB : |B| = 2 * |S (m + 1) - 1 / (12 * ((m : ℝ) + 1))| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_of_nonneg (by positivity : 0 ≤ D)] at h1
    linarith
  have hsum : 1 / (2 * (m : ℝ) + 3) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2 +
      1 / (2 * (m : ℝ) + 3) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2 ≤
      8 / (2 * (m : ℝ) + 3) ^ 2 := by
    have h4 : (4 : ℝ) / (2 * (m : ℝ) + 3) ^ 2 ≤ 8 / (2 * (m : ℝ) + 3) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm0]
    linarith [show 1 / (2 * (m : ℝ) + 3) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2 +
      1 / (2 * (m : ℝ) + 3) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2 =
      4 / (2 * (m : ℝ) + 3) ^ 2 by ring]
  rw [hsplit]
  push_cast
  calc |A - B - C - D|
      ≤ 3 * |S (2 * m + 2) - 1 / (12 * (2 * (m : ℝ) + 2))| +
          2 * |S (m + 1) - 1 / (12 * ((m : ℝ) + 1))| + |C| + D := htri
    _ ≤ 1 / (2 * (m : ℝ) + 3) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2 +
          1 / (2 * (m : ℝ) + 3) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2 := by
        linarith [hs1.trans hb1, hs2.trans hb2, hs3.trans hb3, hb4]
    _ ≤ 8 / (2 * (m : ℝ) + 3) ^ 2 := hsum
    _ = 8 / (2 * (m : ℝ) + 1 + 2) ^ 2 := by ring

private lemma abs_log_expectation_div_sqrt_two_add_le {n : ℕ} (hn : 2 ≤ n) :
    |Real.log (((2 : ℝ) ^ (n + 1) * (Real.Gamma ((n + 2 : ℝ) / 2)) ^ 2 /
      (Real.sqrt Real.pi * Real.Gamma ((n + 2 : ℝ) - 1 / 2))) / Real.sqrt 2) +
      1 / (8 * (n + 2 : ℝ))| ≤ 8 / (n + 2 : ℝ) ^ 2 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by omega]
    simpa using abs_log_expectation_even_le hm
  · simpa using abs_log_expectation_odd_le m

/-- Quantitative second-order asymptotic expansion of the expected distance on $S^{n+1}$
(Lemma `Lem:ExpectedValueHypersphere`, `20261026_distance.tex`, lines 618–621 and 654–658):
$$\mathbb{E}\|X - Y\| =
  \sqrt{2} - \frac{1}{4\sqrt{2}(n + 2)} + O\!\left(\frac{1}{(n + 2)^2}\right).$$ -/
theorem sphere_dist_expectation_isBigO :
    (fun n : ℕ ↦
      (∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))) -
        (Real.sqrt 2 - 1 / (4 * Real.sqrt 2 * (n + 2 : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ ((n + 2 : ℝ) ^ 2)⁻¹) := by
  simp_rw [sphere_dist_expectation]
  let E : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1) * (Real.Gamma ((n + 2 : ℝ) / 2)) ^ 2 /
    (Real.sqrt Real.pi * Real.Gamma ((n + 2 : ℝ) - 1 / 2))
  let L : ℕ → ℝ := fun n ↦ Real.log (E n / Real.sqrt 2)
  refine IsBigO.of_bound (17 * Real.sqrt 2) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn4 : (4 : ℝ) ≤ (n + 2 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by linarith
  have hL_err : |L n + 1 / (8 * (n + 2 : ℝ))| ≤ 8 / (n + 2 : ℝ) ^ 2 :=
    abs_log_expectation_div_sqrt_two_add_le hn
  have h8_le : 8 / (n + 2 : ℝ) ^ 2 ≤ 2 / (n + 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith only [hn4]
  have hL_abs : |L n| ≤ 3 / (n + 2 : ℝ) := by
    have htri : |L n| ≤ |L n + 1 / (8 * (n + 2 : ℝ))| + 1 / (8 * (n + 2 : ℝ)) := by
      calc |L n| = |(L n + 1 / (8 * (n + 2 : ℝ))) + (-(1 / (8 * (n + 2 : ℝ))))| := by ring_nf
        _ ≤ |L n + 1 / (8 * (n + 2 : ℝ))| + |-(1 / (8 * (n + 2 : ℝ)))| := abs_add_le _ _
        _ = |L n + 1 / (8 * (n + 2 : ℝ))| + 1 / (8 * (n + 2 : ℝ)) := by
            rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * (n + 2 : ℝ)))]
    have h18 : 1 / (8 * (n + 2 : ℝ)) ≤ 1 / (n + 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      linarith
    have hsum : 2 / (n + 2 : ℝ) + 1 / (n + 2 : ℝ) = 3 / (n + 2 : ℝ) := by ring
    linarith
  have hL_le1 : |L n| ≤ 1 := by
    have h34 : 3 / (n + 2 : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    exact hL_abs.trans h34
  have hL_sq : L n ^ 2 ≤ 9 / (n + 2 : ℝ) ^ 2 := by
    have hsq : L n ^ 2 ≤ (3 / (n + 2 : ℝ)) ^ 2 := by
      rw [← sq_abs (L n)]
      exact pow_le_pow_left₀ (abs_nonneg _) hL_abs 2
    have h9 : (3 / (n + 2 : ℝ)) ^ 2 = 9 / (n + 2 : ℝ) ^ 2 := by
      rw [div_pow]; norm_num
    linarith
  have hexp_rem : |Real.exp (L n) - 1 - L n| ≤ L n ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le hL_le1
  have hexp_bound : |Real.exp (L n) - (1 - 1 / (8 * (n + 2 : ℝ)))| ≤ 17 / (n + 2 : ℝ) ^ 2 := by
    have htri : |Real.exp (L n) - (1 - 1 / (8 * (n + 2 : ℝ)))| ≤
        |Real.exp (L n) - 1 - L n| + |L n + 1 / (8 * (n + 2 : ℝ))| := by
      have h1 := abs_add_le (Real.exp (L n) - 1 - L n) (L n + 1 / (8 * (n + 2 : ℝ)))
      convert h1 using 2
      ring
    have hsum : 9 / (n + 2 : ℝ) ^ 2 + 8 / (n + 2 : ℝ) ^ 2 = 17 / (n + 2 : ℝ) ^ 2 := by ring
    linarith
  have hE_pos : 0 < E n := by
    dsimp only [E]
    have : 0 < (n + 2 : ℝ) - 1 / 2 := by linarith
    positivity
  have hE_exp : E n = Real.sqrt 2 * Real.exp (L n) := by
    rw [Real.exp_log (div_pos hE_pos (Real.sqrt_pos.mpr two_pos)),
      mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr two_pos)]
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff_eq : E n - (Real.sqrt 2 - 1 / (4 * Real.sqrt 2 * (n + 2 : ℝ))) =
      Real.sqrt 2 * (Real.exp (L n) - (1 - 1 / (8 * (n + 2 : ℝ)))) := by
    rw [hE_exp]
    field_simp [Real.sqrt_ne_zero'.mpr two_pos, hn_pos.ne']
    nlinarith [hsqrt2_sq]
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℝ) ^ 2)⁻¹), hdiff_eq, abs_mul,
    abs_of_pos (Real.sqrt_pos.mpr two_pos)]
  calc Real.sqrt 2 * |Real.exp (L n) - (1 - 1 / (8 * (n + 2 : ℝ)))|
      ≤ Real.sqrt 2 * (17 / (n + 2 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_bound (Real.sqrt_nonneg _)
    _ = 17 * Real.sqrt 2 * ((n + 2 : ℝ) ^ 2)⁻¹ := by ring

/-- Second-order Stirling asymptotic expansion of the expected distance on $S^{n+1}$
(Lemma `Lem:ExpectedValueHypersphere`, `20261026_distance.tex`, lines 618–621 and 654–658):
$$\lim_{n \to \infty} (n + 2)\bigl(\mathbb{E}\|X - Y\| - \sqrt{2}\bigr) = -\frac{1}{4\sqrt{2}}.$$ -/
theorem sphere_dist_expectation_stirling :
    Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) *
        ((∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))) -
          Real.sqrt 2))
      atTop (nhds (-(1 / (4 * Real.sqrt 2)))) := by
  let E : ℕ → ℝ := fun n ↦
    ∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))
  obtain ⟨C, hC⟩ := sphere_dist_expectation_isBigO.bound
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  have hinv : Tendsto (fun n : ℕ ↦ C / (n + 2 : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hbound := hN n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 2 : ℝ) ^ 2)⁻¹)] at hbound
  have hsub : (n + 2 : ℝ) * (E n - Real.sqrt 2) - -(1 / (4 * Real.sqrt 2)) =
      (n + 2 : ℝ) * (E n - (Real.sqrt 2 - 1 / (4 * Real.sqrt 2 * (n + 2 : ℝ)))) := by
    field_simp [hn_pos.ne', Real.sqrt_ne_zero'.mpr two_pos]
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos]
  calc (n + 2 : ℝ) * |E n - (Real.sqrt 2 - 1 / (4 * Real.sqrt 2 * (n + 2 : ℝ)))|
      ≤ (n + 2 : ℝ) * (C * ((n + 2 : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hbound hn_pos.le
    _ = C / (n + 2 : ℝ) := by field_simp [hn_pos.ne']

/-- Asymptotic expected distance between two independent uniform points on $S^{n+1}$
(Lemma `Lem:ExpectedValueHypersphere`, `20261026_distance.tex`, lines 616 and 620):
$$\lim_{n \to \infty} \mathbb{E}\|X - Y\| = \sqrt{2}.$$ -/
theorem tendsto_sphere_dist_expectation :
    Tendsto (fun n : ℕ ↦
        ∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))))
      atTop (nhds (Real.sqrt 2)) := by
  let E : ℕ → ℝ := fun n ↦
    ∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiff : Tendsto (fun n : ℕ ↦ E n - Real.sqrt 2) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ E n - Real.sqrt 2) =
        fun n : ℕ ↦ ((n + 2 : ℝ) * (E n - Real.sqrt 2)) * (1 / (n + 2 : ℝ)) := by
      ext n
      have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      field_simp [hpos.ne']
    rw [heq]
    simpa using sphere_dist_expectation_stirling.mul hinv
  simpa using hdiff.add_const (Real.sqrt 2)

/-! ### 3. Second Moment and Variance Asymptotics (`Lem:VarianceHypersphere`) -/

/-- Exact second moment of the Euclidean distance between two independent uniform points on
$S^{n+1}$ (`20261026_distance.tex`, lines 678–684): $\mathbb{E}[\|X - Y\|^2] = 2$. -/
theorem sphere_dist_second_moment (n : ℕ) :
    ∫ q, ‖q.1 - q.2‖ ^ 2 ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))) = 2 := by
  rw [integral_prod_coneMeasure_two_sub_norm n (continuous_pow 2)]
  let μ : Measure (EuclideanSpace ℝ (Fin (n + 2))) := coneMeasure 2 (n + 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
  let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hae : (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖e₀ - y‖ ^ 2) =ᵐ[μ]
      fun y ↦ 2 - 2 * y 0 := by
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with y hy
    rw [norm_sub_sq_real, he₀, hy, EuclideanSpace.inner_single_left]; simp; ring
  rw [integral_congr_ae hae]
  have hint_y0 : Integrable (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 0) μ := by
    refine Integrable.of_bound
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).aestronglyMeasurable 1 ?_
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with y hy
    have h0 : |y 0| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) y (0 : Fin (n + 2)))
    simpa [Real.norm_eq_abs, hy] using h0
  rw [integral_sub (integrable_const 2) (hint_y0.const_mul 2), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hy0_zero : (∫ y : EuclideanSpace ℝ (Fin (n + 2)), y 0 ∂μ) = 0 := by
    let negMap : EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
      LinearIsometryEquiv.neg ℝ
    have hmp : μ.map negMap = μ := coneMeasure_two_map_linearIsometryEquiv negMap
    have hneg : (∫ y : EuclideanSpace ℝ (Fin (n + 2)), y 0 ∂μ) =
        -(∫ y : EuclideanSpace ℝ (Fin (n + 2)), y 0 ∂μ) := by
      conv_lhs => rw [← hmp]
      rw [integral_map negMap.continuous.aemeasurable
        (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).aestronglyMeasurable]
      simp [negMap, integral_neg]
    linarith
  rw [hy0_zero]
  ring

/-- Exact variance of the Euclidean distance between two independent uniform points on $S^{n+1}$
(Lemma `Lem:VarianceHypersphere`, first claim, `20261026_distance.tex`, lines 663–670). -/
theorem sphere_dist_variance (n : ℕ) :
    ProbabilityTheory.variance
        (fun q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖q.1 - q.2‖)
        ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))) =
      2 - ((2 : ℝ) ^ (n + 1) * (Real.Gamma ((n + 2 : ℝ) / 2)) ^ 2 /
        (Real.sqrt Real.pi * Real.Gamma ((n + 2 : ℝ) - 1 / 2))) ^ 2 := by
  have : IsProbabilityMeasure (coneMeasure 2 (n + 2)) :=
    isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
  let μ2 := (coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))
  have : IsProbabilityMeasure μ2 := Measure.prod.instIsProbabilityMeasure _ _
  obtain ⟨hae1, hae2⟩ := ae_fst_snd_norm_eq_one n
  have hmem : MemLp
      (fun q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖q.1 - q.2‖)
      2 μ2 := by
    refine MemLp.of_bound (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable 2 ?_
    filter_upwards [hae1, hae2] with q hq1 hq2
    simp only [Real.norm_eq_abs, abs_norm]
    calc ‖q.1 - q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := norm_sub_le _ _
      _ = 2 := by rw [hq1, hq2]; norm_num
  rw [ProbabilityTheory.variance_eq_sub hmem]
  change (∫ q, ‖q.1 - q.2‖ ^ 2 ∂μ2) - (∫ q, ‖q.1 - q.2‖ ∂μ2) ^ 2 = _
  rw [sphere_dist_second_moment n, sphere_dist_expectation n]

/-- Variance scaling law for the distance between two independent uniform points on $S^{n+1}$
(Lemma `Lem:VarianceHypersphere`, second claim, `20261026_distance.tex`, lines 673 and 686–692):
$$\lim_{n \to \infty} 2(n + 2)\,\mathrm{Var}(\|X - Y\|) = 1.$$ -/
theorem tendsto_two_mul_sphere_dist_variance :
    Tendsto (fun n : ℕ ↦ 2 * (n + 2 : ℝ) *
        ProbabilityTheory.variance
          (fun q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖q.1 - q.2‖)
          ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))))
      atTop (nhds 1) := by
  let E : ℕ → ℝ := fun n ↦
    ∫ q, ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2)))
  have hvar : ∀ n : ℕ,
      2 * (n + 2 : ℝ) *
        ProbabilityTheory.variance
          (fun q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) ↦ ‖q.1 - q.2‖)
          ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))) =
        (-2) * ((n + 2 : ℝ) * (E n - Real.sqrt 2)) * (E n + Real.sqrt 2) := by
    intro n
    rw [sphere_dist_variance n]
    dsimp only [E]
    rw [sphere_dist_expectation n]
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsqrt2]
  simp_rw [hvar]
  have hlim := ((sphere_dist_expectation_stirling.const_mul (-2 : ℝ)).mul
    (tendsto_sphere_dist_expectation.add_const (Real.sqrt 2)))
  convert hlim using 2
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (-2 : ℝ) * -(1 / (4 * Real.sqrt 2)) * (Real.sqrt 2 + Real.sqrt 2) = 1 := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]
    linarith [hsqrt2]
  exact h1.symm


end Papers.arxiv_2512_24367
