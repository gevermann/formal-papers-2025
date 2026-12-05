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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2512_24367.Defs
public import Papers.arxiv_2512_24367.GeneralizedGaussian
public import Papers.arxiv_2512_24367.Preliminaries
public import Papers.arxiv_2512_24367.SchechtmanZinn

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.Distributions.Scheffe
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ChiSquared


/-!
# Cumulative Distribution Function of Distances on Euclidean Spheres

Rotational invariance of the normalized Euclidean cone measure and exact Beta-type and
trigonometric cumulative distribution formulas for the distance between two independent uniform
points on $S^{n+1} = \partial B_2^{n+2}$ (`20261026_distance.tex`, Section 3, lines 529–606;
Lemma `lem:DistribDistSphere`, lines 569–606).

## Main declarations

- `Papers.arxiv_2512_24367.coneMeasure_two_map_linearIsometryEquiv`,
  `Papers.arxiv_2512_24367.ae_norm_eq_one_coneMeasure_two`,
  `Papers.arxiv_2512_24367.ae_fst_snd_norm_eq_one`.
- `Papers.arxiv_2512_24367.sphere_coord_tail_eq_integral`,
  `Papers.arxiv_2512_24367.coneMeasure_two_map_coord_zero_eq_withDensity`.
- `Papers.arxiv_2512_24367.sphere_dist_cdf_eq_basis`,
  `Papers.arxiv_2512_24367.sphere_dist_cdf_eq_integral`,
  `Papers.arxiv_2512_24367.sphere_dist_cdf_eq_sin_integral`.

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 3 (lines 529–606; Lemma `lem:DistribDistSphere`, lines 569–606):
    `coneMeasure_two_map_linearIsometryEquiv`, `sphere_dist_cdf_eq_integral`,
    `sphere_dist_cdf_eq_sin_integral`.

## Implementation notes

- The `n + 2` indexing starts at $S^1 = \partial B_2^2$, avoiding lower-dimensional Beta/Gamma
  poles while preserving the `atTop` limit.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2512_24367


/-! ### 1. Orthogonal Invariance and Exact Distance CDF on $S^{n+1}$ -/

/-- Orthogonal invariance of the Euclidean cone measure `coneMeasure 2 n`: pushing forward by any
linear isometry equivalence $U \in O(n)$ preserves `coneMeasure 2 n`. -/
theorem coneMeasure_two_map_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (coneMeasure 2 n).map U = coneMeasure 2 n := by
  have hU_meas : Measurable U := U.continuous.measurable
  have hU_mp : MeasurePreserving U volume volume := U.measurePreserving
  have hpre_ball : U ⁻¹' lpBall 2 n = lpBall 2 n := by
    ext x
    simp only [Set.mem_preimage, mem_lpBall_iff zero_lt_two, lpNorm_two, U.norm_map]
  have hunif : (lpBallUniformMeasure 2 n).map U = lpBallUniformMeasure 2 n := by
    ext E hE
    rw [Measure.map_apply hU_meas hE, lpBallUniformMeasure_def,
      ProbabilityTheory.cond_apply (measurableSet_lpBall 2 n),
      ProbabilityTheory.cond_apply (measurableSet_lpBall 2 n)]
    congr 1
    conv_lhs => rw [← hpre_ball, ← Set.preimage_inter]
    exact hU_mp.measure_preimage ((measurableSet_lpBall 2 n).inter hE).nullMeasurableSet
  have hcomm : (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘ radialProj 2 =
      radialProj 2 ∘ U := by
    ext x
    simp only [Function.comp_apply, radialProj_def, lpNorm_two, U.norm_map, map_smul]
  rw [coneMeasure_def, Measure.map_map hU_meas (measurable_radialProj 2 n), hcomm,
    ← Measure.map_map (measurable_radialProj 2 n) hU_meas, hunif]

private def householderReflection {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := y - (2 * inner ℝ y u / ‖u‖ ^ 2) • u
  invFun y := y - (2 * inner ℝ y u / ‖u‖ ^ 2) • u
  map_add' y z := by rw [inner_add_left, mul_add, add_div, add_smul]; abel
  map_smul' r y := by
    rw [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]; congr 2; ring
  left_inv y := by
    dsimp only
    by_cases hu : u = 0
    · simp [hu]
    · have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hinner : inner ℝ (y - (2 * inner ℝ y u / ‖u‖ ^ 2) • u) u = -inner ℝ y u := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hun]
        ring
      rw [hinner, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv y := by
    dsimp only
    by_cases hu : u = 0
    · simp [hu]
    · have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hinner : inner ℝ (y - (2 * inner ℝ y u / ‖u‖ ^ 2) • u) u = -inner ℝ y u := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hun]
        ring
      rw [hinner, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' y := by
    by_cases hu : u = 0
    · simp [hu]
    · have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
      have hsq : ‖y - (2 * inner ℝ y u / ‖u‖ ^ 2) • u‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [hun]; ring
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg y))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma exists_linearIsometryEquiv_apply_eq {d : ℕ}
    {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), U v = x := by
  by_cases hvx : v = x
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hvx⟩
  · refine ⟨householderReflection (v - x), ?_⟩
    have hun : ‖v - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx))
    have hnorm : ‖v - x‖ ^ 2 = 2 * (1 - inner ℝ v x) := by rw [norm_sub_sq_real, hv, hx]; ring
    have hinner : inner ℝ v (v - x) = 1 - inner ℝ v x := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hv, one_pow]
    change v - (2 * inner ℝ v (v - x) / ‖v - x‖ ^ 2) • (v - x) = x
    have hcoeff : 2 * inner ℝ v (v - x) / ‖v - x‖ ^ 2 = 1 := by
      rw [hnorm, hinner]
      have hne1 : 1 - inner ℝ v x ≠ 0 := fun h0 ↦ hun (by rw [hnorm, h0, mul_zero])
      field_simp [hne1]
    rw [hcoeff, one_smul, sub_sub_cancel]

lemma ae_norm_eq_one_coneMeasure_two (n : ℕ) :
    ∀ᵐ x ∂coneMeasure 2 (n + 2), ‖x‖ = 1 := by
  rw [coneMeasure_def, ae_map_iff (measurable_radialProj 2 (n + 2)).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  have h0 : lpBallUniformMeasure 2 (n + 2) {0} = 0 := by
    rw [lpBallUniformMeasure_def, ProbabilityTheory.cond_apply (measurableSet_lpBall 2 (n + 2)),
      measure_mono_null Set.inter_subset_right (measure_singleton _), mul_zero]
  refine measure_mono_null (fun x hx ↦ ?_) h0
  by_contra hx0
  apply hx
  simp only [Set.mem_ofPred_eq, radialProj_def, lpNorm_two, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]

/-- Reduction of the two-point distance CDF on $S^{n+1}$ to the single-point distance from the
first standard basis vector $e_0$ (`20261026_distance.tex`, lines 529–547). -/
theorem sphere_dist_cdf_eq_basis (n : ℕ) (t : ℝ) :
    ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))).real {q | ‖q.1 - q.2‖ ≤ t} =
      (coneMeasure 2 (n + 2)).real {y | ‖EuclideanSpace.single 0 1 - y‖ ≤ t} := by
  let μ : Measure (EuclideanSpace ℝ (Fin (n + 2))) := coneMeasure 2 (n + 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
  let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmeas_pair : MeasurableSet {q : EuclideanSpace ℝ (Fin (n + 2)) ×
      EuclideanSpace ℝ (Fin (n + 2)) | ‖q.1 - q.2‖ ≤ t} :=
    isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const |>.measurableSet
  have hae_slice : ∀ᵐ x ∂μ, μ {y | ‖x - y‖ ≤ t} = μ {y | ‖e₀ - y‖ ≤ t} := by
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with x hx_norm
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq he₀ hx_norm
    have hmeas_x : MeasurableSet {y : EuclideanSpace ℝ (Fin (n + 2)) | ‖x - y‖ ≤ t} :=
      isClosed_le (continuous_const.sub continuous_id).norm continuous_const |>.measurableSet
    have hpre : U ⁻¹' {y | ‖x - y‖ ≤ t} = {y | ‖e₀ - y‖ ≤ t} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hU, ← map_sub, U.norm_map]
    dsimp only [μ]
    conv_lhs => rw [← coneMeasure_two_map_linearIsometryEquiv U]
    rw [Measure.map_apply U.continuous.measurable hmeas_x, hpre]
  have hprod : (μ.prod μ) {q | ‖q.1 - q.2‖ ≤ t} = μ {y | ‖e₀ - y‖ ≤ t} := by
    rw [Measure.prod_apply hmeas_pair]
    have hcongr : (fun x ↦ μ (Prod.mk x ⁻¹' {q | ‖q.1 - q.2‖ ≤ t})) =ᵐ[μ]
        fun _ ↦ μ {y | ‖e₀ - y‖ ≤ t} := hae_slice
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]
  simp only [Measure.real, hprod, μ, e₀]

private lemma genGaussianMeasure_two_eq_gaussianReal :
    genGaussianMeasure 2 = gaussianReal 0 1 := by
  have hconst : genGaussianConst 2 = Real.sqrt (2 * Real.pi) := by
    rw [genGaussianConst_def, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num)]
    ring
  have hpdf : ∀ x : ℝ, genGaussianPDF 2 x = gaussianPDFReal 0 1 x := fun x ↦ by
    rw [genGaussianPDF_def, hconst, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.rpow_two, sq_abs]
  ext s hs
  rw [genGaussianMeasure_def, withDensity_apply _ hs, gaussianReal_apply 0 one_ne_zero s]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [gaussianPDF_def, hpdf]

lemma integrable_betaPDFReal_volume {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (ProbabilityTheory.betaPDFReal α β) volume := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.betaMeasure α β) :=
    integrable_const (1 : ℝ)
  simpa only [smul_eq_mul, mul_one] using
    (TauCeti.Probability.integrable_betaMeasure_iff hα hβ).mp h1

private lemma beta_half_eq (n : ℕ) :
    (ProbabilityTheory.beta (1 / 2) (((n : ℝ) + 1) / 2))⁻¹ =
      Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2)) := by
  rw [ProbabilityTheory.beta, inv_div, Real.Gamma_one_half_eq, mul_comm (Real.sqrt Real.pi)]
  congr 2
  ring

private lemma betaPDFReal_half_sq_mul (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x * ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2) (x ^ 2) =
      2 * (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
        (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_lt : x ^ 2 < 1 := by nlinarith
  rw [ProbabilityTheory.betaPDFReal, ite_eq_left ⟨hx2_pos, hx2_lt⟩]
  have hpow_x : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) * x = 1 := by
    have heq : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) = x⁻¹ := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le,
        show ((2 : ℕ) : ℝ) * (1 / 2 - 1) = -1 by norm_num, Real.rpow_neg_one]
    rw [heq, inv_mul_cancel₀ hx0.ne']
  have hexp_eq : ((n : ℝ) + 1) / 2 - 1 = ((n + 2 : ℝ) - 3) / 2 := by ring
  rw [one_div (ProbabilityTheory.beta _ _), beta_half_eq n, hexp_eq]
  calc 2 * x * ((Real.Gamma ((n + 2 : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
          (x ^ 2) ^ ((1 / 2 : ℝ) - 1) * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
      = 2 * (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
          ((x ^ 2) ^ ((1 / 2 : ℝ) - 1) * x) * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by ring
    _ = 2 * (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
          (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by rw [hpow_x, mul_one]

private lemma half_betaMeasure_real_Icc_sq (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 / 2 : ℝ) * (ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2)).real
        (Set.Icc (a ^ 2) 1) =
      (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
        ∫ x in Set.Icc a 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rcases eq_or_lt_of_le ha1 with rfl | _ha_lt
  · rw [one_pow, Set.Icc_self, Measure.real,
      TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _)]
    simp
  · have hmeas_eq :
        (ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2)).real (Set.Icc (a ^ 2) 1) =
          ∫ y in Set.Ioo (a ^ 2) 1,
            ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2) y := by
      rw [Measure.real, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_betaPDFReal_volume hα hβ).integrableOn
          (ae_of_all _ fun _ ↦ TauCeti.Probability.betaPDFReal_nonneg hα hβ _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
          TauCeti.Probability.betaPDFReal_nonneg hα hβ x),
        MeasureTheory.integral_Icc_eq_integral_Ioo]
    have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioo a 1 = Set.Ioo (a ^ 2) 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨fun ⟨x, ⟨hxa, hx1⟩, hxy⟩ ↦ hxy ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨hya, hy1⟩ ↦ ?_⟩
      have hy0 : 0 < y := lt_of_le_of_lt (sq_nonneg a) hya
      exact ⟨Real.sqrt y, ⟨(Real.sqrt_sq ha0) ▸ Real.sqrt_lt_sqrt (sq_nonneg a) hya,
        (Real.sqrt_one) ▸ Real.sqrt_lt_sqrt hy0.le hy1⟩, Real.sq_sqrt hy0.le⟩
    have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo a 1) := fun x hx y hy hxy ↦ by
      have hx0 : 0 ≤ x := le_trans ha0 hx.1.le
      have hy0 : 0 ≤ y := le_trans ha0 hy.1.le
      nlinarith
    have hderiv : ∀ x ∈ Set.Ioo a 1, HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Set.Ioo a 1) x :=
      fun x _ ↦ ((hasDerivAt_pow 2 x).hasDerivWithinAt.congr_deriv (by ring))
    have hsubst := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2))
    rw [himg] at hsubst
    rw [hmeas_eq, hsubst, MeasureTheory.integral_Icc_eq_integral_Ioo, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hx0),
      show (1 / 2 : ℝ) * (2 * x * ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2)
        (x ^ 2)) =
        (1 / 2 : ℝ) * (2 * x * ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2)
          (x ^ 2)) from rfl,
      betaPDFReal_half_sq_mul n hx0 hx.2]
    ring

lemma integrableOn_Icc_one_sub_sq_rpow (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)) (Set.Icc (-1 : ℝ) 1) := by
  have hint_01 : IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
      (Set.Icc (0 : ℝ) 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioo]
    have hβ_int : IntegrableOn
        (ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2)) (Set.Ioo 0 1) :=
      (integrable_betaPDFReal_volume (by norm_num) (by positivity)).integrableOn
    have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨fun ⟨x, ⟨hx0, hx1⟩, hxy⟩ ↦ hxy ▸ ⟨sq_pos_of_pos hx0, by nlinarith⟩, fun ⟨hy0, hy1⟩ ↦
        ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy0,
          (Real.sqrt_one) ▸ Real.sqrt_lt_sqrt hy0.le hy1⟩, Real.sq_sqrt hy0.le⟩⟩
    have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Set.Ioo 0 1) x :=
      fun x _ ↦ ((hasDerivAt_pow 2 x).hasDerivWithinAt.congr_deriv (by ring))
    have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioo (0 : ℝ) 1) :=
      fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1]
    rw [← himg] at hβ_int
    have hpull : IntegrableOn (fun x : ℝ ↦
        |(2 * x)| • ProbabilityTheory.betaPDFReal (1 / 2) (((n : ℝ) + 1) / 2) (x ^ 2))
        (Set.Ioo 0 1) :=
      (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hderiv hinj _).mp hβ_int
    let C := Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
    have hC_ne : C ≠ 0 := by dsimp only [C]; positivity
    refine IntegrableOn.congr_fun (hpull.const_mul ((2 * C)⁻¹)) (fun x hx ↦ ?_) measurableSet_Ioo
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hx.1), betaPDFReal_half_sq_mul n hx.1 hx.2]
    dsimp only [C]
    field_simp [hC_ne]
  have hint_neg : IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 0) := by
    have himg : Neg.neg '' Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 0 := by
      ext x; simp only [Set.mem_image, Set.mem_Icc]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨by linarith [hy.2], by linarith [hy.1]⟩,
        fun hx ↦ ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg x⟩⟩
    rw [← himg]
    have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
      (fun x : ℝ ↦ (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))).mpr (by simpa [neg_sq] using hint_01)
    simpa [neg_sq] using hpull
  rw [← Set.Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
  exact hint_neg.union hint_01

private lemma genGaussianVecMeasure_two_map_coord_div_norm (n : ℕ) :
    let P := genGaussianVecMeasure 2 (n + 2)
    let U₀ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun g ↦ g 0 / ‖g‖
    (∀ᵐ u ∂P.map U₀, u ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (P.map U₀).map (fun u : ℝ ↦ -u) = P.map U₀ ∧
    (P.map U₀).map (fun u : ℝ ↦ u ^ 2) =
      ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2) := by
  intro P U₀
  have hP_eq : P = (Measure.pi (fun _ : Fin (n + 2) ↦ gaussianReal 0 1)).map
      (@WithLp.toLp 2 (Fin (n + 2) → ℝ)) := by
    simp only [P, genGaussianVecMeasure_def, genGaussianMeasure_two_eq_gaussianReal]; rfl
  let μPi : Measure (Fin (n + 2) → ℝ) := Measure.pi (fun _ : Fin (n + 2) ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure μPi := Measure.pi.instIsProbabilityMeasure _
  have : IsProbabilityMeasure P := isProbabilityMeasure_genGaussianVecMeasure (by norm_num) _
  have htoLp_meas : Measurable (@WithLp.toLp 2 (Fin (n + 2) → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).measurable
  have hU₀_meas : Measurable U₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable.div continuous_norm.measurable
  have hcoord_indep : iIndepFun (fun j : Fin (n + 2) ↦ fun c : Fin (n + 2) → ℝ ↦ c j) μPi :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcoord_law : ∀ j : Fin (n + 2),
      HasLaw (fun c : Fin (n + 2) → ℝ ↦ c j) (gaussianReal 0 1) μPi :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hX₀_law : HasLaw (fun c : Fin (n + 2) → ℝ ↦ c 0 ^ 2)
      (gammaMeasure (1 / 2) (1 / 2)) μPi := by
    refine ⟨((measurable_pi_apply 0).pow_const 2).aemeasurable, ?_⟩
    have hsq : (fun c : Fin (n + 2) → ℝ ↦ c 0 ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ fun c ↦ c 0 := rfl
    have hsq_meas0 : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
    rw [hsq, ← Measure.map_map hsq_meas0 (measurable_pi_apply 0), (hcoord_law 0).map_eq,
      TauCeti.Probability.gaussianReal_map_sq,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
  have hR₂_law : HasLaw (fun c : Fin (n + 2) → ℝ ↦ ∑ i : Fin (n + 1), c i.succ ^ 2)
      (gammaMeasure (((n : ℝ) + 1) / 2) (1 / 2)) μPi := by
    have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
      (hcoord_indep.precomp (Fin.succ_injective (n := n + 1))) (fun i ↦ hcoord_law i.succ)
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hsum
    exact ⟨hsum.aemeasurable, hsum.map_eq.trans
      (TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity))⟩
  have hindep_XR : IndepFun (fun c : Fin (n + 2) → ℝ ↦ c 0 ^ 2)
      (fun c : Fin (n + 2) → ℝ ↦ ∑ i : Fin (n + 1), c i.succ ^ 2) μPi := by
    have hdisj : Disjoint ({0} : Finset (Fin (n + 2))) (Finset.univ.image Fin.succ) := by
      rw [Finset.disjoint_singleton_left]; simp
    have hfin := hcoord_indep.indepFun_finset {0} (Finset.univ.image Fin.succ) hdisj
      (fun _ ↦ measurable_pi_apply _)
    exact hfin.comp ((measurable_pi_apply (X := fun _ ↦ ℝ)
        (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset (Fin (n + 2))))).pow_const 2)
      (Finset.measurable_sum _ fun (i : Fin (n + 1)) _ ↦
        (measurable_pi_apply (X := fun _ ↦ ℝ)
          (⟨i.succ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
            Finset.univ.image Fin.succ)).pow_const 2)
  have hsq_meas : Measurable (fun u : ℝ ↦ u ^ 2) := by fun_prop
  have hsq_law : (P.map U₀).map (fun u : ℝ ↦ u ^ 2) =
      ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2) := by
    have hbeta := TauCeti.Probability.hasLaw_div_add_gammaMeasure_of_indepFun
      (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) hindep_XR hX₀_law hR₂_law
    rw [Measure.map_map hsq_meas hU₀_meas, hP_eq,
      Measure.map_map (hsq_meas.comp hU₀_meas) htoLp_meas, ← hbeta.map_eq]
    congr 1; ext c
    simp only [Function.comp_apply, U₀, div_pow, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ]
  have hsymm : (P.map U₀).map (fun u : ℝ ↦ -u) = P.map U₀ := by
    let flip : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) := fun c ↦ Function.update c 0 (-c 0)
    have hflip_meas : Measurable flip :=
      Measurable.of_eval fun j ↦ by
        by_cases hj : j = 0
        · subst hj
          have h0 : (fun c : Fin (n + 2) → ℝ ↦ flip c 0) = fun c ↦ -c 0 := by ext c; simp [flip]
          rw [h0]; exact (measurable_pi_apply 0).neg
        · have hjf : (fun c : Fin (n + 2) → ℝ ↦ flip c j) = fun c ↦ c j := by
            ext c; simp [flip, hj]
          rw [hjf]; exact measurable_pi_apply j
    have hflip_mp : MeasurePreserving flip μPi μPi := by
      refine ⟨hflip_meas, ?_⟩
      dsimp only [μPi]
      refine (Measure.pi_eq (μ := fun _ : Fin (n + 2) ↦ gaussianReal 0 1) fun s hs ↦ ?_).symm
      rw [Measure.map_apply hflip_meas (MeasurableSet.univ_pi hs)]
      have hpre : flip ⁻¹' Set.pi Set.univ s =
          Set.pi Set.univ fun j : Fin (n + 2) ↦ if j = 0 then Neg.neg ⁻¹' s j else s j := by
        ext c; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, flip,
          Function.update_apply]
        refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
        · split_ifs with hj
          · subst hj; simpa using h 0
          · simpa [hj] using h j
        · have hj' := h j
          split_ifs at hj' ⊢ with hj
          · subst hj; simpa using hj'
          · simpa [hj] using hj'
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · subst hj; rw [← Measure.map_apply measurable_neg (hs 0), gaussianReal_map_neg, neg_zero]
      · rfl
    rw [Measure.map_map measurable_neg hU₀_meas, hP_eq,
      Measure.map_map (measurable_neg.comp hU₀_meas) htoLp_meas,
      Measure.map_map hU₀_meas htoLp_meas]
    change Measure.map (Neg.neg ∘ U₀ ∘ @WithLp.toLp 2 (Fin (n + 2) → ℝ))
        (Measure.pi fun _ : Fin (n + 2) ↦ gaussianReal 0 1) =
      Measure.map (U₀ ∘ @WithLp.toLp 2 (Fin (n + 2) → ℝ))
        (Measure.pi fun _ : Fin (n + 2) ↦ gaussianReal 0 1)
    have hflip_map : Measure.map flip (Measure.pi fun _ : Fin (n + 2) ↦ gaussianReal 0 1) =
        Measure.pi fun _ : Fin (n + 2) ↦ gaussianReal 0 1 := hflip_mp.map_eq
    rw [← hflip_map, Measure.map_map (hU₀_meas.comp htoLp_meas) hflip_mp.measurable]
    congr 1; ext c
    have hnorm_flip : ‖@WithLp.toLp 2 (Fin (n + 2) → ℝ) (flip c)‖ =
        ‖@WithLp.toLp 2 (Fin (n + 2) → ℝ) c‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_succ]; conv_rhs => rw [Fin.sum_univ_succ]
      simp [flip]
    simp only [Function.comp_apply, U₀, flip, Function.update_self, hnorm_flip, neg_div]
  have hae_Ioo : ∀ᵐ u ∂P.map U₀, u ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hae_sq : ∀ᵐ u ∂P.map U₀, u ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      change (P.map U₀) ((fun u : ℝ ↦ u ^ 2) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
      rw [← Measure.map_apply hsq_meas measurableSet_Ioo.compl, hsq_law]
      exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
    filter_upwards [hae_sq] with u hu
    simp only [Set.mem_Ioo] at hu ⊢
    exact ⟨by by_contra hle; push Not at hle; nlinarith [hu.2],
      by by_contra hge; push Not at hge; nlinarith [hu.2]⟩
  exact ⟨hae_Ioo, hsymm, hsq_law⟩

lemma sphere_coord_tail_eq_integral (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    (coneMeasure 2 (n + 2)).real {y | a ≤ y 0} =
      (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
        ∫ x in Set.Icc a 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
  let P := genGaussianVecMeasure 2 (n + 2)
  let U₀ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun g ↦ g 0 / ‖g‖
  let μ_U := P.map U₀
  have : IsProbabilityMeasure P := isProbabilityMeasure_genGaussianVecMeasure (by norm_num) _
  have hU₀_meas : Measurable U₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable.div continuous_norm.measurable
  have : IsProbabilityMeasure μ_U :=
    ⟨by rw [Measure.map_apply hU₀_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨hae_Ioo, hsymm_raw, hsq_law_raw⟩ := genGaussianVecMeasure_two_map_coord_div_norm n
  have hsymm : μ_U.map (fun u : ℝ ↦ -u) = μ_U := hsymm_raw
  have hsq_law : μ_U.map (fun u : ℝ ↦ u ^ 2) =
      ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2) := hsq_law_raw
  have hP0 : P {0} = 0 := by
    have hm0 : P.map (fun g : EuclideanSpace ℝ (Fin (n + 2)) ↦ g 0) = gaussianReal 0 1 := by
      simp only [P, genGaussianVecMeasure_def, genGaussianMeasure_two_eq_gaussianReal]
      have htoLp_meas : Measurable (⇑(WithLp.equiv 2 (Fin (n + 2) → ℝ)).symm) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).measurable
      rw [Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable
        htoLp_meas]
      exact (measurePreserving_eval _ 0).map_eq
    have hsub0 : ({0} : Set (EuclideanSpace ℝ (Fin (n + 2)))) ⊆ {g | g 0 = 0} :=
      fun g hg ↦ by simp [Set.mem_singleton_iff.mp hg]
    refine measure_mono_null hsub0 ?_
    have hpre0 : ({g : EuclideanSpace ℝ (Fin (n + 2)) | g 0 = 0} : Set _) =
        (fun g : EuclideanSpace ℝ (Fin (n + 2)) ↦ g 0) ⁻¹' {0} := rfl
    rw [hpre0, ← Measure.map_apply (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable
      (measurableSet_singleton 0), hm0, gaussianReal_apply 0 one_ne_zero {0}]
    simp
  have hcone_eq : (coneMeasure 2 (n + 2)).real {y | a ≤ y 0} = μ_U.real (Set.Ici a) := by
    rw [← schechtman_zinn_sphere (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n + 2)]
    simp only [Measure.real, μ_U]
    rw [Measure.map_apply (measurable_radialProj 2 (n + 2))
        (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).measurableSet,
      Measure.map_apply hU₀_meas measurableSet_Ici]
    congr 1
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [compl_mem_ae_iff.mpr hP0] with g _hg0
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, radialProj_def, lpNorm_two,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, U₀, div_eq_inv_mul]
  have hμ_sing : ∀ c : ℝ, μ_U {c} = 0 := fun c ↦ by
    have hsub : ({c} : Set ℝ) ⊆ (fun u : ℝ ↦ u ^ 2) ⁻¹' {c ^ 2} := fun u hu ↦ by
      simp [Set.mem_singleton_iff.mp hu]
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2)
        (measurableSet_singleton _),
      hsq_law, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hnonneg_case : ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
      μ_U.real (Set.Ici b) =
        (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
          ∫ x in Set.Icc b 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
    intro b hb
    have hsymm_b : μ_U (Set.Iic (-b)) = μ_U (Set.Ici b) := by
      conv_rhs => rw [← hsymm]
      rw [Measure.map_apply measurable_neg measurableSet_Ici]
      congr 1; ext u; simp
    have hunion : μ_U (Set.Ici b) + μ_U (Set.Iic (-b)) =
        (ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2)) (Set.Icc (b ^ 2) 1) := by
      have hae_eq : (Set.Ici b ∪ Set.Iic (-b) : Set ℝ) =ᵐ[μ_U]
          (fun u : ℝ ↦ u ^ 2) ⁻¹' Set.Icc (b ^ 2) 1 := by
        filter_upwards [hae_Ioo] with u hu
        simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_preimage, Set.mem_Icc]
        refine ⟨?_, fun ⟨_h1, _⟩ ↦ ?_⟩
        · rintro (h1 | h2) <;> exact ⟨by nlinarith [hb.1], by nlinarith [hu.1, hu.2]⟩
        · rcases le_total 0 u with hu0 | hu0 <;> [left; right] <;> nlinarith [hb.1]
      have hinter : μ_U (Set.Ici b ∩ Set.Iic (-b)) = 0 :=
        measure_mono_null (fun u hu ↦ by simp at hu ⊢; linarith [hb.1]) (hμ_sing 0)
      rw [← measure_union_add_inter (Set.Ici b) measurableSet_Iic, hinter, add_zero,
        measure_congr hae_eq, ← hsq_law,
        Measure.map_apply (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2) measurableSet_Icc]
    have h2 : 2 * μ_U.real (Set.Ici b) =
        (ProbabilityTheory.betaMeasure (1 / 2) (((n : ℝ) + 1) / 2)).real (Set.Icc (b ^ 2) 1) := by
      have hreal := congrArg ENNReal.toReal hunion
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsymm_b] at hreal
      simp only [Measure.real] at hreal ⊢; linarith
    rw [← half_betaMeasure_real_Icc_sq n hb.1 hb.2, ← h2]; ring
  rw [hcone_eq]
  rcases le_total 0 a with ha0 | ha0
  · exact hnonneg_case a ⟨ha0, ha.2⟩
  · have hneg_a : -a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.1]⟩
    have hhalf : (Real.Gamma ((n + 2 : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
        ∫ x in Set.Icc (0 : ℝ) 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) = 1 / 2 := by
      rw [← hnonneg_case 0 ⟨le_rfl, zero_le_one⟩]
      have h0_eq : μ_U (Set.Iic (0 : ℝ)) = μ_U (Set.Ici (0 : ℝ)) := by
        conv_rhs => rw [← hsymm]
        rw [Measure.map_apply measurable_neg measurableSet_Ici]
        congr 1; ext u; simp
      have htot : μ_U.real (Set.Ici (0 : ℝ)) + μ_U.real (Set.Iic (0 : ℝ)) = 1 := by
        have hu := measure_union_add_inter (Set.Ici (0 : ℝ)) (measurableSet_Iic (a := (0 : ℝ)))
          (μ := μ_U)
        rw [Set.Ici_union_Iic, Set.Ici_inter_Iic, Set.Icc_self, hμ_sing 0, add_zero,
          measure_univ] at hu
        have hreal := congrArg ENNReal.toReal hu
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
          ENNReal.toReal_one] at hreal
        exact hreal.symm
      simp only [Measure.real, h0_eq] at htot ⊢; linarith
    have hprob_comp : μ_U.real (Set.Ici a) = 1 - μ_U.real (Set.Ici (-a)) := by
      have hcompl : μ_U.real (Set.Ici a) + μ_U.real (Set.Iio a) = 1 := by
        rw [← Set.compl_Ici, measureReal_add_measureReal_compl measurableSet_Ici, probReal_univ]
      have hio_eq : μ_U (Set.Iio a) = μ_U (Set.Ioi (-a)) := by
        conv_rhs => rw [← hsymm]
        rw [Measure.map_apply measurable_neg measurableSet_Ioi]
        congr 1; ext u; simp
      have hci_eq : μ_U (Set.Ici (-a)) = μ_U (Set.Ioi (-a)) := by
        rw [← Set.Ioi_union_left, Set.union_comm]
        exact le_antisymm ((measure_union_le _ _).trans (by simp [hμ_sing (-a)]))
          (measure_mono Set.subset_union_right)
      simp only [Measure.real, hio_eq, hci_eq] at hcompl ⊢; linarith
    have hint_full := integrableOn_Icc_one_sub_sq_rpow n
    have hint_symm : ∫ x in Set.Icc a 0, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) =
        ∫ x in Set.Icc (0 : ℝ) (-a), (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ha0, ← intervalIntegral.integral_of_le hneg_a.1]
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ ↦ (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)) (a := 0) (b := -a)
      simpa only [neg_zero, neg_neg, neg_sq] using hcomp.symm
    have hint_split1 :
        (∫ x in Set.Icc a 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)) =
          (∫ x in Set.Icc a 0, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)) +
            ∫ x in Set.Icc (0 : ℝ) 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (ha0.trans zero_le_one),
        ← intervalIntegral.integral_of_le ha0, ← intervalIntegral.integral_of_le zero_le_one]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ha0).mpr
          (hint_full.mono_set (Set.Icc_subset_Icc ha.1 zero_le_one)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (hint_full.mono_set (Set.Icc_subset_Icc (by norm_num) le_rfl)))).symm
    have hint_split2 :
        (∫ x in Set.Icc (0 : ℝ) 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)) =
          (∫ x in Set.Icc (0 : ℝ) (-a), (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)) +
            ∫ x in Set.Icc (-a) 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le hneg_a.1, ← intervalIntegral.integral_of_le hneg_a.2]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hneg_a.1).mpr
          (hint_full.mono_set (Set.Icc_subset_Icc (by norm_num) hneg_a.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hneg_a.2).mpr
          (hint_full.mono_set (Set.Icc_subset_Icc (by linarith [hneg_a.1]) le_rfl)))).symm
    rw [hprob_comp, hnonneg_case (-a) hneg_a, hint_split1, hint_symm, hint_split2]
    set C := Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
    set I₁ := ∫ x in Set.Icc (0 : ℝ) (-a), (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)
    set I₂ := ∫ x in Set.Icc (-a) 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)
    have hC_sum : C * (I₁ + I₂) = 1 / 2 := by rw [← hint_split2]; exact hhalf
    calc 1 - C * I₂ = 2 * (C * (I₁ + I₂)) - C * I₂ := by rw [hC_sum]; ring
      _ = C * (I₁ + (I₁ + I₂)) := by ring

/-- Exact Beta-type integral representation of the distance CDF on $S^{n+1}$
(Lemma `lem:DistribDistSphere`, first equality, `20261026_distance.tex`, lines 569–606). -/
theorem sphere_dist_cdf_eq_integral (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))).real {q | ‖q.1 - q.2‖ ≤ t} =
      (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
        ∫ x in Set.Icc (1 - t ^ 2 / 2) 1, (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2) := by
  rw [sphere_dist_cdf_eq_basis]
  let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have ha : 1 - t ^ 2 / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1]⟩
  have hae : ({y : EuclideanSpace ℝ (Fin (n + 2)) | ‖e₀ - y‖ ≤ t} : Set _) =ᵐ[coneMeasure 2 (n + 2)]
      {y : EuclideanSpace ℝ (Fin (n + 2)) | 1 - t ^ 2 / 2 ≤ y 0} := by
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with y hy
    have hsq : ‖e₀ - y‖ ^ 2 = 2 * (1 - y 0) := by
      rw [norm_sub_sq_real, he₀, hy, EuclideanSpace.inner_single_left]; simp; ring
    exact ⟨fun hle ↦ by have := pow_le_pow_left₀ (norm_nonneg _) hle 2; linarith,
      fun hge ↦ le_of_sq_le_sq (by linarith) ht.1⟩
  have hreal_eq : (coneMeasure 2 (n + 2)).real {y | ‖e₀ - y‖ ≤ t} =
      (coneMeasure 2 (n + 2)).real {y | 1 - t ^ 2 / 2 ≤ y 0} := by
    rw [Measure.real, Measure.real, measure_congr hae]
  rw [hreal_eq]
  exact sphere_coord_tail_eq_integral n ha

/-- Exact trigonometric integral representation of the distance CDF on $S^{n+1}$
(Lemma `lem:DistribDistSphere`, second equality, `20261026_distance.tex`, lines 569–606). -/
theorem sphere_dist_cdf_eq_sin_integral (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))).real {q | ‖q.1 - q.2‖ ≤ t} =
      (Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))) *
        ∫ θ in Set.Icc (0 : ℝ) (Real.arccos (1 - t ^ 2 / 2)), (Real.sin θ) ^ n := by
  rw [sphere_dist_cdf_eq_integral n ht]
  congr 1
  let a : ℝ := 1 - t ^ 2 / 2
  let s : ℝ := Real.arccos a
  have ha1 : -1 ≤ a := by dsimp only [a]; nlinarith [ht.1, ht.2]
  have ha2 : a ≤ 1 := by dsimp only [a]; nlinarith [ht.1]
  have hs0 : 0 ≤ s := Real.arccos_nonneg a
  have hspi : s ≤ Real.pi := Real.arccos_le_pi a
  have hcos_s : Real.cos s = a := Real.cos_arccos ha1 ha2
  rcases eq_or_lt_of_le hs0 with hs_zero | _hs_pos
  · have ha_one : a = 1 := by rw [← hcos_s, ← hs_zero, Real.cos_zero]
    simp [a, ha_one, Set.Icc_self]
  · have himg : Real.cos '' Set.Ioo (0 : ℝ) s = Set.Ioo a 1 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      refine ⟨?_, fun ⟨hya, hy1⟩ ↦ ⟨Real.arccos y, ⟨Real.arccos_pos.mpr hy1,
        Real.arccos_lt_arccos ha1 hya hy1.le⟩, Real.cos_arccos (by linarith) hy1.le⟩⟩
      rintro ⟨θ, ⟨hθ0, hθs⟩, rfl⟩
      exact ⟨hcos_s ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le hspi hθs,
        Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hθs.trans_le hspi).le hθ0⟩
    have hsubst := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.strictAntiOn_cos.injOn.mono
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hspi)))
      (fun x : ℝ ↦ (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
    rw [himg] at hsubst
    rw [MeasureTheory.integral_Icc_eq_integral_Ioo, MeasureTheory.integral_Icc_eq_integral_Ioo,
      hsubst]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le hspi)
    have h1cos : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [smul_eq_mul, abs_neg, abs_of_pos hsin_pos, h1cos]
    have hexp : (2 : ℝ) * (((n + 2 : ℝ) - 3) / 2) + 1 = (n : ℝ) := by ring
    calc Real.sin θ * (Real.sin θ ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)
        = (Real.sin θ ^ (2 : ℝ)) ^ (((n + 2 : ℝ) - 3) / 2) * Real.sin θ ^ (1 : ℝ) := by
          rw [mul_comm, Real.rpow_one, Real.rpow_two]
      _ = Real.sin θ ^ ((2 : ℝ) * (((n + 2 : ℝ) - 3) / 2) + 1) := by
          rw [← Real.rpow_mul hsin_pos.le, ← Real.rpow_add hsin_pos]
      _ = Real.sin θ ^ n := by rw [hexp, Real.rpow_natCast]

/-! ### 2. Expectation and Second-Order Stirling Asymptotics (`Lem:ExpectedValueHypersphere`) -/

lemma ae_fst_snd_norm_eq_one (n : ℕ) :
    let μ := coneMeasure 2 (n + 2)
    (∀ᵐ q ∂μ.prod μ, ‖q.1‖ = 1) ∧ (∀ᵐ q ∂μ.prod μ, ‖q.2‖ = 1) := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
  have hnull : μ {x | ¬‖x‖ = 1} = 0 := by
    simpa [ae_iff] using ae_norm_eq_one_coneMeasure_two n
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    have hpre : {q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) |
        ¬‖q.1‖ = 1} = {x | ¬‖x‖ = 1} ×ˢ Set.univ := by ext; simp
    rw [hpre, Measure.prod_prod, hnull, zero_mul]
  · rw [ae_iff]
    have hpre : {q : EuclideanSpace ℝ (Fin (n + 2)) × EuclideanSpace ℝ (Fin (n + 2)) |
        ¬‖q.2‖ = 1} = Set.univ ×ˢ {y | ¬‖y‖ = 1} := by ext; simp
    rw [hpre, Measure.prod_prod, hnull, mul_zero]

lemma integral_prod_coneMeasure_two_sub_norm (n : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ q, φ ‖q.1 - q.2‖ ∂((coneMeasure 2 (n + 2)).prod (coneMeasure 2 (n + 2))) =
      ∫ y, φ ‖EuclideanSpace.single 0 1 - y‖ ∂(coneMeasure 2 (n + 2)) := by
  let μ : Measure (EuclideanSpace ℝ (Fin (n + 2))) := coneMeasure 2 (n + 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
  let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcomp : IsCompact (Set.image (fun r : ℝ ↦ ‖φ r‖) (Set.Icc 0 2)) :=
    isCompact_Icc.image (continuous_norm.comp hφ)
  obtain ⟨hae1, hae2⟩ := ae_fst_snd_norm_eq_one n
  have hbdd : ∀ᵐ q ∂μ.prod μ, ‖φ ‖q.1 - q.2‖‖ ≤
      sSup (Set.image (fun r : ℝ ↦ ‖φ r‖) (Set.Icc 0 2)) := by
    filter_upwards [hae1, hae2] with q hq1 hq2
    refine le_csSup hcomp.bddAbove ⟨‖q.1 - q.2‖, ⟨norm_nonneg _, ?_⟩, rfl⟩
    calc ‖q.1 - q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := norm_sub_le _ _
      _ = 2 := by rw [hq1, hq2]; norm_num
  have hint : Integrable (fun q : EuclideanSpace ℝ (Fin (n + 2)) ×
      EuclideanSpace ℝ (Fin (n + 2)) ↦ φ ‖q.1 - q.2‖) (μ.prod μ) :=
    Integrable.of_bound (hφ.comp (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable
      _ hbdd
  rw [MeasureTheory.integral_prod _ hint]
  have hae_slice : ∀ᵐ x ∂μ, (∫ y, φ ‖x - y‖ ∂μ) = ∫ y, φ ‖e₀ - y‖ ∂μ := by
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with x hx_norm
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq hx_norm he₀
    dsimp only [μ]
    conv_rhs => rw [← coneMeasure_two_map_linearIsometryEquiv U]
    rw [integral_map (f := fun z : EuclideanSpace ℝ (Fin (n + 2)) ↦ φ ‖e₀ - z‖)
      U.continuous.aemeasurable
      (hφ.comp (continuous_const.sub continuous_id).norm).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← hU, ← map_sub, U.norm_map]
  rw [integral_congr_ae hae_slice, integral_const, probReal_univ, one_smul]

lemma coneMeasure_two_map_coord_zero_eq_withDensity (n : ℕ) :
    let C := Real.Gamma ((n + 2 : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma ((n + 1 : ℝ) / 2))
    let g : ℝ → ℝ := Set.indicator (Set.Ioo (-1 : ℝ) 1)
      (fun x ↦ C * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2))
    (coneMeasure 2 (n + 2)).map (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 0) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  intro C g
  let μ : Measure (EuclideanSpace ℝ (Fin (n + 2))) := coneMeasure 2 (n + 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_coneMeasure (by norm_num) (by omega)
  let π₀ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ := fun y ↦ y 0
  have hπ₀_meas : Measurable π₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) ↦ ℝ) 0).measurable
  let ν : Measure ℝ := μ.map π₀
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hπ₀_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  let f : ℝ → ℝ := fun x ↦ C * (1 - x ^ 2) ^ (((n + 2 : ℝ) - 3) / 2)
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)
    · rw [Set.indicator_of_notMem hx]
  have hf_int : IntegrableOn f (Set.Icc (-1 : ℝ) 1) :=
    (integrableOn_Icc_one_sub_sq_rpow n).const_mul C
  have hg_int : Integrable g volume :=
    (hf_int.mono_set Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  let ρ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hae_coord : ∀ᵐ y ∂μ, y 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [ae_norm_eq_one_coneMeasure_two n] with y hy
    have h0 : |y 0| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) y (0 : Fin (n + 2)))
    rw [hy] at h0
    exact abs_le.mp h0
  have hIci_eq : ∀ a : ℝ, ν (Set.Ici a) = ρ (Set.Ici a) := by
    intro a
    dsimp only [ρ]
    rw [withDensity_apply _ measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nonneg),
      ← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    congr 1
    have hν_real_eq : (ν (Set.Ici a)).toReal =
        μ.real {y : EuclideanSpace ℝ (Fin (n + 2)) | a ≤ y 0} := by
      rw [Measure.real, Measure.map_apply hπ₀_meas measurableSet_Ici]; rfl
    rw [hν_real_eq]
    have hfull_f : ∫ x in Set.Icc (-1 : ℝ) 1, f x = 1 := by
      have h1 := sphere_coord_tail_eq_integral n ⟨le_rfl, by norm_num⟩
      have hμ1 : μ.real {y : EuclideanSpace ℝ (Fin (n + 2)) | (-1 : ℝ) ≤ y 0} = 1 := by
        refine le_antisymm measureReal_le_one ?_
        have hfull : μ {y : EuclideanSpace ℝ (Fin (n + 2)) | (-1 : ℝ) ≤ y 0} = 1 := by
          rw [← measure_univ (μ := μ)]
          exact measure_congr (Filter.eventuallyEqSet_iff.mpr
            (hae_coord.mono fun _ hy ↦ by simp [hy.1]))
        rw [Measure.real, hfull, ENNReal.toReal_one]
      rw [hμ1, ← integral_const_mul] at h1
      exact h1.symm
    by_cases ha_lt : a < -1
    · have hfull : μ {y : EuclideanSpace ℝ (Fin (n + 2)) | a ≤ y 0} = 1 := by
        rw [← measure_univ (μ := μ)]
        exact measure_congr (Filter.eventuallyEqSet_iff.mpr
          (hae_coord.mono fun _ hy ↦ by simp; linarith [hy.1]))
      have hinter : Set.Ici a ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun x hx ↦ (ha_lt.trans hx.1).le
      have hρ1 : ∫ x in Set.Ici a, g x = 1 := by
        change ∫ x in Set.Ici a, Set.indicator (Set.Ioo (-1 : ℝ) 1) f x = 1
        rw [setIntegral_indicator measurableSet_Ioo, hinter,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, hfull_f]
      rw [Measure.real, hfull, ENNReal.toReal_one, hρ1]
    · by_cases ha_gt : 1 < a
      · have hsub : {y : EuclideanSpace ℝ (Fin (n + 2)) | a ≤ y 0} ⊆ {y | ‖y‖ ≠ 1} := by
          intro y hy hy1
          simp only [Set.mem_ofPred_eq] at hy
          have h0 : |y 0| ≤ ‖y‖ := by
            simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) y (0 : Fin (n + 2)))
          rw [hy1] at h0
          linarith [(abs_le.mp h0).2]
        have hnull : μ {y : EuclideanSpace ℝ (Fin (n + 2)) | a ≤ y 0} = 0 :=
          measure_mono_null hsub (by simpa [ae_iff] using ae_norm_eq_one_coneMeasure_two n)
        have hρ0 : ∫ x in Set.Ici a, g x = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          simp only [g, Set.indicator_apply_eq_zero, Set.mem_Ioo, Set.mem_Ici] at hx ⊢
          intro hx'; linarith [hx, hx'.2, ha_gt]
        rw [Measure.real, hnull, ENNReal.toReal_zero, hρ0]
      · have ha_mem : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨not_lt.mp ha_lt, not_lt.mp ha_gt⟩
        have hinter : Set.Ioi a ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo a 1 := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt ha_mem.1 h1, h2⟩⟩
        rw [sphere_coord_tail_eq_integral n ha_mem, MeasureTheory.integral_Ici_eq_integral_Ioi]
        change _ = ∫ x in Set.Ioi a, Set.indicator (Set.Ioo (-1 : ℝ) 1) f x
        rw [setIntegral_indicator measurableSet_Ioo, hinter,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, integral_const_mul]
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set ℝ) = ⋃ k : ℕ, Set.Ici (-(k : ℝ) - 2) := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ici, true_iff]
      obtain ⟨k, hk⟩ := exists_nat_ge (-x); exact ⟨k, by linarith⟩
    have hmono : Monotone (fun k : ℕ ↦ Set.Ici (-(k : ℝ) - 2)) := fun i j hij ↦
      Set.Ici_subset_Ici.mpr (by have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij; linarith)
    have ht_ρ : Tendsto (fun k : ℕ ↦ ρ (Set.Ici (-(k : ℝ) - 2))) atTop
        (nhds (ρ (⋃ k : ℕ, Set.Ici (-(k : ℝ) - 2)))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := ρ) hmono
    have ht_ν : Tendsto (fun k : ℕ ↦ ν (Set.Ici (-(k : ℝ) - 2))) atTop
        (nhds (ν (⋃ k : ℕ, Set.Ici (-(k : ℝ) - 2)))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hmono
    have hfn : (fun k : ℕ ↦ ρ (Set.Ici (-(k : ℝ) - 2))) =
        fun k : ℕ ↦ ν (Set.Ici (-(k : ℝ) - 2)) := funext fun k ↦ (hIci_eq _).symm
    rw [← huniv, hfn] at ht_ρ
    rw [← huniv, measure_univ] at ht_ν
    exact tendsto_nhds_unique ht_ρ ht_ν
  have hIoi_eq : ∀ a : ℝ, ν (Set.Ioi a) = ρ (Set.Ioi a) := fun a ↦ by
    have hunion : Set.Ioi a = ⋃ k : ℕ, Set.Ici (a + 1 / ((k : ℝ) + 1)) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ by
        have _hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (x - a))
      have hxa : 0 < x - a := sub_pos.mpr hx
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ⟨k, ?_⟩
      have hinv : 1 / ((k : ℝ) + 1) < x - a := by rw [div_lt_iff₀ hk1, ← div_lt_iff₀' hxa]; linarith
      linarith
    have hmono : Monotone (fun k : ℕ ↦ Set.Ici (a + 1 / ((k : ℝ) + 1))) := fun i j hij ↦ by
      refine Set.Ici_subset_Ici.mpr ?_
      have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
      have _hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      gcongr
    have ht_ν : Tendsto (fun k : ℕ ↦ ν (Set.Ici (a + 1 / ((k : ℝ) + 1)))) atTop
        (nhds (ν (⋃ k : ℕ, Set.Ici (a + 1 / ((k : ℝ) + 1))))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν) hmono
    have ht_ρ : Tendsto (fun k : ℕ ↦ ρ (Set.Ici (a + 1 / ((k : ℝ) + 1)))) atTop
        (nhds (ρ (⋃ k : ℕ, Set.Ici (a + 1 / ((k : ℝ) + 1))))) :=
      MeasureTheory.tendsto_measure_iUnion_atTop (μ := ρ) hmono
    have hfn : (fun k : ℕ ↦ ν (Set.Ici (a + 1 / ((k : ℝ) + 1)))) =
        fun k : ℕ ↦ ρ (Set.Ici (a + 1 / ((k : ℝ) + 1))) := funext fun k ↦ hIci_eq _
    rw [← hunion, hfn] at ht_ν
    rw [← hunion] at ht_ρ
    exact tendsto_nhds_unique ht_ν ht_ρ
  refine MeasureTheory.Measure.ext_of_Iic ν ρ fun a ↦ ?_
  rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, hIoi_eq]


end Papers.arxiv_2512_24367
