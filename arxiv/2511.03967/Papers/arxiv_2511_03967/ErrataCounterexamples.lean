module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianHyvarinen
public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import PaperLib.Statistics.Sequential.StochasticMonotonicity
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation
public import Papers.arxiv_2511_03967.FalseAlarm
public import Papers.arxiv_2511_03967.DelayAnalysis

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Independence.Integration

/-!
# Genuine-Carrier Errata Counterexamples for arXiv:2511.03967v1

This module constructs a concrete 1D Gaussian change-point model on `EuclideanSpace ℝ (Fin 1)`
with pre-change density `𝓝(0, 1)` (`isotropicGaussianDensity 0 1`) and post-change density
`𝓝(0, 10²)` (`isotropicGaussianDensity 0 10`), verifies every standing assumption of Chen,
Moushegian, Tarokh, and Banerjee (`arXiv:2511.03967v1`), and proves compiling disproofs of three
discrepancies in `main.tex` (lines 771, 1418–1435, 1675, and 1842) under standard Lean axioms:

1. **Untruncated suffix-sum formula (`main.tex:771`)**: `channelScusum ... 1 ω = 0` while the
   untruncated suffix-sum maximum is strictly negative on `{ω | |canonicalObs () 0 ω 0| < 1}`.
2. **Untruncated head-start probability (`main.tex:1842`)**: for any `0 < x₁ < y`,
   `P_inf.real {ω | y ≤ headCusumProcess ... x₁ 2 ω} < P_inf.real {ω | y - x₁ ≤ maxSuffix}`.
3. **Misprinted `(E_j[U_j^+])^2` in Lorden's bounds and `ζ_{ij}(b)` (`main.tex:1418-1435`,
   `1675`)**: at `b = lam () * 2`, `E_j[T_j(b)] ≥ 1 + P_j(U_j < 2) > 1.16 > 1.06`, exceeding
   `b / (lam () * I_j) + (E_j[U_j^+])^2 / I_j^2`, while `(E_j[U_j^+])^2 < E_j[(U_j^+)^2]`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

/-! ### 1D Gaussian Change-Point Model and Standing Assumptions -/

section GaussianModel

/-- Single-channel 1D standard normal pre-change density family `𝓝(0, 1)`. -/
noncomputable def gaussianPreFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1

/-- Definitional formula for `gaussianPreFamily`. -/
theorem gaussianPreFamily_def :
    gaussianPreFamily = fun _ ↦ InformationTheory.isotropicGaussianDensity 0 1 := by rfl

/-- Pointwise evaluation of `gaussianPreFamily`. -/
@[simp] theorem gaussianPreFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianPreFamily i x = InformationTheory.isotropicGaussianDensity 0 1 x := by rfl

/-- Single-channel 1D centered Gaussian post-change density family `𝓝(0, 10²)`. -/
noncomputable def gaussianPostFamily : Unit → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ ↦ InformationTheory.isotropicGaussianDensity 0 10

/-- Definitional formula for `gaussianPostFamily`. -/
theorem gaussianPostFamily_def :
    gaussianPostFamily = fun _ ↦ InformationTheory.isotropicGaussianDensity 0 10 := by rfl

/-- Pointwise evaluation of `gaussianPostFamily`. -/
@[simp] theorem gaussianPostFamily_apply (i : Unit) (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianPostFamily i x = InformationTheory.isotropicGaussianDensity 0 10 x := by rfl

private lemma gaussianPre_eq :
    gaussianPreFamily () = InformationTheory.isotropicGaussianDensity 0 1 := rfl
private lemma gaussianPost_eq :
    gaussianPostFamily () = InformationTheory.isotropicGaussianDensity 0 10 := rfl
private lemma h10_pos : (0 : ℝ) < 10 := by norm_num

private lemma measurable_gaussianPre : Measurable (gaussianPreFamily ()) :=
  (InformationTheory.contDiff_isotropicGaussianDensity zero_lt_one 0
    (n := 0)).continuous.measurable

private lemma measurable_gaussianPost : Measurable (gaussianPostFamily ()) :=
  (InformationTheory.contDiff_isotropicGaussianDensity h10_pos 0
    (n := 0)).continuous.measurable

private lemma gaussianPre_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < gaussianPreFamily () x :=
  InformationTheory.isotropicGaussianDensity_pos zero_lt_one 0 x

private lemma gaussianPost_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < gaussianPostFamily () x :=
  InformationTheory.isotropicGaussianDensity_pos h10_pos 0 x

private lemma gaussianPre_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ gaussianPreFamily () x :=
  (gaussianPre_pos x).le

private lemma gaussianPost_nonneg (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ gaussianPostFamily () x :=
  (gaussianPost_pos x).le

private lemma continuous_coord0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_sub_zero_sq_euclid1 (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x - 0‖ ^ 2 = (x 0) ^ 2 := by
  rw [sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; simp [sq]

private lemma isotropicGaussianDensity_euclid1 (σ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.isotropicGaussianDensity 0 σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x 0) ^ 2 / (2 * σ ^ 2)) := by
  rw [InformationTheory.isotropicGaussianDensity_def, norm_sub_zero_sq_euclid1, Nat.cast_one,
    zpow_neg_one]

private noncomputable def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclid1Equiv :
    MeasurePreserving euclid1Equiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma densityMeasure_pos_of_isOpen {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq_meas : Measurable q) (hq_pos : ∀ x, 0 < q x) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) : 0 < densityMeasure q U := by
  rw [densityMeasure_def, withDensity_apply _ hU_open.measurableSet]
  by_contra h0
  have hae : (fun x ↦ ENNReal.ofReal (q x)) =ᵐ[volume.restrict U] 0 :=
    (lintegral_eq_zero_iff hq_meas.ennreal_ofReal).mp (nonpos_iff_eq_zero.mp (not_lt.mp h0))
  have hfalse : ∀ᵐ x ∂(volume.restrict U), False :=
    hae.mono fun x hx ↦ (ENNReal.ofReal_pos.mpr (hq_pos x)).ne' hx
  exact (hU_open.measure_pos volume hU_ne).ne'
    (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse)

/-- The canonical 1D Gaussian pair `(gaussianPreFamily, gaussianPostFamily)` realizes
`IsChangePointFamily` on `canonicalObs`, `canonicalPreChangeMeasure`, and
`canonicalChangePointMeasure`. -/
theorem isChangePointFamily_gaussian :
    IsChangePointFamily gaussianPreFamily gaussianPostFamily canonicalObs
      (canonicalPreChangeMeasure gaussianPreFamily)
      (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) :=
  isChangePointFamily_canonical (fun _ ↦ measurable_gaussianPre) (fun _ ↦ gaussianPre_nonneg)
    (fun _ ↦ InformationTheory.integral_isotropicGaussianDensity zero_lt_one 0)
    (fun _ ↦ measurable_gaussianPost) (fun _ ↦ gaussianPost_nonneg)
    (fun _ ↦ InformationTheory.integral_isotropicGaussianDensity h10_pos 0)

private lemma inf_obs_preimage_pos (t : ℕ) {U : Set (EuclideanSpace ℝ (Fin 1))}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < canonicalPreChangeMeasure gaussianPreFamily (canonicalObs () t ⁻¹' U) := by
  rw [← Measure.map_apply (isChangePointFamily_gaussian.measurable_obs () t) hU_open.measurableSet,
    isChangePointFamily_gaussian.map_inf () t]
  exact densityMeasure_pos_of_isOpen measurable_gaussianPre gaussianPre_pos hU_open hU_ne

/-- Hyvärinen regularity holds for `(gaussianPreFamily (), gaussianPreFamily ())`. -/
theorem hasHyvarinenRegularity_gaussian_ff :
    InformationTheory.HasHyvarinenRegularity (gaussianPreFamily ()) (gaussianPreFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one zero_lt_one 0 0

/-- Hyvärinen regularity holds for `(gaussianPreFamily (), gaussianPostFamily ())`. -/
theorem hasHyvarinenRegularity_gaussian_fg :
    InformationTheory.HasHyvarinenRegularity (gaussianPreFamily ()) (gaussianPostFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity zero_lt_one h10_pos 0 0

/-- Hyvärinen regularity holds for `(gaussianPostFamily (), gaussianPreFamily ())`. -/
theorem hasHyvarinenRegularity_gaussian_gf :
    InformationTheory.HasHyvarinenRegularity (gaussianPostFamily ()) (gaussianPreFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity h10_pos zero_lt_one 0 0

/-- Hyvärinen regularity holds for `(gaussianPostFamily (), gaussianPostFamily ())`. -/
theorem hasHyvarinenRegularity_gaussian_gg :
    InformationTheory.HasHyvarinenRegularity (gaussianPostFamily ()) (gaussianPostFamily ()) :=
  InformationTheory.hasHyvarinenRegularity_isotropicGaussianDensity h10_pos h10_pos 0 0

/-- Explicit Hyvärinen score of `gaussianPreFamily ()` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hyvarinenScore_gaussianPre (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore (gaussianPreFamily ()) x = (x 0) ^ 2 / 2 - 1 := by
  rw [gaussianPre_eq, InformationTheory.hyvarinenScore_isotropicGaussianDensity zero_lt_one 0 x,
    norm_sub_zero_sq_euclid1]; norm_num

/-- Explicit Hyvärinen score of `gaussianPostFamily ()` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hyvarinenScore_gaussianPost (x : EuclideanSpace ℝ (Fin 1)) :
    InformationTheory.hyvarinenScore (gaussianPostFamily ()) x = (x 0) ^ 2 / 20000 - 1 / 100 := by
  rw [gaussianPost_eq, InformationTheory.hyvarinenScore_isotropicGaussianDensity h10_pos 0 x,
    norm_sub_zero_sq_euclid1]; norm_num

/-- Closed-form score difference `U(x) = (9999 / 20000) * (x 0)^2 - 99 / 100`. -/
theorem scoreDiff_gaussian (x : EuclideanSpace ℝ (Fin 1)) :
    scoreDiff gaussianPreFamily gaussianPostFamily () x =
      (9999 / 20000 : ℝ) * (x 0) ^ 2 - 99 / 100 := by
  rw [scoreDiff_apply, hyvarinenScore_gaussianPre, hyvarinenScore_gaussianPost]; ring

/-- Pre-to-post Fisher divergence equals `9801 / 20000`. -/
theorem fisherDivergence_gaussian_fg :
    InformationTheory.fisherDivergence (gaussianPreFamily ()) (gaussianPostFamily ()) =
      9801 / 20000 := by
  rw [gaussianPre_eq, gaussianPost_eq,
    InformationTheory.fisherDivergence_isotropicGaussianDensity zero_lt_one h10_pos 0 0]; norm_num

/-- Strict positivity of pre-to-post Fisher divergence `D_F(f ‖ g) > 0`. -/
theorem fisherDivergence_gaussian_fg_pos :
    0 < InformationTheory.fisherDivergence (gaussianPreFamily ()) (gaussianPostFamily ()) := by
  rw [fisherDivergence_gaussian_fg]; norm_num

/-- Post-to-pre Fisher divergence equals `49005 / 1000`. -/
theorem fisherDivergence_gaussian_gf :
    InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ()) =
      49005 / 1000 := by
  rw [gaussianPost_eq, gaussianPre_eq,
    InformationTheory.fisherDivergence_isotropicGaussianDensity h10_pos zero_lt_one 0 0]; norm_num

/-- Strict positivity of post-to-pre Fisher divergence `D_F(g ‖ f) > 0`. -/
theorem fisherDivergence_gaussian_gf_pos :
    0 < InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ()) := by
  rw [fisherDivergence_gaussian_gf]; norm_num

private lemma exp_one_mul_scoreDiff_mul_pre (x : EuclideanSpace ℝ (Fin 1)) :
    Real.exp (1 * scoreDiff gaussianPreFamily gaussianPostFamily () x) * gaussianPreFamily () x =
      (100 * Real.exp (-(99 / 100))) *
        InformationTheory.isotropicGaussianDensity (m := 1) 0 100 x := by
  rw [one_mul, scoreDiff_gaussian, gaussianPre_eq, isotropicGaussianDensity_euclid1,
    isotropicGaussianDensity_euclid1]
  have hexp : Real.exp ((9999 / 20000 : ℝ) * (x 0) ^ 2 - 99 / 100) *
      Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2)) =
      Real.exp (-(99 / 100)) * Real.exp (-(x 0) ^ 2 / (2 * 100 ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = (Real.sqrt (2 * Real.pi) * 1)⁻¹ *
        (Real.exp ((9999 / 20000 : ℝ) * (x 0) ^ 2 - 99 / 100) *
          Real.exp (-(x 0) ^ 2 / (2 * 1 ^ 2))) := by ring
    _ = _ := by rw [hexp]; field_simp [(by norm_num : (100 : ℝ) ≠ 0)]

/-- Existence of a positive SCUSUM multiplier `lam : Unit → ℝ` satisfying `E_∞[exp(Y_0)] = 1`. -/
theorem exists_gaussian_scusumMultiplier :
    ∃ lam : Unit → ℝ, 0 < lam () ∧
      Integrable (fun ω ↦ Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
        canonicalObs () 0 ω)) (canonicalPreChangeMeasure gaussianPreFamily) ∧
      ∫ ω, Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
        canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure gaussianPreFamily) = 1 := by
  let hM := isChangePointFamily_gaussian
  let P_inf := canonicalPreChangeMeasure gaussianPreFamily
  have h100 : (0 : ℝ) < 100 := by norm_num
  have hmeas_e : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (1 * scoreDiff gaussianPreFamily gaussianPostFamily () x)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_scoreDiff gaussianPreFamily gaussianPostFamily ()))
  have hdens_int : Integrable (fun x ↦
      Real.exp (1 * scoreDiff gaussianPreFamily gaussianPostFamily () x))
      (densityMeasure (gaussianPreFamily ())) := by
    rw [integrable_densityMeasure_iff measurable_gaussianPre gaussianPre_nonneg]
    simpa only [funext exp_one_mul_scoreDiff_mul_pre] using
      (InformationTheory.integrable_isotropicGaussianDensity h100 0).const_mul _
  have hmap_int : Integrable (fun x ↦
      Real.exp (1 * scoreDiff gaussianPreFamily gaussianPostFamily () x))
      (P_inf.map (canonicalObs () 0)) := (hM.map_inf () 0).symm ▸ hdens_int
  have ht0_int := (integrable_map_measure hmap_int.aestronglyMeasurable
    (hM.measurable_obs () 0).aemeasurable).mp hmap_int
  have ht0_val : ∫ ω, Real.exp (1 * scoreDiff gaussianPreFamily gaussianPostFamily ()
      (canonicalObs () 0 ω)) ∂P_inf = 100 * Real.exp (-(99 / 100)) := by
    rw [← integral_map (hM.measurable_obs () 0).aemeasurable hmeas_e.aestronglyMeasurable,
      hM.map_inf () 0, integral_densityMeasure measurable_gaussianPre gaussianPre_nonneg]
    simp_rw [exp_one_mul_scoreDiff_mul_pre]
    rw [integral_const_mul, InformationTheory.integral_isotropicGaussianDensity h100 0, mul_one]
  have ht0_ge : 1 ≤ ∫ ω, Real.exp (1 * scoreDiff gaussianPreFamily gaussianPostFamily ()
      (canonicalObs () 0 ω)) ∂P_inf := by
    have hexp_le : Real.exp (99 / 100 : ℝ) ≤ 3 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have hinv : (1 / 3 : ℝ) ≤ Real.exp (-(99 / 100)) := by
      rw [Real.exp_neg]
      exact (one_div_le_one_div_of_le (Real.exp_pos _) hexp_le).trans_eq (one_div _)
    linarith [ht0_val]
  obtain ⟨lam₀, hlam₀_pos, hlam₀_int, hlam₀_eq⟩ := exists_scusumMultiplier_of_mgf_ge_one hM
    hasHyvarinenRegularity_gaussian_ff hasHyvarinenRegularity_gaussian_fg
    fisherDivergence_gaussian_fg_pos zero_lt_one ht0_int ht0_ge
  exact ⟨fun _ ↦ lam₀, hlam₀_pos,
    by simpa only [channelIncrement_apply, scusumIncrement_apply] using hlam₀_int,
    by simpa only [channelIncrement_apply, scusumIncrement_apply] using hlam₀_eq⟩

private lemma integrable_coord0_pow4_mul_post :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 4 * gaussianPostFamily () x) := by
  let c : ℝ := (Real.sqrt (2 * Real.pi) * 10)⁻¹
  let c20 : ℝ := (Real.sqrt (2 * Real.pi) * 20)⁻¹
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc20_pos : 0 < c20 := by dsimp [c20]; positivity
  let M : ℝ := c * (2 * (800 / 3 : ℝ) ^ 2) / c20
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (x 0) ^ 4 * gaussianPostFamily () x) :=
    (continuous_coord0.measurable.pow_const 4).mul measurable_gaussianPost
  refine ((InformationTheory.integrable_isotropicGaussianDensity (by norm_num : (0 : ℝ) < 20)
    0).const_mul M).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussianPost_nonneg x)), gaussianPost_eq,
    isotropicGaussianDensity_euclid1, isotropicGaussianDensity_euclid1]
  let y : ℝ := (3 / 800 : ℝ) * (x 0) ^ 2
  have hsum := Real.sum_le_exp_of_nonneg (by dsimp [y]; positivity : 0 ≤ y) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at hsum
  have hx4 : (x 0) ^ 4 ≤ 2 * (800 / 3 : ℝ) ^ 2 * Real.exp y := by
    rw [show (x 0) ^ 4 = 2 * (800 / 3 : ℝ) ^ 2 * (y ^ 2 / 2) by dsimp [y]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ y by dsimp [y]; positivity])
      (by positivity)
  have hexp_eq : Real.exp y * Real.exp (-(x 0) ^ 2 / (2 * 10 ^ 2)) =
      Real.exp (-(x 0) ^ 2 / (2 * 20 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; dsimp [y]; ring
  calc (x 0) ^ 4 * (c * Real.exp (-(x 0) ^ 2 / (2 * 10 ^ 2)))
      ≤ (2 * (800 / 3 : ℝ) ^ 2 * Real.exp y) * (c * Real.exp (-(x 0) ^ 2 / (2 * 10 ^ 2))) :=
        mul_le_mul_of_nonneg_right hx4 (mul_nonneg hc_pos.le (Real.exp_pos _).le)
    _ = M * (c20 * Real.exp (-(x 0) ^ 2 / (2 * 20 ^ 2))) := by
        rw [← hexp_eq]; dsimp [M]; field_simp [hc20_pos.ne']

/-- Under the post-change measure `P_j`, the squared positive part `(U_j^+)^2` is integrable. -/
theorem integrable_posPart_sq_scoreDiff_gaussian :
    Integrable (fun ω ↦
        (max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0) ^ 2)
      (postChangeMeasure
        (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) := by
  let hM := isChangePointFamily_gaussian
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (max (scoreDiff gaussianPreFamily gaussianPostFamily () x) 0) ^ 2 *
        gaussianPostFamily () x) :=
    (((measurable_scoreDiff gaussianPreFamily gaussianPostFamily ()).max
      measurable_const).pow_const 2).mul measurable_gaussianPost
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (max (scoreDiff gaussianPreFamily gaussianPostFamily () x) 0) ^ 2)
      (densityMeasure (gaussianPostFamily ())) := by
    rw [integrable_densityMeasure_iff measurable_gaussianPost gaussianPost_nonneg]
    refine (integrable_coord0_pow4_mul_post.const_mul ((9999 / 20000 : ℝ) ^ 2)).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianPost_nonneg x))]
    have hle : max (scoreDiff gaussianPreFamily gaussianPostFamily () x) 0 ≤
        (9999 / 20000 : ℝ) * (x 0) ^ 2 := by
      rw [scoreDiff_gaussian]; exact max_le (by linarith) (by positivity)
    have hsq := pow_le_pow_left₀ (le_max_right _ _) hle 2
    rw [mul_pow, show ((x 0) ^ 2) ^ 2 = (x 0) ^ 4 by ring] at hsq
    calc _ ≤ ((9999 / 20000 : ℝ) ^ 2 * (x 0) ^ 4) * gaussianPostFamily () x :=
          mul_le_mul_of_nonneg_right hsq (gaussianPost_nonneg x)
      _ = _ := by ring
  have hmap_dom : Integrable (fun x ↦
      (max (scoreDiff gaussianPreFamily gaussianPostFamily () x) 0) ^ 2)
      ((postChangeMeasure
        (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()).map
          (canonicalObs () 0)) := (hM.map_postChange_self () 0).symm ▸ hdom
  exact (integrable_map_measure hmap_dom.aestronglyMeasurable
    (hM.measurable_obs () 0).aemeasurable).mp hmap_dom

/-- Under the post-change measure `P_j`, the positive part `U_j^+` is integrable. -/
theorem integrable_posPart_scoreDiff_gaussian :
    Integrable (fun ω ↦
        max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0)
      (postChangeMeasure
        (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_postChange ()
  have hmeas : Measurable (fun ω ↦
      max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0) :=
    ((measurable_scoreDiff gaussianPreFamily gaussianPostFamily ()).comp
      (hM.measurable_obs () 0)).max measurable_const
  refine ((integrable_const (1 : ℝ)).add integrable_posPart_sq_scoreDiff_gaussian).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  dsimp; rw [abs_of_nonneg (le_max_right _ _)]
  nlinarith [sq_nonneg
    (max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0 - 1)]

end GaussianModel

/-! ### Erratum 1 (`main.tex:771`): Untruncated Suffix-Sum Formula -/

section Erratum1

private lemma scoreDiff_gaussian_neg_of_abs_lt_one {x : EuclideanSpace ℝ (Fin 1)}
    (hx : |x 0| < 1) : scoreDiff gaussianPreFamily gaussianPostFamily () x < 0 := by
  rw [scoreDiff_gaussian]
  linarith [show (x 0) ^ 2 < 1 by
    simpa using sq_lt_sq' (by linarith [abs_lt.mp hx]) (abs_lt.mp hx).2]

/-- On horizon `1` and any path with `|canonicalObs () 0 ω 0| < 1`, `channelScusum` equals `0`
whereas the untruncated suffix-sum maximum is strictly negative. -/
theorem channelScusum_one_ne_sup'_Ico_of_pos (lam : Unit → ℝ) (hlam : 0 < lam ())
    {ω : ℕ → Unit → EuclideanSpace ℝ (Fin 1)} (hω : |canonicalObs () 0 ω 0| < 1) :
    channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 1 ω = 0 ∧
      (Finset.Ico 0 1).sup' (Finset.nonempty_Ico.mpr Nat.zero_lt_one)
        (fun k ↦ ∑ t ∈ Finset.Ico k 1,
          channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω) < 0 ∧
      channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 1 ω ≠
        (Finset.Ico 0 1).sup' (Finset.nonempty_Ico.mpr Nat.zero_lt_one)
          (fun k ↦ ∑ t ∈ Finset.Ico k 1,
            channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω) := by
  have hinc_neg : channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () 0 ω <
      0 := by
    rw [channelIncrement_apply, scusumIncrement_apply]
    exact mul_neg_of_pos_of_neg hlam (scoreDiff_gaussian_neg_of_abs_lt_one hω)
  have hZ1 : channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 1 ω = 0 := by
    rw [channelScusum_succ, channelScusum_zero, zero_add, max_eq_right hinc_neg.le]
  have hsup : (Finset.Ico 0 1).sup' (Finset.nonempty_Ico.mpr Nat.zero_lt_one)
      (fun k ↦ ∑ t ∈ Finset.Ico k 1,
        channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω) =
      channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () 0 ω := by
    simp [show Finset.Ico 0 1 = {0} from rfl]
  exact ⟨hZ1, hsup ▸ hinc_neg, hZ1.symm ▸ hsup.symm ▸ hinc_neg.ne'⟩

/-- Under `P_inf`, the event where `channelScusum` at horizon `1` disagrees with the untruncated
suffix-sum formula has strictly positive probability. -/
theorem prob_channelScusum_one_ne_sup'_Ico_pos (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    0 < (canonicalPreChangeMeasure gaussianPreFamily)
      {ω | channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 1 ω ≠
        (Finset.Ico 0 1).sup' (Finset.nonempty_Ico.mpr Nat.zero_lt_one)
          (fun k ↦ ∑ t ∈ Finset.Ico k 1,
            channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)} := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | |x 0| < 1}
  exact lt_of_lt_of_le (inf_obs_preimage_pos 0
      (isOpen_lt (continuous_abs.comp continuous_coord0) continuous_const) ⟨0, by simp⟩)
    (measure_mono fun _ hω ↦ (channelScusum_one_ne_sup'_Ico_of_pos lam hlam hω).2.2)

/-- Existence of a valid SCUSUM multiplier `lam > 0` for the 1D Gaussian model refuting the
untruncated suffix-sum formula both pointwise and with positive `P_inf`-probability. -/
theorem exists_channelScusum_ne_sup'_Ico_gaussian :
    IsChangePointFamily gaussianPreFamily gaussianPostFamily canonicalObs
      (canonicalPreChangeMeasure gaussianPreFamily)
      (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ∧
      InformationTheory.HasHyvarinenRegularity (gaussianPreFamily ()) (gaussianPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (gaussianPreFamily ()) (gaussianPostFamily ()) ∧
      0 < InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ()) ∧
      ∃ lam : Unit → ℝ, 0 < lam () ∧
        Integrable (fun ω ↦ Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
          canonicalObs () 0 ω)) (canonicalPreChangeMeasure gaussianPreFamily) ∧
        ∫ ω, Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
          canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure gaussianPreFamily) = 1 ∧
        (∃ (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → Unit → EuclideanSpace ℝ (Fin 1)),
          channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () n ω ≠
            (Finset.Ico 0 n).sup' (Finset.nonempty_Ico.mpr hn)
              (fun k ↦ ∑ t ∈ Finset.Ico k n,
                channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)) ∧
        0 < (canonicalPreChangeMeasure gaussianPreFamily)
          {ω | channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 1 ω ≠
            (Finset.Ico 0 1).sup' (Finset.nonempty_Ico.mpr Nat.zero_lt_one)
              (fun k ↦ ∑ t ∈ Finset.Ico k 1,
                channelIncrement gaussianPreFamily gaussianPostFamily lam
                  canonicalObs () t ω)} := by
  obtain ⟨lam, hlam_pos, hlam_int, hlam_eq⟩ := exists_gaussian_scusumMultiplier
  exact ⟨isChangePointFamily_gaussian, hasHyvarinenRegularity_gaussian_fg,
    fisherDivergence_gaussian_fg_pos, fisherDivergence_gaussian_gf_pos,
    lam, hlam_pos, hlam_int, hlam_eq, ⟨1, le_rfl, fun _ _ ↦ 0,
      (channelScusum_one_ne_sup'_Ico_of_pos lam hlam_pos (by simp)).2.2⟩,
    prob_channelScusum_one_ne_sup'_Ico_pos lam hlam_pos⟩

end Erratum1

/-! ### Erratum 2 (`main.tex:1842`): Untruncated Head-Start Probability Equality -/

section Erratum2

/-- For any `0 < x₁ < y` and positive multiplier `lam`, the head-started CUSUM exceedance
probability at horizon `2` is strictly smaller than the untruncated suffix-sum exceedance
probability under `P_inf`. -/
theorem headCusumProcess_two_prob_lt_sup'_Ico_gaussian (lam : Unit → ℝ) (hlam : 0 < lam ())
    {x₁ y : ℝ} (hx₁ : 0 < x₁) (hxy : x₁ < y) :
    (canonicalPreChangeMeasure gaussianPreFamily).real
      {ω | y ≤ headCusumProcess
        (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ()) x₁ 2 ω} <
    (canonicalPreChangeMeasure gaussianPreFamily).real
      {ω | y - x₁ ≤ (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
        (fun k ↦ ∑ t ∈ Finset.Ico k 2,
          channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)} := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_inf
  let P_inf := canonicalPreChangeMeasure gaussianPreFamily
  let Z := channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ()
  let A : Set (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) := {ω | y ≤ headCusumProcess Z x₁ 2 ω}
  let B : Set (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) :=
    {ω | y - x₁ ≤ (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
      (fun k ↦ ∑ t ∈ Finset.Ico k 2, Z t ω)}
  have hsup_eq : ∀ ω, (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
      (fun k ↦ ∑ t ∈ Finset.Ico k 2, Z t ω) = max (Z 0 ω + Z 1 ω) (Z 1 ω) := fun ω ↦ by
    simp [show Finset.Ico 0 2 = {0, 1} from rfl, show Finset.Ico 1 2 = {1} from rfl]
  have hsub : A ⊆ B := by
    intro ω hω
    change y ≤ headCusumProcess Z x₁ 2 ω at hω
    rw [headCusumProcess_eq_max hx₁.le, partialSumProcess_succ, partialSumProcess_succ,
      partialSumProcess_zero, zero_add] at hω
    change y - x₁ ≤ _; rw [hsup_eq]
    rcases le_max_iff.mp hω with h1 | h2
    · exact le_max_of_le_left (by linarith)
    · rw [cusumProcess_succ, cusumProcess_succ, cusumProcess_zero, zero_add] at h2
      rcases le_max_iff.mp h2 with h2a | h2b
      · rcases le_max_iff.mp (by linarith : y - Z 1 ω ≤ max (Z 0 ω) 0) with hpos | hzero
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (by linarith)
      · linarith
  let a : ℝ := y - x₁
  let b : ℝ := min y (y - x₁ + (3 / 4 : ℝ) * lam ())
  let U₀ : Set (EuclideanSpace ℝ (Fin 1)) := {x | |x 0| < 1 / 2}
  let U₁ : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | a < lam () * scoreDiff gaussianPreFamily gaussianPostFamily () x ∧
      lam () * scoreDiff gaussianPreFamily gaussianPostFamily () x < b}
  have hU₀_open : IsOpen U₀ := isOpen_lt (continuous_abs.comp continuous_coord0) continuous_const
  have hscore_cont : Continuous (scoreDiff gaussianPreFamily gaussianPostFamily ()) := by
    rw [show scoreDiff gaussianPreFamily gaussianPostFamily () =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (9999 / 20000 : ℝ) * (x 0) ^ 2 - 99 / 100
      from funext scoreDiff_gaussian]
    exact (continuous_const.mul (continuous_coord0.pow 2)).sub continuous_const
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const (continuous_const.mul hscore_cont)).inter
      (isOpen_lt (continuous_const.mul hscore_cont) continuous_const)
  have hU₁_ne : U₁.Nonempty := by
    let c : ℝ := (a + b) / 2
    have hmin : a < b := lt_min (by linarith) (by linarith)
    have hca : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hc_pos : 0 < c := lt_of_le_of_lt (sub_nonneg.mpr hxy.le) hca
    let r : ℝ := Real.sqrt ((20000 / 9999 : ℝ) * (c / lam () + 99 / 100))
    let xstar : EuclideanSpace ℝ (Fin 1) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) (fun _ ↦ r)
    refine ⟨xstar, ?_⟩
    have hval : lam () * scoreDiff gaussianPreFamily gaussianPostFamily () xstar = c := by
      rw [scoreDiff_gaussian, show xstar 0 = r from rfl, Real.sq_sqrt (by positivity)]
      field_simp [hlam.ne']; ring
    simp only [U₁, mem_ofPred_eq, hval]; exact ⟨hca, hcb⟩
  have hE_sub : canonicalObs () 0 ⁻¹' U₀ ∩ canonicalObs () 1 ⁻¹' U₁ ⊆ B \ A := by
    intro ω ⟨hω₀, hω₁⟩
    dsimp [U₀] at hω₀
    have hx₀_sq : (canonicalObs () 0 ω 0) ^ 2 < 1 / 4 := by have := abs_lt.mp hω₀; nlinarith
    have hZ₀ : Z 0 ω < -(3 / 4 : ℝ) * lam () := by
      dsimp [Z]; rw [channelIncrement_apply, scusumIncrement_apply, scoreDiff_gaussian]; nlinarith
    have hZ₁_eq : Z 1 ω = lam () * scoreDiff gaussianPreFamily gaussianPostFamily ()
        (canonicalObs () 1 ω) := by dsimp [Z]; rw [channelIncrement_apply, scusumIncrement_apply]
    have hZ₁_gt : a < Z 1 ω := hZ₁_eq ▸ hω₁.1
    have hZ₁_lt : Z 1 ω < b := hZ₁_eq ▸ hω₁.2
    refine ⟨by change y - x₁ ≤ _; rw [hsup_eq]; exact le_max_of_le_right hZ₁_gt.le, fun hmem ↦ ?_⟩
    change y ≤ headCusumProcess Z x₁ 2 ω at hmem
    rw [headCusumProcess_succ, headCusumProcess_succ, headCusumProcess_zero] at hmem
    have hb1 : b ≤ y := min_le_left _ _
    have hb2 : b ≤ y - x₁ + (3 / 4 : ℝ) * lam () := min_le_right _ _
    rcases le_max_iff.mp hmem with hleft | h0
    · rcases le_max_iff.mp (by linarith : y - Z 1 ω ≤ max (x₁ + Z 0 ω) 0) with hpos | hzero <;>
        linarith
    · linarith
  have hind : IndepFun (canonicalObs (ι := Unit) (m := 1) () 0)
      (canonicalObs (ι := Unit) (m := 1) () 1) P_inf :=
    (hM.iIndepFun_channel_inf ()).indepFun (by decide)
  have hdiff_pos : 0 < P_inf (B \ A) := by
    refine lt_of_lt_of_le ?_ (measure_mono hE_sub)
    rw [hind.measure_inter_preimage_eq_mul U₀ U₁ hU₀_open.measurableSet hU₁_open.measurableSet]
    exact ENNReal.mul_pos (inf_obs_preimage_pos 0 hU₀_open ⟨0, by simp [U₀]⟩).ne'
      (inf_obs_preimage_pos 1 hU₁_open hU₁_ne).ne'
  have hA_meas : MeasurableSet A :=
    ((stronglyAdapted_headCusumProcess (fun k ↦ stronglyMeasurable_channelIncrement _ _ _ _
      hM.measurable_obs () k) x₁ 2).mono
      ((obsFiltration canonicalObs hM.measurable_obs).le 2)).measurable measurableSet_Ici
  have hB_meas : MeasurableSet B := by
    have hm (k : ℕ) : Measurable (Z k) := by
      dsimp [Z]; rw [channelIncrement_def]
      exact (measurable_scusumIncrement gaussianPreFamily gaussianPostFamily lam ()).comp
        (hM.measurable_obs () k)
    rw [show B = {ω | y - x₁ ≤ max (Z 0 ω + Z 1 ω) (Z 1 ω)} from by
      ext ω; dsimp [B]; rw [hsup_eq ω]]
    exact measurableSet_le measurable_const (((hm 0).add (hm 1)).max (hm 1))
  have hsplit : P_inf B = P_inf A + P_inf (B \ A) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    exact measure_union disjoint_sdiff_self_right (hB_meas.diff hA_meas)
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono (measure_ne_top P_inf B)
    (hsplit ▸ ENNReal.lt_add_right (measure_ne_top P_inf A) hdiff_pos.ne')

/-- Specialization of `headCusumProcess_two_prob_lt_sup'_Ico_gaussian` at `x₁ = 1`, `y = 2`,
showing both the strict gap against the untruncated suffix sum and against `channelScusum`. -/
theorem headCusumProcess_two_one_two_prob_lt_gaussian (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    (canonicalPreChangeMeasure gaussianPreFamily).real
      {ω | (2 : ℝ) ≤ headCusumProcess
        (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ()) 1 2 ω} <
    (canonicalPreChangeMeasure gaussianPreFamily).real
      {ω | (2 - 1 : ℝ) ≤ (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
        (fun k ↦ ∑ t ∈ Finset.Ico k 2,
          channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)} ∧
    (canonicalPreChangeMeasure gaussianPreFamily).real
      {ω | (2 : ℝ) ≤ headCusumProcess
        (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ()) 1 2 ω} <
    (canonicalPreChangeMeasure gaussianPreFamily).real
      {ω | (2 - 1 : ℝ) ≤
        channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 2 ω} := by
  have h1 := headCusumProcess_two_prob_lt_sup'_Ico_gaussian lam hlam (x₁ := 1) (y := 2)
    zero_lt_one (by norm_num)
  have heq : {ω | (2 - 1 : ℝ) ≤
      channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 2 ω} =
      {ω | (2 - 1 : ℝ) ≤ (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
        (fun k ↦ ∑ t ∈ Finset.Ico k 2,
          channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)} := by
    ext ω
    exact le_channelScusum_iff_le_sup'_Ico gaussianPreFamily gaussianPostFamily lam canonicalObs ()
      (by decide : 1 ≤ 2) (by norm_num) ω
  exact ⟨h1, heq ▸ h1⟩

/-- Existence of a valid SCUSUM multiplier `lam > 0` for the 1D Gaussian model refuting the
untruncated head-start probability equality at `(1, 2)` and `(lam () / 2, lam ())`. -/
theorem exists_headCusum_prob_ne_sup'_Ico_gaussian :
    IsChangePointFamily gaussianPreFamily gaussianPostFamily canonicalObs
      (canonicalPreChangeMeasure gaussianPreFamily)
      (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ∧
      ∃ lam : Unit → ℝ, 0 < lam () ∧
        Integrable (fun ω ↦ Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
          canonicalObs () 0 ω)) (canonicalPreChangeMeasure gaussianPreFamily) ∧
        ∫ ω, Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
          canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure gaussianPreFamily) = 1 ∧
        (canonicalPreChangeMeasure gaussianPreFamily).real
          {ω | (2 : ℝ) ≤ headCusumProcess
            (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ()) 1 2 ω} <
        (canonicalPreChangeMeasure gaussianPreFamily).real
          {ω | (2 - 1 : ℝ) ≤ (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
            (fun k ↦ ∑ t ∈ Finset.Ico k 2,
              channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)} ∧
        (canonicalPreChangeMeasure gaussianPreFamily).real
          {ω | lam () ≤ headCusumProcess
            (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ())
            (lam () / 2) 2 ω} <
        (canonicalPreChangeMeasure gaussianPreFamily).real
          {ω | lam () - lam () / 2 ≤ (Finset.Ico 0 2).sup' (Finset.nonempty_Ico.mpr (by decide))
            (fun k ↦ ∑ t ∈ Finset.Ico k 2,
              channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () t ω)} := by
  obtain ⟨lam, hlam_pos, hlam_int, hlam_eq⟩ := exists_gaussian_scusumMultiplier
  exact ⟨isChangePointFamily_gaussian, lam, hlam_pos, hlam_int, hlam_eq,
    (headCusumProcess_two_one_two_prob_lt_gaussian lam hlam_pos).1,
    headCusumProcess_two_prob_lt_sup'_Ico_gaussian lam hlam_pos (half_pos hlam_pos)
      (half_lt_self hlam_pos)⟩

end Erratum2

/-! ### Erratum 3 (`main.tex:1418-1435`, `1675`): `(E_j[U_j^+])^2` vs `E_j[(U_j^+)^2]` -/

section Erratum3

/-- Lower bound `16 / 100 < P_j(U_j < 2)` for the 1D Gaussian pair. -/
theorem prob_scoreDiff_lt_two_gt_gaussian :
    (16 / 100 : ℝ) <
      (postChangeMeasure
        (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()).real
        {ω | scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω) < 2} := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_postChange ()
  let P_j := postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()
  let s : Set ℝ := Set.Icc (-(12 / 5 : ℝ)) (12 / 5)
  let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ s}
  have hE_meas : MeasurableSet E := measurableSet_Icc.preimage continuous_coord0.measurable
  have hE_sub : canonicalObs () 0 ⁻¹' E ⊆
      {ω | scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω) < 2} := by
    intro ω hω
    change scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω) < 2
    rw [scoreDiff_gaussian]
    have h1 : -(12 / 5 : ℝ) ≤ canonicalObs () 0 ω 0 := hω.1
    have h2 : canonicalObs () 0 ω 0 ≤ 12 / 5 := hω.2
    nlinarith
  have hdens_low : ∀ x ∈ E, (1214 / 31375 : ℝ) ≤ gaussianPostFamily () x := by
    intro x hx
    have h1 : -(12 / 5 : ℝ) ≤ x 0 := hx.1
    have h2 : x 0 ≤ 12 / 5 := hx.2
    have hexp_ge : (607 / 625 : ℝ) ≤ Real.exp (-(x 0) ^ 2 / (2 * 10 ^ 2)) := by
      have hx_sq : (x 0) ^ 2 ≤ 144 / 25 := by nlinarith
      linarith [Real.add_one_le_exp (-(x 0) ^ 2 / (2 * 10 ^ 2))]
    have hsqrt_lt : Real.sqrt (2 * Real.pi) < 251 / 100 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d4])
    have hpos10 : 0 < Real.sqrt (2 * Real.pi) * 10 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])) (by norm_num)
    have hconst_ge : (10 / 251 : ℝ) ≤ (Real.sqrt (2 * Real.pi) * 10)⁻¹ := by
      calc (10 / 251 : ℝ) = (251 / 10 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.sqrt (2 * Real.pi) * 10)⁻¹ :=
          (inv_le_inv₀ (by norm_num) hpos10).mpr (by linarith)
    rw [gaussianPost_eq, isotropicGaussianDensity_euclid1]
    calc (1214 / 31375 : ℝ) = (10 / 251 : ℝ) * (607 / 625) := by norm_num
      _ ≤ _ := mul_le_mul hconst_ge hexp_ge (by norm_num) (by positivity)
  have hvol_E : (volume : Measure (EuclideanSpace ℝ (Fin 1))) E = ENNReal.ofReal (24 / 5) := by
    rw [show E = euclid1Equiv ⁻¹' s from rfl,
      measurePreserving_euclid1Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc]
    congr 1; norm_num
  have hdens_E : ENNReal.ofReal (29136 / 156875) ≤ densityMeasure (gaussianPostFamily ()) E := by
    rw [densityMeasure_def, withDensity_apply _ hE_meas]
    calc ENNReal.ofReal (29136 / 156875)
        = ENNReal.ofReal (1214 / 31375) * ENNReal.ofReal (24 / 5) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
      _ = ∫⁻ _ in E, ENNReal.ofReal (1214 / 31375) := by rw [setLIntegral_const, hvol_E]
      _ ≤ _ := setLIntegral_mono' hE_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (hdens_low x hx)
  have hmap_E : P_j (canonicalObs () 0 ⁻¹' E) = densityMeasure (gaussianPostFamily ()) E := by
    rw [← Measure.map_apply (hM.measurable_obs () 0) hE_meas, hM.map_postChange_self () 0]
  have hreal_le : (29136 / 156875 : ℝ) ≤ P_j.real
      {ω | scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω) < 2} := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 29136 / 156875)]
    exact ENNReal.toReal_mono (measure_ne_top P_j _) (hdens_E.trans (hmap_E ▸ measure_mono hE_sub))
  linarith

/-- Lower bound `1 + P_j(U_j < 2) ≤ E_j[T_j(lam () * 2)]` (`> 1.16`). -/
theorem one_add_prob_le_integral_untopA_channelStoppingTime_gaussian (lam : Unit → ℝ)
    (hlam : 0 < lam ()) :
    1 + (postChangeMeasure
        (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()).real
        {ω | scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω) < 2} ≤
      ∫ ω, (((channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
          (lam () * 2) ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily)
          ()) := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_postChange ()
  let P_j := postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()
  let b := lam () * 2
  let S : Set (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) :=
    {ω | scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω) < 2}
  have hS_meas : MeasurableSet S :=
    ((measurable_scoreDiff gaussianPreFamily gaussianPostFamily ()).comp
      (hM.measurable_obs () 0)) measurableSet_Iio
  have hae_fin := ae_channelStoppingTime_postChange_self_ne_top hM
    hasHyvarinenRegularity_gaussian_gf hasHyvarinenRegularity_gaussian_gg hlam
    fisherDivergence_gaussian_gf_pos b
  have hT_int := integrable_untopA_channelStoppingTime_postChange_self hM
    hasHyvarinenRegularity_gaussian_gf hasHyvarinenRegularity_gaussian_gg hlam
    fisherDivergence_gaussian_gf_pos b
  have hae_le : (fun ω ↦ (1 : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[P_j]
      fun ω ↦ (((channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
        b ω).untopA : ℕ) : ℝ) := by
    filter_upwards [hae_fin] with ω hfin
    lift channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs () b ω
      to ℕ using hfin with k hk
    have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp
      (hk ▸ one_le_channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
        b ω)
    change (1 : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) ω ≤ (k : ℝ)
    by_cases hmem : ω ∈ S
    · have hne1 : k ≠ 1 := by
        rintro rfl
        obtain ⟨m, hm1, hmle, hbm⟩ := channelStoppingTime_le_iff.mp hk.symm.le
        obtain rfl : m = 1 := le_antisymm hmle hm1
        have hZ1 : channelScusum gaussianPreFamily gaussianPostFamily lam canonicalObs () 1 ω <
            b := by
          rw [channelScusum_succ, channelScusum_zero, zero_add, channelIncrement_apply,
            scusumIncrement_apply]
          exact max_lt (mul_lt_mul_of_pos_left hmem hlam) (mul_pos hlam zero_lt_two)
        exact hZ1.not_ge hbm
      rw [indicator_of_mem hmem]; exact_mod_cast (by omega : 2 ≤ k)
    · rw [indicator_of_notMem hmem, add_zero]; exact_mod_cast hk1
  have hind_int : Integrable (fun ω ↦ (1 : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) ω) P_j :=
    (integrable_const (1 : ℝ)).add ((integrable_const (1 : ℝ)).indicator hS_meas)
  have hlhs : ∫ ω, ((1 : ℝ) + S.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P_j = 1 + P_j.real S := by
    rw [integral_add (integrable_const (1 : ℝ)) ((integrable_const (1 : ℝ)).indicator hS_meas),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_indicator hS_meas,
      setIntegral_const, smul_eq_mul, mul_one]
  exact hlhs ▸ integral_mono_ae hind_int hT_int hae_le

/-- Upper bound `E_j[U_j^+] ≤ 4915 / 100` on the 1D Gaussian pair. -/
theorem integral_posPart_scoreDiff_le_gaussian :
    ∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂(postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ≤
      4915 / 100 := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_postChange ()
  let P_j := postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()
  let U : (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun ω ↦ scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)
  have hU_int := integrable_scoreDiff_postChange_self hM hasHyvarinenRegularity_gaussian_gf
    hasHyvarinenRegularity_gaussian_gg 0
  have hU_val : ∫ ω, U ω ∂P_j = 49005 / 1000 := by
    rw [integral_scoreDiff_postChange_self hM hasHyvarinenRegularity_gaussian_gf
      hasHyvarinenRegularity_gaussian_gg 0, fisherDivergence_gaussian_gf]
  have hsplit : ∀ ω, max (U ω) 0 = U ω + max (-U ω) 0 := fun ω ↦ by
    rcases le_or_gt (U ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h.le, max_eq_right (neg_nonpos.mpr h.le)]; ring
  have hneg_int : Integrable (fun ω ↦ max (-U ω) 0) P_j := by
    rw [show (fun ω ↦ max (-U ω) 0) = fun ω ↦ max (U ω) 0 - U ω from by ext ω; linarith [hsplit ω]]
    exact integrable_posPart_scoreDiff_gaussian.sub hU_int
  have hneg_le : ∫ ω, max (-U ω) 0 ∂P_j ≤ 297 / 2500 := by
    have hmap := hM.map_postChange_self () 0
    have hmeas_n : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        max (-scoreDiff gaussianPreFamily gaussianPostFamily () x) 0) :=
      (measurable_scoreDiff gaussianPreFamily gaussianPostFamily ()).neg.max measurable_const
    have heq_map : ∫ ω, max (-U ω) 0 ∂P_j =
        ∫ x, max (-scoreDiff gaussianPreFamily gaussianPostFamily () x) 0 *
          gaussianPostFamily () x := by
      rw [← integral_map (hM.measurable_obs () 0).aemeasurable hmeas_n.aestronglyMeasurable, hmap,
        integral_densityMeasure measurable_gaussianPost gaussianPost_nonneg]
    let s : Set ℝ := Set.Icc (-(3 / 2 : ℝ)) (3 / 2)
    let c : ℝ := (99 / 100 : ℝ) * (1 / 25)
    have hB_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ s.indicator (fun _ ↦ c) (x 0)) :=
      (measurePreserving_euclid1Equiv.integrable_comp_emb euclid1Equiv.measurableEmbedding).mpr
        ((integrableOn_const (hs := by rw [Real.volume_Icc]; simp)).integrable_indicator
          measurableSet_Icc)
    have hpt_le : ∀ x : EuclideanSpace ℝ (Fin 1),
        max (-scoreDiff gaussianPreFamily gaussianPostFamily () x) 0 * gaussianPostFamily () x ≤
          s.indicator (fun _ ↦ c) (x 0) := by
      intro x
      have hg_le : gaussianPostFamily () x ≤ 1 / 25 := by
        rw [gaussianPost_eq, isotropicGaussianDensity_euclid1]
        have hsqrt_gt : 5 / 2 < Real.sqrt (2 * Real.pi) :=
          Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d4])
        have hpos10 : 0 < Real.sqrt (2 * Real.pi) * 10 :=
          mul_pos (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])) (by norm_num)
        have hinv : (Real.sqrt (2 * Real.pi) * 10)⁻¹ ≤ 1 / 25 :=
          (inv_le_inv₀ hpos10 (by norm_num)).mpr (by linarith) |>.trans_eq (one_div _).symm
        have hexp_le : Real.exp (-(x 0) ^ 2 / (2 * 10 ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
        simpa using mul_le_mul hinv hexp_le (Real.exp_pos _).le (by norm_num)
      by_cases hx : x 0 ∈ s
      · have hmax_le : max (-scoreDiff gaussianPreFamily gaussianPostFamily () x) 0 ≤ 99 / 100 := by
          rw [scoreDiff_gaussian]; exact max_le (by linarith [sq_nonneg (x 0)]) (by norm_num)
        rw [Set.indicator_of_mem hx]
        exact mul_le_mul hmax_le hg_le (gaussianPost_nonneg x) (by norm_num)
      · have hx_sq : (9 / 4 : ℝ) < (x 0) ^ 2 := by
          simp only [s, Set.mem_Icc, not_and, not_le] at hx
          rcases lt_or_ge (x 0) (-(3 / 2 : ℝ)) with hlt | hge
          · nlinarith
          · have := hx hge; nlinarith
        have hU_pos : 0 < scoreDiff gaussianPreFamily gaussianPostFamily () x := by
          rw [scoreDiff_gaussian]; linarith
        rw [max_eq_right (neg_nonpos.mpr hU_pos.le), zero_mul, Set.indicator_of_notMem hx]
    have hmap_int : Integrable
        (fun x ↦ max (-scoreDiff gaussianPreFamily gaussianPostFamily () x) 0)
        (P_j.map (canonicalObs () 0)) :=
      (integrable_map_measure hmeas_n.aestronglyMeasurable
        (hM.measurable_obs () 0).aemeasurable).mpr hneg_int
    have hlhs_int :=
      (integrable_densityMeasure_iff measurable_gaussianPost gaussianPost_nonneg).mp
        (hmap ▸ hmap_int)
    have hB_val : ∫ x : EuclideanSpace ℝ (Fin 1), s.indicator (fun _ ↦ c) (x 0) = 297 / 2500 := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ s.indicator (fun _ ↦ c) (x 0)) =
          fun x ↦ s.indicator (fun _ ↦ c) (euclid1Equiv x) from rfl,
        measurePreserving_euclid1Equiv.integral_comp' (s.indicator fun _ ↦ c),
        integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num [c]
    rw [heq_map]; exact (integral_mono hlhs_int hB_int hpt_le).trans_eq hB_val
  calc ∫ ω, max (U ω) 0 ∂P_j
      = ∫ ω, U ω ∂P_j + ∫ ω, max (-U ω) 0 ∂P_j := by
        simp_rw [hsplit]; exact integral_add hU_int hneg_int
    _ ≤ 49005 / 1000 + 297 / 2500 := add_le_add hU_val.le hneg_le
    _ ≤ 4915 / 100 := by norm_num

/-- For any positive `lam` at `b = lam () * 2`, the misprinted Lorden stopping-time upper bound
using `(E_j[U_j^+])^2` evaluates strictly below `1.06`, whereas `E_j[T_j(b)] > 1.16`. -/
theorem lorden_misprinted_stoppingTime_bound_false_gaussian (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    (lam () * 2) / (lam () *
        InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) +
      (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
      (InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) ^ 2 <
      106 / 100 ∧
    (116 / 100 : ℝ) <
      ∫ ω, (((channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
        (lam () * 2) ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ∧
    ¬ (∫ ω, (((channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
        (lam () * 2) ω).untopA : ℕ) : ℝ)
        ∂(postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ≤
      (lam () * 2) / (lam () *
        InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) +
      (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
      (InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) ^ 2) := by
  let P_j := postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()
  let I_j := InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())
  let E_plus := ∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
    ∂P_j
  have hE_nn : 0 ≤ E_plus := integral_nonneg fun _ ↦ le_max_right _ _
  have hE_le : E_plus ≤ 4915 / 100 := integral_posPart_scoreDiff_le_gaussian
  have hE_sq : E_plus ^ 2 ≤ (4915 / 100 : ℝ) ^ 2 := by nlinarith
  have hrhs_lt : (lam () * 2) / (lam () * I_j) + E_plus ^ 2 / I_j ^ 2 < 106 / 100 := by
    rw [mul_div_mul_left 2 I_j hlam.ne']
    have hle1 : 2 / I_j + E_plus ^ 2 / I_j ^ 2 ≤
        2 / (49005 / 1000 : ℝ) + (4915 / 100 : ℝ) ^ 2 / (49005 / 1000 : ℝ) ^ 2 := by
      rw [show I_j = 49005 / 1000 from fisherDivergence_gaussian_gf]; gcongr
    linarith [hle1, show (2 / (49005 / 1000 : ℝ) + (4915 / 100 : ℝ) ^ 2 / (49005 / 1000 : ℝ) ^ 2 :
      ℝ) < 106 / 100 by norm_num]
  have hlhs_gt : (116 / 100 : ℝ) <
      ∫ ω, (((channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
        (lam () * 2) ω).untopA : ℕ) : ℝ) ∂P_j :=
    lt_of_lt_of_le (by linarith [prob_scoreDiff_lt_two_gt_gaussian])
      (one_add_prob_le_integral_untopA_channelStoppingTime_gaussian lam hlam)
  exact ⟨hrhs_lt, hlhs_gt, by linarith⟩

/-- Via Wald's first identity at `b = lam () * 2`, the misprinted Lorden overshoot bound using
`(E_j[Y_j^+])^2 / (lam_j * I_j)` is strictly smaller than the expected overshoot. -/
theorem lorden_misprinted_overshoot_bound_false_gaussian (lam : Unit → ℝ) (hlam : 0 < lam ()) :
    (∫ ω, max (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () 0 ω) 0
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
      (lam () * InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) <
      ∫ ω, (stoppedValue (scusumRandomWalk gaussianPreFamily gaussianPostFamily lam canonicalObs ())
        (channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
          (lam () * 2)) ω - lam () * 2)
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ∧
    ¬ (∫ ω, (stoppedValue
          (scusumRandomWalk gaussianPreFamily gaussianPostFamily lam canonicalObs ())
        (channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
          (lam () * 2)) ω - lam () * 2)
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ≤
      (∫ ω, max (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () 0 ω) 0
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
      (lam () *
        InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ()))) := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_postChange ()
  let P_j := postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()
  let Z := channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs ()
  let b := lam () * 2
  let τ := channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs () b
  let I_j := InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ by
    dsimp [Z]; rw [channelIncrement_def]
    exact (measurable_scusumIncrement gaussianPreFamily gaussianPostFamily lam ()).comp
      (hM.measurable_obs () k)
  have hZ_indep : iIndepFun Z P_j := by
    rw [show Z = fun k ↦ scusumIncrement gaussianPreFamily gaussianPostFamily lam () ∘
        canonicalObs () k from funext fun k ↦ channelIncrement_def _ _ _ _ () k]
    exact (hM.iIndepFun_channel_postChange () ()).comp _ fun _ ↦
      measurable_scusumIncrement _ _ lam ()
  have hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P_j P_j := fun k ↦ by
    simp only [Z, channelIncrement_def]
    exact (hM.identDistrib_channel_postChange () () k).comp (measurable_scusumIncrement _ _ lam ())
  have hZ0_int := integrable_channelIncrement_postChange_self hM lam
    hasHyvarinenRegularity_gaussian_gf hasHyvarinenRegularity_gaussian_gg 0
  have hτ_st : IsStoppingTime (prefixFiltration Z hZ_meas) τ := by
    rw [show τ = cusumPosStoppingTime Z b from
      channelStoppingTime_eq_cusumPosStoppingTime _ _ _ _ () b]
    exact isStoppingTime_cusumPosStoppingTime
      (fun k ↦ (measurable_prefixFiltration_succ Z hZ_meas k).stronglyMeasurable) b
  have hτ_fin := lintegral_channelStoppingTime_postChange_self_ne_top hM
    hasHyvarinenRegularity_gaussian_gf hasHyvarinenRegularity_gaussian_gg hlam
    fisherDivergence_gaussian_gf_pos b
  have hover_eq : ∫ ω, (stoppedValue (scusumRandomWalk gaussianPreFamily gaussianPostFamily lam
      canonicalObs ()) τ ω - b) ∂P_j =
      (lam () * I_j) * (∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P_j) - b := by
    have hS_int := integrable_stoppedValue_partialSumProcess_of_iIndepFun hZ_meas hZ_indep hZ_ident
      hZ0_int hτ_st hτ_fin
    have hwald := integral_stoppedValue_partialSumProcess_of_iIndepFun hZ_meas hZ_indep hZ_ident
      hZ0_int hτ_st hτ_fin
    have hdrift := integral_channelIncrement_postChange_self hM lam
      hasHyvarinenRegularity_gaussian_gf hasHyvarinenRegularity_gaussian_gg 0
    have hut : ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P_j = (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_j).toReal := by
      rw [← (integrable_untopA_of_lintegral_ne_top hτ_st hτ_fin).2,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]
    rw [scusumRandomWalk_def, integral_sub hS_int (integrable_const b), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hwald, hdrift, hut]
  have hrhs_eq : (∫ ω, max (Z 0 ω) 0 ∂P_j) ^ 2 / (lam () * I_j) = (lam () * I_j) *
      ((∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂P_j) ^ 2 / I_j ^ 2) := by
    have hnum_eq : ∫ ω, max (Z 0 ω) 0 ∂P_j = lam () *
        ∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
          ∂P_j := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp [Z]; rw [channelIncrement_apply, scusumIncrement_apply, mul_max_of_nonneg _ _ hlam.le,
        mul_zero]
    rw [hnum_eq, mul_pow]; field_simp [hlam.ne', fisherDivergence_gaussian_gf_pos.ne']
  have hstop_bad := lorden_misprinted_stoppingTime_bound_false_gaussian lam hlam
  have hlt_T : b / (lam () * I_j) +
      (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂P_j) ^ 2 / I_j ^ 2 < ∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P_j := by
    dsimp only [b, τ, P_j, I_j]
    exact (hstop_bad.1.trans (by norm_num : (106 / 100 : ℝ) < 116 / 100)).trans hstop_bad.2.1
  have hmul_pos : 0 < lam () * I_j := mul_pos hlam fisherDivergence_gaussian_gf_pos
  have hlt_mul := mul_lt_mul_of_pos_left hlt_T hmul_pos
  rw [mul_add, mul_div_cancel₀ _ hmul_pos.ne', ← hrhs_eq] at hlt_mul
  exact ⟨by linarith [hover_eq], not_le_of_gt (by linarith [hover_eq])⟩

/-- Strict variance gap `(E_j[U_j^+])^2 < E_j[(U_j^+)^2]` under `P_j`. -/
theorem posPart_expectation_sq_lt_integral_sq_gaussian :
    (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 <
      ∫ ω, (max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0) ^ 2
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) := by
  let hM := isChangePointFamily_gaussian
  have := hM.prob_postChange ()
  let P_j := postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()
  let Uplus : (ℕ → Unit → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun ω ↦ max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
  let μ := ∫ ω, Uplus ω ∂P_j
  have h1 : Integrable Uplus P_j := integrable_posPart_scoreDiff_gaussian
  have h2 : Integrable (fun ω ↦ Uplus ω ^ 2) P_j := integrable_posPart_sq_scoreDiff_gaussian
  have hsub_int : Integrable (fun ω ↦ Uplus ω ^ 2 - 2 * μ * Uplus ω) P_j :=
    h2.sub (h1.const_mul (2 * μ))
  have hvar_int : Integrable (fun ω ↦ (Uplus ω - μ) ^ 2) P_j := by
    rw [show (fun ω ↦ (Uplus ω - μ) ^ 2) = fun ω ↦ Uplus ω ^ 2 - 2 * μ * Uplus ω + μ ^ 2
      from by ext ω; ring]
    exact hsub_int.add (integrable_const _)
  have hvar_eq : ∫ ω, (Uplus ω - μ) ^ 2 ∂P_j = (∫ ω, Uplus ω ^ 2 ∂P_j) - μ ^ 2 := by
    rw [show (fun ω ↦ (Uplus ω - μ) ^ 2) = fun ω ↦ Uplus ω ^ 2 - 2 * μ * Uplus ω + μ ^ 2
      from by ext ω; ring, integral_add hsub_int (integrable_const _),
      integral_sub h2 (h1.const_mul (2 * μ)), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    ring
  have hμ_ge : 49005 / 1000 ≤ μ := by
    have hU_int := integrable_scoreDiff_postChange_self hM hasHyvarinenRegularity_gaussian_gf
      hasHyvarinenRegularity_gaussian_gg 0
    have hU_val : ∫ ω, scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)
        ∂P_j = 49005 / 1000 := by
      rw [integral_scoreDiff_postChange_self hM hasHyvarinenRegularity_gaussian_gf
        hasHyvarinenRegularity_gaussian_gg 0, fisherDivergence_gaussian_gf]
    exact hU_val ▸ integral_mono hU_int h1 (fun _ ↦ le_max_left _ _)
  let U_open : Set (EuclideanSpace ℝ (Fin 1)) := {x | |x 0| < 1}
  have hU_open : IsOpen U_open := isOpen_lt (continuous_abs.comp continuous_coord0) continuous_const
  let A := canonicalObs () 0 ⁻¹' U_open
  have hA_pos : 0 < P_j.real A := by
    have hmap : P_j A = densityMeasure (gaussianPostFamily ()) U_open := by
      rw [← Measure.map_apply (hM.measurable_obs () 0) hU_open.measurableSet,
        hM.map_postChange_self () 0]
    have hd : 0 < P_j A := hmap ▸ densityMeasure_pos_of_isOpen measurable_gaussianPost
      gaussianPost_pos hU_open ⟨0, by simp [U_open]⟩
    rw [measureReal_def]; exact ENNReal.toReal_pos hd.ne' (measure_ne_top P_j A)
  have hset_int : ∫ ω in A, (Uplus ω - μ) ^ 2 ∂P_j = μ ^ 2 * P_j.real A := by
    have hcongr : Set.EqOn (fun ω ↦ (Uplus ω - μ) ^ 2) (fun _ ↦ μ ^ 2) A := fun ω hω ↦ by
      dsimp [Uplus]
      rw [max_eq_right (scoreDiff_gaussian_neg_of_abs_lt_one hω).le, zero_sub, neg_sq]
    rw [setIntegral_congr_fun (hU_open.measurableSet.preimage (hM.measurable_obs () 0)) hcongr,
      setIntegral_const, smul_eq_mul, mul_comm]
  have hvar_pos : 0 < ∫ ω, (Uplus ω - μ) ^ 2 ∂P_j :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by linarith)) hA_pos)
      (hset_int ▸ setIntegral_le_integral hvar_int (Eventually.of_forall fun _ ↦ sq_nonneg _))
  linarith [hvar_eq]

/-- Replacing `E_j[(U_j^+)^2]` with `(E_j[U_j^+])^2` strictly underestimates `ζ_{ij}(b)` for
every `0 ≤ b`. -/
theorem zeta_misprinted_lt_zeta_true_gaussian (lam_i D_fg ω_i b : ℝ) (hb : 0 ≤ b) :
    (ω_i + b) * Real.exp (-b) / (lam_i * D_fg) +
      (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
      ((InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) ^ 2 *
        (1 + b)) <
    (ω_i + b) * Real.exp (-b) / (lam_i * D_fg) +
      (∫ ω, (max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0) ^ 2
        ∂(postChangeMeasure
          (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) /
      ((InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) ^ 2 *
        (1 + b)) := by
  have hden : 0 <
      (InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) ^ 2 *
        (1 + b) := mul_pos (sq_pos_of_pos fisherDivergence_gaussian_gf_pos) (by linarith)
  gcongr
  exact posPart_expectation_sq_lt_integral_sq_gaussian

/-- Bundled disproof of the misprinted `(E_j[U_j^+])^2` Lorden stopping-time, overshoot, and
`ζ_{ij}(b)` variance bounds under all standing assumptions at `b = lam () * 2`. -/
theorem exists_gaussian_lorden_and_zeta_counterexample :
    IsChangePointFamily gaussianPreFamily gaussianPostFamily canonicalObs
      (canonicalPreChangeMeasure gaussianPreFamily)
      (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ∧
      InformationTheory.HasHyvarinenRegularity (gaussianPostFamily ()) (gaussianPreFamily ()) ∧
      Integrable (fun ω ↦ (max (scoreDiff gaussianPreFamily gaussianPostFamily ()
        (canonicalObs () 0 ω)) 0) ^ 2)
        (postChangeMeasure (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ∧
      ∃ lam : Unit → ℝ, 0 < lam () ∧
        Integrable (fun ω ↦ Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
          canonicalObs () 0 ω)) (canonicalPreChangeMeasure gaussianPreFamily) ∧
        ∫ ω, Real.exp (channelIncrement gaussianPreFamily gaussianPostFamily lam
          canonicalObs () 0 ω) ∂(canonicalPreChangeMeasure gaussianPreFamily) = 1 ∧
        ¬ (∫ ω, (((channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
            (lam () * 2) ω).untopA : ℕ) : ℝ)
            ∂(postChangeMeasure
              (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ≤
          (lam () * 2) / (lam () *
            InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) +
          (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
            ∂(postChangeMeasure
              (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
          (InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ())) ^ 2) ∧
        ¬ (∫ ω, (stoppedValue
            (scusumRandomWalk gaussianPreFamily gaussianPostFamily lam canonicalObs ())
            (channelStoppingTime gaussianPreFamily gaussianPostFamily lam canonicalObs ()
              (lam () * 2)) ω - lam () * 2)
            ∂(postChangeMeasure
              (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) ≤
          (∫ ω, max (channelIncrement gaussianPreFamily gaussianPostFamily lam canonicalObs () 0 ω)
              0
            ∂(postChangeMeasure
              (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 /
          (lam () *
            InformationTheory.fisherDivergence (gaussianPostFamily ()) (gaussianPreFamily ()))) ∧
        (∫ ω, max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0
          ∂(postChangeMeasure
            (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ())) ^ 2 <
          ∫ ω, (max (scoreDiff gaussianPreFamily gaussianPostFamily () (canonicalObs () 0 ω)) 0) ^ 2
            ∂(postChangeMeasure
              (canonicalChangePointMeasure gaussianPreFamily gaussianPostFamily) ()) := by
  obtain ⟨lam, hlam_pos, hlam_int, hlam_eq⟩ := exists_gaussian_scusumMultiplier
  exact ⟨isChangePointFamily_gaussian, hasHyvarinenRegularity_gaussian_gf,
    integrable_posPart_sq_scoreDiff_gaussian, lam, hlam_pos, hlam_int, hlam_eq,
    (lorden_misprinted_stoppingTime_bound_false_gaussian lam hlam_pos).2.2,
    (lorden_misprinted_overshoot_bound_false_gaussian lam hlam_pos).2,
    posPart_expectation_sq_lt_integral_sq_gaussian⟩

end Erratum3

end Papers.arxiv_2511_03967
