module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giovanni Brigati, Paolo
   Giudici, Giuseppe Toscani, "From Kinetic Theory to AI: a Rediscovery of High-Dimensional
   Divergences and Their Properties", arXiv:2507.11387 (v1), https://arxiv.org/abs/2507.11387v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11387.Desiderata
public import Papers.arxiv_2507_11387.Divergences
public import Papers.arxiv_2507_11387.Counterexamples

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2507_11387.EnergyFourier
import Papers.arxiv_2507_11387.FourierComparisons

/-! # Quadratic-Mean and Energy Differentiability of the Gaussian Shift Family
Formalization of Section 7.1.3 parametric quadratic-mean regularity
(`isDiffParamFamily_gaussianShiftFamily`) and right-differentiability of `energyDiv 1` and
`fourierDiv 2` along `gaussianShiftFamily` (`arXiv:2507.11387v1`), under standard Lean axioms. -/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_2507_11387

private lemma euclid1_norm_sub_eq (u y : EuclidVec 1) : ‖u - y‖ = |u 0 - y 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq]; simp
private lemma stdGaussian1_coord_eq :
    (stdGaussianProb 1 : Measure (EuclidVec 1)).map (fun x ↦ x 0) = gaussianReal 0 1 := by
  rw [stdGaussianProb_toMeasure, ← multivariateGaussian_zero_one]
  simpa using (measurePreserving_eval_multivariateGaussian (ι := Fin 1) (μ := 0) .one
    (i := 0)).map_eq
private lemma gaussianShiftFamily_coord_eq (t : ℝ) :
    (gaussianShiftFamily t : Measure (EuclidVec 1)).map (fun x ↦ x 0) = gaussianReal t 1 := by
  have hm : Measurable (fun x : EuclidVec 1 ↦ x 0) := (PiLp.continuous_apply 2 _ 0).measurable
  rw [gaussianShiftFamily_def, probMap_toMeasure, Measure.map_map hm (by fun_prop),
    show (fun x : EuclidVec 1 ↦ x 0) ∘ (id + fun _ ↦ t • EuclideanSpace.single 0 1) =
      (· + t) ∘ (fun x ↦ x 0) by ext; simp, ← Measure.map_map (by fun_prop) hm,
    stdGaussian1_coord_eq]; simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) t
private lemma integral_euclid1_coord_eq {α m : ℝ} {v : ℝ≥0} {η : ProbMeasure 1}
    (hmap : (η : Measure (EuclidVec 1)).map (fun y ↦ y 0) = gaussianReal m v) (u : EuclidVec 1) :
    ∫ y, ‖u - y‖ ^ α ∂(η : Measure _) = ∫ z, |u 0 - z| ^ α ∂(gaussianReal m v) := by
  simp_rw [euclid1_norm_sub_eq]; rw [← hmap]; exact (integral_map (PiLp.continuous_apply 2
    (fun _ ↦ ℝ) 0).aemeasurable ((continuous_const.sub continuous_id).abs.measurable.pow_const
    α).aestronglyMeasurable).symm
private lemma energyCrossIntegral_gaussianShift_self (α t : ℝ) :
    energyCrossIntegral α (gaussianShiftFamily t) (gaussianShiftFamily t) =
      energyCrossIntegral α (stdGaussianProb 1) (stdGaussianProb 1) := by
  rw [energyCrossIntegral_def, energyCrossIntegral_def, gaussianShiftFamily_def,
    probMap_toMeasure, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  exact (integral_map (by fun_prop) ((continuous_norm.comp (continuous_fst.sub
    continuous_snd)).measurable.pow_const α).aestronglyMeasurable).trans
    (integral_congr_ae (.of_forall fun _ ↦ by simp))

private lemma energyCrossIntegral_probDirac_gaussianShift_deriv (u : EuclidVec 1) (r : ℝ) :
    HasDerivAt (fun s ↦ energyCrossIntegral 1 (probDirac u) (gaussianShiftFamily s))
      (∫ z : ℝ, (if z ∈ Ioi (u 0 - r) then (1 : ℝ) else -1) ∂(gaussianReal 0 1)) r := by
  have hrew (s : ℝ) : energyCrossIntegral 1 (probDirac u) (gaussianShiftFamily s) =
      ∫ z : ℝ, |z + (s - u 0)| ∂(gaussianReal 0 1) := by
    rw [energyCrossIntegral_probDirac_left zero_le_one (gaussianShiftFamily_hasRealMoment_one s),
      integral_euclid1_coord_eq (gaussianShiftFamily_coord_eq s) u, ← show
        (gaussianReal (0 : ℝ) 1).map (· + s) = gaussianReal s 1 from by
        simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 1) s,
      integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp; rw [rpow_one, abs_sub_comm]; ring_nf)
  have hdiff : ∀ᵐ z ∂(gaussianReal (0 : ℝ) 1), HasDerivAt (fun s : ℝ ↦ |z + (s - u 0)|)
      (if z ∈ Ioi (u 0 - r) then (1 : ℝ) else -1) r := by
    filter_upwards [compl_mem_ae_iff.mpr (@measure_singleton _ _ (gaussianReal 0 1)
      (nullSingletonClass_gaussianReal one_ne_zero) (u 0 - r))] with z hz
    have hd := ((hasDerivAt_id r).sub_const (u 0)).const_add z
    rcases lt_or_gt_of_ne hz with h | h
    · simpa [not_lt.mpr h.le] using (hd.neg.congr_deriv (by ring)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds (show r < u 0 - z by linarith)) fun _ hs ↦
          abs_of_neg (by simp only [id_eq]; linarith [mem_Iio.mp hs]))
    · simpa [h] using (hd.congr_deriv (by ring)).congr_of_eventuallyEq (eventually_of_mem
        (Ioi_mem_nhds (show u 0 - z < r by linarith)) fun _ hs ↦
          abs_of_pos (by simp only [id_eq]; linarith [mem_Ioi.mp hs]))
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun s z ↦ |z + (s - u 0)|)
    (bound := fun _ : ℝ ↦ (1 : ℝ)) univ_mem (.of_forall fun _ ↦ (by fun_prop))
    (by simpa [Pi.add_apply] using ((memLp_id_gaussianReal 1).integrable le_rfl |>.add
      (integrable_const (r - u 0))).norm) (Measurable.ite (measurableSet_Ioi (a := u 0 - r))
      measurable_const measurable_const).aestronglyMeasurable (.of_forall fun z ↦ by
      rw [lipschitzOnWith_iff_dist_le_mul]; intro a _ b _
      simpa [Real.dist_eq, show z + (a - u 0) - (z + (b - u 0)) = a - b by ring] using
        abs_abs_sub_abs_le_abs_sub (z + (a - u 0)) (z + (b - u 0)))
    (integrable_const 1) hdiff).2.congr_of_eventuallyEq (.of_forall hrew)
private lemma energyCrossIntegral_gaussianShift_eq (u v : ℝ) :
    energyCrossIntegral 1 (gaussianShiftFamily u) (gaussianShiftFamily v) =
      ∫ w : ℝ, |w + (u - v)| ∂(gaussianReal 0 2) := by
  have hm : Measurable (fun x : EuclidVec 1 ↦ x 0) := (PiLp.continuous_apply 2 _ 0).measurable
  have hsub : ((gaussianReal u 1).prod (gaussianReal v 1)).map (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) =
      gaussianReal (u - v) 2 := by
    rw [show (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map id (-·)
        by ext; simp [sub_eq_add_neg], ← Measure.map_map measurable_add (by fun_prop),
      ← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
      gaussianReal_map_neg, ← Measure.conv, gaussianReal_conv_gaussianReal, ← sub_eq_add_neg,
      show (1 : ℝ≥0) + 1 = 2 by norm_num]
  have hsh : (gaussianReal (0 : ℝ) 2).map (· + (u - v)) = gaussianReal (u - v) 2 := by
    simpa using gaussianReal_map_add_const (μ := (0 : ℝ)) (v := 2) (u - v)
  rw [energyCrossIntegral_def]; simp_rw [rpow_one, euclid1_norm_sub_eq]
  have h1 := integral_map (μ := (gaussianShiftFamily u : Measure _).prod
    (gaussianShiftFamily v : Measure _)) (hm.prodMap hm).aemeasurable
    (continuous_fst.sub continuous_snd).abs.aestronglyMeasurable
  rw [← Measure.map_prod_map _ _ hm hm, gaussianShiftFamily_coord_eq, gaussianShiftFamily_coord_eq,
    ← integral_map (μ := (gaussianReal u 1).prod (gaussianReal v 1))
      (continuous_fst.sub continuous_snd).aemeasurable continuous_abs.aestronglyMeasurable,
    hsub, ← hsh, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable] at h1
  exact h1.symm
private lemma rawEnergyQuadForm_gaussianShift_eq (θ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    rawEnergyQuadForm 1 (gaussianShiftFamily (θ + s)) (gaussianShiftFamily θ) =
      2 * ∫ w in Icc (-s) s, gaussianPDFReal 0 2 w * max (s - |w|) 0 := by
  have hint (c : ℝ) : Integrable (fun w : ℝ ↦ |w + c|) (gaussianReal 0 2) := by
    simpa [Pi.add_apply] using ((memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 2) 1).integrable
      le_rfl |>.add (integrable_const c)).norm
  have hpt (w : ℝ) : |w + s| + |w + (-s)| - 2 * |w| = 2 * max (s - |w|) 0 := by
    rcases abs_cases w with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases (w + s) with ⟨_, _⟩ | ⟨_, _⟩
      <;> rcases abs_cases (w + -s) with ⟨_, _⟩ | ⟨_, _⟩
      <;> rcases max_cases (s - |w|) 0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hs]
  have hraw : rawEnergyQuadForm 1 (gaussianShiftFamily (θ + s)) (gaussianShiftFamily θ) =
      2 * ∫ w : ℝ, max (s - |w|) 0 ∂(gaussianReal 0 2) := by
    rw [rawEnergyQuadForm_def, energySign_one, one_mul, two_mul]
    nth_rw 2 [energyCrossIntegral_symm]
    simp_rw [energyCrossIntegral_gaussianShift_eq, sub_self, add_zero,
      show θ + s - θ = s by ring, show θ - (θ + s) = -s by ring]
    have h2 := (integral_sub ((hint s).add (hint (-s))) ((by simpa using hint 0 :
      Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 2)).const_mul 2)).trans (by
      simp only [Pi.add_apply]; rw [integral_add (hint s) (hint (-s)), integral_const_mul])
    have h3 : ∫ w, (|w + s| + |w + (-s)| - 2 * |w|) ∂(gaussianReal 0 2) =
        2 * ∫ w, max (s - |w|) 0 ∂(gaussianReal 0 2) := by simp_rw [hpt, integral_const_mul]
    simp only [Pi.add_apply] at h2; linarith
  rw [hraw, integral_gaussianReal_eq_integral_smul (by norm_num : (2 : ℝ≥0) ≠ 0)]
  simp_rw [smul_eq_mul]; exact congrArg (2 * ·) (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun w hw ↦ by
      simp [max_eq_right (sub_neg.mpr (lt_of_not_ge fun h ↦ hw (abs_le.mp h))).le]).symm
private lemma setIntegral_sub_abs_Icc {s : ℝ} (hs : 0 ≤ s) :
    ∫ w in Icc (-s) s, (s - |w|) = s ^ 2 := by
  have hi : Continuous fun w : ℝ ↦ s - |w| := continuous_const.sub continuous_abs
  have hI (a b c : ℝ) (h : ∀ w ∈ uIcc a b, |w| = c * w) :
      ∫ w in a..b, (s - |w|) = (s * b - c * b ^ 2 / 2) - (s * a - c * a ^ 2 / 2) := by
    rw [intervalIntegral.integral_congr (g := fun w ↦ s - c * w) fun w hw ↦ by rw [h w hw]]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ s * x - c * x ^ 2 / 2)
      (fun w _ ↦ (((hasDerivAt_id w).const_mul s).sub ((((hasDerivAt_id w).pow 2).const_mul
        c).div_const 2)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring))
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -s ≤ s),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hi.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _), hI (-s) 0 (-1) (fun w hw ↦ by
      rw [abs_of_nonpos (uIcc_of_le (neg_nonpos.mpr hs) ▸ hw).2]; ring),
    hI 0 s 1 (fun w hw ↦ by rw [abs_of_nonneg (uIcc_of_le hs ▸ hw).1]; ring)]; ring

private def euclid1EquivReal : EuclidVec 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euclid1EquivReal_apply (x : EuclidVec 1) : euclid1EquivReal x = x 0 := rfl

private lemma volume_preserving_euclid1EquivReal :
    MeasurePreserving euclid1EquivReal volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private lemma gaussianShiftFamily_eq_withDensity (t : ℝ) :
    (gaussianShiftFamily t : Measure (EuclidVec 1)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal t 1 (euclid1EquivReal x))) := by
  refine Measure.ext fun s hs ↦ ?_
  have h1 : (gaussianShiftFamily t : Measure (EuclidVec 1)) s =
      ((gaussianShiftFamily t : Measure (EuclidVec 1)).map euclid1EquivReal)
        (euclid1EquivReal.symm ⁻¹' s) := by
    rw [Measure.map_apply euclid1EquivReal.measurable
      (hs.preimage euclid1EquivReal.symm.measurable)]
    congr 1; ext x; simp
  have hmap : (gaussianShiftFamily t : Measure (EuclidVec 1)).map euclid1EquivReal =
      gaussianReal t 1 := by
    rw [show (euclid1EquivReal : EuclidVec 1 → ℝ) = fun x ↦ x 0 from
      funext euclid1EquivReal_apply, gaussianShiftFamily_coord_eq]
  rw [h1, hmap, gaussianReal_of_var_ne_zero t one_ne_zero,
    withDensity_apply _ (hs.preimage euclid1EquivReal.symm.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage euclid1EquivReal.symm.measurable),
    ← lintegral_indicator hs,
    ← volume_preserving_euclid1EquivReal.lintegral_comp_emb euclid1EquivReal.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, gaussianPDF_def]

private def gaussianSqrt (t y : ℝ) : ℝ :=
  √((√(2 * Real.pi))⁻¹) * Real.exp (-(y - t) ^ 2 / 4)

private lemma sqrt_gaussianPDFReal_one (t y : ℝ) :
    √(gaussianPDFReal t 1 y) = gaussianSqrt t y := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), gaussianSqrt]
  congr 1
  rw [show Real.exp (-(y - t) ^ 2 / 2) =
      Real.exp (-(y - t) ^ 2 / 4) * Real.exp (-(y - t) ^ 2 / 4) by
      rw [← Real.exp_add]; congr 1; ring,
    Real.sqrt_mul_self (Real.exp_nonneg _)]

private lemma hasDerivAt_gaussianSqrt (t y : ℝ) :
    HasDerivAt (fun r ↦ gaussianSqrt r y) (((y - t) / 2) * gaussianSqrt t y) t := by
  have hd : HasDerivAt (fun r : ℝ ↦ -(y - r) ^ 2 / 4) ((y - t) / 2) t :=
    (((((hasDerivAt_id t).const_sub y).pow 2).neg).div_const 4).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  exact ((hd.exp).const_mul (√((√(2 * Real.pi))⁻¹))).congr_deriv
    (by simp only [gaussianSqrt]; ring)

private lemma gaussianSqrt_diffQuot_sq_le (θ y h : ℝ) (hh0 : h ≠ 0) (hh1 : |h| ≤ 1) :
    ((gaussianSqrt (θ + h) y - gaussianSqrt θ y) / h -
        ((y - θ) / 2) * gaussianSqrt θ y) ^ 2 ≤
      (13 * (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) * √(8 * Real.pi)) *
        gaussianPDFReal θ 4 y := by
  have hc : Continuous (fun r ↦ gaussianSqrt r y) := by dsimp only [gaussianSqrt]; fun_prop
  obtain ⟨t₁, ht1_slope, ht1_bd⟩ : ∃ t₁ : ℝ,
      (gaussianSqrt (θ + h) y - gaussianSqrt θ y) / h = ((y - t₁) / 2) * gaussianSqrt t₁ y ∧
        |t₁ - θ| ≤ 1 := by
    rcases lt_or_gt_of_ne hh0 with hh_lt | hh_gt
    · obtain ⟨t₁, ht₁, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ gaussianSqrt r y)
        (fun r ↦ ((y - r) / 2) * gaussianSqrt r y) (by linarith : θ + h < θ)
        hc.continuousOn (fun r _ ↦ hasDerivAt_gaussianSqrt r y)
      refine ⟨t₁, ?_, abs_le.mpr ⟨by linarith [ht₁.1, (abs_le.mp hh1).1],
        by linarith [ht₁.2, (abs_le.mp hh1).2]⟩⟩
      have hne : θ - (θ + h) ≠ 0 := sub_ne_zero.mpr (by linarith)
      rw [hslope]; field_simp [hh0, hne]; ring
    · obtain ⟨t₁, ht₁, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ gaussianSqrt r y)
        (fun r ↦ ((y - r) / 2) * gaussianSqrt r y) (by linarith : θ < θ + h)
        hc.continuousOn (fun r _ ↦ hasDerivAt_gaussianSqrt r y)
      refine ⟨t₁, ?_, abs_le.mpr ⟨by linarith [ht₁.1, (abs_le.mp hh1).1],
        by linarith [ht₁.2, (abs_le.mp hh1).2]⟩⟩
      have hne : θ + h - θ ≠ 0 := sub_ne_zero.mpr (by linarith)
      rw [hslope]; field_simp [hh0, hne]; ring
  rw [ht1_slope]
  let z : ℝ := y - θ
  let ξ : ℝ := t₁ - θ
  have hξsq : ξ ^ 2 ≤ 1 := by nlinarith [(abs_le.mp ht1_bd).1, (abs_le.mp ht1_bd).2]
  have hgsq (r : ℝ) : gaussianSqrt r y ^ 2 = (√(2 * Real.pi))⁻¹ * Real.exp (-(y - r) ^ 2 / 2) := by
    rw [gaussianSqrt, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _)), sq,
      ← Real.exp_add]
    congr 2; ring
  have hsplit : (((y - t₁) / 2) * gaussianSqrt t₁ y - ((y - θ) / 2) * gaussianSqrt θ y) ^ 2 ≤
      2 * (((y - t₁) / 2) * gaussianSqrt t₁ y) ^ 2 +
        2 * (((y - θ) / 2) * gaussianSqrt θ y) ^ 2 := by
    nlinarith [sq_nonneg (((y - t₁) / 2) * gaussianSqrt t₁ y + ((y - θ) / 2) * gaussianSqrt θ y)]
  have hterm1 : 2 * (((y - t₁) / 2) * gaussianSqrt t₁ y) ^ 2 ≤
      9 * (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by
    rw [mul_pow, div_pow, hgsq t₁, show y - t₁ = z - ξ by dsimp [z, ξ]; ring]
    have hpoly : (z - ξ) ^ 2 ≤ 2 * z ^ 2 + 2 := by nlinarith [sq_nonneg (z + ξ), hξsq]
    have hpolye : 2 * z ^ 2 + 2 ≤ 18 * Real.exp (z ^ 2 / 8) := by
      linarith [Real.add_one_le_exp (z ^ 2 / 8), sq_nonneg z]
    have hexp1 : Real.exp (-(z - ξ) ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (z - 2 * ξ), hξsq])
    have hmul := mul_le_mul (hpoly.trans hpolye) hexp1 (Real.exp_nonneg _) (by positivity)
    have heq : (18 * Real.exp (z ^ 2 / 8)) * (Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4)) =
        18 * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by
      calc (18 * Real.exp (z ^ 2 / 8)) * (Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4))
          = 18 * Real.exp (1 / 2) * (Real.exp (z ^ 2 / 8) * Real.exp (-z ^ 2 / 4)) := by ring
        _ = 18 * Real.exp (1 / 2) * Real.exp (z ^ 2 / 8 + -z ^ 2 / 4) := by rw [← Real.exp_add]
        _ = 18 * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by congr 2; ring
    rw [heq] at hmul
    calc 2 * ((z - ξ) ^ 2 / 2 ^ 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(z - ξ) ^ 2 / 2)))
        = (1 / 2) * (√(2 * Real.pi))⁻¹ * ((z - ξ) ^ 2 * Real.exp (-(z - ξ) ^ 2 / 2)) := by ring
      _ ≤ (1 / 2) * (√(2 * Real.pi))⁻¹ * (18 * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  have hterm2 : 2 * (((y - θ) / 2) * gaussianSqrt θ y) ^ 2 ≤
      4 * (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by
    rw [mul_pow, div_pow, hgsq θ]
    change 2 * (z ^ 2 / 2 ^ 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2))) ≤ _
    have hze : z ^ 2 ≤ 8 * Real.exp (z ^ 2 / 8) := by linarith [Real.add_one_le_exp (z ^ 2 / 8)]
    have hexp2 : Real.exp (-z ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg z])
    have hmul := mul_le_mul hze hexp2 (Real.exp_nonneg _) (by positivity)
    have heq : (8 * Real.exp (z ^ 2 / 8)) * (Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4)) =
        8 * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by
      calc (8 * Real.exp (z ^ 2 / 8)) * (Real.exp (1 / 2) * Real.exp (-z ^ 2 / 4))
          = 8 * Real.exp (1 / 2) * (Real.exp (z ^ 2 / 8) * Real.exp (-z ^ 2 / 4)) := by ring
        _ = 8 * Real.exp (1 / 2) * Real.exp (z ^ 2 / 8 + -z ^ 2 / 4) := by rw [← Real.exp_add]
        _ = 8 * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by congr 2; ring
    rw [heq] at hmul
    calc 2 * (z ^ 2 / 2 ^ 2 * ((√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)))
        = (1 / 2) * (√(2 * Real.pi))⁻¹ * (z ^ 2 * Real.exp (-z ^ 2 / 2)) := by ring
      _ ≤ (1 / 2) * (√(2 * Real.pi))⁻¹ * (8 * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  have hrhs : (13 * (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) * √(8 * Real.pi)) *
      gaussianPDFReal θ 4 y =
        13 * (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) * Real.exp (-z ^ 2 / 8) := by
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_ofNat]
    rw [show 2 * Real.pi * (4 : ℝ) = 8 * Real.pi by ring,
      show -(y - θ) ^ 2 / (2 * (4 : ℝ)) = -z ^ 2 / 8 by dsimp [z]; ring,
      mul_assoc _ (√(8 * Real.pi)) _, ← mul_assoc (√(8 * Real.pi)),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
  linarith

/-- `gaussianShiftFamily` is differentiable in quadratic mean everywhere (`IsDiffParamFamily`). -/
theorem isDiffParamFamily_gaussianShiftFamily :
    IsDiffParamFamily gaussianShiftFamily univ := by
  intro θ _
  let s : EuclidVec 1 → ℝ := fun x ↦ x 0 - θ
  have hs_coord : MemLp (fun x : EuclidVec 1 ↦ x 0) 2
      (gaussianShiftFamily θ : Measure (EuclidVec 1)) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (gaussianShiftFamily_mem_probIdCov θ).1.continuousLinearMap_comp (𝕜 := ℝ)
        (EuclideanSpace.proj 0)
  have hs_mem : MemLp s 2 (gaussianShiftFamily θ : Measure (EuclidVec 1)) :=
    hs_coord.sub (memLp_const θ)
  let u : Lp ℝ 2 (gaussianShiftFamily θ : Measure (EuclidVec 1)) := hs_mem.toLp s
  have hvol_ac : volume ≪ (gaussianShiftFamily θ : Measure (EuclidVec 1)) := by
    rw [gaussianShiftFamily_eq_withDensity θ]
    exact withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp ((measurable_gaussianPDFReal θ 1).comp
        euclid1EquivReal.measurable)).aemeasurable
      (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr
        (gaussianPDFReal_pos θ 1 (euclid1EquivReal x) one_ne_zero)).ne')
  have hu_ae : (u : EuclidVec 1 → ℝ) =ᵐ[volume] fun x ↦ euclid1EquivReal x - θ :=
    hvol_ac.ae_eq hs_mem.coeFn_toLp
  have hrn (t : ℝ) : (gaussianShiftFamily t : Measure (EuclidVec 1)).rnDeriv volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (gaussianPDFReal t 1 (euclid1EquivReal x)) := by
    rw [gaussianShiftFamily_eq_withDensity t]
    exact Measure.rnDeriv_withDensity volume (ENNReal.measurable_ofReal.comp
      ((measurable_gaussianPDFReal t 1).comp euclid1EquivReal.measurable))
  refine ⟨u, ?_⟩
  rw [InformationTheory.hasScoreAt_iff_hasDQMScoreAt, MeasureTheory.hasDQMScoreAt_iff]
  refine ⟨by simp, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let F : ℝ → ℝ → ℝ := fun h y ↦
    ((gaussianSqrt (θ + h) y - gaussianSqrt θ y) / h -
      ((y - θ) / 2) * gaussianSqrt θ y) ^ 2
  let bound : ℝ → ℝ := fun y ↦
    (13 * (√(2 * Real.pi))⁻¹ * Real.exp (1 / 2) * √(8 * Real.pi)) * gaussianPDFReal θ 4 y
  have hF_tend : Tendsto (fun h : ℝ ↦ ∫ y : ℝ, F h y) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ ↦ ∫ y : ℝ, F h y) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ _, (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
        (F := F) (f := fun _ ↦ (0 : ℝ)) bound
        (Eventually.of_forall fun h ↦ (by
          dsimp only [F, gaussianSqrt]; fun_prop : Continuous fun y ↦ F h y).aestronglyMeasurable)
        (by
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
            self_mem_nhdsWithin] with h hh_ball hh_ne
          have hh1 : |h| ≤ 1 := (by simpa [Real.dist_eq] using hh_ball : |h| < 1).le
          refine ae_of_all _ fun y ↦ ?_
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact gaussianSqrt_diffQuot_sq_le θ y h (by simpa using hh_ne) hh1)
        ((integrable_gaussianPDFReal θ 4).const_mul _)
        (ae_of_all _ fun y ↦ by
          have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_gaussianSqrt θ y)).congr
            fun h ↦ by rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv]
          have hlim := (hd.sub_const (((y - θ) / 2) * gaussianSqrt θ y)).pow 2
          simpa [F] using hlim)
    simpa [integral_zero] using ht
  refine hF_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hint_eq :
      h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (gaussianShiftFamily θ : Measure (EuclidVec 1))
          (gaussianShiftFamily (θ + h) : Measure (EuclidVec 1)) h u =
        ∫ y : ℝ, F h y := by
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (gaussianShiftFamily_ac_volume θ)
        (gaussianShiftFamily_ac_volume (θ + h)) h u, ← integral_const_mul]
    have hae : (fun x : EuclidVec 1 ↦ h⁻¹ ^ 2 *
          (√(((gaussianShiftFamily (θ + h) : Measure (EuclidVec 1)).rnDeriv volume x).toReal) -
            √(((gaussianShiftFamily θ : Measure (EuclidVec 1)).rnDeriv volume x).toReal) -
            (h / 2) * u x *
              √(((gaussianShiftFamily θ : Measure (EuclidVec 1)).rnDeriv volume x).toReal)) ^ 2) =ᵐ[
          volume] fun x ↦ F h (euclid1EquivReal x) := by
      filter_upwards [hrn θ, hrn (θ + h), hu_ae] with x hθx hhx hux
      rw [hθx, hhx, hux, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), sqrt_gaussianPDFReal_one,
        sqrt_gaussianPDFReal_one]
      dsimp only [F]
      field_simp [hh]
    rw [integral_congr_ae hae, volume_preserving_euclid1EquivReal.integral_comp' (F h)]
  exact hint_eq.symm

/-- `energyDiv 1` is right-differentiable along `gaussianShiftFamily` for `HasRealMoment 1 Q`. -/
theorem isDiffAlongFamilyOn_energyDiv_gaussianShiftFamily :
    IsDiffAlongFamilyOn (energyDiv 1) gaussianShiftFamily univ
      {Q : ProbMeasure 1 | HasRealMoment 1 Q} := by
  refine ⟨isDiffParamFamily_gaussianShiftFamily, fun θ _ Q hQ ↦ ?_⟩
  by_cases hne : gaussianShiftFamily θ = Q
  · subst hne; let c := (√(4 * Real.pi))⁻¹; have hc_pos : 0 < c := by positivity
    let g : ℝ → ℝ := fun s ↦ ∫ w in Icc (-s) s, gaussianPDFReal 0 2 w * (s - |w|)
    let D : ℝ → ℝ := fun s ↦ energyDiv 1 (gaussianShiftFamily (θ + s)) (gaussianShiftFamily θ)
    have hdiv_eq {s : ℝ} (hs : 0 ≤ s) : D s = √(2 * g s) := by
      dsimp only [D]; rw [energyDiv_def, energySq_def, max_eq_left
        (rawEnergyQuadForm_nonneg_of_equalMomentsUpTo (k := 0) (α := 1) (by norm_num)
          (by norm_num) (gaussianShiftFamily_hasRealMoment_one _)
          (gaussianShiftFamily_hasRealMoment_one θ) (equalMomentsUpTo_zero _ _)),
        rawEnergyQuadForm_gaussianShift_eq θ hs]; congr 2
      exact setIntegral_congr_fun measurableSet_Icc fun w hw ↦ by
        rw [max_eq_left (sub_nonneg.mpr (abs_le.mpr hw))]
    have hbd (s : ℝ) (hs : 0 < s) : c * (1 - s ^ 2 / 4) * s ^ 2 ≤ g s ∧ g s ≤ c * s ^ 2 := by
      have hc0 : Continuous (gaussianPDFReal 0 2) := by rw [gaussianPDFReal_def]; fun_prop
      have hi {f : ℝ → ℝ} (hf : Continuous f) :
          IntegrableOn (fun w ↦ f w * (s - |w|)) (Icc (-s) s) :=
        (hf.mul (continuous_const.sub continuous_abs)).continuousOn.integrableOn_Icc
      have hpdf {w} (hw : w ∈ Icc (-s) s) :
          c * (1 - s ^ 2 / 4) ≤ gaussianPDFReal 0 2 w ∧ gaussianPDFReal 0 2 w ≤ c := by
        have hw4 : w ^ 2 / 4 ≤ s ^ 2 / 4 := by nlinarith [hw.1, hw.2]
        rw [gaussianPDFReal_def]; dsimp only
        rw [show √(2 * Real.pi * ((2 : ℝ≥0) : ℝ)) = √(4 * Real.pi) by congr 1; push_cast; ring,
          show -(w - 0) ^ 2 / (2 * ((2 : ℝ≥0) : ℝ)) = -(w ^ 2 / 4) by
          simp only [sub_zero, NNReal.coe_ofNat]; ring]
        refine ⟨mul_le_mul_of_nonneg_left (by linarith [one_sub_le_exp_neg (w ^ 2 / 4)])
          hc_pos.le, mul_le_of_le_one_right hc_pos.le (exp_le_one_iff.mpr
          (neg_nonpos.mpr (by positivity)))⟩
      have hmono {f₁ f₂ : ℝ → ℝ} (h1 : Continuous f₁) (h2 : Continuous f₂)
          (hle : ∀ w ∈ Icc (-s) s, f₁ w ≤ f₂ w) :
          ∫ w in Icc (-s) s, f₁ w * (s - |w|) ≤ ∫ w in Icc (-s) s, f₂ w * (s - |w|) :=
        setIntegral_mono_on (hi h1) (hi h2) measurableSet_Icc fun w hw ↦
          mul_le_mul_of_nonneg_right (hle w hw) (sub_nonneg.mpr (abs_le.mpr hw))
      refine ⟨?_, ?_⟩
      · simpa [integral_const_mul, setIntegral_sub_abs_Icc hs.le] using
          hmono continuous_const hc0 fun _ hw ↦ (hpdf hw).1
      · simpa [integral_const_mul, setIntegral_sub_abs_Icc hs.le] using
          hmono hc0 continuous_const fun _ hw ↦ (hpdf hw).2
    have hs_tend : ∀ᶠ s in 𝓝[>] (0 : ℝ), √(2 * c * (1 - s ^ 2 / 4)) ≤
        (D s - energyDiv 1 (gaussianShiftFamily θ) (gaussianShiftFamily θ)) / s ∧
        (D s - energyDiv 1 (gaussianShiftFamily θ) (gaussianShiftFamily θ)) / s ≤ √(2 * c) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hgnn : 0 ≤ g s := setIntegral_nonneg measurableSet_Icc fun w hw ↦
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sub_nonneg.mpr (abs_le.mpr hw))
      have hsq : √(2 * g s) / s = √((2 * g s) / s ^ 2) := by
        conv_lhs => rhs; rw [← sqrt_sq hs.le]
        exact (sqrt_div (mul_nonneg zero_le_two hgnn) (s ^ 2)).symm
      rw [energyDiv_self, sub_zero, hdiv_eq hs.le, hsq]
      exact ⟨sqrt_le_sqrt ((le_div_iff₀ (sq_pos_of_pos hs)).mpr (by linarith [(hbd s hs).1])),
        sqrt_le_sqrt ((div_le_iff₀ (sq_pos_of_pos hs)).mpr (by linarith [(hbd s hs).2]))⟩
    refine HasDerivWithinAt.differentiableWithinAt (f' := √(2 * c)) ?_
    rw [hasDerivWithinAt_iff_tendsto_slope, show Ici θ \ {θ} = Ioi θ by ext; simp
      [lt_iff_le_and_ne], ← show Filter.map (fun h : ℝ ↦ θ + h) (𝓝[>] 0) = 𝓝[>] θ by simp,
      tendsto_map'_iff]
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' (((Continuous.sqrt (by fun_prop)).tendsto'
      0 √(2 * c) (by norm_num)).mono_left nhdsWithin_le_nhds) tendsto_const_nhds
      (hs_tend.mono fun _ h ↦ h.1) (hs_tend.mono fun _ h ↦ h.2)).congr'
      (.of_forall fun _ ↦ by simp [D, slope_def_field])
  · have hmF' : AEStronglyMeasurable (fun u : EuclidVec 1 ↦ ∫ z : ℝ,
        (if z ∈ Ioi (u 0 - θ) then (1 : ℝ) else -1) ∂(gaussianReal 0 1)) (Q : Measure _) :=
      (Measurable.ite (measurableSet_lt (((PiLp.continuous_apply 2 (fun _ ↦ ℝ)
        0).measurable.comp measurable_fst).sub_const θ) measurable_snd) measurable_const
        measurable_const).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact differentiableWithinAt_energyDiv_of_dominated (k := 0) (α := 1) (μ₀ := probDirac 0)
      (by norm_num) (by norm_num) self_mem_nhdsWithin (convex_Ici θ) self_mem_Ici
      (by rw [energyMomentFiber_of_lt_two zero_le_one one_lt_two]; exact hQ)
      (fun t _ ↦ by rw [energyMomentFiber_of_lt_two zero_le_one one_lt_two]; exact
        gaussianShiftFamily_hasRealMoment_one t) hne (.of_forall fun u t _ ↦
        (energyCrossIntegral_probDirac_gaussianShift_deriv u t).hasDerivWithinAt) hmF'
      (.of_forall fun u t _ ↦ (norm_integral_le_integral_norm _).trans_eq
        ((integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (.of_forall fun _ ↦ by
          split_ifs <;> norm_num)).trans (by simp))) (integrable_const 1)
      ((differentiableWithinAt_const _).congr (fun t _ ↦ energyCrossIntegral_gaussianShift_self
        1 t) (energyCrossIntegral_gaussianShift_self 1 θ))

/-- `fourierDiv 2` is right-differentiable along `gaussianShiftFamily` for `HasRealMoment 1 Q`. -/
theorem differentiableWithinAt_fourierDiv_gaussianShiftFamily (θ : ℝ) {Q : ProbMeasure 1}
    (hQ : HasRealMoment 1 Q) : DifferentiableWithinAt ℝ
      (fun t ↦ fourierDiv ((1 : ℕ) + 1) (gaussianShiftFamily t) Q) (Ici θ) θ :=
  (differentiableWithinAt_fourierDiv_iff_energyDiv_pos (k := 0) (α := 1) (μ₀ := probDirac 0)
    (by norm_num) (by norm_num)
    (by rw [energyMomentFiber_of_lt_two zero_le_one one_lt_two]; exact hQ)
    (fun t _ ↦ by rw [energyMomentFiber_of_lt_two zero_le_one one_lt_two]; exact
      gaussianShiftFamily_hasRealMoment_one t) self_mem_Ici).mpr
    (isDiffAlongFamilyOn_energyDiv_gaussianShiftFamily.2 θ (mem_univ θ) Q hQ)

end Papers.arxiv_2507_11387
