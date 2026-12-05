module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03554.SpiralDistributional

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Forward Vortex-Sheet Jump Extraction from Distributional Divergence and Curl

This module extracts the normal velocity continuity, tangential vortex-sheet jump conditions,
and conformal strip boundary equations for single and concentric multi-branch Prandtl
logarithmic spirals under standard Lean axioms.

## Main declarations

* `hasSpiralNormalContinuity_of_weak_multi`, `hasSpiralTangentialJump_of_weak_multi`: forward
  extraction of normal continuity and branchwise tangential jumps across `multiSpiral a θ`.
* `multi_strip_boundary_eqs_of_weak`: reduction of the weak multi-spiral PDE and velocity
  matching to strip branch holomorphicity, closure-continuity, interior jumps, and outer
  boundary equations.
* `hasSpiralNormalContinuity_of_weak_single`, `hasSpiralTangentialJump_of_weak_single`,
  `single_strip_boundary_eqs_of_weak`: specialized single-spiral extraction.

## Source correspondence

In `Prandtl_conformal_508.tex` (arXiv:2508.03554v1):

* Sections 1, 3.1:
  `hasSpiralNormalContinuity_of_weak_single`, `hasSpiralTangentialJump_of_weak_single`,
  `single_strip_boundary_eqs_of_weak`.
* Sections 6: `hasSpiralNormalContinuity_of_weak_multi`,
  `hasSpiralTangentialJump_of_weak_multi`, `multi_strip_boundary_eqs_of_weak`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex.HadamardThreeLines Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Complex.HadamardThreeLines TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace Papers.arxiv_2508_03554

noncomputable section

private lemma neg_re_add_im_re (x y : ℝ) : (-(x : ℂ) + (y : ℂ) * Complex.I).re = -x := by
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma neg_re_add_im_im (x y : ℝ) : (-(x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- The complement of `multiSpiralComplement a θ` has two-dimensional Lebesgue measure zero. -/
theorem volume_compl_multiSpiralComplement {a : ℝ} {M : ℕ} (θ : Fin M → ℝ) :
    volume (multiSpiralComplement a θ)ᶜ = 0 := by
  have hc : (multiSpiralComplement a θ)ᶜ = multiSpiral a θ ∪ {0} := by
    ext z; simp only [mem_compl_iff, multiSpiralComplement_def, mem_ofPred_eq, mem_union,
      mem_singleton_iff, not_and_or, Classical.not_not, or_comm]
  rw [hc]; exact volume_multiSpiral_union_zero θ

/-- The gradient of a function vanishes outside any closed set containing its support. -/
theorem grad_zero_of_notMem {φ : ℂ → ℝ} {K : Set ℂ} (hK : IsClosed K)
    (hsupp : Function.support φ ⊆ K) {z : ℂ} (hz : z ∉ K) : ∇ φ z = 0 := by
  have hev : φ =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Kᶜ, hK.isOpen_compl.mem_nhds hz,
      fun w hw ↦ Function.notMem_support.mp fun hm ↦ hw (hsupp hm)⟩
  simp [gradient, hev.fderiv_eq]

/-- Pairing the gradient of a scalar test function against a locally integrable field `V` is
integrable on `ℂ`. -/
theorem integrable_grad_inner (φ : 𝓓((⊤ : Opens ℂ), ℝ)) {V : ℂ → ℂ}
    (hV : LocallyIntegrable V volume) :
    Integrable (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, V z⟫_ℝ) volume := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  have hgc : Continuous (∇ (φ : ℂ → ℝ)) :=
    (φ.contDiff.of_le (by simp)).continuous_gradient one_ne_zero
  obtain ⟨C, hC⟩ := hK.bddAbove_image hgc.norm.continuousOn
  have hon : IntegrableOn (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, V z⟫_ℝ) (tsupport (φ : ℂ → ℝ)) volume := by
    refine Integrable.mono' ((hV.integrableOn_isCompact hK).norm.const_mul C)
      ((innerSL ℝ).aestronglyMeasurable_comp₂ hgc.aestronglyMeasurable.restrict
        (hV.integrableOn_isCompact hK).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC ⟨z, hz, rfl⟩) (norm_nonneg _))
  exact hon.integrable_of_forall_notMem_eq_zero fun z hz ↦ by
    simp [grad_zero_of_notMem (isClosed_tsupport _) (subset_tsupport _) hz]

private lemma eq_zero_of_ae_Ioo_of_continuous {y₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ioo (y₀ - δ) (y₀ + δ)))
    (hae : ∀ᵐ y ∂volume, y ∈ Ioo (y₀ - δ) (y₀ + δ) → F y = 0) : F y₀ = 0 := by
  by_contra hne
  rcases Metric.eventually_nhds_iff.mp
      ((hF_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).eventually_ne hne)
    with ⟨r, hr, hball⟩
  set r' := min δ r
  have hJ : 0 < volume (Ioo (y₀ - r') (y₀ + r')) := by
    simp [Real.volume_Ioo]; linarith [lt_min hδ hr]
  refine hJ.ne' (measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae))
  push Not
  exact ⟨⟨by linarith [hy.1, min_le_left δ r], by linarith [hy.2, min_le_left δ r]⟩,
    hball (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1, min_le_right δ r],
      by linarith [hy.2, min_le_right δ r]⟩)⟩

private lemma extract_jump_on_stripLine {a θₘ gₘ ε xₘ : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hε_lt : 2 * ε ≤ spiralStripWidth a) (hxₘ : xₘ = -(a * θₘ / (1 + a ^ 2))) {R : Set ℂ}
    (hR_null : volume Rᶜ = 0) (hdisj_R : Disjoint R (Set.range (spiralCurve a θₘ)))
    {w W_L W_R : ℂ → ℂ} (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hw_loc : LocallyIntegrable w volume)
    (hcurl_loc : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      tsupport (φ : ℂ → ℝ) ⊆ stripToSpiralMap a '' verticalStrip (xₘ - ε) (xₘ + ε) →
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume =
        ∫ z in Set.range (spiralCurve a θₘ),
          (φ : ℂ → ℝ) z * spiralVorticityDensity a gₘ z ∂μH[1])
    (hWL_c : ContinuousOn W_L (verticalClosedStrip (xₘ - ε) xₘ))
    (hWL_eq : EqOn W_L (stripTransformVel a w) (verticalStrip (xₘ - ε) xₘ))
    (hWL_h : DifferentiableOn ℂ (starRingEnd ℂ ∘ W_L) (verticalStrip (xₘ - ε) xₘ))
    (hWR_c : ContinuousOn W_R (verticalClosedStrip xₘ (xₘ + ε)))
    (hWR_eq : EqOn W_R (stripTransformVel a w) (verticalStrip xₘ (xₘ + ε)))
    (hWR_h : DifferentiableOn ℂ (starRingEnd ℂ ∘ W_R) (verticalStrip xₘ (xₘ + ε)))
    (y₀ : ℝ) :
    (W_R ((xₘ : ℂ) + (y₀ : ℂ) * Complex.I)).re = (W_L ((xₘ : ℂ) + (y₀ : ℂ) * Complex.I)).re ∧
      (W_R ((xₘ : ℂ) + (y₀ : ℂ) * Complex.I)).im -
        (W_L ((xₘ : ℂ) + (y₀ : ℂ) * Complex.I)).im =
        2 * a * gₘ * Real.exp (2 * a * (y₀ - θₘ / (1 + a ^ 2))) := by
  classical
  set ζ₀ : ℂ := (xₘ : ℂ) + (y₀ : ℂ) * Complex.I
  have hsqrt_pos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set δ : ℝ := min (ε / 2) (Real.pi / (6 * Real.sqrt (1 + a ^ 2)))
  have hδ : 0 < δ := lt_min (half_pos hε) (div_pos Real.pi_pos (mul_pos (by norm_num) hsqrt_pos))
  have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
  set z₀ := stripToSpiralMap a ζ₀
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 3, 2 * δ / 3, by positivity, by linarith⟩
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall
    (by simp only [mem_closedBall, dist_self]; positivity)
  have hχ_out : ∀ t : ℝ, 2 * δ / 3 ≤ |t| → χ t = 0 := fun t ht ↦
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  let Q := Icc (xₘ - δ) (xₘ + δ) ×ℂ Icc (y₀ - δ) (y₀ + δ)
  let Q_L := Ioo (xₘ - δ) xₘ ×ℂ Ioo (y₀ - δ) (y₀ + δ)
  let Q_R := Ioo xₘ (xₘ + δ) ×ℂ Ioo (y₀ - δ) (y₀ + δ)
  let H_pos : Set ℂ := {z : ℂ | 0 < (z / z₀).re}
  have hH_open : IsOpen H_pos :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const z₀))
  have hQ_props : ∀ ζ ∈ Q, 0 < (stripToSpiralMap a ζ / z₀).re ∧
      localSpiralChart a ζ₀ (stripToSpiralMap a ζ) = ζ := fun ζ hζ ↦ by
    have hdist : dist ζ ζ₀ < Real.pi / (2 * Real.sqrt (1 + a ^ 2)) := by
      rw [dist_eq_norm]
      have hre : |(ζ - ζ₀).re| ≤ δ := by
        simp only [ζ₀, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, abs_le]
        exact ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
      have him : |(ζ - ζ₀).im| ≤ δ := by
        simp only [ζ₀, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, zero_add, abs_le]
        exact ⟨by linarith [hζ.2.1], by linarith [hζ.2.2]⟩
      have hle_r := min_le_right (ε / 2) (Real.pi / (6 * Real.sqrt (1 + a ^ 2)))
      calc ‖ζ - ζ₀‖ ≤ |(ζ - ζ₀).re| + |(ζ - ζ₀).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 * δ := by linarith
        _ < 3 * (Real.pi / (6 * Real.sqrt (1 + a ^ 2))) := by
            dsimp only [δ] at hle_r ⊢; linarith [div_pos Real.pi_pos hsqrt_pos]
        _ = Real.pi / (2 * Real.sqrt (1 + a ^ 2)) := by ring
    refine ⟨?_, localSpiralChart_stripToSpiralMap (hdist.trans (by
      linarith [div_pos Real.pi_pos hsqrt_pos, show Real.pi / (2 * Real.sqrt (1 + a ^ 2)) =
        (Real.pi / Real.sqrt (1 + a ^ 2)) / 2 by ring]))⟩
    have hdiv_z : stripToSpiralMap a ζ / z₀ =
        Complex.exp ((1 - (a : ℂ) * Complex.I) * (ζ - ζ₀)) := by
      dsimp only [z₀]; rw [stripToSpiralMap_def, stripToSpiralMap_def]
      rw [← Complex.exp_sub, ← mul_sub]
    have hnorm : ‖(1 - (a : ℂ) * Complex.I) * (ζ - ζ₀)‖ < Real.pi / 2 := by
      have hn1 : ‖1 - (a : ℂ) * Complex.I‖ = Real.sqrt (1 + a ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
      rw [norm_mul, hn1, ← dist_eq_norm]
      exact (mul_lt_mul_of_pos_left hdist hsqrt_pos).trans_eq (by field_simp [hsqrt_pos.ne'])
    have him_lt := lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm
    rw [hdiv_z, Complex.exp_re]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp him_lt).1, (abs_lt.mp him_lt).2⟩)
  have hinj_strip : InjOn (stripToSpiralMap a) (verticalStrip (xₘ - ε) (xₘ + ε)) :=
    fun ζ₁ h₁ ζ₂ h₂ heq ↦ eq_of_stripToSpiralMap_eq_of_abs_re_sub_lt ha
      (abs_lt.mpr ⟨by linarith [h₁.1, h₂.2, hε_lt], by linarith [h₁.2, h₂.1, hε_lt]⟩) heq
  have hQL_S : Q_L ⊆ verticalStrip (xₘ - ε) xₘ := fun _ hζ ↦ ⟨by linarith [hζ.1.1], hζ.1.2⟩
  have hQR_S : Q_R ⊆ verticalStrip xₘ (xₘ + ε) := fun _ hζ ↦ ⟨hζ.1.1, by linarith [hζ.1.2]⟩
  have hQL_big : Q_L ⊆ verticalStrip (xₘ - ε) (xₘ + ε) :=
    fun _ hζ ↦ ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
  have hQR_big : Q_R ⊆ verticalStrip (xₘ - ε) (xₘ + ε) :=
    fun _ hζ ↦ ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
  have hQm : MeasurableSet Q_L ∧ MeasurableSet Q_R :=
    ⟨(isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet,
      (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet⟩
  have hdisj_LR : Disjoint (stripToSpiralMap a '' Q_L) (stripToSpiralMap a '' Q_R) := by
    rw [Set.disjoint_left]; rintro _ ⟨ζ₁, h₁, rfl⟩ ⟨ζ₂, h₂, heq⟩
    linarith [h₁.1.2, h₂.1.1,
      congrArg Complex.re (hinj_strip (hQL_big h₁) (hQR_big h₂) heq.symm)]
  have hc_L : Continuous (fun y : ℝ ↦ W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)) :=
    hWL_c.comp_continuous (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      fun _ ↦ ⟨by simp [hε.le], by simp⟩
  have hc_R : Continuous (fun y : ℝ ↦ W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)) :=
    hWR_c.comp_continuous (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      fun _ ↦ ⟨by simp, by simp [hε.le]⟩
  have hc_vort : Continuous (fun y : ℝ ↦
      2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2)))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have htest : ∀ (g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo (y₀ - δ) (y₀ + δ) →
      (∫ y : ℝ, g y • ((W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re -
          (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re) ∂volume = 0) ∧
      (∫ y : ℝ, g y • ((W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im -
          (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im -
          2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2)))) ∂volume = 0) := by
    intro g hg_cd hg_cs hg_sub
    let φ_lbl : ℂ → ℝ := fun z ↦
      χ ((localSpiralChart a ζ₀ z).re - xₘ) * g (localSpiralChart a ζ₀ z).im
    let φ_fun : ℂ → ℝ := fun z ↦ if 0 < (z / z₀).re then φ_lbl z else 0
    let R_supp : Set ℂ := Icc (xₘ - 2 * δ / 3) (xₘ + 2 * δ / 3) ×ℂ tsupport g
    let K : Set ℂ := stripToSpiralMap a '' R_supp
    have hK_c : IsCompact K :=
      (isCompact_Icc.reProdIm hg_cs).image (differentiable_stripToSpiralMap a).continuous
    have hsupp_K : Function.support φ_fun ⊆ K := fun z hz ↦ by
      rw [Function.mem_support] at hz
      by_cases hpos : 0 < (z / z₀).re
      · simp only [φ_fun, hpos, ↓reduceIte, φ_lbl, mul_ne_zero_iff] at hz
        have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hpos
        have hlt : |(localSpiralChart a ζ₀ z).re - xₘ| < 2 * δ / 3 := by
          by_contra hge; exact hz.1 (hχ_out _ (not_lt.mp hge))
        exact ⟨localSpiralChart a ζ₀ z,
          ⟨⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩,
            subset_tsupport g hz.2⟩, stripToSpiralMap_localSpiralChart a ζ₀ hz0⟩
      · simp [φ_fun, hpos] at hz
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_fun := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : z ∈ H_pos
      · have hev : φ_fun =ᶠ[𝓝 z] φ_lbl := Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨H_pos, hH_open.mem_nhds hz, fun w hw ↦ by
            have hw' : 0 < (w / z₀).re := hw; simp [φ_fun, hw']⟩
        have hch_cd : ContDiffAt ℝ (⊤ : ℕ∞) (localSpiralChart a ζ₀) z :=
          contDiffAt_const.add (((((Complex.contDiffAt_log (Or.inl hz)).restrict_scalars ℝ).of_le
            le_top).comp z (contDiffAt_id.div_const z₀)).div_const _)
        exact (((χ.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp z
          ((Complex.reCLM.contDiff.of_le le_top).contDiffAt.comp z hch_cd
            |>.sub contDiffAt_const)).mul
          (hg_cd.contDiffAt.comp z
            ((Complex.imCLM.contDiff.of_le le_top).contDiffAt.comp z hch_cd)))
          |>.congr_of_eventuallyEq hev
      · have hzK : z ∈ Kᶜ := fun ⟨ζ, hζ, heq⟩ ↦ hz (heq ▸ (hQ_props ζ
          ⟨⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩, Ioo_subset_Icc_self (hg_sub hζ.2)⟩).1)
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Kᶜ, hK_c.isClosed.isOpen_compl.mem_nhds hzK,
            fun w hw ↦ Function.notMem_support.mp fun hm ↦ hw (hsupp_K hm)⟩)
    let φ : 𝓓((⊤ : Opens ℂ), ℝ) := TestFunction.mk φ_fun hφ_cd
      (HasCompactSupport.of_support_subset_isCompact hK_c hsupp_K) (subset_univ _)
    let Φ : ℂ → ℝ := fun ζ ↦ χ (ζ.re - xₘ) * g ζ.im
    have hΦ_cd : ContDiff ℝ 1 Φ :=
      ((χ.contDiff (n := 1)).comp (Complex.reCLM.contDiff.sub contDiff_const)).mul
        ((hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp Complex.imCLM.contDiff)
    have hφ_comp_Q : EqOn (φ_fun ∘ stripToSpiralMap a) Φ Q := fun ζ hζ ↦ by
      rcases hQ_props ζ hζ with ⟨hpos, hch⟩
      simp [Function.comp_apply, φ_fun, hpos, φ_lbl, hch, Φ]
    have hgrad_Q : ∀ ζ ∈ Ioo (xₘ - δ) (xₘ + δ) ×ℂ Ioo (y₀ - δ) (y₀ + δ),
        ∇ (φ_fun ∘ stripToSpiralMap a) ζ = ∇ Φ ζ := fun ζ hζ ↦ by
      have hev : (φ_fun ∘ stripToSpiralMap a) =ᶠ[𝓝 ζ] Φ := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo (xₘ - δ) (xₘ + δ) ×ℂ Ioo (y₀ - δ) (y₀ + δ),
          (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hζ,
          fun w hw ↦ hφ_comp_Q ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩⟩
      simp only [gradient, hev.fderiv_eq]
    have hlhs : ∀ c : ℂ, ∫ z, ⟪∇ φ_fun z, c * w z⟫_ℝ ∂volume =
        (∫ ζ in Q_L, ⟪∇ Φ ζ, c * W_L ζ⟫_ℝ ∂volume) +
          (∫ ζ in Q_R, ⟪∇ Φ ζ, c * W_R ζ⟫_ℝ ∂volume) := fun c ↦ by
      have hint_V : Integrable (fun z ↦ ⟪∇ φ_fun z, c * w z⟫_ℝ) volume :=
        integrable_grad_inner φ (hw_loc.smul c)
      let U_LR := stripToSpiralMap a '' Q_L ∪ stripToSpiralMap a '' Q_R
      have hQL_im := measurableSet_image_stripToSpiralMap a hQm.1 (hinj_strip.mono hQL_big)
      have hQR_im := measurableSet_image_stripToSpiralMap a hQm.2 (hinj_strip.mono hQR_big)
      have hK_sub : K ⊆ U_LR ∪ Rᶜ := by
        rintro _ ⟨ζ, hζ, rfl⟩
        rcases lt_trichotomy ζ.re xₘ with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨ζ, ⟨⟨by linarith [hζ.1.1], hlt⟩, hg_sub hζ.2⟩, rfl⟩)
        · exact Or.inr fun hR ↦ hdisj_R.le_bot ⟨hR, by
            rw [← stripToSpiralMap_stripLine]
            exact ⟨ζ, by rw [mem_stripLine_iff, ← hxₘ]; exact heq, rfl⟩⟩
        · exact Or.inl (Or.inr ⟨ζ, ⟨⟨hgt, by linarith [hζ.1.2]⟩, hg_sub hζ.2⟩, rfl⟩)
      have hcompl_null : volume {z : ℂ | z ∉ R} = 0 := hR_null
      have hae : (fun z ↦ ⟪∇ φ_fun z, c * w z⟫_ℝ) =ᵐ[volume]
          U_LR.indicator (fun z ↦ ⟪∇ φ_fun z, c * w z⟫_ℝ) := by
        filter_upwards [ae_iff.mpr (by simpa using hcompl_null)] with z hzR
        by_cases hzU : z ∈ U_LR
        · simp [Set.indicator_of_mem hzU]
        · have hgrad0 : ∇ φ_fun z = 0 := grad_zero_of_notMem hK_c.isClosed hsupp_K fun hm ↦
            (hK_sub hm).elim hzU fun hz' ↦ hz' hzR
          rw [Set.indicator_of_notMem hzU, hgrad0, inner_zero_left]
      rw [integral_congr_ae hae, integral_indicator (hQL_im.union hQR_im),
        setIntegral_union hdisj_LR hQR_im hint_V.integrableOn hint_V.integrableOn,
        integral_image_stripToSpiralMap_grad a hQm.1 (hinj_strip.mono hQL_big)
          (hφ_cd.of_le (by simp)) (fun z ↦ c * w z),
        integral_image_stripToSpiralMap_grad a hQm.2 (hinj_strip.mono hQR_big)
          (hφ_cd.of_le (by simp)) (fun z ↦ c * w z)]
      congr 1
      · exact setIntegral_congr_fun hQm.1 fun ζ hζ ↦ by
          rw [hgrad_Q ζ ⟨⟨hζ.1.1, by linarith [hζ.1.2]⟩, hζ.2⟩, mul_assoc]
          rw [← stripTransformVel_def, hWL_eq (hQL_S hζ)]
      · exact setIntegral_congr_fun hQm.2 fun ζ hζ ↦ by
          rw [hgrad_Q ζ ⟨⟨by linarith [hζ.1.1], hζ.1.2⟩, hζ.2⟩, mul_assoc]
          rw [← stripTransformVel_def, hWR_eq (hQR_S hζ)]
    have hΦ_yL : ∀ x : ℝ, Φ ((x : ℂ) + ((y₀ - δ : ℝ) : ℂ) * Complex.I) = 0 := fun x ↦ by
      have hg1 : g (y₀ - δ) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        linarith [(hg_sub hm).1]
      simp [Φ, hg1]
    have hΦ_yR : ∀ x : ℝ, Φ ((x : ℂ) + ((y₀ + δ : ℝ) : ℂ) * Complex.I) = 0 := fun x ↦ by
      have hg2 : g (y₀ + δ) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        linarith [(hg_sub hm).2]
      simp [Φ, hg2]
    have hΦ_xL : ∀ y : ℝ, Φ (((xₘ - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0 := fun y ↦ by
      simp [Φ, show xₘ - δ - xₘ = -δ by ring,
        hχ_out (-δ) (by rw [abs_neg, abs_of_pos hδ]; linarith)]
    have hΦ_xR : ∀ y : ℝ, Φ (((xₘ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 0 := fun y ↦ by
      simp [Φ, hχ_out δ (by rw [abs_of_pos hδ]; linarith)]
    have hΦ_xM : ∀ y : ℝ, Φ ((xₘ : ℂ) + (y : ℂ) * Complex.I) = g y := fun y ↦ by
      simp [Φ, hχ0]
    have hline_φ : ∀ y : ℝ,
        φ_fun (stripToSpiralMap a (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
          g y := fun y ↦ by
      rw [show -((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I =
        (xₘ : ℂ) + (y : ℂ) * Complex.I by rw [hxₘ]; push_cast; ring]
      by_cases hy : y ∈ Ioo (y₀ - δ) (y₀ + δ)
      · have hmemQ : (xₘ : ℂ) + (y : ℂ) * Complex.I ∈ Q :=
          ⟨⟨by simp [hδ.le], by simp [hδ.le]⟩, by simpa using Ioo_subset_Icc_self hy⟩
        simpa [hΦ_xM y] using hφ_comp_Q hmemQ
      · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg_sub hm)]
        by_contra hne
        rcases hsupp_K (Function.mem_support.mpr hne) with ⟨ζ', hζ', heq⟩
        have hlt_re : |((xₘ : ℂ) + (y : ℂ) * Complex.I).re - ζ'.re| < spiralStripWidth a := by
          rw [show ((xₘ : ℂ) + (y : ℂ) * Complex.I).re = xₘ by simp]
          exact abs_lt.mpr ⟨by linarith [hζ'.1.2], by linarith [hζ'.1.1]⟩
        have hζ_eq := eq_of_stripToSpiralMap_eq_of_abs_re_sub_lt ha hlt_re heq.symm
        exact hy ((show y = ζ'.im by simpa using congrArg Complex.im hζ_eq) ▸ hg_sub hζ'.2)
    have hint_g : ∀ F : ℝ → ℝ, Continuous F → Integrable (fun y ↦ g y * F y) volume ∧
        ∫ y in (y₀ - δ)..(y₀ + δ), g y * F y = ∫ y : ℝ, g y * F y ∂volume := fun F hFc ↦ by
      refine ⟨(hg_cd.continuous.mul hFc).integrable_of_hasCompactSupport hg_cs.mul_right, ?_⟩
      rw [intervalIntegral.integral_of_le (by linarith : y₀ - δ ≤ y₀ + δ),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hg_sub hm)]]
    have hrect_L := integral_rect_grad_antiholomorphic (by linarith : xₘ - δ ≤ xₘ)
      (by linarith : y₀ - δ ≤ y₀ + δ) hΦ_cd
      (hWL_c.mono fun ζ hζ ↦ ⟨by linarith [hζ.1.1], hζ.1.2⟩) (hWL_h.mono hQL_S)
    have hrect_R := integral_rect_grad_antiholomorphic (by linarith : xₘ ≤ xₘ + δ)
      (by linarith : y₀ - δ ≤ y₀ + δ) hΦ_cd
      (hWR_c.mono fun ζ hζ ↦ ⟨hζ.1.1, by linarith [hζ.1.2]⟩) (hWR_h.mono hQR_S)
    have hdiv_eq : ∫ z, ⟪∇ φ_fun z, (1 : ℂ) * w z⟫_ℝ ∂volume = 0 := by simpa [φ] using hdiv.2 φ
    rw [hlhs 1] at hdiv_eq
    dsimp only [Q_L, Q_R] at hdiv_eq
    simp_rw [one_mul] at hdiv_eq
    rw [hrect_L.1, hrect_R.1] at hdiv_eq
    simp_rw [hΦ_yL, hΦ_yR, hΦ_xL, hΦ_xR, hΦ_xM, zero_mul, intervalIntegral.integral_zero,
      sub_zero, add_zero, zero_sub] at hdiv_eq
    have hi_L_re := hint_g (fun y ↦ (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re)
      (Complex.continuous_re.comp hc_L)
    have hi_R_re := hint_g (fun y ↦ (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re)
      (Complex.continuous_re.comp hc_R)
    rw [hi_L_re.2, hi_R_re.2] at hdiv_eq
    have hcurl_eq := hcurl_loc φ ((hK_c.isClosed.closure_subset_iff.mpr hsupp_K).trans
      (Set.image_mono fun ζ hζ ↦ ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩))
    rw [show (φ : ℂ → ℝ) = φ_fun from rfl, hlhs Complex.I] at hcurl_eq
    dsimp only [Q_L, Q_R] at hcurl_eq
    rw [hrect_L.2, hrect_R.2, setIntegral_spiralCurve_vorticityDensity ha θₘ gₘ φ_fun] at hcurl_eq
    simp_rw [hΦ_yL, hΦ_yR, hΦ_xL, hΦ_xR, hΦ_xM, hline_φ, zero_mul,
      intervalIntegral.integral_zero, sub_zero, add_zero, zero_sub] at hcurl_eq
    have hi_L_im := hint_g (fun y ↦ (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im)
      (Complex.continuous_im.comp hc_L)
    have hi_R_im := hint_g (fun y ↦ (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im)
      (Complex.continuous_im.comp hc_R)
    have hi_v := hint_g _ hc_vort
    rw [hi_L_im.2, hi_R_im.2] at hcurl_eq
    refine ⟨?_, ?_⟩
    · simp only [smul_eq_mul]
      rw [show (fun y : ℝ ↦ g y * ((W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re -
          (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re)) =
        (fun y : ℝ ↦ g y * (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re -
          g y * (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).re) by ext y; ring,
        integral_sub hi_L_re.1 hi_R_re.1]
      exact hdiv_eq
    · simp only [smul_eq_mul]
      have hRL_sub : Integrable (fun y : ℝ ↦
          g y * (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im -
            g y * (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im) volume :=
        hi_R_im.1.sub hi_L_im.1
      rw [show (fun y : ℝ ↦ g y * ((W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im -
          (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im -
          2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))))) =
        (fun y : ℝ ↦ (g y * (W_R ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im -
          g y * (W_L ((xₘ : ℂ) + (y : ℂ) * Complex.I)).im) -
          g y * (2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))))) by ext y; ring,
        integral_sub hRL_sub hi_v.1, integral_sub hi_R_im.1 hi_L_im.1]
      linarith
  have hzero : ∀ F : ℝ → ℝ, Continuous F →
      (∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        tsupport g ⊆ Ioo (y₀ - δ) (y₀ + δ) → ∫ y : ℝ, g y • F y ∂volume = 0) → F y₀ = 0 :=
    fun F hFc hF0 ↦ eq_zero_of_ae_Ioo_of_continuous hδ hFc.continuousOn
      (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hFc.continuousOn.locallyIntegrableOn measurableSet_Ioo) hF0)
  have h0_re := hzero _ ((Complex.continuous_re.comp hc_L).sub (Complex.continuous_re.comp hc_R))
    fun g h1 h2 h3 ↦ (htest g h1 h2 h3).1
  have h0_im := hzero _ (((Complex.continuous_im.comp hc_R).sub
    (Complex.continuous_im.comp hc_L)).sub hc_vort) fun g h1 h2 h3 ↦ (htest g h1 h2 h3).2
  exact ⟨by dsimp at h0_re; linarith, by dsimp at h0_im; linarith⟩

/-- Predecessor index mod `M` on `Fin M` (wrapping `0` to `M - 1`). -/
def prevFin {M : ℕ} (hM : 0 < M) (m : Fin M) : Fin M :=
  if hm : m.val = 0 then ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  else ⟨m.val - 1, lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm) zero_lt_one) m.isLt⟩

/-- Successor index mod `M` on `Fin M` (wrapping `M - 1` to `0`). -/
def nextFin {M : ℕ} (hM : 0 < M) (m : Fin M) : Fin M :=
  if hm : m.val + 1 < M then ⟨m.val + 1, hm⟩ else ⟨0, hM⟩

/-- Cyclic predecessor permutation equivalence on `Fin M`. -/
def cyclicShiftEquiv {M : ℕ} (hM : 0 < M) : Fin M ≃ Fin M where
  toFun := prevFin hM
  invFun := nextFin hM
  left_inv m := by
    apply Fin.ext; dsimp [prevFin, nextFin]
    by_cases hm0 : m.val = 0
    · simp only [hm0, ↓reduceDIte, Fin.val_mk]
      have hnot : ¬ (M - 1 + 1 < M) := by omega
      simp only [hnot, ↓reduceDIte, Fin.val_mk]
    · simp only [hm0, ↓reduceDIte, Fin.val_mk]
      have hlt : m.val - 1 + 1 < M := by omega
      simp only [hlt, ↓reduceDIte, Fin.val_mk]; omega
  right_inv m := by
    apply Fin.ext; dsimp [prevFin, nextFin]
    by_cases hlt : m.val + 1 < M
    · simp only [hlt, ↓reduceDIte, Fin.val_mk]
      have hne : m.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hne, ↓reduceDIte, Fin.val_mk]; omega
    · simp only [hlt, ↓reduceDIte, Fin.val_mk]; omega

/-- Predecessor of index `0` wraps around to `M - 1`. -/
theorem prevFin_of_val_eq_zero {M : ℕ} (hM : 0 < M) {m : Fin M} (hm : m.val = 0) :
    prevFin hM m = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
  simp only [prevFin, hm, ↓reduceDIte]

/-- Predecessor of a nonzero index decrements by `1`. -/
theorem prevFin_of_val_ne_zero {M : ℕ} (hM : 0 < M) {m : Fin M} (hm : m.val ≠ 0) :
    prevFin hM m =
      ⟨m.val - 1, lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hm) zero_lt_one) m.isLt⟩ := by
  simp only [prevFin, hm, ↓reduceDIte]

/-- Evaluation of `cyclicShiftEquiv` as `prevFin`. -/
@[simp]
theorem cyclicShiftEquiv_apply {M : ℕ} (hM : 0 < M) (m : Fin M) :
    cyclicShiftEquiv hM m = prevFin hM m := rfl

/-- Evaluation of `(cyclicShiftEquiv hM).symm` as `nextFin`. -/
@[simp]
theorem cyclicShiftEquiv_symm_apply {M : ℕ} (hM : 0 < M) (m : Fin M) :
    (cyclicShiftEquiv hM).symm m = nextFin hM m := rfl

private lemma prevFin_leftAxis_eq {a : ℝ} {M : ℕ} (hM : 0 < M) {θ : Fin M → ℝ}
    (hθ₀ : θ ⟨0, hM⟩ = 0) (m : Fin M) :
    stripAxisBound a θ ((prevFin hM m).val + 1) =
      -(a * θ m / (1 + a ^ 2)) + (if m.val = 0 then spiralPeriod a else 0).re := by
  dsimp [prevFin]; split_ifs with hm0
  · change stripAxisBound a θ (M - 1 + 1) = _
    rw [Nat.sub_add_cancel hM, stripAxisBound_of_le a θ le_rfl, show m = ⟨0, hM⟩ from Fin.ext hm0,
      hθ₀, spiralPeriod_re]; ring
  · change stripAxisBound a θ (m.val - 1 + 1) = _
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), stripAxisBound_of_lt a θ m.isLt,
      Complex.zero_re, add_zero]

private lemma multi_strip_branch_jump_of_weak {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ} {W : Fin M → ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hWc : ∀ m : Fin M, ContinuousOn (W m) (closure (multiSubStrip a θ m)))
    (hWeq : ∀ m : Fin M, EqOn (W m) (stripTransformVel a w) (multiSubStrip a θ m))
    (hWholo : ∀ m : Fin M, DifferentiableOn ℂ (starRingEnd ℂ ∘ W m) (multiSubStrip a θ m))
    (hWL : ∀ (m : Fin M) (ζ : ℂ), ζ.re = stripAxisBound a θ m.val →
      W m ζ = spiralLeftLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ))
    (hWR : ∀ (m : Fin M) (ζ : ℂ), ζ.re = stripAxisBound a θ (m.val + 1) →
      W m ζ = spiralRightLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ))
    (m : Fin M) :
    HasSpiralNormalContinuity a (multiSpiralComplement a θ) (Set.range (spiralCurve a (θ m))) w ∧
      HasSpiralTangentialJump a (g m) (multiSpiralComplement a θ)
        (Set.range (spiralCurve a (θ m))) w := by
  have hθ_range : ∀ k : Fin M, 0 ≤ θ k ∧ θ k < 2 * Real.pi := fun k ↦
    ⟨by rw [← hθ₀]; exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val)), hθ_lt k⟩
  have hbij := bijOn_stripToSpiralMap_multiStrip ha hM hθ₀ hθ_range
  have hiUnion := multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt
  have hmaps_sub : ∀ k : Fin M,
      MapsTo (stripToSpiralMap a) (multiSubStrip a θ k) (multiSpiralComplement a θ) := fun k ↦
    hbij.mapsTo.mono (by rw [hiUnion]; exact subset_iUnion _ k) Subset.rfl
  have hxlt_k : ∀ k : Fin M, stripAxisBound a θ (k.val + 1) < stripAxisBound a θ k.val := fun k ↦
    stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.lt_succ_self k.val) k.isLt
  set xₘ : ℝ := stripAxisBound a θ m.val
  have hxₘ_eq : xₘ = -(a * θ m / (1 + a ^ 2)) := stripAxisBound_of_lt a θ m.isLt
  let k := prevFin hM m
  let sh : ℂ := if m.val = 0 then spiralPeriod a else 0
  have hx_k : stripAxisBound a θ (k.val + 1) = xₘ + sh.re := by
    rw [hxₘ_eq]; exact prevFin_leftAxis_eq hM hθ₀ m
  have hf_sh : ∀ z : ℂ, stripToSpiralMap a (z + sh) = stripToSpiralMap a z := fun z ↦ by
    dsimp [sh]; split_ifs; exacts [stripToSpiralMap_add_period a z, by simp]
  have hd_sh : ∀ z : ℂ, deriv (stripToSpiralMap a) (z + sh) = deriv (stripToSpiralMap a) z :=
    fun z ↦ by dsimp [sh]; split_ifs; exacts [deriv_stripToSpiralMap_add_period a z, by simp]
  have hv_sh : ∀ z : ℂ, stripTransformVel a w (z + sh) = stripTransformVel a w z := fun z ↦ by
    dsimp [sh]; split_ifs; exacts [stripTransformVel_add_period a w z, by simp]
  set d_L : ℝ := xₘ - stripAxisBound a θ (m.val + 1)
  set d_R : ℝ := stripAxisBound a θ k.val - stripAxisBound a θ (k.val + 1)
  set ε : ℝ := min (spiralStripWidth a / 2) (min d_L d_R)
  have hε : 0 < ε := lt_min (half_pos (spiralStripWidth_pos ha))
    (lt_min (sub_pos.mpr (hxlt_k m)) (sub_pos.mpr (hxlt_k k)))
  have hε_L : ε ≤ d_L := (min_le_right _ _).trans (min_le_left _ _)
  have hε_R : ε ≤ d_R := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_L : verticalStrip (xₘ - ε) xₘ ⊆ multiSubStrip a θ m := fun z hz ↦ by
    rw [multiSubStrip_def, mem_verticalStrip_iff]
    exact ⟨by dsimp [d_L] at hε_L; linarith [hz.1], hz.2⟩
  have hshift_R : MapsTo (fun z : ℂ ↦ z + sh) (verticalStrip xₘ (xₘ + ε))
      (multiSubStrip a θ k) := fun z hz ↦ by
    rw [multiSubStrip_def, mem_verticalStrip_iff, hx_k, Complex.add_re]
    exact ⟨by linarith [hz.1], by dsimp [d_R] at hε_R; rw [hx_k] at hε_R; linarith [hz.2]⟩
  have hWL_cl : ContinuousOn (W m) (verticalClosedStrip (xₘ - ε) xₘ) := by
    have hc := hWc m; rw [multiSubStrip_def, closure_verticalStrip (hxlt_k m)] at hc
    exact hc.mono fun z hz ↦ ⟨by dsimp [d_L] at hε_L; linarith [hz.1], hz.2⟩
  let W_R : ℂ → ℂ := fun z ↦ W k (z + sh)
  have hWR_cl : ContinuousOn W_R (verticalClosedStrip xₘ (xₘ + ε)) := by
    have hc := hWc k; rw [multiSubStrip_def, closure_verticalStrip (hxlt_k k)] at hc
    refine hc.comp (continuous_id.add continuous_const).continuousOn fun z hz ↦ ?_
    rw [mem_verticalClosedStrip_iff, hx_k, Complex.add_re]
    exact ⟨by linarith [hz.1], by dsimp [d_R] at hε_R; rw [hx_k] at hε_R; linarith [hz.2]⟩
  have hcurl_loc : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      tsupport (φ : ℂ → ℝ) ⊆ stripToSpiralMap a '' verticalStrip (xₘ - ε) (xₘ + ε) →
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume =
        ∫ z in Set.range (spiralCurve a (θ m)),
          (φ : ℂ → ℝ) z * spiralVorticityDensity a (g m) z ∂μH[1] := fun φ hsupp ↦ by
    rw [hcurl.2 φ, Finset.sum_eq_single m]
    · intro j _ hjm
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hzj ↦ ?_
      have hnot : z ∉ tsupport (φ : ℂ → ℝ) := fun hm_supp ↦ by
        rcases hsupp hm_supp with ⟨ζ, hζ, rfl⟩
        rcases lt_trichotomy ζ.re xₘ with hlt | heq | hgt
        · exact (hmaps_sub m (hsub_L ⟨hζ.1, hlt⟩)).2 (mem_multiSpiral_iff.mpr ⟨j, hzj⟩)
        · exact (disjoint_range_spiralCurve ha (hθ_range m) (hθ_range j)
            (fun he ↦ hjm (hmono.injective he.symm))).le_bot ⟨by
              rw [← stripToSpiralMap_stripLine]
              exact ⟨ζ, by rw [mem_stripLine_iff, ← hxₘ_eq]; exact heq, rfl⟩, hzj⟩
        · rw [← hf_sh ζ] at hzj
          exact (hmaps_sub k (hshift_R ⟨hgt, hζ.2⟩)).2 (mem_multiSpiral_iff.mpr ⟨j, hzj⟩)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · exact fun hm_abs ↦ absurd (Finset.mem_univ m) hm_abs
  have hdisj_R : Disjoint (multiSpiralComplement a θ) (Set.range (spiralCurve a (θ m))) :=
    Set.disjoint_left.mpr fun _ hz hsp ↦ hz.2 (mem_multiSpiral_iff.mpr ⟨m, hsp⟩)
  have hpt : ∀ z ∈ Set.range (spiralCurve a (θ m)),
      ⟪spiralRightLim a (multiSpiralComplement a θ) w z -
          spiralLeftLim a (multiSpiralComplement a θ) w z, spiralUnitNormal a z⟫_ℝ = 0 ∧
      ⟪spiralRightLim a (multiSpiralComplement a θ) w z -
          spiralLeftLim a (multiSpiralComplement a θ) w z, spiralUnitTangent a z⟫_ℝ =
        spiralVorticityDensity a (g m) z := fun z hz ↦ by
    rw [← stripToSpiralMap_stripLine] at hz; rcases hz with ⟨ζ, hζ, rfl⟩
    rw [mem_stripLine_iff] at hζ
    have hζ_m : (xₘ : ℂ) + (ζ.im : ℂ) * Complex.I = ζ :=
      Complex.ext (by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, hxₘ_eq, hζ]; ring) (by simp)
    have hζ_pt : ζ = -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (ζ.im : ℂ) * Complex.I :=
      Complex.ext (by rw [hζ, neg_re_add_im_re]) (by rw [neg_re_add_im_im])
    have hj := extract_jump_on_stripLine ha hε
      (by dsimp only [ε]; linarith [min_le_left (spiralStripWidth a / 2) (min d_L d_R)]) hxₘ_eq
      (volume_compl_multiSpiralComplement θ) hdisj_R hdiv hcurl.1 hcurl_loc hWL_cl
      ((hWeq m).mono hsub_L) ((hWholo m).mono hsub_L) hWR_cl
      (fun u hu ↦ by dsimp [W_R]; rw [hWeq k (hshift_R hu), hv_sh])
      ((hWholo k).comp (differentiable_id.add (differentiable_const _)).differentiableOn
        hshift_R) ζ.im
    rw [hζ_m] at hj
    have hre_m : ζ.re = xₘ := hxₘ_eq ▸ hζ
    have hWR_val : W_R ζ = spiralRightLim a (multiSpiralComplement a θ) w
        (stripToSpiralMap a ζ) * starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) := by
      dsimp [W_R]
      rw [hWR k _ (by rw [hx_k, Complex.add_re, hre_m]), hf_sh, hd_sh]
    rw [hWL m ζ hre_m, hWR_val, hζ_pt] at hj
    have hj1 := hj.1; have hj2 := hj.2
    rw [(multi_strip_trace_projections ζ.im).1, (multi_strip_trace_projections ζ.im).1] at hj1
    rw [(multi_strip_trace_projections ζ.im).2, (multi_strip_trace_projections ζ.im).2] at hj2
    have hsqrt : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hpos : Real.exp (-(a * θ m / (1 + a ^ 2)) + a * ζ.im) * Real.sqrt (1 + a ^ 2) ≠ 0 :=
      mul_ne_zero (Real.exp_pos _).ne' hsqrt
    rw [hζ_pt]; refine ⟨?_, ?_⟩
    · rw [inner_sub_left, mul_left_cancel₀ hpos hj1, sub_self]
    · rw [spiralVorticityDensity_def, norm_stripToSpiralMap, neg_re_add_im_re, neg_re_add_im_im,
        inner_sub_left]
      apply mul_left_cancel₀ hpos
      rw [mul_sub, hj2, neg_re_add_im_im,
        show Real.exp (2 * a * (ζ.im - θ m / (1 + a ^ 2))) =
        Real.exp (-(a * θ m / (1 + a ^ 2)) + a * ζ.im) *
          Real.exp (-(a * θ m / (1 + a ^ 2)) + a * ζ.im) by rw [← Real.exp_add]; congr 1; ring]
      field_simp [hsqrt]
  exact ⟨fun z hz ↦ (hpt z hz).1, fun z hz ↦ (hpt z hz).2⟩

private lemma differentiableOn_subStrip_of_weak {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ} {W : Fin M → ℂ → ℂ}
    (hw_cont : ContinuousOn w (multiSpiralComplement a θ))
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hWeq : ∀ m : Fin M, EqOn (W m) (stripTransformVel a w) (multiSubStrip a θ m))
    (m : Fin M) : DifferentiableOn ℂ (starRingEnd ℂ ∘ W m) (multiSubStrip a θ m) := by
  have hθ_range : ∀ k : Fin M, 0 ≤ θ k ∧ θ k < 2 * Real.pi := fun k ↦
    ⟨by rw [← hθ₀]; exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val)), hθ_lt k⟩
  have hsub : multiSubStrip a θ m ⊆ multiStrip a θ := by
    rw [multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt]; exact subset_iUnion _ m
  exact ((differentiableOn_conj_of_weakDivCurl_multi ha hM hθ₀ hθ_range hw_cont hdiv
    hcurl).2.mono hsub).congr fun ζ hζ ↦ by simp [Function.comp_apply, hWeq m hζ]

/-- Forward extraction of normal velocity continuity across `multiSpiral a θ` from weak
divergence-free, weak curl, and intrinsic one-sided spiral limits. -/
theorem hasSpiralNormalContinuity_of_weak_multi {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w) :
    HasSpiralNormalContinuity a (multiSpiralComplement a θ) (multiSpiral a θ) w := by
  obtain ⟨W, hWc, hWeq, hWL, hWR⟩ :=
    (hasSpiralOneSidedLimits_multi_iff ha hM hθ₀ hmono hθ_lt w).mp hlim
  have hWholo := differentiableOn_subStrip_of_weak ha hM hθ₀ hmono hθ_lt hlim.1 hdiv hcurl hWeq
  intro z hz; rcases mem_multiSpiral_iff.mp hz with ⟨m, hm⟩
  exact (multi_strip_branch_jump_of_weak ha hM hθ₀ hmono hθ_lt hdiv hcurl hWc hWeq hWholo
    hWL hWR m).1 z hm

/-- Forward extraction of branchwise vortex-sheet tangential jumps across each spiral arm from
weak divergence-free, weak curl, and one-sided limits. -/
theorem hasSpiralTangentialJump_of_weak_multi {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w) :
    ∀ m : Fin M, HasSpiralTangentialJump a (g m) (multiSpiralComplement a θ)
      (Set.range (spiralCurve a (θ m))) w := by
  obtain ⟨W, hWc, hWeq, hWL, hWR⟩ :=
    (hasSpiralOneSidedLimits_multi_iff ha hM hθ₀ hmono hθ_lt w).mp hlim
  have hWholo := differentiableOn_subStrip_of_weak ha hM hθ₀ hmono hθ_lt hlim.1 hdiv hcurl hWeq
  exact fun m ↦ (multi_strip_branch_jump_of_weak ha hM hθ₀ hmono hθ_lt hdiv hcurl hWc hWeq hWholo
    hWL hWR m).2

/-- Complete forward reduction of the multi-spiral distributional PDE + velocity matching to
sub-strip closure-continuity, holomorphicity, interior jumps, and outer boundary equations. -/
theorem multi_strip_boundary_eqs_of_weak {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hvel : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w) :
    ∃ W : Fin M → ℂ → ℂ,
      (∀ m : Fin M, ContinuousOn (W m) (closure (multiSubStrip a θ m))) ∧
      (∀ m : Fin M, EqOn (W m) (stripTransformVel a w) (multiSubStrip a θ m)) ∧
      (∀ m : Fin M, DifferentiableOn ℂ (starRingEnd ℂ ∘ W m) (multiSubStrip a θ m)) ∧
      (∀ (m : Fin M) (hm : 0 < m.val) (y : ℝ),
        let mPrev : Fin M := ⟨m.val - 1, lt_trans (Nat.sub_lt hm zero_lt_one) m.isLt⟩
        let ζ : ℂ := -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
        (W mPrev ζ).re = μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) ∧
          (W m ζ).re = μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) ∧
          (W mPrev ζ).im - (W m ζ).im =
            2 * a * g m * Real.exp (2 * a * (y - θ m / (1 + a ^ 2)))) ∧
      (∀ y : ℝ,
        let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
        (W ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
          (W mLast (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
            μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) ∧
          (W mLast (-(spiralStripWidth a : ℂ) +
              ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
            (W ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im =
            2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y)) := by
  obtain ⟨W, hWc, hWeq, hWL, hWR⟩ :=
    (hasSpiralOneSidedLimits_multi_iff ha hM hθ₀ hmono hθ_lt w).mp hlim
  have hWholo := differentiableOn_subStrip_of_weak ha hM hθ₀ hmono hθ_lt hlim.1 hdiv hcurl hWeq
  have htan := hasSpiralTangentialJump_of_weak_multi ha hM hθ₀ hmono hθ_lt hdiv hcurl hlim
  obtain ⟨hint, hout⟩ := multi_strip_boundary_eqs_of_jump_matching hM hθ₀ htan hvel hWL hWR
  exact ⟨W, hWc, hWeq, hWholo, hint, hout⟩

/-- Forward extraction of normal velocity continuity across `singleSpiral a` from weak
divergence-free, weak curl, and intrinsic one-sided spiral limits. -/
theorem hasSpiralNormalContinuity_of_weak_single {a g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w) :
    HasSpiralNormalContinuity a (singleSpiralComplement a) (singleSpiral a) w := by
  simpa using hasSpiralNormalContinuity_of_weak_multi ha Nat.zero_lt_one
    (θ := fun _ : Fin 1 ↦ (0 : ℝ)) (g := fun _ : Fin 1 ↦ g) rfl
    (Subsingleton.strictMono _) (fun _ ↦ Real.two_pi_pos) hdiv
    ((isWeakSingleSpiralCurl_iff_multi a g w).mp hcurl) (by simpa using hlim)

/-- Forward extraction of the vortex-sheet tangential jump across `singleSpiral a` from weak
divergence-free, weak curl, and intrinsic one-sided spiral limits. -/
theorem hasSpiralTangentialJump_of_weak_single {a g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w) :
    HasSpiralTangentialJump a g (singleSpiralComplement a) (singleSpiral a) w := by
  simpa [spiralCurve_zero, singleSpiral_def] using
    hasSpiralTangentialJump_of_weak_multi ha Nat.zero_lt_one
      (θ := fun _ : Fin 1 ↦ (0 : ℝ)) (g := fun _ : Fin 1 ↦ g) rfl
      (Subsingleton.strictMono _) (fun _ ↦ Real.two_pi_pos) hdiv
      ((isWeakSingleSpiralCurl_iff_multi a g w).mp hcurl) (by simpa using hlim) 0

/-- Complete forward reduction of the single-spiral distributional PDE + velocity matching to
closure-continuity, holomorphicity, and boundary equations on `singleStrip a`. -/
theorem single_strip_boundary_eqs_of_weak {a μ g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w)
    (hvel : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w) :
    ∃ W : ℂ → ℂ, ContinuousOn W (closure (singleStrip a)) ∧
      EqOn W (stripTransformVel a w) (singleStrip a) ∧
      DifferentiableOn ℂ (starRingEnd ℂ ∘ W) (singleStrip a) ∧
      ∀ y : ℝ,
        (W ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
        (W (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
          μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) ∧
        (W (-(spiralStripWidth a : ℂ) +
            ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
          (W ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y) := by
  obtain ⟨W, hWc, hWeq, hWtr⟩ := (hasSpiralOneSidedLimits_single_iff ha w).mp hlim
  have hWholo : DifferentiableOn ℂ (starRingEnd ℂ ∘ W) (singleStrip a) :=
    (differentiableOn_conj_of_weakDivCurl_single ha hlim.1 hdiv hcurl).2.congr
      fun ζ hζ ↦ by simp [Function.comp_apply, hWeq hζ]
  have htan := hasSpiralTangentialJump_of_weak_single ha hdiv hcurl hlim
  exact ⟨W, hWc, hWeq, hWholo, single_strip_boundary_eqs_of_jump_matching htan hvel hWtr⟩

end

end Papers.arxiv_2508_03554
