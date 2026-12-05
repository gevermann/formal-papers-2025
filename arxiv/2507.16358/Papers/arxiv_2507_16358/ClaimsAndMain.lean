module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Christodoulou, "A note on the
   boundary dynamics of holomorphic iterated function systems", arXiv:2507.16358,
   https://arxiv.org/abs/2507.16358, DOI: https://doi.org/10.1017/s0305004126102084. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.NevanlinnaComposition
public import Papers.arxiv_2507_16358.Normalization

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Quantitative Composition Operator Bounds and Main Boundary Convergence Theorem

Formalizes the remainder of Section 3 and the main theorem of Argyrios Christodoulou,
*"A note on the boundary dynamics of holomorphic iterated function systems"*
(`Comp_corrected.tex`, lines 104–106 and 282–429):

* `Papers.arxiv_2507_16358.claim1_nevanlinna_bound` (`Claim \ref{claim1}`): boundary-annulus
  decay $N_{\widetilde{\phi}_k}(w) \le \delta \log(1/|w|)$ for $r_1 \le |w| < 1$.
* `Papers.arxiv_2507_16358.shapiro_measure_lemma` (`Lemma \ref{shlemma}`): Shapiro's measure
  lemma for finite Borel measures on $[0, 1)$ with $1$ in their closed support.
* `Papers.arxiv_2507_16358.hardyZeroSubmodule`,
  `Papers.arxiv_2507_16358.restrictCompOpZero`, and
  `Papers.arxiv_2507_16358.claim2_compOp_norm_bound` (`Claim \ref{claim2}`): uniform strict
  contraction $\|C_{\widetilde{\phi}_k}|_{H_0^2}\| \le \nu < 1$ on $H_0^2$.
* `Papers.arxiv_2507_16358.mainprop` (`Theorem \ref{mainprop}`): almost-everywhere radial
  boundary convergence $F_n(\zeta) \to z_0$ on $\mathbb{T}$ for any left iterated function system
  converging locally uniformly to $z_0 \in \mathbb{D}$ with a non-inner subsequence on sets of
  positive $\limsup$ measure.
* `Papers.arxiv_2507_16358.mainprop_nonvacuity_witness`: explicit non-degenerate witness with
  $z_0 = 1 / 2 \neq 0$ verifying joint satisfiability of all hypotheses of `mainprop`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2507_16358

/-! ### 1. Claim 1: Uniform Annular Bound on the Nevanlinna Counting Function -/

private lemma one_sub_le_log_inv {x : ℝ} (hx0 : 0 < x) : 1 - x ≤ Real.log (1 / x) := by
  have h := Real.log_le_sub_one_of_pos hx0
  rw [one_div, Real.log_inv]
  linarith

private lemma log_inv_le_two_mul_one_sub {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 / x) ≤ 2 * (1 - x) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0)
  have h2 : 1 / x - 1 ≤ 2 * (1 - x) := by
    rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
    have hquad : 0 ≤ (1 - x) * (2 * x - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

private lemma mobius_annulus_log_bound {w u : ℂ}
    (hw1 : ‖w‖ < 1) (hw_lo : 5 / 6 ≤ ‖w‖) (hu : ‖u‖ ≤ 4 / 5) :
    Real.log ‖(w - u) / (1 - starRingEnd ℂ w * u)‖ ≤ -(1 / 18 : ℝ) * Real.log (1 / ‖w‖) := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hu1 : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  have hwu_ne : w ≠ u := fun heq ↦ by rw [heq] at hw_lo; linarith
  have hden_ne : 1 - starRingEnd ℂ w * u ≠ 0 := by
    simpa [Complex.star_def] using Complex.one_sub_star_mul_ne_zero hw1 hu1.le
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w * u‖ := norm_pos_iff.mpr hden_ne
  let q : ℝ := ‖(w - u) / (1 - starRingEnd ℂ w * u)‖
  have hq_pos : 0 < q := norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hwu_ne) hden_ne)
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
  have hsq_id : ‖1 - starRingEnd ℂ w * u‖ ^ 2 - ‖w - u‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
    simpa [Complex.star_def] using norm_sq_one_sub_star_mul_sub_norm_sq_sub w u
  have hden_le : ‖1 - starRingEnd ℂ w * u‖ ≤ 9 / 5 := by
    calc ‖1 - starRingEnd ℂ w * u‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w * u‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ * ‖u‖ := by simp
      _ ≤ 9 / 5 := by nlinarith [norm_nonneg u]
  have hu_sq : (9 / 25 : ℝ) ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hw_sq_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith
  have h1_sub_q2 : (1 / 9 : ℝ) * (1 - ‖w‖ ^ 2) ≤ 1 - q ^ 2 := by
    have hq_def : q ^ 2 = ‖w - u‖ ^ 2 / ‖1 - starRingEnd ℂ w * u‖ ^ 2 := by
      dsimp only [q]; rw [norm_div, div_pow]
    rw [hq_def, one_sub_div (sq_pos_of_pos hden_pos).ne', hsq_id,
      le_div_iff₀ (sq_pos_of_pos hden_pos)]
    have hden_sq_le : ‖1 - starRingEnd ℂ w * u‖ ^ 2 ≤ 81 / 25 := by nlinarith
    nlinarith
  have hw2_ge : (1 / 2 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
  have hw2_le : ‖w‖ ^ 2 ≤ 1 := by nlinarith
  have hlog_w2 : Real.log (1 / ‖w‖ ^ 2) = 2 * Real.log (1 / ‖w‖) := by
    rw [one_div, Real.log_inv, Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  have hlog_q2 : Real.log (1 / q ^ 2) = -2 * Real.log q := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  have hstep1 : 1 - q ^ 2 ≤ Real.log (1 / q ^ 2) := one_sub_le_log_inv hq2_pos
  have hstep2 : Real.log (1 / ‖w‖ ^ 2) ≤ 2 * (1 - ‖w‖ ^ 2) :=
    log_inv_le_two_mul_one_sub hw2_ge hw2_le
  linarith

/-- **Claim 1**: for any normalized left iterated function system
`N : NormalizedIFS f c` with `0 < c`, there exist radii `r₁ ∈ (0, 1)` and `δ ∈ (0, 1)` such that
for all `k : ℕ` and all `w ∈ Metric.ball (0 : ℂ) 1` with `r₁ ≤ ‖w‖`,
`(nevanlinnaCountingFunction (N.φTilde k) w).toReal ≤ δ * Real.log (1 / ‖w‖)`. -/
theorem claim1_nevanlinna_bound {f : ℕ → ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (N : NormalizedIFS f c) :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ, ∀ w ∈ ball (0 : ℂ) 1, r₁ ≤ ‖w‖ →
        (nevanlinnaCountingFunction (N.φTilde k) w).toReal ≤ δ * Real.log (1 / ‖w‖) := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let r₁ : ℝ := 5 / 6
  let δ : ℝ := max (1 / 2) (1 - c / 96)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ_lt1 : δ < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r₁, ⟨by norm_num, by norm_num⟩, δ, ⟨hδ_pos, hδ_lt1⟩, fun k w hw hw_lo ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw_ne0 : w ≠ N.φTilde k 0 := by
    rw [N.φTilde_apply_zero k]
    intro heq
    rw [heq, norm_zero] at hw_lo
    norm_num [r₁] at hw_lo
  have hfatou := nevanlinnaCountingFunction_toReal_le_integral_add_log
    (N.φTilde_diff k) (N.φTilde_maps k) hw hw_ne0
  rw [N.φTilde_apply_zero k, sub_zero, mul_zero, sub_zero, norm_div, norm_one] at hfatou
  let g : ℂ → ℝ := fun ζ ↦ Real.log (1 / ‖(w - innerRadialMap (N.φTilde k) ζ) /
    (1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ)‖)
  have hint_neg : Integrable g unitCircleMeasure := by
    have hi := integrable_log_mobius_innerRadialMap (N.φTilde_diff k) (N.φTilde_maps k) hw hw_ne0
    refine hi.neg.congr (Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [g, Pi.neg_apply]
    rw [one_div, Real.log_inv]
  have hg_nonneg : ∀ ζ ∈ unitCircleSet, 0 ≤ g ζ := fun ζ _ ↦ by
    have hu_le1 : ‖innerRadialMap (N.φTilde k) ζ‖ ≤ 1 :=
      norm_innerRadialMap_le zero_le_one
        (fun z hz ↦ (mem_ball_zero_iff.mp (N.φTilde_maps k hz)).le) ζ
    have hden_ne : 1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ ≠ 0 := by
      simpa [Complex.star_def] using Complex.one_sub_star_mul_ne_zero hw1 hu_le1
    have hden_pos : 0 < ‖1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ‖ :=
      norm_pos_iff.mpr hden_ne
    have hq_le1 : ‖(w - innerRadialMap (N.φTilde k) ζ) /
        (1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ)‖ ≤ 1 := by
      rw [norm_div, div_le_one hden_pos]
      have hsq := norm_sq_one_sub_star_mul_sub_norm_sq_sub w (innerRadialMap (N.φTilde k) ζ)
      simp only [Complex.star_def] at hsq
      have hrhs : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖innerRadialMap (N.φTilde k) ζ‖ ^ 2) :=
        mul_nonneg (by nlinarith [norm_nonneg w])
          (by nlinarith [norm_nonneg (innerRadialMap (N.φTilde k) ζ)])
      exact le_of_sq_le_sq (by linarith) hden_pos.le
    by_cases hnum0 : w - innerRadialMap (N.φTilde k) ζ = 0
    · simp [g, hnum0]
    · have hq_pos : 0 < ‖(w - innerRadialMap (N.φTilde k) ζ) /
          (1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ)‖ :=
        norm_pos_iff.mpr (div_ne_zero hnum0 hden_ne)
      exact Real.log_nonneg ((one_le_div hq_pos).mpr hq_le1)
  have hg_set_le : ∫ ζ in N.F k, g ζ ∂unitCircleMeasure ≤ ∫ ζ, g ζ ∂unitCircleMeasure :=
    setIntegral_le_integral hint_neg (ae_mem_unitCircleSet.mono hg_nonneg)
  let α : ℝ := (1 / 18 : ℝ) * Real.log (1 / ‖w‖)
  have hw_pos : 0 < ‖w‖ := by
    dsimp only [r₁] at hw_lo
    linarith
  have hlogw_nn : 0 ≤ Real.log (1 / ‖w‖) :=
    Real.log_nonneg ((one_le_div hw_pos).mpr hw1.le)
  have hα_nn : 0 ≤ α := mul_nonneg (by norm_num) hlogw_nn
  have hg_lo : ∫ ζ in N.F k, α ∂unitCircleMeasure ≤ ∫ ζ in N.F k, g ζ ∂unitCircleMeasure := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint_neg.integrableOn
      (N.F_meas k) fun ζ hζ ↦ ?_
    have hb := mobius_annulus_log_bound hw1 hw_lo (N.φTilde_radial_le k ζ hζ)
    simp only [g, α, one_div, Real.log_inv] at hb ⊢
    linarith
  have hconst_int : (3 * c / 16 : ℝ) * α ≤ ∫ ζ in N.F k, α ∂unitCircleMeasure := by
    rw [setIntegral_const, smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hα_nn
    have hm_le := ENNReal.toReal_mono (measure_ne_top _ _) (N.F_measure_ge k)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hm_le
  have hint_orig : ∫ ζ, Real.log ‖(w - innerRadialMap (N.φTilde k) ζ) /
      (1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ)‖ ∂unitCircleMeasure =
      - ∫ ζ, g ζ ∂unitCircleMeasure := by
    have hfun : (fun ζ ↦ Real.log ‖(w - innerRadialMap (N.φTilde k) ζ) /
        (1 - starRingEnd ℂ w * innerRadialMap (N.φTilde k) ζ)‖) = fun ζ ↦ -g ζ := by
      ext ζ; dsimp only [g]; rw [one_div, Real.log_inv, neg_neg]
    rw [hfun, integral_neg]
  rw [hint_orig] at hfatou
  have h1_sub : (1 - c / 96) * Real.log (1 / ‖w‖) ≤ δ * Real.log (1 / ‖w‖) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hlogw_nn
  dsimp only [α] at hconst_int
  linarith

/-! ### 2. Shapiro's Measure Lemma and Claim 2: Contraction on $H_0^2$ -/

/-- **Shapiro's measure lemma (`Lemma \ref{shlemma}`)**: for every finite Borel measure `μ` on `ℝ`
supported on `[0, 1)` with `1 ∈ μ.support` and every `r ∈ (0, 1)`, there exists `γ ∈ (0, 1)`
such that `∫ t in Ico 0 r, g t ∂μ ≤ γ * ∫ t in Ico 0 1, g t ∂μ` for all nonnegative integrable
`g : ℝ → ℝ` monotone on `[0, 1)`. -/
theorem shapiro_measure_lemma {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp_zero : μ (Set.Ico 0 1)ᶜ = 0) (h1 : (1 : ℝ) ∈ μ.support)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ g : ℝ → ℝ, (∀ x ∈ Set.Ico 0 1, 0 ≤ g x) →
      MonotoneOn g (Set.Ico 0 1) → IntegrableOn g (Set.Ico 0 1) μ →
      ∫ x in Set.Ico 0 r, g x ∂μ ≤ γ * ∫ x in Set.Ico 0 1, g x ∂μ :=
  MeasureTheory.shapiro_measure_lemma hsupp_zero h1 hr0 hr1

private lemma aestronglyMeasurable_of_monotoneOn_Ico {f : ℝ → ℝ} {R : ℝ}
    (hmono : MonotoneOn f (Set.Ico (0 : ℝ) R)) (μ : Measure ℝ) :
    AEStronglyMeasurable f (μ.restrict (Set.Ico (0 : ℝ) R)) := by
  have hg_mono : Monotone (f ∘ (Subtype.val : Set.Ico (0 : ℝ) R → ℝ)) :=
    fun a b hab ↦ hmono a.2 b.2 hab
  have hf'_meas : Measurable
      (Function.extend (Subtype.val : Set.Ico (0 : ℝ) R → ℝ) (f ∘ Subtype.val) (0 : ℝ → ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).measurable_extend
      hg_mono.measurable measurable_zero
  refine hf'_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact Subtype.val_injective.extend_apply (f ∘ Subtype.val) (0 : ℝ → ℝ) ⟨x, hx⟩

private lemma lintegral_ball_eq_lintegral_radialMean {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {R : ℝ} (hR1 : R ≤ 1) :
    ∫⁻ w in ball (0 : ℂ) R, ‖h w‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖w‖)) ∂diskAreaMeasure =
      ∫⁻ r in Set.Ico (0 : ℝ) R,
        ENNReal.ofReal (DiskHardySpace.radialMean 2 h r) ∂littlewoodPaleyRadialMeasure := by
  let : DecidablePred (· ∈ ball (0 : ℂ) 1) := Classical.decPred _
  let h₁ : ℂ → ℂ := (ball (0 : ℂ) 1).piecewise h 0
  have hmeas_h₁ : Measurable h₁ :=
    hh.continuousOn.measurable_piecewise continuousOn_const isOpen_ball.measurableSet
  have hmeas_F : Measurable (fun w : ℂ ↦ ‖h₁ w‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖w‖))) := by
    refine (hmeas_h₁.eNorm.pow_const 2).mul ?_
    fun_prop
  have hball_sub : ball (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := ball_subset_ball hR1
  have hcongr_ball : Set.EqOn
      (fun w : ℂ ↦ ‖h w‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖w‖)))
      (fun w : ℂ ↦ ‖h₁ w‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖w‖))) (ball (0 : ℂ) R) := by
    intro w hw
    dsimp only [h₁]
    rw [Set.piecewise_eq_of_mem _ _ _ (hball_sub hw)]
  rw [setLIntegral_congr_fun measurableSet_ball hcongr_ball]
  rw [diskAreaMeasure_def, Measure.restrict_smul, lintegral_smul_measure,
    Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hball_sub]
  let F : ℂ → ℝ≥0∞ := fun w ↦ (ball (0 : ℂ) R).indicator
    (fun z ↦ ‖h₁ z‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖z‖))) w
  have hF_meas : Measurable F := hmeas_F.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm F]
  have hprod : ∫⁻ p : ℝ × ℝ in polarCoord.target,
      ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p) =
      ∫⁻ r in Set.Ioo (0 : ℝ) R,
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r *
          ENNReal.ofReal (Real.log (1 / r)) *
          ENNReal.ofReal (DiskHardySpace.radialMean 2 h r) := by
    let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)
    have hpc_meas : Measurable (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦
          (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)) := by fun_prop
      simpa only [Complex.polarCoord_symm_apply] using h1
    have hG_meas : Measurable G :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF_meas.comp hpc_meas)
    change ∫⁻ p : ℝ × ℝ in polarCoord.target, G p = _
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod G hG_meas.aemeasurable]
    have hsplit : ∀ r : ℝ, ∫⁻ θ in Set.Ioo (-π) π,
        ENNReal.ofReal r * F (Complex.polarCoord.symm (r, θ)) =
        (Set.Ioo (0 : ℝ) R).indicator (fun r ↦
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r *
            ENNReal.ofReal (Real.log (1 / r)) *
            ENNReal.ofReal (DiskHardySpace.radialMean 2 h r)) r := by
      intro r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) R
      · rw [indicator_of_mem hr]
        have hcongr : ∫⁻ θ in Set.Ioo (-π) π,
            ENNReal.ofReal r * F (Complex.polarCoord.symm (r, θ)) =
            ENNReal.ofReal r * ENNReal.ofReal (Real.log (1 / r)) *
              ∫⁻ θ in Set.Ioo (-π) π, ‖h (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 := by
          rw [← lintegral_const_mul' _ _
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          have hnorm_p : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          have hmem_p : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm_p]; exact hr.2
          have hh1_p : h₁ (Complex.polarCoord.symm (r, θ)) = h (Complex.polarCoord.symm (r, θ)) :=
            Set.piecewise_eq_of_mem _ _ _ (hball_sub hmem_p)
          dsimp only [F]
          rw [indicator_of_mem hmem_p, hh1_p, hnorm_p]
          ring
        rw [hcongr]
        have hθ_int : ∫⁻ θ in Set.Ioo (-π) π, ‖h (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 =
            ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (DiskHardySpace.radialMean 2 h r) := by
          rw [DiskHardySpace.radialMean_eq_intervalIntegral]
          simp_rw [Real.rpow_two]
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * Real.pi)⁻¹), ← mul_assoc,
            ← ENNReal.ofReal_mul Real.two_pi_pos.le,
            mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
          have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 =
              ∫ θ in (-π)..π, ‖h (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
            have hper : Function.Periodic (fun θ : ℝ ↦
                ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) (2 * Real.pi) := by
              intro θ
              have hexp : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
                  Complex.exp (Complex.I * (θ : ℂ)) := by
                rw [Complex.ofReal_add, mul_add, Complex.exp_add]
                have h2pi : Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
                  push_cast; ring
                rw [h2pi, Complex.exp_two_pi_mul_I, mul_one]
              simp only [hexp]
            have hpi : -π + 2 * Real.pi = π := by ring
            have h1 := hper.intervalIntegral_add_eq (-π) 0
            rw [zero_add, hpi] at h1
            rw [← h1]
            refine intervalIntegral.integral_congr fun θ _ ↦ ?_
            rw [Complex.polarCoord_symm_apply]
            congr 2
            rw [mul_comm Complex.I, Complex.exp_mul_I]
            push_cast; ring
          suffices hsuff :
              ENNReal.ofReal (∫ θ in (-π)..π, ‖h (Complex.polarCoord.symm (r, θ))‖ ^ 2) =
              ∫⁻ θ in Set.Ioo (-π) π, ‖h (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 by
            symm
            calc ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi),
                    ‖h ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
                = ENNReal.ofReal (∫ θ in (-π)..π, ‖h (Complex.polarCoord.symm (r, θ))‖ ^ 2) :=
                  congrArg ENNReal.ofReal hshift
              _ = ∫⁻ θ in Set.Ioo (-π) π, ‖h (Complex.polarCoord.symm (r, θ))‖ₑ ^ 2 := hsuff
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
          have hcongr_ioc : ∫ θ in Set.Ioc (-π) π, ‖h (Complex.polarCoord.symm (r, θ))‖ ^ 2 =
              ∫ θ in Set.Ioo (-π) π, ‖h (Complex.polarCoord.symm (r, θ))‖ ^ 2 :=
            setIntegral_congr_set Ioo_ae_eq_Ioc.symm
          rw [hcongr_ioc]
          have hint_θ : IntegrableOn (fun θ : ℝ ↦ ‖h (Complex.polarCoord.symm (r, θ))‖ ^ 2)
              (Set.Ioo (-π) π) := by
            refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
            have hcont_p : Continuous (fun θ : ℝ ↦ (Complex.polarCoord.symm (r, θ) : ℂ)) := by
              have h1 : Continuous (fun θ : ℝ ↦
                  (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)) := by fun_prop
              simpa only [Complex.polarCoord_symm_apply] using h1
            have hmaps_p : MapsTo (fun θ : ℝ ↦ Complex.polarCoord.symm (r, θ))
                (Set.Icc (-π) π) (ball (0 : ℂ) 1) := fun θ _ ↦ by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr.1]
              exact hr.2.trans_le hR1
            exact ((hh.continuousOn.comp hcont_p.continuousOn hmaps_p).norm).pow 2
          rw [ofReal_integral_eq_lintegral_ofReal hint_θ (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [hθ_int]
        ring
      · rw [indicator_of_notMem hr]
        have hzero_θ : ∀ θ : ℝ, ENNReal.ofReal r * F (Complex.polarCoord.symm (r, θ)) = 0 := by
          intro θ
          by_cases hr0 : r ≤ 0
          · simp [ENNReal.ofReal_of_nonpos hr0]
          · push Not at hr0
            have hr_ge : R ≤ r := by
              by_contra hlt; push Not at hlt; exact hr ⟨hr0, hlt⟩
            have hnot_mem : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) R := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr0]
              exact not_lt.mpr hr_ge
            dsimp only [F]
            rw [indicator_of_notMem hnot_mem, mul_zero]
        simp_rw [hzero_θ]
        exact lintegral_zero
    dsimp only [G]
    simp_rw [hsplit]
    rw [lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
  simp only [smul_eq_mul]
  have hmono_R : MonotoneOn (DiskHardySpace.radialMean 2 h) (Set.Ico (0 : ℝ) R) :=
    fun r₁' hr₁' r₂' hr₂' h12 ↦
      DiskHardySpace.radialMean_mono two_pos hh hr₁'.1 h12 (hr₂'.2.trans_le hR1)
  have hae_rm : AEMeasurable (fun r : ℝ ↦ ENNReal.ofReal (DiskHardySpace.radialMean 2 h r))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).restrict (Set.Ico (0 : ℝ) R)) := by
    rw [Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (Set.Ico_subset_Ico_right hR1)]
    exact (aestronglyMeasurable_of_monotoneOn_Ico hmono_R volume).aemeasurable.ennreal_ofReal
  rw [hprod, littlewoodPaleyRadialMeasure_def,
    restrict_withDensity measurableSet_Ico,
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hae_rm,
    Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr (Set.Ico_subset_Ico_right hR1),
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  have hmul_out : ENNReal.ofReal (Real.pi)⁻¹ *
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r *
        ENNReal.ofReal (Real.log (1 / r)) *
        ENNReal.ofReal (DiskHardySpace.radialMean 2 h r) =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (Real.pi)⁻¹ *
        (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r *
          ENNReal.ofReal (Real.log (1 / r)) *
          ENNReal.ofReal (DiskHardySpace.radialMean 2 h r)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hmul_out]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hr_pos : 0 < r := hr.1
  have hlog_nn : 0 ≤ Real.log (1 / r) :=
    Real.log_nonneg ((one_le_div hr_pos).mpr (hr.2.trans_le hR1).le)
  have hrm_nn : 0 ≤ DiskHardySpace.radialMean 2 h r := DiskHardySpace.radialMean_nonneg 2 h r
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma integral_ball_eq_integral_radialMean (g : DiskHardySpace 2)
    {R : ℝ} (hR1 : R ≤ 1) :
    ∫ w in ball (0 : ℂ) R, ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure =
      ∫ r in Set.Ico (0 : ℝ) R,
        DiskHardySpace.radialMean 2 (deriv g) r ∂littlewoodPaleyRadialMeasure := by
  have hd_diff : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    (g.differentiableOn.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hlin := lintegral_ball_eq_lintegral_radialMean hd_diff hR1
  have hlp_int : Integrable (fun w ↦ ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖)) diskAreaMeasure := by
    have h1 := DiskHardySpace.integrable_littlewoodPaley g
    refine h1.congr (ae_mem_ball_diskAreaMeasure.mono fun w _ ↦ ?_)
    simp [sub_self]
  have hnn_w : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) R)),
      0 ≤ ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) := by
    refine ae_restrict_of_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hwpos
    · simp [← h0]
    · exact mul_nonneg (sq_nonneg _)
        (Real.log_nonneg ((one_le_div hwpos).mpr (mem_ball_zero_iff.mp hw).le))
  have hlhs_enn : ∫⁻ w in ball (0 : ℂ) R,
      ‖deriv g w‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖w‖)) ∂diskAreaMeasure =
      ENNReal.ofReal (∫ w in ball (0 : ℂ) R,
        ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hlp_int.integrableOn hnn_w]
    refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  have hrad_int : IntegrableOn (fun r ↦ DiskHardySpace.radialMean 2 (deriv g) r)
      (Set.Ico (0 : ℝ) R) littlewoodPaleyRadialMeasure := by
    have hfin : (∫⁻ r in Set.Ico (0 : ℝ) R,
        ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv g) r)
        ∂littlewoodPaleyRadialMeasure) < ⊤ := by
      rw [← hlin, hlhs_enn]
      exact ENNReal.ofReal_lt_top
    have haesm : AEStronglyMeasurable (fun r ↦ DiskHardySpace.radialMean 2 (deriv g) r)
        (littlewoodPaleyRadialMeasure.restrict (Set.Ico (0 : ℝ) R)) := by
      have hmono : MonotoneOn (fun r ↦ DiskHardySpace.radialMean 2 (deriv g) r)
          (Set.Ico (0 : ℝ) 1) :=
        fun r₁ hr₁ r₂ hr₂ h12 ↦ DiskHardySpace.radialMean_mono two_pos hd_diff hr₁.1 h12 hr₂.2
      exact aestronglyMeasurable_of_monotoneOn_Ico
        (hmono.mono (Set.Ico_subset_Ico_right hR1)) littlewoodPaleyRadialMeasure
    refine ⟨haesm, ?_⟩
    rw [HasFiniteIntegral]
    have hae_enorm : (fun r ↦ ‖DiskHardySpace.radialMean 2 (deriv g) r‖ₑ) =ᵐ[
        littlewoodPaleyRadialMeasure.restrict (Set.Ico (0 : ℝ) R)]
        fun r ↦ ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv g) r) :=
      Eventually.of_forall fun r ↦ Real.eNorm_of_nonneg (DiskHardySpace.radialMean_nonneg 2 _ r)
    rwa [lintegral_congr_ae hae_enorm]
  have hrhs_enn : ∫⁻ r in Set.Ico (0 : ℝ) R,
      ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv g) r) ∂littlewoodPaleyRadialMeasure =
      ENNReal.ofReal (∫ r in Set.Ico (0 : ℝ) R,
        DiskHardySpace.radialMean 2 (deriv g) r ∂littlewoodPaleyRadialMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal hrad_int
      (Eventually.of_forall fun r ↦ DiskHardySpace.radialMean_nonneg 2 _ r)).symm
  rw [hlhs_enn, hrhs_enn] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae hnn_w)
    (integral_nonneg fun r ↦ DiskHardySpace.radialMean_nonneg 2 _ r)).mp hlin

/-- The closed `ℂ`-submodule $H_0^2 \subseteq H^2(\mathbb{D})$ of Hardy functions vanishing at
the origin. -/
def hardyZeroSubmodule : Submodule ℂ (DiskHardySpace 2) where
  carrier := {g : DiskHardySpace 2 | g 0 = 0}
  zero_mem' := DiskHardySpace.zero_apply 0
  add_mem' {a b} ha hb := by
    change (a + b) 0 = 0
    rw [DiskHardySpace.add_apply, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change (c • a) 0 = 0
    rw [DiskHardySpace.smul_apply, ha, mul_zero]

/-- The restricted composition operator $C_\varphi|_{H_0^2} : H_0^2 \to_L H_0^2$ on
`hardyZeroSubmodule` when $\varphi(0) = 0$. -/
noncomputable def restrictCompOpZero {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (h0 : φ 0 = 0) :
    hardyZeroSubmodule →L[ℂ] hardyZeroSubmodule :=
  ((DiskHardySpace.compOp 2 hφ hmaps).comp hardyZeroSubmodule.subtypeL).codRestrict
    hardyZeroSubmodule fun g ↦ by
      change DiskHardySpace.compOp 2 hφ hmaps (g : DiskHardySpace 2) 0 = 0
      rw [DiskHardySpace.compOp_apply_of_mem 2 hφ hmaps (g : DiskHardySpace 2)
        (mem_ball_self zero_lt_one), h0, g.2]

/-- **Claim 2**: for any normalized left iterated function system
`N : NormalizedIFS f c` with `0 < c`, there exists a uniform constant `ν ∈ (0, 1)` such that
for every `k : ℕ`, both `‖DiskHardySpace.compOp 2 (N.φTilde_diff k) (N.φTilde_maps k) g‖ ≤ ν * ‖g‖`
for all `g : DiskHardySpace 2` with `g 0 = 0` and
`‖restrictCompOpZero (N.φTilde_diff k) (N.φTilde_maps k) (N.φTilde_apply_zero k)‖ ≤ ν`. -/
theorem claim2_compOp_norm_bound {f : ℕ → ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (N : NormalizedIFS f c) :
    ∃ ν ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      (∀ g : DiskHardySpace 2, g 0 = 0 →
        ‖DiskHardySpace.compOp 2 (N.φTilde_diff k) (N.φTilde_maps k) g‖ ≤ ν * ‖g‖) ∧
      ‖restrictCompOpZero (N.φTilde_diff k) (N.φTilde_maps k) (N.φTilde_apply_zero k)‖ ≤ ν := by
  obtain ⟨r₁, hr₁, δ, hδ, hclaim1⟩ := claim1_nevanlinna_bound hc N
  obtain ⟨γ, hγ, hshap⟩ := MeasureTheory.shapiro_measure_lemma
    littlewoodPaleyRadialMeasure_compl_Ico_eq_zero
    one_mem_support_littlewoodPaleyRadialMeasure hr₁.1 hr₁.2
  let ν : ℝ := Real.sqrt (γ * (1 - δ) + δ)
  have hν_sq_pos : 0 < γ * (1 - δ) + δ := by nlinarith [hγ.1, hδ.1, hδ.2]
  have hν_sq_lt1 : γ * (1 - δ) + δ < 1 := by nlinarith [hγ.2, hδ.1, hδ.2]
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr hν_sq_pos
  have hν_lt1 : ν < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hν_sq_pos.le hν_sq_lt1
  have hvec_bd : ∀ k : ℕ, ∀ g : DiskHardySpace 2, g 0 = 0 →
      ‖DiskHardySpace.compOp 2 (N.φTilde_diff k) (N.φTilde_maps k) g‖ ≤ ν * ‖g‖ := by
    intro k g hg0
    have hcov := DiskHardySpace.norm_compOp_sq_eq_nevanlinnaCountingFunction
      (N.φTilde_diff k) (N.φTilde_maps k) g
    rw [N.φTilde_apply_zero k, hg0, norm_zero] at hcov
    norm_num at hcov
    have hlp := DiskHardySpace.norm_rpow_eq_littlewoodPaley (p := 2) g
    rw [Real.rpow_two, Real.rpow_two, hg0, norm_zero,
      show (0 : ℝ) ^ (2 : ℕ) = 0 by norm_num, zero_add,
      show ((2 : ℝ) ^ (2 : ℕ) / 2 : ℝ) = 2 by norm_num] at hlp
    simp only [sub_self, Real.rpow_zero, one_mul] at hlp
    have hlp_int : Integrable (fun w ↦ ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖)) diskAreaMeasure := by
      refine (DiskHardySpace.integrable_littlewoodPaley g).congr
        (ae_mem_ball_diskAreaMeasure.mono fun w _ ↦ ?_)
      simp [sub_self]
    have hN_int := DiskHardySpace.integrable_deriv_sq_mul_nevanlinnaCountingFunction_toReal
      (N.φTilde_diff k) (N.φTilde_maps k) g
    have hsplit_N :=
      (integral_add_compl (measurableSet_ball (x := (0 : ℂ)) (ε := r₁)) hN_int).symm
    have hsplit_L :=
      (integral_add_compl (measurableSet_ball (x := (0 : ℂ)) (ε := r₁)) hlp_int).symm
    have hcompl_N : ∫ w in (ball (0 : ℂ) r₁)ᶜ,
        ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction (N.φTilde k) w).toReal ∂diskAreaMeasure ≤
        δ * ∫ w in (ball (0 : ℂ) r₁)ᶜ, ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict hN_int.integrableOn (hlp_int.const_mul δ).integrableOn ?_
      refine (ae_restrict_iff' (measurableSet_ball (x := (0 : ℂ)) (ε := r₁)).compl).mpr ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with w hwB hw_not
      have hw_ge : r₁ ≤ ‖w‖ := by
        rw [mem_compl_iff, mem_ball_zero_iff] at hw_not
        exact not_lt.mp hw_not
      have hN_le := hclaim1 k w hwB hw_ge
      calc ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction (N.φTilde k) w).toReal
          ≤ ‖deriv g w‖ ^ 2 * (δ * Real.log (1 / ‖w‖)) :=
            mul_le_mul_of_nonneg_left hN_le (sq_nonneg _)
        _ = δ * (‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖)) := by ring
    have hball_N : ∫ w in ball (0 : ℂ) r₁,
        ‖deriv g w‖ ^ 2 * (nevanlinnaCountingFunction (N.φTilde k) w).toReal ∂diskAreaMeasure ≤
        ∫ w in ball (0 : ℂ) r₁, ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure := by
      have hae_ne0 : ∀ᵐ w ∂diskAreaMeasure, w ≠ 0 := by
        rw [ae_iff]
        simp [diskAreaMeasure_def]
      refine setIntegral_mono_ae_restrict hN_int.integrableOn hlp_int.integrableOn ?_
      refine (ae_restrict_iff' (measurableSet_ball (x := (0 : ℂ)) (ε := r₁))).mpr ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure, hae_ne0] with w hwB hw0 _
      have hlit := nevanlinnaCountingFunction_toReal_le_log_of_apply_zero
        (N.φTilde_diff k) (N.φTilde_maps k) (N.φTilde_apply_zero k) hwB hw0
      exact mul_le_mul_of_nonneg_left hlit (sq_nonneg _)
    have hball_eq := integral_ball_eq_integral_radialMean g hr₁.2.le
    have huniv_eq : ∫ w, ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure =
        ∫ r in Set.Ico (0 : ℝ) 1,
          DiskHardySpace.radialMean 2 (deriv g) r ∂littlewoodPaleyRadialMeasure := by
      have h1 := integral_ball_eq_integral_radialMean g le_rfl
      have h2 : ∫ w in ball (0 : ℂ) 1, ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure =
          ∫ w, ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure := by
        simp only [diskAreaMeasure_def, Measure.restrict_smul, integral_smul_measure,
          Measure.restrict_restrict measurableSet_ball, inter_self]
      rwa [h2] at h1
    have hd_diff : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
      (g.differentiableOn.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hrad_int1 : IntegrableOn (fun r ↦ DiskHardySpace.radialMean 2 (deriv g) r)
        (Set.Ico (0 : ℝ) 1) littlewoodPaleyRadialMeasure := by
      have hlin1 := lintegral_ball_eq_lintegral_radialMean hd_diff le_rfl
      have hnn1 : ∀ᵐ w ∂(diskAreaMeasure.restrict (ball (0 : ℂ) 1)),
          0 ≤ ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) := by
        refine ae_restrict_of_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ ?_)
        rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hwpos
        · simp [← h0]
        · exact mul_nonneg (sq_nonneg _)
            (Real.log_nonneg ((one_le_div hwpos).mpr (mem_ball_zero_iff.mp hw).le))
      have hlhs1 : ∫⁻ w in ball (0 : ℂ) 1,
          ‖deriv g w‖ₑ ^ 2 * ENNReal.ofReal (Real.log (1 / ‖w‖)) ∂diskAreaMeasure =
          ENNReal.ofReal (∫ w in ball (0 : ℂ) 1,
            ‖deriv g w‖ ^ 2 * Real.log (1 / ‖w‖) ∂diskAreaMeasure) := by
        rw [ofReal_integral_eq_lintegral_ofReal hlp_int.integrableOn hnn1]
        refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
      have hfin1 : (∫⁻ r in Set.Ico (0 : ℝ) 1,
          ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv g) r)
          ∂littlewoodPaleyRadialMeasure) < ⊤ := by
        rw [← hlin1, hlhs1]; exact ENNReal.ofReal_lt_top
      have hmono1 : MonotoneOn (fun r ↦ DiskHardySpace.radialMean 2 (deriv g) r)
          (Set.Ico (0 : ℝ) 1) :=
        fun r₁' hr₁' r₂' hr₂' h12 ↦ DiskHardySpace.radialMean_mono two_pos hd_diff hr₁'.1 h12 hr₂'.2
      refine ⟨aestronglyMeasurable_of_monotoneOn_Ico hmono1 littlewoodPaleyRadialMeasure, ?_⟩
      rw [HasFiniteIntegral]
      have hae1 : (fun r ↦ ‖DiskHardySpace.radialMean 2 (deriv g) r‖ₑ) =ᵐ[
          littlewoodPaleyRadialMeasure.restrict (Set.Ico (0 : ℝ) 1)]
          fun r ↦ ENNReal.ofReal (DiskHardySpace.radialMean 2 (deriv g) r) :=
        Eventually.of_forall fun r ↦ Real.eNorm_of_nonneg (DiskHardySpace.radialMean_nonneg 2 _ r)
      rwa [lintegral_congr_ae hae1]
    have hshap_g := hshap (fun r ↦ DiskHardySpace.radialMean 2 (deriv g) r)
      (fun r _ ↦ DiskHardySpace.radialMean_nonneg 2 _ r)
      (fun r₁' hr₁' r₂' hr₂' h12 ↦ DiskHardySpace.radialMean_mono two_pos hd_diff hr₁'.1 h12 hr₂'.2)
      hrad_int1
    rw [← hball_eq, ← huniv_eq] at hshap_g
    have hsq_le : ‖DiskHardySpace.compOp 2 (N.φTilde_diff k) (N.φTilde_maps k) g‖ ^ 2 ≤
        (ν * ‖g‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hν_sq_pos.le]
      nlinarith [hδ.1, hδ.2]
    exact le_of_sq_le_sq hsq_le (mul_nonneg hν_pos.le (norm_nonneg g))
  refine ⟨ν, ⟨hν_pos, hν_lt1⟩, fun k ↦ ⟨hvec_bd k, ?_⟩⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hν_pos.le fun g ↦ ?_
  exact hvec_bd k g.1 g.2

/-! ### 3. Main Theorem (`\ref{mainprop}`): Boundary Convergence of Left IFS -/

private lemma norm_iterate_compOp_le_aux {f : ℕ → ℂ → ℂ} {c : ℝ} (N : NormalizedIFS f c)
    {ν : ℝ} (hν_nn : 0 ≤ ν)
    (hstep : ∀ k : ℕ, ∀ g : DiskHardySpace 2, g 0 = 0 →
      ‖DiskHardySpace.compOp 2 (N.φTilde_diff k) (N.φTilde_maps k) g‖ ≤ ν * ‖g‖) :
    ∀ k : ℕ, ∀ g : DiskHardySpace 2, g 0 = 0 →
      ∃ u : DiskHardySpace 2,
        u 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) 1, u z = g (leftIFS N.φTilde k z)) ∧
        ‖u‖ ≤ ν ^ (k + 1) * ‖g‖ := by
  intro k
  induction k with
  | zero =>
      intro g hg0
      let u₀ : DiskHardySpace 2 := DiskHardySpace.compOp 2 (N.φTilde_diff 0) (N.φTilde_maps 0) g
      refine ⟨u₀, ?_, ?_, ?_⟩
      · dsimp only [u₀]
        rw [DiskHardySpace.compOp_apply_of_mem 2 _ _ _ (mem_ball_self zero_lt_one),
          N.φTilde_apply_zero 0, hg0]
      · intro z hz
        dsimp only [u₀]
        rw [DiskHardySpace.compOp_apply_of_mem 2 _ _ _ hz, leftIFS_zero]
      · calc ‖u₀‖ ≤ ν * ‖g‖ := hstep 0 g hg0
          _ = ν ^ (0 + 1) * ‖g‖ := by ring
  | succ k ih =>
      intro g hg0
      let g' : DiskHardySpace 2 :=
        DiskHardySpace.compOp 2 (N.φTilde_diff (k + 1)) (N.φTilde_maps (k + 1)) g
      have hg'0 : g' 0 = 0 := by
        dsimp only [g']
        rw [DiskHardySpace.compOp_apply_of_mem 2 _ _ _ (mem_ball_self zero_lt_one),
          N.φTilde_apply_zero (k + 1), hg0]
      obtain ⟨uk, huk0, huk_eq, huk_norm⟩ := ih g' hg'0
      refine ⟨uk, huk0, ?_, ?_⟩
      · intro z hz
        rw [huk_eq z hz, leftIFS_succ, Function.comp_apply]
        dsimp only [g']
        rw [DiskHardySpace.compOp_apply_of_mem 2 _ _ _ (leftIFS_mapsTo N.φTilde_maps k hz)]
      · calc ‖uk‖ ≤ ν ^ (k + 1) * ‖g'‖ := huk_norm
          _ ≤ ν ^ (k + 1) * (ν * ‖g‖) :=
              mul_le_mul_of_nonneg_left (hstep (k + 1) g hg0) (pow_nonneg hν_nn _)
          _ = ν ^ (k + 1 + 1) * ‖g‖ := by ring

private lemma norm_iterate_compOp_le {f : ℕ → ℂ → ℂ} {c : ℝ} (N : NormalizedIFS f c)
    {ν : ℝ} (hν_nn : 0 ≤ ν)
    (hstep : ∀ k : ℕ, ∀ g : DiskHardySpace 2, g 0 = 0 →
      ‖DiskHardySpace.compOp 2 (N.φTilde_diff k) (N.φTilde_maps k) g‖ ≤ ν * ‖g‖) :
    ∀ k : ℕ, ∃ u : DiskHardySpace 2,
      u 0 = 0 ∧ EqOn u (leftIFS N.φTilde k) (ball (0 : ℂ) 1) ∧ ‖u‖ ≤ ν ^ (k + 1) := by
  intro k
  let idH2 : DiskHardySpace 2 := DiskHardySpace.monomial 2 1
  have hid0 : idH2 0 = 0 := by
    dsimp only [idH2]
    rw [DiskHardySpace.monomial_apply_of_mem 1 (mem_ball_self zero_lt_one)]
    simp
  have hid_norm : ‖idH2‖ = 1 := DiskHardySpace.norm_monomial 2 1
  obtain ⟨u, hu0, hu_eq, hu_norm⟩ := norm_iterate_compOp_le_aux N hν_nn hstep k idH2 hid0
  refine ⟨u, hu0, fun z hz ↦ ?_, ?_⟩
  · rw [hu_eq z hz]
    dsimp only [idH2]
    rw [DiskHardySpace.monomial_apply_of_mem 1 (leftIFS_mapsTo N.φTilde_maps k hz), pow_one]
  · rwa [hid_norm, mul_one] at hu_norm

private lemma ae_tendsto_innerRadialMap_leftIFS_zero_of_not_const {f : ℕ → ℂ → ℂ}
    (hf : ∀ m, isHolomorphicSelfMap (f m))
    (hnc : ∀ m, ¬ ∀ z ∈ ball (0 : ℂ) 1, f m z = f m 0)
    (hconv : TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1))
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    {E : ℕ → Set ℂ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_sub : ∀ k, E k ⊆ unitCircleSet)
    (hE_lt : ∀ k, ∀ ζ ∈ E k, ‖innerRadialMap (f (n k)) ζ‖ < 1)
    (hE_pos : (0 : ℝ≥0∞) < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop) :
    ∀ᵐ ζ ∂unitCircleMeasure,
      Tendsto (fun m ↦ innerRadialMap (leftIFS f m) ζ) atTop (𝓝 (0 : ℂ)) := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hf_diff : ∀ j, DifferentiableOn ℂ (f j) (ball (0 : ℂ) 1) :=
    fun j ↦ ((isHolomorphicSelfMap_def _).mp (hf j)).1
  have hf_maps : ∀ j, MapsTo (f j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun j ↦ ((isHolomorphicSelfMap_def _).mp (hf j)).2
  obtain ⟨c, hc0, ⟨N⟩⟩ := exists_normalizedIFS hf hnc hconv hn_mono hE_meas hE_sub hE_lt hE_pos
  obtain ⟨ν, hν, hclaim2⟩ := claim2_compOp_norm_bound hc0 N
  let h₀ : ℂ → ℂ := if _h : N.m 0 = 0 then id else leftIFS f (N.m 0 - 1)
  have hh₀_diff : DifferentiableOn ℂ h₀ (ball (0 : ℂ) 1) := by
    dsimp only [h₀]
    split_ifs
    · exact differentiableOn_id
    · exact leftIFS_differentiableOn hf_diff hf_maps _
  have hh₀_maps : MapsTo h₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    dsimp only [h₀]
    split_ifs
    · exact mapsTo_id _
    · exact leftIFS_mapsTo hf_maps _
  let Ch₀ := DiskHardySpace.compOp 2 hh₀_diff hh₀_maps
  have he_eq_all : ∀ k : ℕ, N.e k = mobiusInvolution (N.e k 0) := by
    intro k
    cases k with
    | zero => rw [N.e_zero, mobiusInvolution_zero_right]
    | succ k => rw [N.e_succ, mobiusInvolution_zero_right]
  have he_a1 : ∀ k : ℕ, ‖N.e k 0‖ < 1 :=
    fun k ↦ (mem_ball_zero_iff.mp (N.e_zero_mem_half k)).trans (by norm_num)
  have hL2_bd : ∀ k : ℕ,
      ∫ ζ, ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2 ∂unitCircleMeasure ≤
        ‖Ch₀‖ ^ 2 * (ν ^ 2) ^ (k + 1) := by
    intro k
    obtain ⟨uk, huk0, huk_eq, huk_norm⟩ :=
      norm_iterate_compOp_le N hν.1.le (fun j ↦ (hclaim2 j).1) k
    let vk : DiskHardySpace 2 := Ch₀ uk
    have hvk_eq : EqOn vk (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) (ball (0 : ℂ) 1) := by
      intro z hz
      dsimp only [vk, Ch₀]
      rw [DiskHardySpace.compOp_apply_of_mem 2 hh₀_diff hh₀_maps uk hz,
        huk_eq (hh₀_maps hz)]
      exact (N.telescoping_block k hz).symm
    have hvk_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖vk z‖ ≤ 1 := fun z hz ↦ by
      rw [hvk_eq hz]
      have hmem1 : leftIFS f (N.m (k + 1) - 1) z ∈ ball (0 : ℂ) 1 :=
        leftIFS_mapsTo hf_maps _ hz
      have hmem2 : N.e k (leftIFS f (N.m (k + 1) - 1) z) ∈ ball (0 : ℂ) 1 := by
        rw [he_eq_all k]
        exact mapsTo_mobiusInvolution_ball (mem_ball_zero_iff.mpr (he_a1 k)) hmem1
      exact (mem_ball_zero_iff.mp hmem2).le
    have hrad_congr : innerRadialMap vk =
        innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) :=
      innerRadialMap_congr_ball hvk_eq
    have hnorm_id := DiskHardySpace.norm_sq_eq_integral_innerRadialMap_unitCircleMeasure vk hvk_bd
    rw [hrad_congr] at hnorm_id
    rw [← hnorm_id]
    have hvk_le : ‖vk‖ ≤ ‖Ch₀‖ * ν ^ (k + 1) := by
      calc ‖vk‖ ≤ ‖Ch₀‖ * ‖uk‖ := Ch₀.le_opNorm uk
        _ ≤ ‖Ch₀‖ * ν ^ (k + 1) := mul_le_mul_of_nonneg_left huk_norm (norm_nonneg _)
    calc ‖vk‖ ^ 2 ≤ (‖Ch₀‖ * ν ^ (k + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hvk_le 2
      _ = ‖Ch₀‖ ^ 2 * (ν ^ 2) ^ (k + 1) := by ring
  let G : ℕ → ℂ → ℝ≥0∞ := fun k ζ ↦
    ENNReal.ofReal (‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2)
  have hcomp_cont : ∀ k : ℕ,
      ContinuousOn (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) (ball (0 : ℂ) 1) := by
    intro k
    have he_diff : DifferentiableOn ℂ (N.e k) (ball (0 : ℂ) 1) := by
      rw [he_eq_all k]; exact differentiableOn_mobiusInvolution (he_a1 k)
    exact (he_diff.comp (leftIFS_differentiableOn hf_diff hf_maps _)
      (leftIFS_mapsTo hf_maps _)).continuousOn
  have hG_meas : ∀ k, Measurable (G k) := fun k ↦
    ENNReal.measurable_ofReal.comp ((measurable_innerRadialMap (hcomp_cont k)).norm.pow_const 2)
  have hG_lint : ∀ k, ∫⁻ ζ, G k ζ ∂unitCircleMeasure ≤
      ENNReal.ofReal (‖Ch₀‖ ^ 2 * (ν ^ 2) ^ (k + 1)) := fun k ↦ by
    have hint_k : Integrable (fun ζ ↦
        ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2) unitCircleMeasure := by
      refine Integrable.of_bound
        ((measurable_innerRadialMap (hcomp_cont k)).norm.pow_const 2).aestronglyMeasurable
        1 (Eventually.of_forall fun ζ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hbd1 : ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ≤ 1 := by
        refine norm_innerRadialMap_le zero_le_one (fun z hz ↦ ?_) ζ
        have hmem : (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) z ∈ ball (0 : ℂ) 1 := by
          rw [Function.comp_apply, he_eq_all k]
          exact mapsTo_mobiusInvolution_ball (mem_ball_zero_iff.mpr (he_a1 k))
            (leftIFS_mapsTo hf_maps _ hz)
        exact (mem_ball_zero_iff.mp hmem).le
      nlinarith [norm_nonneg (innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ)]
    calc ∫⁻ ζ, G k ζ ∂unitCircleMeasure
        = ENNReal.ofReal (∫ ζ,
            ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2 ∂unitCircleMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal hint_k
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (‖Ch₀‖ ^ 2 * (ν ^ 2) ^ (k + 1)) := ENNReal.ofReal_le_ofReal (hL2_bd k)
  have hsum_fin : (∫⁻ ζ, ∑' k, G k ζ ∂unitCircleMeasure) < ⊤ := by
    rw [lintegral_tsum (fun k ↦ (hG_meas k).aemeasurable)]
    have hgeom_sum : Summable (fun k : ℕ ↦ ‖Ch₀‖ ^ 2 * (ν ^ 2) ^ (k + 1)) := by
      have hν2_lt1 : ν ^ 2 < 1 := by nlinarith [hν.1, hν.2]
      exact ((summable_geometric_of_lt_one (sq_nonneg ν) hν2_lt1).comp_injective
        (add_left_injective 1)).mul_left (‖Ch₀‖ ^ 2)
    have htsum_le : (∑' k, ∫⁻ ζ, G k ζ ∂unitCircleMeasure) ≤
        ENNReal.ofReal (∑' k, ‖Ch₀‖ ^ 2 * (ν ^ 2) ^ (k + 1)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_sum]
      exact tsum_le_tsum hG_lint
    exact htsum_le.trans_lt ENNReal.ofReal_lt_top
  have hae_tsum_lt : ∀ᵐ ζ ∂unitCircleMeasure, (∑' k, G k ζ) < ⊤ :=
    ae_lt_top (Measurable.tsum hG_meas) hsum_fin.ne
  have hae_rad_all : ∀ᵐ ζ ∂unitCircleMeasure, ∀ m : ℕ,
      Tendsto (fun r : ℝ ↦ leftIFS f m ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ))
        (𝓝 (innerRadialMap (leftIFS f m) ζ)) := by
    rw [ae_all_iff]
    intro m
    refine ae_exists_radial_limit_of_isBoundedHolomorphicOn ?_
    exact ⟨leftIFS_differentiableOn hf_diff hf_maps m, 1, zero_le_one,
      fun _ hz ↦ (mem_ball_zero_iff.mp (leftIFS_mapsTo hf_maps m hz)).le⟩
  filter_upwards [ae_mem_unitCircleSet, hae_tsum_lt, hae_rad_all] with ζ hζ htsum hrad
  have heF_tend0 : Tendsto (fun k ↦ ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖)
      atTop (𝓝 0) := by
    have hsumm : Summable (fun k ↦
        ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2) := by
      have hsum_bd : ∀ s : Finset ℕ, ∑ k ∈ s,
          ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2 ≤
          (∑' k, G k ζ).toReal := fun s ↦ by
        have h1 : ENNReal.ofReal (∑ k ∈ s,
            ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2) ≤ ∑' k, G k ζ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
          exact sum_le_tsum s
        exact (ENNReal.ofReal_le_iff_le_toReal htsum.ne).mp h1
      exact summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_bd
    have hsq_tend : Tendsto (fun k ↦
        ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ ^ 2) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have hsubseq_tend0 : Tendsto (fun k ↦ innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp_eq : ∀ k : ℕ, innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ =
        mobiusInvolution (N.e k 0) (innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ) := by
      intro k
      have hnorm_le : ‖innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ‖ ≤ 1 :=
        norm_innerRadialMap_le zero_le_one
          (fun z hz ↦ (mem_ball_zero_iff.mp (leftIFS_mapsTo hf_maps _ hz)).le) ζ
      have hcont : ContinuousWithinAt (mobiusInvolution (N.e k 0)) (closedBall (0 : ℂ) 1)
          (innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ) :=
        (continuousOn_mobiusInvolution_closedBall (he_a1 k)) _
          (mem_closedBall_zero_iff.mpr hnorm_le)
      have hwithin : Tendsto (fun r : ℝ ↦ leftIFS f (N.m (k + 1) - 1) ((r : ℂ) * ζ))
          (𝓝[<] (1 : ℝ))
          (𝓝[closedBall (0 : ℂ) 1] (innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrad _) ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_closedBall_zero_iff]
        refine (mem_ball_zero_iff.mp (leftIFS_mapsTo hf_maps _ ?_)).le
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
          mem_unitCircleSet_iff.mp hζ, mul_one]
        exact hr.2
      conv_lhs => rw [he_eq_all k]
      exact innerRadialMap_eq_of_tendsto hζ (hcont.tendsto.comp hwithin)
    have hinv_eq : ∀ k : ℕ, innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ =
        mobiusInvolution (N.e k 0)
          (innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ) := by
      intro k
      have hnorm_le : ‖innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ‖ ≤ 1 :=
        norm_innerRadialMap_le zero_le_one
          (fun z hz ↦ (mem_ball_zero_iff.mp (leftIFS_mapsTo hf_maps _ hz)).le) ζ
      rw [hcomp_eq k, mobiusInvolution_involutive (he_a1 k) hnorm_le]
    have hmob_le : ∀ k : ℕ, ‖mobiusInvolution (N.e k 0)
        (innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ)‖ ≤
        2 * ‖N.e k 0‖ + 2 * ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖ := by
      intro k
      have ha_half : ‖N.e k 0‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp (N.e_zero_mem_half k)).le
      let y := innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ
      have hy_le1 : ‖y‖ ≤ 1 := norm_innerRadialMap_le zero_le_one (fun z hz ↦ by
        rw [Function.comp_apply, he_eq_all k]
        exact (mem_ball_zero_iff.mp (mapsTo_mobiusInvolution_ball
          (mem_ball_zero_iff.mpr (he_a1 k)) (leftIFS_mapsTo hf_maps _ hz))).le) ζ
      have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - star (N.e k 0) * y‖ := by
        have htri := norm_le_insert' (1 : ℂ) (star (N.e k 0) * y)
        rw [norm_one, norm_mul, norm_star] at htri
        nlinarith [norm_nonneg (N.e k 0), norm_nonneg y]
      rw [mobiusInvolution_def, norm_div, div_le_iff₀ (by linarith)]
      calc ‖N.e k 0 - y‖ ≤ ‖N.e k 0‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ (2 * ‖N.e k 0‖ + 2 * ‖y‖) * ‖1 - star (N.e k 0) * y‖ := by
            nlinarith [norm_nonneg (N.e k 0), norm_nonneg y]
    have hsum_tend : Tendsto (fun k ↦ 2 * ‖N.e k 0‖ +
        2 * ‖innerRadialMap (N.e k ∘ leftIFS f (N.m (k + 1) - 1)) ζ‖) atTop (𝓝 0) := by
      simpa using (N.e_zero_tendsto.norm.const_mul 2).add (heF_tend0.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    rw [hinv_eq k]
    exact hmob_le k
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr0 : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_eps : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let R : ℝ := Real.artanh r
  have hR0 : 0 < R := Real.artanh_pos ⟨hr0, hr1⟩
  have hth_pos : 0 < Real.tanh (R / 3) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hsubseq_tend0) (Real.tanh (R / 3)) hth_pos
  have hF0_tend : Tendsto (fun m ↦ leftIFS f m 0) atTop (𝓝 (0 : ℂ)) :=
    hconv.tendsto_at (mem_ball_self zero_lt_one)
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hF0_tend) (Real.tanh (R / 3)) hth_pos
  have hEx : ∀ m : ℕ, ∃ k : ℕ, m < N.m k := fun m ↦
    (N.m_strictMono.tendsto_atTop.eventually (Filter.eventually_gt_atTop m)).exists
  let idxOf : ℕ → ℕ := fun m ↦ Nat.find (hEx m)
  have hidx_gt : ∀ m, m < N.m (idxOf m) := fun m ↦ Nat.find_spec (hEx m)
  have hidx_min : ∀ m j, j < idxOf m → N.m j ≤ m := fun m j hj ↦
    not_lt.mp (Nat.find_min (hEx m) hj)
  obtain ⟨B, hB⟩ := hEx (max M₁ (N.m (K₁ + 2)))
  let M₂ : ℕ := N.m B + 1
  have hM₂ : ∀ m ≥ M₂, B < idxOf m := by
    intro m hm
    by_contra! hle
    have h1 : N.m (idxOf m) ≤ N.m B := N.m_strictMono.monotone hle
    have h2 := hidx_gt m
    dsimp only [M₂] at hm
    omega
  refine ⟨max (max M₁ (N.m (K₁ + 2) + 1)) M₂, fun m hm ↦ ?_⟩
  have hm_M1 : M₁ ≤ m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hm_mK : N.m (K₁ + 2) + 1 ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm_M2 : M₂ ≤ m := (le_max_right _ _).trans hm
  have hidx_ge2 : 2 ≤ idxOf m := by
    by_contra! hlt2
    have hle1 : idxOf m ≤ 1 := by omega
    have h1 : N.m (idxOf m) ≤ N.m (K₁ + 2) := N.m_strictMono.monotone (by omega)
    have h2 := hidx_gt m
    omega
  let k : ℕ := idxOf m - 2
  have hk_ge_K1 : K₁ ≤ k := by
    have hk_gt : K₁ + 2 < idxOf m := by
      have hB_lt := hM₂ m hm_M2
      have hB_gt : max M₁ (N.m (K₁ + 2)) < N.m (idxOf m - 1) :=
        hB.trans_le (N.m_strictMono.monotone (by omega))
      by_contra! hle_k
      have h1 : N.m (idxOf m - 1) ≤ N.m (K₁ + 2) := N.m_strictMono.monotone (by omega)
      have h2 := le_max_right M₁ (N.m (K₁ + 2))
      omega
    dsimp only [k]
    omega
  have hmk1_le : N.m (k + 1) ≤ m := by
    have heq : k + 1 = idxOf m - 1 := by dsimp only [k]; omega
    rw [heq]
    exact hidx_min m (idxOf m - 1) (by omega)
  have hmk1_pos : 1 ≤ N.m (k + 1) := by
    have h0 : N.m 0 < N.m (k + 1) := N.m_strictMono (Nat.succ_pos k)
    omega
  have hsplit_eq : (N.m (k + 1) - 1) + 1 ≤ m := by omega
  let T : ℂ → ℂ := leftIFS (fun j ↦ f (j + N.m (k + 1))) (m - N.m (k + 1))
  have hT_diff : DifferentiableOn ℂ T (ball (0 : ℂ) 1) :=
    leftIFS_differentiableOn (fun j ↦ hf_diff _) (fun j ↦ hf_maps _) _
  have hT_maps : MapsTo T (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    leftIFS_mapsTo (fun j ↦ hf_maps _) _
  let w : ℂ := innerRadialMap (leftIFS f (N.m (k + 1) - 1)) ζ
  have hw_norm_lt : ‖w‖ < Real.tanh (R / 3) := by
    simpa [w, dist_zero_right] using hK₁ k hk_ge_K1
  have hth_lt1 : Real.tanh (R / 3) < 1 := Real.tanh_lt_one _
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm_lt.trans hth_lt1)
  have hrad_Fm : innerRadialMap (leftIFS f m) ζ = T w := by
    have hcont_T : ContinuousAt T w :=
      (hT_diff.differentiableAt (isOpen_ball.mem_nhds hw_ball)).continuousAt
    have hlim_Fm : Tendsto (fun ρ : ℝ ↦ leftIFS f m ((ρ : ℂ) * ζ))
        (𝓝[<] (1 : ℝ)) (𝓝 (T w)) := by
      have hcongr : (fun ρ : ℝ ↦ leftIFS f m ((ρ : ℂ) * ζ)) =
          fun ρ : ℝ ↦ T (leftIFS f (N.m (k + 1) - 1) ((ρ : ℂ) * ζ)) := by
        ext ρ
        have hsp := leftIFS_split f hsplit_eq ((ρ : ℂ) * ζ)
        have h1 : (fun j ↦ f (j + (N.m (k + 1) - 1 + 1))) = fun j ↦ f (j + N.m (k + 1)) := by
          ext j; congr 1; omega
        have h2 : m - (N.m (k + 1) - 1 + 1) = m - N.m (k + 1) := by omega
        rw [hsp, h1, h2]
      rw [hcongr]
      exact hcont_T.tendsto.comp (hrad (N.m (k + 1) - 1))
    exact innerRadialMap_eq_of_tendsto hζ hlim_Fm
  have hT_rel : T (leftIFS f (N.m (k + 1) - 1) 0) = leftIFS f m 0 := by
    have hsp := leftIFS_split f hsplit_eq 0
    have h1 : (fun j ↦ f (j + (N.m (k + 1) - 1 + 1))) = fun j ↦ f (j + N.m (k + 1)) := by
      ext j; congr 1; omega
    have h2 : m - (N.m (k + 1) - 1 + 1) = m - N.m (k + 1) := by omega
    rw [h1, h2] at hsp
    exact hsp.symm
  have hd_w0 : TauCeti.hyperbolicDist w 0 ≤ R / 3 :=
    (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (mem_ball_zero_iff.mp hw_ball) (R / 3)).mpr hw_norm_lt.le
  have hd_Fm0 : TauCeti.hyperbolicDist (leftIFS f m 0) 0 ≤ R / 3 := by
    have hnorm_Fm0 : ‖leftIFS f m 0‖ < Real.tanh (R / 3) := by
      simpa [dist_zero_right] using hM₁ m hm_M1
    exact (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (hnorm_Fm0.trans hth_lt1) (R / 3)).mpr hnorm_Fm0.le
  have hd_Fprev0 : TauCeti.hyperbolicDist (leftIFS f (N.m (k + 1) - 1) 0) 0 ≤ R / 3 := by
    have hnorm_prev0 : ‖leftIFS f (N.m (k + 1) - 1) 0‖ < Real.tanh (R / 3) := by
      have hm_ge_M1 : M₁ ≤ N.m (k + 1) - 1 := by
        have hB_lt := hM₂ m hm_M2
        have h1 : N.m B ≤ N.m (k + 1) :=
          N.m_strictMono.monotone (by dsimp only [k]; omega)
        have h2 := le_max_left M₁ (N.m (K₁ + 2))
        omega
      simpa [dist_zero_right] using hM₁ (N.m (k + 1) - 1) hm_ge_M1
    exact (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (hnorm_prev0.trans hth_lt1) (R / 3)).mpr hnorm_prev0.le
  have hd_T0_0 : TauCeti.hyperbolicDist (T 0) 0 ≤ 2 * (R / 3) := by
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hprev_ball : leftIFS f (N.m (k + 1) - 1) 0 ∈ ball (0 : ℂ) 1 :=
      leftIFS_mapsTo hf_maps _ h0_ball
    have htri := TauCeti.hyperbolicDist_triangle (hT_maps h0_ball)
      h0_ball (hT_maps hprev_ball)
    have hsp := TauCeti.hyperbolicDist_map_le hT_diff hT_maps h0_ball hprev_ball
    rw [hT_rel] at htri hsp
    rw [TauCeti.hyperbolicDist_comm 0 (leftIFS f (N.m (k + 1) - 1) 0)] at hsp
    linarith
  have hd_Tw_0 : TauCeti.hyperbolicDist (T w) 0 ≤ R := by
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have htri := TauCeti.hyperbolicDist_triangle (hT_maps hw_ball) h0_ball (hT_maps h0_ball)
    have hsp := TauCeti.hyperbolicDist_map_le hT_diff hT_maps hw_ball h0_ball
    linarith
  have hTw_norm : ‖T w‖ ≤ r := by
    have htanh := (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (mem_ball_zero_iff.mp (hT_maps hw_ball)) R).mp hd_Tw_0
    rwa [Real.tanh_artanh ⟨by linarith, hr1⟩] at htanh
  rw [hrad_Fm, dist_zero_right]
  exact hTw_norm.trans_lt hr_eps

private lemma ae_tendsto_innerRadialMap_leftIFS_zero {f : ℕ → ℂ → ℂ}
    (hf : ∀ m, isHolomorphicSelfMap (f m))
    (hconv : TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1))
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    {E : ℕ → Set ℂ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_sub : ∀ k, E k ⊆ unitCircleSet)
    (hE_lt : ∀ k, ∀ ζ ∈ E k, ‖innerRadialMap (f (n k)) ζ‖ < 1)
    (hE_pos : (0 : ℝ≥0∞) < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop) :
    ∀ᵐ ζ ∂unitCircleMeasure,
      Tendsto (fun m ↦ innerRadialMap (leftIFS f m) ζ) atTop (𝓝 (0 : ℂ)) := by
  by_cases hnc : ∀ m, ¬ ∀ z ∈ ball (0 : ℂ) 1, f m z = f m 0
  · exact ae_tendsto_innerRadialMap_leftIFS_zero_of_not_const hf hnc hconv hn_mono
      hE_meas hE_sub hE_lt hE_pos
  · push Not at hnc
    obtain ⟨k₀, hk₀⟩ := hnc
    have hf_maps : ∀ j, MapsTo (f j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      fun j ↦ ((isHolomorphicSelfMap_def _).mp (hf j)).2
    have hconst_ge : ∀ m ≥ k₀, ∀ z ∈ ball (0 : ℂ) 1, leftIFS f m z = leftIFS f m 0 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
          cases k₀ with
          | zero => exact hk₀
          | succ k =>
              intro z hz
              rw [leftIFS_succ, Function.comp_apply, Function.comp_apply,
                hk₀ _ (leftIFS_mapsTo hf_maps k hz),
                hk₀ _ (leftIFS_mapsTo hf_maps k (mem_ball_self zero_lt_one))]
      | succ m hm ih =>
          intro z hz
          rw [leftIFS_succ, Function.comp_apply, Function.comp_apply, ih z hz]
    have hF0_tend : Tendsto (fun m ↦ leftIFS f m 0) atTop (𝓝 (0 : ℂ)) :=
      hconv.tendsto_at (mem_ball_self zero_lt_one)
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    refine hF0_tend.congr' (eventually_atTop.mpr ⟨k₀, fun m hm ↦ ?_⟩)
    symm
    refine innerRadialMap_eq_of_tendsto hζ ?_
    have hev : (fun r : ℝ ↦ leftIFS f m ((r : ℂ) * ζ)) =ᶠ[𝓝[<] (1 : ℝ)]
        fun _ : ℝ ↦ leftIFS f m 0 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine hconst_ge m hm _ ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        mem_unitCircleSet_iff.mp hζ, mul_one]
      exact hr.2
    exact tendsto_const_nhds.congr' hev.symm

/-- **Main Theorem (`Theorem \ref{mainprop}`)**:
Let `(f_m)` be a sequence of holomorphic self-maps of `Metric.ball (0 : ℂ) 1` such that the left
iterated function system `Complex.leftIFS f` converges locally uniformly on `ball (0 : ℂ) 1` to a
constant `z₀ ∈ ball (0 : ℂ) 1`. Assume that there exist a strictly increasing subsequence
`(f (n k))` and measurable subsets `E k ⊆ Complex.unitCircleSet` with
`0 < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop` such that
`‖innerRadialMap (f (n k)) ζ‖ < 1` for all `ζ ∈ E k`. Then `(innerRadialMap (leftIFS f m) ζ)`
converges to `z₀` for `Complex.unitCircleMeasure`-almost every `ζ`. -/
theorem mainprop {f : ℕ → ℂ → ℂ} (hf : ∀ m, isHolomorphicSelfMap (f m))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hconv : TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ z₀) atTop (ball (0 : ℂ) 1))
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    {E : ℕ → Set ℂ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_sub : ∀ k, E k ⊆ unitCircleSet)
    (hE_lt : ∀ k, ∀ ζ ∈ E k, ‖innerRadialMap (f (n k)) ζ‖ < 1)
    (hE_pos : (0 : ℝ≥0∞) < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop) :
    ∀ᵐ ζ ∂unitCircleMeasure,
      Tendsto (fun m ↦ innerRadialMap (leftIFS f m) ζ) atTop (𝓝 z₀) := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hf_diff : ∀ j, DifferentiableOn ℂ (f j) (ball (0 : ℂ) 1) :=
    fun j ↦ ((isHolomorphicSelfMap_def _).mp (hf j)).1
  have hf_maps : ∀ j, MapsTo (f j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun j ↦ ((isHolomorphicSelfMap_def _).mp (hf j)).2
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let ψ₀ : ℂ → ℂ := mobiusInvolution z₀
  have hψ_diff : DifferentiableOn ℂ ψ₀ (ball (0 : ℂ) 1) := differentiableOn_mobiusInvolution hz₀_lt
  have hψ_maps : MapsTo ψ₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_mobiusInvolution_ball hz₀
  have hψ_inv_cl : ∀ w ∈ closedBall (0 : ℂ) 1, ψ₀ (ψ₀ w) = w := fun w hw ↦
    mobiusInvolution_involutive hz₀_lt (mem_closedBall_zero_iff.mp hw)
  have hψ_inner : IsInnerFunction ψ₀ :=
    isInnerFunction_of_continuousOn_closedBall hψ_diff hψ_maps
      (continuousOn_mobiusInvolution_closedBall hz₀_lt)
      fun ζ hζ ↦ mem_unitCircleSet_iff.mpr
        (norm_mobiusInvolution_eq_one hz₀_lt (mem_unitCircleSet_iff.mp hζ))
  have hψ_rad : ∀ ζ ∈ unitCircleSet, innerRadialMap ψ₀ ζ = ψ₀ ζ := fun ζ hζ ↦
    innerRadialMap_of_continuousAt hζ
      (hasDerivAt_mobiusInvolution
        (one_sub_star_mul_ne_zero hz₀_lt (mem_unitCircleSet_iff.mp hζ).le)).continuousAt
  let g : ℕ → ℂ → ℂ := fun m ↦ ψ₀ ∘ f m ∘ ψ₀
  have hg_diff : ∀ m, DifferentiableOn ℂ (g m) (ball (0 : ℂ) 1) := fun m ↦
    hψ_diff.comp ((hf_diff m).comp hψ_diff hψ_maps) ((hf_maps m).comp hψ_maps)
  have hg_maps : ∀ m, MapsTo (g m) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun m ↦
    hψ_maps.comp ((hf_maps m).comp hψ_maps)
  have hg_hol : ∀ m, isHolomorphicSelfMap (g m) := fun m ↦
    (isHolomorphicSelfMap_def _).mpr ⟨hg_diff m, hg_maps m⟩
  have hψ_ucont : UniformContinuousOn ψ₀ (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      (continuousOn_mobiusInvolution_closedBall hz₀_lt)
  have hg_conv : TendstoLocallyUniformlyOn (leftIFS g) (fun _ ↦ (0 : ℂ))
      atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_cpt
    have hK₁_cpt : IsCompact (ψ₀ '' K) :=
      hK_cpt.image_of_continuousOn (hψ_diff.continuousOn.mono hK_sub)
    have hK₁_sub : ψ₀ '' K ⊆ ball (0 : ℂ) 1 :=
      image_subset_iff.mpr fun _ hz ↦ hψ_maps (hK_sub hz)
    have hF_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv _
      hK₁_sub hK₁_cpt
    rw [Metric.tendstoUniformlyOn_iff] at hF_unif ⊢
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hψ_ucont ε hε
    filter_upwards [hF_unif δ hδ_pos] with m hm z hz
    have hconj := leftIFS_conj_mobiusInvolution hz₀ hf_maps m (hK_sub hz)
    change leftIFS g m z = ψ₀ (leftIFS f m (ψ₀ z)) at hconj
    rw [hconj, show (0 : ℂ) = ψ₀ z₀ by simp [ψ₀]]
    have h1 : leftIFS f m (ψ₀ z) ∈ closedBall (0 : ℂ) 1 :=
      ball_subset_closedBall (leftIFS_mapsTo hf_maps m (hψ_maps (hK_sub hz)))
    have h2 : z₀ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz₀
    exact hδ_spec z₀ h2 (leftIFS f m (ψ₀ z)) h1 (hm (ψ₀ z) (mem_image_of_mem _ hz))
  let BadG : ℕ → Set ℂ := fun k ↦
    {ξ | innerRadialMap (g (n k)) ξ ≠ ψ₀ (innerRadialMap (f (n k)) (ψ₀ ξ))}
  have hBadG_null : ∀ k, unitCircleMeasure (BadG k) = 0 := fun k ↦ by
    have hbh_f : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (f (n k)) :=
      ⟨hf_diff (n k), 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hf_maps (n k) hz)).le⟩
    have hae1 := hψ_inner.ae_innerRadialMap_comp hbh_f
    have hbh_fψ : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (f (n k) ∘ ψ₀) :=
      ⟨(hf_diff (n k)).comp hψ_diff hψ_maps, 1, zero_le_one,
       fun _ hz ↦ (mem_ball_zero_iff.mp (hf_maps (n k) (hψ_maps hz))).le⟩
    have hae2 := ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh_fψ
    have hsub : BadG k ⊆ unitCircleSetᶜ ∪
        {ξ | innerRadialMap (f (n k) ∘ ψ₀) ξ ≠
          innerRadialMap (f (n k)) (innerRadialMap ψ₀ ξ)} ∪
        {ξ | ¬ Tendsto (fun r : ℝ ↦ (f (n k) ∘ ψ₀) ((r : ℂ) * ξ))
          (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (f (n k) ∘ ψ₀) ξ))} := by
      intro ξ hbad
      by_cases hξ : ξ ∈ unitCircleSet
      · by_cases hlim : Tendsto (fun r : ℝ ↦ (f (n k) ∘ ψ₀) ((r : ℂ) * ξ))
            (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (f (n k) ∘ ψ₀) ξ))
        · refine Or.inl (Or.inr fun heq ↦ hbad ?_)
          have hnorm_le : ‖innerRadialMap (f (n k) ∘ ψ₀) ξ‖ ≤ 1 :=
            norm_innerRadialMap_le zero_le_one
              (fun z hz ↦ (mem_ball_zero_iff.mp (hf_maps (n k) (hψ_maps hz))).le) ξ
          have hcont : ContinuousWithinAt ψ₀ (closedBall (0 : ℂ) 1)
              (innerRadialMap (f (n k) ∘ ψ₀) ξ) :=
            (continuousOn_mobiusInvolution_closedBall hz₀_lt) _
              (mem_closedBall_zero_iff.mpr hnorm_le)
          have hwithin : Tendsto (fun r : ℝ ↦ (f (n k) ∘ ψ₀) ((r : ℂ) * ξ))
              (𝓝[<] (1 : ℝ))
              (𝓝[closedBall (0 : ℂ) 1] (innerRadialMap (f (n k) ∘ ψ₀) ξ)) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            rw [mem_closedBall_zero_iff]
            refine (mem_ball_zero_iff.mp (hf_maps (n k) (hψ_maps ?_))).le
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
              mem_unitCircleSet_iff.mp hξ, mul_one]
            exact hr.2
          have hcomp : innerRadialMap (ψ₀ ∘ (f (n k) ∘ ψ₀)) ξ =
              ψ₀ (innerRadialMap (f (n k) ∘ ψ₀) ξ) :=
            innerRadialMap_eq_of_tendsto hξ (hcont.tendsto.comp hwithin)
          change innerRadialMap (ψ₀ ∘ (f (n k) ∘ ψ₀)) ξ = _
          rw [hcomp, heq, hψ_rad ξ hξ]
        · exact Or.inr hlim
      · exact Or.inl (Or.inl hξ)
    exact measure_mono_null hsub (measure_union_null
      (measure_union_null (ae_iff.mp ae_mem_unitCircleSet) (ae_iff.mp hae1))
      (ae_iff.mp hae2))
  let E_tilde : ℕ → Set ℂ := fun k ↦ (ψ₀ '' E k) \ toMeasurable unitCircleMeasure (BadG k)
  have himg_eq : ∀ k, ψ₀ '' E k = unitCircleSet ∩ (innerRadialMap ψ₀) ⁻¹' E k := fun k ↦ by
    ext w
    simp only [mem_image, mem_inter_iff, mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨ζ, hζE, rfl⟩
      have hζU := hE_sub k hζE
      have hwU : ψ₀ ζ ∈ unitCircleSet := mem_unitCircleSet_iff.mpr
        (norm_mobiusInvolution_eq_one hz₀_lt (mem_unitCircleSet_iff.mp hζU))
      rw [hψ_rad _ hwU,
        hψ_inv_cl ζ (mem_closedBall_zero_iff.mpr (mem_unitCircleSet_iff.mp hζU).le)]
      exact ⟨hwU, hζE⟩
    · rintro ⟨hwU, hpre⟩
      rw [hψ_rad w hwU] at hpre
      exact ⟨ψ₀ w, hpre,
        hψ_inv_cl w (mem_closedBall_zero_iff.mpr (mem_unitCircleSet_iff.mp hwU).le)⟩
  have hE_tilde_meas : ∀ k, MeasurableSet (E_tilde k) := fun k ↦ by
    dsimp only [E_tilde]
    rw [himg_eq k]
    exact (measurableSet_unitCircleSet.inter (hψ_inner.measurable_innerRadialMap (hE_meas k))).diff
      (measurableSet_toMeasurable unitCircleMeasure (BadG k))
  have hE_tilde_sub : ∀ k, E_tilde k ⊆ unitCircleSet := by
    rintro k _ ⟨⟨ζ, hζE, rfl⟩, _⟩
    exact mem_unitCircleSet_iff.mpr
      (norm_mobiusInvolution_eq_one hz₀_lt (mem_unitCircleSet_iff.mp (hE_sub k hζE)))
  have hE_tilde_lt : ∀ k, ∀ ξ ∈ E_tilde k, ‖innerRadialMap (g (n k)) ξ‖ < 1 := by
    rintro k _ ⟨⟨ζ, hζE, rfl⟩, hnot⟩
    have hζU := hE_sub k hζE
    have hnotBad : ψ₀ ζ ∉ BadG k := fun hb ↦
      hnot (subset_toMeasurable unitCircleMeasure (BadG k) hb)
    simp only [BadG, mem_ofPred_eq, not_ne_iff] at hnotBad
    rw [hnotBad, hψ_inv_cl ζ (mem_closedBall_zero_iff.mpr (mem_unitCircleSet_iff.mp hζU).le)]
    have hrad_lt : ‖innerRadialMap (f (n k)) ζ‖ < 1 := hE_lt k ζ hζE
    exact mem_ball_zero_iff.mp (hψ_maps (mem_ball_zero_iff.mpr hrad_lt))
  have hE_tilde_pos : (0 : ℝ≥0∞) < Filter.limsup (fun k ↦ unitCircleMeasure (E_tilde k)) atTop := by
    let α₀ : ℝ≥0∞ := ENNReal.ofReal ((1 - ‖z₀‖) / (1 + ‖z₀‖))
    have hα₀_pos : 0 < α₀ := ENNReal.ofReal_pos.mpr
      (div_pos (sub_pos.mpr hz₀_lt) (by linarith [norm_nonneg z₀]))
    have hle_k : ∀ k, α₀ * unitCircleMeasure (E k) ≤ unitCircleMeasure (E_tilde k) := fun k ↦ by
      have hdiff0 : unitCircleMeasure ((ψ₀ '' E k) \ E_tilde k) = 0 := by
        refine measure_mono_null (fun ξ hξ ↦ ?_)
          ((measure_toMeasurable (BadG k)).trans (hBadG_null k))
        simp only [E_tilde, Set.mem_sdiff, not_and, not_not] at hξ
        exact hξ.2 hξ.1
      have hadd := measure_inter_add_sdiff (s := ψ₀ '' E k) (t := E_tilde k)
        (μ := unitCircleMeasure) (hE_tilde_meas k)
      rw [inter_eq_self_of_subset_right sdiff_subset, hdiff0, add_zero] at hadd
      dsimp only [E_tilde]
      rw [hadd, himg_eq k]
      have hae_eq : unitCircleMeasure (unitCircleSet ∩ (innerRadialMap ψ₀) ⁻¹' E k) =
          unitCircleMeasure ((innerRadialMap ψ₀) ⁻¹' E k) := by
        have hd0 : unitCircleMeasure ((innerRadialMap ψ₀) ⁻¹' E k \ unitCircleSet) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp ae_mem_unitCircleSet)
        have ha := measure_inter_add_sdiff (s := (innerRadialMap ψ₀) ⁻¹' E k)
          (t := unitCircleSet) (μ := unitCircleMeasure) measurableSet_unitCircleSet
        rw [hd0, add_zero, inter_comm] at ha
        exact ha
      rw [hae_eq, ← Measure.map_apply hψ_inner.measurable_innerRadialMap (hE_meas k),
        hψ_inner.map_innerRadialMap_unitCircleMeasure]
      change ENNReal.ofReal ((1 - ‖z₀‖) / (1 + ‖z₀‖)) * unitCircleMeasure (E k) ≤
        diskHarmonicMeasure (ψ₀ 0) (E k)
      rw [show ψ₀ 0 = z₀ by simp [ψ₀]]
      exact mul_unitCircleMeasure_le_diskHarmonicMeasure hz₀ (hE_meas k)
    have hmul_lim : α₀ * Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop ≤
        Filter.limsup (fun k ↦ unitCircleMeasure (E_tilde k)) atTop := by
      have hne_top : α₀ ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
        ENNReal.mul_iInf (fun h ↦ absurd h hne_top)]
      refine iInf_mono fun n ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_mono fun m ↦ ?_
      rw [ENNReal.mul_iSup]
      exact iSup_mono fun _ ↦ hle_k m
    exact (ENNReal.mul_pos hα₀_pos.ne' hE_pos.ne').trans_le hmul_lim
  have hg_ae := ae_tendsto_innerRadialMap_leftIFS_zero hg_hol hg_conv hn_mono
    hE_tilde_meas hE_tilde_sub hE_tilde_lt hE_tilde_pos
  have hf_ae_pre : ∀ᵐ ζ ∂unitCircleMeasure,
      Tendsto (fun m ↦ innerRadialMap (leftIFS g m) (innerRadialMap ψ₀ ζ)) atTop (𝓝 (0 : ℂ)) := by
    let BadConv := toMeasurable unitCircleMeasure
      {ξ | ¬ Tendsto (fun m ↦ innerRadialMap (leftIFS g m) ξ) atTop (𝓝 (0 : ℂ))}
    have hBadConv_null : unitCircleMeasure BadConv = 0 :=
      (measure_toMeasurable _).trans (ae_iff.mp hg_ae)
    have hPre_null : unitCircleMeasure ((innerRadialMap ψ₀) ⁻¹' BadConv) = 0 :=
      (hψ_inner.isNonsingular_innerRadialMap.2 BadConv (measurableSet_toMeasurable _ _)).mpr
        hBadConv_null
    rw [ae_iff]
    refine measure_mono_null (fun ζ hζ_not ↦ ?_) hPre_null
    exact subset_toMeasurable unitCircleMeasure _ hζ_not
  have hae_conj_all : ∀ᵐ ζ ∂unitCircleMeasure, ∀ m : ℕ,
      innerRadialMap (leftIFS f m) ζ = ψ₀ (innerRadialMap (leftIFS g m) (innerRadialMap ψ₀ ζ)) := by
    rw [ae_all_iff]
    intro m
    have hbh_gm : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (leftIFS g m) :=
      ⟨leftIFS_differentiableOn hg_diff hg_maps m, 1, zero_le_one,
       fun _ hz ↦ (mem_ball_zero_iff.mp (leftIFS_mapsTo hg_maps m hz)).le⟩
    have hae1 := hψ_inner.ae_innerRadialMap_comp hbh_gm
    have hbh_gmψ : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (leftIFS g m ∘ ψ₀) :=
      ⟨hbh_gm.1.comp hψ_diff hψ_maps, 1, zero_le_one,
       fun _ hz ↦ (mem_ball_zero_iff.mp (leftIFS_mapsTo hg_maps m (hψ_maps hz))).le⟩
    have hae2 := ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh_gmψ
    filter_upwards [ae_mem_unitCircleSet, hae1, hae2] with ζ hζ heq1 hlim2
    have hcongr_ball : EqOn (leftIFS f m) (ψ₀ ∘ (leftIFS g m ∘ ψ₀)) (ball (0 : ℂ) 1) := by
      intro z hz
      simp only [Function.comp_apply]
      have h1 := leftIFS_conj_mobiusInvolution hz₀ hf_maps m (hψ_maps hz)
      change leftIFS g m (ψ₀ z) = ψ₀ (leftIFS f m (ψ₀ (ψ₀ z))) at h1
      rw [h1, hψ_inv_cl z (ball_subset_closedBall hz),
        hψ_inv_cl _ (ball_subset_closedBall (leftIFS_mapsTo hf_maps m hz))]
    have hnorm_le : ‖innerRadialMap (leftIFS g m ∘ ψ₀) ζ‖ ≤ 1 :=
      norm_innerRadialMap_le zero_le_one
        (fun z hz ↦ (mem_ball_zero_iff.mp (leftIFS_mapsTo hg_maps m (hψ_maps hz))).le) ζ
    have hcont : ContinuousWithinAt ψ₀ (closedBall (0 : ℂ) 1)
        (innerRadialMap (leftIFS g m ∘ ψ₀) ζ) :=
      (continuousOn_mobiusInvolution_closedBall hz₀_lt) _ (mem_closedBall_zero_iff.mpr hnorm_le)
    have hwithin : Tendsto (fun r : ℝ ↦ (leftIFS g m ∘ ψ₀) ((r : ℂ) * ζ))
        (𝓝[<] (1 : ℝ))
        (𝓝[closedBall (0 : ℂ) 1] (innerRadialMap (leftIFS g m ∘ ψ₀) ζ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim2 ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [mem_closedBall_zero_iff]
      refine (mem_ball_zero_iff.mp (leftIFS_mapsTo hg_maps m (hψ_maps ?_))).le
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        mem_unitCircleSet_iff.mp hζ, mul_one]
      exact hr.2
    have hcomp_eq : innerRadialMap (ψ₀ ∘ (leftIFS g m ∘ ψ₀)) ζ =
        ψ₀ (innerRadialMap (leftIFS g m ∘ ψ₀) ζ) :=
      innerRadialMap_eq_of_tendsto hζ (hcont.tendsto.comp hwithin)
    rw [innerRadialMap_congr_ball hcongr_ball, hcomp_eq, heq1, Function.comp_apply]
  have hψ0_cont : ContinuousAt ψ₀ 0 :=
    (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousAt
  filter_upwards [hf_ae_pre, hae_conj_all] with ζ hlim_g hconj_m
  have hlim_ψ : Tendsto (fun m ↦ ψ₀ (innerRadialMap (leftIFS g m) (innerRadialMap ψ₀ ζ)))
      atTop (𝓝 (ψ₀ 0)) := hψ0_cont.tendsto.comp hlim_g
  rw [show ψ₀ 0 = z₀ by simp [ψ₀]] at hlim_ψ
  exact hlim_ψ.congr fun m ↦ (hconj_m m).symm

/-! ### 4. Non-Vacuity Witness for `Theorem \ref{mainprop}` -/

/-- **Non-vacuity witness for `Theorem \ref{mainprop}`**: the constant sequence
`f m z = 1 / 4 + z / 2` satisfies all hypotheses of `mainprop` with interior attracting fixed
point `z₀ = 1 / 2 ≠ 0`, `n k = k`, and `E k = Complex.unitCircleSet` (where
`|f*(ζ)| ≤ 3 / 4 < 1` everywhere on `unitCircleSet`), and its boundary iterates converge
almost everywhere to `1 / 2`. -/
theorem mainprop_nonvacuity_witness :
    let f : ℕ → ℂ → ℂ := fun _ z ↦ 1 / 4 + z / 2
    let z₀ : ℂ := 1 / 2
    (∀ m, isHolomorphicSelfMap (f m)) ∧
    z₀ ∈ ball (0 : ℂ) 1 ∧
    TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ z₀) atTop (ball (0 : ℂ) 1) ∧
    (∀ k, ∀ ζ ∈ unitCircleSet, ‖innerRadialMap (f k) ζ‖ < 1) ∧
    ((0 : ℝ≥0∞) < Filter.limsup (fun _ : ℕ ↦ unitCircleMeasure unitCircleSet) atTop) ∧
    ∀ᵐ ζ ∂unitCircleMeasure,
      Tendsto (fun m ↦ innerRadialMap (leftIFS f m) ζ) atTop (𝓝 z₀) := by
  dsimp only
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let f : ℕ → ℂ → ℂ := fun _ z ↦ 1 / 4 + z / 2
  let z₀ : ℂ := 1 / 2
  have hf : ∀ m, isHolomorphicSelfMap (f m) := fun _ ↦
    (isHolomorphicSelfMap_def _).mpr
      ⟨(differentiableOn_const _).add (differentiableOn_id.div_const 2), fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz ⊢
        calc ‖(1 / 4 : ℂ) + z / 2‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖z / 2‖ := norm_add_le _ _
          _ = 1 / 4 + ‖z‖ / 2 := by rw [norm_div]; norm_num
          _ < 1 := by linarith⟩
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [z₀]
  have hfz₀ : f 0 z₀ = z₀ := by dsimp [f, z₀]; ring
  have hnot_bij : ¬ BijOn (f 0) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun hbij ↦ by
    have h34_mem : -(3 / 4 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    obtain ⟨w, hwB, hfw⟩ := hbij.2.2 h34_mem
    dsimp [f] at hfw
    have hw_eq : w = -2 := by linear_combination 2 * hfw
    rw [mem_ball_zero_iff, hw_eq] at hwB
    norm_num at hwB
  have hconv : TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ z₀) atTop (ball (0 : ℂ) 1) := by
    refine stability_leftIFS (hf 0) hz₀ hfz₀ hnot_bij hf ?_
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro _ _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ ↦ by dsimp [f]; simpa using hε
  have hE_lt : ∀ k, ∀ ζ ∈ unitCircleSet, ‖innerRadialMap (f k) ζ‖ < 1 := by
    intro k ζ hζ
    have hcont : ContinuousAt (f k) ζ :=
      ((differentiable_const (1 / 4 : ℂ)).add (differentiable_id.div_const 2)).continuous
        |>.continuousAt
    rw [innerRadialMap_of_continuousAt hζ hcont]
    dsimp [f]
    calc ‖(1 / 4 : ℂ) + ζ / 2‖ ≤ ‖(1 / 4 : ℂ)‖ + ‖ζ / 2‖ := norm_add_le _ _
      _ = 1 / 4 + ‖ζ‖ / 2 := by rw [norm_div]; norm_num
      _ < 1 := by rw [mem_unitCircleSet_iff.mp hζ]; norm_num
  have hmeas_univ : unitCircleMeasure unitCircleSet = 1 := by
    have hcompl : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
    have hadd := measure_add_measure_compl measurableSet_unitCircleSet (μ := unitCircleMeasure)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hE_pos : (0 : ℝ≥0∞) < Filter.limsup (fun _ : ℕ ↦ unitCircleMeasure unitCircleSet) atTop := by
    simp [hmeas_univ]
  exact ⟨hf, hz₀, hconv, hE_lt, hE_pos,
    mainprop hf hz₀ hconv strictMono_id (fun _ ↦ measurableSet_unitCircleSet)
      (fun _ ↦ Subset.rfl) hE_lt hE_pos⟩

end Papers.arxiv_2507_16358
