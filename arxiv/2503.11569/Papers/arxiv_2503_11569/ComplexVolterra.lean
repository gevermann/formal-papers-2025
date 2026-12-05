module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2503_11569.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Holomorphic Complex Volterra Primitives and Operators on $\mathbf{HC}(\mathscr{D})$

This module establishes the complex-analytic properties of the midpoint-split Volterra line
integral `complexVolterraIntegral` on admissible strip-image domains $\mathscr{D} \subseteq
\mathbb{C}$ and constructs the continuous linear Volterra, Fredholm, and real-interval restriction
operators on $\mathbf{HC}(\mathscr{D})$ needed in Section 6.2 of Okayama (`arXiv:2503.11569v3`).

## Main declarations

* `Papers.arxiv_2503_11569.segIntegral_midpoint_eq`,
  `Papers.arxiv_2503_11569.complexVolterraIntegral_of_re_ge`,
  `Papers.arxiv_2503_11569.continuousOn_complexVolterraIntegral`,
  `Papers.arxiv_2503_11569.hasDerivAt_complexVolterraIntegral`,
  `Papers.arxiv_2503_11569.isMemHC_complexVolterraIntegral`,
  `Papers.arxiv_2503_11569.complexVolterraIntegral_ofReal_eq`.
* `Papers.arxiv_2503_11569.exists_diam_closure`,
  `Papers.arxiv_2503_11569.norm_complexVolterraIntegral_le`,
  `Papers.arxiv_2503_11569.complexVolterraIntegral_add`,
  `Papers.arxiv_2503_11569.complexVolterraIntegral_sub`.
* `Papers.arxiv_2503_11569.restrictIccCLM`, `Papers.arxiv_2503_11569.volterraHCCLM`,
  `Papers.arxiv_2503_11569.fredholmHCCLM`,
  `Papers.arxiv_2503_11569.IsUniformKernelHC.continuousOn_Icc_prod`,
  `Papers.arxiv_2503_11569.restrictIccCLM_volterraHCCLM`,
  `Papers.arxiv_2503_11569.restrictIccCLM_fredholmHCCLM`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 6.2
(`\label{sec:regularity}`, lines 1257–1329): complex Volterra and Fredholm operators on
$\mathbf{HC}(\mathscr{D})$ and restriction compatibility with $C([a, b], \mathbb{C})$.

-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-! ### 1. Cauchy Taylor Estimates and Holomorphic Primitive for `complexVolterraIntegral` -/

private lemma continuous_segMap (z₁ z₂ : ℂ) :
    Continuous (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * z₁ + (s : ℂ) * z₂) :=
  ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
    (Complex.continuous_ofReal.mul continuous_const)

private lemma uniform_taylor_first_order {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z₀ : ℂ} {r K : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ (2 * r) ⊆ U)
    (hbound : ∀ ζ ∈ Metric.closedBall z₀ (2 * r), ‖f ζ‖ ≤ K) :
    (∀ ζ ∈ Metric.closedBall z₀ r, ‖deriv f ζ‖ ≤ K / r) ∧
      ∀ z ∈ Metric.ball z₀ (r / 2),
        ‖f z - f z₀ - deriv f z₀ * (z - z₀)‖ ≤ (2 * K / r ^ 2) * ‖z - z₀‖ ^ 2 := by
  have hK0 : 0 ≤ K := (norm_nonneg (f z₀)).trans
    (hbound z₀ (Metric.mem_closedBall_self (by positivity)))
  have hd1 : ∀ ζ ∈ Metric.closedBall z₀ r, ‖deriv f ζ‖ ≤ K / r := fun ζ hζ ↦ by
    have hsub : Metric.closedBall ζ r ⊆ U := fun w hw ↦ hball (by
      rw [Metric.mem_closedBall] at hw hζ ⊢; linarith [dist_triangle w ζ z₀])
    rw [← Complex.cderiv_eq_deriv hU hf hr hsub]
    exact Complex.norm_cderiv_le hr fun w hw ↦ hbound w (by
      have hwc := Metric.sphere_subset_closedBall hw
      rw [Metric.mem_closedBall] at hwc hζ ⊢; linarith [dist_triangle w ζ z₀])
  refine ⟨hd1, fun z hz ↦ ?_⟩
  have hdf : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hd2 : ∀ ζ ∈ Metric.ball z₀ (r / 2), ‖deriv (deriv f) ζ‖ ≤ 2 * K / r ^ 2 := fun ζ hζ ↦ by
    have hsub : Metric.closedBall ζ (r / 2) ⊆ Metric.closedBall z₀ r := fun w hw ↦ by
      rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hζ
      linarith [dist_triangle w ζ z₀]
    rw [← Complex.cderiv_eq_deriv hU hdf (half_pos hr) (hsub.trans fun w hw ↦
      hball (Metric.closedBall_subset_closedBall (by linarith) hw))]
    exact (Complex.norm_cderiv_le (half_pos hr) (M := K / r) fun w hw ↦
      hd1 w (hsub (Metric.sphere_subset_closedBall hw))).trans_eq
      (by have hr0 : r ≠ 0 := hr.ne'; field_simp [hr0])
  set ρ : ℝ := ‖z - z₀‖
  have hρ_lt : ρ < r / 2 := by simpa [ρ, dist_eq_norm] using hz
  have hsub_ρ : Metric.closedBall z₀ ρ ⊆ Metric.ball z₀ (r / 2) := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]; linarith
  have hd_diff : ∀ ζ ∈ Metric.closedBall z₀ ρ,
      ‖deriv f ζ - deriv f z₀‖ ≤ (2 * K / r ^ 2) * ρ := fun ζ hζ ↦
    (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (s := Metric.ball z₀ (r / 2)) (x := z₀)
      (y := ζ) (fun w hw ↦ hdf.differentiableAt (hU.mem_nhds (hball
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
          hw))))
      hd2 (convex_ball z₀ (r / 2)) (Metric.mem_ball_self (half_pos hr)) (hsub_ρ hζ)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hζ) (by positivity))
  let φ : ℂ → ℂ := fun ζ ↦ f ζ - deriv f z₀ * (ζ - z₀)
  have hφ_diff : ∀ ζ ∈ Metric.closedBall z₀ ρ, HasDerivAt φ (deriv f ζ - deriv f z₀) ζ :=
    fun ζ hζ ↦ by
      have hζU : ζ ∈ U := hball (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) (hsub_ρ hζ))
      have hlin : HasDerivAt (fun w : ℂ ↦ deriv f z₀ * (w - z₀)) (deriv f z₀) ζ := by
        simpa [mul_one] using ((hasDerivAt_id ζ).sub_const z₀).const_mul (deriv f z₀)
      exact (hf.differentiableAt (hU.mem_nhds hζU)).hasDerivAt.sub hlin
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (s := Metric.closedBall z₀ ρ) (x := z₀) (y := z) (fun ζ hζ ↦ (hφ_diff ζ hζ).differentiableAt)
    (fun ζ hζ ↦ by rw [(hφ_diff ζ hζ).deriv]; exact hd_diff ζ hζ) (convex_closedBall z₀ ρ)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm, ρ])
  have hφ_sub : φ z - φ z₀ = f z - f z₀ - deriv f z₀ * (z - z₀) := by dsimp [φ]; ring
  rw [← hφ_sub]; exact hmv.trans_eq (by dsimp [ρ]; ring)

private lemma hasDerivAt_of_quadratic_remainder {f : ℂ → ℂ} {z₀ f' : ℂ} {r C : ℝ} (hr : 0 < r)
    (hrem : ∀ z ∈ Metric.ball z₀ r, ‖f z - f z₀ - (z - z₀) * f'‖ ≤ C * ‖z - z₀‖ ^ 2) :
    HasDerivAt f f' z₀ := by
  rw [hasDerivAt_iff_tendsto]
  have h0 : Tendsto (fun z : ℂ ↦ ‖z - z₀‖) (𝓝 z₀) (𝓝 0) := by
    simpa using
      ((continuous_id.sub (continuous_const : Continuous fun _ : ℂ ↦ z₀)).norm).tendsto z₀
  refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using h0.const_mul C)
  filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
    smul_eq_mul]
  by_cases hzz : z = z₀
  · subst hzz; simp
  · have hpos : 0 < ‖z - z₀‖ := norm_sub_pos_iff.mpr hzz
    exact (mul_le_mul_of_nonneg_left (hrem z hz) (inv_nonneg.mpr hpos.le)).trans_eq
      (by have hne : ‖z - z₀‖ ≠ 0 := hpos.ne'; field_simp [hne])

/-- Positive diameter upper bound on `closure D` for any bounded set `D ⊆ ℂ`. -/
theorem exists_diam_closure {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) :
    ∃ L > 0, ∀ z₁ ∈ closure D, ∀ z₂ ∈ closure D, ‖z₁ - z₂‖ ≤ L := by
  obtain ⟨C, hC⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn continuousOn_id
  refine ⟨2 * max C 0 + 1, by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h1 : ‖z₁‖ ≤ max C 0 := (hC z₁ hz₁).trans (le_max_left C 0)
  have h2 : ‖z₂‖ ≤ max C 0 := (hC z₂ hz₂).trans (le_max_left C 0)
  linarith [norm_sub_le z₁ z₂]

private lemma continuousOn_param_segIntegral {K S : Set ℂ} (hK : IsCompact K) (hSK : S ⊆ K)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) {G : ℂ → ℂ → ℂ} (hG : ContinuousOn (Function.uncurry G) (K ×ˢ K))
    (hseg : ∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z ∈ K) :
    ContinuousOn (fun z ↦ segIntegral z₀ z (G z)) S := by
  have hK_prod : IsCompact (K ×ˢ K) := hK.prod hK
  have huc := hK_prod.uniformContinuousOn_of_continuous hG
  obtain ⟨C, hC⟩ := hK_prod.exists_bound_of_continuousOn hG
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let M : ℝ := max C 0 + 1
  let L : ℝ := 2 * max R 0 + 1
  have hM : 0 < M := by positivity
  have hL : 0 < L := by positivity
  rw [Metric.continuousOn_iff]
  intro z₁ hz₁ ε hε
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * L))
    (div_pos hε (mul_pos zero_lt_two hL))
  refine ⟨min δ₁ (ε / (2 * M)), lt_min hδ₁ (div_pos hε (mul_pos zero_lt_two hM)),
    fun z₂ hz₂ hdist ↦ ?_⟩
  have hcont_s : ∀ z ∈ S, ContinuousOn
      (fun s : ℝ ↦ G z (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z) * (z - z₀)) (Set.Icc 0 1) :=
    fun z hz ↦ (hG.comp (continuousOn_const.prodMk (continuous_segMap z₀ z).continuousOn)
      fun s hs ↦ ⟨hSK hz, hseg z hz s hs⟩).mul continuousOn_const
  have hi₁ := ((hcont_s z₁ hz₁).mono
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hi₂ := ((hcont_s z₂ hz₂).mono
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)])).intervalIntegrable
    (μ := MeasureTheory.volume)
  rw [dist_eq_norm, segIntegral_def, segIntegral_def, ← intervalIntegral.integral_sub hi₂ hi₁]
  have hlen : ‖z₂ - z₀‖ < L := by
    have h1 : ‖z₂‖ ≤ max R 0 := (hR z₂ (hSK hz₂)).trans (le_max_left R 0)
    have h2 : ‖z₀‖ ≤ max R 0 := (hR z₀ hz₀).trans (le_max_left R 0)
    dsimp [L]; linarith [norm_sub_le z₂ z₀]
  have hb : ‖∫ s in (0 : ℝ)..1,
      (G z₂ (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z₂) * (z₂ - z₀) -
        G z₁ (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z₁) * (z₁ - z₀))‖ ≤
      (ε / (2 * L) * L + M * dist z₂ z₁) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact uIoc_subset_uIcc hs
    set w₂ : ℂ := ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z₂
    set w₁ : ℂ := ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z₁
    have hw_split : G z₂ w₂ * (z₂ - z₀) - G z₁ w₁ * (z₁ - z₀) =
        (G z₂ w₂ - G z₁ w₁) * (z₂ - z₀) + G z₁ w₁ * (z₂ - z₁) := by ring
    rw [hw_split]
    have hpair : dist (z₂, w₂) (z₁, w₁) < δ₁ := by
      have hw_sub : w₂ - w₁ = (s : ℂ) * (z₂ - z₁) := by dsimp [w₂, w₁]; ring
      have hw_le : dist w₂ w₁ ≤ dist z₂ z₁ := by
        rw [dist_eq_norm, dist_eq_norm, hw_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hsIcc.1]
        exact (mul_le_mul_of_nonneg_right hsIcc.2 (norm_nonneg _)).trans_eq (one_mul _)
      have hd1 : dist z₂ z₁ < δ₁ := hdist.trans_le (min_le_left _ _)
      exact max_lt hd1 (hw_le.trans_lt hd1)
    have hg_diff : ‖G z₂ w₂ - G z₁ w₁‖ ≤ ε / (2 * L) := by
      rw [← dist_eq_norm]
      exact (huc_δ (z₂, w₂) ⟨hSK hz₂, hseg z₂ hz₂ s hsIcc⟩
        (z₁, w₁) ⟨hSK hz₁, hseg z₁ hz₁ s hsIcc⟩ hpair).le
    have hg1_le : ‖G z₁ w₁‖ ≤ M := by
      have hc1 : ‖G z₁ w₁‖ ≤ max C 0 :=
        (hC (z₁, w₁) ⟨hSK hz₁, hseg z₁ hz₁ s hsIcc⟩).trans (le_max_left C 0)
      dsimp [M]; linarith
    calc ‖(G z₂ w₂ - G z₁ w₁) * (z₂ - z₀) + G z₁ w₁ * (z₂ - z₁)‖
        ≤ ‖G z₂ w₂ - G z₁ w₁‖ * ‖z₂ - z₀‖ + ‖G z₁ w₁‖ * ‖z₂ - z₁‖ := by
          simpa [norm_mul] using norm_add_le ((G z₂ w₂ - G z₁ w₁) * (z₂ - z₀)) (G z₁ w₁ * (z₂ - z₁))
      _ ≤ ε / (2 * L) * L + M * dist z₂ z₁ := add_le_add
          (mul_le_mul hg_diff hlen.le (norm_nonneg _) (by positivity))
          (by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hg1_le (norm_nonneg _))
  have hd2 : M * dist z₂ z₁ < ε / 2 :=
    (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM).trans_eq
      (by have hne : M ≠ 0 := hM.ne'; field_simp [hne])
  have hd1 : ε / (2 * L) * L = ε / 2 := by have hne : L ≠ 0 := hL.ne'; field_simp [hne]
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one, hd1] at hb; linarith

private lemma continuousOn_segIntegral {K S : Set ℂ} (hK : IsCompact K) (hSK : S ⊆ K)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) {g : ℂ → ℂ} (hg : ContinuousOn g K)
    (hseg : ∀ z ∈ S, ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * z ∈ K) :
    ContinuousOn (fun z ↦ segIntegral z₀ z g) S :=
  continuousOn_param_segIntegral hK hSK hz₀ (G := fun _ w ↦ g w)
    (hg.comp continuous_snd.continuousOn fun _ hp ↦ hp.2) hseg

private lemma hasDerivAt_truncSegIntegral_pt {D : Set ℂ} (hD : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {z₀ w₀ : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hseg : ∀ s ∈ Set.Icc ε 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w₀ ∈ D)
    {g : ℂ → ℂ} (hg : IsMemHC D g) :
    HasDerivAt (fun w ↦ ∫ s in ε..1, g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀))
      (g w₀ - (ε : ℂ) * g (((1 - ε : ℝ) : ℂ) * z₀ + (ε : ℂ) * w₀)) w₀ := by
  let γ : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w₀
  have hγ_cont : Continuous γ := continuous_segMap z₀ w₀
  have hK_sub : γ '' Set.Icc ε 1 ⊆ D := by rintro _ ⟨s, hs, rfl⟩; exact hseg s hs
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image hγ_cont).exists_cthickening_subset_open hD hK_sub
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  obtain ⟨C, hC⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  let M : ℝ := max C 0
  have hM : ∀ ζ ∈ closure D, ‖g ζ‖ ≤ M := fun ζ hζ ↦ (hC ζ hζ).trans (le_max_left C 0)
  have hball_seg : ∀ s ∈ Set.Icc ε 1, Metric.closedBall (γ s) (2 * r) ⊆ D := fun s hs ζ hζ ↦ by
    have hγs : γ s ∈ γ '' Set.Icc ε 1 := ⟨s, hs, rfl⟩
    exact hthick (Metric.closedBall_subset_cthickening hγs δ
      (Metric.closedBall_subset_closedBall (by dsimp [r]; linarith) hζ))
  let G' : ℝ → ℂ := fun s ↦ deriv g (γ s) * (s : ℂ) * (w₀ - z₀) + g (γ s)
  have hG'_cont : ContinuousOn G' (Set.Icc ε 1) :=
    (((hg.differentiableOn.deriv hD).continuousOn.comp hγ_cont.continuousOn
      fun s hs ↦ hK_sub ⟨s, hs, rfl⟩).mul Complex.continuous_ofReal.continuousOn |>.mul
      continuousOn_const).add (hg.continuousOn.comp hγ_cont.continuousOn
      fun s hs ↦ subset_closure (hK_sub ⟨s, hs, rfl⟩))
  have hG'_int : IntervalIntegrable G' MeasureTheory.volume ε 1 :=
    (hG'_cont.mono (by rw [uIcc_of_le hε1.le])).intervalIntegrable
  have hftc : ∫ s in ε..1, G' s = g w₀ - (ε : ℂ) * g (γ ε) := by
    have hprim : ∀ s ∈ Set.uIcc ε 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g (γ t)) (G' s) s :=
      fun s hs ↦ by
        have hsIcc : s ∈ Set.Icc ε 1 := by rwa [uIcc_of_le hε1.le] at hs
        have hγ_deriv : HasDerivAt γ (w₀ - z₀) s := by
          have h1 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * z₀) ((-1 : ℂ) * z₀) s := by
            simpa using
              (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).ofReal_comp).mul_const z₀
          have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w₀) (1 * w₀) s := by
            simpa using ((hasDerivAt_id s).ofReal_comp).mul_const w₀
          convert h1.add h2 using 1; ring
        have hg_deriv : HasDerivAt g (deriv g (γ s)) (γ s) :=
          (hg.differentiableOn.differentiableAt (hD.mem_nhds (hK_sub ⟨s, hsIcc, rfl⟩))).hasDerivAt
        convert ((hasDerivAt_id s).ofReal_comp).mul (hg_deriv.scomp s hγ_deriv) using 1
        · rfl
        · dsimp [G']; simp; ring
    have hγ1 : γ 1 = w₀ := by simp [γ]
    simpa [hγ1] using intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hG'_int
  rw [← hftc]
  let B : ℝ := (2 * M / r ^ 2) * (‖w₀ - z₀‖ + r / 2) + M / r
  refine hasDerivAt_of_quadratic_remainder (half_pos hr) (C := B) fun w hw ↦ ?_
  have hz_ball : ∀ s ∈ Set.Icc ε 1,
      ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w ∈ Metric.ball (γ s) (r / 2) := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) - γ s = (s : ℂ) * (w - w₀) := by
      dsimp [γ]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hε0.le.trans hs.1)]
    have hww : ‖w - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    calc s * ‖w - w₀‖ ≤ 1 * ‖w - w₀‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < r / 2 := by simpa using hww
  have hint_seg : ∀ ζ : ℂ,
      (∀ s ∈ Set.Icc ε 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * ζ ∈ closure D) →
      IntervalIntegrable (fun s : ℝ ↦ g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * ζ) * (ζ - z₀))
        MeasureTheory.volume ε 1 := fun ζ hζ ↦
    (((hg.continuousOn.comp (continuous_segMap z₀ ζ).continuousOn hζ).mul
      continuousOn_const).mono (by rw [uIcc_of_le hε1.le])).intervalIntegrable
  have hint_w := hint_seg w fun s hs ↦ subset_closure (hball_seg s hs
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
      (hz_ball s hs)))
  have hint_w0 := hint_seg w₀ fun s hs ↦ subset_closure (hK_sub ⟨s, hs, rfl⟩)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_w hint_w0,
    ← intervalIntegral.integral_sub (hint_w.sub hint_w0) (hG'_int.const_mul (w - w₀))]
  have hb : ‖∫ s in ε..1, (g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀) -
      g (γ s) * (w₀ - z₀) - (w - w₀) * G' s)‖ ≤ (B * ‖w - w₀‖ ^ 2) * |(1 : ℝ) - ε| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hsIcc : s ∈ Set.Icc ε 1 := by rw [← uIcc_of_le hε1.le]; exact uIoc_subset_uIcc hs
    have hs0 : 0 ≤ s := hε0.le.trans hsIcc.1
    set z_s : ℂ := ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w
    have hdiff_s : z_s - γ s = (s : ℂ) * (w - w₀) := by dsimp [z_s, γ]; ring
    have hnorm_s : ‖z_s - γ s‖ = s * ‖w - w₀‖ := by
      rw [hdiff_s, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    have htay := uniform_taylor_first_order hD hg.differentiableOn hr (hball_seg s hsIcc)
      (fun ζ hζ ↦ hM ζ (subset_closure (hball_seg s hsIcc hζ)))
    have hident : g z_s * (w - z₀) - g (γ s) * (w₀ - z₀) - (w - w₀) * G' s =
        (g z_s - g (γ s) - deriv g (γ s) * (z_s - γ s)) * (w - z₀) +
          deriv g (γ s) * (s : ℂ) * (w - w₀) ^ 2 := by rw [hdiff_s]; dsimp [G']; ring
    rw [hident]
    have hnorm_w : ‖w - z₀‖ ≤ ‖w₀ - z₀‖ + r / 2 := by
      have hww : ‖w - w₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      linarith [show ‖w - z₀‖ ≤ ‖w - w₀‖ + ‖w₀ - z₀‖ by simpa using norm_add_le (w - w₀) (w₀ - z₀)]
    have hs_sq : ‖z_s - γ s‖ ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
      rw [hnorm_s, mul_pow]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [hs0, hsIcc.2] : s ^ 2 ≤ 1)
        (sq_nonneg _)).trans_eq (one_mul _)
    have hterm1 : ‖(g z_s - g (γ s) - deriv g (γ s) * (z_s - γ s)) * (w - z₀)‖ ≤
        ((2 * M / r ^ 2) * (‖w₀ - z₀‖ + r / 2)) * ‖w - w₀‖ ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul (htay.2 z_s (hz_ball s hsIcc)) hnorm_w (norm_nonneg _)
        (by positivity)).trans ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs_sq (by positivity)) (by positivity)).trans_eq (by ring))
    have hterm2 : ‖deriv g (γ s) * (s : ℂ) * (w - w₀) ^ 2‖ ≤ (M / r) * ‖w - w₀‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, norm_pow]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (htay.1 (γ s) (Metric.mem_closedBall_self hr.le)) hsIcc.2 hs0
          (by positivity)) (sq_nonneg _)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by dsimp [B]; ring)
  have hlen : |(1 : ℝ) - ε| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hε1.le)]; linarith
  exact hb.trans ((mul_le_mul_of_nonneg_left hlen (by dsimp [B]; positivity)).trans_eq (mul_one _))

private lemma tendsto_truncSegIntegral {D : Set ℂ} (hD_bdd : Bornology.IsBounded D) {z₀ w : ℂ}
    (hz₀ : z₀ ∈ closure D)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w ∈ closure D)
    {g : ℂ → ℂ} (hg : ContinuousOn g (closure D)) :
    Tendsto (fun n : ℕ ↦
      ∫ s in (1 / ((n : ℝ) + 2))..1, g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀))
      atTop (𝓝 (segIntegral z₀ w g)) := by
  obtain ⟨C, hC⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hg
  obtain ⟨L, _, hdiam⟩ := exists_diam_closure hD_bdd
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hM : ∀ ζ ∈ closure D, ‖g ζ‖ ≤ M := fun ζ hζ ↦ (hC ζ hζ).trans (le_max_left C 0)
  have hw_cl : w ∈ closure D := by simpa using hseg 1 (right_mem_Icc.mpr zero_le_one)
  have hcont : ContinuousOn
      (fun s : ℝ ↦ g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀)) (Set.Icc 0 1) :=
    (hg.comp (continuous_segMap z₀ w).continuousOn hseg).mul continuousOn_const
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ (M * L) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  have hε1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hi1 := (hcont.mono (uIcc_of_le hε0.le ▸ Icc_subset_Icc_right hε1.le)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hi2 := (hcont.mono (uIcc_of_le hε1.le ▸ Icc_subset_Icc_left hε0.le)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hsub :
      (∫ s in (1 / ((n : ℝ) + 2))..1, g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀)) -
        segIntegral z₀ w g =
      -(∫ s in (0 : ℝ)..(1 / ((n : ℝ) + 2)),
        g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀)) := by
    rw [segIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  rw [hsub, norm_neg]
  have hb : ‖∫ s in (0 : ℝ)..(1 / ((n : ℝ) + 2)),
      g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w) * (w - z₀)‖ ≤
      (M * L) * |1 / ((n : ℝ) + 2) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 :=
        Icc_subset_Icc_right hε1.le ((uIcc_of_le hε0.le) ▸ uIoc_subset_uIcc hs)
      rw [norm_mul]
      exact mul_le_mul (hM _ (hseg s hsIcc)) (hdiam w hw_cl z₀ hz₀) (norm_nonneg _) hM0
  exact hb.trans_eq (by rw [sub_zero, abs_of_pos hε0]; ring)

private lemma tendstoUniformlyOn_sub_inv_bound {α : Type*} {U : Set α} {M : ℝ}
    {Φ Ψ : ℕ → α → ℂ} {L : α → ℂ}
    (hdiff : ∀ n : ℕ, ∀ x ∈ U, ‖L x - Φ n x‖ ≤ (1 / ((n : ℝ) + 2)) * ‖Ψ n x‖)
    (hΨ : ∀ n : ℕ, ∀ x ∈ U, ‖Ψ n x‖ ≤ M) :
    TendstoUniformlyOn Φ L atTop U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hlim : Tendsto (fun n : ℕ ↦ max M 0 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with n hn x hx
  have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
  rw [dist_eq_norm]
  calc ‖L x - Φ n x‖ ≤ (1 / ((n : ℝ) + 2)) * ‖Ψ n x‖ := hdiff n x hx
    _ ≤ (1 / ((n : ℝ) + 2)) * max M 0 :=
        mul_le_mul_of_nonneg_left ((hΨ n x hx).trans (le_max_left M 0)) hε0.le
    _ = max M 0 / ((n : ℝ) + 2) := by ring
    _ < η := hn

private lemma hasDerivAt_segIntegral_comp {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    {D : Set ℂ} {U : Set 𝕜} (hD : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hU : IsOpen U)
    {z₀ c : ℂ} (hz₀ : z₀ ∈ closure D) {γ : 𝕜 → ℂ} (hγ_deriv : ∀ x ∈ U, HasDerivAt γ c x)
    (hseg : ∀ x ∈ U, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * γ x ∈ D)
    {g : ℂ → ℂ} (hg : IsMemHC D g) {x₀ : 𝕜} (hx₀ : x₀ ∈ U) :
    HasDerivAt (fun x ↦ segIntegral z₀ (γ x) g) (g (γ x₀) * c) x₀ := by
  let F : ℕ → 𝕜 → ℂ := fun n x ↦
    ∫ s in (1 / ((n : ℝ) + 2))..1, g (((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * γ x) * (γ x - z₀)
  let F' : ℕ → 𝕜 → ℂ := fun n x ↦ (g (γ x) - ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) *
    g (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z₀ + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * γ x)) * c
  obtain ⟨C, hC⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have hF_deriv : ∀ n : ℕ, ∀ x ∈ U, HasDerivAt (F n) (F' n x) x := fun n x hx ↦ by
    have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hε1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpt := hasDerivAt_truncSegIntegral_pt hD hD_bdd hε0 hε1
      (fun s hs ↦ hseg x hx s ⟨lt_of_lt_of_le hε0 hs.1, hs.2⟩) hg
    convert hpt.scomp x (hγ_deriv x hx) using 1
    · rfl
    · dsimp [F']; simp; ring
  have hunif' : TendstoUniformlyOn F' (fun x ↦ g (γ x) * c) atTop U :=
    tendstoUniformlyOn_sub_inv_bound (α := 𝕜) (U := U) (M := max C 0 * ‖c‖)
      (Ψ := fun n x ↦ g (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z₀ +
        ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * γ x) * c)
      (fun n x _ ↦ by
        have hε0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have hsub : g (γ x) * c - F' n x = ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) *
            (g (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * z₀ +
              ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * γ x) * c) := by dsimp [F']; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0])
      (fun n x hx ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hC _ (subset_closure (hseg x hx (1 / ((n : ℝ) + 2))
          ⟨by positivity, ((div_lt_one (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) n])).le⟩))).trans (le_max_left C 0))
          (norm_nonneg c))
  refine hasDerivAt_of_tendstoUniformlyOn hU hunif' (Eventually.of_forall hF_deriv) (fun x hx ↦ ?_)
    hx₀
  exact tendsto_truncSegIntegral hD_bdd hz₀ (fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simpa using hz₀
    · exact subset_closure (hseg x hx s ⟨hs0, hs.2⟩)) hg.continuousOn

private lemma hasDerivAt_segIntegral_on_open {D U : Set ℂ} (hD : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ closure D)
    (hseg : ∀ w ∈ U, ∀ s ∈ Set.Ioc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w ∈ D)
    {g : ℂ → ℂ} (hg : IsMemHC D g) {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    HasDerivAt (fun w ↦ segIntegral z₀ w g) (g w₀) w₀ := by
  simpa using hasDerivAt_segIntegral_comp hD hD_bdd hU hz₀ (fun w _ ↦ hasDerivAt_id w) hseg hg hw₀

private lemma hasDerivAt_segIntegral_left {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) {z₀ : ℂ}
    (hz₀ : z₀ ∈ D) (hlt : z₀.re < (a + b) / 2) :
    HasDerivAt (fun w ↦ segIntegral a w g) (g z₀) z₀ :=
  hasDerivAt_segIntegral_on_open hD.isOpen hD.isBounded
    (hD.isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)) hD.left_mem_closure
    (fun _ hw _ hs ↦ hD.segment_left hw.1 hw.2.le hs) hg ⟨hz₀, hlt⟩

private lemma hasDerivAt_segIntegral_right {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) {z₀ : ℂ}
    (hz₀ : z₀ ∈ D) (hgt : (a + b) / 2 < z₀.re) :
    HasDerivAt (fun w ↦ segIntegral b w g) (g z₀) z₀ :=
  hasDerivAt_segIntegral_on_open hD.isOpen hD.isBounded
    (hD.isOpen.inter (isOpen_lt continuous_const Complex.continuous_re)) hD.right_mem_closure
    (fun _ hw _ hs ↦ hD.segment_right hw.1 hw.2.le hs) hg ⟨hz₀, hgt⟩

private lemma hasDerivAt_segIntegral_vertical {D : Set ℂ} (hD : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) {m : ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ closure D) {y₀ : ℝ}
    (hseg : ∀ y : ℝ, ((m : ℂ) + (y : ℂ) * Complex.I) ∈ D → ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * ((m : ℂ) + (y : ℂ) * Complex.I) ∈ D)
    (hy₀ : ((m : ℂ) + (y₀ : ℂ) * Complex.I) ∈ D) {g : ℂ → ℂ} (hg : IsMemHC D g) :
    HasDerivAt (fun y : ℝ ↦ segIntegral z₀ ((m : ℂ) + (y : ℂ) * Complex.I) g)
      (g ((m : ℂ) + (y₀ : ℂ) * Complex.I) * Complex.I) y₀ :=
  hasDerivAt_segIntegral_comp hD hD_bdd
    (hD.preimage (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))) hz₀
    (fun y _ ↦ by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (m : ℂ))
    hseg hg hy₀

/-- Along the vertical midpoint line `z.re = (a + b) / 2` in `closure D`, the left segment
integral `segIntegral a z g` agrees with the right-split integral
`segIntegral a b g + segIntegral b z g`. -/
theorem segIntegral_midpoint_eq {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D)
    {g : ℂ → ℂ} (hg : IsMemHC D g) {z : ℂ} (hz : z ∈ closure D) (hre : z.re = (a + b) / 2) :
    segIntegral a z g = segIntegral a b g + segIntegral b z g := by
  set m : ℝ := (a + b) / 2
  let φ : ℝ → ℂ := fun y ↦ segIntegral a ((m : ℂ) + (y : ℂ) * Complex.I) g -
    (segIntegral a b g + segIntegral b ((m : ℂ) + (y : ℂ) * Complex.I) g)
  have hφ0 : φ 0 = 0 := by
    have hcont_ab : ContinuousOn (fun t : ℝ ↦ g (t : ℂ)) (Set.Icc a b) :=
      hg.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ ht ↦
        hD.mem_closure_of_mem_Icc ht
    have ham : a ≤ m := by dsimp [m]; linarith [hD.lt]
    have hmb : m ≤ b := by dsimp [m]; linarith [hD.lt]
    have hi1 := (hcont_ab.mono (uIcc_of_le ham ▸ Icc_subset_Icc_right hmb)).intervalIntegrable
      (μ := MeasureTheory.volume)
    have hi2 := (hcont_ab.mono (uIcc_of_le hmb ▸ Icc_subset_Icc_left ham)).intervalIntegrable
      (μ := MeasureTheory.volume)
    dsimp [φ]; simp only [zero_mul, add_zero, segIntegral_ofReal_eq_intervalIntegral]
    rw [intervalIntegral.integral_symm m b,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
  have hz_eq : (m : ℂ) + (z.im : ℂ) * Complex.I = z := by rw [← hre]; exact Complex.re_add_im z
  let γ : ℝ → ℂ := fun t ↦ (m : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I
  have hγ_cont : Continuous γ := continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hγ_cl : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closure D ∧ (γ t).re = m := fun t ht ↦ by
    refine ⟨?_, by simp [γ]⟩
    rcases eq_or_lt_of_le ht.2 with rfl | htlt
    · simpa [γ, hz_eq] using hz
    · exact subset_closure (hD.vertical_midpoint_closure hz hre ⟨ht.1, htlt⟩)
  have hleft_cont : ContinuousOn (fun w ↦ segIntegral a w g) (closure D ∩ {w : ℂ | w.re ≤ m}) :=
    continuousOn_segIntegral hD.isCompact_closure inter_subset_left hD.left_mem_closure
      hg.continuousOn fun _ hw _ hs ↦ hD.segment_left_mem_closure hw.1 hw.2 hs
  have hright_cont : ContinuousOn (fun w ↦ segIntegral b w g) (closure D ∩ {w : ℂ | m ≤ w.re}) :=
    continuousOn_segIntegral hD.isCompact_closure inter_subset_left hD.right_mem_closure
      hg.continuousOn fun _ hw _ hs ↦ hD.segment_right_mem_closure hw.1 hw.2 hs
  let ψ : ℝ → ℂ := fun t ↦ φ (t * z.im)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
    (hleft_cont.comp hγ_cont.continuousOn fun t ht ↦ ⟨(hγ_cl t ht).1, (hγ_cl t ht).2.le⟩).sub
      (continuousOn_const.add (hright_cont.comp hγ_cont.continuousOn
        fun t ht ↦ ⟨(hγ_cl t ht).1, (hγ_cl t ht).2.ge⟩))
  have hψ_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ 0 t := fun t ht ↦ by
    have hmem := hD.vertical_midpoint_closure hz hre ht
    have hd1 := hasDerivAt_segIntegral_vertical hD.isOpen hD.isBounded hD.left_mem_closure
      (fun _ hy _ hs ↦ hD.segment_left hy (by simp) hs) hmem hg
    have hd2 := hasDerivAt_segIntegral_vertical hD.isOpen hD.isBounded hD.right_mem_closure
      (fun _ hy _ hs ↦ hD.segment_right hy (by simp) hs) hmem hg
    have hφ_d : HasDerivAt φ 0 (t * z.im) := by
      convert hd1.sub (hd2.const_add (segIntegral a b g)) using 1; ring
    have hmul_d : HasDerivAt (fun s : ℝ ↦ s * z.im) z.im t := by
      simpa using (hasDerivAt_id t).mul_const z.im
    convert hφ_d.scomp t hmul_d using 1
    · rfl
    · simp
  have hconst := constant_of_has_deriv_right_zero hψ_cont
    (fun t ht ↦ (hψ_deriv t ht).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  have hψ0 : ψ 0 = 0 := by simpa [ψ] using hφ0
  have hψ1 : ψ 1 = segIntegral a z g - (segIntegral a b g + segIntegral b z g) := by
    simp [ψ, φ, hz_eq]
  rw [hψ1, hψ0] at hconst; exact sub_eq_zero.mp hconst

/-- On the right half-domain `closure D ∩ {z | (a + b) / 2 ≤ z.re}` (including the vertical
midpoint line), `complexVolterraIntegral a b g z = segIntegral a b g + segIntegral b z g`. -/
theorem complexVolterraIntegral_of_re_ge {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) {z : ℂ}
    (hz : z ∈ closure D) (hre : (a + b) / 2 ≤ z.re) :
    complexVolterraIntegral a b g z = segIntegral a b g + segIntegral b z g := by
  rcases eq_or_lt_of_le hre with hEq | hGt
  · rw [complexVolterraIntegral_of_re_le g hEq.symm.le]
    exact segIntegral_midpoint_eq hD hg hz hEq.symm
  · exact complexVolterraIntegral_of_re_gt g hGt

private lemma continuousOn_closure_of_re_split {D : Set ℂ} (m : ℝ) {f : ℂ → ℂ}
    (hc₁ : ContinuousOn f (closure D ∩ {z : ℂ | z.re ≤ m}))
    (hc₂ : ContinuousOn f (closure D ∩ {z : ℂ | m ≤ z.re})) : ContinuousOn f (closure D) := by
  have hS₁ : IsClosed (closure D ∩ {z : ℂ | z.re ≤ m}) :=
    isClosed_closure.inter (isClosed_le Complex.continuous_re continuous_const)
  have hS₂ : IsClosed (closure D ∩ {z : ℂ | m ≤ z.re}) :=
    isClosed_closure.inter (isClosed_le continuous_const Complex.continuous_re)
  have hunion :
      closure D = (closure D ∩ {z : ℂ | z.re ≤ m}) ∪ (closure D ∩ {z : ℂ | m ≤ z.re}) := by
    ext z; exact ⟨fun hz ↦ (le_total z.re m).imp (⟨hz, ·⟩) (⟨hz, ·⟩),
      by rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz⟩
  rw [hunion]; exact hc₁.union_of_isClosed hc₂ hS₁ hS₂

/-- Continuity of `complexVolterraIntegral a b g` on `closure D` for every `g ∈ HC(D)`. -/
theorem continuousOn_complexVolterraIntegral {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) :
    ContinuousOn (complexVolterraIntegral a b g) (closure D) :=
  continuousOn_closure_of_re_split ((a + b) / 2)
    ((continuousOn_segIntegral hD.isCompact_closure inter_subset_left hD.left_mem_closure
      hg.continuousOn fun _ hz _ hs ↦ hD.segment_left_mem_closure hz.1 hz.2 hs).congr
      fun _ hz ↦ complexVolterraIntegral_of_re_le g hz.2)
    ((continuousOn_const.add (continuousOn_segIntegral hD.isCompact_closure inter_subset_left
      hD.right_mem_closure hg.continuousOn
      fun _ hz _ hs ↦ hD.segment_right_mem_closure hz.1 hz.2 hs)).congr
      fun _ hz ↦ complexVolterraIntegral_of_re_ge hD hg hz.1 hz.2)

/-- `complexVolterraIntegral a b g` has complex derivative `g z₀` at every `z₀ ∈ D` (including
points on the vertical midpoint line `z₀.re = (a + b) / 2`). -/
theorem hasDerivAt_complexVolterraIntegral {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) {z₀ : ℂ}
    (hz₀ : z₀ ∈ D) : HasDerivAt (complexVolterraIntegral a b g) (g z₀) z₀ := by
  set m : ℝ := (a + b) / 2
  rcases lt_trichotomy z₀.re m with hlt | heq | hgt
  · have hopen : IsOpen (D ∩ {w : ℂ | w.re < m}) :=
      hD.isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
    exact (hasDerivAt_segIntegral_left hD hg hz₀ hlt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨hz₀, hlt⟩)
        fun _ hw ↦ complexVolterraIntegral_of_re_le g hw.2.le)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD.isOpen z₀ hz₀
    have hball_seg : ∀ w ∈ Metric.ball z₀ r, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ((1 - s : ℝ) : ℂ) * z₀ + (s : ℂ) * w ∈ D := fun w hw s hs ↦ by
      have hmem := (convex_ball z₀ r) (Metric.mem_ball_self hr) hw (sub_nonneg.mpr hs.2) hs.1.le
        (sub_add_cancel 1 s)
      exact hball (by simpa [smul_eq_mul] using hmem)
    have hloc_diff : ∀ w ∈ Metric.ball z₀ r, HasDerivAt (fun ζ ↦ segIntegral z₀ ζ g) (g w) w :=
      fun _ hw ↦ hasDerivAt_segIntegral_on_open hD.isOpen hD.isBounded Metric.isOpen_ball
        (subset_closure hz₀) hball_seg hg hw
    let H : ℂ → ℂ := fun w ↦ complexVolterraIntegral a b g w - segIntegral z₀ w g
    have hH_cont : ContinuousOn H (Metric.ball z₀ r) :=
      (continuousOn_complexVolterraIntegral hD hg).mono (hball.trans subset_closure) |>.sub
        (fun w hw ↦ (hloc_diff w hw).continuousAt.continuousWithinAt)
    let UL : Set ℂ := Metric.ball z₀ r ∩ {ζ : ℂ | ζ.re < m}
    let UR : Set ℂ := Metric.ball z₀ r ∩ {ζ : ℂ | m < ζ.re}
    have hoL : IsOpen UL :=
      Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
    have hoR : IsOpen UR :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hH_left : ∀ w ∈ UL, HasDerivAt H 0 w := fun w hw ↦ by
      have hopenL : IsOpen (D ∩ {ζ : ℂ | ζ.re < m}) :=
        hD.isOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
      have hF_d := (hasDerivAt_segIntegral_left hD hg (hball hw.1) hw.2).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopenL.mem_nhds ⟨hball hw.1, hw.2⟩)
          fun _ hζ ↦ complexVolterraIntegral_of_re_le g hζ.2.le)
      convert hF_d.sub (hloc_diff w hw.1) using 1; exact (sub_self (g w)).symm
    have hH_right : ∀ w ∈ UR, HasDerivAt H 0 w := fun w hw ↦ by
      have hopenR : IsOpen (D ∩ {ζ : ℂ | m < ζ.re}) :=
        hD.isOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hF_d := ((hasDerivAt_segIntegral_right hD hg (hball hw.1) hw.2).const_add
        (segIntegral a b g)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopenR.mem_nhds ⟨hball hw.1, hw.2⟩)
          fun _ hζ ↦ complexVolterraIntegral_of_re_gt g hζ.2)
      convert hF_d.sub (hloc_diff w hw.1) using 1; exact (sub_self (g w)).symm
    have hconvL : Convex ℝ UL :=
      (convex_ball z₀ r).inter ((convex_Iio m).linear_preimage Complex.reCLM.toLinearMap)
    have hconvR : Convex ℝ UR :=
      (convex_ball z₀ r).inter ((convex_Ioi m).linear_preimage Complex.reCLM.toLinearMap)
    have hconstL : ∀ w₁ ∈ UL, ∀ w₂ ∈ UL, H w₁ = H w₂ := fun _ hw₁ _ hw₂ ↦
      hoL.is_const_of_deriv_eq_zero hconvL.isPreconnected
        (fun w hw ↦ (hH_left w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hH_left w hw).deriv) hw₁ hw₂
    have hconstR : ∀ w₁ ∈ UR, ∀ w₂ ∈ UR, H w₁ = H w₂ := fun _ hw₁ _ hw₂ ↦
      hoR.is_const_of_deriv_eq_zero hconvR.isPreconnected
        (fun w hw ↦ (hH_right w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ (hH_right w hw).deriv) hw₁ hw₂
    have htend_sub : ∀ ζ : ℂ, Tendsto (fun t : ℝ ↦ ζ - (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ζ) := fun ζ ↦ by
      have hc : Continuous (fun t : ℝ ↦ ζ - (t : ℂ)) :=
        continuous_const.sub Complex.continuous_ofReal
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
    have hH_eq : ∀ w ∈ Metric.ball z₀ r, H w = H z₀ := fun w hw ↦ by
      rcases le_or_gt w.re m with hwle | hwgt
      · obtain ⟨ρ, hρ, hsubw⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw
        have h1 := (hH_cont.continuousAt (Metric.isOpen_ball.mem_nhds hw)).tendsto.comp
          (htend_sub w)
        have h2 := (hH_cont.continuousAt (Metric.ball_mem_nhds z₀ hr)).tendsto.comp (htend_sub z₀)
        refine tendsto_nhds_unique h1 (h2.congr' ?_)
        filter_upwards [Ioo_mem_nhdsGT (lt_min hρ hr)] with t ht
        have hw_mem : w - (t : ℂ) ∈ UL := ⟨hsubw (by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa [Complex.norm_real, abs_of_pos ht.1] using ht.2.trans_le (min_le_left _ _)),
          by simp; linarith [ht.1]⟩
        have hz_mem : z₀ - (t : ℂ) ∈ UL := ⟨by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa [Complex.norm_real, abs_of_pos ht.1] using ht.2.trans_le (min_le_right _ _),
          by simp [heq, ht.1]⟩
        exact hconstL _ hz_mem _ hw_mem
      · have hc : Continuous (fun t : ℝ ↦ z₀ + (t : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        have htend_z : Tendsto (fun t : ℝ ↦ z₀ + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
          simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
        have h1 := (hH_cont.continuousAt (Metric.ball_mem_nhds z₀ hr)).tendsto.comp htend_z
        have h2 : Tendsto (fun t : ℝ ↦ H (z₀ + (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (H w)) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT hr] with t ht
            exact hconstR w ⟨hw, hwgt⟩ _ ⟨by
              rw [Metric.mem_ball, dist_eq_norm]
              simpa [Complex.norm_real, abs_of_pos ht.1] using ht.2, by simp [heq, ht.1]⟩)
        exact tendsto_nhds_unique h2 h1
    have hloc_eq : complexVolterraIntegral a b g =ᶠ[𝓝 z₀] fun w ↦ H z₀ + segIntegral z₀ w g :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr) fun w hw ↦ by
        have := hH_eq w hw; dsimp [H] at this; linear_combination this
    exact ((hloc_diff z₀ (Metric.mem_ball_self hr)).const_add (H z₀)).congr_of_eventuallyEq hloc_eq
  · have hopen : IsOpen (D ∩ {w : ℂ | m < w.re}) :=
      hD.isOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact ((hasDerivAt_segIntegral_right hD hg hz₀ hgt).const_add
      (segIntegral a b g)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds ⟨hz₀, hgt⟩)
        fun _ hw ↦ complexVolterraIntegral_of_re_gt g hw.2)

/-- For every `g ∈ HC(D)` on an admissible strip-image domain `D`, `complexVolterraIntegral a b g`
belongs to `HC(D)`. -/
theorem isMemHC_complexVolterraIntegral {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) :
    IsMemHC D (complexVolterraIntegral a b g) :=
  isMemHC_iff.mpr
    ⟨fun _ hz ↦
      (hasDerivAt_complexVolterraIntegral hD hg hz).differentiableAt.differentiableWithinAt,
     continuousOn_complexVolterraIntegral hD hg⟩

/-- On the real interval `t ∈ [a, b]`, `complexVolterraIntegral a b g t` agrees with the real
interval integral `∫ s in a..t, g s`. -/
theorem complexVolterraIntegral_ofReal_eq {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} (hg : IsMemHC D g) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    complexVolterraIntegral a b g (t : ℂ) = ∫ s in a..t, g (s : ℂ) := by
  by_cases htm : t ≤ (a + b) / 2
  · rw [complexVolterraIntegral_of_re_le g (by simpa using htm),
      segIntegral_ofReal_eq_intervalIntegral]
  · rw [not_le] at htm
    rw [complexVolterraIntegral_of_re_gt g (by simpa using htm),
      segIntegral_ofReal_eq_intervalIntegral, segIntegral_ofReal_eq_intervalIntegral]
    have hcont : ContinuousOn (fun s : ℝ ↦ g (s : ℂ)) (Set.Icc a b) :=
      hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
        fun _ hs ↦ hD.mem_closure_of_mem_Icc hs
    have hiL := (hcont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
      (μ := MeasureTheory.volume)
    have hiR := (hcont.mono (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
      (μ := MeasureTheory.volume)
    rw [intervalIntegral.integral_symm t b,
      ← intervalIntegral.integral_add_adjacent_intervals hiL hiR]; ring

/-! ### 2. Restriction Map and Bivariate Complex Volterra/Fredholm Operators on `HCSpace D` -/

/-- Norm bound `‖complexVolterraIntegral a b g z‖ ≤ 2 * L * M` on `closure D`. -/
theorem norm_complexVolterraIntegral_le {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ w ∈ closure D, ‖g w‖ ≤ M) {z : ℂ} (hz : z ∈ closure D)
    {L : ℝ} (hL : ∀ z₁ ∈ closure D, ∀ z₂ ∈ closure D, ‖z₁ - z₂‖ ≤ L) :
    ‖complexVolterraIntegral a b g z‖ ≤ 2 * L * M := by
  have hL0 : 0 ≤ L := (norm_nonneg (z - z)).trans (hL z hz z hz)
  by_cases hre : z.re ≤ (a + b) / 2
  · rw [complexVolterraIntegral_of_re_le g hre]
    have hb := norm_segIntegral_le (z₁ := a) (z₂ := z) (g := g) (M := M)
      fun _ hs ↦ hg _ (hD.segment_left_mem_closure hz hre hs)
    nlinarith [mul_le_mul_of_nonneg_left (hL z hz a hD.left_mem_closure) hM]
  · rw [not_le] at hre; rw [complexVolterraIntegral_of_re_gt g hre]
    have hb1 := norm_segIntegral_le (z₁ := a) (z₂ := b) (g := g) (M := M) fun s hs ↦ by
      have ht : (1 - s) * a + s * b ∈ Set.Icc a b := ⟨by nlinarith [hs.1, hs.2, hD.lt],
        by nlinarith [hs.1, hs.2, hD.lt]⟩
      have harg : ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b = (((1 - s) * a + s * b : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]; exact hg _ (hD.mem_closure_of_mem_Icc ht)
    have hb2 := norm_segIntegral_le (z₁ := b) (z₂ := z) (g := g) (M := M)
      fun _ hs ↦ hg _ (hD.segment_right_mem_closure hz hre.le hs)
    have hba := mul_le_mul_of_nonneg_left (hL b hD.right_mem_closure a hD.left_mem_closure) hM
    have hzb := mul_le_mul_of_nonneg_left (hL z hz b hD.right_mem_closure) hM
    linarith [norm_add_le (segIntegral a b g) (segIntegral b z g)]

private lemma continuousOn_segments_of_closure {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {f : ℂ → ℂ} (hf : ContinuousOn f (closure D)) :
    (∀ z' ∈ closure D, z'.re ≤ (a + b) / 2 →
      ContinuousOn (fun s : ℝ ↦ f (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * z')) (Set.Icc 0 1)) ∧
    ContinuousOn (fun s : ℝ ↦ f (((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b)) (Set.Icc 0 1) ∧
    (∀ z' ∈ closure D, (a + b) / 2 ≤ z'.re →
      ContinuousOn (fun s : ℝ ↦ f (((1 - s : ℝ) : ℂ) * b + (s : ℂ) * z')) (Set.Icc 0 1)) :=
  ⟨fun z' hz' hre' ↦ hf.comp (continuous_segMap a z').continuousOn
    fun _ hs ↦ hD.segment_left_mem_closure hz' hre' hs,
   hf.comp (continuous_segMap a b).continuousOn fun s hs ↦ by
      have harg : ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b = (((1 - s) * a + s * b : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]; exact hD.mem_closure_of_mem_Icc ⟨by nlinarith [hs.1, hs.2, hD.lt],
        by nlinarith [hs.1, hs.2, hD.lt]⟩,
   fun z' hz' hre' ↦ hf.comp (continuous_segMap b z').continuousOn
    fun _ hs ↦ hD.segment_right_mem_closure hz' hre' hs⟩

/-- Addition linearity of `complexVolterraIntegral` on `closure D` for continuous integrands. -/
theorem complexVolterraIntegral_add {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : ContinuousOn g₁ (closure D)) (hg₂ : ContinuousOn g₂ (closure D))
    {z : ℂ} (hz : z ∈ closure D) :
    complexVolterraIntegral a b (fun w ↦ g₁ w + g₂ w) z =
      complexVolterraIntegral a b g₁ z + complexVolterraIntegral a b g₂ z := by
  have hc₁ := continuousOn_segments_of_closure hD hg₁
  have hc₂ := continuousOn_segments_of_closure hD hg₂
  by_cases hre : z.re ≤ (a + b) / 2
  · rw [complexVolterraIntegral_of_re_le _ hre, complexVolterraIntegral_of_re_le _ hre,
      complexVolterraIntegral_of_re_le _ hre]
    exact segIntegral_add (hc₁.1 z hz hre) (hc₂.1 z hz hre)
  · rw [not_le] at hre
    rw [complexVolterraIntegral_of_re_gt _ hre, complexVolterraIntegral_of_re_gt _ hre,
      complexVolterraIntegral_of_re_gt _ hre, segIntegral_add hc₁.2.1 hc₂.2.1,
      segIntegral_add (hc₁.2.2 z hz hre.le) (hc₂.2.2 z hz hre.le)]; ring

/-- Subtraction linearity of `complexVolterraIntegral` on `closure D` for continuous integrands. -/
theorem complexVolterraIntegral_sub {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : ContinuousOn g₁ (closure D)) (hg₂ : ContinuousOn g₂ (closure D))
    {z : ℂ} (hz : z ∈ closure D) :
    complexVolterraIntegral a b (fun w ↦ g₁ w - g₂ w) z =
      complexVolterraIntegral a b g₁ z - complexVolterraIntegral a b g₂ z := by
  have h : (fun w ↦ g₁ w - g₂ w) = fun w ↦ g₁ w + (-1 : ℂ) * g₂ w := by ext; ring
  have hneg : ContinuousOn (fun w ↦ (-1 : ℂ) * g₂ w) (closure D) := continuousOn_const.mul hg₂
  rw [h, complexVolterraIntegral_add hD hg₁ hneg hz, complexVolterraIntegral_const_mul]; ring

/-- Continuous `ℂ`-linear restriction map `HCSpace D →L[ℂ] C(Set.Icc a b, ℂ)` on an admissible
domain `D`. -/
noncomputable def restrictIccCLM {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D) :
    HCSpace D →L[ℂ] C(Set.Icc a b, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t : Set.Icc a b ↦ hcEval u (t : ℝ),
        (continuousOn_hcEval u).comp_continuous
          (Complex.continuous_ofReal.comp continuous_subtype_val)
          fun t ↦ hD.mem_closure_of_mem_Icc t.2⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1 fun u ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ by
      simpa using norm_hcEval_le u (t : ℝ)

/-- Definitional expansion of `restrictIccCLM`. -/
theorem restrictIccCLM_def {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D)
    (u : HCSpace D) (t : Set.Icc a b) : restrictIccCLM hD u t = hcEval u (t : ℝ) := by rfl

@[simp, grind =] theorem restrictIccCLM_apply {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) (u : HCSpace D) (t : Set.Icc a b) :
    restrictIccCLM hD u t = hcEval u (t : ℝ) := by rfl

private lemma intervalIntegrable_Icc_mul {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {f₁ f₂ : ℂ → ℂ}
    (hf₁ : ContinuousOn f₁ (closure D)) (hf₂ : ContinuousOn f₂ (closure D)) :
    IntervalIntegrable (fun t : ℝ ↦ f₁ (t : ℂ) * f₂ (t : ℂ)) MeasureTheory.volume a b :=
  (((hf₁.comp Complex.continuous_ofReal.continuousOn fun _ ht ↦ hD.mem_closure_of_mem_Icc ht).mul
    (hf₂.comp Complex.continuous_ofReal.continuousOn fun _ ht ↦
      hD.mem_closure_of_mem_Icc ht)).mono (by rw [uIcc_of_le hD.le])).intervalIntegrable

private lemma continuousOn_intervalIntegral_kernel {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k : ℂ → ℂ → ℂ} (hk : IsUniformKernelHC D k)
    (u : HCSpace D) :
    ContinuousOn (fun z ↦ ∫ s in a..b, k z (s : ℂ) * hcEval u (s : ℂ)) (closure D) := by
  have huc := (hD.isCompact_closure.prod hD.isCompact_closure).uniformContinuousOn_of_continuous
    hk.continuousOn_uncurry
  rw [Metric.continuousOn_iff]; intro z₁ hz₁ ε hε
  let R : ℝ := ‖u‖ * (b - a) + 1
  have hR : 0 < R := by have := hD.le; positivity
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / R) (div_pos hε hR)
  refine ⟨δ, hδ, fun z₂ hz₂ hd ↦ ?_⟩
  have hi1 := intervalIntegrable_Icc_mul hD (hk.isMemHC_right hz₁).continuousOn
    (continuousOn_hcEval u)
  have hi2 := intervalIntegrable_Icc_mul hD (hk.isMemHC_right hz₂).continuousOn
    (continuousOn_hcEval u)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hi2 hi1]
  have hb : ‖∫ t in a..b, (k z₂ (t : ℂ) * hcEval u (t : ℂ) - k z₁ (t : ℂ) * hcEval u (t : ℂ))‖ ≤
      (ε / R * ‖u‖) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      have htIcc : t ∈ Set.Icc a b := by rw [← uIcc_of_le hD.le]; exact uIoc_subset_uIcc ht
      have hpair : dist (z₂, (t : ℂ)) (z₁, (t : ℂ)) < δ := by simpa [Prod.dist_eq] using hd
      have hkd : ‖k z₂ (t : ℂ) - k z₁ (t : ℂ)‖ ≤ ε / R := by
        rw [← dist_eq_norm]; exact (huc_δ (z₂, t) ⟨hz₂, hD.mem_closure_of_mem_Icc htIcc⟩
          (z₁, t) ⟨hz₁, hD.mem_closure_of_mem_Icc htIcc⟩ hpair).le
      rw [← sub_mul, norm_mul]
      exact mul_le_mul hkd (norm_hcEval_le u t) (norm_nonneg _) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hD.le)] at hb
  calc _ ≤ ε / R * ‖u‖ * (b - a) := hb
    _ = ε * ((‖u‖ * (b - a)) / R) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hR).mpr (by dsimp [R]; linarith)) hε
    _ = ε := mul_one _

private lemma isMemHC_deriv_kernel_left {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k : ℂ → ℂ → ℂ} (hk : IsUniformKernelHC D k)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    IsMemHC D (fun w ↦ deriv (fun ζ ↦ k ζ w) z₀) ∧ ∃ r > 0, ∃ K ≥ 0, Metric.ball z₀ (r / 2) ⊆ D ∧
      ∀ w ∈ closure D, ∀ z ∈ Metric.ball z₀ (r / 2),
        ‖k z w - k z₀ w - deriv (fun ζ ↦ k ζ w) z₀ * (z - z₀)‖ ≤
          (2 * K / r ^ 2) * ‖z - z₀‖ ^ 2 := by
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.mp hD.isOpen z₀ hz₀
  let r : ℝ := r0 / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hball2r : Metric.closedBall z₀ (2 * r) ⊆ D :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball0
  obtain ⟨K, hK0, hK⟩ := hk.exists_norm_le hD.isBounded
  have htay : ∀ w ∈ closure D, ∀ z ∈ Metric.ball z₀ (r / 2),
      ‖k z w - k z₀ w - deriv (fun ζ ↦ k ζ w) z₀ * (z - z₀)‖ ≤ (2 * K / r ^ 2) * ‖z - z₀‖ ^ 2 :=
    fun w hw ↦ (uniform_taylor_first_order hD.isOpen (hk.isMemHC_left hw).differentiableOn hr
      hball2r fun ζ hζ ↦ hK ζ (subset_closure (hball2r hζ)) w hw).2
  have hderiv_cont : ContinuousOn (fun w ↦ deriv (fun ζ ↦ k ζ w) z₀) (closure D) := by
    have heq : EqOn (fun w ↦ deriv (fun ζ ↦ k ζ w) z₀)
        (fun w ↦ Complex.cderiv r (fun ζ ↦ k ζ w) z₀) (closure D) := fun _ hw ↦
      (Complex.cderiv_eq_deriv hD.isOpen (hk.isMemHC_left hw).differentiableOn hr
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hball2r)).symm
    refine ContinuousOn.congr ?_ heq
    have huc := (hD.isCompact_closure.prod hD.isCompact_closure).uniformContinuousOn_of_continuous
      hk.continuousOn_uncurry
    rw [Metric.continuousOn_iff]; intro w₁ hw₁ ε hε
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε * r / 2) (by positivity)
    refine ⟨δ, hδ, fun w₂ hw₂ hd ↦ ?_⟩; rw [dist_eq_norm]
    have hdiff_sph : ∀ ζ ∈ Metric.sphere z₀ r, ‖k ζ w₂ - k ζ w₁‖ < ε * r := fun ζ hζ ↦ by
      have hζD : ζ ∈ closure D := subset_closure (hball2r
        (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hζ)))
      have hle : ‖k ζ w₂ - k ζ w₁‖ < ε * r / 2 := by
        rw [← dist_eq_norm]
        exact huc_δ (ζ, w₂) ⟨hζD, hw₂⟩ (ζ, w₁) ⟨hζD, hw₁⟩ (by simpa [Prod.dist_eq] using hd)
      linarith [mul_pos hε hr]
    have hsph_cont : ∀ w ∈ closure D, ContinuousOn (fun ζ ↦ k ζ w) (Metric.sphere z₀ r) :=
      fun _ hw ↦ (hk.isMemHC_left hw).continuousOn.mono fun _ hζ ↦ subset_closure (hball2r
        (Metric.closedBall_subset_closedBall (by linarith) (Metric.sphere_subset_closedBall hζ)))
    simpa [mul_div_cancel_right₀ _ hr.ne'] using
      Complex.norm_cderiv_sub_lt hr hdiff_sph (hsph_cont w₂ hw₂) (hsph_cont w₁ hw₁)
  have hdiff_w : DifferentiableOn ℂ (fun w ↦ deriv (fun ζ ↦ k ζ w) z₀) D := by
    let step : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℝ) + 2)
    let q : ℕ → ℂ → ℂ := fun n w ↦ (k (z₀ + (step n : ℂ)) w - k z₀ w) / (step n : ℂ)
    have hq_diff : ∀ n : ℕ, DifferentiableOn ℂ (q n) D := fun n ↦ by
      have hz_n : z₀ + (step n : ℂ) ∈ closure D := subset_closure (hball2r (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by dsimp [step]; positivity)]
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv := div_le_div_of_nonneg_left (a := r / 2) (by positivity) zero_lt_one h1
        dsimp [step]; linarith))
      exact ((hk.isMemHC_right hz_n).differentiableOn.sub
        (hk.isMemHC_right (subset_closure hz₀)).differentiableOn).div_const _
    have hunif_q : TendstoUniformlyOn q (fun w ↦ deriv (fun ζ ↦ k ζ w) z₀) atTop D := by
      rw [Metric.tendstoUniformlyOn_iff]; intro η hη
      have hinv : Tendsto step atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n : ℕ ↦ (2 * K / r ^ 2) * step n) atTop (𝓝 0) := by
        simpa [mul_zero] using hinv.const_mul (2 * K / r ^ 2)
      filter_upwards [(Metric.tendsto_nhds.mp hlim) η hη] with n hn w hw
      have hh0 : 0 < step n := by dsimp [step]; positivity
      have hh_lt : step n < r / 2 :=
        div_lt_self (half_pos hr) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hball_h : z₀ + (step n : ℂ) ∈ Metric.ball z₀ (r / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hh0]; exact hh_lt
      have hrem := htay w (subset_closure hw) (z₀ + (step n : ℂ)) hball_h
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0] at hrem
      have hne : (step n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
      have hq_sub : deriv (fun ζ ↦ k ζ w) z₀ - q n w =
          -(k (z₀ + (step n : ℂ)) w - k z₀ w - deriv (fun ζ ↦ k ζ w) z₀ * (step n : ℂ)) /
            (step n : ℂ) := by dsimp [q]; field_simp [hne]; ring
      rw [dist_eq_norm, hq_sub, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hh0]
      have hle : ‖k (z₀ + (step n : ℂ)) w - k z₀ w -
          deriv (fun ζ ↦ k ζ w) z₀ * (step n : ℂ)‖ / step n ≤ (2 * K / r ^ 2) * step n := by
        rw [div_le_iff₀ hh0]; exact hrem.trans_eq (by ring)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn; exact hle.trans_lt hn
    exact hunif_q.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hq_diff) hD.isOpen
  exact ⟨isMemHC_iff.mpr ⟨hdiff_w, hderiv_cont⟩, r, hr, K, hK0,
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hball2r, htay⟩

private lemma isMemHC_volterraHCCLM_raw {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ : ℂ → ℂ → ℂ} (hk₁ : IsUniformKernelHC D k₁)
    (u : HCSpace D) :
    IsMemHC D (fun z ↦ complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z) := by
  let V : ℂ → ℂ := fun z ↦ complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z
  have hG : ContinuousOn (Function.uncurry fun z w ↦ k₁ z w * hcEval u w)
      (closure D ×ˢ closure D) :=
    hk₁.continuousOn_uncurry.mul ((continuousOn_hcEval u).comp continuous_snd.continuousOn
      fun _ hp ↦ hp.2)
  have hab_cont : ContinuousOn (fun z ↦ segIntegral a b (fun w ↦ k₁ z w * hcEval u w))
      (closure D) := (continuousOn_intervalIntegral_kernel hD hk₁ u).congr
    fun _ _ ↦ segIntegral_ofReal_eq_intervalIntegral a b _
  have hV_cont : ContinuousOn V (closure D) :=
    continuousOn_closure_of_re_split ((a + b) / 2)
      ((continuousOn_param_segIntegral hD.isCompact_closure inter_subset_left hD.left_mem_closure hG
        fun _ hz _ hs ↦ hD.segment_left_mem_closure hz.1 hz.2 hs).congr
        fun _ hz ↦ complexVolterraIntegral_of_re_le _ hz.2)
      ((hab_cont.mono inter_subset_left |>.add
        (continuousOn_param_segIntegral hD.isCompact_closure inter_subset_left hD.right_mem_closure
          hG fun _ hz _ hs ↦ hD.segment_right_mem_closure hz.1 hz.2 hs)).congr
        fun z hz ↦ complexVolterraIntegral_of_re_ge hD
          ((hk₁.isMemHC_right hz.1).mul (isMemHC_hcEval u)) hz.1 hz.2)
  rw [isMemHC_iff]; refine ⟨fun z₀ hz₀ ↦ ?_, hV_cont⟩
  obtain ⟨hdk_hc, r, hr, K, hK0, hball_sub, htay⟩ := isMemHC_deriv_kernel_left hD hk₁ hz₀
  obtain ⟨L, _, hdiam⟩ := exists_diam_closure hD.isBounded
  have hrem_int : ∀ z ∈ Metric.ball z₀ (r / 2),
      ‖complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z -
        complexVolterraIntegral a b (fun w ↦ k₁ z₀ w * hcEval u w) z -
        (z - z₀) * complexVolterraIntegral a b
          (fun w ↦ deriv (fun ζ ↦ k₁ ζ w) z₀ * hcEval u w) z‖ ≤
      (4 * L * K / r ^ 2 * ‖u‖) * ‖z - z₀‖ ^ 2 := fun z hz ↦ by
    have hzD : z ∈ D := hball_sub hz
    have hf1 : ContinuousOn (fun w ↦ k₁ z w * hcEval u w) (closure D) :=
      (hk₁.isMemHC_right (subset_closure hzD)).continuousOn.mul (continuousOn_hcEval u)
    have hf2 : ContinuousOn (fun w ↦ k₁ z₀ w * hcEval u w) (closure D) :=
      (hk₁.isMemHC_right (subset_closure hz₀)).continuousOn.mul (continuousOn_hcEval u)
    have hf12 : ContinuousOn (fun w ↦ k₁ z w * hcEval u w - k₁ z₀ w * hcEval u w) (closure D) :=
      hf1.sub hf2
    have hf3 : ContinuousOn (fun w ↦ (z - z₀) * (deriv (fun ζ ↦ k₁ ζ w) z₀ * hcEval u w))
        (closure D) := continuousOn_const.mul (hdk_hc.continuousOn.mul (continuousOn_hcEval u))
    have hlin : complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z -
        complexVolterraIntegral a b (fun w ↦ k₁ z₀ w * hcEval u w) z -
        (z - z₀) * complexVolterraIntegral a b
          (fun w ↦ deriv (fun ζ ↦ k₁ ζ w) z₀ * hcEval u w) z =
        complexVolterraIntegral a b
          (fun w ↦ (k₁ z w - k₁ z₀ w - deriv (fun ζ ↦ k₁ ζ w) z₀ * (z - z₀)) * hcEval u w) z := by
      rw [← complexVolterraIntegral_const_mul,
        ← complexVolterraIntegral_sub hD hf1 hf2 (subset_closure hzD),
        ← complexVolterraIntegral_sub hD hf12 hf3 (subset_closure hzD)]
      congr 1; ext w; ring
    rw [hlin]
    exact (norm_complexVolterraIntegral_le hD (M := (2 * K / r ^ 2) * ‖z - z₀‖ ^ 2 * ‖u‖)
      (by positivity) (fun w hw ↦ by
        rw [norm_mul]
        exact mul_le_mul (htay w hw z hz) (norm_hcEval_le u w) (norm_nonneg _) (by positivity))
      (subset_closure hzD) hdiam).trans_eq (by ring)
  let g₀ : ℂ → ℂ := fun w ↦ k₁ z₀ w * hcEval u w
  have hg₀ : IsMemHC D g₀ := (hk₁.isMemHC_right (subset_closure hz₀)).mul (isMemHC_hcEval u)
  have hd_main := hasDerivAt_complexVolterraIntegral hD hg₀ hz₀
  let I_d : ℂ → ℂ := fun z ↦
    complexVolterraIntegral a b (fun w ↦ deriv (fun ζ ↦ k₁ ζ w) z₀ * hcEval u w) z
  have hId_cont : ContinuousAt I_d z₀ :=
    (continuousOn_complexVolterraIntegral hD (hdk_hc.mul (isMemHC_hcEval u))).continuousAt
      (Filter.mem_of_superset (hD.isOpen.mem_nhds hz₀) subset_closure)
  have hV_deriv : HasDerivAt V (g₀ z₀ + I_d z₀) z₀ := by
    rw [hasDerivAt_iff_tendsto]
    have h1 : Tendsto (fun z : ℂ ↦ ‖z - z₀‖⁻¹ *
        ‖complexVolterraIntegral a b g₀ z - complexVolterraIntegral a b g₀ z₀ -
          (z - z₀) * g₀ z₀‖) (𝓝 z₀) (𝓝 0) := by
      simpa [smul_eq_mul] using hasDerivAt_iff_tendsto.mp hd_main
    have h2 : Tendsto (fun z : ℂ ↦ ‖I_d z - I_d z₀‖) (𝓝 z₀) (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hId_cont.tendsto
    have h0 : Tendsto (fun z : ℂ ↦ ‖z - z₀‖) (𝓝 z₀) (𝓝 0) := by
      simpa using ((continuous_id.sub (continuous_const (y := z₀))).norm).tendsto z₀
    have h3 : Tendsto (fun z : ℂ ↦ (4 * L * K / r ^ 2 * ‖u‖) * ‖z - z₀‖) (𝓝 z₀) (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul (4 * L * K / r ^ 2 * ‖u‖)
    refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using (h1.add h2).add h3)
    filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr)] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
      smul_eq_mul]
    by_cases hzz : z = z₀
    · subst hzz; simp
    · have hpos : 0 < ‖z - z₀‖ := norm_sub_pos_iff.mpr hzz
      have hsplit : V z - V z₀ - (z - z₀) * (g₀ z₀ + I_d z₀) =
          (complexVolterraIntegral a b g₀ z - complexVolterraIntegral a b g₀ z₀ -
            (z - z₀) * g₀ z₀) + (z - z₀) * (I_d z - I_d z₀) +
          (V z - complexVolterraIntegral a b g₀ z - (z - z₀) * I_d z) := by
        dsimp [V, g₀, I_d]; ring
      have htri : ‖V z - V z₀ - (z - z₀) * (g₀ z₀ + I_d z₀)‖ ≤
          ‖complexVolterraIntegral a b g₀ z - complexVolterraIntegral a b g₀ z₀ -
            (z - z₀) * g₀ z₀‖ + ‖z - z₀‖ * ‖I_d z - I_d z₀‖ +
          (4 * L * K / r ^ 2 * ‖u‖) * ‖z - z₀‖ ^ 2 := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add_right (by rw [norm_mul]) _)) (hrem_int z hz))
      exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpos.le)).trans_eq
        (by have hne : ‖z - z₀‖ ≠ 0 := hpos.ne'; field_simp [hne])
  exact hV_deriv.differentiableAt.differentiableWithinAt

private lemma isMemHC_fredholmHCCLM_raw {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₂ : ℂ → ℂ → ℂ} (hk₂ : IsUniformKernelHC D k₂)
    (u : HCSpace D) :
    IsMemHC D (fun z ↦ ∫ s in a..b, k₂ z (s : ℂ) * hcEval u (s : ℂ)) := by
  rw [isMemHC_iff]; refine ⟨fun z₀ hz₀ ↦ ?_, continuousOn_intervalIntegral_kernel hD hk₂ u⟩
  obtain ⟨hdk_hc, r, hr, K, hK0, hball_sub, htay⟩ := isMemHC_deriv_kernel_left hD hk₂ hz₀
  refine (hasDerivAt_of_quadratic_remainder
    (f' := ∫ t in a..b, deriv (fun ζ ↦ k₂ ζ (t : ℂ)) z₀ * hcEval u (t : ℂ)) (half_pos hr)
    (C := (2 * K / r ^ 2) * ‖u‖ * (b - a)) fun z hz ↦ ?_).differentiableAt.differentiableWithinAt
  have hzD : z ∈ D := hball_sub hz
  have hci : ∀ ζ ∈ closure D, IntervalIntegrable (fun t : ℝ ↦ k₂ ζ (t : ℂ) * hcEval u (t : ℂ))
      MeasureTheory.volume a b := fun _ hζ ↦
    intervalIntegrable_Icc_mul hD (hk₂.isMemHC_right hζ).continuousOn (continuousOn_hcEval u)
  have hdi := intervalIntegrable_Icc_mul hD hdk_hc.continuousOn (continuousOn_hcEval u)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hci z (subset_closure hzD)) (hci z₀ (subset_closure hz₀)),
    ← intervalIntegral.integral_sub ((hci z (subset_closure hzD)).sub
      (hci z₀ (subset_closure hz₀))) (hdi.const_mul (z - z₀))]
  have hb : ‖∫ t in a..b, (k₂ z (t : ℂ) * hcEval u (t : ℂ) - k₂ z₀ (t : ℂ) * hcEval u (t : ℂ) -
      (z - z₀) * (deriv (fun ζ ↦ k₂ ζ (t : ℂ)) z₀ * hcEval u (t : ℂ)))‖ ≤
      ((2 * K / r ^ 2) * ‖z - z₀‖ ^ 2 * ‖u‖) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      have htIcc : t ∈ Set.Icc a b := by rw [← uIcc_of_le hD.le]; exact uIoc_subset_uIcc ht
      have hre : k₂ z (t : ℂ) * hcEval u (t : ℂ) - k₂ z₀ (t : ℂ) * hcEval u (t : ℂ) -
          (z - z₀) * (deriv (fun ζ ↦ k₂ ζ (t : ℂ)) z₀ * hcEval u (t : ℂ)) =
          (k₂ z (t : ℂ) - k₂ z₀ (t : ℂ) - deriv (fun ζ ↦ k₂ ζ (t : ℂ)) z₀ * (z - z₀)) *
            hcEval u (t : ℂ) := by ring
      rw [hre, norm_mul]
      exact mul_le_mul (htay t (hD.mem_closure_of_mem_Icc htIcc) z hz) (norm_hcEval_le u t)
        (norm_nonneg _) (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hD.le)] at hb; exact hb.trans_eq (by ring)

/-- Complex Volterra operator on `HCSpace D`, evaluating at `z ∈ closure D` to
`complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z`. -/
noncomputable def volterraHCCLM {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D)
    {k₁ : ℂ → ℂ → ℂ} (hk₁ : IsUniformKernelHC D k₁) : HCSpace D →L[ℂ] HCSpace D :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ mkHCSpace hD.isBounded (isMemHC_volterraHCCLM_raw hD hk₁ u)
      map_add' := fun u v ↦ hcSpace_ext_closure fun z hz ↦ by
        simp only [hcEval_add, hcEval_mkHCSpace_of_mem_closure hD.isBounded _ hz, mul_add]
        exact complexVolterraIntegral_add hD
          ((hk₁.isMemHC_right hz).continuousOn.mul (continuousOn_hcEval u))
          ((hk₁.isMemHC_right hz).continuousOn.mul (continuousOn_hcEval v)) hz
      map_smul' := fun c u ↦ hcSpace_ext_closure fun z hz ↦ by
        simp only [RingHom.id_apply, hcEval_smul,
          hcEval_mkHCSpace_of_mem_closure hD.isBounded _ hz, mul_left_comm (k₁ z _) c,
          complexVolterraIntegral_const_mul] }
    (by
      obtain ⟨K, hK0, hK⟩ := hk₁.exists_norm_le hD.isBounded
      obtain ⟨L, _, hdiam⟩ := exists_diam_closure hD.isBounded
      refine ⟨2 * L * K, fun u ↦ norm_mkHCSpace_le hD.isBounded _ (by positivity) fun z hz ↦ ?_⟩
      exact (norm_complexVolterraIntegral_le hD (M := K * ‖u‖) (by positivity)
        (fun w hw ↦ by
          rw [norm_mul]
          exact mul_le_mul (hK z hz w hw) (norm_hcEval_le u w) (norm_nonneg _) hK0)
        hz hdiam).trans_eq (by ring))

/-- Definitional characterization of `volterraHCCLM` on `z ∈ closure D`. -/
theorem volterraHCCLM_def {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D)
    {k₁ : ℂ → ℂ → ℂ} (hk₁ : IsUniformKernelHC D k₁) (u : HCSpace D) {z : ℂ} (hz : z ∈ closure D) :
    hcEval (volterraHCCLM hD hk₁ u) z =
      complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z :=
  hcEval_mkHCSpace_of_mem_closure hD.isBounded _ hz

@[simp, grind =] theorem hcEval_volterraHCCLM_of_mem_closure {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ : ℂ → ℂ → ℂ} (hk₁ : IsUniformKernelHC D k₁)
    (u : HCSpace D) {z : ℂ} (hz : z ∈ closure D) :
    hcEval (volterraHCCLM hD hk₁ u) z =
      complexVolterraIntegral a b (fun w ↦ k₁ z w * hcEval u w) z :=
  volterraHCCLM_def hD hk₁ u hz

/-- Complex Fredholm operator on `HCSpace D`, evaluating at `z ∈ closure D` to
`∫ s in a..b, k₂ z s * hcEval u s`. -/
noncomputable def fredholmHCCLM {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D)
    {k₂ : ℂ → ℂ → ℂ} (hk₂ : IsUniformKernelHC D k₂) : HCSpace D →L[ℂ] HCSpace D :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ mkHCSpace hD.isBounded (isMemHC_fredholmHCCLM_raw hD hk₂ u)
      map_add' := fun u v ↦ hcSpace_ext_closure fun z hz ↦ by
        simp only [hcEval_add, hcEval_mkHCSpace_of_mem_closure hD.isBounded _ hz, mul_add]
        exact intervalIntegral.integral_add
          (intervalIntegrable_Icc_mul hD (hk₂.isMemHC_right hz).continuousOn
            (continuousOn_hcEval u))
          (intervalIntegrable_Icc_mul hD (hk₂.isMemHC_right hz).continuousOn
            (continuousOn_hcEval v))
      map_smul' := fun c u ↦ hcSpace_ext_closure fun z hz ↦ by
        simp only [RingHom.id_apply, hcEval_smul,
          hcEval_mkHCSpace_of_mem_closure hD.isBounded _ hz, mul_left_comm (k₂ z _) c,
          intervalIntegral.integral_const_mul] }
    (by
      obtain ⟨K, hK0, hK⟩ := hk₂.exists_norm_le hD.isBounded
      refine ⟨K * (b - a), fun u ↦ norm_mkHCSpace_le hD.isBounded _
        (by have := hD.le; positivity) fun z hz ↦ ?_⟩
      have hb : ‖∫ s in a..b, k₂ z (s : ℂ) * hcEval u (s : ℂ)‖ ≤ (K * ‖u‖) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          have hsIcc : s ∈ Set.Icc a b := by rw [← uIcc_of_le hD.le]; exact uIoc_subset_uIcc hs
          rw [norm_mul]
          exact mul_le_mul (hK z hz s (hD.mem_closure_of_mem_Icc hsIcc))
            (norm_hcEval_le u s) (norm_nonneg _) hK0
      rw [abs_of_nonneg (sub_nonneg.mpr hD.le)] at hb; exact hb.trans_eq (by ring))

/-- Definitional characterization of `fredholmHCCLM` on `z ∈ closure D`. -/
theorem fredholmHCCLM_def {a b : ℝ} {D : Set ℂ} (hD : IsAdmissibleStripImageDomain a b D)
    {k₂ : ℂ → ℂ → ℂ} (hk₂ : IsUniformKernelHC D k₂) (u : HCSpace D) {z : ℂ} (hz : z ∈ closure D) :
    hcEval (fredholmHCCLM hD hk₂ u) z = ∫ s in a..b, k₂ z (s : ℂ) * hcEval u (s : ℂ) :=
  hcEval_mkHCSpace_of_mem_closure hD.isBounded _ hz

@[simp, grind =] theorem hcEval_fredholmHCCLM_of_mem_closure {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₂ : ℂ → ℂ → ℂ} (hk₂ : IsUniformKernelHC D k₂)
    (u : HCSpace D) {z : ℂ} (hz : z ∈ closure D) :
    hcEval (fredholmHCCLM hD hk₂ u) z = ∫ s in a..b, k₂ z (s : ℂ) * hcEval u (s : ℂ) :=
  fredholmHCCLM_def hD hk₂ u hz

/-- Joint continuity on `[a, b] × [a, b]` induced by `IsUniformKernelHC D k`. -/
theorem IsUniformKernelHC.continuousOn_Icc_prod {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k : ℂ → ℂ → ℂ} (hk : IsUniformKernelHC D k) :
    ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)) :=
  hk.continuousOn_uncurry.mono (Set.prod_mono hD.Icc_subset_closure hD.Icc_subset_closure)

/-- Restriction compatibility between `volterraHCCLM` and `volterraOpIcc`. -/
theorem restrictIccCLM_volterraHCCLM {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₁ : ℂ → ℂ → ℂ} (hk₁ : IsUniformKernelHC D k₁)
    (u : HCSpace D) :
    restrictIccCLM hD (volterraHCCLM hD hk₁ u) =
      volterraOpIcc a b hD.le k₁ (hk₁.continuousOn_Icc_prod hD) (restrictIccCLM hD u) := by
  ext t
  rw [restrictIccCLM_apply, hcEval_volterraHCCLM_of_mem_closure hD hk₁ u
    (hD.mem_closure_of_mem_Icc t.2),
    complexVolterraIntegral_ofReal_eq hD ((hk₁.isMemHC_right
      (hD.mem_closure_of_mem_Icc t.2)).mul (isMemHC_hcEval u)) t.2,
    volterraOpIcc_apply_of_eqOn hD.le (hk₁.continuousOn_Icc_prod hD) (fun _ ↦ rfl) t]

/-- Restriction compatibility between `fredholmHCCLM` and `fredholmOpIcc`. -/
theorem restrictIccCLM_fredholmHCCLM {a b : ℝ} {D : Set ℂ}
    (hD : IsAdmissibleStripImageDomain a b D) {k₂ : ℂ → ℂ → ℂ} (hk₂ : IsUniformKernelHC D k₂)
    (u : HCSpace D) :
    restrictIccCLM hD (fredholmHCCLM hD hk₂ u) =
      fredholmOpIcc a b hD.le k₂ (hk₂.continuousOn_Icc_prod hD) (restrictIccCLM hD u) := by
  ext t
  rw [restrictIccCLM_apply, hcEval_fredholmHCCLM_of_mem_closure hD hk₂ u
    (hD.mem_closure_of_mem_Icc t.2),
    fredholmOpIcc_apply_of_eqOn hD.le (hk₂.continuousOn_Icc_prod hD) (fun _ ↦ rfl) t]

end Papers.arxiv_2503_11569
