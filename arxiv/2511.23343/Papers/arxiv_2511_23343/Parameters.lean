module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchwarzFunction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Analysis.Complex.AnalyticBoundaryExtension.Extension
import PaperLib.Analysis.Complex.WarschawskiApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization

/-!
# Stage Parameters, Conformal Extension, Scale Sequences, and Boundary Nets

Geometric and analytic stage setup for constructing entire functions of small order realizing a
bounded simply connected planar domain `U ⊆ ℂ` with regular analytic boundary as a univalent
wandering domain, proved under standard Lean axioms.

## Main declarations

* `IsNormalizedAnalyticDomain`, `riemannExtRadius`, `riemannMapExt`, `riemannMapInv`,
  `domainLipConst`: conformal extension `φ_U` onto `Metric.ball 0 (1 + 2 * ρ_ext)`, its
  holomorphic inverse `φ_U⁻¹`, and bi-Lipschitz constant `C_U ≥ 2`.
* `IsAdmissibleScaleSeq`, `collarRadius`, `midRadius`, `scaleGap`, `collarDomain`,
  `midCollarDomain`, `domainOuterRadius`: scale sequences `{τ_k}`, collar radii `ρ_k`, mid-radii
  `r_k`, gaps `γ_k`, nested collar domains `U_k`, `V_{k+1}`, and outer radius `A_U`.
* `doubleExpScaleSeq`, `exists_doubleExpScaleSeq_admissible`,
  `iteratedExp_alpha_violates_C1_disproof`, `exists_iteratedExp_alpha_div_seven_admissible`:
  explicit admissible scale sequences and disproof/repair of the unscaled iterated exponential.
* `tau_pow_growth`, `tau_inv_tsum_bounds`, `tau_inv_sq_tsum_bounds`,
  `tau1_a_strict_lt_j_eq_one_disproof`, `tau_three_pow_mul_log_lt_collarRadius`,
  `scaleGap_bounds`, `collarRadius_zero_lt_riemannExtRadius`,
  `injOn_closure_collarDomain_of_approx`, `injOn_midCollarDomain_of_approx_collarDomain`:
  quantitative growth, series, collar-gap, and univalence thresholds.
* `boundaryNetCard`, `boundaryNet`, `exists_threshold_boundaryNet`,
  `frontier_subset_closure_iUnion_boundaryNet`: separated, `1 / k`-dense finite nets
  `Q_k ⊂ ∂U_k` accumulating at every point of `∂U`.

## Source correspondence

Formalizes Section 4.1 (`Setting the Stage`, lines 545–711) and `\label{eq:gammak}` (lines
1048–1056) of `arXiv:2511.23343v1`: `\label{cond:2}`, `\label{cond:1}` (`IsAdmissibleScaleSeq`),
Remark 4.1 (`doubleExpScaleSeq`, `iteratedExp_alpha_violates_C1_disproof`,
`exists_iteratedExp_alpha_div_seven_admissible`), `\label{prop:tau1}` parts (a)–(d),
`\label{eq:derivative_phiU}`, `\label{eq:points_Qk}`, and `\label{eq:gammak}`.

## Formalization notes

* In Remark 4.1 (second bullet) of `arXiv:2511.23343v1`, `τ_{k+1} = exp(ι · τ_k^α)`
  (`0 < ι ≤ 1 / 11`) violates `(C1)` (`iteratedExp_alpha_violates_C1_disproof`); replacing `α`
  by `α / 7` repairs the example (`exists_iteratedExp_alpha_div_seven_admissible`).
* In Proposition 4.2 part (a) of `arXiv:2511.23343v1`, `log^2(τ_j) / τ_j < log^2(τ_1) / τ_1`
  is non-strict (`≤`) at `j = 1` and strict (`<`) for `j ≥ 2`
  (`tau1_a_strict_lt_j_eq_one_disproof`, `tau_inv_tsum_bounds`).
-/

public section

namespace Papers.arxiv_2511_23343

open Bornology Filter Metric Set Topology
open scoped Real

/-! ### 1. Normalized Analytic-Boundary Domains and Conformal Extension -/

section NormalizedAnalyticDomain

/-- A bounded, simply connected, open domain `U ⊆ ℂ` containing `0` whose frontier is a regular
analytic curve. -/
def IsNormalizedAnalyticDomain (U : Set ℂ) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
    Complex.IsRegularAnalyticCurve (frontier U) ∧ (0 : ℂ) ∈ U
theorem isNormalizedAnalyticDomain_def : IsNormalizedAnalyticDomain = fun U ↦
    IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Complex.IsRegularAnalyticCurve (frontier U) ∧ (0 : ℂ) ∈ U := by rfl
@[simp] theorem isNormalizedAnalyticDomain_iff (U : Set ℂ) : IsNormalizedAnalyticDomain U ↔
    IsOpen U ∧ Bornology.IsBounded U ∧ IsSimplyConnected U ∧
      Complex.IsRegularAnalyticCurve (frontier U) ∧ (0 : ℂ) ∈ U := by rfl

/-- A normalized analytic domain is connected. -/
theorem IsNormalizedAnalyticDomain.isConnected {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    IsConnected U := hU.2.2.1.isPathConnected.isConnected

/-- A normalized analytic domain is a proper subset of `ℂ`. -/
theorem IsNormalizedAnalyticDomain.ne_univ {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    U ≠ Set.univ := fun hEq ↦ by
  obtain ⟨R, hR⟩ := hU.2.1.subset_closedBall (0 : ℂ)
  have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := hR (hEq ▸ mem_univ _)
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [le_max_right R 0])] at hmem
  linarith [le_max_left R 0]

private lemma exists_biLipschitz_const_of_conformal_ball {Φ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdiff : DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + 2 * ρ)))
    (hinj : InjOn Φ (ball (0 : ℂ) (1 + 2 * ρ)))
    (hderiv : ∀ z ∈ ball (0 : ℂ) (1 + 2 * ρ), deriv Φ z ≠ 0) :
    ∃ C : ℝ, 2 ≤ C ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (1 + ρ), ∀ w₂ ∈ closedBall (0 : ℂ) (1 + ρ),
        ‖Φ w₁ - Φ w₂‖ ≤ C * ‖w₁ - w₂‖) ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (1 + ρ), ∀ w₂ ∈ closedBall (0 : ℂ) (1 + ρ),
        ‖w₁ - w₂‖ ≤ C * ‖Φ w₁ - Φ w₂‖) ∧
      (∀ w ∈ closedBall (0 : ℂ) (1 + ρ), C⁻¹ ≤ ‖deriv Φ w‖ ∧ ‖deriv Φ w‖ ≤ C) := by
  classical
  let K : Set ℂ := closedBall (0 : ℂ) (1 + ρ)
  have hKsub : K ⊆ ball (0 : ℂ) (1 + 2 * ρ) := closedBall_subset_ball (by linarith)
  have hKcpt := isCompact_closedBall (0 : ℂ) (1 + ρ)
  have hKne : K.Nonempty := ⟨0, mem_closedBall_self (by linarith)⟩
  have hΦ_an := hdiff.analyticOnNhd isOpen_ball; have hderiv_cont := hΦ_an.deriv.continuousOn
  obtain ⟨w_max, _, hw_max⟩ := hKcpt.exists_isMaxOn hKne (hderiv_cont.norm.mono hKsub)
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := hKcpt.exists_isMinOn hKne (hderiv_cont.norm.mono hKsub)
  have hm1_pos : 0 < ‖deriv Φ w_min‖ := norm_pos_iff.mpr (hderiv w_min (hKsub hw_min_mem))
  let q : ℂ × ℂ → ℝ := fun p ↦
    if p.1 = p.2 then ‖deriv Φ p.1‖ else ‖Φ p.1 - Φ p.2‖ / ‖p.1 - p.2‖
  have hq_cont : ContinuousOn q (K ×ˢ K) := fun p hp ↦ by
    have hp1 := hKsub hp.1; have hp2 := hKsub hp.2
    refine ContinuousAt.continuousWithinAt ?_
    by_cases heq : p.1 = p.2
    · rw [Metric.continuousAt_iff]; intro ε hε
      have hnhds1 : ∀ᶠ z : ℂ × ℂ in 𝓝 p,
          ‖Φ z.1 - Φ z.2 - (z.1 - z.2) * deriv Φ p.1‖ ≤ (ε / 2) * ‖z.1 - z.2‖ := by
        rw [show p = (p.1, p.1) from Prod.ext rfl heq.symm]
        simpa [smul_eq_mul] using ((hΦ_an p.1 hp1).hasStrictDerivAt).isLittleO.bound (half_pos hε)
      have hnhds2 : ∀ᶠ z : ℂ × ℂ in 𝓝 p, dist ‖deriv Φ z.1‖ ‖deriv Φ p.1‖ < ε :=
        ((hderiv_cont.norm.continuousAt (isOpen_ball.mem_nhds hp1)).comp
          continuous_fst.continuousAt).eventually (Metric.ball_mem_nhds _ hε)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hnhds1.and hnhds2)
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩; obtain ⟨h1, h2⟩ := hball hz
      rw [show q p = ‖deriv Φ p.1‖ from ite_eq_left_iff.mpr fun h ↦ absurd heq h]
      dsimp only [q]; split_ifs with hz_eq
      · exact h2
      · rw [Real.dist_eq]; have hpos : 0 < ‖z.1 - z.2‖ := norm_sub_pos_iff.mpr hz_eq
        have hdiv : |‖Φ z.1 - Φ z.2‖ / ‖z.1 - z.2‖ - ‖deriv Φ p.1‖| ≤ ε / 2 := by
          rw [show ‖Φ z.1 - Φ z.2‖ / ‖z.1 - z.2‖ - ‖deriv Φ p.1‖ =
              (‖Φ z.1 - Φ z.2‖ - ‖z.1 - z.2‖ * ‖deriv Φ p.1‖) / ‖z.1 - z.2‖ by
              field_simp [hpos.ne'], abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← norm_mul]
          exact (abs_norm_sub_norm_le _ _).trans h1
        linarith
    · exact (((hdiff.continuousOn.continuousAt (isOpen_ball.mem_nhds hp1)).comp
        continuous_fst.continuousAt |>.sub ((hdiff.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hp2)).comp continuous_snd.continuousAt)).norm.div
        (continuous_fst.sub continuous_snd).continuousAt.norm
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))).congr
        (Filter.eventually_of_mem (isClosed_diagonal.isOpen_compl.mem_nhds heq)
          fun z hz ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hz).symm)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    (hKcpt.prod hKcpt).exists_isMinOn (hKne.prod hKne) hq_cont
  have hm2_pos : 0 < q p_min := by
    dsimp only [q]; split_ifs with heq
    · exact norm_pos_iff.mpr (hderiv p_min.1 (hKsub hp_min_mem.1))
    · exact div_pos
        (norm_sub_pos_iff.mpr fun h ↦ heq (hinj (hKsub hp_min_mem.1) (hKsub hp_min_mem.2) h))
        (norm_sub_pos_iff.mpr heq)
  let C : ℝ := max (max 2 ‖deriv Φ w_max‖) (max (‖deriv Φ w_min‖)⁻¹ (q p_min)⁻¹)
  have hM1C : ‖deriv Φ w_max‖ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm1C : (‖deriv Φ w_min‖)⁻¹ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm2C : (q p_min)⁻¹ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, le_trans (le_max_left _ _) (le_max_left _ _),
    fun w₁ hw₁ w₂ hw₂ ↦ Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (C := C)
      (fun w hw ↦ hdiff.differentiableAt (isOpen_ball.mem_nhds (hKsub hw)))
      (fun w hw ↦ (hw_max hw).trans hM1C) (convex_closedBall (0 : ℂ) (1 + ρ)) hw₂ hw₁,
    fun w₁ hw₁ w₂ hw₂ ↦ ?_, fun w hw ↦
      ⟨(inv_anti₀ (inv_pos.mpr hm1_pos) hm1C).trans_eq (inv_inv _) |>.trans (hw_min hw),
        (hw_max hw).trans hM1C⟩⟩
  by_cases heq : w₁ = w₂
  · simp [heq]
  · have hle : q p_min ≤ ‖Φ w₁ - Φ w₂‖ / ‖w₁ - w₂‖ := by
      simpa [q, heq] using hp_min (show (w₁, w₂) ∈ K ×ˢ K from ⟨hw₁, hw₂⟩)
    exact (inv_mul_cancel_left₀ hm2_pos.ne' _).symm.trans_le
      ((mul_le_mul_of_nonneg_left ((le_div_iff₀ (norm_sub_pos_iff.mpr heq)).mp hle)
        (inv_nonneg.mpr hm2_pos.le)).trans (mul_le_mul_of_nonneg_right hm2C (norm_nonneg _)))

private lemma exists_riemannMapExt_spec {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    ∃ (ρ : ℝ) (Φ : ℂ → ℂ) (C : ℝ),
      0 < ρ ∧ Φ 0 = 0 ∧ DifferentiableOn ℂ Φ (ball (0 : ℂ) (1 + 2 * ρ)) ∧
      InjOn Φ (ball (0 : ℂ) (1 + 2 * ρ)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + 2 * ρ), deriv Φ z ≠ 0) ∧ BijOn Φ (ball (0 : ℂ) 1) U ∧ 2 ≤ C ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (1 + ρ), ∀ w₂ ∈ closedBall (0 : ℂ) (1 + ρ),
        ‖Φ w₁ - Φ w₂‖ ≤ C * ‖w₁ - w₂‖) ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (1 + ρ), ∀ w₂ ∈ closedBall (0 : ℂ) (1 + ρ),
        ‖w₁ - w₂‖ ≤ C * ‖Φ w₁ - Φ w₂‖) ∧
      (∀ w ∈ closedBall (0 : ℂ) (1 + ρ), C⁻¹ ≤ ‖deriv Φ w‖ ∧ ‖deriv Φ w‖ ≤ C) := by
  classical
  obtain ⟨ψ, hψ⟩ :=
    TauCeti.exists_isNormalizedRiemannMapOn hU.1 hU.2.2.1 hU.ne_univ hU.2.2.2.2
  let φ : ℂ → ℂ := Function.invFunOn ψ U
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    hψ.image_eq ▸ DifferentiableOn.invFunOn hψ.differentiableOn hU.1 hψ.injOn
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) U :=
    ⟨fun w hw ↦ Function.invFunOn_mem (by rwa [← hψ.image_eq] at hw),
      hψ.image_eq ▸ Function.invFunOn_injOn_image ψ U,
      fun z hz ↦ ⟨ψ z, hψ.mapsTo hz, hψ.bijOn.invOn_invFunOn.1 hz⟩⟩
  have hφ0 : φ 0 = 0 := by
    have h := hψ.bijOn.invOn_invFunOn.1 hU.2.2.2.2; rwa [hψ.map_base] at h
  obtain ⟨ρ₀, hρ₀, Φ, hΦ_diff, hΦ_inj, hΦ_eq, hΦ_deriv⟩ :=
    Complex.exists_conformal_extension_ball_of_isRegularAnalyticCurve hU.1 hU.isConnected
      hU.2.1 hU.2.2.1 hU.2.2.2.1 hφ_diff hφ_bij
  rw [← show 1 + 2 * (ρ₀ / 2) = 1 + ρ₀ by ring] at hΦ_diff hΦ_inj hΦ_deriv
  obtain ⟨C, h2C, hlip, hbilip, hderC⟩ :=
    exists_biLipschitz_const_of_conformal_ball (half_pos hρ₀) hΦ_diff hΦ_inj hΦ_deriv
  exact ⟨ρ₀ / 2, Φ, C, half_pos hρ₀, by rw [hΦ_eq (mem_ball_self zero_lt_one), hφ0], hΦ_diff,
    hΦ_inj, hΦ_deriv, hφ_bij.congr hΦ_eq.symm, h2C, hlip, hbilip, hderC⟩

private noncomputable def riemannExtTriple (U : Set ℂ) : ℝ × (ℂ → ℂ) × ℝ := by
  classical
  exact if hU : IsNormalizedAnalyticDomain U then
    let h := exists_riemannMapExt_spec hU
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  else (1, id, 2)

/-- Radius increment `ρ_ext > 0` for the conformal extension of the normalized Riemann map. -/
noncomputable def riemannExtRadius (U : Set ℂ) : ℝ := (riemannExtTriple U).1
/-- Normalized conformal extension `φ_U : ℂ → ℂ` on `Metric.ball 0 (1 + 2 * riemannExtRadius U)`
mapping `Metric.ball 0 1` bijectively onto `U` with `φ_U 0 = 0`. -/
noncomputable def riemannMapExt (U : Set ℂ) : ℂ → ℂ := (riemannExtTriple U).2.1
/-- Holomorphic inverse `φ_U⁻¹` of `riemannMapExt U` on the extended disc. -/
noncomputable def riemannMapInv (U : Set ℂ) : ℂ → ℂ :=
  Function.invFunOn (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U))
/-- Bi-Lipschitz and derivative-bound constant `C_U ≥ 2` on `closedBall 0 (1 + ρ_ext)`. -/
noncomputable def domainLipConst (U : Set ℂ) : ℝ := (riemannExtTriple U).2.2
theorem riemannMapInv_def (U : Set ℂ) : riemannMapInv U =
    Function.invFunOn (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) := by rfl
@[simp] theorem riemannMapInv_apply (U : Set ℂ) (z : ℂ) : riemannMapInv U z =
    Function.invFunOn (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) z := by rfl

private lemma riemannExtTriple_spec {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    0 < riemannExtRadius U ∧ riemannMapExt U 0 = 0 ∧
      DifferentiableOn ℂ (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) ∧
      InjOn (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + 2 * riemannExtRadius U), deriv (riemannMapExt U) z ≠ 0) ∧
      BijOn (riemannMapExt U) (ball (0 : ℂ) 1) U ∧ 2 ≤ domainLipConst U ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U),
        ∀ w₂ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U),
          ‖riemannMapExt U w₁ - riemannMapExt U w₂‖ ≤ domainLipConst U * ‖w₁ - w₂‖) ∧
      (∀ w₁ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U),
        ∀ w₂ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U),
          ‖w₁ - w₂‖ ≤ domainLipConst U * ‖riemannMapExt U w₁ - riemannMapExt U w₂‖) ∧
      (∀ w ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U),
        (domainLipConst U)⁻¹ ≤ ‖deriv (riemannMapExt U) w‖ ∧
          ‖deriv (riemannMapExt U) w‖ ≤ domainLipConst U) := by
  classical
  have hteq : riemannExtTriple U =
      let h := exists_riemannMapExt_spec hU
      (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose) := by
    dsimp only [riemannExtTriple]; exact dite_eq_left_of_eq_true (eq_true hU)
  dsimp only [riemannExtRadius, riemannMapExt, domainLipConst]; rw [hteq]
  exact (exists_riemannMapExt_spec hU).choose_spec.choose_spec.choose_spec

/-- Positivity of `riemannExtRadius U`. -/
theorem riemannExtRadius_pos {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    0 < riemannExtRadius U := (riemannExtTriple_spec hU).1
/-- The normalized conformal extension fixes the origin. -/
theorem riemannMapExt_zero {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    riemannMapExt U 0 = 0 := (riemannExtTriple_spec hU).2.1
/-- Holomorphicity of `riemannMapExt U` on `Metric.ball 0 (1 + 2 * riemannExtRadius U)`. -/
theorem differentiableOn_riemannMapExt {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    DifferentiableOn ℂ (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :=
  (riemannExtTriple_spec hU).2.2.1
/-- Injectivity of `riemannMapExt U` on `Metric.ball 0 (1 + 2 * riemannExtRadius U)`. -/
theorem injOn_riemannMapExt {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    InjOn (riemannMapExt U) (ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :=
  (riemannExtTriple_spec hU).2.2.2.1
/-- Nonvanishing of `deriv (riemannMapExt U)` on the extended disc. -/
theorem deriv_riemannMapExt_ne_zero {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    ∀ z ∈ ball (0 : ℂ) (1 + 2 * riemannExtRadius U), deriv (riemannMapExt U) z ≠ 0 :=
  (riemannExtTriple_spec hU).2.2.2.2.1
/-- Bijectivity of `riemannMapExt U` from the unit disc onto `U`. -/
theorem bijOn_riemannMapExt_unitBall {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    BijOn (riemannMapExt U) (ball (0 : ℂ) 1) U := (riemannExtTriple_spec hU).2.2.2.2.2.1
/-- The bi-Lipschitz constant satisfies `2 ≤ domainLipConst U`. -/
theorem two_le_domainLipConst {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    2 ≤ domainLipConst U := (riemannExtTriple_spec hU).2.2.2.2.2.2.1
/-- Upper Lipschitz bound for `riemannMapExt U` on `closedBall 0 (1 + riemannExtRadius U)`. -/
theorem norm_riemannMapExt_sub_le {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U))
    (hw₂ : w₂ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U)) :
    ‖riemannMapExt U w₁ - riemannMapExt U w₂‖ ≤ domainLipConst U * ‖w₁ - w₂‖ :=
  (riemannExtTriple_spec hU).2.2.2.2.2.2.2.1 w₁ hw₁ w₂ hw₂
/-- Lower Lipschitz bound for `riemannMapExt U` on `closedBall 0 (1 + riemannExtRadius U)`. -/
theorem norm_sub_le_domainLipConst_mul_norm_riemannMapExt_sub {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U))
    (hw₂ : w₂ ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U)) :
    ‖w₁ - w₂‖ ≤ domainLipConst U * ‖riemannMapExt U w₁ - riemannMapExt U w₂‖ :=
  (riemannExtTriple_spec hU).2.2.2.2.2.2.2.2.1 w₁ hw₁ w₂ hw₂
/-- Two-sided derivative bounds for `riemannMapExt U` on `closedBall 0 (1 + ρ_ext)`. -/
theorem norm_deriv_riemannMapExt_bounds {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U)) :
    (domainLipConst U)⁻¹ ≤ ‖deriv (riemannMapExt U) w‖ ∧
      ‖deriv (riemannMapExt U) w‖ ≤ domainLipConst U :=
  (riemannExtTriple_spec hU).2.2.2.2.2.2.2.2.2 w hw

/-- Openness of the image of any concentric subdisc under `riemannMapExt U`. -/
theorem isOpen_image_riemannMapExt_ball {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U)) :
    IsOpen (riemannMapExt U '' ball (0 : ℂ) r) :=
  TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
    ((differentiableOn_riemannMapExt hU).mono (ball_subset_ball hr.2.le))
    ((injOn_riemannMapExt hU).mono (ball_subset_ball hr.2.le))
/-- Closure of `riemannMapExt U '' ball 0 r` equals `riemannMapExt U '' closedBall 0 r`. -/
theorem closure_image_riemannMapExt_ball {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U)) :
    closure (riemannMapExt U '' ball (0 : ℂ) r) = riemannMapExt U '' closedBall (0 : ℂ) r := by
  have hcl_sub := closedBall_subset_ball (x := (0 : ℂ)) hr.2
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      ((differentiableOn_riemannMapExt hU).continuousOn.mono hcl_sub)).isClosed) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hca := (differentiableOn_riemannMapExt hU).continuousOn.continuousAt
    (isOpen_ball.mem_nhds (hcl_sub hw))
  rw [mem_closure_iff_nhds]; intro s hs
  obtain ⟨u, hu, hub⟩ := mem_closure_iff_nhds.mp (closure_ball (0 : ℂ) hr.1.ne' ▸ hw) _
    (hca.preimage_mem_nhds hs)
  exact ⟨riemannMapExt U u, hu, mem_image_of_mem _ hub⟩
/-- Frontier of `riemannMapExt U '' ball 0 r` equals `riemannMapExt U '' sphere 0 r`. -/
theorem frontier_image_riemannMapExt_ball {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U)) :
    frontier (riemannMapExt U '' ball (0 : ℂ) r) = riemannMapExt U '' sphere (0 : ℂ) r := by
  rw [frontier, closure_image_riemannMapExt_ball hU hr,
    (isOpen_image_riemannMapExt_ball hU hr).interior_eq, ← Metric.closedBall_sdiff_ball]
  have hinj := (injOn_riemannMapExt hU).mono (closedBall_subset_ball (x := (0 : ℂ)) hr.2)
  ext z; simp only [Set.mem_sdiff, mem_image]
  exact ⟨fun ⟨⟨w, hw, h⟩, hn⟩ ↦ ⟨w, ⟨hw, fun h' ↦ hn ⟨w, h', h⟩⟩, h⟩,
    fun ⟨w, ⟨hw, hn⟩, h⟩ ↦ ⟨⟨w, hw, h⟩, fun ⟨w', h', he⟩ ↦
      hn (hinj (ball_subset_closedBall h') hw (he.trans h.symm) ▸ h')⟩⟩
/-- The closure of `U` is the image of the closed unit disc under `riemannMapExt U`. -/
theorem closure_eq_image_closedBall_one {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    closure U = riemannMapExt U '' closedBall (0 : ℂ) 1 := by
  conv_lhs => rw [← (bijOn_riemannMapExt_unitBall hU).image_eq]
  exact closure_image_riemannMapExt_ball hU ⟨zero_lt_one, by linarith [riemannExtRadius_pos hU]⟩
/-- The frontier of `U` is the image of the unit circle under `riemannMapExt U`. -/
theorem frontier_eq_image_sphere_one {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    frontier U = riemannMapExt U '' sphere (0 : ℂ) 1 := by
  conv_lhs => rw [← (bijOn_riemannMapExt_unitBall hU).image_eq]
  exact frontier_image_riemannMapExt_ball hU ⟨zero_lt_one, by linarith [riemannExtRadius_pos hU]⟩
/-- Holomorphicity of `riemannMapInv U` on the extended conformal image. -/
theorem differentiableOn_riemannMapInv {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    DifferentiableOn ℂ (riemannMapInv U)
      (riemannMapExt U '' ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :=
  DifferentiableOn.invFunOn (differentiableOn_riemannMapExt hU) isOpen_ball
    (injOn_riemannMapExt hU)
/-- Left inverse identity `riemannMapInv U (riemannMapExt U z) = z` on the extended disc. -/
theorem riemannMapInv_leftInv {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :
    riemannMapInv U (riemannMapExt U z) = z := (injOn_riemannMapExt hU).leftInvOn_invFunOn hz
/-- Right inverse identity `riemannMapExt U (riemannMapInv U w) = w` on the extended image. -/
theorem riemannMapInv_rightInv {U : Set ℂ}
    {w : ℂ} (hw : w ∈ riemannMapExt U '' ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :
    riemannMapExt U (riemannMapInv U w) = w := Function.invFunOn_eq hw
/-- The inverse conformal map `riemannMapInv U` fixes the origin. -/
theorem riemannMapInv_zero {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    riemannMapInv U 0 = 0 := by
  conv_lhs => rw [← riemannMapExt_zero hU]
  exact riemannMapInv_leftInv hU (mem_ball_self (by linarith [riemannExtRadius_pos hU]))
/-- Two-sided derivative bounds for `riemannMapInv U` on
`riemannMapExt U '' closedBall 0 (1 + riemannExtRadius U)`. -/
theorem norm_deriv_riemannMapInv_bounds {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {z : ℂ} (hz : z ∈ riemannMapExt U '' closedBall (0 : ℂ) (1 + riemannExtRadius U)) :
    (domainLipConst U)⁻¹ ≤ ‖deriv (riemannMapInv U) z‖ ∧
      ‖deriv (riemannMapInv U) z‖ ≤ domainLipConst U := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hw_ball : w ∈ ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    closedBall_subset_ball (by linarith [riemannExtRadius_pos hU]) hw
  have hderiv := (TauCeti.hasDerivAt_invFunOn (differentiableOn_riemannMapExt hU) isOpen_ball
    (injOn_riemannMapExt hU) hw_ball).deriv
  have hdw_pos : 0 < ‖deriv (riemannMapExt U) w‖ :=
    norm_pos_iff.mpr (deriv_riemannMapExt_ne_zero hU w hw_ball)
  obtain ⟨hlo, hhi⟩ := norm_deriv_riemannMapExt_bounds hU hw
  rw [riemannMapInv_def, hderiv, norm_inv]
  exact ⟨inv_anti₀ hdw_pos hhi,
    (inv_anti₀ (inv_pos.mpr (by linarith [two_le_domainLipConst hU])) hlo).trans_eq (inv_inv _)⟩

end NormalizedAnalyticDomain

/-! ### 2. Admissible Scale Sequences, Collar Parameters, and Explicit Examples -/

section ScaleSequences

/-- Admissibility predicate for a 1-indexed scale sequence `{τ_k}_{k ≥ 1}` relative to order
parameter `α`: initial bound `exp (exp 1) < τ 1`, monotonicity, and `(C1)`, `(C2)`. -/
def IsAdmissibleScaleSeq (α : ℝ) (τ : ℕ → ℝ) : Prop :=
  Real.exp (Real.exp 1) < τ 1 ∧ (∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → τ (k + 1) ^ 11 ≤ Real.exp (τ k ^ (α / 7))) ∧
    (∀ k : ℕ, 1 ≤ k → Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2)
theorem isAdmissibleScaleSeq_def : IsAdmissibleScaleSeq = fun α τ ↦
    Real.exp (Real.exp 1) < τ 1 ∧ (∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → τ (k + 1) ^ 11 ≤ Real.exp (τ k ^ (α / 7))) ∧
      (∀ k : ℕ, 1 ≤ k → Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2) := by
  rfl
@[simp] theorem isAdmissibleScaleSeq_iff (α : ℝ) (τ : ℕ → ℝ) : IsAdmissibleScaleSeq α τ ↔
    Real.exp (Real.exp 1) < τ 1 ∧ (∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → τ (k + 1) ^ 11 ≤ Real.exp (τ k ^ (α / 7))) ∧
      (∀ k : ℕ, 1 ≤ k → Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2) := by
  rfl

/-- Collar radius increment `ρ_k := 1 / log (log (τ (k + 1)))` (`k ≥ 0`). -/
noncomputable def collarRadius (τ : ℕ → ℝ) (k : ℕ) : ℝ := 1 / Real.log (Real.log (τ (k + 1)))
theorem collarRadius_def : collarRadius = fun τ k ↦ 1 / Real.log (Real.log (τ (k + 1))) := by rfl
@[simp] theorem collarRadius_apply (τ : ℕ → ℝ) (k : ℕ) :
    collarRadius τ k = 1 / Real.log (Real.log (τ (k + 1))) := by rfl
/-- Intermediate radius `r_k := 1 + (ρ_{k+1} + ρ_k) / 2` between `1 + ρ_{k+1}` and `1 + ρ_k`. -/
noncomputable def midRadius (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2
theorem midRadius_def :
    midRadius = fun τ k ↦ 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 := by rfl
@[simp] theorem midRadius_apply (τ : ℕ → ℝ) (k : ℕ) :
    midRadius τ k = 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 := by rfl
/-- Relative collar gap `γ_k := (1 + ρ_k) / r_k - 1`. -/
noncomputable def scaleGap (τ : ℕ → ℝ) (k : ℕ) : ℝ := (1 + collarRadius τ k) / midRadius τ k - 1
theorem scaleGap_def : scaleGap = fun τ k ↦ (1 + collarRadius τ k) / midRadius τ k - 1 := by rfl
@[simp] theorem scaleGap_apply (τ : ℕ → ℝ) (k : ℕ) :
    scaleGap τ k = (1 + collarRadius τ k) / midRadius τ k - 1 := by rfl
/-- Enlarged conformal collar domain `U_k := φ_U (Metric.ball 0 (1 + ρ_k))`. -/
noncomputable def collarDomain (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) : Set ℂ :=
  riemannMapExt U '' ball (0 : ℂ) (1 + collarRadius τ k)
theorem collarDomain_def :
    collarDomain = fun U τ k ↦ riemannMapExt U '' ball (0 : ℂ) (1 + collarRadius τ k) := by rfl
@[simp] theorem collarDomain_apply (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) :
    collarDomain U τ k = riemannMapExt U '' ball (0 : ℂ) (1 + collarRadius τ k) := by rfl
/-- Intermediate conformal collar domain `V_{k+1} := φ_U (Metric.ball 0 r_k)`. -/
noncomputable def midCollarDomain (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) : Set ℂ :=
  riemannMapExt U '' ball (0 : ℂ) (midRadius τ k)
theorem midCollarDomain_def :
    midCollarDomain = fun U τ k ↦ riemannMapExt U '' ball (0 : ℂ) (midRadius τ k) := by rfl
@[simp] theorem midCollarDomain_apply (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) :
    midCollarDomain U τ k = riemannMapExt U '' ball (0 : ℂ) (midRadius τ k) := by rfl
/-- Outer enclosure radius `A_U := Metric.diam (collarDomain U τ 0) + 1`. -/
noncomputable def domainOuterRadius (U : Set ℂ) (τ : ℕ → ℝ) : ℝ :=
  Metric.diam (collarDomain U τ 0) + 1
theorem domainOuterRadius_def :
    domainOuterRadius = fun U τ ↦ Metric.diam (collarDomain U τ 0) + 1 := by rfl
@[simp] theorem domainOuterRadius_apply (U : Set ℂ) (τ : ℕ → ℝ) :
    domainOuterRadius U τ = Metric.diam (collarDomain U τ 0) + 1 := by rfl
/-- Explicit doubly exponential candidate scale sequence `k ↦ exp (exp (2 ^ (k + k₁)))`. -/
noncomputable def doubleExpScaleSeq (k₁ : ℕ) (k : ℕ) : ℝ :=
  Real.exp (Real.exp ((2 : ℝ) ^ (k + k₁)))
theorem doubleExpScaleSeq_def :
    doubleExpScaleSeq = fun k₁ k ↦ Real.exp (Real.exp ((2 : ℝ) ^ (k + k₁))) := by rfl
@[simp] theorem doubleExpScaleSeq_apply (k₁ : ℕ) (k : ℕ) :
    doubleExpScaleSeq k₁ k = Real.exp (Real.exp ((2 : ℝ) ^ (k + k₁))) := by rfl

/-- Monotonicity of an admissible scale sequence on indices `≥ 1`. -/
theorem tau_mono {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : τ j ≤ τ k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m hjm ih => exact ih.trans (hτ.2.1 m (hj.trans hjm))
/-- Every entry `τ k` (`k ≥ 1`) of an admissible scale sequence exceeds `exp (exp 1)`. -/
theorem exp_exp_one_lt_tau {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    {k : ℕ} (hk : 1 ≤ k) : Real.exp (Real.exp 1) < τ k :=
  lt_of_lt_of_le hτ.1 (tau_mono hτ le_rfl hk)
/-- Every entry `τ k` (`k ≥ 1`) satisfies `1 < log (log (τ k))`. -/
theorem one_lt_log_log_tau {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    {k : ℕ} (hk : 1 ≤ k) : 1 < Real.log (Real.log (τ k)) := by
  have h1 := exp_exp_one_lt_tau hτ hk
  have h2 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
  exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h2)).mpr h2
/-- Every entry `τ k` (`k ≥ 1`) of an admissible scale sequence exceeds `1`. -/
theorem one_lt_tau {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    {k : ℕ} (hk : 1 ≤ k) : 1 < τ k :=
  (Real.exp_zero.symm.trans_lt (Real.exp_lt_exp.mpr (Real.exp_pos 1))).trans
    (exp_exp_one_lt_tau hτ hk)
/-- Every collar radius `collarRadius τ k` is positive. -/
theorem collarRadius_pos {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    0 < collarRadius τ k :=
  one_div_pos.mpr
    (lt_trans zero_lt_one (one_lt_log_log_tau hτ (Nat.succ_le_succ (Nat.zero_le k))))
/-- Every collar radius `collarRadius τ k` is strictly less than `1`. -/
theorem collarRadius_lt_one {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    collarRadius τ k < 1 := by
  have h := one_lt_log_log_tau hτ (Nat.succ_le_succ (Nat.zero_le k))
  rw [collarRadius_apply, div_lt_one (lt_trans zero_lt_one h)]; exact h
/-- Each collar radius is at most half of the previous one: `ρ_{k+1} ≤ ρ_k / 2`. -/
theorem collarRadius_succ_le_half {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    collarRadius τ (k + 1) ≤ collarRadius τ k / 2 := by
  have h1 := lt_trans zero_lt_one (one_lt_log_log_tau hτ (Nat.succ_le_succ (Nat.zero_le k)))
  have h2 := lt_trans zero_lt_one (one_lt_log_log_tau hτ (Nat.succ_le_succ (Nat.zero_le (k + 1))))
  have hmul : 2 * Real.log (Real.log (τ (k + 1))) ≤ Real.log (Real.log (τ (k + 2))) := by
    linarith [(div_le_iff₀ h2).mp (hτ.2.2.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))]
  rw [collarRadius_apply, collarRadius_apply, div_div, div_le_div_iff₀ h2 (by positivity)]
  linarith
/-- Geometric decay `collarRadius τ k ≤ collarRadius τ 0 / 2 ^ k`. -/
theorem collarRadius_le_div_two_pow {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    collarRadius τ k ≤ collarRadius τ 0 / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc collarRadius τ (k + 1) ≤ collarRadius τ k / 2 := collarRadius_succ_le_half hτ k
      _ ≤ (collarRadius τ 0 / (2 : ℝ) ^ k) / 2 := by linarith
      _ = collarRadius τ 0 / (2 : ℝ) ^ (k + 1) := by rw [div_div, pow_succ]
/-- Monotonicity of collar radii: `j ≤ k → collarRadius τ k ≤ collarRadius τ j`. -/
theorem collarRadius_anti {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    {j k : ℕ} (hjk : j ≤ k) : collarRadius τ k ≤ collarRadius τ j := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact (collarRadius_succ_le_half hτ m).trans (by linarith [collarRadius_pos hτ m])
/-- Ordering of radii: `1 + ρ_{k+1} < r_k < 1 + ρ_k`. -/
theorem midRadius_bounds {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    1 + collarRadius τ (k + 1) < midRadius τ k ∧ midRadius τ k < 1 + collarRadius τ k := by
  rw [midRadius_apply]
  exact ⟨by linarith [collarRadius_pos hτ k, collarRadius_succ_le_half hτ k],
    by linarith [collarRadius_pos hτ k, collarRadius_succ_le_half hτ k]⟩
/-- Nesting `U ⊆ collarDomain U τ k`. -/
theorem subset_collarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) : U ⊆ collarDomain U τ k := by
  conv_lhs => rw [← (bijOn_riemannMapExt_unitBall hU).image_eq]
  exact collarDomain_apply U τ k ▸
    image_mono (ball_subset_ball (by linarith [collarRadius_pos hτ k]))
/-- Nesting `collarDomain U τ (k + 1) ⊆ midCollarDomain U τ k`. -/
theorem collarDomain_succ_subset_midCollarDomain {U : Set ℂ} {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    collarDomain U τ (k + 1) ⊆ midCollarDomain U τ k :=
  collarDomain_apply U τ (k + 1) ▸ midCollarDomain_apply U τ k ▸
    image_mono (ball_subset_ball (midRadius_bounds hτ k).1.le)
/-- Nesting `midCollarDomain U τ k ⊆ collarDomain U τ k`. -/
theorem midCollarDomain_subset_collarDomain {U : Set ℂ} {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ) (k : ℕ) :
    midCollarDomain U τ k ⊆ collarDomain U τ k :=
  midCollarDomain_apply U τ k ▸ collarDomain_apply U τ k ▸
    image_mono (ball_subset_ball (midRadius_bounds hτ k).2.le)

private lemma one_add_collarRadius_mem_Ioo {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    1 + collarRadius τ k ∈ Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U) :=
  ⟨by linarith [collarRadius_pos hτ k],
    by linarith [collarRadius_anti hτ (Nat.zero_le k), riemannExtRadius_pos hU]⟩
private lemma midRadius_mem_Ioo {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    midRadius τ k ∈ Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U) :=
  ⟨by linarith [(midRadius_bounds hτ k).1, collarRadius_pos hτ (k + 1)],
    by linarith [(midRadius_bounds hτ k).2, collarRadius_anti hτ (Nat.zero_le k),
      riemannExtRadius_pos hU]⟩

/-- Openness of `collarDomain U τ k`. -/
theorem isOpen_collarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) : IsOpen (collarDomain U τ k) :=
  collarDomain_apply U τ k ▸
    isOpen_image_riemannMapExt_ball hU (one_add_collarRadius_mem_Ioo hU hτ hρ k)
/-- Closure of `collarDomain U τ k`. -/
theorem closure_collarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    closure (collarDomain U τ k) =
      riemannMapExt U '' closedBall (0 : ℂ) (1 + collarRadius τ k) :=
  collarDomain_apply U τ k ▸
    closure_image_riemannMapExt_ball hU (one_add_collarRadius_mem_Ioo hU hτ hρ k)
/-- Frontier of `collarDomain U τ k`. -/
theorem frontier_collarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    frontier (collarDomain U τ k) =
      riemannMapExt U '' sphere (0 : ℂ) (1 + collarRadius τ k) :=
  collarDomain_apply U τ k ▸
    frontier_image_riemannMapExt_ball hU (one_add_collarRadius_mem_Ioo hU hτ hρ k)
/-- Openness of `midCollarDomain U τ k`. -/
theorem isOpen_midCollarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) : IsOpen (midCollarDomain U τ k) :=
  midCollarDomain_apply U τ k ▸
    isOpen_image_riemannMapExt_ball hU (midRadius_mem_Ioo hU hτ hρ k)
/-- Closure of `midCollarDomain U τ k`. -/
theorem closure_midCollarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    closure (midCollarDomain U τ k) = riemannMapExt U '' closedBall (0 : ℂ) (midRadius τ k) :=
  midCollarDomain_apply U τ k ▸
    closure_image_riemannMapExt_ball hU (midRadius_mem_Ioo hU hτ hρ k)
/-- Frontier of `midCollarDomain U τ k`. -/
theorem frontier_midCollarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    frontier (midCollarDomain U τ k) = riemannMapExt U '' sphere (0 : ℂ) (midRadius τ k) :=
  midCollarDomain_apply U τ k ▸
    frontier_image_riemannMapExt_ball hU (midRadius_mem_Ioo hU hτ hρ k)
/-- Closure of `collarDomain U τ 0` lies inside `Metric.ball 0 (domainOuterRadius U τ)`. -/
theorem closure_collarDomain_zero_subset_ball_domainOuterRadius {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) :
    closure (collarDomain U τ 0) ⊆ ball (0 : ℂ) (domainOuterRadius U τ) := fun z hz ↦ by
  have hcl_cpt : IsCompact (closure (collarDomain U τ 0)) := by
    rw [closure_collarDomain hU hτ hρ 0]
    exact (isCompact_closedBall (0 : ℂ) (1 + collarRadius τ 0)).image_of_continuousOn
      ((differentiableOn_riemannMapExt hU).continuousOn.mono
        (closedBall_subset_ball (by linarith [riemannExtRadius_pos hU])))
  rw [mem_ball, domainOuterRadius_apply]
  exact ((Metric.dist_le_diam_of_mem hcl_cpt.isBounded hz
    (subset_closure (subset_collarDomain hU hτ 0 hU.2.2.2.2))).trans_eq
      (Metric.diam_closure (s := collarDomain U τ 0))).trans_lt (lt_add_one _)

private lemma half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial, Nat.cast_one, div_one] at h; linarith
private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := n) (by norm_num)]
private lemma succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ']; omega
private lemma collarRadius_zero_lt_of_exp_exp_lt {τ : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hT : Real.exp (Real.exp L) < τ 1) : collarRadius τ 0 < 1 / L := by
  have h1 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hT)).mpr hT
  have h2 := (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) h1)).mpr h1
  exact collarRadius_apply τ 0 ▸ one_div_lt_one_div_of_lt hL h2

/-- For every `α ∈ (0, 1)` and lower bound `M`, choosing `k₁` sufficiently large makes
`doubleExpScaleSeq k₁` an admissible scale sequence with `M < doubleExpScaleSeq k₁ 1`. -/
theorem exists_doubleExpScaleSeq_admissible {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ k₁ : ℕ, IsAdmissibleScaleSeq α (doubleExpScaleSeq k₁) ∧ M < doubleExpScaleSeq k₁ 1 := by
  let B : ℝ := max (max 1 (182 / α)) (max 0 M + 1)
  have hB_le : ∀ k : ℕ, B ≤ (2 : ℝ) ^ (k + Nat.ceil B) := fun k ↦ (Nat.le_ceil B).trans
    ((by exact_mod_cast Nat.le_add_left _ _ : (Nat.ceil B : ℝ) ≤ _).trans (nat_le_two_pow _))
  refine ⟨Nat.ceil B, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact doubleExpScaleSeq_apply _ 1 ▸ Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right 1 _))))
  · intro k _; simp only [doubleExpScaleSeq_apply]
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) (by omega)))
  · intro k _; simp only [doubleExpScaleSeq_apply]; set x : ℝ := (2 : ℝ) ^ (k + Nat.ceil B)
    have hx1 : 1 ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans (hB_le k)
    have hxα : 182 / α ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans (hB_le k)
    have hlog11 : Real.log 11 ≤ 11 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h13 : 13 ≤ α / 14 * x := by linarith [(div_le_iff₀ hα.1).mp hxα]
    have hquad : Real.log 11 + 2 * x ≤ α / 7 * Real.exp x :=
      (by nlinarith : Real.log 11 + 2 * x ≤ 13 * x).trans <|
        (mul_le_mul_of_nonneg_right h13 (by linarith)).trans <|
          (by ring : α / 14 * x * x = α / 7 * (x ^ 2 / 2)).trans_le <|
            mul_le_mul_of_nonneg_left (half_sq_le_exp (by linarith)) (by linarith [hα.1])
    have hstep : 11 * Real.exp (2 * x) ≤ Real.exp (α / 7 * Real.exp x) := by
      rw [show (11 : ℝ) * Real.exp (2 * x) = Real.exp (Real.log 11 + 2 * x) by
        rw [Real.exp_add, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr hquad
    rw [← Real.exp_nat_mul, show (2 : ℝ) ^ (k + 1 + Nat.ceil B) = 2 * x by
      dsimp only [x]; rw [show k + 1 + Nat.ceil B = (k + Nat.ceil B) + 1 by omega, pow_succ'],
      show (Real.exp (Real.exp x)) ^ (α / 7) = Real.exp (α / 7 * Real.exp x) by
        rw [← Real.exp_mul, mul_comm]]
    exact Real.exp_le_exp.mpr (by simpa using hstep)
  · intro k _; simp only [doubleExpScaleSeq_apply, Real.log_exp]
    rw [show (2 : ℝ) ^ (k + 1 + Nat.ceil B) = 2 * (2 : ℝ) ^ (k + Nat.ceil B) by
      rw [show k + 1 + Nat.ceil B = (k + Nat.ceil B) + 1 by omega, pow_succ'],
      div_le_iff₀ (by positivity)]
    linarith
  · rw [doubleExpScaleSeq_apply]
    have hMB : M < (2 : ℝ) ^ (1 + Nat.ceil B) :=
      (by linarith [le_max_right (max 1 (182 / α)) (max 0 M + 1), le_max_right (0 : ℝ) M] :
        M < B).trans_le (hB_le 1)
    linarith [Real.add_one_le_exp ((2 : ℝ) ^ (1 + Nat.ceil B)),
      Real.add_one_le_exp (Real.exp ((2 : ℝ) ^ (1 + Nat.ceil B)))]

/-- Disproof of the unscaled iterated exponential example: for every `α ∈ (0, 1)` and
`ι ∈ (0, 1 / 11]`, no sequence satisfying `τ (k + 1) = exp (ι * τ k ^ α)` for `k ≥ 1` can be
admissible because `(C1)` fails once `τ k` grows past `(1 / (11 * ι)) ^ (7 / (6 * α))`. -/
theorem iteratedExp_alpha_violates_C1_disproof {α ι : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hι : ι ∈ Ioc (0 : ℝ) (1 / 11)) {τ : ℕ → ℝ}
    (hrec : ∀ k : ℕ, 1 ≤ k → τ (k + 1) = Real.exp (ι * τ k ^ α)) :
    ¬ IsAdmissibleScaleSeq α τ := fun hτ ↦ by
  have hlog2 : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.log (Real.log (τ (n + 1))) := fun n ↦ by
    induction n with
    | zero => simpa using (one_lt_log_log_tau hτ le_rfl).le
    | succ n ih =>
      have hpos := lt_trans zero_lt_one (one_lt_log_log_tau hτ (by omega : 1 ≤ n + 2))
      rw [pow_succ']
      linarith [(div_le_iff₀ hpos).mp (hτ.2.2.2 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))]
  have htau_ge : ∀ n : ℕ, (n : ℝ) ≤ τ (n + 1) := fun n ↦ by
    have hlt := one_lt_tau hτ (Nat.succ_le_succ (Nat.zero_le n))
    linarith [(nat_le_two_pow n).trans (hlog2 n),
      Real.log_le_sub_one_of_pos (Real.log_pos hlt), Real.log_le_sub_one_of_pos (by linarith)]
  let n : ℕ := Nat.ceil ((1 / (11 * ι)) ^ (7 / (6 * α))) + 1
  have hbase_pos : 0 < 1 / (11 * ι) := by have := hι.1; positivity
  have htn_gt : (1 / (11 * ι)) ^ (7 / (6 * α)) < τ (n + 1) := by
    have h1 := Nat.le_ceil ((1 / (11 * ι)) ^ (7 / (6 * α)))
    have h2 : (n : ℝ) = (Nat.ceil ((1 / (11 * ι)) ^ (7 / (6 * α))) : ℝ) + 1 := by simp [n]
    linarith [htau_ge n]
  have htn_pos := lt_trans zero_lt_one (one_lt_tau hτ (Nat.succ_le_succ (Nat.zero_le n)))
  have hrpow : 1 / (11 * ι) < τ (n + 1) ^ (6 * α / 7) := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) htn_gt
      (show (0 : ℝ) < 6 * α / 7 by linarith [hα.1])
    rwa [← Real.rpow_mul hbase_pos.le,
      show 7 / (6 * α) * (6 * α / 7) = 1 by field_simp [hα.1.ne'], Real.rpow_one] at hlt
  have hmul : 1 < 11 * ι * τ (n + 1) ^ (6 * α / 7) := by
    linarith [(div_lt_iff₀ (show (0 : ℝ) < 11 * ι by linarith [hι.1])).mp hrpow]
  have hcomp : τ (n + 1) ^ (α / 7) < 11 * ι * τ (n + 1) ^ α := by
    have hlt := mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos htn_pos (α / 7))
    rwa [one_mul, mul_assoc, ← Real.rpow_add htn_pos, show 6 * α / 7 + α / 7 = α by ring] at hlt
  have hc1 := hτ.2.2.1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [hrec (n + 1) (Nat.succ_le_succ (Nat.zero_le n)), ← Real.exp_nat_mul] at hc1
  have hlexp : 11 * ι * τ (n + 1) ^ α ≤ τ (n + 1) ^ (α / 7) := by
    simpa [mul_assoc] using Real.exp_le_exp.mp hc1
  linarith

/-- Repaired iterated exponential scale sequence: for `α ∈ (0, 1)`, `ι ∈ (0, 1 / 11]`, and any
lower bound `M`, choosing `τ 1 > M` sufficiently large and iterating
`τ (k + 1) = exp (ι * τ k ^ (α / 7))` yields an admissible scale sequence. -/
theorem exists_iteratedExp_alpha_div_seven_admissible {α ι : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hι : ι ∈ Ioc (0 : ℝ) (1 / 11)) (M : ℝ) :
    ∃ τ : ℕ → ℝ, M < τ 1 ∧
      (∀ k : ℕ, 1 ≤ k → τ (k + 1) = Real.exp (ι * τ k ^ (α / 7))) ∧
      IsAdmissibleScaleSeq α τ := by
  let β : ℝ := α / 7; have hβ_pos : 0 < β := by dsimp [β]; linarith [hα.1]
  have hι_pos : 0 < ι := hι.1
  let L₀ : ℝ := max (Real.exp 1 + 1) (max (Real.log (max M 1) + 1)
    (max (2 / (ι * β ^ 2)) ((2 / β) * (-2 * Real.log (β / 4) - Real.log ι))))
  have hL₀_e : Real.exp 1 + 1 ≤ L₀ := le_max_left _ _
  have hL₀_M : Real.log (max M 1) + 1 ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₀_mono : 2 / (ι * β ^ 2) ≤ L₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hL₀_c2 : (2 / β) * (-2 * Real.log (β / 4) - Real.log ι) ≤ L₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let step : ℝ → ℝ := fun x ↦ Real.exp (ι * x ^ β)
  let τ : ℕ → ℝ := fun k ↦ step^[k - 1] (Real.exp L₀)
  have hstep_mono : ∀ x : ℝ, Real.exp L₀ ≤ x → x ≤ step x := fun x hx ↦ by
    have hx_pos := lt_of_lt_of_le (Real.exp_pos _) hx
    have hL_ge := hL₀_mono.trans ((Real.le_log_iff_exp_le hx_pos).mpr hx)
    have h1 : 1 ≤ (ι * β ^ 2 / 2) * Real.log x := by
      linarith [(div_le_iff₀ (show (0 : ℝ) < ι * β ^ 2 by positivity)).mp hL_ge]
    have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL_ge
    have hquad : Real.log x ≤ ι * x ^ β :=
      (one_mul _).symm.trans_le <| (mul_le_mul_of_nonneg_right h1 hL_pos.le).trans <|
        (by ring : ι * β ^ 2 / 2 * Real.log x * Real.log x =
            ι * ((β * Real.log x) ^ 2 / 2)).trans_le
          ((mul_le_mul_of_nonneg_left (half_sq_le_exp (by positivity)) hι_pos.le).trans_eq
            (by rw [Real.rpow_def_of_pos hx_pos, mul_comm β (Real.log x)]))
    exact (Real.exp_log hx_pos).symm.trans_le (Real.exp_le_exp.mpr hquad)
  have hrec : ∀ k : ℕ, 1 ≤ k → τ (k + 1) = step (τ k) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [τ, Nat.add_sub_cancel, Function.iterate_succ_apply']
  have hge_step : ∀ m : ℕ, Real.exp L₀ ≤ τ (m + 1) ∧ τ (m + 1) ≤ τ (m + 2) := fun m ↦ by
    induction m with
    | zero =>
      have hτ1 : τ 1 = Real.exp L₀ := by simp [τ]
      rw [hrec 1 le_rfl, hτ1]; exact ⟨le_rfl, hstep_mono _ le_rfl⟩
    | succ m ih =>
      have hge := ih.1.trans ih.2
      exact ⟨hge, by rw [hrec (m + 2) (by omega)]; exact hstep_mono _ hge⟩
  have hge_and_mono : ∀ k : ℕ, 1 ≤ k → Real.exp L₀ ≤ τ k ∧ τ k ≤ τ (k + 1) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hge_step m
  have hτ1 : τ 1 = Real.exp L₀ := by simp [τ]
  refine ⟨τ, ?_, hrec, ?_, fun k hk ↦ (hge_and_mono k hk).2, ?_, ?_⟩
  · rw [hτ1]; exact (le_max_left M 1).trans_lt
      ((Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right M 1))).symm ▸
        Real.exp_lt_exp.mpr (by linarith))
  · rw [hτ1]; exact Real.exp_lt_exp.mpr (by linarith)
  · intro k hk; rw [hrec k hk]; dsimp only [step]; rw [← Real.exp_nat_mul]
    have htk_pos := lt_of_lt_of_le (Real.exp_pos _) (hge_and_mono k hk).1
    exact Real.exp_le_exp.mpr <| by
      rw [show ((11 : ℕ) : ℝ) * (ι * τ k ^ β) = (11 * ι) * τ k ^ β by norm_num; ring]
      exact (mul_le_mul_of_nonneg_right (by linarith [hι.2])
        (Real.rpow_pos_of_pos htk_pos β).le).trans_eq (one_mul _)
  · intro k hk
    have htk_ge := (hge_and_mono k hk).1
    have htk_pos : 0 < τ k := lt_of_lt_of_le (Real.exp_pos _) htk_ge
    have hL : L₀ ≤ Real.log (τ k) := (Real.le_log_iff_exp_le htk_pos).mpr htk_ge
    have hL_pos : 0 < Real.log (τ k) := by linarith [Real.exp_pos 1]
    have hlog_eq : Real.log (Real.log (τ (k + 1))) = Real.log ι + β * Real.log (τ k) := by
      rw [hrec k hk]; dsimp only [step]
      rw [Real.log_exp, Real.log_mul hι_pos.ne' (Real.rpow_pos_of_pos htk_pos β).ne',
        Real.log_rpow htk_pos]
    have h2log : 2 * Real.log (Real.log (τ k)) ≤ Real.log ι + β * Real.log (τ k) := by
      have hsplit : Real.log (Real.log (τ k)) =
          Real.log (β / 4 * Real.log (τ k)) - Real.log (β / 4) := by
        rw [Real.log_mul (by positivity) hL_pos.ne']; ring
      have hlin : Real.log (β / 4 * Real.log (τ k)) ≤ β / 4 * Real.log (τ k) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hbd := mul_le_mul_of_nonneg_left (hL₀_c2.trans hL) (show (0 : ℝ) ≤ β / 2 by positivity)
      rw [show β / 2 * ((2 / β) * (-2 * Real.log (β / 4) - Real.log ι)) =
        -2 * Real.log (β / 4) - Real.log ι by field_simp [hβ_pos.ne']] at hbd
      linarith
    have hden_pos : 0 < Real.log (Real.log (τ (k + 1))) := by
      rw [hlog_eq]
      linarith [(Real.lt_log_iff_exp_lt hL_pos).mpr (by linarith : Real.exp 1 < Real.log (τ k))]
    rw [div_le_iff₀ hden_pos, hlog_eq]; linarith

/-! ### 3. Quantitative Growth, Series, and Univalence Thresholds -/

/-- Super-exponential growth: for every exponent `n : ℕ`, there exists `T > 0` such that every
admissible scale sequence with `T < τ 1` satisfies `τ k ^ n ≤ τ (k + 1)` and
`τ 1 ^ (n ^ (k - 1)) ≤ τ k` for all `k ≥ 1`. -/
theorem tau_pow_growth (α : ℝ) (n : ℕ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 1 ≤ k → τ k ^ n ≤ τ (k + 1) ∧ τ 1 ^ (n ^ (k - 1)) ≤ τ k := by
  refine ⟨Real.exp n, Real.exp_pos n, fun τ hτ hT ↦ ?_⟩
  have hstep : ∀ k : ℕ, 1 ≤ k → τ k ^ n ≤ τ (k + 1) := fun k hk ↦ by
    have htk_pos := lt_trans zero_lt_one (one_lt_tau hτ hk)
    have htk1_pos := lt_trans zero_lt_one (one_lt_tau hτ (by omega : 1 ≤ k + 1))
    have hn_le := (Real.le_log_iff_exp_le htk_pos).mpr (hT.le.trans (tau_mono hτ le_rfl hk))
    have hlog_pos := Real.log_pos (one_lt_tau hτ hk)
    have hlog1_pos := Real.log_pos (one_lt_tau hτ (by omega : 1 ≤ k + 1))
    have hll_pos := lt_trans zero_lt_one (one_lt_log_log_tau hτ (by omega : 1 ≤ k + 1))
    have h2ll : 2 * Real.log (Real.log (τ k)) ≤ Real.log (Real.log (τ (k + 1))) := by
      linarith [(div_le_iff₀ hll_pos).mp (hτ.2.2.2 k hk)]
    have hsq : Real.log (τ k) ^ 2 ≤ Real.log (τ (k + 1)) := by
      have hexp := Real.exp_le_exp.mpr h2ll
      rwa [Real.exp_log hlog1_pos, show (2 : ℝ) * Real.log (Real.log (τ k)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.log (τ k)) by norm_num, Real.exp_nat_mul,
        Real.exp_log hlog_pos] at hexp
    have hexp2 := Real.exp_le_exp.mpr
      (show (n : ℝ) * Real.log (τ k) ≤ Real.log (τ (k + 1)) by nlinarith)
    rwa [Real.exp_nat_mul, Real.exp_log htk_pos, Real.exp_log htk1_pos] at hexp2
  intro k hk; refine ⟨hstep k hk, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢; rw [pow_succ, pow_mul]
    have hτ1_nn := (lt_trans zero_lt_one (one_lt_tau hτ le_rfl)).le
    exact (pow_le_pow_left₀ (pow_nonneg hτ1_nn (n ^ m)) ih n).trans (hstep (m + 1) (by omega))

private lemma strictAntiOn_log_sq_div :
    StrictAntiOn (fun x : ℝ ↦ Real.log x ^ 2 / x) (Ici (Real.exp 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (((Real.continuousOn_log.mono fun x hx ↦
      (lt_of_lt_of_le (Real.exp_pos 2) hx).ne').pow 2).div continuousOn_id
      fun x hx ↦ (lt_of_lt_of_le (Real.exp_pos 2) hx).ne') fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos := lt_trans (Real.exp_pos 2) hx
  have hlog2 : 2 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log y ^ 2 / y)
      (((∑ i ∈ Finset.range 2, Real.log x ^ (Nat.pred 2 - i) * x⁻¹ * Real.log x ^ i) * x -
        Real.log x ^ 2 * 1) / x ^ 2) x :=
    ((Real.hasDerivAt_log hx_pos.ne').fun_pow' 2).fun_div (hasDerivAt_id x) hx_pos.ne'
  rw [hd.deriv]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.pred_eq_sub_one, Nat.reduceSub, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul]
  rw [show (Real.log x * x⁻¹ + x⁻¹ * Real.log x) * x - Real.log x ^ 2 =
    Real.log x * (2 - Real.log x) by field_simp [hx_pos.ne']; ring]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    (sq_pos_of_pos hx_pos)

private lemma tau_inv_pow_tsum_le {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hstep4 : ∀ k : ℕ, 1 ≤ k → τ k ^ 4 ≤ τ (k + 1)) (hτ1_gt2 : 2 < τ 1)
    {j : ℕ} (hj : 1 ≤ j) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun ℓ : ℕ ↦ 1 / τ (j + ℓ + 1) ^ p) ∧
    (∑' ℓ : ℕ, 1 / τ (j + ℓ + 1) ^ p) ≤ 2 / τ (j + 1) ^ p := by
  have hgeom : ∀ ℓ : ℕ, (2 : ℝ) ^ ℓ * τ (j + 1) ≤ τ (j + ℓ + 1) := fun ℓ ↦ by
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
      have hk : 1 ≤ j + ℓ + 1 := by omega
      have hgt2 := lt_of_lt_of_le hτ1_gt2 (tau_mono hτ le_rfl hk)
      have h4 := hstep4 (j + ℓ + 1) hk
      rw [show j + ℓ + 1 + 1 = j + (ℓ + 1) + 1 by omega] at h4
      rw [pow_succ', mul_assoc]; nlinarith [sq_nonneg (τ (j + ℓ + 1) - 1)]
  have hτj1_pos := lt_trans zero_lt_one (one_lt_tau hτ (by omega : 1 ≤ j + 1))
  have hterm : ∀ ℓ : ℕ, 1 / τ (j + ℓ + 1) ^ p ≤ (1 / τ (j + 1) ^ p) * ((1 : ℝ) / 2) ^ ℓ :=
    fun ℓ ↦ by
      have h2p : (2 : ℝ) ^ ℓ ≤ ((2 : ℝ) ^ ℓ) ^ p := by
        simpa using pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hp
      have hpow : (2 : ℝ) ^ ℓ * τ (j + 1) ^ p ≤ τ (j + ℓ + 1) ^ p :=
        (mul_le_mul_of_nonneg_right h2p (by positivity)).trans <|
          (mul_pow _ _ p).symm.trans_le (pow_le_pow_left₀ (by positivity) (hgeom ℓ) p)
      exact (one_div_le_one_div_of_le (by positivity) hpow).trans_eq
        (by rw [one_div_pow]; field_simp [hτj1_pos.ne'])
  have hmaj := summable_geometric_two.mul_left (1 / τ (j + 1) ^ p)
  have hsum := Summable.of_nonneg_of_le
    (fun ℓ ↦ one_div_nonneg.mpr
      (pow_nonneg (lt_trans zero_lt_one (one_lt_tau hτ (by omega))).le p)) hterm hmaj
  exact ⟨hsum, (hsum.tsum_le_tsum hterm hmaj).trans_eq
    (by rw [tsum_mul_left, tsum_geometric_two]; ring)⟩

/-- Tail-sum estimates for reciprocal scales `1 / τ (j + ℓ + 1)` when `τ 1` exceeds an absolute
threshold. -/
theorem tau_inv_tsum_bounds (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ j : ℕ, 1 ≤ j →
        Summable (fun ℓ : ℕ ↦ 1 / τ (j + ℓ + 1)) ∧
        (∑' ℓ : ℕ, 1 / τ (j + ℓ + 1)) ≤ 2 / τ (j + 1) ∧
        2 / τ (j + 1) < Real.log (τ j) ^ 2 / τ j ∧
        Real.log (τ j) ^ 2 / τ j ≤ Real.log (τ 1) ^ 2 / τ 1 ∧
        (2 ≤ j → Real.log (τ j) ^ 2 / τ j < Real.log (τ 1) ^ 2 / τ 1) ∧
        Real.log (τ 1) ^ 2 / τ 1 ≤ 1 := by
  obtain ⟨T4, hT4_pos, hpow4⟩ := tau_pow_growth α 4
  refine ⟨max T4 (Real.exp 4), lt_of_lt_of_le hT4_pos (le_max_left _ _), fun τ hτ hT j hj ↦ ?_⟩
  have hT4 := lt_of_le_of_lt (le_max_left _ _) hT
  have he4 := lt_of_le_of_lt (le_max_right _ _) hT
  have hstep4 : ∀ k : ℕ, 1 ≤ k → τ k ^ 4 ≤ τ (k + 1) := fun k hk ↦ (hpow4 τ hτ hT4 k hk).1
  have hτ1_gt2 : 2 < τ 1 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  obtain ⟨hsum, htsum⟩ := tau_inv_pow_tsum_le hτ hstep4 hτ1_gt2 hj (p := 1) le_rfl
  simp only [pow_one] at hsum htsum
  have hτj_pos := lt_trans zero_lt_one (one_lt_tau hτ hj)
  have hτj_gt2 := lt_of_lt_of_le hτ1_gt2 (tau_mono hτ le_rfl hj)
  have hlogj_gt1 : 1 < Real.log (τ j) := (Real.lt_log_iff_exp_lt hτj_pos).mpr
    (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 4))
      (he4.le.trans (tau_mono hτ le_rfl hj)))
  have hmid : 2 / τ (j + 1) < Real.log (τ j) ^ 2 / τ j := by
    have hsq : 4 < τ j ^ 2 := by nlinarith
    have hdiv1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (pow_pos hτj_pos 4)
      (hstep4 j hj)
    have hdiv2 : 2 / τ j ^ 4 < 1 / τ j := by
      rw [div_lt_div_iff₀ (pow_pos hτj_pos 4) hτj_pos]; nlinarith
    linarith [div_lt_div_of_pos_right (by nlinarith : 1 < Real.log (τ j) ^ 2) hτj_pos]
  have he2_le1 : Real.exp 2 ≤ τ 1 :=
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 4)).trans he4.le
  have he2_lej := he2_le1.trans (tau_mono hτ le_rfl hj)
  have hle1 : Real.log (τ 1) ^ 2 / τ 1 ≤ 1 := by
    have hτ1_pos : 0 < τ 1 := by linarith
    have hlog1 : 4 < Real.log (τ 1) := (Real.lt_log_iff_exp_lt hτ1_pos).mpr he4
    have hexp3 := Real.sum_le_exp_of_nonneg (show 0 ≤ Real.log (τ 1) by linarith) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, Nat.factorial, Nat.cast_one, div_one] at hexp3
    rw [Real.exp_log hτ1_pos] at hexp3; rw [div_le_one hτ1_pos]; nlinarith
  exact ⟨hsum, htsum, hmid,
    strictAntiOn_log_sq_div.antitoneOn he2_le1 he2_lej (tau_mono hτ le_rfl hj),
    fun hj2 ↦ strictAntiOn_log_sq_div he2_le1 he2_lej (lt_of_lt_of_le
      (by have := hstep4 1 le_rfl; nlinarith [sq_nonneg (τ 1 - 1)])
      (tau_mono hτ (by norm_num) hj2)), hle1⟩

/-- Tail-sum estimate for squared reciprocal scales `1 / (τ (j + ℓ + 1)) ^ 2`. -/
theorem tau_inv_sq_tsum_bounds (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ j : ℕ, 1 ≤ j →
        Summable (fun ℓ : ℕ ↦ 1 / τ (j + ℓ + 1) ^ 2) ∧
        (∑' ℓ : ℕ, 1 / τ (j + ℓ + 1) ^ 2) ≤ 2 / τ (j + 1) ^ 2 := by
  obtain ⟨T4, hT4_pos, hpow4⟩ := tau_pow_growth α 4
  refine ⟨max T4 (Real.exp 4), lt_of_lt_of_le hT4_pos (le_max_left _ _), fun τ hτ hT j hj ↦ ?_⟩
  exact tau_inv_pow_tsum_le hτ
    (fun k hk ↦ (hpow4 τ hτ (lt_of_le_of_lt (le_max_left _ _) hT) k hk).1)
    (by linarith [Real.add_one_le_exp (4 : ℝ), lt_of_le_of_lt (le_max_right _ _) hT]) hj
    (p := 2) (by norm_num)

/-- Irreflexivity note: `log^2(τ_j) / τ_j < log^2(τ_1) / τ_1` fails at `j = 1`. -/
theorem tau1_a_strict_lt_j_eq_one_disproof (τ : ℕ → ℝ) :
    ¬ (∀ j : ℕ, 1 ≤ j → Real.log (τ j) ^ 2 / τ j < Real.log (τ 1) ^ 2 / τ 1) :=
  fun h ↦ lt_irrefl _ (h 1 le_rfl)

/-- For `α ∈ (0, 1)` and `τ 1` exceeding an absolute threshold, both
`3 ^ k / τ k * (log (τ k)) ^ 2 < collarRadius τ k` and
`3 ^ k / τ k * (log (τ k)) ^ 3 < collarRadius τ k` hold for every `k ≥ 1`. -/
theorem tau_three_pow_mul_log_lt_collarRadius {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 1 ≤ k →
        (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 2 < collarRadius τ k ∧
        (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 3 < collarRadius τ k := by
  obtain ⟨T2, hT2_pos, hpow2⟩ := tau_pow_growth α 2
  refine ⟨max T2 (Real.exp 3840), lt_of_lt_of_le hT2_pos (le_max_left _ _), fun τ hτ hT k hk ↦ ?_⟩
  have hT2 := lt_of_le_of_lt (le_max_left _ _) hT
  have he3840 := lt_of_le_of_lt (le_max_right _ _) hT
  have htk_pos := lt_trans zero_lt_one (one_lt_tau hτ hk)
  have htk1_pos := lt_trans zero_lt_one (one_lt_tau hτ (by omega : 1 ≤ k + 1))
  have hlogk_gt : 3840 < Real.log (τ k) :=
    (Real.lt_log_iff_exp_lt htk_pos).mpr (lt_of_lt_of_le he3840 (tau_mono hτ le_rfl hk))
  have hlog1_pos := Real.log_pos (one_lt_tau hτ (by omega : 1 ≤ k + 1))
  have hll_pos := lt_trans zero_lt_one (one_lt_log_log_tau hτ (by omega : 1 ≤ k + 1))
  have hll_lt : Real.log (Real.log (τ (k + 1))) < Real.log (τ k) := by
    have hlog_c1 : 11 * Real.log (τ (k + 1)) ≤ τ k ^ (α / 7) := by
      have h := Real.log_le_log (pow_pos htk1_pos 11) (hτ.2.2.1 k hk)
      rw [Real.log_pow, Real.log_exp] at h; simpa using h
    have hle2 := Real.log_le_log hlog1_pos (show Real.log (τ (k + 1)) ≤ τ k ^ (α / 7) by linarith)
    rw [Real.log_rpow htk_pos] at hle2; nlinarith [hα.2]
  have hlog4_lt : Real.log (τ k) ^ 4 < Real.sqrt (τ k) := by
    set u : ℝ := Real.log (τ k) / 2; have hu : 1920 < u := by dsimp [u]; linarith
    have hexp5 := Real.sum_le_exp_of_nonneg (show 0 ≤ u by linarith) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      pow_one, Nat.factorial, Nat.cast_one, div_one] at hexp5
    have hsqrt : Real.exp u = Real.sqrt (τ k) := by
      rw [← Real.sqrt_sq (Real.exp_pos u).le, ← Real.exp_nat_mul]
      dsimp [u]; rw [show (2 : ℝ) * (Real.log (τ k) / 2) = Real.log (τ k) by ring,
        Real.exp_log htk_pos]
    rw [← hsqrt, show Real.log (τ k) = 2 * u by dsimp [u]; ring]
    have hterm : (2 * u) ^ 4 < u ^ 5 / 120 := by
      have : 0 < u ^ 4 := by positivity
      rw [show (2 * u) ^ 4 = 16 * u ^ 4 by ring, show u ^ 5 = u * u ^ 4 by ring]; nlinarith
    have h0 : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by positivity
    linarith
  have h3pow_le : (3 : ℝ) ^ k ≤ Real.sqrt (τ k) := by
    have hk_le : k ≤ 2 ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa only [Nat.add_sub_cancel] using succ_le_two_pow m
    have h9pow := (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (3840 : ℝ)] : (9 : ℝ) ≤ τ 1) k).trans
      ((pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (3840 : ℝ)]) hk_le).trans
        (hpow2 τ hτ hT2 k hk).2)
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (3 : ℝ) ^ k by positivity),
      show ((3 : ℝ) ^ k) ^ 2 = (9 : ℝ) ^ k by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_le_sqrt h9pow
  have hcube : (3 : ℝ) ^ k / τ k * Real.log (τ k) ^ 3 < collarRadius τ k := by
    rw [collarRadius_apply, div_mul_eq_mul_div, div_lt_div_iff₀ htk_pos hll_pos, one_mul]
    have h1 := mul_lt_mul_of_pos_left hll_lt (show (0 : ℝ) < (3 : ℝ) ^ k * Real.log (τ k) ^ 3 by
      positivity)
    have h2 := mul_lt_mul_of_pos_left hlog4_lt (show (0 : ℝ) < (3 : ℝ) ^ k by positivity)
    have h3 := mul_le_mul_of_nonneg_right h3pow_le (Real.sqrt_nonneg (τ k))
    have h4 : (3 : ℝ) ^ k * Real.log (τ k) ^ 3 * Real.log (τ k) =
      (3 : ℝ) ^ k * Real.log (τ k) ^ 4 := by ring
    linarith [Real.mul_self_sqrt htk_pos.le]
  exact ⟨(mul_lt_mul_of_pos_left (by nlinarith : Real.log (τ k) ^ 2 < Real.log (τ k) ^ 3)
    (by positivity)).trans hcube, hcube⟩

/-- Two-sided collar gap bounds `ρ_k / 5 ≤ γ_k ≤ ρ_k / 2` for `τ 1` sufficiently large. -/
theorem scaleGap_bounds (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, collarRadius τ k / 5 ≤ scaleGap τ k ∧ scaleGap τ k ≤ collarRadius τ k / 2 := by
  refine ⟨Real.exp (Real.exp 4), Real.exp_pos _, fun τ hτ hT k ↦ ?_⟩
  have hρ_pos := collarRadius_pos hτ k; have hρ1_pos := collarRadius_pos hτ (k + 1)
  have hhalf := collarRadius_succ_le_half hτ k
  have hρk_le : collarRadius τ k ≤ 1 / 4 := (collarRadius_anti hτ (Nat.zero_le k)).trans
    (collarRadius_zero_lt_of_exp_exp_lt (by norm_num) hT).le
  have hden_pos : 0 < 2 + collarRadius τ k + collarRadius τ (k + 1) := by linarith
  have hgap_eq : scaleGap τ k =
      (collarRadius τ k - collarRadius τ (k + 1)) /
        (2 + collarRadius τ k + collarRadius τ (k + 1)) := by
    rw [scaleGap_apply, midRadius_apply]
    have hden' : 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 ≠ 0 := by linarith
    field_simp [hden_pos.ne', hden']; ring
  rw [hgap_eq]
  exact ⟨(div_le_div_iff₀ (by norm_num) hden_pos).mpr (by nlinarith),
    (div_le_div_iff₀ hden_pos (by norm_num)).mpr (by nlinarith)⟩

/-- Choosing `τ 1` sufficiently large guarantees `collarRadius τ 0 < riemannExtRadius U`. -/
theorem collarRadius_zero_lt_riemannExtRadius {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      collarRadius τ 0 < riemannExtRadius U :=
  ⟨Real.exp (Real.exp (riemannExtRadius U)⁻¹), Real.exp_pos _, fun _ _ hT ↦ by
    simpa using collarRadius_zero_lt_of_exp_exp_lt (inv_pos.mpr (riemannExtRadius_pos hU)) hT⟩

/-- Univalence of holomorphic maps approximating `riemannMapInv U + c` within `1 / τ 1` on the
extended conformal image, restricted to `closure (collarDomain U τ 0)`. -/
theorem injOn_closure_collarDomain_of_approx {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ (F : ℂ → ℂ) (c : ℂ),
        DifferentiableOn ℂ F (riemannMapExt U '' ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) →
        (∀ z ∈ riemannMapExt U '' ball (0 : ℂ) (1 + 2 * riemannExtRadius U),
          ‖F z - (riemannMapInv U z + c)‖ < 1 / τ 1) →
        InjOn F (closure (collarDomain U τ 0)) := by
  obtain ⟨T0, hT0_pos, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  have hρ_pos := riemannExtRadius_pos hU
  refine ⟨max T0 (2 / riemannExtRadius U), lt_of_lt_of_le hT0_pos (le_max_left _ _),
    fun τ hτ hT F c hF happrox ↦ ?_⟩
  have hρ_lt := hρ0 τ hτ (lt_of_le_of_lt (le_max_left _ _) hT)
  have hτ1_gt := lt_of_le_of_lt (le_max_right _ _) hT
  have hinv_lt : 1 / τ 1 < ((1 + 2 * riemannExtRadius U) - (1 + collarRadius τ 0)) / 2 := by
    have h1 : 1 / τ 1 < riemannExtRadius U / 2 := by
      rw [div_lt_div_iff₀ (lt_trans (by positivity) hτ1_gt) (by norm_num)]
      linarith [(div_lt_iff₀ hρ_pos).mp hτ1_gt]
    linarith
  have hG_inj : InjOn (F ∘ riemannMapExt U) (closedBall (0 : ℂ) (1 + collarRadius τ 0)) :=
    Complex.injOn_closedBall_of_norm_sub_affine_lt_half (c := c)
      (by linarith [collarRadius_pos hτ 0]) (by linarith)
      (hF.comp (differentiableOn_riemannMapExt hU) (mapsTo_image _ _)) fun w hw ↦
        (riemannMapInv_leftInv hU hw ▸ happrox (riemannMapExt U w) (mem_image_of_mem _ hw)).trans
          hinv_lt
  rw [closure_collarDomain hU hτ hρ_lt 0]
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
  exact congrArg (riemannMapExt U) (hG_inj hw₁ hw₂ heq)

/-- Stage-`k` univalence of holomorphic maps approximating `riemannMapInv U + c` within
`3 ^ k / τ k` on `collarDomain U τ k`, restricted to `closure (midCollarDomain U τ k)`. -/
theorem injOn_closure_midCollarDomain_of_approx_collarDomain {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 1 ≤ k → ∀ (F : ℂ → ℂ) (c : ℂ),
        DifferentiableOn ℂ F (collarDomain U τ k) →
        (∀ z ∈ collarDomain U τ k, ‖F z - (riemannMapInv U z + c)‖ < (3 : ℝ) ^ k / τ k) →
        InjOn F (closure (midCollarDomain U τ k)) := by
  obtain ⟨T0, hT0_pos, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  obtain ⟨Tb, _, h3b⟩ := tau_three_pow_mul_log_lt_collarRadius hα
  refine ⟨max (max T0 Tb) (Real.exp 3),
    lt_of_lt_of_le (lt_of_lt_of_le hT0_pos (le_max_left _ _)) (le_max_left _ _),
    fun τ hτ hT k hk F c hF happrox ↦ ?_⟩
  have hρ_lt := hρ0 τ hτ (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
  have h3_lt :=
    (h3b τ hτ (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT) k hk).1
  have hlog_gt3 : 3 < Real.log (τ k) :=
    (Real.lt_log_iff_exp_lt (lt_trans zero_lt_one (one_lt_tau hτ hk))).mpr
      (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hT) (tau_mono hτ le_rfl hk))
  have hsub : ball (0 : ℂ) (1 + collarRadius τ k) ⊆ ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    ball_subset_ball (by linarith [collarRadius_anti hτ (Nat.zero_le k), riemannExtRadius_pos hU])
  have hgap : (3 : ℝ) ^ k / τ k < ((1 + collarRadius τ k) - midRadius τ k) / 2 := by
    have hpos : 0 < (3 : ℝ) ^ k / τ k :=
      div_pos (by positivity) (lt_trans zero_lt_one (one_lt_tau hτ hk))
    have h9 : 9 < Real.log (τ k) ^ 2 := by nlinarith
    rw [midRadius_apply]; nlinarith [collarRadius_succ_le_half hτ k]
  have hG_inj : InjOn (F ∘ riemannMapExt U) (closedBall (0 : ℂ) (midRadius τ k)) :=
    Complex.injOn_closedBall_of_norm_sub_affine_lt_half (c := c)
      (by linarith [(midRadius_bounds hτ k).1, collarRadius_pos hτ (k + 1)])
      (midRadius_bounds hτ k).2
      (hF.comp ((differentiableOn_riemannMapExt hU).mono hsub)
        (collarDomain_apply U τ k ▸ mapsTo_image _ _)) fun w hw ↦
        (riemannMapInv_leftInv hU (hsub hw) ▸ happrox (riemannMapExt U w)
          (collarDomain_apply U τ k ▸ mem_image_of_mem _ hw)).trans hgap
  rw [closure_midCollarDomain hU hτ hρ_lt k]
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
  exact congrArg (riemannMapExt U) (hG_inj hw₁ hw₂ heq)

/-- Stage-`k` univalence of holomorphic maps approximating `riemannMapInv U + c` within
`3 ^ k / τ k` on `collarDomain U τ k`, restricted to `midCollarDomain U τ k`. -/
theorem injOn_midCollarDomain_of_approx_collarDomain {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 1 ≤ k → ∀ (F : ℂ → ℂ) (c : ℂ),
        DifferentiableOn ℂ F (collarDomain U τ k) →
        (∀ z ∈ collarDomain U τ k, ‖F z - (riemannMapInv U z + c)‖ < (3 : ℝ) ^ k / τ k) →
        InjOn F (midCollarDomain U τ k) := by
  obtain ⟨T, hT, hinj⟩ := injOn_closure_midCollarDomain_of_approx_collarDomain hU hα
  exact ⟨T, hT, fun τ hτ hT1 k hk F c hF happrox ↦
    (hinj τ hτ hT1 k hk F c hF happrox).mono subset_closure⟩

end ScaleSequences

/-! ### 4. Separated and Dense Boundary Nets `Q_k` -/

section BoundaryNets

/-- Cardinality parameter `M_k := ⌊4 / (C_U ^ 2 * r_k * ρ_k)⌋₊` for `boundaryNet U τ k`. -/
noncomputable def boundaryNetCard (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) : ℕ :=
  Nat.floor (4 / ((domainLipConst U) ^ 2 * midRadius τ k * collarRadius τ k))
theorem boundaryNetCard_def : boundaryNetCard = fun U τ k ↦
    Nat.floor (4 / ((domainLipConst U) ^ 2 * midRadius τ k * collarRadius τ k)) := by rfl
@[simp] theorem boundaryNetCard_apply (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) :
    boundaryNetCard U τ k =
      Nat.floor (4 / ((domainLipConst U) ^ 2 * midRadius τ k * collarRadius τ k)) := by rfl

/-- Finite boundary net `Q_k ⊂ frontier (collarDomain U τ k)` constructed as the conformal image
of `boundaryNetCard U τ k` equally spaced points on `Metric.sphere 0 (1 + collarRadius τ k)`. -/
noncomputable def boundaryNet (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) : Finset ℂ :=
  (Finset.range (boundaryNetCard U τ k)).image fun j : ℕ ↦
    riemannMapExt U (((1 + collarRadius τ k : ℝ) : ℂ) *
      Complex.exp
        (((2 * Real.pi * (j : ℝ) / (boundaryNetCard U τ k : ℝ) : ℝ) : ℂ) * Complex.I))
theorem boundaryNet_def :
    boundaryNet = fun U τ k ↦ (Finset.range (boundaryNetCard U τ k)).image fun j : ℕ ↦
      riemannMapExt U (((1 + collarRadius τ k : ℝ) : ℂ) *
        Complex.exp
          (((2 * Real.pi * (j : ℝ) / (boundaryNetCard U τ k : ℝ) : ℝ) : ℂ) * Complex.I)) := by rfl
@[simp] theorem boundaryNet_apply (U : Set ℂ) (τ : ℕ → ℝ) (k : ℕ) :
    boundaryNet U τ k = (Finset.range (boundaryNetCard U τ k)).image fun j : ℕ ↦
      riemannMapExt U (((1 + collarRadius τ k : ℝ) : ℂ) *
        Complex.exp
          (((2 * Real.pi * (j : ℝ) / (boundaryNetCard U τ k : ℝ) : ℝ) : ℂ) * Complex.I)) := by rfl

private lemma norm_exp_mul_I_sub_exp_mul_I (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  let mid : ℝ := (θ₁ + θ₂) / 2; let δ : ℝ := (θ₁ - θ₂) / 2
  have hdiff : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((mid : ℂ) * Complex.I) * (2 * (Real.sin δ : ℂ) * Complex.I) := by
    rw [show (θ₁ : ℂ) * Complex.I = (mid : ℂ) * Complex.I + (δ : ℂ) * Complex.I by
        dsimp [mid, δ]; push_cast; ring,
      show (θ₂ : ℂ) * Complex.I = (mid : ℂ) * Complex.I + ((-δ : ℝ) : ℂ) * Complex.I by
        dsimp [mid, δ]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1; rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma root_of_unity_chord_ge {M j₁ j₂ : ℕ} (hM : 0 < M)
    (hj₁ : j₁ < M) (hj₂ : j₂ < M) (hne : j₁ ≠ j₂) :
    4 / (M : ℝ) ≤
      ‖Complex.exp (((2 * Real.pi * (j₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((2 * Real.pi * (j₂ : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)‖ := by
  rw [norm_exp_mul_I_sub_exp_mul_I]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let m : ℕ := if j₁ ≤ j₂ then j₂ - j₁ else j₁ - j₂
  have hm_pos : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
  have hm_lt : m < M := by dsimp [m]; split_ifs <;> omega
  let d : ℕ := min m (M - m)
  have hd_pos : 1 ≤ d := le_min hm_pos (by omega)
  have hd_half : 2 * d ≤ M := by dsimp [d]; omega
  have hsin_m : |Real.sin ((2 * Real.pi * (j₁ : ℝ) / (M : ℝ) -
      2 * Real.pi * (j₂ : ℝ) / (M : ℝ)) / 2)| = |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| := by
    by_cases hle : j₁ ≤ j₂
    · have hm_eq : (m : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by
        dsimp [m]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Nat.cast_sub hle]
      rw [show (2 * Real.pi * (j₁ : ℝ) / (M : ℝ) - 2 * Real.pi * (j₂ : ℝ) / (M : ℝ)) / 2 =
        -(Real.pi * (m : ℝ) / (M : ℝ)) by rw [hm_eq]; field_simp [hM_pos.ne']; ring,
        Real.sin_neg, abs_neg]
    · have hm_eq : (m : ℝ) = (j₁ : ℝ) - (j₂ : ℝ) := by
        dsimp [m]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Nat.cast_sub (Nat.le_of_not_ge hle)]
      rw [show (2 * Real.pi * (j₁ : ℝ) / (M : ℝ) - 2 * Real.pi * (j₂ : ℝ) / (M : ℝ)) / 2 =
        Real.pi * (m : ℝ) / (M : ℝ) by rw [hm_eq]; field_simp [hM_pos.ne']]
  have hd_pi_le : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have : (2 : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_half
    nlinarith [Real.pi_pos]
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) by positivity) (by linarith [Real.pi_pos])
  have hsin_d : |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| =
      Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
    by_cases hmd : m ≤ M - m
    · rw [← show d = m from min_eq_left hmd, abs_of_nonneg hsin_nn]
    · rw [show Real.pi * (m : ℝ) / (M : ℝ) = Real.pi - Real.pi * (d : ℝ) / (M : ℝ) by
        rw [show d = M - m from min_eq_right (Nat.le_of_not_ge hmd), Nat.cast_sub hm_lt.le]
        field_simp [hM_pos.ne']; ring, Real.sin_pi_sub, abs_of_nonneg hsin_nn]
  have hmul := Real.mul_le_sin (show 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) by positivity) hd_pi_le
  rw [show 2 / Real.pi * (Real.pi * (d : ℝ) / (M : ℝ)) = 2 * (d : ℝ) / (M : ℝ) by
    field_simp [Real.pi_pos.ne']] at hmul
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hsin_lb := (div_le_div_of_nonneg_right (show (2 : ℝ) ≤ 2 * (d : ℝ) by linarith)
    hM_pos.le).trans hmul
  rw [hsin_m, hsin_d, show 4 / (M : ℝ) = 2 * (2 / (M : ℝ)) by ring]; linarith

private lemma exists_root_of_unity_near {M : ℕ} (hM : 0 < M) {r : ℝ} (hr : 0 < r)
    {ζ : ℂ} (hζ : ‖ζ‖ = r) :
    ∃ j < M,
      ‖ζ - (r : ℂ) * Complex.exp
        (((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)‖ <
      2 * Real.pi * r / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let θ : ℝ := if 0 ≤ Complex.arg ζ then Complex.arg ζ else Complex.arg ζ + 2 * Real.pi
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]; split_ifs with h; · exact h
    · linarith [Complex.neg_pi_lt_arg ζ]
  have hθ_lt : θ < 2 * Real.pi := by
    dsimp [θ]; split_ifs; · linarith [Complex.arg_le_pi ζ, Real.pi_pos]
    · linarith
  have hζ_eq : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = ζ := by
    have hbase := Complex.norm_mul_exp_arg_mul_I ζ; rw [hζ] at hbase
    dsimp [θ]; split_ifs; · exact hbase
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * ↑Real.pi * Complex.I = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I, mul_one]; exact hbase
  let j : ℕ := Nat.floor (θ * (M : ℝ) / (2 * Real.pi))
  have hj_lt : j < M := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ Real.two_pi_pos, mul_comm (M : ℝ)]
    exact mul_lt_mul_of_pos_right hθ_lt hM_pos
  refine ⟨j, hj_lt, ?_⟩
  have hθ_diff : |θ - 2 * Real.pi * (j : ℝ) / (M : ℝ)| < 2 * Real.pi / (M : ℝ) := by
    have h1 : 0 ≤ θ - 2 * Real.pi * (j : ℝ) / (M : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hM_pos]
      linarith [(le_div_iff₀ Real.two_pi_pos).mp (Nat.floor_le (by positivity) : (j : ℝ) ≤ _)]
    have h2 : θ - 2 * Real.pi * (j : ℝ) / (M : ℝ) < 2 * Real.pi / (M : ℝ) := by
      have hhi := Nat.lt_floor_add_one (θ * (M : ℝ) / (2 * Real.pi))
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_pos]
      linarith [(div_lt_iff₀ Real.two_pi_pos).mp hhi]
    rwa [abs_of_nonneg h1]
  rw [← hζ_eq, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    norm_exp_mul_I_sub_exp_mul_I]
  have hsin : 2 * |Real.sin ((θ - 2 * Real.pi * (j : ℝ) / (M : ℝ)) / 2)| ≤
      |θ - 2 * Real.pi * (j : ℝ) / (M : ℝ)| := by
    have h := mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_abs (x := (θ - 2 * Real.pi * (j : ℝ) / (M : ℝ)) / 2))
      (by norm_num : (0 : ℝ) ≤ 2)
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num)] at h
  exact (mul_le_mul_of_nonneg_left hsin hr.le).trans_lt
    ((mul_lt_mul_of_pos_left hθ_diff hr).trans_eq (by ring))

/-- Every element of `boundaryNet U τ k` lies on `frontier (collarDomain U τ k)` whenever
`collarRadius τ 0 < riemannExtRadius U`. -/
theorem boundaryNet_subset_frontier {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) {α : ℝ}
    {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    (boundaryNet U τ k : Set ℂ) ⊆ frontier (collarDomain U τ k) := fun a ha ↦ by
  rw [Finset.mem_coe, boundaryNet_apply, Finset.mem_image] at ha
  obtain ⟨j, _, rfl⟩ := ha; rw [frontier_collarDomain hU hτ hρ k]
  refine ⟨_, ?_, rfl⟩
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [collarRadius_pos hτ k]), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Unified threshold theorem for `boundaryNet U τ k`: for `τ 1` sufficiently large, every stage
`k ≥ 1` yields a nonempty finite net on `frontier (collarDomain U τ k)` that is
`(C_U ^ 2 * r_k * ρ_k)`-separated on the preimage circle, `(C_U * r_k * ρ_k)`-separated on
`frontier (collarDomain U τ k)`, and `(1 / k)`-dense on `frontier (collarDomain U τ k)`. -/
theorem exists_threshold_boundaryNet {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      collarRadius τ 0 < riemannExtRadius U ∧
      ∀ k : ℕ, 1 ≤ k →
        (boundaryNet U τ k).Nonempty ∧
        (boundaryNet U τ k : Set ℂ) ⊆ frontier (collarDomain U τ k) ∧
        (∀ a₁ ∈ boundaryNet U τ k, ∀ a₂ ∈ boundaryNet U τ k, a₁ ≠ a₂ →
          (domainLipConst U) ^ 2 * midRadius τ k * collarRadius τ k ≤
            ‖riemannMapInv U a₁ - riemannMapInv U a₂‖) ∧
        (∀ a₁ ∈ boundaryNet U τ k, ∀ a₂ ∈ boundaryNet U τ k, a₁ ≠ a₂ →
          domainLipConst U * midRadius τ k * collarRadius τ k ≤ ‖a₁ - a₂‖) ∧
        (∀ w ∈ frontier (collarDomain U τ k),
          ∃ a ∈ boundaryNet U τ k, ‖w - a‖ < 1 / (k : ℝ)) := by
  obtain ⟨T0, hT0_pos, hρ0⟩ := collarRadius_zero_lt_riemannExtRadius hU α
  let C : ℝ := domainLipConst U; have hC_pos : 0 < C := by linarith [two_le_domainLipConst hU]
  let L : ℝ := C ^ 2 * (4 * Real.pi * C + 4) / 2; have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨max T0 (Real.exp (Real.exp L)), lt_of_lt_of_le hT0_pos (le_max_left _ _),
    fun τ hτ hT ↦ ?_⟩
  have hρ_lt := hρ0 τ hτ (lt_of_le_of_lt (le_max_left _ _) hT)
  have hρ0_small :=
    collarRadius_zero_lt_of_exp_exp_lt hL_pos (lt_of_le_of_lt (le_max_right _ _) hT)
  refine ⟨hρ_lt, fun k hk ↦ ?_⟩
  have hρk_pos := collarRadius_pos hτ k; have hρk_lt1 := collarRadius_lt_one hτ k
  have hmid_pos : 0 < midRadius τ k := by
    linarith [(midRadius_bounds hτ k).1, collarRadius_pos hτ (k + 1)]
  have hmid_lt2 : midRadius τ k < 2 := by linarith [(midRadius_bounds hτ k).2]
  let X : ℝ := 4 / (C ^ 2 * midRadius τ k * collarRadius τ k)
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hX_gt : (4 * Real.pi * C + 4) * (k : ℝ) < X := by
    have hρ0_mul : C ^ 2 * (4 * Real.pi * C + 4) * collarRadius τ 0 < 2 := by
      have h1 := mul_lt_mul_of_pos_left hρ0_small (show (0 : ℝ) < 2 * L by positivity)
      rwa [show 2 * L * (1 / L) = 2 by field_simp [hL_pos.ne'],
        show 2 * L = C ^ 2 * (4 * Real.pi * C + 4) by dsimp [L]; ring] at h1
    have hk_ρ : (k : ℝ) * collarRadius τ k ≤ collarRadius τ 0 :=
      (mul_le_mul (nat_le_two_pow k) (collarRadius_le_div_two_pow hτ k) hρk_pos.le
        (by positivity)).trans_eq (by field_simp)
    have hnn : 0 ≤ C ^ 2 * (4 * Real.pi * C + 4) * collarRadius τ 0 := by
      have := collarRadius_pos hτ 0; positivity
    have hdenom : C ^ 2 * midRadius τ k * collarRadius τ k * ((4 * Real.pi * C + 4) * (k : ℝ)) <
        4 :=
      (by ring : _ = midRadius τ k *
          (C ^ 2 * (4 * Real.pi * C + 4) * ((k : ℝ) * collarRadius τ k))).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_ρ (by positivity))
          hmid_pos.le) |>.trans_lt
        ((mul_lt_mul'' hmid_lt2 hρ0_mul hmid_pos.le hnn).trans_eq (by norm_num))
    dsimp [X]; exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  set M : ℕ := boundaryNetCard U τ k
  have hM_def : M = Nat.floor X := by rfl
  have hM_gt : 4 * Real.pi * C * (k : ℝ) < (M : ℝ) := by
    have hlt : X < (M : ℝ) + 1 := hM_def ▸ Nat.lt_floor_add_one X
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hM_rpos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_gt
  have hM_pos : 0 < M := Nat.cast_pos.mp hM_rpos
  have hM_le : (M : ℝ) ≤ X := hM_def ▸ Nat.floor_le hX_pos.le
  have hsub_cl : closedBall (0 : ℂ) (1 + collarRadius τ k) ⊆
      closedBall (0 : ℂ) (1 + riemannExtRadius U) :=
    closedBall_subset_closedBall (by linarith [collarRadius_anti hτ (Nat.zero_le k)])
  have hsub_ball : closedBall (0 : ℂ) (1 + collarRadius τ k) ⊆
      ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    closedBall_subset_ball
      (by linarith [collarRadius_anti hτ (Nat.zero_le k), riemannExtRadius_pos hU])
  have hsep_circ : ∀ a₁ ∈ boundaryNet U τ k, ∀ a₂ ∈ boundaryNet U τ k, a₁ ≠ a₂ →
      C ^ 2 * midRadius τ k * collarRadius τ k ≤ ‖riemannMapInv U a₁ - riemannMapInv U a₂‖ := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [boundaryNet_apply, Finset.mem_image] at ha₁ ha₂
    obtain ⟨j₁, hj₁, rfl⟩ := ha₁; obtain ⟨j₂, hj₂, rfl⟩ := ha₂
    rw [Finset.mem_range] at hj₁ hj₂
    let ζ : ℕ → ℂ := fun j ↦ ((1 + collarRadius τ k : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζ_mem : ∀ j : ℕ, ζ j ∈ closedBall (0 : ℂ) (1 + collarRadius τ k) := fun j ↦ by
      rw [mem_closedBall_zero_iff]; dsimp only [ζ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    change C ^ 2 * midRadius τ k * collarRadius τ k ≤
      ‖riemannMapInv U (riemannMapExt U (ζ j₁)) - riemannMapInv U (riemannMapExt U (ζ j₂))‖
    rw [riemannMapInv_leftInv hU (hsub_ball (hζ_mem j₁)),
      riemannMapInv_leftInv hU (hsub_ball (hζ_mem j₂))]
    dsimp only [ζ]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h4M : C ^ 2 * midRadius τ k * collarRadius τ k ≤ 4 / (M : ℝ) := by
      rw [le_div_iff₀ hM_rpos]
      have h1 := mul_le_mul_of_nonneg_right hM_le
        (show 0 ≤ C ^ 2 * midRadius τ k * collarRadius τ k by positivity)
      rw [show X * (C ^ 2 * midRadius τ k * collarRadius τ k) = 4 by dsimp [X]; field_simp] at h1
      linarith
    have hchord := root_of_unity_chord_ge hM_pos hj₁ hj₂ fun h ↦ hne (by subst h; rfl)
    exact h4M.trans <| (one_mul _).symm.trans_le <|
      mul_le_mul (by linarith) hchord (by positivity) (by linarith)
  refine ⟨Finset.Nonempty.image (Finset.nonempty_range_iff.mpr hM_pos.ne') _,
    boundaryNet_subset_frontier hU hτ hρ_lt k, hsep_circ, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ hne
    have hmem : ∀ a ∈ boundaryNet U τ k,
        riemannMapInv U a ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U) ∧
          riemannMapExt U (riemannMapInv U a) = a := fun a ha ↦ by
      have hfr := boundaryNet_subset_frontier hU hτ hρ_lt k (Finset.mem_coe.mpr ha)
      rw [frontier_collarDomain hU hτ hρ_lt k] at hfr; obtain ⟨w, hw, rfl⟩ := hfr
      rw [riemannMapInv_leftInv hU (hsub_ball (sphere_subset_closedBall hw))]
      exact ⟨hsub_cl (sphere_subset_closedBall hw), rfl⟩
    have hbilip := norm_sub_le_domainLipConst_mul_norm_riemannMapExt_sub hU
      (hmem a₁ ha₁).1 (hmem a₂ ha₂).1
    rw [(hmem a₁ ha₁).2, (hmem a₂ ha₂).2] at hbilip
    exact le_of_mul_le_mul_left
      ((by ring : C * (C * midRadius τ k * collarRadius τ k) = _).trans_le
        ((hsep_circ a₁ ha₁ a₂ ha₂ hne).trans hbilip)) hC_pos
  · intro w hw
    rw [frontier_collarDomain hU hτ hρ_lt k] at hw; obtain ⟨ζ, hζ_sph, rfl⟩ := hw
    have hrad_pos : 0 < 1 + collarRadius τ k := by linarith
    obtain ⟨j, hj_lt, hdist⟩ :=
      exists_root_of_unity_near hM_pos hrad_pos (mem_sphere_zero_iff_norm.mp hζ_sph)
    let ζj : ℂ := ((1 + collarRadius τ k : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
    have hζj_cl : ζj ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U) := by
      apply hsub_cl; rw [mem_closedBall_zero_iff]; dsimp [ζj]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine ⟨riemannMapExt U ζj,
      by rw [boundaryNet_apply]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_lt), ?_⟩
    have hdist4 : ‖ζ - ζj‖ < 4 * Real.pi / (M : ℝ) :=
      hdist.trans (div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hM_rpos)
    have hlip := norm_riemannMapExt_sub_le hU (hsub_cl (sphere_subset_closedBall hζ_sph)) hζj_cl
    exact hlip.trans_lt ((mul_lt_mul_of_pos_left hdist4 hC_pos).trans_eq
      (by ring : C * (4 * Real.pi / (M : ℝ)) = 4 * Real.pi * C / (M : ℝ)) |>.trans
      (by rw [div_lt_div_iff₀ hM_rpos (by positivity), one_mul]; exact hM_gt))

/-- Accumulation of boundary nets on `frontier U`: given `1 / k`-density of `boundaryNet U τ k`
on `frontier (collarDomain U τ k)` and `collarRadius τ 0 < riemannExtRadius U`, every boundary
point `ζ ∈ frontier U` is approximated arbitrarily closely by elements of `boundaryNet U τ k`
for arbitrarily large `k`. -/
theorem frontier_accum_of_boundaryNet_dense {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U)
    (hdense : ∀ k : ℕ, 1 ≤ k → ∀ w ∈ frontier (collarDomain U τ k),
      ∃ a ∈ boundaryNet U τ k, ‖w - a‖ < 1 / (k : ℝ))
    {ζ : ℂ} (hζ : ζ ∈ frontier U) {ε : ℝ} (hε : 0 < ε) (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    ∃ k : ℕ, k₀ ≤ k ∧ ∃ a ∈ boundaryNet U τ k, ‖a - ζ‖ < ε := by
  rw [frontier_eq_image_sphere_one hU] at hζ; obtain ⟨u, hu_sph, rfl⟩ := hζ
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  let C : ℝ := domainLipConst U; have hC_pos : 0 < C := by linarith [two_le_domainLipConst hU]
  let k : ℕ := max k₀ (max (Nat.ceil (2 * C * collarRadius τ 0 / ε) + 1) (Nat.ceil (2 / ε) + 1))
  have hk_ge : k₀ ≤ k := le_max_left _ _; have hk1 : 1 ≤ k := hk₀.trans hk_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk_inv : 1 / (k : ℝ) < ε / 2 := by
    have h1 : ((Nat.ceil (2 / ε) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    push_cast at h1; rw [div_lt_div_iff₀ hk_pos (by norm_num)]
    linarith [(div_lt_iff₀ hε).mp (by linarith [Nat.le_ceil (2 / ε)] : 2 / ε < (k : ℝ))]
  have hCρ : C * collarRadius τ k < ε / 2 := by
    have h1 : ((Nat.ceil (2 * C * collarRadius τ 0 / ε) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    push_cast at h1
    have hpow := (by linarith [Nat.le_ceil (2 * C * collarRadius τ 0 / ε)] :
      2 * C * collarRadius τ 0 / ε < (k : ℝ)).trans_le (nat_le_two_pow k)
    exact (mul_le_mul_of_nonneg_left (collarRadius_le_div_two_pow hτ k) hC_pos.le).trans_eq
      (by ring : C * (collarRadius τ 0 / (2 : ℝ) ^ k) = (C * collarRadius τ 0) / (2 : ℝ) ^ k)
      |>.trans_lt <| by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [(div_lt_iff₀ hε).mp hpow]
  let v : ℂ := ((1 + collarRadius τ k : ℝ) : ℂ) * u
  have hv_sph : v ∈ sphere (0 : ℂ) (1 + collarRadius τ k) := by
    rw [mem_sphere_zero_iff_norm]; dsimp [v]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [collarRadius_pos hτ k]), hu_norm, mul_one]
  obtain ⟨a, ha, hwa⟩ := hdense k hk1 (riemannMapExt U v)
    (frontier_collarDomain hU hτ hρ k ▸ ⟨v, hv_sph, rfl⟩)
  refine ⟨k, hk_ge, a, ha, ?_⟩
  have hu_cl : u ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U) := by
    rw [mem_closedBall_zero_iff, hu_norm]; linarith [riemannExtRadius_pos hU]
  have hv_cl : v ∈ closedBall (0 : ℂ) (1 + riemannExtRadius U) := by
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hv_sph]
    linarith [collarRadius_anti hτ (Nat.zero_le k)]
  have hvu_dist : ‖v - u‖ = collarRadius τ k := by
    rw [show v - u = ((collarRadius τ k : ℝ) : ℂ) * u by dsimp [v]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (collarRadius_pos hτ k), hu_norm, mul_one]
  have hwu := (norm_riemannMapExt_sub_le hU hv_cl hu_cl).trans_lt (hvu_dist ▸ hCρ)
  have htri := norm_add_le (a - riemannMapExt U v) (riemannMapExt U v - riemannMapExt U u)
  rw [sub_add_sub_cancel, norm_sub_rev a (riemannMapExt U v)] at htri; linarith

/-- Threshold form of boundary-net accumulation: for `τ 1` sufficiently large, every boundary
point `ζ ∈ frontier U` is approximated within any `ε > 0` by a point of `boundaryNet U τ k`
for some `k ≥ k₀`. -/
theorem frontier_subset_closure_iUnion_boundaryNet {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) (α : ℝ) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ ζ ∈ frontier U, ∀ ε > 0, ∀ k₀ : ℕ, 1 ≤ k₀ →
        ∃ k : ℕ, k₀ ≤ k ∧ ∃ a ∈ boundaryNet U τ k, ‖a - ζ‖ < ε := by
  obtain ⟨T, hT, hnet⟩ := exists_threshold_boundaryNet hU α
  exact ⟨T, hT, fun τ hτ hT1 ζ hζ ε hε k₀ hk₀ ↦
    frontier_accum_of_boundaryNet_dense hU hτ (hnet τ hτ hT1).1
      (fun k hk ↦ ((hnet τ hτ hT1).2 k hk).2.2.2.2) hζ hε k₀ hk₀⟩

end BoundaryNets

end Papers.arxiv_2511_23343
