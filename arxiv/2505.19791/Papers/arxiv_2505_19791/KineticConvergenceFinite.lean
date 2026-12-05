/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.SymmetricEmpirical
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2505_19791.KineticConcentration

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Long-Time Finite-Growth Kinetic Convergence (Theorem 5(i))

Formalizes the quantitative `1`-Wasserstein Dirac distance bound, weak-\* compactness / Cauchy
convergence on bounded-population regimes, and both finite-population regimes of Theorem 5 from
Section 6.3 of `arXiv:2505.19791`:

* `dist_diracWassersteinSpace_le_sqrt_kineticVariance`: quantitative `1`-Wasserstein bound
  `W₁(μ, δ_c) ≤ √(V(μ) + ‖M₁(μ) - c‖²)`.
* `convergence_kinetic_typeII_finite`: Type II finite-growth weak-\* and `W₁` convergence to a
  finite convex combination of pairwise `≥ 1`-separated Dirac masses summing in barycenter to `M_*`.
* `convergence_kinetic_typeI_finite`: Type I finite-growth consensus convergence `f_t → δ_{M_*}`
  weakly and in `W₁`.

## Source correspondence

* Section 6.3 (`\label{thm: Convergence_kin}`, finite-population regimes `N_∞ < ∞`).

## Formalization Notes

None in Theorem 5 (see `KineticConcentration.lean` for Lemma 5).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section DiracHelpers

variable {d : ℕ}

private lemma tendsto_of_forall_dist_lt {u : ℝ → ℝ}
    (hcau : ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ s ≥ T₀, ∀ t ≥ T₀, dist (u s) (u t) < ε) :
    ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  have hseq : CauchySeq (fun n : ℕ ↦ u (n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := hcau ε hε
    refine ⟨Nat.ceil (max T₀ 0), fun m hm n hn ↦ ?_⟩
    have hm' : T₀ ≤ (m : ℝ) := (le_max_left T₀ 0).trans
      ((Nat.le_ceil (max T₀ 0)).trans (Nat.cast_le.2 hm))
    have hn' : T₀ ≤ (n : ℝ) := (le_max_left T₀ 0).trans
      ((Nat.le_ceil (max T₀ 0)).trans (Nat.cast_le.2 hn))
    exact hT₀ m hm' n hn'
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hseq
  refine ⟨L, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨T₁, hT₁⟩ := hcau (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hL (ε / 2) (half_pos hε)
  refine ⟨max T₁ (N₀ : ℝ), fun t ht ↦ ?_⟩
  let n : ℕ := Nat.ceil (max t 0)
  have hnt : t ≤ (n : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
  have hN₀_le : N₀ ≤ n := by
    exact_mod_cast (le_max_right T₁ (N₀ : ℝ)).trans (ht.trans hnt)
  have ht1 : T₁ ≤ t := (le_max_left T₁ (N₀ : ℝ)).trans ht
  have hn1 : T₁ ≤ (n : ℝ) := ht1.trans hnt
  calc dist (u t) L ≤ dist (u t) (u n) + dist (u n) L := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hT₁ t ht1 n hn1) (hN₀ n hN₀_le)
    _ = ε := add_halves ε

private lemma integral_norm_sub_sq_eq {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    (hfin2 : TauCeti.HasFiniteMoment 2 μ) (c : Euc d) :
    ∫ x, ‖x - c‖ ^ 2 ∂μ = kineticVariance μ + ‖kineticMomentOne μ - c‖ ^ 2 := by
  let m := kineticMomentOne μ
  have hfin1 : TauCeti.HasFiniteMoment 1 μ := by
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hfin2
    exact TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_exponent one_le_two⟩
  have hi1 : Integrable (fun x : Euc d ↦ x) μ := hfin1.memLp_id.integrable le_rfl
  have hi1m : Integrable (fun x : Euc d ↦ x - m) μ := hi1.sub (integrable_const m)
  have hi2 : Integrable (fun x : Euc d ↦ ‖x - m‖ ^ 2) μ := by
    simpa [sub_eq_add_neg] using
      ((hfin2.memLp_id.sub (memLp_const m)).norm.integrable_sq)
  have hi_in : Integrable (fun x : Euc d ↦ @inner ℝ _ _ (x - m) (m - c)) μ := by
    rw [show (fun x : Euc d ↦ @inner ℝ _ _ (x - m) (m - c)) =
        fun x ↦ innerSL ℝ (m - c) (x - m) from
      funext fun x ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ (m - c)).integrable_comp hi1m
  have h_cross : ∫ x : Euc d, 2 * @inner ℝ _ _ (x - m) (m - c) ∂μ = 0 := by
    have hL := (innerSL ℝ (m - c)).integral_comp_comm hi1m
    have hzero : ∫ x : Euc d, (x - m) ∂μ = 0 := by
      rw [integral_sub hi1 (integrable_const m), integral_const, probReal_univ, one_smul,
        ← kineticMomentOne_def, sub_self]
    rw [hzero, map_zero] at hL
    have h0 : ∫ x : Euc d, @inner ℝ _ _ (x - m) (m - c) ∂μ = 0 := by
      simpa only [innerSL_apply_apply, real_inner_comm] using hL
    rw [integral_const_mul, h0, mul_zero]
  have hi_sum : Integrable (fun x : Euc d ↦ ‖x - m‖ ^ 2 + 2 * @inner ℝ _ _ (x - m) (m - c)) μ :=
    hi2.add (hi_in.const_mul 2)
  have h_eq : (fun x : Euc d ↦ ‖x - c‖ ^ 2) =
      fun x : Euc d ↦ (‖x - m‖ ^ 2 + 2 * @inner ℝ _ _ (x - m) (m - c)) + ‖m - c‖ ^ 2 := by
    ext x
    have h1 := norm_add_sq_real (x - m) (m - c)
    rw [sub_add_sub_cancel] at h1
    exact h1
  rw [h_eq, integral_add hi_sum (integrable_const _),
    integral_add hi2 (hi_in.const_mul 2), h_cross, add_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← kineticVariance_def]

private lemma sq_integral_norm_sub_le {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    (hfin2 : TauCeti.HasFiniteMoment 2 μ) (c : Euc d) :
    (∫ x, ‖x - c‖ ∂μ) ^ 2 ≤ ∫ x, ‖x - c‖ ^ 2 ∂μ := by
  let E := ∫ x, ‖x - c‖ ∂μ
  have hfin1 : TauCeti.HasFiniteMoment 1 μ := by
    obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 hfin2
    exact TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.mono_exponent one_le_two⟩
  have hi1 : Integrable (fun x : Euc d ↦ ‖x - c‖) μ :=
    (hfin1.memLp_id.integrable le_rfl).sub (integrable_const c) |>.norm
  have hi2 : Integrable (fun x : Euc d ↦ ‖x - c‖ ^ 2) μ := by
    simpa [sub_eq_add_neg] using
      ((hfin2.memLp_id.sub (memLp_const c)).norm.integrable_sq)
  have hi_sub : Integrable (fun x : Euc d ↦ ‖x - c‖ ^ 2 - 2 * E * ‖x - c‖) μ :=
    hi2.sub (hi1.const_mul (2 * E))
  have h_nn : 0 ≤ ∫ x, (‖x - c‖ - E) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h_exp : (fun x : Euc d ↦ (‖x - c‖ - E) ^ 2) =
      fun x : Euc d ↦ (‖x - c‖ ^ 2 - 2 * E * ‖x - c‖) + E ^ 2 := by
    ext x; ring
  rw [h_exp, integral_add hi_sub (integrable_const _),
    integral_sub hi2 (hi1.const_mul (2 * E)), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at h_nn
  change 0 ≤ (∫ x, ‖x - c‖ ^ 2 ∂μ) - 2 * E * E + E ^ 2 at h_nn
  change E ^ 2 ≤ ∫ x, ‖x - c‖ ^ 2 ∂μ
  linarith

/-- Global continuity of any kinetic weak solution on `[0, ∞)`. -/
theorem continuousOn_of_isKineticConsensusWeakSolution_global
    {ψ : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) :
    ContinuousOn f (Ici 0) :=
  fun t (ht : 0 ≤ t) ↦
    (((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1
      (hf (t + 1) (by linarith))).2.1.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith : t < t + 1)))
        fun _ hx ↦ ⟨hx.1, hx.2⟩)

/-- Quantitative `1`-Wasserstein bound to a Dirac mass `δ_c`:
`dist μ (diracWassersteinSpace 1 c) ≤ √(V(μ) + ‖M₁(μ) - c‖²)`. -/
theorem dist_diracWassersteinSpace_le_sqrt_kineticVariance
    (μ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)))
    (hfin2 : TauCeti.HasFiniteMoment 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) :
    dist μ (MeasureTheory.diracWassersteinSpace 1 c) ≤
      Real.sqrt (kineticVariance ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) +
        ‖kineticMomentOne ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) - c‖ ^ 2) := by
  let μm := ((μ : ProbEuc d) : Measure (Euc d))
  have hi_dist : Integrable (fun x : Euc d ↦ ‖x - c‖) μm :=
    (μ.hasFiniteMoment.memLp_id.integrable le_rfl).sub (integrable_const c) |>.norm
  have hE_le : ∫ x, ‖x - c‖ ∂μm ≤
      Real.sqrt (kineticVariance μm + ‖kineticMomentOne μm - c‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← integral_norm_sub_sq_eq hfin2 c]
    exact sq_integral_norm_sub_le hfin2 c
  have h_sup_le (φ : Euc d → ℝ) (hφ : LipschitzWith 1 φ) :
      ∫ x, φ x ∂μm -
          ∫ x, φ x ∂((MeasureTheory.diracWassersteinSpace 1 c : ProbEuc d) : Measure (Euc d)) ≤
        Real.sqrt (kineticVariance μm + ‖kineticMomentOne μm - c‖ ^ 2) := by
    rw [MeasureTheory.coe_diracWassersteinSpace, integral_dirac]
    have hi_φ : Integrable φ μm := μ.hasFiniteMoment.integrable_of_lipschitzWith hφ
    have h_sub : ∫ x, φ x ∂μm - φ c = ∫ x, (φ x - φ c) ∂μm := by
      rw [integral_sub hi_φ (integrable_const (φ c)), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [h_sub]
    refine (integral_mono_ae (hi_φ.sub (integrable_const _)) hi_dist (ae_of_all _ fun x ↦ ?_)).trans
      hE_le
    exact (le_abs_self _).trans (by simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul x c)
  have hed : TauCeti.wassersteinEDist 1 μm
      ((MeasureTheory.diracWassersteinSpace 1 c : ProbEuc d) : Measure (Euc d)) ≤
      ENNReal.ofReal (Real.sqrt (kineticVariance μm + ‖kineticMomentOne μm - c‖ ^ 2)) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero μ.hasFiniteMoment
      (MeasureTheory.diracWassersteinSpace 1 c).hasFiniteMoment (0 : Euc d)]
    exact iSup₂_le fun φ hφ ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (h_sup_le φ hφ)
  rw [TauCeti.WassersteinSpace.dist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

/-- If compactly supported measures `f t` satisfy `dist (f t) (δ_{c t}) → 0` inside a fixed
ball `closedBall 0 R`, then `∫ φ d(f t) - φ (c t) → 0` for every bounded continuous `φ`. -/
theorem tendsto_integral_sub_eval_zero_of_tendsto_dist_dirac
    {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} {R : ℝ} (_hR : 0 ≤ R)
    (hsupp : ∀ t ≥ (0 : ℝ),
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hc_bd : ∀ t ≥ (0 : ℝ), ‖c t‖ ≤ R)
    (hdist : Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (c t)))
      atTop (𝓝 0))
    (φ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun t ↦ ∫ x, φ x ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) - φ (c t)) atTop (𝓝 0) := by
  let ρ (m : ℕ) : ContDiffBump (0 : Euc d) := ContDiffBump.shrinking one_pos m
  let clm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let φm (m : ℕ) (x : Euc d) : ℝ := ((ρ m).normed volume ⋆[clm, volume] φ) x
  have hthick : Metric.thickening 1 (Metric.closedBall (0 : Euc d) R) ⊆
      Metric.closedBall (0 : Euc d) (R + 1) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
    rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    rw [dist_eq_norm] at hxy
    have hx_le := norm_le_norm_sub_add x y
    linarith
  have huc : UniformContinuousOn φ (Metric.thickening 1 (Metric.closedBall (0 : Euc d) R)) :=
    (isCompact_closedBall (0 : Euc d) (R + 1)).uniformContinuousOn_of_continuous
      φ.continuous.continuousOn |>.mono hthick
  have hunif : TendstoUniformlyOn φm φ atTop (Metric.closedBall (0 : Euc d) R) :=
    ContDiffBump.tendstoUniformlyOn_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      one_pos huc φ.continuous.aestronglyMeasurable
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 3) (by positivity)).exists
  have hφm_cd : ContDiff ℝ 1 (φm m) :=
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left clm (ρ m).contDiff_normed
      φ.continuous.locallyIntegrable
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
    (hφm_cd.continuous_fderiv one_ne_zero).continuousOn
  let K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right K₀ 0
  have hφm_lip : LipschitzOnWith ⟨K, hK0⟩ (φm m) (Metric.closedBall (0 : Euc d) R) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      change ‖φm m x - φm m y‖ ≤ K * ‖x - y‖
      exact (convex_closedBall (0 : Euc d) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hφm_cd.differentiable one_ne_zero) z)
        (fun z hz ↦ (hK₀ z hz).trans (le_max_left K₀ 0)) hy hx
  obtain ⟨G, hG_lip, hG_eq⟩ := hφm_lip.extend_real
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hdist (ε / (3 * (K + 1))) (by positivity)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hsupp_t := hsupp t ht0
  have hc_mem : c t ∈ Metric.closedBall (0 : Euc d) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hc_bd t ht0
  have hG_int_f : ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) =
      ∫ x, G x ∂((f t : ProbEuc d) : Measure (Euc d)) :=
    integral_congr_ae ((ae_iff.2 hsupp_t).mono fun _ hx ↦ hG_eq hx)
  have hG_diff : |∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) - φm m (c t)| ≤
      K * dist (f t) (MeasureTheory.diracWassersteinSpace 1 (c t)) := by
    rw [hG_int_f, hG_eq hc_mem]
    have hdir := MeasureTheory.coe_diracWassersteinSpace (c t) (p := 1)
    have h_int_dir : G (c t) =
        ∫ x, G x ∂((MeasureTheory.diracWassersteinSpace 1 (c t) :
          ProbEuc d) : Measure (Euc d)) := by
      rw [hdir, integral_dirac]
    rw [h_int_dir]
    rcases eq_or_lt_of_le hK0 with hK_zero | hK_pos
    · have hconst (x : Euc d) : G x = G 0 := dist_le_zero.1 <|
        (hG_lip.dist_le_mul x 0).trans_eq (by
          change (K : ℝ) * dist x 0 = 0
          rw [← hK_zero, zero_mul])
      simp [hconst, ← hK_zero]
    · let g₁ (x : Euc d) : ℝ := K⁻¹ * G x
      have hg₁ : LipschitzWith 1 g₁ := lipschitzWith_iff_dist_le_mul.2 fun x y ↦ by
        have hxy : |G x - G y| ≤ K * dist x y := by
          rw [← Real.dist_eq]
          exact hG_lip.dist_le_mul x y
        rw [Real.dist_eq, show g₁ x - g₁ y = K⁻¹ * (G x - G y) by simp [g₁]; ring,
          abs_mul, abs_of_nonneg (inv_nonneg.2 hK_pos.le), NNReal.coe_one, one_mul]
        exact (mul_le_mul_of_nonneg_left hxy (inv_nonneg.2 hK_pos.le)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul])
      have hpos (η₁ η₂ : W1Euc d) :
          ∫ x, G x ∂((η₁ : ProbEuc d) : Measure (Euc d)) -
            ∫ x, G x ∂((η₂ : ProbEuc d) : Measure (Euc d)) ≤ K * dist η₁ η₂ := by
        have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₁
          (η₁.hasFiniteMoment.integrable_of_lipschitzWith hg₁)
          (η₂.hasFiniteMoment.integrable_of_lipschitzWith hg₁)
        have h2 : K⁻¹ * (∫ x, G x ∂((η₁ : ProbEuc d) : Measure (Euc d)) -
            ∫ x, G x ∂((η₂ : ProbEuc d) : Measure (Euc d))) ≤
            (TauCeti.wassersteinEDist 1 ((η₁ : ProbEuc d) : Measure (Euc d))
              ((η₂ : ProbEuc d) : Measure (Euc d))).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal
            (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist η₁ η₂)).1 <| by
            simpa [g₁, integral_const_mul, mul_sub] using h1
        rw [TauCeti.WassersteinSpace.dist_def]
        simpa [mul_inv_cancel_left₀ hK_pos.ne'] using mul_le_mul_of_nonneg_left h2 hK_pos.le
      have h_neg := hpos (MeasureTheory.diracWassersteinSpace 1 (c t)) (f t)
      rw [dist_comm] at h_neg
      exact abs_le.2 ⟨by linarith, hpos (f t) (MeasureTheory.diracWassersteinSpace 1 (c t))⟩
  have h1 : |∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d)) -
      ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))| ≤ ε / 3 := by
    have hi_φ : Integrable φ ((f t : ProbEuc d) : Measure (Euc d)) := φ.integrable _
    have hi_m : Integrable (φm m) ((f t : ProbEuc d) : Measure (Euc d)) := by
      obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
        hφm_cd.continuous.continuousOn
      exact (integrable_const M').mono' hφm_cd.continuous.aestronglyMeasurable
        ((ae_iff.2 hsupp_t).mono hM')
    rw [← integral_sub hi_φ hi_m]
    refine (abs_integral_le_integral_abs).trans <|
      (integral_mono_ae (hi_φ.sub hi_m).abs (integrable_const (ε / 3))
        ((ae_iff.2 hsupp_t).mono fun x hx ↦ ?_)).trans_eq (by simp [measureReal_def])
    simpa [Real.dist_eq] using (hm x hx).le
  have h2 : |∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) - φm m (c t)| < ε / 3 := by
    have hdt : dist (f t) (MeasureTheory.diracWassersteinSpace 1 (c t)) < ε / (3 * (K + 1)) := by
      simpa [Real.dist_eq] using hT₀ t htT₀
    have hmul : (K + 1) * dist (f t) (MeasureTheory.diracWassersteinSpace 1 (c t)) <
        (K + 1) * (ε / (3 * (K + 1))) := mul_lt_mul_of_pos_left hdt (by positivity)
    rw [show (K + 1) * (ε / (3 * (K + 1))) = ε / 3 by field_simp] at hmul
    have hK_le : K * dist (f t) (MeasureTheory.diracWassersteinSpace 1 (c t)) ≤
        (K + 1) * dist (f t) (MeasureTheory.diracWassersteinSpace 1 (c t)) :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    exact hG_diff.trans_lt (hK_le.trans_lt hmul)
  have h3 : |φm m (c t) - φ (c t)| < ε / 3 := by
    simpa [Real.dist_eq, abs_sub_comm] using hm (c t) hc_mem
  rw [Real.dist_eq, sub_zero]
  have hsplit : ∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d)) - φ (c t) =
      (∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d)) -
        ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))) +
      ((∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) - φm m (c t)) +
        (φm m (c t) - φ (c t))) := by ring
  rw [hsplit]
  calc |(_ : ℝ) + (_ + _)| ≤ |∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d)) -
        ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))| +
        |((∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) - φm m (c t)) +
          (φm m (c t) - φ (c t)))| := abs_add_le _ _
    _ ≤ _ + (|∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) - φm m (c t)| +
        |φm m (c t) - φ (c t)|) := add_le_add le_rfl (abs_add_le _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_le_of_lt h1 (add_lt_add h2 h3)
    _ = ε := by ring

end DiracHelpers

section TypeIIFiniteConvergenceHelpers

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private lemma abs_integral_fderiv_kineticVelocity_le
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {μ : Measure (Euc d)} [IsProbabilityMeasure μ] {R Kg : ℝ} (_hR : 0 ≤ R) (hKg0 : 0 ≤ Kg)
    (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0)
    {g : Euc d → ℝ} (hg : ContDiff ℝ 1 g)
    (hKg_lip : ∀ x ∈ Metric.closedBall (0 : Euc d) R,
      ∀ y ∈ Metric.closedBall (0 : Euc d) R, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ Kg * ‖x - y‖) :
    |∫ x, fderiv ℝ g x (kineticVelocity ψ μ x) ∂μ| ≤
      (Kg / 2) * kineticDissipation ψ μ := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  obtain ⟨Mg1, hMg1⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  let F (p : Euc d × Euc d) : ℝ := ψ ‖p.2 - p.1‖ * fderiv ℝ g p.1 (p.2 - p.1)
  have hF_cont : Continuous F :=
    (hψ.continuousOn.comp_continuous (continuous_snd.sub continuous_fst).norm
      fun _ ↦ norm_nonneg _).mul
      (((hg.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
        (continuous_snd.sub continuous_fst))
  have hprod_supp : ∀ᵐ p : Euc d × Euc d ∂(μ.prod μ),
      p.1 ∈ Metric.closedBall (0 : Euc d) R ∧ p.2 ∈ Metric.closedBall (0 : Euc d) R :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_closedBall.prod measurableSet_closedBall)).2
      ((ae_iff.2 hsupp).mono fun _ hx ↦ (ae_iff.2 hsupp).mono fun _ hy ↦ ⟨hx, hy⟩)
  have hF_int : Integrable F (μ.prod μ) := by
    refine (integrable_const (ψM * (max Mg1 0 * (2 * R)))).mono' hF_cont.aestronglyMeasurable ?_
    filter_upwards [hprod_supp] with ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
    have hxy : ‖y - x‖ ≤ 2 * R := (norm_sub_le y x).trans (by linarith)
    exact mul_le_mul (hψ_bd _ (norm_nonneg _))
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        ((hMg1 x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans (le_max_left Mg1 0))
        hxy (norm_nonneg _) (le_max_right Mg1 0)))
      (abs_nonneg _) hψM0
  have hrow (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      fderiv ℝ g x (kineticVelocity ψ μ x) = ∫ y, F (x, y) ∂μ := by
    have hi : Integrable (fun y ↦ ψ ‖y - x‖ • (y - x)) μ := by
      have hc : Continuous fun y : Euc d ↦ ψ ‖y - x‖ • (y - x) :=
        (hψ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
          fun _ ↦ norm_nonneg _).smul (continuous_id.sub continuous_const)
      refine (integrable_const (ψM * (2 * R))).mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_iff.2 hsupp] with y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx hy
      rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
      exact mul_le_mul (hψ_bd _ (norm_nonneg _)) ((norm_sub_le y x).trans (by linarith))
        (norm_nonneg _) hψM0
    rw [kineticVelocity_def]
    have hL := ((fderiv ℝ g x).integral_comp_comm hi).symm
    simpa only [F, ContinuousLinearMap.coe_comp, Function.comp_def, map_smul, smul_eq_mul] using hL
  have h_I : ∫ x, fderiv ℝ g x (kineticVelocity ψ μ x) ∂μ = ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod F hF_int]
    exact integral_congr_ae ((ae_iff.2 hsupp).mono fun x hx ↦ hrow x hx)
  let G (p : Euc d × Euc d) : ℝ := F (p.2, p.1)
  have hG_int : Integrable G (μ.prod μ) := by
    change Integrable (F ∘ Prod.swap) (μ.prod μ)
    exact (Measure.prod_swap (μ := μ) (ν := μ) ▸ hF_int).comp_measurable measurable_swap
  have hswap : ∫ p, F p ∂(μ.prod μ) = ∫ p, G p ∂(μ.prod μ) := by
    rw [integral_prod_symm G hG_int]
    simp [G, integral_prod F hF_int]
  let Kpair (p : Euc d × Euc d) : ℝ := Kg * (ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2)
  have hK_cont : Continuous Kpair := continuous_const.mul <|
    (hψ.continuousOn.comp_continuous (continuous_fst.sub continuous_snd).norm
      fun _ ↦ norm_nonneg _).mul ((continuous_fst.sub continuous_snd).norm.pow 2)
  have hK_int : Integrable Kpair (μ.prod μ) := by
    refine (integrable_const (Kg * (ψM * (2 * R) ^ 2))).mono' hK_cont.aestronglyMeasurable ?_
    filter_upwards [hprod_supp] with ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_of_nonneg (mul_nonneg hKg0
      (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hψ_bd _ (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
      (sq_nonneg _) hψM0) hKg0
  have h2I : 2 * ∫ x, fderiv ℝ g x (kineticVelocity ψ μ x) ∂μ =
      ∫ p, (F p + G p) ∂(μ.prod μ) := by
    rw [integral_add hF_int hG_int, ← hswap, h_I]; ring
  have h_abs : |2 * ∫ x, fderiv ℝ g x (kineticVelocity ψ μ x) ∂μ| ≤
      ∫ p, Kpair p ∂(μ.prod μ) := by
    rw [h2I]
    refine (abs_integral_le_integral_abs).trans <|
      integral_mono_ae (hF_int.add hG_int).abs hK_int ?_
    filter_upwards [hprod_supp] with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only [F, G, Kpair]
    have hrew : ψ ‖y - x‖ * fderiv ℝ g x (y - x) + ψ ‖x - y‖ * fderiv ℝ g y (x - y) =
        ψ ‖x - y‖ * ((fderiv ℝ g x - fderiv ℝ g y) (y - x)) := by
      rw [norm_sub_rev y x, show x - y = -(y - x) by abel, map_neg, sub_apply]
      ring
    rw [hrew, abs_mul, abs_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
    have hnorm : |(fderiv ℝ g x - fderiv ℝ g y) (y - x)| ≤ Kg * ‖x - y‖ ^ 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul_of_nonneg_right (hKg_lip x hx y hy) (norm_nonneg _)).trans_eq
          (by rw [norm_sub_rev, mul_assoc, ← sq])
    calc ψ ‖x - y‖ * |(fderiv ℝ g x - fderiv ℝ g y) (y - x)|
        ≤ ψ ‖x - y‖ * (Kg * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (hψ.nonneg _ (norm_nonneg _))
      _ = Kg * (ψ ‖x - y‖ * ‖x - y‖ ^ 2) := by ring
  have hD_int : Integrable (fun p : Euc d × Euc d ↦ ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2)
      (μ.prod μ) := by
    have hcont : Continuous fun p : Euc d × Euc d ↦ ψ ‖p.1 - p.2‖ * ‖p.1 - p.2‖ ^ 2 :=
      (hψ.continuousOn.comp_continuous (continuous_fst.sub continuous_snd).norm
        fun _ ↦ norm_nonneg _).mul ((continuous_fst.sub continuous_snd).norm.pow 2)
    refine (integrable_const (ψM * (2 * R) ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hprod_supp] with ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
      (sq_nonneg _) hψM0
  have h_eq_D : ∫ p, Kpair p ∂(μ.prod μ) = Kg * kineticDissipation ψ μ := by
    rw [kineticDissipation_def, ← integral_prod _ hD_int, ← integral_const_mul]
  rw [h_eq_D, abs_mul, abs_of_nonneg zero_le_two] at h_abs
  linarith

private lemma continuousOn_integral_fderiv_kineticVelocity_local
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {s : Set ℝ} {R : ℝ} (hR : 0 ≤ R) (hf_c : ContinuousOn f s)
    (hsupp : ∀ t ∈ s, ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0)
    {g : Euc d → ℝ} (hg : ContDiff ℝ 1 g) :
    ContinuousOn (fun r ↦ ∫ x, fderiv ℝ g x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d))) s := by
  have hg_fd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
    hg_fd.continuousOn
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (Metric.mem_closedBall_self hR))
  let C_V : ℝ := ψM + Lψ * (R + R)
  intro r₀ hr₀
  have hV_c (μ : W1Euc d) : Continuous (kineticVelocity ψ ((μ : ProbEuc d) : Measure (Euc d))) :=
    (continuous_kineticVelocity_uncurry hψ hψ_bd (continuous_const (y := μ))).comp
      (Continuous.prodMk_right 0)
  let H₀ (x : Euc d) : ℝ :=
    fderiv ℝ g x (kineticVelocity ψ ((f r₀ : ProbEuc d) : Measure (Euc d)) x)
  have hH₀_cont : Continuous H₀ := hg_fd.clm_apply (hV_c (f r₀))
  let χ : ContDiffBump (0 : Euc d) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let H₀_cut (x : Euc d) : ℝ := χ x * H₀ x
  have hH₀_cut_cont : Continuous H₀_cut := χ.continuous.mul hH₀_cont
  obtain ⟨MH', hMH'⟩ := hH₀_cut_cont.bounded_above_of_compact_support χ.hasCompactSupport.mul_right
  let φ₀ : Euc d →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup H₀_cut hH₀_cut_cont MH' hMH'
  have hlim_prob : Tendsto (fun r ↦ ∫ x, H₀ x ∂((f r : ProbEuc d) : Measure (Euc d)))
      (𝓝[s] r₀) (𝓝 (∫ x, H₀ x ∂((f r₀ : ProbEuc d) : Measure (Euc d)))) := by
    have heq (r : ℝ) (hr : r ∈ s) :
        ∫ x, H₀ x ∂((f r : ProbEuc d) : Measure (Euc d)) =
          ∫ x, φ₀ x ∂((f r : ProbEuc d) : Measure (Euc d)) := by
      refine integral_congr_ae ((ae_iff.2 (hsupp r hr)).mono fun x hx ↦ ?_)
      have hx1 : x ∈ Metric.closedBall (0 : Euc d) (R + 1) :=
        Metric.mem_closedBall.2 (by linarith [Metric.mem_closedBall.1 hx])
      simp [φ₀, H₀_cut, χ.one_of_mem_closedBall hx1]
    have hp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto).comp
        (hf_c r₀ hr₀)) φ₀
    rw [heq r₀ hr₀]
    exact hp.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun r hr ↦ (heq r hr).symm))
  have hlim_err : Tendsto (fun r ↦ ∫ x, fderiv ℝ g x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d)) -
      ∫ x, H₀ x ∂((f r : ProbEuc d) : Measure (Euc d))) (𝓝[s] r₀) (𝓝 0) := by
    have h0 : Tendsto (fun r ↦ Cg * C_V * dist (f r) (f r₀)) (𝓝[s] r₀) (𝓝 0) := by
      have hdt := (tendsto_iff_dist_tendsto_zero.1 (hf_c r₀ hr₀)).const_mul (Cg * C_V)
      rwa [mul_zero] at hdt
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun r hr ↦ ?_) h0
    have hi_r : Integrable (fun x ↦ fderiv ℝ g x
        (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x))
        ((f r : ProbEuc d) : Measure (Euc d)) := by
      have hFc : Continuous (fun x ↦ fderiv ℝ g x
          (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)) :=
        hg_fd.clm_apply (hV_c (f r))
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
        hFc.continuousOn
      exact (integrable_const M).mono' hFc.aestronglyMeasurable
        ((ae_iff.2 (hsupp r hr)).mono hM)
    have hi_0 : Integrable H₀ ((f r : ProbEuc d) : Measure (Euc d)) := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
        hH₀_cont.continuousOn
      exact (integrable_const M).mono' hH₀_cont.aestronglyMeasurable
        ((ae_iff.2 (hsupp r hr)).mono hM)
    rw [← integral_sub hi_r hi_0]
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (hi_r.sub hi_0).norm
        (integrable_const (Cg * C_V * dist (f r) (f r₀)))
        ((ae_iff.2 (hsupp r hr)).mono fun x hx ↦ ?_)).trans_eq (by simp [measureReal_def])
    dsimp only [Pi.sub_apply, H₀]
    rw [← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hCg x hx)
      (norm_kineticVelocity_sub_measure_le hψ hψ_bd (hsupp r hr) (hsupp r₀ hr₀) hx)
      (norm_nonneg _) hCg0 |>.trans_eq (by ring))
  have htot := hlim_err.add hlim_prob
  simpa only [ContinuousWithinAt, sub_add_cancel, zero_add] using htot

private lemma tendsto_integral_smooth_of_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0))
    {g : Euc d → ℝ} (hg : ContDiff ℝ 2 g) :
    ∃ L : ℝ, Tendsto (fun t ↦ ∫ x, g x ∂((f t : ProbEuc d) : Measure (Euc d))) atTop (𝓝 L) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  let N_inf := sSup (N '' Ici 0)
  have hN_inf_pos : 0 < N_inf := hN.zero_pos.trans_le (le_csSup hbdd ⟨0, mem_Ici.2 le_rfl, rfl⟩)
  have hN_lim : Tendsto N atTop (𝓝 N_inf) := hN.tendsto_limit_of_bddAbove hbdd
  have hf_c : ContinuousOn f (Ici 0) := continuousOn_of_isKineticConsensusWeakSolution_global hf
  have hD_int_Ici := integrableOn_kineticDissipation_of_bddAbove hf hN hψ hψ_bd hX_meas
    hRin hXB hf₀ hX_bd hbdd
  have hD_tail : Tendsto (fun s ↦ ∫ r in Ioi s,
      kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨Mg0, hMg0⟩ := (isCompact_closedBall (0 : Euc d) Rstar).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  let Mg := max Mg0 0
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : Euc d) Rstar).exists_bound_of_continuousOn
    (hg1.continuous_fderiv one_ne_zero).continuousOn
  let Kg := max K₀ 0
  have hKg_nn : 0 ≤ Kg := le_max_right K₀ 0
  have hKg_lip : ∀ x ∈ Metric.closedBall (0 : Euc d) Rstar,
      ∀ y ∈ Metric.closedBall (0 : Euc d) Rstar, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ Kg * ‖x - y‖ :=
    fun x hx y hy ↦ (convex_closedBall (0 : Euc d) Rstar).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hg1.differentiable one_ne_zero) z)
      (fun z hz ↦ (hK₀ z hz).trans (le_max_left K₀ 0)) hy hx
  have h_cauchy_NG :
      ∃ LG : ℝ, Tendsto (fun t ↦ N t * ∫ x, g x ∂((f t : ProbEuc d) : Measure (Euc d)))
        atTop (𝓝 LG) := by
    refine tendsto_of_forall_dist_lt fun ε hε ↦ ?_
    let C_D := (Kg / 2) * N_inf + 1
    have hCD_pos : 0 < C_D := by positivity
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hD_tail (ε / (2 * C_D)) (by positivity)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.1 hN_lim (ε / (4 * (Mg + 1))) (by positivity)
    refine ⟨max (max T₁ T₂) 0, fun s hs t ht ↦ ?_⟩
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm]; exact this t ht s hs (le_of_not_ge hst)
    have hs0 : 0 ≤ s := (le_max_right _ 0).trans hs
    have ht0 : 0 ≤ t := hs0.trans hst
    have hs1 : T₁ ≤ s := (le_max_left T₁ T₂).trans ((le_max_left _ 0).trans hs)
    have hs2 : T₂ ≤ s := (le_max_right T₁ T₂).trans ((le_max_left _ 0).trans hs)
    let T := t + 1
    have hfT := hf T (by linarith)
    have hid := integral_test_eq_sub hfT hN hψ hψ_bd hX_meas hRin hXB hf₀
      (fun r hr ↦ hX_bd r hr.1) (hg.of_le one_le_two) ⟨hs0, by dsimp [T]; linarith⟩
      ⟨ht0, by dsimp [T]; linarith⟩
    have hsupp_Icc : ∀ r ∈ Icc s t,
        ((f r : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ = 0 :=
      fun r hr ↦ measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd
        (hs0.trans hr.1)
    have hsub_st : Icc s t ⊆ Ici 0 := fun _ hr ↦ hs0.trans hr.1
    have h_tr_c : ContinuousOn (fun r ↦ N r * ∫ x, fderiv ℝ g x
        (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
          ∂((f r : ProbEuc d) : Measure (Euc d))) (Icc s t) :=
      (hN.continuousOn.mono hsub_st).mul
        (continuousOn_integral_fderiv_kineticVelocity_local hψ hψ_bd hRstar
          (hf_c.mono hsub_st) hsupp_Icc (hg.of_le one_le_two))
    have h_tr_int : IntervalIntegrable (fun r ↦ N r * ∫ x, fderiv ℝ g x
        (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
          ∂((f r : ProbEuc d) : Measure (Euc d))) volume s t :=
      (h_tr_c.mono (by rw [uIcc_of_le hst])).intervalIntegrable
    have hD_int_Ioi : IntegrableOn (fun r ↦ kineticDissipation ψ
        ((f r : ProbEuc d) : Measure (Euc d))) (Ioi s) volume :=
      hD_int_Ici.mono_set (Ioi_subset_Ici hs0)
    have hD_int_st : IntervalIntegrable (fun r ↦ kineticDissipation ψ
        ((f r : ProbEuc d) : Measure (Euc d))) volume s t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
        (hD_int_Ioi.mono_set Ioc_subset_Ioi_self)
    have h_tr_bd :
        |∫ r in s..t, N r * ∫ x, fderiv ℝ g x
            (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
              ∂((f r : ProbEuc d) : Measure (Euc d))| ≤
          (Kg / 2) * N_inf * ∫ r in Ioi s,
            kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) := by
      calc |∫ r in s..t, N r * ∫ x, fderiv ℝ g x
              (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
                ∂((f r : ProbEuc d) : Measure (Euc d))|
          ≤ ∫ r in s..t, ‖N r * ∫ x, fderiv ℝ g x
              (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
                ∂((f r : ProbEuc d) : Measure (Euc d))‖ := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_integral_norm hst
        _ ≤ ∫ r in s..t, (Kg / 2) * N_inf * kineticDissipation ψ
              ((f r : ProbEuc d) : Measure (Euc d)) := by
            refine intervalIntegral.integral_mono_on hst h_tr_int.norm
              (hD_int_st.const_mul _) fun r hr ↦ ?_
            have hr0 : 0 ≤ r := hs0.trans hr.1
            have hsupp_r := hsupp_Icc r hr
            have h_abs_r := abs_integral_fderiv_kineticVelocity_le hψ hψ_bd hRstar hKg_nn hsupp_r
              (hg.of_le one_le_two) hKg_lip
            have hNr_le : N r ≤ N_inf := le_csSup hbdd ⟨r, hr0, rfl⟩
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hN.pos hr0).le]
            calc N r * |∫ x, fderiv ℝ g x (kineticVelocity ψ
                    ((f r : ProbEuc d) : Measure (Euc d)) x)
                      ∂((f r : ProbEuc d) : Measure (Euc d))|
                ≤ N r * ((Kg / 2) * kineticDissipation ψ
                    ((f r : ProbEuc d) : Measure (Euc d))) :=
                  mul_le_mul_of_nonneg_left h_abs_r (hN.pos hr0).le
              _ = (Kg / 2) * N r * kineticDissipation ψ
                    ((f r : ProbEuc d) : Measure (Euc d)) := by ring
              _ ≤ (Kg / 2) * N_inf * kineticDissipation ψ
                    ((f r : ProbEuc d) : Measure (Euc d)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hNr_le (by positivity))
                    (kineticDissipation_nonneg hψ.nonneg _)
        _ = (Kg / 2) * N_inf * ∫ r in Ioc s t,
              kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hst]
        _ ≤ (Kg / 2) * N_inf * ∫ r in Ioi s,
              kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_set hD_int_Ioi
              (Eventually.of_forall fun r ↦ kineticDissipation_nonneg hψ.nonneg _)
              Ioc_subset_Ioi_self.eventuallySubset) (by positivity)
    have hbN_int : IntervalIntegrable (fun r ↦ b r (N r) * N r) volume s t :=
      ((hN.continuousOn_rate.mul hN.continuousOn).mono
        (by rw [uIcc_of_le hst]; exact hsub_st)).intervalIntegrable
    have hsrc_int : IntervalIntegrable (fun r ↦ (b r (N r) * N r) * g (X r (N r))) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hbN_int ⊢
      refine (hbN_int.const_mul Mg).mono' ?_ ?_
      · exact (((hN.continuousOn_rate.mul hN.continuousOn).mono
          (Ioc_subset_Icc_self.trans hsub_st)).aestronglyMeasurable
          measurableSet_Ioc).mul ((hg.continuous.measurable.comp hX_meas).aestronglyMeasurable)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 ≤ r := hs0.trans hr.1.le
        have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr0) (hN.pos hr0).le
        have hxR : X r (N r) ∈ Metric.closedBall (0 : Euc d) Rstar := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hX_bd r hr0).trans (le_max_right Rin XB)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbN0, mul_comm Mg]
        exact mul_le_mul_of_nonneg_left ((hMg0 _ hxR).trans (le_max_left Mg0 0)) hbN0
    have hsrc_bd : |∫ r in s..t, (b r (N r) * N r) * g (X r (N r))| ≤ Mg * (N t - N s) := by
      have h_bN_eq : ∫ r in s..t, b r (N r) * N r = N t - N s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
          (hN.continuousOn.mono hsub_st)
          (fun r hr ↦ hN.hasDerivAt (lt_of_le_of_lt hs0 hr.1)) hbN_int
      calc |∫ r in s..t, (b r (N r) * N r) * g (X r (N r))|
          ≤ ∫ r in s..t, ‖(b r (N r) * N r) * g (X r (N r))‖ := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_integral_norm hst
        _ ≤ ∫ r in s..t, Mg * (b r (N r) * N r) := by
            refine intervalIntegral.integral_mono_on hst hsrc_int.norm (hbN_int.const_mul Mg)
              fun r hr ↦ ?_
            have hr0 : 0 ≤ r := hs0.trans hr.1
            have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr0) (hN.pos hr0).le
            have hxR : X r (N r) ∈ Metric.closedBall (0 : Euc d) Rstar := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (hX_bd r hr0).trans (le_max_right Rin XB)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbN0, mul_comm Mg]
            exact mul_le_mul_of_nonneg_left ((hMg0 _ hxR).trans (le_max_left Mg0 0)) hbN0
        _ = Mg * (N t - N s) := by rw [intervalIntegral.integral_const_mul, h_bN_eq]
    have hD_lt : (Kg / 2) * N_inf *
        ∫ r in Ioi s, kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) < ε / 2 := by
      have hIoi_nn : 0 ≤ ∫ r in Ioi s, kineticDissipation ψ
          ((f r : ProbEuc d) : Measure (Euc d)) :=
        setIntegral_nonneg measurableSet_Ioi fun r _ ↦ kineticDissipation_nonneg hψ.nonneg _
      have h_tail : ∫ r in Ioi s, kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) <
          ε / (2 * C_D) := by
        simpa [Real.dist_eq, abs_of_nonneg hIoi_nn] using hT₁ s hs1
      have hmul : C_D * ∫ r in Ioi s, kineticDissipation ψ
          ((f r : ProbEuc d) : Measure (Euc d)) < C_D * (ε / (2 * C_D)) :=
        mul_lt_mul_of_pos_left h_tail hCD_pos
      rw [show C_D * (ε / (2 * C_D)) = ε / 2 by field_simp] at hmul
      have hle : (Kg / 2) * N_inf * ∫ r in Ioi s,
            kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) ≤
          C_D * ∫ r in Ioi s, kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C_D]; linarith) hIoi_nn
      exact hle.trans_lt hmul
    have hN_lt : Mg * (N t - N s) < ε / 2 := by
      have hNst_nn : 0 ≤ N t - N s := sub_nonneg.2 (hN.monotoneOn hs0 ht0 hst)
      have hNt_inf : N t ≤ N_inf := le_csSup hbdd ⟨t, ht0, rfl⟩
      have hNs_dist : N_inf - N s < ε / (4 * (Mg + 1)) := by
        have := hT₂ s hs2
        rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_csSup hbdd ⟨s, hs0, rfl⟩))]
          at this
      have hlt : (Mg + 1) * (N t - N s) < (Mg + 1) * (ε / (4 * (Mg + 1))) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      rw [show (Mg + 1) * (ε / (4 * (Mg + 1))) = ε / 4 by
        have hMg1 : Mg + 1 ≠ 0 := by linarith [le_max_right Mg0 (0 : ℝ)]
        field_simp [hMg1]] at hlt
      have hle : Mg * (N t - N s) ≤ (Mg + 1) * (N t - N s) :=
        mul_le_mul_of_nonneg_right (by linarith) hNst_nn
      linarith
    rw [dist_comm, Real.dist_eq]
    change |N t * ∫ x, g x ∂((f t : ProbEuc d) : Measure (Euc d)) -
        N s * ∫ x, g x ∂((f s : ProbEuc d) : Measure (Euc d))| < ε
    rw [hid]
    exact (abs_add_le _ _).trans_lt
      ((add_lt_add (h_tr_bd.trans_lt hD_lt) (hsrc_bd.trans_lt hN_lt)).trans_eq (add_halves ε))
  obtain ⟨LG, hLG⟩ := h_cauchy_NG
  refine ⟨N_inf⁻¹ * LG, (hN_lim.inv₀ hN_inf_pos.ne').mul hLG |>.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← mul_assoc, inv_mul_cancel₀ (hN.pos ht).ne', one_mul]

private lemma tendsto_probabilityMeasure_of_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    ∃ f_inf : ProbEuc d,
      Tendsto (fun t ↦ (f t : ProbEuc d)) atTop (𝓝 f_inf) := by
  let Rstar := max Rin XB
  have hsupp (t : ℝ) (ht : 0 ≤ t) :
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ = 0 :=
    measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd ht
  have h_lim_int (φ : Euc d →ᵇ ℝ) :
      ∃ L : ℝ, Tendsto (fun t ↦ ∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d))) atTop (𝓝 L) := by
    let ρ (m : ℕ) : ContDiffBump (0 : Euc d) := ContDiffBump.shrinking one_pos m
    let clm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let φm (m : ℕ) (x : Euc d) : ℝ := ((ρ m).normed volume ⋆[clm, volume] φ) x
    have hthick : Metric.thickening 1 (Metric.closedBall (0 : Euc d) Rstar) ⊆
        Metric.closedBall (0 : Euc d) (Rstar + 1) := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.1 hx
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [dist_eq_norm] at hxy
      have hx_le := norm_le_norm_sub_add x y
      linarith
    have huc : UniformContinuousOn φ (Metric.thickening 1 (Metric.closedBall (0 : Euc d) Rstar)) :=
      (isCompact_closedBall (0 : Euc d) (Rstar + 1)).uniformContinuousOn_of_continuous
        φ.continuous.continuousOn |>.mono hthick
    have hunif : TendstoUniformlyOn φm φ atTop (Metric.closedBall (0 : Euc d) Rstar) :=
      ContDiffBump.tendstoUniformlyOn_normed_convolution
        (ContDiffBump.tendsto_rOut_shrinking one_pos) one_pos huc φ.continuous.aestronglyMeasurable
    refine tendsto_of_forall_dist_lt fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / 4) (by positivity)).exists
    have hφm_cd : ContDiff ℝ 2 (φm m) :=
      (ρ m).hasCompactSupport_normed.contDiff_convolution_left clm (ρ m).contDiff_normed
        φ.continuous.locallyIntegrable
    obtain ⟨L, hL⟩ := tendsto_integral_smooth_of_bddAbove hf hN hψ hψ_bd hX_meas
      hRin hXB hf₀ hX_bd hbdd hφm_cd
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hL (ε / 4) (by positivity)
    refine ⟨max T₀ 0, fun s hs t ht ↦ ?_⟩
    have herr (u : ℝ) (hu : max T₀ 0 ≤ u) :
        |∫ x, φ x ∂((f u : ProbEuc d) : Measure (Euc d)) -
          ∫ x, φm m x ∂((f u : ProbEuc d) : Measure (Euc d))| ≤ ε / 4 := by
      have hu0 : 0 ≤ u := (le_max_right T₀ 0).trans hu
      have hi_φ : Integrable φ ((f u : ProbEuc d) : Measure (Euc d)) := φ.integrable _
      have hi_m : Integrable (φm m) ((f u : ProbEuc d) : Measure (Euc d)) := by
        obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : Euc d) Rstar).exists_bound_of_continuousOn
          hφm_cd.continuous.continuousOn
        exact (integrable_const M').mono' hφm_cd.continuous.aestronglyMeasurable
          ((ae_iff.2 (hsupp u hu0)).mono hM')
      rw [← integral_sub hi_φ hi_m]
      refine (abs_integral_le_integral_abs).trans <|
        (integral_mono_ae (hi_φ.sub hi_m).abs (integrable_const (ε / 4))
          ((ae_iff.2 (hsupp u hu0)).mono fun x hx ↦ ?_)).trans_eq (by simp [measureReal_def])
      simpa [Real.dist_eq] using (hm x hx).le
    have hsm : |∫ x, φm m x ∂((f s : ProbEuc d) : Measure (Euc d)) -
          ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))| < ε / 2 := by
      have hs0 := hT₀ s ((le_max_left T₀ 0).trans hs)
      have ht0 := hT₀ t ((le_max_left T₀ 0).trans ht)
      rw [Real.dist_eq] at hs0 ht0
      calc |∫ x, φm m x ∂((f s : ProbEuc d) : Measure (Euc d)) -
              ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))|
          ≤ |∫ x, φm m x ∂((f s : ProbEuc d) : Measure (Euc d)) - L| +
              |L - ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))| := abs_sub_le _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add hs0 (by rwa [abs_sub_comm])
        _ = ε / 2 := by ring
    rw [Real.dist_eq]
    calc |∫ x, φ x ∂((f s : ProbEuc d) : Measure (Euc d)) -
            ∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d))|
        ≤ |∫ x, φ x ∂((f s : ProbEuc d) : Measure (Euc d)) -
            ∫ x, φm m x ∂((f s : ProbEuc d) : Measure (Euc d))| +
            |∫ x, φm m x ∂((f s : ProbEuc d) : Measure (Euc d)) -
              ∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d))| := abs_sub_le _ _ _
      _ ≤ _ + (|∫ x, φm m x ∂((f s : ProbEuc d) : Measure (Euc d)) -
            ∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d))| +
            |∫ x, φm m x ∂((f t : ProbEuc d) : Measure (Euc d)) -
              ∫ x, φ x ∂((f t : ProbEuc d) : Measure (Euc d))|) :=
          add_le_add le_rfl (abs_sub_le _ _ _)
      _ < ε / 4 + (ε / 2 + ε / 4) := by
          have hs' := herr s hs
          have ht' := herr t ht
          rw [abs_sub_comm] at ht'
          linarith
      _ = ε := by ring
  choose L hL using h_lim_int
  let S : Set (ProbEuc d) := Set.range (fun t : ℝ ↦ (f (max t 0) : ProbEuc d))
  have hTight : IsTightMeasureSet {((μ : ProbEuc d) : Measure (Euc d)) | μ ∈ S} := by
    rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    refine fun ε _ ↦ ⟨Metric.closedBall (0 : Euc d) Rstar, isCompact_closedBall 0 Rstar, ?_⟩
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [hsupp (max t 0) (le_max_right t 0)]
    exact zero_le
  have hCpt : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hTight
  let l : Filter (ProbEuc d) := Filter.map (fun t : ℝ ↦ (f (max t 0) : ProbEuc d)) atTop
  have hl_le : l ≤ 𝓟 (closure S) :=
    Filter.le_principal_iff.2 (Filter.eventually_map.2 (Eventually.of_forall fun t ↦
      subset_closure ⟨t, rfl⟩))
  obtain ⟨f_inf, _, hclust⟩ := hCpt.exists_clusterPt hl_le
  have : NeBot (𝓝 f_inf ⊓ l) := hclust.neBot
  have heq (φ : Euc d →ᵇ ℝ) : ∫ x, φ x ∂f_inf = L φ := by
    have h1 : Tendsto (fun μ : ProbEuc d ↦ ∫ x, φ x ∂μ) (𝓝 f_inf) (𝓝 (∫ x, φ x ∂f_inf)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).continuousAt.tendsto
    have h2 : Tendsto (fun μ : ProbEuc d ↦ ∫ x, φ x ∂μ) l (𝓝 (L φ)) :=
      tendsto_map'_iff.2 <| (hL φ).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
    exact tendsto_nhds_unique (h1.mono_left inf_le_left) (h2.mono_left inf_le_right)
  refine ⟨f_inf, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦ ?_⟩
  rw [heq φ]
  exact hL φ

end TypeIIFiniteConvergenceHelpers

section Theorem5Finite

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- **Theorem 5(i), Type II**: when `N_∞ < ∞` and `ψ` is a
strictly unit-supported Type II weight, `f t` converges weakly in `ProbabilityMeasure` and in
`TauCeti.WassersteinSpace 1` to a finite convex combination `∑ i, a i • δ_{x i}` with pairwise
distances `‖x i - x j‖ ≥ 1` and barycenter `∑ i, a i • x i = M_*`. -/
theorem convergence_kinetic_typeII_finite
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    let N_inf := sSup (N '' Ici 0)
    let M_star : EuclideanSpace ℝ (Fin d) :=
      (N 0 / N_inf) • kineticMomentOne
          ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) +
        N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s)
    ∃ (J : ℕ) (a : Fin J → ℝ) (x : Fin J → EuclideanSpace ℝ (Fin d))
      (f_inf : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))),
      1 ≤ J ∧ (∀ i, 0 < a i) ∧ (∑ i, a i = 1) ∧ Pairwise (fun i j ↦ 1 ≤ ‖x i - x j‖) ∧
      ((f_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i) ∧
      (∀ i, ‖x i‖ ≤ max Rin XB) ∧
      ∑ i, a i • x i = M_star ∧
      Tendsto (fun t ↦ (f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (f_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) ∧
      Tendsto f atTop (𝓝 f_inf) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψ 0 + Lψ := fun _ hr ↦ hψ.isTypeII.le hr
  obtain ⟨f_inf_prob, hwk⟩ := tendsto_probabilityMeasure_of_bddAbove hf hN hψ.isTypeII.isLipschitz
    hψ_bd hX_meas hRin hXB hf₀ hX_bd hbdd
  have hsupp_ev : ∀ t : ℝ, ((f (max t 0) : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 Rstar)ᶜ = 0 :=
    fun t ↦ measure_compl_closedBall_global hf hN hψ.isTypeII.isLipschitz hψ_bd hX_meas hRin
      hf₀ hX_bd (le_max_right t 0)
  have hwk_ev : Tendsto (fun t : ℝ ↦ (f (max t 0) : ProbEuc d)) atTop (𝓝 f_inf_prob) :=
    hwk.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
  obtain ⟨hμ_fin, hinf_supp, hW_ev⟩ :=
    tendsto_wassersteinSpace_of_tendsto_probabilityMeasure_of_support hRstar hsupp_ev hwk_ev
  let f_inf := TauCeti.WassersteinSpace.mk f_inf_prob hμ_fin
  have hW_lim : Tendsto f atTop (𝓝 f_inf) :=
    hW_ev.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
  have hf_inf_coe : ((f_inf : ProbEuc d) : Measure (Euc d)) = (f_inf_prob : Measure (Euc d)) :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk f_inf_prob hμ_fin)
  have hD0 : kineticDissipation ψ (f_inf_prob : Measure (Euc d)) = 0 :=
    kineticDissipation_limit_eq_zero hf hN hψ.isTypeII.isLipschitz hψ_bd hX_meas hRin hXB hf₀
      hX_bd hbdd hwk
  obtain ⟨J, a, x, hJ, ha_pos, ha_sum, hpair, hμ_eq, hm1_eq⟩ :=
    exists_finset_sum_dirac_of_kineticDissipation_eq_zero hψ hinf_supp hD0
  have hM1_f : Tendsto (fun t ↦ kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d))) atTop
      (𝓝 (kineticMomentOne ((f_inf : ProbEuc d) : Measure (Euc d)))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ norm_kineticMomentOne_sub_le_dist (f t) f_inf)
      (tendsto_iff_dist_tendsto_zero.1 hW_lim)
  have hM1_star := tendsto_kineticMomentOne_of_bddAbove hf hN hψ.isTypeII.isLipschitz hψ_bd hX_meas
    hRin hXB hf₀ hX_bd hbdd
  have h_bary : ∑ i, a i • x i =
      (N 0 / sSup (N '' Ici 0)) • kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)) +
        (sSup (N '' Ici 0))⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s) := by
    rw [← hm1_eq, ← hf_inf_coe]
    exact tendsto_nhds_unique hM1_f hM1_star
  have hsum_apply (s : Finset (Fin J)) (S : Set (Euc d)) :
      (∑ j ∈ s, ENNReal.ofReal (a j) • Measure.dirac (x j)) S =
        ∑ j ∈ s, (ENNReal.ofReal (a j) • Measure.dirac (x j)) S := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert c t hc ih => simp [hc, ih]
  have hx_bd (i : Fin J) : ‖x i‖ ≤ Rstar := by
    by_contra hlt
    push Not at hlt
    have hmem : x i ∈ (Metric.closedBall (0 : Euc d) Rstar)ᶜ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hlt
    have hle : ENNReal.ofReal (a i) ≤ (f_inf_prob : Measure (Euc d))
        (Metric.closedBall (0 : Euc d) Rstar)ᶜ := by
      calc ENNReal.ofReal (a i) = (ENNReal.ofReal (a i) • Measure.dirac (x i))
              (Metric.closedBall (0 : Euc d) Rstar)ᶜ := by
            simp [Measure.dirac_apply' _ measurableSet_closedBall.compl, hmem]
        _ ≤ ∑ j : Fin J, (ENNReal.ofReal (a j) • Measure.dirac (x j))
              (Metric.closedBall (0 : Euc d) Rstar)ᶜ :=
            Finset.single_le_sum (f := fun j ↦ (ENNReal.ofReal (a j) • Measure.dirac (x j))
              (Metric.closedBall (0 : Euc d) Rstar)ᶜ) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        _ = (∑ j : Fin J, ENNReal.ofReal (a j) • Measure.dirac (x j))
              (Metric.closedBall (0 : Euc d) Rstar)ᶜ := (hsum_apply _ _).symm
        _ = (f_inf_prob : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ := by
            rw [← hμ_eq]
    rw [hinf_supp, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith [ha_pos i]
  refine ⟨J, a, x, f_inf, hJ, ha_pos, ha_sum, hpair, hf_inf_coe.trans hμ_eq, hx_bd, h_bary,
    ?_, hW_lim⟩
  rwa [show (f_inf : ProbEuc d) = f_inf_prob from TauCeti.WassersteinSpace.coe_mk f_inf_prob hμ_fin]

/-- **Theorem 5(i), Type I**: when `N_∞ < ∞` and `ψ` is a
positive Type I communication weight, `f t` converges weakly in `ProbabilityMeasure` and in
`TauCeti.WassersteinSpace 1` to `δ_{M_*}`. -/
theorem convergence_kinetic_typeI_finite
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsTypeICommWeight ψ Lψ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    let N_inf := sSup (N '' Ici 0)
    let M_star : EuclideanSpace ℝ (Fin d) :=
      (N 0 / N_inf) • kineticMomentOne
          ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) +
        N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s)
    Tendsto (fun t ↦ (f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) atTop
        (𝓝 (MeasureTheory.diracProba M_star)) ∧
      Tendsto f atTop (𝓝 (MeasureTheory.diracWassersteinSpace 1 M_star)) := by
  let N_inf := sSup (N '' Ici 0)
  let M_star : Euc d :=
    (N 0 / N_inf) • kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)) +
      N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s)
  have hV := tendsto_kineticVariance_zero_of_typeI_bddAbove hf hN hψ hX_meas hRin hXB hf₀ hX_bd
    hbdd
  have hM1 := tendsto_kineticMomentOne_of_bddAbove hf hN hψ.isLipschitz (fun r hr ↦ hψ.le r hr)
    hX_meas hRin hXB hf₀ hX_bd hbdd
  rw [show (N 0 / sSup (N '' Ici 0)) • kineticMomentOne ((f₀ : ProbEuc d) : Measure (Euc d)) +
      (sSup (N '' Ici 0))⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s) =
      M_star from rfl] at hM1
  have h_rad : Tendsto (fun t ↦ Real.sqrt (kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) +
      ‖kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d)) - M_star‖ ^ 2)) atTop (𝓝 0) := by
    have h_inner : Tendsto (fun t ↦ kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) +
        ‖kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d)) - M_star‖ ^ 2) atTop (𝓝 0) := by
      simpa using hV.add (((hM1.sub (tendsto_const_nhds (x := M_star))).norm).pow 2)
    simpa using h_inner.sqrt
  have hW_lim : Tendsto f atTop (𝓝 (MeasureTheory.diracWassersteinSpace 1 M_star)) := by
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) h_rad
    have hsupp_t := measure_compl_closedBall_global hf hN hψ.isLipschitz (fun r hr ↦ hψ.le r hr)
      hX_meas hRin hf₀ hX_bd ht
    have hfin2 : TauCeti.HasFiniteMoment 2 ((f t : ProbEuc d) : Measure (Euc d)) :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
        (ae_iff.2 hsupp_t)
    exact dist_diracWassersteinSpace_le_sqrt_kineticVariance (f t) hfin2 M_star
  refine ⟨?_, hW_lim⟩
  have hwk := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto).comp
    hW_lim
  rwa [MeasureTheory.diracWassersteinSpace_def] at hwk

end Theorem5Finite

end Papers.arxiv_2505_19791
