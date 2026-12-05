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

public import Papers.arxiv_2505_19791.KineticVariance
public import Papers.arxiv_2505_19791.MicroConvergence

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Kinetic Dissipation Regularity and Variance Decay (Lemma 4, Corollary 4)

Formalizes the kinetic energy dissipation regularity and Type I variance decay in Section 6.3 of
`arXiv:2505.19791`:

* Shared `1`-Wasserstein and weak-\* helpers (`norm_kineticMomentOne_sub_le_dist`,
  `measure_compl_closedBall_global`,
  `tendsto_wassersteinSpace_of_tendsto_probabilityMeasure_of_support`).
* `L¹` integrability, `W₁` increment estimate, uniform continuity, Barbalat decay `D(f_t) → 0`,
  and weak-\* limit zero-dissipation identity `D(f_∞) = 0` when `N_∞ < ∞`
  (Lemma 4 `\label{lemma: D(f)_regularity}`).
* Pointwise coercivity `2 ψ_* V(μ) ≤ D(μ)` and variance decay `V(f_t) → 0` for positive Type I
  weights when `N_∞ < ∞` (Corollary 4 `\label{corollary: psi_pos}`).

## Source correspondence

* Section 6.3.

## Formalization Notes

None in Lemma 4 or Corollary 4 (see `KineticConcentration.lean` for Lemma 5).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section SharedKineticHelpers

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- First moments are `1`-Lipschitz in the `1`-Wasserstein metric:
`‖M₁(μ) - M₁(ν)‖ ≤ dist μ ν`. -/
theorem norm_kineticMomentOne_sub_le_dist
    (μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))) :
    ‖kineticMomentOne ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      kineticMomentOne ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))‖ ≤ dist μ ν := by
  let v := kineticMomentOne ((μ : ProbEuc d) : Measure (Euc d)) -
    kineticMomentOne ((ν : ProbEuc d) : Measure (Euc d))
  change ‖v‖ ≤ dist μ ν
  by_cases hv : v = 0
  · simp [hv]
  · let e : Euc d := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    have hve : @inner ℝ _ _ e v = ‖v‖ := by
      rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, sq,
        mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), mul_one]
    let g (x : Euc d) : ℝ := @inner ℝ _ _ e x
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      change |@inner ℝ _ _ e x - @inner ℝ _ _ e y| ≤ ‖x - y‖
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul])
    have hiμ : Integrable (fun x : Euc d ↦ x) ((μ : ProbEuc d) : Measure (Euc d)) :=
      μ.hasFiniteMoment.memLp_id.integrable le_rfl
    have hiν : Integrable (fun x : Euc d ↦ x) ((ν : ProbEuc d) : Measure (Euc d)) :=
      ν.hasFiniteMoment.memLp_id.integrable le_rfl
    have hge_eq : @inner ℝ _ _ e v =
        ∫ x, g x ∂((μ : ProbEuc d) : Measure (Euc d)) -
          ∫ x, g x ∂((ν : ProbEuc d) : Measure (Euc d)) := by
      have hLμ := (innerSL ℝ e).integral_comp_comm hiμ
      have hLν := (innerSL ℝ e).integral_comp_comm hiν
      simp only [innerSL_apply_apply] at hLμ hLν
      dsimp only [v, g]
      rw [inner_sub_right, kineticMomentOne_def, kineticMomentOne_def, ← hLμ, ← hLν]
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
      (μ.hasFiniteMoment.integrable_of_lipschitzWith hg_lip)
      (ν.hasFiniteMoment.integrable_of_lipschitzWith hg_lip)
    rw [← hge_eq, hve] at hkr
    have hle := (ENNReal.ofReal_le_iff_le_toReal
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)).1 hkr
    rwa [← TauCeti.WassersteinSpace.dist_def] at hle

/-- Global `[0, ∞)` support propagation in `Metric.closedBall 0 (max Rin XB)` for global weak
solutions. -/
theorem measure_compl_closedBall_global
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : 0 ≤ t) :
    ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max Rin XB))ᶜ = 0 :=
  measure_compl_closedBall_eq_zero_of_isKineticConsensusWeakSolution (hf (t + 1) (by linarith)) hN
    hψ hψ_bd hX_meas hRin hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨ht, by linarith⟩

/-- Uniformly compactly supported weak-\* convergence along a nontrivial filter `L` upgrades to
`W₁` convergence in `TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))`, preserving the
support ball. -/
theorem tendsto_wassersteinSpace_of_tendsto_probabilityMeasure_of_support
    {ι : Type*} {L : Filter ι} [L.NeBot]
    {fs : ι → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))} {R : ℝ} (_hR : 0 ≤ R)
    (hsupp : ∀ i, ((fs i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hwk : Tendsto (fun i ↦ (fs i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) L (𝓝 μ)) :
    ∃ hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (EuclideanSpace ℝ (Fin d))),
      (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0 ∧
      Tendsto fs L (𝓝 (TauCeti.WassersteinSpace.mk μ hμ)) := by
  have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hwk
    (Metric.isClosed_closedBall (x := (0 : Euc d)) (ε := R)).isOpen_compl
  have hzero : (fun i ↦ ((fs i : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall (0 : Euc d) R)ᶜ) = fun _ ↦ 0 := funext hsupp
  rw [hzero, liminf_const, le_zero_iff] at hliminf
  have hμ : TauCeti.HasFiniteMoment 1 (μ : Measure (Euc d)) :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
      (ae_iff.2 hliminf)
  refine ⟨hμ, hliminf, ?_⟩
  let f_inf := TauCeti.WassersteinSpace.mk μ hμ
  change Tendsto fs L (𝓝 f_inf)
  have hf_inf_coe : ((f_inf : ProbEuc d) : Measure (Euc d)) = (μ : Measure (Euc d)) :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk μ hμ)
  refine (tendsto_wassersteinSpace_iff_forall_tendsto_integral_p_growth ENNReal.one_ne_top
    (0 : Euc d)).2 fun g hg _ ↦ ?_
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) (R + 1)).exists_bound_of_continuousOn
    hg.continuousOn
  let M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  let g_cut_fun (x : Euc d) : ℝ := radialCutoff (0 : Euc d) R x * g x
  have hg_cut_cont : Continuous g_cut_fun := (continuous_radialCutoff 0 R).mul hg
  have hg_cut_bd (x : Euc d) : ‖g_cut_fun x‖ ≤ M' := by
    by_cases hx : R + 1 ≤ dist x 0
    · simp [g_cut_fun, radialCutoff_eq_zero_of_le_dist hx, hM'0]
    · have hxc : x ∈ Metric.closedBall (0 : Euc d) (R + 1) :=
        Metric.mem_closedBall.2 (not_le.1 hx).le
      rw [Real.norm_eq_abs, abs_mul, radialCutoff_abs]
      have hMx := hM x hxc
      rw [Real.norm_eq_abs] at hMx
      exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one 0 R x)).trans
        (hMx.trans (le_max_left M 0))
  let g_cut : Euc d →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g_cut_fun hg_cut_cont M' hg_cut_bd
  have h_eq_i (i : ι) :
      ∫ x, g x ∂((fs i : ProbEuc d) : Measure (Euc d)) =
        ∫ x, g_cut x ∂((fs i : ProbEuc d) : Measure (Euc d)) := by
    refine integral_congr_ae ((ae_iff.2 (hsupp i)).mono fun x hx ↦ ?_)
    have hdist : dist x 0 ≤ R := by simpa [Metric.mem_closedBall] using hx
    simp [g_cut, g_cut_fun, radialCutoff_eq_one_of_dist_le hdist]
  have h_eq_lim :
      ∫ x, g x ∂((f_inf : ProbEuc d) : Measure (Euc d)) =
        ∫ x, g_cut x ∂(μ : Measure (Euc d)) := by
    rw [hf_inf_coe]
    refine integral_congr_ae ((ae_iff.2 hliminf).mono fun x hx ↦ ?_)
    have hdist : dist x 0 ≤ R := by simpa [Metric.mem_closedBall] using hx
    simp [g_cut, g_cut_fun, radialCutoff_eq_one_of_dist_le hdist]
  simp_rw [h_eq_i, h_eq_lim]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hwk g_cut

end SharedKineticHelpers

section Lemma4DissipationRegularity

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private lemma continuous_kineticVelocity_measure (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (μ : W1Euc d) :
    Continuous (kineticVelocity ψ ((μ : ProbEuc d) : Measure (Euc d))) :=
  (continuous_kineticVelocity_uncurry hψ hψ_bd (continuous_const (y := μ))).comp
    (Continuous.prodMk_right 0)

private lemma intervalIntegral_rate_mul_N {a b' : ℝ} (hN : HasPopulationGrowth b N)
    (ha : 0 ≤ a) (hab : a ≤ b') :
    ∫ r in a..b', b r (N r) * N r = N b' - N a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hN.continuousOn.mono fun _ hr ↦ ha.trans hr.1)
    (fun r hr ↦ hN.hasDerivAt (lt_of_le_of_lt ha hr.1))
    ((hN.continuousOn_rate.mul hN.continuousOn).mono
      (by rw [uIcc_of_le hab]; exact fun _ hr ↦ ha.trans hr.1)).intervalIntegrable

private lemma uniformContinuousOn_of_continuousOn_tendsto {u : ℝ → ℝ} {L : ℝ}
    (hu_c : ContinuousOn u (Ici 0)) (hu_lim : Tendsto u atTop (𝓝 L)) :
    UniformContinuousOn u (Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hu_lim (ε / 2) (half_pos hε)
  let T₂ := max T₁ 0 + 1
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := T₂)).uniformContinuousOn_of_continuous
      (hu_c.mono Icc_subset_Ici_self)) ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun s hs t ht hst ↦ ?_⟩
  have hst1 : |s - t| < 1 := (Real.dist_eq s t ▸ hst).trans_le (min_le_right δ₁ 1)
  rcases le_total (min s t) (max T₁ 0) with hm | hm
  · have hs2 : s ∈ Icc 0 T₂ := ⟨hs, by
      dsimp [T₂]; rw [abs_sub_lt_iff] at hst1
      rcases min_cases s t with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hst1.1, hst1.2]⟩
    have ht2 : t ∈ Icc 0 T₂ := ⟨ht, by
      dsimp [T₂]; rw [abs_sub_lt_iff] at hst1
      rcases min_cases s t with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hst1.1, hst1.2]⟩
    exact huc s hs2 t ht2 (hst.trans_le (min_le_left _ _))
  · have hs1 : T₁ ≤ s := (le_max_left T₁ 0).trans (hm.trans (min_le_left s t))
    have ht1 : T₁ ≤ t := (le_max_left T₁ 0).trans (hm.trans (min_le_right s t))
    calc dist (u s) (u t) ≤ dist (u s) L + dist L (u t) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hT₁ s hs1) (dist_comm (u t) L ▸ hT₁ t ht1)
      _ = ε := add_halves ε

private lemma continuousOn_integral_fderiv_kineticVelocity
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {s : Set ℝ} {R : ℝ} (hR : 0 ≤ R) (hf_c : ContinuousOn f s)
    (hsupp : ∀ t ∈ s, ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 R)ᶜ = 0)
    {g : Euc d → ℝ} (hg : ContDiff ℝ 1 g) :
    ContinuousOn (fun r ↦ ∫ x, fderiv ℝ g x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d))) s := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hg_fd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : Euc d) R).exists_bound_of_continuousOn
    hg_fd.continuousOn
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0 (Metric.mem_closedBall_self hR))
  let C_V : ℝ := ψM + Lψ * (R + R)
  intro r₀ hr₀
  let H₀ (x : Euc d) : ℝ :=
    fderiv ℝ g x (kineticVelocity ψ ((f r₀ : ProbEuc d) : Measure (Euc d)) x)
  have hH₀_cont : Continuous H₀ :=
    hg_fd.clm_apply (continuous_kineticVelocity_measure hψ hψ_bd (f r₀))
  obtain ⟨MH, hMH⟩ := (isCompact_closedBall (0 : Euc d) (R + 1)).exists_bound_of_continuousOn
    hH₀_cont.continuousOn
  let MH' := max MH 0
  have hMH'0 : 0 ≤ MH' := le_max_right MH 0
  let H₀_cut (x : Euc d) : ℝ := radialCutoff (0 : Euc d) R x * H₀ x
  have hH₀_cut_cont : Continuous H₀_cut := (continuous_radialCutoff 0 R).mul hH₀_cont
  have hH₀_cut_bd (x : Euc d) : ‖H₀_cut x‖ ≤ MH' := by
    by_cases hx : R + 1 ≤ dist x 0
    · simp [H₀_cut, radialCutoff_eq_zero_of_le_dist hx, hMH'0]
    · have hxc : x ∈ Metric.closedBall (0 : Euc d) (R + 1) :=
        Metric.mem_closedBall.2 (not_le.1 hx).le
      rw [Real.norm_eq_abs, abs_mul, radialCutoff_abs]
      have hMHx := hMH x hxc
      rw [Real.norm_eq_abs] at hMHx
      exact (mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one 0 R x)).trans
        (hMHx.trans (le_max_left MH 0))
  let φ₀ : Euc d →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup H₀_cut hH₀_cut_cont MH' hH₀_cut_bd
  have hlim_prob : Tendsto (fun r ↦ ∫ x, H₀ x ∂((f r : ProbEuc d) : Measure (Euc d)))
      (𝓝[s] r₀) (𝓝 (∫ x, H₀ x ∂((f r₀ : ProbEuc d) : Measure (Euc d)))) := by
    have heq (r : ℝ) (hr : r ∈ s) :
        ∫ x, H₀ x ∂((f r : ProbEuc d) : Measure (Euc d)) =
          ∫ x, φ₀ x ∂((f r : ProbEuc d) : Measure (Euc d)) := by
      refine integral_congr_ae ((ae_iff.2 (hsupp r hr)).mono fun x hx ↦ ?_)
      have hdist : dist x 0 ≤ R := by simpa [Metric.mem_closedBall] using hx
      simp [φ₀, H₀_cut, radialCutoff_eq_one_of_dist_le hdist]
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
      have hV_c : Continuous (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d))) :=
        continuous_kineticVelocity_measure hψ hψ_bd (f r)
      have hFc : Continuous (fun x ↦ fderiv ℝ g x
          (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)) :=
        hg_fd.clm_apply hV_c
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

/-- **Lemma 4 (`\label{lemma: D(f)_regularity}`, `L¹` integrability)**: when `N_∞ < ∞`, the
kinetic energy dissipation `t ↦ kineticDissipation ψ (f t)` is integrable on `[0, ∞)` (without
requiring `b ∈ L^∞` or continuity of `X`). -/
theorem integrableOn_kineticDissipation_of_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    IntegrableOn (fun t ↦ kineticDissipation ψ
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) (Ici 0) volume := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  let N_inf := sSup (N '' Ici 0)
  let V0 := kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d))
  have hf_c : ContinuousOn f (Ici 0) := fun t (ht : 0 ≤ t) ↦
    (((isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1
      (hf (t + 1) (by linarith))).2.1.continuousWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith : t < t + 1)))
          fun _ hx ↦ ⟨hx.1, hx.2⟩)
  have hsupp : ∀ t ∈ Ici (0 : ℝ),
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0 :=
    fun t ht ↦ measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd ht
  have hD_c : ContinuousOn (fun t ↦ kineticDissipation ψ ((f t : ProbEuc d) : Measure (Euc d)))
      (Ici 0) :=
    continuousOn_kineticDissipation hψ hψ_bd hRstar hf_c hsupp
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (V0 + (2 * Rstar) ^ 2 / N 0 * (N_inf - N 0)) 0 (fun n : ℕ ↦
      ((hD_c.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hfT := hf ((n : ℝ) + 1) (by linarith)
  have hbal := kineticVariance_balance hfT hN hψ hψ_bd hX_meas hRin hXB hf₀
    (fun r hr ↦ hX_bd r hr.1) ⟨le_rfl, by linarith⟩ ⟨hn, by linarith⟩
  have hD_int : IntervalIntegrable
      (fun r ↦ kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))) volume 0 n :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).2
      ((hD_c.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hND_int : IntervalIntegrable
      (fun r ↦ N r * kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))) volume 0 n :=
    ((hN.continuousOn.mono Icc_subset_Ici_self).mul (hD_c.mono Icc_subset_Ici_self)
      |>.mono (uIcc_of_le hn).subset).intervalIntegrable
  have hN0_le : N 0 * ∫ r in (0 : ℝ)..n,
      kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) ≤
      ∫ r in (0 : ℝ)..n,
        N r * kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hn (hD_int.const_mul (N 0)) hND_int fun r hr ↦
      mul_le_mul_of_nonneg_right (hN.le_self hr.1) (kineticDissipation_nonneg hψ.nonneg _)
  have hM1_cont : ContinuousOn
      (fun r ↦ kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d))) (Ici 0) := by
    intro r₀ hr₀
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun r ↦ norm_kineticMomentOne_sub_le_dist (f r) (f r₀))
      (tendsto_iff_dist_tendsto_zero.1 (hf_c r₀ hr₀)))
  have hM_bd (r : ℝ) (hr : 0 ≤ r) :
      ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ≤ 2 * Rstar := by
    have hm1 : ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d))‖ ≤ Rstar := by
      rw [kineticMomentOne_def]
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono_ae ((f r).hasFiniteMoment.memLp_id.integrable le_rfl).norm
          (integrable_const Rstar) ((ae_iff.2 (hsupp r hr)).mono fun y hy ↦ by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy)).trans_eq
          (by simp [measureReal_def])
    exact (norm_sub_le _ _).trans
      ((add_le_add hm1 ((hX_bd r hr).trans (le_max_right Rin XB))).trans_eq
        (by dsimp [Rstar]; ring))
  have hrhs_c : IntervalIntegrable (fun r ↦ b r (N r) * N r) volume 0 n :=
    ((hN.continuousOn_rate.mul hN.continuousOn).mono
      (by rw [uIcc_of_le hn]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hM_int : IntervalIntegrable (fun r ↦ (b r (N r) * N r) *
      ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2) volume 0 n := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hn] at hrhs_c ⊢
    refine (hrhs_c.const_mul ((2 * Rstar) ^ 2)).mono' ?_ ?_
    · have hmeas_m1 : AEStronglyMeasurable
          (fun r ↦ kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)))
          (volume.restrict (Ioc 0 n)) :=
        (hM1_cont.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioc
      have hmeas_bN : AEStronglyMeasurable (fun r ↦ b r (N r) * N r)
          (volume.restrict (Ioc 0 n)) :=
        ((hN.continuousOn_rate.mul hN.continuousOn).mono
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
      exact hmeas_bN.mul ((hmeas_m1.sub hX_meas.aestronglyMeasurable).norm.pow 2)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr.1.le) (hN.pos hr.1.le).le
      rw [Real.norm_of_nonneg (mul_nonneg hbN0 (sq_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hM_bd r hr.1.le) 2) hbN0
  have hM_bound :
      (∫ r in (0 : ℝ)..n, (b r (N r) * N r) *
        ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2) ≤
        (2 * Rstar) ^ 2 * (N_inf - N 0) := by
    have h1 := intervalIntegral.integral_mono_on hn hM_int
      (hrhs_c.const_mul ((2 * Rstar) ^ 2)) fun r hr ↦ by
        rw [mul_comm ((2 * Rstar) ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM_bd r hr.1) 2)
          (mul_nonneg (hN.rate_nonneg hr.1) (hN.pos hr.1).le)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hn
        (hN.continuousOn.mono Icc_subset_Ici_self)
        (fun r hr ↦ hN.hasDerivAt hr.1)
        ((hN.continuousOn_rate.mul hN.continuousOn).mono
          (by rw [uIcc_of_le hn]; exact Icc_subset_Ici_self)).intervalIntegrable] at h1
    have hN_le : N n ≤ N_inf := le_csSup hbdd ⟨n, hn, rfl⟩
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have hV_nn : 0 ≤ N n * kineticVariance ((f n : ProbEuc d) : Measure (Euc d)) :=
    mul_nonneg (hN.pos hn).le (kineticVariance_nonneg _)
  have hN0_mul : N 0 * ∫ r in (0 : ℝ)..n,
      kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) ≤
      N 0 * V0 + (2 * Rstar) ^ 2 * (N_inf - N 0) := by
    linarith [hbal, hN0_le, hM_bound, hV_nn]
  have hD_norm : ∫ r in (0 : ℝ)..n,
      ‖kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))‖ =
      ∫ r in (0 : ℝ)..n, kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) :=
    intervalIntegral.integral_congr fun r _ ↦
      Real.norm_of_nonneg (kineticDissipation_nonneg hψ.nonneg _)
  rw [hD_norm]
  have hdiv := (le_div_iff₀' hN.zero_pos).2 hN0_mul
  refine hdiv.trans_eq ?_
  field_simp [hN.zero_pos.ne']

/-- **Lemma 4 (`\label{lemma: D(f)_regularity}`, `W₁` increment estimate)**: for `0 ≤ s ≤ t`,
`dist (f s) (f t) ≤ ψM * (2 * R_*) * (t - s) + (2 * R_* / N 0) * (N t - N s)`. -/
theorem dist_kineticWeakSolution_le
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (f s) (f t) ≤
      ψM * (2 * max Rin XB) * (t - s) + (2 * max Rin XB / N 0) * (N t - N s) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have ht : 0 ≤ t := hs.trans hst
  let T := t + 1
  have hT : 0 < T := by linarith
  have hfT := hf T hT
  have hfT' := (isKineticConsensusWeakSolution_iff _ _ _ _ _ _ _).1 hfT
  have hsupp : ∀ r ∈ Ico 0 T,
      ((f r : ProbEuc d) : Measure (Euc d)) (Metric.closedBall 0 Rstar)ᶜ = 0 :=
    fun r hr ↦ measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd hr.1
  have hRHS_nn : 0 ≤ ψM * (2 * Rstar) * (t - s) + (2 * Rstar / N 0) * (N t - N s) :=
    add_nonneg (mul_nonneg (mul_nonneg hψM0 (by linarith)) (sub_nonneg.2 hst))
      (mul_nonneg (div_nonneg (by linarith) hN.zero_pos.le)
        (sub_nonneg.2 (hN.monotoneOn hs ht hst)))
  rw [dist_comm, TauCeti.WassersteinSpace.dist_def,
    TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero (f t).hasFiniteMoment
      (f s).hasFiniteMoment (0 : Euc d)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup₂_le fun φ hφ ↦ iSup_le fun hφ0 ↦
    ENNReal.ofReal_le_ofReal ?_)).trans_eq (ENNReal.toReal_ofReal hRHS_nn)
  let φ₁ (x : Euc d) : ℝ := max (-Rstar) (min Rstar (φ x))
  have hφ₁_lip : LipschitzWith 1 φ₁ :=
    by simpa using (LipschitzWith.const (-Rstar)).max ((LipschitzWith.const Rstar).min hφ)
  have hφ₁_bd (x : Euc d) : ‖φ₁ x‖ ≤ Rstar := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hφ₁_eq {x : Euc d} (hx : x ∈ Metric.closedBall (0 : Euc d) Rstar) : φ₁ x = φ x := by
    have hxR : ‖x‖ ≤ Rstar := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hφx : |φ x| ≤ Rstar := by
      calc |φ x| = dist (φ x) (φ 0) := by rw [Real.dist_eq, hφ0, sub_zero]
        _ ≤ ‖x‖ := by simpa [dist_zero_right] using hφ.dist_le_mul x 0
        _ ≤ Rstar := hxR
    simp [φ₁, min_eq_right (abs_le.1 hφx).2, max_eq_right (abs_le.1 hφx).1]
  have hφ_int_eq (r : ℝ) (hr : r ∈ Ico 0 T) :
      ∫ x, φ x ∂((f r : ProbEuc d) : Measure (Euc d)) =
        ∫ x, φ₁ x ∂((f r : ProbEuc d) : Measure (Euc d)) :=
    integral_congr_ae ((ae_iff.2 (hsupp r hr)).mono fun _ hx ↦ (hφ₁_eq hx).symm)
  rw [hφ_int_eq t ⟨ht, by dsimp [T]; linarith⟩, hφ_int_eq s ⟨hs, by dsimp [T]; linarith⟩]
  let ρ (n : ℕ) : ContDiffBump (0 : Euc d) := ContDiffBump.shrinking one_pos n
  let clm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let φn (n : ℕ) (x : Euc d) : ℝ := ((ρ n).normed volume ⋆[clm, volume] φ₁) x
  have hφn_cd (n : ℕ) : ContDiff ℝ 1 (φn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left clm (ρ n).contDiff_normed
      hφ₁_lip.continuous.locallyIntegrable
  have hφn_bd (n : ℕ) (x : Euc d) : |φn n x| ≤ Rstar := by
    simpa [Real.norm_eq_abs] using (ρ n).norm_normed_convolution_le hφ₁_bd x
  have hφn_lip (n : ℕ) : LipschitzWith 1 (φn n) := hφ₁_lip.normed_convolution (ρ n)
  have hφn_fd (n : ℕ) (x : Euc d) : ‖fderiv ℝ (φn n) x‖ ≤ 1 :=
    (norm_fderiv_le_of_lipschitz ℝ (hφn_lip n)).trans_eq NNReal.coe_one
  have h_unif : TendstoUniformly φn φ₁ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      hφ₁_lip.uniformContinuous
  have h_lim_int (μ : Measure (Euc d)) [IsProbabilityMeasure μ] (hφ₁_int : Integrable φ₁ μ) :
      Tendsto (fun n ↦ ∫ x, φn n x ∂μ) atTop (𝓝 (∫ x, φ₁ x ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformly_iff.1 h_unif (ε / 2)
      (half_pos hε)).exists_forall_of_atTop
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hi_n : Integrable (φn n) μ :=
      (integrable_const Rstar).mono' (hφn_lip n).continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφn_bd n x)
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hi_n hφ₁_int]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    refine (integral_mono_ae (hi_n.sub hφ₁_int).norm (integrable_const (ε / 2))
      (ae_of_all _ fun x ↦ by
        dsimp only
        rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (hN₀ n hn x).le)).trans_lt ?_
    simpa [measureReal_def] using half_lt_self hε
  have hφ₁_int (r : ℝ) : Integrable φ₁ ((f r : ProbEuc d) : Measure (Euc d)) :=
    (integrable_const Rstar).mono' hφ₁_lip.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφ₁_bd x)
  have hdiff_lim :
      Tendsto (fun n ↦ ∫ x, φn n x ∂((f t : ProbEuc d) : Measure (Euc d)) -
          ∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d))) atTop
        (𝓝 (∫ x, φ₁ x ∂((f t : ProbEuc d) : Measure (Euc d)) -
          ∫ x, φ₁ x ∂((f s : ProbEuc d) : Measure (Euc d)))) :=
    (h_lim_int _ (hφ₁_int t)).sub (h_lim_int _ (hφ₁_int s))
  refine le_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ ?_)
  have hid := integral_test_eq_sub hfT hN hψ hψ_bd hX_meas hRin hXB hf₀
    (fun r hr ↦ hX_bd r hr.1) (hφn_cd n) ⟨hs, by dsimp [T]; linarith⟩
    ⟨ht, by dsimp [T]; linarith⟩
  have h_V_bd (r : ℝ) (hr : r ∈ Ico 0 T) (x : Euc d)
      (hx : x ∈ Metric.closedBall (0 : Euc d) Rstar) :
      ‖kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x‖ ≤ ψM * (2 * Rstar) := by
    have hnorm_y : ∫ y, ‖y‖ ∂((f r : ProbEuc d) : Measure (Euc d)) ≤ Rstar := by
      simpa [measureReal_def] using integral_mono_ae
        ((f r).hasFiniteMoment.memLp_id.integrable le_rfl).norm (integrable_const Rstar)
        ((ae_iff.2 (hsupp r hr)).mono fun y hy ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    have hxR : ‖x‖ ≤ Rstar := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact (norm_kineticVelocity_le hψ.nonneg hψ_bd (f r).hasFiniteMoment x).trans
      (mul_le_mul_of_nonneg_left (by linarith) hψM0)
  have hIcc_sub : Icc s t ⊆ Ico 0 T := fun r hr ↦
    ⟨hs.trans hr.1, hr.2.trans_lt (by dsimp [T]; linarith)⟩
  have h_tr_cont : ContinuousOn (fun r ↦ N r * ∫ x, fderiv ℝ (φn n) x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d))) (Icc s t) :=
    (hN.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs))).mul
      (continuousOn_integral_fderiv_kineticVelocity hψ hψ_bd hRstar
        (hfT'.2.1.mono hIcc_sub) (fun r hr ↦ hsupp r (hIcc_sub hr)) (hφn_cd n))
  have h_tr_u : ContinuousOn (fun r ↦ N r * ∫ x, fderiv ℝ (φn n) x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d))) (uIcc s t) := by
    rwa [uIcc_of_le hst]
  have h_tr_int : IntervalIntegrable (fun r ↦ N r * ∫ x, fderiv ℝ (φn n) x
      (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
        ∂((f r : ProbEuc d) : Measure (Euc d))) volume s t :=
    h_tr_u.intervalIntegrable
  have h_tr_bd :
      (∫ r in s..t, N r * ∫ x, fderiv ℝ (φn n) x
          (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
            ∂((f r : ProbEuc d) : Measure (Euc d))) ≤ N t * (ψM * (2 * Rstar)) * (t - s) := by
    refine (intervalIntegral.integral_mono_on hst h_tr_int
      (by exact intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ N t * (ψM * (2 * Rstar))) volume s t)
      fun r hr ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    have hrT : r ∈ Ico 0 T := hIcc_sub hr
    have hNr_le : N r ≤ N t := hN.monotoneOn (hs.trans hr.1) ht hr.2
    have h_inner_le : ∫ x, fderiv ℝ (φn n) x
        (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
          ∂((f r : ProbEuc d) : Measure (Euc d)) ≤ ψM * (2 * Rstar) := by
      have hi_f : Integrable (fun x ↦ fderiv ℝ (φn n) x
          (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x))
          ((f r : ProbEuc d) : Measure (Euc d)) := by
        have hFc : Continuous (fun x ↦ fderiv ℝ (φn n) x
            (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)) :=
          ((hφn_cd n).continuous_fderiv one_ne_zero).clm_apply
            (continuous_kineticVelocity_measure hψ hψ_bd (f r))
        obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc d) Rstar).exists_bound_of_continuousOn
          hFc.continuousOn
        exact (integrable_const M).mono' hFc.aestronglyMeasurable
          ((ae_iff.2 (hsupp r hrT)).mono hM)
      refine (integral_mono_ae hi_f (integrable_const (ψM * (2 * Rstar)))
        ((ae_iff.2 (hsupp r hrT)).mono fun x hx ↦ ?_)).trans_eq (by simp [measureReal_def])
      exact (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul (hφn_fd n x) (h_V_bd r hrT x hx) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _))
    calc N r * ∫ x, fderiv ℝ (φn n) x
          (kineticVelocity ψ ((f r : ProbEuc d) : Measure (Euc d)) x)
            ∂((f r : ProbEuc d) : Measure (Euc d))
        ≤ N r * (ψM * (2 * Rstar)) :=
          mul_le_mul_of_nonneg_left h_inner_le (hN.pos (hs.trans hr.1)).le
      _ ≤ N t * (ψM * (2 * Rstar)) :=
          mul_le_mul_of_nonneg_right hNr_le (mul_nonneg hψM0 (by linarith))
  have hbN_int : IntervalIntegrable (fun r ↦ b r (N r) * N r) volume s t :=
    ((hN.continuousOn_rate.mul hN.continuousOn).mono
      (by rw [uIcc_of_le hst]; exact fun _ hr ↦ hs.trans hr.1)).intervalIntegrable
  have hsrc_int : IntervalIntegrable (fun r ↦ (b r (N r) * N r) * φn n (X r (N r))) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at hbN_int ⊢
    refine (hbN_int.const_mul Rstar).mono' ?_ ?_
    · exact (((hN.continuousOn_rate.mul hN.continuousOn).mono
        (Ioc_subset_Icc_self.trans fun _ hr ↦ hs.trans hr.1)).aestronglyMeasurable
        measurableSet_Ioc).mul ((hφn_lip n).continuous.measurable.comp hX_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 ≤ r := hs.trans hr.1.le
      have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr0) (hN.pos hr0).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbN0, mul_comm Rstar]
      exact mul_le_mul_of_nonneg_left (hφn_bd n _) hbN0
  have hsrc_bd :
      (∫ r in s..t, (b r (N r) * N r) * φn n (X r (N r))) ≤ Rstar * (N t - N s) := by
    have h1 := intervalIntegral.integral_mono_on hst hsrc_int (hbN_int.const_mul Rstar)
      fun r hr ↦ by
        have hr0 : 0 ≤ r := hs.trans hr.1
        have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr0) (hN.pos hr0).le
        rw [mul_comm Rstar]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hφn_bd n _)) hbN0
    rwa [intervalIntegral.integral_const_mul, intervalIntegral_rate_mul_N hN hs hst] at h1
  have hinit_bd :
      (N s - N t) * ∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d)) ≤ Rstar * (N t - N s) := by
    have h_int_s : |∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d))| ≤ Rstar := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact hφn_bd n x)).trans_eq (by simp [measureReal_def])
    have hNt_s : 0 ≤ N t - N s := sub_nonneg.2 (hN.monotoneOn hs ht hst)
    calc (N s - N t) * ∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d))
        ≤ |(N s - N t) * ∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d))| := le_abs_self _
      _ = (N t - N s) * |∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d))| := by
          rw [abs_mul, abs_sub_comm, abs_of_nonneg hNt_s]
      _ ≤ (N t - N s) * Rstar := mul_le_mul_of_nonneg_left h_int_s hNt_s
      _ = Rstar * (N t - N s) := mul_comm _ _
  have hNt_alg : N t * (∫ x, φn n x ∂((f t : ProbEuc d) : Measure (Euc d)) -
        ∫ x, φn n x ∂((f s : ProbEuc d) : Measure (Euc d))) ≤
      N t * (ψM * (2 * Rstar) * (t - s)) + 2 * Rstar * (N t - N s) := by
    linarith [hid, h_tr_bd, hsrc_bd, hinit_bd]
  have hNt_pos : 0 < N t := hN.pos ht
  have hN0_le_Nt : N 0 ≤ N t := hN.le_self ht
  have hdiv := (le_div_iff₀' hNt_pos).2 hNt_alg
  have hterm2 : 2 * Rstar * (N t - N s) / N t ≤ (2 * Rstar / N 0) * (N t - N s) := by
    rw [mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hRstar)
    rw [div_le_div_iff₀ hNt_pos hN.zero_pos]
    exact mul_le_mul_of_nonneg_left hN0_le_Nt (sub_nonneg.2 (hN.monotoneOn hs ht hst))
  rw [add_div, mul_div_cancel_left₀ _ hNt_pos.ne'] at hdiv
  exact hdiv.trans (add_le_add le_rfl hterm2)

/-- **Lemma 4 (`\label{lemma: D(f)_regularity}`, uniform continuity)**: when `N_∞ < ∞`,
`t ↦ kineticDissipation ψ (f t)` is uniformly continuous on `[0, ∞)`. -/
theorem uniformContinuousOn_kineticDissipation_of_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    UniformContinuousOn (fun t ↦ kineticDissipation ψ
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) (Ici 0) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hN_uc : UniformContinuousOn N (Ici 0) :=
    uniformContinuousOn_of_continuousOn_tendsto hN.continuousOn (hN.tendsto_limit_of_bddAbove hbdd)
  let C_D := 2 * (Lψ * (2 * Rstar) ^ 2 + ψM * (4 * Rstar))
  have hCD0 : 0 ≤ C_D := mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg hψ.lipConst_nonneg (sq_nonneg _)) (mul_nonneg hψM0 (by linarith)))
  let A_t := ψM * (2 * Rstar)
  have hA_t : 0 ≤ A_t := mul_nonneg hψM0 (by linarith)
  let B_N := 2 * Rstar / N 0
  have hB_N : 0 ≤ B_N := div_nonneg (by linarith) hN.zero_pos.le
  have hf_uc : UniformContinuousOn f (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δN, hδN, hN_u⟩ := Metric.uniformContinuousOn_iff.1 hN_uc
      (ε / (2 * (B_N + 1))) (by positivity)
    let δt := ε / (2 * (A_t + 1))
    refine ⟨min δt δN, lt_min (by positivity) hδN, fun s hs t ht hst ↦ ?_⟩
    have h_ordered {a b' : ℝ} (ha : 0 ≤ a) (hab : a ≤ b') (hdab : dist a b' < min δt δN) :
        dist (f a) (f b') < ε := by
      have h1 : A_t * (b' - a) < ε / 2 := by
        have hba : b' - a < ε / (2 * (A_t + 1)) := by
          have := hdab.trans_le (min_le_left _ _)
          rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)] at this
        have hlt : (A_t + 1) * (b' - a) < (A_t + 1) * (ε / (2 * (A_t + 1))) :=
          mul_lt_mul_of_pos_left hba (by linarith)
        rw [show (A_t + 1) * (ε / (2 * (A_t + 1))) = ε / 2 by field_simp] at hlt
        nlinarith [sub_nonneg.2 hab]
      have h2 : B_N * (N b' - N a) < ε / 2 := by
        have hNaNb : N b' - N a < ε / (2 * (B_N + 1)) := by
          have h := hN_u a ha b' (ha.trans hab) (hdab.trans_le (min_le_right _ _))
          rwa [Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (hN.monotoneOn ha (ha.trans hab) hab))] at h
        have hlt : (B_N + 1) * (N b' - N a) < (B_N + 1) * (ε / (2 * (B_N + 1))) :=
          mul_lt_mul_of_pos_left hNaNb (by linarith)
        rw [show (B_N + 1) * (ε / (2 * (B_N + 1))) = ε / 2 by field_simp] at hlt
        nlinarith [sub_nonneg.2 (hN.monotoneOn ha (ha.trans hab) hab)]
      exact (dist_kineticWeakSolution_le hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd ha hab).trans_lt
        (by dsimp [A_t, B_N] at h1 h2 ⊢; linarith)
    rcases le_total s t with hle | hle
    · exact h_ordered hs hle hst
    · rw [dist_comm]
      exact h_ordered ht hle (by rwa [dist_comm])
  rw [Metric.uniformContinuousOn_iff] at hf_uc ⊢
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := hf_uc (ε / (C_D + 1)) (by positivity)
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  rw [Real.dist_eq]
  have hD := norm_kineticDissipation_sub_le hψ hψ_bd hRstar
    (measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd hs)
    (measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd ht)
  have hf_lt := huc s hs t ht hst
  have hCD_lt : C_D * dist (f s) (f t) ≤ (C_D + 1) * dist (f s) (f t) :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have hmul : (C_D + 1) * dist (f s) (f t) < (C_D + 1) * (ε / (C_D + 1)) :=
    mul_lt_mul_of_pos_left hf_lt (by linarith)
  rw [show (C_D + 1) * (ε / (C_D + 1)) = ε by field_simp] at hmul
  exact hD.trans_lt (hCD_lt.trans_lt hmul)

/-- **Lemma 4 (`\label{lemma: D(f)_regularity}`, dissipation decay)**: when `N_∞ < ∞`,
`kineticDissipation ψ (f t) → 0` as `t → ∞`. -/
theorem tendsto_kineticDissipation_zero_of_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    Tendsto (fun t ↦ kineticDissipation ψ
      ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) :=
  ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
    (integrableOn_kineticDissipation_of_bddAbove hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd hbdd)
    (uniformContinuousOn_kineticDissipation_of_bddAbove hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd
      hbdd)

/-- **Lemma 4 (`\label{lemma: D(f)_regularity}`, weak-\* limit zero dissipation)**: when
`N_∞ < ∞` and `f t ⇀^* f_∞` weakly in `ProbabilityMeasure`, `kineticDissipation ψ f_∞ = 0`. -/
theorem kineticDissipation_limit_eq_zero
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0))
    {f_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hlim : Tendsto (fun t ↦ (f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 f_inf)) :
    kineticDissipation ψ (f_inf : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hsupp_ev : ∀ t : ℝ, ((f (max t 0) : ProbEuc d) : Measure (Euc d))
      (Metric.closedBall 0 Rstar)ᶜ = 0 :=
    fun t ↦ measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd (le_max_right _ _)
  have hwk_ev : Tendsto (fun t : ℝ ↦ (f (max t 0) : ProbEuc d)) atTop (𝓝 f_inf) :=
    hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
  obtain ⟨hμ_fin, hinf_supp_base, hW_lim⟩ :=
    tendsto_wassersteinSpace_of_tendsto_probabilityMeasure_of_support hRstar hsupp_ev hwk_ev
  let F_inf := TauCeti.WassersteinSpace.mk f_inf hμ_fin
  have hF_coe : ((F_inf : ProbEuc d) : Measure (Euc d)) = (f_inf : Measure (Euc d)) :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk f_inf hμ_fin)
  have hD_lim : Tendsto (fun t ↦ kineticDissipation ψ ((f (max t 0) : ProbEuc d) : Measure (Euc d)))
      atTop (𝓝 (kineticDissipation ψ ((F_inf : ProbEuc d) : Measure (Euc d)))) := by
    let C_D := 2 * (Lψ * (2 * Rstar) ^ 2 + ψM * (4 * Rstar))
    have hcd : Tendsto (fun t ↦ C_D * dist (f (max t 0)) F_inf) atTop (𝓝 0) := by
      have h0 := (tendsto_iff_dist_tendsto_zero.1 hW_lim).const_mul C_D
      rwa [mul_zero] at h0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun t ↦ ?_) hcd)
    rw [Real.norm_eq_abs]
    have hinf_supp : ((F_inf : ProbEuc d) : Measure (Euc d))
        (Metric.closedBall (0 : Euc d) Rstar)ᶜ = 0 := hF_coe ▸ hinf_supp_base
    exact norm_kineticDissipation_sub_le hψ hψ_bd hRstar (hsupp_ev t) hinf_supp
  have hD_zero :
      Tendsto (fun t ↦ kineticDissipation ψ ((f (max t 0) : ProbEuc d) : Measure (Euc d)))
        atTop (𝓝 0) :=
    (tendsto_kineticDissipation_zero_of_bddAbove hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd
      hbdd).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [max_eq_left ht])
  exact hF_coe ▸ tendsto_nhds_unique hD_lim hD_zero

end Lemma4DissipationRegularity

section Corollary4TypeIVarianceDecay

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- Pointwise kinetic coercivity `2 * ψ_star * V(μ) ≤ D(μ)` whenever `μ` is supported in
`closedBall 0 R` and `ψ ≥ ψ_star` on `[0, 2 * R]`. -/
theorem two_mul_psi_mul_kineticVariance_le_kineticDissipation
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {R ψ_star : ℝ} (_hR : 0 ≤ R) (hψ_lb : ∀ r ∈ Icc 0 (2 * R), ψ_star ≤ ψ r)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0) :
    2 * ψ_star * kineticVariance μ ≤ kineticDissipation ψ μ := by
  have hfin2 : TauCeti.HasFiniteMoment 2 μ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
      (ae_iff.2 hμ)
  rw [kineticVariance_eq_half_double_integral hfin2, kineticDissipation_def]
  have hmul : 2 * ψ_star * ((2 : ℝ)⁻¹ * ∫ x, ∫ y, ‖x - y‖ ^ 2 ∂μ ∂μ) =
      ∫ x, ∫ y, ψ_star * ‖x - y‖ ^ 2 ∂μ ∂μ := by
    simp only [integral_const_mul]
    ring
  rw [hmul]
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have h_row_int (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      Integrable (fun y ↦ ψ ‖x - y‖ * ‖x - y‖ ^ 2) μ := by
    have hc : Continuous (fun y : Euc d ↦ ψ ‖x - y‖ * ‖x - y‖ ^ 2) :=
      (hψ.continuousOn.comp_continuous (continuous_const.sub continuous_id).norm
        fun _ ↦ norm_nonneg _).mul ((continuous_const.sub continuous_id).norm.pow 2)
    refine (integrable_const (ψM * (2 * R) ^ 2)).mono' hc.aestronglyMeasurable
      ((ae_iff.2 hμ).mono fun y hy ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
      (sq_nonneg _) hψM0
  have h_row_int2 (x : Euc d) (hx : x ∈ Metric.closedBall (0 : Euc d) R) :
      Integrable (fun y ↦ ψ_star * ‖x - y‖ ^ 2) μ := by
    have hc : Continuous (fun y : Euc d ↦ ψ_star * ‖x - y‖ ^ 2) :=
      continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)
    refine (integrable_const (|ψ_star| * (2 * R) ^ 2)).mono' hc.aestronglyMeasurable
      ((ae_iff.2 hμ).mono fun y hy ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x - y‖)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
      (abs_nonneg _)
  have h_outer1 : Integrable (fun x ↦ ∫ y, ψ_star * ‖x - y‖ ^ 2 ∂μ) μ := by
    have hcont : Continuous (fun x : Euc d ↦ ∫ y, ψ_star * ‖x - y‖ ^ 2 ∂μ) := by
      refine continuous_iff_continuousAt.2 fun x₀ ↦
        tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ |ψ_star| * (2 * (R + ‖x₀‖ + 1)) ^ 2)
          (.of_forall fun x ↦ (continuous_const.mul
            ((continuous_const.sub continuous_id).norm.pow 2)).aestronglyMeasurable)
          (eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
            (ae_iff.2 hμ).mono fun y hy ↦ by
              rw [Metric.mem_ball, dist_eq_norm] at hx
              rw [Metric.mem_closedBall, dist_zero_right] at hy
              have hxy : ‖x - y‖ ≤ 2 * (R + ‖x₀‖ + 1) := (norm_sub_le x y).trans
                (by linarith [norm_sub_norm_le x x₀, norm_nonneg x₀])
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x - y‖)]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (abs_nonneg _))
          (integrable_const _) (.of_forall fun y ↦
            (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
              |>.continuousAt).tendsto)
    refine (integrable_const (|ψ_star| * (2 * R) ^ 2)).mono' hcont.aestronglyMeasurable
      ((ae_iff.2 hμ).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans <| (integral_mono_ae (h_row_int2 x hx).abs
      (integrable_const (|ψ_star| * (2 * R) ^ 2)) ((ae_iff.2 hμ).mono fun y hy ↦ ?_)).trans_eq
      (by simp [measureReal_def])
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    dsimp only
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x - y‖)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2) (abs_nonneg _)
  have h_outer2 : Integrable (fun x ↦ ∫ y, ψ ‖x - y‖ * ‖x - y‖ ^ 2 ∂μ) μ := by
    have hcont : Continuous (fun x : Euc d ↦ ∫ y, ψ ‖x - y‖ * ‖x - y‖ ^ 2 ∂μ) := by
      refine continuous_iff_continuousAt.2 fun x₀ ↦
        tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ ψM * (2 * (R + ‖x₀‖ + 1)) ^ 2)
          (.of_forall fun x ↦ ((hψ.continuousOn.comp_continuous
            (continuous_const.sub continuous_id).norm fun _ ↦ norm_nonneg _).mul
            ((continuous_const.sub continuous_id).norm.pow 2)).aestronglyMeasurable)
          (eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
            (ae_iff.2 hμ).mono fun y hy ↦ by
              rw [Metric.mem_ball, dist_eq_norm] at hx
              rw [Metric.mem_closedBall, dist_zero_right] at hy
              have hxy : ‖x - y‖ ≤ 2 * (R + ‖x₀‖ + 1) := (norm_sub_le x y).trans
                (by linarith [norm_sub_norm_le x x₀, norm_nonneg x₀])
              rw [Real.norm_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
              exact mul_le_mul (hψ_bd _ (norm_nonneg _))
                (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (sq_nonneg _) hψM0)
          (integrable_const _) (.of_forall fun y ↦
            (((hψ.continuousOn.comp_continuous (continuous_id.sub continuous_const).norm
              fun _ ↦ norm_nonneg _).mul
              ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt).tendsto)
    refine (integrable_const (ψM * (2 * R) ^ 2)).mono' hcont.aestronglyMeasurable
      ((ae_iff.2 hμ).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans <| (integral_mono_ae (h_row_int x hx).abs
      (integrable_const (ψM * (2 * R) ^ 2)) ((ae_iff.2 hμ).mono fun y hy ↦ ?_)).trans_eq
      (by simp [measureReal_def])
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    dsimp only
    rw [abs_of_nonneg (mul_nonneg (hψ.nonneg _ (norm_nonneg _)) (sq_nonneg _))]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith)) 2)
      (sq_nonneg _) hψM0
  refine integral_mono_ae h_outer1 h_outer2 ((ae_iff.2 hμ).mono fun x hx ↦ ?_)
  refine integral_mono_ae (h_row_int2 x hx) (h_row_int x hx) ((ae_iff.2 hμ).mono fun y hy ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  exact mul_le_mul_of_nonneg_right
    (hψ_lb ‖x - y‖ ⟨norm_nonneg _, (norm_sub_le x y).trans (by linarith)⟩) (sq_nonneg _)

/-- **Corollary 4**: for a positive Type I weight `ψ` and finite
limiting population `N_∞ < ∞`, the macroscopic variance `kineticVariance (f t)` decays to `0` as
`t → ∞` (without requiring `b ∈ L^∞` or `ContinuousOn X`). -/
theorem tendsto_kineticVariance_zero_of_typeI_bddAbove
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsTypeICommWeight ψ Lψ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hbdd : BddAbove (N '' Ici 0)) :
    Tendsto (fun t ↦ kineticVariance ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  obtain ⟨ψ_star, hψ_pos, hψ_lb⟩ := exists_pos_lower_bound_of_typeI hψ hRstar
  have hD_zero := tendsto_kineticDissipation_zero_of_bddAbove hf hN hψ.isLipschitz
    (fun r hr ↦ hψ.le r hr) hX_meas hRin hXB hf₀ hX_bd hbdd
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ kineticVariance_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    (by simpa using hD_zero.div_const (2 * ψ_star))
  exact (le_div_iff₀' (by positivity : 0 < 2 * ψ_star)).2 <|
    two_mul_psi_mul_kineticVariance_le_kineticDissipation hψ.isLipschitz (fun r hr ↦ hψ.le r hr)
      hRstar hψ_lb (measure_compl_closedBall_global hf hN hψ.isLipschitz (fun r hr ↦ hψ.le r hr)
        hX_meas hRin hf₀ hX_bd ht)

end Corollary4TypeIVarianceDecay

end Papers.arxiv_2505_19791
