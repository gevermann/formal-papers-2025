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

public import Papers.arxiv_2505_19791.KineticMoments

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Kinetic Variance Balance and Evolution (Proposition 9)

Fubini integration-by-parts identity, integral balance law for `kineticVariance`, and the
macroscopic variance ODE (Proposition 9, `\eqref{eq: Liapunov_mu}`–`\eqref{eq: Liapunov_mu_Der}`)
for weak solutions of `arXiv:2505.19791`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)

section VarianceEvolution

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T : ℝ}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

/-- Integral balance law for `kineticVariance` on `[0, T)` (for any measurable bounded `X`). -/
theorem kineticVariance_balance
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) :
    N t * kineticVariance ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) -
      N s * kineticVariance ((f s : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      -(∫ r in s..t, N r * kineticDissipation ψ
          ((f r : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) +
        ∫ r in s..t, (b r (N r) * N r) *
          ‖kineticMomentOne ((f r : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))) - X r (N r)‖ ^ 2 := by
  wlog hst : s ≤ t generalizing s t
  · have hsymm := this ht hs (le_of_not_ge hst)
    simp_rw [intervalIntegral.integral_symm s t] at hsymm
    linarith
  have hm1 (r : ℝ) (hr : r ∈ Ico 0 T) :
      kineticVariance ((f r : ProbEuc d) : Measure (Euc d)) =
        kineticMomentTwo ((f r : ProbEuc d) : Measure (Euc d)) -
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d))‖ ^ 2 :=
    kineticVariance_eq_momentTwo_sub_norm_sq (hasFiniteMoment_of_isKineticConsensusWeakSolution 2
      hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd hr)
  let M₁ (r : ℝ) : Euc d := kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d))
  let u (r : ℝ) : Euc d := N r • M₁ r
  let H (r : ℝ) : Euc d := (b r (N r) * N r) • X r (N r)
  have hH_int : IntegrableOn H (Ioc s t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
      (intervalIntegrable_rate_smul_X hN hX_meas hX_bd hs ht)
  have hu_eq (r : ℝ) (hr : r ∈ Icc s t) : u r - u s = ∫ σ in s..r, H σ :=
    kineticMomentOne_balance hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd hs
      ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
  have hnorm_sq (r : ℝ) (hr : r ∈ Icc s t) :
      ‖u r‖ ^ 2 - ‖u s‖ ^ 2 = ∫ σ in s..r, 2 * @inner ℝ _ _ (u σ) (H σ) := by
    rw [intervalIntegral.integral_const_mul]
    exact norm_sq_sub_eq_two_mul_integral_inner hr.1
      (hH_int.mono_set (Ioc_subset_Ioc_right hr.2))
      fun τ hτ ↦ hu_eq τ ⟨hτ.1, hτ.2.trans hr.2⟩
  have hu_cont : ContinuousOn u (Icc s t) := by
    let H_ind : ℝ → Euc d := (Ioc s t).indicator H
    have hH_ind : Integrable H_ind volume := (integrable_indicator_iff measurableSet_Ioc).2 hH_int
    let u_ext (r : ℝ) : Euc d := u s + ∫ σ in (s : ℝ)..r, H_ind σ
    have hu_ext_c : Continuous u_ext :=
      continuous_const.add
        (intervalIntegral.continuous_primitive (fun _ _ ↦ hH_ind.intervalIntegrable) s)
    refine hu_ext_c.continuousOn.congr fun r hr ↦ ?_
    have heq : ∫ σ in (s : ℝ)..r, H_ind σ = ∫ σ in (s : ℝ)..r, H σ := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
      exact Set.indicator_of_mem (⟨hσ.1, hσ.2.trans hr.2⟩ : σ ∈ Ioc s t) _
    dsimp only [u_ext]; rw [heq, ← hu_eq r hr, add_sub_cancel]
  have hg_int : IntegrableOn (fun σ ↦ 2 * @inner ℝ _ _ (u σ) (H σ)) (Ioc s t) := by
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    refine (hH_int.norm.const_mul (2 * Mu)).mono' ?_ ?_
    · exact ((continuous_const.mul
        (continuous_inner (𝕜 := ℝ) (E := Euc d))).comp_aestronglyMeasurable
        (((hu_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).prodMk
          hH_int.aestronglyMeasurable))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hMu r (Ioc_subset_Icc_self hr)) (norm_nonneg _))) zero_le_two
  have hw_cont : ContinuousOn (fun r ↦ (N r)⁻¹) (Icc s t) :=
    (hN.continuousOn.mono fun _ (h : _ ∈ Icc s t) ↦ hs.1.trans h.1).inv₀
      fun r hr ↦ (hN.pos (hs.1.trans hr.1)).ne'
  have hw_deriv : ∀ r ∈ Icc s t,
      HasDerivWithinAt (fun τ ↦ (N τ)⁻¹) (-(b r (N r) * N r) / N r ^ 2) (Icc s t) r :=
    fun r hr ↦ ((hN.hasDerivWithinAt r (hs.1.trans hr.1)).mono
      fun _ (h : _ ∈ Icc s t) ↦ hs.1.trans h.1).inv (hN.pos (hs.1.trans hr.1)).ne'
  have hw'_cont : ContinuousOn (fun r ↦ -(b r (N r) * N r) / N r ^ 2) (Icc s t) :=
    ((hN.continuousOn_rate.mul hN.continuousOn).neg.mono
      fun _ (h : _ ∈ Icc s t) ↦ hs.1.trans h.1).div
      ((hN.continuousOn.mono fun _ (h : _ ∈ Icc s t) ↦ hs.1.trans h.1).pow 2)
      fun r hr ↦ pow_ne_zero 2 (hN.pos (hs.1.trans hr.1)).ne'
  have hibp := intervalIntegral_mul_add_deriv_eq_sub hst hw_cont hw_deriv hw'_cont hg_int hnorm_sq
  have hm2 := kineticMomentTwo_balance hf hN hψ hψ_bd hX_meas hRin hXB hf₀ hX_bd hs ht
  have hlhs_w (r : ℝ) (hr : r ∈ Icc s t) : (N r)⁻¹ * ‖u r‖ ^ 2 = N r * ‖M₁ r‖ ^ 2 := by
    have hNr := (hN.pos (hs.1.trans hr.1)).ne'
    have hNr0 := (hN.pos (hs.1.trans hr.1)).le
    rw [show u r = N r • M₁ r from rfl, norm_smul, Real.norm_of_nonneg hNr0, mul_pow]
    field_simp [hNr]
  have hrhs_congr :
      ∫ r in s..t, ((-(b r (N r) * N r) / N r ^ 2) * ‖u r‖ ^ 2 +
          (N r)⁻¹ * (2 * @inner ℝ _ _ (u r) (H r))) =
        ∫ r in s..t, (-((b r (N r) * N r) * ‖M₁ r‖ ^ 2) +
          2 * @inner ℝ _ _ (M₁ r) ((b r (N r) * N r) • X r (N r))) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst] at hr
    have hNr := (hN.pos (hs.1.trans hr.1)).ne'
    have hNr0 := (hN.pos (hs.1.trans hr.1)).le
    rw [show u r = N r • M₁ r from rfl, norm_smul, Real.norm_of_nonneg hNr0, mul_pow,
      inner_smul_left, starRingEnd_apply, star_trivial]
    dsimp only [H]
    field_simp [hNr]
  have hm1_sq_int : IntervalIntegrable (fun r ↦ (b r (N r) * N r) * ‖M₁ r‖ ^ 2) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hN_int : IntegrableOn (fun r ↦ b r (N r) * N r) (Ioc s t) :=
      ((hN.continuousOn_rate.mul hN.continuousOn).mono
        (fun _ (h : _ ∈ Icc s t) ↦ hs.1.trans h.1 : Icc s t ⊆ Ici 0)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hM1_cont : ContinuousOn M₁ (Icc s t) := by
      have hN_inv : ContinuousOn (fun r ↦ (N r)⁻¹) (Icc s t) := hw_cont
      refine (hN_inv.smul hu_cont).congr fun r hr ↦ ?_
      change M₁ r = (N r)⁻¹ • (N r • M₁ r)
      rw [inv_smul_smul₀ (hN.pos (hs.1.trans hr.1)).ne']
    obtain ⟨MM, hMM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM1_cont.norm.pow 2)
    exact hN_int.mul_bdd ((hM1_cont.norm.pow 2).mono Ioc_subset_Icc_self
      |>.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMM r (Ioc_subset_Icc_self hr))
  have hinner_int : IntervalIntegrable
      (fun r ↦ 2 * @inner ℝ _ _ (M₁ r) ((b r (N r) * N r) • X r (N r))) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have heq : (fun r ↦ 2 * @inner ℝ _ _ (M₁ r) ((b r (N r) * N r) • X r (N r))) =
        fun r ↦ (N r)⁻¹ * (2 * @inner ℝ _ _ (u r) (H r)) := by
      ext r
      by_cases hNr : N r = 0
      · simp [u, H, hNr]
      · dsimp only [u, H]
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
        field_simp [hNr]
    rw [heq]
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    exact hg_int.bdd_mul
      ((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMw r (Ioc_subset_Icc_self hr))
  have hX2_int := intervalIntegrable_rate_mul_norm_X_sq hN hX_meas hX_bd hs ht
  have hsum_int : IntervalIntegrable (fun r ↦ -((b r (N r) * N r) * ‖M₁ r‖ ^ 2) +
      2 * @inner ℝ _ _ (M₁ r) ((b r (N r) * N r) • X r (N r))) volume s t :=
    hm1_sq_int.neg.add hinner_int
  have hdiff_eq :
      (∫ r in s..t, (b r (N r) * N r) * ‖M₁ r - X r (N r)‖ ^ 2) =
        (∫ r in s..t, (b r (N r) * N r) * ‖X r (N r)‖ ^ 2) -
          ∫ r in s..t, (-((b r (N r) * N r) * ‖M₁ r‖ ^ 2) +
            2 * @inner ℝ _ _ (M₁ r) ((b r (N r) * N r) • X r (N r))) := by
    rw [← intervalIntegral.integral_sub hX2_int hsum_int]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [norm_sub_sq_real, inner_smul_right]
    ring
  rw [hlhs_w t (right_mem_Icc.2 hst), hlhs_w s (left_mem_Icc.2 hst), hrhs_congr] at hibp
  rw [hm1 t ht, hm1 s hs]
  linarith [hm2, hibp, hdiff_eq]

/-- **Proposition 9 (`\eqref{eq: Liapunov_mu_Der}`)**: macroscopic variance ODE on `[0, T)`. -/
theorem hasDerivWithinAt_kineticVariance
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t)))
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ico 0 T)) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ∈ Ico 0 T, ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt
      (fun τ ↦ kineticVariance ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (-b t (N t) * kineticVariance ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) +
        b t (N t) * ‖kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) - X t (N t)‖ ^ 2 -
        kineticDissipation ψ ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) (Ico 0 T) t := by
  have hd2 := hasDerivWithinAt_kineticMomentTwo hf hN hψ hψ_bd hX_meas hX hRin hXB hf₀ hX_bd ht
  have hd1 := hasDerivWithinAt_kineticMomentOne hf hN hψ hψ_bd hX_meas hX hRin hXB hf₀ hX_bd ht
  have hV_eq (τ : ℝ) (hτ : τ ∈ Ico 0 T) :
      kineticVariance ((f τ : ProbEuc d) : Measure (Euc d)) =
        kineticMomentTwo ((f τ : ProbEuc d) : Measure (Euc d)) -
          ‖kineticMomentOne ((f τ : ProbEuc d) : Measure (Euc d))‖ ^ 2 :=
    kineticVariance_eq_momentTwo_sub_norm_sq (hasFiniteMoment_of_isKineticConsensusWeakSolution 2
      hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd hτ)
  refine ((hd2.sub hd1.norm_sq).congr hV_eq (hV_eq t ht)).congr_deriv ?_
  rw [hV_eq t ht, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

/-- Global `[0, ∞)` macroscopic variance ODE within `Ici 0`. -/
theorem hasDerivWithinAt_kineticVariance_Ici
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    (hX : ContinuousOn (fun τ ↦ X τ (N τ)) (Ici 0)) {Rin XB : ℝ} (hRin : 0 ≤ Rin)
    (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun τ ↦ kineticVariance ((f τ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))))
      (-b t (N t) * kineticVariance ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) +
        b t (N t) * ‖kineticMomentOne ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) - X t (N t)‖ ^ 2 -
        kineticDissipation ψ ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) (Ici 0) t := by
  have hd := hasDerivWithinAt_kineticVariance (hf (t + 1) (by linarith)) hN hψ hψ_bd hX_meas
    (hX.mono Ico_subset_Ici_self) hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨ht, by linarith⟩
  exact hd.mono_of_mem_nhdsWithin <| mem_of_superset
    (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
    fun _ hq ↦ ⟨hq.1, hq.2⟩

end VarianceEvolution

end Papers.arxiv_2505_19791
