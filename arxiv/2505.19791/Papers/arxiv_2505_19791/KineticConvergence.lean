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

public import Papers.arxiv_2505_19791.KineticConvergenceFinite

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2505_19791.KineticWellPosedness

/-!
# Long-Time Infinite-Growth Kinetic Convergence and Witnesses (Theorem 5(ii))

Formalizes both infinite-population convergence regimes of Theorem 5 from Section 6.3 of
`arXiv:2505.19791`, together with active
non-Dirac `d = 2` witnesses for the finite Type II and infinite regimes:

* `convergence_kinetic_infinite_hasC1`: infinite-growth `(C1)` convergence to moving Dirac
  `δ_{X(t, N_t)}` in `W₁` and against every bounded continuous test function.
* `convergence_kinetic_typeI_infinite_tendsto_zero`: infinite-growth Type I convergence without
  `(C1)` when `b(t, N_t) → 0`, concentrating around `M(t) = (N t)⁻¹ ∫₀ᵗ \dot{N}_s X(s, N_s) ds`.
* `witness_convergence_kinetic_typeII_finite`, `witness_convergence_kinetic_infinite`: active
  non-Dirac `d = 2` witnesses with positive initial variance (`V(f₀) = 1`).

## Source correspondence

* Section 6.3 (`\label{thm: Convergence_kin}`, infinite-population regimes `N_∞ = ∞`).

## Formalization Notes

None in Theorem 5 (see `KineticConcentration.lean` for Lemma 5).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)
private abbrev W1Euc (d : ℕ) := TauCeti.WassersteinSpace 1 (Euc d)

section Theorem5Infinite

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private noncomputable def pt1 (a : ℝ) : Euc 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

private lemma norm_pt1 (a : ℝ) : ‖pt1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [pt1, Real.sqrt_sq_eq_abs]

private lemma pt1_eq_smul (a : ℝ) : pt1 a = a • pt1 1 := by
  ext i; fin_cases i; simp [pt1]

private lemma continuousOn_kineticMomentOne (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun r ↦ kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d))) (Ici 0) := by
  intro r₀ hr₀
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun r ↦ norm_kineticMomentOne_sub_le_dist (f r) (f r₀))
    (tendsto_iff_dist_tendsto_zero.1 (hf r₀ hr₀)))

private lemma norm_kineticMomentOne_le_of_support {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    {R : ℝ} (hfin1 : TauCeti.HasFiniteMoment 1 μ)
    (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0) :
    ‖kineticMomentOne μ‖ ≤ R := by
  rw [kineticMomentOne_def]
  exact (norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae (hfin1.memLp_id.integrable le_rfl).norm (integrable_const R)
      ((ae_iff.2 hsupp).mono fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans_eq
      (by simp [measureReal_def])

private lemma bounded_of_continuousOn_tendsto_zero_local {u : ℝ → ℝ}
    (hu_c : ContinuousOn u (Ici 0)) (hu_lim : Tendsto u atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |u t| ≤ M := by
  obtain ⟨T₁, hT₁⟩ :=
    (hu_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_c.mono Icc_subset_Ici_self : ContinuousOn u (Icc 0 (max T₁ 0)))
  exact ⟨max K₀ 1, fun t ht ↦ (le_total t (max T₁ 0)).elim
    (fun h ↦ (hK₀ t ⟨ht, h⟩).trans (le_max_left _ _)) fun h ↦
      (by simpa [dist_zero_right] using hT₁ t ((le_max_left T₁ 0).trans h) : ‖u t‖ < 1
        ).le.trans (le_max_right _ _)⟩

/-- **Theorem 5(ii), `(C1)` case**: when `N_∞ = ∞` and `(C1)`
holds for a general bounded Lipschitz weight `ψ`, `kineticVariance (f t) → 0`,
`dist (f t) (diracWassersteinSpace 1 (X t (N t))) → 0`, and `∫ φ d(f t) - φ(X t (N t)) → 0` for
every bounded continuous test function `φ`. -/
theorem convergence_kinetic_infinite_hasC1
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hN_inf : Tendsto N atTop atTop)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) (hC1 : HasC1Asymptotic N X) :
    Tendsto (fun t ↦ kineticVariance
        ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (X t (N t))))
        atTop (𝓝 0) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        Tendsto (fun t ↦ ∫ x, φ x ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) - φ (X t (N t))) atTop (𝓝 0) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hsupp (t : ℝ) (ht : 0 ≤ t) :
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ = 0 :=
    measure_compl_closedBall_global hf hN hψ hψ_bd hX_meas hRin hf₀ hX_bd ht
  have hf_c : ContinuousOn f (Ici 0) := continuousOn_of_isKineticConsensusWeakSolution_global hf
  have hM1_c := continuousOn_kineticMomentOne hf_c
  have hM_bd (r : ℝ) (hr : 0 ≤ r) :
      ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ≤ 2 * Rstar := by
    have hm1 := norm_kineticMomentOne_le_of_support (f r).hasFiniteMoment (hsupp r hr)
    exact (norm_sub_le _ _).trans ((add_le_add hm1
      ((hX_bd r hr).trans (le_max_right Rin XB))).trans_eq (by ring))
  let g (r : ℝ) : Euc 1 :=
    pt1 (‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2)
  have hg_norm (r : ℝ) :
      ‖g r‖ = ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2 := by
    rw [norm_pt1, abs_of_nonneg (sq_nonneg _)]
  have hg_loc : LocallyIntegrableOn g (Ici 0) := by
    intro x _
    refine ⟨(Ici 0) ∩ Ioo (x - 1) (x + 1), inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith)
        (by linarith)), ?_⟩
    have hsub : (Ici 0) ∩ Ioo (x - 1) (x + 1) ⊆ Icc 0 (max (x + 1) 0) := fun y hy ↦
      ⟨hy.1, hy.2.2.le.trans (le_max_left _ _)⟩
    have h_meas : AEStronglyMeasurable g (volume.restrict ((Ici 0) ∩ Ioo (x - 1) (x + 1))) := by
      have hm1 : AEStronglyMeasurable
          (fun r ↦ kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)))
          (volume.restrict ((Ici 0) ∩ Ioo (x - 1) (x + 1))) :=
        (hM1_c.mono (hsub.trans Icc_subset_Ici_self)).aestronglyMeasurable
          (measurableSet_Ici.inter measurableSet_Ioo)
      have hsq : AEStronglyMeasurable
          (fun r ↦ ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2)
          (volume.restrict ((Ici 0) ∩ Ioo (x - 1) (x + 1))) :=
        ((hm1.sub hX_meas.aestronglyMeasurable).norm).pow 2
      have h_eq : g = fun r ↦
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2 • pt1 1 :=
        funext fun r ↦ pt1_eq_smul _
      rw [h_eq]
      exact hsq.smul aestronglyMeasurable_const
    refine (integrableOn_const (C := (2 * Rstar) ^ 2) (hs := ((measure_Ioo_lt_top (a := x - 1)
      (b := x + 1)).trans_le' (measure_mono inter_subset_right)).ne)).mono' h_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici.inter measurableSet_Ioo)] with r hr
    rw [hg_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM_bd r hr.1) 2
  have hg_bd : ∀ t ≥ (0 : ℝ), ‖g t‖ ≤ (2 * Rstar) ^ 2 := fun t ht ↦ by
    rw [hg_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM_bd t ht) 2
  have hM1_sub_lim := (hasC1Asymptotic_iff_tendsto_kineticMomentOne_sub hf hN hN_inf hψ hψ_bd
    hX_meas hRin hXB hf₀ hX_bd).1 hC1
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa only [hg_norm, norm_zero, zero_pow two_ne_zero] using (hM1_sub_lim.norm.pow 2)
  have havg_lim := tendsto_inv_smul_integral_deriv_smul_zero hN hN_inf hg_loc hg_bd hg_lim
  have havg_real_lim : Tendsto (fun t ↦ (N t)⁻¹ * ∫ r in (0 : ℝ)..t,
      (b r (N r) * N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
        X r (N r)‖ ^ 2) atTop (𝓝 0) := by
    have havg_norm := havg_lim.norm
    rw [norm_zero] at havg_norm
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| havg_norm.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h_ae : ∀ᵐ r ∂volume, r ∈ uIoc 0 t →
        deriv N r • g r = ((b r (N r) * N r) * ‖kineticMomentOne
          ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2) • pt1 1 := by
      rw [uIoc_of_le ht]
      filter_upwards [volume.ae_ne 0] with r hr_ne hr
      rw [(hN.hasDerivAt (lt_of_le_of_ne hr.1.le hr_ne.symm)).deriv]
      dsimp only [g]
      rw [pt1_eq_smul, smul_smul]
    have h_int_eq : ∫ r in (0 : ℝ)..t, deriv N r • g r =
        (∫ r in (0 : ℝ)..t, (b r (N r) * N r) *
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2) • pt1 1 := by
      rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_smul_const]
    have h_nn : 0 ≤ ∫ r in (0 : ℝ)..t, (b r (N r) * N r) *
        ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht fun r hr ↦
        mul_nonneg (mul_nonneg (hN.rate_nonneg hr.1) (hN.pos hr.1).le) (sq_nonneg _)
    rw [h_int_eq, smul_smul, norm_smul, norm_pt1, abs_of_nonneg (one_pos.le : (0 : ℝ) ≤ 1),
      mul_one, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (hN.pos ht).le) h_nn)]
  have h0_lim : Tendsto (fun t ↦ (N 0 / N t) *
      kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d))) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x := N 0)).div_atTop hN_inf).mul_const _
  have hV : Tendsto (fun t ↦ kineticVariance ((f t : ProbEuc d) : Measure (Euc d)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ kineticVariance_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      (by simpa only [add_zero] using h0_lim.add havg_real_lim)
    have hbal := kineticVariance_balance (hf (t + 1) (by linarith)) hN hψ hψ_bd hX_meas
      hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1) ⟨le_rfl, by linarith⟩ ⟨ht, by linarith⟩
    have hD_nn : 0 ≤ ∫ r in (0 : ℝ)..t, N r * kineticDissipation ψ
        ((f r : ProbEuc d) : Measure (Euc d)) :=
      intervalIntegral.integral_nonneg ht fun r hr ↦
        mul_nonneg (hN.pos hr.1).le (kineticDissipation_nonneg hψ.nonneg _)
    have h_mul := mul_le_mul_of_nonneg_left (show N t * kineticVariance
        ((f t : ProbEuc d) : Measure (Euc d)) ≤
        N 0 * kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d)) +
        ∫ r in (0 : ℝ)..t, (b r (N r) * N r) *
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2 by linarith)
      (inv_nonneg.2 (hN.pos ht).le)
    rw [← mul_assoc, inv_mul_cancel₀ (hN.pos ht).ne', one_mul] at h_mul
    exact h_mul.trans_eq (by ring)
  have h_dist : Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (X t (N t))))
      atTop (𝓝 0) := by
    have h_rad : Tendsto (fun t ↦ Real.sqrt
        (kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) +
          ‖kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d)) - X t (N t)‖ ^ 2))
        atTop (𝓝 0) := by
      have h_in : Tendsto (fun t ↦ kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) +
          ‖kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d)) - X t (N t)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using hV.add ((hM1_sub_lim.norm).pow 2)
      simpa using h_in.sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) h_rad
    have hfin2 : TauCeti.HasFiniteMoment 2 ((f t : ProbEuc d) : Measure (Euc d)) :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
        (ae_iff.2 (hsupp t ht))
    exact dist_diracWassersteinSpace_le_sqrt_kineticVariance (f t) hfin2 (X t (N t))
  exact ⟨hV, h_dist, fun φ ↦ tendsto_integral_sub_eval_zero_of_tendsto_dist_dirac hRstar
    hsupp (fun t ht ↦ (hX_bd t ht).trans (le_max_right Rin XB)) h_dist φ⟩

/-- **Theorem 5(ii), Type I (`b(t, N_t) → 0`)**: when
`N_∞ = ∞`, `ψ` is a positive Type I communication weight, and `b(t, N_t) → 0` (without requiring
`(C1)`), `kineticVariance (f t) → 0` and `f t` concentrates around
`M(t) = (N t)⁻¹ • ∫₀ᵗ \dot{N}_s X(s, N_s) ds` in `W₁` and against every bounded continuous `φ`. -/
theorem convergence_kinetic_typeI_infinite_tendsto_zero
    (hf : ∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f)
    (hN : HasPopulationGrowth b N) (hN_inf : Tendsto N atTop atTop)
    (hψ : IsTypeICommWeight ψ Lψ ψM) (hX_meas : Measurable (fun t ↦ X t (N t)))
    {Rin XB : ℝ} (hRin : 0 ≤ Rin) (hXB : 0 ≤ XB)
    (hf₀ : ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rin)ᶜ = 0)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hb_lim : Tendsto (fun t ↦ b t (N t)) atTop (𝓝 0)) :
    let M (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s)
    Tendsto (fun t ↦ kineticVariance
        ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (M t))) atTop (𝓝 0) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        Tendsto (fun t ↦ ∫ x, φ x ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) - φ (M t)) atTop (𝓝 0) := by
  let Rstar := max Rin XB
  have hRstar : 0 ≤ Rstar := hRin.trans (le_max_left _ _)
  have hsupp (t : ℝ) (ht : 0 ≤ t) :
      ((f t : ProbEuc d) : Measure (Euc d)) (Metric.closedBall (0 : Euc d) Rstar)ᶜ = 0 :=
    measure_compl_closedBall_global hf hN hψ.isLipschitz (fun r hr ↦ hψ.le r hr) hX_meas
      hRin hf₀ hX_bd ht
  have hf_c : ContinuousOn f (Ici 0) := continuousOn_of_isKineticConsensusWeakSolution_global hf
  have hM1_c := continuousOn_kineticMomentOne hf_c
  have hM_bd (r : ℝ) (hr : 0 ≤ r) :
      ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ≤ 2 * Rstar := by
    have hm1 := norm_kineticMomentOne_le_of_support (f r).hasFiniteMoment (hsupp r hr)
    exact (norm_sub_le _ _).trans ((add_le_add hm1
      ((hX_bd r hr).trans (le_max_right Rin XB))).trans_eq (by ring))
  obtain ⟨ψ_star, hψ_pos, hψ_lb⟩ := exists_pos_lower_bound_of_typeI hψ hRstar
  have hD_c : ContinuousOn (fun t ↦ kineticDissipation ψ ((f t : ProbEuc d) : Measure (Euc d)))
      (Ici 0) :=
    continuousOn_kineticDissipation hψ.isLipschitz (fun r hr ↦ hψ.le r hr) hRstar hf_c hsupp
  obtain ⟨Mb, hMb⟩ := bounded_of_continuousOn_tendsto_zero_local hN.continuousOn_rate hb_lim
  let gvec (r : ℝ) : Euc 1 :=
    pt1 (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2)
  have hgvec_norm (r : ℝ) (hr : 0 ≤ r) :
      ‖gvec r‖ = b r (N r) *
        ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2 := by
    rw [norm_pt1, abs_of_nonneg (mul_nonneg (hN.rate_nonneg hr) (sq_nonneg _))]
  have hgvec_loc : LocallyIntegrableOn gvec (Ici 0) := by
    intro x _
    refine ⟨(Ici 0) ∩ Ioo (x - 1) (x + 1), inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith)
        (by linarith)), ?_⟩
    have hsub : (Ici 0) ∩ Ioo (x - 1) (x + 1) ⊆ Icc 0 (max (x + 1) 0) := fun y hy ↦
      ⟨hy.1, hy.2.2.le.trans (le_max_left _ _)⟩
    have hsub_ci : Icc 0 (max (x + 1) 0) ⊆ Ici 0 := fun _ hy ↦ hy.1
    obtain ⟨Mb_loc, hMb_loc⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hN.continuousOn_rate.mono hsub_ci)
    have hm1 : AEStronglyMeasurable
        (fun r ↦ kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)))
        (volume.restrict ((Ici 0) ∩ Ioo (x - 1) (x + 1))) :=
      (hM1_c.mono (hsub.trans hsub_ci)).aestronglyMeasurable
        (measurableSet_Ici.inter measurableSet_Ioo)
    have hb_am : AEStronglyMeasurable (fun r ↦ b r (N r))
        (volume.restrict ((Ici 0) ∩ Ioo (x - 1) (x + 1))) :=
      (hN.continuousOn_rate.mono (hsub.trans hsub_ci)).aestronglyMeasurable
        (measurableSet_Ici.inter measurableSet_Ioo)
    have h_meas : AEStronglyMeasurable gvec (volume.restrict ((Ici 0) ∩ Ioo (x - 1) (x + 1))) := by
      have h_eq : gvec = fun r ↦ (b r (N r) *
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2) • pt1 1 :=
        funext fun r ↦ pt1_eq_smul _
      rw [h_eq]
      exact (hb_am.mul (((hm1.sub hX_meas.aestronglyMeasurable).norm).pow 2)).smul
        aestronglyMeasurable_const
    refine (integrableOn_const (C := Mb_loc * (2 * Rstar) ^ 2) (hs := ((measure_Ioo_lt_top
      (a := x - 1) (b := x + 1)).trans_le' (measure_mono inter_subset_right)).ne)).mono' h_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici.inter measurableSet_Ioo)] with r hr
    rw [hgvec_norm r hr.1]
    have hbr : b r (N r) ≤ Mb_loc := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hN.rate_nonneg hr.1)] using hMb_loc r (hsub hr)
    exact mul_le_mul hbr (pow_le_pow_left₀ (norm_nonneg _) (hM_bd r hr.1) 2) (sq_nonneg _)
      ((norm_nonneg _).trans (hMb_loc 0 ⟨le_rfl, le_max_right _ _⟩))
  have hgvec_bd : ∀ t ≥ (0 : ℝ), ‖gvec t‖ ≤ Mb * (2 * Rstar) ^ 2 := fun t ht ↦ by
    rw [hgvec_norm t ht]
    have hbt : b t (N t) ≤ Mb := by
      simpa [abs_of_nonneg (hN.rate_nonneg ht)] using hMb t ht
    exact mul_le_mul hbt (pow_le_pow_left₀ (norm_nonneg _) (hM_bd t ht) 2) (sq_nonneg _)
      ((abs_nonneg _).trans (hMb 0 le_rfl))
  have hgvec_lim : Tendsto gvec atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
      (by simpa using hb_lim.mul_const ((2 * Rstar) ^ 2))
    rw [hgvec_norm r hr]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM_bd r hr) 2)
      (hN.rate_nonneg hr)
  have hexp_lim := tendsto_integral_exp_neg_mul_zero (mul_pos two_pos hψ_pos) hgvec_loc
    hgvec_bd hgvec_lim
  have hconv_real : Tendsto (fun t ↦ ∫ r in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - r)) *
      (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2))
      atTop (𝓝 0) := by
    have hexp_norm := hexp_lim.norm
    rw [norm_zero] at hexp_norm
    refine tendsto_zero_iff_norm_tendsto_zero.2 <| hexp_norm.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h_eq : ∫ r in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - r)) • gvec r =
        (∫ r in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - r)) *
          (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
            X r (N r)‖ ^ 2)) • pt1 1 := by
      rw [← intervalIntegral.integral_smul_const]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [gvec]
      rw [pt1_eq_smul, smul_smul]
    have h_nn : 0 ≤ ∫ r in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - r)) *
        (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
          X r (N r)‖ ^ 2) :=
      intervalIntegral.integral_nonneg ht fun r hr ↦
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hN.rate_nonneg hr.1) (sq_nonneg _))
    rw [h_eq, norm_smul, norm_pt1, abs_of_nonneg (one_pos.le : (0 : ℝ) ≤ 1), mul_one,
      Real.norm_of_nonneg h_nn]
  have hV_exp_lim : Tendsto (fun t ↦ Real.exp (-2 * ψ_star * t) *
      kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d))) atTop (𝓝 0) := by
    have h_ex : Tendsto (fun t ↦ Real.exp (-2 * ψ_star * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul, mul_assoc] using Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (mul_pos two_pos hψ_pos)))
    exact by simpa only [zero_mul] using h_ex.mul_const _
  have hV_bound (t : ℝ) (ht : 0 ≤ t) :
      kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) ≤
        Real.exp (-2 * ψ_star * t) * kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d)) +
          ∫ r in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - r)) *
            (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
              X r (N r)‖ ^ 2) := by
    let w (r : ℝ) : ℝ := Real.exp (2 * ψ_star * r)
    let w' (r : ℝ) : ℝ := 2 * ψ_star * Real.exp (2 * ψ_star * r)
    let A (r : ℝ) : ℝ := N r * kineticVariance ((f r : ProbEuc d) : Measure (Euc d))
    let g (r : ℝ) : ℝ :=
      -N r * kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d)) +
        (b r (N r) * N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
          X r (N r)‖ ^ 2
    have hw_c : ContinuousOn w (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hw_d : ∀ r ∈ Icc 0 t, HasDerivWithinAt w (w' r) (Icc 0 t) r := fun r _ ↦
      (((hasDerivAt_id r).const_mul (2 * ψ_star)).exp.congr_deriv (by
        change Real.exp (2 * ψ_star * r) * (2 * ψ_star * 1) = w' r
        dsimp [w']; ring)).hasDerivWithinAt
    have hw'_c : ContinuousOn w' (Icc 0 t) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hND_int : IntegrableOn (fun r ↦ -N r * kineticDissipation ψ
        ((f r : ProbEuc d) : Measure (Euc d))) (Ioc 0 t) volume :=
      (((hN.continuousOn.neg.mono Icc_subset_Ici_self).mul
        (hD_c.mono Icc_subset_Ici_self)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hbN_int : IntegrableOn (fun r ↦ (b r (N r) * N r) *
        ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2)
        (Ioc 0 t) volume := by
      have hbN_on : IntegrableOn (fun r ↦ b r (N r) * N r) (Ioc 0 t) volume :=
        (((hN.continuousOn_rate.mul hN.continuousOn).mono
          Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      refine (hbN_on.const_mul ((2 * Rstar) ^ 2)).mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable
            (fun r ↦ kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)))
            (volume.restrict (Ioc 0 t)) :=
          (hM1_c.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioc
        have hbN_am : AEStronglyMeasurable (fun r ↦ b r (N r) * N r) (volume.restrict (Ioc 0 t)) :=
          ((hN.continuousOn_rate.mul hN.continuousOn).mono
            (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
        exact hbN_am.mul (((hm1.sub hX_meas.aestronglyMeasurable).norm).pow 2)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hbN0 : 0 ≤ b r (N r) * N r := mul_nonneg (hN.rate_nonneg hr.1.le) (hN.pos hr.1.le).le
        rw [Real.norm_of_nonneg (mul_nonneg hbN0 (sq_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (hM_bd r hr.1.le) 2) hbN0
    have hg_int : IntegrableOn g (Ioc 0 t) volume := hND_int.add hbN_int
    have hA_eq (τ : ℝ) (hτ : τ ∈ Icc 0 t) : A τ - A 0 = ∫ r in (0 : ℝ)..τ, g r := by
      have hbal := kineticVariance_balance (hf (t + 1) (by linarith)) hN hψ.isLipschitz
        (fun r hr ↦ hψ.le r hr) hX_meas hRin hXB hf₀ (fun r hr ↦ hX_bd r hr.1)
        ⟨le_rfl, by linarith⟩ ⟨hτ.1, by linarith [hτ.2]⟩
      have hi1 : IntervalIntegrable (fun r ↦ -(N r * kineticDissipation ψ
          ((f r : ProbEuc d) : Measure (Euc d)))) volume 0 τ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1).2
          ((hND_int.mono_set (Ioc_subset_Ioc_right hτ.2)).congr_fun
            (fun r _ ↦ by ring) measurableSet_Ioc)
      have hi2 : IntervalIntegrable (fun r ↦ (b r (N r) * N r) *
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2)
          volume 0 τ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1).2
          (hbN_int.mono_set (Ioc_subset_Ioc_right hτ.2))
      rw [hbal, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [g]; ring
    have hibp := intervalIntegral_mul_add_deriv_eq_sub ht hw_c hw_d hw'_c hg_int hA_eq
    have hA_c : ContinuousOn A (Icc 0 t) := by
      let g_ind : ℝ → ℝ := (Ioc 0 t).indicator g
      have hg_ind : Integrable g_ind volume :=
        (integrable_indicator_iff measurableSet_Ioc).2 hg_int
      let A_ext (τ : ℝ) : ℝ := A 0 + ∫ r in (0 : ℝ)..τ, g_ind r
      have hA_ext : Continuous A_ext :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (fun _ _ ↦ hg_ind.intervalIntegrable) 0)
      refine hA_ext.continuousOn.congr fun τ hτ ↦ ?_
      have heq : ∫ r in (0 : ℝ)..τ, g_ind r = ∫ r in (0 : ℝ)..τ, g r := by
        rw [intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_of_le hτ.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
          Set.indicator_of_mem (⟨hr.1, hr.2.trans hτ.2⟩ : r ∈ Ioc 0 t) _
      dsimp only [A_ext]; rw [heq, ← hA_eq τ hτ]; ring
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
    have hw_bd_on : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), ‖w r‖ ≤ Mw :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMw r (Ioc_subset_Icc_self hr)
    have h_lhs_int : IntervalIntegrable (fun r ↦ w' r * A r + w r * g r) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact (((hw'_c.mul hA_c).integrableOn_Icc).mono_set Ioc_subset_Icc_self).add
        (hg_int.bdd_mul ((hw_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          hw_bd_on)
    let rhs (r : ℝ) : ℝ :=
      w r * ((b r (N r) * N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
        X r (N r)‖ ^ 2)
    have h_rhs_int : IntervalIntegrable rhs volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
        (hbN_int.bdd_mul ((hw_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
          hw_bd_on)
    have hibp_le : w t * A t - w 0 * A 0 ≤ ∫ r in (0 : ℝ)..t, rhs r := by
      rw [hibp]
      refine intervalIntegral.integral_mono_on ht h_lhs_int h_rhs_int fun r hr ↦ ?_
      have hcoerc := two_mul_psi_mul_kineticVariance_le_kineticDissipation hψ.isLipschitz
        (fun s hs ↦ hψ.le s hs) hRstar hψ_lb (hsupp r hr.1)
      have hrew : w' r * A r + w r * g r =
          w r * N r * (2 * ψ_star * kineticVariance ((f r : ProbEuc d) : Measure (Euc d)) -
            kineticDissipation ψ ((f r : ProbEuc d) : Measure (Euc d))) + rhs r := by
        dsimp only [w', w, A, g, rhs]; ring
      rw [hrew]
      have hwN0 : 0 ≤ w r * N r := mul_nonneg (Real.exp_pos _).le (hN.pos hr.1).le
      linarith [mul_nonpos_of_nonneg_of_nonpos hwN0 (sub_nonpos.2 hcoerc)]
    have hwt_pos : 0 < w t := Real.exp_pos _
    have hNt_pos : 0 < N t := hN.pos ht
    have h_div : A t / N t ≤
        (w t)⁻¹ * w 0 * (N 0 / N t) * kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d)) +
          ∫ r in (0 : ℝ)..t, (w t * N t)⁻¹ * rhs r := by
      have hmul := mul_le_mul_of_nonneg_left (show w t * A t ≤ w 0 * A 0 +
          ∫ r in (0 : ℝ)..t, rhs r by linarith) (inv_nonneg.2 (mul_pos hwt_pos hNt_pos).le)
      rw [mul_add, ← intervalIntegral.integral_const_mul] at hmul
      refine hmul.trans_eq' ?_ |>.trans_eq ?_
      · dsimp only [A]; field_simp [hwt_pos.ne', hNt_pos.ne']
      · dsimp only [A]; congr 1; field_simp [hwt_pos.ne', hNt_pos.ne']
    have hAt_eq : A t / N t = kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) := by
      dsimp only [A]; field_simp [hNt_pos.ne']
    have h0_le : (w t)⁻¹ * w 0 * (N 0 / N t) *
          kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d)) ≤
        Real.exp (-2 * ψ_star * t) * kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d)) := by
      have hN0_le : N 0 / N t ≤ 1 := (div_le_one hNt_pos).2 (hN.monotoneOn le_rfl ht ht)
      have hw0_eq : (w t)⁻¹ * w 0 = Real.exp (-2 * ψ_star * t) := by
        dsimp only [w]
        rw [mul_zero, Real.exp_zero, mul_one, ← Real.exp_neg]
        congr 1; ring
      rw [hw0_eq]
      calc Real.exp (-2 * ψ_star * t) * (N 0 / N t) *
              kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d))
          = (N 0 / N t) * (Real.exp (-2 * ψ_star * t) *
              kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d))) := by ring
        _ ≤ 1 * (Real.exp (-2 * ψ_star * t) *
              kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d))) :=
            mul_le_mul_of_nonneg_right hN0_le
              (mul_nonneg (Real.exp_pos _).le (kineticVariance_nonneg _))
        _ = Real.exp (-2 * ψ_star * t) *
              kineticVariance ((f 0 : ProbEuc d) : Measure (Euc d)) := one_mul _
    have h_exp_int : IntervalIntegrable (fun r ↦ Real.exp (-(2 * ψ_star) * (t - r)) *
        (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
          X r (N r)‖ ^ 2)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have hinvN_c : ContinuousOn (fun r ↦ (N r)⁻¹) (Icc 0 t) :=
        (hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun r hr ↦ (hN.pos hr.1).ne'
      obtain ⟨MN, hMN⟩ := isCompact_Icc.exists_bound_of_continuousOn hinvN_c
      have hb_sq_int : IntegrableOn (fun r ↦ b r (N r) *
          ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2)
          (Ioc 0 t) volume := by
        have h_ae : IntegrableOn (fun r ↦ (N r)⁻¹ * ((b r (N r) * N r) *
            ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) - X r (N r)‖ ^ 2))
            (Ioc 0 t) volume :=
          hbN_int.bdd_mul
            ((hinvN_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMN r (Ioc_subset_Icc_self hr))
        refine h_ae.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
        have hNr := (hN.pos hr.1.le).ne'
        field_simp [hNr]
      have he_c : Continuous (fun r ↦ Real.exp (-(2 * ψ_star) * (t - r))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn he_c.continuousOn
      exact hb_sq_int.bdd_mul he_c.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hMe r (Ioc_subset_Icc_self hr))
    have h_int_le : ∫ r in (0 : ℝ)..t, (w t * N t)⁻¹ * rhs r ≤
        ∫ r in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - r)) *
          (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
            X r (N r)‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on ht (h_rhs_int.const_mul _) h_exp_int fun r hr ↦ ?_
      have hNr_le : N r / N t ≤ 1 := (div_le_one hNt_pos).2 (hN.monotoneOn hr.1 ht hr.2)
      have hw_ratio : (w t)⁻¹ * w r = Real.exp (-(2 * ψ_star) * (t - r)) := by
        dsimp only [w]
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; ring
      have hrew : (w t * N t)⁻¹ * rhs r =
          (N r / N t) * (Real.exp (-(2 * ψ_star) * (t - r)) *
            (b r (N r) * ‖kineticMomentOne ((f r : ProbEuc d) : Measure (Euc d)) -
              X r (N r)‖ ^ 2)) := by
        dsimp only [rhs]
        rw [← hw_ratio]
        field_simp [hwt_pos.ne', hNt_pos.ne']
      rw [hrew]
      exact mul_le_of_le_one_left
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hN.rate_nonneg hr.1) (sq_nonneg _)))
        hNr_le
    linarith [h_div, hAt_eq, h0_le, h_int_le]
  have hV : Tendsto (fun t ↦ kineticVariance ((f t : ProbEuc d) : Measure (Euc d))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ kineticVariance_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono hV_bound)
      (by simpa only [add_zero] using hV_exp_lim.add hconv_real)
  have hM1_sub_lim := tendsto_kineticMomentOne_sub_inv_smul_integral_deriv_zero hf hN hN_inf
    hψ.isLipschitz (fun r hr ↦ hψ.le r hr) hX_meas hRin hXB hf₀ hX_bd
  let M (t : ℝ) : Euc d := (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s)
  have h_dist : Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (M t)))
      atTop (𝓝 0) := by
    have h_rad : Tendsto (fun t ↦ Real.sqrt
        (kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) +
          ‖kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d)) - M t‖ ^ 2))
        atTop (𝓝 0) := by
      have h_in : Tendsto (fun t ↦ kineticVariance ((f t : ProbEuc d) : Measure (Euc d)) +
          ‖kineticMomentOne ((f t : ProbEuc d) : Measure (Euc d)) - M t‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using hV.add ((hM1_sub_lim.norm).pow 2)
      simpa using h_in.sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) h_rad
    have hfin2 : TauCeti.HasFiniteMoment 2 ((f t : ProbEuc d) : Measure (Euc d)) :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
        (ae_iff.2 (hsupp t ht))
    exact dist_diracWassersteinSpace_le_sqrt_kineticVariance (f t) hfin2 (M t)
  have hM_bd (t : ℝ) (ht : 0 ≤ t) : ‖M t‖ ≤ Rstar := by
    have h_ae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
        deriv N s • X s (N s) = (b s (N s) * N s) • X s (N s) := by
      rw [uIoc_of_le ht]
      filter_upwards [volume.ae_ne 0] with s hsne hs
      rw [(hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm)).deriv]
    have hbN_int : IntervalIntegrable (fun s ↦ b s (N s) * N s) volume 0 t :=
      ((hN.continuousOn_rate.mul hN.continuousOn).mono
        (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hX_int : IntervalIntegrable (fun s ↦ (b s (N s) * N s) • X s (N s)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hbN_int ⊢
      refine (hbN_int.const_mul Rstar).mono'
        ((((hN.continuousOn_rate.mul hN.continuousOn).mono
          (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
          measurableSet_Ioc).smul hX_meas.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hbN0 : 0 ≤ b s (N s) * N s := mul_nonneg (hN.rate_nonneg hs.1.le) (hN.pos hs.1.le).le
      rw [norm_smul, Real.norm_of_nonneg hbN0, mul_comm Rstar]
      exact mul_le_mul_of_nonneg_left ((hX_bd s hs.1.le).trans (le_max_right Rin XB)) hbN0
    have h_bN_eq : ∫ s in (0 : ℝ)..t, b s (N s) * N s = N t - N 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (hN.continuousOn.mono Icc_subset_Ici_self)
        (fun s hs ↦ hN.hasDerivAt hs.1) hbN_int
    have h_norm_int : ‖∫ s in (0 : ℝ)..t, deriv N s • X s (N s)‖ ≤ N t * Rstar := by
      rw [intervalIntegral.integral_congr_ae h_ae]
      calc ‖∫ s in (0 : ℝ)..t, (b s (N s) * N s) • X s (N s)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖(b s (N s) * N s) • X s (N s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht
        _ ≤ ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * Rstar := by
            refine intervalIntegral.integral_mono_on ht hX_int.norm (hbN_int.mul_const Rstar)
              fun s hs ↦ ?_
            have hbN0 : 0 ≤ b s (N s) * N s := mul_nonneg (hN.rate_nonneg hs.1) (hN.pos hs.1).le
            rw [norm_smul, Real.norm_of_nonneg hbN0]
            exact mul_le_mul_of_nonneg_left ((hX_bd s hs.1).trans (le_max_right Rin XB)) hbN0
        _ = (N t - N 0) * Rstar := by rw [intervalIntegral.integral_mul_const, h_bN_eq]
        _ ≤ N t * Rstar := mul_le_mul_of_nonneg_right (by linarith [hN.zero_pos]) hRstar
    have hNt_pos : 0 < N t := hN.pos ht
    dsimp only [M]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt_pos.le)]
    calc (N t)⁻¹ * ‖∫ s in (0 : ℝ)..t, deriv N s • X s (N s)‖
        ≤ (N t)⁻¹ * (N t * Rstar) := mul_le_mul_of_nonneg_left h_norm_int (inv_nonneg.2 hNt_pos.le)
      _ = Rstar := by field_simp [hNt_pos.ne']
  exact ⟨hV, h_dist, fun φ ↦ tendsto_integral_sub_eval_zero_of_tendsto_dist_dirac hRstar
    hsupp hM_bd h_dist φ⟩

end Theorem5Infinite

section Witnesses

private lemma mkWitnessInit2 :
    ∃ f₀ : W1Euc 2,
      ((f₀ : ProbEuc 2) : Measure (Euc 2)) =
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (!₂[1, 0] : Euc 2) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (!₂[-1, 0] : Euc 2) ∧
      0 < kineticVariance ((f₀ : ProbEuc 2) : Measure (Euc 2)) ∧
      ((f₀ : ProbEuc 2) : Measure (Euc 2)) (Metric.closedBall (0 : Euc 2) 1)ᶜ = 0 := by
  let p₁ : Euc 2 := !₂[1, 0]
  let p₂ : Euc 2 := !₂[-1, 0]
  let μ₀ : Measure (Euc 2) := (2⁻¹ : ℝ≥0∞) • Measure.dirac p₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac p₂
  have hp₁ : ‖p₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [p₁]
  have hp₂ : ‖p₂‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [p₂]
  have hprob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hsupp₀ : μ₀ (Metric.closedBall (0 : Euc 2) 1)ᶜ = 0 := by
    have hp₁m : p₁ ∈ Metric.closedBall (0 : Euc 2) 1 := by simp [dist_zero_right, hp₁]
    have hp₂m : p₂ ∈ Metric.closedBall (0 : Euc 2) 1 := by simp [dist_zero_right, hp₂]
    simp [μ₀, Measure.dirac_apply' _ measurableSet_closedBall.compl, hp₁m, hp₂m]
  have hfin : TauCeti.HasFiniteMoment 1 μ₀ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc 2) Metric.isBounded_closedBall
      (ae_iff.2 hsupp₀)
  let f₀ : W1Euc 2 := TauCeti.WassersteinSpace.mk (⟨μ₀, hprob⟩ : ProbEuc 2) hfin
  have hf₀_coe : ((f₀ : ProbEuc 2) : Measure (Euc 2)) = μ₀ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hm₁ : kineticMomentOne μ₀ = 0 := by
    have hi1 : Integrable (fun x : Euc 2 ↦ x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hi2 : Integrable (fun x : Euc 2 ↦ x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₂) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    rw [kineticMomentOne_def, show μ₀ = _ from rfl, integral_add_measure hi1 hi2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ext i
    fin_cases i <;> simp [p₁, p₂]
  have hvar : kineticVariance μ₀ = 1 := by
    have hi1 : Integrable (fun x : Euc 2 ↦ ‖x - (0 : Euc 2)‖ ^ 2)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₁) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    have hi2 : Integrable (fun x : Euc 2 ↦ ‖x - (0 : Euc 2)‖ ^ 2)
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac p₂) :=
      (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.2 two_ne_zero)
    rw [kineticVariance_def, hm₁, show μ₀ = _ from rfl, integral_add_measure hi1 hi2,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, sub_zero, sub_zero, hp₁, hp₂]
    norm_num
  exact ⟨f₀, hf₀_coe, by rw [hf₀_coe, hvar]; exact zero_lt_one, by rw [hf₀_coe]; exact hsupp₀⟩

/-- Non-Dirac `d = 2` witness (`f₀ = (1/2) δ_{(1,0)} + (1/2) δ_{(-1,0)}`, `N t = 2 - exp (-t)`,
`X t n = (t / (1 + t²), 0)`, `ψ r = max (1 - r) 0`) inhabiting `convergence_kinetic_typeII_finite`.
-/
theorem witness_convergence_kinetic_typeII_finite :
    let b : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t) / (2 - Real.exp (-t))
    let N : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
    let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ !₂[t / (1 + t ^ 2), 0]
    let N_inf := sSup (N '' Ici 0)
    ∃ (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2)))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2)))
      (J : ℕ) (a : Fin J → ℝ) (x : Fin J → EuclideanSpace ℝ (Fin 2))
      (f_inf : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2))),
      0 < kineticVariance ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
      1 ≤ J ∧ (∀ i, 0 < a i) ∧ (∑ i, a i = 1) ∧ Pairwise (fun i j ↦ 1 ≤ ‖x i - x j‖) ∧
      ((f_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
        Measure (EuclideanSpace ℝ (Fin 2))) = ∑ i, ENNReal.ofReal (a i) • Measure.dirac (x i) ∧
      ∑ i, a i • x i =
        (N 0 / N_inf) • kineticMomentOne ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) +
          N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s) ∧
      Tendsto (fun t ↦ (f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) atTop
        (𝓝 (f_inf : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) ∧
      Tendsto f atTop (𝓝 f_inf) := by
  intro b N ψ X N_inf
  obtain ⟨f₀, _, hf₀_var, hf₀_supp⟩ := mkWitnessInit2
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 2 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    (Real.continuous_exp.comp continuous_fst.neg).continuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_fst.neg).continuousOn)
      (fun p hp ↦ by dsimp; linarith [hden p.1 hp.1]),
    fun t ht _ _ ↦ div_nonneg (Real.exp_pos _).le (by linarith [hden t ht]), fun t ht ↦
      (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).fun_neg.exp).congr_deriv
        (by dsimp [id]; ring) : HasDerivAt N (Real.exp (-t)) t).hasDerivWithinAt.congr_deriv
        (by dsimp only [b, N]; field_simp [(by linarith [hden t ht] : 2 - Real.exp (-t) ≠ 0)])⟩
  have hψ := isStrictlyUnitSupportedCommWeight_one_sub_max
  have hX_cont : Continuous fun t : ℝ ↦ X t (N t) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun t ↦ by positivity
      · exact continuous_const)
  have hX_bd (t : ℝ) (_ : 0 ≤ t) : ‖X t (N t)‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [X, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hbdd : BddAbove (N '' Ici 0) := ⟨2, by rintro _ ⟨t, _, rfl⟩; linarith [Real.exp_pos (-t)]⟩
  obtain ⟨f, _, hf_sol, _, _⟩ :=
    IsTypeIICommWeight.existsUnique_isKineticConsensusWeakSolution hN hψ.isTypeII
      hX_cont.measurable zero_le_one zero_le_one hf₀_supp hX_bd
  obtain ⟨J, a, x, f_inf, hJ, ha_pos, ha_sum, hpair, hinf_eq, _, h_bary, hwk, hW⟩ :=
    convergence_kinetic_typeII_finite hf_sol hN hψ hX_cont.measurable zero_le_one zero_le_one
      hf₀_supp hX_bd hbdd
  exact ⟨f₀, f, J, a, x, f_inf, hf₀_var, hf_sol, hJ, ha_pos, ha_sum, hpair, hinf_eq, h_bary,
    hwk, hW⟩

/-- Non-Dirac `d = 2` witness (`f₀ = (1/2) δ_{(1,0)} + (1/2) δ_{(-1,0)}`, `N t = 1 + t`,
`ψ r = (1 + r)⁻¹`, `X t n = (1, (1 + n²)⁻¹)`) inhabiting both `convergence_kinetic_infinite_hasC1`
and `convergence_kinetic_typeI_infinite_tendsto_zero`. -/
theorem witness_convergence_kinetic_infinite :
    let b : ℝ → ℝ → ℝ := fun t _ ↦ (1 + t)⁻¹
    let N : ℝ → ℝ := fun t ↦ 1 + t
    let ψ : ℝ → ℝ := fun r ↦ (1 + r)⁻¹
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ n ↦ !₂[1, (1 + n ^ 2)⁻¹]
    let M (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
      (N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • X s (N s)
    HasPopulationGrowth b N ∧ Tendsto N atTop atTop ∧ IsTypeICommWeight ψ 1 1 ∧
      HasC1Asymptotic N X ∧ Tendsto (fun t ↦ b t (N t)) atTop (𝓝 0) ∧ X 0 0 ≠ X 0 1 ∧
      ∃ (f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2)))
        (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2))),
        0 < kineticVariance ((f₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ T > (0 : ℝ), IsKineticConsensusWeakSolution ψ b N X f₀ T f) ∧
        Tendsto (fun t ↦ kineticVariance
          ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
            Measure (EuclideanSpace ℝ (Fin 2)))) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (X t (N t))))
          atTop (𝓝 0) ∧
        Tendsto (fun t ↦ dist (f t) (MeasureTheory.diracWassersteinSpace 1 (M t))) atTop (𝓝 0) := by
  intro b N ψ X M
  obtain ⟨f₀, _, hf₀_var, hf₀_supp⟩ := mkWitnessInit2
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    ((continuousOn_const (c := (1 : ℝ))).add continuousOn_fst).inv₀
      (fun p hp ↦ by have hp1 : 0 ≤ p.1 := hp.1; dsimp; linarith),
    fun t ht _ _ ↦ inv_nonneg.2 (by linarith), fun t _ ↦
      ((hasDerivAt_id t).const_add (1 : ℝ)).hasDerivWithinAt.congr_deriv (by
        dsimp only [b, N]; field_simp [(by linarith : 1 + t ≠ 0)])⟩
  have hN_inf : Tendsto N atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have hψ : IsTypeICommWeight ψ 1 1 := (isTypeICommWeight_iff _ _ _).2
    ⟨(isLipschitzCommWeight_iff _ _).2 ⟨zero_le_one, fun r hr ↦ inv_nonneg.2 (by linarith),
      fun r₁ hr₁ r₂ hr₂ ↦ by
        rw [one_mul, show (1 + r₁)⁻¹ - (1 + r₂)⁻¹ = (r₂ - r₁) / ((1 + r₁) * (1 + r₂)) by
          field_simp; ring, abs_div, abs_of_pos (mul_pos (by linarith : 0 < 1 + r₁)
          (by linarith : 0 < 1 + r₂)), abs_sub_comm]
        exact div_le_self (abs_nonneg _) (by nlinarith)⟩,
      fun r hr ↦ inv_pos.2 (by linarith), fun r hr ↦ inv_le_one_of_one_le₀ (by linarith)⟩
  have hX_cont : Continuous fun t : ℝ ↦ X t (N t) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ by
      fin_cases i <;> [exact continuous_const;
        exact (continuous_const.add ((continuous_const.add continuous_id).pow 2)).inv₀
          fun t ↦ by dsimp [N]; positivity])
  have hX_bd (t : ℝ) (_ : 0 ≤ t) : ‖X t (N t)‖ ≤ 2 := by
    have hsq : ‖X t (N t)‖ ^ 2 ≤ 4 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [X, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, one_pow, sq_abs]
      have h2 : ((1 + N t ^ 2)⁻¹) ^ 2 ≤ 1 := by
        rw [inv_pow, inv_le_one₀ (by positivity)]
        nlinarith [sq_nonneg (N t)]
      linarith
    nlinarith [norm_nonneg (X t (N t))]
  have hC1 : HasC1Asymptotic N X := by
    let X_c : Euc 2 := !₂[1, 0]
    let g : ℝ → Euc 2 := fun s ↦ !₂[0, (1 + N s ^ 2)⁻¹]
    have hg_cont : Continuous g := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi_iff.2 fun i ↦ by
        fin_cases i <;> [exact continuous_const;
          exact (continuous_const.add ((continuous_const.add continuous_id).pow 2)).inv₀
            fun _ ↦ by dsimp [N]; positivity])
    have hg_norm (t : ℝ) : ‖g t‖ = (1 + N t ^ 2)⁻¹ := by
      have hsq : ‖g t‖ ^ 2 = ((1 + N t ^ 2)⁻¹) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, g, sq_abs]
      nlinarith [norm_nonneg (g t), show (0 : ℝ) ≤ (1 + N t ^ 2)⁻¹ by positivity]
    have hg_lim : Tendsto g atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
      (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        ((tendsto_pow_atTop two_ne_zero).comp hN_inf))).congr fun t ↦ (hg_norm t).symm
    have hsplit (s : ℝ) : X s (N s) = X_c + g s := by ext i; fin_cases i <;> simp [X, X_c, g]
    have hderiv_N (s : ℝ) : deriv N s = 1 := ((hasDerivAt_id s).const_add (1 : ℝ)).deriv
    have hC1_c := hasC1Asymptotic_const hN hN_inf X_c; rw [hasC1Asymptotic_iff] at hC1_c ⊢
    have hcomb := (hC1_c.add (tendsto_inv_smul_integral_deriv_smul_zero hN hN_inf
      (hg_cont.continuousOn.locallyIntegrableOn measurableSet_Ici) (fun t _ ↦ (hg_norm t).le.trans
        (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (N t)]))) hg_lim)).sub hg_lim
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    have hsplit_int : ∫ s in (0 : ℝ)..t, deriv N s • X s (N s) =
        (∫ s in (0 : ℝ)..t, deriv N s • X_c) + ∫ s in (0 : ℝ)..t, deriv N s • g s := by
      rw [← intervalIntegral.integral_add
        (by simp_rw [hderiv_N]; exact continuous_const.intervalIntegrable 0 t)
        (by simp_rw [hderiv_N, one_smul]; exact hg_cont.intervalIntegrable 0 t)]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [hsplit s, smul_add]
    rw [hsplit_int, hsplit t, smul_add]; abel
  have hb_lim : Tendsto (fun t ↦ b t (N t)) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN_inf
  obtain ⟨f, _, hf_sol, _, _⟩ := existsUnique_isKineticConsensusWeakSolution_of_bddWeight hN
    hψ.isLipschitz (fun r hr ↦ hψ.le r hr) hX_cont.measurable zero_le_one (by norm_num)
    hf₀_supp hX_bd
  have h1 := convergence_kinetic_infinite_hasC1 hf_sol hN hN_inf hψ.isLipschitz
    (fun r hr ↦ hψ.le r hr) hX_cont.measurable zero_le_one (by norm_num) hf₀_supp hX_bd hC1
  have h2 := convergence_kinetic_typeI_infinite_tendsto_zero hf_sol hN hN_inf hψ hX_cont.measurable
    zero_le_one (by norm_num) hf₀_supp hX_bd hb_lim
  refine ⟨hN, hN_inf, hψ, hC1, hb_lim, fun h ↦ ?_, f₀, f, hf₀_var, hf_sol, h1.1, h1.2.1, h2.2.1⟩
  have hv1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num [X] at hv1

end Witnesses

end Papers.arxiv_2505_19791
