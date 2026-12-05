/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.DecoupledSpectral

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Brownian First-Exit Laplace Transform Bridge

This module establishes the probabilistic martingale bridge connecting the deterministic Dirichlet
spectral modes `decoupledDirichletMode` of Section 3 (`\label{s:decoupled}`) of
Sezik et al., *Conditional splitting probabilities for hidden-state inference in drift-diffusive
processes* (arXiv:2508.07386) to the stopped Laplace transform of the first exit time of a
filtered continuous 1D Brownian motion from `(-L / 2, L / 2)`.

## Main declarations

* `Papers.«arxiv-2508.07386».integral_exit_exp_neg_mul_firstExitTime_brownianIntervalProcess`:
  optional stopping of `exponentialMartingale` on `brownianIntervalProcess` yields
  `E[exp(-λ τ) 1_{X_τ = s.coord (-L / 2) (L / 2)}] = decoupledDirichletMode D L λ s x_0`.
* `Papers.«arxiv-2508.07386».probReal_exit_firstExitTime_brownianIntervalProcess`:
  at `λ = 0`, recovers the exact classical Brownian exit probabilities `(L / 2 ± x_0) / L`.

## Source correspondence

* Supports the probabilistic interpretation of `\label{eq:gen_noint_sinh}` in Section 3
  (`\label{s:decoupled}`) of `main.tex`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

/-! ### 3. Brownian First-Exit Laplace Transform Bridge -/

section BrownianLaplaceBridge

open TauCeti.Probability

private lemma measurable_eval_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hX_cont : ∀ ω, Continuous (X · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω ↦ X ((τ ω).untopD 0) ω) := by
  have hstep : ∀ n : ℕ, Measurable (fun ω ↦ X ((TauCeti.dyadicCeilTime n (τ ω)).untopD 0) ω) := by
    intro n s hs
    let σ : Ω → WithTop ℝ≥0 := fun ω ↦ TauCeti.dyadicCeilTime n (τ ω)
    have hσ_meas : Measurable σ := measurable_of_Iic fun a ↦ by
      cases a with | top => simp | coe t => exact ℱ.le t _ ((hτ.dyadicCeilTime n) t)
    have heq : (fun ω ↦ X ((σ ω).untopD 0) ω) ⁻¹' s =
        ({ω | σ ω = ⊤} ∩ X 0 ⁻¹' s) ∪
          ⋃ k : ℕ, ({ω | σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)} ∩
            X ((k : ℝ≥0) / 2 ^ n) ⁻¹' s) := by
      ext ω; simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion]; constructor
      · intro hω; cases hτ_val : τ ω with
        | top =>
          have htop : σ ω = ⊤ := by simp [σ, hτ_val]
          have hu : (σ ω).untopD 0 = 0 := by rw [htop]; rfl
          rw [hu] at hω; exact Or.inl ⟨htop, hω⟩
        | coe r =>
          have hcoe : σ ω = (((⌈r * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0) := by
            simpa [σ, hτ_val] using TauCeti.dyadicCeilTime_coe n r
          have hu : (σ ω).untopD 0 = (⌈r * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n := by rw [hcoe]; rfl
          rw [hu] at hω; exact Or.inr ⟨⌈r * 2 ^ n⌉₊, hcoe, hω⟩
      · rintro (⟨htop, hmem⟩ | ⟨k, hk, hmem⟩)
        · have hu : (σ ω).untopD 0 = 0 := by rw [htop]; rfl
          rwa [hu]
        · have hu : (σ ω).untopD 0 = (k : ℝ≥0) / 2 ^ n := by rw [hk]; rfl
          rwa [hu]
    rw [heq]
    exact ((hσ_meas (measurableSet_singleton ⊤)).inter (hX_meas 0 hs)).union
      (MeasurableSet.iUnion fun k ↦ (hσ_meas (measurableSet_singleton _)).inter (hX_meas _ hs))
  refine measurable_of_tendsto_metrizable hstep (tendsto_pi_nhds.mpr fun ω ↦
    ((hX_cont ω).tendsto _).comp ?_)
  cases hτ_val : τ ω with
  | top => simp
  | coe r =>
    have hcont : ContinuousAt (WithTop.untopD 0) (r : WithTop ℝ≥0) := by
      have hev : (WithTop.untopD (0 : ℝ≥0)) =ᶠ[𝓝 (r : WithTop ℝ≥0)] WithTop.untopA := by
        filter_upwards [isOpen_ne.mem_nhds (WithTop.coe_ne_top (a := r))] with x hx
        cases x with | top => exact absurd rfl hx | coe _ => rfl
      exact (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := r))).congr' hev.symm
    exact hcont.tendsto.comp (TauCeti.tendsto_dyadicCeilTime (r : WithTop ℝ≥0))

private lemma brownianIntervalProcess_exit_setup {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω)) (x0 D L : ℝ) :
    let X := brownianIntervalProcess x0 D B
    let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    (∀ ω, Continuous (X · ω)) ∧ Adapted ℱ X ∧ (∀ t, Measurable (X t)) ∧
      IsStoppingTime ℱ τ ∧ Measurable τ ∧ Measurable (fun ω ↦ X ((τ ω).untopD 0) ω) := by
  intro X τ
  have hX_cont : ∀ ω, Continuous (X · ω) := fun ω ↦ by
    rw [show (fun t ↦ X t ω) = fun t ↦ x0 + Real.sqrt (2 * D) * B t ω from
      funext fun t ↦ brownianIntervalProcess_apply x0 D B t ω]
    exact continuous_const.add (continuous_const.mul (hcont ω))
  have hX_adp : Adapted ℱ X := fun t ↦ by
    rw [show X t = fun ω ↦ x0 + Real.sqrt (2 * D) * B t ω from
      funext fun ω ↦ brownianIntervalProcess_apply x0 D B t ω]
    exact ((hB.adapted t).const_mul (Real.sqrt (2 * D))).const_add x0
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦ (hX_adp t).mono (ℱ.le t) le_rfl
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont isOpen_Ioo
  exact ⟨hX_cont, hX_adp, hX_meas, hτ_st, measurable_firstExitTime hX_meas hX_cont isOpen_Ioo,
    measurable_eval_stoppingTime hX_meas hX_cont hτ_st⟩

private lemma stoppedValue_exponentialMartingale_min_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    (θ : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    AEStronglyMeasurable
      (stoppedValue (exponentialMartingale θ B) (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) P ∧
    ∫ ω, stoppedValue (exponentialMartingale θ B)
      (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)) ω ∂P = 1 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (TauCeti.dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).range_min
      ((countable_singleton _).mono range_const_subset)
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun _ _ ↦ min_le_right _ _
  have hM := hB.martingale_exponentialMartingale θ
  have hint_n : ∀ n, Integrable (stoppedValue (exponentialMartingale θ B) (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue (exponentialMartingale θ B) (σn n) ω ∂P = 1 := fun n ↦ by
    rw [integral_congr_ae (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)), integral_condExp, hB.integral_exponentialMartingale θ T]
  let bound : Ω → ℝ := fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ B t ω)).toReal
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ B u ω) (Ioi t) t :=
    Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt
  have hlt_top := hB.lintegral_iSup_exponentialMartingale_lt_top hrc θ
  have hmeas_sup :
      AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ B t ω)) P :=
    aemeasurable_iSup_le_ofReal (fun t ↦ (hB.integrable_exponentialMartingale θ t).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hcont ω).continuousAt.continuousWithinAt).const_mul θ).sub
          (((NNReal.continuous_coe.const_mul (θ ^ 2)).div_const 2).continuousWithinAt)).rexp)
  have hdom : ∀ n, ∀ᵐ ω ∂P, ‖stoppedValue (exponentialMartingale θ B) (σn n) ω‖ ≤ bound ω :=
    fun n ↦ ((ae_lt_top' hmeas_sup hlt_top.ne).mono fun _ h ↦ h.ne).mono fun ω hfin ↦ by
      rw [stoppedValue, Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos θ B _ ω)]
      have hle_T : (σn n ω).untopA ≤ T := by
        cases hval : σn n ω with
        | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ hσn_le n ω))
        | coe u => simpa using WithTop.coe_le_coe.mp (hval ▸ hσn_le n ω)
      have hmono := ENNReal.toReal_mono hfin (le_iSup₂
        (f := fun t _ ↦ ENNReal.ofReal (exponentialMartingale θ B t ω)) (σn n ω).untopA hle_T)
      rwa [ENNReal.toReal_ofReal (exponentialMartingale_pos θ B _ ω).le] at hmono
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue (exponentialMartingale θ B) (σn n) ω)
      atTop (𝓝 (stoppedValue (exponentialMartingale θ B)
        (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    have hZ_cont : Continuous (fun u ↦ exponentialMartingale θ B u ω) := by
      simp_rw [exponentialMartingale_def]
      exact Real.continuous_exp.comp ((continuous_const.mul (hcont ω)).sub
        ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using
      TauCeti.tendsto_stoppedProcess_dyadicCeilTime (exponentialMartingale θ B) τ T ω
        hZ_cont.continuousAt.continuousWithinAt
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hint_n n).aestronglyMeasurable)
    (integrable_toReal_of_lintegral_ne_top hmeas_sup hlt_top.ne) hdom
    (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim_int
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hint_n n).aestronglyMeasurable) (Eventually.of_forall hlim_pt),
    tendsto_nhds_unique hlim_int tendsto_const_nhds⟩

private lemma integral_exp_stopped_interval_exit_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {D L x0 lam σ : ℝ} (hD : 0 < D) (hx0 : x0 ∈ Ioo (-L / 2) (L / 2))
    (hlam : 0 < lam) (hσ : σ ^ 2 = 1) :
    let X := brownianIntervalProcess x0 D B; let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    ∫ ω, Real.exp (σ * Real.sqrt (lam / D) * (X ((τ ω).untopD 0) ω - x0) -
      lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ∂P = 1 := by
  intro X τ; have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB_bm : IsBrownianReal B P := ⟨hB.toIsPreBrownianReal, Eventually.of_forall hcont⟩
  obtain ⟨hX_cont, _, _, hτ_st, _, _⟩ := brownianIntervalProcess_exit_setup hB hcont x0 D L
  have hτ_fin := ae_firstExitTime_lt_top_brownianIntervalProcess hB_bm hD
    (xMin := -L / 2) (xMax := L / 2) (x0 := x0)
  let k : ℝ := Real.sqrt (lam / D); have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hlam hD)
  let θ : ℝ := σ * k * Real.sqrt (2 * D)
  have hθ_sq : θ ^ 2 / 2 = lam := by
    calc θ ^ 2 / 2 = σ ^ 2 * k ^ 2 * (Real.sqrt (2 * D)) ^ 2 / 2 := by dsimp [θ]; ring
      _ = 1 * (lam / D) * (2 * D) / 2 := by
          rw [hσ, Real.sq_sqrt (div_nonneg hlam.le hD.le), Real.sq_sqrt (by positivity)]
      _ = lam := by field_simp [hD.ne']
  have hZ_eq : ∀ t ω, exponentialMartingale θ B t ω =
      Real.exp (σ * k * (X t ω - x0) - lam * (t : ℝ)) := fun t ω ↦ by
    rw [exponentialMartingale_def]; congr 1
    rw [show X t ω - x0 = Real.sqrt (2 * D) * B t ω by simp [X, brownianIntervalProcess_apply]]
    linear_combination -(t : ℝ) * hθ_sq
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue (exponentialMartingale θ B) (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hstep := fun N : ℕ ↦ stoppedValue_exponentialMartingale_min_const hB hcont θ hτ_st N
  have hdom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ Real.exp (k * L) := fun N ↦
    hB.eval_zero_ae_eq_zero.mono fun ω hω0 ↦ by
      change |exponentialMartingale θ B (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω| ≤
        Real.exp (k * L)
      rw [abs_of_pos (exponentialMartingale_pos θ B _ ω)]
      let u : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
      have hu_le : (u : WithTop ℝ≥0) ≤ τ ω := by
        cases hval : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
        | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ min_le_right _ _))
        | coe v =>
          have hv : u = v := by
            rw [show u = (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA from rfl, hval]; rfl
          exact hv ▸ hval ▸ min_le_left _ _
      have hX0_mem : X 0 ω ∈ Ioo (-L / 2) (L / 2) := by
        simpa [X, brownianIntervalProcess_apply, hω0] using hx0
      have hXu_mem : X u ω ∈ Icc (-L / 2) (L / 2) := by
        rw [← closure_Ioo (by linarith [hx0.1, hx0.2] : (-L / 2 : ℝ) ≠ L / 2)]
        exact mem_closure_of_le_firstExitTime (hX_cont ω) (subset_closure hX0_mem) hu_le
      have hdiff_le : |X u ω - x0| ≤ L :=
        abs_le.mpr ⟨by linarith [hXu_mem.1, hx0.2], by linarith [hXu_mem.2, hx0.1]⟩
      have hσ_abs : |σ| = 1 :=
        (sq_eq_one_iff.mp hσ).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
      have hlin : σ * k * (X u ω - x0) ≤ k * L :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hk_pos]
          exact mul_le_mul_of_nonneg_left hdiff_le hk_pos.le)
      rw [hZ_eq, Real.exp_le_exp]; linarith [mul_nonneg hlam.le u.coe_nonneg]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ fn N ω) atTop
      (𝓝 (Real.exp (σ * k * (X ((τ ω).untopD 0) ω - x0) - lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)))) :=
    hτ_fin.mono fun ω hfin ↦ by
      cases hval : τ ω with
      | top => exact absurd hval hfin.ne
      | coe r =>
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈(r : ℝ)⌉₊) fun N hN ↦ ?_
        have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (r : WithTop ℝ≥0) := by
          rw [hval, min_eq_left (WithTop.coe_le_coe.mpr
            (NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))))]
        have hu_eq : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = r := by rw [hmin]; rfl
        change exponentialMartingale θ B (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω = _
        rw [hZ_eq, hu_eq]; rfl
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (k * L))
    (fun N ↦ (hstep N).1) (integrable_const _) hdom hlim
  rw [show (fun N : ℕ ↦ ∫ ω, fn N ω ∂P) = fun _ ↦ (1 : ℝ) from funext fun N ↦ (hstep N).2]
    at hint
  exact tendsto_nhds_unique hint tendsto_const_nhds

private lemma integral_exit_exp_neg_mul_firstExitTime_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {D L x0 lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hx0 : x0 ∈ Ioo (-L / 2) (L / 2)) (hlam : 0 < lam) (s : SplitSide) :
    let X := brownianIntervalProcess x0 D B; let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    let X_τ := fun ω ↦ X ((τ ω).untopD 0) ω
    ∫ ω, (if X_τ ω = s.coord (-L / 2) (L / 2) then
        Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) ∂P =
      decoupledDirichletMode D L lam s x0 := by
  intro X τ X_τ; have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hB_bm : IsBrownianReal B P := ⟨hB.toIsPreBrownianReal, Eventually.of_forall hcont⟩
  obtain ⟨_, _, _, _, hτ_meas, hXτ_meas⟩ := brownianIntervalProcess_exit_setup hB hcont x0 D L
  have hfront := ae_mem_frontier_firstExitTime_brownianIntervalProcess hB_bm hD hx0
  let k : ℝ := Real.sqrt (lam / D); have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hlam hD)
  let AL : ℝ :=
    ∫ ω, (if X_τ ω = -L / 2 then Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) ∂P
  let AR : ℝ :=
    ∫ ω, (if X_τ ω = L / 2 then Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) ∂P
  have hint_side (c : ℝ) : Integrable (fun ω ↦
      if X_τ ω = c then Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) P :=
    Integrable.of_bound (Measurable.ite (hXτ_meas (measurableSet_singleton c))
      (Real.continuous_exp.measurable.comp
        ((continuous_const.mul NNReal.continuous_coe).measurable.comp (hτ_meas.untopD 0)))
      measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) (NNReal.coe_nonneg _)
      · simp)
  have heq_side (σ : ℝ) (hσ : σ ^ 2 = 1) :
      Real.exp (σ * k * (-L / 2 - x0)) * AL + Real.exp (σ * k * (L / 2 - x0)) * AR = 1 := by
    have hLR : (-L / 2 : ℝ) ≠ L / 2 := by linarith
    have hdecomp : (fun ω ↦ Real.exp (σ * k * (X_τ ω - x0) -
          lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
        fun ω ↦ Real.exp (σ * k * (-L / 2 - x0)) *
            (if X_τ ω = -L / 2 then Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) +
          Real.exp (σ * k * (L / 2 - x0)) *
            (if X_τ ω = L / 2 then Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) :=
      hfront.mono fun ω hω ↦ by
        rcases hω with hL_eq | hR_eq
        · have hL' : X_τ ω = -L / 2 := hL_eq; simp [hL', hLR, ← Real.exp_add, sub_eq_add_neg]
        · have hR' : X_τ ω = L / 2 := hR_eq; simp [hR', hLR.symm, ← Real.exp_add, sub_eq_add_neg]
    rw [← integral_exp_stopped_interval_exit_eq_one hB hcont hD hx0 hlam hσ,
      integral_congr_ae hdecomp,
      integral_add ((hint_side (-L / 2)).const_mul _) ((hint_side (L / 2)).const_mul _),
      integral_const_mul, integral_const_mul]
  have heq1 := heq_side 1 (by norm_num); have heq2 := heq_side (-1) (by norm_num)
  have hsh_ne : Real.exp (k * L) - Real.exp (-(k * L)) ≠ 0 := fun h0 ↦
    Real.sinh_ne_zero.mpr (mul_pos hk_pos hL).ne' (by rw [Real.sinh_eq, h0, zero_div])
  cases s
  · simp only [SplitSide.coord_left, decoupledDirichletMode_of_pos hlam, SplitSide.sign_left]
    change AL = Real.sinh (k * (L / 2 + -1 * x0)) / Real.sinh (k * L)
    have hcomb : (Real.exp (k * L) - Real.exp (-(k * L))) * AL =
        Real.exp (k * (L / 2 + -1 * x0)) - Real.exp (-(k * (L / 2 + -1 * x0))) := by
      have h1 : Real.exp (k * (L / 2 - x0)) * Real.exp (-1 * k * (-L / 2 - x0)) -
          Real.exp (-(k * (L / 2 - x0))) * Real.exp (1 * k * (-L / 2 - x0)) =
          Real.exp (k * L) - Real.exp (-(k * L)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (k * (L / 2 - x0)) * Real.exp (-1 * k * (L / 2 - x0)) -
          Real.exp (-(k * (L / 2 - x0))) * Real.exp (1 * k * (L / 2 - x0)) = 0 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [show L / 2 + -1 * x0 = L / 2 - x0 by ring]
      linear_combination Real.exp (k * (L / 2 - x0)) * heq2 -
        Real.exp (-(k * (L / 2 - x0))) * heq1 - AL * h1 - AR * h2
    rw [Real.sinh_eq, Real.sinh_eq, div_div_div_cancel_right₀ two_ne_zero, ← hcomb,
      mul_div_cancel_left₀ _ hsh_ne]
  · simp only [SplitSide.coord_right, decoupledDirichletMode_of_pos hlam, SplitSide.sign_right]
    change AR = Real.sinh (k * (L / 2 + 1 * x0)) / Real.sinh (k * L)
    have hcomb : (Real.exp (k * L) - Real.exp (-(k * L))) * AR =
        Real.exp (k * (L / 2 + 1 * x0)) - Real.exp (-(k * (L / 2 + 1 * x0))) := by
      have h1 : Real.exp (k * (L / 2 + x0)) * Real.exp (1 * k * (-L / 2 - x0)) -
          Real.exp (-(k * (L / 2 + x0))) * Real.exp (-1 * k * (-L / 2 - x0)) = 0 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (k * (L / 2 + x0)) * Real.exp (1 * k * (L / 2 - x0)) -
          Real.exp (-(k * (L / 2 + x0))) * Real.exp (-1 * k * (L / 2 - x0)) =
          Real.exp (k * L) - Real.exp (-(k * L)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [show L / 2 + 1 * x0 = L / 2 + x0 by ring]
      linear_combination Real.exp (k * (L / 2 + x0)) * heq1 -
        Real.exp (-(k * (L / 2 + x0))) * heq2 - AL * h1 - AR * h2
    rw [Real.sinh_eq, Real.sinh_eq, div_div_div_cancel_right₀ two_ne_zero, ← hcomb,
      mul_div_cancel_left₀ _ hsh_ne]

/-- **Brownian first-exit Laplace transform bridge**: for a filtered continuous Brownian motion
`B`, `X_t = x_0 + √(2 D) B_t` exiting `(-L / 2, L / 2)` at `τ`, and any `λ ≥ 0`,
`E[exp(-λ τ) 1_{X_τ = s.coord (-L / 2) (L / 2)}] = decoupledDirichletMode D L λ s x_0`. -/
theorem integral_exit_exp_neg_mul_firstExitTime_brownianIntervalProcess {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {D L x0 lam : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hx0 : x0 ∈ Ioo (-L / 2) (L / 2)) (hlam : 0 ≤ lam) (s : SplitSide) :
    let X := brownianIntervalProcess x0 D B; let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    let X_τ := fun ω ↦ X ((τ ω).untopD 0) ω
    ∫ ω, (if X_τ ω = s.coord (-L / 2) (L / 2) then
        Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0) ∂P =
      decoupledDirichletMode D L lam s x0 := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have := (hB.hasLaw_eval 0).isProbabilityMeasure; intro X τ X_τ
    obtain ⟨_, _, _, _, hτ_meas, hXτ_meas⟩ := brownianIntervalProcess_exit_setup hB hcont x0 D L
    let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
    have hseq0 : Tendsto seq atTop (𝓝 0) := by
      simpa only [seq, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_lim : Tendsto seq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq0, Eventually.of_forall hseq_pos⟩
    let fn : ℕ → Ω → ℝ := fun n ω ↦
      if X_τ ω = s.coord (-L / 2) (L / 2) then
        Real.exp (-seq n * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0
    have hfn_meas : ∀ n, AEStronglyMeasurable (fn n) P := fun n ↦
      (Measurable.ite (hXτ_meas (measurableSet_singleton _)) (Real.continuous_exp.measurable.comp
        ((continuous_const.mul NNReal.continuous_coe).measurable.comp (hτ_meas.untopD 0)))
        measurable_const).aestronglyMeasurable
    have hfn_dom : ∀ n, ∀ᵐ ω ∂P, ‖fn n ω‖ ≤ 1 := fun n ↦ Eventually.of_forall fun ω ↦ by
      change |fn n ω| ≤ 1; dsimp [fn]; split_ifs
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hseq_pos n).le) (NNReal.coe_nonneg _)
      · simp
    have hfn_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fn n ω) atTop
        (𝓝 (if X_τ ω = s.coord (-L / 2) (L / 2) then
          Real.exp (-(0 : ℝ) * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) else 0)) :=
      Eventually.of_forall fun ω ↦ by
        dsimp [fn]; split_ifs
        · have h1 : Tendsto (fun n ↦ -seq n * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
            simpa using hseq0.neg.mul_const (((τ ω).untopD 0 : ℝ≥0) : ℝ)
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
        · exact tendsto_const_nhds
    have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hfn_meas (integrable_const 1) hfn_dom hfn_lim
    have heq_n : ∀ n, ∫ ω, fn n ω ∂P = decoupledDirichletMode D L (seq n) s x0 := fun n ↦
      integral_exit_exp_neg_mul_firstExitTime_pos hB hcont hD hL hx0 (hseq_pos n) s
    simp_rw [heq_n] at hint
    exact tendsto_nhds_unique hint
      ((tendsto_decoupledDirichletMode_nhdsWithin_zero hD hL s x0).comp hseq_lim)
  · exact integral_exit_exp_neg_mul_firstExitTime_pos hB hcont hD hL hx0 hpos s

/-- Exact Brownian exit probability from `(-L / 2, L / 2)`:
`P.real {ω | X_τ ω = s.coord (-L / 2) (L / 2)} = decoupledDirichletMode D L 0 s x_0`. -/
theorem probReal_exit_firstExitTime_brownianIntervalProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {D L x0 : ℝ} (hD : 0 < D) (hL : 0 < L) (hx0 : x0 ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) :
    let X := brownianIntervalProcess x0 D B; let τ := firstExitTime X (Ioo (-L / 2) (L / 2))
    let X_τ := fun ω ↦ X ((τ ω).untopD 0) ω
    P.real {ω | X_τ ω = s.coord (-L / 2) (L / 2)} = decoupledDirichletMode D L 0 s x0 := by
  intro X τ X_τ
  obtain ⟨_, _, _, _, _, hXτ_meas⟩ := brownianIntervalProcess_exit_setup hB hcont x0 D L
  have hs_meas : MeasurableSet {ω | X_τ ω = s.coord (-L / 2) (L / 2)} :=
    hXτ_meas (measurableSet_singleton _)
  have hlap := integral_exit_exp_neg_mul_firstExitTime_brownianIntervalProcess hB hcont hD hL hx0
    (lam := 0) le_rfl s
  simp only [neg_zero, zero_mul, Real.exp_zero] at hlap
  have heq : (fun ω ↦ if X_τ ω = s.coord (-L / 2) (L / 2) then (1 : ℝ) else 0) =
      {ω | X_τ ω = s.coord (-L / 2) (L / 2)}.indicator (fun _ ↦ (1 : ℝ)) := funext fun ω ↦ by
    simp [Set.indicator_apply]
  rw [heq, integral_indicator_const (1 : ℝ) hs_meas, smul_eq_mul, mul_one] at hlap
  exact hlap

end BrownianLaplaceBridge

end Papers.arxiv_2508_07386

end
