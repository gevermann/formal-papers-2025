module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.AuxGrowth

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Stationary Radius `R_s(K)`, `(4.19)`–`(4.22)`, and Necrotic Steady State

Formalizes the asymptotic limits `(4.19)` for `auxEta` and `auxGrowthFunc`, the unique auxiliary
stationary radius `auxStationaryRadius` (`R_s(K)`), strict monotonicity and continuity in `K`, the
derivative formula `(4.20)` with Erratum 5 (`errata_eq4_20_counterexample`), existence and
uniqueness of the necrotic stationary solution `(σ_nec, ρ_nec, R_nec)` of `(4.1)`, the
convergence `(4.21)`–`(4.22)` as `K → 0⁺`, and the uniform piecewise `shellIVP` stability lemma
`shellIVP_piecewise_close_uniform` for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 4 (`(4.19)`–`(4.22)`, necrotic `(4.1)`).

## Formalization Notes

- At `K = 0`, `(4.20)` claims `d R_s / d K < 0`; by Erratum 5, the right derivative satisfies
  `R_s'(0⁺) = -∂_K⁺ F(R_nec, 0) / ∂_R F(R_nec, 0)`, which is `< 0` when `0 < g(σ̂) + ν` and `= 0`
  when `g(σ̂) + ν = 0` (`eq4_20`, `errata_eq4_20_counterexample`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Asymptotic Limits `(4.19)` and Auxiliary Stationary Radius `R_s(K)` -/

/-- Asymptotic ratio limit `(4.19)_1`: `lim_{R → +∞} η(R, K) = 1` for `K ∈ [0, f(σ̂) / 3)`. -/
theorem tendsto_auxEta_atTop {f : ℝ → ℝ} {σ₀ σHat σBar K : ℝ} (hf : IsConsumptionRate f σ₀)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) (hK0 : 0 ≤ K)
    (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    Tendsto (fun R ↦ auxEta f σ₀ σHat σBar R K) atTop (𝓝 1) := by
  simp_rw [auxEta_def]
  have hmono := (aux_R_variation hf h0Hat hHatBar hK0 hK_lt).1
  simp_rw [auxRadius_def] at hmono
  exact tendsto_shootEta_atTop hf h0Hat hHatBar (fun _ hρ ↦ mul_nonneg hK0 hρ)
    (continuous_const.mul continuous_id).continuousOn hmono

/-- Asymptotic growth limit `(4.19)_2`: `lim_{R → +∞} F(R, K) = -(ν / 3)` for
`K ∈ [0, f(σ̂) / 3)`. -/
theorem tendsto_auxGrowthFunc_atTop {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    Tendsto (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) atTop (𝓝 (-(ν / 3))) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  set η : ℝ → ℝ := fun R ↦ auxEta f σ₀ σHat σBar R K
  set M := max (|g σHat|) (|g σBar|) + 1
  have hη_lim := tendsto_auxEta_atTop (σBar := σBar) hf h0Hat hHatBar hK0 hK_lt
  have h_lim : Tendsto (fun R ↦ M * (1 - (η R) ^ 3) / 3) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.sub (hη_lim.pow 3)).const_mul M).div_const 3 :
      Tendsto (fun R ↦ M * (1 - (η R) ^ 3) / 3) atTop (𝓝 (M * (1 - 1 ^ 3) / 3)))
  have h_cube : Tendsto (fun R ↦ -(ν / 3) * (η R) ^ 3) atTop (𝓝 (-(ν / 3))) := by
    simpa using (tendsto_const_nhds.mul (hη_lim.pow 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_cube.sub h_lim)
    (by simpa using h_cube.add h_lim) ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop Rc] with R hR
    have hη := auxEta_mem_Ioo hf h0Hat hHatBar hK0 hK_lt hR
    have h_int_abs :
        |∫ s in (η R)..1, g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2| ≤
          M * (1 - (η R) ^ 3) / 3 := by
      have hu_cont : ContinuousOn (auxScaledProfile f σ₀ σHat σBar R K) (Icc (η R) 1) :=
        (auxScaledProfile_ode_and_bc hf h0Hat hHatBar hR hK0 hK_lt).2.1.continuousOn.mono
          Icc_subset_Ici_self
      have hc : ContinuousOn (fun s ↦ |g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2|)
          (Icc (η R) 1) :=
        ((hA2.contDiffOn_g.continuousOn.comp hu_cont fun s hs ↦
          h0Hat.le.trans (auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK0 hK_lt hR.le hs.1)).mul
          (continuousOn_id.pow 2)).abs
      refine (intervalIntegral.abs_integral_le_integral_abs hη.2.le).trans ?_
      have hm := intervalIntegral.integral_mono_on hη.2.le
        (hc.intervalIntegrable_of_Icc hη.2.le)
        (((continuous_pow 2).intervalIntegrable (μ := volume) (η R) 1).const_mul M) fun s hs ↦ by
          have hge := auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK0 hK_lt hR.le hs.1
          have hle : auxScaledProfile f σ₀ σHat σBar R K s ≤ σBar := by
            calc auxScaledProfile f σ₀ σHat σBar R K s
                ≤ auxScaledProfile f σ₀ σHat σBar R K 1 :=
                  (strictMonoOn_auxScaledProfile_s hf h0Hat hHatBar hK0 hK_lt hR.le).monotoneOn
                    hs (right_mem_Icc.mpr hη.2.le) hs.2
              _ = σBar := auxScaledProfile_at_one hf h0Hat hHatBar hK0 hK_lt hR.le
          have _ := hA2.strictMonoOn_g.monotoneOn h0Hat.le (h0Hat.le.trans hge) hge
          have _ := hA2.strictMonoOn_g.monotoneOn (h0Hat.le.trans hge)
            (h0Hat.le.trans hHatBar.le) hle
          have hga : |g (auxScaledProfile f σ₀ σHat σBar R K s)| ≤ M := abs_le.mpr
            ⟨by linarith [neg_abs_le (g σHat), le_max_left (|g σHat|) (|g σBar|)],
             by linarith [le_abs_self (g σBar), le_max_right (|g σHat|) (|g σBar|)]⟩
          rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
          exact mul_le_mul_of_nonneg_right hga (sq_nonneg s)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hm
      exact hm.trans_eq (by ring)
    rw [auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar hR.le]
    rcases abs_le.mp h_int_abs with ⟨h1, h2⟩; linarith

/-- Canonical auxiliary stationary radius `R_s(K)` solving `F(R, K) = 0` on `[R_c, +∞)`. -/
noncomputable def auxStationaryRadius (f g : ℝ → ℝ) (σ₀ σHat σBar ν K : ℝ) : ℝ :=
  sInf {R ∈ Ici (criticalRadius f σ₀ σHat σBar) | auxGrowthFunc f g σ₀ σHat σBar ν R K ≤ 0}

/-- Definitional unfolding of `auxStationaryRadius`. -/
theorem auxStationaryRadius_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν K : ℝ) :
    auxStationaryRadius f g σ₀ σHat σBar ν K =
      sInf {R ∈ Ici (criticalRadius f σ₀ σHat σBar) | auxGrowthFunc f g σ₀ σHat σBar ν R K ≤ 0} :=
  by rfl

private lemma hat_lt_bar_of_star {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    σ₀ < σHat ∧ σHat < σTilde ∧ σHat < σBar :=
  ⟨hA3.sigma0_lt_sigmaQ, hA3.sigmaQ_lt_sigmaTilde,
    hA3.sigmaQ_lt_sigmaTilde.trans
      ((sigmaTilde_lt_criticalNutrient hf hA2 hA3.sigma0_lt_sigmaQ
        hA3.sigmaQ_lt_sigmaTilde).trans h_star)⟩

/-- Unique root property for `auxStationaryRadius`: under `(A1)`–`(A3)` and `σ^* < σ̄`,
for every `K ∈ [0, f(σ̂) / 3)`, `R_c < R_s(K)` and `F(R_s(K), K) = 0`. -/
theorem auxStationaryRadius_root {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    criticalRadius f σ₀ σHat σBar < auxStationaryRadius f g σ₀ σHat σBar ν K ∧
      auxGrowthFunc f g σ₀ σHat σBar ν (auxStationaryRadius f g σ₀ σHat σBar ν K) K = 0 := by
  obtain ⟨h0Hat, hHatTilde, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  set Rc := criticalRadius f σ₀ σHat σBar
  have hF_Rc : 0 < auxGrowthFunc f g σ₀ σHat σBar ν Rc K :=
    auxGrowthFunc_pos_at_criticalRadius g ν K hf hA2 h0Hat hHatTilde h_star
  have h_lim := tendsto_auxGrowthFunc_atTop g (ν := ν) hf hA2 h0Hat hHatBar hK0 hK_lt
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((h_lim.eventually (Iio_mem_nhds
    (by linarith [hA3.nu_pos] : -(ν / 3) < 0))).and (eventually_gt_atTop Rc))
  set b := max M₀ (Rc + 1)
  have hb_lt : Rc < b := (lt_add_one Rc).trans_le (le_max_right M₀ _)
  have hFb : auxGrowthFunc f g σ₀ σHat σBar ν b K < 0 := (hM₀ b (le_max_left _ _)).1
  obtain ⟨Rs, hRs, hFRs⟩ := intermediate_value_Icc' hb_lt.le
    ((continuousOn_auxGrowthFunc_R g hf hA2 h0Hat hHatBar hK0 hK_lt).mono Icc_subset_Ici_self)
    ⟨hFb.le, hF_Rc.le⟩
  have hanti := strictAntiOn_auxGrowthFunc_R g (ν := ν) hf hA2 h0Hat hHatBar
    hA3.g_sigmaQ_add_nu_nonneg hK0 hK_lt
  have hsInf : auxStationaryRadius f g σ₀ σHat σBar ν K = Rs := by
    rw [auxStationaryRadius_def]
    refine le_antisymm (csInf_le ⟨Rc, fun _ h ↦ h.1⟩ ⟨hRs.1, hFRs.le⟩)
      (le_csInf ⟨Rs, hRs.1, hFRs.le⟩ fun R hR ↦ not_lt.mp fun hlt ↦ ?_)
    have := hanti hR.1 hRs.1 hlt
    linarith [hR.2]
  have hRc_lt : Rc < Rs := lt_of_le_of_ne hRs.1 fun h ↦ by linarith [h ▸ hFRs, hF_Rc]
  exact ⟨hsInf ▸ hRc_lt, hsInf ▸ hFRs⟩

/-- Uniqueness of the root `R_s(K)` in `[R_c, +∞)`. -/
theorem eq_auxStationaryRadius_of_eq {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν K R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R)
    (hF : auxGrowthFunc f g σ₀ σHat σBar ν R K = 0) :
    R = auxStationaryRadius f g σ₀ σHat σBar ν K := by
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  obtain ⟨hRs_gt, hFRs⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK0 hK_lt
  have hanti := strictAntiOn_auxGrowthFunc_R g (ν := ν) hf hA2 h0Hat hHatBar
    hA3.g_sigmaQ_add_nu_nonneg hK0 hK_lt
  exact hanti.injOn hR hRs_gt.le (hF.trans hFRs.symm)

/-- Comparison `R < R_s(K) ↔ 0 < F(R, K)` for `R ≥ R_c`. -/
theorem auxStationaryRadius_lt_iff {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν K R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    R < auxStationaryRadius f g σ₀ σHat σBar ν K ↔
      0 < auxGrowthFunc f g σ₀ σHat σBar ν R K := by
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  obtain ⟨hRs_gt, hFRs⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK0 hK_lt
  have hanti := strictAntiOn_auxGrowthFunc_R g (ν := ν) hf hA2 h0Hat hHatBar
    hA3.g_sigmaQ_add_nu_nonneg hK0 hK_lt
  exact ⟨fun hlt ↦ hFRs ▸ hanti hR hRs_gt.le hlt, fun hpos ↦ by
    by_contra hle; push Not at hle; linarith [hanti.antitoneOn hRs_gt.le hR hle]⟩

/-- Comparison `R_s(K) < R ↔ F(R, K) < 0` for `R ≥ R_c`. -/
theorem lt_auxStationaryRadius_iff {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν K R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    auxStationaryRadius f g σ₀ σHat σBar ν K < R ↔
      auxGrowthFunc f g σ₀ σHat σBar ν R K < 0 := by
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  obtain ⟨hRs_gt, hFRs⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK0 hK_lt
  have hanti := strictAntiOn_auxGrowthFunc_R g (ν := ν) hf hA2 h0Hat hHatBar
    hA3.g_sigmaQ_add_nu_nonneg hK0 hK_lt
  exact ⟨fun hgt ↦ hFRs ▸ hanti hRs_gt.le hR hgt, fun hneg ↦ by
    by_contra hle; push Not at hle; linarith [hanti.antitoneOn hR hRs_gt.le hle]⟩

/-- Strict decrease of `K ↦ R_s(K)` on `[0, f(σ̂) / 3)`. -/
theorem strictAntiOn_auxStationaryRadius {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    StrictAntiOn (fun K ↦ auxStationaryRadius f g σ₀ σHat σBar ν K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  intro K₁ hK₁ K₂ hK₂ h12
  obtain ⟨hR₁_gt, hFR₁⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK₁.1 hK₁.2
  have hantiK := strictAntiOn_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar
    hA3.g_sigmaQ_add_nu_nonneg hR₁_gt
  have hF_neg : auxGrowthFunc f g σ₀ σHat σBar ν (auxStationaryRadius f g σ₀ σHat σBar ν K₁) K₂ <
      0 :=
    hFR₁ ▸ hantiK hK₁ hK₂ h12
  exact (lt_auxStationaryRadius_iff hf hA2 hA3 h_star hK₂.1 hK₂.2 hR₁_gt.le).mpr hF_neg

/-- Continuity of `K ↦ R_s(K)` on `[0, f(σ̂) / 3)`. -/
theorem continuousOn_auxStationaryRadius {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    ContinuousOn (fun K ↦ auxStationaryRadius f g σ₀ σHat σBar ν K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  set Rc := criticalRadius f σ₀ σHat σBar
  intro K₀ hK₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨hR₀_gt, _⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK₀.1 hK₀.2
  set R₀ := auxStationaryRadius f g σ₀ σHat σBar ν K₀
  set δ := min (ε / 2) ((R₀ - Rc) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hR₀_gt))
  set R₁ := R₀ - δ
  set R₂ := R₀ + δ
  have hR₁_gt : Rc < R₁ := by dsimp [R₁, δ]; linarith [min_le_right (ε / 2) ((R₀ - Rc) / 2)]
  have hR₂_gt : Rc < R₂ := by linarith [hR₀_gt]
  have hF₁ : 0 < auxGrowthFunc f g σ₀ σHat σBar ν R₁ K₀ :=
    (auxStationaryRadius_lt_iff hf hA2 hA3 h_star hK₀.1 hK₀.2 hR₁_gt.le).mp
      (by dsimp [R₁]; linarith)
  have hF₂ : auxGrowthFunc f g σ₀ σHat σBar ν R₂ K₀ < 0 :=
    (lt_auxStationaryRadius_iff hf hA2 hA3 h_star hK₀.1 hK₀.2 hR₂_gt.le).mp
      (by dsimp [R₂]; linarith)
  obtain ⟨γ₁, hγ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar hR₁_gt K₀ hK₀)
    (auxGrowthFunc f g σ₀ σHat σBar ν R₁ K₀) hF₁
  obtain ⟨γ₂, hγ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar hR₂_gt K₀ hK₀)
    (-auxGrowthFunc f g σ₀ σHat σBar ν R₂ K₀) (neg_pos.mpr hF₂)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun K hK hdist ↦ ?_⟩
  have hF₁K : 0 < auxGrowthFunc f g σ₀ σHat σBar ν R₁ K := by
    have h1 := hb₁ hK (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hF₂K : auxGrowthFunc f g σ₀ σHat σBar ν R₂ K < 0 := by
    have h2 := hb₂ hK (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h2; linarith [(abs_lt.mp h2).2]
  have hlo := (auxStationaryRadius_lt_iff hf hA2 hA3 h_star hK.1 hK.2 hR₁_gt.le).mpr hF₁K
  have hhi := (lt_auxStationaryRadius_iff hf hA2 hA3 h_star hK.1 hK.2 hR₂_gt.le).mpr hF₂K
  rw [Real.dist_eq, abs_lt]
  refine ⟨by dsimp [R₁, δ] at hlo; linarith [min_le_left (ε / 2) ((R₀ - Rc) / 2)],
    by dsimp [R₂, δ] at hhi; linarith [min_le_left (ε / 2) ((R₀ - Rc) / 2)]⟩

/-! ### 2. Differentiability, `(4.20)`, and Erratum 5 Counterexample -/

/-- Implicit differentiation formula for `K ↦ R_s(K)` on `[0, f(σ̂) / 3)`:
`HasDerivWithinAt R_s (-∂_K F(R_s(K₀), K₀) / ∂_R F(R_s(K₀), K₀)) (Ici 0) K₀`. -/
theorem hasDerivWithinAt_auxStationaryRadius {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar)
    (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    let Rs := auxStationaryRadius f g σ₀ σHat σBar ν
    let R₀ := Rs K₀
    let dK := derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) K₀
    let dR := deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K₀) R₀
    HasDerivWithinAt Rs (-dK / dR) (Ici 0) K₀ := by
  dsimp only
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  set Rc := criticalRadius f σ₀ σHat σBar
  set Rs := auxStationaryRadius f g σ₀ σHat σBar ν
  set R₀ := Rs K₀
  set dK := derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) K₀
  set dR := deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K₀) R₀
  obtain ⟨hR₀_gt, hFR₀⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK₀.1 hK₀.2
  have hdR_neg : dR < 0 :=
    deriv_auxGrowthFunc_R_neg g (ν := ν) hf hA2 h0Hat hHatBar hA3.g_sigmaQ_add_nu_nonneg hK₀.1
      hK₀.2 hR₀_gt
  have hdR_sq : 0 < dR ^ 2 := sq_pos_of_ne_zero hdR_neg.ne
  have hdK_spec := hasDerivWithinAt_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar hR₀_gt hK₀
  have hdK_dw : HasDerivWithinAt (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) dK (Ici 0) K₀ := by
    dsimp only [R₀, dK]
    rw [hdK_spec.2.1]
    exact hdK_spec.1
  have hdK_sl := hasDerivWithinAt_iff_tendsto_slope.mp hdK_dw
  have hcont_dR := (continuousOn_auxGrowthFunc_and_deriv_R_prod g (ν := ν) hf hA2 h0Hat hHatBar).2
    (R₀, K₀) ⟨hR₀_gt, hK₀⟩
  have hcont_Rs := continuousOn_auxStationaryRadius hf hA2 hA3 h_star K₀ hK₀
  have hanti_Rs := strictAntiOn_auxStationaryRadius hf hA2 hA3 h_star
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η_b : ℝ := min (|dR| / 2) (ε * dR ^ 2 / (4 * (|dK| + 1)))
  have hη_b : 0 < η_b := lt_min (half_pos (abs_pos.mpr hdR_neg.ne)) (by positivity)
  set η_a : ℝ := ε * dR ^ 2 / (4 * (|dR| + 1))
  have hη_a : 0 < η_a := by positivity
  obtain ⟨δ_dR, hδ_dR, hb_dR⟩ := Metric.continuousWithinAt_iff.mp hcont_dR η_b hη_b
  obtain ⟨δ_Rs, hδ_Rs, hb_Rs⟩ := Metric.continuousWithinAt_iff.mp hcont_Rs δ_dR hδ_dR
  obtain ⟨δ_dK, hδ_dK, hb_dK⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdK_sl η_a hη_a
  set δ : ℝ := min ((1 / 3 : ℝ) * f σHat - K₀) (min δ_dR (min δ_Rs δ_dK))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hK₀.2) (lt_min hδ_dR (lt_min hδ_Rs hδ_dK))
  refine ⟨δ, hδ, fun K hK hdist ↦ ?_⟩
  have hK0 : 0 ≤ K := hK.1
  have hKne : K ≠ K₀ := hK.2
  have hK_lt : K < (1 / 3 : ℝ) * f σHat := by
    have h1 : |K - K₀| < (1 / 3 : ℝ) * f σHat - K₀ :=
      (Real.dist_eq K K₀ ▸ hdist).trans_le (min_le_left _ _)
    linarith [(abs_lt.mp h1).2]
  have hK_mem : K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hK0, hK_lt⟩
  obtain ⟨hRK_gt, hFRK⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK0 hK_lt
  have hR_ne : Rs K ≠ R₀ := fun h ↦ hKne (hanti_Rs.injOn hK_mem hK₀ h)
  have h_mvt : ∃ ξ > Rc, |ξ - R₀| ≤ |Rs K - R₀| ∧
      deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) ξ * (Rs K - R₀) =
        -(auxGrowthFunc f g σ₀ σHat σBar ν R₀ K - auxGrowthFunc f g σ₀ σHat σBar ν R₀ K₀) := by
    have hc1 := contDiffOn_auxGrowthFunc_R g (ν := ν) hf hA2 h0Hat hHatBar hK0 hK_lt
    rcases lt_or_gt_of_ne hR_ne with hlt | hgt
    · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
        hlt (hc1.continuousOn.mono fun _ hx ↦ hRK_gt.trans_le hx.1)
        ((hc1.differentiableOn one_ne_zero).mono fun _ hx ↦ hRK_gt.trans hx.1)
      refine ⟨ξ, hRK_gt.trans hξ.1, ?_, ?_⟩
      · rw [abs_of_neg (sub_neg.mpr hξ.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hξ.1]
      · rw [hsl, hFR₀, hFRK]; field_simp [sub_ne_zero.mpr hlt.ne']; ring
    · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
        hgt (hc1.continuousOn.mono fun _ hx ↦ hR₀_gt.trans_le hx.1)
        ((hc1.differentiableOn one_ne_zero).mono fun _ hx ↦ hR₀_gt.trans hx.1)
      refine ⟨ξ, hR₀_gt.trans hξ.1, ?_, ?_⟩
      · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hξ.2]
      · rw [hsl, hFR₀, hFRK]; field_simp [sub_ne_zero.mpr hgt.ne']; ring
  obtain ⟨ξ, hξ_gt, hξ_dist, hξ_eq⟩ := h_mvt
  have hK_dR : dist K K₀ < δ_dR := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hK_Rs : dist K K₀ < δ_Rs :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hK_dK : dist K K₀ < δ_dK :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hRs_dR : |Rs K - R₀| < δ_dR := by simpa [Real.dist_eq] using hb_Rs hK_mem hK_Rs
  have h_prod_dist : dist (ξ, K) (R₀, K₀) < δ_dR := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hξ_dist.trans_lt hRs_dR) (Real.dist_eq K K₀ ▸ hK_dR)
  set b := deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) ξ
  set a := slope (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K') K₀ K
  have hξ_mem : (ξ, K) ∈ Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat) :=
    ⟨hξ_gt, hK_mem⟩
  have hb_dist : |b - dR| < η_b := by simpa [Real.dist_eq] using hb_dR hξ_mem h_prod_dist
  have ha_dist : |a - dK| < η_a := by simpa [Real.dist_eq] using hb_dK hK hK_dK
  have hb_lt_half : |b - dR| < |dR| / 2 := hb_dist.trans_le (min_le_left _ _)
  have hb_abs_gt : |dR| / 2 < |b| := by
    have h1 := abs_sub_abs_le_abs_sub dR b
    rw [abs_sub_comm] at h1
    linarith
  have hb_ne : b ≠ 0 := abs_pos.mp (by linarith [abs_pos.mpr hdR_neg.ne])
  have hsl_eq : slope Rs K₀ K = -a / b := by
    have h1 : b * ((Rs K - R₀) / (K - K₀)) = -((auxGrowthFunc f g σ₀ σHat σBar ν R₀ K -
        auxGrowthFunc f g σ₀ σHat σBar ν R₀ K₀) / (K - K₀)) := by
      calc b * ((Rs K - R₀) / (K - K₀)) = (b * (Rs K - R₀)) / (K - K₀) := by ring
        _ = -(auxGrowthFunc f g σ₀ σHat σBar ν R₀ K -
            auxGrowthFunc f g σ₀ σHat σBar ν R₀ K₀) / (K - K₀) := by rw [hξ_eq]
        _ = -((auxGrowthFunc f g σ₀ σHat σBar ν R₀ K -
            auxGrowthFunc f g σ₀ σHat σBar ν R₀ K₀) / (K - K₀)) := by ring
    have ha_eq : a = (auxGrowthFunc f g σ₀ σHat σBar ν R₀ K -
        auxGrowthFunc f g σ₀ σHat σBar ν R₀ K₀) / (K - K₀) := slope_def_field _ _ _
    rw [slope_def_field, ha_eq]
    dsimp only [R₀] at h1
    field_simp [hb_ne] at h1 ⊢
    linarith
  rw [Real.dist_eq, hsl_eq]
  have hdiff : -a / b - -dK / dR = (dK * (b - dR) + dR * (dK - a)) / (b * dR) := by
    field_simp [hb_ne, hdR_neg.ne]; ring
  rw [hdiff, abs_div, abs_mul]
  have ht1 : |dK| * |b - dR| < ε * dR ^ 2 / 4 := by
    have h_le := mul_le_mul_of_nonneg_left
      (hb_dist.trans_le (min_le_right _ _)).le (abs_nonneg dK)
    have h_lt : |dK| * (ε * dR ^ 2 / (4 * (|dK| + 1))) <
        (|dK| + 1) * (ε * dR ^ 2 / (4 * (|dK| + 1))) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    have h_eq : (|dK| + 1) * (ε * dR ^ 2 / (4 * (|dK| + 1))) = ε * dR ^ 2 / 4 := by
      field_simp [show |dK| + 1 ≠ 0 by positivity]
    exact (h_le.trans_lt h_lt).trans_eq h_eq
  have ht2 : |dR| * |dK - a| < ε * dR ^ 2 / 4 := by
    rw [abs_sub_comm]
    have h_le := mul_le_mul_of_nonneg_left ha_dist.le (abs_nonneg dR)
    have h_lt : |dR| * (ε * dR ^ 2 / (4 * (|dR| + 1))) <
        (|dR| + 1) * (ε * dR ^ 2 / (4 * (|dR| + 1))) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    have h_eq : (|dR| + 1) * (ε * dR ^ 2 / (4 * (|dR| + 1))) = ε * dR ^ 2 / 4 := by
      field_simp [show |dR| + 1 ≠ 0 by positivity]
    exact (h_le.trans_lt h_lt).trans_eq h_eq
  have hnum : |dK * (b - dR) + dR * (dK - a)| < ε * dR ^ 2 / 2 := by
    calc |dK * (b - dR) + dR * (dK - a)| ≤ |dK * (b - dR)| + |dR * (dK - a)| := abs_add_le _ _
      _ = |dK| * |b - dR| + |dR| * |dK - a| := by rw [abs_mul, abs_mul]
      _ < ε * dR ^ 2 / 4 + ε * dR ^ 2 / 4 := add_lt_add ht1 ht2
      _ = ε * dR ^ 2 / 2 := by ring
  have hden : dR ^ 2 / 2 < |b| * |dR| := by
    have h1 := mul_lt_mul_of_pos_right hb_abs_gt (abs_pos.mpr hdR_neg.ne)
    rwa [div_mul_eq_mul_div, ← sq, sq_abs] at h1
  rw [div_lt_iff₀ (mul_pos (abs_pos.mpr hb_ne) (abs_pos.mpr hdR_neg.ne))]
  exact hnum.trans (by nlinarith)

/-- Equation `(4.20)` (sharp form): for `K₀ ∈ (0, f(σ̂) / 3)`, `R_s` is differentiable at `K₀` with
`R_s'(K₀) < 0`. At `K₀ = 0`, the right derivative equals
`-(g(σ̂) + ν) η(R_nec, 0)³ / (f(σ̂) · |∂_R F(R_nec, 0)|)`, which is `< 0` iff `0 < g(σ̂) + ν` and
`= 0` when `g(σ̂) + ν = 0` (Erratum 5). -/
theorem eq4_20 {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σHat σTilde ν)
    (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    let Rs := auxStationaryRadius f g σ₀ σHat σBar ν
    let Rc := criticalRadius f σ₀ σHat σBar
    (∀ K₀ ∈ Ioo 0 ((1 / 3 : ℝ) * f σHat),
      HasDerivAt Rs (deriv Rs K₀) K₀ ∧ deriv Rs K₀ < 0) ∧
    (derivWithin Rs (Ici 0) 0 =
        (((g σHat + ν) * (auxEta f σ₀ σHat σBar (Rs 0) 0) ^ 3 / f σHat) /
          deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R 0) (Rs 0)) ∧
      (0 < g σHat + ν → derivWithin Rs (Ici 0) 0 < 0) ∧
      (g σHat + ν = 0 → derivWithin Rs (Ici 0) 0 = 0)) ∧
    (∀ K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat), Rc < Rs K) := by
  dsimp only
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  refine ⟨fun K₀ hK₀ ↦ ?_, ?_, fun K hK ↦ (auxStationaryRadius_root hf hA2 hA3 h_star hK.1 hK.2).1⟩
  · have hK_mem : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hK₀.1.le, hK₀.2⟩
    have hdw := hasDerivWithinAt_auxStationaryRadius hf hA2 hA3 h_star hK_mem
    have hda := hdw.hasDerivAt (Ici_mem_nhds hK₀.1)
    obtain ⟨hR₀_gt, _⟩ := auxStationaryRadius_root hf hA2 hA3 h_star hK_mem.1 hK_mem.2
    have hdK_neg := (derivWithin_auxGrowthFunc_K_neg_of_pos g (ν := ν) hf hA2 h0Hat hHatBar
      hA3.g_sigmaQ_add_nu_nonneg hR₀_gt hK₀).1
    have hdR_neg := deriv_auxGrowthFunc_R_neg g (ν := ν) hf hA2 h0Hat hHatBar
      hA3.g_sigmaQ_add_nu_nonneg hK_mem.1 hK_mem.2 hR₀_gt
    have hval : deriv (auxStationaryRadius f g σ₀ σHat σBar ν) K₀ =
        -(derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν
          (auxStationaryRadius f g σ₀ σHat σBar ν K₀) K) (Ici 0) K₀) /
        deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K₀)
          (auxStationaryRadius f g σ₀ σHat σBar ν K₀) := hda.deriv
    refine ⟨hda.congr_deriv hval.symm, ?_⟩
    rw [hval]
    exact div_neg_of_pos_of_neg (neg_pos.mpr hdK_neg) hdR_neg
  · have hf_pos := hf.pos h0Hat
    have h0_mem : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨le_rfl, by positivity⟩
    have hdw := hasDerivWithinAt_auxStationaryRadius hf hA2 hA3 h_star h0_mem
    obtain ⟨hR₀_gt, _⟩ := auxStationaryRadius_root hf hA2 hA3 h_star le_rfl h0_mem.2
    have hdK0 := derivWithin_auxGrowthFunc_K_zero g (ν := ν) hf hA2 h0Hat hHatBar hR₀_gt
    have hdR_neg := deriv_auxGrowthFunc_R_neg g (ν := ν) hf hA2 h0Hat hHatBar
      hA3.g_sigmaQ_add_nu_nonneg le_rfl h0_mem.2 hR₀_gt
    have heq : derivWithin (auxStationaryRadius f g σ₀ σHat σBar ν) (Ici 0) 0 =
        ((g σHat + ν) * (auxEta f σ₀ σHat σBar
          (auxStationaryRadius f g σ₀ σHat σBar ν 0) 0) ^ 3 / f σHat) /
          deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R 0)
            (auxStationaryRadius f g σ₀ σHat σBar ν 0) := by
      rw [hdw.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), hdK0, neg_neg]
    refine ⟨heq, fun hpos ↦ ?_, fun hzero ↦ ?_⟩
    · rw [heq]
      have hη_pos := (auxEta_mem_Ioo hf h0Hat hHatBar le_rfl h0_mem.2 hR₀_gt).1
      exact div_neg_of_pos_of_neg (by positivity) hdR_neg
    · rw [heq, hzero]; simp

/-- Concrete non-vacuous counterexample for Erratum 5 on `(4.20)` at `K = 0`:
under `(A1)`–`(A3)` and `σ^* < σ̄`, taking `f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`,
`σ₀ = 0`, `σ̂ = 1`, `σ̃ = 2`, `ν = 1`, and `σ̄ = shellSolZero f 0 1 8`, we have `g(σ̂) + ν = 0` and
`derivWithin (auxStationaryRadius f g σ₀ σHat σBar ν) (Ici 0) 0 = 0`, refuting strict
negativity `{dR_s}/{dK}(0) < 0` in `(4.20)`. -/
theorem errata_eq4_20_counterexample :
    let f := linearConsumption 1 0
    let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2
    let σ₀ : ℝ := 0; let σHat : ℝ := 1; let σTilde : ℝ := 2; let ν : ℝ := 1
    let σBar := shellSolZero f σ₀ σHat 8
    ConditionA1 f h σ₀ σHat ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σHat σTilde ν ∧
      criticalNutrient f g σ₀ σHat < σBar ∧
      derivWithin (auxStationaryRadius f g σ₀ σHat σBar ν) (Ici 0) 0 = 0 := by
  dsimp only
  let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
  let g := linearProliferation 1 2; let σBar := shellSolZero f 0 1 8
  have hA1 : ConditionA1 f h 0 1 := conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 g 0 2 := conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 g 0 1 2 1 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_star : criticalNutrient f g 0 1 < σBar := linear_eight_gt_criticalNutrient
  have heq0 := (eq4_20 hA1.isConsumptionRate_f hA2 hA3 h_star).2.1.2.2
    (by simp [g, linearProliferation_apply]; norm_num)
  exact ⟨hA1, hA2, hA3, h_star, heq0⟩

/-! ### 3. Necrotic Stationary Solution `(σ_nec, ρ_nec, R_nec)` and `(4.21)`–`(4.22)` -/

/-- Auxiliary stationary core radius `ρ_s(K) = ρ(R_s(K), K)`. -/
noncomputable def auxStationaryCoreRadius (f g : ℝ → ℝ) (σ₀ σHat σBar ν K : ℝ) : ℝ :=
  auxCoreRadius f σ₀ σHat σBar (auxStationaryRadius f g σ₀ σHat σBar ν K) K

/-- Definitional unfolding of `auxStationaryCoreRadius`. -/
theorem auxStationaryCoreRadius_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν K : ℝ) :
    auxStationaryCoreRadius f g σ₀ σHat σBar ν K =
      auxCoreRadius f σ₀ σHat σBar (auxStationaryRadius f g σ₀ σHat σBar ν K) K := by rfl

/-- Auxiliary stationary nutrient profile `σ_s(·, K)` extended by `σ̂` on `[0, ρ_s(K)]` and
equal to `σ(·, ρ_s(K), K)` on `(ρ_s(K), +∞)`. -/
noncomputable def auxStationaryProfile (f g : ℝ → ℝ) (σ₀ σHat σBar ν K r : ℝ) : ℝ :=
  if r ≤ auxStationaryCoreRadius f g σ₀ σHat σBar ν K then σHat
  else auxProfile f σ₀ σHat (auxStationaryCoreRadius f g σ₀ σHat σBar ν K) K r

/-- Definitional unfolding of `auxStationaryProfile`. -/
theorem auxStationaryProfile_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν K r : ℝ) :
    auxStationaryProfile f g σ₀ σHat σBar ν K r =
      if r ≤ auxStationaryCoreRadius f g σ₀ σHat σBar ν K then σHat
      else auxProfile f σ₀ σHat (auxStationaryCoreRadius f g σ₀ σHat σBar ν K) K r := by rfl

/-- Stationary outer radius `R_nec = R_s(0)` of the necrotic tumor model `(4.1)`. -/
noncomputable def necroticStationaryRadius (f g : ℝ → ℝ) (σ₀ σHat σBar ν : ℝ) : ℝ :=
  auxStationaryRadius f g σ₀ σHat σBar ν 0

/-- Definitional unfolding of `necroticStationaryRadius`. -/
theorem necroticStationaryRadius_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν : ℝ) :
    necroticStationaryRadius f g σ₀ σHat σBar ν =
      auxStationaryRadius f g σ₀ σHat σBar ν 0 := by rfl

/-- Stationary necrotic core radius `ρ_nec = ρ_s(0)` of the necrotic tumor model `(4.1)`. -/
noncomputable def necroticStationaryCoreRadius (f g : ℝ → ℝ) (σ₀ σHat σBar ν : ℝ) : ℝ :=
  auxStationaryCoreRadius f g σ₀ σHat σBar ν 0

/-- Definitional unfolding of `necroticStationaryCoreRadius`. -/
theorem necroticStationaryCoreRadius_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν : ℝ) :
    necroticStationaryCoreRadius f g σ₀ σHat σBar ν =
      auxStationaryCoreRadius f g σ₀ σHat σBar ν 0 := by rfl

/-- Stationary nutrient profile `σ_nec` of the necrotic tumor model `(4.1)`. -/
noncomputable def necroticStationaryProfile (f g : ℝ → ℝ) (σ₀ σHat σBar ν r : ℝ) : ℝ :=
  necroticLayerProfile f σ₀ σHat (necroticStationaryCoreRadius f g σ₀ σHat σBar ν) r

/-- Definitional unfolding of `necroticStationaryProfile`. -/
theorem necroticStationaryProfile_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν r : ℝ) :
    necroticStationaryProfile f g σ₀ σHat σBar ν r =
      necroticLayerProfile f σ₀ σHat (necroticStationaryCoreRadius f g σ₀ σHat σBar ν) r := by
  rfl

/-- At `K = 0`, `auxStationaryProfile` coincides everywhere with `necroticStationaryProfile`. -/
theorem auxStationaryProfile_zero_eq (f g : ℝ → ℝ) (σ₀ σHat σBar ν : ℝ) :
    auxStationaryProfile f g σ₀ σHat σBar ν 0 =
      necroticStationaryProfile f g σ₀ σHat σBar ν := by
  ext r
  rw [auxStationaryProfile_def, necroticStationaryProfile_def, necroticLayerProfile_def,
    auxProfile_def, zero_mul, necroticStationaryCoreRadius_def]

/-- Existence and uniqueness of the necrotic stationary solution `(σ_nec, ρ_nec, R_nec)` of
`(4.1)` (`main.tex` L1547–1550, L1832–1837) when `σ^* < σ̄`. -/
theorem necroticStationary_existsUnique {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    let R_nec := necroticStationaryRadius f g σ₀ σHat σBar ν
    let ρ_nec := necroticStationaryCoreRadius f g σ₀ σHat σBar ν
    let σ_nec := necroticStationaryProfile f g σ₀ σHat σBar ν
    0 < ρ_nec ∧ ρ_nec < R_nec ∧ criticalRadius f σ₀ σHat σBar < R_nec ∧
      IsNecroticStationarySol f g σ₀ σHat σBar ν σ_nec ρ_nec R_nec ∧
      ∀ σ' ρ' R', IsNecroticStationarySol f g σ₀ σHat σBar ν σ' ρ' R' →
        R' = R_nec ∧ ρ' = ρ_nec ∧ EqOn σ' σ_nec (Icc 0 R_nec) := by
  dsimp only
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  have hf_pos := hf.pos h0Hat
  have h0_lt : (0 : ℝ) < (1 / 3 : ℝ) * f σHat := by positivity
  obtain ⟨hR_gt, hFR⟩ := auxStationaryRadius_root hf hA2 hA3 h_star le_rfl h0_lt
  set R_nec := necroticStationaryRadius f g σ₀ σHat σBar ν
  set ρ_nec := necroticStationaryCoreRadius f g σ₀ σHat σBar ν
  set σ_nec := necroticStationaryProfile f g σ₀ σHat σBar ν
  have hρ_pos : 0 < ρ_nec := auxCoreRadius_pos_of_gt hf h0Hat hHatBar le_rfl h0_lt hR_gt
  have hρ_lt : ρ_nec < R_nec := auxCoreRadius_lt_self hf h0Hat hHatBar le_rfl h0_lt hR_gt.le
  have hBar_eq : shellIVP f σ₀ σHat ρ_nec 0 R_nec = σBar := by
    have hReq := (auxRadius_auxCoreRadius hf h0Hat hHatBar le_rfl h0_lt hR_gt.le).2
    have hρeq : auxCoreRadius f σ₀ σHat σBar
        (auxStationaryRadius f g σ₀ σHat σBar ν 0) 0 = ρ_nec := rfl
    have hReq' : auxStationaryRadius f g σ₀ σHat σBar ν 0 = R_nec := rfl
    rw [auxRadius_def, zero_mul, hρeq, hReq'] at hReq
    rw [← hReq]
    exact shellIVP_shootRadius hf h0Hat hHatBar hρ_pos.le le_rfl
  have hvol : (∫ r in ρ_nec..R_nec, g (shellIVP f σ₀ σHat ρ_nec 0 r) * r ^ 2) -
      ν / 3 * ρ_nec ^ 3 = 0 := by
    have hR_nec_pos : 0 < R_nec := (criticalRadius_pos hf h0Hat hHatBar).trans hR_gt
    change auxGrowthFunc f g σ₀ σHat σBar ν R_nec 0 = 0 at hFR
    have hρeq : auxCoreRadius f σ₀ σHat σBar R_nec 0 = ρ_nec := rfl
    rw [auxGrowthFunc_def, hρeq] at hFR
    have h0 := (mul_eq_zero.mp hFR).resolve_left (by positivity)
    simpa only [auxProfile_def, zero_mul] using h0
  have hsol_nec : IsNecroticStationarySol f g σ₀ σHat σBar ν σ_nec ρ_nec R_nec := by
    rw [isNecroticStationarySol_iff hf h0Hat]
    refine ⟨hρ_pos, hρ_lt, fun r hr ↦ ?_, fun r hr ↦ ?_, hBar_eq, hvol⟩
    · dsimp only [σ_nec]
      rw [necroticStationaryProfile_def, necroticLayerProfile_def, ite_eq_left hr.2]
    · dsimp only [σ_nec]
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · rw [necroticStationaryProfile_def, necroticLayerProfile_def, ite_eq_left le_rfl,
          shellIVP_at_rho hf σHat hρ_pos.le 0]
      · rw [necroticStationaryProfile_def, necroticLayerProfile_def, ite_eq_right hgt.not_ge]
  refine ⟨hρ_pos, hρ_lt, hR_gt, hsol_nec, fun σ' ρ' R' hsol' ↦ ?_⟩
  rw [isNecroticStationarySol_iff hf h0Hat] at hsol'
  obtain ⟨hρ'0, hρ'R, hcore', hshell', hBar', hvol'⟩ := hsol'
  have hR'_eq : auxRadius f σ₀ σHat σBar ρ' 0 = R' := by
    rw [auxRadius_def, zero_mul]
    exact (eq_shootRadius_of_eq hf h0Hat hHatBar hρ'0.le le_rfl hρ'R.le hBar').symm
  have hρ'_eq : ρ' = auxCoreRadius f σ₀ σHat σBar R' 0 := by
    rw [← hR'_eq]
    exact (auxCoreRadius_auxRadius hf h0Hat hHatBar le_rfl h0_lt hρ'0.le).symm
  have hRc_lt_R' : criticalRadius f σ₀ σHat σBar < R' := by
    rw [← hR'_eq, ← auxRadius_zero_const_K (f := f) σ₀ σHat σBar 0]
    exact (aux_R_variation hf h0Hat hHatBar le_rfl h0_lt).1 self_mem_Ici hρ'0.le hρ'0
  have hFR'_0 : auxGrowthFunc f g σ₀ σHat σBar ν R' 0 = 0 := by
    rw [auxGrowthFunc_def, ← hρ'_eq]
    have heq : (∫ r in ρ'..R', g (auxProfile f σ₀ σHat ρ' 0 r) * r ^ 2) - ν / 3 * ρ' ^ 3 = 0 := by
      simpa only [auxProfile_def, zero_mul] using hvol'
    rw [heq, mul_zero]
  have hReq : R' = R_nec := eq_auxStationaryRadius_of_eq hf hA2 hA3 h_star le_rfl h0_lt
    hRc_lt_R'.le hFR'_0
  have hρeq : ρ' = ρ_nec := by rw [hρ'_eq, hReq]; rfl
  refine ⟨hReq, hρeq, fun r hr ↦ ?_⟩
  subst hReq; subst hρeq
  dsimp only [σ_nec]
  rcases le_or_gt r ρ_nec with hle | hgt
  · rw [hcore' r ⟨hr.1, hle⟩, necroticStationaryProfile_def, necroticLayerProfile_def,
      ite_eq_left hle]
  · rw [hshell' ⟨hgt.le, hr.2⟩, necroticStationaryProfile_def, necroticLayerProfile_def,
      ite_eq_right hgt.not_ge]

/-- Equation `(4.21)_1`: `lim_{K → 0⁺} F(R, K) = F(R, 0)` for `R ≥ R_c`. -/
theorem tendsto_auxGrowthFunc_K_zero {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν R : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    Tendsto (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) (𝓝[>] 0)
      (𝓝 (auxGrowthFunc f g σ₀ σHat σBar ν R 0)) := by
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · exact tendsto_const_nhds.congr fun K ↦
      (auxGrowthFunc_at_criticalRadius g ν 0 hf h0Hat hHatBar).trans
        (auxGrowthFunc_at_criticalRadius g ν K hf h0Hat hHatBar).symm
  · have h0_mem : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := by
      have hf_pos := hf.pos h0Hat; exact ⟨le_rfl, by positivity⟩
    have hc := (continuousOn_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar hR_gt 0 h0_mem).mono
      (Ioo_subset_Ico_self : Ioo 0 ((1 / 3 : ℝ) * f σHat) ⊆ Ico 0 ((1 / 3 : ℝ) * f σHat))
    refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0_mem.2))) fun _ hx ↦ ⟨hx.1, hx.2⟩

/-- Equations `(4.21)_2` and `(4.22)_3`: `lim_{K → 0⁺} R_s(K) = R_nec`. -/
theorem tendsto_auxStationaryRadius_K_zero {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    Tendsto (fun K ↦ auxStationaryRadius f g σ₀ σHat σBar ν K) (𝓝[>] 0)
      (𝓝 (necroticStationaryRadius f g σ₀ σHat σBar ν)) := by
  have hf_pos := hf.pos hA3.sigma0_lt_sigmaQ
  have h0_mem : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨le_rfl, by positivity⟩
  have hc := continuousOn_auxStationaryRadius hf hA2 hA3 h_star 0 h0_mem
  refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
  exact mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h0_mem.2))) fun _ hx ↦ ⟨hx.1.le, hx.2⟩

/-- Equation `(4.22)_2`: `lim_{K → 0⁺} ρ_s(K) = ρ_nec`. -/
theorem tendsto_auxStationaryCoreRadius_K_zero {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    Tendsto (fun K ↦ auxStationaryCoreRadius f g σ₀ σHat σBar ν K) (𝓝[>] 0)
      (𝓝 (necroticStationaryCoreRadius f g σ₀ σHat σBar ν)) := by
  obtain ⟨h0Hat, _, hHatBar⟩ := hat_lt_bar_of_star hf hA2 hA3 h_star
  have hf_pos := hf.pos h0Hat
  have h0_lt : (0 : ℝ) < (1 / 3 : ℝ) * f σHat := by positivity
  set R_nec := necroticStationaryRadius f g σ₀ σHat σBar ν
  have hR_nec_gt := (auxStationaryRadius_root hf hA2 hA3 h_star le_rfl h0_lt).1
  have h_pair : Tendsto (fun K ↦ (auxStationaryRadius f g σ₀ σHat σBar ν K, K)) (𝓝[>] 0)
      (𝓝[Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico 0 ((1 / 3 : ℝ) * f σHat)] (R_nec, 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_auxStationaryRadius_K_zero hf hA2 hA3 h_star).prodMk_nhds
        (continuousWithinAt_id.tendsto)) ?_
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds h0_lt)] with K hK0 hK_lt
    exact ⟨(auxStationaryRadius_root hf hA2 hA3 h_star hK0.le hK_lt).1, hK0.le, hK_lt⟩
  exact ((continuousOn_auxCoreRadius_prod (σBar := σBar) hf h0Hat hHatBar (R_nec, 0)
    ⟨hR_nec_gt, le_rfl, h0_lt⟩).tendsto).comp h_pair

/-- Uniform piecewise `shellIVP` stability lemma: if `ρ` is close to `ρ₀ > 0`, `0 ≤ S` is small,
and `w` is uniformly `ε/2`-close to `σ̂` on `[0, ρ]`, then the composite profile
`if r ≤ ρ then w r else shellIVP f σ₀ σHat ρ S r` is uniformly `ε`-close to
`if r ≤ ρ₀ then σHat else shellIVP f σ₀ σHat ρ₀ 0 r` on `[0, T]`. -/
theorem shellIVP_piecewise_close_uniform {f : ℝ → ℝ} {σ₀ σHat ρ₀ T ε : ℝ}
    (hf : IsConsumptionRate f σ₀) (hρ₀ : 0 < ρ₀) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {ρ S : ℝ} {w : ℝ → ℝ}, |ρ - ρ₀| < δ → 0 ≤ S → S < δ →
      (∀ r ∈ Icc 0 ρ, |w r - σHat| < ε / 2) →
      ∀ r ∈ Icc 0 T,
        |(if r ≤ ρ then w r else shellIVP f σ₀ σHat ρ S r) -
          (if r ≤ ρ₀ then σHat else shellIVP f σ₀ σHat ρ₀ 0 r)| < ε := by
  let B : Set (ℝ × ℝ × ℝ) := Icc (ρ₀ / 2) (2 * ρ₀) ×ˢ Icc 0 1 ×ˢ Icc (ρ₀ / 2) (max T (2 * ρ₀))
  have hB_comp : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hB_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ shellFlow f σ₀ σHat q.1 q.2.1 q.2.2) B := by
    refine (contDiffOn_shellFlow_params hf).continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_fst.prodMk
        (continuousOn_snd.fst.prodMk continuousOn_snd.snd))) fun q hq ↦ ?_
    exact ⟨mem_univ _, lt_of_lt_of_le (half_pos hρ₀) hq.1.1, mem_univ _,
      lt_of_lt_of_le (half_pos hρ₀) hq.2.2.1⟩
  obtain ⟨δ₀, hδ₀, h_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hB_comp.uniformContinuousOn_of_continuous hB_cont) (ε / 2) (half_pos hε)
  refine ⟨min (ρ₀ / 2) (min 1 δ₀), lt_min (half_pos hρ₀) (lt_min one_pos hδ₀),
    fun {ρ S w} hρ_dist hS0 hS_lt hw r hr ↦ ?_⟩
  have hδ_half : |ρ - ρ₀| < ρ₀ / 2 := hρ_dist.trans_le (min_le_left _ _)
  have hδ_one : S < 1 := hS_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_0_ρ : |ρ - ρ₀| < δ₀ := hρ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_0_S : S < δ₀ := hS_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_lo : ρ₀ / 2 < ρ := by linarith [(abs_lt.mp hδ_half).1]
  have hρ_hi : ρ < 2 * ρ₀ := by linarith [(abs_lt.mp hδ_half).2]
  have hρ_pos : 0 < ρ := (half_pos hρ₀).trans hρ_lo
  have hρ_mem : ρ ∈ Icc (ρ₀ / 2) (2 * ρ₀) := ⟨hρ_lo.le, hρ_hi.le⟩
  have hρ₀_mem : ρ₀ ∈ Icc (ρ₀ / 2) (2 * ρ₀) := ⟨half_le_self hρ₀.le, by linarith⟩
  have hS_mem : S ∈ Icc (0 : ℝ) 1 := ⟨hS0, hδ_one.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hρ_r_mem : ρ ∈ Icc (ρ₀ / 2) (max T (2 * ρ₀)) := ⟨hρ_lo.le, hρ_hi.le.trans (le_max_right _ _)⟩
  have hρ₀_r_mem : ρ₀ ∈ Icc (ρ₀ / 2) (max T (2 * ρ₀)) :=
    ⟨half_le_self hρ₀.le, (by linarith : ρ₀ ≤ 2 * ρ₀).trans (le_max_right _ _)⟩
  rcases le_or_gt r ρ with hr_le | hr_gt <;> rcases le_or_gt r ρ₀ with hr₀_le | hr₀_gt
  · rw [ite_eq_left hr_le, ite_eq_left hr₀_le]
    exact (hw r ⟨hr.1, hr_le⟩).trans (half_lt_self hε)
  · rw [ite_eq_left hr_le, ite_eq_right hr₀_gt.not_ge, shellIVP_of_pos f σ₀ σHat hρ₀]
    have hr_r_mem : r ∈ Icc (ρ₀ / 2) (max T (2 * ρ₀)) :=
      ⟨(half_le_self hρ₀.le).trans hr₀_gt.le, hr.2.trans (le_max_left _ _)⟩
    have hdist_r : dist (ρ₀, (0 : ℝ), r) (ρ₀, (0 : ℝ), ρ₀) < δ₀ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ₀ (max_lt hδ₀ (by
        rw [abs_of_pos (sub_pos.mpr hr₀_gt)]; linarith [(abs_lt.mp hδ_0_ρ).2]))
    have hfl := h_unif (ρ₀, 0, r) ⟨hρ₀_mem, h0_mem, hr_r_mem⟩
      (ρ₀, 0, ρ₀) ⟨hρ₀_mem, h0_mem, hρ₀_r_mem⟩ hdist_r
    rw [Real.dist_eq, shellFlow_at_rho f σ₀ σHat hρ₀ 0] at hfl
    have hw_r := hw r ⟨hr.1, hr_le⟩
    calc |w r - shellFlow f σ₀ σHat ρ₀ 0 r|
        ≤ |w r - σHat| + |σHat - shellFlow f σ₀ σHat ρ₀ 0 r| := abs_sub_le _ _ _
      _ = |w r - σHat| + |shellFlow f σ₀ σHat ρ₀ 0 r - σHat| := by rw [abs_sub_comm σHat]
      _ < ε / 2 + ε / 2 := add_lt_add hw_r hfl
      _ = ε := add_halves _
  · rw [ite_eq_right hr_gt.not_ge, ite_eq_left hr₀_le, shellIVP_of_pos f σ₀ σHat hρ_pos]
    have hr_r_mem : r ∈ Icc (ρ₀ / 2) (max T (2 * ρ₀)) :=
      ⟨hρ_lo.le.trans hr_gt.le, hr.2.trans (le_max_left _ _)⟩
    have hdist_r : dist (ρ, S, r) (ρ, S, ρ) < δ₀ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ₀ (max_lt hδ₀ (by
        rw [abs_of_pos (sub_pos.mpr hr_gt)]; linarith [(abs_lt.mp hδ_0_ρ).1]))
    have hfl := h_unif (ρ, S, r) ⟨hρ_mem, hS_mem, hr_r_mem⟩ (ρ, S, ρ) ⟨hρ_mem, hS_mem, hρ_r_mem⟩
      hdist_r
    rw [Real.dist_eq, shellFlow_at_rho f σ₀ σHat hρ_pos S] at hfl
    exact hfl.trans (half_lt_self hε)
  · rw [ite_eq_right hr_gt.not_ge, ite_eq_right hr₀_gt.not_ge,
      shellIVP_of_pos f σ₀ σHat hρ_pos, shellIVP_of_pos f σ₀ σHat hρ₀]
    have hr_r_mem : r ∈ Icc (ρ₀ / 2) (max T (2 * ρ₀)) :=
      ⟨(half_le_self hρ₀.le).trans hr₀_gt.le, hr.2.trans (le_max_left _ _)⟩
    have hdist_r : dist (ρ, S, r) (ρ₀, (0 : ℝ), r) < δ₀ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hS0]
      exact max_lt hδ_0_ρ (max_lt hδ_0_S hδ₀)
    have hfl := h_unif (ρ, S, r) ⟨hρ_mem, hS_mem, hr_r_mem⟩
      (ρ₀, 0, r) ⟨hρ₀_mem, h0_mem, hr_r_mem⟩ hdist_r
    rw [Real.dist_eq] at hfl
    exact hfl.trans (half_lt_self hε)

/-- Uniform convergence on `[0, T]` of `auxStationaryProfile` to `necroticStationaryProfile`
as `K → 0⁺`. -/
theorem tendsto_auxStationaryProfile_K_zero_uniform {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν T : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    ∀ ε > 0, ∀ᶠ K in 𝓝[>] 0, ∀ r ∈ Icc 0 T,
      |auxStationaryProfile f g σ₀ σHat σBar ν K r -
        necroticStationaryProfile f g σ₀ σHat σBar ν r| < ε := by
  intro ε hε
  obtain ⟨hρ_nec, _, _, _, _⟩ := necroticStationary_existsUnique hf hA2 hA3 h_star
  set ρ_nec := necroticStationaryCoreRadius f g σ₀ σHat σBar ν
  obtain ⟨δ, hδ, hclose⟩ := shellIVP_piecewise_close_uniform (T := T) (σHat := σHat) hf hρ_nec hε
  have hρ_lim := tendsto_auxStationaryCoreRadius_K_zero hf hA2 hA3 h_star
  filter_upwards [self_mem_nhdsWithin, hρ_lim (Metric.ball_mem_nhds ρ_nec hδ),
    hρ_lim (Ioi_mem_nhds (show ρ_nec / 2 < necroticStationaryCoreRadius f g σ₀ σHat σBar ν from
      half_lt_self hρ_nec)),
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (div_pos hδ (by linarith : 0 < ρ_nec + δ)))]
    with K hK0 hρ_dist hρK_pos_half hK_small
  have hρK_pos : 0 < auxStationaryCoreRadius f g σ₀ σHat σBar ν K :=
    (half_pos hρ_nec).trans hρK_pos_half
  have hρK_lt : auxStationaryCoreRadius f g σ₀ σHat σBar ν K < ρ_nec + δ := by
    have h1 : |auxStationaryCoreRadius f g σ₀ σHat σBar ν K - ρ_nec| < δ := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp hρ_dist
    linarith [(abs_lt.mp h1).2]
  have hS0 : 0 ≤ K * auxStationaryCoreRadius f g σ₀ σHat σBar ν K :=
    mul_nonneg hK0.le hρK_pos.le
  have hS_lt : K * auxStationaryCoreRadius f g σ₀ σHat σBar ν K < δ := by
    calc K * auxStationaryCoreRadius f g σ₀ σHat σBar ν K
        < (δ / (ρ_nec + δ)) * auxStationaryCoreRadius f g σ₀ σHat σBar ν K :=
          mul_lt_mul_of_pos_right hK_small hρK_pos
      _ < (δ / (ρ_nec + δ)) * (ρ_nec + δ) := mul_lt_mul_of_pos_left hρK_lt (by positivity)
      _ = δ := div_mul_cancel₀ δ (by positivity)
  intro r hr
  rw [auxStationaryProfile_def, auxProfile_def, necroticStationaryProfile_def,
    necroticLayerProfile_def]
  exact hclose (w := fun _ ↦ σHat) (Metric.mem_ball.mp hρ_dist) hS0 hS_lt
    (fun _ _ ↦ by simpa using half_pos hε) r hr

/-- Pointwise convergence `(4.22)_1`: `lim_{K → 0⁺} σ_s(r, K) = σ_nec(r)` for all `r ≥ 0`, and
`lim_{K → 0⁺} σ(r, ρ_s(K), K) = σ_nec(r)` for all `r ≥ ρ_nec`. -/
theorem tendsto_auxStationaryProfile_K_zero {f g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    (∀ r ≥ 0, Tendsto (fun K ↦ auxStationaryProfile f g σ₀ σHat σBar ν K r) (𝓝[>] 0)
      (𝓝 (necroticStationaryProfile f g σ₀ σHat σBar ν r))) ∧
    (∀ r ≥ necroticStationaryCoreRadius f g σ₀ σHat σBar ν,
      Tendsto (fun K ↦ auxProfile f σ₀ σHat (auxStationaryCoreRadius f g σ₀ σHat σBar ν K) K r)
        (𝓝[>] 0) (𝓝 (necroticStationaryProfile f g σ₀ σHat σBar ν r))) := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [tendsto_auxStationaryProfile_K_zero_uniform (T := r) hf hA2 hA3 h_star ε hε]
      with K hK
    exact hK r ⟨hr, le_rfl⟩
  · obtain ⟨hρ_nec, _, _, _, _⟩ := necroticStationary_existsUnique hf hA2 hA3 h_star
    set ρ_nec := necroticStationaryCoreRadius f g σ₀ σHat σBar ν
    have hr0 : 0 < r := hρ_nec.trans_le hr
    have hρ_lim := tendsto_auxStationaryCoreRadius_K_zero hf hA2 hA3 h_star
    have h_map : Tendsto (fun K ↦ (σHat, auxStationaryCoreRadius f g σ₀ σHat σBar ν K,
          K * auxStationaryCoreRadius f g σ₀ σHat σBar ν K, r)) (𝓝[>] 0)
        (𝓝 (σHat, ρ_nec, 0, r)) := by
      have hK_mul : Tendsto (fun K ↦ K * auxStationaryCoreRadius f g σ₀ σHat σBar ν K)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [id_eq, zero_mul] using
          (continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto.mul hρ_lim
      exact (tendsto_const_nhds (x := σHat)).prodMk_nhds
        ((show Tendsto (fun K ↦ auxStationaryCoreRadius f g σ₀ σHat σBar ν K) (𝓝[>] 0)
            (𝓝 ρ_nec) from hρ_lim).prodMk_nhds
          (hK_mul.prodMk_nhds (tendsto_const_nhds (x := r))))
    have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ shellFlow f σ₀ q.1 q.2.1 q.2.2.1 q.2.2.2)
        (σHat, ρ_nec, 0, r) :=
      (contDiffOn_shellFlow_params hf).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_Ioi.prod (isOpen_univ.prod isOpen_Ioi))).mem_nhds
          ⟨mem_univ _, hρ_nec, mem_univ _, hr0⟩)
    have hev_eq : (fun K ↦ auxProfile f σ₀ σHat
          (auxStationaryCoreRadius f g σ₀ σHat σBar ν K) K r) =ᶠ[𝓝[>] 0]
        fun K ↦ shellFlow f σ₀ σHat (auxStationaryCoreRadius f g σ₀ σHat σBar ν K)
          (K * auxStationaryCoreRadius f g σ₀ σHat σBar ν K) r := by
      filter_upwards [hρ_lim (Ioi_mem_nhds hρ_nec)] with K hρK
      rw [auxProfile_def, shellIVP_of_pos f σ₀ σHat hρK]
    have hlim_val : shellFlow f σ₀ σHat ρ_nec 0 r =
        necroticStationaryProfile f g σ₀ σHat σBar ν r := by
      rw [necroticStationaryProfile_def, necroticLayerProfile_def]
      rcases eq_or_lt_of_le hr with rfl | hgt
      · rw [ite_eq_left le_rfl, shellFlow_at_rho f σ₀ σHat hρ_nec 0]
      · rw [ite_eq_right hgt.not_ge, shellIVP_of_pos f σ₀ σHat hρ_nec]
    rw [← hlim_val]
    exact (hcont.tendsto.comp h_map).congr' hev_eq.symm

end Papers.arxiv_2501_04212
