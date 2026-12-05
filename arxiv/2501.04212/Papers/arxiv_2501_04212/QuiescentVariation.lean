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

public import Papers.arxiv_2501_04212.QuiescentCore

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized Variation `Y(r, a)` and Quiescent-Core `ρ`-Derivative `V_ρ` (Lemma 2.1(ii))

This module develops the linearized initial-value solution `Y(r, a) = ∂W/∂a(r, a)`, proves
continuous differentiability of `a(ρ)` and `ρ ↦ V(r, ρ)` for `ρ > 0`, establishes Lemma 2.1(ii)
(`V_ρ(r, ρ) < 0` and strict decrease of `ρ ↦ V(r, ρ)`), and provides joint continuity of
`V(r, ρ)`, `V_ρ(r, ρ)`, `Y(r, a)`, and `Φ(ρ)` on `(0, +∞)` from Junde Wu, Hao Xu, and Yuehong
Zhuang, *Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer
tumors* (`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.quiescentVar`, `quiescentVar_ge_one`, `quiescentVar_abs_le`,
  `quiescentVar_deriv_sq_eq`: linearized shooting sensitivity `Y(r, a)` and its ODE/bounds.
- `Papers.arxiv_2501_04212.strictAntiOn_quiescentShootParam`, `continuousAt_quiescentShootParam`,
  `hasDerivAt_quiescentShootParam`: monotonicity and `C¹` regularity of `a(ρ) = V(0, ρ)`.
- `Papers.arxiv_2501_04212.hasDerivAt_quiescentProfile_rho`, `quiescentRhoDeriv_neg`,
  `quiescentRhoDeriv_at_rho`, `strictAntiOn_quiescentProfile_rho`: Lemma 2.1(ii) (`V_ρ < 0`).
- `Papers.arxiv_2501_04212.continuousOn_quiescentProfile_pair`,
  `continuousOn_quiescentFlux_pos`, `continuous_quiescentRhoDeriv_pair`: joint continuity lemmas.

## Source correspondence

- `main.tex`, Section 2 (`\label{lem2.1}` part (ii) and lines
  431–442).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Linearized Initial-Value Problem `Y(r, a) = ∂W/∂a(r, a)` -/

/-- Linearized initial-value solution `Y(r, a) = ∂W/∂a(r, a)` solving `Y(0, a) = 1` and
`Y'' + (2 / r) Y' = h'(W(r, a)) Y`. -/
noncomputable def quiescentVar (h : ℝ → ℝ) (σ₀ a r : ℝ) : ℝ :=
  radialVolterra (fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z) 1 r

theorem quiescentVar_def (h : ℝ → ℝ) (σ₀ a r : ℝ) :
    quiescentVar h σ₀ a r =
      radialVolterra (fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z) 1 r := rfl

lemma quiescentVar_cont_kernel {f h : ℝ → ℝ} {σ₀ σQ a T : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hT : 0 ≤ T) :
    ContinuousOn (Function.uncurry fun s z ↦
      derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z) (Icc 0 T ×ˢ univ) := by
  have hc : ContinuousOn (fun s ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s)) (Icc 0 T) :=
    (continuousOn_derivWithin_h hA1).comp (continuousOn_quiescentIVP hA1 hT)
      fun s _ ↦ ha.trans (quiescentIVP_ge_init hA1 s)
  exact (hc.comp continuousOn_fst fun p (hp : p ∈ Icc 0 T ×ˢ univ) ↦ hp.1).mul continuousOn_snd

lemma quiescentVar_lip_kernel {f h : ℝ → ℝ} {σ₀ σQ a T Mh : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a)
    (hMh : ∀ s ∈ Ici σ₀, |derivWithin h (Ici σ₀) s| ≤ Mh) :
    ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ,
      |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * y₁ -
        derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * y₂| ≤ Mh * |y₁ - y₂| := by
  intro s _ y₁ y₂; rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hMh _ (ha.trans (quiescentIVP_ge_init hA1 s))) (abs_nonneg _)

lemma continuousOn_quiescentVar {f h : ℝ → ℝ} {σ₀ σQ a T : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hT : 0 ≤ T) :
    ContinuousOn (quiescentVar h σ₀ a) (Icc 0 T) := by
  obtain ⟨Mh, hMh0, hMh, _⟩ := hExt_lipschitz hA1
  exact continuousOn_radialVolterra hT hMh0 (quiescentVar_cont_kernel hA1 ha hT)
    (quiescentVar_lip_kernel hA1 ha hMh)

lemma quiescentVar_integral_eq {f h : ℝ → ℝ} {σ₀ σQ a T : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hT : 0 ≤ T) :
    ∀ r ∈ Icc 0 T, quiescentVar h σ₀ a r = 1 + ∫ τ in (0 : ℝ)..r,
      τ * ∫ u in (0 : ℝ)..1,
        u ^ 2 * (derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a (τ * u)) *
          quiescentVar h σ₀ a (τ * u)) := by
  obtain ⟨Mh, hMh0, hMh, _⟩ := hExt_lipschitz hA1
  exact radialVolterra_integral_eq hT hMh0 (quiescentVar_cont_kernel hA1 ha hT)
    (quiescentVar_lip_kernel hA1 ha hMh)

lemma quiescentVar_ge_one {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hr : 0 ≤ r) :
    1 ≤ quiescentVar h σ₀ a r := by
  let K : ℝ → ℝ → ℝ := fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z
  obtain ⟨Mh, hMh0, hMh, _⟩ := hExt_lipschitz hA1
  have hiter : ∀ n : ℕ, ∀ s ∈ Icc 0 r, 1 ≤ radialVolterraIter K 1 n s := by
    intro n; induction n with
    | zero => intro s _; exact le_rfl
    | succ n ih =>
      intro s hs
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..s,
          τ * ∫ u in (0 : ℝ)..1, u ^ 2 * K (τ * u) (radialVolterraIter K 1 n (τ * u)) :=
        intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦ mul_nonneg hτ.1
          (intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ by
            have hmem : τ * u ∈ Icc 0 r :=
              ⟨mul_nonneg hτ.1 hu.1, (mul_le_of_le_one_right hτ.1 hu.2).trans (hτ.2.trans hs.2)⟩
            have h1 := derivWithin_h_nonneg hA1 (ha.trans (quiescentIVP_ge_init hA1 (τ * u)))
            have h2 : 0 ≤ radialVolterraIter K 1 n (τ * u) := le_trans zero_le_one (ih _ hmem)
            exact mul_nonneg (sq_nonneg u) (mul_nonneg h1 h2))
      change 1 ≤ 1 + ∫ τ in (0 : ℝ)..s, _
      linarith
  have ht := tendstoUniformlyOn_radialVolterraIter hr hMh0 (quiescentVar_cont_kernel hA1 ha hr)
    (quiescentVar_lip_kernel hA1 ha hMh) (a := 1)
  have hlim : Tendsto (fun n ↦ radialVolterraIter K 1 n r) atTop (𝓝 (quiescentVar h σ₀ a r)) :=
    ht.tendsto_at (right_mem_Icc.mpr hr)
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hiter n r (right_mem_Icc.mpr hr))

lemma quiescentVar_abs_le {f h : ℝ → ℝ} {σ₀ σQ a T Mh : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hT : 0 ≤ T)
    (hMh0 : 0 ≤ Mh) (hMh : ∀ s ∈ Ici σ₀, |derivWithin h (Ici σ₀) s| ≤ Mh) :
    ∀ r ∈ Icc 0 T, |quiescentVar h σ₀ a r| ≤ 2 * Real.exp (2 * (Mh * T + 1) * T) := by
  intro r hr
  have hstab := radialVolterra_stability
    (G₁ := fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z)
    (G₂ := fun _ _ ↦ 0) (v₁ := quiescentVar h σ₀ a) (v₂ := fun _ ↦ 0)
    (a₁ := 1) (a₂ := 0) (T := T) (M := Mh) (C₀ := 1) (ε := 0) hT hMh0 zero_le_one le_rfl
    (by norm_num) (quiescentVar_cont_kernel hA1 ha hT) continuousOn_const
    (continuousOn_quiescentVar hA1 ha hT) continuousOn_const
    (quiescentVar_lip_kernel hA1 ha hMh) (fun _ _ ↦ by simp)
    (quiescentVar_integral_eq hA1 ha hT) (fun _ _ ↦ by simp) r hr
  simp only [sub_zero, mul_zero, add_zero, mul_one] at hstab
  exact hstab.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hr.2 (by positivity))) zero_le_two)

lemma tendstoUniformlyOn_quiescentVar {f h : ℝ → ℝ} {σ₀ σQ a T ε : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a', σ₀ ≤ a' → |a' - a| < δ →
      ∀ r ∈ Icc 0 T, |quiescentVar h σ₀ a r - quiescentVar h σ₀ a' r| < ε := by
  obtain ⟨Mh, hMh0, hMh, _⟩ := hExt_lipschitz hA1
  obtain ⟨C, hC0, hC⟩ := quiescentIVP_lipschitz_a hA1 hT
  let Mexp := Real.exp (2 * (Mh * T + 1) * T)
  let BY := 2 * Mexp
  let ε₀ := ε / (T ^ 2 * BY * Mexp + 1)
  have hε₀ : 0 < ε₀ := by positivity
  let K := Icc σ₀ (quiescentIVP h σ₀ a T + C)
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    ((continuousOn_derivWithin_h hA1).mono fun _ (hx : _ ∈ K) ↦ hx.1)
  obtain ⟨δ₁, hδ₁, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif ε₀ hε₀
  refine ⟨min 1 (δ₁ / C), lt_min one_pos (div_pos hδ₁ hC0), fun a' ha' haa' r hr ↦ ?_⟩
  have hpert : ∀ s ∈ Icc 0 T,
      |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * quiescentVar h σ₀ a' s -
        derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a' s) * quiescentVar h σ₀ a' s| ≤ ε₀ * BY := by
    intro s hs
    have hWs : quiescentIVP h σ₀ a s ∈ K :=
      ⟨ha.trans (quiescentIVP_ge_init hA1 s),
        (quiescentIVP_monotone_r hA1 hs.1 hT hs.2).trans (by linarith)⟩
    have hW_diff : |quiescentIVP h σ₀ a' s - quiescentIVP h σ₀ a s| < δ₁ :=
      (hC a' a s hs).trans_lt
        ((mul_lt_mul_of_pos_left (haa'.trans_le (min_le_right _ _)) hC0).trans_eq
          (mul_div_cancel₀ _ hC0.ne'))
    have hWs' : quiescentIVP h σ₀ a' s ∈ K := ⟨ha'.trans (quiescentIVP_ge_init hA1 s), by
      have h1 : |quiescentIVP h σ₀ a' s - quiescentIVP h σ₀ a s| ≤ C * 1 :=
        (hC a' a s hs).trans (mul_le_mul_of_nonneg_left (haa'.le.trans (min_le_left _ _)) hC0.le)
      linarith [(abs_le.mp h1).2, quiescentIVP_monotone_r hA1 hs.1 hT hs.2 (a := a)]⟩
    have hhd : |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) -
        derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a' s)| < ε₀ := by
      simpa [Real.dist_eq, abs_sub_comm] using
        hdist _ hWs _ hWs' (by simpa [Real.dist_eq, abs_sub_comm] using hW_diff)
    have hY' := quiescentVar_abs_le hA1 ha' hT hMh0 hMh s hs
    rw [← sub_mul, abs_mul]
    exact mul_le_mul hhd.le hY' (abs_nonneg _) hε₀.le
  have hstab := radialVolterra_stability
    (G₁ := fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z)
    (G₂ := fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a' s) * z)
    (v₁ := quiescentVar h σ₀ a) (v₂ := quiescentVar h σ₀ a')
    (a₁ := 1) (a₂ := 1) (T := T) (M := Mh) (C₀ := 0) (ε := ε₀ * BY) hT hMh0 le_rfl (by positivity)
    (by simp) (quiescentVar_cont_kernel hA1 ha hT)
    ((continuousOn_derivWithin_h hA1).comp (continuousOn_quiescentIVP hA1 hT)
      (fun s _ ↦ ha'.trans (quiescentIVP_ge_init hA1 s)) |>.mul
      (continuousOn_quiescentVar hA1 ha' hT))
    (continuousOn_quiescentVar hA1 ha hT) (continuousOn_quiescentVar hA1 ha' hT)
    (quiescentVar_lip_kernel hA1 ha hMh) hpert
    (quiescentVar_integral_eq hA1 ha hT) (quiescentVar_integral_eq hA1 ha' hT) r hr
  have hexp_le : Real.exp (2 * (Mh * T + 1) * r) ≤ Mexp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (by positivity))
  calc |quiescentVar h σ₀ a r - quiescentVar h σ₀ a' r|
      ≤ 2 * (0 + T ^ 2 / 2 * (ε₀ * BY)) * Real.exp (2 * (Mh * T + 1) * r) := hstab
    _ ≤ 2 * (0 + T ^ 2 / 2 * (ε₀ * BY)) * Mexp :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ε₀ * (T ^ 2 * BY * Mexp) := by ring
    _ < ε₀ * (T ^ 2 * BY * Mexp + 1) := mul_lt_mul_of_pos_left (by linarith) hε₀
    _ = ε := by dsimp [ε₀]; field_simp [show T ^ 2 * BY * Mexp + 1 ≠ 0 by positivity]

lemma quiescentVar_deriv_sq_eq {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ ≤ a) (hr : 0 < r) :
    HasDerivAt (quiescentVar h σ₀ a) ((1 / r ^ 2) * ∫ s in (0 : ℝ)..r,
      s ^ 2 * derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * quiescentVar h σ₀ a s) r := by
  let T := r + 1; have hT : 0 ≤ T := by positivity
  let g : ℝ → ℝ := fun τ ↦ τ * ∫ u in (0 : ℝ)..1, u ^ 2 *
    (derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a (τ * u)) * quiescentVar h σ₀ a (τ * u))
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuousOn_radialVolterraKernel hT (quiescentVar_cont_kernel hA1 ha hT)
      (continuousOn_quiescentVar hA1 ha hT)
  have hmem : Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr (by linarith)
  have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume := by
    obtain ⟨s, hs, hsm⟩ := hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
    rw [nhdsWithin_eq_nhds.mpr hmem] at hs
    exact ⟨s, hs, hsm⟩
  have hftc := (intervalIntegral.integral_hasDerivAt_right
    ((hg_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hr.le)
    hsm (hg_cont.continuousAt hmem)).const_add 1
  have hev : (fun τ ↦ 1 + ∫ x in (0 : ℝ)..τ, g x) =ᶠ[𝓝 r] quiescentVar h σ₀ a := by
    filter_upwards [Ioo_mem_nhds hr (by linarith : r < T)] with τ hτ
    exact (quiescentVar_integral_eq hA1 ha hT τ ⟨hτ.1.le, hτ.2.le⟩).symm
  refine (hftc.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp [g]; rw [r_mul_integral_unit_sq (fun s ↦
    derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * quiescentVar h σ₀ a s) hr.ne']
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ by ring

lemma hasDerivAt_quiescentIVP_a_uniform {f h : ℝ → ℝ} {σ₀ σQ a T ε : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ < a) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a', 0 < |a' - a| → |a' - a| < δ → ∀ r ∈ Icc 0 T,
      |(quiescentIVP h σ₀ a' r - quiescentIVP h σ₀ a r) / (a' - a) -
        quiescentVar h σ₀ a r| < ε := by
  obtain ⟨Mh, hMh0, hMh, _⟩ := hExt_lipschitz hA1
  obtain ⟨C, hC0, hC⟩ := quiescentIVP_lipschitz_a hA1 hT
  let Mexp := Real.exp (2 * (Mh * T + 1) * T)
  let ε₀ := ε / (T ^ 2 * C * Mexp + 1); have hε₀ : 0 < ε₀ := by positivity
  let K := Icc σ₀ (quiescentIVP h σ₀ a T + C * ((a - σ₀) / 2) + 1)
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    ((continuousOn_derivWithin_h hA1).mono fun _ (hx : _ ∈ K) ↦ hx.1)
  obtain ⟨δ₁, hδ₁, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif ε₀ hε₀
  refine ⟨min ((a - σ₀) / 2) (δ₁ / C), lt_min (half_pos (sub_pos.mpr ha)) (div_pos hδ₁ hC0),
    fun a' hne haa' r hr ↦ ?_⟩
  have hdiff_ne : a' - a ≠ 0 := abs_pos.mp hne
  have ha' : σ₀ < a' := by
    have := abs_lt.mp (haa'.trans_le (min_le_left _ _)); linarith
  let q : ℝ → ℝ := fun s ↦ (quiescentIVP h σ₀ a' s - quiescentIVP h σ₀ a s) / (a' - a)
  have hq_cont : ContinuousOn q (Icc 0 T) :=
    ((continuousOn_quiescentIVP hA1 hT).fun_sub (continuousOn_quiescentIVP hA1 hT)).div_const _
  have hq_bd : ∀ s ∈ Icc 0 T, |q s| ≤ C := fun s hs ↦ by
    dsimp [q]; rw [abs_div, div_le_iff₀ hne]; exact hC a' a s hs
  let G₂ : ℝ → ℝ → ℝ := fun s _ ↦
    (h (quiescentIVP h σ₀ a' s) - h (quiescentIVP h σ₀ a s)) / (a' - a)
  have hG₂_cont : ContinuousOn (fun s ↦ G₂ s (q s)) (Icc 0 T) := by
    have hc1 := hA1.contDiffOn_h.continuousOn.comp (continuousOn_quiescentIVP hA1 hT (a := a'))
      fun s _ ↦ ha'.le.trans (quiescentIVP_ge_init hA1 s)
    have hc2 := hA1.contDiffOn_h.continuousOn.comp (continuousOn_quiescentIVP hA1 hT (a := a))
      fun s _ ↦ ha.le.trans (quiescentIVP_ge_init hA1 s)
    exact (hc1.fun_sub hc2).div_const _
  have hq_eq : ∀ s ∈ Icc 0 T, q s = 1 + ∫ τ in (0 : ℝ)..s,
      τ * ∫ u in (0 : ℝ)..1, u ^ 2 * G₂ (τ * u) (q (τ * u)) := fun s hs ↦ by
    dsimp [q, G₂]
    rw [quiescentIVP_integral_eq_nonneg hA1 hs.1 (a := a'),
      quiescentIVP_integral_eq_nonneg hA1 hs.1 (a := a)]
    have hf1 := continuousOn_radialVolterraKernel hs.1 (hExt_cont_prod hA1)
      (continuousOn_quiescentIVP hA1 hs.1 (a := a'))
    have hf2 := continuousOn_radialVolterraKernel hs.1 (hExt_cont_prod hA1)
      (continuousOn_quiescentIVP hA1 hs.1 (a := a))
    rw [add_sub_add_comm, ← intervalIntegral.integral_sub
      (hf1.intervalIntegrable_of_Icc hs.1) (hf2.intervalIntegrable_of_Icc hs.1),
      add_div, div_self hdiff_ne, div_eq_mul_inv,
      ← intervalIntegral.integral_mul_const (a' - a)⁻¹]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.1] at hτ
    have hu1 : ContinuousOn (fun u : ℝ ↦ u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a' (τ * u)))
        (Icc 0 1) :=
      (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ le_rfl (hExt_cont_prod hA1)
        (continuousOn_quiescentIVP hA1 hs.1 (a := a')))
    have hu2 : ContinuousOn (fun u : ℝ ↦ u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u)))
        (Icc 0 1) :=
      (continuousOn_id.pow 2).mul (continuousOn_unit_slice hτ le_rfl (hExt_cont_prod hA1)
        (continuousOn_quiescentIVP hA1 hs.1 (a := a)))
    have hsub_u : (∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a' (τ * u))) -
        ∫ u in (0 : ℝ)..1, u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u)) =
        ∫ u in (0 : ℝ)..1,
          (u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a' (τ * u)) -
            u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))) :=
      (intervalIntegral.integral_sub (hu1.intervalIntegrable_of_Icc zero_le_one)
        (hu2.intervalIntegrable_of_Icc zero_le_one)).symm
    have hmul : (a' - a)⁻¹ * ∫ u in (0 : ℝ)..1,
          (u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a' (τ * u)) -
            u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))) =
        ∫ u in (0 : ℝ)..1, (a' - a)⁻¹ *
          (u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a' (τ * u)) -
            u ^ 2 * hExt h σ₀ (quiescentIVP h σ₀ a (τ * u))) :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [← div_eq_mul_inv, ← mul_sub, mul_div_assoc, hsub_u, div_eq_mul_inv,
      mul_comm _ (a' - a)⁻¹, hmul]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hExt_eq_h (ha'.le.trans (quiescentIVP_ge_init hA1 _)),
      hExt_eq_h (ha.le.trans (quiescentIVP_ge_init hA1 _))]
    ring
  have hpert : ∀ s ∈ Icc 0 T,
      |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * q s - G₂ s (q s)| ≤ ε₀ * C := fun s hs ↦ by
    by_cases heqW : quiescentIVP h σ₀ a' s = quiescentIVP h σ₀ a s
    · simp only [q, G₂, heqW, sub_self, zero_div, mul_zero, abs_zero]; positivity
    · have hWs : quiescentIVP h σ₀ a s ∈ K :=
        ⟨ha.le.trans (quiescentIVP_ge_init hA1 s),
          (quiescentIVP_monotone_r hA1 hs.1 hT hs.2).trans (by
            linarith [mul_nonneg hC0.le (half_pos (sub_pos.mpr ha)).le])⟩
      have hWs' : quiescentIVP h σ₀ a' s ∈ K := ⟨ha'.le.trans (quiescentIVP_ge_init hA1 s), by
        have h1 := (hC a' a s hs).trans (mul_le_mul_of_nonneg_left
          (haa'.le.trans (min_le_left _ _)) hC0.le)
        linarith [(abs_le.mp h1).2, quiescentIVP_monotone_r hA1 hs.1 hT hs.2 (a := a)]⟩
      have hW_diff : |quiescentIVP h σ₀ a' s - quiescentIVP h σ₀ a s| < δ₁ :=
        (hC a' a s hs).trans_lt ((mul_lt_mul_of_pos_left (haa'.trans_le (min_le_right _ _))
          hC0).trans_eq (mul_div_cancel₀ _ hC0.ne'))
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ :
          ∃ ξ ∈ Icc (min (quiescentIVP h σ₀ a s) (quiescentIVP h σ₀ a' s))
            (max (quiescentIVP h σ₀ a s) (quiescentIVP h σ₀ a' s)),
            h (quiescentIVP h σ₀ a' s) - h (quiescentIVP h σ₀ a s) =
              derivWithin h (Ici σ₀) ξ * (quiescentIVP h σ₀ a' s - quiescentIVP h σ₀ a s) := by
        let x₀ := min (quiescentIVP h σ₀ a s) (quiescentIVP h σ₀ a' s)
        let x₁ := max (quiescentIVP h σ₀ a s) (quiescentIVP h σ₀ a' s)
        have hlt : x₀ < x₁ := by
          rcases lt_or_gt_of_ne heqW with h1 | h1 <;> simp [x₀, x₁, h1.le, h1]
        have hx₀_gt : σ₀ < x₀ := lt_min
          (lt_of_lt_of_le ha (quiescentIVP_ge_init hA1 s))
          (lt_of_lt_of_le ha' (quiescentIVP_ge_init hA1 s))
        obtain ⟨ξ, hξ_oo, hξ_slope⟩ := exists_hasDerivAt_eq_slope h (derivWithin h (Ici σ₀))
          hlt (fun y hy ↦ (hA1.contDiffOn_h.continuousOn.continuousWithinAt
            (hx₀_gt.le.trans hy.1)).mono (fun z hz ↦ hx₀_gt.le.trans hz.1))
          (fun y hy ↦ hasDerivAt_h_of_gt hA1 (hx₀_gt.trans hy.1))
        refine ⟨ξ, Ioo_subset_Icc_self hξ_oo, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_slope
        rcases le_total (quiescentIVP h σ₀ a s) (quiescentIVP h σ₀ a' s) with hle | hle
        · simp only [x₀, x₁, min_eq_left hle, max_eq_right hle] at hξ_slope; linarith
        · simp only [x₀, x₁, min_eq_right hle, max_eq_left hle] at hξ_slope; linarith
      have hξK : ξ ∈ K := ⟨le_trans (le_min hWs.1 hWs'.1) hξ_mem.1,
        hξ_mem.2.trans (max_le hWs.2 hWs'.2)⟩
      have hξ_dist : |ξ - quiescentIVP h σ₀ a s| < δ₁ := by
        have hle1 : |ξ - quiescentIVP h σ₀ a s| ≤
            |quiescentIVP h σ₀ a' s - quiescentIVP h σ₀ a s| := by
          rw [abs_le]
          rcases le_total (quiescentIVP h σ₀ a s) (quiescentIVP h σ₀ a' s) with hle | hle
          · simp only [min_eq_left hle, max_eq_right hle] at hξ_mem
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
          · simp only [min_eq_right hle, max_eq_left hle] at hξ_mem
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
        exact hle1.trans_lt hW_diff
      have hhd : |derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) - derivWithin h (Ici σ₀) ξ| <
          ε₀ := by
        simpa [Real.dist_eq, abs_sub_comm] using
          hdist _ hWs _ hξK (by simpa [Real.dist_eq, abs_sub_comm] using hξ_dist)
      have hG₂_eq : G₂ s (q s) = derivWithin h (Ici σ₀) ξ * q s := by
        dsimp [G₂, q]; rw [hξ_eq, mul_div_assoc]
      rw [hG₂_eq, ← sub_mul, abs_mul]
      exact mul_le_mul hhd.le (hq_bd s hs) (abs_nonneg _) hε₀.le
  have hstab := radialVolterra_stability
    (G₁ := fun s z ↦ derivWithin h (Ici σ₀) (quiescentIVP h σ₀ a s) * z) (G₂ := G₂)
    (v₁ := quiescentVar h σ₀ a) (v₂ := q) (a₁ := 1) (a₂ := 1) (T := T) (M := Mh)
    (C₀ := 0) (ε := ε₀ * C) hT hMh0 le_rfl (by positivity) (by simp)
    (quiescentVar_cont_kernel hA1 ha.le hT) hG₂_cont
    (continuousOn_quiescentVar hA1 ha.le hT) hq_cont
    (quiescentVar_lip_kernel hA1 ha.le hMh) hpert
    (quiescentVar_integral_eq hA1 ha.le hT) hq_eq r hr
  have hexp_le : Real.exp (2 * (Mh * T + 1) * r) ≤ Mexp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (by positivity))
  rw [abs_sub_comm]
  calc |quiescentVar h σ₀ a r - q r|
      ≤ 2 * (0 + T ^ 2 / 2 * (ε₀ * C)) * Real.exp (2 * (Mh * T + 1) * r) := hstab
    _ ≤ 2 * (0 + T ^ 2 / 2 * (ε₀ * C)) * Mexp :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ε₀ * (T ^ 2 * C * Mexp) := by ring
    _ < ε₀ * (T ^ 2 * C * Mexp + 1) := mul_lt_mul_of_pos_left (by linarith) hε₀
    _ = ε := by dsimp [ε₀]; field_simp [show T ^ 2 * C * Mexp + 1 ≠ 0 by positivity]

private lemma hasDerivAt_quiescentIVP_a {f h : ℝ → ℝ} {σ₀ σQ a r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (ha : σ₀ < a) :
    HasDerivAt (fun a' ↦ quiescentIVP h σ₀ a' r) (quiescentVar h σ₀ a r) a := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hasDerivAt_quiescentIVP_a_uniform hA1 ha (abs_nonneg r) hε
  refine ⟨δ, hδ, fun a' ha'_ne ha'_dist ↦ ?_⟩
  rw [Real.dist_eq] at ha'_dist ⊢
  have hne : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr ha'_ne)
  simpa [slope_def_field, Real.dist_eq, quiescentIVP_def, quiescentVar, radialVolterra_def] using
    hball a' hne ha'_dist |r| (right_mem_Icc.mpr (abs_nonneg r))

/-! ### 2. Lemma 2.1(ii): Monotonicity and `ρ`-Derivative `V_ρ` -/

/-- Strict decrease of the shooting center value `a(ρ) = V(0, ρ)` on `(0, +∞)`. -/
theorem strictAntiOn_quiescentShootParam {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    StrictAntiOn (quiescentShootParam h σ₀ σQ) (Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h12
  have hlt : quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ ρ₂) ρ₁ <
      quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ ρ₁) ρ₁ := by
    have hρ₂' : 0 < ρ₂ := hρ₂
    have h1 := strictMonoOn_quiescentProfile_r hA1 hQ hρ₂' ⟨hρ₁.le, h12.le⟩
      (right_mem_Icc.mpr hρ₂'.le) h12
    rw [quiescentProfile_at_rho hA1 hQ hρ₂', quiescentProfile_def, ite_eq_left hρ₂'] at h1
    rw [(quiescentShootParam_spec hA1 hQ hρ₁).2]
    exact h1
  by_contra hnot; push Not at hnot
  exact hlt.not_ge ((quiescentIVP_strictMono_a hA1 hρ₁.le).monotone hnot)

/-- Continuity of `ρ ↦ quiescentShootParam h σ₀ σQ ρ` at every `ρ > 0`. -/
theorem continuousAt_quiescentShootParam {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    ContinuousAt (quiescentShootParam h σ₀ σQ) ρ := by
  rw [Metric.continuousAt_iff]; intro ε hε
  let a₀ := quiescentShootParam h σ₀ σQ ρ
  have ha₀ := (quiescentShootParam_spec hA1 hQ hρ).1
  let ε' := min (ε / 2) (min ((a₀ - σ₀) / 2) ((σQ - a₀) / 2))
  have hε' : 0 < ε' := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr ha₀.1)) (half_pos (sub_pos.mpr ha₀.2)))
  let a₁ := a₀ - ε'; let a₂ := a₀ + ε'
  have hlt₁ : quiescentIVP h σ₀ a₁ ρ < σQ := by
    rw [← (quiescentShootParam_spec hA1 hQ hρ).2]
    exact quiescentIVP_strictMono_a hA1 hρ.le (by linarith)
  have hlt₂ : σQ < quiescentIVP h σ₀ a₂ ρ := by
    rw [← (quiescentShootParam_spec hA1 hQ hρ).2]
    exact quiescentIVP_strictMono_a hA1 hρ.le (by linarith)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp
    (continuous_quiescentIVP_r hA1 (a := a₁)).continuousAt (σQ - quiescentIVP h σ₀ a₁ ρ)
    (sub_pos.mpr hlt₁)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp
    (continuous_quiescentIVP_r hA1 (a := a₂)).continuousAt (quiescentIVP h σ₀ a₂ ρ - σQ)
    (sub_pos.mpr hlt₂)
  refine ⟨min (ρ / 2) (min δ₁ δ₂), lt_min (half_pos hρ) (lt_min hδ₁ hδ₂), fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hτ.trans_le (min_le_left _ _)); linarith
  have h1 := hb₁ (hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 := hb₂ (hτ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq] at h1 h2
  have hW₁ : quiescentIVP h σ₀ a₁ τ < quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ τ) τ := by
    rw [(quiescentShootParam_spec hA1 hQ hτ_pos).2]; linarith [(abs_lt.mp h1).2]
  have hW₂ : quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ τ) τ < quiescentIVP h σ₀ a₂ τ := by
    rw [(quiescentShootParam_spec hA1 hQ hτ_pos).2]; linarith [(abs_lt.mp h2).1]
  have ha₁_lt := (quiescentIVP_strictMono_a hA1 hτ_pos.le).lt_iff_lt.mp hW₁
  have ha₂_lt := (quiescentIVP_strictMono_a hA1 hτ_pos.le).lt_iff_lt.mp hW₂
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma hasDerivAt_quiescentShootParam {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    HasDerivAt (quiescentShootParam h σ₀ σQ)
      (-deriv (quiescentProfile h σ₀ σQ ρ) ρ /
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) ρ) ρ := by
  let a₀ := quiescentShootParam h σ₀ σQ ρ
  let Y₀ := quiescentVar h σ₀ a₀ ρ
  let d₀ := deriv (quiescentProfile h σ₀ σQ ρ) ρ
  have ha₀ := (quiescentShootParam_spec hA1 hQ hρ).1
  have hY₀ : 1 ≤ Y₀ := quiescentVar_ge_one hA1 ha₀.1.le hρ.le
  have hdW : HasDerivAt (fun t ↦ quiescentIVP h σ₀ a₀ t) d₀ ρ := by
    have hd0 : d₀ = deriv (quiescentIVP h σ₀ a₀) ρ := by
      dsimp [d₀]; rw [quiescentProfile_eq_ivp hρ]
    rw [hd0]; exact ((quiescentIVP_contDiff_two hA1 ha₀.1).differentiable (by decide) ρ).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let M_d := |d₀| + 1
  let ε₁ := min (1 / 2 : ℝ) (ε * (1 / 2) / (2 * M_d + 1))
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  obtain ⟨δY, hδY, hbY⟩ := tendstoUniformlyOn_quiescentVar hA1 ha₀.1.le (by linarith : 0 ≤ 2 * ρ)
    (half_pos hε₁)
  obtain ⟨δ_c, hδ_c, hbc⟩ := Metric.continuousOn_iff.mp
    (continuousOn_quiescentVar hA1 ha₀.1.le (by linarith : 0 ≤ 2 * ρ) (a := a₀))
    ρ ⟨hρ.le, by linarith⟩ (ε₁ / 2) (half_pos hε₁)
  obtain ⟨δ_a, hδ_a, hba⟩ := Metric.continuousAt_iff.mp
    (continuousAt_quiescentShootParam hA1 hQ hρ) δY hδY
  obtain ⟨δ_w, hδ_w, hbw⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hdW) (min 1 (ε * (1 / 2) / 2))
    (lt_min one_pos (by positivity))
  refine ⟨min (ρ / 2) (min δ_c (min δ_a δ_w)),
    lt_min (half_pos hρ) (lt_min hδ_c (lt_min hδ_a hδ_w)), fun τ hτ_ne hτ_dist ↦ ?_⟩
  have hτ_pos : 0 < τ := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hτ_dist.trans_le (min_le_left _ _)); linarith
  have hτ_le2 : τ ≤ 2 * ρ := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hτ_dist.trans_le (min_le_left _ _)); linarith
  let aτ := quiescentShootParam h σ₀ σQ τ
  have haτ := (quiescentShootParam_spec hA1 hQ hτ_pos).1
  have ha_ne : aτ ≠ a₀ := fun h ↦
    hτ_ne ((strictAntiOn_quiescentShootParam hA1 hQ).injOn hτ_pos hρ h)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ : ∃ ξ ∈ Icc (min a₀ aτ) (max a₀ aτ),
      quiescentIVP h σ₀ aτ τ - quiescentIVP h σ₀ a₀ τ = quiescentVar h σ₀ ξ τ * (aτ - a₀) := by
    let x₀ := min a₀ aτ; let x₁ := max a₀ aτ
    have hlt : x₀ < x₁ := by rcases lt_or_gt_of_ne ha_ne with h1 | h1 <;> simp [x₀, x₁, h1.le, h1]
    have hx₀_gt : σ₀ < x₀ := lt_min ha₀.1 haτ.1
    obtain ⟨ξ, hξ_oo, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun b ↦ quiescentIVP h σ₀ b τ)
      (quiescentVar h σ₀ · τ) hlt
      (fun b _ ↦ (continuous_quiescentIVP_a hA1).continuousAt.continuousWithinAt)
      (fun b hb ↦ hasDerivAt_quiescentIVP_a hA1 (hx₀_gt.trans hb.1))
    refine ⟨ξ, Ioo_subset_Icc_self hξ_oo, ?_⟩
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hξ_slope
    rcases le_total a₀ aτ with hle | hle
    · simp only [x₀, x₁, min_eq_left hle, max_eq_right hle] at hξ_slope; linarith
    · simp only [x₀, x₁, min_eq_right hle, max_eq_left hle] at hξ_slope; linarith
  have hξ_gt : σ₀ < ξ := lt_of_lt_of_le (lt_min ha₀.1 haτ.1) hξ_mem.1
  have hξ_dist : |ξ - a₀| < δY := by
    have h1 : |ξ - a₀| ≤ |aτ - a₀| := by
      rw [abs_le]
      rcases le_total a₀ aτ with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle] at hξ_mem
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
      · simp only [min_eq_right hle, max_eq_left hle] at hξ_mem
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        exact ⟨by linarith [hξ_mem.1], by linarith [hξ_mem.2]⟩
    have hba_lt : dist aτ a₀ < δY :=
      hba (hτ_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [Real.dist_eq] at hba_lt
    exact h1.trans_lt hba_lt
  have hYξ_1 : 1 ≤ quiescentVar h σ₀ ξ τ := quiescentVar_ge_one hA1 hξ_gt.le hτ_pos.le
  have hY_diff : |quiescentVar h σ₀ ξ τ - Y₀| < ε₁ := by
    have h1 := hbY ξ hξ_gt.le hξ_dist τ ⟨hτ_pos.le, hτ_le2⟩
    have h2 := hbc τ ⟨hτ_pos.le, hτ_le2⟩
      (hτ_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq] at h2
    calc |quiescentVar h σ₀ ξ τ - Y₀|
        = |(quiescentVar h σ₀ ξ τ - quiescentVar h σ₀ a₀ τ) + (quiescentVar h σ₀ a₀ τ - Y₀)| := by
          ring_nf
      _ ≤ |quiescentVar h σ₀ a₀ τ - quiescentVar h σ₀ ξ τ| + |quiescentVar h σ₀ a₀ τ - Y₀| := by
          rw [abs_sub_comm (quiescentVar h σ₀ a₀ τ)]; exact abs_add_le _ _
      _ < ε₁ / 2 + ε₁ / 2 := add_lt_add h1 h2
      _ = ε₁ := add_halves _
  have hslope_w := hbw hτ_ne
    (hτ_dist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let sl_w := slope (fun t ↦ quiescentIVP h σ₀ a₀ t) ρ τ
  have hYξ_pos : 0 < quiescentVar h σ₀ ξ τ := zero_lt_one.trans_le hYξ_1
  have hY₀_pos : 0 < Y₀ := zero_lt_one.trans_le hY₀
  have h_sl_eq : slope (quiescentShootParam h σ₀ σQ) ρ τ = -sl_w / quiescentVar h σ₀ ξ τ := by
    have hW_eq : quiescentIVP h σ₀ aτ τ = quiescentIVP h σ₀ a₀ ρ := by
      rw [(quiescentShootParam_spec hA1 hQ hτ_pos).2, (quiescentShootParam_spec hA1 hQ hρ).2]
    have hlin : quiescentVar h σ₀ ξ τ * (aτ - a₀) =
        -(quiescentIVP h σ₀ a₀ τ - quiescentIVP h σ₀ a₀ ρ) := by
      rw [← hξ_eq, hW_eq]; ring
    dsimp [sl_w]; rw [slope_def_field, slope_def_field]
    change (aτ - a₀) / (τ - ρ) = _
    rw [eq_div_iff hYξ_pos.ne']
    calc (aτ - a₀) / (τ - ρ) * quiescentVar h σ₀ ξ τ
        = (quiescentVar h σ₀ ξ τ * (aτ - a₀)) / (τ - ρ) := by ring
      _ = -(quiescentIVP h σ₀ a₀ τ - quiescentIVP h σ₀ a₀ ρ) / (τ - ρ) := by rw [hlin]
      _ = -((quiescentIVP h σ₀ a₀ τ - quiescentIVP h σ₀ a₀ ρ) / (τ - ρ)) := by ring
  have hsl_bd : |sl_w| ≤ M_d := by
    have h1 := hslope_w.trans_le (min_le_left _ _)
    rw [Real.dist_eq] at h1
    have h2 : |sl_w| = |(sl_w - d₀) + d₀| := by ring_nf
    linarith [abs_add_le (sl_w - d₀) d₀]
  have hterm1 : |sl_w - d₀| / Y₀ < ε / 4 := by
    have h1 := hslope_w.trans_le (min_le_right _ _)
    rw [Real.dist_eq] at h1
    calc |sl_w - d₀| / Y₀ ≤ |sl_w - d₀| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hY₀
      _ = |sl_w - d₀| := div_one _
      _ < ε * (1 / 2) / 2 := h1
      _ = ε / 4 := by ring
  have hterm2 : |sl_w| * |quiescentVar h σ₀ ξ τ - Y₀| / (quiescentVar h σ₀ ξ τ * Y₀) < ε / 4 := by
    have h1 : |sl_w| * |quiescentVar h σ₀ ξ τ - Y₀| ≤ M_d * ε₁ :=
      mul_le_mul hsl_bd hY_diff.le (abs_nonneg _) (by positivity)
    have h2 : M_d * ε₁ ≤ M_d * (ε * (1 / 2) / (2 * M_d + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have h3 : M_d * (ε * (1 / 2) / (2 * M_d + 1)) < ε / 4 := by
      have hM_nn : 0 ≤ M_d := by dsimp [M_d]; positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hden : 1 ≤ quiescentVar h σ₀ ξ τ * Y₀ := by nlinarith
    calc |sl_w| * |quiescentVar h σ₀ ξ τ - Y₀| / (quiescentVar h σ₀ ξ τ * Y₀)
        ≤ M_d * ε₁ / 1 := div_le_div₀ (by positivity) h1 zero_lt_one hden
      _ = M_d * ε₁ := div_one _
      _ < ε / 4 := h2.trans_lt h3
  rw [Real.dist_eq, h_sl_eq]
  have heq : -sl_w / quiescentVar h σ₀ ξ τ - -d₀ / Y₀ =
      (d₀ - sl_w) / Y₀ + sl_w * (quiescentVar h σ₀ ξ τ - Y₀) /
        (quiescentVar h σ₀ ξ τ * Y₀) := by
    field_simp [hYξ_pos.ne', hY₀_pos.ne']; ring
  rw [heq]
  calc |(d₀ - sl_w) / Y₀ + sl_w * (quiescentVar h σ₀ ξ τ - Y₀) /
          (quiescentVar h σ₀ ξ τ * Y₀)|
      ≤ |(d₀ - sl_w) / Y₀| +
          |sl_w * (quiescentVar h σ₀ ξ τ - Y₀) / (quiescentVar h σ₀ ξ τ * Y₀)| :=
        abs_add_le _ _
    _ = |sl_w - d₀| / Y₀ +
          |sl_w| * |quiescentVar h σ₀ ξ τ - Y₀| / (quiescentVar h σ₀ ξ τ * Y₀) := by
        rw [abs_div, abs_sub_comm d₀ sl_w, abs_of_pos hY₀_pos, abs_div, abs_mul,
          abs_of_pos (mul_pos hYξ_pos hY₀_pos)]
    _ < ε / 4 + ε / 4 := add_lt_add hterm1 hterm2
    _ < ε := by linarith

/-- Differentiability of `ρ ↦ quiescentProfile h σ₀ σQ ρ r` at `ρ > 0` for any `r ∈ ℝ`. -/
theorem hasDerivAt_quiescentProfile_rho {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    HasDerivAt (fun τ ↦ quiescentProfile h σ₀ σQ τ r)
      ((-deriv (quiescentProfile h σ₀ σQ ρ) ρ /
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) ρ) *
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) r) ρ := by
  have hd_comp := (hasDerivAt_quiescentIVP_a hA1
    (quiescentShootParam_spec hA1 hQ hρ).1.1 (r := r)).comp ρ
    (hasDerivAt_quiescentShootParam hA1 hQ hρ)
  refine (hd_comp.congr_of_eventuallyEq ?_).congr_deriv (mul_comm _ _)
  filter_upwards [Ioi_mem_nhds hρ] with τ hτ
  have hτ' : 0 < τ := hτ
  simp [quiescentProfile_def, ite_eq_left hτ']

lemma quiescentRhoDeriv_eq {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    quiescentRhoDeriv h σ₀ σQ ρ r =
      (-deriv (quiescentProfile h σ₀ σQ ρ) ρ /
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) ρ) *
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) r :=
  (hasDerivAt_quiescentProfile_rho hA1 hQ hρ).deriv

/-- Strict negativity `V_ρ(r, ρ) < 0` for all `ρ > 0` and `r ≥ 0`. -/
theorem quiescentRhoDeriv_neg {f h : ℝ → ℝ} {σ₀ σQ ρ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hr : 0 ≤ r) :
    quiescentRhoDeriv h σ₀ σQ ρ r < 0 := by
  rw [quiescentRhoDeriv_eq hA1 hQ hρ]
  have hd := deriv_quiescentProfile_pos hA1 hQ hρ ρ (right_mem_Ioc.mpr hρ)
  have hYρ := quiescentVar_ge_one hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1.le hρ.le
  have hYr := quiescentVar_ge_one hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1.le hr
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (by positivity))
    (by positivity)

/-- Boundary relation `V_ρ(ρ, ρ) = -V_r(ρ, ρ)` obtained by differentiating `V(ρ, ρ) = σ_Q`. -/
theorem quiescentRhoDeriv_at_rho {f h : ℝ → ℝ} {σ₀ σQ ρ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) :
    quiescentRhoDeriv h σ₀ σQ ρ ρ = -deriv (quiescentProfile h σ₀ σQ ρ) ρ := by
  rw [quiescentRhoDeriv_eq hA1 hQ hρ]
  have hYρ := quiescentVar_ge_one hA1 (quiescentShootParam_spec hA1 hQ hρ).1.1.le hρ.le
  field_simp [(zero_lt_one.trans_le hYρ).ne']

/-- Lemma 2.1(ii): for any fixed `r ≥ 0`, `ρ ↦ V(r, ρ)` is strictly decreasing on
`[r, +∞) ∩ (0, +∞)`. -/
theorem strictAntiOn_quiescentProfile_rho {f h : ℝ → ℝ} {σ₀ σQ r : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hr : 0 ≤ r) :
    StrictAntiOn (fun ρ ↦ quiescentProfile h σ₀ σQ ρ r) (Ici r ∩ Ioi 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ h12
  have hρ₁' : 0 < ρ₁ := hρ₁.2
  have hρ₂' : 0 < ρ₂ := hρ₂.2
  dsimp only
  simp only [quiescentProfile_def, ite_eq_left hρ₁', ite_eq_left hρ₂']
  exact quiescentIVP_strictMono_a hA1 hr (strictAntiOn_quiescentShootParam hA1 hQ hρ₁' hρ₂' h12)

lemma continuousOn_quiescentRhoDeriv_r {f h : ℝ → ℝ} {σ₀ σQ ρ T : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hρ : 0 < ρ) (hT : 0 ≤ T) :
    ContinuousOn (quiescentRhoDeriv h σ₀ σQ ρ) (Icc 0 T) := by
  have heq : EqOn (quiescentRhoDeriv h σ₀ σQ ρ)
      (fun x ↦ (-deriv (quiescentProfile h σ₀ σQ ρ) ρ /
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) ρ) *
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ ρ) x) (Icc 0 T) := fun x _ ↦
    quiescentRhoDeriv_eq hA1 hQ hρ
  exact (continuousOn_const.mul (continuousOn_quiescentVar hA1
    (quiescentShootParam_spec hA1 hQ hρ).1.1.le hT)).congr heq

lemma continuousOn_quiescentIVP_pair {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ quiescentIVP h σ₀ p.1 p.2) (univ ×ˢ Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨a₀, r₀⟩ ⟨_, hr₀ : 0 ≤ r₀⟩ ε hε
  obtain ⟨C, hC0, hC⟩ := quiescentIVP_lipschitz_a hA1 (show 0 ≤ r₀ + 1 by linarith)
  obtain ⟨δ_r, hδ_r, hb_r⟩ := Metric.continuousOn_iff.mp
    (continuousOn_quiescentIVP hA1 (a := a₀) (show 0 ≤ r₀ + 1 by linarith))
    r₀ ⟨hr₀, by linarith⟩ (ε / 2) (half_pos hε)
  refine ⟨min 1 (min δ_r (ε / (2 * C))), lt_min one_pos (lt_min hδ_r (by positivity)), ?_⟩
  rintro ⟨a, r⟩ ⟨_, hr : 0 ≤ r⟩ hdist
  have ha_lt : |a - a₀| < ε / (2 * C) := by
    have h1 : dist a a₀ ≤ dist (a, r) (a₀, r₀) := le_max_left _ _
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using h1)
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_lt : dist r r₀ < δ_r :=
    lt_of_le_of_lt (le_max_right (dist a a₀) (dist r r₀))
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_le : r ≤ r₀ + 1 := by
    have h1 : dist r r₀ < 1 :=
      lt_of_le_of_lt (le_max_right (dist a a₀) (dist r r₀)) (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
  have h1 : |quiescentIVP h σ₀ a r - quiescentIVP h σ₀ a₀ r| < ε / 2 :=
    (hC a a₀ r ⟨hr, hr_le⟩).trans_lt
      (by calc C * |a - a₀| < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left ha_lt hC0
        _ = ε / 2 := by field_simp [hC0.ne'])
  have h2 := hb_r r ⟨hr, hr_le⟩ hr_lt
  rw [Real.dist_eq] at h2 ⊢
  calc |quiescentIVP h σ₀ a r - quiescentIVP h σ₀ a₀ r₀|
      ≤ |quiescentIVP h σ₀ a r - quiescentIVP h σ₀ a₀ r| +
          |quiescentIVP h σ₀ a₀ r - quiescentIVP h σ₀ a₀ r₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves _

lemma continuousOn_quiescentShootParam {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContinuousOn (quiescentShootParam h σ₀ σQ) (Ioi 0) := fun ρ (hρ : 0 < ρ) ↦
  (continuousAt_quiescentShootParam hA1 hQ hρ).continuousWithinAt

/-- Joint continuity of `(ρ, r) ↦ V(r, ρ)` on `(0, +∞) × [0, +∞)`. -/
lemma continuousOn_quiescentProfile_pair {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ quiescentProfile h σ₀ σQ p.1 p.2) (Ioi 0 ×ˢ Ici 0) := by
  have hc : ContinuousOn
      (fun p : ℝ × ℝ ↦ quiescentIVP h σ₀ (quiescentShootParam h σ₀ σQ p.1) p.2)
      (Ioi 0 ×ˢ Ici 0) :=
    (continuousOn_quiescentIVP_pair hA1).comp
      (((continuousOn_quiescentShootParam hA1 hQ).comp continuousOn_fst
        fun p (hp : p ∈ Ioi 0 ×ˢ Ici 0) ↦ hp.1).prodMk continuousOn_snd)
      fun _ hp ↦ ⟨trivial, hp.2⟩
  exact hc.congr fun p hp ↦ by
    dsimp only; simp [quiescentProfile_def, ite_eq_left (show 0 < p.1 from hp.1)]

lemma continuousOn_quiescentFlux_pos {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContinuousOn (quiescentFlux h σ₀ σQ) (Ioi 0) := by
  have heq : EqOn (quiescentFlux h σ₀ σQ)
      (fun ρ ↦ ρ * ∫ u in (0 : ℝ)..1, u ^ 2 * h (quiescentProfile h σ₀ σQ ρ (ρ * u)))
      (Ioi 0) := fun ρ (hρ : 0 < ρ) ↦ by
    rw [quiescentFlux_def, ite_eq_left hρ,
      deriv_quiescentProfile_eq_integral hA1 hQ hρ ρ (right_mem_Ioc.mpr hρ),
      ← r_mul_integral_unit_sq (fun s ↦ h (quiescentProfile h σ₀ σQ ρ s)) hρ.ne']
  refine ContinuousOn.congr ?_ heq
  intro ρ₀ (hρ₀ : 0 < ρ₀)
  have hm : ∀ p ∈ Icc (ρ₀ / 2) (2 * ρ₀) ×ˢ Icc (0 : ℝ) 1,
      (p.1, p.1 * p.2) ∈ Ioi 0 ×ˢ Ici 0 := fun p hp ↦
    ⟨lt_of_lt_of_le (half_pos hρ₀) hp.1.1,
      mul_nonneg (le_trans (half_pos hρ₀).le hp.1.1) hp.2.1⟩
  have hp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ quiescentProfile h σ₀ σQ p.1 (p.1 * p.2))
      (Icc (ρ₀ / 2) (2 * ρ₀) ×ˢ Icc 0 1) :=
    (continuousOn_quiescentProfile_pair hA1 hQ).comp
      (continuousOn_fst.prodMk (continuousOn_fst.mul continuousOn_snd)) hm
  have hint : ContinuousOn
      (fun ρ ↦ ρ * ∫ u in (0 : ℝ)..1, u ^ 2 * h (quiescentProfile h σ₀ σQ ρ (ρ * u)))
      (Icc (ρ₀ / 2) (2 * ρ₀)) :=
    continuousOn_id.mul (continuousOn_integral_unit ((continuousOn_snd.pow 2).mul
      (hA1.contDiffOn_h.continuousOn.comp hp_cont fun p hp ↦ by
        have hρ1 : 0 < p.1 := (hm p hp).1
        rw [quiescentProfile_def, ite_eq_left hρ1]
        exact (quiescentShootParam_spec hA1 hQ hρ1).1.1.le.trans (quiescentIVP_ge_init hA1 _)))
      isCompact_Icc)
  exact (hint.continuousAt (Icc_mem_nhds (half_lt_self hρ₀) (by linarith))).continuousWithinAt

lemma continuousOn_quiescentVar_pair {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ quiescentVar h σ₀ p.1 p.2) (Ici σ₀ ×ˢ Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨a₀, r₀⟩ ⟨ha₀ : σ₀ ≤ a₀, hr₀ : 0 ≤ r₀⟩ ε hε
  let T := r₀ + 1; have hT : 0 ≤ T := by linarith
  obtain ⟨δ_r, hδ_r, hb_r⟩ := Metric.continuousOn_iff.mp
    (continuousOn_quiescentVar hA1 ha₀ hT) r₀ ⟨hr₀, by linarith⟩ (ε / 2) (half_pos hε)
  obtain ⟨δ_a, hδ_a, hb_a⟩ := tendstoUniformlyOn_quiescentVar hA1 ha₀ hT (half_pos hε)
  refine ⟨min 1 (min δ_r δ_a), lt_min one_pos (lt_min hδ_r hδ_a), ?_⟩
  rintro ⟨a, r⟩ ⟨ha : σ₀ ≤ a, hr : 0 ≤ r⟩ hdist
  have ha_lt : |a - a₀| < δ_a := by
    have h1 : dist a a₀ ≤ dist (a, r) (a₀, r₀) := le_max_left _ _
    exact lt_of_le_of_lt (by simpa [Real.dist_eq] using h1)
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_lt : dist r r₀ < δ_r :=
    lt_of_le_of_lt (le_max_right (dist a a₀) (dist r r₀))
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_le : r ≤ T := by
    have h1 : dist r r₀ < 1 :=
      lt_of_le_of_lt (le_max_right (dist a a₀) (dist r r₀)) (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h1; dsimp [T]; linarith [(abs_lt.mp h1).2]
  have h1 : |quiescentVar h σ₀ a r - quiescentVar h σ₀ a₀ r| < ε / 2 := by
    rw [abs_sub_comm]
    exact hb_a a ha ha_lt r ⟨hr, hr_le⟩
  have h2 := hb_r r ⟨hr, hr_le⟩ hr_lt
  rw [Real.dist_eq] at h2 ⊢
  calc |quiescentVar h σ₀ a r - quiescentVar h σ₀ a₀ r₀|
      ≤ |quiescentVar h σ₀ a r - quiescentVar h σ₀ a₀ r| +
          |quiescentVar h σ₀ a₀ r - quiescentVar h σ₀ a₀ r₀| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves _

lemma continuous_quiescentRhoDeriv_pair {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ quiescentRhoDeriv h σ₀ σQ p.1 p.2) (Ioi 0 ×ˢ Ici 0) := by
  have ha_cont : ContinuousOn (fun p : ℝ × ℝ ↦ quiescentShootParam h σ₀ σQ p.1)
      (Ioi 0 ×ˢ Ici 0) :=
    ContinuousOn.comp (g := quiescentShootParam h σ₀ σQ) (f := Prod.fst)
      (continuousOn_quiescentShootParam hA1 hQ) continuousOn_fst
      fun _ (hp : _ ∈ Ioi 0 ×ˢ Ici 0) ↦ hp.1
  have hflux : ContinuousOn (fun p : ℝ × ℝ ↦ -quiescentFlux h σ₀ σQ p.1)
      (Ioi 0 ×ˢ Ici 0) :=
    ContinuousOn.neg (ContinuousOn.comp (g := quiescentFlux h σ₀ σQ) (f := Prod.fst)
      (continuousOn_quiescentFlux_pos hA1 hQ) continuousOn_fst
      fun _ (hp : _ ∈ Ioi 0 ×ˢ Ici 0) ↦ hp.1)
  have hYρ : ContinuousOn
      (fun p : ℝ × ℝ ↦ quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ p.1) p.1)
      (Ioi 0 ×ˢ Ici 0) :=
    ContinuousOn.comp (g := fun q : ℝ × ℝ ↦ quiescentVar h σ₀ q.1 q.2)
      (f := fun p : ℝ × ℝ ↦ (quiescentShootParam h σ₀ σQ p.1, p.1))
      (continuousOn_quiescentVar_pair hA1) (ha_cont.prodMk continuousOn_fst)
      fun p (hp : p ∈ Ioi 0 ×ˢ Ici 0) ↦
        ⟨(quiescentShootParam_spec hA1 hQ hp.1).1.1.le, hp.1.le⟩
  have hYr : ContinuousOn
      (fun p : ℝ × ℝ ↦ quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ p.1) p.2)
      (Ioi 0 ×ˢ Ici 0) :=
    ContinuousOn.comp (g := fun q : ℝ × ℝ ↦ quiescentVar h σ₀ q.1 q.2)
      (f := fun p : ℝ × ℝ ↦ (quiescentShootParam h σ₀ σQ p.1, p.2))
      (continuousOn_quiescentVar_pair hA1) (ha_cont.prodMk continuousOn_snd)
      fun p (hp : p ∈ Ioi 0 ×ˢ Ici 0) ↦
        ⟨(quiescentShootParam_spec hA1 hQ hp.1).1.1.le, hp.2⟩
  have hdiv : ContinuousOn
      (fun p : ℝ × ℝ ↦ (-quiescentFlux h σ₀ σQ p.1) /
        quiescentVar h σ₀ (quiescentShootParam h σ₀ σQ p.1) p.1) (Ioi 0 ×ˢ Ici 0) :=
    hflux.div hYρ fun p (hp : p ∈ Ioi 0 ×ˢ Ici 0) ↦ (zero_lt_one.trans_le
      (quiescentVar_ge_one hA1 (quiescentShootParam_spec hA1 hQ hp.1).1.1.le hp.1.le)).ne'
  refine (hdiv.mul hYr).congr ?_
  rintro ⟨ρ, r⟩ ⟨hρ : 0 < ρ, _⟩
  dsimp only [Pi.mul_apply]
  rw [quiescentRhoDeriv_eq hA1 hQ hρ, quiescentFlux_def, ite_eq_left hρ]

end Papers.arxiv_2501_04212
