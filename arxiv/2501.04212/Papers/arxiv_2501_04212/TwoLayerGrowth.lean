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

public import Papers.arxiv_2501_04212.OneLayerThreshold
public import Papers.arxiv_2501_04212.TwoLayerShooting

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Layer Growth Functional `F₂(R)` and Lemma 2.4

Formalizes `twoLayerGrowthFunc` (`(2.10)`), `C¹` regularity and strict decrease `F₂'(R) < 0` on
`(R_c, +∞)` (`(2.13)`), right-continuity and `O((R - R_c))` boundary estimates at `R_c`,
asymptotic limit `F₂(R) → -(ν / 3)` (`(2.12)`), and Lemma 2.4 for
`arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 2 (`(2.10)`–`(2.13)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Two-Layer Growth Functional `F₂(R)` and Derivative `(2.13)` -/

/-- Two-layer tumor growth functional `F₂(R)` for `R ≥ R_c` (`(2.10)`). -/
noncomputable def twoLayerGrowthFunc (f h g : ℝ → ℝ) (σ₀ σQ σBar ν R : ℝ) : ℝ :=
  (1 / R ^ 3) * ((∫ r in (twoLayerCoreRadius f h σ₀ σQ σBar R)..R,
      g (twoLayerProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R) r) * r ^ 2) -
    ν / 3 * (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 3)

theorem twoLayerGrowthFunc_def (f h g : ℝ → ℝ) (σ₀ σQ σBar ν R : ℝ) :
    twoLayerGrowthFunc f h g σ₀ σQ σBar ν R =
      (1 / R ^ 3) * ((∫ r in (twoLayerCoreRadius f h σ₀ σQ σBar R)..R,
          g (twoLayerProfile f h σ₀ σQ (twoLayerCoreRadius f h σ₀ σQ σBar R) r) * r ^ 2) -
        ν / 3 * (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 3) := by rfl

theorem twoLayerGrowthFunc_eq_unit {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σBar : ℝ} (ν : ℝ) {R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar ≤ R) :
    twoLayerGrowthFunc f h g σ₀ σQ σBar ν R =
      (∫ s in (twoLayerEta f h σ₀ σQ σBar R)..1,
          g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2) -
        ν / 3 * (twoLayerEta f h σ₀ σQ σBar R) ^ 3 := by
  have hR_pos := (criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar).trans_le hR
  set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R; set η := twoLayerEta f h σ₀ σQ σBar R
  have hηR := twoLayerEta_mul_radius hA1 hQ hQBar hR
  have hρ0 := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR).1
  have hsub := intervalIntegral.mul_integral_comp_mul_right (a := η) (b := 1) (c := R)
    (f := fun r ↦ g (twoLayerProfile f h σ₀ σQ ρ r) * r ^ 2)
  have hcongr : ∫ s in η..1, g (twoLayerProfile f h σ₀ σQ ρ (s * R)) * (s * R) ^ 2 =
      R ^ 2 * ∫ s in η..1, g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (twoLayerEta_lt_one_of_le hA1 hQ hQBar hR).le] at hs
    rw [twoLayerScaledProfile_eq_proliferating]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rw [twoLayerProfile_of_le _ _ _ _ hηR.le]
      rcases eq_or_lt_of_le hρ0 with h0 | hpos
      · have h0' : twoLayerCoreRadius f h σ₀ σQ σBar R = 0 := h0.symm
        rw [hηR, h0', quiescentProfile_of_nonpos le_rfl, proliferatingProfile_zero,
          shellSolZero_at_zero hA1.isConsumptionRate_f]
        have hη0 : η = 0 := by
          have : η * R = 0 := by rw [hηR]; exact h0'
          exact (mul_eq_zero.mp this).resolve_right hR_pos.ne'
        rw [show twoLayerEta f h σ₀ σQ σBar R = η from rfl, hη0]; ring
      · rw [hηR, quiescentProfile_at_rho hA1 hQ hpos, proliferatingProfile_at_rho hA1 hρ0]
        rw [← hηR]; ring
    · have hgt' : ρ < s * R := by
        dsimp [ρ]; rw [← hηR]; exact mul_lt_mul_of_pos_right hgt hR_pos
      rw [twoLayerProfile_of_gt _ _ _ _ hgt']
      ring
  rw [one_mul, hηR, hcongr] at hsub
  have hint_eq : ∫ r in ρ..R, g (twoLayerProfile f h σ₀ σQ ρ r) * r ^ 2 =
      R ^ 3 * ∫ s in η..1, g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2 := by
    calc ∫ r in ρ..R, g (twoLayerProfile f h σ₀ σQ ρ r) * r ^ 2
        = R * (R ^ 2 * ∫ s in η..1, g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2) :=
          hsub.symm
      _ = R ^ 3 * ∫ s in η..1, g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2 := by ring
  have hρ3 : ρ ^ 3 = R ^ 3 * η ^ 3 := by dsimp [ρ]; rw [← hηR]; ring
  rw [twoLayerGrowthFunc_def, hint_eq, hρ3]; field_simp [hR_pos.ne']

theorem twoLayerGrowthFunc_at_criticalRadius {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σBar : ℝ}
    (ν : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    twoLayerGrowthFunc f h g σ₀ σQ σBar ν (criticalRadius f σ₀ σQ σBar) =
      criticalGrowthFunc f g σ₀ σQ σBar := by
  rw [twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar le_rfl, twoLayerEta_at_criticalRadius,
    zero_pow (by decide), mul_zero, sub_zero, criticalGrowthFunc_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [twoLayerScaledProfile_eq_proliferating, twoLayerCoreRadius_at_criticalRadius,
      proliferatingProfile_zero, criticalScaledProfile_def]

private lemma twoLayerGrowthFunc_deriv_aux {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar ν : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde) (hQ : σ₀ < σQ)
    (hQBar : σQ < σBar) :
    (∀ R₀ > criticalRadius f σ₀ σQ σBar, HasDerivAt (twoLayerGrowthFunc f h g σ₀ σQ σBar ν)
      ((∫ s in (twoLayerEta f h σ₀ σQ σBar R₀)..1,
          derivWithin g (Ici σ₀) (twoLayerScaledProfile f h σ₀ σQ σBar R₀ s) *
            deriv (fun R ↦ twoLayerScaledProfile f h σ₀ σQ σBar R s) R₀ * s ^ 2) -
        (g σQ + ν) * (twoLayerEta f h σ₀ σQ σBar R₀) ^ 2 *
          deriv (twoLayerEta f h σ₀ σQ σBar) R₀) R₀) ∧
      ContDiffOn ℝ 1 (twoLayerGrowthFunc f h g σ₀ σQ σBar ν)
        (Ioi (criticalRadius f σ₀ σQ σBar)) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  set η := twoLayerEta f h σ₀ σQ σBar; set u := twoLayerScaledProfile f h σ₀ σQ σBar
  have hη_c1 := contDiffOn_twoLayerEta hA1 hQ hQBar
  have hu_c1 := (twoLayer_shooting_props hA1 hQ hQBar).2.2.2.1
  have hc_u_prod : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Ioi 0 ×ˢ Ioi Rc) :=
    hu_c1.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩
  have h_local : ∀ R₀ > Rc, ∃ A δ : ℝ, 0 < A ∧ A < η R₀ ∧ 0 < δ ∧
      Icc (R₀ - δ) (R₀ + δ) ⊆ Ioi Rc ∧ MapsTo η (Icc (R₀ - δ) (R₀ + δ)) (Icc A 1) ∧
      (∀ p ∈ Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ), σ₀ < u p.2 p.1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun R' ↦ u R' p.1) p.2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) := by
    intro R₀ hR₀
    have hη₀ := twoLayerEta_mem_Ioo hA1 hQ hQBar hR₀
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.mp
      ((continuousOn_iff_continuous_domRestrict.mp hc_u_prod).isOpen_preimage (Ioi σ₀) isOpen_Ioi)
    have h_open_u : IsOpen {p : ℝ × ℝ | p ∈ Ioi (0 : ℝ) ×ˢ Ioi Rc ∧ σ₀ < u p.2 p.1} := by
      suffices h_eq : {p : ℝ × ℝ | p ∈ Ioi (0 : ℝ) ×ˢ Ioi Rc ∧ σ₀ < u p.2 p.1} =
          (Ioi (0 : ℝ) ×ˢ Ioi Rc) ∩ W from h_eq ▸ (isOpen_Ioi.prod isOpen_Ioi).inter hWo
      ext p
      refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, h⟩ ↦ ⟨hp, ?_⟩⟩
      · have := congrArg (fun S ↦ (⟨p, hp⟩ : (Ioi (0 : ℝ) ×ˢ Ioi Rc)) ∈ S) hW
        simpa using this.mpr h
      · have := congrArg (fun S ↦ (⟨p, hp⟩ : (Ioi (0 : ℝ) ×ˢ Ioi Rc)) ∈ S) hW
        simpa using this.mp h
    obtain ⟨U, V, hUo, hVo, hIU, hRV, hUV⟩ := generalized_tube_lemma isCompact_Icc
      isCompact_singleton h_open_u fun p hp ↦
        ⟨⟨hη₀.1.trans_le hp.1.1, by rwa [mem_singleton_iff.mp hp.2]⟩,
          hQ.trans_le (mem_singleton_iff.mp hp.2 ▸
            twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR₀.le hp.1.1)⟩
    obtain ⟨δ₂, _, hball_U⟩ := Metric.isOpen_iff.mp hUo (η R₀) (hIU ⟨le_rfl, hη₀.2.le⟩)
    obtain ⟨δ₃, hδ₃, hball_V⟩ := Metric.isOpen_iff.mp hVo R₀ (hRV rfl)
    set A : ℝ := max (η R₀ / 2) (η R₀ - δ₂ / 2)
    have hA_lt : A < η R₀ := max_lt (half_lt_self hη₀.1) (by linarith)
    have hA_pos : 0 < A := lt_max_of_lt_left (half_pos hη₀.1)
    obtain ⟨δ₄, hδ₄, hball_η⟩ := Metric.continuousWithinAt_iff.mp (hη_c1.continuousOn R₀ hR₀)
      (η R₀ - A) (sub_pos.mpr hA_lt)
    set δ := min (min ((R₀ - Rc) / 2) (δ₃ / 2)) (min (δ₄ / 2) 1)
    have hδ : 0 < δ := lt_min (lt_min (half_pos (sub_pos.mpr hR₀)) (half_pos hδ₃))
      (lt_min (half_pos hδ₄) one_pos)
    have hδ_rc : δ ≤ (R₀ - Rc) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_3 : δ ≤ δ₃ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_4 : δ ≤ δ₄ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hR_sub : Icc (R₀ - δ) (R₀ + δ) ⊆ Ioi Rc := fun R hR ↦
      mem_Ioi.mpr (by linarith [hR.1, hδ_rc, sub_pos.mpr hR₀])
    have hR_V : Icc (R₀ - δ) (R₀ + δ) ⊆ V := fun R hR ↦ hball_V <| by
      rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr
        ⟨by linarith [hR.1, hδ_3, hδ₃], by linarith [hR.2, hδ_3, hδ₃]⟩
    have hIcc_U : Icc A 1 ⊆ U := fun s hs ↦ (le_or_gt (η R₀) s).elim
      (fun hge ↦ hIU ⟨hge, hs.2⟩) fun hlt ↦ hball_U <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
        linarith [hs.1, le_max_right (η R₀ / 2) (η R₀ - δ₂ / 2)]
    have h_maps : MapsTo η (Icc (R₀ - δ) (R₀ + δ)) (Icc A 1) := fun R hR ↦ by
      have hηR := twoLayerEta_mem_Ioo hA1 hQ hQBar (hR_sub hR)
      have hball := hball_η (hR_sub hR) (by
        rw [Real.dist_eq]; exact abs_lt.mpr
          ⟨by linarith [hR.1, hδ_4, hδ₄], by linarith [hR.2, hδ_4, hδ₄]⟩)
      rw [Real.dist_eq] at hball; exact ⟨by linarith [(abs_lt.mp hball).1], hηR.2.le⟩
    have hdu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun R' ↦ u R' p.1) p.2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) := by
      have hsub : ∀ p ∈ Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ), (p.2, p.1) ∈ Ioi Rc ×ˢ Ioi 0 :=
        fun p hp ↦ ⟨hR_sub hp.2, hA_pos.trans_le hp.1.1⟩
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        ((hu_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp
          (continuousOn_snd.prodMk continuousOn_fst) hsub)).congr fun p hp ↦ ?_
      have hd := (hu_c1.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds (hsub p hp))
        ).differentiableAt one_ne_zero
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp p.2
        ((hasFDerivAt_id p.2).prodMk (hasFDerivAt_const p.1 p.2))).hasDerivAt.deriv
    exact ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, h_maps,
      fun p hp ↦ (hUV ⟨hIcc_U hp.1, hR_V hp.2⟩).2,
      hc_u_prod.mono fun p hp ↦ ⟨hA_pos.trans_le hp.1.1, hR_sub hp.2⟩, hdu_cont⟩
  have h_deriv : ∀ R₀ > Rc, HasDerivAt (twoLayerGrowthFunc f h g σ₀ σQ σBar ν)
      ((∫ s in (η R₀)..1, derivWithin g (Ici σ₀) (u R₀ s) * deriv (fun R ↦ u R s) R₀ * s ^ 2) -
        (g σQ + ν) * (η R₀) ^ 2 * deriv η R₀) R₀ := by
    intro R₀ hR₀
    obtain ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, h_maps, hu_gt, hu_cont, hdu_cont⟩ := h_local R₀ hR₀
    have hη₀ := twoLayerEta_mem_Ioo hA1 hQ hQBar hR₀
    have hg_da : ∀ s ∈ Icc A 1, ∀ R ∈ Icc (R₀ - δ) (R₀ + δ),
        HasDerivAt (fun τ ↦ g (u τ s) * s ^ 2)
          (derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) R := by
      intro s hs R hR
      have hmem : Ici σ₀ ∈ 𝓝 (u R s) :=
        mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hu_gt (s, R) ⟨hs, hR⟩⟩
      have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
      have hdu : HasDerivAt (fun τ ↦ u τ s) (deriv (fun R' ↦ u R' s) R) R := by
        have hd := (hu_c1.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
          (show (R, s) ∈ Ioi Rc ×ˢ Ioi (0 : ℝ) from
            ⟨hR_sub hR, hA_pos.trans_le hs.1⟩))).differentiableAt one_ne_zero
        have hc := (hd.hasFDerivAt.comp R ((hasFDerivAt_id R).prodMk
          (hasFDerivAt_const s R))).hasDerivAt
        dsimp only [Function.comp_def] at hc
        exact hc.differentiableAt.hasDerivAt
      exact (hdg.comp R hdu).mul_const (s ^ 2)
    have hF_cont : ContinuousOn (uncurry fun s R ↦ g (u R s) * s ^ 2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) :=
      ((hA2.contDiffOn_g.continuousOn.comp hu_cont fun p hp ↦ (hu_gt p hp).le).mul
        (continuousOn_fst.pow 2))
    have hFt_cont : ContinuousOn (uncurry fun s R ↦
        derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) :=
      (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
        fun p hp ↦ (hu_gt p hp).le).mul hdu_cont).mul (continuousOn_fst.pow 2)
    have hη_da := ((hη_c1.contDiffAt (isOpen_Ioi.mem_nhds hR₀)).differentiableAt
      one_ne_zero).hasDerivAt
    have h_int_da := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hδ hF_cont hFt_cont
      hg_da ⟨hA_lt.le.trans hη₀.2.le, le_rfl⟩
      (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) h_maps) hη_da
    have h_cube_da : HasDerivAt (fun R ↦ ν / 3 * (η R) ^ 3) (ν * (η R₀) ^ 2 * deriv η R₀) R₀ :=
      ((hη_da.pow 3).const_mul (ν / 3)).congr_deriv (by simp; ring)
    have hev : twoLayerGrowthFunc f h g σ₀ σQ σBar ν =ᶠ[𝓝 R₀]
        fun R ↦ (∫ s in (η R)..1, g (u R s) * s ^ 2) - ν / 3 * (η R) ^ 3 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R (hR : Rc < R) ↦
        twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar hR.le
    have hval : (-(g (u R₀ (η R₀)) * (η R₀) ^ 2) * deriv η R₀ +
        ∫ s in (η R₀)..1, derivWithin g (Ici σ₀) (u R₀ s) * deriv (fun R ↦ u R s) R₀ * s ^ 2) -
        ν * (η R₀) ^ 2 * deriv η R₀ =
        (∫ s in (η R₀)..1, derivWithin g (Ici σ₀) (u R₀ s) * deriv (fun R ↦ u R s) R₀ * s ^ 2) -
          (g σQ + ν) * (η R₀) ^ 2 * deriv η R₀ := by
      rw [show u R₀ (η R₀) = σQ from twoLayerScaledProfile_at_eta hA1 hQ hQBar hR₀.le]; ring
    exact ((h_int_da.sub h_cube_da).congr_of_eventuallyEq hev).congr_deriv hval
  refine ⟨h_deriv, (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi (n := 0)).mpr ⟨fun R hR ↦
    (h_deriv R hR).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    contDiffOn_zero.mpr fun R₀ hR₀ ↦ ?_⟩⟩
  obtain ⟨A, δ, _, hA_lt, hδ, hR_sub, h_maps, hu_gt, hu_cont, hdu_cont⟩ := h_local R₀ hR₀
  have hη₀ := twoLayerEta_mem_Ioo hA1 hQ hQBar hR₀
  have hF_c : ContinuousOn (uncurry fun s R ↦
      derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2)
      (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) :=
    (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
      fun p hp ↦ (hu_gt p hp).le).mul hdu_cont).mul (continuousOn_fst.pow 2)
  have h_int_cont : ContinuousAt (fun R ↦ ∫ s in (η R)..1,
      derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) R₀ :=
    (intervalIntegral.continuousOn_integral_of_continuousOn hF_c (hη_c1.continuousOn.mono hR_sub)
      continuousOn_const h_maps fun _ _ ↦ ⟨hA_lt.le.trans hη₀.2.le, le_rfl⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have h_tot_cont : ContinuousAt (fun R ↦
      (∫ s in (η R)..1, derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) -
        (g σQ + ν) * (η R) ^ 2 * deriv η R) R₀ :=
    h_int_cont.sub ((continuousAt_const.mul ((hη_c1.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hR₀)).pow 2)).mul ((hη_c1.continuousOn_deriv_of_isOpen
        isOpen_Ioi le_rfl).continuousAt (isOpen_Ioi.mem_nhds hR₀)))
  have hev : (fun R ↦ (∫ s in (η R)..1,
      derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) -
      (g σQ + ν) * (η R) ^ 2 * deriv η R) =ᶠ[𝓝 R₀]
      deriv (twoLayerGrowthFunc f h g σ₀ σQ σBar ν) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R hR ↦ (h_deriv R hR).deriv.symm
  exact (h_tot_cont.congr hev).continuousWithinAt

theorem contDiffOn_twoLayerGrowthFunc {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContDiffOn ℝ 1 (twoLayerGrowthFunc f h g σ₀ σQ σBar ν)
      (Ioi (criticalRadius f σ₀ σQ σBar)) :=
  (twoLayerGrowthFunc_deriv_aux g hA1 hA2 hQ hQBar).2

/-- Negativity `F₂'(R) < 0` for all `R > R_c` (`(2.13)`). -/
theorem deriv_twoLayerGrowthFunc_neg {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν R : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR : criticalRadius f σ₀ σQ σBar < R) :
    deriv (twoLayerGrowthFunc f h g σ₀ σQ σBar ν) R < 0 := by
  rw [((twoLayerGrowthFunc_deriv_aux g hA1 hA2 hQ hQBar).1 R hR).deriv]
  set η := twoLayerEta f h σ₀ σQ σBar R; set u := twoLayerScaledProfile f h σ₀ σQ σBar R
  have hη := twoLayerEta_mem_Ioo hA1 hQ hQBar hR
  have hu_c1 := (twoLayer_shooting_props hA1 hQ hQBar).2.2.2.1
  have hu_cont := (lem2_3_existsUnique hA1 hQ hQBar hR.le).1.continuousOn
  have hdu_cont :
      ContinuousOn (fun s ↦ deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R)
      (Icc η 1) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hu_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun s (hs : s ∈ Icc η 1) ↦ ⟨hR, hη.1.trans_le hs.1⟩)).congr fun s hs ↦ ?_
    have hd := (hu_c1.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
      (show (R, s) ∈ Ioi (criticalRadius f σ₀ σQ σBar) ×ˢ Ioi 0 from ⟨hR, hη.1.trans_le hs.1⟩))
      ).differentiableAt one_ne_zero
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp R
      ((hasFDerivAt_id R).prodMk (hasFDerivAt_const s R))).hasDerivAt.deriv
  have hd_neg := (lem2_3_i hA1 hQ hQBar).2.1 R hR
  have hu_eta := twoLayerScaledProfile_at_eta hA1 hQ hQBar hR.le
  have hu01 : u η < u 1 := by
    change twoLayerScaledProfile f h σ₀ σQ σBar R (twoLayerEta f h σ₀ σQ σBar R) <
      twoLayerScaledProfile f h σ₀ σQ σBar R 1
    rw [hu_eta, twoLayerScaledProfile_at_one hA1 hQ hQBar hR.le]; exact hQBar
  have h_pos_int : 0 < ∫ s in η..1,
      derivWithin g (Ici σ₀) (u s) *
        (-deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R) * s ^ 2 := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hu01
      (hA2.contDiffOn_g.continuousOn.mono fun _ hx ↦ hQ.le.trans (hu_eta ▸ hx.1))
      fun x hx ↦ ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        (mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi,
          hQ.trans (hu_eta ▸ hx.1)⟩)).differentiableWithinAt
    have hmem_c : Ici σ₀ ∈ 𝓝 c :=
      mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hQ.trans (hu_eta ▸ hc.1)⟩
    have hc_pos : 0 < derivWithin g (Ici σ₀) c := by
      have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        hmem_c).hasDerivAt
      rw [← derivWithin_of_mem_nhds hmem_c] at hdg
      rw [hdg.deriv] at hsl; rw [hsl]
      exact div_pos (sub_pos.mpr (hA2.strictMonoOn_g (hQ.le.trans hu_eta.ge)
        (hQ.le.trans (hu_eta.ge.trans hu01.le)) hu01)) (sub_pos.mpr hu01)
    obtain ⟨s₀, hs₀, hus₀⟩ := intermediate_value_Icc hη.2.le hu_cont (Ioo_subset_Icc_self hc)
    have hs₀_gt : η < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by rw [← h0] at hus₀; linarith [hc.1]
    have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h1 ↦ by rw [h1] at hus₀; linarith [hc.2]
    refine intervalIntegral.integral_pos hη.2 ?_ (fun s hs ↦ ?_)
      ⟨s₀, hs₀, by
        have hus₀' : u s₀ = c := hus₀
        rw [hus₀']
        exact mul_pos (mul_pos hc_pos (neg_pos.mpr (hd_neg s₀ ⟨hs₀_gt, hs₀_lt⟩)))
          (sq_pos_of_pos (hη.1.trans hs₀_gt))⟩
    · exact (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
        fun s hs ↦ hQ.le.trans (twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.le hs.1)).mul
        hdu_cont.neg).mul (continuousOn_id.pow 2)
    · have hdv_nn : 0 ≤ -deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R := by
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · have hev : (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' 1) =ᶠ[𝓝 R] fun _ ↦ σBar :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR) fun R'
              (hR' : criticalRadius f σ₀ σQ σBar < R') ↦
              twoLayerScaledProfile_at_one hA1 hQ hQBar hR'.le
          rw [(hasDerivAt_const R σBar |>.congr_of_eventuallyEq hev).deriv, neg_zero]
        · exact (neg_pos.mpr (hd_neg s ⟨hs.1, hs_lt⟩)).le
      exact mul_nonneg (mul_nonneg (hA2.strictMonoOn_g.monotoneOn.derivWithin_nonneg) hdv_nn)
        (sq_nonneg s)
  have h_neg_int : ∫ s in η..1, derivWithin g (Ici σ₀) (u s) *
      deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R * s ^ 2 < 0 := by
    have heq : (fun s ↦ derivWithin g (Ici σ₀) (u s) *
        (-deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R) * s ^ 2) =
        fun s ↦ -(derivWithin g (Ici σ₀) (u s) *
          deriv (fun R' ↦ twoLayerScaledProfile f h σ₀ σQ σBar R' s) R * s ^ 2) := by
      ext s; ring
    rw [heq, intervalIntegral.integral_neg] at h_pos_int; linarith
  have h_bnd : 0 ≤ (g σQ + ν) * η ^ 2 * deriv (twoLayerEta f h σ₀ σQ σBar) R :=
    mul_nonneg (mul_nonneg hA3.g_sigmaQ_add_nu_nonneg (sq_nonneg η))
      (deriv_twoLayerEta_pos hA1 hQ hQBar hR).le
  linarith

/-! ### 2. Boundary Continuity at `R_c`, Asymptotics `(2.12)`, and Lemma 2.4 -/

theorem lipschitzOn_of_contDiffOn_Icc {F : ℝ → ℝ} {a b c d : ℝ} (hc : c < a) (_hbd : b < d)
    (hF : ContDiffOn ℝ 1 F (Ioi c)) :
    ∃ L ≥ 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x - F y| ≤ L * |x - y| := by
  by_cases hab : a ≤ b
  · have hsub : Icc a b ⊆ Ioi c := fun x hx ↦ hc.trans_le hx.1
    obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
      ((hF.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).norm
    refine ⟨|deriv F m|, abs_nonneg _, fun x hx y hy ↦ ?_⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ ((hF.contDiffAt (isOpen_Ioi.mem_nhds (hsub hz))).differentiableAt
        one_ne_zero).hasDerivAt.hasDerivWithinAt)
      (fun z hz ↦ by simpa [Real.norm_eq_abs] using hm hz) (convex_Icc a b) hx hy
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
  · exact ⟨0, le_rfl, fun _ hx ↦ absurd (hx.1.trans hx.2) hab⟩

theorem shellSolZero_lipschitz_Icc {f : ℝ → ℝ} {σ₀ σQ a b : ℝ}
    (hf : IsConsumptionRate f σ₀) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ Lv ≥ 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |shellSolZero f σ₀ σQ x - shellSolZero f σ₀ σQ y| ≤ Lv * |x - y| := by
  have hv₀_c2 := contDiff_evenShellSolZero hf σQ
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    ((hv₀_c2.continuous_deriv (by decide)).continuousOn.norm)
  refine ⟨|deriv (evenShellSolZero f σ₀ σQ) m|, abs_nonneg _, fun x hx y hy ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hv₀_c2.differentiable two_ne_zero z).hasDerivAt.hasDerivWithinAt)
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hm hz) (convex_Icc a b) hx hy
  simpa [Real.norm_eq_abs, evenShellSolZero_eq_of_nonneg _ _ _ (ha.trans hx.1),
    evenShellSolZero_eq_of_nonneg _ _ _ (ha.trans hy.1), abs_sub_comm] using hmvt

theorem twoLayerGrowthFunc_sub_Rc_bound {f h : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σQ σTilde σBar : ℝ} (ν b : ℝ) (hA1 : ConditionA1 f h σ₀ σQ)
    (hA2 : ConditionA2 g σ₀ σTilde) (hQ : σ₀ < σQ) (hQBar : σQ < σBar)
    (hb : criticalRadius f σ₀ σQ σBar ≤ b) :
    ∃ K0 ≥ 0, ∀ R ∈ Icc (criticalRadius f σ₀ σQ σBar) b,
      twoLayerCoreRadius f h σ₀ σQ σBar R ≤ 1 →
      |twoLayerGrowthFunc f h g σ₀ σQ σBar ν R -
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν (criticalRadius f σ₀ σQ σBar)| ≤
        K0 * ((twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 +
          (twoLayerEta f h σ₀ σQ σBar R) ^ 2 + |R - criticalRadius f σ₀ σQ σBar|) := by
  set Rc := criticalRadius f σ₀ σQ σBar
  have hRc_pos := criticalRadius_pos hA1.isConsumptionRate_f hQ hQBar
  set T := max b 1; have hT0 : 0 ≤ T := by positivity
  set M := (1 / 3 : ℝ) * h σQ + 1
  have hM : 0 < M := by dsimp [M]; linarith [hA1.h_pos hQ]
  obtain ⟨C₀, hC₀, hbound⟩ := shellIVP_sub_shellSolZero_le_mul_sq hA1.isConsumptionRate_f hQ.le
    hT0 hM.le
  set v₀ := shellSolZero f σ₀ σQ
  have hv₀_c2 := contDiff_evenShellSolZero hA1.isConsumptionRate_f σQ
  obtain ⟨Lv, hLv0, hLv⟩ := shellSolZero_lipschitz_Icc (σQ := σQ) hA1.isConsumptionRate_f le_rfl hT0
  set Vmax := v₀ T
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitzOn_of_contDiffOn_Icc (a := σQ) (b := Vmax) hQ
    (lt_add_one Vmax) (hA2.contDiffOn_g.mono Ioi_subset_Ici_self)
  set Ug := max (g Vmax) (-g σQ) + 1
  have hUg0 : 0 ≤ Ug := by
    have h1 := le_max_right (g Vmax) (-g σQ); have h2 := le_max_left (g Vmax) (-g σQ)
    have h3 : g σQ ≤ g Vmax := hA2.strictMonoOn_g.monotoneOn hQ.le
      (hQ.le.trans (shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le hT0))
      (shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le hT0)
    dsimp [Ug]; linarith
  refine ⟨Lg * (C₀ + Lv) + Ug + |ν| / 3, by positivity, fun R hR hρ1 ↦ ?_⟩
  set ρ := twoLayerCoreRadius f h σ₀ σQ σBar R; set η := twoLayerEta f h σ₀ σQ σBar R
  have hR_pos := hRc_pos.trans_le hR.1
  have hρ0 := (twoLayerRadius_twoLayerCoreRadius hA1 hQ hQBar hR.1).1
  have hη0 := twoLayerEta_nonneg hA1 hQ hQBar hR.1
  have hη1 := (twoLayerEta_lt_one_of_le hA1 hQ hQBar hR.1).le
  have hRc_T : Rc ≤ T := hb.trans (le_max_left b 1)
  have h_ub_v₀ : ∀ r ∈ Icc 0 T, v₀ r ∈ Icc σQ Vmax := fun r hr ↦
    ⟨shellSolZero_ge_sigmaHat hA1.isConsumptionRate_f hQ.le hr.1,
      (strictMonoOn_shellSolZero hA1.isConsumptionRate_f hQ).monotoneOn hr.1 hT0 hr.2⟩
  have h_ub_u : ∀ s ∈ Icc η 1, twoLayerScaledProfile f h σ₀ σQ σBar R s ∈ Icc σQ Vmax :=
    fun s hs ↦ ⟨twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.1 hs.1, by
      calc twoLayerScaledProfile f h σ₀ σQ σBar R s
          ≤ twoLayerScaledProfile f h σ₀ σQ σBar R 1 :=
            ((lem2_3_i hA1 hQ hQBar).1 R hR.1).monotoneOn hs (right_mem_Icc.mpr hη1) hs.2
        _ = σBar := twoLayerScaledProfile_at_one hA1 hQ hQBar hR.1
        _ = v₀ Rc := (shellSolZero_criticalRadius hA1.isConsumptionRate_f hQ hQBar).symm
        _ ≤ Vmax := (strictMonoOn_shellSolZero hA1.isConsumptionRate_f hQ).monotoneOn hRc_pos.le
            hT0 hRc_T⟩
  have h_diff_u : ∀ s ∈ Icc η 1,
      |twoLayerScaledProfile f h σ₀ σQ σBar R s - v₀ (s * Rc)| ≤ C₀ * ρ ^ 2 + Lv * |R - Rc| := by
    intro s hs
    have hsr : s * R ∈ Icc ρ (max T 1) := by
      refine ⟨?_, ((mul_le_of_le_one_left hR_pos.le hs.2).trans
        (hR.2.trans (le_max_left b 1))).trans (le_max_left T 1)⟩
      change twoLayerCoreRadius f h σ₀ σQ σBar R ≤ s * R
      rw [← twoLayerEta_mul_radius hA1 hQ hQBar hR.1]
      exact mul_le_mul_of_nonneg_right hs.1 hR_pos.le
    have hS0 : 0 ≤ quiescentFlux h σ₀ σQ ρ := quiescentFlux_nonneg_of hA1 hQ ρ hρ0
    have hS_le : quiescentFlux h σ₀ σQ ρ ≤ M * ρ := by
      rcases eq_or_lt_of_le hρ0 with h0 | hpos
      · have h0' : ρ = 0 := h0.symm
        rw [h0', quiescentFlux_zero, mul_zero]
      · have := (quiescentFlux_lt hA1 hQ hpos).le; dsimp [M]; nlinarith
    have h1 := hbound ρ ⟨hρ0, hρ1⟩ (quiescentFlux h σ₀ σQ ρ) ⟨hS0, hS_le⟩ (s * R) hsr
    have h2 := hLv (s * R) ⟨mul_nonneg (hη0.trans hs.1) hR_pos.le,
        (mul_le_of_le_one_left hR_pos.le hs.2).trans (hR.2.trans (le_max_left b 1))⟩
      (s * Rc) ⟨mul_nonneg (hη0.trans hs.1) hRc_pos.le,
        (mul_le_of_le_one_left hRc_pos.le hs.2).trans hRc_T⟩
    have hmul : |s * R - s * Rc| ≤ |R - Rc| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hη0.trans hs.1)]
      exact mul_le_of_le_one_left (abs_nonneg _) hs.2
    rw [twoLayerScaledProfile_eq_proliferating, proliferatingProfile_def]
    exact (abs_sub_le _ (v₀ (s * R)) _).trans (add_le_add h1 (h2.trans
      (mul_le_mul_of_nonneg_left hmul hLv0)))
  have hc_F :
      ContinuousOn (fun s ↦ g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2) (Icc η 1) :=
    (hA2.contDiffOn_g.continuousOn.comp ((lem2_3_existsUnique hA1 hQ hQBar hR.1).1.continuousOn)
      fun s hs ↦ hQ.le.trans (h_ub_u s hs).1).mul (continuousOn_id.pow 2)
  have hc_F0 : ContinuousOn (fun s ↦ g (v₀ (s * Rc)) * s ^ 2) (Icc 0 1) :=
    (hA2.contDiffOn_g.continuousOn.comp ((hv₀_c2.continuous.comp_continuousOn
      (continuousOn_id.mul continuousOn_const)).congr fun s (hs : s ∈ Icc 0 1) ↦
        (evenShellSolZero_eq_of_nonneg f σ₀ σQ (mul_nonneg hs.1 hRc_pos.le)).symm)
      fun s (hs : s ∈ Icc 0 1) ↦ hQ.le.trans (h_ub_v₀ (s * Rc) ⟨mul_nonneg hs.1 hRc_pos.le,
        (mul_le_of_le_one_left hRc_pos.le hs.2).trans hRc_T⟩).1).mul (continuousOn_id.pow 2)
  have h_split : twoLayerGrowthFunc f h g σ₀ σQ σBar ν R -
      twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc =
      ((∫ s in η..1, (g (twoLayerScaledProfile f h σ₀ σQ σBar R s) - g (v₀ (s * Rc))) * s ^ 2) -
        (∫ s in (0 : ℝ)..η, g (v₀ (s * Rc)) * s ^ 2)) - ν / 3 * η ^ 3 := by
    rw [twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar hR.1,
      twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar le_rfl, twoLayerEta_at_criticalRadius,
      zero_pow (by decide), mul_zero, sub_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hc_F0.mono (Icc_subset_Icc_right hη1)).intervalIntegrable_of_Icc (μ := volume) hη0)
      ((hc_F0.mono (Icc_subset_Icc_left hη0)).intervalIntegrable_of_Icc (μ := volume) hη1)
    have hsub := intervalIntegral.integral_sub (hc_F.intervalIntegrable_of_Icc (μ := volume) hη1)
      ((hc_F0.mono (Icc_subset_Icc_left hη0)).intervalIntegrable_of_Icc (μ := volume) hη1)
    have hcongr : ∫ s in (0 : ℝ)..1, g (twoLayerScaledProfile f h σ₀ σQ σBar Rc s) * s ^ 2 =
        ∫ s in (0 : ℝ)..1, g (v₀ (s * Rc)) * s ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [twoLayerScaledProfile_eq_proliferating, twoLayerCoreRadius_at_criticalRadius,
          proliferatingProfile_zero]
    rw [hcongr, ← hadd]
    have hsub' : ∫ s in η..1,
          (g (twoLayerScaledProfile f h σ₀ σQ σBar R s) - g (v₀ (s * Rc))) * s ^ 2 =
        (∫ s in η..1, g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2) -
        ∫ s in η..1, g (v₀ (s * Rc)) * s ^ 2 := by
      rw [← hsub]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  have h_e1 :
      |∫ s in η..1, (g (twoLayerScaledProfile f h σ₀ σQ σBar R s) - g (v₀ (s * Rc))) * s ^ 2| ≤
      Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) := by
    have hcont_sub : ContinuousOn
        (fun s ↦ |(g (twoLayerScaledProfile f h σ₀ σQ σBar R s) - g (v₀ (s * Rc))) * s ^ 2|)
        (Icc η 1) :=
      ((hc_F.fun_sub (hc_F0.mono (Icc_subset_Icc_left hη0))).abs).congr fun s _ ↦ by
        dsimp only; rw [sub_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hη1).trans ?_
    have hm := intervalIntegral.integral_mono_on (μ := volume) hη1
      (hcont_sub.intervalIntegrable_of_Icc hη1)
      intervalIntegrable_const fun s hs ↦ by
        have hv_mem := h_ub_v₀ (s * Rc) ⟨mul_nonneg (hη0.trans hs.1) hRc_pos.le,
          (mul_le_of_le_one_left hRc_pos.le hs.2).trans hRc_T⟩
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hη0.trans hs.1, hs.2]
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact (mul_le_mul ((hLg _ (h_ub_u s hs) _ hv_mem).trans
          (mul_le_mul_of_nonneg_left (h_diff_u s hs) hLg0)) hs2
          (sq_nonneg s) (mul_nonneg hLg0 (add_nonneg (mul_nonneg hC₀.le (sq_nonneg ρ))
            (mul_nonneg hLv0 (abs_nonneg _))))).trans_eq (mul_one _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg hLg0 (add_nonneg (mul_nonneg hC₀.le
      (sq_nonneg ρ)) (mul_nonneg hLv0 (abs_nonneg _)))) (by linarith))
  have h_e2 : |∫ s in (0 : ℝ)..η, g (v₀ (s * Rc)) * s ^ 2| ≤ Ug * η ^ 3 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hη0).trans ?_
    have hm := intervalIntegral.integral_mono_on (μ := volume) hη0
      ((hc_F0.mono (Icc_subset_Icc_right hη1)).abs.intervalIntegrable_of_Icc hη0)
      (intervalIntegrable_const (c := Ug * η ^ 2)) fun s hs ↦ by
        have hv_mem := h_ub_v₀ (s * Rc) ⟨mul_nonneg hs.1 hRc_pos.le,
          (mul_le_of_le_one_left hRc_pos.le (hs.2.trans hη1)).trans hRc_T⟩
        have hg1 := hA2.strictMonoOn_g.monotoneOn hQ.le (hQ.le.trans hv_mem.1) hv_mem.1
        have hg2 := hA2.strictMonoOn_g.monotoneOn (hQ.le.trans hv_mem.1)
          (hQ.le.trans (h_ub_v₀ T ⟨hT0, le_rfl⟩).1) hv_mem.2
        have hg_abs : |g (v₀ (s * Rc))| ≤ Ug := abs_le.mpr
          ⟨by linarith [le_max_right (g Vmax) (-g σQ)],
           by linarith [le_max_left (g Vmax) (-g σQ)]⟩
        have hs2 : s ^ 2 ≤ η ^ 2 := by nlinarith [hs.1, hs.2]
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact mul_le_mul hg_abs hs2 (sq_nonneg s) hUg0
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans_eq (by dsimp [η]; ring)
  have hη3_le : η ^ 3 ≤ η ^ 2 := by nlinarith [hη0, hη1, sq_nonneg η]
  have h_tot : |twoLayerGrowthFunc f h g σ₀ σQ σBar ν R -
      twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc| ≤
      Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) + (Ug + |ν| / 3) * η ^ 2 := by
    calc |twoLayerGrowthFunc f h g σ₀ σQ σBar ν R - twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc|
        ≤ |∫ s in η..1, (g (twoLayerScaledProfile f h σ₀ σQ σBar R s) - g (v₀ (s * Rc))) * s ^ 2| +
          |∫ s in (0 : ℝ)..η, g (v₀ (s * Rc)) * s ^ 2| + |ν / 3 * η ^ 3| := by
          rw [h_split]
          exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) + Ug * η ^ 3 + |ν| / 3 * η ^ 3 := by
          refine add_le_add (add_le_add h_e1 h_e2) ?_
          rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3),
            abs_of_nonneg (pow_nonneg hη0 3)]
      _ ≤ Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) + (Ug + |ν| / 3) * η ^ 2 := by
          nlinarith [hη3_le, hUg0, abs_nonneg ν]
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hη2_nn : 0 ≤ η ^ 2 := sq_nonneg η
  have hR_nn : 0 ≤ |R - Rc| := abs_nonneg _
  nlinarith [mul_nonneg hLg0 hLv0, mul_nonneg hLg0 hC₀.le, hUg0, abs_nonneg ν]

theorem continuousOn_twoLayerGrowthFunc {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    ContinuousOn (twoLayerGrowthFunc f h g σ₀ σQ σBar ν)
      (Ici (criticalRadius f σ₀ σQ σBar)) := by
  intro R₀ hR₀
  rcases eq_or_lt_of_le hR₀ with rfl | hgt
  · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    set Rc := criticalRadius f σ₀ σQ σBar
    obtain ⟨K0, _, hbd⟩ := twoLayerGrowthFunc_sub_Rc_bound g ν (Rc + 1) hA1 hA2 hQ hQBar
      (by linarith)
    have hρ_lim : Tendsto (twoLayerCoreRadius f h σ₀ σQ σBar) (𝓝[>] Rc) (𝓝 0) := by
      have h1 := ((continuousOn_twoLayerCoreRadius hA1 hQ hQBar Rc self_mem_Ici).mono
        Ioi_subset_Ici_self).tendsto
      rwa [twoLayerCoreRadius_at_criticalRadius] at h1
    have hη_lim : Tendsto (twoLayerEta f h σ₀ σQ σBar) (𝓝[>] Rc) (𝓝 0) := by
      have h1 := ((continuousOn_twoLayerEta hA1 hQ hQBar Rc self_mem_Ici).mono
        Ioi_subset_Ici_self).tendsto
      rwa [twoLayerEta_at_criticalRadius] at h1
    have h_zero : Tendsto (fun R ↦ K0 * ((twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2 +
        (twoLayerEta f h σ₀ σQ σBar R) ^ 2 + |R - Rc|)) (𝓝[>] Rc) (𝓝 0) := by
      have h1 : Tendsto (fun R ↦ (twoLayerCoreRadius f h σ₀ σQ σBar R) ^ 2) (𝓝[>] Rc) (𝓝 0) := by
        simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp hρ_lim
      have h2 : Tendsto (fun R ↦ (twoLayerEta f h σ₀ σQ σBar R) ^ 2) (𝓝[>] Rc) (𝓝 0) := by
        simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp hη_lim
      have h3 : Tendsto (fun R ↦ |R - Rc|) (𝓝[>] Rc) (𝓝 0) := by
        have hc : Continuous (fun R : ℝ ↦ |R - Rc|) := (continuous_id.sub continuous_const).abs
        simpa using (hc.tendsto Rc).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul ((h1.add h2).add h3))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by linarith : Rc < Rc + 1)),
          hρ_lim (gt_mem_nhds one_pos)] with R hR hR1 hρ1
        simpa [Real.norm_eq_abs] using hbd R ⟨hR.le, hR1.le⟩ hρ1.le) h_zero)
  · exact ((contDiffOn_twoLayerGrowthFunc hA1 hA2 hQ hQBar).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hgt)).continuousWithinAt

theorem strictAntiOn_twoLayerGrowthFunc {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σQ σTilde ν) (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    StrictAntiOn (twoLayerGrowthFunc f h g σ₀ σQ σBar ν)
      (Ici (criticalRadius f σ₀ σQ σBar)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuousOn_twoLayerGrowthFunc g ν hA1 hA2 hQ hQBar) fun _ hR ↦
      deriv_twoLayerGrowthFunc_neg hA1 hA2 hA3 hQ hQBar (by rwa [interior_Ici] at hR)

/-- Asymptotic limit `lim_{R → +∞} F₂(R) = -(ν / 3)` (`(2.12)`). -/
theorem tendsto_twoLayerGrowthFunc_atTop {f h : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σQ σTilde σBar : ℝ}
    (ν : ℝ) (hA1 : ConditionA1 f h σ₀ σQ) (hA2 : ConditionA2 g σ₀ σTilde)
    (hQ : σ₀ < σQ) (hQBar : σQ < σBar) :
    Tendsto (twoLayerGrowthFunc f h g σ₀ σQ σBar ν) atTop (𝓝 (-(ν / 3))) := by
  set Rc := criticalRadius f σ₀ σQ σBar; set η := twoLayerEta f h σ₀ σQ σBar
  set M := max (|g σQ|) (|g σBar|) + 1
  have hη_lim := tendsto_twoLayerEta_atTop hA1 hQ hQBar
  have h_lim : Tendsto (fun R ↦ M * (1 - (η R) ^ 3) / 3) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds.sub (hη_lim.pow 3)).const_mul M).div_const 3 :
      Tendsto (fun R ↦ M * (1 - (η R) ^ 3) / 3) atTop (𝓝 (M * (1 - 1 ^ 3) / 3)))
  have h_cube : Tendsto (fun R ↦ -(ν / 3) * (η R) ^ 3) atTop (𝓝 (-(ν / 3))) := by
    simpa using (tendsto_const_nhds.mul (hη_lim.pow 3))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_cube.sub h_lim)
    (by simpa using h_cube.add h_lim) ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop Rc] with R hR
    have hη := twoLayerEta_mem_Ioo hA1 hQ hQBar hR
    have h_int_abs : |∫ s in (η R)..1, g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2| ≤
        M * (1 - (η R) ^ 3) / 3 := by
      have hc : ContinuousOn (fun s ↦ |g (twoLayerScaledProfile f h σ₀ σQ σBar R s) * s ^ 2|)
          (Icc (η R) 1) :=
        ((hA2.contDiffOn_g.continuousOn.comp
          ((lem2_3_existsUnique hA1 hQ hQBar hR.le).1.continuousOn) fun s hs ↦
            hQ.le.trans (twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.le hs.1)).mul
          (continuousOn_id.pow 2)).abs
      refine (intervalIntegral.abs_integral_le_integral_abs hη.2.le).trans ?_
      have hm := intervalIntegral.integral_mono_on hη.2.le (hc.intervalIntegrable_of_Icc hη.2.le)
        (((continuous_pow 2).intervalIntegrable (μ := volume) (η R) 1).const_mul M) fun s hs ↦ by
          have hge := twoLayerScaledProfile_ge_sigmaQ hA1 hQ hQBar hR.le hs.1
          have hle : twoLayerScaledProfile f h σ₀ σQ σBar R s ≤ σBar := by
            calc twoLayerScaledProfile f h σ₀ σQ σBar R s
                ≤ twoLayerScaledProfile f h σ₀ σQ σBar R 1 :=
                  ((lem2_3_i hA1 hQ hQBar).1 R hR.le).monotoneOn hs
                    (right_mem_Icc.mpr hη.2.le) hs.2
              _ = σBar := twoLayerScaledProfile_at_one hA1 hQ hQBar hR.le
          have hg1 := hA2.strictMonoOn_g.monotoneOn hQ.le (hQ.le.trans hge) hge
          have hg2 := hA2.strictMonoOn_g.monotoneOn (hQ.le.trans hge) (hQ.le.trans hQBar.le) hle
          have hga : |g (twoLayerScaledProfile f h σ₀ σQ σBar R s)| ≤ M := abs_le.mpr
            ⟨by linarith [neg_abs_le (g σQ), le_max_left (|g σQ|) (|g σBar|)],
             by linarith [le_abs_self (g σBar), le_max_right (|g σQ|) (|g σBar|)]⟩
          rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
          exact mul_le_mul_of_nonneg_right hga (sq_nonneg s)
      rw [intervalIntegral.integral_const_mul, integral_pow] at hm
      exact hm.trans_eq (by ring)
    rw [twoLayerGrowthFunc_eq_unit g ν hA1 hQ hQBar hR.le]
    rcases abs_le.mp h_int_abs with ⟨h1, h2⟩; linarith

/-- Lemma 2.4: for `σ̄ ≥ σ^*`, `F₂(R) = 0` has a unique root in `[R_c, +∞)`;
for `σ_Q < σ̄ < σ^*`, `F₂(R) = 0` has no roots in `[R_c, +∞)` (indeed `F₂(R) < 0`). -/
theorem lem2_4 {f h g : ℝ → ℝ} {σ₀ σQ σTilde σBar ν : ℝ} (hA1 : ConditionA1 f h σ₀ σQ)
    (hA2 : ConditionA2 g σ₀ σTilde) (hA3 : ConditionA3 g σ₀ σQ σTilde ν) :
    (criticalNutrient f g σ₀ σQ ≤ σBar →
      ∃! R_s, R_s ∈ Ici (criticalRadius f σ₀ σQ σBar) ∧
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R_s = 0) ∧
    (σQ < σBar → σBar < criticalNutrient f g σ₀ σQ →
      ∀ R ∈ Ici (criticalRadius f σ₀ σQ σBar),
        twoLayerGrowthFunc f h g σ₀ σQ σBar ν R ≠ 0) := by
  have hQ := hA3.sigma0_lt_sigmaQ; have hQT := hA3.sigmaQ_lt_sigmaTilde
  have hQ_star := hQT.trans (sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT)
  refine ⟨fun h_ge ↦ ?_, fun hQBar h_lt R hR ↦ ?_⟩
  · have hQBar : σQ < σBar := hQ_star.trans_le h_ge
    set Rc := criticalRadius f σ₀ σQ σBar
    have hF_Rc : 0 ≤ twoLayerGrowthFunc f h g σ₀ σQ σBar ν Rc := by
      rw [twoLayerGrowthFunc_at_criticalRadius g ν hA1 hQ hQBar]
      rcases eq_or_lt_of_le h_ge with h_eq | h_gt
      · rw [← h_eq, criticalGrowthFunc_criticalNutrient hA1.isConsumptionRate_f hA2 hQ hQT]
      · exact ((criticalGrowthFunc_pos_iff hA1.isConsumptionRate_f hA2 hQ hQT hQBar).mpr h_gt).le
    have h_anti := strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar
    have h_lim := tendsto_twoLayerGrowthFunc_atTop g ν hA1 hA2 hQ hQBar
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((h_lim.eventually (Iio_mem_nhds
      (by linarith [hA3.nu_pos] : -(ν / 3) < 0))).and (eventually_gt_atTop Rc))
    obtain ⟨Rs, hRs, hFRs⟩ := intermediate_value_Icc'
      (by linarith [le_max_right M₀ (Rc + 1)] : Rc ≤ max M₀ (Rc + 1))
      ((continuousOn_twoLayerGrowthFunc g ν hA1 hA2 hQ hQBar).mono (Icc_subset_Ici_self))
      ⟨(hM₀ (max M₀ (Rc + 1)) (le_max_left _ _)).1.le, hF_Rc⟩
    exact ⟨Rs, ⟨hRs.1, hFRs⟩, fun R' ⟨hR', hFR'⟩ ↦ h_anti.injOn hR' hRs.1 (hFR'.trans hFRs.symm)⟩
  · have h_neg_Rc : twoLayerGrowthFunc f h g σ₀ σQ σBar ν (criticalRadius f σ₀ σQ σBar) < 0 := by
      rw [twoLayerGrowthFunc_at_criticalRadius g ν hA1 hQ hQBar]
      exact (criticalGrowthFunc_neg_iff hA1.isConsumptionRate_f hA2 hQ hQT hQBar).mpr h_lt
    have h_le := (strictAntiOn_twoLayerGrowthFunc g ν hA1 hA2 hA3 hQ hQBar).antitoneOn
      self_mem_Ici hR hR
    linarith

end Papers.arxiv_2501_04212
