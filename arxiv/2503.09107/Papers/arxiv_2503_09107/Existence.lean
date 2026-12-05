module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09107.ExistenceSetup
public import Papers.arxiv_2503_09107.PiecewiseConstant
public import TauCeti.Analysis.Convex.SchauderFixedPoint
public import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Existence of Continuum FBODE Solutions and Graphon Nash Equilibria (Theorem III.3)

This module proves the global existence theorem (Theorem `\label{existencetheorem}`) for the
coupled continuum forward-backward ordinary differential equation (FBODE) system and graphon game
Nash equilibrium of `arXiv:2503.09107` via Schauder's fixed-point theorem and Arzelà-Ascoli
compactness under standard Lean axioms.

## Main declarations

- `exists_fixedPoint_fbodeAggregateMap`: Schauder fixed-point existence for `fbodeAggregateMap` on
  an invariant equicontinuous convex subset of `nonnegAggregateBoxSet`.
- `exists_clampedFBODESolution_of_contraction`: Theorem `\label{existencetheorem}` establishing the
  existence of `(u, p, zK, zI)` solving `IsClampedFBODESolution` whenever
  `3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1`.
- `exists_clampedFBODESolution_of_zero_terminalPenalty`: specialization when
  `G.terminalPenalty = 0`.
- `exists_graphonNashEquilibriumWith_of_contraction`
- `exists_graphonNashEquilibrium_of_contraction`: existence of a witnessed continuum graphon Nash
  equilibrium under the contraction condition.
- `exists_unconstrainedFBODE_and_nash_of_mem_Icc`: interior unconstrained FBODE and Nash
  equilibrium correspondence.
- `exp1Policy0Game_exists_fbode_and_nash`: concrete joint non-vacuity witness on the four-group
  non-constant graphon game `(exp1Policy0Game (1 / 20) 2).toGraphonRumorGame`.

## Source correspondence

Formalizes Theorem `\label{existencetheorem}` in Section `\label{sec:theory}` and Appendix
`\label{app:exproofdetail}` of `arXiv:2503.09107`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_09107

private lemma norm_graphonKernelCLM_le_integral_abs'
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (f : Lp ℝ 2 (volume : Measure I)) :
    ‖graphonKernelCLM W f‖ ≤ ∫ y : I, |f y| := by
  let R : ℝ := ∫ y : I, |f y|
  have hR0 : 0 ≤ R := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hR0 ?_
  have hae : ∀ᵐ x : I, ‖(graphonKernelCLM W f : I → ℝ) x‖ ≤ R := by
    filter_upwards [coeFn_graphonKernelCLM W f] with x hx
    rw [Real.norm_eq_abs, hx]
    have hint_g : Integrable (fun y : I ↦ |f y|) volume :=
      ((Lp.memLp f).integrable one_le_two).abs
    have hint : Integrable (fun y : I ↦ W x y * f y) volume := by
      refine Integrable.mono' hint_g
        ((W.measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f)) ?_
      filter_upwards with y
      change ‖W x y * f y‖ ≤ |f y|
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg x y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)
    calc |∫ y : I, W x y * f y|
        ≤ ∫ y : I, |W x y * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : I, |f y| := by
          refine integral_mono hint.abs hint_g fun y ↦ ?_
          rw [abs_mul, abs_of_nonneg (W.nonneg x y)]
          exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)
  exact (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae).trans_eq (by simp [R])

private lemma norm_toLp_le_of_bound' {g : I → ℝ} (hg : MemLp g 2 (volume : Measure I))
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ y : I, |g y| ≤ R) :
    ‖hg.toLp g‖ ≤ R := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hR ?_
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp hg)]
  exact (eLpNorm_le_of_ae_bound hg.aestronglyMeasurable
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hb y)).trans_eq (by simp)

private lemma norm_lp_le_sqrt_mul_integral_abs
    (f : Lp ℝ 2 (volume : Measure I)) {B : ℝ}
    (hae : ∀ᵐ y : I, |f y| ≤ B) :
    ‖f‖ ≤ Real.sqrt (B * ∫ y : I, |f y|) := by
  have hint_abs : Integrable (fun y : I ↦ |f y|) volume :=
    ((Lp.memLp f).integrable one_le_two).abs
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have hint_sq : Integrable (fun y : I ↦ ‖f y‖ ^ (2 : ℝ)) volume := by
    simpa [Real.norm_eq_abs] using (Lp.memLp f).integrable_norm_rpow two_ne_zero h2top
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm two_ne_zero h2top, h2,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    ← one_div, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  calc ∫ y : I, ‖f y‖ ^ (2 : ℝ)
      ≤ ∫ y : I, B * |f y| := by
        refine integral_mono_ae hint_sq (hint_abs.const_mul B) ?_
        filter_upwards [hae] with y hy
        have hsq : ‖f y‖ ^ (2 : ℝ) = |f y| * |f y| := by
          rw [Real.norm_eq_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
        rw [hsq]
        exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    _ = B * ∫ y : I, |f y| := integral_const_mul B _

private lemma eLpNorm_sum_abs_le {ι : Type*} (S : Finset ι)
    (u v : ι → Lp ℝ 2 (volume : Measure I)) :
    eLpNorm (fun y : I ↦ ∑ τ ∈ S, |(u τ - v τ) y|) 2 volume ≤
      ∑ τ ∈ S, eLpNorm (⇑(u τ - v τ)) 2 volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := eLpNorm_add_le
      (f := fun y : I ↦ |(u a - v a) y|)
      (g := fun y : I ↦ ∑ τ ∈ s, |(u τ - v τ) y|) (p := 2) (μ := volume) one_le_two
    have h2 : eLpNorm (fun y : I ↦ |(u a - v a) y|) 2 volume = eLpNorm (⇑(u a - v a)) 2 volume := by
      simpa [Real.norm_eq_abs] using
        eLpNorm_norm (⇑(u a - v a)) (Lp.aestronglyMeasurable (u a - v a))
    exact h1.trans (add_le_add h2.le ih)

private lemma norm_lp_sub_le_of_ae_bound_sum {ι : Type*} (S : Finset ι)
    (f g : Lp ℝ 2 (volume : Measure I)) {c : ℝ} (hc : 0 ≤ c)
    (u v : ι → Lp ℝ 2 (volume : Measure I))
    {C : ℝ} (hC : 0 ≤ C)
    (hae : ∀ᵐ y : I, |f y - g y| ≤ C * (c + ∑ τ ∈ S, |u τ y - v τ y|)) :
    ‖f - g‖ ≤ C * (c + ∑ τ ∈ S, ‖u τ - v τ‖) := by
  let rhs : I → ℝ := fun y ↦ C * (c + ∑ τ ∈ S, |(u τ - v τ) y|)
  have hrhs_nn : ∀ y : I, 0 ≤ rhs y := fun y ↦
    mul_nonneg hC (add_nonneg hc (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hae' : ∀ᵐ y : I, ‖(f - g) y‖ ≤ ‖rhs y‖ := by
    have hae_sum : ∀ᵐ y : I, ∀ τ ∈ S, |u τ y - v τ y| = |(u τ - v τ) y| := by
      rw [eventually_all_finset]
      intro τ _
      filter_upwards [Lp.coeFn_sub (u τ) (v τ)] with y hy
      rw [hy, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub f g, hae, hae_sum] with y hsub hy hsum
    rw [Real.norm_eq_abs, hsub, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hrhs_nn y)]
    refine hy.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC)
    exact Finset.sum_le_sum fun τ hτ ↦ (hsum τ hτ).le
  have h_el : eLpNorm rhs 2 volume ≤ ENNReal.ofReal (C * (c + ∑ τ ∈ S, ‖u τ - v τ‖)) := by
    have h1 : eLpNorm rhs 2 volume =
        ‖C‖ₑ * eLpNorm (fun y : I ↦ c + ∑ τ ∈ S, |(u τ - v τ) y|) 2 volume :=
      eLpNorm_const_smul C (fun y : I ↦ c + ∑ τ ∈ S, |(u τ - v τ) y|) 2 volume
    have h2 : eLpNorm (fun y : I ↦ c + ∑ τ ∈ S, |(u τ - v τ) y|) 2 volume ≤
        eLpNorm (fun _ : I ↦ c) 2 volume +
          eLpNorm (fun y : I ↦ ∑ τ ∈ S, |(u τ - v τ) y|) 2 volume :=
      eLpNorm_add_le (f := fun _ : I ↦ c)
        (g := fun y : I ↦ ∑ τ ∈ S, |(u τ - v τ) y|) (p := 2) (μ := volume) one_le_two
    have hc_el : eLpNorm (fun _ : I ↦ c) 2 volume = ENNReal.ofReal c := by
      rw [eLpNorm_const c two_ne_zero (NeZero.ne _)]
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]
    have hC_enorm : ‖C‖ₑ = ENNReal.ofReal C := by
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC]
    rw [h1, hC_enorm, ENNReal.ofReal_mul hC, ENNReal.ofReal_add hc
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    refine mul_le_mul_right (h2.trans (add_le_add hc_el.le ((eLpNorm_sum_abs_le S u v).trans ?_))) _
    have hsum_ofReal : (∑ τ ∈ S, eLpNorm (⇑(u τ - v τ)) 2 volume) =
        ENNReal.ofReal (∑ τ ∈ S, ‖u τ - v τ‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact hsum_ofReal.le
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hC (add_nonneg hc (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    ((eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae').trans h_el)

/-! ## Temporal Regularity and Invariant Equicontinuous Aggregate Set -/

/-- Uniform temporal `L¹` and `L²` increment bounds for `fbodeAggregateMap G hII z`:
`aggregateTimeL1Diff (Ψ z) t₁ t₂ ≤ C₁ * |t₁ - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂` and
`‖Ψ z t₁ - Ψ z t₂‖ ≤`
`Real.sqrt (G.controlBound * (C₁ * |t₁ - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂))`,
where `C₂ = 3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar)`. -/
private theorem fbodeAggregateMap_time_bounds {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound)
    (t₁ t₂ : Icc (0 : ℝ) G.horizon) :
    let Lf := runningCostBound lamKBar lamIBar G.controlBound
    let Umax := G.horizon * Lf + cBar
    let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
    let Lu := 4 * Qmax * Umax + Lf
    let Lp_t := 4 * Qmax
    let C₁ := 2 * (LlamI + 4 * βBar * G.controlBound * Lu + G.controlBound * Lp_t)
    let C₂ := 3 * βBar * Umax
    aggregateTimeL1Diff (fbodeAggregateMap G hII z) t₁ t₂ ≤
        C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂ ∧
      ‖fbodeAggregateMap G hII z t₁ - fbodeAggregateMap G hII z t₂‖ ≤
        Real.sqrt (G.controlBound *
          (C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂)) := by
  have hG := hII.1
  have hT := hG.1.le
  have hA := hG.2.1
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
  let Lu := 4 * Qmax * Umax + Lf
  let Lp_t := 4 * Qmax
  let C₁ := 2 * (LlamI + 4 * βBar * G.controlBound * Lu + G.controlBound * Lp_t)
  let C₂ := 3 * βBar * Umax
  have hLf0 : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  have hβ0 := hII.2.2.2.2.2.1.le
  have hμ0 := hII.2.2.2.2.2.2.1.le
  have hc0 := hII.2.2.2.2.1.le
  have hLlamI0 := hII.2.1
  have hUmax0 : 0 ≤ Umax := add_nonneg (mul_nonneg hT hLf0) hc0
  have hQmax0 : 0 ≤ Qmax := by dsimp only [Qmax]; positivity
  have hLu0 : 0 ≤ Lu := by dsimp only [Lu]; positivity
  have hLp0 : 0 ≤ Lp_t := by dsimp only [Lp_t]; positivity
  have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hL1_bound :
      aggregateTimeL1Diff (fbodeAggregateMap G hII z) t₁ t₂ ≤
        C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂ := by
    have hae_flow₁ := ae_coeFn_flowAggregateMap G hG
      (fun x e ↦ fbodeHjb_cont hII hz x e)
      (fun x e ↦ (fbodeState_spec hII hz x).1.1 e)
      (fun _ hs e ↦ measurable_hjbAgentTrajectory_of_box hII hz hs e)
      (fun _ hs e ↦ measurable_agentStateTrajectory_of_box hII hz hs e)
      (fun x r hr ↦ (fbodeState_spec hII hz x).2 r hr)
      (graphonLiftCurve G.graphon z) t₁
    have hae_flow₂ := ae_coeFn_flowAggregateMap G hG
      (fun x e ↦ fbodeHjb_cont hII hz x e)
      (fun x e ↦ (fbodeState_spec hII hz x).1.1 e)
      (fun _ hs e ↦ measurable_hjbAgentTrajectory_of_box hII hz hs e)
      (fun _ hs e ↦ measurable_agentStateTrajectory_of_box hII hz hs e)
      (fun x r hr ↦ (fbodeState_spec hII hz x).2 r hr)
      (graphonLiftCurve G.graphon z) t₂
    have hae_lift₁ := ae_coeFn_graphonLiftCurve G.graphon hT z t₁
    have hae_lift₂ := ae_coeFn_graphonLiftCurve G.graphon hT z t₂
    have hae : (fun y : I ↦
        |((fbodeAggregateMap G hII z t₁).1 y) - ((fbodeAggregateMap G hII z t₂).1 y)| +
          |((fbodeAggregateMap G hII z t₁).2 y) - ((fbodeAggregateMap G hII z t₂).2 y)|) ≤ᵐ[volume]
        fun y : I ↦
          C₁ * |(t₁ : ℝ) - t₂| +
            C₂ * (|evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂| +
              |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|) := by
      rw [fbodeAggregateMap_eq_of_mem hII hz]
      filter_upwards [hae_flow₁.1, hae_flow₁.2, hae_flow₂.1, hae_flow₂.2,
        hae_lift₁.1, hae_lift₁.2, hae_lift₂.1, hae_lift₂.2]
        with y hfK₁ hfI₁ hfK₂ hfI₂ hlK₁ hlI₁ hlK₂ hlI₂
      have hy := hG.2.2.2.2.1 y
      have hβy := hII.2.2.2.2.2.2.2.2.2.2.1 y
      have hp₁ := (fbodeState_spec hII hz y).2 t₁ t₁.2
      have hzK₂ := evalGraphonAggK_mem_Icc G.graphon hT hz y t₂
      have hzI₂ := evalGraphonAggI_mem_Icc G.graphon hT hz y t₂
      have hu₁_bd : ∀ e', |fbodeHjb G hG z y t₁ e'| ≤ Umax := fun e' ↦
        (abs_hjbAgentTrajectory_le hII y
          (continuous_evalGraphonAggK G.graphon hT z y).continuousOn
          (continuous_evalGraphonAggI G.graphon hT z y).continuousOn
          (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz y r)
          (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz y r) t₁.2 e').trans (by
            have h1 : (G.horizon - t₁.1) * Lf ≤ G.horizon * Lf :=
              mul_le_mul_of_nonneg_right (by linarith [t₁.2.1]) hLf0
            dsimp only [Umax]; linarith)
      have hu_t : ∀ e', |fbodeHjb G hG z y t₁ e' - fbodeHjb G hG z y t₂ e'| ≤
          Lu * |(t₁ : ℝ) - t₂| := fun e' ↦
        abs_hjbAgentTrajectory_sub_le hII y
          (continuous_evalGraphonAggK G.graphon hT z y).continuousOn
          (continuous_evalGraphonAggI G.graphon hT z y).continuousOn
          (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz y r)
          (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz y r) t₁.2 t₂.2 e'
      have hp_t : ∀ e', |fbodeState G hG z y t₁ e' - fbodeState G hG z y t₂ e'| ≤
          Lp_t * |(t₁ : ℝ) - t₂| := fun e' ↦
        abs_agentStateTrajectory_sub_le hII y
          (continuous_evalGraphonAggK G.graphon hT z y).continuousOn
          (continuous_evalGraphonAggI G.graphon hT z y).continuousOn
          (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz y r)
          (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz y r)
          (fbodeCtrl_adm hII hz y) t₁.2 t₂.2 e'
      have htermA :
          |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ .K
              (evalGraphonAggK G.graphon hT z y t₁) (evalGraphonAggI G.graphon hT z y t₁)
              (fbodeHjb G hG z y t₁) -
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ .K
              (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
              (fbodeHjb G hG z y t₁)| +
          |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ .I
              (evalGraphonAggK G.graphon hT z y t₁) (evalGraphonAggI G.graphon hT z y t₁)
              (fbodeHjb G hG z y t₁) -
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ .I
              (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
              (fbodeHjb G hG z y t₁)| ≤
          C₂ * (|evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂| +
            |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|) :=
        abs_clampedOptRate_K_add_I_sub_le hy.2.1 hy.2.2.1 hβy.2.1 hβy.2.2 hUmax0
          G.lamI t₁ _ _ _ _ hu₁_bd
      have htermB : ∀ e : SKIRState,
          |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ e
              (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
              (fbodeHjb G hG z y t₁) -
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₂ e
              (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
              (fbodeHjb G hG z y t₂)| ≤
          (LlamI + 4 * βBar * G.controlBound * Lu) * |(t₁ : ℝ) - t₂| := by
        intro e
        have h1 := abs_clampedOptRate_sub_joint hy.1 hy.2.1 hy.2.2.1
          hβy.1 hβy.2.1 hβy.2.2 hA hUmax0
          (hII.2.2.2.2.2.2.2.1 t₁ t₁.2 t₂ t₂.2) e
          (zK₁ := evalGraphonAggK G.graphon hT z y t₂)
          (zI₁ := evalGraphonAggI G.graphon hT z y t₂)
          ((abs_of_nonneg hzK₂.1).trans_le hzK₂.2)
          ((abs_of_nonneg hzI₂.1).trans_le hzI₂.2)
          (u₂ := fbodeHjb G hG z y t₂)
          hu₁_bd
        simp only [sub_self, abs_zero, add_zero, mul_zero] at h1
        have hmax_u : max (max |fbodeHjb G hG z y t₁ .S - fbodeHjb G hG z y t₂ .S|
            |fbodeHjb G hG z y t₁ .K - fbodeHjb G hG z y t₂ .K|)
            |fbodeHjb G hG z y t₁ .I - fbodeHjb G hG z y t₂ .I| ≤ Lu * |(t₁ : ℝ) - t₂| :=
          max_le (max_le (hu_t .S) (hu_t .K)) (hu_t .I)
        have hmul : 4 * βBar * G.controlBound *
            max (max |fbodeHjb G hG z y t₁ .S - fbodeHjb G hG z y t₂ .S|
              |fbodeHjb G hG z y t₁ .K - fbodeHjb G hG z y t₂ .K|)
              |fbodeHjb G hG z y t₁ .I - fbodeHjb G hG z y t₂ .I| ≤
            4 * βBar * G.controlBound * (Lu * |(t₁ : ℝ) - t₂|) :=
          mul_le_mul_of_nonneg_left hmax_u (by positivity)
        have hlam_half : (1 / 2 : ℝ) * LlamI * |(t₁ : ℝ) - t₂| ≤ LlamI * |(t₁ : ℝ) - t₂| := by
          nlinarith [abs_nonneg ((t₁ : ℝ) - t₂)]
        linarith
      have hslice_e (e : SKIRState) :
          |aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) e
              (graphonLiftCurve G.graphon z) t₁ y -
            aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) e
              (graphonLiftCurve G.graphon z) t₂ y| ≤
          |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ e
              (evalGraphonAggK G.graphon hT z y t₁) (evalGraphonAggI G.graphon hT z y t₁)
              (fbodeHjb G hG z y t₁) -
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ e
              (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
              (fbodeHjb G hG z y t₁)| +
          (LlamI + 4 * βBar * G.controlBound * Lu + G.controlBound * Lp_t) * |(t₁ : ℝ) - t₂| := by
        let φ₁ := clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ e
          (evalGraphonAggK G.graphon hT z y t₁) (evalGraphonAggI G.graphon hT z y t₁)
          (fbodeHjb G hG z y t₁)
        let φ_mid := clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₁ e
          (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
          (fbodeHjb G hG z y t₁)
        let φ₂ := clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t₂ e
          (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
          (fbodeHjb G hG z y t₂)
        have hφ₂_mem := clampedOptRate_mem_Icc hA (G.βS y) (G.βK y) (G.βI y) G.lamI t₂ e
          (evalGraphonAggK G.graphon hT z y t₂) (evalGraphonAggI G.graphon hT z y t₂)
          (fbodeHjb G hG z y t₂)
        have hid : aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) e
              (graphonLiftCurve G.graphon z) t₁ y -
            aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) e
              (graphonLiftCurve G.graphon z) t₂ y =
            ((φ₁ - φ_mid) + (φ_mid - φ₂)) * fbodeState G hG z y t₁ e +
              φ₂ * (fbodeState G hG z y t₁ e - fbodeState G hG z y t₂ e) := by
          rw [aggregateFlowSlice_def, aggregateFlowSlice_def, hlK₁, hlI₁, hlK₂, hlI₂]
          dsimp only [φ₁, φ_mid, φ₂]
          ring
        rw [hid]
        have h1 : |((φ₁ - φ_mid) + (φ_mid - φ₂)) * fbodeState G hG z y t₁ e| ≤
            |φ₁ - φ_mid| + |φ_mid - φ₂| := by
          rw [abs_mul, abs_of_nonneg (hp₁.nonneg e)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hp₁.le_one e)).trans (abs_add_le _ _)
        have h2 : |φ₂ * (fbodeState G hG z y t₁ e - fbodeState G hG z y t₂ e)| ≤
            G.controlBound * (Lp_t * |(t₁ : ℝ) - t₂|) := by
          rw [abs_mul, abs_of_nonneg hφ₂_mem.1]
          exact mul_le_mul hφ₂_mem.2 (hp_t e) (abs_nonneg _) hA
        have htri := abs_add_le
          (((φ₁ - φ_mid) + (φ_mid - φ₂)) * fbodeState G hG z y t₁ e)
          (φ₂ * (fbodeState G hG z y t₁ e - fbodeState G hG z y t₂ e))
        have hB := htermB e
        linarith
      have hK_eq :
          ((flowAggregateMap G hG _ _ _ _ _ (graphonLiftCurve G.graphon z) t₁).1 : I → ℝ) y -
          ((flowAggregateMap G hG _ _ _ _ _ (graphonLiftCurve G.graphon z) t₂).1 : I → ℝ) y =
          aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) .K
            (graphonLiftCurve G.graphon z) t₁ y -
          aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) .K
            (graphonLiftCurve G.graphon z) t₂ y := congrArg₂ (· - ·) hfK₁ hfK₂
      have hI_eq :
          ((flowAggregateMap G hG _ _ _ _ _ (graphonLiftCurve G.graphon z) t₁).2 : I → ℝ) y -
          ((flowAggregateMap G hG _ _ _ _ _ (graphonLiftCurve G.graphon z) t₂).2 : I → ℝ) y =
          aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) .I
            (graphonLiftCurve G.graphon z) t₁ y -
          aggregateFlowSlice G (fbodeHjb G hG z) (fbodeState G hG z) .I
            (graphonLiftCurve G.graphon z) t₂ y := congrArg₂ (· - ·) hfI₁ hfI₂
      rw [hK_eq, hI_eq]
      have hK := hslice_e .K
      have hI := hslice_e .I
      dsimp only [C₁]
      linarith
    have hint_lhs1 : Integrable (fun y : I ↦
        |((fbodeAggregateMap G hII z t₁).1 y) - ((fbodeAggregateMap G hII z t₂).1 y)|) volume :=
      (((Lp.memLp (fbodeAggregateMap G hII z t₁).1).integrable one_le_two).sub
        ((Lp.memLp (fbodeAggregateMap G hII z t₂).1).integrable one_le_two)).abs
    have hint_lhs2 : Integrable (fun y : I ↦
        |((fbodeAggregateMap G hII z t₁).2 y) - ((fbodeAggregateMap G hII z t₂).2 y)|) volume :=
      (((Lp.memLp (fbodeAggregateMap G hII z t₁).2).integrable one_le_two).sub
        ((Lp.memLp (fbodeAggregateMap G hII z t₂).2).integrable one_le_two)).abs
    have hint_eK : Integrable (fun y : I ↦
        |evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂|) volume := by
      refine Integrable.congr
        (((Lp.memLp (graphonLiftCurve G.graphon z t₁).1).integrable one_le_two).sub
          ((Lp.memLp (graphonLiftCurve G.graphon z t₂).1).integrable one_le_two)).abs ?_
      filter_upwards [hae_lift₁.1, hae_lift₂.1] with y hk1 hk2
      rw [Pi.sub_apply, hk1, hk2]
    have hint_eI : Integrable (fun y : I ↦
        |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|) volume := by
      refine Integrable.congr
        (((Lp.memLp (graphonLiftCurve G.graphon z t₁).2).integrable one_le_two).sub
          ((Lp.memLp (graphonLiftCurve G.graphon z t₂).2).integrable one_le_two)).abs ?_
      filter_upwards [hae_lift₁.2, hae_lift₂.2] with y hi1 hi2
      rw [Pi.sub_apply, hi1, hi2]
    have hK_lift :
        (∫ y : I, |evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂|) ≤
          ∫ x : I, |(z t₁).1 x - (z t₂).1 x| := by
      have hae_k : (fun y : I ↦
          |evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂|) =ᵐ[volume]
          fun y : I ↦ |(graphonKernelCLM G.graphon ((z t₁).1 - (z t₂).1)) y| := by
        filter_upwards [hae_lift₁.1, hae_lift₂.1,
          Lp.coeFn_sub (graphonLiftCurve G.graphon z t₁).1 (graphonLiftCurve G.graphon z t₂).1]
          with y hk1 hk2 hsub
        have heq : evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂ =
            ((graphonLiftCurve G.graphon z t₁).1 - (graphonLiftCurve G.graphon z t₂).1) y := by
          rw [hsub, Pi.sub_apply, hk1, hk2]
        rw [heq, graphonLiftCurve_apply, graphonLiftCurve_apply, ← map_sub]
      have hae_rhs : (fun x : I ↦ |((z t₁).1 - (z t₂).1) x|) =ᵐ[volume]
          fun x : I ↦ |(z t₁).1 x - (z t₂).1 x| := by
        filter_upwards [Lp.coeFn_sub (z t₁).1 (z t₂).1] with x hx
        rw [hx, Pi.sub_apply]
      rw [integral_congr_ae hae_k, ← integral_congr_ae hae_rhs]
      exact integral_abs_graphonKernelCLM_le G.graphon ((z t₁).1 - (z t₂).1)
    have hI_lift :
        (∫ y : I, |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|) ≤
          ∫ x : I, |(z t₁).2 x - (z t₂).2 x| := by
      have hae_i : (fun y : I ↦
          |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|) =ᵐ[volume]
          fun y : I ↦ |(graphonKernelCLM G.graphon ((z t₁).2 - (z t₂).2)) y| := by
        filter_upwards [hae_lift₁.2, hae_lift₂.2,
          Lp.coeFn_sub (graphonLiftCurve G.graphon z t₁).2 (graphonLiftCurve G.graphon z t₂).2]
          with y hi1 hi2 hsub
        have heq : evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂ =
            ((graphonLiftCurve G.graphon z t₁).2 - (graphonLiftCurve G.graphon z t₂).2) y := by
          rw [hsub, Pi.sub_apply, hi1, hi2]
        rw [heq, graphonLiftCurve_apply, graphonLiftCurve_apply, ← map_sub]
      have hae_rhs : (fun x : I ↦ |((z t₁).2 - (z t₂).2) x|) =ᵐ[volume]
          fun x : I ↦ |(z t₁).2 x - (z t₂).2 x| := by
        filter_upwards [Lp.coeFn_sub (z t₁).2 (z t₂).2] with x hx
        rw [hx, Pi.sub_apply]
      rw [integral_congr_ae hae_i, ← integral_congr_ae hae_rhs]
      exact integral_abs_graphonKernelCLM_le G.graphon ((z t₁).2 - (z t₂).2)
    rw [aggregateTimeL1Diff_def, ← integral_add hint_lhs1 hint_lhs2]
    calc ∫ y : I,
          (|((fbodeAggregateMap G hII z t₁).1 y) - ((fbodeAggregateMap G hII z t₂).1 y)| +
            |((fbodeAggregateMap G hII z t₁).2 y) - ((fbodeAggregateMap G hII z t₂).2 y)|)
        ≤ ∫ y : I, (C₁ * |(t₁ : ℝ) - t₂| +
            C₂ * (|evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂| +
              |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|)) :=
          integral_mono_ae (hint_lhs1.add hint_lhs2)
            ((integrable_const _).add ((hint_eK.add hint_eI).const_mul _)) hae
      _ = C₁ * |(t₁ : ℝ) - t₂| +
            C₂ * ((∫ y : I,
                |evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂|) +
              (∫ y : I,
                |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|)) := by
          rw [integral_add
              (f := fun _ : I ↦ C₁ * |(t₁ : ℝ) - t₂|)
              (g := fun y : I ↦ C₂ *
                (|evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂| +
                  |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|))
              (integrable_const _) ((hint_eK.add hint_eI).const_mul _),
            integral_const,
            integral_const_mul C₂ (fun y : I ↦
              |evalGraphonAggK G.graphon hT z y t₁ - evalGraphonAggK G.graphon hT z y t₂| +
                |evalGraphonAggI G.graphon hT z y t₁ - evalGraphonAggI G.graphon hT z y t₂|),
            integral_add hint_eK hint_eI]
          simp
      _ ≤ C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂ := by
          rw [aggregateTimeL1Diff_def]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hK_lift hI_lift) hC₂0) _
  have hbox := fbodeAggregateMap_mem_box hII hz
  have hL2_1 : ‖(fbodeAggregateMap G hII z t₁).1 - (fbodeAggregateMap G hII z t₂).1‖ ≤
      Real.sqrt (G.controlBound * (C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂)) := by
    have hae_bd : ∀ᵐ y : I,
        |((fbodeAggregateMap G hII z t₁).1 - (fbodeAggregateMap G hII z t₂).1) y| ≤
          G.controlBound := by
      filter_upwards [(hbox t₁).1, (hbox t₂).1,
        Lp.coeFn_sub (fbodeAggregateMap G hII z t₁).1 (fbodeAggregateMap G hII z t₂).1]
        with y hb1 hb2 hsub
      rw [hsub, Pi.sub_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
    have hint_eq : (∫ y : I,
        |((fbodeAggregateMap G hII z t₁).1 - (fbodeAggregateMap G hII z t₂).1) y|) =
        ∫ y : I, |((fbodeAggregateMap G hII z t₁).1 y) - ((fbodeAggregateMap G hII z t₂).1 y)| := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fbodeAggregateMap G hII z t₁).1
        (fbodeAggregateMap G hII z t₂).1] with y hsub
      rw [hsub, Pi.sub_apply]
    have hint_nn : 0 ≤ ∫ y : I,
        |((fbodeAggregateMap G hII z t₁).2 y) - ((fbodeAggregateMap G hII z t₂).2 y)| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    refine (norm_lp_le_sqrt_mul_integral_abs _ hae_bd).trans (Real.sqrt_le_sqrt ?_)
    rw [hint_eq]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [aggregateTimeL1Diff_def] at hL1_bound
    linarith
  have hL2_2 : ‖(fbodeAggregateMap G hII z t₁).2 - (fbodeAggregateMap G hII z t₂).2‖ ≤
      Real.sqrt (G.controlBound * (C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂)) := by
    have hae_bd : ∀ᵐ y : I,
        |((fbodeAggregateMap G hII z t₁).2 - (fbodeAggregateMap G hII z t₂).2) y| ≤
          G.controlBound := by
      filter_upwards [(hbox t₁).2, (hbox t₂).2,
        Lp.coeFn_sub (fbodeAggregateMap G hII z t₁).2 (fbodeAggregateMap G hII z t₂).2]
        with y hb1 hb2 hsub
      rw [hsub, Pi.sub_apply]
      exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
    have hint_eq : (∫ y : I,
        |((fbodeAggregateMap G hII z t₁).2 - (fbodeAggregateMap G hII z t₂).2) y|) =
        ∫ y : I, |((fbodeAggregateMap G hII z t₁).2 y) - ((fbodeAggregateMap G hII z t₂).2 y)| := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fbodeAggregateMap G hII z t₁).2
        (fbodeAggregateMap G hII z t₂).2] with y hsub
      rw [hsub, Pi.sub_apply]
    have hint_nn : 0 ≤ ∫ y : I,
        |((fbodeAggregateMap G hII z t₁).1 y) - ((fbodeAggregateMap G hII z t₂).1 y)| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    refine (norm_lp_le_sqrt_mul_integral_abs _ hae_bd).trans (Real.sqrt_le_sqrt ?_)
    rw [hint_eq]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [aggregateTimeL1Diff_def] at hL1_bound
    linarith
  refine ⟨hL1_bound, ?_⟩
  rw [Prod.norm_def]
  exact max_le hL2_1 hL2_2

private def invariantAggregateSet (G : GraphonRumorGame) (L : ℝ) :
    Set C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
  nonnegAggregateBoxSet G.horizon G.controlBound ∩
    {z | ∀ t₁ t₂ : Icc (0 : ℝ) G.horizon, aggregateTimeL1Diff z t₁ t₂ ≤ L * |(t₁ : ℝ) - t₂|}

private lemma isClosed_invariantAggregateSet (G : GraphonRumorGame) (L : ℝ) :
    IsClosed (invariantAggregateSet G L) := by
  refine (isClosed_nonnegAggregateBoxSet G.horizon G.controlBound).inter ?_
  have heq : {z : C(Icc (0 : ℝ) G.horizon,
      Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) |
        ∀ t₁ t₂ : Icc (0 : ℝ) G.horizon, aggregateTimeL1Diff z t₁ t₂ ≤ L * |(t₁ : ℝ) - t₂|} =
      ⋂ (t₁ : Icc (0 : ℝ) G.horizon) (t₂ : Icc (0 : ℝ) G.horizon),
        {z | aggregateTimeL1Diff z t₁ t₂ ≤ L * |(t₁ : ℝ) - t₂|} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter]
  rw [heq]
  refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦ ?_
  exact isClosed_le (continuous_aggregateTimeL1Diff t₁ t₂) continuous_const

private lemma convex_invariantAggregateSet (G : GraphonRumorGame) (L : ℝ) :
    Convex ℝ (invariantAggregateSet G L) := by
  refine (convex_nonnegAggregateBoxSet G.horizon G.controlBound).inter ?_
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab t₁ t₂
  have h1 : ∫ x : I, |((a • z₁ + b • z₂) t₁).1 x - ((a • z₁ + b • z₂) t₂).1 x| ≤
      a * (∫ x : I, |(z₁ t₁).1 x - (z₁ t₂).1 x|) +
        b * (∫ x : I, |(z₂ t₁).1 x - (z₂ t₂).1 x|) := by
    have hi1 : Integrable (fun x : I ↦ |(z₁ t₁).1 x - (z₁ t₂).1 x|) volume :=
      (((Lp.memLp (z₁ t₁).1).integrable one_le_two).sub
        ((Lp.memLp (z₁ t₂).1).integrable one_le_two)).abs
    have hi2 : Integrable (fun x : I ↦ |(z₂ t₁).1 x - (z₂ t₂).1 x|) volume :=
      (((Lp.memLp (z₂ t₁).1).integrable one_le_two).sub
        ((Lp.memLp (z₂ t₂).1).integrable one_le_two)).abs
    have hae : (fun x : I ↦ |((a • z₁ + b • z₂) t₁).1 x - ((a • z₁ + b • z₂) t₂).1 x|) ≤ᵐ[volume]
        fun x : I ↦ a * |(z₁ t₁).1 x - (z₁ t₂).1 x| + b * |(z₂ t₁).1 x - (z₂ t₂).1 x| := by
      filter_upwards [Lp.coeFn_add (a • (z₁ t₁).1) (b • (z₂ t₁).1),
        Lp.coeFn_add (a • (z₁ t₂).1) (b • (z₂ t₂).1),
        Lp.coeFn_smul a (z₁ t₁).1, Lp.coeFn_smul b (z₂ t₁).1,
        Lp.coeFn_smul a (z₁ t₂).1, Lp.coeFn_smul b (z₂ t₂).1]
        with x hadd1 hadd2 hs11 hs21 hs12 hs22
      change |(a • (z₁ t₁).1 + b • (z₂ t₁).1) x - (a • (z₁ t₂).1 + b • (z₂ t₂).1) x| ≤ _
      rw [hadd1, hadd2, Pi.add_apply, Pi.add_apply, hs11, hs21, hs12, hs22,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hid : (a * (z₁ t₁).1 x + b * (z₂ t₁).1 x) - (a * (z₁ t₂).1 x + b * (z₂ t₂).1 x) =
          a * ((z₁ t₁).1 x - (z₁ t₂).1 x) + b * ((z₂ t₁).1 x - (z₂ t₂).1 x) := by ring
      rw [hid]
      calc |a * ((z₁ t₁).1 x - (z₁ t₂).1 x) + b * ((z₂ t₁).1 x - (z₂ t₂).1 x)|
          ≤ |a * ((z₁ t₁).1 x - (z₁ t₂).1 x)| + |b * ((z₂ t₁).1 x - (z₂ t₂).1 x)| :=
            abs_add_le _ _
        _ = a * |(z₁ t₁).1 x - (z₁ t₂).1 x| + b * |(z₂ t₁).1 x - (z₂ t₂).1 x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hint_lhs : Integrable (fun x : I ↦
        |((a • z₁ + b • z₂) t₁).1 x - ((a • z₁ + b • z₂) t₂).1 x|) volume :=
      (((Lp.memLp ((a • z₁ + b • z₂) t₁).1).integrable one_le_two).sub
        ((Lp.memLp ((a • z₁ + b • z₂) t₂).1).integrable one_le_two)).abs
    calc ∫ x : I, |((a • z₁ + b • z₂) t₁).1 x - ((a • z₁ + b • z₂) t₂).1 x|
        ≤ ∫ x : I, (a * |(z₁ t₁).1 x - (z₁ t₂).1 x| + b * |(z₂ t₁).1 x - (z₂ t₂).1 x|) :=
          integral_mono_ae hint_lhs ((hi1.const_mul a).add (hi2.const_mul b)) hae
      _ = a * (∫ x : I, |(z₁ t₁).1 x - (z₁ t₂).1 x|) +
            b * (∫ x : I, |(z₂ t₁).1 x - (z₂ t₂).1 x|) := by
          rw [integral_add (hi1.const_mul a) (hi2.const_mul b),
            integral_const_mul, integral_const_mul]
  have h2 : ∫ x : I, |((a • z₁ + b • z₂) t₁).2 x - ((a • z₁ + b • z₂) t₂).2 x| ≤
      a * (∫ x : I, |(z₁ t₁).2 x - (z₁ t₂).2 x|) +
        b * (∫ x : I, |(z₂ t₁).2 x - (z₂ t₂).2 x|) := by
    have hi1 : Integrable (fun x : I ↦ |(z₁ t₁).2 x - (z₁ t₂).2 x|) volume :=
      (((Lp.memLp (z₁ t₁).2).integrable one_le_two).sub
        ((Lp.memLp (z₁ t₂).2).integrable one_le_two)).abs
    have hi2 : Integrable (fun x : I ↦ |(z₂ t₁).2 x - (z₂ t₂).2 x|) volume :=
      (((Lp.memLp (z₂ t₁).2).integrable one_le_two).sub
        ((Lp.memLp (z₂ t₂).2).integrable one_le_two)).abs
    have hae : (fun x : I ↦ |((a • z₁ + b • z₂) t₁).2 x - ((a • z₁ + b • z₂) t₂).2 x|) ≤ᵐ[volume]
        fun x : I ↦ a * |(z₁ t₁).2 x - (z₁ t₂).2 x| + b * |(z₂ t₁).2 x - (z₂ t₂).2 x| := by
      filter_upwards [Lp.coeFn_add (a • (z₁ t₁).2) (b • (z₂ t₁).2),
        Lp.coeFn_add (a • (z₁ t₂).2) (b • (z₂ t₂).2),
        Lp.coeFn_smul a (z₁ t₁).2, Lp.coeFn_smul b (z₂ t₁).2,
        Lp.coeFn_smul a (z₁ t₂).2, Lp.coeFn_smul b (z₂ t₂).2]
        with x hadd1 hadd2 hs11 hs21 hs12 hs22
      change |(a • (z₁ t₁).2 + b • (z₂ t₁).2) x - (a • (z₁ t₂).2 + b • (z₂ t₂).2) x| ≤ _
      rw [hadd1, hadd2, Pi.add_apply, Pi.add_apply, hs11, hs21, hs12, hs22,
        Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hid : (a * (z₁ t₁).2 x + b * (z₂ t₁).2 x) - (a * (z₁ t₂).2 x + b * (z₂ t₂).2 x) =
          a * ((z₁ t₁).2 x - (z₁ t₂).2 x) + b * ((z₂ t₁).2 x - (z₂ t₂).2 x) := by ring
      rw [hid]
      calc |a * ((z₁ t₁).2 x - (z₁ t₂).2 x) + b * ((z₂ t₁).2 x - (z₂ t₂).2 x)|
          ≤ |a * ((z₁ t₁).2 x - (z₁ t₂).2 x)| + |b * ((z₂ t₁).2 x - (z₂ t₂).2 x)| :=
            abs_add_le _ _
        _ = a * |(z₁ t₁).2 x - (z₁ t₂).2 x| + b * |(z₂ t₁).2 x - (z₂ t₂).2 x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hint_lhs : Integrable (fun x : I ↦
        |((a • z₁ + b • z₂) t₁).2 x - ((a • z₁ + b • z₂) t₂).2 x|) volume :=
      (((Lp.memLp ((a • z₁ + b • z₂) t₁).2).integrable one_le_two).sub
        ((Lp.memLp ((a • z₁ + b • z₂) t₂).2).integrable one_le_two)).abs
    calc ∫ x : I, |((a • z₁ + b • z₂) t₁).2 x - ((a • z₁ + b • z₂) t₂).2 x|
        ≤ ∫ x : I, (a * |(z₁ t₁).2 x - (z₁ t₂).2 x| + b * |(z₂ t₁).2 x - (z₂ t₂).2 x|) :=
          integral_mono_ae hint_lhs ((hi1.const_mul a).add (hi2.const_mul b)) hae
      _ = a * (∫ x : I, |(z₁ t₁).2 x - (z₁ t₂).2 x|) +
            b * (∫ x : I, |(z₂ t₁).2 x - (z₂ t₂).2 x|) := by
          rw [integral_add (hi1.const_mul a) (hi2.const_mul b),
            integral_const_mul, integral_const_mul]
  have hmul1 := mul_le_mul_of_nonneg_left (hz₁ t₁ t₂) ha
  have hmul2 := mul_le_mul_of_nonneg_left (hz₂ t₁ t₂) hb
  calc aggregateTimeL1Diff (a • z₁ + b • z₂) t₁ t₂
      ≤ a * aggregateTimeL1Diff z₁ t₁ t₂ + b * aggregateTimeL1Diff z₂ t₁ t₂ := by
        rw [aggregateTimeL1Diff_def, aggregateTimeL1Diff_def, aggregateTimeL1Diff_def]
        linarith
    _ ≤ a * (L * |(t₁ : ℝ) - t₂|) + b * (L * |(t₁ : ℝ) - t₂|) := add_le_add hmul1 hmul2
    _ = L * |(t₁ : ℝ) - t₂| := by linear_combination (L * |(t₁ : ℝ) - t₂|) * hab

private lemma zero_mem_invariantAggregateSet (G : GraphonRumorGame) (hA : 0 ≤ G.controlBound)
    {L : ℝ} (hL : 0 ≤ L) :
    (0 : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) ∈
      invariantAggregateSet G L := by
  refine ⟨zero_mem_nonnegAggregateBoxSet G.horizon hA, fun t₁ t₂ ↦ ?_⟩
  have h0 : aggregateTimeL1Diff
      (0 : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
      t₁ t₂ = 0 := by
    rw [aggregateTimeL1Diff_def]
    simp
  rw [h0]
  exact mul_nonneg hL (abs_nonneg _)

private lemma totallyBounded_graphonLiftCurve_invariant (G : GraphonRumorGame)
    (hG : HasStandingBoundsI G) {L : ℝ} (hL0 : 0 ≤ L) :
    TotallyBounded (Set.range fun z : invariantAggregateSet G L ↦
      graphonLiftCurve G.graphon z.1) := by
  have hA := hG.2.1
  obtain ⟨Q₀, hQ₀_comp, hQ₀_sub⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact
      (graphonKernelCLM G.graphon).toLinearMap (by linarith : 0 < G.controlBound + 1)).mp
      (isCompactOperator_graphonKernelCLM G.graphon)
  let lift : invariantAggregateSet G L →
      C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
    fun z ↦ graphonLiftCurve G.graphon z.1
  have hlift_equi : Equicontinuous fun z : invariantAggregateSet G L ↦ ⇑(lift z) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun t ht z ↦ ?_⟩
    have hdist_t : |(t : ℝ) - t₀| < ε / (L + 1) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using ht
    have h1 : ‖graphonKernelCLM G.graphon (z.1 t).1 - graphonKernelCLM G.graphon (z.1 t₀).1‖ ≤
        L * |(t : ℝ) - t₀| := by
      rw [← map_sub]
      refine (norm_graphonKernelCLM_le_integral_abs' G.graphon _).trans ?_
      have hae : (fun y : I ↦ |((z.1 t).1 - (z.1 t₀).1) y|) =ᵐ[volume]
          fun y : I ↦ |(z.1 t).1 y - (z.1 t₀).1 y| := by
        filter_upwards [Lp.coeFn_sub (z.1 t).1 (z.1 t₀).1] with y hy
        rw [hy, Pi.sub_apply]
      rw [integral_congr_ae hae]
      have hnn : 0 ≤ ∫ y : I, |(z.1 t).1 y - (z.1 t₀).1 y| := integral_nonneg fun _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∫ y : I, |(z.1 t).2 y - (z.1 t₀).2 y| := integral_nonneg fun _ ↦ abs_nonneg _
      have hlip := z.2.2 t t₀
      rw [aggregateTimeL1Diff_def] at hlip
      linarith
    have h2 : ‖graphonKernelCLM G.graphon (z.1 t).2 - graphonKernelCLM G.graphon (z.1 t₀).2‖ ≤
        L * |(t : ℝ) - t₀| := by
      rw [← map_sub]
      refine (norm_graphonKernelCLM_le_integral_abs' G.graphon _).trans ?_
      have hae : (fun y : I ↦ |((z.1 t).2 - (z.1 t₀).2) y|) =ᵐ[volume]
          fun y : I ↦ |(z.1 t).2 y - (z.1 t₀).2 y| := by
        filter_upwards [Lp.coeFn_sub (z.1 t).2 (z.1 t₀).2] with y hy
        rw [hy, Pi.sub_apply]
      rw [integral_congr_ae hae]
      have hnn : 0 ≤ ∫ y : I, |(z.1 t).1 y - (z.1 t₀).1 y| := integral_nonneg fun _ ↦ abs_nonneg _
      have hnn2 : 0 ≤ ∫ y : I, |(z.1 t).2 y - (z.1 t₀).2 y| := integral_nonneg fun _ ↦ abs_nonneg _
      have hlip := z.2.2 t t₀
      rw [aggregateTimeL1Diff_def] at hlip
      linarith
    rw [dist_comm, dist_eq_norm]
    change ‖lift z t - lift z t₀‖ < ε
    rw [Prod.norm_def]
    calc max ‖graphonKernelCLM G.graphon (z.1 t).1 - graphonKernelCLM G.graphon (z.1 t₀).1‖
          ‖graphonKernelCLM G.graphon (z.1 t).2 - graphonKernelCLM G.graphon (z.1 t₀).2‖
        ≤ L * |(t : ℝ) - t₀| := max_le h1 h2
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist_t.le hL0
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hcomp_lift : IsCompact (closure (Set.range lift)) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hlift_equi fun s ↦ ?_
    refine ⟨Q₀ ×ˢ Q₀, hQ₀_comp.prod hQ₀_comp, fun z ↦ ?_⟩
    change lift z s ∈ Q₀ ×ˢ Q₀
    have hb1 : (z.1 s).1 ∈ Metric.closedBall 0 (G.controlBound + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
      have hae : ∀ᵐ y : I, ‖((z.1 s).1 : I → ℝ) y‖ ≤ G.controlBound + 1 := by
        filter_upwards [(z.2.1 s).1] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
        linarith [hy.2]
      exact (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae).trans_eq (by simp)
    have hb2 : (z.1 s).2 ∈ Metric.closedBall 0 (G.controlBound + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
      refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
      have hae : ∀ᵐ y : I, ‖((z.1 s).2 : I → ℝ) y‖ ≤ G.controlBound + 1 := by
        filter_upwards [(z.2.1 s).2] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
        linarith [hy.2]
      exact (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae).trans_eq (by simp)
    exact ⟨hQ₀_sub (mem_image_of_mem _ hb1), hQ₀_sub (mem_image_of_mem _ hb2)⟩
  exact hcomp_lift.totallyBounded.subset subset_closure

private lemma eps_net_bound {C L M ε : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hM : 0 ≤ M) (hε : 0 < ε) :
    C * (4 * L * (ε / (16 * C * (L + 1))) + 2 * M * (ε / (8 * C * (M + 1)))) < ε := by
  have hδ0 : 0 ≤ ε / (16 * C * (L + 1)) := by positivity
  have hη0 : 0 ≤ ε / (8 * C * (M + 1)) := by positivity
  have h1 : C * (4 * L * (ε / (16 * C * (L + 1)))) ≤ ε / 4 := by
    calc C * (4 * L * (ε / (16 * C * (L + 1))))
        ≤ C * (4 * (L + 1) * (ε / (16 * C * (L + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hδ0) hC.le
      _ = ε / 4 := by
          have hL1 : L + 1 ≠ 0 := by linarith
          field_simp [hC.ne', hL1]
          ring
  have h2 : C * (2 * M * (ε / (8 * C * (M + 1)))) ≤ ε / 4 := by
    calc C * (2 * M * (ε / (8 * C * (M + 1))))
        ≤ C * (2 * (M + 1) * (ε / (8 * C * (M + 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hη0) hC.le
      _ = ε / 4 := by
          have hM1 : M + 1 ≠ 0 := by linarith
          field_simp [hC.ne', hM1]
          ring
  calc C * (4 * L * (ε / (16 * C * (L + 1))) + 2 * M * (ε / (8 * C * (M + 1))))
      = C * (4 * L * (ε / (16 * C * (L + 1)))) + C * (2 * M * (ε / (8 * C * (M + 1)))) := by ring
    _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
    _ < ε := by linarith

private lemma totallyBounded_fbodeAggregateMap_slice {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {L : ℝ} (hL0 : 0 ≤ L) (t : Icc (0 : ℝ) G.horizon) :
    TotallyBounded (Set.range fun z : invariantAggregateSet G L ↦
      fbodeAggregateMap G hII z.1 t) := by
  have hG := hII.1
  have hT := hG.1.le
  have hA := hG.2.1
  let C_flow := fbodeFlowLipConst G.horizon G.controlBound lamKBar lamIBar cBar βBar μBar
  have hCflow_pos : 0 < C_flow := fbodeFlowLipConst_pos hII
  let K := invariantAggregateSet G L
  let lift : K →
      C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
    fun z ↦ graphonLiftCurve G.graphon z.1
  have hlift_tb : TotallyBounded (Set.range lift) :=
    totallyBounded_graphonLiftCurve_invariant G hG hL0
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ : ℝ := ε / (16 * C_flow * (L + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨T_set, hT_fin, hT_cov⟩ :=
    Metric.totallyBounded_iff.mp
      (isCompact_univ (X := Icc (0 : ℝ) G.horizon)).totallyBounded δ hδ
  let S_time : Finset (Icc (0 : ℝ) G.horizon) := hT_fin.toFinset
  have hS_time_cov : ∀ s : Icc (0 : ℝ) G.horizon, ∃ τ ∈ S_time, |(s : ℝ) - τ| < δ := by
    intro s
    have hs_mem : s ∈ ⋃ τ ∈ T_set, Metric.ball τ δ := hT_cov (mem_univ s)
    rcases mem_iUnion₂.mp hs_mem with ⟨τ, hτ, hball⟩
    exact ⟨τ, hT_fin.mem_toFinset.mpr hτ, by simpa [Subtype.dist_eq, Real.dist_eq] using hball⟩
  let η : ℝ := ε / (8 * C_flow * (S_time.card + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨U_set, hU_fin, hU_cov⟩ :=
    Metric.totallyBounded_iff.mp hlift_tb (η / 2) (by positivity)
  classical
  let pickZ :
      C(Icc (0 : ℝ) G.horizon,
        Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) → K := fun u ↦
    if h : ∃ z : K, u ∈ Metric.ball (lift z) (η / 2) then h.choose
    else ⟨0, zero_mem_invariantAggregateSet G hA hL0⟩
  let S_z : Finset K := hU_fin.toFinset.image pickZ
  let S_out : Finset (Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
    S_z.image (fun w ↦ fbodeAggregateMap G hII w.1 t)
  refine ⟨(S_out : Set _), S_out.finite_toSet, ?_⟩
  rintro _ ⟨z, rfl⟩
  have hz_cov : lift z ∈ ⋃ u ∈ U_set, Metric.ball u (η / 2) := hU_cov (mem_range_self z)
  rcases mem_iUnion₂.mp hz_cov with ⟨u, hu, hball_u⟩
  have hex_u : ∃ z' : K, u ∈ Metric.ball (lift z') (η / 2) :=
    ⟨z, by rw [Metric.mem_ball] at hball_u ⊢; rw [dist_comm]; exact hball_u⟩
  let w : K := pickZ u
  have hw_mem : w ∈ S_z := Finset.mem_image_of_mem pickZ (hU_fin.mem_toFinset.mpr hu)
  have hw_ball : u ∈ Metric.ball (lift w) (η / 2) := by
    simp only [w, pickZ, hex_u, ↓reduceDIte]
    exact hex_u.choose_spec
  have hdist_lift : dist (lift z) (lift w) < η := by
    calc dist (lift z) (lift w)
        ≤ dist (lift z) u + dist u (lift w) := dist_triangle _ _ _
      _ < η / 2 + η / 2 :=
          add_lt_add (Metric.mem_ball.mp hball_u) (Metric.mem_ball.mp hw_ball)
      _ = η := add_halves η
  have hae_z : ∀ᵐ y : I, ∀ τ ∈ S_time,
      ((lift z τ).1 : I → ℝ) y = evalGraphonAggK G.graphon hT z.1 y τ ∧
        ((lift z τ).2 : I → ℝ) y = evalGraphonAggI G.graphon hT z.1 y τ := by
    rw [eventually_all_finset]
    intro τ _
    filter_upwards [(ae_coeFn_graphonLiftCurve G.graphon hT z.1 τ).1,
      (ae_coeFn_graphonLiftCurve G.graphon hT z.1 τ).2] with y h1 h2
    exact ⟨h1, h2⟩
  have hae_w : ∀ᵐ y : I, ∀ τ ∈ S_time,
      ((lift w τ).1 : I → ℝ) y = evalGraphonAggK G.graphon hT w.1 y τ ∧
        ((lift w τ).2 : I → ℝ) y = evalGraphonAggI G.graphon hT w.1 y τ := by
    rw [eventually_all_finset]
    intro τ _
    filter_upwards [(ae_coeFn_graphonLiftCurve G.graphon hT w.1 τ).1,
      (ae_coeFn_graphonLiftCurve G.graphon hT w.1 τ).2] with y h1 h2
    exact ⟨h1, h2⟩
  have hae_flow_z := ae_coeFn_flowAggregateMap G hG
    (fun x e ↦ fbodeHjb_cont hII z.2.1 x e)
    (fun x e ↦ (fbodeState_spec hII z.2.1 x).1.1 e)
    (fun _ hs e ↦ measurable_hjbAgentTrajectory_of_box hII z.2.1 hs e)
    (fun _ hs e ↦ measurable_agentStateTrajectory_of_box hII z.2.1 hs e)
    (fun x r hr ↦ (fbodeState_spec hII z.2.1 x).2 r hr)
    (graphonLiftCurve G.graphon z.1) t
  have hae_flow_w := ae_coeFn_flowAggregateMap G hG
    (fun x e ↦ fbodeHjb_cont hII w.2.1 x e)
    (fun x e ↦ (fbodeState_spec hII w.2.1 x).1.1 e)
    (fun _ hs e ↦ measurable_hjbAgentTrajectory_of_box hII w.2.1 hs e)
    (fun _ hs e ↦ measurable_agentStateTrajectory_of_box hII w.2.1 hs e)
    (fun x r hr ↦ (fbodeState_spec hII w.2.1 x).2 r hr)
    (graphonLiftCurve G.graphon w.1) t
  have heval_lip (q : K) (y : I) (s₁ s₂ : Icc (0 : ℝ) G.horizon) :
      |evalGraphonAggK G.graphon hT q.1 y s₁ - evalGraphonAggK G.graphon hT q.1 y s₂| ≤
        L * |(s₁ : ℝ) - s₂| ∧
      |evalGraphonAggI G.graphon hT q.1 y s₁ - evalGraphonAggI G.graphon hT q.1 y s₂| ≤
        L * |(s₁ : ℝ) - s₂| := by
    have hlip := q.2.2 s₁ s₂
    rw [aggregateTimeL1Diff_def] at hlip
    have hnn1 : 0 ≤ ∫ x : I, |(q.1 s₁).1 x - (q.1 s₂).1 x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hnn2 : 0 ≤ ∫ x : I, |(q.1 s₁).2 x - (q.1 s₂).2 x| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hW_int (f g : Lp ℝ 2 (volume : Measure I)) :
        |(∫ x : I, G.graphon y x * f x) - (∫ x : I, G.graphon y x * g x)| ≤
          ∫ x : I, |f x - g x| := by
      have hf : Integrable (fun x : I ↦ G.graphon y x * f x) volume :=
        ((Lp.memLp f).integrable one_le_two).bdd_mul
          ((G.graphon.measurable.comp measurable_prodMk_left).aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (G.graphon.nonneg y x)]
            exact G.graphon.le_one y x)
      have hg : Integrable (fun x : I ↦ G.graphon y x * g x) volume :=
        ((Lp.memLp g).integrable one_le_two).bdd_mul
          ((G.graphon.measurable.comp measurable_prodMk_left).aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (G.graphon.nonneg y x)]
            exact G.graphon.le_one y x)
      have hfg : Integrable (fun x : I ↦ |f x - g x|) volume :=
        (((Lp.memLp f).integrable one_le_two).sub
          ((Lp.memLp g).integrable one_le_two)).abs
      rw [← integral_sub hf hg]
      refine abs_integral_le_integral_abs.trans
        (integral_mono (hf.sub hg).abs hfg fun x ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (G.graphon.nonneg y x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (G.graphon.le_one y x)
    refine ⟨?_, ?_⟩
    · rw [evalGraphonAggK_def, evalGraphonAggK_def, projIcc_coe hT s₁.2, projIcc_coe hT s₂.2]
      exact (hW_int (q.1 s₁).1 (q.1 s₂).1).trans (le_trans (le_add_of_nonneg_right hnn2) hlip)
    · rw [evalGraphonAggI_def, evalGraphonAggI_def, projIcc_coe hT s₁.2, projIcc_coe hT s₂.2]
      exact (hW_int (q.1 s₁).2 (q.1 s₂).2).trans (le_trans (le_add_of_nonneg_left hnn1) hlip)
  have hae_DZ : ∀ᵐ y : I, ∀ s ∈ Icc 0 G.horizon,
      |evalGraphonAggK G.graphon hT z.1 y s - evalGraphonAggK G.graphon hT w.1 y s| +
        |evalGraphonAggI G.graphon hT z.1 y s - evalGraphonAggI G.graphon hT w.1 y s| ≤
      4 * L * δ + ∑ τ ∈ S_time,
        (|(lift z τ).1 y - (lift w τ).1 y| + |(lift z τ).2 y - (lift w τ).2 y|) := by
    filter_upwards [hae_z, hae_w] with y hyz hyw s hs
    let s' : Icc (0 : ℝ) G.horizon := ⟨s, hs⟩
    obtain ⟨τ, hτ, hτ_dist⟩ := hS_time_cov s'
    have hzK_s := (heval_lip z y s' τ).1
    have hwK_s := (heval_lip w y τ s').1
    have hzI_s := (heval_lip z y s' τ).2
    have hwI_s := (heval_lip w y τ s').2
    have hsum_K : |(lift z τ).1 y - (lift w τ).1 y| ≤
        ∑ τ' ∈ S_time, |(lift z τ').1 y - (lift w τ').1 y| :=
      Finset.single_le_sum (f := fun τ' ↦ |(lift z τ').1 y - (lift w τ').1 y|)
        (fun _ _ ↦ abs_nonneg _) hτ
    have hsum_I : |(lift z τ).2 y - (lift w τ).2 y| ≤
        ∑ τ' ∈ S_time, |(lift z τ').2 y - (lift w τ').2 y| :=
      Finset.single_le_sum (f := fun τ' ↦ |(lift z τ').2 y - (lift w τ').2 y|)
        (fun _ _ ↦ abs_nonneg _) hτ
    have hK_tri :
        |evalGraphonAggK G.graphon hT z.1 y s - evalGraphonAggK G.graphon hT w.1 y s| ≤
          2 * L * δ + ∑ τ' ∈ S_time, |(lift z τ').1 y - (lift w τ').1 y| := by
      have hid :
          evalGraphonAggK G.graphon hT z.1 y s - evalGraphonAggK G.graphon hT w.1 y s =
          (evalGraphonAggK G.graphon hT z.1 y s - evalGraphonAggK G.graphon hT z.1 y τ) +
          (evalGraphonAggK G.graphon hT z.1 y τ - evalGraphonAggK G.graphon hT w.1 y τ) +
          (evalGraphonAggK G.graphon hT w.1 y τ - evalGraphonAggK G.graphon hT w.1 y s) := by
        ring
      rw [hid]
      have ht1 := abs_add_le
        ((evalGraphonAggK G.graphon hT z.1 y s - evalGraphonAggK G.graphon hT z.1 y τ) +
          (evalGraphonAggK G.graphon hT z.1 y τ - evalGraphonAggK G.graphon hT w.1 y τ))
        (evalGraphonAggK G.graphon hT w.1 y τ - evalGraphonAggK G.graphon hT w.1 y s)
      have ht2 := abs_add_le
        (evalGraphonAggK G.graphon hT z.1 y s - evalGraphonAggK G.graphon hT z.1 y τ)
        (evalGraphonAggK G.graphon hT z.1 y τ - evalGraphonAggK G.graphon hT w.1 y τ)
      have hmid :
          |evalGraphonAggK G.graphon hT z.1 y τ - evalGraphonAggK G.graphon hT w.1 y τ| =
            |(lift z τ).1 y - (lift w τ).1 y| := by
        rw [← (hyz τ hτ).1, ← (hyw τ hτ).1]
      have hld1 : L * |(s' : ℝ) - τ| ≤ L * δ :=
        mul_le_mul_of_nonneg_left hτ_dist.le hL0
      have hld2 : L * |(τ : ℝ) - s'| ≤ L * δ := by
        rw [abs_sub_comm]
        exact hld1
      linarith
    have hI_tri :
        |evalGraphonAggI G.graphon hT z.1 y s - evalGraphonAggI G.graphon hT w.1 y s| ≤
          2 * L * δ + ∑ τ' ∈ S_time, |(lift z τ').2 y - (lift w τ').2 y| := by
      have hid :
          evalGraphonAggI G.graphon hT z.1 y s - evalGraphonAggI G.graphon hT w.1 y s =
          (evalGraphonAggI G.graphon hT z.1 y s - evalGraphonAggI G.graphon hT z.1 y τ) +
          (evalGraphonAggI G.graphon hT z.1 y τ - evalGraphonAggI G.graphon hT w.1 y τ) +
          (evalGraphonAggI G.graphon hT w.1 y τ - evalGraphonAggI G.graphon hT w.1 y s) := by
        ring
      rw [hid]
      have ht1 := abs_add_le
        ((evalGraphonAggI G.graphon hT z.1 y s - evalGraphonAggI G.graphon hT z.1 y τ) +
          (evalGraphonAggI G.graphon hT z.1 y τ - evalGraphonAggI G.graphon hT w.1 y τ))
        (evalGraphonAggI G.graphon hT w.1 y τ - evalGraphonAggI G.graphon hT w.1 y s)
      have ht2 := abs_add_le
        (evalGraphonAggI G.graphon hT z.1 y s - evalGraphonAggI G.graphon hT z.1 y τ)
        (evalGraphonAggI G.graphon hT z.1 y τ - evalGraphonAggI G.graphon hT w.1 y τ)
      have hmid :
          |evalGraphonAggI G.graphon hT z.1 y τ - evalGraphonAggI G.graphon hT w.1 y τ| =
            |(lift z τ).2 y - (lift w τ).2 y| := by
        rw [← (hyz τ hτ).2, ← (hyw τ hτ).2]
      have hld1 : L * |(s' : ℝ) - τ| ≤ L * δ :=
        mul_le_mul_of_nonneg_left hτ_dist.le hL0
      have hld2 : L * |(τ : ℝ) - s'| ≤ L * δ := by
        rw [abs_sub_comm]
        exact hld1
      linarith
    rw [Finset.sum_add_distrib]
    linarith
  let S_pair := S_time.disjSum S_time
  let liftZPair : Icc (0 : ℝ) G.horizon ⊕ Icc (0 : ℝ) G.horizon →
      Lp ℝ 2 (volume : Measure I) :=
    Sum.elim (fun τ' ↦ (lift z τ').1) (fun τ' ↦ (lift z τ').2)
  let liftWPair : Icc (0 : ℝ) G.horizon ⊕ Icc (0 : ℝ) G.horizon →
      Lp ℝ 2 (volume : Measure I) :=
    Sum.elim (fun τ' ↦ (lift w τ').1) (fun τ' ↦ (lift w τ').2)
  have hae_lift_z := ae_coeFn_graphonLiftCurve G.graphon hT z.1 t
  have hae_lift_w := ae_coeFn_graphonLiftCurve G.graphon hT w.1 t
  have hae_comp_K : ∀ᵐ y : I,
      |((fbodeAggregateMap G hII z.1 t).1 y) - ((fbodeAggregateMap G hII w.1 t).1 y)| ≤
        C_flow * (4 * L * δ + ∑ τ ∈ S_pair, |liftZPair τ y - liftWPair τ y|) := by
    rw [fbodeAggregateMap_eq_of_mem hII z.2.1, fbodeAggregateMap_eq_of_mem hII w.2.1]
    filter_upwards [hae_flow_z.1, hae_flow_w.1, hae_lift_z.1, hae_lift_z.2,
      hae_lift_w.1, hae_lift_w.2, hae_DZ] with y hfz hfw hKz hIz hKw hIw hdz
    rw [hfz, hfw, aggregateFlowSlice_def, aggregateFlowSlice_def,
      hKz, hIz, hKw, hIw, ← fbodeCtrl_def, ← fbodeCtrl_def]
    have hsum_eq : ∑ τ ∈ S_pair, |liftZPair τ y - liftWPair τ y| =
        ∑ τ ∈ S_time,
          (|(lift z τ).1 y - (lift w τ).1 y| + |(lift z τ).2 y - (lift w τ).2 y|) := by
      dsimp only [S_pair, liftZPair, liftWPair]
      rw [Finset.sum_disjSum, Finset.sum_add_distrib]
      rfl
    rw [hsum_eq]
    have hdz0 : 0 ≤ 4 * L * δ + ∑ τ ∈ S_time,
        (|(lift z τ).1 y - (lift w τ).1 y| + |(lift z τ).2 y - (lift w τ).2 y|) :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    dsimp only [C_flow]; rw [fbodeFlowLipConst_def]
    exact abs_fbodeFlow_sub_le hII z.2.1 w.2.1 y t .K hdz0 hdz
  have hae_comp_I : ∀ᵐ y : I,
      |((fbodeAggregateMap G hII z.1 t).2 y) - ((fbodeAggregateMap G hII w.1 t).2 y)| ≤
        C_flow * (4 * L * δ + ∑ τ ∈ S_pair, |liftZPair τ y - liftWPair τ y|) := by
    rw [fbodeAggregateMap_eq_of_mem hII z.2.1, fbodeAggregateMap_eq_of_mem hII w.2.1]
    filter_upwards [hae_flow_z.2, hae_flow_w.2, hae_lift_z.1, hae_lift_z.2,
      hae_lift_w.1, hae_lift_w.2, hae_DZ] with y hfz hfw hKz hIz hKw hIw hdz
    rw [hfz, hfw, aggregateFlowSlice_def, aggregateFlowSlice_def,
      hKz, hIz, hKw, hIw, ← fbodeCtrl_def, ← fbodeCtrl_def]
    have hsum_eq : ∑ τ ∈ S_pair, |liftZPair τ y - liftWPair τ y| =
        ∑ τ ∈ S_time,
          (|(lift z τ).1 y - (lift w τ).1 y| + |(lift z τ).2 y - (lift w τ).2 y|) := by
      dsimp only [S_pair, liftZPair, liftWPair]
      rw [Finset.sum_disjSum, Finset.sum_add_distrib]
      rfl
    rw [hsum_eq]
    have hdz0 : 0 ≤ 4 * L * δ + ∑ τ ∈ S_time,
        (|(lift z τ).1 y - (lift w τ).1 y| + |(lift z τ).2 y - (lift w τ).2 y|) :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    dsimp only [C_flow]; rw [fbodeFlowLipConst_def]
    exact abs_fbodeFlow_sub_le hII z.2.1 w.2.1 y t .I hdz0 hdz
  have hsum_norms :
      ∑ τ ∈ S_pair, ‖liftZPair τ - liftWPair τ‖ ≤ 2 * (S_time.card : ℝ) * η := by
    dsimp only [S_pair, liftZPair, liftWPair]
    rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ τ ∈ S_time, ‖(lift z τ).1 - (lift w τ).1‖ ≤ (S_time.card : ℝ) * η := by
      calc ∑ τ ∈ S_time, ‖(lift z τ).1 - (lift w τ).1‖
          ≤ ∑ _ ∈ S_time, η := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            have hpt : ‖(lift z τ).1 - (lift w τ).1‖ ≤ dist (lift z τ) (lift w τ) := by
              rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
              exact le_max_left _ _
            exact hpt.trans
              ((ContinuousMap.dist_apply_le_dist τ).trans hdist_lift.le)
        _ = (S_time.card : ℝ) * η := by simp
    have h2 : ∑ τ ∈ S_time, ‖(lift z τ).2 - (lift w τ).2‖ ≤ (S_time.card : ℝ) * η := by
      calc ∑ τ ∈ S_time, ‖(lift z τ).2 - (lift w τ).2‖
          ≤ ∑ _ ∈ S_time, η := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            have hpt : ‖(lift z τ).2 - (lift w τ).2‖ ≤ dist (lift z τ) (lift w τ) := by
              rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
              exact le_max_right _ _
            exact hpt.trans
              ((ContinuousMap.dist_apply_le_dist τ).trans hdist_lift.le)
        _ = (S_time.card : ℝ) * η := by simp
    linarith
  have h_eps_bound : C_flow * (4 * L * δ + 2 * (S_time.card : ℝ) * η) < ε :=
    eps_net_bound hCflow_pos hL0 (Nat.cast_nonneg _) hε
  have hmem_Sout : fbodeAggregateMap G hII w.1 t ∈ (S_out : Set _) :=
    Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (fun q : K ↦ fbodeAggregateMap G hII q.1 t) hw_mem)
  refine mem_iUnion₂.mpr ⟨fbodeAggregateMap G hII w.1 t, hmem_Sout, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have h4Ld0 : 0 ≤ 4 * L * δ := mul_nonneg (mul_nonneg (by norm_num) hL0) hδ.le
  have hK_norm :
      ‖(fbodeAggregateMap G hII z.1 t).1 - (fbodeAggregateMap G hII w.1 t).1‖ < ε :=
    lt_of_le_of_lt
      ((norm_lp_sub_le_of_ae_bound_sum S_pair
        (fbodeAggregateMap G hII z.1 t).1 (fbodeAggregateMap G hII w.1 t).1
        (c := 4 * L * δ) h4Ld0 (u := liftZPair) (v := liftWPair)
        (C := C_flow) hCflow_pos.le hae_comp_K).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hsum_norms (4 * L * δ)) hCflow_pos.le))
      h_eps_bound
  have hI_norm :
      ‖(fbodeAggregateMap G hII z.1 t).2 - (fbodeAggregateMap G hII w.1 t).2‖ < ε :=
    lt_of_le_of_lt
      ((norm_lp_sub_le_of_ae_bound_sum S_pair
        (fbodeAggregateMap G hII z.1 t).2 (fbodeAggregateMap G hII w.1 t).2
        (c := 4 * L * δ) h4Ld0 (u := liftZPair) (v := liftWPair)
        (C := C_flow) hCflow_pos.le hae_comp_I).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right hsum_norms (4 * L * δ)) hCflow_pos.le))
      h_eps_bound
  exact max_lt hK_norm hI_norm

/-- Schauder fixed-point existence for `fbodeAggregateMap G hII` under the contraction
condition `3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1`.
-/
theorem exists_fixedPoint_fbodeAggregateMap {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (hcontr : 3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1) :
    ∃ zStar ∈ nonnegAggregateBoxSet G.horizon G.controlBound,
      fbodeAggregateMap G hII zStar = zStar := by
  have hG := hII.1
  have hT := hG.1.le
  have hA := hG.2.1
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  let Qmax := 2 * βBar * G.controlBound ^ 2 + μBar
  let Lu := 4 * Qmax * Umax + Lf
  let Lp_t := 4 * Qmax
  let C₁ := 2 * (LlamI + 4 * βBar * G.controlBound * Lu + G.controlBound * Lp_t)
  let C₂ := 3 * βBar * Umax
  have hLf0 : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  have hβ0 := hII.2.2.2.2.2.1.le
  have hμ0 := hII.2.2.2.2.2.2.1.le
  have hc0 := hII.2.2.2.2.1.le
  have hLlamI0 := hII.2.1
  have hUmax0 : 0 ≤ Umax := add_nonneg (mul_nonneg hT hLf0) hc0
  have hQmax0 : 0 ≤ Qmax := by dsimp only [Qmax]; positivity
  have hLu0 : 0 ≤ Lu := by dsimp only [Lu]; positivity
  have hLp0 : 0 ≤ Lp_t := by dsimp only [Lp_t]; positivity
  have hC₁0 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have h1m : 0 < 1 - C₂ := sub_pos.mpr hcontr
  let L := C₁ / (1 - C₂)
  have hL0 : 0 ≤ L := div_nonneg hC₁0 h1m.le
  have hL_eq : C₁ + C₂ * L = L := by
    dsimp only [L]
    field_simp [h1m.ne']
    ring
  let K := invariantAggregateSet G L
  have hmaps : MapsTo (fbodeAggregateMap G hII) K K := by
    intro z hz
    refine ⟨fbodeAggregateMap_mem_box hII hz.1, fun t₁ t₂ ↦ ?_⟩
    have hb := (fbodeAggregateMap_time_bounds hII hz.1 t₁ t₂).1
    have hz_lip := hz.2 t₁ t₂
    calc aggregateTimeL1Diff (fbodeAggregateMap G hII z) t₁ t₂
        ≤ C₁ * |(t₁ : ℝ) - t₂| + C₂ * aggregateTimeL1Diff z t₁ t₂ := hb
      _ ≤ C₁ * |(t₁ : ℝ) - t₂| + C₂ * (L * |(t₁ : ℝ) - t₂|) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hz_lip hC₂0) _
      _ = (C₁ + C₂ * L) * |(t₁ : ℝ) - t₂| := by ring
      _ = L * |(t₁ : ℝ) - t₂| := by rw [hL_eq]
  have hcompact : IsCompact (closure (fbodeAggregateMap G hII '' K)) := by
    rw [image_eq_range]
    let f : K →
        C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
      fun z ↦ fbodeAggregateMap G hII z.1
    have hf_equi : Equicontinuous fun z : K ↦ ⇑(f z) := by
      intro t₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε ^ 2 / (G.controlBound * L + 1), by positivity, fun t ht z ↦ ?_⟩
      have hb := (fbodeAggregateMap_time_bounds hII z.2.1 t t₀).2
      have hz_lip := z.2.2 t t₀
      have hnorm : ‖fbodeAggregateMap G hII z.1 t - fbodeAggregateMap G hII z.1 t₀‖ ≤
          Real.sqrt (G.controlBound * L * |(t : ℝ) - t₀|) := by
        refine hb.trans (Real.sqrt_le_sqrt ?_)
        calc G.controlBound * (C₁ * |(t : ℝ) - t₀| + C₂ * aggregateTimeL1Diff z.1 t t₀)
            ≤ G.controlBound * (C₁ * |(t : ℝ) - t₀| + C₂ * (L * |(t : ℝ) - t₀|)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add_right (mul_le_mul_of_nonneg_left hz_lip hC₂0) _) hA
          _ = G.controlBound * L * |(t : ℝ) - t₀| := by
              linear_combination (G.controlBound * |(t : ℝ) - t₀|) * hL_eq
      rw [dist_comm, dist_eq_norm]
      change ‖fbodeAggregateMap G hII z.1 t - fbodeAggregateMap G hII z.1 t₀‖ < ε
      have hdist_t : |(t : ℝ) - t₀| < ε ^ 2 / (G.controlBound * L + 1) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using ht
      have hsq_lt : G.controlBound * L * |(t : ℝ) - t₀| < ε ^ 2 := by
        calc G.controlBound * L * |(t : ℝ) - t₀|
            ≤ G.controlBound * L * (ε ^ 2 / (G.controlBound * L + 1)) :=
              mul_le_mul_of_nonneg_left hdist_t.le (mul_nonneg hA hL0)
          _ < ε ^ 2 := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
              nlinarith [sq_pos_of_pos hε]
      exact hnorm.trans_lt ((Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq
        (Real.sqrt_sq hε.le))
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hf_equi fun t ↦ ?_
    have htb : TotallyBounded (Set.range fun z : K ↦ fbodeAggregateMap G hII z.1 t) :=
      totallyBounded_fbodeAggregateMap_slice hII hL0 t
    exact ⟨closure (Set.range fun z : K ↦ fbodeAggregateMap G hII z.1 t),
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩,
      fun z ↦ subset_closure (mem_range_self z)⟩
  obtain ⟨zStar, hzStar_mem, hzStar_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_invariantAggregateSet G L) (convex_invariantAggregateSet G L)
    ⟨0, zero_mem_invariantAggregateSet G hA hL0⟩
    ((continuousOn_fbodeAggregateMap_box hII).mono inter_subset_left) hmaps hcompact
  exact ⟨zStar, hzStar_mem.1, hzStar_fix⟩

/-! ## Existence of Continuum FBODE Solutions and Graphon Nash Equilibria -/

/-- **Theorem III.3** (`\label{existencetheorem}`): under `HasStandingBoundsII G` and the
contraction inequality
`3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1`,
there exists a solution `(u, p, zK, zI)` to the coupled continuum forward-backward ODE system
`IsClampedFBODESolution G u p zK zI`. -/
theorem exists_clampedFBODESolution_of_contraction {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (hcontr : 3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1) :
    ∃ (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ),
      IsClampedFBODESolution G u p zK zI := by
  have hG := hII.1
  have hT := hG.1.le
  obtain ⟨zStar, hzStar_box, hzStar_fix⟩ := exists_fixedPoint_fbodeAggregateMap hII hcontr
  let zK : I → ℝ → ℝ := evalGraphonAggK G.graphon hT zStar
  let zI : I → ℝ → ℝ := evalGraphonAggI G.graphon hT zStar
  let u : I → ℝ → SKIRState → ℝ := fbodeHjb G hG zStar
  let p : I → ℝ → SKIRState → ℝ := fbodeState G hG zStar
  refine ⟨u, p, zK, zI, ?_⟩
  rw [isClampedFBODESolution_def, isFBODESolutionWithRate_def]
  have hu_spec : ∀ x, IsAgentHjbTrajectory G x (zK x) (zI x) (u x) := fun x ↦
    hjbAgentTrajectory_spec hII x
      (continuous_evalGraphonAggK G.graphon hT zStar x).continuousOn
      (continuous_evalGraphonAggI G.graphon hT zStar x).continuousOn
      (fun t _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hzStar_box x t)
      (fun t _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hzStar_box x t)
  have hp_spec : ∀ x, IsAgentStateTrajectory G x (zK x) (zI x)
      (clampedFeedbackProfile G u zK zI x) (p x) ∧
      ∀ t ∈ Icc 0 G.horizon, IsStateDist (p x t) := fun x ↦
    fbodeState_spec hII hzStar_box x
  have hagg_K : ∀ x, ∀ t ∈ Icc 0 G.horizon,
      zK x t = graphonAggregateK G.graphon (clampedFeedbackProfile G u zK zI) p t x := by
    intro x t ht
    let s : Icc (0 : ℝ) G.horizon := ⟨t, ht⟩
    have hproj : projIcc hT t = s := projIcc_coe hT ht
    have hfix_s : ((fbodeAggregateMap G hII zStar s).1 : I → ℝ) = ((zStar s).1 : I → ℝ) := by
      rw [hzStar_fix]
    have hae_flow := ae_coeFn_flowAggregateMap G hG
      (fun y e ↦ fbodeHjb_cont hII hzStar_box y e)
      (fun y e ↦ (fbodeState_spec hII hzStar_box y).1.1 e)
      (fun _ hs e ↦ measurable_hjbAgentTrajectory_of_box hII hzStar_box hs e)
      (fun _ hs e ↦ measurable_agentStateTrajectory_of_box hII hzStar_box hs e)
      (fun y r hr ↦ (fbodeState_spec hII hzStar_box y).2 r hr)
      (graphonLiftCurve G.graphon zStar) s
    have hae_lift := ae_coeFn_graphonLiftCurve G.graphon hT zStar s
    have hae : (fun y : I ↦ G.graphon x y * ((zStar s).1 y)) =ᵐ[volume]
        fun y : I ↦ G.graphon x y * (clampedFeedbackProfile G u zK zI y t .K) * p y t .K := by
      rw [← fbodeAggregateMap_eq_of_mem hII hzStar_box] at hae_flow
      filter_upwards [hae_flow.1, hae_lift.1, hae_lift.2] with y hy hK hI
      have hy' : ((fbodeAggregateMap G hII zStar s).1 : I → ℝ) y = _ := hy
      rw [hfix_s] at hy'
      change G.graphon x y * ((zStar s).1 y) =
        G.graphon x y * (clampedFeedbackProfile G u zK zI y t .K) * p y t .K
      rw [hy', aggregateFlowSlice_def, hK, hI, clampedFeedbackProfile_def]
      dsimp only [zK, zI, u, p]
      rw [evalGraphonAggK_def, evalGraphonAggI_def, hproj]
      dsimp only [s]
      ring
    dsimp only [zK]
    rw [evalGraphonAggK_def, hproj, graphonAggregateK_def]
    exact integral_congr_ae hae
  have hagg_I : ∀ x, ∀ t ∈ Icc 0 G.horizon,
      zI x t = graphonAggregateI G.graphon (clampedFeedbackProfile G u zK zI) p t x := by
    intro x t ht
    let s : Icc (0 : ℝ) G.horizon := ⟨t, ht⟩
    have hproj : projIcc hT t = s := projIcc_coe hT ht
    have hfix_s : ((fbodeAggregateMap G hII zStar s).2 : I → ℝ) = ((zStar s).2 : I → ℝ) := by
      rw [hzStar_fix]
    have hae_flow := ae_coeFn_flowAggregateMap G hG
      (fun y e ↦ fbodeHjb_cont hII hzStar_box y e)
      (fun y e ↦ (fbodeState_spec hII hzStar_box y).1.1 e)
      (fun _ hs e ↦ measurable_hjbAgentTrajectory_of_box hII hzStar_box hs e)
      (fun _ hs e ↦ measurable_agentStateTrajectory_of_box hII hzStar_box hs e)
      (fun y r hr ↦ (fbodeState_spec hII hzStar_box y).2 r hr)
      (graphonLiftCurve G.graphon zStar) s
    have hae_lift := ae_coeFn_graphonLiftCurve G.graphon hT zStar s
    have hae : (fun y : I ↦ G.graphon x y * ((zStar s).2 y)) =ᵐ[volume]
        fun y : I ↦ G.graphon x y * (clampedFeedbackProfile G u zK zI y t .I) * p y t .I := by
      rw [← fbodeAggregateMap_eq_of_mem hII hzStar_box] at hae_flow
      filter_upwards [hae_flow.2, hae_lift.1, hae_lift.2] with y hy hK hI
      have hy' : ((fbodeAggregateMap G hII zStar s).2 : I → ℝ) y = _ := hy
      rw [hfix_s] at hy'
      change G.graphon x y * ((zStar s).2 y) =
        G.graphon x y * (clampedFeedbackProfile G u zK zI y t .I) * p y t .I
      rw [hy', aggregateFlowSlice_def, hK, hI, clampedFeedbackProfile_def]
      dsimp only [zK, zI, u, p]
      rw [evalGraphonAggK_def, evalGraphonAggI_def, hproj]
      dsimp only [s]
      ring
    dsimp only [zI]
    rw [evalGraphonAggI_def, hproj, graphonAggregateI_def]
    exact integral_congr_ae hae
  exact ⟨fun x e ↦ (hu_spec x).1 e,
    fun x e ↦ (hp_spec x).1.1 e,
    fun x ↦ ⟨(continuous_evalGraphonAggK G.graphon hT zStar x).continuousOn,
      (continuous_evalGraphonAggI G.graphon hT zStar x).continuousOn⟩,
    fun t ht e ↦ ⟨measurable_hjbAgentTrajectory_of_box hII hzStar_box ht e,
      measurable_agentStateTrajectory_of_box hII hzStar_box ht e⟩,
    fun t _ ↦ ⟨measurable_evalGraphonAggK G.graphon hT zStar t,
      measurable_evalGraphonAggI G.graphon hT zStar t⟩,
    fun x t ht ↦ (hp_spec x).2 t ht,
    fun x ↦ (hp_spec x).1,
    fun x e ↦ (hu_spec x).2.1 e,
    fun x t ht e ↦ (hu_spec x).2.2 t ht e,
    hagg_I,
    hagg_K⟩

/-- Specialization of Theorem III.3 (`\label{existencetheorem}`) when the terminal penalty vanishes
identically (`∀ x, G.terminalPenalty x = 0`, as in Section IV's numerical experiments), requiring
only `3 * βBar * G.horizon * runningCostBound lamKBar lamIBar G.controlBound < 1`. -/
theorem exists_clampedFBODESolution_of_zero_terminalPenalty {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (hc_zero : ∀ x, G.terminalPenalty x = 0)
    (hcontr : 3 * βBar * G.horizon * runningCostBound lamKBar lamIBar G.controlBound < 1) :
    ∃ (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ),
      IsClampedFBODESolution G u p zK zI := by
  have hβpos : 0 < βBar := hII.2.2.2.2.2.1
  let δ := 1 - 3 * βBar * G.horizon * runningCostBound lamKBar lamIBar G.controlBound
  have hδ : 0 < δ := sub_pos.mpr hcontr
  let cSmall := δ / (6 * βBar)
  have hcSmall_pos : 0 < cSmall := by dsimp only [cSmall]; positivity
  have hII' : HasStandingBoundsII G LlamI lamKBar lamIBar cSmall βBar μBar :=
    ⟨hII.1, hII.2.1, hII.2.2.1, hII.2.2.2.1, hcSmall_pos, hβpos, hII.2.2.2.2.2.2.1,
      hII.2.2.2.2.2.2.2.1, hII.2.2.2.2.2.2.2.2.1,
      fun x ↦ by rw [hc_zero x]; exact hcSmall_pos.le,
      hII.2.2.2.2.2.2.2.2.2.2.1, hII.2.2.2.2.2.2.2.2.2.2.2⟩
  have hcontr' :
      3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cSmall) < 1 := by
    have hmul : 3 * βBar * cSmall = δ / 2 := by
      dsimp only [cSmall]
      field_simp [hβpos.ne']
      ring
    have heq :
        3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cSmall) =
          3 * βBar * G.horizon * runningCostBound lamKBar lamIBar G.controlBound +
            3 * βBar * cSmall := by ring
    rw [heq, hmul]
    dsimp only [δ]
    linarith
  exact exists_clampedFBODESolution_of_contraction hII' hcontr'

/-- Existence of a witnessed continuum graphon game Nash equilibrium `(clampedFeedbackProfile, p,
zK, zI)` under the contraction condition of Theorem III.3 (`\label{existencetheorem}`). -/
theorem exists_graphonNashEquilibriumWith_of_contraction {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (hcontr : 3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1) :
    ∃ (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ),
      IsClampedFBODESolution G u p zK zI ∧
        IsGraphonNashEquilibriumWith G (clampedFeedbackProfile G u zK zI) p zK zI := by
  obtain ⟨u, p, zK, zI, hsol⟩ := exists_clampedFBODESolution_of_contraction hII hcontr
  exact ⟨u, p, zK, zI, hsol, isGraphonNashEquilibriumWith_of_clampedFBODE hII.1 hsol⟩

/-- Existence of a continuum graphon game Nash equilibrium `α` under the contraction condition of
Theorem III.3 (`\label{existencetheorem}`). -/
theorem exists_graphonNashEquilibrium_of_contraction {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (hcontr : 3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1) :
    ∃ α : I → ℝ → SKIRState → ℝ, IsGraphonNashEquilibrium G α := by
  obtain ⟨u, p, zK, zI, _, hnash⟩ :=
    exists_graphonNashEquilibriumWith_of_contraction hII hcontr
  exact ⟨clampedFeedbackProfile G u zK zI, hnash.isGraphonNashEquilibrium⟩

/-- Interior unconstrained FBODE and Nash equilibrium existence: whenever a solution
`(u, p, zK, zI)` of `IsClampedFBODESolution` has unconstrained feedback rates remaining inside
`[0, G.controlBound]` on `[0, G.horizon]`, it also solves `IsUnconstrainedFBODESolution` and
`unconstrainedFeedbackProfile` is a witnessed continuum graphon Nash equilibrium. -/
theorem exists_unconstrainedFBODE_and_nash_of_mem_Icc {G : GraphonRumorGame}
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ} {zK zI : I → ℝ → ℝ}
    (hsol : IsClampedFBODESolution G u p zK zI)
    (hmem : ∀ x, ∀ t ∈ Icc 0 G.horizon, ∀ e,
      unconstrainedFeedbackProfile G u zK zI x t e ∈ Icc 0 G.controlBound) :
    IsUnconstrainedFBODESolution G u p zK zI ∧
      IsGraphonNashEquilibriumWith G (unconstrainedFeedbackProfile G u zK zI) p zK zI := by
  have hunc : IsUnconstrainedFBODESolution G u p zK zI :=
    (isClampedFBODESolution_iff_isUnconstrainedFBODESolution_of_mem_Icc hG.2.1 hmem).mp hsol
  exact ⟨hunc, isGraphonNashEquilibriumWith_of_unconstrainedFBODE hG hunc hmem⟩

/-- Joint non-vacuity witness on the concrete four-age-group non-constant graphon game
`G := (exp1Policy0Game (1 / 20) 2).toGraphonRumorGame`: `G` satisfies `HasStandingBoundsII`, has a
genuinely heterogeneous graphon kernel (`G.graphon 0 0 ≠ G.graphon 0 1`), and admits an exact
solution `(u, p, zK, zI)` of `IsClampedFBODESolution` and `IsGraphonNashEquilibriumWith`. -/
theorem exp1Policy0Game_exists_fbode_and_nash :
    let G := (exp1Policy0Game (1 / 20) 2).toGraphonRumorGame
    G.graphon 0 0 ≠ G.graphon 0 1 ∧
      ∃ (u p : I → ℝ → SKIRState → ℝ) (zK zI : I → ℝ → ℝ),
        IsClampedFBODESolution G u p zK zI ∧
          IsGraphonNashEquilibriumWith G (clampedFeedbackProfile G u zK zI) p zK zI := by
  let G := (exp1Policy0Game (1 / 20) 2).toGraphonRumorGame
  have hII := exp1Policy0Game_hasStandingBoundsII (horizon := 1 / 20) (controlBound := 2)
    (by norm_num) (by norm_num)
  have hcontr : 3 * (3 / 4 : ℝ) * G.horizon *
      runningCostBound 1 (1 / 4) G.controlBound < 1 := by
    dsimp only [G]
    rw [BlockGraphonGame.toGraphonRumorGame_horizon,
      BlockGraphonGame.toGraphonRumorGame_controlBound,
      exp1Policy0Game_horizon, exp1Policy0Game_controlBound, runningCostBound_def]
    norm_num
  obtain ⟨u, p, zK, zI, hsol⟩ := exists_clampedFBODESolution_of_zero_terminalPenalty hII
    (fun _ ↦ rfl) hcontr
  exact ⟨exp1Policy0Game_toGraphon_nonconst (1 / 20) 2,
    u, p, zK, zI, hsol, isGraphonNashEquilibriumWith_of_clampedFBODE hII.1 hsol⟩

end Papers.arxiv_2503_09107
