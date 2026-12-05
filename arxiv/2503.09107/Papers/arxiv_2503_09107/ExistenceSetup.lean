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

public import Papers.arxiv_2503_09107.AgentMeasurability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Continuum FBODE Aggregate Evaluation, Carathéodory Measurability, and Fixed-Point Operator

This module defines the pointwise graphon aggregate evaluations `evalGraphonAggK` and
`evalGraphonAggI`, proves Carathéodory measurability of the agent-indexed backward HJB and forward
KFP solution operators on the aggregate box `nonnegAggregateBoxSet`, and constructs the coupled
continuum FBODE aggregate fixed-point map `fbodeAggregateMap` for `arXiv:2503.09107` under standard
Lean axioms.

## Main declarations

- `clampHorizon`, `projIcc`, `evalGraphonAggK`, `evalGraphonAggI`: pointwise graphon integral
  evaluation of an aggregate curve `z ∈ C(Icc 0 T, Lp ℝ 2 volume × Lp ℝ 2 volume)`.
- `measurable_hjbAgentTrajectory_of_box`, `measurable_agentStateTrajectory_of_box`: agent-index
  measurability of `u^z` and `p^z` via Carathéodory approximation on `C(Icc 0 T, ℝ × ℝ)`.
- `fbodeHjb`, `fbodeCtrl`, `fbodeState`, `fbodeAggregateMap`: the coupled continuum FBODE
  aggregate operator `Ψ : z ↦ Φ^{(u^z, p^z)}(z)`.
- `aggregateTimeL1Diff`, `continuous_aggregateTimeL1Diff`: temporal `L¹` increment seminorm on
  aggregate curves.

## Source correspondence

Supports the Schauder fixed-point setup of Theorem `\label{existencetheorem}` in Section
`\label{sec:theory}` and Appendix `\label{app:exproofdetail}` of `arXiv:2503.09107`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## Pointwise Graphon Aggregate Evaluation and Carathéodory Measurability -/

/-- Clamping of `t : ℝ` onto the horizon interval `[0, T]`. -/
def clampHorizon (T t : ℝ) : ℝ := max 0 (min T t)

/-- Defining equality for `clampHorizon`. -/
theorem clampHorizon_def (T t : ℝ) : clampHorizon T t = max 0 (min T t) := rfl

private lemma clampHorizon_eq_self {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    clampHorizon T t = t := by
  rw [clampHorizon_def, min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_min_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
  · simp [min_eq_left hca, min_eq_left hcb]
  · rw [min_eq_left hca, min_eq_right hbc, abs_of_nonneg (sub_nonneg.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr (hbc.trans hca))]
    linarith
  · rw [min_eq_right hac, min_eq_left hcb, abs_of_nonpos (sub_nonpos.mpr hac),
      abs_of_nonpos (sub_nonpos.mpr (hac.trans hcb))]
    linarith
  · simp [min_eq_right hac, min_eq_right hbc]

private lemma abs_max_sub_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
  · rw [max_eq_right hca, max_eq_right hcb]
  · rw [max_eq_right hca, max_eq_left hbc, abs_of_nonneg (sub_nonneg.mpr hca),
      abs_of_nonneg (sub_nonneg.mpr (hbc.trans hca))]
    linarith
  · rw [max_eq_left hac, max_eq_right hcb, abs_of_nonpos (sub_nonpos.mpr hcb),
      abs_of_nonpos (sub_nonpos.mpr (hac.trans hcb))]
    linarith
  · simp [max_eq_left hac, max_eq_left hbc]

private lemma abs_clampBox_sub_le (Abar a b : ℝ) :
    |max 0 (min Abar a) - max 0 (min Abar b)| ≤ |a - b| :=
  (abs_max_sub_le 0 _ _).trans (abs_min_sub_le Abar a b)

private lemma abs_fst_sub_le_dist (p₁ p₂ : ℝ × ℝ) : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
  rw [← Real.dist_eq, Prod.dist_eq]
  exact le_max_left _ _

private lemma abs_snd_sub_le_dist (p₁ p₂ : ℝ × ℝ) : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
  rw [← Real.dist_eq, Prod.dist_eq]
  exact le_max_right _ _

private lemma norm_fst_sub_le_dist {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (p₁ p₂ : E × F) : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by
  rw [← dist_eq_norm, Prod.dist_eq]
  exact le_max_left _ _

private lemma norm_snd_sub_le_dist {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (p₁ p₂ : E × F) : ‖p₁.2 - p₂.2‖ ≤ dist p₁ p₂ := by
  rw [← dist_eq_norm, Prod.dist_eq]
  exact le_max_right _ _

/-- Projection of `t : ℝ` onto the subtype `Icc (0 : ℝ) T` when `0 ≤ T`. -/
def projIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨clampHorizon T t, ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩

/-- Defining equality for `projIcc`. -/
theorem projIcc_def {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    projIcc hT t = ⟨clampHorizon T t, ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩ := rfl

/-- On `[0, T]`, `projIcc hT t` coincides with the subtype element `⟨t, ht⟩`. -/
theorem projIcc_coe {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    projIcc hT t = ⟨t, ht⟩ := by
  ext; exact clampHorizon_eq_self ht

private lemma continuous_projIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (projIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

/-- Pointwise graphon integral evaluation `x ↦ ∫ y : I, W x y * (z (projIcc hT t)).1 y` for the
`K`-compartment aggregate curve. -/
def evalGraphonAggK (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) : ℝ :=
  ∫ y : I, W x y * ((z (projIcc hT t)).1 y)

/-- Defining equality for `evalGraphonAggK`. -/
theorem evalGraphonAggK_def (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) :
    evalGraphonAggK W hT z x t = ∫ y : I, W x y * ((z (projIcc hT t)).1 y) := rfl

/-- Pointwise graphon integral evaluation `x ↦ ∫ y : I, W x y * (z (projIcc hT t)).2 y` for the
`I`-compartment aggregate curve. -/
def evalGraphonAggI (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) : ℝ :=
  ∫ y : I, W x y * ((z (projIcc hT t)).2 y)

/-- Defining equality for `evalGraphonAggI`. -/
theorem evalGraphonAggI_def (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) :
    evalGraphonAggI W hT z x t = ∫ y : I, W x y * ((z (projIcc hT t)).2 y) := rfl

private lemma integrable_graphon_mul_lp
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (g : Lp ℝ 2 (volume : Measure I)) (x : I) :
    Integrable (fun y : I ↦ W x y * g y) (volume : Measure I) := by
  have hint_g : Integrable (fun y : I ↦ |g y|) volume :=
    ((Lp.memLp g).integrable one_le_two).abs
  refine Integrable.mono' hint_g
    ((W.measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)) ?_
  filter_upwards with y
  change ‖W x y * g y‖ ≤ |g y|
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg x y)]
  exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)

/-- Pointwise `[0, Abar]` membership of `evalGraphonAggK` when `z ∈ nonnegAggregateBoxSet`. -/
theorem evalGraphonAggK_mem_Icc
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T Abar : ℝ}
    (hT : 0 ≤ T)
    {z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet T Abar) (x : I) (t : ℝ) :
    evalGraphonAggK W hT z x t ∈ Icc (0 : ℝ) Abar := by
  have hf := (hz (projIcc hT t)).1
  have hint := integrable_graphon_mul_lp W (z (projIcc hT t)).1 x
  refine ⟨integral_nonneg_of_ae (hf.mono fun y hy ↦ mul_nonneg (W.nonneg x y) hy.1), ?_⟩
  have hle : (fun y : I ↦ W x y * (z (projIcc hT t)).1 y) ≤ᵐ[volume] fun _ ↦ Abar :=
    hf.mono fun y hy ↦ (mul_le_of_le_one_left hy.1 (W.le_one x y)).trans hy.2
  calc ∫ y : I, W x y * (z (projIcc hT t)).1 y
      ≤ ∫ _ : I, Abar := integral_mono_ae hint (integrable_const Abar) hle
    _ = Abar := by simp

/-- Pointwise `[0, Abar]` membership of `evalGraphonAggI` when `z ∈ nonnegAggregateBoxSet`. -/
theorem evalGraphonAggI_mem_Icc
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T Abar : ℝ}
    (hT : 0 ≤ T)
    {z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet T Abar) (x : I) (t : ℝ) :
    evalGraphonAggI W hT z x t ∈ Icc (0 : ℝ) Abar := by
  have hf := (hz (projIcc hT t)).2
  have hint := integrable_graphon_mul_lp W (z (projIcc hT t)).2 x
  refine ⟨integral_nonneg_of_ae (hf.mono fun y hy ↦ mul_nonneg (W.nonneg x y) hy.1), ?_⟩
  have hle : (fun y : I ↦ W x y * (z (projIcc hT t)).2 y) ≤ᵐ[volume] fun _ ↦ Abar :=
    hf.mono fun y hy ↦ (mul_le_of_le_one_left hy.1 (W.le_one x y)).trans hy.2
  calc ∫ y : I, W x y * (z (projIcc hT t)).2 y
      ≤ ∫ _ : I, Abar := integral_mono_ae hint (integrable_const Abar) hle
    _ = Abar := by simp

private lemma abs_integral_graphon_sub_le
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (g₁ g₂ : Lp ℝ 2 (volume : Measure I)) (x : I) :
    |(∫ y : I, W x y * g₁ y) - (∫ y : I, W x y * g₂ y)| ≤ ∫ y : I, |g₁ y - g₂ y| := by
  have h1 := integrable_graphon_mul_lp W g₁ x
  have h2 := integrable_graphon_mul_lp W g₂ x
  have hdiff : Integrable (fun y : I ↦ |g₁ y - g₂ y|) volume :=
    (((Lp.memLp g₁).integrable one_le_two).sub ((Lp.memLp g₂).integrable one_le_two)).abs
  rw [← integral_sub h1 h2]
  calc |∫ y : I, (W x y * g₁ y - W x y * g₂ y)|
      ≤ ∫ y : I, |W x y * g₁ y - W x y * g₂ y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : I, |g₁ y - g₂ y| := by
        refine integral_mono (h1.sub h2).abs hdiff fun y ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg x y)]
        exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)

private lemma integral_abs_lp_sub_le_norm (g₁ g₂ : Lp ℝ 2 (volume : Measure I)) :
    ∫ y : I, |g₁ y - g₂ y| ≤ ‖g₁ - g₂‖ := by
  have hcongr : ∫ y : I, |g₁ y - g₂ y| = ∫ y : I, |(g₁ - g₂) y| := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g₁ g₂] with y hy
    rw [hy, Pi.sub_apply]
  rw [hcongr]
  have he1 : eLpNorm ((g₁ - g₂ : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 1 volume =
      ENNReal.ofReal (∫ y : I, |(g₁ - g₂) y|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g₁ - g₂)),
      ofReal_integral_eq_lintegral_ofReal
        (((Lp.memLp (g₁ - g₂)).integrable one_le_two).abs) (.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal_abs]
  have he12 : eLpNorm ((g₁ - g₂ : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 1 volume ≤
      eLpNorm ((g₁ - g₂ : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 2 volume :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  rw [he1] at he12
  have hfin : eLpNorm ((g₁ - g₂ : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 2 volume ≠ ∞ :=
    Lp.eLpNorm_ne_top _
  have htr := ENNReal.toReal_mono hfin he12
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ← Lp.norm_def] at htr
  exact htr

private lemma norm_graphonKernelCLM_le_integral_abs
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
    have hint := integrable_graphon_mul_lp W f x
    have hint_abs : Integrable (fun y : I ↦ |f y|) volume :=
      ((Lp.memLp f).integrable one_le_two).abs
    calc |∫ y : I, W x y * f y|
        ≤ ∫ y : I, |W x y * f y| := abs_integral_le_integral_abs
      _ ≤ ∫ y : I, |f y| := by
          refine integral_mono hint.abs hint_abs fun y ↦ ?_
          rw [abs_mul, abs_of_nonneg (W.nonneg x y)]
          exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)
  exact (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae).trans_eq (by simp [R])

private lemma norm_toLp_le_of_bound {g : I → ℝ} (hg : MemLp g 2 (volume : Measure I))
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ y : I, |g y| ≤ R) :
    ‖hg.toLp g‖ ≤ R := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hR ?_
  rw [eLpNorm_congr_ae (MemLp.coeFn_toLp hg)]
  exact (eLpNorm_le_of_ae_bound hg.aestronglyMeasurable
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hb y)).trans_eq (by simp)

/-- Time continuity of `evalGraphonAggK W hT z x` on `ℝ`. -/
theorem continuous_evalGraphonAggK
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) :
    Continuous (evalGraphonAggK W hT z x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have hcont : Continuous (fun s : ℝ ↦ (z (projIcc hT s)).1) :=
    continuous_fst.comp (z.continuous.comp (continuous_projIcc hT))
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuous_iff.mp hcont t ε hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  exact ((abs_integral_graphon_sub_le W _ _ x).trans (integral_abs_lp_sub_le_norm _ _)).trans_lt
    (by simpa [dist_eq_norm] using hdist s hs)

/-- Time continuity of `evalGraphonAggI W hT z x` on `ℝ`. -/
theorem continuous_evalGraphonAggI
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) :
    Continuous (evalGraphonAggI W hT z x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  have hcont : Continuous (fun s : ℝ ↦ (z (projIcc hT s)).2) :=
    continuous_snd.comp (z.continuous.comp (continuous_projIcc hT))
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuous_iff.mp hcont t ε hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  exact ((abs_integral_graphon_sub_le W _ _ x).trans (integral_abs_lp_sub_le_norm _ _)).trans_lt
    (by simpa [dist_eq_norm] using hdist s hs)

/-- Agent-index measurability of `evalGraphonAggK W hT z · t` on `I`. -/
theorem measurable_evalGraphonAggK
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : ℝ) :
    Measurable (fun x : I ↦ evalGraphonAggK W hT z x t) := by
  have hm : StronglyMeasurable (uncurry fun x y : I ↦ W x y * ((z (projIcc hT t)).1 y)) :=
    W.measurable.stronglyMeasurable.mul
      ((Lp.stronglyMeasurable (z (projIcc hT t)).1).comp_snd)
  exact hm.integral_prod_right'.measurable

/-- Agent-index measurability of `evalGraphonAggI W hT z · t` on `I`. -/
theorem measurable_evalGraphonAggI
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : ℝ) :
    Measurable (fun x : I ↦ evalGraphonAggI W hT z x t) := by
  have hm : StronglyMeasurable (uncurry fun x y : I ↦ W x y * ((z (projIcc hT t)).2 y)) :=
    W.measurable.stronglyMeasurable.mul
      ((Lp.stronglyMeasurable (z (projIcc hT t)).2).comp_snd)
  exact hm.integral_prod_right'.measurable

/-- Carathéodory measurability of `x ↦ F x (w x)` on `I` when `F : I → C(Icc 0 T, ℝ × ℝ) → ℝ` is
measurable in `x` for each `w` and continuous in `w` for each `x`, and `w : I → C(Icc 0 T, ℝ × ℝ)`
has measurable coordinate evaluations. -/
private lemma measurable_caratheodory_comp {T : ℝ} (hT : 0 ≤ T)
    {F : I → C(Icc (0 : ℝ) T, ℝ × ℝ) → ℝ}
    (hF_meas : ∀ w, Measurable (fun x : I ↦ F x w))
    (hF_cont : ∀ x : I, Continuous (F x))
    (w : I → C(Icc (0 : ℝ) T, ℝ × ℝ))
    (hw1 : ∀ t : Icc (0 : ℝ) T, Measurable (fun x : I ↦ (w x t).1))
    (hw2 : ∀ t : Icc (0 : ℝ) T, Measurable (fun x : I ↦ (w x t).2)) :
    Measurable (fun x : I ↦ F x (w x)) := by
  classical
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  have : Nonempty C(Icc (0 : ℝ) T, ℝ × ℝ) := ⟨ContinuousMap.const _ (0, 0)⟩
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq C(Icc (0 : ℝ) T, ℝ × ℝ)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  have : Countable D := hD_count.to_subtype
  have : Nonempty D := hD_dense.nonempty.to_subtype
  have hdist_eq : ∀ (x : I) (n : ℕ),
      dist (w x) (c n) = ⨆ t : D, dist (w x t.1) (c n t.1) := by
    intro x n
    have hbdd : BddAbove (range fun t : D ↦ dist (w x t.1) (c n t.1)) :=
      ⟨dist (w x) (c n), by
        rintro _ ⟨t, rfl⟩
        exact ContinuousMap.dist_apply_le_dist t.1⟩
    have hsup_nn : 0 ≤ ⨆ t : D, dist (w x t.1) (c n t.1) :=
      le_ciSup_of_le hbdd (Classical.arbitrary D) dist_nonneg
    refine le_antisymm ?_ (ciSup_le fun t ↦ ContinuousMap.dist_apply_le_dist t.1)
    rw [ContinuousMap.dist_le hsup_nn]
    intro t
    have hcl : IsClosed {s : Icc (0 : ℝ) T |
        dist (w x s) (c n s) ≤ ⨆ r : D, dist (w x r.1) (c n r.1)} :=
      isClosed_le ((w x).continuous.dist (c n).continuous) continuous_const
    have hsub : D ⊆ {s : Icc (0 : ℝ) T |
        dist (w x s) (c n s) ≤ ⨆ r : D, dist (w x r.1) (c n r.1)} := fun s hs ↦
      le_ciSup hbdd ⟨s, hs⟩
    have huniv : (univ : Set (Icc (0 : ℝ) T)) ⊆ {s : Icc (0 : ℝ) T |
        dist (w x s) (c n s) ≤ ⨆ r : D, dist (w x r.1) (c n r.1)} := by
      rw [← hD_dense.closure_eq]
      exact closure_minimal hsub hcl
    exact huniv (mem_univ t)
  have hdist_meas : ∀ n : ℕ, Measurable (fun x : I ↦ dist (w x) (c n)) := by
    intro n
    simp_rw [hdist_eq _ n]
    refine Measurable.iSup fun t ↦ ?_
    have hw_t : Measurable (fun x : I ↦ w x t.1) := (hw1 t.1).prodMk (hw2 t.1)
    exact (continuous_id.dist continuous_const).measurable.comp hw_t
  have hex : ∀ (k : ℕ) (x : I), ∃ n : ℕ, dist (w x) (c n) < 1 / ((k : ℝ) + 1) := fun k x ↦
    Metric.denseRange_iff.mp hc_dense (w x) (1 / ((k : ℝ) + 1)) (by positivity)
  let idx : ℕ → I → ℕ := fun k x ↦ Nat.find (hex k x)
  have hidx_meas : ∀ k : ℕ, Measurable (idx k) := by
    intro k
    refine measurable_to_countable' fun m ↦ ?_
    have heq : idx k ⁻¹' {m} =
        {x : I | dist (w x) (c m) < 1 / ((k : ℝ) + 1)} ∩
          ⋂ j ∈ Finset.range m, {x : I | ¬ dist (w x) (c j) < 1 / ((k : ℝ) + 1)} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, idx, Nat.find_eq_iff, mem_inter_iff,
        mem_ofPred_eq, mem_iInter, Finset.mem_range]
    rw [heq]
    refine (measurableSet_lt (hdist_meas m) measurable_const).inter ?_
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (measurableSet_lt (hdist_meas j) measurable_const).compl
  let approx : ℕ → I → ℝ := fun k x ↦ F x (c (idx k x))
  have happrox_meas : ∀ k : ℕ, Measurable (approx k) := by
    intro k S hS
    have heq : approx k ⁻¹' S = ⋃ n : ℕ, (idx k ⁻¹' {n} ∩ (fun x : I ↦ F x (c n)) ⁻¹' S) := by
      ext x
      simp only [mem_preimage, approx, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨idx k x, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      ((hidx_meas k) (measurableSet_singleton n)).inter ((hF_meas (c n)) hS)
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hc_tend : Tendsto (fun k : ℕ ↦ c (idx k x)) atTop (𝓝 (w x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (Nat.find_spec (hex k x)).le
  exact ((hF_cont x).tendsto (w x)).comp hc_tend

private lemma hjbAgentTrajectory_congr_on_Icc {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK₁ zI₁ zK₂ zI₂ : ℝ → ℝ}
    (hzK₁_cont : ContinuousOn zK₁ (Icc 0 G.horizon))
    (hzI₁_cont : ContinuousOn zI₁ (Icc 0 G.horizon))
    (hzK₁_mem : ∀ t ∈ Icc 0 G.horizon, zK₁ t ∈ Icc 0 G.controlBound)
    (hzI₁_mem : ∀ t ∈ Icc 0 G.horizon, zI₁ t ∈ Icc 0 G.controlBound)
    (hzK₂_cont : ContinuousOn zK₂ (Icc 0 G.horizon))
    (hzI₂_cont : ContinuousOn zI₂ (Icc 0 G.horizon))
    (hzK₂_mem : ∀ t ∈ Icc 0 G.horizon, zK₂ t ∈ Icc 0 G.controlBound)
    (hzI₂_mem : ∀ t ∈ Icc 0 G.horizon, zI₂ t ∈ Icc 0 G.controlBound)
    (heqK : ∀ s ∈ Icc 0 G.horizon, zK₁ s = zK₂ s)
    (heqI : ∀ s ∈ Icc 0 G.horizon, zI₁ s = zI₂ s)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (e : SKIRState) :
    hjbAgentTrajectory G x zK₁ zI₁ t e = hjbAgentTrajectory G x zK₂ zI₂ t e := by
  have hnorm := norm_hjbAgentTrajectory_sub_le hII x hzK₁_cont hzI₁_cont hzK₁_mem hzI₁_mem
    hzK₂_cont hzI₂_cont hzK₂_mem hzI₂_mem (DZ := 0) le_rfl
    (fun s hs ↦ by simp [heqK s hs, heqI s hs]) ht
  rw [mul_zero] at hnorm
  have h0 : (WithLp.toLp 2 (hjbAgentTrajectory G x zK₁ zI₁ t) : EuclideanSpace ℝ SKIRState) =
      WithLp.toLp 2 (hjbAgentTrajectory G x zK₂ zI₂ t) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  exact congrFun (congrArg WithLp.ofLp h0) e

private lemma agentStateTrajectory_clamped_congr_on_Icc {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (x : I) {zK₁ zI₁ zK₂ zI₂ : ℝ → ℝ}
    (hzK₁_cont : ContinuousOn zK₁ (Icc 0 G.horizon))
    (hzI₁_cont : ContinuousOn zI₁ (Icc 0 G.horizon))
    (hzK₁_mem : ∀ t ∈ Icc 0 G.horizon, zK₁ t ∈ Icc 0 G.controlBound)
    (hzI₁_mem : ∀ t ∈ Icc 0 G.horizon, zI₁ t ∈ Icc 0 G.controlBound)
    (hzK₂_cont : ContinuousOn zK₂ (Icc 0 G.horizon))
    (hzI₂_cont : ContinuousOn zI₂ (Icc 0 G.horizon))
    (hzK₂_mem : ∀ t ∈ Icc 0 G.horizon, zK₂ t ∈ Icc 0 G.controlBound)
    (hzI₂_mem : ∀ t ∈ Icc 0 G.horizon, zI₂ t ∈ Icc 0 G.controlBound)
    (heqK : ∀ s ∈ Icc 0 G.horizon, zK₁ s = zK₂ s)
    (heqI : ∀ s ∈ Icc 0 G.horizon, zI₁ s = zI₂ s)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (e : SKIRState) :
    agentStateTrajectory G x zK₁ zI₁
      (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
        (zK₁ s) (zI₁ s) (hjbAgentTrajectory G x zK₁ zI₁ s)) t e =
    agentStateTrajectory G x zK₂ zI₂
      (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
        (zK₂ s) (zI₂ s) (hjbAgentTrajectory G x zK₂ zI₂ s)) t e := by
  have hspec₁ := hjbAgentTrajectory_spec hII x hzK₁_cont hzI₁_cont hzK₁_mem hzI₁_mem
  have hspec₂ := hjbAgentTrajectory_spec hII x hzK₂_cont hzI₂_cont hzK₂_mem hzI₂_mem
  have hLf0 : 0 ≤ runningCostBound lamKBar lamIBar G.controlBound := by
    rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  let M := G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hII.1.1.le hLf0) hII.2.2.2.2.1.le
  have hnorm := norm_agentStateTrajectory_sub_le hII x hzK₁_cont hzI₁_cont hzK₁_mem hzI₁_mem
    hzK₂_cont hzI₂_cont hzK₂_mem hzI₂_mem hspec₁.1 hspec₂.1 hM0
    (fun s hs e' ↦
      (abs_hjbAgentTrajectory_le hII x hzK₁_cont hzI₁_cont hzK₁_mem hzI₁_mem hs e').trans
      (by
        have h1 : (G.horizon - s) * runningCostBound lamKBar lamIBar G.controlBound ≤
            G.horizon * runningCostBound lamKBar lamIBar G.controlBound :=
          mul_le_mul_of_nonneg_right (by linarith [hs.1]) hLf0
        dsimp only [M]; linarith))
    (DZ := 0) (DU := 0) le_rfl le_rfl
    (fun s hs ↦ by simp [heqK s hs, heqI s hs])
    (fun s hs ↦ by
      have hu_eq : ∀ e', hjbAgentTrajectory G x zK₁ zI₁ s e' =
          hjbAgentTrajectory G x zK₂ zI₂ s e' := fun e' ↦
        hjbAgentTrajectory_congr_on_Icc hII x hzK₁_cont hzI₁_cont hzK₁_mem hzI₁_mem
          hzK₂_cont hzI₂_cont hzK₂_mem hzI₂_mem heqK heqI hs e'
      simp [hu_eq])
    ht
  rw [mul_zero, mul_zero, add_zero] at hnorm
  have h0 :
      (WithLp.toLp 2 (agentStateTrajectory G x zK₁ zI₁
          (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
            (zK₁ s) (zI₁ s) (hjbAgentTrajectory G x zK₁ zI₁ s)) t) :
        EuclideanSpace ℝ SKIRState) =
      WithLp.toLp 2 (agentStateTrajectory G x zK₂ zI₂
          (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
            (zK₂ s) (zI₂ s) (hjbAgentTrajectory G x zK₂ zI₂ s)) t) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  exact congrFun (congrArg WithLp.ofLp h0) e

private def truncPath {T : ℝ} (hT : 0 ≤ T) (Abar : ℝ) (w : C(Icc (0 : ℝ) T, ℝ × ℝ)) :
    ℝ → ℝ × ℝ := fun s ↦
  (max 0 (min Abar (w (projIcc hT s)).1), max 0 (min Abar (w (projIcc hT s)).2))

private lemma truncPath_cont {T : ℝ} (hT : 0 ≤ T) (Abar : ℝ) (w : C(Icc (0 : ℝ) T, ℝ × ℝ)) :
    Continuous (truncPath hT Abar w) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_const.max (continuous_const.min
      (continuous_fst.comp (w.continuous.comp (continuous_projIcc hT))))
  · exact continuous_const.max (continuous_const.min
      (continuous_snd.comp (w.continuous.comp (continuous_projIcc hT))))

private lemma truncPath_mem {T : ℝ} (hT : 0 ≤ T) {Abar : ℝ} (hA : 0 ≤ Abar)
    (w : C(Icc (0 : ℝ) T, ℝ × ℝ)) (s : ℝ) :
    (truncPath hT Abar w s).1 ∈ Icc 0 Abar ∧ (truncPath hT Abar w s).2 ∈ Icc 0 Abar :=
  ⟨⟨le_max_left _ _, max_le hA (min_le_left _ _)⟩,
   ⟨le_max_left _ _, max_le hA (min_le_left _ _)⟩⟩

private lemma truncPath_eq_of_mem {T : ℝ} (hT : 0 ≤ T) {Abar : ℝ}
    (w : C(Icc (0 : ℝ) T, ℝ × ℝ)) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hw1 : (w ⟨s, hs⟩).1 ∈ Icc 0 Abar) (hw2 : (w ⟨s, hs⟩).2 ∈ Icc 0 Abar) :
    truncPath hT Abar w s = w ⟨s, hs⟩ := by
  ext
  · dsimp only [truncPath]
    rw [projIcc_coe hT hs, min_eq_right hw1.2, max_eq_right hw1.1]
  · dsimp only [truncPath]
    rw [projIcc_coe hT hs, min_eq_right hw2.2, max_eq_right hw2.1]

private lemma abs_truncPath_sub_le {T : ℝ} (hT : 0 ≤ T) (Abar : ℝ)
    (w₁ w₂ : C(Icc (0 : ℝ) T, ℝ × ℝ)) (s : ℝ) :
    |(truncPath hT Abar w₁ s).1 - (truncPath hT Abar w₂ s).1| +
      |(truncPath hT Abar w₁ s).2 - (truncPath hT Abar w₂ s).2| ≤
      2 * dist w₁ w₂ := by
  have hd1 : |(w₁ (projIcc hT s)).1 - (w₂ (projIcc hT s)).1| ≤ dist w₁ w₂ :=
    (abs_fst_sub_le_dist _ _).trans (ContinuousMap.dist_apply_le_dist (projIcc hT s))
  have hd2 : |(w₁ (projIcc hT s)).2 - (w₂ (projIcc hT s)).2| ≤ dist w₁ w₂ :=
    (abs_snd_sub_le_dist _ _).trans (ContinuousMap.dist_apply_le_dist (projIcc hT s))
  have h1 : |(truncPath hT Abar w₁ s).1 - (truncPath hT Abar w₂ s).1| ≤ dist w₁ w₂ :=
    (abs_clampBox_sub_le Abar _ _).trans hd1
  have h2 : |(truncPath hT Abar w₁ s).2 - (truncPath hT Abar w₂ s).2| ≤ dist w₁ w₂ :=
    (abs_clampBox_sub_le Abar _ _).trans hd2
  linarith

/-- Measurability in `x : I` of `hjbAgentTrajectory` driven by `evalGraphonAggK`/`evalGraphonAggI`
for any `z ∈ nonnegAggregateBoxSet G.horizon G.controlBound`. -/
theorem measurable_hjbAgentTrajectory_of_box {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (e : SKIRState) :
    Measurable (fun x : I ↦
      hjbAgentTrajectory G x (evalGraphonAggK G.graphon hII.1.1.le z x)
        (evalGraphonAggI G.graphon hII.1.1.le z x) t e) := by
  have hT := hII.1.1.le
  have hA := hII.1.2.1
  let F : I → C(Icc (0 : ℝ) G.horizon, ℝ × ℝ) → ℝ := fun x w ↦
    hjbAgentTrajectory G x (fun s ↦ (truncPath hT G.controlBound w s).1)
      (fun s ↦ (truncPath hT G.controlBound w s).2) t e
  let w : I → C(Icc (0 : ℝ) G.horizon, ℝ × ℝ) := fun x ↦
    ⟨fun s ↦ (evalGraphonAggK G.graphon hT z x s.1, evalGraphonAggI G.graphon hT z x s.1),
     ((continuous_evalGraphonAggK G.graphon hT z x).comp continuous_subtype_val).prodMk
       ((continuous_evalGraphonAggI G.graphon hT z x).comp continuous_subtype_val)⟩
  have hF_meas : ∀ w₀, Measurable (fun x : I ↦ F x w₀) := fun w₀ ↦
    measurable_hjbAgentTrajectory hII
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₀)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₀)).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA w₀ s).1)
      (fun s _ ↦ (truncPath_mem hT hA w₀ s).2) ht e
  have hF_cont : ∀ x : I, Continuous (F x) := by
    intro x
    let C := 32 * βBar * G.controlBound *
      (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) *
      Real.exp ((8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1) * G.horizon)
    have hC0 : 0 ≤ C := by
      have hLf0 : 0 ≤ runningCostBound lamKBar lamIBar G.controlBound := by
        rw [runningCostBound_def]
        exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
      have hβ0 := hII.2.2.2.2.2.1.le
      have hc0 := hII.2.2.2.2.1.le
      dsimp only [C]; positivity
    refine LipschitzWith.continuous (K := (2 * C).toNNReal)
      (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_)
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hnorm := norm_hjbAgentTrajectory_sub_le hII x
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA w₁ s).1)
      (fun s _ ↦ (truncPath_mem hT hA w₁ s).2)
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA w₂ s).1)
      (fun s _ ↦ (truncPath_mem hT hA w₂ s).2)
      (DZ := 2 * dist w₁ w₂) (by positivity)
      (fun s _ ↦ abs_truncPath_sub_le hT G.controlBound w₁ w₂ s) ht
    let u₁Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (hjbAgentTrajectory G x
      (fun s ↦ (truncPath hT G.controlBound w₁ s).1)
      (fun s ↦ (truncPath hT G.controlBound w₁ s).2) t)
    let u₂Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (hjbAgentTrajectory G x
      (fun s ↦ (truncPath hT G.controlBound w₂ s).1)
      (fun s ↦ (truncPath hT G.controlBound w₂ s).2) t)
    have hcoord : |F x w₁ - F x w₂| ≤ ‖u₁Lp - u₂Lp‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, u₁Lp, u₂Lp, F] using
        PiLp.norm_apply_le (u₁Lp - u₂Lp) e
    calc |F x w₁ - F x w₂|
      _ ≤ C * (2 * dist w₁ w₂) := hcoord.trans hnorm
      _ = 2 * C * dist w₁ w₂ := by ring
  have hmeas_comp := measurable_caratheodory_comp hT hF_meas hF_cont w
    (fun s ↦ measurable_evalGraphonAggK G.graphon hT z s.1)
    (fun s ↦ measurable_evalGraphonAggI G.graphon hT z s.1)
  have heq : (fun x : I ↦
      hjbAgentTrajectory G x (evalGraphonAggK G.graphon hT z x)
        (evalGraphonAggI G.graphon hT z x) t e) = fun x : I ↦ F x (w x) := by
    ext x
    dsimp only [F]
    refine hjbAgentTrajectory_congr_on_Icc hII x
      (continuous_evalGraphonAggK G.graphon hT z x).continuousOn
      (continuous_evalGraphonAggI G.graphon hT z x).continuousOn
      (fun s _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz x s)
      (fun s _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz x s)
      (continuous_fst.comp (truncPath_cont hT G.controlBound (w x))).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound (w x))).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA (w x) s).1)
      (fun s _ ↦ (truncPath_mem hT hA (w x) s).2)
      (fun s hs ↦ (congrArg Prod.fst (truncPath_eq_of_mem hT (w x) hs
        (evalGraphonAggK_mem_Icc G.graphon hT hz x s)
        (evalGraphonAggI_mem_Icc G.graphon hT hz x s))).symm)
      (fun s hs ↦ (congrArg Prod.snd (truncPath_eq_of_mem hT (w x) hs
        (evalGraphonAggK_mem_Icc G.graphon hT hz x s)
        (evalGraphonAggI_mem_Icc G.graphon hT hz x s))).symm) ht e
  rw [heq]
  exact hmeas_comp

/-- Measurability in `x : I` of `agentStateTrajectory` driven by `evalGraphonAggK` and
`evalGraphonAggI` with the optimal clamped feedback control for `z ∈ nonnegAggregateBoxSet`. -/
theorem measurable_agentStateTrajectory_of_box {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound)
    {t : ℝ} (ht : t ∈ Icc 0 G.horizon) (e : SKIRState) :
    Measurable (fun x : I ↦
      agentStateTrajectory G x (evalGraphonAggK G.graphon hII.1.1.le z x)
        (evalGraphonAggI G.graphon hII.1.1.le z x)
        (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
          (evalGraphonAggK G.graphon hII.1.1.le z x s)
          (evalGraphonAggI G.graphon hII.1.1.le z x s)
          (hjbAgentTrajectory G x (evalGraphonAggK G.graphon hII.1.1.le z x)
            (evalGraphonAggI G.graphon hII.1.1.le z x) s)) t e) := by
  have hT := hII.1.1.le
  have hA := hII.1.2.1
  let F : I → C(Icc (0 : ℝ) G.horizon, ℝ × ℝ) → ℝ := fun x w ↦
    agentStateTrajectory G x (fun s ↦ (truncPath hT G.controlBound w s).1)
      (fun s ↦ (truncPath hT G.controlBound w s).2)
      (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
        (truncPath hT G.controlBound w s).1 (truncPath hT G.controlBound w s).2
        (hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w r).1)
          (fun r ↦ (truncPath hT G.controlBound w r).2) s)) t e
  let w : I → C(Icc (0 : ℝ) G.horizon, ℝ × ℝ) := fun x ↦
    ⟨fun s ↦ (evalGraphonAggK G.graphon hT z x s.1, evalGraphonAggI G.graphon hT z x s.1),
     ((continuous_evalGraphonAggK G.graphon hT z x).comp continuous_subtype_val).prodMk
       ((continuous_evalGraphonAggI G.graphon hT z x).comp continuous_subtype_val)⟩
  have hF_meas : ∀ w₀, Measurable (fun x : I ↦ F x w₀) := fun w₀ ↦
    measurable_agentStateTrajectory hII
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₀)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₀)).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA w₀ s).1)
      (fun s _ ↦ (truncPath_mem hT hA w₀ s).2) ht e
  have hF_cont : ∀ x : I, Continuous (F x) := by
    intro x
    let Lf := runningCostBound lamKBar lamIBar G.controlBound
    let Umax := G.horizon * Lf + cBar
    let L_ODE := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
    let Cu := 32 * βBar * G.controlBound * Umax * Real.exp (L_ODE * G.horizon)
    let Cz := 16 * (βBar * G.controlBound + 2 * βBar ^ 2 * G.controlBound * Umax) *
      Real.exp (L_ODE * G.horizon)
    let Cp := 64 * βBar ^ 2 * G.controlBound ^ 2 * Real.exp (L_ODE * G.horizon)
    let K := 2 * (Cz + Cp * Cu)
    have hLf0 : 0 ≤ Lf := by
      dsimp only [Lf]; rw [runningCostBound_def]
      exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
    have hβ0 := hII.2.2.2.2.2.1.le
    have hc0 := hII.2.2.2.2.1.le
    have hUmax0 : 0 ≤ Umax := add_nonneg (mul_nonneg hT hLf0) hc0
    have hK0 : 0 ≤ K := by dsimp only [K, Cz, Cp, Cu]; positivity
    refine LipschitzWith.continuous (K := K.toNNReal)
      (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_)
    rw [Real.dist_eq, Real.coe_toNNReal _ hK0]
    have hspec₁ := hjbAgentTrajectory_spec hII x
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA w₁ s).1)
      (fun s _ ↦ (truncPath_mem hT hA w₁ s).2)
    have hspec₂ := hjbAgentTrajectory_spec hII x
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA w₂ s).1)
      (fun s _ ↦ (truncPath_mem hT hA w₂ s).2)
    have hDU : ∀ s ∈ Icc 0 G.horizon,
        max (max |hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s .S -
            hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s .S|
          |hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s .K -
            hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s .K|)
          |hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s .I -
            hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s .I| ≤
          Cu * (2 * dist w₁ w₂) := by
      intro s hs
      have hu := norm_hjbAgentTrajectory_sub_le hII x
        (continuous_fst.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
        (continuous_snd.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
        (fun r _ ↦ (truncPath_mem hT hA w₁ r).1)
        (fun r _ ↦ (truncPath_mem hT hA w₁ r).2)
        (continuous_fst.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
        (continuous_snd.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
        (fun r _ ↦ (truncPath_mem hT hA w₂ r).1)
        (fun r _ ↦ (truncPath_mem hT hA w₂ r).2)
        (DZ := 2 * dist w₁ w₂) (by positivity)
        (fun r _ ↦ abs_truncPath_sub_le hT G.controlBound w₁ w₂ r) hs
      let u₁Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (hjbAgentTrajectory G x
        (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
        (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s)
      let u₂Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (hjbAgentTrajectory G x
        (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
        (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s)
      have hcoord_u (e' : SKIRState) :
          |hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s e' -
            hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s e'| ≤
            Cu * (2 * dist w₁ w₂) := by
        have h1 : |hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s e' -
            hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
              (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s e'| ≤ ‖u₁Lp - u₂Lp‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply, u₁Lp, u₂Lp] using
            PiLp.norm_apply_le (u₁Lp - u₂Lp) e'
        exact h1.trans hu
      exact max_le (max_le (hcoord_u .S) (hcoord_u .K)) (hcoord_u .I)
    have hp := norm_agentStateTrajectory_sub_le hII x
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
      (fun r _ ↦ (truncPath_mem hT hA w₁ r).1)
      (fun r _ ↦ (truncPath_mem hT hA w₁ r).2)
      (continuous_fst.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound w₂)).continuousOn
      (fun r _ ↦ (truncPath_mem hT hA w₂ r).1)
      (fun r _ ↦ (truncPath_mem hT hA w₂ r).2)
      hspec₁.1 hspec₂.1 hUmax0
      (fun s hs e' ↦ (abs_hjbAgentTrajectory_le hII x
        (continuous_fst.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
        (continuous_snd.comp (truncPath_cont hT G.controlBound w₁)).continuousOn
        (fun r _ ↦ (truncPath_mem hT hA w₁ r).1)
        (fun r _ ↦ (truncPath_mem hT hA w₁ r).2) hs e').trans (by
          have h1 : (G.horizon - s) * Lf ≤ G.horizon * Lf :=
            mul_le_mul_of_nonneg_right (by linarith [hs.1]) hLf0
          dsimp only [Umax]; linarith))
      (DZ := 2 * dist w₁ w₂) (DU := Cu * (2 * dist w₁ w₂)) (by positivity) (by positivity)
      (fun r _ ↦ abs_truncPath_sub_le hT G.controlBound w₁ w₂ r) hDU ht
    let p₁Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (agentStateTrajectory G x
      (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
      (fun r ↦ (truncPath hT G.controlBound w₁ r).2)
      (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
        (truncPath hT G.controlBound w₁ s).1 (truncPath hT G.controlBound w₁ s).2
        (hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₁ r).1)
          (fun r ↦ (truncPath hT G.controlBound w₁ r).2) s)) t)
    let p₂Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (agentStateTrajectory G x
      (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
      (fun r ↦ (truncPath hT G.controlBound w₂ r).2)
      (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
        (truncPath hT G.controlBound w₂ s).1 (truncPath hT G.controlBound w₂ s).2
        (hjbAgentTrajectory G x (fun r ↦ (truncPath hT G.controlBound w₂ r).1)
          (fun r ↦ (truncPath hT G.controlBound w₂ r).2) s)) t)
    have hcoord_p : |F x w₁ - F x w₂| ≤ ‖p₁Lp - p₂Lp‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, p₁Lp, p₂Lp, F] using
        PiLp.norm_apply_le (p₁Lp - p₂Lp) e
    calc |F x w₁ - F x w₂|
      _ ≤ Cz * (2 * dist w₁ w₂) + Cp * (Cu * (2 * dist w₁ w₂)) := hcoord_p.trans hp
      _ = K * dist w₁ w₂ := by dsimp only [K]; ring
  have hmeas_comp := measurable_caratheodory_comp hT hF_meas hF_cont w
    (fun s ↦ measurable_evalGraphonAggK G.graphon hT z s.1)
    (fun s ↦ measurable_evalGraphonAggI G.graphon hT z s.1)
  have heq : (fun x : I ↦
      agentStateTrajectory G x (evalGraphonAggK G.graphon hT z x)
        (evalGraphonAggI G.graphon hT z x)
        (fun s e' ↦ clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI s e'
          (evalGraphonAggK G.graphon hT z x s)
          (evalGraphonAggI G.graphon hT z x s)
          (hjbAgentTrajectory G x (evalGraphonAggK G.graphon hT z x)
            (evalGraphonAggI G.graphon hT z x) s)) t e) = fun x : I ↦ F x (w x) := by
    ext x
    dsimp only [F]
    refine agentStateTrajectory_clamped_congr_on_Icc hII x
      (continuous_evalGraphonAggK G.graphon hT z x).continuousOn
      (continuous_evalGraphonAggI G.graphon hT z x).continuousOn
      (fun s _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz x s)
      (fun s _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz x s)
      (continuous_fst.comp (truncPath_cont hT G.controlBound (w x))).continuousOn
      (continuous_snd.comp (truncPath_cont hT G.controlBound (w x))).continuousOn
      (fun s _ ↦ (truncPath_mem hT hA (w x) s).1)
      (fun s _ ↦ (truncPath_mem hT hA (w x) s).2)
      (fun s hs ↦ (congrArg Prod.fst (truncPath_eq_of_mem hT (w x) hs
        (evalGraphonAggK_mem_Icc G.graphon hT hz x s)
        (evalGraphonAggI_mem_Icc G.graphon hT hz x s))).symm)
      (fun s hs ↦ (congrArg Prod.snd (truncPath_eq_of_mem hT (w x) hs
        (evalGraphonAggK_mem_Icc G.graphon hT hz x s)
        (evalGraphonAggI_mem_Icc G.graphon hT hz x s))).symm) ht e
  rw [heq]
  exact hmeas_comp

/-! ## The Coupled Continuum FBODE Aggregate Map `Ψ` -/

/-- Agent-indexed backward HJB solution `u^z(x, t, e)` driven by the graphon aggregates of `z`. -/
def fbodeHjb (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) (e : SKIRState) : ℝ :=
  hjbAgentTrajectory G x (evalGraphonAggK G.graphon hG.1.le z x)
    (evalGraphonAggI G.graphon hG.1.le z x) t e

/-- Defining equality for `fbodeHjb`. -/
theorem fbodeHjb_def (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) (e : SKIRState) :
    fbodeHjb G hG z x t e =
      hjbAgentTrajectory G x (evalGraphonAggK G.graphon hG.1.le z x)
        (evalGraphonAggI G.graphon hG.1.le z x) t e := rfl

/-- Agent-indexed clamped optimal feedback control `φ^z(x, t, e)` induced by `fbodeHjb`. -/
def fbodeCtrl (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) (e : SKIRState) : ℝ :=
  clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
    (evalGraphonAggK G.graphon hG.1.le z x t)
    (evalGraphonAggI G.graphon hG.1.le z x t)
    (fbodeHjb G hG z x t)

/-- Defining equality for `fbodeCtrl`. -/
theorem fbodeCtrl_def (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) (e : SKIRState) :
    fbodeCtrl G hG z x t e =
      clampedOptRate G.controlBound (G.βS x) (G.βK x) (G.βI x) G.lamI t e
        (evalGraphonAggK G.graphon hG.1.le z x t)
        (evalGraphonAggI G.graphon hG.1.le z x t)
        (fbodeHjb G hG z x t) := rfl

/-- Agent-indexed forward KFP distribution `p^z(x, t, e)` driven by `fbodeCtrl`. -/
def fbodeState (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) (e : SKIRState) : ℝ :=
  agentStateTrajectory G x (evalGraphonAggK G.graphon hG.1.le z x)
    (evalGraphonAggI G.graphon hG.1.le z x) (fbodeCtrl G hG z x) t e

/-- Defining equality for `fbodeState`. -/
theorem fbodeState_def (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (x : I) (t : ℝ) (e : SKIRState) :
    fbodeState G hG z x t e =
      agentStateTrajectory G x (evalGraphonAggK G.graphon hG.1.le z x)
        (evalGraphonAggI G.graphon hG.1.le z x) (fbodeCtrl G hG z x) t e := rfl

/-- Time continuity of `fbodeHjb G hII.1 z x · e` on `[0, G.horizon]`. -/
theorem fbodeHjb_cont {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound) (x : I) (e : SKIRState) :
    ContinuousOn (fun t ↦ fbodeHjb G hII.1 z x t e) (Icc 0 G.horizon) :=
  (hjbAgentTrajectory_spec hII x
    (continuous_evalGraphonAggK G.graphon hII.1.1.le z x).continuousOn
    (continuous_evalGraphonAggI G.graphon hII.1.1.le z x).continuousOn
    (fun t _ ↦ evalGraphonAggK_mem_Icc G.graphon hII.1.1.le hz x t)
    (fun t _ ↦ evalGraphonAggI_mem_Icc G.graphon hII.1.1.le hz x t)).1 e

/-- Admissibility of `fbodeCtrl G hII.1 z x` on `[0, G.horizon]`. -/
theorem fbodeCtrl_adm {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound) (x : I) :
    IsAdmissibleControl G (fbodeCtrl G hII.1 z x) := by
  have hu_c := fbodeHjb_cont hII hz x
  have hzK_c : ContinuousOn (evalGraphonAggK G.graphon hII.1.1.le z x) (Icc 0 G.horizon) :=
    (continuous_evalGraphonAggK G.graphon hII.1.1.le z x).continuousOn
  have hzI_c : ContinuousOn (evalGraphonAggI G.graphon hII.1.1.le z x) (Icc 0 G.horizon) :=
    (continuous_evalGraphonAggI G.graphon hII.1.1.le z x).continuousOn
  refine ⟨fun e ↦ ?_, fun _ _ _ ↦ clampedOptRate_mem_Icc hII.1.2.1 _ _ _ _ _ _ _ _ _⟩
  have hunc : ContinuousOn (fun t ↦
      unconstrainedOptRate (G.βS x) (G.βK x) (G.βI x) G.lamI t e
        (evalGraphonAggK G.graphon hII.1.1.le z x t)
        (evalGraphonAggI G.graphon hII.1.1.le z x t)
        (fbodeHjb G hII.1 z x t)) (Icc 0 G.horizon) := by
    cases e <;> simp only [unconstrainedOptRate_S, unconstrainedOptRate_K, unconstrainedOptRate_I,
      unconstrainedOptRate_R]
    · exact (continuousOn_const.add ((continuousOn_const.mul hzK_c).mul
        ((hu_c .S).sub (hu_c .K)))).add
        ((continuousOn_const.mul hzI_c).mul ((hu_c .S).sub (hu_c .I)))
    · exact continuousOn_const.add ((continuousOn_const.mul hzI_c).mul ((hu_c .K).sub (hu_c .I)))
    · exact continuousOn_const.mul ((hII.1.2.2.1.add continuousOn_const).add
        ((continuousOn_const.mul hzK_c).mul ((hu_c .I).sub (hu_c .K))))
    · exact continuousOn_const
  exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hunc

/-- Forward KFP trajectory specification and simplex invariance of `fbodeState G hII.1 z x`. -/
theorem fbodeState_spec {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound) (x : I) :
    IsAgentStateTrajectory G x (evalGraphonAggK G.graphon hII.1.1.le z x)
        (evalGraphonAggI G.graphon hII.1.1.le z x)
        (fbodeCtrl G hII.1 z x) (fbodeState G hII.1 z x) ∧
      ∀ t ∈ Icc 0 G.horizon, IsStateDist (fbodeState G hII.1 z x t) := by
  have hG := hII.1
  have hx := hG.2.2.2.2.1 x
  exact agentStateTrajectory_spec G x hG.1.le hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    (hG.2.2.2.2.2.1 x)
    (continuous_evalGraphonAggK G.graphon hG.1.le z x).continuousOn
    (continuous_evalGraphonAggI G.graphon hG.1.le z x).continuousOn
    (fun t _ ↦ (evalGraphonAggK_mem_Icc G.graphon hG.1.le hz x t).1)
    (fun t _ ↦ (evalGraphonAggI_mem_Icc G.graphon hG.1.le hz x t).1)
    (fbodeCtrl_adm hII hz x)

/-- Pointwise application of `graphonKernelCLM W` to both components of an `L² × L²` path `z`. -/
def graphonLiftCurve (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) where
  toFun t := (graphonKernelCLM W (z t).1, graphonKernelCLM W (z t).2)
  continuous_toFun :=
    ((graphonKernelCLM W).continuous.comp (continuous_fst.comp z.continuous)).prodMk
      ((graphonKernelCLM W).continuous.comp (continuous_snd.comp z.continuous))

/-- Defining equality for `graphonLiftCurve` at time `t`. -/
@[simp]
theorem graphonLiftCurve_apply (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) {T : ℝ}
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) T) :
    graphonLiftCurve W z t = (graphonKernelCLM W (z t).1, graphonKernelCLM W (z t).2) := rfl

/-- Almost-everywhere equality between `graphonLiftCurve W z` and
`(evalGraphonAggK, evalGraphonAggI)` at any `s : Icc 0 T`. -/
theorem ae_coeFn_graphonLiftCurve (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    {T : ℝ} (hT : 0 ≤ T)
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (s : Icc (0 : ℝ) T) :
    ((graphonLiftCurve W z s).1 : I → ℝ) =ᵐ[volume] (fun y : I ↦ evalGraphonAggK W hT z y s) ∧
      ((graphonLiftCurve W z s).2 : I → ℝ) =ᵐ[volume]
        (fun y : I ↦ evalGraphonAggI W hT z y s) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [coeFn_graphonKernelCLM W (z s).1] with y hy
    rw [graphonLiftCurve_apply, hy, evalGraphonAggK_def, projIcc_coe hT s.2]
  · filter_upwards [coeFn_graphonKernelCLM W (z s).2] with y hy
    rw [graphonLiftCurve_apply, hy, evalGraphonAggI_def, projIcc_coe hT s.2]

/-- Raw compartment-flow curve `t ↦ (y ↦ φ^y(t, K) p^y(t, K), y ↦ φ^y(t, I) p^y(t, I))` in
`C(Icc 0 G.horizon, Lp ℝ 2 volume × Lp ℝ 2 volume)`. -/
def flowAggregateMap (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) where
  toFun t :=
    (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z t,
     aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z t)
  continuous_toFun :=
    (continuous_aggregateFlowLp G hG hu_cont hp_cont hu_meas hp_meas hp_simp .K z).prodMk
      (continuous_aggregateFlowLp G hG hu_cont hp_cont hu_meas hp_meas hp_simp .I z)

/-- Defining equality for `flowAggregateMap` at time `t`. -/
@[simp]
theorem flowAggregateMap_apply (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    flowAggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t =
      (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z t,
       aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z t) := rfl

/-- Almost-everywhere pointwise representation of `flowAggregateMap` at time `t`. -/
theorem ae_coeFn_flowAggregateMap (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    ((flowAggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t).1 : I → ℝ) =ᵐ[volume]
        (fun y : I ↦ aggregateFlowSlice G u p .K z t y) ∧
      ((flowAggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t).2 : I → ℝ) =ᵐ[volume]
        (fun y : I ↦ aggregateFlowSlice G u p .I z t y) :=
  ⟨MemLp.coeFn_toLp (memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp .K z t),
   MemLp.coeFn_toLp (memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp .I z t)⟩

/-- Self-mapping of `nonnegAggregateBoxSet G.horizon G.controlBound` under `flowAggregateMap`. -/
theorem flowAggregateMap_mem_nonnegAggregateBoxSet (G : GraphonRumorGame)
    (hG : HasStandingBoundsI G) {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    flowAggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z ∈
      nonnegAggregateBoxSet G.horizon G.controlBound := by
  intro t
  have hae := ae_coeFn_flowAggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t
  refine ⟨?_, ?_⟩
  · filter_upwards [hae.1] with y hy
    rw [hy, aggregateFlowSlice_def]
    have hφ := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
      ((z t).1 y) ((z t).2 y) (u y t)
    have hp := hp_simp y t t.2
    exact ⟨mul_nonneg hφ.1 (hp.nonneg .K), (mul_le_of_le_one_right hφ.1 (hp.le_one .K)).trans hφ.2⟩
  · filter_upwards [hae.2] with y hy
    rw [hy, aggregateFlowSlice_def]
    have hφ := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
      ((z t).1 y) ((z t).2 y) (u y t)
    have hp := hp_simp y t t.2
    exact ⟨mul_nonneg hφ.1 (hp.nonneg .I), (mul_le_of_le_one_right hφ.1 (hp.le_one .I)).trans hφ.2⟩

/-- The coupled continuum FBODE compartment-flow fixed-point map `Ψ` sending
`z ∈ nonnegAggregateBoxSet G.horizon G.controlBound` to the compartment flows
`(y ↦ fbodeCtrl y t K * fbodeState y t K, y ↦ fbodeCtrl y t I * fbodeState y t I)`. -/
def fbodeAggregateMap (G : GraphonRumorGame)
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
  by
    classical
    exact if hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound then
      flowAggregateMap G hII.1
        (fun x e ↦ fbodeHjb_cont hII hz x e)
        (fun x e ↦ (fbodeState_spec hII hz x).1.1 e)
        (fun _ ht e ↦ measurable_hjbAgentTrajectory_of_box hII hz ht e)
        (fun _ ht e ↦ measurable_agentStateTrajectory_of_box hII hz ht e)
        (fun x t ht ↦ (fbodeState_spec hII hz x).2 t ht)
        (graphonLiftCurve G.graphon z)
    else 0

/-- Reduction of `fbodeAggregateMap G hII z` to `flowAggregateMap` when `z ∈ nonnegAggregateBoxSet`.
-/
theorem fbodeAggregateMap_eq_of_mem {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound) :
    fbodeAggregateMap G hII z =
      flowAggregateMap G hII.1
        (fun x e ↦ fbodeHjb_cont hII hz x e)
        (fun x e ↦ (fbodeState_spec hII hz x).1.1 e)
        (fun _ ht e ↦ measurable_hjbAgentTrajectory_of_box hII hz ht e)
        (fun _ ht e ↦ measurable_agentStateTrajectory_of_box hII hz ht e)
        (fun x t ht ↦ (fbodeState_spec hII hz x).2 t ht)
        (graphonLiftCurve G.graphon z) := by
  unfold fbodeAggregateMap
  split_ifs with h
  · rfl
  · exact absurd hz h

/-- Self-mapping of `nonnegAggregateBoxSet G.horizon G.controlBound` under `fbodeAggregateMap`. -/
theorem fbodeAggregateMap_mem_box {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz : z ∈ nonnegAggregateBoxSet G.horizon G.controlBound) :
    fbodeAggregateMap G hII z ∈ nonnegAggregateBoxSet G.horizon G.controlBound := by
  rw [fbodeAggregateMap_eq_of_mem hII hz]
  exact flowAggregateMap_mem_nonnegAggregateBoxSet G hII.1 _ _ _ _ _ _

/-- The `L¹` temporal increment `(∫ |z t₁ .1 - z t₂ .1|) + (∫ |z t₁ .2 - z t₂ .2|)` of an
aggregate path `z` on `Icc (0 : ℝ) T`. -/
def aggregateTimeL1Diff {T : ℝ}
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t₁ t₂ : Icc (0 : ℝ) T) : ℝ :=
  (∫ x : I, |(z t₁).1 x - (z t₂).1 x|) + (∫ x : I, |(z t₁).2 x - (z t₂).2 x|)

/-- Defining equality for `aggregateTimeL1Diff`. -/
theorem aggregateTimeL1Diff_def {T : ℝ}
    (z : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t₁ t₂ : Icc (0 : ℝ) T) :
    aggregateTimeL1Diff z t₁ t₂ =
      (∫ x : I, |(z t₁).1 x - (z t₂).1 x|) + (∫ x : I, |(z t₁).2 x - (z t₂).2 x|) := rfl

private lemma abs_abs_sub_abs_le_add (a₁ a₂ b₁ b₂ : ℝ) :
    |(|a₁ - a₂| - |b₁ - b₂|)| ≤ |a₁ - b₁| + |a₂ - b₂| := by
  have h1 : |a₁ - a₂| - |b₁ - b₂| ≤ |a₁ - b₁| + |a₂ - b₂| := by
    have heq : a₁ - a₂ = (a₁ - b₁) + (b₁ - b₂) - (a₂ - b₂) := by ring
    rw [heq]
    have ht1 := abs_sub ((a₁ - b₁) + (b₁ - b₂)) (a₂ - b₂)
    have ht2 := abs_add_le (a₁ - b₁) (b₁ - b₂)
    linarith
  have h2 : |b₁ - b₂| - |a₁ - a₂| ≤ |a₁ - b₁| + |a₂ - b₂| := by
    have heq : b₁ - b₂ = (b₁ - a₁) + (a₁ - a₂) - (b₂ - a₂) := by ring
    rw [heq]
    have ht1 := abs_sub ((b₁ - a₁) + (a₁ - a₂)) (b₂ - a₂)
    have ht2 := abs_add_le (b₁ - a₁) (a₁ - a₂)
    rw [abs_sub_comm b₁ a₁] at ht2
    rw [abs_sub_comm b₂ a₂] at ht1
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of `z ↦ aggregateTimeL1Diff z t₁ t₂` on
`C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))`. -/
theorem continuous_aggregateTimeL1Diff {T : ℝ}
    (t₁ t₂ : Icc (0 : ℝ) T) :
    Continuous
      (fun w : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) ↦
        aggregateTimeL1Diff w t₁ t₂) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨ε / 5, by positivity, fun w' hw' ↦ ?_⟩
  have h1 : |(∫ x : I, |(w' t₁).1 x - (w' t₂).1 x|) - (∫ x : I, |(w t₁).1 x - (w t₂).1 x|)| ≤
      2 * dist w' w := by
    have hi1 : Integrable (fun x : I ↦ |(w' t₁).1 x - (w' t₂).1 x|) volume :=
      (((Lp.memLp (w' t₁).1).integrable one_le_two).sub
        ((Lp.memLp (w' t₂).1).integrable one_le_two)).abs
    have hi2 : Integrable (fun x : I ↦ |(w t₁).1 x - (w t₂).1 x|) volume :=
      (((Lp.memLp (w t₁).1).integrable one_le_two).sub
        ((Lp.memLp (w t₂).1).integrable one_le_two)).abs
    have hi3 : Integrable (fun x : I ↦ |(w' t₁).1 x - (w t₁).1 x|) volume :=
      (((Lp.memLp (w' t₁).1).integrable one_le_two).sub
        ((Lp.memLp (w t₁).1).integrable one_le_two)).abs
    have hi4 : Integrable (fun x : I ↦ |(w' t₂).1 x - (w t₂).1 x|) volume :=
      (((Lp.memLp (w' t₂).1).integrable one_le_two).sub
        ((Lp.memLp (w t₂).1).integrable one_le_two)).abs
    have hn1 : ‖(w' t₁).1 - (w t₁).1‖ ≤ dist w' w :=
      (norm_fst_sub_le_dist (w' t₁) (w t₁)).trans (ContinuousMap.dist_apply_le_dist t₁)
    have hn2 : ‖(w' t₂).1 - (w t₂).1‖ ≤ dist w' w :=
      (norm_fst_sub_le_dist (w' t₂) (w t₂)).trans (ContinuousMap.dist_apply_le_dist t₂)
    calc |(∫ x : I, |(w' t₁).1 x - (w' t₂).1 x|) - (∫ x : I, |(w t₁).1 x - (w t₂).1 x|)|
      _ = |∫ x : I, (|(w' t₁).1 x - (w' t₂).1 x| - |(w t₁).1 x - (w t₂).1 x|)| := by
          rw [integral_sub hi1 hi2]
      _ ≤ ∫ x : I, |(|(w' t₁).1 x - (w' t₂).1 x| - |(w t₁).1 x - (w t₂).1 x|)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : I, (|(w' t₁).1 x - (w t₁).1 x| + |(w' t₂).1 x - (w t₂).1 x|) :=
          integral_mono (hi1.sub hi2).abs (hi3.add hi4) fun x ↦
            abs_abs_sub_abs_le_add ((w' t₁).1 x) ((w' t₂).1 x) ((w t₁).1 x) ((w t₂).1 x)
      _ = (∫ x : I, |(w' t₁).1 x - (w t₁).1 x|) + ∫ x : I, |(w' t₂).1 x - (w t₂).1 x| :=
          integral_add hi3 hi4
      _ ≤ ‖(w' t₁).1 - (w t₁).1‖ + ‖(w' t₂).1 - (w t₂).1‖ :=
          add_le_add (integral_abs_lp_sub_le_norm _ _) (integral_abs_lp_sub_le_norm _ _)
      _ ≤ 2 * dist w' w := by linarith
  have h2 : |(∫ x : I, |(w' t₁).2 x - (w' t₂).2 x|) - (∫ x : I, |(w t₁).2 x - (w t₂).2 x|)| ≤
      2 * dist w' w := by
    have hi1 : Integrable (fun x : I ↦ |(w' t₁).2 x - (w' t₂).2 x|) volume :=
      (((Lp.memLp (w' t₁).2).integrable one_le_two).sub
        ((Lp.memLp (w' t₂).2).integrable one_le_two)).abs
    have hi2 : Integrable (fun x : I ↦ |(w t₁).2 x - (w t₂).2 x|) volume :=
      (((Lp.memLp (w t₁).2).integrable one_le_two).sub
        ((Lp.memLp (w t₂).2).integrable one_le_two)).abs
    have hi3 : Integrable (fun x : I ↦ |(w' t₁).2 x - (w t₁).2 x|) volume :=
      (((Lp.memLp (w' t₁).2).integrable one_le_two).sub
        ((Lp.memLp (w t₁).2).integrable one_le_two)).abs
    have hi4 : Integrable (fun x : I ↦ |(w' t₂).2 x - (w t₂).2 x|) volume :=
      (((Lp.memLp (w' t₂).2).integrable one_le_two).sub
        ((Lp.memLp (w t₂).2).integrable one_le_two)).abs
    have hn1 : ‖(w' t₁).2 - (w t₁).2‖ ≤ dist w' w :=
      (norm_snd_sub_le_dist (w' t₁) (w t₁)).trans (ContinuousMap.dist_apply_le_dist t₁)
    have hn2 : ‖(w' t₂).2 - (w t₂).2‖ ≤ dist w' w :=
      (norm_snd_sub_le_dist (w' t₂) (w t₂)).trans (ContinuousMap.dist_apply_le_dist t₂)
    calc |(∫ x : I, |(w' t₁).2 x - (w' t₂).2 x|) - (∫ x : I, |(w t₁).2 x - (w t₂).2 x|)|
      _ = |∫ x : I, (|(w' t₁).2 x - (w' t₂).2 x| - |(w t₁).2 x - (w t₂).2 x|)| := by
          rw [integral_sub hi1 hi2]
      _ ≤ ∫ x : I, |(|(w' t₁).2 x - (w' t₂).2 x| - |(w t₁).2 x - (w t₂).2 x|)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : I, (|(w' t₁).2 x - (w t₁).2 x| + |(w' t₂).2 x - (w t₂).2 x|) :=
          integral_mono (hi1.sub hi2).abs (hi3.add hi4) fun x ↦
            abs_abs_sub_abs_le_add ((w' t₁).2 x) ((w' t₂).2 x) ((w t₁).2 x) ((w t₂).2 x)
      _ = (∫ x : I, |(w' t₁).2 x - (w t₁).2 x|) + ∫ x : I, |(w' t₂).2 x - (w t₂).2 x| :=
          integral_add hi3 hi4
      _ ≤ ‖(w' t₁).2 - (w t₁).2‖ + ‖(w' t₂).2 - (w t₂).2‖ :=
          add_le_add (integral_abs_lp_sub_le_norm _ _) (integral_abs_lp_sub_le_norm _ _)
      _ ≤ 2 * dist w' w := by linarith
  rw [Real.dist_eq, aggregateTimeL1Diff, aggregateTimeL1Diff]
  have hcomb : |((∫ x : I, |(w' t₁).1 x - (w' t₂).1 x|) + ∫ x : I, |(w' t₁).2 x - (w' t₂).2 x|) -
      ((∫ x : I, |(w t₁).1 x - (w t₂).1 x|) + ∫ x : I, |(w t₁).2 x - (w t₂).2 x|)| ≤
      4 * dist w' w := by
    have heq : ((∫ x : I, |(w' t₁).1 x - (w' t₂).1 x|) + ∫ x : I, |(w' t₁).2 x - (w' t₂).2 x|) -
        ((∫ x : I, |(w t₁).1 x - (w t₂).1 x|) + ∫ x : I, |(w t₁).2 x - (w t₂).2 x|) =
        ((∫ x : I, |(w' t₁).1 x - (w' t₂).1 x|) - (∫ x : I, |(w t₁).1 x - (w t₂).1 x|)) +
          ((∫ x : I, |(w' t₁).2 x - (w' t₂).2 x|) - (∫ x : I, |(w t₁).2 x - (w t₂).2 x|)) := by
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  linarith

/-- Pointwise Grönwall perturbation estimate for the coupled continuum FBODE compartment flow
`y ↦ fbodeCtrl G hG z y t e * fbodeState G hG z y t e` at agent `y : I` and time
`t : Icc 0 G.horizon` in terms of any uniform bound `DZ ≥ 0` on
`|evalGraphonAggK ... z₁ y s - evalGraphonAggK ... z₂ y s| + |evalGraphonAggI ... z₁ y s -
evalGraphonAggI ... z₂ y s|`. -/
theorem abs_fbodeFlow_sub_le {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {z₁ z₂ : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz₁ : z₁ ∈ nonnegAggregateBoxSet G.horizon G.controlBound)
    (hz₂ : z₂ ∈ nonnegAggregateBoxSet G.horizon G.controlBound)
    (y : I) (t : Icc (0 : ℝ) G.horizon) (e : SKIRState)
    {DZ : ℝ} (hDZ0 : 0 ≤ DZ)
    (hDZ : ∀ s ∈ Icc 0 G.horizon,
      |evalGraphonAggK G.graphon hII.1.1.le z₁ y s -
          evalGraphonAggK G.graphon hII.1.1.le z₂ y s| +
        |evalGraphonAggI G.graphon hII.1.1.le z₁ y s -
          evalGraphonAggI G.graphon hII.1.1.le z₂ y s| ≤ DZ) :
    let Lf := runningCostBound lamKBar lamIBar G.controlBound
    let Umax := G.horizon * Lf + cBar
    let L_ODE := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
    let Cu := 32 * βBar * G.controlBound * Umax * Real.exp (L_ODE * G.horizon)
    let Cz := 16 * (βBar * G.controlBound + 2 * βBar ^ 2 * G.controlBound * Umax) *
      Real.exp (L_ODE * G.horizon)
    let Cp := 64 * βBar ^ 2 * G.controlBound ^ 2 * Real.exp (L_ODE * G.horizon)
    let Cφ := 2 * βBar * Umax + 4 * βBar * G.controlBound * Cu
    |fbodeCtrl G hII.1 z₁ y t e * fbodeState G hII.1 z₁ y t e -
        fbodeCtrl G hII.1 z₂ y t e * fbodeState G hII.1 z₂ y t e| ≤
      (Cφ + G.controlBound * (Cz + Cp * Cu)) * DZ := by
  have hG := hII.1
  have hT := hG.1.le
  have hA := hG.2.1
  let Lf := runningCostBound lamKBar lamIBar G.controlBound
  let Umax := G.horizon * Lf + cBar
  let L_ODE := 8 * (2 * βBar * G.controlBound ^ 2 + μBar) + 1
  let Cu := 32 * βBar * G.controlBound * Umax * Real.exp (L_ODE * G.horizon)
  let Cz := 16 * (βBar * G.controlBound + 2 * βBar ^ 2 * G.controlBound * Umax) *
    Real.exp (L_ODE * G.horizon)
  let Cp := 64 * βBar ^ 2 * G.controlBound ^ 2 * Real.exp (L_ODE * G.horizon)
  let Cφ := 2 * βBar * Umax + 4 * βBar * G.controlBound * Cu
  have hLf0 : 0 ≤ Lf := by
    dsimp only [Lf]; rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  have hβ0 := hII.2.2.2.2.2.1.le
  have hc0 := hII.2.2.2.2.1.le
  have hUmax0 : 0 ≤ Umax := add_nonneg (mul_nonneg hT hLf0) hc0
  have hy := hG.2.2.2.2.1 y
  have hβy := hII.2.2.2.2.2.2.2.2.2.2.1 y
  have hu_norm : ∀ s ∈ Icc 0 G.horizon,
      ‖(WithLp.toLp 2 (fbodeHjb G hG z₁ y s) : EuclideanSpace ℝ SKIRState) -
        WithLp.toLp 2 (fbodeHjb G hG z₂ y s)‖ ≤ Cu * DZ := fun s hs ↦
    norm_hjbAgentTrajectory_sub_le hII y
      (continuous_evalGraphonAggK G.graphon hT z₁ y).continuousOn
      (continuous_evalGraphonAggI G.graphon hT z₁ y).continuousOn
      (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz₁ y r)
      (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz₁ y r)
      (continuous_evalGraphonAggK G.graphon hT z₂ y).continuousOn
      (continuous_evalGraphonAggI G.graphon hT z₂ y).continuousOn
      (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz₂ y r)
      (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz₂ y r)
      hDZ0 hDZ hs
  have hu_coord : ∀ s ∈ Icc 0 G.horizon, ∀ e',
      |fbodeHjb G hG z₁ y s e' - fbodeHjb G hG z₂ y s e'| ≤ Cu * DZ := by
    intro s hs e'
    let u₁Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (fbodeHjb G hG z₁ y s)
    let u₂Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (fbodeHjb G hG z₂ y s)
    have hc : |fbodeHjb G hG z₁ y s e' - fbodeHjb G hG z₂ y s e'| ≤ ‖u₁Lp - u₂Lp‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, u₁Lp, u₂Lp] using
        PiLp.norm_apply_le (u₁Lp - u₂Lp) e'
    exact hc.trans (hu_norm s hs)
  have hDU : ∀ s ∈ Icc 0 G.horizon,
      max (max |fbodeHjb G hG z₁ y s .S - fbodeHjb G hG z₂ y s .S|
        |fbodeHjb G hG z₁ y s .K - fbodeHjb G hG z₂ y s .K|)
        |fbodeHjb G hG z₁ y s .I - fbodeHjb G hG z₂ y s .I| ≤ Cu * DZ :=
    fun s hs ↦ max_le (max_le (hu_coord s hs .S) (hu_coord s hs .K)) (hu_coord s hs .I)
  have hp_norm := norm_agentStateTrajectory_sub_le hII y
    (continuous_evalGraphonAggK G.graphon hT z₁ y).continuousOn
    (continuous_evalGraphonAggI G.graphon hT z₁ y).continuousOn
    (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz₁ y r)
    (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz₁ y r)
    (continuous_evalGraphonAggK G.graphon hT z₂ y).continuousOn
    (continuous_evalGraphonAggI G.graphon hT z₂ y).continuousOn
    (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz₂ y r)
    (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz₂ y r)
    (fbodeHjb_cont hII hz₁ y) (fbodeHjb_cont hII hz₂ y) hUmax0
    (fun s hs e' ↦ (abs_hjbAgentTrajectory_le hII y
      (continuous_evalGraphonAggK G.graphon hT z₁ y).continuousOn
      (continuous_evalGraphonAggI G.graphon hT z₁ y).continuousOn
      (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz₁ y r)
      (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz₁ y r) hs e').trans (by
        have h1 : (G.horizon - s) * Lf ≤ G.horizon * Lf :=
          mul_le_mul_of_nonneg_right (by linarith [hs.1]) hLf0
        dsimp only [Umax]; linarith))
    hDZ0 (by positivity) hDZ hDU t.2
  let p₁Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (fbodeState G hG z₁ y t)
  let p₂Lp : EuclideanSpace ℝ SKIRState := WithLp.toLp 2 (fbodeState G hG z₂ y t)
  have hp_coord : |fbodeState G hG z₁ y t e - fbodeState G hG z₂ y t e| ≤ (Cz + Cp * Cu) * DZ := by
    have hc : |fbodeState G hG z₁ y t e - fbodeState G hG z₂ y t e| ≤ ‖p₁Lp - p₂Lp‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply, p₁Lp, p₂Lp] using
        PiLp.norm_apply_le (p₁Lp - p₂Lp) e
    calc |fbodeState G hG z₁ y t e - fbodeState G hG z₂ y t e|
      _ ≤ Cz * DZ + Cp * (Cu * DZ) := hc.trans hp_norm
      _ = (Cz + Cp * Cu) * DZ := by ring
  have hzK₂ := evalGraphonAggK_mem_Icc G.graphon hT hz₂ y t
  have hzI₂ := evalGraphonAggI_mem_Icc G.graphon hT hz₂ y t
  have hφ_diff : |fbodeCtrl G hG z₁ y t e - fbodeCtrl G hG z₂ y t e| ≤ Cφ * DZ := by
    have h1 := abs_clampedOptRate_sub_le_bounds hy.1 hy.2.1 hy.2.2.1
      hβy.1 hβy.2.1 hβy.2.2 hA hUmax0 G.lamI t e
      (zK₁ := evalGraphonAggK G.graphon hT z₁ y t) (zI₁ := evalGraphonAggI G.graphon hT z₁ y t)
      (by rw [abs_of_nonneg hzK₂.1]; exact hzK₂.2)
      (by rw [abs_of_nonneg hzI₂.1]; exact hzI₂.2)
      (u₁ := fbodeHjb G hG z₁ y t)
      (fun e' ↦ (abs_hjbAgentTrajectory_le hII y
        (continuous_evalGraphonAggK G.graphon hT z₁ y).continuousOn
        (continuous_evalGraphonAggI G.graphon hT z₁ y).continuousOn
        (fun r _ ↦ evalGraphonAggK_mem_Icc G.graphon hT hz₁ y r)
        (fun r _ ↦ evalGraphonAggI_mem_Icc G.graphon hT hz₁ y r) t.2 e').trans (by
          have h2 : (G.horizon - t.1) * Lf ≤ G.horizon * Lf :=
            mul_le_mul_of_nonneg_right (by linarith [t.2.1]) hLf0
          dsimp only [Umax]; linarith))
      (u₂ := fbodeHjb G hG z₂ y t)
    have hdzt := hDZ t.1 t.2
    have hmul1 := mul_le_mul_of_nonneg_left hdzt (by positivity : 0 ≤ 2 * βBar * Umax)
    have hmul2 := mul_le_mul_of_nonneg_left (hDU t.1 t.2)
      (by positivity : 0 ≤ 4 * βBar * G.controlBound)
    rw [fbodeCtrl_def, fbodeCtrl_def]
    dsimp only [Cφ]
    linarith
  have hp₁_simp := (fbodeState_spec hII hz₁ y).2 t t.2
  have hφ₂_mem : fbodeCtrl G hG z₂ y t e ∈ Icc 0 G.controlBound :=
    clampedOptRate_mem_Icc hA (G.βS y) (G.βK y) (G.βI y) G.lamI t e _ _ _
  have hid : fbodeCtrl G hG z₁ y t e * fbodeState G hG z₁ y t e -
      fbodeCtrl G hG z₂ y t e * fbodeState G hG z₂ y t e =
      (fbodeCtrl G hG z₁ y t e - fbodeCtrl G hG z₂ y t e) * fbodeState G hG z₁ y t e +
        fbodeCtrl G hG z₂ y t e * (fbodeState G hG z₁ y t e - fbodeState G hG z₂ y t e) := by ring
  rw [hid]
  have hterm1 : |(fbodeCtrl G hG z₁ y t e - fbodeCtrl G hG z₂ y t e) *
      fbodeState G hG z₁ y t e| ≤ |fbodeCtrl G hG z₁ y t e - fbodeCtrl G hG z₂ y t e| := by
    rw [abs_mul, abs_of_nonneg (hp₁_simp.nonneg e)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hp₁_simp.le_one e)
  have hterm2 : |fbodeCtrl G hG z₂ y t e *
      (fbodeState G hG z₁ y t e - fbodeState G hG z₂ y t e)| ≤
      G.controlBound * ((Cz + Cp * Cu) * DZ) := by
    rw [abs_mul, abs_of_nonneg hφ₂_mem.1]
    exact mul_le_mul hφ₂_mem.2 hp_coord (abs_nonneg _) hA
  have htri := abs_add_le
    ((fbodeCtrl G hG z₁ y t e - fbodeCtrl G hG z₂ y t e) * fbodeState G hG z₁ y t e)
    (fbodeCtrl G hG z₂ y t e * (fbodeState G hG z₁ y t e - fbodeState G hG z₂ y t e))
  linarith

/-- Lipschitz constant for the coupled FBODE flow slice `y ↦ fbodeCtrl y t e * fbodeState y t e`
with respect to aggregate sup-`L¹` perturbations on `[0, T]`. -/
def fbodeFlowLipConst (T Abar lamKBar lamIBar cBar βBar μBar : ℝ) : ℝ :=
  let Lf := runningCostBound lamKBar lamIBar Abar
  let Umax := T * Lf + cBar
  let L_ODE := 8 * (2 * βBar * Abar ^ 2 + μBar) + 1
  let Cu := 32 * βBar * Abar * Umax * Real.exp (L_ODE * T)
  let Cz := 16 * (βBar * Abar + 2 * βBar ^ 2 * Abar * Umax) * Real.exp (L_ODE * T)
  let Cp := 64 * βBar ^ 2 * Abar ^ 2 * Real.exp (L_ODE * T)
  let Cφ := 2 * βBar * Umax + 4 * βBar * Abar * Cu
  Cφ + Abar * (Cz + Cp * Cu)

/-- Defining equality for `fbodeFlowLipConst`. -/
theorem fbodeFlowLipConst_def (T Abar lamKBar lamIBar cBar βBar μBar : ℝ) :
    fbodeFlowLipConst T Abar lamKBar lamIBar cBar βBar μBar =
      let Lf := runningCostBound lamKBar lamIBar Abar
      let Umax := T * Lf + cBar
      let L_ODE := 8 * (2 * βBar * Abar ^ 2 + μBar) + 1
      let Cu := 32 * βBar * Abar * Umax * Real.exp (L_ODE * T)
      let Cz := 16 * (βBar * Abar + 2 * βBar ^ 2 * Abar * Umax) * Real.exp (L_ODE * T)
      let Cp := 64 * βBar ^ 2 * Abar ^ 2 * Real.exp (L_ODE * T)
      let Cφ := 2 * βBar * Umax + 4 * βBar * Abar * Cu
      Cφ + Abar * (Cz + Cp * Cu) := rfl

/-- Positivity of `fbodeFlowLipConst` under `HasStandingBoundsII`. -/
theorem fbodeFlowLipConst_pos {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar) :
    0 < fbodeFlowLipConst G.horizon G.controlBound lamKBar lamIBar cBar βBar μBar := by
  have hT := hII.1.1.le
  have hA := hII.1.2.1
  have hcpos := hII.2.2.2.2.1
  have hβpos := hII.2.2.2.2.2.1
  have hLf0 : 0 ≤ runningCostBound lamKBar lamIBar G.controlBound := by
    rw [runningCostBound_def]
    exact add_nonneg (le_max_of_le_right hII.2.2.1.le) (by positivity)
  rw [fbodeFlowLipConst_def]
  dsimp only
  positivity

/-- Continuity of `fbodeAggregateMap G hII` on `nonnegAggregateBoxSet G.horizon G.controlBound`. -/
theorem continuousOn_fbodeAggregateMap_box {G : GraphonRumorGame}
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar) :
    ContinuousOn (fbodeAggregateMap G hII) (nonnegAggregateBoxSet G.horizon G.controlBound) := by
  have hG := hII.1
  have hT := hG.1.le
  let C_lip := 2 * fbodeFlowLipConst G.horizon G.controlBound lamKBar lamIBar cBar βBar μBar
  rw [Metric.continuousOn_iff]
  intro z₁ hz₁ ε hε
  have hCpos : 0 < C_lip := mul_pos two_pos (fbodeFlowLipConst_pos hII)
  refine ⟨ε / (C_lip + 1), by positivity, fun z₂ hz₂ hdist ↦ ?_⟩
  rw [dist_comm] at hdist
  rw [ContinuousMap.dist_lt_iff (by positivity)]
  intro t
  rw [fbodeAggregateMap_eq_of_mem hII hz₁, fbodeAggregateMap_eq_of_mem hII hz₂, dist_comm]
  have hcomp (e : SKIRState) :
      ‖aggregateFlowLp G hG
          (fun _ hs e' ↦ measurable_hjbAgentTrajectory_of_box hII hz₁ hs e')
          (fun _ hs e' ↦ measurable_agentStateTrajectory_of_box hII hz₁ hs e')
          (fun x r hr ↦ (fbodeState_spec hII hz₁ x).2 r hr) e
          (graphonLiftCurve G.graphon z₁) t -
        aggregateFlowLp G hG
          (fun _ hs e' ↦ measurable_hjbAgentTrajectory_of_box hII hz₂ hs e')
          (fun _ hs e' ↦ measurable_agentStateTrajectory_of_box hII hz₂ hs e')
          (fun x r hr ↦ (fbodeState_spec hII hz₂ x).2 r hr) e
          (graphonLiftCurve G.graphon z₂) t‖ ≤ C_lip * dist z₁ z₂ := by
    let g₁ := aggregateFlowLp G hG
      (fun _ hs e' ↦ measurable_hjbAgentTrajectory_of_box hII hz₁ hs e')
      (fun _ hs e' ↦ measurable_agentStateTrajectory_of_box hII hz₁ hs e')
      (fun x r hr ↦ (fbodeState_spec hII hz₁ x).2 r hr) e (graphonLiftCurve G.graphon z₁) t
    let g₂ := aggregateFlowLp G hG
      (fun _ hs e' ↦ measurable_hjbAgentTrajectory_of_box hII hz₂ hs e')
      (fun _ hs e' ↦ measurable_agentStateTrajectory_of_box hII hz₂ hs e')
      (fun x r hr ↦ (fbodeState_spec hII hz₂ x).2 r hr) e (graphonLiftCurve G.graphon z₂) t
    have hae_lift₁ := ae_coeFn_graphonLiftCurve G.graphon hT z₁ t
    have hae_lift₂ := ae_coeFn_graphonLiftCurve G.graphon hT z₂ t
    have hae : ∀ᵐ y : I, ‖(g₁ - g₂) y‖ ≤ C_lip * dist z₁ z₂ := by
      filter_upwards [Lp.coeFn_sub g₁ g₂,
        MemLp.coeFn_toLp (memLp_aggregateFlowSlice G hG
          (fun _ hs e' ↦ measurable_hjbAgentTrajectory_of_box hII hz₁ hs e')
          (fun _ hs e' ↦ measurable_agentStateTrajectory_of_box hII hz₁ hs e')
          (fun x r hr ↦ (fbodeState_spec hII hz₁ x).2 r hr) e (graphonLiftCurve G.graphon z₁) t),
        MemLp.coeFn_toLp (memLp_aggregateFlowSlice G hG
          (fun _ hs e' ↦ measurable_hjbAgentTrajectory_of_box hII hz₂ hs e')
          (fun _ hs e' ↦ measurable_agentStateTrajectory_of_box hII hz₂ hs e')
          (fun x r hr ↦ (fbodeState_spec hII hz₂ x).2 r hr) e (graphonLiftCurve G.graphon z₂) t),
        hae_lift₁.1, hae_lift₁.2, hae_lift₂.1, hae_lift₂.2]
        with y hsub h1 h2 hK₁ hI₁ hK₂ hI₂
      have h1' : g₁ y = aggregateFlowSlice G (fbodeHjb G hG z₁) (fbodeState G hG z₁) e
          (graphonLiftCurve G.graphon z₁) t y := h1
      have h2' : g₂ y = aggregateFlowSlice G (fbodeHjb G hG z₂) (fbodeState G hG z₂) e
          (graphonLiftCurve G.graphon z₂) t y := h2
      rw [Real.norm_eq_abs, hsub, Pi.sub_apply]
      change |g₁ y - g₂ y| ≤ C_lip * dist z₁ z₂
      rw [h1', h2', aggregateFlowSlice_def, aggregateFlowSlice_def,
        hK₁, hI₁, hK₂, hI₂, ← fbodeCtrl_def, ← fbodeCtrl_def]
      have hDZ : ∀ s ∈ Icc 0 G.horizon,
          |evalGraphonAggK G.graphon hT z₁ y s - evalGraphonAggK G.graphon hT z₂ y s| +
            |evalGraphonAggI G.graphon hT z₁ y s - evalGraphonAggI G.graphon hT z₂ y s| ≤
            2 * dist z₁ z₂ := fun s _ ↦ by
        have hK : |evalGraphonAggK G.graphon hT z₁ y s - evalGraphonAggK G.graphon hT z₂ y s| ≤
            dist z₁ z₂ :=
          ((abs_integral_graphon_sub_le G.graphon _ _ y).trans
            (integral_abs_lp_sub_le_norm _ _)).trans
            ((norm_fst_sub_le_dist (z₁ (projIcc hT s)) (z₂ (projIcc hT s))).trans
              (ContinuousMap.dist_apply_le_dist (projIcc hT s)))
        have hI : |evalGraphonAggI G.graphon hT z₁ y s - evalGraphonAggI G.graphon hT z₂ y s| ≤
            dist z₁ z₂ :=
          ((abs_integral_graphon_sub_le G.graphon _ _ y).trans
            (integral_abs_lp_sub_le_norm _ _)).trans
            ((norm_snd_sub_le_dist (z₁ (projIcc hT s)) (z₂ (projIcc hT s))).trans
              (ContinuousMap.dist_apply_le_dist (projIcc hT s)))
        linarith
      exact (abs_fbodeFlow_sub_le hII hz₁ hz₂ y t e (by positivity) hDZ).trans_eq (by
        dsimp only [C_lip]; rw [fbodeFlowLipConst_def]; dsimp only; ring)
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable (g₁ - g₂)) hae).trans_eq (by simp)
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact (max_le (hcomp .K) (hcomp .I)).trans_lt
    (lt_trans (mul_lt_mul_of_pos_left hdist hCpos) (by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith))

end Papers.arxiv_2503_09107
