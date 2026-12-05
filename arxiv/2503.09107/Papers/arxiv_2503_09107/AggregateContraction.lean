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

public import PaperLib.Analysis.IntegralOperator.HilleTamarkinCompact
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2503_09107.HamiltonianVerification

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Aggregate Integral Operator, Function Space Completeness, and Contraction Analysis

This module establishes the functional-analytic contraction framework for the continuum graphon
aggregates under standard Lean axioms.

## Main declarations

- `graphonKernelCLM`, `isCompactOperator_graphonKernelCLM`, `isSelfAdjoint_graphonKernelCLM`,
  `norm_graphonKernelCLM_le_one`, `integral_abs_graphonKernelCLM_le`,
  `ae_mem_Icc_graphonKernelCLM`: the Hilbert-Schmidt `L²` integral operator induced by a
  `TauCeti.DenseGraphLimits.Graphon` on the unit interval.
- `aggregateBoxSet`, `nonnegAggregateBoxSet`, `isClosed_aggregateBoxSet`,
  `convex_aggregateBoxSet`, `aggregateNorm`, `aggregateDist`: the closed convex aggregate box and
  supremum-`L¹` aggregate norm on `C(Icc 0 T, Lp ℝ 2 volume × Lp ℝ 2 volume)`.
- `isSeqClosed_aggregateBoxSet_of_tendsto_aggregateNorm`,
  `isSeqClosed_nonnegAggregateBoxSet_of_tendsto_aggregateNorm`,
  `existsUnique_limit_of_cauchy_aggregateDist`, `NonnegAggregateSpace`: `L²`-`L¹` interpolation
  inequality, sequential closedness, and metric completeness of the aggregate space.

## Source correspondence

Formalizes the aggregate-space completeness and closedness analysis in Section `\label{sec:theory}`
(Theorem `\label{existencetheorem}`) and Appendix `\label{app:exproofdetail}` (Lemma
`\label{closednesslemma}`) of `arXiv:2503.09107`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## Graphon Hilbert-Schmidt Integral Operator on `L²(I)` -/

private lemma graphon_memLp_two
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    MemLp (Function.uncurry fun x y : I ↦ (W x y : ℝ)) 2
      ((volume : Measure I).prod (volume : Measure I)) :=
  MemLp.of_bound W.measurable.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_le]
      change -1 ≤ W z.1 z.2 ∧ W z.1 z.2 ≤ 1
      exact ⟨by linarith [W.nonneg z.1 z.2], W.le_one z.1 z.2⟩)

/-- Regular-kernel predicate for a continuum graphon on `I × I`. -/
lemma graphon_isRegularKernelLp
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    MeasureTheory.IsRegularKernelLp (volume : Measure I) 2 (fun x y : I ↦ (W x y : ℝ)) :=
  MeasureTheory.isRegularKernelLp_two_of_memLp (graphon_memLp_two W)

/-- The Hilbert-Schmidt continuous linear integral operator `f ↦ (x ↦ ∫ y : I, W x y * f y)` on
`Lp ℝ 2 (volume : Measure I)` induced by a continuum graphon `W`. -/
def graphonKernelCLM
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  MeasureTheory.regularKernelCLM (fun x y : I ↦ (W x y : ℝ)) 2 (graphon_isRegularKernelLp W)

/-- Defining equality for `graphonKernelCLM`. -/
theorem graphonKernelCLM_def
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    graphonKernelCLM W =
      MeasureTheory.regularKernelCLM (fun x y : I ↦ (W x y : ℝ)) 2
        (graphon_isRegularKernelLp W) := rfl

/-- Almost-everywhere integral evaluation formula for `graphonKernelCLM W f`. -/
theorem coeFn_graphonKernelCLM
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (f : Lp ℝ 2 (volume : Measure I)) :
    (graphonKernelCLM W f : I → ℝ) =ᵐ[volume] fun x ↦ ∫ y : I, W x y * f y := by
  rw [graphonKernelCLM_def]
  exact MeasureTheory.coeFn_regularKernelCLM (graphon_isRegularKernelLp W) f

/-- Every graphon integral operator `graphonKernelCLM W` is a compact operator on `L²(I)`. -/
theorem isCompactOperator_graphonKernelCLM
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    IsCompactOperator (graphonKernelCLM W) := by
  rw [graphonKernelCLM_def]
  exact MeasureTheory.isCompactOperator_regularKernelCLM_two
    (graphon_memLp_two W) (graphon_isRegularKernelLp W)

/-- Every graphon integral operator `graphonKernelCLM W` is self-adjoint on `L²(I)`. -/
theorem isSelfAdjoint_graphonKernelCLM
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    IsSelfAdjoint (graphonKernelCLM W) := by
  rw [graphonKernelCLM_def]
  exact MeasureTheory.isSelfAdjoint_regularKernelCLM_two_ae (graphon_memLp_two W)
    (graphon_isRegularKernelLp W) (.of_forall fun z ↦ by simp [W.symm z.2 z.1])

/-- The operator norm of `graphonKernelCLM W` on `L²(I)` is at most `1`. -/
theorem norm_graphonKernelCLM_le_one
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I)) :
    ‖graphonKernelCLM W‖ ≤ 1 := by
  rw [graphonKernelCLM_def]
  refine MeasureTheory.norm_regularKernelCLM_le (graphon_isRegularKernelLp W) (C := 1) fun g hg ↦ ?_
  have h1 : eLpNorm (fun x : I ↦ ∫⁻ y : I, ‖(W x y : ℝ)‖ₑ * g y ∂volume) 2 volume ≤
      eLpNorm (fun _ : I ↦ ∫⁻ y : I, g y ∂volume) 2 volume := by
    refine eLpNorm_mono_eNorm
      ((W.measurable.eNorm.aemeasurable.mul hg.comp_snd).lintegral_prod_right').aestronglyMeasurable
      fun x ↦ ?_
    rw [eNorm_eq_self]
    refine lintegral_mono fun y ↦ ?_
    have hW1 : ‖(W x y : ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_of_nonneg (W.nonneg x y)]
      exact ENNReal.ofReal_le_one.mpr (W.le_one x y)
    calc ‖(W x y : ℝ)‖ₑ * g y ≤ 1 * g y := mul_le_mul_left hW1 (g y)
      _ = g y := one_mul _
  have hconst : eLpNorm (fun _ : I ↦ ∫⁻ y : I, g y ∂volume) 2 volume = ∫⁻ y : I, g y ∂volume := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne volume), measure_univ, ENNReal.one_rpow, mul_one,
      eNorm_eq_self]
  have he1 : ∫⁻ y : I, g y ∂volume ≤ eLpNorm g 2 volume := by
    calc ∫⁻ y : I, g y ∂volume
        = eLpNorm g 1 volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
          simp only [eNorm_eq_self]
      _ ≤ eLpNorm g 2 volume := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  exact h1.trans (hconst.trans_le (by simpa only [ENNReal.coe_one, one_mul] using he1))

private lemma integrable_lp_real (f : Lp ℝ 2 (volume : Measure I)) :
    Integrable (f : I → ℝ) (volume : Measure I) :=
  (Lp.memLp f).integrable one_le_two

private lemma integrable_abs_lp_real (f : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun y : I ↦ |f y|) (volume : Measure I) :=
  (integrable_lp_real f).abs

private lemma integrable_graphon_prod_lp
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (f : Lp ℝ 2 (volume : Measure I)) :
    Integrable (uncurry fun x y : I ↦ W x y * |f y|)
      ((volume : Measure I).prod (volume : Measure I)) := by
  have hm : AEStronglyMeasurable (uncurry fun x y : I ↦ W x y * |f y|)
      ((volume : Measure I).prod (volume : Measure I)) :=
    W.measurable.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).norm.comp_snd)
  refine Integrable.mono' ((integrable_abs_lp_real f).comp_snd volume) hm ?_
  filter_upwards with z
  change ‖W z.1 z.2 * |f z.2|‖ ≤ |f z.2|
  rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg z.1 z.2) (abs_nonneg _))]
  exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one z.1 z.2)

/-- `L¹` nonexpansiveness of the graphon integral operator: `∫ |W f| ≤ ∫ |f|`. -/
theorem integral_abs_graphonKernelCLM_le
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    (f : Lp ℝ 2 (volume : Measure I)) :
    ∫ x : I, |graphonKernelCLM W f x| ≤ ∫ y : I, |f y| := by
  have hint_prod := integrable_graphon_prod_lp W f
  have hrow : ∀ x : I, |∫ y : I, W x y * f y| ≤ ∫ y : I, W x y * |f y| := fun x ↦ by
    calc |∫ y : I, W x y * f y|
        ≤ ∫ y : I, |W x y * f y| := abs_integral_le_integral_abs
      _ = ∫ y : I, W x y * |f y| := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (W.nonneg x y)]
  have hint_rhs : Integrable (fun x : I ↦ ∫ y : I, W x y * |f y|) volume :=
    hint_prod.integral_prod_left
  have hint_lhs : Integrable (fun x : I ↦ |∫ y : I, W x y * f y|) volume := by
    refine (integrable_abs_lp_real (graphonKernelCLM W f)).congr ?_
    filter_upwards [coeFn_graphonKernelCLM W f] with x hx
    rw [hx]
  calc ∫ x : I, |graphonKernelCLM W f x|
      = ∫ x : I, |∫ y : I, W x y * f y| := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_graphonKernelCLM W f] with x hx
        rw [hx]
    _ ≤ ∫ x : I, ∫ y : I, W x y * |f y| :=
        integral_mono hint_lhs hint_rhs hrow
    _ = ∫ y : I, ∫ x : I, W x y * |f y| := integral_integral_swap hint_prod
    _ ≤ ∫ y : I, |f y| := by
        refine integral_mono hint_prod.integral_prod_right (integrable_abs_lp_real f) fun y ↦ ?_
        rw [integral_mul_const]
        have hw1 : ∫ x : I, W x y ≤ (1 : ℝ) := by
          have hintw : Integrable (fun x : I ↦ W x y) volume :=
            Integrable.of_mem_Icc 0 1 (W.measurable.comp measurable_prodMk_right).aemeasurable
              (.of_forall fun x ↦ W.mem_Icc x y)
          calc ∫ x : I, W x y
              ≤ ∫ _ : I, (1 : ℝ) := integral_mono hintw (integrable_const 1)
                fun x ↦ W.le_one x y
            _ = 1 := by simp
        exact mul_le_of_le_one_left (abs_nonneg _) hw1

/-- If `f ∈ L²(I)` takes values in `[0, Abar]` a.e. (with `0 ≤ Abar`), then `graphonKernelCLM W f`
also takes values in `[0, Abar]` a.e. -/
theorem ae_mem_Icc_graphonKernelCLM
    (W : TauCeti.DenseGraphLimits.Graphon I (volume : Measure I))
    {f : Lp ℝ 2 (volume : Measure I)} {Abar : ℝ}
    (hf : ∀ᵐ y : I, f y ∈ Icc (0 : ℝ) Abar) :
    ∀ᵐ x : I, graphonKernelCLM W f x ∈ Icc (0 : ℝ) Abar := by
  filter_upwards [coeFn_graphonKernelCLM W f] with x hx
  rw [hx]
  have hint : Integrable (fun y : I ↦ W x y * f y) volume := by
    refine Integrable.mono' (integrable_abs_lp_real f)
      ((W.measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)) ?_
    filter_upwards with y
    change ‖W x y * f y‖ ≤ |f y|
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg x y)]
    exact mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)
  refine ⟨integral_nonneg_of_ae (hf.mono fun y hy ↦ mul_nonneg (W.nonneg x y) hy.1), ?_⟩
  have hleA : (fun y : I ↦ W x y * f y) ≤ᵐ[volume] fun _ ↦ Abar :=
    hf.mono fun y hy ↦ (mul_le_of_le_one_left hy.1 (W.le_one x y)).trans hy.2
  calc ∫ y : I, W x y * f y
      ≤ ∫ _ : I, Abar := integral_mono_ae hint (integrable_const Abar) hleA
    _ = Abar := by simp

/-! ## Aggregate Space `Z`, Norm, and Completeness -/

/-- The aggregate box `aggregateBoxSet T Abar` of continuous paths `[0, T] → L²(I) × L²(I)`
whose coordinates are essentially bounded in absolute value by `Abar`. -/
def aggregateBoxSet (T Abar : ℝ) :
    Set C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
  {f | ∀ t : Icc (0 : ℝ) T,
    (∀ᵐ x : I, |(f t).1 x| ≤ Abar) ∧ (∀ᵐ x : I, |(f t).2 x| ≤ Abar)}

/-- Defining equality for `aggregateBoxSet`. -/
theorem aggregateBoxSet_def (T Abar : ℝ) :
    aggregateBoxSet T Abar =
      {f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) |
        ∀ t : Icc (0 : ℝ) T,
          (∀ᵐ x : I, |(f t).1 x| ≤ Abar) ∧ (∀ᵐ x : I, |(f t).2 x| ≤ Abar)} := rfl

/-- Membership characterization for `aggregateBoxSet`. -/
@[simp, grind =]
theorem mem_aggregateBoxSet_iff {T Abar : ℝ}
    {f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))} :
    f ∈ aggregateBoxSet T Abar ↔
      ∀ t : Icc (0 : ℝ) T, (∀ᵐ x : I, |(f t).1 x| ≤ Abar) ∧ (∀ᵐ x : I, |(f t).2 x| ≤ Abar) :=
  Iff.rfl

/-- The nonnegative aggregate box `nonnegAggregateBoxSet T Abar` of continuous paths
`[0, T] → L²(I) × L²(I)` taking values in `[0, Abar]` a.e. -/
def nonnegAggregateBoxSet (T Abar : ℝ) :
    Set C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
  {f | ∀ t : Icc (0 : ℝ) T,
    (∀ᵐ x : I, (f t).1 x ∈ Icc (0 : ℝ) Abar) ∧ (∀ᵐ x : I, (f t).2 x ∈ Icc (0 : ℝ) Abar)}

/-- Defining equality for `nonnegAggregateBoxSet`. -/
theorem nonnegAggregateBoxSet_def (T Abar : ℝ) :
    nonnegAggregateBoxSet T Abar =
      {f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) |
        ∀ t : Icc (0 : ℝ) T,
          (∀ᵐ x : I, (f t).1 x ∈ Icc (0 : ℝ) Abar) ∧
          (∀ᵐ x : I, (f t).2 x ∈ Icc (0 : ℝ) Abar)} := rfl

/-- Membership characterization for `nonnegAggregateBoxSet`. -/
@[simp, grind =]
theorem mem_nonnegAggregateBoxSet_iff {T Abar : ℝ}
    {f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))} :
    f ∈ nonnegAggregateBoxSet T Abar ↔
      ∀ t : Icc (0 : ℝ) T,
        (∀ᵐ x : I, (f t).1 x ∈ Icc (0 : ℝ) Abar) ∧ (∀ᵐ x : I, (f t).2 x ∈ Icc (0 : ℝ) Abar) :=
  Iff.rfl

/-- Inclusion `nonnegAggregateBoxSet T Abar ⊆ aggregateBoxSet T Abar`. -/
theorem nonnegAggregateBoxSet_subset_aggregateBoxSet (T Abar : ℝ) :
    nonnegAggregateBoxSet T Abar ⊆ aggregateBoxSet T Abar := fun _ hf t ↦
  ⟨(hf t).1.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩,
   (hf t).2.mono fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.1, hx.2], hx.2⟩⟩

/-- When `0 ≤ Abar`, the zero path lies in `nonnegAggregateBoxSet T Abar`. -/
theorem zero_mem_nonnegAggregateBoxSet (T : ℝ) {Abar : ℝ} (hA : 0 ≤ Abar) :
    (0 : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) ∈
      nonnegAggregateBoxSet T Abar := by
  intro t
  refine ⟨?_, ?_⟩
  all_goals
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx
    change ((0 : Lp ℝ 2 (volume : Measure I)) x) ∈ Icc (0 : ℝ) Abar
    rw [hx, Pi.zero_apply]
    exact ⟨le_rfl, hA⟩

/-- When `0 ≤ Abar`, the zero path lies in `aggregateBoxSet T Abar`. -/
theorem zero_mem_aggregateBoxSet (T : ℝ) {Abar : ℝ} (hA : 0 ≤ Abar) :
    (0 : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) ∈
      aggregateBoxSet T Abar :=
  nonnegAggregateBoxSet_subset_aggregateBoxSet T Abar (zero_mem_nonnegAggregateBoxSet T hA)

private lemma isClosed_lp_ae_Icc (a b : ℝ) :
    IsClosed {g : Lp ℝ 2 (volume : Measure I) | ∀ᵐ x : I, g x ∈ Icc a b} := by
  by_cases hab : a ≤ b
  · let ca : Lp ℝ 2 (volume : Measure I) := Lp.const 2 (volume : Measure I) a
    let cb : Lp ℝ 2 (volume : Measure I) := Lp.const 2 (volume : Measure I) b
    have heq : {g : Lp ℝ 2 (volume : Measure I) | ∀ᵐ x : I, g x ∈ Icc a b} =
        {g | ca ≤ g} ∩ {g | g ≤ cb} := by
      ext g
      simp only [mem_ofPred_eq, mem_inter_iff, ← Lp.coeFn_le]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · filter_upwards [h, Lp.coeFn_const (p := 2) (μ := volume) a] with x hx hca
          change ca x ≤ g x
          rw [hca]
          exact hx.1
        · filter_upwards [h, Lp.coeFn_const (p := 2) (μ := volume) b] with x hx hcb
          change g x ≤ cb x
          rw [hcb]
          exact hx.2
      · rintro ⟨h1, h2⟩
        filter_upwards [h1, h2, Lp.coeFn_const (p := 2) (μ := volume) a,
          Lp.coeFn_const (p := 2) (μ := volume) b] with x hx1 hx2 hca hcb
        have h1' : ca x ≤ g x := hx1
        have h2' : g x ≤ cb x := hx2
        rw [hca] at h1'
        rw [hcb] at h2'
        exact ⟨h1', h2'⟩
    rw [heq]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_id continuous_const)
  · have hempty : {g : Lp ℝ 2 (volume : Measure I) | ∀ᵐ x : I, g x ∈ Icc a b} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      rcases h.exists with ⟨x, hx⟩
      exact hab (hx.1.trans hx.2)
    rw [hempty]
    exact isClosed_empty

/-- `aggregateBoxSet T Abar` is a closed subset of the Banach space
`C(Icc 0 T, Lp ℝ 2 volume × Lp ℝ 2 volume)`. -/
theorem isClosed_aggregateBoxSet (T Abar : ℝ) : IsClosed (aggregateBoxSet T Abar) := by
  have heq : aggregateBoxSet T Abar =
      ⋂ t : Icc (0 : ℝ) T,
        ((fun f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) ↦
            (f t).1) ⁻¹' {g | ∀ᵐ x : I, g x ∈ Icc (-Abar) Abar}) ∩
          ((fun f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) ↦
            (f t).2) ⁻¹' {g | ∀ᵐ x : I, g x ∈ Icc (-Abar) Abar}) := by
    ext f
    simp only [mem_aggregateBoxSet_iff, mem_iInter, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      abs_le, mem_Icc]
  rw [heq]
  refine isClosed_iInter fun t ↦ IsClosed.inter ?_ ?_
  · exact (isClosed_lp_ae_Icc (-Abar) Abar).preimage
      (continuous_fst.comp (continuous_eval_const t))
  · exact (isClosed_lp_ae_Icc (-Abar) Abar).preimage
      (continuous_snd.comp (continuous_eval_const t))

/-- `nonnegAggregateBoxSet T Abar` is a closed subset of
`C(Icc 0 T, Lp ℝ 2 volume × Lp ℝ 2 volume)`. -/
theorem isClosed_nonnegAggregateBoxSet (T Abar : ℝ) :
    IsClosed (nonnegAggregateBoxSet T Abar) := by
  have heq : nonnegAggregateBoxSet T Abar =
      ⋂ t : Icc (0 : ℝ) T,
        ((fun f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) ↦
            (f t).1) ⁻¹' {g | ∀ᵐ x : I, g x ∈ Icc (0 : ℝ) Abar}) ∩
          ((fun f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) ↦
            (f t).2) ⁻¹' {g | ∀ᵐ x : I, g x ∈ Icc (0 : ℝ) Abar}) := by
    ext f
    simp only [mem_nonnegAggregateBoxSet_iff, mem_iInter, mem_inter_iff, mem_preimage,
      mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun t ↦ IsClosed.inter ?_ ?_
  · exact (isClosed_lp_ae_Icc 0 Abar).preimage (continuous_fst.comp (continuous_eval_const t))
  · exact (isClosed_lp_ae_Icc 0 Abar).preimage (continuous_snd.comp (continuous_eval_const t))

/-- `aggregateBoxSet T Abar` is convex. -/
theorem convex_aggregateBoxSet (T Abar : ℝ) : Convex ℝ (aggregateBoxSet T Abar) := by
  intro f hf g hg a b ha hb hab t
  refine ⟨?_, ?_⟩
  · filter_upwards [(hf t).1, (hg t).1,
      Lp.coeFn_add (a • (f t).1) (b • (g t).1),
      Lp.coeFn_smul a (f t).1, Lp.coeFn_smul b (g t).1] with x hfx hgx hadd hsmul1 hsmul2
    change |(a • (f t).1 + b • (g t).1) x| ≤ Abar
    rw [hadd, Pi.add_apply, hsmul1, hsmul2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * (f t).1 x + b * (g t).1 x|
        ≤ |a * (f t).1 x| + |b * (g t).1 x| := abs_add_le _ _
      _ = a * |(f t).1 x| + b * |(g t).1 x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * Abar + b * Abar :=
          add_le_add (mul_le_mul_of_nonneg_left hfx ha) (mul_le_mul_of_nonneg_left hgx hb)
      _ = Abar := by linear_combination Abar * hab
  · filter_upwards [(hf t).2, (hg t).2,
      Lp.coeFn_add (a • (f t).2) (b • (g t).2),
      Lp.coeFn_smul a (f t).2, Lp.coeFn_smul b (g t).2] with x hfx hgx hadd hsmul1 hsmul2
    change |(a • (f t).2 + b • (g t).2) x| ≤ Abar
    rw [hadd, Pi.add_apply, hsmul1, hsmul2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * (f t).2 x + b * (g t).2 x|
        ≤ |a * (f t).2 x| + |b * (g t).2 x| := abs_add_le _ _
      _ = a * |(f t).2 x| + b * |(g t).2 x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * Abar + b * Abar :=
          add_le_add (mul_le_mul_of_nonneg_left hfx ha) (mul_le_mul_of_nonneg_left hgx hb)
      _ = Abar := by linear_combination Abar * hab

/-- `nonnegAggregateBoxSet T Abar` is convex. -/
theorem convex_nonnegAggregateBoxSet (T Abar : ℝ) : Convex ℝ (nonnegAggregateBoxSet T Abar) := by
  intro f hf g hg a b ha hb hab t
  refine ⟨?_, ?_⟩
  · filter_upwards [(hf t).1, (hg t).1,
      Lp.coeFn_add (a • (f t).1) (b • (g t).1),
      Lp.coeFn_smul a (f t).1, Lp.coeFn_smul b (g t).1] with x hfx hgx hadd hsmul1 hsmul2
    change (a • (f t).1 + b • (g t).1) x ∈ Icc (0 : ℝ) Abar
    rw [hadd, Pi.add_apply, hsmul1, hsmul2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hfx.1) (mul_nonneg hb hgx.1), ?_⟩
    calc a * (f t).1 x + b * (g t).1 x
        ≤ a * Abar + b * Abar :=
          add_le_add (mul_le_mul_of_nonneg_left hfx.2 ha) (mul_le_mul_of_nonneg_left hgx.2 hb)
      _ = Abar := by linear_combination Abar * hab
  · filter_upwards [(hf t).2, (hg t).2,
      Lp.coeFn_add (a • (f t).2) (b • (g t).2),
      Lp.coeFn_smul a (f t).2, Lp.coeFn_smul b (g t).2] with x hfx hgx hadd hsmul1 hsmul2
    change (a • (f t).2 + b • (g t).2) x ∈ Icc (0 : ℝ) Abar
    rw [hadd, Pi.add_apply, hsmul1, hsmul2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hfx.1) (mul_nonneg hb hgx.1), ?_⟩
    calc a * (f t).2 x + b * (g t).2 x
        ≤ a * Abar + b * Abar :=
          add_le_add (mul_le_mul_of_nonneg_left hfx.2 ha) (mul_le_mul_of_nonneg_left hgx.2 hb)
      _ = Abar := by linear_combination Abar * hab

private lemma integral_abs_sub_le_norm_lp (g h : Lp ℝ 2 (volume : Measure I)) :
    |(∫ x : I, |g x|) - (∫ x : I, |h x|)| ≤ ‖g - h‖ := by
  have hg := integrable_abs_lp_real g
  have hh := integrable_abs_lp_real h
  have hdiff : |(∫ x : I, |g x|) - (∫ x : I, |h x|)| ≤ ∫ x : I, |g x - h x| := by
    rw [← integral_sub hg hh]
    have hsub_int : Integrable (fun x : I ↦ |g x - h x|) volume :=
      (integrable_abs_lp_real (g - h)).congr (by
        filter_upwards [Lp.coeFn_sub g h] with x hx
        rw [hx, Pi.sub_apply])
    calc |∫ x : I, (|g x| - |h x|)|
        ≤ ∫ x : I, |(|g x| - |h x|)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : I, |g x - h x| :=
          integral_mono (hg.sub hh).abs hsub_int fun x ↦ abs_abs_sub_abs_le (g x) (h x)
  have h12 : ∫ x : I, |g x - h x| ≤ ‖g - h‖ := by
    have hcongr : ∫ x : I, |g x - h x| = ∫ x : I, |(g - h) x| := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub g h] with x hx
      rw [hx, Pi.sub_apply]
    rw [hcongr]
    have he1 : eLpNorm ((g - h : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 1 volume =
        ENNReal.ofReal (∫ x : I, |(g - h) x|) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g - h)),
        ofReal_integral_eq_lintegral_ofReal (integrable_abs_lp_real (g - h))
          (.of_forall fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs]
    have he12 : eLpNorm ((g - h : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 1 volume ≤
        eLpNorm ((g - h : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 2 volume :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    rw [he1] at he12
    have hfin : eLpNorm ((g - h : Lp ℝ 2 (volume : Measure I)) : I → ℝ) 2 volume ≠ ∞ :=
      Lp.eLpNorm_ne_top _
    have htr := ENNReal.toReal_mono hfin he12
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), ← Lp.norm_def] at htr
    exact htr
  exact hdiff.trans h12

private lemma continuous_integral_abs_fst {T : ℝ}
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ ∫ x : I, |(f t).1 x|) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (continuous_fst.comp f.continuous) t ε hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  exact (integral_abs_sub_le_norm_lp (f s).1 (f t).1).trans_lt
    (by simpa [dist_eq_norm] using hcont s hs)

private lemma continuous_integral_abs_snd {T : ℝ}
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ ∫ x : I, |(f t).2 x|) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (continuous_snd.comp f.continuous) t ε hε
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  exact (integral_abs_sub_le_norm_lp (f s).2 (f t).2).trans_lt
    (by simpa [dist_eq_norm] using hcont s hs)

/-- The supremum-`L¹` aggregate norm `‖f‖_Z = sup_{t ∈ [0, T]} ∫_I (|(f t).1 x| + |(f t).2 x|) dx`
on `C(Icc 0 T, Lp ℝ 2 volume × Lp ℝ 2 volume)`. -/
def aggregateNorm (T : ℝ)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) : ℝ :=
  sSup ((fun t : Icc (0 : ℝ) T ↦ ∫ x : I, (|(f t).1 x| + |(f t).2 x|)) '' univ)

/-- Defining equality for `aggregateNorm`. -/
theorem aggregateNorm_def (T : ℝ)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateNorm T f =
      sSup ((fun t : Icc (0 : ℝ) T ↦ ∫ x : I, (|(f t).1 x| + |(f t).2 x|)) '' univ) := rfl

/-- The aggregate distance `‖f - g‖_Z` on `C(Icc 0 T, Lp ℝ 2 volume × Lp ℝ 2 volume)`. -/
def aggregateDist (T : ℝ)
    (f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) : ℝ :=
  aggregateNorm T (f - g)

/-- Defining equality for `aggregateDist`. -/
theorem aggregateDist_def (T : ℝ)
    (f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist T f g = aggregateNorm T (f - g) := rfl

private lemma continuous_aggregateIntegrand {T : ℝ}
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    Continuous (fun t : Icc (0 : ℝ) T ↦ ∫ x : I, (|(f t).1 x| + |(f t).2 x|)) := by
  have heq : (fun t : Icc (0 : ℝ) T ↦ ∫ x : I, (|(f t).1 x| + |(f t).2 x|)) =
      fun t : Icc (0 : ℝ) T ↦ (∫ x : I, |(f t).1 x|) + ∫ x : I, |(f t).2 x| :=
    funext fun t ↦ integral_add (integrable_abs_lp_real (f t).1) (integrable_abs_lp_real (f t).2)
  rw [heq]
  exact (continuous_integral_abs_fst f).add (continuous_integral_abs_snd f)

private lemma bddAbove_aggregateNorm_image {T : ℝ}
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    BddAbove ((fun t : Icc (0 : ℝ) T ↦ ∫ x : I, (|(f t).1 x| + |(f t).2 x|)) '' univ) :=
  isCompact_univ.bddAbove_image (continuous_aggregateIntegrand f).continuousOn

/-- Pointwise time slices of `∫_I (|(f t).1 x| + |(f t).2 x|) dx` are bounded by
`aggregateNorm T f`. -/
theorem integral_abs_add_le_aggregateNorm {T : ℝ}
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) T) :
    ∫ x : I, (|(f t).1 x| + |(f t).2 x|) ≤ aggregateNorm T f :=
  le_csSup (bddAbove_aggregateNorm_image f) (mem_image_of_mem _ (mem_univ t))

/-- Characterization of upper bounds on `aggregateNorm T f` for `0 ≤ T`. -/
theorem aggregateNorm_le_iff {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    {C : ℝ} :
    aggregateNorm T f ≤ C ↔
      ∀ t : Icc (0 : ℝ) T, ∫ x : I, (|(f t).1 x| + |(f t).2 x|) ≤ C := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  rw [aggregateNorm_def, csSup_le_iff (bddAbove_aggregateNorm_image f) (univ_nonempty.image _)]
  exact ⟨fun h t ↦ h _ (mem_image_of_mem _ (mem_univ t)),
    fun h _ ⟨t, _, ht⟩ ↦ ht ▸ h t⟩

/-- Nonnegativity of `aggregateNorm T f` for `0 ≤ T`. -/
theorem aggregateNorm_nonneg {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    0 ≤ aggregateNorm T f := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  exact (integral_nonneg fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (integral_abs_add_le_aggregateNorm f t₀)

/-- `aggregateNorm T 0 = 0`. -/
@[simp]
theorem aggregateNorm_zero (T : ℝ) :
    aggregateNorm T
      (0 : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) = 0 := by
  by_cases hT : 0 ≤ T
  · refine le_antisymm ((aggregateNorm_le_iff hT 0).2 fun t ↦ ?_) (aggregateNorm_nonneg hT 0)
    have h0 : (fun x : I ↦
        |((0 : C(Icc (0 : ℝ) T,
          Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) t).1 x| +
        |((0 : C(Icc (0 : ℝ) T,
          Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) t).2 x|) =ᵐ[volume]
        (0 : I → ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx
      change |((0 : Lp ℝ 2 (volume : Measure I)) x)| +
        |((0 : Lp ℝ 2 (volume : Measure I)) x)| = 0
      rw [hx, Pi.zero_apply, abs_zero, add_zero]
    rw [integral_congr_ae h0]
    simp
  · have : IsEmpty (Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
    have hem : ((fun t : Icc (0 : ℝ) T ↦
        ∫ x : I,
          (|((0 : C(Icc (0 : ℝ) T,
            Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) t).1 x| +
           |((0 : C(Icc (0 : ℝ) T,
            Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) t).2 x|)) '' univ) = ∅ :=
      image_eq_empty.mpr (eq_empty_of_isEmpty (univ : Set (Icc (0 : ℝ) T)))
    rw [aggregateNorm_def, hem, Real.sSup_empty]

/-- Definiteness of `aggregateNorm` for `0 ≤ T`: `aggregateNorm T f = 0 ↔ f = 0`. -/
@[simp]
theorem aggregateNorm_eq_zero_iff {T : ℝ} (_hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateNorm T f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ hf ▸ aggregateNorm_zero T⟩
  ext t : 1
  have hle : ∫ x : I, (|(f t).1 x| + |(f t).2 x|) ≤ 0 :=
    (integral_abs_add_le_aggregateNorm f t).trans_eq h0
  have hnn : 0 ≤ fun x : I ↦ |(f t).1 x| + |(f t).2 x| :=
    fun x ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hint : Integrable (fun x : I ↦ |(f t).1 x| + |(f t).2 x|) volume :=
    (integrable_abs_lp_real (f t).1).add (integrable_abs_lp_real (f t).2)
  have heq0 : ∫ x : I, (|(f t).1 x| + |(f t).2 x|) = 0 :=
    le_antisymm hle (integral_nonneg hnn)
  have hae : (fun x : I ↦ |(f t).1 x| + |(f t).2 x|) =ᵐ[volume] (0 : I → ℝ) :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp heq0
  have hf1 : (f t).1 = 0 := Lp.ext (by
    filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx hz
    have ha : |(f t).1 x| + |(f t).2 x| = 0 := hx
    have ha1 : |(f t).1 x| = 0 := by linarith [abs_nonneg ((f t).1 x), abs_nonneg ((f t).2 x)]
    rw [hz, Pi.zero_apply]
    exact abs_eq_zero.mp ha1)
  have hf2 : (f t).2 = 0 := Lp.ext (by
    filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx hz
    have ha : |(f t).1 x| + |(f t).2 x| = 0 := hx
    have ha2 : |(f t).2 x| = 0 := by linarith [abs_nonneg ((f t).1 x), abs_nonneg ((f t).2 x)]
    rw [hz, Pi.zero_apply]
    exact abs_eq_zero.mp ha2)
  exact Prod.ext hf1 hf2

/-- Absolute homogeneity of `aggregateNorm`: `‖c • f‖_Z = |c| * ‖f‖_Z` for `0 ≤ T`. -/
theorem aggregateNorm_smul {T : ℝ} (hT : 0 ≤ T) (c : ℝ)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateNorm T (c • f) = |c| * aggregateNorm T f := by
  have hcongr : ∀ t : Icc (0 : ℝ) T,
      ∫ x : I, (|((c • f) t).1 x| + |((c • f) t).2 x|) =
        |c| * ∫ x : I, (|(f t).1 x| + |(f t).2 x|) := fun t ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (f t).1, Lp.coeFn_smul c (f t).2] with x h1 h2
    change |((c • (f t).1) x)| + |((c • (f t).2) x)| = |c| * (|(f t).1 x| + |(f t).2 x|)
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, mul_add]
  refine le_antisymm ((aggregateNorm_le_iff hT (c • f)).2 fun t ↦ ?_) ?_
  · rw [hcongr t]
    exact mul_le_mul_of_nonneg_left (integral_abs_add_le_aggregateNorm f t) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [aggregateNorm_zero]
    · have hcpos : 0 < |c| := abs_pos.mpr hc
      rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hcpos), ← mul_assoc, inv_mul_cancel₀ hcpos.ne',
        one_mul]
      refine (aggregateNorm_le_iff hT f).2 fun t ↦ ?_
      have hle := integral_abs_add_le_aggregateNorm (c • f) t
      rw [hcongr t] at hle
      have hle2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcpos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] at hle2
      exact hle2

/-- Triangle inequality for `aggregateNorm`: `‖f + g‖_Z ≤ ‖f‖_Z + ‖g‖_Z` for `0 ≤ T`. -/
theorem aggregateNorm_add_le {T : ℝ} (hT : 0 ≤ T)
    (f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateNorm T (f + g) ≤ aggregateNorm T f + aggregateNorm T g := by
  refine (aggregateNorm_le_iff hT (f + g)).2 fun t ↦ ?_
  have hint_f : Integrable (fun x : I ↦ |(f t).1 x| + |(f t).2 x|) volume :=
    (integrable_abs_lp_real (f t).1).add (integrable_abs_lp_real (f t).2)
  have hint_g : Integrable (fun x : I ↦ |(g t).1 x| + |(g t).2 x|) volume :=
    (integrable_abs_lp_real (g t).1).add (integrable_abs_lp_real (g t).2)
  have hint_fg : Integrable (fun x : I ↦ |((f + g) t).1 x| + |((f + g) t).2 x|) volume :=
    (integrable_abs_lp_real ((f + g) t).1).add (integrable_abs_lp_real ((f + g) t).2)
  have hae : (fun x : I ↦ |((f + g) t).1 x| + |((f + g) t).2 x|) ≤ᵐ[volume]
      fun x ↦ (|(f t).1 x| + |(f t).2 x|) + (|(g t).1 x| + |(g t).2 x|) := by
    filter_upwards [Lp.coeFn_add (f t).1 (g t).1, Lp.coeFn_add (f t).2 (g t).2] with x h1 h2
    change |((f t).1 + (g t).1) x| + |((f t).2 + (g t).2) x| ≤ _
    rw [h1, h2, Pi.add_apply, Pi.add_apply]
    linarith [abs_add_le ((f t).1 x) ((g t).1 x), abs_add_le ((f t).2 x) ((g t).2 x)]
  calc ∫ x : I, (|((f + g) t).1 x| + |((f + g) t).2 x|)
      ≤ ∫ x : I, ((|(f t).1 x| + |(f t).2 x|) + (|(g t).1 x| + |(g t).2 x|)) :=
        integral_mono_ae hint_fg (hint_f.add hint_g) hae
    _ = (∫ x : I, (|(f t).1 x| + |(f t).2 x|)) + ∫ x : I, (|(g t).1 x| + |(g t).2 x|) :=
        integral_add hint_f hint_g
    _ ≤ aggregateNorm T f + aggregateNorm T g :=
        add_le_add (integral_abs_add_le_aggregateNorm f t)
          (integral_abs_add_le_aggregateNorm g t)

/-- `aggregateDist T` is nonnegative for `0 ≤ T`. -/
theorem aggregateDist_nonneg {T : ℝ} (hT : 0 ≤ T)
    (f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    0 ≤ aggregateDist T f g :=
  aggregateNorm_nonneg hT (f - g)

/-- `aggregateDist T f f = 0`. -/
@[simp]
theorem aggregateDist_self (T : ℝ)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist T f f = 0 := by
  rw [aggregateDist_def, sub_self, aggregateNorm_zero]

/-- Symmetry of `aggregateDist T` for `0 ≤ T`. -/
theorem aggregateDist_comm {T : ℝ} (hT : 0 ≤ T)
    (f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist T f g = aggregateDist T g f := by
  rw [aggregateDist_def, aggregateDist_def, show f - g = (-1 : ℝ) • (g - f) by ext t <;> simp,
    aggregateNorm_smul hT, abs_neg, abs_one, one_mul]

/-- Definiteness of `aggregateDist T` for `0 ≤ T`. -/
@[simp]
theorem aggregateDist_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    (f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist T f g = 0 ↔ f = g := by
  rw [aggregateDist_def, aggregateNorm_eq_zero_iff hT, sub_eq_zero]

/-- Triangle inequality for `aggregateDist T` for `0 ≤ T`. -/
theorem aggregateDist_triangle {T : ℝ} (hT : 0 ≤ T)
    (f g h : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist T f h ≤ aggregateDist T f g + aggregateDist T g h := by
  rw [aggregateDist_def, aggregateDist_def, aggregateDist_def,
    show f - h = (f - g) + (g - h) by abel]
  exact aggregateNorm_add_le hT (f - g) (g - h)

/-- Domination of `aggregateNorm` by the uniform `L²` norm on `C(Icc 0 T, L² × L²)`. -/
theorem aggregateNorm_le_two_mul_norm {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateNorm T f ≤ 2 * ‖f‖ := by
  refine (aggregateNorm_le_iff hT f).2 fun t ↦ ?_
  have h1 : ∫ x : I, |(f t).1 x| ≤ ‖(f t).1‖ := by
    have h := integral_abs_sub_le_norm_lp (f t).1 0
    have hz : ∫ x : I, |(0 : Lp ℝ 2 (volume : Measure I)) x| = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx
      rw [hx, Pi.zero_apply, abs_zero]
    rw [hz, sub_zero, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    exact h
  have h2 : ∫ x : I, |(f t).2 x| ≤ ‖(f t).2‖ := by
    have h := integral_abs_sub_le_norm_lp (f t).2 0
    have hz : ∫ x : I, |(0 : Lp ℝ 2 (volume : Measure I)) x| = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure I)] with x hx
      rw [hx, Pi.zero_apply, abs_zero]
    rw [hz, sub_zero, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    exact h
  have hnorm : max ‖(f t).1‖ ‖(f t).2‖ ≤ ‖f‖ := f.norm_coe_le_norm t
  rw [integral_add (integrable_abs_lp_real (f t).1) (integrable_abs_lp_real (f t).2)]
  linarith [h1.trans ((le_max_left _ _).trans hnorm), h2.trans ((le_max_right _ _).trans hnorm)]

/-! ## `L²`-`L¹` Interpolation, Lemma A.1 Closedness, and Completeness -/

/-- `L²`-`L¹` interpolation inequality on `aggregateBoxSet T Abar`: for bounded functions
`f, g ∈ aggregateBoxSet T Abar`, the squared uniform `L²` distance is controlled by `aggregateDist`.
-/
theorem norm_sub_sq_le_aggregateDist {T Abar : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ Abar)
    {f g : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hf : f ∈ aggregateBoxSet T Abar) (hg : g ∈ aggregateBoxSet T Abar) :
    ‖f - g‖ ^ 2 ≤ 2 * Abar * aggregateDist T f g := by
  have hdist : ∀ t : Icc (0 : ℝ) T, ‖(f - g) t‖ ^ 2 ≤ 2 * Abar * aggregateDist T f g := fun t ↦ by
    have hcomp : ∀ (u v : Lp ℝ 2 (volume : Measure I)),
        (∀ᵐ x : I, |u x| ≤ Abar) → (∀ᵐ x : I, |v x| ≤ Abar) →
        ‖u - v‖ ^ 2 ≤ 2 * Abar * ∫ x : I, |u x - v x| := by
      intro u v hu hv
      have hsq : ‖u - v‖ ^ 2 = ∫ x : I, ((u - v) x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (u - v), L2.inner_def]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change inner ℝ ((u - v) x) ((u - v) x) = ((u - v) x) ^ 2
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hae : (fun x : I ↦ ((u - v) x) ^ 2) ≤ᵐ[volume] fun x ↦ 2 * Abar * |u x - v x| := by
        filter_upwards [hu, hv, Lp.coeFn_sub u v] with x hux hvx hsub
        rw [hsub, Pi.sub_apply]
        have habs : |u x - v x| ≤ 2 * Abar := by
          have htri : |u x + (-v x)| ≤ |u x| + |-v x| := abs_add_le (u x) (-v x)
          rw [← sub_eq_add_neg, abs_neg] at htri
          linarith
        calc (u x - v x) ^ 2 = |u x - v x| * |u x - v x| := by rw [← sq_abs, sq]
          _ ≤ (2 * Abar) * |u x - v x| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      have hint_sq : Integrable (fun x : I ↦ ((u - v) x) ^ 2) volume := by
        have hin := L2.integrable_inner (𝕜 := ℝ) (u - v) (u - v)
        refine hin.congr (.of_forall fun x ↦ ?_)
        change inner ℝ ((u - v) x) ((u - v) x) = ((u - v) x) ^ 2
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hint_rhs : Integrable (fun x : I ↦ 2 * Abar * |u x - v x|) volume :=
        ((integrable_abs_lp_real (u - v)).congr (by
          filter_upwards [Lp.coeFn_sub u v] with x hx
          rw [hx, Pi.sub_apply])).const_mul (2 * Abar)
      calc ‖u - v‖ ^ 2
          = ∫ x : I, ((u - v) x) ^ 2 := hsq
        _ ≤ ∫ x : I, 2 * Abar * |u x - v x| := integral_mono_ae hint_sq hint_rhs hae
        _ = 2 * Abar * ∫ x : I, |u x - v x| := integral_const_mul _ _
    have h1 := hcomp (f t).1 (g t).1 (hf t).1 (hg t).1
    have h2 := hcomp (f t).2 (g t).2 (hf t).2 (hg t).2
    have hle_sum : ‖(f - g) t‖ ^ 2 ≤ ‖(f t).1 - (g t).1‖ ^ 2 + ‖(f t).2 - (g t).2‖ ^ 2 := by
      change (max ‖(f t).1 - (g t).1‖ ‖(f t).2 - (g t).2‖) ^ 2 ≤ _
      rcases le_total ‖(f t).1 - (g t).1‖ ‖(f t).2 - (g t).2‖ with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg ‖(f t).1 - (g t).1‖]
      · rw [max_eq_left h]; linarith [sq_nonneg ‖(f t).2 - (g t).2‖]
    have hadd_int : (∫ x : I, |(f t).1 x - (g t).1 x|) + ∫ x : I, |(f t).2 x - (g t).2 x| ≤
        aggregateDist T f g := by
      have hae_add : (fun x : I ↦ |((f - g) t).1 x| + |((f - g) t).2 x|) =ᵐ[volume]
          fun x ↦ |(f t).1 x - (g t).1 x| + |(f t).2 x - (g t).2 x| := by
        filter_upwards [Lp.coeFn_sub (f t).1 (g t).1,
          Lp.coeFn_sub (f t).2 (g t).2] with x hx1 hx2
        change |((f t).1 - (g t).1) x| + |((f t).2 - (g t).2) x| = _
        rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply]
      have hint1 : Integrable (fun x : I ↦ |(f t).1 x - (g t).1 x|) volume :=
        (integrable_abs_lp_real ((f t).1 - (g t).1)).congr (by
          filter_upwards [Lp.coeFn_sub (f t).1 (g t).1] with x hx
          rw [hx, Pi.sub_apply])
      have hint2 : Integrable (fun x : I ↦ |(f t).2 x - (g t).2 x|) volume :=
        (integrable_abs_lp_real ((f t).2 - (g t).2)).congr (by
          filter_upwards [Lp.coeFn_sub (f t).2 (g t).2] with x hx
          rw [hx, Pi.sub_apply])
      rw [← integral_add hint1 hint2, ← integral_congr_ae hae_add]
      exact integral_abs_add_le_aggregateNorm (f - g) t
    calc ‖(f - g) t‖ ^ 2
        ≤ ‖(f t).1 - (g t).1‖ ^ 2 + ‖(f t).2 - (g t).2‖ ^ 2 := hle_sum
      _ ≤ (2 * Abar * ∫ x : I, |(f t).1 x - (g t).1 x|) +
            (2 * Abar * ∫ x : I, |(f t).2 x - (g t).2 x|) := add_le_add h1 h2
      _ = 2 * Abar * ((∫ x : I, |(f t).1 x - (g t).1 x|) +
            ∫ x : I, |(f t).2 x - (g t).2 x|) := (mul_add _ _ _).symm
      _ ≤ 2 * Abar * aggregateDist T f g :=
          mul_le_mul_of_nonneg_left hadd_int (by linarith)
  have hbound : ‖f - g‖ ≤ Real.sqrt (2 * Abar * aggregateDist T f g) := by
    rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro t
    exact Real.le_sqrt_of_sq_le (hdist t)
  have hrhs_nn : 0 ≤ 2 * Abar * aggregateDist T f g :=
    mul_nonneg (by linarith) (aggregateDist_nonneg hT f g)
  calc ‖f - g‖ ^ 2 ≤ (Real.sqrt (2 * Abar * aggregateDist T f g)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = 2 * Abar * aggregateDist T f g := Real.sq_sqrt hrhs_nn

/-- Lemma A.1 (`closednesslemma`): `aggregateBoxSet T Abar` is sequentially closed under convergence
in `aggregateNorm T`. -/
theorem isSeqClosed_aggregateBoxSet_of_tendsto_aggregateNorm {T Abar : ℝ} (hT : 0 ≤ T)
    {fn : ℕ → C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    {f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hfn : ∀ n, fn n ∈ aggregateBoxSet T Abar)
    (htend : Tendsto (fun n ↦ aggregateNorm T (fn n - f)) atTop (𝓝 0)) :
    f ∈ aggregateBoxSet T Abar := by
  have heps_case : ∀ (g : ℕ → Lp ℝ 2 (volume : Measure I)) (g₀ : Lp ℝ 2 (volume : Measure I)),
      (∀ n, ∀ᵐ x : I, |g n x| ≤ Abar) →
      ¬ (∀ᵐ x : I, |g₀ x| ≤ Abar) →
      ∃ ε > 0, ∀ n, ε ≤ ∫ x : I, |g n x - g₀ x| := by
    intro g g₀ hg hg₀
    have hnot_le : ¬ (∀ᵐ x : I, |g₀ x| ≤ Abar) := hg₀
    have hpos_meas : ∃ k : ℕ, 0 < volume {x : I | Abar + (1 / ((k : ℝ) + 1)) ≤ |g₀ x|} := by
      by_contra hzero
      push Not at hzero
      have hnull : ∀ k : ℕ, volume {x : I | Abar + (1 / ((k : ℝ) + 1)) ≤ |g₀ x|} = 0 :=
        fun k ↦ le_antisymm (hzero k) bot_le
      have hsub : {x : I | ¬(|g₀ x| ≤ Abar)} =
          ⋃ k : ℕ, {x : I | Abar + (1 / ((k : ℝ) + 1)) ≤ |g₀ x|} := by
        ext x
        simp only [mem_ofPred_eq, not_le, mem_iUnion]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      apply hnot_le
      rw [ae_iff, hsub]
      exact measure_iUnion_null hnull
    obtain ⟨k, hk⟩ := hpos_meas
    let S : Set I := {x : I | Abar + (1 / ((k : ℝ) + 1)) ≤ |g₀ x|}
    have hSm : NullMeasurableSet S volume :=
      nullMeasurableSet_le aemeasurable_const (Lp.aestronglyMeasurable g₀).aemeasurable.norm
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hSpos : 0 < (volume S).toReal :=
      ENNReal.toReal_pos hk.ne' (measure_ne_top volume S)
    refine ⟨δ * (volume S).toReal, mul_pos hδ hSpos, fun n ↦ ?_⟩
    have hint_n : Integrable (fun x : I ↦ |g n x - g₀ x|) volume :=
      (integrable_abs_lp_real (g n - g₀)).congr (by
        filter_upwards [Lp.coeFn_sub (g n) g₀] with x hx
        rw [hx, Pi.sub_apply])
    have hind : (S.indicator fun _ ↦ δ) ≤ᵐ[volume] fun x : I ↦ |g n x - g₀ x| := by
      filter_upwards [hg n] with x hgn
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        have hlt : Abar + δ ≤ |g₀ x| := hxS
        have htri : |(|g₀ x| - |g n x|)| ≤ |g n x - g₀ x| := by
          rw [abs_sub_comm (g n x) (g₀ x)]
          exact abs_abs_sub_abs_le (g₀ x) (g n x)
        have h1 : δ ≤ |g₀ x| - |g n x| := by linarith
        exact h1.trans (le_trans (le_abs_self _) htri)
      · rw [indicator_of_notMem hxS]
        exact abs_nonneg _
    have hint_ind : Integrable (S.indicator fun _ ↦ δ) volume :=
      (integrable_const δ).indicator₀ hSm
    calc δ * (volume S).toReal
        = (volume.real S) • δ := by rw [smul_eq_mul, mul_comm, measureReal_def]
      _ = ∫ x : I, S.indicator (fun _ ↦ δ) x := by
          rw [integral_indicator₀ hSm, setIntegral_const]
      _ ≤ ∫ x : I, |g n x - g₀ x| := integral_mono_ae hint_ind hint_n hind
  by_contra hnot
  rw [mem_aggregateBoxSet_iff] at hnot
  push Not at hnot
  obtain ⟨t₀, hbad⟩ := hnot
  have hcontra : ∀ {ε : ℝ} {g₁ g₂ : ℕ → Lp ℝ 2 (volume : Measure I)}
      {u₁ u₂ : Lp ℝ 2 (volume : Measure I)}, 0 < ε →
      (∀ n, ε ≤ ∫ x : I, |g₁ n x - u₁ x| + |g₂ n x - u₂ x|) →
      (∀ n, ∫ x : I, |g₁ n x - u₁ x| + |g₂ n x - u₂ x| ≤ aggregateNorm T (fn n - f)) → False := by
    intro ε g₁ g₂ u₁ u₂ hε hlb hub
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    have hlt : aggregateNorm T (fn N - f) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (aggregateNorm_nonneg hT _)] using hN N le_rfl
    linarith [hlb N, hub N]
  have hsplit : ∀ n : ℕ,
      ∫ x : I, (|(fn n t₀).1 x - (f t₀).1 x| + |(fn n t₀).2 x - (f t₀).2 x|) ≤
        aggregateNorm T (fn n - f) := fun n ↦ by
    have hae : (fun x : I ↦ |((fn n - f) t₀).1 x| + |((fn n - f) t₀).2 x|) =ᵐ[volume]
        fun x ↦ |(fn n t₀).1 x - (f t₀).1 x| + |(fn n t₀).2 x - (f t₀).2 x| := by
      filter_upwards [Lp.coeFn_sub (fn n t₀).1 (f t₀).1,
        Lp.coeFn_sub (fn n t₀).2 (f t₀).2] with x h1 h2
      change |((fn n t₀).1 - (f t₀).1) x| + |((fn n t₀).2 - (f t₀).2) x| = _
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
    rw [← integral_congr_ae hae]
    exact integral_abs_add_le_aggregateNorm (fn n - f) t₀
  have hlb_ge : ∀ (g : ℕ → Lp ℝ 2 (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I))
      (g' : ℕ → Lp ℝ 2 (volume : Measure I)) (u' : Lp ℝ 2 (volume : Measure I)),
      (∀ n, 0 ≤ ∫ x : I, |g' n x - u' x|) →
      (∃ ε > 0, ∀ n, ε ≤ ∫ x : I, |g n x - u x|) →
      ∃ ε > 0, ∀ n, ε ≤ ∫ x : I, |g n x - u x| + |g' n x - u' x| := by
    rintro g u g' u' hnn ⟨ε, hε, hle⟩
    refine ⟨ε, hε, fun n ↦ ?_⟩
    have hint1 : Integrable (fun x : I ↦ |g n x - u x|) volume :=
      (integrable_abs_lp_real (g n - u)).congr (by
        filter_upwards [Lp.coeFn_sub (g n) u] with x hx
        rw [hx, Pi.sub_apply])
    have hint2 : Integrable (fun x : I ↦ |g' n x - u' x|) volume :=
      (integrable_abs_lp_real (g' n - u')).congr (by
        filter_upwards [Lp.coeFn_sub (g' n) u'] with x hx
        rw [hx, Pi.sub_apply])
    rw [integral_add hint1 hint2]
    linarith [hle n, hnn n]
  by_cases h1 : ∀ᵐ x : I, |(f t₀).1 x| ≤ Abar
  · have hnot2 : ¬ (∀ᵐ x : I, |(f t₀).2 x| ≤ Abar) := by
      intro h2
      have hbad2 : ∃ᵐ x : I, Abar < |(f t₀).2 x| := hbad h1
      exact hbad2 (h2.mono fun _ hx ↦ not_lt.mpr hx)
    obtain ⟨ε, hε, hle⟩ :=
      heps_case (fun n ↦ (fn n t₀).2) (f t₀).2 (fun n ↦ (hfn n t₀).2) hnot2
    have hnn : ∀ n : ℕ, 0 ≤ ∫ x : I, |(fn n t₀).1 x - (f t₀).1 x| :=
      fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    have hsub :=
      hlb_ge (fun n ↦ (fn n t₀).2) (f t₀).2 (fun n ↦ (fn n t₀).1) (f t₀).1 hnn ⟨ε, hε, hle⟩
    obtain ⟨ε', hε', hle'⟩ := hsub
    exact hcontra hε' (fun n ↦ by
      have hcomm : ∫ x : I, |(fn n t₀).1 x - (f t₀).1 x| + |(fn n t₀).2 x - (f t₀).2 x| =
          ∫ x : I, |(fn n t₀).2 x - (f t₀).2 x| + |(fn n t₀).1 x - (f t₀).1 x| :=
        integral_congr_ae (.of_forall fun _ ↦ add_comm _ _)
      rw [hcomm]; exact hle' n) hsplit
  · obtain ⟨ε, hε, hle⟩ := heps_case (fun n ↦ (fn n t₀).1) (f t₀).1 (fun n ↦ (hfn n t₀).1) h1
    have hnn : ∀ n : ℕ, 0 ≤ ∫ x : I, |(fn n t₀).2 x - (f t₀).2 x| :=
      fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    obtain ⟨ε', hε', hle'⟩ :=
      hlb_ge (fun n ↦ (fn n t₀).1) (f t₀).1 (fun n ↦ (fn n t₀).2) (f t₀).2 hnn ⟨ε, hε, hle⟩
    exact hcontra hε' hle' hsplit

/-- Sequential closedness of `nonnegAggregateBoxSet T Abar` under convergence in `aggregateNorm T`.
-/
theorem isSeqClosed_nonnegAggregateBoxSet_of_tendsto_aggregateNorm {T Abar : ℝ} (hT : 0 ≤ T)
    {fn : ℕ → C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    {f : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hfn : ∀ n, fn n ∈ nonnegAggregateBoxSet T Abar)
    (htend : Tendsto (fun n ↦ aggregateNorm T (fn n - f)) atTop (𝓝 0)) :
    f ∈ nonnegAggregateBoxSet T Abar := by
  have hbox : f ∈ aggregateBoxSet T Abar :=
    isSeqClosed_aggregateBoxSet_of_tendsto_aggregateNorm hT
      (fun n ↦ nonnegAggregateBoxSet_subset_aggregateBoxSet T Abar (hfn n)) htend
  intro t
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hpos : ∃ k : ℕ, 0 < volume {x : I | (f t).1 x ≤ -(1 / ((k : ℝ) + 1))} := by
      by_contra hzero
      push Not at hzero
      have hnull : ∀ k : ℕ, volume {x : I | (f t).1 x ≤ -(1 / ((k : ℝ) + 1))} = 0 :=
        fun k ↦ le_antisymm (hzero k) bot_le
      have hsub : {x : I | ¬((f t).1 x ∈ Icc (0 : ℝ) Abar)} =
          ({x : I | ¬(0 ≤ (f t).1 x)} ∪ {x : I | ¬((f t).1 x ≤ Abar)}) := by
        ext x
        simp only [mem_ofPred_eq, mem_Icc, not_and, mem_union, not_le]
        exact ⟨fun h ↦ lt_or_ge ((f t).1 x) 0 |>.imp_right (fun hx ↦ h hx),
          fun h hx ↦ h.elim (fun hn ↦ absurd hx (not_le_of_gt hn)) id⟩
      have hneg_sub : {x : I | ¬(0 ≤ (f t).1 x)} =
          ⋃ k : ℕ, {x : I | (f t).1 x ≤ -(1 / ((k : ℝ) + 1))} := by
        ext x
        simp only [mem_ofPred_eq, not_le, mem_iUnion]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hae_le : ∀ᵐ x : I, (f t).1 x ≤ Abar :=
        ((hbox t).1).mono fun _ hx ↦ (abs_le.mp hx).2
      apply hnot
      rw [ae_iff, hsub]
      refine measure_union_null ?_ (ae_iff.mp hae_le)
      rw [hneg_sub]
      exact measure_iUnion_null hnull
    obtain ⟨k, hk⟩ := hpos
    let S : Set I := {x : I | (f t).1 x ≤ -(1 / ((k : ℝ) + 1))}
    have hSm : NullMeasurableSet S volume :=
      nullMeasurableSet_le (Lp.aestronglyMeasurable (f t).1).aemeasurable aemeasurable_const
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hSpos : 0 < (volume S).toReal := ENNReal.toReal_pos hk.ne' (measure_ne_top volume S)
    have hε : 0 < δ * (volume S).toReal := mul_pos hδ hSpos
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ * (volume S).toReal) hε
    have hlt : aggregateNorm T (fn N - f) < δ * (volume S).toReal := by
      simpa [Real.dist_eq, abs_of_nonneg (aggregateNorm_nonneg hT _)] using hN N le_rfl
    have hind : (S.indicator fun _ ↦ δ) ≤ᵐ[volume] fun x : I ↦ |(fn N t).1 x - (f t).1 x| := by
      filter_upwards [(hfn N t).1] with x hNx
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        have hfx : (f t).1 x ≤ -δ := hxS
        have h1 : δ ≤ (fn N t).1 x - (f t).1 x := by linarith [hNx.1]
        exact h1.trans (le_abs_self _)
      · rw [indicator_of_notMem hxS]; exact abs_nonneg _
    have hint1 : Integrable (fun x : I ↦ |(fn N t).1 x - (f t).1 x|) volume :=
      (integrable_abs_lp_real ((fn N t).1 - (f t).1)).congr (by
        filter_upwards [Lp.coeFn_sub (fn N t).1 (f t).1] with x hx
        rw [hx, Pi.sub_apply])
    have hint2 : Integrable (fun x : I ↦ |(fn N t).2 x - (f t).2 x|) volume :=
      (integrable_abs_lp_real ((fn N t).2 - (f t).2)).congr (by
        filter_upwards [Lp.coeFn_sub (fn N t).2 (f t).2] with x hx
        rw [hx, Pi.sub_apply])
    have hle1 : δ * (volume S).toReal ≤ ∫ x : I, |(fn N t).1 x - (f t).1 x| := by
      calc δ * (volume S).toReal
          = (volume.real S) • δ := by rw [smul_eq_mul, mul_comm, measureReal_def]
        _ = ∫ x : I, S.indicator (fun _ ↦ δ) x := by
            rw [integral_indicator₀ hSm, setIntegral_const]
        _ ≤ ∫ x : I, |(fn N t).1 x - (f t).1 x| :=
            integral_mono_ae ((integrable_const δ).indicator₀ hSm) hint1 hind
    have hle2 : ∫ x : I, |(fn N t).1 x - (f t).1 x| ≤ aggregateNorm T (fn N - f) := by
      have hae : (fun x : I ↦ |((fn N - f) t).1 x| + |((fn N - f) t).2 x|) =ᵐ[volume]
          fun x ↦ |(fn N t).1 x - (f t).1 x| + |(fn N t).2 x - (f t).2 x| := by
        filter_upwards [Lp.coeFn_sub (fn N t).1 (f t).1,
          Lp.coeFn_sub (fn N t).2 (f t).2] with x h1 h2
        change |((fn N t).1 - (f t).1) x| + |((fn N t).2 - (f t).2) x| = _
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
      have hnn2 : 0 ≤ ∫ x : I, |(fn N t).2 x - (f t).2 x| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      calc ∫ x : I, |(fn N t).1 x - (f t).1 x|
          ≤ (∫ x : I, |(fn N t).1 x - (f t).1 x|) + ∫ x : I, |(fn N t).2 x - (f t).2 x| :=
            le_add_of_nonneg_right hnn2
        _ = ∫ x : I, (|(fn N t).1 x - (f t).1 x| + |(fn N t).2 x - (f t).2 x|) :=
            (integral_add hint1 hint2).symm
        _ = ∫ x : I, (|((fn N - f) t).1 x| + |((fn N - f) t).2 x|) :=
            (integral_congr_ae hae).symm
        _ ≤ aggregateNorm T (fn N - f) := integral_abs_add_le_aggregateNorm (fn N - f) t
    linarith
  · by_contra hnot
    have hpos : ∃ k : ℕ, 0 < volume {x : I | (f t).2 x ≤ -(1 / ((k : ℝ) + 1))} := by
      by_contra hzero
      push Not at hzero
      have hnull : ∀ k : ℕ, volume {x : I | (f t).2 x ≤ -(1 / ((k : ℝ) + 1))} = 0 :=
        fun k ↦ le_antisymm (hzero k) bot_le
      have hsub : {x : I | ¬((f t).2 x ∈ Icc (0 : ℝ) Abar)} =
          ({x : I | ¬(0 ≤ (f t).2 x)} ∪ {x : I | ¬((f t).2 x ≤ Abar)}) := by
        ext x
        simp only [mem_ofPred_eq, mem_Icc, not_and, mem_union, not_le]
        exact ⟨fun h ↦ lt_or_ge ((f t).2 x) 0 |>.imp_right (fun hx ↦ h hx),
          fun h hx ↦ h.elim (fun hn ↦ absurd hx (not_le_of_gt hn)) id⟩
      have hneg_sub : {x : I | ¬(0 ≤ (f t).2 x)} =
          ⋃ k : ℕ, {x : I | (f t).2 x ≤ -(1 / ((k : ℝ) + 1))} := by
        ext x
        simp only [mem_ofPred_eq, not_le, mem_iUnion]
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
          exact ⟨k, by linarith⟩
        · rintro ⟨k, hk⟩
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hae_le : ∀ᵐ x : I, (f t).2 x ≤ Abar :=
        ((hbox t).2).mono fun _ hx ↦ (abs_le.mp hx).2
      apply hnot
      rw [ae_iff, hsub]
      refine measure_union_null ?_ (ae_iff.mp hae_le)
      rw [hneg_sub]
      exact measure_iUnion_null hnull
    obtain ⟨k, hk⟩ := hpos
    let S : Set I := {x : I | (f t).2 x ≤ -(1 / ((k : ℝ) + 1))}
    have hSm : NullMeasurableSet S volume :=
      nullMeasurableSet_le (Lp.aestronglyMeasurable (f t).2).aemeasurable aemeasurable_const
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hSpos : 0 < (volume S).toReal := ENNReal.toReal_pos hk.ne' (measure_ne_top volume S)
    have hε : 0 < δ * (volume S).toReal := mul_pos hδ hSpos
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ * (volume S).toReal) hε
    have hlt : aggregateNorm T (fn N - f) < δ * (volume S).toReal := by
      simpa [Real.dist_eq, abs_of_nonneg (aggregateNorm_nonneg hT _)] using hN N le_rfl
    have hind : (S.indicator fun _ ↦ δ) ≤ᵐ[volume] fun x : I ↦ |(fn N t).2 x - (f t).2 x| := by
      filter_upwards [(hfn N t).2] with x hNx
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        have hfx : (f t).2 x ≤ -δ := hxS
        have h1 : δ ≤ (fn N t).2 x - (f t).2 x := by linarith [hNx.1]
        exact h1.trans (le_abs_self _)
      · rw [indicator_of_notMem hxS]; exact abs_nonneg _
    have hint1 : Integrable (fun x : I ↦ |(fn N t).1 x - (f t).1 x|) volume :=
      (integrable_abs_lp_real ((fn N t).1 - (f t).1)).congr (by
        filter_upwards [Lp.coeFn_sub (fn N t).1 (f t).1] with x hx
        rw [hx, Pi.sub_apply])
    have hint2 : Integrable (fun x : I ↦ |(fn N t).2 x - (f t).2 x|) volume :=
      (integrable_abs_lp_real ((fn N t).2 - (f t).2)).congr (by
        filter_upwards [Lp.coeFn_sub (fn N t).2 (f t).2] with x hx
        rw [hx, Pi.sub_apply])
    have hle1 : δ * (volume S).toReal ≤ ∫ x : I, |(fn N t).2 x - (f t).2 x| := by
      calc δ * (volume S).toReal
          = (volume.real S) • δ := by rw [smul_eq_mul, mul_comm, measureReal_def]
        _ = ∫ x : I, S.indicator (fun _ ↦ δ) x := by
            rw [integral_indicator₀ hSm, setIntegral_const]
        _ ≤ ∫ x : I, |(fn N t).2 x - (f t).2 x| :=
            integral_mono_ae ((integrable_const δ).indicator₀ hSm) hint2 hind
    have hle2 : ∫ x : I, |(fn N t).2 x - (f t).2 x| ≤ aggregateNorm T (fn N - f) := by
      have hae : (fun x : I ↦ |((fn N - f) t).1 x| + |((fn N - f) t).2 x|) =ᵐ[volume]
          fun x ↦ |(fn N t).1 x - (f t).1 x| + |(fn N t).2 x - (f t).2 x| := by
        filter_upwards [Lp.coeFn_sub (fn N t).1 (f t).1,
          Lp.coeFn_sub (fn N t).2 (f t).2] with x h1 h2
        change |((fn N t).1 - (f t).1) x| + |((fn N t).2 - (f t).2) x| = _
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
      have hnn1 : 0 ≤ ∫ x : I, |(fn N t).1 x - (f t).1 x| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      calc ∫ x : I, |(fn N t).2 x - (f t).2 x|
          ≤ (∫ x : I, |(fn N t).1 x - (f t).1 x|) + ∫ x : I, |(fn N t).2 x - (f t).2 x| :=
            le_add_of_nonneg_left hnn1
        _ = ∫ x : I, (|(fn N t).1 x - (f t).1 x| + |(fn N t).2 x - (f t).2 x|) :=
            (integral_add hint1 hint2).symm
        _ = ∫ x : I, (|((fn N - f) t).1 x| + |((fn N - f) t).2 x|) :=
            (integral_congr_ae hae).symm
        _ ≤ aggregateNorm T (fn N - f) := integral_abs_add_le_aggregateNorm (fn N - f) t
    linarith

/-- Completeness of `aggregateBoxSet T Abar` under `aggregateDist T`: every sequence in
`aggregateBoxSet T Abar` that is Cauchy in `aggregateDist T` converges in `aggregateDist T` to a
unique limit in `aggregateBoxSet T Abar`. -/
theorem existsUnique_limit_of_cauchy_aggregateDist {T Abar : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ Abar)
    {fn : ℕ → C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hfn : ∀ n, fn n ∈ aggregateBoxSet T Abar)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, aggregateDist T (fn m) (fn n) < ε) :
    ∃! f, f ∈ aggregateBoxSet T Abar ∧
      Tendsto (fun n ↦ aggregateDist T (fn n) f) atTop (𝓝 0) := by
  have hnorm_cauchy : CauchySeq fn := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε ^ 2 / (2 * Abar + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := hcauchy δ hδ
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_lt : aggregateDist T (fn m) (fn n) < δ := hN m hm n hn
    have hsq := norm_sub_sq_le_aggregateDist hT hA (hfn m) (hfn n)
    have hlt_sq : ‖fn m - fn n‖ ^ 2 < ε ^ 2 := by
      have hlt_rhs : 2 * Abar * aggregateDist T (fn m) (fn n) < ε ^ 2 := by
        have h2 : (2 * Abar + 1) * δ = ε ^ 2 := by dsimp [δ]; field_simp
        rcases eq_or_lt_of_le hA with rfl | hApos
        · simp only [mul_zero, zero_mul]
          positivity
        · have h1' : 2 * Abar * aggregateDist T (fn m) (fn n) < 2 * Abar * δ :=
            mul_lt_mul_of_pos_left hdist_lt (by linarith)
          have h2' : 2 * Abar * δ ≤ (2 * Abar + 1) * δ :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
          linarith
      exact hsq.trans_lt hlt_rhs
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq
  let equiv := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) T)
    (Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))
  have hcauchy_b : CauchySeq (fun n ↦ equiv (fn n)) :=
    equiv.isometry.uniformContinuous.comp_cauchySeq hnorm_cauchy
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete hcauchy_b
  let f₀ := equiv.symm g₀
  have hf₀_tend : Tendsto fn atTop (𝓝 f₀) := by
    have h1 : Tendsto (fun n ↦ equiv.symm (equiv (fn n))) atTop (𝓝 (equiv.symm g₀)) :=
      equiv.symm.continuous.continuousAt.tendsto.comp hg₀
    simpa [f₀] using h1
  have hf₀_box : f₀ ∈ aggregateBoxSet T Abar :=
    (isClosed_aggregateBoxSet T Abar).mem_of_tendsto hf₀_tend (Eventually.of_forall hfn)
  have hf₀_dist : Tendsto (fun n ↦ aggregateDist T (fn n) f₀) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf₀_tend (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : dist (fn n) f₀ < ε / 2 := hN n hn
    rw [dist_eq_norm] at hdn
    have hle : aggregateDist T (fn n) f₀ ≤ 2 * ‖fn n - f₀‖ :=
      aggregateNorm_le_two_mul_norm hT (fn n - f₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (aggregateDist_nonneg hT (fn n) f₀)]
    linarith
  refine ⟨f₀, ⟨hf₀_box, hf₀_dist⟩, fun f' ⟨_, hf'_dist⟩ ↦ ?_⟩
  have hzero : aggregateDist T f' f₀ = 0 := by
    refine le_antisymm ?_ (aggregateDist_nonneg hT f' f₀)
    have hadd_t : Tendsto (fun n ↦ aggregateDist T (fn n) f' + aggregateDist T (fn n) f₀)
        atTop (𝓝 (0 + 0)) := hf'_dist.add hf₀_dist
    rw [add_zero] at hadd_t
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hadd_t fun n ↦ ?_
    calc aggregateDist T f' f₀
        ≤ aggregateDist T f' (fn n) + aggregateDist T (fn n) f₀ :=
          aggregateDist_triangle hT f' (fn n) f₀
      _ = aggregateDist T (fn n) f' + aggregateDist T (fn n) f₀ := by
          rw [aggregateDist_comm hT f' (fn n)]
  exact (aggregateDist_eq_zero_iff hT f' f₀).mp hzero

/-- Subtype carrying the complete metric space of `[0, Abar]`-bounded nonnegative aggregate paths
equipped with `aggregateDist T`. -/
structure NonnegAggregateSpace (T Abar : ℝ) where
  /-- Underlying continuous curve `[0, T] → L²(I) × L²(I)`. -/
  toContinuousMap : C(Icc (0 : ℝ) T, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))
  /-- Membership in `nonnegAggregateBoxSet T Abar`. -/
  mem_box : toContinuousMap ∈ nonnegAggregateBoxSet T Abar

namespace NonnegAggregateSpace

@[ext]
theorem ext {T Abar : ℝ} {f g : NonnegAggregateSpace T Abar}
    (h : f.toContinuousMap = g.toContinuousMap) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- Metric space structure on `NonnegAggregateSpace T Abar` induced by `aggregateDist T`. -/
@[instance_reducible]
noncomputable def instMetricSpace {T Abar : ℝ} (hT : 0 ≤ T) :
    MetricSpace (NonnegAggregateSpace T Abar) where
  dist f g := aggregateDist T f.toContinuousMap g.toContinuousMap
  dist_self f := aggregateDist_self T f.toContinuousMap
  dist_comm f g := aggregateDist_comm hT f.toContinuousMap g.toContinuousMap
  dist_triangle f g h :=
    aggregateDist_triangle hT f.toContinuousMap g.toContinuousMap h.toContinuousMap
  eq_of_dist_eq_zero h := ext ((aggregateDist_eq_zero_iff hT _ _).mp h)

/-- Completeness of `NonnegAggregateSpace T Abar` under `instMetricSpace hT` when `0 ≤ T` and
`0 ≤ Abar`. -/
theorem completeSpace {T Abar : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ Abar) :
    @CompleteSpace (NonnegAggregateSpace T Abar)
      (@PseudoEMetricSpace.toUniformSpace _
        (@PseudoMetricSpace.toPseudoEMetricSpace _
          (@MetricSpace.toPseudoMetricSpace _ (instMetricSpace hT)))) := by
  let inst : MetricSpace (NonnegAggregateSpace T Abar) := instMetricSpace (Abar := Abar) hT
  have : MetricSpace (NonnegAggregateSpace T Abar) := inst
  refine @Metric.complete_of_cauchySeq_tendsto (NonnegAggregateSpace T Abar)
    inst.toPseudoMetricSpace fun u hu ↦ ?_
  have hcu : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      aggregateDist T (u m).toContinuousMap (u n).toContinuousMap < ε :=
    (@Metric.cauchySeq_iff (NonnegAggregateSpace T Abar) ℕ
      inst.toPseudoMetricSpace _ _ u).mp hu
  obtain ⟨f₀, ⟨_, hf₀_tend⟩, -⟩ := existsUnique_limit_of_cauchy_aggregateDist hT hA
    (fun n ↦ nonnegAggregateBoxSet_subset_aggregateBoxSet T Abar (u n).mem_box) hcu
  have hf₀_nonneg : f₀ ∈ nonnegAggregateBoxSet T Abar :=
    isSeqClosed_nonnegAggregateBoxSet_of_tendsto_aggregateNorm hT (fun n ↦ (u n).mem_box)
      (by simpa only [aggregateDist_def] using hf₀_tend)
  refine ⟨⟨f₀, hf₀_nonneg⟩, (@Metric.tendsto_atTop (NonnegAggregateSpace T Abar) ℕ
      inst.toPseudoMetricSpace _ _ u ⟨f₀, hf₀_nonneg⟩).mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf₀_tend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  change aggregateDist T (u n).toContinuousMap f₀ < ε
  simpa [Real.dist_eq, abs_of_nonneg (aggregateDist_nonneg hT _ _)] using hN n hn

end NonnegAggregateSpace

end Papers.arxiv_2503_09107

