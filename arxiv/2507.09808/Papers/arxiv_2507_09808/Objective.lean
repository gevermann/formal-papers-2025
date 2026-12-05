module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09808.Preliminaries
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
import PaperLib.MeasureTheory.Measure.PolishFiniteMeasure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# OHCA Objective, Death-Rate Stieltjes Measure, and Problem Regularity

Formalization of Section 1.1 (problem setup and equivalent objective representations) and
Section 4 / Appendix A (restricted formulation, convexity, weak* compactness, and solution
existence) of Di Yu, Shane G. Henderson, and Raghu Pasupathy, "Frank-Wolfe Recursions for the
Emergency Response Problem on Measure Spaces" (`arXiv:2507.09808v1`, `CC BY 4.0`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `DeathFunction`, `waalewijnDeathFunction`: continuous, strictly increasing, strictly concave
  death-probability functions on `[0, ∞)`, instantiated on the empirical OHCA survival curve.
- `DeathFunction.stieltjes`, `DeathFunction.measure`, `DeathFunction.inv`: associated finite
  Stieltjes Borel measure on `[0, ∞)` and quantile inverse function.
- `ohcaObjective`, `ohcaIncidentBallObjective`, `ohcaObjective_eq_quantile`: expected death
  probability functional and its quantile integral representation.
- `restrictedMeasure`, `restrictedMeasure_eq_map_euclidProj`,
  `ohcaObjective_restrictedMeasure_le`, `ohcaObjective_isMinOn_univ_of_isMinOn_closedConvexHull`:
  sufficiency of restricting volunteer measures to `closedConvexHull ℝ S` and transfer to `(P₀)`.
- `feasibleFiniteMeasures`, `isCompact_feasibleFiniteMeasures`,
  `isSeqCompact_feasibleFiniteMeasures`: convexity and weak* (sequential) compactness of the
  restricted feasible set.
- `ohcaObjective_convexCombMeasure_le`, `ohcaObjective_le_liminf_of_tendsto`,
  `exists_optimal_ohcaObjective`, `exists_optimal_ohcaObjective_univ`: convexity, weak* lower
  semicontinuity, and attainment of an optimal volunteer measure for both `(P)` and `(P₀)`.

## Source correspondence

- Section 1.1 (Problem Setup and `\label{obj}`):
  `DeathFunction`, `waalewijnDeathFunction`, `ohcaObjective`, `ohcaIncidentBallObjective`,
  `ohcaObjective_eq_quantile`, `ohcaObjective_eq_intervalIntegral`.
- Section 4 & Appendix A:
  `restrictedMeasure_mem_fixedMassMeasures`, `ohcaObjective_restrictedMeasure_le`,
  `ohcaIncidentBallObjective_restrictedMeasure_le`,
  `ohcaObjective_isMinOn_univ_of_isMinOn_closedConvexHull`,
  `fixedMassMeasures_closedConvexHull_convex`,
  `isCompact_feasibleFiniteMeasures`, `isSeqCompact_feasibleFiniteMeasures`,
  `ohcaObjective_convexCombMeasure_le`, `exists_optimal_ohcaObjective`,
  `exists_optimal_ohcaObjective_univ`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2507_09808

/-! ### Section 1.1: Death-Rate Functions and Stieltjes Measure -/

/-- A continuous death-probability curve `β : ℝ → ℝ`, constant on `(-∞, 0]`, strictly increasing
and strictly concave on `[0, ∞)`, and taking values in `[0, 1]`. -/
@[ext]
structure DeathFunction where
  /-- Underlying function `t ↦ β(t)`. -/
  toFun : ℝ → ℝ
  /-- Continuity on `ℝ`. -/
  continuous : Continuous toFun
  /-- Constant baseline on `(-∞, 0]`. -/
  const_nonpos : ∀ t ≤ 0, toFun t = toFun 0
  /-- Strictly increasing on `[0, ∞)`. -/
  strictMonoOn : StrictMonoOn toFun (Ici 0)
  /-- Strictly concave on `[0, ∞)`. -/
  strictConcaveOn : StrictConcaveOn ℝ (Ici 0) toFun
  /-- Nonnegative at `0`. -/
  nonneg_zero : 0 ≤ toFun 0
  /-- Bounded above by `1` on `[0, ∞)`. -/
  le_one : ∀ t ≥ 0, toFun t ≤ 1

/-- Coercion of a `DeathFunction` to its underlying real function `ℝ → ℝ`. -/
instance instCoeFunDeathFunction : CoeFun DeathFunction (fun _ ↦ ℝ → ℝ) where
  coe β := β.toFun

namespace DeathFunction

theorem monotone (β : DeathFunction) : Monotone β := by
  intro s t hst
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [β.const_nonpos s (hst.trans ht0), β.const_nonpos t ht0]
  · rcases le_or_gt s 0 with hs0 | hs0
    · rw [β.const_nonpos s hs0]
      exact β.strictMonoOn.monotoneOn (mem_Ici.mpr le_rfl) ht0.le ht0.le
    · exact β.strictMonoOn.monotoneOn hs0.le ht0.le hst

theorem nonneg (β : DeathFunction) (t : ℝ) : 0 ≤ β t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [β.const_nonpos t ht0]
    exact β.nonneg_zero
  · exact β.nonneg_zero.trans (β.monotone ht0.le)

theorem le_one_all (β : DeathFunction) (t : ℝ) : β t ≤ 1 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [β.const_nonpos t ht0]
    exact β.le_one 0 le_rfl
  · exact β.le_one t ht0.le

/-- The Stieltjes function associated with a `DeathFunction`. -/
@[expose] noncomputable def stieltjes (β : DeathFunction) : StieltjesFunction ℝ where
  toFun := β
  mono' := β.monotone
  right_continuous' _ := β.continuous.continuousAt.continuousWithinAt

@[simp]
theorem stieltjes_apply (β : DeathFunction) (t : ℝ) : β.stieltjes t = β t := rfl

/-- The finite limit `lim_{t → ∞} β(t) = sup_t β(t) ∈ [0, 1]`. -/
noncomputable def limitAtTop (β : DeathFunction) : ℝ :=
  ⨆ t : ℝ, β t

theorem bddAbove_range (β : DeathFunction) : BddAbove (range β) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact β.le_one_all t⟩

theorem tendsto_atTop (β : DeathFunction) : Tendsto β atTop (𝓝 β.limitAtTop) :=
  tendsto_atTop_ciSup β.monotone β.bddAbove_range

theorem le_limitAtTop (β : DeathFunction) (t : ℝ) : β t ≤ β.limitAtTop :=
  le_ciSup β.bddAbove_range t

theorem lt_limitAtTop {β : DeathFunction} {t : ℝ} (ht : 0 ≤ t) : β t < β.limitAtTop :=
  lt_of_lt_of_le (β.strictMonoOn (mem_Ici.mpr ht) (mem_Ici.mpr (by linarith)) (by linarith))
    (β.le_limitAtTop (t + 1))

theorem limitAtTop_le_one (β : DeathFunction) : β.limitAtTop ≤ 1 :=
  ciSup_le β.le_one_all

theorem zero_lt_limitAtTop_sub (β : DeathFunction) : 0 < β.limitAtTop - β 0 :=
  sub_pos.mpr (β.lt_limitAtTop le_rfl)

theorem limitAtTop_sub_le_one (β : DeathFunction) : β.limitAtTop - β 0 ≤ 1 := by
  linarith [β.nonneg_zero, β.limitAtTop_le_one]

/-- The Borel Stieltjes measure `dβ(t)` restricted to `[0, ∞)`. -/
noncomputable def measure (β : DeathFunction) : Measure ℝ :=
  β.stieltjes.measure.restrict (Ici 0)

theorem leftLim_stieltjes (β : DeathFunction) (t : ℝ) :
    Function.leftLim β.stieltjes t = β t := by
  change Function.leftLim β t = β t
  exact (β.continuous.continuousAt (x := t)).continuousWithinAt.leftLim_eq

@[simp]
theorem measure_singleton (β : DeathFunction) (t : ℝ) : β.measure {t} = 0 := by
  have hs : β.stieltjes.measure {t} = 0 := by
    rw [StieltjesFunction.measure_singleton, stieltjes_apply, β.leftLim_stieltjes, sub_self,
      ENNReal.ofReal_zero]
  exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq hs)

theorem measure_Icc (β : DeathFunction) {a b : ℝ} (ha : 0 ≤ a) :
    β.measure (Icc a b) = ENNReal.ofReal (β b - β a) := by
  rw [measure, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (fun _ (hx : _ ∈ Icc a b) ↦ ha.trans hx.1),
    StieltjesFunction.measure_Icc, β.leftLim_stieltjes]
  rfl

theorem measure_Ico (β : DeathFunction) {a b : ℝ} (ha : 0 ≤ a) :
    β.measure (Ico a b) = ENNReal.ofReal (β b - β a) := by
  rw [measure, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (fun _ (hx : _ ∈ Ico a b) ↦ ha.trans hx.1),
    StieltjesFunction.measure_Ico, β.leftLim_stieltjes, β.leftLim_stieltjes]

theorem measure_Ici (β : DeathFunction) {a : ℝ} (ha : 0 ≤ a) :
    β.measure (Ici a) = ENNReal.ofReal (β.limitAtTop - β a) := by
  rw [measure, Measure.restrict_apply measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ici.mpr ha),
    StieltjesFunction.measure_Ici β.stieltjes β.tendsto_atTop a,
    β.leftLim_stieltjes]

@[simp]
theorem measure_univ (β : DeathFunction) :
    β.measure univ = ENNReal.ofReal (β.limitAtTop - β 0) := by
  rw [measure, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    StieltjesFunction.measure_Ici β.stieltjes β.tendsto_atTop 0,
    β.leftLim_stieltjes]

/-- The Stieltjes death-rate measure `β.measure` on `[0, ∞)` is a finite Borel measure. -/
instance instIsFiniteMeasureMeasure (β : DeathFunction) : IsFiniteMeasure β.measure :=
  ⟨by rw [β.measure_univ]; exact ENNReal.ofReal_lt_top⟩

@[simp]
theorem measureReal_univ (β : DeathFunction) :
    β.measure.real univ = β.limitAtTop - β 0 := by
  rw [Measure.real, β.measure_univ, ENNReal.toReal_ofReal β.zero_lt_limitAtTop_sub.le]

theorem measureReal_univ_pos (β : DeathFunction) : 0 < β.measure.real univ := by
  rw [β.measureReal_univ]
  exact β.zero_lt_limitAtTop_sub

theorem measureReal_univ_le_one (β : DeathFunction) : β.measure.real univ ≤ 1 := by
  rw [β.measureReal_univ]
  exact β.limitAtTop_sub_le_one

theorem measure_Iic (β : DeathFunction) {a : ℝ} :
    β.measure (Iic a) = if 0 ≤ a then ENNReal.ofReal (β a - β 0) else 0 := by
  split_ifs with ha
  · rw [measure, Measure.restrict_apply measurableSet_Iic,
      show Iic a ∩ Ici 0 = Icc 0 a by ext x; simp [and_comm],
      StieltjesFunction.measure_Icc, β.leftLim_stieltjes]
    rfl
  · have hdisj : Disjoint (Iic a) (Ici 0) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ ha (hx2.trans hx1)
    rw [measure, Measure.restrict_apply measurableSet_Iic, hdisj.inter_eq, measure_empty]

/-- Quantile inverse `β⁻¹(u) := inf {t ≥ 0 | u ≤ β(t)}`. -/
noncomputable def inv (β : DeathFunction) (u : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ u ≤ β t}

theorem inv_nonneg (β : DeathFunction) (u : ℝ) : 0 ≤ β.inv u :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

theorem inv_mem_of_lt_limitAtTop {β : DeathFunction} {u : ℝ} (hu : u < β.limitAtTop) :
    0 ≤ β.inv u ∧ u ≤ β (β.inv u) := by
  have hne : {t : ℝ | 0 ≤ t ∧ u ≤ β t}.Nonempty := by
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hu
    refine ⟨max t 0, le_max_right t 0, ?_⟩
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [max_eq_right ht0]
      exact (β.const_nonpos t ht0 ▸ ht).le
    · rw [max_eq_left ht0.le]
      exact ht.le
  have hcl : IsClosed {t : ℝ | 0 ≤ t ∧ u ≤ β t} :=
    isClosed_Ici.inter (isClosed_Ici.preimage β.continuous)
  exact hcl.csInf_mem hne ⟨0, fun _ ht ↦ ht.1⟩

theorem apply_inv_eq {β : DeathFunction} {u : ℝ} (hu0 : β 0 < u) (hu1 : u < β.limitAtTop) :
    β (β.inv u) = u := by
  obtain ⟨h0, hle⟩ := β.inv_mem_of_lt_limitAtTop hu1
  refine le_antisymm ?_ hle
  by_contra hlt
  push Not at hlt
  have hpos : 0 < β.inv u := by
    refine lt_of_le_of_ne h0 ?_
    intro hzero
    rw [← hzero] at hle
    linarith
  have hivt := intermediate_value_Icc h0 β.continuous.continuousOn ⟨hu0.le, hlt.le⟩
  obtain ⟨t, htIcc, hteq⟩ := hivt
  have hts : β.inv u ≤ t := csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨htIcc.1, hteq.symm.le⟩
  have hteq2 : t = β.inv u := le_antisymm htIcc.2 hts
  rw [hteq2] at hteq
  linarith

theorem inv_le_iff_le {β : DeathFunction} {u a : ℝ} (hu0 : β 0 < u) (hu1 : u < β.limitAtTop)
    (ha : 0 ≤ a) : β.inv u ≤ a ↔ u ≤ β a := by
  constructor
  · intro hle
    rw [← β.apply_inv_eq hu0 hu1]
    exact β.monotone hle
  · intro hle
    exact csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨ha, hle⟩

theorem inv_eq_zero_of_le {β : DeathFunction} {u : ℝ} (hu : u ≤ β 0) : β.inv u = 0 := by
  have hset : {t : ℝ | 0 ≤ t ∧ u ≤ β t} = Ici 0 := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici, and_iff_left_iff_imp]
    intro ht
    exact hu.trans (β.monotone ht)
  rw [inv, hset, csInf_Ici]

theorem inv_eq_zero_of_ge {β : DeathFunction} {u : ℝ} (hu : β.limitAtTop ≤ u) : β.inv u = 0 := by
  have hset : {t : ℝ | 0 ≤ t ∧ u ≤ β t} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro ht
    exact (β.lt_limitAtTop ht).trans_le hu
  rw [inv, hset, Real.sInf_empty]

theorem preimage_inv_Iic (β : DeathFunction) (a : ℝ) :
    β.inv ⁻¹' Iic a = if 0 ≤ a then Iic (β a) ∪ Ici β.limitAtTop else ∅ := by
  split_ifs with ha
  · ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_Ici]
    constructor
    · intro hle
      by_cases hu0 : u ≤ β 0
      · left; exact hu0.trans (β.monotone ha)
      · by_cases hu1 : β.limitAtTop ≤ u
        · right; exact hu1
        · left
          push Not at hu0 hu1
          exact (β.inv_le_iff_le hu0 hu1 ha).mp hle
    · rintro (hle | hge)
      · by_cases hu0 : u ≤ β 0
        · rw [β.inv_eq_zero_of_le hu0]; exact ha
        · push Not at hu0
          have hu1 : u < β.limitAtTop := hle.trans_lt (β.lt_limitAtTop ha)
          exact (β.inv_le_iff_le hu0 hu1 ha).mpr hle
      · rw [β.inv_eq_zero_of_ge hge]; exact ha
  · ext u
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le (not_le.mp ha) (β.inv_nonneg u)

@[fun_prop]
theorem measurable_inv (β : DeathFunction) : Measurable β.inv := by
  refine measurable_of_Iic fun a ↦ ?_
  rw [β.preimage_inv_Iic a]
  split_ifs
  · exact measurableSet_Iic.union measurableSet_Ici
  · exact MeasurableSet.empty

/-- Pushforward of Lebesgue measure on `(β(0), lim_{t→∞} β(t))` by `β.inv` equals `β.measure`. -/
theorem map_inv_volume_Ioo_eq_measure (β : DeathFunction) :
    (volume.restrict (Ioo (β 0) β.limitAtTop)).map β.inv = β.measure := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (β 0) β.limitAtTop)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hfin_map : IsFiniteMeasure ((volume.restrict (Ioo (β 0) β.limitAtTop)).map β.inv) :=
    Measure.isFiniteMeasure_map (volume.restrict (Ioo (β 0) β.limitAtTop)) β.inv
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply β.measurable_inv measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage β.measurable_inv),
    β.preimage_inv_Iic a, β.measure_Iic]
  split_ifs with ha
  · have hinter : (Iic (β a) ∪ Ici β.limitAtTop) ∩ Ioo (β 0) β.limitAtTop =
        Ioc (β 0) (β a) := by
      ext u
      simp only [mem_inter_iff, mem_union, mem_Iic, mem_Ici, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hle | hge, hu0, hu1⟩
        · exact ⟨hu0, hle⟩
        · linarith
      · rintro ⟨hu0, hle⟩
        exact ⟨Or.inl hle, hu0, hle.trans_lt (β.lt_limitAtTop ha)⟩
    rw [hinter, Real.volume_Ioc]
  · rw [empty_inter, measure_empty]

end DeathFunction

/-- The empirical OHCA death-rate curve `β(t) = 1 - (1 + exp(0.679 + 0.262 t))⁻¹` for `t ≥ 0`
(extended constantly to `(-∞, 0]`). -/
noncomputable def waalewijnDeathFunction : DeathFunction where
  toFun t := 1 - (1 + Real.exp (0.679 + 0.262 * max t 0))⁻¹
  continuous := by
    refine continuous_const.sub (Continuous.inv₀ ?_ fun t ↦ (by positivity :
      (1 : ℝ) + Real.exp (0.679 + 0.262 * max t 0) ≠ 0))
    exact continuous_const.add (Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))))
  const_nonpos t ht := by rw [max_eq_right ht, max_self]
  strictMonoOn s hs t ht hst := by
    rw [mem_Ici] at hs ht
    dsimp only
    rw [max_eq_left hs, max_eq_left ht]
    have hlt : 0.679 + 0.262 * s < 0.679 + 0.262 * t := by linarith
    have hexp : 1 + Real.exp (0.679 + 0.262 * s) < 1 + Real.exp (0.679 + 0.262 * t) :=
      add_lt_add_right (Real.exp_lt_exp.mpr hlt) 1
    have hinv : (1 + Real.exp (0.679 + 0.262 * t))⁻¹ <
        (1 + Real.exp (0.679 + 0.262 * s))⁻¹ :=
      inv_strictAnti₀ (by positivity) hexp
    linarith
  strictConcaveOn := by
    let g : ℝ → ℝ := fun t ↦ 1 - (1 + Real.exp (0.679 + 0.262 * t))⁻¹
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        (0.262 * Real.exp (0.679 + 0.262 * t) /
          (1 + Real.exp (0.679 + 0.262 * t)) ^ 2) t := by
      intro t
      have hlin : HasDerivAt (fun r : ℝ ↦ 0.679 + 0.262 * r) 0.262 t := by
        simpa using (((hasDerivAt_id t).const_mul (0.262 : ℝ)).const_add (0.679 : ℝ)).congr_deriv
          (by ring)
      have hexp : HasDerivAt (fun r : ℝ ↦ 1 + Real.exp (0.679 + 0.262 * r))
          (Real.exp (0.679 + 0.262 * t) * 0.262) t :=
        (hlin.exp).const_add 1
      have hne : 1 + Real.exp (0.679 + 0.262 * t) ≠ 0 := by positivity
      have hinv : HasDerivAt (fun r : ℝ ↦ (1 + Real.exp (0.679 + 0.262 * r))⁻¹)
          (-(Real.exp (0.679 + 0.262 * t) * 0.262) /
            (1 + Real.exp (0.679 + 0.262 * t)) ^ 2) t :=
        hexp.inv hne
      refine (hinv.const_sub 1).congr_deriv ?_
      ring
    have hg_cont : Continuous g := by
      refine continuous_const.sub (Continuous.inv₀ ?_ fun t ↦ (by positivity :
        (1 : ℝ) + Real.exp (0.679 + 0.262 * t) ≠ 0))
      exact continuous_const.add (Real.continuous_exp.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
    have h_anti : StrictAntiOn (deriv g) (interior (Ici (0 : ℝ))) := by
      rw [interior_Ici]
      intro s hs t ht hst
      rw [mem_Ioi] at hs ht
      rw [(hg_deriv s).deriv, (hg_deriv t).deriv]
      let u₁ : ℝ := Real.exp (0.679 + 0.262 * s)
      let u₂ : ℝ := Real.exp (0.679 + 0.262 * t)
      have hu₁ : 1 < u₁ := Real.one_lt_exp_iff.mpr (by linarith)
      have hu₂ : 1 < u₂ := Real.one_lt_exp_iff.mpr (by linarith)
      have hu₁₂ : u₁ < u₂ := Real.exp_lt_exp.mpr (by linarith)
      have hd1 : 0 < (1 + u₁) ^ 2 := by positivity
      have hd2 : 0 < (1 + u₂) ^ 2 := by positivity
      rw [div_lt_div_iff₀ hd2 hd1]
      have hfac : u₁ * (1 + u₂) ^ 2 - u₂ * (1 + u₁) ^ 2 = (u₂ - u₁) * (u₁ * u₂ - 1) := by ring
      have hpos1 : 0 < u₂ - u₁ := sub_pos.mpr hu₁₂
      have hpos2 : 0 < u₁ * u₂ - 1 := by nlinarith
      have hpos : 0 < 0.262 * ((u₂ - u₁) * (u₁ * u₂ - 1)) := by positivity
      change 0.262 * u₂ * (1 + u₁) ^ 2 < 0.262 * u₁ * (1 + u₂) ^ 2
      linarith
    have hg_sc := h_anti.strictConcaveOn_of_deriv (convex_Ici 0) hg_cont.continuousOn
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    have hy0 : 0 ≤ y := mem_Ici.mp hy
    have hcomb0 : 0 ≤ a • x + b • y := add_nonneg (mul_nonneg ha.le hx0) (mul_nonneg hb.le hy0)
    have hres := hg_sc.2 hx hy hxy ha hb hab
    change a • (1 - (1 + Real.exp (0.679 + 0.262 * x))⁻¹) +
        b • (1 - (1 + Real.exp (0.679 + 0.262 * y))⁻¹) <
        1 - (1 + Real.exp (0.679 + 0.262 * (a • x + b • y)))⁻¹ at hres
    change a • (1 - (1 + Real.exp (0.679 + 0.262 * max x 0))⁻¹) +
        b • (1 - (1 + Real.exp (0.679 + 0.262 * max y 0))⁻¹) <
        1 - (1 + Real.exp (0.679 + 0.262 * max (a • x + b • y) 0))⁻¹
    rwa [max_eq_left hx0, max_eq_left hy0, max_eq_left hcomb0]
  nonneg_zero := by
    have hpos : 0 < Real.exp (0.679 + 0.262 * max (0 : ℝ) 0) := Real.exp_pos _
    have hle : (1 + Real.exp (0.679 + 0.262 * max (0 : ℝ) 0))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    linarith
  le_one t _ := by
    have hpos : 0 < (1 + Real.exp (0.679 + 0.262 * max t 0))⁻¹ := by positivity
    linarith

@[simp]
theorem waalewijnDeathFunction_apply (t : ℝ) :
    waalewijnDeathFunction t = 1 - (1 + Real.exp (0.679 + 0.262 * max t 0))⁻¹ := by rfl

theorem waalewijnDeathFunction_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    waalewijnDeathFunction t = 1 - (1 + Real.exp (0.679 + 0.262 * t))⁻¹ := by
  rw [waalewijnDeathFunction_apply, max_eq_left ht]

theorem tendsto_waalewijnDeathFunction :
    Tendsto waalewijnDeathFunction atTop (𝓝 1) := by
  have harg : Tendsto (fun t : ℝ ↦ 0.679 + 0.262 * max t 0) atTop atTop := by
    have hlin : Tendsto (fun t : ℝ ↦ 0.679 + 0.262 * t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 0.679
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 0.262))
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_left ht]
  have hexp : Tendsto (fun t : ℝ ↦ 1 + Real.exp (0.679 + 0.262 * max t 0)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp harg)
  have hinv : Tendsto (fun t : ℝ ↦ (1 + Real.exp (0.679 + 0.262 * max t 0))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp
  have hsub : Tendsto (fun t : ℝ ↦ 1 - (1 + Real.exp (0.679 + 0.262 * max t 0))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  exact hsub

theorem waalewijnDeathFunction_limitAtTop :
    waalewijnDeathFunction.limitAtTop = 1 :=
  tendsto_nhds_unique waalewijnDeathFunction.tendsto_atTop tendsto_waalewijnDeathFunction

/-! ### Section 1.1: OHCA Objective Functional and Equivalent Representations -/

/-- Expected death probability objective
`J(μ) := ∫_{y ∈ S} ∫₀^∞ exp(- μ(closedBall y t)) dβ(t) dη(y)` for volunteer intensity `μ`. -/
@[expose] noncomputable def ohcaObjective (S : Set Plane2) (η : Measure Plane2)
    (β : DeathFunction) (μ : Measure Plane2) : ℝ :=
  ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η

/-- Equivalent objective using incident-intersected balls `B̄(y, t) := closedBall y t ∩ S`. -/
@[expose] noncomputable def ohcaIncidentBallObjective (S : Set Plane2) (η : Measure Plane2)
    (β : DeathFunction) (μ : Measure Plane2) : ℝ :=
  ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t ∩ S)) ∂β.measure) ∂η

theorem ohcaObjective_def (S : Set Plane2) (η : Measure Plane2) (β : DeathFunction)
    (μ : Measure Plane2) :
    ohcaObjective S η β μ =
      ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η := rfl

theorem ohcaIncidentBallObjective_def (S : Set Plane2) (η : Measure Plane2) (β : DeathFunction)
    (μ : Measure Plane2) :
    ohcaIncidentBallObjective S η β μ =
      ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t ∩ S)) ∂β.measure) ∂η := rfl

/-- When `μ` is supported on `S` (`μ Sᶜ = 0`), the full-ball and incident-ball OHCA objectives
coincide identically. -/
theorem ohcaIncidentBallObjective_eq_ohcaObjective {S : Set Plane2} (η : Measure Plane2)
    (β : DeathFunction) {μ : Measure Plane2} (hμ : μ Sᶜ = 0) :
    ohcaIncidentBallObjective S η β μ = ohcaObjective S η β μ := by
  have heq : ∀ y t, μ.real (Metric.closedBall y t ∩ S) = μ.real (Metric.closedBall y t) := by
    intro y t
    have h1 : μ (Metric.closedBall y t ∩ S) ≤ μ (Metric.closedBall y t) :=
      measure_mono inter_subset_left
    have h2 : μ (Metric.closedBall y t) ≤ μ (Metric.closedBall y t ∩ S) := by
      calc μ (Metric.closedBall y t)
          ≤ μ ((Metric.closedBall y t ∩ S) ∪ Sᶜ) :=
            measure_mono fun z hz ↦ by
              by_cases hzS : z ∈ S
              · exact Or.inl ⟨hz, hzS⟩
              · exact Or.inr hzS
        _ ≤ μ (Metric.closedBall y t ∩ S) + μ Sᶜ := measure_union_le _ _
        _ = μ (Metric.closedBall y t ∩ S) := by rw [hμ, add_zero]
    rw [Measure.real, Measure.real, le_antisymm h1 h2]
  simp only [ohcaIncidentBallObjective, ohcaObjective, heq]

theorem measurable_measure_closedBall (μ : Measure Plane2) [SFinite μ] :
    Measurable (fun q : Plane2 × ℝ ↦ μ (Metric.closedBall q.1 q.2)) := by
  let K : Set ((Plane2 × ℝ) × Plane2) := {p | dist p.2 p.1.1 ≤ p.1.2}
  have hKcl : IsClosed K := by
    refine isClosed_le ?_ ?_
    · exact continuous_snd.dist (continuous_fst.comp continuous_fst)
    · exact continuous_snd.comp continuous_fst
  have hKmeas : Measurable (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hKcl.measurableSet
  have hlint : Measurable (fun q : Plane2 × ℝ ↦
      ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, x) ∂μ) :=
    hKmeas.lintegral_prod_right'
  have hfun_eq : (fun q : Plane2 × ℝ ↦ μ (Metric.closedBall q.1 q.2)) =
      fun q : Plane2 × ℝ ↦ ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, x) ∂μ := by
    ext ⟨y, t⟩
    have heq : (fun x ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y, t), x)) =
        (Metric.closedBall y t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      simp [K, Metric.mem_closedBall, Set.indicator]
    rw [heq, lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul]
  rw [hfun_eq]
  exact hlint

theorem measurable_exp_neg_measureReal_closedBall (μ : Measure Plane2) [SFinite μ] :
    Measurable (fun q : Plane2 × ℝ ↦ Real.exp (- μ.real (Metric.closedBall q.1 q.2))) := by
  have hm := (measurable_measure_closedBall μ).ennreal_toReal
  exact (Real.continuous_exp.comp continuous_neg).measurable.comp hm

theorem integrable_exp_neg_measureReal_closedBall (β : DeathFunction) (μ : Measure Plane2)
    (y : Plane2) :
    Integrable (fun t : ℝ ↦ Real.exp (- μ.real (Metric.closedBall y t))) β.measure := by
  have hmono : Monotone (fun t : ℝ ↦ μ (Metric.closedBall y t)) :=
    fun _ _ hst ↦ measure_mono (Metric.closedBall_subset_closedBall hst)
  have hmeas : Measurable (fun t : ℝ ↦ Real.exp (- μ.real (Metric.closedBall y t))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp hmono.measurable.ennreal_toReal
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr measureReal_nonneg

theorem stronglyMeasurable_inner_ohcaObjective (β : DeathFunction) (μ : Measure Plane2)
    [SFinite μ] :
    StronglyMeasurable (fun y : Plane2 ↦
      ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) :=
  (measurable_exp_neg_measureReal_closedBall μ).stronglyMeasurable.integral_prod_right'

private lemma integral_exp_neg_le_one (β : DeathFunction) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) (hfi : Integrable (fun t ↦ Real.exp (-f t)) β.measure) :
    ∫ t, Real.exp (-f t) ∂β.measure ≤ 1 := by
  have hbd : ∫ t, Real.exp (-f t) ∂β.measure ≤ ∫ _ : ℝ, (1 : ℝ) ∂β.measure := by
    refine integral_mono hfi (integrable_const 1) fun t ↦ ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hf t)
  rw [integral_const, smul_eq_mul, mul_one] at hbd
  exact hbd.trans β.measureReal_univ_le_one

theorem integrableOn_inner_ohcaObjective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) (μ : Measure Plane2) [SFinite μ] :
    IntegrableOn (fun y : Plane2 ↦
      ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) S η := by
  refine Integrable.of_bound (stronglyMeasurable_inner_ohcaObjective β μ).aestronglyMeasurable
    1 (Eventually.of_forall fun y ↦ ?_)
  have hinn := integrable_exp_neg_measureReal_closedBall β μ y
  have hnn : 0 ≤ ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hle1 : ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure ≤ 1 :=
    integral_exp_neg_le_one β (fun _ ↦ measureReal_nonneg) hinn
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle1

theorem inner_ohcaObjective_nonneg (β : DeathFunction) (μ : Measure Plane2) (y : Plane2) :
    0 ≤ ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

theorem inner_ohcaObjective_le_one (β : DeathFunction) (μ : Measure Plane2) (y : Plane2) :
    ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure ≤ 1 :=
  integral_exp_neg_le_one β (fun _ ↦ measureReal_nonneg)
    (integrable_exp_neg_measureReal_closedBall β μ y)

theorem ohcaObjective_nonneg (S : Set Plane2) (η : Measure Plane2) (β : DeathFunction)
    (μ : Measure Plane2) : 0 ≤ ohcaObjective S η β μ :=
  integral_nonneg fun _ ↦ inner_ohcaObjective_nonneg β μ _

theorem ohcaObjective_le_measureReal (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) (μ : Measure Plane2) [SFinite μ] :
    ohcaObjective S η β μ ≤ η.real S := by
  have hint : Integrable (fun y : Plane2 ↦
      ∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) (η.restrict S) :=
    integrableOn_inner_ohcaObjective S η β μ
  have hle : ∫ y in S, (∫ t, Real.exp (- μ.real (Metric.closedBall y t)) ∂β.measure) ∂η ≤
      ∫ _ in S, (1 : ℝ) ∂η :=
    integral_mono hint (integrable_const 1) (inner_ohcaObjective_le_one β μ)
  rw [setIntegral_const, smul_eq_mul, mul_one] at hle
  exact hle

/-- Quantile / inverse-death integral representation of `ohcaObjective`:
`J(μ) = ∫_{y ∈ S} ∫_{u ∈ (β(0), lim_{t→∞} β(t))} exp(- μ(closedBall y (β⁻¹(u)))) du dη(y)`. -/
theorem ohcaObjective_eq_quantile (S : Set Plane2) (η : Measure Plane2) (β : DeathFunction)
    (μ : Measure Plane2) :
    ohcaObjective S η β μ =
      ∫ y in S, (∫ u in Ioo (β 0) β.limitAtTop,
        Real.exp (- μ.real (Metric.closedBall y (β.inv u))) ∂volume) ∂η := by
  simp only [ohcaObjective]
  congr 1
  ext y
  rw [← β.map_inv_volume_Ioo_eq_measure, integral_map β.measurable_inv.aemeasurable]
  have hmono : Monotone (fun t : ℝ ↦ μ (Metric.closedBall y t)) :=
    fun _ _ hst ↦ measure_mono (Metric.closedBall_subset_closedBall hst)
  exact ((Real.continuous_exp.comp continuous_neg).measurable.comp
    hmono.measurable.ennreal_toReal).aestronglyMeasurable

/-- When `β(0) = 0` and `lim_{t → ∞} β(t) = 1`, the inner quantile integral equals the interval
integral `∫ u in 0..1, exp(- μ(closedBall y (β⁻¹(u))))`. -/
theorem ohcaObjective_eq_intervalIntegral (S : Set Plane2) (η : Measure Plane2)
    (β : DeathFunction) (h0 : β 0 = 0) (h1 : β.limitAtTop = 1) (μ : Measure Plane2) :
    ohcaObjective S η β μ =
      ∫ y in S, (∫ u in (0 : ℝ)..1,
        Real.exp (- μ.real (Metric.closedBall y (β.inv u)))) ∂η := by
  rw [ohcaObjective_eq_quantile, h0, h1]
  congr 1
  ext y
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-! ### Section 4: Closed Convex Hull and Restricted Problem Sufficiency -/

/-- Canonical closed convex hull `cvx(S) := _root_.closedConvexHull ℝ S` in `ℝ²`. -/
abbrev closedConvexHull (S : Set Plane2) : Set Plane2 :=
  _root_.closedConvexHull ℝ S

theorem subset_closedConvexHull (S : Set Plane2) : S ⊆ closedConvexHull S :=
  _root_.subset_closedConvexHull (𝕜 := ℝ) (E := Plane2) (s := S)

theorem isClosed_closedConvexHull (S : Set Plane2) : IsClosed (closedConvexHull S) :=
  _root_.isClosed_closedConvexHull (𝕜 := ℝ) (E := Plane2) (s := S)

theorem convex_closedConvexHull (S : Set Plane2) : Convex ℝ (closedConvexHull S) :=
  _root_.convex_closedConvexHull (𝕜 := ℝ) (E := Plane2) (s := S)

theorem closedConvexHull_nonempty {S : Set Plane2} (hS : S.Nonempty) :
    (closedConvexHull S).Nonempty :=
  hS.mono (subset_closedConvexHull S)

theorem closedConvexHull_eq_convexHull_of_isCompact {S : Set Plane2} (hS : IsCompact S) :
    closedConvexHull S = convexHull ℝ S := by
  rw [closedConvexHull, _root_.closedConvexHull_eq_closure_convexHull]
  exact (IsCompact.convexHull (𝕜 := ℝ) hS).isClosed.closure_eq

theorem isCompact_closedConvexHull {S : Set Plane2} (hS : IsCompact S) :
    IsCompact (closedConvexHull S) := by
  rw [closedConvexHull_eq_convexHull_of_isCompact hS]
  exact IsCompact.convexHull (𝕜 := ℝ) hS

/-- The restricted volunteer measure `ν̃` on `cvx(S)` defined by
`ν̃(A) = ν(A ∩ int(cvx(S))) + ν(Π⁻¹_{cvx(S)}(A ∩ ∂(cvx(S))))`. -/
noncomputable def restrictedMeasure (S : Set Plane2) (ν : Measure Plane2) : Measure Plane2 :=
  let C := closedConvexHull S
  ν.restrict (interior C) + (ν.map (euclidProj C)).restrict (frontier C)

private lemma measurable_euclidProj_closedConvexHull {S : Set Plane2} (hS : S.Nonempty) :
    Measurable (euclidProj (closedConvexHull S)) :=
  measurable_euclidProj (closedConvexHull_nonempty hS) (isClosed_closedConvexHull S)
    (convex_closedConvexHull S)

theorem restrictedMeasure_apply {S : Set Plane2} (hS : S.Nonempty) (ν : Measure Plane2)
    {A : Set Plane2} (hA : MeasurableSet A) :
    restrictedMeasure S ν A =
      ν (A ∩ interior (closedConvexHull S)) +
        ν (euclidProj (closedConvexHull S) ⁻¹' (A ∩ frontier (closedConvexHull S))) := by
  let C := closedConvexHull S
  have hproj := measurable_euclidProj_closedConvexHull hS
  simp only [restrictedMeasure, FunLike.coe_add, Pi.add_apply]
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    Measure.map_apply hproj (hA.inter measurableSet_frontier)]

private lemma euclidProj_closedConvexHull_mem {S : Set Plane2} (hS : S.Nonempty) (x : Plane2) :
    euclidProj (closedConvexHull S) x ∈ closedConvexHull S :=
  euclidProj_mem (closedConvexHull_nonempty hS) (isClosed_closedConvexHull S)
    (convex_closedConvexHull S) x

private lemma euclidProj_closedConvexHull_eq_self {S : Set Plane2} (hS : S.Nonempty)
    {x : Plane2} (hx : x ∈ closedConvexHull S) :
    euclidProj (closedConvexHull S) x = x :=
  euclidProj_eq_self (closedConvexHull_nonempty hS) (isClosed_closedConvexHull S)
    (convex_closedConvexHull S) hx

private lemma norm_euclidProj_closedConvexHull_sub_le {S : Set Plane2} (hS : S.Nonempty)
    (x y : Plane2) :
    ‖euclidProj (closedConvexHull S) x - euclidProj (closedConvexHull S) y‖ ≤ ‖x - y‖ :=
  norm_euclidProj_sub_le (closedConvexHull_nonempty hS) (isClosed_closedConvexHull S)
    (convex_closedConvexHull S) x y

/-- On nonempty `S`, `restrictedMeasure S ν` coincides with `ν.map (euclidProj (cvx S))`. -/
theorem restrictedMeasure_eq_map_euclidProj {S : Set Plane2} (hS : S.Nonempty)
    (ν : Measure Plane2) :
    restrictedMeasure S ν = ν.map (euclidProj (closedConvexHull S)) := by
  let C := closedConvexHull S
  have hcl := isClosed_closedConvexHull S
  have hproj := measurable_euclidProj_closedConvexHull hS
  ext A hA
  rw [restrictedMeasure_apply hS ν hA, Measure.map_apply hproj hA]
  have hcompl_null : ν (euclidProj C ⁻¹' (A ∩ Cᶜ)) = 0 := by
    have hemp : euclidProj C ⁻¹' (A ∩ Cᶜ) = ∅ := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro _
      exact euclidProj_closedConvexHull_mem hS x
    rw [hemp, measure_empty]
  have hsplit_C : A = (A ∩ C) ∪ (A ∩ Cᶜ) := by
    ext x; simp
  have hC_split : A ∩ C = (A ∩ interior C) ∪ (A ∩ frontier C) := by
    have hCf : C = interior C ∪ frontier C := by
      rw [hcl.frontier_eq, union_sdiff_cancel interior_subset]
    ext x
    simp only [mem_inter_iff, mem_union]
    constructor
    · rintro ⟨hxA, hxC⟩
      have hxCf : x ∈ interior C ∪ frontier C := hCf ▸ hxC
      rcases hxCf with hxi | hxf
      · exact Or.inl ⟨hxA, hxi⟩
      · exact Or.inr ⟨hxA, hxf⟩
    · rintro (⟨hxA, hxi⟩ | ⟨hxA, hxf⟩)
      · exact ⟨hxA, interior_subset hxi⟩
      · exact ⟨hxA, (hcl.frontier_eq ▸ hxf).1⟩
  have hC_disj : Disjoint (A ∩ interior C) (A ∩ frontier C) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (hcl.frontier_eq ▸ hx2.2).2 hx1.2
  have hpre_int : euclidProj C ⁻¹' (A ∩ interior C) = A ∩ interior C := by
    ext x
    simp only [mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨hxA, hxi⟩
      have hxC : x ∈ C := by
        by_contra hxnot
        have hxf := euclidProj_mem_frontier_of_notMem (closedConvexHull_nonempty hS)
          hcl (convex_closedConvexHull S) hxnot
        exact (hcl.frontier_eq ▸ hxf).2 hxi
      rw [euclidProj_closedConvexHull_eq_self hS hxC] at hxA hxi
      exact ⟨hxA, hxi⟩
    · rintro ⟨hxA, hxi⟩
      rw [euclidProj_closedConvexHull_eq_self hS (interior_subset hxi)]
      exact ⟨hxA, hxi⟩
  have hpre_split : euclidProj C ⁻¹' A =
      (euclidProj C ⁻¹' (A ∩ interior C)) ∪
        (euclidProj C ⁻¹' (A ∩ frontier C)) ∪
        (euclidProj C ⁻¹' (A ∩ Cᶜ)) := by
    calc euclidProj C ⁻¹' A
        = euclidProj C ⁻¹' ((A ∩ C) ∪ (A ∩ Cᶜ)) := by rw [← hsplit_C]
      _ = (euclidProj C ⁻¹' (A ∩ C)) ∪ (euclidProj C ⁻¹' (A ∩ Cᶜ)) := preimage_union
      _ = ((euclidProj C ⁻¹' (A ∩ interior C)) ∪ (euclidProj C ⁻¹' (A ∩ frontier C))) ∪
            (euclidProj C ⁻¹' (A ∩ Cᶜ)) := by rw [hC_split, preimage_union]
  have hdisj_compl : Disjoint
      (euclidProj C ⁻¹' (A ∩ interior C) ∪ euclidProj C ⁻¹' (A ∩ frontier C))
      (euclidProj C ⁻¹' (A ∩ Cᶜ)) := by
    refine Set.disjoint_left.mpr fun x _ hx2 ↦ ?_
    exact hx2.2 (euclidProj_closedConvexHull_mem hS x)
  have hm_fr : MeasurableSet (euclidProj C ⁻¹' (A ∩ frontier C)) :=
    (hA.inter measurableSet_frontier).preimage hproj
  have hm_compl : MeasurableSet (euclidProj C ⁻¹' (A ∩ Cᶜ)) :=
    (hA.inter hcl.isOpen_compl.measurableSet).preimage hproj
  rw [hpre_split, measure_union hdisj_compl hm_compl,
    measure_union (hC_disj.preimage (euclidProj C)) hm_fr, hcompl_null, add_zero, hpre_int]

/-- Feasibility of the restricted volunteer measure:
`restrictedMeasure S ν ∈ fixedMassMeasures (closedConvexHull S) b` whenever
`ν ∈ fixedMassMeasures univ b` and `S.Nonempty`. -/
theorem restrictedMeasure_mem_fixedMassMeasures {S : Set Plane2} (hS : S.Nonempty) {b : ℝ}
    {ν : Measure Plane2} (hν : ν ∈ fixedMassMeasures univ b) :
    restrictedMeasure S ν ∈ fixedMassMeasures (closedConvexHull S) b := by
  let C := closedConvexHull S
  have hproj := measurable_euclidProj_closedConvexHull hS
  have : IsFiniteMeasure ν := hν.1
  rw [restrictedMeasure_eq_map_euclidProj hS ν]
  refine ⟨Measure.isFiniteMeasure_map ν (euclidProj C), ?_, ?_⟩
  · rw [Measure.map_apply hproj (isClosed_closedConvexHull S).isOpen_compl.measurableSet]
    have hemp : euclidProj C ⁻¹' Cᶜ = ∅ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact euclidProj_closedConvexHull_mem hS x
    rw [hemp, measure_empty]
  · rw [Measure.real, Measure.map_apply hproj MeasurableSet.univ, preimage_univ]
    exact hν.2.2

theorem measure_closedBall_le_restrictedMeasure {S : Set Plane2} (hS : S.Nonempty)
    (ν : Measure Plane2) {y : Plane2} (hy : y ∈ closedConvexHull S) (t : ℝ) :
    ν (Metric.closedBall y t) ≤ restrictedMeasure S ν (Metric.closedBall y t) := by
  let C := closedConvexHull S
  have hproj := measurable_euclidProj_closedConvexHull hS
  rw [restrictedMeasure_eq_map_euclidProj hS ν,
    Measure.map_apply hproj measurableSet_closedBall]
  refine measure_mono fun x hx ↦ ?_
  rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  calc ‖euclidProj C x - y‖
      = ‖euclidProj C x - euclidProj C y‖ := by rw [euclidProj_closedConvexHull_eq_self hS hy]
    _ ≤ ‖x - y‖ := norm_euclidProj_closedConvexHull_sub_le hS x y
    _ ≤ t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx

/-- Projecting any finite volunteer measure `ν` onto `closedConvexHull S` does not increase
`ohcaObjective S η β`. -/
theorem ohcaObjective_restrictedMeasure_le {S : Set Plane2} (hS : S.Nonempty)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {ν : Measure Plane2}
    [IsFiniteMeasure ν] :
    ohcaObjective S η β (restrictedMeasure S ν) ≤ ohcaObjective S η β ν := by
  have hfin_r : IsFiniteMeasure (restrictedMeasure S ν) := by
    rw [restrictedMeasure_eq_map_euclidProj hS ν]
    exact Measure.isFiniteMeasure_map ν (euclidProj (closedConvexHull S))
  have hr_int := integrableOn_inner_ohcaObjective S η β (restrictedMeasure S ν)
  have hν_int := integrableOn_inner_ohcaObjective S η β ν
  have hle_C : ∀ y ∈ closedConvexHull S,
      (∫ t, Real.exp (- (restrictedMeasure S ν).real (Metric.closedBall y t)) ∂β.measure) ≤
        (∫ t, Real.exp (- ν.real (Metric.closedBall y t)) ∂β.measure) := by
    intro y hyC
    refine integral_mono (integrable_exp_neg_measureReal_closedBall β _ y)
      (integrable_exp_neg_measureReal_closedBall β ν y) fun t ↦ ?_
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hmono := measure_closedBall_le_restrictedMeasure hS ν hyC t
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hmono
  have hae_C : ∀ᵐ y ∂(η.restrict (closedConvexHull S)),
      (∫ t, Real.exp (- (restrictedMeasure S ν).real (Metric.closedBall y t)) ∂β.measure) ≤
        (∫ t, Real.exp (- ν.real (Metric.closedBall y t)) ∂β.measure) := by
    filter_upwards [ae_restrict_mem (isClosed_closedConvexHull S).measurableSet] with y hyC
    exact hle_C y hyC
  have hae_S : ∀ᵐ y ∂(η.restrict S),
      (∫ t, Real.exp (- (restrictedMeasure S ν).real (Metric.closedBall y t)) ∂β.measure) ≤
        (∫ t, Real.exp (- ν.real (Metric.closedBall y t)) ∂β.measure) :=
    ae_mono (Measure.restrict_mono (subset_closedConvexHull S) le_rfl) hae_C
  exact integral_mono_ae hr_int hν_int hae_S

theorem measurable_measure_closedBall_inter (S : Set Plane2) (hSm : MeasurableSet S)
    (μ : Measure Plane2) [SFinite μ] :
    Measurable (fun q : Plane2 × ℝ ↦ μ (Metric.closedBall q.1 q.2 ∩ S)) := by
  let K : Set ((Plane2 × ℝ) × Plane2) := {p | dist p.2 p.1.1 ≤ p.1.2 ∧ p.2 ∈ S}
  have hKmeas_set : MeasurableSet K := by
    have h1 : MeasurableSet {p : (Plane2 × ℝ) × Plane2 | dist p.2 p.1.1 ≤ p.1.2} :=
      (isClosed_le (continuous_snd.dist (continuous_fst.comp continuous_fst))
        (continuous_snd.comp continuous_fst)).measurableSet
    have h2 : MeasurableSet {p : (Plane2 × ℝ) × Plane2 | p.2 ∈ S} := hSm.preimage measurable_snd
    exact h1.inter h2
  have hKmeas : Measurable (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hKmeas_set
  have hlint : Measurable (fun q : Plane2 × ℝ ↦
      ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, x) ∂μ) :=
    hKmeas.lintegral_prod_right'
  have hfun_eq : (fun q : Plane2 × ℝ ↦ μ (Metric.closedBall q.1 q.2 ∩ S)) =
      fun q : Plane2 × ℝ ↦ ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q, x) ∂μ := by
    ext ⟨y, t⟩
    have heq : (fun x ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((y, t), x)) =
        (Metric.closedBall y t ∩ S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : dist x y ≤ t ∧ x ∈ S
      · simp [K, hx]
      · simp [K, hx]
    rw [heq, lintegral_indicator (measurableSet_closedBall.inter hSm), setLIntegral_const, one_mul]
  rw [hfun_eq]
  exact hlint

theorem integrableOn_inner_ohcaIncidentBallObjective {S : Set Plane2} (hSm : MeasurableSet S)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) (μ : Measure Plane2)
    [SFinite μ] :
    IntegrableOn (fun y : Plane2 ↦
      ∫ t, Real.exp (- μ.real (Metric.closedBall y t ∩ S)) ∂β.measure) S η := by
  have hm : Measurable (fun q : Plane2 × ℝ ↦
      Real.exp (- μ.real (Metric.closedBall q.1 q.2 ∩ S))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp
      (measurable_measure_closedBall_inter S hSm μ).ennreal_toReal
  refine Integrable.of_bound hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    1 (Eventually.of_forall fun y ↦ ?_)
  have hmono : Monotone (fun t : ℝ ↦ μ (Metric.closedBall y t ∩ S)) :=
    fun _ _ hst ↦ measure_mono (inter_subset_inter_left S (Metric.closedBall_subset_closedBall hst))
  have hmeas : Measurable (fun t : ℝ ↦ Real.exp (- μ.real (Metric.closedBall y t ∩ S))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp hmono.measurable.ennreal_toReal
  have hinn : Integrable (fun t : ℝ ↦
      Real.exp (- μ.real (Metric.closedBall y t ∩ S))) β.measure := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr measureReal_nonneg
  have hnn : 0 ≤ ∫ t, Real.exp (- μ.real (Metric.closedBall y t ∩ S)) ∂β.measure :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hle1 : ∫ t, Real.exp (- μ.real (Metric.closedBall y t ∩ S)) ∂β.measure ≤ 1 :=
    integral_exp_neg_le_one β (fun _ ↦ measureReal_nonneg) hinn
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle1

/-- Projecting any finite volunteer measure `ν` onto `closedConvexHull S` does not increase
the incident-intersected ball objective `ohcaIncidentBallObjective S η β`. -/
theorem ohcaIncidentBallObjective_restrictedMeasure_le {S : Set Plane2} (hS : S.Nonempty)
    (hSm : MeasurableSet S) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {ν : Measure Plane2} [IsFiniteMeasure ν] :
    ohcaIncidentBallObjective S η β (restrictedMeasure S ν) ≤
      ohcaIncidentBallObjective S η β ν := by
  have hne := closedConvexHull_nonempty hS
  have hcl := isClosed_closedConvexHull S
  have hcvx := convex_closedConvexHull S
  have hproj := measurable_euclidProj_closedConvexHull hS
  have hfin_r : IsFiniteMeasure (restrictedMeasure S ν) := by
    rw [restrictedMeasure_eq_map_euclidProj hS ν]
    exact Measure.isFiniteMeasure_map ν (euclidProj (closedConvexHull S))
  have hr_int := integrableOn_inner_ohcaIncidentBallObjective hSm η β (restrictedMeasure S ν)
  have hν_int := integrableOn_inner_ohcaIncidentBallObjective hSm η β ν
  refine setIntegral_mono_on hr_int hν_int hSm fun y _ ↦ ?_
  have hmono1 : Monotone (fun t : ℝ ↦ (restrictedMeasure S ν) (Metric.closedBall y t ∩ S)) :=
    fun _ _ hst ↦ measure_mono (inter_subset_inter_left S (Metric.closedBall_subset_closedBall hst))
  have hmono2 : Monotone (fun t : ℝ ↦ ν (Metric.closedBall y t ∩ S)) :=
    fun _ _ hst ↦ measure_mono (inter_subset_inter_left S (Metric.closedBall_subset_closedBall hst))
  have hi1 : Integrable (fun t : ℝ ↦
      Real.exp (- (restrictedMeasure S ν).real (Metric.closedBall y t ∩ S))) β.measure := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp continuous_neg).measurable.comp
        hmono1.measurable.ennreal_toReal).aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr measureReal_nonneg
  have hi2 : Integrable (fun t : ℝ ↦
      Real.exp (- ν.real (Metric.closedBall y t ∩ S))) β.measure := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp continuous_neg).measurable.comp
        hmono2.measurable.ennreal_toReal).aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr measureReal_nonneg
  refine integral_mono hi1 hi2 fun t ↦ ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hmeas_le : ν (Metric.closedBall y t ∩ S) ≤
      restrictedMeasure S ν (Metric.closedBall y t ∩ S) := by
    rw [restrictedMeasure_eq_map_euclidProj hS ν,
      Measure.map_apply hproj (measurableSet_closedBall.inter hSm)]
    refine measure_mono fun x ⟨hxB, hxS⟩ ↦ ?_
    rw [mem_preimage, euclidProj_eq_self hne hcl hcvx (subset_closedConvexHull S hxS)]
    exact ⟨hxB, hxS⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hmeas_le

/-- Equality of the infimum of `ohcaObjective S η β` over `fixedMassMeasures univ b` and over
`fixedMassMeasures (closedConvexHull S) b`. -/
theorem sInf_ohcaObjective_fixedMassMeasures_eq {S : Set Plane2} (hS : S.Nonempty) {b : ℝ}
    (hb : 0 ≤ b) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) :
    sInf (ohcaObjective S η β '' fixedMassMeasures (univ : Set Plane2) b) =
      sInf (ohcaObjective S η β '' fixedMassMeasures (closedConvexHull S) b) := by
  have hsub : fixedMassMeasures (closedConvexHull S) b ⊆ fixedMassMeasures univ b :=
    fun _ hμ ↦ ⟨hμ.1, by simp, hμ.2.2⟩
  obtain ⟨y₀, hy₀⟩ := hS
  have hne_cvx : (ohcaObjective S η β '' fixedMassMeasures (closedConvexHull S) b).Nonempty :=
    ⟨ohcaObjective S η β (scaledDirac b y₀), scaledDirac b y₀,
      scaledDirac_mem_fixedMassMeasures hb (subset_closedConvexHull S hy₀), rfl⟩
  have hbdd_univ : BddBelow (ohcaObjective S η β '' fixedMassMeasures (univ : Set Plane2) b) :=
    ⟨0, by rintro _ ⟨μ, _, rfl⟩; exact ohcaObjective_nonneg S η β μ⟩
  have hbdd_cvx : BddBelow (ohcaObjective S η β '' fixedMassMeasures (closedConvexHull S) b) :=
    ⟨0, by rintro _ ⟨μ, _, rfl⟩; exact ohcaObjective_nonneg S η β μ⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf hbdd_univ hne_cvx (image_mono hsub)
  · refine le_csInf (hne_cvx.mono (image_mono hsub)) ?_
    rintro _ ⟨ν, hν, rfl⟩
    have : IsFiniteMeasure ν := hν.1
    have hr_mem := restrictedMeasure_mem_fixedMassMeasures ⟨y₀, hy₀⟩ hν
    have hr_le := ohcaObjective_restrictedMeasure_le ⟨y₀, hy₀⟩ η β (ν := ν)
    exact (csInf_le hbdd_cvx ⟨restrictedMeasure S ν, hr_mem, rfl⟩).trans hr_le

/-! ### Section 4 & Appendix A: Convexity and Weak* Compactness of Feasible Region -/

/-- Convexity of the restricted feasible set `fixedMassMeasures (closedConvexHull S) b`. -/
theorem fixedMassMeasures_closedConvexHull_convex (S : Set Plane2) (b : ℝ)
    {μ₁ μ₂ : Measure Plane2} (h₁ : μ₁ ∈ fixedMassMeasures (closedConvexHull S) b)
    (h₂ : μ₂ ∈ fixedMassMeasures (closedConvexHull S) b) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    convexCombMeasure α μ₁ μ₂ ∈ fixedMassMeasures (closedConvexHull S) b :=
  convexCombMeasure_mem_fixedMassMeasures h₁ h₂ hα

/-- Feasible region `ℳ⁺(cvx(S), b)` represented in `FiniteMeasure Plane2` for weak* topology. -/
@[expose] def feasibleFiniteMeasures (S : Set Plane2) (b : ℝ≥0) : Set (FiniteMeasure Plane2) :=
  {μ : FiniteMeasure Plane2 | μ.mass = b ∧ (μ : Measure Plane2) (closedConvexHull S)ᶜ = 0}

@[simp, grind =]
theorem mem_feasibleFiniteMeasures_iff {S : Set Plane2} {b : ℝ≥0} {μ : FiniteMeasure Plane2} :
    μ ∈ feasibleFiniteMeasures S b ↔
      μ.mass = b ∧ (μ : Measure Plane2) (closedConvexHull S)ᶜ = 0 := Iff.rfl

theorem toMeasure_mem_fixedMassMeasures_iff {S : Set Plane2} {b : ℝ≥0}
    {μ : FiniteMeasure Plane2} :
    (μ : Measure Plane2) ∈ fixedMassMeasures (closedConvexHull S) (b : ℝ) ↔
      μ ∈ feasibleFiniteMeasures S b := by
  rw [mem_fixedMassMeasures_iff, mem_feasibleFiniteMeasures_iff]
  constructor
  · rintro ⟨_, hcompl, hreal⟩
    refine ⟨?_, hcompl⟩
    ext1
    change ((μ : Measure Plane2).real univ) = (b : ℝ)
    exact hreal
  · rintro ⟨hmass, hcompl⟩
    refine ⟨μ.2, hcompl, ?_⟩
    rw [FiniteMeasure.measureReal_eq_coe_coeFn]
    change (μ.mass : ℝ) = (b : ℝ)
    rw [hmass]

/-- Weak* compactness of `feasibleFiniteMeasures S b` on `FiniteMeasure Plane2` for compact
`S ⊆ ℝ²`. -/
theorem isCompact_feasibleFiniteMeasures {S : Set Plane2} (hS : IsCompact S) (b : ℝ≥0) :
    IsCompact (feasibleFiniteMeasures S b) := by
  let C := closedConvexHull S
  have hC : IsCompact C := isCompact_closedConvexHull hS
  have heq : feasibleFiniteMeasures S b =
      {μ : FiniteMeasure Plane2 | μ.mass ≤ b ∧ μ Cᶜ = 0} ∩
        {μ : FiniteMeasure Plane2 | μ.mass = b} := by
    ext μ
    simp only [mem_feasibleFiniteMeasures_iff, mem_inter_iff, mem_ofPred_eq,
      FiniteMeasure.null_iff_toMeasure_null]
    exact ⟨fun ⟨hm, hc⟩ ↦ ⟨⟨hm.le, hc⟩, hm⟩, fun ⟨⟨_, hc⟩, hm⟩ ↦ ⟨hm, hc⟩⟩
  rw [heq]
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_isCompact b hC
  have hcl : IsClosed {μ : FiniteMeasure Plane2 | μ.mass = b} :=
    isClosed_eq FiniteMeasure.continuous_mass continuous_const
  exact hcomp.inter_right hcl

/-- Weak* sequential compactness of `feasibleFiniteMeasures S b` for compact `S ⊆ ℝ²`: every
feasible sequence admits a weak*-convergent subsequence with limit in the feasible set. -/
theorem isSeqCompact_feasibleFiniteMeasures {S : Set Plane2} (hS : IsCompact S) (b : ℝ≥0) :
    IsSeqCompact (feasibleFiniteMeasures S b) := by
  intro μs hμs
  let C : Set Plane2 := closedConvexHull S
  have hC : IsCompact C := isCompact_closedConvexHull hS
  have hmass : ∀ n, ((μs n : Measure Plane2) univ) ≤ (b : ENNReal) := by
    intro n
    rw [← FiniteMeasure.ennreal_mass, (hμs n).1]
  have htight : IsTightMeasureSet (range fun n ↦ (μs n : Measure Plane2)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨C, hC, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [(hμs n).2]
    exact bot_le
  obtain ⟨μ₀, φ, hμ₀_fin, hφ_mono, _, hweak⟩ :=
    TauCeti.finite_measure_subseq_limit (fun n ↦ (μs n : Measure Plane2)) b hmass htight
  let μf : FiniteMeasure Plane2 := ⟨μ₀, hμ₀_fin⟩
  have htend : Tendsto (fun k ↦ μs (φ k)) atTop (𝓝 μf) := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    exact hweak g
  have hcl : IsClosed (feasibleFiniteMeasures S b) :=
    (isCompact_feasibleFiniteMeasures hS b).isClosed
  have hmem : μf ∈ feasibleFiniteMeasures S b :=
    hcl.mem_of_tendsto htend (Eventually.of_forall fun k ↦ hμs (φ k))
  exact ⟨μf, hmem, φ, hφ_mono, htend⟩

/-! ### Section 4: Convexity of Objective, Weak* Lower Semicontinuity, and Solution Existence -/

/-- Convexity of `ohcaObjective S η β` under convex combinations of finite volunteer measures. -/
theorem ohcaObjective_convexCombMeasure_le (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {μ₁ μ₂ : Measure Plane2}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ohcaObjective S η β (convexCombMeasure α μ₁ μ₂) ≤
      (1 - α) * ohcaObjective S η β μ₁ + α * ohcaObjective S η β μ₂ := by
  have hcomb_fin : IsFiniteMeasure (convexCombMeasure α μ₁ μ₂) :=
    ⟨by
      rw [convexCombMeasure_apply]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ univ),
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ univ)⟩⟩
  have hpt : ∀ y t,
      Real.exp (- (convexCombMeasure α μ₁ μ₂).real (Metric.closedBall y t)) ≤
        (1 - α) * Real.exp (- μ₁.real (Metric.closedBall y t)) +
          α * Real.exp (- μ₂.real (Metric.closedBall y t)) := by
    intro y t
    rw [convexCombMeasure_real_apply hα]
    have hcvx := convexOn_exp.2 (mem_univ (- μ₁.real (Metric.closedBall y t)))
      (mem_univ (- μ₂.real (Metric.closedBall y t))) (sub_nonneg.mpr hα.2) hα.1 (by ring)
    simpa only [smul_eq_mul, mul_neg, ← neg_add] using hcvx
  have hinner : ∀ y,
      (∫ t, Real.exp (- (convexCombMeasure α μ₁ μ₂).real (Metric.closedBall y t)) ∂β.measure) ≤
        (1 - α) * (∫ t, Real.exp (- μ₁.real (Metric.closedBall y t)) ∂β.measure) +
          α * (∫ t, Real.exp (- μ₂.real (Metric.closedBall y t)) ∂β.measure) := by
    intro y
    have hi1 := integrable_exp_neg_measureReal_closedBall β μ₁ y
    have hi2 := integrable_exp_neg_measureReal_closedBall β μ₂ y
    have hic := integrable_exp_neg_measureReal_closedBall β (convexCombMeasure α μ₁ μ₂) y
    have hle := integral_mono hic ((hi1.const_mul (1 - α)).add (hi2.const_mul α)) (hpt y)
    have hadd := integral_add (hi1.const_mul (1 - α)) (hi2.const_mul α)
    rw [integral_const_mul, integral_const_mul] at hadd
    exact hle.trans_eq hadd
  have ho1 := integrableOn_inner_ohcaObjective S η β μ₁
  have ho2 := integrableOn_inner_ohcaObjective S η β μ₂
  have hoc := integrableOn_inner_ohcaObjective S η β (convexCombMeasure α μ₁ μ₂)
  have hres := integral_mono hoc ((ho1.const_mul (1 - α)).add (ho2.const_mul α)) hinner
  have hadd := integral_add (ho1.const_mul (1 - α)) (ho2.const_mul α)
  rw [integral_const_mul, integral_const_mul] at hadd
  exact hres.trans_eq hadd

theorem ohcaObjective_isConvexOnMeasures (S : Set Plane2) (b : ℝ) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) :
    IsConvexOnMeasures (closedConvexHull S) b (ohcaObjective S η β) := by
  intro μ₁ h₁ μ₂ h₂ t ht
  have : IsFiniteMeasure μ₁ := h₁.1
  have : IsFiniteMeasure μ₂ := h₂.1
  exact ohcaObjective_convexCombMeasure_le S η β ht

theorem ohcaObjective_convexCombMeasure_le_symm (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {μ₁ μ₂ : Measure Plane2}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ohcaObjective S η β (convexCombMeasure (1 - α) μ₁ μ₂) ≤
      α * ohcaObjective S η β μ₁ + (1 - α) * ohcaObjective S η β μ₂ := by
  have h := ohcaObjective_convexCombMeasure_le S η β (α := 1 - α)
    ⟨sub_nonneg.mpr hα.2, sub_le_self 1 hα.1⟩ (μ₁ := μ₁) (μ₂ := μ₂)
  simpa only [sub_sub_cancel] using h

/-- General filter-level weak* lower semicontinuity of `ohcaObjective` on `FiniteMeasure Plane2`:
along any countably generated `NeBot` filter `L` converging weakly to `μ`,
`J(μ) ≤ liminf_L J`. -/
theorem ohcaObjective_le_liminf_of_tendsto_filter {ι : Type*} {L : Filter ι} [L.NeBot]
    [L.IsCountablyGenerated] (S : Set Plane2) (η : Measure Plane2) [IsFiniteMeasure η]
    (β : DeathFunction) {μ : FiniteMeasure Plane2} {μs : ι → FiniteMeasure Plane2}
    (hlim : Tendsto μs L (𝓝 μ)) :
    ohcaObjective S η β (μ : Measure Plane2) ≤
      L.liminf (fun i ↦ ohcaObjective S η β (μs i : Measure Plane2)) := by
  have hpt : ∀ (y : Plane2) (t : ℝ),
      ENNReal.ofReal (Real.exp (- (μ : Measure Plane2).real (Metric.closedBall y t))) ≤
        L.liminf (fun i ↦
          ENNReal.ofReal (Real.exp (- (μs i : Measure Plane2).real (Metric.closedBall y t)))) := by
    intro y t
    have hlimsup : L.limsup (fun i ↦ (μs i : Measure Plane2) (Metric.closedBall y t)) ≤
        (μ : Measure Plane2) (Metric.closedBall y t) :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hlim Metric.isClosed_closedBall
    have hbound : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal (Real.exp (- ((μ : Measure Plane2).real (Metric.closedBall y t) + ε))) ≤
          L.liminf (fun i ↦ ENNReal.ofReal
            (Real.exp (- (μs i : Measure Plane2).real (Metric.closedBall y t)))) := by
      intro ε hε
      have hlt : (μ : Measure Plane2) (Metric.closedBall y t) <
          ENNReal.ofReal ((μ : Measure Plane2).real (Metric.closedBall y t) + ε) := by
        rw [← ofReal_measureReal (measure_ne_top _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
      have hev : ∀ᶠ i in L, (μs i : Measure Plane2) (Metric.closedBall y t) <
          ENNReal.ofReal ((μ : Measure Plane2).real (Metric.closedBall y t) + ε) :=
        eventually_lt_of_limsup_lt (hlimsup.trans_lt hlt)
      refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun i hi ↦ ?_)
      have hreal : (μs i : Measure Plane2).real (Metric.closedBall y t) ≤
          (μ : Measure Plane2).real (Metric.closedBall y t) + ε := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
          0 ≤ (μ : Measure Plane2).real (Metric.closedBall y t) + ε)]
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hi.le
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hreal))
    have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal
        (Real.exp (- ((μ : Measure Plane2).real (Metric.closedBall y t) + ε))))
        (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.exp (- (μ : Measure Plane2).real (Metric.closedBall y t))))) := by
      have hreal_t : Tendsto (fun ε : ℝ ↦
          Real.exp (- ((μ : Measure Plane2).real (Metric.closedBall y t) + ε)))
          (𝓝 (0 : ℝ))
          (𝓝 (Real.exp (- (μ : Measure Plane2).real (Metric.closedBall y t)))) := by
        have hc : Continuous (fun ε : ℝ ↦
            Real.exp (- ((μ : Measure Plane2).real (Metric.closedBall y t) + ε))) := by
          fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact (ENNReal.tendsto_ofReal hreal_t).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun _ hε ↦ hbound _ hε)
  have hinner_enn : ∀ y : Plane2,
      ENNReal.ofReal
          (∫ t, Real.exp (- (μ : Measure Plane2).real (Metric.closedBall y t)) ∂β.measure) ≤
        L.liminf (fun i ↦ ENNReal.ofReal
          (∫ t, Real.exp (- (μs i : Measure Plane2).real (Metric.closedBall y t)) ∂β.measure)) := by
    intro y
    have hof_μ : ENNReal.ofReal (∫ t, Real.exp (- (μ : Measure Plane2).real
        (Metric.closedBall y t)) ∂β.measure) =
        ∫⁻ t, ENNReal.ofReal (Real.exp (- (μ : Measure Plane2).real
          (Metric.closedBall y t))) ∂β.measure :=
      ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_measureReal_closedBall β _ y)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hof_i : ∀ i, ENNReal.ofReal (∫ t, Real.exp (- (μs i : Measure Plane2).real
        (Metric.closedBall y t)) ∂β.measure) =
        ∫⁻ t, ENNReal.ofReal (Real.exp (- (μs i : Measure Plane2).real
          (Metric.closedBall y t))) ∂β.measure := fun i ↦
      ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_measureReal_closedBall β _ y)
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    simp_rw [hof_μ, hof_i]
    refine (lintegral_mono (hpt y)).trans (lintegral_liminf_le' fun i ↦ ?_)
    have hmono : Monotone (fun t : ℝ ↦ (μs i : Measure Plane2) (Metric.closedBall y t)) :=
      fun _ _ hst ↦ measure_mono (Metric.closedBall_subset_closedBall hst)
    exact (ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp continuous_neg).measurable.comp
        hmono.measurable.ennreal_toReal)).aemeasurable
  have houter_enn :
      ENNReal.ofReal (ohcaObjective S η β (μ : Measure Plane2)) ≤
        L.liminf (fun i ↦ ENNReal.ofReal (ohcaObjective S η β (μs i : Measure Plane2))) := by
    have hof_μ : ENNReal.ofReal (ohcaObjective S η β (μ : Measure Plane2)) =
        ∫⁻ y in S, ENNReal.ofReal (∫ t, Real.exp (- (μ : Measure Plane2).real
          (Metric.closedBall y t)) ∂β.measure) ∂η :=
      ofReal_integral_eq_lintegral_ofReal (integrableOn_inner_ohcaObjective S η β _)
        (Eventually.of_forall fun _ ↦ inner_ohcaObjective_nonneg β _ _)
    have hof_i : ∀ i, ENNReal.ofReal (ohcaObjective S η β (μs i : Measure Plane2)) =
        ∫⁻ y in S, ENNReal.ofReal (∫ t, Real.exp (- (μs i : Measure Plane2).real
          (Metric.closedBall y t)) ∂β.measure) ∂η := fun i ↦
      ofReal_integral_eq_lintegral_ofReal (integrableOn_inner_ohcaObjective S η β _)
        (Eventually.of_forall fun _ ↦ inner_ohcaObjective_nonneg β _ _)
    simp_rw [hof_μ, hof_i]
    refine (lintegral_mono hinner_enn).trans (lintegral_liminf_le' fun i ↦ ?_)
    exact (ENNReal.continuous_ofReal.measurable.comp
      (stronglyMeasurable_inner_ohcaObjective β _).measurable).aemeasurable
  have hbdd_above : L.IsCoboundedUnder (· ≥ ·)
      (fun i : ι ↦ ohcaObjective S η β (μs i : Measure Plane2)) :=
    Filter.IsBoundedUnder.isCoboundedUnder_ge
      ⟨η.real S, Filter.eventually_map.mpr (Eventually.of_forall fun i : ι ↦
        ohcaObjective_le_measureReal S η β (μs i : Measure Plane2))⟩
  by_contra hlt
  push Not at hlt
  let Lim : ℝ := L.liminf (fun i ↦ ohcaObjective S η β (μs i : Measure Plane2))
  let m : ℝ := (Lim + ohcaObjective S η β (μ : Measure Plane2)) / 2
  have hL_nn : 0 ≤ Lim :=
    le_liminf_of_le hbdd_above
      (Eventually.of_forall fun i ↦ ohcaObjective_nonneg S η β (μs i : Measure Plane2))
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hm1 : Lim < m := by dsimp [m]; linarith
  have hm2 : m < ohcaObjective S η β (μ : Measure Plane2) := by dsimp [m]; linarith
  have hm_enn : ENNReal.ofReal m <
      L.liminf (fun i ↦ ENNReal.ofReal (ohcaObjective S η β (μs i : Measure Plane2))) :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (hm_pos.trans hm2)).mpr hm2) houter_enn
  have hev : ∀ᶠ i in L,
      ENNReal.ofReal m < ENNReal.ofReal (ohcaObjective S η β (μs i : Measure Plane2)) :=
    eventually_lt_of_lt_liminf hm_enn
  have hev_real : ∀ᶠ i in L, m ≤ ohcaObjective S η β (μs i : Measure Plane2) :=
    hev.mono fun i hi ↦ by
      have hpos_i : 0 < ohcaObjective S η β (μs i : Measure Plane2) := by
        by_contra hle_i
        push Not at hle_i
        rw [ENNReal.ofReal_eq_zero.mpr hle_i] at hi
        exact not_lt_zero hi
      exact ((ENNReal.ofReal_lt_ofReal_iff hpos_i).mp hi).le
  have hm_le_L : m ≤ Lim := le_liminf_of_le hbdd_above hev_real
  linarith

/-- Weak* sequential lower semicontinuity of `ohcaObjective` on `FiniteMeasure Plane2`:
if `μs → μ` weakly, then `J(μ) ≤ liminf_n J(μs n)`. -/
theorem ohcaObjective_le_liminf_of_tendsto (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) {μ : FiniteMeasure Plane2}
    {μs : ℕ → FiniteMeasure Plane2} (hlim : Tendsto μs atTop (𝓝 μ)) :
    ohcaObjective S η β (μ : Measure Plane2) ≤
      atTop.liminf (fun n ↦ ohcaObjective S η β (μs n : Measure Plane2)) :=
  ohcaObjective_le_liminf_of_tendsto_filter S η β hlim

/-- Weak* lower semicontinuity of `μ ↦ ohcaObjective S η β (μ : Measure Plane2)` on
`FiniteMeasure Plane2`. -/
theorem lowerSemicontinuous_ohcaObjective (S : Set Plane2) (η : Measure Plane2)
    [IsFiniteMeasure η] (β : DeathFunction) :
    LowerSemicontinuous
      (fun μ : FiniteMeasure Plane2 ↦ ohcaObjective S η β (μ : Measure Plane2)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine IsSeqClosed.isClosed fun μs μ hmem hlim ↦ ?_
  have hle := ohcaObjective_le_liminf_of_tendsto S η β hlim
  have hbdd : atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ ↦ ohcaObjective S η β (μs n : Measure Plane2)) :=
    ⟨(0 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦
      ohcaObjective_nonneg S η β (μs n : Measure Plane2))⟩
  have hlim_le : atTop.liminf (fun n : ℕ ↦ ohcaObjective S η β (μs n : Measure Plane2)) ≤ c :=
    liminf_le_of_frequently_le (Frequently.of_forall fun n : ℕ ↦ hmem n) hbdd
  exact hle.trans hlim_le

/-- Attainment of an optimal volunteer measure: for compact nonempty `S ⊆ ℝ²`, finite incident
measure `η`, death function `β`, and `0 ≤ b`, there exists
`μ_star ∈ fixedMassMeasures (closedConvexHull S) b` minimizing `ohcaObjective S η β` over
`fixedMassMeasures (closedConvexHull S) b`. -/
theorem exists_optimal_ohcaObjective {S : Set Plane2} (hSne : S.Nonempty) (hScmp : IsCompact S)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ} (hb : 0 ≤ b) :
    ∃ μ_star ∈ fixedMassMeasures (closedConvexHull S) b,
      ∀ ν ∈ fixedMassMeasures (closedConvexHull S) b,
        ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν := by
  let bnn : ℝ≥0 := ⟨b, hb⟩
  let K : Set (FiniteMeasure Plane2) := feasibleFiniteMeasures S bnn
  have hK_cmp : IsCompact K := isCompact_feasibleFiniteMeasures hScmp bnn
  have hK_ne : K.Nonempty := by
    obtain ⟨y, hy⟩ := hSne
    have hd := scaledDirac_mem_fixedMassMeasures hb (subset_closedConvexHull S hy)
    refine ⟨⟨scaledDirac b y, hd.1⟩, ?_⟩
    exact (toMeasure_mem_fixedMassMeasures_iff (S := S) (b := bnn)).mp hd
  have hlsc := (lowerSemicontinuous_ohcaObjective S η β).lowerSemicontinuousOn K
  obtain ⟨μ_star, hμ_mem, hμ_min⟩ := hlsc.exists_isMinOn hK_ne hK_cmp
  refine ⟨μ_star, (toMeasure_mem_fixedMassMeasures_iff (S := S) (b := bnn)).mpr hμ_mem, ?_⟩
  intro ν hν
  have hν_fin : IsFiniteMeasure ν := hν.1
  let νf : FiniteMeasure Plane2 := ⟨ν, hν_fin⟩
  have hνf_mem : νf ∈ K := (toMeasure_mem_fixedMassMeasures_iff (S := S) (b := bnn)).mp hν
  exact hμ_min hνf_mem

/-- Transfer of optimality from the restricted problem `(P)` on `fixedMassMeasures (cvx S) b` to
the ambient problem `(P₀)` on `fixedMassMeasures univ b` when `S.Nonempty`. -/
theorem ohcaObjective_isMinOn_univ_of_isMinOn_closedConvexHull {S : Set Plane2} (hS : S.Nonempty)
    (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction) {b : ℝ}
    {μ_star : Measure Plane2}
    (hopt : ∀ ν ∈ fixedMassMeasures (_root_.closedConvexHull ℝ S) b,
      ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν) :
    ∀ ν ∈ fixedMassMeasures univ b, ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν := by
  intro ν hν
  have : IsFiniteMeasure ν := hν.1
  have hr_mem := restrictedMeasure_mem_fixedMassMeasures hS hν
  exact (hopt (restrictedMeasure S ν) hr_mem).trans
    (ohcaObjective_restrictedMeasure_le hS η β (ν := ν))

/-- Attainment of a global minimizer for the ambient problem `(P₀)` over `fixedMassMeasures univ b`
for compact nonempty `S ⊆ ℝ²` and `0 ≤ b`. -/
theorem exists_optimal_ohcaObjective_univ {S : Set Plane2} (hSne : S.Nonempty)
    (hScmp : IsCompact S) (η : Measure Plane2) [IsFiniteMeasure η] (β : DeathFunction)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ μ_star ∈ fixedMassMeasures (_root_.closedConvexHull ℝ S) b,
      μ_star ∈ fixedMassMeasures univ b ∧
        ∀ ν ∈ fixedMassMeasures univ b, ohcaObjective S η β μ_star ≤ ohcaObjective S η β ν := by
  obtain ⟨μ_star, hμ_mem, hopt⟩ := exists_optimal_ohcaObjective hSne hScmp η β hb
  exact ⟨μ_star, hμ_mem, ⟨hμ_mem.1, by simp, hμ_mem.2.2⟩,
    ohcaObjective_isMinOn_univ_of_isMinOn_closedConvexHull hSne η β hopt⟩

end Papers.arxiv_2507_09808
