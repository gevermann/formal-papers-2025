module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Laville, Théo Bertrand, "Dynamic
   off-the-grid untangling of curves by Riemannian metric", arXiv:2507.10359,
   https://arxiv.org/abs/2507.10359. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.CurveAction.Basic
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Dynamic Off-the-Grid Curve Untangling (`arXiv:2507.10359`)

This module introduces the shared mathematical objects and APIs used across the formalization of
Bertrand and Laville, *Dynamic off-the-grid untangling of curves by Riemannian metric*
(`arXiv:2507.10359`), built directly on canonical `Mathlib` and `TauCeti` carriers.

## Main definitions

* `CurveSpace X`: the space `C(unitInterval, X)` of continuous curves `[0, 1] → X` equipped with
  the compact-open (uniform) topology.
* `evalAt t`: the continuous evaluation map `γ ↦ γ t` at `t ∈ [0, 1]`.
* `IsACCurve p γ`: absolutely `p`-continuous curves (`AC^p([0, 1], X)`, Section 2.3).
* `lengthWeight α β` and `actionWeight α β`: the `L^1` length and `L^2` Benamou–Brenier action
  regularization weights on `CurveSpace X`.
* `diracFM x`: the unit Dirac mass as a `MeasureTheory.FiniteMeasure`.
* `toWeakDualBC`: the canonical continuous `ℝ≥0`-linear embedding of `FiniteMeasure Ω` into
  `WeakDual ℝ (BoundedContinuousFunction Ω ℝ)`.
* `dataTerm`, `regTerm`, `dynamicEnergy`, `indicatorEReal`, `constrainedEnergy`: the dynamic
  off-the-grid variational energy (Section 2.3) and its discretisation-constrained variant
  (Section 4.2).
* `RotoTrans d` and `RotoTransTrajectory d`: the orientation-position space `ℝ^d × S^{d-1}` and
  lifted trajectory space `Υ` (Section 3.1).
* `reedsSheppMatrix`, `reedsSheppInvMatrix`, `reedsSheppBilin`, `reedsSheppQuad`,
  `reedsSheppFormula`: the relaxed Reeds–Shepp metric tensor and contravariant inverse on `ℝ² × S¹`
  (Section 3.2 and Appendix C).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2507_10359

/-! ### Curve spaces, evaluation maps, and absolute continuity -/

/-- The space of continuous curves `[0, 1] → X` with the uniform topology. -/
abbrev CurveSpace (X : Type*) [TopologicalSpace X] : Type _ := C(unitInterval, X)

/-- Evaluation of a continuous curve at a timestamp `t ∈ [0, 1]` (`e_t` in Section 2.3). -/
def evalAt {X : Type*} [TopologicalSpace X] (t : unitInterval) (γ : CurveSpace X) : X :=
  γ t

@[simp]
theorem evalAt_apply {X : Type*} [TopologicalSpace X] (t : unitInterval) (γ : CurveSpace X) :
    evalAt t γ = γ t := by
  rfl

theorem continuous_evalAt {X : Type*} [TopologicalSpace X] (t : unitInterval) :
    Continuous (evalAt (X := X) t) := by
  exact continuous_eval_const t

theorem measurable_evalAt {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (t : unitInterval) :
    Measurable (evalAt (X := X) t) :=
  (continuous_evalAt t).measurable

/-- Extension of a curve `γ ∈ C([0, 1], X)` by its endpoint values to all of `ℝ`. -/
def extendCurve {X : Type*} [TopologicalSpace X] (γ : CurveSpace X) : ℝ → X :=
  Set.IccExtend zero_le_one γ

theorem extendCurve_def {X : Type*} [TopologicalSpace X] (γ : CurveSpace X) :
    extendCurve γ = Set.IccExtend zero_le_one γ := by
  rfl

@[simp]
theorem extendCurve_of_mem {X : Type*} [TopologicalSpace X] (γ : CurveSpace X)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendCurve γ t = γ ⟨t, ht⟩ := by
  rw [extendCurve_def]
  exact Set.IccExtend_of_mem zero_le_one γ ht

/-- A curve `γ ∈ C([0, 1], X)` belongs to `AC^p([0, 1], X)` (Definition 2.6) if its extension to
`ℝ` is absolutely continuous on `[0, 1]` and has finite `p`-action. -/
def IsACCurve {X : Type*} [PseudoMetricSpace X] (p : ℝ) (γ : CurveSpace X) : Prop :=
  AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 ∧
    TauCeti.curveAction p (extendCurve γ) 0 1 < ⊤

theorem isACCurve_iff {X : Type*} [PseudoMetricSpace X] (p : ℝ) (γ : CurveSpace X) :
    IsACCurve p γ ↔
      AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 ∧
        TauCeti.curveAction p (extendCurve γ) 0 1 < ⊤ := by
  rfl

/-! ### Weight functionals on curve space -/

/-- The `L^1` curve-length regularization weight `w₁(γ) = α + β · V₀¹(γ)` in `ℝ≥0∞`
(Appendix B, Lemma 1). -/
def lengthWeight {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞) (γ : CurveSpace X) : ℝ≥0∞ :=
  α + β * eVariationOn (extendCurve γ) (Set.Icc 0 1)

theorem lengthWeight_def {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞) (γ : CurveSpace X) :
    lengthWeight α β γ = α + β * eVariationOn (extendCurve γ) (Set.Icc 0 1) := by
  rfl

theorem lengthWeight_pos {X : Type*} [PseudoMetricSpace X] {α : ℝ≥0∞} (hα : 0 < α)
    (β : ℝ≥0∞) (γ : CurveSpace X) : 0 < lengthWeight α β γ := by
  rw [lengthWeight_def]
  exact lt_of_lt_of_le hα le_self_add

/-- The `L^2` Benamou–Brenier action weight `w₂(γ) = α + β · ∫₀¹ |γ'|(t)² dt` in `ℝ≥0∞`,
assigning `⊤` to non-`AC` curves (Section 2.3 and Section 4). -/
def actionWeight {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞) (γ : CurveSpace X) : ℝ≥0∞ := by
  classical
  exact if AbsolutelyContinuousOnInterval (extendCurve γ) 0 1 then
    α + β * TauCeti.curveAction 2 (extendCurve γ) 0 1
  else ⊤

theorem actionWeight_of_ac {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞) {γ : CurveSpace X}
    (hγ : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1) :
    actionWeight α β γ = α + β * TauCeti.curveAction 2 (extendCurve γ) 0 1 := by
  classical
  simp only [actionWeight, hγ, ↓reduceIte]

theorem actionWeight_of_not_ac {X : Type*} [PseudoMetricSpace X] (α β : ℝ≥0∞) {γ : CurveSpace X}
    (hγ : ¬ AbsolutelyContinuousOnInterval (extendCurve γ) 0 1) :
    actionWeight α β γ = ⊤ := by
  classical
  simp only [actionWeight, hγ, ↓reduceIte]

theorem actionWeight_pos {X : Type*} [PseudoMetricSpace X] {α : ℝ≥0∞} (hα : 0 < α)
    (β : ℝ≥0∞) (γ : CurveSpace X) : 0 < actionWeight α β γ := by
  by_cases hγ : AbsolutelyContinuousOnInterval (extendCurve γ) 0 1
  · rw [actionWeight_of_ac α β hγ]
    exact lt_of_lt_of_le hα le_self_add
  · rw [actionWeight_of_not_ac α β hγ]
    exact ENNReal.zero_lt_top

/-! ### Finite measures, Dirac masses, and weak-star embedding -/

/-- The unit Dirac mass at `x` viewed as a `MeasureTheory.FiniteMeasure`. -/
def diracFM {Ω : Type*} [MeasurableSpace Ω] (x : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac x, inferInstance⟩

@[simp]
theorem toMeasure_diracFM {Ω : Type*} [MeasurableSpace Ω] (x : Ω) :
    ((diracFM x : FiniteMeasure Ω) : Measure Ω) = Measure.dirac x := by
  rfl

@[simp]
theorem diracFM_mass {Ω : Type*} [MeasurableSpace Ω] (x : Ω) :
    (diracFM x).mass = 1 := by
  ext
  simp [FiniteMeasure.mass, diracFM]

theorem lintegral_diracFM {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂((diracFM x : FiniteMeasure Ω) : Measure Ω) = f x :=
  lintegral_dirac' x hf

theorem integral_diracFM {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (x : Ω) (f : Ω → E) :
    ∫ ω, f ω ∂((diracFM x : FiniteMeasure Ω) : Measure Ω) = f x :=
  integral_dirac f x

theorem map_diracFM {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω → Ω'} (hf : Measurable f) (x : Ω) :
    (diracFM x).map f = diracFM (f x) := by
  apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
  intro s hs
  rw [FiniteMeasure.toMeasure_map, toMeasure_diracFM, toMeasure_diracFM,
    Measure.map_apply hf hs, Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs]
  rfl

/-- The canonical continuous linear functional on `Ω →ᵇ ℝ` induced by a finite Borel measure `μ`. -/
def toWeakDualBC {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : FiniteMeasure Ω) : WeakDual ℝ (Ω →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ ω, f ω ∂(μ : Measure Ω)
      map_add' := fun f g ↦ integral_add
        (f.integrable (μ : Measure Ω)) (g.integrable (μ : Measure Ω))
      map_smul' := fun c f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c (fun ω ↦ f ω) }
    (μ.mass : ℝ)
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∫ ω, f ω ∂(μ : Measure Ω)|
          ≤ ∫ ω, |f ω| ∂(μ : Measure Ω) := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, ‖f‖ ∂(μ : Measure Ω) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun ω ↦ ?_)
            simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω
        _ = (μ.mass : ℝ) * ‖f‖ := by
            rw [integral_const, smul_eq_mul, Measure.real, ← FiniteMeasure.ennreal_mass,
              ENNReal.coe_toReal])

@[simp]
theorem toWeakDualBC_apply {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : FiniteMeasure Ω) (f : Ω →ᵇ ℝ) :
    toWeakDualBC μ f = ∫ ω, f ω ∂(μ : Measure Ω) := by
  rfl

@[simp]
theorem toWeakDualBC_zero {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] :
    toWeakDualBC (0 : FiniteMeasure Ω) = 0 := by
  apply DFunLike.ext
  intro f
  simp only [toWeakDualBC_apply, FiniteMeasure.toMeasure_zero, integral_zero_measure]
  rfl

@[simp]
theorem toWeakDualBC_add {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ ν : FiniteMeasure Ω) :
    toWeakDualBC (μ + ν) = toWeakDualBC μ + toWeakDualBC ν := by
  apply DFunLike.ext
  intro f
  simp only [toWeakDualBC_apply, FiniteMeasure.toMeasure_add]
  exact integral_add_measure (f.integrable (μ : Measure Ω)) (f.integrable (ν : Measure Ω))

@[simp]
theorem toWeakDualBC_smul {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (c : ℝ≥0) (μ : FiniteMeasure Ω) :
    toWeakDualBC (c • μ) = (c : ℝ) • toWeakDualBC μ := by
  apply DFunLike.ext
  intro f
  simp only [toWeakDualBC_apply, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  rfl

theorem continuous_toWeakDualBC {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] :
    Continuous (toWeakDualBC (Ω := Ω)) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun f ↦ ?_
  rw [continuous_iff_continuousAt]
  intro μ
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ))) f

theorem injective_toWeakDualBC {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] :
    Function.Injective (toWeakDualBC (Ω := Ω)) := by
  intro μ ν h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  exact congrArg (fun L : WeakDual ℝ (Ω →ᵇ ℝ) ↦ L f) h

/-! ### Dynamic off-the-grid energy functional -/

/-- The data-fidelity term `∑ᵢ ‖Aᵢ (e_{tᵢ♯} σ) - bᵢ‖` of the dynamic energy (Section 2.3). -/
def dataTerm {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup H] {m : ℕ}
    (A : Fin m → FiniteMeasure X → H) (t : Fin m → unitInterval) (b : Fin m → H)
    (σ : FiniteMeasure (CurveSpace X)) : ℝ :=
  ∑ i : Fin m, ‖A i (σ.map (evalAt (t i))) - b i‖

theorem dataTerm_def {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup H] {m : ℕ}
    (A : Fin m → FiniteMeasure X → H) (t : Fin m → unitInterval) (b : Fin m → H)
    (σ : FiniteMeasure (CurveSpace X)) :
    dataTerm A t b σ = ∑ i : Fin m, ‖A i (σ.map (evalAt (t i))) - b i‖ := by
  rfl

theorem dataTerm_nonneg {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup H] {m : ℕ}
    (A : Fin m → FiniteMeasure X → H) (t : Fin m → unitInterval) (b : Fin m → H)
    (σ : FiniteMeasure (CurveSpace X)) : 0 ≤ dataTerm A t b σ :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem continuous_dataTerm {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup H] {m : ℕ}
    {A : Fin m → FiniteMeasure X → H} (hA : ∀ i, Continuous (A i))
    (t : Fin m → unitInterval) (b : Fin m → H) :
    Continuous (dataTerm A t b) := by
  have hterm : ∀ i : Fin m,
      Continuous fun σ : FiniteMeasure (CurveSpace X) ↦ ‖A i (σ.map (evalAt (t i))) - b i‖ := by
    intro i
    have hmap : Continuous fun σ : FiniteMeasure (CurveSpace X) ↦ σ.map (evalAt (t i)) :=
      (FiniteMeasure.mapCLM (continuous_evalAt (t i))).continuous
    exact (((hA i).comp hmap).sub continuous_const).norm
  change Continuous fun σ : FiniteMeasure (CurveSpace X) ↦
    ∑ i : Fin m, ‖A i (σ.map (evalAt (t i))) - b i‖
  fun_prop

/-- The regularization term `∫_Γ w(γ) dσ(γ)` in `ℝ≥0∞`. -/
def regTerm {X : Type*} [TopologicalSpace X]
    (w : CurveSpace X → ℝ≥0∞) (σ : FiniteMeasure (CurveSpace X)) : ℝ≥0∞ :=
  ∫⁻ γ, w γ ∂(σ : Measure (CurveSpace X))

theorem regTerm_def {X : Type*} [TopologicalSpace X]
    (w : CurveSpace X → ℝ≥0∞) (σ : FiniteMeasure (CurveSpace X)) :
    regTerm w σ = ∫⁻ γ, w γ ∂(σ : Measure (CurveSpace X)) := by
  rfl

/-- The dynamic off-the-grid energy functional `E(σ)` in `EReal` (Equation `eq:optim_sigma`). -/
def dynamicEnergy {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup H] {m : ℕ}
    (A : Fin m → FiniteMeasure X → H) (t : Fin m → unitInterval) (b : Fin m → H)
    (w : CurveSpace X → ℝ≥0∞) (σ : FiniteMeasure (CurveSpace X)) : EReal :=
  (dataTerm A t b σ : EReal) + (regTerm w σ : EReal)

theorem dynamicEnergy_def {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup H] {m : ℕ}
    (A : Fin m → FiniteMeasure X → H) (t : Fin m → unitInterval) (b : Fin m → H)
    (w : CurveSpace X → ℝ≥0∞) (σ : FiniteMeasure (CurveSpace X)) :
    dynamicEnergy A t b w σ = (dataTerm A t b σ : EReal) + (regTerm w σ : EReal) := by
  rfl

/-- The convex indicator functional `χ_P(σ)` equal to `0` when `σ` is concentrated on `P`
(`σ(Pᶜ) = 0`) and `⊤` otherwise (Section 4.2). -/
def indicatorEReal {Ω : Type*} [MeasurableSpace Ω] (P : Set Ω) (σ : FiniteMeasure Ω) : EReal :=
  if (σ : Measure Ω) Pᶜ = 0 then 0 else ⊤

theorem indicatorEReal_def {Ω : Type*} [MeasurableSpace Ω] (P : Set Ω) (σ : FiniteMeasure Ω) :
    indicatorEReal P σ = if (σ : Measure Ω) Pᶜ = 0 then 0 else ⊤ := by
  rfl

theorem indicatorEReal_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Set Ω) (σ : FiniteMeasure Ω) :
    0 ≤ indicatorEReal P σ := by
  rw [indicatorEReal_def]
  split_ifs
  · exact le_rfl
  · exact le_top

@[simp]
theorem indicatorEReal_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Set Ω} {σ : FiniteMeasure Ω}
    (h : (σ : Measure Ω) Pᶜ = 0) : indicatorEReal P σ = 0 := by
  simp [indicatorEReal_def, h]

/-- The discretisation-constrained energy `E + χ_P` (Section 4.2). -/
def constrainedEnergy {Ω : Type*} [MeasurableSpace Ω]
    (E : FiniteMeasure Ω → EReal) (P : Set Ω) (σ : FiniteMeasure Ω) : EReal :=
  E σ + indicatorEReal P σ

theorem constrainedEnergy_def {Ω : Type*} [MeasurableSpace Ω]
    (E : FiniteMeasure Ω → EReal) (P : Set Ω) (σ : FiniteMeasure Ω) :
    constrainedEnergy E P σ = E σ + indicatorEReal P σ := by
  rfl

theorem le_constrainedEnergy {Ω : Type*} [MeasurableSpace Ω]
    (E : FiniteMeasure Ω → EReal) (P : Set Ω) (σ : FiniteMeasure Ω) :
    E σ ≤ constrainedEnergy E P σ := by
  rw [constrainedEnergy_def]
  calc E σ = E σ + 0 := (add_zero _).symm
    _ ≤ E σ + indicatorEReal P σ := add_le_add_right (indicatorEReal_nonneg P σ) _

theorem constrainedEnergy_eq_of_compl_null {Ω : Type*} [MeasurableSpace Ω]
    (E : FiniteMeasure Ω → EReal) {P : Set Ω} {σ : FiniteMeasure Ω}
    (h : (σ : Measure Ω) Pᶜ = 0) : constrainedEnergy E P σ = E σ := by
  rw [constrainedEnergy_def, indicatorEReal_eq_zero h, add_zero]

/-! ### Orientation-position space and relaxed Reeds–Shepp metric -/

/-- The orientation-position (roto-translation) homogeneous space `𝕄_d = ℝ^d × S^{d-1}`
(Section 3.1). -/
abbrev RotoTrans (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- A lifted trajectory `γ = (h, ξ) ∈ Υ` with continuous amplitude `h : [0, 1] → ℝ` and
orientation-position path `ξ : [0, 1] → 𝕄_d` continuous where `h ≠ 0` (Section 3.1). -/
structure RotoTransTrajectory (d : ℕ) where
  /-- Continuous amplitude weight `h ∈ C([0, 1], ℝ)`. -/
  amplitude : C(unitInterval, ℝ)
  /-- Orientation-position curve `ξ : [0, 1] → 𝕄_d`. -/
  path : unitInterval → RotoTrans d
  /-- Continuity of `ξ` on the nonvanishing locus `{t | h(t) ≠ 0}`. -/
  continuousOn_path : ContinuousOn path {t : unitInterval | amplitude t ≠ 0}

/-- The relaxed Reeds–Shepp metric tensor matrix `g_{ij}(θ)` in `(x, y, θ)` coordinates
(Section 3.2 and Appendix C). -/
def reedsSheppMatrix (ε ξ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ ^ 2 + ε⁻¹ ^ 2 * Real.sin θ ^ 2, (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ, 0;
     (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ, Real.sin θ ^ 2 + ε⁻¹ ^ 2 * Real.cos θ ^ 2, 0;
     0, 0, ξ ^ 2]

/-- The contravariant inverse `g^{ij}(θ)` of the relaxed Reeds–Shepp metric tensor
(Appendix C). -/
def reedsSheppInvMatrix (ε ξ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ ^ 2 + ε ^ 2 * Real.sin θ ^ 2, (1 - ε ^ 2) * Real.cos θ * Real.sin θ, 0;
     (1 - ε ^ 2) * Real.cos θ * Real.sin θ, Real.sin θ ^ 2 + ε ^ 2 * Real.cos θ ^ 2, 0;
     0, 0, ξ⁻¹ ^ 2]

theorem reedsSheppMatrix_def (ε ξ θ : ℝ) :
    reedsSheppMatrix ε ξ θ =
      !![Real.cos θ ^ 2 + ε⁻¹ ^ 2 * Real.sin θ ^ 2, (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ, 0;
         (1 - ε⁻¹ ^ 2) * Real.cos θ * Real.sin θ, Real.sin θ ^ 2 + ε⁻¹ ^ 2 * Real.cos θ ^ 2, 0;
         0, 0, ξ ^ 2] := by
  rfl

theorem reedsSheppInvMatrix_def (ε ξ θ : ℝ) :
    reedsSheppInvMatrix ε ξ θ =
      !![Real.cos θ ^ 2 + ε ^ 2 * Real.sin θ ^ 2, (1 - ε ^ 2) * Real.cos θ * Real.sin θ, 0;
         (1 - ε ^ 2) * Real.cos θ * Real.sin θ, Real.sin θ ^ 2 + ε ^ 2 * Real.cos θ ^ 2, 0;
         0, 0, ξ⁻¹ ^ 2] := by
  rfl

/-- The relaxed Reeds–Shepp bilinear form `g_{(x,y,θ)}(v, w)` on `ℝ³`. -/
def reedsSheppBilin (ε ξ θ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, reedsSheppMatrix ε ξ θ i j * v i * w j

theorem reedsSheppBilin_def (ε ξ θ : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppBilin ε ξ θ v w =
      ∑ i : Fin 3, ∑ j : Fin 3, reedsSheppMatrix ε ξ θ i j * v i * w j := by
  rfl

/-- The relaxed Reeds–Shepp quadratic form `g_{(x,y,θ)}(v, v)` computed from `g_{ij}`. -/
def reedsSheppQuad (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  reedsSheppBilin ε ξ θ v v

theorem reedsSheppQuad_def (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppQuad ε ξ θ v = reedsSheppBilin ε ξ θ v v := by
  rfl

/-- The defining expression `|ẋ · e_θ|² + ε⁻² |ẋ ∧ e_θ|² + ξ² |θ̇|²` for the relaxed
Reeds–Shepp metric (Definition 3.4, Section 3.2). -/
def reedsSheppFormula (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (v 0 * Real.cos θ + v 1 * Real.sin θ) ^ 2 +
    ε⁻¹ ^ 2 * (v 0 * Real.sin θ - v 1 * Real.cos θ) ^ 2 +
    ξ ^ 2 * v 2 ^ 2

theorem reedsSheppFormula_def (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppFormula ε ξ θ v =
      (v 0 * Real.cos θ + v 1 * Real.sin θ) ^ 2 +
        ε⁻¹ ^ 2 * (v 0 * Real.sin θ - v 1 * Real.cos θ) ^ 2 +
        ξ ^ 2 * v 2 ^ 2 := by
  rfl

/-- The matrix tensor form `g_{ij} v^i v^j` coincides identically with the defining expression
`|ẋ · e_θ|² + ε⁻² |ẋ ∧ e_θ|² + ξ² |θ̇|²`. -/
theorem reedsSheppQuad_eq_reedsSheppFormula (ε ξ θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reedsSheppQuad ε ξ θ v = reedsSheppFormula ε ξ θ v := by
  simp only [reedsSheppQuad_def, reedsSheppBilin_def, reedsSheppMatrix_def, reedsSheppFormula_def,
    Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

end Papers.arxiv_2507_10359
