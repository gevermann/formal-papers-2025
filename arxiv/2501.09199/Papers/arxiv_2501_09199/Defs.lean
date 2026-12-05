module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
public import PaperLib.Analysis.Complex.LogarithmicPotential.Basic
public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import PaperLib.Analysis.Complex.MeasureCauchyTransform.PolynomialZero
public import PaperLib.Probability.Distributions.EquilibriumArcsine
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Core Definitions for arXiv:2501.09199

Foundational notation and canonical-carrier helpers for Martínez-Finkelshtein and Rakhmanov (2025),
*"Weighted equilibrium and the flow of derivatives of polynomials"*, `arXiv:2501.09199`.
-/

public section

open Filter MeasureTheory Metric Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Fundamental intervals, measure classes, and constants -/

/-- The reference compact interval `Δ = [-1, 1] ⊂ ℝ`. -/
def deltaSet : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `deltaSet`. -/
theorem deltaSet_def : deltaSet = Set.Icc (-1 : ℝ) 1 := by rfl

/-- Membership characterization for `deltaSet`. -/
@[simp]
theorem mem_deltaSet_iff (x : ℝ) : x ∈ deltaSet ↔ -1 ≤ x ∧ x ≤ 1 := by rfl

/-- `deltaSet` is compact. -/
theorem isCompact_deltaSet : IsCompact deltaSet := isCompact_Icc

/-- `deltaSet` is closed. -/
theorem isClosed_deltaSet : IsClosed deltaSet := isClosed_Icc

/-- The class `𝓜_τ(F)` of finite Borel measures on `ℝ` of total mass `τ ≥ 0` supported on
`F`. -/
def IsMassSupported (τ : ℝ) (μ : Measure ℝ) (F : Set ℝ) : Prop :=
  0 ≤ τ ∧ IsFiniteMeasure μ ∧ μ Set.univ = ENNReal.ofReal τ ∧ μ Fᶜ = 0

/-- Characterization of `IsMassSupported`. -/
@[simp]
theorem isMassSupported_iff (τ : ℝ) (μ : Measure ℝ) (F : Set ℝ) :
    IsMassSupported τ μ F ↔
      0 ≤ τ ∧ IsFiniteMeasure μ ∧ μ Set.univ = ENNReal.ofReal τ ∧ μ Fᶜ = 0 := by rfl

/-- Nonnegativity of the mass parameter in `IsMassSupported`. -/
theorem IsMassSupported.nonneg {τ : ℝ} {μ : Measure ℝ} {F : Set ℝ}
    (h : IsMassSupported τ μ F) : 0 ≤ τ := h.1

/-- `IsFiniteMeasure` from `IsMassSupported`. -/
theorem IsMassSupported.isFiniteMeasure {τ : ℝ} {μ : Measure ℝ} {F : Set ℝ}
    (h : IsMassSupported τ μ F) : IsFiniteMeasure μ := h.2.1

/-- Real total mass of a measure in `IsMassSupported τ μ F`. -/
theorem IsMassSupported.measureReal_univ {τ : ℝ} {μ : Measure ℝ} {F : Set ℝ}
    (h : IsMassSupported τ μ F) : μ.real Set.univ = τ := by
  rw [measureReal_def, h.2.2.1, ENNReal.toReal_ofReal h.1]

/-- Support enclosure for closed `F` in `IsMassSupported`. -/
theorem IsMassSupported.support_subset {τ : ℝ} {μ : Measure ℝ} {F : Set ℝ}
    (h : IsMassSupported τ μ F) (hF : IsClosed F) : μ.support ⊆ F :=
  Measure.support_subset_of_isClosed hF (mem_ae_iff.2 h.2.2.2)

/-- The entropy constant `c_t = t log t + (1 - t) log (1 - t)` from `\eqref{defc}`. -/
noncomputable def cConst (t : ℝ) : ℝ := t * Real.log t + (1 - t) * Real.log (1 - t)

/-- Definitional unfolding of `cConst`. -/
theorem cConst_def (t : ℝ) : cConst t = t * Real.log t + (1 - t) * Real.log (1 - t) := by rfl

/-- At `t = 0`, `cConst 0 = 0`. -/
@[simp]
theorem cConst_zero : cConst 0 = 0 := by simp [cConst_def]

/-- Relation `cConst t = -Real.binEntropy t`. -/
theorem cConst_eq_neg_binEntropy (t : ℝ) : cConst t = -Real.binEntropy t := by
  rw [cConst_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- Closed-form equilibrium constant value from `\eqref{valueM}`:
`log 2 - ((1 + t)/2) log(1 + t) - ((1 - t)/2) log(1 - t)`. -/
noncomputable def valueMExpr (t : ℝ) : ℝ :=
  Real.log 2 - ((1 + t) / 2) * Real.log (1 + t) - ((1 - t) / 2) * Real.log (1 - t)

/-- Definitional unfolding of `valueMExpr`. -/
theorem valueMExpr_def (t : ℝ) :
    valueMExpr t =
      Real.log 2 - ((1 + t) / 2) * Real.log (1 + t) - ((1 - t) / 2) * Real.log (1 - t) := by rfl

/-- At `t = 0`, `valueMExpr 0 = Real.log 2`. -/
@[simp]
theorem valueMExpr_zero : valueMExpr 0 = Real.log 2 := by simp [valueMExpr_def]

/-! ### The external field `φ_t` and admissible external fields -/

/-- The `t`-dependent external field `φ_t(x) = (t / 2) log(1 / |x² - 1|)` on `(-1, 1)` from
`\eqref{phi}`, extended continuously to `⊤` at `±1` when `t > 0` and `0` when `t = 0`. -/
noncomputable def phiField (t x : ℝ) : EReal :=
  if |x| < 1 then (((t / 2) * Real.log (1 / |x ^ 2 - 1|) : ℝ) : EReal)
  else if t = 0 then 0 else ⊤

/-- Definitional unfolding of `phiField`. -/
theorem phiField_def (t x : ℝ) :
    phiField t x =
      if |x| < 1 then (((t / 2) * Real.log (1 / |x ^ 2 - 1|) : ℝ) : EReal)
      else if t = 0 then 0 else ⊤ := by rfl

/-- Evaluation of `phiField` inside `(-1, 1)`. -/
theorem phiField_of_mem_Ioo {t x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    phiField t x = (((t / 2) * Real.log (1 / |x ^ 2 - 1|) : ℝ) : EReal) := by
  have habs : |x| < 1 := abs_lt.2 hx
  simp [phiField_def, habs]

/-- At `t = 0`, `phiField 0 x = 0` on `[-1, 1]` (indeed everywhere). -/
@[simp]
theorem phiField_zero (x : ℝ) : phiField 0 x = 0 := by
  simp [phiField_def]

/-- For `t > 0` and `1 ≤ |x|`, `phiField t x = ⊤`. -/
theorem phiField_of_one_le_abs {t x : ℝ} (ht : 0 < t) (hx : 1 ≤ |x|) :
    phiField t x = ⊤ := by
  simp [phiField_def, not_lt.2 hx, ht.ne']

/-- Symmetry `phiField t (-x) = phiField t x`. -/
@[simp]
theorem phiField_neg (t x : ℝ) : phiField t (-x) = phiField t x := by
  simp [phiField_def]

/-- On `ℝ`, for `0 ≤ t`, `0 ≤ phiField t x`. -/
theorem phiField_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : (0 : EReal) ≤ phiField t x := by
  rw [phiField_def]
  split_ifs with h1 h2
  · have hxsq : x ^ 2 < 1 := by nlinarith [abs_lt.1 h1]
    have hpos : 0 < 1 - x ^ 2 := sub_pos.2 hxsq
    have hle : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
    have habs : |x ^ 2 - 1| = 1 - x ^ 2 := by rw [abs_sub_comm, abs_of_pos hpos]
    have hdiv : 1 ≤ 1 / |x ^ 2 - 1| := by rw [habs, one_div]; exact (one_le_inv₀ hpos).2 hle
    exact EReal.coe_nonneg.2 (mul_nonneg (by linarith) (Real.log_nonneg hdiv))
  · exact le_rfl
  · exact le_top

/-- An admissible external field on `Δ = [-1, 1]`: lower semicontinuous, bounded away from `⊥`,
and finite on `(-1, 1)`. -/
def IsAdmissibleField (φ : ℝ → EReal) : Prop :=
  LowerSemicontinuousOn φ deltaSet ∧ (∀ x ∈ deltaSet, ⊥ < φ x) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, φ x < ⊤)

/-- Characterization of `IsAdmissibleField`. -/
theorem isAdmissibleField_iff (φ : ℝ → EReal) :
    IsAdmissibleField φ ↔ LowerSemicontinuousOn φ deltaSet ∧ (∀ x ∈ deltaSet, ⊥ < φ x) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, φ x < ⊤) := by rfl

/-- A continuous external field on `Δ = [-1, 1]` (taking values in `ℝ ∪ {+∞}`, continuous in
`EReal`, and finite on `(-1, 1)`). -/
def IsContinuousField (φ : ℝ → EReal) : Prop :=
  ContinuousOn φ deltaSet ∧ (∀ x ∈ deltaSet, ⊥ < φ x) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, φ x < ⊤)

/-- Characterization of `IsContinuousField`. -/
theorem isContinuousField_iff (φ : ℝ → EReal) :
    IsContinuousField φ ↔ ContinuousOn φ deltaSet ∧ (∀ x ∈ deltaSet, ⊥ < φ x) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, φ x < ⊤) := by rfl

/-- Every `IsContinuousField` is admissible. -/
theorem IsContinuousField.isAdmissibleField {φ : ℝ → EReal} (h : IsContinuousField φ) :
    IsAdmissibleField φ :=
  ⟨h.1.lowerSemicontinuousOn, h.2.1, h.2.2⟩

/-- Any continuous real function on `deltaSet` induces a continuous field. -/
theorem isContinuousField_ofReal {f : ℝ → ℝ} (hf : ContinuousOn f deltaSet) :
    IsContinuousField (fun x ↦ (f x : EReal)) :=
  ⟨continuous_coe_real_ereal.comp_continuousOn hf, fun x _ ↦ EReal.bot_lt_coe (f x),
    fun x _ ↦ EReal.coe_lt_top (f x)⟩

/-- For `t ≥ 0`, `phiField t` is a continuous external field on `deltaSet`. -/
theorem isContinuousField_phiField {t : ℝ} (ht : 0 ≤ t) : IsContinuousField (phiField t) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | htpos
    · have heq : Set.EqOn (phiField 0) (fun _ ↦ (0 : EReal)) deltaSet := fun x _ ↦ phiField_zero x
      exact continuousOn_const.congr heq
    · intro x hx
      by_cases habs : |x| < 1
      · have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := isOpen_Ioo.mem_nhds (abs_lt.1 habs)
        have hxsq : x ^ 2 < 1 := by nlinarith [abs_lt.1 habs]
        have hpos : 0 < |x ^ 2 - 1| := abs_pos.2 (sub_ne_zero.2 hxsq.ne)
        have hcontR : ContinuousAt (fun y : ℝ ↦ (t / 2) * Real.log (1 / |y ^ 2 - 1|)) x := by
          have hden : ContinuousAt (fun y : ℝ ↦ |y ^ 2 - 1|) x :=
            (continuousAt_id.pow 2 |>.sub continuousAt_const).abs
          have hlog : ContinuousAt (fun y : ℝ ↦ Real.log (1 / |y ^ 2 - 1|)) x :=
            (continuousAt_const.div hden hpos.ne').log (div_pos one_pos hpos).ne'
          exact continuousAt_const.mul hlog
        have hev : phiField t =ᶠ[𝓝 x]
            Real.toEReal ∘ fun y : ℝ ↦ (t / 2) * Real.log (1 / |y ^ 2 - 1|) := by
          filter_upwards [hnhds] with y hy
          exact phiField_of_mem_Ioo hy
        exact ((continuous_coe_real_ereal.continuousAt.comp hcontR).congr_of_eventuallyEq
          hev).continuousWithinAt
      · have hxabs : |x| = 1 := le_antisymm (abs_le.2 hx) (not_lt.1 habs)
        rw [ContinuousWithinAt, phiField_of_one_le_abs htpos hxabs.ge,
          EReal.tendsto_nhds_top_iff_real]
        intro M
        let δ : ℝ := Real.exp (-2 * (max M 0 + 1) / t)
        have hδ : 0 < δ := Real.exp_pos _
        have hden_tend : Tendsto (fun y : ℝ ↦ |y ^ 2 - 1|) (𝓝[deltaSet] x) (𝓝 0) := by
          have h0 : |x ^ 2 - 1| = 0 := by rw [← sq_abs, hxabs]; norm_num
          rw [← h0]
          exact ((continuousAt_id.pow 2 |>.sub continuousAt_const).abs.tendsto).mono_left
            nhdsWithin_le_nhds
        filter_upwards [hden_tend (Iio_mem_nhds hδ), self_mem_nhdsWithin] with y hyδ _
        by_cases hyabs : |y| < 1
        · have hysq : y ^ 2 < 1 := by nlinarith [abs_lt.1 hyabs]
          have hypos : 0 < |y ^ 2 - 1| := abs_pos.2 (sub_ne_zero.2 hysq.ne)
          have hlog_gt : Real.log |y ^ 2 - 1| < -2 * (max M 0 + 1) / t := by
            rw [← Real.log_exp (-2 * (max M 0 + 1) / t)]
            exact Real.log_lt_log hypos hyδ
          have hval : M < (t / 2) * Real.log (1 / |y ^ 2 - 1|) := by
            rw [one_div, Real.log_inv]
            have hmul := mul_lt_mul_of_pos_left (neg_lt_neg hlog_gt) (half_pos htpos)
            have heq : t / 2 * -(-2 * (max M 0 + 1) / t) = max M 0 + 1 := by
              field_simp [htpos.ne']
            linarith [le_max_left M 0]
          rw [phiField_of_mem_Ioo (abs_lt.1 hyabs)]
          exact EReal.coe_lt_coe_iff.2 hval
        · have hy1 : 1 ≤ |y| := not_lt.1 hyabs
          rw [phiField_of_one_le_abs htpos hy1]
          exact EReal.coe_lt_top M
  · intro x _
    exact lt_of_lt_of_le (by simp) (phiField_nonneg ht x)
  · intro x hx
    rw [phiField_of_mem_Ioo hx]
    exact EReal.coe_lt_top _

/-! ### The equilibrium density and measure `μ_t` from `\eqref{eqArcsine}` -/

/-- Density of `μ_t` from `\eqref{eqArcsine}`:
`(1/π) * √(1 - t² - x²) / (1 - x²)` on `(-1, 1)` (automatically `0` outside `[-√(1-t²), √(1-t²)]`),
extended by `0` outside `(-1, 1)`. -/
noncomputable def muTDensity (t x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (-1 : ℝ) 1 then
    Real.pi⁻¹ * (Real.sqrt (1 - t ^ 2 - x ^ 2) / (1 - x ^ 2))
  else 0

/-- Definitional unfolding of `muTDensity`. -/
theorem muTDensity_def (t x : ℝ) :
    muTDensity t x =
      if x ∈ Set.Ioo (-1 : ℝ) 1 then
        Real.pi⁻¹ * (Real.sqrt (1 - t ^ 2 - x ^ 2) / (1 - x ^ 2))
      else 0 := by rfl

/-- `muTDensity t x` is everywhere nonnegative. -/
theorem muTDensity_nonneg (t x : ℝ) : 0 ≤ muTDensity t x := by
  rw [muTDensity_def]
  split_ifs with hx
  · have hden : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (div_nonneg (Real.sqrt_nonneg _) hden)
  · exact le_rfl

/-- Outside `[-√(1 - t²), √(1 - t²)]`, `muTDensity t x = 0`. -/
theorem muTDensity_eq_zero_of_abs_ge {t x : ℝ} (hx : Real.sqrt (1 - t ^ 2) ≤ |x|) :
    muTDensity t x = 0 := by
  rw [muTDensity_def]
  split_ifs with hIoo
  · have hsq : 1 - t ^ 2 ≤ x ^ 2 := by
      rcases le_or_gt (1 - t ^ 2) 0 with h0 | hpos
      · linarith [sq_nonneg x]
      · calc 1 - t ^ 2 = (Real.sqrt (1 - t ^ 2)) ^ 2 := (Real.sq_sqrt hpos.le).symm
          _ ≤ |x| ^ 2 := by nlinarith [Real.sqrt_nonneg (1 - t ^ 2)]
          _ = x ^ 2 := sq_abs x
    have hnonpos : 1 - t ^ 2 - x ^ 2 ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos, zero_div, mul_zero]
  · rfl

/-- At `t = 0`, `muTDensity 0 x = equilibriumArcsineDensity x` on `(-1, 1)`. -/
theorem muTDensity_zero_eq_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    muTDensity 0 x = equilibriumArcsineDensity x := by
  simp only [muTDensity_def, hx, ↓reduceIte, equilibriumArcsineDensity_def]
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : 1 - (0 : ℝ) ^ 2 - x ^ 2 = 1 - x ^ 2 := by ring
  rw [hsq]
  set s := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hmul : 1 - x ^ 2 = s * s := (Real.mul_self_sqrt hpos.le).symm
  rw [hmul]
  field_simp [Real.pi_pos.ne', hs.ne']

/-- `muTDensity t` is Borel measurable. -/
theorem measurable_muTDensity (t : ℝ) : Measurable (muTDensity t) := by
  unfold muTDensity
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- The limiting measure `μ_t` from `\eqref{eqArcsine}`. -/
noncomputable def muTMeasure (t : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (muTDensity t x)

/-- Definitional unfolding of `muTMeasure`. -/
theorem muTMeasure_def (t : ℝ) :
    muTMeasure t = volume.withDensity fun x ↦ ENNReal.ofReal (muTDensity t x) := by rfl

/-- At `t = 0`, `muTMeasure 0` equals `equilibriumArcsineMeasure`. -/
theorem muTMeasure_zero : muTMeasure 0 = equilibriumArcsineMeasure := by
  rw [muTMeasure_def, equilibriumArcsineMeasure_eq_withDensity,
    ← withDensity_indicator measurableSet_Ioc]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 ∧ x ≠ -1 :=
    (Measure.ae_ne volume 1).and (Measure.ae_ne volume (-1))
  filter_upwards [hae] with x ⟨hx1, hxm1⟩
  by_cases hx : x ∈ Set.Ioc (-1 : ℝ) 1
  · have hxIoo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rw [Set.indicator_of_mem hx, muTDensity_zero_eq_of_mem_Ioo hxIoo]
  · have hnot : x ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ hx ⟨h.1, h.2.le⟩
    simp [Set.indicator_of_notMem hx, muTDensity_def, hnot]

/-- For `t ∈ [0, 1)`, `muTMeasure t` vanishes outside `[-√(1 - t²), √(1 - t²)]`. -/
theorem muTMeasure_compl_Icc_sqrt_eq_zero (t : ℝ) :
    muTMeasure t (Set.Icc (-Real.sqrt (1 - t ^ 2)) (Real.sqrt (1 - t ^ 2)))ᶜ = 0 := by
  rw [muTMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
  have habs : Real.sqrt (1 - t ^ 2) < |x| := by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith [Real.sqrt_nonneg (1 - t ^ 2)])]; linarith
    · exact lt_of_lt_of_le h (le_abs_self x)
  rw [muTDensity_eq_zero_of_abs_ge habs.le, ENNReal.ofReal_zero]
  rfl

/-- For `0 < t`, `muTMeasure t` is dominated by a constant multiple of
`uniformMeasure (-1) 1`. -/
theorem muTMeasure_le_smul_uniformMeasure {t : ℝ} (ht0 : 0 < t) :
    ∃ c : ℝ≥0, muTMeasure t ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
  let C : ℝ := 2 * (Real.pi * t ^ 2)⁻¹
  let c : ℝ≥0 := Real.toNNReal C
  refine ⟨c, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [muTMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul,
    uniformMeasure_neg_one_one_eq_smul_Icc, smul_apply, smul_eq_mul,
    Measure.restrict_apply hs]
  have h2 : (2 : ℝ≥0∞)⁻¹ * volume (s ∩ deltaSet) =
      ∫⁻ x in s, (deltaSet).indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) x ∂volume := by
    rw [deltaSet_def, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
      Set.inter_comm s (Set.Icc (-1 : ℝ) 1), mul_comm]
  rw [deltaSet_def] at h2
  rw [h2, ← lintegral_const_mul _ (Measurable.indicator measurable_const measurableSet_Icc)]
  refine setLIntegral_mono' hs fun x _ ↦ ?_
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    rw [Set.indicator_of_mem hxIcc]
    have hbd : muTDensity t x ≤ (Real.pi * t ^ 2)⁻¹ := by
      simp only [muTDensity_def, hx, ↓reduceIte]
      by_cases hnum : 1 - t ^ 2 - x ^ 2 ≤ 0
      · rw [Real.sqrt_eq_zero_of_nonpos hnum, zero_div, mul_zero]; positivity
      · push Not at hnum
        have hden : t ^ 2 < 1 - x ^ 2 := by linarith
        have hsqrt : Real.sqrt (1 - t ^ 2 - x ^ 2) ≤ 1 :=
          Real.sqrt_le_iff.2 ⟨zero_le_one, by nlinarith [sq_nonneg t, sq_nonneg x]⟩
        calc Real.pi⁻¹ * (Real.sqrt (1 - t ^ 2 - x ^ 2) / (1 - x ^ 2))
            ≤ Real.pi⁻¹ * (1 / t ^ 2) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div₀ zero_le_one hsqrt (sq_pos_of_pos ht0) hden.le) (by positivity)
          _ = (Real.pi * t ^ 2)⁻¹ := by ring
    have hC : 0 ≤ C := by positivity
    have hmulR : (Real.pi * t ^ 2)⁻¹ = C * 2⁻¹ := by dsimp [C]; ring
    calc ENNReal.ofReal (muTDensity t x)
        ≤ ENNReal.ofReal ((Real.pi * t ^ 2)⁻¹) := ENNReal.ofReal_le_ofReal hbd
      _ = ENNReal.ofReal (C * 2⁻¹) := by rw [hmulR]
      _ = ENNReal.ofReal C * (2 : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      _ = (c : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := rfl
  · simp only [muTDensity_def, hx, ↓reduceIte, ENNReal.ofReal_zero]
    exact zero_le

/-! ### Zero-capacity sets, finite logarithmic energy, and polynomial zero measures -/

/-- A subset `E ⊆ ℝ` has **zero (inner) logarithmic capacity** (`quasi-everywhere` negation)
when every compact subset `K ⊆ E` satisfies `Complex.logCapacity (Complex.ofReal '' K) = 0`. -/
def IsZeroCapacity (E : Set ℝ) : Prop :=
  ∀ K ⊆ E, IsCompact K → Complex.logCapacity (Complex.ofReal '' K) = 0

/-- Characterization of `IsZeroCapacity`. -/
theorem isZeroCapacity_iff (E : Set ℝ) :
    IsZeroCapacity E ↔
      ∀ K ⊆ E, IsCompact K → Complex.logCapacity (Complex.ofReal '' K) = 0 := by rfl

/-- The empty set has zero capacity. -/
@[simp]
theorem isZeroCapacity_empty : IsZeroCapacity ∅ := fun K hK _ ↦ by
  rw [Set.subset_empty_iff.1 hK, Set.image_empty, Complex.logCapacity_empty]

/-- Monotonicity of `IsZeroCapacity` under subsets. -/
theorem IsZeroCapacity.mono {A B : Set ℝ} (hAB : A ⊆ B) (hB : IsZeroCapacity B) :
    IsZeroCapacity A := fun K hKA hK ↦ hB K (hKA.trans hAB) hK

/-- Shifted nonnegative logarithmic kernel `log 2 - log |x - y|` on `[-1, 1] × [-1, 1]`. -/
noncomputable def shiftedLogKernel (x y : ℝ) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (Real.log 2 - Real.log |x - y|)

/-- Symmetry of `shiftedLogKernel`. -/
theorem shiftedLogKernel_symm (x y : ℝ) : shiftedLogKernel x y = shiftedLogKernel y x := by
  by_cases h : x = y
  · subst h; simp [shiftedLogKernel]
  · have h' : y ≠ x := fun h0 ↦ h h0.symm
    simp only [shiftedLogKernel, h, ↓reduceIte, h', abs_sub_comm]

/-- Measurability of `shiftedLogKernel` on `ℝ × ℝ`. -/
theorem measurable_shiftedLogKernel : Measurable (Function.uncurry shiftedLogKernel) := by
  have heq : Function.uncurry shiftedLogKernel =
      fun p : ℝ × ℝ ↦ if p.1 = p.2 then ⊤ else ENNReal.ofReal (Real.log 2 - Real.log |p.1 - p.2|) :=
    rfl
  rw [heq]
  exact Measurable.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    measurable_const (by fun_prop)

/-- Predicate stating that `μ : Measure ℝ` is finite, supported on `Δ = [-1, 1]`, and has finite
shifted logarithmic energy `∬ shiftedLogKernel d(μ × μ) < ⊤`. -/
def HasFiniteLogEnergyOnIcc (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ deltaSetᶜ = 0 ∧
    ∫⁻ p : ℝ × ℝ, shiftedLogKernel p.1 p.2 ∂(μ.prod μ) < ⊤

/-- Characterization of `HasFiniteLogEnergyOnIcc`. -/
theorem hasFiniteLogEnergyOnIcc_iff (μ : Measure ℝ) :
    HasFiniteLogEnergyOnIcc μ ↔
      IsFiniteMeasure μ ∧ μ deltaSetᶜ = 0 ∧
        ∫⁻ p : ℝ × ℝ, shiftedLogKernel p.1 p.2 ∂(μ.prod μ) < ⊤ := by rfl

/-- Real zero-counting measure `σ_{n,k} = (Q.empiricalIteratedDerivMeasure k).map Complex.re`
for a sequence of polynomials with real roots in `[-1, 1]`. -/
noncomputable def realIteratedDerivMeasure (Q : ℂ[X]) (k : ℕ) : Measure ℝ :=
  (Q.empiricalIteratedDerivMeasure k).map Complex.re

/-- Definitional unfolding of `realIteratedDerivMeasure`. -/
theorem realIteratedDerivMeasure_def (Q : ℂ[X]) (k : ℕ) :
    realIteratedDerivMeasure Q k = (Q.empiricalIteratedDerivMeasure k).map Complex.re := by rfl

/-- `realIteratedDerivMeasure Q k` is a finite measure on `ℝ`. -/
noncomputable instance instIsFiniteMeasureRealIteratedDerivMeasure (Q : ℂ[X]) (k : ℕ) :
    IsFiniteMeasure (realIteratedDerivMeasure Q k) := by
  rw [realIteratedDerivMeasure_def]
  exact Measure.isFiniteMeasure_map (Q.empiricalIteratedDerivMeasure k) Complex.re

/-- Total real mass of `realIteratedDerivMeasure Q k` when `0 < Q.natDegree` and
`k ≤ Q.natDegree`. -/
theorem realIteratedDerivMeasure_univ {Q : ℂ[X]} (hdeg : 0 < Q.natDegree) {k : ℕ}
    (hk : k ≤ Q.natDegree) :
    (realIteratedDerivMeasure Q k).real Set.univ =
      ((Q.natDegree - k : ℕ) : ℝ) / (Q.natDegree : ℝ) := by
  rw [realIteratedDerivMeasure_def, measureReal_def,
    Measure.map_apply Complex.continuous_re.measurable MeasurableSet.univ, Set.preimage_univ,
    ← measureReal_def, Polynomial.empiricalIteratedDerivMeasure_univ hdeg hk]

/-- When all roots of `Q` lie in `Complex.ofReal '' deltaSet`, `(realIteratedDerivMeasure Q k)`
is supported on `deltaSet`. -/
theorem realIteratedDerivMeasure_compl_deltaSet_eq_zero {Q : ℂ[X]}
    (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet) (k : ℕ) :
    realIteratedDerivMeasure Q k deltaSetᶜ = 0 := by
  have hconv : convexHull ℝ (Q.rootSet ℂ) ⊆ Complex.ofReal '' deltaSet := by
    have hconv_img : Convex ℝ (Complex.ofReal '' deltaSet) := by
      have : Complex.ofReal '' deltaSet = Complex.ofRealCLM '' deltaSet := rfl
      rw [this]
      exact (convex_Icc (-1 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
    exact convexHull_min hroots hconv_img
  have hsub : (Q.normalizedIteratedDeriv k).rootSet ℂ ⊆ Complex.ofReal '' deltaSet :=
    (Polynomial.rootSet_normalizedIteratedDeriv_subset_convexHull Q k).trans hconv
  have hsupp := (Polynomial.support_zeroCountingMeasure_subset_rootSet
    (Q.normalizedIteratedDeriv k)).trans hsub
  have hnull : Q.empiricalIteratedDerivMeasure k (Complex.ofReal '' deltaSet)ᶜ = 0 := by
    rw [Polynomial.empiricalIteratedDerivMeasure_def, smul_apply, smul_eq_mul]
    have hz : (Q.normalizedIteratedDeriv k).zeroCountingMeasure (Complex.ofReal '' deltaSet)ᶜ =
        0 :=
      measure_mono_null (Set.compl_subset_compl.2 hsupp) Measure.measure_compl_support
    rw [hz, mul_zero]
  rw [realIteratedDerivMeasure_def, deltaSet_def,
    Measure.map_apply Complex.continuous_re.measurable measurableSet_Icc.compl]
  refine measure_mono_null (fun z hz ↦ ?_) hnull
  intro ⟨x, hx, hxz⟩
  rw [Set.mem_preimage, Set.mem_compl_iff] at hz
  apply hz
  rw [← hxz, Complex.ofReal_re]
  exact hx

/-- When all roots of `Q` lie in `Complex.ofReal '' deltaSet`, pushing forward
`realIteratedDerivMeasure Q k` along `Complex.ofReal` recovers `Q.empiricalIteratedDerivMeasure k`.
-/
theorem realIteratedDerivMeasure_map_ofReal {Q : ℂ[X]}
    (hroots : Q.rootSet ℂ ⊆ Complex.ofReal '' deltaSet) (k : ℕ) :
    (realIteratedDerivMeasure Q k).map Complex.ofReal = Q.empiricalIteratedDerivMeasure k := by
  have hconv : convexHull ℝ (Q.rootSet ℂ) ⊆ Complex.ofReal '' deltaSet := by
    have : Complex.ofReal '' deltaSet = Complex.ofRealCLM '' deltaSet := rfl
    rw [this]
    exact convexHull_min hroots
      ((convex_Icc (-1 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap)
  have hreal : ∀ z ∈ (Q.normalizedIteratedDeriv k).rootSet ℂ, z.im = 0 := fun z hz ↦ by
    obtain ⟨x, _, hxz⟩ :=
      hconv (Polynomial.rootSet_normalizedIteratedDeriv_subset_convexHull Q k hz)
    rw [← hxz]; simp
  rw [realIteratedDerivMeasure_def, Polynomial.empiricalIteratedDerivMeasure_def,
    Measure.map_smul _ Complex.continuous_re.measurable.aemeasurable,
    Measure.map_smul _ Complex.measurable_ofReal.aemeasurable,
    Polynomial.zeroCountingMeasure_map_re_map_ofReal_eq_self_of_subset_real hreal]

end Papers.arxiv_2501_09199
