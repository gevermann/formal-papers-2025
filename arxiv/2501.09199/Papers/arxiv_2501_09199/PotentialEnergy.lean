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

public import PaperLib.Analysis.Complex.LogarithmicPotential.Energy
public import Papers.arxiv_2501_09199.Defs

import all Papers.arxiv_2501_09199.Defs
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Logarithmic Energy, Capacity Bridges, and Lower-Semicontinuity Tools

Shifted nonnegative logarithmic energy on `Δ = [-1, 1]`, Frullani–Gaussian strict positive
definiteness for all finite-energy measures on `[-1, 1]`, energy-to-capacity and Fekete
capacity-to-energy theorems, and monotone Lipschitz infimal-convolution approximation of lower
semicontinuous external fields.

## Main declarations

* `Papers.arxiv_2501_09199.shiftedLogEnergy`, `extLogPotential_eq_lintegral_shiftedLogKernel`,
  `nullSingletonClass_of_hasFiniteLogEnergyOnIcc`, `tonelli_extLogPotential_of_hasFiniteLogEnergy`:
  bridges between the shifted kernel energy, `extLogPotential`, and `logMutualEnergy`.
* `Papers.arxiv_2501_09199.shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc`,
  `Papers.arxiv_2501_09199.hasFiniteLogEnergyOnIcc_add`,
  `Papers.arxiv_2501_09199.logEnergy_add_sub_two_mul_pos_of_hasFiniteLogEnergyOnIcc`:
  energy Cauchy–Schwarz and strict positive definiteness for general finite-energy measures.
* `Papers.arxiv_2501_09199.logCapacity_pos_of_hasFiniteLogEnergyOnIcc`,
  `Papers.arxiv_2501_09199.measure_eq_zero_of_isZeroCapacity_of_hasFiniteLogEnergyOnIcc`:
  positive-capacity support of finite-energy measures.
* `Papers.arxiv_2501_09199.IsCompact.exists_isMinOn_lowerSemicontinuousOn_ereal`,
  `Papers.arxiv_2501_09199.lsc_infConv_monotone_approx`:
  minimum attainment and monotone continuous approximation of lower semicontinuous fields.

## Source correspondence

Foundational logarithmic potential theory supporting Section 2 of `arXiv:2501.09199`
(`main.tex`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Shifted logarithmic energy and potential bridges on `[-1, 1]` -/

/-- Definitional unfolding of `shiftedLogKernel`. -/
theorem shiftedLogKernel_def (x y : ℝ) :
    shiftedLogKernel x y =
      if x = y then ⊤ else ENNReal.ofReal (Real.log 2 - Real.log |x - y|) := by
  rfl

/-- Diagonal evaluation of `shiftedLogKernel`. -/
@[simp]
theorem shiftedLogKernel_self (x : ℝ) : shiftedLogKernel x x = ⊤ := by
  simp [shiftedLogKernel_def]

/-- Off-diagonal evaluation of `shiftedLogKernel`. -/
theorem shiftedLogKernel_of_ne {x y : ℝ} (hxy : x ≠ y) :
    shiftedLogKernel x y = ENNReal.ofReal (Real.log 2 - Real.log |x - y|) := by
  simp [shiftedLogKernel_def, hxy]

/-- Measurability of `shiftedLogKernel x` for fixed `x : ℝ`. -/
theorem measurable_shiftedLogKernel_apply (x : ℝ) : Measurable (shiftedLogKernel x) :=
  measurable_shiftedLogKernel.comp (measurable_const.prodMk measurable_id)

private lemma abs_sub_le_two_of_mem_deltaSet {x y : ℝ} (hx : x ∈ deltaSet) (hy : y ∈ deltaSet) :
    |x - y| ≤ 2 := by
  rw [mem_deltaSet_iff] at hx hy
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma shiftedLogKernel_add_posLog {x y : ℝ} (hx : x ∈ deltaSet) (hy : y ∈ deltaSet) :
    shiftedLogKernel x y + ENNReal.ofReal (log⁺ ‖(x : ℂ) - (y : ℂ)‖) =
      extLogPosKernel (x : ℂ) (y : ℂ) + ENNReal.ofReal (Real.log 2) := by
  have hnorm : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases hxy : x = y
  · subst hxy; simp [shiftedLogKernel_self, extLogPosKernel_self]
  · have hxyC : (x : ℂ) ≠ (y : ℂ) := fun h ↦ hxy (Complex.ofReal_injective h)
    have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
    have hlog_le : Real.log |x - y| ≤ Real.log 2 :=
      Real.log_le_log hpos (abs_sub_le_two_of_mem_deltaSet hx hy)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [shiftedLogKernel_of_ne hxy, extLogPosKernel_of_ne_eq_neg_log hxyC, hnorm,
      ← ENNReal.ofReal_add (sub_nonneg.2 hlog_le) Real.posLog_nonneg,
      ← ENNReal.ofReal_add (le_max_right _ _) hlog2]
    congr 1
    rw [Real.posLog_apply]
    rcases le_or_gt |x - y| 1 with h1 | h1
    · have hlog_np : Real.log |x - y| ≤ 0 := Real.log_nonpos hpos.le h1
      rw [max_eq_left hlog_np, max_eq_left (neg_nonneg.2 hlog_np)]; ring
    · have hlog_nn : 0 ≤ Real.log |x - y| := Real.log_nonneg h1.le
      rw [max_eq_right hlog_nn, max_eq_right (neg_nonpos.2 hlog_nn)]; ring

/-- Shifted nonnegative logarithmic energy `∬ (log 2 - log |x - y|) d(μ × ν)` in `ℝ≥0∞`. -/
noncomputable def shiftedLogEnergy (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × ℝ, shiftedLogKernel p.1 p.2 ∂(μ.prod ν)

/-- Definitional unfolding of `shiftedLogEnergy`. -/
theorem shiftedLogEnergy_def (μ ν : Measure ℝ) :
    shiftedLogEnergy μ ν = ∫⁻ p : ℝ × ℝ, shiftedLogKernel p.1 p.2 ∂(μ.prod ν) := by
  rfl

/-- Symmetry of `shiftedLogEnergy` for `SFinite` measures. -/
theorem shiftedLogEnergy_symm (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    shiftedLogEnergy μ ν = shiftedLogEnergy ν μ := by
  rw [shiftedLogEnergy_def, shiftedLogEnergy_def,
    lintegral_prod_symm (fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2)
      measurable_shiftedLogKernel.aemeasurable,
    lintegral_prod (fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2)
      measurable_shiftedLogKernel.aemeasurable]
  exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ shiftedLogKernel_symm x y

/-- Tonelli representation of `shiftedLogEnergy`. -/
theorem shiftedLogEnergy_eq_lintegral_lintegral (μ ν : Measure ℝ) [SFinite ν] :
    shiftedLogEnergy μ ν = ∫⁻ x, (∫⁻ y, shiftedLogKernel x y ∂ν) ∂μ := by
  rw [shiftedLogEnergy_def, lintegral_prod (fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2)
    measurable_shiftedLogKernel.aemeasurable]

/-- Bridge between `extLogPotential ν (x : ℂ)` and `∫⁻ y, shiftedLogKernel x y ∂ν` for finite
measures supported on `deltaSet = [-1, 1]` and `x ∈ deltaSet`. -/
theorem extLogPotential_eq_lintegral_shiftedLogKernel {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν deltaSetᶜ = 0) {x : ℝ} (hx : x ∈ deltaSet) :
    extLogPotential ν (x : ℂ) =
      ((∫⁻ y, shiftedLogKernel x y ∂ν : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal (Real.log 2) * ν Set.univ : ℝ≥0∞) : EReal) := by
  have hmeas_p : Measurable fun w : ℂ ↦ ENNReal.ofReal (log⁺ ‖(x : ℂ) - w‖) := by fun_prop
  have hsum : ∫⁻ y, shiftedLogKernel x y ∂ν + ∫⁻ y, ENNReal.ofReal (log⁺ ‖(x : ℂ) - (y : ℂ)‖) ∂ν =
      ∫⁻ y, extLogPosKernel (x : ℂ) (y : ℂ) ∂ν + ENNReal.ofReal (Real.log 2) * ν Set.univ := by
    rw [← lintegral_add_left (measurable_shiftedLogKernel_apply x)]
    have hae : (fun y ↦ shiftedLogKernel x y + ENNReal.ofReal (log⁺ ‖(x : ℂ) - (y : ℂ)‖)) =ᵐ[ν]
        fun y ↦ extLogPosKernel (x : ℂ) (y : ℂ) + ENNReal.ofReal (Real.log 2) := by
      filter_upwards [mem_ae_iff.2 hν] with y hy using shiftedLogKernel_add_posLog hx hy
    rw [lintegral_congr_ae hae, lintegral_add_right _ measurable_const, lintegral_const]
  have hfinB : ∫⁻ y, ENNReal.ofReal (log⁺ ‖(x : ℂ) - (y : ℂ)‖) ∂ν < ⊤ := by
    calc ∫⁻ y, ENNReal.ofReal (log⁺ ‖(x : ℂ) - (y : ℂ)‖) ∂ν
        ≤ ∫⁻ _y, ENNReal.ofReal (Real.log 2) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [mem_ae_iff.2 hν] with y hy
          refine ENNReal.ofReal_le_ofReal
            ((Real.posLog_le_posLog (by linarith [norm_nonneg ((x : ℂ) - (y : ℂ))]) ?_).trans_eq
              (Real.posLog_eq_log (by norm_num)))
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact abs_sub_le_two_of_mem_deltaSet hx hy
      _ = ENNReal.ofReal (Real.log 2) * ν Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  have hfinD : ENNReal.ofReal (Real.log 2) * ν Set.univ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  rw [extLogPotential_def, extLogPotentialℂ_def,
    lintegral_map (measurable_extLogPosKernel _) Complex.measurable_ofReal,
    lintegral_map hmeas_p Complex.measurable_ofReal]
  lift ∫⁻ y, ENNReal.ofReal (log⁺ ‖(x : ℂ) - (y : ℂ)‖) ∂ν to ℝ≥0 using hfinB.ne with b
  lift ENNReal.ofReal (Real.log 2) * ν Set.univ to ℝ≥0 using hfinD.ne with d
  by_cases hA : ∫⁻ y, shiftedLogKernel x y ∂ν = ⊤
  · have hC : ∫⁻ y, extLogPosKernel (x : ℂ) (y : ℂ) ∂ν = ⊤ := by
      have h1 : (⊤ : ℝ≥0∞) = ∫⁻ y, extLogPosKernel (x : ℂ) (y : ℂ) ∂ν + (d : ℝ≥0∞) := by
        simpa [hA] using hsum
      by_contra hne
      exact ENNReal.add_ne_top.2 ⟨hne, ENNReal.coe_ne_top⟩ h1.symm
    simp [hA, hC, EReal.coe_nnreal_eq_coe_real]
  · lift ∫⁻ y, shiftedLogKernel x y ∂ν to ℝ≥0 using hA with a
    have hC_lt : ∫⁻ y, extLogPosKernel (x : ℂ) (y : ℂ) ∂ν < ⊤ :=
      (le_self_add.trans_eq hsum.symm).trans_lt
        (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)
    lift ∫⁻ y, extLogPosKernel (x : ℂ) (y : ℂ) ∂ν to ℝ≥0 using hC_lt.ne with c
    have hreal : (a : ℝ) + (b : ℝ) = (c : ℝ) + (d : ℝ) := by
      exact_mod_cast (ENNReal.coe_injective hsum : a + b = c + d)
    simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    congr 1; linarith

/-- Lower bound `-ν(ℝ) log 2 ≤ extLogPotential ν x` on `deltaSet`. -/
theorem neg_log_two_mul_le_extLogPotential {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν deltaSetᶜ = 0) {x : ℝ} (hx : x ∈ deltaSet) :
    -((ν.real Set.univ * Real.log 2 : ℝ) : EReal) ≤ extLogPotential ν (x : ℂ) := by
  rw [extLogPotential_eq_lintegral_shiftedLogKernel hν hx]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul : ENNReal.ofReal (Real.log 2) * ν Set.univ =
      ENNReal.ofReal (ν.real Set.univ * Real.log 2) := by
    rw [measureReal_def, mul_comm (ENNReal.toReal _), ENNReal.ofReal_mul hlog2,
      ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)]
  rw [hmul, EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg measureReal_nonneg hlog2),
    sub_eq_add_neg, ← EReal.coe_neg]
  simpa only [zero_add] using add_le_add (EReal.coe_ennreal_nonneg _) le_rfl

/-- Finiteness equivalence between `extLogPotential ν x` and `∫⁻ y, shiftedLogKernel x y ∂ν`
for `x ∈ deltaSet`. -/
theorem extLogPotential_lt_top_iff_lintegral_shiftedLogKernel {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν deltaSetᶜ = 0) {x : ℝ} (hx : x ∈ deltaSet) :
    extLogPotential ν (x : ℂ) < ⊤ ↔ ∫⁻ y, shiftedLogKernel x y ∂ν < ⊤ := by
  rw [extLogPotential_eq_lintegral_shiftedLogKernel hν hx]
  have hfin : ENNReal.ofReal (Real.log 2) * ν Set.univ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)
  lift ENNReal.ofReal (Real.log 2) * ν Set.univ to ℝ≥0 using hfin.ne with d
  rw [EReal.coe_nnreal_eq_coe_real, sub_eq_add_neg, ← EReal.coe_neg, lt_top_iff_ne_top,
    lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    ne_eq, EReal.coe_ennreal_eq_top_iff]

/-- Every measure of finite shifted logarithmic energy on `deltaSet` is atomless. -/
theorem nullSingletonClass_of_hasFiniteLogEnergyOnIcc {μ : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) : NullSingletonClass μ := by
  have : IsFiniteMeasure μ := hμ.1
  refine ⟨fun x ↦ ?_⟩; by_contra hne
  refine hμ.2.2.ne (top_unique ?_)
  calc (⊤ : ℝ≥0∞) = ⊤ * (μ {x} * μ {x}) := (ENNReal.top_mul (mul_ne_zero hne hne)).symm
    _ = ∫⁻ _p in ({x} ×ˢ {x} : Set (ℝ × ℝ)), (⊤ : ℝ≥0∞) ∂(μ.prod μ) := by
        rw [setLIntegral_const, Measure.prod_prod]
    _ = ∫⁻ p in ({x} ×ˢ {x} : Set (ℝ × ℝ)), shiftedLogKernel p.1 p.2 ∂(μ.prod μ) :=
        setLIntegral_congr_fun ((measurableSet_singleton x).prod (measurableSet_singleton x))
          fun p hp ↦ by rw [hp.1, hp.2, shiftedLogKernel_self]
    _ ≤ ∫⁻ p : ℝ × ℝ, shiftedLogKernel p.1 p.2 ∂(μ.prod μ) := setLIntegral_le_lintegral _ _

/-- Any measure dominated by a scalar multiple of `uniformMeasure (-1) 1` has finite shifted
logarithmic energy on `deltaSet`. -/
theorem hasFiniteLogEnergyOnIcc_of_le_smul_uniformMeasure {μ : Measure ℝ} {c : ℝ≥0}
    (hμ : μ ≤ (c : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) : HasFiniteLogEnergyOnIcc μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le_smul_uniformMeasure hμ
  have : NullSingletonClass μ := nullSingletonClass_of_le_smul_uniformMeasure hμ
  refine ⟨inferInstance,
    by rw [deltaSet_def]; exact compl_Icc_eq_zero_of_le_smul_uniformMeasure hμ, ?_⟩
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.log 2 - Real.log |p.1 - p.2|) (μ.prod μ) :=
    (integrable_const (Real.log 2)).add (integrable_neg_log_abs_sub_prod hμ hμ)
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p.1 ≠ p.2 := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext; simp,
      Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by
      intro x; ext; simp [eq_comm]]
  rw [lintegral_congr_ae (hdiag.mono fun p hp ↦ shiftedLogKernel_of_ne hp)]
  exact (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hint.hasFiniteIntegral

private lemma ae_prod_mem_set {A B : Set ℝ} {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0) :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ A ∧ p.2 ∈ B := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ A := by
    rw [ae_iff, show {p : ℝ × ℝ | p.1 ∉ A} = Aᶜ ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, hμ, zero_mul]
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.2 ∈ B := by
    rw [ae_iff, show {p : ℝ × ℝ | p.2 ∉ B} = Set.univ ×ˢ Bᶜ by ext; simp,
      Measure.prod_prod, hν, mul_zero]
  exact h1.and h2

private lemma ae_prod_mem_deltaSet {μ ν : Measure ℝ} [SFinite ν]
    (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0) :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ deltaSet ∧ p.2 ∈ deltaSet :=
  ae_prod_mem_set hμ hν

private lemma ae_fst_ne_snd_of_shiftedLogEnergy_lt_top {μ ν : Measure ℝ}
    (hen : shiftedLogEnergy μ ν < ⊤) :
    ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ≠ p.2 := by
  rw [ae_iff, show {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext; simp]
  by_contra hne
  have htop : shiftedLogEnergy μ ν = ⊤ := by
    rw [shiftedLogEnergy_def]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ⊤ * (μ.prod ν) {p : ℝ × ℝ | p.1 = p.2} := (ENNReal.top_mul hne).symm
      _ = ∫⁻ _p in {p : ℝ × ℝ | p.1 = p.2}, (⊤ : ℝ≥0∞) ∂(μ.prod ν) :=
          (setLIntegral_const _ _).symm
      _ = ∫⁻ p in {p : ℝ × ℝ | p.1 = p.2}, shiftedLogKernel p.1 p.2 ∂(μ.prod ν) :=
          setLIntegral_congr_fun (isClosed_eq continuous_fst continuous_snd).measurableSet
            fun p hp ↦ by rw [show p.1 = p.2 from hp, shiftedLogKernel_self]
      _ ≤ ∫⁻ p : ℝ × ℝ, shiftedLogKernel p.1 p.2 ∂(μ.prod ν) := setLIntegral_le_lintegral _ _
  exact hen.ne htop

/-- Joint product integrability of `-Real.log |p.1 - p.2|` for finite measures on `deltaSet`
with `shiftedLogEnergy μ ν < ⊤`. -/
theorem integrable_neg_log_abs_sub_prod_of_shiftedLogEnergy {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hen : shiftedLogEnergy μ ν < ⊤) :
    Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) (μ.prod ν) := by
  have hae_supp := ae_prod_mem_deltaSet hμ hν
  have hae_ne := ae_fst_ne_snd_of_shiftedLogEnergy_lt_top hen
  have hfin : Integrable (fun p : ℝ × ℝ ↦ Real.log 2 - Real.log |p.1 - p.2|) (μ.prod ν) := by
    refine ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.log 2 - Real.log |p.1 - p.2|
      ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae_enorm : (fun p : ℝ × ℝ ↦ ‖Real.log 2 - Real.log |p.1 - p.2|‖ₑ) =ᵐ[μ.prod ν]
        fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2 := by
      filter_upwards [hae_supp, hae_ne] with p ⟨hp1, hp2⟩ hne
      have hnn : 0 ≤ Real.log 2 - Real.log |p.1 - p.2| := sub_nonneg.2
        (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hne)) (abs_sub_le_two_of_mem_deltaSet hp1 hp2))
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, shiftedLogKernel_of_ne hne]
    rwa [lintegral_congr_ae hae_enorm]
  simpa [sub_eq_add_neg] using hfin.sub (integrable_const (Real.log 2))

/-- Tonelli/Fubini identity relating `logMutualEnergy μ ν`, `extLogPotential ν`, and
`shiftedLogEnergy μ ν` whenever `shiftedLogEnergy μ ν < ⊤`. -/
theorem tonelli_extLogPotential_of_hasFiniteLogEnergy {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hen : shiftedLogEnergy μ ν < ⊤) :
    logMutualEnergy μ ν = ∫ x, (extLogPotential ν (x : ℂ)).toReal ∂μ ∧
      ∫ x, (extLogPotential ν (x : ℂ)).toReal ∂μ =
        (shiftedLogEnergy μ ν).toReal - μ.real Set.univ * ν.real Set.univ * Real.log 2 := by
  have hint := integrable_neg_log_abs_sub_prod_of_shiftedLogEnergy hμ hν hen
  have hae_supp := ae_prod_mem_deltaSet hμ hν
  have hae_ne := ae_fst_ne_snd_of_shiftedLogEnergy_lt_top hen
  have hae_lt : ∀ᵐ x : ℝ ∂μ, ∫⁻ y, shiftedLogKernel x y ∂ν < ⊤ :=
    ae_lt_top measurable_shiftedLogKernel.lintegral_prod_right'
      (by rw [← shiftedLogEnergy_eq_lintegral_lintegral]; exact hen.ne)
  have h1 : logMutualEnergy μ ν = ∫ x, (extLogPotential ν (x : ℂ)).toReal ∂μ := by
    rw [logMutualEnergy_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_lt, mem_ae_iff.2 hμ] with x hlt hx
    have hlt' := (extLogPotential_lt_top_iff_lintegral_shiftedLogKernel hν hx).2 hlt
    rw [(extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hν hlt').2.2,
      EReal.toReal_coe]
  have hprod_eq : logMutualEnergy μ ν = ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν) := by
    rw [logMutualEnergy_def, integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [logPotential_def]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hshift_int : Integrable (fun p : ℝ × ℝ ↦ Real.log 2 - Real.log |p.1 - p.2|) (μ.prod ν) :=
    (integrable_const (Real.log 2)).add hint
  have hnn : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), 0 ≤ Real.log 2 - Real.log |p.1 - p.2| := by
    filter_upwards [hae_supp, hae_ne] with p ⟨hp1, hp2⟩ hne
    exact sub_nonneg.2 (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hne))
      (abs_sub_le_two_of_mem_deltaSet hp1 hp2))
  have hshift_toReal :
      (shiftedLogEnergy μ ν).toReal =
        ∫ p : ℝ × ℝ, (Real.log 2 - Real.log |p.1 - p.2|) ∂(μ.prod ν) := by
    rw [shiftedLogEnergy_def,
      lintegral_congr_ae (hae_ne.mono fun p hne ↦ shiftedLogKernel_of_ne hne),
      ← ofReal_integral_eq_lintegral_ofReal hshift_int hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  have h2 : logMutualEnergy μ ν =
      (shiftedLogEnergy μ ν).toReal - μ.real Set.univ * ν.real Set.univ * Real.log 2 := by
    rw [hshift_toReal, hprod_eq]
    have hsub : ∫ p : ℝ × ℝ, (Real.log 2 - Real.log |p.1 - p.2|) ∂(μ.prod ν) =
        ∫ p : ℝ × ℝ, Real.log 2 ∂(μ.prod ν) + ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(μ.prod ν) := by
      simpa [sub_eq_add_neg] using integral_add (integrable_const (Real.log 2)) hint
    rw [hsub, integral_const, smul_eq_mul, measureReal_def, measureReal_def, measureReal_def,
      ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    ring
  exact ⟨h1, h1.symm.trans h2⟩

/-- Symmetry of `logMutualEnergy` for finite measures on `deltaSet` with
`shiftedLogEnergy μ ν < ⊤`. -/
theorem logMutualEnergy_comm_of_shiftedLogEnergy {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hen : shiftedLogEnergy μ ν < ⊤) :
    logMutualEnergy μ ν = logMutualEnergy ν μ := by
  have h1 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ hν hen
  have h2 := tonelli_extLogPotential_of_hasFiniteLogEnergy hν hμ (by rwa [shiftedLogEnergy_symm])
  rw [h1.1, h1.2, h2.1, h2.2, shiftedLogEnergy_symm]; ring

/-- Tonelli theorem for `shiftedLogKernel` and `extLogPotential` when
`y ↦ ∫⁻ x, shiftedLogKernel x y ∂μ` is uniformly bounded on `deltaSet`. -/
theorem tonelli_shiftedLogEnergy_of_bound {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    {M : ℝ≥0} (hM : ∀ y ∈ deltaSet, ∫⁻ x, shiftedLogKernel x y ∂μ ≤ M) :
    ∫⁻ x, (∫⁻ y, shiftedLogKernel x y ∂ν) ∂μ = ∫⁻ y, (∫⁻ x, shiftedLogKernel x y ∂μ) ∂ν ∧
      shiftedLogEnergy μ ν < ⊤ ∧
      ∫ x, (extLogPotential ν (x : ℂ)).toReal ∂μ =
        ∫ y, (extLogPotential μ (y : ℂ)).toReal ∂ν := by
  have hton : ∫⁻ x, (∫⁻ y, shiftedLogKernel x y ∂ν) ∂μ =
      ∫⁻ y, (∫⁻ x, shiftedLogKernel x y ∂μ) ∂ν := by
    rw [← shiftedLogEnergy_eq_lintegral_lintegral, shiftedLogEnergy_symm,
      shiftedLogEnergy_eq_lintegral_lintegral]
    exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ shiftedLogKernel_symm y x
  have hen : shiftedLogEnergy μ ν < ⊤ := by
    rw [shiftedLogEnergy_symm, shiftedLogEnergy_eq_lintegral_lintegral]
    calc ∫⁻ y, (∫⁻ x, shiftedLogKernel y x ∂μ) ∂ν
        ≤ ∫⁻ _y, (M : ℝ≥0∞) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [mem_ae_iff.2 hν] with y hy
          simpa only [shiftedLogKernel_symm y] using hM y hy
      _ = (M : ℝ≥0∞) * ν Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)
  have h1 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ hν hen
  have h2 := tonelli_extLogPotential_of_hasFiniteLogEnergy hν hμ (by rwa [shiftedLogEnergy_symm])
  refine ⟨hton, hen, ?_⟩; rw [h1.2, h2.2, shiftedLogEnergy_symm]; ring

/-- Tonelli theorem for `shiftedLogKernel` and `logPotential` when `extLogPotential μ` is finite
and continuous on `deltaSet`. -/
theorem tonelli_shiftedLogEnergy_of_continuous {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hlt : ∀ y ∈ deltaSet, extLogPotential μ (y : ℂ) < ⊤)
    (hcont : ContinuousOn (fun y : ℝ ↦ (extLogPotential μ (y : ℂ)).toReal) deltaSet) :
    ∫⁻ x, (∫⁻ y, shiftedLogKernel x y ∂ν) ∂μ = ∫⁻ y, (∫⁻ x, shiftedLogKernel x y ∂μ) ∂ν ∧
      shiftedLogEnergy μ ν < ⊤ ∧
      ∫ x, (extLogPotential ν (x : ℂ)).toReal ∂μ = ∫ y, logPotential μ (y : ℂ) ∂ν := by
  obtain ⟨C, hC⟩ := isCompact_deltaSet.exists_bound_of_continuousOn hcont
  let M : ℝ≥0 := Real.toNNReal (max C 0 + μ.real Set.univ * Real.log 2)
  have hM : ∀ y ∈ deltaSet, ∫⁻ x, shiftedLogKernel x y ∂μ ≤ M := fun y hy ↦ by
    have hpot := extLogPotential_eq_lintegral_shiftedLogKernel hμ hy
    simp_rw [shiftedLogKernel_symm y] at hpot
    have heq := (extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hμ
      (hlt y hy)).2.2
    have hy_le : (extLogPotential μ (y : ℂ)).toReal ≤ max C 0 :=
      (le_abs_self _).trans ((hC y hy).trans (le_max_left _ _))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmul : ENNReal.ofReal (Real.log 2) * μ Set.univ =
        ENNReal.ofReal (μ.real Set.univ * Real.log 2) := by
      rw [measureReal_def, mul_comm (ENNReal.toReal _), ENNReal.ofReal_mul hlog2,
        ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    rw [heq, hmul, EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg measureReal_nonneg hlog2)]
      at hpot
    have hfin_int : ∫⁻ x, shiftedLogKernel x y ∂μ < ⊤ := by
      simpa only [shiftedLogKernel_symm y] using
        (extLogPotential_lt_top_iff_lintegral_shiftedLogKernel hμ hy).1 (hlt y hy)
    lift ∫⁻ x, shiftedLogKernel x y ∂μ to ℝ≥0 using hfin_int.ne with a
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hpot
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    have h2 : logPotential μ (y : ℂ) ≤ max C 0 := by simpa [heq] using hy_le
    dsimp [M]; exact le_max_of_le_left (by linarith)
  obtain ⟨hton, hen, hint⟩ := tonelli_shiftedLogEnergy_of_bound hμ hν hM
  refine ⟨hton, hen, hint.trans (integral_congr_ae ?_)⟩
  filter_upwards [mem_ae_iff.2 hν] with y hy
  rw [(extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hμ (hlt y hy)).2.2,
    EReal.toReal_coe]

/-! ### Part 2: Frullani–Gaussian strict positive definiteness on `HasFiniteLogEnergyOnIcc` -/

/-- The Frullani–Gaussian energy kernel `t⁻¹ * (exp(-t * ((x - y) / 4)^2) - exp(-t))`. -/
noncomputable def energyFrullaniKernel (x y t : ℝ) : ℝ :=
  t⁻¹ * (Real.exp (-t * ((x - y) / 4) ^ 2) - Real.exp (-t))

/-- Definitional unfolding of `energyFrullaniKernel`. -/
theorem energyFrullaniKernel_def (x y t : ℝ) :
    energyFrullaniKernel x y t =
      t⁻¹ * (Real.exp (-t * ((x - y) / 4) ^ 2) - Real.exp (-t)) := by
  rfl

private lemma energyFrullaniKernel_nonneg {x y t : ℝ} (hx : x ∈ deltaSet) (hy : y ∈ deltaSet)
    (ht : 0 < t) : 0 ≤ energyFrullaniKernel x y t := by
  have hxy := abs_sub_le_two_of_mem_deltaSet hx hy
  have ha1 : ((x - y) / 4) ^ 2 ≤ 1 := by nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
  rw [energyFrullaniKernel_def]
  exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith)))

private lemma integrableOn_frullaniKernel_Ioi {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))) (Ioi (0 : ℝ)) := by
  refine (IntegrableOn.union (s := Ioc (0 : ℝ) 1) (t := Ioi (1 : ℝ)) ?_ ?_).mono_set
    (fun t ht ↦ (le_or_gt t 1).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr)
  · refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
      t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ Real.exp (-a * t) - Real.exp (-t) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [ht.1]))
    have h1 : Real.exp (-a * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 ht.1.le) hnn),
      mul_comm, ← div_eq_mul_inv]
    exact (div_le_one ht.1).2 (by linarith [Real.add_one_le_exp (-t)])
  · refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 1).mono'
      (by fun_prop : Measurable fun t : ℝ ↦
        t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ Real.exp (-a * t) - Real.exp (-t) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [zero_lt_one.trans ht]))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (zero_lt_one.trans ht).le) hnn)]
    calc t⁻¹ * (Real.exp (-a * t) - Real.exp (-t))
        ≤ 1 * (Real.exp (-a * t) - Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht.le) hnn
      _ ≤ Real.exp (-a * t) := by linarith [Real.exp_pos (-t)]

private lemma integral_energyFrullaniKernel_Ioi {x y : ℝ} (hxy : x ≠ y)
    (hx : x ∈ deltaSet) (hy : y ∈ deltaSet) :
    ∫ t in Ioi (0 : ℝ), energyFrullaniKernel x y t ∂volume =
      Real.log 16 + 2 * (-Real.log |x - y|) := by
  let a : ℝ := ((x - y) / 4) ^ 2
  have ha_pos : 0 < a := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.2 hxy) (by norm_num))
  have hxy_abs := abs_sub_le_two_of_mem_deltaSet hx hy
  have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
  have hloc : LocallyIntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi (0 : ℝ)) :=
    (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioi
  have hL : Tendsto (fun u : ℝ ↦ Real.exp (-u)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ Real.exp (-u)) (0 : ℝ) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u)).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hint_smul : IntegrableOn (fun t : ℝ ↦ t⁻¹ • (Real.exp (-(a * t)) - Real.exp (-(1 * t))))
      (Ioi (0 : ℝ)) :=
    (integrableOn_frullaniKernel_Ioi ha_pos ha1).congr_fun
      (fun t _ ↦ by dsimp only; rw [smul_eq_mul, neg_mul, one_mul]) measurableSet_Ioi
  have hfrull := Frullani.integral_Ioi_eq hloc ha_pos zero_lt_one hL hR hint_smul
  simp only [smul_eq_mul, sub_zero, mul_one, one_div, Real.log_inv] at hfrull
  have hswap : ∫ t in Ioi (0 : ℝ), energyFrullaniKernel x y t ∂volume =
      ∫ t in Ioi (0 : ℝ), t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-(1 * t))) ∂volume :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [energyFrullaniKernel, a]
      rw [show -t * ((x - y) / 4) ^ 2 = -(((x - y) / 4) ^ 2 * t) by ring, one_mul]
  rw [hswap, hfrull]; dsimp only [a]
  rw [← sq_abs ((x - y) / 4), abs_div, show |(4 : ℝ)| = 4 by norm_num, Real.log_pow,
    Nat.cast_ofNat, Real.log_div (abs_pos.2 (sub_ne_zero.2 hxy)).ne' (by norm_num),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  ring

private lemma lintegral_inv_Ioi_one_eq_top :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ ∂volume = ⊤ := by
  by_contra hne
  lift ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ ∂volume to ℝ≥0 using hne with C hC
  obtain ⟨n, hn⟩ := exists_nat_ge (max (Real.exp ((C : ℝ) + 1)) 1)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have hi : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (1 : ℝ) n) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le h1n]
    exact (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
      rw [Set.uIcc_of_le h1n] at ht
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)).intervalIntegrable
  have hlog : ∫ t in Ioc (1 : ℝ) n, t⁻¹ ∂volume = Real.log n := by
    rw [← intervalIntegral.integral_of_le h1n, integral_inv_of_pos zero_lt_one (by positivity),
      div_one]
  have hof : ENNReal.ofReal (Real.log n) = ∫⁻ t in Ioc (1 : ℝ) n, ENNReal.ofReal t⁻¹ ∂volume := by
    rw [← hlog, ofReal_integral_eq_lintegral_ofReal hi]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact inv_nonneg.2 (zero_lt_one.trans ht.1).le
  have hle : ENNReal.ofReal (Real.log n) ≤ (C : ℝ≥0∞) := by
    rw [hof, hC]; exact lintegral_mono_set Ioc_subset_Ioi_self
  have hC1 : (C : ℝ) + 1 ≤ Real.log n := by
    rw [← Real.log_exp ((C : ℝ) + 1)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hn)
  have hle' := ENNReal.toReal_mono ENNReal.coe_ne_top hle
  rw [ENNReal.toReal_ofReal (Real.log_nonneg h1n), ENNReal.coe_toReal] at hle'
  linarith

private lemma lintegral_energyFrullaniKernel_Ioi {x y : ℝ}
    (hx : x ∈ deltaSet) (hy : y ∈ deltaSet) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (energyFrullaniKernel x y t) ∂volume =
      ENNReal.ofReal (Real.log 4) + 2 * shiftedLogKernel x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [shiftedLogKernel_self, ENNReal.mul_top (by norm_num), add_top]
    have hconst : (0 : ℝ) < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
    have hge : ENNReal.ofReal (1 - Real.exp (-1)) *
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ ∂volume ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (energyFrullaniKernel x x t) ∂volume := by
      rw [← lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal t⁻¹)]
      refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans
        (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
      have hexp : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [ht.out])
      rw [← ENNReal.ofReal_mul hconst.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [energyFrullaniKernel_def, sub_self, zero_div, zero_pow two_ne_zero, mul_zero,
        Real.exp_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (zero_lt_one.trans ht).le)
    rw [lintegral_inv_Ioi_one_eq_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hconst).ne'] at hge
    exact top_unique hge
  · have ha_pos : 0 < ((x - y) / 4) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.2 hxy) (by norm_num))
    have hxy_abs := abs_sub_le_two_of_mem_deltaSet hx hy
    have ha1 : ((x - y) / 4) ^ 2 ≤ 1 := by nlinarith [sq_abs (x - y), abs_nonneg (x - y)]
    have hint : IntegrableOn (energyFrullaniKernel x y) (Ioi (0 : ℝ)) :=
      (integrableOn_frullaniKernel_Ioi ha_pos ha1).congr_fun (fun t _ ↦ by
        dsimp only [energyFrullaniKernel]
        rw [show -((x - y) / 4) ^ 2 * t = -t * ((x - y) / 4) ^ 2 by ring]) measurableSet_Ioi
    have hnn : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ energyFrullaniKernel x y t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ energyFrullaniKernel_nonneg hx hy ht
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_energyFrullaniKernel_Ioi hxy hx hy, shiftedLogKernel_of_ne hxy]
    have hlog_sub : 0 ≤ Real.log 2 - Real.log |x - y| :=
      sub_nonneg.2 (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hxy)) hxy_abs)
    have h16 : Real.log 16 + 2 * (-Real.log |x - y|) =
        Real.log 4 + 2 * (Real.log 2 - Real.log |x - y|) := by
      rw [show (16 : ℝ) = 4 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Nat.cast_ofNat]; ring
    rw [h16, ENNReal.ofReal_add (Real.log_nonneg (by norm_num)) (mul_nonneg (by norm_num) hlog_sub),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

private lemma measurable_lintegral_energyFrullaniKernel (ρ₁ ρ₂ : Measure ℝ)
    [SFinite ρ₁] [SFinite ρ₂] :
    Measurable fun t : ℝ ↦
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(ρ₁.prod ρ₂) :=
  (by dsimp only [energyFrullaniKernel]; fun_prop :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (energyFrullaniKernel q.1.1 q.1.2 q.2)).lintegral_prod_left' (μ := ρ₁.prod ρ₂)

private lemma lintegral_energyFrullaniKernel_prod {ρ₁ ρ₂ : Measure ℝ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (hρ₁ : ρ₁ deltaSetᶜ = 0) (hρ₂ : ρ₂ deltaSetᶜ = 0) :
    ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(ρ₁.prod ρ₂)) ∂volume =
      ENNReal.ofReal (Real.log 4) * (ρ₁ Set.univ * ρ₂ Set.univ) + 2 * shiftedLogEnergy ρ₁ ρ₂ := by
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (p : ℝ × ℝ) ↦
      ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t)) := by
    dsimp only [Function.uncurry, energyFrullaniKernel]; fun_prop
  rw [lintegral_lintegral_swap (f := fun t (p : ℝ × ℝ) ↦
      ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t)) hmeas.aemeasurable]
  have hae : (fun p : ℝ × ℝ ↦
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂volume) =ᵐ[ρ₁.prod ρ₂]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.log 4) + 2 * shiftedLogKernel p.1 p.2 :=
    (ae_prod_mem_deltaSet hρ₁ hρ₂).mono fun p ⟨hp1, hp2⟩ ↦
      lintegral_energyFrullaniKernel_Ioi hp1 hp2
  have hms : Measurable fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2 := measurable_shiftedLogKernel
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const _, lintegral_const,
    ← Set.univ_prod_univ, Measure.prod_prod, lintegral_const_mul (2 : ℝ≥0∞) hms,
    shiftedLogEnergy_def]

private lemma integrable_energyFrullaniKernel_fixed_t {ρ₁ ρ₂ : Measure ℝ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ ↦ energyFrullaniKernel p.1 p.2 t) (ρ₁.prod ρ₂) := by
  refine Integrable.of_bound (by dsimp only [energyFrullaniKernel]; fun_prop :
    Measurable fun p : ℝ × ℝ ↦ energyFrullaniKernel p.1 p.2 t).aestronglyMeasurable t⁻¹
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only [energyFrullaniKernel]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 ht)]
  have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ((p.1 - p.2) / 4)])
  have habs : |Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) - Real.exp (-t)| ≤ 1 :=
    abs_le.2 ⟨by linarith [Real.exp_pos (-t * ((p.1 - p.2) / 4) ^ 2)],
      by linarith [Real.exp_pos (-t)]⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (inv_nonneg.2 ht.le)

private lemma integrable_re_charFun_mul_conj (ρ₁ ρ₂ γ : Measure ℝ)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [IsFiniteMeasure γ] :
    Integrable (fun ξ : ℝ ↦ (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re) γ :=
  Integrable.of_bound (by fun_prop : Continuous fun ξ : ℝ ↦
    (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re).aestronglyMeasurable
    (ρ₁.real Set.univ * ρ₂.real Set.univ) (Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity))

private lemma integral_exp_neg_sub_sq_prod_eq_charFun {ρ₁ ρ₂ : Measure ℝ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {t : ℝ} (ht : 0 < t) :
    ∫ p : ℝ × ℝ, Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ∂(ρ₁.prod ρ₂) =
      ∫ ξ : ℝ, (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re
        ∂(gaussianReal 0 ⟨t / 8, by positivity⟩) := by
  let v : ℝ≥0 := ⟨t / 8, by positivity⟩
  let γ : Measure ℝ := gaussianReal 0 v
  have hker (p : ℝ × ℝ) : (Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) : ℂ) = charFun γ (p.1 - p.2) := by
    rw [charFun_gaussianReal]
    have hv : ((v : ℝ) : ℂ) = (t : ℂ) / 8 := by push_cast [show (v : ℝ) = t / 8 from rfl]; rfl
    rw [show ((p.1 - p.2 : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
        (v : ℂ) * ((p.1 - p.2 : ℝ) : ℂ) ^ 2 / 2 =
        ((-t * ((p.1 - p.2) / 4) ^ 2 : ℝ) : ℂ) by rw [hv]; push_cast; ring, Complex.ofReal_exp]
  let Φ : (ℝ × ℝ) → ℝ → ℂ := fun p ξ ↦ Complex.exp (((p.1 : ℂ) - (p.2 : ℂ)) * (ξ : ℂ) * Complex.I)
  have hint_prod : Integrable (Function.uncurry Φ) ((ρ₁.prod ρ₂).prod γ) :=
    Integrable.of_bound (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ ↦
      Φ q.1 q.2).aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ by
      dsimp only [Function.uncurry, Φ]
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hint_char_conj : Integrable (fun ξ : ℝ ↦ charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)) γ :=
    Integrable.of_bound (by fun_prop : Continuous fun ξ : ℝ ↦
      charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).aestronglyMeasurable
      (ρ₁.real Set.univ * ρ₂.real Set.univ) (Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) (by positivity))
  have hC : (∫ p : ℝ × ℝ, charFun γ (p.1 - p.2) ∂(ρ₁.prod ρ₂)) =
      ∫ ξ : ℝ, charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ) ∂γ := by
    simp_rw [show ∀ p : ℝ × ℝ, charFun γ (p.1 - p.2) = ∫ ξ : ℝ, Φ p ξ ∂γ from fun p ↦ by
      rw [charFun_apply_real]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp [Φ]; congr 2; push_cast; ring)]
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp_rw [show ∀ p : ℝ × ℝ, Φ p ξ = Complex.exp ((p.1 : ℂ) * (ξ : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((p.2 : ℂ) * (ξ : ℂ) * Complex.I)) from fun p ↦ by
      dsimp only [Φ]; rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]; congr 1; ring]
    rw [integral_prod_mul (f := fun x : ℝ ↦ Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I))
      (g := fun y : ℝ ↦ starRingEnd ℂ (Complex.exp ((y : ℂ) * (ξ : ℂ) * Complex.I)))]
    simp_rw [charFun_apply_real, integral_conj, mul_comm (ξ : ℂ)]
  have hint_c : Integrable (fun p : ℝ × ℝ ↦ charFun γ (p.1 - p.2)) (ρ₁.prod ρ₂) :=
    Integrable.of_bound (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      charFun γ (p.1 - p.2)).aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      have hle : Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ((p.1 - p.2) / 4)])
      rwa [show ‖charFun γ (p.1 - p.2)‖ = Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) by
        rw [← hker p, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]])
  calc ∫ p : ℝ × ℝ, Real.exp (-t * ((p.1 - p.2) / 4) ^ 2) ∂(ρ₁.prod ρ₂)
      = ∫ p : ℝ × ℝ, RCLike.re (charFun γ (p.1 - p.2)) ∂(ρ₁.prod ρ₂) :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by
          simp only [RCLike.re_to_complex, ← hker p, Complex.ofReal_re])
    _ = RCLike.re (∫ p : ℝ × ℝ, charFun γ (p.1 - p.2) ∂(ρ₁.prod ρ₂)) := integral_re hint_c
    _ = RCLike.re (∫ ξ : ℝ, charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ) ∂γ) := by rw [hC]
    _ = ∫ ξ : ℝ, RCLike.re (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)) ∂γ :=
        (integral_re hint_char_conj).symm

private lemma energyFrullaniKernel_comb_eq_charFun_sq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass_r : μ.real Set.univ = ν.real Set.univ)
    {t : ℝ} (ht : 0 < t) :
    (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod μ)) +
      (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ν.prod ν)) -
      2 * (∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod ν)) =
      t⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2
        ∂(gaussianReal 0 ⟨t / 8, by positivity⟩) := by
  let v : ℝ≥0 := ⟨t / 8, by positivity⟩
  let γ : Measure ℝ := gaussianReal 0 v
  have hγ : gaussianReal 0 (⟨t / 8, by positivity⟩ : ℝ≥0) = γ := rfl
  have hint_prod (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
      ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ρ₁.prod ρ₂) =
        t⁻¹ * ((∫ ξ : ℝ, (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re ∂γ) -
          Real.exp (-t) * (ρ₁.real Set.univ * ρ₂.real Set.univ)) := by
    have hint1 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-t * ((p.1 - p.2) / 4) ^ 2))
        (ρ₁.prod ρ₂) := Integrable.of_bound (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      Real.exp (-t * ((p.1 - p.2) / 4) ^ 2)).aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ((p.1 - p.2) / 4)]))
    have hprod_r : (ρ₁.prod ρ₂).real Set.univ = ρ₁.real Set.univ * ρ₂.real Set.univ := by
      rw [measureReal_def, measureReal_def, measureReal_def, ← Set.univ_prod_univ,
        Measure.prod_prod, ENNReal.toReal_mul]
    dsimp only [energyFrullaniKernel]
    rw [integral_const_mul, integral_sub hint1 (integrable_const _), integral_const, smul_eq_mul,
      hprod_r, integral_exp_neg_sub_sq_prod_eq_charFun ht, mul_comm _ (Real.exp (-t))]
  have hsym : ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod ν) =
      ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ν.prod μ) := by
    rw [← integral_prod_swap (fun p : ℝ × ℝ ↦ energyFrullaniKernel p.1 p.2 t)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [energyFrullaniKernel]; simp only [Prod.fst_swap, Prod.snd_swap]
    rw [show (p.2 - p.1) / 4 = -((p.1 - p.2) / 4) by ring, neg_sq]
  have hint_cf := fun ρ₁ ρ₂ [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] ↦
    integrable_re_charFun_mul_conj ρ₁ ρ₂ γ
  have hre (a b : ℂ) : (a * starRingEnd ℂ a).re + (b * starRingEnd ℂ b).re -
      (a * starRingEnd ℂ b).re - (b * starRingEnd ℂ a).re = ‖a - b‖ ^ 2 := by
    have h2 := congrArg Complex.re (show (a - b) * starRingEnd ℂ (a - b) =
        a * starRingEnd ℂ a + b * starRingEnd ℂ b - a * starRingEnd ℂ b - b * starRingEnd ℂ a by
      rw [map_sub]; ring)
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.sub_re,
      Complex.sub_re, Complex.add_re] at h2; exact h2.symm
  let g (ρ₁ ρ₂ : Measure ℝ) : ℝ → ℝ := fun ξ ↦ (charFun ρ₁ ξ * starRingEnd ℂ (charFun ρ₂ ξ)).re
  have hsum : (∫ ξ, g μ μ ξ ∂γ) + (∫ ξ, g ν ν ξ ∂γ) - (∫ ξ, g μ ν ξ ∂γ) - (∫ ξ, g ν μ ξ ∂γ) =
      ∫ ξ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2 ∂γ := by
    have h12 : Integrable (fun ξ ↦ g μ μ ξ + g ν ν ξ) γ := (hint_cf μ μ).add (hint_cf ν ν)
    have h123 : Integrable (fun ξ ↦ g μ μ ξ + g ν ν ξ - g μ ν ξ) γ := h12.sub (hint_cf μ ν)
    rw [← integral_add (hint_cf μ μ) (hint_cf ν ν), ← integral_sub h12 (hint_cf μ ν),
      ← integral_sub h123 (hint_cf ν μ)]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ hre (charFun μ ξ) (charFun ν ξ))
  rw [show 2 * ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod ν) =
      ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(μ.prod ν) +
        ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ν.prod μ) by rw [hsym]; ring,
    ← sub_sub, hint_prod μ μ, hint_prod ν ν, hint_prod μ ν, hint_prod ν μ, hmass_r, hγ, ← hsum]
  dsimp only [g]; ring

private lemma shiftedLogEnergy_smul (ρ₁ ρ₂ : Measure ℝ) [SFinite ρ₂]
    (c₁ c₂ : ℝ≥0) :
    shiftedLogEnergy (c₁ • ρ₁) (c₂ • ρ₂) =
      ((c₁ : ℝ≥0∞) * (c₂ : ℝ≥0∞)) * shiftedLogEnergy ρ₁ ρ₂ := by
  change ∫⁻ p, shiftedLogKernel p.1 p.2 ∂(((c₁ : ℝ≥0∞) • ρ₁).prod ((c₂ : ℝ≥0∞) • ρ₂)) = _
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure,
    lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_assoc, shiftedLogEnergy_def]

private noncomputable def energyFrullaniDiff (μ ν : Measure ℝ) (t : ℝ) : ℝ :=
  (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(μ.prod μ)).toReal +
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(ν.prod ν)).toReal -
    2 * (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(μ.prod ν)).toReal

private lemma measurable_energyFrullaniDiff (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    Measurable (energyFrullaniDiff μ ν) :=
  ((ENNReal.measurable_toReal.comp (measurable_lintegral_energyFrullaniKernel μ μ)).add
    (ENNReal.measurable_toReal.comp (measurable_lintegral_energyFrullaniKernel ν ν))).sub
    ((ENNReal.measurable_toReal.comp (measurable_lintegral_energyFrullaniKernel μ ν)).const_mul 2)

private lemma energyFrullaniDiff_eq_charFun_sq {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hmass_r : μ.real Set.univ = ν.real Set.univ) {t : ℝ} (ht : 0 < t) :
    energyFrullaniDiff μ ν t = t⁻¹ * ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2
      ∂(gaussianReal 0 ⟨t / 8, by positivity⟩) := by
  have hF (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
      (h1 : ρ₁ deltaSetᶜ = 0) (h2 : ρ₂ deltaSetᶜ = 0) :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(ρ₁.prod ρ₂)).toReal =
        ∫ p : ℝ × ℝ, energyFrullaniKernel p.1 p.2 t ∂(ρ₁.prod ρ₂) := by
    have hnn : ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), 0 ≤ energyFrullaniKernel p.1 p.2 t :=
      (ae_prod_mem_deltaSet h1 h2).mono fun p ⟨hp1, hp2⟩ ↦ energyFrullaniKernel_nonneg hp1 hp2 ht
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_energyFrullaniKernel_fixed_t ht) hnn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  dsimp only [energyFrullaniDiff]
  rw [hF μ μ hμ hμ, hF ν ν hν hν, hF μ ν hμ hν]
  exact energyFrullaniKernel_comb_eq_charFun_sq hmass_r ht

private lemma lintegral_energyFrullaniKernel_identity {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ deltaSetᶜ = 0) (hν : ν deltaSetᶜ = 0)
    (hmass_r : μ.real Set.univ = ν.real Set.univ) :
    (ENNReal.ofReal (Real.log 4) * (μ Set.univ * μ Set.univ) + 2 * shiftedLogEnergy μ μ) +
      (ENNReal.ofReal (Real.log 4) * (ν Set.univ * ν Set.univ) + 2 * shiftedLogEnergy ν ν) =
    2 * (ENNReal.ofReal (Real.log 4) * (μ Set.univ * ν Set.univ) + 2 * shiftedLogEnergy μ ν) +
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (energyFrullaniDiff μ ν t) ∂volume := by
  let F : Measure ℝ → Measure ℝ → ℝ → ℝ≥0∞ := fun ρ₁ ρ₂ t ↦
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (energyFrullaniKernel p.1 p.2 t) ∂(ρ₁.prod ρ₂)
  rw [← lintegral_energyFrullaniKernel_prod hμ hμ, ← lintegral_energyFrullaniKernel_prod hν hν,
    ← lintegral_energyFrullaniKernel_prod hμ hν,
    ← lintegral_add_left (measurable_lintegral_energyFrullaniKernel μ μ) (F ν ν),
    ← lintegral_const_mul _ (measurable_lintegral_energyFrullaniKernel μ ν),
    ← lintegral_add_left ((measurable_lintegral_energyFrullaniKernel μ ν).const_mul 2) _]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have hof (ρ₁ ρ₂ : Measure ℝ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
      (h1 : ρ₁ deltaSetᶜ = 0) (h2 : ρ₂ deltaSetᶜ = 0) :
      F ρ₁ ρ₂ t = ENNReal.ofReal (F ρ₁ ρ₂ t).toReal := by
    have hnn : ∀ᵐ p : ℝ × ℝ ∂(ρ₁.prod ρ₂), 0 ≤ energyFrullaniKernel p.1 p.2 t :=
      (ae_prod_mem_deltaSet h1 h2).mono fun p ⟨hp1, hp2⟩ ↦ energyFrullaniKernel_nonneg hp1 hp2 ht0
    have heq := ofReal_integral_eq_lintegral_ofReal
      (integrable_energyFrullaniKernel_fixed_t (ρ₁ := ρ₁) (ρ₂ := ρ₂) ht0) hnn
    dsimp only [F]; rw [← heq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  have hdiff_nn : 0 ≤ energyFrullaniDiff μ ν t := by
    rw [energyFrullaniDiff_eq_charFun_sq hμ hν hmass_r ht0]
    exact mul_nonneg (inv_nonneg.2 ht0.le) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ 2 * (F μ ν t).toReal := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  change F μ μ t + F ν ν t = 2 * F μ ν t + ENNReal.ofReal (energyFrullaniDiff μ ν t)
  rw [hof μ μ hμ hμ, hof ν ν hν hν, hof μ ν hμ hν, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add h2_nn hdiff_nn,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  congr 1; dsimp only [energyFrullaniDiff, F]; ring

private lemma energyTerm_lt_top {ρ₁ ρ₂ : Measure ℝ} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hen : shiftedLogEnergy ρ₁ ρ₂ < ⊤) :
    ENNReal.ofReal (Real.log 4) * (ρ₁ Set.univ * ρ₂ Set.univ) + 2 * shiftedLogEnergy ρ₁ ρ₂ < ⊤ :=
  ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)),
    ENNReal.mul_lt_top (by norm_num) hen⟩

private lemma energyTerm_toReal {ρ₁ ρ₂ : Measure ℝ} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hen : shiftedLogEnergy ρ₁ ρ₂ < ⊤) :
    (ENNReal.ofReal (Real.log 4) * (ρ₁ Set.univ * ρ₂ Set.univ) +
        2 * shiftedLogEnergy ρ₁ ρ₂).toReal =
      Real.log 4 * (ρ₁.real Set.univ * ρ₂.real Set.univ) +
        2 * (shiftedLogEnergy ρ₁ ρ₂).toReal := by
  have h1 : ENNReal.ofReal (Real.log 4) * (ρ₁ Set.univ * ρ₂ Set.univ) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))).ne
  rw [ENNReal.toReal_add h1 (ENNReal.mul_lt_top (by norm_num) hen).ne, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num)),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def]

/-- **Energy Cauchy–Schwarz**: if `μ` and `ν` both have finite shifted logarithmic energy on
`deltaSet`, then their mutual shifted logarithmic energy `shiftedLogEnergy μ ν` is finite. -/
theorem shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν) :
    shiftedLogEnergy μ ν < ⊤ := by
  have := hμ.1; have := hν.1
  by_cases hμ0 : μ.real Set.univ = 0
  · have : μ = 0 :=
      Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top μ _)).1 hμ0)
    simp [shiftedLogEnergy_def, this]
  by_cases hν0 : ν.real Set.univ = 0
  · have : ν = 0 :=
      Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top ν _)).1 hν0)
    simp [shiftedLogEnergy_def, this]
  let a : ℝ≥0 := ⟨ν.real Set.univ, measureReal_nonneg⟩
  let b : ℝ≥0 := ⟨μ.real Set.univ, measureReal_nonneg⟩
  have ha0 : a ≠ 0 := fun h ↦ hν0 (congrArg NNReal.toReal h)
  have hb0 : b ≠ 0 := fun h ↦ hμ0 (congrArg NNReal.toReal h)
  have hfin_μ' : shiftedLogEnergy (a • μ) (a • μ) < ⊤ := by
    rw [shiftedLogEnergy_smul]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hμ.2.2
  have hfin_ν' : shiftedLogEnergy (b • ν) (b • ν) < ⊤ := by
    rw [shiftedLogEnergy_smul]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top) hν.2.2
  have hmass_r : (a • μ).real Set.univ = (b • ν).real Set.univ := by
    have ha : (a : ℝ) = ν.real Set.univ := rfl
    have hb : (b : ℝ) = μ.real Set.univ := rfl
    change ((a : ℝ≥0∞) • μ).real Set.univ = ((b : ℝ≥0∞) • ν).real Set.univ
    simp [measureReal_def, smul_apply, ENNReal.toReal_mul, ha, hb, mul_comm]
  have hid := lintegral_energyFrullaniKernel_identity (μ := a • μ) (ν := b • ν)
    (by change ((a : ℝ≥0∞) • μ) deltaSetᶜ = 0; simp [hμ.2.1])
    (by change ((b : ℝ≥0∞) • ν) deltaSetᶜ = 0; simp [hν.2.1]) hmass_r
  have hfin_rhs := ENNReal.add_lt_top.2 ⟨energyTerm_lt_top hfin_μ', energyTerm_lt_top hfin_ν'⟩
  have h4 : 4 * shiftedLogEnergy (a • μ) (b • ν) < ⊤ := by
    have h1 : 4 * shiftedLogEnergy (a • μ) (b • ν) ≤
        2 * (ENNReal.ofReal (Real.log 4) * ((a • μ) Set.univ * (b • ν) Set.univ) +
          2 * shiftedLogEnergy (a • μ) (b • ν)) := by
      rw [show (4 : ℝ≥0∞) * shiftedLogEnergy (a • μ) (b • ν) =
        2 * (2 * shiftedLogEnergy (a • μ) (b • ν)) by ring]
      exact mul_le_mul_right le_add_self 2
    exact ((h1.trans le_self_add).trans_eq hid.symm).trans_lt hfin_rhs
  rw [shiftedLogEnergy_smul] at h4
  by_contra htop
  have hne : (4 : ℝ≥0∞) * ((a : ℝ≥0∞) * (b : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (ENNReal.coe_ne_zero.2 ha0) (ENNReal.coe_ne_zero.2 hb0))
  rw [top_le_iff.1 (not_lt.1 htop), ← mul_assoc, ENNReal.mul_top hne] at h4
  exact (lt_irrefl ⊤) h4

/-- Additivity of `HasFiniteLogEnergyOnIcc`. -/
theorem hasFiniteLogEnergyOnIcc_add {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν) :
    HasFiniteLogEnergyOnIcc (μ + ν) := by
  have := hμ.1; have := hν.1
  refine ⟨inferInstance, by simp [hμ.2.1, hν.2.1], ?_⟩
  change shiftedLogEnergy (μ + ν) (μ + ν) < ⊤
  rw [shiftedLogEnergy_def, Measure.add_prod, Measure.prod_add, Measure.prod_add,
    lintegral_add_measure, lintegral_add_measure, lintegral_add_measure]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
    ⟨hμ.2.2, shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hν⟩,
    ENNReal.add_lt_top.2 ⟨shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hν hμ, hν.2.2⟩⟩

/-- **Strict positive definiteness of logarithmic energy** for all finite-energy measures on
`deltaSet = [-1, 1]`. -/
theorem logEnergy_add_sub_two_mul_pos_of_hasFiniteLogEnergyOnIcc {μ ν : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) (hν : HasFiniteLogEnergyOnIcc ν)
    (hne : μ ≠ ν) (hmass : μ Set.univ = ν Set.univ) :
    0 < logEnergy μ + logEnergy ν - 2 * logMutualEnergy μ ν := by
  have := hμ.1; have := hν.1
  have hmass_r : μ.real Set.univ = ν.real Set.univ := by simp [measureReal_def, hmass]
  have hμν_fin := shiftedLogEnergy_lt_top_of_hasFiniteLogEnergyOnIcc hμ hν
  let D : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (energyFrullaniDiff μ ν t) ∂volume
  have hid := lintegral_energyFrullaniKernel_identity hμ.2.1 hν.2.1 hmass_r
  have hT₁_lt := energyTerm_lt_top hμ.2.2; have hT₂_lt := energyTerm_lt_top hν.2.2
  have hLHS_lt := ENNReal.add_lt_top.2 ⟨hT₁_lt, hT₂_lt⟩
  have hD_lt : D < ⊤ := by
    by_contra htop; change _ = _ + D at hid; rw [top_le_iff.1 (not_lt.1 htop), add_top] at hid
    exact hLHS_lt.ne hid
  have hT₁₂_lt : 2 * (ENNReal.ofReal (Real.log 4) * (μ Set.univ * ν Set.univ) +
      2 * shiftedLogEnergy μ ν) < ⊤ := ENNReal.mul_lt_top (by norm_num) (energyTerm_lt_top hμν_fin)
  have hD_pos : 0 < D := by
    by_contra hle
    have hmeas_d : Measurable fun t : ℝ ↦ ENNReal.ofReal (energyFrullaniDiff μ ν t) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_energyFrullaniDiff μ ν)
    have hae_imp := (ae_restrict_iff' measurableSet_Ioi).1
      ((lintegral_eq_zero_iff' hmeas_d.aemeasurable).1 (le_zero_iff.1 (not_lt.1 hle)))
    have h_ex : ∃ t₀ ∈ Ioi (0 : ℝ), ENNReal.ofReal (energyFrullaniDiff μ ν t₀) = 0 := by
      by_contra hno; push Not at hno
      have hset : {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) → ENNReal.ofReal (energyFrullaniDiff μ ν t) = 0)} =
          Ioi (0 : ℝ) := by
        ext t; simp only [Set.mem_ofPred_eq, not_imp]; exact ⟨(·.1), fun h ↦ ⟨h, hno t h⟩⟩
      exact ENNReal.top_ne_zero (Real.volume_Ioi ▸ (hset ▸ ae_iff.1 hae_imp))
    obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := h_ex
    have ht₀_pos : 0 < t₀ := ht₀_mem
    have hdiff_val := energyFrullaniDiff_eq_charFun_sq hμ.2.1 hν.2.1 hmass_r ht₀_pos
    have hdiff0 : energyFrullaniDiff μ ν t₀ = 0 := (ENNReal.ofReal_eq_zero.1 ht₀_zero).antisymm
      (hdiff_val ▸ mul_nonneg (inv_nonneg.2 ht₀_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _))
    have hint_zero : ∫ ξ : ℝ, ‖charFun μ ξ - charFun ν ξ‖ ^ 2
        ∂(gaussianReal 0 ⟨t₀ / 8, by positivity⟩) = 0 :=
      (mul_eq_zero.1 (hdiff_val ▸ hdiff0)).resolve_left (inv_ne_zero ht₀_pos.ne')
    let v₀ : ℝ≥0 := ⟨t₀ / 8, by positivity⟩
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by have : t₀ / 8 = 0 := congrArg NNReal.toReal h; linarith
    have hcont_sq : Continuous fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2 := by fun_prop
    have hint_sq : Integrable (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) (gaussianReal 0 v₀) :=
      Integrable.of_bound hcont_sq.aestronglyMeasurable ((μ.real Set.univ + ν.real Set.univ) ^ 2)
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
            (add_le_add (norm_charFun_le _) (norm_charFun_le _))) 2)
    have hae_restr : (fun ξ : ℝ ↦ ‖charFun μ ξ - charFun ν ξ‖ ^ 2) =ᵐ[volume.restrict Set.univ]
        0 := by
      rw [Measure.restrict_univ]
      exact (gaussianReal_absolutelyContinuous' 0 hv₀_ne).ae_eq
        ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).1
          hint_zero)
    have hEqOn := Measure.eqOn_open_of_ae_eq hae_restr isOpen_univ hcont_sq.continuousOn
      continuousOn_const
    exact hne (Measure.ext_of_charFun (by
      ext ξ; exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (hEqOn (Set.mem_univ ξ))))))
  have hD_toReal : 0 < D.toReal := ENNReal.toReal_pos hD_pos.ne' hD_lt.ne
  have hidR : (ENNReal.ofReal (Real.log 4) * (μ Set.univ * μ Set.univ) +
        2 * shiftedLogEnergy μ μ).toReal +
      (ENNReal.ofReal (Real.log 4) * (ν Set.univ * ν Set.univ) +
        2 * shiftedLogEnergy ν ν).toReal =
      (2 * (ENNReal.ofReal (Real.log 4) * (μ Set.univ * ν Set.univ) +
        2 * shiftedLogEnergy μ ν)).toReal + D.toReal := by
    rw [← ENNReal.toReal_add hT₁_lt.ne hT₂_lt.ne, ← ENNReal.toReal_add hT₁₂_lt.ne hD_lt.ne]
    exact congrArg ENNReal.toReal hid
  rw [energyTerm_toReal hμ.2.2, energyTerm_toReal hν.2.2, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    energyTerm_toReal hμν_fin, hmass_r] at hidR
  have hE1 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ.2.1 hμ.2.1 hμ.2.2
  have hE2 := tonelli_extLogPotential_of_hasFiniteLogEnergy hν.2.1 hν.2.1 hν.2.2
  have hE12 := tonelli_extLogPotential_of_hasFiniteLogEnergy hμ.2.1 hν.2.1 hμν_fin
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]] at hidR
  rw [logEnergy_def, hE1.1, hE1.2, hmass_r, logEnergy_def, hE2.1, hE2.2, hE12.1, hE12.2, hmass_r]
  linarith

/-! ### Part 3: Energy-to-capacity and capacity-to-energy bridges -/

private lemma exists_prod_X_sub_C_of_monic_deg :
    ∀ {n : ℕ} {P : ℂ[X]}, P.Monic → P.natDegree = n →
      ∃ ξ : Fin n → ℂ, P = ∏ i : Fin n, (X - C (ξ i))
  | 0, _, hP, hdeg => ⟨Fin.elim0, by simpa using eq_one_of_monic_natDegree_zero hP hdeg⟩
  | n + 1, P, hP, hdeg => by
    have hdeg_pos : 0 < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero, hdeg]; exact Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hw
    have hmon_w : (X - C w : ℂ[X]).Monic := monic_X_sub_C w
    have hQ_mon : Q.Monic := hmon_w.of_mul_monic_left (hPQ ▸ hP)
    have hQ_deg : Q.natDegree = n := by
      have h1 : P.natDegree = (X - C w).natDegree + Q.natDegree := by
        rw [hPQ, hmon_w.natDegree_mul hQ_mon]
      rw [hdeg, natDegree_X_sub_C] at h1; omega
    obtain ⟨ξ, rfl⟩ := exists_prod_X_sub_C_of_monic_deg hQ_mon hQ_deg
    exact ⟨Fin.snoc ξ w, by rw [Fin.prod_univ_castSucc]; simp [hPQ, mul_comm]⟩

/-- If `μ` has finite shifted logarithmic energy on `deltaSet`, every compact set `K ⊆ deltaSet`
with `0 < μ K` has positive logarithmic capacity. -/
theorem logCapacity_pos_of_hasFiniteLogEnergyOnIcc {μ : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ deltaSet)
    (hKpos : 0 < μ K) : 0 < Complex.logCapacity (Complex.ofReal '' K) := by
  have := hμ.1; have := nullSingletonClass_of_hasFiniteLogEnergyOnIcc hμ
  let μK : Measure ℝ := μ.restrict K
  let g : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y, shiftedLogKernel x y ∂μK
  have hg_meas : Measurable g := measurable_shiftedLogKernel.lintegral_prod_right'
  have hμK_en : ∫⁻ x, g x ∂μK < ⊤ := by
    rw [← lintegral_prod (fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2)
      measurable_shiftedLogKernel.aemeasurable]
    exact (lintegral_mono' (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      le_rfl).trans_lt hμ.2.2
  let S (M : ℕ) : Set ℝ := {x ∈ K | g x ≤ (M : ℝ≥0∞)}
  obtain ⟨M, hMpos⟩ : ∃ M : ℕ, 0 < μ (S M) := by
    by_contra hno
    have hzero : ∀ M : ℕ, μ (S M) = 0 := fun M ↦ (not_lt.1 fun h ↦ hno ⟨M, h⟩).antisymm zero_le
    have hae_top : μ {x ∈ K | g x = ⊤} = 0 := by
      have h1 : μK {x | g x = ⊤} = 0 := by
        simpa [not_lt] using ae_iff.1 (ae_lt_top hg_meas hμK_en.ne)
      have hgm : MeasurableSet {x | g x = ⊤} := hg_meas (measurableSet_singleton ⊤)
      dsimp only [μK] at h1; rwa [Measure.restrict_apply hgm, Set.inter_comm] at h1
    have hcov : K ⊆ (⋃ M : ℕ, S M) ∪ {x ∈ K | g x = ⊤} := fun x hx ↦ by
      by_cases htop : g x = ⊤
      · exact Or.inr ⟨hx, htop⟩
      · obtain ⟨M, hM⟩ := exists_nat_ge (g x).toNNReal
        refine Or.inl (Set.mem_iUnion.2 ⟨M, hx, ?_⟩)
        rw [← ENNReal.coe_toNNReal htop]; exact_mod_cast hM
    have hle : μ K ≤ (∑' M : ℕ, μ (S M)) + μ {x ∈ K | g x = ⊤} :=
      (measure_mono hcov).trans ((measure_union_le _ _).trans
        (add_le_add (measure_iUnion_le _) le_rfl))
    simp only [hzero, tsum_zero, hae_top, add_zero] at hle; exact hKpos.not_ge hle
  obtain ⟨K₁, hK₁S, hK₁, hK₁pos⟩ := (hK.measurableSet.inter (hg_meas measurableSet_Iic)
    ).exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hMpos
  have hK₁K : K₁ ⊆ K := hK₁S.trans (Set.sep_subset _ _)
  have hK₁sub : K₁ ⊆ deltaSet := hK₁K.trans hKsub
  have hK₁ne : K₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hK₁pos
  let ν : Measure ℝ := μ.restrict K₁
  have hν_null : NullSingletonClass ν :=
    ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) zero_le⟩
  have hν_pos : 0 < ν.real Set.univ :=
    ENNReal.toReal_pos (by simpa [ν] using hK₁pos.ne') (measure_ne_top ν _)
  have hν_compl : ν K₁ᶜ = 0 := by
    rw [Measure.restrict_apply hK₁.measurableSet.compl, Set.compl_inter_self, measure_empty]
  have hν_bd : ∀ x ∈ K₁, ∫⁻ y, shiftedLogKernel x y ∂ν ≤ (M : ℝ≥0∞) := fun x hx ↦
    (lintegral_mono' (Measure.restrict_mono hK₁K le_rfl) le_rfl).trans (hK₁S hx).2
  have hcap_le : 0 < Real.exp (-((M : ℝ) / ν.real Set.univ)) ∧
      Real.exp (-((M : ℝ) / ν.real Set.univ)) ≤ Complex.logCapacity (Complex.ofReal '' K₁) := by
    refine ⟨Real.exp_pos _, ?_⟩; classical
    rw [Complex.logCapacity_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (hK₁.image Complex.continuous_ofReal).isBounded h]
    refine le_ciInf fun m ↦ ?_
    obtain ⟨P, hPmon, hPdeg, hPbd⟩ := Complex.exists_monic_chebyshevPolynomial
      (hK₁.image Complex.continuous_ofReal) (hK₁ne.image _) (m + 1)
    set r : ℝ := Complex.chebyshevNumber (m + 1) (Complex.ofReal '' K₁)
    rcases le_or_gt 1 r with hr1 | hr_lt
    · exact (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))).trans
        (Real.one_le_rpow hr1 (by positivity))
    · have hr_pos : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := le_antisymm (not_lt.1 hr0) (Complex.chebyshevNumber_nonneg _ _)
        have hsub_fin : K₁ ⊆ Complex.ofReal ⁻¹' (P.roots.toFinset : Set ℂ) := fun y hy ↦
          Multiset.mem_toFinset.2 ((mem_roots hPmon.ne_zero).2
            (norm_le_zero_iff.1 (hr_eq ▸ hPbd (y : ℂ) ⟨y, hy, rfl⟩)))
        exact hK₁pos.ne' ((P.roots.toFinset.finite_toSet.preimage
          Complex.ofReal_injective.injOn).subset hsub_fin |>.measure_zero μ)
      obtain ⟨ξ, rfl⟩ := exists_prod_X_sub_C_of_monic_deg hPmon hPdeg
      choose w hwK₁ hwMin using fun i : Fin (m + 1) ↦ hK₁.exists_isMinOn hK₁ne
        (by fun_prop : Continuous fun y : ℝ ↦ ‖(y : ℂ) - ξ i‖).continuousOn
      have hae_y : ∀ᵐ y : ℝ ∂ν, y ∈ K₁ ∧ ∀ i : Fin (m + 1), (y : ℂ) ≠ ξ i ∧ y ≠ w i := by
        refine (ae_iff.2 hν_compl).and (ae_all_iff.2 fun i ↦ ?_)
        have hsub : ({y : ℝ | (y : ℂ) = ξ i} : Set ℝ).Subsingleton :=
          fun a ha b hb ↦ Complex.ofReal_injective (ha.trans hb.symm)
        exact (ae_iff.2 (by simpa [Set.compl_def] using hsub.measure_zero ν)).and
          (ae_iff.2 (by simp [hν_null.measure_singleton (w i)]))
      have hae_ker : ∀ᵐ y : ℝ ∂ν,
          ENNReal.ofReal (-Real.log r) ≤ ∑ i : Fin (m + 1), shiftedLogKernel (w i) y := by
        filter_upwards [hae_y] with y ⟨hyK₁, hy_ne⟩
        have hprod_pos : ∀ i : Fin (m + 1), 0 < ‖(y : ℂ) - ξ i‖ :=
          fun i ↦ norm_sub_pos_iff.2 (hy_ne i).1
        have hprod_le : ∏ i : Fin (m + 1), ‖(y : ℂ) - ξ i‖ ≤ r := by
          simpa [eval_prod, norm_prod] using hPbd (y : ℂ) ⟨y, hyK₁, rfl⟩
        have hlog_le : -Real.log r ≤ ∑ i : Fin (m + 1), -Real.log ‖(y : ℂ) - ξ i‖ := by
          rw [Finset.sum_neg_distrib, ← Real.log_prod (fun i _ ↦ (hprod_pos i).ne')]
          exact neg_le_neg (Real.log_le_log (Finset.prod_pos fun i _ ↦ hprod_pos i) hprod_le)
        have hterm (i : Fin (m + 1)) :
            -Real.log ‖(y : ℂ) - ξ i‖ ≤ Real.log 2 - Real.log |y - w i| := by
          have h1 : |y - w i| = ‖(y : ℂ) - (w i : ℂ)‖ := by
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have h2 : ‖(y : ℂ) - (w i : ℂ)‖ ≤ ‖(y : ℂ) - ξ i‖ + ‖(w i : ℂ) - ξ i‖ := by
            simpa [sub_sub_sub_cancel_right] using norm_sub_le ((y : ℂ) - ξ i) ((w i : ℂ) - ξ i)
          have hpos_w : 0 < |y - w i| := abs_pos.2 (sub_ne_zero.2 (hy_ne i).2)
          have hdiv := Real.log_le_log (half_pos hpos_w)
            (by linarith [isMinOn_iff.1 (hwMin i) y hyK₁] : |y - w i| / 2 ≤ ‖(y : ℂ) - ξ i‖)
          rw [Real.log_div hpos_w.ne' (by norm_num)] at hdiv; linarith
        have hnn : ∀ i : Fin (m + 1), i ∈ Finset.univ → 0 ≤ Real.log 2 - Real.log |y - w i| :=
          fun i _ ↦ sub_nonneg.2 (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 (hy_ne i).2))
            (abs_sub_le_two_of_mem_deltaSet (hK₁sub hyK₁) (hK₁sub (hwK₁ i))))
        calc ENNReal.ofReal (-Real.log r)
            ≤ ENNReal.ofReal (∑ i : Fin (m + 1), (Real.log 2 - Real.log |y - w i|)) :=
              ENNReal.ofReal_le_ofReal (hlog_le.trans (Finset.sum_le_sum fun i _ ↦ hterm i))
          _ = ∑ i : Fin (m + 1), ENNReal.ofReal (Real.log 2 - Real.log |y - w i|) :=
              ENNReal.ofReal_sum_of_nonneg hnn
          _ = ∑ i : Fin (m + 1), shiftedLogKernel (w i) y := Finset.sum_congr rfl fun i _ ↦ by
              rw [shiftedLogKernel_of_ne (hy_ne i).2.symm, abs_sub_comm]
      have hlint : ENNReal.ofReal (-Real.log r) * ν Set.univ ≤
          ((m + 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by
        calc ENNReal.ofReal (-Real.log r) * ν Set.univ
            = ∫⁻ _y, ENNReal.ofReal (-Real.log r) ∂ν := (lintegral_const _).symm
          _ ≤ ∫⁻ y, ∑ i : Fin (m + 1), shiftedLogKernel (w i) y ∂ν := lintegral_mono_ae hae_ker
          _ = ∑ i : Fin (m + 1), ∫⁻ y, shiftedLogKernel (w i) y ∂ν :=
              lintegral_finsetSum _ fun i _ ↦ measurable_shiftedLogKernel_apply (w i)
          _ ≤ ∑ _i : Fin (m + 1), (M : ℝ≥0∞) := Finset.sum_le_sum fun i _ ↦ hν_bd (w i) (hwK₁ i)
          _ = ((m + 1 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) := by simp
      have hR := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (m + 1)) (ENNReal.natCast_ne_top M)) hlint
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (neg_nonneg.2 (Real.log_nonpos hr_pos.le hr_lt.le)),
        ← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hR
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hdiv : -Real.log r ≤ ((m + 1 : ℕ) : ℝ) * ((M : ℝ) / ν.real Set.univ) :=
        ((le_div_iff₀ hν_pos).2 hR).trans_eq (by ring)
      have hlog_rpow :
          -((M : ℝ) / ν.real Set.univ) ≤ Real.log (r ^ (((m + 1 : ℕ) : ℝ)⁻¹)) := by
        rw [Real.log_rpow hr_pos, neg_le, ← neg_mul]
        calc -((m + 1 : ℕ) : ℝ)⁻¹ * Real.log r = (((m + 1 : ℕ) : ℝ)⁻¹) * (-Real.log r) := by ring
          _ ≤ (((m + 1 : ℕ) : ℝ)⁻¹) *
              (((m + 1 : ℕ) : ℝ) * ((M : ℝ) / ν.real Set.univ)) := by gcongr
          _ = (M : ℝ) / ν.real Set.univ := by field_simp
      exact (Real.exp_le_exp.2 hlog_rpow).trans_eq (Real.exp_log (Real.rpow_pos_of_pos hr_pos _))
  exact lt_of_lt_of_le hcap_le.1 (hcap_le.2.trans
    (Complex.logCapacity_mono (Set.image_mono hK₁K) (hK.image Complex.continuous_ofReal).isBounded))

/-- Every finite-energy measure on `deltaSet` assigns measure `0` to every measurable set of
zero inner logarithmic capacity. -/
theorem measure_eq_zero_of_isZeroCapacity_of_hasFiniteLogEnergyOnIcc {μ : Measure ℝ}
    (hμ : HasFiniteLogEnergyOnIcc μ) {E : Set ℝ} (hEm : MeasurableSet E)
    (hE : IsZeroCapacity E) : μ E = 0 := by
  have := hμ.1
  have hEq : μ E = μ (E ∩ deltaSet) := by
    have hsub : E ⊆ (E ∩ deltaSet) ∪ deltaSetᶜ := fun x hx ↦ by
      by_cases hd : x ∈ deltaSet <;> [exact Or.inl ⟨hx, hd⟩; exact Or.inr hd]
    exact le_antisymm
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hμ.2.1, add_zero])))
      (measure_mono Set.inter_subset_left)
  by_contra hne
  have hpos : 0 < μ (E ∩ deltaSet) := lt_of_le_of_ne zero_le (hEq ▸ Ne.symm hne)
  obtain ⟨K, hKE, hK, hKpos⟩ := (hEm.inter isClosed_deltaSet.measurableSet
    ).exists_lt_isCompact_of_ne_top (measure_ne_top μ _) hpos
  exact (logCapacity_pos_of_hasFiniteLogEnergyOnIcc hμ hK
    (hKE.trans Set.inter_subset_right) hKpos).ne' (hE K (hKE.trans Set.inter_subset_left) hK)

/-! ### Part 4: Lower semicontinuity tools on `deltaSet` -/

/-- Any lower semicontinuous `EReal`-valued function on a nonempty compact set attains its minimum
on that set. -/
theorem IsCompact.exists_isMinOn_lowerSemicontinuousOn_ereal {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hne : K.Nonempty) {φ : α → EReal}
    (hφ : LowerSemicontinuousOn φ K) :
    ∃ a ∈ K, IsMinOn φ K a :=
  hφ.exists_isMinOn hne hK

/-- Any lower semicontinuous `EReal`-valued function bounded away from `⊥` on a compact set is
uniformly bounded below by a real constant on that set. -/
theorem IsCompact.exists_real_le_of_lowerSemicontinuousOn_ereal {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) {φ : α → EReal} (hφ : LowerSemicontinuousOn φ K)
    (hbot : ∀ x ∈ K, ⊥ < φ x) :
    ∃ c : ℝ, ∀ x ∈ K, (c : EReal) ≤ φ x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ h ↦ False.elim h⟩
  obtain ⟨a, ha, hmin⟩ := IsCompact.exists_isMinOn_lowerSemicontinuousOn_ereal hK hne hφ
  by_cases ha_top : φ a = ⊤
  · exact ⟨0, fun x hx ↦ by
      have h := isMinOn_iff.1 hmin x hx; rw [ha_top, top_le_iff] at h; rw [h]; exact le_top⟩
  · refine ⟨(φ a).toReal, fun x hx ↦ ?_⟩
    rw [EReal.coe_toReal ha_top (hbot a ha).ne']; exact hmin hx

/-- Infimal-convolution regularization
`φ_n(x) = inf_{y ∈ deltaSet, φ(y) < ⊤} (φ(y) + n * |x - y|)` on `ℝ`. -/
noncomputable def phiInfConv (φ : ℝ → EReal) (n : ℕ) (x : ℝ) : ℝ :=
  sInf ((fun y : ℝ ↦ (φ y).toReal + (n : ℝ) * |x - y|) '' {y ∈ deltaSet | φ y < ⊤})

/-- Definitional unfolding of `phiInfConv`. -/
theorem phiInfConv_def (φ : ℝ → EReal) (n : ℕ) (x : ℝ) :
    phiInfConv φ n x =
      sInf ((fun y : ℝ ↦ (φ y).toReal + (n : ℝ) * |x - y|) '' {y ∈ deltaSet | φ y < ⊤}) := by
  rfl

/-- Lipschitz continuous, bounded, monotone increasing infimal-convolution approximation of a
lower semicontinuous `EReal`-valued field on `deltaSet`. -/
theorem lsc_infConv_monotone_approx {φ : ℝ → EReal} (hφ : LowerSemicontinuousOn φ deltaSet)
    {c₀ : ℝ} (hc₀ : ∀ x ∈ deltaSet, (c₀ : EReal) ≤ φ x) (hne : ∃ x₀ ∈ deltaSet, φ x₀ < ⊤) :
    (∀ n : ℕ, Continuous (phiInfConv φ n)) ∧
      (∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ deltaSet, |phiInfConv φ n x| ≤ C) ∧
      (∀ n : ℕ, ∀ x : ℝ, c₀ ≤ phiInfConv φ n x) ∧
      (∀ m n : ℕ, m ≤ n → ∀ x : ℝ, phiInfConv φ m x ≤ phiInfConv φ n x) ∧
      (∀ n : ℕ, ∀ x ∈ deltaSet, (phiInfConv φ n x : EReal) ≤ φ x) ∧
      (∀ x ∈ deltaSet, (⨆ n : ℕ, (phiInfConv φ n x : EReal)) = φ x) := by
  let S : Set ℝ := {y ∈ deltaSet | φ y < ⊤}
  have hphi (m : ℕ) (z : ℝ) :
      phiInfConv φ m z = sInf ((fun y : ℝ ↦ (φ y).toReal + (m : ℝ) * |z - y|) '' S) :=
    phiInfConv_def φ m z
  obtain ⟨x₀, hx₀_mem, hx₀_lt⟩ := hne
  have hcoe_real {y : ℝ} (hy : y ∈ deltaSet) (hlt : φ y < ⊤) :
      φ y = ((φ y).toReal : EReal) ∧ c₀ ≤ (φ y).toReal := by
    have hbot : φ y ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe c₀) (hc₀ y hy)).ne'
    have hcoe : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hlt.ne hbot).symm
    exact ⟨hcoe, EReal.coe_le_coe_iff.1 (hcoe ▸ hc₀ y hy)⟩
  have hne_im (n : ℕ) (x : ℝ) :
      ((fun y : ℝ ↦ (φ y).toReal + (n : ℝ) * |x - y|) '' S).Nonempty :=
    ⟨_, x₀, ⟨hx₀_mem, hx₀_lt⟩, rfl⟩
  have hbdd (n : ℕ) (x : ℝ) : BddBelow ((fun y : ℝ ↦ (φ y).toReal + (n : ℝ) * |x - y|) '' S) :=
    ⟨c₀, by
      rintro _ ⟨y, hy, rfl⟩
      exact (hcoe_real hy.1 hy.2).2.trans (le_add_of_nonneg_right (by positivity))⟩
  have hlow (n : ℕ) (x : ℝ) : c₀ ≤ phiInfConv φ n x := by
    rw [hphi]
    exact le_csInf (hne_im n x) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hcoe_real hy.1 hy.2).2.trans (le_add_of_nonneg_right (by positivity)))
  have hle (n : ℕ) (x : ℝ) (hx : x ∈ deltaSet) : (phiInfConv φ n x : EReal) ≤ φ x := by
    by_cases htop : φ x = ⊤
    · rw [htop]; exact le_top
    · have hval : phiInfConv φ n x ≤ (φ x).toReal := by
        rw [hphi]
        simpa using csInf_le (hbdd n x) ⟨x, ⟨hx, lt_top_iff_ne_top.2 htop⟩, rfl⟩
      rw [(hcoe_real hx (lt_top_iff_ne_top.2 htop)).1]; exact EReal.coe_le_coe_iff.2 hval
  have hcont (n : ℕ) : Continuous (phiInfConv φ n) := by
    have h1 (a b : ℝ) : phiInfConv φ n a - phiInfConv φ n b ≤ (n : ℝ) * |a - b| := by
      rw [hphi n a, hphi n b, sub_le_iff_le_add]
      have hsub : sInf ((fun y : ℝ ↦ (φ y).toReal + (n : ℝ) * |a - y|) '' S) - (n : ℝ) * |a - b| ≤
          sInf ((fun y : ℝ ↦ (φ y).toReal + (n : ℝ) * |b - y|) '' S) := by
        refine le_csInf (hne_im n b) fun _ ⟨y, hy, hyrfl⟩ ↦ ?_
        rw [← hyrfl]; have hcs := csInf_le (hbdd n a) ⟨y, hy, rfl⟩
        have htri : |a - y| ≤ |a - b| + |b - y| := by
          simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - y)
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      linarith
    rw [Metric.continuous_iff]; intro x ε hε
    refine ⟨ε / ((n : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢; have h21 := h1 x y; rw [abs_sub_comm] at h21
    calc |phiInfConv φ n y - phiInfConv φ n x| ≤ (n : ℝ) * |y - x| :=
          abs_le.2 ⟨by linarith, h1 y x⟩
      _ ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) := by gcongr
      _ < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
          nlinarith [show 0 < ε / ((n : ℝ) + 1) by positivity]
      _ = ε := by field_simp
  have hbdd_set (n : ℕ) : ∃ C : ℝ, ∀ x ∈ deltaSet, |phiInfConv φ n x| ≤ C := by
    refine ⟨max (|c₀|) (|(φ x₀).toReal + (n : ℝ) * 2|), fun x hx ↦ ?_⟩
    have hup : phiInfConv φ n x ≤ (φ x₀).toReal + (n : ℝ) * 2 := by
      rw [hphi]; have hcs := csInf_le (hbdd n x) ⟨x₀, ⟨hx₀_mem, hx₀_lt⟩, rfl⟩
      have h2 := abs_sub_le_two_of_mem_deltaSet hx hx₀_mem
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have h1 := neg_abs_le c₀; have h2 := le_max_left (|c₀|) (|(φ x₀).toReal + (n : ℝ) * 2|)
    have h3 := hlow n x
    exact abs_le.2 ⟨by linarith, hup.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hmono (m n : ℕ) (hmn : m ≤ n) (x : ℝ) : phiInfConv φ m x ≤ phiInfConv φ n x := by
    rw [hphi m x, hphi n x]
    refine le_csInf (hne_im n x) fun _ ⟨y, hy, hyrfl⟩ ↦ ?_
    rw [← hyrfl]; have hcs := csInf_le (hbdd m x) ⟨y, hy, rfl⟩
    have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn; nlinarith [abs_nonneg (x - y)]
  refine ⟨hcont, hbdd_set, hlow, hmono, hle, fun x hx ↦ le_antisymm (iSup_le fun n ↦ hle n x hx) ?_⟩
  by_contra hlt; push Not at hlt
  set supVal : EReal := ⨆ n : ℕ, (phiInfConv φ n x : EReal)
  have hbot_sup : ⊥ < supVal := lt_of_lt_of_le (EReal.bot_lt_coe c₀)
    ((EReal.coe_le_coe_iff.2 (hlow 0 x)).trans
      (le_iSup (fun n : ℕ ↦ (phiInfConv φ n x : EReal)) 0))
  have hcoe_sup : supVal = (supVal.toReal : EReal) :=
    (EReal.coe_toReal (hlt.trans_le le_top).ne hbot_sup.ne').symm
  obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, supVal.toReal < r ∧ (r : EReal) < φ x := by
    by_cases hφ_top : φ x = ⊤
    · exact ⟨supVal.toReal + 1, by linarith, hφ_top ▸ EReal.coe_lt_top _⟩
    · set v : ℝ := (φ x).toReal
      have hcoe_φ : φ x = (v : EReal) := (hcoe_real hx (lt_top_iff_ne_top.2 hφ_top)).1
      rw [hcoe_sup, hcoe_φ, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(supVal.toReal + v) / 2, by linarith,
        by rw [hcoe_φ, EReal.coe_lt_coe_iff]; linarith⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hφ x hx (r : EReal) hr_lt)
  obtain ⟨n, hn⟩ := exists_nat_ge ((r - c₀) / δ)
  have hr_bd : r ≤ c₀ + (n : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hn hδ_pos.le
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at this; linarith
  have hr_le : r ≤ phiInfConv φ n x := by
    rw [hphi]; refine le_csInf (hne_im n x) fun _ ⟨y, hy, hyrfl⟩ ↦ ?_
    rw [← hyrfl]
    by_cases hyδ : |x - y| < δ
    · have hy_lt : (r : EReal) < φ y :=
        hδ ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hyδ, hy.1⟩
      rw [(hcoe_real hy.1 hy.2).1, EReal.coe_lt_coe_iff] at hy_lt
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n, abs_nonneg (x - y)]
    · push Not at hyδ; have hc := (hcoe_real hy.1 hy.2).2
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hcontr : (r : EReal) ≤ supVal :=
    (EReal.coe_le_coe_iff.2 hr_le).trans (le_iSup (fun k : ℕ ↦ (phiInfConv φ k x : EReal)) n)
  rw [hcoe_sup, EReal.coe_le_coe_iff] at hcontr; linarith

end Papers.arxiv_2501_09199
