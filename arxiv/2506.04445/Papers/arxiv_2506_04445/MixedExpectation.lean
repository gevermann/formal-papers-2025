module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2506_04445.Divergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Mixed-Measure Integration, Empirical Criterion, Identifiability, and Eq. (20) Analysis

Formalizes mixed-measure integration (`ssaltMixedMeasure`), the Equation (19)-consistent
empirical DPD/MLE criterion (`ssaltDPDCriterionSingle`, `ssaltDPDCriterionAvg`), strict global
population identifiability, uniform regularity bounds on compact balls, and the Section 2 /
Proposition 1 cross-term sign analysis (Section 5 non-stationarity witness) of Jaenada, Millán,
and Pardo, *Robust Estimation in Step-Stress Experiments under Exponential Lifetime Distributions*
(`arXiv:2506.04445v1`), under standard Lean axioms.

## Main definitions

- `ssaltWeightRpow`: clamped $\beta$-power density/survival weight $w_\theta(t)^\beta$.
- `ssaltDPDCriterionSingle`, `ssaltDPDCriterionAvg`: Equation (19)-consistent single-observation
  and sample-averaged empirical DPD/MLE criteria.
- `ssaltDPDLossSingle_plus`, `ssaltDPDLossAvg_plus`: literal `+`-signed single-observation and
  sample-averaged DPD losses corresponding to Eq. (20) / Proposition 1.

## Main results

- `integral_ssaltMixedMeasure`: Bochner integral decomposition over $(0, \tau_1)$,
  $(\tau_1, \tau_2)$, and the survival atom at $\tau_2$.
- `ssaltDPDCriterionAvg_zero_eq`, `ssaltDPDCriterionAvg_eq_ssaltH1_add_ssaltH2`,
  `ssaltDPDCriterionAvg_eq_ssaltDPDLossIntegral`: equivalence of the empirical criterion with
  Type-I censored MLE ($\beta = 0$) and corrected Proposition 1 (`ssaltH1 + ssaltH2`, $\beta > 0$).
- `exists_bound_ssaltDPDCriterionSingle`, `exists_lipschitz_ssaltDPDCriterionSingle`,
  `continuous_ssaltDPDCriterionSingle`: uniform bounds and Lipschitz regularity on closed balls.
- `integral_ssaltDPDCriterionSingle_eq_mixedDPD_sub`,
  `integral_ssaltDPDCriterionSingle_zero_sub_self_eq_mixedKL`: population expectation identities
  relating the empirical criterion to `ssaltMixedDPD` and `ssaltMixedKL`.
- `isMinOn_integral_ssaltDPDCriterionSingle`, `strictMin_integral_ssaltDPDCriterionSingle`,
  `strictMin_integral_ssaltDPDCriterionSingle_a0`,
  `strictMin_integral_ssaltDPDCriterionSingle_a1`,
  `hasFDerivAt_integral_ssaltDPDCriterionSingle_self`: global and marginal strict identifiability
  and population stationarity at `!₂[a₀, a₁]`.
- `fderiv_integral_ssaltDPDLossSingle_plus_section5_ne_zero`,
  `not_isLocalMin_integral_ssaltDPDLossSingle_plus_section5`: Section 5 witness showing the
  printed `+`-signed loss is neither stationary nor locally minimized at `!₂[7 / 2, -1]`.

## Source correspondence

- Section 2: Eq. (17), Eq. (19), Eq. (20), and Proposition 1.
- Section 5: experimental design parameters
  $(\beta = 1, a_0 = 7/2, a_1 = -1, x_1 = 1, x_2 = 2, \tau_1 = 10, \tau_2 = 33)$ used in the
  `+`-signed empirical DPD non-stationarity and non-minimality witness.
-/

public section

open Filter MeasureTheory Real Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_04445

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev D2 := StrongDual ℝ E2

private noncomputable abbrev sc := ssaltScale

private noncomputable abbrev pdf := expBranchPdf

private noncomputable abbrev sm := ssaltSurvivalMass

private noncomputable abbrev μM (a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ) :=
  ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂

/-! ### 1. Integration and $L^p$ Theory for `ssaltMixedMeasure` -/

/-- Under $0 \le \tau_1 < \tau_2$, `ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂` is supported almost
everywhere on `Ioc 0 τ₂`. -/
theorem ae_mem_Ioc_ssaltMixedMeasure {lam₁ lam₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₁ < τ₂) :
    ∀ᵐ t ∂(ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂), t ∈ Ioc 0 τ₂ := by
  rw [ae_iff, ssaltMixedMeasure_def, show {a : ℝ | a ∉ Ioc 0 τ₂} = (Ioc 0 τ₂)ᶜ from rfl]
  simp only [add_apply, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Ioc.compl,
    Measure.restrict_restrict measurableSet_Ioc.compl, (disjoint_compl_left_iff_subset.mpr
      (Ioc_subset_Ioc_right hτ₂.le)).inter_eq, (disjoint_compl_left_iff_subset.mpr
      (Ioc_subset_Ioc_left hτ₁)).inter_eq, Measure.restrict_empty, lintegral_zero_measure,
    Measure.dirac_apply' _ measurableSet_Ioc.compl]; simp [lt_of_le_of_lt hτ₁ hτ₂]

/-- Under $0 \le \tau_1 < \tau_2$, observations are strictly positive a.e. under
`ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂`. -/
theorem ae_pos_ssaltMixedMeasure {lam₁ lam₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : τ₁ < τ₂) :
    ∀ᵐ t ∂(ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂), 0 < t :=
  (ae_mem_Ioc_ssaltMixedMeasure hτ₁ hτ₂).mono fun _ ht ↦ ht.1

/-- An a.e. strongly measurable function uniformly bounded on `Ioc 0 τ₂` lies in $L^p$ of
`ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂` for all $p \in [0, \infty]$. -/
theorem memLp_ssaltMixedMeasure_of_bounded_on_Ioc {E : Type*} [NormedAddCommGroup E]
    {lam₁ lam₂ τ₁ τ₂ C : ℝ} {p : ℝ≥0∞} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) {φ : ℝ → E} (hφ : AEStronglyMeasurable φ
      (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂)) (hbdd : ∀ t ∈ Ioc 0 τ₂, ‖φ t‖ ≤ C) :
    MemLp φ p (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) :=
  have := isProbabilityMeasure_ssaltMixedMeasure hlam₁ hlam₂ hτ₁ hτ₂
  MemLp.of_bound hφ C ((ae_mem_Ioc_ssaltMixedMeasure hτ₁.le hτ₂).mono hbdd)

/-- An a.e. strongly measurable function uniformly bounded on `Ioc 0 τ₂` is integrable with
respect to `ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂`. -/
theorem integrable_ssaltMixedMeasure_of_bounded_on_Ioc {E : Type*} [NormedAddCommGroup E]
    {lam₁ lam₂ τ₁ τ₂ C : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) {φ : ℝ → E} (hφ : AEStronglyMeasurable φ
      (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂)) (hbdd : ∀ t ∈ Ioc 0 τ₂, ‖φ t‖ ≤ C) :
    Integrable φ (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) :=
  memLp_one_iff_integrable.mp (memLp_ssaltMixedMeasure_of_bounded_on_Ioc hlam₁ hlam₂ hτ₁ hτ₂ hφ
    hbdd)

/-- A function continuous on `Icc 0 τ₂` lies in $L^p$ of `ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂`
for all $p \in [0, \infty]$. -/
theorem memLp_ssaltMixedMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {lam₁ lam₂ τ₁ τ₂ : ℝ} {p : ℝ≥0∞} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) {φ : ℝ → E} (hcont : ContinuousOn φ (Icc 0 τ₂)) :
    MemLp φ p (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) :=
  let ⟨_, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  memLp_ssaltMixedMeasure_of_bounded_on_Ioc hlam₁ hlam₂ hτ₁ hτ₂ (by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_Ioc_ssaltMixedMeasure hτ₁.le hτ₂)]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    fun t ht ↦ hC t (Ioc_subset_Icc_self ht)

/-- A function continuous on `Icc 0 τ₂` is integrable with respect to
`ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂`. -/
theorem integrable_ssaltMixedMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {lam₁ lam₂ τ₁ τ₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) {φ : ℝ → E} (hcont : ContinuousOn φ (Icc 0 τ₂)) :
    Integrable φ (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) :=
  memLp_one_iff_integrable.mp (memLp_ssaltMixedMeasure_of_continuousOn hlam₁ hlam₂ hτ₁ hτ₂ hcont)

private lemma cont_pdf (lam : ℝ) : Continuous (expBranchPdf lam) :=
  show Continuous (fun t ↦ expBranchPdf lam t) from by simp_rw [expBranchPdf_def]; fun_prop

private lemma cont_spdf (lam₁ lam₂ τ₁ : ℝ) : Continuous (fun t ↦ expBranchPdf lam₂
    (t + ceShift lam₁ lam₂ τ₁)) := (cont_pdf lam₂).comp (continuous_id.add_const _)

private lemma pdf_pos (a b x t : ℝ) : 0 < expBranchPdf (ssaltScale a b x) t :=
  expBranchPdf_pos (ssaltScale_pos ..) _

private lemma int_withDensity_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} (hwm : Measurable w) (hw_nn : ∀ t,
      0 ≤ w t) {φ : ℝ → E} : (∫ t, φ t ∂(volume.restrict (Ioc a b)).withDensity fun t ↦
      ENNReal.ofReal (w t)) = ∫ t in a..b, w t • φ t := by
  rw [show (fun t ↦ ENNReal.ofReal (w t)) = fun t ↦ ((w t).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hwm.real_toNNReal, intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn t)]

/-- Decomposition of the Bochner integral against `ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂` into
interval integrals over $(0, \tau_1)$ and $(\tau_1, \tau_2)$ plus the survival atom at
$\tau_2$. -/
theorem integral_ssaltMixedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {lam₁ lam₂ τ₁ τ₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) {φ : ℝ → E} (hφ : Integrable φ (ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂)) :
    (∫ t, φ t ∂ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) = (∫ t in (0 : ℝ)..τ₁, expBranchPdf lam₁ t •
      φ t) + (∫ t in τ₁..τ₂, expBranchPdf lam₂ (t + ceShift lam₁ lam₂ τ₁) • φ t) +
      ssaltSurvivalMass lam₁ lam₂ τ₁ τ₂ • φ τ₂ := by
  rw [ssaltMixedMeasure_def] at hφ ⊢
  have h12 := integrable_add_measure.mp hφ; have h1 := integrable_add_measure.mp h12.1
  rw [integral_add_measure h12.1 h12.2, integral_add_measure h1.1 h1.2, int_withDensity_Ioc hτ₁.le
    (cont_pdf lam₁).measurable (fun t ↦ (expBranchPdf_pos hlam₁ t).le), int_withDensity_Ioc hτ₂.le
    (cont_spdf lam₁ lam₂ τ₁).measurable (fun _ ↦ (expBranchPdf_pos hlam₂ _).le),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ssaltSurvivalMass_pos ..).le]

/-! ### 2. Empirical Criterion (`ssaltDPDCriterionSingle`/`Avg`) and Eq. (20) Sign Discrepancy -/

/-- Clamped $\beta$-power density/survival weight $w_\theta(t)^\beta$. -/
noncomputable def ssaltWeightRpow (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let l₁ := ssaltScale (θ 0) (θ 1) x₁; let l₂ := ssaltScale (θ 0) (θ 1) x₂
  if t ≤ 0 then 0 else if t < τ₁ then expBranchPdf l₁ t ^ β else if t < τ₂ then
    expBranchPdf l₂ (t + ceShift l₁ l₂ τ₁) ^ β else ssaltSurvivalMass l₁ l₂ τ₁ τ₂ ^ β

/-- Piecewise definitional expansion of `ssaltWeightRpow`. -/
theorem ssaltWeightRpow_def (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ = if t ≤ 0 then 0 else if t < τ₁ then expBranchPdf
      (ssaltScale (θ 0) (θ 1) x₁) t ^ β else if t < τ₂ then expBranchPdf (ssaltScale (θ 0) (θ 1)
      x₂) (t + ceShift (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁) ^ β else
      ssaltSurvivalMass (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ ^ β := by
  unfold ssaltWeightRpow; rfl

/-- The clamped weight `ssaltWeightRpow` vanishes for nonpositive times $t \le 0$. -/
@[simp] theorem ssaltWeightRpow_of_nonpos {β x₁ x₂ τ₁ τ₂ t : ℝ} (ht : t ≤ 0) (θ : EuclideanSpace ℝ
    (Fin 2)) : ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ = 0 := by simp [ssaltWeightRpow, ht]

/-- First-stage branch formula for `ssaltWeightRpow` when $0 < t < \tau_1$. -/
theorem ssaltWeightRpow_of_mem_Ioo {β x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : t < τ₁) (θ :
    EuclideanSpace ℝ (Fin 2)) : ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ = expBranchPdf (ssaltScale (θ 0)
      (θ 1) x₁) t ^ β := by simp [ssaltWeightRpow, not_le.mpr ht0, ht1]

/-- Second-stage branch formula for `ssaltWeightRpow` when $0 < t$ and
$\tau_1 \le t < \tau_2$. -/
theorem ssaltWeightRpow_of_mem_Ico {β x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t) (ht2 :
    t < τ₂) (θ : EuclideanSpace ℝ (Fin 2)) : ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ = expBranchPdf
      (ssaltScale (θ 0) (θ 1) x₂) (t + ceShift (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0)
      (θ 1) x₂) τ₁) ^ β := by simp [ssaltWeightRpow, not_le.mpr ht0, not_lt.mpr ht1, ht2]

/-- Censoring-branch formula for `ssaltWeightRpow` when $0 < t$, $\tau_1 \le t$, and
$\tau_2 \le t$. -/
theorem ssaltWeightRpow_of_ge_tau2 {β x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t) (ht2 :
    τ₂ ≤ t) (θ : EuclideanSpace ℝ (Fin 2)) : ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ = ssaltSurvivalMass
      (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ ^ β := by
  simp [ssaltWeightRpow, not_le.mpr ht0, not_lt.mpr ht1, not_lt.mpr ht2]

/-- Nonnegativity of `ssaltWeightRpow`. -/
theorem ssaltWeightRpow_nonneg (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ := by
  rw [ssaltWeightRpow_def]; split_ifs; exacts [le_rfl, rpow_nonneg (pdf_pos ..).le _,
    rpow_nonneg (pdf_pos ..).le _, rpow_nonneg (ssaltSurvivalMass_pos ..).le _]

/-- Measurability of `t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ`. -/
theorem measurable_ssaltWeightRpow (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun t ↦ ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) := by
  simp_rw [ssaltWeightRpow_def]; exact .ite measurableSet_Iic measurable_const (.ite
    measurableSet_Iio ((cont_pdf _).measurable.pow_const β) (.ite measurableSet_Iio ((cont_spdf _
      _ τ₁).measurable.pow_const β) measurable_const))

private noncomputable def sLin (x : ℝ) : D2 :=
  (EuclideanSpace.proj (0 : Fin 2) : D2) + x • (EuclideanSpace.proj (1 : Fin 2) : D2)

private lemma sLin_apply (x : ℝ) (θ : E2) : sLin x θ = θ 0 + θ 1 * x := by simp [sLin]; ring

private noncomputable def nlA (τ₁ t : ℝ) : ℝ := if t ≤ 0 then 0 else if t < τ₁ then 1 else 0

private noncomputable def nlB (τ₁ τ₂ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < τ₁ then 0 else if t < τ₂ then 1 else 0

private noncomputable def nlC1 (τ₁ t : ℝ) : ℝ := if t ≤ 0 then 0 else if t < τ₁ then t else τ₁

private noncomputable def nlC2 (τ₁ τ₂ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < τ₁ then 0 else if t < τ₂ then t - τ₁ else τ₂ - τ₁

private lemma m_nl (τ₁ τ₂ : ℝ) : Measurable (nlA τ₁) ∧ Measurable (nlB τ₁ τ₂) ∧
    Measurable (nlC1 τ₁) ∧ Measurable (nlC2 τ₁ τ₂) :=
  let ic := measurableSet_Iic; let io {a : ℝ} := measurableSet_Iio (a := a)
  let mc {c : ℝ} : Measurable (fun _ : ℝ ↦ c) := measurable_const
  ⟨.ite ic mc (.ite io mc mc), .ite ic mc (.ite io mc (.ite io mc mc)), .ite ic mc
    (.ite io measurable_id mc), .ite ic mc (.ite io mc (.ite io (measurable_id.sub_const _) mc))⟩

private noncomputable def nlMass (x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) : ℝ := nlA τ₁ t * sLin x₁ θ +
  nlB τ₁ τ₂ t * sLin x₂ θ + nlC1 τ₁ t * exp (-sLin x₁ θ) + nlC2 τ₁ τ₂ t * exp (-sLin x₂ θ)

private lemma log_pdf_eq {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    log (expBranchPdf lam u) = -log lam - u / lam := by
  rw [expBranchPdf_def, log_mul (by positivity) (exp_ne_zero _), one_div, log_inv, log_exp]; ring

private lemma nlm_Ioo {x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : t < τ₁) (θ : E2) :
    nlMass x₁ x₂ τ₁ τ₂ t θ = -log (expBranchPdf (ssaltScale (θ 0) (θ 1) x₁) t) := by
  rw [log_pdf_eq (ssaltScale_pos _ _ _), ssaltScale_def, ← sLin_apply, div_eq_mul_inv, ← exp_neg]
  simp [nlMass, nlA, nlB, nlC1, nlC2, not_le.mpr ht0, ht1]; ring

private lemma nlm_Ico {x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t) (ht2 : t < τ₂) (θ : E2) :
    nlMass x₁ x₂ τ₁ τ₂ t θ = -log (expBranchPdf (ssaltScale (θ 0) (θ 1) x₂) (t + ceShift
      (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁)) := by
  rw [log_pdf_eq (ssaltScale_pos _ _ _),
    time_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
    ssaltScale_def, ssaltScale_def, ← sLin_apply, ← sLin_apply]
  simp only [log_exp, div_eq_mul_inv, ← exp_neg, nlMass, nlA, nlB, nlC1, nlC2, not_le.mpr ht0,
    not_lt.mpr ht1, ht2, ite_true, ite_false]; ring

private lemma nlm_tau2 {x₁ x₂ τ₁ τ₂ t : ℝ} (ht0 : 0 < t) (ht1 : τ₁ ≤ t) (ht2 : τ₂ ≤ t) (θ : E2) :
    nlMass x₁ x₂ τ₁ τ₂ t θ = -log (sm (sc (θ 0) (θ 1) x₁) (sc (θ 0) (θ 1) x₂) τ₁ τ₂) := by
  dsimp only [sm, sc]
  rw [ssaltSurvivalMass_eq_exp, log_exp, neg_div, neg_neg,
    tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
    ssaltScale_def, ssaltScale_def, ← sLin_apply, ← sLin_apply]
  simp only [div_eq_mul_inv, ← exp_neg, nlMass, nlA, nlB, nlC1, nlC2, not_le.mpr ht0,
    not_lt.mpr ht1, not_lt.mpr ht2, ite_false]; ring

/-- Equation (19)-consistent single-observation empirical DPD/MLE criterion. -/
noncomputable def ssaltDPDCriterionSingle (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ℝ := if β = 0 then nlMass x₁ x₂ τ₁ τ₂ t θ else ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂ -
  ((β + 1) / β) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ

private noncomputable abbrev crit := ssaltDPDCriterionSingle

private lemma crit0 (x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) :
    crit 0 x₁ x₂ τ₁ τ₂ t θ = nlMass x₁ x₂ τ₁ τ₂ t θ := by simp [ssaltDPDCriterionSingle]

/-- Branch formula for `ssaltDPDCriterionSingle` when $\beta \ne 0$. -/
theorem ssaltDPDCriterionSingle_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (x₁ x₂ τ₁ τ₂ t : ℝ) (θ :
    EuclideanSpace ℝ (Fin 2)) : ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ = ssaltH1 β (θ 0) (θ 1)
      x₁ x₂ τ₁ τ₂ - ((β + 1) / β) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ := by
  simp [ssaltDPDCriterionSingle, hβ]

/-- At $\beta = 0$, `ssaltDPDCriterionSingle` vanishes for nonpositive times $t \le 0$. -/
@[simp] theorem ssaltDPDCriterionSingle_zero_of_nonpos {x₁ x₂ τ₁ τ₂ t : ℝ} (ht : t ≤ 0) (θ :
    EuclideanSpace ℝ (Fin 2)) : ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ t θ = 0 := by
  simp [ssaltDPDCriterionSingle, nlMass, nlA, nlB, nlC1, nlC2, ht]

/-- Measurability of `t ↦ ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ` for all
$\beta \in \mathbb{R}$. -/
theorem measurable_ssaltDPDCriterionSingle (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun t ↦ ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ) := by
  by_cases hβ : β = 0
  · subst hβ; simp_rw [crit0]; obtain ⟨ha, hb, hc1, hc2⟩ := m_nl τ₁ τ₂
    exact (((ha.mul_const _).add (hb.mul_const _)).add (hc1.mul_const _)).add (hc2.mul_const _)
  · simp_rw [ssaltDPDCriterionSingle_of_ne_zero hβ]
    exact measurable_const.sub (measurable_const.mul (measurable_ssaltWeightRpow ..))

/-- Sample-averaged Equation (19)-consistent empirical DPD/MLE criterion over $N$ observations. -/
noncomputable def ssaltDPDCriterionAvg (β x₁ x₂ τ₁ τ₂ : ℝ) (N : ℕ) (t : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / (N : ℝ)) * ∑ k : Fin N, ssaltDPDCriterionSingle
  β x₁ x₂ τ₁ τ₂ (t k) θ

/-- Definitional expansion of `ssaltDPDCriterionAvg`. -/
theorem ssaltDPDCriterionAvg_def (β x₁ x₂ τ₁ τ₂ : ℝ) (N : ℕ) (t : Fin N → ℝ) (θ : EuclideanSpace
    ℝ (Fin 2)) : ssaltDPDCriterionAvg β x₁ x₂ τ₁ τ₂ N t θ = (1 / (N : ℝ)) * ∑ k : Fin N,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (t k) θ := by unfold ssaltDPDCriterionAvg; rfl

private lemma cast_sub2 {N n₁ n₂ : ℕ} (hn : n₁ + n₂ ≤ N) : ((N - n₁ - n₂ : ℕ) : ℝ) = (N : ℝ) -
    (n₁ : ℝ) - (n₂ : ℝ) := by
  rw [Nat.cast_sub (Nat.le_sub_of_add_le' hn), Nat.cast_sub (le_trans (Nat.le_add_right _ _) hn)]

private lemma sum_part_crit {β x₁ x₂ τ₁ τ₂ : ℝ} {N n₁ n₂ : ℕ} {t : Fin N → ℝ} {t₁ : Fin n₁ → ℝ}
    {t₂ : Fin n₂ → ℝ} (θ : E2) (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ ≤ τ₂) (e : Fin N ≃ Fin n₁ ⊕ Fin n₂ ⊕
      Fin (N - n₁ - n₂)) (he₁ : ∀ i, t (e.symm (Sum.inl i)) = t₁ i) (he₂ : ∀ j, t (e.symm
      (Sum.inr (Sum.inl j))) = t₂ j) (he₃ : ∀ k, τ₂ ≤ t (e.symm (Sum.inr (Sum.inr k)))) :
    (∑ k : Fin N, crit β x₁ x₂ τ₁ τ₂ (t k) θ) = (∑ i : Fin n₁, crit β x₁ x₂ τ₁ τ₂ (t₁ i) θ) +
      (∑ j : Fin n₂, crit β x₁ x₂ τ₁ τ₂ (t₂ j) θ) + ((N - n₁ - n₂ : ℕ) : ℝ) * crit β x₁ x₂ τ₁
      τ₂ τ₂ θ := by
  have hc s (hs : τ₂ ≤ s) : crit β x₁ x₂ τ₁ τ₂ s θ = crit β x₁ x₂ τ₁ τ₂ τ₂ θ := by
    have h2 := lt_of_lt_of_le hτ₁ hτ₂; have hs0 := lt_of_lt_of_le h2 hs; by_cases hβ : β = 0
    · subst hβ; simp only [crit, crit0, nlm_tau2 hs0 (le_trans hτ₂ hs) hs, nlm_tau2 h2 hτ₂ le_rfl]
    · simp only [crit, ssaltDPDCriterionSingle_of_ne_zero hβ, ssaltWeightRpow_of_ge_tau2 hs0
        (le_trans hτ₂ hs) hs, ssaltWeightRpow_of_ge_tau2 h2 hτ₂ le_rfl]
  rw [Fintype.sum_equiv e _ (fun s ↦ crit β x₁ x₂ τ₁ τ₂ (t (e.symm s)) θ) fun _ ↦ by simp]
  simp only [Fintype.sum_sum_type, he₁, he₂, fun k ↦ hc _ (he₃ k), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_assoc]

/-- At $\beta = 0$, the partitioned sum of `ssaltDPDCriterionSingle` equals the factorial
normalization constant minus `ssaltLogLikelihood`. -/
theorem sum_ssaltDPDCriterionSingle_zero_eq {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {N n₁ n₂ : ℕ}
    {t₁ : Fin n₁ → ℝ} {t₂ : Fin n₂ → ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ ≤ τ₂) (hn : n₁ + n₂ ≤ N)
    (ht₁ : ∀ i, 0 < t₁ i ∧ t₁ i < τ₁) (ht₂ : ∀ j, τ₁ ≤ t₂ j ∧ t₂ j < τ₂) : (∑ i : Fin n₁,
      ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (t₁ i) !₂[a₀, a₁]) + (∑ j : Fin n₂,
        ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ (t₂ j) !₂[a₀, a₁]) + ((N - n₁ - n₂ : ℕ) : ℝ) *
        ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ τ₂ !₂[a₀, a₁] = log (Nat.factorial N : ℝ) - log
      (Nat.factorial (N - n₁ - n₂) : ℝ) - ssaltLogLikelihood a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  simp only [crit0, nlm_tau2 (lt_of_lt_of_le hτ₁ hτ₂) hτ₂ le_rfl]
  rw [Finset.sum_congr rfl fun i _ ↦ nlm_Ioo (ht₁ i).1 (ht₁ i).2 _, Finset.sum_congr rfl fun j _ ↦
    nlm_Ico (lt_of_lt_of_le hτ₁ (ht₂ j).1) (ht₂ j).1 (ht₂ j).2 _]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, log_pdf_eq (ssaltScale_pos _ _ _),
    ssaltSurvivalMass_eq_exp, log_exp, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
    cast_sub2 hn, ssaltLogLikelihood_def]; ring

/-- At $\beta = 0$, `ssaltDPDCriterionAvg` over a partitioned sample equals the normalized
factorial constant minus the Type-I censored log-likelihood `ssaltLogLikelihood`. -/
theorem ssaltDPDCriterionAvg_zero_eq {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {N n₁ n₂ : ℕ} {t : Fin N → ℝ}
    {t₁ : Fin n₁ → ℝ} {t₂ : Fin n₂ → ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ ≤ τ₂) (hn : n₁ + n₂ ≤ N)
    (e : Fin N ≃ Fin n₁ ⊕ Fin n₂ ⊕ Fin (N - n₁ - n₂)) (he₁ : ∀ i, t (e.symm (Sum.inl i)) = t₁ i)
    (he₂ : ∀ j, t (e.symm (Sum.inr (Sum.inl j))) = t₂ j)
    (he₃ : ∀ k, τ₂ ≤ t (e.symm (Sum.inr (Sum.inr k)))) (ht₁ : ∀ i, 0 < t₁ i ∧ t₁ i < τ₁)
    (ht₂ : ∀ j, τ₁ ≤ t₂ j ∧ t₂ j < τ₂) : ssaltDPDCriterionAvg 0 x₁ x₂ τ₁ τ₂ N t !₂[a₀, a₁] =
      (1 / (N : ℝ)) * (log (Nat.factorial N : ℝ) - log (Nat.factorial (N - n₁ - n₂) : ℝ) -
        ssaltLogLikelihood a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂) := by
  rw [ssaltDPDCriterionAvg_def, sum_part_crit !₂[a₀, a₁] hτ₁ hτ₂ e he₁ he₂ he₃,
    sum_ssaltDPDCriterionSingle_zero_eq hτ₁ hτ₂ hn ht₁ ht₂]

private lemma pdf_rpow {lam : ℝ} (hlam : 0 < lam) (u β : ℝ) :
    expBranchPdf lam u ^ β = (1 / lam ^ β) * exp (-(u / lam) * β) := by
  rw [expBranchPdf_def, mul_rpow (by positivity) (exp_pos _).le, one_div, inv_rpow hlam.le,
    ← one_div, ← exp_mul, neg_div]

/-- For $\beta \ne 0$, the partitioned sample average of `ssaltDPDCriterionSingle` equals
`ssaltH1 + ssaltH2` (Proposition 1 with the corrected `-` cross-term sign). -/
theorem sum_ssaltDPDCriterionSingle_eq_ssaltH1_add_ssaltH2 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {N n₁ n₂ :
    ℕ} {t₁ : Fin n₁ → ℝ} {t₂ : Fin n₂ → ℝ} (hβ : β ≠ 0) (hN : 0 < N) (hτ₁ : 0 < τ₁) (hτ₂ :
    τ₁ ≤ τ₂) (hn : n₁ + n₂ ≤ N) (ht₁ : ∀ i, 0 < t₁ i ∧ t₁ i < τ₁) (ht₂ : ∀ j, τ₁ ≤ t₂ j ∧
      t₂ j < τ₂) : (1 / (N : ℝ)) * ((∑ i : Fin n₁, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (t₁ i)
      !₂[a₀, a₁]) + (∑ j : Fin n₂, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ (t₂ j) !₂[a₀, a₁]) +
      ((N - n₁ - n₂ : ℕ) : ℝ) * ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ τ₂ !₂[a₀, a₁]) = ssaltH1 β
      a₀ a₁ x₁ x₂ τ₁ τ₂ + ssaltH2 β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  have h₁ i := (ssaltWeightRpow_of_mem_Ioo (β := β) (x₁ := x₁) (x₂ := x₂) (τ₂ := τ₂) (ht₁ i).1
    (ht₁ i).2 !₂[a₀, a₁]).trans (pdf_rpow (ssaltScale_pos ..) _ _)
  have h₂ j := (ssaltWeightRpow_of_mem_Ico (β := β) (x₁ := x₁) (x₂ := x₂) (τ₁ := τ₁)
    (lt_of_lt_of_le hτ₁ (ht₂ j).1) (ht₂ j).1 (ht₂ j).2 !₂[a₀, a₁]).trans (pdf_rpow
    (ssaltScale_pos ..) _ _)
  simp only [ssaltDPDCriterionSingle_of_ne_zero hβ, ssaltWeightRpow_of_ge_tau2 (lt_of_lt_of_le
      hτ₁ hτ₂) hτ₂ le_rfl, h₁, h₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    ssaltSurvivalMass_eq_exp, ← exp_mul, neg_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, cast_sub2 hn, ssaltH2_def]
  set s1 := ∑ i : Fin n₁, exp (-(t₁ i / ssaltScale a₀ a₁ x₁) * β)
  set s2 := ∑ j : Fin n₂, exp (-((t₂ j + ceShift (ssaltScale a₀ a₁ x₁)
    (ssaltScale a₀ a₁ x₂) τ₁) / ssaltScale a₀ a₁ x₂) * β)
  set s3 := exp (-((τ₂ + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁) /
    ssaltScale a₀ a₁ x₂) * β)
  field_simp [Nat.cast_ne_zero.mpr hN.ne', hβ]; ring

/-- For $\beta \ne 0$, `ssaltDPDCriterionAvg` over a partitioned sample equals
`ssaltH1 + ssaltH2`. -/
theorem ssaltDPDCriterionAvg_eq_ssaltH1_add_ssaltH2 {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {N n₁ n₂ : ℕ}
    {t : Fin N → ℝ} {t₁ : Fin n₁ → ℝ} {t₂ : Fin n₂ → ℝ} (hβ : β ≠ 0) (hN : 0 < N) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ ≤ τ₂) (hn : n₁ + n₂ ≤ N) (e : Fin N ≃ Fin n₁ ⊕ Fin n₂ ⊕ Fin (N - n₁ - n₂))
    (he₁ : ∀ i, t (e.symm (Sum.inl i)) = t₁ i) (he₂ : ∀ j, t (e.symm (Sum.inr (Sum.inl j))) = t₂
      j) (he₃ : ∀ k, τ₂ ≤ t (e.symm (Sum.inr (Sum.inr k)))) (ht₁ : ∀ i, 0 < t₁ i ∧ t₁ i < τ₁)
    (ht₂ : ∀ j, τ₁ ≤ t₂ j ∧ t₂ j < τ₂) : ssaltDPDCriterionAvg β x₁ x₂ τ₁ τ₂ N t !₂[a₀, a₁] =
      ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ + ssaltH2 β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  rw [ssaltDPDCriterionAvg_def, sum_part_crit !₂[a₀, a₁] hτ₁ hτ₂ e he₁ he₂ he₃,
    sum_ssaltDPDCriterionSingle_eq_ssaltH1_add_ssaltH2 hβ hN hτ₁ hτ₂ hn ht₁ ht₂]

/-- Literal `+`-signed single-observation DPD loss corresponding to Eq. (20) / Prop. 1. -/
noncomputable def ssaltDPDLossSingle_plus (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ℝ := ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂ + ((β + 1) / β) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ

/-- Definitional expansion of `ssaltDPDLossSingle_plus`. -/
theorem ssaltDPDLossSingle_plus_def (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    ssaltDPDLossSingle_plus β x₁ x₂ τ₁ τ₂ t θ = ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂ +
      ((β + 1) / β) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ := by unfold ssaltDPDLossSingle_plus; rfl

/-- Measurability of `t ↦ ssaltDPDLossSingle_plus β x₁ x₂ τ₁ τ₂ t θ`. -/
theorem measurable_ssaltDPDLossSingle_plus (β x₁ x₂ τ₁ τ₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun t ↦ ssaltDPDLossSingle_plus β x₁ x₂ τ₁ τ₂ t θ) :=
  measurable_const.add (measurable_const.mul (measurable_ssaltWeightRpow ..))

/-- Sample average of the literal `+`-signed loss `ssaltDPDLossSingle_plus`. -/
noncomputable def ssaltDPDLossAvg_plus (β x₁ x₂ τ₁ τ₂ : ℝ) (N : ℕ) (t : Fin N → ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / (N : ℝ)) * ∑ k : Fin N, ssaltDPDLossSingle_plus β
  x₁ x₂ τ₁ τ₂ (t k) θ

/-- For $\beta > 0$, `ssaltDPDCriterionAvg` agrees identically with the corrected empirical DPD
loss `ssaltDPDLossIntegral`. -/
theorem ssaltDPDCriterionAvg_eq_ssaltDPDLossIntegral {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} {N n₁ n₂ : ℕ}
    {t : Fin N → ℝ} {t₁ : Fin n₁ → ℝ} {t₂ : Fin n₂ → ℝ} (hβ : 0 < β) (hN : 0 < N) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ ≤ τ₂) (hn : n₁ + n₂ ≤ N) (e : Fin N ≃ Fin n₁ ⊕ Fin n₂ ⊕ Fin (N - n₁ - n₂))
    (he₁ : ∀ i, t (e.symm (Sum.inl i)) = t₁ i) (he₂ : ∀ j, t (e.symm (Sum.inr (Sum.inl j))) = t₂
      j) (he₃ : ∀ k, τ₂ ≤ t (e.symm (Sum.inr (Sum.inr k)))) (ht₁ : ∀ i, 0 < t₁ i ∧ t₁ i < τ₁)
    (ht₂ : ∀ j, τ₁ ≤ t₂ j ∧ t₂ j < τ₂) : ssaltDPDCriterionAvg β x₁ x₂ τ₁ τ₂ N t !₂[a₀, a₁] =
      ssaltDPDLossIntegral β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  rw [ssaltDPDCriterionAvg_eq_ssaltH1_add_ssaltH2 hβ.ne' hN hτ₁ hτ₂ hn e he₁ he₂ he₃ ht₁ ht₂,
    ssaltDPDLossIntegral_eq_ssaltH1_add_ssaltH2 β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ hβ hN]

/-- Exact difference $2 h_2^{\mathrm{paper}}$ between the printed `+`-signed loss
`ssaltDPDLossIntegralPaper` and `ssaltDPDCriterionAvg`. -/
theorem ssaltDPDLossIntegralPaper_sub_ssaltDPDCriterionAvg {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    {N n₁ n₂ : ℕ} {t : Fin N → ℝ} {t₁ : Fin n₁ → ℝ} {t₂ : Fin n₂ → ℝ} (hβ : 0 < β) (hN : 0 < N)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ ≤ τ₂) (hn : n₁ + n₂ ≤ N)
    (e : Fin N ≃ Fin n₁ ⊕ Fin n₂ ⊕ Fin (N - n₁ - n₂))
    (he₁ : ∀ i, t (e.symm (Sum.inl i)) = t₁ i) (he₂ : ∀ j, t (e.symm (Sum.inr (Sum.inl j))) = t₂
      j) (he₃ : ∀ k, τ₂ ≤ t (e.symm (Sum.inr (Sum.inr k)))) (ht₁ : ∀ i, 0 < t₁ i ∧ t₁ i < τ₁)
    (ht₂ : ∀ j, τ₁ ≤ t₂ j ∧ t₂ j < τ₂) : ssaltDPDLossIntegralPaper β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂
      t₁ t₂ - ssaltDPDCriterionAvg β x₁ x₂ τ₁ τ₂ N t !₂[a₀, a₁] = 2 * ssaltH2Paper β a₀ a₁ x₁
      x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ := by
  rw [ssaltDPDCriterionAvg_eq_ssaltDPDLossIntegral hβ hN hτ₁ hτ₂ hn e he₁ he₂ he₃ ht₁ ht₂,
    ssaltDPDLossIntegralPaper_sub_ssaltDPDLossIntegral β a₀ a₁ x₁ x₂ τ₁ τ₂ N n₁ n₂ t₁ t₂ hβ hN]

/-! ### 3. Uniform Regularity and Parametric Bounds on Compact Balls -/

private lemma contDiff_ssaltH1 (β x₁ x₂ τ₁ τ₂ : ℝ) :
    ContDiff ℝ 1 (fun θ : E2 ↦ ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂) := by
  let L1 := sLin x₁; let L2 := sLin x₂
  rw [show (fun θ : E2 ↦ ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂) = fun θ ↦ (1 / (β + 1)) *
      exp (-β * L1 θ) - (1 / (β + 1)) * (exp (-β * L1 θ) - exp (-β * L2 θ)) * exp (-(τ₁ *
      exp (-L1 θ)) * (β + 1)) + exp (-(τ₂ * exp (-L2 θ) + τ₁ * exp (-L1 θ) - τ₁ * exp (-L2 θ)) *
      (β + 1)) * (1 - (1 / (β + 1)) * exp (-β * L2 θ)) by
    ext θ; rw [ssaltH1_def,
      tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
      ssaltScale_def, ssaltScale_def, ← sLin_apply, ← sLin_apply]
    simp only [div_eq_mul_inv, mul_inv, ← exp_neg, show ∀ u, (exp u ^ β)⁻¹ = exp (-β * u) from
      fun u ↦ by rw [rpow_def_of_pos (exp_pos _), log_exp, ← exp_neg]; congr 1; ring]; ring]
  have := L1.contDiff (n := 1); have := L2.contDiff (n := 1); fun_prop

private noncomputable def nlMass' (x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) : D2 := (nlA τ₁ t - nlC1 τ₁ t *
  exp (-sLin x₁ θ)) • sLin x₁ + (nlB τ₁ τ₂ t - nlC2 τ₁ τ₂ t * exp (-sLin x₂ θ)) • sLin x₂

private noncomputable def wrp' (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) : D2 :=
  (-β * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ) • nlMass' x₁ x₂ τ₁ τ₂ t θ

private noncomputable def crit' (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) : D2 := if β = 0 then nlMass' x₁ x₂
  τ₁ τ₂ t θ else fderiv ℝ (fun φ : E2 ↦ ssaltH1 β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂) θ -
    ((β + 1) / β) • wrp' β x₁ x₂ τ₁ τ₂ t θ

private lemma fda_nl (x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) :
    HasFDerivAt (nlMass x₁ x₂ τ₁ τ₂ t) (nlMass' x₁ x₂ τ₁ τ₂ t θ) θ := by
  have he₁ := (hasDerivAt_exp (-sLin x₁ θ)).comp_hasFDerivAt θ (sLin x₁).hasFDerivAt.neg
  have he₂ := (hasDerivAt_exp (-sLin x₂ θ)).comp_hasFDerivAt θ (sLin x₂).hasFDerivAt.neg
  exact (((((sLin x₁).hasFDerivAt.const_mul _).add ((sLin x₂).hasFDerivAt.const_mul _)).add
    (he₁.const_mul _)).add (he₂.const_mul _)).congr_fderiv (by rw [nlMass']; ext v; simp; ring)

private lemma wrp_eq_exp (β x₁ x₂ τ₁ τ₂ t : ℝ) (ht : 0 < t) (θ : E2) :
    ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ = exp (-β * nlMass x₁ x₂ τ₁ τ₂ t θ) := by
  have hr {u : ℝ} (hu : 0 < u) : u ^ β = exp (-β * (-log u)) := by
    rw [rpow_def_of_pos hu, mul_comm, ← neg_mul_neg]
  by_cases h1 : t < τ₁
  · rw [ssaltWeightRpow_of_mem_Ioo ht h1, nlm_Ioo ht h1]; exact hr (pdf_pos ..)
  · by_cases h2 : t < τ₂
    · rw [ssaltWeightRpow_of_mem_Ico ht (not_lt.mp h1) h2, nlm_Ico ht (not_lt.mp h1) h2]
      exact hr (pdf_pos ..)
    · rw [ssaltWeightRpow_of_ge_tau2 ht (not_lt.mp h1) (not_lt.mp h2),
        nlm_tau2 ht (not_lt.mp h1) (not_lt.mp h2), hr (ssaltSurvivalMass_pos ..)]

private lemma fda_crit (β x₁ x₂ τ₁ τ₂ t : ℝ) (θ : E2) :
    HasFDerivAt (ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t) (crit' β x₁ x₂ τ₁ τ₂ t θ) θ := by
  by_cases hβ : β = 0
  · subst hβ; exact ((fda_nl x₁ x₂ τ₁ τ₂ t θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦
      crit0 ..)).congr_fderiv (by simp [crit'])
  · rw [show ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t = fun φ ↦ ssaltH1 β (φ 0) (φ 1) x₁ x₂ τ₁ τ₂ -
      ((β + 1) / β) * ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t φ from funext fun φ ↦
      ssaltDPDCriterionSingle_of_ne_zero hβ ..]; simp only [crit', hβ, ite_false]
    refine ((contDiff_ssaltH1 β x₁ x₂ τ₁ τ₂).differentiable_one θ).hasFDerivAt.sub
      (HasFDerivAt.const_mul ?_ ((β + 1) / β))
    by_cases ht0 : t ≤ 0
    · exact ((hasFDerivAt_const 0 θ).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦
        ssaltWeightRpow_of_nonpos ht0 φ)).congr_fderiv (by simp [wrp', ht0])
    · push Not at ht0; refine (((hasDerivAt_exp (-β * nlMass x₁ x₂ τ₁ τ₂ t θ)).comp_hasFDerivAt
        θ ((fda_nl x₁ x₂ τ₁ τ₂ t θ).const_mul (-β))).congr_of_eventuallyEq (Eventually.of_forall
        fun φ ↦ wrp_eq_exp β x₁ x₂ τ₁ τ₂ t ht0 φ)).congr_fderiv
        (by rw [wrp', wrp_eq_exp β x₁ x₂ τ₁ τ₂ t ht0 θ]; ext v; simp; ring)

private lemma nl_bd (x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : E2) (R : ℝ) : ∃ M₀ L₀ : ℝ, 0 ≤ M₀ ∧ 0 ≤ L₀ ∧
    ∀ (t : ℝ) (θ : E2), θ ∈ Metric.closedBall θ₀ R →
      ‖nlMass x₁ x₂ τ₁ τ₂ t θ‖ ≤ M₀ ∧ ‖nlMass' x₁ x₂ τ₁ τ₂ t θ‖ ≤ L₀ := by
  have hct : Continuous fun θ : E2 ↦ max (max |sLin x₁ θ| |sLin x₂ θ|) (max (exp (-sLin x₁ θ))
      (exp (-sLin x₂ θ))) := ((sLin x₁).continuous.abs.max (sLin x₂).continuous.abs).max
    ((Real.continuous_exp.comp (sLin x₁).continuous.neg).max
      (Real.continuous_exp.comp (sLin x₂).continuous.neg))
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall θ₀ R).exists_bound_of_continuousOn hct.continuousOn
  let C := max C₀ 0; let T := max |τ₁| |τ₂ - τ₁|; have hT : 0 ≤ T := by positivity
  refine ⟨2 * C + 2 * T * C, (1 + T * C) * ‖sLin x₁‖ + (1 + T * C) * ‖sLin x₂‖, by positivity,
    by positivity, fun t θ hθ ↦ ?_⟩
  have hM := max_le_iff.mp ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ (hC₀ θ hθ).trans
    (le_max_left C₀ 0)))
  obtain ⟨hS₁, hS₂⟩ := max_le_iff.mp hM.1; obtain ⟨hE₁, hE₂⟩ := max_le_iff.mp hM.2
  have ha : |nlA τ₁ t| ≤ 1 := by dsimp [nlA]; split_ifs <;> norm_num
  have hb : |nlB τ₁ τ₂ t| ≤ 1 := by dsimp [nlB]; split_ifs <;> norm_num
  have hc1 : |nlC1 τ₁ t| ≤ T := le_max_of_le_left <| by
    dsimp [nlC1]; split_ifs with h0 h1; exacts [by simp,
      abs_le.mpr ⟨by linarith [abs_nonneg τ₁], (le_abs_self _).trans' h1.le⟩, le_rfl]
  have hc2 : |nlC2 τ₁ τ₂ t| ≤ T := le_max_of_le_right <| by
    dsimp [nlC2]; split_ifs with h0 h1 h2; exacts [by simp, by simp, abs_le.mpr
      ⟨by linarith [abs_nonneg (τ₂ - τ₁)], (le_abs_self _).trans' (by linarith)⟩, le_rfl]
  have hm {a b M N : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ N) (hM : 0 ≤ M) : |a * b| ≤ M * N :=
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) hM)
  have hm1 := hm hc1 ((abs_of_pos (exp_pos _)).le.trans hE₁) hT
  have hm2 := hm hc2 ((abs_of_pos (exp_pos _)).le.trans hE₂) hT
  refine ⟨(Real.norm_eq_abs _).trans_le ?_, ?_⟩
  · rw [nlMass]; linarith [abs_add_le (nlA τ₁ t * sLin x₁ θ + nlB τ₁ τ₂ t * sLin x₂ θ + nlC1 τ₁ t
      * exp (-sLin x₁ θ)) (nlC2 τ₁ τ₂ t * exp (-sLin x₂ θ)), abs_add_le (nlA τ₁ t * sLin x₁ θ +
      nlB τ₁ τ₂ t * sLin x₂ θ) (nlC1 τ₁ t * exp (-sLin x₁ θ)), abs_add_le (nlA τ₁ t * sLin x₁ θ)
      (nlB τ₁ τ₂ t * sLin x₂ θ), hm ha hS₁ zero_le_one, hm hb hS₂ zero_le_one]
  · rw [nlMass']; refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha hm1))
      (norm_nonneg _)) (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hb hm2))
      (norm_nonneg _))

private lemma wrp_bd (β x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : E2) (R : ℝ) : ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
    ∀ (t : ℝ) (θ : E2), θ ∈ Metric.closedBall θ₀ R →
      ‖ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ‖ ≤ M ∧ ‖wrp' β x₁ x₂ τ₁ τ₂ t θ‖ ≤ L := by
  obtain ⟨M₀, L₀, _, _, hbd⟩ := nl_bd x₁ x₂ τ₁ τ₂ θ₀ R; let M := max 1 (exp (|β| * M₀))
  refine ⟨M, |β| * M * L₀, by positivity, by positivity, fun t θ hθ ↦ ?_⟩
  obtain ⟨hm, hl⟩ := hbd t θ hθ
  have hw : ‖ssaltWeightRpow β x₁ x₂ τ₁ τ₂ t θ‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ssaltWeightRpow_nonneg ..)]; by_cases ht0 : t ≤ 0
    · rw [ssaltWeightRpow_of_nonpos ht0]; exact le_trans zero_le_one (le_max_left _ _)
    · push Not at ht0; rw [wrp_eq_exp β x₁ x₂ τ₁ τ₂ t ht0 θ]; rw [Real.norm_eq_abs] at hm
      refine (exp_le_exp.mpr ((le_abs_self _).trans ?_)).trans (le_max_right _ _)
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  refine ⟨hw, ?_⟩; rw [wrp', norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le hw)
    (abs_nonneg _)) hl (norm_nonneg _) (by positivity)

private lemma crit_bd (β x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : E2) (R : ℝ) : ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
    ∀ (t : ℝ) (θ : E2), θ ∈ Metric.closedBall θ₀ R →
      ‖crit β x₁ x₂ τ₁ τ₂ t θ‖ ≤ M ∧ ‖crit' β x₁ x₂ τ₁ τ₂ t θ‖ ≤ L := by
  by_cases hβ : β = 0
  · subst hβ; obtain ⟨M₀, L₀, hM₀, hL₀, hbd⟩ := nl_bd x₁ x₂ τ₁ τ₂ θ₀ R
    exact ⟨M₀, L₀, hM₀, hL₀, fun t θ hθ ↦ by simpa [crit0, crit'] using hbd t θ hθ⟩
  · have hcd := contDiff_ssaltH1 β x₁ x₂ τ₁ τ₂; have hs := isCompact_closedBall θ₀ R
    obtain ⟨M₁, hM₁⟩ := hs.exists_bound_of_continuousOn hcd.continuous.continuousOn
    obtain ⟨L₁, hL₁⟩ := hs.exists_bound_of_continuousOn
      (hcd.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M₂, L₂, _, _, hbd⟩ := wrp_bd β x₁ x₂ τ₁ τ₂ θ₀ R
    refine ⟨max M₁ 0 + |(β + 1) / β| * M₂, max L₁ 0 + |(β + 1) / β| * L₂, by positivity,
      by positivity, fun t θ hθ ↦ ⟨?_, ?_⟩⟩
    · rw [crit, ssaltDPDCriterionSingle_of_ne_zero hβ]; refine (norm_sub_le _ _).trans <|
        add_le_add ((hM₁ θ hθ).trans (le_max_left _ _)) ?_
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _).symm.trans_le (hbd t θ hθ).1) (abs_nonneg _)
    · simp only [crit', hβ, ite_false]; exact (norm_sub_le _ _).trans (add_le_add ((hL₁ θ
        hθ).trans (le_max_left _ _)) (norm_smul ((β + 1) / β) (wrp' β x₁ x₂ τ₁ τ₂ t θ) ▸
        Real.norm_eq_abs _ ▸ mul_le_mul_of_nonneg_left (hbd t θ hθ).2 (abs_nonneg _)))

/-- Uniform norm bound on `ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ` over all
$t \in \mathbb{R}$ and $\theta$ in any closed ball. -/
theorem exists_bound_ssaltDPDCriterionSingle (β x₁ x₂ τ₁ τ₂ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2))
    (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)),
      θ ∈ Metric.closedBall θ₀ R → ‖ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ‖ ≤ M :=
  let ⟨M, _, hM, _, hbd⟩ := crit_bd β x₁ x₂ τ₁ τ₂ θ₀ R; ⟨M, hM, fun t θ hθ ↦ (hbd t θ hθ).1⟩

/-- Uniform Lipschitz bound in $\theta$ for `ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t` across
all $t \in \mathbb{R}$ on any closed ball. -/
theorem exists_lipschitz_ssaltDPDCriterionSingle (β x₁ x₂ τ₁ τ₂ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (t : ℝ)
      (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)), θ₁ ∈ Metric.closedBall θ₀ R →
      θ₂ ∈ Metric.closedBall θ₀ R → ‖ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ₁ -
        ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ₂‖ ≤ L * dist θ₁ θ₂ := by
  obtain ⟨_, L, _, hL, hbd⟩ := crit_bd β x₁ x₂ τ₁ τ₂ θ₀ R; refine ⟨L, hL, fun t θ₁ θ₂ h1 h2 ↦ ?_⟩
  rw [dist_eq_norm]; exact (convex_closedBall θ₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun θ _ ↦ (fda_crit β x₁ x₂ τ₁ τ₂ t θ).hasFDerivWithinAt) (fun θ hθ ↦ (hbd t θ hθ).2) h2 h1

/-- Continuity of `ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t` in $\theta$ for every
$t \in \mathbb{R}$ and $\beta \in \mathbb{R}$. -/
theorem continuous_ssaltDPDCriterionSingle (β x₁ x₂ τ₁ τ₂ t : ℝ) :
    Continuous (ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (fda_crit β x₁ x₂ τ₁ τ₂ t θ).continuousAt

/-! ### 4. Population Expectation Identities, Strict Identifiability, and Section 5 Witness -/

private noncomputable def klPt (u v : ℝ) : ℝ := v * log (v / u) - v + u

private lemma klPt_eq {u v : ℝ} (hv : 0 < v) : klPt u v = v * ((u / v - 1) - log (u / v)) := by
  rw [klPt, show log (v / u) = -log (u / v) by rw [← log_inv, inv_div]]; field_simp [hv.ne']; ring

private lemma klPt_nn {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ klPt u v :=
  (klPt_eq hv).symm ▸ mul_nonneg hv.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hu hv)))

private lemma int_dpd_split {β : ℝ} (hβ : 0 < β) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : ∀ t, 0 < f t) (hg0 : ∀ t, 0 < g t) (a b : ℝ) :
    (∫ t in a..b, dpdPointwise β (f t) (g t)) = (∫ t in a..b, f t ^ (β + 1)) - ((β + 1) / β) *
      (∫ t in a..b, g t * f t ^ β) + (1 / β) * (∫ t in a..b, g t ^ (β + 1)) := by
  have ip (h : ℝ → ℝ) (hh : Continuous h) (h0 : ∀ t, 0 < h t) (p : ℝ) : IntervalIntegrable
      (fun t ↦ h t ^ p) volume a b :=
    (hh.rpow_const fun t ↦ Or.inl (h0 t).ne').intervalIntegrable a b
  have hgf : IntervalIntegrable (fun t ↦ g t * f t ^ β) volume a b :=
    (hg.mul (hf.rpow_const fun t ↦ Or.inl (hf0 t).ne')).intervalIntegrable a b
  rw [show (fun t ↦ dpdPointwise β (f t) (g t)) = fun t ↦ f t ^ (β + 1) - ((β + 1) / β) *
      (g t * f t ^ β) + (1 / β) * g t ^ (β + 1) from funext fun t ↦ by
    rw [dpdPointwise_of_pos hβ]; field_simp [hβ.ne'], intervalIntegral.integral_add
    ((ip f hf hf0 _).sub (hgf.const_mul _)) ((ip g hg hg0 _).const_mul _),
    intervalIntegral.integral_sub (ip f hf hf0 _) (hgf.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma crit_int {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (θ : E2) :
    Integrable (fun t ↦ crit β x₁ x₂ τ₁ τ₂ t θ) (μM a₀ a₁ x₁ x₂ τ₁ τ₂) :=
  let ⟨_, _, hM⟩ := exists_bound_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ 0
  integrable_ssaltMixedMeasure_of_bounded_on_Ioc (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ₂
    (measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ).aestronglyMeasurable
    fun _ _ ↦ hM _ θ (Metric.mem_closedBall_self le_rfl)

private lemma int_pw {lam₁ lam₂ τ₁ τ₂ : ℝ} (hl₁ : 0 < lam₁) (hl₂ : 0 < lam₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : τ₁ < τ₂) {φ f₁ f₂ : ℝ → ℝ} {c : ℝ} (hi : Integrable φ (ssaltMixedMeasure lam₁ lam₂ τ₁
      τ₂)) (h1 : ∀ t, 0 < t → t < τ₁ → φ t = f₁ t) (h2 : ∀ t, τ₁ ≤ t → t < τ₂ → φ t = f₂ t)
    (h3 : φ τ₂ = c) : (∫ t, φ t ∂ssaltMixedMeasure lam₁ lam₂ τ₁ τ₂) = (∫ t in (0 : ℝ)..τ₁,
      pdf lam₁ t * f₁ t) + (∫ t in τ₁..τ₂, pdf lam₂ (t + ceShift lam₁ lam₂ τ₁) * f₂ t) +
      sm lam₁ lam₂ τ₁ τ₂ * c := by
  have ic {a b} (hab : a ≤ b) (w f : ℝ → ℝ) (h : ∀ t, a < t → t < b → φ t = f t) : (∫ t in a..b,
      w t * φ t) = ∫ t in a..b, w t * f t := intervalIntegral.integral_congr_ae (by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b by rw [ae_iff]; simp] with t ht hm
    rw [uIoc_of_le hab] at hm; rw [h t hm.1 (lt_of_le_of_ne hm.2 ht)])
  rw [integral_ssaltMixedMeasure hl₁ hl₂ hτ₁ hτ₂ hi]; simp only [smul_eq_mul, h3]
  rw [ic hτ₁.le _ f₁ h1, ic hτ₂.le _ f₂ fun t ha hb ↦ h2 t ha.le hb]

/-- For $\beta > 0$, the population expectation of `ssaltDPDCriterionSingle` under
`ssaltMixedMeasure` equals `ssaltMixedDPD` minus the parameter-free constant
$\frac{1}{\beta} h_1(a_0, a_1)$. -/
theorem integral_ssaltDPDCriterionSingle_eq_mixedDPD_sub {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : 0 < β)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (θ : EuclideanSpace ℝ (Fin 2)) : (∫ t, ssaltDPDCriterionSingle
      β x₁ x₂ τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) =
      ssaltMixedDPD β (expBranchPdf (ssaltScale a₀ a₁ x₁)) (fun t ↦ expBranchPdf (ssaltScale a₀
        a₁ x₂) (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁)) (ssaltSurvivalMass
        (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) (ssaltScale (θ 0) (θ 1) x₁)
        (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ - (1 / β) * ssaltH1 β a₀ a₁ x₁ x₂ τ₁ τ₂ := by
  have hl₁₀ := ssaltScale_pos a₀ a₁ x₁; have hl₂₀ := ssaltScale_pos a₀ a₁ x₂
  have := isProbabilityMeasure_ssaltMixedMeasure hl₁₀ hl₂₀ hτ₁ hτ₂
  obtain ⟨_, _, _, _, hM⟩ := wrp_bd β x₁ x₂ τ₁ τ₂ θ 0
  have hw := integrable_ssaltMixedMeasure_of_bounded_on_Ioc hl₁₀ hl₂₀ hτ₁ hτ₂
    (measurable_ssaltWeightRpow ..).aestronglyMeasurable fun _ _ ↦
    (hM _ θ (Metric.mem_closedBall_self le_rfl)).1
  simp_rw [ssaltDPDCriterionSingle_of_ne_zero hβ.ne']
  rw [integral_sub (integrable_const _) (hw.const_mul _), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul, int_pw hl₁₀ hl₂₀ hτ₁ hτ₂ hw
      (fun _ ht0 ht1 ↦ ssaltWeightRpow_of_mem_Ioo ht0 ht1 θ) (fun _ ht1 ht2 ↦
      ssaltWeightRpow_of_mem_Ico (lt_of_lt_of_le hτ₁ ht1) ht1 ht2 θ) (ssaltWeightRpow_of_ge_tau2
      (lt_trans hτ₁ hτ₂) hτ₂.le le_rfl θ), ← ssaltH1_eq_integral_add β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂
      (by linarith), ← ssaltH1_eq_integral_add β a₀ a₁ x₁ x₂ τ₁ τ₂ (by linarith),
    ssaltMixedDPD_def,
    int_dpd_split hβ (cont_pdf _) (cont_pdf _) (expBranchPdf_pos (ssaltScale_pos ..))
      (expBranchPdf_pos hl₁₀),
    int_dpd_split hβ (cont_spdf _ _ τ₁) (cont_spdf _ _ τ₁)
      (fun _ ↦ expBranchPdf_pos (ssaltScale_pos ..) _) (fun _ ↦ expBranchPdf_pos hl₂₀ _),
    dpdPointwise_of_pos hβ]; field_simp [hβ.ne']; ring

private lemma int_crit0 {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (θ : E2) :
    (∫ t, crit 0 x₁ x₂ τ₁ τ₂ t θ ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂) = -(∫ t in (0 : ℝ)..τ₁, pdf (sc a₀ a₁ x₁)
      t * log (pdf (sc (θ 0) (θ 1) x₁) t)) - (∫ t in τ₁..τ₂, pdf (sc a₀ a₁ x₂) (t + ceShift
      (sc a₀ a₁ x₁) (sc a₀ a₁ x₂) τ₁) * log (pdf (sc (θ 0) (θ 1) x₂) (t + ceShift (sc (θ 0)
      (θ 1) x₁) (sc (θ 0) (θ 1) x₂) τ₁))) - sm (sc a₀ a₁ x₁) (sc a₀ a₁ x₂) τ₁ τ₂ *
      log (sm (sc (θ 0) (θ 1) x₁) (sc (θ 0) (θ 1) x₂) τ₁ τ₂) := by
  rw [int_pw (ssaltScale_pos ..) (ssaltScale_pos ..) hτ₁ hτ₂ (crit_int hτ₁ hτ₂ θ) (fun t ht0 ht1 ↦
    (crit0 ..).trans (nlm_Ioo ht0 ht1 θ)) (fun t ht1 ht2 ↦ (crit0 ..).trans (nlm_Ico
    (lt_of_lt_of_le hτ₁ ht1) ht1 ht2 θ)) ((crit0 ..).trans (nlm_tau2 (lt_trans hτ₁ hτ₂) hτ₂.le
    le_rfl θ))]; simp only [mul_neg, intervalIntegral.integral_neg]; ring

/-- At $\beta = 0$, the centered population expectation of `ssaltDPDCriterionSingle` under
`ssaltMixedMeasure` equals the population mixed KL divergence `ssaltMixedKL`. -/
theorem integral_ssaltDPDCriterionSingle_zero_sub_self_eq_mixedKL {a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (θ : EuclideanSpace ℝ (Fin 2)) : (∫ t, ssaltDPDCriterionSingle
      0 x₁ x₂ τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) -
      (∫ t, ssaltDPDCriterionSingle 0 x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] ∂ssaltMixedMeasure (ssaltScale a₀
        a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) = ssaltMixedKL (expBranchPdf (ssaltScale a₀ a₁ x₁))
        (fun t ↦ expBranchPdf (ssaltScale a₀ a₁ x₂) (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale
          a₀ a₁ x₂) τ₁)) (ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂)
        (ssaltScale (θ 0) (θ 1) x₁) (ssaltScale (θ 0) (θ 1) x₂) τ₁ τ₂ := by
  let l₁₀ := sc a₀ a₁ x₁; let l₂₀ := sc a₀ a₁ x₂; let l₁ := sc (θ 0) (θ 1) x₁
  let l₂ := sc (θ 0) (θ 1) x₂
  have hl₁₀ : 0 < l₁₀ := ssaltScale_pos ..; have hl₂₀ : 0 < l₂₀ := ssaltScale_pos ..
  have hl₁ : 0 < l₁ := ssaltScale_pos ..; have hl₂ : 0 < l₂ := ssaltScale_pos ..
  have hi {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ t, 0 < g t) a b :=
    (hf.mul (hg.log fun t ↦ (hg0 t).ne')).intervalIntegrable a b (μ := volume)
  rw [ssaltMixedKL_eq_cross_add_const hl₁ hl₂ (fun _ _ ↦ expBranchPdf_pos hl₁₀ _)
    (fun _ _ ↦ expBranchPdf_pos hl₂₀ _) (ssaltSurvivalMass_pos ..)
    (hi (cont_pdf _) (cont_pdf _) (expBranchPdf_pos hl₁₀) 0 τ₁)
    (hi (cont_pdf _) (cont_pdf _) (expBranchPdf_pos hl₁) 0 τ₁)
    (hi (cont_spdf l₁₀ l₂₀ τ₁) (cont_spdf l₁₀ l₂₀ τ₁) (fun _ ↦ expBranchPdf_pos hl₂₀ _) τ₁ τ₂)
    (hi (cont_spdf l₁₀ l₂₀ τ₁) (cont_spdf l₁ l₂ τ₁) (fun _ ↦ expBranchPdf_pos hl₂ _) τ₁ τ₂),
    int_crit0 hτ₁ hτ₂ θ, int_crit0 hτ₁ hτ₂ !₂[a₀, a₁], ssaltMixedKLConst_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- For $\beta \ne 0$, the population expectations of `ssaltDPDLossSingle_plus` and
`ssaltDPDCriterionSingle` sum to `2 * ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂`. -/
theorem integral_ssaltDPDLossSingle_plus_add_criterion {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : β ≠ 0)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (θ : EuclideanSpace ℝ (Fin 2)) : (∫ t, ssaltDPDLossSingle_plus
      β x₁ x₂ τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) +
      (∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
        (ssaltScale a₀ a₁ x₂) τ₁ τ₂) = 2 * ssaltH1 β (θ 0) (θ 1) x₁ x₂ τ₁ τ₂ := by
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  rw [show (fun t ↦ ssaltDPDLossSingle_plus β x₁ x₂ τ₁ τ₂ t θ) = fun t ↦ 2 * ssaltH1 β (θ 0) (θ 1)
    x₁ x₂ τ₁ τ₂ - ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ from funext fun t ↦ by
      rw [ssaltDPDLossSingle_plus_def, ssaltDPDCriterionSingle_of_ne_zero hβ]; ring, integral_sub
    (integrable_const _) (crit_int hτ₁ hτ₂ θ), integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]; ring

private lemma int_kl_split {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t,
    0 < f t) (hg0 : ∀ t, 0 < g t) (a b : ℝ) : (∫ t in a..b, klPt (f t) (g t)) = (∫ t in a..b, g t *
      log (g t / f t)) - (∫ t in a..b, g t) + (∫ t in a..b, f t) := by
  have hkl : IntervalIntegrable (fun t ↦ g t * log (g t / f t)) volume a b := (hg.mul ((hg.div hf
    fun t ↦ (hf0 t).ne').log fun t ↦ div_ne_zero (hg0 t).ne' (hf0 t).ne')).intervalIntegrable a b
  have hgI := hg.intervalIntegrable a b (μ := volume); rw [← intervalIntegral.integral_sub hkl hgI,
    ← intervalIntegral.integral_add (hkl.sub hgI) (hf.intervalIntegrable a b)]; rfl

private lemma mkl_sum_kl {l₁ l₂ l₁₀ l₂₀ τ₁ τ₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₁₀ : 0 < l₁₀)
    (hl₂₀ : 0 < l₂₀) : ssaltMixedKL (pdf l₁₀) (fun t ↦ pdf l₂₀ (t + ceShift l₁₀ l₂₀ τ₁))
      (sm l₁₀ l₂₀ τ₁ τ₂) l₁ l₂ τ₁ τ₂ = (∫ t in (0 : ℝ)..τ₁, klPt (pdf l₁ t) (pdf l₁₀ t)) +
      (∫ t in τ₁..τ₂, klPt (pdf l₂ (t + ceShift l₁ l₂ τ₁)) (pdf l₂₀ (t + ceShift l₁₀ l₂₀ τ₁))) +
      klPt (sm l₁ l₂ τ₁ τ₂) (sm l₁₀ l₂₀ τ₁ τ₂) := by
  rw [int_kl_split (cont_pdf _) (cont_pdf _) (expBranchPdf_pos hl₁) (expBranchPdf_pos hl₁₀),
    int_kl_split (cont_spdf _ _ τ₁) (cont_spdf _ _ τ₁) (fun _ ↦ expBranchPdf_pos hl₂ _) (fun _ ↦
    expBranchPdf_pos hl₂₀ _), ssaltMixedKL_def, klPt]
  linear_combination (ssaltMixed_total_mass hl₁₀.ne' hl₂₀.ne' τ₁ τ₂) -
    ssaltMixed_total_mass hl₁.ne' hl₂.ne' τ₁ τ₂

private lemma eq_of_int_le0 {a b : ℝ} (hab : a < b) {D : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hDc : Continuous fun t ↦ D (f t) (g t)) (hDnn : ∀ t, 0 ≤ D (f t) (g t)) (hDeq : ∀ t,
      D (f t) (g t) = 0 → f t = g t) (hint : (∫ t in a..b, D (f t) (g t)) ≤ 0) : ∀ t ∈ Icc a b,
    f t = g t := fun t ht ↦ hDeq t <| by_contra fun hne ↦ (intervalIntegral.integral_pos hab
  hDc.continuousOn (fun s _ ↦ hDnn s) ⟨t, ht, lt_of_le_of_ne (hDnn t) (Ne.symm hne)⟩).ne'
  (le_antisymm hint (intervalIntegral.integral_nonneg hab.le fun s _ ↦ hDnn s))

private lemma sc_eq_of_div {l₁ l₂ l₁₀ l₂₀ τ₁ τ₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₁₀ : 0 < l₁₀)
    (hl₂₀ : 0 < l₂₀) (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) {D : ℝ → ℝ → ℝ} (hDc : ∀ f g : ℝ → ℝ,
      Continuous f → Continuous g → (∀ t, 0 < f t) → (∀ t, 0 < g t) → Continuous fun t ↦ D (f t)
      (g t)) (hDnn : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 ≤ D u v) (hDeq : ∀ {u v : ℝ}, 0 < u → 0 < v →
      D u v = 0 → u = v) (hle : (∫ t in (0 : ℝ)..τ₁, D (pdf l₁ t) (pdf l₁₀ t)) + (∫ t in τ₁..τ₂,
      D (pdf l₂ (t + ceShift l₁ l₂ τ₁)) (pdf l₂₀ (t + ceShift l₁₀ l₂₀ τ₁))) +
      D (sm l₁ l₂ τ₁ τ₂) (sm l₁₀ l₂₀ τ₁ τ₂) ≤ 0) : l₁ = l₁₀ ∧ l₂ = l₂₀ := by
  have p1 := expBranchPdf_pos hl₁; have p10 := expBranchPdf_pos hl₁₀
  have p2 t := expBranchPdf_pos hl₂ (t + ceShift l₁ l₂ τ₁)
  have p20 t := expBranchPdf_pos hl₂₀ (t + ceShift l₁₀ l₂₀ τ₁)
  have hb1 := intervalIntegral.integral_nonneg (μ := volume) hτ₁.le fun t _ ↦ hDnn (p1 t) (p10 t)
  have hb2 := intervalIntegral.integral_nonneg (μ := volume) hτ₂.le fun t _ ↦ hDnn (p2 t) (p20 t)
  have hb3 := hDnn (ssaltSurvivalMass_pos l₁ l₂ τ₁ τ₂) (ssaltSurvivalMass_pos l₁₀ l₂₀ τ₁ τ₂)
  have h1 := eq_of_int_le0 hτ₁ (hDc _ _ (cont_pdf l₁) (cont_pdf l₁₀) p1 p10)
    (fun t ↦ hDnn (p1 t) (p10 t)) (fun t ↦ hDeq (p1 t) (p10 t)) (by linarith)
  have h2 := eq_of_int_le0 hτ₂ (hDc _ _ (cont_spdf l₁ l₂ τ₁) (cont_spdf l₁₀ l₂₀ τ₁) p2 p20)
    (fun t ↦ hDnn (p2 t) (p20 t)) (fun t ↦ hDeq (p2 t) (p20 t)) (by linarith)
  have ht := congrArg₂ (fun u v ↦ log u - log v) (h2 τ₁ (left_mem_Icc.mpr hτ₂.le))
    (h2 τ₂ (right_mem_Icc.mpr hτ₂.le)); simp only [log_pdf_eq hl₂, log_pdf_eq hl₂₀] at ht
  exact ⟨by simpa [expBranchPdf_def] using h1 0 (left_mem_Icc.mpr hτ₁.le), inv_injective
    (mul_left_cancel₀ (sub_ne_zero.mpr hτ₂.ne') (by simp only [div_eq_mul_inv] at ht; linarith))⟩

private lemma sc_eq_of_crit {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : 0 ≤ β) (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂)
    {θ : E2} (hle : (∫ t, crit β x₁ x₂ τ₁ τ₂ t θ ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂) ≤
      (∫ t, crit β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂)) :
    θ 0 + θ 1 * x₁ = a₀ + a₁ * x₁ ∧ θ 0 + θ 1 * x₂ = a₀ + a₁ * x₂ := by
  have hl₁ := ssaltScale_pos (θ 0) (θ 1) x₁; have hl₂ := ssaltScale_pos (θ 0) (θ 1) x₂
  have hl₁₀ := ssaltScale_pos a₀ a₁ x₁; have hl₂₀ := ssaltScale_pos a₀ a₁ x₂
  suffices sc (θ 0) (θ 1) x₁ = sc a₀ a₁ x₁ ∧ sc (θ 0) (θ 1) x₂ = sc a₀ a₁ x₂ from
    ⟨by simpa [ssaltScale_def] using congrArg log this.1,
      by simpa [ssaltScale_def] using congrArg log this.2⟩
  have hsub := sub_nonpos.mpr hle; rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [integral_ssaltDPDCriterionSingle_zero_sub_self_eq_mixedKL hτ₁ hτ₂ θ, mkl_sum_kl hl₁ hl₂
      hl₁₀ hl₂₀] at hsub
    exact sc_eq_of_div hl₁ hl₂ hl₁₀ hl₂₀ hτ₁ hτ₂ (fun f g hf hg hf0 hg0 ↦ ((hg.mul ((hg.div hf
      fun t ↦ (hf0 t).ne').log fun t ↦ div_ne_zero (hg0 t).ne' (hf0 t).ne')).sub hg).add hf)
      klPt_nn (fun hu hv h ↦ by_contra fun hn ↦ by
        rw [klPt_eq hv] at h; exact (mul_pos hv (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hu
          hv) fun he ↦ hn ((div_eq_one_iff_eq hv.ne').mp he)))).ne' h) hsub
  · rw [integral_ssaltDPDCriterionSingle_eq_mixedDPD_sub hβ_pos hτ₁ hτ₂ θ,
      integral_ssaltDPDCriterionSingle_eq_mixedDPD_sub hβ_pos hτ₁ hτ₂ !₂[a₀, a₁]] at hsub
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ssaltMixedDPD_self hβ_pos.le hl₁₀ hl₂₀,
      ssaltMixedDPD_def] at hsub
    exact sc_eq_of_div hl₁ hl₂ hl₁₀ hl₂₀ hτ₁ hτ₂ (fun f g hf hg hf0 hg0 ↦ by
      simp_rw [dpdPointwise_of_pos hβ_pos]
      exact ((hf.rpow_const fun t ↦ Or.inl (hf0 t).ne').sub
        (((hf.rpow_const fun t ↦ Or.inl (hf0 t).ne').const_mul _).mul hg)).add
        ((hg.rpow_const fun t ↦ Or.inl (hg0 t).ne').const_mul _)) (fun hu hv ↦
      dpdPointwise_nonneg hβ_pos hu.le hv.le) (fun hu hv h ↦ (dpdPointwise_eq_zero_iff hβ_pos.le
      hu hv.le).mp h) (by linarith)

/-- For every $\beta \ge 0$, the true parameter vector `!₂[a₀, a₁]` globally minimizes the
population expectation of `ssaltDPDCriterionSingle` under `ssaltMixedMeasure`. -/
theorem isMinOn_integral_ssaltDPDCriterionSingle {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : 0 ≤ β)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) : IsMinOn (fun θ ↦ ∫ t, ssaltDPDCriterionSingle β x₁ x₂
      τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) univ
      !₂[a₀, a₁] := by
  intro θ _; change (∫ t, crit β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] ∂μM a₀ a₁ x₁ x₂ τ₁ τ₂) ≤ _; dsimp only
  rw [← sub_nonneg]; have hl₁ := ssaltScale_pos (θ 0) (θ 1) x₁
  have hl₂ := ssaltScale_pos (θ 0) (θ 1) x₂; have hl₁₀ := ssaltScale_pos a₀ a₁ x₁
  have hl₂₀ := ssaltScale_pos a₀ a₁ x₂; rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [integral_ssaltDPDCriterionSingle_zero_sub_self_eq_mixedKL hτ₁ hτ₂ θ, mkl_sum_kl hl₁ hl₂
      hl₁₀ hl₂₀]; exact add_nonneg (add_nonneg (intervalIntegral.integral_nonneg hτ₁.le fun t _ ↦
      klPt_nn (pdf_pos ..) (pdf_pos ..)) (intervalIntegral.integral_nonneg hτ₂.le fun t _ ↦
      klPt_nn (pdf_pos ..) (pdf_pos ..))) (klPt_nn (ssaltSurvivalMass_pos ..)
      (ssaltSurvivalMass_pos ..))
  · rw [integral_ssaltDPDCriterionSingle_eq_mixedDPD_sub hβ_pos hτ₁ hτ₂ θ,
      integral_ssaltDPDCriterionSingle_eq_mixedDPD_sub hβ_pos hτ₁ hτ₂ !₂[a₀, a₁]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ssaltMixedDPD_self hβ_pos.le hl₁₀ hl₂₀]
    linarith [ssaltMixedDPD_nonneg hβ_pos hl₁ hl₂ hτ₁.le hτ₂.le
      (g₁ := expBranchPdf (ssaltScale a₀ a₁ x₁))
      (g₂ := fun t ↦ expBranchPdf (ssaltScale a₀ a₁ x₂)
        (t + ceShift (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁))
      (pSurv := ssaltSurvivalMass (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂)
      (fun t _ ↦ (expBranchPdf_pos hl₁₀ t).le)
      (fun t _ ↦ (expBranchPdf_pos hl₂₀ _).le)
      (ssaltSurvivalMass_pos ..).le]

/-- Strict joint population identifiability: when $x_1 \ne x_2$, `!₂[a₀, a₁]` is the unique
global minimizer of the expected `ssaltDPDCriterionSingle` criterion for all $\beta \ge 0$. -/
theorem strictMin_integral_ssaltDPDCriterionSingle {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : 0 ≤ β)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (hx : x₁ ≠ x₂) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ≠ !₂[a₀, a₁]) : (∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁]
        ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) < (∫ t,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
        (ssaltScale a₀ a₁ x₂) τ₁ τ₂) := by
  by_contra hle; push Not at hle; obtain ⟨heq1, heq2⟩ := sc_eq_of_crit hβ hτ₁ hτ₂ hle
  have ha1 : θ 1 = a₁ := mul_right_cancel₀ (sub_ne_zero.mpr hx) (by linarith)
  exact hθ (by ext i; fin_cases i <;> [simpa [ha1] using heq1; exact ha1])

/-- Strict marginal population identifiability in $a_0$ (with $a_1$ fixed) for all
$\beta \ge 0$. -/
theorem strictMin_integral_ssaltDPDCriterionSingle_a0 {β a₀ a₁ x₁ x₂ τ₁ τ₂ b₀ : ℝ} (hβ : 0 ≤ β)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (hb₀ : b₀ ≠ a₀) : (∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t
      !₂[a₀, a₁] ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) < (∫ t,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t !₂[b₀, a₁] ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
        (ssaltScale a₀ a₁ x₂) τ₁ τ₂) := by
  by_contra hle; push Not at hle; obtain ⟨heq1, _⟩ := sc_eq_of_crit hβ hτ₁ hτ₂ hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq1; exact hb₀ (by linarith)

/-- Strict marginal population identifiability in $a_1$ (with $a_0$ fixed) for all
$\beta \ge 0$ whenever $x_1 \ne 0$ or $x_2 \ne 0$. -/
theorem strictMin_integral_ssaltDPDCriterionSingle_a1 {β a₀ a₁ x₁ x₂ τ₁ τ₂ b₁ : ℝ} (hβ : 0 ≤ β)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) (hb₁ : b₁ ≠ a₁) : (∫ t,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t !₂[a₀, a₁] ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
        (ssaltScale a₀ a₁ x₂) τ₁ τ₂) < (∫ t, ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t !₂[a₀, b₁]
      ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁) (ssaltScale a₀ a₁ x₂) τ₁ τ₂) := by
  by_contra hle; push Not at hle; obtain ⟨heq1, heq2⟩ := sc_eq_of_crit hβ hτ₁ hτ₂ hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq1 heq2
  rcases hx with hx₁ | hx₂ <;> exact hb₁ (mul_right_cancel₀ ‹_› (by linarith))

/-- For $\beta > 0$, the population expectation of `ssaltDPDCriterionSingle` has vanishing
Fréchet derivative at `!₂[a₀, a₁]`. -/
theorem hasFDerivAt_integral_ssaltDPDCriterionSingle_self {β a₀ a₁ x₁ x₂ τ₁ τ₂ : ℝ} (hβ : 0 < β)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ∫ t,
      ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ t θ ∂ssaltMixedMeasure (ssaltScale a₀ a₁ x₁)
        (ssaltScale a₀ a₁ x₂) τ₁ τ₂) (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) !₂[a₀, a₁] := by
  let θ₀ : E2 := !₂[a₀, a₁]; let μ₀ := μM a₀ a₁ x₁ x₂ τ₁ τ₂
  have := isProbabilityMeasure_ssaltMixedMeasure (ssaltScale_pos a₀ a₁ x₁)
    (ssaltScale_pos a₀ a₁ x₂) hτ₁ hτ₂
  obtain ⟨_, _, _, _, hbd⟩ := crit_bd β x₁ x₂ τ₁ τ₂ θ₀ 1; obtain ⟨ha, hb, hc1, hc2⟩ := m_nl τ₁ τ₂
  have hmF : Measurable (fun t ↦ crit' β x₁ x₂ τ₁ τ₂ t θ₀) := by
    simp only [crit', hβ.ne', ite_false]; exact measurable_const.sub ((((measurable_ssaltWeightRpow
      β x₁ x₂ τ₁ τ₂ θ₀).const_mul (-β)).smul (((ha.sub (hc1.mul_const _)).smul_const _).add
      ((hb.sub (hc2.mul_const _)).smul_const _))).const_smul ((β + 1) / β))
  have hm := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ₀) (s := Metric.ball θ₀ 1)
    (Metric.ball_mem_nhds θ₀ one_pos) (Eventually.of_forall fun θ ↦
      (measurable_ssaltDPDCriterionSingle β x₁ x₂ τ₁ τ₂ θ).aestronglyMeasurable) (crit_int hτ₁ hτ₂
    θ₀) hmF.aestronglyMeasurable (ae_of_all _ fun t θ hθ ↦ (hbd t θ
    (Metric.ball_subset_closedBall hθ)).2) (integrable_const _) (ae_of_all _ fun t θ _ ↦ fda_crit
    β x₁ x₂ τ₁ τ₂ t θ)
  exact ((isMinOn_integral_ssaltDPDCriterionSingle hβ.le hτ₁ hτ₂).isLocalMin
    univ_mem).hasFDerivAt_eq_zero hm ▸ hm

private lemma sec5_deriv_pos :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ ↦ ssaltH1 1 (7 / 2 + t) (-1 - t) 1 2 10 33) d 0 ∧ 0 < d := by
  let c1 := exp (-(5 * 2⁻¹)); let c2 := exp (-(3 * 2⁻¹)); let e20 := exp (-20 * c1)
  let e46 := exp (-46 * c2); let d := c2 * e20 * (1 / 2 - (46 * (1 - 1 / 2 * c2) + 1 / 2) * e46)
  have hv : HasDerivAt (fun t : ℝ ↦ exp (t - 3 * 2⁻¹)) c2 0 := by
    simpa [c2] using ((hasDerivAt_id (0 : ℝ)).sub_const (3 * 2⁻¹ : ℝ)).exp
  have hc2 : 1 / 6 < c2 := lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le <| by
    rw [show c2 ^ 2 = (exp (1 + 1 + 1))⁻¹ by
      dsimp [c2]; rw [← exp_neg, ← exp_nat_mul]; congr 1; ring,
      exp_add, exp_add, show (1 / 6 : ℝ) ^ 2 = (36 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr (by nlinarith [exp_pos 1, exp_one_lt_d9])
  have he7 : e46 < 1 / 128 := (exp_lt_exp.mpr (by linarith : -46 * c2 < -7)).trans <| by
    rw [exp_neg, show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact inv_lt_of_inv_lt₀ (by norm_num) ((by norm_num : (1 / 128 : ℝ)⁻¹ = 2 ^ 7) ▸
      pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num) (by norm_num))
  refine ⟨d, ?_, mul_pos (mul_pos (exp_pos _) (exp_pos _)) (by nlinarith [exp_pos (-46 * c2)])⟩
  rw [show (fun t : ℝ ↦ ssaltH1 1 (7 / 2 + t) (-1 - t) 1 2 10 33) = fun t ↦ (1 / 2 : ℝ) * c1 -
      (1 / 2 : ℝ) * (c1 - exp (t - 3 * 2⁻¹)) * e20 + exp (-46 * exp (t - 3 * 2⁻¹) + -20 * c1) *
      (1 - (1 / 2 : ℝ) * exp (t - 3 * 2⁻¹)) by
    ext t; rw [ssaltH1_def,
      tau2_add_ceShift_div_eq (ssaltScale_ne_zero _ _ _) (ssaltScale_ne_zero _ _ _),
      ssaltScale_def, ssaltScale_def, show 7 / 2 + t + (-1 - t) * 1 = 5 * 2⁻¹ by ring,
      show 7 / 2 + t + (-1 - t) * 2 = 3 * 2⁻¹ - t by ring]
    simp only [div_eq_mul_inv, rpow_one, mul_inv, ← exp_neg, neg_sub]
    rw [show -(10 * c1) * (1 + 1) = -20 * c1 by ring, show (10 * exp (t - 3 * 2⁻¹) - (33 * exp
      (t - 3 * 2⁻¹) + 10 * c1)) * (1 + 1) = -46 * exp (t - 3 * 2⁻¹) + -20 * c1 by ring]
    dsimp [e20]; ring]
  exact ((((hasDerivAt_const _ ((1 / 2 : ℝ) * c1)).sub ((((hasDerivAt_const _ c1).sub hv).const_mul
    (1 / 2)).mul_const e20)).add ((((hv.const_mul (-46 : ℝ)).add_const (-20 * c1)).exp).mul
    ((hasDerivAt_const _ 1).sub (hv.const_mul (1 / 2)))))).congr_deriv (by
    simp only [Pi.sub_apply, zero_sub, exp_add]; dsimp only [c2, e20, e46, d]; ring)

/-- On the Section 5 design ($\beta = 1, a_0 = 7/2, a_1 = -1, x_1 = 1, x_2 = 2, \tau_1 = 10,
\tau_2 = 33$), the population expectation of `ssaltDPDLossSingle_plus` has nonzero Fréchet
derivative at `!₂[7 / 2, -1]`. -/
theorem fderiv_integral_ssaltDPDLossSingle_plus_section5_ne_zero :
    ∃ D : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ t, ssaltDPDLossSingle_plus 1 1 2 10 33 t θ ∂ssaltMixedMeasure (ssaltScale (7 / 2) (-1) 1)
          (ssaltScale (7 / 2) (-1) 2) 10 33) D !₂[7 / 2, -1] ∧ D ≠ 0 := by
  let θ₀ : E2 := !₂[7 / 2, -1]
  let D1 := fderiv ℝ (fun θ : E2 ↦ ssaltH1 1 (θ 0) (θ 1) 1 2 10 33) θ₀
  have hD1 := ((contDiff_ssaltH1 1 1 2 10 33).differentiable_one θ₀).hasFDerivAt
  have hcrit := hasFDerivAt_integral_ssaltDPDCriterionSingle_self (β := 1) (a₀ := 7 / 2)
    (a₁ := -1) (x₁ := 1) (x₂ := 2) (τ₁ := 10) (τ₂ := 33) one_pos (by norm_num) (by norm_num)
  refine ⟨(2 : ℝ) • D1, (((hD1.const_mul (2 : ℝ)).sub hcrit).congr_of_eventuallyEq
    (Eventually.of_forall fun θ ↦ eq_sub_of_add_eq (integral_ssaltDPDLossSingle_plus_add_criterion
      (β := 1) (a₀ := 7 / 2) (a₁ := -1) (x₁ := 1) (x₂ := 2) one_ne_zero (by norm_num)
      (by norm_num) θ))).congr_fderiv (by simp [D1]), fun hzero ↦ ?_⟩
  obtain ⟨d, hd, _⟩ := sec5_deriv_pos
  have hline : HasDerivAt (fun t : ℝ ↦ t • (!₂[1, -1] : E2) + θ₀) (!₂[1, -1] : E2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[1, -1] : E2)).add_const θ₀
  have hD1' : HasFDerivAt (fun θ : E2 ↦ ssaltH1 1 (θ 0) (θ 1) 1 2 10 33) D1
      ((0 : ℝ) • (!₂[1, -1] : E2) + θ₀) := by rwa [zero_smul, zero_add]
  have hc : HasDerivAt (fun t : ℝ ↦ ssaltH1 1 (7 / 2 + t) (-1 - t) 1 2 10 33) (D1 !₂[1, -1]) 0 :=
    (hD1'.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply, θ₀]
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
          Matrix.cons_val_one, mul_one, mul_neg]
        congr 1 <;> ring)
  have heval := congrArg (fun L : D2 ↦ L !₂[1, -1]) hzero
  simp only [smul_apply, smul_eq_mul, zero_apply, hc.unique hd] at heval; linarith

/-- On the Section 5 design, `!₂[7 / 2, -1]` is not a local minimizer of the population
expectation of the printed `+`-signed loss `ssaltDPDLossSingle_plus`. -/
theorem not_isLocalMin_integral_ssaltDPDLossSingle_plus_section5 : ¬ IsLocalMin (fun θ :
    EuclideanSpace ℝ (Fin 2) ↦ ∫ t, ssaltDPDLossSingle_plus 1 1 2 10 33 t θ ∂ssaltMixedMeasure
      (ssaltScale (7 / 2) (-1) 1) (ssaltScale (7 / 2) (-1) 2) 10 33) !₂[7 / 2, -1] :=
  let ⟨_, hD, hDne⟩ := fderiv_integral_ssaltDPDLossSingle_plus_section5_ne_zero
  fun hmin ↦ hDne (hmin.hasFDerivAt_eq_zero hD)

end Papers.arxiv_2506_04445

end
