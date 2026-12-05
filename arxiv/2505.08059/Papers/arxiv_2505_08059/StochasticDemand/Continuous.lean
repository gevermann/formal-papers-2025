module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Moments.MeanStdRisk
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar Reduction, Critical Risk Weight, and Continuous Variational Optimality

Formalization of Proposition 3.2 (scalar reduction and derivative erratum), the $L^2$
variational optimality theorem for threshold policies, Corollary 3.3 (unique interior threshold
below $\alpha_{\mathrm{crit}}$), and the critical/supercritical regime (Section 3.2 and Section 3.5
of Hammerl, Seshadri, Rasmussen, and Nielsen, `arXiv:2505.08059`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2505_08059

section ScalarReduction

/-- Cumulative distribution integral $P(r) = \int_a^r \varphi(x)\,dx$. -/
def clippedCdf (φ : ℝ → ℝ) (a r : ℝ) : ℝ := ∫ x in a..r, φ x

lemma clippedCdf_def (φ : ℝ → ℝ) (a r : ℝ) : clippedCdf φ a r = ∫ x in a..r, φ x := rfl

@[simp, grind =]
lemma clippedCdf_apply (φ : ℝ → ℝ) (a r : ℝ) : clippedCdf φ a r = ∫ x in a..r, φ x := rfl

/-- Upper truncated first moment $M_1(r) = \int_r^b x\,\varphi(x)\,dx$. -/
def clippedUpperM1 (φ : ℝ → ℝ) (b r : ℝ) : ℝ := ∫ x in r..b, x * φ x

lemma clippedUpperM1_def (φ : ℝ → ℝ) (b r : ℝ) :
    clippedUpperM1 φ b r = ∫ x in r..b, x * φ x := rfl

@[simp, grind =]
lemma clippedUpperM1_apply (φ : ℝ → ℝ) (b r : ℝ) :
    clippedUpperM1 φ b r = ∫ x in r..b, x * φ x := rfl

/-- Upper truncated second moment $M_2(r) = \int_r^b x^2\,\varphi(x)\,dx$. -/
def clippedUpperM2 (φ : ℝ → ℝ) (b r : ℝ) : ℝ := ∫ x in r..b, x ^ 2 * φ x

lemma clippedUpperM2_def (φ : ℝ → ℝ) (b r : ℝ) :
    clippedUpperM2 φ b r = ∫ x in r..b, x ^ 2 * φ x := rfl

@[simp, grind =]
lemma clippedUpperM2_apply (φ : ℝ → ℝ) (b r : ℝ) :
    clippedUpperM2 φ b r = ∫ x in r..b, x ^ 2 * φ x := rfl

/-- Expectation $\mu(r) = \int_a^b \max(x, r)\,\varphi(x)\,dx$. -/
def clippedMean (φ : ℝ → ℝ) (a b r : ℝ) : ℝ := ∫ x in a..b, max x r * φ x

lemma clippedMean_def (φ : ℝ → ℝ) (a b r : ℝ) :
    clippedMean φ a b r = ∫ x in a..b, max x r * φ x := rfl

@[simp, grind =]
lemma clippedMean_apply (φ : ℝ → ℝ) (a b r : ℝ) :
    clippedMean φ a b r = ∫ x in a..b, max x r * φ x := rfl

/-- Variance $\mathrm{Var}[\tilde{T}^{(r)}] = \int_a^b \max(x, r)^2\,\varphi(x)\,dx - \mu(r)^2$. -/
def clippedVar (φ : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  (∫ x in a..b, (max x r) ^ 2 * φ x) - (clippedMean φ a b r) ^ 2

lemma clippedVar_def (φ : ℝ → ℝ) (a b r : ℝ) :
    clippedVar φ a b r = (∫ x in a..b, (max x r) ^ 2 * φ x) - (clippedMean φ a b r) ^ 2 := rfl

@[simp, grind =]
lemma clippedVar_apply (φ : ℝ → ℝ) (a b r : ℝ) :
    clippedVar φ a b r = (∫ x in a..b, (max x r) ^ 2 * φ x) - (clippedMean φ a b r) ^ 2 := rfl

/-- Standard deviation $\sqrt{\mathrm{Var}[\tilde{T}^{(r)}]}$. -/
def clippedStd (φ : ℝ → ℝ) (a b r : ℝ) : ℝ := Real.sqrt (clippedVar φ a b r)

lemma clippedStd_def (φ : ℝ → ℝ) (a b r : ℝ) :
    clippedStd φ a b r = Real.sqrt (clippedVar φ a b r) := rfl

@[simp, grind =]
lemma clippedStd_apply (φ : ℝ → ℝ) (a b r : ℝ) :
    clippedStd φ a b r = Real.sqrt (clippedVar φ a b r) := rfl

/-- Scalar travel-time reliability objective
$J(r) = \alpha\,\mu(r) + (1 - \alpha)\,\mathrm{Std}[\tilde{T}^{(r)}]$. -/
def scalarReliabilityCost (α : ℝ) (φ : ℝ → ℝ) (a b r : ℝ) : ℝ :=
  α * clippedMean φ a b r + (1 - α) * clippedStd φ a b r

lemma scalarReliabilityCost_def (α : ℝ) (φ : ℝ → ℝ) (a b r : ℝ) :
    scalarReliabilityCost α φ a b r = α * clippedMean φ a b r + (1 - α) * clippedStd φ a b r := rfl

@[simp, grind =]
lemma scalarReliabilityCost_apply (α : ℝ) (φ : ℝ → ℝ) (a b r : ℝ) :
    scalarReliabilityCost α φ a b r = α * clippedMean φ a b r + (1 - α) * clippedStd φ a b r := rfl

/-- Probability measure on `ℝ` induced by a density `φ` supported on `[a, b]`. -/
def densityProbMeasure (φ : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  Measure.withDensity (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x))

lemma densityProbMeasure_def (φ : ℝ → ℝ) (a b : ℝ) :
    densityProbMeasure φ a b =
      Measure.withDensity (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x)) := rfl

@[simp, grind =]
lemma densityProbMeasure_apply (φ : ℝ → ℝ) (a b : ℝ) :
    densityProbMeasure φ a b =
      Measure.withDensity (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x)) := rfl

/-- A nonnegative continuous density `φ` on `[a, b]` (`a ≤ b`) integrating to `1` induces a genuine
`IsProbabilityMeasure (densityProbMeasure φ a b)`. -/
theorem isProbabilityMeasure_densityProbMeasure {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hint1 : ∫ x in a..b, φ x = 1) : IsProbabilityMeasure (densityProbMeasure φ a b) := by
  refine ⟨?_⟩
  rw [densityProbMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_set : ∫ x in Set.Icc a b, φ x = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hint1]
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] φ := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]; exact ae_of_all _ hnn
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn_ae, hint_set,
    ENNReal.ofReal_one]

private lemma integral_densityProbMeasure_eq_intervalIntegral {φ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont_φ : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x) :
    ∫ x, g x ∂(densityProbMeasure φ a b) = ∫ x in a..b, g x * φ x := by
  rw [densityProbMeasure_def]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (φ x)) (volume.restrict (Set.Icc a b)) :=
    (hcont_φ.aestronglyMeasurable measurableSet_Icc).aemeasurable.ennreal_ofReal
  have htop : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ENNReal.ofReal (φ x) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas htop]
  have hae_eq : (fun x ↦ (ENNReal.ofReal (φ x)).toReal • g x) =ᵐ[volume.restrict (Set.Icc a b)]
      fun x ↦ g x * φ x :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hnn x hx), mul_comm]
  rw [MeasureTheory.integral_congr_ae hae_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

private lemma memLp_continuousOn_densityProbMeasure {φ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont_φ : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hint1 : ∫ x in a..b, φ x = 1) (hcont_g : ContinuousOn g (Set.Icc a b)) :
    MemLp g 2 (densityProbMeasure φ a b) := by
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab hcont_φ hnn hint1
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_g.norm
  have hae_meas : AEStronglyMeasurable g (densityProbMeasure φ a b) := by
    rw [densityProbMeasure_def]
    exact (hcont_g.aestronglyMeasurable measurableSet_Icc).mono_ac
      (MeasureTheory.withDensity_absolutelyContinuous _ _)
  have hae_bound : ∀ᵐ x ∂(densityProbMeasure φ a b), ‖g x‖ ≤ ‖g x₀‖ := by
    rw [densityProbMeasure_def]
    exact (MeasureTheory.withDensity_absolutelyContinuous
      (volume.restrict (Set.Icc a b)) (fun x ↦ ENNReal.ofReal (φ x)))
      ((ae_restrict_mem measurableSet_Icc).mono fun _ hx ↦ hmax hx)
  exact (memLp_top_of_bound hae_meas ‖g x₀‖ hae_bound).mono_exponent le_top

/-- Under `densityProbMeasure φ a b`, `∫ x, max x r ∂(densityProbMeasure φ a b)` equals
`clippedMean φ a b r`. -/
theorem integral_max_densityProbMeasure {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x) (r : ℝ) :
    ∫ x, max x r ∂(densityProbMeasure φ a b) = clippedMean φ a b r := by
  rw [clippedMean_def]; exact integral_densityProbMeasure_eq_intervalIntegral hab hcont hnn

/-- Under `densityProbMeasure φ a b`, `variance (fun x ↦ max x r) = clippedVar φ a b r`. -/
theorem variance_max_densityProbMeasure {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ φ x)
    (hint1 : ∫ x in a..b, φ x = 1) (r : ℝ) :
    variance (fun x ↦ max x r) (densityProbMeasure φ a b) = clippedVar φ a b r := by
  have : IsProbabilityMeasure (densityProbMeasure φ a b) :=
    isProbabilityMeasure_densityProbMeasure hab hcont hnn hint1
  have hmem : MemLp (fun x ↦ max x r) 2 (densityProbMeasure φ a b) :=
    memLp_continuousOn_densityProbMeasure hab hcont hnn hint1
      (continuous_id.max continuous_const).continuousOn
  rw [variance_eq_sub hmem, clippedVar_def, integral_max_densityProbMeasure hab hcont hnn r]
  have hsq : ∫ x, ((fun y : ℝ ↦ max y r) ^ 2) x ∂(densityProbMeasure φ a b) =
      ∫ x in a..b, (max x r) ^ 2 * φ x :=
    integral_densityProbMeasure_eq_intervalIntegral hab hcont hnn
  rw [hsq]

private lemma intervalIntegrable_split_Icc {g : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) (hr : r ∈ Set.Icc a b) :
    IntervalIntegrable g volume a r ∧ IntervalIntegrable g volume r b := by
  have hint : IntervalIntegrable g volume a b := hcont.intervalIntegrable_of_Icc (hr.1.trans hr.2)
  have hmem : r ∈ Set.uIcc a b := by simpa [Set.uIcc_of_le (hr.1.trans hr.2)] using hr
  exact ⟨hint.mono_set (Set.uIcc_subset_uIcc_left hmem),
    hint.mono_set (Set.uIcc_subset_uIcc_right hmem)⟩

/-- Moment decomposition $\mu(r) = r P(r) + M_1(r)$ for `r ∈ Set.Icc a b`. -/
theorem clippedMean_eq_add {φ : ℝ → ℝ} {a b r : ℝ} (hcont : ContinuousOn φ (Set.Icc a b))
    (hr : r ∈ Set.Icc a b) :
    clippedMean φ a b r = r * clippedCdf φ a r + clippedUpperM1 φ b r := by
  obtain ⟨har, hrb⟩ :=
    intervalIntegrable_split_Icc (((continuous_id.max continuous_const).continuousOn).mul hcont) hr
  have hsplit : ∫ x in a..b, max x r * φ x =
      (∫ x in a..r, max x r * φ x) + ∫ x in r..b, max x r * φ x :=
    (intervalIntegral.integral_add_adjacent_intervals har hrb).symm
  have hleft : ∫ x in a..r, max x r * φ x = r * clippedCdf φ a r := by
    have hcongr : ∫ x in a..r, max x r * φ x = ∫ x in a..r, r * φ x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hr.1] at hx; rw [max_eq_right hx.2]
    rw [hcongr, intervalIntegral.integral_const_mul, clippedCdf_def]
  have hright : ∫ x in r..b, max x r * φ x = clippedUpperM1 φ b r := by
    rw [clippedUpperM1_def]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hr.2] at hx; rw [max_eq_left hx.1]
  rw [clippedMean_def, hsplit, hleft, hright]

/-- Moment decomposition $\mathrm{Var}[\tilde{T}^{(r)}] = r^2 P(r) + M_2(r) - \mu(r)^2$ for
`r ∈ Set.Icc a b`. -/
theorem clippedVar_eq_sub {φ : ℝ → ℝ} {a b r : ℝ} (hcont : ContinuousOn φ (Set.Icc a b))
    (hr : r ∈ Set.Icc a b) :
    clippedVar φ a b r =
      r ^ 2 * clippedCdf φ a r + clippedUpperM2 φ b r - (clippedMean φ a b r) ^ 2 := by
  obtain ⟨har, hrb⟩ := intervalIntegrable_split_Icc
    ((((continuous_id.max continuous_const).pow 2).continuousOn).mul hcont) hr
  have hsplit : ∫ x in a..b, (max x r) ^ 2 * φ x =
      (∫ x in a..r, (max x r) ^ 2 * φ x) + ∫ x in r..b, (max x r) ^ 2 * φ x :=
    (intervalIntegral.integral_add_adjacent_intervals har hrb).symm
  have hleft : ∫ x in a..r, (max x r) ^ 2 * φ x = r ^ 2 * clippedCdf φ a r := by
    have hcongr : ∫ x in a..r, (max x r) ^ 2 * φ x = ∫ x in a..r, r ^ 2 * φ x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hr.1] at hx; rw [max_eq_right hx.2]
    rw [hcongr, intervalIntegral.integral_const_mul, clippedCdf_def]
  have hright : ∫ x in r..b, (max x r) ^ 2 * φ x = clippedUpperM2 φ b r := by
    rw [clippedUpperM2_def]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hr.2] at hx; rw [max_eq_left hx.1]
  rw [clippedVar_def, hsplit, hleft, hright]

private lemma hasDerivAt_clippedCdf_of_Ioo {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (clippedCdf φ a) (φ r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_split_Icc hcont (Set.Ioo_subset_Icc_self hr)).1
    ((hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hcont.continuousAt (Icc_mem_nhds hr.1 hr.2))

private lemma hasDerivAt_clippedUpperM1_of_Ioo {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (clippedUpperM1 φ b) (-(r * φ r)) r := by
  have hg : ContinuousOn (fun x ↦ x * φ x) (Set.Icc a b) := continuous_id.continuousOn.mul hcont
  exact intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_split_Icc hg (Set.Ioo_subset_Icc_self hr)).2
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hg.continuousAt (Icc_mem_nhds hr.1 hr.2))

private lemma hasDerivAt_clippedUpperM2_of_Ioo {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (clippedUpperM2 φ b) (-(r ^ 2 * φ r)) r := by
  have hg : ContinuousOn (fun x ↦ x ^ 2 * φ x) (Set.Icc a b) :=
    ((continuous_id.pow 2).continuousOn).mul hcont
  exact intervalIntegral.integral_hasDerivAt_left
    (intervalIntegrable_split_Icc hg (Set.Ioo_subset_Icc_self hr)).2
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    (hg.continuousAt (Icc_mem_nhds hr.1 hr.2))

/-- Exact derivative $\mu'(r) = P(r)$ for `r ∈ Set.Ioo a b`. -/
theorem hasDerivAt_clippedMean {φ : ℝ → ℝ} {a b r : ℝ} (hcont : ContinuousOn φ (Set.Icc a b))
    (hr : r ∈ Set.Ioo a b) : HasDerivAt (clippedMean φ a b) (clippedCdf φ a r) r := by
  have hcomb := ((hasDerivAt_id' r).mul (hasDerivAt_clippedCdf_of_Ioo hcont hr)).add
    (hasDerivAt_clippedUpperM1_of_Ioo hcont hr)
  have heq : (fun u ↦ u * clippedCdf φ a u + clippedUpperM1 φ b u) =ᶠ[𝓝 r] clippedMean φ a b :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦
      (clippedMean_eq_add hcont (Set.Ioo_subset_Icc_self hu)).symm
  rw [show 1 * clippedCdf φ a r + r * φ r + -(r * φ r) = clippedCdf φ a r by ring] at hcomb
  exact hcomb.congr_of_eventuallyEq heq.symm

/-- Repaired exact derivative $\mathrm{Var}'(r) = 2(r - \mu(r)) P(r)$ for `r ∈ Set.Ioo a b`. -/
theorem hasDerivAt_clippedVar {φ : ℝ → ℝ} {a b r : ℝ} (hcont : ContinuousOn φ (Set.Icc a b))
    (hr : r ∈ Set.Ioo a b) :
    HasDerivAt (clippedVar φ a b) (2 * (r - clippedMean φ a b r) * clippedCdf φ a r) r := by
  have hr2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r := by
    simpa [pow_one] using hasDerivAt_pow 2 r
  have hcomb := ((hr2.mul (hasDerivAt_clippedCdf_of_Ioo hcont hr)).add
    (hasDerivAt_clippedUpperM2_of_Ioo hcont hr)).sub ((hasDerivAt_clippedMean hcont hr).pow 2)
  have heq : (fun u ↦ u ^ 2 * clippedCdf φ a u + clippedUpperM2 φ b u -
      (clippedMean φ a b u) ^ 2) =ᶠ[𝓝 r] clippedVar φ a b :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦
      (clippedVar_eq_sub hcont (Set.Ioo_subset_Icc_self hu)).symm
  have hval : 2 * r * clippedCdf φ a r + r ^ 2 * φ r + -(r ^ 2 * φ r) -
      (2 : ℕ) * clippedMean φ a b r ^ (2 - 1) * clippedCdf φ a r =
      2 * (r - clippedMean φ a b r) * clippedCdf φ a r := by norm_num; ring
  rw [hval] at hcomb; exact hcomb.congr_of_eventuallyEq heq.symm

private lemma hasDerivAt_clippedStd_of_Ioo {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hr : r ∈ Set.Ioo a b)
    (hstd : 0 < clippedStd φ a b r) :
    HasDerivAt (clippedStd φ a b)
      (((r - clippedMean φ a b r) * clippedCdf φ a r) / clippedStd φ a b r) r := by
  have hvar0 : clippedVar φ a b r ≠ 0 := fun h0 ↦ by
    rw [clippedStd_def, h0, Real.sqrt_zero] at hstd; exact lt_irrefl 0 hstd
  have hcomp := (Real.hasDerivAt_sqrt hvar0).comp r (hasDerivAt_clippedVar hcont hr)
  have hval : 1 / (2 * Real.sqrt (clippedVar φ a b r)) *
      (2 * (r - clippedMean φ a b r) * clippedCdf φ a r) =
      ((r - clippedMean φ a b r) * clippedCdf φ a r) / clippedStd φ a b r := by
    rw [← clippedStd_def]; field_simp [hstd.ne']
  rw [hval] at hcomp; exact hcomp

/-- **Repaired Proposition 3.2**:
for `r ∈ Set.Ioo a b` with `0 < clippedStd φ a b r`, the scalar reliability objective has exact
derivative `α * P(r) + (1 - α) * ((r - μ(r)) * P(r)) / Std`. -/
theorem hasDerivAt_scalarReliabilityCost (α : ℝ) {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hr : r ∈ Set.Ioo a b)
    (hstd : 0 < clippedStd φ a b r) :
    HasDerivAt (scalarReliabilityCost α φ a b)
      (α * clippedCdf φ a r + (1 - α) *
        ((r - clippedMean φ a b r) * clippedCdf φ a r) / clippedStd φ a b r) r := by
  have hcost := ((hasDerivAt_clippedMean hcont hr).const_mul α).fun_add
    ((hasDerivAt_clippedStd_of_Ioo hcont hr hstd).const_mul (1 - α))
  rw [show α * clippedCdf φ a r +
      (1 - α) * (((r - clippedMean φ a b r) * clippedCdf φ a r) / clippedStd φ a b r) =
      α * clippedCdf φ a r + (1 - α) * ((r - clippedMean φ a b r) * clippedCdf φ a r) /
        clippedStd φ a b r by ring] at hcost
  exact hcost

private lemma clippedCdf_uniform (r : ℝ) : clippedCdf (fun _ ↦ (1 : ℝ)) 0 r = r := by simp

private lemma clippedMean_uniform {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    clippedMean (fun _ ↦ (1 : ℝ)) 0 1 r = (1 + r ^ 2) / 2 := by
  rw [clippedMean_eq_add continuousOn_const hr, clippedCdf_uniform, clippedUpperM1_def]
  simp only [mul_one, integral_id]; ring

private lemma clippedVar_uniform {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    clippedVar (fun _ ↦ (1 : ℝ)) 0 1 r = r ^ 3 * (2 / 3) - r ^ 4 / 4 - r ^ 2 / 2 + 1 / 12 := by
  rw [clippedVar_eq_sub continuousOn_const hr, clippedCdf_uniform, clippedUpperM2_def,
    clippedMean_uniform hr]
  simp only [mul_one, integral_pow, Nat.cast_ofNat]; ring

/-- Compiling uniform-density counterexample to the uncancelled boundary term
`+ (1/2) * r^2 * φ(r)` in `\eqref{eq:scalar_form}` on `[0, 1]` at `α = 1/2`, `r = 1/2`. -/
theorem not_hasDerivAt_scalarReliabilityCost_unedited_uniform :
    let φ : ℝ → ℝ := fun _ ↦ 1
    (ContinuousOn φ (Set.Icc 0 1) ∧ (∀ x ∈ Set.Icc 0 1, 0 ≤ φ x) ∧ ∫ x in (0 : ℝ)..1, φ x = 1) ∧
    0 < clippedStd φ 0 1 (1 / 2) ∧ HasDerivAt (clippedVar φ 0 1) (-1 / 8) (1 / 2) ∧
    ¬ HasDerivAt (scalarReliabilityCost (1 / 2) φ 0 1)
      ((1 / 2) * clippedCdf φ 0 (1 / 2) + (1 - 1 / 2) *
        ((1 / 2) * clippedCdf φ 0 (1 / 2) + (1 / 2) * (1 / 2 : ℝ) ^ 2 * φ (1 / 2) -
          clippedMean φ 0 1 (1 / 2) * clippedCdf φ 0 (1 / 2)) / clippedStd φ 0 1 (1 / 2))
      (1 / 2) := by
  intro φ
  have hcont : ContinuousOn φ (Set.Icc 0 1) := continuousOn_const
  have hrIoo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hrIcc : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hrIoo
  have hvar_val : clippedVar φ 0 1 (1 / 2) = 5 / 192 := by
    have h' : clippedVar φ 0 1 (1 / 2) = (1 / 2 : ℝ) ^ 3 * (2 / 3) - (1 / 2 : ℝ) ^ 4 / 4 -
        (1 / 2 : ℝ) ^ 2 / 2 + 1 / 12 := clippedVar_uniform hrIcc
    rw [h']; norm_num
  have hstd_pos : 0 < clippedStd φ 0 1 (1 / 2) := by rw [clippedStd_def, hvar_val]; positivity
  have hvar_deriv : HasDerivAt (clippedVar φ 0 1) (-1 / 8) (1 / 2) := by
    have h := hasDerivAt_clippedVar hcont hrIoo
    have hmean_val : clippedMean φ 0 1 (1 / 2) = 5 / 8 := by
      have hm : clippedMean φ 0 1 (1 / 2) = (1 + (1 / 2 : ℝ) ^ 2) / 2 :=
        clippedMean_uniform hrIcc
      rw [hm]; norm_num
    rw [hmean_val, show clippedCdf φ 0 (1 / 2) = 1 / 2 from clippedCdf_uniform _] at h
    convert h using 1; norm_num
  have hcost_deriv := hasDerivAt_scalarReliabilityCost (1 / 2) hcont hrIoo hstd_pos
  refine ⟨⟨hcont, fun _ _ ↦ zero_le_one, by simp [φ]⟩, hstd_pos, hvar_deriv, fun hbad ↦ ?_⟩
  have heq := hcost_deriv.unique hbad
  have heq' : (1 - (1 / 2 : ℝ)) * ((1 / 2 - clippedMean φ 0 1 (1 / 2)) * clippedCdf φ 0 (1 / 2)) /
      clippedStd φ 0 1 (1 / 2) =
      (1 - (1 / 2 : ℝ)) * ((1 / 2) * clippedCdf φ 0 (1 / 2) +
        (1 / 2) * (1 / 2 : ℝ) ^ 2 * φ (1 / 2) -
        clippedMean φ 0 1 (1 / 2) * clippedCdf φ 0 (1 / 2)) / clippedStd φ 0 1 (1 / 2) := by
    linarith
  have hsub := sub_eq_zero.mpr heq'.symm
  have hsimp : (1 - (1 / 2 : ℝ)) * ((1 / 2) * clippedCdf φ 0 (1 / 2) +
        (1 / 2) * (1 / 2 : ℝ) ^ 2 * φ (1 / 2) -
        clippedMean φ 0 1 (1 / 2) * clippedCdf φ 0 (1 / 2)) / clippedStd φ 0 1 (1 / 2) -
      (1 - (1 / 2 : ℝ)) * ((1 / 2 - clippedMean φ 0 1 (1 / 2)) * clippedCdf φ 0 (1 / 2)) /
        clippedStd φ 0 1 (1 / 2) =
      ((1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * φ (1 / 2))) /
        clippedStd φ 0 1 (1 / 2) := by
    field_simp [hstd_pos.ne']; ring
  have hpos' : 0 < ((1 - (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * φ (1 / 2))) /
      clippedStd φ 0 1 (1 / 2) := by
    have hφ : φ (1 / 2) = 1 := rfl; rw [hφ]; positivity
  linarith

end ScalarReduction

section CriticalAlphaAndVariationalOptimality

/-- Critical risk weight $\alpha_{\mathrm{crit}} = \frac{\mu_0 - a}{\mu_0 - a + \sigma_0}$. -/
def criticalAlpha (a μ₀ σ₀ : ℝ) : ℝ := (μ₀ - a) / (μ₀ - a + σ₀)

lemma criticalAlpha_def (a μ₀ σ₀ : ℝ) :
    criticalAlpha a μ₀ σ₀ = (μ₀ - a) / (μ₀ - a + σ₀) := rfl

@[simp, grind =]
lemma criticalAlpha_apply (a μ₀ σ₀ : ℝ) :
    criticalAlpha a μ₀ σ₀ = (μ₀ - a) / (μ₀ - a + σ₀) := rfl

/-- Characterization of `α < criticalAlpha a μ₀ σ₀` when `0 ≤ μ₀ - a` and `0 < σ₀`. -/
theorem lt_criticalAlpha_iff {α a μ₀ σ₀ : ℝ} (hμ : 0 ≤ μ₀ - a) (hσ : 0 < σ₀) :
    α < criticalAlpha a μ₀ σ₀ ↔ α * σ₀ < (1 - α) * (μ₀ - a) := by
  rw [criticalAlpha_def, lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

private lemma clippedMean_sub_self_eq {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hint1 : ∫ x in a..b, φ x = 1) (hr : r ∈ Set.Icc a b) :
    clippedMean φ a b r - r = ∫ x in r..b, (x - r) * φ x := by
  obtain ⟨har, hrb⟩ := intervalIntegrable_split_Icc hcont hr
  have hP : clippedCdf φ a r + ∫ x in r..b, φ x = 1 := by
    rw [clippedCdf_def, intervalIntegral.integral_add_adjacent_intervals har hrb, hint1]
  have hint_x := (intervalIntegrable_split_Icc (continuous_id.continuousOn.mul hcont) hr).2
  have hint_r := (intervalIntegrable_split_Icc ((continuousOn_const (c := r)).mul hcont) hr).2
  have heq : (fun x ↦ (x - r) * φ x) = fun x ↦ x * φ x - r * φ x := by ext x; ring
  rw [heq, intervalIntegral.integral_sub (f := fun x ↦ x * φ x) (g := fun x ↦ r * φ x)
    hint_x hint_r, intervalIntegral.integral_const_mul, ← clippedUpperM1_def,
    clippedMean_eq_add hcont hr]
  have hPr : r - r * clippedCdf φ a r = r * ∫ x in r..b, φ x := by
    calc r - r * clippedCdf φ a r = r * (1 - clippedCdf φ a r) := by ring
      _ = r * ∫ x in r..b, φ x := by rw [← hP]; ring
  linarith

private lemma clippedVar_add_sq_eq {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hint1 : ∫ x in a..b, φ x = 1) (hr : r ∈ Set.Icc a b) :
    clippedVar φ a b r + (clippedMean φ a b r - r) ^ 2 = ∫ x in r..b, (x - r) ^ 2 * φ x := by
  obtain ⟨har, hrb⟩ := intervalIntegrable_split_Icc hcont hr
  have hP : clippedCdf φ a r + ∫ x in r..b, φ x = 1 := by
    rw [clippedCdf_def, intervalIntegral.integral_add_adjacent_intervals har hrb, hint1]
  have hint_x2 :=
    (intervalIntegrable_split_Icc (((continuous_id.pow 2).continuousOn).mul hcont) hr).2
  have hint_2rx := (intervalIntegrable_split_Icc
    ((continuousOn_const (c := 2 * r)).mul (continuous_id.continuousOn.mul hcont)) hr).2
  have hint_r2 := (intervalIntegrable_split_Icc ((continuousOn_const (c := r ^ 2)).mul hcont) hr).2
  have hsub : ∫ x in r..b, (x - r) ^ 2 * φ x =
      clippedUpperM2 φ b r - 2 * r * clippedUpperM1 φ b r + r ^ 2 * ∫ x in r..b, φ x := by
    have heq : (fun x ↦ (x - r) ^ 2 * φ x) =
        fun x ↦ (x ^ 2 * φ x - 2 * r * (x * φ x)) + r ^ 2 * φ x := by ext x; ring
    have hadd := intervalIntegral.integral_add (f := fun x ↦ x ^ 2 * φ x - 2 * r * (x * φ x))
      (g := fun x ↦ r ^ 2 * φ x) (hint_x2.sub hint_2rx) hint_r2
    have hsubi := intervalIntegral.integral_sub (f := fun x ↦ x ^ 2 * φ x)
      (g := fun x ↦ 2 * r * (x * φ x)) hint_x2 hint_2rx
    rw [heq, hadd, hsubi, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      clippedUpperM2_def, clippedUpperM1_def]
  have hr2 : r ^ 2 * ∫ x in r..b, φ x = r ^ 2 - r ^ 2 * clippedCdf φ a r := by
    calc r ^ 2 * ∫ x in r..b, φ x = r ^ 2 * (1 - clippedCdf φ a r) := by rw [← hP]; ring
      _ = r ^ 2 - r ^ 2 * clippedCdf φ a r := by ring
  rw [hsub, hr2, clippedVar_eq_sub hcont hr, clippedMean_eq_add hcont hr]; ring

private lemma continuousOn_nonneg_of_Ioo {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x) :
    ∀ x ∈ Set.Icc a b, 0 ≤ φ x := fun x hx ↦ by
  have hne : NeBot (𝓝[Set.Ioo a b] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  exact ge_of_tendsto ((hcont x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall fun y hy ↦ (hpos y hy).le)

private lemma strict_cauchy_schwarz_clipped {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x)
    (hint1 : ∫ x in a..b, φ x = 1) (hr : r ∈ Set.Ioo a b) :
    0 < (1 - clippedCdf φ a r) * clippedVar φ a b r -
      clippedCdf φ a r * (r - clippedMean φ a b r) ^ 2 := by
  have hrIcc : r ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hr
  obtain ⟨har, hrb⟩ := intervalIntegrable_split_Icc hcont hrIcc
  have hQ : 1 - clippedCdf φ a r = ∫ x in r..b, φ x := by
    rw [clippedCdf_def]; linarith [intervalIntegral.integral_add_adjacent_intervals har hrb, hint1]
  have hQ_pos : 0 < ∫ x in r..b, φ x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hrb
      (fun x hx ↦ hpos x ⟨hr.1.trans hx.1, hx.2⟩) hr.2
  have hM := clippedMean_sub_self_eq hcont hint1 hrIcc
  have hV := clippedVar_add_sq_eq hcont hint1 hrIcc
  rw [show (1 - clippedCdf φ a r) * clippedVar φ a b r -
      clippedCdf φ a r * (r - clippedMean φ a b r) ^ 2 =
      (∫ x in r..b, φ x) * (∫ x in r..b, (x - r) ^ 2 * φ x) -
        (∫ x in r..b, (x - r) * φ x) ^ 2 by rw [← hQ, ← hM, ← hV]; ring]
  have hnn_Icc := continuousOn_nonneg_of_Ioo (hr.1.trans hr.2) hcont hpos
  let c : ℝ := (∫ x in r..b, (x - r) * φ x) / (∫ x in r..b, φ x)
  have hcont_q : ContinuousOn (fun x ↦ (x - r - c) ^ 2 * φ x) (Set.Icc r b) :=
    (((continuous_id.sub continuous_const).sub continuous_const).pow 2).continuousOn.mul
      (hcont.mono (Set.Icc_subset_Icc_left hr.1.le))
  have hq_nn : ∀ x ∈ Set.Ioc r b, 0 ≤ (x - r - c) ^ 2 * φ x := fun x hx ↦
    mul_nonneg (sq_nonneg _) (hnn_Icc x ⟨hr.1.le.trans hx.1.le, hx.2⟩)
  have hq_pos_pt : ∃ x₀ ∈ Set.Icc r b, 0 < (x₀ - r - c) ^ 2 * φ x₀ := by
    let m₁ : ℝ := (2 * r + b) / 3; let m₂ : ℝ := (r + 2 * b) / 3; have hr2 : r < b := hr.2
    have hm₁_Ioo : m₁ ∈ Set.Ioo r b := ⟨by simp only [m₁]; linarith, by simp only [m₁]; linarith⟩
    have hm₂_Ioo : m₂ ∈ Set.Ioo r b := ⟨by simp only [m₂]; linarith, by simp only [m₂]; linarith⟩
    by_cases h1 : m₁ - r - c = 0
    · refine ⟨m₂, Set.Ioo_subset_Icc_self hm₂_Ioo, mul_pos (sq_pos_of_ne_zero ?_)
        (hpos m₂ ⟨hr.1.trans hm₂_Ioo.1, hm₂_Ioo.2⟩)⟩
      intro h2; simp only [m₁, m₂] at h1 h2; linarith
    · exact ⟨m₁, Set.Ioo_subset_Icc_self hm₁_Ioo, mul_pos (sq_pos_of_ne_zero h1)
        (hpos m₁ ⟨hr.1.trans hm₁_Ioo.1, hm₁_Ioo.2⟩)⟩
  have hquad_pos := intervalIntegral.integral_pos hr.2 hcont_q hq_nn hq_pos_pt
  have hint_x2 := (intervalIntegrable_split_Icc
    (((continuous_id.continuousOn.sub (continuousOn_const (c := r))).pow 2).mul hcont) hrIcc).2
  have hint_2cx := (intervalIntegrable_split_Icc ((continuousOn_const (c := 2 * c)).mul
    ((continuous_id.continuousOn.sub (continuousOn_const (c := r))).mul hcont)) hrIcc).2
  have hint_c2 := (intervalIntegrable_split_Icc
    ((continuousOn_const (c := c ^ 2)).mul hcont) hrIcc).2
  have hquad_expand : ∫ x in r..b, (x - r - c) ^ 2 * φ x =
      (∫ x in r..b, (x - r) ^ 2 * φ x) - 2 * c * (∫ x in r..b, (x - r) * φ x) +
        c ^ 2 * (∫ x in r..b, φ x) := by
    have heq : (fun x ↦ (x - r - c) ^ 2 * φ x) =
        fun x ↦ ((x - r) ^ 2 * φ x - 2 * c * ((x - r) * φ x)) + c ^ 2 * φ x := by ext x; ring
    have hadd := intervalIntegral.integral_add
      (f := fun x ↦ (x - r) ^ 2 * φ x - 2 * c * ((x - r) * φ x))
      (g := fun x ↦ c ^ 2 * φ x) (hint_x2.sub hint_2cx) hint_c2
    have hsub := intervalIntegral.integral_sub (f := fun x ↦ (x - r) ^ 2 * φ x)
      (g := fun x ↦ 2 * c * ((x - r) * φ x)) hint_x2 hint_2cx
    rw [heq, hadd, hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hquad_expand] at hquad_pos
  have hquad_simp : (∫ x in r..b, (x - r) ^ 2 * φ x) - 2 * c * (∫ x in r..b, (x - r) * φ x) +
      c ^ 2 * (∫ x in r..b, φ x) =
      ((∫ x in r..b, φ x) * (∫ x in r..b, (x - r) ^ 2 * φ x) -
        (∫ x in r..b, (x - r) * φ x) ^ 2) / (∫ x in r..b, φ x) := by
    simp only [c]; field_simp [hQ_pos.ne']; ring
  rw [hquad_simp, lt_div_iff₀ hQ_pos, zero_mul] at hquad_pos; exact hquad_pos

private lemma clippedCdf_pos_of_Ioc {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x)
    (hr : r ∈ Set.Ioc a b) : 0 < clippedCdf φ a r :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_split_Icc hcont (Set.Ioc_subset_Icc_self hr)).1
    (fun x hx ↦ hpos x ⟨hx.1, hx.2.trans_le hr.2⟩) hr.1

private lemma clippedVar_pos_of_Ico {φ : ℝ → ℝ} {a b r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x)
    (hint1 : ∫ x in a..b, φ x = 1) (hr : r ∈ Set.Ico a b) : 0 < clippedVar φ a b r := by
  have hab : a ≤ b := hr.1.trans hr.2.le
  have hrIcc : r ∈ Set.Icc a b := Set.Ico_subset_Icc_self hr
  have hnn_Icc := continuousOn_nonneg_of_Ioo (hr.1.trans_lt hr.2) hcont hpos
  have hQ_pos : 0 < ∫ x in r..b, φ x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_split_Icc hcont hrIcc).2
      (fun x hx ↦ hpos x ⟨hr.1.trans_lt hx.1, hx.2⟩) hr.2
  let m : ℝ := (∫ x in r..b, x * φ x) / (∫ x in r..b, φ x)
  have hcont_q : ContinuousOn (fun x ↦ (x - m) ^ 2 * φ x) (Set.Icc r b) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn.mul
      (hcont.mono (Set.Icc_subset_Icc_left hr.1))
  have hq_nn : ∀ x ∈ Set.Ioc r b, 0 ≤ (x - m) ^ 2 * φ x := fun x hx ↦
    mul_nonneg (sq_nonneg _) (hnn_Icc x ⟨hr.1.trans hx.1.le, hx.2⟩)
  have hq_pos_pt : ∃ x₀ ∈ Set.Icc r b, 0 < (x₀ - m) ^ 2 * φ x₀ := by
    let m₁ : ℝ := (2 * r + b) / 3; let m₂ : ℝ := (r + 2 * b) / 3; have hr2 : r < b := hr.2
    have hm₁_Ioo : m₁ ∈ Set.Ioo r b := ⟨by simp only [m₁]; linarith, by simp only [m₁]; linarith⟩
    have hm₂_Ioo : m₂ ∈ Set.Ioo r b := ⟨by simp only [m₂]; linarith, by simp only [m₂]; linarith⟩
    by_cases h1 : m₁ - m = 0
    · refine ⟨m₂, Set.Ioo_subset_Icc_self hm₂_Ioo, mul_pos (sq_pos_of_ne_zero ?_)
        (hpos m₂ ⟨hr.1.trans_lt hm₂_Ioo.1, hm₂_Ioo.2⟩)⟩
      intro h2; simp only [m₁, m₂] at h1 h2; linarith
    · exact ⟨m₁, Set.Ioo_subset_Icc_self hm₁_Ioo, mul_pos (sq_pos_of_ne_zero h1)
        (hpos m₁ ⟨hr.1.trans_lt hm₁_Ioo.1, hm₁_Ioo.2⟩)⟩
  have hquad_pos := intervalIntegral.integral_pos hr.2 hcont_q hq_nn hq_pos_pt
  obtain ⟨hint_ar, hint_rb⟩ := intervalIntegrable_split_Icc
    ((((continuous_id.max continuous_const).sub continuous_const).pow 2).continuousOn.mul hcont)
    hrIcc
  have hvar_eq : clippedVar φ a b r = ∫ x in a..b, (max x r - clippedMean φ a b r) ^ 2 * φ x := by
    have hmem : MemLp (fun x ↦ max x r) 2 (densityProbMeasure φ a b) :=
      memLp_continuousOn_densityProbMeasure hab hcont hnn_Icc hint1
        (continuous_id.max continuous_const).continuousOn
    rw [← variance_max_densityProbMeasure hab hcont hnn_Icc hint1 r,
      variance_eq_integral hmem.aemeasurable, integral_max_densityProbMeasure hab hcont hnn_Icc r]
    exact integral_densityProbMeasure_eq_intervalIntegral hab hcont hnn_Icc
  have hsplit : ∫ x in a..b, (max x r - clippedMean φ a b r) ^ 2 * φ x =
      (∫ x in a..r, (max x r - clippedMean φ a b r) ^ 2 * φ x) +
        ∫ x in r..b, (max x r - clippedMean φ a b r) ^ 2 * φ x :=
    (intervalIntegral.integral_add_adjacent_intervals hint_ar hint_rb).symm
  have har_nn : 0 ≤ ∫ x in a..r, (max x r - clippedMean φ a b r) ^ 2 * φ x :=
    intervalIntegral.integral_nonneg hr.1 fun x hx ↦
      mul_nonneg (sq_nonneg _) (hnn_Icc x ⟨hx.1, hx.2.trans hr.2.le⟩)
  have hrb_eq : ∫ x in r..b, (max x r - clippedMean φ a b r) ^ 2 * φ x =
      ∫ x in r..b, (x - clippedMean φ a b r) ^ 2 * φ x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hr.2.le] at hx; rw [max_eq_left hx.1]
  have hmin_quad : ∫ x in r..b, (x - m) ^ 2 * φ x ≤
      ∫ x in r..b, (x - clippedMean φ a b r) ^ 2 * φ x := by
    have hint_xm := (intervalIntegrable_split_Icc
      ((continuous_id.continuousOn.sub (continuousOn_const (c := m))).mul hcont) hrIcc).2
    have hint_diff_sq := (intervalIntegrable_split_Icc
      ((continuousOn_const (c := (m - clippedMean φ a b r) ^ 2)).mul hcont) hrIcc).2
    have horth : ∫ x in r..b, (x - m) * φ x = 0 := by
      have hint_x := (intervalIntegrable_split_Icc (continuous_id.continuousOn.mul hcont) hrIcc).2
      have hint_m := (intervalIntegrable_split_Icc
        ((continuousOn_const (c := m)).mul hcont) hrIcc).2
      have heq : (fun x ↦ (x - m) * φ x) = fun x ↦ x * φ x - m * φ x := by ext x; ring
      rw [heq, intervalIntegral.integral_sub (f := fun x ↦ x * φ x) (g := fun x ↦ m * φ x)
        hint_x hint_m, intervalIntegral.integral_const_mul]
      simp only [m]; field_simp [hQ_pos.ne']; ring
    have hint_cross := hint_xm.const_mul (2 * (m - clippedMean φ a b r))
    have hexpand_rb : ∫ x in r..b, (x - clippedMean φ a b r) ^ 2 * φ x =
        (∫ x in r..b, (x - m) ^ 2 * φ x) +
          2 * (m - clippedMean φ a b r) * (∫ x in r..b, (x - m) * φ x) +
          ∫ x in r..b, (m - clippedMean φ a b r) ^ 2 * φ x := by
      have heq : (fun x ↦ (x - clippedMean φ a b r) ^ 2 * φ x) = fun x ↦
          ((x - m) ^ 2 * φ x + 2 * (m - clippedMean φ a b r) * ((x - m) * φ x)) +
            (m - clippedMean φ a b r) ^ 2 * φ x := by ext x; ring
      have hadd₁ := intervalIntegral.integral_add
        (f := fun x ↦ (x - m) ^ 2 * φ x + 2 * (m - clippedMean φ a b r) * ((x - m) * φ x))
        (g := fun x ↦ (m - clippedMean φ a b r) ^ 2 * φ x)
        ((hcont_q.intervalIntegrable_of_Icc hr.2.le).add hint_cross) hint_diff_sq
      have hadd₂ := intervalIntegral.integral_add (f := fun x ↦ (x - m) ^ 2 * φ x)
        (g := fun x ↦ 2 * (m - clippedMean φ a b r) * ((x - m) * φ x))
        (hcont_q.intervalIntegrable_of_Icc hr.2.le) hint_cross
      rw [heq, hadd₁, hadd₂, intervalIntegral.integral_const_mul]
    have hsq_nn : 0 ≤ ∫ x in r..b, (m - clippedMean φ a b r) ^ 2 * φ x :=
      intervalIntegral.integral_nonneg hr.2.le fun x hx ↦
        mul_nonneg (sq_nonneg _) (hnn_Icc x ⟨hr.1.trans hx.1, hx.2⟩)
    rw [hexpand_rb, horth, mul_zero, add_zero]; linarith
  rw [hvar_eq, hsplit, hrb_eq]; linarith

private lemma continuousOn_clippedCdf {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) : ContinuousOn (clippedCdf φ a) (Set.Icc a b) := by
  have hint : IntegrableOn φ (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]; exact hcont.integrableOn_Icc
  rw [← Set.uIcc_of_le hab]; exact intervalIntegral.continuousOn_primitive_interval hint

private lemma continuousOn_clippedMean {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) : ContinuousOn (clippedMean φ a b) (Set.Icc a b) := by
  have hM1_cont : ContinuousOn (clippedUpperM1 φ b) (Set.Icc a b) := by
    have hint : IntegrableOn (fun x ↦ x * φ x) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]; exact (continuous_id.continuousOn.mul hcont).integrableOn_Icc
    rw [← Set.uIcc_of_le hab]; exact intervalIntegral.continuousOn_primitive_interval_left hint
  exact ((continuousOn_id.mul (continuousOn_clippedCdf hab hcont)).add hM1_cont).congr
    fun _ hr ↦ clippedMean_eq_add hcont hr

private lemma continuousOn_clippedStd {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) : ContinuousOn (clippedStd φ a b) (Set.Icc a b) := by
  have hM2_cont : ContinuousOn (clippedUpperM2 φ b) (Set.Icc a b) := by
    have hint : IntegrableOn (fun x ↦ x ^ 2 * φ x) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact (((continuous_id.pow 2).continuousOn).mul hcont).integrableOn_Icc
    rw [← Set.uIcc_of_le hab]; exact intervalIntegral.continuousOn_primitive_interval_left hint
  exact (((continuousOn_id.pow 2).mul (continuousOn_clippedCdf hab hcont) |>.add hM2_cont).sub
    ((continuousOn_clippedMean hab hcont).pow 2)).congr (fun _ hr ↦ clippedVar_eq_sub hcont hr)
    |>.sqrt

private lemma continuousOn_scalarReliabilityCost (α : ℝ) {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) :
    ContinuousOn (scalarReliabilityCost α φ a b) (Set.Icc a b) :=
  ((continuousOn_const.mul (continuousOn_clippedMean hab hcont)).add
    (continuousOn_const.mul (continuousOn_clippedStd hab hcont))).congr
    fun _ _ ↦ scalarReliabilityCost_def _ _ _ _ _

private lemma strictMonoOn_clippedSlopeRatio {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x)
    (hint1 : ∫ x in a..b, φ x = 1) :
    StrictMonoOn (fun r ↦ (r - clippedMean φ a b r) / clippedStd φ a b r) (Set.Ico a b) := by
  let g : ℝ → ℝ := fun r ↦ (r - clippedMean φ a b r) / clippedStd φ a b r
  have hg_cont : ContinuousOn g (Set.Ico a b) :=
    (continuousOn_id.sub ((continuousOn_clippedMean hab.le hcont).mono
      Set.Ico_subset_Icc_self)).div ((continuousOn_clippedStd hab.le hcont).mono
      Set.Ico_subset_Icc_self) fun r hr ↦
      (Real.sqrt_pos.mpr (clippedVar_pos_of_Ico hcont hpos hint1 hr)).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ico a b) hg_cont fun r hr ↦ ?_
  rw [interior_Ico] at hr
  have hvar_pos := clippedVar_pos_of_Ico hcont hpos hint1 (Set.Ioo_subset_Ico_self hr)
  have hstd_pos : 0 < clippedStd φ a b r := Real.sqrt_pos.mpr hvar_pos
  have hg_deriv : HasDerivAt g
      (((1 - clippedCdf φ a r) * clippedStd φ a b r -
        (r - clippedMean φ a b r) *
          (((r - clippedMean φ a b r) * clippedCdf φ a r) / clippedStd φ a b r)) /
        clippedStd φ a b r ^ 2) r :=
    ((hasDerivAt_id' r).fun_sub (hasDerivAt_clippedMean hcont hr)).fun_div
      (hasDerivAt_clippedStd_of_Ioo hcont hr hstd_pos) hstd_pos.ne'
  rw [hg_deriv.deriv]
  have hnum_eq : ((1 - clippedCdf φ a r) * clippedStd φ a b r -
      (r - clippedMean φ a b r) *
        (((r - clippedMean φ a b r) * clippedCdf φ a r) / clippedStd φ a b r)) =
      ((1 - clippedCdf φ a r) * clippedVar φ a b r -
        clippedCdf φ a r * (r - clippedMean φ a b r) ^ 2) / clippedStd φ a b r := by
    have hsq : clippedStd φ a b r ^ 2 = clippedVar φ a b r := by
      rw [clippedStd_def, Real.sq_sqrt hvar_pos.le]
    field_simp [hstd_pos.ne']; rw [hsq]
  rw [hnum_eq]
  exact div_pos (div_pos (strict_cauchy_schwarz_clipped hcont hpos hint1 hr) hstd_pos)
    (sq_pos_of_pos hstd_pos)

private lemma tendsto_clippedSlopeRatio_left_b {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x)
    (hint1 : ∫ x in a..b, φ x = 1) :
    Tendsto (fun r ↦ (r - clippedMean φ a b r) / clippedStd φ a b r) (𝓝[<] b) (𝓝 0) := by
  have hP_cont := continuousOn_clippedCdf hab.le hcont
  have hPb : clippedCdf φ a b = 1 := by simpa only [clippedCdf_def] using hint1
  have hP_tend : Tendsto (clippedCdf φ a) (𝓝[<] b) (𝓝 1) := by
    rw [← hPb]
    exact (hP_cont b (Set.right_mem_Icc.mpr hab.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hab) Set.Ioo_subset_Icc_self))
  have hbound_tend : Tendsto (fun r ↦ Real.sqrt ((1 - clippedCdf φ a r) / clippedCdf φ a r))
      (𝓝[<] b) (𝓝 0) := by
    have h0 : Real.sqrt ((1 - (1 : ℝ)) / 1) = 0 := by norm_num
    have hc : ContinuousAt (fun x : ℝ ↦ Real.sqrt ((1 - x) / x)) 1 := by
      fun_prop (disch := norm_num)
    simpa only [Function.comp_def, h0] using hc.tendsto.comp hP_tend
  have hbound_neg : Tendsto (fun r ↦ -Real.sqrt ((1 - clippedCdf φ a r) / clippedCdf φ a r))
      (𝓝[<] b) (𝓝 0) := by simpa only [neg_zero] using hbound_tend.neg
  have hle_abs : ∀ᶠ r in 𝓝[<] b, |(r - clippedMean φ a b r) / clippedStd φ a b r| ≤
      Real.sqrt ((1 - clippedCdf φ a r) / clippedCdf φ a r) := by
    filter_upwards [Ioo_mem_nhdsLT hab] with r hr
    have hvar_pos := clippedVar_pos_of_Ico hcont hpos hint1 (Set.Ioo_subset_Ico_self hr)
    have hP_pos := clippedCdf_pos_of_Ioc hcont hpos (Set.Ioo_subset_Ioc_self hr)
    have hcs := strict_cauchy_schwarz_clipped hcont hpos hint1 hr
    have hsq_le : ((r - clippedMean φ a b r) / clippedStd φ a b r) ^ 2 ≤
        (1 - clippedCdf φ a r) / clippedCdf φ a r := by
      have h1 : clippedCdf φ a r * (r - clippedMean φ a b r) ^ 2 ≤
          (1 - clippedCdf φ a r) * clippedVar φ a b r := by linarith
      rw [div_pow, clippedStd_def, Real.sq_sqrt hvar_pos.le, div_le_div_iff₀ hvar_pos hP_pos]
      linarith
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound_neg hbound_tend
    (hle_abs.mono fun _ h ↦ (abs_le.mp h).1) (hle_abs.mono fun _ h ↦ (abs_le.mp h).2)

/-- **Corollary 3.3**:
for a continuous strictly positive PDF `φ` on `(a, b)` integrating to `1` on `[a, b]` (`a < b`),
whenever `0 < α < criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a)`, there exists a
unique `rStar ∈ Set.Ioo a b` where `deriv (scalarReliabilityCost α φ a b) rStar = 0` and
`rStar` minimizes `scalarReliabilityCost α φ a b` on `Set.Icc a b`. -/
theorem existsUnique_deriv_scalarReliabilityCost_eq_zero_Ioo {φ : ℝ → ℝ} {a b α : ℝ}
    (hab : a < b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Ioo a b, 0 < φ x) (hint1 : ∫ x in a..b, φ x = 1)
    (hα0 : 0 < α) (hα_crit : α < criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a)) :
    ∃! rStar : ℝ, rStar ∈ Set.Ioo a b ∧ deriv (scalarReliabilityCost α φ a b) rStar = 0 ∧
      (∀ r ∈ Set.Icc a b,
        scalarReliabilityCost α φ a b rStar ≤ scalarReliabilityCost α φ a b r) := by
  have hvar_a := clippedVar_pos_of_Ico hcont hpos hint1 (Set.left_mem_Ico.mpr hab)
  have hstd_a : 0 < clippedStd φ a b a := Real.sqrt_pos.mpr hvar_a
  have hmean_a_gt : a < clippedMean φ a b a := by
    have hsub := clippedMean_sub_self_eq hcont hint1 (Set.left_mem_Icc.mpr hab.le)
    have hint : IntervalIntegrable (fun x ↦ (x - a) * φ x) volume a b :=
      ((continuous_id.continuousOn.sub (continuousOn_const (c := a))).mul
        hcont).intervalIntegrable_of_Icc hab.le
    have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun x hx ↦ mul_pos (sub_pos.mpr hx.1) (hpos x hx)) hab
    linarith
  have hcrit_lt_one : criticalAlpha a (clippedMean φ a b a) (clippedStd φ a b a) < 1 := by
    rw [criticalAlpha_def, div_lt_one (by linarith)]; linarith
  have hα1 : α < 1 := hα_crit.trans hcrit_lt_one
  let h : ℝ → ℝ := fun r ↦ α + (1 - α) * ((r - clippedMean φ a b r) / clippedStd φ a b r)
  have h_eq_deriv : ∀ r ∈ Set.Ioo a b,
      deriv (scalarReliabilityCost α φ a b) r = clippedCdf φ a r * h r := by
    intro r hr
    have hstd_r : 0 < clippedStd φ a b r :=
      Real.sqrt_pos.mpr (clippedVar_pos_of_Ico hcont hpos hint1 (Set.Ioo_subset_Ico_self hr))
    rw [(hasDerivAt_scalarReliabilityCost α hcont hr hstd_r).deriv]; simp only [h]; ring
  have h_strictMono : StrictMonoOn h (Set.Ico a b) := fun x hx y hy hxy ↦ by
    simp only [h]
    have hg := strictMonoOn_clippedSlopeRatio hab hcont hpos hint1 hx hy hxy
    nlinarith
  have h_cont : ContinuousOn h (Set.Ico a b) :=
    continuousOn_const.add (continuousOn_const.mul ((continuousOn_id.sub
      ((continuousOn_clippedMean hab.le hcont).mono Set.Ico_subset_Icc_self)).div
      ((continuousOn_clippedStd hab.le hcont).mono Set.Ico_subset_Icc_self) fun r hr ↦
      (Real.sqrt_pos.mpr (clippedVar_pos_of_Ico hcont hpos hint1 hr)).ne'))
  have ha_neg : h a < 0 := by
    have hlt := (lt_criticalAlpha_iff (by linarith) hstd_a).mp hα_crit
    simp only [h]
    have hdiv : α * clippedStd φ a b a + (1 - α) * (a - clippedMean φ a b a) < 0 := by linarith
    have heq : α + (1 - α) * ((a - clippedMean φ a b a) / clippedStd φ a b a) =
        (α * clippedStd φ a b a + (1 - α) * (a - clippedMean φ a b a)) / clippedStd φ a b a := by
      field_simp [hstd_a.ne']
    rw [heq]; exact div_neg_of_neg_of_pos hdiv hstd_a
  have hb_tend : Tendsto h (𝓝[<] b) (𝓝 α) := by
    have h0 := tendsto_clippedSlopeRatio_left_b hab hcont hpos hint1
    simpa only [h, mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul h0) :
        Tendsto h (𝓝[<] b) (𝓝 (α + (1 - α) * 0)))
  obtain ⟨c, hc_pos, hcIoo⟩ :=
    ((hb_tend.eventually (Ioi_mem_nhds hα0)).and (Ioo_mem_nhdsLT hab)).exists
  obtain ⟨rStar, hrStar_mem, hrStar_eq⟩ := intermediate_value_Icc hcIoo.1.le
    (h_cont.mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hcIoo.2⟩) ⟨ha_neg.le, hc_pos.le⟩
  have hrStar_gt_a : a < rStar := by
    rcases eq_or_lt_of_le hrStar_mem.1 with h' | hlt
    · exfalso; rw [h', hrStar_eq] at ha_neg; exact lt_irrefl 0 ha_neg
    · exact hlt
  have hrStar_Ioo : rStar ∈ Set.Ioo a b := ⟨hrStar_gt_a, hrStar_mem.2.trans_lt hcIoo.2⟩
  have hJ_cont := continuousOn_scalarReliabilityCost α hab.le hcont
  have hJ_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (scalarReliabilityCost α φ a b) x :=
    fun x hx ↦ (hasDerivAt_scalarReliabilityCost α hcont hx (Real.sqrt_pos.mpr
      (clippedVar_pos_of_Ico hcont hpos hint1 (Set.Ioo_subset_Ico_self hx)))).differentiableAt
  have hJ_min : ∀ r ∈ Set.Icc a b,
      scalarReliabilityCost α φ a b rStar ≤ scalarReliabilityCost α φ a b r := by
    intro r hr
    rcases le_total r rStar with hle | hge
    · refine antitoneOn_of_deriv_nonpos (convex_Icc a rStar)
          (hJ_cont.mono (Set.Icc_subset_Icc_right hrStar_Ioo.2.le)) ?_ ?_
          ⟨hr.1, hle⟩ (Set.right_mem_Icc.mpr hrStar_Ioo.1.le) hle
      · intro x hx
        have hx' : x ∈ Set.Ioo a rStar := by rwa [interior_Icc] at hx
        exact (hJ_diff x ⟨hx'.1, hx'.2.trans hrStar_Ioo.2⟩).differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo a rStar := by rwa [interior_Icc] at hx
        have hxIoo : x ∈ Set.Ioo a b := ⟨hx'.1, hx'.2.trans hrStar_Ioo.2⟩
        rw [h_eq_deriv x hxIoo]
        have hP := clippedCdf_pos_of_Ioc hcont hpos (Set.Ioo_subset_Ioc_self hxIoo)
        have hhr := h_strictMono (Set.Ioo_subset_Ico_self hxIoo)
          (Set.Ioo_subset_Ico_self hrStar_Ioo) hx'.2
        rw [hrStar_eq] at hhr; exact (mul_neg_of_pos_of_neg hP hhr).le
    · refine monotoneOn_of_deriv_nonneg (convex_Icc rStar b)
          (hJ_cont.mono (Set.Icc_subset_Icc_left hrStar_Ioo.1.le)) ?_ ?_
          (Set.left_mem_Icc.mpr hrStar_Ioo.2.le) ⟨hge, hr.2⟩ hge
      · intro x hx
        have hx' : x ∈ Set.Ioo rStar b := by rwa [interior_Icc] at hx
        exact (hJ_diff x ⟨hrStar_Ioo.1.trans hx'.1, hx'.2⟩).differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ioo rStar b := by rwa [interior_Icc] at hx
        have hxIoo : x ∈ Set.Ioo a b := ⟨hrStar_Ioo.1.trans hx'.1, hx'.2⟩
        rw [h_eq_deriv x hxIoo]
        have hP := clippedCdf_pos_of_Ioc hcont hpos (Set.Ioo_subset_Ioc_self hxIoo)
        have hhr := h_strictMono (Set.Ioo_subset_Ico_self hrStar_Ioo)
          (Set.Ioo_subset_Ico_self hxIoo) hx'.1
        rw [hrStar_eq] at hhr; exact (mul_pos hP hhr).le
  have hJ'_rStar : deriv (scalarReliabilityCost α φ a b) rStar = 0 := by
    rw [h_eq_deriv rStar hrStar_Ioo, hrStar_eq, mul_zero]
  refine ⟨rStar, ⟨hrStar_Ioo, hJ'_rStar, hJ_min⟩, fun r' hr' ↦ ?_⟩
  rcases lt_trichotomy r' rStar with hlt | rfl | hgt
  · have hP_pos := clippedCdf_pos_of_Ioc hcont hpos (Set.Ioo_subset_Ioc_self hr'.1)
    have hhr' := h_strictMono (Set.Ioo_subset_Ico_self hr'.1)
      (Set.Ioo_subset_Ico_self hrStar_Ioo) hlt
    rw [hrStar_eq] at hhr'
    exact absurd hr'.2.1 (by rw [h_eq_deriv r' hr'.1]; exact (mul_neg_of_pos_of_neg hP_pos hhr').ne)
  · rfl
  · have hP_pos := clippedCdf_pos_of_Ioc hcont hpos (Set.Ioo_subset_Ioc_self hr'.1)
    have hhr' := h_strictMono (Set.Ioo_subset_Ico_self hrStar_Ioo)
      (Set.Ioo_subset_Ico_self hr'.1) hgt
    rw [hrStar_eq] at hhr'
    exact absurd hr'.2.1 (by rw [h_eq_deriv r' hr'.1]; exact (mul_pos hP_pos hhr').ne')

/-- Compiling uniform-density counterexample to unconditional interior root existence in
Corollary 3.3: on `Uniform([0, 1])` at `α = 3/4`,
`deriv (scalarReliabilityCost (3/4) (fun _ ↦ 1) 0 1) r > 0` on `(0, 1)` while it vanishes on
`(-∞, 0)`. -/
theorem not_exists_deriv_scalarReliabilityCost_eq_zero_Ioo_uniform :
    let φ : ℝ → ℝ := fun _ ↦ 1
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (scalarReliabilityCost (3 / 4) φ 0 1) r) ∧
    (∀ r : ℝ, r < 0 → deriv (scalarReliabilityCost (3 / 4) φ 0 1) r = 0) := by
  intro φ
  have hcont : ContinuousOn φ (Set.Icc 0 1) := continuousOn_const
  have hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < φ x := fun _ _ ↦ zero_lt_one
  have hint1 : ∫ x in (0 : ℝ)..1, φ x = 1 := by simp [φ]
  constructor
  · intro r hr
    have hvar_pos := clippedVar_pos_of_Ico hcont hpos hint1 (Set.Ioo_subset_Ico_self hr)
    have hstd_pos : 0 < clippedStd φ 0 1 r := Real.sqrt_pos.mpr hvar_pos
    rw [(hasDerivAt_scalarReliabilityCost (3 / 4) hcont hr hstd_pos).deriv]
    have hrIcc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
    have hmean_val : clippedMean φ 0 1 r = (1 + r ^ 2) / 2 := by
      simpa only [φ] using clippedMean_uniform hrIcc
    have hvar_val : clippedVar φ 0 1 r = r ^ 3 * (2 / 3) - r ^ 4 / 4 - r ^ 2 / 2 + 1 / 12 := by
      simpa only [φ] using clippedVar_uniform hrIcc
    rw [show clippedCdf φ 0 r = r from clippedCdf_uniform r, hmean_val]
    have hnum_pos :
        0 < (3 / 4 : ℝ) * clippedStd φ 0 1 r + (1 - 3 / 4) * (r - (1 + r ^ 2) / 2) := by
      have hsub_pos : 0 < (1 + r ^ 2) / 2 - r := by
        rw [show (1 + r ^ 2) / 2 - r = (1 - r) ^ 2 / 2 by ring]
        exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne')) (by norm_num)
      have hsq_lt : ((1 - 3 / 4 : ℝ) * ((1 + r ^ 2) / 2 - r)) ^ 2 <
          ((3 / 4 : ℝ) * clippedStd φ 0 1 r) ^ 2 := by
        have hdiff : ((3 / 4 : ℝ) ^ 2) * (r ^ 3 * (2 / 3) - r ^ 4 / 4 - r ^ 2 / 2 + 1 / 12) -
            ((1 - 3 / 4 : ℝ) * ((1 + r ^ 2) / 2 - r)) ^ 2 =
            ((1 - r) ^ 3 * (5 * r + 1)) / 32 := by ring
        have h1r : 0 < 1 - r := sub_pos.mpr hr.2
        have h5r : 0 < 5 * r + 1 := by linarith [hr.1]
        have hpos_rhs : 0 < ((1 - r) ^ 3 * (5 * r + 1)) / 32 := by positivity
        rw [mul_pow, mul_pow, clippedStd_def, Real.sq_sqrt hvar_pos.le, hvar_val]
        calc ((1 - 3 / 4 : ℝ) ^ 2) * ((1 + r ^ 2) / 2 - r) ^ 2
            = ((1 - 3 / 4 : ℝ) * ((1 + r ^ 2) / 2 - r)) ^ 2 := by ring
          _ = ((3 / 4 : ℝ) ^ 2) * (r ^ 3 * (2 / 3) - r ^ 4 / 4 - r ^ 2 / 2 + 1 / 12) -
              ((1 - r) ^ 3 * (5 * r + 1)) / 32 := by linarith
          _ < ((3 / 4 : ℝ) ^ 2) * (r ^ 3 * (2 / 3) - r ^ 4 / 4 - r ^ 2 / 2 + 1 / 12) := by
              linarith
      have hlt : (1 - 3 / 4 : ℝ) * ((1 + r ^ 2) / 2 - r) < (3 / 4 : ℝ) * clippedStd φ 0 1 r := by
        nlinarith [mul_pos (show (0 : ℝ) < 1 - 3 / 4 by norm_num) hsub_pos,
          mul_pos (show (0 : ℝ) < 3 / 4 by norm_num) hstd_pos]
      linarith
    have hrew : (3 / 4 : ℝ) * r + (1 - 3 / 4) * ((r - (1 + r ^ 2) / 2) * r) / clippedStd φ 0 1 r =
        r * ((3 / 4 : ℝ) * clippedStd φ 0 1 r + (1 - 3 / 4) * (r - (1 + r ^ 2) / 2)) /
          clippedStd φ 0 1 r := by field_simp [hstd_pos.ne']
    rw [hrew]; exact div_pos (mul_pos hr.1 hnum_pos) hstd_pos
  · intro r hr
    have hconst : (scalarReliabilityCost (3 / 4) φ 0 1) =ᶠ[𝓝 r]
        fun _ ↦ scalarReliabilityCost (3 / 4) φ 0 1 0 := by
      filter_upwards [Iio_mem_nhds hr] with u hu
      have hmean_u : clippedMean φ 0 1 u = clippedMean φ 0 1 0 := by
        rw [clippedMean_def, clippedMean_def]
        exact intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hx
          rw [max_eq_left (hu.le.trans hx.1), max_eq_left hx.1]
      have hvar_u : clippedVar φ 0 1 u = clippedVar φ 0 1 0 := by
        rw [clippedVar_def, clippedVar_def, hmean_u]
        exact congrArg (· - _) (intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hx
          rw [max_eq_left (hu.le.trans hx.1), max_eq_left hx.1])
      rw [scalarReliabilityCost_def, scalarReliabilityCost_def, clippedStd_def, clippedStd_def,
        hmean_u, hvar_u]
    exact (hasDerivAt_const r (scalarReliabilityCost (3 / 4) φ 0 1 0) |>.congr_of_eventuallyEq
      hconst).deriv

end CriticalAlphaAndVariationalOptimality

end Papers.arxiv_2505_08059

end
