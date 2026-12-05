module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Chandra, Mohit Tawarmalani,
   "Minimizing risk measures with applications in network traffic engineering", arXiv:2511.23175
   (v1), https://arxiv.org/abs/2511.23175. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Range-Quantile Expectation $\mathbb{E}_{\alpha - \gamma}$, Integrated Quantile Functions, and
Left-Limit Convergence to $\mathrm{VaR}_\gamma$

This module formalizes Section 2 and Section 2.1 (continuous / measure-level theory) of Chandra and
Tawarmalani (`arXiv:2511.23175v1`, `Manuscript.tex`), built on
canonical `TauCeti.Probability.Quantile` (`Measure.quantile`, `cdf`) and
`PaperLib.Probability.Decision.RiskMeasure` (`valueAtRisk`, `expectedShortfall`):

- `rangeExpectation` and `rvRangeExpectation`: the $\alpha\text{--}\gamma$ expectation
  $\mathbb{E}_{\alpha - \gamma}[\mu] = (\gamma - \alpha)^{-1} \int_{\alpha}^{\gamma} F^{-1}(p)\,dp$,
  its relation to `expectedShortfall`, and the repaired signed piecewise form.
- `paperPiecewiseE1` and `paperPiecewiseE`: verbatim formalizations of the source's piecewise
  formulas `(2)` and `(3)`, with compiling counterexamples at `Measure.dirac (-1)`.
- `integratedDist`, `iqfFenchel`, and `paperIqf`: the integrated distribution function $J(t)$,
  Fenchel-conjugate integrated quantile function $K(p)$, and zero-anchored integral $I(p)$,
  proving Gushchin's identity $K(p) = \int_{\mathrm{cdf}\,\mu\,0}^{p} \mu.\mathrm{quantile}(s)\,ds$,
  convexity of $K$ on $[0, 1]$, the exact slope formula, supporting subgradients, derivatives at
  continuity points, and a `Measure.dirac (-1)` counterexample showing $0$ need not be a zero of
  $K$.
- `valueAtRisk_le_rangeExpectation`, `rangeExpectation_le_valueAtRisk`, and
  `tendsto_rangeExpectation_nhdsLT`: the quantile sandwich bounds and Proposition 1 convergence
  $\lim_{\alpha \uparrow \gamma} \mathbb{E}_{\alpha - \gamma} = \mathrm{VaR}_\gamma$ for
  $\gamma \in (0, 1)$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23175».rangeExpectation`, `rvRangeExpectation`, `paperPiecewiseE1`,
  `paperPiecewiseE`: $\alpha\text{--}\gamma$ expectation and verbatim source equations.
* `Papers.«arxiv-2511.23175».integratedDist`, `iqfFenchel`, `paperIqf`,
  `iqfFenchel_eq_intervalIntegral`, `slope_iqfFenchel_eq_rangeExpectation`, `convexOn_iqfFenchel`,
  `subgradient_iqfFenchel`, `hasDerivAt_iqfFenchel`: integrated quantile theory.
* `Papers.«arxiv-2511.23175».tendsto_rangeExpectation_nhdsLT`:
  Proposition 1 for $\gamma \in (0, 1)$.

## Source correspondence

* `\label{eq:F_inverse}`, `\label{eq:traditional_var_def}`: `ProbabilityTheory.valueAtRisk`.
* `\label{eq:E_a_1_cont}`, `\label{eq:E_a_g_cont}`, `\label{fig:exp_2}`: `paperPiecewiseE1`,
  `paperPiecewiseE`, `rangeExpectation`, `rangeExpectation_eq_signed_piecewise`.
* `\label{def_IQF}`: `integratedDist`, `iqfFenchel`, `paperIqf`, `iqfFenchel_eq_intervalIntegral`,
  `slope_iqfFenchel_eq_rangeExpectation`, `subgradient_iqfFenchel`, `hasDerivAt_iqfFenchel`.
* `\label{proposition_Min_var_relation}` and following Remark: `valueAtRisk_le_rangeExpectation`,
  `rangeExpectation_le_valueAtRisk`, `tendsto_rangeExpectation_nhdsLT`,
  `rangeExpectation_mono_left`.

## Formalization notes

* Equations `(2)`–`(3)` (`\label{eq:E_a_1_cont}`, `\label{eq:E_a_g_cont}`) and Figure 1
  (`\label{fig:exp_2}`) negate the integral over quantiles $\le 0$: at `Measure.dirac (-1)` with
  $\alpha = 0, \gamma = 1/2$, `paperPiecewiseE` yields $+1 > -1 = \mathrm{VaR}_{1/2}$.
* Definition 1 (`\label{def_IQF}`, line 473) claims $\widetilde{p} = 0$ is unconditionally a zero of
  $\sup_t (tp - J(t))$, giving $K(p') = \int_0^{p'} F^{-1}(s)\,ds$; at `Measure.dirac (-1)`,
  $K(0) = 1 \ne 0$ and $K(1/2) = 1/2 \ne -1/2$. The shifted identity
  $K(p) = \int_{\mathrm{cdf}\,\mu\,0}^p F^{-1}(s)\,ds$ holds in general (and equals $\int_0^p$ when
  $\mathbb{T} \ge 0$ a.s.), leaving the slope identity unaffected.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_23175

/-! ### Range-quantile expectation and piecewise formulas -/

section RangeExpectationDefs

/-- The **$\alpha\text{--}\gamma$ expectation** (range-quantile expectation) of a Borel
distribution `μ` on `ℝ` between probability levels `α` and `γ`:
`(\gamma - \alpha)⁻¹ * \int_{u \in (\alpha, \gamma)} \mu.\mathrm{quantile}(u)\,du`. -/
noncomputable def rangeExpectation (μ : Measure ℝ) (α γ : ℝ) : ℝ :=
  (γ - α)⁻¹ * ∫ u in Set.Ioo α γ, μ.quantile u

/-- Unfolding identity for `rangeExpectation`. -/
lemma rangeExpectation_def (μ : Measure ℝ) (α γ : ℝ) :
    rangeExpectation μ α γ = (γ - α)⁻¹ * ∫ u in Set.Ioo α γ, μ.quantile u :=
  rfl

/-- Pointwise evaluation of `rangeExpectation`. -/
@[simp, grind =] lemma rangeExpectation_apply (μ : Measure ℝ) (α γ : ℝ) :
    rangeExpectation μ α γ = (γ - α)⁻¹ * ∫ u in Set.Ioo α γ, μ.quantile u :=
  rfl

/-- Random-variable **$\alpha\text{--}\gamma$ expectation** of `X : Ω → ℝ` under `P`. -/
noncomputable def rvRangeExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α γ : ℝ) (X : Ω → ℝ) : ℝ :=
  rangeExpectation (P.map X) α γ

/-- Unfolding identity for `rvRangeExpectation`. -/
lemma rvRangeExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α γ : ℝ) (X : Ω → ℝ) :
    rvRangeExpectation P α γ X = rangeExpectation (P.map X) α γ :=
  rfl

/-- Pointwise evaluation of `rvRangeExpectation`. -/
@[simp, grind =] lemma rvRangeExpectation_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (α γ : ℝ) (X : Ω → ℝ) :
    rvRangeExpectation P α γ X = rangeExpectation (P.map X) α γ :=
  rfl

/-- Threshold `p' = sup {p ∈ [0, 1] | F⁻¹(p) ≤ 0}` used in the piecewise quantile integral
formulas. -/
noncomputable def paperCutoff (μ : Measure ℝ) : ℝ :=
  sSup {p ∈ Set.Icc (0 : ℝ) 1 | μ.quantile p ≤ 0}

/-- Unfolding identity for `paperCutoff`. -/
lemma paperCutoff_def (μ : Measure ℝ) :
    paperCutoff μ = sSup {p ∈ Set.Icc (0 : ℝ) 1 | μ.quantile p ≤ 0} :=
  rfl

/-- Piecewise quantile integral formula for $\mathbb{E}_{\alpha - 1}$ that negates the integral
over quantiles below `paperCutoff μ`. -/
noncomputable def paperPiecewiseE1 (μ : Measure ℝ) (α : ℝ) : ℝ :=
  let p' := paperCutoff μ
  if p' ≤ α then (1 - α)⁻¹ * ∫ p in Set.Ioo α 1, μ.quantile p
  else (1 - α)⁻¹ * ((∫ p in Set.Ioo p' 1, μ.quantile p) - ∫ p in Set.Ioo α p', μ.quantile p)

/-- Unfolding identity for `paperPiecewiseE1`. -/
lemma paperPiecewiseE1_def (μ : Measure ℝ) (α : ℝ) :
    paperPiecewiseE1 μ α =
      let p' := paperCutoff μ
      if p' ≤ α then (1 - α)⁻¹ * ∫ p in Set.Ioo α 1, μ.quantile p
      else
        (1 - α)⁻¹ * ((∫ p in Set.Ioo p' 1, μ.quantile p) - ∫ p in Set.Ioo α p', μ.quantile p) :=
  rfl

/-- Piecewise quantile integral formula for $\mathbb{E}_{\alpha - \gamma}$ that negates the
integral over quantiles below `paperCutoff μ`. -/
noncomputable def paperPiecewiseE (μ : Measure ℝ) (α γ : ℝ) : ℝ :=
  let p' := paperCutoff μ
  if p' ≤ α then (γ - α)⁻¹ * ∫ p in Set.Ioo α γ, μ.quantile p
  else if p' ≤ γ then
    (γ - α)⁻¹ * ((∫ p in Set.Ioo p' γ, μ.quantile p) - ∫ p in Set.Ioo α p', μ.quantile p)
  else (γ - α)⁻¹ * (-∫ p in Set.Ioo α γ, μ.quantile p)

/-- Unfolding identity for `paperPiecewiseE`. -/
lemma paperPiecewiseE_def (μ : Measure ℝ) (α γ : ℝ) :
    paperPiecewiseE μ α γ =
      let p' := paperCutoff μ
      if p' ≤ α then (γ - α)⁻¹ * ∫ p in Set.Ioo α γ, μ.quantile p
      else if p' ≤ γ then
        (γ - α)⁻¹ * ((∫ p in Set.Ioo p' γ, μ.quantile p) - ∫ p in Set.Ioo α p', μ.quantile p)
      else (γ - α)⁻¹ * (-∫ p in Set.Ioo α γ, μ.quantile p) :=
  rfl

end RangeExpectationDefs

section RangeExpectationCalculus

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IntegrableOn f (Set.Ioo a b)) :
    (∫ s in Set.Ioo a b, f s) = (∫ s in Set.Ioo a c, f s) + ∫ s in Set.Ioo c b, f s := by
  rcases hac.eq_or_lt with rfl | hac_lt
  · simp
  rcases hcb.eq_or_lt with rfl | hcb_lt
  · simp
  have hsub : Set.Ioo a b \ {c} = Set.Ioo a c ∪ Set.Ioo c b := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hu1, hlt⟩
      · exact Or.inr ⟨hgt, hu2⟩
    · rintro (⟨hu1, hu2⟩ | ⟨hu1, hu2⟩)
      · exact ⟨⟨hu1, hu2.trans hcb_lt⟩, hu2.ne⟩
      · exact ⟨⟨hac_lt.trans hu1, hu2⟩, hu1.ne'⟩
  have hunion : Set.Ioo a c ∪ Set.Ioo c b =ᵐ[volume] Set.Ioo a b := by
    rw [← hsub]
    exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton c))
  rw [← setIntegral_congr_set hunion, setIntegral_union
    (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (Set.mem_Ioo.mp h₁).2.not_gt (Set.mem_Ioo.mp h₂).1)
    measurableSet_Ioo (hf.mono_set (Set.Ioo_subset_Ioo_right hcb))
    (hf.mono_set (Set.Ioo_subset_Ioo_left hac))]

private lemma integrableOn_quantile_Ioo_subset {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IntegrableOn μ.quantile (Set.Ioo a b) :=
  ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set (Set.Ioo_subset_Ioo ha hb)

private lemma intervalIntegrable_quantile_of_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable μ.quantile volume a b := by
  have hIoo : IntervalIntegrable μ.quantile volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (Measure.integrableOn_quantile_iff μ).mpr hμ
  have h01 : Set.Icc (0 : ℝ) 1 = Set.uIcc 0 1 := (Set.uIcc_of_le zero_le_one).symm
  exact hIoo.mono_set (Set.uIcc_subset_uIcc (h01 ▸ ha) (h01 ▸ hb))

/-- At `γ = 1`, `rangeExpectation μ α 1` coincides with `expectedShortfall μ α`. -/
theorem rangeExpectation_one_eq_expectedShortfall (μ : Measure ℝ) (α : ℝ) :
    rangeExpectation μ α 1 = expectedShortfall μ α := by
  rw [rangeExpectation_apply, expectedShortfall_apply]

/-- Tail splitting identity: for probability levels `0 ≤ α < γ ≤ 1`,
`(\gamma - \alpha) \mathbb{E}_{\alpha - \gamma}[\mu]
  = (1 - \alpha)\,\mathrm{CVaR}_\alpha(\mu) - (1 - \gamma)\,\mathrm{CVaR}_\gamma(\mu)`. -/
theorem mul_rangeExpectation_eq_sub_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) :
    (γ - α) * rangeExpectation μ α γ =
      (1 - α) * expectedShortfall μ α - (1 - γ) * expectedShortfall μ γ := by
  have hδαγ : γ - α ≠ 0 := (sub_pos.mpr hαγ).ne'
  have hd1α : 1 - α ≠ 0 := (sub_pos.mpr (hαγ.trans_le hγ1)).ne'
  rw [rangeExpectation_apply, mul_inv_cancel_left₀ hδαγ]
  rw [expectedShortfall_apply, mul_inv_cancel_left₀ hd1α]
  rcases hγ1.eq_or_lt with rfl | hγ_lt
  · simp [expectedShortfall_apply]
  · have hd1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ_lt).ne'
    rw [expectedShortfall_apply, mul_inv_cancel_left₀ hd1γ]
    have hIoo := setIntegral_Ioo_split hαγ.le hγ_lt.le
      (integrableOn_quantile_Ioo_subset hμ hα0 le_rfl)
    linarith

/-- Dividing form of the tail splitting identity when `0 ≤ α < γ ≤ 1`. -/
theorem rangeExpectation_eq_diff_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) :
    rangeExpectation μ α γ =
      (γ - α)⁻¹ * ((1 - α) * expectedShortfall μ α - (1 - γ) * expectedShortfall μ γ) := by
  have h := mul_rangeExpectation_eq_sub_expectedShortfall hμ hα0 hαγ hγ1
  rw [← h, inv_mul_cancel_left₀ (sub_pos.mpr hαγ).ne']

/-- Repaired piecewise signed formula for `rangeExpectation μ α γ` across any threshold `c ∈ ℝ`:
`(γ - α)⁻¹ * (∫_{c}^{γ} F⁻¹ + ∫_{α}^{c} F⁻¹)` when `α < c ≤ γ`. -/
theorem rangeExpectation_eq_signed_piecewise {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α γ c : ℝ} (hα0 : 0 ≤ α) (hγ1 : γ ≤ 1) :
    rangeExpectation μ α γ =
      if c ≤ α then (γ - α)⁻¹ * ∫ p in Set.Ioo α γ, μ.quantile p
      else if c ≤ γ then
        (γ - α)⁻¹ * ((∫ p in Set.Ioo c γ, μ.quantile p) + ∫ p in Set.Ioo α c, μ.quantile p)
      else (γ - α)⁻¹ * ∫ p in Set.Ioo α γ, μ.quantile p := by
  split_ifs with h1 h2
  · rfl
  · have hαc : α < c := not_le.mp h1
    rw [rangeExpectation_apply,
      setIntegral_Ioo_split hαc.le h2 (integrableOn_quantile_Ioo_subset hμ hα0 hγ1)]
    ring
  · rfl

end RangeExpectationCalculus

/-! ### Integrated quantile function (IQF): Fenchel duality, convexity, and slope -/

section IntegratedQuantileFunction

/-- The **integrated distribution function** $J(t) = \int_0^t F(x)\,dx$ of a Borel measure `μ` on
`ℝ`. -/
noncomputable def integratedDist (μ : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, cdf μ x

/-- Unfolding identity for `integratedDist`. -/
lemma integratedDist_def (μ : Measure ℝ) (t : ℝ) :
    integratedDist μ t = ∫ x in (0 : ℝ)..t, cdf μ x :=
  rfl

/-- At `t = 0`, `integratedDist μ 0 = 0`. -/
@[simp] lemma integratedDist_zero (μ : Measure ℝ) : integratedDist μ 0 = 0 := by
  simp [integratedDist_def]

/-- Fenchel-conjugate **integrated quantile function**
$K(p) = \sup_{t \in \mathbb{R}} \{ t p - J(t) \}$. -/
noncomputable def iqfFenchel (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦ t * p - integratedDist μ t)

/-- Unfolding identity for `iqfFenchel`. -/
lemma iqfFenchel_def (μ : Measure ℝ) (p : ℝ) :
    iqfFenchel μ p = sSup (Set.range fun t : ℝ ↦ t * p - integratedDist μ t) :=
  rfl

/-- Zero-anchored quantile integral $I(p) = \int_0^p F^{-1}(s)\,ds$. -/
noncomputable def paperIqf (μ : Measure ℝ) (p : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..p, μ.quantile s

/-- Unfolding identity for `paperIqf`. -/
lemma paperIqf_def (μ : Measure ℝ) (p : ℝ) :
    paperIqf μ p = ∫ s in (0 : ℝ)..p, μ.quantile s :=
  rfl

private lemma cdf_eq_setIntegral_quantile_indicator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) :
    cdf μ x = ∫ s in Set.Ioo (0 : ℝ) 1, (if μ.quantile s ≤ x then (1 : ℝ) else 0) := by
  have hmeas : MeasurableSet (μ.quantile ⁻¹' Set.Iic x) :=
    (Measure.measurable_quantile μ) measurableSet_Iic
  have hind : (fun s : ℝ ↦ if μ.quantile s ≤ x then (1 : ℝ) else 0) =
      Set.indicator (μ.quantile ⁻¹' Set.Iic x) (fun _ ↦ (1 : ℝ)) := by
    ext s; by_cases h : μ.quantile s ≤ x <;> simp [h]
  rw [hind, setIntegral_indicator hmeas, setIntegral_one_eq_measureReal, Set.inter_comm,
    measureReal_def, ← Measure.restrict_apply hmeas,
    ← Measure.map_apply (Measure.measurable_quantile μ) measurableSet_Iic,
    Measure.map_quantile_volume_Ioo μ, ← ofReal_cdf μ x, ENNReal.toReal_ofReal (cdf_nonneg μ x)]

private lemma setIntegral_indicator_le_Ioc (a b q : ℝ) :
    (∫ x in Set.Ioc a b, (if q ≤ x then (1 : ℝ) else 0)) = b - min b (max a q) := by
  have hae : (fun x : ℝ ↦ if q ≤ x then (1 : ℝ) else 0) =ᵐ[volume]
      Set.indicator (Set.Ioi q) (fun _ ↦ (1 : ℝ)) := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_singleton q))
    by_contra hne
    apply hx
    simp only [Set.indicator_apply, Set.mem_Ioi]
    by_cases hq : q ≤ x
    · simp [hq, lt_of_le_of_ne hq (Ne.symm hne)]
    · simp [hq, show ¬ q < x from fun h ↦ hq h.le]
  have hinter : Set.Ioc a b ∩ Set.Ioi q = Set.Ioc (min b (max a q)) b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, min_lt_iff, max_lt_iff]
    constructor
    · rintro ⟨⟨hax, hxb⟩, hqx⟩
      exact ⟨Or.inr ⟨hax, hqx⟩, hxb⟩
    · rintro ⟨hmin, hxb⟩
      rcases hmin with hbx | ⟨hax, hqx⟩
      · exact absurd hbx hxb.not_gt
      · exact ⟨⟨hax, hxb⟩, hqx⟩
  have hle : min b (max a q) ≤ b := min_le_left _ _
  rw [integral_congr_ae (ae_restrict_of_ae hae), setIntegral_indicator measurableSet_Ioi,
    setIntegral_one_eq_measureReal, hinter, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

private lemma integrableOn_prod_indicator_quantile (μ : Measure ℝ) {a b : ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ if μ.quantile p.2 ≤ p.1 then (1 : ℝ) else 0)
      (Set.Ioc a b ×ˢ Set.Ioo (0 : ℝ) 1) (volume.prod volume) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ if μ.quantile p.2 ≤ p.1 then (1 : ℝ) else 0 := by
    have hset : MeasurableSet {p : ℝ × ℝ | μ.quantile p.2 ≤ p.1} :=
      measurableSet_le ((Measure.measurable_quantile μ).comp measurable_snd) measurable_fst
    exact Measurable.ite hset measurable_const measurable_const
  refine IntegrableOn.of_bound ?_ hm.aestronglyMeasurable 1 ?_
  · rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · filter_upwards with p
    split_ifs <;> norm_num

private lemma setIntegral_Ioc_cdf_eq_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} :
    (∫ x in Set.Ioc a b, cdf μ x) =
      ∫ s in Set.Ioo (0 : ℝ) 1, (b - min b (max a (μ.quantile s))) := by
  have hcongr : ∫ x in Set.Ioc a b, cdf μ x =
      ∫ x in Set.Ioc a b, ∫ s in Set.Ioo (0 : ℝ) 1,
        (if μ.quantile s ≤ x then (1 : ℝ) else 0) :=
    setIntegral_congr_fun measurableSet_Ioc fun x _ ↦
      cdf_eq_setIntegral_quantile_indicator μ x
  have hint : Integrable (Function.uncurry fun x s : ℝ ↦ if μ.quantile s ≤ x then (1 : ℝ) else 0)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact integrableOn_prod_indicator_quantile μ
  rw [hcongr, integral_integral_swap hint]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
    setIntegral_indicator_le_Ioc a b (μ.quantile s)

private lemma setIntegral_const_Ioo {a b c : ℝ} (hab : a ≤ b) :
    (∫ _ in Set.Ioo a b, c) = (b - a) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul]

/-- Fenchel-objective representation for `t ≥ 0`:
`t * p - J(t) = t * (p - F(0)) - ∫ s in Ioo (F(0)) 1, max (t - F⁻¹(s)) 0`. -/
private lemma fenchelTerm_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p t : ℝ} (ht : 0 ≤ t) :
    t * p - integratedDist μ t =
      t * (p - cdf μ 0) - ∫ s in Set.Ioo (cdf μ 0) 1, max (t - μ.quantile s) 0 := by
  set q₀ := cdf μ 0
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hint_fn : IntegrableOn (fun s ↦ t - min t (max 0 (μ.quantile s))) (Set.Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound ?_ ?_ t ?_
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    · exact (Measurable.const_sub (Measurable.min measurable_const
        (Measurable.max measurable_const (Measure.measurable_quantile μ))) t).aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      have hmin_nn : 0 ≤ min t (max 0 (μ.quantile s)) := le_min ht (le_max_left _ _)
      linarith
  have hJ : integratedDist μ t =
      t * q₀ + ∫ s in Set.Ioo q₀ 1, max (t - μ.quantile s) 0 := by
    rw [integratedDist_def, intervalIntegral.integral_of_le ht, setIntegral_Ioc_cdf_eq_quantile μ,
      setIntegral_Ioo_split hq₀.1 hq₀.2 hint_fn]
    have hleft : ∫ s in Set.Ioo 0 q₀, (t - min t (max 0 (μ.quantile s))) = t * q₀ := by
      have hcongr : ∫ s in Set.Ioo 0 q₀, (t - min t (max 0 (μ.quantile s))) =
          ∫ _ in Set.Ioo 0 q₀, t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hqs : μ.quantile s ≤ 0 :=
          (Measure.quantile_le_iff μ hs.1 (hs.2.trans_le hq₀.2)).mpr hs.2.le
        rw [max_eq_left hqs, min_eq_right ht, sub_zero]
      rw [hcongr, setIntegral_const_Ioo hq₀.1]
      ring
    have hright : ∫ s in Set.Ioo q₀ 1, (t - min t (max 0 (μ.quantile s))) =
        ∫ s in Set.Ioo q₀ 1, max (t - μ.quantile s) 0 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hqs : 0 < μ.quantile s :=
        (Measure.lt_quantile_iff μ (hq₀.1.trans_lt hs.1) hs.2).mpr hs.1
      rw [max_eq_right hqs.le]
      rcases le_total t (μ.quantile s) with hle | hle
      · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
      · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle)]
    rw [hleft, hright]
  rw [hJ]
  ring

/-- Fenchel-objective representation for `t ≤ 0`:
`t * p - J(t) = t * (p - F(0)) - ∫ s in Ioo 0 (F(0)), max (F⁻¹(s) - t) 0`. -/
private lemma fenchelTerm_of_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p t : ℝ} (ht : t ≤ 0) :
    t * p - integratedDist μ t =
      t * (p - cdf μ 0) - ∫ s in Set.Ioo (0 : ℝ) (cdf μ 0), max (μ.quantile s - t) 0 := by
  set q₀ := cdf μ 0
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hint_fn : IntegrableOn (fun s ↦ 0 - min 0 (max t (μ.quantile s))) (Set.Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound ?_ ?_ (-t) ?_
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    · exact (Measurable.const_sub (Measurable.min measurable_const
        (Measurable.max measurable_const (Measure.measurable_quantile μ))) 0).aestronglyMeasurable
    · filter_upwards with s
      have hle0 : min 0 (max t (μ.quantile s)) ≤ 0 := min_le_left _ _
      have hget : t ≤ min 0 (max t (μ.quantile s)) := le_min ht (le_max_left _ _)
      rw [zero_sub, Real.norm_eq_abs, abs_neg, abs_of_nonpos hle0]
      linarith
  have hJ : integratedDist μ t =
      t * q₀ + ∫ s in Set.Ioo 0 q₀, max (μ.quantile s - t) 0 := by
    rw [integratedDist_def, intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      setIntegral_Ioc_cdf_eq_quantile μ, setIntegral_Ioo_split hq₀.1 hq₀.2 hint_fn]
    have hright : ∫ s in Set.Ioo q₀ 1, (0 - min 0 (max t (μ.quantile s))) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hqs : 0 < μ.quantile s :=
        (Measure.lt_quantile_iff μ (hq₀.1.trans_lt hs.1) hs.2).mpr hs.1
      rw [max_eq_right (ht.trans hqs.le), min_eq_left hqs.le, sub_self]
    have hleft : ∫ s in Set.Ioo 0 q₀, (0 - min 0 (max t (μ.quantile s))) =
        -(t * q₀ + ∫ s in Set.Ioo 0 q₀, max (μ.quantile s - t) 0) := by
      have hint_q := ((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
        (Set.Ioo_subset_Ioo_right hq₀.2)
      have hint_c : IntegrableOn (fun _ : ℝ ↦ (-t)) (Set.Ioo (0 : ℝ) q₀) :=
        integrableOn_const (by simp)
      have hint_m : IntegrableOn (fun s ↦ max (μ.quantile s - t) 0) (Set.Ioo (0 : ℝ) q₀) :=
        (hint_q.sub (integrableOn_const (by simp))).pos_part
      have hcongr : ∫ s in Set.Ioo 0 q₀, (0 - min 0 (max t (μ.quantile s))) =
          ∫ s in Set.Ioo 0 q₀, ((-t) - max (μ.quantile s - t) 0) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hqs : μ.quantile s ≤ 0 :=
          (Measure.quantile_le_iff μ hs.1 (hs.2.trans_le hq₀.2)).mpr hs.2.le
        rcases le_total t (μ.quantile s) with hle | hle
        · rw [max_eq_right hle, min_eq_right hqs, max_eq_left (sub_nonneg.mpr hle)]
          ring
        · rw [max_eq_left hle, min_eq_right ht, max_eq_right (sub_nonpos.mpr hle)]
          ring
      rw [hcongr, integral_sub hint_c hint_m, setIntegral_const_Ioo hq₀.1, sub_zero]
      ring
    rw [hright, add_zero, hleft]
    ring
  rw [hJ]
  ring

private lemma fenchelTerm_le_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    t * p - integratedDist μ t ≤ ∫ s in (cdf μ 0)..p, μ.quantile s := by
  set q₀ := cdf μ 0
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hint_q := (Measure.integrableOn_quantile_iff μ).mpr hμ
  rcases le_total q₀ p with hqp | hpq
  · rw [intervalIntegral.integral_of_le hqp]
    have hI_eq : ∫ s in Set.Ioc q₀ p, μ.quantile s = ∫ s in Set.Ioo q₀ p, μ.quantile s :=
      integral_Ioc_eq_integral_Ioo
    rw [hI_eq]
    rcases le_total 0 t with ht | ht
    · rw [fenchelTerm_of_nonneg ht]
      have hint_sub : IntegrableOn (fun s ↦ max (t - μ.quantile s) 0) (Set.Ioo q₀ 1) :=
        ((integrableOn_const (by simp)).sub
          (hint_q.mono_set (Set.Ioo_subset_Ioo_left hq₀.1))).pos_part
      have hmono : ∫ s in Set.Ioo q₀ p, (t - μ.quantile s) ≤
          ∫ s in Set.Ioo q₀ 1, max (t - μ.quantile s) 0 := by
        have h1 : ∫ s in Set.Ioo q₀ p, (t - μ.quantile s) ≤
            ∫ s in Set.Ioo q₀ p, max (t - μ.quantile s) 0 :=
          setIntegral_mono_on
            ((integrableOn_const (by simp)).sub
              (hint_q.mono_set (Set.Ioo_subset_Ioo hq₀.1 hp.2)))
            (hint_sub.mono_set (Set.Ioo_subset_Ioo_right hp.2))
            measurableSet_Ioo fun _ _ ↦ le_max_left _ _
        have h2 : ∫ s in Set.Ioo q₀ p, max (t - μ.quantile s) 0 ≤
            ∫ s in Set.Ioo q₀ 1, max (t - μ.quantile s) 0 :=
          setIntegral_mono_set hint_sub (ae_of_all _ fun _ ↦ le_max_right _ _)
            (ae_of_all _ (Set.Ioo_subset_Ioo_right hp.2))
        exact h1.trans h2
      have hdiff : t * (p - q₀) - ∫ s in Set.Ioo q₀ p, μ.quantile s =
          ∫ s in Set.Ioo q₀ p, (t - μ.quantile s) := by
        rw [integral_sub (integrableOn_const (by simp))
          (hint_q.mono_set (Set.Ioo_subset_Ioo hq₀.1 hp.2)), setIntegral_const_Ioo hqp]
        ring
      linarith
    · rw [fenchelTerm_of_nonpos hμ ht]
      have h1 : t * (p - q₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr hqp)
      have h2 : 0 ≤ ∫ s in Set.Ioo q₀ p, μ.quantile s := by
        refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
        exact ((Measure.lt_quantile_iff μ (hq₀.1.trans_lt hs.1) (hs.2.trans_le hp.2)).mpr hs.1).le
      have h3 : 0 ≤ ∫ s in Set.Ioo 0 q₀, max (μ.quantile s - t) 0 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
      linarith
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hpq]
    have hI_eq : ∫ s in Set.Ioc p q₀, μ.quantile s = ∫ s in Set.Ioo p q₀, μ.quantile s :=
      integral_Ioc_eq_integral_Ioo
    rw [hI_eq]
    rcases le_total 0 t with ht | ht
    · rw [fenchelTerm_of_nonneg ht]
      have h1 : t * (p - q₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hpq)
      have h2 : ∫ s in Set.Ioo p q₀, μ.quantile s ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
        exact (Measure.quantile_le_iff μ (hp.1.trans_lt hs.1)
          (hs.2.trans_le hq₀.2)).mpr hs.2.le
      have h3 : 0 ≤ ∫ s in Set.Ioo q₀ 1, max (t - μ.quantile s) 0 :=
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
      linarith
    · rw [fenchelTerm_of_nonpos hμ ht]
      have hint_sub : IntegrableOn (fun s ↦ max (μ.quantile s - t) 0) (Set.Ioo 0 q₀) :=
        ((hint_q.mono_set (Set.Ioo_subset_Ioo_right hq₀.2)).sub
          (integrableOn_const (by simp))).pos_part
      have hmono : ∫ s in Set.Ioo p q₀, (μ.quantile s - t) ≤
          ∫ s in Set.Ioo 0 q₀, max (μ.quantile s - t) 0 := by
        have h1 : ∫ s in Set.Ioo p q₀, (μ.quantile s - t) ≤
            ∫ s in Set.Ioo p q₀, max (μ.quantile s - t) 0 :=
          setIntegral_mono_on
            ((hint_q.mono_set (Set.Ioo_subset_Ioo hp.1 hq₀.2)).sub
              (integrableOn_const (by simp)))
            (hint_sub.mono_set (Set.Ioo_subset_Ioo_left hp.1))
            measurableSet_Ioo fun _ _ ↦ le_max_left _ _
        have h2 : ∫ s in Set.Ioo p q₀, max (μ.quantile s - t) 0 ≤
            ∫ s in Set.Ioo 0 q₀, max (μ.quantile s - t) 0 :=
          setIntegral_mono_set hint_sub (ae_of_all _ fun _ ↦ le_max_right _ _)
            (ae_of_all _ (Set.Ioo_subset_Ioo_left hp.1))
        exact h1.trans h2
      have hdiff : t * (p - q₀) + ∫ s in Set.Ioo p q₀, μ.quantile s =
          ∫ s in Set.Ioo p q₀, (μ.quantile s - t) := by
        rw [integral_sub (hint_q.mono_set (Set.Ioo_subset_Ioo hp.1 hq₀.2))
          (integrableOn_const (by simp)), setIntegral_const_Ioo hpq]
        ring
      linarith

private lemma iqfFenchel_le_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    iqfFenchel μ p ≤ ∫ s in (cdf μ 0)..p, μ.quantile s := by
  rw [iqfFenchel_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  exact fenchelTerm_le_intervalIntegral hμ hp t

/-- **Gushchin's IQF representation theorem**: for any Borel probability measure `μ` on `ℝ` with
finite first moment (`Integrable id μ`) and any probability level `p ∈ [0, 1]`, the Fenchel-type
integrated quantile function equals the quantile integral anchored at `cdf μ 0`:
`iqfFenchel μ p = ∫ s in (cdf μ 0)..p, μ.quantile s`. -/
theorem iqfFenchel_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    iqfFenchel μ p = ∫ s in (cdf μ 0)..p, μ.quantile s := by
  set q₀ := cdf μ 0
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ t * p - integratedDist μ t) := by
    refine ⟨∫ s in q₀..p, μ.quantile s, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact fenchelTerm_le_intervalIntegral hμ hp t
  refine le_antisymm (iqfFenchel_le_intervalIntegral hμ hp) ?_
  rcases eq_or_ne p q₀ with rfl | hpne
  · simp only [intervalIntegral.integral_same]
    refine le_csSup hbdd ⟨0, ?_⟩
    simp
  rcases lt_or_gt_of_ne hpne with hp_lt | hp_gt
  · rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hq₀.1,
        integral_Ioc_eq_integral_Ioo]
      have hlim : Tendsto (fun n : ℕ ↦ (-(n : ℝ)) * 0 - integratedDist μ (-(n : ℝ))) atTop
          (𝓝 (-∫ s in Set.Ioo 0 q₀, μ.quantile s)) := by
        have hF : ∀ n : ℕ, (-(n : ℝ)) * 0 - integratedDist μ (-(n : ℝ)) =
            -∫ s in Set.Ioo (0 : ℝ) q₀, max (μ.quantile s) (-(n : ℝ)) := fun n ↦ by
          rw [fenchelTerm_of_nonpos hμ (neg_nonpos.mpr (Nat.cast_nonneg n))]
          have hint_m :
              IntegrableOn (fun s ↦ max (μ.quantile s - -(n : ℝ)) 0) (Set.Ioo (0 : ℝ) q₀) :=
            ((((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
              (Set.Ioo_subset_Ioo_right hq₀.2)).sub (integrableOn_const (by simp))).pos_part
          have : (-(n : ℝ)) * (0 - q₀) -
              ∫ s in Set.Ioo 0 q₀, max (μ.quantile s - -(n : ℝ)) 0 =
              -∫ s in Set.Ioo 0 q₀, (-(n : ℝ) + max (μ.quantile s - -(n : ℝ)) 0) := by
            rw [integral_add (integrableOn_const (by simp)) hint_m,
              setIntegral_const_Ioo hq₀.1, sub_zero]
            ring
          rw [this]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rcases le_total (-(n : ℝ)) (μ.quantile s) with h | h
          · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
          · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
        simp_rw [hF]
        refine Tendsto.neg ?_
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ |μ.quantile s|) ?_ ?_ ?_ ?_
        · exact fun n ↦ ((Measure.measurable_quantile μ).max measurable_const).aestronglyMeasurable
        · exact (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
            (Set.Ioo_subset_Ioo_right hq₀.2)).abs
        · refine fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
          have hqs : μ.quantile s ≤ 0 :=
            (Measure.quantile_le_iff μ hs.1 (hs.2.trans_le hq₀.2)).mpr hs.2.le
          rw [Real.norm_eq_abs]
          rcases le_total (-(n : ℝ)) (μ.quantile s) with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h, abs_of_nonpos (by linarith), abs_of_nonpos hqs]; linarith
        · refine (ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ ?_
          exact tendsto_const_nhds.congr' (by
            filter_upwards [eventually_ge_atTop (Nat.ceil (-μ.quantile s))] with n hn
            have hle : -(n : ℝ) ≤ μ.quantile s := by
              have : -μ.quantile s ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
              linarith
            exact (max_eq_left hle).symm)
      exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_csSup hbdd ⟨-(n : ℝ), rfl⟩)
    · have hp1 : p < 1 := hp_lt.trans_le hq₀.2
      set t := μ.quantile p
      have ht : t ≤ 0 := (Measure.quantile_le_iff μ hp0 hp1).mpr hp_lt.le
      refine le_csSup hbdd ⟨t, ?_⟩
      dsimp only
      rw [fenchelTerm_of_nonpos hμ ht, intervalIntegral.integral_symm,
        intervalIntegral.integral_of_le hp_lt.le, integral_Ioc_eq_integral_Ioo]
      have hint : IntegrableOn (fun s ↦ max (μ.quantile s - t) 0) (Set.Ioo 0 q₀) :=
        ((((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
          (Set.Ioo_subset_Ioo_right hq₀.2)).sub (integrableOn_const (by simp))).pos_part
      have hsplit := setIntegral_Ioo_split hp0.le hp_lt.le hint
      have h0p : ∫ s in Set.Ioo 0 p, max (μ.quantile s - t) 0 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        exact max_eq_right (sub_nonpos.mpr
          (Measure.monotoneOn_quantile μ ⟨hs.1, hs.2.trans hp1⟩ ⟨hp0, hp1⟩ hs.2.le))
      have hpq : ∫ s in Set.Ioo p q₀, max (μ.quantile s - t) 0 =
          (∫ s in Set.Ioo p q₀, μ.quantile s) - t * (q₀ - p) := by
        have hcongr : ∫ s in Set.Ioo p q₀, max (μ.quantile s - t) 0 =
            ∫ s in Set.Ioo p q₀, (μ.quantile s - t) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          exact max_eq_left (sub_nonneg.mpr
            (Measure.monotoneOn_quantile μ ⟨hp0, hp1⟩ ⟨hp0.trans hs.1, hs.2.trans_le hq₀.2⟩
              hs.1.le))
        rw [hcongr, integral_sub
          (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
            (Set.Ioo_subset_Ioo hp0.le hq₀.2)) (integrableOn_const (by simp)),
          setIntegral_const_Ioo hp_lt.le]
        ring
      rw [hsplit, h0p, zero_add, hpq]
      ring
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [intervalIntegral.integral_of_le hq₀.2, integral_Ioc_eq_integral_Ioo]
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * 1 - integratedDist μ (n : ℝ)) atTop
          (𝓝 (∫ s in Set.Ioo q₀ 1, μ.quantile s)) := by
        have hF : ∀ n : ℕ, (n : ℝ) * 1 - integratedDist μ (n : ℝ) =
            ∫ s in Set.Ioo q₀ 1, min (μ.quantile s) (n : ℝ) := fun n ↦ by
          rw [fenchelTerm_of_nonneg (Nat.cast_nonneg n)]
          have hint_sub : IntegrableOn (fun s ↦ max ((n : ℝ) - μ.quantile s) 0)
              (Set.Ioo q₀ 1) :=
            ((integrableOn_const (by simp)).sub
              (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
                (Set.Ioo_subset_Ioo_left hq₀.1))).pos_part
          have hint_rhs : (n : ℝ) * (1 - q₀) -
              ∫ s in Set.Ioo q₀ 1, max ((n : ℝ) - μ.quantile s) 0 =
              ∫ s in Set.Ioo q₀ 1, ((n : ℝ) - max ((n : ℝ) - μ.quantile s) 0) := by
            rw [integral_sub (integrableOn_const (by simp)) hint_sub,
              setIntegral_const_Ioo hq₀.2]
            ring
          rw [hint_rhs]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rcases le_total (μ.quantile s) (n : ℝ) with h | h
          · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
          · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]
        simp_rw [hF]
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ |μ.quantile s|) ?_ ?_ ?_ ?_
        · exact fun n ↦ ((Measure.measurable_quantile μ).min measurable_const).aestronglyMeasurable
        · exact (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
            (Set.Ioo_subset_Ioo_left hq₀.1)).abs
        · refine fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
          have hqs : 0 < μ.quantile s :=
            (Measure.lt_quantile_iff μ (hq₀.1.trans_lt hs.1) hs.2).mpr hs.1
          rw [Real.norm_eq_abs]
          rcases le_total (μ.quantile s) (n : ℝ) with h | h
          · rw [min_eq_left h]
          · rw [min_eq_right h, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hqs.le]; linarith
        · refine (ae_restrict_mem measurableSet_Ioo).mono fun s _ ↦ ?_
          exact tendsto_const_nhds.congr' (by
            filter_upwards [eventually_ge_atTop (Nat.ceil (μ.quantile s))] with n hn
            have hle : μ.quantile s ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
            exact (min_eq_left hle).symm)
      exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_csSup hbdd ⟨(n : ℝ), rfl⟩)
    · have hp0 : 0 < p := hq₀.1.trans_lt hp_gt
      set t := μ.quantile p
      have ht : 0 < t := (Measure.lt_quantile_iff μ hp0 hp1).mpr hp_gt
      refine le_csSup hbdd ⟨t, ?_⟩
      dsimp only
      rw [fenchelTerm_of_nonneg ht.le, intervalIntegral.integral_of_le hp_gt.le,
        integral_Ioc_eq_integral_Ioo]
      have hint : IntegrableOn (fun s ↦ max (t - μ.quantile s) 0) (Set.Ioo q₀ 1) :=
        ((integrableOn_const (by simp)).sub
          (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
            (Set.Ioo_subset_Ioo_left hq₀.1))).pos_part
      have hsplit := setIntegral_Ioo_split hp_gt.le hp1.le hint
      have hp1_z : ∫ s in Set.Ioo p 1, max (t - μ.quantile s) 0 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        exact max_eq_right (sub_nonpos.mpr
          (Measure.monotoneOn_quantile μ ⟨hp0, hp1⟩ ⟨hp0.trans hs.1, hs.2⟩ hs.1.le))
      have hqp : ∫ s in Set.Ioo q₀ p, max (t - μ.quantile s) 0 =
          t * (p - q₀) - ∫ s in Set.Ioo q₀ p, μ.quantile s := by
        have hcongr : ∫ s in Set.Ioo q₀ p, max (t - μ.quantile s) 0 =
            ∫ s in Set.Ioo q₀ p, (t - μ.quantile s) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          exact max_eq_left (sub_nonneg.mpr
            (Measure.monotoneOn_quantile μ ⟨hq₀.1.trans_lt hs.1, hs.2.trans hp1⟩ ⟨hp0, hp1⟩
              hs.2.le))
        rw [hcongr, integral_sub (integrableOn_const (by simp))
          (((Measure.integrableOn_quantile_iff μ).mpr hμ).mono_set
            (Set.Ioo_subset_Ioo hq₀.1 hp1.le)), setIntegral_const_Ioo hp_gt.le]
        ring
      rw [hsplit, hp1_z, add_zero, hqp]
      ring

/-- When $\mathbb{T} \ge 0$ a.s. (`∀ᵐ x ∂μ, 0 ≤ x`), the zero-anchored integral `paperIqf μ p`
matches `iqfFenchel μ p` for every `p ∈ [0, 1]`. -/
theorem iqfFenchel_eq_paperIqf_of_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    iqfFenchel μ p = paperIqf μ p := by
  have hq₀ : cdf μ 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ μ.quantile s :=
    (Measure.measurePreserving_quantile μ).quasiMeasurePreserving.ae hnn
  have hae' : ∀ᵐ s, s ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ μ.quantile s :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae
  have hzero : ∫ s in (0 : ℝ)..(cdf μ 0), μ.quantile s = 0 := by
    rw [intervalIntegral.integral_of_le hq₀.1, integral_Ioc_eq_integral_Ioo]
    have hae0 : ∀ᵐ s, s ∈ Set.Ioo (0 : ℝ) (cdf μ 0) → μ.quantile s = 0 := by
      filter_upwards [hae'] with s hs_ge hs
      exact le_antisymm ((Measure.quantile_le_iff μ hs.1 (hs.2.trans_le hq₀.2)).mpr hs.2.le)
        (hs_ge ⟨hs.1, hs.2.trans_le hq₀.2⟩)
    exact setIntegral_eq_zero_of_ae_eq_zero hae0
  rw [iqfFenchel_eq_intervalIntegral hμ hp, paperIqf_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quantile_of_mem_Icc hμ ⟨le_rfl, zero_le_one⟩ hq₀)
      (intervalIntegrable_quantile_of_mem_Icc hμ hq₀ hp),
    hzero, zero_add]

/-- **Slope identity** for `iqfFenchel`: for `0 ≤ α < γ ≤ 1`,
`(K(γ) - K(α)) / (γ - α) = rangeExpectation μ α γ`. -/
theorem slope_iqfFenchel_eq_rangeExpectation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α γ : ℝ} (hα0 : 0 ≤ α) (hαγ : α < γ) (hγ1 : γ ≤ 1) :
    (iqfFenchel μ γ - iqfFenchel μ α) / (γ - α) = rangeExpectation μ α γ := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hαγ.le.trans hγ1⟩
  have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.trans hαγ.le, hγ1⟩
  have hq₀ : cdf μ 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  rw [iqfFenchel_eq_intervalIntegral hμ hγ, iqfFenchel_eq_intervalIntegral hμ hα,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_quantile_of_mem_Icc hμ hq₀ hγ)
      (intervalIntegrable_quantile_of_mem_Icc hμ hq₀ hα),
    intervalIntegral.integral_of_le hαγ.le, integral_Ioc_eq_integral_Ioo,
    rangeExpectation_apply, div_eq_inv_mul]

/-- Convexity of the integrated quantile function `iqfFenchel μ` on `[0, 1]`. -/
theorem convexOn_iqfFenchel {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (iqfFenchel μ) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hbdd : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      BddAbove (Set.range fun t : ℝ ↦ t * p - integratedDist μ t) := fun p hp ↦
    ⟨∫ s in (cdf μ 0)..p, μ.quantile s, by
      rintro _ ⟨t, rfl⟩; exact fenchelTerm_le_intervalIntegral hμ hp t⟩
  have hxy_mem : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  rw [iqfFenchel_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have hcomb : t * (a • x + b • y) - integratedDist μ t =
      a * (t * x - integratedDist μ t) + b * (t * y - integratedDist μ t) := by
    simp only [smul_eq_mul]
    calc t * (a * x + b * y) - integratedDist μ t
        = t * (a * x + b * y) - (a + b) * integratedDist μ t := by rw [hab, one_mul]
      _ = a * (t * x - integratedDist μ t) + b * (t * y - integratedDist μ t) := by ring
  dsimp only
  rw [hcomb]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd x hx) ⟨t, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd y hy) ⟨t, rfl⟩) hb)

/-- Supporting tangent (subgradient) inequality for `iqfFenchel` at `p₀ ∈ (0, 1)`:
`iqfFenchel μ p₀ + valueAtRisk μ p₀ * (p - p₀) ≤ iqfFenchel μ p` for every `p ∈ [0, 1]`. -/
theorem subgradient_iqfFenchel {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {p₀ p : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    iqfFenchel μ p₀ + valueAtRisk μ p₀ * (p - p₀) ≤ iqfFenchel μ p := by
  have hp₀_cc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2.le⟩
  have hq₀ : cdf μ 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hint : IntervalIntegrable μ.quantile volume (cdf μ 0) p₀ :=
    intervalIntegrable_quantile_of_mem_Icc hμ hq₀ hp₀_cc
  have hint' : IntervalIntegrable μ.quantile volume (cdf μ 0) p :=
    intervalIntegrable_quantile_of_mem_Icc hμ hq₀ hp
  rw [iqfFenchel_eq_intervalIntegral hμ hp₀_cc, iqfFenchel_eq_intervalIntegral hμ hp,
    valueAtRisk_apply, ← sub_nonneg]
  have hdiff : (∫ s in (cdf μ 0)..p, μ.quantile s) - (∫ s in (cdf μ 0)..p₀, μ.quantile s) =
      ∫ s in p₀..p, μ.quantile s :=
    intervalIntegral.integral_interval_sub_left hint' hint
  rw [sub_add_eq_sub_sub, hdiff]
  rcases le_total p₀ p with hle | hle
  · rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    have hconst : μ.quantile p₀ * (p - p₀) = ∫ _ in Set.Ioo p₀ p, μ.quantile p₀ := by
      rw [setIntegral_const_Ioo hle]; ring
    rw [hconst, sub_nonneg]
    exact setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_quantile_Ioo_subset hμ hp₀.1.le hp.2) measurableSet_Ioo fun s hs ↦
      Measure.monotoneOn_quantile μ hp₀ ⟨hp₀.1.trans hs.1, hs.2.trans_le hp.2⟩ hs.1.le
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo]
    have hconst : -(μ.quantile p₀ * (p - p₀)) = ∫ _ in Set.Ioo p p₀, μ.quantile p₀ := by
      rw [setIntegral_const_Ioo hle]; ring
    have hle_int : ∫ s in Set.Ioo p p₀, μ.quantile s ≤ ∫ _ in Set.Ioo p p₀, μ.quantile p₀ :=
      setIntegral_mono_on (integrableOn_quantile_Ioo_subset hμ hp.1 hp₀.2.le)
        (integrableOn_const (by simp)) measurableSet_Ioo fun s hs ↦
        Measure.monotoneOn_quantile μ ⟨hp.1.trans_lt hs.1, hs.2.trans hp₀.2⟩ hp₀ hs.2.le
    linarith

/-- At every `p₀ ∈ (0, 1)` where `μ.quantile` is continuous, `iqfFenchel μ` is differentiable with
derivative equal to `valueAtRisk μ p₀` (matching the remark at line 715). -/
theorem hasDerivAt_iqfFenchel {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt μ.quantile p₀) :
    HasDerivAt (iqfFenchel μ) (valueAtRisk μ p₀) p₀ := by
  have hq₀ : cdf μ 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg μ 0, cdf_le_one μ 0⟩
  have hp₀_cc : p₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.1.le, hp₀.2.le⟩
  have hderiv : HasDerivAt (fun p ↦ ∫ s in (cdf μ 0)..p, μ.quantile s) (μ.quantile p₀) p₀ :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_quantile_of_mem_Icc hμ hq₀ hp₀_cc)
      (Measure.measurable_quantile μ).stronglyMeasurable.stronglyMeasurableAtFilter hcont
  rw [valueAtRisk_apply]
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp₀.1 hp₀.2] with p hp
  exact iqfFenchel_eq_intervalIntegral hμ ⟨hp.1.le, hp.2.le⟩

end IntegratedQuantileFunction

/-! ### Proposition 1: monotonicity, sandwich bounds, and left-limit convergence to VaR -/

section Proposition1

/-- Lower quantile sandwich bound: for `0 < α < γ ≤ 1`,
`valueAtRisk μ α ≤ rangeExpectation μ α γ`. -/
theorem valueAtRisk_le_rangeExpectation {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ) (hγ : γ ≤ 1) :
    valueAtRisk μ α ≤ rangeExpectation μ α γ := by
  have hdiff : 0 < γ - α := sub_pos.mpr hαγ
  have hconst : (γ - α) * valueAtRisk μ α = ∫ _ in Set.Ioo α γ, μ.quantile α := by
    rw [setIntegral_const_Ioo hαγ.le, valueAtRisk_apply]
  have hle : ∫ _ in Set.Ioo α γ, μ.quantile α ≤ ∫ u in Set.Ioo α γ, μ.quantile u :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (integrableOn_quantile_Ioo_subset hμ hα.le hγ) measurableSet_Ioo fun u hu ↦
      Measure.monotoneOn_quantile μ ⟨hα, hαγ.trans_le hγ⟩
        ⟨hα.trans hu.1, hu.2.trans_le hγ⟩ hu.1.le
  rw [rangeExpectation_apply, le_inv_mul_iff₀ hdiff, hconst]
  exact hle

/-- Upper quantile sandwich bound: for `0 ≤ α < γ < 1`,
`rangeExpectation μ α γ ≤ valueAtRisk μ γ`. -/
theorem rangeExpectation_le_valueAtRisk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α γ : ℝ} (hα : 0 ≤ α) (hαγ : α < γ) (hγ : γ < 1) :
    rangeExpectation μ α γ ≤ valueAtRisk μ γ := by
  have hdiff : 0 < γ - α := sub_pos.mpr hαγ
  have hconst : (γ - α) * valueAtRisk μ γ = ∫ _ in Set.Ioo α γ, μ.quantile γ := by
    rw [setIntegral_const_Ioo hαγ.le, valueAtRisk_apply]
  have hle : ∫ u in Set.Ioo α γ, μ.quantile u ≤ ∫ _ in Set.Ioo α γ, μ.quantile γ :=
    setIntegral_mono_on (integrableOn_quantile_Ioo_subset hμ hα hγ.le)
      (integrableOn_const (by simp)) measurableSet_Ioo fun u hu ↦
      Measure.monotoneOn_quantile μ ⟨hα.trans_lt hu.1, hu.2.trans hγ⟩
        ⟨hα.trans_lt hαγ, hγ⟩ hu.2.le
  rw [rangeExpectation_apply, inv_mul_le_iff₀ hdiff, hconst]
  exact hle

/-- Left monotonicity in `α`: for `0 ≤ α₁ ≤ α₂ < γ ≤ 1`,
`rangeExpectation μ α₁ γ ≤ rangeExpectation μ α₂ γ`. -/
theorem rangeExpectation_mono_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {α₁ α₂ γ : ℝ} (hα₁ : 0 ≤ α₁) (h12 : α₁ ≤ α₂)
    (h2γ : α₂ < γ) (hγ1 : γ ≤ 1) :
    rangeExpectation μ α₁ γ ≤ rangeExpectation μ α₂ γ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hγ1.eq_or_lt with rfl | hγ
  · rw [rangeExpectation_one_eq_expectedShortfall, rangeExpectation_one_eq_expectedShortfall]
    exact monotoneOn_expectedShortfall hμ ⟨hα₁, hlt.trans h2γ⟩
      ⟨hα₁.trans hlt.le, h2γ⟩ hlt.le
  · have hK := convexOn_iqfFenchel hμ
    have hsec := hK.secant_mono_aux3 ⟨hα₁, (hlt.trans h2γ).le.trans hγ.le⟩
      ⟨(hα₁.trans hlt.le).trans h2γ.le, hγ.le⟩ hlt h2γ
    rw [slope_iqfFenchel_eq_rangeExpectation hμ hα₁ (hlt.trans h2γ) hγ.le,
      slope_iqfFenchel_eq_rangeExpectation hμ (hα₁.trans hlt.le) h2γ hγ.le] at hsec
    exact hsec

/-- Left-limit convergence to VaR: for any probability measure `μ` on `ℝ` with finite first moment
and any level `γ ∈ (0, 1)`, the $\alpha\text{--}\gamma$ expectation converges to
$\mathrm{VaR}_\gamma(\mu)$ as $\alpha \uparrow \gamma$. -/
theorem tendsto_rangeExpectation_nhdsLT {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun α ↦ rangeExpectation μ α γ) (𝓝[<] γ) (𝓝 (valueAtRisk μ γ)) := by
  have hleft : Tendsto (fun α ↦ valueAtRisk μ α) (𝓝[<] γ) (𝓝 (valueAtRisk μ γ)) := by
    simp only [valueAtRisk_def]
    exact Measure.continuousWithinAt_Iio_quantile μ hγ1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hγ0] with α hα
    exact valueAtRisk_le_rangeExpectation hμ hα.1 hα.2 hγ1.le
  · filter_upwards [Ioo_mem_nhdsLT hγ0] with α hα
    exact rangeExpectation_le_valueAtRisk hμ hα.1.le hα.2 hγ1

end Proposition1

/-! ### Source discrepancy witnesses on `Measure.dirac (-1)` -/

section ErrataWitnesses

private lemma cdf_dirac_neg_one_zero : cdf (Measure.dirac (-1 : ℝ)) 0 = 1 := by
  rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  simp

private lemma quantile_dirac_neg_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (Measure.dirac (-1 : ℝ)).quantile p = -1 := by
  have hset : {x : ℝ | p ≤ cdf (Measure.dirac (-1 : ℝ)) x} = Set.Ici (-1 : ℝ) := by
    ext x
    rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic,
      Set.mem_Ici]
    by_cases hx : (-1 : ℝ) ≤ x
    · simp [hx, hp1]
    · rw [Set.indicator_of_notMem (show (-1 : ℝ) ∉ Set.Iic x from hx), ENNReal.toReal_zero]
      exact ⟨fun h ↦ absurd (hp0.trans_le h) (lt_irrefl _), fun h ↦ absurd h hx⟩
  rw [Measure.quantile_def, hset, csInf_Ici]

private lemma quantile_dirac_neg_one_zero : (Measure.dirac (-1 : ℝ)).quantile 0 = 0 :=
  Measure.quantile_of_nonpos _ le_rfl

private lemma paperCutoff_dirac_neg_one : paperCutoff (Measure.dirac (-1 : ℝ)) = 1 := by
  have hset : {p ∈ Set.Icc (0 : ℝ) 1 | (Measure.dirac (-1 : ℝ)).quantile p ≤ 0} =
      Set.Icc (0 : ℝ) 1 := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
    rcases hp.1.eq_or_lt with rfl | hp0
    · rw [quantile_dirac_neg_one_zero]
    · rw [quantile_dirac_neg_one hp0 hp.2]; norm_num
  rw [paperCutoff_def, hset, csSup_Icc zero_le_one]

/-- Counterexample to the piecewise signed quantile integral formula: at `μ = Measure.dirac (-1)`,
`α = 0`, `γ = 1 / 2`, `paperPiecewiseE` evaluates to `+1` while `rangeExpectation` is `-1`. -/
theorem paperPiecewiseE_dirac_neg_one :
    paperPiecewiseE (Measure.dirac (-1 : ℝ)) 0 (1 / 2) = 1 := by
  rw [paperPiecewiseE_def]
  dsimp only
  rw [paperCutoff_dirac_neg_one]
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · have hcongr : ∫ p in Set.Ioo (0 : ℝ) (1 / 2), (Measure.dirac (-1 : ℝ)).quantile p =
        ∫ _ in Set.Ioo (0 : ℝ) (1 / 2), (-1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun p hp ↦
        quantile_dirac_neg_one hp.1 (hp.2.le.trans (by norm_num))
    rw [hcongr, setIntegral_const_Ioo (by norm_num)]
    norm_num

/-- At `μ = Measure.dirac (-1)`, `rangeExpectation μ 0 (1 / 2) = -1`. -/
theorem rangeExpectation_dirac_neg_one :
    rangeExpectation (Measure.dirac (-1 : ℝ)) 0 (1 / 2) = -1 := by
  rw [rangeExpectation_apply]
  have hcongr : ∫ p in Set.Ioo (0 : ℝ) (1 / 2), (Measure.dirac (-1 : ℝ)).quantile p =
      ∫ _ in Set.Ioo (0 : ℝ) (1 / 2), (-1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun p hp ↦
      quantile_dirac_neg_one hp.1 (hp.2.le.trans (by norm_num))
  rw [hcongr, setIntegral_const_Ioo (by norm_num)]
  norm_num

/-- At `μ = Measure.dirac (-1)`, `valueAtRisk μ (1 / 2) = -1`, strictly below
`paperPiecewiseE μ 0 (1 / 2) = 1`, violating
$\mathbb{E}_{\alpha - \gamma} \le \mathrm{VaR}_\gamma$. -/
theorem valueAtRisk_lt_paperPiecewiseE_dirac_neg_one :
    valueAtRisk (Measure.dirac (-1 : ℝ)) (1 / 2) <
      paperPiecewiseE (Measure.dirac (-1 : ℝ)) 0 (1 / 2) := by
  rw [valueAtRisk_apply, quantile_dirac_neg_one (by norm_num) (by norm_num),
    paperPiecewiseE_dirac_neg_one]
  norm_num

/-- At `μ = Measure.dirac (-1)` and `α = 0`, `paperPiecewiseE1` gives `+1` whereas
`expectedShortfall` is `-1`. -/
theorem paperPiecewiseE1_dirac_neg_one_ne_expectedShortfall :
    paperPiecewiseE1 (Measure.dirac (-1 : ℝ)) 0 = 1 ∧
      expectedShortfall (Measure.dirac (-1 : ℝ)) 0 = -1 := by
  refine ⟨?_, ?_⟩
  · rw [paperPiecewiseE1_def]
    dsimp only
    rw [paperCutoff_dirac_neg_one]
    split_ifs with h1
    · norm_num at h1
    · have hcongr : ∫ p in Set.Ioo (0 : ℝ) 1, (Measure.dirac (-1 : ℝ)).quantile p =
          ∫ _ in Set.Ioo (0 : ℝ) 1, (-1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ quantile_dirac_neg_one hp.1 hp.2.le
      rw [hcongr, setIntegral_const_Ioo zero_le_one]
      simp
  · rw [expectedShortfall_zero]
    simp

/-- Counterexample showing `iqfFenchel` and `paperIqf` differ on negative support: at
`μ = Measure.dirac (-1)`, `0` is not a zero of `iqfFenchel μ` (`K(0) = 1 ≠ 0`), and
`K(1/2) = 1/2 ≠ -1/2 = I(1/2)`. -/
theorem iqfFenchel_dirac_neg_one_ne_paperIqf :
    iqfFenchel (Measure.dirac (-1 : ℝ)) 0 = 1 ∧
      iqfFenchel (Measure.dirac (-1 : ℝ)) (1 / 2) = 1 / 2 ∧
      paperIqf (Measure.dirac (-1 : ℝ)) (1 / 2) = -1 / 2 := by
  have hid : Integrable (id : ℝ → ℝ) (Measure.dirac (-1 : ℝ)) := integrable_dirac (by simp)
  have hq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∫ s in a..b, (Measure.dirac (-1 : ℝ)).quantile s = -(b - a) := fun {a b} ha hab hb ↦ by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo a b, (Measure.dirac (-1 : ℝ)).quantile s =
        ∫ _ in Set.Ioo a b, (-1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        quantile_dirac_neg_one (ha.trans_lt hs.1) (hs.2.le.trans hb)
    rw [hcongr, setIntegral_const_Ioo hab]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iqfFenchel_eq_intervalIntegral hid ⟨le_rfl, zero_le_one⟩, cdf_dirac_neg_one_zero,
      intervalIntegral.integral_symm, hq le_rfl zero_le_one le_rfl]
    norm_num
  · rw [iqfFenchel_eq_intervalIntegral hid ⟨by norm_num, by norm_num⟩, cdf_dirac_neg_one_zero,
      intervalIntegral.integral_symm, hq (by norm_num) (by norm_num) le_rfl]
    norm_num
  · rw [paperIqf_def, hq le_rfl (by norm_num) (by norm_num)]
    norm_num

end ErrataWitnesses

end Papers.arxiv_2511_23175
