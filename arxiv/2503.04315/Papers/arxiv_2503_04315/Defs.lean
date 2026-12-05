module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo
   Miao, Xiao-Shan Gao, "Provable Robust Overfitting Mitigation in Wasserstein Distributionally
   Robust Optimization", arXiv:2503.04315 (v1), https://arxiv.org/abs/2503.04315v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions for Statistically Robust WDRO (`arXiv:2503.04315v1`)

This module defines the ambiguity sets, statistically robust losses, discrepancy functionals, loss
regularity assumptions, game-theoretic equilibrium notions, dual objectives, and sample-shift
approximate formulations from Liu–Wang–Zhu–Miao–Gao, *Provable Robust Overfitting Mitigation in
Wasserstein Distributionally Robust Optimization* (`arXiv:2503.04315v1`), stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2503_04315.wassersteinBall`, `Papers.arxiv_2503_04315.klBall`,
  `Papers.arxiv_2503_04315.ambiguitySet`: Wasserstein ball, KL ball, and composite SR-WDRO
  ambiguity set $\mathcal{U}(\mathcal{D}_0)$.
- `Papers.arxiv_2503_04315.srWdroLoss`, `Papers.arxiv_2503_04315.srWdroELoss`: real-valued
  and extended-nonnegative statistically robust WDRO loss functionals.
- `Papers.arxiv_2503_04315.advLoss`, `Papers.arxiv_2503_04315.advELoss`: pointwise
  worst-case adversarial loss over closed balls.
- `Papers.arxiv_2503_04315.paperLPEDist`, `Papers.arxiv_2503_04315.paperTVEDist`,
  `Papers.arxiv_2503_04315.lpShiftDiscrepancy`: one-sided Lévy–Prokhorov, total variation, and
  transport-indicator $\mathrm{LP}_\varepsilon$ discrepancies.
- `Papers.arxiv_2503_04315.LossAssumption`: loss regularity and sub-$p$ growth hypotheses.
- `Papers.arxiv_2503_04315.bestResponse`,
  `Papers.arxiv_2503_04315.IsStackelbergEquilibriumOn`,
  `Papers.arxiv_2503_04315.IsZeroSumNashEquilibriumOn`: Stackelberg and zero-sum Nash
  equilibria.
- `Papers.arxiv_2503_04315.klDualIntegrand`, `Papers.arxiv_2503_04315.klDualObj`,
  `Papers.arxiv_2503_04315.srWdroDualInner`, `Papers.arxiv_2503_04315.srWdroDualObj`: guarded
  KL and SR-WDRO strong-duality objectives.
- `Papers.arxiv_2503_04315.sampleShiftDist`, `Papers.arxiv_2503_04315.tempScaledDist`,
  `Papers.arxiv_2503_04315.empiricalKlApproxLoss`: classification sample-shift metric, UDR
  temperature-scaled cost, and finite-sample KL reweighting approximation.

## Source correspondence

- `main.tex:251-291`:
  `ambiguitySet`, `srWdroLoss`, `srWdroELoss`.
- `main.tex:341-346`, `1160-1166`: `advLoss`, `advELoss`,
  `lpShiftDiscrepancy`.
- `main.tex:403-411`: `LossAssumption`.
- `main.tex:424-442`, `1234-1252`: `bestResponse`, `IsStackelbergEquilibriumOn`,
  `IsZeroSumNashEquilibriumOn`.
- `main.tex:455-463`, `1418-1425`: `klDualIntegrand`, `klDualObj`, `srWdroDualInner`,
  `srWdroDualObj`.
- `main.tex:472-477`, `517-537`: `sampleShiftDist`,
  `tempScaledDist`, `empiricalKlApproxLoss`.
- `main.tex:1012-1026`: `paperLPEDist`, `paperTVEDist`.

## Formalization Notes

See `README.md#formalization-notes` for verified compiled statement discrepancies in
`arXiv:2503.04315v1`.
-/

public section

namespace Papers.arxiv_2503_04315

open MeasureTheory InformationTheory Metric Set
open scoped ENNReal NNReal Topology

section AmbiguitySets

variable {Z : Type*} [MeasurableSpace Z]

/-- The $p$-Wasserstein ball of radius $\varepsilon \ge 0$ centered at a Borel probability
measure $\mathcal{D}_0$ on $\mathcal{Z}$. -/
noncomputable def wassersteinBall [PseudoEMetricSpace Z] (p ε : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) : Set (ProbabilityMeasure Z) :=
  {D'' | TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε}

/-- Definitional equality for `wassersteinBall`. -/
theorem wassersteinBall_def [PseudoEMetricSpace Z] (p ε : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    wassersteinBall p ε D₀ =
      {D'' | TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε} := by
  rfl

/-- Membership characterization in `wassersteinBall`. -/
@[simp, grind =]
theorem mem_wassersteinBall_iff [PseudoEMetricSpace Z] {p ε : ℝ≥0}
    {D₀ D'' : ProbabilityMeasure Z} :
    D'' ∈ wassersteinBall p ε D₀ ↔
      TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε := by
  rfl

/-- The center measure lies in its own $p$-Wasserstein ball whenever the ground extended
distance is jointly measurable. -/
theorem self_mem_wassersteinBall [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p ε : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    D₀ ∈ wassersteinBall p ε D₀ := by
  simp [TauCeti.wassersteinEDist_self_of_measurable_edist hd]

/-- The KL divergence ball of radius $\gamma \ge 0$ starting from $\mathcal{D}_0$. -/
noncomputable def klBall (γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) : Set (ProbabilityMeasure Z) :=
  {D' | klDiv D₀.toMeasure D'.toMeasure ≤ γ}

/-- Definitional equality for `klBall`. -/
theorem klBall_def (γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    klBall γ D₀ = {D' | klDiv D₀.toMeasure D'.toMeasure ≤ γ} := by
  rfl

/-- Membership characterization in `klBall`. -/
@[simp, grind =]
theorem mem_klBall_iff {γ : ℝ≥0} {D₀ D' : ProbabilityMeasure Z} :
    D' ∈ klBall γ D₀ ↔ klDiv D₀.toMeasure D'.toMeasure ≤ γ := by
  rfl

/-- The center measure always belongs to `klBall`. -/
theorem self_mem_klBall (γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) : D₀ ∈ klBall γ D₀ := by
  simp

/-- The SR-WDRO ambiguity set $\mathcal{U}(\mathcal{D}_0)$ of probability distributions
$\mathcal{D}'$ within KL divergence $\gamma$ of some distribution $\mathcal{D}''$ in the
$p$-Wasserstein ball of radius $\varepsilon$ around $\mathcal{D}_0$. -/
noncomputable def ambiguitySet [PseudoEMetricSpace Z] (p ε γ : ℝ≥0)
    (D₀ : ProbabilityMeasure Z) : Set (ProbabilityMeasure Z) :=
  {D' | ∃ D'' : ProbabilityMeasure Z,
    TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε ∧
      klDiv D''.toMeasure D'.toMeasure ≤ γ}

/-- Definitional equality for `ambiguitySet`. -/
theorem ambiguitySet_def [PseudoEMetricSpace Z] (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    ambiguitySet p ε γ D₀ =
      {D' | ∃ D'' : ProbabilityMeasure Z,
        TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε ∧
          klDiv D''.toMeasure D'.toMeasure ≤ γ} := by
  rfl

/-- Membership characterization in `ambiguitySet`. -/
@[simp, grind =]
theorem mem_ambiguitySet_iff [PseudoEMetricSpace Z] {p ε γ : ℝ≥0}
    {D₀ D' : ProbabilityMeasure Z} :
    D' ∈ ambiguitySet p ε γ D₀ ↔
      ∃ D'' : ProbabilityMeasure Z,
        TauCeti.wassersteinEDist (p : ℝ≥0∞) D₀.toMeasure D''.toMeasure ≤ ε ∧
          klDiv D''.toMeasure D'.toMeasure ≤ γ := by
  rfl

/-- The center measure belongs to `ambiguitySet` when the ground extended distance is jointly
measurable. -/
theorem self_mem_ambiguitySet [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    D₀ ∈ ambiguitySet p ε γ D₀ :=
  ⟨D₀, self_mem_wassersteinBall hd p ε D₀, by simp⟩

/-- When the ground extended distance is jointly measurable, `ambiguitySet` is nonempty. -/
theorem ambiguitySet_nonempty [PseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p ε γ : ℝ≥0) (D₀ : ProbabilityMeasure Z) :
    (ambiguitySet p ε γ D₀).Nonempty :=
  ⟨D₀, self_mem_ambiguitySet hd p ε γ D₀⟩

/-- Monotonicity of `ambiguitySet` in both the Wasserstein budget $\varepsilon$ and the KL
budget $\gamma$. -/
theorem ambiguitySet_mono [PseudoEMetricSpace Z] {p ε₁ ε₂ γ₁ γ₂ : ℝ≥0}
    (hε : ε₁ ≤ ε₂) (hγ : γ₁ ≤ γ₂) (D₀ : ProbabilityMeasure Z) :
    ambiguitySet p ε₁ γ₁ D₀ ⊆ ambiguitySet p ε₂ γ₂ D₀ := by
  rintro D' ⟨D'', hW, hK⟩
  exact ⟨D'', hW.trans (ENNReal.coe_le_coe.2 hε), hK.trans (ENNReal.coe_le_coe.2 hγ)⟩

/-- Every distribution in the Wasserstein ball belongs to `ambiguitySet`. -/
theorem mem_ambiguitySet_of_mem_wassersteinBall [PseudoEMetricSpace Z] {p ε γ : ℝ≥0}
    {D₀ D'' : ProbabilityMeasure Z} (h : D'' ∈ wassersteinBall p ε D₀) :
    D'' ∈ ambiguitySet p ε γ D₀ :=
  ⟨D'', h, by simp⟩

end AmbiguitySets

section Losses

section MeasurableLosses

variable {Z : Type*} [MeasurableSpace Z]

/-- Real-valued statistically robust WDRO loss
$\mathcal{L}_{\varepsilon, \gamma}(f, \mathcal{D}_0) =
\sup_{\mathcal{D}' \in \mathcal{U}(\mathcal{D}_0)} \mathbb{E}_{\mathcal{D}'}[f(z)]$. -/
noncomputable def srWdroLoss [PseudoEMetricSpace Z] (p ε γ : ℝ≥0) (f : Z → ℝ)
    (D₀ : ProbabilityMeasure Z) : ℝ :=
  sSup ((fun D' : ProbabilityMeasure Z ↦ ∫ z, f z ∂(D' : Measure Z)) '' ambiguitySet p ε γ D₀)

/-- Definitional equality for `srWdroLoss`. -/
theorem srWdroLoss_def [PseudoEMetricSpace Z] (p ε γ : ℝ≥0) (f : Z → ℝ)
    (D₀ : ProbabilityMeasure Z) :
    srWdroLoss p ε γ f D₀ =
      sSup ((fun D' : ProbabilityMeasure Z ↦ ∫ z, f z ∂(D' : Measure Z)) ''
        ambiguitySet p ε γ D₀) := by
  rfl

/-- Lower bound on `srWdroLoss` from any distribution in the ambiguity set when the image is
bounded above. -/
theorem integral_le_srWdroLoss [PseudoEMetricSpace Z] {p ε γ : ℝ≥0} {f : Z → ℝ}
    {D₀ D' : ProbabilityMeasure Z}
    (hbdd : BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) ''
      ambiguitySet p ε γ D₀))
    (hmem : D' ∈ ambiguitySet p ε γ D₀) :
    ∫ z, f z ∂(D' : Measure Z) ≤ srWdroLoss p ε γ f D₀ := by
  rw [srWdroLoss_def]
  exact le_csSup hbdd ⟨D', hmem, rfl⟩

/-- Upper bound on `srWdroLoss` from a uniform upper bound over the ambiguity set when the
ambiguity set is nonempty. -/
theorem srWdroLoss_le [PseudoEMetricSpace Z] {p ε γ : ℝ≥0} {f : Z → ℝ}
    {D₀ : ProbabilityMeasure Z} {c : ℝ} (hne : (ambiguitySet p ε γ D₀).Nonempty)
    (h : ∀ D' ∈ ambiguitySet p ε γ D₀, ∫ z, f z ∂(D' : Measure Z) ≤ c) :
    srWdroLoss p ε γ f D₀ ≤ c := by
  rw [srWdroLoss_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨D', hD', rfl⟩
  exact h D' hD'

/-- Extended-nonnegative statistically robust WDRO loss
$\sup_{\mathcal{D}' \in \mathcal{U}(\mathcal{D}_0)} \int^- f(z)\, \mathrm{d}\mathcal{D}'(z)$,
free of integrability or boundedness junk values. -/
noncomputable def srWdroELoss [PseudoEMetricSpace Z] (p ε γ : ℝ≥0) (f : Z → ℝ≥0∞)
    (D₀ : ProbabilityMeasure Z) : ℝ≥0∞ :=
  ⨆ D' ∈ ambiguitySet p ε γ D₀, ∫⁻ z, f z ∂(D' : Measure Z)

/-- Definitional equality for `srWdroELoss`. -/
theorem srWdroELoss_def [PseudoEMetricSpace Z] (p ε γ : ℝ≥0) (f : Z → ℝ≥0∞)
    (D₀ : ProbabilityMeasure Z) :
    srWdroELoss p ε γ f D₀ = ⨆ D' ∈ ambiguitySet p ε γ D₀, ∫⁻ z, f z ∂(D' : Measure Z) := by
  rfl

/-- Any distribution in the ambiguity set lower-bounds `srWdroELoss`. -/
theorem lintegral_le_srWdroELoss [PseudoEMetricSpace Z] {p ε γ : ℝ≥0} {f : Z → ℝ≥0∞}
    {D₀ D' : ProbabilityMeasure Z} (hmem : D' ∈ ambiguitySet p ε γ D₀) :
    ∫⁻ z, f z ∂(D' : Measure Z) ≤ srWdroELoss p ε γ f D₀ := by
  rw [srWdroELoss_def]
  exact le_iSup₂_of_le D' hmem le_rfl

/-- An upper bound on all expectations over `ambiguitySet` yields an upper bound on
`srWdroELoss`. -/
theorem srWdroELoss_le [PseudoEMetricSpace Z] {p ε γ : ℝ≥0} {f : Z → ℝ≥0∞}
    {D₀ : ProbabilityMeasure Z} {c : ℝ≥0∞}
    (h : ∀ D' ∈ ambiguitySet p ε γ D₀, ∫⁻ z, f z ∂(D' : Measure Z) ≤ c) :
    srWdroELoss p ε γ f D₀ ≤ c := by
  rw [srWdroELoss_def]
  exact iSup₂_le h

/-- Monotonicity of `srWdroELoss` in the adversarial budget, KL budget, and integrand. -/
theorem srWdroELoss_mono [PseudoEMetricSpace Z] {p ε₁ ε₂ γ₁ γ₂ : ℝ≥0}
    (hε : ε₁ ≤ ε₂) (hγ : γ₁ ≤ γ₂) {f₁ f₂ : Z → ℝ≥0∞} (hf : f₁ ≤ f₂)
    (D₀ : ProbabilityMeasure Z) :
    srWdroELoss p ε₁ γ₁ f₁ D₀ ≤ srWdroELoss p ε₂ γ₂ f₂ D₀ := by
  refine srWdroELoss_le fun D' hD' ↦ ?_
  exact (lintegral_mono hf).trans
    (lintegral_le_srWdroELoss (ambiguitySet_mono hε hγ D₀ hD'))

/-- Exact bridge between `srWdroELoss` and `srWdroLoss` for nonnegative integrable losses whose
ambiguity-set expectations are bounded above. -/
theorem srWdroELoss_ofReal_eq_ofReal_srWdroLoss [PseudoEMetricSpace Z] {p ε γ : ℝ≥0}
    {f : Z → ℝ} {D₀ : ProbabilityMeasure Z} (hf_nonneg : ∀ z, 0 ≤ f z)
    (hne : (ambiguitySet p ε γ D₀).Nonempty)
    (hint : ∀ D' ∈ ambiguitySet p ε γ D₀, Integrable f (D' : Measure Z))
    (hbdd : BddAbove ((fun μ : ProbabilityMeasure Z ↦ ∫ z, f z ∂(μ : Measure Z)) ''
      ambiguitySet p ε γ D₀)) :
    srWdroELoss p ε γ (fun z ↦ ENNReal.ofReal (f z)) D₀ =
      ENNReal.ofReal (srWdroLoss p ε γ f D₀) := by
  obtain ⟨M, hM⟩ := hbdd
  have htop : srWdroELoss p ε γ (fun z ↦ ENNReal.ofReal (f z)) D₀ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) (srWdroELoss_le fun μ hμ ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint μ hμ) (.of_forall hf_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hM ⟨μ, hμ, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine srWdroELoss_le fun D' hD' ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint D' hD') (.of_forall hf_nonneg)]
    exact ENNReal.ofReal_le_ofReal (integral_le_srWdroLoss ⟨M, hM⟩ hD')
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine srWdroLoss_le hne fun D' hD' ↦ ?_
    have hl := lintegral_le_srWdroELoss (f := fun z ↦ ENNReal.ofReal (f z)) hD'
    rw [← ofReal_integral_eq_lintegral_ofReal (hint D' hD') (.of_forall hf_nonneg)] at hl
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 hl

end MeasurableLosses

section PointwiseAdversarial

variable {Z : Type*} [PseudoMetricSpace Z]

/-- Pointwise worst-case adversarial loss $\sup_{z' \in B(z; \varepsilon)} f(z')$ on closed
metric balls. -/
noncomputable def advLoss (ε : ℝ≥0) (f : Z → ℝ) (z : Z) : ℝ :=
  sSup (f '' Metric.closedBall z ε)

/-- Definitional equality for `advLoss`. -/
theorem advLoss_def (ε : ℝ≥0) (f : Z → ℝ) (z : Z) :
    advLoss ε f z = sSup (f '' Metric.closedBall z ε) := by
  rfl

/-- Every point in the closed $\varepsilon$-ball around $z$ lower-bounds `advLoss` when `f` is
bounded above on that ball. -/
theorem le_advLoss {ε : ℝ≥0} {f : Z → ℝ} {z z' : Z}
    (hbdd : BddAbove (f '' Metric.closedBall z ε)) (hz' : z' ∈ Metric.closedBall z ε) :
    f z' ≤ advLoss ε f z := by
  rw [advLoss_def]
  exact le_csSup hbdd ⟨z', hz', rfl⟩

/-- Upper bound on `advLoss` from a uniform upper bound on the closed $\varepsilon$-ball. -/
theorem advLoss_le {ε : ℝ≥0} {f : Z → ℝ} {z : Z} {c : ℝ}
    (h : ∀ z' ∈ Metric.closedBall z ε, f z' ≤ c) :
    advLoss ε f z ≤ c := by
  rw [advLoss_def]
  refine csSup_le ⟨f z, z, mem_closedBall_self ε.coe_nonneg, rfl⟩ ?_
  rintro _ ⟨z', hz', rfl⟩
  exact h z' hz'

/-- When a maximizer exists on the closed $\varepsilon$-ball, `advLoss` equals its value. -/
theorem advLoss_eq_of_isMaxOn {ε : ℝ≥0} {f : Z → ℝ} {z z' : Z}
    (hz' : z' ∈ Metric.closedBall z ε) (hmax : IsMaxOn f (Metric.closedBall z ε) z') :
    advLoss ε f z = f z' :=
  le_antisymm (advLoss_le fun w hw ↦ hmax hw)
    (le_advLoss ⟨f z', by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩ hz')

/-- Extended-nonnegative pointwise worst-case adversarial loss over closed balls. -/
noncomputable def advELoss (ε : ℝ≥0) (f : Z → ℝ≥0∞) (z : Z) : ℝ≥0∞ :=
  ⨆ z' ∈ Metric.closedBall z ε, f z'

/-- Definitional equality for `advELoss`. -/
theorem advELoss_def (ε : ℝ≥0) (f : Z → ℝ≥0∞) (z : Z) :
    advELoss ε f z = ⨆ z' ∈ Metric.closedBall z ε, f z' := by
  rfl

/-- Every point in the closed $\varepsilon$-ball around $z$ lower-bounds `advELoss`. -/
theorem le_advELoss {ε : ℝ≥0} {f : Z → ℝ≥0∞} {z z' : Z}
    (hz' : z' ∈ Metric.closedBall z ε) :
    f z' ≤ advELoss ε f z := by
  rw [advELoss_def]
  exact le_iSup₂_of_le z' hz' le_rfl

/-- Upper bound on `advELoss` from a pointwise bound on the closed ball. -/
theorem advELoss_le {ε : ℝ≥0} {f : Z → ℝ≥0∞} {z : Z} {c : ℝ≥0∞}
    (h : ∀ z' ∈ Metric.closedBall z ε, f z' ≤ c) :
    advELoss ε f z ≤ c := by
  rw [advELoss_def]
  exact iSup₂_le h

/-- Bridge between `advELoss` and `advLoss` for nonnegative functions bounded above on closed
balls. -/
theorem advELoss_ofReal_eq_ofReal_advLoss {ε : ℝ≥0} {f : Z → ℝ} {z : Z}
    (hbdd : BddAbove (f '' Metric.closedBall z ε)) :
    advELoss ε (fun w ↦ ENNReal.ofReal (f w)) z = ENNReal.ofReal (advLoss ε f z) := by
  obtain ⟨M, hM⟩ := hbdd
  have htop : advELoss ε (fun w ↦ ENNReal.ofReal (f w)) z ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
      (advELoss_le fun w hw ↦ ENNReal.ofReal_le_ofReal (hM ⟨w, hw, rfl⟩))
  refine le_antisymm ?_ ?_
  · refine advELoss_le fun z' hz' ↦ ENNReal.ofReal_le_ofReal (le_advLoss ⟨M, hM⟩ hz')
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]
    refine advLoss_le fun w hw ↦ ?_
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1
      (le_advELoss (f := fun u ↦ ENNReal.ofReal (f u)) hw)

end PointwiseAdversarial

end Losses

section Discrepancies

variable {Z : Type*} [MeasurableSpace Z]

/-- One-sided Lévy–Prokhorov discrepancy from Appendix A.1:
$\inf \{\tau > 0 \mid \mu(A) \le \nu(A^\tau) + \tau \ \forall A \in \mathcal{B}(\mathcal{Z})\}$,
using the closed metric thickening `Metric.cthickening`. -/
noncomputable def paperLPEDist [PseudoEMetricSpace Z] (μ ν : Measure Z) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ < ⊤ ∧
    ∀ A : Set Z, MeasurableSet A → μ A ≤ ν (Metric.cthickening τ.toReal A) + τ}

/-- Definitional equality for `paperLPEDist`. -/
theorem paperLPEDist_def [PseudoEMetricSpace Z] (μ ν : Measure Z) :
    paperLPEDist μ ν = sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ < ⊤ ∧
      ∀ A : Set Z, MeasurableSet A → μ A ≤ ν (Metric.cthickening τ.toReal A) + τ} := by
  rfl

/-- Upper bound on `paperLPEDist` from a single witness $\tau \in (0, \infty)$. -/
theorem paperLPEDist_le [PseudoEMetricSpace Z] {μ ν : Measure Z} {τ : ℝ≥0∞}
    (hpos : 0 < τ) (htop : τ < ⊤)
    (h : ∀ A : Set Z, MeasurableSet A → μ A ≤ ν (Metric.cthickening τ.toReal A) + τ) :
    paperLPEDist μ ν ≤ τ := by
  rw [paperLPEDist_def]
  exact sInf_le ⟨hpos, htop, h⟩

/-- Lower bound on `paperLPEDist`. -/
theorem le_paperLPEDist [PseudoEMetricSpace Z] {μ ν : Measure Z} {c : ℝ≥0∞}
    (h : ∀ τ : ℝ≥0∞, 0 < τ → τ < ⊤ →
      (∀ A : Set Z, MeasurableSet A → μ A ≤ ν (Metric.cthickening τ.toReal A) + τ) → c ≤ τ) :
    c ≤ paperLPEDist μ ν := by
  rw [paperLPEDist_def]
  exact le_sInf fun τ ⟨h1, h2, h3⟩ ↦ h τ h1 h2 h3

/-- One-sided total variation distance from Appendix A.1:
$\inf \{\tau > 0 \mid \mu(A) \le \nu(A) + \tau \ \forall A \in \mathcal{B}(\mathcal{Z})\}$. -/
noncomputable def paperTVEDist (μ ν : Measure Z) : ℝ≥0∞ :=
  sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ < ⊤ ∧ ∀ A : Set Z, MeasurableSet A → μ A ≤ ν A + τ}

/-- Definitional equality for `paperTVEDist`. -/
theorem paperTVEDist_def (μ ν : Measure Z) :
    paperTVEDist μ ν = sInf {τ : ℝ≥0∞ | 0 < τ ∧ τ < ⊤ ∧
      ∀ A : Set Z, MeasurableSet A → μ A ≤ ν A + τ} := by
  rfl

/-- Upper bound on `paperTVEDist` from a single witness $\tau \in (0, \infty)$. -/
theorem paperTVEDist_le {μ ν : Measure Z} {τ : ℝ≥0∞} (hpos : 0 < τ) (htop : τ < ⊤)
    (h : ∀ A : Set Z, MeasurableSet A → μ A ≤ ν A + τ) :
    paperTVEDist μ ν ≤ τ := by
  rw [paperTVEDist_def]
  exact sInf_le ⟨hpos, htop, h⟩

/-- Lower bound on `paperTVEDist`. -/
theorem le_paperTVEDist {μ ν : Measure Z} {c : ℝ≥0∞}
    (h : ∀ τ : ℝ≥0∞, 0 < τ → τ < ⊤ →
      (∀ A : Set Z, MeasurableSet A → μ A ≤ ν A + τ) → c ≤ τ) :
    c ≤ paperTVEDist μ ν := by
  rw [paperTVEDist_def]
  exact le_sInf fun τ ⟨h1, h2, h3⟩ ↦ h τ h1 h2 h3

/-- Transport-indicator discrepancy $\mathrm{LP}_\varepsilon(\mu, \nu) =
\inf_{\pi \in \Pi(\mu, \nu)} \int \mathbf{1}(d(z, z') > \varepsilon)\, \mathrm{d}\pi$. -/
noncomputable def lpShiftDiscrepancy [EDist Z] (ε : ℝ≥0) (μ ν : Measure Z) : ℝ≥0∞ :=
  TauCeti.transportCost
    (fun z : Z × Z ↦ Set.indicator {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} (fun _ ↦ 1) z)
    μ ν

/-- Definitional equality for `lpShiftDiscrepancy`. -/
theorem lpShiftDiscrepancy_def [EDist Z] (ε : ℝ≥0) (μ ν : Measure Z) :
    lpShiftDiscrepancy ε μ ν = TauCeti.transportCost
      (fun z : Z × Z ↦ Set.indicator {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} (fun _ ↦ 1) z)
      μ ν := by
  rfl

/-- Any coupling bounds `lpShiftDiscrepancy` from above by its excess-distance probability. -/
theorem lpShiftDiscrepancy_le_of_isCoupling [EDist Z] {ε : ℝ≥0} {μ ν : Measure Z}
    {π : Measure (Z × Z)} (hπ : TauCeti.IsCoupling π μ ν)
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) :
    lpShiftDiscrepancy ε μ ν ≤ π {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} := by
  rw [lpShiftDiscrepancy_def]
  refine (TauCeti.transportCost_le_lintegral hπ _).trans_eq ?_
  have hs : MeasurableSet {w : Z × Z | (ε : ℝ≥0∞) < edist w.1 w.2} :=
    hd measurableSet_Ioi
  rw [lintegral_indicator hs, setLIntegral_const, one_mul]

end Discrepancies

section GameTheory

universe u

/-- Regularity and sub-$p$ growth conditions on a loss function $L(\theta, z)$ over
$\Theta_0 \subseteq \Theta$ and $z \in \mathcal{Z}$ (Assumption 8 of the paper). -/
structure LossAssumption {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    (Θ₀ : Set Θ) (p : ℝ≥0) (L : Θ → Z → ℝ) : Prop where
  /-- Nonnegativity of the loss function for all feasible parameters and data points. -/
  nonneg : ∀ θ ∈ Θ₀, ∀ z : Z, 0 ≤ L θ z
  /-- Upper semicontinuity in the data argument $z$. -/
  usc_snd : ∀ θ ∈ Θ₀, UpperSemicontinuous (L θ)
  /-- Lower semicontinuity on $\Theta_0$ in the parameter argument $\theta$. -/
  lsc_fst : ∀ z : Z, LowerSemicontinuousOn (fun θ ↦ L θ z) Θ₀
  /-- Sub-$p$ polynomial growth in the distance to a reference point $z_0 \in \mathcal{Z}$. -/
  growth : ∀ θ ∈ Θ₀, ∃ c > 0, ∃ z₀ : Z, ∃ k : ℝ,
    0 < k ∧ k < p ∧ ∀ z : Z, L θ z ≤ c * (1 + dist z z₀ ^ k)

/-- Unfolding equivalence for `LossAssumption`. -/
theorem lossAssumption_iff {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ} :
    LossAssumption Θ₀ p L ↔
      (∀ θ ∈ Θ₀, ∀ z : Z, 0 ≤ L θ z) ∧
      (∀ θ ∈ Θ₀, UpperSemicontinuous (L θ)) ∧
      (∀ z : Z, LowerSemicontinuousOn (fun θ ↦ L θ z) Θ₀) ∧
      (∀ θ ∈ Θ₀, ∃ c > 0, ∃ z₀ : Z, ∃ k : ℝ,
        0 < k ∧ k < p ∧ ∀ z : Z, L θ z ≤ c * (1 + dist z z₀ ^ k)) :=
  ⟨fun h ↦ ⟨h.nonneg, h.usc_snd, h.lsc_fst, h.growth⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Under `LossAssumption` on a compact space $\mathcal{Z}$, `L θ` is bounded above. -/
theorem LossAssumption.bddAbove_range {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    [CompactSpace Z] {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) {θ : Θ} (hθ : θ ∈ Θ₀) :
    BddAbove (Set.range (L θ)) := by
  simpa only [image_univ] using
    UpperSemicontinuousOn.bddAbove_of_isCompact isCompact_univ
      ((hL.usc_snd θ hθ).upperSemicontinuousOn Set.univ)

/-- Under `LossAssumption` on a compact Borel space $\mathcal{Z}$, `L θ` is integrable against
every finite measure. -/
theorem LossAssumption.integrable {Θ Z : Type*} [TopologicalSpace Θ] [PseudoMetricSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Θ₀ : Set Θ} {p : ℝ≥0} {L : Θ → Z → ℝ}
    (hL : LossAssumption Θ₀ p L) {θ : Θ} (hθ : θ ∈ Θ₀) (μ : Measure Z) [IsFiniteMeasure μ] :
    Integrable (L θ) μ := by
  obtain ⟨M, hM⟩ := hL.bddAbove_range hθ
  refine Integrable.of_mem_Icc (0 : ℝ) M
    (hL.usc_snd θ hθ).measurable.aemeasurable (.of_forall fun z ↦ ?_)
  exact ⟨hL.nonneg θ hθ z, hM ⟨z, rfl⟩⟩

/-- Follower's best-response set $\mathrm{BR}(Y, f, x) = \arg\max_{y \in Y} f(x, y)$ for a
zero-sum objective where the leader minimizes $f$ and the follower maximizes $f$. -/
def bestResponse {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ) (x : E₁) : Set E₂ :=
  {y ∈ Y | IsMaxOn (f x) Y y}

/-- Definitional equality for `bestResponse`. -/
theorem bestResponse_def {E₁ E₂ : Type*} (Y : Set E₂) (f : E₁ → E₂ → ℝ) (x : E₁) :
    bestResponse Y f x = {y ∈ Y | IsMaxOn (f x) Y y} := by
  rfl

/-- Membership characterization in `bestResponse`. -/
@[simp, grind =]
theorem mem_bestResponse_iff {E₁ E₂ : Type*} {Y : Set E₂} {f : E₁ → E₂ → ℝ} {x : E₁}
    {y : E₂} :
    y ∈ bestResponse Y f x ↔ y ∈ Y ∧ IsMaxOn (f x) Y y := by
  rfl

/-- Stackelberg equilibrium $(x^*, y^*) \in X \times Y$ for a zero-sum game in which the leader
moves first in $X$ to minimize the follower's best-response payoff and the follower maximizes $f$
in $Y$. -/
def IsStackelbergEquilibriumOn {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : Prop :=
  x ∈ X ∧ y ∈ bestResponse Y f x ∧ ∀ x' ∈ X, ∀ y' ∈ bestResponse Y f x', f x y ≤ f x' y'

/-- Definitional equality for `IsStackelbergEquilibriumOn`. -/
theorem isStackelbergEquilibriumOn_def {E₁ E₂ : Type*} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    IsStackelbergEquilibriumOn X Y f x y ↔
      x ∈ X ∧ y ∈ bestResponse Y f x ∧ ∀ x' ∈ X, ∀ y' ∈ bestResponse Y f x', f x y ≤ f x' y' := by
  rfl

/-- Unfolding characterization of `IsStackelbergEquilibriumOn`. -/
@[simp, grind =]
theorem isStackelbergEquilibriumOn_iff {E₁ E₂ : Type*} {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} :
    IsStackelbergEquilibriumOn X Y f x y ↔
      x ∈ X ∧ y ∈ bestResponse Y f x ∧ ∀ x' ∈ X, ∀ y' ∈ bestResponse Y f x', f x y ≤ f x' y' := by
  rfl

/-- Two-player zero-sum Nash equilibrium `(x, y)` on `X × Y` for minimizing player $0$ and
maximizing player $1$, defined via `GameTheory.IsNashEquilibriumOn`. -/
def IsZeroSumNashEquilibriumOn {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : Prop :=
  GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet X Y) (GameTheory.zeroSumPayoff f)
    (GameTheory.twoPlayerProfile x y)

/-- Definitional equality for `IsZeroSumNashEquilibriumOn`. -/
theorem isZeroSumNashEquilibriumOn_def {E₁ E₂ : Type u} (X : Set E₁) (Y : Set E₂)
    (f : E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    IsZeroSumNashEquilibriumOn X Y f x y =
      GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet X Y) (GameTheory.zeroSumPayoff f)
        (GameTheory.twoPlayerProfile x y) := by
  rfl

/-- Equivalence between `IsZeroSumNashEquilibriumOn` and Mathlib's `IsSaddlePointOn`. -/
@[simp, grind =]
theorem isZeroSumNashEquilibriumOn_iff_isSaddlePointOn {E₁ E₂ : Type u} {X : Set E₁}
    {Y : Set E₂} {f : E₁ → E₂ → ℝ} {x : E₁} {y : E₂} :
    IsZeroSumNashEquilibriumOn X Y f x y ↔
      x ∈ X ∧ y ∈ Y ∧ IsSaddlePointOn X Y f x y := by
  rw [isZeroSumNashEquilibriumOn_def]
  exact GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn

end GameTheory

section StrongDuality

section DualIntegrand

/-- Extended-real KL dual integrand
$\beta \log(\beta / (\eta - v)) + (\gamma - 1)\beta + \eta$, returning $\eta$ at $\beta = 0$
and $\top$ when $\beta > 0$ and $v \ge \eta$ so Lean's totalized `log 0 = 0` never corrupts the
boundary $\eta = \max L$. -/
noncomputable def klDualIntegrand (γ : ℝ≥0) (β η v : ℝ) : EReal :=
  if β = 0 then (η : EReal)
  else if v < η then ((β * Real.log (β / (η - v)) + ((γ : ℝ) - 1) * β + η : ℝ) : EReal)
  else ⊤

/-- Definitional equality for `klDualIntegrand`. -/
theorem klDualIntegrand_def (γ : ℝ≥0) (β η v : ℝ) :
    klDualIntegrand γ β η v =
      if β = 0 then (η : EReal)
      else if v < η then ((β * Real.log (β / (η - v)) + ((γ : ℝ) - 1) * β + η : ℝ) : EReal)
      else ⊤ := by
  rfl

/-- Value of `klDualIntegrand` at $\beta = 0$. -/
@[simp]
theorem klDualIntegrand_zero (γ : ℝ≥0) (η v : ℝ) : klDualIntegrand γ 0 η v = (η : EReal) := by
  rw [klDualIntegrand_def]
  simp

/-- Value of `klDualIntegrand` on the open interior $\beta \ne 0$ and $v < \eta$. -/
theorem klDualIntegrand_of_lt {γ : ℝ≥0} {β η v : ℝ} (hβ : β ≠ 0) (hv : v < η) :
    klDualIntegrand γ β η v =
      ((β * Real.log (β / (η - v)) + ((γ : ℝ) - 1) * β + η : ℝ) : EReal) := by
  rw [klDualIntegrand_def]
  simp [hβ, hv]

/-- Value of `klDualIntegrand` when $\beta \ne 0$ and $v \ge \eta$. -/
theorem klDualIntegrand_of_ge {γ : ℝ≥0} {β η v : ℝ} (hβ : β ≠ 0) (hv : η ≤ v) :
    klDualIntegrand γ β η v = ⊤ := by
  rw [klDualIntegrand_def]
  simp [hβ, not_lt.2 hv]

/-- Inner Wasserstein-dualized KL integrand
$\varphi(\lambda, \beta, \eta, z) = \sup_{\xi \in \mathcal{Z}}
\left\{\beta \log\frac{\beta}{\eta - f(\xi)} + (\gamma - 1)\beta + \eta -
\lambda d(z, \xi)^p\right\}$
in `EReal`. -/
noncomputable def srWdroDualInner {Z : Type*} [PseudoMetricSpace Z] (p γ : ℝ≥0) (f : Z → ℝ)
    (l β η : ℝ) (z : Z) : EReal :=
  ⨆ ξ : Z, klDualIntegrand γ β η (f ξ) - ((l * dist z ξ ^ (p : ℝ) : ℝ) : EReal)

/-- Definitional equality for `srWdroDualInner`. -/
theorem srWdroDualInner_def {Z : Type*} [PseudoMetricSpace Z] (p γ : ℝ≥0) (f : Z → ℝ)
    (l β η : ℝ) (z : Z) :
    srWdroDualInner p γ f l β η z =
      ⨆ ξ : Z, klDualIntegrand γ β η (f ξ) - ((l * dist z ξ ^ (p : ℝ) : ℝ) : EReal) := by
  rfl

end DualIntegrand

section DualObjectives

variable {Z : Type*} [MeasurableSpace Z]

/-- Extended-real KL dual objective
$\int \beta \log(\beta / (\eta - f(\xi)))\, \mathrm{d}\mu(\xi) + (\gamma - 1)\beta + \eta$,
returning $\eta$ at $\beta = 0$, the exact Bochner integral when $f$ lies uniformly below $\eta$,
the monotone limit as $\eta - f$ is regularized when $f < \eta$ pointwise, and $\top$ otherwise. -/
noncomputable def klDualObj (γ : ℝ≥0) (f : Z → ℝ) (μ : ProbabilityMeasure Z) (β η : ℝ) :
    EReal := by
  classical
  exact if β = 0 then (η : EReal)
    else if ∃ τ > 0, ∀ z, f z + τ ≤ η then
      ((∫ z, β * Real.log (β / (η - f z)) ∂(μ : Measure Z) +
        ((γ : ℝ) - 1) * β + η : ℝ) : EReal)
    else if ∀ z, f z < η then
      ⨆ n : ℕ, ((∫ z, β * Real.log (β / (η - min (f z) (η - (n + 1 : ℝ)⁻¹)))
          ∂(μ : Measure Z) + ((γ : ℝ) - 1) * β + η : ℝ) : EReal)
    else ⊤

/-- Value of `klDualObj` at $\beta = 0$. -/
@[simp]
theorem klDualObj_zero (γ : ℝ≥0) (f : Z → ℝ) (μ : ProbabilityMeasure Z) (η : ℝ) :
    klDualObj γ f μ 0 η = (η : EReal) := by
  classical
  simp [klDualObj]

/-- Value of `klDualObj` when $\beta \ne 0$ and $\eta$ has a uniform margin $\tau > 0$ above
$f$. -/
theorem klDualObj_of_pos_margin {γ : ℝ≥0} {f : Z → ℝ} {μ : ProbabilityMeasure Z} {β η : ℝ}
    (hβ : β ≠ 0) (hmargin : ∃ τ > 0, ∀ z, f z + τ ≤ η) :
    klDualObj γ f μ β η =
      ((∫ z, β * Real.log (β / (η - f z)) ∂(μ : Measure Z) +
        ((γ : ℝ) - 1) * β + η : ℝ) : EReal) := by
  classical
  simp [klDualObj, hβ, hmargin]

/-- Value of `klDualObj` when $\beta \ne 0$ and $f$ fails to stay strictly below $\eta$. -/
theorem klDualObj_of_not_forall_lt {γ : ℝ≥0} {f : Z → ℝ} {μ : ProbabilityMeasure Z} {β η : ℝ}
    (hβ : β ≠ 0) (hlt : ¬ ∀ z, f z < η) :
    klDualObj γ f μ β η = ⊤ := by
  classical
  have hmargin : ¬ ∃ τ > 0, ∀ z, f z + τ ≤ η := by
    rintro ⟨τ, hτ, h⟩
    exact hlt fun z ↦ by linarith [h z]
  simp [klDualObj, hβ, hmargin, hlt]

/-- Outer dual objective $\lambda \varepsilon^p + \mathbb{E}_{\mathcal{D}_0}[\varphi(\lambda,
\beta, \eta, z)]$ in `EReal`, returning $\top$ when $\beta \ne 0$ and $\eta$ fails to uniformly
separate $f$ on $\mathcal{Z}$. -/
noncomputable def srWdroDualObj [PseudoMetricSpace Z] (p ε γ : ℝ≥0) (f : Z → ℝ)
    (D₀ : ProbabilityMeasure Z) (l β η : ℝ) : EReal := by
  classical
  exact if β = 0 then ((l * (ε : ℝ) ^ (p : ℝ) + η : ℝ) : EReal)
    else if ∃ τ > 0, ∀ ξ, f ξ + τ ≤ η then
      ((l * (ε : ℝ) ^ (p : ℝ) +
        ∫ z, (srWdroDualInner p γ f l β η z).toReal ∂(D₀ : Measure Z) : ℝ) : EReal)
    else ⊤

/-- Value of `srWdroDualObj` at $\beta = 0$. -/
@[simp]
theorem srWdroDualObj_zero [PseudoMetricSpace Z] (p ε γ : ℝ≥0) (f : Z → ℝ)
    (D₀ : ProbabilityMeasure Z) (l η : ℝ) :
    srWdroDualObj p ε γ f D₀ l 0 η = ((l * (ε : ℝ) ^ (p : ℝ) + η : ℝ) : EReal) := by
  classical
  simp [srWdroDualObj]

/-- Value of `srWdroDualObj` when $\beta \ne 0$ and $\eta$ has a uniform margin $\tau > 0$
above $f$. -/
theorem srWdroDualObj_of_pos_margin [PseudoMetricSpace Z] {p ε γ : ℝ≥0} {f : Z → ℝ}
    {D₀ : ProbabilityMeasure Z} {l β η : ℝ} (hβ : β ≠ 0)
    (hmargin : ∃ τ > 0, ∀ ξ, f ξ + τ ≤ η) :
    srWdroDualObj p ε γ f D₀ l β η =
      ((l * (ε : ℝ) ^ (p : ℝ) +
        ∫ z, (srWdroDualInner p γ f l β η z).toReal ∂(D₀ : Measure Z) : ℝ) : EReal) := by
  classical
  simp [srWdroDualObj, hβ, hmargin]

/-- Value of `srWdroDualObj` when $\beta \ne 0$ and $\eta$ lacks a uniform positive margin
above $f$. -/
theorem srWdroDualObj_of_not_pos_margin [PseudoMetricSpace Z] {p ε γ : ℝ≥0} {f : Z → ℝ}
    {D₀ : ProbabilityMeasure Z} {l β η : ℝ} (hβ : β ≠ 0)
    (hmargin : ¬ ∃ τ > 0, ∀ ξ, f ξ + τ ≤ η) :
    srWdroDualObj p ε γ f D₀ l β η = ⊤ := by
  classical
  simp [srWdroDualObj, hβ, hmargin]

end DualObjectives

end StrongDuality

section ClassificationReformulation

/-- Sample-shift transportation cost on product feature–label pairs $(x, y) \in \mathcal{X} \times
\mathcal{Y}$: $d(z, z') = d_{\mathcal{X}}(x, x') + M \cdot \mathbf{1}\{y \ne y'\}$. -/
def sampleShiftDist {X Y : Type*} [DecidableEq Y] (dX : X → X → ℝ) (M : ℝ)
    (z z' : X × Y) : ℝ :=
  dX z.1 z'.1 + if z.2 = z'.2 then 0 else M

/-- Definitional equality for `sampleShiftDist`. -/
theorem sampleShiftDist_def {X Y : Type*} [DecidableEq Y] (dX : X → X → ℝ) (M : ℝ) :
    sampleShiftDist dX M = fun z z' : X × Y ↦ dX z.1 z'.1 + if z.2 = z'.2 then 0 else M := by
  rfl

/-- Evaluation of `sampleShiftDist`. -/
@[simp]
theorem sampleShiftDist_apply {X Y : Type*} [DecidableEq Y] (dX : X → X → ℝ) (M : ℝ)
    (z z' : X × Y) :
    sampleShiftDist dX M z z' = dX z.1 z'.1 + if z.2 = z'.2 then 0 else M := by
  rfl

/-- Temperature-scaled UDR feature cost:
$\widehat{d}_{\mathcal{X}}(x, x') = d_{\mathcal{X}}(x, x')$ when $d_{\mathcal{X}}(x, x') <
\varepsilon$, and $\varepsilon + (d_{\mathcal{X}}(x, x') - \varepsilon) / \tau$ otherwise. -/
noncomputable def tempScaledDist {X : Type*} (dX : X → X → ℝ) (ε τ : ℝ) (x x' : X) : ℝ :=
  if dX x x' < ε then dX x x' else ε + (dX x x' - ε) / τ

/-- Definitional equality for `tempScaledDist`. -/
theorem tempScaledDist_def {X : Type*} (dX : X → X → ℝ) (ε τ : ℝ) :
    tempScaledDist dX ε τ = fun x x' : X ↦
      if dX x x' < ε then dX x x' else ε + (dX x x' - ε) / τ := by
  rfl

/-- Evaluation of `tempScaledDist`. -/
@[simp]
theorem tempScaledDist_apply {X : Type*} (dX : X → X → ℝ) (ε τ : ℝ) (x x' : X) :
    tempScaledDist dX ε τ x x' =
      if dX x x' < ε then dX x x' else ε + (dX x x' - ε) / τ := by
  rfl

/-- Finite-sample KL-reweighted adversarial objective over empirical weights $q_i = 1 / n$ and
perturbed weights $p_i > 0$ satisfying $\sum p_i = 1$ and $\sum q_i \log(q_i / p_i) \le \gamma$
for positive sample size $n > 0$. -/
noncomputable def empiricalKlApproxLoss (n : ℕ) (γ : ℝ≥0) (v : Fin n → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ p : Fin n → ℝ,
    (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, ((n : ℝ)⁻¹) * Real.log (((n : ℝ)⁻¹) / p i) ≤ (γ : ℝ)) ∧
      s = ∑ i, p i * v i}

/-- Definitional equality for `empiricalKlApproxLoss`. -/
theorem empiricalKlApproxLoss_def (n : ℕ) (γ : ℝ≥0) (v : Fin n → ℝ) :
    empiricalKlApproxLoss n γ v =
      sSup {s : ℝ | ∃ p : Fin n → ℝ,
        (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
          (∑ i, ((n : ℝ)⁻¹) * Real.log (((n : ℝ)⁻¹) / p i) ≤ (γ : ℝ)) ∧
          s = ∑ i, p i * v i} := by
  rfl

/-- Lower bound on `empiricalKlApproxLoss` from a feasible weight vector `p`. -/
theorem sum_mul_le_empiricalKlApproxLoss {n : ℕ} (hn : 0 < n) {γ : ℝ≥0} {v p : Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hkl : ∑ i, ((n : ℝ)⁻¹) * Real.log (((n : ℝ)⁻¹) / p i) ≤ (γ : ℝ)) :
    ∑ i, p i * v i ≤ empiricalKlApproxLoss n γ v := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ.sup' hne (fun i ↦ |v i|))
  have hbdd : BddAbove {s : ℝ | ∃ q : Fin n → ℝ,
      (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
        (∑ i, ((n : ℝ)⁻¹) * Real.log (((n : ℝ)⁻¹) / q i) ≤ (γ : ℝ)) ∧
        s = ∑ i, q i * v i} := by
    refine ⟨M, ?_⟩
    rintro s ⟨q, hq_pos, hq_sum, -, rfl⟩
    calc ∑ i, q i * v i
        ≤ ∑ i, q i * M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hq_pos i).le
          exact (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |v j|) hi)
      _ = M := by rw [← Finset.sum_mul, hq_sum, one_mul]
  rw [empiricalKlApproxLoss_def]
  exact le_csSup hbdd ⟨p, hp_pos, hp_sum, hkl, rfl⟩

end ClassificationReformulation

end Papers.arxiv_2503_04315
