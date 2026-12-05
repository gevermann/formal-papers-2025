module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Assimilative Causal Inference and Causal Influence Range Metrics

Core information-theoretic framework for Assimilative Causal Inference (ACI) and forward/backward
Causal Influence Range (CIR) metrics on canonical `MeasureTheory.ProbabilityMeasure` posteriors
using `InformationTheory.klDiv`, together with weak lower semicontinuity / Borel measurability,
conditional ACI via infinite ancillary observation variance (`Matrix.fromBlocks` precision limit),
and `[0, 1]` layer-cake integral identities.

## Main declarations

* `Papers.arxiv_2510_21889.aciDivergence`, `Papers.arxiv_2510_21889.aciMetric`,
  `Papers.arxiv_2510_21889.HasAssimilativeCausality`: ACI relative-entropy metric and criterion.
* `Papers.arxiv_2510_21889.cirMetric`, `Papers.arxiv_2510_21889.forwardCirMetric`,
  `Papers.arxiv_2510_21889.backwardCirMetric`,
  `Papers.arxiv_2510_21889.completeBackwardCirMetric`: lagged smoother discrepancy metrics.
* `Papers.arxiv_2510_21889.lowerSemicontinuousOn_forwardCirMetric`,
  `Papers.arxiv_2510_21889.measurableOn_forwardCirMetric`,
  `Papers.arxiv_2510_21889.measurableOn_backwardCirMetric`,
  `Papers.arxiv_2510_21889.measurableOn_completeBackwardCirMetric`: regularity and measurability.
* `Papers.arxiv_2510_21889.condPosteriorLim`, `Papers.arxiv_2510_21889.condAciDivergence`,
  `Papers.arxiv_2510_21889.condAciMetric`,
  `Papers.arxiv_2510_21889.HasCondAssimilativeCausality`,
  `Papers.arxiv_2510_21889.condPosteriorLim_eq_of_tendsto`,
  `Papers.arxiv_2510_21889.condAciDivergence_eq_of_tendsto`,
  `Papers.arxiv_2510_21889.condAciMetric_eq_of_tendsto`,
  `Papers.arxiv_2510_21889.hasCondAssimilativeCausality_iff_of_tendsto`,
  `Papers.arxiv_2510_21889.hasCondAssimilativeCausality_iff_ne_of_tendsto`,
  `Papers.arxiv_2510_21889.condAciDivergence_le_liminf`,
  `Papers.arxiv_2510_21889.eventually_posDef_fromBlocks_add_smul`,
  `Papers.arxiv_2510_21889.tendsto_inv_fromBlocks_add_smul`: conditional ACI weak limits,
  weak lower semicontinuity inequality, and precision-matrix zeroing limit under infinite
  ancillary variance.
* `Papers.arxiv_2510_21889.intervalIntegral_zero_one_eq_meas_lt`,
  `Papers.arxiv_2510_21889.intervalIntegral_zero_one_eq_one_sub_meas_le`: `[0, 1]` layer-cake
  identities.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.2, Eqs. (2)–(4): `aciDivergence`, `aciMetric`,
    `HasAssimilativeCausality`.
  - Section 2.3.1, Eq. (5): `cirMetric`.
  - Section 2.3.2, Eq. (6): `forwardCirMetric`.
  - Section 2.3.4, Eqs. (13)–(14): `backwardCirMetric`,
    `completeBackwardCirMetric`.
  - Appendix A, Eqs. (27)–(30): `condPosteriorLim`,
    `condAciDivergence`, `condAciMetric`, `HasCondAssimilativeCausality`,
    `condPosteriorLim_eq_of_tendsto`, `condAciDivergence_eq_of_tendsto`,
    `condAciMetric_eq_of_tendsto`, `hasCondAssimilativeCausality_iff_of_tendsto`,
    `hasCondAssimilativeCausality_iff_ne_of_tendsto`, `condAciDivergence_le_liminf`,
    `eventually_posDef_fromBlocks_add_smul`, `tendsto_inv_fromBlocks_add_smul`.
  - Appendix B & Appendix C: `lowerSemicontinuousOn_forwardCirMetric`,
    `measurableOn_*`.
-/

public section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2510_21889

/-! ### 1. Assimilative Causal Inference (ACI) and CIR Metrics -/

section ACIMetrics

variable {E : Type*} [MeasurableSpace E]

/-- Extended-nonnegative relative entropy $\mathcal{P}(p^{\mathrm{s}}, p^{\mathrm{f}})$ between
smoother and filter posterior probability measures. -/
@[expose]
noncomputable def aciDivergence (pSmoother pFilter : ProbabilityMeasure E) : ℝ≥0∞ :=
  klDiv (pSmoother : Measure E) (pFilter : Measure E)

/-- Definitional unfolding of `aciDivergence`. -/
theorem aciDivergence_def (pSmoother pFilter : ProbabilityMeasure E) :
    aciDivergence pSmoother pFilter = klDiv (pSmoother : Measure E) (pFilter : Measure E) :=
  rfl

/-- Real-valued ACI metric $\mathcal{P}(p^{\mathrm{s}}, p^{\mathrm{f}}) \in [0, \infty)$ when finite
(totalized to `0` if `aciDivergence = ⊤`). -/
@[expose]
noncomputable def aciMetric (pSmoother pFilter : ProbabilityMeasure E) : ℝ :=
  (aciDivergence pSmoother pFilter).toReal

/-- Definitional unfolding of `aciMetric`. -/
theorem aciMetric_def (pSmoother pFilter : ProbabilityMeasure E) :
    aciMetric pSmoother pFilter = (aciDivergence pSmoother pFilter).toReal :=
  rfl

/-- Assimilative causal relation $\mathbf{y}(t) \to \mathbf{x}$ holds when incorporating future
observations strictly reduces posterior uncertainty (`0 < klDiv pSmoother pFilter`). -/
@[expose]
def HasAssimilativeCausality (pSmoother pFilter : ProbabilityMeasure E) : Prop :=
  0 < aciDivergence pSmoother pFilter

/-- Definitional unfolding of `HasAssimilativeCausality`. -/
@[simp]
theorem hasAssimilativeCausality_iff (pSmoother pFilter : ProbabilityMeasure E) :
    HasAssimilativeCausality pSmoother pFilter ↔ 0 < aciDivergence pSmoother pFilter :=
  Iff.rfl

/-- Relative entropy between a probability measure and itself vanishes. -/
@[simp]
theorem aciDivergence_self (p : ProbabilityMeasure E) : aciDivergence p p = 0 := by
  simp [aciDivergence_def]

/-- The real-valued ACI metric between a probability measure and itself vanishes. -/
@[simp]
theorem aciMetric_self (p : ProbabilityMeasure E) : aciMetric p p = 0 := by
  simp [aciMetric_def]

/-- The real-valued ACI metric is always nonnegative. -/
theorem aciMetric_nonneg (pSmoother pFilter : ProbabilityMeasure E) :
    0 ≤ aciMetric pSmoother pFilter :=
  ENNReal.toReal_nonneg

/-- Assimilative causality holds if and only if the smoother and filter laws differ. -/
theorem hasAssimilativeCausality_iff_ne (pSmoother pFilter : ProbabilityMeasure E) :
    HasAssimilativeCausality pSmoother pFilter ↔ pSmoother ≠ pFilter := by
  rw [hasAssimilativeCausality_iff, pos_iff_ne_zero, ne_eq, aciDivergence_def, klDiv_eq_zero_iff]
  exact Subtype.coe_injective.eq_iff.not

/-- When the relative entropy is finite, `HasAssimilativeCausality` is equivalent to strict
positivity of the real-valued `aciMetric`. -/
theorem hasAssimilativeCausality_iff_aciMetric_pos {pSmoother pFilter : ProbabilityMeasure E}
    (hfin : aciDivergence pSmoother pFilter ≠ ⊤) :
    HasAssimilativeCausality pSmoother pFilter ↔ 0 < aciMetric pSmoother pFilter := by
  rw [hasAssimilativeCausality_iff, aciMetric_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h ↦ ⟨h, lt_top_iff_ne_top.mpr hfin⟩, fun h ↦ h.1⟩

/-- The CIR metric $\delta(t, T') := \mathcal{P}(p(\mathbf{y}(t) \mid \mathbf{x}(s \le T)),
p(\mathbf{y}(t) \mid \mathbf{x}(s \le T')))$ comparing the complete smoother at horizon `T` against
the lagged smoother at `T'`. -/
@[expose]
noncomputable def cirMetric (P : ℝ → ℝ → ProbabilityMeasure E) (T t T' : ℝ) : ℝ :=
  aciMetric (P t T) (P t T')

/-- Definitional unfolding of `cirMetric`. -/
theorem cirMetric_def (P : ℝ → ℝ → ProbabilityMeasure E) (T t T' : ℝ) :
    cirMetric P T t T' = aciMetric (P t T) (P t T') :=
  rfl

/-- The CIR metric is nonnegative. -/
theorem cirMetric_nonneg (P : ℝ → ℝ → ProbabilityMeasure E) (T t T' : ℝ) :
    0 ≤ cirMetric P T t T' :=
  aciMetric_nonneg _ _

/-- At the full horizon `T' = T`, the CIR metric vanishes. -/
@[simp]
theorem cirMetric_self (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    cirMetric P T t T = 0 :=
  aciMetric_self _

/-- At `T' = t`, `cirMetric P T t t` recovers the ACI metric between smoother and filter. -/
theorem cirMetric_diag_eq_aciMetric (P : ℝ → ℝ → ProbabilityMeasure E) (T t : ℝ) :
    cirMetric P T t t = aciMetric (P t T) (P t t) :=
  rfl

/-- Normalized forward CIR metric $\delta^{\mathrm{f}}(\tau; t) := \delta(t, t + \tau(T - t))$ for
$\tau \in [0, 1]$. -/
@[expose]
noncomputable def forwardCirMetric (P : ℝ → ℝ → ProbabilityMeasure E) (T t τ : ℝ) : ℝ :=
  cirMetric P T t (t + τ * (T - t))

/-- Definitional unfolding of `forwardCirMetric`. -/
theorem forwardCirMetric_def (P : ℝ → ℝ → ProbabilityMeasure E) (T t τ : ℝ) :
    forwardCirMetric P T t τ = cirMetric P T t (t + τ * (T - t)) :=
  rfl

/-- The forward CIR metric is nonnegative. -/
theorem forwardCirMetric_nonneg (P : ℝ → ℝ → ProbabilityMeasure E) (T t τ : ℝ) :
    0 ≤ forwardCirMetric P T t τ :=
  cirMetric_nonneg P T t _

/-- Normalized backward CIR metric $\delta^{\mathrm{b}}(\tau; T') := |\delta(\tau T', T') -
\delta(0, T')|$ for $\tau \in [0, 1]$. -/
@[expose]
noncomputable def backwardCirMetric (P : ℝ → ℝ → ProbabilityMeasure E) (T T' τ : ℝ) : ℝ :=
  |cirMetric P T (τ * T') T' - cirMetric P T 0 T'|

/-- Definitional unfolding of `backwardCirMetric`. -/
theorem backwardCirMetric_def (P : ℝ → ℝ → ProbabilityMeasure E) (T T' τ : ℝ) :
    backwardCirMetric P T T' τ = |cirMetric P T (τ * T') T' - cirMetric P T 0 T'| :=
  rfl

/-- The backward CIR metric is nonnegative. -/
theorem backwardCirMetric_nonneg (P : ℝ → ℝ → ProbabilityMeasure E) (T T' τ : ℝ) :
    0 ≤ backwardCirMetric P T T' τ :=
  abs_nonneg _

/-- At initial normalized time $\tau = 0$, the backward CIR metric vanishes by construction. -/
@[simp]
theorem backwardCirMetric_zero (P : ℝ → ℝ → ProbabilityMeasure E) (T T' : ℝ) :
    backwardCirMetric P T T' 0 = 0 := by
  simp [backwardCirMetric_def]

/-- At the complete-information horizon $T' = T$, the backward CIR metric vanishes. -/
@[simp]
theorem backwardCirMetric_self (P : ℝ → ℝ → ProbabilityMeasure E) (T τ : ℝ) :
    backwardCirMetric P T T τ = 0 := by
  simp [backwardCirMetric_def]

/-- Complete backward CIR metric $\lim_{T' \to T^-} \delta^{\mathrm{b}}(\tau; T')$ in the limit of
complete information incorporation. -/
@[expose]
noncomputable def completeBackwardCirMetric (P : ℝ → ℝ → ProbabilityMeasure E)
    (T τ : ℝ) : ℝ :=
  limUnder (𝓝[<] T) (fun T' ↦ backwardCirMetric P T T' τ)

/-- Definitional unfolding of `completeBackwardCirMetric`. -/
theorem completeBackwardCirMetric_def (P : ℝ → ℝ → ProbabilityMeasure E) (T τ : ℝ) :
    completeBackwardCirMetric P T τ = limUnder (𝓝[<] T) (fun T' ↦ backwardCirMetric P T T' τ) :=
  rfl

/-- Evaluation of `completeBackwardCirMetric` from a left-limit witness as $T' \to T^-$. -/
theorem completeBackwardCirMetric_eq_of_tendsto {P : ℝ → ℝ → ProbabilityMeasure E} {T τ L : ℝ}
    (hL : Tendsto (fun T' ↦ backwardCirMetric P T T' τ) (𝓝[<] T) (𝓝 L)) :
    completeBackwardCirMetric P T τ = L :=
  hL.limUnder_eq

/-- Nonnegativity of `completeBackwardCirMetric` whenever the left limit as $T' \to T^-$ exists. -/
theorem completeBackwardCirMetric_nonneg {P : ℝ → ℝ → ProbabilityMeasure E} {T τ : ℝ}
    (hL : ∃ L, Tendsto (fun T' ↦ backwardCirMetric P T T' τ) (𝓝[<] T) (𝓝 L)) :
    0 ≤ completeBackwardCirMetric P T τ := by
  rcases hL with ⟨L, hL⟩
  rw [completeBackwardCirMetric_eq_of_tendsto hL]
  exact ge_of_tendsto hL (Eventually.of_forall fun T' ↦ backwardCirMetric_nonneg P T T' τ)

/-- At $\tau = 0$, the complete backward CIR metric vanishes. -/
@[simp]
theorem completeBackwardCirMetric_zero (P : ℝ → ℝ → ProbabilityMeasure E) (T : ℝ) :
    completeBackwardCirMetric P T 0 = 0 :=
  completeBackwardCirMetric_eq_of_tendsto (by
    simp only [backwardCirMetric_zero]
    exact tendsto_const_nhds)

end ACIMetrics

/-! ### 2. Weak Lower Semicontinuity and Measurability of CIR Metrics -/

section Measurability

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Composition of `aciDivergence` with weakly continuous families of posterior probability
measures is lower semicontinuous. -/
theorem lowerSemicontinuousOn_aciDivergence_pair {s : Set ℝ}
    {γ₁ γ₂ : ℝ → ProbabilityMeasure E}
    (hγ₁ : ContinuousOn γ₁ s) (hγ₂ : ContinuousOn γ₂ s) :
    LowerSemicontinuousOn (fun τ ↦ aciDivergence (γ₁ τ) (γ₂ τ)) s := by
  have hlsc : LowerSemicontinuous fun p : ProbabilityMeasure E × ProbabilityMeasure E ↦
      klDiv (p.1 : Measure E) (p.2 : Measure E) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure
  exact (hlsc.lowerSemicontinuousOn univ).comp (hγ₁.prodMk hγ₂) fun _ _ ↦ trivial

/-- When the lagged smoother posterior `T' ↦ P t T'` is weakly continuous on `[t, T]` and has
finite relative entropy against `P t T`, `forwardCirMetric P T t` is lower semicontinuous on
`[0, 1]`. -/
theorem lowerSemicontinuousOn_forwardCirMetric {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hcont : ContinuousOn (P t) (Icc t T))
    (hfin : ∀ τ ∈ Icc (0 : ℝ) 1,
      aciDivergence (P t T) (P t (t + τ * (T - t))) ≠ ⊤) :
    LowerSemicontinuousOn (forwardCirMetric P T t) (Icc 0 1) := by
  have haff : ContinuousOn (fun τ : ℝ ↦ t + τ * (T - t)) (Icc 0 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hmap : MapsTo (fun τ : ℝ ↦ t + τ * (T - t)) (Icc 0 1) (Icc t T) := by
    intro τ hτ
    refine ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hdiv : LowerSemicontinuousOn
      (fun τ ↦ aciDivergence (P t T) (P t (t + τ * (T - t)))) (Icc 0 1) :=
    lowerSemicontinuousOn_aciDivergence_pair continuousOn_const (hcont.comp haff hmap)
  intro τ hτ r hr
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun x ↦ lt_of_lt_of_le hr0 (forwardCirMetric_nonneg P T t x)
  · have hτ_lt : (ENNReal.ofReal r : ℝ≥0∞) < aciDivergence (P t T) (P t (t + τ * (T - t))) := by
      rw [forwardCirMetric_def, cirMetric_def, aciMetric_def] at hr
      rw [← ENNReal.ofReal_toReal (hfin τ hτ)]
      exact (ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hr)).mpr hr
    filter_upwards [hdiv τ hτ (ENNReal.ofReal r) hτ_lt, self_mem_nhdsWithin] with x hx hxI
    have hx_fin := hfin x hxI
    rw [forwardCirMetric_def, cirMetric_def, aciMetric_def]
    rw [← ENNReal.ofReal_toReal hx_fin] at hx
    exact (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hx
      exact not_lt_of_ge zero_le hx)).mp hx

/-- Unconditional Borel measurability of `forwardCirMetric P T t` on `Icc (0 : ℝ) 1` when
`T' ↦ P t T'` is weakly continuous on `[t, T]`. -/
theorem measurableOn_forwardCirMetric {P : ℝ → ℝ → ProbabilityMeasure E} {T t : ℝ}
    (htT : t ≤ T) (hcont : ContinuousOn (P t) (Icc t T)) :
    Measurable (fun τ : Icc (0 : ℝ) 1 ↦ forwardCirMetric P T t τ) := by
  have haff : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ t + (τ : ℝ) * (T - t)) :=
    continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hmap : ∀ τ : Icc (0 : ℝ) 1, t + (τ : ℝ) * (T - t) ∈ Icc t T := fun τ ↦
    ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩
  have hP : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ P t (t + (τ : ℝ) * (T - t))) :=
    hcont.comp_continuous haff hmap
  have hlsc : LowerSemicontinuous
      (fun τ : Icc (0 : ℝ) 1 ↦ aciDivergence (P t T) (P t (t + (τ : ℝ) * (T - t)))) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp (continuous_const.prodMk hP)
  exact ENNReal.measurable_toReal.comp hlsc.measurable

/-- Borel measurability of `backwardCirMetric P T T'` on `Icc (0 : ℝ) 1` when both `t ↦ P t T`
and `t ↦ P t T'` are weakly continuous on `[0, T]` and `[0, T']`, respectively. -/
theorem measurableOn_backwardCirMetric {P : ℝ → ℝ → ProbabilityMeasure E} {T T' : ℝ}
    (hT'0 : 0 ≤ T') (hT'T : T' ≤ T)
    (hcontT : ContinuousOn (fun t ↦ P t T) (Icc 0 T))
    (hcontT' : ContinuousOn (fun t ↦ P t T') (Icc 0 T')) :
    Measurable (fun τ : Icc (0 : ℝ) 1 ↦ backwardCirMetric P T T' τ) := by
  have hmul : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (τ : ℝ) * T') :=
    continuous_subtype_val.mul continuous_const
  have hmapT' : ∀ τ : Icc (0 : ℝ) 1, (τ : ℝ) * T' ∈ Icc 0 T' := fun τ ↦
    ⟨mul_nonneg τ.2.1 hT'0, by nlinarith [τ.2.2]⟩
  have hmapT : ∀ τ : Icc (0 : ℝ) 1, (τ : ℝ) * T' ∈ Icc 0 T := fun τ ↦
    ⟨mul_nonneg τ.2.1 hT'0, (hmapT' τ).2.trans hT'T⟩
  have hPT : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ P ((τ : ℝ) * T') T) :=
    hcontT.comp_continuous hmul hmapT
  have hPT' : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ P ((τ : ℝ) * T') T') :=
    hcontT'.comp_continuous hmul hmapT'
  have hlsc : LowerSemicontinuous
      (fun τ : Icc (0 : ℝ) 1 ↦ aciDivergence (P ((τ : ℝ) * T') T) (P ((τ : ℝ) * T') T')) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp (hPT.prodMk hPT')
  have hmeas : Measurable (fun τ : Icc (0 : ℝ) 1 ↦ cirMetric P T ((τ : ℝ) * T') T') :=
    ENNReal.measurable_toReal.comp hlsc.measurable
  simpa only [backwardCirMetric_def, ← Real.norm_eq_abs, Pi.sub_apply] using
    (hmeas.sub measurable_const).norm

/-- Borel measurability of the complete backward CIR metric `completeBackwardCirMetric P T` on
`Icc (0 : ℝ) 1` as a pointwise sequential limit of `backwardCirMetric P T (T_n)`. -/
theorem measurableOn_completeBackwardCirMetric {P : ℝ → ℝ → ProbabilityMeasure E} {T : ℝ}
    (hT : 0 < T)
    (hcontT : ContinuousOn (fun t ↦ P t T) (Icc 0 T))
    (hcontT' : ∀ T' ∈ Ico 0 T, ContinuousOn (fun t ↦ P t T') (Icc 0 T'))
    (hlim : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ L, Tendsto (fun T' ↦ backwardCirMetric P T T' τ) (𝓝[<] T) (𝓝 L)) :
    Measurable (fun τ : Icc (0 : ℝ) 1 ↦ completeBackwardCirMetric P T τ) := by
  let seq : ℕ → ℝ := fun n ↦ T * (1 - 1 / ((n : ℝ) + 2))
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico 0 T := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    refine ⟨mul_nonneg hT.le (by linarith), ?_⟩
    nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝[<] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hseq_mem n).2⟩
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hcomp :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n ↦ ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_div]
      ring_nf
    have hconstT : Tendsto (fun _ : ℕ ↦ T) atTop (𝓝 T) := tendsto_const_nhds
    have hconst1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hmul : Tendsto (fun n : ℕ ↦ T * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (T * (1 - 0))) :=
      hconstT.mul (hconst1.sub hinv)
    simpa [seq] using hmul
  have hmeas_seq : ∀ n : ℕ,
      Measurable (fun τ : Icc (0 : ℝ) 1 ↦ backwardCirMetric P T (seq n) τ) := fun n ↦
    measurableOn_backwardCirMetric (hseq_mem n).1 (hseq_mem n).2.le hcontT
      (hcontT' (seq n) (hseq_mem n))
  refine measurable_of_tendsto_metrizable hmeas_seq ?_
  rw [tendsto_pi_nhds]
  intro τ
  rcases hlim τ τ.2 with ⟨L, hL⟩
  rw [completeBackwardCirMetric_eq_of_tendsto hL]
  exact hL.comp hseq_tendsto

end Measurability

/-! ### 3. Conditional ACI and Precision-Matrix Zeroing Limit -/

section ConditionalACI

section WeakLimitDefs

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Limiting posterior probability measure $\lim_{v \to +\infty} p_v$ in the topology of weak
convergence on `ProbabilityMeasure E` as the ancillary observation variance tends to $+\infty$
(Appendix A, Eq. (29)). -/
noncomputable def condPosteriorLim (p : ℝ → ProbabilityMeasure E) : ProbabilityMeasure E :=
  let _ : Nonempty (ProbabilityMeasure E) := ⟨p 0⟩
  limUnder atTop p

/-- Extended-nonnegative conditional ACI relative entropy
$\mathcal{P}(p^{\mathrm{s}\mid \mathbf{x}_B}, p^{\mathrm{f}\mid \mathbf{x}_B})$ evaluated at the
infinite-variance weak limits `condPosteriorLim pSmoother` and `condPosteriorLim pFilter`
(Appendix A, Eqs. (28)–(29)). -/
noncomputable def condAciDivergence (pSmoother pFilter : ℝ → ProbabilityMeasure E) : ℝ≥0∞ :=
  aciDivergence (condPosteriorLim pSmoother) (condPosteriorLim pFilter)

/-- Definitional unfolding of `condAciDivergence`. -/
theorem condAciDivergence_def (pSmoother pFilter : ℝ → ProbabilityMeasure E) :
    condAciDivergence pSmoother pFilter =
      aciDivergence (condPosteriorLim pSmoother) (condPosteriorLim pFilter) := by
  rfl

/-- Real-valued conditional ACI metric $\mathcal{P}(p^{\mathrm{s}\mid \mathbf{x}_B},
p^{\mathrm{f}\mid \mathbf{x}_B}) \in [0, \infty)$ obtained by first taking weak limits in
`ProbabilityMeasure E` as $\mathrm{Var}(\mathbf{x}_B) \to +\infty$ and then evaluating `aciMetric`
(totalized to `0` if `condAciDivergence = ⊤`). -/
noncomputable def condAciMetric (pSmoother pFilter : ℝ → ProbabilityMeasure E) : ℝ :=
  aciMetric (condPosteriorLim pSmoother) (condPosteriorLim pFilter)

/-- Definitional unfolding of `condAciMetric`. -/
theorem condAciMetric_def (pSmoother pFilter : ℝ → ProbabilityMeasure E) :
    condAciMetric pSmoother pFilter =
      aciMetric (condPosteriorLim pSmoother) (condPosteriorLim pFilter) := by
  rfl

/-- Conditional assimilative causal relation $\mathbf{y}(t) \to \mathbf{x}_A \mid \mathbf{x}_B$
holds when the extended-nonnegative relative entropy between the infinite-variance limiting
smoother and filter posteriors is strictly positive (Appendix A, Eqs. (27)–(28)). -/
def HasCondAssimilativeCausality (pSmoother pFilter : ℝ → ProbabilityMeasure E) : Prop :=
  0 < condAciDivergence pSmoother pFilter

/-- Definitional unfolding of `HasCondAssimilativeCausality`. -/
@[simp]
theorem hasCondAssimilativeCausality_iff (pSmoother pFilter : ℝ → ProbabilityMeasure E) :
    HasCondAssimilativeCausality pSmoother pFilter ↔ 0 < condAciDivergence pSmoother pFilter := by
  exact Iff.rfl

/-- The real-valued conditional ACI metric is always nonnegative. -/
theorem condAciMetric_nonneg (pSmoother pFilter : ℝ → ProbabilityMeasure E) :
    0 ≤ condAciMetric pSmoother pFilter := by
  exact aciMetric_nonneg _ _

/-- Conditional assimilative causality holds if and only if the limiting smoother and filter laws
differ. -/
theorem hasCondAssimilativeCausality_iff_ne (pSmoother pFilter : ℝ → ProbabilityMeasure E) :
    HasCondAssimilativeCausality pSmoother pFilter ↔
      condPosteriorLim pSmoother ≠ condPosteriorLim pFilter := by
  exact hasAssimilativeCausality_iff_ne _ _

/-- When the limiting relative entropy is finite, `HasCondAssimilativeCausality` is equivalent to
strict positivity of the real-valued `condAciMetric`. -/
theorem hasCondAssimilativeCausality_iff_condAciMetric_pos
    {pSmoother pFilter : ℝ → ProbabilityMeasure E}
    (hfin : condAciDivergence pSmoother pFilter ≠ ⊤) :
    HasCondAssimilativeCausality pSmoother pFilter ↔ 0 < condAciMetric pSmoother pFilter := by
  exact hasAssimilativeCausality_iff_aciMetric_pos hfin

end WeakLimitDefs

section WeakLimitTendsto

variable {E : Type*} [TopologicalSpace E] [HasOuterApproxClosed E] [MeasurableSpace E]
  [BorelSpace E]

/-- Identification of `condPosteriorLim p` from a weak-convergence witness `p v → q` as
`v → +∞`. -/
theorem condPosteriorLim_eq_of_tendsto {p : ℝ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (hp : Tendsto p atTop (𝓝 q)) :
    condPosteriorLim p = q := by
  let _ : Nonempty (ProbabilityMeasure E) := ⟨p 0⟩
  exact hp.limUnder_eq

/-- Evaluation of `condAciDivergence` from weak-convergence limits of the smoother and filter
posteriors. -/
theorem condAciDivergence_eq_of_tendsto
    {pSmoother pFilter : ℝ → ProbabilityMeasure E} {qSmoother qFilter : ProbabilityMeasure E}
    (hS : Tendsto pSmoother atTop (𝓝 qSmoother))
    (hF : Tendsto pFilter atTop (𝓝 qFilter)) :
    condAciDivergence pSmoother pFilter = aciDivergence qSmoother qFilter := by
  rw [condAciDivergence_def, condPosteriorLim_eq_of_tendsto hS, condPosteriorLim_eq_of_tendsto hF]

/-- Evaluation of `condAciMetric` from weak-convergence limits of the smoother and filter
posteriors. -/
theorem condAciMetric_eq_of_tendsto
    {pSmoother pFilter : ℝ → ProbabilityMeasure E} {qSmoother qFilter : ProbabilityMeasure E}
    (hS : Tendsto pSmoother atTop (𝓝 qSmoother))
    (hF : Tendsto pFilter atTop (𝓝 qFilter)) :
    condAciMetric pSmoother pFilter = aciMetric qSmoother qFilter := by
  rw [condAciMetric_def, condPosteriorLim_eq_of_tendsto hS, condPosteriorLim_eq_of_tendsto hF]

/-- Equivalence of conditional assimilative causality with assimilative causality of the limiting
posteriors under weak convergence. -/
theorem hasCondAssimilativeCausality_iff_of_tendsto
    {pSmoother pFilter : ℝ → ProbabilityMeasure E} {qSmoother qFilter : ProbabilityMeasure E}
    (hS : Tendsto pSmoother atTop (𝓝 qSmoother))
    (hF : Tendsto pFilter atTop (𝓝 qFilter)) :
    HasCondAssimilativeCausality pSmoother pFilter ↔
      HasAssimilativeCausality qSmoother qFilter := by
  rw [hasCondAssimilativeCausality_iff, condAciDivergence_eq_of_tendsto hS hF,
    hasAssimilativeCausality_iff]

/-- Under weak convergence of the smoother and filter posteriors, conditional assimilative
causality holds if and only if the limiting distributions differ. -/
theorem hasCondAssimilativeCausality_iff_ne_of_tendsto
    {pSmoother pFilter : ℝ → ProbabilityMeasure E} {qSmoother qFilter : ProbabilityMeasure E}
    (hS : Tendsto pSmoother atTop (𝓝 qSmoother))
    (hF : Tendsto pFilter atTop (𝓝 qFilter)) :
    HasCondAssimilativeCausality pSmoother pFilter ↔ qSmoother ≠ qFilter := by
  rw [hasCondAssimilativeCausality_iff_of_tendsto hS hF, hasAssimilativeCausality_iff_ne]

end WeakLimitTendsto

section WeakLimitLSC

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weak lower semicontinuity inequality between `condAciDivergence` (limit before `klDiv`) and
`liminf` of pointwise `aciDivergence` (`klDiv` before limit). -/
theorem condAciDivergence_le_liminf
    {pSmoother pFilter : ℝ → ProbabilityMeasure E} {qSmoother qFilter : ProbabilityMeasure E}
    (hS : Tendsto pSmoother atTop (𝓝 qSmoother))
    (hF : Tendsto pFilter atTop (𝓝 qFilter)) :
    condAciDivergence pSmoother pFilter ≤
      Filter.liminf (fun v ↦ aciDivergence (pSmoother v) (pFilter v)) atTop := by
  have hlsc : LowerSemicontinuous fun p : ProbabilityMeasure E × ProbabilityMeasure E ↦
      klDiv (p.1 : Measure E) (p.2 : Measure E) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure
  rw [condAciDivergence_eq_of_tendsto hS hF, aciDivergence_def]
  exact (hlsc.lowerSemicontinuousAt (qSmoother, qFilter)).le_liminf.trans
    (hS.prodMk_nhds hF).liminf_le_liminf_comp

end WeakLimitLSC

section WeakLimitWitnesses

open ProbabilityTheory
open scoped NNReal

private lemma tendsto_abs_add_one_inv :
    Tendsto (fun v : ℝ ↦ (|v| + 1)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop.mpr fun b ↦ ?_)
  exact (eventually_ge_atTop b).mono fun v hv ↦ by linarith [le_abs_self v]

private lemma tendsto_gaussianReal_mean {m : ℝ → ℝ} {m₀ : ℝ} {v : ℝ≥0}
    (hm : Tendsto m atTop (𝓝 m₀)) :
    Tendsto (fun t ↦ (gaussianReal (m t) v).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal m₀ v).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have hint : ∀ t, ∫ x, f x ∂((gaussianReal (m t) v).toProbabilityMeasure : Measure ℝ) =
      ∫ x, f (x + m t) ∂(gaussianReal 0 v) := fun t ↦ by
    rw [Measure.coe_toProbabilityMeasure]
    nth_rw 1 [← zero_add (m t), ← gaussianReal_map_add_const (m t),
      integral_map (by fun_prop) (by fun_prop)]
  have hint0 : ∫ x, f x ∂((gaussianReal m₀ v).toProbabilityMeasure : Measure ℝ) =
      ∫ x, f (x + m₀) ∂(gaussianReal 0 v) := by
    rw [Measure.coe_toProbabilityMeasure]
    nth_rw 1 [← zero_add m₀, ← gaussianReal_map_add_const m₀,
      integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hint, hint0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun _ ↦ by fun_prop)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦
      by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x + m t))
    (integrable_const ‖f‖) (ae_of_all _ fun x ↦ ?_)
  exact (f.continuous.tendsto (x + m₀)).comp (tendsto_const_nhds.add hm)

private lemma tendsto_gaussianReal_zero_sq_zero {c : ℝ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun v ↦ (gaussianReal 0 (Real.toNNReal ((c v) ^ 2))).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  have hint : ∀ v,
      ∫ x, f x ∂((gaussianReal 0 (Real.toNNReal ((c v) ^ 2))).toProbabilityMeasure : Measure ℝ) =
        ∫ x, f (c v * x) ∂(gaussianReal 0 1) := fun v ↦ by
    rw [Measure.coe_toProbabilityMeasure]
    have hmap : (gaussianReal 0 1).map (c v * ·) =
        gaussianReal 0 (Real.toNNReal ((c v) ^ 2)) := by
      rw [gaussianReal_map_const_mul (μ := 0) (v := 1) (c v), mul_zero, mul_one]
      congr 1
      ext
      simp [Real.coe_toNNReal _ (sq_nonneg _)]
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have hint0 : ∫ x, f x ∂((Measure.dirac (0 : ℝ)).toProbabilityMeasure : Measure ℝ) =
      ∫ _x, f 0 ∂(gaussianReal 0 1) := by
    rw [Measure.coe_toProbabilityMeasure, integral_dirac, integral_const]
    simp
  simp_rw [hint, hint0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (Eventually.of_forall fun _ ↦ by fun_prop)
    (Eventually.of_forall fun v ↦ ae_of_all _ fun x ↦
      by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (c v * x))
    (integrable_const ‖f‖) (ae_of_all _ fun x ↦ ?_)
  exact (f.continuous.tendsto 0).comp (by simpa using hc.mul_const x)

/-- Non-vacuity witness: a non-degenerate convergent Gaussian family satisfying
`HasCondAssimilativeCausality` with finite strictly positive `condAciMetric = 1 / 2`. -/
private theorem condAci_gaussian_convergent_witness :
    let pSmoother : ℝ → ProbabilityMeasure ℝ :=
      fun v ↦ (gaussianReal (1 + (|v| + 1)⁻¹) 1).toProbabilityMeasure
    let pFilter : ℝ → ProbabilityMeasure ℝ :=
      fun v ↦ (gaussianReal (-(|v| + 1)⁻¹) 1).toProbabilityMeasure
    HasCondAssimilativeCausality pSmoother pFilter ∧
      condAciDivergence pSmoother pFilter ≠ ⊤ ∧
      condAciMetric pSmoother pFilter = 1 / 2 ∧
      0 < condAciMetric pSmoother pFilter := by
  intro pSmoother pFilter
  have hS : Tendsto pSmoother atTop (𝓝 (gaussianReal 1 1).toProbabilityMeasure) := by
    simpa [pSmoother] using tendsto_gaussianReal_mean (v := 1)
      (tendsto_const_nhds.add tendsto_abs_add_one_inv)
  have hF : Tendsto pFilter atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
    simpa [pFilter] using tendsto_gaussianReal_mean (v := 1) tendsto_abs_add_one_inv.neg
  have hdiv : condAciDivergence pSmoother pFilter = ENNReal.ofReal (1 / 2) := by
    rw [condAciDivergence_eq_of_tendsto hS hF, aciDivergence_def,
      Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      klDiv_gaussianReal_same_var 1 0 (v := 1) one_ne_zero]
    norm_num
  have hmet : condAciMetric pSmoother pFilter = 1 / 2 := by
    rw [condAciMetric_eq_of_tendsto hS hF, aciMetric_def, aciDivergence_def,
      Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      toReal_klDiv_gaussianReal_same_var 1 0 (v := 1) one_ne_zero]
    norm_num
  have hfin : condAciDivergence pSmoother pFilter ≠ ⊤ := by
    rw [hdiv]
    exact ENNReal.ofReal_ne_top
  refine ⟨?_, hfin, hmet, by linarith⟩
  rw [hasCondAssimilativeCausality_iff_condAciMetric_pos hfin, hmet]
  norm_num

/-- Separation witness: when the limiting posteriors are mutually singular (`dirac 1` vs
`dirac 0`), `condAciDivergence = ⊤` and `HasCondAssimilativeCausality` holds (`0 < ⊤`), even
though `condAciMetric = 0` via `ENNReal.toReal_top`. -/
private theorem condAci_dirac_top_witness :
    let pSmoother : ℝ → ProbabilityMeasure ℝ :=
      fun _ ↦ (Measure.dirac (1 : ℝ)).toProbabilityMeasure
    let pFilter : ℝ → ProbabilityMeasure ℝ :=
      fun _ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure
    condAciDivergence pSmoother pFilter = ⊤ ∧
      condAciMetric pSmoother pFilter = 0 ∧
      HasCondAssimilativeCausality pSmoother pFilter := by
  intro pSmoother pFilter
  have hdiv : condAciDivergence pSmoother pFilter = ⊤ := by
    rw [condAciDivergence_eq_of_tendsto tendsto_const_nhds tendsto_const_nhds, aciDivergence_def,
      Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
      ← gaussianReal_zero_var 1, ← gaussianReal_zero_var 0, klDiv_gaussianReal_zero_zero]
    simp
  have hmet : condAciMetric pSmoother pFilter = 0 := by
    rw [condAciMetric_def, aciMetric_def, show aciDivergence (condPosteriorLim pSmoother)
      (condPosteriorLim pFilter) = condAciDivergence pSmoother pFilter from rfl, hdiv]
    simp
  refine ⟨hdiv, hmet, ?_⟩
  rw [hasCondAssimilativeCausality_iff, hdiv]
  exact ENNReal.zero_lt_top

/-- Separation witness against swapping limit and KL divergence: the shrinking-variance Gaussian
pair `N(0, (|v|+1)⁻²)` vs `N(0, 4 * (|v|+1)⁻²)` both converge weakly to `dirac 0`, so
`condAciDivergence = 0`, `condAciMetric = 0`, and `¬ HasCondAssimilativeCausality`, whereas every
pointwise `aciMetric (pSmoother v) (pFilter v)` and its swapped limit equal
`(Real.log 4 - 3 / 4) / 2 > 0`. -/
private theorem condAci_shrinking_variance_separation_witness :
    let pSmoother : ℝ → ProbabilityMeasure ℝ :=
      fun v ↦ (gaussianReal 0 (Real.toNNReal ((|v| + 1)⁻¹ ^ 2))).toProbabilityMeasure
    let pFilter : ℝ → ProbabilityMeasure ℝ :=
      fun v ↦ (gaussianReal 0 (Real.toNNReal (4 * (|v| + 1)⁻¹ ^ 2))).toProbabilityMeasure
    condAciDivergence pSmoother pFilter = 0 ∧
      condAciMetric pSmoother pFilter = 0 ∧
      ¬ HasCondAssimilativeCausality pSmoother pFilter ∧
      (∀ v : ℝ, aciMetric (pSmoother v) (pFilter v) = (Real.log 4 - 3 / 4) / 2) ∧
      limUnder atTop (fun v ↦ aciMetric (pSmoother v) (pFilter v)) = (Real.log 4 - 3 / 4) / 2 ∧
      0 < (Real.log 4 - 3 / 4) / 2 := by
  intro pSmoother pFilter
  have hS : Tendsto pSmoother atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) :=
    tendsto_gaussianReal_zero_sq_zero tendsto_abs_add_one_inv
  have hF : Tendsto pFilter atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
    have h2 : Tendsto (fun v : ℝ ↦ 2 * (|v| + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_abs_add_one_inv.const_mul 2
    refine (tendsto_gaussianReal_zero_sq_zero h2).congr fun v ↦ ?_
    have hpar : (2 * (|v| + 1)⁻¹) ^ 2 = 4 * (|v| + 1)⁻¹ ^ 2 := by ring
    simp only [pFilter, hpar]
  have hdiv : condAciDivergence pSmoother pFilter = 0 := by
    rw [condAciDivergence_eq_of_tendsto hS hF, aciDivergence_self]
  have hmet : condAciMetric pSmoother pFilter = 0 := by
    rw [condAciMetric_eq_of_tendsto hS hF, aciMetric_self]
  have hnot : ¬ HasCondAssimilativeCausality pSmoother pFilter := by
    rw [hasCondAssimilativeCausality_iff, hdiv]
    exact lt_irrefl 0
  have hpt : ∀ v : ℝ, aciMetric (pSmoother v) (pFilter v) = (Real.log 4 - 3 / 4) / 2 := by
    intro v
    let v₁ : ℝ≥0 := Real.toNNReal ((|v| + 1)⁻¹ ^ 2)
    let v₂ : ℝ≥0 := Real.toNNReal (4 * (|v| + 1)⁻¹ ^ 2)
    have hv₁ : v₁ ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
    have hv₂ : v₂ ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
    rw [aciMetric_def, aciDivergence_def, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure, toReal_klDiv_gaussianReal 0 0 hv₁ hv₂]
    have hc₁ : (v₁ : ℝ) = (|v| + 1)⁻¹ ^ 2 := Real.coe_toNNReal _ (by positivity)
    have hc₂ : (v₂ : ℝ) = 4 * (|v| + 1)⁻¹ ^ 2 := Real.coe_toNNReal _ (by positivity)
    rw [hc₁, hc₂]
    have hdiv1 : (4 * (|v| + 1)⁻¹ ^ 2) / ((|v| + 1)⁻¹ ^ 2) = 4 := by
      field_simp
    have hdiv2 : ((|v| + 1)⁻¹ ^ 2) / (4 * (|v| + 1)⁻¹ ^ 2) = 1 / 4 := by
      field_simp
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [hdiv1, hdiv2]
    ring
  have hswapped :
      limUnder atTop (fun v ↦ aciMetric (pSmoother v) (pFilter v)) = (Real.log 4 - 3 / 4) / 2 :=
    (tendsto_const_nhds.congr (fun v ↦ (hpt v).symm)).limUnder_eq
  have hpos_val : 0 < (Real.log 4 - 3 / 4) / 2 := by
    have hexp_neg : (1 / 4 : ℝ) < Real.exp (-(3 / 4)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(3 / 4 : ℝ) ≠ 0)]
    have hexp : Real.exp (3 / 4) < 4 := by
      rw [← neg_neg (3 / 4 : ℝ), Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have hlog : (3 / 4 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp (3 / 4)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    linarith
  exact ⟨hdiv, hmet, hnot, hpt, hswapped, hpos_val⟩

end WeakLimitWitnesses

private lemma abs_dotProduct_mulVec_le {n : Type*} [Fintype n]
    (C : Matrix n n ℝ) (x : n → ℝ) :
    |x ⬝ᵥ C *ᵥ x| ≤ (∑ i, ∑ j, |C i j|) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]
  calc |∑ i, x i * ∑ j, C i j * x j|
      ≤ ∑ i, |x i * ∑ j, C i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |C i j| * (|x i| * |x j|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        calc |x i| * |∑ j, C i j * x j|
            ≤ |x i| * ∑ j, |C i j * x j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
          _ = ∑ j, |x i| * |C i j * x j| := Finset.mul_sum _ _ _
          _ = ∑ j, |C i j| * (|x i| * |x j|) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul]; ring
    _ ≤ ∑ i, ∑ j, |C i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs (x i), sq_abs (x j)]
    _ ≤ ∑ i, ∑ j, |C i j| * (∑ k, x k * x k) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi : x i ^ 2 ≤ ∑ k, x k * x k := by
          simpa [sq] using Finset.single_le_sum (f := fun k ↦ x k * x k)
            (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
        have hj : x j ^ 2 ≤ ∑ k, x k * x k := by
          simpa [sq] using Finset.single_le_sum (f := fun k ↦ x k * x k)
            (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
        linarith
    _ = (∑ i, ∑ j, |C i j|) * (∑ k, x k * x k) := by
        simp_rw [← Finset.sum_mul]

private lemma posDef_add_smul_one_of_gt {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {v : ℝ} (hv : ∑ i, ∑ j, |C i j| < v) :
    (C + v • (1 : Matrix n n ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hsymm : (C + v • (1 : Matrix n n ℝ)).IsSymm := hC.add (Matrix.isSymm_one.smul v)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  · have hbound := abs_dotProduct_mulVec_le C x
    have hdot_pos : 0 < x ⬝ᵥ x := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hlow : -(∑ i, ∑ j, |C i j|) * (x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x := by
      linarith [(abs_le.mp hbound).1]
    have hone : x ⬝ᵥ (C + v • (1 : Matrix n n ℝ)) *ᵥ x =
        x ⬝ᵥ C *ᵥ x + v * (x ⬝ᵥ x) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    simp only [star_trivial]
    rw [hone]
    nlinarith

private lemma entry_abs_inv_add_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {v : ℝ} (hv : ∑ i, ∑ j, |C i j| < v) (i j : n) :
    |(C + v • (1 : Matrix n n ℝ))⁻¹ i j| ≤ (v - ∑ a, ∑ b, |C a b|)⁻¹ := by
  set S := C + v • (1 : Matrix n n ℝ)
  set K := ∑ a, ∑ b, |C a b|
  have hS : S.PosDef := posDef_add_smul_one_of_gt hC hv
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  set u : n → ℝ := S⁻¹ *ᵥ Pi.single j 1
  have hu_eq : ∀ a, u a = S⁻¹ a j := fun a ↦ by
    simp [u]
  have hSu_eq : S *ᵥ u = Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSu, Matrix.one_mulVec]
  have hquad : (v - K) * (u ⬝ᵥ u) ≤ u ⬝ᵥ S *ᵥ u := by
    have hbound := abs_dotProduct_mulVec_le C u
    have hlow : -K * (u ⬝ᵥ u) ≤ u ⬝ᵥ C *ᵥ u := by linarith [(abs_le.mp hbound).1]
    have hone : u ⬝ᵥ S *ᵥ u = u ⬝ᵥ C *ᵥ u + v * (u ⬝ᵥ u) := by
      simp [S, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    linarith
  have hrhs : u ⬝ᵥ S *ᵥ u = u j := by
    rw [hSu_eq]
    simp [dotProduct_single]
  have huj_sq : u j ^ 2 ≤ u ⬝ᵥ u := by
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun k ↦ u k * u k)
      (fun k _ ↦ mul_self_nonneg (u k)) (Finset.mem_univ j)
  have hui_sq : u i ^ 2 ≤ u ⬝ᵥ u := by
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun k ↦ u k * u k)
      (fun k _ ↦ mul_self_nonneg (u k)) (Finset.mem_univ i)
  have hvk : 0 < v - K := sub_pos.mpr hv
  have huu_nonneg : 0 ≤ u ⬝ᵥ u := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (u k)
  have hquad2 : (v - K) ^ 2 * (u ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ u := by
    have hsq : ((v - K) * (u ⬝ᵥ u)) ^ 2 ≤ (u j) ^ 2 := by
      have h0 : 0 ≤ (v - K) * (u ⬝ᵥ u) := mul_nonneg hvk.le huu_nonneg
      have hle : |(v - K) * (u ⬝ᵥ u)| ≤ |u j| := by
        rw [abs_of_nonneg h0]
        exact (hquad.trans hrhs.le).trans (le_abs_self _)
      exact sq_le_sq.mpr hle
    calc (v - K) ^ 2 * (u ⬝ᵥ u) ^ 2 = ((v - K) * (u ⬝ᵥ u)) ^ 2 := by ring
      _ ≤ u j ^ 2 := hsq
      _ ≤ u ⬝ᵥ u := huj_sq
  have huu_le : u ⬝ᵥ u ≤ (v - K)⁻¹ ^ 2 := by
    rcases eq_or_lt_of_le huu_nonneg with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : (v - K) ^ 2 * (u ⬝ᵥ u) ≤ 1 := by
        nlinarith [mul_le_mul_of_nonneg_right hquad2 (inv_pos.mpr hpos).le,
          mul_inv_cancel₀ hpos.ne']
      calc u ⬝ᵥ u = (v - K)⁻¹ ^ 2 * ((v - K) ^ 2 * (u ⬝ᵥ u)) := by
            field_simp [hvk.ne']
        _ ≤ (v - K)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (v - K)⁻¹ ^ 2 := mul_one _
  rw [← hu_eq i]
  have hsq_le : u i ^ 2 ≤ ((v - K)⁻¹) ^ 2 := hui_sq.trans huu_le
  rw [← abs_of_pos (inv_pos.mpr hvk)]
  exact sq_le_sq.mp hsq_le

/-- For a positive-definite target observation covariance `A` and symmetric ancillary block `D`,
inflating the ancillary variance by `v • 1` yields a jointly positive-definite block covariance
matrix for all sufficiently large `v`. -/
theorem eventually_posDef_fromBlocks_add_smul
    {m n : Type*} [Finite m] [Finite n] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.IsSymm) :
    ∀ᶠ v : ℝ in atTop, (Matrix.fromBlocks A B Bᵀ (D + v • (1 : Matrix n n ℝ))).PosDef := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let C : Matrix n n ℝ := D - Bᵀ * A⁻¹ * B
  have hC : C.IsSymm := by
    have hB : (Bᵀ * A⁻¹ * B)ᵀ = Bᵀ * A⁻¹ * B := by
      have hAi : A⁻¹ᵀ = A⁻¹ := by
        have hH := hA.inv.isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAi,
        Matrix.mul_assoc]
    exact hD.sub hB
  filter_upwards [eventually_gt_atTop (∑ i, ∑ j, |C i j|)] with v hv
  have hSchur : (D + v • (1 : Matrix n n ℝ) - Bᵀ * A⁻¹ * B).PosDef := by
    have heq : D + v • (1 : Matrix n n ℝ) - Bᵀ * A⁻¹ * B = C + v • (1 : Matrix n n ℝ) := by
      simp only [C]; abel
    rw [heq]
    exact posDef_add_smul_one_of_gt hC hv
  have h1 : IsUnit A := hA.isUnit
  have _ : Invertible A := h1.invertible
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : (Matrix.fromBlocks A B Bᵀ (D + v • (1 : Matrix n n ℝ))).IsHermitian := by
    have hA' : A.IsHermitian := hA.isHermitian
    have hD' : (D + v • (1 : Matrix n n ℝ)).IsHermitian := by
      have hDsym : (D + v • (1 : Matrix n n ℝ)).IsSymm := hD.add (Matrix.isSymm_one.smul v)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hDsym
    exact Matrix.IsHermitian.fromBlocks hA' (by simp) hD'
  refine ⟨hsymm, fun z hz ↦ ?_⟩
  let x : m → ℝ := z ∘ Sum.inl
  let y : n → ℝ := z ∘ Sum.inr
  have hz_eq : x ⊕ᵥ y = z := by
    ext i
    cases i <;> rfl
  have hschur_raw :=
    Matrix.schur_complement_eq₁₁ (A := A) (B := B) (D := D + v • (1 : Matrix n n ℝ))
      x y hA.isHermitian
  simp only [star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial, hz_eq] at hschur_raw
  simp only [star_trivial, Matrix.dotProduct_mulVec]
  rw [hschur_raw]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx0
      apply hz
      rw [← hz_eq]
      ext i
      cases i with
      | inl i => exact congrFun hx0 i
      | inr j => exact congrFun hy j
    have hxy : x + (A⁻¹ * B) *ᵥ y = x := by simp [hy]
    rw [hxy, hy]
    simp only [dotProduct_zero, add_zero]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hx
    simp only [star_trivial] at hpos
    simpa [Matrix.dotProduct_mulVec] using hpos
  · have hypos : 0 < y ⬝ᵥ (D + v • (1 : Matrix n n ℝ) - Bᵀ * A⁻¹ * B) *ᵥ y := by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hSchur).2 hy
      simp only [star_trivial] at hpos
      exact hpos
    have hxpos : 0 ≤ (x + (A⁻¹ * B) *ᵥ y) ⬝ᵥ A *ᵥ (x + (A⁻¹ * B) *ᵥ y) := by
      by_cases hxy : x + (A⁻¹ * B) *ᵥ y = 0
      · simp [hxy]
      · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hxy
        simp only [star_trivial] at hpos
        exact hpos.le
    rw [Matrix.dotProduct_mulVec] at hypos
    rw [← Matrix.dotProduct_mulVec]
    nlinarith [hxpos, hypos]

private lemma tendsto_matrix_mul {l m n p : Type*} [Fintype n]
    {f : Filter l} {M₁ : l → Matrix m n ℝ} {M₂ : l → Matrix n p ℝ}
    {A₁ : Matrix m n ℝ} {A₂ : Matrix n p ℝ}
    (h₁ : Tendsto M₁ f (𝓝 A₁)) (h₂ : Tendsto M₂ f (𝓝 A₂)) :
    Tendsto (fun x ↦ M₁ x * M₂ x) f (𝓝 (A₁ * A₂)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)

/-- **Conditional ACI infinite-variance precision-matrix limit**: as the ancillary noise variance
`v → ∞`, the inverse of `fromBlocks A B Bᵀ (D + v • 1)` converges entrywise to
`fromBlocks A⁻¹ 0 0 0`, justifying zeroing out the non-target precision entries in conditional
ACI. -/
theorem tendsto_inv_fromBlocks_add_smul
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.IsSymm) :
    Tendsto (fun v : ℝ ↦ (Matrix.fromBlocks A B Bᵀ (D + v • (1 : Matrix n n ℝ)))⁻¹)
      atTop (𝓝 (Matrix.fromBlocks A⁻¹ 0 0 0)) := by
  let C : Matrix n n ℝ := D - Bᵀ * A⁻¹ * B
  have hC : C.IsSymm := by
    have hB : (Bᵀ * A⁻¹ * B)ᵀ = Bᵀ * A⁻¹ * B := by
      have hAi : A⁻¹ᵀ = A⁻¹ := by
        have hH := hA.inv.isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAi,
        Matrix.mul_assoc]
    exact hD.sub hB
  let K : ℝ := ∑ i, ∑ j, |C i j|
  have hSinv_zero :
      Tendsto (fun v : ℝ ↦ (C + v • (1 : Matrix n n ℝ))⁻¹) atTop (𝓝 (0 : Matrix n n ℝ)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Matrix.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have hsub_atTop : Tendsto (fun v : ℝ ↦ v - K) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦
        (eventually_ge_atTop (b + K)).mono fun v hv ↦ by linarith
    have hinv_tendsto : Tendsto (fun v : ℝ ↦ (v - K)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tendsto
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop K] with v hv
    simpa [Real.norm_eq_abs] using entry_abs_inv_add_smul_one_le hC hv i j
  have hblock : ∀ᶠ v : ℝ in atTop,
      (Matrix.fromBlocks A B Bᵀ (D + v • (1 : Matrix n n ℝ)))⁻¹ =
        Matrix.fromBlocks
          (A⁻¹ + A⁻¹ * B * (C + v • (1 : Matrix n n ℝ))⁻¹ * Bᵀ * A⁻¹)
          (-(A⁻¹ * B * (C + v • (1 : Matrix n n ℝ))⁻¹))
          (-((C + v • (1 : Matrix n n ℝ))⁻¹ * Bᵀ * A⁻¹))
          ((C + v • (1 : Matrix n n ℝ))⁻¹) := by
    filter_upwards [eventually_gt_atTop K] with v hv
    have hS : (C + v • (1 : Matrix n n ℝ)).PosDef := posDef_add_smul_one_of_gt hC hv
    have hSeq : D + v • (1 : Matrix n n ℝ) - Bᵀ * A⁻¹ * B = C + v • (1 : Matrix n n ℝ) := by
      simp only [C]; abel
    have h1 : IsUnit A := hA.isUnit
    let _ : Invertible A := h1.invertible
    have h2 : IsUnit (D + v • (1 : Matrix n n ℝ) - Bᵀ * ⅟A * B) := by
      rw [Matrix.invOf_eq_nonsing_inv, hSeq]
      exact hS.isUnit
    let _ : Invertible (D + v • (1 : Matrix n n ℝ) - Bᵀ * ⅟A * B) := h2.invertible
    let _ : Invertible (Matrix.fromBlocks A B Bᵀ (D + v • (1 : Matrix n n ℝ))) :=
      Matrix.fromBlocks₁₁Invertible A B Bᵀ (D + v • (1 : Matrix n n ℝ))
    rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
    simp only [Matrix.invOf_eq_nonsing_inv, hSeq]
  refine Tendsto.congr' (EventuallyEq.symm hblock) ?_
  have hcA : Tendsto (fun _ : ℝ ↦ A⁻¹) atTop (𝓝 A⁻¹) := tendsto_const_nhds
  have hcB : Tendsto (fun _ : ℝ ↦ B) atTop (𝓝 B) := tendsto_const_nhds
  have hcBT : Tendsto (fun _ : ℝ ↦ Bᵀ) atTop (𝓝 Bᵀ) := tendsto_const_nhds
  have hc11 : Tendsto
      (fun v : ℝ ↦ A⁻¹ + A⁻¹ * B * (C + v • (1 : Matrix n n ℝ))⁻¹ * Bᵀ * A⁻¹)
      atTop (𝓝 A⁻¹) := by
    have h0 := hcA.add (tendsto_matrix_mul (tendsto_matrix_mul
      (tendsto_matrix_mul (tendsto_matrix_mul hcA hcB) hSinv_zero) hcBT) hcA)
    simpa using h0
  have hc12 : Tendsto (fun v : ℝ ↦ -(A⁻¹ * B * (C + v • (1 : Matrix n n ℝ))⁻¹))
      atTop (𝓝 (0 : Matrix m n ℝ)) := by
    have h0 := (tendsto_matrix_mul (tendsto_matrix_mul hcA hcB) hSinv_zero).neg
    simpa using h0
  have hc21 : Tendsto (fun v : ℝ ↦ -((C + v • (1 : Matrix n n ℝ))⁻¹ * Bᵀ * A⁻¹))
      atTop (𝓝 (0 : Matrix n m ℝ)) := by
    have h0 := (tendsto_matrix_mul (tendsto_matrix_mul hSinv_zero hcBT) hcA).neg
    simpa using h0
  refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
  cases p with
  | inl i =>
    cases q with
    | inl j => exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc11 i)) j
    | inr j => exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc12 i)) j
  | inr i =>
    cases q with
    | inl j => exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc21 i)) j
    | inr j => exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hSinv_zero i)) j

end ConditionalACI

/-! ### 4. Unit-Interval Layer-Cake Identities -/

section UnitIntervalLayercake

/-- Unit-interval layer-cake identity for a measurable bounded nonnegative function `g` on `[0, 1]`
with `0 < M` and `∀ τ ∈ Icc 0 1, g τ ≤ M`:
$$\int_0^1 g(\tau)\,d\tau =
\int_0^M \lambda_{\mathrm{I}}(\{\tau \in \mathrm{I} : g(\tau) > \varepsilon\})\,d\varepsilon.$$ -/
theorem intervalIntegral_zero_one_eq_meas_lt {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hmeas : AEMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ g τ)
    (hbdd : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ≤ M) :
    ∫ τ in (0 : ℝ)..1, g τ =
      ∫ ε in (0 : ℝ)..M, volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < g τ} := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Icc]
  have hint : Integrable g μ := by
    refine Integrable.of_mem_Icc 0 M hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact ⟨hnn τ hτ, hbdd τ hτ⟩
  have hnn_ae : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hnn τ hτ
  have hbdd_ae : g ≤ᵐ[μ] fun _ ↦ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact hbdd τ hτ
  have hlayer := hint.integral_eq_integral_Ioc_meas_le hnn_ae hbdd_ae
  have h_ae_lt : (fun ε ↦ μ.real {τ | ε ≤ g τ}) =ᵐ[volume.restrict (Ioc 0 M)]
      fun ε ↦ μ.real {τ | ε < g τ} := by
    filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioc 0 M)) g] with ε hε
    exact congrArg ENNReal.toReal hε
  have hset : ∀ ε, μ.real {τ | ε < g τ} = volume.real {τ ∈ Icc (0 : ℝ) 1 | ε < g τ} := by
    intro ε
    have hset_eq : {τ | ε < g τ} ∩ Icc (0 : ℝ) 1 = {τ ∈ Icc (0 : ℝ) 1 | ε < g τ} := by
      ext τ
      simp [and_comm]
    rw [measureReal_def, measureReal_def,
      Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet, hset_eq]
  rw [intervalIntegral.integral_of_le (zero_le_one' ℝ), ← integral_Icc_eq_integral_Ioc]
  change ∫ τ, g τ ∂μ = _
  rw [hlayer, integral_congr_ae h_ae_lt, intervalIntegral.integral_of_le hM.le]
  refine integral_congr_ae (ae_of_all _ fun ε ↦ hset ε)

/-- Complementary unit-interval survival identity:
$$\int_0^1 g(\tau)\,d\tau =
\int_0^M (1 - \lambda_{\mathrm{I}}(\{\tau \in \mathrm{I} :
  g(\tau) \le \varepsilon\}))\,d\varepsilon.$$ -/
theorem intervalIntegral_zero_one_eq_one_sub_meas_le {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hmeas : AEMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hnn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ g τ)
    (hbdd : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ≤ M) :
    ∫ τ in (0 : ℝ)..1, g τ =
      ∫ ε in (0 : ℝ)..M, (1 - volume.real {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε}) := by
  rw [intervalIntegral_zero_one_eq_meas_lt hM hmeas hnn hbdd]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ε _ ↦ ?_)
  have hmeas_le : NullMeasurableSet {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε} volume := by
    have h1 : NullMeasurableSet {τ | g τ ≤ ε} (volume.restrict (Icc (0 : ℝ) 1)) :=
      hmeas.nullMeasurable measurableSet_Iic
    have h2 : NullMeasurableSet ({τ | g τ ≤ ε} ∩ Icc (0 : ℝ) 1) volume :=
      (nullMeasurableSet_restrict measurableSet_Icc.nullMeasurableSet).mp h1
    have heq : {τ | g τ ≤ ε} ∩ Icc (0 : ℝ) 1 = {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε} := by
      ext τ; simp [and_comm]
    rwa [heq] at h2
  have hsub : {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε} ⊆ Icc (0 : ℝ) 1 := fun _ h ↦ h.1
  have hsdiff : Icc (0 : ℝ) 1 \ {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε} =
      {τ ∈ Icc (0 : ℝ) 1 | ε < g τ} := by
    ext τ
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
  have hfin_Icc : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hfin_le : volume {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε} ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_Icc (measure_mono hsub)
  have h_enn : volume {τ ∈ Icc (0 : ℝ) 1 | ε < g τ} =
      volume (Icc (0 : ℝ) 1) - volume {τ ∈ Icc (0 : ℝ) 1 | g τ ≤ ε} := by
    rw [← hsdiff]
    exact measure_sdiff hsub hmeas_le hfin_le
  rw [measureReal_def, h_enn, ENNReal.toReal_sub_of_le (measure_mono hsub) hfin_Icc]
  simp [measureReal_def]

end UnitIntervalLayercake

end Papers.arxiv_2510_21889
