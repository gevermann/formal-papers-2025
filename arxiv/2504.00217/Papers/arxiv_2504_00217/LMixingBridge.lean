module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.ConditionalExpectation

/-!
# $L$-Mixing Calculus and Centering Invariance

Develops the $L^q$-moment and mixing-coefficient API for `IsDiscreteLMixing` and proves invariance
under constant centering (`eq:Mbound_shifted` and $\gamma_q(\tau, \mathbf{y} - c) =
\gamma_q(\tau, \mathbf{y})$).

## Main declarations

- `Papers.arxiv_2504_00217.IsDiscreteLMixing.eLpNorm_le_momentBound`,
  `Papers.arxiv_2504_00217.IsDiscreteLMixing.eLpNorm_sub_condExp_le_mixingCoeff`,
  `Papers.arxiv_2504_00217.IsDiscreteLMixing.summable_mixingCoeff`:
  basic $L^q$ and mixing-sum bounds for discrete $L$-mixing processes.
- `Papers.arxiv_2504_00217.momentBound_sub_mean_le`,
  `Papers.arxiv_2504_00217.mixingCoeff_sub_const`,
  `Papers.arxiv_2504_00217.mixingSum_sub_const`,
  `Papers.arxiv_2504_00217.IsDiscreteLMixing.sub_const`:
  centering bounds (`eq:Mbound_shifted` and mixing invariance).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section DiscreteLMixingAPI

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]

lemma IsDiscretePastFuturePair.past_le {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    (hpf : IsDiscretePastFuturePair μ ℱ 𝒢) (k : ℕ) : ℱ k ≤ mΩ :=
  (isDiscretePastFuturePair_def μ ℱ 𝒢).mp hpf |>.1 k

lemma IsDiscretePastFuturePair.future_le {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    (hpf : IsDiscretePastFuturePair μ ℱ 𝒢) (k : ℕ) : 𝒢 k ≤ mΩ :=
  (isDiscretePastFuturePair_def μ ℱ 𝒢).mp hpf |>.2.1 k

lemma IsDiscretePastFuturePair.mono_past {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    (hpf : IsDiscretePastFuturePair μ ℱ 𝒢) : Monotone ℱ :=
  (isDiscretePastFuturePair_def μ ℱ 𝒢).mp hpf |>.2.2.1

lemma IsDiscretePastFuturePair.anti_future {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    (hpf : IsDiscretePastFuturePair μ ℱ 𝒢) : Antitone 𝒢 :=
  (isDiscretePastFuturePair_def μ ℱ 𝒢).mp hpf |>.2.2.2.1

lemma IsDiscretePastFuturePair.indep {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    (hpf : IsDiscretePastFuturePair μ ℱ 𝒢) (k : ℕ) : Indep (ℱ k) (𝒢 k) μ :=
  (isDiscretePastFuturePair_def μ ℱ 𝒢).mp hpf |>.2.2.2.2 k

lemma momentBound_le_of_bound {μ : Measure Ω} {Y : ℕ → Ω → E} {q : ℝ≥0}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k : ℕ, (eLpNorm (Y k) q μ).toReal ≤ B)
    (hne : ∀ k : ℕ, eLpNorm (Y k) q μ ≠ ⊤) :
    momentBound μ Y q ≤ B := by
  rw [momentBound_def]
  have hsup : (⨆ k : ℕ, eLpNorm (Y k) q μ) ≤ ENNReal.ofReal B :=
    iSup_le fun k ↦ by
      rw [← ENNReal.ofReal_toReal (hne k)]
      exact ENNReal.ofReal_le_ofReal (h k)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq (ENNReal.toReal_ofReal hB)

section WithSpace

variable [NormedSpace ℝ E]

lemma IsDiscreteLMixing.pastFuture {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) :
    IsDiscretePastFuturePair μ ℱ 𝒢 :=
  (isDiscreteLMixing_def μ ℱ 𝒢 Y).mp hY |>.1

lemma IsDiscreteLMixing.stronglyMeasurable {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (k : ℕ) :
    StronglyMeasurable[ℱ k] (Y k) :=
  (isDiscreteLMixing_def μ ℱ 𝒢 Y).mp hY |>.2.1 k

lemma IsDiscreteLMixing.moment_lt_top {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) :
    ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤ :=
  (isDiscreteLMixing_def μ ℱ 𝒢 Y).mp hY |>.2.2.1 q hq

lemma IsDiscreteLMixing.mixingSum_lt_top {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) :
    ∑' τ : ℕ, (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
      eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ) < ⊤ :=
  (isDiscreteLMixing_def μ ℱ 𝒢 Y).mp hY |>.2.2.2 q hq

lemma IsDiscreteLMixing.memLp {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    MemLp (Y k) q μ :=
  (le_iSup (fun j : ℕ ↦ eLpNorm (Y j) q μ) k).trans_lt (hY.moment_lt_top hq)

lemma IsDiscreteLMixing.integrable {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (k : ℕ) :
    Integrable (Y k) μ :=
  memLp_one_iff_integrable.mp (hY.memLp le_rfl k)

lemma IsDiscreteLMixing.eLpNorm_ne_top {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    eLpNorm (Y k) q μ ≠ ⊤ :=
  (hY.memLp hq k).eLpNorm_ne_top

lemma IsDiscreteLMixing.iSup_eLpNorm_ne_top {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) :
    (⨆ k : ℕ, eLpNorm (Y k) q μ) ≠ ⊤ :=
  (hY.moment_lt_top hq).ne

lemma IsDiscreteLMixing.eLpNorm_le_momentBound {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) (k : ℕ) :
    (eLpNorm (Y k) q μ).toReal ≤ momentBound μ Y q := by
  rw [momentBound_def]
  exact ENNReal.toReal_mono (hY.iSup_eLpNorm_ne_top hq)
    (le_iSup (fun j : ℕ ↦ eLpNorm (Y j) q μ) k)

lemma IsDiscreteLMixing.eLpNorm_sub_condExp_ne_top [CompleteSpace E] {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) (τ k : ℕ) :
    eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ ≠ ⊤ := by
  have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  have hmem : MemLp (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ :=
    (hY.memLp hq k).sub ((hY.memLp hq k).condExp hq')
  exact hmem.eLpNorm_ne_top

lemma IsDiscreteLMixing.iSup_sub_condExp_ne_top {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) (τ : ℕ) :
    (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ) ≠ ⊤ :=
  ((le_tsum (fun t ↦ ⨆ k : ℕ, ⨆ (_ : t ≤ k),
    eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - t)]) ω) q μ) τ).trans_lt
    (hY.mixingSum_lt_top hq)).ne

lemma IsDiscreteLMixing.eLpNorm_sub_condExp_le_mixingCoeff {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) {τ k : ℕ} (hτk : τ ≤ k) :
    (eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ).toReal ≤ mixingCoeff μ 𝒢 Y q τ := by
  rw [mixingCoeff_def]
  refine ENNReal.toReal_mono (hY.iSup_sub_condExp_ne_top hq τ) ?_
  exact le_iSup₂ (f := fun j (_ : τ ≤ j) ↦
    eLpNorm (fun ω ↦ Y j ω - (μ[Y j | 𝒢 (j - τ)]) ω) q μ) k hτk

lemma mixingCoeff_le_of_bound {μ : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} {q : ℝ≥0} {τ : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k : ℕ, τ ≤ k → (eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ).toReal ≤ B)
    (hne : ∀ k : ℕ, τ ≤ k → eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ ≠ ⊤) :
    mixingCoeff μ 𝒢 Y q τ ≤ B := by
  rw [mixingCoeff_def]
  have hsup : (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
      eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ) ≤ ENNReal.ofReal B :=
    iSup₂_le fun k hk ↦ by
      rw [← ENNReal.ofReal_toReal (hne k hk)]
      exact ENNReal.ofReal_le_ofReal (h k hk)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup).trans_eq (ENNReal.toReal_ofReal hB)

lemma IsDiscreteLMixing.summable_mixingCoeff {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) :
    Summable (mixingCoeff μ 𝒢 Y q) := by
  have h : Summable fun τ ↦
      (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ).toReal :=
    ENNReal.summable_toReal (hY.mixingSum_lt_top hq).ne
  have heq : mixingCoeff μ 𝒢 Y q = fun τ ↦
      (⨆ k : ℕ, ⨆ (_ : τ ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ).toReal :=
    funext fun τ ↦ mixingCoeff_def μ 𝒢 Y q τ
  rwa [heq]

lemma IsDiscreteLMixing.mixingCoeff_le_mixingSum {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) (τ : ℕ) :
    mixingCoeff μ 𝒢 Y q τ ≤ mixingSum μ 𝒢 Y q := by
  rw [mixingSum_def]
  exact (hY.summable_mixingCoeff hq).le_tsum τ (fun _ _ ↦ mixingCoeff_nonneg μ 𝒢 Y q _)

variable [CompleteSpace E]

/-- Subtracting a deterministic constant preserves lag-$\tau$ $L^q$-mixing coefficients. -/
lemma mixingCoeff_sub_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    (c : E) (q : ℝ≥0) (τ : ℕ) :
    mixingCoeff μ 𝒢 (fun k ω ↦ Y k ω - c) q τ = mixingCoeff μ 𝒢 Y q τ := by
  rw [mixingCoeff_def, mixingCoeff_def]
  congr 1
  refine iSup_congr fun k ↦ iSup_congr fun _ ↦ eLpNorm_congr_ae ?_
  have hm : 𝒢 (k - τ) ≤ mΩ := hY.pastFuture.future_le (k - τ)
  have hc : (μ[fun _ : Ω ↦ c | 𝒢 (k - τ)]) = fun _ : Ω ↦ c := condExp_const hm c
  have hsub : (μ[fun ω ↦ Y k ω - c | 𝒢 (k - τ)]) =ᵐ[μ]
      (μ[Y k | 𝒢 (k - τ)]) - (μ[fun _ : Ω ↦ c | 𝒢 (k - τ)]) :=
    condExp_sub (hY.integrable k) (integrable_const c) (𝒢 (k - τ))
  filter_upwards [hsub] with ω hω
  rw [hω, Pi.sub_apply, hc]
  abel

/-- Subtracting a deterministic constant preserves $\Gamma_{d,q}$. -/
lemma mixingSum_sub_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    (c : E) (q : ℝ≥0) :
    mixingSum μ 𝒢 (fun k ω ↦ Y k ω - c) q = mixingSum μ 𝒢 Y q := by
  simp only [mixingSum_def, mixingCoeff_sub_const hY c q]

omit [CompleteSpace E] in
/-- Bound on $M_q(\mathbf{y} - c) \le M_q(\mathbf{y}) + \|c\|$. -/
lemma momentBound_sub_const_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    (c : E) {q : ℝ≥0} (hq : 1 ≤ q) :
    momentBound μ (fun k ω ↦ Y k ω - c) q ≤ momentBound μ Y q + ‖c‖ := by
  have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  have hq0 : (q : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hq').ne'
  have hnn : 0 ≤ momentBound μ Y q + ‖c‖ :=
    add_nonneg (momentBound_nonneg μ Y q) (norm_nonneg c)
  refine momentBound_le_of_bound hnn (fun k ↦ ?_) (fun k ↦
    ((hY.memLp hq k).sub (memLp_const c)).eLpNorm_ne_top)
  have htri : eLpNorm (fun ω ↦ Y k ω - c) q μ ≤
      eLpNorm (Y k) q μ + ENNReal.ofReal ‖c‖ := by
    have h1 := eLpNorm_sub_le (μ := μ) (f := Y k) (g := fun _ : Ω ↦ c) hq'
    rw [eLpNorm_const c hq0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
      mul_one, ← ofReal_norm] at h1
    exact h1
  have hne_sum : eLpNorm (Y k) q μ + ENNReal.ofReal ‖c‖ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hY.eLpNorm_ne_top hq k, ENNReal.ofReal_ne_top⟩
  have hk_le : (eLpNorm (Y k) q μ).toReal + ‖c‖ ≤ momentBound μ Y q + ‖c‖ := by
    linarith [hY.eLpNorm_le_momentBound hq k]
  calc (eLpNorm (fun ω ↦ Y k ω - c) q μ).toReal
      ≤ (eLpNorm (Y k) q μ + ENNReal.ofReal ‖c‖).toReal := ENNReal.toReal_mono hne_sum htri
    _ = (eLpNorm (Y k) q μ).toReal + ‖c‖ := by
          rw [ENNReal.toReal_add (hY.eLpNorm_ne_top hq k) ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (norm_nonneg c)]
    _ ≤ momentBound μ Y q + ‖c‖ := hk_le

/-- Shifting by a deterministic constant preserves `IsDiscreteLMixing`. -/
lemma IsDiscreteLMixing.sub_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (c : E) :
    IsDiscreteLMixing μ ℱ 𝒢 (fun k ω ↦ Y k ω - c) := by
  rw [isDiscreteLMixing_def]
  refine ⟨hY.pastFuture, fun k ↦ (hY.stronglyMeasurable k).sub stronglyMeasurable_const,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
    have hq0 : (q : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hq').ne'
    have hle : ∀ k : ℕ, eLpNorm (fun ω ↦ Y k ω - c) q μ ≤
        (⨆ j : ℕ, eLpNorm (Y j) q μ) + ENNReal.ofReal ‖c‖ := fun k ↦ by
      have htri := eLpNorm_sub_le (μ := μ) (f := Y k) (g := fun _ : Ω ↦ c) hq'
      rw [eLpNorm_const c hq0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
        mul_one, ← ofReal_norm] at htri
      exact htri.trans (add_le_add_left (le_iSup (fun j : ℕ ↦ eLpNorm (Y j) q μ) k) _)
    exact (iSup_le hle).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hY.moment_lt_top hq, ENNReal.ofReal_lt_top⟩)
  · have hcongr : ∀ τ : ℕ,
        (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
          eLpNorm (fun ω ↦ (Y k ω - c) - (μ[fun ω' ↦ Y k ω' - c | 𝒢 (k - τ)]) ω) q μ) =
        (⨆ k : ℕ, ⨆ (_ : τ ≤ k),
          eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - τ)]) ω) q μ) := fun τ ↦ by
      refine iSup_congr fun k ↦ iSup_congr fun _ ↦ eLpNorm_congr_ae ?_
      have hm : 𝒢 (k - τ) ≤ mΩ := hY.pastFuture.future_le (k - τ)
      have hc : (μ[fun _ : Ω ↦ c | 𝒢 (k - τ)]) = fun _ : Ω ↦ c := condExp_const hm c
      have hsub : (μ[fun ω ↦ Y k ω - c | 𝒢 (k - τ)]) =ᵐ[μ]
          (μ[Y k | 𝒢 (k - τ)]) - (μ[fun _ : Ω ↦ c | 𝒢 (k - τ)]) :=
        condExp_sub (hY.integrable k) (integrable_const c) (𝒢 (k - τ))
      filter_upwards [hsub] with ω hω
      rw [hω, Pi.sub_apply, hc]
      abel
    simp_rw [hcongr]
    exact hY.mixingSum_lt_top hq

omit [CompleteSpace E] in
/-- Inequality (`eq:Mbound_shifted`): for an $L$-mixing process with mean $\mu_0 = \mathbb{E}[Y_0]$,
$M_q(\mathbf{y} - \mu_0) \le 2 M_q(\mathbf{y})$ for all $q \ge 1$. -/
lemma momentBound_sub_mean_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) :
    momentBound μ (fun k ω ↦ Y k ω - ∫ ω', Y 0 ω' ∂μ) q ≤ 2 * momentBound μ Y q := by
  have hq' : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  have hnorm_mean : ‖∫ ω', Y 0 ω' ∂μ‖ ≤ momentBound μ Y q := by
    have h1 : ‖∫ ω', Y 0 ω' ∂μ‖ ≤ ∫ ω', ‖Y 0 ω'‖ ∂μ := norm_integral_le_integral_norm _
    have h2 : ∫ ω', ‖Y 0 ω'‖ ∂μ = (eLpNorm (Y 0) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hY.memLp le_rfl 0).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm (hY.memLp le_rfl 0).aestronglyMeasurable]
    have h3 : (eLpNorm (Y 0) 1 μ).toReal ≤ (eLpNorm (Y 0) q μ).toReal :=
      ENNReal.toReal_mono (hY.eLpNorm_ne_top hq 0)
        (eLpNorm_le_eLpNorm_of_exponent_le hq' (f := Y 0) (μ := μ))
    exact h1.trans (h2.le.trans (h3.trans (hY.eLpNorm_le_momentBound hq 0)))
  linarith [momentBound_sub_const_le hY (∫ ω', Y 0 ω' ∂μ) hq]

end WithSpace

end DiscreteLMixingAPI

end Papers.arxiv_2504_00217
