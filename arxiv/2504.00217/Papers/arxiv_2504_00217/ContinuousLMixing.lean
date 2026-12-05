module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.LMixingBridge
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Continuous-Time $L$-Mixing, Discrete Equivalence, and Inner-Product Bounds

Formalizes continuous-time $L$-mixing (Section 2.3), continuous-discrete equivalence, and
Section 4 lemmas (Lemma 3 and Lemma 4) of `arXiv:2504.00217v2`.
Omits the source's contradictory typo
$\mathcal{F}_t^+ = \sigma(\bigcup_{\varepsilon > 0} \mathcal{F}_{t+\varepsilon})$
in `IsContinuousPastFuturePair`, and assumes `IntegrableOn k (Set.Icc 0 T) volume` in
`lemma_support_innerProd` to guard against Bochner totalization.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2504_00217
section ContinuousLMixing
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]

/-- Continuous-time past/future $\sigma$-algebra pair $(\mathcal{F}_t, \mathcal{G}_t)$. -/
def IsContinuousPastFuturePair (μ : Measure Ω) (ℱ 𝒢 : ℝ → MeasurableSpace Ω) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ℱ t ≤ mΩ) ∧ (∀ t : ℝ, 0 ≤ t → 𝒢 t ≤ mΩ) ∧
    MonotoneOn ℱ (Set.Ici 0) ∧ AntitoneOn 𝒢 (Set.Ici 0) ∧
    (∀ t : ℝ, t ≤ 0 → 𝒢 t = 𝒢 0) ∧ (∀ t : ℝ, 0 ≤ t → Indep (ℱ t) (𝒢 t) μ)
lemma isContinuousPastFuturePair_def (μ : Measure Ω) (ℱ 𝒢 : ℝ → MeasurableSpace Ω) :
    IsContinuousPastFuturePair μ ℱ 𝒢 ↔
      (∀ t : ℝ, 0 ≤ t → ℱ t ≤ mΩ) ∧ (∀ t : ℝ, 0 ≤ t → 𝒢 t ≤ mΩ) ∧
        MonotoneOn ℱ (Set.Ici 0) ∧ AntitoneOn 𝒢 (Set.Ici 0) ∧
        (∀ t : ℝ, t ≤ 0 → 𝒢 t = 𝒢 0) ∧ (∀ t : ℝ, 0 ≤ t → Indep (ℱ t) (𝒢 t) μ) := by rfl

section
variable {μ : Measure Ω} {ℱ 𝒢 : ℝ → MeasurableSpace Ω}
lemma IsContinuousPastFuturePair.past_le (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) {t : ℝ}
    (ht : 0 ≤ t) : ℱ t ≤ mΩ := hpf.1 t ht
lemma IsContinuousPastFuturePair.future_le (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) {t : ℝ}
    (ht : 0 ≤ t) : 𝒢 t ≤ mΩ := hpf.2.1 t ht
lemma IsContinuousPastFuturePair.mono_past (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) :
    MonotoneOn ℱ (Set.Ici 0) := hpf.2.2.1
lemma IsContinuousPastFuturePair.anti_future (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) :
    AntitoneOn 𝒢 (Set.Ici 0) := hpf.2.2.2.1
lemma IsContinuousPastFuturePair.future_nonpos (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) {t : ℝ}
    (ht : t ≤ 0) : 𝒢 t = 𝒢 0 := hpf.2.2.2.2.1 t ht
lemma IsContinuousPastFuturePair.indep (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) {t : ℝ}
    (ht : 0 ≤ t) : Indep (ℱ t) (𝒢 t) μ := hpf.2.2.2.2.2 t ht
lemma IsContinuousPastFuturePair.future_le_all (hpf : IsContinuousPastFuturePair μ ℱ 𝒢) (t : ℝ) :
    𝒢 t ≤ mΩ :=
  (le_total t 0).elim (fun ht ↦ hpf.future_nonpos ht ▸ hpf.future_le le_rfl) hpf.future_le
end

variable [NormedAddCommGroup E]
/-- Uniform $L^q(\mu)$ moment bound $M_q(\mathbf{y}) = \sup_{t \ge 0} \|\mathbf{y}_t\|_{L_q}$. -/
noncomputable def contMomentBound (μ : Measure Ω) (Y : ℝ → Ω → E) (q : ℝ≥0) : ℝ :=
  (⨆ t : ℝ, ⨆ (_ : 0 ≤ t), eLpNorm (Y t) q μ).toReal
lemma contMomentBound_def (μ : Measure Ω) (Y : ℝ → Ω → E) (q : ℝ≥0) :
    contMomentBound μ Y q = (⨆ t : ℝ, ⨆ (_ : 0 ≤ t), eLpNorm (Y t) q μ).toReal := by rfl
lemma contMomentBound_nonneg (μ : Measure Ω) (Y : ℝ → Ω → E) (q : ℝ≥0) :
    0 ≤ contMomentBound μ Y q := ENNReal.toReal_nonneg

section CondExpStats
variable [NormedSpace ℝ E]
/-- Continuous-time lag-$\tau$ $L^q$-mixing coefficient
$\gamma_q(\tau, \mathbf{y}) = \sup_{t \ge \max(0, \tau)}
\|\mathbf{y}_t - \mathbb{E}[\mathbf{y}_t \mid \mathcal{G}_{t-\tau}]\|_{L_q}$. -/
noncomputable def contMixingCoeff (μ : Measure Ω) (𝒢 : ℝ → MeasurableSpace Ω)
    (Y : ℝ → Ω → E) (q : ℝ≥0) (τ : ℝ) : ℝ :=
  (⨆ t : ℝ, ⨆ (_ : max 0 τ ≤ t),
    eLpNorm (fun ω ↦ Y t ω - (μ[Y t | 𝒢 (t - τ)]) ω) q μ).toReal
lemma contMixingCoeff_def (μ : Measure Ω) (𝒢 : ℝ → MeasurableSpace Ω)
    (Y : ℝ → Ω → E) (q : ℝ≥0) (τ : ℝ) :
    contMixingCoeff μ 𝒢 Y q τ = (⨆ t : ℝ, ⨆ (_ : max 0 τ ≤ t),
      eLpNorm (fun ω ↦ Y t ω - (μ[Y t | 𝒢 (t - τ)]) ω) q μ).toReal := by rfl
lemma contMixingCoeff_nonneg (μ : Measure Ω) (𝒢 : ℝ → MeasurableSpace Ω)
    (Y : ℝ → Ω → E) (q : ℝ≥0) (τ : ℝ) : 0 ≤ contMixingCoeff μ 𝒢 Y q τ := ENNReal.toReal_nonneg

/-- Cumulative continuous-time $L^q$-mixing integral
$\Gamma_q(\mathbf{y}) = \int_0^\infty \gamma_q(\tau, \mathbf{y}) \, d\tau$. -/
noncomputable def contMixingSum (μ : Measure Ω) (𝒢 : ℝ → MeasurableSpace Ω)
    (Y : ℝ → Ω → E) (q : ℝ≥0) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), contMixingCoeff μ 𝒢 Y q τ
lemma contMixingSum_def (μ : Measure Ω) (𝒢 : ℝ → MeasurableSpace Ω)
    (Y : ℝ → Ω → E) (q : ℝ≥0) :
    contMixingSum μ 𝒢 Y q = ∫ τ in Set.Ioi (0 : ℝ), contMixingCoeff μ 𝒢 Y q τ := by rfl
lemma contMixingSum_nonneg (μ : Measure Ω) (𝒢 : ℝ → MeasurableSpace Ω)
    (Y : ℝ → Ω → E) (q : ℝ≥0) : 0 ≤ contMixingSum μ 𝒢 Y q :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ contMixingCoeff_nonneg μ 𝒢 Y q _

/-- Continuous-time ($\mathbb{R}_{\ge 0}$-indexed) $L$-mixing process with respect to
$(\mathcal{F}, \mathcal{G})$. -/
def IsContinuousLMixing (μ : Measure Ω) (ℱ 𝒢 : ℝ → MeasurableSpace Ω) (Y : ℝ → Ω → E) : Prop :=
  IsContinuousPastFuturePair μ ℱ 𝒢 ∧ (∀ t : ℝ, 0 ≤ t → StronglyMeasurable[ℱ t] (Y t)) ∧
    (∀ q : ℝ≥0, 1 ≤ q → ⨆ t : ℝ, ⨆ (_ : 0 ≤ t), eLpNorm (Y t) q μ < ⊤) ∧
    (∀ q : ℝ≥0, 1 ≤ q → IntegrableOn (contMixingCoeff μ 𝒢 Y q) (Set.Ioi (0 : ℝ)) volume)
lemma isContinuousLMixing_def (μ : Measure Ω) (ℱ 𝒢 : ℝ → MeasurableSpace Ω) (Y : ℝ → Ω → E) :
    IsContinuousLMixing μ ℱ 𝒢 Y ↔
      IsContinuousPastFuturePair μ ℱ 𝒢 ∧ (∀ t : ℝ, 0 ≤ t → StronglyMeasurable[ℱ t] (Y t)) ∧
        (∀ q : ℝ≥0, 1 ≤ q → ⨆ t : ℝ, ⨆ (_ : 0 ≤ t), eLpNorm (Y t) q μ < ⊤) ∧
        (∀ q : ℝ≥0, 1 ≤ q →
          IntegrableOn (contMixingCoeff μ 𝒢 Y q) (Set.Ioi (0 : ℝ)) volume) := by rfl

private lemma eLpNorm_sub_condExp_le_two [CompleteSpace E] {μ : Measure Ω}
    {m : MeasurableSpace Ω} {f : Ω → E} {q : ℝ≥0} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ f ω - (μ[f | m]) ω) q μ ≤ 2 * eLpNorm f q μ :=
  (eLpNorm_sub_le (by exact_mod_cast hq)).trans
    ((add_le_add_right (eLpNorm_condExp_le_eLpNorm f (by exact_mod_cast hq)) _).trans_eq
      (two_mul _).symm)
section
variable {μ : Measure Ω} {ℱ 𝒢 : ℝ → MeasurableSpace Ω} {Y : ℝ → Ω → E}
lemma IsContinuousLMixing.pastFuture (hY : IsContinuousLMixing μ ℱ 𝒢 Y) :
    IsContinuousPastFuturePair μ ℱ 𝒢 := hY.1
lemma IsContinuousLMixing.stronglyMeasurable (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {t : ℝ}
    (ht : 0 ≤ t) : StronglyMeasurable[ℱ t] (Y t) := hY.2.1 t ht
lemma IsContinuousLMixing.moment_lt_top (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {q : ℝ≥0}
    (hq : 1 ≤ q) : ⨆ t : ℝ, ⨆ (_ : 0 ≤ t), eLpNorm (Y t) q μ < ⊤ := hY.2.2.1 q hq
lemma IsContinuousLMixing.integrableOn_mixingCoeff (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {q : ℝ≥0}
    (hq : 1 ≤ q) :
    IntegrableOn (contMixingCoeff μ 𝒢 Y q) (Set.Ioi (0 : ℝ)) volume := hY.2.2.2 q hq
lemma IsContinuousLMixing.memLp (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (Y t) q μ :=
  (le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦ eLpNorm (Y u) q μ) t ht).trans_lt (hY.moment_lt_top hq)
lemma IsContinuousLMixing.integrable (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (Y t) μ := memLp_one_iff_integrable.mp (hY.memLp le_rfl ht)
lemma IsContinuousLMixing.eLpNorm_le_contMomentBound (hY : IsContinuousLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    (eLpNorm (Y t) q μ).toReal ≤ contMomentBound μ Y q :=
  ENNReal.toReal_mono (hY.moment_lt_top hq).ne
    (le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦ eLpNorm (Y u) q μ) t ht)
lemma IsContinuousLMixing.iSup_sub_condExp_ne_top [CompleteSpace E]
    (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) (τ : ℝ) :
    (⨆ t : ℝ, ⨆ (_ : max 0 τ ≤ t),
      eLpNorm (fun ω ↦ Y t ω - (μ[Y t | 𝒢 (t - τ)]) ω) q μ) ≠ ⊤ := by
  refine ((iSup₂_le fun t ht ↦ (eLpNorm_sub_condExp_le_two hq).trans ?_).trans_lt
    (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) (hY.moment_lt_top hq))).ne
  gcongr; exact le_iSup₂ (f := fun u (_ : 0 ≤ u) ↦ eLpNorm (Y u) q μ) t ((le_max_left 0 τ).trans ht)
lemma IsContinuousLMixing.eLpNorm_sub_condExp_le_contMixingCoeff [CompleteSpace E]
    (hY : IsContinuousLMixing μ ℱ 𝒢 Y) {q : ℝ≥0} (hq : 1 ≤ q) {τ t : ℝ}
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) :
    (eLpNorm (fun ω ↦ Y t ω - (μ[Y t | 𝒢 (t - τ)]) ω) q μ).toReal ≤
      contMixingCoeff μ 𝒢 Y q τ :=
  ENNReal.toReal_mono (hY.iSup_sub_condExp_ne_top hq τ)
    (le_iSup₂ (f := fun u (_ : max 0 τ ≤ u) ↦
      eLpNorm (fun ω ↦ Y u ω - (μ[Y u | 𝒢 (u - τ)]) ω) q μ) t (max_le (hτ.trans hτt) hτt))
end
end CondExpStats
end ContinuousLMixing

section ContinuousDiscreteEquivalence
section StepDefs
variable {Ω E : Type*}

/-- Piecewise-constant continuous-time past filtration $\mathcal{F}_{\lfloor t \rfloor}$. -/
@[instance_reducible] noncomputable def stepPast (ℱ : ℕ → MeasurableSpace Ω) (t : ℝ) :
    MeasurableSpace Ω := ℱ (Int.toNat ⌊t⌋)
lemma stepPast_def (ℱ : ℕ → MeasurableSpace Ω) (t : ℝ) :
    stepPast ℱ t = ℱ (Int.toNat ⌊t⌋) := by rfl
@[simp] lemma stepPast_nat (ℱ : ℕ → MeasurableSpace Ω) (k : ℕ) :
    stepPast ℱ (k : ℝ) = ℱ k := by simp [stepPast]

/-- Piecewise-constant continuous-time future filtration $\mathcal{G}_{\lfloor t \rfloor}$. -/
@[instance_reducible] noncomputable def stepFuture (𝒢 : ℕ → MeasurableSpace Ω) (t : ℝ) :
    MeasurableSpace Ω := 𝒢 (Int.toNat ⌊t⌋)
lemma stepFuture_def (𝒢 : ℕ → MeasurableSpace Ω) (t : ℝ) :
    stepFuture 𝒢 t = 𝒢 (Int.toNat ⌊t⌋) := by rfl
@[simp] lemma stepFuture_nat (𝒢 : ℕ → MeasurableSpace Ω) (k : ℕ) :
    stepFuture 𝒢 (k : ℝ) = 𝒢 k := by simp [stepFuture]

/-- Piecewise-constant continuous-time embedding $\mathbf{y}_{\lfloor t \rfloor}$. -/
noncomputable def stepProcess (Y : ℕ → Ω → E) (t : ℝ) (ω : Ω) : E := Y (Int.toNat ⌊t⌋) ω
lemma stepProcess_def (Y : ℕ → Ω → E) (t : ℝ) (ω : Ω) :
    stepProcess Y t ω = Y (Int.toNat ⌊t⌋) ω := by rfl
@[simp] lemma stepProcess_nat (Y : ℕ → Ω → E) (k : ℕ) :
    stepProcess Y (k : ℝ) = Y k := funext fun ω ↦ by simp [stepProcess]
end StepDefs

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
/-- Continuous-discrete past/future filtration equivalence. -/
theorem isContinuousPastFuturePair_step_iff {μ : Measure Ω} {ℱ 𝒢 : ℕ → MeasurableSpace Ω} :
    IsContinuousPastFuturePair μ (stepPast ℱ) (stepFuture 𝒢) ↔ IsDiscretePastFuturePair μ ℱ 𝒢 := by
  rw [isContinuousPastFuturePair_def, isDiscretePastFuturePair_def]
  refine ⟨fun hpf ↦ ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩,
      fun hpf ↦ ⟨fun _ _ ↦ hpf.1 _, fun _ _ ↦ hpf.2.1 _,
        fun _ _ _ _ hst ↦ hpf.2.2.1 (Int.toNat_le_toNat (Int.floor_mono hst)),
        fun _ _ _ _ hst ↦ hpf.2.2.2.1 (Int.toNat_le_toNat (Int.floor_mono hst)),
        fun t ht ↦ ?_, fun _ _ ↦ hpf.2.2.2.2 _⟩⟩
  · simpa only [stepPast_nat] using hpf.1 (k : ℝ) k.cast_nonneg
  · simpa only [stepFuture_nat] using hpf.2.1 (k : ℝ) k.cast_nonneg
  · simpa only [stepPast_nat] using hpf.2.2.1 k₁.cast_nonneg k₂.cast_nonneg (Nat.cast_le.mpr hk)
  · simpa only [stepFuture_nat] using hpf.2.2.2.1 k₁.cast_nonneg k₂.cast_nonneg (Nat.cast_le.mpr hk)
  · simpa only [stepPast_nat, stepFuture_nat] using hpf.2.2.2.2.2 (k : ℝ) k.cast_nonneg
  · have hfl : ⌊t⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
    simp [stepFuture, Int.toNat_of_nonpos hfl]

variable [NormedAddCommGroup E]
private lemma iSup_eLpNorm_stepProcess_eq (μ : Measure Ω) (Y : ℕ → Ω → E) (q : ℝ≥0) :
    (⨆ t : ℝ, ⨆ (_ : 0 ≤ t), eLpNorm (stepProcess Y t) q μ) = ⨆ k : ℕ, eLpNorm (Y k) q μ :=
  le_antisymm (iSup₂_le fun t _ ↦ le_iSup (fun k ↦ eLpNorm (Y k) q μ) (Int.toNat ⌊t⌋))
    (iSup_le fun k ↦ (stepProcess_nat Y k).symm ▸
      le_iSup₂ (f := fun t (_ : 0 ≤ t) ↦ eLpNorm (stepProcess Y t) q μ) (k : ℝ) k.cast_nonneg)
/-- Moment bounds are unchanged under piecewise-constant continuous-time embedding. -/
theorem contMomentBound_stepProcess (μ : Measure Ω) (Y : ℕ → Ω → E) (q : ℝ≥0) :
    contMomentBound μ (stepProcess Y) q = momentBound μ Y q := by
  rw [contMomentBound_def, momentBound_def, iSup_eLpNorm_stepProcess_eq]

variable [NormedSpace ℝ E]
private lemma stepProcess_term_le {μ : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} {q : ℝ≥0} {t τ : ℝ} {k n : ℕ}
    (hk : Int.toNat ⌊t⌋ = k) (hj : Int.toNat ⌊t - τ⌋ = k - n) (hnk : n ≤ k) :
    eLpNorm (fun ω ↦ stepProcess Y t ω - (μ[stepProcess Y t | stepFuture 𝒢 (t - τ)]) ω) q μ ≤
      ⨆ j : ℕ, ⨆ (_ : n ≤ j), eLpNorm (fun ω ↦ Y j ω - (μ[Y j | 𝒢 (j - n)]) ω) q μ := by
  rw [show stepProcess Y t = Y k from funext fun ω ↦ by rw [stepProcess_def, hk],
    stepFuture_def, hj]
  exact le_iSup₂ (f := fun j (_ : n ≤ j) ↦
    eLpNorm (fun ω ↦ Y j ω - (μ[Y j | 𝒢 (j - n)]) ω) q μ) k hnk
private lemma le_stepProcess_sup {μ : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω}
    {Y : ℕ → Ω → E} {q : ℝ≥0} {τ t : ℝ} {k n : ℕ}
    (ht : max 0 τ ≤ t) (hk : Int.toNat ⌊t⌋ = k) (hj : Int.toNat ⌊t - τ⌋ = k - n) :
    eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - n)]) ω) q μ ≤ ⨆ u : ℝ, ⨆ (_ : max 0 τ ≤ u),
      eLpNorm (fun ω ↦ stepProcess Y u ω - (μ[stepProcess Y u | stepFuture 𝒢 (u - τ)]) ω) q μ := by
  rw [show Y k = stepProcess Y t from funext fun ω ↦ by rw [stepProcess_def, hk],
    show 𝒢 (k - n) = stepFuture 𝒢 (t - τ) from by rw [stepFuture_def, hj]]
  exact le_iSup₂ (f := fun u (_ : max 0 τ ≤ u) ↦
    eLpNorm (fun ω ↦ stepProcess Y u ω - (μ[stepProcess Y u | stepFuture 𝒢 (u - τ)]) ω) q μ) t ht
/-- At integer lags `n : ℕ`, `contMixingCoeff` of `stepProcess Y` equals `mixingCoeff μ 𝒢 Y q n`. -/
theorem contMixingCoeff_stepProcess_nat (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) (n : ℕ) :
    contMixingCoeff μ (stepFuture 𝒢) (stepProcess Y) q (n : ℝ) = mixingCoeff μ 𝒢 Y q n := by
  rw [contMixingCoeff_def, mixingCoeff_def]; congr 1
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup₂_le fun k hk ↦ ?_)
  · have hnt : (n : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr ((le_max_right 0 (n : ℝ)).trans ht)
    exact stepProcess_term_le rfl (by rw [show ⌊t - (n : ℝ)⌋ = ⌊t⌋ - (n : ℤ) by simp]; omega)
      (by omega)
  · exact le_stepProcess_sup (max_le k.cast_nonneg (Nat.cast_le.mpr hk)) (by simp)
      (by rw [show (k : ℝ) - (n : ℝ) = ((k - n : ℕ) : ℝ) by rw [Nat.cast_sub hk],
        Int.floor_natCast, Int.toNat_natCast])

private lemma iSup_stepProcess_sub_condExp_Ioo (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω)
    (Y : ℕ → Ω → E) (q : ℝ≥0) {n : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    (⨆ t : ℝ, ⨆ (_ : max 0 τ ≤ t),
      eLpNorm (fun ω ↦ stepProcess Y t ω - (μ[stepProcess Y t | stepFuture 𝒢 (t - τ)]) ω) q μ) =
      max (⨆ k : ℕ, ⨆ (_ : n ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - n)]) ω) q μ)
        (⨆ k : ℕ, ⨆ (_ : n + 1 ≤ k),
          eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - (n + 1))]) ω) q μ) := by
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg n).trans hτ.1.le
  have hfl_eq : ∀ {x : ℝ} {m : ℕ}, (m : ℝ) ≤ x → x < (m : ℝ) + 1 → Int.toNat ⌊x⌋ = m :=
    fun {x} {m} hx0 hx1 ↦ by
      rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx0, by exact_mod_cast hx1⟩, Int.toNat_natCast]
  refine le_antisymm (iSup₂_le fun t ht ↦ ?_)
    (max_le (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun k hk ↦ ?_))
  · have hτt : τ ≤ t := (le_max_right 0 τ).trans ht
    have hk_eq : ((Int.toNat ⌊t⌋ : ℕ) : ℝ) = ⌊t⌋ := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hτ0.trans hτt))
    have hnk : n ≤ Int.toNat ⌊t⌋ := Nat.lt_succ_iff.mp
      (by exact_mod_cast hτ.1.trans (hτt.trans_lt (hk_eq ▸ Int.lt_floor_add_one t)))
    rcases le_or_gt ((Int.toNat ⌊t⌋ : ℝ) - n) (t - τ) with hge | hlt
    · exact (stepProcess_term_le rfl (hfl_eq (by rw [Nat.cast_sub hnk]; exact hge)
        (by rw [Nat.cast_sub hnk]; linarith [hτ.1, hk_eq ▸ Int.lt_floor_add_one t])) hnk).trans
        (le_max_left _ _)
    · have hnk1 : n + 1 ≤ Int.toNat ⌊t⌋ := Nat.lt_of_le_of_ne hnk fun h ↦ by
        have : (Int.toNat ⌊t⌋ : ℝ) = n := by exact_mod_cast h.symm
        linarith
      exact (stepProcess_term_le rfl (hfl_eq
        (by rw [Nat.cast_sub hnk1]; push_cast; linarith [hτ.2, hk_eq ▸ Int.floor_le t])
        (by rw [Nat.cast_sub hnk1]; push_cast; linarith)) hnk1).trans (le_max_right _ _)
  · exact le_stepProcess_sup (max_le (add_nonneg k.cast_nonneg (sub_nonneg.mpr hτ.1.le))
      (by linarith [show (n : ℝ) ≤ k from Nat.cast_le.mpr hk]))
      (hfl_eq (by linarith [hτ.1]) (by linarith [hτ.2]))
      (by rw [show (k : ℝ) + (τ - n) - τ = ((k - n : ℕ) : ℝ) by rw [Nat.cast_sub hk]; ring,
        Int.floor_natCast, Int.toNat_natCast])
  · exact le_stepProcess_sup (max_le k.cast_nonneg (hτ.2.le.trans (by exact_mod_cast hk))) (by simp)
      (hfl_eq (by rw [Nat.cast_sub hk]; push_cast; linarith [hτ.2])
        (by rw [Nat.cast_sub hk]; push_cast; linarith [hτ.1]))

private lemma iSup_sub_condExp_ne_top_of_moment_lt_top [CompleteSpace E] {μ : Measure Ω}
    {𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hM : ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤) (n : ℕ) :
    (⨆ k : ℕ, ⨆ (_ : n ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - n)]) ω) q μ) ≠ ⊤ := by
  refine ((iSup₂_le fun k _ ↦ (eLpNorm_sub_condExp_le_two hq).trans ?_).trans_lt
    (ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hM)).ne
  gcongr; exact le_iSup (fun j ↦ eLpNorm (Y j) q μ) k
/-- On `(n, n + 1)`, `contMixingCoeff` of `stepProcess Y` equals
`max (mixingCoeff μ 𝒢 Y q n) (mixingCoeff μ 𝒢 Y q (n + 1))`. -/
theorem contMixingCoeff_stepProcess_Ioo [CompleteSpace E] {μ : Measure Ω}
    {𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hM : ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤) {n : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) :
    contMixingCoeff μ (stepFuture 𝒢) (stepProcess Y) q τ =
      max (mixingCoeff μ 𝒢 Y q n) (mixingCoeff μ 𝒢 Y q (n + 1)) := by
  let f : ℕ → ℝ≥0∞ := fun m ↦
    ⨆ k : ℕ, ⨆ (_ : m ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - m)]) ω) q μ
  rw [contMixingCoeff_def, mixingCoeff_def, mixingCoeff_def,
    iSup_stepProcess_sub_condExp_Ioo μ 𝒢 Y q hτ]
  rcases le_total (f n) (f (n + 1)) with hle | hle
  · rw [max_eq_right hle, max_eq_right
      (ENNReal.toReal_mono (iSup_sub_condExp_ne_top_of_moment_lt_top hq hM (n + 1)) hle)]
  · rw [max_eq_left hle, max_eq_left
      (ENNReal.toReal_mono (iSup_sub_condExp_ne_top_of_moment_lt_top hq hM n) hle)]
private lemma Ioi_ae_eq_iUnion_Ioo_nat :
    (Set.Ioi (0 : ℝ)) =ᵐ[volume] ⋃ n : ℕ, Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
  refine ae_eq_set.mpr ⟨measure_mono_null (fun τ ⟨hτ0, hτnot⟩ ↦ ?_)
    ((Set.countable_range ((↑) : ℕ → ℝ)).measure_zero volume), ?_⟩
  · have hfl : ((Int.toNat ⌊τ⌋ : ℕ) : ℝ) = (⌊τ⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hτ0.le)
    exact (hfl ▸ Int.floor_le τ).eq_or_lt.elim (fun h ↦ ⟨Int.toNat ⌊τ⌋, h⟩) fun hgt ↦
      False.elim (hτnot (Set.mem_iUnion.mpr ⟨Int.toNat ⌊τ⌋, hgt, hfl ▸ Int.lt_floor_add_one τ⟩))
  · rw [show (⋃ n : ℕ, Set.Ioo (n : ℝ) ((n : ℝ) + 1)) \ Set.Ioi (0 : ℝ) = ∅ from
      Set.sdiff_eq_empty.mpr (Set.iUnion_subset fun n _ hx ↦
        (Nat.cast_nonneg (α := ℝ) n).trans_lt hx.1), measure_empty]
private lemma pairwise_disjoint_Ioo_nat :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Set.Ioo (n : ℝ) ((n : ℝ) + 1)) := by
  intro i j hij; wlog hlt : i < j
  · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  rw [Function.onFun, Set.disjoint_left]; intro _ hi hj
  linarith [hi.2, hj.1, show (i : ℝ) + 1 ≤ (j : ℝ) by exact_mod_cast hlt]
/-- Almost everywhere on $(0, \infty)$, `contMixingCoeff` of `stepProcess Y` equals
$\max\{\gamma_q(\lfloor \tau \rfloor, \mathbf{y}),
\gamma_q(\lfloor \tau \rfloor + 1, \mathbf{y})\}$. -/
theorem contMixingCoeff_stepProcess_ae_eq [CompleteSpace E] {μ : Measure Ω}
    {𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hM : ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤) :
    contMixingCoeff μ (stepFuture 𝒢) (stepProcess Y) q =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun τ ↦ max (mixingCoeff μ 𝒢 Y q (Int.toNat ⌊τ⌋))
        (mixingCoeff μ 𝒢 Y q (Int.toNat ⌊τ⌋ + 1)) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_iUnion_Ioo_nat]
  refine (ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)).mpr ?_
  filter_upwards with τ hτ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hτ
  rw [show Int.toNat ⌊τ⌋ = n by rw [Int.floor_eq_iff.mpr ⟨hn.1.le, hn.2⟩, Int.toNat_natCast]]
  exact contMixingCoeff_stepProcess_Ioo hq hM hn
private lemma summable_max_mixingCoeff_iff {μ : Measure Ω}
    (𝒢 : ℕ → MeasurableSpace Ω) (Y : ℕ → Ω → E) (q : ℝ≥0) :
    Summable (fun n ↦ max (mixingCoeff μ 𝒢 Y q n) (mixingCoeff μ 𝒢 Y q (n + 1))) ↔
      Summable (mixingCoeff μ 𝒢 Y q) :=
  ⟨fun ha ↦ Summable.of_nonneg_of_le (fun _ ↦ mixingCoeff_nonneg μ 𝒢 Y q _)
      (fun _ ↦ le_max_left _ _) ha,
    fun hγ ↦ Summable.of_nonneg_of_le (fun _ ↦ le_max_of_le_left (mixingCoeff_nonneg μ 𝒢 Y q _))
      (fun _ ↦ max_le (le_add_of_nonneg_right (mixingCoeff_nonneg μ 𝒢 Y q _))
        (le_add_of_nonneg_left (mixingCoeff_nonneg μ 𝒢 Y q _)))
      (hγ.add ((summable_nat_add_iff 1).mpr hγ))⟩
private lemma integrableOn_stepProcess_iff_summable [CompleteSpace E] {μ : Measure Ω}
    {𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} {q : ℝ≥0} (hq : 1 ≤ q)
    (hM : ⨆ k : ℕ, eLpNorm (Y k) q μ < ⊤) :
    IntegrableOn (contMixingCoeff μ (stepFuture 𝒢) (stepProcess Y) q)
      (Set.Ioi (0 : ℝ)) volume ↔ Summable (mixingCoeff μ 𝒢 Y q) := by
  let a : ℕ → ℝ := fun n ↦ max (mixingCoeff μ 𝒢 Y q n) (mixingCoeff μ 𝒢 Y q (n + 1))
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ le_max_of_le_left (mixingCoeff_nonneg μ 𝒢 Y q n)
  have hlint : ∫⁻ τ in Set.Ioi (0 : ℝ),
        ‖contMixingCoeff μ (stepFuture 𝒢) (stepProcess Y) q τ‖ₑ ∂volume =
      ∑' n : ℕ, ENNReal.ofReal (a n) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_iUnion_Ioo_nat,
      lintegral_iUnion (fun _ ↦ measurableSet_Ioo) pairwise_disjoint_Ioo_nat]
    exact tsum_congr fun n ↦ by
      rw [setLIntegral_congr_fun measurableSet_Ioo (fun τ hτ ↦ by
          rw [contMixingCoeff_stepProcess_Ioo hq hM hτ, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (ha_nn n)]),
        setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  rw [← summable_max_mixingCoeff_iff 𝒢 Y q, IntegrableOn]
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hsum ↦ ⟨?_, ?_⟩⟩
  · change _ < ⊤ at hlt; rw [hlint] at hlt
    exact (ENNReal.summable_toReal hlt.ne).congr fun n ↦ ENNReal.toReal_ofReal (ha_nn n)
  · exact ((measurable_of_countable a).comp ((measurable_of_countable Int.toNat).comp
      (Monotone.measurable fun _ _ h ↦ Int.floor_mono h))).stronglyMeasurable
        |>.aestronglyMeasurable.congr (contMixingCoeff_stepProcess_ae_eq (𝒢 := 𝒢) hq hM).symm
  · change _ < ⊤; rw [hlint, ← ENNReal.ofReal_tsum_of_nonneg ha_nn hsum]
    exact ENNReal.ofReal_lt_top
/-- Exact series expression $\Gamma_q(\mathbf{y}_{\lfloor \cdot \rfloor}) =
\sum_{n=0}^\infty \max\{\gamma_q(n, \mathbf{y}), \gamma_q(n + 1, \mathbf{y})\}$. -/
theorem contMixingSum_stepProcess_eq [CompleteSpace E] {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) :
    contMixingSum μ (stepFuture 𝒢) (stepProcess Y) q =
      ∑' n : ℕ, max (mixingCoeff μ 𝒢 Y q n) (mixingCoeff μ 𝒢 Y q (n + 1)) := by
  rw [contMixingSum_def, Measure.restrict_congr_set Ioi_ae_eq_iUnion_Ioo_nat,
    integral_iUnion (fun _ ↦ measurableSet_Ioo) pairwise_disjoint_Ioo_nat
      (by rw [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_iUnion_Ioo_nat]
          exact (integrableOn_stepProcess_iff_summable hq (hY.moment_lt_top hq)).mpr
            (hY.summable_mixingCoeff hq))]
  exact tsum_congr fun n ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (fun _ hτ ↦ contMixingCoeff_stepProcess_Ioo hq (hY.moment_lt_top hq) hτ),
      setIntegral_const, Measure.real, Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
/-- Section 2.3 cumulative mixing bounds:
$\Gamma_{d,q}(\mathbf{y}) \le \Gamma_q(\mathbf{y}_{\lfloor \cdot \rfloor}) \le
2 \Gamma_{d,q}(\mathbf{y})$. -/
theorem contMixingSum_stepProcess_bounds [CompleteSpace E] {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} (hY : IsDiscreteLMixing μ ℱ 𝒢 Y)
    {q : ℝ≥0} (hq : 1 ≤ q) :
    mixingSum μ 𝒢 Y q ≤ contMixingSum μ (stepFuture 𝒢) (stepProcess Y) q ∧
      contMixingSum μ (stepFuture 𝒢) (stepProcess Y) q ≤ 2 * mixingSum μ 𝒢 Y q := by
  let γ := mixingCoeff μ 𝒢 Y q
  have hγ_sum : Summable γ := hY.summable_mixingCoeff hq
  have ha_sum := (summable_max_mixingCoeff_iff 𝒢 Y q).mpr hγ_sum
  rw [contMixingSum_stepProcess_eq hY hq, mixingSum_def]
  refine ⟨hγ_sum.tsum_le_tsum (fun n ↦ le_max_left _ _) ha_sum, ?_⟩
  have h1 := ha_sum.tsum_le_tsum (fun _ ↦ max_le
    (le_add_of_nonneg_right (mixingCoeff_nonneg μ 𝒢 Y q _))
    (le_add_of_nonneg_left (mixingCoeff_nonneg μ 𝒢 Y q _)))
    (hγ_sum.add ((summable_nat_add_iff 1).mpr hγ_sum))
  have h2 : ∑' n : ℕ, γ (n + 1) ≤ ∑' n : ℕ, γ n := by
    have := hγ_sum.tsum_eq_zero_add; linarith [mixingCoeff_nonneg μ 𝒢 Y q 0]
  rw [hγ_sum.tsum_add ((summable_nat_add_iff 1).mpr hγ_sum)] at h1; linarith
/-- Section 2.3 equivalence: `stepProcess Y` is continuous-time $L$-mixing with respect to
`(stepPast ℱ, stepFuture 𝒢)` iff `Y` is discrete-time $L$-mixing with respect to `(ℱ, 𝒢)`. -/
theorem isContinuousLMixing_stepProcess_iff [CompleteSpace E] {μ : Measure Ω}
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → E} :
    IsContinuousLMixing μ (stepPast ℱ) (stepFuture 𝒢) (stepProcess Y) ↔
      IsDiscreteLMixing μ ℱ 𝒢 Y := by
  rw [isContinuousLMixing_def, isDiscreteLMixing_def, isContinuousPastFuturePair_step_iff]
  simp_rw [iSup_eLpNorm_stepProcess_eq]
  have hmeas_iff : (∀ t : ℝ, 0 ≤ t → StronglyMeasurable[stepPast ℱ t] (stepProcess Y t)) ↔
      ∀ k : ℕ, StronglyMeasurable[ℱ k] (Y k) :=
    ⟨fun h k ↦ by have hk := h (k : ℝ) k.cast_nonneg; rwa [stepPast_nat, stepProcess_nat] at hk,
      fun h t _ ↦ h (Int.toNat ⌊t⌋)⟩
  refine ⟨fun ⟨hpf, hsm, hM, hmix⟩ ↦ ⟨hpf, hmeas_iff.mp hsm, hM, fun q hq ↦ ?_⟩,
      fun ⟨hpf, hsm, hM, hmix⟩ ↦ ⟨hpf, hmeas_iff.mpr hsm, hM, fun q hq ↦
        (integrableOn_stepProcess_iff_summable hq (hM q hq)).mpr ?_⟩⟩
  · rw [show (fun n : ℕ ↦ ⨆ k : ℕ, ⨆ (_ : n ≤ k),
          eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - n)]) ω) q μ) =
        fun n ↦ ENNReal.ofReal (mixingCoeff μ 𝒢 Y q n) from funext fun n ↦ by
      rw [mixingCoeff_def, ENNReal.ofReal_toReal
        (iSup_sub_condExp_ne_top_of_moment_lt_top hq (hM q hq) n)],
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mixingCoeff_nonneg μ 𝒢 Y q n)
        ((integrableOn_stepProcess_iff_summable hq (hM q hq)).mp (hmix q hq))]
    exact ENNReal.ofReal_lt_top
  · have hsum := ENNReal.summable_toReal (hmix q hq).ne
    rwa [show mixingCoeff μ 𝒢 Y q = fun n : ℕ ↦
        (⨆ k : ℕ, ⨆ (_ : n ≤ k), eLpNorm (fun ω ↦ Y k ω - (μ[Y k | 𝒢 (k - n)]) ω) q μ).toReal from
      funext fun n ↦ mixingCoeff_def _ _ _ _ n]
end ContinuousDiscreteEquivalence

section InnerProdLemma
private noncomputable def innerBilinCLM (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] : E →L[ℝ] E →L[ℝ] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ LinearMap.mkContinuous
        { toFun := fun y ↦ inner 𝕜 x y
          map_add' := inner_add_right x
          map_smul' := fun r y ↦ by
            simp only [RingHom.id_apply]; rw [← algebraMap_smul 𝕜 r y, inner_smul_real_right] }
        ‖x‖ (norm_inner_le_norm x)
      map_add' := fun x₁ x₂ ↦ by ext y; exact inner_add_left x₁ x₂ y
      map_smul' := fun r x ↦ by
        ext y; change inner 𝕜 (r • x) y = r • inner 𝕜 x y
        rw [← algebraMap_smul 𝕜 r x, inner_smul_real_left] }
    1 fun x ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) (norm_inner_le_norm x)

private lemma integral_norm_mul_le_eLpNorm {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {p q : ℝ≥0} (hpq : p.HolderConjugate q)
    {U V : Ω → E} (hU : MemLp U p μ) (hV : MemLp V q μ) :
    ∫ ω, ‖U ω‖ * ‖V ω‖ ∂μ ≤ (eLpNorm U p μ).toReal * (eLpNorm V q μ).toReal := by
  have heq : ∀ {r : ℝ≥0} (_ : r ≠ 0) {W : Ω → E} (_ : MemLp W r μ),
      (∫ ω, ‖W ω‖ ^ (r : ℝ) ∂μ) ^ (1 / (r : ℝ)) = (eLpNorm W r μ).toReal := fun {r} hr {W} hW ↦ by
    rw [one_div, hW.eLpNorm_eq_integral_rpow_norm (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _), ENNReal.coe_toReal]
  rw [← heq hpq.ne_zero hU, ← heq hpq.symm.ne_zero hV]
  exact integral_mul_le_Lp_mul_Lq_of_nonneg hpq.coe (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hU.norm)
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hV.norm)

/-- Inner-product correlation decay (Lemma 3): if $\mathbf{y}_t \in \mathcal{Y}$ is a
zero-mean continuous-time $L$-mixing process and $\mathbf{z} \in L^q(\mu; \mathcal{Y})$ is
$\mathcal{F}_s$-measurable with $0 \le s \le t$ and $1/p + 1/q = 1$, then
$\|\mathbb{E}[\langle \mathbf{y}_t, \mathbf{z} \rangle]\| \le
2 \gamma_p(t - s, \mathbf{y}) \|\mathbf{z}\|_{L_q}$. -/
theorem lemma_innerProd {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℝ → MeasurableSpace Ω} {Y : ℝ → Ω → E}
    (hY : IsContinuousLMixing μ ℱ 𝒢 Y) (hzero : ∀ u : ℝ, 0 ≤ u → ∫ ω, Y u ω ∂μ = 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {Z : Ω → E} (hz_meas : StronglyMeasurable[ℱ s] Z)
    {p q : ℝ≥0} (hpq : p.HolderConjugate q) (hz_mem : MemLp Z q μ) :
    ‖∫ ω, inner 𝕜 (Y t ω) (Z ω) ∂μ‖ ≤
      2 * contMixingCoeff μ 𝒢 Y p (t - s) * (eLpNorm Z q μ).toReal := by
  borelize E
  have hYt_mem : MemLp (Y t) p μ := hY.memLp hpq.lt.le (hs.trans hst)
  let Yplus : Ω → E := μ[Y t | 𝒢 s]
  have hYp_mem : MemLp Yplus p μ := hYt_mem.condExp (by exact_mod_cast hpq.lt.le)
  have hZ_int : Integrable Z μ :=
    memLp_one_iff_integrable.mp (hz_mem.mono_exponent (by exact_mod_cast hpq.symm.lt.le))
  have hYpZ_orth : ∫ ω, inner 𝕜 (Yplus ω) (Z ω) ∂μ = 0 := by
    have hYpZ_indep : IndepFun Yplus Z μ := indep_of_indep_of_le (hY.pastFuture.indep hs).symm
      (@StronglyMeasurable.measurable Ω E _ (𝒢 s) _ _ _ _ stronglyMeasurable_condExp).comap_le
      (@StronglyMeasurable.measurable Ω E _ (ℱ s) _ _ _ _ hz_meas).comap_le
    change ∫ ω, innerBilinCLM 𝕜 E (Yplus ω) (Z ω) ∂μ = 0
    rw [hYpZ_indep.integral_bilin integrable_condExp hZ_int (innerBilinCLM 𝕜 E),
      integral_condExp (hY.pastFuture.future_le hs), hzero t (hs.trans hst)]
    simp [innerBilinCLM]
  have : ENNReal.HolderConjugate (p : ℝ≥0∞) (q : ℝ≥0∞) := hpq.coe_ennreal
  have hdiff_mem : MemLp (fun ω ↦ Y t ω - Yplus ω) p μ := hYt_mem.sub hYp_mem
  have hint_in : ∀ {U : Ω → E}, MemLp U p μ →
      Integrable (fun ω ↦ ‖U ω‖ * ‖Z ω‖) μ ∧ Integrable (fun ω ↦ inner 𝕜 (U ω) (Z ω)) μ :=
    fun {U} hU ↦ ⟨hU.norm.integrable_mul hz_mem.norm, (hU.norm.integrable_mul hz_mem.norm).mono'
      (continuous_inner.comp_aestronglyMeasurable₂ hU.aestronglyMeasurable
        hz_mem.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ norm_inner_le_norm _ _)⟩
  rw [show ∫ ω, inner 𝕜 (Y t ω) (Z ω) ∂μ = ∫ ω, inner 𝕜 (Y t ω - Yplus ω) (Z ω) ∂μ by
    rw [show (fun ω ↦ inner 𝕜 (Y t ω) (Z ω)) =
        fun ω ↦ inner 𝕜 (Yplus ω) (Z ω) + inner 𝕜 (Y t ω - Yplus ω) (Z ω) from
      funext fun ω ↦ by rw [← inner_add_left, add_sub_cancel],
      integral_add (hint_in hYp_mem).2 (hint_in hdiff_mem).2, hYpZ_orth, zero_add]]
  have hbound1 : ‖∫ ω, inner 𝕜 (Y t ω - Yplus ω) (Z ω) ∂μ‖ ≤
      (eLpNorm (fun ω ↦ Y t ω - Yplus ω) p μ).toReal * (eLpNorm Z q μ).toReal :=
    (norm_integral_le_integral_norm _).trans ((integral_mono (hint_in hdiff_mem).2.norm
      (hint_in hdiff_mem).1 fun ω ↦ norm_inner_le_norm _ _).trans
      (integral_norm_mul_le_eLpNorm hpq hdiff_mem hz_mem))
  have hγ : (eLpNorm (fun ω ↦ Y t ω - Yplus ω) p μ).toReal ≤ contMixingCoeff μ 𝒢 Y p (t - s) := by
    simpa only [Yplus, sub_sub_cancel] using
      hY.eLpNorm_sub_condExp_le_contMixingCoeff hpq.lt.le (sub_nonneg.mpr hst) (sub_le_self t hs)
  have hnn : 0 ≤ contMixingCoeff μ 𝒢 Y p (t - s) * (eLpNorm Z q μ).toReal :=
    mul_nonneg (contMixingCoeff_nonneg μ 𝒢 Y p (t - s)) ENNReal.toReal_nonneg
  exact hbound1.trans ((mul_le_mul_of_nonneg_right hγ ENNReal.toReal_nonneg).trans (by linarith))
end InnerProdLemma

section SupportInnerProdLemma
private lemma lipschitzOnWith_rpow_Ici {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    LipschitzOnWith ⟨α * ε ^ (α - 1), mul_nonneg hα0.le (Real.rpow_nonneg hε.le _)⟩
      (fun x : ℝ ↦ x ^ α) (Set.Ici ε) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ α)
    (fun z ↦ α * z ^ (α - 1)) hlt (Real.continuous_rpow_const hα0.le).continuousOn
    fun z hz ↦ Real.hasDerivAt_rpow_const (Or.inl (hε.trans_le (hx.trans hz.1.le)).ne')
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (x ^ α) (y ^ α), abs_sub_comm x y,
    show y ^ α - x ^ α = (α * c ^ (α - 1)) * (y - x) by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'],
    abs_mul, abs_of_nonneg (sub_pos.mpr hlt).le,
    abs_of_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (hε.trans_le (hx.trans hc.1.le)).le _))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hε (hx.trans hc.1.le) (sub_nonpos.mpr hα1)) hα0.le)
    (sub_pos.mpr hlt).le
/-- Gerencsér's nonlinear integral comparison lemma (Lemma 4): if $g, k$ are
nonnegative measurable functions on $[0, T]$ with $g$ bounded, $k \in L^1([0, T])$, and
$g(t) \le \int_0^t g(s)^{1 - 1/m} k(s) \, ds$ for all $t \in [0, T]$ and $m \ge 1$, then
$g(t) \le (\frac{1}{m} \int_0^t k(s) \, ds)^m$ for all $t \in [0, T]$. -/
theorem lemma_support_innerProd {g k : ℝ → ℝ} {T m : ℝ} (_hT : 0 ≤ T) (hm : 1 ≤ m)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hg_bdd : ∃ B : ℝ, ∀ t ∈ Set.Icc 0 T, g t ≤ B)
    (hk_int : IntegrableOn k (Set.Icc 0 T) volume) (hk_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ k t)
    (hle : ∀ t ∈ Set.Icc 0 T, g t ≤ ∫ s in (0 : ℝ)..t, g s ^ (1 - 1 / m) * k s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ ((1 / m) * ∫ s in (0 : ℝ)..t, k s) ^ m := by
  rcases hm.eq_or_lt with rfl | hm_gt
  · exact fun t ht ↦ by
      simpa [intervalIntegral.integral_nonneg ht.1 fun s hs ↦ hk_nn s ⟨hs.1, hs.2.trans ht.2⟩]
        using hle t ht
  obtain ⟨B, hB⟩ := hg_bdd
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have h1m_pos : 0 < 1 / m := one_div_pos.mpr hm_pos
  have hexp_pos : 0 < 1 - 1 / m := sub_pos.mpr ((div_lt_one hm_pos).mpr hm_gt)
  let φ : ℝ → ℝ := fun s ↦ g s ^ (1 - 1 / m) * k s
  have hφ_int : IntegrableOn φ (Set.Icc 0 T) volume :=
    (hk_int.norm.const_mul ((max B 0) ^ (1 - 1 / m))).mono'
      ((hg_meas.aemeasurable.pow_const _).aestronglyMeasurable.mul hk_int.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hg_nn s hs) _) (hk_nn s hs)),
            Real.norm_of_nonneg (hk_nn s hs)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hg_nn s hs) ((hB s hs).trans (le_max_left B 0)) hexp_pos.le)
            (hk_nn s hs))
  intro t ht
  have int_t : ∀ {f : ℝ → ℝ},
      IntegrableOn f (Set.Icc 0 T) volume → IntervalIntegrable f volume 0 t :=
    fun hf ↦ (hf.mono_set (Set.uIcc_of_le ht.1 ▸ Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hstep : ∀ ε : ℝ, 0 < ε →
      g t ^ (1 / m) ≤ ε ^ (1 / m) + (1 / m) * ∫ s in (0 : ℝ)..t, k s := fun ε hε ↦ by
    let G : ℝ → ℝ := fun s ↦ ε + ∫ u in (0 : ℝ)..s, φ u
    let H : ℝ → ℝ := fun s ↦ G s ^ (1 / m)
    have hG_ge : ∀ s ∈ Set.Icc 0 t, ε ≤ G s := fun s hs ↦ le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hs.1 fun u hu ↦ mul_nonneg
        (Real.rpow_nonneg (hg_nn u ⟨hu.1, hu.2.trans (hs.2.trans ht.2)⟩) _)
        (hk_nn u ⟨hu.1, hu.2.trans (hs.2.trans ht.2)⟩))
    have hH_ac : AbsolutelyContinuousOnInterval H 0 t :=
      (lipschitzOnWith_rpow_Ici h1m_pos ((div_le_one hm_pos).mpr hm) hε)
        |>.comp_absolutelyContinuousOnInterval (fun s hs ↦ (Set.uIcc_of_le ht.1 ▸ hG_ge s) hs)
        ((LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by
          simp [Real.dist_eq]).comp_absolutelyContinuousOnInterval
          ((int_t hφ_int).absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc))
    have hH_deriv : ∀ᵐ s, s ∈ Set.uIcc 0 t →
        HasDerivAt H ((1 / m) * G s ^ (1 / m - 1) * φ s) s := by
      filter_upwards [(int_t hφ_int).ae_hasDerivAt_integral] with s hs hs_mem
      have hG_pos : 0 < G s := hε.trans_le (hG_ge s (by rwa [← Set.uIcc_of_le ht.1]))
      exact ((Real.hasDerivAt_rpow_const (p := 1 / m) (Or.inl hG_pos.ne')).comp s
        ((hs hs_mem 0 Set.left_mem_uIcc).const_add ε)).congr_deriv (by ring)
    have hderiv_le : (fun s ↦ deriv H s) ≤ᵐ[volume.restrict (Set.Icc 0 t)]
        fun s ↦ (1 / m) * k s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hH_deriv] with s
        hs_mem hs_hd
      rw [(hs_hd (by rwa [Set.uIcc_of_le ht.1])).deriv]
      have hs_T : s ∈ Set.Icc 0 T := ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
      have hG_pos : 0 < G s := hε.trans_le (hG_ge s hs_mem)
      have hpow_le : G s ^ (1 / m - 1) * g s ^ (1 - 1 / m) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg_nn s hs_T)
          ((hle s hs_T).trans (le_add_of_nonneg_left hε.le)) hexp_pos.le)
          (Real.rpow_nonneg hG_pos.le _)).trans_eq (by
            rw [show (1 / m - 1 : ℝ) = -(1 - 1 / m) by ring, Real.rpow_neg hG_pos.le,
              inv_mul_cancel₀ (Real.rpow_pos_of_pos hG_pos _).ne'])
      rw [show (1 / m) * G s ^ (1 / m - 1) * φ s =
          (G s ^ (1 / m - 1) * g s ^ (1 - 1 / m)) * ((1 / m) * k s) by dsimp only [φ]; ring]
      exact mul_le_of_le_one_left (mul_nonneg h1m_pos.le (hk_nn s hs_T)) hpow_le
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
      hH_ac.intervalIntegrable_deriv ((int_t hk_int).const_mul (1 / m)) hderiv_le
    rw [hH_ac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hmono
    have hH0 : H 0 = ε ^ (1 / m) := by simp [H, G]
    have hg_pow : g t ^ (1 / m) ≤ H t :=
      Real.rpow_le_rpow (hg_nn t ht) ((hle t ht).trans (le_add_of_nonneg_left hε.le)) h1m_pos.le
    linarith
  have hpow_lim : g t ^ (1 / m) ≤ (1 / m) * ∫ s in (0 : ℝ)..t, k s := by
    simpa only [zero_add] using ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds
      ((Real.continuous_rpow_const h1m_pos.le).tendsto' 0 0 (Real.zero_rpow h1m_pos.ne'))).add
      tendsto_const_nhds) (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε ↦ hstep ε hε)
  calc g t = (g t ^ (1 / m)) ^ m := by
        rw [← Real.rpow_mul (hg_nn t ht), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    _ ≤ ((1 / m) * ∫ s in (0 : ℝ)..t, k s) ^ m :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hg_nn t ht) _) hpow_lim hm_pos.le
end SupportInnerProdLemma
end Papers.arxiv_2504_00217
