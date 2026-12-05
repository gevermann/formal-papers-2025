module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Yuetian Luo, and
   Rina Foygel Barber, "Are all models wrong? Fundamental limits in distribution-free empirical
   model falsification", arXiv:2502.06765 (2025-06-05), https://arxiv.org/abs/2502.06765.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2502_06765.LinearDefs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Rejection Sampling and Density-Ratio Extension for Linear Models

Formalization of Appendix C.2 (`app:linear-model-general-class`) of
`supp.tex`:

- **Rejection sampling (`lem:rejection_sampling`, `supp.tex:472-502`)**: given `Q ≪ P` with
  `dQ/dP ≤ ε⁻¹` `P`-a.e., defines the Bernoulli rejection kernel `rejectionKernel`, the joint
  rejection-sampling measure `rejectionMeasure`, and the U-statistic estimator `rejectionEstimator`,
  proves the exact product decomposition `rejectionMeasure_eq_add_prod`, the exact expectation
  identity `integral_rejectionEstimator_eq`, and the two-sided error bounds
  `rejection_sampling_bounds`.
- **Density-ratio extension (`prop:lambda_extension`, `supp.tex:463-468, 498-563`)**: proves
  `lambdaLin n d Q ≤ lambdaLin (Nat.ceil (2 * n / ε)) d P + Real.exp (-n / 4)` for all `n ≥ 1`
  by first handling strictly positive bounded densities via rejection sampling, kernel reweighting,
  data-processing for total variation, and a multiplicative Chernoff bound, and then passing to
  general `Q ≪ P` via mixtures `(1 - c) • Q + c • P` as `c → 0⁺`.

## Main declarations

- `Papers.arxiv_2502_06765.le_one_of_rnDeriv_le`
- `Papers.arxiv_2502_06765.rejectionKernel`,
  `Papers.arxiv_2502_06765.isMarkovKernel_rejectionKernel`
- `Papers.arxiv_2502_06765.rejectionWeight`, `Papers.arxiv_2502_06765.rejectionMeasure`
- `Papers.arxiv_2502_06765.rejectionMeasure_eq_add_prod`
- `Papers.arxiv_2502_06765.rejectionEstimator`,
  `Papers.arxiv_2502_06765.rejectionEstimator_mem_Icc`
- `Papers.arxiv_2502_06765.integral_rejectionEstimator_eq`
- `Papers.arxiv_2502_06765.rejection_sampling_bounds`
- `Papers.arxiv_2502_06765.lambdaLin_le_of_rnDeriv_le`

## Source correspondence

Formalizes `supp.tex`, Appendix C.2 (lines 461–563).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2502_06765

/-! ### 1. Rejection-Sampling Kernel, Measure, and Estimator (`lem:rejection_sampling`) -/

section RejectionSampling

variable {Z : Type*} [MeasurableSpace Z]

private lemma isFiniteMeasure_smul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMeasure (c • μ) :=
  ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)]⟩

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma setLIntegral_rnDeriv_prob (P Q : ProbabilityMeasure Z)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z)) (s : Set Z) :
    ∫⁻ z in s, (Q : Measure Z).rnDeriv (P : Measure Z) z ∂(P : Measure Z) = (Q : Measure Z) s :=
  Measure.setLIntegral_rnDeriv hQP s

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 x).1]
      exact (hg01 x).2)

/-- If `Q ≪ P` are probability measures with `dQ/dP ≤ ε⁻¹` `P`-almost everywhere and `0 < ε`,
then necessarily `ε ≤ 1`. -/
theorem le_one_of_rnDeriv_le (P Q : ProbabilityMeasure Z)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z)) {ε : ℝ} (hε : 0 < ε)
    (hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹) :
    ε ≤ 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ε⁻¹ := calc
    (1 : ℝ≥0∞) = (Q : Measure Z) Set.univ := by simp
    _ = ∫⁻ z, (Q : Measure Z).rnDeriv (P : Measure Z) z ∂(P : Measure Z) := by
          rw [← Measure.setLIntegral_rnDeriv hQP Set.univ, Measure.restrict_univ]
    _ ≤ ∫⁻ _, ENNReal.ofReal ε⁻¹ ∂(P : Measure Z) := lintegral_mono_ae hrn
    _ = ENNReal.ofReal ε⁻¹ := by simp
  have hinv : 1 ≤ ε⁻¹ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)] using htr
  have hmul := mul_le_mul_of_nonneg_left hinv hε.le
  rwa [mul_one, mul_inv_cancel₀ hε.ne'] at hmul

/-- Single-point Bernoulli rejection kernel mapping `z : Z` to
`(1 - w z) • δ_{(z, false)} + w z • δ_{(z, true)}`. -/
def rejectionKernel (w : Z → ℝ) (hw : Measurable w) :
    ProbabilityTheory.Kernel Z (Z × Bool) where
  toFun z :=
    ENNReal.ofReal (1 - w z) • Measure.dirac (z, false) +
      ENNReal.ofReal (w z) • Measure.dirac (z, true)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun z : Z ↦
        (ENNReal.ofReal (1 - w z) • Measure.dirac (z, false) +
          ENNReal.ofReal (w z) • Measure.dirac (z, true)) s) =
        fun z ↦
          ENNReal.ofReal (1 - w z) * ((fun z ↦ (z, false)) ⁻¹' s).indicator 1 z +
            ENNReal.ofReal (w z) * ((fun z ↦ (z, true)) ⁻¹' s).indicator 1 z := by
      ext z
      by_cases hF : (z, false) ∈ s <;> by_cases hT : (z, true) ∈ s <;>
        simp [Measure.dirac_apply' _ hs, hF, hT]
    rw [hfun]
    have hmF : MeasurableSet ((fun z : Z ↦ (z, false)) ⁻¹' s) :=
      (measurable_id.prodMk measurable_const) hs
    have hmT : MeasurableSet ((fun z : Z ↦ (z, true)) ⁻¹' s) :=
      (measurable_id.prodMk measurable_const) hs
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub hw)).mul
      (measurable_const.indicator hmF)).add
      ((ENNReal.measurable_ofReal.comp hw).mul (measurable_const.indicator hmT))

/-- Definitional evaluation of `rejectionKernel`. -/
theorem rejectionKernel_apply (w : Z → ℝ) (hw : Measurable w) (z : Z) :
    rejectionKernel w hw z =
      ENNReal.ofReal (1 - w z) • Measure.dirac (z, false) +
        ENNReal.ofReal (w z) • Measure.dirac (z, true) := by rfl

/-- When `w` takes values in `[0, 1]`, `rejectionKernel w hw` is a Markov kernel. -/
theorem isMarkovKernel_rejectionKernel {w : Z → ℝ} (hw : Measurable w)
    (hw01 : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (rejectionKernel w hw) := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  rw [rejectionKernel_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (hw01 z).2) (hw01 z).1, sub_add_cancel, ENNReal.ofReal_one]

/-- Truncated acceptance probability `min (ε * (dQ/dP)(z), 1)` for rejection sampling. -/
def rejectionWeight (P Q : ProbabilityMeasure Z) (ε : ℝ) (z : Z) : ℝ :=
  min (ε * ((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) 1

/-- Definitional unfolding of `rejectionWeight`. -/
theorem rejectionWeight_def (P Q : ProbabilityMeasure Z) (ε : ℝ) (z : Z) :
    rejectionWeight P Q ε z =
      min (ε * ((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) 1 := by rfl

/-- `rejectionWeight P Q ε` is measurable. -/
theorem measurable_rejectionWeight (P Q : ProbabilityMeasure Z) (ε : ℝ) :
    Measurable (rejectionWeight P Q ε) :=
  (measurable_const.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal).min measurable_const

/-- For `0 ≤ ε`, `rejectionWeight P Q ε` takes values in `[0, 1]`. -/
theorem rejectionWeight_mem_Icc (P Q : ProbabilityMeasure Z) {ε : ℝ} (hε : 0 ≤ ε) (z : Z) :
    rejectionWeight P Q ε z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (mul_nonneg hε ENNReal.toReal_nonneg) zero_le_one, min_le_right _ _⟩

/-- Joint rejection-sampling distribution on `Z × Bool`: draw `Z ~ P`, then draw
`B | Z ~ Bernoulli(min(ε * dQ/dP(Z), 1))`. -/
def rejectionMeasure (P Q : ProbabilityMeasure Z) (ε : ℝ) : Measure (Z × Bool) :=
  rejectionKernel (rejectionWeight P Q ε) (measurable_rejectionWeight P Q ε) ∘ₘ (P : Measure Z)

/-- Definitional unfolding of `rejectionMeasure`. -/
theorem rejectionMeasure_def (P Q : ProbabilityMeasure Z) (ε : ℝ) :
    rejectionMeasure P Q ε =
      rejectionKernel (rejectionWeight P Q ε) (measurable_rejectionWeight P Q ε) ∘ₘ
        (P : Measure Z) := by rfl

/-- For `0 ≤ ε`, `rejectionMeasure P Q ε` is a probability measure. -/
theorem isProbabilityMeasure_rejectionMeasure (P Q : ProbabilityMeasure Z) {ε : ℝ} (hε : 0 ≤ ε) :
    IsProbabilityMeasure (rejectionMeasure P Q ε) := by
  have : IsMarkovKernel
      (rejectionKernel (rejectionWeight P Q ε) (measurable_rejectionWeight P Q ε)) :=
    isMarkovKernel_rejectionKernel _ (rejectionWeight_mem_Icc P Q hε)
  rw [rejectionMeasure_def]
  infer_instance

private lemma smul_le_of_rnDeriv_le (P Q : ProbabilityMeasure Z)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z)) {ε : ℝ} (hε : 0 < ε)
    (hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹) :
    ENNReal.ofReal ε • (Q : Measure Z) ≤ (P : Measure Z) := by
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ← Measure.setLIntegral_rnDeriv hQP s,
    ← lintegral_const_mul _ (Measure.measurable_rnDeriv _ _)]
  calc
    ∫⁻ z in s, ENNReal.ofReal ε * (Q : Measure Z).rnDeriv (P : Measure Z) z ∂(P : Measure Z)
        ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂(P : Measure Z) := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hrn.mono fun z hz ↦ ?_))
          calc
            ENNReal.ofReal ε * (Q : Measure Z).rnDeriv (P : Measure Z) z
                ≤ ENNReal.ofReal ε * ENNReal.ofReal ε⁻¹ := by gcongr
            _ = ENNReal.ofReal (ε * ε⁻¹) := (ENNReal.ofReal_mul hε.le).symm
            _ = 1 := by rw [mul_inv_cancel₀ hε.ne', ENNReal.ofReal_one]
    _ = (P : Measure Z) s := by simp

private lemma prod_dirac_apply {μ : Measure Z} [IsFiniteMeasure μ] (b : Bool)
    {s : Set (Z × Bool)} (hs : MeasurableSet s) :
    (μ.prod (Measure.dirac b)) s = μ ((fun z : Z ↦ (z, b)) ⁻¹' s) := by
  rw [Measure.prod_apply_symm hs, lintegral_dirac' _ (measurable_measure_prodMk_right hs)]

/-- Exact decomposition of `rejectionMeasure P Q ε` into rejected (`false`) and accepted (`true`)
components: `((P - ε • Q) × δ_false) + ((ε • Q) × δ_true)`. -/
theorem rejectionMeasure_eq_add_prod (P Q : ProbabilityMeasure Z)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z)) {ε : ℝ} (hε : 0 < ε)
    (hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹) :
    rejectionMeasure P Q ε =
      ((P : Measure Z) - ENNReal.ofReal ε • (Q : Measure Z)).prod (Measure.dirac false) +
        (ENNReal.ofReal ε • (Q : Measure Z)).prod (Measure.dirac true) := by
  have hle : ENNReal.ofReal ε • (Q : Measure Z) ≤ (P : Measure Z) :=
    smul_le_of_rnDeriv_le P Q hQP hε hrn
  have : IsFiniteMeasure (ENNReal.ofReal ε • (Q : Measure Z)) :=
    isFiniteMeasure_smul (Q : Measure Z) ENNReal.ofReal_ne_top
  have : IsFiniteMeasure ((P : Measure Z) - ENNReal.ofReal ε • (Q : Measure Z)) :=
    isFiniteMeasure_of_le (P : Measure Z) Measure.sub_le
  have hm_sub : Measurable fun z : Z ↦ ENNReal.ofReal (1 - rejectionWeight P Q ε z) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (measurable_rejectionWeight P Q ε))
  have hw_ae : ∀ᵐ z ∂(P : Measure Z),
      ENNReal.ofReal (rejectionWeight P Q ε z) =
        ENNReal.ofReal ε * (Q : Measure Z).rnDeriv (P : Measure Z) z := by
    filter_upwards [hrn] with z hz
    have hne : (Q : Measure Z).rnDeriv (P : Measure Z) z ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
    have htr : ((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal ≤ ε⁻¹ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
      rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)] at h
    have hmul_le : ε * ((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal ≤ 1 := by
      calc
        ε * ((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal ≤ ε * ε⁻¹ :=
          mul_le_mul_of_nonneg_left htr hε.le
        _ = 1 := mul_inv_cancel₀ hε.ne'
    rw [rejectionWeight_def, min_eq_left hmul_le, ENNReal.ofReal_mul hε.le,
      ENNReal.ofReal_toReal hne]
  have hlin_true : ∀ A : Set Z, MeasurableSet A →
      ∫⁻ z in A, ENNReal.ofReal (rejectionWeight P Q ε z) ∂(P : Measure Z) =
        (ENNReal.ofReal ε • (Q : Measure Z)) A := fun A hA ↦ by
    rw [setLIntegral_congr_fun_ae hA (hw_ae.mono fun z hz _ ↦ hz),
      lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      Measure.setLIntegral_rnDeriv hQP A, smul_apply, smul_eq_mul]
  have hlin_false : ∀ A : Set Z, MeasurableSet A →
      ∫⁻ z in A, ENNReal.ofReal (1 - rejectionWeight P Q ε z) ∂(P : Measure Z) =
        ((P : Measure Z) - ENNReal.ofReal ε • (Q : Measure Z)) A := fun A hA ↦ by
    have hadd :
        (∫⁻ z in A, ENNReal.ofReal (1 - rejectionWeight P Q ε z) ∂(P : Measure Z)) +
          (∫⁻ z in A, ENNReal.ofReal (rejectionWeight P Q ε z) ∂(P : Measure Z)) =
        (P : Measure Z) A := by
      rw [← lintegral_add_left hm_sub]
      have h1 : ∀ z, ENNReal.ofReal (1 - rejectionWeight P Q ε z) +
          ENNReal.ofReal (rejectionWeight P Q ε z) = 1 := fun z ↦ by
        have hw := rejectionWeight_mem_Icc P Q hε.le z
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1, sub_add_cancel, ENNReal.ofReal_one]
      simp_rw [h1]
      simp
    rw [hlin_true A hA] at hadd
    rw [Measure.sub_apply hA hle]
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top _ A) hadd
  refine Measure.ext fun s hs ↦ ?_
  let κ := rejectionKernel (rejectionWeight P Q ε) (measurable_rejectionWeight P Q ε)
  have hmF : MeasurableSet ((fun z : Z ↦ (z, false)) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  have hmT : MeasurableSet ((fun z : Z ↦ (z, true)) ⁻¹' s) :=
    (measurable_id.prodMk measurable_const) hs
  rw [rejectionMeasure_def, Measure.bind_apply hs κ.aemeasurable, add_apply,
    prod_dirac_apply false hs, prod_dirac_apply true hs]
  have hfun : (fun z : Z ↦ κ z s) =
      fun z ↦
        ((fun z ↦ (z, false)) ⁻¹' s).indicator
          (fun z ↦ ENNReal.ofReal (1 - rejectionWeight P Q ε z)) z +
        ((fun z ↦ (z, true)) ⁻¹' s).indicator
          (fun z ↦ ENNReal.ofReal (rejectionWeight P Q ε z)) z := by
    ext z
    by_cases hF : (z, false) ∈ s <;> by_cases hT : (z, true) ∈ s <;>
      simp [κ, rejectionKernel_apply, Measure.dirac_apply' _ hs, hF, hT]
  rw [hfun, lintegral_add_left (hm_sub.indicator hmF),
    lintegral_indicator hmF, lintegral_indicator hmT,
    hlin_false _ hmF, hlin_true _ hmT]

/-- The U-statistic rejection-sampling estimator: averages `f` over all strictly increasing
`n`-tuples of accepted indices, returning `0` when fewer than `n` draws are accepted. -/
def rejectionEstimator {Z : Type*} {N n : ℕ} (f : (Fin n → Z) → ℝ)
    (ω : Fin N → Z × Bool) : ℝ :=
  (∑ s : {s : Finset (Fin N) // s.card = n},
    if ∀ i ∈ s.1, (ω i).2 = true then
      f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1)
    else 0) /
    (max 1 (((Finset.univ.filter fun i : Fin N ↦ (ω i).2 = true).card).choose n) : ℝ)

/-- Definitional unfolding of `rejectionEstimator`. -/
theorem rejectionEstimator_def {Z : Type*} {N n : ℕ} (f : (Fin n → Z) → ℝ)
    (ω : Fin N → Z × Bool) :
    rejectionEstimator f ω =
      (∑ s : {s : Finset (Fin N) // s.card = n},
        if ∀ i ∈ s.1, (ω i).2 = true then
          f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1)
        else 0) /
        (max 1 (((Finset.univ.filter fun i : Fin N ↦ (ω i).2 = true).card).choose n) : ℝ) := by
  rfl

/-- `rejectionEstimator f` is measurable whenever `f` is measurable. -/
theorem measurable_rejectionEstimator {N n : ℕ} {f : (Fin n → Z) → ℝ} (hf : Measurable f) :
    Measurable (rejectionEstimator (N := N) f) := by
  have hnum : Measurable fun ω : Fin N → Z × Bool ↦
      ∑ s : {s : Finset (Fin N) // s.card = n},
        if ∀ i ∈ s.1, (ω i).2 = true then
          f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1)
        else 0 := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hset : MeasurableSet {ω : Fin N → Z × Bool | ∀ i ∈ s.1, (ω i).2 = true} := by
      have heq : {ω : Fin N → Z × Bool | ∀ i ∈ s.1, (ω i).2 = true} =
          ⋂ i ∈ s.1, (fun ω : Fin N → Z × Bool ↦ (ω i).2) ⁻¹' {true} := by
        ext ω; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton true)
    have hcomp : Measurable fun ω : Fin N → Z × Bool ↦
        f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1) :=
      hf.comp (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply _))
    exact Measurable.ite hset hcomp measurable_const
  have hden : Measurable fun ω : Fin N → Z × Bool ↦
      (max 1 (((Finset.univ.filter fun i : Fin N ↦ (ω i).2 = true).card).choose n) : ℝ) := by
    have hbool : Measurable fun ω : Fin N → Z × Bool ↦ (fun i : Fin N ↦ (ω i).2) :=
      Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    exact (Measurable.of_discrete (f := fun b : Fin N → Bool ↦
      (max 1 (((Finset.univ.filter fun i : Fin N ↦ b i = true).card).choose n) : ℝ))).comp hbool
  exact hnum.div hden

private lemma card_subset_powersetCard_eq {N n : ℕ} (A : Finset (Fin N)) :
    (Finset.univ.filter fun s : {s : Finset (Fin N) // s.card = n} ↦ s.1 ⊆ A).card =
      A.card.choose n := by
  rw [← Finset.card_powersetCard n A]
  refine Finset.card_bij (fun s _ ↦ s.1) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_powersetCard.mpr ⟨hs, s.2⟩
  · intro s₁ _ s₂ _ h
    exact Subtype.ext h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    exact ⟨⟨t, ht.2⟩, by simp [ht.1], rfl⟩

/-- If `f` takes values in `[0, 1]`, then `rejectionEstimator f ω ∈ [0, 1]` for every `ω`. -/
theorem rejectionEstimator_mem_Icc {Z : Type*} {N n : ℕ} {f : (Fin n → Z) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (ω : Fin N → Z × Bool) :
    rejectionEstimator f ω ∈ Set.Icc (0 : ℝ) 1 := by
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (ω i).2 = true
  have hden_pos : (0 : ℝ) < (max 1 (A.card.choose n) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (max 1 (A.card.choose n) : ℝ) := le_max_left _ _
    linarith
  have hnum_nonneg : 0 ≤ ∑ s : {s : Finset (Fin N) // s.card = n},
      if ∀ i ∈ s.1, (ω i).2 = true then
        f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1)
      else 0 := by
    refine Finset.sum_nonneg fun s _ ↦ ?_
    split_ifs
    · exact (hf01 _).1
    · exact le_rfl
  have hnum_le : (∑ s : {s : Finset (Fin N) // s.card = n},
      if ∀ i ∈ s.1, (ω i).2 = true then
        f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1)
      else 0) ≤ (max 1 (A.card.choose n) : ℝ) := by
    calc
      (∑ s : {s : Finset (Fin N) // s.card = n},
          if ∀ i ∈ s.1, (ω i).2 = true then
            f (fun k : Fin n ↦ (ω (s.1.orderEmbOfFin s.2 k)).1)
          else 0)
          ≤ ∑ s : {s : Finset (Fin N) // s.card = n},
              if s.1 ⊆ A then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have hiff : (∀ i ∈ s.1, (ω i).2 = true) ↔ s.1 ⊆ A := by
              simp [A, Finset.subset_iff]
            split_ifs with h1 h2 h2
            · exact (hf01 _).2
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · exact le_rfl
      _ = ((Finset.univ.filter fun s : {s : Finset (Fin N) // s.card = n} ↦ s.1 ⊆ A).card : ℝ) := by
            simp [Finset.sum_boole]
      _ = (A.card.choose n : ℝ) := by rw [card_subset_powersetCard_eq A]
      _ ≤ (max 1 (A.card.choose n) : ℝ) := le_max_right _ _
  rw [rejectionEstimator_def]
  exact ⟨div_nonneg hnum_nonneg hden_pos.le, (div_le_one hden_pos).mpr hnum_le⟩

private lemma pi_add_prod_dirac {N : ℕ} (μ₀ μ₁ : Measure Z)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] :
    (Measure.pi fun _ : Fin N ↦
        μ₀.prod (Measure.dirac false) + μ₁.prod (Measure.dirac true)) =
      ∑ b : Fin N → Bool,
        (Measure.pi fun i : Fin N ↦ if b i then μ₁ else μ₀).map
          (fun z : Fin N → Z ↦ fun i : Fin N ↦ (z i, b i)) := by
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [finset_sum_measure_apply]
  have hterm : ∀ b : Fin N → Bool,
      ((Measure.pi fun i : Fin N ↦ if b i then μ₁ else μ₀).map
        (fun z : Fin N → Z ↦ fun i : Fin N ↦ (z i, b i))) (Set.univ.pi S) =
      ∏ i : Fin N,
        (if b i then μ₁.prod (Measure.dirac true) else μ₀.prod (Measure.dirac false)) (S i) := by
    intro b
    have : ∀ i : Fin N, IsFiniteMeasure (if b i then μ₁ else μ₀) := fun i ↦ by
      split_ifs <;> infer_instance
    have hφ : Measurable (fun z : Fin N → Z ↦ fun i : Fin N ↦ (z i, b i)) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk measurable_const
    rw [Measure.map_apply hφ (MeasurableSet.univ_pi hS)]
    have hpre : (fun z : Fin N → Z ↦ fun i : Fin N ↦ (z i, b i)) ⁻¹' (Set.univ.pi S) =
        Set.univ.pi (fun i : Fin N ↦ (fun z : Z ↦ (z, b i)) ⁻¹' (S i)) := by
      ext z; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hbi : b i
    · simp only [Bool.false_eq_true, ↓reduceIte, prod_dirac_apply false (hS i)]
    · simp only [↓reduceIte, prod_dirac_apply true (hS i)]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (i : Fin N) (c : Bool) ↦
    (if c = true then μ₁.prod (Measure.dirac true) else μ₀.prod (Measure.dirac false)) (S i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_apply, add_comm]

private lemma smul_pi_eq {n : ℕ} (μ : Fin n → Measure Z) [∀ i, IsFiniteMeasure (μ i)]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {ν : Measure (Fin n → Z)}
    (h : ∀ T : Fin n → Set Z, (∀ j, MeasurableSet (T j)) →
      ν (Set.univ.pi T) = c * ∏ j : Fin n, μ j (T j)) :
    ν = c • Measure.pi μ := by
  cases n with
  | zero =>
      refine Measure.ext fun s _ ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          simpa only [Subsingleton.elim y x] using hx
        have huniv : Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set Z)) = Set.univ := by
          ext; simp
        have h0 := h (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
        rw [huniv] at h0
        simp [hs, h0]
  | succ m =>
      let μ' : Fin (m + 1) → Measure Z := fun j ↦ if j = 0 then c • μ 0 else μ j
      have : ∀ j, IsFiniteMeasure (μ' j) := fun j ↦ by
        by_cases hj : j = 0
        · subst hj
          simpa only [μ', ↓reduceIte] using isFiniteMeasure_smul (μ 0) hc
        · simpa only [μ', hj, ↓reduceIte] using (inferInstance : IsFiniteMeasure (μ j))
      have hprod : ∀ T : Fin (m + 1) → Set Z,
          ∏ j : Fin (m + 1), μ' j (T j) = c * ∏ j : Fin (m + 1), μ j (T j) := fun T ↦ by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [μ', ↓reduceIte, Fin.succ_ne_zero, smul_apply, smul_eq_mul, mul_assoc]
      have h1 : Measure.pi μ' = ν := Measure.pi_eq fun T hT ↦ by rw [h T hT, hprod T]
      have h2 : Measure.pi μ' = c • Measure.pi μ := Measure.pi_eq fun T _ ↦ by
        rw [smul_apply, smul_eq_mul, Measure.pi_pi, hprod T]
      rw [← h1, h2]

private lemma map_orderEmb_pi_eq {N n : ℕ} (P Q : ProbabilityMeasure Z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z))
    (hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹)
    (b : Fin N → Bool) (s : {s : Finset (Fin N) // s.card = n})
    (hs : s.1 ⊆ Finset.univ.filter fun i : Fin N ↦ b i = true) :
    let μ₀ : Measure Z := (P : Measure Z) - ENNReal.ofReal ε • (Q : Measure Z)
    let μ₁ : Measure Z := ENNReal.ofReal ε • (Q : Measure Z)
    let k : ℕ := (Finset.univ.filter fun i : Fin N ↦ b i = true).card
    (Measure.pi fun i : Fin N ↦ if b i then μ₁ else μ₀).map
        (fun z : Fin N → Z ↦ fun j : Fin n ↦ z (s.1.orderEmbOfFin s.2 j)) =
      ENNReal.ofReal (ε ^ k * (1 - ε) ^ (N - k)) • Measure.pi fun _ : Fin n ↦ (Q : Measure Z) := by
  intro μ₀ μ₁ k
  have hle : μ₁ ≤ (P : Measure Z) := smul_le_of_rnDeriv_le P Q hQP hε hrn
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_smul (Q : Measure Z) ENNReal.ofReal_ne_top
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le (P : Measure Z) Measure.sub_le
  have : ∀ i : Fin N, IsFiniteMeasure (if b i then μ₁ else μ₀) := fun i ↦ by
    split_ifs <;> infer_instance
  have hμ₁_univ : μ₁ Set.univ = ENNReal.ofReal ε := by simp [μ₁]
  have hμ₀_univ : μ₀ Set.univ = ENNReal.ofReal (1 - ε) := by
    rw [Measure.sub_apply MeasurableSet.univ hle, measure_univ, hμ₁_univ,
      ENNReal.ofReal_sub 1 hε.le, ENNReal.ofReal_one]
  refine smul_pi_eq (fun _ : Fin n ↦ (Q : Measure Z)) ENNReal.ofReal_ne_top fun T hT ↦ ?_
  let π : (Fin N → Z) → (Fin n → Z) := fun z j ↦ z (s.1.orderEmbOfFin s.2 j)
  have hπ : Measurable π := Measurable.of_eval fun j ↦ measurable_pi_apply _
  rw [Measure.map_apply hπ (MeasurableSet.univ_pi hT)]
  let e := s.1.orderIsoOfFin s.2
  let S : Fin N → Set Z :=
    fun i ↦ if hi : i ∈ s.1 then T (e.symm ⟨i, hi⟩) else Set.univ
  have hpre : π ⁻¹' (Set.univ.pi T) = Set.univ.pi S := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, π, S]
    refine ⟨fun hz i ↦ ?_, fun hz j ↦ ?_⟩
    · split_ifs with hi
      · have heq : s.1.orderEmbOfFin s.2 (e.symm ⟨i, hi⟩) = i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        simpa only [heq] using hz (e.symm ⟨i, hi⟩)
      · trivial
    · have hj_mem : s.1.orderEmbOfFin s.2 j ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2 j
      have hsymm : e.symm ⟨s.1.orderEmbOfFin s.2 j, hj_mem⟩ = j := e.symm_apply_apply j
      have hzj := hz (s.1.orderEmbOfFin s.2 j)
      simpa only [hj_mem, ↓reduceDIte, hsymm] using hzj
  rw [hpre, Measure.pi_pi]
  let ν : Fin N → Measure Z := fun i ↦ if b i then μ₁ else μ₀
  have hsplit : ∏ i : Fin N, ν i (S i) =
      (∏ i : Fin N, ν i Set.univ) * ∏ j : Fin n, (Q : Measure Z) (T j) := by
    rw [← Finset.prod_mul_prod_compl s.1 (fun i ↦ ν i (S i)),
      ← Finset.prod_mul_prod_compl s.1 (fun i ↦ ν i Set.univ)]
    have hcompl : ∏ i ∈ s.1ᶜ, ν i (S i) = ∏ i ∈ s.1ᶜ, ν i Set.univ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_compl] at hi
      simp [S, hi]
    have hin : ∏ i ∈ s.1, ν i (S i) =
        (∏ i ∈ s.1, ν i Set.univ) * ∏ j : Fin n, (Q : Measure Z) (T j) := by
      have hpt : ∀ i ∈ s.1, ν i (S i) = ν i Set.univ * (Q : Measure Z) (S i) := fun i hi ↦ by
        have hbi : b i = true := (Finset.mem_filter.mp (hs hi)).2
        simp [ν, hbi, μ₁, hμ₁_univ]
      rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun (i : Fin N) (hi : i ∈ s.1) ↦ e.symm ⟨i, hi⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ h
        have hsub : (⟨i₁, hi₁⟩ : s.1) = ⟨i₂, hi₂⟩ := e.symm.injective h
        exact congrArg Subtype.val hsub
      · intro j _
        refine ⟨(e j).1, (e j).2, ?_⟩
        exact e.symm_apply_apply j
      · intro i hi
        simp [S, hi]
    rw [hin, hcompl]
    ring
  rw [hsplit]
  congr 1
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ b i = true
  rw [← Finset.prod_mul_prod_compl A (fun i ↦ ν i Set.univ)]
  have hA : ∏ i ∈ A, ν i Set.univ = ENNReal.ofReal ε ^ k := by
    have hpt : ∀ i ∈ A, ν i Set.univ = ENNReal.ofReal ε := fun i hi ↦ by
      have hbi : b i = true := (Finset.mem_filter.mp hi).2
      simp [ν, hbi, hμ₁_univ]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]
  have hAc : ∏ i ∈ Aᶜ, ν i Set.univ = ENNReal.ofReal (1 - ε) ^ (N - k) := by
    have hpt : ∀ i ∈ Aᶜ, ν i Set.univ = ENNReal.ofReal (1 - ε) := fun i hi ↦ by
      rw [Finset.mem_compl, Finset.mem_filter] at hi
      have hbi : b i = false := by
        cases h : b i
        · rfl
        · exfalso; exact hi ⟨Finset.mem_univ i, h⟩
      simp [ν, hbi, hμ₀_univ]
    rw [Finset.prod_congr rfl hpt, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hA, hAc, ← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_pow (sub_nonneg.mpr hε1),
    ← ENNReal.ofReal_mul (pow_nonneg hε.le _)]

private lemma sum_bool_card_eq_binomial_real (N n : ℕ) (p : unitInterval) :
    (∑ b : Fin N → Bool,
      if n ≤ (Finset.univ.filter fun i : Fin N ↦ b i = true).card then
        (p : ℝ) ^ (Finset.univ.filter fun i : Fin N ↦ b i = true).card *
          (1 - (p : ℝ)) ^ (N - (Finset.univ.filter fun i : Fin N ↦ b i = true).card)
      else 0) =
    (ProbabilityTheory.binomial N p).real {k : ℕ | n ≤ k} := by
  let g : ℕ → ℝ := fun k ↦ if n ≤ k then (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k) else 0
  let e : (Fin N → Bool) ≃ Finset (Fin N) :=
    { toFun := fun b ↦ Finset.univ.filter fun i : Fin N ↦ b i = true
      invFun := fun A i ↦ decide (i ∈ A)
      left_inv := fun b ↦ by ext i; simp
      right_inv := fun A ↦ by ext i; simp }
  have h1 : (∑ b : Fin N → Bool, g (e b).card) = ∑ A : Finset (Fin N), g A.card :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have h2 : (∑ A : Finset (Fin N), g A.card) =
      ∑ k ∈ Finset.Iic N, (N.choose k : ℝ) * g k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin N) ↦ A.card)
      (t := Finset.Iic N) (fun A _ ↦ Finset.mem_Iic.mpr (by simpa using A.card_le_univ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]),
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.univ.filter fun A : Finset (Fin N) ↦ A.card = k) =
        (Finset.univ : Finset (Fin N)).powersetCard k := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h3 : (ProbabilityTheory.binomial N p).real {k : ℕ | n ≤ k} =
      ∑ k ∈ Finset.Iic N, (N.choose k : ℝ) * g k := by
    rw [measureReal_def, ProbabilityTheory.binomial_eq_sum_dirac, finset_sum_measure_apply,
      ENNReal.toReal_sum (fun k _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' k (MeasurableSet.of_discrete)]
    by_cases hnk : n ≤ k
    · simp only [g, hnk, ↓reduceIte, Set.indicator_of_mem (show k ∈ {k : ℕ | n ≤ k} from hnk),
        Pi.one_apply, mul_one]
      rw [ENNReal.toReal_ofReal (ProbabilityTheory.binomial_nonneg (n := N) (p := p))]
      ring
    · simp only [g, hnk, ↓reduceIte, Set.indicator_of_notMem (show k ∉ {k : ℕ | n ≤ k} from hnk),
        mul_zero, ENNReal.toReal_zero]
  change (∑ b : Fin N → Bool, g (e b).card) = _
  rw [h1, h2, h3]

/-- Exact expectation identity for `rejectionEstimator`: the expected rejection-sampling estimator
under `(rejectionMeasure P Q ε)^N` equals `E_{Q^n}[f] * P(Binom(N, ε) ≥ n)`. -/
theorem integral_rejectionEstimator_eq {N n : ℕ} (P Q : ProbabilityMeasure Z)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z)) {ε : ℝ} (hε : 0 < ε)
    (hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹)
    {f : (Fin n → Z) → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ rejectionMeasure P Q ε) =
      (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) *
        (ProbabilityTheory.binomial N
          ⟨ε, hε.le, le_one_of_rnDeriv_le P Q hQP hε hrn⟩).real {k : ℕ | n ≤ k} := by
  have hε1 : ε ≤ 1 := le_one_of_rnDeriv_le P Q hQP hε hrn
  let pε : unitInterval := ⟨ε, hε.le, hε1⟩
  let μ₀ : Measure Z := (P : Measure Z) - ENNReal.ofReal ε • (Q : Measure Z)
  let μ₁ : Measure Z := ENNReal.ofReal ε • (Q : Measure Z)
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_smul (Q : Measure Z) ENNReal.ofReal_ne_top
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_of_le (P : Measure Z) Measure.sub_le
  have hpi : (Measure.pi fun _ : Fin N ↦ rejectionMeasure P Q ε) =
      ∑ b : Fin N → Bool,
        (Measure.pi fun i : Fin N ↦ if b i then μ₁ else μ₀).map
          (fun z : Fin N → Z ↦ fun i : Fin N ↦ (z i, b i)) := by
    simp_rw [rejectionMeasure_eq_add_prod P Q hQP hε hrn]
    exact pi_add_prod_dirac μ₀ μ₁
  rw [hpi, integral_finsetSum_measure fun b _ ↦ by
    have : ∀ i : Fin N, IsFiniteMeasure (if b i then μ₁ else μ₀) := fun i ↦ by
      split_ifs <;> infer_instance
    exact integrable_of_mem_Icc (measurable_rejectionEstimator hf)
      (rejectionEstimator_mem_Icc hf01)]
  have hterm : ∀ b : Fin N → Bool,
      (∫ ω, rejectionEstimator f ω ∂((Measure.pi fun i : Fin N ↦ if b i then μ₁ else μ₀).map
          (fun z : Fin N → Z ↦ fun i : Fin N ↦ (z i, b i)))) =
      (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) *
        (if n ≤ (Finset.univ.filter fun i : Fin N ↦ b i = true).card then
          ε ^ (Finset.univ.filter fun i : Fin N ↦ b i = true).card *
            (1 - ε) ^ (N - (Finset.univ.filter fun i : Fin N ↦ b i = true).card)
        else 0) := by
    intro b
    have : ∀ i : Fin N, IsFiniteMeasure (if b i then μ₁ else μ₀) := fun i ↦ by
      split_ifs <;> infer_instance
    let φ : (Fin N → Z) → (Fin N → Z × Bool) := fun z i ↦ (z i, b i)
    have hφ : Measurable φ :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk measurable_const
    let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ b i = true
    let k : ℕ := A.card
    rw [integral_map hφ.aemeasurable (measurable_rejectionEstimator hf).aestronglyMeasurable]
    have hfun : (fun z : Fin N → Z ↦ rejectionEstimator f (φ z)) =
        fun z ↦ (∑ s : {s : Finset (Fin N) // s.card = n},
          if s.1 ⊆ A then f (fun j : Fin n ↦ z (s.1.orderEmbOfFin s.2 j)) else 0) /
          (max 1 (k.choose n) : ℝ) := by
      ext z
      rw [rejectionEstimator_def]
      have hfilt : (Finset.univ.filter fun i : Fin N ↦ (φ z i).2 = true) = A := rfl
      rw [hfilt]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hiff : (∀ i ∈ s.1, b i = true) ↔ s.1 ⊆ A := by simp [A, Finset.subset_iff]
      simp only [φ]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    rw [hfun, integral_div, integral_finsetSum]
    · have hs_int : ∀ s : {s : Finset (Fin N) // s.card = n},
          (∫ z, (if s.1 ⊆ A then f (fun j : Fin n ↦ z (s.1.orderEmbOfFin s.2 j)) else 0)
            ∂(Measure.pi fun i : Fin N ↦ if b i then μ₁ else μ₀)) =
          if s.1 ⊆ A then
            (ε ^ k * (1 - ε) ^ (N - k)) *
              ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))
          else 0 := fun s ↦ by
        by_cases hs : s.1 ⊆ A
        · simp only [hs, ↓reduceIte]
          let π : (Fin N → Z) → (Fin n → Z) := fun z j ↦ z (s.1.orderEmbOfFin s.2 j)
          have hπ : Measurable π := Measurable.of_eval fun j ↦ measurable_pi_apply _
          rw [← integral_map hπ.aemeasurable hf.aestronglyMeasurable,
            map_orderEmb_pi_eq P Q hε hε1 hQP hrn b s hs, integral_smul_measure,
            ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hε.le _)
              (pow_nonneg (sub_nonneg.mpr hε1) _)), smul_eq_mul]
        · simp [hs]
      simp_rw [hs_int]
      have hsum : (∑ s : {s : Finset (Fin N) // s.card = n},
          if s.1 ⊆ A then
            (ε ^ k * (1 - ε) ^ (N - k)) *
              ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))
          else 0) =
          (k.choose n : ℝ) * ((ε ^ k * (1 - ε) ^ (N - k)) *
            ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_subset_powersetCard_eq A]
      rw [hsum]
      have hk_eq : k = (Finset.univ.filter fun i : Fin N ↦ b i = true).card := rfl
      by_cases hnk : n ≤ k
      · have hpos : 1 ≤ k.choose n := Nat.choose_pos hnk
        have hposR : (1 : ℝ) ≤ (k.choose n : ℝ) := by exact_mod_cast hpos
        have hne : (k.choose n : ℝ) ≠ 0 := by linarith
        rw [max_eq_right hposR, mul_div_cancel_left₀ _ hne, ← hk_eq]
        simp [hnk, mul_comm]
      · have hzero : k.choose n = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnk)
        rw [← hk_eq]
        simp [hnk, hzero]
    · intro s _
      by_cases hs : s.1 ⊆ A
      · simp only [hs, ↓reduceIte]
        have hπ : Measurable (fun z : Fin N → Z ↦ fun j : Fin n ↦ z (s.1.orderEmbOfFin s.2 j)) :=
          Measurable.of_eval fun j ↦ measurable_pi_apply _
        exact integrable_of_mem_Icc (hf.comp hπ) (fun _ ↦ hf01 _)
      · simp [hs]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact sum_bool_card_eq_binomial_real N n pε

/-- **Rejection-sampling expectation bounds**: for `Q ≪ P` with `dQ/dP ≤ ε⁻¹` `P`-a.e., `ε > 0`,
and any measurable `f : (Fin n → Z) → [0, 1]`, the expected rejection-sampling estimator under
`(rejectionMeasure P Q ε)^N` underestimates `E_{Q^n}[f]` by at most `P(Binom(N, ε) < n)`. -/
theorem rejection_sampling_bounds {N n : ℕ} (P Q : ProbabilityMeasure Z)
    (hQP : (Q : Measure Z) ≪ (P : Measure Z)) {ε : ℝ} (hε : 0 < ε)
    (hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹)
    {f : (Fin n → Z) → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) -
          (∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ rejectionMeasure P Q ε)) ∧
    (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) -
          (∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ rejectionMeasure P Q ε)) ≤
      (ProbabilityTheory.binomial N
        ⟨ε, hε.le, le_one_of_rnDeriv_le P Q hQP hε hrn⟩).real {k : ℕ | k < n} := by
  let pε : unitInterval := ⟨ε, hε.le, le_one_of_rnDeriv_le P Q hQP hε hrn⟩
  rw [integral_rejectionEstimator_eq P Q hQP hε hrn hf hf01]
  have hcomp : (1 : ℝ) - (ProbabilityTheory.binomial N pε).real {k : ℕ | n ≤ k} =
      (ProbabilityTheory.binomial N pε).real {k : ℕ | k < n} := by
    have hset : ({k : ℕ | n ≤ k} : Set ℕ)ᶜ = {k : ℕ | k < n} := by ext k; simp
    rw [← hset, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hdiff :
      (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) -
        (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) *
          (ProbabilityTheory.binomial N pε).real {k : ℕ | n ≤ k} =
      (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) *
        (ProbabilityTheory.binomial N pε).real {k : ℕ | k < n} := by
    rw [← hcomp]; ring
  rw [hdiff]
  have hInt_nonneg : 0 ≤ ∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z)) :=
    integral_nonneg fun x ↦ (hf01 x).1
  have hInt_le_one : (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) ≤ 1 :=
    (integral_mono (integrable_of_mem_Icc hf hf01) (integrable_const 1)
      fun x ↦ (hf01 x).2).trans_eq (by simp)
  exact ⟨mul_nonneg hInt_nonneg measureReal_nonneg,
    (mul_le_mul_of_nonneg_right hInt_le_one measureReal_nonneg).trans_eq (one_mul _)⟩

end RejectionSampling

/-! ### 2. Density-Ratio Extension for `lambdaLin` (`prop:lambda_extension`) -/

section LambdaExtension

private def piKernel {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K] :
    (n : ℕ) → {κ : ProbabilityTheory.Kernel Θ (Fin n → Z) // IsMarkovKernel κ}
  | 0 => ⟨ProbabilityTheory.Kernel.const Θ (Measure.dirac Fin.elim0), inferInstance⟩
  | n + 1 =>
      let prev := piKernel K n
      have : IsMarkovKernel prev.1 := prev.2
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0).symm
      ⟨(K ×ₖ prev.1).map e, ProbabilityTheory.Kernel.IsMarkovKernel.map (K ×ₖ prev.1) e.measurable⟩

private lemma piKernel_apply {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (n : ℕ) (K : ProbabilityTheory.Kernel Θ Z) [IsMarkovKernel K] (θ : Θ) :
    (piKernel K n).1 θ = Measure.pi fun _ : Fin n ↦ K θ := by
  induction n with
  | zero =>
      dsimp [piKernel]
      refine Measure.ext fun s _ ↦ ?_
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
          simpa only [Subsingleton.elim y x] using hx
        simp [hs]
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Z) 0
      have : IsMarkovKernel (piKernel K n).1 := (piKernel K n).2
      dsimp [piKernel]
      rw [ProbabilityTheory.Kernel.map_apply _ e.symm.measurable,
        ProbabilityTheory.Kernel.prod_apply, ih]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ K θ) 0).symm.map_eq

private lemma lintegral_fin_prod_eq_prod {Z : Type*} [MeasurableSpace Z] {N : ℕ}
    (μ : Fin N → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin N → Z → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : Fin N → Z, (∏ i : Fin N, g i (x i)) ∂(Measure.pi μ) =
      ∏ i : Fin N, ∫⁻ z, g i z ∂(μ i) := by
  induction N with
  | zero => simp
  | succ N ih =>
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Z) 0).symm
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      simp_rw [Fin.succAbove_zero]
      have hcomp : (fun p : Z × (Fin N → Z) ↦ ∏ i : Fin (N + 1), g i (e p i)) =
          fun p ↦ g 0 p.1 * ∏ j : Fin N, g j.succ (p.2 j) := by
        ext ⟨z, y⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      have h2 : Measurable fun y : Fin N → Z ↦ ∏ j : Fin N, g j.succ (y j) :=
        Finset.measurable_prod Finset.univ fun j _ ↦ (hg j.succ).comp (measurable_pi_apply j)
      rw [hcomp, lintegral_prod_mul (hg 0).aemeasurable h2.aemeasurable,
        ih (fun j : Fin N ↦ μ j.succ) (fun j : Fin N ↦ g j.succ) (fun j : Fin N ↦ hg j.succ),
        Fin.prod_univ_succ]

private lemma pi_rejectionKernel_eq_sum {Z : Type*} [MeasurableSpace Z] {N : ℕ}
    (w : Z → ℝ) (hw : Measurable w) (x : Fin N → Z) :
    (Measure.pi fun i : Fin N ↦ rejectionKernel w hw (x i)) =
      ∑ b : Fin N → Bool,
        (∏ i : Fin N, ENNReal.ofReal (if b i then w (x i) else 1 - w (x i))) •
          Measure.dirac (fun i : Fin N ↦ (x i, b i)) := by
  have : ∀ i : Fin N, IsFiniteMeasure (rejectionKernel w hw (x i)) := fun i ↦ by
    rw [rejectionKernel_apply]
    have : IsFiniteMeasure (ENNReal.ofReal (1 - w (x i)) • Measure.dirac (x i, false)) :=
      isFiniteMeasure_smul _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal (w (x i)) • Measure.dirac (x i, true)) :=
      isFiniteMeasure_smul _ ENNReal.ofReal_ne_top
    infer_instance
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [finset_sum_measure_apply]
  have hterm : ∀ b : Fin N → Bool,
      ((∏ i : Fin N, ENNReal.ofReal (if b i then w (x i) else 1 - w (x i))) •
        Measure.dirac (fun i : Fin N ↦ (x i, b i))) (Set.univ.pi S) =
      ∏ i : Fin N,
        (ENNReal.ofReal (if b i then w (x i) else 1 - w (x i)) *
          Measure.dirac (x i, b i) (S i)) := fun b ↦ by
    rw [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    congr 1
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hS)]
    by_cases hx : (fun i : Fin N ↦ (x i, b i)) ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hall : ∀ i : Fin N, Measure.dirac (x i, b i) (S i) = 1 := fun i ↦ by
        rw [Measure.dirac_apply' _ (hS i), Set.indicator_of_mem (hx i (Set.mem_univ i)),
          Pi.one_apply]
      simp [hall]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Measure.dirac_apply' _ (hS i₀), Set.indicator_of_notMem hi₀]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (i : Fin N) (c : Bool) ↦
    ENNReal.ofReal (if c = true then w (x i) else 1 - w (x i)) * Measure.dirac (x i, c) (S i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, rejectionKernel_apply,
    add_apply, smul_apply, smul_eq_mul, add_comm]

private def rejectionPiKernel {Z : Type*} [MeasurableSpace Z] (N : ℕ)
    (w : Z → ℝ) (hw : Measurable w) :
    ProbabilityTheory.Kernel (Fin N → Z) (Fin N → Z × Bool) where
  toFun x := Measure.pi fun i : Fin N ↦ rejectionKernel w hw (x i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have hfun : (fun x : Fin N → Z ↦
        (Measure.pi fun i : Fin N ↦ rejectionKernel w hw (x i)) S) =
        fun x ↦ ∑ b : Fin N → Bool,
          (∏ i : Fin N, ENNReal.ofReal (if b i then w (x i) else 1 - w (x i))) *
            ((fun x : Fin N → Z ↦ fun i : Fin N ↦ (x i, b i)) ⁻¹' S).indicator 1 x := by
      ext x
      rw [pi_rejectionKernel_eq_sum w hw x, finset_sum_measure_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hx : (fun i : Fin N ↦ (x i, b i)) ∈ S <;>
        simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, hx]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.mul ?_ ?_
    · refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
      cases b i
      · exact ENNReal.measurable_ofReal.comp
          (measurable_const.sub (hw.comp (measurable_pi_apply i)))
      · exact ENNReal.measurable_ofReal.comp (hw.comp (measurable_pi_apply i))
    · have hφ : Measurable (fun x : Fin N → Z ↦ fun i : Fin N ↦ (x i, b i)) :=
        Measurable.of_eval fun i ↦ (measurable_pi_apply i).prodMk measurable_const
      exact measurable_const.indicator (hφ hS)

private lemma isMarkovKernel_rejectionPiKernel {Z : Type*} [MeasurableSpace Z] (N : ℕ)
    {w : Z → ℝ} (hw : Measurable w) (hw01 : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (rejectionPiKernel N w hw) := by
  have : IsMarkovKernel (rejectionKernel w hw) := isMarkovKernel_rejectionKernel hw hw01
  refine ⟨fun x ↦ ?_⟩
  change IsProbabilityMeasure (Measure.pi fun i : Fin N ↦ rejectionKernel w hw (x i))
  infer_instance

private lemma rejectionPiKernel_comp_pi {Z : Type*} [MeasurableSpace Z] (N : ℕ)
    {w : Z → ℝ} (hw : Measurable w) (hw01 : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    rejectionPiKernel N w hw ∘ₘ (Measure.pi fun _ : Fin N ↦ μ) =
      Measure.pi fun _ : Fin N ↦ (rejectionKernel w hw ∘ₘ μ) := by
  have : IsMarkovKernel (rejectionKernel w hw) := isMarkovKernel_rejectionKernel hw hw01
  symm
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.bind_apply (MeasurableSet.univ_pi hS) (rejectionPiKernel N w hw).aemeasurable]
  have hpt : (fun x : Fin N → Z ↦ (rejectionPiKernel N w hw x) (Set.univ.pi S)) =
      fun x ↦ ∏ i : Fin N, rejectionKernel w hw (x i) (S i) := by
    ext x
    change (Measure.pi fun i : Fin N ↦ rejectionKernel w hw (x i)) (Set.univ.pi S) = _
    exact Measure.pi_pi _ S
  rw [hpt, lintegral_fin_prod_eq_prod (fun _ : Fin N ↦ μ)
    (fun i z ↦ rejectionKernel w hw z (S i))
    (fun i ↦ (rejectionKernel w hw).measurable_coe (hS i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.bind_apply (hS i) (rejectionKernel w hw).aemeasurable]

private lemma toReal_lintegral_ofReal_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : Measurable g) (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal = ∫ x, g x ∂μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_mem_Icc hg hg01)
      (Filter.Eventually.of_forall fun x ↦ (hg01 x).1),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hg01 x).1)]

private lemma integral_comp_of_mem_Icc {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (κ : ProbabilityTheory.Kernel Θ Ω) [IsMarkovKernel κ]
    (ν : Measure Θ) [IsProbabilityMeasure ν]
    {g : Ω → ℝ} (hg : Measurable g) (hg01 : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, g ω ∂(κ ∘ₘ ν) = ∫ θ, (∫ ω, g ω ∂(κ θ)) ∂ν := by
  have h1 : (∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ ∘ₘ ν)) =
      ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ)) ∂ν :=
    Measure.lintegral_bind κ.aemeasurable (ENNReal.measurable_ofReal.comp hg).aemeasurable
  have hle : ∀ θ, ∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ) ≤ 1 := fun θ ↦ by
    calc
      ∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(κ θ) :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hg01 ω).2
      _ = 1 := by simp
  have hm : Measurable fun θ ↦ ∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ) :=
    (ENNReal.measurable_ofReal.comp hg).lintegral_kernel
  have hreal : ∀ θ, (∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ)).toReal = ∫ ω, g ω ∂(κ θ) := fun θ ↦
    toReal_lintegral_ofReal_eq_integral hg hg01
  have hint : Integrable (fun θ ↦ (∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ)).toReal) ν :=
    Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle θ))
  have hof : ENNReal.ofReal (∫ θ, (∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ)).toReal ∂ν) =
      ∫⁻ θ, (∫⁻ ω, ENNReal.ofReal (g ω) ∂(κ θ)) ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun θ ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle θ))
  rw [← toReal_lintegral_ofReal_eq_integral hg hg01, h1, ← hof,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  simp_rw [hreal]

private lemma binomial_real_lt_le_exp_neg_div_four (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (ProbabilityTheory.binomial (Nat.ceil (2 * (n : ℝ) / ε)) ⟨ε, hε.le, hε1⟩).real
        {k : ℕ | k < n} ≤
      Real.exp (-(n : ℝ) / 4) := by
  let N : ℕ := Nat.ceil (2 * (n : ℝ) / ε)
  let pε : unitInterval := ⟨ε, hε.le, hε1⟩
  have hceil : 2 * (n : ℝ) / ε ≤ (N : ℝ) := Nat.le_ceil _
  have h2n : 2 * (n : ℝ) ≤ ε * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  have hsub : {k : ℕ | k < n} ⊆ {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((pε : ℝ) * (N : ℝ))} := by
    intro k hk
    have hkR : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hk)
    change (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (ε * (N : ℝ))
    linarith
  calc
    (ProbabilityTheory.binomial N pε).real {k : ℕ | k < n}
        ≤ (ProbabilityTheory.binomial N pε).real
            {k : ℕ | (k : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((pε : ℝ) * (N : ℝ))} :=
          measureReal_mono hsub
    _ ≤ Real.exp (-((pε : ℝ) * (N : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2) :=
          ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp N pε (by norm_num)
    _ ≤ Real.exp (-(n : ℝ) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          change -(ε * (N : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 ≤ -(n : ℝ) / 4
          linarith

private lemma lambdaLin_le_of_withDensity_pos {n d : ℕ}
    (P Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    {ε : ℝ} (hε : 0 < ε)
    {r : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hr_meas : Measurable r) (hr_pos : ∀ z, 0 < r z) (hr_le : ∀ z, r z ≤ ε⁻¹)
    (hQ_eq : (Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) =
      (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).withDensity (fun z ↦ ENNReal.ofReal (r z))) :
    lambdaLin n d Q ≤
      lambdaLin (Nat.ceil (2 * (n : ℝ) / ε)) d P + Real.exp (-(n : ℝ) / 4) := by
  let Z := EuclideanSpace ℝ (Fin d) × ℝ
  have hQP : (Q : Measure Z) ≪ (P : Measure Z) := hQ_eq ▸ withDensity_absolutelyContinuous _ _
  have hrn_eq : (Q : Measure Z).rnDeriv (P : Measure Z) =ᵐ[(P : Measure Z)]
      fun z ↦ ENNReal.ofReal (r z) := by
    rw [hQ_eq]
    exact Measure.rnDeriv_withDensity (P : Measure Z) (ENNReal.measurable_ofReal.comp hr_meas)
  have hrn : ∀ᵐ z ∂(P : Measure Z),
      (Q : Measure Z).rnDeriv (P : Measure Z) z ≤ ENNReal.ofReal ε⁻¹ :=
    hrn_eq.mono fun z hz ↦ hz ▸ ENNReal.ofReal_le_ofReal (hr_le z)
  have hε1 : ε ≤ 1 := le_one_of_rnDeriv_le P Q hQP hε hrn
  let pε : unitInterval := ⟨ε, hε.le, hε1⟩
  let N : ℕ := Nat.ceil (2 * (n : ℝ) / ε)
  let w : Z → ℝ := fun z ↦ ε * r z
  have hw_meas : Measurable w := measurable_const.mul hr_meas
  have hw01 : ∀ z, w z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦
    ⟨mul_nonneg hε.le (hr_pos z).le,
      (mul_le_mul_of_nonneg_left (hr_le z) hε.le).trans_eq (mul_inv_cancel₀ hε.ne')⟩
  let R : ProbabilityTheory.Kernel Z (Z × Bool) := rejectionKernel w hw_meas
  have : IsMarkovKernel R := isMarkovKernel_rejectionKernel hw_meas hw01
  let RN : ProbabilityTheory.Kernel (Fin N → Z) (Fin N → Z × Bool) :=
    rejectionPiKernel N w hw_meas
  have : IsMarkovKernel RN := isMarkovKernel_rejectionPiKernel N hw_meas hw01
  have hRP : R ∘ₘ (P : Measure Z) = rejectionMeasure P Q ε := by
    rw [rejectionMeasure_def]
    refine Measure.comp_congr ?_
    filter_upwards [hrn_eq] with z hz
    have hwz : w z = rejectionWeight P Q ε z := by
      rw [rejectionWeight_def, hz, ENNReal.toReal_ofReal (hr_pos z).le,
        min_eq_left (hw01 z).2]
    simp [R, rejectionKernel_apply, hwz]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨Pstar, hPstar_mem, hPstar_lt⟩ :=
    exists_mem_noiselessLinearMixtures_tvProb_lt (n := N) P hδ
  rw [noiselessLinearMixtures_def] at hPstar_mem
  obtain ⟨Θ, mΘ, ν, K, hK, hae, hmix⟩ := hPstar_mem
  have : IsMarkovKernel K := hK
  let m : Θ → ℝ := fun θ ↦ (∫⁻ z, ENNReal.ofReal (r z) ∂(K θ)).toReal
  have hm_lint_le : ∀ θ, ∫⁻ z, ENNReal.ofReal (r z) ∂(K θ) ≤ ENNReal.ofReal ε⁻¹ := fun θ ↦ calc
    ∫⁻ z, ENNReal.ofReal (r z) ∂(K θ) ≤ ∫⁻ _, ENNReal.ofReal ε⁻¹ ∂(K θ) :=
      lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hr_le z)
    _ = ENNReal.ofReal ε⁻¹ := by simp
  have hm_lint_ne_top : ∀ θ, ∫⁻ z, ENNReal.ofReal (r z) ∂(K θ) ≠ ⊤ := fun θ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm_lint_le θ)
  have hm_meas : Measurable m :=
    ((ENNReal.measurable_ofReal.comp hr_meas).lintegral_kernel).ennreal_toReal
  have hm_pos : ∀ θ, 0 < m θ := fun θ ↦ by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ?_)
    intro h0
    have hlint0 : ∫⁻ z, ENNReal.ofReal (r z) ∂(K θ) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (hm_lint_ne_top θ)
    have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hr_meas)).mp hlint0
    have hae0' : ∀ᵐ z ∂(K θ), ENNReal.ofReal (r z) = 0 := hae0
    have huniv0 : (K θ) Set.univ = 0 := by
      rw [ae_iff] at hae0'
      have heq : {z : Z | ¬ ENNReal.ofReal (r z) = 0} = Set.univ := by
        ext z
        simp [hr_pos z]
      rwa [heq] at hae0'
    have h1 : (K θ) Set.univ = 1 := measure_univ
    rw [huniv0] at h1
    exact zero_ne_one h1
  have hm_ofReal : ∀ θ, ENNReal.ofReal (m θ) = ∫⁻ z, ENNReal.ofReal (r z) ∂(K θ) := fun θ ↦
    ENNReal.ofReal_toReal (hm_lint_ne_top θ)
  have hm_r : Measurable fun z : Z ↦ ENNReal.ofReal (r z) := ENNReal.measurable_ofReal.comp hr_meas
  let K' : ProbabilityTheory.Kernel Θ Z :=
    { toFun := fun θ ↦ (K θ).withDensity (fun z ↦ ENNReal.ofReal (r z / m θ))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        have hfun : (fun θ : Θ ↦
            ((K θ).withDensity (fun z ↦ ENNReal.ofReal (r z / m θ))) s) =
            fun θ ↦ ENNReal.ofReal (m θ)⁻¹ *
              ∫⁻ z, s.indicator (fun z ↦ ENNReal.ofReal (r z)) z ∂(K θ) := by
          ext θ
          rw [withDensity_apply _ hs, ← lintegral_indicator hs,
            ← lintegral_const_mul _ (hm_r.indicator hs)]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : z ∈ s
          · simp only [Set.indicator_of_mem hz, div_eq_inv_mul,
              ENNReal.ofReal_mul (inv_nonneg.mpr (hm_pos θ).le)]
          · simp [Set.indicator_of_notMem hz]
        rw [hfun]
        exact (ENNReal.measurable_ofReal.comp hm_meas.inv).mul
          ((hm_r.indicator hs).lintegral_kernel) }
  have hK' : IsMarkovKernel K' := by
    refine ⟨fun θ ↦ ⟨?_⟩⟩
    change ((K θ).withDensity (fun z ↦ ENNReal.ofReal (r z / m θ))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hpt : (fun z : Z ↦ ENNReal.ofReal (r z / m θ)) =
        fun z ↦ ENNReal.ofReal (m θ)⁻¹ * ENNReal.ofReal (r z) := by
      ext z
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hm_pos θ).le)]
    rw [hpt, lintegral_const_mul _ hm_r, ← hm_ofReal θ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hm_pos θ).le), inv_mul_cancel₀ (hm_pos θ).ne',
      ENNReal.ofReal_one]
  have : IsMarkovKernel K' := hK'
  have : IsMarkovKernel (piKernel K N).1 := (piKernel K N).2
  have : IsMarkovKernel (piKernel K' n).1 := (piKernel K' n).2
  let Qstar : ProbabilityMeasure (Fin n → Z) := ⟨(piKernel K' n).1 ∘ₘ ν.toMeasure, inferInstance⟩
  have hQstar_mem : Qstar ∈ noiselessLinearMixtures n d := by
    rw [noiselessLinearMixtures_def]
    refine ⟨Θ, mΘ, ν, K', hK', ?_, fun A hA ↦ ?_⟩
    · filter_upwards [hae] with θ ⟨β, hβ⟩
      exact ⟨β, (withDensity_absolutelyContinuous (K θ) _).ae_le hβ⟩
    · change ((piKernel K' n).1 ∘ₘ ν.toMeasure) A = _
      rw [Measure.bind_apply hA (piKernel K' n).1.aemeasurable]
      exact lintegral_congr fun θ ↦ by rw [piKernel_apply]
  have hPstar_eq : Pstar.toMeasure = (piKernel K N).1 ∘ₘ ν.toMeasure := by
    refine Measure.ext fun A hA ↦ ?_
    rw [hmix A hA, Measure.bind_apply hA (piKernel K N).1.aemeasurable]
    exact lintegral_congr fun θ ↦ by rw [piKernel_apply]
  have hRKθ : ∀ θ : Θ,
      let Pθ : ProbabilityMeasure Z := ⟨K θ, hK.isProbabilityMeasure θ⟩
      let Qθ : ProbabilityMeasure Z := ⟨K' θ, hK'.isProbabilityMeasure θ⟩
      let εθ : ℝ := ε * m θ
      0 < εθ ∧ (Qθ : Measure Z) ≪ (Pθ : Measure Z) ∧
        (∀ᵐ z ∂(Pθ : Measure Z),
          (Qθ : Measure Z).rnDeriv (Pθ : Measure Z) z ≤ ENNReal.ofReal εθ⁻¹) ∧
        R ∘ₘ (K θ) = rejectionMeasure Pθ Qθ εθ := by
    intro θ Pθ Qθ εθ
    have hεθ : 0 < εθ := mul_pos hε (hm_pos θ)
    have hQPθ : (Qθ : Measure Z) ≪ (Pθ : Measure Z) := withDensity_absolutelyContinuous _ _
    have hrnθ_eq : (Qθ : Measure Z).rnDeriv (Pθ : Measure Z) =ᵐ[(Pθ : Measure Z)]
        fun z ↦ ENNReal.ofReal (r z / m θ) :=
      Measure.rnDeriv_withDensity (K θ)
        (ENNReal.measurable_ofReal.comp (hr_meas.div_const (m θ)))
    have hrnθ : ∀ᵐ z ∂(Pθ : Measure Z),
        (Qθ : Measure Z).rnDeriv (Pθ : Measure Z) z ≤ ENNReal.ofReal εθ⁻¹ := by
      filter_upwards [hrnθ_eq] with z hz
      rw [hz]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hr_le z) (inv_nonneg.mpr (hm_pos θ).le)
    have hRθ : R ∘ₘ (K θ) = rejectionMeasure Pθ Qθ εθ := by
      rw [rejectionMeasure_def]
      refine Measure.comp_congr ?_
      filter_upwards [hrnθ_eq] with z hz
      have hwz : w z = rejectionWeight Pθ Qθ εθ z := by
        rw [rejectionWeight_def, hz,
          ENNReal.toReal_ofReal (div_nonneg (hr_pos z).le (hm_pos θ).le)]
        have hmul : εθ * (r z / m θ) = w z := by
          simp only [εθ, w]
          field_simp [(hm_pos θ).ne']
        rw [hmul, min_eq_left (hw01 z).2]
      simp [R, rejectionKernel_apply, hwz]
    exact ⟨hεθ, hQPθ, hrnθ, hRθ⟩
  have htv_bound : tvProb (Measure.pi fun _ : Fin n ↦ (Q : Measure Z)) Qstar.toMeasure ≤
      lambdaLin N d P + δ + (ProbabilityTheory.binomial N pε).real {k : ℕ | k < n} := by
    refine tvProb_le_of_forall_sub
      (add_nonneg (add_nonneg (lambdaLin_nonneg N d P) hδ.le) measureReal_nonneg) fun A hA ↦ ?_
    let f : (Fin n → Z) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator hA
    have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [f, hx]
    have hupper :
        (Measure.pi fun _ : Fin n ↦ (Q : Measure Z)).real A ≤
          (∫ ω, rejectionEstimator f ω ∂(RN ∘ₘ (Measure.pi fun _ : Fin N ↦ (P : Measure Z)))) +
            (ProbabilityTheory.binomial N pε).real {k : ℕ | k < n} := by
      have hb := (rejection_sampling_bounds (N := N) P Q hQP hε hrn hf hf01).2
      rw [show (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Q : Measure Z))) =
            (Measure.pi fun _ : Fin n ↦ (Q : Measure Z)).real A from
          integral_indicator_one hA] at hb
      rw [rejectionPiKernel_comp_pi N hw_meas hw01 (P : Measure Z), hRP]
      linarith
    have hlower :
        (∫ ω, rejectionEstimator f ω ∂(RN ∘ₘ Pstar.toMeasure)) ≤ Qstar.toMeasure.real A := by
      have hLHS :
          (∫ ω, rejectionEstimator f ω ∂(RN ∘ₘ Pstar.toMeasure)) =
            ∫ θ, (∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ R ∘ₘ (K θ)))
              ∂ν.toMeasure := by
        rw [hPstar_eq, Measure.comp_assoc,
          integral_comp_of_mem_Icc (RN ∘ₖ (piKernel K N).1) ν.toMeasure
            (measurable_rejectionEstimator hf) (rejectionEstimator_mem_Icc hf01)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
        dsimp only
        rw [ProbabilityTheory.Kernel.comp_apply, piKernel_apply,
          rejectionPiKernel_comp_pi N hw_meas hw01 (K θ)]
      have hRHS :
          Qstar.toMeasure.real A =
            ∫ θ, (Measure.pi fun _ : Fin n ↦ K' θ).real A ∂ν.toMeasure := by
        rw [← integral_indicator_one hA]
        change (∫ x, f x ∂((piKernel K' n).1 ∘ₘ ν.toMeasure)) = _
        rw [integral_comp_of_mem_Icc (piKernel K' n).1 ν.toMeasure hf hf01]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
        dsimp only
        rw [piKernel_apply]
        exact integral_indicator_one hA
      rw [hLHS, hRHS]
      have hpt_le : ∀ θ : Θ,
          (∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ R ∘ₘ (K θ))) ≤
            (Measure.pi fun _ : Fin n ↦ K' θ).real A := fun θ ↦ by
        obtain ⟨hεθ, hQPθ, hrnθ, hRθ⟩ := hRKθ θ
        let Pθ : ProbabilityMeasure Z := ⟨K θ, hK.isProbabilityMeasure θ⟩
        let Qθ : ProbabilityMeasure Z := ⟨K' θ, hK'.isProbabilityMeasure θ⟩
        have hb := (rejection_sampling_bounds (N := N) Pθ Qθ hQPθ hεθ hrnθ hf hf01).1
        rw [show (∫ x, f x ∂(Measure.pi fun _ : Fin n ↦ (Qθ : Measure Z))) =
              (Measure.pi fun _ : Fin n ↦ K' θ).real A from integral_indicator_one hA,
          ← hRθ] at hb
        linarith
      have hintL : Integrable
          (fun θ ↦ ∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ R ∘ₘ (K θ)))
          ν.toMeasure := by
        have hfun : (fun θ ↦ ∫ ω, rejectionEstimator f ω ∂(Measure.pi fun _ : Fin N ↦ R ∘ₘ (K θ))) =
            fun θ ↦ (∫⁻ ω, ENNReal.ofReal (rejectionEstimator f ω)
              ∂((RN ∘ₖ (piKernel K N).1) θ)).toReal := by
          ext θ
          rw [ProbabilityTheory.Kernel.comp_apply, piKernel_apply,
            rejectionPiKernel_comp_pi N hw_meas hw01 (K θ),
            toReal_lintegral_ofReal_eq_integral (measurable_rejectionEstimator hf)
              (rejectionEstimator_mem_Icc hf01)]
        rw [hfun]
        have hmL : Measurable fun θ ↦
            (∫⁻ ω, ENNReal.ofReal (rejectionEstimator f ω)
              ∂((RN ∘ₖ (piKernel K N).1) θ)).toReal :=
          ((ENNReal.measurable_ofReal.comp
            (measurable_rejectionEstimator hf)).lintegral_kernel).ennreal_toReal
        refine Integrable.of_bound hmL.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun θ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
        calc
          ∫⁻ ω, ENNReal.ofReal (rejectionEstimator f ω) ∂((RN ∘ₖ (piKernel K N).1) θ)
              ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂((RN ∘ₖ (piKernel K N).1) θ) :=
                lintegral_mono fun ω ↦ by
                  rw [← ENNReal.ofReal_one]
                  exact ENNReal.ofReal_le_ofReal (rejectionEstimator_mem_Icc hf01 ω).2
          _ = ENNReal.ofReal 1 := by simp
      have hintR : Integrable (fun θ ↦ (Measure.pi fun _ : Fin n ↦ K' θ).real A) ν.toMeasure := by
        have hfun : (fun θ ↦ (Measure.pi fun _ : Fin n ↦ K' θ).real A) =
            fun θ ↦ ((piKernel K' n).1 θ A).toReal := by
          ext θ; rw [measureReal_def, piKernel_apply]
        rw [hfun]
        refine Integrable.of_bound
          (((piKernel K' n).1.measurable_coe hA).ennreal_toReal).aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun θ ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      exact integral_mono hintL hintR hpt_le
    have hdiff_tv :
        (∫ ω, rejectionEstimator f ω ∂(RN ∘ₘ (Measure.pi fun _ : Fin N ↦ (P : Measure Z)))) -
          (∫ ω, rejectionEstimator f ω ∂(RN ∘ₘ Pstar.toMeasure)) ≤
        tvProb (Measure.pi fun _ : Fin N ↦ (P : Measure Z)) Pstar.toMeasure :=
      (integral_sub_le_tvProb (measurable_rejectionEstimator hf)
        (rejectionEstimator_mem_Icc hf01)).trans (tvProb_comp_le RN)
    linarith
  have hchernoff := binomial_real_lt_le_exp_neg_div_four n hε hε1
  have hlam := lambdaLin_le Q hQstar_mem
  linarith

private lemma tvProb_convex_comb_le {Z : Type*} [MeasurableSpace Z]
    (P Q : ProbabilityMeasure Z) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {Qc : ProbabilityMeasure Z}
    (hQc : (Qc : Measure Z) = ENNReal.ofReal (1 - c) • (Q : Measure Z) +
      ENNReal.ofReal c • (P : Measure Z)) :
    tvProb (Q : Measure Z) (Qc : Measure Z) ≤ c := by
  refine tvProb_le_of_forall_sub hc0 fun s _ ↦ ?_
  have hreal : (Qc : Measure Z).real s =
      (1 - c) * (Q : Measure Z).real s + c * (P : Measure Z).real s := by
    rw [measureReal_def, hQc, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hc1),
      ENNReal.toReal_ofReal hc0, measureReal_def, measureReal_def]
  have hQle : (Q : Measure Z).real s ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hPnn : 0 ≤ (P : Measure Z).real s := measureReal_nonneg
  rw [hreal]
  nlinarith

/-- **Density-ratio extension of the linear-model TV bound**: if `Q ≪ P` on `ℝ^d × ℝ` with
`dQ/dP ≤ ε⁻¹` `P`-almost everywhere (`ε > 0`), then for all `n ≥ 1`,
`lambdaLin n d Q ≤ lambdaLin ⌈2 * n / ε⌉₊ d P + Real.exp (-n / 4)`. -/
theorem lambdaLin_le_of_rnDeriv_le {n d : ℕ} (hn : 1 ≤ n)
    (P Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℝ))
    (hQP : (Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) ≪
      (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hrn : ∀ᵐ z ∂(P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)),
      (Q : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).rnDeriv
        (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) z ≤ ENNReal.ofReal ε⁻¹) :
    lambdaLin n d Q ≤
      lambdaLin (Nat.ceil (2 * (n : ℝ) / ε)) d P + Real.exp (-(n : ℝ) / 4) := by
  let Z := EuclideanSpace ℝ (Fin d) × ℝ
  have hε1 : ε ≤ 1 := le_one_of_rnDeriv_le P Q hQP hε hrn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let c : ℝ := min (1 / 2) (η / (n : ℝ))
  have hc0 : 0 < c := lt_min (by norm_num) (div_pos hη hn_pos)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hnc : (n : ℝ) * c ≤ η := by
    calc
      (n : ℝ) * c ≤ (n : ℝ) * (η / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hn_pos.le
      _ = η := mul_div_cancel₀ η hn_pos.ne'
  let Qc_meas : Measure Z :=
    ENNReal.ofReal (1 - c) • (Q : Measure Z) + ENNReal.ofReal c • (P : Measure Z)
  have hQc_prob : IsProbabilityMeasure Qc_meas := ⟨by
    simp only [Qc_meas, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hc1) hc0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
  let Qc : ProbabilityMeasure Z := ⟨Qc_meas, hQc_prob⟩
  let rc : Z → ℝ := fun z ↦
    (1 - c) * min (((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) ε⁻¹ + c
  have hrc_meas : Measurable rc :=
    (measurable_const.mul
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const)).add measurable_const
  have hrc_pos : ∀ z, 0 < rc z := fun z ↦ by
    have hmin_nn : 0 ≤ min (((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) ε⁻¹ :=
      le_min ENNReal.toReal_nonneg (inv_nonneg.mpr hε.le)
    have hprod_nn : 0 ≤ (1 - c) * min (((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) ε⁻¹ :=
      mul_nonneg (sub_nonneg.mpr hc1) hmin_nn
    linarith
  have hrc_le : ∀ z, rc z ≤ ε⁻¹ := fun z ↦ by
    have hinv_ge : 1 ≤ ε⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hε1 (inv_nonneg.mpr hε.le)
      rwa [mul_inv_cancel₀ hε.ne', one_mul] at hmul
    have hmin_le : min (((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) ε⁻¹ ≤ ε⁻¹ :=
      min_le_right _ _
    have h1 : (1 - c) * min (((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal) ε⁻¹ ≤
        (1 - c) * ε⁻¹ := mul_le_mul_of_nonneg_left hmin_le (sub_nonneg.mpr hc1)
    have h2 : c ≤ c * ε⁻¹ := by nlinarith
    dsimp only [rc]
    linarith
  have hQc_withDensity :
      (Qc : Measure Z) = (P : Measure Z).withDensity (fun z ↦ ENNReal.ofReal (rc z)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs]
    have hae_rc : ∀ᵐ z ∂(P : Measure Z),
        ENNReal.ofReal (rc z) =
          ENNReal.ofReal (1 - c) * (Q : Measure Z).rnDeriv (P : Measure Z) z +
            ENNReal.ofReal c := by
      filter_upwards [hrn] with z hz
      have hne : (Q : Measure Z).rnDeriv (P : Measure Z) z ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
      have htr : ((Q : Measure Z).rnDeriv (P : Measure Z) z).toReal ≤ ε⁻¹ := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
        rwa [ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le)] at h
      dsimp only [rc]
      rw [min_eq_left htr, ENNReal.ofReal_add
          (mul_nonneg (sub_nonneg.mpr hc1) ENNReal.toReal_nonneg) hc0.le,
        ENNReal.ofReal_mul (sub_nonneg.mpr hc1), ENNReal.ofReal_toReal hne]
    have hm_term : Measurable fun x : Z ↦
        ENNReal.ofReal (1 - c) * (Q : Measure Z).rnDeriv (P : Measure Z) x :=
      measurable_const.mul (Measure.measurable_rnDeriv _ _)
    have hset := setLIntegral_rnDeriv_prob P Q hQP s
    rw [setLIntegral_congr_fun_ae hs (hae_rc.mono fun z hz _ ↦ hz),
      lintegral_add_left hm_term, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      hset, setLIntegral_const]
    simp [Qc, Qc_meas]
  have hcase1 := lambdaLin_le_of_withDensity_pos (n := n) P Qc hε hrc_meas hrc_pos hrc_le
    hQc_withDensity
  have htv_step : tvProb (Q : Measure Z) (Qc : Measure Z) ≤ c :=
    tvProb_convex_comb_le P Q hc0.le hc1 rfl
  have htv_pi :
      tvProb (Measure.pi fun _ : Fin n ↦ (Q : Measure Z))
          (Measure.pi fun _ : Fin n ↦ (Qc : Measure Z)) ≤ (n : ℝ) * c := by
    calc
      tvProb (Measure.pi fun _ : Fin n ↦ (Q : Measure Z))
          (Measure.pi fun _ : Fin n ↦ (Qc : Measure Z))
          ≤ ∑ _i : Fin n, tvProb (Q : Measure Z) (Qc : Measure Z) :=
            tvProb_pi_le_sum (fun _ : Fin n ↦ (Q : Measure Z)) (fun _ : Fin n ↦ (Qc : Measure Z))
      _ = (n : ℝ) * tvProb (Q : Measure Z) (Qc : Measure Z) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_left htv_step hn_pos.le
  have hadd := lambdaLin_le_add_tvProb (n := n) Qc Q
  linarith

end LambdaExtension

end Papers.arxiv_2502_06765
