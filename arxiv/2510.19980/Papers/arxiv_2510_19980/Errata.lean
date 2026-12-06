module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzhao Liang, Sizhe Xu, Chenggang Xie,
   Jingru Chen, Feiyang Ren, Shu Yang, and Takahiro Yabe, "Abstain Mask Retain Core: Time Series
   Prediction by Adaptive Masking Loss with Representation Consistency", arXiv:2510.19980 (v1),
   https://arxiv.org/abs/2510.19980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2510_19980.PrefixMasking

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Counterexample for Adaptive Masking Loss (`arXiv:2510.19980v1`)

Explicit finite-alphabet counterexample on canonical probability and matrix carriers refuting the
data-processing claim in Section 4.1 (*Adaptive Masking Loss (AML)*, *Implementation*, Item 3:
*Optimal Representation Selection*) of Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen,
Feiyang Ren, Shu Yang, and Takahiro Yabe, *"Abstain Mask Retain Core: Time Series Prediction by
Adaptive Masking Loss with Representation Consistency"* (`arXiv:2510.19980v1`,
`neurips_2025.tex`, lines 393–396).

## Main declarations

* `InformationTheory.P`, `InformationTheory.counterexampleInput`,
  `InformationTheory.counterexampleTarget`, `InformationTheory.counterexampleEncoder`,
  `InformationTheory.counterexampleHead`, `InformationTheory.counterexampleForecaster`: uniform
  probability measure on `Bool × Bool`, `2 × 1` historical input series, `1 × 1` target horizon,
  continuous piecewise-linear (ReLU) encoder `M ↦ max 0 (M 1 0 - 2 * |M 0 0|)`, linear predictor
  head, and composed forecaster.
* `InformationTheory.continuous_counterexampleEncoder`,
  `InformationTheory.measurable_counterexampleEncoder`: continuity and Borel measurability of the
  piecewise-linear encoder.
* `InformationTheory.counterexample_sampleMSE_masked_lt_at_true_true`,
  `InformationTheory.counterexample_expectedMaskedSqError_lt`: strict samplewise MSE reduction
  (`0 < 1`) at `(true, true)` and strict population expected squared-error reduction (`0 < 1 / 4`)
  under prefix masking of length `k = 1`.
* `InformationTheory.toReal_mutualInfoRV_counterexample_unmasked`,
  `InformationTheory.toReal_mutualInfoRV_counterexample_masked`,
  `InformationTheory.mutualInfoRV_counterexample_unmasked_lt_masked`: exact mutual information
  evaluations showing `I(X; Z) = negMulLog (1 / 4) + negMulLog (3 / 4) < log 2 = I(X; Ztilde_1)`,
  reversing the inequality claimed in Section 4.1 Item 3.
* `InformationTheory.erratum_aml_step3_counterexample`: combined existential counterexample
  packaging the probability space, input and target random variables, continuous encoder and linear
  head, strict samplewise and expected MSE reduction, and strict mutual information increase.

## Source correspondence

* Section 4.1 (*Implementation*, Item 3: *Optimal Representation Selection*,
  `neurips_2025.tex` lines 393–396):
  `InformationTheory.erratum_aml_step3_counterexample` and its component evaluations.
-/

public section

namespace Papers.arxiv_2510_19980.InformationTheory

open _root_.InformationTheory

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Frobenius

/-! ### Counterexample Space, Series, Encoder, and Forecaster -/

/-- Uniform probability measure on `Bool × Bool`, assigning mass `1 / 4` to each pair. -/
noncomputable def P : Measure (Bool × Bool) :=
  (PMF.uniformFintype (Bool × Bool)).toMeasure

/-- Definitional unfolding of `P`. -/
theorem P_def : P = (PMF.uniformFintype (Bool × Bool)).toMeasure := by
  unfold P
  rfl

/-- `P` is a probability measure on `Bool × Bool`. -/
scoped instance instIsProbabilityMeasureP : IsProbabilityMeasure P := by
  rw [P_def]
  infer_instance

/-- Every singleton in `Bool × Bool` has measure `4⁻¹` under `P`. -/
@[simp, grind =]
theorem P_singleton (ω : Bool × Bool) : P {ω} = (4 : ℝ≥0∞)⁻¹ := by
  rw [P_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool]
  norm_num

private lemma P_real_singleton (ω : Bool × Bool) : P.real {ω} = 1 / 4 := by
  rw [Measure.real, P_singleton]
  norm_num

/-- Historical `2 × 1` input time series mapping `(a, b) : Bool × Bool` to row `0` equal to
`if a then 1 else 0` and row `1` equal to `if b then 1 else 0`. -/
def counterexampleInput (ω : Bool × Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
    if i = 0 then (if ω.1 then 1 else 0) else (if ω.2 then 1 else 0)

/-- Definitional unfolding of `counterexampleInput`. -/
theorem counterexampleInput_def (ω : Bool × Bool) :
    counterexampleInput ω =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        if i = 0 then (if ω.1 then 1 else 0) else (if ω.2 then 1 else 0) := by
  unfold counterexampleInput
  rfl

/-- Entrywise evaluation of `counterexampleInput`. -/
@[simp, grind =]
theorem counterexampleInput_apply (ω : Bool × Bool) (i : Fin 2) (j : Fin 1) :
    counterexampleInput ω i j =
      if i = 0 then (if ω.1 then 1 else 0) else (if ω.2 then 1 else 0) := by
  unfold counterexampleInput
  rfl

/-- Target `1 × 1` future observation mapping `(a, b) : Bool × Bool` to `if b then 1 else 0`. -/
def counterexampleTarget (ω : Bool × Bool) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ if ω.2 then 1 else 0

/-- Definitional unfolding of `counterexampleTarget`. -/
theorem counterexampleTarget_def (ω : Bool × Bool) :
    counterexampleTarget ω = Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ if ω.2 then 1 else 0 := by
  unfold counterexampleTarget
  rfl

/-- Entrywise evaluation of `counterexampleTarget`. -/
@[simp, grind =]
theorem counterexampleTarget_apply (ω : Bool × Bool) (i j : Fin 1) :
    counterexampleTarget ω i j = if ω.2 then 1 else 0 := by
  unfold counterexampleTarget
  rfl

/-- Continuous piecewise-linear (ReLU) encoder mapping a `2 × 1` matrix `M` to
`max 0 (M 1 0 - 2 * |M 0 0|)`. -/
def counterexampleEncoder (M : Matrix (Fin 2) (Fin 1) ℝ) : ℝ :=
  max 0 (M 1 0 - 2 * |M 0 0|)

/-- Definitional unfolding of `counterexampleEncoder`. -/
theorem counterexampleEncoder_def :
    counterexampleEncoder = fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ max 0 (M 1 0 - 2 * |M 0 0|) := by
  unfold counterexampleEncoder
  rfl

/-- Pointwise evaluation of `counterexampleEncoder`. -/
@[simp, grind =]
theorem counterexampleEncoder_apply (M : Matrix (Fin 2) (Fin 1) ℝ) :
    counterexampleEncoder M = max 0 (M 1 0 - 2 * |M 0 0|) := by
  unfold counterexampleEncoder
  rfl

/-- Linear predictor head embedding a scalar latent representation `z : ℝ` into a `1 × 1`
matrix. -/
def counterexampleHead (z : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ z

/-- Definitional unfolding of `counterexampleHead`. -/
theorem counterexampleHead_def :
    counterexampleHead = fun z : ℝ ↦ Matrix.of fun (_ _ : Fin 1) ↦ z := by
  unfold counterexampleHead
  rfl

/-- Entrywise evaluation of `counterexampleHead`. -/
@[simp, grind =]
theorem counterexampleHead_apply (z : ℝ) (i j : Fin 1) :
    counterexampleHead z i j = z := by
  unfold counterexampleHead
  rfl

/-- Full forecasting map `counterexampleHead ∘ counterexampleEncoder`. -/
def counterexampleForecaster : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
  counterexampleHead ∘ counterexampleEncoder

/-- Definitional unfolding of `counterexampleForecaster`. -/
theorem counterexampleForecaster_def :
    counterexampleForecaster = counterexampleHead ∘ counterexampleEncoder := by
  unfold counterexampleForecaster
  rfl

/-- Pointwise evaluation of `counterexampleForecaster`. -/
@[simp, grind =]
theorem counterexampleForecaster_apply (M : Matrix (Fin 2) (Fin 1) ℝ) :
    counterexampleForecaster M = counterexampleHead (counterexampleEncoder M) := by
  unfold counterexampleForecaster
  rfl

/-! ### Continuity, Measurability, and Prediction Error Reduction -/

/-- The piecewise-linear encoder `counterexampleEncoder` is continuous on
`Matrix (Fin 2) (Fin 1) ℝ`. -/
theorem continuous_counterexampleEncoder : Continuous counterexampleEncoder := by
  rw [counterexampleEncoder_def]
  fun_prop

/-- The piecewise-linear encoder `counterexampleEncoder` is Borel-measurable on
`Matrix (Fin 2) (Fin 1) ℝ`. -/
theorem measurable_counterexampleEncoder : Measurable counterexampleEncoder :=
  continuous_counterexampleEncoder.measurable

private lemma frobenius_norm_sq_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma counterexampleForecaster_prefixMask_one (ω : Bool × Bool) :
    counterexampleForecaster (Optimization.prefixMask 1 (counterexampleInput ω)) =
      counterexampleTarget ω := by
  ext i j
  fin_cases i
  fin_cases j
  rcases ω with ⟨a, b⟩
  cases a <;> cases b <;> simp

/-- At `ω = (true, true)`, prefix masking with `k = 1` strictly reduces samplewise MSE from `1`
to `0`. -/
theorem counterexample_sampleMSE_masked_lt_at_true_true :
    Optimization.sampleMSE
      (counterexampleForecaster (Optimization.prefixMask 1 (counterexampleInput (true, true))))
      (counterexampleTarget (true, true)) <
      Optimization.sampleMSE
        (counterexampleForecaster (counterexampleInput (true, true)))
        (counterexampleTarget (true, true)) := by
  rw [counterexampleForecaster_prefixMask_one (true, true), Optimization.sampleMSE_self,
    Optimization.sampleMSE_def, frobenius_norm_sq_fin_one]
  simp

/-- Across the uniform distribution `P`, prefix masking with `k = 1` strictly reduces population
expected squared error from `1 / 4` to `0`. -/
theorem counterexample_expectedMaskedSqError_lt :
    Optimization.expectedMaskedSqError
      counterexampleForecaster counterexampleInput counterexampleTarget P 1 <
      Optimization.expectedMaskedSqError
        counterexampleForecaster counterexampleInput counterexampleTarget P 0 := by
  have h1 :
      Optimization.expectedMaskedSqError
        counterexampleForecaster counterexampleInput counterexampleTarget P 1 = 0 := by
    simp only [Optimization.expectedMaskedSqError_def, counterexampleForecaster_prefixMask_one,
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
  have h0_pt : ∀ ω : Bool × Bool,
      ‖counterexampleForecaster (Optimization.prefixMask 0 (counterexampleInput ω)) -
        counterexampleTarget ω‖ ^ 2 = if ω = (true, true) then (1 : ℝ) else 0 := by
    rintro ⟨a, b⟩
    rw [Optimization.prefixMask_zero_steps, frobenius_norm_sq_fin_one]
    cases a <;> cases b <;> simp
  have h0 :
      Optimization.expectedMaskedSqError
        counterexampleForecaster counterexampleInput counterexampleTarget P 0 = 1 / 4 := by
    rw [Optimization.expectedMaskedSqError_def]
    simp_rw [h0_pt]
    rw [integral_fintype Integrable.of_finite]
    simp [P_real_singleton]
  rw [h1, h0]
  norm_num

/-! ### Exact Mutual Information Evaluations and Strict Reversal -/

private def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

private noncomputable def posBool (x : ℝ) : Bool :=
  if 0 < x then true else false

private noncomputable def decodeInput (M : Matrix (Fin 2) (Fin 1) ℝ) : Bool × Bool :=
  (posBool (M 0 0), posBool (M 1 0))

private lemma measurable_posBool : Measurable posBool :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

private lemma measurable_decodeInput : Measurable decodeInput := by
  have h0 : Measurable (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (0 : Fin 2))
  have h1 : Measurable (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 1 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : Fin 2))
  exact (measurable_posBool.comp h0).prodMk (measurable_posBool.comp h1)

private lemma decodeInput_comp_counterexampleInput :
    decodeInput ∘ counterexampleInput = id := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [decodeInput, posBool]

private lemma posBool_comp_boolToReal : posBool ∘ boolToReal = id := by
  funext b
  cases b <;> simp [posBool, boolToReal]

private lemma mutualInfoRV_counterexampleInput_comp_eq (code : Bool × Bool → Bool) :
    mutualInfoRV counterexampleInput (boolToReal ∘ code) P =
      mutualInfoRV (id : Bool × Bool → Bool × Bool) code P := by
  refine le_antisymm ?_ ?_
  · have hle := mutualInfoRV_comp_le (P := P) (X := id) (Y := code)
      measurable_id.aemeasurable Measurable.of_discrete.aemeasurable
      (f := counterexampleInput) (g := boolToReal)
      Measurable.of_discrete Measurable.of_discrete
    simpa [Function.comp_id] using hle
  · have hle := mutualInfoRV_comp_le (P := P) (X := counterexampleInput) (Y := boolToReal ∘ code)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (f := decodeInput) (g := posBool)
      measurable_decodeInput measurable_posBool
    have hcomp : posBool ∘ (boolToReal ∘ code) = code := by
      rw [← Function.comp_assoc, posBool_comp_boolToReal, Function.id_comp]
    rwa [decodeInput_comp_counterexampleInput, hcomp] at hle

private lemma toReal_mutualInfoRV_counterexampleInput_comp (code : Bool × Bool → Bool) :
    (mutualInfoRV counterexampleInput (boolToReal ∘ code) P).toReal =
      Real.negMulLog ((P.map code).real {false}) +
        Real.negMulLog ((P.map code).real {true}) := by
  rw [mutualInfoRV_counterexampleInput_comp_eq code,
    mutualInfoRV_comm measurable_id.aemeasurable Measurable.of_discrete.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      Measurable.of_discrete.aemeasurable measurable_id.aemeasurable,
    show condEntropyRVReal code (id : Bool × Bool → Bool × Bool) P = 0 from
      condEntropyRVReal_comp_self Measurable.of_discrete measurable_id.aemeasurable,
    sub_zero, shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool, add_comm]

private lemma map_real_singleton_eq_sum (code : Bool × Bool → Bool) (b : Bool) :
    (P.map code).real {b} =
      ∑ ω : Bool × Bool, if code ω = b then (1 / 4 : ℝ) else 0 := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  have hpre : code ⁻¹' {b} =
      ((Finset.univ.filter fun ω : Bool × Bool ↦ code ω = b : Finset (Bool × Bool)) :
        Set (Bool × Bool)) := by
    ext ω
    simp
  rw [hpre, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : code ω = b <;> simp [hω]

private def unmaskedCode (ω : Bool × Bool) : Bool :=
  (!ω.1) && ω.2

private lemma counterexampleEncoder_comp_input :
    counterexampleEncoder ∘ counterexampleInput = boolToReal ∘ unmaskedCode := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [boolToReal, unmaskedCode]

private lemma counterexampleEncoder_comp_prefixMask_one :
    counterexampleEncoder ∘ Optimization.prefixMask 1 ∘ counterexampleInput =
      boolToReal ∘ Prod.snd := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [boolToReal]

/-- Exact mutual information between `counterexampleInput` and the unmasked representation
`counterexampleEncoder ∘ counterexampleInput` under `P`. -/
theorem toReal_mutualInfoRV_counterexample_unmasked :
    (mutualInfoRV counterexampleInput (counterexampleEncoder ∘ counterexampleInput) P).toReal =
      Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4) := by
  rw [counterexampleEncoder_comp_input, toReal_mutualInfoRV_counterexampleInput_comp unmaskedCode,
    map_real_singleton_eq_sum unmaskedCode false, map_real_singleton_eq_sum unmaskedCode true]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, unmaskedCode]
  norm_num
  ring

/-- Exact mutual information between `counterexampleInput` and the `k = 1` masked representation
`counterexampleEncoder ∘ Optimization.prefixMask 1 ∘ counterexampleInput` under `P`. -/
theorem toReal_mutualInfoRV_counterexample_masked :
    (mutualInfoRV counterexampleInput
      (counterexampleEncoder ∘ Optimization.prefixMask 1 ∘ counterexampleInput) P).toReal =
      Real.log 2 := by
  rw [counterexampleEncoder_comp_prefixMask_one,
    toReal_mutualInfoRV_counterexampleInput_comp Prod.snd,
    map_real_singleton_eq_sum Prod.snd false, map_real_singleton_eq_sum Prod.snd true]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hhalf : Real.negMulLog (1 / 2) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  norm_num
  rw [hhalf]
  ring

/-- The unmasked representation has strictly smaller mutual information with `counterexampleInput`
than the `k = 1` masked representation (`I(X; Z) < I(X; Ztilde_1)`). -/
theorem mutualInfoRV_counterexample_unmasked_lt_masked :
    mutualInfoRV counterexampleInput (counterexampleEncoder ∘ counterexampleInput) P <
      mutualInfoRV counterexampleInput
        (counterexampleEncoder ∘ Optimization.prefixMask 1 ∘ counterexampleInput) P := by
  have hne_top :
      mutualInfoRV counterexampleInput (counterexampleEncoder ∘ counterexampleInput) P ≠ ∞ := by
    rw [counterexampleEncoder_comp_input, mutualInfoRV_counterexampleInput_comp_eq unmaskedCode]
    exact mutualInfoRV_ne_top_of_fintype id unmaskedCode P
  have hne_top_masked :
      mutualInfoRV counterexampleInput
        (counterexampleEncoder ∘ Optimization.prefixMask 1 ∘ counterexampleInput) P ≠ ∞ := by
    rw [counterexampleEncoder_comp_prefixMask_one,
      mutualInfoRV_counterexampleInput_comp_eq Prod.snd]
    exact mutualInfoRV_ne_top_of_fintype id Prod.snd P
  have hreal_lt :
      (mutualInfoRV counterexampleInput (counterexampleEncoder ∘ counterexampleInput) P).toReal <
        (mutualInfoRV counterexampleInput
          (counterexampleEncoder ∘ Optimization.prefixMask 1 ∘ counterexampleInput) P).toReal := by
    rw [toReal_mutualInfoRV_counterexample_unmasked, toReal_mutualInfoRV_counterexample_masked]
    have hlog4 : Real.log (1 / 4) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hlog34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hpow_lt : 4 * Real.log 2 < 3 * Real.log 3 := by
      have h16_27 : Real.log (2 ^ 4) < Real.log (3 ^ 3) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      simpa [Real.log_pow] using h16_27
    rw [Real.negMulLog, Real.negMulLog, hlog4, hlog34]
    linarith
  exact (ENNReal.toReal_lt_toReal hne_top hne_top_masked).mp hreal_lt

/-- Combined counterexample refuting the Section 4.1 Item 3 mutual-information inequality of
`arXiv:2510.19980v1`: there exist a probability measure `P` on `Bool × Bool`, input series `X`,
target `Y`, continuous piecewise-linear encoder `enc`, and continuous linear head `head` such that
prefix masking with `k = 1` strictly reduces both samplewise MSE at `(true, true)` and population
expected squared error, while strictly increasing `I(X; Z) < I(X; Ztilde_1)`. -/
theorem erratum_aml_step3_counterexample :
    ∃ (P : Measure (Bool × Bool))
      (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ)
      (Y : Bool × Bool → Matrix (Fin 1) (Fin 1) ℝ)
      (enc : Matrix (Fin 2) (Fin 1) ℝ → ℝ)
      (head : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure P ∧
      Measurable X ∧
      Measurable Y ∧
      Continuous enc ∧
      Continuous head ∧
      IsLinearMap ℝ head ∧
      (∃ ω : Bool × Bool,
        Optimization.sampleMSE ((head ∘ enc) (Optimization.prefixMask 1 (X ω))) (Y ω) <
          Optimization.sampleMSE ((head ∘ enc) (X ω)) (Y ω)) ∧
      Optimization.expectedMaskedSqError (head ∘ enc) X Y P 1 <
        Optimization.expectedMaskedSqError (head ∘ enc) X Y P 0 ∧
      mutualInfoRV X (enc ∘ X) P <
        mutualInfoRV X (enc ∘ Optimization.prefixMask 1 ∘ X) P := by
  have hhead : Continuous counterexampleHead := by
    rw [counterexampleHead_def]
    fun_prop
  have hlin : IsLinearMap ℝ counterexampleHead :=
    { map_add := fun a b ↦ by ext i j; simp
      map_smul := fun c a ↦ by ext i j; simp }
  exact ⟨P, counterexampleInput, counterexampleTarget, counterexampleEncoder, counterexampleHead,
    instIsProbabilityMeasureP, Measurable.of_discrete, Measurable.of_discrete,
    continuous_counterexampleEncoder, hhead, hlin,
    ⟨(true, true), counterexample_sampleMSE_masked_lt_at_true_true⟩,
    counterexample_expectedMaskedSqError_lt,
    mutualInfoRV_counterexample_unmasked_lt_masked⟩

end Papers.arxiv_2510_19980.InformationTheory

end
