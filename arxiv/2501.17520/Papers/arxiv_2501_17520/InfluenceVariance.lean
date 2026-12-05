module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.Defs
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Gâteaux Influence Functions and Plug-In MSE Variance (`arXiv:2501.17520`)

Formalization of the expected-loss Gâteaux derivative, the Total Sobol Index influence function,
and the exact algebraic equivalence between the plug-in influence-function variance estimator and
the empirical sample variance (`ProbabilityTheory.sampleVariance`) over
`TauCeti.Probability.empiricalFiniteMeasure` under MSE / general losses from Angel Reyero-Lobo,
Pierre Neuvial, and Bertrand Thirion, *Conditional Feature Importance revisited: Double Robustness,
Efficiency and Inference* (`aistat_sobol-CPI.tex`,
`arXiv:2501.17520`).

## Main declarations

- **Expected loss and empirical-measure bridge**:
  `expectedLoss`, `expectedLoss_def`, `expectedLoss_zero_measure`, `expectedLoss_dirac`,
  `totalSobolIndex_eq_expectedLoss_sub`, `expectedLoss_empiricalFiniteMeasure`.
- **Gâteaux derivative and TSI influence function**:
  `lossGateauxDeriv`, `lossGateauxDeriv_def`, `hasDerivWithinAt_expectedLoss_dirac`,
  `lossGateauxDeriv_eq`, `lossGateauxDeriv_empiricalFiniteMeasure`,
  `tsiInfluenceFunction`, `tsiInfluenceFunction_def`, `tsiInfluenceFunction_eq`,
  `integral_tsiInfluenceFunction_eq_zero`, `integral_tsiInfluenceFunction_sq_eq_variance`,
  `variance_tsiInfluenceFunction_eq_integral_sq`.
- **Plug-in influence-function variance vs. empirical variance**:
  `pluginInfluenceVar`, `pluginInfluenceVar_def`, `pluginInfluenceVar_eq_sampleVariance`,
  `pluginInfluenceVar_mse_eq_sampleVariance`,
  `pluginInfluenceVar_eq_variance_empiricalFiniteMeasure`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 4.3 (`\label{subsec:inference}`, lines 554–561) & Appendix G (`\label{sect:MSE_if}`,
    lines 1332–1359): `expectedLoss`, `lossGateauxDeriv`, `hasDerivWithinAt_expectedLoss_dirac`,
    `lossGateauxDeriv_eq`, `tsiInfluenceFunction`, `integral_tsiInfluenceFunction_eq_zero`,
    `integral_tsiInfluenceFunction_sq_eq_variance`, `lossGateauxDeriv_empiricalFiniteMeasure`,
    `pluginInfluenceVar`, `pluginInfluenceVar_eq_sampleVariance`,
    `pluginInfluenceVar_mse_eq_sampleVariance`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Expected loss -/

section ExpectedLoss

variable {α : Type*} [MeasurableSpace α]

/-- Expected loss `∫ z, ℓ (f z.1) z.2 ∂P` of a predictor `f : α → ℝ` under a joint distribution
`P` on `α × ℝ`. -/
noncomputable def expectedLoss (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P : Measure (α × ℝ)) : ℝ :=
  ∫ z, ℓ (f z.1) z.2 ∂P

/-- Unfolding identity for `expectedLoss`. -/
theorem expectedLoss_def (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P : Measure (α × ℝ)) :
    expectedLoss ℓ f P = ∫ z, ℓ (f z.1) z.2 ∂P :=
  rfl

/-- `expectedLoss` vanishes under the zero measure. -/
@[simp, grind =]
theorem expectedLoss_zero_measure (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) :
    expectedLoss ℓ f (0 : Measure (α × ℝ)) = 0 := by
  simp [expectedLoss]

/-- `expectedLoss` at a Dirac measure `Measure.dirac z` evaluates to `ℓ (f z.1) z.2`. -/
@[simp, grind =]
theorem expectedLoss_dirac [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (z : α × ℝ) :
    expectedLoss ℓ f (Measure.dirac z) = ℓ (f z.1) z.2 := by
  simp [expectedLoss]

/-- Bridge expressing `totalSobolIndex` on `(Ω, P)` as the difference of `expectedLoss` values
under the joint pushforward law `P.map (fun ω ↦ (X ω, Y ω))`. -/
theorem totalSobolIndex_eq_expectedLoss_sub {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ}
    (j : ι) (ℓ : ℝ → ℝ → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) (mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hRedM : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × ℝ ↦
      ℓ (mMinus (dropCoord j z.1)) z.2) (P.map fun ω ↦ (X ω, Y ω)))
    (hFullM : AEStronglyMeasurable (fun z : EuclideanSpace ℝ ι × ℝ ↦
      ℓ (m z.1) z.2) (P.map fun ω ↦ (X ω, Y ω))) :
    totalSobolIndex P X Y j ℓ m mMinus =
      expectedLoss ℓ (fun x ↦ mMinus (dropCoord j x)) (P.map fun ω ↦ (X ω, Y ω)) -
        expectedLoss ℓ m (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [totalSobolIndex_def, expectedLoss_def, expectedLoss_def,
    integral_map (hX.prodMk hY).aemeasurable hRedM,
    integral_map (hX.prodMk hY).aemeasurable hFullM]

end ExpectedLoss

/-! ### 2. Gâteaux derivative and TSI influence function -/

section GateauxAndMSE

variable {α : Type*} [MeasurableSpace α]

private lemma integrable_empiricalFiniteMeasure {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {n : ℕ} (z : Fin n → β) (g : β → ℝ) :
    Integrable g (TauCeti.Probability.empiricalFiniteMeasure z : Measure β) := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  refine integrable_finsetSum_measure.mpr fun i _ ↦ ?_
  have hne : n ≠ 0 := (Fin.pos i).ne'
  exact (integrable_dirac (by simp)).smul_measure (by simp [hne])

/-- Expected loss under `TauCeti.Probability.empiricalFiniteMeasure z` equals the empirical
average loss. -/
theorem expectedLoss_empiricalFiniteMeasure [MeasurableSingletonClass α] {n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (z : Fin n → α × ℝ) :
    expectedLoss ℓ f (TauCeti.Probability.empiricalFiniteMeasure z : Measure (α × ℝ)) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (f (z i).1) (z i).2 := by
  rw [expectedLoss, TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [smul_eq_mul]

/-- Gâteaux derivative of `P ↦ expectedLoss ℓ f P` at `P` in the direction `δ_z - P`, computed as
the right-hand derivative at `ε = 0` along the mixture path `(1 - ε) • P + ε • δ_z` for
`ε ∈ [0, 1]`. -/
noncomputable def lossGateauxDeriv (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P : Measure (α × ℝ))
    (z : α × ℝ) : ℝ :=
  derivWithin
    (fun ε : ℝ ↦
      expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac z))
    (Set.Icc 0 1) 0

/-- Unfolding identity for `lossGateauxDeriv`. -/
theorem lossGateauxDeriv_def (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P : Measure (α × ℝ)) (z : α × ℝ) :
    lossGateauxDeriv ℓ f P z =
      derivWithin
        (fun ε : ℝ ↦
          expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac z))
        (Set.Icc 0 1) 0 :=
  rfl

/-- Along the mixture path `ε ↦ (1 - ε) • P + ε • δ_z` for `ε ∈ [0, 1]`, the expected loss is
affine whenever `w ↦ ℓ (f w.1) w.2` is `P`-integrable, and has derivative within `[0, 1]` at `0`
equal to `ℓ (f z.1) z.2 - expectedLoss ℓ f P`. -/
theorem hasDerivWithinAt_expectedLoss_dirac [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P : Measure (α × ℝ)) (z : α × ℝ)
    (hInt : Integrable (fun w ↦ ℓ (f w.1) w.2) P) :
    HasDerivWithinAt
      (fun ε : ℝ ↦
        expectedLoss ℓ f (ENNReal.ofReal (1 - ε) • P + ENNReal.ofReal ε • Measure.dirac z))
      (ℓ (f z.1) z.2 - expectedLoss ℓ f P) (Set.Icc 0 1) 0 := by
  let L := expectedLoss ℓ f P
  let d := ℓ (f z.1) z.2 - L
  have hAff : HasDerivWithinAt (fun ε : ℝ ↦ L + ε * d) d (Set.Icc 0 1) 0 := by
    have hmul : HasDerivAt (fun ε : ℝ ↦ L + ε * d) (0 + 1 * d) 0 :=
      (hasDerivAt_const 0 L).add ((hasDerivAt_id 0).mul_const d)
    simpa only [zero_add, one_mul] using hmul.hasDerivWithinAt
  refine hAff.congr (fun ε hε ↦ ?_) ?_
  · rw [expectedLoss, integral_add_measure
      (hInt.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2), ENNReal.toReal_ofReal hε.1, smul_eq_mul,
      smul_eq_mul]
    dsimp [L, d]
    rw [expectedLoss]
    ring
  · rw [expectedLoss, sub_zero, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_smul, zero_smul,
      add_zero]
    dsimp [L, d]
    rw [expectedLoss]
    ring

/-- Explicit formula for the loss Gâteaux derivative at any measure `P` making the loss
integrable: `lossGateauxDeriv ℓ f P z = ℓ (f z.1) z.2 - expectedLoss ℓ f P`. -/
theorem lossGateauxDeriv_eq [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (P : Measure (α × ℝ)) (z : α × ℝ)
    (hInt : Integrable (fun w ↦ ℓ (f w.1) w.2) P) :
    lossGateauxDeriv ℓ f P z = ℓ (f z.1) z.2 - expectedLoss ℓ f P :=
  (hasDerivWithinAt_expectedLoss_dirac ℓ f P z hInt).derivWithin
    (uniqueDiffOn_Icc_zero_one (0 : ℝ) (Set.left_mem_Icc.2 zero_le_one))

/-- At `TauCeti.Probability.empiricalFiniteMeasure z`, the loss Gâteaux derivative at sample point
`z i` equals the centered empirical loss
`ℓ (f (z i).1) (z i).2 - n⁻¹ ∑ k, ℓ (f (z k).1) (z k).2`. -/
theorem lossGateauxDeriv_empiricalFiniteMeasure [MeasurableSingletonClass α] {n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (f : α → ℝ) (z : Fin n → α × ℝ) (i : Fin n) :
    lossGateauxDeriv ℓ f (TauCeti.Probability.empiricalFiniteMeasure z : Measure (α × ℝ)) (z i) =
      ℓ (f (z i).1) (z i).2 - (n : ℝ)⁻¹ * ∑ k : Fin n, ℓ (f (z k).1) (z k).2 := by
  rw [lossGateauxDeriv_eq ℓ f _ (z i) (integrable_empiricalFiniteMeasure z _),
    expectedLoss_empiricalFiniteMeasure]

/-- Influence function of the Total Sobol Index (TSI) difference of expected losses between a
reduced predictor `fRed` and a full predictor `fFull`:
`φ(z) = lossGateauxDeriv ℓ fRed P z - lossGateauxDeriv ℓ fFull P z`. -/
noncomputable def tsiInfluenceFunction (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ)
    (P : Measure (α × ℝ)) (z : α × ℝ) : ℝ :=
  lossGateauxDeriv ℓ fRed P z - lossGateauxDeriv ℓ fFull P z

/-- Unfolding identity for `tsiInfluenceFunction`. -/
theorem tsiInfluenceFunction_def (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (P : Measure (α × ℝ))
    (z : α × ℝ) :
    tsiInfluenceFunction ℓ fFull fRed P z =
      lossGateauxDeriv ℓ fRed P z - lossGateauxDeriv ℓ fFull P z :=
  rfl

/-- Explicit formula for the TSI influence function as the centered difference of pointwise
losses. -/
theorem tsiInfluenceFunction_eq [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (P : Measure (α × ℝ)) (z : α × ℝ)
    (hRed : Integrable (fun w ↦ ℓ (fRed w.1) w.2) P)
    (hFull : Integrable (fun w ↦ ℓ (fFull w.1) w.2) P) :
    tsiInfluenceFunction ℓ fFull fRed P z =
      (ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) -
        (expectedLoss ℓ fRed P - expectedLoss ℓ fFull P) := by
  rw [tsiInfluenceFunction, lossGateauxDeriv_eq ℓ fRed P z hRed,
    lossGateauxDeriv_eq ℓ fFull P z hFull]
  ring

/-- The population TSI influence function has mean zero under any probability measure `P` for
which both losses are integrable. -/
theorem integral_tsiInfluenceFunction_eq_zero [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    (hRed : Integrable (fun w ↦ ℓ (fRed w.1) w.2) P)
    (hFull : Integrable (fun w ↦ ℓ (fFull w.1) w.2) P) :
    ∫ z, tsiInfluenceFunction ℓ fFull fRed P z ∂P = 0 := by
  have hDiff : Integrable (fun z : α × ℝ ↦ ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) P :=
    hRed.sub hFull
  have hfun : (fun z ↦ tsiInfluenceFunction ℓ fFull fRed P z) =
      fun z ↦ (ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) -
        (expectedLoss ℓ fRed P - expectedLoss ℓ fFull P) :=
    funext fun z ↦ tsiInfluenceFunction_eq ℓ fFull fRed P z hRed hFull
  rw [hfun, integral_sub hDiff (integrable_const _), integral_sub hRed hFull, integral_const]
  simp [expectedLoss]

/-- The expected squared TSI influence function equals the population variance of the pointwise
loss difference `ℓ (fRed x) y - ℓ (fFull x) y`. -/
theorem integral_tsiInfluenceFunction_sq_eq_variance [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (P : Measure (α × ℝ))
    (hRed : Integrable (fun w ↦ ℓ (fRed w.1) w.2) P)
    (hFull : Integrable (fun w ↦ ℓ (fFull w.1) w.2) P) :
    ∫ z, tsiInfluenceFunction ℓ fFull fRed P z ^ 2 ∂P =
      variance (fun z : α × ℝ ↦ ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) P := by
  have hDiff : Integrable (fun z : α × ℝ ↦ ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) P :=
    hRed.sub hFull
  have hInt : ∫ z, (ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) ∂P =
      expectedLoss ℓ fRed P - expectedLoss ℓ fFull P := by
    rw [integral_sub hRed hFull, expectedLoss, expectedLoss]
  have hfun : (fun z ↦ tsiInfluenceFunction ℓ fFull fRed P z ^ 2) =
      fun z ↦ ((ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) -
        ∫ w, (ℓ (fRed w.1) w.2 - ℓ (fFull w.1) w.2) ∂P) ^ 2 := by
    ext z
    rw [tsiInfluenceFunction_eq ℓ fFull fRed P z hRed hFull, hInt]
  rw [hfun, variance_eq_integral hDiff.aemeasurable]

/-- Under a probability measure `P` making both losses integrable, the variance of the TSI
influence function equals its second moment `∫ z, φ(z) ^ 2 ∂P`. -/
theorem variance_tsiInfluenceFunction_eq_integral_sq [MeasurableSingletonClass α]
    (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (P : Measure (α × ℝ)) [IsProbabilityMeasure P]
    (hRed : Integrable (fun w ↦ ℓ (fRed w.1) w.2) P)
    (hFull : Integrable (fun w ↦ ℓ (fFull w.1) w.2) P) :
    variance (tsiInfluenceFunction ℓ fFull fRed P) P =
      ∫ z, tsiInfluenceFunction ℓ fFull fRed P z ^ 2 ∂P := by
  have hAE : AEMeasurable (tsiInfluenceFunction ℓ fFull fRed P) P := by
    have hfun : tsiInfluenceFunction ℓ fFull fRed P =
        fun z ↦ (ℓ (fRed z.1) z.2 - ℓ (fFull z.1) z.2) -
          (expectedLoss ℓ fRed P - expectedLoss ℓ fFull P) :=
      funext fun z ↦ tsiInfluenceFunction_eq ℓ fFull fRed P z hRed hFull
    rw [hfun]
    exact (hRed.sub hFull).aemeasurable.sub_const _
  exact variance_of_integral_eq_zero hAE
    (integral_tsiInfluenceFunction_eq_zero ℓ fFull fRed P hRed hFull)

/-- Plug-in influence-function variance estimator on a sample `z : Fin n → α × ℝ`:
`n⁻¹ * ∑ i, (tsiInfluenceFunction ℓ fFull fRed (empiricalFiniteMeasure z) (z i)) ^ 2`. -/
noncomputable def pluginInfluenceVar {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ)
    (z : Fin n → α × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    tsiInfluenceFunction ℓ fFull fRed
      (TauCeti.Probability.empiricalFiniteMeasure z : Measure (α × ℝ)) (z i) ^ 2

/-- Unfolding identity for `pluginInfluenceVar`. -/
theorem pluginInfluenceVar_def {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ)
    (z : Fin n → α × ℝ) :
    pluginInfluenceVar ℓ fFull fRed z =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        tsiInfluenceFunction ℓ fFull fRed
          (TauCeti.Probability.empiricalFiniteMeasure z : Measure (α × ℝ)) (z i) ^ 2 :=
  rfl

end GateauxAndMSE

/-! ### 3. Plug-in influence-function variance vs. empirical variance -/

section PluginMSE

variable {α : Type*} [MeasurableSpace α]

/-- Exact identity between the plug-in influence-function variance estimator and
`ProbabilityTheory.sampleVariance` of pointwise loss differences, for every loss `ℓ`, predictors
`fFull, fRed`, and sample `z : Fin n → α × ℝ`. -/
theorem pluginInfluenceVar_eq_sampleVariance [MeasurableSingletonClass α] {n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (z : Fin n → α × ℝ) :
    pluginInfluenceVar ℓ fFull fRed z =
      ProbabilityTheory.sampleVariance
        (fun i ↦ ℓ (fRed (z i).1) (z i).2 - ℓ (fFull (z i).1) (z i).2) := by
  rw [pluginInfluenceVar, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_def, ProbabilityTheory.sampleMean_def]
  simp only [Fintype.card_fin, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsiInfluenceFunction, lossGateauxDeriv_empiricalFiniteMeasure,
    lossGateauxDeriv_empiricalFiniteMeasure, Finset.sum_sub_distrib, mul_sub]
  ring_nf

/-- Specialization of `pluginInfluenceVar_eq_sampleVariance` to the quadratic/MSE loss
`fun pred y ↦ (y - pred) ^ 2`. -/
theorem pluginInfluenceVar_mse_eq_sampleVariance [MeasurableSingletonClass α] {n : ℕ}
    (fFull fRed : α → ℝ) (z : Fin n → α × ℝ) :
    pluginInfluenceVar (fun pred y ↦ (y - pred) ^ 2) fFull fRed z =
      ProbabilityTheory.sampleVariance
        (fun i ↦ ((z i).2 - fRed (z i).1) ^ 2 - ((z i).2 - fFull (z i).1) ^ 2) :=
  pluginInfluenceVar_eq_sampleVariance (fun pred y ↦ (y - pred) ^ 2) fFull fRed z

/-- The plug-in influence-function variance equals the variance of the pointwise loss difference
under `TauCeti.Probability.empiricalFiniteMeasure z`. -/
theorem pluginInfluenceVar_eq_variance_empiricalFiniteMeasure [MeasurableSingletonClass α] {n : ℕ}
    (ℓ : ℝ → ℝ → ℝ) (fFull fRed : α → ℝ) (z : Fin n → α × ℝ) :
    pluginInfluenceVar ℓ fFull fRed z =
      variance (fun w : α × ℝ ↦ ℓ (fRed w.1) w.2 - ℓ (fFull w.1) w.2)
        (TauCeti.Probability.empiricalFiniteMeasure z : Measure (α × ℝ)) := by
  rw [← integral_tsiInfluenceFunction_sq_eq_variance ℓ fFull fRed
      (TauCeti.Probability.empiricalFiniteMeasure z : Measure (α × ℝ))
      (integrable_empiricalFiniteMeasure z _) (integrable_empiricalFiniteMeasure z _),
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    pluginInfluenceVar, smul_eq_mul, Fintype.card_fin]

end PluginMSE

end Papers.arxiv_2501_17520

end
