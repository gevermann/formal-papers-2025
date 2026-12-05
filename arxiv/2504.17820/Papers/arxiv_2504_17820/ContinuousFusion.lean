module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Tomooki Yuasa, "How fake
   news can turn against its spreader", arXiv:2504.17820 (v1), https://arxiv.org/abs/2504.17820v1,
   DOI: https://doi.org/10.1371/journal.pone.0331608. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.Filtering.WonhamDrift
public import Papers.arxiv_2504_17820.Overshoot
public import Papers.arxiv_2504_17820.TwoSourceFusion
public import Papers.arxiv_2504_17820.TwoSourceReversal
public import TauCeti.Probability.Distributions.Categorical.Basic

import PaperLib.Probability.FiltrationEnlargement.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Continuous-Time Information Flow, Two-Source Brownian Fusion, and Delayed-Release Reversal

Formalizes Section *"Information flow in continuous time"* (Eqs. (15)–(18) and Figure 2) of
Dorje C. Brody and Tomooki Yuasa, *How fake news can turn against its spreader*
(`arXiv:2504.17820v1`), including:
- time-dependent signal-to-noise ratio filtering and specialization to the constant-SNR
  continuous-time Wonham filter with path-history Markov sufficiency;
- continuous-time two-source Brownian fusion, joint Gaussian noise orthogonalization, and
  path-history Bayesian sufficiency of the combined terminal observation `ξ_T`;
- continuous-time linear disinformation drift and Figure 2's delayed-release disinformation
  `f^2_t = μ (t - τ) 1_{t > τ}` with pre-release invariance and post-release reversal;
- an intended-domain continuous-time witness on `(Fin 5) × (Fin 2 → ℕ → C(unitInterval, ℝ))`.

## Main declarations

- `Papers.arxiv_2504_17820.timeDepSignalProcess`,
  `Papers.arxiv_2504_17820.timeDepSignalProcess_const_snr`,
  `Papers.arxiv_2504_17820.timeDepWonhamPosterior_const_snr`,
  `Papers.arxiv_2504_17820.condExp_indicator_timeDepSignal_eq_timeDepWonhamPosterior`,
  `Papers.arxiv_2504_17820.condExp_indicator_singleSource_continuous_eq_wonhamPosterior`,
  `Papers.arxiv_2504_17820.condExp_indicator_singleSource_history_eq_wonhamPosterior`:
  time-dependent and constant-SNR continuous-time Wonham filtering and Markov sufficiency.
- `Papers.arxiv_2504_17820.correlatedBrownian2`,
  `Papers.arxiv_2504_17820.combinedBrownianNoise`,
  `Papers.arxiv_2504_17820.combinedSignalProcess`,
  `Papers.arxiv_2504_17820.combinedSignalProcess_eq_driftSignalProcess`,
  `Papers.arxiv_2504_17820.isPreBrownianReal_combinedBrownianNoise`,
  `Papers.arxiv_2504_17820.isBrownianReal_combinedBrownianNoise`,
  `Papers.arxiv_2504_17820.indepFun_combinedBrownianNoise_pureNoiseResidual`,
  `Papers.arxiv_2504_17820.condExp_indicator_twoSource_history_eq_wonhamPosterior`,
  `Papers.arxiv_2504_17820.condExp_indicator_twoSource_history_eq_wonhamPosterior_of_proportional`
  : two-source Brownian fusion, combined Brownian noise law, residual independence, and
  path-history sufficiency.
- `Papers.arxiv_2504_17820.biasedSignalProcess`,
  `Papers.arxiv_2504_17820.combinedSignalProcess_biased`,
  `Papers.arxiv_2504_17820.combinedSignalProcess_linear_drift_shift`,
  `Papers.arxiv_2504_17820.twoSource_linear_drift_reversal`,
  `Papers.arxiv_2504_17820.delayedDisinfoDrift`,
  `Papers.arxiv_2504_17820.continuous_delayedDisinfoDrift`,
  `Papers.arxiv_2504_17820.delayedDisinfoDrift_pre_release_eq`,
  `Papers.arxiv_2504_17820.delayedDisinfoDrift_reversal`: linear disinformation drift and
  Figure 2 delayed-release reversal.
- `Papers.arxiv_2504_17820.fiveCandidate_continuous_twoSource_witness`: intended-domain
  continuous-time witness on `(Fin 5) × (Fin 2 → ℕ → C(unitInterval, ℝ))`.

## Source correspondence

- `FN_Reversal.tex` Eq. (15) & lines 433–446: `timeDepSignalProcess`.
- `FN_Reversal.tex` Eq. (16) & lines 451–470: `timeDepSignalProcess_const_snr`,
  `timeDepWonhamPosterior_const_snr`,
  `condExp_indicator_timeDepSignal_eq_timeDepWonhamPosterior`,
  `condExp_indicator_singleSource_continuous_eq_wonhamPosterior`,
  `condExp_indicator_singleSource_history_eq_wonhamPosterior`.
- `FN_Reversal.tex` Eq. (17) & lines 471–484: `correlatedBrownian2`, `combinedBrownianNoise`,
  `combinedSignalProcess`, `combinedSignalProcess_eq_driftSignalProcess`,
  `isPreBrownianReal_combinedBrownianNoise`, `isBrownianReal_combinedBrownianNoise`,
  `indepFun_combinedBrownianNoise_pureNoiseResidual`,
  `condExp_indicator_twoSource_history_eq_wonhamPosterior`.
- `FN_Reversal.tex` Eq. (18) & lines 484–496: `biasedSignalProcess`,
  `combinedSignalProcess_biased`, `combinedSignalProcess_linear_drift_shift`,
  `twoSource_linear_drift_reversal`.
- `FN_Reversal.tex` lines 502–518 (`Fig. 2`, `20.png`): `delayedDisinfoDrift`,
  `continuous_delayedDisinfoDrift`, `delayedDisinfoDrift_pre_release_eq`,
  `delayedDisinfoDrift_reversal`, `fiveCandidate_continuous_twoSource_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_17820

/-! ### 1. Time-Dependent Information Flow and Constant-SNR Wonham Filter -/

section TimeDependentFiltering

variable {Ω : Type*}

/-- Time-dependent continuous-time information process `ξ_t(ω) = X(ω) * ∫_0^t σ_s ds + ε_t(ω)`
(`FN_Reversal.tex` Eq. (15)). -/
def timeDepSignalProcess (X : Ω → ℝ) (intSigma : ℝ≥0 → ℝ) (ε : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X ω * intSigma t + ε t ω

/-- Definitional unfolding of `timeDepSignalProcess`. -/
theorem timeDepSignalProcess_def (X : Ω → ℝ) (intSigma : ℝ≥0 → ℝ) (ε : ℝ≥0 → Ω → ℝ) :
    timeDepSignalProcess X intSigma ε = fun t ω ↦ X ω * intSigma t + ε t ω := rfl

/-- Pointwise evaluation of `timeDepSignalProcess`. -/
@[simp, grind =]
theorem timeDepSignalProcess_apply (X : Ω → ℝ) (intSigma : ℝ≥0 → ℝ) (ε : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    timeDepSignalProcess X intSigma ε t ω = X ω * intSigma t + ε t ω := rfl

/-- Measurability of `timeDepSignalProcess` at time `t`. -/
theorem measurable_timeDepSignalProcess {mΩ : MeasurableSpace Ω} {X : Ω → ℝ}
    (hX : Measurable X) (intSigma : ℝ≥0 → ℝ) {ε : ℝ≥0 → Ω → ℝ}
    (hε : ∀ t, Measurable (ε t)) (t : ℝ≥0) :
    Measurable (timeDepSignalProcess X intSigma ε t) :=
  (hX.mul_const (intSigma t)).add (hε t)

/-- Specialization of `timeDepSignalProcess` to constant information flow rate `σ_t = σ`, where
`∫_0^t σ ds = σ * t`, yielding `ξ_t = σ * X * t + ε_t` (`FN_Reversal.tex` Eq. (16)). -/
theorem timeDepSignalProcess_const_snr (σ : ℝ) (X : Ω → ℝ) (ε : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    timeDepSignalProcess X (fun s ↦ σ * (s : ℝ)) ε t ω = driftSignalProcess σ X ε t ω := by
  simp only [timeDepSignalProcess_apply, driftSignalProcess_apply]
  ring

/-- When the information flow rate is constant `σ`, the sufficient statistic `J = σ * ξ` with
integrated squared rate `I = σ^2 * t` reduces `timeDepWonhamPosterior` to `wonhamPosterior`
(`FN_Reversal.tex` lines 464–469). -/
theorem timeDepWonhamPosterior_const_snr {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (σ t ξ : ℝ) (k : ι) :
    timeDepWonhamPosterior p x (σ * ξ) (σ ^ 2 * t) k = wonhamPosterior p x σ t ξ k := by
  have hw (j : ι) : timeDepWonhamWeight (x j) (σ * ξ) (σ ^ 2 * t) =
      wonhamWeight σ (x j) t ξ := by
    simp only [timeDepWonhamWeight_def, wonhamWeight_def]
    congr 1
    ring
  simp only [timeDepWonhamPosterior_def, timeDepWonhamDenom_def, wonhamPosterior_def,
    wonhamDenom_def, hw]

/-- **Time-dependent Wonham filter Bayes formula (`FN_Reversal.tex` lines 466–469)**:
for a deterministic time-varying SNR `σ_Lp ∈ L²([0, T])` with positive cumulative Fisher
information `I = ∫_0^T σ_s^2 ds > 0`, the sufficient statistic
`J = ∫_0^T σ_s dξ_s = X * I + ∫_0^T σ_s dε_s` satisfies the exact Wonham posterior formula. -/
theorem condExp_indicator_timeDepSignal_eq_timeDepWonhamPosterior
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {ε : ℝ≥0 → Ω → ℝ} (hε : IsPreBrownianReal ε P) (T : ℝ≥0)
    (σ_Lp : Lp ℝ 2 (timeMeasure T))
    (hIndep : IndepFun S (hε.wienerIntegralL2 T σ_Lp) P)
    {I : ℝ≥0} (hI : 0 < I) (hI_eq : (I : ℝ) = ∫ t, (σ_Lp t) ^ 2 ∂(timeMeasure T))
    (x : ι → ℝ) (k : ι) :
    let Wσ : Ω → ℝ := hε.wienerIntegralL2 T σ_Lp
    let J : Ω → ℝ := timeDepSignalProcess (x ∘ S) (fun _ ↦ (I : ℝ)) (fun _ ↦ Wσ) T
    HasLaw Wσ (gaussianReal 0 I) P ∧
      (P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap J inferInstance] =ᵐ[P]
        fun ω ↦ timeDepWonhamPosterior p x (J ω) (I : ℝ) k) := by
  have hJ :
      timeDepSignalProcess (x ∘ S) (fun _ ↦ (I : ℝ)) (fun _ ↦ hε.wienerIntegralL2 T σ_Lp) T =
        fun ω ↦ x (S ω) * (I : ℝ) + hε.wienerIntegralL2 T σ_Lp ω := rfl
  dsimp only
  rw [hJ]
  exact condExp_indicator_eq_timeDepWonhamPosterior hS hp hε T σ_Lp hIndep hI hI_eq x k

/-- **Constant-SNR continuous-time Wonham filter (`FN_Reversal.tex` Eq. (16))**:
for `0 < T` and Brownian noise `ε`, conditioning `1_{S = k}` on `σ(ξ_T)` gives
`wonhamPosterior p x σ T (ξ_T ω) k` almost everywhere. -/
theorem condExp_indicator_singleSource_continuous_eq_wonhamPosterior
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {T : ℝ≥0} (hT : 0 < T) {ε : ℝ≥0 → Ω → ℝ} (hε : IsPreBrownianReal ε P)
    (hε_meas : Measurable (ε T)) (hIndep : IndepFun S (ε T) P)
    (σ : ℝ) (x : ι → ℝ) (k : ι) :
    let ξ := driftSignalProcess σ (x ∘ S) ε
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (ξ T) inferInstance] =ᵐ[P]
      fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ T ω) k := by
  classical
  have hx_meas : Measurable x := by
    intro A _
    have hpre : x ⁻¹' A = ⋃ j ∈ Finset.univ.filter (fun j : ι ↦ x j ∈ A), ({j} : Set ι) := by
      ext j; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
  have hξ_meas : Measurable (driftSignalProcess σ (x ∘ S) ε T) :=
    measurable_driftSignalProcess σ (hx_meas.comp hS) (fun _ ↦ hε_meas) T
  exact condExp_indicator_eq_wonhamPosterior hS hp hT (hε.hasLaw_eval T) hIndep σ x hξ_meas k

/-- **Markov sufficiency of `ξ_T` over `{ξ_s}_{0 ≤ s ≤ T}` (`FN_Reversal.tex` lines 464–466)**:
for constant SNR `σ` and `0 < T`, conditioning `1_{S = k}` on the entire path history up to `T`
coincides almost surely with `wonhamPosterior p x σ T (ξ_T ω) k`. -/
theorem condExp_indicator_singleSource_history_eq_wonhamPosterior
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {T : ℝ≥0} (hT : 0 < T) {ε : ℝ≥0 → Ω → ℝ} (hε : IsPreBrownianReal ε P)
    (hε_meas : ∀ t, Measurable (ε t)) (hIndep : IndepFun S (fun ω t ↦ ε t ω) P)
    (σ : ℝ) (x : ι → ℝ) (k : ι) :
    let ξ := driftSignalProcess σ (x ∘ S) ε
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
        ⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ s.1) inferInstance] =ᵐ[P]
      fun ω ↦ wonhamPosterior p x σ (T : ℝ) (ξ T ω) k :=
  condExp_indicator_eq_wonhamPosterior_history hS hp hT hε hε_meas hIndep σ x k

end TimeDependentFiltering

/-! ### 2. Two-Source Continuous-Time Brownian Fusion -/

section ContinuousTwoSourceFusion

variable {Ω : Type*}

section PlanarBrownianHelpers

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma isGaussianProcess_linearComb_two {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (a b : ℝ) :
    IsGaussianProcess (fun (t : ℝ≥0) ω ↦ a * W 0 t ω + b * W 1 t ω) P := by
  classical
  refine hW.isGaussianProcess_uncurry.of_isGaussianProcess fun t ↦ ⟨{(0, t), (1, t)},
    { toFun x := a * x ⟨(0, t), by simp⟩ + b * x ⟨(1, t), by simp⟩
      map_add' _ _ := by simp; ring
      map_smul' _ _ := by simp; ring },
    fun _ ↦ by simp⟩

private lemma integral_linearComb_two {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (a b : ℝ) (t : ℝ≥0) :
    P[fun ω ↦ a * W 0 t ω + b * W 1 t ω] = 0 := by
  have := hW.isProbabilityMeasure
  exact integral_linearComb ((hW.coord 0).integrable_eval t) ((hW.coord 1).integrable_eval t)
    ((hW.coord 0).integral_eval t) ((hW.coord 1).integral_eval t) a b

private lemma cov_linearComb_two {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (a₁ b₁ a₂ b₂ : ℝ) (s t : ℝ≥0) :
    cov[fun ω ↦ a₁ * W 0 s ω + b₁ * W 1 s ω,
        fun ω ↦ a₂ * W 0 t ω + b₂ * W 1 t ω; P] =
      (a₁ * a₂ + b₁ * b₂) * min (s : ℝ) (t : ℝ) := by
  have := hW.isProbabilityMeasure
  have h0s : MemLp (W 0 s) 2 P :=
    ((hW.coord 0).hasLaw_eval s).memLp (memLp_id_gaussianReal 2)
  have h1s : MemLp (W 1 s) 2 P :=
    ((hW.coord 1).hasLaw_eval s).memLp (memLp_id_gaussianReal 2)
  have h0t : MemLp (W 0 t) 2 P :=
    ((hW.coord 0).hasLaw_eval t).memLp (memLp_id_gaussianReal 2)
  have h1t : MemLp (W 1 t) 2 P :=
    ((hW.coord 1).hasLaw_eval t).memLp (memLp_id_gaussianReal 2)
  have hadd1 := covariance_add_left (h0s.const_mul a₁) (h1s.const_mul b₁)
    ((h0t.const_mul a₂).add (h1t.const_mul b₂))
  have hadd2 : ∀ (Z : Ω → ℝ), MemLp Z 2 P →
      cov[Z, (fun ω ↦ a₂ * W 0 t ω) + (fun ω ↦ b₂ * W 1 t ω); P] =
        a₂ * cov[Z, W 0 t; P] + b₂ * cov[Z, W 1 t; P] := by
    intro Z hZ
    rw [covariance_add_right hZ (h0t.const_mul a₂) (h1t.const_mul b₂),
      covariance_const_mul_right, covariance_const_mul_right]
  change cov[(fun ω ↦ a₁ * W 0 s ω) + (fun ω ↦ b₁ * W 1 s ω),
      (fun ω ↦ a₂ * W 0 t ω) + (fun ω ↦ b₂ * W 1 t ω); P] = _
  rw [hadd1, hadd2 _ (h0s.const_mul a₁), hadd2 _ (h1s.const_mul b₁),
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_left, covariance_const_mul_left,
    (hW.coord 0).covariance_eval, (hW.coord 1).covariance_eval,
    hW.covariance_eval_of_ne (by decide : (0 : Fin 2) ≠ 1),
    hW.covariance_eval_of_ne (by decide : (1 : Fin 2) ≠ 0), NNReal.coe_min]
  ring

private lemma isPreBrownianReal_unit_linearComb_two {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsPreBrownianReal (fun t ω ↦ a * W 0 t ω + b * W 1 t ω) P := by
  refine (isGaussianProcess_linearComb_two hW a b).isPreBrownianReal_of_covariance
    (integral_linearComb_two hW a b) fun s t hst ↦ ?_
  rw [cov_linearComb_two hW a b a b s t, ← sq, ← sq, hab, one_mul,
    min_eq_left (by exact_mod_cast hst)]

private lemma isBrownianReal_unit_linearComb_two {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsBrownianReal (fun t ω ↦ a * W 0 t ω + b * W 1 t ω) P := by
  refine ⟨isPreBrownianReal_unit_linearComb_two hW.toIsIndepPreBrownian hab, ?_⟩
  filter_upwards [hW.ae_continuous 0, hW.ae_continuous 1] with ω h0 h1
  exact (continuous_const.mul h0).add (continuous_const.mul h1)

private lemma indepFun_two_linearCombs_of_orth {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) {a₁ b₁ a₂ b₂ : ℝ} (horth : a₁ * a₂ + b₁ * b₂ = 0) :
    IndepFun (fun ω (t : ℝ≥0) ↦ a₁ * W 0 t ω + b₁ * W 1 t ω)
      (fun ω (s : ℝ≥0) ↦ a₂ * W 0 s ω + b₂ * W 1 s ω) P := by
  classical
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ a₁ * W 0 t ω + b₁ * W 1 t ω
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ a₂ * W 0 s ω + b₂ * W 1 s ω
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero ?_
    (fun t ↦ (((hW.coord 0).aemeasurable t).const_mul a₁).add
      (((hW.coord 1).aemeasurable t).const_mul b₁))
    (fun s ↦ (((hW.coord 0).aemeasurable s).const_mul a₂).add
      (((hW.coord 1).aemeasurable s).const_mul b₂))
    fun t s ↦ ?_
  · refine hW.isGaussianProcess_uncurry.of_isGaussianProcess ?_
    rintro (t | s)
    · exact ⟨{(0, t), (1, t)},
        { toFun x := a₁ * x ⟨(0, t), by simp⟩ + b₁ * x ⟨(1, t), by simp⟩
          map_add' _ _ := by simp; ring
          map_smul' _ _ := by simp; ring },
        fun _ ↦ by simp⟩
    · exact ⟨{(0, s), (1, s)},
        { toFun x := a₂ * x ⟨(0, s), by simp⟩ + b₂ * x ⟨(1, s), by simp⟩
          map_add' _ _ := by simp; ring
          map_smul' _ _ := by simp; ring },
        fun _ ↦ by simp⟩
  · rw [cov_linearComb_two hW a₁ b₁ a₂ b₂ t s, horth, zero_mul]

private lemma indepFun_left_two_linearCombs {α : Type*} [MeasurableSpace α]
    {S : Ω → α} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hIndep : IndepFun S (fun ω (i : Fin 2) (t : ℝ≥0) ↦ W i t ω) P)
    (a₁ b₁ a₂ b₂ : ℝ) :
    IndepFun S (fun ω ↦ (fun (t : ℝ≥0) ↦ a₁ * W 0 t ω + b₁ * W 1 t ω,
      fun (s : ℝ≥0) ↦ a₂ * W 0 s ω + b₂ * W 1 s ω)) P := by
  let φ : (Fin 2 → ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) := fun f ↦
    (fun t ↦ a₁ * f 0 t + b₁ * f 1 t, fun s ↦ a₂ * f 0 s + b₂ * f 1 s)
  have hφ : Measurable φ := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun t ↦ ?_
      have h0 : Measurable fun f : Fin 2 → ℝ≥0 → ℝ ↦ f 0 t :=
        (measurable_pi_apply t).comp (measurable_pi_apply (0 : Fin 2))
      have h1 : Measurable fun f : Fin 2 → ℝ≥0 → ℝ ↦ f 1 t :=
        (measurable_pi_apply t).comp (measurable_pi_apply (1 : Fin 2))
      exact (measurable_const.mul h0).add (measurable_const.mul h1)
    · refine Measurable.of_eval fun s ↦ ?_
      have h0 : Measurable fun f : Fin 2 → ℝ≥0 → ℝ ↦ f 0 s :=
        (measurable_pi_apply s).comp (measurable_pi_apply (0 : Fin 2))
      have h1 : Measurable fun f : Fin 2 → ℝ≥0 → ℝ ↦ f 1 s :=
        (measurable_pi_apply s).comp (measurable_pi_apply (1 : Fin 2))
      exact (measurable_const.mul h0).add (measurable_const.mul h1)
  exact hIndep.comp measurable_id hφ

end PlanarBrownianHelpers

/-- Correlated Brownian motion `ε²_t = ρ * W₁_t + √(1 - ρ^2) * W₂_t` built from two independent
Brownian motions `W₁`, `W₂` (`FN_Reversal.tex` lines 478–479). -/
def correlatedBrownian2 (ρ : ℝ) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ρ * W₁ t ω + Real.sqrt (1 - ρ ^ 2) * W₂ t ω

/-- Definitional unfolding of `correlatedBrownian2`. -/
theorem correlatedBrownian2_def (ρ : ℝ) (W₁ W₂ : ℝ≥0 → Ω → ℝ) :
    correlatedBrownian2 ρ W₁ W₂ = fun t ω ↦ ρ * W₁ t ω + Real.sqrt (1 - ρ ^ 2) * W₂ t ω := rfl

/-- Pointwise evaluation of `correlatedBrownian2`. -/
@[simp, grind =]
theorem correlatedBrownian2_apply (ρ : ℝ) (W₁ W₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    correlatedBrownian2 ρ W₁ W₂ t ω = ρ * W₁ t ω + Real.sqrt (1 - ρ ^ 2) * W₂ t ω := rfl

/-- Measurability of `correlatedBrownian2` at time `t`. -/
theorem measurable_correlatedBrownian2 {mΩ : MeasurableSpace Ω} (ρ : ℝ)
    {W₁ W₂ : ℝ≥0 → Ω → ℝ} (h₁ : ∀ t, Measurable (W₁ t)) (h₂ : ∀ t, Measurable (W₂ t))
    (t : ℝ≥0) :
    Measurable (correlatedBrownian2 ρ W₁ W₂ t) :=
  (measurable_const.mul (h₁ t)).add (measurable_const.mul (h₂ t))

/-- When `|ρ| ≤ 1` and `W : Fin 2 → ℝ≥0 → Ω → ℝ` is an independent pre-Brownian pair,
`correlatedBrownian2 ρ (W 0) (W 1)` is a pre-Brownian motion with cross-covariance
`cov[W 0 s, ε₂ t; P] = ρ * min s t`. -/
theorem isPreBrownianReal_correlatedBrownian2 {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsPreBrownianReal (correlatedBrownian2 ρ (W 0) (W 1)) P ∧
      ∀ s t : ℝ≥0, cov[W 0 s, correlatedBrownian2 ρ (W 0) (W 1) t; P] =
        ρ * min (s : ℝ) (t : ℝ) := by
  have hs_sq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := by
    rw [Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ])]
  have hun : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by linarith
  refine ⟨isPreBrownianReal_unit_linearComb_two hW hun, fun s t ↦ ?_⟩
  have h1 : W 0 s = fun ω ↦ (1 : ℝ) * W 0 s ω + 0 * W 1 s ω := by ext ω; simp
  rw [h1, correlatedBrownian2_def, cov_linearComb_two hW 1 0 ρ (Real.sqrt (1 - ρ ^ 2)) s t]
  ring

/-- When `|ρ| ≤ 1` and `W : Fin 2 → ℝ≥0 → Ω → ℝ` is an independent Brownian pair,
`correlatedBrownian2 ρ (W 0) (W 1)` is a standard continuous Brownian motion. -/
theorem isBrownianReal_correlatedBrownian2 {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsBrownianReal (correlatedBrownian2 ρ (W 0) (W 1)) P := by
  have hs_sq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := by
    rw [Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ])]
  exact isBrownianReal_unit_linearComb_two hW (by linarith)

/-- Combined Brownian noise process `ε_t = combinedNoise σ₁ σ₂ ρ (ε¹_t) (ε²_t)`
(`FN_Reversal.tex` lines 482–484 & Eq. (10)). -/
def combinedBrownianNoise (σ₁ σ₂ ρ : ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  combinedNoise σ₁ σ₂ ρ (ε₁ t) (ε₂ t) ω

/-- Definitional unfolding of `combinedBrownianNoise`. -/
theorem combinedBrownianNoise_def (σ₁ σ₂ ρ : ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) :
    combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂ =
      fun t ω ↦ combinedNoise σ₁ σ₂ ρ (ε₁ t) (ε₂ t) ω := rfl

/-- Pointwise evaluation of `combinedBrownianNoise`. -/
@[simp, grind =]
theorem combinedBrownianNoise_apply (σ₁ σ₂ ρ : ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂ t ω =
      combinedNoise σ₁ σ₂ ρ (ε₁ t) (ε₂ t) ω := rfl

/-- Measurability of `combinedBrownianNoise` at time `t`. -/
theorem measurable_combinedBrownianNoise {mΩ : MeasurableSpace Ω} (σ₁ σ₂ ρ : ℝ)
    {ε₁ ε₂ : ℝ≥0 → Ω → ℝ} (h₁ : ∀ t, Measurable (ε₁ t)) (h₂ : ∀ t, Measurable (ε₂ t))
    (t : ℝ≥0) :
    Measurable (combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂ t) :=
  (measurable_const.mul (h₁ t)).add (measurable_const.mul (h₂ t))

/-- Combined continuous-time information process `ξ_t = combinedChannel σ₁ σ₂ ρ (ξ¹_t) (ξ²_t)`
(`FN_Reversal.tex` lines 480–484 & Eq. (12)). -/
def combinedSignalProcess (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  combinedChannel σ₁ σ₂ ρ (ξ₁ t) (ξ₂ t) ω

/-- Definitional unfolding of `combinedSignalProcess`. -/
theorem combinedSignalProcess_def (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : ℝ≥0 → Ω → ℝ) :
    combinedSignalProcess σ₁ σ₂ ρ ξ₁ ξ₂ =
      fun t ω ↦ combinedChannel σ₁ σ₂ ρ (ξ₁ t) (ξ₂ t) ω := rfl

/-- Pointwise evaluation of `combinedSignalProcess`. -/
@[simp, grind =]
theorem combinedSignalProcess_apply (σ₁ σ₂ ρ : ℝ) (ξ₁ ξ₂ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    combinedSignalProcess σ₁ σ₂ ρ ξ₁ ξ₂ t ω =
      combinedChannel σ₁ σ₂ ρ (ξ₁ t) (ξ₂ t) ω := rfl

/-- Measurability of `combinedSignalProcess` at time `t`. -/
theorem measurable_combinedSignalProcess {mΩ : MeasurableSpace Ω} (σ₁ σ₂ ρ : ℝ)
    {ξ₁ ξ₂ : ℝ≥0 → Ω → ℝ} (h₁ : ∀ t, Measurable (ξ₁ t)) (h₂ : ∀ t, Measurable (ξ₂ t))
    (t : ℝ≥0) :
    Measurable (combinedSignalProcess σ₁ σ₂ ρ ξ₁ ξ₂ t) :=
  (measurable_const.mul (h₁ t)).add (measurable_const.mul (h₂ t))

/-- **Two-source continuous-time single-channel reduction (`FN_Reversal.tex` Eq. (17) &
lines 480–484)**: combining `ξ¹_t = σ₁ X t + ε¹_t` and `ξ²_t = σ₂ X t + ε²_t` yields
`ξ_t = σ X t + ε_t` with `σ = combinedSNR σ₁ σ₂ ρ` and
`ε_t = combinedBrownianNoise σ₁ σ₂ ρ ε¹ ε² t`. -/
theorem combinedSignalProcess_eq_driftSignalProcess {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1)
    (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) (X : Ω → ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
      (driftSignalProcess σ₂ X ε₂) t ω =
      driftSignalProcess (combinedSNR σ₁ σ₂ ρ) X
        (combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂) t ω := by
  have h1 : driftSignalProcess σ₁ X ε₁ t =
      singleChannel σ₁ (fun ω' ↦ X ω' * (t : ℝ)) (ε₁ t) := by
    ext ω'; simp [driftSignalProcess_apply, singleChannel_apply, mul_assoc]
  have h2 : driftSignalProcess σ₂ X ε₂ t =
      singleChannel σ₂ (fun ω' ↦ X ω' * (t : ℝ)) (ε₂ t) := by
    ext ω'; simp [driftSignalProcess_apply, singleChannel_apply, mul_assoc]
  rw [combinedSignalProcess_apply, h1, h2, combinedChannel_eq_singleChannel hρ hσ]
  simp [singleChannel_apply, driftSignalProcess_apply, combinedBrownianNoise_apply, mul_assoc]

private lemma combinedNoise_coeffs_unit {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) :
    let c₁ := disinfoShiftCoeff1 σ₁ σ₂ ρ
    let c₂ := disinfoShiftCoeff2 σ₁ σ₂ ρ
    (c₁ + c₂ * ρ) ^ 2 + (c₂ * Real.sqrt (1 - ρ ^ 2)) ^ 2 = 1 := by
  intro c₁ c₂
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ hσ).ne'
  have hs_sq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (one_sub_sq_pos_of_abs_lt_one hρ).le
  have hquad : σ₁ ^ 2 - 2 * ρ * σ₁ * σ₂ + σ₂ ^ 2 =
      combinedSNR σ₁ σ₂ ρ ^ 2 * (1 - ρ ^ 2) := by
    rw [combinedSNR_sq hρ]; field_simp [h1]
  have hexp : (c₁ + c₂ * ρ) ^ 2 + (c₂ * Real.sqrt (1 - ρ ^ 2)) ^ 2 =
      c₁ ^ 2 + 2 * ρ * c₁ * c₂ + c₂ ^ 2 := by
    calc (c₁ + c₂ * ρ) ^ 2 + (c₂ * Real.sqrt (1 - ρ ^ 2)) ^ 2
        = c₁ ^ 2 + 2 * ρ * c₁ * c₂ + c₂ ^ 2 * (ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2) := by ring
      _ = c₁ ^ 2 + 2 * ρ * c₁ * c₂ + c₂ ^ 2 := by rw [hs_sq]; ring
  rw [hexp]
  dsimp only [c₁, c₂]
  rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
  field_simp [h1, hs]
  linear_combination (1 - ρ ^ 2) * hquad

/-- **Combined Brownian motion theorem (`FN_Reversal.tex` lines 482–484)**:
when `|ρ| < 1`, `σ₁ ≠ 0 ∨ σ₂ ≠ 0`, `W : Fin 2 → ℝ≥0 → Ω → ℝ` is an independent pre-Brownian
pair, `ε₁ = W 0`, and `ε₂ = correlatedBrownian2 ρ (W 0) (W 1)`,
`combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂` is a standard pre-Brownian motion. -/
theorem isPreBrownianReal_combinedBrownianNoise {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) {σ₁ σ₂ ρ : ℝ}
    (hρ : |ρ| < 1) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) :
    IsPreBrownianReal
      (combinedBrownianNoise σ₁ σ₂ ρ (W 0) (correlatedBrownian2 ρ (W 0) (W 1))) P := by
  have heq : combinedBrownianNoise σ₁ σ₂ ρ (W 0) (correlatedBrownian2 ρ (W 0) (W 1)) =
      fun t ω ↦ (disinfoShiftCoeff1 σ₁ σ₂ ρ + disinfoShiftCoeff2 σ₁ σ₂ ρ * ρ) * W 0 t ω +
        (disinfoShiftCoeff2 σ₁ σ₂ ρ * Real.sqrt (1 - ρ ^ 2)) * W 1 t ω := by
    ext t ω
    simp only [combinedBrownianNoise_apply, combinedNoise_apply, correlatedBrownian2_apply]
    ring
  rw [heq]
  exact isPreBrownianReal_unit_linearComb_two hW (combinedNoise_coeffs_unit hρ hσ)

/-- Continuous-path version: when `W` is an independent Brownian motion (`IsIndepBrownian`),
`combinedBrownianNoise σ₁ σ₂ ρ (W 0) (correlatedBrownian2 ρ (W 0) (W 1))` is a standard
continuous Brownian motion (`IsBrownianReal`). -/
theorem isBrownianReal_combinedBrownianNoise {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) {σ₁ σ₂ ρ : ℝ}
    (hρ : |ρ| < 1) (hσ : σ₁ ≠ 0 ∨ σ₂ ≠ 0) :
    IsBrownianReal
      (combinedBrownianNoise σ₁ σ₂ ρ (W 0) (correlatedBrownian2 ρ (W 0) (W 1))) P := by
  have heq : combinedBrownianNoise σ₁ σ₂ ρ (W 0) (correlatedBrownian2 ρ (W 0) (W 1)) =
      fun t ω ↦ (disinfoShiftCoeff1 σ₁ σ₂ ρ + disinfoShiftCoeff2 σ₁ σ₂ ρ * ρ) * W 0 t ω +
        (disinfoShiftCoeff2 σ₁ σ₂ ρ * Real.sqrt (1 - ρ ^ 2)) * W 1 t ω := by
    ext t ω
    simp only [combinedBrownianNoise_apply, combinedNoise_apply, correlatedBrownian2_apply]
    ring
  rw [heq]
  exact isBrownianReal_unit_linearComb_two hW (combinedNoise_coeffs_unit hρ hσ)

/-- **Process independence of combined Brownian noise from pure-noise residual**:
for `|ρ| < 1`, `σ₁ ≠ 0`, and `σ₂ ≠ ρ * σ₁`, the combined Brownian process `ε` and the residual
process `δ_t = pureNoiseResidual σ₁ σ₂ ρ (ε₁ t) (ε₂ t)` are independent as stochastic processes. -/
theorem indepFun_combinedBrownianNoise_pureNoiseResidual {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁) :
    let ε₁ := W 0
    let ε₂ := correlatedBrownian2 ρ (W 0) (W 1)
    IndepFun (fun ω t ↦ combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂ t ω)
      (fun ω s ↦ pureNoiseResidual σ₁ σ₂ ρ (ε₁ s) (ε₂ s) ω) P := by
  intro ε₁ ε₂
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hs : combinedSNR σ₁ σ₂ ρ ≠ 0 := (combinedSNR_pos hρ (Or.inl hσ₁)).ne'
  have hsub : σ₂ - ρ * σ₁ ≠ 0 := sub_ne_zero.mpr hσ_nd
  have hsub' : σ₂ - σ₁ * ρ ≠ 0 := by rwa [mul_comm]
  have hs_sq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
    Real.sq_sqrt (one_sub_sq_pos_of_abs_lt_one hρ).le
  let c₁ := disinfoShiftCoeff1 σ₁ σ₂ ρ
  let c₂ := disinfoShiftCoeff2 σ₁ σ₂ ρ
  let r₁ := σ₂ / (σ₁ * (σ₂ - ρ * σ₁))
  let r₂ := -(1 / (σ₂ - ρ * σ₁))
  have hε_eq : (fun ω t ↦ combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂ t ω) =
      fun ω t ↦ (c₁ + c₂ * ρ) * W 0 t ω + (c₂ * Real.sqrt (1 - ρ ^ 2)) * W 1 t ω := by
    ext ω t
    simp only [combinedBrownianNoise_apply, combinedNoise_apply, ε₁, ε₂,
      correlatedBrownian2_apply, c₁, c₂]
    ring
  have hδ_eq : (fun ω s ↦ pureNoiseResidual σ₁ σ₂ ρ (ε₁ s) (ε₂ s) ω) =
      fun ω s ↦ (r₁ + r₂ * ρ) * W 0 s ω + (r₂ * Real.sqrt (1 - ρ ^ 2)) * W 1 s ω := by
    ext ω s
    rw [pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd]
    simp only [ε₁, ε₂, correlatedBrownian2_apply, r₁, r₂]
    ring
  have horth : (c₁ + c₂ * ρ) * (r₁ + r₂ * ρ) +
      (c₂ * Real.sqrt (1 - ρ ^ 2)) * (r₂ * Real.sqrt (1 - ρ ^ 2)) = 0 := by
    have hexp : (c₁ + c₂ * ρ) * (r₁ + r₂ * ρ) +
        (c₂ * Real.sqrt (1 - ρ ^ 2)) * (r₂ * Real.sqrt (1 - ρ ^ 2)) =
        c₁ * r₁ + (c₁ * r₂ + c₂ * r₁) * ρ + c₂ * r₂ := by
      calc (c₁ + c₂ * ρ) * (r₁ + r₂ * ρ) +
            (c₂ * Real.sqrt (1 - ρ ^ 2)) * (r₂ * Real.sqrt (1 - ρ ^ 2))
          = c₁ * r₁ + (c₁ * r₂ + c₂ * r₁) * ρ +
              c₂ * r₂ * (ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2) := by ring
        _ = c₁ * r₁ + (c₁ * r₂ + c₂ * r₁) * ρ + c₂ * r₂ := by rw [hs_sq]; ring
    rw [hexp]
    dsimp only [c₁, c₂, r₁, r₂]
    rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def]
    field_simp [h1, hs, hσ₁, hsub, hsub']
    ring
  rw [hε_eq, hδ_eq]
  exact indepFun_two_linearCombs_of_orth hW horth

/-- **Two-source continuous-time path-history sufficiency (`FN_Reversal.tex` lines 478–484)**:
when `|ρ| < 1`, `σ₁ ≠ 0`, `σ₂ ≠ ρ * σ₁`, and `0 < T`, conditioning `1_{S = k}` on the entire
joint observation history `⨆ s ≤ T, σ(ξ¹_s, ξ²_s)` reduces almost surely to the single-source
Wonham posterior `wonhamPosterior p x (combinedSNR σ₁ σ₂ ρ) T (ξ_T ω) k`. -/
theorem condExp_indicator_twoSource_history_eq_wonhamPosterior
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {T : ℝ≥0} (hT : 0 < T) {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hW_meas : ∀ i t, Measurable (W i t))
    (hIndep : IndepFun S (fun ω (i : Fin 2) t ↦ W i t ω) P)
    {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : σ₁ ≠ 0) (hσ_nd : σ₂ ≠ ρ * σ₁)
    (x : ι → ℝ) (k : ι) :
    let ε₁ := W 0
    let ε₂ := correlatedBrownian2 ρ (W 0) (W 1)
    let ξ₁ := driftSignalProcess σ₁ (x ∘ S) ε₁
    let ξ₂ := driftSignalProcess σ₂ (x ∘ S) ε₂
    let ξ := combinedSignalProcess σ₁ σ₂ ρ ξ₁ ξ₂
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
        ⨆ s : {s : ℝ≥0 // s ≤ T},
          MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance] =ᵐ[P]
      fun ω ↦ wonhamPosterior p x (combinedSNR σ₁ σ₂ ρ) (T : ℝ) (ξ T ω) k := by
  classical
  intro ε₁ ε₂ ξ₁ ξ₂ ξ
  let ε := combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂
  let δ : ℝ≥0 → Ω → ℝ := fun s ↦ pureNoiseResidual σ₁ σ₂ ρ (ε₁ s) (ε₂ s)
  let σ := combinedSNR σ₁ σ₂ ρ
  let ξ' := driftSignalProcess σ (x ∘ S) ε
  have hx_meas : Measurable x := by
    intro A _
    have hpre : x ⁻¹' A = ⋃ j ∈ Finset.univ.filter (fun j : ι ↦ x j ∈ A), ({j} : Set ι) := by
      ext j; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
  have hxS_meas : Measurable (x ∘ S) := hx_meas.comp hS
  have hε₁_meas : ∀ s, Measurable (ε₁ s) := fun s ↦ hW_meas 0 s
  have hε₂_meas : ∀ s, Measurable (ε₂ s) :=
    fun s ↦ measurable_correlatedBrownian2 ρ (hW_meas 0) (hW_meas 1) s
  have hε_meas : ∀ s, Measurable (ε s) :=
    fun s ↦ measurable_combinedBrownianNoise σ₁ σ₂ ρ hε₁_meas hε₂_meas s
  have hδ_meas : ∀ s, Measurable (δ s) := by
    intro s
    have heq : δ s = fun ω ↦ (σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) * ε₁ s ω +
        (-(1 / (σ₂ - ρ * σ₁))) * ε₂ s ω :=
      funext (pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd (ε₁ s) (ε₂ s))
    rw [heq]; fun_prop
  have hε_proc_meas : @Measurable Ω (ℝ≥0 → ℝ) mΩ _ (fun ω t ↦ ε t ω) :=
    Measurable.of_eval hε_meas
  have hδ_proc_meas : @Measurable Ω (ℝ≥0 → ℝ) mΩ _ (fun ω s ↦ δ s ω) :=
    Measurable.of_eval hδ_meas
  have hξ_eq : ξ = ξ' := by
    ext s ω
    exact combinedSignalProcess_eq_driftSignalProcess hρ (Or.inl hσ₁) (x ∘ S) ε₁ ε₂ s ω
  have hξ'_meas : ∀ s, Measurable (ξ' s) :=
    fun s ↦ measurable_driftSignalProcess σ hxS_meas hε_meas s
  have hδ_res : ∀ s, pureNoiseResidual σ₁ σ₂ ρ (ξ₁ s) (ξ₂ s) = δ s := by
    intro s
    ext ω
    have h1 : ξ₁ s = singleChannel σ₁ (fun ω' ↦ (x ∘ S) ω' * (s : ℝ)) (ε₁ s) := by
      ext ω'; simp [ξ₁, driftSignalProcess_apply, singleChannel_apply, mul_assoc]
    have h2 : ξ₂ s = singleChannel σ₂ (fun ω' ↦ (x ∘ S) ω' * (s : ℝ)) (ε₂ s) := by
      ext ω'; simp [ξ₂, driftSignalProcess_apply, singleChannel_apply, mul_assoc]
    rw [h1, h2]
    exact pureNoiseResidual_eq_noise hρ hσ₁ hσ_nd _ (ε₁ s) (ε₂ s) ω
  have hε_δ : IndepFun (fun ω t ↦ ε t ω) (fun ω s ↦ δ s ω) P :=
    indepFun_combinedBrownianNoise_pureNoiseResidual hW hρ hσ₁ hσ_nd
  have hS_εδ : IndepFun S (fun ω ↦ (fun t ↦ ε t ω, fun s ↦ δ s ω)) P := by
    have hpair_eq : (fun ω ↦ (fun t ↦ ε t ω, fun s ↦ δ s ω)) =
        fun ω ↦ (fun t ↦
          (disinfoShiftCoeff1 σ₁ σ₂ ρ + disinfoShiftCoeff2 σ₁ σ₂ ρ * ρ) * W 0 t ω +
            (disinfoShiftCoeff2 σ₁ σ₂ ρ * Real.sqrt (1 - ρ ^ 2)) * W 1 t ω,
          fun s ↦
            ((σ₂ / (σ₁ * (σ₂ - ρ * σ₁))) + (-(1 / (σ₂ - ρ * σ₁))) * ρ) * W 0 s ω +
              ((-(1 / (σ₂ - ρ * σ₁))) * Real.sqrt (1 - ρ ^ 2)) * W 1 s ω) := by
      ext ω t
      · simp only [ε, combinedBrownianNoise_apply, combinedNoise_apply, ε₁, ε₂,
          correlatedBrownian2_apply]
        ring
      · dsimp only [δ]
        rw [pureNoiseResidual_eq_matrix_row hρ hσ₁ hσ_nd]
        simp only [ε₁, ε₂, correlatedBrownian2_apply]
        ring
    rw [hpair_eq]
    exact indepFun_left_two_linearCombs hIndep _ _ _ _
  have hε_le : MeasurableSpace.comap (fun ω t ↦ ε t ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (fun t ↦ ε t ω, fun s ↦ δ s ω)) inferInstance := by
    rw [show (fun ω t ↦ ε t ω) = Prod.fst ∘
      (fun ω ↦ (fun t ↦ ε t ω, fun s ↦ δ s ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hδ_le : MeasurableSpace.comap (fun ω s ↦ δ s ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (fun t ↦ ε t ω, fun s ↦ δ s ω)) inferInstance := by
    rw [show (fun ω s ↦ δ s ω) = Prod.snd ∘
      (fun ω ↦ (fun t ↦ ε t ω, fun s ↦ δ s ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hInd_sup : Indep
      (MeasurableSpace.comap (fun ω t ↦ ε t ω) inferInstance ⊔
        MeasurableSpace.comap S inferInstance)
      (MeasurableSpace.comap (fun ω s ↦ δ s ω) inferInstance) P := by
    refine Indep.sup_left ((IndepFun_iff_Indep _ _ P).mp hε_δ) ?_
      hε_proc_meas.comap_le hS.comap_le hδ_proc_meas.comap_le
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hS_εδ)
      (sup_le hε_le hδ_le)
  have hmHistPair :
      (⨆ s : {s : ℝ≥0 // s ≤ T},
        MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance) =
        (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ' s.1) inferInstance) ⊔
          (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (δ s.1) inferInstance) := by
    have hterm (s : {s : ℝ≥0 // s ≤ T}) :
        MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance =
          MeasurableSpace.comap (ξ' s.1) inferInstance ⊔
            MeasurableSpace.comap (δ s.1) inferInstance := by
      rw [measurableSpace_comap_pair_eq_comap_combined_pureNoise hρ hσ₁ hσ_nd (ξ₁ s.1) (ξ₂ s.1),
        show (inferInstance : MeasurableSpace (ℝ × ℝ)) =
          MeasurableSpace.prod inferInstance inferInstance from rfl,
        MeasurableSpace.comap_prodMk, hδ_res s.1]
      change MeasurableSpace.comap (ξ s.1) inferInstance ⊔
          MeasurableSpace.comap (δ s.1) inferInstance = _
      rw [hξ_eq]
    simp_rw [hterm, iSup_sup_eq]
  have hmHistComb_le :
      (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ' s.1) inferInstance) ≤
        MeasurableSpace.comap (fun ω t ↦ ε t ω) inferInstance ⊔
          MeasurableSpace.comap S inferInstance := by
    refine iSup_le fun s ↦ ?_
    have hcomp : ξ' s.1 = (fun p : (ℝ≥0 → ℝ) × ι ↦ σ * x p.2 * (s.1 : ℝ) + p.1 s.1) ∘
        fun ω ↦ (fun t ↦ ε t ω, S ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    have hm : Measurable (fun p : (ℝ≥0 → ℝ) × ι ↦ σ * x p.2 * (s.1 : ℝ) + p.1 s.1) :=
      (((measurable_const.mul (hx_meas.comp measurable_snd)).mul_const _).add
        ((measurable_pi_apply s.1).comp measurable_fst))
    refine (MeasurableSpace.comap_mono hm.comap_le).trans ?_
    rw [show (Prod.instMeasurableSpace : MeasurableSpace ((ℝ≥0 → ℝ) × ι)) =
      MeasurableSpace.prod inferInstance inferInstance from rfl,
      MeasurableSpace.comap_prodMk]
  have hmHistRes_le :
      (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (δ s.1) inferInstance) ≤
        MeasurableSpace.comap (fun ω s ↦ δ s ω) inferInstance := by
    refine iSup_le fun s ↦ ?_
    rw [show δ s.1 = (Function.eval s.1) ∘ (fun ω r ↦ δ r ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply s.1).comap_le
  have hind_le_S :
      MeasurableSpace.comap ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) inferInstance ≤
        MeasurableSpace.comap S inferInstance := by
    have hm : Measurable (({k} : Set ι).indicator fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator (measurableSet_singleton k)
    have heq : (S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) =
        (({k} : Set ι).indicator fun _ ↦ (1 : ℝ)) ∘ S := by
      ext ω; by_cases hω : S ω = k <;> simp [hω]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  have hInd_final : Indep
      ((⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ' s.1) inferInstance) ⊔
        MeasurableSpace.comap ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) inferInstance)
      (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (δ s.1) inferInstance) P :=
    indep_of_indep_of_le hInd_sup (sup_le hmHistComb_le (hind_le_S.trans le_sup_right))
      hmHistRes_le
  have hS_ind_ε : IndepFun S (fun ω t ↦ ε t ω) P :=
    hS_εδ.comp measurable_id measurable_fst
  have hε_pre : IsPreBrownianReal ε P :=
    isPreBrownianReal_combinedBrownianNoise hW hρ (Or.inl hσ₁)
  have hsingle := condExp_indicator_eq_wonhamPosterior_history hS hp hT hε_pre hε_meas
    hS_ind_ε σ x k
  rw [hmHistPair]
  refine (MeasureTheory.condExp_sup_eq_of_indep hInd_final le_sup_left
    (sup_le (iSup_le fun s ↦ (hξ'_meas s.1).comap_le) (hind_le_S.trans hS.comap_le))
    (iSup_le fun s ↦ (hδ_meas s.1).comap_le)
    ((comap_measurable ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)))).mono
      (le_sup_right : _ ≤
        (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ' s.1) inferInstance) ⊔ _)
      le_rfl).stronglyMeasurable
    ((integrable_const (1 : ℝ)).indicator ((measurableSet_singleton k).preimage hS))).trans ?_
  filter_upwards [hsingle] with ω hω
  rw [hω, hξ_eq]

/-- **Proportional-boundary continuous-time path-history sufficiency (`σ₂ = ρ * σ₁`, `0 < σ₁`)**:
when source 2 has SNR `σ₂ = ρ * σ₁` (`0 < σ₁`, `|ρ| < 1`), the auxiliary process `auxChannel` is
pure noise `W 1`, and conditioning `1_{S = k}` on `⨆ s ≤ T, σ(ξ¹_s, ξ²_s)` collapses to
`wonhamPosterior p x (combinedSNR σ₁ (ρ * σ₁) ρ) T (ξ_T ω) k`. -/
theorem condExp_indicator_twoSource_history_eq_wonhamPosterior_of_proportional
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ι → ℝ} {S : Ω → ι} (hS : Measurable S) (hp : ∀ j, P.real (S ⁻¹' {j}) = p j)
    {T : ℝ≥0} (hT : 0 < T) {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P)
    (hW_meas : ∀ i t, Measurable (W i t))
    (hIndep : IndepFun S (fun ω (i : Fin 2) t ↦ W i t ω) P)
    {σ₁ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁) (x : ι → ℝ) (k : ι) :
    let ε₁ := W 0
    let ε₂ := correlatedBrownian2 ρ (W 0) (W 1)
    let ξ₁ := driftSignalProcess σ₁ (x ∘ S) ε₁
    let ξ₂ := driftSignalProcess (ρ * σ₁) (x ∘ S) ε₂
    let ξ := combinedSignalProcess σ₁ (ρ * σ₁) ρ ξ₁ ξ₂
    P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
        ⨆ s : {s : ℝ≥0 // s ≤ T},
          MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance] =ᵐ[P]
      fun ω ↦ wonhamPosterior p x (combinedSNR σ₁ (ρ * σ₁) ρ) (T : ℝ) (ξ T ω) k := by
  classical
  intro ε₁ ε₂ ξ₁ ξ₂ ξ
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) :=
    Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hρ)
  have hx_meas : Measurable x := by
    intro A _
    have hpre : x ⁻¹' A = ⋃ j ∈ Finset.univ.filter (fun j : ι ↦ x j ∈ A), ({j} : Set ι) := by
      ext j; simp
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_singleton j
  have hxS_meas : Measurable (x ∘ S) := hx_meas.comp hS
  have hW0_proc_meas : @Measurable Ω (ℝ≥0 → ℝ) mΩ _ (fun ω t ↦ W 0 t ω) :=
    Measurable.of_eval (hW_meas 0)
  have hW1_proc_meas : @Measurable Ω (ℝ≥0 → ℝ) mΩ _ (fun ω s ↦ W 1 s ω) :=
    Measurable.of_eval (hW_meas 1)
  have hξ_eq : ξ = ξ₁ := by
    ext s ω
    exact combinedChannel_eq_left_of_proportional hσ₁ hρ (ξ₁ s) (ξ₂ s) ω
  have haux_eq : ∀ s, auxChannel ρ (ξ₁ s) (ξ₂ s) = W 1 s := by
    intro s
    ext ω
    have h1 : ξ₁ s = singleChannel σ₁ (fun ω' ↦ (x ∘ S) ω' * (s : ℝ)) (ε₁ s) := by
      ext ω'; simp [ξ₁, driftSignalProcess_apply, singleChannel_apply, mul_assoc]
    have h2 : ξ₂ s = singleChannel (ρ * σ₁) (fun ω' ↦ (x ∘ S) ω' * (s : ℝ)) (ε₂ s) := by
      ext ω'; simp [ξ₂, driftSignalProcess_apply, singleChannel_apply, mul_assoc]
    rw [h1, h2, auxChannel_eq_auxNoise_of_proportional]
    simp only [auxNoise_apply, ε₁, ε₂, correlatedBrownian2_apply]
    field_simp [hs_pos.ne']
    ring
  have hW0_W1 : IndepFun (fun ω t ↦ W 0 t ω) (fun ω s ↦ W 1 s ω) P :=
    hW.iIndepFun.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hS_W01 : IndepFun S (fun ω ↦ (fun t ↦ W 0 t ω, fun s ↦ W 1 s ω)) P := by
    have hpair_eq : (fun ω ↦ (fun t ↦ W 0 t ω, fun s ↦ W 1 s ω)) =
        fun ω ↦ (fun t ↦ (1 : ℝ) * W 0 t ω + 0 * W 1 t ω,
          fun s ↦ (0 : ℝ) * W 0 s ω + 1 * W 1 s ω) := by
      ext ω t <;> simp
    rw [hpair_eq]
    exact indepFun_left_two_linearCombs hIndep 1 0 0 1
  have hW0_le : MeasurableSpace.comap (fun ω t ↦ W 0 t ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (fun t ↦ W 0 t ω, fun s ↦ W 1 s ω)) inferInstance := by
    rw [show (fun ω t ↦ W 0 t ω) = Prod.fst ∘
      (fun ω ↦ (fun t ↦ W 0 t ω, fun s ↦ W 1 s ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hW1_le : MeasurableSpace.comap (fun ω s ↦ W 1 s ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (fun t ↦ W 0 t ω, fun s ↦ W 1 s ω)) inferInstance := by
    rw [show (fun ω s ↦ W 1 s ω) = Prod.snd ∘
      (fun ω ↦ (fun t ↦ W 0 t ω, fun s ↦ W 1 s ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hInd_sup : Indep
      (MeasurableSpace.comap (fun ω t ↦ W 0 t ω) inferInstance ⊔
        MeasurableSpace.comap S inferInstance)
      (MeasurableSpace.comap (fun ω s ↦ W 1 s ω) inferInstance) P := by
    refine Indep.sup_left ((IndepFun_iff_Indep _ _ P).mp hW0_W1) ?_
      hW0_proc_meas.comap_le hS.comap_le hW1_proc_meas.comap_le
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ P).mp hS_W01)
      (sup_le hW0_le hW1_le)
  have hmHistPair :
      (⨆ s : {s : ℝ≥0 // s ≤ T},
        MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance) =
        (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ₁ s.1) inferInstance) ⊔
          (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (W 1 s.1) inferInstance) := by
    have hterm (s : {s : ℝ≥0 // s ≤ T}) :
        MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance =
          MeasurableSpace.comap (ξ₁ s.1) inferInstance ⊔
            MeasurableSpace.comap (W 1 s.1) inferInstance := by
      rw [measurableSpace_comap_pair_eq_comap_auxChannel hρ (ξ₁ s.1) (ξ₂ s.1),
        show (inferInstance : MeasurableSpace (ℝ × ℝ)) =
          MeasurableSpace.prod inferInstance inferInstance from rfl,
        MeasurableSpace.comap_prodMk, haux_eq s.1]
    simp_rw [hterm, iSup_sup_eq]
  have hmHist1_le :
      (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ₁ s.1) inferInstance) ≤
        MeasurableSpace.comap (fun ω t ↦ W 0 t ω) inferInstance ⊔
          MeasurableSpace.comap S inferInstance := by
    refine iSup_le fun s ↦ ?_
    have hcomp : ξ₁ s.1 = (fun p : (ℝ≥0 → ℝ) × ι ↦ σ₁ * x p.2 * (s.1 : ℝ) + p.1 s.1) ∘
        fun ω ↦ (fun t ↦ W 0 t ω, S ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    have hm : Measurable (fun p : (ℝ≥0 → ℝ) × ι ↦ σ₁ * x p.2 * (s.1 : ℝ) + p.1 s.1) :=
      (((measurable_const.mul (hx_meas.comp measurable_snd)).mul_const _).add
        ((measurable_pi_apply s.1).comp measurable_fst))
    refine (MeasurableSpace.comap_mono hm.comap_le).trans ?_
    rw [show (Prod.instMeasurableSpace : MeasurableSpace ((ℝ≥0 → ℝ) × ι)) =
      MeasurableSpace.prod inferInstance inferInstance from rfl,
      MeasurableSpace.comap_prodMk]
  have hmHistW1_le :
      (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (W 1 s.1) inferInstance) ≤
        MeasurableSpace.comap (fun ω s ↦ W 1 s ω) inferInstance := by
    refine iSup_le fun s ↦ ?_
    rw [show W 1 s.1 = (Function.eval s.1) ∘ (fun ω r ↦ W 1 r ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply s.1).comap_le
  have hind_le_S :
      MeasurableSpace.comap ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) inferInstance ≤
        MeasurableSpace.comap S inferInstance := by
    have hm : Measurable (({k} : Set ι).indicator fun _ ↦ (1 : ℝ)) :=
      measurable_const.indicator (measurableSet_singleton k)
    have heq : (S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) =
        (({k} : Set ι).indicator fun _ ↦ (1 : ℝ)) ∘ S := by
      ext ω; by_cases hω : S ω = k <;> simp [hω]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  have hInd_final : Indep
      ((⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ₁ s.1) inferInstance) ⊔
        MeasurableSpace.comap ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ))) inferInstance)
      (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (W 1 s.1) inferInstance) P :=
    indep_of_indep_of_le hInd_sup (sup_le hmHist1_le (hind_le_S.trans le_sup_right))
      hmHistW1_le
  have hS_W0 : IndepFun S (fun ω t ↦ W 0 t ω) P := hS_W01.comp measurable_id measurable_fst
  have hsingle := condExp_indicator_eq_wonhamPosterior_history hS hp hT (hW.coord 0)
    (hW_meas 0) hS_W0 σ₁ x k
  rw [hmHistPair]
  refine (MeasureTheory.condExp_sup_eq_of_indep hInd_final le_sup_left
    (sup_le (iSup_le fun s ↦ (measurable_driftSignalProcess σ₁ hxS_meas (hW_meas 0) s.1).comap_le)
      (hind_le_S.trans hS.comap_le))
    (iSup_le fun s ↦ (hW_meas 1 s.1).comap_le)
    ((comap_measurable ((S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)))).mono
      (le_sup_right : _ ≤
        (⨆ s : {s : ℝ≥0 // s ≤ T}, MeasurableSpace.comap (ξ₁ s.1) inferInstance) ⊔ _)
      le_rfl).stronglyMeasurable
    ((integrable_const (1 : ℝ)).indicator ((measurableSet_singleton k).preimage hS))).trans ?_
  filter_upwards [hsingle] with ω hω
  rw [hω, hξ_eq, combinedSNR_eq_of_proportional σ₁ hρ, abs_of_pos hσ₁]

end ContinuousTwoSourceFusion

/-! ### 3. Continuous-Time Disinformation Drift and Figure 2 Delayed-Release Reversal -/

section ContinuousDisinfoAndDelayedRelease

variable {Ω : Type*}

/-- Continuous-time signal-plus-noise process with deterministic disinformation drift `f_t`:
`ξ_bias(t, ω) = σ * X(ω) * t + ε_t(ω) + f(t)` (`FN_Reversal.tex` lines 484–486). -/
def biasedSignalProcess (σ : ℝ) (X : Ω → ℝ) (ε : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  driftSignalProcess σ X ε t ω + f t

/-- Definitional unfolding of `biasedSignalProcess`. -/
theorem biasedSignalProcess_def (σ : ℝ) (X : Ω → ℝ) (ε : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ) :
    biasedSignalProcess σ X ε f = fun t ω ↦ driftSignalProcess σ X ε t ω + f t := rfl

/-- Pointwise evaluation of `biasedSignalProcess`. -/
@[simp, grind =]
theorem biasedSignalProcess_apply (σ : ℝ) (X : Ω → ℝ) (ε : ℝ≥0 → Ω → ℝ) (f : ℝ≥0 → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    biasedSignalProcess σ X ε f t ω = driftSignalProcess σ X ε t ω + f t := rfl

/-- Measurability of `biasedSignalProcess` at time `t`. -/
theorem measurable_biasedSignalProcess {mΩ : MeasurableSpace Ω} (σ : ℝ) {X : Ω → ℝ}
    (hX : Measurable X) {ε : ℝ≥0 → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    Measurable (biasedSignalProcess σ X ε f t) :=
  (measurable_driftSignalProcess σ hX hε t).add measurable_const

/-- Additive disinformation shift on the combined continuous-time process for general
time-dependent drifts `f₁, f₂ : ℝ≥0 → ℝ` (`FN_Reversal.tex` lines 484–491). -/
theorem combinedSignalProcess_biased (σ₁ σ₂ ρ : ℝ) (f₁ f₂ : ℝ≥0 → ℝ)
    (X : Ω → ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    combinedSignalProcess σ₁ σ₂ ρ (biasedSignalProcess σ₁ X ε₁ f₁)
      (biasedSignalProcess σ₂ X ε₂ f₂) t ω =
      combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
        (driftSignalProcess σ₂ X ε₂) t ω +
        (disinfoShiftCoeff1 σ₁ σ₂ ρ * f₁ t + disinfoShiftCoeff2 σ₁ σ₂ ρ * f₂ t) := by
  simp only [combinedSignalProcess_apply, combinedChannel_apply, biasedSignalProcess_apply,
    driftSignalProcess_apply]
  ring

/-- **Linear disinformation drift shift (`FN_Reversal.tex` Eq. (18))**:
when `f¹_t = μ₁ * t` and `f²_t = μ₂ * t`, the combined observation shifts by
`(disinfoShiftCoeff1 σ₁ σ₂ ρ * μ₁ + disinfoShiftCoeff2 σ₁ σ₂ ρ * μ₂) * t`. -/
theorem combinedSignalProcess_linear_drift_shift (σ₁ σ₂ ρ μ₁ μ₂ : ℝ)
    (X : Ω → ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    combinedSignalProcess σ₁ σ₂ ρ
      (biasedSignalProcess σ₁ X ε₁ (fun s ↦ μ₁ * (s : ℝ)))
      (biasedSignalProcess σ₂ X ε₂ (fun s ↦ μ₂ * (s : ℝ))) t ω =
      combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
        (driftSignalProcess σ₂ X ε₂) t ω +
        (disinfoShiftCoeff1 σ₁ σ₂ ρ * μ₁ + disinfoShiftCoeff2 σ₁ σ₂ ρ * μ₂) * (t : ℝ) := by
  rw [combinedSignalProcess_biased]
  ring

/-- **Linear disinformation drift reversal (`FN_Reversal.tex` lines 493–496)**:
for `0 < t` and `|ρ| < 1`, if `0 < σ₁` and `σ₂ < ρ * σ₁`, positive drift `μ₂ > 0` in source 2
strictly decreases the posterior mean and `π_{k_max}` while increasing `π_{k_min}` (and
conversely for `μ₂ < 0`); symmetrically, if `0 < σ₂` and `σ₁ < ρ * σ₂`, positive drift `μ₁ > 0`
in source 1 reverses in the same way. -/
theorem twoSource_linear_drift_reversal {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ j, 0 < p j) {x : ι → ℝ} {k_min k_max : ι}
    (hmin : ∀ j, x k_min ≤ x j) (hmax : ∀ j, x j ≤ x k_max) (hstrict : x k_min < x k_max)
    {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) {t : ℝ≥0} (ht : 0 < t)
    (X : Ω → ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    let σ := combinedSNR σ₁ σ₂ ρ
    let ξ := combinedSignalProcess σ₁ σ₂ ρ
      (driftSignalProcess σ₁ X ε₁) (driftSignalProcess σ₂ X ε₂) t ω
    (0 < σ₁ → σ₂ < ρ * σ₁ → ∀ μ₂ : ℝ,
      let ξ_bias₂ := combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
        (biasedSignalProcess σ₂ X ε₂ (fun s ↦ μ₂ * (s : ℝ))) t ω
      (0 < μ₂ →
        posteriorMean p x σ (t : ℝ) ξ_bias₂ < posteriorMean p x σ (t : ℝ) ξ ∧
        wonhamPosterior p x σ (t : ℝ) ξ k_min < wonhamPosterior p x σ (t : ℝ) ξ_bias₂ k_min ∧
        wonhamPosterior p x σ (t : ℝ) ξ_bias₂ k_max < wonhamPosterior p x σ (t : ℝ) ξ k_max) ∧
      (μ₂ < 0 →
        posteriorMean p x σ (t : ℝ) ξ < posteriorMean p x σ (t : ℝ) ξ_bias₂ ∧
        wonhamPosterior p x σ (t : ℝ) ξ_bias₂ k_min < wonhamPosterior p x σ (t : ℝ) ξ k_min ∧
        wonhamPosterior p x σ (t : ℝ) ξ k_max < wonhamPosterior p x σ (t : ℝ) ξ_bias₂ k_max)) ∧
    (0 < σ₂ → σ₁ < ρ * σ₂ → ∀ μ₁ : ℝ,
      let ξ_bias₁ := combinedSignalProcess σ₁ σ₂ ρ
        (biasedSignalProcess σ₁ X ε₁ (fun s ↦ μ₁ * (s : ℝ)))
        (driftSignalProcess σ₂ X ε₂) t ω
      (0 < μ₁ →
        posteriorMean p x σ (t : ℝ) ξ_bias₁ < posteriorMean p x σ (t : ℝ) ξ ∧
        wonhamPosterior p x σ (t : ℝ) ξ k_min < wonhamPosterior p x σ (t : ℝ) ξ_bias₁ k_min ∧
        wonhamPosterior p x σ (t : ℝ) ξ_bias₁ k_max < wonhamPosterior p x σ (t : ℝ) ξ k_max) ∧
      (μ₁ < 0 →
        posteriorMean p x σ (t : ℝ) ξ < posteriorMean p x σ (t : ℝ) ξ_bias₁ ∧
        wonhamPosterior p x σ (t : ℝ) ξ_bias₁ k_min < wonhamPosterior p x σ (t : ℝ) ξ k_min ∧
        wonhamPosterior p x σ (t : ℝ) ξ k_max < wonhamPosterior p x σ (t : ℝ) ξ_bias₁ k_max)) := by
  intro σ ξ
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hσ_pos : σ₁ ≠ 0 ∨ σ₂ ≠ 0 → 0 < σ := combinedSNR_pos hρ
  refine ⟨fun hσ₁ hrev μ₂ ↦ ?_, fun hσ₂ hrev μ₁ ↦ ?_⟩
  · dsimp only
    let ξ_bias₂ := combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
      (biasedSignalProcess σ₂ X ε₂ (fun s ↦ μ₂ * (s : ℝ))) t ω
    have hc2 : disinfoShiftCoeff2 σ₁ σ₂ ρ < 0 := (disinfoShiftCoeff2_neg_iff hρ hσ₁).mpr hrev
    have hshift : ξ_bias₂ = ξ + disinfoShiftCoeff2 σ₁ σ₂ ρ * (μ₂ * (t : ℝ)) := by
      have h0 : driftSignalProcess σ₁ X ε₁ =
          biasedSignalProcess σ₁ X ε₁ (fun _ ↦ 0) := by
        ext s ω'; simp [biasedSignalProcess_apply]
      dsimp only [ξ_bias₂, ξ]
      conv_lhs => rw [h0]
      rw [combinedSignalProcess_biased, mul_zero, zero_add]
    have hpos_σ : 0 < σ := hσ_pos (Or.inl hσ₁.ne')
    have hmean := strictMono_posteriorMean hp hstrict.ne hpos_σ (t : ℝ)
    have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hpos_σ (t : ℝ)
    have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hpos_σ (t : ℝ)
    refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
    · have hlt : ξ_bias₂ < ξ := by
        rw [hshift]; nlinarith [mul_pos hμ ht_pos]
      exact ⟨hmean hlt, hanti hlt, hmono hlt⟩
    · have hgt : ξ < ξ_bias₂ := by
        rw [hshift]; nlinarith [mul_neg_of_neg_of_pos hμ ht_pos]
      exact ⟨hmean hgt, hanti hgt, hmono hgt⟩
  · dsimp only
    let ξ_bias₁ := combinedSignalProcess σ₁ σ₂ ρ
      (biasedSignalProcess σ₁ X ε₁ (fun s ↦ μ₁ * (s : ℝ)))
      (driftSignalProcess σ₂ X ε₂) t ω
    have hc1 : disinfoShiftCoeff1 σ₁ σ₂ ρ < 0 := by
      have hsym : disinfoShiftCoeff1 σ₁ σ₂ ρ = disinfoShiftCoeff2 σ₂ σ₁ ρ := by
        rw [disinfoShiftCoeff1_def, disinfoShiftCoeff2_def, combinedSNR_symm]
      rw [hsym]
      exact (disinfoShiftCoeff2_neg_iff hρ hσ₂).mpr hrev
    have hshift : ξ_bias₁ = ξ + disinfoShiftCoeff1 σ₁ σ₂ ρ * (μ₁ * (t : ℝ)) := by
      have h0 : driftSignalProcess σ₂ X ε₂ =
          biasedSignalProcess σ₂ X ε₂ (fun _ ↦ 0) := by
        ext s ω'; simp [biasedSignalProcess_apply]
      dsimp only [ξ_bias₁, ξ]
      conv_lhs => rw [h0]
      rw [combinedSignalProcess_biased, mul_zero, add_zero]
    have hpos_σ : 0 < σ := hσ_pos (Or.inr hσ₂.ne')
    have hmean := strictMono_posteriorMean hp hstrict.ne hpos_σ (t : ℝ)
    have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hpos_σ (t : ℝ)
    have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hpos_σ (t : ℝ)
    refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
    · have hlt : ξ_bias₁ < ξ := by
        rw [hshift]; nlinarith [mul_pos hμ ht_pos]
      exact ⟨hmean hlt, hanti hlt, hmono hlt⟩
    · have hgt : ξ < ξ_bias₁ := by
        rw [hshift]; nlinarith [mul_neg_of_neg_of_pos hμ ht_pos]
      exact ⟨hmean hgt, hanti hgt, hmono hgt⟩

/-- Figure 2 delayed-release disinformation drift `f^2_t = μ (t - τ) 1_{t > τ}` released at
time `τ` (`FN_Reversal.tex` lines 506–507, `20.png`). -/
def delayedDisinfoDrift (μ : ℝ) (τ t : ℝ≥0) : ℝ :=
  if τ < t then μ * ((t : ℝ) - (τ : ℝ)) else 0

/-- Definitional unfolding of `delayedDisinfoDrift`. -/
theorem delayedDisinfoDrift_def (μ : ℝ) (τ : ℝ≥0) :
    delayedDisinfoDrift μ τ = fun t ↦ if τ < t then μ * ((t : ℝ) - (τ : ℝ)) else 0 := rfl

/-- Pointwise evaluation of `delayedDisinfoDrift`. -/
@[simp, grind =]
theorem delayedDisinfoDrift_apply (μ : ℝ) (τ t : ℝ≥0) :
    delayedDisinfoDrift μ τ t = if τ < t then μ * ((t : ℝ) - (τ : ℝ)) else 0 := rfl

/-- Prior to and at the release time (`t ≤ τ`), `delayedDisinfoDrift μ τ t` vanishes identically. -/
theorem delayedDisinfoDrift_of_le {μ : ℝ} {τ t : ℝ≥0} (ht : t ≤ τ) :
    delayedDisinfoDrift μ τ t = 0 := by
  simp [delayedDisinfoDrift_apply, not_lt.mpr ht]

/-- Strictly after the release time (`τ < t`), `delayedDisinfoDrift μ τ t = μ * (t - τ)`. -/
theorem delayedDisinfoDrift_of_lt {μ : ℝ} {τ t : ℝ≥0} (ht : τ < t) :
    delayedDisinfoDrift μ τ t = μ * ((t : ℝ) - (τ : ℝ)) := by
  simp [delayedDisinfoDrift_apply, ht]

/-- Continuity of `delayedDisinfoDrift μ τ` on `ℝ≥0` (hinge representation `μ * max 0 (t - τ)`). -/
theorem continuous_delayedDisinfoDrift (μ : ℝ) (τ : ℝ≥0) :
    Continuous (delayedDisinfoDrift μ τ) := by
  have heq : delayedDisinfoDrift μ τ = fun t : ℝ≥0 ↦ μ * max 0 ((t : ℝ) - (τ : ℝ)) := by
    ext t
    by_cases ht : τ < t
    · have hpos : (0 : ℝ) < (t : ℝ) - (τ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
      simp [delayedDisinfoDrift_apply, ht, max_eq_right hpos.le]
    · have hle : (t : ℝ) - (τ : ℝ) ≤ 0 := sub_nonpos.mpr (NNReal.coe_le_coe.mpr (not_lt.mp ht))
      simp [delayedDisinfoDrift_apply, ht, max_eq_left hle]
  rw [heq]
  fun_prop

/-- **Pre-release trajectory invariance (`FN_Reversal.tex` lines 504–507, `20.png`)**:
for all `t ≤ τ`, the combined process and all Wonham posterior shares under delayed-release
disinformation coincide identically with the unbiased trajectories (matching the identical
pre-`τ` sample paths across all three panels of Figure 2). -/
theorem delayedDisinfoDrift_pre_release_eq {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    (σ₁ σ₂ ρ μ : ℝ) (X : Ω → ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) {τ t : ℝ≥0} (ht : t ≤ τ)
    (ω : Ω) (k : ι) :
    let ξ := combinedSignalProcess σ₁ σ₂ ρ
      (driftSignalProcess σ₁ X ε₁) (driftSignalProcess σ₂ X ε₂)
    let ξ_bias := combinedSignalProcess σ₁ σ₂ ρ
      (driftSignalProcess σ₁ X ε₁) (biasedSignalProcess σ₂ X ε₂ (delayedDisinfoDrift μ τ))
    ξ_bias t ω = ξ t ω ∧
      wonhamPosterior p x (combinedSNR σ₁ σ₂ ρ) (t : ℝ) (ξ_bias t ω) k =
        wonhamPosterior p x (combinedSNR σ₁ σ₂ ρ) (t : ℝ) (ξ t ω) k := by
  have hobs :
      combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
        (biasedSignalProcess σ₂ X ε₂ (delayedDisinfoDrift μ τ)) t ω =
      combinedSignalProcess σ₁ σ₂ ρ (driftSignalProcess σ₁ X ε₁)
        (driftSignalProcess σ₂ X ε₂) t ω := by
    simp only [combinedSignalProcess_apply, combinedChannel_apply, biasedSignalProcess_apply]
    rw [delayedDisinfoDrift_of_le ht, add_zero]
  refine ⟨hobs, ?_⟩
  rw [hobs]

/-- **Figure 2 delayed-release disinformation reversal (`FN_Reversal.tex` lines 508–516,
`20.png`)**: when `|ρ| < 1`, `0 < σ₁`, and `σ₂ < ρ * σ₁`, after the release time (`τ < t`),
positive source-2 disinformation (`μ > 0`) strictly decreases the posterior mean and `π_{k_max}`
while strictly increasing `π_{k_min}` (middle panel of Fig. 2), whereas negative disinformation
(`μ < 0`) strictly increases the posterior mean and `π_{k_max}` while strictly decreasing
`π_{k_min}` (right panel of Fig. 2). -/
theorem delayedDisinfoDrift_reversal {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ j, 0 < p j) {x : ι → ℝ} {k_min k_max : ι}
    (hmin : ∀ j, x k_min ≤ x j) (hmax : ∀ j, x j ≤ x k_max) (hstrict : x k_min < x k_max)
    {σ₁ σ₂ ρ : ℝ} (hρ : |ρ| < 1) (hσ₁ : 0 < σ₁) (hrev : σ₂ < ρ * σ₁)
    {τ t : ℝ≥0} (ht : τ < t) (X : Ω → ℝ) (ε₁ ε₂ : ℝ≥0 → Ω → ℝ) (μ : ℝ) (ω : Ω) :
    let σ := combinedSNR σ₁ σ₂ ρ
    let ξ := combinedSignalProcess σ₁ σ₂ ρ
      (driftSignalProcess σ₁ X ε₁) (driftSignalProcess σ₂ X ε₂) t ω
    let ξ_bias := combinedSignalProcess σ₁ σ₂ ρ
      (driftSignalProcess σ₁ X ε₁) (biasedSignalProcess σ₂ X ε₂ (delayedDisinfoDrift μ τ)) t ω
    (0 < μ →
      posteriorMean p x σ (t : ℝ) ξ_bias < posteriorMean p x σ (t : ℝ) ξ ∧
      wonhamPosterior p x σ (t : ℝ) ξ k_min < wonhamPosterior p x σ (t : ℝ) ξ_bias k_min ∧
      wonhamPosterior p x σ (t : ℝ) ξ_bias k_max < wonhamPosterior p x σ (t : ℝ) ξ k_max) ∧
    (μ < 0 →
      posteriorMean p x σ (t : ℝ) ξ < posteriorMean p x σ (t : ℝ) ξ_bias ∧
      wonhamPosterior p x σ (t : ℝ) ξ_bias k_min < wonhamPosterior p x σ (t : ℝ) ξ k_min ∧
      wonhamPosterior p x σ (t : ℝ) ξ k_max < wonhamPosterior p x σ (t : ℝ) ξ_bias k_max) := by
  intro σ ξ ξ_bias
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (lt_of_le_of_lt bot_le ht)
  have hdt_pos : (0 : ℝ) < (t : ℝ) - (τ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  have hc2 : disinfoShiftCoeff2 σ₁ σ₂ ρ < 0 := (disinfoShiftCoeff2_neg_iff hρ hσ₁).mpr hrev
  have hpos_σ : 0 < σ := combinedSNR_pos hρ (Or.inl hσ₁.ne')
  have hmean := strictMono_posteriorMean hp hstrict.ne hpos_σ (t : ℝ)
  have hanti := strictAnti_wonhamPosterior_of_min hp hmin ⟨k_max, hstrict⟩ hpos_σ (t : ℝ)
  have hmono := strictMono_wonhamPosterior_of_max hp hmax ⟨k_min, hstrict⟩ hpos_σ (t : ℝ)
  have hshift : ξ_bias = ξ + disinfoShiftCoeff2 σ₁ σ₂ ρ * (μ * ((t : ℝ) - (τ : ℝ))) := by
    have h0 : driftSignalProcess σ₁ X ε₁ =
        biasedSignalProcess σ₁ X ε₁ (fun _ ↦ 0) := by
      ext s ω'; simp [biasedSignalProcess_apply]
    dsimp only [ξ_bias, ξ]
    conv_lhs => rw [h0]
    rw [combinedSignalProcess_biased, delayedDisinfoDrift_of_lt ht, mul_zero, zero_add]
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · have hlt : ξ_bias < ξ := by
      rw [hshift]; nlinarith [mul_pos hμ hdt_pos]
    exact ⟨hmean hlt, hanti hlt, hmono hlt⟩
  · have hgt : ξ < ξ_bias := by
      rw [hshift]; nlinarith [mul_neg_of_neg_of_pos hμ hdt_pos]
    exact ⟨hmean hgt, hanti hgt, hmono hgt⟩

end ContinuousDisinfoAndDelayedRelease

/-! ### 4. Intended-Domain Continuous-Time Witness -/

section ContinuousNonVacuityWitness

/-- **Intended-domain continuous-time witness (`FN_Reversal.tex` Eqs. (15)–(18) & Fig. 2)**:
on `(Fin 5) × (Fin 2 → ℕ → C(unitInterval, ℝ))` equipped with
`(categoricalMeasure fiveCandidateSimplex).prod (piGluedWienerMeasure (Fin 2))`, setting
`σ₁ = 2`, `σ₂ = 1 / 2`, `ρ = 1 / 2`, `τ = 1 / 2`, and `t = 1` jointly satisfies:
- standard continuous Brownian motion laws for `ε¹`, `ε²`, and the combined noise `ε`;
- independence of the five-candidate signal `S` from the planar Brownian motion `W`;
- path-history Wonham posterior sufficiency over `⨆ s ≤ 1, σ(ξ¹_s, ξ²_s)`;
- pre-release trajectory invariance on `[0, 1/2]` and post-release Figure 2 reversal at `t = 1`
  (`μ > 0` enhances `π_0` and depresses `π_4`, while `μ < 0` enhances `π_4` and depresses `π_0`). -/
theorem fiveCandidate_continuous_twoSource_witness (μ : ℝ) (k : Fin 5) :
    let Ω := (Fin 5) × (Fin 2 → ℕ → C(unitInterval, ℝ))
    let P : Measure Ω :=
      (categoricalMeasure fiveCandidateSimplex).prod (piGluedWienerMeasure (Fin 2))
    let S : Ω → Fin 5 := Prod.fst
    let W : Fin 2 → ℝ≥0 → Ω → ℝ := fun i s ω ↦ piGluedWienerProcess (Fin 2) i s ω.2
    let σ₁ : ℝ := 2
    let σ₂ : ℝ := 1 / 2
    let ρ : ℝ := 1 / 2
    let τ : ℝ≥0 := 1 / 2
    let ε₁ := W 0
    let ε₂ := correlatedBrownian2 ρ (W 0) (W 1)
    let ξ₁ := driftSignalProcess σ₁ (fiveCandidatePositions ∘ S) ε₁
    let ξ₂ := driftSignalProcess σ₂ (fiveCandidatePositions ∘ S) ε₂
    let ξ := combinedSignalProcess σ₁ σ₂ ρ ξ₁ ξ₂
    let ξ_bias := combinedSignalProcess σ₁ σ₂ ρ ξ₁
      (biasedSignalProcess σ₂ (fiveCandidatePositions ∘ S) ε₂ (delayedDisinfoDrift μ τ))
    IsProbabilityMeasure P ∧
      IsIndepBrownian W P ∧
      IsBrownianReal ε₁ P ∧
      IsBrownianReal ε₂ P ∧
      IsBrownianReal (combinedBrownianNoise σ₁ σ₂ ρ ε₁ ε₂) P ∧
      IndepFun S (fun ω (i : Fin 2) s ↦ W i s ω) P ∧
      (∀ j, P.real (S ⁻¹' {j}) = fiveCandidatePrior j) ∧
      (P[(S ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) |
          ⨆ s : {s : ℝ≥0 // s ≤ (1 : ℝ≥0)},
            MeasurableSpace.comap (fun ω ↦ (ξ₁ s.1 ω, ξ₂ s.1 ω)) inferInstance] =ᵐ[P]
        fun ω ↦ wonhamPosterior fiveCandidatePrior fiveCandidatePositions
          (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) k) ∧
      (∀ (s : ℝ≥0), s ≤ τ → ∀ ω : Ω,
        wonhamPosterior fiveCandidatePrior fiveCandidatePositions
          (combinedSNR σ₁ σ₂ ρ) (s : ℝ) (ξ_bias s ω) k =
        wonhamPosterior fiveCandidatePrior fiveCandidatePositions
          (combinedSNR σ₁ σ₂ ρ) (s : ℝ) (ξ s ω) k) ∧
      (∀ ω : Ω,
        (0 < μ →
          posteriorMean fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ_bias 1 ω) <
          posteriorMean fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) ∧
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) 0 <
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ_bias 1 ω) 0 ∧
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ_bias 1 ω) 4 <
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) 4) ∧
        (μ < 0 →
          posteriorMean fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) <
          posteriorMean fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ_bias 1 ω) ∧
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ_bias 1 ω) 0 <
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) 0 ∧
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ 1 ω) 4 <
          wonhamPosterior fiveCandidatePrior fiveCandidatePositions
            (combinedSNR σ₁ σ₂ ρ) ((1 : ℝ≥0) : ℝ) (ξ_bias 1 ω) 4)) := by
  intro Ω P S W σ₁ σ₂ ρ τ ε₁ ε₂ ξ₁ ξ₂ ξ ξ_bias
  have hP : IsProbabilityMeasure P := inferInstance
  have hmp : MeasurePreserving Prod.snd P (piGluedWienerMeasure (Fin 2)) := measurePreserving_snd
  have hW_base := isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hW_meas : ∀ (i : Fin 2) (s : ℝ≥0), Measurable (W i s) := fun i s ↦ by
    change Measurable fun ω : Ω ↦ gluedWienerProcess s (ω.2 i)
    exact (measurable_gluedWienerProcess s).comp ((measurable_pi_apply i).comp measurable_snd)
  have hW_pre : IsIndepPreBrownian W P := by
    refine ⟨hP, fun i ↦ ?_, ?_⟩
    · exact ⟨fun I ↦ ((hW_base.toIsIndepPreBrownian.coord i).hasLaw I).comp hmp.hasLaw⟩
    · have hbase_meas : ∀ i : Fin 2,
          Measurable (fun (p : Fin 2 → ℕ → C(unitInterval, ℝ)) s ↦
            piGluedWienerProcess (Fin 2) i s p) := fun i ↦
        Measurable.of_eval fun s ↦ (measurable_gluedWienerProcess s).comp (measurable_pi_apply i)
      refine (iIndepFun_iff (fun _ ↦ inferInstance)
        (fun i ω r ↦ W i r ω) P).mpr fun s f hf ↦ ?_
      classical
      let A : Fin 2 → Set (ℝ≥0 → ℝ) := fun i ↦
        if hi : i ∈ s then (hf i hi).choose else Set.univ
      have hA_meas : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦ by
        dsimp only [A]; split_ifs; exact (hf i hi).choose_spec.1
      have hA_eq : ∀ i ∈ s,
          (fun ω : Ω ↦ fun r ↦ W i r ω) ⁻¹' A i = f i := fun i hi ↦ by
        dsimp only [A]; split_ifs; exact (hf i hi).choose_spec.2
      have hset_inter : (⋂ i ∈ s, f i) =
          Prod.snd ⁻¹' (⋂ i ∈ s, (fun (p : Fin 2 → ℕ → C(unitInterval, ℝ)) r ↦
            piGluedWienerProcess (Fin 2) i r p) ⁻¹' A i) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage]
        exact ⟨fun h i hi ↦ by have h1 := h i hi; rw [← hA_eq i hi] at h1; exact h1,
          fun h i hi ↦ by rw [← hA_eq i hi]; exact h i hi⟩
      have hset_meas : MeasurableSet (⋂ i ∈ s,
          (fun (p : Fin 2 → ℕ → C(unitInterval, ℝ)) r ↦
            piGluedWienerProcess (Fin 2) i r p) ⁻¹' A i) :=
        Finset.measurableSet_biInter s fun i hi ↦ hbase_meas i (hA_meas i hi)
      dsimp only [P]
      rw [hset_inter, hmp.measure_preimage hset_meas.nullMeasurableSet,
        hW_base.toIsIndepPreBrownian.iIndepFun.meas_biInter fun i hi ↦
          ⟨A i, hA_meas i hi, rfl⟩]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← hmp.measure_preimage (hbase_meas i (hA_meas i hi)).nullMeasurableSet]
      exact congrArg P (hA_eq i hi)
  have hW : IsIndepBrownian W P := by
    refine ⟨hW_pre, fun i ↦ ?_⟩
    have hae := hmp.quasiMeasurePreserving.ae (hW_base.ae_continuous i)
    filter_upwards [hae] with ω hω
    exact hω
  have hρ : |ρ| < 1 := by norm_num [ρ]
  have hσ₁ : σ₁ ≠ 0 := by norm_num [σ₁]
  have hσ₁_pos : 0 < σ₁ := by norm_num [σ₁]
  have hrev : σ₂ < ρ * σ₁ := by norm_num [σ₁, σ₂, ρ]
  have hσ_nd : σ₂ ≠ ρ * σ₁ := hrev.ne
  have hIndep : IndepFun S (fun ω (i : Fin 2) s ↦ W i s ω) P :=
    indepFun_prod measurable_id
      (Measurable.of_eval fun i ↦ Measurable.of_eval fun s ↦
        (measurable_gluedWienerProcess s).comp (measurable_pi_apply i))
  have hp : ∀ j, P.real (S ⁻¹' {j}) = fiveCandidatePrior j := fun j ↦ by
    have hset : S ⁻¹' {j} = ({j} : Set (Fin 5)) ×ˢ Set.univ := by
      ext ⟨a, b⟩; exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
      categoricalMeasure_singleton, ENNReal.coe_toReal, fiveCandidateSimplex_weights_coe]
  have hmin : ∀ j : Fin 5, fiveCandidatePositions 0 ≤ fiveCandidatePositions j := fun j ↦
    strictMono_fiveCandidatePositions.monotone (Fin.zero_le j)
  have hmax : ∀ j : Fin 5, fiveCandidatePositions j ≤ fiveCandidatePositions 4 := fun j ↦
    strictMono_fiveCandidatePositions.monotone (Fin.le_last j)
  have hstrict : fiveCandidatePositions 0 < fiveCandidatePositions 4 :=
    strictMono_fiveCandidatePositions (by decide : (0 : Fin 5) < 4)
  have hτ1 : τ < (1 : ℝ≥0) := by norm_num [τ]
  refine ⟨hP, hW, hW.coord_isBrownianReal 0,
    isBrownianReal_correlatedBrownian2 hW hρ.le,
    isBrownianReal_combinedBrownianNoise hW hρ (Or.inl hσ₁),
    hIndep, hp,
    condExp_indicator_twoSource_history_eq_wonhamPosterior measurable_fst hp zero_lt_one
      hW_pre hW_meas hIndep hρ hσ₁ hσ_nd fiveCandidatePositions k,
    fun s hs ω ↦ (delayedDisinfoDrift_pre_release_eq fiveCandidatePrior fiveCandidatePositions
      σ₁ σ₂ ρ μ (fiveCandidatePositions ∘ S) ε₁ ε₂ hs ω k).2,
    fun ω ↦ delayedDisinfoDrift_reversal fiveCandidatePrior_pos hmin hmax hstrict
      hρ hσ₁_pos hrev hτ1 (fiveCandidatePositions ∘ S) ε₁ ε₂ μ ω⟩

end ContinuousNonVacuityWitness

end Papers.arxiv_2504_17820
