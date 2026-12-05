module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nino G. Tinio, Mokhtar Z. Alaya, Salim
   Bouzebda, "Bounds in Wasserstein Distance for Locally Stationary Functional Time Series",
   arXiv:2504.06453 (v1), https://arxiv.org/abs/2504.06453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile
public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Core Definitions, Estimators, Assumptions, and Models for Locally Stationary FTS

Core definitions, structural assumptions, Wasserstein distance bridges, Nadaraya–Watson conditional
distribution estimators, bandwidth cross-validation criteria, and functional time series models for
locally stationary functional covariates in `(ℋ, dist)` under standard Lean axioms.

## Main declarations

* **Rescaled time, additive regression, and local stationarity**: `rescaledTime`,
  `interiorTimeInterval`, `IsAdditiveRegression` (`condExp_Y_eq_mStar`, `of_indepFun`),
  `IsLocallyStationaryArray` (`isBigOInProbability_U`, `isBigOInProbability_dist`, `integral_U_le`,
  `isLocallyStationaryArray_trendProcess`).
* **Real Wasserstein distance bridges and Karhunen–Loève semi-metric**: `wassersteinDist`,
  `wassersteinDistOne`, `wassersteinDist_rpow_eq_integral_quantile_sub`,
  `wassersteinDistOne_eq_integral_cdf_sub`, `wassersteinDistOne_eq_setIntegral_Icc`,
  `wassersteinDist_rpow_le_of_support_Icc`, `abs_integral_sub_integral_le_wassersteinDistOne`,
  `klProjDist`, `klProjPseudoMetric`, `klProjDist_eq_zero_of_orthog`.
* **Nadaraya–Watson estimators, assumptions, and cross-validation**: `scaledKernel`, `nwDenomSum`,
  `nwJ`, `nwWeight`, `nwCondMeasure`, `nwCdfSum`, `nwMean`, `nwMeanSum`, `IsSymmetricTimeKernel`,
  `IsTypeIISpaceKernel`, `IsSmallBallProcess`, `HasVolumetricSmallBall`, `IsRegularBandwidth`,
  `IsLipschitzCondLaw`, `IsBlockingSeq`, `nwLeaveOneOutMean`, `nwCrossValidation`.
* **Unit-interval Fourier basis**: `fourierBasisFn`, `integral_fourierBasisFn_sq_eq_one`,
  `integral_fourierBasisFn_mul_eq_zero_of_same_parity`, `unitIntervalMeasure`.

## Source correspondence

* `wasslsfts.tex` (`arXiv:2504.06453v1`):
  `\label{sec:preliminaries}`, `\label{eq:major_estimation_problem}`,
  `\label{definition:locallystatpr}`, `\label{eqn: dis (X, Xu)}`, `\label{def:W1_general}`,
  `\label{def:W1_cdf}`, `\label{subsection: small ball probability}`,
  `\label{sec:theoretical_guarantees}`, `\label{definition: pi_hat}`, `\label{def: weights}`,
  `\label{eqn:CDF of pi-hat}`, `\label{eqn: mhat definition}`, `\label{Assumption: X is lsp}`,
  `\label{Assumption: kernel functions}`, `\label{eqn: some properties of K}`,
  `\label{Assumption: small ball}`, `\label{eqn: CDF bounded by small ball}`,
  `\label{Assumption: bandwidth}`, `\label{assumption: CDF}`, `\label{assumption: blocking}`,
  `\label{sec:bandwidth selection}`, `\label{eqn: leave-one-out conditional CDF}`,
  `\label{eqn: CV w tilde}`.

## Formalization notes

See `README.md#formalization-notes` for documented refinements in `integral_U_le`,
`IsTypeIISpaceKernel.abs_sub_le_on_Ici`, `IsSmallBallProcess`, and `HasVolumetricSmallBall`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_06453

/-! ### 1. Rescaled Time, Additive Regression, and Local Stationarity -/

/-- Rescaled observation time `(a + 1) / T ∈ (0, 1]` for `a : Fin T`. -/
def rescaledTime (T : ℕ) (a : Fin T) : ℝ := ((a : ℕ) + 1 : ℝ) / (T : ℝ)

/-- Definitional unfolding of `rescaledTime`. -/
theorem rescaledTime_def (T : ℕ) (a : Fin T) : rescaledTime T a = ((a : ℕ) + 1 : ℝ) / (T : ℝ) := rfl

/-- Evaluation of `rescaledTime` at `a : Fin T`. -/
@[simp, grind =] theorem rescaledTime_apply (T : ℕ) (a : Fin T) :
    rescaledTime T a = ((a : ℕ) + 1 : ℝ) / (T : ℝ) := rfl

/-- Every `a : Fin T` has strictly positive `rescaledTime`. -/
theorem rescaledTime_pos {T : ℕ} (a : Fin T) : 0 < rescaledTime T a :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Fin.pos a))

/-- Every `a : Fin T` has `rescaledTime T a ≤ 1`. -/
theorem rescaledTime_le_one {T : ℕ} (a : Fin T) : rescaledTime T a ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (Fin.pos a))).mpr (by exact_mod_cast Nat.succ_le_of_lt a.isLt)

/-- Rescaled grid points lie in `(0, 1]`. -/
theorem rescaledTime_mem_Ioc {T : ℕ} (a : Fin T) : rescaledTime T a ∈ Set.Ioc 0 1 :=
  ⟨rescaledTime_pos a, rescaledTime_le_one a⟩

/-- Rescaled grid points lie in `[0, 1]`. -/
theorem rescaledTime_mem_Icc {T : ℕ} (a : Fin T) : rescaledTime T a ∈ Set.Icc 0 1 :=
  ⟨(rescaledTime_pos a).le, rescaledTime_le_one a⟩

/-- Difference of two rescaled time points on `Fin T`. -/
theorem rescaledTime_sub_rescaledTime {T : ℕ} (a b : Fin T) :
    rescaledTime T a - rescaledTime T b = ((a : ℝ) - (b : ℝ)) / (T : ℝ) := by
  simp [rescaledTime]; ring

/-- Interior rescaled-time interval `I_h = [C₁ * h, 1 - C₁ * h]` away from boundary effects. -/
def interiorTimeInterval (C₁ h : ℝ) : Set ℝ := Set.Icc (C₁ * h) (1 - C₁ * h)

/-- Definitional unfolding of `interiorTimeInterval`. -/
theorem interiorTimeInterval_def (C₁ h : ℝ) :
    interiorTimeInterval C₁ h = Set.Icc (C₁ * h) (1 - C₁ * h) := rfl

/-- Membership characterization for `interiorTimeInterval`. -/
@[simp, grind =] theorem mem_interiorTimeInterval_iff {C₁ h u : ℝ} :
    u ∈ interiorTimeInterval C₁ h ↔ C₁ * h ≤ u ∧ u ≤ 1 - C₁ * h := Iff.rfl

/-- Every point of `interiorTimeInterval C₁ h` has its `C₁ * h` neighborhood inside `[0, 1]`. -/
theorem Icc_sub_add_subset_Icc_of_mem_interiorTimeInterval {C₁ h u : ℝ}
    (hu : u ∈ interiorTimeInterval C₁ h) : Set.Icc (u - C₁ * h) (u + C₁ * h) ⊆ Set.Icc 0 1 :=
  fun _ hz ↦ ⟨by linarith [hu.1, hz.1], by linarith [hu.2, hz.2]⟩

/-- For `C₁ ≥ 0` and `h ≥ 0`, `interiorTimeInterval C₁ h ⊆ [0, 1]`. -/
theorem interiorTimeInterval_subset_Icc {C₁ h : ℝ} (hC₁ : 0 ≤ C₁) (hh : 0 ≤ h) :
    interiorTimeInterval C₁ h ⊆ Set.Icc 0 1 := fun _ hu ↦
  ⟨le_trans (mul_nonneg hC₁ hh) hu.1, le_trans hu.2 (by nlinarith)⟩

/-- Nonparametric additive regression equation `Y_{t,T} = m^\star((t+1)/T, X_{t,T}) + ε_{t,T}`
with integrable response and centered conditional noise `𝔼[ε_{t,T} | X_{t,T}] = 0` a.e. -/
structure IsAdditiveRegression {Ω ℋ : Type*} [MeasurableSpace Ω] [MeasurableSpace ℋ] {T : ℕ}
    (X : Fin T → Ω → ℋ) (Y ε : Fin T → Ω → ℝ) (mStar : ℝ → ℋ → ℝ) (μ : Measure Ω) : Prop where
  measurable_X : ∀ t : Fin T, Measurable (X t)
  measurable_mStar_comp : ∀ t : Fin T, Measurable fun x : ℋ ↦ mStar (rescaledTime T t) x
  integrable_Y : ∀ t : Fin T, Integrable (Y t) μ
  integrable_ε : ∀ t : Fin T, Integrable (ε t) μ
  eq_add : ∀ t : Fin T, ∀ᵐ ω ∂μ, Y t ω = mStar (rescaledTime T t) (X t ω) + ε t ω
  condExp_ε_eq_zero : ∀ t : Fin T, μ[ε t | MeasurableSpace.comap (X t) inferInstance] =ᵐ[μ] 0

/-- Under `IsAdditiveRegression`, `m^\star((t+1)/T, X_{t,T}) =ᵐ[μ] 𝔼[Y_{t,T} | X_{t,T}]`. -/
theorem IsAdditiveRegression.condExp_Y_eq_mStar {Ω ℋ : Type*} [mΩ : MeasurableSpace Ω]
    [mℋ : MeasurableSpace ℋ] {T : ℕ} {X : Fin T → Ω → ℋ} {Y ε : Fin T → Ω → ℝ}
    {mStar : ℝ → ℋ → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : IsAdditiveRegression X Y ε mStar μ) (t : Fin T) :
    μ[Y t | MeasurableSpace.comap (X t) mℋ] =ᵐ[μ] fun ω ↦ mStar (rescaledTime T t) (X t ω) := by
  have hmX : MeasurableSpace.comap (X t) mℋ ≤ mΩ := (h.measurable_X t).comap_le
  set f : Ω → ℝ := fun ω ↦ mStar (rescaledTime T t) (X t ω)
  have hf_eq : f =ᵐ[μ] fun ω ↦ Y t ω - ε t ω := (h.eq_add t).mono fun _ hω ↦ by linarith
  have hf_int : Integrable f μ := ((h.integrable_Y t).sub (h.integrable_ε t)).congr hf_eq.symm
  have hf_meas : @Measurable Ω ℝ (MeasurableSpace.comap (X t) mℋ) _ f :=
    (h.measurable_mStar_comp t).comp (Measurable.of_comap_le le_rfl)
  have hce : μ[f | MeasurableSpace.comap (X t) mℋ] = f :=
    condExp_of_stronglyMeasurable hmX hf_meas.stronglyMeasurable hf_int
  calc μ[Y t | MeasurableSpace.comap (X t) mℋ]
      =ᵐ[μ] μ[f + ε t | MeasurableSpace.comap (X t) mℋ] := condExp_congr_ae (h.eq_add t)
    _ =ᵐ[μ] μ[f | MeasurableSpace.comap (X t) mℋ] +
          μ[ε t | MeasurableSpace.comap (X t) mℋ] := condExp_add hf_int (h.integrable_ε t) _
    _ =ᵐ[μ] f + 0 := by rw [hce]; exact EventuallyEq.add EventuallyEq.rfl (h.condExp_ε_eq_zero t)
    _ = f := by ext ω; simp

/-- Independent centered innovations `IndepFun (X t) (ε t) μ` satisfy `IsAdditiveRegression`. -/
theorem IsAdditiveRegression.of_indepFun {Ω ℋ : Type*} [mΩ : MeasurableSpace Ω]
    [mℋ : MeasurableSpace ℋ] {T : ℕ} {X : Fin T → Ω → ℋ} {Y ε : Fin T → Ω → ℝ}
    {mStar : ℝ → ℋ → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hX : ∀ t : Fin T, Measurable (X t))
    (hm : ∀ t : Fin T, Measurable fun x : ℋ ↦ mStar (rescaledTime T t) x)
    (hY : ∀ t : Fin T, Integrable (Y t) μ) (hε_meas : ∀ t : Fin T, Measurable (ε t))
    (hε_int : ∀ t : Fin T, Integrable (ε t) μ) (hε_zero : ∀ t : Fin T, ∫ ω, ε t ω ∂μ = 0)
    (hindep : ∀ t : Fin T, IndepFun (X t) (ε t) μ)
    (heq : ∀ t : Fin T, ∀ᵐ ω ∂μ, Y t ω = mStar (rescaledTime T t) (X t ω) + ε t ω) :
    IsAdditiveRegression X Y ε mStar μ where
  measurable_X := hX; measurable_mStar_comp := hm; integrable_Y := hY
  integrable_ε := hε_int; eq_add := heq
  condExp_ε_eq_zero t := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (hX t).comap_le (hε_int t)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    rcases hs with ⟨A, hA, rfl⟩
    rw [show (∫ x in X t ⁻¹' A, (0 : Ω → ℝ) x ∂μ) = 0 from by simp,
      ← integral_indicator (hX t hA)]
    rw [show (∫ ω, (X t ⁻¹' A).indicator (ε t) ω ∂μ) =
        ∫ ω, (A.indicator (1 : ℋ → ℝ)) (X t ω) * id (ε t ω) ∂μ from
      integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : X t ω ∈ A <;> simp [hω]),
      (hindep t).integral_fun_comp_mul_comp (hX t).aemeasurable (hε_meas t).aemeasurable
        (measurable_one.indicator hA).aestronglyMeasurable aestronglyMeasurable_id]
    simp [hε_zero t]

/-- Locally stationary triangular array of `ℋ`-valued covariates `X_{t,T}` approximated around each
`u ∈ [0, 1]` by an identically distributed process `Xstat u T t` with dominating variables
`U u T t` having uniformly bounded `ρ`-th moments. -/
structure IsLocallyStationaryArray {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (X : ∀ T : ℕ, Fin T → Ω T → ℋ) (Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ)
    (U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ) (μ : ∀ T : ℕ, Measure (Ω T)) (ρ C_U : ℝ) : Prop where
  ρ_pos : 0 < ρ
  C_U_pos : 0 < C_U
  measurable_X : ∀ (T : ℕ) (t : Fin T), Measurable (X T t)
  measurable_Xstat : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), Measurable (Xstat u T t)
  aemeasurable_U : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), AEMeasurable (U u T t) (μ T)
  U_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), ∀ᵐ ω ∂(μ T), 0 ≤ U u T t ω
  dist_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T), ∀ᵐ ω ∂(μ T),
    dist (X T t ω) (Xstat u T t ω) ≤ (|rescaledTime T t - u| + 1 / (T : ℝ)) * U u T t ω
  integrable_rpow_U : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T),
    Integrable (fun ω ↦ (U u T t ω) ^ ρ) (μ T)
  integral_rpow_U_lt : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t : Fin T),
    ∫ ω, (U u T t ω) ^ ρ ∂(μ T) < C_U
  identDistrib_Xstat : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (T : ℕ) (t s : Fin T),
    Measure.map (Xstat u T t) (μ T) = Measure.map (Xstat u T s) (μ T)

/-- Combined index `(u, ⟨T, t⟩)` for uniform stochastic-order bounds. -/
abbrev LocStatIndex : Type := Set.Icc (0 : ℝ) 1 × Σ T : ℕ, Fin T

private theorem isBigOInProbability_of_ae_abs_le {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)]
    {X Y : ∀ k, Ω k → ℝ} {r : ι → ℝ}
    (hY : IsBigOInProbability μ Y r) (hle : ∀ k, ∀ᵐ ω ∂(μ k), |X k ω| ≤ |Y k ω|) :
    IsBigOInProbability μ X r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hY ε hε; refine ⟨M, hM, fun k ↦ ?_⟩
  have hNreal : (μ k).real {ω | ¬ (|X k ω| ≤ |Y k ω|)} = 0 := by
    rw [Measure.real, ae_iff.mp (hle k), ENNReal.toReal_zero]
  have hsub : {ω | M * |r k| < |X k ω|} ⊆
      {ω | M * |r k| < |Y k ω|} ∪ {ω | ¬ (|X k ω| ≤ |Y k ω|)} := fun ω hω ↦
    if hωN : |X k ω| ≤ |Y k ω| then
      Or.inl (lt_of_lt_of_le (show M * |r k| < |X k ω| from hω) hωN)
    else Or.inr hωN
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (by rw [hNreal, add_zero]; exact htail k))

section LocallyStationaryConsequences
variable {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] {Ω : ℕ → Type*}
  [∀ T, MeasurableSpace (Ω T)] {X : ∀ T : ℕ, Fin T → Ω T → ℋ}
  {Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ} {U : ℝ → ∀ T : ℕ, Fin T → Ω T → ℝ}
  {μ : ∀ T : ℕ, Measure (Ω T)} {ρ C_U : ℝ}

/-- Under `IsLocallyStationaryArray`, `U_{t,T}(u)` is uniformly `O_P(1)`. -/
theorem IsLocallyStationaryArray.isBigOInProbability_U [∀ T, IsProbabilityMeasure (μ T)]
    (h : IsLocallyStationaryArray X Xstat U μ ρ C_U) :
    IsBigOInProbability (ι := LocStatIndex) (fun k ↦ μ k.2.1)
      (fun k ω ↦ U (k.1 : ℝ) k.2.1 k.2.2 ω) (fun _ ↦ 1) := fun ε hε ↦ by
  have hρ : 0 < ρ := h.ρ_pos; have hCU : 0 < C_U := h.C_U_pos
  let M : ℝ := (C_U / ε) ^ (1 / ρ) + 1; have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun ⟨⟨u, hu⟩, ⟨T, t⟩⟩ ↦ ?_⟩
  have hNreal : (μ T).real {ω | ¬ (0 ≤ U u T t ω)} = 0 := by
    rw [Measure.real, ae_iff.mp (h.U_nonneg u hu T t), ENNReal.toReal_zero]
  set c : ℝ := M ^ ρ; have hc_pos : 0 < c := Real.rpow_pos_of_pos hM_pos ρ
  have hsub : {ω | M * |(1 : ℝ)| < |U u T t ω|} ⊆
      {ω | c ≤ (U u T t ω) ^ ρ} ∪ {ω | ¬ (0 ≤ U u T t ω)} := fun ω hω ↦ by
    by_cases hωN : 0 ≤ U u T t ω
    · refine Or.inl (Real.rpow_le_rpow hM_pos.le ?_ hρ.le)
      have hω' : M * |(1 : ℝ)| < |U u T t ω| := hω
      rw [abs_one, mul_one, abs_of_nonneg hωN] at hω'; exact hω'.le
    · exact Or.inr hωN
  have hmarkov : c * (μ T).real {ω | c ≤ (U u T t ω) ^ ρ} ≤ C_U :=
    (mul_meas_ge_le_integral_of_nonneg ((h.U_nonneg u hu T t).mono fun _ hω ↦
      Real.rpow_nonneg hω ρ) (h.integrable_rpow_U u hu T t) c).trans
      (h.integral_rpow_U_lt u hu T t).le
  have hbase : C_U / ε ≤ c := (by
    rw [← Real.rpow_mul (div_nonneg hCU.le hε.le), one_div_mul_cancel hρ.ne', Real.rpow_one] :
    C_U / ε = ((C_U / ε) ^ (1 / ρ)) ^ ρ) ▸ Real.rpow_le_rpow (by positivity) (by simp [M]) hρ.le
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hNreal, add_zero]
  exact le_of_mul_le_mul_left (hmarkov.trans ((div_mul_cancel₀ C_U hε.ne').symm.le.trans
    (mul_le_mul_of_nonneg_right hbase hε.le))) hc_pos

/-- Under `IsLocallyStationaryArray`, `dist (X_{t,T}, X_t(u))` is uniformly
`O_P(|(t+1)/T - u| + 1/T)`. -/
theorem IsLocallyStationaryArray.isBigOInProbability_dist [∀ T, IsProbabilityMeasure (μ T)]
    (h : IsLocallyStationaryArray X Xstat U μ ρ C_U) :
    IsBigOInProbability (ι := LocStatIndex) (fun k ↦ μ k.2.1)
      (fun k ω ↦ dist (X k.2.1 k.2.2 ω) (Xstat (k.1 : ℝ) k.2.1 k.2.2 ω))
      (fun k ↦ |rescaledTime k.2.1 k.2.2 - (k.1 : ℝ)| + 1 / (k.2.1 : ℝ)) := by
  let r : LocStatIndex → ℝ := fun k ↦ |rescaledTime k.2.1 k.2.2 - (k.1 : ℝ)| + 1 / (k.2.1 : ℝ)
  have hr_det : IsBigOInProbability (ι := LocStatIndex) (fun k ↦ μ k.2.1) (fun k _ ↦ r k) r :=
    isBigOInProbability_of_le_const (C := 1) fun _ _ ↦ by simp
  have hmul : IsBigOInProbability (ι := LocStatIndex) (fun k ↦ μ k.2.1)
      (fun k ω ↦ r k * U (k.1 : ℝ) k.2.1 k.2.2 ω) r := by
    simpa [mul_one] using hr_det.mul h.isBigOInProbability_U
  refine isBigOInProbability_of_ae_abs_le hmul fun k ↦ ?_
  filter_upwards [h.U_nonneg (k.1 : ℝ) k.1.2 k.2.1 k.2.2,
    h.dist_le (k.1 : ℝ) k.1.2 k.2.1 k.2.2] with ω hU hd
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ r k) hU)]

/-- At `u = rescaledTime T t`, `dist (X_{t,T}, X_t((t+1)/T)) ≤ (1 / T) * U_{t,T}((t+1)/T)` a.e. -/
theorem IsLocallyStationaryArray.dist_le_diag
    (h : IsLocallyStationaryArray X Xstat U μ ρ C_U) (T : ℕ) (t : Fin T) :
    ∀ᵐ ω ∂(μ T), dist (X T t ω) (Xstat (rescaledTime T t) T t ω) ≤
      (1 / (T : ℝ)) * U (rescaledTime T t) T t ω :=
  (h.dist_le (rescaledTime T t) (rescaledTime_mem_Icc t) T t).mono fun _ hω ↦ by simpa using hω

/-- When `1 ≤ ρ`, the dominating variables `U u T t` are `L¹` integrable on `(Ω T, μ T)`. -/
theorem IsLocallyStationaryArray.integrable_U [∀ T, IsProbabilityMeasure (μ T)]
    (h : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (t : Fin T) : Integrable (U u T t) (μ T) := by
  refine ((integrable_const (1 : ℝ)).add (h.integrable_rpow_U u hu T t)).mono'
    (h.aemeasurable_U u hu T t).aestronglyMeasurable ?_
  filter_upwards [h.U_nonneg u hu T t] with ω hω
  simp only [Pi.add_apply, Real.norm_of_nonneg hω]
  rcases le_or_gt (U u T t ω) 1 with hle | hgt
  · linarith [Real.rpow_nonneg hω ρ]
  · linarith [show U u T t ω ≤ (U u T t ω) ^ ρ by
      simpa using Real.rpow_le_rpow_of_exponent_le hgt.le hρ]

/-- Sharp Hölder / Jensen `L¹` bound: when `1 ≤ ρ`, `∫ U u T t ∂(μ T) ≤ C_U ^ (1 / ρ)`. -/
theorem IsLocallyStationaryArray.integral_U_le [∀ T, IsProbabilityMeasure (μ T)]
    (h : IsLocallyStationaryArray X Xstat U μ ρ C_U) (hρ : 1 ≤ ρ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (t : Fin T) :
    ∫ ω, U u T t ω ∂(μ T) ≤ C_U ^ (1 / ρ) := by
  have hρ_pos : 0 < ρ := h.ρ_pos; have hCU : 0 < C_U := h.C_U_pos
  set c : ℝ := C_U ^ (1 / ρ); have hc_pos : 0 < c := Real.rpow_pos_of_pos hCU (1 / ρ)
  have hc_pow : c ^ ρ = C_U := by
    rw [← Real.rpow_mul hCU.le, one_div_mul_cancel hρ_pos.ne', Real.rpow_one]
  have hw1 : 0 ≤ 1 / ρ := by positivity
  have hw2 : 0 ≤ 1 - 1 / ρ := sub_nonneg.mpr (div_le_one_of_le₀ hρ hρ_pos.le)
  have hpt : ∀ᵐ ω ∂(μ T), U u T t ω / c ≤ (1 / ρ) * ((U u T t ω) ^ ρ / C_U) + (1 - 1 / ρ) := by
    filter_upwards [h.U_nonneg u hu T t] with ω hω
    have hdiv_nn : 0 ≤ U u T t ω / c := div_nonneg hω hc_pos.le
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hdiv_nn ρ) zero_le_one (by ring)
    rwa [Real.one_rpow, mul_one, ← Real.rpow_mul hdiv_nn, mul_one_div_cancel hρ_pos.ne',
      Real.rpow_one, Real.div_rpow hω hc_pos.le, hc_pow, mul_one] at hamgm
  have hint_sub : Integrable (fun ω ↦ (1 / ρ) * ((U u T t ω) ^ ρ / C_U)) (μ T) :=
    ((h.integrable_rpow_U u hu T t).div_const C_U).const_mul (1 / ρ)
  have hint_le := integral_mono_ae ((h.integrable_U hρ hu T t).div_const c)
    (hint_sub.add (integrable_const (1 - 1 / ρ))) hpt
  change (∫ ω, U u T t ω / c ∂(μ T)) ≤
    ∫ ω, (1 / ρ) * ((U u T t ω) ^ ρ / C_U) + (1 - 1 / ρ) ∂(μ T) at hint_le
  rw [integral_div, integral_add hint_sub (integrable_const (1 - 1 / ρ)),
    integral_const_mul, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]
    at hint_le
  have hdiv_le : (∫ ω, (U u T t ω) ^ ρ ∂(μ T)) / C_U ≤ 1 :=
    (div_le_one hCU).mpr (h.integral_rpow_U_lt u hu T t).le
  exact (div_le_one hc_pos).mp (hint_le.trans (by nlinarith))

end LocallyStationaryConsequences

/-- Additive-trend process `X_{t,T} = a((t+1)/T) + ε_{t,T}` with drift `a` and innovations `ε`. -/
def trendProcess {Ω : ℕ → Type*} (a : ℝ → ℝ) (ε : ∀ T : ℕ, Fin T → Ω T → ℝ)
    (T : ℕ) (t : Fin T) (ω : Ω T) : ℝ := a (rescaledTime T t) + ε T t ω

/-- Stationary local approximation `X_t(u) = a(u) + ε_{t,T}` for `trendProcess`. -/
def trendStatApprox {Ω : ℕ → Type*} (a : ℝ → ℝ) (ε : ∀ T : ℕ, Fin T → Ω T → ℝ)
    (u : ℝ) (T : ℕ) (t : Fin T) (ω : Ω T) : ℝ := a u + ε T t ω

/-- A Lipschitz trend `a` on `[0, 1]` added to identically distributed innovations `ε` yields a
locally stationary array for every moment exponent `ρ > 0`. -/
theorem isLocallyStationaryArray_trendProcess {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {μ : ∀ T : ℕ, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)]
    {a : ℝ → ℝ} {L : ℝ≥0} (ha : LipschitzOnWith L a (Set.Icc 0 1))
    {ε : ∀ T : ℕ, Fin T → Ω T → ℝ} (hε_meas : ∀ (T : ℕ) (t : Fin T), Measurable (ε T t))
    (hε_id : ∀ (T : ℕ) (t s : Fin T), Measure.map (ε T t) (μ T) = Measure.map (ε T s) (μ T))
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsLocallyStationaryArray (trendProcess a ε) (trendStatApprox a ε)
      (fun _ _ _ _ ↦ (L : ℝ)) μ ρ ((L : ℝ) ^ ρ + 1) where
  ρ_pos := hρ; C_U_pos := by positivity
  measurable_X T t := measurable_const.add (hε_meas T t)
  measurable_Xstat _ _ T t := measurable_const.add (hε_meas T t)
  aemeasurable_U _ _ _ _ := aemeasurable_const
  U_nonneg _ _ _ _ := Eventually.of_forall fun _ ↦ NNReal.coe_nonneg L
  dist_le u hu T t := Eventually.of_forall fun ω ↦ by
    have hlip := ha.dist_le_mul (rescaledTime T t) (rescaledTime_mem_Icc t) u hu
    simp only [trendProcess, trendStatApprox, Real.dist_eq] at hlip ⊢
    rw [show a (rescaledTime T t) + ε T t ω - (a u + ε T t ω) = a (rescaledTime T t) - a u by ring]
    nlinarith [show (0 : ℝ) ≤ 1 / (T : ℝ) by positivity, NNReal.coe_nonneg L]
  integrable_rpow_U _ _ _ _ := integrable_const _
  integral_rpow_U_lt _ _ _ _ := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  identDistrib_Xstat u _ T t s := by
    let shift : ℝ → ℝ := fun z ↦ a u + z; have hshift : Measurable shift := by fun_prop
    calc Measure.map (trendStatApprox a ε u T t) (μ T)
        = Measure.map shift (Measure.map (ε T t) (μ T)) :=
            (Measure.map_map hshift (hε_meas T t)).symm
      _ = Measure.map shift (Measure.map (ε T s) (μ T)) := by rw [hε_id T t s]
      _ = Measure.map (trendStatApprox a ε u T s) (μ T) := Measure.map_map hshift (hε_meas T s)

/-! ### 2. Real Wasserstein Distance Bridges and Karhunen–Loève Semi-Metric -/

/-- Real-valued `r`-Wasserstein distance on Borel measures on `ℝ`. -/
def wassersteinDist (r : ℝ) (μ ν : Measure ℝ) : ℝ :=
  (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal

/-- Definitional unfolding of `wassersteinDist`. -/
theorem wassersteinDist_def (r : ℝ) (μ ν : Measure ℝ) :
    wassersteinDist r μ ν = (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal := rfl

/-- Real-valued `1`-Wasserstein distance on Borel measures on `ℝ`. -/
def wassersteinDistOne (μ ν : Measure ℝ) : ℝ := (TauCeti.wassersteinEDist 1 μ ν).toReal

/-- Definitional unfolding of `wassersteinDistOne`. -/
theorem wassersteinDistOne_def (μ ν : Measure ℝ) :
    wassersteinDistOne μ ν = (TauCeti.wassersteinEDist 1 μ ν).toReal := rfl

/-- `wassersteinDist` at `r = 1` agrees with `wassersteinDistOne`. -/
@[simp, grind =] theorem wassersteinDist_one_eq (μ ν : Measure ℝ) :
    wassersteinDist 1 μ ν = wassersteinDistOne μ ν := by simp [wassersteinDist, wassersteinDistOne]

/-- Nonnegativity of `wassersteinDist`. -/
theorem wassersteinDist_nonneg (r : ℝ) (μ ν : Measure ℝ) : 0 ≤ wassersteinDist r μ ν :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `wassersteinDistOne`. -/
theorem wassersteinDistOne_nonneg (μ ν : Measure ℝ) : 0 ≤ wassersteinDistOne μ ν :=
  ENNReal.toReal_nonneg

/-- Diagonal vanishing of `wassersteinDistOne`. -/
@[simp, grind =] theorem wassersteinDistOne_self (μ : Measure ℝ) : wassersteinDistOne μ μ = 0 := by
  rw [wassersteinDistOne, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

/-- Symmetry of `wassersteinDist`. -/
theorem wassersteinDist_comm (r : ℝ) (μ ν : Measure ℝ) :
    wassersteinDist r μ ν = wassersteinDist r ν μ := by
  rw [wassersteinDist, wassersteinDist, TauCeti.wassersteinEDist_comm measurable_edist]

/-- Symmetry of `wassersteinDistOne`. -/
theorem wassersteinDistOne_comm (μ ν : Measure ℝ) :
    wassersteinDistOne μ ν = wassersteinDistOne ν μ := by
  rw [wassersteinDistOne, wassersteinDistOne, TauCeti.wassersteinEDist_comm measurable_edist]

/-- One-dimensional quantile `Lʳ` representation for `1 ≤ r` and finite `r`-Wasserstein distance. -/
theorem wassersteinDist_rpow_eq_integral_quantile_sub {r : ℝ} (hr : 1 ≤ r)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ≠ ∞) :
    IntegrableOn (fun z : ℝ ↦ |μ.quantile z - ν.quantile z| ^ r) (Set.Ioo 0 1) volume ∧
      (wassersteinDist r μ ν) ^ r =
        ∫ z in Set.Ioo (0 : ℝ) 1, |μ.quantile z - ν.quantile z| ^ r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hq_eq := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal r) μ ν
  rw [ENNReal.toReal_ofReal hr0, show (∫⁻ z in Set.Ioo (0 : ℝ) 1,
      ‖μ.quantile z - ν.quantile z‖ₑ ^ r) = ∫⁻ z in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (|μ.quantile z - ν.quantile z| ^ r) from lintegral_congr fun _ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0]] at hq_eq
  have hmeas : Measurable fun z : ℝ ↦ |μ.quantile z - ν.quantile z| ^ r :=
    (((Measure.measurable_quantile μ).sub (Measure.measurable_quantile ν)).norm).pow_const r
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) r)]
    exact hq_eq ▸ ENNReal.rpow_lt_top_of_nonneg hr0 hfin
  · rw [wassersteinDist, ENNReal.toReal_rpow, hq_eq, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) hmeas.aestronglyMeasurable]

private theorem lintegral_enorm_cdf_sub_eq_ofReal {μ ν : Measure ℝ}
    (hint : Integrable (fun v : ℝ ↦ |cdf μ v - cdf ν v|) volume) :
    (∫⁻ v : ℝ, ‖cdf μ v - cdf ν v‖ₑ) = ENNReal.ofReal (∫ v : ℝ, |cdf μ v - cdf ν v|) :=
  (lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _).trans
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm

/-- Vallender CDF `L¹` finiteness bridge from integrability of `|cdf μ - cdf ν|`. -/
theorem wassersteinEDist_one_ne_top_of_integrable_cdf_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint : Integrable (fun v : ℝ ↦ |cdf μ v - cdf ν v|) volume) :
    TauCeti.wassersteinEDist 1 μ ν ≠ ∞ := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
    lintegral_enorm_cdf_sub_eq_ofReal hint]; exact ENNReal.ofReal_ne_top

/-- Vallender CDF `L¹` identity: `wassersteinDistOne μ ν = ∫ v, |cdf μ v - cdf ν v|`. -/
theorem wassersteinDistOne_eq_integral_cdf_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hint : Integrable (fun v : ℝ ↦ |cdf μ v - cdf ν v|) volume) :
    wassersteinDistOne μ ν = ∫ v : ℝ, |cdf μ v - cdf ν v| := by
  rw [wassersteinDistOne, TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
    lintegral_enorm_cdf_sub_eq_ofReal hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-- If `μ` assigns mass `1` to `[-M, M]`, its CDF vanishes below `-M`. -/
theorem cdf_eq_zero_of_lt_neg_of_Icc_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {M v : ℝ}
    (hμ : μ (Set.Icc (-M) M) = 1) (hv : v < -M) : cdf μ v = 0 := by
  have hsub : Set.Iic v ⊆ (Set.Icc (-M) M)ᶜ := fun _ hx hm ↦
    not_lt_of_ge hm.1 (lt_of_le_of_lt hx hv)
  rw [cdf_eq_real, Measure.real,
    measure_mono_null hsub ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ), ENNReal.toReal_zero]

/-- If `μ` assigns mass `1` to `[-M, M]`, its CDF equals `1` on `[M, ∞)`. -/
theorem cdf_eq_one_of_le_of_Icc_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {M v : ℝ}
    (hμ : μ (Set.Icc (-M) M) = 1) (hv : M ≤ v) : cdf μ v = 1 := by
  rw [cdf_eq_real, Measure.real,
    le_antisymm prob_le_one (hμ ▸ measure_mono fun _ hx ↦ hx.2.trans hv), ENNReal.toReal_one]

private theorem abs_cdf_sub_eq_zero_of_notMem_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M v : ℝ} (hμ : μ (Set.Icc (-M) M) = 1)
    (hν : ν (Set.Icc (-M) M) = 1) (hv : v ∉ Set.Icc (-M) M) : |cdf μ v - cdf ν v| = 0 := by
  rcases lt_or_ge v (-M) with hlt | hge
  · simp [cdf_eq_zero_of_lt_neg_of_Icc_eq_one hμ hlt, cdf_eq_zero_of_lt_neg_of_Icc_eq_one hν hlt]
  · have hgt := lt_of_not_ge fun hle ↦ hv ⟨hge, hle⟩
    simp [cdf_eq_one_of_le_of_Icc_eq_one hμ hgt.le, cdf_eq_one_of_le_of_Icc_eq_one hν hgt.le]

/-- When `μ` and `ν` assign mass `1` to `[-M, M]`, `|cdf μ - cdf ν|` is integrable on `ℝ`. -/
theorem integrable_abs_cdf_sub_of_support_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ}
    (hμ : μ (Set.Icc (-M) M) = 1) (hν : ν (Set.Icc (-M) M) = 1) :
    Integrable (fun v : ℝ ↦ |cdf μ v - cdf ν v|) volume := by
  refine ((integrableOn_const (C := (1 : ℝ)) (s := Set.Icc (-M) M) (μ := volume)
    measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).mono'
    (((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable).norm).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  by_cases hv : v ∈ Set.Icc (-M) M
  · rw [Set.indicator_of_mem hv]; exact abs_le.mpr
      ⟨by linarith [cdf_nonneg μ v, cdf_le_one ν v], by linarith [cdf_le_one μ v, cdf_nonneg ν v]⟩
  · simp [hv, abs_cdf_sub_eq_zero_of_notMem_Icc hμ hν hv]

/-- Compact-support specialization of Vallender's formula on `[-M, M]`. -/
theorem wassersteinDistOne_eq_setIntegral_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ}
    (hμ : μ (Set.Icc (-M) M) = 1) (hν : ν (Set.Icc (-M) M) = 1) :
    wassersteinDistOne μ ν = ∫ v in Set.Icc (-M) M, |cdf μ v - cdf ν v| := by
  rw [wassersteinDistOne_eq_integral_cdf_sub (integrable_abs_cdf_sub_of_support_Icc hμ hν),
    ← integral_indicator measurableSet_Icc]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by
    by_cases hv : v ∈ Set.Icc (-M) M <;> simp [hv, abs_cdf_sub_eq_zero_of_notMem_Icc hμ hν])

/-- Diameter bound on `[-M, M]`: `wassersteinDistOne μ ν ≤ 2 * M`. -/
theorem wassersteinDistOne_le_two_mul_of_support_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M : ℝ} (hM : 0 ≤ M)
    (hμ : μ (Set.Icc (-M) M) = 1) (hν : ν (Set.Icc (-M) M) = 1) :
    wassersteinDistOne μ ν ≤ 2 * M := by
  rw [wassersteinDistOne_eq_setIntegral_Icc hμ hν]
  refine (setIntegral_mono (integrable_abs_cdf_sub_of_support_Icc hμ hν).integrableOn
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)) fun v ↦ abs_le.mpr
    ⟨by linarith [cdf_nonneg μ v, cdf_le_one ν v],
      by linarith [cdf_le_one μ v, cdf_nonneg ν v]⟩).trans_eq ?_
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
  rw [show M - -M = 2 * M by ring, ENNReal.toReal_ofReal (by linarith)]

/-- Compact-support `W_r`–`W_1` comparison on `[-M, M]` for `0 ≤ M` and `1 ≤ r`. -/
theorem wassersteinDist_rpow_le_of_support_Icc {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {M r : ℝ} (hM : 0 ≤ M) (hr : 1 ≤ r)
    (hμ : μ (Set.Icc (-M) M) = 1) (hν : ν (Set.Icc (-M) M) = 1) :
    TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν ≠ ∞ ∧
      (wassersteinDist r μ ν) ^ r ≤ (2 * M) ^ (r - 1) * wassersteinDistOne μ ν := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr; have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-M) M :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hμ)
  have hν_ae : ∀ᵐ x ∂ν, x ∈ Set.Icc (-M) M :=
    ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hν)
  set p : ℝ≥0∞ := ENNReal.ofReal r
  have hq_r := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr : (1 : ℝ≥0∞) ≤ p) μ ν
  rw [ENNReal.toReal_ofReal hr0] at hq_r
  have hq_1 : TauCeti.wassersteinEDist 1 μ ν =
      ∫⁻ z in Set.Ioo (0 : ℝ) 1, ‖μ.quantile z - ν.quantile z‖ₑ := by
    simpa using TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
      (le_rfl : (1 : ℝ≥0∞) ≤ 1) μ ν
  have hle_lintegral : TauCeti.wassersteinEDist p μ ν ^ r ≤
      ENNReal.ofReal ((2 * M) ^ (r - 1)) * TauCeti.wassersteinEDist 1 μ ν := by
    rw [hq_r, hq_1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun z hz ↦ ?_)
    have hqm := Set.ordConnected_Icc.quantile_mem hμ_ae hz.1 hz.2
    have hqn := Set.ordConnected_Icc.quantile_mem hν_ae hz.1 hz.2
    set d : ℝ := |μ.quantile z - ν.quantile z|; have hd0 : 0 ≤ d := abs_nonneg _
    have hd_le : d ≤ 2 * M := abs_le.mpr ⟨by linarith [hqm.1, hqn.2], by linarith [hqm.2, hqn.1]⟩
    have hdr : d ^ r ≤ (2 * M) ^ (r - 1) * d := by
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · rw [← hd_eq, Real.zero_rpow hr_pos.ne', mul_zero]
      · conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hd_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd0 hd_le (sub_nonneg.mpr hr)) hd0
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg hd0 hr0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_le_ofReal hdr
  have hrhs_fin : ENNReal.ofReal ((2 * M) ^ (r - 1)) * TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_one_ne_top_of_integrable_cdf_sub
      (integrable_abs_cdf_sub_of_support_Icc hμ hν))
  refine ⟨fun htop ↦ ne_top_of_le_ne_top hrhs_fin hle_lintegral
    (by rw [htop, ENNReal.top_rpow_of_pos hr_pos]), ?_⟩
  rw [wassersteinDist, ENNReal.toReal_rpow]
  have hto := ENNReal.toReal_mono hrhs_fin hle_lintegral
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
    ← wassersteinDistOne_def] at hto

/-- Kantorovich–Rubinstein mean inequality for integrable real laws with finite `W₁` distance. -/
theorem abs_integral_sub_integral_le_wassersteinDistOne {μ ν : Measure ℝ}
    (hμ : Integrable id μ) (hν : Integrable id ν) (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞) :
    |(∫ y, y ∂μ) - (∫ y, y ∂ν)| ≤ wassersteinDistOne μ ν := by
  have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one LipschitzWith.id hμ hν
  have h2 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one LipschitzWith.id hν hμ
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at h2
  have habs : ENNReal.ofReal |(∫ y, y ∂μ) - (∫ y, y ∂ν)| ≤ TauCeti.wassersteinEDist 1 μ ν := by
    rcases le_total 0 ((∫ y, y ∂μ) - (∫ y, y ∂ν)) with hnn | hnp
    · simpa [abs_of_nonneg hnn] using h1
    · rw [abs_of_nonpos hnp]; simpa [neg_sub] using h2
  have hto := ENNReal.toReal_mono hfin habs
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← wassersteinDistOne_def] at hto

section KLProjection
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}

/-- Finite-rank Karhunen–Loève coordinate map `x ↦ (⟪x, f i⟫)_{i < k}` into `ℝ^k`. -/
def klCoordMap (f : Fin k → H) (x : H) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦ ⟪x, f i⟫

/-- Finite-rank Karhunen–Loève projection semi-metric `√(∑_{i < k} ⟪x - y, f i⟫ ^ 2)`. -/
def klProjDist (f : Fin k → H) (x y : H) : ℝ := √(∑ i : Fin k, ⟪x - y, f i⟫ ^ 2)

/-- Definitional unfolding of `klProjDist`. -/
theorem klProjDist_def (f : Fin k → H) (x y : H) :
    klProjDist f x y = √(∑ i : Fin k, ⟪x - y, f i⟫ ^ 2) := rfl

/-- `klProjDist` equals the Euclidean `L²` distance between projected coordinate vectors. -/
theorem klProjDist_eq_euclidean_dist (f : Fin k → H) (x y : H) :
    klProjDist f x y = dist (klCoordMap f x) (klCoordMap f y) := by
  rw [klProjDist, EuclideanSpace.dist_eq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show dist (klCoordMap f x i) (klCoordMap f y i) = |⟪x - y, f i⟫| by
    simp [klCoordMap, Real.dist_eq, inner_sub_left], sq_abs]

/-- Induced `PseudoMetricSpace` structure on `H` whose distance function is `klProjDist f`. -/
@[instance_reducible] def klProjPseudoMetric (f : Fin k → H) : PseudoMetricSpace H :=
  @PseudoMetricSpace.replaceDist H (PseudoMetricSpace.induced (klCoordMap f) inferInstance)
    (klProjDist f) (funext fun x ↦ funext fun y ↦ show klProjDist f x y =
      @dist H (PseudoMetricSpace.induced (klCoordMap f) inferInstance).toDist x y from
      klProjDist_eq_euclidean_dist f x y)

/-- Closed semi-metric ball `{z | klProjDist f x z ≤ r}` as preimage of the Euclidean ball. -/
theorem klProjDist_closedBall_eq_preimage (f : Fin k → H) (x : H) (r : ℝ) :
    {z : H | klProjDist f x z ≤ r} = klCoordMap f ⁻¹' Metric.closedBall (klCoordMap f x) r := by
  ext z; simp [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm, klProjDist_eq_euclidean_dist]

/-- Strict semi-metric witness: any `g` orthogonal to all `f i` has `klProjDist f g 0 = 0`. -/
theorem klProjDist_eq_zero_of_orthog (f : Fin k → H) {g : H}
    (horth : ∀ i : Fin k, ⟪g, f i⟫ = 0) : klProjDist f g 0 = 0 := by simp [klProjDist, horth]

end KLProjection

/-! ### 3. Nadaraya–Watson Estimators, Assumptions, and Bandwidth Cross-Validation -/

private theorem finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (m : ι → Measure α) (A : Set α) : (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem integral_finset_sum_smul_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (y : ι → ℝ) (g : ℝ → ℝ) :
    Integrable g (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (y i)) ∧
      (∫ z, g z ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (y i))) =
        ∑ i ∈ s, w i * g (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
    have hint_a : Integrable g (ENNReal.ofReal (w a) • Measure.dirac (y a)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; refine ⟨hint_a.add_measure hint_s, ?_⟩
    rw [integral_add_measure hint_a hint_s, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), smul_eq_mul, heq_s]

/-- Bandwidth-rescaled one-dimensional kernel `K_{h}(u) = K(u / h)`. -/
def scaledKernel (K : ℝ → ℝ) (h u : ℝ) : ℝ := K (u / h)

/-- Definitional unfolding of `scaledKernel`. -/
theorem scaledKernel_def (K : ℝ → ℝ) (h u : ℝ) : scaledKernel K h u = K (u / h) := rfl

/-- Evaluation of `scaledKernel`. -/
@[simp, grind =] theorem scaledKernel_apply (K : ℝ → ℝ) (h u : ℝ) :
    scaledKernel K h u = K (u / h) := rfl

section NWEstimators
variable {ℋ : Type*} [PseudoMetricSpace ℋ]

/-- Unnormalized Nadaraya–Watson kernel denominator. -/
def nwDenomSum (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) : ℝ :=
  ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) * scaledKernel K₂ h (dist x (X a))

/-- Definitional unfolding of `nwDenomSum`. -/
theorem nwDenomSum_def (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) :
    nwDenomSum K₁ K₂ h X u x = ∑ a : Fin T,
      scaledKernel K₁ h (u - rescaledTime T a) * scaledKernel K₂ h (dist x (X a)) := rfl

/-- Normalized denominator `J_{t,T}(u, x) = (1 / (T * h * φh)) * nwDenomSum K₁ K₂ h X u x`. -/
def nwJ (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) : ℝ :=
  (1 / ((T : ℝ) * h * φh)) * nwDenomSum K₁ K₂ h X u x

/-- Definitional unfolding of `nwJ`. -/
theorem nwJ_def (K₁ K₂ : ℝ → ℝ) (h φh : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) :
    nwJ K₁ K₂ h φh X u x = (1 / ((T : ℝ) * h * φh)) * nwDenomSum K₁ K₂ h X u x := rfl

/-- Nadaraya–Watson weight `ω_a(u, x)` assigned to observation `a : Fin T`. -/
def nwWeight (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) (a : Fin T) : ℝ :=
  scaledKernel K₁ h (u - rescaledTime T a) * scaledKernel K₂ h (dist x (X a)) /
    nwDenomSum K₁ K₂ h X u x

/-- Definitional unfolding of `nwWeight`. -/
theorem nwWeight_def (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ)
    (a : Fin T) : nwWeight K₁ K₂ h X u x a = scaledKernel K₁ h (u - rescaledTime T a) *
      scaledKernel K₂ h (dist x (X a)) / nwDenomSum K₁ K₂ h X u x := rfl

/-- Nonnegativity of `nwDenomSum` for nonnegative kernels `K₁, K₂`. -/
theorem nwDenomSum_nonneg {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v)
    (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) : 0 ≤ nwDenomSum K₁ K₂ h X u x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hK₁ _) (hK₂ _)

/-- Nonnegativity of `nwWeight` for nonnegative kernels `K₁, K₂`. -/
theorem nwWeight_nonneg {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v)
    (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (u : ℝ) (x : ℋ) (a : Fin T) :
    0 ≤ nwWeight K₁ K₂ h X u x a :=
  div_nonneg (mul_nonneg (hK₁ _) (hK₂ _)) (nwDenomSum_nonneg hK₁ hK₂ h X u x)

/-- Whenever `nwDenomSum K₁ K₂ h X u x ≠ 0`, the Nadaraya–Watson weights sum to `1`. -/
theorem sum_nwWeight_eq_one {K₁ K₂ : ℝ → ℝ} {h : ℝ} {T : ℕ} {X : Fin T → ℋ} {u : ℝ} {x : ℋ}
    (hpos : nwDenomSum K₁ K₂ h X u x ≠ 0) : ∑ a : Fin T, nwWeight K₁ K₂ h X u x a = 1 := by
  simp only [nwWeight, ← Finset.sum_div]; exact div_self hpos

/-- Nadaraya–Watson conditional probability distribution estimator `π̂_t(· | x)` on `ℝ`. -/
def nwCondMeasure (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) : Measure ℝ := by
  classical
  exact if 0 < nwDenomSum K₁ K₂ h X u x ∧ (∀ a : Fin T, 0 ≤ nwWeight K₁ K₂ h X u x a) then
    ∑ a : Fin T, ENNReal.ofReal (nwWeight K₁ K₂ h X u x a) • Measure.dirac (Y a)
  else Measure.dirac 0

/-- `nwCondMeasure` is unconditionally a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureNwCondMeasure (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) :
    IsProbabilityMeasure (nwCondMeasure K₁ K₂ h X Y u x) := by
  classical
  refine ⟨?_⟩; rw [nwCondMeasure]; split_ifs with hcond
  · rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hcond.2 a),
      sum_nwWeight_eq_one hcond.1.ne', ENNReal.ofReal_one]
  · simp

/-- On `0 < nwDenomSum` with `K₁, K₂ ≥ 0`, `nwCondMeasure` is the weighted Dirac mixture. -/
theorem nwCondMeasure_of_pos {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v)
    {h : ℝ} {T : ℕ} {X : Fin T → ℋ} (Y : Fin T → ℝ) {u : ℝ} {x : ℋ}
    (hpos : 0 < nwDenomSum K₁ K₂ h X u x) : nwCondMeasure K₁ K₂ h X Y u x =
      ∑ a : Fin T, ENNReal.ofReal (nwWeight K₁ K₂ h X u x a) • Measure.dirac (Y a) := by
  classical
  rw [nwCondMeasure]; split_ifs with hc <;>
    first | rfl | exact (hc ⟨hpos, nwWeight_nonneg hK₁ hK₂ h X u x⟩).elim

/-- On `nwDenomSum ≤ 0`, `nwCondMeasure` falls back to `Measure.dirac 0`. -/
theorem nwCondMeasure_of_nonpos (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (hnp : nwDenomSum K₁ K₂ h X u x ≤ 0) :
    nwCondMeasure K₁ K₂ h X Y u x = Measure.dirac 0 := by
  classical
  rw [nwCondMeasure]; split_ifs with hc <;> first | exact (not_lt_of_ge hnp hc.1).elim | rfl

/-- Weighted indicator sum `F̂_t(y | x) = ∑_{a < T} ω_a(u, x) 1_{Y_a ≤ y}`. -/
def nwCdfSum (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (y : ℝ) : ℝ := by
  classical exact ∑ a : Fin T, nwWeight K₁ K₂ h X u x a * (if Y a ≤ y then 1 else 0)

/-- When `0 < nwDenomSum` and `K₁, K₂ ≥ 0`, `cdf (nwCondMeasure …) y = nwCdfSum … y`. -/
theorem cdf_nwCondMeasure_eq_nwCdfSum {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v)
    (hK₂ : ∀ v, 0 ≤ K₂ v) {h : ℝ} {T : ℕ} {X : Fin T → ℋ} (Y : Fin T → ℝ) {u : ℝ} {x : ℋ}
    (hpos : 0 < nwDenomSum K₁ K₂ h X u x) (y : ℝ) :
    cdf (nwCondMeasure K₁ K₂ h X Y u x) y = nwCdfSum K₁ K₂ h X Y u x y := by
  classical
  rw [cdf_eq_real, Measure.real, nwCondMeasure_of_pos hK₁ hK₂ Y hpos, finset_sum_measure_apply,
    nwCdfSum]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic]
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hya : Y a ≤ y <;> simp [hya]))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (nwWeight_nonneg hK₁ hK₂ h X u x a)]
  by_cases hya : Y a ≤ y <;> simp [hya]

/-- Algebraic decomposition `F̂(y | x) - F = Z(y, x) / J(u, x)` on `0 < nwDenomSum`. -/
theorem nwCdfSum_sub_eq_div_nwJ {K₁ K₂ : ℝ → ℝ} {h φh : ℝ} {T : ℕ} {X : Fin T → ℋ}
    (Y : Fin T → ℝ) {u : ℝ} {x : ℋ} (hpos : 0 < nwDenomSum K₁ K₂ h X u x)
    (hscale : (T : ℝ) * h * φh ≠ 0) (y F : ℝ) :
    nwCdfSum K₁ K₂ h X Y u x y - F = ((1 / ((T : ℝ) * h * φh)) *
      ∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) * scaledKernel K₂ h (dist x (X a)) *
        ((if Y a ≤ y then (1 : ℝ) else 0) - F)) / nwJ K₁ K₂ h φh X u x := by
  classical
  have hlhs : nwCdfSum K₁ K₂ h X Y u x y - F =
      (∑ a : Fin T, scaledKernel K₁ h (u - rescaledTime T a) * scaledKernel K₂ h (dist x (X a)) *
        ((if Y a ≤ y then (1 : ℝ) else 0) - F)) / nwDenomSum K₁ K₂ h X u x := by
    calc nwCdfSum K₁ K₂ h X Y u x y - F
        = nwCdfSum K₁ K₂ h X Y u x y - (∑ a : Fin T, nwWeight K₁ K₂ h X u x a) * F := by
            rw [sum_nwWeight_eq_one hpos.ne', one_mul]
      _ = ∑ a : Fin T, nwWeight K₁ K₂ h X u x a * ((if Y a ≤ y then 1 else 0) - F) := by
            simp only [nwCdfSum, Finset.sum_mul, ← Finset.sum_sub_distrib, mul_sub]
      _ = _ := by simp only [nwWeight, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hlhs, nwJ, one_div_mul_eq_div, one_div_mul_eq_div, div_div_div_cancel_right₀ hscale]

/-- Nadaraya–Watson conditional mean estimator `m̂(u, x)` defined as the mean of `nwCondMeasure`. -/
def nwMean (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) :
    ℝ := ∫ y, y ∂(nwCondMeasure K₁ K₂ h X Y u x)

/-- Weighted response sum `∑_{a < T} ω_a(u, x) Y_a`. -/
def nwMeanSum (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ)
    (x : ℋ) : ℝ := ∑ a : Fin T, nwWeight K₁ K₂ h X u x a * Y a

/-- Definitional unfolding of `nwMeanSum`. -/
theorem nwMeanSum_def (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ)
    (x : ℋ) : nwMeanSum K₁ K₂ h X Y u x = ∑ a : Fin T, nwWeight K₁ K₂ h X u x a * Y a := rfl

/-- `id : ℝ → ℝ` is unconditionally integrable under `nwCondMeasure`. -/
theorem integrable_id_nwCondMeasure (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) :
    Integrable id (nwCondMeasure K₁ K₂ h X Y u x) := by
  classical
  rw [nwCondMeasure]; split_ifs with hcond
  · exact (integral_finset_sum_smul_dirac Finset.univ (nwWeight K₁ K₂ h X u x)
      (fun a _ ↦ hcond.2 a) Y id).1
  · exact integrable_dirac (f := id) (by simp)

/-- For nonnegative kernels `K₁, K₂`, `nwMean` coincides everywhere with `nwMeanSum`. -/
theorem nwMean_eq_nwMeanSum {K₁ K₂ : ℝ → ℝ} (hK₁ : ∀ v, 0 ≤ K₁ v) (hK₂ : ∀ v, 0 ≤ K₂ v)
    (h : ℝ) {T : ℕ} (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) :
    nwMean K₁ K₂ h X Y u x = nwMeanSum K₁ K₂ h X Y u x := by
  rcases lt_or_ge 0 (nwDenomSum K₁ K₂ h X u x) with hpos | hnp
  · rw [nwMean, nwCondMeasure_of_pos hK₁ hK₂ Y hpos, nwMeanSum]
    exact (integral_finset_sum_smul_dirac Finset.univ (nwWeight K₁ K₂ h X u x)
      (fun a _ ↦ nwWeight_nonneg hK₁ hK₂ h X u x a) Y id).2
  · have hzero : nwDenomSum K₁ K₂ h X u x = 0 :=
      le_antisymm hnp (nwDenomSum_nonneg hK₁ hK₂ h X u x)
    rw [nwMean, nwCondMeasure_of_nonpos K₁ K₂ h X Y u x hnp, integral_dirac, nwMeanSum]
    exact (Finset.sum_eq_zero fun a _ ↦ by simp [nwWeight, hzero]).symm

/-- If `|Y a| ≤ M` for all `a : Fin T` (`0 ≤ M`), `nwCondMeasure` assigns mass `1` to `[-M, M]`. -/
theorem nwCondMeasure_Icc_eq_one (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) {Y : Fin T → ℝ} {M : ℝ} (hM : 0 ≤ M) (hY : ∀ a : Fin T, |Y a| ≤ M)
    (u : ℝ) (x : ℋ) : (nwCondMeasure K₁ K₂ h X Y u x) (Set.Icc (-M) M) = 1 := by
  classical
  rw [nwCondMeasure]; split_ifs with hcond
  · rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc]
    rw [show ∑ a : Fin T, ENNReal.ofReal (nwWeight K₁ K₂ h X u x a) *
          (Set.Icc (-M) M).indicator 1 (Y a) =
        ∑ a : Fin T, ENNReal.ofReal (nwWeight K₁ K₂ h X u x a) from
      Finset.sum_congr rfl fun a _ ↦ by simp [abs_le.mp (hY a)],
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hcond.2 a),
      sum_nwWeight_eq_one hcond.1.ne', ENNReal.ofReal_one]
  · simp [Measure.dirac_apply' _ measurableSet_Icc, show (0 : ℝ) ∈ Set.Icc (-M) M from
      ⟨by linarith, hM⟩]

/-- Leave-one-out conditional mean estimator `m̂_i(u, x) = ∑_{a ≠ i} ω_a(u, x) Y_a`. -/
def nwLeaveOneOutMean (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (i : Fin T) : ℝ :=
  ∑ a ∈ Finset.univ.erase i, nwWeight K₁ K₂ h X u x a * Y a

/-- Splitting `nwMeanSum` into `nwLeaveOneOutMean` plus the `i`-th weighted observation. -/
theorem nwLeaveOneOutMean_add_eq_nwMeanSum (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (u : ℝ) (x : ℋ) (i : Fin T) :
    nwLeaveOneOutMean K₁ K₂ h X Y u x i + nwWeight K₁ K₂ h X u x i * Y i =
      nwMeanSum K₁ K₂ h X Y u x :=
  Finset.sum_erase_add Finset.univ (fun a ↦ nwWeight K₁ K₂ h X u x a * Y a) (Finset.mem_univ i)

/-- Weighted quadratic leave-one-out cross-validation criterion. -/
def nwCrossValidation (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) (gTilde : ℋ → ℝ) (u : ℝ) (x : ℋ) : ℝ :=
  (1 / (T : ℝ)) * ∑ i : Fin T, (Y i - nwLeaveOneOutMean K₁ K₂ h X Y u x i) ^ 2 * gTilde (X i)

/-- Global uniform cross-validation weight `g̃(z) = 1`. -/
def cvUniformWeight : ℋ → ℝ := fun _ ↦ 1

/-- Data-driven local ball cross-validation weight `ĝ(z, x) = 1_{dist z x ≤ h}`. -/
def cvLocalBallWeight (x : ℋ) (h : ℝ) : ℋ → ℝ := by
  classical exact fun z ↦ if dist z x ≤ h then 1 else 0

/-- Nonnegativity of `nwCrossValidation` for nonnegative weights `gTilde`. -/
theorem nwCrossValidation_nonneg (K₁ K₂ : ℝ → ℝ) (h : ℝ) {T : ℕ}
    (X : Fin T → ℋ) (Y : Fin T → ℝ) {gTilde : ℋ → ℝ}
    (hg : ∀ i : Fin T, 0 ≤ gTilde (X i)) (u : ℝ) (x : ℋ) :
    0 ≤ nwCrossValidation K₁ K₂ h X Y gTilde u x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hg i))

end NWEstimators

/-- Symmetric, nonnegative, compactly supported, Lipschitz time kernel `K₁` normalized to unit
mass on `ℝ`. -/
structure IsSymmetricTimeKernel (K₁ : ℝ → ℝ) (C₁ L₁ : ℝ) : Prop where
  C₁_pos : 0 < C₁
  L₁_nonneg : 0 ≤ L₁
  nonneg : ∀ v : ℝ, 0 ≤ K₁ v
  symm : ∀ v : ℝ, K₁ (-v) = K₁ v
  support_subset : ∀ v : ℝ, C₁ < |v| → K₁ v = 0
  lipschitz : ∀ v v' : ℝ, |K₁ v - K₁ v'| ≤ L₁ * |v - v'|
  integral_eq_one : ∫ z : ℝ, K₁ z = 1

section TimeKernel
variable {K₁ : ℝ → ℝ} {C₁ L₁ : ℝ}

/-- Every `IsSymmetricTimeKernel` is continuous on `ℝ`. -/
theorem IsSymmetricTimeKernel.continuous (h : IsSymmetricTimeKernel K₁ C₁ L₁) : Continuous K₁ :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L₁) fun x y ↦ by
    rw [Real.coe_toNNReal L₁ h.L₁_nonneg, Real.dist_eq, Real.dist_eq]
    exact h.lipschitz x y).continuous

/-- Every `IsSymmetricTimeKernel` vanishes at `±C₁` and is bounded above by `L₁ * C₁`. -/
theorem IsSymmetricTimeKernel.le_mul (h : IsSymmetricTimeKernel K₁ C₁ L₁) (v : ℝ) :
    K₁ v ≤ L₁ * C₁ := by
  by_cases hv : C₁ < |v|
  · rw [h.support_subset v hv]; exact mul_nonneg h.L₁_nonneg h.C₁_pos.le
  · push Not at hv
    have hK₁_C₁ : K₁ C₁ = 0 := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := (h.continuous.tendsto C₁).comp (by simpa using tendsto_const_nhds.add h0 :
        Tendsto (fun n : ℕ ↦ C₁ + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 C₁))
      rw [Function.comp_def, show (fun n : ℕ ↦ K₁ (C₁ + (1 : ℝ) / ((n : ℝ) + 1))) = fun _ ↦ 0 by
        ext n; apply h.support_subset
        rw [abs_of_pos (by linarith [h.C₁_pos, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])]
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have habs_v : K₁ (|v|) = K₁ v := by
      rcases le_total 0 v with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, h.symm]
    have hlip := h.lipschitz (|v|) C₁
    rw [hK₁_C₁, sub_zero, abs_of_nonneg (h.nonneg _),
      abs_of_nonpos (sub_nonpos.mpr hv), neg_sub, habs_v] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v]) h.L₁_nonneg)

/-- Every `IsSymmetricTimeKernel` is Lebesgue integrable on `ℝ`. -/
theorem IsSymmetricTimeKernel.integrable (h : IsSymmetricTimeKernel K₁ C₁ L₁) :
    Integrable K₁ volume := by
  refine ((integrableOn_const (C := L₁ * C₁) (s := Set.Icc (-C₁) C₁) (μ := volume)
    measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc).mono'
    h.continuous.measurable.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (h.nonneg v)]
  by_cases hv : v ∈ Set.Icc (-C₁) C₁
  · simpa [hv] using h.le_mul v
  · simp [hv, h.support_subset v (lt_of_not_ge fun hle ↦ hv (abs_le.mp hle))]

/-- Symmetry of `K₁` forces `∫ z, z * K₁ z = 0`. -/
theorem IsSymmetricTimeKernel.first_moment_eq_zero (h : IsSymmetricTimeKernel K₁ C₁ L₁) :
    ∫ z : ℝ, z * K₁ z = 0 := by
  have hneg : ∫ z : ℝ, (-z) * K₁ (-z) = ∫ z : ℝ, z * K₁ z := by
    simpa using (MeasureTheory.integral_neg_eq_self (fun z : ℝ ↦ z * K₁ z) volume)
  simp only [h.symm, neg_mul, integral_neg] at hneg; linarith

/-- The integral of `K₁` over `[-C₁, C₁]` equals `1`. -/
theorem IsSymmetricTimeKernel.setIntegral_Icc_eq_one (h : IsSymmetricTimeKernel K₁ C₁ L₁) :
    ∫ z in Set.Icc (-C₁) C₁, K₁ z = 1 := by
  rw [← integral_indicator measurableSet_Icc, ← h.integral_eq_one]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Set.Icc (-C₁) C₁
  · simp [hz]
  · simp [hz, h.support_subset z (lt_of_not_ge fun hle ↦ hz (abs_le.mp hle))]

end TimeKernel

/-- Type-II space kernel `K₂` supported on `[0, 1]` with `0 < K₂ 0`, `K₂ 1 = 0`, negative
derivative `K₂' ∈ [C₁', C₂']` (`C₂' < 0`) on `[0, 1]`, Lipschitz continuity on `[0, 1]`, and unit
integral on `[0, 1]`. -/
structure IsTypeIISpaceKernel (K₂ K₂' : ℝ → ℝ) (C₁' C₂' L₂ : ℝ) : Prop where
  C₁'_le_C₂' : C₁' ≤ C₂'
  C₂'_neg : C₂' < 0
  L₂_nonneg : 0 ≤ L₂
  nonneg : ∀ v : ℝ, 0 ≤ K₂ v
  support_subset : ∀ v : ℝ, v ∉ Set.Icc (0 : ℝ) 1 → K₂ v = 0
  pos_zero : 0 < K₂ 0
  zero_at_one : K₂ 1 = 0
  hasDerivWithinAt : ∀ v ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt K₂ (K₂' v) (Set.Icc 0 1) v
  deriv_lower : ∀ v ∈ Set.Icc (0 : ℝ) 1, C₁' ≤ K₂' v
  deriv_upper : ∀ v ∈ Set.Icc (0 : ℝ) 1, K₂' v ≤ C₂'
  lipschitz_Icc : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ v' ∈ Set.Icc (0 : ℝ) 1,
    |K₂ v - K₂ v'| ≤ L₂ * |v - v'|
  integral_eq_one : ∫ z in Set.Icc (0 : ℝ) 1, K₂ z = 1

section SpaceKernel
variable {K₂ K₂' : ℝ → ℝ} {C₁' C₂' L₂ : ℝ}

/-- Because `K₂ 1 = 0` and `K₂ = 0` on `(1, ∞)`, Lipschitz continuity on `[0, 1]` extends to all
`u, v ∈ [0, ∞)` — covering every semi-metric input `dist x z / h`. -/
theorem IsTypeIISpaceKernel.abs_sub_le_on_Ici (h : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : |K₂ u - K₂ v| ≤ L₂ * |u - v| := by
  by_cases hu1 : u ≤ 1
  · by_cases hv1 : v ≤ 1
    · exact h.lipschitz_Icc u ⟨hu, hu1⟩ v ⟨hv, hv1⟩
    · rw [h.support_subset v fun hm ↦ not_le_of_gt (lt_of_not_ge hv1) hm.2, sub_zero,
        ← sub_zero (K₂ u), ← h.zero_at_one]
      refine (h.lipschitz_Icc u ⟨hu, hu1⟩ 1 ⟨zero_le_one, le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left ?_ h.L₂_nonneg)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have hKu : K₂ u = 0 := h.support_subset u fun hm ↦ not_le_of_gt (lt_of_not_ge hu1) hm.2
    by_cases hv1 : v ≤ 1
    · rw [hKu, zero_sub, abs_neg, ← sub_zero (K₂ v), ← h.zero_at_one]
      refine (h.lipschitz_Icc v ⟨hv, hv1⟩ 1 ⟨zero_le_one, le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left ?_ h.L₂_nonneg)
      rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
    · simp [hKu, h.support_subset v fun hm ↦ not_le_of_gt (lt_of_not_ge hv1) hm.2,
        mul_nonneg h.L₂_nonneg (abs_nonneg _)]

/-- Every `IsTypeIISpaceKernel` is continuous away from `0`, hence Borel measurable on `ℝ`. -/
theorem IsTypeIISpaceKernel.measurable (h : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) :
    Measurable K₂ := by
  refine measurable_of_continuousOn_compl_singleton 0 fun v hv ↦ ?_
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hv) with hlt | hgt
  · refine ContinuousAt.continuousWithinAt ((continuousAt_const (y := (0 : ℝ))).congr ?_)
    filter_upwards [Iio_mem_nhds hlt] with z hz
    exact (h.support_subset z fun hmem ↦ not_lt_of_ge hmem.1 hz).symm
  · have hlip : LipschitzOnWith (Real.toNNReal L₂) K₂ (Set.Ici 0) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Real.coe_toNNReal L₂ h.L₂_nonneg, Real.dist_eq, Real.dist_eq]
        exact h.abs_sub_le_on_Ici hx hy
    exact (hlip.continuousOn.continuousAt (Ici_mem_nhds hgt)).continuousWithinAt

/-- Mean-value lower bound on `[0, 1]`: `(-C₂') * (1 - u) ≤ K₂ u`. -/
theorem IsTypeIISpaceKernel.neg_C₂'_mul_one_sub_le (h : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : (-C₂') * (1 - u) ≤ K₂ u := by
  have hcont : ContinuousOn K₂ (Set.Icc u 1) := fun x hx ↦
    ((h.hasDerivWithinAt x ⟨hu.1.trans hx.1, hx.2⟩).continuousWithinAt).mono
      (Set.Icc_subset_Icc_left hu.1)
  let B : ℝ → ℝ := fun x ↦ K₂ u + C₂' * (x - u)
  have hB_deriv : ∀ x ∈ Set.Ico u 1, HasDerivWithinAt B C₂' (Set.Ici x) x := fun x _ ↦
    (by simpa [B] using (((hasDerivAt_id x).sub_const u).const_mul C₂').const_add (K₂ u) :
      HasDerivAt B C₂' x).hasDerivWithinAt
  have hK_deriv : ∀ x ∈ Set.Ico u 1, HasDerivWithinAt K₂ (K₂' x) (Set.Ici x) x := fun x hx ↦
    (h.hasDerivWithinAt x ⟨hu.1.trans hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hu.1.trans hx.1, hx.2⟩)
  have hle := image_le_of_deriv_right_le_deriv_boundary hcont hK_deriv (by simp [B])
    (by fun_prop) hB_deriv (fun x hx ↦ h.deriv_upper x ⟨hu.1.trans hx.1, hx.2.le⟩) ⟨hu.2, le_rfl⟩
  simp only [B, h.zero_at_one] at hle; linarith

/-- Global upper bound `K₂ v ≤ K₂ 0` deduced from negativity of `K₂'` on `[0, 1]`. -/
theorem IsTypeIISpaceKernel.le_at_zero (h : IsTypeIISpaceKernel K₂ K₂' C₁' C₂' L₂) (v : ℝ) :
    K₂ v ≤ K₂ 0 := by
  by_cases hv : v ∈ Set.Icc (0 : ℝ) 1
  · have hcont : ContinuousOn K₂ (Set.Icc 0 v) := fun x hx ↦
      ((h.hasDerivWithinAt x ⟨hx.1, hx.2.trans hv.2⟩).continuousWithinAt).mono
        (Set.Icc_subset_Icc_right hv.2)
    have hK_deriv : ∀ x ∈ Set.Ico 0 v, HasDerivWithinAt K₂ (K₂' x) (Set.Ici x) x := fun x hx ↦
      (h.hasDerivWithinAt x ⟨hx.1, hx.2.le.trans hv.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hx.1, hx.2.trans_le hv.2⟩)
    exact image_le_of_deriv_right_le_deriv_boundary hcont hK_deriv (B := fun _ ↦ K₂ 0)
      (B' := fun _ ↦ 0) le_rfl continuousOn_const
      (fun x _ ↦ hasDerivWithinAt_const x (Set.Ici x) (K₂ 0))
      (fun x hx ↦ (h.deriv_upper x ⟨hx.1, hx.2.le.trans hv.2⟩).trans h.C₂'_neg.le) ⟨hv.1, le_rfl⟩
  · rw [h.support_subset v hv]; exact h.pos_zero.le

end SpaceKernel

/-- Small-ball probability condition on a nonempty covariate region `S ⊆ ℋ` and local radii
`(0, h₀]`. -/
structure IsSmallBallProcess {ℋ : Type*} [PseudoMetricSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (Xstat : ℝ → ∀ T : ℕ, Fin T → Ω T → ℋ) (μ : ∀ T : ℕ, Measure (Ω T))
    (S : Set ℋ) (φ : ℝ → ℝ) (ψ : ℋ → ℝ) (h₀ C_low C_high ψ_min ψ_max : ℝ) : Prop where
  S_nonempty : S.Nonempty
  h₀_pos : 0 < h₀
  C_low_pos : 0 < C_low
  C_low_le_C_high : C_low ≤ C_high
  ψ_min_pos : 0 < ψ_min
  ψ_min_le_ψ_max : ψ_min ≤ ψ_max
  ψ_bounds : ∀ x ∈ S, ψ_min ≤ ψ x ∧ ψ x ≤ ψ_max
  φ_pos : ∀ h ∈ Set.Ioc 0 h₀, 0 < φ h
  tendsto_φ_zero : Tendsto φ (𝓝[>] 0) (𝓝 0)
  smallBall_lower : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ h ∈ Set.Ioc 0 h₀,
    ∀ (T : ℕ) (t : Fin T), C_low * φ h * ψ x ≤ (μ T).real {ω | dist x (Xstat u T t ω) ≤ h}
  smallBall_upper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ h ∈ Set.Ioc 0 h₀,
    ∀ (T : ℕ) (t : Fin T), (μ T).real {ω | dist x (Xstat u T t ω) ≤ h} ≤ C_high * φ h * ψ x

/-- Ferraty–Vieu volumetric small-ball scaling condition `c_φ * φ h ≤ ∫_[0,1] φ(s * h) ds` on
`(0, h₀]` (`0 < c_φ`). -/
structure HasVolumetricSmallBall (φ : ℝ → ℝ) (h₀ c_φ : ℝ) : Prop where
  c_φ_pos : 0 < c_φ
  integrableOn_φ_scale : ∀ h ∈ Set.Ioc 0 h₀, IntegrableOn (fun s : ℝ ↦ φ (s * h)) (Set.Icc 0 1)
  integral_φ_ge : ∀ h ∈ Set.Ioc 0 h₀, c_φ * φ h ≤ ∫ s in Set.Icc (0 : ℝ) 1, φ (s * h)

/-- Bandwidth regularity condition: `h T > 0` eventually, `h T → 0`, and
`√T * h T * φ (h T) → ∞`. -/
structure IsRegularBandwidth (h : ℕ → ℝ) (φ : ℝ → ℝ) : Prop where
  eventually_pos : ∀ᶠ T in atTop, 0 < h T
  tendsto_zero : Tendsto h atTop (𝓝 0)
  tendsto_rate_atTop : Tendsto (fun T : ℕ ↦ √(T : ℝ) * h T * φ (h T)) atTop atTop

/-- Under `IsRegularBandwidth`, `h T` eventually enters `(0, h₀]` for every `h₀ > 0`. -/
theorem IsRegularBandwidth.eventually_mem_Ioc {h : ℕ → ℝ} {φ : ℝ → ℝ}
    (hb : IsRegularBandwidth h φ) {h₀ : ℝ} (hh₀ : 0 < h₀) : ∀ᶠ T in atTop, h T ∈ Set.Ioc 0 h₀ :=
  (hb.eventually_pos.and (hb.tendsto_zero.eventually (Iic_mem_nhds hh₀))).mono fun _ hp ↦ hp

/-- Under `IsRegularBandwidth`, `(T : ℝ) * h T * φ (h T) → ∞`. -/
theorem IsRegularBandwidth.tendsto_mul_atTop {h : ℕ → ℝ} {φ : ℝ → ℝ}
    (hb : IsRegularBandwidth h φ) : Tendsto (fun T : ℕ ↦ (T : ℝ) * h T * φ (h T)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hb.tendsto_rate_atTop
  filter_upwards [eventually_ge_atTop 1, hb.tendsto_rate_atTop.eventually_gt_atTop 0]
    with T hT1 hrate_pos
  have hT_pos : (0 : ℝ) < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT1)
  have hφ_pos : 0 < h T * φ (h T) :=
    pos_of_mul_pos_right (by simpa [mul_assoc] using hrate_pos) hT_pos.le
  have hsqrt_le : √(T : ℝ) ≤ (T : ℝ) := by
    calc √(T : ℝ) ≤ √(T : ℝ) * √(T : ℝ) := le_mul_of_one_le_right hT_pos.le
          (Real.one_le_sqrt.mpr (by exact_mod_cast hT1))
      _ = (T : ℝ) := Real.mul_self_sqrt (by positivity)
  nlinarith

/-- Regular conditional distribution kernel `πStar` of `Y_{a,T} | X_{a,T}` with joint space-time
Lipschitz conditional CDF. -/
structure IsLipschitzCondLaw {ℋ : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ]
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (X : ∀ T : ℕ, Fin T → Ω T → ℋ) (Y : ∀ T : ℕ, Fin T → Ω T → ℝ)
    (μ : ∀ T : ℕ, Measure (Ω T)) (πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ) (L_F : ℝ) : Prop where
  measurable_X : ∀ (T : ℕ) (a : Fin T), Measurable (X T a)
  measurable_Y : ∀ (T : ℕ) (a : Fin T), Measurable (Y T a)
  isMarkov : ∀ (T : ℕ) (a : Fin T), IsMarkovKernel (πStar T a)
  cond_law : ∀ (T : ℕ) (a : Fin T) {A : Set ℋ} {B : Set ℝ}, MeasurableSet A → MeasurableSet B →
    (μ T) (X T a ⁻¹' A ∩ Y T a ⁻¹' B) = ∫⁻ ω in X T a ⁻¹' A, πStar T a (X T a ω) B ∂(μ T)
  L_F_nonneg : 0 ≤ L_F
  cdf_lipschitz : ∀ (T : ℕ) (a t : Fin T) (x x' : ℋ) (y : ℝ),
    |cdf (πStar T a x) y - cdf (πStar T t x') y| ≤
      L_F * (dist x x' + |rescaledTime T a - rescaledTime T t|)

/-- Conditional indicator tower identity under `IsLipschitzCondLaw`. -/
theorem IsLipschitzCondLaw.integral_mul_indicator_le_eq_cdf {ℋ : Type*}
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {X : ∀ T : ℕ, Fin T → Ω T → ℋ} {Y : ∀ T : ℕ, Fin T → Ω T → ℝ}
    {μ : ∀ T : ℕ, Measure (Ω T)}
    {πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ} {L_F : ℝ}
    (h : IsLipschitzCondLaw X Y μ πStar L_F) (T : ℕ) (a : Fin T) (y : ℝ)
    {g : ℋ → ℝ} (hg_meas : Measurable g) :
    (∫ ω, g (X T a ω) * (if Y T a ω ≤ y then 1 else 0) ∂(μ T)) =
      ∫ ω, g (X T a ω) * cdf (πStar T a (X T a ω)) y ∂(μ T) := by
  classical
  have hmk : IsMarkovKernel (πStar T a) := h.isMarkov T a; have hX := h.measurable_X T a
  have hEY : MeasurableSet (Y T a ⁻¹' Set.Iic y) := (h.measurable_Y T a) measurableSet_Iic
  set P_X : Measure ℋ := Measure.map (X T a) (μ T)
  set Q₁ : Measure ℋ := Measure.map (X T a) ((μ T).restrict (Y T a ⁻¹' Set.Iic y))
  set κy : ℋ → ℝ≥0∞ := fun x ↦ πStar T a x (Set.Iic y)
  have hκ_meas : Measurable κy := Kernel.measurable_coe (πStar T a) measurableSet_Iic
  set Q₂ : Measure ℋ := P_X.withDensity κy
  have hQ_eq : Q₁ = Q₂ := by
    ext A hA
    rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA),
      h.cond_law T a hA measurableSet_Iic, withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_map (hκ_meas.indicator hA) hX, ← lintegral_indicator (hX hA)]
    exact lintegral_congr fun ω ↦ by by_cases hω : X T a ω ∈ A <;> simp [κy, hω]
  have hint_Q₁ : ∫ x, g x ∂Q₁ = ∫ ω, g (X T a ω) * (if Y T a ω ≤ y then 1 else 0) ∂(μ T) := by
    rw [integral_map hX.aemeasurable hg_meas.aestronglyMeasurable, ← integral_indicator hEY]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      by_cases hω : Y T a ω ≤ y <;> simp [hω])
  have hint_Q₂ : ∫ x, g x ∂Q₂ = ∫ ω, g (X T a ω) * cdf (πStar T a (X T a ω)) y ∂(μ T) := by
    rw [integral_withDensity_eq_integral_toReal_smul hκ_meas
      (Eventually.of_forall fun x ↦ measure_lt_top (πStar T a x) (Set.Iic y))]
    let φ : ℋ → ℝ := fun z ↦ (κy z).toReal • g z
    have hφ_meas : Measurable φ := (ENNReal.measurable_toReal.comp hκ_meas).smul hg_meas
    change ∫ x, φ x ∂(Measure.map (X T a) (μ T)) = _
    rw [integral_map hX.aemeasurable hφ_meas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have : IsProbabilityMeasure (πStar T a (X T a ω)) :=
      @IsMarkovKernel.isProbabilityMeasure _ _ _ _ _ hmk (X T a ω)
    simp only [φ, smul_eq_mul, mul_comm, cdf_eq_real, Measure.real, κy]
  rw [← hint_Q₁, ← hint_Q₂, hQ_eq]

/-- True conditional mean function `m^\star_t(x) = ∫ y, y ∂(πStar T t x)` induced by `πStar`. -/
def condKernelMean {ℋ : Type*} [MeasurableSpace ℋ] (πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ)
    (T : ℕ) (t : Fin T) (x : ℋ) : ℝ := ∫ y, y ∂(πStar T t x)

/-- Definitional unfolding of `condKernelMean`. -/
theorem condKernelMean_def {ℋ : Type*} [MeasurableSpace ℋ] (πStar : ∀ T : ℕ, Fin T → Kernel ℋ ℝ)
    (T : ℕ) (t : Fin T) (x : ℋ) : condKernelMean πStar T t x = ∫ y, y ∂(πStar T t x) := rfl

/-- Bernstein big-block sequence condition (`0 < q T`, `q T → ∞`, `q T / √(T h φ(h)) → 0`). -/
structure IsBlockingSeq (h : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℕ → ℕ) : Prop where
  pos : ∀ T : ℕ, 0 < q T
  tendsto_atTop : Tendsto (fun T : ℕ ↦ (q T : ℝ)) atTop atTop
  tendsto_div_sqrt_zero :
    Tendsto (fun T : ℕ ↦ (q T : ℝ) / √((T : ℝ) * h T * φ (h T))) atTop (𝓝 0)

/-! ### 4. Unit-Interval `L²` Fourier Basis and Measure -/

/-- Trigonometric basis on `[0, 1]`: `√2 sin(π j τ)` (odd `j`) and `√2 cos(π j τ)` (even `j`). -/
def fourierBasisFn (j : ℕ) (τ : ℝ) : ℝ :=
  if Odd j then √2 * Real.sin (Real.pi * (j : ℝ) * τ) else √2 * Real.cos (Real.pi * (j : ℝ) * τ)

/-- Continuity of `fourierBasisFn j`. -/
theorem continuous_fourierBasisFn (j : ℕ) : Continuous (fourierBasisFn j) := by
  unfold fourierBasisFn; split_ifs <;> fun_prop

/-- Pointwise bound `|fourierBasisFn j τ| ≤ √2`. -/
theorem abs_fourierBasisFn_le (j : ℕ) (τ : ℝ) : |fourierBasisFn j τ| ≤ √2 := by
  rw [fourierBasisFn]; split_ifs <;> rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exacts [mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _),
    mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)]

private theorem intervalIntegral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ τ in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * τ) = 0 := by
  set ω : ℝ := (k : ℝ) * Real.pi
  have hω_ne : ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero
  let F : ℝ → ℝ := fun τ ↦ Real.sin (ω * τ) / ω
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.cos (ω * τ)) τ := fun τ _ ↦ by
    simpa [F, mul_div_cancel_right₀ _ hω_ne] using (((hasDerivAt_id τ).const_mul ω).sin).div_const ω
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp [F, ω, Real.sin_int_mul_pi]

private theorem sqrt_two_mul_sqrt_two_mul (a b : ℝ) : √2 * a * (√2 * b) = 2 * a * b := by
  calc √2 * a * (√2 * b) = (√2 * √2) * a * b := by ring
    _ = 2 * a * b := by rw [Real.mul_self_sqrt zero_le_two]

private theorem fourierBasisFn_sq_eq (j : ℕ) (τ : ℝ) : (fourierBasisFn j τ) ^ 2 =
    if Odd j then 1 - Real.cos (((2 * (j : ℤ) : ℤ) : ℝ) * Real.pi * τ)
    else 1 + Real.cos (((2 * (j : ℤ) : ℤ) : ℝ) * Real.pi * τ) := by
  have hc := Real.cos_two_mul (Real.pi * (j : ℝ) * τ)
  have hs := Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ) * τ)
  rw [show ((2 * (j : ℤ) : ℤ) : ℝ) * Real.pi * τ = 2 * (Real.pi * (j : ℝ) * τ) by push_cast; ring]
  by_cases hodd : Odd j
  · simp [fourierBasisFn, hodd, mul_pow, Real.sq_sqrt zero_le_two]; linarith
  · simp [fourierBasisFn, hodd, mul_pow, Real.sq_sqrt zero_le_two]; linarith

/-- Every mode `fourierBasisFn j` with `1 ≤ j` has unit `L²([0, 1])` norm. -/
theorem integral_fourierBasisFn_sq_eq_one {j : ℕ} (hj : 1 ≤ j) :
    ∫ τ in Set.Icc (0 : ℝ) 1, (fourierBasisFn j τ) ^ 2 = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let k : ℤ := 2 * (j : ℤ); have hint_cos := intervalIntegral_cos_int_mul_pi (k := k) (by omega)
  have hci : IntervalIntegrable (fun τ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [fourierBasisFn_sq_eq]; by_cases hodd : Odd j <;> simp only [hodd, ↓reduceIte]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const hci,
      intervalIntegral.integral_const, sub_zero, one_smul]
    exact (sub_eq_self (a := (1 : ℝ))).mpr hint_cos
  · rw [intervalIntegral.integral_add intervalIntegrable_const hci,
      intervalIntegral.integral_const, sub_zero, one_smul]
    exact (add_eq_left (a := (1 : ℝ))).mpr hint_cos

/-- Distinct Fourier basis modes of the same parity (`1 ≤ i, j`, `i ≠ j`) are `L²` orthogonal. -/
theorem integral_fourierBasisFn_mul_eq_zero_of_same_parity {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (hpar : Odd i ↔ Odd j) :
    ∫ τ in Set.Icc (0 : ℝ) 1, fourierBasisFn i τ * fourierBasisFn j τ = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let km : ℤ := (i : ℤ) - (j : ℤ); let kp : ℤ := (i : ℤ) + (j : ℤ)
  have hcm := intervalIntegral_cos_int_mul_pi (k := km) (by omega)
  have hcp := intervalIntegral_cos_int_mul_pi (k := kp) (by omega)
  have hcim : IntervalIntegrable (fun τ : ℝ ↦ Real.cos ((km : ℝ) * Real.pi * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hcip : IntervalIntegrable (fun τ : ℝ ↦ Real.cos ((kp : ℝ) * Real.pi * τ)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have htrig : ∀ τ, fourierBasisFn i τ * fourierBasisFn j τ =
      if Odd i then Real.cos ((km : ℝ) * Real.pi * τ) - Real.cos ((kp : ℝ) * Real.pi * τ)
      else Real.cos ((km : ℝ) * Real.pi * τ) + Real.cos ((kp : ℝ) * Real.pi * τ) := fun τ ↦ by
    have hm := Real.cos_sub (Real.pi * (i : ℝ) * τ) (Real.pi * (j : ℝ) * τ)
    have hp := Real.cos_add (Real.pi * (i : ℝ) * τ) (Real.pi * (j : ℝ) * τ)
    rw [show Real.pi * (i : ℝ) * τ - Real.pi * (j : ℝ) * τ = (km : ℝ) * Real.pi * τ by
      simp [km]; ring] at hm
    rw [show Real.pi * (i : ℝ) * τ + Real.pi * (j : ℝ) * τ = (kp : ℝ) * Real.pi * τ by
      simp [kp]; ring] at hp
    by_cases hodd : Odd i
    · have hj' : Odd j := hpar.mp hodd
      simp only [fourierBasisFn, hodd, hj', ↓reduceIte, sqrt_two_mul_sqrt_two_mul]; linarith
    · have hj' : ¬ Odd j := fun hj0 ↦ hodd (hpar.mpr hj0)
      simp only [fourierBasisFn, hodd, hj', ↓reduceIte, sqrt_two_mul_sqrt_two_mul]; linarith
  simp_rw [htrig]; by_cases hodd : Odd i
  · simp [hodd, intervalIntegral.integral_sub hcim hcip, hcm, hcp]
  · simp [hodd, intervalIntegral.integral_add hcim hcip, hcm, hcp]

/-- Unit-interval Lebesgue measure `volume.restrict (Set.Icc 0 1)` underlying `L²([0, 1])`. -/
abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

end Papers.arxiv_2504_06453
end
