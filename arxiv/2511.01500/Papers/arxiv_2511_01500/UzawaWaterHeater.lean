module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2511_01500.CostFunctionals
public import Papers.arxiv_2511_01500.Errata

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Uzawa Algorithm, Numerical Stability, and Water Heater Case Study

Formalization of Sections IV and V of
`main.tex` (with standard Lean axioms):

1. **Algorithm 1 (Stochastic Uzawa)**: `MeanFieldPDMP.uzawaStepSize`,
   `MeanFieldPDMP.isRobbinsMonroStepSize_uzawa`, `MeanFieldPDMP.uzawaEmpGrad`,
   `MeanFieldPDMP.trajConsumptionProfile`, `MeanFieldPDMP.integral_uzawaEmpGrad`,
   `MeanFieldPDMP.inner_integral_uzawaEmpGrad_eq`,
   `MeanFieldPDMP.integral_norm_sq_uzawaEmpGrad_sub_le`, `MeanFieldPDMP.HasGateauxGrad`,
   `MeanFieldPDMP.uzawaIter`, `MeanFieldPDMP.existsUnique_isMaxOn_dual`,
   `MeanFieldPDMP.uzawa_ae_tendsto`, `MeanFieldPDMP.uzawa_tendsto_l2`, and
   `MeanFieldPDMP.uzawa_l2_rate_harmonic`.
2. **Numerical Scheme Stability (CFL & Jump-Rate)**: `MeanFieldPDMP.IsCFLStable`,
   `MeanFieldPDMP.IsJumpRateStable`, `MeanFieldPDMP.upwindAdvectStep`,
   `MeanFieldPDMP.explicitHJBStep`, `MeanFieldPDMP.explicitHJBStep_stable`,
   `MeanFieldPDMP.waterHeater_discretization_cfl_stable`, and
   `MeanFieldPDMP.waterHeater_discretization_jumpRateStable`.
3. **Water Heater Dynamics, Boundary Control & Signal Tracking**:
   `MeanFieldPDMP.waterHeaterDrift`, `MeanFieldPDMP.isDriftField_waterHeaterDrift`,
   `MeanFieldPDMP.charFlow_mem_Icc_waterHeater`,
   `MeanFieldPDMP.repairedBoundaryControl_comfort_rates`,
   `MeanFieldPDMP.survivalProb_repairedBoundary_lower_quarter_hour`,
   `MeanFieldPDMP.survivalProb_repairedBoundary_upper_quarter_hour`,
   `MeanFieldPDMP.whJumpHamiltonian_eq`, `MeanFieldPDMP.whJumpOptRate_eq`, and
   `MeanFieldPDMP.dualOptConsumption_quad_tracking_ae_eq`.
4. **Electricity Pricing & 3-Class Tariff Smoothing**: `MeanFieldPDMP.elecPriceCost`,
   `MeanFieldPDMP.stepTariff`, `MeanFieldPDMP.threeClassStaggeredTariff`,
   `MeanFieldPDMP.indivLawCost_elecPriceCost_eq`, `MeanFieldPDMP.threeClassAvg`,
   `MeanFieldPDMP.coupling_threeClassAvg_le`, `MeanFieldPDMP.aggCost_threeClassAvg_le`,
   `MeanFieldPDMP.aggCost_threeClassAvg_lt`, `MeanFieldPDMP.threeClassAvg_sup_le`,
   `MeanFieldPDMP.threeClassAvg_sup_lt_of_disjoint_peaks`, and
   `MeanFieldPDMP.threeClass_stepTariff_peak_reduction_witness`.

## Source correspondence

- `main.tex`, Section IV (`\label{s:Alg}`, L318–340): harmonic
  step size `\rho_k = a / (k + 1)`, empirical gradient `U_{k+1}`, CFL condition `B dt / dθ ≤ 1`,
  and jump-rate stability `dt ≤ 1 / (‖α*‖_∞ + ‖α̂‖_∞)`.
- `main.tex`, Section V (`\label{s:WH}`, L342–539): quadratic jump
  cost `l(x) = x² / 2`, signal tracking `\eqref{e:Kappa}`, water heater ODE `\eqref{eq:ODE}`,
  repaired boundary intensity `\eqref{e:alphaH}`, 15-minute switching probability, electricity cost,
  and 3-class staggered tariff peak smoothing.

## Formalization Notes

- Uses `Errata.repairedBoundaryIntensity` and `Errata.repairedBoundaryControl` fixing the swapped
  mode indices in the `[θ_min, θ_min + dθ]` branch of `\eqref{e:alphaH}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. Algorithm 1: Stochastic Uzawa Step Size, Empirical Gradient, and Convergence -/

section UzawaAlgorithm

/-- Harmonic Uzawa step-size schedule `ρ_k = a / (k + 1)` used in Algorithm 1. -/
def uzawaStepSize (a : ℝ) (k : ℕ) : ℝ :=
  a / ((k : ℝ) + 1)

/-- Defining equality for `uzawaStepSize`. -/
theorem uzawaStepSize_def (a : ℝ) (k : ℕ) :
    uzawaStepSize a k = a / ((k : ℝ) + 1) := by rfl

/-- Evaluation formula for `uzawaStepSize`. -/
@[simp, grind =]
theorem uzawaStepSize_apply (a : ℝ) (k : ℕ) :
    uzawaStepSize a k = a / ((k : ℝ) + 1) := by rfl

/-- Exact identification `uzawaStepSize a = ProbabilityTheory.polyStepSize a 1 1`. -/
theorem uzawaStepSize_eq_polyStepSize (a : ℝ) :
    uzawaStepSize a = ProbabilityTheory.polyStepSize a 1 1 := by
  ext k
  rw [uzawaStepSize_apply, ProbabilityTheory.polyStepSize_apply, Real.rpow_one]

/-- For every `a > 0`, `uzawaStepSize a` is a Robbins–Monro schedule. -/
theorem isRobbinsMonroStepSize_uzawa {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.IsRobbinsMonroStepSize (uzawaStepSize a) := by
  rw [uzawaStepSize_eq_polyStepSize]
  exact ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_one ha one_pos

/-- Empirical dual gradient estimator `U_{k+1} = (1 / M) ∑_{j=1}^M P_j - v` in `L²([0, T])`. -/
def uzawaEmpGrad {T : ℝ} {M : ℕ} (P_sample : Fin M → L2Interval T) (v : L2Interval T) :
    L2Interval T :=
  ((1 : ℝ) / (M : ℝ)) • (∑ j : Fin M, P_sample j) - v

/-- Defining equality for `uzawaEmpGrad`. -/
theorem uzawaEmpGrad_def {T : ℝ} {M : ℕ} (P_sample : Fin M → L2Interval T) (v : L2Interval T) :
    uzawaEmpGrad P_sample v = ((1 : ℝ) / (M : ℝ)) • (∑ j : Fin M, P_sample j) - v := by rfl

/-- Evaluation equality for `uzawaEmpGrad`. -/
@[simp, grind =]
theorem uzawaEmpGrad_apply {T : ℝ} {M : ℕ} (P_sample : Fin M → L2Interval T) (v : L2Interval T) :
    uzawaEmpGrad P_sample v = ((1 : ℝ) / (M : ℝ)) • (∑ j : Fin M, P_sample j) - v := by rfl

private lemma memLp_trajConsumption {I : Type*}
    {T C_p : ℝ} (hT : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {x : Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ} (hx : Measurable x) :
    MemLp (fun t ↦ p t ((equivDiscreteIdx I).symm (x (Set.projIcc 0 T hT t)).1)
      (x (Set.projIcc 0 T hT t)).2) 2 (volume.restrict (Set.Icc (0 : ℝ) T)) := by
  have hp_meas : Measurable (fun q : ℝ × (DiscreteIdx I × ℝ) ↦
      p q.1 ((equivDiscreteIdx I).symm q.2.1) q.2.2) := by
    refine Continuous.measurable (continuous_iff_continuousAt.mpr fun ⟨t, d, θ⟩ ↦ ?_)
    have hnhds : Set.univ ×ˢ ({d} ×ˢ (Set.univ : Set ℝ)) ∈ 𝓝 (t, d, θ) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem
        (Filter.prod_mem_prod ((isOpen_discrete _).mem_nhds rfl) Filter.univ_mem)
    have hcont : ContinuousOn (fun q : ℝ × (DiscreteIdx I × ℝ) ↦
        p q.1 ((equivDiscreteIdx I).symm q.2.1) q.2.2)
        (Set.univ ×ˢ ({d} ×ˢ (Set.univ : Set ℝ))) := by
      refine ((hp_cont ((equivDiscreteIdx I).symm d)).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn.congr ?_
      intro q hq
      have hqd : q.2.1 = d := hq.2.1
      dsimp only [Function.comp_apply]
      rw [hqd]
    exact hcont.continuousAt hnhds
  have hx_proj : Measurable (fun t : ℝ ↦ (t, x (Set.projIcc 0 T hT t))) :=
    measurable_id.prodMk (hx.comp continuous_projIcc.measurable)
  exact memLp_two_Icc_of_bdd (hp_meas.comp hx_proj).aestronglyMeasurable
    (fun t ht ↦ hp_bdd t ht _ _)

/-- Embeds a measurable consumption trajectory `t ↦ p(t, X_t)` into `L²([0, T])`. -/
def trajConsumptionProfile {I : Type*}
    (T : ℝ) (p : ℝ → I → ℝ → ℝ) (x : Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ) :
    L2Interval T := by
  classical
  exact dite (0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
      Measurable x ∧ ∃ C_p : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    (fun h ↦ (memLp_trajConsumption h.1 h.2.1 h.2.2.2.choose_spec h.2.2.1).toLp _)
    (fun _ ↦ 0)

/-- Almost-everywhere identification of `trajConsumptionProfile T p x` on `[0, T]`. -/
theorem trajConsumptionProfile_ae_eq {I : Type*}
    {T C_p : ℝ} (hT : 0 ≤ T) {p : ℝ → I → ℝ → ℝ}
    (hp_cont : ∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2))
    (hp_bdd : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C_p)
    {x : Set.Icc (0 : ℝ) T → DiscreteIdx I × ℝ} (hx : Measurable x) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      trajConsumptionProfile T p x t =
        p t ((equivDiscreteIdx I).symm (x (Set.projIcc 0 T hT t)).1)
          (x (Set.projIcc 0 T hT t)).2 := by
  classical
  have hex : 0 ≤ T ∧ (∀ i : I, Continuous (fun q : ℝ × ℝ ↦ p q.1 i q.2)) ∧
      Measurable x ∧ ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i θ, |p t i θ| ≤ C :=
    ⟨hT, hp_cont, hx, C_p, hp_bdd⟩
  have hdef : trajConsumptionProfile T p x =
      (memLp_trajConsumption hex.1 hex.2.1 hex.2.2.2.choose_spec hex.2.2.1).toLp _ := by
    unfold trajConsumptionProfile
    exact dite_eq_left hex
  filter_upwards [(memLp_trajConsumption hex.1 hex.2.1 hex.2.2.2.choose_spec
    hex.2.2.1).coeFn_toLp] with t ht
  rw [hdef, ht]

/-- **Unbiasedness of `uzawaEmpGrad`**: `𝔼[uzawaEmpGrad P_sample v] = expectedP - v`. -/
theorem integral_uzawaEmpGrad {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ} {M : ℕ} (hM : 0 < M)
    (P_sample : Fin M → Ω → L2Interval T)
    (hInt : ∀ j : Fin M, Integrable (P_sample j) μ)
    {expectedP : L2Interval T}
    (hMean : ∀ j : Fin M, ∫ ω, P_sample j ω ∂μ = expectedP)
    (v : L2Interval T) :
    ∫ ω, uzawaEmpGrad (fun j ↦ P_sample j ω) v ∂μ = expectedP - v := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hsum_int : Integrable (fun ω ↦ ((1 : ℝ) / (M : ℝ)) • ∑ j : Fin M, P_sample j ω) μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hInt j).smul ((1 : ℝ) / (M : ℝ))
  simp_rw [uzawaEmpGrad_apply]
  rw [integral_sub hsum_int (integrable_const v), integral_const, probReal_univ, one_smul,
    integral_smul, integral_finsetSum Finset.univ fun j _ ↦ hInt j]
  simp only [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ M expectedP, smul_smul]
  have hone : (1 : ℝ) / (M : ℝ) * (M : ℝ) = 1 := by field_simp [hM_ne]
  rw [hone, one_smul]

/-- Directional expectation identity matching `\eqref{def_DW}`:
`⟪𝔼[U_{k+1}], d⟫_ℝ = ∫_0^T (expectedP(t) - v(t)) d(t) dt`. -/
theorem inner_integral_uzawaEmpGrad_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℝ} {M : ℕ} (hM : 0 < M)
    (P_sample : Fin M → Ω → L2Interval T)
    (hInt : ∀ j : Fin M, Integrable (P_sample j) μ)
    {expectedP : L2Interval T}
    (hMean : ∀ j : Fin M, ∫ ω, P_sample j ω ∂μ = expectedP)
    (v d : L2Interval T) :
    ⟪∫ ω, uzawaEmpGrad (fun j ↦ P_sample j ω) v ∂μ, d⟫_ℝ =
      ∫ t in Set.Icc (0 : ℝ) T, (expectedP t - v t) * d t := by
  rw [integral_uzawaEmpGrad hM P_sample hInt hMean v, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub expectedP v] with t ht
  rw [ht, Pi.sub_apply, Real.inner_apply, mul_comm]

/-- **`1 / M` Monte-Carlo variance scaling**: `𝔼[‖uzawaEmpGrad P_sample v - (expectedP - v)‖²] ≤
σSq / M`. -/
theorem integral_norm_sq_uzawaEmpGrad_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T σSq : ℝ} {M : ℕ} (hM : 0 < M)
    [MeasurableSpace (L2Interval T)] [BorelSpace (L2Interval T)]
    {P_sample : Fin M → Ω → L2Interval T}
    (hIndep : ProbabilityTheory.iIndepFun P_sample μ)
    (hL2 : ∀ j : Fin M, MemLp (P_sample j) 2 μ)
    {expectedP : L2Interval T}
    (hMean : ∀ j : Fin M, ∫ ω, P_sample j ω ∂μ = expectedP)
    (hVar : ∀ j : Fin M, ∫ ω, ‖P_sample j ω - expectedP‖ ^ 2 ∂μ ≤ σSq)
    (v : L2Interval T) :
    ∫ ω, ‖uzawaEmpGrad (fun j ↦ P_sample j ω) v - (expectedP - v)‖ ^ 2 ∂μ ≤
      σSq / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  let Z : Fin M → Ω → L2Interval T := fun j ω ↦ P_sample j ω - expectedP
  have hZ_L2 : ∀ j : Fin M, MemLp (Z j) 2 μ := fun j ↦ (hL2 j).sub (memLp_const expectedP)
  have hZ_int : ∀ j : Fin M, Integrable (Z j) μ := fun j ↦ (hZ_L2 j).integrable one_le_two
  have hZ_mean : ∀ j : Fin M, ∫ ω, Z j ω ∂μ = 0 := fun j ↦ by
    dsimp only [Z]
    rw [integral_sub ((hL2 j).integrable one_le_two) (integrable_const expectedP),
      integral_const, probReal_univ, one_smul, hMean j, sub_self]
  have hZ_diff : ∀ ω : Ω,
      uzawaEmpGrad (fun j ↦ P_sample j ω) v - (expectedP - v) =
        ((1 : ℝ) / (M : ℝ)) • ∑ j : Fin M, Z j ω := fun ω ↦ by
    have hmean_sum : expectedP = ((1 : ℝ) / (M : ℝ)) • ∑ _j : Fin M, expectedP := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ M expectedP, smul_smul]
      have hone : (1 : ℝ) / (M : ℝ) * (M : ℝ) = 1 := by field_simp [hM_ne]
      rw [hone, one_smul]
    calc uzawaEmpGrad (fun j ↦ P_sample j ω) v - (expectedP - v)
        = ((1 : ℝ) / (M : ℝ)) • (∑ j : Fin M, P_sample j ω) - expectedP := by
          rw [uzawaEmpGrad_apply]; abel
      _ = ((1 : ℝ) / (M : ℝ)) • (∑ j : Fin M, P_sample j ω) -
            ((1 : ℝ) / (M : ℝ)) • ∑ _j : Fin M, expectedP := by
          conv_lhs => rhs; rw [hmean_sum]
      _ = ((1 : ℝ) / (M : ℝ)) • ∑ j : Fin M, Z j ω := by
          rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hZ_cross : ∀ i j : Fin M, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) μ := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hZ_L2 i) (hZ_L2 j))
  have hZ_ortho : ∀ {i j : Fin M}, i ≠ j → ∫ ω, ⟪Z i ω, Z j ω⟫_ℝ ∂μ = 0 := fun {i j} hij ↦ by
    have hshift : ProbabilityTheory.IndepFun (Z i) (Z j) μ :=
      (hIndep.indepFun hij).comp (continuous_sub_right expectedP).measurable
        (continuous_sub_right expectedP).measurable
    have hbil := hshift.integral_bilin (hZ_int i) (hZ_int j) (innerSL ℝ)
    change ∫ ω, ((innerSL ℝ) (Z i ω)) (Z j ω) ∂μ = 0
    simpa only [hZ_mean i, hZ_mean j, map_zero, zero_apply] using hbil
  have hsum_sq : ∀ ω : Ω, ‖∑ j : Fin M, Z j ω‖ ^ 2 =
      ∑ i : Fin M, ∑ j : Fin M, ⟪Z i ω, Z j ω⟫_ℝ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hint_sum_sq : ∫ ω, ‖∑ j : Fin M, Z j ω‖ ^ 2 ∂μ =
      ∑ i : Fin M, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := by
    simp_rw [hsum_sq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hZ_cross i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hZ_cross i j, Finset.sum_eq_single i]
    · simp_rw [real_inner_self_eq_norm_sq]
    · intro j _ hji
      exact hZ_ortho hji.symm
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  calc ∫ ω, ‖uzawaEmpGrad (fun j ↦ P_sample j ω) v - (expectedP - v)‖ ^ 2 ∂μ
      = ∫ ω, ((1 : ℝ) / (M : ℝ)) ^ 2 * ‖∑ j : Fin M, Z j ω‖ ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [hZ_diff ω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = ((1 : ℝ) / (M : ℝ)) ^ 2 * ∑ i : Fin M, ∫ ω, ‖Z i ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, hint_sum_sq]
    _ ≤ ((1 : ℝ) / (M : ℝ)) ^ 2 * ∑ _i : Fin M, σSq := by gcongr with i _; exact hVar i
    _ = σSq / (M : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM_ne]

/-- Gâteaux differentiability of `W : E → ℝ` with Riesz gradient `gradW : E → E`. -/
def HasGateauxGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E → ℝ) (gradW : E → E) : Prop :=
  ∀ x h : E, HasDerivAt (fun t : ℝ ↦ W (x + t • h)) ⟪gradW x, h⟫_ℝ 0

/-- Defining equality for `HasGateauxGrad`. -/
theorem hasGateauxGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E → ℝ) (gradW : E → E) :
    HasGateauxGrad W gradW =
      ∀ x h : E, HasDerivAt (fun t : ℝ ↦ W (x + t • h)) ⟪gradW x, h⟫_ℝ 0 := by rfl

/-- Characterization of `HasGateauxGrad`. -/
@[simp, grind =]
theorem hasGateauxGrad_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : E → ℝ} {gradW : E → E} :
    HasGateauxGrad W gradW ↔
      ∀ x h : E, HasDerivAt (fun t : ℝ ↦ W (x + t • h)) ⟪gradW x, h⟫_ℝ 0 := by rfl

/-- Every Fréchet gradient (`HasFDerivAt W (innerSL ℝ (gradW x)) x`) is a Gâteaux gradient. -/
theorem hasGateauxGrad_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : E → ℝ} {gradW : E → E}
    (hW : ∀ x : E, HasFDerivAt W (innerSL ℝ (gradW x)) x) :
    HasGateauxGrad W gradW := by
  rw [hasGateauxGrad_iff]
  intro x h
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add x
  have hW0 : HasFDerivAt W (innerSL ℝ (gradW x)) (x + (0 : ℝ) • h) := by
    simpa only [zero_smul, add_zero] using hW x
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
    hW0.comp_hasDerivAt 0 hline

/-- Stochastic Uzawa ascent recursion `λ_{k+1} = λ_k + a_k • (gradW λ_k + noise_k)`. -/
def uzawaIter {T : ℝ} (gradW : L2Interval T → L2Interval T) (a : ℕ → ℝ)
    (noise : ℕ → L2Interval T) (lam₀ : L2Interval T) : ℕ → L2Interval T
  | 0 => lam₀
  | k + 1 =>
    uzawaIter gradW a noise lam₀ k + a k • (gradW (uzawaIter gradW a noise lam₀ k) + noise k)

/-- Initial value of `uzawaIter`. -/
@[simp, grind =]
theorem uzawaIter_zero {T : ℝ} (gradW : L2Interval T → L2Interval T) (a : ℕ → ℝ)
    (noise : ℕ → L2Interval T) (lam₀ : L2Interval T) :
    uzawaIter gradW a noise lam₀ 0 = lam₀ := by rfl

/-- One-step recursion of `uzawaIter`. -/
@[simp, grind =]
theorem uzawaIter_succ {T : ℝ} (gradW : L2Interval T → L2Interval T) (a : ℕ → ℝ)
    (noise : ℕ → L2Interval T) (lam₀ : L2Interval T) (k : ℕ) :
    uzawaIter gradW a noise lam₀ (k + 1) =
      uzawaIter gradW a noise lam₀ k +
        a k • (gradW (uzawaIter gradW a noise lam₀ k) + noise k) := by
  rfl

/-- Exact identification of `uzawaIter` with `ProbabilityTheory.robbinsMonroIter` for
`H = -gradW` and negated martingale-difference noise `-noise`. -/
theorem uzawaIter_eq_robbinsMonroIter {T : ℝ} (gradW : L2Interval T → L2Interval T) (a : ℕ → ℝ)
    (noise : ℕ → L2Interval T) (lam₀ : L2Interval T) (n : ℕ) :
    uzawaIter gradW a noise lam₀ n =
      ProbabilityTheory.robbinsMonroIter (fun lam ↦ -gradW lam) a (fun k ↦ -noise k) lam₀ n := by
  induction n with
  | zero => rw [uzawaIter_zero, ProbabilityTheory.robbinsMonroIter_zero]
  | succ k ih =>
    rw [uzawaIter_succ, ProbabilityTheory.robbinsMonroIter_succ, ih, ← neg_add, smul_neg,
      sub_neg_eq_add]

private lemma hasDerivAt_ray_of_hasGateauxGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : E → ℝ} {gradW : E → E}
    (hW : HasGateauxGrad W gradW) (x h : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ W (x + t • h)) ⟪gradW (x + s • h), h⟫_ℝ s := by
  have hshift : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
    simpa using (hasDerivAt_id s).sub_const s
  have hbase : HasDerivAt (fun t : ℝ ↦ W (x + s • h + t • h)) ⟪gradW (x + s • h), h⟫_ℝ (s - s) := by
    simpa only [sub_self] using (hasGateauxGrad_iff.mp hW) (x + s • h) h
  have hcomp := hbase.comp (h := fun t : ℝ ↦ t - s) s hshift
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_) |>.congr_deriv (by ring)
  have hpt : x + s • h + (t - s) • h = x + t • h := by module
  dsimp only [Function.comp_apply]
  rw [hpt]

private lemma continuous_of_hasGateauxGrad_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : E → ℝ} {gradW : E → E} {L : ℝ}
    (hW : HasGateauxGrad W gradW)
    (hLip : ∀ x y : E, ‖gradW x - gradW y‖ ≤ L * ‖x - y‖) :
    Continuous W := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖gradW x‖ + |L| + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun {y} hy ↦ ?_⟩
  have hy1 : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using hy.trans_le (min_le_left _ _)
  have hyε : ‖y - x‖ < ε / (2 * M) := by simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ W (x + t • (y - x))
  have hφ_d : ∀ t : ℝ, HasDerivAt φ ⟪gradW (x + t • (y - x)), y - x⟫_ℝ t :=
    hasDerivAt_ray_of_hasGateauxGrad hW x (y - x)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ ⟪gradW (x + t • (y - x)), y - x⟫_ℝ) zero_lt_one
    (fun t _ ↦ (hφ_d t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ_d t)
  simp only [φ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
  have hdiff_grad : ‖gradW (x + c • (y - x)) - gradW x‖ ≤ L * (|c| * ‖y - x‖) := by
    have hl := hLip (x + c • (y - x)) x
    rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hl
  have hc_le : |c| ≤ 1 := by rw [abs_of_pos hc.1]; exact hc.2.le
  have h1 : |c| * ‖y - x‖ ≤ 1 := by nlinarith [norm_nonneg (y - x), abs_nonneg c]
  have hL_le : L * (|c| * ‖y - x‖) ≤ |L| :=
    (mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left h1 (abs_nonneg L)).trans_eq (mul_one _))
  have hgrad_le : ‖gradW (x + c • (y - x))‖ ≤ M := by
    linarith [norm_le_norm_add_norm_sub' (gradW (x + c • (y - x))) (gradW x)]
  have hW_bound : ‖W y - W x‖ ≤ M * ‖y - x‖ := by
    rw [Real.norm_eq_abs, ← hslope]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
  calc ‖W y - W x‖ ≤ M * ‖y - x‖ := hW_bound
    _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hyε hM
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := half_lt_self hε

private lemma stronglyMonotone_neg_grad_of_strongConcaveOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : E → ℝ} {gradW : E → E} {m : ℝ}
    (hW_conc : StrongConcaveOn Set.univ m W) (hW_grad : HasGateauxGrad W gradW)
    (x y : E) :
    m * ‖x - y‖ ^ 2 ≤ ⟪-gradW x - (-gradW y), x - y⟫_ℝ := by
  have hconv : StrongConvexOn Set.univ m (-W) := hW_conc.neg
  have htan : ∀ a b : E, (-W) a + ⟪-gradW a, b - a⟫_ℝ + m / 2 * ‖b - a‖ ^ 2 ≤ (-W) b := by
    intro a b
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        slope (fun r : ℝ ↦ (-W) (a + r • (b - a))) 0 t ≤
          (-W) b - (-W) a - (1 - t) * (m / 2 * ‖b - a‖ ^ 2) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hsc := hconv.2 (Set.mem_univ a) (Set.mem_univ b)
        (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hcomb : (1 - t) • a + t • b = a + t • (b - a) := by module
      rw [hcomb, smul_eq_mul, smul_eq_mul, norm_sub_rev a b] at hsc
      rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ ht.1]
      linarith
    have hlim_lhs : Tendsto (slope (fun r : ℝ ↦ (-W) (a + r • (b - a))) 0)
        (𝓝[>] 0) (𝓝 ⟪-gradW a, b - a⟫_ℝ) := by
      have hd : HasDerivAt (fun r : ℝ ↦ (-W) (a + r • (b - a))) ⟪-gradW a, b - a⟫_ℝ 0 := by
        have hd0 : HasDerivAt (fun r : ℝ ↦ -W (a + r • (b - a))) (-⟪gradW a, b - a⟫_ℝ) 0 :=
          ((hasGateauxGrad_iff.mp hW_grad) a (b - a)).neg
        simpa only [Pi.neg_apply, inner_neg_left] using hd0
      have hsub : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left hsub
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (-W) b - (-W) a - (1 - t) * (m / 2 * ‖b - a‖ ^ 2))
        (𝓝[>] 0) (𝓝 ((-W) b - (-W) a - (1 - 0) * (m / 2 * ‖b - a‖ ^ 2))) :=
      (by fun_prop : Continuous _).continuousWithinAt
    linarith [le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev]
  have h1 := htan x y
  have h2 := htan y x
  have hcomm : y - x = -(x - y) := by abel
  rw [hcomm, inner_neg_right, norm_neg] at h1
  rw [inner_sub_left]
  linarith

private lemma grad_eq_zero_of_isMaxOn_gateaux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : E → ℝ} {gradW : E → E}
    (hW_grad : HasGateauxGrad W gradW) {xStar : E} (hmax : IsMaxOn W Set.univ xStar) :
    gradW xStar = 0 := by
  have hinner0 : ∀ h : E, ⟪gradW xStar, h⟫_ℝ = 0 := fun h ↦ by
    have hloc : IsLocalMax (fun t : ℝ ↦ W (xStar + t • h)) 0 :=
      Eventually.of_forall fun t ↦ by
        have hle : W (xStar + t • h) ≤ W xStar := hmax (Set.mem_univ (xStar + t • h))
        simpa only [zero_smul, add_zero] using hle
    rw [← ((hasGateauxGrad_iff.mp hW_grad) xStar h).deriv]
    exact hloc.deriv_eq_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [← real_inner_self_eq_norm_sq, hinner0 (gradW xStar)]))

/-- Existence and uniqueness of the global dual maximizer `λ* ∈ L²([0, T])`. -/
theorem existsUnique_isMaxOn_dual {T m L : ℝ} {W : L2Interval T → ℝ}
    {gradW : L2Interval T → L2Interval T}
    (hm : 0 < m) (hW_conc : StrongConcaveOn Set.univ m W)
    (hW_grad : HasGateauxGrad W gradW)
    (hLip : ∀ x y : L2Interval T, ‖gradW x - gradW y‖ ≤ L * ‖x - y‖) :
    ∃! lamStar : L2Interval T, IsMaxOn W Set.univ lamStar := by
  have hcont : ContinuousOn W Set.univ :=
    (continuous_of_hasGateauxGrad_lipschitz hW_grad hLip).continuousOn
  simpa using Optimization.existsUnique_isMaxOn_of_strongConcaveOn
    Set.univ_nonempty isClosed_univ hcont hW_conc hm

/-- **Almost-sure convergence of Algorithm 1 (Stochastic Uzawa)** to the unique dual maximizer
`λ*` on `L²([0, T])`. -/
theorem uzawa_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {T a m L C₂ : ℝ} {W : L2Interval T → ℝ} {gradW : L2Interval T → L2Interval T}
    {noise : ℕ → Ω → L2Interval T} {lam₀ : Ω → L2Interval T} {lamStar : L2Interval T}
    (ha : 0 < a) (hm : 0 < m) (hW_conc : StrongConcaveOn Set.univ m W)
    (hW_grad : HasGateauxGrad W gradW)
    (hL : 0 ≤ L) (hLip : ∀ x y : L2Interval T, ‖gradW x - gradW y‖ ≤ L * ‖x - y‖)
    (hMax : IsMaxOn W Set.univ lamStar)
    (hlam₀_meas : StronglyMeasurable[ℱ 0] lam₀) (hlam₀_L2 : MemLp lam₀ 2 μ)
    (hnoise : IsMartingaleDifference noise ℱ μ) (hnoise_L2 : ∀ n, MemLp (noise n) 2 μ)
    (hC₂ : 0 ≤ C₂)
    (hnoise_growth : ∀ n, μ[fun ω ↦ ‖noise n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 +
        ‖uzawaIter gradW (uzawaStepSize a) (fun k ↦ noise k ω) (lam₀ ω) n - lamStar‖ ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ uzawaIter gradW (uzawaStepSize a) (fun k ↦ noise k ω) (lam₀ ω) n)
      atTop (𝓝 lamStar) := by
  have hroot : -gradW lamStar = 0 := by
    rw [grad_eq_zero_of_isMaxOn_gateaux hW_grad hMax, neg_zero]
  have hH_lip : ∀ x y : L2Interval T, ‖(-gradW x) - (-gradW y)‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    rw [neg_sub_neg, norm_sub_rev x y]; exact hLip y x
  have hgrowth_neg : ∀ n, μ[fun ω ↦ ‖-noise n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ]
      fun ω ↦ C₂ * (1 +
        ‖ProbabilityTheory.robbinsMonroIter (fun lam ↦ -gradW lam) (uzawaStepSize a)
          (fun k ↦ -noise k ω) (lam₀ ω) n - lamStar‖ ^ 2) := fun n ↦ by
    simp_rw [norm_neg, ← uzawaIter_eq_robbinsMonroIter]; exact hnoise_growth n
  have hrm := ProbabilityTheory.robbinsMonro_ae_tendsto_of_stronglyMonotone
    (H := fun lam ↦ -gradW lam) (isRobbinsMonroStepSize_uzawa ha) hlam₀_meas hlam₀_L2
    hnoise.neg (fun n ↦ (hnoise_L2 n).neg) hroot hL hH_lip hm
    (stronglyMonotone_neg_grad_of_strongConcaveOn hW_conc hW_grad) hC₂ hgrowth_neg
  filter_upwards [hrm.2.2] with ω hω
  exact hω.congr fun n ↦
    (uzawaIter_eq_robbinsMonroIter gradW (uzawaStepSize a) (fun k ↦ noise k ω) (lam₀ ω) n).symm

/-- **Mean-square (`L²`) convergence of Algorithm 1 (Stochastic Uzawa)**. -/
theorem uzawa_tendsto_l2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {T a m L σ : ℝ} {W : L2Interval T → ℝ} {gradW : L2Interval T → L2Interval T}
    {noise : ℕ → Ω → L2Interval T} {lam₀ : Ω → L2Interval T} {lamStar : L2Interval T}
    (ha : 0 < a) (hm : 0 < m) (hW_conc : StrongConcaveOn Set.univ m W)
    (hW_grad : HasGateauxGrad W gradW)
    (hL : 0 ≤ L) (hLip : ∀ x y : L2Interval T, ‖gradW x - gradW y‖ ≤ L * ‖x - y‖)
    (hMax : IsMaxOn W Set.univ lamStar)
    (hlam₀_meas : StronglyMeasurable[ℱ 0] lam₀) (hlam₀_L2 : MemLp lam₀ 2 μ)
    (hnoise : IsMartingaleDifference noise ℱ μ) (hnoise_L2 : ∀ n, MemLp (noise n) 2 μ)
    (hnoise_var : ∀ n, ∫ ω, ‖noise n ω‖ ^ 2 ∂μ ≤ σ ^ 2) :
    Tendsto (fun n ↦
      ∫ ω, ‖uzawaIter gradW (uzawaStepSize a) (fun k ↦ noise k ω) (lam₀ ω) n - lamStar‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hroot : -gradW lamStar = 0 := by
    rw [grad_eq_zero_of_isMaxOn_gateaux hW_grad hMax, neg_zero]
  have hH_lip : ∀ x y : L2Interval T, ‖(-gradW x) - (-gradW y)‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    rw [neg_sub_neg, norm_sub_rev x y]; exact hLip y x
  have hrm := ProbabilityTheory.tendsto_integral_norm_robbinsMonroIter_sub_sq_zero
    (H := fun lam ↦ -gradW lam) (isRobbinsMonroStepSize_uzawa ha) hL hH_lip hm
    (stronglyMonotone_neg_grad_of_strongConcaveOn hW_conc hW_grad) hroot
    hlam₀_meas hlam₀_L2 hnoise.neg (fun n ↦ (hnoise_L2 n).neg)
    (fun n ↦ by simpa only [norm_neg] using hnoise_var n)
  refine hrm.congr fun n ↦ ?_
  simp_rw [uzawaIter_eq_robbinsMonroIter]

/-- **Optimal `O(1 / (n + 1))` mean-square rate for Algorithm 1** when `1 < 2 * a * m`. -/
theorem uzawa_l2_rate_harmonic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {T a m L σ : ℝ} {W : L2Interval T → ℝ} {gradW : L2Interval T → L2Interval T}
    {noise : ℕ → Ω → L2Interval T} {lam₀ : Ω → L2Interval T} {lamStar : L2Interval T}
    (hm : 0 < m) (hW_conc : StrongConcaveOn Set.univ m W)
    (hW_grad : HasGateauxGrad W gradW)
    (hL : 0 ≤ L) (hLip : ∀ x y : L2Interval T, ‖gradW x - gradW y‖ ≤ L * ‖x - y‖)
    (hMax : IsMaxOn W Set.univ lamStar)
    (hlam₀_meas : StronglyMeasurable[ℱ 0] lam₀) (hlam₀_L2 : MemLp lam₀ 2 μ)
    (hnoise : IsMartingaleDifference noise ℱ μ) (hnoise_L2 : ∀ n, MemLp (noise n) 2 μ)
    (hnoise_var : ∀ n, ∫ ω, ‖noise n ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (ham : 1 < 2 * a * m) :
    ∃ K ≥ 0, ∀ n : ℕ,
      ((n : ℝ) + 1) * ∫ ω,
        ‖uzawaIter gradW (uzawaStepSize a) (fun k ↦ noise k ω) (lam₀ ω) n - lamStar‖ ^ 2 ∂μ ≤
          K := by
  have hroot : -gradW lamStar = 0 := by
    rw [grad_eq_zero_of_isMaxOn_gateaux hW_grad hMax, neg_zero]
  have hH_lip : ∀ x y : L2Interval T, ‖(-gradW x) - (-gradW y)‖ ≤ L * ‖x - y‖ := fun x y ↦ by
    rw [neg_sub_neg, norm_sub_rev x y]; exact hLip y x
  obtain ⟨K, hK0, hK⟩ := ProbabilityTheory.robbinsMonroIter_l2_rate_harmonic
    (H := fun lam ↦ -gradW lam) hL hH_lip hm
    (stronglyMonotone_neg_grad_of_strongConcaveOn hW_conc hW_grad) hroot
    hlam₀_meas hlam₀_L2 hnoise.neg (fun n ↦ (hnoise_L2 n).neg)
    (fun n ↦ by simpa only [norm_neg] using hnoise_var n) one_pos ham
  refine ⟨K, hK0, fun n ↦ ?_⟩
  simpa only [uzawaIter_eq_robbinsMonroIter, uzawaStepSize_eq_polyStepSize] using hK n

end UzawaAlgorithm

/-! ### 2. Numerical Scheme CFL & Jump-Rate Stability Conditions -/

section NumericalStability

/-- Courant–Friedrichs–Lewy (CFL) condition `B * dt / dθ ≤ 1` (`0 < dt`, `0 < dθ`). -/
def IsCFLStable (B dt dθ : ℝ) : Prop :=
  0 < dt ∧ 0 < dθ ∧ B * dt / dθ ≤ 1

/-- Characterization of `IsCFLStable`. -/
@[simp, grind =]
theorem isCFLStable_iff (B dt dθ : ℝ) :
    IsCFLStable B dt dθ ↔ 0 < dt ∧ 0 < dθ ∧ B * dt / dθ ≤ 1 := by rfl

/-- Equivalent time-step form `dt ≤ dθ / B` of `IsCFLStable` when `0 < B`. -/
theorem isCFLStable_iff_dt_le {B dt dθ : ℝ} (hB : 0 < B) :
    IsCFLStable B dt dθ ↔ 0 < dt ∧ 0 < dθ ∧ dt ≤ dθ / B := by
  simp only [isCFLStable_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hdθ ↦ ?_
  rw [div_le_one hdθ, le_div_iff₀ hB, mul_comm]

/-- Jump-rate stability condition `dt * (‖αStar‖ + ‖αHat‖) ≤ 1` (`0 < dt`). -/
def IsJumpRateStable {I : Type*} [Fintype I] {T : ℝ}
    (αStar αHat : ControlMap I T) (dt : ℝ) : Prop :=
  0 < dt ∧ dt * (‖αStar‖ + ‖αHat‖) ≤ 1

/-- Characterization of `IsJumpRateStable`. -/
@[simp, grind =]
theorem isJumpRateStable_iff {I : Type*} [Fintype I] {T : ℝ}
    (αStar αHat : ControlMap I T) (dt : ℝ) :
    IsJumpRateStable αStar αHat dt ↔ 0 < dt ∧ dt * (‖αStar‖ + ‖αHat‖) ≤ 1 := by rfl

/-- Equivalent inverse-norm form `dt ≤ 1 / (‖αStar‖ + ‖αHat‖)` when `0 < ‖αStar‖ + ‖αHat‖`. -/
theorem isJumpRateStable_iff_dt_le {I : Type*} [Fintype I] {T : ℝ}
    {αStar αHat : ControlMap I T} (hpos : 0 < ‖αStar‖ + ‖αHat‖) (dt : ℝ) :
    IsJumpRateStable αStar αHat dt ↔ 0 < dt ∧ dt ≤ 1 / (‖αStar‖ + ‖αHat‖) := by
  simp only [isJumpRateStable_iff, le_div_iff₀ hpos]

/-- Upwind advection step along drift `b_val` on grid spacing `dθ` over time step `dt`. -/
def upwindAdvectStep (dt dθ b_val : ℝ) (φ : ℤ → ℝ) (k : ℤ) : ℝ :=
  (1 - |b_val| * dt / dθ) * φ k +
    (max b_val 0 * dt / dθ) * φ (k + 1) +
    (max (-b_val) 0 * dt / dθ) * φ (k - 1)

/-- Defining equality for `upwindAdvectStep`. -/
theorem upwindAdvectStep_def (dt dθ b_val : ℝ) (φ : ℤ → ℝ) (k : ℤ) :
    upwindAdvectStep dt dθ b_val φ k =
      (1 - |b_val| * dt / dθ) * φ k +
        (max b_val 0 * dt / dθ) * φ (k + 1) +
        (max (-b_val) 0 * dt / dθ) * φ (k - 1) := by rfl

/-- Under `IsCFLStable B dt dθ` and `|b_val| ≤ B`, the upwind weights are nonnegative and sum to
`1`. -/
theorem upwindAdvectStep_weights {B dt dθ b_val : ℝ}
    (hcfl : IsCFLStable B dt dθ) (hb : |b_val| ≤ B) :
    0 ≤ 1 - |b_val| * dt / dθ ∧
      0 ≤ max b_val 0 * dt / dθ ∧
      0 ≤ max (-b_val) 0 * dt / dθ ∧
      (1 - |b_val| * dt / dθ) + max b_val 0 * dt / dθ + max (-b_val) 0 * dt / dθ = 1 := by
  obtain ⟨hdt, hdθ, hcfl_ratio⟩ := (isCFLStable_iff B dt dθ).mp hcfl
  have hratio : |b_val| * dt / dθ ≤ 1 :=
    (by gcongr : |b_val| * dt / dθ ≤ B * dt / dθ).trans hcfl_ratio
  have hsum_abs : max b_val 0 + max (-b_val) 0 = |b_val| := by
    rcases le_total b_val 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  refine ⟨sub_nonneg.mpr hratio, div_nonneg (mul_nonneg (le_max_right _ _) hdt.le) hdθ.le,
    div_nonneg (mul_nonneg (le_max_right _ _) hdt.le) hdθ.le, ?_⟩
  have heq : max b_val 0 * dt / dθ + max (-b_val) 0 * dt / dθ = |b_val| * dt / dθ := by
    rw [← add_div, ← add_mul, hsum_abs]
  linarith

/-- Monotonicity of `upwindAdvectStep` under `IsCFLStable`. -/
theorem upwindAdvectStep_mono {B dt dθ b_val : ℝ}
    (hcfl : IsCFLStable B dt dθ) (hb : |b_val| ≤ B) {φ₁ φ₂ : ℤ → ℝ}
    (hφ : ∀ m, φ₁ m ≤ φ₂ m) (k : ℤ) :
    upwindAdvectStep dt dθ b_val φ₁ k ≤ upwindAdvectStep dt dθ b_val φ₂ k := by
  obtain ⟨hw0, hw1, hw2, _⟩ := upwindAdvectStep_weights hcfl hb
  rw [upwindAdvectStep_def, upwindAdvectStep_def]
  gcongr <;> exact hφ _

/-- Explicit backward Euler upwind advection-jump finite-difference operator for `\eqref{e:PhiInt}`.
-/
def explicitHJBStep {I : Type*} [Fintype I] [DecidableEq I]
    (dt dθ b_val : ℝ) (β : I → ℝ) (stage : ℝ) (φ : I → ℤ → ℝ) (i : I) (k : ℤ) : ℝ :=
  (1 - dt * ∑ j ∈ Finset.univ.erase i, β j) * upwindAdvectStep dt dθ b_val (φ i) k +
    ∑ j ∈ Finset.univ.erase i, (dt * β j) * upwindAdvectStep dt dθ b_val (φ j) k +
    dt * stage

/-- Defining equality for `explicitHJBStep`. -/
theorem explicitHJBStep_def {I : Type*} [Fintype I] [DecidableEq I]
    (dt dθ b_val : ℝ) (β : I → ℝ) (stage : ℝ) (φ : I → ℤ → ℝ) (i : I) (k : ℤ) :
    explicitHJBStep dt dθ b_val β stage φ i k =
      (1 - dt * ∑ j ∈ Finset.univ.erase i, β j) * upwindAdvectStep dt dθ b_val (φ i) k +
        ∑ j ∈ Finset.univ.erase i, (dt * β j) * upwindAdvectStep dt dθ b_val (φ j) k +
        dt * stage := by rfl

/-- For `I = Fin 2`, any off-diagonal rate bounded by `αStar p i j + αHat p i j` has exit sum at
most `‖αStar‖ + ‖αHat‖`. -/
theorem exitRate_sum_le_of_fin2 {T : ℝ} (αStar αHat : ControlMap (Fin 2) T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i : Fin 2) {β : Fin 2 → ℝ}
    (hβ : ∀ j ≠ i, β j ≤ αStar p i j + αHat p i j) :
    ∑ j ∈ Finset.univ.erase i, β j ≤ ‖αStar‖ + ‖αHat‖ := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at hβ
  · have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    change ∑ j ∈ Finset.univ.erase (0 : Fin 2), β j ≤ ‖αStar‖ + ‖αHat‖
    rw [he, Finset.sum_singleton]
    linarith [hβ 1 (by decide), (le_abs_self _).trans (abs_controlMap_le_norm αStar p 0 1),
      (le_abs_self _).trans (abs_controlMap_le_norm αHat p 0 1)]
  · have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    change ∑ j ∈ Finset.univ.erase (1 : Fin 2), β j ≤ ‖αStar‖ + ‖αHat‖
    rw [he, Finset.sum_singleton]
    linarith [hβ 0 (by decide), (le_abs_self _).trans (abs_controlMap_le_norm αStar p 1 0),
      (le_abs_self _).trans (abs_controlMap_le_norm αHat p 1 0)]

/-- Convex-combination weights, monotonicity, discrete maximum principle, and `L∞` stability for
`explicitHJBStep` under `IsCFLStable` and `IsJumpRateStable`. -/
theorem explicitHJBStep_stable {I : Type*} [Fintype I] [DecidableEq I] {T B dt dθ : ℝ}
    {αStar αHat : ControlMap I T} (hcfl : IsCFLStable B dt dθ)
    (hjump : IsJumpRateStable αStar αHat dt) {b_val : ℝ} (hb : |b_val| ≤ B)
    (i : I) {β : I → ℝ} (hβ_nn : ∀ j, 0 ≤ β j)
    (hβ_sum : ∑ j ∈ Finset.univ.erase i, β j ≤ ‖αStar‖ + ‖αHat‖) :
    (0 ≤ 1 - dt * ∑ j ∈ Finset.univ.erase i, β j) ∧
      (∀ j ∈ Finset.univ.erase i, 0 ≤ dt * β j) ∧
      ((1 - dt * ∑ j ∈ Finset.univ.erase i, β j) + ∑ j ∈ Finset.univ.erase i, dt * β j = 1) ∧
      (∀ (stage : ℝ) (φ₁ φ₂ : I → ℤ → ℝ), (∀ j m, φ₁ j m ≤ φ₂ j m) → ∀ k,
        explicitHJBStep dt dθ b_val β stage φ₁ i k ≤
          explicitHJBStep dt dθ b_val β stage φ₂ i k) ∧
      (∀ (lo hi stage : ℝ) (φ : I → ℤ → ℝ),
        (∀ j m, lo ≤ φ j m ∧ φ j m ≤ hi) → ∀ k,
          lo + dt * stage ≤ explicitHJBStep dt dθ b_val β stage φ i k ∧
            explicitHJBStep dt dθ b_val β stage φ i k ≤ hi + dt * stage) ∧
      (∀ (M stage : ℝ) (φ₁ φ₂ : I → ℤ → ℝ), (∀ j m, |φ₁ j m - φ₂ j m| ≤ M) → ∀ k,
        |explicitHJBStep dt dθ b_val β stage φ₁ i k -
          explicitHJBStep dt dθ b_val β stage φ₂ i k| ≤ M) := by
  have hdt := ((isCFLStable_iff B dt dθ).mp hcfl).1
  have hdiag : 0 ≤ 1 - dt * ∑ j ∈ Finset.univ.erase i, β j := by
    have hmul : dt * ∑ j ∈ Finset.univ.erase i, β j ≤ dt * (‖αStar‖ + ‖αHat‖) :=
      mul_le_mul_of_nonneg_left hβ_sum hdt.le
    linarith [((isJumpRateStable_iff αStar αHat dt).mp hjump).2]
  have hoff : ∀ j ∈ Finset.univ.erase i, 0 ≤ dt * β j := fun j _ ↦
    mul_nonneg hdt.le (hβ_nn j)
  have hsum1 : (1 - dt * ∑ j ∈ Finset.univ.erase i, β j) +
      ∑ j ∈ Finset.univ.erase i, dt * β j = 1 := by
    rw [← Finset.mul_sum]; ring
  obtain ⟨_, _, _, hws⟩ := upwindAdvectStep_weights hcfl hb
  have hupw_shift : ∀ (c : ℝ) (ψ : ℤ → ℝ) (k : ℤ),
      upwindAdvectStep dt dθ b_val (fun m ↦ ψ m + c) k = upwindAdvectStep dt dθ b_val ψ k + c :=
    fun c ψ k ↦ by rw [upwindAdvectStep_def, upwindAdvectStep_def]; linear_combination c * hws
  have hstep_shift : ∀ (c stage : ℝ) (φ : I → ℤ → ℝ) (k : ℤ),
      explicitHJBStep dt dθ b_val β stage (fun j m ↦ φ j m + c) i k =
        explicitHJBStep dt dθ b_val β stage φ i k + c := fun c stage φ k ↦ by
    rw [explicitHJBStep_def, explicitHJBStep_def]
    simp_rw [hupw_shift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    linear_combination c * hsum1
  have hmono : ∀ (stage : ℝ) (φ₁ φ₂ : I → ℤ → ℝ), (∀ j m, φ₁ j m ≤ φ₂ j m) → ∀ k,
      explicitHJBStep dt dθ b_val β stage φ₁ i k ≤
        explicitHJBStep dt dθ b_val β stage φ₂ i k := fun stage φ₁ φ₂ hφ k ↦ by
    rw [explicitHJBStep_def, explicitHJBStep_def]
    have h1 := mul_le_mul_of_nonneg_left (upwindAdvectStep_mono hcfl hb (hφ i) k) hdiag
    have h2 : ∑ j ∈ Finset.univ.erase i, (dt * β j) * upwindAdvectStep dt dθ b_val (φ₁ j) k ≤
        ∑ j ∈ Finset.univ.erase i, (dt * β j) * upwindAdvectStep dt dθ b_val (φ₂ j) k :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (upwindAdvectStep_mono hcfl hb (hφ j) k) (hoff j hj)
    linarith
  have hdmp : ∀ (lo hi stage : ℝ) (φ : I → ℤ → ℝ),
      (∀ j m, lo ≤ φ j m ∧ φ j m ≤ hi) → ∀ k,
        lo + dt * stage ≤ explicitHJBStep dt dθ b_val β stage φ i k ∧
          explicitHJBStep dt dθ b_val β stage φ i k ≤ hi + dt * stage := fun lo hi stage φ hφ k ↦ by
    have hconst : ∀ c : ℝ, explicitHJBStep dt dθ b_val β stage (fun _ _ ↦ c) i k = c + dt * stage :=
      fun c ↦ by
        have h0 : explicitHJBStep dt dθ b_val β stage (fun _ _ ↦ (0 : ℝ)) i k = dt * stage := by
          rw [explicitHJBStep_def, upwindAdvectStep_def]
          simp only [mul_zero, add_zero, Finset.sum_const_zero, zero_add]
        simpa only [zero_add, h0, add_comm (dt * stage)] using
          hstep_shift c stage (fun _ _ ↦ (0 : ℝ)) k
    have hlo := hmono stage (fun _ _ ↦ lo) φ (fun j m ↦ (hφ j m).1) k
    have hhi := hmono stage φ (fun _ _ ↦ hi) (fun j m ↦ (hφ j m).2) k
    rw [hconst lo] at hlo
    rw [hconst hi] at hhi
    exact ⟨hlo, hhi⟩
  have hlinf : ∀ (M stage : ℝ) (φ₁ φ₂ : I → ℤ → ℝ), (∀ j m, |φ₁ j m - φ₂ j m| ≤ M) → ∀ k,
      |explicitHJBStep dt dθ b_val β stage φ₁ i k -
        explicitHJBStep dt dθ b_val β stage φ₂ i k| ≤ M := fun M stage φ₁ φ₂ hdiff k ↦ by
    have hlow : ∀ j m, φ₁ j m + (-M) ≤ φ₂ j m := fun j m ↦ by
      have h : φ₁ j m - φ₂ j m ≤ M := (abs_le.mp (hdiff j m)).2
      linarith
    have hupp : ∀ j m, φ₂ j m ≤ φ₁ j m + M := fun j m ↦ by
      have h : -M ≤ φ₁ j m - φ₂ j m := (abs_le.mp (hdiff j m)).1
      linarith
    have hm1 := hmono stage (fun j m ↦ φ₁ j m + (-M)) φ₂ hlow k
    have hm2 := hmono stage φ₂ (fun j m ↦ φ₁ j m + M) hupp k
    rw [hstep_shift (-M)] at hm1
    rw [hstep_shift M] at hm2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hdiag, hoff, hsum1, hmono, hdmp, hlinf⟩

/-- Water-heater discretization (`dt = 1 / 30` h = 2 min, `dθ = 1` °C) satisfies `IsCFLStable`
for every drift bound `B ≤ 30` °C/h. -/
theorem waterHeater_discretization_cfl_stable {B : ℝ} (hB : B ≤ 30) :
    IsCFLStable B (1 / 30) 1 := by
  rw [isCFLStable_iff]
  refine ⟨by norm_num, one_pos, ?_⟩
  linarith

/-- With `dt = 1 / 30` h and `repairedBoundaryControl T` (`‖α̂‖ ≤ 12`), `IsJumpRateStable` holds
whenever `‖αStar‖ ≤ 18`. -/
theorem waterHeater_discretization_jumpRateStable {T : ℝ}
    {αStar : ControlMap (Fin 2) T} (hα : ‖αStar‖ ≤ 18) :
    IsJumpRateStable αStar (repairedBoundaryControl T) (1 / 30) := by
  rw [isJumpRateStable_iff]
  refine ⟨by norm_num, ?_⟩
  have hbd : ‖repairedBoundaryControl T‖ ≤ 12 := by
    refine norm_controlMap_le (by norm_num) fun p i j ↦ ?_
    rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, abs_zero]
    · norm_num
    · split_ifs <;> [norm_num; (rw [abs_of_nonneg (by linarith)]; linarith); norm_num]
    · split_ifs <;> [norm_num; (rw [abs_of_nonneg (by linarith)]; linarith); norm_num]
    · norm_num
  linarith

end NumericalStability

/-! ### 3. Section V: Water Heater ODE, Boundary Control, and Signal Tracking -/

section WaterHeaterUseCase

/-- Water-heater temperature drift `b(t, i, θ) = i σ P - ρ (θ - θ_amb) - ε(t) (θ - θ_in)` on
`I = Fin 2` (`0 = OFF`, `1 = ON`). -/
def waterHeaterDrift (σ P ρ θ_amb θ_in : ℝ) (ε : ℝ → ℝ)
    (t : ℝ) (i : Fin 2) (θ : ℝ) : ℝ :=
  (i : ℕ) * σ * P - ρ * (θ - θ_amb) - ε t * (θ - θ_in)

/-- Defining equality for `waterHeaterDrift`. -/
theorem waterHeaterDrift_def (σ P ρ θ_amb θ_in : ℝ) (ε : ℝ → ℝ)
    (t : ℝ) (i : Fin 2) (θ : ℝ) :
    waterHeaterDrift σ P ρ θ_amb θ_in ε t i θ =
      (i : ℕ) * σ * P - ρ * (θ - θ_amb) - ε t * (θ - θ_in) := by rfl

/-- Evaluation formula for `waterHeaterDrift`. -/
@[simp, grind =]
theorem waterHeaterDrift_apply (σ P ρ θ_amb θ_in : ℝ) (ε : ℝ → ℝ)
    (t : ℝ) (i : Fin 2) (θ : ℝ) :
    waterHeaterDrift σ P ρ θ_amb θ_in ε t i θ =
      (i : ℕ) * σ * P - ρ * (θ - θ_amb) - ε t * (θ - θ_in) := by rfl

/-- For `0 ≤ ρ` and continuous bounded `ε` (`|ε| ≤ M_ε` on `[0, T]`), `waterHeaterDrift` is a
valid drift field with Lipschitz constant `ρ + M_ε`. -/
theorem isDriftField_waterHeaterDrift {σ P ρ θ_amb θ_in T M_ε : ℝ} {ε : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 ≤ M_ε) (hε_cont : ContinuousOn ε (Set.Icc 0 T))
    (hε_bdd : ∀ t ∈ Set.Icc 0 T, |ε t| ≤ M_ε) :
    IsDriftField (waterHeaterDrift σ P ρ θ_amb θ_in ε) T (ρ + M_ε) := by
  refine (isDriftField_iff _ T (ρ + M_ε)).2 ⟨add_nonneg hρ hM, fun i ↦ ?_, fun i t ht θ₁ θ₂ ↦ ?_⟩
  · have hε_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ε p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
      hε_cont.comp continuousOn_fst fun p hp ↦ hp.1
    exact ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_snd.sub continuousOn_const))).sub
      (hε_prod.mul (continuousOn_snd.sub continuousOn_const)))
  · have hdiff : waterHeaterDrift σ P ρ θ_amb θ_in ε t i θ₁ -
        waterHeaterDrift σ P ρ θ_amb θ_in ε t i θ₂ = -(ρ + ε t) * (θ₁ - θ₂) := by
      rw [waterHeaterDrift_apply, waterHeaterDrift_apply]; ring
    rw [hdiff, abs_mul, abs_neg]
    have hcoeff : |ρ + ε t| ≤ ρ + M_ε := by
      calc |ρ + ε t| ≤ |ρ| + |ε t| := abs_add_le ρ (ε t)
        _ = ρ + |ε t| := by rw [abs_of_nonneg hρ]
        _ ≤ ρ + M_ε := by gcongr; exact hε_bdd t ht
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)

/-- Physical forward invariance of `[θ₀, θ_inf]` under `waterHeaterDrift`. -/
theorem charFlow_mem_Icc_waterHeater {σ P ρ θ_amb θ_in θ₀ θ_inf T M_ε : ℝ} {ε : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hσP_nn : 0 ≤ σ * P)
    (hθ₀ : θ₀ ≤ θ_in) (hθin : θ_in ≤ θ_amb) (hθamb : θ_amb ≤ θ_inf)
    (hM : 0 ≤ M_ε) (hε_cont : ContinuousOn ε (Set.Icc 0 T))
    (hε_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ ε t) (hε_bdd : ∀ t ∈ Set.Icc 0 T, |ε t| ≤ M_ε)
    (hheat : σ * P ≤ ρ * (θ_inf - θ_amb))
    (i : Fin 2) {τ t θ : ℝ}
    (hτ : τ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (hτt : τ ≤ t) (hθ : θ ∈ Set.Icc θ₀ θ_inf) :
    charFlow (waterHeaterDrift σ P ρ θ_amb θ_in ε) T i τ θ t ∈ Set.Icc θ₀ θ_inf := by
  refine charFlow_mem_Icc
    (isDriftField_waterHeaterDrift hρ hM hε_cont hε_bdd) i (fun s hs ↦ ⟨?_, ?_⟩)
    hτ ht hτt hθ
  · rw [waterHeaterDrift_apply]
    have h1 : 0 ≤ (i : ℕ) * (σ * P) := mul_nonneg (Nat.cast_nonneg _) hσP_nn
    have h2 : 0 ≤ ρ * (θ_amb - θ₀) := mul_nonneg hρ (by linarith)
    have h3 : 0 ≤ ε s * (θ_in - θ₀) := mul_nonneg (hε_nn s hs) (by linarith)
    linarith
  · rw [waterHeaterDrift_apply]
    have hi : ((i : ℕ) : ℝ) ≤ 1 := by fin_cases i <;> norm_num
    have h1 : (i : ℕ) * (σ * P) ≤ σ * P := by nlinarith
    have h2 : 0 ≤ ε s * (θ_inf - θ_in) := mul_nonneg (hε_nn s hs) (by linarith)
    linarith

/-- Concrete non-vacuous invariance witness for `waterHeaterDrift` on `[15, 65]` over `[0, 24]`. -/
theorem charFlow_mem_Icc_waterHeater_witness (i : Fin 2) {τ t θ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 24) (ht : t ∈ Set.Icc (0 : ℝ) 24) (hτt : τ ≤ t)
    (hθ : θ ∈ Set.Icc (15 : ℝ) 65) :
    charFlow (waterHeaterDrift 1 15 (1 / 2) 20 15 (fun _ ↦ 0)) 24 i τ θ t ∈
      Set.Icc (15 : ℝ) 65 :=
  charFlow_mem_Icc_waterHeater (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl continuousOn_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (by norm_num) i hτ ht hτt hθ

/-- Comfort-band boundary switching rates and `5`-minute mean waiting time for
`repairedBoundaryControl T`. -/
theorem repairedBoundaryControl_comfort_rates (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    (∀ θ ≤ (50 : ℝ),
      repairedBoundaryControl T (t, θ) 0 1 = 12 ∧
        repairedBoundaryControl T (t, θ) 1 0 = 0 ∧
        exitRate (repairedBoundaryControl T) (t, θ) 0 = 12) ∧
      (∀ θ : ℝ, 65 ≤ θ →
        repairedBoundaryControl T (t, θ) 1 0 = 12 ∧
          repairedBoundaryControl T (t, θ) 0 1 = 0 ∧
          exitRate (repairedBoundaryControl T) (t, θ) 1 = 12) ∧
      (∀ θ ∈ Set.Icc (51 : ℝ) 64, ∀ i j : Fin 2,
        repairedBoundaryControl T (t, θ) i j = 0) ∧
      ((60 : ℝ) / 12 = 5) := by
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ i j ↦ ?_, by norm_num⟩
  · have h01 : repairedBoundaryControl T (t, θ) 0 1 = 12 := by
      rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]; simp [hθ]
    have h10 : repairedBoundaryControl T (t, θ) 1 0 = 0 := by
      rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]
      simp [show ¬ (65 : ℝ) ≤ θ by linarith, show ¬ (65 - 1 : ℝ) ≤ θ by linarith]
    have hex0 : exitRate (repairedBoundaryControl T) (t, θ) 0 = 12 := by
      have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [exitRate_def, he, Finset.sum_singleton, h01]
    exact ⟨h01, h10, hex0⟩
  · have h10 : repairedBoundaryControl T (t, θ) 1 0 = 12 := by
      rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]; simp [hθ]
    have h01 : repairedBoundaryControl T (t, θ) 0 1 = 0 := by
      rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]
      simp [show ¬ θ ≤ 50 by linarith, show ¬ θ ≤ 50 + 1 by linarith]
    have hex1 : exitRate (repairedBoundaryControl T) (t, θ) 1 = 12 := by
      have he : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [exitRate_def, he, Finset.sum_singleton, h10]
    exact ⟨h10, h01, hex1⟩
  · rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte]
    · split_ifs with h1 h2
      · linarith [hθ.1]
      · have h51 : θ = 51 := by linarith [hθ.1, h2]
        rw [h51]; norm_num
      · rfl
    · split_ifs with h1 h2
      · linarith [hθ.2]
      · have h64 : θ = 64 := by linarith [hθ.2, h2]
        rw [h64]; norm_num
      · rfl

/-- Numerical survival probability bound `exp (-3) < 0.055` for `15` minutes (`0.25` h) at jump
intensity `12` h⁻¹. -/
theorem exp_neg_three_lt : Real.exp (-3 : ℝ) < 0.055 := by
  have hexp : Real.exp (-3 : ℝ) = (Real.exp (-1 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp]
  have h1 : (Real.exp (-1 : ℝ)) ^ 3 < (0.3678794412 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (by norm_num)
  linarith [show (0.3678794412 : ℝ) ^ 3 < 0.055 by norm_num]

private lemma survivalProb_repairedBoundary_quarter_hour_aux {T K_b : ℝ}
    {b : ℝ → Fin 2 → ℝ → ℝ} (hb : IsDriftField b T K_b)
    {α : ControlMap (Fin 2) T} (hα : α ∈ admissibleControlSet (Fin 2) T)
    (i : Fin 2) {t₀ θ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T)
    (h12 : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4),
      exitRate (repairedBoundaryControl T)
        (Set.projIcc 0 T (ht₀.1.trans ht₀.2) (t₀ + u),
          charFlow b T i (Set.projIcc 0 T (ht₀.1.trans ht₀.2) t₀) θ
            (Set.projIcc 0 T (ht₀.1.trans ht₀.2) (t₀ + u))) i = 12) :
    3 ≤ cumExitRate b (α + repairedBoundaryControl T) t₀ i θ (1 / 4) ∧
      survivalProb b (α + repairedBoundaryControl T) t₀ i θ (1 / 4) ≤ Real.exp (-3) ∧
      survivalProb b (repairedBoundaryControl T) t₀ i θ (1 / 4) = Real.exp (-3) ∧
      Real.exp (-3 : ℝ) < 0.055 := by
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hex_ge : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4),
      (12 : ℝ) ≤ exitRate (α + repairedBoundaryControl T)
        (Set.projIcc 0 T hT (t₀ + u),
          charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i := by
    intro u hu
    rw [← h12 u hu, exitRate_def, exitRate_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change α _ i j + repairedBoundaryControl T _ i j ≥ repairedBoundaryControl T _ i j
    linarith [controlMap_nonneg hα (Set.projIcc 0 T hT (t₀ + u),
      charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i j]
  have hcum_nom : cumExitRate b (repairedBoundaryControl T) t₀ i θ (1 / 4) = 3 := by
    rw [cumExitRate_def, dite_eq_left hT]
    have hcongr : Set.EqOn
        (fun u ↦ exitRate (repairedBoundaryControl T)
          (Set.projIcc 0 T hT (t₀ + u),
            charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i)
        (fun _ ↦ (12 : ℝ)) (Set.uIcc 0 (1 / 4)) := fun u hu ↦ by
      rw [Set.uIcc_of_le hq] at hu; exact h12 u hu
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    norm_num
  have hcum_ge : 3 ≤ cumExitRate b (α + repairedBoundaryControl T) t₀ i θ (1 / 4) := by
    rw [cumExitRate_def, dite_eq_left hT]
    have hcont_tot : Continuous (fun u : ℝ ↦
        exitRate (α + repairedBoundaryControl T)
          (Set.projIcc 0 T hT (t₀ + u),
            charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) i) := by
      have hproj : Continuous (fun u : ℝ ↦ Set.projIcc 0 T hT (t₀ + u)) :=
        continuous_projIcc.comp (continuous_const.add continuous_id)
      have hflow : Continuous (fun u : ℝ ↦
          charFlow b T i (Set.projIcc 0 T hT t₀) θ (Set.projIcc 0 T hT (t₀ + u))) :=
        (continuousOn_charFlow hb i (Set.projIcc 0 T hT t₀).2 θ).comp_continuous
          (continuous_subtype_val.comp hproj) fun u ↦ (Set.projIcc 0 T hT (t₀ + u)).2
      exact (continuous_exitRate (α + repairedBoundaryControl T) i).comp (hproj.prodMk hflow)
    have hle_int := intervalIntegral.integral_mono_on hq (intervalIntegrable_const (μ := volume))
      (hcont_tot.intervalIntegrable 0 (1 / 4)) fun u hu ↦ hex_ge u hu
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    linarith
  refine ⟨hcum_ge, ?_, ?_, exp_neg_three_lt⟩
  · rw [survivalProb_def]; exact Real.exp_le_exp.mpr (by linarith)
  · rw [survivalProb_def, hcum_nom]

/-- **15-minute lower-boundary survival bound** (`θ ≤ 50` in mode `0`): survival `≤ exp (-3) <
0.055`. -/
theorem survivalProb_repairedBoundary_lower_quarter_hour {T K_b : ℝ}
    {b : ℝ → Fin 2 → ℝ → ℝ} (hb : IsDriftField b T K_b)
    {α : ControlMap (Fin 2) T} (hα : α ∈ admissibleControlSet (Fin 2) T)
    {t₀ θ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T) (ht₁ : t₀ + 1 / 4 ∈ Set.Icc (0 : ℝ) T)
    (hstay : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), charFlow b T 0 t₀ θ (t₀ + u) ≤ 50) :
    3 ≤ cumExitRate b (α + repairedBoundaryControl T) t₀ 0 θ (1 / 4) ∧
      survivalProb b (α + repairedBoundaryControl T) t₀ 0 θ (1 / 4) ≤ Real.exp (-3) ∧
      survivalProb b (repairedBoundaryControl T) t₀ 0 θ (1 / 4) = Real.exp (-3) ∧
      Real.exp (-3 : ℝ) < 0.055 := by
  refine survivalProb_repairedBoundary_quarter_hour_aux hb hα 0 ht₀ fun u hu ↦ ?_
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hmem_u : t₀ + u ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [ht₀.1, hu.1], by linarith [ht₁.2, hu.2]⟩
  have hpt₀ : (Set.projIcc 0 T hT t₀ : ℝ) = t₀ :=
    congrArg Subtype.val (Set.projIcc_of_mem hT ht₀)
  have hptu : (Set.projIcc 0 T hT (t₀ + u) : ℝ) = t₀ + u :=
    congrArg Subtype.val (Set.projIcc_of_mem hT hmem_u)
  have hgoal : exitRate (repairedBoundaryControl T)
      (Set.projIcc 0 T hT (t₀ + u), charFlow b T 0 t₀ θ (t₀ + u)) 0 = 12 :=
    ((repairedBoundaryControl_comfort_rates T
      (Set.projIcc 0 T hT (t₀ + u))).1 _ (hstay u hu)).2.2
  simpa only [hpt₀, hptu] using hgoal

/-- **15-minute upper-boundary survival bound** (`65 ≤ θ` in mode `1`): survival `≤ exp (-3) <
0.055`. -/
theorem survivalProb_repairedBoundary_upper_quarter_hour {T K_b : ℝ}
    {b : ℝ → Fin 2 → ℝ → ℝ} (hb : IsDriftField b T K_b)
    {α : ControlMap (Fin 2) T} (hα : α ∈ admissibleControlSet (Fin 2) T)
    {t₀ θ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T) (ht₁ : t₀ + 1 / 4 ∈ Set.Icc (0 : ℝ) T)
    (hstay : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 4), 65 ≤ charFlow b T 1 t₀ θ (t₀ + u)) :
    3 ≤ cumExitRate b (α + repairedBoundaryControl T) t₀ 1 θ (1 / 4) ∧
      survivalProb b (α + repairedBoundaryControl T) t₀ 1 θ (1 / 4) ≤ Real.exp (-3) ∧
      survivalProb b (repairedBoundaryControl T) t₀ 1 θ (1 / 4) = Real.exp (-3) ∧
      Real.exp (-3 : ℝ) < 0.055 := by
  refine survivalProb_repairedBoundary_quarter_hour_aux hb hα 1 ht₀ fun u hu ↦ ?_
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hmem_u : t₀ + u ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [ht₀.1, hu.1], by linarith [ht₁.2, hu.2]⟩
  have hpt₀ : (Set.projIcc 0 T hT t₀ : ℝ) = t₀ :=
    congrArg Subtype.val (Set.projIcc_of_mem hT ht₀)
  have hptu : (Set.projIcc 0 T hT (t₀ + u) : ℝ) = t₀ + u :=
    congrArg Subtype.val (Set.projIcc_of_mem hT hmem_u)
  have hgoal : exitRate (repairedBoundaryControl T)
      (Set.projIcc 0 T hT (t₀ + u), charFlow b T 1 t₀ θ (t₀ + u)) 1 = 12 :=
    ((repairedBoundaryControl_comfort_rates T
      (Set.projIcc 0 T hT (t₀ + u))).2.1 _ (hstay u hu)).2.2
  simpa only [hpt₀, hptu] using hgoal

/-- Exact Section V jump Hamiltonian `H(x) = (max x 0)² / 2` for `l(y) = y² / 2`. -/
theorem whJumpHamiltonian_eq (x : ℝ) :
    jumpHamiltonian (fun y : ℝ ↦ y ^ 2 / 2) x = (max x 0) ^ 2 / 2 :=
  isJumpCost_half_sq.2.1 x

/-- Exact Section V optimal jump rate `H'(x) = max x 0` for `l(y) = y² / 2`. -/
theorem whJumpOptRate_eq (x : ℝ) :
    jumpOptRate (fun y : ℝ ↦ y ^ 2 / 2) x = max x 0 :=
  isJumpCost_half_sq.2.2 x

/-- Exact a.e. closed form `v[λ](t) = r(t) + λ(t) / (2 * κ)` for `\eqref{e:Kappa}`. -/
theorem dualOptConsumption_quad_tracking_ae_eq {T κ : ℝ} {r : ℝ → ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (hr : ContinuousOn r (Set.Icc (0 : ℝ) T))
    (lam : L2Interval T) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      dualOptConsumption T (fun t e ↦ κ * (e - r t) ^ 2) lam t = r t + lam t / (2 * κ) := by
  filter_upwards [dualOptConsumption_ae_deriv_eq (isCouplingCost_quad_tracking hT hκ hr) lam]
    with t ht
  have hderiv : ∀ e : ℝ, deriv (fun x : ℝ ↦ κ * (x - r t) ^ 2) e = 2 * κ * (e - r t) := fun e ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ κ * (x - r t) ^ 2) (2 * κ * (e - r t)) e := by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - r t) 1 e := (hasDerivAt_id e).sub_const (r t)
      have hsq : HasDerivAt (fun x : ℝ ↦ (x - r t) ^ 2) (2 * (e - r t) ^ 1 * 1) e := hsub.pow 2
      have hmul : HasDerivAt (fun x : ℝ ↦ κ * (x - r t) ^ 2) (κ * (2 * (e - r t) ^ 1 * 1)) e :=
        hsq.const_mul κ
      convert hmul using 1
      ring
    exact hd.deriv
  rw [hderiv] at ht
  have h2κ : (2 * κ : ℝ) ≠ 0 := (by linarith : 0 < 2 * κ).ne'
  field_simp [h2κ]
  linarith

end WaterHeaterUseCase

/-! ### 4. Electricity Pricing and 3-Class Tariff Smoothing -/

section ElectricityTariffs

/-- Individual electricity-price running cost `c(t, i, θ) = π(t) * p(t, i, θ)`. -/
def elecPriceCost {I : Type*} (π : ℝ → ℝ) (p : ℝ → I → ℝ → ℝ)
    (t : ℝ) (i : I) (θ : ℝ) : ℝ :=
  π t * p t i θ

/-- Evaluation formula for `elecPriceCost`. -/
@[simp, grind =]
theorem elecPriceCost_apply {I : Type*} (π : ℝ → ℝ) (p : ℝ → I → ℝ → ℝ)
    (t : ℝ) (i : I) (θ : ℝ) :
    elecPriceCost π p t i θ = π t * p t i θ := by rfl

/-- Peak/off-peak step electricity tariff: `cHigh` on `[tOn, tOff)` and `cLow` outside. -/
def stepTariff (tOn tOff cLow cHigh : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ico tOn tOff then cHigh else cLow

/-- Evaluation formula for `stepTariff`. -/
@[simp, grind =]
theorem stepTariff_apply (tOn tOff cLow cHigh t : ℝ) :
    stepTariff tOn tOff cLow cHigh t = if t ∈ Set.Ico tOn tOff then cHigh else cLow := by rfl

/-- Three staggered customer tariff classes with high-price windows `[8, 20)`, `[9, 21)`, and
`[10, 22)` (`k : Fin 3`). -/
def threeClassStaggeredTariff (k : Fin 3) (cLow cHigh : ℝ) (t : ℝ) : ℝ :=
  stepTariff (8 + (k : ℝ)) (20 + (k : ℝ)) cLow cHigh t

/-- Defining equality for `threeClassStaggeredTariff`. -/
theorem threeClassStaggeredTariff_def (k : Fin 3) (cLow cHigh t : ℝ) :
    threeClassStaggeredTariff k cLow cHigh t =
      stepTariff (8 + (k : ℝ)) (20 + (k : ℝ)) cLow cHigh t := by rfl

/-- Expected individual electricity-price cost reduces to `∫₀ᵀ π(t) * aggConsumptionRaw T p m t`.
-/
theorem indivLawCost_elecPriceCost_eq {I : Type*} [Fintype I] [DecidableEq I]
    {T : ℝ} (hT : 0 ≤ T) (π : ℝ → ℝ) (p : ℝ → I → ℝ → ℝ)
    (α : ControlMap I T) (m : FlowLawPath I T) :
    indivLawCost T (fun _ ↦ 0) (elecPriceCost π p) (fun _ _ ↦ 0) α m =
      ∫ t in Set.Icc (0 : ℝ) T, π t * aggConsumptionRaw T p m t := by
  rw [indivLawCost_def, dite_eq_left hT]
  simp only [elecPriceCost_apply, Finset.sum_const_zero, add_zero, integral_zero,
    integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [aggConsumptionRaw_def, dite_eq_left hT, Set.projIcc_of_mem hT ht]

/-- Equal-weight `1 / 3` mixture `(1 / 3) • ∑ k : Fin 3, e k` of three population classes. -/
def threeClassAvg {E : Type*} [AddCommMonoid E] [SMul ℝ E] (e : Fin 3 → E) : E :=
  (1 / 3 : ℝ) • ∑ k : Fin 3, e k

/-- Defining equality for `threeClassAvg`. -/
theorem threeClassAvg_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (e : Fin 3 → E) :
    threeClassAvg e = (1 / 3 : ℝ) • ∑ k : Fin 3, e k := by rfl

/-- Evaluation formula for `threeClassAvg` on real-valued classes. -/
@[simp, grind =]
theorem threeClassAvg_real (e : Fin 3 → ℝ) :
    threeClassAvg e = (1 / 3 : ℝ) * (e 0 + e 1 + e 2) := by
  rw [threeClassAvg_def, smul_eq_mul, Fin.sum_univ_three]

/-- Pointwise Jensen convexity inequality for a 3-class mixture under convex `f_t`. -/
theorem coupling_threeClassAvg_le {f_t : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f_t) (e : Fin 3 → ℝ) :
    f_t (threeClassAvg e) ≤ threeClassAvg (fun k ↦ f_t (e k)) := by
  have hj := hf.map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (p := e)
    (fun _ _ ↦ by norm_num) (by simp) (fun _ _ ↦ Set.mem_univ _)
  have hL : (∑ i : Fin 3, (1 / 3 : ℝ) • e i) = threeClassAvg e := by
    rw [threeClassAvg_def, Finset.smul_sum]
  have hR : (∑ i : Fin 3, (1 / 3 : ℝ) • f_t (e i)) = threeClassAvg (fun k ↦ f_t (e k)) := by
    rw [threeClassAvg_def, Finset.smul_sum]
  rwa [hL, hR] at hj

/-- Quantitative `L²` strong-convexity Jensen bound for 3 classes under `IsCouplingCost`:
`F(ē) + (μ_f / 6) ∑_{k=0}^2 ‖e_k - ē‖² ≤ (1 / 3) ∑_{k=0}^2 F(e_k)`. -/
theorem aggCost_threeClassAvg_le {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) (e : Fin 3 → L2Interval T) :
    aggCost T f (threeClassAvg e) +
        (μ_f / 6) * ∑ k : Fin 3, ‖e k - threeClassAvg e‖ ^ 2 ≤
      (1 / 3 : ℝ) * ∑ k : Fin 3, aggCost T f (e k) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : L2Interval T ↦ aggCost T f x - μ_f / 2 * ‖x‖ ^ 2) :=
    strongConvexOn_iff_convex.mp (strongConvexOn_aggCost hf)
  have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (p := e)
    (fun _ _ ↦ by norm_num) (by simp) (fun _ _ ↦ Set.mem_univ _)
  have havg_sum : (∑ k : Fin 3, (1 / 3 : ℝ) • e k) = threeClassAvg e := by
    rw [threeClassAvg_def, Finset.smul_sum]
  rw [havg_sum] at hj
  simp only [smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hj
  have hvar : ∑ k : Fin 3, ‖e k - threeClassAvg e‖ ^ 2 =
      (∑ k : Fin 3, ‖e k‖ ^ 2) - 3 * ‖threeClassAvg e‖ ^ 2 := by
    have hpt : ∀ k : Fin 3, ‖e k - threeClassAvg e‖ ^ 2 =
        ‖e k‖ ^ 2 - 2 * ⟪e k, threeClassAvg e⟫_ℝ + ‖threeClassAvg e‖ ^ 2 := fun k ↦ by
      rw [norm_sub_sq_real]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ∑ k : Fin 3, e k = (3 : ℝ) • threeClassAvg e := by
      rw [threeClassAvg_def, smul_smul]; norm_num
    rw [h3, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hvar]
  linarith

/-- **Strict 3-class mixed-population coupling cost reduction** when two classes are distinct. -/
theorem aggCost_threeClassAvg_lt {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {e : Fin 3 → L2Interval T}
    (hne : ∃ j k : Fin 3, e j ≠ e k) :
    aggCost T f (threeClassAvg e) < (1 / 3 : ℝ) * ∑ k : Fin 3, aggCost T f (e k) := by
  have hle := aggCost_threeClassAvg_le hf e
  obtain ⟨j, k, hjk⟩ := hne
  have hpos_sum : 0 < ∑ i : Fin 3, ‖e i - threeClassAvg e‖ ^ 2 := by
    by_contra hzero
    push Not at hzero
    have h0 : ∀ i : Fin 3, ‖e i - threeClassAvg e‖ ^ 2 = 0 := fun i ↦
      le_antisymm ((Finset.single_le_sum (f := fun r : Fin 3 ↦ ‖e r - threeClassAvg e‖ ^ 2)
        (fun r _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hzero) (sq_nonneg _)
    have hj_eq : e j = threeClassAvg e :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 j)))
    have hk_eq : e k = threeClassAvg e :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 k)))
    exact hjk (hj_eq.trans hk_eq.symm)
  have hgap : 0 < (μ_f / 6) * ∑ i : Fin 3, ‖e i - threeClassAvg e‖ ^ 2 :=
    mul_pos (div_pos hf.pos_mu (by norm_num)) hpos_sum
  linarith

/-- General supremum peak bound `sup P_avg ≤ (1 / 3) ∑ sup P_k` on `[0, T]`. -/
theorem threeClassAvg_sup_le {T : ℝ} (hT : 0 ≤ T) {P : Fin 3 → ℝ → ℝ}
    (hbdd : ∀ k : Fin 3, BddAbove (P k '' Set.Icc (0 : ℝ) T)) :
    sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) T) ≤
      (1 / 3 : ℝ) * ∑ k : Fin 3, sSup (P k '' Set.Icc (0 : ℝ) T) := by
  refine csSup_le ⟨threeClassAvg (fun k ↦ P k 0), 0, left_mem_Icc.mpr hT, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [threeClassAvg_real, Fin.sum_univ_three]
  gcongr <;> exact le_csSup (hbdd _) ⟨t, ht, rfl⟩

/-- **Peak-load smoothing under disjoint class rebound windows** on `[0, T]`. -/
theorem threeClassAvg_sup_lt_of_disjoint_peaks {T c_base c_peak : ℝ}
    (hT : 0 ≤ T) (hcb : c_base < c_peak) {P : Fin 3 → ℝ → ℝ}
    {W : Fin 3 → Set ℝ} (hdisj : Pairwise (fun j k ↦ Disjoint (W j) (W k)))
    (hpeak : ∀ k : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, P k t ≤ c_peak)
    (hbase : ∀ k : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, t ∉ W k → P k t ≤ c_base) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, threeClassAvg (fun k ↦ P k t) ≤ (c_peak + 2 * c_base) / 3) ∧
      sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) T) ≤
        (c_peak + 2 * c_base) / 3 ∧
      sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) T) < c_peak := by
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      threeClassAvg (fun k ↦ P k t) ≤ (c_peak + 2 * c_base) / 3 := fun t ht ↦ by
    rw [threeClassAvg_real]
    by_cases h0 : t ∈ W 0
    · have h1 : t ∉ W 1 := fun h ↦ (hdisj (by decide : (0 : Fin 3) ≠ 1)).le_bot ⟨h0, h⟩
      have h2 : t ∉ W 2 := fun h ↦ (hdisj (by decide : (0 : Fin 3) ≠ 2)).le_bot ⟨h0, h⟩
      linarith [hpeak 0 t ht, hbase 1 t ht h1, hbase 2 t ht h2]
    · by_cases h1 : t ∈ W 1
      · have h2 : t ∉ W 2 := fun h ↦ (hdisj (by decide : (1 : Fin 3) ≠ 2)).le_bot ⟨h1, h⟩
        linarith [hbase 0 t ht h0, hpeak 1 t ht, hbase 2 t ht h2]
      · by_cases h2 : t ∈ W 2
        · linarith [hbase 0 t ht h0, hbase 1 t ht h1, hpeak 2 t ht]
        · linarith [hbase 0 t ht h0, hbase 1 t ht h1, hbase 2 t ht h2]
  have hsup : sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) T) ≤
      (c_peak + 2 * c_base) / 3 := by
    refine csSup_le ⟨threeClassAvg (fun k ↦ P k 0), 0, left_mem_Icc.mpr hT, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hpt t ht
  exact ⟨hpt, hsup, by linarith⟩

/-- **Explicit 3-class staggered step-tariff peak-reduction witness** on `[0, 24]`. -/
theorem threeClass_stepTariff_peak_reduction_witness :
    let P : Fin 3 → ℝ → ℝ := fun k t ↦
      if t ∈ Set.Ico (20 + (k : ℝ)) (21 + (k : ℝ)) then 1 else 0
    (threeClassStaggeredTariff 0 0 1 8 = 1 ∧
      threeClassStaggeredTariff 1 0 1 20 = 1 ∧
      threeClassStaggeredTariff 2 0 1 21 = 1) ∧
    (∀ k : Fin 3, sSup (P k '' Set.Icc (0 : ℝ) 24) = 1) ∧
    sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) 24) = 1 / 3 ∧
    sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) 24) < 1 ∧
    (∃ e : Fin 3 → L2Interval 24,
      (∀ k : Fin 3, aggCost 24 (fun _ x ↦ x ^ 2) (e k) = 1) ∧
      aggCost 24 (fun _ x ↦ x ^ 2) (threeClassAvg e) <
        (1 / 3 : ℝ) * ∑ k : Fin 3, aggCost 24 (fun _ x ↦ x ^ 2) (e k)) := by
  intro P
  have htariff : threeClassStaggeredTariff 0 0 1 8 = 1 ∧
      threeClassStaggeredTariff 1 0 1 20 = 1 ∧
      threeClassStaggeredTariff 2 0 1 21 = 1 := by
    simp only [threeClassStaggeredTariff_def, stepTariff_apply, Set.mem_Ico]
    refine ⟨ite_eq_left_iff.mpr fun h ↦ False.elim (h ?_),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ?_),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h ?_)⟩ <;> norm_num
  have hsingle : ∀ k : Fin 3, sSup (P k '' Set.Icc (0 : ℝ) 24) = 1 := fun k ↦ by
    have hk_mem : 20 + (k : ℝ) ∈ Set.Icc (0 : ℝ) 24 := by fin_cases k <;> norm_num
    have hP_at : P k (20 + (k : ℝ)) = 1 := by
      dsimp only [P]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨le_rfl, by linarith⟩)
    refine le_antisymm
      (csSup_le ⟨1, 20 + (k : ℝ), hk_mem, hP_at⟩ fun _ ⟨t, _, ht⟩ ↦ by
        rw [← ht]; dsimp only [P]; split_ifs <;> norm_num)
      (le_csSup ⟨1, fun _ ⟨t, _, ht⟩ ↦ by rw [← ht]; dsimp only [P]; split_ifs <;> norm_num⟩
        ⟨20 + (k : ℝ), hk_mem, hP_at⟩)
  let W : Fin 3 → Set ℝ := fun k ↦ Set.Ico (20 + (k : ℝ)) (21 + (k : ℝ))
  have hdisj : Pairwise (fun j k ↦ Disjoint (W j) (W k)) := fun j k hjk ↦ by
    change Disjoint (W j) (W k)
    rw [Set.disjoint_left]
    intro t hj hk
    fin_cases j <;> fin_cases k <;> simp only [W, Set.mem_Ico] at hj hk
    all_goals first | exact hjk rfl | (norm_num at hj hk; linarith)
  have hsmooth := threeClassAvg_sup_lt_of_disjoint_peaks (T := 24) (c_base := 0) (c_peak := 1)
    (P := P) (by norm_num) zero_lt_one hdisj
    (fun k t _ ↦ by dsimp only [P]; split_ifs <;> norm_num)
    (fun k t _ htW ↦ (ite_eq_right_iff.mpr fun h ↦ False.elim (htW h)).le)
  have hsup_eq : sSup ((fun t ↦ threeClassAvg (fun k ↦ P k t)) '' Set.Icc (0 : ℝ) 24) = 1 / 3 := by
    have havg_20 : threeClassAvg (fun k ↦ P k 20) = 1 / 3 := by
      rw [threeClassAvg_real]
      have h0 : P 0 20 = 1 := by
        dsimp only [P]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (by norm_num))
      have h1 : P 1 20 = 0 := by
        dsimp only [P]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by norm_num at h)
      have h2 : P 2 20 = 0 := by
        dsimp only [P]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (by norm_num at h)
      rw [h0, h1, h2]; norm_num
    exact le_antisymm (by linarith [hsmooth.2.1])
      (le_csSup ⟨1 / 3, fun _ ⟨t, ht, h⟩ ↦ by rw [← h]; linarith [hsmooth.1 t ht]⟩
        ⟨20, by norm_num, havg_20⟩)
  have hP_memLp : ∀ k : Fin 3, MemLp (P k) 2 (volume.restrict (Set.Icc (0 : ℝ) 24)) := fun k ↦
    memLp_two_Icc_of_bdd (Measurable.ite measurableSet_Ico measurable_const
      measurable_const).aestronglyMeasurable (C := 1) fun t _ ↦ by
        dsimp only [P]; split_ifs <;> norm_num
  let e : Fin 3 → L2Interval 24 := fun k ↦ (hP_memLp k).toLp (P k)
  have he_cost : ∀ k : Fin 3, aggCost 24 (fun _ x ↦ x ^ 2) (e k) = 1 := fun k ↦ by
    rw [aggCost_def]
    have hcoe : (fun t ↦ (e k t) ^ 2) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 24)]
        fun t ↦ (P k t) ^ 2 := by
      filter_upwards [(hP_memLp k).coeFn_toLp] with t ht; rw [ht]
    rw [integral_congr_ae hcoe]
    have hsq_eq : (fun t ↦ (P k t) ^ 2) = Set.indicator (W k) (fun _ ↦ (1 : ℝ)) := by
      ext t; dsimp only [P, W]; split_ifs with h <;> simp [h]
    have hsub : Set.Icc (0 : ℝ) 24 ∩ W k = W k := Set.inter_eq_right.mpr fun t ht ↦ by
      fin_cases k <;> simp only [W, Set.mem_Ico] at ht <;> norm_num at ht <;>
        exact ⟨by linarith, by linarith⟩
    rw [hsq_eq, setIntegral_indicator measurableSet_Ico, hsub, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Real.volume_Ico]
    norm_num [ENNReal.toReal_ofReal]
  have hf_coup : IsCouplingCost 24 2 2 (fun (_ : ℝ) x ↦ x ^ 2) := by
    simpa using isCouplingCost_quad_tracking (T := 24) (κ := 1) (r := fun _ ↦ 0)
      (by norm_num) one_pos continuousOn_const
  have he_ne : e 0 ≠ e 1 := fun heq ↦ by
    have hae : P 0 =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 24)] P 1 :=
      ((hP_memLp 0).coeFn_toLp.symm.trans
        (EventuallyEq.of_eq (congrArg (fun f : L2Interval 24 ↦ (f : ℝ → ℝ)) heq))).trans
        (hP_memLp 1).coeFn_toLp
    have hsub0 : W 0 ⊆ Set.Icc (0 : ℝ) 24 := fun t ht ↦ by
      simp only [W, Set.mem_Ico, Set.mem_Icc] at ht ⊢
      norm_num at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpos_meas : (volume.restrict (Set.Icc (0 : ℝ) 24)) (W 0) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub0, Real.volume_Ico]
      norm_num
    have hsub_ne : W 0 ⊆ {t : ℝ | P 0 t ≠ P 1 t} := fun t ht0 ↦ by
      have ht1 : t ∉ W 1 := fun h ↦ (hdisj (by decide : (0 : Fin 3) ≠ 1)).le_bot ⟨ht0, h⟩
      have hP0 : P 0 t = 1 := by
        change (if t ∈ Set.Ico (20 + ((0 : Fin 3) : ℝ)) (21 + ((0 : Fin 3) : ℝ)) then (1 : ℝ)
          else 0) = 1
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ht0)
      have hP1 : P 1 t = 0 := by
        change (if t ∈ Set.Ico (20 + ((1 : Fin 3) : ℝ)) (21 + ((1 : Fin 3) : ℝ)) then (1 : ℝ)
          else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (ht1 h)
      intro h_eq
      linarith
    have hzero_meas : (volume.restrict (Set.Icc (0 : ℝ) 24)) (W 0) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub_ne).trans (le_of_eq (ae_iff.mp hae)))
    exact hpos_meas hzero_meas
  exact ⟨htariff, hsingle, hsup_eq, by linarith, e, he_cost,
    aggCost_threeClassAvg_lt hf_coup ⟨0, 1, he_ne⟩⟩

end ElectricityTariffs

end Papers.arxiv_2511_01500.MeanFieldPDMP

end
