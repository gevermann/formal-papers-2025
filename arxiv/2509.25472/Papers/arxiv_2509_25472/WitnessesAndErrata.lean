module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.ComparativeStatics
public import Papers.arxiv_2509_25472.IntervalOptimality
public import Papers.arxiv_2509_25472.SimpleDualDensity
public import Papers.arxiv_2509_25472.SimpleDualRepresentation
public import TauCeti.Probability.Finance.SimpleStrategy.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Concrete Canonical Wiener-Space Witnesses and Source-Errata Counterexamples

Provides:
1. Joint non-vacuity instantiations of Theorem 1.1 (`\label{thm1.1}`), general risk aversion
   $\alpha > 0$ with $\Phi_0 \ne 0$, and Lemma 2.1 (`\label{lem1}`) on the canonical nontrivial
   Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi, gluedWienerProcess)`.
2. Compiling counterexamples on genuine paper objects (not unconstrained proxies) for each of the
   four mathematical discrepancies identified in `arxiv.tex`:
   * `\eqref{5}` (lines 384–388): omission of outer $\mathbb{E}_{\mathbb{Q}}[\cdot]$ renders the
     left-hand side a genuinely non-constant random variable.
   * Line 489: omission of the factor $\tfrac{1}{2}$ on $\mathcal{V}(T)(\mu - S_0)^2$ in the
     evaluation of `\eqref{number}` at $\theta = \mu - S_0$.
   * Line 175: $-\tfrac{1}{2} T^2$ instead of $-\tfrac{1}{4} T^2$ in the frictionless limit
     $\delta \to \infty$.
   * Line 250 (Remark 1.2): missing factors $\tfrac{1}{2}$ and $\tfrac{1}{4}$ (and writing
     $\kappa^2 T$ in place of $\kappa^2 \hat T$) in the rescaled frictionless limit
     $\hat\delta \to \infty$.

## Main declarations

* `Papers.«arxiv-2509.25472».exists_gluedWiener_theorem1_1_and_lemma2_1_witness`: non-degenerate
  joint witness for Theorem 1.1, dual attainment, strict suboptimality of zero trading, and
  Lemma 2.1 simple-density convergence.
* `Papers.«arxiv-2509.25472».exists_gluedWiener_alpha_nonzero_init_witness`: non-degenerate
  witness for $\alpha = 2$, $\Phi_0 = 1$.
* `Papers.«arxiv-2509.25472».exists_jointlyMeasurable_condExp_eq_5_witness`: existence of a
  jointly measurable version of $t \mapsto \mathbb{E}_{\mathbb{Q}}[B_5 - B_t \mid \mathcal{F}_t]$
  for the counterexample measure $\mathbb{Q}$.
* `Papers.«arxiv-2509.25472».counterexample_eq_5_gluedWiener`: refutation of un-integrated
  `\eqref{5}` (not a.s. constant, and not equal to the deterministic RHS of `\eqref{5}`).
* `Papers.«arxiv-2509.25472».counterexample_line_489`: refutation of line 489.
* `Papers.«arxiv-2509.25472».counterexample_line_175`: refutation of line 175.
* `Papers.«arxiv-2509.25472».counterexample_line_250_rescaled`,
  `Papers.«arxiv-2509.25472».counterexample_line_250_physical`,
  `Papers.«arxiv-2509.25472».counterexample_errata_2_3_4_concrete`: refutations of line 250.

## Source correspondence

* Section 1, lines 173–177 and 248–253; Section 2, lines 384–388 and 485–490 of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Joint Non-Vacuity Witnesses on `gluedWienerProcess` -/

section NonVacuityWitnesses

/-- Concrete non-degenerate joint instantiation of Theorem 1.1 (`\label{thm1.1}`), dual attainment,
strict suboptimality of zero trading, and Lemma 2.1 (`\label{lem1}`) on the canonical
`[Nontrivial]` Wiener space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi, gluedWienerProcess)`.
-/
theorem exists_gluedWiener_theorem1_1_and_lemma2_1_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (hW : IsFilteredPreBrownianReal ℱ W P)
      (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
      (δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0) (φ_opt : ℝ≥0 → Ω → ℝ) (Q_opt : Measure Ω),
      Nontrivial Ω ∧ 0 < δ ∧ 0 < T ∧ μ ≠ S₀ ∧
      IsAdmissibleStrategy ℱ P T φ_opt ∧
      (∀ ω, Continuous fun t : ℝ≥0 ↦ φ_opt t ω) ∧
      Integrable (fun ω ↦ Real.exp (-portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω)) P ∧
      expectedExpUtility P 1
          (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω) =
        -Real.exp (-(1 / 2 : ℝ) * hedgingValueKernel δ T * (μ - S₀) ^ 2 -
          (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) ∧
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) 0 T ω) <
        expectedExpUtility P 1
          (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω) ∧
      IsDualAdmissibleMeasure hW μ S₀ T Q_opt ∧
      dualObjective δ Φ₀ μ S₀ hW T Q_opt = optimalCertaintyEquivalent δ Φ₀ μ S₀ T ∧
      sInf (dualObjective δ Φ₀ μ S₀ hW T ''
          {Q | ∃ η : ℝ≥0 → Ω → ℝ, IsSimpleDualRate ℱ T η ∧
            Q = simpleDualMeasure hW hWc μ S₀ T η}) =
        sInf (dualObjective δ Φ₀ μ S₀ hW T '' {Q | IsDualAdmissibleMeasure hW μ S₀ T Q}) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := continuous_gluedWienerProcess
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let δ : ℝ := 1; let Φ₀ : ℝ := 0; let μ : ℝ := 2; let S₀ : ℝ := 1; let T : ℝ≥0 := 1
  have hδ : (0 : ℝ) < δ := one_pos
  have hT : (0 : ℝ≥0) < T := one_pos
  have hne : μ ≠ S₀ := by norm_num [μ, S₀]
  let φ_opt := optimalFeedbackStrategy δ Φ₀ μ S₀ W T
  let Q_opt := optimalDualMeasure δ Φ₀ μ S₀ hW T
  have hadm := isAdmissibleStrategy_optimalFeedbackStrategy hδ Φ₀ μ S₀ P hW_adp hWc T
  have hint := (integral_exp_neg_portfolioWealth_optimal hW hWc hδ Φ₀ μ S₀ T).1
  have hval : expectedExpUtility P 1
        (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω) =
      -Real.exp (-(1 / 2 : ℝ) * hedgingValueKernel δ T * (μ - S₀) ^ 2 -
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) := by
    simpa only [Φ₀, φ_opt] using expectedExpUtility_optimalFeedbackStrategy_zero hW hWc hδ μ S₀ T
  have h0_lt : expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) 0 T ω) <
      expectedExpUtility P 1
        (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω) := by
    rw [expectedExpUtility_zero_strategy_eq_neg_one, hval, neg_lt_neg_iff, Real.exp_lt_one_iff]
    have hV_pos : 0 < hedgingValueKernel δ T := hedgingValueKernel_pos hδ (by norm_num [T])
    have hint_pos : 0 < ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t := by
      have hsm := integral_hedgingValueKernel_strictMono hδ (by simp : (0 : ℝ) ∈ Ici 0)
        (by simp [T] : (T : ℝ) ∈ Ici 0) (by norm_num [T])
      simpa only [intervalIntegral.integral_same] using hsm
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hQ_adm := isDualAdmissibleMeasure_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hQ_val := dualObjective_optimalDualMeasure hW hWc hδ Φ₀ μ S₀ T
  have hlem1 := sInf_dualObjective_simpleDualMeasure_eq_sInf_dualAdmissible hW hWc hδ Φ₀ μ S₀ T
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, hWc, δ, Φ₀, μ, S₀, T, φ_opt, Q_opt,
    inferInstance, hδ, hT, hne, hadm,
    fun ω ↦ continuous_optimalFeedbackStrategy hδ Φ₀ μ S₀ (hWc ω),
    hint, hval, h0_lt, hQ_adm, hQ_val, hlem1⟩

/-- Concrete non-degenerate joint instantiation for general risk aversion `α = 2` and nonzero
initial share holding `Φ₀ = 1` on `gluedWienerProcess`. -/
theorem exists_gluedWiener_alpha_nonzero_init_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (_ : IsFilteredPreBrownianReal ℱ W P)
      (α δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0) (φ_opt : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ 0 < α ∧ α ≠ 1 ∧ 0 < δ ∧ Φ₀ ≠ 0 ∧ 0 < T ∧ μ ≠ S₀ ∧
      IsAdmissibleStrategy ℱ P T φ_opt ∧
      Integrable (fun ω ↦
        Real.exp (-α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω)) P ∧
      expectedExpUtility P α
          (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω) =
        -Real.exp (-optimalCertaintyEquivalent (α * δ) (α * Φ₀) μ S₀ T) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := continuous_gluedWienerProcess
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  let α : ℝ := 2; let δ : ℝ := 1; let Φ₀ : ℝ := 1; let μ : ℝ := 2; let S₀ : ℝ := 1; let T : ℝ≥0 := 1
  let φ_opt := optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T
  have hα : (0 : ℝ) < α := by norm_num [α]
  have hδ : (0 : ℝ) < δ := one_pos
  have hadm := isAdmissibleStrategy_optimalAlphaFeedbackStrategy hα hδ Φ₀ μ S₀ P hW_adp hWc T
  have hint0 := (integral_exp_neg_portfolioWealth_optimal hW hWc (mul_pos hα hδ) (α * Φ₀) μ S₀ T).1
  have hint : Integrable (fun ω ↦
      Real.exp (-α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W) φ_opt T ω)) P :=
    hint0.congr (.of_forall fun ω ↦ by
      dsimp only [φ_opt]
      have hmul : optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T = fun t ω' ↦
          α * optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T t ω' := by
        ext t ω'; rw [optimalAlphaFeedbackStrategy_apply, mul_inv_cancel_left₀ hα.ne']
      have hpw : -α * portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
            (optimalAlphaFeedbackStrategy α δ Φ₀ μ S₀ W T) T ω =
          -portfolioWealth (α * δ) (α * Φ₀) (ouStockPrice μ S₀ W)
            (optimalFeedbackStrategy (α * δ) (α * Φ₀) μ S₀ W T) T ω := by
        rw [hmul, ← alpha_mul_portfolioWealth hα.ne']; ring
      rw [hpw])
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, α, δ, Φ₀, μ, S₀, T, φ_opt,
    inferInstance, hα, by norm_num [α], hδ, one_ne_zero, one_pos, by norm_num [μ, S₀],
    hadm, hint, expectedExpUtility_optimalAlphaFeedbackStrategy hW hWc hα hδ Φ₀ μ S₀ T⟩

end NonVacuityWitnesses

/-! ### 2. Compiling Counterexamples for Compiled-Source Discrepancies -/

section ErrataCounterexamples

section Eq5Counterexample

private lemma ce5_setIntegral_Ioc_nnvolume_eq {a b : ℝ≥0} (hab : a ≤ b) (f : ℝ≥0 → ℝ) :
    (∫ u in Ioc a b, f u ∂nnvolume) = ∫ x in (a : ℝ)..(b : ℝ), f x.toNNReal := by
  have hmap : (nnvolume.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [show Set.Ioc a b = ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) from by
        ext u; simp [Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe],
      ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun (u : ℝ) (hu : u ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
        Set.mem_Ici.mpr (a.coe_nonneg.trans hu.1.le)]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  by_cases hint : IntegrableOn (fun x : ℝ ↦ f x.toNNReal) (Ioc (a : ℝ) (b : ℝ)) volume
  · rw [← hmap, integral_map NNReal.continuous_coe.measurable.aemeasurable
      (hmap ▸ hint.aestronglyMeasurable)]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [Real.toNNReal_coe])
  · have hnot : ¬ IntegrableOn f (Ioc a b) nnvolume := fun h ↦ hint (by
      rw [IntegrableOn, ← hmap]
      exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr
        (by rwa [show (fun x : ℝ ↦ f x.toNNReal) ∘ ((↑) : ℝ≥0 → ℝ) = f by
          ext u; simp [Real.toNNReal_coe]]))
    rw [integral_undef hnot, integral_undef hint]

/-- Partition `0 ≤ 1 ≤ 5` used in the `\eqref{5}` counterexample. -/
def ce5Partition : ℕ → ℝ≥0 :=
  fun j ↦ if j = 0 then 0 else if j = 1 then 1 else 5

/-- Piece-wise indicator slope `a j` supported on `(1, 5]` and equal to `1_{B_1 > 0}` at `j = 1`,
used in the `\eqref{5}` counterexample. -/
def ce5Slope (μ S₀ : ℝ) : ℕ → (ℕ → C(unitInterval, ℝ)) → ℝ :=
  fun j ω ↦ if j = 1 then (if 0 < ouCenteredPrice μ S₀ gluedWienerProcess 1 ω then 1 else 0) else 0

private lemma ce5Partition_mono : MonotoneOn ce5Partition (Set.Iic 2) := by
  intro i hi j hj hij
  have hi2 : i ≤ 2 := hi
  have hj2 : j ≤ 2 := hj
  interval_cases i <;> interval_cases j <;> simp [ce5Partition] at hij ⊢

private lemma ce5Slope_sm (μ S₀ : ℝ) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    ∀ j < 2, StronglyMeasurable[ℱ (ce5Partition j)] (ce5Slope μ S₀ j) := by
  intro hm ℱ j hj
  by_cases hj0 : j = 0
  · subst hj0
    have h0 : ce5Slope μ S₀ 0 = 0 := by ext ω; simp [ce5Slope]
    rw [h0]; exact stronglyMeasurable_const
  · have hj1 : j = 1 := by omega
    subst hj1
    have hW_adp : StronglyAdapted ℱ gluedWienerProcess :=
      Filtration.stronglyAdapted_natural hm
    have hB1 : StronglyMeasurable[ℱ 1] (ouCenteredPrice μ S₀ gluedWienerProcess 1) :=
      stronglyAdapted_ouCenteredPrice μ S₀ hW_adp continuous_gluedWienerProcess 1
    have h_eq : ce5Slope μ S₀ 1 =
        (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) ∘
          ouCenteredPrice μ S₀ gluedWienerProcess 1 := by
      ext ω
      simp only [ce5Slope, ↓reduceIte, Function.comp_apply, Set.indicator, Set.mem_Ioi]
    have hp1 : ce5Partition 1 = 1 := by simp [ce5Partition]
    rw [hp1, h_eq]
    exact ((measurable_const.indicator measurableSet_Ioi).comp hB1.measurable).stronglyMeasurable

private lemma ce5Slope_bdd (μ S₀ : ℝ) : ∀ j < 2, ∀ ω, |ce5Slope μ S₀ j ω| ≤ 1 := by
  intro j _ ω
  dsimp only [ce5Slope]
  split_ifs <;> norm_num

/-- Admissibility (`IsSimpleDualRate`) of the simple drift `simpleHolding ce5Partition 2
(ce5Slope μ S₀)` on `[0, 5]`. -/
theorem isSimpleDualRate_ce5Drift (μ S₀ : ℝ) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    IsSimpleDualRate ℱ 5 (simpleHolding ce5Partition 2 (ce5Slope μ S₀)) :=
  isSimpleDualRate_simpleHolding 5 zero_le_one rfl ce5Partition_mono (by simp [ce5Partition])
    (ce5Slope_sm μ S₀) (ce5Slope_bdd μ S₀)

private lemma ce5_integral_Ioc_holding (μ S₀ : ℝ) {t : ℝ≥0} (ht : t ≤ 5)
    (ω : ℕ → C(unitInterval, ℝ)) :
    (∫ u in Ioc t 5, simpleHolding ce5Partition 2 (ce5Slope μ S₀) u ω ∂nnvolume) =
      if t ≤ 1 then 4 * ce5Slope μ S₀ 1 ω else ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω := by
  have hη : ∀ u, simpleHolding ce5Partition 2 (ce5Slope μ S₀) u ω =
      (Ioc (1 : ℝ≥0) 5).indicator (fun _ ↦ ce5Slope μ S₀ 1 ω) u := by
    intro u
    rw [simpleHolding_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : ce5Slope μ S₀ 0 ω = 0 := by simp [ce5Slope]
    have hτ0 : ce5Partition 0 = 0 := by simp [ce5Partition]
    have hτ1 : ce5Partition 1 = 1 := by simp [ce5Partition]
    have hτ2 : ce5Partition 2 = 5 := by simp [ce5Partition]
    rw [hτ0, hτ1, hτ2, h0]; simp
  simp_rw [hη]
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const]
  by_cases ht1 : t ≤ 1
  · have hinter : Ioc t 5 ∩ Ioc (1 : ℝ≥0) 5 = Ioc (1 : ℝ≥0) 5 :=
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left ht1)
    simp only [ht1, ↓reduceIte]
    rw [hinter, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub (by norm_num), smul_eq_mul]; norm_num
  · have ht1' : 1 < t := lt_of_not_ge ht1
    have hinter : Ioc t 5 ∩ Ioc (1 : ℝ≥0) 5 = Ioc t 5 :=
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left ht1'.le)
    simp only [ht1, ↓reduceIte]
    rw [hinter, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub ht, smul_eq_mul]; rfl

private lemma ce5_pos_prob_halves (μ S₀ : ℝ) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    let η := simpleHolding ce5Partition 2 (ce5Slope μ S₀)
    let Q := simpleDualMeasure hW continuous_gluedWienerProcess μ S₀ 5 η
    0 < Q.real {ω | ouCenteredPrice μ S₀ gluedWienerProcess 1 ω ≤ 0} ∧
      0 < Q.real {ω | 0 < ouCenteredPrice μ S₀ gluedWienerProcess 1 ω} := by
  intro hm hW η Q
  have hη := isSimpleDualRate_ce5Drift μ S₀
  obtain ⟨hQ_prob, _, hRQ, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW continuous_gluedWienerProcess
      μ S₀ 5 hη
  let R := refMeasure hW μ S₀ 5
  obtain ⟨hR_bm, _⟩ :=
    isFilteredPreBrownianReal_ouRefBrownian hW continuous_gluedWienerProcess μ S₀ 5
  have hB_eq : ouRefBrownian μ S₀ gluedWienerProcess 5 1 =
      ouCenteredPrice μ S₀ gluedWienerProcess 1 := by
    ext ω
    exact ouRefBrownian_eq_ouCenteredPrice_of_zero_init μ S₀ continuous_gluedWienerProcess
      gluedWienerProcess_zero (by norm_num : (1 : ℝ≥0) ≤ 5) ω
  have hlaw : HasLaw (ouCenteredPrice μ S₀ gluedWienerProcess 1) (gaussianReal 0 1) R := by
    have h := hR_bm.hasLaw_eval 1
    rwa [hB_eq] at h
  have hB1_m : Measurable (ouCenteredPrice μ S₀ gluedWienerProcess 1) :=
    (stronglyAdapted_ouCenteredPrice μ S₀ (Filtration.stronglyAdapted_natural hm)
      continuous_gluedWienerProcess 1).measurable.mono
      ((Filtration.natural gluedWienerProcess hm).le 1) le_rfl
  have hR_pos_of_Ioo {l r : ℝ} (hlr : l < r) {s : Set ℝ}
      (hs_m : MeasurableSet s) (hs_sub : Ioo l r ⊆ s) :
      0 < Q.real (ouCenteredPrice μ S₀ gluedWienerProcess 1 ⁻¹' s) := by
    have hg_pos : 0 < (gaussianReal 0 (1 : ℝ≥0)).real s :=
      measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.mpr hlr)
        (by rw [EReal.preimage_coe_Ioo]; exact hs_sub)
    have hRs_eq : R.real (ouCenteredPrice μ S₀ gluedWienerProcess 1 ⁻¹' s) =
        (gaussianReal 0 (1 : ℝ≥0)).real s := by
      rw [← hlaw.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply hB1_m hs_m]
    have hR_ne : R (ouCenteredPrice μ S₀ gluedWienerProcess 1 ⁻¹' s) ≠ 0 := by
      intro h0
      rw [Measure.real_def, h0, ENNReal.toReal_zero] at hRs_eq
      linarith
    have hQ_ne : Q (ouCenteredPrice μ S₀ gluedWienerProcess 1 ⁻¹' s) ≠ 0 :=
      fun h0 ↦ hR_ne (hRQ h0)
    exact ENNReal.toReal_pos hQ_ne (measure_ne_top Q _)
  exact ⟨hR_pos_of_Ioo (l := -1) (r := 0) (by norm_num) measurableSet_Iic fun _ hx ↦ hx.2.le,
    hR_pos_of_Ioo (l := 0) (r := 1) (by norm_num) measurableSet_Ioi fun _ hx ↦ hx.1⟩

private lemma ce5_condExp_formula (μ S₀ : ℝ) :
    let ℱ := Filtration.natural gluedWienerProcess
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
    let Q := simpleDualMeasure hW continuous_gluedWienerProcess μ S₀ 5
      (simpleHolding ce5Partition 2 (ce5Slope μ S₀))
    (∀ t ∈ Ioc (0 : ℝ≥0) 1,
      Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t] =ᵐ[Q]
        fun ω ↦ 4 * Q[ce5Slope μ S₀ 1 | ℱ t] ω) ∧
    (∀ t ∈ Ioc (1 : ℝ≥0) 5,
      Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t] =ᵐ[Q]
        fun ω ↦ ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω) ∧
    (∀ t ∈ Ioc (0 : ℝ≥0) 5, ∀ᵐ ω ∂Q,
      (Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t] ω) ^ 2 ≤ 16) := by
  intro ℱ hW Q
  let η := simpleHolding ce5Partition 2 (ce5Slope μ S₀)
  have hη := isSimpleDualRate_ce5Drift μ S₀
  obtain ⟨hQ_prob, _, _, _, _, hWQ_bm, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW continuous_gluedWienerProcess
      μ S₀ 5 hη
  let W_Q := simpleDualBrownian μ S₀ gluedWienerProcess 5 η
  have hB_diff {t : ℝ≥0} (ht : t ≤ 5) (ω : ℕ → C(unitInterval, ℝ)) :
      ouCenteredPrice μ S₀ gluedWienerProcess 5 ω -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω =
        (W_Q 5 ω - W_Q t ω) + ∫ u in Ioc t 5, η u ω ∂nnvolume := by
    have hB_eq (s : ℝ≥0) (hs : s ≤ 5) :
        ouCenteredPrice μ S₀ gluedWienerProcess s ω =
          W_Q s ω + ∫ u in Ioc 0 s, η u ω ∂nnvolume := by
      have h0 := ouRefBrownian_eq_ouCenteredPrice_of_zero_init μ S₀ continuous_gluedWienerProcess
        gluedWienerProcess_zero hs ω
      dsimp only [W_Q]
      rw [← h0, simpleDualBrownian_apply, girsanovDrift_apply, min_eq_left hs]; ring
    have hint : IntegrableOn (fun u ↦ η u ω) (Ioc 0 5) nnvolume := by
      have h_eq : (fun u ↦ η u ω) =
          (Ioc (1 : ℝ≥0) 5).indicator (fun _ ↦ ce5Slope μ S₀ 1 ω) := by
        ext u
        dsimp only [η]
        rw [simpleHolding_def, Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : ce5Slope μ S₀ 0 ω = 0 := by simp [ce5Slope]
        have hτ0 : ce5Partition 0 = 0 := by simp [ce5Partition]
        have hτ1 : ce5Partition 1 = 1 := by simp [ce5Partition]
        have hτ2 : ce5Partition 2 = 5 := by simp [ce5Partition]
        rw [hτ0, hτ1, hτ2, h0]; simp
      rw [h_eq]
      exact (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
        measurableSet_Ioc
    have hsplit : (∫ u in Ioc 0 5, η u ω ∂nnvolume) =
        (∫ u in Ioc 0 t, η u ω ∂nnvolume) + ∫ u in Ioc t 5, η u ω ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) ht]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right ht))
        (hint.mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))
    rw [hB_eq 5 le_rfl, hB_eq t ht, hsplit]; ring
  have ha1_sm : StronglyMeasurable[ℱ 1] (ce5Slope μ S₀ 1) := by
    rw [show (1 : ℝ≥0) = ce5Partition 1 by simp [ce5Partition]]
    exact ce5Slope_sm μ S₀ 1 (by decide)
  have ha1_int : Integrable (ce5Slope μ S₀ 1) Q :=
    Integrable.of_bound (ha1_sm.mono (ℱ.le 1)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ce5Slope_bdd μ S₀ 1 (by decide) ω)
  have hpart1 : ∀ t ∈ Ioc (0 : ℝ≥0) 1,
      Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t] =ᵐ[Q]
        fun ω ↦ 4 * Q[ce5Slope μ S₀ 1 | ℱ t] ω := by
    intro t ht
    have ht5 : t ≤ 5 := ht.2.trans (by norm_num)
    have hfn : (fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω') =
        (W_Q 5 - W_Q t) + fun ω' ↦ (4 : ℝ) * ce5Slope μ S₀ 1 ω' := by
      ext ω
      rw [Pi.add_apply, Pi.sub_apply, hB_diff ht5 ω, ce5_integral_Ioc_holding μ S₀ ht5 ω]
      simp only [ht.2, ↓reduceIte]
    have hWQ_sub : Integrable (W_Q 5 - W_Q t) Q :=
      (hWQ_bm.integrable_eval 5).sub (hWQ_bm.integrable_eval t)
    have ha_mul : Integrable (fun ω' ↦ (4 : ℝ) * ce5Slope μ S₀ 1 ω') Q := ha1_int.const_mul 4
    have hwq0 : Q[W_Q 5 - W_Q t | ℱ t] =ᵐ[Q] fun _ ↦ 0 := hWQ_bm.condExp_sub ht5
    filter_upwards [hfn ▸ condExp_add hWQ_sub ha_mul (ℱ t),
      hwq0, condExp_smul (4 : ℝ) (ce5Slope μ S₀ 1) (ℱ t)] with ω hc hz hs
    rw [hc, Pi.add_apply, hz, zero_add]
    exact hs
  have hpart2 : ∀ t ∈ Ioc (1 : ℝ≥0) 5,
      Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t] =ᵐ[Q]
        fun ω ↦ ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω := by
    intro t ht
    have h1t : 1 ≤ t := ht.1.le
    have hfn : (fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω') =
        (W_Q 5 - W_Q t) + fun ω' ↦ ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω' := by
      ext ω
      rw [Pi.add_apply, Pi.sub_apply, hB_diff ht.2 ω, ce5_integral_Ioc_holding μ S₀ ht.2 ω]
      simp only [not_le.mpr ht.1, ↓reduceIte]
    have hWQ_sub : Integrable (W_Q 5 - W_Q t) Q :=
      (hWQ_bm.integrable_eval 5).sub (hWQ_bm.integrable_eval t)
    have ha_mul : Integrable (fun ω' ↦ ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω') Q :=
      ha1_int.const_mul _
    have hsm_t : StronglyMeasurable[ℱ t] (fun ω' ↦ ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω') :=
      stronglyMeasurable_const.mul (ha1_sm.mono (ℱ.mono h1t))
    have hce_t := condExp_of_stronglyMeasurable (ℱ.le t) hsm_t ha_mul
    have hwq0 : Q[W_Q 5 - W_Q t | ℱ t] =ᵐ[Q] fun _ ↦ 0 := hWQ_bm.condExp_sub ht.2
    filter_upwards [hfn ▸ condExp_add hWQ_sub ha_mul (ℱ t), hwq0] with ω hc hz
    rw [hc, Pi.add_apply, hz, zero_add, hce_t]
  refine ⟨hpart1, hpart2, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have ha1_nn : ∀ᵐ ω ∂Q, 0 ≤ ce5Slope μ S₀ 1 ω := .of_forall fun ω ↦ by
      dsimp only [ce5Slope]; split_ifs <;> norm_num
    have ha1_le1 : ∀ᵐ ω ∂Q, ce5Slope μ S₀ 1 ω ≤ 1 := .of_forall fun ω ↦ by
      dsimp only [ce5Slope]; split_ifs <;> norm_num
    have hce_nn : 0 ≤ᵐ[Q] Q[ce5Slope μ S₀ 1 | ℱ t] := condExp_nonneg ha1_nn
    have hce_le : Q[ce5Slope μ S₀ 1 | ℱ t] ≤ᵐ[Q] Q[fun _ ↦ (1 : ℝ) | ℱ t] :=
      condExp_mono ha1_int (integrable_const (1 : ℝ)) ha1_le1
    filter_upwards [hpart1 t ⟨ht.1, ht1⟩, hce_nn, hce_le] with ω hω h0 h1
    rw [Pi.zero_apply] at h0
    rw [condExp_const (ℱ.le t) (1 : ℝ)] at h1
    dsimp only at h1
    rw [hω]
    have h4 : 0 ≤ 4 * Q[ce5Slope μ S₀ 1 | ℱ t] ω ∧ 4 * Q[ce5Slope μ S₀ 1 | ℱ t] ω ≤ 4 :=
      ⟨by linarith, by linarith⟩
    nlinarith
  · have ht1' : 1 < t := lt_of_not_ge ht1
    filter_upwards [hpart2 t ⟨ht1', ht.2⟩] with ω hω
    rw [hω]
    have h5t : 0 ≤ (5 : ℝ) - (t : ℝ) ∧ (5 : ℝ) - (t : ℝ) ≤ 4 :=
      ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.2), by
        have : (1 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht1'.le
        linarith⟩
    have ha01 : 0 ≤ ce5Slope μ S₀ 1 ω ∧ ce5Slope μ S₀ 1 ω ≤ 1 := by
      dsimp only [ce5Slope]; split_ifs <;> norm_num
    have h04 : 0 ≤ ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω ∧
        ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω ≤ 4 :=
      ⟨mul_nonneg h5t.1 ha01.1, by nlinarith⟩
    nlinarith

/-- Jointly measurable conditional-expectation representative for the `\eqref{5}` counterexample
measure `Q` (showing non-vacuity of the jointly measurable hypothesis in
`counterexample_eq_5_gluedWiener`). -/
theorem exists_jointlyMeasurable_condExp_eq_5_witness (μ S₀ : ℝ) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    let η := simpleHolding ce5Partition 2 (ce5Slope μ S₀)
    let Q := simpleDualMeasure hW continuous_gluedWienerProcess μ S₀ 5 η
    ∃ M₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ,
      StronglyMeasurable (Function.uncurry M₀) ∧
      ∀ t ∈ Ioc (0 : ℝ≥0) 5,
        M₀ t =ᵐ[Q] Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t] := by
  intro hm ℱ hW η Q
  have hη := isSimpleDualRate_ce5Drift μ S₀
  obtain ⟨hQ_prob, _, _, _, _, hWQ_bm, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW continuous_gluedWienerProcess
      μ S₀ 5 hη
  have hcWQ : ∀ ω, Continuous fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ gluedWienerProcess 5 η t ω :=
    continuous_simpleDualBrownian_of_isSimpleDualRate continuous_gluedWienerProcess μ S₀ hη
  have hWQ_meas : ∀ t, StronglyMeasurable (simpleDualBrownian μ S₀ gluedWienerProcess 5 η t) :=
    stronglyMeasurable_simpleDualBrownian μ S₀ (Filtration.stronglyAdapted_natural hm)
      continuous_gluedWienerProcess hη
  have hnat : ∀ t ≤ (5 : ℝ≥0), ℱ t ≤ (Filtration.natural gluedWienerProcess hm).nullAugment
      stdWienerInfinitePi t :=
    fun t _ ↦ Filtration.le_nullAugment ℱ stdWienerInfinitePi t
  have hWQ_nat := filtration_le_nullAugment_simpleDualBrownian_of_natural hW
    continuous_gluedWienerProcess μ S₀ hm hnat hη hWQ_meas 1 (by norm_num)
  have ha1_sm : StronglyMeasurable[ℱ 1] (ce5Slope μ S₀ 1) := by
    rw [show (1 : ℝ≥0) = ce5Partition 1 by simp [ce5Partition]]
    exact ce5Slope_sm μ S₀ 1 (by decide)
  have ha1_lp : MemLp (ce5Slope μ S₀ 1) 2 Q :=
    MemLp.of_bound (ha1_sm.mono (ℱ.le 1)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ce5Slope_bdd μ S₀ 1 (by decide) ω)
  obtain ⟨Z₁, hZ₁, _, hrepr⟩ := hWQ_bm.exists_brownianIntegrable_ae_eq_integral_add_itoIntegral
    (.of_forall hcWQ) hWQ_meas hWQ_nat ha1_sm ha1_lp
  let M₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    if t ≤ 1 then 4 * ((∫ ω', ce5Slope μ S₀ 1 ω' ∂Q) + hWQ_bm.itoIntegral Z₁ t ω)
    else ((5 : ℝ) - (t : ℝ)) * ce5Slope μ S₀ 1 ω
  refine ⟨M₀, ?_, ?_⟩
  · have hI_sm : StronglyMeasurable (Function.uncurry (hWQ_bm.itoIntegral Z₁)) :=
      (hWQ_bm.isStronglyPredictable_itoIntegral (.of_forall hcWQ) hZ₁).mono ℱ.predictable_le_prod
    have hsm1 : StronglyMeasurable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
        4 * ((∫ ω', ce5Slope μ S₀ 1 ω' ∂Q) + hWQ_bm.itoIntegral Z₁ p.1 p.2)) :=
      stronglyMeasurable_const.mul (stronglyMeasurable_const.add hI_sm)
    have hsm2 : StronglyMeasurable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
        ((5 : ℝ) - (p.1 : ℝ)) * ce5Slope μ S₀ 1 p.2) :=
      (continuous_const.sub NNReal.continuous_coe).measurable.comp
        measurable_fst |>.stronglyMeasurable.mul
        ((ha1_sm.mono (ℱ.le 1)).comp_measurable measurable_snd)
    have hm_set : MeasurableSet {p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) | p.1 ≤ 1} :=
      measurableSet_le measurable_fst measurable_const
    exact hsm1.ite hm_set hsm2
  · obtain ⟨hp1, hp2, _⟩ := ce5_condExp_formula μ S₀
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hce := hWQ_bm.condExp_ae_eq_integral_add_itoIntegral_of_repr (.of_forall hcWQ)
        hZ₁ hrepr ht1
      filter_upwards [hp1 t ⟨ht.1, ht1⟩, hce] with ω hω1 hω2
      dsimp only [M₀]
      simp only [ht1, ↓reduceIte]
      rw [hω1, hω2]
    · have ht1' : 1 < t := lt_of_not_ge ht1
      filter_upwards [hp2 t ⟨ht1', ht.2⟩] with ω hω
      dsimp only [M₀]
      simp only [ht1, ↓reduceIte]
      rw [hω]

/-- **Erratum 1 counterexample (`\eqref{5}`, `arxiv.tex:384-388`)**: on the canonical Wiener space
with simple dual drift `η = simpleHolding ce5Partition 2 (ce5Slope μ S₀)` on `[0, 5]`, the outer
expectation $\mathbb{E}_{\mathbb{Q}}$ was omitted on the left-hand side of `\eqref{5}`.
Consequently, for **any** jointly measurable representative `M` of
$t \mapsto \mathbb{E}_{\mathbb{Q}}[B_5 - B_t \mid \mathcal{F}_t]$, the random path integral
$\int_0^5 M_t(\omega)^2\,\mathrm{d}t$ is **not** $\mathbb{Q}$-a.s. constant (and hence does not
$\mathbb{Q}$-a.s. equal the deterministic right-hand side of `\eqref{5}`, whereas the repaired
identity `integral_sq_condExp_ouCenteredPrice_sub_simpleDualMeasure_eq` takes the outer
$\mathbb{E}_Q$). -/
theorem counterexample_eq_5_gluedWiener (μ S₀ : ℝ) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    let η := simpleHolding ce5Partition 2 (ce5Slope μ S₀)
    let Q := simpleDualMeasure hW continuous_gluedWienerProcess μ S₀ 5 η
    let hWQ_bm := (isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW
      continuous_gluedWienerProcess μ S₀ 5 (isSimpleDualRate_ce5Drift μ S₀)).2.2.2.2.2.1
    let a_det := simpleDualMean Q ce5Partition 2 (ce5Slope μ S₀)
    let l := simpleDualKernel hWQ_bm ce5Partition 2 (ce5Slope μ S₀)
    let detRHS : ℝ :=
      (∫ t in Ioc 0 5, (∫ u in Ioc t 5, a_det u ∂nnvolume) ^ 2 ∂nnvolume) +
        ∫ s in Ioc 0 5, ∫ ω,
          (∫ t in Ioc s 5, (∫ u in Ioc t 5, l u s ω ∂nnvolume) ^ 2 ∂nnvolume) ∂Q ∂nnvolume
    IsSimpleDualRate ℱ 5 η ∧
    (∀ M : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ,
      AEStronglyMeasurable (Function.uncurry M) ((nnvolume.restrict (Ioc 0 5)).prod Q) →
      (∀ t ∈ Ioc (0 : ℝ≥0) 5,
        M t =ᵐ[Q] Q[fun ω' ↦ ouCenteredPrice μ S₀ gluedWienerProcess 5 ω' -
          ouCenteredPrice μ S₀ gluedWienerProcess t ω' | ℱ t]) →
      (¬ ∃ C : ℝ, ∀ᵐ ω ∂Q, (∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume) = C) ∧
      ¬ (∀ᵐ ω ∂Q, (∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume) = detRHS)) := by
  intro hm ℱ hW η Q hWQ_bm a_det l detRHS
  have hη := isSimpleDualRate_ce5Drift μ S₀
  refine ⟨hη, fun M hM_asm hM_ce ↦ ?_⟩
  have h_not_const :
      ¬ ∃ C : ℝ, ∀ᵐ ω ∂Q, (∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume) = C := by
    rintro ⟨C, hC⟩
    obtain ⟨hQ_prob, _, _, _, _, _, _⟩ :=
      isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW
        continuous_gluedWienerProcess μ S₀ 5 hη
    have : IsFiniteMeasure (nnvolume.restrict (Ioc (0 : ℝ≥0) 5)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    obtain ⟨_, hpart2, hbd⟩ := ce5_condExp_formula μ S₀
    have hM_bd_slice (t : ℝ≥0) (ht : t ∈ Ioc (0 : ℝ≥0) 5) : ∀ᵐ ω ∂Q, (M t ω) ^ 2 ≤ 16 := by
      filter_upwards [hM_ce t ht, hbd t ht] with ω hω h16
      rwa [hω]
    have hM2_asm : AEStronglyMeasurable
        (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (M p.1 p.2) ^ 2)
        ((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q) := hM_asm.pow 2
    let f := hM2_asm.mk (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (M p.1 p.2) ^ 2)
    have hf_ae : (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (M p.1 p.2) ^ 2) =ᵐ[
        (nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q] f := hM2_asm.ae_eq_mk
    have hf_le16 : ∀ᵐ p ∂((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q), f p ≤ 16 := by
      have hm_set : MeasurableSet {p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) | f p ≤ 16} :=
        measurableSet_le hM2_asm.stronglyMeasurable_mk.measurable measurable_const
      rw [Measure.ae_prod_iff_ae_ae hm_set]
      filter_upwards [Measure.ae_ae_of_ae_prod hf_ae, ae_restrict_mem measurableSet_Ioc]
        with t htf ht
      filter_upwards [htf, hM_bd_slice t ht] with ω hω1 hω2
      change (M t ω) ^ 2 = f (t, ω) at hω1; linarith
    have hM2_le16 : ∀ᵐ p ∂((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q),
        (M p.1 p.2) ^ 2 ≤ 16 := by
      filter_upwards [hf_ae, hf_le16] with p hp1 hp2
      change (M p.1 p.2) ^ 2 = f p at hp1; linarith
    have hM2_prod : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦ (M p.1 p.2) ^ 2)
        ((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q) :=
      (integrable_const (16 : ℝ)).mono' hM2_asm (hM2_le16.mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp)
    have hB1_m : Measurable (ouCenteredPrice μ S₀ gluedWienerProcess 1) :=
      (stronglyAdapted_ouCenteredPrice μ S₀ (Filtration.stronglyAdapted_natural hm)
        continuous_gluedWienerProcess 1).measurable.mono (ℱ.le 1) le_rfl
    let A₀ : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω | ouCenteredPrice μ S₀ gluedWienerProcess 1 ω ≤ 0}
    let A₁ : Set (ℕ → C(unitInterval, ℝ)) :=
      {ω | 0 < ouCenteredPrice μ S₀ gluedWienerProcess 1 ω}
    have hA₀_m : MeasurableSet A₀ := measurableSet_le hB1_m measurable_const
    have hA₁_m : MeasurableSet A₁ := measurableSet_lt measurable_const hB1_m
    obtain ⟨hQ0_pos, hQ1_pos⟩ := ce5_pos_prob_halves μ S₀
    have h_swap (A : Set (ℕ → C(unitInterval, ℝ))) (hA : MeasurableSet A) :
        (∫ t in Ioc (0 : ℝ≥0) 5, ∫ ω in A, (M t ω) ^ 2 ∂Q ∂nnvolume) =
          ∫ ω in A, ∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume ∂Q := by
      have h_ind_int : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
            A.indicator (fun _ ↦ (1 : ℝ)) p.2 * (M p.1 p.2) ^ 2)
          ((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q) :=
        (hM2_prod.indicator (MeasurableSet.univ.prod hA)).congr (.of_forall fun p ↦ by
          by_cases hp : p.2 ∈ A <;> simp [Set.mem_prod, hp])
      have hsw := integral_integral_swap
        (f := fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * (M t ω) ^ 2) h_ind_int
      have hLHS_eq : (∫ t in Ioc (0 : ℝ≥0) 5,
            ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω * (M t ω) ^ 2 ∂Q ∂nnvolume) =
          ∫ t in Ioc (0 : ℝ≥0) 5, ∫ ω in A, (M t ω) ^ 2 ∂Q ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        rw [← integral_indicator hA]
        refine integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
      have hRHS_eq : (∫ ω, ∫ t in Ioc (0 : ℝ≥0) 5,
            A.indicator (fun _ ↦ (1 : ℝ)) ω * (M t ω) ^ 2 ∂nnvolume ∂Q) =
          ∫ ω in A, ∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume ∂Q := by
        rw [← integral_indicator hA]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [integral_const_mul]
        by_cases hω : ω ∈ A <;> simp [hω]
      exact hLHS_eq.symm.trans (hsw.trans hRHS_eq)
    have hM2_Q_ae : ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) 5)),
        Integrable (fun ω ↦ (M t ω) ^ 2) Q :=
      ((integrable_prod_iff hM2_prod.aestronglyMeasurable).mp hM2_prod).1
    have hC_upper : C ≤ 16 := by
      have hLHS_C : (∫ ω in A₀, ∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume ∂Q) =
          C * Q.real A₀ := by
        rw [setIntegral_congr_ae hA₀_m (hC.mono fun ω hω _ ↦ hω), setIntegral_const, smul_eq_mul,
          mul_comm, Measure.real_def]
      have h_ind_int : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
            A₀.indicator (fun _ ↦ (1 : ℝ)) p.2 * (M p.1 p.2) ^ 2)
          ((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q) :=
        (hM2_prod.indicator (MeasurableSet.univ.prod hA₀_m)).congr (.of_forall fun p ↦ by
          by_cases hp : p.2 ∈ A₀ <;> simp [Set.mem_prod, hp])
      have h5 : IntegrableOn (fun t ↦ ∫ ω in A₀, (M t ω) ^ 2 ∂Q) (Ioc 0 5) nnvolume := by
        refine h_ind_int.integral_prod_left.congr (.of_forall fun t ↦ ?_)
        dsimp only
        rw [← integral_indicator hA₀_m]
        exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A₀ <;> simp [hω])
      have h01 : (∫ t in Ioc (0 : ℝ≥0) 1, ∫ ω in A₀, (M t ω) ^ 2 ∂Q ∂nnvolume) ≤
          16 * Q.real A₀ := by
        have hint_lhs :
            IntegrableOn (fun t ↦ ∫ ω in A₀, (M t ω) ^ 2 ∂Q) (Ioc 0 1) nnvolume :=
          h5.mono_set (Ioc_subset_Ioc_right (by norm_num))
        have hM2_Q_01 : ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) 1)),
            Integrable (fun ω ↦ (M t ω) ^ 2) Q :=
          ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (by norm_num)) le_rfl)
            hM2_Q_ae
        have hpt : ∀ᵐ t ∂(nnvolume.restrict (Ioc (0 : ℝ≥0) 1)),
            (∫ ω in A₀, (M t ω) ^ 2 ∂Q) ≤ 16 * Q.real A₀ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hM2_Q_01] with t ht hM2t
          have ht5 : t ∈ Ioc (0 : ℝ≥0) 5 := ⟨ht.1, ht.2.trans (by norm_num)⟩
          calc (∫ ω in A₀, (M t ω) ^ 2 ∂Q)
              ≤ ∫ _ in A₀, (16 : ℝ) ∂Q :=
                integral_mono_ae hM2t.restrict (integrable_const _)
                  (ae_restrict_of_ae (hM_bd_slice t ht5))
            _ = 16 * Q.real A₀ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        calc (∫ t in Ioc (0 : ℝ≥0) 1, ∫ ω in A₀, (M t ω) ^ 2 ∂Q ∂nnvolume)
            ≤ ∫ _ in Ioc (0 : ℝ≥0) 1, 16 * Q.real A₀ ∂nnvolume :=
              setIntegral_mono_ae_restrict hint_lhs
                (integrableOn_const (by rw [nnvolume_Ioc]; simp)) hpt
          _ = 16 * Q.real A₀ := by
              rw [setIntegral_const, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
                NNReal.coe_sub zero_le_one, NNReal.coe_one, NNReal.coe_zero, sub_zero,
                smul_eq_mul, one_mul]
      have h15 : (∫ t in Ioc (1 : ℝ≥0) 5, ∫ ω in A₀, (M t ω) ^ 2 ∂Q ∂nnvolume) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hM_ce t ⟨(zero_lt_one.trans ht.1), ht.2⟩, hpart2 t ht] with ω hω1 hω2 hωA
        have hle : ¬ 0 < ouCenteredPrice μ S₀ gluedWienerProcess 1 ω := not_lt.mpr hωA
        have ha0 : ce5Slope μ S₀ 1 ω = 0 := by
          simp only [ce5Slope, ↓reduceIte, hle]
        rw [hω1, hω2, ha0, mul_zero, zero_pow two_ne_zero]
      have hsplit : (∫ t in Ioc (0 : ℝ≥0) 5, ∫ ω in A₀, (M t ω) ^ 2 ∂Q ∂nnvolume) =
          (∫ t in Ioc (0 : ℝ≥0) 1, ∫ ω in A₀, (M t ω) ^ 2 ∂Q ∂nnvolume) +
            ∫ t in Ioc (1 : ℝ≥0) 5, ∫ ω in A₀, (M t ω) ^ 2 ∂Q ∂nnvolume := by
        rw [← Ioc_union_Ioc_eq_Ioc (zero_le_one : (0 : ℝ≥0) ≤ 1) (by norm_num : (1 : ℝ≥0) ≤ 5)]
        exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (h5.mono_set (Ioc_subset_Ioc_right (by norm_num)))
          (h5.mono_set (Ioc_subset_Ioc_left zero_le_one))
      have hCmul : C * Q.real A₀ ≤ 16 * Q.real A₀ := by
        rw [← hLHS_C, ← h_swap A₀ hA₀_m, hsplit, h15, add_zero]; exact h01
      exact le_of_mul_le_mul_right hCmul hQ0_pos
    have hC_lower : (64 / 3 : ℝ) ≤ C := by
      have hLHS_C : (∫ ω in A₁, ∫ t in Ioc (0 : ℝ≥0) 5, (M t ω) ^ 2 ∂nnvolume ∂Q) =
          C * Q.real A₁ := by
        rw [setIntegral_congr_ae hA₁_m (hC.mono fun ω hω _ ↦ hω), setIntegral_const, smul_eq_mul,
          mul_comm, Measure.real_def]
      have h_ind_int : Integrable (fun p : ℝ≥0 × (ℕ → C(unitInterval, ℝ)) ↦
            A₁.indicator (fun _ ↦ (1 : ℝ)) p.2 * (M p.1 p.2) ^ 2)
          ((nnvolume.restrict (Ioc (0 : ℝ≥0) 5)).prod Q) :=
        (hM2_prod.indicator (MeasurableSet.univ.prod hA₁_m)).congr (.of_forall fun p ↦ by
          by_cases hp : p.2 ∈ A₁ <;> simp [Set.mem_prod, hp])
      have h5 : IntegrableOn (fun t ↦ ∫ ω in A₁, (M t ω) ^ 2 ∂Q) (Ioc 0 5) nnvolume := by
        refine h_ind_int.integral_prod_left.congr (.of_forall fun t ↦ ?_)
        dsimp only
        rw [← integral_indicator hA₁_m]
        exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A₁ <;> simp [hω])
      have hge_15 : (∫ t in Ioc (1 : ℝ≥0) 5, ∫ ω in A₁, (M t ω) ^ 2 ∂Q ∂nnvolume) ≤
          ∫ t in Ioc (0 : ℝ≥0) 5, ∫ ω in A₁, (M t ω) ^ 2 ∂Q ∂nnvolume :=
        setIntegral_mono_set h5 (.of_forall fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ ht ↦ Ioc_subset_Ioc_left zero_le_one ht)
      have h15_eq : (∫ t in Ioc (1 : ℝ≥0) 5, ∫ ω in A₁, (M t ω) ^ 2 ∂Q ∂nnvolume) =
          (64 / 3 : ℝ) * Q.real A₁ := by
        have hslice : ∀ t ∈ Ioc (1 : ℝ≥0) 5,
            (∫ ω in A₁, (M t ω) ^ 2 ∂Q) = ((5 : ℝ) - (t : ℝ)) ^ 2 * Q.real A₁ := by
          intro t ht
          have hae : ∀ᵐ ω ∂Q, ω ∈ A₁ → (M t ω) ^ 2 = ((5 : ℝ) - (t : ℝ)) ^ 2 := by
            filter_upwards [hM_ce t ⟨zero_lt_one.trans ht.1, ht.2⟩, hpart2 t ht]
              with ω hω1 hω2 hωA
            have hlt : 0 < ouCenteredPrice μ S₀ gluedWienerProcess 1 ω := hωA
            have ha1 : ce5Slope μ S₀ 1 ω = 1 := by
              simp only [ce5Slope, ↓reduceIte, hlt]
            rw [hω1, hω2, ha1, mul_one]
          rw [setIntegral_congr_ae hA₁_m hae, setIntegral_const, smul_eq_mul, mul_comm,
            Measure.real_def]
        rw [setIntegral_congr_fun measurableSet_Ioc hslice,
          ce5_setIntegral_Ioc_nnvolume_eq (by norm_num : (1 : ℝ≥0) ≤ 5)]
        simp only [NNReal.coe_one, NNReal.coe_ofNat]
        have hsub_eq : (∫ t in (1 : ℝ)..5, ((5 : ℝ) - (t.toNNReal : ℝ)) ^ 2 * Q.real A₁) =
            ∫ t in (1 : ℝ)..5, ((5 : ℝ) - t) ^ 2 * Q.real A₁ :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 5)] at ht
            rw [Real.coe_toNNReal t (by linarith [ht.1])]
        rw [hsub_eq]
        have hmul : (∫ t in (1 : ℝ)..5, ((5 : ℝ) - t) ^ 2 * Q.real A₁) =
            (∫ t in (1 : ℝ)..5, ((5 : ℝ) - t) ^ 2) * Q.real A₁ :=
          intervalIntegral.integral_mul_const _ _
        have hpoly : (∫ t in (1 : ℝ)..5, ((5 : ℝ) - t) ^ 2) = (64 / 3 : ℝ) := by
          rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) 5, sub_self,
            show (5 : ℝ) - 1 = 4 by norm_num, integral_pow]
          norm_num
        rw [hmul, hpoly]
      have hCmul : (64 / 3 : ℝ) * Q.real A₁ ≤ C * Q.real A₁ := by
        rw [← hLHS_C, ← h_swap A₁ hA₁_m, ← h15_eq]; exact hge_15
      exact le_of_mul_le_mul_right hCmul hQ1_pos
    linarith
  exact ⟨h_not_const, fun hdet ↦ h_not_const ⟨detRHS, hdet⟩⟩

end Eq5Counterexample

/-- **Erratum 2 counterexample (`arxiv.tex:485-490`)**: in the proof of Theorem 1.1, evaluating
`\eqref{number}` at $\theta = \mu - S_0$ (with $\Phi_0 = 0$) produces
$\tfrac{1}{2}\mathcal{V}(T)(\mu - S_0)^2$, not $\mathcal{V}(T)(\mu - S_0)^2$. -/
theorem counterexample_line_489 {δ : ℝ} (hδ : 0 < δ) {T : ℝ≥0} (hT : 0 < T)
    {μ S₀ : ℝ} (hne : μ ≠ S₀) :
    dualSliceFunctional δ 0 (μ - S₀) 0 (T : ℝ)
        (dualSliceMinimizer δ 0 (μ - S₀) 0 (T : ℝ)) ≠
      hedgingValueKernel δ (T : ℝ) * (μ - S₀) ^ 2 := by
  rw [dualSliceFunctional_zero_dualSliceMinimizer hδ (μ - S₀) T.coe_nonneg, sub_zero]
  have hpos : 0 < hedgingValueKernel δ (T : ℝ) * (μ - S₀) ^ 2 :=
    mul_pos (hedgingValueKernel_pos hδ (NNReal.coe_pos.mpr hT))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

/-- **Erratum 3 counterexample (`arxiv.tex:173-177`)**: as market depth $\delta \to \infty$, the
optimal expected utility converges to
$-\exp\bigl(-\tfrac{1}{2}T(\mu - S_0)^2 - \tfrac{1}{4}T^2\bigr)$, not
$-\exp\bigl(-\tfrac{1}{2}T(\mu - S_0)^2 - \tfrac{1}{2}T^2\bigr)$ (holds for every `T > 0` and
every `μ, S₀ : ℝ` on any filtered Brownian market model). -/
theorem counterexample_line_175 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    ¬ Tendsto (fun δ ↦ expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0
          (ouStockPrice μ S₀ W) (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω)) atTop
        (𝓝 (-Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 -
          (1 / 2 : ℝ) * (T : ℝ) ^ 2))) := by
  intro hbad
  have hgood := tendsto_expectedExpUtility_optimal_zero_atTop_depth hW hWc μ S₀ T
  have heq := tendsto_nhds_unique hgood hbad
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hexp := Real.exp_injective (neg_inj.mp heq)
  nlinarith [sq_pos_of_pos hT_pos]

/-- **Erratum 4 counterexample (`arxiv.tex:248-252`, Remark 1.2, $T = \kappa\hat T$)** under
either $\tfrac{1}{2} \le \kappa$ (all $\sigma > 0, \hat T > 0, \hat\mu, \hat S_0$) or
$\hat\mu = \hat S_0$ (all $\kappa > 0, \sigma > 0, \hat T > 0$): as $\hat\delta \to \infty$, the
rescaled optimal value converges to
$-\exp\bigl(-\tfrac{1}{2}\tfrac{\kappa^2\hat T}{\sigma^2}(\hat\mu - \hat S_0)^2
- \tfrac{1}{4}\kappa^2 \hat T^2\bigr)$, rather than
$-\exp\bigl(-\tfrac{\kappa^2}{\sigma^2}(\kappa \hat T)(\hat\mu - \hat S_0)^2
- \tfrac{1}{2}\kappa^2 \hat T^2\bigr)$. -/
theorem counterexample_line_250_rescaled {κ : ℝ≥0} (hκ : 0 < κ) {σ : ℝ} (hσ : 0 < σ)
    (μ_hat S₀_hat : ℝ) {T_hat : ℝ≥0} (hT : 0 < T_hat)
    (hcase : (1 / 2 : ℝ) ≤ (κ : ℝ) ∨ μ_hat = S₀_hat) :
    ¬ Tendsto (fun δ_hat ↦ rescaledOptimalValue κ σ δ_hat μ_hat S₀_hat T_hat) atTop
        (𝓝 (-Real.exp (-((κ : ℝ) ^ 2 / σ ^ 2) * ((κ : ℝ) * (T_hat : ℝ)) *
          (μ_hat - S₀_hat) ^ 2 - (1 / 2 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2))) := by
  intro hbad
  have hgood := tendsto_rescaledExpectedExpUtility_atTop_depth hκ hσ μ_hat S₀_hat T_hat
  have hexp := Real.exp_injective (neg_inj.mp (tendsto_nhds_unique hgood hbad))
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := NNReal.coe_pos.mpr hκ
  have hT_pos : (0 : ℝ) < (T_hat : ℝ) := NNReal.coe_pos.mpr hT
  have hkT_pos : 0 < (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2 := mul_pos (sq_pos_of_pos hκ_pos)
    (sq_pos_of_pos hT_pos)
  rcases hcase with hk_ge | rfl
  · have h_nonneg : 0 ≤ ((κ : ℝ) - 1 / 2) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) *
        (μ_hat - S₀_hat) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hk_ge) (by positivity)) (sq_nonneg _)
    have hdiff : ((κ : ℝ) ^ 2 / σ ^ 2) * ((κ : ℝ) * (T_hat : ℝ)) * (μ_hat - S₀_hat) ^ 2 -
        (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 =
        ((κ : ℝ) - 1 / 2) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 := by
      ring
    linarith
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_sub] at hexp
    linarith

/-- **Erratum 4 counterexample (`arxiv.tex:248-252`, Remark 1.2, physical $T = \hat T$ reading)**:
under the reading $T = \hat T$, line 250 fails unconditionally for **every** $\kappa, \sigma,
\hat T > 0$ and **every** $\hat\mu, \hat S_0 \in \mathbb{R}$. -/
theorem counterexample_line_250_physical {κ : ℝ≥0} (hκ : 0 < κ) {σ : ℝ} (hσ : 0 < σ)
    (μ_hat S₀_hat : ℝ) {T_hat : ℝ≥0} (hT : 0 < T_hat) :
    ¬ Tendsto (fun δ_hat ↦ rescaledOptimalValue κ σ δ_hat μ_hat S₀_hat T_hat) atTop
        (𝓝 (-Real.exp (-((κ : ℝ) ^ 2 / σ ^ 2) * (T_hat : ℝ) * (μ_hat - S₀_hat) ^ 2 -
          (1 / 2 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2))) := by
  intro hbad
  have hgood := tendsto_rescaledExpectedExpUtility_atTop_depth hκ hσ μ_hat S₀_hat T_hat
  have hexp := Real.exp_injective (neg_inj.mp (tendsto_nhds_unique hgood hbad))
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := NNReal.coe_pos.mpr hκ
  have hT_pos : (0 : ℝ) < (T_hat : ℝ) := NNReal.coe_pos.mpr hT
  have hkT_pos : 0 < (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2 := mul_pos (sq_pos_of_pos hκ_pos)
    (sq_pos_of_pos hT_pos)
  have h_nonneg :
      0 ≤ (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 := by
    positivity
  have hdiff : ((κ : ℝ) ^ 2 / σ ^ 2) * (T_hat : ℝ) * (μ_hat - S₀_hat) ^ 2 -
      (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 =
      (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 := by ring
  linarith

/-- Concrete canonical-Wiener-space counterexample uniting Errata 2, 3, and 4 at parameters
`δ = 1, T = 1, μ = 2, S₀ = 1, κ = 1, σ = 1`. -/
theorem counterexample_errata_2_3_4_concrete :
    dualSliceFunctional 1 0 (2 - 1) 0 1 (dualSliceMinimizer 1 0 (2 - 1) 0 1) ≠
      hedgingValueKernel 1 1 * (2 - 1) ^ 2 ∧
    ¬ Tendsto (fun δ ↦ expectedExpUtility stdWienerInfinitePi 1 (fun ω ↦ portfolioWealth δ 0
          (ouStockPrice 2 1 gluedWienerProcess)
          (optimalFeedbackStrategy δ 0 2 1 gluedWienerProcess 1) 1 ω)) atTop
        (𝓝 (-Real.exp (-(1 / 2 : ℝ) * 1 * (2 - 1) ^ 2 - (1 / 2 : ℝ) * 1 ^ 2))) ∧
    ¬ Tendsto (fun δ_hat ↦ rescaledOptimalValue 1 1 δ_hat 2 1 1) atTop
        (𝓝 (-Real.exp (-((1 : ℝ) ^ 2 / 1 ^ 2) * 1 * (2 - 1) ^ 2 -
          (1 / 2 : ℝ) * 1 ^ 2 * 1 ^ 2))) := by
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  refine ⟨?_, ?_, ?_⟩
  · simpa using
      counterexample_line_489 one_pos (one_pos : (0 : ℝ≥0) < 1) (by norm_num : (2 : ℝ) ≠ 1)
  · simpa using counterexample_line_175 hW continuous_gluedWienerProcess 2 1
      (one_pos : (0 : ℝ≥0) < 1)
  · simpa using counterexample_line_250_physical (one_pos : (0 : ℝ≥0) < 1) one_pos 2 1
      (one_pos : (0 : ℝ≥0) < 1)

end ErrataCounterexamples

end Papers.arxiv_2509_25472

end
