module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Firouzi, "Stochastic Dynamics of
   Ripple XRP for Cross-Border Settlement Optimization", arXiv:2507.11553 (v1),
   https://arxiv.org/abs/2507.11553v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11553.Defs
public import PaperLib.Probability.StochasticCalculus.ControlledSDE
public import TauCeti.Probability.BrownianMotion.Filtered
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.BrownianMotion.Integral.Integrable
import TauCeti.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Measure.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Corridor Settlement Reliability Bounds and Synthetic FX Hedging

Formalization of Sections 3.4–3.6 (including Theorem 3.1) of Kiarash Firouzi,
*"Stochastic Dynamics of Ripple XRP for Cross-Border Settlement Optimization"*
(`arXiv:2507.11553v1`, `https://arxiv.org/abs/2507.11553v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2507_11553.isStrongBrownianSDESolution_latencyProcess`,
  `Papers.arxiv_2507_11553.isStrongBrownianSDESolution_liquidityProcess`,
  `Papers.arxiv_2507_11553.ae_eq_latencyProcess_of_sde`, and
  `Papers.arxiv_2507_11553.isStrongBrownianSDESolution_regimeLatencyProcess`: Itô SDE
  characterizations `dL_t = α dt + β^{(R)} dW_t^{(L)}` and `dQ_t = γ dt + δ dW_t^{(Q)}`.
* `Papers.arxiv_2507_11553.settlementSuccessProb_le_latency`,
  `Papers.arxiv_2507_11553.frechet_settlementSuccessProb_le`, and
  `Papers.arxiv_2507_11553.settlementSuccessProb_eq_latency_of_ae_liquidity`: upper, Fréchet,
  and almost-sure liquidity reductions for `S_t = P(L_t < L_max ∧ Q_t > Q_min)`.
* `Papers.arxiv_2507_11553.settlement_reliability_bound`,
  `Papers.arxiv_2507_11553.settlement_reliability_bound_of_sde`,
  `Papers.arxiv_2507_11553.regime_settlement_reliability_mixture`,
  `Papers.arxiv_2507_11553.regime_settlement_reliability_ge_min`,
  `Papers.arxiv_2507_11553.regime_settlement_reliability_eq_of_sde`, and
  `Papers.arxiv_2507_11553.regime_settlement_reliability_ge_min_of_sde`: Gaussian latency
  settlement reliability bounds for closed-form, SDE-solution, and regime-modulated processes.
* `Papers.arxiv_2507_11553.tendsto_settlementReliabilityBound_zero_vol`,
  `Papers.arxiv_2507_11553.strictAntiOn_settlementReliabilityBound_vol`,
  `Papers.arxiv_2507_11553.settlementReliabilityBound_eq_half_of_mean_eq`,
  `Papers.arxiv_2507_11553.not_tendsto_settlementReliabilityBound_one_at_threshold`,
  `Papers.arxiv_2507_11553.tendsto_settlementReliabilityBound_zero_vol_of_threshold_lt`,
  `Papers.arxiv_2507_11553.strictMonoOn_settlementReliabilityBound_vol_of_threshold_lt`, and
  `Papers.arxiv_2507_11553.counterexample_settlementReliabilityBound_above_threshold`:
  volatility asymptotics and monotonicity dichotomy across `L₀ + α t < L_max`, `= L_max`, and
  `> L_max`.
* `Papers.arxiv_2507_11553.variance_hedgedPortfolio`,
  `Papers.arxiv_2507_11553.variance_hedgedPortfolio_const_stablecoin`,
  `Papers.arxiv_2507_11553.variance_hedgedPortfolio_min_on_simplex`,
  `Papers.arxiv_2507_11553.exists_nondegenerate_settlement_hedging_witness`, and
  `Papers.arxiv_2507_11553.exists_nondegenerate_regime_settlement_witness`: synthetic XRP–USDC
  hedging portfolio variance reduction, simplex optimality, and non-vacuity witnesses on Wiener
  space and regime product space.

## Source correspondence

* `sn-article.tex`:
  * Section 3.4: latency and liquidity SDEs `dL_t = α dt + β^{(R_t)} dW_t^{(L)}`,
    `dQ_t = γ dt + δ dW_t^{(Q)}`, and settlement success probability
    `S_t = P(L_t < L_max ∧ Q_t > Q_min)`.
  * Section 3.5 (`\begin{theorem}\label{th1}`): Gaussian latency settlement reliability lower
    bound (closed-form, SDE, and regime mixture) and volatility asymptotics/monotonicity.
  * Section 3.6: synthetic XRP–USDC hedging portfolio `Π_t = w_X P_t + w_U U_t` and variance
    minimization.

## Formalization Notes

* `sn-article.tex:321,362` (`arXiv:2507.11553v1`): The paper's
  unqualified statements that `S_t → 1` as `β → 0` and that corridor reliability deteriorates as
  `β` increases omit the required expected-latency hypothesis `L₀ + α t < L_max`. When
  `L₀ + α t = L_max`, `settlementReliabilityBound` is identically `1 / 2` (disproved for both
  limits and strict anti-monotonicity by
  `not_tendsto_settlementReliabilityBound_one_at_threshold`); when `L_max < L₀ + α t`, the bound
  instead converges to `0` as `β → 0⁺` and is strictly increasing in `β > 0`
  (`tendsto_settlementReliabilityBound_zero_vol_of_threshold_lt`,
  `strictMonoOn_settlementReliabilityBound_vol_of_threshold_lt`,
  `counterexample_settlementReliabilityBound_above_threshold`). The sharp repair adds
  `hmean : L₀ + α * (t : ℝ) < L_max` (`tendsto_settlementReliabilityBound_zero_vol`,
  `strictAntiOn_settlementReliabilityBound_vol`).
* `sn-article.tex:294,322-360` (`arXiv:2507.11553v1`): Theorem 3.1
  states a scalar bound in terms of `β^{(R_t)}` while freezing `R_t` in the proof
  (`sn-article.tex:339`) as a constant parameter; for a genuinely time-varying Markov regime
  `R_t`, `L_t` need not have constant `β` nor Gaussian marginal `N(L₀ + α t, β² t)`. This
  formalization handles both fixed-regime `β` (`settlement_reliability_bound`,
  `settlement_reliability_bound_of_sde`) and static `ℱ 0`-measurable/independent `R : Ω → Regime`
  via the exact mixture and worst-case minimum bounds (`regime_settlement_reliability_mixture`,
  `regime_settlement_reliability_ge_min`, `regime_settlement_reliability_eq_of_sde`,
  `regime_settlement_reliability_ge_min_of_sde`).
* `sn-article.tex:295,318` (`arXiv:2507.11553v1`): Section 3.4
  models `dQ_t = γ dt + δ dW_t^{(Q)}` while simultaneously assuming `Q_t > Q_min` almost surely;
  for nondegenerate Brownian liquidity (`δ ≠ 0`, `t > 0`), a Gaussian variable is unbounded below
  and cannot satisfy `Q_t > Q_min` almost surely. We formalize both the conditional liquidity
  reduction (`settlementSuccessProb_eq_latency_of_ae_liquidity`) and the unconditional
  Fréchet–Bonferroni lower bound (`frechet_settlementSuccessProb_le`) valid without assuming
  almost-sure liquidity sufficiency.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real TauCeti TauCeti.Probability
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2507_11553

/-! ### Latency, Liquidity, and Settlement Reliability -/

/-- **Itô SDE characterization of corridor latency:** For a filtered Brownian motion `W` with
almost-surely continuous sample paths, `latencyProcess L₀ α β W` is a strong `L²` solution of
`dL_t = α dt + β dW_t`. -/
theorem isStrongBrownianSDESolution_latencyProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (L₀ α β : ℝ) :
    ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ _ _ ↦ β) (latencyProcess L₀ α β W) := by
  rw [ProbabilityTheory.isStrongBrownianSDESolution_iff,
    ProbabilityTheory.isBrownianItoProcess_iff]
  have hα : BrownianIntegrable ℱ P (fun _ _ ↦ α) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const α⟩
  have hβ : BrownianIntegrable ℱ P (fun _ _ ↦ β) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const β⟩
  have h1 : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨stronglyMeasurable_const, memLp_const L₀, hα, hβ, fun t ↦ ?_, ?_, fun t ↦ ?_⟩
  · rw [show latencyProcess L₀ α β W t = fun ω ↦ L₀ + α * (t : ℝ) + β * W t ω from
      funext (latencyProcess_def L₀ α β W t)]
    exact (stronglyMeasurable_const.add stronglyMeasurable_const).add
      (stronglyMeasurable_const.mul (hW.adapted t).stronglyMeasurable)
  · filter_upwards [hc] with ω hω
    simp only [latencyProcess_def]
    exact (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
      (continuous_const.mul hω)
  · have hint : (∫ _ : ℝ≥0, α ∂(timeMeasure t)) = α * (t : ℝ) := by
      rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal,
        mul_comm]
    have hcmul := (hW.itoIntegral_const_mul_indist hc h1 β).ae_eq_eval t
    have hone := (hW.itoIntegral_one_indist hc).ae_eq_eval t
    filter_upwards [hcmul, hone] with ω hcmulω honeω
    have hito : hW.itoIntegral (fun _ _ ↦ β) t ω = β * W t ω := by
      calc
        hW.itoIntegral (fun _ _ ↦ β) t ω
            = hW.itoIntegral (fun s ω' ↦ β * (1 : ℝ≥0 → Ω → ℝ) s ω') t ω :=
          congrArg (fun f ↦ hW.itoIntegral f t ω) (by ext s ω'; simp)
        _ = β * hW.itoIntegral 1 t ω := hcmulω
        _ = β * W t ω := by rw [honeω]
    rw [latencyProcess_def, hint, hito]

/-- **Itô SDE characterization of corridor liquidity:** For a filtered Brownian motion `W` with
almost-surely continuous sample paths, `liquidityProcess Q₀ γ δ W` is a strong `L²` solution of
`dQ_t = γ dt + δ dW_t`. -/
theorem isStrongBrownianSDESolution_liquidityProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (Q₀ γ δ : ℝ) :
    ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ Q₀) (fun _ _ _ ↦ γ)
      (fun _ _ _ ↦ δ) (liquidityProcess Q₀ γ δ W) := by
  have heq : liquidityProcess Q₀ γ δ W = latencyProcess Q₀ γ δ W := by
    ext t ω
    rw [liquidityProcess_def, latencyProcess_def]
  rw [heq]
  exact isStrongBrownianSDESolution_latencyProcess hW hc Q₀ γ δ

/-- **Pathwise uniqueness for the latency SDE:** Any strong `L²` solution `L` of
`dL_t = α dt + β dW_t` with `L₀` agrees `P`-almost surely with `latencyProcess L₀ α β W` at
every time `t : ℝ≥0`. -/
theorem ae_eq_latencyProcess_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (L : ℝ≥0 → Ω → ℝ) (L₀ α β : ℝ)
    (hL : ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ _ _ ↦ β) L) (t : ℝ≥0) :
    L t =ᵐ[P] latencyProcess L₀ α β W t :=
  (hL.isBrownianItoProcess.ae_eq_decomp t).trans
    ((isStrongBrownianSDESolution_latencyProcess hW hc L₀ α β).isBrownianItoProcess.ae_eq_decomp
      t).symm

/-- **Regime-modulated latency SDE characterization:** When `R : Ω → Regime` is `ℱ 0`-measurable
and `W` is a filtered Brownian motion with a.s. continuous paths,
`fun s ω ↦ latencyProcess L₀ α (β (R ω)) W s ω` is a strong `L²` solution of
`dL_t = α dt + β (R) dW_t`. -/
theorem isStrongBrownianSDESolution_regimeLatencyProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (R : Ω → Regime) (hR : Measurable[ℱ 0] R)
    (L₀ α : ℝ) (β : Regime → ℝ) :
    ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ ω _ ↦ β (R ω)) (fun s ω ↦ latencyProcess L₀ α (β (R ω)) W s ω) := by
  have hξ_sm0 : StronglyMeasurable[ℱ 0] (fun ω ↦ β (R ω)) :=
    (measurable_from_top.comp hR).stronglyMeasurable
  have hξ_lp : MemLp (fun ω ↦ β (R ω)) 2 P :=
    MemLp.of_bound (hξ_sm0.mono (ℱ.le 0)).aestronglyMeasurable
      (max |β .stable| |β .volatile|) (Filter.Eventually.of_forall fun ω ↦ by
        cases h : R ω <;> simp [Real.norm_eq_abs])
  have hα : BrownianIntegrable ℱ P (fun _ _ ↦ α) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const α⟩
  have hβ : BrownianIntegrable ℱ P (fun _ ω ↦ β (R ω)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨hξ_sm0, hξ_lp⟩
  have hW0 : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    have hlaw := hW.toIsPreBrownianReal.hasLaw_eval 0
    rw [ae_iff, show {ω | W 0 ω ≠ 0} = W 0 ⁻¹' ({0}ᶜ) from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl,
      hlaw.map_eq, gaussianReal_zero_var, Measure.dirac_apply]
    simp
  rw [ProbabilityTheory.isStrongBrownianSDESolution_iff,
    ProbabilityTheory.isBrownianItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const L₀, hα, hβ, fun t ↦ ?_, ?_, fun t ↦ ?_⟩
  · change StronglyMeasurable[ℱ t] (fun ω ↦ L₀ + α * (t : ℝ) + β (R ω) * W t ω)
    exact (stronglyMeasurable_const.add stronglyMeasurable_const).add
      ((hξ_sm0.mono (ℱ.mono bot_le)).mul (hW.adapted t).stronglyMeasurable)
  · filter_upwards [hc] with ω hω
    simp only [latencyProcess_def]
    exact (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
      (continuous_const.mul hω)
  · have hint : (∫ _ : ℝ≥0, α ∂(timeMeasure t)) = α * (t : ℝ) := by
      rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal,
        mul_comm]
    filter_upwards [(hW.itoIntegral_const_indist hc hξ_sm0 hξ_lp).ae_eq_eval t, hW0]
      with ω hitoω hW0ω
    have hW0' : W 0 ω = 0 := hW0ω
    rw [latencyProcess_def, hint, hitoω, hW0', sub_zero]

/-- Joint settlement success probability is always bounded above by the marginal latency success
probability `P(L_t < L_max)`. -/
theorem settlementSuccessProb_le_latency {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsFiniteMeasure P] (L Q : ℝ≥0 → Ω → ℝ) (L_max Q_min : ℝ) (t : ℝ≥0) :
    settlementSuccessProb P L Q L_max Q_min t ≤ P.real {ω | L t ω < L_max} := by
  rw [settlementSuccessProb_def]
  exact measureReal_mono fun _ h ↦ h.1

/-- General Fréchet–Bonferroni lower bound on joint settlement success probability without
assuming almost-sure liquidity sufficiency:
`P(L_t < L_max) + P(Q_t > Q_min) - 1 ≤ S_t`. -/
theorem frechet_settlementSuccessProb_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (L Q : ℝ≥0 → Ω → ℝ) (L_max Q_min : ℝ) (t : ℝ≥0)
    (hQ : MeasurableSet {ω | Q_min < Q t ω}) :
    P.real {ω | L t ω < L_max} + P.real {ω | Q_min < Q t ω} - 1 ≤
      settlementSuccessProb P L Q L_max Q_min t := by
  have hunion_le : P.real ({ω | L t ω < L_max} ∪ {ω | Q_min < Q t ω}) ≤ 1 := by
    calc
      P.real ({ω | L t ω < L_max} ∪ {ω | Q_min < Q t ω}) ≤ P.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  have hadd := measureReal_union_add_inter (μ := P) (s := {ω | L t ω < L_max}) hQ
  have hinter : ({ω | L t ω < L_max} ∩ {ω | Q_min < Q t ω}) =
      {ω | L t ω < L_max ∧ Q_min < Q t ω} := rfl
  rw [hinter] at hadd
  rw [settlementSuccessProb_def]
  linarith

/-- **Liquidity sufficiency reduction:** Assuming almost-sure corridor liquidity sufficiency
`Q_t > Q_min` a.s., the joint settlement probability reduces exactly to the latency threshold
probability `P.real {ω | L t ω < L_max}`. -/
theorem settlementSuccessProb_eq_latency_of_ae_liquidity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {L Q : ℝ≥0 → Ω → ℝ} {L_max Q_min : ℝ} {t : ℝ≥0}
    (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementSuccessProb P L Q L_max Q_min t = P.real {ω | L t ω < L_max} := by
  rw [settlementSuccessProb_def]
  refine measureReal_congr ?_
  filter_upwards [hQ] with ω hω
  simp [hω]

/-! ### Gaussian Settlement Reliability Bounds -/

/-- **Gaussian law of latency:** If `W_L` is a pre-Brownian motion under `P`, then
`latencyProcess L₀ α β W_L t` has Gaussian distribution `N(L₀ + α t, β² t)`. -/
theorem hasLaw_latencyProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W_L P) (L₀ α β : ℝ) (t : ℝ≥0) :
    HasLaw (latencyProcess L₀ α β W_L t)
      (gaussianReal (L₀ + α * (t : ℝ)) (⟨β ^ 2, sq_nonneg β⟩ * t)) P := by
  have hcomp : latencyProcess L₀ α β W_L t =
      ((fun x : ℝ ↦ x + (L₀ + α * (t : ℝ))) ∘ (fun x : ℝ ↦ β * x)) ∘ W_L t := by
    ext ω
    simp [latencyProcess_def]
    ring
  have hG : HasLaw ((fun x : ℝ ↦ x + (L₀ + α * (t : ℝ))) ∘ (fun x : ℝ ↦ β * x))
      (gaussianReal (L₀ + α * (t : ℝ)) (⟨β ^ 2, sq_nonneg β⟩ * t)) (gaussianReal 0 t) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add]
    rfl
  rw [hcomp]
  exact hG.comp (hW.hasLaw_eval t)

/-- **Exact Gaussian latency success probability:** For `β > 0` and `t > 0`,
`P.real {ω | latencyProcess L₀ α β W_L t ω < L_max} = settlementReliabilityBound L₀ α β L_max t`. -/
theorem latency_success_prob_eq_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W_L P) (L₀ α β L_max : ℝ) (t : ℝ≥0)
    (hβ : 0 < β) (ht : 0 < t) :
    P.real {ω | latencyProcess L₀ α β W_L t ω < L_max} =
      settlementReliabilityBound L₀ α β L_max t := by
  let v : ℝ≥0 := ⟨β ^ 2, sq_nonneg β⟩ * t
  have hv : v ≠ 0 := mul_ne_zero (NNReal.coe_ne_zero.mp (pow_ne_zero 2 hβ.ne')) ht.ne'
  have hlaw := hasLaw_latencyProcess hW L₀ α β t
  have hpre : {ω | latencyProcess L₀ α β W_L t ω < L_max} =
      (latencyProcess L₀ α β W_L t) ⁻¹' Set.Iio L_max := rfl
  have hmap : P.real {ω | latencyProcess L₀ α β W_L t ω < L_max} =
      (gaussianReal (L₀ + α * (t : ℝ)) v).real (Set.Iio L_max) := by
    rw [hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
      hlaw.map_eq, ← measureReal_def]
  have h_atomless : gaussianReal (L₀ + α * (t : ℝ)) v {L_max} = 0 := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv]
    simp
  have h_Iio_Iic : (gaussianReal (L₀ + α * (t : ℝ)) v).real (Set.Iio L_max) =
      (gaussianReal (L₀ + α * (t : ℝ)) v).real (Set.Iic L_max) := by
    rw [← Set.Iio_union_right,
      measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl L_max))
        (measurableSet_singleton L_max)]
    simp [measureReal_def, h_atomless]
  have hv_sqrt : √(v : ℝ) = β * √(t : ℝ) := by
    have hv_coe : (v : ℝ) = β ^ 2 * (t : ℝ) := rfl
    rw [hv_coe, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  rw [hmap, h_Iio_Iic, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (L₀ + α * (t : ℝ)) hv L_max,
    hv_sqrt, settlementReliabilityBound_def]
  ring_nf

/-- **Settlement reliability lower bound:** Under Brownian-driven latency
`latencyProcess L₀ α β W_L` with `β > 0`, `t > 0`, and almost-sure liquidity sufficiency
`Q_min < Q t ω` a.s., the settlement success probability satisfies
`settlementReliabilityBound L₀ α β L_max t ≤ settlementSuccessProb ...`. -/
theorem settlement_reliability_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W_L P)
    (Q : ℝ≥0 → Ω → ℝ) (L₀ α β L_max Q_min : ℝ) (t : ℝ≥0)
    (hβ : 0 < β) (ht : 0 < t) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementReliabilityBound L₀ α β L_max t ≤
      settlementSuccessProb P (latencyProcess L₀ α β W_L) Q L_max Q_min t := by
  rw [settlementSuccessProb_eq_latency_of_ae_liquidity hQ,
    latency_success_prob_eq_bound hW L₀ α β L_max t hβ ht]

/-- Exact Gaussian equality for settlement reliability under almost-sure liquidity sufficiency
`Q_min < Q t ω` a.s. when `β > 0` and `t > 0`. -/
theorem settlement_reliability_eq_of_ae_liquidity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W_L : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W_L P)
    (Q : ℝ≥0 → Ω → ℝ) (L₀ α β L_max Q_min : ℝ) (t : ℝ≥0)
    (hβ : 0 < β) (ht : 0 < t) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementSuccessProb P (latencyProcess L₀ α β W_L) Q L_max Q_min t =
      settlementReliabilityBound L₀ α β L_max t := by
  rw [settlementSuccessProb_eq_latency_of_ae_liquidity hQ,
    latency_success_prob_eq_bound hW L₀ α β L_max t hβ ht]

/-- **SDE equality form of the settlement reliability bound:** For any strong `L²` solution `L` of
`dL_t = α dt + β dW_t` with `β > 0`, `t > 0`, and almost-sure liquidity sufficiency
`Q_min < Q t ω` a.s., `settlementSuccessProb P L Q L_max Q_min t` equals
`settlementReliabilityBound L₀ α β L_max t`. -/
theorem settlement_reliability_eq_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W_L P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W_L t ω))
    (L Q : ℝ≥0 → Ω → ℝ) (L₀ α β L_max Q_min : ℝ) (t : ℝ≥0)
    (hL : ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ _ _ ↦ β) L)
    (hβ : 0 < β) (ht : 0 < t) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementSuccessProb P L Q L_max Q_min t =
      settlementReliabilityBound L₀ α β L_max t := by
  have hae := ae_eq_latencyProcess_of_sde hW hc L L₀ α β hL t
  have hprob : settlementSuccessProb P L Q L_max Q_min t =
      settlementSuccessProb P (latencyProcess L₀ α β W_L) Q L_max Q_min t := by
    rw [settlementSuccessProb_def, settlementSuccessProb_def]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    simp [hω]
  rw [hprob,
    settlement_reliability_eq_of_ae_liquidity hW.toIsPreBrownianReal Q L₀ α β L_max Q_min t hβ ht
      hQ]

/-- **SDE lower bound form of the settlement reliability bound:** For any strong `L²` solution `L`
of `dL_t = α dt + β dW_t` with `β > 0`, `t > 0`, and almost-sure liquidity sufficiency
`Q_min < Q t ω` a.s., `settlementReliabilityBound L₀ α β L_max t ≤ settlementSuccessProb ...`. -/
theorem settlement_reliability_bound_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W_L P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W_L t ω))
    (L Q : ℝ≥0 → Ω → ℝ) (L₀ α β L_max Q_min : ℝ) (t : ℝ≥0)
    (hL : ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ _ _ ↦ β) L)
    (hβ : 0 < β) (ht : 0 < t) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementReliabilityBound L₀ α β L_max t ≤
      settlementSuccessProb P L Q L_max Q_min t :=
  (settlement_reliability_eq_of_sde hW hc L Q L₀ α β L_max Q_min t hL hβ ht hQ).ge

/-- **Regime-mixture settlement reliability identity:** When the operational regime `R : Ω → Regime`
is independent of `W_L t` with positive regime volatilities `β : Regime → ℝ`, the unconditional
settlement success probability under `fun s ω ↦ latencyProcess L₀ α (β (R ω)) W_L s ω` and
a.s. liquidity sufficiency equals `∑ r : Regime, P.real {ω | R ω = r} *
settlementReliabilityBound L₀ α (β r) L_max t`. -/
theorem regime_settlement_reliability_mixture {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W_L : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W_L P) (R : Ω → Regime) (hR : AEMeasurable R P)
    (Q : ℝ≥0 → Ω → ℝ) (L₀ α : ℝ) (β : Regime → ℝ) (hβ : ∀ r, 0 < β r)
    (L_max Q_min : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hR_indep : IndepFun R (W_L t) P) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementSuccessProb P (fun s ω ↦ latencyProcess L₀ α (β (R ω)) W_L s ω)
      Q L_max Q_min t =
      ∑ r : Regime, P.real {ω | R ω = r} * settlementReliabilityBound L₀ α (β r) L_max t := by
  rw [settlementSuccessProb_eq_latency_of_ae_liquidity hQ]
  let E : Regime → Set Ω := fun r ↦ {ω | R ω = r}
  let F : Regime → Set Ω := fun r ↦ {ω | latencyProcess L₀ α (β r) W_L t ω < L_max}
  have hunion : {ω | latencyProcess L₀ α (β (R ω)) W_L t ω < L_max} =
      ⋃ r ∈ (Finset.univ : Finset Regime), (E r ∩ F r) := by
    ext ω
    simp [E, F]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Regime)) (fun r ↦ E r ∩ F r) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hW_meas : AEMeasurable (W_L t) P := (hW.hasLaw_eval t).aemeasurable
  have hF_eq (r : Regime) :
      F r = (W_L t) ⁻¹' Set.Iio ((L_max - L₀ - α * (t : ℝ)) / β r) := by
    ext ω
    simp only [F, latencyProcess_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
    rw [lt_div_iff₀' (hβ r)]
    constructor <;> intro h <;> linarith
  have hE_nm (r : Regime) : NullMeasurableSet (E r) P :=
    hR.nullMeasurable (measurableSet_singleton r)
  have hF_nm (r : Regime) : NullMeasurableSet (F r) P := by
    rw [hF_eq r]
    exact hW_meas.nullMeasurable measurableSet_Iio
  rw [hunion, measureReal_biUnion_finset₀ hdisj.aedisjoint (fun r _ ↦ (hE_nm r).inter (hF_nm r))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hind := hR_indep.measure_inter_preimage_eq_mul {r}
    (Set.Iio ((L_max - L₀ - α * (t : ℝ)) / β r))
    (measurableSet_singleton r) measurableSet_Iio
  rw [← hF_eq r] at hind
  change P (E r ∩ F r) = P (E r) * P (F r) at hind
  have hprod : P.real (E r ∩ F r) = P.real (E r) * P.real (F r) := by
    rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [hprod, latency_success_prob_eq_bound hW L₀ α (β r) L_max t (hβ r) ht]

/-- **Worst-case regime lower bound on settlement reliability:** Under the hypotheses of
`regime_settlement_reliability_mixture`, unconditional settlement reliability is bounded below by
the minimum of the `.stable` and `.volatile` regime bounds. -/
theorem regime_settlement_reliability_ge_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W_L : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W_L P) (R : Ω → Regime) (hR : AEMeasurable R P)
    (Q : ℝ≥0 → Ω → ℝ) (L₀ α : ℝ) (β : Regime → ℝ) (hβ : ∀ r, 0 < β r)
    (L_max Q_min : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hR_indep : IndepFun R (W_L t) P) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    min (settlementReliabilityBound L₀ α (β .stable) L_max t)
        (settlementReliabilityBound L₀ α (β .volatile) L_max t) ≤
      settlementSuccessProb P (fun s ω ↦ latencyProcess L₀ α (β (R ω)) W_L s ω)
        Q L_max Q_min t := by
  rw [regime_settlement_reliability_mixture hW R hR Q L₀ α β hβ L_max Q_min t ht hR_indep hQ,
    sum_regime]
  set p₁ : ℝ := P.real {ω | R ω = .stable}
  set p₂ : ℝ := P.real {ω | R ω = .volatile}
  set m : ℝ := min (settlementReliabilityBound L₀ α (β .stable) L_max t)
    (settlementReliabilityBound L₀ α (β .volatile) L_max t)
  have hp₁ : 0 ≤ p₁ := measureReal_nonneg
  have hp₂ : 0 ≤ p₂ := measureReal_nonneg
  have hsum : p₁ + p₂ = 1 := by
    have huniv : (Set.univ : Set Ω) =
        ⋃ r ∈ (Finset.univ : Finset Regime), {ω | R ω = r} := by
      ext ω
      simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Regime))
        (fun r ↦ {ω | R ω = r}) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have huni : P.real (Set.univ : Set Ω) = ∑ r : Regime, P.real {ω | R ω = r} := by
      rw [huniv]
      exact measureReal_biUnion_finset₀ hdisj.aedisjoint
        fun r _ ↦ hR.nullMeasurable (measurableSet_singleton r)
    rw [probReal_univ, sum_regime] at huni
    exact huni.symm
  calc
    m = (p₁ + p₂) * m := by rw [hsum, one_mul]
    _ = p₁ * m + p₂ * m := add_mul p₁ p₂ m
    _ ≤ p₁ * settlementReliabilityBound L₀ α (β .stable) L_max t +
        p₂ * settlementReliabilityBound L₀ α (β .volatile) L_max t :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp₁)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hp₂)

private theorem settlementSuccessProb_eq_regimeLatency_of_sde {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W_L P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W_L t ω)) (R : Ω → Regime) (hR : Measurable[ℱ 0] R)
    (L Q : ℝ≥0 → Ω → ℝ) (L₀ α : ℝ) (β : Regime → ℝ) (L_max Q_min : ℝ) (t : ℝ≥0)
    (hL : ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ ω _ ↦ β (R ω)) L) :
    settlementSuccessProb P L Q L_max Q_min t =
      settlementSuccessProb P (fun s ω ↦ latencyProcess L₀ α (β (R ω)) W_L s ω)
        Q L_max Q_min t := by
  have hae : L t =ᵐ[P] fun ω ↦ latencyProcess L₀ α (β (R ω)) W_L t ω :=
    (hL.isBrownianItoProcess.ae_eq_decomp t).trans
      ((isStrongBrownianSDESolution_regimeLatencyProcess hW hc R hR L₀ α β)
        |>.isBrownianItoProcess.ae_eq_decomp t).symm
  rw [settlementSuccessProb_def, settlementSuccessProb_def]
  refine measureReal_congr ?_
  filter_upwards [hae] with ω hω
  simp [hω]

/-- **SDE regime-mixture settlement reliability identity:** For any strong `L²` solution `L` of
`dL_t = α dt + β (R) dW_t` where `R : Ω → Regime` is `ℱ 0`-measurable, unconditional settlement
reliability equals `∑ r : Regime, P.real {ω | R ω = r} *
settlementReliabilityBound L₀ α (β r) L_max t`. -/
theorem regime_settlement_reliability_eq_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W_L P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W_L t ω)) (R : Ω → Regime) (hR : Measurable[ℱ 0] R)
    (L Q : ℝ≥0 → Ω → ℝ) (L₀ α : ℝ) (β : Regime → ℝ) (hβ : ∀ r, 0 < β r)
    (L_max Q_min : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hL : ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ ω _ ↦ β (R ω)) L) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    settlementSuccessProb P L Q L_max Q_min t =
      ∑ r : Regime, P.real {ω | R ω = r} * settlementReliabilityBound L₀ α (β r) L_max t := by
  rw [settlementSuccessProb_eq_regimeLatency_of_sde hW hc R hR L Q L₀ α β L_max Q_min t hL]
  exact regime_settlement_reliability_mixture hW.toIsPreBrownianReal R
    (hR.mono (ℱ.le 0) le_rfl).aemeasurable Q L₀ α β hβ L_max Q_min t ht
    (hW.indepFun_eval_of_measurable_zero hR t).symm hQ

/-- **SDE worst-case regime lower bound on settlement reliability:** Under the hypotheses of
`regime_settlement_reliability_eq_of_sde`, unconditional settlement reliability is bounded below by
the minimum of the `.stable` and `.volatile` regime bounds. -/
theorem regime_settlement_reliability_ge_min_of_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W_L : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W_L P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W_L t ω)) (R : Ω → Regime) (hR : Measurable[ℱ 0] R)
    (L Q : ℝ≥0 → Ω → ℝ) (L₀ α : ℝ) (β : Regime → ℝ) (hβ : ∀ r, 0 < β r)
    (L_max Q_min : ℝ) (t : ℝ≥0) (ht : 0 < t)
    (hL : ProbabilityTheory.IsStrongBrownianSDESolution hW (fun _ ↦ L₀) (fun _ _ _ ↦ α)
      (fun _ ω _ ↦ β (R ω)) L) (hQ : ∀ᵐ ω ∂P, Q_min < Q t ω) :
    min (settlementReliabilityBound L₀ α (β .stable) L_max t)
        (settlementReliabilityBound L₀ α (β .volatile) L_max t) ≤
      settlementSuccessProb P L Q L_max Q_min t := by
  rw [settlementSuccessProb_eq_regimeLatency_of_sde hW hc R hR L Q L₀ α β L_max Q_min t hL]
  exact regime_settlement_reliability_ge_min hW.toIsPreBrownianReal R
    (hR.mono (ℱ.le 0) le_rfl).aemeasurable Q L₀ α β hβ L_max Q_min t ht
    (hW.indepFun_eval_of_measurable_zero hR t).symm hQ

/-- The settlement reliability bound always lies strictly inside `(0, 1)`. -/
theorem settlementReliabilityBound_pos (L₀ α β L_max : ℝ) (t : ℝ≥0) :
    0 < settlementReliabilityBound L₀ α β L_max t := by
  rw [settlementReliabilityBound_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _

/-- The settlement reliability bound is always strictly less than `1`. -/
theorem settlementReliabilityBound_lt_one (L₀ α β L_max : ℝ) (t : ℝ≥0) :
    settlementReliabilityBound L₀ α β L_max t < 1 := by
  rw [settlementReliabilityBound_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- **Zero-volatility deterministic limit below threshold:** When expected latency remains strictly
below the threshold (`L₀ + α * t < L_max`, `t > 0`), `settlementReliabilityBound L₀ α β L_max t`
converges to `1` as `β → 0⁺`. -/
theorem tendsto_settlementReliabilityBound_zero_vol {L₀ α L_max : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hmean : L₀ + α * (t : ℝ) < L_max) :
    Tendsto (fun β : ℝ ↦ settlementReliabilityBound L₀ α β L_max t) (𝓝[>] 0) (𝓝 1) := by
  have hs_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  have hc_pos : 0 < L_max - L₀ - α * (t : ℝ) := by linarith
  have hmul_tendsto : Tendsto (fun β : ℝ ↦ β * √(t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun β hβ ↦ mul_pos hβ hs_pos⟩
    have h0 : Tendsto (fun β : ℝ ↦ β * √(t : ℝ)) (𝓝[>] 0) (𝓝 (0 * √(t : ℝ))) :=
      (continuous_id.mul continuous_const).continuousWithinAt
    simpa using h0
  have hinv_tendsto : Tendsto (fun β : ℝ ↦ (β * √(t : ℝ))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hmul_tendsto
  have harg_tendsto :
      Tendsto (fun β : ℝ ↦ ((L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ))) / √2)
        (𝓝[>] 0) atTop := by
    have hconst_pos : 0 < (L_max - L₀ - α * (t : ℝ)) / √2 := by positivity
    have hmul := Tendsto.const_mul_atTop hconst_pos hinv_tendsto
    refine hmul.congr fun β ↦ ?_
    ring
  have herf := TauCeti.Real.tendsto_erf_atTop.comp harg_tendsto
  have hlim : Tendsto
      (fun β : ℝ ↦ (1 + TauCeti.Real.erf (((L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ))) / √2)) / 2)
      (𝓝[>] 0) (𝓝 ((1 + 1) / 2)) :=
    (tendsto_const_nhds.add herf).div_const 2
  norm_num at hlim
  exact hlim.congr fun β ↦ by
    rw [settlementReliabilityBound_def, TauCeti.Probability.cdf_gaussianReal_zero_one]

/-- **Degradation under higher latency volatility below threshold:** When `L₀ + α * t < L_max`
and `t > 0`, `settlementReliabilityBound L₀ α · L_max t` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_settlementReliabilityBound_vol {L₀ α L_max : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hmean : L₀ + α * (t : ℝ) < L_max) :
    StrictAntiOn (fun β : ℝ ↦ settlementReliabilityBound L₀ α β L_max t) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hs_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  have hc_pos : 0 < L_max - L₀ - α * (t : ℝ) := by linarith
  have hden : β₁ * √(t : ℝ) < β₂ * √(t : ℝ) := mul_lt_mul_of_pos_right hlt hs_pos
  have hz : (L_max - L₀ - α * (t : ℝ)) / (β₂ * √(t : ℝ)) <
      (L_max - L₀ - α * (t : ℝ)) / (β₁ * √(t : ℝ)) :=
    div_lt_div_of_pos_left hc_pos (mul_pos hβ₁ hs_pos) hden
  dsimp only
  rw [settlementReliabilityBound_def, settlementReliabilityBound_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz

/-- At exact expected-latency threshold equality `L₀ + α * t = L_max`,
`settlementReliabilityBound L₀ α β L_max t` equals `1 / 2` for every `β : ℝ`. -/
theorem settlementReliabilityBound_eq_half_of_mean_eq {L₀ α β L_max : ℝ} {t : ℝ≥0}
    (hmean : L₀ + α * (t : ℝ) = L_max) :
    settlementReliabilityBound L₀ α β L_max t = 1 / 2 := by
  have hnum : L_max - L₀ - α * (t : ℝ) = 0 := by linarith
  rw [settlementReliabilityBound_def, hnum, zero_div]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Counterexample at the threshold boundary `L₀ + α * t = L_max`: for `L₀ = 5`, `α = 0`,
`L_max = 5`, `t = 1`, `settlementReliabilityBound` neither converges to `1` as `β → 0⁺` nor is
strictly decreasing on `(0, ∞)`. -/
theorem not_tendsto_settlementReliabilityBound_one_at_threshold :
    ¬ Tendsto (fun β : ℝ ↦ settlementReliabilityBound 5 0 β 5 1) (𝓝[>] 0) (𝓝 1) ∧
      ¬ StrictAntiOn (fun β : ℝ ↦ settlementReliabilityBound 5 0 β 5 1) (Set.Ioi 0) := by
  have hconst : ∀ β : ℝ, settlementReliabilityBound 5 0 β 5 1 = 1 / 2 := fun β ↦
    settlementReliabilityBound_eq_half_of_mean_eq (by norm_num)
  refine ⟨fun hlim ↦ ?_, fun hanti ↦ ?_⟩
  · have hlim' : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 1) :=
      hlim.congr fun β ↦ hconst β
    have heq := tendsto_const_nhds_iff.mp hlim'
    norm_num at heq
  · have hlt := hanti (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num)
    dsimp only at hlt
    rw [hconst 1, hconst 2] at hlt
    norm_num at hlt

/-- **Zero-volatility failure limit above threshold:** When expected latency strictly exceeds the
threshold (`L_max < L₀ + α * t`, `t > 0`), `settlementReliabilityBound L₀ α β L_max t` converges
to `0` as `β → 0⁺`. -/
theorem tendsto_settlementReliabilityBound_zero_vol_of_threshold_lt {L₀ α L_max : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hmean : L_max < L₀ + α * (t : ℝ)) :
    Tendsto (fun β : ℝ ↦ settlementReliabilityBound L₀ α β L_max t) (𝓝[>] 0) (𝓝 0) := by
  have hs_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  have hmul_tendsto : Tendsto (fun β : ℝ ↦ β * √(t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun β hβ ↦ mul_pos hβ hs_pos⟩
    have h0 : Tendsto (fun β : ℝ ↦ β * √(t : ℝ)) (𝓝[>] 0) (𝓝 (0 * √(t : ℝ))) :=
      (continuous_id.mul continuous_const).continuousWithinAt
    simpa using h0
  have hinv_tendsto : Tendsto (fun β : ℝ ↦ (β * √(t : ℝ))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hmul_tendsto
  have harg_tendsto :
      Tendsto (fun β : ℝ ↦ ((L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ))) / √2)
        (𝓝[>] 0) atBot := by
    have hconst_neg : (L_max - L₀ - α * (t : ℝ)) / √2 < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hmul := Tendsto.const_mul_atTop_of_neg hconst_neg hinv_tendsto
    refine hmul.congr fun β ↦ ?_
    ring
  have herf := TauCeti.Real.tendsto_erf_atBot.comp harg_tendsto
  have hlim : Tendsto
      (fun β : ℝ ↦
        (1 + TauCeti.Real.erf (((L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ))) / √2)) / 2)
      (𝓝[>] 0) (𝓝 ((1 + (-1)) / 2)) :=
    (tendsto_const_nhds.add herf).div_const 2
  norm_num at hlim
  exact hlim.congr fun β ↦ by
    rw [settlementReliabilityBound_def, TauCeti.Probability.cdf_gaussianReal_zero_one]

/-- **Volatility monotonicity reversal above threshold:** When `L_max < L₀ + α * t` and `t > 0`,
`settlementReliabilityBound L₀ α · L_max t` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_settlementReliabilityBound_vol_of_threshold_lt {L₀ α L_max : ℝ} {t : ℝ≥0}
    (ht : 0 < t) (hmean : L_max < L₀ + α * (t : ℝ)) :
    StrictMonoOn (fun β : ℝ ↦ settlementReliabilityBound L₀ α β L_max t) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hs_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  have hc_pos : 0 < L₀ + α * (t : ℝ) - L_max := by linarith
  have hden : β₁ * √(t : ℝ) < β₂ * √(t : ℝ) := mul_lt_mul_of_pos_right hlt hs_pos
  have hneg : (L₀ + α * (t : ℝ) - L_max) / (β₂ * √(t : ℝ)) <
      (L₀ + α * (t : ℝ) - L_max) / (β₁ * √(t : ℝ)) :=
    div_lt_div_of_pos_left hc_pos (mul_pos hβ₁ hs_pos) hden
  have hz : (L_max - L₀ - α * (t : ℝ)) / (β₁ * √(t : ℝ)) <
      (L_max - L₀ - α * (t : ℝ)) / (β₂ * √(t : ℝ)) := by
    have h1 : (L_max - L₀ - α * (t : ℝ)) / (β₁ * √(t : ℝ)) =
        -((L₀ + α * (t : ℝ) - L_max) / (β₁ * √(t : ℝ))) := by ring
    have h2 : (L_max - L₀ - α * (t : ℝ)) / (β₂ * √(t : ℝ)) =
        -((L₀ + α * (t : ℝ) - L_max) / (β₂ * √(t : ℝ))) := by ring
    linarith
  dsimp only
  rw [settlementReliabilityBound_def, settlementReliabilityBound_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz

/-- Explicit counterexample above the latency threshold (`L₀ = 6`, `α = 0`, `L_max = 5`, `t = 1`):
higher volatility increases the reliability bound (`β = 1` vs `β = 2`) and the zero-volatility
limit is `0`. -/
theorem counterexample_settlementReliabilityBound_above_threshold :
    settlementReliabilityBound 6 0 1 5 1 < settlementReliabilityBound 6 0 2 5 1 ∧
      Tendsto (fun β : ℝ ↦ settlementReliabilityBound 6 0 β 5 1) (𝓝[>] 0) (𝓝 0) :=
  ⟨strictMonoOn_settlementReliabilityBound_vol_of_threshold_lt zero_lt_one (by norm_num)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by norm_num),
    tendsto_settlementReliabilityBound_zero_vol_of_threshold_lt zero_lt_one (by norm_num)⟩

/-- For fixed `β > 0` and `t > 0`, the settlement reliability bound is strictly increasing in the
maximum latency threshold `L_max`. -/
theorem strictMono_settlementReliabilityBound_threshold (L₀ α : ℝ) {β : ℝ} (hβ : 0 < β)
    {t : ℝ≥0} (ht : 0 < t) :
    StrictMono (fun L_max : ℝ ↦ settlementReliabilityBound L₀ α β L_max t) := by
  intro L₁ L₂ hlt
  have hs_pos : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht)
  have hz : (L₁ - L₀ - α * (t : ℝ)) / (β * √(t : ℝ)) <
      (L₂ - L₀ - α * (t : ℝ)) / (β * √(t : ℝ)) :=
    div_lt_div_of_pos_right (by linarith) (mul_pos hβ hs_pos)
  dsimp only
  rw [settlementReliabilityBound_def, settlementReliabilityBound_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz

/-- Concrete benchmark comparison for `(L₀, α, L_max, t) = (5/2, 1/20, 5, 1)`: the reliability
bound exceeds `1 / 2` at `β = 13 / 10` and is strictly larger at `β = 4 / 5` than at
`β = 13 / 10`. -/
theorem calibrated_corridor_reliability_comparison :
    1 / 2 < settlementReliabilityBound (5 / 2) (1 / 20) (13 / 10) 5 1 ∧
      settlementReliabilityBound (5 / 2) (1 / 20) (13 / 10) 5 1 <
        settlementReliabilityBound (5 / 2) (1 / 20) (4 / 5) 5 1 := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 <
        (5 - 5 / 2 - (1 / 20 : ℝ) * ((1 : ℝ≥0) : ℝ)) / ((13 / 10 : ℝ) * √((1 : ℝ≥0) : ℝ)) := by
      norm_num
    rw [settlementReliabilityBound_def, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hpos
  · exact strictAntiOn_settlementReliabilityBound_vol zero_lt_one (by norm_num)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 13 / 10) (by norm_num)

/-! ### Portfolio Variance and Hedging Optimality -/

/-- General portfolio variance decomposition for `hedgedPortfolio w_X w_U P_t U_t`:
`Var[w_X P_t + w_U U_t; P] = w_X² Var[P_t; P] + 2 w_X w_U cov[P_t, U_t; P] + w_U² Var[U_t; P]`. -/
theorem variance_hedgedPortfolio {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (w_X w_U : ℝ) {P_t U_t : Ω → ℝ}
    (hP : MemLp P_t 2 P) (hU : MemLp U_t 2 P) :
    Var[hedgedPortfolio w_X w_U P_t U_t; P] =
      w_X ^ 2 * Var[P_t; P] + 2 * w_X * w_U * cov[P_t, U_t; P] + w_U ^ 2 * Var[U_t; P] := by
  have hfun : hedgedPortfolio w_X w_U P_t U_t = (w_X • P_t) + (w_U • U_t) := by
    ext ω
    rw [hedgedPortfolio_def]
    rfl
  rw [hfun, ProbabilityTheory.variance_add (hP.const_smul w_X) (hU.const_smul w_U),
    ProbabilityTheory.variance_smul, ProbabilityTheory.variance_smul,
    ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right]
  ring

/-- **Constant-stablecoin portfolio variance:** When `U_t =ᵐ[P] fun _ ↦ U₀`,
`Var[hedgedPortfolio w_X w_U P_t U_t; P] = w_X² Var[P_t; P]`. -/
theorem variance_hedgedPortfolio_const_stablecoin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (w_X w_U U₀ : ℝ) {P_t U_t : Ω → ℝ}
    (hP : MemLp P_t 2 P) (hU : U_t =ᵐ[P] fun _ ↦ U₀) :
    Var[hedgedPortfolio w_X w_U P_t U_t; P] = w_X ^ 2 * Var[P_t; P] := by
  have hcongr : hedgedPortfolio w_X w_U P_t U_t =ᵐ[P] fun ω ↦ w_X * P_t ω + w_U * U₀ := by
    filter_upwards [hU] with ω hω
    simp [hedgedPortfolio_def, hω]
  rw [ProbabilityTheory.variance_congr hcongr,
    ProbabilityTheory.variance_add_const (hP.const_mul w_X).aestronglyMeasurable,
    ProbabilityTheory.variance_const_mul]

/-- **Variance reduction under `[0, 1]` asset weight:** For `0 ≤ w_X ≤ 1` and almost-surely
constant `U_t = U₀`, `Var[hedgedPortfolio w_X w_U P_t U_t; P] ≤ Var[P_t; P]`. -/
theorem variance_hedgedPortfolio_le_unhedged {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {w_X : ℝ} (hw₀ : 0 ≤ w_X) (hw₁ : w_X ≤ 1)
    (w_U U₀ : ℝ) {P_t U_t : Ω → ℝ} (hP : MemLp P_t 2 P) (hU : U_t =ᵐ[P] fun _ ↦ U₀) :
    Var[hedgedPortfolio w_X w_U P_t U_t; P] ≤ Var[P_t; P] := by
  rw [variance_hedgedPortfolio_const_stablecoin w_X w_U U₀ hP hU]
  have hsq : w_X ^ 2 ≤ 1 := by nlinarith
  nlinarith [ProbabilityTheory.variance_nonneg P_t P]

/-- **Strict variance reduction under nontrivial stablecoin allocation:** Whenever `0 ≤ w_X < 1`
and `0 < Var[P_t; P]`, with almost-surely constant `U_t = U₀`,
`Var[hedgedPortfolio w_X w_U P_t U_t; P] < Var[P_t; P]`. -/
theorem variance_hedgedPortfolio_lt_unhedged {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {w_X : ℝ} (hw₀ : 0 ≤ w_X) (hw₁ : w_X < 1)
    (w_U U₀ : ℝ) {P_t U_t : Ω → ℝ} (hP : MemLp P_t 2 P) (hU : U_t =ᵐ[P] fun _ ↦ U₀)
    (hvar : 0 < Var[P_t; P]) :
    Var[hedgedPortfolio w_X w_U P_t U_t; P] < Var[P_t; P] := by
  rw [variance_hedgedPortfolio_const_stablecoin w_X w_U U₀ hP hU]
  have hsq : w_X ^ 2 < 1 := by nlinarith
  nlinarith

/-- **Minimum variance portfolio under constant stablecoin:** For any real weights `w_X w_U : ℝ`
and almost-surely constant `U_t = U₀`,
`Var[hedgedPortfolio 0 1 P_t U_t; P] ≤ Var[hedgedPortfolio w_X w_U P_t U_t; P]`. -/
theorem variance_hedgedPortfolio_min_at_full_stablecoin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (U₀ : ℝ) {P_t U_t : Ω → ℝ}
    (hP : MemLp P_t 2 P) (hU : U_t =ᵐ[P] fun _ ↦ U₀) (w_X w_U : ℝ) :
    Var[hedgedPortfolio 0 1 P_t U_t; P] ≤ Var[hedgedPortfolio w_X w_U P_t U_t; P] := by
  rw [variance_hedgedPortfolio_const_stablecoin 0 1 U₀ hP hU,
    variance_hedgedPortfolio_const_stablecoin w_X w_U U₀ hP hU]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  exact mul_nonneg (sq_nonneg w_X) (ProbabilityTheory.variance_nonneg P_t P)

/-- **Simplex-constrained minimum variance portfolio:** Over the portfolio simplex `0 ≤ w_X`,
`0 ≤ w_U`, `w_X + w_U = 1` with almost-surely constant `U_t = U₀`, `(0, 1)` minimizes
`Var[hedgedPortfolio · · P_t U_t; P]` and every simplex allocation satisfies
`Var[hedgedPortfolio w_X w_U P_t U_t; P] ≤ Var[P_t; P]`. -/
theorem variance_hedgedPortfolio_min_on_simplex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (U₀ : ℝ) {P_t U_t : Ω → ℝ}
    (hP : MemLp P_t 2 P) (hU : U_t =ᵐ[P] fun _ ↦ U₀) {w_X w_U : ℝ}
    (hw_X : 0 ≤ w_X) (hw_U : 0 ≤ w_U) (hsum : w_X + w_U = 1) :
    Var[hedgedPortfolio 0 1 P_t U_t; P] ≤ Var[hedgedPortfolio w_X w_U P_t U_t; P] ∧
      Var[hedgedPortfolio w_X w_U P_t U_t; P] ≤ Var[P_t; P] :=
  ⟨variance_hedgedPortfolio_min_at_full_stablecoin U₀ hP hU w_X w_U,
    variance_hedgedPortfolio_le_unhedged hw_X (by linarith) w_U U₀ hP hU⟩

/-! ### Joint Non-Vacuity Witnesses -/

/-- **Unconditional non-degenerate settlement and hedging witness:** On Wiener path space
`ℕ → C(unitInterval, ℝ)` equipped with `stdWienerInfinitePi`, `gluedWienerProcess`, and its
natural filtration, all hypotheses of `settlement_reliability_bound`,
`isStrongBrownianSDESolution_latencyProcess`, and `variance_hedgedPortfolio_lt_unhedged` hold
simultaneously, yielding `1 / 2 < S_1`, `Var(0.65 P_1 + 0.35 U_1) < Var(P_1)`, a.s. continuous
paths, and a strong `L²` Brownian SDE solution for corridor latency. -/
theorem exists_nondegenerate_settlement_hedging_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (W_L : ℝ≥0 → Ω → ℝ)
      (Q : ℝ≥0 → Ω → ℝ) (P_t U_t : Ω → ℝ),
      Nontrivial Ω ∧
        IsPreBrownianReal W_L P ∧
        (∀ᵐ ω ∂P, (50000 : ℝ) < Q 1 ω) ∧
        1 / 2 < settlementSuccessProb P (latencyProcess (5 / 2) (1 / 20) (4 / 5) W_L)
          Q 5 50000 1 ∧
        MemLp P_t 2 P ∧
        (U_t =ᵐ[P] fun _ ↦ (1 : ℝ)) ∧
        0 < Var[P_t; P] ∧
        Var[hedgedPortfolio (65 / 100) (35 / 100) P_t U_t; P] < Var[P_t; P] ∧
        ∃ (ℱ : Filtration ℝ≥0 mΩ) (hW_filt : IsFilteredPreBrownianReal ℱ W_L P),
          (∀ᵐ ω ∂P, Continuous (fun t ↦ W_L t ω)) ∧
          ProbabilityTheory.IsStrongBrownianSDESolution hW_filt (fun _ ↦ 5 / 2)
            (fun _ _ _ ↦ 1 / 20) (fun _ _ _ ↦ 4 / 5)
            (latencyProcess (5 / 2) (1 / 20) (4 / 5) W_L) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := stdWienerInfinitePi
  let Q : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 75000
  let P_t : Ω → ℝ :=
    TauCeti.Probability.geometricBrownianMotion 1 (1 / 10) (1 / 5) gluedWienerProcess 1
  let U_t : Ω → ℝ := fun _ ↦ 1
  have hnt : Nontrivial Ω := ⟨fun _ ↦ 0, fun _ ↦ ContinuousMap.const unitInterval 1,
    fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0) h)⟩
  have hW : IsPreBrownianReal gluedWienerProcess P := isPreBrownianReal_gluedWienerProcess
  have hQ : ∀ᵐ ω ∂P, (50000 : ℝ) < Q 1 ω := Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hbound := settlement_reliability_bound hW Q (5 / 2) (1 / 20) (4 / 5) 5 50000 1
    (by norm_num) zero_lt_one hQ
  obtain ⟨hhalf, hcomp⟩ := calibrated_corridor_reliability_comparison
  have hs_gt : (1 / 2 : ℝ) <
      settlementSuccessProb P (latencyProcess (5 / 2) (1 / 20) (4 / 5) gluedWienerProcess)
        Q 5 50000 1 := lt_of_lt_of_le (lt_trans hhalf hcomp) hbound
  have hP_memLp : MemLp P_t 2 P :=
    hW.memLp_geometricBrownianMotion 1 (1 / 10) (1 / 5) 1 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hU_eq : U_t =ᵐ[P] fun _ ↦ (1 : ℝ) := Filter.EventuallyEq.rfl
  have hlaw := hW.hasLaw_geometricBrownianMotion zero_lt_one (1 / 10) (1 / 5) 1
  have hvar_pos : 0 < Var[P_t; P] := by
    rw [hlaw.variance_eq, TauCeti.Probability.variance_id_logNormalMeasure]
    exact mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos (by norm_num : (0 : ℝ) < (1 / 5) ^ 2) zero_lt_one))) (Real.exp_pos _)
  have hvar_lt : Var[hedgedPortfolio (65 / 100) (35 / 100) P_t U_t; P] < Var[P_t; P] :=
    variance_hedgedPortfolio_lt_unhedged (by norm_num) (by norm_num) (35 / 100) 1
      hP_memLp hU_eq hvar_pos
  let ℱ := Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hW_filt := hW.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
  have hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    Filter.Eventually.of_forall continuous_gluedWienerProcess
  exact ⟨Ω, inferInstance, P, inferInstance, gluedWienerProcess, Q, P_t, U_t,
    hnt, hW, hQ, hs_gt, hP_memLp, hU_eq, hvar_pos, hvar_lt, ℱ, hW_filt, hW_cont,
    isStrongBrownianSDESolution_latencyProcess hW_filt hW_cont (5 / 2) (1 / 20) (4 / 5)⟩

/-- **Unconditional non-degenerate regime-mixture settlement witness:** On the nontrivial product
probability space `Regime × (ℕ → C(unitInterval, ℝ))` equipped with the product of the `(2/3, 1/3)`
regime measure and `stdWienerInfinitePi`, `R := Prod.fst`, `W_L t ω := gluedWienerProcess t ω.2`,
`β .stable = 4 / 5`, and `β .volatile = 13 / 10` satisfy `IsPreBrownianReal W_L P`,
`IndepFun R (W_L 1) P`, positive probability on both regimes, distinct volatilities, and the
strict mixture sandwich between the `.volatile` and `.stable` Gaussian reliability bounds. -/
theorem exists_nondegenerate_regime_settlement_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (W_L : ℝ≥0 → Ω → ℝ)
      (R : Ω → Regime) (Q : ℝ≥0 → Ω → ℝ) (β : Regime → ℝ),
      Nontrivial Ω ∧
        IsPreBrownianReal W_L P ∧
        Measurable R ∧
        (∀ r, 0 < β r) ∧
        β .stable ≠ β .volatile ∧
        0 < P.real {ω | R ω = .stable} ∧
        0 < P.real {ω | R ω = .volatile} ∧
        IndepFun R (W_L 1) P ∧
        (∀ᵐ ω ∂P, (50000 : ℝ) < Q 1 ω) ∧
        settlementReliabilityBound (5 / 2) (1 / 20) (13 / 10) 5 1 <
          settlementSuccessProb P
            (fun s ω ↦ latencyProcess (5 / 2) (1 / 20) (β (R ω)) W_L s ω) Q 5 50000 1 ∧
        settlementSuccessProb P
            (fun s ω ↦ latencyProcess (5 / 2) (1 / 20) (β (R ω)) W_L s ω) Q 5 50000 1 <
          settlementReliabilityBound (5 / 2) (1 / 20) (4 / 5) 5 1 := by
  let Ω := Regime × (ℕ → C(unitInterval, ℝ))
  let w : Regime → ℝ≥0∞ := fun r ↦
    match r with
    | .stable => ENNReal.ofReal (2 / 3)
    | .volatile => ENNReal.ofReal (1 / 3)
  have hw : ∑ r : Regime, w r = 1 := by
    rw [sum_regime]
    dsimp only [w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let pR : PMF Regime := PMF.ofFintype w hw
  let P : Measure Ω := pR.toMeasure.prod stdWienerInfinitePi
  let W_L : ℝ≥0 → Ω → ℝ := fun t ω ↦ gluedWienerProcess t ω.2
  let R : Ω → Regime := Prod.fst
  let Q : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 75000
  let β : Regime → ℝ := fun r ↦
    match r with
    | .stable => 4 / 5
    | .volatile => 13 / 10
  have hnt : Nontrivial Ω :=
    ⟨(.stable, fun _ ↦ 0), (.volatile, fun _ ↦ 0), fun h ↦ by cases congrArg Prod.fst h⟩
  have hW : IsPreBrownianReal W_L P :=
    ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
      ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩⟩
  have hR : Measurable R := measurable_fst
  have hβ : ∀ r, 0 < β r := fun r ↦ by cases r <;> norm_num [β]
  have hβ_ne : β .stable ≠ β .volatile := by norm_num [β]
  have hP_reg (r : Regime) : P.real {ω | R ω = r} = (w r).toReal := by
    have hset : {ω : Ω | R ω = r} = ({r} : Set Regime) ×ˢ Set.univ := by
      ext ⟨r', y⟩
      exact ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩
    rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
      PMF.toMeasure_apply_singleton pR r (measurableSet_singleton r), PMF.ofFintype_apply]
  have hP_stable : P.real {ω | R ω = .stable} = 2 / 3 := by
    rw [hP_reg .stable]
    simp [w]
    norm_num
  have hP_volatile : P.real {ω | R ω = .volatile} = 1 / 3 := by
    rw [hP_reg .volatile]
    simp [w]
  have hP_s_pos : 0 < P.real {ω | R ω = .stable} := by rw [hP_stable]; norm_num
  have hP_v_pos : 0 < P.real {ω | R ω = .volatile} := by rw [hP_volatile]; norm_num
  have hind : IndepFun R (W_L 1) P :=
    indepFun_prod measurable_id (measurable_gluedWienerProcess 1)
  have hQ : ∀ᵐ ω ∂P, (50000 : ℝ) < Q 1 ω := Filter.Eventually.of_forall fun _ ↦ by norm_num
  have hmix := regime_settlement_reliability_mixture hW R hR.aemeasurable Q (5 / 2) (1 / 20)
    β hβ 5 50000 1 zero_lt_one hind hQ
  rw [sum_regime, hP_stable, hP_volatile] at hmix
  have hcomp := calibrated_corridor_reliability_comparison.2
  have hs_lo : settlementReliabilityBound (5 / 2) (1 / 20) (13 / 10) 5 1 <
      settlementSuccessProb P
        (fun s ω ↦ latencyProcess (5 / 2) (1 / 20) (β (R ω)) W_L s ω) Q 5 50000 1 := by
    rw [hmix]
    change _ < (2 / 3) * settlementReliabilityBound (5 / 2) (1 / 20) (4 / 5) 5 1 +
      (1 / 3) * settlementReliabilityBound (5 / 2) (1 / 20) (13 / 10) 5 1
    linarith
  have hs_hi : settlementSuccessProb P
        (fun s ω ↦ latencyProcess (5 / 2) (1 / 20) (β (R ω)) W_L s ω) Q 5 50000 1 <
      settlementReliabilityBound (5 / 2) (1 / 20) (4 / 5) 5 1 := by
    rw [hmix]
    change (2 / 3) * settlementReliabilityBound (5 / 2) (1 / 20) (4 / 5) 5 1 +
      (1 / 3) * settlementReliabilityBound (5 / 2) (1 / 20) (13 / 10) 5 1 < _
    linarith
  exact ⟨Ω, inferInstance, P, inferInstance, W_L, R, Q, β,
    hnt, hW, hR, hβ, hβ_ne, hP_s_pos, hP_v_pos, hind, hQ, hs_lo, hs_hi⟩

end Papers.arxiv_2507_11553
