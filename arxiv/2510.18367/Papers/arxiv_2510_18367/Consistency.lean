module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2510_18367.CircularMoments
public import Papers.arxiv_2510_18367.QuantileDiscretization
public import Papers.arxiv_2510_18367.SineSkewedVonMises
public import Papers.arxiv_2510_18367.VonMisesWrappedCauchy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.VonMises.Basic
public import TauCeti.Probability.Distributions.WrappedCauchy.Density
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical

/-!
# Consistency of the `L^p` Wasserstein Projection Estimator on the Circle

Formalization of Section 2.3 (Theorem 1) of Otani and Matsuda, *Wasserstein projection estimators
for circular distributions* (`arXiv:2510.18367v2`), proving almost-sure strong consistency and
convergence in probability via van der Vaart's Theorem 5.7
(`PaperLib.Statistics.Asymptotic.MEstimator`), together with location-model instantiations for
the von Mises, wrapped Cauchy, and sine-skewed von Mises families from Sections 3.1–3.3.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosConsistency : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma ofReal_ge_one {p : ℝ} (hp : 1 ≤ p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp

private lemma ofReal_ne_zero_of_one_le {p : ℝ} (hp : 1 ≤ p) : ENNReal.ofReal p ≠ 0 :=
  (zero_lt_one.trans_le (ofReal_ge_one hp)).ne'

/-! ### Diameter bound, triangle inequality, and uniform convergence -/

/-- Diameter bound `W_p(μ, ν) ≤ ENNReal.ofReal π` for probability measures on
`AddCircle (2 * π)`. -/
theorem wassersteinEDist_le_pi_of_addCircle (p : ℝ≥0∞)
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal π :=
  wassersteinEDist_addCircle_le_ofReal_pi p μ ν

/-- Finiteness `W_p(μ, ν) ≠ ∞` for probability measures on `AddCircle (2 * π)`. -/
theorem wassersteinEDist_ne_top_of_addCircle (p : ℝ)
    (μ ν : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ :=
  wassersteinEDist_addCircle_ne_top (ENNReal.ofReal p) μ ν

/-- Reverse triangle inequality `|W_p(qhat, p_θ) - W_p(p₀, p_θ)| ≤ W_p(qhat, p₀)` for `1 ≤ p`. -/
theorem abs_wassersteinEDist_sub_le_left {p : ℝ} (hp : 1 ≤ p)
    (qhat p₀ pθ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure qhat] [IsProbabilityMeasure p₀] [IsProbabilityMeasure pθ] :
    |(TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat pθ).toReal -
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) p₀ pθ).toReal| ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) qhat p₀).toReal := by
  rw [TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) qhat pθ,
    TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) p₀ pθ]
  exact abs_wassersteinEDist_sub_le pθ qhat p₀ hp

/-- Uniform convergence `⨆ θ, |W_p(qhat_n, model θ) - W_p(model θ₀, model θ)| → 0`. -/
theorem tendsto_iSup_abs_wassersteinEDist_sub {Θ : Type*} {p : ℝ} (hp : 1 ≤ p)
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    {θ₀ : Θ}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ₀)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ θ : Θ,
      |(TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ)).toReal -
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal|)
      atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp only [Real.iSup_of_isEmpty]; exact tendsto_const_nhds
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ciSup_le fun θ ↦ ?_)
    exact abs_wassersteinEDist_sub_le_left hp (qhat n) (model θ₀) (model θ)

/-- Every probability measure on `AddCircle (2 * π)` has finite `p`-th Wasserstein moment. -/
theorem hasFiniteMoment_of_addCircle (p : ℝ≥0∞)
    (μ : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ] :
    TauCeti.HasFiniteMoment p μ := by
  rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist
    (0 : AddCircle (2 * π)) μ]
  exact ((wassersteinEDist_le_pi_of_addCircle p (Measure.dirac 0) μ).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- Almost-sure `L^p` Wasserstein convergence of the circular empirical measure for i.i.d. data. -/
theorem tendsto_wassersteinEDist_empiricalMeasure_addCircle_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → AddCircle (2 * π)}
    {μ : Measure (AddCircle (2 * π))} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 ≤ p) (hindep : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) μ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π))) μ).toReal)
      atTop (𝓝 0) := by
  let μprob : ProbabilityMeasure (AddCircle (2 * π)) := ⟨μ, inferInstance⟩
  have hae := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (μ := μprob)
    (ofReal_ne_zero_of_one_le hp) ENNReal.ofReal_ne_top
    (hasFiniteMoment_of_addCircle (ENNReal.ofReal p) μ) hindep hY
  filter_upwards [hae] with ω hω
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hω

/-! ### Well-separated minimum condition on compact identifiable models -/

/-- Well-separated minimum condition `inf_{dist θ θ₀ > ε} W_p(model θ₀, model θ) > 0` on compact
identifiable circular models. -/
theorem wellSeparated_wassersteinEDist_of_compact
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ : Θ, ε < dist θ θ₀ →
      δ ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal := by
  let K : Set Θ := {θ : Θ | ε ≤ dist θ θ₀}
  have hK_compact : IsCompact K :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun θ hθ ↦ ?_⟩
    have hmem : θ ∈ K := hθ.le; rw [hK_empty] at hmem; exact False.elim (notMem_empty θ hmem)
  · obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
    set δ := (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ₁)).toReal
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne ENNReal.toReal_nonneg fun hδ_zero ↦ ?_
      have hfin := wassersteinEDist_ne_top_of_addCircle p (model θ₀) (model θ₁)
      have hw0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ₁) = 0 := by
        rw [← ENNReal.ofReal_toReal hfin]; change ENNReal.ofReal δ = 0
        rw [← hδ_zero, ENNReal.ofReal_zero]
      have hθ_eq : θ₀ = θ₁ := hinj
        (TauCeti.eq_of_wassersteinEDist_eq_zero (ofReal_ne_zero_of_one_le hp) _ _ hw0)
      have hdist : ε ≤ dist θ₁ θ₀ := hθ₁_mem
      rw [← hθ_eq, dist_self] at hdist; linarith
    exact ⟨δ, hδ_pos, fun θ hθ ↦ hθ₁_min hθ.le⟩

/-- Well-separated maximizer condition `ProbabilityTheory.IsWellSeparatedMaximizer` for the
negated `L^p` Wasserstein distance on a compact identifiable circular model. -/
theorem isWellSeparatedMaximizer_neg_wassersteinEDist_of_compact
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal) :
    ProbabilityTheory.IsWellSeparatedMaximizer
      (fun θ ↦ -(TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
      θ₀ := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    wellSeparated_wassersteinEDist_of_compact hp hinj hcont (half_pos hε)
  refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
  dsimp only
  simp only [TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, neg_zero, zero_sub]
  exact neg_le_neg (hδ θ (by linarith))

/-! ### Theorem 1: Consistency of the `L^p` Wasserstein projection estimator -/

/-- **Consistency of the `L^p` Wasserstein projection estimator** (Otani–Matsuda, Theorem 1). -/
theorem tendsto_wassersteinProjectionEstimator
    {Θ : Type*} [MetricSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    {θ₀ : Θ} {θhat : ℕ → Θ}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ₀)).toReal)
      atTop (𝓝 0))
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ θ : Θ, ε < dist θ θ₀ →
      δ ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    (hmin : ∀ n θ,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model (θhat n))).toReal ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ)).toReal) :
    Tendsto θhat atTop (𝓝 θ₀) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hsep_ε⟩ := hsep (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hqn : (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ₀)).toReal < δ / 2 := by
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
  have htri := abs_wassersteinEDist_sub_le_left hp (qhat n) (model θ₀) (model (θhat n))
  have hmin0 := hmin n θ₀
  have hpop : (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model (θhat n))).toReal <
      δ := by linarith [(abs_sub_le_iff.mp htri).2]
  have hnot_gt : ¬(ε / 2 < dist (θhat n) θ₀) := fun hgt ↦ not_lt.mpr (hsep_ε (θhat n) hgt) hpop
  linarith [not_lt.mp hnot_gt]

/-- Consistency of the `L^p` Wasserstein projection estimator on a compact identifiable model. -/
theorem tendsto_wassersteinProjectionEstimator_of_compact
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    {θhat : ℕ → Θ}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ₀)).toReal)
      atTop (𝓝 0))
    (hmin : ∀ n θ,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model (θhat n))).toReal ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ)).toReal) :
    Tendsto θhat atTop (𝓝 θ₀) :=
  tendsto_wassersteinProjectionEstimator hp hconv
    (fun _ hε ↦ wellSeparated_wassersteinEDist_of_compact hp hinj hcont hε) hmin

/-- Almost-sure strong consistency of the `L^p` Wasserstein projection estimator for i.i.d. data. -/
theorem tendsto_wassersteinProjectionEstimator_ae
    {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → AddCircle (2 * π)}
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    (hindep : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (model θ₀) P)
    {θhat : ℕ → Ω → Θ}
    (hmin : ∀ ω n θ,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π))) (model (θhat n ω))).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π))) (model θ)).toReal) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θhat n ω) atTop (𝓝 θ₀) := by
  have hconv := tendsto_wassersteinEDist_empiricalMeasure_addCircle_ae hp hindep hY
  filter_upwards [hconv] with ω hω
  exact tendsto_wassersteinProjectionEstimator_of_compact hp hinj hcont hω (hmin ω)

/-- Deterministic consistency phrased directly via `IsWassersteinProjectionEstimator`. -/
theorem tendsto_wassersteinProjectionEstimator_of_isEstimator
    {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    {θhat : ℕ → Θ}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n) (model θ₀)).toReal)
      atTop (𝓝 0))
    (hest : ∀ n, IsWassersteinProjectionEstimator (ENNReal.ofReal p) (qhat n) model (θhat n)) :
    Tendsto θhat atTop (𝓝 θ₀) :=
  tendsto_wassersteinProjectionEstimator_of_compact hp hinj hcont hconv
    fun n θ ↦ (isWassersteinProjectionEstimator_iff _ _ _ _).mp (hest n) θ

private lemma measurable_wassersteinEDist_empiricalMeasureSeq
    {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → AddCircle (2 * π)} (hY_meas : ∀ i, Measurable (Y i))
    (μ₀ : Measure (AddCircle (2 * π))) [IsProbabilityMeasure μ₀] (n : ℕ) :
    Measurable fun ω : Ω ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) μ₀).toReal := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let f : (Fin (n + 1) → AddCircle (2 * π)) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π))) μ₀).toReal
  have hlip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp only [f]
    rw [NNReal.coe_one, one_mul, Real.dist_eq,
      TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π))) μ₀,
      TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (AddCircle (2 * π))) μ₀]
    refine (abs_wassersteinEDist_sub_le μ₀
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π)))
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (AddCircle (2 * π)))
      hp).trans ?_
    let μc : Measure (AddCircle (2 * π) × AddCircle (2 * π)) :=
      (TauCeti.Probability.empiricalMeasureOfFintype fun k : Fin (n + 1) ↦ (x k, y k) :
        Measure (AddCircle (2 * π) × AddCircle (2 * π)))
    have hcoup : TauCeti.IsCoupling μc
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π)))
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (AddCircle (2 * π))) :=
      { fst_eq := congrArg ProbabilityMeasure.toMeasure
          (TauCeti.Probability.map_empiricalMeasureOfFintype continuous_fst.measurable _)
        snd_eq := congrArg ProbabilityMeasure.toMeasure
          (TauCeti.Probability.map_empiricalMeasureOfFintype continuous_snd.measurable _) }
    have hw_le : TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (AddCircle (2 * π)))
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (AddCircle (2 * π))) ≤
        ENNReal.ofReal (dist x y) := by
      refine (TauCeti.wassersteinEDist_le hcoup (ENNReal.ofReal p)).trans ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_ne_zero_of_one_le hp)
        ENNReal.ofReal_ne_top measurable_edist.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le]
      simp_rw [eNorm_eq_self]
      have hlint : ∫⁻ z, edist z.1 z.2 ^ p ∂μc ≤ ENNReal.ofReal (dist x y) ^ p := by
        rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype
          (measurable_edist.pow_const p)]
        calc ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ≥0∞)⁻¹ *
              ∑ k : Fin (n + 1), edist (x k) (y k) ^ p
            ≤ ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ≥0∞)⁻¹ *
              ∑ _k : Fin (n + 1), ENNReal.ofReal (dist x y) ^ p := by
              gcongr with k; rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_le_pi_dist x y k)
          _ = ENNReal.ofReal (dist x y) ^ p := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
      calc (∫⁻ z, edist z.1 z.2 ^ p ∂μc) ^ (1 / p)
          ≤ (ENNReal.ofReal (dist x y) ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hlint (by positivity)
        _ = ENNReal.ofReal (dist x y) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_le).trans_eq
      (ENNReal.toReal_ofReal dist_nonneg)
  have heq : (fun ω : Ω ↦ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) μ₀).toReal) =
      fun ω ↦ f (fun k : Fin (n + 1) ↦ Y k ω) := by
    funext ω; dsimp only [f]; congr 2
    rw [circularEmpiricalMeasureSeq_def, TauCeti.Probability.empiricalMeasure_toMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
      ← Fin.sum_univ_eq_sum_range]
  rw [heq]
  exact hlip.continuous.measurable.comp (measurable_pi_iff.mpr fun k ↦ hY_meas k)

/-- **Weak consistency (convergence in probability) via van der Vaart Theorem 5.7**
(`ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer` in
`PaperLib.Statistics.Asymptotic.MEstimator`) under the explicit well-separated minimum condition,
without requiring compactness of `Θ`. -/
theorem tendsto_measureReal_dist_ge_of_wellSeparated
    {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → AddCircle (2 * π)}
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    {θ₀ : Θ}
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ θ : Θ, ε < dist θ θ₀ →
      δ ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    (hindep : iIndepFun Y P) (hY_meas : ∀ i, Measurable (Y i))
    (hY : ∀ i, HasLaw (Y i) (model θ₀) P)
    {θhat : ℕ → Ω → Θ}
    (hest : ∀ ω n, IsWassersteinProjectionEstimator (ENNReal.ofReal p)
      (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) model (θhat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (θhat n ω) θ₀}) atTop (𝓝 0) := by
  have hwell : ProbabilityTheory.IsWellSeparatedMaximizer
      (fun θ ↦ -(TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal) θ₀ := by
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := hsep (η / 2) (half_pos hη)
    refine ⟨δ, hδ_pos, fun θ hθ ↦ ?_⟩
    dsimp only
    simp only [TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, neg_zero, zero_sub]
    exact neg_le_neg (hδ θ (by linarith))
  let U : ℕ → Ω → ℝ := fun n ω ↦
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) (model θ₀)).toReal
  have hU_meas : ∀ n, Measurable (U n) :=
    measurable_wassersteinEDist_empiricalMeasureSeq hp hY_meas (model θ₀)
  have hU_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U n ω) atTop (𝓝 0) := by
    filter_upwards [tendsto_wassersteinEDist_empiricalMeasure_addCircle_ae hp hindep hY] with ω hω
    simpa only [U, circularEmpiricalMeasureSeq_def] using hω
  have hU_in_meas : TendstoInMeasure P U atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hU_meas n).aestronglyMeasurable) hU_ae
  have hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ P.real {ω | c ≤ U n ω}) atTop (𝓝 0) := by
    intro c hc
    have hprob := hU_in_meas (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)
    have hset : ∀ n, {ω | ENNReal.ofReal c ≤ edist (U n ω) 0} = {ω | c ≤ U n ω} := fun n ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ U n ω)]
      exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
    simp_rw [hset] at hprob
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hprob
  have hmax : ProbabilityTheory.IsApproxMaximizer atTop (fun _ : ℕ ↦ P)
      (fun n ω θ ↦ -wassersteinProjectionObj (ENNReal.ofReal p)
        (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) model θ) θ₀ θhat := by
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun c hc ↦ ?_,
      fun n ω ↦ ?_⟩
    · have hemp : {ω : Ω | c ≤ (0 : ℝ)} = ∅ := by ext ω; simp [not_le.mpr hc]
      simp [hemp]
    · dsimp only; rw [sub_zero, wassersteinProjectionObj_def, wassersteinProjectionObj_def]
      exact neg_le_neg ((isWassersteinProjectionEstimator_iff _ _ _ _).mp (hest ω n) θ₀)
  refine ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer
    hwell hmax hU_meas (fun n ω θ ↦ ?_) hU_tend hε
  dsimp only [U]
  rw [neg_sub_neg, abs_sub_comm, wassersteinProjectionObj_def]
  exact abs_wassersteinEDist_sub_le_left hp
    (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) (model θ₀) (model θ)

/-- **Weak consistency (convergence in probability) via van der Vaart Theorem 5.7**
(`ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer` in
`PaperLib.Statistics.Asymptotic.MEstimator`) on a compact identifiable model. -/
theorem tendsto_measureReal_dist_ge_of_isWassersteinProjectionEstimator
    {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → AddCircle (2 * π)}
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    (hindep : iIndepFun Y P) (hY_meas : ∀ i, Measurable (Y i))
    (hY : ∀ i, HasLaw (Y i) (model θ₀) P)
    {θhat : ℕ → Ω → Θ}
    (hest : ∀ ω n, IsWassersteinProjectionEstimator (ENNReal.ofReal p)
      (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) model (θhat n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (θhat n ω) θ₀}) atTop (𝓝 0) :=
  tendsto_measureReal_dist_ge_of_wellSeparated hp
    (fun _ hε' ↦ wellSeparated_wassersteinEDist_of_compact hp hinj hcont hε')
    hindep hY_meas hY hest hε

/-- Almost-sure strong consistency phrased directly via `IsWassersteinProjectionEstimator` on
`circularEmpiricalMeasureSeq` under the explicit well-separated minimum condition, without
requiring compactness of `Θ` (Otani–Matsuda, Theorem 1). -/
theorem tendsto_wassersteinProjectionEstimator_ae_of_wellSeparated
    {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → AddCircle (2 * π)}
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    {θ₀ : Θ}
    (hsep : ∀ ε > 0, ∃ δ > 0, ∀ θ : Θ, ε < dist θ θ₀ →
      δ ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    (hindep : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (model θ₀) P)
    {θhat : ℕ → Ω → Θ}
    (hest : ∀ ω n, IsWassersteinProjectionEstimator (ENNReal.ofReal p)
      (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) model (θhat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θhat n ω) atTop (𝓝 θ₀) := by
  have hconv := tendsto_wassersteinEDist_empiricalMeasure_addCircle_ae hp hindep hY
  filter_upwards [hconv] with ω hω
  exact tendsto_wassersteinProjectionEstimator hp
    (by simpa only [circularEmpiricalMeasureSeq_def] using hω) hsep
    fun n θ ↦ (isWassersteinProjectionEstimator_iff _ _ _ _).mp (hest ω n) θ

/-- Almost-sure strong consistency phrased directly via `IsWassersteinProjectionEstimator` on
`circularEmpiricalMeasureSeq` for a compact identifiable model (Otani–Matsuda, Theorem 1). -/
theorem tendsto_wassersteinProjectionEstimator_ae_of_isEstimator
    {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace Θ] [CompactSpace Θ] {p : ℝ} (hp : 1 ≤ p)
    {Y : ℕ → Ω → AddCircle (2 * π)}
    {model : Θ → Measure (AddCircle (2 * π))} [∀ θ, IsProbabilityMeasure (model θ)]
    (hinj : Function.Injective model) {θ₀ : Θ}
    (hcont : Continuous fun θ : Θ ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model θ₀) (model θ)).toReal)
    (hindep : iIndepFun Y P) (hY : ∀ i, HasLaw (Y i) (model θ₀) P)
    {θhat : ℕ → Ω → Θ}
    (hest : ∀ ω n, IsWassersteinProjectionEstimator (ENNReal.ofReal p)
      (circularEmpiricalMeasureSeq (fun i ↦ Y i ω) n) model (θhat n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ θhat n ω) atTop (𝓝 θ₀) :=
  tendsto_wassersteinProjectionEstimator_ae_of_wellSeparated hp
    (fun _ hε' ↦ wellSeparated_wassersteinEDist_of_compact hp hinj hcont hε')
    hindep hY hest

/-! ### Shared location-family Wasserstein continuity helper -/

private lemma wassersteinEDist_loc_le_of_map_add_right {p : ℝ} (hp : 1 ≤ p)
    {model : AddCircle (2 * π) → Measure (AddCircle (2 * π))}
    [∀ m, IsProbabilityMeasure (model m)]
    (hrot : ∀ m a, (model m).map (· + a) = model (m + a))
    (m₁ m₂ : AddCircle (2 * π)) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model m₁) (model m₂)).toReal ≤ dist m₁ m₂ := by
  have hmap : model m₂ = (model m₁).map (· + (m₂ - m₁)) := by rw [hrot, add_sub_cancel]
  have hdisp : TauCeti.wassersteinEDist (ENNReal.ofReal p) (model m₁) (model m₂) ≤
      ENNReal.ofReal (dist m₁ m₂) := by
    rw [hmap]
    refine (TauCeti.wassersteinEDist_map_le measurable_edist
      (continuous_add_const (m₂ - m₁)).aemeasurable (ENNReal.ofReal p)).trans ?_
    have hconst_fn : (fun x : AddCircle (2 * π) ↦ edist x (x + (m₂ - m₁))) =
        fun _ ↦ ENNReal.ofReal (dist m₁ m₂) := by
      funext x
      rw [edist_dist, dist_eq_norm, dist_eq_norm, show x - (x + (m₂ - m₁)) = m₁ - m₂ by abel]
    rw [hconst_fn, eLpNorm_const _ (ofReal_ne_zero_of_one_le hp)
      (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one]; simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdisp).trans_eq
    (ENNReal.toReal_ofReal dist_nonneg)

private lemma continuous_wassersteinEDist_loc_of_le {p : ℝ} (hp : 1 ≤ p)
    {model : AddCircle (2 * π) → Measure (AddCircle (2 * π))}
    [∀ m, IsProbabilityMeasure (model m)]
    (hle : ∀ m₁ m₂, (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model m₁) (model m₂)).toReal ≤
      dist m₁ m₂)
    (m₀ : AddCircle (2 * π)) :
    Continuous fun m : AddCircle (2 * π) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model m₀) (model m)).toReal := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun m₁ m₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq,
    TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) (model m₀) (model m₁),
    TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) (model m₀) (model m₂)]
  exact (abs_wassersteinEDist_sub_le_left hp (model m₁) (model m₂) (model m₀)).trans (hle m₁ m₂)

/-! ### Section 3.1 instantiation: von Mises location family -/

/-- Location identifiability of the von Mises family `m ↦ vonMisesMeasure m κ` (`κ > 0`). -/
theorem injective_vonMisesMeasure_loc {κ : ℝ} (hκ : 0 < κ) :
    Function.Injective fun m : AddCircle (2 * π) ↦
      TauCeti.Probability.vonMisesMeasure m κ := by
  intro m₁ m₂ hm; dsimp only at hm
  have hint1 := TauCeti.Probability.integral_fourier_vonMisesMeasure m₁ hκ.le 1
  have hint2 := TauCeti.Probability.integral_fourier_vonMisesMeasure m₂ hκ.le 1
  rw [hm] at hint1
  have hratio : ((Real.besselI (1 : ℤ).natAbs κ / Real.besselI 0 κ : ℝ) : ℂ) ≠ 0 := by
    norm_num; exact ⟨(Real.besselI_pos (by norm_num) hκ).ne', (Real.besselI_zero_left_pos κ).ne'⟩
  have hf : fourier (1 : ℤ) m₁ = fourier (1 : ℤ) m₂ :=
    mul_right_cancel₀ hratio (hint1.symm.trans hint2)
  simp only [fourier_apply, one_zsmul] at hf
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext hf)

/-- Upper bound `W_p(vonMisesMeasure m₁ κ, vonMisesMeasure m₂ κ) ≤ dist m₁ m₂`. -/
theorem wassersteinEDist_vonMisesMeasure_loc_le {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 ≤ κ)
    (m₁ m₂ : AddCircle (2 * π)) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (TauCeti.Probability.vonMisesMeasure m₁ κ)
      (TauCeti.Probability.vonMisesMeasure m₂ κ)).toReal ≤ dist m₁ m₂ := by
  have : ∀ m, IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m κ) :=
    fun m ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ
  exact wassersteinEDist_loc_le_of_map_add_right hp
    (TauCeti.Probability.map_add_right_vonMisesMeasure · κ) m₁ m₂

/-- Continuity of `m ↦ (W_p(vonMisesMeasure m₀ κ, vonMisesMeasure m κ)).toReal`. -/
theorem continuous_wassersteinEDist_vonMisesMeasure_loc {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 ≤ κ)
    (m₀ : AddCircle (2 * π)) :
    Continuous fun m : AddCircle (2 * π) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.vonMisesMeasure m₀ κ)
        (TauCeti.Probability.vonMisesMeasure m κ)).toReal := by
  have : ∀ m, IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m κ) :=
    fun m ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ
  exact continuous_wassersteinEDist_loc_of_le hp
    (wassersteinEDist_vonMisesMeasure_loc_le hp hκ) m₀

/-- Deterministic consistency of the `L^p` Wasserstein projection estimator for von Mises. -/
theorem tendsto_wassersteinProjectionEstimator_vonMises
    {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ)
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {m₀ : AddCircle (2 * π)} {mhat : ℕ → AddCircle (2 * π)}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (TauCeti.Probability.vonMisesMeasure m₀ κ)).toReal) atTop (𝓝 0))
    (hmin : ∀ n m,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (TauCeti.Probability.vonMisesMeasure (mhat n) κ)).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (TauCeti.Probability.vonMisesMeasure m κ)).toReal) :
    Tendsto mhat atTop (𝓝 m₀) := by
  have : ∀ m, IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m κ) :=
    fun m ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ.le
  exact tendsto_wassersteinProjectionEstimator_of_compact hp
    (injective_vonMisesMeasure_loc hκ)
    (continuous_wassersteinEDist_vonMisesMeasure_loc hp hκ.le m₀) hconv hmin

/-- Almost-sure strong consistency of the `L^p` Wasserstein projection estimator for von Mises. -/
theorem tendsto_wassersteinProjectionEstimator_vonMises_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ)
    {Y : ℕ → Ω → AddCircle (2 * π)} {m₀ : AddCircle (2 * π)}
    (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.vonMisesMeasure m₀ κ) P)
    {mhat : ℕ → Ω → AddCircle (2 * π)}
    (hmin : ∀ ω n m,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π)))
        (TauCeti.Probability.vonMisesMeasure (mhat n ω) κ)).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π)))
        (TauCeti.Probability.vonMisesMeasure m κ)).toReal) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mhat n ω) atTop (𝓝 m₀) := by
  have : ∀ m, IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m κ) :=
    fun m ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ.le
  exact tendsto_wassersteinProjectionEstimator_ae hp
    (injective_vonMisesMeasure_loc hκ)
    (continuous_wassersteinEDist_vonMisesMeasure_loc hp hκ.le m₀) hindep hY hmin

/-! ### Section 3.2 instantiation: wrapped Cauchy location family -/

/-- Upper bound `W_p(wrappedCauchyMeasure m₁ γ, wrappedCauchyMeasure m₂ γ) ≤ dist m₁ m₂`. -/
theorem wassersteinEDist_wrappedCauchyMeasure_loc_le {p : ℝ} (hp : 1 ≤ p) (γ : ℝ≥0)
    (m₁ m₂ : AddCircle (2 * π)) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (TauCeti.Probability.wrappedCauchyMeasure m₁ γ)
      (TauCeti.Probability.wrappedCauchyMeasure m₂ γ)).toReal ≤ dist m₁ m₂ :=
  wassersteinEDist_loc_le_of_map_add_right hp
    (TauCeti.Probability.map_add_right_wrappedCauchyMeasure · γ) m₁ m₂

/-- Continuity of `m ↦ (W_p(wrappedCauchyMeasure m₀ γ, wrappedCauchyMeasure m γ)).toReal`. -/
theorem continuous_wassersteinEDist_wrappedCauchyMeasure_loc {p : ℝ} (hp : 1 ≤ p)
    (γ : ℝ≥0) (m₀ : AddCircle (2 * π)) :
    Continuous fun m : AddCircle (2 * π) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.wrappedCauchyMeasure m₀ γ)
        (TauCeti.Probability.wrappedCauchyMeasure m γ)).toReal :=
  continuous_wassersteinEDist_loc_of_le hp
    (wassersteinEDist_wrappedCauchyMeasure_loc_le hp γ) m₀

/-- Deterministic consistency of the `L^p` Wasserstein projection estimator for wrapped Cauchy. -/
theorem tendsto_wassersteinProjectionEstimator_wrappedCauchy
    {p : ℝ} (hp : 1 ≤ p) {γ : ℝ≥0}
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {m₀ : AddCircle (2 * π)} {mhat : ℕ → AddCircle (2 * π)}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (TauCeti.Probability.wrappedCauchyMeasure m₀ γ)).toReal) atTop (𝓝 0))
    (hmin : ∀ n m,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (TauCeti.Probability.wrappedCauchyMeasure (mhat n) γ)).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (TauCeti.Probability.wrappedCauchyMeasure m γ)).toReal) :
    Tendsto mhat atTop (𝓝 m₀) :=
  tendsto_wassersteinProjectionEstimator_of_compact hp
    (injective_wrappedCauchyMeasure_loc γ)
    (continuous_wassersteinEDist_wrappedCauchyMeasure_loc hp γ m₀) hconv hmin

/-- Almost-sure strong consistency of the `L^p` Wasserstein projection estimator for wrapped
Cauchy. -/
theorem tendsto_wassersteinProjectionEstimator_wrappedCauchy_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {γ : ℝ≥0}
    {Y : ℕ → Ω → AddCircle (2 * π)} {m₀ : AddCircle (2 * π)}
    (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.wrappedCauchyMeasure m₀ γ) P)
    {mhat : ℕ → Ω → AddCircle (2 * π)}
    (hmin : ∀ ω n m,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π)))
        (TauCeti.Probability.wrappedCauchyMeasure (mhat n ω) γ)).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π)))
        (TauCeti.Probability.wrappedCauchyMeasure m γ)).toReal) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mhat n ω) atTop (𝓝 m₀) :=
  tendsto_wassersteinProjectionEstimator_ae hp
    (injective_wrappedCauchyMeasure_loc γ)
    (continuous_wassersteinEDist_wrappedCauchyMeasure_loc hp γ m₀) hindep hY hmin

/-! ### Section 3.3 instantiation: sine-skewed von Mises location family -/

/-- Upper bound
`W_p(sineSkewedVonMisesMeasure m₁ κ lam, sineSkewedVonMisesMeasure m₂ κ lam) ≤ dist m₁ m₂`
for `1 ≤ p` and `lam ∈ [-1, 1]`. -/
theorem wassersteinEDist_sineSkewedVonMisesMeasure_loc_le {p κ lam : ℝ} (hp : 1 ≤ p)
    (hlam : lam ∈ Icc (-1) 1) (m₁ m₂ : AddCircle (2 * π)) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (sineSkewedVonMisesMeasure m₁ κ lam)
      (sineSkewedVonMisesMeasure m₂ κ lam)).toReal ≤ dist m₁ m₂ := by
  have : ∀ m, IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) :=
    fun m ↦ isProbabilityMeasure_sineSkewedVonMisesMeasure m κ hlam
  exact wassersteinEDist_loc_le_of_map_add_right (model := (sineSkewedVonMisesMeasure · κ lam)) hp
    (map_add_right_sineSkewedVonMisesMeasure · κ lam) m₁ m₂

/-- Continuity of
`m ↦ (W_p(sineSkewedVonMisesMeasure m₀ κ lam, sineSkewedVonMisesMeasure m κ lam)).toReal`
on `AddCircle (2 * π)`. -/
theorem continuous_wassersteinEDist_sineSkewedVonMisesMeasure_loc {p κ lam : ℝ} (hp : 1 ≤ p)
    (hlam : lam ∈ Icc (-1) 1) (m₀ : AddCircle (2 * π)) :
    Continuous fun m : AddCircle (2 * π) ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (sineSkewedVonMisesMeasure m₀ κ lam)
        (sineSkewedVonMisesMeasure m κ lam)).toReal := by
  have : ∀ m, IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) :=
    fun m ↦ isProbabilityMeasure_sineSkewedVonMisesMeasure m κ hlam
  exact continuous_wassersteinEDist_loc_of_le (model := (sineSkewedVonMisesMeasure · κ lam)) hp
    (wassersteinEDist_sineSkewedVonMisesMeasure_loc_le hp hlam) m₀

/-- Deterministic consistency of the `L^p` Wasserstein projection estimator for the sine-skewed
von Mises location model with known `κ > 0` and `lam ∈ [-1, 1]`. -/
theorem tendsto_wassersteinProjectionEstimator_sineSkewedVonMises
    {p κ lam : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ) (hlam : lam ∈ Icc (-1) 1)
    {qhat : ℕ → Measure (AddCircle (2 * π))} [∀ n, IsProbabilityMeasure (qhat n)]
    {m₀ : AddCircle (2 * π)} {mhat : ℕ → AddCircle (2 * π)}
    (hconv : Tendsto (fun n ↦
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (sineSkewedVonMisesMeasure m₀ κ lam)).toReal) atTop (𝓝 0))
    (hmin : ∀ n m,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (sineSkewedVonMisesMeasure (mhat n) κ lam)).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (qhat n)
        (sineSkewedVonMisesMeasure m κ lam)).toReal) :
    Tendsto mhat atTop (𝓝 m₀) := by
  have : ∀ m, IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) :=
    fun m ↦ isProbabilityMeasure_sineSkewedVonMisesMeasure m κ hlam
  exact tendsto_wassersteinProjectionEstimator_of_compact
    (model := (sineSkewedVonMisesMeasure · κ lam)) hp
    (injective_sineSkewedVonMisesMeasure_loc hκ hlam)
    (continuous_wassersteinEDist_sineSkewedVonMisesMeasure_loc hp hlam m₀) hconv hmin

/-- Almost-sure strong consistency of the `L^p` Wasserstein projection estimator for i.i.d.
observations drawn from a sine-skewed von Mises law (`κ > 0`, `lam ∈ [-1, 1]`). -/
theorem tendsto_wassersteinProjectionEstimator_sineSkewedVonMises_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p κ lam : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ) (hlam : lam ∈ Icc (-1) 1)
    {Y : ℕ → Ω → AddCircle (2 * π)} {m₀ : AddCircle (2 * π)}
    (hindep : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (sineSkewedVonMisesMeasure m₀ κ lam) P)
    {mhat : ℕ → Ω → AddCircle (2 * π)}
    (hmin : ∀ ω n m,
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π)))
        (sineSkewedVonMisesMeasure (mhat n ω) κ lam)).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n :
          Measure (AddCircle (2 * π)))
        (sineSkewedVonMisesMeasure m κ lam)).toReal) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ mhat n ω) atTop (𝓝 m₀) := by
  have : ∀ m, IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) :=
    fun m ↦ isProbabilityMeasure_sineSkewedVonMisesMeasure m κ hlam
  exact tendsto_wassersteinProjectionEstimator_ae
    (model := (sineSkewedVonMisesMeasure · κ lam)) hp
    (injective_sineSkewedVonMisesMeasure_loc hκ hlam)
    (continuous_wassersteinEDist_sineSkewedVonMisesMeasure_loc hp hlam m₀) hindep hY hmin

/-! ### Existence of Wasserstein projection estimators and non-vacuity witness -/

/-- Existence of an `L^p` Wasserstein projection estimator on any nonempty compact parameter
space with continuous Wasserstein objective `θ ↦ W_p(qhat, model θ)`. -/
theorem exists_isWassersteinProjectionEstimator_of_compact
    {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    (p : ℝ≥0∞) (qhat : Measure (AddCircle (2 * π)))
    (model : Θ → Measure (AddCircle (2 * π)))
    (hcont : Continuous (wassersteinProjectionObj p qhat model)) :
    ∃ θhat : Θ, IsWassersteinProjectionEstimator p qhat model θhat := by
  obtain ⟨θhat, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  exact ⟨θhat, (isWassersteinProjectionEstimator_def p qhat model θhat).mpr
    fun θ ↦ hmin (Set.mem_univ θ)⟩

private lemma continuous_wassersteinProjectionObj_loc_of_le {p : ℝ} (hp : 1 ≤ p)
    (qhat : Measure (AddCircle (2 * π))) [IsProbabilityMeasure qhat]
    {model : AddCircle (2 * π) → Measure (AddCircle (2 * π))}
    [∀ m, IsProbabilityMeasure (model m)]
    (hle : ∀ m₁ m₂, (TauCeti.wassersteinEDist (ENNReal.ofReal p) (model m₁) (model m₂)).toReal ≤
      dist m₁ m₂) :
    Continuous (wassersteinProjectionObj (ENNReal.ofReal p) qhat model) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun m₁ m₂ ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, wassersteinProjectionObj_def,
    wassersteinProjectionObj_def,
    TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) qhat (model m₁),
    TauCeti.wassersteinEDist_comm measurable_edist (ENNReal.ofReal p) qhat (model m₂)]
  exact (abs_wassersteinEDist_sub_le_left hp (model m₁) (model m₂) qhat).trans (hle m₁ m₂)

/-- Existence of an `L^p` Wasserstein projection estimator (`p ≥ 1`) for the von Mises location
family (`κ ≥ 0`) and any circular probability measure `qhat`. -/
theorem exists_isWassersteinProjectionEstimator_vonMises
    {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 ≤ κ)
    (qhat : Measure (AddCircle (2 * π))) [IsProbabilityMeasure qhat] :
    ∃ mhat : AddCircle (2 * π),
      IsWassersteinProjectionEstimator (ENNReal.ofReal p) qhat
        (TauCeti.Probability.vonMisesMeasure · κ) mhat := by
  have : ∀ m, IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m κ) :=
    fun m ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ
  exact exists_isWassersteinProjectionEstimator_of_compact (ENNReal.ofReal p) qhat _
    (continuous_wassersteinProjectionObj_loc_of_le hp qhat
      (wassersteinEDist_vonMisesMeasure_loc_le hp hκ))

/-- Existence of an `L^p` Wasserstein projection estimator (`p ≥ 1`) for the wrapped Cauchy
location family and any circular probability measure `qhat`. -/
theorem exists_isWassersteinProjectionEstimator_wrappedCauchy
    {p : ℝ} (hp : 1 ≤ p) (γ : ℝ≥0)
    (qhat : Measure (AddCircle (2 * π))) [IsProbabilityMeasure qhat] :
    ∃ mhat : AddCircle (2 * π),
      IsWassersteinProjectionEstimator (ENNReal.ofReal p) qhat
        (TauCeti.Probability.wrappedCauchyMeasure · γ) mhat :=
  exists_isWassersteinProjectionEstimator_of_compact (ENNReal.ofReal p) qhat _
    (continuous_wassersteinProjectionObj_loc_of_le hp qhat
      (wassersteinEDist_wrappedCauchyMeasure_loc_le hp γ))

/-- Existence of an `L^p` Wasserstein projection estimator (`p ≥ 1`) for the sine-skewed von Mises
location family (`lam ∈ [-1, 1]`) and any circular probability measure `qhat`. -/
theorem exists_isWassersteinProjectionEstimator_sineSkewedVonMises
    {p κ lam : ℝ} (hp : 1 ≤ p) (hlam : lam ∈ Icc (-1) 1)
    (qhat : Measure (AddCircle (2 * π))) [IsProbabilityMeasure qhat] :
    ∃ mhat : AddCircle (2 * π),
      IsWassersteinProjectionEstimator (ENNReal.ofReal p) qhat
        (sineSkewedVonMisesMeasure · κ lam) mhat := by
  have : ∀ m, IsProbabilityMeasure (sineSkewedVonMisesMeasure m κ lam) :=
    fun m ↦ isProbabilityMeasure_sineSkewedVonMisesMeasure m κ hlam
  exact exists_isWassersteinProjectionEstimator_of_compact (ENNReal.ofReal p) qhat _
    (continuous_wassersteinProjectionObj_loc_of_le hp qhat
      (wassersteinEDist_sineSkewedVonMisesMeasure_loc_le hp hlam))

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1.** On the product
probability space `Ω = ℕ → AddCircle (2 * π)` equipped with i.i.d. `vonMisesMeasure 0 1`
marginals and `p = 2`, there exists a sequence of `L^2` Wasserstein projection estimators `mhat`
satisfying `IsWassersteinProjectionEstimator` pointwise together with both convergence in
probability (via van der Vaart Theorem 5.7) and almost-sure strong consistency to `0`. -/
theorem exists_consistent_wassersteinProjectionEstimator_vonMises :
    let μ₀ : Measure (AddCircle (2 * π)) := TauCeti.Probability.vonMisesMeasure 0 1
    let P : Measure (ℕ → AddCircle (2 * π)) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    ∃ mhat : ℕ → (ℕ → AddCircle (2 * π)) → AddCircle (2 * π),
      (∀ ω n, IsWassersteinProjectionEstimator (ENNReal.ofReal 2)
        (circularEmpiricalMeasureSeq ω n)
        (TauCeti.Probability.vonMisesMeasure · 1) (mhat n ω)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ dist (mhat n ω) 0}) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ mhat n ω) atTop (𝓝 0)) := by
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hκ : (0 : ℝ) < 1 := zero_lt_one
  have : ∀ m, IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure m 1) :=
    fun m ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure m hκ.le
  let μ₀ : Measure (AddCircle (2 * π)) := TauCeti.Probability.vonMisesMeasure 0 1
  let P : Measure (ℕ → AddCircle (2 * π)) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let mhat : ℕ → (ℕ → AddCircle (2 * π)) → AddCircle (2 * π) := fun n ω ↦
    Classical.choose (exists_isWassersteinProjectionEstimator_vonMises h12 hκ.le
      (circularEmpiricalMeasureSeq ω n))
  have hmhat : ∀ ω n, IsWassersteinProjectionEstimator (ENNReal.ofReal 2)
      (circularEmpiricalMeasureSeq ω n)
      (TauCeti.Probability.vonMisesMeasure · 1) (mhat n ω) := fun ω n ↦
    Classical.choose_spec (exists_isWassersteinProjectionEstimator_vonMises h12 hκ.le
      (circularEmpiricalMeasureSeq ω n))
  have hindep : iIndepFun (fun i (ω : ℕ → AddCircle (2 * π)) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : AddCircle (2 * π)) ↦ x)
      (fun _ ↦ measurable_id)
  have hY_meas : ∀ i : ℕ, Measurable (fun ω : ℕ → AddCircle (2 * π) ↦ ω i) :=
    fun i ↦ measurable_pi_apply i
  have hY_law : ∀ i : ℕ, HasLaw (fun ω : ℕ → AddCircle (2 * π) ↦ ω i) μ₀ P := fun i ↦
    ⟨(hY_meas i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ₀) i⟩
  refine ⟨mhat, hmhat, ?_, ?_⟩
  · intro ε hε
    exact tendsto_measureReal_dist_ge_of_isWassersteinProjectionEstimator h12
      (injective_vonMisesMeasure_loc hκ)
      (continuous_wassersteinEDist_vonMisesMeasure_loc h12 hκ.le 0)
      hindep hY_meas hY_law hmhat hε
  · exact tendsto_wassersteinProjectionEstimator_ae_of_isEstimator h12
      (injective_vonMisesMeasure_loc hκ)
      (continuous_wassersteinEDist_vonMisesMeasure_loc h12 hκ.le 0)
      hindep hY_law hmhat

end Papers.arxiv_2510_18367
