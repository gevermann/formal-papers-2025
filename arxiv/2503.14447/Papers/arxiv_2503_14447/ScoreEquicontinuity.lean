module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. Felipe, M. Jaenada, P. Miranda, L. Pardo, "Robust tests for log-logistic models based on
minimum density power divergence estimators", arXiv:2503.14447 (v1),
https://arxiv.org/abs/2503.14447. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2503_14447.MDPDEConsistency
public import Papers.arxiv_2503_14447.ScoreAsymptotics

import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Probability.StrongLaw

/-!
# Local Stochastic Equicontinuity and Measurable Guarded Score Helpers

This module proves local stochastic equicontinuity of the log-logistic DPD score process
(`tendsto_dpdScoreAvgVec_equicontinuity`), along with Borel-measurability and probability-limit
bridges reused by the joint, univariate, and composite-null restricted MDPDE asymptotic modules.

## Main declarations

- **Probability & weak-convergence helpers**:
  `tendsto_measureReal_of_aemeasurable_ae_tendsto`, `tendsto_measureReal_le_union_ae`,
  `tendsto_measureReal_of_ae_eventually_eq_zero`, `tendstoInDistribution_congr_law`,
  `aemeasurable_guarded_score_vec`.
- **Local stochastic equicontinuity**: `tendsto_dpdScoreAvgVec_equicontinuity`.

## Source correspondence

* `TestWaldLL.tex` (`arXiv:2503.14447v1`, Section `\label{sec:2}`,
  lines 207–225): empirical score stochastic equicontinuity underlying the MDPDE and RMDPDE
  Bahadur representations.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_14447

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix NNReal

/-! ### 1. Probability-Limit and Guarded-Score Measurability Helpers -/

private lemma avg_score_eq_llScoreVec (τ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (X : Fin n → ℝ) :
    dpdScoreAvgVec τ (θ 0) (θ 1) X = (n : ℝ)⁻¹ • ∑ i : Fin n, llScoreVec τ θ (X i) := by
  ext j; fin_cases j <;>
    simp [dpdScoreAvgVec_def, dpdScoreAvgAlpha_def, dpdScoreAvgBeta_def, dpdScoreAlpha_def,
      dpdScoreBeta_def, llScoreVec_def, llRawScoreAlpha_def, llRawScoreBeta_def]

/-- Probability convergence of `P.real {ω | δ ≤ |Y n ω - c|}` from almost-sure convergence of
a.e.-measurable real-valued random variables. -/
theorem tendsto_measureReal_of_aemeasurable_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {c : ℝ}
    (hmeas : ∀ n, AEMeasurable (Y n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 c)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ |Y n ω - c|}) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    tendsto_measureReal_norm_sub_ge_of_ae_tendsto hmeas hae hδ

/-- Sandwiching `P.real (E n) → 0` via `E n ∩ G ⊆ B n` on a full-measure event `G`. -/
theorem tendsto_measureReal_le_union_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E B : ℕ → Set Ω} {G : Set Ω}
    (hG : P Gᶜ = 0)
    (hsub : ∀ᶠ n : ℕ in atTop, E n ∩ G ⊆ B n)
    (hB : Tendsto (fun n ↦ P.real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hsub.mono fun n hn ↦ ?_) hB
  have hcov : E n ⊆ B n ∪ Gᶜ := fun ω hω ↦ by
    by_cases hωG : ω ∈ G
    · exact Or.inl (hn ⟨hω, hωG⟩)
    · exact Or.inr hωG
  have hGc : P.real Gᶜ = 0 := by simp [Measure.real, hG]
  calc P.real (E n) ≤ P.real (B n ∪ Gᶜ) := measureReal_mono hcov
    _ ≤ P.real (B n) + P.real Gᶜ := measureReal_union_le _ _
    _ = P.real (B n) := by rw [hGc, add_zero]

/-- If `Y n ω = 0` eventually a.e., then `P.real {ω | ε ≤ ‖Y n ω‖} → 0`. -/
theorem tendsto_measureReal_of_ae_eventually_eq_zero {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} (hmeas : ∀ n, AEMeasurable (Y n) P)
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ ‖Y n ω‖}) atTop (𝓝 0) := by
  have hae0 : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ hn ↦ hn.symm)
  simpa using tendsto_measureReal_norm_sub_ge_of_ae_tendsto hmeas hae0 hε

/-- Transfer `TendstoInDistribution` across equal target pushforward laws. -/
theorem tendstoInDistribution_congr_law {Ω Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Y : ℕ → Ω → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E}
    (h : TendstoInDistribution Y atTop Z₁ (fun _ ↦ P) P₁)
    (h₁ : AEMeasurable Z₁ P₁) (h₂ : AEMeasurable Z₂ P₂) (heq : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution Y atTop Z₂ (fun _ ↦ P) P₂ :=
  (ProbabilityTheory.tendstoInDistribution_congr_target_law h₁ h₂ heq).mp h

/-- Borel measurability of the domain-guarded scaled empirical score vector. -/
theorem aemeasurable_guarded_score_vec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₀ β₀ τ : ℝ} (hτ : 0 ≤ τ) {r₀ : ℝ}
    (hBdom : ∀ θ ∈ Metric.closedBall (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀,
      0 < θ 0 ∧ 0 < θ 1 ∧ dpdMomentCondition (θ 1) τ ∧ 0 < β₀ + τ * (θ 1 - 1))
    {n : ℕ} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : Ω → EuclideanSpace ℝ (Fin 2)} (hθ_meas : AEMeasurable θ_hat P) :
    AEMeasurable (fun ω ↦
      Set.indicator {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) |
          p.1 ∈ Metric.ball (!₂[α₀, β₀] : EuclideanSpace ℝ (Fin 2)) r₀ ∧ ∀ i : Fin n, 0 < p.2 i}
        (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
        (θ_hat ω, fun i : Fin n ↦ X (i : ℕ) ω)) P := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  let S : Set (EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ)) :=
    {p | p.1 ∈ Metric.ball θ₀ r₀ ∧ ∀ i : Fin n, 0 < p.2 i}
  have hS_open : IsOpen S := by
    have hS_eq : S = (Prod.fst ⁻¹' Metric.ball θ₀ r₀) ∩
        ⋂ i : Fin n, {p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) | 0 < p.2 i} := by
      ext p; simp [S]
    rw [hS_eq]
    exact (Metric.isOpen_ball.preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd))
  have hF_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
      √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2) S := by
    intro p hp
    have hdom := hBdom p.1 (Metric.ball_subset_closedBall hp.1)
    have hxi : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
        xiVec τ (q.1 0) (q.1 1)) p := by
      have hpair_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          (q.1 0, q.1 1)) :=
        ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).prodMk
          ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
      have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ dpdMomentCondition q.2 τ} := by
        have heq : {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ dpdMomentCondition q.2 τ} =
            {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ 0 < q.2 + τ * (q.2 - 1)} := by
          ext q; simp only [mem_ofPred_eq, dpdMomentCondition_iff]
          refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩⟩
          · have : q.2 * (1 + τ - τ / q.2) = q.2 + τ * (q.2 - 1) := by field_simp [h2.ne']; ring
            linarith [mul_pos h2 h3]
          · have : (q.2 + τ * (q.2 - 1)) / q.2 = 1 + τ - τ / q.2 := by field_simp [h2.ne']; ring
            linarith [div_pos h3 h2]
        rw [heq]
        exact (isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_const
              (continuous_snd.add (continuous_const.mul (continuous_snd.sub continuous_const)))))
      have hmem_open : (p.1 0, p.1 1) ∈
          {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ dpdMomentCondition q.2 τ} :=
        ⟨hdom.1, hdom.2.1, hdom.2.2.1⟩
      have hcont_at : ContinuousAt (fun q : ℝ × ℝ ↦ xiVec τ q.1 q.2) (p.1 0, p.1 1) :=
        (continuousOn_xiVec hτ).continuousAt (hopen.mem_nhds hmem_open)
      exact hcont_at.comp (f := fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦ (q.1 0, q.1 1))
        hpair_cont.continuousAt
    have hraw_item : ∀ i : Fin n, ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
        !₂[llRawScoreAlpha τ (q.1 0) (q.1 1) (q.2 i),
          llRawScoreBeta τ (q.1 0) (q.1 1) (q.2 i)]) p := fun i ↦ by
      have ha : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦ q.1 0) p :=
        ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).continuousAt
      have hb : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦ q.1 1) p :=
        ((PiLp.continuous_apply 2 _ 1).comp continuous_fst).continuousAt
      have hx : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦ q.2 i) p :=
        ((continuous_apply i).comp continuous_snd).continuousAt
      have hxi_pos : 0 < p.2 i := hp.2 i
      have hxb := hx.rpow hb (Or.inl hxi_pos.ne')
      have hab := ha.rpow hb (Or.inl hdom.1.ne')
      have hsum_pos : 0 < (p.2 i) ^ (p.1 1) + (p.1 0) ^ (p.1 1) := by
        have := Real.rpow_pos_of_pos hxi_pos (p.1 1)
        have := Real.rpow_pos_of_pos hdom.1 (p.1 1); positivity
      have hpdf_eq : (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          TauCeti.Probability.logLogisticPDFReal (q.1 0) (q.1 1) (q.2 i)) =ᶠ[𝓝 p]
          fun q ↦ (q.1 1 / q.1 0) * (q.2 i / q.1 0) ^ (q.1 1 - 1) /
            (1 + (q.2 i / q.1 0) ^ (q.1 1)) ^ 2 := by
        filter_upwards [hS_open.mem_nhds hp] with q hq
        have hqdom := hBdom q.1 (Metric.ball_subset_closedBall hq.1)
        exact TauCeti.Probability.logLogisticPDFReal_of_pos hqdom.1 hqdom.2.1 (hq.2 i)
      have hpdf_cont : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          TauCeti.Probability.logLogisticPDFReal (q.1 0) (q.1 1) (q.2 i)) p := by
        refine ContinuousAt.congr ?_ hpdf_eq.symm
        have hxa := hx.div ha hdom.1.ne'
        have hxa_pos : 0 < p.2 i / p.1 0 := div_pos hxi_pos hdom.1
        have hden_pos : 0 < 1 + (p.2 i / p.1 0) ^ (p.1 1) := by
          have := Real.rpow_pos_of_pos hxa_pos (p.1 1); positivity
        exact ((hb.div ha hdom.1.ne').mul
          (hxa.rpow (hb.sub continuousAt_const) (Or.inl hxa_pos.ne'))).div
          ((continuousAt_const.add (hxa.rpow hb (Or.inl hxa_pos.ne'))).pow 2)
          (pow_pos hden_pos 2).ne'
      have hpdf_pow : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          (TauCeti.Probability.logLogisticPDFReal (q.1 0) (q.1 1) (q.2 i)) ^ τ) p :=
        hpdf_cont.rpow_const
          (Or.inl (TauCeti.Probability.logLogisticPDFReal_pos hdom.1 hdom.2.1 hxi_pos).ne')
      have hdA : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          logPdfDerivAlpha (q.1 0) (q.1 1) (q.2 i)) p := by
        simp only [logPdfDerivAlpha_def]
        exact (hb.mul (hxb.sub hab)).div (ha.mul (hxb.add hab)) (mul_pos hdom.1 hsum_pos).ne'
      have hdB : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          logPdfDerivBeta (q.1 0) (q.1 1) (q.2 i)) p := by
        simp only [logPdfDerivBeta_def]
        have hsum_pos' : 0 < (p.1 0) ^ (p.1 1) + (p.2 i) ^ (p.1 1) := by linarith
        exact (((hx.div ha hdom.1.ne').log (div_pos hxi_pos hdom.1).ne').mul (hab.sub hxb)).div
          (hab.add hxb) hsum_pos'.ne' |>.add (continuousAt_const.div hb hdom.2.1.ne')
      have hpi : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          ![llRawScoreAlpha τ (q.1 0) (q.1 1) (q.2 i),
            llRawScoreBeta τ (q.1 0) (q.1 1) (q.2 i)]) p :=
        continuousAt_pi.2 fun j ↦ by
          fin_cases j
          · simp only [llRawScoreAlpha_def]; exact hdA.mul hpdf_pow
          · simp only [llRawScoreBeta_def]; exact hdB.mul hpdf_pow
      simpa only [Function.comp_def] using
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp hpi
    have htot : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (!₂[llRawScoreAlpha τ (q.1 0) (q.1 1) (q.2 i),
            llRawScoreBeta τ (q.1 0) (q.1 1) (q.2 i)] - xiVec τ (q.1 0) (q.1 1)))) p := by
      have hsum : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
          ∑ i : Fin n, (!₂[llRawScoreAlpha τ (q.1 0) (q.1 1) (q.2 i),
            llRawScoreBeta τ (q.1 0) (q.1 1) (q.2 i)] - xiVec τ (q.1 0) (q.1 1))) p := by
        classical
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa using continuousAt_const
        | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact ((hraw_item a).sub hxi).add ih
      exact (hsum.const_smul (n : ℝ)⁻¹).const_smul (√(n : ℝ))
    have heq : (fun q : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) ↦
        √(n : ℝ) • dpdScoreAvgVec τ (q.1 0) (q.1 1) q.2) =
        fun q ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          (!₂[llRawScoreAlpha τ (q.1 0) (q.1 1) (q.2 i),
            llRawScoreBeta τ (q.1 0) (q.1 1) (q.2 i)] - xiVec τ (q.1 0) (q.1 1))) := by
      funext q; rw [avg_score_eq_llScoreVec]; congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext j; fin_cases j <;> simp [llScoreVec_def, xiVec_def]
    rw [heq]; exact htot.continuousWithinAt
  let Gfn : EuclideanSpace ℝ (Fin 2) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin 2) :=
    S.indicator (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2)
  have hG_meas : Measurable Gfn := by
    classical
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : Gfn ⁻¹' U = (S ∩ (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2) ⁻¹' U) ∪
        (if (0 : EuclideanSpace ℝ (Fin 2)) ∈ U then Sᶜ else ∅) := by
      ext p; by_cases hp : p ∈ S
      · simp [Gfn, hp]
      · by_cases h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U <;> simp [Gfn, hp, h0]
    rw [hpre]
    have h1 : IsOpen (S ∩ (fun p ↦ √(n : ℝ) • dpdScoreAvgVec τ (p.1 0) (p.1 1) p.2) ⁻¹' U) := by
      rw [continuousOn_open_iff hS_open] at hF_cont
      exact hF_cont U hU
    refine h1.measurableSet.union ?_
    split_ifs
    · exact hS_open.measurableSet.compl
    · exact MeasurableSet.empty
  have hpair_meas : AEMeasurable (fun ω ↦ (θ_hat ω, fun i : Fin n ↦ X (i : ℕ) ω)) P :=
    hθ_meas.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hX (i : ℕ)).aemeasurable)
  exact hG_meas.comp_aemeasurable hpair_meas

/-! ### 2. Local Stochastic Equicontinuity of the Log-Logistic DPD Score Process -/

/-- **Local Stochastic Equicontinuity of the Log-Logistic DPD Score Process**:
for i.i.d. observations `X k ~ logLogisticMeasure α₀ β₀` and any consistent estimator sequence
`θ_hat n →_P !₂[α₀, β₀]` (unconstrained MDPDE or composite-null RMDPDE), the empirical process
remainder `‖(U_{n,τ}(θ_hat_n) - Ψ_τ(θ_hat_n)) - (U_{n,τ}(θ₀) - Ψ_τ(θ₀))‖` is
`o_P(n^{-1/2} + ‖θ_hat_n - θ₀‖)`. -/
theorem tendsto_dpdScoreAvgVec_equicontinuity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₀ β₀ τ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hτ : 0 ≤ τ) (hmom : dpdMomentCondition β₀ τ)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (TauCeti.Probability.logLogisticMeasure α₀ β₀) P)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hθ_cons : ∀ ε > 0, Tendsto
      (fun n ↦ P.real {ω | ε ≤ ‖θ_hat n ω - !₂[α₀, β₀]‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - !₂[α₀, β₀]‖) ≤
      ‖(dpdScoreAvgVec τ (θ_hat n ω 0) (θ_hat n ω 1) (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ (θ_hat n ω)) -
        (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) -
          llPopScore τ α₀ β₀ !₂[α₀, β₀])‖}) atTop (𝓝 0) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[α₀, β₀]
  let μ₀ := TauCeti.Probability.logLogisticMeasure α₀ β₀
  obtain ⟨r₀, hr₀, _, env₁, _, _, _, _, _, _, henv₁_meas, henv₁_nn, henv₁_int,
    hmat_meas, hscore_diff, hscore_bd, hscore_lip, _, hpop_fderiv, hpop_cont, _⟩ :=
    exists_ball_logLogistic_regularity hα₀ hβ₀ hτ hmom
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall θ₀ r₀
  have hθ₀B : θ₀ ∈ B := Metric.mem_closedBall_self hr₀.le
  let E_env : ℝ := ∫ x, env₁ x ∂μ₀
  have hE_nn : 0 ≤ E_env := integral_nonneg henv₁_nn
  obtain ⟨δ₁, hδ₁, hpop_close⟩ :=
    (Metric.continuousOn_iff.mp hpop_cont) θ₀ hθ₀B (ε / 4) (by positivity)
  let δ : ℝ := min (min r₀ (δ₁ / 2)) (ε / (4 * (E_env + 2)))
  have hδ_pos : 0 < δ := lt_min (lt_min hr₀ (half_pos hδ₁)) (div_pos hε (by positivity))
  have hδ_le_r₀ : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_δ₁ : δ < δ₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)
  have hpair : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := fun i j hij ↦ hindep.indepFun hij
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ (hX k).identDistrib (hX 0)
  let envAvg : ℕ → Ω → ℝ := fun n ω ↦ (∑ k ∈ Finset.range n, env₁ (X k ω)) / (n : ℝ)
  let matAvg : Fin 2 → Fin 2 → ℕ → Ω → ℝ := fun i j n ω ↦
    (∑ k ∈ Finset.range n, llScoreDerivMat τ θ₀ (X k ω) i j) / (n : ℝ)
  have hSLLN_env : ∀ᵐ ω ∂P, Tendsto (fun n ↦ envAvg n ω) atTop (𝓝 E_env) := by
    have hE_eq : P[fun ω ↦ env₁ (X 0 ω)] = E_env := by
      rw [← Function.comp_def env₁ (X 0), (hX 0).integral_comp henv₁_meas.aestronglyMeasurable]
    rw [← hE_eq]
    exact strong_law_ae_real (fun k ω ↦ env₁ (X k ω)) ((hX 0).integrable_comp henv₁_int)
      (fun i j hij ↦ (hpair hij).comp henv₁_meas henv₁_meas)
      (fun k ↦ (hident k).comp henv₁_meas)
  have hmat_int : ∀ i j : Fin 2, Integrable (fun x ↦ llScoreDerivMat τ θ₀ x i j) μ₀ := fun i j ↦
    henv₁_int.mono' (hmat_meas θ₀ hθ₀B i j).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      have hbd := hscore_bd θ₀ hθ₀B x
      rw [llScoreDeriv_def] at hbd
      exact (abs_entry_le_norm_toEuclideanCLM _ i j).trans hbd)
  have hSLLN_mat : ∀ i j : Fin 2, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ matAvg i j n ω) atTop (𝓝 (llPopScoreDerivMat τ α₀ β₀ θ₀ i j)) := fun i j ↦ by
    have hE_eq : P[fun ω ↦ llScoreDerivMat τ θ₀ (X 0 ω) i j] =
        llPopScoreDerivMat τ α₀ β₀ θ₀ i j := by
      rw [← Function.comp_def (fun x ↦ llScoreDerivMat τ θ₀ x i j) (X 0),
        (hX 0).integral_comp (hmat_meas θ₀ hθ₀B i j).aestronglyMeasurable, llPopScoreDerivMat_def]
    rw [← hE_eq]
    exact strong_law_ae_real (fun k ω ↦ llScoreDerivMat τ θ₀ (X k ω) i j)
      ((hX 0).integrable_comp (hmat_int i j))
      (fun k₁ k₂ hne ↦ (hpair hne).comp (hmat_meas θ₀ hθ₀B i j) (hmat_meas θ₀ hθ₀B i j))
      (fun k ↦ (hident k).comp (hmat_meas θ₀ hθ₀B i j))
  have henvAvg_meas : ∀ n, AEMeasurable (envAvg n) P := fun n ↦ by
    dsimp only [envAvg]
    exact ((Finset.aemeasurable_sum (Finset.range n) fun k _ ↦
      henv₁_meas.comp_aemeasurable (hX k).aemeasurable).congr
      (ae_of_all _ fun ω ↦ Finset.sum_apply ω _ _)).div_const _
  have hmatAvg_meas : ∀ i j n, AEMeasurable (matAvg i j n) P := fun i j n ↦ by
    dsimp only [matAvg]
    exact ((Finset.aemeasurable_sum (Finset.range n) fun k _ ↦
      (hmat_meas θ₀ hθ₀B i j).comp_aemeasurable (hX k).aemeasurable).congr
      (ae_of_all _ fun ω ↦ Finset.sum_apply ω _ _)).div_const _
  have hBenv : Tendsto (fun n ↦ P.real {ω | (1 : ℝ) ≤ |envAvg n ω - E_env|}) atTop (𝓝 0) :=
    tendsto_measureReal_of_aemeasurable_ae_tendsto henvAvg_meas hSLLN_env zero_lt_one
  have hBmat : ∀ i j : Fin 2, Tendsto
      (fun n ↦ P.real {ω | ε / 8 ≤ |matAvg i j n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ i j|})
      atTop (𝓝 0) := fun i j ↦
    tendsto_measureReal_of_aemeasurable_ae_tendsto (hmatAvg_meas i j) (hSLLN_mat i j)
      (by positivity)
  have hBmat_all : Tendsto (fun n ↦ P.real
      ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
       {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|} ∪
       {ω | ε / 8 ≤ |matAvg 1 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0|} ∪
       {ω | ε / 8 ≤ |matAvg 1 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 1|})) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using (((hBmat 0 0).add (hBmat 0 1)).add (hBmat 1 0)).add (hBmat 1 1))
    have hle1 : P.real
        ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
         {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|} ∪
         {ω | ε / 8 ≤ |matAvg 1 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0|} ∪
         {ω | ε / 8 ≤ |matAvg 1 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 1|}) ≤
        P.real
          ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
           {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|} ∪
           {ω | ε / 8 ≤ |matAvg 1 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0|}) +
          P.real {ω | ε / 8 ≤ |matAvg 1 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 1|} :=
      measureReal_union_le _ _
    have hle2 : P.real
        ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
         {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|} ∪
         {ω | ε / 8 ≤ |matAvg 1 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0|}) ≤
        P.real
          ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
           {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|}) +
          P.real {ω | ε / 8 ≤ |matAvg 1 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0|} :=
      measureReal_union_le _ _
    have hle3 : P.real
        ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
         {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|}) ≤
        P.real {ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} +
          P.real {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|} :=
      measureReal_union_le _ _
    linarith
  let G : Set Ω := {ω | ∀ k : ℕ, 0 < X k ω}
  have hGc : P Gᶜ = 0 := ae_iff.mp (ae_all_pos_of_hasLaw_logLogistic hX)
  refine tendsto_measureReal_le_union_ae hGc (B := fun n ↦
      {ω | δ ≤ ‖θ_hat n ω - θ₀‖} ∪ {ω | (1 : ℝ) ≤ |envAvg n ω - E_env|} ∪
      ({ω | ε / 8 ≤ |matAvg 0 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 0|} ∪
       {ω | ε / 8 ≤ |matAvg 0 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 0 1|} ∪
       {ω | ε / 8 ≤ |matAvg 1 0 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 0|} ∪
       {ω | ε / 8 ≤ |matAvg 1 1 n ω - llPopScoreDerivMat τ α₀ β₀ θ₀ 1 1|})) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn_pos ω ⟨hω_ge, hpos⟩
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨⟨hclose, henv_lt⟩, ⟨⟨⟨hm00, hm01⟩, hm10⟩, hm11⟩⟩ := hnot
    have henv_bd : (n : ℝ)⁻¹ * ∑ k : Fin n, env₁ (X (k : ℕ) ω) ≤ E_env + 1 := by
      have h1 : envAvg n ω - E_env < 1 := (abs_lt.mp henv_lt).2
      dsimp only [envAvg] at h1
      rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ env₁ (X k ω)), ← div_eq_inv_mul]; linarith
    have hmat_bd : ∀ i j : Fin 2,
        |(n : ℝ)⁻¹ * ∑ k : Fin n, llScoreDerivMat τ θ₀ (X (k : ℕ) ω) i j -
          llPopScoreDerivMat τ α₀ β₀ θ₀ i j| ≤ ε / 8 := fun i j ↦ by
      dsimp only [matAvg] at hm00 hm01 hm10 hm11
      rw [Fin.sum_univ_eq_sum_range (f := fun k ↦ llScoreDerivMat τ θ₀ (X k ω) i j),
        ← div_eq_inv_mul]
      fin_cases i <;> fin_cases j
      · exact hm00.le
      · exact hm01.le
      · exact hm10.le
      · exact hm11.le
    let θ := θ_hat n ω
    let Ballδ := Metric.closedBall θ₀ δ
    have hBallδ_sub : Ballδ ⊆ B := Metric.closedBall_subset_closedBall hδ_le_r₀
    have hθ_mem : θ ∈ Ballδ := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hclose.le
    have hθ₀_mem : θ₀ ∈ Ballδ := Metric.mem_closedBall_self hδ_pos.le
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦
      (n : ℝ)⁻¹ • (∑ k : Fin n, llScoreVec τ p (X (k : ℕ) ω)) - llPopScore τ α₀ β₀ p
    let g' : EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun p ↦
      (n : ℝ)⁻¹ • (∑ k : Fin n, llScoreDeriv τ p (X (k : ℕ) ω)) - llPopScoreDeriv τ α₀ β₀ p
    have hg_deriv : ∀ p ∈ Ballδ, HasFDerivWithinAt g (g' p) Ballδ p := fun p hp ↦ by
      have hsum : HasFDerivAt (fun q ↦ ∑ k : Fin n, llScoreVec τ q (X (k : ℕ) ω))
          (∑ k : Fin n, llScoreDeriv τ p (X (k : ℕ) ω)) p :=
        HasFDerivAt.fun_sum fun k _ ↦ hscore_diff p (hBallδ_sub hp) (X (k : ℕ) ω) (hpos _)
      exact ((hsum.const_smul (n : ℝ)⁻¹).sub (hpop_fderiv p (hBallδ_sub hp))).hasFDerivWithinAt
    have hg'_bd : ∀ p ∈ Ballδ, ‖g' p‖ ≤ (3 / 4) * ε := fun p hp ↦ by
      let A_emp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (n : ℝ)⁻¹ • ∑ k : Fin n, llScoreDeriv τ θ₀ (X (k : ℕ) ω)
      let D_p := (n : ℝ)⁻¹ • ∑ k : Fin n,
        (llScoreDeriv τ p (X (k : ℕ) ω) - llScoreDeriv τ θ₀ (X (k : ℕ) ω))
      have hsplit : g' p = D_p + (A_emp - llPopScoreDeriv τ α₀ β₀ θ₀) +
          (llPopScoreDeriv τ α₀ β₀ θ₀ - llPopScoreDeriv τ α₀ β₀ p) := by
        dsimp only [g', A_emp, D_p]
        rw [Finset.sum_sub_distrib, smul_sub]
        abel
      have h1 : ‖D_p‖ ≤ ε / 4 := by
        have hinv_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
        have hsum_bd : ‖∑ k : Fin n,
            (llScoreDeriv τ p (X (k : ℕ) ω) - llScoreDeriv τ θ₀ (X (k : ℕ) ω))‖ ≤
            (∑ k : Fin n, env₁ (X (k : ℕ) ω)) * δ := by
          calc _ ≤ ∑ k : Fin n,
                ‖llScoreDeriv τ p (X (k : ℕ) ω) - llScoreDeriv τ θ₀ (X (k : ℕ) ω)‖ :=
              norm_sum_le _ _
            _ ≤ ∑ k : Fin n, env₁ (X (k : ℕ) ω) * δ := Finset.sum_le_sum fun k _ ↦
              (hscore_lip p (hBallδ_sub hp) θ₀ hθ₀B (X (k : ℕ) ω)).trans
                (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hp) (henv₁_nn _))
            _ = (∑ k : Fin n, env₁ (X (k : ℕ) ω)) * δ := (Finset.sum_mul _ _ _).symm
        have hδ_bd : δ ≤ ε / (4 * (E_env + 2)) := min_le_right _ _
        have hnorm_dp : ‖D_p‖ = (n : ℝ)⁻¹ * ‖∑ k : Fin n,
            (llScoreDeriv τ p (X (k : ℕ) ω) - llScoreDeriv τ θ₀ (X (k : ℕ) ω))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hinv_nn]
        calc ‖D_p‖ = (n : ℝ)⁻¹ * ‖∑ k : Fin n,
              (llScoreDeriv τ p (X (k : ℕ) ω) - llScoreDeriv τ θ₀ (X (k : ℕ) ω))‖ := hnorm_dp
          _ ≤ (n : ℝ)⁻¹ * ((∑ k : Fin n, env₁ (X (k : ℕ) ω)) * δ) :=
            mul_le_mul_of_nonneg_left hsum_bd hinv_nn
          _ = ((n : ℝ)⁻¹ * ∑ k : Fin n, env₁ (X (k : ℕ) ω)) * δ := by ring
          _ ≤ (E_env + 1) * (ε / (4 * (E_env + 2))) :=
            mul_le_mul henv_bd hδ_bd hδ_pos.le (by positivity)
          _ ≤ (E_env + 2) * (ε / (4 * (E_env + 2))) := by gcongr; linarith
          _ = ε / 4 := by field_simp [show E_env + 2 ≠ 0 by positivity]
      have h2 : ‖A_emp - llPopScoreDeriv τ α₀ β₀ θ₀‖ ≤ ε / 4 := by
        let M_diff : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.of (fun i j ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, llScoreDerivMat τ θ₀ (X (k : ℕ) ω) i j) -
            llPopScoreDerivMat τ α₀ β₀ θ₀
        have heq_clm : A_emp - llPopScoreDeriv τ α₀ β₀ θ₀ =
            Matrix.toEuclideanCLM (𝕜 := ℝ) M_diff := by
          ext v i
          simp only [A_emp, llPopScoreDeriv_def, llScoreDeriv_def, M_diff,
            FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
            Matrix.toEuclideanCLM_apply_apply, Matrix.sub_apply, Matrix.of_apply,
            FunLike.coe_sum, Finset.sum_apply]
          have hsum_apply :
              (∑ k : Fin n,
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (llScoreDerivMat τ θ₀ (X (k : ℕ) ω))) v).ofLp i =
                ∑ k : Fin n, ∑ j : Fin 2, llScoreDerivMat τ θ₀ (X (k : ℕ) ω) i j * v.ofLp j := by
            have h0 : ∀ g : Fin n → EuclideanSpace ℝ (Fin 2),
                (∑ k : Fin n, g k).ofLp i = ∑ k : Fin n, (g k).ofLp i := by
              intro g
              classical
              induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
              | empty => simp
              | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
            rw [h0]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [Matrix.mulVec, dotProduct]
          rw [hsum_apply]
          have hswap : (∑ k : Fin n, ∑ j : Fin 2,
              llScoreDerivMat τ θ₀ (X (k : ℕ) ω) i j * v.ofLp j) =
              ∑ j : Fin 2, (∑ k : Fin n, llScoreDerivMat τ θ₀ (X (k : ℕ) ω) i j) * v.ofLp j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
          rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq_clm]
        exact (norm_toEuclideanCLM_le_two_mul (by positivity) hmat_bd).trans (by linarith)
      have h3 : ‖llPopScoreDeriv τ α₀ β₀ θ₀ - llPopScoreDeriv τ α₀ β₀ p‖ ≤ ε / 4 := by
        have hdist_lt : dist p θ₀ < δ₁ := (Metric.mem_closedBall.mp hp).trans_lt hδ_lt_δ₁
        have hcl := hpop_close p (hBallδ_sub hp) hdist_lt
        rw [dist_eq_norm, norm_sub_rev] at hcl
        exact hcl.le
      calc ‖g' p‖ = ‖D_p + (A_emp - llPopScoreDeriv τ α₀ β₀ θ₀) +
            (llPopScoreDeriv τ α₀ β₀ θ₀ - llPopScoreDeriv τ α₀ β₀ p)‖ := by rw [hsplit]
        _ ≤ ‖D_p + (A_emp - llPopScoreDeriv τ α₀ β₀ θ₀)‖ +
            ‖llPopScoreDeriv τ α₀ β₀ θ₀ - llPopScoreDeriv τ α₀ β₀ p‖ := norm_add_le _ _
        _ ≤ ‖D_p‖ + ‖A_emp - llPopScoreDeriv τ α₀ β₀ θ₀‖ +
            ‖llPopScoreDeriv τ α₀ β₀ θ₀ - llPopScoreDeriv τ α₀ β₀ p‖ := by
            linarith [norm_add_le D_p (A_emp - llPopScoreDeriv τ α₀ β₀ θ₀)]
        _ ≤ (3 / 4) * ε := by linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg'_bd
      (convex_closedBall θ₀ δ) hθ₀_mem hθ_mem
    have hgeq : g θ - g θ₀ =
        (dpdScoreAvgVec τ (θ 0) (θ 1) (fun i : Fin n ↦ X (i : ℕ) ω) - llPopScore τ α₀ β₀ θ) -
        (dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) - llPopScore τ α₀ β₀ θ₀) := by
      have hθ₀_eq : dpdScoreAvgVec τ α₀ β₀ (fun i : Fin n ↦ X (i : ℕ) ω) =
          dpdScoreAvgVec τ (θ₀ 0) (θ₀ 1) (fun i : Fin n ↦ X (i : ℕ) ω) := rfl
      rw [hθ₀_eq]
      simp only [g, avg_score_eq_llScoreVec]
    have hge : ε * ((√(n : ℝ))⁻¹ + ‖θ - θ₀‖) ≤ ‖g θ - g θ₀‖ := by
      rw [hgeq]; exact hω_ge
    have hsqrt_pos : (0 : ℝ) < (√(n : ℝ))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))
    have hnorm_nn : 0 ≤ ‖θ - θ₀‖ := norm_nonneg _
    nlinarith
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using ((hθ_cons δ hδ_pos).add hBenv).add hBmat_all)
    calc _ ≤ P.real ({ω | δ ≤ ‖θ_hat n ω - θ₀‖} ∪ {ω | (1 : ℝ) ≤ |envAvg n ω - E_env|}) +
          P.real _ := measureReal_union_le _ _
      _ ≤ P.real {ω | δ ≤ ‖θ_hat n ω - θ₀‖} + P.real {ω | (1 : ℝ) ≤ |envAvg n ω - E_env|} +
          P.real _ := by
          linarith [measureReal_union_le (μ := P) {ω | δ ≤ ‖θ_hat n ω - θ₀‖}
            {ω | (1 : ℝ) ≤ |envAvg n ω - E_env|}]

end Papers.arxiv_2503_14447

end
