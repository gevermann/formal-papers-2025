module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut H. Pitters, "Levy's second arcsine
   law via the ballot theorem", arXiv:2505.12374, https://arxiv.org/abs/2505.12374. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2505_12374.Ballot
public import Papers.arxiv_2505_12374.ClockRace
public import Papers.arxiv_2505_12374.PoissonAndLaplace
public import Papers.arxiv_2505_12374.SamplingAndOrderStats
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Lévy's Second Arcsine Law via the Ballot Theorem (`arXiv:2505.12374`)

This module combines the ballot theorem and moment sums (`Ballot.lean`), the uniform sampling
and order-statistics reduction (`SamplingAndOrderStats.lean`), the marked-Poisson and
asymmetric-Laplace representation (`PoissonAndLaplace.lean`), the ballot walk (`BallotWalk.lean`),
and the competing exponential clock race (`ClockRace.lean`) to prove the main results of Helmut H.
Pitters, *Lévy's second arcsine law via the ballot theorem* (`arXiv:2505.12374`):

1. **Moment sequence of the Brownian occupation time** (`main2.tex:149-167`):
   $$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{(0, \infty)}(B_s) \, ds\right)^m\right] =
     2^{-2m} \binom{2m}{m} = \int_0^1 x^m \, d\mathrm{arcsineMeasure}(x).$$
2. **Theorem 1: Lévy's second arcsine law for Brownian motion** (`\label{thm:arcsine_law}`,
   `\eqref{eq:arcsine_density}`, `main2.tex:72-77, 167-173`):
   For any Brownian motion `IsBrownianReal B P` and any fixed $t > 0$, the occupation time
   proportion $t^{-1} \int_0^t \mathbf{1}_{(0, \infty)}(B_s) \, ds$ has the arcsine distribution
   `TauCeti.Probability.arcsineMeasure` (concentrated on $(0, 1)$ with topological support $[0, 1]$)
   and probability density `TauCeti.Probability.arcsinePDF`
   $$x \mapsto \frac{1}{\pi \sqrt{x(1 - x)}} \mathbf{1}_{(0, 1)}(x).$$
3. **Remark 6: Brownian motion with drift $\mu$ and Erratum analysis** (`main2.tex:178-184`):
   - The repaired persistence formula for drifted Brownian motion $B^{(\mu)}_t = B_t + \mu t$
     sampled at unit-rate Poisson arrival times $0 < T'_1 < \dots < T'_m$:
     $$\mathbb{P}\{B^{(\mu)}_{T'_1} > 0, \dots, B^{(\mu)}_{T'_m} > 0\} =
       p(\mu)^m \sum_{w=0}^{m-1} (1 - p(\mu))^w \frac{m - w}{m} \binom{m + w - 1}{m - 1},$$
     which at $\mu = 0$ recovers $2^{-2m} \binom{2m}{m}$.
   - A genuine-carrier counterexample at $\mu = 1 / 2$ and $m = 1$ demonstrating that because
     $B^{(\mu)}$ is not invariant under Brownian scaling when $\mu \ne 0$,
     $$\mathbb{E}\left[\int_0^1 \mathbf{1}_{(0, \infty)}(B^{(1/2)}_s) \, ds\right] <
       p(1/2) = \frac{2}{3}.$$
4. **Joint non-vacuity witness** on `ProbabilityTheory.gluedWienerProcess` under
   `ProbabilityTheory.stdWienerInfinitePi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12374

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isProbabilityMeasure_of_isPreBrownianReal {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsProbabilityMeasure P :=
  (Measure.isProbabilityMeasure_map_iff (hB.aemeasurable 0)).mp
    (by rw [(hB.hasLaw_eval 0).map_eq]; infer_instance)

private lemma unitOccupationTime_ae_eq_of_indist {P : Measure Ω}
    {B B' : ℝ≥0 → Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω) :
    unitOccupationTime B' =ᵐ[P] unitOccupationTime B := by
  filter_upwards [h] with ω hω
  simp only [unitOccupationTime_apply]
  exact intervalIntegral.integral_congr fun s _ ↦ congrArg posIndicator (hω s.toNNReal)

private lemma occupationTime_ae_eq_of_indist {P : Measure Ω}
    {B B' : ℝ≥0 → Ω → ℝ} (t : ℝ) (h : ∀ᵐ ω ∂P, ∀ s, B' s ω = B s ω) :
    occupationTime B' t =ᵐ[P] occupationTime B t := by
  filter_upwards [h] with ω hω
  simp only [occupationTime_apply]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ congrArg posIndicator (hω s.toNNReal)

/-! ### Section 1: Moment Sequence of the Unit Occupation Time (`main2.tex:149-171`) -/

/-- For any pre-Brownian motion $B$ with continuous sample paths and measurable evaluations, the
$m$-th moment of the unit occupation time $\int_0^1 \mathbf{1}_{(0, \infty)}(B_s) \, ds$ equals
`ballotMomentSum (1 / 2) m` (`main2.tex:153-167`). -/
theorem integral_unitOccupationTime_pow_eq_ballotMomentSum_half_of_isPreBrownianReal
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P = ballotMomentSum (1 / 2) m := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal hB
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ballotMomentSum_zero]
  · rw [first_step_persistence_eq_poisson_arrivals hB hcont hmeas m]
    have h0 := integral_prob_driftedBrownianMotion_pos_eq_ballot_sum hB 0 hm
    simp only [driftedBrownianMotion_zero_drift, driftSuccessProb_zero] at h0
    have hps : ∀ (e : Fin m → ℝ) (k : Fin m),
        partialSumFin m e k = ∑ j ∈ Finset.univ.filter (· ≤ k), e j := by
      intro e k
      rw [partialSumFin_apply]
    simp_rw [hps]
    rw [h0, ballotMomentSum_of_pos (1 / 2) hm]

/-- For any Brownian motion `IsBrownianReal B P`, the $m$-th moment of the unit occupation time
$\int_0^1 \mathbf{1}_{(0, \infty)}(B_s) \, ds$ equals `ballotMomentSum (1 / 2) m`
(`main2.tex:153-167`). -/
theorem integral_unitOccupationTime_pow_eq_ballotMomentSum_half {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P = ballotMomentSum (1 / 2) m := by
  obtain ⟨B', hB'_pre, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hae : (fun ω ↦ (unitOccupationTime B' ω) ^ m) =ᵐ[P]
      fun ω ↦ (unitOccupationTime B ω) ^ m := by
    filter_upwards [unitOccupationTime_ae_eq_of_indist hindist] with ω hω
    rw [hω]
  rw [← integral_congr_ae hae]
  exact integral_unitOccupationTime_pow_eq_ballotMomentSum_half_of_isPreBrownianReal
    hB'_pre hcont' hmeas' m

/-- **Moment sequence of the Brownian occupation time on $[0, 1]$** (`main2.tex:165-167`):
$$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{(0, \infty)}(B_s) \, ds\right)^m\right] =
  \left(\frac{1}{4}\right)^m \binom{2m}{m}.$$ -/
theorem integral_unitOccupationTime_pow_eq_centralBinom {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P = (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ) := by
  rw [integral_unitOccupationTime_pow_eq_ballotMomentSum_half hB m, ballotMomentSum_half m]

/-- Integer-power form $2^{-2m} \binom{2m}{m}$ of the $m$-th moment of the unit occupation time
(`main2.tex:166-167`). -/
theorem integral_unitOccupationTime_pow_eq_zpow_centralBinom {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      (2 : ℝ) ^ (-(2 * (m : ℤ))) * ((2 * m).choose m : ℝ) := by
  rw [integral_unitOccupationTime_pow_eq_ballotMomentSum_half hB m,
    ← integral_pow_arcsineMeasure_eq_ballotMomentSum_half m,
    integral_pow_arcsineMeasure_eq_zpow_centralBinom m]

/-- For every $m \in \mathbb{N}$, the $m$-th moment of `unitOccupationTime B` agrees with the
$m$-th moment of `TauCeti.Probability.arcsineMeasure` (`main2.tex:167-172`). -/
theorem integral_unitOccupationTime_pow_eq_arcsineMeasure {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (m : ℕ) :
    ∫ ω, (unitOccupationTime B ω) ^ m ∂P =
      ∫ x, x ^ m ∂TauCeti.Probability.arcsineMeasure := by
  rw [integral_unitOccupationTime_pow_eq_ballotMomentSum_half hB m,
    integral_pow_arcsineMeasure_eq_ballotMomentSum_half m]

/-! ### Section 2: Proof of Theorem 1 — Lévy's Second Arcsine Law (`main2.tex:72-77, 167-173`) -/

private lemma map_unitOccupationTime_compl_Icc_eq_zero {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    (hmeas : ∀ t, Measurable (B t)) :
    (P.map (unitOccupationTime B)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_unitOccupationTime hcont hmeas) measurableSet_Icc.compl]
  have hempty : unitOccupationTime B ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact unitOccupationTime_mem_Icc (hcont ω)
  simp [hempty]

private lemma arcsineMeasure_compl_Icc_eq_zero :
    TauCeti.Probability.arcsineMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hae : ∀ᵐ x ∂TauCeti.Probability.arcsineMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_arcsineMeasure] with x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact ae_iff.mp hae

/-- **Lévy's second arcsine law on $[0, 1]$** (pre-Brownian form, `main2.tex:167-173`):
Since `unitOccupationTime B` takes values in the compact interval $[0, 1]$ and has the same moment
sequence $(2^{-2m} \binom{2m}{m})_{m \ge 0}$ as `TauCeti.Probability.arcsineMeasure`, Hausdorff
moment determinacy (`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`) implies that
`unitOccupationTime B` has law `TauCeti.Probability.arcsineMeasure`. -/
theorem hasLaw_unitOccupationTime_arcsineMeasure_of_isPreBrownianReal {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) :
    HasLaw (unitOccupationTime B) TauCeti.Probability.arcsineMeasure P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal hB
  have hU_meas : Measurable (unitOccupationTime B) := measurable_unitOccupationTime hcont hmeas
  have : IsProbabilityMeasure (P.map (unitOccupationTime B)) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  refine ⟨hU_meas.aemeasurable, ?_⟩
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc
    (map_unitOccupationTime_compl_Icc_eq_zero hcont hmeas)
    arcsineMeasure_compl_Icc_eq_zero fun m ↦ ?_
  rw [integral_map hU_meas.aemeasurable (continuous_pow m).aestronglyMeasurable,
    integral_unitOccupationTime_pow_eq_ballotMomentSum_half_of_isPreBrownianReal
      hB hcont hmeas m,
    integral_pow_arcsineMeasure_eq_ballotMomentSum_half m]

/-- **Lévy's second arcsine law on $[0, 1]$** directly on `IsBrownianReal` (`main2.tex:167-173`). -/
theorem hasLaw_unitOccupationTime_arcsineMeasure {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    HasLaw (unitOccupationTime B) TauCeti.Probability.arcsineMeasure P := by
  obtain ⟨B', hB'_pre, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hlaw' := hasLaw_unitOccupationTime_arcsineMeasure_of_isPreBrownianReal
    hB'_pre hcont' hmeas'
  have hae := unitOccupationTime_ae_eq_of_indist hindist
  exact ⟨hlaw'.aemeasurable.congr hae, by rw [← Measure.map_congr hae, hlaw'.map_eq]⟩

/-- **Theorem 1: Lévy's second arcsine law for Brownian motion** (pre-Brownian form,
`\label{thm:arcsine_law}`, `main2.tex:72-77`). -/
theorem levy_second_arcsine_law_of_isPreBrownianReal {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun s ↦ B s ω)) (hmeas : ∀ s, Measurable (B s))
    {t : ℝ} (ht : 0 < t) :
    HasLaw (occupationTime B t) TauCeti.Probability.arcsineMeasure P := by
  let tNN : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn : tNN ≠ 0 := by
    intro h
    exact ht.ne' (congrArg NNReal.toReal h)
  have hB_res : IsPreBrownianReal (rescaledProcess B tNN) P :=
    isPreBrownianReal_rescaledProcess hB ht_nn
  have hcont_res : ∀ ω, Continuous (fun u ↦ rescaledProcess B tNN u ω) := fun ω ↦ by
    have heq : (fun u ↦ rescaledProcess B tNN u ω) =
        fun u ↦ (√(tNN : ℝ))⁻¹ * B (tNN * u) ω :=
      funext fun u ↦ rescaledProcess_apply B tNN u ω
    rw [heq]
    exact continuous_const.mul ((hcont ω).comp (continuous_const.mul continuous_id))
  have hmeas_res : ∀ u, Measurable (rescaledProcess B tNN u) := fun u ↦ by
    have heq : rescaledProcess B tNN u = fun ω ↦ (√(tNN : ℝ))⁻¹ * B (tNN * u) ω :=
      funext fun ω ↦ rescaledProcess_apply B tNN u ω
    rw [heq]
    exact measurable_const.mul (hmeas (tNN * u))
  exact hasLaw_occupationTime_of_unitOccupationTime ht
    (hasLaw_unitOccupationTime_arcsineMeasure_of_isPreBrownianReal hB_res hcont_res hmeas_res)

/-- **Theorem 1: Lévy's second arcsine law for Brownian motion** (`\label{thm:arcsine_law}`,
`main2.tex:72-77`):
For any Brownian motion `IsBrownianReal B P` and any fixed $t > 0$, the proportion of time
$$\mathrm{occupationTime}(B, t) = t^{-1} \int_0^t \mathbf{1}_{(0, \infty)}(B_s) \, ds$$
that $B$ spends above zero during $[0, t]$ has the arcsine distribution
`TauCeti.Probability.arcsineMeasure`. -/
theorem levy_second_arcsine_law {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ} (ht : 0 < t) :
    HasLaw (occupationTime B t) TauCeti.Probability.arcsineMeasure P := by
  let tNN : ℝ≥0 := ⟨t, ht.le⟩
  have ht_nn : tNN ≠ 0 := fun h ↦ ht.ne' (congrArg NNReal.toReal h)
  exact hasLaw_occupationTime_of_unitOccupationTime ht
    (hasLaw_unitOccupationTime_arcsineMeasure (isBrownianReal_rescaledProcess hB ht_nn))

/-- **Theorem 1 density and support corollary** (`\label{thm:arcsine_law}`,
`\eqref{eq:arcsine_density}`, `main2.tex:72-77`):
For any Brownian motion `IsBrownianReal B P` and any fixed $t > 0$, `occupationTime B t` is almost
surely supported in $(0, 1)$, has topological support $[0, 1]$, admits a probability density
(`HasPDF`), and its density agrees almost everywhere with `TauCeti.Probability.arcsinePDF`:
$$x \mapsto \frac{1}{\pi \sqrt{x(1 - x)}} \mathbf{1}_{(0, 1)}(x).$$ -/
theorem levy_second_arcsine_law_density_and_support {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ} (ht : 0 < t) :
    HasLaw (occupationTime B t) TauCeti.Probability.arcsineMeasure P ∧
      HasPDF (occupationTime B t) P ∧
      pdf (occupationTime B t) P =ᵐ[volume] TauCeti.Probability.arcsinePDF ∧
      (∀ᵐ ω ∂P, occupationTime B t ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      (P.map (occupationTime B t)).support = Set.Icc (0 : ℝ) 1 ∧
      (∀ x : ℝ, TauCeti.Probability.arcsinePDFReal x =
        if x ∈ Set.Ioo (0 : ℝ) 1 then 1 / (Real.pi * √(x * (1 - x))) else 0) := by
  have hlaw := levy_second_arcsine_law hB ht
  refine ⟨hlaw, TauCeti.Probability.hasPDF_of_hasLaw_arcsineMeasure hlaw,
    TauCeti.Probability.pdf_eq_arcsinePDF_of_hasLaw_arcsineMeasure hlaw, ?_, ?_,
    TauCeti.Probability.arcsinePDFReal_def⟩
  · have hae : ∀ᵐ x ∂P.map (occupationTime B t), x ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hlaw.map_eq]
      exact TauCeti.Probability.ae_mem_Ioo_arcsineMeasure
    exact (ae_map_iff hlaw.aemeasurable measurableSet_Ioo).mp hae
  · rw [hlaw.map_eq, TauCeti.Probability.support_arcsineMeasure]

/-! ### Section 3: Remark 6 — Brownian Motion with Drift & Erratum Analysis (`main2.tex:178-184`) -/

omit [MeasurableSpace Ω] in
/-- For drifted Brownian motion $B^{(\mu)}_t = B_t + \mu t$, every sample path is continuous when
$B$ has continuous sample paths. -/
theorem continuous_driftedBrownianMotion_path {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (μ : ℝ) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ driftedBrownianMotion B μ t ω) := by
  have heq : (fun t : ℝ≥0 ↦ driftedBrownianMotion B μ t ω) =
      fun t : ℝ≥0 ↦ B t ω + μ * (t : ℝ) :=
    funext fun t ↦ driftedBrownianMotion_apply B μ t ω
  rw [heq]
  exact (hcont ω).add (continuous_const.mul NNReal.continuous_coe)

/-- For drifted Brownian motion $B^{(\mu)}_t = B_t + \mu t$, every time evaluation is measurable
when $B$ has measurable evaluations. -/
theorem measurable_driftedBrownianMotion_eval {B : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (B t)) (μ : ℝ) (t : ℝ≥0) :
    Measurable (driftedBrownianMotion B μ t) := by
  have heq : driftedBrownianMotion B μ t = fun ω ↦ B t ω + μ * (t : ℝ) :=
    funext fun ω ↦ driftedBrownianMotion_apply B μ t ω
  rw [heq]
  exact (hmeas t).add measurable_const

/-- **Repaired Remark 6 Poisson-sampled persistence theorem** (pre-Brownian form,
`main2.tex:178-184`). -/
theorem remark6_drifted_poisson_persistence_eq_ballot_sum_of_isPreBrownianReal {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t))
    (μ : ℝ) {m : ℕ} (hm : 1 ≤ m) {E' : Fin m → Ω → ℝ}
    (hE_indep : iIndepFun E' P)
    (hE_law : ∀ k, HasLaw (E' k) (ProbabilityTheory.expMeasure 1) P)
    (hBE : IndepFun (fun ω t ↦ driftedBrownianMotion B μ t ω) (fun ω k ↦ E' k ω) P) :
    P.real {ω | ∀ k : Fin m,
        0 < driftedBrownianMotion B μ (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =
      (driftSuccessProb μ) ^ m * ∑ w ∈ Finset.range m,
        (1 - driftSuccessProb μ) ^ w * (((m : ℝ) - w) / m) *
          ((m + w - 1).choose (m - 1) : ℝ) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal hB
  rw [measureReal_forall_pos_poisson_arrivals_eq_integral
    (continuous_driftedBrownianMotion_path hcont μ)
    (measurable_driftedBrownianMotion_eval hmeas μ) hE_indep hE_law hBE]
  have hps : ∀ (e : Fin m → ℝ) (k : Fin m),
      partialSumFin m e k = ∑ j ∈ Finset.univ.filter (· ≤ k), e j := by
    intro e k
    rw [partialSumFin_apply]
  simp_rw [hps]
  exact integral_prob_driftedBrownianMotion_pos_eq_ballot_sum hB μ hm

/-- **Repaired Remark 6 Poisson-sampled persistence theorem** directly on `IsBrownianReal`
(`main2.tex:178-184`):
For any Brownian motion `IsBrownianReal B P`, any drift $\mu \in \mathbb{R}$, any $m \ge 1$, and
any i.i.d. $\mathrm{Exp}(1)$ inter-arrival times $E' : \mathrm{Fin}\, m \to \Omega \to \mathbb{R}$
independent of $B$ with arrival times $T'_k = \sum_{j \le k} E'_j$, the persistence probability of
$B^{(\mu)}$ at $(T'_1, \dots, T'_m)$ equals the negative-binomial ballot sum:
$$\mathbb{P}\{B^{(\mu)}_{T'_1} > 0, \dots, B^{(\mu)}_{T'_m} > 0\} =
  p(\mu)^m \sum_{w=0}^{m-1} (1 - p(\mu))^w \frac{m - w}{m} \binom{m + w - 1}{m - 1}.$$ -/
theorem remark6_drifted_poisson_persistence_eq_ballot_sum {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (μ : ℝ) {m : ℕ} (hm : 1 ≤ m) {E' : Fin m → Ω → ℝ}
    (hE_indep : iIndepFun E' P)
    (hE_law : ∀ k, HasLaw (E' k) (ProbabilityTheory.expMeasure 1) P)
    (hBE : IndepFun (fun ω t ↦ B t ω) (fun ω k ↦ E' k ω) P) :
    P.real {ω | ∀ k : Fin m,
        0 < driftedBrownianMotion B μ (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =
      (driftSuccessProb μ) ^ m * ∑ w ∈ Finset.range m,
        (1 - driftSuccessProb μ) ^ w * (((m : ℝ) - w) / m) *
          ((m + w - 1).choose (m - 1) : ℝ) := by
  obtain ⟨B', hB'_pre, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hBB' : (fun ω t ↦ B t ω) =ᵐ[P] (fun ω t ↦ B' t ω) := by
    filter_upwards [hindist] with ω hω
    exact funext fun t ↦ (hω t).symm
  let addDrift : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) := fun f t ↦ f t + μ * (t : ℝ)
  have haddDrift_meas : Measurable addDrift :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).add measurable_const
  have hBE' : IndepFun (fun ω t ↦ driftedBrownianMotion B' μ t ω) (fun ω k ↦ E' k ω) P := by
    have hcomp := (hBE.congr hBB' Filter.EventuallyEq.rfl).comp haddDrift_meas measurable_id
    have heq : addDrift ∘ (fun ω t ↦ B' t ω) = fun ω t ↦ driftedBrownianMotion B' μ t ω := by
      ext ω t
      exact (driftedBrownianMotion_apply B' μ t ω).symm
    rwa [heq] at hcomp
  have hset : {ω | ∀ k : Fin m,
        0 < driftedBrownianMotion B μ (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} =ᵐ[P]
      {ω | ∀ k : Fin m,
        0 < driftedBrownianMotion B' μ (partialSumFin m (fun j ↦ E' j ω) k).toNNReal ω} := by
    filter_upwards [hindist] with ω hω
    refine forall_congr' fun k ↦ ?_
    simp only [driftedBrownianMotion_apply, hω]
  rw [measureReal_congr hset]
  exact remark6_drifted_poisson_persistence_eq_ballot_sum_of_isPreBrownianReal
    hB'_pre hcont' hmeas' μ hm hE_indep hE_law hBE'

/-- At $\mu = 0$, the Remark 6 formula recovers $(1 / 4)^m \binom{2m}{m}$, matching the $m$-th
moment of the occupation time of standard Brownian motion (`main2.tex:183-184`). -/
theorem remark6_zero_drift_recovers_arcsine_moment {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {m : ℕ} (hm : 1 ≤ m) :
    (driftSuccessProb 0) ^ m * ∑ w ∈ Finset.range m,
        (1 - driftSuccessProb 0) ^ w * (((m : ℝ) - w) / m) *
          ((m + w - 1).choose (m - 1) : ℝ) =
      ∫ ω, (unitOccupationTime B ω) ^ m ∂P := by
  rw [driftSuccessProb_zero, ← ballotMomentSum_of_pos (1 / 2) hm,
    integral_unitOccupationTime_pow_eq_ballotMomentSum_half hB m]

/-- At $\mu = 1 / 2$, the Remark 6 parameters evaluate rationally to $\kappa(1/2) = 1 / \sqrt{2}$
and $p(1/2) = 2 / 3$. -/
theorem driftSuccessProb_half : driftSuccessProb (1 / 2) = 2 / 3 := by
  rw [driftSuccessProb_def, driftParamKappa_def]
  have h94 : (2 : ℝ) + (1 / 2 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 := by norm_num
  have hsqrt : √((2 : ℝ) + (1 / 2 : ℝ) ^ 2) = 3 / 2 := by
    rw [h94, Real.sqrt_sq (by norm_num)]
  have h2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [hsqrt, div_pow, h2]
  norm_num

private lemma cdf_gaussianReal_zero_one_le_half_add {y : ℝ} (hy : 0 ≤ y) :
    cdf (gaussianReal 0 1) y ≤ 1 / 2 + y / √(2 * Real.pi) := by
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hftc : ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t =
      cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
      ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) y,
      gaussianPDFReal 0 1 t ≤ (√(2 * Real.pi))⁻¹ := by
    intro t _
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    calc
      (√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) ≤ (√(2 * Real.pi))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (√(2 * Real.pi))⁻¹ := mul_one _
  have hint_le : (∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t) ≤
      ∫ _ in (0 : ℝ)..y, (√(2 * Real.pi))⁻¹ :=
    intervalIntegral.integral_mono_on hy
      ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
      intervalIntegrable_const hbound
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  rw [hftc, h0] at hint_le
  linarith [div_eq_mul_inv y (√(2 * Real.pi))]

private lemma sqrt_le_add_quarter {u : ℝ} (hu : 0 ≤ u) : √u ≤ u + 1 / 4 := by
  have hsq : 0 ≤ (√u - 1 / 2) ^ 2 := sq_nonneg _
  have hu_sq : (√u) ^ 2 = u := Real.sq_sqrt hu
  linarith

private lemma half_add_three_div_eight_sqrt_two_pi_lt_two_thirds :
    (1 / 2 : ℝ) + 3 / (8 * √(2 * Real.pi)) < 2 / 3 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hlt_sq : (9 / 4 : ℝ) ^ 2 < 2 * Real.pi := by linarith
  have h94 : (9 / 4 : ℝ) < √(2 * Real.pi) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 9 / 4 by norm_num)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
  have hdiv : 3 / (8 * √(2 * Real.pi)) < 1 / 6 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma integral_unitOccupationTime_eq_integral_uniformMeasure {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ X t ω)) (hmeas : ∀ t, Measurable (X t)) :
    ∫ ω, unitOccupationTime X ω ∂P =
      ∫ x : ℝ, P.real {ω | 0 < X x.toNNReal ω} ∂TauCeti.Probability.uniformMeasure 0 1 := by
  let μ1 : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ1 :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hunc : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  let S : Set (Ω × ℝ) := {p | 0 < X p.2.toNNReal p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const
      (hunc.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
  have hF_int : Integrable (S.indicator fun _ ↦ (1 : ℝ)) (P.prod μ1) :=
    (integrable_const (1 : ℝ)).indicator hS
  have h1 : (∫ ω, unitOccupationTime X ω ∂P) =
      ∫ ω, (∫ x, S.indicator (fun _ ↦ (1 : ℝ)) (ω, x) ∂μ1) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [unitOccupationTime_apply, ← integral_posIndicator_uniformMeasure_zero_one (fun t ↦ X t ω)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [S]
    by_cases hx : 0 < X x.toNNReal ω
    · rw [posIndicator_of_pos hx, Set.indicator_of_mem hx]
    · rw [posIndicator_of_nonpos (le_of_not_gt hx), Set.indicator_of_notMem hx]
  rw [h1, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hslice : (fun ω : Ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, x)) =
      {ω : Ω | 0 < X x.toNNReal ω}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : 0 < X x.toNNReal ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [hslice, integral_indicator_const _ (measurableSet_lt measurable_const (hmeas x.toNNReal)),
    smul_eq_mul, mul_one]

private lemma measurable_measureReal_pos_slice {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t ↦ X t ω)) (hmeas : ∀ t, Measurable (X t)) :
    Measurable (fun x : ℝ ↦ P.real {ω : Ω | 0 < X x.toNNReal ω}) := by
  have hunc : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  let S : Set (Ω × ℝ) := {p | 0 < X p.2.toNNReal p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const
      (hunc.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
  have hsm : StronglyMeasurable
      (Function.uncurry fun (ω : Ω) (x : ℝ) ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, x)) :=
    stronglyMeasurable_const.indicator hS
  have heq : (fun x : ℝ ↦ P.real {ω : Ω | 0 < X x.toNNReal ω}) =
      fun x : ℝ ↦ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (ω, x) ∂P := by
    ext x
    have hslice : (fun ω : Ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (ω, x)) =
        {ω : Ω | 0 < X x.toNNReal ω}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h : 0 < X x.toNNReal ω
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    rw [hslice, integral_indicator_const _ (measurableSet_lt measurable_const (hmeas x.toNNReal)),
      smul_eq_mul, mul_one]
  rw [heq]
  exact hsm.integral_prod_left.measurable

/-- **Erratum counterexample for Remark 6** (pre-Brownian form, `main2.tex:181`). -/
theorem erratum_remark6_drifted_occupation_first_moment_lt_of_isPreBrownianReal {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (hmeas : ∀ t, Measurable (B t)) :
    ∫ ω, (unitOccupationTime (driftedBrownianMotion B (1 / 2)) ω) ^ 1 ∂P <
      (driftSuccessProb (1 / 2)) ^ 1 * ∑ w ∈ Finset.range 1,
        (1 - driftSuccessProb (1 / 2)) ^ w * (((1 : ℝ) - w) / 1) *
          ((1 + w - 1).choose (1 - 1) : ℝ) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isPreBrownianReal hB
  have hrhs : (driftSuccessProb (1 / 2)) ^ 1 * ∑ w ∈ Finset.range 1,
      (1 - driftSuccessProb (1 / 2)) ^ w * (((1 : ℝ) - w) / 1) *
        ((1 + w - 1).choose (1 - 1) : ℝ) = 2 / 3 := by
    rw [Finset.sum_range_one, driftSuccessProb_half]
    norm_num
  rw [hrhs]
  simp only [pow_one]
  rw [integral_unitOccupationTime_eq_integral_uniformMeasure
    (continuous_driftedBrownianMotion_path hcont (1 / 2))
    (measurable_driftedBrownianMotion_eval hmeas (1 / 2)),
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one]
  have hslice_le : ∀ᵐ x ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      P.real {ω | 0 < driftedBrownianMotion B (1 / 2) x.toNNReal ω} ≤
        1 / 2 + (x + 1 / 4) / (2 * √(2 * Real.pi)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hnn : x.toNNReal ≠ 0 := by
      intro h
      exact hx0.ne' (by simpa [Real.coe_toNNReal x hx0.le] using congrArg NNReal.toReal h)
    have hset : {ω : Ω | 0 < driftedBrownianMotion B (1 / 2) x.toNNReal ω} =
        {ω : Ω | -(1 / 2 * x) < B x.toNNReal ω} := by
      ext ω
      simp only [driftedBrownianMotion_apply, Real.coe_toNNReal x hx0.le, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    have hlaw_eq := (hB.hasLaw_eval x.toNNReal).measureReal_eq
      (p := fun y : ℝ ↦ -(1 / 2 * x) < y) measurableSet_Ioi
    change P.real {ω : Ω | -(1 / 2 * x) < B x.toNNReal ω} =
      (gaussianReal 0 x.toNNReal).real (Set.Ioi (-(1 / 2 * x))) at hlaw_eq
    rw [hset, hlaw_eq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hnn,
      Real.coe_toNNReal x hx0.le]
    have harg : (0 - -(1 / 2 * x)) / √x = (1 / 2) * √x := by
      have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
      have hne : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      calc
        (0 - -(1 / 2 * x)) / √x = (1 / 2) * (√x * √x) / √x := by rw [hsq]; ring
        _ = (1 / 2) * √x := by
          rw [← mul_assoc, mul_div_cancel_right₀ _ hne]
    rw [harg]
    calc
      cdf (gaussianReal 0 1) (1 / 2 * √x) ≤
          1 / 2 + (1 / 2 * √x) / √(2 * Real.pi) :=
        cdf_gaussianReal_zero_one_le_half_add (by positivity)
      _ ≤ 1 / 2 + (1 / 2 * (x + 1 / 4)) / √(2 * Real.pi) := by
        gcongr
        exact sqrt_le_add_quarter hx0.le
      _ = 1 / 2 + (x + 1 / 4) / (2 * √(2 * Real.pi)) := by ring
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ P.real {ω | 0 < driftedBrownianMotion B (1 / 2) x.toNNReal ω})
      (Set.Ioc (0 : ℝ) 1) volume := by
    have hm := measurable_measureReal_pos_slice (P := P)
      (continuous_driftedBrownianMotion_path hcont (1 / 2))
      (measurable_driftedBrownianMotion_eval hmeas (1 / 2))
    have : Fact (volume (Set.Ioc (0 : ℝ) 1) < ∞) := ⟨measure_Ioc_lt_top⟩
    refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) <|
      ae_of_all _ fun x ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hint_rhs : IntegrableOn
      (fun x : ℝ ↦ (1 / 2 : ℝ) + (x + 1 / 4) / (2 * √(2 * Real.pi)))
      (Set.Ioc (0 : ℝ) 1) volume :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hmono : (∫ x in Set.Ioc (0 : ℝ) 1,
      P.real {ω | 0 < driftedBrownianMotion B (1 / 2) x.toNNReal ω}) ≤
      ∫ x in Set.Ioc (0 : ℝ) 1,
        ((1 / 2 : ℝ) + (x + 1 / 4) / (2 * √(2 * Real.pi))) :=
    setIntegral_mono_ae_restrict hint_lhs hint_rhs hslice_le
  have heval : (∫ x in Set.Ioc (0 : ℝ) 1,
      ((1 / 2 : ℝ) + (x + 1 / 4) / (2 * √(2 * Real.pi)))) =
      1 / 2 + 3 / (8 * √(2 * Real.pi)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_const,
      intervalIntegral.integral_div,
      intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_id' 0 1)
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  exact (hmono.trans_eq heval).trans_lt half_add_three_div_eight_sqrt_two_pi_lt_two_thirds

/-- **Erratum counterexample for Remark 6 directly on `IsBrownianReal`** (`main2.tex:181`):
For any Brownian motion `IsBrownianReal B P`, at $\mu = 1 / 2$ and $m = 1$, the first moment of
the unit occupation time of drifted Brownian motion $B^{(1/2)}_t = B_t + \frac{1}{2} t$ satisfies
$$\mathbb{E}\left[\left(\int_0^1 \mathbf{1}_{\{B^{(1/2)}_t > 0\}} \, dt\right)^1\right] \le
  \frac{1}{2} + \frac{3}{8\sqrt{2\pi}} < \frac{2}{3} = p(1/2),$$
and therefore strictly differs from the right-hand side
$p(1/2)^1 \sum_{w=0}^0 (1 - p(1/2))^w \frac{1 - w}{1} \binom{w}{0} = \frac{2}{3}$ of the displayed
equation in Remark 6 (`main2.tex:181`). -/
theorem erratum_remark6_drifted_occupation_first_moment_lt {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∫ ω, (unitOccupationTime (driftedBrownianMotion B (1 / 2)) ω) ^ 1 ∂P <
      (driftSuccessProb (1 / 2)) ^ 1 * ∑ w ∈ Finset.range 1,
        (1 - driftSuccessProb (1 / 2)) ^ w * (((1 : ℝ) - w) / 1) *
          ((1 + w - 1).choose (1 - 1) : ℝ) := by
  obtain ⟨B', hB'_pre, hcont', hmeas', hindist⟩ :=
    exists_continuous_measurable_modification_of_isBrownianReal hB
  have hae_drift : ∀ᵐ ω ∂P, ∀ t,
      driftedBrownianMotion B' (1 / 2) t ω = driftedBrownianMotion B (1 / 2) t ω := by
    filter_upwards [hindist] with ω hω t
    simp only [driftedBrownianMotion_apply, hω]
  have hae : (fun ω ↦ (unitOccupationTime (driftedBrownianMotion B' (1 / 2)) ω) ^ 1) =ᵐ[P]
      fun ω ↦ (unitOccupationTime (driftedBrownianMotion B (1 / 2)) ω) ^ 1 := by
    filter_upwards [unitOccupationTime_ae_eq_of_indist hae_drift] with ω hω
    rw [hω]
  rw [← integral_congr_ae hae]
  exact erratum_remark6_drifted_occupation_first_moment_lt_of_isPreBrownianReal
    hB'_pre hcont' hmeas'

/-! ### Section 4: Concrete Non-Vacuity Witness on `gluedWienerProcess` -/

attribute [local instance] instMeasurableSpaceListInt

/-- **Concrete joint non-vacuity witness** on `ProbabilityTheory.gluedWienerProcess` under
`ProbabilityTheory.stdWienerInfinitePi` (`PaperLib.Probability.FunctionalLimit.Donsker`),
verifying that all hypotheses of Theorem 1 (`levy_second_arcsine_law`), Theorem 2
(`bertrand_ballot_theorem_prefix`, `weak_ballot_theorem_prefix`), and the Remark 6 analysis hold
simultaneously on a canonical standard Brownian motion. -/
theorem levy_second_arcsine_law_gluedWienerProcess_witness :
    IsBrownianReal ProbabilityTheory.gluedWienerProcess
      ProbabilityTheory.stdWienerInfinitePi ∧
    (∀ t : ℝ, 0 < t →
      HasLaw (occupationTime ProbabilityTheory.gluedWienerProcess t)
        TauCeti.Probability.arcsineMeasure ProbabilityTheory.stdWienerInfinitePi ∧
      HasPDF (occupationTime ProbabilityTheory.gluedWienerProcess t)
        ProbabilityTheory.stdWienerInfinitePi ∧
      pdf (occupationTime ProbabilityTheory.gluedWienerProcess t)
        ProbabilityTheory.stdWienerInfinitePi =ᵐ[volume] TauCeti.Probability.arcsinePDF) ∧
    (∀ m : ℕ,
      ∫ ω, (unitOccupationTime ProbabilityTheory.gluedWienerProcess ω) ^ m
          ∂ProbabilityTheory.stdWienerInfinitePi =
        (1 / 4 : ℝ) ^ m * ((2 * m).choose m : ℝ)) ∧
    (ProbabilityTheory.uniformOn (countedSequence 3 1) staysPositivePrefix).toReal = 1 / 2 ∧
    (ProbabilityTheory.uniformOn (countedSequence 2 1) staysNonnegPrefix).toReal = 2 / 3 ∧
    (∫ ω, (unitOccupationTime
        (driftedBrownianMotion ProbabilityTheory.gluedWienerProcess (1 / 2)) ω) ^ 1
          ∂ProbabilityTheory.stdWienerInfinitePi <
      (driftSuccessProb (1 / 2)) ^ 1 * ∑ w ∈ Finset.range 1,
        (1 - driftSuccessProb (1 / 2)) ^ w * (((1 : ℝ) - w) / 1) *
          ((1 + w - 1).choose (1 - 1) : ℝ)) := by
  refine ⟨ProbabilityTheory.isBrownianReal_gluedWienerProcess,
    fun t ht ↦ ?_,
    fun m ↦ integral_unitOccupationTime_pow_eq_centralBinom
      ProbabilityTheory.isBrownianReal_gluedWienerProcess m,
    ?_, ?_,
    erratum_remark6_drifted_occupation_first_moment_lt
      ProbabilityTheory.isBrownianReal_gluedWienerProcess⟩
  · have h := levy_second_arcsine_law_density_and_support
      ProbabilityTheory.isBrownianReal_gluedWienerProcess ht
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [bertrand_ballot_theorem_prefix (a := 3) (b := 1) (by decide)]
    norm_num
  · rw [weak_ballot_theorem_prefix (a := 2) (b := 1) (by decide)]
    norm_num

end Papers.arxiv_2505_12374
