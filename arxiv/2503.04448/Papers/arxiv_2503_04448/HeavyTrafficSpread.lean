module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.ExhaustiveFPE
public import Papers.arxiv_2503_04448.GloballyGatedPerformance

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Heavy-Traffic Limits and Uniform-Coupling Bound for Customer Spread

Arrival-rate scaling API (`critLam`, `withRate`), heavy-traffic limits for globally gated cycle
moments and performance measures, closed-form uniform-arrival batch-excess spread `fKUniform`,
uniform-coupling estimate relating `gKSolution` and `fKSolution` to `fKUniform`, heavy-traffic
limits of `gKSolution`, `fKSolution`, and `fSolution`, and counterexamples to the printed
`cor:heavytrafficf` expression for Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing,
*Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.critLam`, `withRate`, and scaling/limit API.
* `Papers.«arxiv-2503.04448».PollingCircle.tendsto_heavyTraffic_meanCycle`,
  `tendsto_heavyTraffic_secondCycle`, `tendsto_heavyTraffic_meanSizeBiasedCycle`,
  `tendsto_heavyTraffic_meanGGBatchSojourn`, `tendsto_heavyTraffic_meanGGDelivery`.
* `Papers.«arxiv-2503.04448».PollingCircle.fKUniform`, `fKSolution_eq_fKUniform_of_pi_eq_one`,
  `gKUniformCoupled`, `gKUniformCoupled_eq_pi_mul_fKUniform_arrivalCDF`,
  `isPicardSolution_gKUniformCoupled`, `abs_gKSolution_sub_gKUniformCoupled_le`,
  `abs_fKSolution_div_pi_sub_fKUniform_le`.
* `Papers.«arxiv-2503.04448».PollingCircle.abs_one_sub_withRate_rho_mul_gKSolution_le`,
  `tendsto_heavyTraffic_gKSolution`, `tendsto_heavyTraffic_fKSolution_div_pi`,
  `tendsto_heavyTraffic_serverDensity_mul_fSolution`, `tendsto_heavyTraffic_fSolution`,
  `tendsto_heavyTraffic_fSolution_of_pi_eq_zero`.
* `Papers.«arxiv-2503.04448».cor_heavytrafficf_subcritical_lam_counterexample_of`,
  `cor_heavytrafficf_subcritical_lam_counterexample`,
  `cor_heavytrafficf_pi_zero_counterexample`.

## Source correspondence

* Section 7 intro (`main.tex`, lines 895–898): arrival-rate
  scaling $\lambda \uparrow 1/(\mathbb{E}[B]\mathbb{E}[K])$ ($\rho \uparrow 1$).
* Section 7.1, Heavy traffic (`main.tex`, lines 912–928): globally gated heavy-traffic limits
  for $\mathbb{E}[C]$, $\mathbb{E}[C^2]$, $\mathbb{E}[C^*]$, $\mathbb{E}[S^B]$, and
  $\mathbb{E}[D]$.
* Section 7.2, Heavy traffic (`main.tex`, lines 1012–1100): uniform solution
  `\eqref{eq:solutionuniformfk}`, Uniform-Coupling Lemma, and Corollary `\ref{cor:heavytrafficf}`.

## Formalization notes

* Section 7.2, Corollary `\ref{cor:heavytrafficf}` (`main.tex`, lines 1097–1099): the printed
  limit retains $\lambda\mathbb{E}[K]$ at the initial subcritical arrival rate $\lambda$ instead of
  evaluating at the critical rate $\lambda_{\mathrm{crit}}\mathbb{E}[K] = 1/\mathbb{E}[B]$, and
  omits the positivity condition $\pi(y) > 0$ needed when $\rho\pi(y) + 1 - \rho \to 0$.
  `cor_heavytrafficf_subcritical_lam_counterexample` witnesses $1/2 \ne 1$, and
  `cor_heavytrafficf_pi_zero_counterexample` witnesses $3/4 \ne 3/2$ at $y = 0$ where $\pi(0) = 0$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

namespace PollingCircle

section RateScaling

/-- Critical Poisson batch arrival rate
$\lambda_{\mathrm{crit}} = (\mathbb{E}[K]\mathbb{E}[B])^{-1}$ corresponding to $\rho = 1$. -/
def critLam (pc : PollingCircle) : ℝ := (pc.meanBatch * pc.meanService)⁻¹

/-- Definitional formula for `PollingCircle.critLam`. -/
theorem critLam_def (pc : PollingCircle) :
    pc.critLam = (pc.meanBatch * pc.meanService)⁻¹ := (rfl)

/-- The critical arrival rate `pc.critLam` is strictly positive. -/
theorem critLam_pos (pc : PollingCircle) : 0 < pc.critLam :=
  inv_pos.mpr (mul_pos pc.meanBatch_pos pc.meanService_pos)

/-- Every `PollingCircle` arrival rate `pc.lam` is strictly below `pc.critLam`. -/
theorem lam_lt_critLam (pc : PollingCircle) : pc.lam < pc.critLam := by
  rw [critLam_def, inv_eq_one_div, lt_div_iff₀ (mul_pos pc.meanBatch_pos pc.meanService_pos),
    ← mul_assoc, ← rho_def]
  exact pc.rho_lt_one

/-- Product identity $\lambda_{\mathrm{crit}} \mathbb{E}[K] = 1 / \mathbb{E}[B]$. -/
theorem critLam_mul_meanBatch (pc : PollingCircle) :
    pc.critLam * pc.meanBatch = 1 / pc.meanService := by
  rw [critLam_def]
  field_simp [pc.meanBatch_pos.ne', pc.meanService_pos.ne']

/-- Critical traffic identity $\lambda_{\mathrm{crit}} \mathbb{E}[K]\mathbb{E}[B] = 1$. -/
theorem critLam_mul_meanBatch_mul_meanService (pc : PollingCircle) :
    pc.critLam * pc.meanBatch * pc.meanService = 1 := by
  rw [critLam_def]
  field_simp [pc.meanBatch_pos.ne', pc.meanService_pos.ne']

/-- Any arrival rate strictly below `pc.critLam` satisfies the subcritical traffic condition
$\lambda' \mathbb{E}[K]\mathbb{E}[B] < 1$. -/
theorem mul_lt_one_of_lt_critLam (pc : PollingCircle) {lam' : ℝ} (h : lam' < pc.critLam) :
    lam' * pc.meanBatch * pc.meanService < 1 := by
  calc lam' * pc.meanBatch * pc.meanService
      < pc.critLam * pc.meanBatch * pc.meanService := by
        simpa [mul_assoc] using
          mul_lt_mul_of_pos_right h (mul_pos pc.meanBatch_pos pc.meanService_pos)
    _ = 1 := pc.critLam_mul_meanBatch_mul_meanService

/-- Totalized arrival-rate rescaling returning `pc.scaleRate lam'` when
$0 < \lambda' < \lambda_{\mathrm{crit}}$ and `pc` otherwise. -/
def withRate (pc : PollingCircle) (lam' : ℝ) : PollingCircle := by
  classical
  exact if h : 0 < lam' ∧ lam' < pc.critLam then
    pc.scaleRate lam' h.1 (pc.mul_lt_one_of_lt_critLam h.2)
  else pc

/-- Definitional formula for `PollingCircle.withRate`. -/
theorem withRate_def (pc : PollingCircle) (lam' : ℝ) :
    pc.withRate lam' =
      (by classical exact if h : 0 < lam' ∧ lam' < pc.critLam then
        pc.scaleRate lam' h.1 (pc.mul_lt_one_of_lt_critLam h.2) else pc) := (rfl)

/-- On the subcritical interval `(0, pc.critLam)`, `pc.withRate lam'` agrees with
`pc.scaleRate`. -/
theorem withRate_eq_scaleRate (pc : PollingCircle) {lam' : ℝ}
    (h : lam' ∈ Set.Ioo (0 : ℝ) pc.critLam) :
    pc.withRate lam' = pc.scaleRate lam' h.1 (pc.mul_lt_one_of_lt_critLam h.2) := by
  classical
  rw [withRate_def]
  split_ifs with hc
  · rfl
  · exact False.elim (hc ⟨h.1, h.2⟩)

/-- Full-circle travel time `α` is preserved by `withRate`. -/
@[simp]
theorem withRate_α (pc : PollingCircle) (lam' : ℝ) : (pc.withRate lam').α = pc.α := by
  classical
  rw [withRate_def]; split_ifs <;> simp

/-- Batch-size law `batchLaw` is preserved by `withRate`. -/
@[simp]
theorem withRate_batchLaw (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').batchLaw = pc.batchLaw := by
  classical
  rw [withRate_def]; split_ifs <;> simp

/-- Service-time law `serviceLaw` is preserved by `withRate`. -/
@[simp]
theorem withRate_serviceLaw (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').serviceLaw = pc.serviceLaw := by
  classical
  rw [withRate_def]; split_ifs <;> simp

/-- Arrival location density `pi` is preserved by `withRate`. -/
@[simp]
theorem withRate_pi (pc : PollingCircle) (lam' : ℝ) : (pc.withRate lam').pi = pc.pi := by
  classical
  rw [withRate_def]; split_ifs <;> simp

/-- Mean batch size `meanBatch` is preserved by `withRate`. -/
@[simp]
theorem withRate_meanBatch (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').meanBatch = pc.meanBatch := by
  rw [meanBatch_def, withRate_batchLaw, ← meanBatch_def]

/-- Second batch-size moment `secondBatch` is preserved by `withRate`. -/
@[simp]
theorem withRate_secondBatch (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').secondBatch = pc.secondBatch := by
  rw [secondBatch_def, withRate_batchLaw, ← secondBatch_def]

/-- Second factorial batch-size moment `secondFactBatch` is preserved by `withRate`. -/
@[simp]
theorem withRate_secondFactBatch (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').secondFactBatch = pc.secondFactBatch := by
  rw [secondFactBatch_def, withRate_batchLaw, ← secondFactBatch_def]

/-- Expectation `invBatchSuccMean` is preserved by `withRate`. -/
@[simp]
theorem withRate_invBatchSuccMean (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').invBatchSuccMean = pc.invBatchSuccMean := by
  rw [invBatchSuccMean_def, withRate_batchLaw, ← invBatchSuccMean_def]

/-- Expectation `batchRatioMean` is preserved by `withRate`. -/
@[simp]
theorem withRate_batchRatioMean (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').batchRatioMean = pc.batchRatioMean := by
  rw [batchRatioMean_def, withRate_batchLaw, ← batchRatioMean_def]

/-- Mean service time `meanService` is preserved by `withRate`. -/
@[simp]
theorem withRate_meanService (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').meanService = pc.meanService := by
  rw [meanService_def, withRate_serviceLaw, ← meanService_def]

/-- Second service-time moment `secondService` is preserved by `withRate`. -/
@[simp]
theorem withRate_secondService (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').secondService = pc.secondService := by
  rw [secondService_def, withRate_serviceLaw, ← secondService_def]

/-- Mean residual service time `residualServiceMean` is preserved by `withRate`. -/
@[simp]
theorem withRate_residualServiceMean (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').residualServiceMean = pc.residualServiceMean := by
  rw [residualServiceMean_def, withRate_secondService, withRate_meanService,
    ← residualServiceMean_def]

/-- Arrival location CDF `arrivalCDF` is preserved by `withRate`. -/
@[simp]
theorem withRate_arrivalCDF (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').arrivalCDF = pc.arrivalCDF := by
  ext x
  rw [arrivalCDF_def, arrivalCDF_def, arrivalMeasure_def, arrivalMeasure_def, withRate_pi]

/-- Batch-size PGF `pgfK` is preserved by `withRate`. -/
@[simp]
theorem withRate_pgfK (pc : PollingCircle) (lam' : ℝ) : (pc.withRate lam').pgfK = pc.pgfK := by
  ext z
  rw [pgfK_def, pgfK_def, withRate_batchLaw]

/-- Derivative `pgfKDeriv` of the batch-size PGF is preserved by `withRate`. -/
@[simp]
theorem withRate_pgfKDeriv (pc : PollingCircle) (lam' : ℝ) :
    (pc.withRate lam').pgfKDeriv = pc.pgfKDeriv := by
  ext z
  rw [pgfKDeriv_def, pgfKDeriv_def, withRate_batchLaw]

/-- For `lam' ∈ Set.Ioo (0 : ℝ) pc.critLam`, `(pc.withRate lam').lam = lam'`. -/
theorem withRate_lam (pc : PollingCircle) {lam' : ℝ}
    (h : lam' ∈ Set.Ioo (0 : ℝ) pc.critLam) : (pc.withRate lam').lam = lam' := by
  rw [pc.withRate_eq_scaleRate h, scaleRate_lam]

/-- For `lam' ∈ Set.Ioo (0 : ℝ) pc.critLam`, `(pc.withRate lam').rho = lam' / pc.critLam`. -/
theorem withRate_rho (pc : PollingCircle) {lam' : ℝ}
    (h : lam' ∈ Set.Ioo (0 : ℝ) pc.critLam) : (pc.withRate lam').rho = lam' / pc.critLam := by
  rw [pc.withRate_eq_scaleRate h, scaleRate_rho, critLam_def, div_inv_eq_mul, mul_assoc]

/-- For `lam' ∈ Set.Ioo (0 : ℝ) pc.critLam`,
`(pc.withRate lam').rho = lam' * pc.meanBatch * pc.meanService`. -/
theorem withRate_rho_eq_mul (pc : PollingCircle) {lam' : ℝ}
    (h : lam' ∈ Set.Ioo (0 : ℝ) pc.critLam) :
    (pc.withRate lam').rho = lam' * pc.meanBatch * pc.meanService := by
  rw [pc.withRate_eq_scaleRate h, scaleRate_rho]

/-- Expanded server density formula under `pc.withRate lam'`. -/
theorem withRate_serverDensity (pc : PollingCircle) (lam' y : ℝ) :
    (pc.withRate lam').serverDensity y =
      (pc.withRate lam').rho * pc.pi y + (1 - (pc.withRate lam').rho) := by
  rw [serverDensity_def, withRate_pi]

/-- The subcritical interval `(0, pc.critLam)` is a right neighborhood of `0`. -/
theorem Ioo_zero_critLam_mem_nhdsGT (pc : PollingCircle) :
    Set.Ioo (0 : ℝ) pc.critLam ∈ 𝓝[>] (0 : ℝ) :=
  Ioo_mem_nhdsGT pc.critLam_pos

/-- The subcritical interval `(0, pc.critLam)` is a left neighborhood of `pc.critLam`. -/
theorem Ioo_zero_critLam_mem_nhdsLT (pc : PollingCircle) :
    Set.Ioo (0 : ℝ) pc.critLam ∈ 𝓝[<] pc.critLam :=
  Ioo_mem_nhdsLT pc.critLam_pos

/-- In light traffic $\lambda' \downarrow 0$, `(pc.withRate lam').lam → 0`. -/
theorem tendsto_withRate_lam_nhdsGT_zero (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').lam) (𝓝[>] 0) (𝓝 0) := by
  refine Tendsto.congr' ?_ (continuous_id.continuousWithinAt.tendsto)
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
  exact (pc.withRate_lam hlam').symm

/-- In heavy traffic $\lambda' \uparrow \lambda_{\mathrm{crit}}$,
`(pc.withRate lam').lam → pc.critLam`. -/
theorem tendsto_withRate_lam_nhdsLT_critLam (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').lam) (𝓝[<] pc.critLam) (𝓝 pc.critLam) := by
  refine Tendsto.congr' ?_ (continuous_id.continuousWithinAt.tendsto)
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsLT] with lam' hlam'
  exact (pc.withRate_lam hlam').symm

/-- In light traffic $\lambda' \downarrow 0$, the traffic intensity `(pc.withRate lam').rho`
converges to `0`. -/
theorem tendsto_withRate_rho_nhdsGT_zero (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').rho) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun lam' : ℝ ↦ lam' / pc.critLam) (𝓝[>] 0) (𝓝 (0 / pc.critLam)) :=
    (continuous_id.continuousWithinAt.tendsto).div_const pc.critLam
  rw [zero_div] at hid
  refine hid.congr' ?_
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
  exact (pc.withRate_rho hlam').symm

/-- In heavy traffic $\lambda' \uparrow \lambda_{\mathrm{crit}}$, the traffic intensity
`(pc.withRate lam').rho` converges to `1`. -/
theorem tendsto_withRate_rho_nhdsLT_critLam (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').rho) (𝓝[<] pc.critLam) (𝓝 1) := by
  have hid : Tendsto (fun lam' : ℝ ↦ lam' / pc.critLam) (𝓝[<] pc.critLam)
      (𝓝 (pc.critLam / pc.critLam)) :=
    (continuous_id.continuousWithinAt.tendsto).div_const pc.critLam
  rw [div_self pc.critLam_pos.ne'] at hid
  refine hid.congr' ?_
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsLT] with lam' hlam'
  exact (pc.withRate_rho hlam').symm

/-- In heavy traffic $\lambda' \uparrow \lambda_{\mathrm{crit}}$,
`1 - (pc.withRate lam').rho → 0`. -/
theorem tendsto_one_sub_withRate_rho_nhdsLT_critLam (pc : PollingCircle) :
    Tendsto (fun lam' ↦ 1 - (pc.withRate lam').rho) (𝓝[<] pc.critLam) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub pc.tendsto_withRate_rho_nhdsLT_critLam

end RateScaling

section GloballyGatedHeavyTraffic

private lemma one_sub_rho_mul_meanCycle (q : PollingCircle) :
    (1 - q.rho) * q.meanCycle = q.α := by
  rw [q.meanCycle_eq]
  have h1 : 1 - q.rho ≠ 0 := q.one_sub_rho_pos.ne'
  field_simp [h1]

private lemma one_sub_rho_sq_mul_secondCycle (q : PollingCircle) :
    (1 - q.rho) ^ 2 * q.secondCycle =
      ((1 - q.rho) * q.α ^ 2 + 2 * q.rho * q.α ^ 2 +
        q.rho * (q.secondService / q.meanService) * q.α +
        q.rho * (q.meanService * q.secondFactBatch / q.meanBatch) * q.α) / (1 + q.rho) := by
  have hmK : q.meanBatch ≠ 0 := q.meanBatch_pos.ne'
  have hmB : q.meanService ≠ 0 := q.meanService_pos.ne'
  have hlamK : q.lam * q.meanBatch = q.rho / q.meanService := by
    rw [q.rho_def]; field_simp [hmB]
  have hlamB2 : q.lam * q.meanService ^ 2 = q.rho * q.meanService / q.meanBatch := by
    rw [q.rho_def]; field_simp [hmK]
  rw [q.secondCycle_eq, q.meanCycle_eq, hlamK, hlamB2]
  have h1 : 1 - q.rho ≠ 0 := q.one_sub_rho_pos.ne'
  have h2 : 1 + q.rho ≠ 0 := by linarith [q.rho_pos]
  have h12 : 1 - q.rho ^ 2 ≠ 0 := by nlinarith [q.rho_pos, q.rho_lt_one]
  field_simp [h1, h2, h12, hmK, hmB]
  ring

/-- Heavy-traffic limit of the scaled globally gated mean cycle length
$(1 - \rho)\mathbb{E}[C] \to \alpha$. -/
theorem tendsto_heavyTraffic_meanCycle (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanCycle)
      (𝓝[<] pc.critLam) (𝓝 pc.α) :=
  tendsto_const_nhds.congr fun lam' ↦ by
    rw [one_sub_rho_mul_meanCycle (pc.withRate lam'), withRate_α]

/-- Heavy-traffic limit of the scaled globally gated second cycle moment
$(1 - \rho)^2 \mathbb{E}[C^2]$. -/
theorem tendsto_heavyTraffic_secondCycle (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) ^ 2 * (pc.withRate lam').secondCycle)
      (𝓝[<] pc.critLam)
      (𝓝 (pc.α ^ 2 + pc.secondService / (2 * pc.meanService) * pc.α +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) * pc.α)) := by
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) ^ 2 * (pc.withRate lam').secondCycle) =
      fun lam' ↦
        ((1 - (pc.withRate lam').rho) * pc.α ^ 2 + 2 * (pc.withRate lam').rho * pc.α ^ 2 +
          (pc.withRate lam').rho * (pc.secondService / pc.meanService) * pc.α +
          (pc.withRate lam').rho * (pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.α) /
          (1 + (pc.withRate lam').rho) := by
    ext lam'
    simpa only [withRate_α, withRate_secondService, withRate_meanService, withRate_secondFactBatch,
      withRate_meanBatch] using one_sub_rho_sq_mul_secondCycle (pc.withRate lam')
  rw [heq]
  have hnum : Tendsto (fun lam' ↦
      (1 - (pc.withRate lam').rho) * pc.α ^ 2 + 2 * (pc.withRate lam').rho * pc.α ^ 2 +
        (pc.withRate lam').rho * (pc.secondService / pc.meanService) * pc.α +
        (pc.withRate lam').rho * (pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.α)
      (𝓝[<] pc.critLam)
      (𝓝 (0 * pc.α ^ 2 + 2 * 1 * pc.α ^ 2 + 1 * (pc.secondService / pc.meanService) * pc.α +
        1 * (pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.α)) :=
    (((pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam.mul_const _).add
      ((tendsto_const_nhds.mul pc.tendsto_withRate_rho_nhdsLT_critLam).mul_const _)).add
      ((pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const _).mul_const _)).add
      ((pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const _).mul_const _)
  have hden : Tendsto (fun lam' ↦ 1 + (pc.withRate lam').rho) (𝓝[<] pc.critLam) (𝓝 (1 + 1)) :=
    tendsto_const_nhds.add pc.tendsto_withRate_rho_nhdsLT_critLam
  have hdiv := hnum.div hden (by norm_num)
  have hlim : (0 * pc.α ^ 2 + 2 * 1 * pc.α ^ 2 + 1 * (pc.secondService / pc.meanService) * pc.α +
      1 * (pc.meanService * pc.secondFactBatch / pc.meanBatch) * pc.α) / (1 + 1) =
      pc.α ^ 2 + pc.secondService / (2 * pc.meanService) * pc.α +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) * pc.α := by ring
  rwa [hlim] at hdiv

/-- Heavy-traffic limit of the scaled globally gated mean size-biased cycle length
$(1 - \rho)\mathbb{E}[C^*]$. -/
theorem tendsto_heavyTraffic_meanSizeBiasedCycle (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanSizeBiasedCycle)
      (𝓝[<] pc.critLam)
      (𝓝 (pc.α + pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch))) := by
  have heq :
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanSizeBiasedCycle) =
      fun lam' ↦ ((1 - (pc.withRate lam').rho) ^ 2 * (pc.withRate lam').secondCycle) / pc.α := by
    ext lam'
    have h1 : 1 - (pc.withRate lam').rho ≠ 0 := (pc.withRate lam').one_sub_rho_pos.ne'
    have hα : pc.α ≠ 0 := pc.hα.ne'
    rw [(pc.withRate lam').meanSizeBiasedCycle_eq, (pc.withRate lam').meanCycle_eq, withRate_α]
    field_simp [h1, hα]
  rw [heq]
  have hdiv := pc.tendsto_heavyTraffic_secondCycle.div_const pc.α
  have hlim : (pc.α ^ 2 + pc.secondService / (2 * pc.meanService) * pc.α +
      pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) * pc.α) / pc.α =
      pc.α + pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch) := by
    field_simp [pc.hα.ne']
  rwa [hlim] at hdiv

/-- Heavy-traffic limit of the scaled globally gated mean batch sojourn time
$(1 - \rho)\mathbb{E}[S^B]$. -/
theorem tendsto_heavyTraffic_meanGGBatchSojourn (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanGGBatchSojourn)
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.α + pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)) *
          (1 / 2 + pc.batchRatioMean))) := by
  let c₀ : ℝ := pc.meanService * pc.meanBatch + pc.α -
    pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x))
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanGGBatchSojourn) =
      fun lam' ↦ (1 - (pc.withRate lam').rho) * c₀ +
        ((1 - (pc.withRate lam').rho) * (pc.withRate lam').meanSizeBiasedCycle) *
          (1 / 2 + (pc.withRate lam').rho * pc.batchRatioMean) := by
    ext lam'
    have hres : (pc.withRate lam').meanResidualCycle =
        (1 / 2) * (pc.withRate lam').meanSizeBiasedCycle := by
      rw [(pc.withRate lam').meanResidualCycle_eq, (pc.withRate lam').meanSizeBiasedCycle_eq]; ring
    rw [(pc.withRate lam').meanGGBatchSojourn_eq, hres]
    simp only [withRate_meanService, withRate_meanBatch, withRate_α, withRate_pgfK,
      withRate_arrivalCDF, withRate_batchRatioMean, c₀]
    ring
  rw [heq]
  have h1 : Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * c₀) (𝓝[<] pc.critLam) (𝓝 0) := by
    simpa only [zero_mul] using pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam.mul_const c₀
  have h2 : Tendsto (fun lam' ↦ 1 / 2 + (pc.withRate lam').rho * pc.batchRatioMean)
      (𝓝[<] pc.critLam) (𝓝 (1 / 2 + 1 * pc.batchRatioMean)) :=
    tendsto_const_nhds.add (pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const _)
  simpa using h1.add (pc.tendsto_heavyTraffic_meanSizeBiasedCycle.mul h2)

/-- Heavy-traffic limit of the scaled globally gated mean time to delivery
$(1 - \rho)\mathbb{E}[D]$. -/
theorem tendsto_heavyTraffic_meanGGDelivery (pc : PollingCircle) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanGGDelivery)
      (𝓝[<] pc.critLam)
      (𝓝 ((3 / 2 : ℝ) * (pc.α + pc.secondService / (2 * pc.meanService) +
        pc.meanService * pc.secondFactBatch / (2 * pc.meanBatch)))) := by
  let c₀ : ℝ := pc.meanService * pc.meanBatch + pc.α
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').meanGGDelivery) =
      fun lam' ↦ (1 - (pc.withRate lam').rho) * c₀ +
        ((1 + 2 * (pc.withRate lam').rho) / 2) *
          ((1 - (pc.withRate lam').rho) * (pc.withRate lam').meanSizeBiasedCycle) := by
    ext lam'
    have hres : (pc.withRate lam').meanResidualCycle =
        (1 / 2) * (pc.withRate lam').meanSizeBiasedCycle := by
      rw [(pc.withRate lam').meanResidualCycle_eq, (pc.withRate lam').meanSizeBiasedCycle_eq]; ring
    rw [(pc.withRate lam').meanGGDelivery_eq, hres]
    simp only [withRate_meanService, withRate_meanBatch, withRate_α, c₀]
    ring
  rw [heq]
  have h1 : Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * c₀) (𝓝[<] pc.critLam) (𝓝 0) := by
    simpa only [zero_mul] using pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam.mul_const c₀
  have h2 : Tendsto (fun lam' ↦ (1 + 2 * (pc.withRate lam').rho) / 2)
      (𝓝[<] pc.critLam) (𝓝 ((1 + 2 * (1 : ℝ)) / 2)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul pc.tendsto_withRate_rho_nhdsLT_critLam)).div_const 2
  have hlim : (1 + 2 * (1 : ℝ)) / 2 = 3 / 2 := by norm_num
  rw [hlim] at h2
  simpa only [zero_add] using h1.add (h2.mul pc.tendsto_heavyTraffic_meanSizeBiasedCycle)

end GloballyGatedHeavyTraffic

section UniformCoupling

private abbrev unitSq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma measurableSet_unitSq : MeasurableSet unitSq :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurable_indicator_unitSq {g : ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (heq : ∀ p ∈ unitSq, g p.1 p.2 = F p) :
    Measurable (unitSq.indicator (Function.uncurry g)) := by
  have h : unitSq.indicator (Function.uncurry g) = unitSq.indicator F := by
    ext p; by_cases hp : p ∈ unitSq
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; exact heq p hp
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  rw [h]; exact hF.indicator measurableSet_unitSq

private lemma intervalIntegrable_pi_Icc (pc : PollingCircle) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable pc.pi volume a b :=
  pc.pi_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ha)
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hb))

private lemma abs_circleIntegral_le_circleIntegral_abs {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    |circleIntegral a b f| ≤ circleIntegral a b (fun u ↦ |f u|) := by
  have hstep {c d : ℝ} (hcd : c ≤ d) : |∫ x in c..d, f x| ≤ ∫ x in c..d, |f x| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hcd
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hab
  · exact hstep hab
  · exact (abs_add_le _ _).trans (add_le_add (hstep ha.2) (hstep hb.1))

private lemma intervalIntegrable_pi_mul_pair (pc : PollingCircle) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun w ↦ pc.pi w * (circleIntegral u w pc.pi + circleIntegral v w pc.pi))
      volume 0 1 := by
  have heq : (fun w ↦ pc.pi w * (circleIntegral u w pc.pi + circleIntegral v w pc.pi)) =
      fun w ↦ pc.pi w * circleIntegral u w pc.pi + pc.pi w * circleIntegral v w pc.pi := by
    ext w; ring
  rw [heq]
  exact (intervalIntegrable_mul_circleIntegral hu pc.pi_intervalIntegrable
    pc.pi_intervalIntegrable).add (intervalIntegrable_mul_circleIntegral hv
    pc.pi_intervalIntegrable pc.pi_intervalIntegrable)

/-- Closed-form uniform-arrival batch-excess spread function
$f_K^U(x, y) = \frac{\rho}{1 - \rho} \frac{\mathbb{E}[K(K-1)]}{\mathbb{E}[K]} d(x, y)$. -/
def fKUniform (pc : PollingCircle) (x y : ℝ) : ℝ :=
  (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch) * circleDist x y

/-- Definitional formula for `PollingCircle.fKUniform`. -/
theorem fKUniform_def (pc : PollingCircle) (x y : ℝ) :
    pc.fKUniform x y =
      (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch) * circleDist x y := (rfl)

/-- `PollingCircle.fKUniform` belongs to `BddMeasIcc2`. -/
theorem bddMeasIcc2_fKUniform (pc : PollingCircle) : BddMeasIcc2 pc.fKUniform := by
  have hm_cd := measurable_indicator_circleIntegral (intervalIntegrable_const (c := (1 : ℝ)))
  let c : ℝ := (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch)
  have hc0 : 0 ≤ c :=
    mul_nonneg (div_nonneg pc.rho_pos.le pc.one_sub_rho_pos.le)
      (div_nonneg pc.secondFactBatch_nonneg pc.meanBatch_pos.le)
  refine (bddMeasIcc2_iff pc.fKUniform).mpr ⟨measurable_indicator_unitSq
      (F := fun p ↦ c * unitSq.indicator (fun q : ℝ × ℝ ↦ circleIntegral q.1 q.2 (fun _ ↦ 1)) p)
      (measurable_const.mul hm_cd) (fun p hp ↦ by
        rw [Set.indicator_of_mem hp, circleIntegral_const_one, fKUniform_def]),
    c, fun x hx y hy ↦ ?_⟩
  rw [fKUniform_def, abs_of_nonneg (mul_nonneg hc0 (circleDist_nonneg hx hy))]
  exact mul_le_of_le_one_right hc0 (circleDist_le_one hx hy)

private lemma circleIntegral_circleDist_add {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    circleIntegral x y (fun u ↦ circleDist x u + circleDist y u) = circleDist x y := by
  simpa using circleIntegral_symm_fubini hx hy (intervalIntegrable_const (c := (1 : ℝ)))

/-- Under uniform arrivals ($\pi \equiv 1$ on `[0, 1]`), `pc.gKSolution` equals
`pc.fKUniform` on `[0, 1]^2`. -/
theorem gKSolution_eq_fKUniform_of_pi_eq_one (pc : PollingCircle)
    (hpi : ∀ x ∈ Set.Icc (0 : ℝ) 1, pc.pi x = 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.gKSolution x y = pc.fKUniform x y := by
  have hsol : pc.IsPicardSolution pc.bK pc.fKUniform :=
    (pc.isPicardSolution_iff pc.bK pc.fKUniform).mpr fun u hu v hv ↦ by
      have hsd : ∀ w ∈ Set.Icc (0 : ℝ) 1, pc.serverDensity w = 1 := fun w hw ↦ by
        rw [pc.serverDensity_def, hpi w hw]; ring
      have hbK_eq : pc.bK u v = (pc.rho * pc.secondFactBatch / pc.meanBatch) * circleDist u v := by
        rw [pc.bK_def, hpi v hv, circleIntegral_congr_Icc hu hv hsd, circleIntegral_const_one]
        ring
      have hkern_eq : pc.picardKernel pc.fKUniform u v =
          pc.rho * ((pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch)) *
            circleDist u v := by
        rw [pc.picardKernel_def, hpi v hv, mul_one,
          circleIntegral_congr_Icc hu hv (fun w _ ↦ by
            rw [fKUniform_def, fKUniform_def]; ring :
            ∀ w ∈ Set.Icc (0 : ℝ) 1, pc.fKUniform u w + pc.fKUniform v w =
              ((pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch)) *
                (circleDist u w + circleDist v w)),
          circleIntegral_smul, circleIntegral_circleDist_add hu hv]
        ring
      rw [pc.picardStep_def, hkern_eq, hbK_eq, pc.fKUniform_def]
      have h1 : 1 - pc.rho ≠ 0 := pc.one_sub_rho_pos.ne'
      have hmK : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
      field_simp [h1, hmK]
      ring
  rw [pc.gKSolution_def]
  exact (pc.eq_picardLimit_of_isPicardSolution pc.bddMeasIcc2_bK pc.bddMeasIcc2_fKUniform
    hsol hx hy).symm

/-- Under uniform arrivals ($\pi \equiv 1$ on `[0, 1]`), both `pc.gKSolution` and `pc.fKSolution`
equal `pc.fKUniform` on `[0, 1]^2`. -/
theorem fKSolution_eq_fKUniform_of_pi_eq_one (pc : PollingCircle)
    (hpi : ∀ x ∈ Set.Icc (0 : ℝ) 1, pc.pi x = 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.gKSolution x y = pc.fKUniform x y ∧ pc.fKSolution x y = pc.fKUniform x y := by
  have hg := pc.gKSolution_eq_fKUniform_of_pi_eq_one hpi hx hy
  refine ⟨hg, ?_⟩
  have hsd : pc.serverDensity y = 1 := by rw [pc.serverDensity_def, hpi y hy]; ring
  rw [pc.fKSolution_def, pc.fOfG_def, hpi x hx, hsd, one_mul, div_one, hg]

/-- Coupled uniform-arrival reference kernel
$\tilde{f}_K^U(x, y) = \pi(y) \frac{\rho}{1 - \rho} \frac{\mathbb{E}[K(K-1)]}{\mathbb{E}[K]}
\int_x^{y*} \pi(u)\,\mathrm{d}u$, well-defined unconditionally without strict positivity of `pi`. -/
def gKUniformCoupled (pc : PollingCircle) (x y : ℝ) : ℝ :=
  pc.pi y * (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch) *
    circleIntegral x y pc.pi

/-- Definitional formula for `PollingCircle.gKUniformCoupled`. -/
theorem gKUniformCoupled_def (pc : PollingCircle) (x y : ℝ) :
    pc.gKUniformCoupled x y =
      pc.pi y * (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch) *
        circleIntegral x y pc.pi := (rfl)

/-- `PollingCircle.gKUniformCoupled` belongs to `BddMeasIcc2`. -/
theorem bddMeasIcc2_gKUniformCoupled (pc : PollingCircle) : BddMeasIcc2 pc.gKUniformCoupled := by
  have hm_ci := measurable_indicator_circleIntegral pc.pi_intervalIntegrable
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  let c : ℝ := (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch)
  have hc0 : 0 ≤ c :=
    mul_nonneg (div_nonneg pc.rho_pos.le pc.one_sub_rho_pos.le)
      (div_nonneg pc.secondFactBatch_nonneg pc.meanBatch_pos.le)
  refine (bddMeasIcc2_iff pc.gKUniformCoupled).mpr ⟨measurable_indicator_unitSq
      (F := fun p ↦ pc.pi p.2 * c *
        unitSq.indicator (fun q : ℝ × ℝ ↦ circleIntegral q.1 q.2 pc.pi) p)
      (((pc.hpi_meas.comp measurable_snd).mul measurable_const).mul hm_ci) (fun p hp ↦ by
        rw [Set.indicator_of_mem hp, gKUniformCoupled_def]; ring),
    M * c, fun x hx y hy ↦ ?_⟩
  have hci : circleIntegral x y pc.pi ≤ 1 :=
    (circleIntegral_le_integral_zero_one hx hy pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int
  have hpi_nn := pc.hpi_nonneg y hy
  have hci_nn := circleIntegral_nonneg hx hy pc.hpi_nonneg
  rw [gKUniformCoupled_def,
    abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpi_nn (div_nonneg pc.rho_pos.le
      pc.one_sub_rho_pos.le)) (div_nonneg pc.secondFactBatch_nonneg pc.meanBatch_pos.le)) hci_nn)]
  calc pc.pi y * (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch) *
        circleIntegral x y pc.pi
      ≤ pc.pi y * c * 1 := by
        rw [mul_assoc (pc.pi y)]
        exact mul_le_mul_of_nonneg_left hci (mul_nonneg hpi_nn hc0)
    _ ≤ M * c := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM y hy)) hc0

private lemma arrivalCDF_lt_of_lt (pc : PollingCircle)
    (hpi : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < pc.pi z)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x < y) :
    pc.arrivalCDF x < pc.arrivalCDF y := by
  rw [pc.arrivalCDF_eq_integral hx, pc.arrivalCDF_eq_integral hy]
  have h0x := pc.intervalIntegrable_pi_Icc ⟨le_rfl, zero_le_one⟩ hx
  have hxy_int := pc.intervalIntegrable_pi_Icc hx hy
  have hpos : 0 < ∫ t in x..y, pc.pi t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hxy_int
      (fun z hz ↦ hpi z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩) hxy
  linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxy_int]

private lemma circleIntegral_pi_eq_circleDist_arrivalCDF (pc : PollingCircle)
    (hpi : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < pc.pi z)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    circleIntegral x y pc.pi = circleDist (pc.arrivalCDF x) (pc.arrivalCDF y) := by
  have h0x := pc.intervalIntegrable_pi_Icc ⟨le_rfl, zero_le_one⟩ hx
  by_cases hxy : x ≤ y
  · have hxy_int := pc.intervalIntegrable_pi_Icc hx hy
    rw [circleIntegral_of_le hxy, circleDist_of_le (pc.monotone_arrivalCDF hxy),
      pc.arrivalCDF_eq_integral hx, pc.arrivalCDF_eq_integral hy]
    linarith [intervalIntegral.integral_add_adjacent_intervals h0x hxy_int]
  · have hyx : y < x := lt_of_not_ge hxy
    have hlt_cdf : pc.arrivalCDF y < pc.arrivalCDF x := pc.arrivalCDF_lt_of_lt hpi hy hx hyx
    have hx1 := pc.intervalIntegrable_pi_Icc hx ⟨zero_le_one, le_rfl⟩
    rw [circleIntegral_of_lt hyx, circleDist_of_lt hlt_cdf,
      pc.arrivalCDF_eq_integral hx, pc.arrivalCDF_eq_integral hy]
    linarith [intervalIntegral.integral_add_adjacent_intervals h0x hx1, pc.hpi_int]

/-- When `pi` is strictly positive on `(0, 1)`, `pc.gKUniformCoupled x y` equals
`pc.pi y * pc.fKUniform (pc.arrivalCDF x) (pc.arrivalCDF y)` on `[0, 1]^2`. -/
theorem gKUniformCoupled_eq_pi_mul_fKUniform_arrivalCDF (pc : PollingCircle)
    (hpi : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < pc.pi z)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.gKUniformCoupled x y = pc.pi y * pc.fKUniform (pc.arrivalCDF x) (pc.arrivalCDF y) := by
  rw [gKUniformCoupled_def, fKUniform_def, pc.circleIntegral_pi_eq_circleDist_arrivalCDF hpi hx hy]
  ring

/-- `PollingCircle.gKUniformCoupled` solves the Picard integral equation with driving term
`(pc.rho * pc.secondFactBatch / pc.meanBatch) * pc.pi y * circleIntegral x y pc.pi`
unconditionally for every `PollingCircle`. -/
theorem isPicardSolution_gKUniformCoupled (pc : PollingCircle) :
    pc.IsPicardSolution
      (fun x y ↦ (pc.rho * pc.secondFactBatch / pc.meanBatch) * pc.pi y *
        circleIntegral x y pc.pi)
      pc.gKUniformCoupled :=
  (pc.isPicardSolution_iff _ _).mpr fun x hx y hy ↦ by
    let c : ℝ := (pc.rho / (1 - pc.rho)) * (pc.secondFactBatch / pc.meanBatch)
    have hkern : pc.picardKernel pc.gKUniformCoupled x y =
        pc.rho * pc.pi y * c * circleIntegral x y pc.pi := by
      rw [pc.picardKernel_def, circleIntegral_congr_Icc hx hy (fun ν _ ↦ by
          rw [gKUniformCoupled_def, gKUniformCoupled_def]; dsimp only [c]; ring :
          ∀ ν ∈ Set.Icc (0 : ℝ) 1, pc.gKUniformCoupled x ν + pc.gKUniformCoupled y ν =
            c * (pc.pi ν * (circleIntegral x ν pc.pi + circleIntegral y ν pc.pi))),
        circleIntegral_smul, circleIntegral_symm_fubini hx hy pc.pi_intervalIntegrable,
        pc.hpi_int, one_mul]
      ring
    rw [pc.picardStep_def, hkern, pc.gKUniformCoupled_def]
    dsimp only [c]
    have h1 : 1 - pc.rho ≠ 0 := pc.one_sub_rho_pos.ne'
    have hmK : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
    field_simp [h1, hmK]
    ring

/-- Sharp unconditional uniform-coupling bound on `[0, 1]^2`:
`|pc.gKSolution x y - pc.gKUniformCoupled x y| ≤
(1 + pc.rho) * pc.pi y * (pc.rho * pc.secondFactBatch / pc.meanBatch)`. -/
theorem abs_gKSolution_sub_gKUniformCoupled_le (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.gKSolution x y - pc.gKUniformCoupled x y| ≤
      (1 + pc.rho) * pc.pi y * (pc.rho * pc.secondFactBatch / pc.meanBatch) := by
  let h : ℝ → ℝ → ℝ := fun u v ↦ pc.gKSolution u v - pc.gKUniformCoupled u v
  let bU : ℝ → ℝ → ℝ := fun u v ↦
    (pc.rho * pc.secondFactBatch / pc.meanBatch) * pc.pi v * circleIntegral u v pc.pi
  let bDiff : ℝ → ℝ → ℝ := fun u v ↦ pc.bK u v - bU u v
  let c : ℝ := pc.rho * pc.secondFactBatch / pc.meanBatch
  let B : ℝ := (1 - pc.rho) * c
  have hc0 : 0 ≤ c :=
    div_nonneg (mul_nonneg pc.rho_pos.le pc.secondFactBatch_nonneg) pc.meanBatch_pos.le
  have hB0 : 0 ≤ B := mul_nonneg pc.one_sub_rho_pos.le hc0
  have hbU_bm : BddMeasIcc2 bU := by
    have hm_ci := measurable_indicator_circleIntegral pc.pi_intervalIntegrable
    obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
    refine (bddMeasIcc2_iff bU).mpr ⟨measurable_indicator_unitSq
        (F := fun p ↦ c * pc.pi p.2 *
          unitSq.indicator (fun q : ℝ × ℝ ↦ circleIntegral q.1 q.2 pc.pi) p)
        ((measurable_const.mul (pc.hpi_meas.comp measurable_snd)).mul hm_ci)
        (fun p hp ↦ by rw [Set.indicator_of_mem hp]),
      c * M, fun u hu v hv ↦ ?_⟩
    have hci : circleIntegral u v pc.pi ≤ 1 :=
      (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable
        pc.hpi_nonneg).trans_eq pc.hpi_int
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc0 (pc.hpi_nonneg v hv))
      (circleIntegral_nonneg hu hv pc.hpi_nonneg))]
    calc c * pc.pi v * circleIntegral u v pc.pi
        ≤ c * pc.pi v * 1 := mul_le_mul_of_nonneg_left hci (mul_nonneg hc0 (pc.hpi_nonneg v hv))
      _ ≤ c * M := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM v hv)) hc0
  have hbDiff_bm : BddMeasIcc2 bDiff := pc.bddMeasIcc2_bK.sub hbU_bm
  have hh_bm : BddMeasIcc2 h := pc.bddMeasIcc2_gKSolution.sub pc.bddMeasIcc2_gKUniformCoupled
  have hbDiff_eq : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      bDiff u v = B * pc.pi v * (circleDist u v - circleIntegral u v pc.pi) := fun u hu v hv ↦ by
    have hsd : circleIntegral u v pc.serverDensity =
        pc.rho * circleIntegral u v pc.pi + (1 - pc.rho) * circleDist u v := by
      have heq : pc.serverDensity = fun w ↦ pc.rho * pc.pi w + (1 - pc.rho) * (1 : ℝ) := by
        ext w; rw [pc.serverDensity_def]; ring
      rw [heq, circleIntegral_add hu hv (pc.pi_intervalIntegrable.const_mul _)
          (intervalIntegrable_const.const_mul _),
        circleIntegral_smul, circleIntegral_smul, circleIntegral_const_one]
    dsimp only [bDiff, bU, B, c]
    rw [pc.bK_def, hsd]
    ring
  have hbDiff_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |bDiff u v| ≤ B * pc.pi v := fun u hu v hv ↦ by
    have hcd0 := circleDist_nonneg hu hv
    have hcd1 := circleDist_le_one hu hv
    have hci0 := circleIntegral_nonneg hu hv pc.hpi_nonneg
    have hci1 : circleIntegral u v pc.pi ≤ 1 :=
      (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
        pc.hpi_int
    have hdiff_abs : |circleDist u v - circleIntegral u v pc.pi| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hbDiff_eq u hu v hv, abs_mul, abs_mul, abs_of_nonneg hB0,
      abs_of_nonneg (pc.hpi_nonneg v hv)]
    exact mul_le_of_le_one_right (mul_nonneg hB0 (pc.hpi_nonneg v hv)) hdiff_abs
  have hh_sol : pc.IsPicardSolution bDiff h :=
    (pc.isPicardSolution_iff bDiff h).mpr fun u hu v hv ↦ by
      have h1 := (pc.isPicardSolution_iff _ _).mp pc.isPicardSolution_gKSolution u hu v hv
      have h2 := (pc.isPicardSolution_iff _ _).mp pc.isPicardSolution_gKUniformCoupled u hu v hv
      rw [pc.picardStep_def] at h1 h2
      have hkern_sub : pc.picardKernel pc.gKSolution u v -
          pc.picardKernel pc.gKUniformCoupled u v = pc.picardKernel h u v := by
        have hi1 := (pc.bddMeasIcc2_gKSolution.intervalIntegrable_right hu).add
          (pc.bddMeasIcc2_gKSolution.intervalIntegrable_right hv)
        have hi2 := (pc.bddMeasIcc2_gKUniformCoupled.intervalIntegrable_right hu).add
          (pc.bddMeasIcc2_gKUniformCoupled.intervalIntegrable_right hv)
        rw [pc.picardKernel_def, pc.picardKernel_def, pc.picardKernel_def, ← mul_sub,
          ← circleIntegral_sub hu hv hi1 hi2]
        exact congrArg _ (circleIntegral_congr_Icc hu hv fun _ _ ↦ by dsimp only [h]; ring)
      rw [pc.picardStep_def]
      dsimp only [h, bDiff] at hkern_sub ⊢
      linarith [hkern_sub]
  have hh_lim : h x y = pc.picardLimit bDiff x y :=
    pc.eq_picardLimit_of_isPicardSolution hbDiff_bm hh_bm hh_sol hx hy
  let d : ℕ → ℝ → ℝ → ℝ := fun k u v ↦
    pc.picardIter bDiff (fun _ _ ↦ 0) (k + 1) u v - pc.picardIter bDiff (fun _ _ ↦ 0) k u v
  have hd_bm : ∀ k : ℕ, BddMeasIcc2 (d k) := fun k ↦
    (pc.bddMeasIcc2_picardIter hbDiff_bm BddMeasIcc2.zero (k + 1)).sub
      (pc.bddMeasIcc2_picardIter hbDiff_bm BddMeasIcc2.zero k)
  have hd0_eq : ∀ u v : ℝ, d 0 u v = bDiff u v := fun u v ↦ by
    dsimp only [d]
    rw [picardIter_succ, picardIter_zero, picardStep_def, picardKernel_def, circleIntegral_def]
    split_ifs <;> simp
  have hd_succ : ∀ k : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      d (k + 1) u v = pc.picardKernel (d k) u v := fun k u hu v hv ↦ by
    dsimp only [d]
    have hk1 := pc.bddMeasIcc2_picardIter hbDiff_bm BddMeasIcc2.zero (k + 1)
    have hk0 := pc.bddMeasIcc2_picardIter hbDiff_bm BddMeasIcc2.zero k
    have hi1 : IntervalIntegrable
        (fun w ↦ pc.picardStep bDiff (pc.picardIter bDiff (fun _ _ ↦ 0) k) u w +
          pc.picardStep bDiff (pc.picardIter bDiff (fun _ _ ↦ 0) k) v w) volume 0 1 := by
      simpa only [← picardIter_succ] using
        (hk1.intervalIntegrable_right hu).add (hk1.intervalIntegrable_right hv)
    have hi2 := (hk0.intervalIntegrable_right hu).add (hk0.intervalIntegrable_right hv)
    rw [picardIter_succ, picardIter_succ, picardStep_def, picardStep_def, add_sub_add_right_eq_sub,
      picardKernel_def, picardKernel_def, picardKernel_def, ← mul_sub,
      ← circleIntegral_sub hu hv hi1 hi2]
    exact congrArg _ (circleIntegral_congr_Icc hu hv fun _ _ ↦ by ring)
  have hd_bound : ∀ k : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |d (k + 1) u v| ≤ 2 * pc.rho ^ (k + 1) * B * pc.pi v * circleIntegral u v pc.pi := by
    intro k
    induction k with
    | zero =>
      intro u hu v hv
      rw [hd_succ 0 u hu v hv, pc.picardKernel_def, abs_mul, abs_mul, abs_of_pos pc.rho_pos,
        abs_of_nonneg (pc.hpi_nonneg v hv)]
      have hci : |circleIntegral u v (fun w ↦ d 0 u w + d 0 v w)| ≤
          circleIntegral u v (fun w ↦ (2 * B) * pc.pi w) :=
        (abs_circleIntegral_le_circleIntegral_abs hu hv _).trans (circleIntegral_mono hu hv
          (((hd_bm 0).intervalIntegrable_right hu).add
            ((hd_bm 0).intervalIntegrable_right hv)).norm
          (pc.pi_intervalIntegrable.const_mul _) fun w hw ↦ by
            rw [hd0_eq u w, hd0_eq v w]
            linarith [abs_add_le (bDiff u w) (bDiff v w), hbDiff_le u hu w hw, hbDiff_le v hv w hw])
      rw [circleIntegral_smul] at hci
      calc pc.rho * pc.pi v * |circleIntegral u v (fun w ↦ d 0 u w + d 0 v w)|
          ≤ pc.rho * pc.pi v * (2 * B * circleIntegral u v pc.pi) :=
            mul_le_mul_of_nonneg_left hci (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg v hv))
        _ = 2 * pc.rho ^ (0 + 1) * B * pc.pi v * circleIntegral u v pc.pi := by ring
    | succ k ih =>
      intro u hu v hv
      rw [hd_succ (k + 1) u hu v hv, pc.picardKernel_def, abs_mul, abs_mul, abs_of_pos pc.rho_pos,
        abs_of_nonneg (pc.hpi_nonneg v hv)]
      have hci : |circleIntegral u v (fun w ↦ d (k + 1) u w + d (k + 1) v w)| ≤
          circleIntegral u v (fun w ↦ (2 * pc.rho ^ (k + 1) * B) *
            (pc.pi w * (circleIntegral u w pc.pi + circleIntegral v w pc.pi))) :=
        (abs_circleIntegral_le_circleIntegral_abs hu hv _).trans (circleIntegral_mono hu hv
          (((hd_bm (k + 1)).intervalIntegrable_right hu).add
            ((hd_bm (k + 1)).intervalIntegrable_right hv)).norm
          ((pc.intervalIntegrable_pi_mul_pair hu hv).const_mul _) fun w hw ↦ by
            linarith [abs_add_le (d (k + 1) u w) (d (k + 1) v w), ih u hu w hw, ih v hv w hw])
      rw [circleIntegral_smul, circleIntegral_symm_fubini hu hv pc.pi_intervalIntegrable,
        pc.hpi_int, one_mul] at hci
      calc pc.rho * pc.pi v * |circleIntegral u v (fun w ↦ d (k + 1) u w + d (k + 1) v w)|
          ≤ pc.rho * pc.pi v * (2 * pc.rho ^ (k + 1) * B * circleIntegral u v pc.pi) :=
            mul_le_mul_of_nonneg_left hci (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg v hv))
        _ = 2 * pc.rho ^ (k + 1 + 1) * B * pc.pi v * circleIntegral u v pc.pi := by
            rw [pow_succ]; ring
  let C₂ : ℝ := 2 * pc.rho * B * pc.pi y * circleIntegral x y pc.pi
  have hd_tail_bd : ∀ k : ℕ, |d (k + 1) x y| ≤ C₂ * pc.rho ^ k := fun k ↦
    (hd_bound k x hx y hy).trans_eq (by dsimp only [C₂]; rw [pow_succ']; ring)
  have hd_tail_sum : Summable (fun k : ℕ ↦ d (k + 1) x y) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_left
      C₂) fun k ↦ by simpa only [Real.norm_eq_abs] using hd_tail_bd k
  have hd_sum : Summable (fun k : ℕ ↦ d k x y) := (summable_nat_add_iff 1).mp hd_tail_sum
  have htsum_eq : h x y = d 0 x y + ∑' k : ℕ, d (k + 1) x y := by
    rw [hh_lim, pc.picardLimit_def]
    exact hd_sum.tsum_eq_zero_add
  have htail_le : |∑' k : ℕ, d (k + 1) x y| ≤
      2 * pc.rho * B * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) := by
    calc |∑' k : ℕ, d (k + 1) x y| = ‖∑' k : ℕ, d (k + 1) x y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖d (k + 1) x y‖ := norm_tsum_le_tsum_norm hd_tail_sum.norm
      _ ≤ ∑' k : ℕ, C₂ * pc.rho ^ k :=
          Summable.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hd_tail_bd k)
            hd_tail_sum.norm
              ((summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_left C₂)
      _ = C₂ * (1 - pc.rho)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one]
      _ = 2 * pc.rho * B * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) := by
          dsimp only [C₂]; ring
  have hci_le : circleIntegral x y pc.pi ≤ 1 :=
    (circleIntegral_le_integral_zero_one hx hy pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int
  have htail_le2 : 2 * pc.rho * B * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) ≤
      2 * pc.rho * pc.pi y * c := by
    have hnn : 0 ≤ 2 * pc.rho * B * pc.pi y :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) hB0) (pc.hpi_nonneg y hy)
    calc 2 * pc.rho * B * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho)
        ≤ 2 * pc.rho * B * pc.pi y * 1 / (1 - pc.rho) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hci_le hnn) pc.one_sub_rho_pos.le
      _ = 2 * pc.rho * pc.pi y * c := by
          dsimp only [B]; have h1 := pc.one_sub_rho_pos.ne'; field_simp [h1]
  have hd0_le : |d 0 x y| ≤ B * pc.pi y := by rw [hd0_eq]; exact hbDiff_le x hx y hy
  have hcomb : B * pc.pi y + 2 * pc.rho * pc.pi y * c = (1 + pc.rho) * pc.pi y * c := by
    dsimp only [B]; ring
  change |h x y| ≤ _
  rw [htsum_eq]
  linarith [abs_add_le (d 0 x y) (∑' k : ℕ, d (k + 1) x y)]

/-- Uniform-coupling Lemma: when `pi` is strictly positive on `[0, 1]`, for all
`x, y ∈ Set.Icc (0 : ℝ) 1`,
`|(pc.serverDensity y * pc.fKSolution x y) / pc.pi x -
pc.pi y * pc.fKUniform (pc.arrivalCDF x) (pc.arrivalCDF y)| ≤
(1 + pc.rho) * pc.pi y * (pc.rho * pc.secondFactBatch / pc.meanBatch)`. -/
theorem abs_fKSolution_div_pi_sub_fKUniform_le (pc : PollingCircle)
    (hpi : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < pc.pi z)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(pc.serverDensity y * pc.fKSolution x y) / pc.pi x -
      pc.pi y * pc.fKUniform (pc.arrivalCDF x) (pc.arrivalCDF y)| ≤
      (1 + pc.rho) * pc.pi y * (pc.rho * pc.secondFactBatch / pc.meanBatch) := by
  have hsd : (pc.serverDensity y * pc.fKSolution x y) / pc.pi x = pc.gKSolution x y := by
    rw [pc.fKSolution_def, pc.serverDensity_mul_fOfG _ x hy, mul_div_cancel_left₀ _ (hpi x hx).ne']
  rw [hsd, ← pc.gKUniformCoupled_eq_pi_mul_fKUniform_arrivalCDF
    (fun z hz ↦ hpi z ⟨hz.1.le, hz.2.le⟩) hx hy]
  exact pc.abs_gKSolution_sub_gKUniformCoupled_le hx hy

end UniformCoupling

section HeavyTrafficSpreadLimits

private lemma tendsto_withRate_serverDensity_pointwise (pc : PollingCircle) (y : ℝ) :
    Tendsto (fun lam' ↦ (pc.withRate lam').serverDensity y)
      (𝓝[<] pc.critLam) (𝓝 (pc.pi y)) := by
  have heq_sd : (fun lam' ↦ (pc.withRate lam').serverDensity y) =
      fun lam' ↦ (pc.withRate lam').rho * pc.pi y + (1 - (pc.withRate lam').rho) :=
    funext fun lam' ↦ pc.withRate_serverDensity lam' y
  rw [heq_sd]
  simpa using (pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const (pc.pi y)).add
    pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam

private lemma tendsto_circleIntegral_withRate_serverDensity (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ circleIntegral x y (pc.withRate lam').serverDensity)
      (𝓝[<] pc.critLam) (𝓝 (circleIntegral x y pc.pi)) := by
  have heq_ci : (fun lam' ↦ circleIntegral x y (pc.withRate lam').serverDensity) =
      fun lam' ↦ (pc.withRate lam').rho * circleIntegral x y pc.pi +
        (1 - (pc.withRate lam').rho) * circleDist x y := by
    ext lam'
    have hfn : (pc.withRate lam').serverDensity =
        fun u ↦ (pc.withRate lam').rho * pc.pi u + (1 - (pc.withRate lam').rho) * (1 : ℝ) := by
      ext u; rw [pc.withRate_serverDensity]; ring
    rw [hfn, circleIntegral_add hx hy (pc.pi_intervalIntegrable.const_mul _)
        (intervalIntegrable_const.const_mul _),
      circleIntegral_smul, circleIntegral_smul, circleIntegral_const_one]
  rw [heq_ci]
  simpa using (pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const (circleIntegral x y pc.pi)).add
    (pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam.mul_const (circleDist x y))

/-- Uniform upper bound `|(1 - pc.rho) * pc.gKSolution x y| ≤ 3 * pc.pi y *
(pc.secondFactBatch / pc.meanBatch)` on `[0, 1]^2`. -/
theorem abs_one_sub_rho_mul_gKSolution_le (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - pc.rho) * pc.gKSolution x y| ≤
      3 * pc.pi y * (pc.secondFactBatch / pc.meanBatch) := by
  let r : ℝ := pc.secondFactBatch / pc.meanBatch
  have hr0 : 0 ≤ r := div_nonneg pc.secondFactBatch_nonneg pc.meanBatch_pos.le
  have hpi_nn : 0 ≤ pc.pi y := pc.hpi_nonneg y hy
  have hci_nn : 0 ≤ circleIntegral x y pc.pi := circleIntegral_nonneg hx hy pc.hpi_nonneg
  have hci_le : circleIntegral x y pc.pi ≤ 1 :=
    (circleIntegral_le_integral_zero_one hx hy pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int
  have hcoupled_eq : (1 - pc.rho) * pc.gKUniformCoupled x y =
      pc.rho * r * pc.pi y * circleIntegral x y pc.pi := by
    rw [pc.gKUniformCoupled_def]
    field_simp [pc.one_sub_rho_pos.ne']
    dsimp only [r]; ring
  have hcoupled_le : |(1 - pc.rho) * pc.gKUniformCoupled x y| ≤ pc.pi y * r := by
    rw [hcoupled_eq, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg pc.rho_pos.le hr0) hpi_nn)
      hci_nn)]
    calc pc.rho * r * pc.pi y * circleIntegral x y pc.pi
        ≤ 1 * r * pc.pi y * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right pc.rho_lt_one.le hr0) hpi_nn)
            hci_le hci_nn (mul_nonneg (mul_nonneg zero_le_one hr0) hpi_nn)
      _ = pc.pi y * r := by ring
  have hdiff_le : |(1 - pc.rho) * (pc.gKSolution x y - pc.gKUniformCoupled x y)| ≤
      2 * pc.pi y * r := by
    rw [abs_mul, abs_of_pos pc.one_sub_rho_pos]
    calc (1 - pc.rho) * |pc.gKSolution x y - pc.gKUniformCoupled x y|
        ≤ (1 - pc.rho) * ((1 + pc.rho) * pc.pi y * (pc.rho * pc.secondFactBatch / pc.meanBatch)) :=
          mul_le_mul_of_nonneg_left (pc.abs_gKSolution_sub_gKUniformCoupled_le hx hy)
            pc.one_sub_rho_pos.le
      _ ≤ 1 * (2 * pc.pi y * (1 * r)) := by
          have h1 : 1 - pc.rho ≤ 1 := by linarith [pc.rho_pos]
          have h2 : 1 + pc.rho ≤ 2 := by linarith [pc.rho_lt_one]
          have h3 : pc.rho * pc.secondFactBatch / pc.meanBatch ≤ 1 * r := by
            dsimp only [r]
            rw [mul_div_assoc]
            exact (mul_le_of_le_one_left hr0 pc.rho_lt_one.le).trans_eq (one_mul r).symm
          have h4 : (1 + pc.rho) * pc.pi y * (pc.rho * pc.secondFactBatch / pc.meanBatch) ≤
              2 * pc.pi y * (1 * r) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 hpi_nn) h3
              (div_nonneg (mul_nonneg pc.rho_pos.le pc.secondFactBatch_nonneg) pc.meanBatch_pos.le)
              (mul_nonneg zero_le_two hpi_nn)
          exact mul_le_mul h1 h4
            (mul_nonneg (mul_nonneg (by linarith [pc.rho_pos]) hpi_nn)
              (div_nonneg (mul_nonneg pc.rho_pos.le pc.secondFactBatch_nonneg) pc.meanBatch_pos.le))
            zero_le_one
      _ = 2 * pc.pi y * r := by ring
  have htri : |(1 - pc.rho) * pc.gKSolution x y| ≤
      |(1 - pc.rho) * (pc.gKSolution x y - pc.gKUniformCoupled x y)| +
        |(1 - pc.rho) * pc.gKUniformCoupled x y| := by
    simpa [mul_sub] using abs_add_le
      ((1 - pc.rho) * pc.gKSolution x y - (1 - pc.rho) * pc.gKUniformCoupled x y)
      ((1 - pc.rho) * pc.gKUniformCoupled x y)
  linarith

/-- Uniform heavy-traffic upper bound on `|(1 - (pc.withRate lam').rho) *
(pc.withRate lam').gKSolution x y|` across all arrival rates `lam'` and `(x, y) ∈ [0, 1]^2`. -/
theorem abs_one_sub_withRate_rho_mul_gKSolution_le (pc : PollingCircle) (lam' : ℝ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |(1 - (pc.withRate lam').rho) * (pc.withRate lam').gKSolution x y| ≤
      3 * pc.pi y * (pc.secondFactBatch / pc.meanBatch) := by
  simpa only [withRate_pi, withRate_secondFactBatch, withRate_meanBatch] using
    (pc.withRate lam').abs_one_sub_rho_mul_gKSolution_le hx hy

/-- Unconditional heavy-traffic limit of `(1 - (pc.withRate lam').rho) *
(pc.withRate lam').gKSolution x y` on `[0, 1]^2`. -/
theorem tendsto_heavyTraffic_gKSolution (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').gKSolution x y)
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.secondFactBatch / pc.meanBatch) * pc.pi y * circleIntegral x y pc.pi)) := by
  let L : ℝ := (pc.secondFactBatch / pc.meanBatch) * pc.pi y * circleIntegral x y pc.pi
  let diff : ℝ → ℝ := fun lam' ↦
    (1 - (pc.withRate lam').rho) *
      ((pc.withRate lam').gKSolution x y - (pc.withRate lam').gKUniformCoupled x y)
  have hdiff_zero : Tendsto diff (𝓝[<] pc.critLam) (𝓝 0) := by
    let B : ℝ → ℝ := fun lam' ↦
      (1 - (pc.withRate lam').rho) *
        ((1 + (pc.withRate lam').rho) * pc.pi y *
          ((pc.withRate lam').rho * pc.secondFactBatch / pc.meanBatch))
    have hB : Tendsto B (𝓝[<] pc.critLam) (𝓝 0) := by
      have h1 := pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add
        pc.tendsto_withRate_rho_nhdsLT_critLam).mul_const (pc.pi y)
      have h3 := (pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const pc.secondFactBatch).div_const
        pc.meanBatch
      simpa [B] using h1.mul (h2.mul h3)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun lam' ↦ ?_) hB
    rw [sub_zero, Real.norm_eq_abs]
    dsimp only [diff, B]
    rw [abs_mul, abs_of_pos (pc.withRate lam').one_sub_rho_pos]
    refine mul_le_mul_of_nonneg_left ?_ (pc.withRate lam').one_sub_rho_pos.le
    simpa only [withRate_pi, withRate_secondFactBatch, withRate_meanBatch] using
      (pc.withRate lam').abs_gKSolution_sub_gKUniformCoupled_le hx hy
  have hcoupled_eq :
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').gKUniformCoupled x y) =
      fun lam' ↦ (pc.withRate lam').rho * L := by
    ext lam'
    have h1 : 1 - (pc.withRate lam').rho ≠ 0 := (pc.withRate lam').one_sub_rho_pos.ne'
    have hmK : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
    rw [(pc.withRate lam').gKUniformCoupled_def]
    simp only [withRate_pi, withRate_secondFactBatch, withRate_meanBatch, L]
    field_simp [h1, hmK]
  have hcoupled :
      Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').gKUniformCoupled x y)
        (𝓝[<] pc.critLam) (𝓝 L) := by
    rw [hcoupled_eq]
    simpa only [one_mul] using pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const L
  have heq :
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').gKSolution x y) =
      fun lam' ↦ diff lam' +
        (1 - (pc.withRate lam').rho) * (pc.withRate lam').gKUniformCoupled x y := by
    ext lam'; dsimp only [diff]; ring
  rw [heq]
  simpa only [zero_add] using hdiff_zero.add hcoupled

/-- Heavy-traffic limit of the scaled density-rescaled batch-excess spread
$(1 - \rho) [\rho\pi(y) + 1 - \rho] f_K(x, y) / \pi(x)$ when $\pi$ is strictly positive on
`[0, 1]`. -/
theorem tendsto_heavyTraffic_fKSolution_div_pi (pc : PollingCircle)
    (hpi : ∀ z ∈ Set.Icc (0 : ℝ) 1, 0 < pc.pi z)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').serverDensity y * (pc.withRate lam').fKSolution x y / pc.pi x))
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.secondFactBatch / pc.meanBatch) * pc.pi y * circleIntegral x y pc.pi)) := by
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) *
        ((pc.withRate lam').serverDensity y * (pc.withRate lam').fKSolution x y / pc.pi x)) =
      fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').gKSolution x y := by
    ext lam'
    rw [(pc.withRate lam').fKSolution_def, (pc.withRate lam').serverDensity_mul_fOfG _ x hy,
      withRate_pi, mul_div_cancel_left₀ _ (hpi x hx).ne']
  rw [heq]
  exact pc.tendsto_heavyTraffic_gKSolution hx hy

/-- Unconditional heavy-traffic limit of the server-density-weighted spread
$(1 - \rho)[\rho\pi(y) + 1 - \rho] f(x, y)$ on `[0, 1]^2`. -/
theorem tendsto_heavyTraffic_serverDensity_mul_fSolution (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').serverDensity y *
        (pc.withRate lam').fSolution x y)
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.α / pc.meanService + pc.secondService / pc.meanService ^ 2 +
        pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y * circleIntegral x y pc.pi)) := by
  let T1 : ℝ → ℝ := fun lam' ↦
    (pc.withRate lam').lam * pc.meanBatch * pc.pi x * pc.α *
      (pc.withRate lam').serverDensity y * circleIntegral x y (pc.withRate lam').serverDensity
  let T2 : ℝ → ℝ := fun lam' ↦
    (1 - (pc.withRate lam').rho) * ((pc.withRate lam').rho * pc.pi y) *
      ((pc.withRate lam').lam * pc.meanBatch * pc.pi x * pc.secondService / (2 * pc.meanService)) +
    ((pc.withRate lam').rho * pc.pi y) *
      ((pc.withRate lam').lam * pc.meanBatch * pc.pi x * (pc.withRate lam').rho *
        pc.secondService / pc.meanService) * circleIntegral x y pc.pi
  let T3 : ℝ → ℝ := fun lam' ↦
    pc.pi x * ((1 - (pc.withRate lam').rho) * (pc.withRate lam').gKSolution x y)
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').serverDensity y *
        (pc.withRate lam').fSolution x y) = fun lam' ↦ T1 lam' + T2 lam' + T3 lam' := by
    ext lam'
    have h1 : 1 - (pc.withRate lam').rho ≠ 0 := (pc.withRate lam').one_sub_rho_pos.ne'
    have hsd : (pc.withRate lam').serverDensity y ≠ 0 :=
      ((pc.withRate lam').serverDensity_pos hy).ne'
    have hmB : pc.meanService ≠ 0 := pc.meanService_pos.ne'
    have hα_term : (1 - (pc.withRate lam').rho) * (pc.withRate lam').serverDensity y *
        (pc.withRate lam').fAlpha x y = T1 lam' := by
      rw [(pc.withRate lam').fAlpha_def]
      simp only [withRate_meanBatch, withRate_pi, withRate_α, T1]
      field_simp [h1]
    have hBR_term : (1 - (pc.withRate lam').rho) * (pc.withRate lam').serverDensity y *
        (pc.withRate lam').fBR x y = T2 lam' := by
      rw [(pc.withRate lam').fBR_def]
      simp only [withRate_meanBatch, withRate_pi, withRate_secondService,
        withRate_meanService, T2]
      field_simp [h1, hsd, hmB]
    have hK_term : (1 - (pc.withRate lam').rho) * (pc.withRate lam').serverDensity y *
        (pc.withRate lam').fKSolution x y = T3 lam' := by
      rw [mul_assoc, (pc.withRate lam').fKSolution_def,
        (pc.withRate lam').serverDensity_mul_fOfG _ x hy, withRate_pi]
      dsimp only [T3]
      ring
    rw [(pc.withRate lam').fSolution_def, mul_add, mul_add, hα_term, hBR_term, hK_term]
  have hsd_y := pc.tendsto_withRate_serverDensity_pointwise y
  have hsd_ci := pc.tendsto_circleIntegral_withRate_serverDensity hx hy
  have hlamK : Tendsto (fun lam' ↦ (pc.withRate lam').lam * pc.meanBatch)
      (𝓝[<] pc.critLam) (𝓝 (1 / pc.meanService)) := by
    rw [← pc.critLam_mul_meanBatch]
    exact pc.tendsto_withRate_lam_nhdsLT_critLam.mul_const pc.meanBatch
  have hT1 : Tendsto T1 (𝓝[<] pc.critLam)
      (𝓝 ((pc.α / pc.meanService) * pc.pi x * pc.pi y * circleIntegral x y pc.pi)) := by
    have h := ((((hlamK.mul_const (pc.pi x)).mul_const pc.α).mul hsd_y).mul hsd_ci)
    have hlim : 1 / pc.meanService * pc.pi x * pc.α * pc.pi y * circleIntegral x y pc.pi =
        (pc.α / pc.meanService) * pc.pi x * pc.pi y * circleIntegral x y pc.pi := by ring
    rwa [hlim] at h
  have hT2 : Tendsto T2 (𝓝[<] pc.critLam)
      (𝓝 ((pc.secondService / pc.meanService ^ 2) * pc.pi x * pc.pi y *
        circleIntegral x y pc.pi)) := by
    have h2a : Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) *
          ((pc.withRate lam').rho * pc.pi y) *
          ((pc.withRate lam').lam * pc.meanBatch * pc.pi x * pc.secondService /
            (2 * pc.meanService)))
        (𝓝[<] pc.critLam) (𝓝 0) := by
      have h := ((pc.tendsto_one_sub_withRate_rho_nhdsLT_critLam.mul
        (pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const (pc.pi y))).mul
        (((hlamK.mul_const (pc.pi x)).mul_const pc.secondService).div_const
          (2 * pc.meanService)))
      have hlim : 0 * ((1 : ℝ) * pc.pi y) *
          (1 / pc.meanService * pc.pi x * pc.secondService / (2 * pc.meanService)) = 0 := by ring
      rwa [hlim] at h
    have h2b : Tendsto (fun lam' ↦ ((pc.withRate lam').rho * pc.pi y) *
          ((pc.withRate lam').lam * pc.meanBatch * pc.pi x * (pc.withRate lam').rho *
            pc.secondService / pc.meanService) * circleIntegral x y pc.pi)
        (𝓝[<] pc.critLam)
        (𝓝 ((pc.secondService / pc.meanService ^ 2) * pc.pi x * pc.pi y *
          circleIntegral x y pc.pi)) := by
      have h := ((pc.tendsto_withRate_rho_nhdsLT_critLam.mul_const (pc.pi y)).mul
        (((((hlamK.mul_const (pc.pi x)).mul pc.tendsto_withRate_rho_nhdsLT_critLam).mul_const
          pc.secondService).div_const pc.meanService))).mul_const (circleIntegral x y pc.pi)
      have hlim : (1 : ℝ) * pc.pi y * (1 / pc.meanService * pc.pi x * 1 * pc.secondService /
          pc.meanService) * circleIntegral x y pc.pi =
          (pc.secondService / pc.meanService ^ 2) * pc.pi x * pc.pi y *
            circleIntegral x y pc.pi := by ring
      rwa [hlim] at h
    simpa only [zero_add] using h2a.add h2b
  have hT3 : Tendsto T3 (𝓝[<] pc.critLam)
      (𝓝 ((pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y *
        circleIntegral x y pc.pi)) := by
    have h := (pc.tendsto_heavyTraffic_gKSolution hx hy).const_mul (pc.pi x)
    have hlim : pc.pi x * (pc.secondFactBatch / pc.meanBatch * pc.pi y * circleIntegral x y pc.pi) =
        (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y * circleIntegral x y pc.pi := by
      ring
    rwa [hlim] at h
  rw [heq]
  have hsum := (hT1.add hT2).add hT3
  have hlim : (pc.α / pc.meanService) * pc.pi x * pc.pi y * circleIntegral x y pc.pi +
      (pc.secondService / pc.meanService ^ 2) * pc.pi x * pc.pi y * circleIntegral x y pc.pi +
      (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y * circleIntegral x y pc.pi =
      (pc.α / pc.meanService + pc.secondService / pc.meanService ^ 2 +
        pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y * circleIntegral x y pc.pi := by
    ring
  rwa [hlim] at hsum

/-- Heavy-traffic limit of `(1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y`
at points `x, y ∈ [0, 1]` with `0 < pc.pi y`, expressed with `1 / pc.meanService`. -/
theorem tendsto_heavyTraffic_fSolution_eq_inv (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpiy : 0 < pc.pi y) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y)
      (𝓝[<] pc.critLam)
      (𝓝 ((1 / pc.meanService * pc.α +
        1 / pc.meanService * pc.secondService / pc.meanService +
        pc.secondFactBatch / pc.meanBatch) * pc.pi x * circleIntegral x y pc.pi)) := by
  have heq :
      (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y) =
      fun lam' ↦ ((1 - (pc.withRate lam').rho) * (pc.withRate lam').serverDensity y *
        (pc.withRate lam').fSolution x y) / (pc.withRate lam').serverDensity y := by
    ext lam'
    have hsd : (pc.withRate lam').serverDensity y ≠ 0 :=
      ((pc.withRate lam').serverDensity_pos hy).ne'
    field_simp [hsd]
  rw [heq]
  have hdiv := (pc.tendsto_heavyTraffic_serverDensity_mul_fSolution hx hy).div
    (pc.tendsto_withRate_serverDensity_pointwise y) hpiy.ne'
  have hlim : (pc.α / pc.meanService + pc.secondService / pc.meanService ^ 2 +
        pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y * circleIntegral x y pc.pi /
        pc.pi y =
      (1 / pc.meanService * pc.α + 1 / pc.meanService * pc.secondService / pc.meanService +
        pc.secondFactBatch / pc.meanBatch) * pc.pi x * circleIntegral x y pc.pi := by
    field_simp [hpiy.ne', pc.meanService_pos.ne']
  rwa [hlim] at hdiv

/-- Heavy-traffic limit of `(1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y`
at points `x, y ∈ [0, 1]` with `0 < pc.pi y`, expressed with `pc.critLam * pc.meanBatch`. -/
theorem tendsto_heavyTraffic_fSolution (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpiy : 0 < pc.pi y) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y)
      (𝓝[<] pc.critLam)
      (𝓝 ((pc.critLam * pc.meanBatch * pc.α +
        pc.critLam * pc.meanBatch * pc.secondService / pc.meanService +
        pc.secondFactBatch / pc.meanBatch) * pc.pi x * circleIntegral x y pc.pi)) := by
  simpa only [pc.critLam_mul_meanBatch] using pc.tendsto_heavyTraffic_fSolution_eq_inv hx hy hpiy

/-- Boundary heavy-traffic limit when `pc.pi y = 0`: the `fBR` and `fKSolution` contributions
vanish identically at `y`, leaving only the travel-time limit
`(pc.critLam * pc.meanBatch * pc.α) * pc.pi x * circleIntegral x y pc.pi`. -/
theorem tendsto_heavyTraffic_fSolution_of_pi_eq_zero (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hpiy : pc.pi y = 0) :
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y)
      (𝓝[<] pc.critLam)
      (𝓝 (pc.critLam * pc.meanBatch * pc.α * pc.pi x * circleIntegral x y pc.pi)) := by
  have heq : (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution x y) =
      fun lam' ↦ ((pc.withRate lam').lam * pc.meanBatch) * pc.α * pc.pi x *
        circleIntegral x y (pc.withRate lam').serverDensity := by
    ext lam'
    let q := pc.withRate lam'
    have hqpi : q.pi y = 0 := by simp [q, hpiy]
    have hfBR : q.fBR x y = 0 := by rw [q.fBR_def, hqpi]; ring
    have hbK : q.bK x y = 0 := by rw [q.bK_def, hqpi]; ring
    have hgK : q.gKSolution x y = 0 := by
      have hsol := (q.isPicardSolution_iff _ _).mp q.isPicardSolution_gKSolution x hx y hy
      rw [q.picardStep_def, q.picardKernel_def, hqpi, hbK] at hsol
      simpa using hsol
    have hfK : q.fKSolution x y = 0 := by rw [q.fKSolution_def, q.fOfG_def, hgK, mul_zero, zero_div]
    have h1 : 1 - q.rho ≠ 0 := q.one_sub_rho_pos.ne'
    change (1 - q.rho) * q.fSolution x y = _
    rw [q.fSolution_def, hfBR, hfK, add_zero, add_zero, q.fAlpha_def]
    simp only [q, withRate_meanBatch, withRate_pi, withRate_α] at *
    field_simp [h1]
  rw [heq]
  exact (((pc.tendsto_withRate_lam_nhdsLT_critLam.mul_const pc.meanBatch).mul_const pc.α).mul_const
    (pc.pi x)).mul (pc.tendsto_circleIntegral_withRate_serverDensity hx hy)

end HeavyTrafficSpreadLimits

end PollingCircle

section Counterexample

/-- Parameterized counterexample at `(x, y) = (0, 1 / 2)` for any uniform single-arrival
`PollingCircle` with `α = 1`, `lam = 1 / 2`, `K ≡ 1`, `B ≡ 1`: evaluating the printed
heavy-traffic spread formula at the fixed subcritical rate `lam = 1 / 2` yields `1 / 2`, whereas
the true heavy-traffic limit of `(1 - rho) * fSolution 0 (1 / 2)` equals `1`. -/
theorem cor_heavytrafficf_subcritical_lam_counterexample_of (pc : PollingCircle)
    (hα : pc.α = 1) (hlam : pc.lam = 1 / 2) (hK : pc.batchLaw = Measure.dirac 1)
    (hB : pc.serviceLaw = Measure.dirac (1 : ℝ≥0))
    (hpi : ∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 1) :
    let rhsPrinted : ℝ :=
      pc.lam * pc.meanBatch * pc.α * pc.pi 0 * circleIntegral 0 (1 / 2) pc.pi +
        pc.lam * pc.meanBatch * pc.pi 0 * pc.secondService / pc.meanService *
          circleIntegral 0 (1 / 2) pc.pi +
        pc.pi 0 * pc.secondFactBatch / pc.meanBatch * circleIntegral 0 (1 / 2) pc.pi
    Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution 0 (1 / 2))
      (𝓝[<] pc.critLam) (𝓝 1) ∧ rhsPrinted = 1 / 2 ∧ rhsPrinted ≠ 1 := by
  have hmK : pc.meanBatch = 1 := by rw [pc.meanBatch_def, hK]; simp
  have hsK : pc.secondFactBatch = 0 := by rw [pc.secondFactBatch_def, hK]; simp
  have hmB : pc.meanService = 1 := by rw [pc.meanService_def, hB]; simp
  have hsB : pc.secondService = 1 := by rw [pc.secondService_def, hB]; simp
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hci : circleIntegral 0 (1 / 2) pc.pi = 1 / 2 := by
    rw [circleIntegral_congr_Icc h0 hhalf hpi, circleIntegral_const_one,
      circleDist_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hlim := pc.tendsto_heavyTraffic_fSolution_eq_inv h0 hhalf
    (by rw [hpi _ hhalf]; exact zero_lt_one)
  rw [hmB, hsB, hsK, hmK, hα, hpi 0 h0, hci] at hlim
  have hlim_one : (1 / (1 : ℝ) * 1 + 1 / 1 * 1 / 1 + 0 / 1) * 1 * (1 / 2) = 1 := by norm_num
  rw [hlim_one] at hlim
  have hrhs :
      pc.lam * pc.meanBatch * pc.α * pc.pi 0 * circleIntegral 0 (1 / 2) pc.pi +
        pc.lam * pc.meanBatch * pc.pi 0 * pc.secondService / pc.meanService *
          circleIntegral 0 (1 / 2) pc.pi +
        pc.pi 0 * pc.secondFactBatch / pc.meanBatch * circleIntegral 0 (1 / 2) pc.pi =
      1 / 2 := by
    rw [hlam, hα, hmK, hsK, hmB, hsB, hpi 0 h0, hci]
    norm_num
  exact ⟨hlim, hrhs, by rw [hrhs]; norm_num⟩

/-- Non-vacuous `PollingCircle` counterexample showing that evaluating the printed heavy-traffic
spread formula at the fixed subcritical rate `pc.lam = 1 / 2` gives `1 / 2`, whereas the true
heavy-traffic limit of `(1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution 0 (1 / 2)`
equals `1`. -/
theorem cor_heavytrafficf_subcritical_lam_counterexample :
    ∃ pc : PollingCircle,
      pc.α = 1 ∧ pc.lam = 1 / 2 ∧ pc.batchLaw = Measure.dirac 1 ∧
      pc.serviceLaw = Measure.dirac (1 : ℝ≥0) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, pc.pi u = 1) ∧
      let rhsPrinted : ℝ :=
        pc.lam * pc.meanBatch * pc.α * pc.pi 0 * circleIntegral 0 (1 / 2) pc.pi +
          pc.lam * pc.meanBatch * pc.pi 0 * pc.secondService / pc.meanService *
            circleIntegral 0 (1 / 2) pc.pi +
          pc.pi 0 * pc.secondFactBatch / pc.meanBatch * circleIntegral 0 (1 / 2) pc.pi
      Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution 0 (1 / 2))
        (𝓝[<] pc.critLam) (𝓝 1) ∧ rhsPrinted = 1 / 2 ∧ rhsPrinted ≠ 1 := by
  let pc : PollingCircle :=
    { α := 1, lam := 1 / 2, batchLaw := Measure.dirac 1, serviceLaw := Measure.dirac (1 : ℝ≥0),
      pi := fun _ ↦ 1, hα := zero_lt_one, hlam := by norm_num, hbatch_prob := inferInstance,
      hbatch_pos := by simp, hbatch_sq := integrable_dirac eNorm_lt_top,
      hservice_prob := inferInstance, hservice_pos := by simp,
      hservice_sq := integrable_dirac eNorm_lt_top, hpi_meas := measurable_const,
      hpi_nonneg := fun _ _ ↦ zero_le_one, hpi_bdd := ⟨1, fun _ _ ↦ le_rfl⟩,
      hpi_int := by simp, hρ := by simp; norm_num }
  exact ⟨pc, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl,
    cor_heavytrafficf_subcritical_lam_counterexample_of pc rfl rfl rfl rfl fun _ _ ↦ rfl⟩

/-- Non-vacuous `PollingCircle` counterexample showing that at boundary points with `pc.pi y = 0`
(here `π(u) = 2u`, `x = 1 / 2`, `y = 0`), `(1 - rho) * fSolution (1 / 2) 0` converges to `3 / 4`,
whereas even the rate-corrected three-term printed formula evaluates to `3 / 2 ≠ 3 / 4`. -/
theorem cor_heavytrafficf_pi_zero_counterexample :
    ∃ pc : PollingCircle,
      pc.pi 0 = 0 ∧
      let rhsCorrected : ℝ :=
        (pc.critLam * pc.meanBatch * pc.α +
          pc.critLam * pc.meanBatch * pc.secondService / pc.meanService +
          pc.secondFactBatch / pc.meanBatch) * pc.pi (1 / 2) * circleIntegral (1 / 2) 0 pc.pi
      Tendsto (fun lam' ↦ (1 - (pc.withRate lam').rho) * (pc.withRate lam').fSolution (1 / 2) 0)
        (𝓝[<] pc.critLam) (𝓝 (3 / 4)) ∧ rhsCorrected = 3 / 2 ∧ rhsCorrected ≠ 3 / 4 := by
  let pc : PollingCircle :=
    { α := 1, lam := 1 / 2, batchLaw := Measure.dirac 1, serviceLaw := Measure.dirac (1 : ℝ≥0),
      pi := fun u ↦ 2 * u, hα := zero_lt_one, hlam := by norm_num, hbatch_prob := inferInstance,
      hbatch_pos := by simp, hbatch_sq := integrable_dirac eNorm_lt_top,
      hservice_prob := inferInstance, hservice_pos := by simp,
      hservice_sq := integrable_dirac eNorm_lt_top, hpi_meas := measurable_const.mul measurable_id,
      hpi_nonneg := fun u hu ↦ by linarith [hu.1], hpi_bdd := ⟨2, fun u hu ↦ by linarith [hu.2]⟩,
      hpi_int := by rw [intervalIntegral.integral_const_mul, integral_id]; norm_num,
      hρ := by simp; norm_num }
  have hmK : pc.meanBatch = 1 := by rw [pc.meanBatch_def]; simp [pc]
  have hsK : pc.secondFactBatch = 0 := by rw [pc.secondFactBatch_def]; simp [pc]
  have hmB : pc.meanService = 1 := by rw [pc.meanService_def]; simp [pc]
  have hsB : pc.secondService = 1 := by rw [pc.secondService_def]; simp [pc]
  have hcrit : pc.critLam = 1 := by rw [pc.critLam_def, hmK, hmB]; norm_num
  have hpi0 : pc.pi 0 = 0 := by simp [pc]
  have hpihalf : pc.pi (1 / 2) = 1 := by simp [pc]
  have hα : pc.α = 1 := rfl
  have hci : circleIntegral (1 / 2) 0 pc.pi = 3 / 4 := by
    rw [circleIntegral_of_lt (by norm_num : (0 : ℝ) < 1 / 2), intervalIntegral.integral_same,
      add_zero, show pc.pi = fun u ↦ 2 * u from rfl, intervalIntegral.integral_const_mul,
      integral_id]
    norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlim := pc.tendsto_heavyTraffic_fSolution_of_pi_eq_zero hhalf h0 hpi0
  have hlim_val : pc.critLam * pc.meanBatch * pc.α * pc.pi (1 / 2) *
      circleIntegral (1 / 2) 0 pc.pi = 3 / 4 := by
    rw [hcrit, hmK, hα, hpihalf, hci]; norm_num
  rw [hlim_val] at hlim
  have hrhs : (pc.critLam * pc.meanBatch * pc.α +
        pc.critLam * pc.meanBatch * pc.secondService / pc.meanService +
        pc.secondFactBatch / pc.meanBatch) * pc.pi (1 / 2) * circleIntegral (1 / 2) 0 pc.pi =
      3 / 2 := by
    rw [hcrit, hmK, hα, hsB, hmB, hsK, hpihalf, hci]
    norm_num
  exact ⟨pc, hpi0, hlim, hrhs, by rw [hrhs]; norm_num⟩

end Counterexample

end Papers.arxiv_2503_04448
