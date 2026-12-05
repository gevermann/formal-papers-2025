module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Multilevel
public import PaperLib.Probability.MonteCarlo.Multilevel.Complexity
public import Papers.arxiv_2508_02925.LognormalRPDE

/-!
# Multilevel Monte Carlo and Multilevel Quasi-Monte Carlo Estimators for Lognormal RPDEs

This module formalizes Section 3 of Beck, Liu, von Schwerin, and Tempone, *Goal-Oriented Adaptive
Finite Element Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`), applying the asymptotic MLMC
complexity theory (`PaperLib.Probability.MonteCarlo.Multilevel.Complexity`) and MLQMC
Hölder-optimal allocation and KSSSU complexity theory
(`PaperLib.NumericalAnalysis.QuasiMonteCarlo.Multilevel`) to the $y_1$-marginalized lognormal
elliptic PDE hierarchy:

1. **Reduced level quantities of interest** (`reducedLevelQoI`, `reducedLevelDiff`):
   for a hierarchy of discrete finite element approximations $u_k(\mathbf{y})$ with $y_1$-factored
   quantities of interest $\tilde{Q}_k(\mathbf{y}_{-1}) = Q_k(u_k(0, \mathbf{y}_{-1}))$, defines
   $\Delta \tilde{Q}_0 = \tilde{Q}_0$ and $\Delta \tilde{Q}_k = \tilde{Q}_k - \tilde{Q}_{k-1}$
   ($k \ge 1$).
2. **Adaptive MLMC estimator and three-regime complexity** (`rpdeMLMCEstimator`,
   `rpdeMLMCEstimator_complexity_and_mse`): establishes $\mathrm{MSE} \le \mathrm{TOL}^2$ and the
   three-regime Giles work bounds ($\mathcal{O}(\mathrm{TOL}^{-2})$,
   $\mathcal{O}(\mathrm{TOL}^{-2}(\log \mathrm{TOL}^{-1})^2)$, and
   $\mathcal{O}(\mathrm{TOL}^{-2(1 + (\chi - \beta)/(2\alpha))})$) under Assumption 1.
3. **Level-wise RQMC and MLQMC estimators** (`rpdeRQMCLevelEstimator`,
   `integral_rpdeRQMCLevelEstimator_eq`, `variance_rpdeRQMCLevelEstimator_eq`,
   `rpdeMLQMCEstimator`, `meanSquaredError_rpdeMLQMCEstimator_le`): establishes unbiasedness,
   $1 / R$ independent-replication variance scaling, and MSE control via Hölder-optimal sample
   sizes $N_k$.
4. **Three-regime MLQMC complexity and sharpness** (`rpdeMLQMCEstimator_complexity`,
   `rpdeMLQMC_weak_alpha_counterexample`): proves the three KSSSU asymptotic complexity regimes
   ($\mathcal{O}(\mathrm{TOL}^{-2/\lambda})$,
   $\mathcal{O}(\mathrm{TOL}^{-2/\lambda}(\log \mathrm{TOL}^{-1})^{1/\lambda + 1})$,
   $\mathcal{O}(\mathrm{TOL}^{-2/\lambda - (\lambda\chi - \beta)/(\alpha\lambda)})$) under
   Assumption 2 and shows that the weaker Monte Carlo exponent condition
   $\alpha \ge \frac{1}{2}\min(\beta, \chi)$ is insufficient for
   $\mathcal{O}(\mathrm{TOL}^{-2/\lambda})$.

## Main declarations

- `Papers.arxiv_2508_02925.reducedLevelQoI`,
  `Papers.arxiv_2508_02925.reducedLevelDiff`,
  `Papers.arxiv_2508_02925.rpdeMLMCEstimator`,
  `Papers.arxiv_2508_02925.rpdeMLMCEstimator_complexity_and_mse`
- `Papers.arxiv_2508_02925.rpdeRQMCLevelEstimator`,
  `Papers.arxiv_2508_02925.integral_rpdeRQMCLevelEstimator_eq`,
  `Papers.arxiv_2508_02925.variance_rpdeRQMCLevelEstimator_eq`,
  `Papers.arxiv_2508_02925.rpdeMLQMCEstimator`,
  `Papers.arxiv_2508_02925.meanSquaredError_rpdeMLQMCEstimator_le`,
  `Papers.arxiv_2508_02925.rpdeMLQMCEstimator_complexity`,
  `Papers.arxiv_2508_02925.rpdeMLQMC_weak_alpha_counterexample`

## Source correspondence

- `problem_MLQMC.tex`: Section 3 (`\label{sec:MC_QMC_estimators}`),
  `\label{eq:biased_estimator_multilevel_type_i}`, `\label{assumption:mc_complexity}`,
  `\label{eq:mlmc_bias_error}`, `\label{eq:mlmc_statistical_error}`,
  `\label{eq:complexity_SLMC}`, `\label{eq:qmc_estimation}`,
  `\label{eq:rqmc_variance_convergence}`, `\label{assumption:qmc_rates}`,
  `\label{eq:complexity_MLMC}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

/-! ### Multilevel Monte Carlo Estimator for the $y_1$-Marginalized RPDE -/

section RPDE_MLMC

/-- The $y_1$-marginalized level-$k$ finite element quantity of interest
$\tilde{Q}_k(\mathbf{y}_{-1}) = Q_k(u_k(0, \mathbf{y}_{-1}))$. -/
def reducedLevelQoI {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) : ℝ :=
  Q k (u k (Fin.cons 0 yRest))

/-- Defining formula for `reducedLevelQoI`. -/
lemma reducedLevelQoI_def {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) :
    reducedLevelQoI Q u k yRest = Q k (u k (Fin.cons 0 yRest)) := rfl

/-- Multilevel difference $\Delta \tilde{Q}_k(\mathbf{y}_{-1})$ equal to $\tilde{Q}_0$ at $k = 0$
and $\tilde{Q}_k - \tilde{Q}_{k-1}$ for $k \ge 1$. -/
def reducedLevelDiff {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) : ℝ :=
  mlmcLevelDiff (reducedLevelQoI Q u) k yRest

/-- At $k = 0$, `reducedLevelDiff` reduces to $\tilde{Q}_0$. -/
@[simp]
lemma reducedLevelDiff_zero {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (yRest : Fin s → ℝ) :
    reducedLevelDiff Q u 0 yRest = reducedLevelQoI Q u 0 yRest := rfl

/-- At $k + 1$, `reducedLevelDiff` equals $\tilde{Q}_{k+1} - \tilde{Q}_k$. -/
@[simp]
lemma reducedLevelDiff_succ {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) :
    reducedLevelDiff Q u (k + 1) yRest =
      reducedLevelQoI Q u (k + 1) yRest - reducedLevelQoI Q u k yRest := rfl

/-- The $(K + 1)$-level MLMC estimator $\widehat{Q}_{\mathrm{MLMC}}$ for $\mathbb{E}[\tilde{Q}]$
evaluated on i.i.d.\ sample trajectories $Y_{k, i}(\omega) =
\Delta \tilde{Q}_k(\mathbf{y}_{-1}(\omega_{i, k}))$. -/
def rpdeMLMCEstimator {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K : ℕ) (N : ℕ → ℕ) (sample : ℕ → ℕ → Ω → Fin s → ℝ) (ω : Ω) : ℝ :=
  randomMLMCEstimator (K + 1) N
    (fun k i ω' ↦ reducedLevelDiff Q u k (sample k i ω')) ω

/-- **Giles Three-Regime MLMC Complexity and MSE Theorem for the Adaptive RPDE Hierarchy**
(Assumption 1 and Eq. (11)): under exponential bias decay $|B_k| \le c_1 2^{-\alpha k}$,
variance decay $V_k \le c_2 2^{-\beta k}$, and cost growth $0 \le C_k \le c_3 2^{\chi k}$ with
$\alpha, \chi > 0$ and $\alpha \ge \frac{1}{2}\min(\beta, \chi)$, choosing
$L = \mathrm{gilesLevelCount}(\alpha, c_1, \mathrm{tol})$ and
$m_k = \mathrm{gilesEnvelopeSampleCount}(\alpha, \beta, \chi, c_1, c_2, c_3, \mathrm{tol}, k)$
achieves $\mathrm{MSE}(\widehat{Q}_{\mathrm{MLMC}}, \mathbb{E}[\tilde{Q}]) < \mathrm{tol}^2$
within the three-regime asymptotic work bounds $\mathcal{O}(\mathrm{TOL}^{-2})$,
$\mathcal{O}(\mathrm{TOL}^{-2}(\log \mathrm{TOL}^{-1})^2)$, and
$\mathcal{O}(\mathrm{TOL}^{-(2 + (\chi - \beta)/\alpha)})$. -/
theorem rpdeMLMCEstimator_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (qTarget : (Fin s → ℝ) → ℝ)
    {α β χ c₁ c₂ c₃ : ℝ} {Var Cost : ℕ → ℝ}
    (hα : 0 < α) (hχ : 0 < χ) (hα_min : min β χ / 2 ≤ α)
    (hB : ∀ ℓ : ℕ,
      |∫ yRest, (reducedLevelQoI Q u ℓ yRest - qTarget yRest) ∂QMC.stdGaussianPi s| ≤
        c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ : ℕ, Var ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ : ℕ, 0 ≤ Cost ℓ ∧ Cost ℓ ≤ c₃ * (2 : ℝ) ^ (χ * (ℓ : ℝ))) :
    (∀ tol : ℝ, 0 < tol → ∀ sample : ℕ → ℕ → Ω → Fin s → ℝ,
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        Integrable (reducedLevelQoI Q u ℓ) (QMC.stdGaussianPi s)) →
      Integrable qTarget (QMC.stdGaussianPi s) →
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
          MemLp (fun ω ↦ reducedLevelDiff Q u ℓ (sample ℓ i ω)) 2 μ) →
      (↑((range (gilesLevelCount α c₁ tol + 1)).sigma
        (fun ℓ ↦ range (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ))) :
          Set (Σ _ : ℕ, ℕ)).Pairwise
        (fun p q ↦ IndepFun (fun ω ↦ reducedLevelDiff Q u p.1 (sample p.1 p.2 ω))
          (fun ω ↦ reducedLevelDiff Q u q.1 (sample q.1 q.2 ω)) μ) →
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
          ∫ ω, reducedLevelDiff Q u ℓ (sample ℓ i ω) ∂μ =
            ∫ yRest, reducedLevelDiff Q u ℓ yRest ∂QMC.stdGaussianPi s) →
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
          variance (fun ω ↦ reducedLevelDiff Q u ℓ (sample ℓ i ω)) μ = Var ℓ) →
      meanSquaredError
        (rpdeMLMCEstimator Q u (gilesLevelCount α c₁ tol)
          (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol) sample)
        (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) μ < tol ^ 2) ∧
    (χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ))
        Cost ≤ C₀ * tol ^ (-2 : ℝ)) ∧
    (β = χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ))
        Cost ≤ C₀ * tol ^ (-2 : ℝ) * (Real.log (tol⁻¹)) ^ 2) ∧
    (β < χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ))
        Cost ≤ C₀ * tol ^ (-(2 + (χ - β) / α))) := by
  obtain ⟨c₄, hc₄_pos, hcost⟩ :=
    exists_mlmcTotalCost_gilesEnvelopeSampleCount_le hα hχ hα_min c₁ c₂ c₃
  refine ⟨fun tol htol sample hintQ hintT hmem hindep hmean hvar ↦ ?_,
    fun hlt ↦ ⟨c₄, hc₄_pos, fun tol htol ↦ ?_⟩,
    fun heq ↦ ⟨c₄, hc₄_pos, fun tol htol ↦ ?_⟩,
    fun hgt ↦ ⟨c₄, hc₄_pos, fun tol htol ↦ ?_⟩⟩
  · let qHatC : ℕ → Ω → ℝ :=
      fun ℓ _ ↦ ∫ yRest, reducedLevelQoI Q u ℓ yRest ∂QMC.stdGaussianPi s
    let qTargetC : Ω → ℝ := fun _ ↦ ∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s
    have hmeanC :
        ∀ ℓ ≤ gilesLevelCount α c₁ tol,
          ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
            ∫ ω, reducedLevelDiff Q u ℓ (sample ℓ i ω) ∂μ =
              ∫ ω, mlmcLevelDiff qHatC ℓ ω ∂μ := fun ℓ hℓ i hi ↦ by
      rw [hmean ℓ hℓ i hi]
      cases ℓ with
      | zero => simp [qHatC]
      | succ m =>
        simp only [qHatC, mlmcLevelDiff_succ, reducedLevelDiff_succ, integral_const, Measure.real,
          measure_univ, ENNReal.toReal_one, one_smul]
        exact integral_sub (hintQ (m + 1) hℓ) (hintQ m (Nat.le_of_succ_le hℓ))
    have hbiasC :
        |∫ ω, (qHatC (gilesLevelCount α c₁ tol) ω - qTargetC ω) ∂μ| ≤
          c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ tol : ℝ)) := by
      simp only [qHatC, qTargetC, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul]
      rw [← integral_sub (hintQ (gilesLevelCount α c₁ tol) le_rfl) hintT]
      exact hB (gilesLevelCount α c₁ tol)
    have hmse := meanSquaredError_randomMLMCEstimator_gilesEnvelopeSampleCount_lt
      hα htol (integrable_const _) (fun _ _ ↦ integrable_const _)
      hmem hindep hmeanC hvar (fun ℓ _ ↦ hV ℓ) hbiasC
    simpa [rpdeMLMCEstimator, qTargetC] using hmse
  · calc mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
          (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ)) Cost
        ≤ c₄ * gilesCostFactor α β χ tol := hcost tol htol Cost (fun ℓ _ ↦ hC ℓ)
      _ = c₄ * tol ^ (-2 : ℝ) := by rw [gilesCostFactor_of_lt α hlt tol]
  · calc mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
          (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ)) Cost
        ≤ c₄ * gilesCostFactor α β χ tol := hcost tol htol Cost (fun ℓ _ ↦ hC ℓ)
      _ = c₄ * tol ^ (-2 : ℝ) * (Real.log (tol⁻¹)) ^ 2 := by
          rw [gilesCostFactor_of_eq α heq tol, Real.log_inv, neg_sq]
          ring
  · calc mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
          (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ)) Cost
        ≤ c₄ * gilesCostFactor α β χ tol := hcost tol htol Cost (fun ℓ _ ↦ hC ℓ)
      _ = c₄ * tol ^ (-(2 + (χ - β) / α)) := by rw [gilesCostFactor_of_gt α hgt tol]

end RPDE_MLMC

/-! ### Level-Wise RQMC and MLQMC Estimators and KSSSU Complexity -/

section RPDE_MLQMC

/-- Level-$k$ $R$-replicate randomly shifted QMC estimator
$\frac{1}{R}\sum_{r=0}^{R-1} I_{N_k}(\Delta \tilde{Q}_k; \bm{\Delta}_r^k)$ mapped to
$\mathbb{R}^s$ via the standard Gaussian inverse CDF $\Phi^{-1}$. -/
def rpdeRQMCLevelEstimator {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) : ℝ :=
  QMC.rqmcEstimate R N pts shifts (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))

/-- Defining formula for `rpdeRQMCLevelEstimator`. -/
lemma rpdeRQMCLevelEstimator_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) :
    rpdeRQMCLevelEstimator f R N pts shifts =
      QMC.rqmcEstimate R N pts shifts (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) := rfl

/-- Unbiasedness of `rpdeRQMCLevelEstimator` with respect to the $s$-dimensional standard
Gaussian measure `QMC.stdGaussianPi s`. -/
theorem integral_rpdeRQMCLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (hN : 0 < N) (pts : ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → Ω → Fin s → ℝ)
    (hshifts : ∀ r ∈ Finset.range R, HasLaw (shifts r) (volume.restrict (QMC.unitCube s)) P)
    {f : (Fin s → ℝ) → ℝ} (hf : Integrable f (QMC.stdGaussianPi s)) :
    ∫ ω, rpdeRQMCLevelEstimator f R N pts (fun r ↦ shifts r ω) ∂P =
      ∫ yRest, f yRest ∂QMC.stdGaussianPi s := by
  have hmp := QMC.measurePreserving_gaussianQuantileVec (fun _ : Fin s ↦ 1)
  rw [QMC.gaussianProposalPi_ones] at hmp
  have hf_cube : IntegrableOn (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
      (QMC.unitCube s) volume :=
    hmp.integrable_comp_of_integrable hf
  simp only [rpdeRQMCLevelEstimator_def]
  rw [QMC.integral_rqmcEstimate_eq hR hN pts shifts hshifts hf_cube,
    ← QMC.gaussianProposalPi_ones s,
    QMC.integral_gaussianProposalPi_eq_unitCube (fun _ : Fin s ↦ 1)
      (by rw [QMC.gaussianProposalPi_ones]; exact hf.aestronglyMeasurable)]

/-- Independent-replication $1 / R$ variance scaling for `rpdeRQMCLevelEstimator`. -/
theorem variance_rpdeRQMCLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (pts : ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → Ω → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hindep : iIndepFun
      (fun r ω ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) (shifts r ω))
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P)
    (hmem : ∀ r ∈ Finset.range R,
      MemLp (fun ω ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) (shifts r ω))
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P)
    {v : ℝ}
    (hvar : ∀ r ∈ Finset.range R,
      variance (fun ω ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) (shifts r ω))
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P = v) :
    variance (fun ω ↦ rpdeRQMCLevelEstimator f R N pts (fun r ↦ shifts r ω)) P = v / R :=
  QMC.variance_rqmcEstimate_eq hR pts shifts hindep hmem hvar

/-- The $(K + 1)$-level MLQMC estimator $\widehat{Q}_{\mathrm{MLQMC}}$ on the $y_1$-marginalized
RPDE hierarchy. -/
def rpdeMLQMCEstimator {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K R : ℕ) (N : ℕ → ℕ) (pts : ℕ → ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → ℕ → Ω → Fin s → ℝ) (ω : Ω) : ℝ :=
  QMC.mlqmcEstimate (K + 1) R fun k r ↦
    QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
      (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))

/-- Mean squared error bound for `rpdeMLQMCEstimator`: when each level's $R$ replicates are
independent and unbiased for $\mathbb{E}[\Delta \tilde{Q}_k]$ with single-replicate RQMC variance
bounded by $V_k^Q / N_k^\lambda$, the estimator MSE is bounded by
$R^{-1} \sum_{k=0}^K V_k^Q / N_k^\lambda + (\mathbb{E}[\tilde{Q}_K - \tilde{Q}])^2$. -/
theorem meanSquaredError_rpdeMLQMCEstimator_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s K R : ℕ} (hR : 1 ≤ R) {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (qTarget : (Fin s → ℝ) → ℝ)
    {N : ℕ → ℕ} {pts : ℕ → ℕ → ℕ → Fin s → ℝ} {shifts : ℕ → ℕ → Ω → Fin s → ℝ}
    (hintQ : ∀ k < K + 1, Integrable (reducedLevelQoI Q u k) (QMC.stdGaussianPi s))
    (hintTarget : Integrable qTarget (QMC.stdGaussianPi s))
    (hmem : ∀ k < K + 1, ∀ r < R,
      MemLp (fun ω ↦ QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P)
    (hindep : (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun
        (fun ω ↦ QMC.qmcEstimate (N p.1) (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i)
          (shifts p.1 p.2 ω))
          (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
        (fun ω ↦ QMC.qmcEstimate (N q.1) (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i)
          (shifts q.1 q.2 ω))
          (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P))
    (hmean : ∀ k < K + 1, ∀ r < R,
      ∫ ω, QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
        ∫ yRest, reducedLevelDiff Q u k yRest ∂QMC.stdGaussianPi s)
    {lam : ℝ} {VQ : ℕ → ℝ}
    (hvar : ∀ k < K + 1, ∀ r < R,
      variance (fun ω ↦ QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i)
        (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
        VQ k / (N k : ℝ) ^ lam) :
    meanSquaredError (rpdeMLQMCEstimator Q u K R N pts shifts)
      (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P ≤
      QMC.mlqmcLambdaVariance (K + 1) R lam (fun k ↦ (N k : ℝ)) VQ +
        (∫ yRest, (reducedLevelQoI Q u K yRest - qTarget yRest) ∂QMC.stdGaussianPi s) ^ 2 := by
  let qHatC : ℕ → Ω → ℝ :=
    fun k _ ↦ ∫ yRest, reducedLevelQoI Q u k yRest ∂QMC.stdGaussianPi s
  let qTargetC : Ω → ℝ := fun _ ↦ ∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s
  have hmeanC : ∀ k < K + 1, ∀ r < R,
      ∫ ω, QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
        ∫ ω, mlmcLevelDiff qHatC k ω ∂P := fun k hk r hr ↦ by
    rw [hmean k hk r hr]
    cases k with
    | zero => simp [qHatC]
    | succ m =>
      simp only [qHatC, mlmcLevelDiff_succ, reducedLevelDiff_succ, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul]
      exact integral_sub (hintQ (m + 1) hk) (hintQ m (Nat.lt_of_succ_lt hk))
  have hmse := QMC.meanSquaredError_mlqmcEstimate_le (Q := qTargetC) (Nat.succ_pos K) hR
    (fun _ _ ↦ integrable_const _) (integrable_const _) hmem hindep hmeanC hvar
  simp only [qTargetC, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hmse
  simpa [rpdeMLQMCEstimator, ← integral_sub (hintQ K (Nat.lt_succ_self K)) hintTarget] using hmse

/-- **KSSSU Three-Regime MLQMC Complexity Theorem** (Assumption 2 and Eq. (18)):
under bias decay $|B_k| \le c_1 2^{-\alpha k}$, RQMC variance decay
$0 < V_k^Q \le c_2 2^{-\beta k}$, and cost growth $0 < C_k \le c_3 2^{\chi k}$ with
$\lambda > 1$ and $\alpha \ge \frac{1}{2}\min(\beta, \lambda\chi)$, choosing
$K = \lceil \log_2(2 c_1 / \mathrm{tol}) / \alpha \rceil_+$ and Hölder-optimal sample counts
$N_k = \mathrm{mlqmcOptimalSampleCount}(K + 1, R, \mathrm{tol}^2, \lambda, V^Q, C)$ yields:
- $\lambda\chi < \beta$: $W_{\mathrm{MLQMC}} \le C_0\,\mathrm{tol}^{-2/\lambda}$,
- $\beta = \lambda\chi$: $W_{\mathrm{MLQMC}} \le C_0\,\mathrm{tol}^{-2/\lambda}
  (\log(\mathrm{tol}^{-1}))^{1/\lambda + 1}$,
- $\beta < \lambda\chi$: $W_{\mathrm{MLQMC}} \le
  C_0\,\mathrm{tol}^{-2/\lambda - (\lambda\chi - \beta)/(\alpha\lambda)}$. -/
theorem rpdeMLQMCEstimator_complexity
    {α β χ lam c₁ c₂ c₃ : ℝ} {B VQ Cost : ℕ → ℝ}
    (h : QMC.IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B VQ Cost) {R : ℕ} (hR : 1 ≤ R) :
    (lam * χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost)
        Cost ≤ C₀ * tol ^ (-2 / lam)) ∧
    (β = lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost)
        Cost ≤ C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) ∧
    (β < lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost)
        Cost ≤ C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam))) :=
  ⟨fun hlt ↦ QMC.mlqmcTotalCost_optimal_bound_of_mul_lt h hlt hR (by norm_num) (by norm_num),
   fun heq ↦ QMC.mlqmcTotalCost_optimal_bound_of_eq_mul h heq hR (by norm_num) (by norm_num),
   fun hgt ↦ QMC.mlqmcTotalCost_optimal_bound_of_lt_mul h hgt hR (by norm_num) (by norm_num)⟩

/-- Sharpness witness for Assumption 2: with $\alpha = 1/2$, $\beta = 3$, $\chi = 1$, and
$\lambda = 2$, the Monte Carlo condition $\frac{1}{2}\min(\beta, \chi) \le \alpha$ holds and
$\lambda\chi < \beta$, yet for every $C_0 > 0$ there exists $\mathrm{tol} \in (0, 1)$ where any
bias-accurate MLQMC estimator requires discrete work strictly exceeding
$C_0\,\mathrm{tol}^{-2/\lambda}$. -/
theorem rpdeMLQMC_weak_alpha_counterexample {C₀ : ℝ} (hC₀ : 0 < C₀) :
    let α : ℝ := 1 / 2
    let lam : ℝ := 2
    let B : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-α * (k : ℝ))
    let Cost : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ ((1 : ℝ) * (k : ℝ))
    ∃ tol ∈ Ioo (0 : ℝ) 1, ∀ (K R : ℕ) (N : ℕ → ℕ),
      1 ≤ R → 1 ≤ N K → |B K| ≤ tol / Real.sqrt 2 →
        C₀ * tol ^ (-2 / lam) < QMC.mlqmcTotalCost (K + 1) R N Cost :=
  QMC.exists_tol_mlqmc_discrete_cost_gt_under_weak_alpha hC₀

end RPDE_MLQMC

end Papers.arxiv_2508_02925
