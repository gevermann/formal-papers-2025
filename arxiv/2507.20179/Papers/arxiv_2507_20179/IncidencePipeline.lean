module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2507_20179.DemographicEnsemble
public import Papers.arxiv_2507_20179.EnsembleKalmanProperties
public import Papers.arxiv_2507_20179.TikhonovRegularization
public import Papers.arxiv_2507_20179.VolterraBlockSystem

/-!
# End-to-End Two-Stage Ensemble Alzheimer's Incidence Reconstruction Pipeline

This module couples the demographic PDE and Ensemble Kalman Inversion (EKI) population
reconstruction (Section 2) with the convolutional back-calculation forward operator and
Laplacian-regularized Tikhonov solver (Sections 3–4) of Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, *Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions* (`arXiv:2507.20179v1`):

1. **2020 COVID-19 excess-mortality adjustment**: `covidAdjustedDeaths`, applying the 15%
   reduction factor ($0.85 = 17 / 20$) to 2020 Alzheimer's mortality counts (`Section 4`, line 308).
2. **Per-member and ensemble back-calculation reconstruction**: `memberForwardMatrix`,
   `memberIncidenceCoeff`, `memberReconstructedHazard`, `memberReconstructedIncidence`,
   `ensembleIncidenceCoeffs`, `ensembleMeanIncidenceCoeff`, and `ensembleCovIncidenceCoeff`
   (`Section 3`, line 177, Eq. `(12)`; `Section 4.3`, line 413).
3. **End-to-end well-posedness and concrete non-degenerate witness**:
   `twoStage_ensemble_pipeline_optimality` and `exists_nontrivial_tikhonovLaplacian_witness`.

## Main declarations

* `Papers.arxiv_2507_20179.covidAdjustedDeaths`,
  `Papers.arxiv_2507_20179.covidAdjustedDeaths_nonneg`,
  `Papers.arxiv_2507_20179.covidAdjustedDeaths_le`: 2020 COVID-19 mortality adjustment factor.
* `Papers.arxiv_2507_20179.memberForwardMatrix`,
  `Papers.arxiv_2507_20179.memberIncidenceCoeff`,
  `Papers.arxiv_2507_20179.memberReconstructedHazard`,
  `Papers.arxiv_2507_20179.memberReconstructedIncidence`,
  `Papers.arxiv_2507_20179.ensembleIncidenceCoeffs`,
  `Papers.arxiv_2507_20179.ensembleMeanIncidenceCoeff`,
  `Papers.arxiv_2507_20179.ensembleCovIncidenceCoeff`: two-stage ensemble incidence pipeline.
* `Papers.arxiv_2507_20179.twoStage_ensemble_pipeline_optimality`,
  `Papers.arxiv_2507_20179.exists_nontrivial_tikhonovLaplacian_witness`: coupled ensemble
  optimality theorem and non-degenerate $2 \times 2$ discrete-Laplacian Tikhonov witness.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`):
  * Section 3 (line 177, Eq. `(12)`): Monte Carlo ensemble propagation of regularized
    back-calculation across $i = 1, \dots, N_e$.
  * Section 4 (`\label{sec:results}`, line 308): 15% reduction of 2020 Alzheimer's mortality counts
    to adjust for COVID-19 excess mortality.
  * Subsection 4.3 (line 413): age- and time-specific incidence $\mathrm{Incidence}(a, t) =
    u(a, t) \cdot \lambda(a, t)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

noncomputable section

open ProbabilityTheory
open scoped Matrix Kronecker

/-! ### 2020 COVID-19 Excess-Mortality Adjustment -/

section CovidAdjustment

/-- COVID-19 excess-mortality adjustment factor reducing 2020 Alzheimer's death counts by 15%
(multiplying by `17 / 20 = 0.85`) while leaving all other years unchanged. -/
def covidAdjustedDeaths {K J : ℕ} (isYear2020 : Fin J → Bool) (dRaw : Fin J × Fin K → ℝ)
    (p : Fin J × Fin K) : ℝ :=
  if isYear2020 p.1 then (17 / 20 : ℝ) * dRaw p else dRaw p

/-- Defining equation for `covidAdjustedDeaths`. -/
theorem covidAdjustedDeaths_def {K J : ℕ} (isYear2020 : Fin J → Bool) (dRaw : Fin J × Fin K → ℝ) :
    covidAdjustedDeaths isYear2020 dRaw =
      fun p ↦ if isYear2020 p.1 then (17 / 20 : ℝ) * dRaw p else dRaw p := rfl

@[simp, grind =]
theorem covidAdjustedDeaths_apply {K J : ℕ} (isYear2020 : Fin J → Bool) (dRaw : Fin J × Fin K → ℝ)
    (p : Fin J × Fin K) :
    covidAdjustedDeaths isYear2020 dRaw p =
      if isYear2020 p.1 then (17 / 20 : ℝ) * dRaw p else dRaw p := rfl

/-- Evaluation of `covidAdjustedDeaths` in calendar year 2020. -/
theorem covidAdjustedDeaths_of_isYear2020 {K J : ℕ} {isYear2020 : Fin J → Bool}
    (dRaw : Fin J × Fin K → ℝ) {p : Fin J × Fin K} (h2020 : isYear2020 p.1 = true) :
    covidAdjustedDeaths isYear2020 dRaw p = (17 / 20 : ℝ) * dRaw p := by
  simp [covidAdjustedDeaths_apply, h2020]

/-- Evaluation of `covidAdjustedDeaths` outside calendar year 2020. -/
theorem covidAdjustedDeaths_of_not_isYear2020 {K J : ℕ} {isYear2020 : Fin J → Bool}
    (dRaw : Fin J × Fin K → ℝ) {p : Fin J × Fin K} (hNot : isYear2020 p.1 = false) :
    covidAdjustedDeaths isYear2020 dRaw p = dRaw p := by
  simp [covidAdjustedDeaths_apply, hNot]

/-- Nonnegativity of `covidAdjustedDeaths` for nonnegative mortality counts. -/
theorem covidAdjustedDeaths_nonneg {K J : ℕ} (isYear2020 : Fin J → Bool)
    {dRaw : Fin J × Fin K → ℝ} (hd : ∀ p, 0 ≤ dRaw p) (p : Fin J × Fin K) :
    0 ≤ covidAdjustedDeaths isYear2020 dRaw p := by
  rw [covidAdjustedDeaths_apply]
  split_ifs
  · exact mul_nonneg (by norm_num) (hd p)
  · exact hd p

/-- Monotone downward adjustment `covidAdjustedDeaths isYear2020 dRaw p ≤ dRaw p` for nonnegative
mortality counts. -/
theorem covidAdjustedDeaths_le {K J : ℕ} (isYear2020 : Fin J → Bool)
    {dRaw : Fin J × Fin K → ℝ} (hd : ∀ p, 0 ≤ dRaw p) (p : Fin J × Fin K) :
    covidAdjustedDeaths isYear2020 dRaw p ≤ dRaw p := by
  rw [covidAdjustedDeaths_apply]
  split_ifs
  · linarith [hd p]
  · exact le_rfl

end CovidAdjustment

/-! ### Coupled Two-Stage Ensemble Back-Calculation Pipeline -/

section TwoStagePipeline

/-- Chronological convolutional back-calculation forward matrix $A_i$ associated with a single
ensemble member's Weibull onset-to-death parameters `(k, ϑ)` and reconstructed population surface
`u`. -/
def memberForwardMatrix {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) :
    Matrix (Fin J × Fin K) (Fin J' × Fin K') ℝ :=
  chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid (onsetToDeathDensity k ϑ) u

/-- Defining equation for `memberForwardMatrix`. -/
theorem memberForwardMatrix_def {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) :
    memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid k ϑ u =
      chronologicalBackcalcMatrix aGrid tPts aBasisGrid tBasisGrid (onsetToDeathDensity k ϑ) u :=
  rfl

/-- Tikhonov-regularized chronological incidence hazard coefficient vector
$\boldsymbol{\lambda}_i^* = (A_i^\top A_i + \beta R^\top R)^{-1} A_i^\top \mathbf{d}^{\mathrm{obs}}$
for a single ensemble member with spatial-Laplacian penalty $R = I_{J'} \otimes C$. -/
def memberIncidenceCoeff {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    Fin J' × Fin K' → ℝ :=
  tikhonovEstimator
    (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid k ϑ u)
    dObs
    (spatiotemporalLaplacianPenalty J' K')
    β

/-- Defining equation for `memberIncidenceCoeff`. -/
theorem memberIncidenceCoeff_def {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β =
      tikhonovEstimator
        (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid k ϑ u)
        dObs
        (spatiotemporalLaplacianPenalty J' K')
        β := rfl

/-- Continuous piecewise-constant reconstructed Alzheimer's onset hazard rate $\lambda_i^*(a, t)$
for a single ensemble member. -/
def memberReconstructedHazard {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) (a t : ℝ) : ℝ :=
  piecewiseConstIncidence aBasisGrid tBasisGrid
    ((memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β) ∘ Prod.swap) a t

/-- Defining equation for `memberReconstructedHazard`. -/
theorem memberReconstructedHazard_def {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    memberReconstructedHazard aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β =
      piecewiseConstIncidence aBasisGrid tBasisGrid
        ((memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β) ∘ Prod.swap) := rfl

/-- Continuous reconstructed age- and time-specific Alzheimer's disease incidence density
$\mathrm{Incidence}_i^*(a, t) = u_i(a, t) \cdot \lambda_i^*(a, t)$ for a single ensemble
member. -/
def memberReconstructedIncidence {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) (a t : ℝ) : ℝ :=
  incidenceDensity u (memberReconstructedHazard aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β) a t

/-- Defining equation for `memberReconstructedIncidence`. -/
theorem memberReconstructedIncidence_def {K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ)
    (tPts : Fin J → ℝ) (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : ℝ) (u : ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    memberReconstructedIncidence aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β =
      incidenceDensity u
        (memberReconstructedHazard aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β) :=
  rfl

/-- Monte Carlo ensemble of Tikhonov-regularized back-calculation incidence coefficient vectors
$\{\boldsymbol{\lambda}_i^*\}_{i=1}^{N_e}$ across ensemble members $i \in \mathrm{Fin}\,N_e$. -/
def ensembleIncidenceCoeffs {Ne K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : Fin Ne → ℝ) (u : Fin Ne → ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    Fin Ne → Fin J' × Fin K' → ℝ :=
  fun i ↦ memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i) dObs β

/-- Empirical ensemble mean of the reconstructed Alzheimer's incidence coefficient vectors across
$N_e$ ensemble trajectories. -/
def ensembleMeanIncidenceCoeff {Ne K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : Fin Ne → ℝ) (u : Fin Ne → ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    Fin J' × Fin K' → ℝ :=
  ensembleMean (ensembleIncidenceCoeffs aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β)

/-- Bessel-corrected empirical ensemble covariance matrix of the reconstructed Alzheimer's
incidence coefficient vectors across $N_e$ ensemble trajectories. -/
def ensembleCovIncidenceCoeff {Ne K J K' J' : ℕ} (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (k ϑ : Fin Ne → ℝ) (u : Fin Ne → ℝ → ℝ → ℝ) (dObs : Fin J × Fin K → ℝ) (β : ℝ) :
    Matrix (Fin J' × Fin K') (Fin J' × Fin K') ℝ :=
  ensembleCovarianceMatrix (ensembleIncidenceCoeffs aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β)

/-- **End-to-end well-posedness and global optimality of the two-stage EKI + back-calculation
pipeline.** Given continuous positive demographic inputs `(μPost, ξ, α, u₀Ens)` and
regularization parameter `β > 0`:
1. Every ensemble member's McKendrick–von Foerster population trajectory `u i` is strictly positive
   on `[0, ∞) × [t₀, ∞)`.
2. For every ensemble member `i` and Weibull parameter pair `(k i, ϑ i)`, `memberIncidenceCoeff`
   is the unique global minimizer of the spatial-Laplacian Tikhonov back-calculation objective
   (and of the equivalent augmented least-squares objective).
3. For `Ne ≥ 1`, `ensembleMeanIncidenceCoeff` lies in the affine hull of the member reconstructions,
   and for `Ne ≥ 2`, `ensembleCovIncidenceCoeff` is symmetric positive semi-definite. -/
theorem twoStage_ensemble_pipeline_optimality {Ne K J K' J' : ℕ}
    (t₀ : ℝ) (aGrid : Fin (K + 1) → ℝ) (tPts : Fin J → ℝ)
    (aBasisGrid : Fin (K' + 1) → ℝ) (tBasisGrid : Fin (J' + 1) → ℝ)
    (μPost ξ : Fin Ne → ℝ → ℝ → ℝ) (α : ℝ → ℝ) (u₀Ens : Fin Ne → ℝ → ℝ)
    (k ϑ : Fin Ne → ℝ) (dObs : Fin J × Fin K → ℝ) {β : ℝ} (hβ : 0 < β)
    (hμCont : ∀ i, Continuous (Function.uncurry (μPost i)))
    (hξCont : ∀ i, Continuous (Function.uncurry (ξ i)))
    (hξNonneg : ∀ i, ∀ a ≥ 0, ∀ t ≥ t₀, 0 ≤ ξ i a t)
    (hαPos : ∀ t ≥ t₀, 0 < α t)
    (hu₀Pos : ∀ i, ∀ a ≥ 0, 0 < u₀Ens i a) :
    let u : Fin Ne → ℝ → ℝ → ℝ := fun i ↦ demographicSol t₀ (μPost i) (ξ i) α (u₀Ens i)
    (∀ i, ∀ a ≥ 0, ∀ t ≥ t₀, 0 < u i a t) ∧
      (∀ i, ∀ lam : Fin J' × Fin K' → ℝ,
        tikhonovObjective (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i))
            dObs (spatiotemporalLaplacianPenalty J' K') β
            (memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i) dObs β) ≤
          tikhonovObjective (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i))
            dObs (spatiotemporalLaplacianPenalty J' K') β lam) ∧
      (∀ i, ∀ lam : Fin J' × Fin K' → ℝ,
        lam ≠ memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i) dObs β →
        tikhonovObjective (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i))
            dObs (spatiotemporalLaplacianPenalty J' K') β
            (memberIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i) dObs β) <
          tikhonovObjective (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i))
            dObs (spatiotemporalLaplacianPenalty J' K') β lam) ∧
      (0 < Ne →
        ensembleMeanIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β ∈
          affineSpan ℝ
            (Set.range (ensembleIncidenceCoeffs aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β))) ∧
      (2 ≤ Ne →
        (ensembleCovIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β).IsSymm ∧
          (ensembleCovIncidenceCoeff aGrid tPts aBasisGrid tBasisGrid k ϑ u dObs β).PosSemidef)
        := by
  intro u
  refine ⟨fun i a ha t ht ↦ demographicSol_pos ha ht (hu₀Pos i) hαPos (hξNonneg i)
      (hμCont i) (hξCont i),
    fun i lam ↦ tikhonovObjective_tikhonovEstimator_le dObs
      (posDef_spatiotemporalTikhonovNormalMatrix J' K'
        (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i)) hβ) lam,
    fun i lam hne ↦ tikhonovObjective_lt_of_ne_tikhonovEstimator dObs
      (posDef_spatiotemporalTikhonovNormalMatrix J' K'
        (memberForwardMatrix aGrid tPts aBasisGrid tBasisGrid (k i) (ϑ i) (u i)) hβ) hne,
    fun hNe ↦ ensembleMean_mem_affineSpan_range hNe _,
    fun hNe ↦ ⟨isSymm_ensembleCovarianceMatrix _, posSemidef_ensembleCovarianceMatrix hNe _⟩⟩

end TwoStagePipeline

/-! ### Concrete Non-Degenerate Discrete-Laplacian Tikhonov Witness -/

section TikhonovWitness

private def witnessForwardMat : Matrix (Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = (0, 0) then 1
    else if i = 1 ∧ j = (0, 1) then 2
    else 0

private def witnessDataVec : Fin 2 → ℝ
  | 0 => 3
  | 1 => 5

private def witnessSolVec : Fin 1 × Fin 2 → ℝ
  | (0, 0) => 28 / 17
  | (0, 1) => 33 / 17

/-- Concrete non-degenerate witness on $T = 1$, $K' = 2$, $\beta = 1$ instantiating the discrete
Dirichlet Laplacian $L = \begin{bmatrix} 2 & -1 \\ -1 & 2 \end{bmatrix}$ and Kronecker penalty
$R = I_1 \otimes C$: verifies strict positive definiteness of $A^\top A + \beta R^\top R$, exact
closed-form recovery $\boldsymbol{\lambda}^* = (28/17, 33/17)^\top$, and strict global optimality
$J(\boldsymbol{\lambda}^*) < J(\mathbf{0})$. -/
theorem exists_nontrivial_tikhonovLaplacian_witness :
    ∃ (A : Matrix (Fin 2) (Fin 1 × Fin 2) ℝ) (d : Fin 2 → ℝ) (lamStar : Fin 1 × Fin 2 → ℝ),
      let R := spatiotemporalLaplacianPenalty 1 2
      (tikhonovNormalMatrix A R 1).PosDef ∧
      lamStar ≠ 0 ∧
      tikhonovEstimator A d R 1 = lamStar ∧
      tikhonovObjective A d R 1 lamStar < tikhonovObjective A d R 1 0 := by
  let R := spatiotemporalLaplacianPenalty 1 2
  have hPos : (tikhonovNormalMatrix witnessForwardMat R 1).PosDef :=
    posDef_spatiotemporalTikhonovNormalMatrix 1 2 witnessForwardMat zero_lt_one
  have hNormEq : tikhonovNormalMatrix witnessForwardMat R 1 *ᵥ witnessSolVec =
      witnessForwardMatᵀ *ᵥ witnessDataVec := by
    have hRtR : Rᵀ * R = (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Matrix.poissonTridiag 2 :=
      spatiotemporalLaplacianPenalty_transpose_mul_self 1 2
    ext ⟨t, k⟩
    fin_cases t; fin_cases k
    · simp only [tikhonovNormalMatrix_def, one_smul, hRtR, Matrix.mulVec, dotProduct,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.poissonTridiag_apply, witnessForwardMat, witnessDataVec,
        witnessSolVec, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.isValue]
      norm_num
    · simp only [tikhonovNormalMatrix_def, one_smul, hRtR, Matrix.mulVec, dotProduct,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.poissonTridiag_apply, witnessForwardMat, witnessDataVec,
        witnessSolVec, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.isValue]
      norm_num
  have hEst : tikhonovEstimator witnessForwardMat witnessDataVec R 1 = witnessSolVec := by
    apply (Matrix.mulVec_injective_of_isUnit hPos.isUnit)
    rw [tikhonovNormalMatrix_mulVec_tikhonovEstimator witnessDataVec hPos, hNormEq]
  refine ⟨witnessForwardMat, witnessDataVec, witnessSolVec, hPos, ?_, hEst, ?_⟩
  · intro hZero
    have h0 := congr_fun hZero (0, 0)
    simp [witnessSolVec] at h0
  · rw [← hEst]
    exact tikhonovObjective_lt_of_ne_tikhonovEstimator witnessDataVec hPos fun hZero ↦ by
      have h0 := congr_fun (hEst.symm.trans hZero.symm) (0, 0)
      simp [witnessSolVec] at h0

end TikhonovWitness

end

end Papers.arxiv_2507_20179
