module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcílio Ferreira dos Santos, Cleiton de
   Lima Ricardo, Andreza dos Santos Rodrigues de Melo, "Correlation-Weighted Communicability
   Curvature as a Structural Driver of Dengue Spread: A Bayesian Spatial Analysis of Recife
   (2015-2024)", arXiv:2512.00315 (v3), https://arxiv.org/abs/2512.00315, DOI:
   https://doi.org/10.1016/j.chaos.2026.118089. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00315.SpectralAndThreshold

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Correlation-Weighted Communicability Curvature

Formalization of Section 3.2 (`\label{subsec:ccc}`, Correlation-Weighted Communicability
Curvature $\kappa_{ij}$, Definition 1) and Appendix A.2 spatial-scale sensitivity of dos Santos,
Ricardo, and de Melo (`arXiv:2512.00315v3`), together with Case-2 spectral disproofs for Section
3.1.2 Lemma 2 under both strict ($\rho > \tau$) and non-strict
($\rho \ge \tau$) thresholding, empirical time-series realization, $600\,\mathrm{m}$ and
$800\,\mathrm{m}$ spatial-pruning invariance, and joint standing-hypothesis non-vacuity witnesses
for Section 3.1.1 Theorem 1 and Section 3.2 Definition 1.

## Main declarations

- `Papers.arxiv_2512_00315.corrWeightedCurvature`: pairwise correlation-weighted
  communicability curvature $\kappa_{ij} = C_{ij}(\beta) \, w_{ij}$ (Section 3.2, Definition 1,
  `main.tex:602-607`).
- `Papers.arxiv_2512_00315.vertexMeanCurvature` and
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature`: vertex-level and graph-wide mean
  correlation-weighted curvature.
- `Papers.arxiv_2512_00315.corrWeightedCurvature_nonneg`,
  `Papers.arxiv_2512_00315.corrWeightedCurvature_le_communicability`,
  `Papers.arxiv_2512_00315.corrWeightedCurvature_mono_beta`,
  `Papers.arxiv_2512_00315.corrWeightedCurvature_mono_weight`,
  `Papers.arxiv_2512_00315.corrWeightedCurvature_mono_graph`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_mono_graph`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_le_exp_max_eigenvalue`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_thresholdGraph_anti`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_thresholdGraphGe_anti`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_spatiallyPrunedThresholdGraph_anti_tau`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_spatiallyPrunedThresholdGraphGe_anti_tau`,
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_spatiallyPruned_600_le_800`, and
  `Papers.arxiv_2512_00315.meanCorrWeightedCurvature_spatiallyPrunedThresholdGraphGe_600_le_800`:
  positivity, symmetry, monotonicity, strict/non-strict threshold and spatial-pruning
  antitonicity, $600\,\mathrm{m} \le 800\,\mathrm{m}$ spatial scale monotonicity (Appendix A.2),
  and spectral upper bounds.
- `Papers.arxiv_2512_00315.twoVertexCorr`,
  `Papers.arxiv_2512_00315.twoVertexTimeSeries`,
  `Papers.arxiv_2512_00315.twoVertexTimeSeries_nonneg`,
  `Papers.arxiv_2512_00315.twoVertexTimeSeries_mean`,
  `Papers.arxiv_2512_00315.twoVertexCorr_eq_samplePearson`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph_of_gt`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph_800`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe`,
  `Papers.arxiv_2512_00315.spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe_800`,
  and `Papers.arxiv_2512_00315.lemma2_spectral_disproof`: two-vertex positive-definite
  correlation matrix, nonnegative empirical time-series realization, $600\,\mathrm{m}$ and
  $800\,\mathrm{m}$ spatial-pruning invariance under strict ($\rho > \tau$) and non-strict
  ($\rho \ge \tau$) thresholding, and full standing-hypothesis Case-2 disproof of Section 3.1.2
  Lemma 2 for all $\beta > 0$.
- `Papers.arxiv_2512_00315.communicability_top_fin2_diag`,
  `Papers.arxiv_2512_00315.communicability_top_fin2_offDiag`,
  `Papers.arxiv_2512_00315.meanCommunicability_ne_trace_top_fin2`,
  `Papers.arxiv_2512_00315.corrWeightedCurvature_top_fin2_benchmark`,
  `Papers.arxiv_2512_00315.diffusionPropagator_top_fin2_benchmark`, and
  `Papers.arxiv_2512_00315.corrWeightedCurvature_threeVertex_nonvacuity`: exact closed-form
  hyperbolic evaluations on $K_2$ and joint standing-hypothesis non-vacuity witnesses for Section
  3.1.1 Theorem 1 and Section 3.2 Definition 1.

## Source correspondence

- `arXiv:2512.00315v3` (`main.tex`):
  - Section 3.1.1 (`main.tex:487-504`): Theorem 1.
  - Section 3.1.2 (`main.tex:522-541`): Lemma 2.
  - Section 3.2 (`\label{subsec:ccc}`, `main.tex:591-616`): Definition 1 (`main.tex:602-607`,
    $\kappa_{ij} = C_{ij}(\beta) w_{ij}$ with $w_{ij} \in [0, 1]$) and neighborhood/network-level
    curvature properties.
  - Appendix A.2 (`main.tex:1394-1433`): $600\,\mathrm{m}$ and $800\,\mathrm{m}$ spatial cutoffs
    and non-strict correlation threshold ($\rho \ge \tau$, specifically $\rho \ge 0.4$).

## Formalization notes

- Section 3.1.2 Lemma 2 (`\label{lem:spectral}`, `main.tex:522-541`) identifies the all-pairs mean
  communicability $\bar{C}(\tau) = \frac{1}{|V|^2} \sum_{i,j} (e^{\beta A_\tau})_{ij}$ with the
  normalized matrix trace $\frac{1}{|V|^2} \sum_k e^{\beta \lambda_k(\tau)}$.
  `lemma2_spectral_disproof` refutes this identity on the positive-definite correlation graph at
  $\tau = 1 / 2$ under both Section 2.1 strict thresholding (`thresholdGraph twoVertexCorr (1 / 2)`)
  and Appendix A.2 non-strict thresholding (`thresholdGraphGe twoVertexCorr (1 / 2)`) for every
  $\beta > 0$, showing strict inequality between the trace formula and `meanCommunicability`.
-/

public section

namespace Papers.arxiv_2512_00315

open scoped Matrix

section Curvature

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Definition 1 (Correlation-Weighted Communicability Curvature, Section 3.2,
`main.tex:602-607`).**
Given a simple graph `G`, inverse-temperature scale $\beta \in \mathbb{R}$, and correlation
weights $w : V \to V \to \mathbb{R}$ (typically $w_{ij} \in [0, 1]$), the pairwise
correlation-weighted communicability curvature is $\kappa_{ij} = C_{ij}(\beta) \, w_{ij}$. -/
@[expose] noncomputable def corrWeightedCurvature (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (w : V → V → ℝ) (i j : V) : ℝ :=
  communicability G β i j * w i j

/-- Definitional unfolding of `corrWeightedCurvature`. -/
theorem corrWeightedCurvature_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (w : V → V → ℝ) (i j : V) :
    corrWeightedCurvature G β w i j = communicability G β i j * w i j :=
  rfl

/-- Vertex-level (neighborhood) mean correlation-weighted communicability curvature
$\bar{\kappa}_i = \frac{1}{|V|} \sum_{j \in V} \kappa_{ij}$. -/
@[expose] noncomputable def vertexMeanCurvature (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (w : V → V → ℝ) (i : V) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ j : V, corrWeightedCurvature G β w i j

/-- Definitional unfolding of `vertexMeanCurvature`. -/
theorem vertexMeanCurvature_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (w : V → V → ℝ) (i : V) :
    vertexMeanCurvature G β w i =
      (1 / (Fintype.card V : ℝ)) * ∑ j : V, corrWeightedCurvature G β w i j :=
  rfl

/-- Graph-wide mean correlation-weighted communicability curvature
$\bar{\kappa} = \frac{1}{|V|^2} \sum_{i,j \in V} \kappa_{ij}$. -/
@[expose] noncomputable def meanCorrWeightedCurvature (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (w : V → V → ℝ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V, ∑ j : V, corrWeightedCurvature G β w i j

/-- Definitional unfolding of `meanCorrWeightedCurvature`. -/
theorem meanCorrWeightedCurvature_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) (w : V → V → ℝ) :
    meanCorrWeightedCurvature G β w =
      (1 / ((Fintype.card V : ℝ) ^ 2)) * ∑ i : V, ∑ j : V, corrWeightedCurvature G β w i j :=
  rfl

/-- Graph-wide mean curvature equals the average of vertex mean curvatures across all vertices. -/
theorem meanCorrWeightedCurvature_eq_avg_vertexMeanCurvature (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : ℝ) (w : V → V → ℝ) :
    meanCorrWeightedCurvature G β w =
      (1 / (Fintype.card V : ℝ)) * ∑ i : V, vertexMeanCurvature G β w i := by
  simp only [meanCorrWeightedCurvature, vertexMeanCurvature, ← Finset.mul_sum]
  ring

/-- At $\beta = 0$, $\kappa_{ij} = \delta_{ij} w_{ij}$. -/
@[simp]
theorem corrWeightedCurvature_zero_beta (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (i j : V) :
    corrWeightedCurvature G 0 w i j = if i = j then w i j else 0 := by
  rw [corrWeightedCurvature_apply, communicability_zero]
  split_ifs <;> ring

/-- For $\beta \ge 0$ and nonnegative correlation weights $w_{ij} \ge 0$,
$\kappa_{ij} \ge 0$. -/
theorem corrWeightedCurvature_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ} {i j : V} (hw : 0 ≤ w i j) :
    0 ≤ corrWeightedCurvature G β w i j :=
  mul_nonneg (communicability_nonneg G hβ i j) hw

/-- For $\beta \ge 0$ and bounded correlation weights $w_{ij} \le 1$, weighted curvature is
bounded above by unweighted communicability: $\kappa_{ij} \le C_{ij}(\beta)$. -/
theorem corrWeightedCurvature_le_communicability (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ} {i j : V} (hw : w i j ≤ 1) :
    corrWeightedCurvature G β w i j ≤ communicability G β i j := by
  rw [corrWeightedCurvature_apply]
  exact mul_le_of_le_one_right (communicability_nonneg G hβ i j) hw

/-- Symmetry of correlation-weighted communicability curvature when $w_{ij} = w_{ji}$. -/
theorem corrWeightedCurvature_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (β : ℝ) {w : V → V → ℝ} {i j : V} (hw : w i j = w j i) :
    corrWeightedCurvature G β w i j = corrWeightedCurvature G β w j i := by
  rw [corrWeightedCurvature_apply, corrWeightedCurvature_apply, communicability_symm, hw]

/-- Monotonicity of $\kappa_{ij}$ in $\beta$ for $0 \le \beta_1 \le \beta_2$ and
$w_{ij} \ge 0$. -/
theorem corrWeightedCurvature_mono_beta (G : SimpleGraph V) [DecidableRel G.Adj]
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) {w : V → V → ℝ} {i j : V} (hw : 0 ≤ w i j) :
    corrWeightedCurvature G β₁ w i j ≤ corrWeightedCurvature G β₂ w i j :=
  mul_le_mul_of_nonneg_right (communicability_mono_beta G hβ₁ hβ i j) hw

/-- Monotonicity of $\kappa_{ij}$ in the correlation weights $w_{ij}$ for $\beta \ge 0$. -/
theorem corrWeightedCurvature_mono_weight (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w₁ w₂ : V → V → ℝ} {i j : V} (hw : w₁ i j ≤ w₂ i j) :
    corrWeightedCurvature G β w₁ i j ≤ corrWeightedCurvature G β w₂ i j :=
  mul_le_mul_of_nonneg_left hw (communicability_nonneg G hβ i j)

/-- Monotonicity of $\kappa_{ij}$ under graph inclusion $G_1 \le G_2$ for $\beta \ge 0$ and
$w_{ij} \ge 0$. -/
theorem corrWeightedCurvature_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β)
    {w : V → V → ℝ} {i j : V} (hw : 0 ≤ w i j) :
    corrWeightedCurvature G₁ β w i j ≤ corrWeightedCurvature G₂ β w i j :=
  mul_le_mul_of_nonneg_right (communicability_mono_graph h hβ i j) hw

/-- Nonnegativity of graph-wide mean correlation-weighted curvature for $\beta \ge 0$ and
$w_{ij} \ge 0$. -/
theorem meanCorrWeightedCurvature_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ meanCorrWeightedCurvature G β w := by
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    corrWeightedCurvature_nonneg G hβ (hw i j)

/-- Graph-wide mean weighted curvature is bounded above by mean unweighted communicability
when $\beta \ge 0$ and $w_{ij} \le 1$. -/
theorem meanCorrWeightedCurvature_le_meanCommunicability (G : SimpleGraph V)
    [DecidableRel G.Adj] {β : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ} (hw : ∀ i j, w i j ≤ 1) :
    meanCorrWeightedCurvature G β w ≤ meanCommunicability G β := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    corrWeightedCurvature_le_communicability G hβ (hw i j)

/-- Spectral upper bound on mean correlation-weighted curvature: if $\beta \ge 0$,
$w_{ij} \le 1$, and $\lambda_k \le \lambda_{\max}$ for every eigenvalue of $A$, then
$\bar{\kappa}(G, \beta, w) \le \frac{1}{|V|} e^{\beta \lambda_{\max}}$. -/
theorem meanCorrWeightedCurvature_le_exp_max_eigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] {β lambdaMax : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ}
    (hw : ∀ i j, w i j ≤ 1)
    (heig : ∀ k : V,
      (Matrix.isHermitian_iff_isSymm.mpr
        (G.isSymm_adjMatrix (α := ℝ))).eigenvalues k ≤ lambdaMax) :
    meanCorrWeightedCurvature G β w ≤ (1 / (Fintype.card V : ℝ)) * Real.exp (β * lambdaMax) :=
  (meanCorrWeightedCurvature_le_meanCommunicability G hβ hw).trans
    (meanCommunicability_le_exp_max_eigenvalue G hβ heig)

/-- Antitonicity of mean correlation-weighted curvature on thresholded correlation graphs $G_\tau$
whenever the threshold-dependent correlation weights $w(\tau)$ are nonnegative and antitone in
$\tau$ (e.g., $w_{ij}(\tau) = \max(0, \rho_{ij} - \tau)$). -/
theorem meanCorrWeightedCurvature_thresholdGraph_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraph ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {w : ℝ → V → V → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hw_nonneg : ∀ i j, 0 ≤ w τ₂ i j) (hw_anti : ∀ i j, w τ₂ i j ≤ w τ₁ i j) :
    meanCorrWeightedCurvature (thresholdGraph ρ τ₂) β (w τ₂) ≤
      meanCorrWeightedCurvature (thresholdGraph ρ τ₁) β (w τ₁) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc
    corrWeightedCurvature (thresholdGraph ρ τ₂) β (w τ₂) i j
      ≤ corrWeightedCurvature (thresholdGraph ρ τ₁) β (w τ₂) i j :=
        corrWeightedCurvature_mono_graph (thresholdGraph_anti ρ hτ) hβ (hw_nonneg i j)
    _ ≤ corrWeightedCurvature (thresholdGraph ρ τ₁) β (w τ₁) i j :=
        corrWeightedCurvature_mono_weight (thresholdGraph ρ τ₁) hβ (hw_anti i j)

/-- Antitonicity of mean correlation-weighted curvature on spatially pruned thresholded
correlation graphs `spatiallyPrunedThresholdGraph ρ dist τ dMax` whenever the
threshold-dependent correlation weights $w(\tau)$ are nonnegative and antitone in $\tau$. -/
theorem meanCorrWeightedCurvature_spatiallyPrunedThresholdGraph_anti_tau
    (ρ dist : V → V → ℝ) (dMax : ℝ)
    [∀ τ, DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ dMax).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : ℝ → V → V → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hw_nonneg : ∀ i j, 0 ≤ w τ₂ i j) (hw_anti : ∀ i j, w τ₂ i j ≤ w τ₁ i j) :
    meanCorrWeightedCurvature (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) β (w τ₂) ≤
      meanCorrWeightedCurvature (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) β (w τ₁) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc
    corrWeightedCurvature (spatiallyPrunedThresholdGraph ρ dist τ₂ dMax) β (w τ₂) i j
      ≤ corrWeightedCurvature (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) β (w τ₂) i j :=
        corrWeightedCurvature_mono_graph
          (spatiallyPrunedThresholdGraph_anti_tau ρ dist hτ dMax) hβ (hw_nonneg i j)
    _ ≤ corrWeightedCurvature (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) β (w τ₁) i j :=
        corrWeightedCurvature_mono_weight
          (spatiallyPrunedThresholdGraph ρ dist τ₁ dMax) hβ (hw_anti i j)

/-- Monotonicity of graph-wide mean correlation-weighted curvature under graph inclusion
$G_1 \le G_2$ for $\beta \ge 0$ and $w_{ij} \ge 0$. -/
theorem meanCorrWeightedCurvature_mono_graph {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) {β : ℝ} (hβ : 0 ≤ β)
    {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    meanCorrWeightedCurvature G₁ β w ≤ meanCorrWeightedCurvature G₂ β w := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    corrWeightedCurvature_mono_graph h hβ (hw i j)

/-- Antitonicity of mean correlation-weighted curvature on non-strict thresholded correlation
graphs `thresholdGraphGe ρ τ` ($\rho \ge \tau$, Appendix A.2, `main.tex:1394-1433`) whenever the
threshold-dependent correlation weights $w(\tau)$ are nonnegative and antitone in $\tau$. -/
theorem meanCorrWeightedCurvature_thresholdGraphGe_anti (ρ : V → V → ℝ)
    [∀ τ, DecidableRel (thresholdGraphGe ρ τ).Adj] {β : ℝ} (hβ : 0 ≤ β)
    {w : ℝ → V → V → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hw_nonneg : ∀ i j, 0 ≤ w τ₂ i j) (hw_anti : ∀ i j, w τ₂ i j ≤ w τ₁ i j) :
    meanCorrWeightedCurvature (thresholdGraphGe ρ τ₂) β (w τ₂) ≤
      meanCorrWeightedCurvature (thresholdGraphGe ρ τ₁) β (w τ₁) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc
    corrWeightedCurvature (thresholdGraphGe ρ τ₂) β (w τ₂) i j
      ≤ corrWeightedCurvature (thresholdGraphGe ρ τ₁) β (w τ₂) i j :=
        corrWeightedCurvature_mono_graph (thresholdGraphGe_anti ρ hτ) hβ (hw_nonneg i j)
    _ ≤ corrWeightedCurvature (thresholdGraphGe ρ τ₁) β (w τ₁) i j :=
        corrWeightedCurvature_mono_weight (thresholdGraphGe ρ τ₁) hβ (hw_anti i j)

/-- Antitonicity of mean correlation-weighted curvature on spatially pruned non-strict thresholded
correlation graphs `spatiallyPrunedThresholdGraphGe ρ dist τ dMax` (Appendix A.2,
`main.tex:1394-1433`) whenever the threshold-dependent correlation weights $w(\tau)$ are
nonnegative and antitone in $\tau$. -/
theorem meanCorrWeightedCurvature_spatiallyPrunedThresholdGraphGe_anti_tau
    (ρ dist : V → V → ℝ) (dMax : ℝ)
    [∀ τ, DecidableRel (spatiallyPrunedThresholdGraphGe ρ dist τ dMax).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : ℝ → V → V → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hw_nonneg : ∀ i j, 0 ≤ w τ₂ i j) (hw_anti : ∀ i j, w τ₂ i j ≤ w τ₁ i j) :
    meanCorrWeightedCurvature (spatiallyPrunedThresholdGraphGe ρ dist τ₂ dMax) β (w τ₂) ≤
      meanCorrWeightedCurvature (spatiallyPrunedThresholdGraphGe ρ dist τ₁ dMax) β (w τ₁) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc
    corrWeightedCurvature (spatiallyPrunedThresholdGraphGe ρ dist τ₂ dMax) β (w τ₂) i j
      ≤ corrWeightedCurvature (spatiallyPrunedThresholdGraphGe ρ dist τ₁ dMax) β (w τ₂) i j :=
        corrWeightedCurvature_mono_graph
          (spatiallyPrunedThresholdGraphGe_anti_tau ρ dist hτ dMax) hβ (hw_nonneg i j)
    _ ≤ corrWeightedCurvature (spatiallyPrunedThresholdGraphGe ρ dist τ₁ dMax) β (w τ₁) i j :=
        corrWeightedCurvature_mono_weight
          (spatiallyPrunedThresholdGraphGe ρ dist τ₁ dMax) hβ (hw_anti i j)

/-- Expanding the spatial pruning cutoff from `600` m (`recifeSpatialPruningRadius`) to `800` m
(`recifeExpandedSpatialPruningRadius`) cannot decrease mean correlation-weighted curvature when
$\beta \ge 0$ and $w_{ij} \ge 0$ (Appendix A.2, `main.tex:1394-1433`). -/
theorem meanCorrWeightedCurvature_spatiallyPruned_600_le_800
    (ρ dist : V → V → ℝ) (τ : ℝ)
    [DecidableRel (spatiallyPrunedThresholdGraph ρ dist τ recifeSpatialPruningRadius).Adj]
    [DecidableRel
      (spatiallyPrunedThresholdGraph ρ dist τ recifeExpandedSpatialPruningRadius).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    meanCorrWeightedCurvature
        (spatiallyPrunedThresholdGraph ρ dist τ recifeSpatialPruningRadius) β w ≤
      meanCorrWeightedCurvature
        (spatiallyPrunedThresholdGraph ρ dist τ recifeExpandedSpatialPruningRadius) β w :=
  meanCorrWeightedCurvature_mono_graph (spatiallyPrunedThresholdGraph_600_le_800 ρ dist τ) hβ hw

/-- Under non-strict correlation thresholding ($\rho \ge \tau$, Appendix A.2,
`main.tex:1394-1433`), expanding the spatial cutoff from `600` m to `800` m cannot decrease mean
correlation-weighted curvature when $\beta \ge 0$ and $w_{ij} \ge 0$. -/
theorem meanCorrWeightedCurvature_spatiallyPrunedThresholdGraphGe_600_le_800
    (ρ dist : V → V → ℝ) (τ : ℝ)
    [DecidableRel (spatiallyPrunedThresholdGraphGe ρ dist τ recifeSpatialPruningRadius).Adj]
    [DecidableRel
      (spatiallyPrunedThresholdGraphGe ρ dist τ recifeExpandedSpatialPruningRadius).Adj]
    {β : ℝ} (hβ : 0 ≤ β) {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    meanCorrWeightedCurvature
        (spatiallyPrunedThresholdGraphGe ρ dist τ recifeSpatialPruningRadius) β w ≤
      meanCorrWeightedCurvature
        (spatiallyPrunedThresholdGraphGe ρ dist τ recifeExpandedSpatialPruningRadius) β w :=
  meanCorrWeightedCurvature_mono_graph
    (spatiallyPrunedThresholdGraphGe_600_le_800 ρ dist τ) hβ hw

end Curvature

section ClosedFormBenchmarks

/-- The square of the adjacency matrix of $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is the $2 \times 2$
identity matrix. -/
theorem adjMatrix_top_fin2_sq :
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma adjMatrix_top_fin2_pow_two_mul (m : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ (2 * m) = 1 := by
  rw [pow_mul, adjMatrix_top_fin2_sq, one_pow]

private lemma adjMatrix_top_fin2_pow_two_mul_add_one (m : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ (2 * m + 1) =
      (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ := by
  rw [pow_succ, adjMatrix_top_fin2_pow_two_mul, one_mul]

/-- Closed-form diagonal communicability on $K_2$: $C_{ii}(\beta) = \cosh \beta$. -/
theorem communicability_top_fin2_diag (β : ℝ) (i : Fin 2) :
    communicability (⊤ : SimpleGraph (Fin 2)) β i i = Real.cosh β := by
  let f : ℕ → ℝ := fun k ↦
    (β ^ k / (Nat.factorial k : ℝ)) * (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ k) i i
  have heven_entry : ∀ k : ℕ,
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ (2 * k)) i i = 1 := by
    intro k
    have hpow := adjMatrix_top_fin2_pow_two_mul k
    simpa using congr_fun (congr_fun hpow i) i
  have hodd_entry : ∀ k : ℕ,
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ (2 * k + 1)) i i = 0 := by
    intro k
    have hpow := adjMatrix_top_fin2_pow_two_mul_add_one k
    simpa using congr_fun (congr_fun hpow i) i
  have he : HasSum (fun k : ℕ ↦ f (2 * k)) (Real.cosh β) := by
    dsimp only [f]
    simp only [heven_entry, mul_one]
    exact β.hasSum_cosh
  have ho : HasSum (fun k : ℕ ↦ f (2 * k + 1)) 0 := by
    dsimp only [f]
    simp only [hodd_entry, mul_zero]
    exact hasSum_zero (α := ℝ)
  rw [communicability_eq_tsum]
  change ∑' k : ℕ, f k = Real.cosh β
  rw [(he.even_add_odd ho).tsum_eq, add_zero]

/-- Closed-form off-diagonal communicability on $K_2$: $C_{ij}(\beta) = \sinh \beta$ for
$i \ne j$. -/
theorem communicability_top_fin2_offDiag (β : ℝ) {i j : Fin 2} (hij : i ≠ j) :
    communicability (⊤ : SimpleGraph (Fin 2)) β i j = Real.sinh β := by
  let f : ℕ → ℝ := fun k ↦
    (β ^ k / (Nat.factorial k : ℝ)) * (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ k) i j
  have heven_entry : ∀ k : ℕ,
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ (2 * k)) i j = 0 := by
    intro k
    have hpow := adjMatrix_top_fin2_pow_two_mul k
    simpa [Matrix.one_apply, hij] using congr_fun (congr_fun hpow i) j
  have hodd_entry : ∀ k : ℕ,
      (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ^ (2 * k + 1)) i j = 1 := by
    intro k
    have hpow := adjMatrix_top_fin2_pow_two_mul_add_one k
    simpa [SimpleGraph.adjMatrix_apply, hij] using congr_fun (congr_fun hpow i) j
  have he : HasSum (fun k : ℕ ↦ f (2 * k)) 0 := by
    dsimp only [f]
    simp only [heven_entry, mul_zero]
    exact hasSum_zero (α := ℝ)
  have ho : HasSum (fun k : ℕ ↦ f (2 * k + 1)) (Real.sinh β) := by
    dsimp only [f]
    simp only [hodd_entry, mul_one]
    exact β.hasSum_sinh
  rw [communicability_eq_tsum]
  change ∑' k : ℕ, f k = Real.sinh β
  rw [(he.even_add_odd ho).tsum_eq, zero_add]

/-- Closed-form mean communicability on $K_2$: $\bar{C}(K_2, \beta) = \frac{1}{2} e^\beta$. -/
theorem meanCommunicability_top_fin2 (β : ℝ) :
    meanCommunicability (⊤ : SimpleGraph (Fin 2)) β = Real.exp β / 2 := by
  rw [meanCommunicability_def, totalCommunicability_def, Fintype.card_fin]
  simp only [Fin.sum_univ_two, communicability_top_fin2_diag,
    communicability_top_fin2_offDiag β (by decide : (0 : Fin 2) ≠ 1),
    communicability_top_fin2_offDiag β (by decide : (1 : Fin 2) ≠ 0)]
  have hcs : Real.cosh β + Real.sinh β = Real.exp β := Real.cosh_add_sinh β
  norm_num
  linarith

/-- Counterexample to Section 3.1.2, Lemma 2 (`\label{lem:spectral}`, `main.tex:522-541`): on
the connected graph $K_2$ with $\beta = 1 > 0$, the all-pairs mean communicability
$\bar{C}(K_2, 1) = \frac{1}{2} e$ strictly exceeds the normalized trace
$\frac{1}{|V|^2} \sum_k e^{\lambda_k} = \frac{1}{2} \cosh 1$. -/
theorem meanCommunicability_ne_trace_top_fin2 :
    meanCommunicability (⊤ : SimpleGraph (Fin 2)) 1 ≠
      (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
        ∑ k : Fin 2, Real.exp (1 *
          (Matrix.isHermitian_iff_isSymm.mpr
            ((⊤ : SimpleGraph (Fin 2)).isSymm_adjMatrix (α := ℝ))).eigenvalues k) := by
  rw [← meanDiagonalCommunicability_eq_sum_exp_eigenvalues, meanDiagonalCommunicability_def,
    meanCommunicability_top_fin2, Fintype.card_fin]
  simp only [Fin.sum_univ_two, communicability_top_fin2_diag]
  have hsinh : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have hexp_lt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hexp : Real.cosh 1 + Real.sinh 1 = Real.exp 1 := Real.cosh_add_sinh 1
  norm_num
  linarith

/-- Non-vacuity benchmark on $K_2$ at $\beta = 1$ with correlation weight $w_{01} = 4/5$:
$w_{ij} \in [0, 1]$ holds for all pairs and $\kappa_{01} = \frac{4}{5} \sinh 1 > 0$. -/
theorem corrWeightedCurvature_top_fin2_benchmark :
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 4 / 5
    (∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) ∧
      corrWeightedCurvature (⊤ : SimpleGraph (Fin 2)) 1 w 0 1 = (4 / 5) * Real.sinh 1 := by
  dsimp only
  refine ⟨fun i j ↦ ?_, ?_⟩
  · split_ifs <;> constructor <;> norm_num
  · rw [corrWeightedCurvature_apply,
      communicability_top_fin2_offDiag 1 (by decide : (0 : Fin 2) ≠ 1)]
    norm_num [mul_comm]

end ClosedFormBenchmarks

section Lemma2DisproofAndWitnesses

/-- Concrete 2-vertex symmetric correlation matrix with unit diagonal and off-diagonal entry
$4/5$. -/
@[expose] noncomputable def twoVertexCorr (i j : Fin 2) : ℝ :=
  if i = j then 1 else 4 / 5

/-- Symmetry of `twoVertexCorr`. -/
theorem twoVertexCorr_symm (i j : Fin 2) : twoVertexCorr i j = twoVertexCorr j i := by
  fin_cases i <;> fin_cases j <;> simp [twoVertexCorr]

/-- Unit diagonal of `twoVertexCorr`. -/
theorem twoVertexCorr_diag (i : Fin 2) : twoVertexCorr i i = 1 := by
  fin_cases i <;> simp [twoVertexCorr]

/-- All entries of `twoVertexCorr` lie in $[0, 1]$ (hence in $[-1, 1]$). -/
theorem twoVertexCorr_mem_Icc (i j : Fin 2) : twoVertexCorr i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [twoVertexCorr] <;> norm_num

/-- `twoVertexCorr` is strictly positive definite, witnessing that it is a genuine nonsingular
correlation matrix. -/
theorem twoVertexCorr_posDef (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (twoVertexCorr *ᵥ x) := by
  have hsq :
      x ⬝ᵥ (twoVertexCorr *ᵥ x) =
        (x 0 + (4 / 5 : ℝ) * x 1) ^ 2 + (9 / 25 : ℝ) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, twoVertexCorr]
    norm_num
    ring
  rw [hsq]
  have h1 : 0 ≤ (x 0 + (4 / 5 : ℝ) * x 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (9 / 25 : ℝ) * x 1 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hx1 : x 1 = 0 := by
    have : (9 / 25 : ℝ) * x 1 ^ 2 = 0 := by linarith
    have hx1sq : x 1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hx1sq
  have hx0 : x 0 = 0 := by
    have : (x 0 + (4 / 5 : ℝ) * x 1) ^ 2 = 0 := by linarith
    have hlin : x 0 + (4 / 5 : ℝ) * x 1 = 0 := sq_eq_zero_iff.mp this
    rw [hx1] at hlin
    linarith
  apply hx
  ext i
  fin_cases i <;> assumption

/-- Explicit nonnegative 2-vertex, 5-step empirical time series whose sample Pearson correlation
matrix equals `twoVertexCorr`. -/
@[expose] noncomputable def twoVertexTimeSeries : Fin 2 → Fin 5 → ℝ :=
  ![ ![4, 3, 2, 1, 0], ![3, 4, 2, 0, 1] ]

/-- Every entry of `twoVertexTimeSeries` is nonnegative. -/
theorem twoVertexTimeSeries_nonneg (i : Fin 2) (k : Fin 5) :
    0 ≤ twoVertexTimeSeries i k := by
  revert k
  fin_cases i <;>
    simp only [twoVertexTimeSeries, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true] <;>
    norm_num

/-- Each row of `twoVertexTimeSeries` has empirical mean `2`. -/
theorem twoVertexTimeSeries_mean (i : Fin 2) :
    (∑ k : Fin 5, twoVertexTimeSeries i k) / 5 = 2 := by
  fin_cases i <;>
    simp only [twoVertexTimeSeries, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    norm_num

/-- Sample Pearson correlation of `twoVertexTimeSeries` equals `twoVertexCorr` entrywise. -/
theorem twoVertexCorr_eq_samplePearson (i j : Fin 2) :
    let X := twoVertexTimeSeries
    (∑ k : Fin 5, (X i k - 2) * (X j k - 2)) /
        (Real.sqrt (∑ k : Fin 5, (X i k - 2) ^ 2) *
          Real.sqrt (∑ k : Fin 5, (X j k - 2) ^ 2)) =
      twoVertexCorr i j := by
  dsimp only
  have hsqrt : ∀ a : Fin 2, Real.sqrt (∑ k : Fin 5, (twoVertexTimeSeries a k - 2) ^ 2) =
      Real.sqrt 10 := by
    intro a
    congr 1
    fin_cases a <;>
      simp only [twoVertexTimeSeries, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num
  rw [hsqrt i, hsqrt j, Real.mul_self_sqrt (by norm_num)]
  fin_cases i <;> fin_cases j <;>
    simp only [twoVertexTimeSeries, twoVertexCorr, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    norm_num

/-- For any spatial cutoff `dMax > 100`, spatial pruning of `twoVertexCorr` with vertices at
`![0, 100]` leaves `thresholdGraph` unchanged for every threshold $\tau$. -/
theorem spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph_of_gt {dMax : ℝ}
    (hd : 100 < dMax) :
    let pos : Fin 2 → ℝ := ![0, 100]
    let dist : Fin 2 → Fin 2 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraph twoVertexCorr dist τ dMax =
        thresholdGraph twoVertexCorr τ := by
  intro pos dist τ
  refine spatiallyPrunedThresholdGraph_eq_thresholdGraph_of_dist_lt (fun i j _ ↦ ?_) τ
  dsimp only [pos, dist]
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

/-- Spatial pruning of `twoVertexCorr` at Recife radius `600` meters
(`recifeSpatialPruningRadius`, Section 2.1, `main.tex:321-326`, and Appendix A.2,
`main.tex:1394-1433`) leaves `thresholdGraph` unchanged for every threshold $\tau$ when vertices
lie at `![0, 100]`. -/
theorem spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph :
    let pos : Fin 2 → ℝ := ![0, 100]
    let dist : Fin 2 → Fin 2 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraph twoVertexCorr dist τ recifeSpatialPruningRadius =
        thresholdGraph twoVertexCorr τ :=
  spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph_of_gt
    (by rw [recifeSpatialPruningRadius_def]; norm_num)

/-- Spatial pruning of `twoVertexCorr` at the expanded Recife radius `800` meters
(`recifeExpandedSpatialPruningRadius`, Appendix A.2, `main.tex:1394-1433`) leaves `thresholdGraph`
unchanged for every threshold $\tau$ when vertices lie at `![0, 100]`. -/
theorem spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph_800 :
    let pos : Fin 2 → ℝ := ![0, 100]
    let dist : Fin 2 → Fin 2 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraph twoVertexCorr dist τ recifeExpandedSpatialPruningRadius =
        thresholdGraph twoVertexCorr τ :=
  spatiallyPrunedThresholdGraph_twoVertexCorr_eq_thresholdGraph_of_gt
    (by rw [recifeExpandedSpatialPruningRadius_def]; norm_num)

/-- For any spatial cutoff `dMax > 100`, spatial pruning of `twoVertexCorr` with vertices at
`![0, 100]` leaves the non-strict graph `thresholdGraphGe` ($\rho \ge \tau$, Appendix A.2,
`main.tex:1394-1433`) unchanged for every threshold $\tau$. -/
theorem spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe_of_gt {dMax : ℝ}
    (hd : 100 < dMax) :
    let pos : Fin 2 → ℝ := ![0, 100]
    let dist : Fin 2 → Fin 2 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraphGe twoVertexCorr dist τ dMax =
        thresholdGraphGe twoVertexCorr τ := by
  intro pos dist τ
  refine spatiallyPrunedThresholdGraphGe_eq_thresholdGraphGe_of_dist_lt (fun i j _ ↦ ?_) τ
  dsimp only [pos, dist]
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

/-- Spatial pruning of `twoVertexCorr` at `recifeSpatialPruningRadius` (`600` m) leaves
`thresholdGraphGe` ($\rho \ge \tau$, Appendix A.2, `main.tex:1394-1433`) unchanged for every
threshold $\tau$ when vertices lie at `![0, 100]`. -/
theorem spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe :
    let pos : Fin 2 → ℝ := ![0, 100]
    let dist : Fin 2 → Fin 2 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraphGe twoVertexCorr dist τ recifeSpatialPruningRadius =
        thresholdGraphGe twoVertexCorr τ :=
  spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe_of_gt
    (by rw [recifeSpatialPruningRadius_def]; norm_num)

/-- Spatial pruning of `twoVertexCorr` at `recifeExpandedSpatialPruningRadius` (`800` m) leaves
`thresholdGraphGe` ($\rho \ge \tau$, Appendix A.2, `main.tex:1394-1433`) unchanged for every
threshold $\tau$ when vertices lie at `![0, 100]`. -/
theorem spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe_800 :
    let pos : Fin 2 → ℝ := ![0, 100]
    let dist : Fin 2 → Fin 2 → ℝ := fun i j ↦ |pos i - pos j|
    ∀ τ : ℝ,
      spatiallyPrunedThresholdGraphGe twoVertexCorr dist τ recifeExpandedSpatialPruningRadius =
        thresholdGraphGe twoVertexCorr τ :=
  spatiallyPrunedThresholdGraphGe_twoVertexCorr_eq_thresholdGraphGe_of_gt
    (by rw [recifeExpandedSpatialPruningRadius_def]; norm_num)

/-- **Full standing-hypothesis Case-2 disproof of Section 3.1.2, Lemma 2 (`\label{lem:spectral}`,
`main.tex:522-541`, `arXiv:2512.00315v3`):**
on the symmetric, unit-diagonal, entrywise $[0, 1]$, strictly positive-definite correlation matrix
`ρ := twoVertexCorr` at threshold `τ := 1 / 2`, both the Section 2.1 strict threshold graph
`thresholdGraph ρ τ` ($\rho > \tau$) and the Appendix A.2 non-strict threshold graph
`thresholdGraphGe ρ τ` ($\rho \ge \tau$, `main.tex:1394-1433`) equal the complete connected graph
$K_2$ (`⊤`), and for EVERY $\beta > 0$ the normalized eigenvalue-exponential trace formula
$\frac{1}{|V|^2} \sum_k e^{\beta \lambda_k}$ is strictly less than (hence not equal to) the
all-pairs mean communicability $\bar{C}(G_\tau, \beta)$ under both conventions. -/
theorem lemma2_spectral_disproof :
    let ρ := twoVertexCorr
    let τ : ℝ := 1 / 2
    (∀ i j, ρ i j = ρ j i) ∧
      (∀ i, ρ i i = 1) ∧
      (∀ i j, ρ i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (ρ *ᵥ x)) ∧
      thresholdGraph ρ τ = ⊤ ∧
      thresholdGraphGe ρ τ = ⊤ ∧
      (∀ [DecidableRel (thresholdGraph ρ τ).Adj] (β : ℝ), 0 < β →
        (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
            ∑ k : Fin 2, Real.exp (β *
              (Matrix.isHermitian_iff_isSymm.mpr
                ((thresholdGraph ρ τ).isSymm_adjMatrix (α := ℝ))).eigenvalues k) <
          meanCommunicability (thresholdGraph ρ τ) β ∧
        (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
            ∑ k : Fin 2, Real.exp (β *
              (Matrix.isHermitian_iff_isSymm.mpr
                ((thresholdGraph ρ τ).isSymm_adjMatrix (α := ℝ))).eigenvalues k) ≠
          meanCommunicability (thresholdGraph ρ τ) β) ∧
      (∀ [DecidableRel (thresholdGraphGe ρ τ).Adj] (β : ℝ), 0 < β →
        (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
            ∑ k : Fin 2, Real.exp (β *
              (Matrix.isHermitian_iff_isSymm.mpr
                ((thresholdGraphGe ρ τ).isSymm_adjMatrix (α := ℝ))).eigenvalues k) <
          meanCommunicability (thresholdGraphGe ρ τ) β ∧
        (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
            ∑ k : Fin 2, Real.exp (β *
              (Matrix.isHermitian_iff_isSymm.mpr
                ((thresholdGraphGe ρ τ).isSymm_adjMatrix (α := ℝ))).eigenvalues k) ≠
          meanCommunicability (thresholdGraphGe ρ τ) β) := by
  dsimp only
  have htop : thresholdGraph twoVertexCorr (1 / 2) = ⊤ := by
    refine thresholdGraph_eq_top_of_lt fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [twoVertexCorr]; norm_num
    · simp [twoVertexCorr]; norm_num
    · exact absurd rfl hij
  have htopGe : thresholdGraphGe twoVertexCorr (1 / 2) = ⊤ := by
    refine thresholdGraphGe_eq_top_of_le fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [twoVertexCorr]; norm_num
    · simp [twoVertexCorr]; norm_num
    · exact absurd rfl hij
  refine ⟨twoVertexCorr_symm, twoVertexCorr_diag, twoVertexCorr_mem_Icc,
    twoVertexCorr_posDef, htop, htopGe, ?_, ?_⟩
  · intro _ β hβ
    have hadj01 : (thresholdGraph twoVertexCorr (1 / 2)).Adj 0 1 := by
      rw [htop]
      decide
    have hlt :
        (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
            ∑ k : Fin 2, Real.exp (β *
              (Matrix.isHermitian_iff_isSymm.mpr
                ((thresholdGraph twoVertexCorr (1 / 2)).isSymm_adjMatrix
                  (α := ℝ))).eigenvalues k) <
          meanCommunicability (thresholdGraph twoVertexCorr (1 / 2)) β := by
      rw [← meanDiagonalCommunicability_eq_sum_exp_eigenvalues]
      exact meanDiagonalCommunicability_lt_meanCommunicability
        (thresholdGraph twoVertexCorr (1 / 2)) ⟨0, 1, hadj01⟩ hβ
    exact ⟨hlt, ne_of_lt hlt⟩
  · intro _ β hβ
    have hadj01 : (thresholdGraphGe twoVertexCorr (1 / 2)).Adj 0 1 := by
      rw [htopGe]
      decide
    have hlt :
        (1 / ((Fintype.card (Fin 2) : ℝ) ^ 2)) *
            ∑ k : Fin 2, Real.exp (β *
              (Matrix.isHermitian_iff_isSymm.mpr
                ((thresholdGraphGe twoVertexCorr (1 / 2)).isSymm_adjMatrix
                  (α := ℝ))).eigenvalues k) <
          meanCommunicability (thresholdGraphGe twoVertexCorr (1 / 2)) β := by
      rw [← meanDiagonalCommunicability_eq_sum_exp_eigenvalues]
      exact meanDiagonalCommunicability_lt_meanCommunicability
        (thresholdGraphGe twoVertexCorr (1 / 2)) ⟨0, 1, hadj01⟩ hβ
    exact ⟨hlt, ne_of_lt hlt⟩

/-- Unconditional joint standing-hypothesis non-vacuity benchmark for Section 3.1.1 Theorem 1
(`\label{thm:linear-diffusion}`, `main.tex:487-504`) on $K_2$ at $\beta = 1$, $t = 1$: the
diffusion propagator evaluates to $\cosh 1$ on the source vertex `0` and strictly positive
$\sinh 1$ on the adjacent vertex `1`. -/
theorem diffusionPropagator_top_fin2_benchmark :
    diffusionPropagator (⊤ : SimpleGraph (Fin 2)) 1 1 0 0 = Real.cosh 1 ∧
      diffusionPropagator (⊤ : SimpleGraph (Fin 2)) 1 1 0 1 = Real.sinh 1 ∧
      0 < diffusionPropagator (⊤ : SimpleGraph (Fin 2)) 1 1 0 1 := by
  have h00 : diffusionPropagator (⊤ : SimpleGraph (Fin 2)) 1 1 0 0 = Real.cosh 1 := by
    rw [diffusionPropagator_apply, mul_one, communicability_top_fin2_diag]
  have h01 : diffusionPropagator (⊤ : SimpleGraph (Fin 2)) 1 1 0 1 = Real.sinh 1 := by
    rw [diffusionPropagator_apply, mul_one,
      communicability_top_fin2_offDiag 1 (by decide : (0 : Fin 2) ≠ 1)]
  have hpos : 0 < diffusionPropagator (⊤ : SimpleGraph (Fin 2)) 1 1 0 1 := by
    rw [h01, Real.sinh_eq]
    have hexp_lt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨h00, h01, hpos⟩

/-- Unconditional joint standing-hypothesis non-vacuity witness for Section 3.2 Definition 1
(`\label{subsec:ccc}`, `main.tex:591-616`, `main.tex:602-607`) on
`thresholdGraph threeVertexCorr (2 / 5)` with $\beta = 1$ and $w = \mathrm{threeVertexCorr}$:
verifies that $w_{ij} \in [0, 1]$, `threeVertexCorr` is symmetric, unit-diagonal, and positive
(semi)definite, $\kappa_{01} > 0$, $\bar{\kappa}_0 > 0$, $\bar{\kappa} > 0$, and
$\bar{\kappa} \le \bar{C}(G, 1)$. -/
theorem corrWeightedCurvature_threeVertex_nonvacuity :
    let G := thresholdGraph threeVertexCorr (2 / 5)
    let w := threeVertexCorr
    (∀ i j, 0 ≤ w i j ∧ w i j ≤ 1) ∧
      (∀ i j, threeVertexCorr i j = threeVertexCorr j i) ∧
      (∀ i, threeVertexCorr i i = 1) ∧
      (∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (threeVertexCorr *ᵥ x)) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (threeVertexCorr *ᵥ x)) ∧
      (∀ [DecidableRel G.Adj],
        0 < corrWeightedCurvature G 1 w 0 1 ∧
        0 < vertexMeanCurvature G 1 w 0 ∧
        0 < meanCorrWeightedCurvature G 1 w ∧
        meanCorrWeightedCurvature G 1 w ≤ meanCommunicability G 1) := by
  dsimp only
  have hpsd : ∀ x : Fin 3 → ℝ, 0 ≤ x ⬝ᵥ (threeVertexCorr *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · exact (threeVertexCorr_posDef x hx).le
  refine ⟨threeVertexCorr_mem_Icc, threeVertexCorr_symm, threeVertexCorr_diag, hpsd,
    threeVertexCorr_posDef, ?_⟩
  intro _
  have hw01_eq : threeVertexCorr 0 1 = 4 / 5 := rfl
  have hw10_eq : threeVertexCorr 1 0 = 4 / 5 := (threeVertexCorr_symm 1 0).trans hw01_eq
  have h01 : (thresholdGraph threeVertexCorr (2 / 5)).Adj 0 1 := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [hw01_eq]; norm_num
    · rw [hw10_eq]; norm_num
  have hcomm01 : 0 < communicability (thresholdGraph threeVertexCorr (2 / 5)) 1 0 1 := by
    have hlt :=
      (thresholdGraph threeVertexCorr (2 / 5)).communicability_strictMono_beta_of_adj
        h01 le_rfl zero_lt_one
    have hzero : (thresholdGraph threeVertexCorr (2 / 5)).communicability 0 0 1 = 0 := by
      rw [SimpleGraph.communicability_zero]
      simp
    exact hzero ▸ hlt
  have hw01 : (0 : ℝ) < threeVertexCorr 0 1 := by
    rw [hw01_eq]
    norm_num
  have hkappa01 :
      0 < corrWeightedCurvature (thresholdGraph threeVertexCorr (2 / 5)) 1 threeVertexCorr 0 1 := by
    rw [corrWeightedCurvature_apply]
    exact mul_pos hcomm01 hw01
  have hnonneg : ∀ i j : Fin 3,
      0 ≤ corrWeightedCurvature (thresholdGraph threeVertexCorr (2 / 5)) 1
        threeVertexCorr i j :=
    fun i j ↦ corrWeightedCurvature_nonneg _ zero_le_one (threeVertexCorr_mem_Icc i j).1
  have hrow :
      0 < ∑ j : Fin 3,
        corrWeightedCurvature (thresholdGraph threeVertexCorr (2 / 5)) 1 threeVertexCorr 0 j :=
    lt_of_lt_of_le hkappa01
      (Finset.single_le_sum (fun j _ ↦ hnonneg 0 j) (Finset.mem_univ (1 : Fin 3)))
  have hvertex_pos :
      0 < vertexMeanCurvature (thresholdGraph threeVertexCorr (2 / 5)) 1 threeVertexCorr 0 := by
    rw [vertexMeanCurvature_def]
    exact mul_pos (by positivity) hrow
  have hmean_pos :
      0 < meanCorrWeightedCurvature (thresholdGraph threeVertexCorr (2 / 5)) 1 threeVertexCorr := by
    rw [meanCorrWeightedCurvature_def]
    refine mul_pos (by positivity) ?_
    exact lt_of_lt_of_le hrow
      (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j) (Finset.mem_univ (0 : Fin 3)))
  have hmean_le :
      meanCorrWeightedCurvature (thresholdGraph threeVertexCorr (2 / 5)) 1 threeVertexCorr ≤
        meanCommunicability (thresholdGraph threeVertexCorr (2 / 5)) 1 :=
    meanCorrWeightedCurvature_le_meanCommunicability _ zero_le_one
      (fun i j ↦ (threeVertexCorr_mem_Icc i j).2)
  exact ⟨hkappa01, hvertex_pos, hmean_pos, hmean_le⟩

end Lemma2DisproofAndWitnesses

end Papers.arxiv_2512_00315
