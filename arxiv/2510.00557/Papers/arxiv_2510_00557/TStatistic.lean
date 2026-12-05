module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvyn K. Bladen, D. Richard Cutler, Alan
   Wisler, "Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance
   Measures", arXiv:2510.00557 (v1), https://arxiv.org/abs/2510.00557. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00557.LocoImportance
public import Papers.arxiv_2510_00557.PermuteAndPredict

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Regression $t$-Statistics, Expected Centered Gram Matrix, and Exact LOCO Equivalence

Formalization under standard Lean axioms of the centered sample predictor matrix and its
first-principles expected Gram identity, the classical ordinary-least-squares coordinate standard
error and regression $t$-statistic, the plug-in expected-Gram $t$-statistic closed form as a
function of collinearity $\Delta$, the exact scaling equivalence between $|t_i|$ and
Leave-One-Covariate-Out (LOCO) variable importance (both under uniform absorption and directly from
population-OLS retraining optimality), parity-rescaled identities, explicit negative-slope Gaussian
counterexamples, and a joint $20 \times 3$ Gaussian simulation witness from `arXiv:2510.00557v1`.

## Main declarations

- **Centered sample predictor matrix & expected centered Gram identity**:
  `Papers.arxiv_2510_00557.centeredSamplePredictors`,
  `Papers.arxiv_2510_00557.centeredSamplePredictors_col_sum_eq_zero`,
  `Papers.arxiv_2510_00557.covariance_centeredSamplePredictors_row`,
  `Papers.arxiv_2510_00557.expectedCenteredGram`,
  `Papers.arxiv_2510_00557.expectedCenteredGram_eq`,
  `Papers.arxiv_2510_00557.unbiased_sampleCov_centeredSamplePredictors`,
  `Papers.arxiv_2510_00557.expectedCenteredGram_eq_smul_one_add_onesMatrix`,
  `Papers.arxiv_2510_00557.posDef_expectedCenteredGram`,
  `Papers.arxiv_2510_00557.inv_expectedCenteredGram_diag`.
- **Classical regression $t$-statistic & plug-in expected-Gram closed form**:
  `Papers.arxiv_2510_00557.olsStandardError`, `Papers.arxiv_2510_00557.tStatistic`,
  `Papers.arxiv_2510_00557.tStatistic_eq_closedForm`,
  `Papers.arxiv_2510_00557.tStatistic_helmert_collinearity`,
  `Papers.arxiv_2510_00557.plugInTStatistic`,
  `Papers.arxiv_2510_00557.tStatistic_eq_plugInTStatistic`,
  `Papers.arxiv_2510_00557.plugInTStatistic_eq_closedForm`,
  `Papers.arxiv_2510_00557.plugInTStatistic_zero_collinearity`,
  `Papers.arxiv_2510_00557.tendsto_plugInTStatistic_nhdsWithin_one`.
- **Exact LOCO--$t$-statistic scaling & first-principles OLS-retrained identities**:
  `Papers.arxiv_2510_00557.abs_tStatistic_eq_popLocoImportance_mul_sqrt`,
  `Papers.arxiv_2510_00557.tStatistic_eq_popLocoImportance_mul_sqrt_of_nonneg`,
  `Papers.arxiv_2510_00557.abs_tStatistic_eq_sampleLocoImportance_mul_sqrt`,
  `Papers.arxiv_2510_00557.tStatistic_eq_sampleLocoImportance_mul_sqrt_of_nonneg`,
  `Papers.arxiv_2510_00557.abs_plugInTStatistic_eq_popLocoImportance_mul_sqrt`,
  `Papers.arxiv_2510_00557.abs_plugInTStatistic_eq_sampleLocoImportance_mul_sqrt`,
  `Papers.arxiv_2510_00557.abs_tStatistic_eq_popLocoImportance_of_isMinOn_dropFeature`,
  `Papers.arxiv_2510_00557.abs_tStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature`,
  `Papers.arxiv_2510_00557.abs_plugInTStatistic_eq_popLocoImportance_of_isMinOn_dropFeature`,
  `Papers.arxiv_2510_00557.abs_plugInTStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature`,
  `Papers.arxiv_2510_00557.abs_tStatistic_mul_sqrt_inv_eq_popLocoImportance`.
- **Negative-slope Gaussian counterexamples & master simulation witness**:
  `Papers.arxiv_2510_00557.negSlope_loco_exact_signed_counterexample`,
  `Papers.arxiv_2510_00557.negSlope_loco_simplified_signed_counterexample`,
  `Papers.arxiv_2510_00557.negSlope_tStatistic_loco_signed_counterexample`,
  `Papers.arxiv_2510_00557.sample_simulation_benchmark_witness`,
  `Papers.arxiv_2510_00557.master_gaussian_simulation_witness`.

## Source correspondence

From `main.tex` (`arXiv:2510.00557v1`):

- `\label{app:t_stat}`, `\label{eq:xtxi_simp3}`:
  `centeredSamplePredictors`, `centeredSamplePredictors_col_sum_eq_zero`,
  `centeredSamplePredictors_eq_sum_weights`, `covariance_centeredSamplePredictors_row`,
  `integrable_gramMatrix_centeredSamplePredictors`, `expectedCenteredGram`,
  `expectedCenteredGram_eq`, `unbiased_sampleCov_centeredSamplePredictors`,
  `expectedCenteredGram_eq_smul_one_add_onesMatrix`, `posDef_expectedCenteredGram`,
  `inv_expectedCenteredGram_diag`.
- `\label{def:t}`, `\label{eq:t_stat}`:
  `olsStandardError`, `olsStandardError_pos_of_eq_smul`, `tStatistic`, `tStatistic_eq_closedForm`,
  `tStatistic_helmert_collinearity`, `plugInTStatistic`, `tStatistic_eq_plugInTStatistic`,
  `plugInTStatistic_eq_closedForm`, `plugInTStatistic_zero_collinearity`,
  `tendsto_plugInTStatistic_nhdsWithin_one`.
- `\label{th:loco_t}`, `\label{fig:t_vs_loco}`:
  `abs_tStatistic_eq_popLocoImportance_mul_sqrt`,
  `tStatistic_eq_popLocoImportance_mul_sqrt_of_nonneg`,
  `abs_tStatistic_eq_sampleLocoImportance_mul_sqrt`,
  `tStatistic_eq_sampleLocoImportance_mul_sqrt_of_nonneg`,
  `abs_plugInTStatistic_eq_popLocoImportance_mul_sqrt`,
  `abs_plugInTStatistic_eq_sampleLocoImportance_mul_sqrt`,
  `abs_tStatistic_eq_popLocoImportance_of_isMinOn_dropFeature`,
  `abs_tStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature`,
  `abs_plugInTStatistic_eq_popLocoImportance_of_isMinOn_dropFeature`,
  `abs_plugInTStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature`,
  `abs_tStatistic_mul_sqrt_inv_eq_popLocoImportance`.
- `\label{ss2:sim_design}`, `\label{ss2:data}`:
  `sample_simulation_benchmark_witness`, `master_gaussian_simulation_witness`.

## Formalization Notes

In `arXiv:2510.00557v1`, `\label{def:t}` defines
$t_i = \hat{\beta}_i / \mathrm{SE}(\hat{\beta}_i)$, which carries the sign of $\hat{\beta}_i$,
whereas `\label{def:loco}` defines $\mathrm{LOCO}_i \ge 0$ via the principal
square root of the validation squared-error loss difference. Combining `\label{eq:loco_c_simp}`
with `\label{eq:t_stat}` led `\label{th:loco_t}` to state
$t_i = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$. When $\beta_i < 0$, one has
$t_i < 0$ while $\mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)} > 0$. Both the sharp
general identity $|t_i| = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$ valid for all
$\beta_i \in \mathbb{R}$ and the literal source identity for $0 \le \beta_i$ are proved below,
together with explicit Gaussian counterexamples (`negSlope_loco_exact_signed_counterexample`,
`negSlope_loco_simplified_signed_counterexample`, and
`negSlope_tStatistic_loco_signed_counterexample`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2510_00557

/-! ### 1. Centered Sample Predictor Matrix and Expected Centered Gram Identity -/

section ExpectedCenteredGram

/-- Column-centered sample predictor matrix
$\tilde{\mathbf{X}}(\omega)_{k, j} = \mathbf{X}(\omega)_{k, j} -
  \frac{1}{n} \sum_{m \in \mathrm{Fin}\,n} \mathbf{X}(\omega)_{m, j}$
induced by latent sample matrix $\mathbf{Z}$ and collinearity parameter $\Delta$. -/
noncomputable def centeredSamplePredictors {Ω κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (ω : Ω) : Matrix (Fin n) κ ℝ :=
  Matrix.of fun k j ↦
    latentSamplePredictors Z Δ ω k j -
      (1 / (n : ℝ)) * ∑ m : Fin n, latentSamplePredictors Z Δ ω m j

lemma centeredSamplePredictors_def {Ω κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (ω : Ω) :
    centeredSamplePredictors Z Δ ω =
      Matrix.of fun k j ↦
        latentSamplePredictors Z Δ ω k j -
          (1 / (n : ℝ)) * ∑ m : Fin n, latentSamplePredictors Z Δ ω m j := rfl

@[simp, grind =]
lemma centeredSamplePredictors_apply {Ω κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (ω : Ω) (k : Fin n) (j : κ) :
    centeredSamplePredictors Z Δ ω k j =
      latentSamplePredictors Z Δ ω k j -
        (1 / (n : ℝ)) * ∑ m : Fin n, latentSamplePredictors Z Δ ω m j := rfl

/-- Every predictor column of `centeredSamplePredictors Z Δ ω` has zero sample sum when $0 < n$. -/
theorem centeredSamplePredictors_col_sum_eq_zero {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    {n : ℕ} (hn : 0 < n) (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (ω : Ω) (j : κ) :
    (∑ k : Fin n, centeredSamplePredictors Z Δ ω k j) = 0 := by
  simp_rw [centeredSamplePredictors_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]; ring

/-- Centering-projection expansion of `centeredSamplePredictors`: entry $(k, j)$ is a linear
combination across observation rows $m \in \mathrm{Fin}\,n$ with weight $1 - 1 / n$ at $m = k$ and
$-1 / n$ at $m \ne k$. -/
theorem centeredSamplePredictors_eq_sum_weights {Ω κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (ω : Ω) (k : Fin n) (j : κ) :
    centeredSamplePredictors Z Δ ω k j =
      ∑ m : Fin n,
        (if m = k then 1 - 1 / (n : ℝ) else -(1 / (n : ℝ))) *
          latentSamplePredictors Z Δ ω m j := by
  have hterm : ∀ m : Fin n,
      (if m = k then 1 - 1 / (n : ℝ) else -(1 / (n : ℝ))) * latentSamplePredictors Z Δ ω m j =
        (if m = k then latentSamplePredictors Z Δ ω m j else 0) -
          (1 / (n : ℝ)) * latentSamplePredictors Z Δ ω m j := fun m ↦ by
    by_cases hmk : m = k
    · rw [ite_eq_left hmk, ite_eq_left hmk]; ring
    · rw [ite_eq_right hmk, ite_eq_right hmk]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k,
    ite_eq_left (Finset.mem_univ k), ← Finset.mul_sum, centeredSamplePredictors_apply]

private lemma sum_sq_centering_weights {n : ℕ} (k : Fin n) :
    (∑ m : Fin n, (if m = k then 1 - 1 / (n : ℝ) else -(1 / (n : ℝ))) ^ 2) =
      1 - 1 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have hsq : ∀ m : Fin n,
      (if m = k then 1 - 1 / (n : ℝ) else -(1 / (n : ℝ))) ^ 2 =
        (if m = k then (1 : ℝ) - 2 / (n : ℝ) else 0) + (1 / (n : ℝ)) ^ 2 := fun m ↦ by
    by_cases hmk : m = k
    · rw [ite_eq_left hmk, ite_eq_left hmk]; ring
    · rw [ite_eq_right hmk, ite_eq_right hmk]; ring
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k,
    ite_eq_left (Finset.mem_univ k), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn_ne]; ring

private lemma measurable_vecMul_collinearity_coord {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Δ : ℝ) (i : κ) :
    Measurable (fun z : κ → ℝ ↦ (z ᵥ* collinearityMatrix κ Δ) i) := by
  change Measurable (fun z : κ → ℝ ↦ ∑ l : κ, z l * collinearityMatrix κ Δ l i)
  exact Finset.measurable_sum Finset.univ fun l _ ↦ (measurable_pi_apply l).mul measurable_const

private lemma memLp_two_latentSamplePredictors {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ}
    [IsStandardLatentSample Z μ] (Δ : ℝ) (k : Fin n) (j : κ) :
    MemLp (fun ω ↦ latentSamplePredictors Z Δ ω k j) 2 μ := by
  let _ := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) k
  have heq : (fun ω ↦ latentSamplePredictors Z Δ ω k j) =
      fun ω ↦ latentPredictors (fun ω' j' ↦ Z ω' k j') Δ ω j := by
    ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω k) j
  rw [heq]; exact memLp_two_latentPredictors IsStandardLatentVector.memLp_two Δ j

private lemma integral_latentSamplePredictors_eq_zero {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] (Δ : ℝ) (k : Fin n) (j : κ) :
    ∫ ω, latentSamplePredictors Z Δ ω k j ∂μ = 0 := by
  let _ := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) k
  have heq : (fun ω ↦ latentSamplePredictors Z Δ ω k j) =
      fun ω ↦ latentPredictors (fun ω' j' ↦ Z ω' k j') Δ ω j := by
    ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω k) j
  rw [heq]
  exact integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
    IsStandardLatentVector.mean_zero Δ j

/-- Every entry of `centeredSamplePredictors Z Δ` belongs to `L²(μ)` under
`IsStandardLatentSample Z μ`. -/
lemma memLp_two_centeredSamplePredictors {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype κ] [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ}
    [IsStandardLatentSample Z μ] (Δ : ℝ) (k : Fin n) (j : κ) :
    MemLp (fun ω ↦ centeredSamplePredictors Z Δ ω k j) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ m : Fin n, latentSamplePredictors Z Δ ω m j) 2 μ :=
    memLp_finsetSum Finset.univ fun m _ ↦ memLp_two_latentSamplePredictors Δ m j
  exact (memLp_two_latentSamplePredictors Δ k j).sub (hsum.const_mul (1 / (n : ℝ)))

/-- Every entry of `centeredSamplePredictors Z Δ` has expectation zero under
`IsStandardLatentSample Z μ`. -/
lemma integral_centeredSamplePredictors_eq_zero {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ}
    [IsStandardLatentSample Z μ] (Δ : ℝ) (k : Fin n) (j : κ) :
    ∫ ω, centeredSamplePredictors Z Δ ω k j ∂μ = 0 := by
  simp_rw [centeredSamplePredictors_apply]
  have hsumL2 : MemLp (fun ω ↦ ∑ m : Fin n, latentSamplePredictors Z Δ ω m j) 2 μ :=
    memLp_finsetSum Finset.univ fun m _ ↦ memLp_two_latentSamplePredictors Δ m j
  rw [integral_sub ((memLp_two_latentSamplePredictors Δ k j).integrable one_le_two)
      ((hsumL2.const_mul (1 / (n : ℝ))).integrable one_le_two),
    integral_latentSamplePredictors_eq_zero Δ k j, integral_const_mul,
    integral_finsetSum Finset.univ
      fun m _ ↦ (memLp_two_latentSamplePredictors Δ m j).integrable one_le_two]
  have hzero : (∑ m : Fin n, ∫ ω, latentSamplePredictors Z Δ ω m j ∂μ) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ integral_latentSamplePredictors_eq_zero Δ m j
  rw [hzero, mul_zero, sub_zero]

private lemma covariance_latentSamplePredictors_entries {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] (Δ : ℝ)
    (m₁ m₂ : Fin n) (i j : κ) :
    covariance (fun ω ↦ latentSamplePredictors Z Δ ω m₁ i)
        (fun ω ↦ latentSamplePredictors Z Δ ω m₂ j) μ =
      if m₁ = m₂ then (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i j else 0 := by
  by_cases hm : m₁ = m₂
  · subst hm
    rw [ite_eq_left rfl]
    let _ := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) m₁
    have h₁ : (fun ω ↦ latentSamplePredictors Z Δ ω m₁ i) =
        fun ω ↦ latentPredictors (fun ω' j' ↦ Z ω' m₁ j') Δ ω i := by
      ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω m₁) i
    have h₂ : (fun ω ↦ latentSamplePredictors Z Δ ω m₁ j) =
        fun ω ↦ latentPredictors (fun ω' j' ↦ Z ω' m₁ j') Δ ω j := by
      ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω m₁) j
    rw [h₁, h₂, ← covMatrix_apply, covMatrix_latentPredictors Δ]
  · rw [ite_eq_right hm]
    have hrows := IsStandardLatentSample.indepFun_rows (Z := Z) (μ := μ) hm
    have hind : (fun ω ↦ latentSamplePredictors Z Δ ω m₁ i) ⟂ᵢ[μ]
        (fun ω ↦ latentSamplePredictors Z Δ ω m₂ j) := by
      have heq₁ : (fun ω ↦ latentSamplePredictors Z Δ ω m₁ i) =
          (fun z : κ → ℝ ↦ (z ᵥ* collinearityMatrix κ Δ) i) ∘ fun ω j' ↦ Z ω m₁ j' := by
        ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω m₁) i
      have heq₂ : (fun ω ↦ latentSamplePredictors Z Δ ω m₂ j) =
          (fun z : κ → ℝ ↦ (z ᵥ* collinearityMatrix κ Δ) j) ∘ fun ω j' ↦ Z ω m₂ j' := by
        ext ω; exact congr_fun (latentSamplePredictors_row Z Δ ω m₂) j
      rw [heq₁, heq₂]
      exact hrows.comp (measurable_vecMul_collinearity_coord Δ i)
        (measurable_vecMul_collinearity_coord Δ j)
    exact hind.covariance_eq_zero (memLp_two_latentSamplePredictors Δ m₁ i)
      (memLp_two_latentSamplePredictors Δ m₂ j)

/-- Rowwise centered predictor covariance: for every observation row $k \in \mathrm{Fin}\,n$,
$\mathrm{cov}(\tilde{X}_{k, i}, \tilde{X}_{k, j}) =
  (1 - 1 / n) (\mathbf{A} \mathbf{A}^{\mathsf{T}})_{ij}$. -/
theorem covariance_centeredSamplePredictors_row {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ}
    [IsStandardLatentSample Z μ] (Δ : ℝ) (k : Fin n) (i j : κ) :
    covariance (fun ω ↦ centeredSamplePredictors Z Δ ω k i)
        (fun ω ↦ centeredSamplePredictors Z Δ ω k j) μ =
      (1 - 1 / (n : ℝ)) * (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i j := by
  let w : Fin n → ℝ := fun m ↦ if m = k then 1 - 1 / (n : ℝ) else -(1 / (n : ℝ))
  have hCi : (fun ω ↦ centeredSamplePredictors Z Δ ω k i) =
      fun ω ↦ ∑ m : Fin n, w m * latentSamplePredictors Z Δ ω m i := by
    ext ω; exact centeredSamplePredictors_eq_sum_weights Z Δ ω k i
  have hCj : (fun ω ↦ centeredSamplePredictors Z Δ ω k j) =
      fun ω ↦ ∑ l : Fin n, w l * latentSamplePredictors Z Δ ω l j := by
    ext ω; exact centeredSamplePredictors_eq_sum_weights Z Δ ω k j
  rw [hCi, hCj, covariance_fun_sum_fun_sum
    (fun m ↦ (memLp_two_latentSamplePredictors Δ m i).const_mul (w m))
    (fun l ↦ (memLp_two_latentSamplePredictors Δ l j).const_mul (w l))]
  set σ : ℝ := (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i j
  have hinner : ∀ m : Fin n,
      (∑ l : Fin n,
          covariance (fun ω ↦ w m * latentSamplePredictors Z Δ ω m i)
            (fun ω ↦ w l * latentSamplePredictors Z Δ ω l j) μ) =
        w m ^ 2 * σ := fun m ↦ by
    rw [Finset.sum_eq_single m]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_latentSamplePredictors_entries Δ m m i j, ite_eq_left rfl]
      dsimp [σ]; ring
    · intro l _ hlm
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_latentSamplePredictors_entries Δ m l i j, ite_eq_right (Ne.symm hlm),
        mul_zero, mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ m))
  simp_rw [hinner]
  rw [← Finset.sum_mul]; dsimp [w]; rw [sum_sq_centering_weights k]

/-- Every entry of `gramMatrix (centeredSamplePredictors Z Δ ω)` is integrable under
`IsStandardLatentSample Z μ`. -/
theorem integrable_gramMatrix_centeredSamplePredictors {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype κ] [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ}
    [IsStandardLatentSample Z μ] (Δ : ℝ) (i j : κ) :
    Integrable (fun ω ↦ gramMatrix (centeredSamplePredictors Z Δ ω) i j) μ := by
  simp_rw [gramMatrix_apply]
  exact integrable_finsetSum Finset.univ
    (f := fun k ω ↦ centeredSamplePredictors Z Δ ω k i * centeredSamplePredictors Z Δ ω k j)
    fun k _ ↦ (memLp_two_centeredSamplePredictors Δ k i).integrable_mul
      (memLp_two_centeredSamplePredictors Δ k j)

/-- Expected centered sample Gram matrix
$\mathbb{E}[\tilde{\mathbf{X}}^{\mathsf{T}} \tilde{\mathbf{X}}] \in \mathbb{R}^{\kappa \times
  \kappa}$ with entries
$\int_\Omega (\tilde{\mathbf{X}}(\omega)^{\mathsf{T}} \tilde{\mathbf{X}}(\omega))_{ij}\,d\mu$. -/
noncomputable def expectedCenteredGram {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (μ : Measure Ω) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ∫ ω, gramMatrix (centeredSamplePredictors Z Δ ω) i j ∂μ

lemma expectedCenteredGram_def {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (μ : Measure Ω) :
    expectedCenteredGram Z Δ μ =
      Matrix.of fun i j ↦ ∫ ω, gramMatrix (centeredSamplePredictors Z Δ ω) i j ∂μ := rfl

@[simp, grind =]
lemma expectedCenteredGram_apply {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (μ : Measure Ω) (i j : κ) :
    expectedCenteredGram Z Δ μ i j =
      ∫ ω, gramMatrix (centeredSamplePredictors Z Δ ω) i j ∂μ := rfl

@[simp, grind =]
lemma expectedCenteredGram_transpose {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    [DecidableEq κ] {n : ℕ} (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (μ : Measure Ω) :
    (expectedCenteredGram Z Δ μ)ᵀ = expectedCenteredGram Z Δ μ := by
  ext i j
  rw [Matrix.transpose_apply, expectedCenteredGram_apply, expectedCenteredGram_apply]
  simp_rw [gramMatrix_apply]
  congr 1 with ω
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Symmetry of `expectedCenteredGram Z Δ μ`. -/
lemma expectedCenteredGram_isSymm {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (μ : Measure Ω) :
    (expectedCenteredGram Z Δ μ).IsSymm :=
  expectedCenteredGram_transpose Z Δ μ

/-- First-principles expected centered Gram matrix identity: for $1 \le n$,
$\mathbb{E}[\tilde{\mathbf{X}}^{\mathsf{T}} \tilde{\mathbf{X}}] =
  (n - 1) \mathbf{A} \mathbf{A}^{\mathsf{T}}$. -/
theorem expectedCenteredGram_eq {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 ≤ n)
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] (Δ : ℝ) :
    expectedCenteredGram Z Δ μ =
      ((n : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) := by
  ext i j
  rw [expectedCenteredGram_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [gramMatrix_apply]
  rw [integral_finsetSum Finset.univ
    (f := fun k ω ↦ centeredSamplePredictors Z Δ ω k i * centeredSamplePredictors Z Δ ω k j)
    fun k _ ↦ (memLp_two_centeredSamplePredictors Δ k i).integrable_mul
      (memLp_two_centeredSamplePredictors Δ k j)]
  have hrow : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      (∫ ω, centeredSamplePredictors Z Δ ω k i * centeredSamplePredictors Z Δ ω k j ∂μ) =
        (1 - 1 / (n : ℝ)) * (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) i j :=
    fun k _ ↦ by
      have hcov := covariance_eq_sub (memLp_two_centeredSamplePredictors (Z := Z) (μ := μ) Δ k i)
        (memLp_two_centeredSamplePredictors (Z := Z) (μ := μ) Δ k j)
      change covariance (fun ω ↦ centeredSamplePredictors Z Δ ω k i)
          (fun ω ↦ centeredSamplePredictors Z Δ ω k j) μ =
        (∫ ω, centeredSamplePredictors Z Δ ω k i * centeredSamplePredictors Z Δ ω k j ∂μ) -
          (∫ ω, centeredSamplePredictors Z Δ ω k i ∂μ) *
            (∫ ω, centeredSamplePredictors Z Δ ω k j ∂μ) at hcov
      rw [integral_centeredSamplePredictors_eq_zero Δ k i,
        integral_centeredSamplePredictors_eq_zero Δ k j, mul_zero, sub_zero] at hcov
      rw [← hcov, covariance_centeredSamplePredictors_row Δ k i j]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Bessel's sample-covariance unbiasedness for `centeredSamplePredictors`: for $1 < n$,
$\frac{1}{n - 1} \mathbb{E}[\tilde{\mathbf{X}}^{\mathsf{T}} \tilde{\mathbf{X}}] =
  \mathbf{A} \mathbf{A}^{\mathsf{T}}$. -/
theorem unbiased_sampleCov_centeredSamplePredictors {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 < n)
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] (Δ : ℝ) :
    ((n : ℝ) - 1)⁻¹ • expectedCenteredGram Z Δ μ =
      collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ := by
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [expectedCenteredGram_eq hn.le Δ, smul_smul, inv_mul_cancel₀ hn1_ne, one_smul]

/-- Rank-one identity perturbation form of `expectedCenteredGram`: for $1 \le n$ and $\Delta \ne 1$,
$\mathbb{E}[\tilde{\mathbf{X}}^{\mathsf{T}} \tilde{\mathbf{X}}] =
  (n - 1)(1 - \Delta)^2 (\mathbf{I} + \alpha \mathbf{J})$ with
$\alpha = (2\Delta + (p - 2)\Delta^2) / (1 - \Delta)^2$. -/
theorem expectedCenteredGram_eq_smul_one_add_onesMatrix {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 ≤ n)
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {Δ : ℝ} (hΔ : Δ ≠ 1) :
    expectedCenteredGram Z Δ μ =
      (((n : ℝ) - 1) * (1 - Δ) ^ 2) •
        ((1 : Matrix κ κ ℝ) +
          ((2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) / (1 - Δ) ^ 2) • onesMatrix κ) := by
  have h1Δ2 : (1 - Δ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hΔ))
  rw [expectedCenteredGram_eq hn Δ, collinearityMatrix_mul_transpose Δ]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  field_simp [h1Δ2]; ring

/-- Strict positive definiteness of `expectedCenteredGram Z Δ μ` for $1 < n$ and
$\Delta \in [0, 1)$. -/
theorem posDef_expectedCenteredGram {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 < n)
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    (expectedCenteredGram Z Δ μ).PosDef := by
  rw [expectedCenteredGram_eq hn.le Δ]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  exact (posDef_collinearityMatrix_mul_transpose hΔ).smul hn1

/-- Closed-form diagonal entries of $(\mathbb{E}[\tilde{\mathbf{X}}^{\mathsf{T}}
\tilde{\mathbf{X}}])^{-1}$ for $1 < n$ and $\Delta \in [0, 1)$ without any deterministic Gram
matrix hypothesis. -/
theorem inv_expectedCenteredGram_diag {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 1 < n)
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (i : κ) :
    (expectedCenteredGram Z Δ μ)⁻¹ i i =
      ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) /
        (((n : ℝ) - 1) * (1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) := by
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have h1Δ : 1 - Δ ≠ 0 := (sub_pos.mpr hΔ.2).ne'
  have h1pΔ : 1 + ((Fintype.card κ : ℝ) - 1) * Δ ≠ 0 := by
    have : Nonempty κ := ⟨i⟩
    have hp1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (Fintype.card_pos (α := κ))
    exact (by nlinarith [hΔ.1] : 0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ).ne'
  have hU : IsUnit (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_collinearityMatrix_mul_transpose hΔ).isUnit
  let _ : Invertible ((n : ℝ) - 1) := invertibleOfNonzero hn1_ne
  have hsmul_inv :
      (((n : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))⁻¹ =
        ((n : ℝ) - 1)⁻¹ • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ)⁻¹ := by
    simpa [invOf_eq_inv] using
      Matrix.inv_smul (A := collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) ((n : ℝ) - 1) hU
  rw [expectedCenteredGram_eq hn.le Δ, hsmul_inv, Matrix.smul_apply, smul_eq_mul,
    inv_collinearityMatrix_mul_transpose_diag hΔ i]
  field_simp [hn1_ne, h1Δ, h1pΔ]

end ExpectedCenteredGram

/-! ### 2. Classical Regression $t$-Statistic and Plug-in Expected-Gram Closed Form -/

section RegressionTStatistic

/-- Classical OLS coordinate standard error
$\mathrm{SE}(\hat{\beta}_i) = \sqrt{\mathrm{Var}(\varepsilon) ((\mathbf{X}^{\mathsf{T}}
\mathbf{X})^{-1})_{ii}}$. -/
noncomputable def olsStandardError {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (varEps : ℝ) (i : κ) : ℝ :=
  √(varEps * (gramMatrix X)⁻¹ i i)

lemma olsStandardError_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (varEps : ℝ) (i : κ) :
    olsStandardError X varEps i = √(varEps * (gramMatrix X)⁻¹ i i) := rfl

@[simp, grind =]
lemma olsStandardError_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (varEps : ℝ) (i : κ) :
    olsStandardError X varEps i = √(varEps * (gramMatrix X)⁻¹ i i) := rfl

/-- Nonnegativity of `olsStandardError`. -/
lemma olsStandardError_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (varEps : ℝ) (i : κ) :
    0 ≤ olsStandardError X varEps i :=
  Real.sqrt_nonneg _

/-- Strict positivity of `olsStandardError` whenever
$\mathbf{X}^{\mathsf{T}} \mathbf{X} = (n - 1) \mathbf{A} \mathbf{A}^{\mathsf{T}}$ with $n > 1$,
$\Delta \in [0, 1)$, and $\mathrm{Var}(\varepsilon) > 0$. -/
theorem olsStandardError_pos_of_eq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {Δ varEps : ℝ} (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hvar : 0 < varEps)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (i : κ) :
    0 < olsStandardError X varEps i := by
  have : Nonempty κ := ⟨i⟩
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ.2
  have hp1_nonneg : (0 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    linarith
  have h1pΔ : 0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ := by nlinarith [hΔ.1]
  have hD_pos : 0 < (1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 +
      ((Fintype.card κ : ℝ) - 1) * Δ ^ 2 := by
    rw [← absorptionDenom_eq_add_sq]
    exact absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ
  rw [olsStandardError_def, inv_gramMatrix_diag_of_eq_smul hn hΔ hX i]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Regression $t$-statistic $t_i = \hat{\beta}_i / \mathrm{SE}(\hat{\beta}_i)$. -/
noncomputable def tStatistic {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βHat : κ → ℝ) (varEps : ℝ) (i : κ) : ℝ :=
  βHat i / olsStandardError X varEps i

lemma tStatistic_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ)
    (βHat : κ → ℝ) (varEps : ℝ) (i : κ) :
    tStatistic X βHat varEps i = βHat i / olsStandardError X varEps i := rfl

@[simp, grind =]
lemma tStatistic_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ)
    (βHat : κ → ℝ) (varEps : ℝ) (i : κ) :
    tStatistic X βHat varEps i = βHat i / olsStandardError X varEps i := rfl

/-- Sign antisymmetry of `tStatistic` under coefficient negation
$\hat{\beta} \mapsto -\hat{\beta}$. -/
lemma tStatistic_neg_beta {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βHat : κ → ℝ) (varEps : ℝ) (i : κ) :
    tStatistic X (-βHat) varEps i = -tStatistic X βHat varEps i := by
  rw [tStatistic_def, tStatistic_def, Pi.neg_apply, neg_div]

private lemma closedForm_div_sqrt_invDiag {κ : Type*} [Fintype κ] [Nonempty κ]
    {b m Δ varEps diagVal : ℝ} (hm : 0 < m) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hvar : 0 < varEps)
    (hdiag : diagVal =
      ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2) /
        (m * (1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2)) :
    b / √(varEps * diagVal) =
      b * (1 - Δ) *
        √((m * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) /
          (varEps *
            ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 +
              ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) := by
  have h1Δ : 0 < 1 - Δ := sub_pos.mpr hΔ.2
  have hp1_nonneg : (0 : ℝ) ≤ (Fintype.card κ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
    linarith
  have h1pΔ : 0 < 1 + ((Fintype.card κ : ℝ) - 1) * Δ := by nlinarith [hΔ.1]
  set D : ℝ := (1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2
  have hD_pos : 0 < D := by
    dsimp [D]; rw [← absorptionDenom_eq_add_sq]
    exact absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ
  set R : ℝ := (m * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) / (varEps * D)
  have hsqrtR_pos : 0 < √R := Real.sqrt_pos.mpr (by positivity)
  rw [hdiag]
  have hse_arg : varEps * (D / (m * (1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2)) =
      1 / ((1 - Δ) ^ 2 * R) := by
    dsimp [R]; field_simp [hm.ne', h1Δ.ne', h1pΔ.ne', hvar.ne', hD_pos.ne']
  rw [hse_arg, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (sq_nonneg (1 - Δ)),
    Real.sqrt_sq h1Δ.le]
  field_simp [h1Δ.ne', hsqrtR_pos.ne']

/-- Closed-form regression $t$-statistic as a function of $\Delta$, valid for all real slopes
$\beta_i \in \mathbb{R}$ whenever
$\mathbf{X}^{\mathsf{T}} \mathbf{X} = (n - 1) \mathbf{A} \mathbf{A}^{\mathsf{T}}$, $n > 1$,
$\Delta \in [0, 1)$, $\mathrm{Var}(\varepsilon) > 0$, and $\hat{\beta} = \beta$. -/
theorem tStatistic_eq_closedForm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {βHat β : κ → ℝ} {Δ varEps : ℝ} (hn : 1 < Fintype.card ι)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hvar : 0 < varEps)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (i : κ) :
    tStatistic X βHat varEps i =
      β i * (1 - Δ) *
        √((((Fintype.card ι : ℝ) - 1) * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) /
          (varEps *
            ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) := by
  subst hβ
  have : Nonempty κ := ⟨i⟩
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  rw [tStatistic_def, olsStandardError_def]
  exact closedForm_div_sqrt_invDiag hn1 hΔ hvar (inv_gramMatrix_diag_of_eq_smul hn hΔ hX i)

/-- Specialization of `tStatistic_eq_closedForm` to the explicit centered standardized design
matrix `helmertLatentMatrix n p * collinearityMatrix (Fin p) Δ` ($p + 1 \le n$, $1 < n$). -/
theorem tStatistic_helmert_collinearity {n p : ℕ} {βHat β : Fin p → ℝ} {Δ varEps : ℝ}
    (hnp : p + 1 ≤ n) (hn : 1 < n) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hvar : 0 < varEps)
    (hβ : βHat = β) (i : Fin p) :
    tStatistic (helmertLatentMatrix n p * collinearityMatrix (Fin p) Δ) βHat varEps i =
      β i * (1 - Δ) *
        √((((n : ℝ) - 1) * (1 + ((p : ℝ) - 1) * Δ) ^ 2) /
          (varEps * ((1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2))) := by
  have hn' : 1 < Fintype.card (Fin n) := by simpa using hn
  have hgram : gramMatrix (helmertLatentMatrix n p * collinearityMatrix (Fin p) Δ) =
      ((Fintype.card (Fin n) : ℝ) - 1) •
        (collinearityMatrix (Fin p) Δ * (collinearityMatrix (Fin p) Δ)ᵀ) := by
    simpa using gramMatrix_helmert_collinearity hnp Δ
  simpa using tStatistic_eq_closedForm hn' hΔ hvar hgram hβ i

/-- Plug-in expected-Gram regression $t$-statistic
$t_i^{\mathrm{plug\text{-}in}} =
  \hat{\beta}_i / \sqrt{\mathrm{Var}(\varepsilon)
    ((\mathbb{E}[\tilde{\mathbf{X}}^{\mathsf{T}} \tilde{\mathbf{X}}])^{-1})_{ii}}$
evaluated on the expected centered Gram matrix of `latentSamplePredictors Z Δ`. -/
noncomputable def plugInTStatistic {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (βHat : κ → ℝ) (varEps : ℝ) (μ : Measure Ω)
    (i : κ) : ℝ :=
  βHat i / √(varEps * (expectedCenteredGram Z Δ μ)⁻¹ i i)

lemma plugInTStatistic_def {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (βHat : κ → ℝ) (varEps : ℝ) (μ : Measure Ω) (i : κ) :
    plugInTStatistic Z Δ βHat varEps μ i =
      βHat i / √(varEps * (expectedCenteredGram Z Δ μ)⁻¹ i i) := rfl

@[simp, grind =]
lemma plugInTStatistic_apply {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Z : Ω → Matrix (Fin n) κ ℝ) (Δ : ℝ) (βHat : κ → ℝ) (varEps : ℝ) (μ : Measure Ω) (i : κ) :
    plugInTStatistic Z Δ βHat varEps μ i =
      βHat i / √(varEps * (expectedCenteredGram Z Δ μ)⁻¹ i i) := rfl

/-- Exact agreement between `tStatistic X` and `plugInTStatistic Z Δ` whenever `gramMatrix X`
coincides with `expectedCenteredGram Z Δ μ`. -/
theorem tStatistic_eq_plugInTStatistic {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {n : ℕ} {X : Matrix ι κ ℝ} {Z : Ω → Matrix (Fin n) κ ℝ}
    {Δ : ℝ} {μ : Measure Ω} (hgram : expectedCenteredGram Z Δ μ = gramMatrix X)
    (βHat : κ → ℝ) (varEps : ℝ) (i : κ) :
    tStatistic X βHat varEps i = plugInTStatistic Z Δ βHat varEps μ i := by
  rw [tStatistic_def, olsStandardError_def, plugInTStatistic_def, hgram]

/-- First-principles closed-form plug-in $t$-statistic as a function of $\Delta$ under
`IsStandardLatentSample Z μ` ($1 < n$, $\Delta \in [0, 1)$, $\mathrm{Var}(\varepsilon) > 0$,
$\hat{\beta} = \beta$), requiring no deterministic Gram matrix hypothesis. -/
theorem plugInTStatistic_eq_closedForm {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {βHat β : κ → ℝ}
    {Δ varEps : ℝ} (hn : 1 < n) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hvar : 0 < varEps)
    (hβ : βHat = β) (i : κ) :
    plugInTStatistic Z Δ βHat varEps μ i =
      β i * (1 - Δ) *
        √((((n : ℝ) - 1) * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) /
          (varEps *
            ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) := by
  subst hβ
  have : Nonempty κ := ⟨i⟩
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [plugInTStatistic_def]
  exact closedForm_div_sqrt_invDiag hn1 hΔ hvar (inv_expectedCenteredGram_diag hn hΔ i)

/-- Orthogonal-predictor specialization ($\Delta = 0$): when predictors are uncorrelated,
`plugInTStatistic Z 0 βHat varEps μ i = β i * √((n - 1) / varEps)`. -/
theorem plugInTStatistic_zero_collinearity {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {βHat β : κ → ℝ} {varEps : ℝ}
    (hn : 1 < n) (hvar : 0 < varEps) (hβ : βHat = β) (i : κ) :
    plugInTStatistic Z 0 βHat varEps μ i = β i * √(((n : ℝ) - 1) / varEps) := by
  rw [plugInTStatistic_eq_closedForm hn ⟨le_rfl, zero_lt_one⟩ hvar hβ i]; simp

/-- Collinearity power collapse as $\Delta \to 1^-$: for $2 \le |\kappa|$, $1 < n$, and
$\mathrm{Var}(\varepsilon) > 0$, `plugInTStatistic Z Δ β varEps μ i` converges to $0$ as
$\Delta$ approaches $1$ from below. -/
theorem tendsto_plugInTStatistic_nhdsWithin_one {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] (β : κ → ℝ) {varEps : ℝ}
    (hp : 2 ≤ Fintype.card κ) (hn : 1 < n) (hvar : 0 < varEps) (i : κ) :
    Tendsto (fun Δ : ℝ ↦ plugInTStatistic Z Δ β varEps μ i) (𝓝[<] 1) (𝓝 0) := by
  set p : ℕ := Fintype.card κ
  let g : ℝ → ℝ := fun Δ ↦
    β i * (1 - Δ) *
      √((((n : ℝ) - 1) * (1 + ((p : ℝ) - 1) * Δ) ^ 2) /
        (varEps * ((1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2)))
  have hev : (fun Δ : ℝ ↦ plugInTStatistic Z Δ β varEps μ i) =ᶠ[𝓝[<] 1] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with Δ hΔ0 hΔ1
    exact plugInTStatistic_eq_closedForm hn ⟨le_of_lt hΔ0, hΔ1⟩ hvar rfl i
  have hden_ne : varEps * ((1 + ((p : ℝ) - 2) * 1) ^ 2 + ((p : ℝ) - 1) * 1 ^ 2) ≠ 0 := by
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have hsum_pos : 0 < (1 + ((p : ℝ) - 2) * 1) ^ 2 + ((p : ℝ) - 1) * 1 ^ 2 := by nlinarith
    exact mul_ne_zero hvar.ne' hsum_pos.ne'
  have hcont : ContinuousAt g 1 := by
    have hnum : Continuous fun Δ : ℝ ↦ ((n : ℝ) - 1) * (1 + ((p : ℝ) - 1) * Δ) ^ 2 := by
      fun_prop
    have hden : Continuous fun Δ : ℝ ↦
        varEps * ((1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2) := by
      fun_prop
    have hrad : ContinuousAt (fun Δ : ℝ ↦
        (((n : ℝ) - 1) * (1 + ((p : ℝ) - 1) * Δ) ^ 2) /
          (varEps * ((1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2))) 1 :=
      hnum.continuousAt.div hden.continuousAt hden_ne
    have hlin : ContinuousAt (fun Δ : ℝ ↦ β i * (1 - Δ)) 1 :=
      (by fun_prop : Continuous fun Δ : ℝ ↦ β i * (1 - Δ)).continuousAt
    exact hlin.mul (Real.continuous_sqrt.continuousAt.comp hrad)
  have hg1 : g 1 = 0 := by simp [g]
  have htend : Tendsto g (𝓝[<] 1) (𝓝 0) := hg1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' hev.symm

end RegressionTStatistic

/-! ### 3. Exact LOCO--$t$-Statistic Scaling and First-Principles OLS Retrained Identities -/

section LocoTStatisticEquivalence

private lemma abs_closedForm_factor {κ : Type*} [Fintype κ] [Nonempty κ]
    {b m Δ v : ℝ} (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hv : 0 < v) :
    |b * (1 - Δ) *
        √((m * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) /
          (v * ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)))| =
      (|b| * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) *
        √(m / v) := by
  have h1Δ : 0 ≤ 1 - Δ := (sub_pos.mpr hΔ.2).le
  set D : ℝ := (1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2
  have hD_pos : 0 < D := by
    dsimp [D]; rw [← absorptionDenom_eq_add_sq]
    exact absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ
  have hsplit : (m * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) / (v * D) =
      ((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 / D) * (m / v) := by
    field_simp [hv.ne', hD_pos.ne']
  change |b * (1 - Δ) * √((m * (1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2) / (v * D))| =
    |b| * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 / D) * √(m / v)
  rw [hsplit, abs_mul, abs_mul, abs_of_nonneg h1Δ, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul (div_nonneg (sq_nonneg _) hD_pos.le)]
  ring

private lemma abs_tStatistic_factor {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {βHat β : κ → ℝ} {Δ v : ℝ} (hn : 1 < Fintype.card ι)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hv : 0 < v)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (i : κ) :
    |tStatistic X βHat v i| =
      (|β i| * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) *
        √(((Fintype.card ι : ℝ) - 1) / v) := by
  have : Nonempty κ := ⟨i⟩
  rw [tStatistic_eq_closedForm hn hΔ hv hX hβ i]
  exact abs_closedForm_factor hΔ hv

private lemma abs_plugInTStatistic_factor {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {βHat β : κ → ℝ} {Δ v : ℝ}
    (hn : 1 < n) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hv : 0 < v) (hβ : βHat = β) (i : κ) :
    |plugInTStatistic Z Δ βHat v μ i| =
      (|β i| * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2))) *
        √(((n : ℝ) - 1) / v) := by
  have : Nonempty κ := ⟨i⟩
  rw [plugInTStatistic_eq_closedForm hn hΔ hv hβ i]
  exact abs_closedForm_factor hΔ hv

/-- Exact magnitude relation $|t_i| = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$
between the regression $t$-statistic and population LOCO importance, valid for all
$\beta_i \in \mathbb{R}$. -/
theorem abs_tStatistic_eq_popLocoImportance_mul_sqrt {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] {X : Matrix ι κ ℝ} {βHat β : κ → ℝ}
    {ε : Ω → ℝ} {Δ c : ℝ} (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) (i : κ) :
    |tStatistic X βHat (variance ε μ) i| =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((Fintype.card ι : ℝ) - 1) / variance ε μ) := by
  rw [abs_tStatistic_factor hn hΔ hεVarPos hX hβ i,
    popLocoImportance_eq_simplified_ratio i hΔ hc hβ hεL2 hεMean hIndep]

/-- Nonnegative-slope form ($0 \le \beta_i$) of the exact $t$-statistic--LOCO identity:
$t_i = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$. -/
theorem tStatistic_eq_popLocoImportance_mul_sqrt_of_nonneg {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] {X : Matrix ι κ ℝ} {βHat β : κ → ℝ}
    {ε : Ω → ℝ} {Δ c : ℝ} (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (i : κ) (hβi : 0 ≤ β i) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) :
    tStatistic X βHat (variance ε μ) i =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((Fintype.card ι : ℝ) - 1) / variance ε μ) := by
  have ht_nonneg : 0 ≤ tStatistic X βHat (variance ε μ) i := by
    rw [tStatistic_eq_closedForm hn hΔ hεVarPos hX hβ i]
    exact mul_nonneg (mul_nonneg hβi (sub_pos.mpr hΔ.2).le) (Real.sqrt_nonneg _)
  rw [← abs_of_nonneg ht_nonneg,
    abs_tStatistic_eq_popLocoImportance_mul_sqrt hn hΔ hc hX hβ hεL2 hεMean hεVarPos hIndep i]

/-- Exact magnitude relation between the regression $t$-statistic and sample-matrix LOCO importance
valid for all $\beta_i \in \mathbb{R}$. -/
theorem abs_tStatistic_eq_sampleLocoImportance_mul_sqrt {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {nVal : ℕ} (hnVal : 0 < nVal) {Z : Ω → Matrix (Fin nVal) κ ℝ} [IsStandardLatentSample Z μ]
    {X : Matrix ι κ ℝ} {βHat β : κ → ℝ} {ε : Ω → (Fin nVal → ℝ)} {v Δ c : ℝ}
    (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (hv : 0 < v) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin nVal, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin nVal, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin nVal, variance (fun ω ↦ ε ω k) μ = v) (i : κ) :
    |tStatistic X βHat v i| =
      sampleLocoImportance (fun M : Matrix (Fin nVal) κ ℝ ↦ M *ᵥ βHat)
          (fun M : Matrix (Fin nVal) κ ℝ ↦ M *ᵥ retrainedCoeffs βHat i c)
          (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ *
        √(((Fintype.card ι : ℝ) - 1) / v) := by
  rw [abs_tStatistic_factor hn hΔ hv hX hβ i,
    sampleLocoImportance_eq_simplified_ratio hnVal i hΔ hc hβ hIndep hεL2 hεMean hεVar]

/-- Nonnegative-slope form ($0 \le \beta_i$) of the exact $t$-statistic--sample-LOCO identity. -/
theorem tStatistic_eq_sampleLocoImportance_mul_sqrt_of_nonneg {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {nVal : ℕ} (hnVal : 0 < nVal) {Z : Ω → Matrix (Fin nVal) κ ℝ} [IsStandardLatentSample Z μ]
    {X : Matrix ι κ ℝ} {βHat β : κ → ℝ} {ε : Ω → (Fin nVal → ℝ)} {v Δ c : ℝ}
    (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (i : κ) (hβi : 0 ≤ β i) (hv : 0 < v) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin nVal, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin nVal, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin nVal, variance (fun ω ↦ ε ω k) μ = v) :
    tStatistic X βHat v i =
      sampleLocoImportance (fun M : Matrix (Fin nVal) κ ℝ ↦ M *ᵥ βHat)
          (fun M : Matrix (Fin nVal) κ ℝ ↦ M *ᵥ retrainedCoeffs βHat i c)
          (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ *
        √(((Fintype.card ι : ℝ) - 1) / v) := by
  have ht_nonneg : 0 ≤ tStatistic X βHat v i := by
    rw [tStatistic_eq_closedForm hn hΔ hv hX hβ i]
    exact mul_nonneg (mul_nonneg hβi (sub_pos.mpr hΔ.2).le) (Real.sqrt_nonneg _)
  rw [← abs_of_nonneg ht_nonneg,
    abs_tStatistic_eq_sampleLocoImportance_mul_sqrt hnVal hn hΔ hc hX hβ hv hIndep hεL2 hεMean
      hεVar i]

/-- Plug-in expected-Gram magnitude relation
$|t_i^{\mathrm{plug\text{-}in}}| = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$
requiring no deterministic Gram matrix hypothesis. -/
theorem abs_plugInTStatistic_eq_popLocoImportance_mul_sqrt {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ]
    {Z_mat : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z_mat μ]
    {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ} (hn : 1 < n) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hεVarPos : 0 < variance ε μ)
    (hIndep : Z ⟂ᵢ[μ] ε) (i : κ) :
    |plugInTStatistic Z_mat Δ βHat (variance ε μ) μ i| =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((n : ℝ) - 1) / variance ε μ) := by
  rw [abs_plugInTStatistic_factor hn hΔ hεVarPos hβ i,
    popLocoImportance_eq_simplified_ratio i hΔ hc hβ hεL2 hεMean hIndep]

/-- Plug-in expected-Gram magnitude relation against `sampleLocoImportance` on an
$n \times |\kappa|$ latent sample matrix `Z` ($1 < n$). -/
theorem abs_plugInTStatistic_eq_sampleLocoImportance_mul_sqrt {Ω κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ]
    {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v Δ c : ℝ} (hn : 1 < n)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hβ : βHat = β) (hv : 0 < v) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) (i : κ) :
    |plugInTStatistic Z Δ βHat v μ i| =
      sampleLocoImportance (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ βHat)
          (fun M : Matrix (Fin n) κ ℝ ↦ M *ᵥ retrainedCoeffs βHat i c)
          (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ *
        √(((n : ℝ) - 1) / v) := by
  rw [abs_plugInTStatistic_factor hn hΔ hv hβ i,
    sampleLocoImportance_eq_simplified_ratio (zero_lt_one.trans hn) i hΔ hc hβ hIndep hεL2 hεMean
      hεVar]

/-- End-to-end population-OLS $t$-statistic--LOCO identity under feature removal: if
$\hat{\gamma} \in \mathbb{R}^\kappa$ with $\hat{\gamma}_i = 0$ minimizes population MSE on
`{γ' | γ' i = 0}` (without assuming uniform absorption or postulating $c$), then
$|t_i| = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$. -/
theorem abs_tStatistic_eq_popLocoImportance_of_isMinOn_dropFeature {Ω ι κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] {X : Matrix ι κ ℝ}
    {βHat β γHat : κ → ℝ} {ε : Ω → ℝ} {Δ : ℝ} (hn : 1 < Fintype.card ι)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) (i : κ) (hγ0 : γHat i = 0)
    (hMin : IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ') (latentPredictors Z Δ)
          (latentResponse Z Δ β ε) μ) {γ' : κ → ℝ | γ' i = 0} γHat) :
    |tStatistic X βHat (variance ε μ) i| =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ γHat)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((Fintype.card ι : ℝ) - 1) / variance ε μ) := by
  have hγ : γHat = retrainedCoeffs βHat i (absorptionCoeff (Fintype.card κ) Δ) := by
    rw [hβ]
    exact (isMinOn_popMseLoss_dropFeature_iff hΔ hεL2 hεMean hIndep β i γHat).mp ⟨hγ0, hMin⟩
  rw [hγ]
  exact abs_tStatistic_eq_popLocoImportance_mul_sqrt hn hΔ rfl hX hβ hεL2 hεMean hεVarPos hIndep i

/-- End-to-end population-OLS $t$-statistic--LOCO identity under training-feature permutation: if
$\hat{\gamma} \in \mathbb{R}^\kappa$ is an unconstrained minimizer on `Set.univ` of population MSE
when feature $i$ is replaced by an independent zero-mean `L²` variable $\tilde{X}_i$ with
$\mathrm{Var}(\tilde{X}_i) > 0$ (without assuming uniform absorption or postulating $c$), then
$|t_i| = \mathrm{LOCO}_i \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$. -/
theorem abs_tStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature {Ω ι κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] {X : Matrix ι κ ℝ}
    {βHat β γHat : κ → ℝ} {ε xTilde : Ω → ℝ} {Δ : ℝ} (hn : 1 < Fintype.card ι)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) (hxL2 : MemLp xTilde 2 μ)
    (hxMean : ∫ ω, xTilde ω ∂μ = 0) (hxVar : 0 < variance xTilde μ)
    (hxIndep : (fun ω ↦ (Z ω, ε ω)) ⟂ᵢ[μ] xTilde) (i : κ)
    (hMin : IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (latentPredictors Z Δ ω) i (xTilde ω))
          (latentResponse Z Δ β ε) μ) Set.univ γHat) :
    |tStatistic X βHat (variance ε μ) i| =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ γHat)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((Fintype.card ι : ℝ) - 1) / variance ε μ) := by
  have hγ : γHat = retrainedCoeffs βHat i (absorptionCoeff (Fintype.card κ) Δ) := by
    rw [hβ]
    exact (isMinOn_popMseLoss_permutedFeature_iff hΔ hεL2 hεMean hIndep hxL2 hxMean hxVar hxIndep
      β i γHat).mp hMin
  rw [hγ]
  exact abs_tStatistic_eq_popLocoImportance_mul_sqrt hn hΔ rfl hX hβ hεL2 hεMean hεVarPos hIndep i

/-- Fully assumption-free plug-in expected-Gram $t$-statistic--LOCO identity under feature removal:
requires neither a deterministic Gram matrix identity nor any uniform-absorption postulate on
$\hat{\gamma}$. -/
theorem abs_plugInTStatistic_eq_popLocoImportance_of_isMinOn_dropFeature {Ω κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {n : ℕ} {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ]
    {Z_mat : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z_mat μ]
    {βHat β γHat : κ → ℝ} {ε : Ω → ℝ} {Δ : ℝ} (hn : 1 < n) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) (i : κ) (hγ0 : γHat i = 0)
    (hMin : IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ') (latentPredictors Z Δ)
          (latentResponse Z Δ β ε) μ) {γ' : κ → ℝ | γ' i = 0} γHat) :
    |plugInTStatistic Z_mat Δ βHat (variance ε μ) μ i| =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ γHat)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((n : ℝ) - 1) / variance ε μ) := by
  have hγ : γHat = retrainedCoeffs βHat i (absorptionCoeff (Fintype.card κ) Δ) := by
    rw [hβ]
    exact (isMinOn_popMseLoss_dropFeature_iff hΔ hεL2 hεMean hIndep β i γHat).mp ⟨hγ0, hMin⟩
  rw [hγ]
  exact abs_plugInTStatistic_eq_popLocoImportance_mul_sqrt hn hΔ rfl hβ hεL2 hεMean hεVarPos
    hIndep i

/-- Fully assumption-free plug-in expected-Gram $t$-statistic--LOCO identity under training-feature
permutation: connects `|plugInTStatistic Z_mat Δ βHat (variance ε μ) μ i|` directly to
`popLocoImportance (fun x ↦ x ⬝ᵥ βHat) (fun x ↦ x ⬝ᵥ γHat) ... * √((n - 1) / variance ε μ)` with
neither a deterministic Gram hypothesis nor any uniform-absorption or $c$-value postulate. -/
theorem abs_plugInTStatistic_eq_popLocoImportance_of_isMinOn_permutedFeature {Ω κ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ]
    {n : ℕ} {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ]
    {Z_mat : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z_mat μ]
    {βHat β γHat : κ → ℝ} {ε xTilde : Ω → ℝ} {Δ : ℝ} (hn : 1 < n) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) (hxL2 : MemLp xTilde 2 μ)
    (hxMean : ∫ ω, xTilde ω ∂μ = 0) (hxVar : 0 < variance xTilde μ)
    (hxIndep : (fun ω ↦ (Z ω, ε ω)) ⟂ᵢ[μ] xTilde) (i : κ)
    (hMin : IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (latentPredictors Z Δ ω) i (xTilde ω))
          (latentResponse Z Δ β ε) μ) Set.univ γHat) :
    |plugInTStatistic Z_mat Δ βHat (variance ε μ) μ i| =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ γHat)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ *
        √(((n : ℝ) - 1) / variance ε μ) := by
  have hγ : γHat = retrainedCoeffs βHat i (absorptionCoeff (Fintype.card κ) Δ) := by
    rw [hβ]
    exact (isMinOn_popMseLoss_permutedFeature_iff hΔ hεL2 hεMean hIndep hxL2 hxMean hxVar hxIndep
      β i γHat).mp hMin
  rw [hγ]
  exact abs_plugInTStatistic_eq_popLocoImportance_mul_sqrt hn hΔ rfl hβ hεL2 hεMean hεVarPos
    hIndep i

/-- Unit-slope parity rescaling identity: multiplying $|t_i|$ by
$\sqrt{\mathrm{Var}(\varepsilon) / (n - 1)}$ recovers `popLocoImportance` identically. -/
theorem abs_tStatistic_mul_sqrt_inv_eq_popLocoImportance {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ] {X : Matrix ι κ ℝ} {βHat β : κ → ℝ}
    {ε : Ω → ℝ} {Δ c : ℝ} (hn : 1 < Fintype.card ι) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hεVarPos : 0 < variance ε μ) (hIndep : Z ⟂ᵢ[μ] ε) (i : κ) :
    |tStatistic X βHat (variance ε μ) i| * √(variance ε μ / ((Fintype.card ι : ℝ) - 1)) =
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ := by
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  rw [abs_tStatistic_eq_popLocoImportance_mul_sqrt hn hΔ hc hX hβ hεL2 hεMean hεVarPos hIndep i,
    mul_assoc, ← Real.sqrt_mul (div_nonneg hn1.le hεVarPos.le),
    div_mul_div_cancel₀ hεVarPos.ne', div_self hn1.ne', Real.sqrt_one, mul_one]

end LocoTStatisticEquivalence

/-! ### 4. Concrete Gaussian Counterexamples and Master Simulation Witness -/

section GaussianCounterexamplesAndWitnesses

private noncomputable def benchmarkPopMeasure : Measure ((Fin 3 → ℝ) × ℝ) :=
  (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).prod (gaussianReal 0 (1 / 10 : ℝ≥0))

private instance : IsProbabilityMeasure benchmarkPopMeasure := by
  dsimp [benchmarkPopMeasure]; infer_instance

private lemma benchmarkPop_isStandardLatent :
    IsStandardLatentVector (Prod.fst : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ)) benchmarkPopMeasure :=
  IsStandardLatentVector.of_hasLaw_gaussianPi
    (by dsimp [benchmarkPopMeasure]; exact measurePreserving_fst.hasLaw)

private lemma benchmarkPop_noise_hasLaw :
    HasLaw (Prod.snd : (Fin 3 → ℝ) × ℝ → ℝ) (gaussianReal 0 (1 / 10 : ℝ≥0))
      benchmarkPopMeasure := by
  dsimp [benchmarkPopMeasure]; exact measurePreserving_snd.hasLaw

private lemma benchmarkPop_noise_memLp :
    MemLp (Prod.snd : (Fin 3 → ℝ) × ℝ → ℝ) 2 benchmarkPopMeasure :=
  benchmarkPop_noise_hasLaw.memLp (memLp_id_gaussianReal 2)

private lemma benchmarkPop_noise_mean : (∫ ω, ω.2 ∂benchmarkPopMeasure) = 0 := by
  rw [benchmarkPop_noise_hasLaw.integral_eq, integral_id_gaussianReal]

private lemma benchmarkPop_noise_variance :
    variance (Prod.snd : (Fin 3 → ℝ) × ℝ → ℝ) benchmarkPopMeasure = 1 / 10 := by
  rw [benchmarkPop_noise_hasLaw.variance_eq, variance_id_gaussianReal]; norm_num

private lemma benchmarkPop_indep :
    (Prod.fst : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ)) ⟂ᵢ[benchmarkPopMeasure]
      (Prod.snd : (Fin 3 → ℝ) × ℝ → ℝ) := by
  dsimp [benchmarkPopMeasure]; exact indepFun_prod measurable_id measurable_id

private lemma half_mem_Ico : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num

private lemma absorptionCoeff_three_half : absorptionCoeff 3 (1 / 2) = 5 / 11 := by
  rw [absorptionCoeff_def, absorptionDenom_def]; norm_num

/-- Explicit Gaussian counterexample ($p = 3$, $\Delta = 1 / 2 \in [0, 1)$,
$\mathrm{Var}(\varepsilon) = 1 / 10$, $\beta = (-1, -1, -1)$) showing that the un-absoluted signed
formula for exact LOCO importance is strictly negative while true `popLocoImportance` is strictly
positive (and equals the repaired $|\beta_0|$ formula). -/
theorem negSlope_loco_exact_signed_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → (Fin 3 → ℝ)) (_ : IsStandardLatentVector Z μ) (ε : Ω → ℝ) (β : Fin 3 → ℝ),
      let Δ : ℝ := 1 / 2
      let c : ℝ := absorptionCoeff 3 Δ
      let loco := popLocoImportance (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ β)
        (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ retrainedCoeffs β 0 c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ
      let rad := (1 - Δ) ^ 2 * (1 + ((Fintype.card (Fin 3) : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card (Fin 3) : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card (Fin 3) : ℝ) - 1) * c - 1) ^ 2
      Δ ∈ Set.Ico (0 : ℝ) 1 ∧ MemLp ε 2 μ ∧ (∫ ω, ε ω ∂μ = 0) ∧
        variance ε μ = 1 / 10 ∧ (Z ⟂ᵢ[μ] ε) ∧
        0 < loco ∧ β 0 * √rad < 0 ∧ loco ≠ β 0 * √rad ∧ loco = |β 0| * √rad := by
  let _ := benchmarkPop_isStandardLatent
  refine ⟨(Fin 3 → ℝ) × ℝ, inferInstance, benchmarkPopMeasure, inferInstance, Prod.fst,
    inferInstance, Prod.snd, fun _ ↦ -1, ?_⟩
  dsimp only
  have hrad_val : (1 - (1 / 2 : ℝ)) ^ 2 *
        (1 + ((Fintype.card (Fin 3) : ℝ) - 1) * absorptionCoeff 3 (1 / 2) ^ 2) +
      (2 * (1 / 2 : ℝ) + ((Fintype.card (Fin 3) : ℝ) - 2) * (1 / 2 : ℝ) ^ 2) *
        (((Fintype.card (Fin 3) : ℝ) - 1) * absorptionCoeff 3 (1 / 2) - 1) ^ 2 = 4 / 11 := by
    rw [absorptionCoeff_three_half, Fintype.card_fin]; norm_num
  have hloco_eq := popLocoImportance_eq_exact (Z := Prod.fst) (μ := benchmarkPopMeasure)
    (βHat := fun _ : Fin 3 ↦ -1) (β := fun _ : Fin 3 ↦ -1) (ε := Prod.snd)
    (1 / 2) (absorptionCoeff 3 (1 / 2)) 0 rfl benchmarkPop_noise_memLp benchmarkPop_noise_mean
    benchmarkPop_indep
  have hsqrt_pos : 0 < √(4 / 11 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨half_mem_Ico, benchmarkPop_noise_memLp, benchmarkPop_noise_mean,
    benchmarkPop_noise_variance, benchmarkPop_indep, ?_, ?_, ?_, hloco_eq⟩
  · rw [hloco_eq, hrad_val, abs_neg, abs_one, one_mul]; exact hsqrt_pos
  · rw [hrad_val]; linarith
  · rw [hloco_eq, hrad_val, abs_neg, abs_one, one_mul]; linarith

/-- Explicit Gaussian counterexample ($p = 3$, $\Delta = 1 / 2 \in [0, 1)$,
$\mathrm{Var}(\varepsilon) = 1 / 10$, $\beta = (-1, -1, -1)$) showing that the un-absoluted signed
formula for simplified LOCO importance is strictly negative while true `popLocoImportance` is
strictly positive (and equals `|β 0| * (1 - Δ) * √(1 + c)`). -/
theorem negSlope_loco_simplified_signed_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → (Fin 3 → ℝ)) (_ : IsStandardLatentVector Z μ) (ε : Ω → ℝ) (β : Fin 3 → ℝ),
      let Δ : ℝ := 1 / 2
      let c : ℝ := absorptionCoeff 3 Δ
      let loco := popLocoImportance (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ β)
        (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ retrainedCoeffs β 0 c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ
      Δ ∈ Set.Ico (0 : ℝ) 1 ∧ c = absorptionCoeff (Fintype.card (Fin 3)) Δ ∧
        MemLp ε 2 μ ∧ (∫ ω, ε ω ∂μ = 0) ∧ variance ε μ = 1 / 10 ∧ (Z ⟂ᵢ[μ] ε) ∧
        0 < loco ∧ β 0 * (1 - Δ) * √(1 + c) < 0 ∧
        loco ≠ β 0 * (1 - Δ) * √(1 + c) ∧ loco = |β 0| * (1 - Δ) * √(1 + c) := by
  let _ := benchmarkPop_isStandardLatent
  refine ⟨(Fin 3 → ℝ) × ℝ, inferInstance, benchmarkPopMeasure, inferInstance, Prod.fst,
    inferInstance, Prod.snd, fun _ ↦ -1, ?_⟩
  dsimp only
  have hc : absorptionCoeff 3 (1 / 2) = absorptionCoeff (Fintype.card (Fin 3)) (1 / 2) := by
    rw [Fintype.card_fin]
  have hloco_eq := popLocoImportance_eq_simplified_one_add (Z := Prod.fst)
    (μ := benchmarkPopMeasure) (βHat := fun _ : Fin 3 ↦ -1) (β := fun _ : Fin 3 ↦ -1)
    (ε := Prod.snd) 0 half_mem_Ico hc rfl benchmarkPop_noise_memLp benchmarkPop_noise_mean
    benchmarkPop_indep
  have hsqrt_pos : 0 < √(1 + (5 / 11 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
  have hpos_c : |(-1 : ℝ)| * (1 - 1 / 2) = 1 / 2 := by norm_num
  have hneg_c : (-1 : ℝ) * (1 - 1 / 2) = -(1 / 2) := by norm_num
  refine ⟨half_mem_Ico, hc, benchmarkPop_noise_memLp, benchmarkPop_noise_mean,
    benchmarkPop_noise_variance, benchmarkPop_indep, ?_, ?_, ?_, hloco_eq⟩
  · rw [hloco_eq, absorptionCoeff_three_half, hpos_c]; positivity
  · rw [absorptionCoeff_three_half, hneg_c]; linarith
  · rw [hloco_eq, absorptionCoeff_three_half, hpos_c, hneg_c]; linarith

/-- Explicit Gaussian & centered Helmert design counterexample ($n = 20$, $p = 3$,
$\Delta = 1 / 2 \in [0, 1)$, $\mathrm{Var}(\varepsilon) = 1 / 10$, $\beta = (-1, -1, -1)$) showing
that $t_0 < 0$ whereas $\mathrm{LOCO}_0 \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)} > 0$, so the
un-absoluted identity fails while
$|t_0| = \mathrm{LOCO}_0 \sqrt{(n - 1) / \mathrm{Var}(\varepsilon)}$ holds. -/
theorem negSlope_tStatistic_loco_signed_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → (Fin 3 → ℝ)) (_ : IsStandardLatentVector Z μ) (ε : Ω → ℝ)
      (X : Matrix (Fin 20) (Fin 3) ℝ) (β : Fin 3 → ℝ),
      let Δ : ℝ := 1 / 2
      let c : ℝ := absorptionCoeff 3 Δ
      let t0 := tStatistic X β (variance ε μ) 0
      let loco0 := popLocoImportance (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ β)
        (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ retrainedCoeffs β 0 c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ
      let scale := √(((Fintype.card (Fin 20) : ℝ) - 1) / variance ε μ)
      Δ ∈ Set.Ico (0 : ℝ) 1 ∧ c = absorptionCoeff (Fintype.card (Fin 3)) Δ ∧
        (∀ j : Fin 3, ∑ k : Fin 20, X k j = 0) ∧
        gramMatrix X = ((Fintype.card (Fin 20) : ℝ) - 1) •
          (collinearityMatrix (Fin 3) Δ * (collinearityMatrix (Fin 3) Δ)ᵀ) ∧
        MemLp ε 2 μ ∧ (∫ ω, ε ω ∂μ = 0) ∧ variance ε μ = 1 / 10 ∧ (Z ⟂ᵢ[μ] ε) ∧
        t0 < 0 ∧ 0 < loco0 * scale ∧ t0 ≠ loco0 * scale ∧ |t0| = loco0 * scale := by
  let _ := benchmarkPop_isStandardLatent
  let X₀ : Matrix (Fin 20) (Fin 3) ℝ :=
    helmertLatentMatrix 20 3 * collinearityMatrix (Fin 3) (1 / 2)
  refine ⟨(Fin 3 → ℝ) × ℝ, inferInstance, benchmarkPopMeasure, inferInstance, Prod.fst,
    inferInstance, Prod.snd, X₀, fun _ ↦ -1, ?_⟩
  dsimp only
  have hnp : 3 + 1 ≤ 20 := by omega
  have hn : 1 < Fintype.card (Fin 20) := by decide
  have hc : absorptionCoeff 3 (1 / 2) = absorptionCoeff (Fintype.card (Fin 3)) (1 / 2) := by
    rw [Fintype.card_fin]
  have hgram : gramMatrix X₀ = ((Fintype.card (Fin 20) : ℝ) - 1) •
      (collinearityMatrix (Fin 3) (1 / 2) * (collinearityMatrix (Fin 3) (1 / 2))ᵀ) := by
    simpa [X₀] using gramMatrix_helmert_collinearity hnp (1 / 2)
  have hvar_pos : 0 < variance (Prod.snd : (Fin 3 → ℝ) × ℝ → ℝ) benchmarkPopMeasure := by
    rw [benchmarkPop_noise_variance]; norm_num
  have habs := abs_tStatistic_eq_popLocoImportance_mul_sqrt (Z := Prod.fst)
    (μ := benchmarkPopMeasure) (X := X₀) (βHat := fun _ : Fin 3 ↦ -1) (β := fun _ : Fin 3 ↦ -1)
    (ε := Prod.snd) hn half_mem_Ico hc hgram rfl benchmarkPop_noise_memLp benchmarkPop_noise_mean
    hvar_pos benchmarkPop_indep 0
  have ht_eq := tStatistic_eq_closedForm (X := X₀) (βHat := fun _ : Fin 3 ↦ -1)
    (β := fun _ : Fin 3 ↦ -1) hn half_mem_Ico hvar_pos hgram rfl 0
  have ht_neg : tStatistic X₀ (fun _ ↦ -1) (variance Prod.snd benchmarkPopMeasure) 0 < 0 := by
    rw [ht_eq, benchmarkPop_noise_variance, Fintype.card_fin, Fintype.card_fin]
    have hsqrt_pos : 0 < √((((20 : ℝ) - 1) * (1 + ((3 : ℝ) - 1) * (1 / 2)) ^ 2) /
        (1 / 10 * ((1 + ((3 : ℝ) - 2) * (1 / 2)) ^ 2 + ((3 : ℝ) - 1) * (1 / 2) ^ 2))) :=
      Real.sqrt_pos.mpr (by norm_num)
    have hcoef : (-1 : ℝ) * (1 - 1 / 2) = -(1 / 2) := by norm_num
    rw [hcoef]; linarith
  have hrhs_pos : 0 <
      popLocoImportance (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ fun _ ↦ -1)
          (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ retrainedCoeffs (fun _ ↦ -1) 0 (absorptionCoeff 3 (1 / 2)))
          (latentPredictors Prod.fst (1 / 2))
          (latentResponse Prod.fst (1 / 2) (fun _ ↦ -1) Prod.snd) benchmarkPopMeasure *
        √(((Fintype.card (Fin 20) : ℝ) - 1) / variance Prod.snd benchmarkPopMeasure) := by
    rw [← habs, abs_pos]; exact ht_neg.ne
  exact ⟨half_mem_Ico, hc, helmert_collinearity_col_sum_eq_zero hnp (1 / 2), hgram,
    benchmarkPop_noise_memLp, benchmarkPop_noise_mean, benchmarkPop_noise_variance,
    benchmarkPop_indep, ht_neg, hrhs_pos, by linarith, habs⟩

private noncomputable def sampleBenchmarkLatentMeasure : Measure (Matrix (Fin 20) (Fin 3) ℝ) :=
  (Measure.pi fun _ : Fin 20 × Fin 3 ↦ gaussianReal 0 1).map
    (prodPiMeasurableEquivMatrix (Fin 20) (Fin 3))

private instance : IsProbabilityMeasure sampleBenchmarkLatentMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    (prodPiMeasurableEquivMatrix (Fin 20) (Fin 3)).measurable.aemeasurable).mpr inferInstance

private noncomputable def sampleBenchmarkNoiseMeasure : Measure (Fin 20 → ℝ) :=
  Measure.pi fun _ : Fin 20 ↦ gaussianReal 0 (1 / 10 : ℝ≥0)

private instance : IsProbabilityMeasure sampleBenchmarkNoiseMeasure := by
  dsimp [sampleBenchmarkNoiseMeasure]; infer_instance

private noncomputable def sampleBenchmarkMeasure :
    Measure (Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ)) :=
  sampleBenchmarkLatentMeasure.prod sampleBenchmarkNoiseMeasure

private instance : IsProbabilityMeasure sampleBenchmarkMeasure := by
  dsimp [sampleBenchmarkMeasure]; infer_instance

private lemma sampleBenchmark_isStandardLatent :
    IsStandardLatentSample
      (Prod.fst : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) → Matrix (Fin 20) (Fin 3) ℝ)
      sampleBenchmarkMeasure :=
  IsStandardLatentSample.of_hasLaw_gaussianMatrix
    (by dsimp [sampleBenchmarkMeasure, sampleBenchmarkLatentMeasure]
        exact measurePreserving_fst.hasLaw)

private lemma sampleBenchmark_noise_hasLaw (k : Fin 20) :
    HasLaw (fun ω : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) ↦ ω.2 k)
      (gaussianReal 0 (1 / 10 : ℝ≥0)) sampleBenchmarkMeasure := by
  dsimp [sampleBenchmarkMeasure, sampleBenchmarkNoiseMeasure]
  exact ((measurePreserving_eval
    (fun _ : Fin 20 ↦ gaussianReal 0 (1 / 10 : ℝ≥0)) k).hasLaw).fun_comp
    measurePreserving_snd.hasLaw

private lemma sampleBenchmark_noise_memLp (k : Fin 20) :
    MemLp (fun ω : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) ↦ ω.2 k) 2
      sampleBenchmarkMeasure :=
  (sampleBenchmark_noise_hasLaw k).memLp (memLp_id_gaussianReal 2)

private lemma sampleBenchmark_noise_mean (k : Fin 20) :
    (∫ ω : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ), ω.2 k ∂sampleBenchmarkMeasure) = 0 := by
  rw [(sampleBenchmark_noise_hasLaw k).integral_eq, integral_id_gaussianReal]

private lemma sampleBenchmark_noise_variance (k : Fin 20) :
    variance (fun ω : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) ↦ ω.2 k)
      sampleBenchmarkMeasure = 1 / 10 := by
  rw [(sampleBenchmark_noise_hasLaw k).variance_eq, variance_id_gaussianReal]; norm_num

private lemma sampleBenchmark_indep :
    (Prod.fst : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) → Matrix (Fin 20) (Fin 3) ℝ)
      ⟂ᵢ[sampleBenchmarkMeasure]
    (Prod.snd : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) → (Fin 20 → ℝ)) := by
  dsimp [sampleBenchmarkMeasure]; exact indepFun_prod measurable_id measurable_id

/-- Full $20 \times 3$ Gaussian Monte Carlo benchmark witness ($n = 20$, $p = 3$,
$\Delta = 1 / 2 \in [0, 1)$, $\mathrm{Var}(\varepsilon_k) = 1 / 10$, $\beta = (1, 1, 1)$)
instantiating all sample-matrix LOCO and $t$-statistic hypotheses jointly on genuine product
Gaussian measures. -/
theorem sample_simulation_benchmark_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → Matrix (Fin 20) (Fin 3) ℝ) (_ : IsStandardLatentSample Z μ)
      (ε : Ω → (Fin 20 → ℝ)) (X : Matrix (Fin 20) (Fin 3) ℝ),
      let Δ : ℝ := 1 / 2
      let c : ℝ := absorptionCoeff 3 Δ
      let β : Fin 3 → ℝ := fun _ ↦ 1
      (Z ⟂ᵢ[μ] ε) ∧ (∀ k : Fin 20, MemLp (fun ω ↦ ε ω k) 2 μ) ∧
        (∀ k : Fin 20, ∫ ω, ε ω k ∂μ = 0) ∧
        (∀ k : Fin 20, variance (fun ω ↦ ε ω k) μ = 1 / 10) ∧
        sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β)
            (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ retrainedCoeffs β 0 c)
            (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ = √(4 / 11 : ℝ) ∧
        tStatistic X β (1 / 10) 0 =
          sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β)
              (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ retrainedCoeffs β 0 c)
              (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ * √(190 : ℝ) := by
  let _ := sampleBenchmark_isStandardLatent
  let X₀ : Matrix (Fin 20) (Fin 3) ℝ :=
    helmertLatentMatrix 20 3 * collinearityMatrix (Fin 3) (1 / 2)
  refine ⟨Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ), inferInstance, sampleBenchmarkMeasure,
    inferInstance, Prod.fst, inferInstance, Prod.snd, X₀, ?_⟩
  dsimp only
  have hnVal : 0 < 20 := by omega
  have hn : 1 < Fintype.card (Fin 20) := by decide
  have hnp : 3 + 1 ≤ 20 := by omega
  have hc : absorptionCoeff 3 (1 / 2) = absorptionCoeff (Fintype.card (Fin 3)) (1 / 2) := by
    rw [Fintype.card_fin]
  have hgram : gramMatrix X₀ = ((Fintype.card (Fin 20) : ℝ) - 1) •
      (collinearityMatrix (Fin 3) (1 / 2) * (collinearityMatrix (Fin 3) (1 / 2))ᵀ) := by
    simpa [X₀] using gramMatrix_helmert_collinearity hnp (1 / 2)
  have hloco := sampleLocoImportance_eq_simplified_one_add_of_nonneg (Z := Prod.fst)
    (μ := sampleBenchmarkMeasure) (βHat := fun _ : Fin 3 ↦ 1) (β := fun _ : Fin 3 ↦ 1)
    (ε := Prod.snd) (v := 1 / 10) hnVal 0 half_mem_Ico hc rfl zero_le_one sampleBenchmark_indep
    sampleBenchmark_noise_memLp sampleBenchmark_noise_mean sampleBenchmark_noise_variance
  have hloco_val : sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ fun _ ↦ 1)
        (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦
          M *ᵥ retrainedCoeffs (fun _ ↦ 1) 0 (absorptionCoeff 3 (1 / 2)))
        (latentSamplePredictors Prod.fst (1 / 2))
        (latentSampleResponse Prod.fst (1 / 2) (fun _ ↦ 1) Prod.snd) sampleBenchmarkMeasure =
      √(4 / 11 : ℝ) := by
    rw [hloco, absorptionCoeff_three_half]
    have hhalf : (1 : ℝ) * (1 - 1 / 2) = √(1 / 4 : ℝ) := by
      have : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      linarith
    rw [hhalf, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  have ht_rel := tStatistic_eq_sampleLocoImportance_mul_sqrt_of_nonneg (Z := Prod.fst)
    (μ := sampleBenchmarkMeasure) (X := X₀) (βHat := fun _ : Fin 3 ↦ 1)
    (β := fun _ : Fin 3 ↦ 1) (ε := Prod.snd) (v := 1 / 10) hnVal hn half_mem_Ico hc hgram rfl 0
    zero_le_one (by norm_num) sampleBenchmark_indep sampleBenchmark_noise_memLp
    sampleBenchmark_noise_mean sampleBenchmark_noise_variance
  have hscale : ((Fintype.card (Fin 20) : ℝ) - 1) / (1 / 10 : ℝ) = 190 := by
    rw [Fintype.card_fin]; norm_num
  rw [hscale] at ht_rel
  exact ⟨sampleBenchmark_indep, sampleBenchmark_noise_memLp, sampleBenchmark_noise_mean,
    sampleBenchmark_noise_variance, hloco_val, ht_rel⟩

/-- Master $20 \times 3$ Gaussian simulation witness ($n = 20$, $p = 3$, $\Delta = 1 / 2 \in
[0, 1)$, $\mathrm{Var}(\varepsilon_k) = 1 / 10$, distinct positive slopes
$\beta_j = (j : \mathbb{R}) + 1$, derangement $\pi \in \mathrm{Perm}(\mathrm{Fin}\,20)$, and
centered Helmert design matrix $\mathbf{X}_0 = \mathbf{H}_{20, 3} \mathbf{A}$): jointly
establishes on a single product Gaussian probability space that
(1) `expectedCenteredGram Z Δ μ = gramMatrix X₀`,
(2) `samplePapImportance` equals $(j + 1)\sqrt{3}$ for every $j \in \mathrm{Fin}\,3$,
(3) `retrainedCoeffs β j (5 / 11)` is the unique constrained sample-OLS minimizer on `X₀` for
every $j \in \mathrm{Fin}\,3$,
(4) `sampleLocoImportance` equals $(j + 1)\sqrt{4 / 11}$ for every $j \in \mathrm{Fin}\,3$, and
(5) `tStatistic X₀ β (1 / 10) j = plugInTStatistic Z Δ β (1 / 10) μ j` and equals
`sampleLocoImportance ... * √190` for every $j \in \mathrm{Fin}\,3$. -/
theorem master_gaussian_simulation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → Matrix (Fin 20) (Fin 3) ℝ) (_ : IsStandardLatentSample Z μ)
      (ε : Ω → (Fin 20 → ℝ)) (π : Equiv.Perm (Fin 20)),
      let Δ : ℝ := 1 / 2
      let β : Fin 3 → ℝ := fun j ↦ (j : ℝ) + 1
      let X₀ : Matrix (Fin 20) (Fin 3) ℝ :=
        helmertLatentMatrix 20 3 * collinearityMatrix (Fin 3) (1 / 2)
      Δ ∈ Set.Ico (0 : ℝ) 1 ∧
        (Z ⟂ᵢ[μ] ε) ∧
        (∀ k : Fin 20, MemLp (fun ω ↦ ε ω k) 2 μ) ∧
        (∀ k : Fin 20, ∫ ω, ε ω k ∂μ = 0) ∧
        (∀ k : Fin 20, variance (fun ω ↦ ε ω k) μ = 1 / 10) ∧
        (∀ k : Fin 20, π k ≠ k) ∧
        (∀ j : Fin 3, ∑ k : Fin 20, X₀ k j = 0) ∧
        expectedCenteredGram Z Δ μ = gramMatrix X₀ ∧
        (∀ j : Fin 3,
          samplePapImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β)
              (latentSamplePredictors Z Δ) j π (latentSampleResponse Z Δ β ε) μ =
            ((j : ℝ) + 1) * √(3 : ℝ)) ∧
        (∀ (j : Fin 3) (γ : Fin 3 → ℝ),
          (γ j = 0 ∧ IsMinOn (olsObjective X₀ (X₀ *ᵥ β)) {γ' : Fin 3 → ℝ | γ' j = 0} γ) ↔
            γ = retrainedCoeffs β j (5 / 11)) ∧
        (∀ j : Fin 3,
          sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β)
              (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ retrainedCoeffs β j (5 / 11))
              (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
            ((j : ℝ) + 1) * √(4 / 11 : ℝ)) ∧
        (∀ j : Fin 3,
          tStatistic X₀ β (1 / 10) j = plugInTStatistic Z Δ β (1 / 10) μ j ∧
          tStatistic X₀ β (1 / 10) j =
            sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β)
                (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ retrainedCoeffs β j (5 / 11))
                (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ * √(190 : ℝ)) := by
  let _ := sampleBenchmark_isStandardLatent
  obtain ⟨π₀, hπ₀⟩ := exists_derangement_fin (by omega : 2 ≤ 20)
  refine ⟨Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ), inferInstance, sampleBenchmarkMeasure,
    inferInstance, Prod.fst, inferInstance, Prod.snd, π₀, ?_⟩
  dsimp only
  let β₀ : Fin 3 → ℝ := fun j ↦ (j : ℝ) + 1
  let X₀ : Matrix (Fin 20) (Fin 3) ℝ :=
    helmertLatentMatrix 20 3 * collinearityMatrix (Fin 3) (1 / 2)
  have hn0 : 0 < 20 := by omega
  have hn1_le : 1 ≤ 20 := by omega
  have hn_card : 1 < Fintype.card (Fin 20) := by decide
  have hnp : 3 + 1 ≤ 20 := by omega
  have hβ_nonneg : ∀ j : Fin 3, 0 ≤ β₀ j := fun j ↦ by dsimp [β₀]; positivity
  have hc511 : (5 / 11 : ℝ) = absorptionCoeff (Fintype.card (Fin 3)) (1 / 2) := by
    rw [Fintype.card_fin, absorptionCoeff_three_half]
  have hgram_X₀ : gramMatrix X₀ = ((Fintype.card (Fin 20) : ℝ) - 1) •
      (collinearityMatrix (Fin 3) (1 / 2) * (collinearityMatrix (Fin 3) (1 / 2))ᵀ) := by
    simpa [X₀] using gramMatrix_helmert_collinearity hnp (1 / 2)
  have hexp_gram :
      expectedCenteredGram
          (Prod.fst : Matrix (Fin 20) (Fin 3) ℝ × (Fin 20 → ℝ) → Matrix (Fin 20) (Fin 3) ℝ)
          (1 / 2) sampleBenchmarkMeasure = gramMatrix X₀ := by
    rw [expectedCenteredGram_eq hn1_le (1 / 2), hgram_X₀, Fintype.card_fin]
  have hpap : ∀ j : Fin 3,
      samplePapImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β₀)
          (latentSamplePredictors Prod.fst (1 / 2)) j π₀
          (latentSampleResponse Prod.fst (1 / 2) β₀ Prod.snd) sampleBenchmarkMeasure =
        ((j : ℝ) + 1) * √(3 : ℝ) := fun j ↦ by
    rw [samplePapImportance_of_derangement_of_nonneg hn0 Prod.fst (1 / 2) j hπ₀ rfl
        (hβ_nonneg j) sampleBenchmark_indep sampleBenchmark_noise_memLp
        sampleBenchmark_noise_mean sampleBenchmark_noise_variance,
      Fintype.card_fin]
    have hrad : (2 : ℝ) * (1 + (((3 : ℕ) : ℝ) - 1) * (1 / 2) ^ 2) = 3 := by norm_num
    rw [hrad]
  have hols : ∀ (j : Fin 3) (γ : Fin 3 → ℝ),
      (γ j = 0 ∧ IsMinOn (olsObjective X₀ (X₀ *ᵥ β₀)) {γ' : Fin 3 → ℝ | γ' j = 0} γ) ↔
        γ = retrainedCoeffs β₀ j (5 / 11) := fun j γ ↦ by
    rw [hc511]
    exact isMinOn_olsObjective_dropFeature_iff hn_card half_mem_Ico hgram_X₀ β₀ j γ
  have hloco : ∀ j : Fin 3,
      sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β₀)
          (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ retrainedCoeffs β₀ j (5 / 11))
          (latentSamplePredictors Prod.fst (1 / 2))
          (latentSampleResponse Prod.fst (1 / 2) β₀ Prod.snd) sampleBenchmarkMeasure =
        ((j : ℝ) + 1) * √(4 / 11 : ℝ) := fun j ↦ by
    rw [sampleLocoImportance_eq_simplified_one_add_of_nonneg hn0 j half_mem_Ico hc511 rfl
        (hβ_nonneg j) sampleBenchmark_indep sampleBenchmark_noise_memLp
        sampleBenchmark_noise_mean sampleBenchmark_noise_variance]
    have hhalf_sqrt : (1 - (1 / 2 : ℝ)) * √(1 + (5 / 11 : ℝ)) = √(4 / 11 : ℝ) := by
      have hhalf : (1 - (1 / 2 : ℝ)) = √(1 / 4 : ℝ) := by
        have : √(1 / 4 : ℝ) = 1 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
        linarith
      rw [hhalf, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
    dsimp [β₀]
    rw [mul_assoc, hhalf_sqrt]
  have ht_all : ∀ j : Fin 3,
      tStatistic X₀ β₀ (1 / 10) j =
          plugInTStatistic Prod.fst (1 / 2) β₀ (1 / 10) sampleBenchmarkMeasure j ∧
        tStatistic X₀ β₀ (1 / 10) j =
          sampleLocoImportance (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ β₀)
              (fun M : Matrix (Fin 20) (Fin 3) ℝ ↦ M *ᵥ retrainedCoeffs β₀ j (5 / 11))
              (latentSamplePredictors Prod.fst (1 / 2))
              (latentSampleResponse Prod.fst (1 / 2) β₀ Prod.snd) sampleBenchmarkMeasure *
            √(190 : ℝ) := fun j ↦ by
    refine ⟨tStatistic_eq_plugInTStatistic hexp_gram β₀ (1 / 10) j, ?_⟩
    have ht_rel := tStatistic_eq_sampleLocoImportance_mul_sqrt_of_nonneg (Z := Prod.fst)
      (μ := sampleBenchmarkMeasure) (X := X₀) (βHat := β₀) (β := β₀) (ε := Prod.snd)
      (v := 1 / 10) hn0 hn_card half_mem_Ico hc511 hgram_X₀ rfl j (hβ_nonneg j) (by norm_num)
      sampleBenchmark_indep sampleBenchmark_noise_memLp sampleBenchmark_noise_mean
      sampleBenchmark_noise_variance
    have hscale : ((Fintype.card (Fin 20) : ℝ) - 1) / (1 / 10 : ℝ) = 190 := by
      rw [Fintype.card_fin]; norm_num
    rwa [hscale] at ht_rel
  exact ⟨half_mem_Ico, sampleBenchmark_indep, sampleBenchmark_noise_memLp,
    sampleBenchmark_noise_mean, sampleBenchmark_noise_variance, hπ₀,
    helmert_collinearity_col_sum_eq_zero hnp (1 / 2), hexp_gram, hpap, hols, hloco, ht_all⟩

end GaussianCounterexamplesAndWitnesses

end Papers.arxiv_2510_00557
