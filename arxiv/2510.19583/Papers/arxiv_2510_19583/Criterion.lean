module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19583.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Model Selection Criteria, Cross-Validation, and Block Imputation for DICMR

This module formalizes the penalized rank criteria, singular-value thresholding, cross-validation
predictors, the $\alpha \to 0$ Gaussian density power divergence (DPD) limit, the conditional
BHHJ-C derivation of DICMR, Table 1 comparison criteria, and Moore–Penrose block-matrix completion
from Sections 2, 3, and 6 of Subhrajyoty Roy, Abhik Ghosh, and Ayanendranath Basu, *"Robust Rank
Estimation for Noisy Matrices"*, arXiv:2510.19583v1, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.19583».penalizedCriterion`, `Papers.«arxiv-2510.19583».thresholdCriterion`:
  penalized and singular-value thresholding rank selection criteria.
* `Papers.«arxiv-2510.19583».cvCriterion`, `Papers.«arxiv-2510.19583».gabrielGenInv`,
  `Papers.«arxiv-2510.19583».gabrielGenInvDisplay`, `Papers.«arxiv-2510.19583».gabrielPredictor`,
  `Papers.«arxiv-2510.19583».eastmentKrzanowskiPredictor`,
  `Papers.«arxiv-2510.19583».broScalingFactor`, `Papers.«arxiv-2510.19583».broRescaledPredictor`,
  `Papers.«arxiv-2510.19583».tendsto_broScalingFactor_one`: cross-validation predictors and scaling.
* `Papers.«arxiv-2510.19583».dpdObjective_self_eval`,
  `Papers.«arxiv-2510.19583».tendsto_gaussianPDFReal_rpow_diff_div_zero`,
  `Papers.«arxiv-2510.19583».tendsto_dpdObjective_sub_self_gaussianPDFReal_zero`,
  `Papers.«arxiv-2510.19583».not_tendsto_dpdObjective_gaussianPDFReal_zero`: $\alpha \to 0$
  limit of the baseline-centered Gaussian DPD objective and divergence of the uncentered objective.
* `Papers.«arxiv-2510.19583».bhhjCriterion`, `Papers.«arxiv-2510.19583».regressionJ`,
  `Papers.«arxiv-2510.19583».regressionK`, `Papers.«arxiv-2510.19583».dicmr_eq_avg_row_col_penalty`,
  and `dicCriterion` through `rccCriterion`: BHHJ-C derivation of DICMR and Table 1 criteria.
* `Papers.«arxiv-2510.19583».matrixMoorePenrose`,
  `Papers.«arxiv-2510.19583».gabrielGenInv_eq_matrixMoorePenrose`,
  `Papers.«arxiv-2510.19583».gabrielGenInvDisplay_ne_matrixMoorePenrose_two`,
  `Papers.«arxiv-2510.19583».imputedBlock22`, `Papers.«arxiv-2510.19583».columnNormalize`,
  `Papers.«arxiv-2510.19583».columnRescale`, `Papers.«arxiv-2510.19583».relativeRmse`: canonical
  Moore–Penrose pseudoinverse, Penrose equations, low-rank block recovery, and relative RMSE.

## Source correspondence

* Section 2.1 (`\label{sec:rank-penalized}`), Eq. (2) (`\label{eqn:rank-penalized-C-function}`) and
  line 96 $\leftrightarrow$ `penalizedCriterion`, `thresholdCriterion`, `thresholdCriterion_of_le`,
  `thresholdCriterion_of_lt`.
* Section 2.2 (`\label{sec:rank-cv}`), Eqs. (3)–(6) (`\label{eqn:rank-T-function}`,
  `\label{eqn:rank-cv-function}`, `\label{eqn:rank-cv-rowcol-1}`, `\label{eqn:rank-cv-rowcol-2}`)
  and line 147 $\leftrightarrow$ `cvCriterion`, `gabrielGenInv`, `gabrielGenInvDisplay`,
  `gabrielPredictor`, `eastmentKrzanowskiPredictor`, `broScalingFactor`, `broRescaledPredictor`,
  `broRescaledPredictor_eq_mul`, `tendsto_broScalingFactor_one`.
* Section 3 (`\label{sec:rank-dicmr}`), Eqs. (8)–(10), (12), (14)
  (`\label{eqn:rank-H-function-zero}`, `\label{eqn:rank-DIC}`, `\label{eqn:rank-bhhj-c}`,
  `\label{eqn:rank-jk-penalty}`, `\label{eqn:rank-dicmr}`), lines 211–225, and Table 1
  (`\label{tab:rank-penalized-methods}`) $\leftrightarrow$ `dpdObjective_self_eval`,
  `tendsto_gaussianPDFReal_rpow_diff_div_zero`,
  `tendsto_dpdObjective_sub_self_gaussianPDFReal_zero`, `bhhjCriterion`, `regressionJ`,
  `regressionK`, `inv_regressionJ_mul_regressionK`, `trace_inv_regressionJ_mul_regressionK`,
  `dicmr_eq_avg_row_col_penalty`, and Table 1 criteria.
* Section 6 (`\label{sec:rank-real-application}`), lines 454–482 $\leftrightarrow$
  `matrixMoorePenrose`, Penrose identities, `gabrielGenInv_eq_matrixMoorePenrose`, `imputedBlock22`,
  `imputedBlock22_eq_of_factor`, `columnNormalize`, `columnRescale`,
  `columnRescale_columnNormalize`, `relativeRmse`.

## Formalization notes

* Section 2.2 (line 133 of `arXiv:2510.19583v1`) displays an $n_1 \times p_1$ sum whereas the
  block product requires its $p_1 \times n_1$ transpose
  (`gabrielGenInvDisplay_ne_matrixMoorePenrose_two`).
* Section 3, Eq. (8) (`\label{eqn:rank-H-function-zero}`) omits the $(\mathbf{U},
  \boldsymbol{\lambda}, \mathbf{V}, \mathbf{X})$-independent baseline
  $-H_\alpha^{(r),\phi}(\boldsymbol{\theta}; \widehat{\mathbf{L}}^{(r)})$ in the $\alpha \to 0$
  limit (`not_tendsto_dpdObjective_gaussianPDFReal_zero`,
  `tendsto_dpdObjective_gaussianPDFReal_zero_atBot`).
* Section 3, Eq. (9) (`\label{eqn:rank-DIC}`) writes exponent $3/2$ in $\mathrm{DIC}_\alpha(r)$
  while Table 1 (`\label{tab:rank-penalized-methods}`) writes $1 + r/2$
  (`dicCriterion_two_ne_dicTableCriterion_two`).
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology
open ProbabilityTheory Real Set Filter

namespace Papers.arxiv_2510_19583

/-! ## Section 2.1: Penalized and Thresholding Rank Criteria -/

/-- Penalized model selection criterion
$C(r) = d(\mathbf{X} - \widehat{\mathbf{L}}^{(r)}) + g(r)$. -/
def penalizedCriterion {n p : ℕ} (d : Matrix (Fin n) (Fin p) ℝ → ℝ) (g : ℕ → ℝ)
    (X Lhat : Matrix (Fin n) (Fin p) ℝ) (r : ℕ) : ℝ := d (X - Lhat) + g r

@[simp]
theorem penalizedCriterion_apply {n p : ℕ} (d : Matrix (Fin n) (Fin p) ℝ → ℝ) (g : ℕ → ℝ)
    (X Lhat : Matrix (Fin n) (Fin p) ℝ) (r : ℕ) :
    penalizedCriterion d g X Lhat r = d (X - Lhat) + g r := by rfl

/-- Singular-value thresholding rank criterion
$C(r) = \sum_{k=r+1}^m \widehat{\lambda}_k + r \|\mathbf{X}\|_F \mathbb{I}\{\lambda_r \le \tau\}$
using the canonical Frobenius norm `‖X‖`. -/
noncomputable def thresholdCriterion {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℕ → ℝ) (τ : ℝ) (m r : ℕ) : ℝ :=
  (∑ k ∈ Finset.Ioc r m, lam k) + (if lam r ≤ τ then (r : ℝ) * ‖X‖ else 0)

theorem thresholdCriterion_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℕ → ℝ) (τ : ℝ) (m r : ℕ) :
    thresholdCriterion X lam τ m r =
      (∑ k ∈ Finset.Ioc r m, lam k) + (if lam r ≤ τ then (r : ℝ) * ‖X‖ else 0) := by rfl

/-- Evaluation of `thresholdCriterion` when $\lambda_r \le \tau$. -/
theorem thresholdCriterion_of_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℕ → ℝ) (τ : ℝ) (m r : ℕ) (h : lam r ≤ τ) :
    thresholdCriterion X lam τ m r = (∑ k ∈ Finset.Ioc r m, lam k) + (r : ℝ) * ‖X‖ := by
  simp [thresholdCriterion, h]

/-- Evaluation of `thresholdCriterion` when $\tau < \lambda_r$. -/
theorem thresholdCriterion_of_lt {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℕ → ℝ) (τ : ℝ) (m r : ℕ) (h : τ < lam r) :
    thresholdCriterion X lam τ m r = ∑ k ∈ Finset.Ioc r m, lam k := by
  simp [thresholdCriterion, not_le.mpr h]

/-! ## Section 2.2: Cross-Validation Predictors and Finite-Sample Scaling -/

/-- Cross-validation rank criterion aggregating holdout prediction errors via a scale map $S$. -/
def cvCriterion {B : ℕ} (scale : (Fin B → ℝ) → ℝ) (err : Fin B → ℝ) : ℝ := scale err

@[simp]
theorem cvCriterion_apply {B : ℕ} (scale : (Fin B → ℝ) → ℝ) (err : Fin B → ℝ) :
    cvCriterion scale err = scale err := by rfl

/-- Rank-$r$ generalized inverse $(\mathbf{X}_{R_b^c, C_b^c})^{(r),+} \in
\mathbb{R}^{p_1 \times n_1}$ of `D : Matrix.CompactSVD n₁ p₁ r`. -/
noncomputable def gabrielGenInv {n₁ p₁ r : ℕ} (D : Matrix.CompactSVD n₁ p₁ r) :
    Matrix (Fin p₁) (Fin n₁) ℝ :=
  Matrix.of fun j i ↦ ∑ k : Fin r, (1 / D.s k) * D.V j k * D.U i k

@[simp]
theorem gabrielGenInv_apply {n₁ p₁ r : ℕ} (D : Matrix.CompactSVD n₁ p₁ r)
    (j : Fin p₁) (i : Fin n₁) :
    gabrielGenInv D j i = ∑ k : Fin r, (1 / D.s k) * D.V j k * D.U i k := by rfl

private lemma gabrielGenInv_eq_mul_diagonal {n₁ p₁ r : ℕ} (D : Matrix.CompactSVD n₁ p₁ r) :
    gabrielGenInv D = D.V * Matrix.diagonal (fun k ↦ 1 / D.s k) * D.Uᵀ := by
  ext j i; rw [gabrielGenInv_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

/-- Display formula $\sum_{k=1}^r \widehat{\lambda}_{k,0}^{-1} \widehat{\mathbf{u}}_{k,0}
\widehat{\mathbf{v}}_{k,0}^{\mathsf{T}} \in \mathbb{R}^{n_1 \times p_1}$. -/
noncomputable def gabrielGenInvDisplay {n₁ p₁ r : ℕ} (D : Matrix.CompactSVD n₁ p₁ r) :
    Matrix (Fin n₁) (Fin p₁) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin r, (1 / D.s k) * D.U i k * D.V j k

@[simp]
theorem gabrielGenInvDisplay_apply {n₁ p₁ r : ℕ} (D : Matrix.CompactSVD n₁ p₁ r)
    (i : Fin n₁) (j : Fin p₁) :
    gabrielGenInvDisplay D i j = ∑ k : Fin r, (1 / D.s k) * D.U i k * D.V j k := by rfl

/-- `gabrielGenInv` is the transpose of `gabrielGenInvDisplay`. -/
theorem gabrielGenInv_eq_transpose_gabrielGenInvDisplay {n₁ p₁ r : ℕ}
    (D : Matrix.CompactSVD n₁ p₁ r) :
    gabrielGenInv D = (gabrielGenInvDisplay D).transpose := by
  ext j i; simp only [gabrielGenInv_apply, gabrielGenInvDisplay_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Gabriel's block cross-validation predictor
$\mathbf{X}_{R_b, C_b^c} (\mathbf{X}_{R_b^c, C_b^c})^{(r),+} \mathbf{X}_{R_b^c, C_b}$. -/
noncomputable def gabrielPredictor {n₀ p₀ n₁ p₁ r : ℕ}
    (X12 : Matrix (Fin n₀) (Fin p₁) ℝ) (D22 : Matrix.CompactSVD n₁ p₁ r)
    (X21 : Matrix (Fin n₁) (Fin p₀) ℝ) : Matrix (Fin n₀) (Fin p₀) ℝ :=
  X12 * gabrielGenInv D22 * X21

theorem gabrielPredictor_def {n₀ p₀ n₁ p₁ r : ℕ}
    (X12 : Matrix (Fin n₀) (Fin p₁) ℝ) (D22 : Matrix.CompactSVD n₁ p₁ r)
    (X21 : Matrix (Fin n₁) (Fin p₀) ℝ) :
    gabrielPredictor X12 D22 X21 = X12 * gabrielGenInv D22 * X21 := by rfl

/-- Eastment–Krzanowski separate row/column holdout cross-validation predictor. -/
noncomputable def eastmentKrzanowskiPredictor {n p r : ℕ}
    (DCol : Matrix.CompactSVD n (p - 1) r) (DRow : Matrix.CompactSVD (n - 1) p r)
    (i₀ : Fin n) (j₀ : Fin p) : ℝ :=
  ∑ k : Fin r, (DCol.s k) ^ ((1 : ℝ) / 2) * (DRow.s k) ^ ((1 : ℝ) / 2) * DCol.U i₀ k * DRow.V j₀ k

theorem eastmentKrzanowskiPredictor_def {n p r : ℕ}
    (DCol : Matrix.CompactSVD n (p - 1) r) (DRow : Matrix.CompactSVD (n - 1) p r)
    (i₀ : Fin n) (j₀ : Fin p) :
    eastmentKrzanowskiPredictor DCol DRow i₀ j₀ = ∑ k : Fin r,
      (DCol.s k) ^ ((1 : ℝ) / 2) * (DRow.s k) ^ ((1 : ℝ) / 2) * DCol.U i₀ k * DRow.V j₀ k := by rfl

/-- Bro et al. finite-sample scaling factor
$(\sqrt{p/(p-1)})^{1/2} (\sqrt{n/(n-1)})^{1/2}$ for row/column deletion cross-validation. -/
noncomputable def broScalingFactor (n p : ℕ) : ℝ :=
  (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1))) ^ ((1 : ℝ) / 2) *
    (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) ^ ((1 : ℝ) / 2)

theorem broScalingFactor_def (n p : ℕ) :
    broScalingFactor n p = (Real.sqrt ((p : ℝ) / ((p : ℝ) - 1))) ^ ((1 : ℝ) / 2) *
      (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) ^ ((1 : ℝ) / 2) := by rfl

/-- Bro et al. finite-sample rescaled row/column deletion cross-validation predictor. -/
noncomputable def broRescaledPredictor {n p r : ℕ}
    (DCol : Matrix.CompactSVD n (p - 1) r) (DRow : Matrix.CompactSVD (n - 1) p r)
    (i₀ : Fin n) (j₀ : Fin p) : ℝ :=
  ∑ k : Fin r,
    (DCol.s k * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1))) ^ ((1 : ℝ) / 2) *
      (DRow.s k * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) ^ ((1 : ℝ) / 2) * DCol.U i₀ k * DRow.V j₀ k

theorem broRescaledPredictor_def {n p r : ℕ}
    (DCol : Matrix.CompactSVD n (p - 1) r) (DRow : Matrix.CompactSVD (n - 1) p r)
    (i₀ : Fin n) (j₀ : Fin p) :
    broRescaledPredictor DCol DRow i₀ j₀ = ∑ k : Fin r,
      (DCol.s k * Real.sqrt ((p : ℝ) / ((p : ℝ) - 1))) ^ ((1 : ℝ) / 2) *
        (DRow.s k * Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) ^ ((1 : ℝ) / 2) *
        DCol.U i₀ k * DRow.V j₀ k := by rfl

/-- For non-negative singular value estimates, `broRescaledPredictor` factors as
`broScalingFactor n p * eastmentKrzanowskiPredictor DCol DRow i₀ j₀`. -/
theorem broRescaledPredictor_eq_mul {n p r : ℕ}
    (DCol : Matrix.CompactSVD n (p - 1) r) (DRow : Matrix.CompactSVD (n - 1) p r)
    (hCol : ∀ k : Fin r, 0 ≤ DCol.s k) (hRow : ∀ k : Fin r, 0 ≤ DRow.s k)
    (i₀ : Fin n) (j₀ : Fin p) :
    broRescaledPredictor DCol DRow i₀ j₀ =
      broScalingFactor n p * eastmentKrzanowskiPredictor DCol DRow i₀ j₀ := by
  unfold broRescaledPredictor broScalingFactor eastmentKrzanowskiPredictor
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.mul_rpow (hCol k) (Real.sqrt_nonneg _), Real.mul_rpow (hRow k) (Real.sqrt_nonneg _)]
  ring

private lemma tendsto_sqrt_div_sub_one_rpow_half :
    Tendsto (fun x : ℝ ↦ (Real.sqrt (x / (x - 1))) ^ ((1 : ℝ) / 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at h1
  have h2 : Tendsto (fun x : ℝ ↦ (1 - x⁻¹)⁻¹) atTop (𝓝 1⁻¹) := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  have hdiv : Tendsto (fun x : ℝ ↦ x / (x - 1)) atTop (𝓝 1) := h2.congr' <| by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    field_simp
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (x / (x - 1))) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hdiv
  rw [Real.sqrt_one] at hsqrt
  have hrpow : Tendsto (fun x : ℝ ↦ (Real.sqrt (x / (x - 1))) ^ ((1 : ℝ) / 2))
      atTop (𝓝 ((1 : ℝ) ^ ((1 : ℝ) / 2))) :=
    (ContinuousAt.tendsto (Real.continuousAt_rpow_const 1 (1 / 2) (Or.inl one_ne_zero))).comp hsqrt
  simpa using hrpow

/-- As $n_m \to \infty$ and $p_m \to \infty$, `broScalingFactor (n m) (p m)` converges to $1$. -/
theorem tendsto_broScalingFactor_one {ι : Type*} {l : Filter ι} {n p : ι → ℕ}
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop) (hp : Tendsto (fun m ↦ (p m : ℝ)) l atTop) :
    Tendsto (fun m ↦ broScalingFactor (n m) (p m)) l (𝓝 1) := by
  unfold broScalingFactor
  have h := (tendsto_sqrt_div_sub_one_rpow_half.comp hp).mul
    (tendsto_sqrt_div_sub_one_rpow_half.comp hn)
  rwa [mul_one] at h

/-! ## Section 3: Limiting Gaussian DPD Objective, BHHJ-C Derivation, and Comparison Criteria -/

/-- Evaluating `dpdObjective` at `X = θ.eval` eliminates dependence on $(\mathbf{U},
\boldsymbol{\lambda}, \mathbf{V})$, leaving a scalar baseline determined by `f`, `α`, `θ.sigma`. -/
theorem dpdObjective_self_eval {n p r : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) :
    dpdObjective f α θ θ.eval =
      θ.sigma ^ (-α) * (densityPowerIntegral f α - (1 + 1 / α) * (f 0) ^ α) := by
  have hmul : (n : ℝ) * (p : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hp)
  rw [dpdObjective_eq_sub_avg hn hp]
  simp only [sub_self, zero_div, abs_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  calc
    θ.sigma ^ (-α) * densityPowerIntegral f α - (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
          ((n : ℝ) * ((p : ℝ) * (θ.sigma ^ (-α) * f 0 ^ α)))
        = θ.sigma ^ (-α) * densityPowerIntegral f α - (1 + 1 / α) *
            ((((n : ℝ) * (p : ℝ))⁻¹ * ((n : ℝ) * (p : ℝ))) * (θ.sigma ^ (-α) * f 0 ^ α)) := by ring
    _ = θ.sigma ^ (-α) * (densityPowerIntegral f α - (1 + 1 / α) * (f 0) ^ α) := by
          rw [inv_mul_cancel₀ hmul, one_mul]; ring

/-- As $\alpha \to 0$ ($\alpha \ne 0$), $(\phi(0)^\alpha - \phi(z)^\alpha) / \alpha \to z^2 / 2$. -/
theorem tendsto_gaussianPDFReal_rpow_diff_div_zero (z : ℝ) :
    Tendsto (fun α : ℝ ↦ ((gaussianPDFReal 0 1 0) ^ α - (gaussianPDFReal 0 1 z) ^ α) / α)
      (𝓝[≠] 0) (𝓝 (z ^ 2 / 2)) := by
  have h0 : HasDerivAt (fun α : ℝ ↦ (gaussianPDFReal 0 1 0) ^ α)
      (Real.log (gaussianPDFReal 0 1 0)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow (gaussianPDFReal_zero_one_pos 0)
  have hz : HasDerivAt (fun α : ℝ ↦ (gaussianPDFReal 0 1 z) ^ α)
      (Real.log (gaussianPDFReal 0 1 z)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow (gaussianPDFReal_zero_one_pos z)
  have hlog : Real.log (gaussianPDFReal 0 1 0) - Real.log (gaussianPDFReal 0 1 z) = z ^ 2 / 2 := by
    have hmul : gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 0 * Real.exp (-z ^ 2 / 2) := by
      rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_zero]
    rw [hmul, Real.log_mul (gaussianPDFReal_zero_one_pos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hdiff : HasDerivAt (fun α : ℝ ↦ (gaussianPDFReal 0 1 0) ^ α - (gaussianPDFReal 0 1 z) ^ α)
      (z ^ 2 / 2) 0 := hlog ▸ h0.sub hz
  simpa [div_eq_inv_mul] using hdiff.tendsto_slope_zero

private lemma tendsto_finset_sum_real {ι β : Type*} {l : Filter β} (s : Finset ι)
    {f : ι → β → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun b ↦ ∑ i ∈ s, f i b) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- As $\alpha \to 0$ ($\alpha \ne 0$), for $n \ne 0$, $p \ne 0$, and $\sigma > 0$, subtracting the
baseline `dpdObjective (gaussianPDFReal 0 1) α θ θ.eval` from
`dpdObjective (gaussianPDFReal 0 1) α θ X` converges to `dpdObjectiveZero θ X`. -/
theorem tendsto_dpdObjective_sub_self_gaussianPDFReal_zero {n p r : ℕ}
    (hn : n ≠ 0) (hp : p ≠ 0) {θ : NoisyCompactSVD n p r} (hσ : 0 < θ.sigma)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    Tendsto
      (fun α : ℝ ↦ dpdObjective (gaussianPDFReal 0 1) α θ X -
        dpdObjective (gaussianPDFReal 0 1) α θ θ.eval)
      (𝓝[≠] 0) (𝓝 (dpdObjectiveZero θ X)) := by
  have hσ_tend : Tendsto (fun α : ℝ ↦ θ.sigma ^ (-α)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun α : ℝ ↦ θ.sigma ^ (-α)) :=
      (Real.continuous_const_rpow hσ.ne').comp continuous_neg
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1_tend : Tendsto (fun α : ℝ ↦ α + 1) (𝓝[≠] 0) (𝓝 1) := by
    have h : Tendsto (fun α : ℝ ↦ α + 1) (𝓝 0) (𝓝 (0 + 1)) := tendsto_id.add tendsto_const_nhds
    rw [zero_add] at h; exact h.mono_left nhdsWithin_le_nhds
  have hentry : ∀ i : Fin n, ∀ j : Fin p,
      Tendsto
        (fun α : ℝ ↦ θ.sigma ^ (-α) * (α + 1) *
          (((gaussianPDFReal 0 1 0) ^ α -
              (gaussianPDFReal 0 1 ((X i j - θ.eval i j) / θ.sigma)) ^ α) / α))
        (𝓝[≠] 0) (𝓝 (((X i j - θ.eval i j) / θ.sigma) ^ 2 / 2)) := fun i j ↦ by
    simpa using (hσ_tend.mul h1_tend).mul
      (tendsto_gaussianPDFReal_rpow_diff_div_zero ((X i j - θ.eval i j) / θ.sigma))
  have hsum := (tendsto_finset_sum_real Finset.univ fun i _ ↦
    tendsto_finset_sum_real Finset.univ fun j _ ↦ hentry i j).const_mul (1 / ((n : ℝ) * (p : ℝ)))
  have hlim_eq :
      (1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p, ((X i j - θ.eval i j) / θ.sigma) ^ 2 / 2 =
        dpdObjectiveZero θ X := by
    have hσ0 : θ.sigma ≠ 0 := hσ.ne'
    have hpull : ∑ i : Fin n, ∑ j : Fin p, ((X i j - θ.eval i j) / θ.sigma) ^ 2 / 2 =
        (2 * θ.sigma ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin p, (X i j - θ.eval i j) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
    rw [dpdObjectiveZero_def, hpull]; ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
  rw [dpdObjective_eq_sub_avg hn hp, dpdObjective_eq_sub_avg hn hp]
  simp only [sub_self, zero_div, gaussianPDFReal_zero_one_abs]
  have hsum_eq :
      (1 + 1 / α) * ∑ i : Fin n, ∑ j : Fin p, θ.sigma ^ (-α) * (gaussianPDFReal 0 1 0) ^ α -
        (1 + 1 / α) * ∑ i : Fin n, ∑ j : Fin p,
          θ.sigma ^ (-α) * (gaussianPDFReal 0 1 ((X i j - θ.eval i j) / θ.sigma)) ^ α =
      ∑ i : Fin n, ∑ j : Fin p, θ.sigma ^ (-α) * (α + 1) *
        (((gaussianPDFReal 0 1 0) ^ α -
            (gaussianPDFReal 0 1 ((X i j - θ.eval i j) / θ.sigma)) ^ α) / α) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp
  rw [← hsum_eq]; ring

/-- Without subtracting the baseline `dpdObjective (gaussianPDFReal 0 1) α θ θ.eval`, the
empirical Gaussian DPD objective diverges to $-\infty$ as $\alpha \to 0^+$ for every $n, p \ge 1$
and $\sigma > 0$, refuting the uncentered limit display in Eq. (8) (`arXiv:2510.19583v1`). -/
theorem tendsto_dpdObjective_gaussianPDFReal_zero_atBot {n p r : ℕ}
    (hn : n ≠ 0) (hp : p ≠ 0) {θ : NoisyCompactSVD n p r} (hσ : 0 < θ.sigma)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    Tendsto (fun α : ℝ ↦ dpdObjective (gaussianPDFReal 0 1) α θ X) (𝓝[>] 0) atBot := by
  have hdiff : Tendsto (fun α : ℝ ↦
      dpdObjective (gaussianPDFReal 0 1) α θ X -
        dpdObjective (gaussianPDFReal 0 1) α θ θ.eval)
      (𝓝[>] 0) (𝓝 (dpdObjectiveZero θ X)) :=
    (tendsto_dpdObjective_sub_self_gaussianPDFReal_zero hn hp hσ X).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hσ_tend : Tendsto (fun α : ℝ ↦ θ.sigma ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun α : ℝ ↦ θ.sigma ^ (-α)) :=
      (Real.continuous_const_rpow hσ.ne').comp continuous_neg
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hφ0_tend : Tendsto (fun α : ℝ ↦ (gaussianPDFReal 0 1 0) ^ α) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun α : ℝ ↦ (gaussianPDFReal 0 1 0) ^ α) :=
      Real.continuous_const_rpow (gaussianPDFReal_zero_one_pos 0).ne'
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hI_tend :
      Tendsto (fun α : ℝ ↦ densityPowerIntegral (gaussianPDFReal 0 1) α) (𝓝[>] 0) (𝓝 1) := by
    have h2pi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    have h1 : Tendsto (fun α : ℝ ↦ (2 * Real.pi) ^ (-α / 2)) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun α : ℝ ↦ (2 * Real.pi) ^ (-α / 2)) :=
        (Real.continuous_const_rpow h2pi).comp (continuous_neg.div_const 2)
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun α : ℝ ↦ (1 + α) ^ (-(1 : ℝ) / 2)) (𝓝 0) (𝓝 1) := by
      have hc : ContinuousAt (fun α : ℝ ↦ (1 + α) ^ (-(1 : ℝ) / 2)) 0 :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
      simpa using hc.tendsto
    have h12 :
        Tendsto (fun α : ℝ ↦ (2 * Real.pi) ^ (-α / 2) * (1 + α) ^ (-(1 : ℝ) / 2))
          (𝓝[>] 0) (𝓝 1) := by
      simpa only [mul_one] using (h1.mul h2).mono_left nhdsWithin_le_nhds
    refine h12.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [densityPowerIntegral_gaussianPDFReal (by linarith)]
  rw [tendsto_atBot]
  intro B
  let C : ℝ := 4 * max 0 (dpdObjectiveZero θ X + 1 - B) + 6
  have hC : 0 < C := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hC)),
    hdiff.eventually (gt_mem_nhds (lt_add_one (dpdObjectiveZero θ X))),
    hσ_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hI_tend.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hφ0_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    α (hα : 0 < α) hα_lt h_d h_s h_I h_p
  have h1α : C < 1 / α := by
    rw [lt_div_iff₀ hα]
    exact (mul_lt_mul_of_pos_left hα_lt hC).trans_eq (mul_inv_cancel₀ hC.ne')
  have hprod : (C + 1) * (1 / 2) ≤ (1 + 1 / α) * (gaussianPDFReal 0 1 0) ^ α := by
    refine mul_le_mul (by linarith) h_p.le (by norm_num) (by positivity)
  have hdiff_eval :
      densityPowerIntegral (gaussianPDFReal 0 1) α -
        (1 + 1 / α) * (gaussianPDFReal 0 1 0) ^ α ≤
      -(2 * max 0 (dpdObjectiveZero θ X + 1 - B) + 1 / 2) := by
    dsimp only [C] at hprod; linarith
  have heval_le : dpdObjective (gaussianPDFReal 0 1) α θ θ.eval ≤
      -(dpdObjectiveZero θ X + 1 - B) := by
    rw [dpdObjective_self_eval hn hp]
    nlinarith [le_max_right (0 : ℝ) (dpdObjectiveZero θ X + 1 - B),
      le_max_left (0 : ℝ) (dpdObjectiveZero θ X + 1 - B)]
  linarith

/-- Corollary refuting Eq. (8) (`arXiv:2510.19583v1`) verbatim: `dpdObjective (gaussianPDFReal 0 1)`
does not converge to `dpdObjectiveZero θ X` as $\alpha \to 0^+$. -/
theorem not_tendsto_dpdObjective_gaussianPDFReal_zero {n p r : ℕ}
    (hn : n ≠ 0) (hp : p ≠ 0) {θ : NoisyCompactSVD n p r} (hσ : 0 < θ.sigma)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    ¬ Tendsto (fun α : ℝ ↦ dpdObjective (gaussianPDFReal 0 1) α θ X)
        (𝓝[>] 0) (𝓝 (dpdObjectiveZero θ X)) := by
  intro hlim
  have ht := (tendsto_dpdObjective_gaussianPDFReal_zero_atBot hn hp hσ X).eventually
    (eventually_lt_atBot (dpdObjectiveZero θ X - 1))
  have hl := hlim.eventually (lt_mem_nhds (sub_one_lt (dpdObjectiveZero θ X)))
  obtain ⟨α, h1, h2⟩ := (ht.and hl).exists
  linarith

/-- Kurata–Hamada BHHJ-C criterion
$\mathrm{BHHJ\text{-}C}_\alpha = H_\alpha^{(r)}(\widehat{\boldsymbol{\theta}}_\alpha^{(r)}) +
\frac{1}{n} \mathrm{Tr}(J_\alpha^{-1} K_\alpha)$. -/
noncomputable def bhhjCriterion {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ)
    (Jinv K : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  dpdObjective f α θ X + (1 / (n : ℝ)) * (Jinv * K).trace

theorem bhhjCriterion_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ)
    (Jinv K : Matrix (Fin r) (Fin r) ℝ) :
    bhhjCriterion f α θ X Jinv K = dpdObjective f α θ X + (1 / (n : ℝ)) * (Jinv * K).trace := by rfl

/-- Conditional linear-regression information matrix
$J_\alpha(\boldsymbol{\theta}) = \sigma^{-(\alpha+2)} C_\alpha^f \mathbf{V}^{\mathsf{T}}
\mathbf{V}$. -/
noncomputable def regressionJ {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) : Matrix (Fin r) (Fin r) ℝ :=
  (θ.sigma ^ (-(α + 2)) * dpdPenaltyConst f α) • (θ.Vᵀ * θ.V)

theorem regressionJ_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ) (θ : NoisyCompactSVD n p r) :
    regressionJ f α θ = (θ.sigma ^ (-(α + 2)) * dpdPenaltyConst f α) • (θ.Vᵀ * θ.V) := by rfl

/-- Conditional linear-regression outer-product score matrix
$K_\alpha(\boldsymbol{\theta}) = \sigma^{-(2\alpha+2)} C_{2\alpha}^f
\mathbf{V}^{\mathsf{T}} \mathbf{V}$. -/
noncomputable def regressionK {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) : Matrix (Fin r) (Fin r) ℝ :=
  (θ.sigma ^ (-(2 * α + 2)) * dpdPenaltyConst f (2 * α)) • (θ.Vᵀ * θ.V)

theorem regressionK_def {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ) (θ : NoisyCompactSVD n p r) :
    regressionK f α θ =
      (θ.sigma ^ (-(2 * α + 2)) * dpdPenaltyConst f (2 * α)) • (θ.Vᵀ * θ.V) := by rfl

/-- Under `θ.V.IsOrthonormalCols`, $\sigma > 0$, and $C_\alpha^f \ne 0$,
$J_\alpha(\boldsymbol{\theta})^{-1} K_\alpha(\boldsymbol{\theta}) =
\sigma^{-\alpha} (C_{2\alpha}^f / C_\alpha^f) \mathbf{I}_r$. -/
theorem inv_regressionJ_mul_regressionK {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (hV : θ.V.IsOrthonormalCols)
    (hσ : 0 < θ.sigma) (hC : dpdPenaltyConst f α ≠ 0) :
    (regressionJ f α θ)⁻¹ * regressionK f α θ =
      (θ.sigma ^ (-α) * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)) •
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
  rw [regressionJ_def, regressionK_def, Matrix.isOrthonormalCols_iff.mp hV]
  set cJ : ℝ := θ.sigma ^ (-(α + 2)) * dpdPenaltyConst f α
  have hcJ : cJ ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hσ _).ne' hC
  have hinv : (cJ • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = cJ⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hcJ, one_smul])
  rw [hinv, smul_mul_smul_comm, mul_one]; congr 1
  have hpow : θ.sigma ^ (-(2 * α + 2)) / θ.sigma ^ (-(α + 2)) = θ.sigma ^ (-α) := by
    rw [← Real.rpow_sub hσ]; congr 1; ring
  calc
    cJ⁻¹ * (θ.sigma ^ (-(2 * α + 2)) * dpdPenaltyConst f (2 * α))
        = (θ.sigma ^ (-(2 * α + 2)) / θ.sigma ^ (-(α + 2))) *
            (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α) := by dsimp [cJ]; ring
    _ = θ.sigma ^ (-α) * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α) := by rw [hpow]

/-- Under `θ.V.IsOrthonormalCols`, $\sigma > 0$, and $C_\alpha^f \ne 0$,
$\mathrm{Tr}(J_\alpha(\boldsymbol{\theta})^{-1} K_\alpha(\boldsymbol{\theta})) =
r \sigma^{-\alpha} C_{2\alpha}^f / C_\alpha^f$. -/
theorem trace_inv_regressionJ_mul_regressionK {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (hV : θ.V.IsOrthonormalCols)
    (hσ : 0 < θ.sigma) (hC : dpdPenaltyConst f α ≠ 0) :
    ((regressionJ f α θ)⁻¹ * regressionK f α θ).trace =
      (r : ℝ) * θ.sigma ^ (-α) * (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α) := by
  rw [inv_regressionJ_mul_regressionK f α θ hV hσ hC, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]; ring

/-- For $n \ne 0$ and $p \ne 0$, `dicmr` is the arithmetic mean of the right-vector-conditioned and
left-vector-conditioned BHHJ-C estimators. -/
theorem dicmr_eq_avg_row_col_penalty {n p r : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    (f : ℝ → ℝ) (α : ℝ) (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicmr f α θ X =
      ((dpdObjective f α θ X +
          ((r : ℝ) / (n : ℝ)) * θ.sigma ^ (-α) *
            (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α)) +
        (dpdObjective f α θ X +
          ((r : ℝ) / (p : ℝ)) * θ.sigma ^ (-α) *
            (dpdPenaltyConst f (2 * α) / dpdPenaltyConst f α))) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [dicmr_def, dicmrPenalty_def]; field_simp; ring

/-- Karagrigoriou–Papaioannou Divergence Information Criterion $\mathrm{DIC}_\alpha(r)$. -/
noncomputable def dicCriterion {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  dpdObjective f α θ X +
    (r : ℝ) * (α + 1) * (2 * Real.pi) ^ (-α / 2) * ((1 + α) / (1 + 2 * α)) ^ ((3 : ℝ) / 2)

/-- Akaike Information Criterion adapted to matrix rank estimation. -/
noncomputable def aicCriterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X * θ.sigma ^ 2 +
    (r : ℝ) * θ.sigma ^ 2 * ((n : ℝ) + (p : ℝ) - (r : ℝ)) / ((n : ℝ) * (p : ℝ))

/-- Bayesian Information Criterion adapted to matrix rank estimation. -/
noncomputable def bicCriterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X * θ.sigma ^ 2 +
    (r : ℝ) * θ.sigma ^ 2 * ((n : ℝ) + (p : ℝ) - (r : ℝ)) *
      Real.log ((n : ℝ) * (p : ℝ)) / ((n : ℝ) * (p : ℝ))

/-- Bai–Ng $\mathrm{PC}_1$ rank selection criterion. -/
noncomputable def pc1Criterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X * θ.sigma ^ 2 +
    (r : ℝ) * θ.sigma ^ 2 * Real.log (((n : ℝ) + (p : ℝ)) / ((n : ℝ) * (p : ℝ))) /
      ((n : ℝ) * (p : ℝ))

/-- Bai–Ng $\mathrm{PC}_2$ rank selection criterion. -/
noncomputable def pc2Criterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X * θ.sigma ^ 2 +
    (r : ℝ) * θ.sigma ^ 2 * Real.log (min n p : ℝ) / ((n : ℝ) * (p : ℝ))

/-- Bai–Ng $\mathrm{PC}_3$ rank selection criterion. -/
noncomputable def pc3Criterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X * θ.sigma ^ 2 +
    (r : ℝ) * θ.sigma ^ 2 * Real.log (min n p : ℝ) / (min n p : ℝ)

/-- Bai–Ng $\mathrm{IC}_1$ rank selection criterion. -/
noncomputable def ic1Criterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X +
    (r : ℝ) * Real.log (((n : ℝ) + (p : ℝ)) / ((n : ℝ) * (p : ℝ))) / ((n : ℝ) * (p : ℝ))

/-- Bai–Ng $\mathrm{IC}_2$ rank selection criterion. -/
noncomputable def ic2Criterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X + (r : ℝ) * Real.log (min n p : ℝ) / ((n : ℝ) * (p : ℝ))

/-- Bai–Ng $\mathrm{IC}_3$ rank selection criterion. -/
noncomputable def ic3Criterion {n p r : ℕ} (θ : NoisyCompactSVD n p r)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  2 * dpdObjectiveZero θ X + (r : ℝ) * Real.log (min n p : ℝ) / (min n p : ℝ)

/-- Table 1 variant of the Divergence Information Criterion with exponent $1 + r/2$. -/
noncomputable def dicTableCriterion {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  dpdObjective f α θ X +
    (r : ℝ) * (α + 1) * (2 * Real.pi) ^ (-α / 2) * ((1 + α) / (1 + 2 * α)) ^ (1 + (r : ℝ) / 2)

/-- Kurata–Hamada Robust Criterion ($\mathrm{RCC}$). -/
noncomputable def rccCriterion {n p r : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  dpdObjective f α θ X + (r : ℝ) * Real.log (n : ℝ) / (2 * (n : ℝ))

/-- $\mathrm{PC}_1$ equals $\widehat{\sigma}_0^2 \cdot \mathrm{IC}_1$. -/
theorem pc1Criterion_eq_sigma_sq_mul_ic1Criterion {n p r : ℕ}
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    pc1Criterion θ X = θ.sigma ^ 2 * ic1Criterion θ X := by
  unfold pc1Criterion ic1Criterion; ring

/-- $\mathrm{PC}_2$ equals $\widehat{\sigma}_0^2 \cdot \mathrm{IC}_2$. -/
theorem pc2Criterion_eq_sigma_sq_mul_ic2Criterion {n p r : ℕ}
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    pc2Criterion θ X = θ.sigma ^ 2 * ic2Criterion θ X := by
  unfold pc2Criterion ic2Criterion; ring

/-- $\mathrm{PC}_3$ equals $\widehat{\sigma}_0^2 \cdot \mathrm{IC}_3$. -/
theorem pc3Criterion_eq_sigma_sq_mul_ic3Criterion {n p r : ℕ}
    (θ : NoisyCompactSVD n p r) (X : Matrix (Fin n) (Fin p) ℝ) :
    pc3Criterion θ X = θ.sigma ^ 2 * ic3Criterion θ X := by
  unfold pc3Criterion ic3Criterion; ring

/-- At rank $r = 1$, `dicTableCriterion` coincides with `dicCriterion`. -/
@[simp]
theorem dicTableCriterion_one_eq_dicCriterion_one {n p : ℕ} (f : ℝ → ℝ) (α : ℝ)
    (θ : NoisyCompactSVD n p 1) (X : Matrix (Fin n) (Fin p) ℝ) :
    dicTableCriterion f α θ X = dicCriterion f α θ X := by
  unfold dicTableCriterion dicCriterion; norm_num

/-- For rank $r = 2$ and $\alpha = 1$, `dicCriterion` (Eq. (9) of `arXiv:2510.19583v1`) differs
strictly from `dicTableCriterion` (Table 1 of `arXiv:2510.19583v1`). -/
theorem dicCriterion_two_ne_dicTableCriterion_two (f : ℝ → ℝ)
    (θ : NoisyCompactSVD 2 2 2) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    dicCriterion f 1 θ X ≠ dicTableCriterion f 1 θ X := by
  dsimp only [dicCriterion, dicTableCriterion]
  intro heq
  have hpen : ((2 : ℝ) / 3) ^ ((3 : ℝ) / 2) = ((2 : ℝ) / 3) ^ (2 : ℝ) := by
    have hmul : (2 : ℝ) * (1 + 1) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          ((1 + 1) / (1 + 2 * 1)) ^ ((3 : ℝ) / 2) =
        (2 : ℝ) * (1 + 1) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
          ((1 + 1) / (1 + 2 * 1)) ^ (1 + (2 : ℝ) / 2) := by
      simpa using add_left_cancel heq
    have hc : (2 : ℝ) * (1 + 1) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≠ 0 := by positivity
    have hpow := mul_left_cancel₀ hc hmul
    norm_num at hpow ⊢
    exact hpow
  have hsq := congrArg (· ^ (2 : ℕ)) hpen
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-! ## Section 6: Matrix Moore–Penrose Pseudoinverse, Block Imputation, and Relative RMSE -/

/-- The Moore–Penrose generalized inverse $\mathbf{A}^+ \in \mathbb{R}^{p_1 \times n_1}$ of
$\mathbf{A} \in \mathbb{R}^{n_1 \times p_1}$, defined via `A.toEuclideanLin.moorePenroseInverse`. -/
noncomputable def matrixMoorePenrose {n₁ p₁ : ℕ} (A : Matrix (Fin n₁) (Fin p₁) ℝ) :
    Matrix (Fin p₁) (Fin n₁) ℝ :=
  Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse

/-- The Euclidean linear map of `matrixMoorePenrose A` is `A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_matrixMoorePenrose {n₁ p₁ : ℕ} (A : Matrix (Fin n₁) (Fin p₁) ℝ) :
    (matrixMoorePenrose A).toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  exact Matrix.toEuclideanLin.apply_symm_apply _

/-- First matrix Penrose equation: $\mathbf{A} \mathbf{A}^+ \mathbf{A} = \mathbf{A}$. -/
theorem mul_matrixMoorePenrose_mul {n₁ p₁ : ℕ} (A : Matrix (Fin n₁) (Fin p₁) ℝ) :
    A * matrixMoorePenrose A * A = A := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose, LinearMap.comp_assoc]
    using A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second matrix Penrose equation: $\mathbf{A}^+ \mathbf{A} \mathbf{A}^+ = \mathbf{A}^+$. -/
theorem matrixMoorePenrose_mul_self {n₁ p₁ : ℕ} (A : Matrix (Fin n₁) (Fin p₁) ℝ) :
    matrixMoorePenrose A * A * matrixMoorePenrose A = matrixMoorePenrose A := by
  apply Matrix.toEuclideanLin.injective
  simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose, LinearMap.comp_assoc]
    using A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Third matrix Penrose equation: $(\mathbf{A} \mathbf{A}^+)^{\mathsf{T}} =
\mathbf{A} \mathbf{A}^+$. -/
theorem transpose_mul_matrixMoorePenrose {n₁ p₁ : ℕ} (A : Matrix (Fin n₁) (Fin p₁) ℝ) :
    (A * matrixMoorePenrose A).transpose = A * matrixMoorePenrose A := by
  have hsym : (A * matrixMoorePenrose A).toEuclideanLin.IsSymmetric := by
    simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose] using
      A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isSymmetric_toEuclideanLin_iff.mp hsym

/-- Fourth matrix Penrose equation: $(\mathbf{A}^+ \mathbf{A})^{\mathsf{T}} =
\mathbf{A}^+ \mathbf{A}$. -/
theorem transpose_matrixMoorePenrose_mul {n₁ p₁ : ℕ} (A : Matrix (Fin n₁) (Fin p₁) ℝ) :
    (matrixMoorePenrose A * A).transpose = matrixMoorePenrose A * A := by
  have hsym : (matrixMoorePenrose A * A).toEuclideanLin.IsSymmetric := by
    simpa only [Matrix.toLpLin_mul_same, toEuclideanLin_matrixMoorePenrose] using
      A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isSymmetric_toEuclideanLin_iff.mp hsym

/-- Uniqueness of the real matrix Moore–Penrose pseudoinverse under the four Penrose equations. -/
theorem eq_matrixMoorePenrose_of_penrose {n₁ p₁ : ℕ}
    {A : Matrix (Fin n₁) (Fin p₁) ℝ} {B : Matrix (Fin p₁) (Fin n₁) ℝ}
    (h₁ : A * B * A = A) (h₂ : B * A * B = B)
    (h₃ : (A * B).transpose = A * B) (h₄ : (B * A).transpose = B * A) :
    B = matrixMoorePenrose A := by
  have hh₃ : (A * B).IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h₃
  have hh₄ : (B * A).IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h₄
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_matrixMoorePenrose]
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ hh₃ hh₄)

/-- For a compact SVD with orthonormal singular-vector columns and non-zero singular values,
`gabrielGenInv D` coincides with `matrixMoorePenrose D.eval`. -/
theorem gabrielGenInv_eq_matrixMoorePenrose {n₁ p₁ r : ℕ} (D : Matrix.CompactSVD n₁ p₁ r)
    (hU : D.U.IsOrthonormalCols) (hV : D.V.IsOrthonormalCols) (hs : ∀ k : Fin r, D.s k ≠ 0) :
    gabrielGenInv D = matrixMoorePenrose D.eval := by
  have hU' : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hV' : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hds₁ : Matrix.diagonal D.s * Matrix.diagonal (fun k ↦ 1 / D.s k) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with k; exact mul_one_div_cancel (hs k)
  have hds₂ : Matrix.diagonal (fun k ↦ 1 / D.s k) * Matrix.diagonal D.s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with k; exact one_div_mul_cancel (hs k)
  have hAB : D.eval * gabrielGenInv D = D.U * D.Uᵀ := by
    rw [Matrix.CompactSVD.eval_def, gabrielGenInv_eq_mul_diagonal]
    calc
      D.U * Matrix.diagonal D.s * D.Vᵀ * (D.V * Matrix.diagonal (fun k ↦ 1 / D.s k) * D.Uᵀ)
          = D.U * (Matrix.diagonal D.s * (D.Vᵀ * D.V) *
              Matrix.diagonal (fun k ↦ 1 / D.s k)) * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * D.Uᵀ := by rw [hV', Matrix.mul_one, hds₁, Matrix.mul_one]
  have hBA : gabrielGenInv D * D.eval = D.V * D.Vᵀ := by
    rw [Matrix.CompactSVD.eval_def, gabrielGenInv_eq_mul_diagonal]
    calc
      D.V * Matrix.diagonal (fun k ↦ 1 / D.s k) * D.Uᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ)
          = D.V * (Matrix.diagonal (fun k ↦ 1 / D.s k) * (D.Uᵀ * D.U) *
              Matrix.diagonal D.s) * D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by rw [hU', Matrix.mul_one, hds₂, Matrix.mul_one]
  refine eq_matrixMoorePenrose_of_penrose ?_ ?_ ?_ ?_
  · rw [hAB, Matrix.CompactSVD.eval_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Uᵀ, hU', Matrix.one_mul]
  · rw [hBA, gabrielGenInv_eq_mul_diagonal]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Vᵀ, hV', Matrix.one_mul]
  · rw [hAB, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hBA, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Concrete $2 \times 2$ rank-$1$ SVD counterexample refuting the displayed formula
`gabrielGenInvDisplay` (`arXiv:2510.19583v1`, line 133): `gabrielGenInv D = matrixMoorePenrose
D.eval`, whereas `gabrielGenInvDisplay D ≠ matrixMoorePenrose D.eval`. -/
theorem gabrielGenInvDisplay_ne_matrixMoorePenrose_two :
    ∃ D : Matrix.CompactSVD 2 2 1,
      D.IsCompactSVD D.eval ∧ (∀ k : Fin 1, D.s k ≠ 0) ∧
      gabrielGenInv D = matrixMoorePenrose D.eval ∧
      gabrielGenInvDisplay D ≠ matrixMoorePenrose D.eval := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 1 then 1 else 0
  let D : Matrix.CompactSVD 2 2 1 := ⟨U, fun _ ↦ 1, V⟩
  have hU : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    simp [D, U, Matrix.mul_apply]
  have hV : D.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    simp [D, V, Matrix.mul_apply]
  have hs : ∀ k : Fin 1, D.s k ≠ 0 := fun _ ↦ one_ne_zero
  have hmp := gabrielGenInv_eq_matrixMoorePenrose D hU hV hs
  refine ⟨D, ⟨hU, hV, fun _ ↦ zero_le_one, rfl⟩, hs, hmp, ?_⟩
  rw [← hmp]
  intro heq
  have h01 := congr_fun (congr_fun heq 0) 1
  simp [D, U, V] at h01

/-- Block low-rank matrix completion estimator
$\widehat{\mathbf{X}}_{22} = \widehat{\mathbf{L}}_{\alpha, 21}^{(\widehat{r})}
(\widehat{\mathbf{L}}_{\alpha, 11}^{(\widehat{r})})^+
\widehat{\mathbf{L}}_{\alpha, 12}^{(\widehat{r})}$. -/
noncomputable def imputedBlock22 {n₁ n₂ p₁ p₂ : ℕ}
    (L21 : Matrix (Fin n₂) (Fin p₁) ℝ) (L11 : Matrix (Fin n₁) (Fin p₁) ℝ)
    (L12 : Matrix (Fin n₁) (Fin p₂) ℝ) : Matrix (Fin n₂) (Fin p₂) ℝ :=
  L21 * matrixMoorePenrose L11 * L12

theorem imputedBlock22_def {n₁ n₂ p₁ p₂ : ℕ}
    (L21 : Matrix (Fin n₂) (Fin p₁) ℝ) (L11 : Matrix (Fin n₁) (Fin p₁) ℝ)
    (L12 : Matrix (Fin n₁) (Fin p₂) ℝ) :
    imputedBlock22 L21 L11 L12 = L21 * matrixMoorePenrose L11 * L12 := by rfl

/-- Exact low-rank block completion recovery: if $\mathbf{L}_{21} = \mathbf{C} \mathbf{L}_{11}$ and
$\mathbf{L}_{12} = \mathbf{L}_{11} \mathbf{R}$, then
`imputedBlock22 L21 L11 L12 = C * L11 * R`. -/
theorem imputedBlock22_eq_of_factor {n₁ n₂ p₁ p₂ : ℕ}
    {L21 : Matrix (Fin n₂) (Fin p₁) ℝ} {L11 : Matrix (Fin n₁) (Fin p₁) ℝ}
    {L12 : Matrix (Fin n₁) (Fin p₂) ℝ}
    {C : Matrix (Fin n₂) (Fin n₁) ℝ} {R : Matrix (Fin p₁) (Fin p₂) ℝ}
    (h21 : L21 = C * L11) (h12 : L12 = L11 * R) :
    imputedBlock22 L21 L11 L12 = C * L11 * R := by
  calc
    imputedBlock22 L21 L11 L12
        = C * (L11 * matrixMoorePenrose L11 * L11) * R := by
          rw [imputedBlock22_def, h21, h12]; simp only [Matrix.mul_assoc]
    _ = C * L11 * R := by rw [mul_matrixMoorePenrose_mul]

/-- Location-scale normalization $Z_{ij} = (X_{ij} - \mu_i) / \sigma_i$. -/
noncomputable def columnNormalize {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (μ σ : Fin n → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (X i j - μ i) / σ i

@[simp]
theorem columnNormalize_apply {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (μ σ : Fin n → ℝ) (i : Fin n) (j : Fin p) :
    columnNormalize X μ σ i j = (X i j - μ i) / σ i := by rfl

/-- Inverse location-scale rescaling $X_{ij} = \sigma_i Z_{ij} + \mu_i$. -/
def columnRescale {n p : ℕ}
    (Z : Matrix (Fin n) (Fin p) ℝ) (μ σ : Fin n → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ σ i * Z i j + μ i

@[simp]
theorem columnRescale_apply {n p : ℕ}
    (Z : Matrix (Fin n) (Fin p) ℝ) (μ σ : Fin n → ℝ) (i : Fin n) (j : Fin p) :
    columnRescale Z μ σ i j = σ i * Z i j + μ i := by rfl

/-- Rescaling a normalized matrix recovers $\mathbf{X}$ whenever every $\sigma_i \ne 0$. -/
@[simp]
theorem columnRescale_columnNormalize {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (μ σ : Fin n → ℝ) (hσ : ∀ i : Fin n, σ i ≠ 0) :
    columnRescale (columnNormalize X μ σ) μ σ = X := by
  ext i j; simp only [columnRescale_apply, columnNormalize_apply]
  rw [mul_div_cancel₀ _ (hσ i), sub_add_cancel]

/-- Relative root mean squared error $\frac{\|\mathbf{X}_{22} - \widehat{\mathbf{X}}_{22}\|_F^2}
{\|\mathbf{X}_{22}\|_F^2}$ using the canonical Frobenius norm `‖·‖`. -/
noncomputable def relativeRmse {n₂ p₂ : ℕ} (X22 Xhat22 : Matrix (Fin n₂) (Fin p₂) ℝ) : ℝ :=
  ‖X22 - Xhat22‖ ^ 2 / ‖X22‖ ^ 2

theorem relativeRmse_def {n₂ p₂ : ℕ} (X22 Xhat22 : Matrix (Fin n₂) (Fin p₂) ℝ) :
    relativeRmse X22 Xhat22 = ‖X22 - Xhat22‖ ^ 2 / ‖X22‖ ^ 2 := by rfl

/-- `relativeRmse` is non-negative. -/
@[simp]
theorem relativeRmse_nonneg {n₂ p₂ : ℕ} (X22 Xhat22 : Matrix (Fin n₂) (Fin p₂) ℝ) :
    0 ≤ relativeRmse X22 Xhat22 := by
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact reconstruction yields zero relative RMSE. -/
@[simp]
theorem relativeRmse_self {n₂ p₂ : ℕ} (X22 : Matrix (Fin n₂) (Fin p₂) ℝ) :
    relativeRmse X22 X22 = 0 := by
  simp [relativeRmse]

/-- For $\mathbf{X}_{22} \ne 0$, `relativeRmse X22 Xhat22 = 0` iff `Xhat22 = X22`. -/
theorem relativeRmse_eq_zero_iff {n₂ p₂ : ℕ}
    {X22 Xhat22 : Matrix (Fin n₂) (Fin p₂) ℝ} (hX : X22 ≠ 0) :
    relativeRmse X22 Xhat22 = 0 ↔ Xhat22 = X22 := by
  have hdenom : ‖X22‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hX)
  rw [relativeRmse_def, div_eq_zero_iff, or_iff_left hdenom, sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm]

/-- `relativeRmse` is invariant under non-zero common scalar rescaling. -/
theorem relativeRmse_smul {n₂ p₂ : ℕ} {c : ℝ} (hc : c ≠ 0)
    (X22 Xhat22 : Matrix (Fin n₂) (Fin p₂) ℝ) :
    relativeRmse (c • X22) (c • Xhat22) = relativeRmse X22 Xhat22 := by
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [relativeRmse_def, ← smul_sub, norm_smul, norm_smul, mul_pow, mul_pow,
    mul_div_mul_left _ _ hc2, ← relativeRmse_def]

end Papers.arxiv_2510_19583
