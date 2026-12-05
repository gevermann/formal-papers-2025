

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sydney Vernon, Eviatar Bach, Oliver R. A.
   Dunbar, "Nesterov Acceleration for Ensemble Kalman Inversion and Variants", arXiv:2501.08779v2,
   https://arxiv.org/abs/2501.08779v2, DOI: https://doi.org/10.1016/j.jcp.2025.114063. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08779.DiscreteEKIAndSubspace
public import Papers.arxiv_2501_08779.MomentumSchedules
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Ensemble Transform Kalman Inversion and Nesterov Acceleration

This module formalizes Ensemble Transform Kalman Inversion (ETKI) and Nesterov-accelerated ETKI in
ensemble space, proving positive definiteness and symmetric square-root structure of the transform
matrix $\Omega(u)$, zero-sum centering and all-ones eigenvector preservation, exact
Sherman–Morrison–Woodbury equivalence of the ETKI update with the Kalman posterior mean and
unbiased sample covariance updates, affine and linear subspace invariance under arbitrary momentum
schedules, and fixed-point consistency.

## Main declarations

* `Papers.arxiv_2501_08779.onesVec`, `Papers.arxiv_2501_08779.etkiParamAnomaly`,
  `Papers.arxiv_2501_08779.etkiObsAnomaly`, `Papers.arxiv_2501_08779.sampleCrossCov`,
  `Papers.arxiv_2501_08779.sampleObsCov`, `Papers.arxiv_2501_08779.sampleParamCov`:
  all-ones vector, $(N - 1)^{-1/2}$-scaled anomaly matrices $\Delta u$ and $\Delta \mathcal{G}(u)$,
  unbiased $(N - 1)^{-1}$ sample covariances, and Bessel-correction scaling identities against
  `Papers.arxiv_2501_08779.empCrossCov`, `Papers.arxiv_2501_08779.empObsCov`, and
  `Papers.arxiv_2501_08779.empParamCov`.
* `Papers.arxiv_2501_08779.etkiOmega`, `Papers.arxiv_2501_08779.posDef_one_add_etkiObsAnomaly`,
  `Papers.arxiv_2501_08779.isUnit_one_add_etkiObsAnomaly`,
  `Papers.arxiv_2501_08779.posDef_etkiOmega`, `Papers.arxiv_2501_08779.etkiOmega_eq_one_sub`,
  `Papers.arxiv_2501_08779.etkiOmega_mul_transpose_etkiObsAnomaly_mul_inv`: transform matrix
  $\Omega(u) = (I + \Delta \mathcal{G}(u)^\top \Gamma^{-1} \Delta \mathcal{G}(u))^{-1}$, strict
  positive definiteness, invertibility, and Sherman–Morrison–Woodbury push-through identities.
* `Papers.arxiv_2501_08779.posSemidef_sqrt_etkiOmega`,
  `Papers.arxiv_2501_08779.isSymm_sqrt_etkiOmega`,
  `Papers.arxiv_2501_08779.sqrt_etkiOmega_mul_self`,
  `Papers.arxiv_2501_08779.posDef_sqrt_etkiOmega`: symmetric positive-definite square root
  `CFC.sqrt (etkiOmega G Γ u)`.
* `Papers.arxiv_2501_08779.etkiParamAnomaly_mulVec_ones`,
  `Papers.arxiv_2501_08779.etkiObsAnomaly_mulVec_ones`,
  `Papers.arxiv_2501_08779.etkiOmega_mulVec_ones`,
  `Papers.arxiv_2501_08779.sqrt_etkiOmega_mulVec_ones`: zero-sum centering of anomalies and
  preservation of the all-ones eigenvector $\mathbf{1}$.
* `Papers.arxiv_2501_08779.etkiWeight`, `Papers.arxiv_2501_08779.etkiIncrement`,
  `Papers.arxiv_2501_08779.etkiStep`, `Papers.arxiv_2501_08779.etkiTrajectory`,
  `Papers.arxiv_2501_08779.ensembleMean_etkiStep`,
  `Papers.arxiv_2501_08779.etkiParamAnomaly_etkiStep`,
  `Papers.arxiv_2501_08779.sampleParamCov_etkiStep`: innovation weight vector $w(u)$, centered
  increment, single-step ETKI map, anomaly transform equation
  $\Delta u_{\mathrm{new}} = \Delta u \sqrt{\Omega(u)}$, and exact Kalman posterior mean and sample
  parameter covariance update formulas.
* `Papers.arxiv_2501_08779.nesterovEtkiSeq`, `Papers.arxiv_2501_08779.nesterovEtkiNudged`,
  `Papers.arxiv_2501_08779.nesterovEtkiAlgorithm`,
  `Papers.arxiv_2501_08779.nesterovEtkiSeq_zero_momentum`,
  `Papers.arxiv_2501_08779.nesterovEtkiSeq_mem_affineSpan`,
  `Papers.arxiv_2501_08779.nesterovEtkiSeq_mem_span`: Nesterov-accelerated ETKI under arbitrary
  momentum schedules, specialization to `Papers.arxiv_2501_08779.originalMomentum`, zero-momentum
  reduction, and affine/linear subspace invariance.
* `Papers.arxiv_2501_08779.etkiStep_eq_self_of_forall_obs_eq`,
  `Papers.arxiv_2501_08779.etkiStep_const_of_exact_obs`,
  `Papers.arxiv_2501_08779.alg2_doubled_mean_discrepancy`,
  `Papers.arxiv_2501_08779.alg2_doubled_mean_affineSpan_discrepancy`,
  `Papers.arxiv_2501_08779.etki_fin3_fin2_nondegenerate_witness`: exact-observation fixed points,
  doubled-mean discrepancy witnesses, and non-degenerate multi-particle domain witness.

## Source correspondence

Read against `Revised_Manuscript.tex` (`arXiv:2501.08779v2`):

* Section 1.2, line 229 and Appendix C, lines 542–564 (`\label{sec:uki_etki}`,
  `\label{alg:nest-etki}`): `Papers.arxiv_2501_08779.etkiParamAnomaly`,
  `Papers.arxiv_2501_08779.etkiObsAnomaly`, `Papers.arxiv_2501_08779.sampleCrossCov`,
  `Papers.arxiv_2501_08779.sampleObsCov`, `Papers.arxiv_2501_08779.sampleParamCov`,
  `Papers.arxiv_2501_08779.etkiOmega`, `Papers.arxiv_2501_08779.posDef_one_add_etkiObsAnomaly`,
  `Papers.arxiv_2501_08779.isUnit_one_add_etkiObsAnomaly`,
  `Papers.arxiv_2501_08779.posDef_etkiOmega`, `Papers.arxiv_2501_08779.isSymm_sqrt_etkiOmega`,
  `Papers.arxiv_2501_08779.sqrt_etkiOmega_mul_self`,
  `Papers.arxiv_2501_08779.posDef_sqrt_etkiOmega`, `Papers.arxiv_2501_08779.etkiWeight`,
  `Papers.arxiv_2501_08779.etkiIncrement`, `Papers.arxiv_2501_08779.etkiStep`,
  `Papers.arxiv_2501_08779.etkiParamAnomaly_mulVec_ones`,
  `Papers.arxiv_2501_08779.etkiObsAnomaly_mulVec_ones`,
  `Papers.arxiv_2501_08779.etkiOmega_mulVec_ones`,
  `Papers.arxiv_2501_08779.sqrt_etkiOmega_mulVec_ones`,
  `Papers.arxiv_2501_08779.ensembleMean_etkiStep`,
  `Papers.arxiv_2501_08779.etkiParamAnomaly_etkiStep`,
  `Papers.arxiv_2501_08779.sampleParamCov_etkiStep`.
* Appendix C, lines 566–578 (`\label{alg:nest-etki}`):
  `Papers.arxiv_2501_08779.nesterovEtkiSeq`, `Papers.arxiv_2501_08779.nesterovEtkiNudged`,
  `Papers.arxiv_2501_08779.nesterovEtkiAlgorithm`,
  `Papers.arxiv_2501_08779.nesterovEtkiSeq_zero_momentum`,
  `Papers.arxiv_2501_08779.nesterovEtkiSeq_mem_affineSpan`,
  `Papers.arxiv_2501_08779.nesterovEtkiSeq_mem_span`,
  `Papers.arxiv_2501_08779.etkiStep_const_of_exact_obs`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_08779

/-! ### 1. Scaled anomaly matrices and unbiased sample covariances -/

section AnomaliesAndSampleCov

/-- Ensemble-space all-ones vector $\mathbf{1} = (1, \dots, 1)^\top \in \mathbb{R}^\iota$. -/
def onesVec {ι : Type*} : ι → ℝ := fun _ ↦ 1

/-- Defining formula for `Optimization.onesVec`. -/
theorem onesVec_def {ι : Type*} : onesVec (ι := ι) = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem onesVec_apply {ι : Type*} (n : ι) : onesVec n = 1 := rfl

private lemma posSemidef_mul_transpose_self {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    (A * Aᵀ).PosSemidef := by
  have hherm : (A * Aᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, transpose_transpose]
  refine ⟨hherm, fun x ↦ ?_⟩
  have hrew : (x.sum fun m₁ x₁ ↦ x.sum fun m₂ x₂ ↦ star x₁ * (A * Aᵀ) m₁ m₂ * x₂) =
      ∑ r : n, (∑ m₁ ∈ x.support, x m₁ * A m₁ r) ^ 2 := by
    change (∑ m₁ ∈ x.support, ∑ m₂ ∈ x.support,
        star (x m₁) * (∑ r : n, A m₁ r * A m₂ r) * x m₂) =
      ∑ r : n, (∑ m₁ ∈ x.support, x m₁ * A m₁ r) ^ 2
    have hsq : ∀ r : n, (∑ m₁ ∈ x.support, x m₁ * A m₁ r) ^ 2 =
        ∑ m₁ ∈ x.support, ∑ m₂ ∈ x.support, x m₁ * (A m₁ r * A m₂ r) * x m₂ := fun r ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m₂ _ ↦ by ring
    simp_rw [star_trivial, hsq]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext m₁; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrew]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

variable {ι d k : Type*} [Fintype ι]

/-- Scaled parameter anomaly matrix $\Delta u \in \mathbb{R}^{d \times \iota}$ with columns
$\mathrm{col}_n(\Delta u) = \frac{1}{\sqrt{N - 1}}(u^{(n)} - \overline{u})$. -/
def etkiParamAnomaly (u : ι → EuclideanSpace ℝ d) : Matrix d ι ℝ :=
  fun i n ↦ (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ * (u n i - ensembleMean u i)

/-- Defining formula for `Optimization.etkiParamAnomaly`. -/
theorem etkiParamAnomaly_def (u : ι → EuclideanSpace ℝ d) :
    etkiParamAnomaly u =
      fun i n ↦ (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ * (u n i - ensembleMean u i) := rfl

@[simp, grind =]
theorem etkiParamAnomaly_apply (u : ι → EuclideanSpace ℝ d) (i : d) (n : ι) :
    etkiParamAnomaly u i n =
      (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ * (u n i - ensembleMean u i) := rfl

/-- Column `n` of `Optimization.etkiParamAnomaly` equals
`(√(N - 1))⁻¹ • (u n - ensembleMean u)`. -/
theorem etkiParamAnomaly_col (u : ι → EuclideanSpace ℝ d) (n : ι) :
    WithLp.toLp 2 ((etkiParamAnomaly u).col n) =
      (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ • (u n - ensembleMean u) := by
  ext i; simp [Matrix.col_apply]

@[simp]
theorem etkiParamAnomaly_const [Nonempty ι] (x : EuclideanSpace ℝ d) :
    etkiParamAnomaly (fun _ : ι ↦ x) = 0 := by
  ext i n; rw [etkiParamAnomaly_apply, ensembleMean_const, sub_self, mul_zero, Matrix.zero_apply]

/-- Action of `(etkiParamAnomaly u).toEuclideanLin` as a linear combination of centered particle
deviations `u n - ensembleMean u`. -/
theorem toEuclideanLin_etkiParamAnomaly [DecidableEq ι]
    (u : ι → EuclideanSpace ℝ d) (v : EuclideanSpace ℝ ι) :
    (etkiParamAnomaly u).toEuclideanLin v =
      (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ • ∑ n, v n • (u n - ensembleMean u) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    etkiParamAnomaly_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Zero-sum centering of `Optimization.etkiParamAnomaly`: `etkiParamAnomaly u *ᵥ onesVec = 0`. -/
theorem etkiParamAnomaly_mulVec_ones (u : ι → EuclideanSpace ℝ d) :
    etkiParamAnomaly u *ᵥ onesVec = 0 := by
  ext i
  have hsum : ∑ n, (u n i - ensembleMean u i) = 0 := by
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, WithLp.ofLp_zero,
      Pi.zero_apply] using congr_fun (congr_arg WithLp.ofLp (sum_sub_ensembleMean u)) i
  simp only [Matrix.mulVec, dotProduct, etkiParamAnomaly_apply, onesVec_apply, mul_one,
    Pi.zero_apply, ← Finset.mul_sum, hsum, mul_zero]

/-- Scaled observation anomaly matrix $\Delta \mathcal{G}(u) \in \mathbb{R}^{k \times \iota}$ with
columns $\mathrm{col}_n(\Delta \mathcal{G}(u)) =
\frac{1}{\sqrt{N - 1}}(\mathcal{G}(u^{(n)}) - \overline{\mathcal{G}}(u))$. -/
def etkiObsAnomaly (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) : Matrix k ι ℝ :=
  fun m n ↦ (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ * (G (u n) m - ensembleObsMean G u m)

/-- Defining formula for `Optimization.etkiObsAnomaly`. -/
theorem etkiObsAnomaly_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) :
    etkiObsAnomaly G u =
      fun m n ↦ (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ *
        (G (u n) m - ensembleObsMean G u m) := rfl

@[simp, grind =]
theorem etkiObsAnomaly_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) (m : k) (n : ι) :
    etkiObsAnomaly G u m n =
      (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ * (G (u n) m - ensembleObsMean G u m) := rfl

/-- `Optimization.etkiObsAnomaly G u` coincides with `Optimization.etkiParamAnomaly (G ∘ u)`. -/
theorem etkiObsAnomaly_eq_etkiParamAnomaly_comp
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    etkiObsAnomaly G u = etkiParamAnomaly (G ∘ u) := by
  ext m n; rw [etkiObsAnomaly_apply, etkiParamAnomaly_apply, ensembleObsMean_eq_ensembleMean_comp]
  rfl

@[simp]
theorem etkiObsAnomaly_id (u : ι → EuclideanSpace ℝ d) :
    etkiObsAnomaly id u = etkiParamAnomaly u := by
  rw [etkiObsAnomaly_eq_etkiParamAnomaly_comp]; rfl

/-- Column `n` of `Optimization.etkiObsAnomaly` equals
`(√(N - 1))⁻¹ • (G (u n) - ensembleObsMean G u)`. -/
theorem etkiObsAnomaly_col (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) (n : ι) :
    WithLp.toLp 2 ((etkiObsAnomaly G u).col n) =
      (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ • (G (u n) - ensembleObsMean G u) := by
  rw [etkiObsAnomaly_eq_etkiParamAnomaly_comp, etkiParamAnomaly_col,
    ensembleObsMean_eq_ensembleMean_comp]; rfl

@[simp]
theorem etkiObsAnomaly_const [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (x : EuclideanSpace ℝ d) :
    etkiObsAnomaly G (fun _ : ι ↦ x) = 0 := by
  rw [etkiObsAnomaly_eq_etkiParamAnomaly_comp]; exact etkiParamAnomaly_const (G x)

/-- Zero-sum centering of `Optimization.etkiObsAnomaly`: `etkiObsAnomaly G u *ᵥ onesVec = 0`. -/
theorem etkiObsAnomaly_mulVec_ones
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    etkiObsAnomaly G u *ᵥ onesVec = 0 := by
  rw [etkiObsAnomaly_eq_etkiParamAnomaly_comp]; exact etkiParamAnomaly_mulVec_ones (G ∘ u)

/-- Unbiased $(N - 1)^{-1}$ sample parameter-observation cross-covariance matrix
$\widehat{C}^{u\mathcal{G}} = \Delta u \, \Delta \mathcal{G}(u)^\top$. -/
def sampleCrossCov (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) : Matrix d k ℝ :=
  etkiParamAnomaly u * (etkiObsAnomaly G u)ᵀ

/-- Defining formula for `Optimization.sampleCrossCov`. -/
theorem sampleCrossCov_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) :
    sampleCrossCov G u = etkiParamAnomaly u * (etkiObsAnomaly G u)ᵀ := rfl

@[simp, grind =]
theorem sampleCrossCov_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) (i : d) (m : k) :
    sampleCrossCov G u i m = ∑ n, etkiParamAnomaly u i n * etkiObsAnomaly G u m n := by
  simp [sampleCrossCov, Matrix.mul_apply]

/-- For `1 < Fintype.card ι`, `Optimization.sampleCrossCov` equals the $(N - 1)^{-1}$-normalized
sum of centered parameter-observation outer products. -/
theorem sampleCrossCov_apply_of_one_lt_card (hN : 1 < Fintype.card ι)
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (i : d) (m : k) :
    sampleCrossCov G u i m = ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ n, (u n i - ensembleMean u i) * (G (u n) m - ensembleObsMean G u m) := by
  have h1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr hN
  have hsq : (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ *
      (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ = ((Fintype.card ι : ℝ) - 1)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by linarith)]
  rw [sampleCrossCov_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [etkiParamAnomaly_apply, etkiObsAnomaly_apply, ← hsq]; ring

/-- Exact Bessel-correction relation between `Optimization.sampleCrossCov` and
`Optimization.empCrossCov` for `1 < Fintype.card ι`. -/
theorem sampleCrossCov_eq_smul_empCrossCov (hN : 1 < Fintype.card ι)
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    sampleCrossCov G u =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • empCrossCov G u := by
  have h1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr hN
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  ext i m
  rw [sampleCrossCov_apply_of_one_lt_card hN, Matrix.smul_apply, smul_eq_mul, empCrossCov_apply,
    div_eq_mul_inv, mul_comm (Fintype.card ι : ℝ), mul_assoc, ← mul_assoc (Fintype.card ι : ℝ),
    mul_inv_cancel₀ hcard_ne, one_mul]

/-- Unbiased $(N - 1)^{-1}$ sample observation covariance matrix
$\widehat{C}^{\mathcal{G}\mathcal{G}} = \Delta \mathcal{G}(u) \, \Delta \mathcal{G}(u)^\top$. -/
def sampleObsCov (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) : Matrix k k ℝ :=
  etkiObsAnomaly G u * (etkiObsAnomaly G u)ᵀ

/-- Defining formula for `Optimization.sampleObsCov`. -/
theorem sampleObsCov_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) :
    sampleObsCov G u = etkiObsAnomaly G u * (etkiObsAnomaly G u)ᵀ := rfl

@[simp, grind =]
theorem sampleObsCov_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) (m₁ m₂ : k) :
    sampleObsCov G u m₁ m₂ = ∑ n, etkiObsAnomaly G u m₁ n * etkiObsAnomaly G u m₂ n := by
  simp [sampleObsCov, Matrix.mul_apply]

/-- `Optimization.sampleObsCov G u` coincides with `Optimization.sampleCrossCov id (G ∘ u)`. -/
theorem sampleObsCov_eq_sampleCrossCov_comp
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    sampleObsCov G u = sampleCrossCov id (G ∘ u) := by
  rw [sampleObsCov_def, sampleCrossCov_def, etkiObsAnomaly_id,
    etkiObsAnomaly_eq_etkiParamAnomaly_comp]

/-- For `1 < Fintype.card ι`, `Optimization.sampleObsCov` equals the $(N - 1)^{-1}$-normalized sum
of centered observation outer products. -/
theorem sampleObsCov_apply_of_one_lt_card (hN : 1 < Fintype.card ι)
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (m₁ m₂ : k) :
    sampleObsCov G u m₁ m₂ = ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ n, (G (u n) m₁ - ensembleObsMean G u m₁) * (G (u n) m₂ - ensembleObsMean G u m₂) := by
  rw [sampleObsCov_eq_sampleCrossCov_comp, sampleCrossCov_apply_of_one_lt_card hN]
  simp only [Function.comp_apply, id_eq, Function.id_comp, ensembleObsMean_eq_ensembleMean_comp]

/-- Exact Bessel-correction relation between `Optimization.sampleObsCov` and
`Optimization.empObsCov` for `1 < Fintype.card ι`. -/
theorem sampleObsCov_eq_smul_empObsCov (hN : 1 < Fintype.card ι)
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    sampleObsCov G u =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • empObsCov G u := by
  rw [sampleObsCov_eq_sampleCrossCov_comp, sampleCrossCov_eq_smul_empCrossCov hN,
    empObsCov_eq_empCrossCov_comp]

/-- `Optimization.sampleObsCov` is symmetric. -/
theorem isSymm_sampleObsCov (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) : (sampleObsCov G u).IsSymm := by
  rw [Matrix.IsSymm, sampleObsCov_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `Optimization.sampleObsCov` is positive semidefinite. -/
theorem posSemidef_sampleObsCov (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) : (sampleObsCov G u).PosSemidef :=
  posSemidef_mul_transpose_self (etkiObsAnomaly G u)

/-- For positive-definite `Γ`, `Γ + sampleObsCov G u` is positive definite. -/
theorem posDef_add_sampleObsCov (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (u : ι → EuclideanSpace ℝ d) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) :
    (Γ + sampleObsCov G u).PosDef :=
  hΓ.add_posSemidef (posSemidef_sampleObsCov G u)

/-- For positive-definite `Γ`, `Γ + sampleObsCov G u` is invertible. -/
theorem isUnit_add_sampleObsCov [Fintype k] [DecidableEq k]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) : IsUnit (Γ + sampleObsCov G u) :=
  (posDef_add_sampleObsCov G u hΓ).isUnit

/-- Unbiased $(N - 1)^{-1}$ sample parameter covariance matrix
$\widehat{C}^{uu} = \Delta u \, \Delta u^\top$. -/
def sampleParamCov (u : ι → EuclideanSpace ℝ d) : Matrix d d ℝ :=
  etkiParamAnomaly u * (etkiParamAnomaly u)ᵀ

/-- Defining formula for `Optimization.sampleParamCov`. -/
theorem sampleParamCov_def (u : ι → EuclideanSpace ℝ d) :
    sampleParamCov u = etkiParamAnomaly u * (etkiParamAnomaly u)ᵀ := rfl

@[simp, grind =]
theorem sampleParamCov_apply (u : ι → EuclideanSpace ℝ d) (i₁ i₂ : d) :
    sampleParamCov u i₁ i₂ = ∑ n, etkiParamAnomaly u i₁ n * etkiParamAnomaly u i₂ n := by
  simp [sampleParamCov, Matrix.mul_apply]

/-- `Optimization.sampleParamCov u` coincides with `Optimization.sampleObsCov id u`. -/
theorem sampleParamCov_eq_sampleObsCov_id (u : ι → EuclideanSpace ℝ d) :
    sampleParamCov u = sampleObsCov id u := by
  rw [sampleParamCov_def, sampleObsCov_def, etkiObsAnomaly_id]

/-- `Optimization.sampleParamCov u` coincides with `Optimization.sampleCrossCov id u`. -/
theorem sampleParamCov_eq_sampleCrossCov_id (u : ι → EuclideanSpace ℝ d) :
    sampleParamCov u = sampleCrossCov id u := by
  rw [sampleParamCov_def, sampleCrossCov_def, etkiObsAnomaly_id]

/-- For `1 < Fintype.card ι`, `Optimization.sampleParamCov` equals the $(N - 1)^{-1}$-normalized
sum of centered parameter outer products. -/
theorem sampleParamCov_apply_of_one_lt_card (hN : 1 < Fintype.card ι)
    (u : ι → EuclideanSpace ℝ d) (i₁ i₂ : d) :
    sampleParamCov u i₁ i₂ = ((Fintype.card ι : ℝ) - 1)⁻¹ *
      ∑ n, (u n i₁ - ensembleMean u i₁) * (u n i₂ - ensembleMean u i₂) := by
  rw [sampleParamCov_eq_sampleCrossCov_id, sampleCrossCov_apply_of_one_lt_card hN]
  simp only [id_eq, ensembleObsMean_id]

/-- Exact Bessel-correction relation between `Optimization.sampleParamCov` and
`Optimization.empParamCov` for `1 < Fintype.card ι`. -/
theorem sampleParamCov_eq_smul_empParamCov (hN : 1 < Fintype.card ι)
    (u : ι → EuclideanSpace ℝ d) :
    sampleParamCov u =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) • empParamCov u := by
  rw [sampleParamCov_eq_sampleCrossCov_id, sampleCrossCov_eq_smul_empCrossCov hN, empParamCov_def]

/-- `Optimization.sampleParamCov` is symmetric. -/
theorem isSymm_sampleParamCov (u : ι → EuclideanSpace ℝ d) : (sampleParamCov u).IsSymm := by
  rw [sampleParamCov_eq_sampleObsCov_id]; exact isSymm_sampleObsCov id u

/-- `Optimization.sampleParamCov` is positive semidefinite. -/
theorem posSemidef_sampleParamCov (u : ι → EuclideanSpace ℝ d) : (sampleParamCov u).PosSemidef :=
  posSemidef_mul_transpose_self (etkiParamAnomaly u)

end AnomaliesAndSampleCov

/-! ### 2. Ensemble transform matrix $\Omega(u)$, symmetric square root, and `1`-eigenvector -/

section TransformMatrixAndSqrt

variable {ι d k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]

/-- Ensemble transform matrix
$\Omega(u) = (I + \Delta \mathcal{G}(u)^\top \Gamma^{-1} \Delta \mathcal{G}(u))^{-1}
\in \mathbb{R}^{\iota \times \iota}$. -/
def etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (u : ι → EuclideanSpace ℝ d) : Matrix ι ι ℝ :=
  ((1 : Matrix ι ι ℝ) + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u)⁻¹

/-- Defining formula for `Optimization.etkiOmega`. -/
theorem etkiOmega_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (u : ι → EuclideanSpace ℝ d) :
    etkiOmega G Γ u =
      ((1 : Matrix ι ι ℝ) + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u)⁻¹ := rfl

@[simp, grind =]
theorem etkiOmega_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (u : ι → EuclideanSpace ℝ d) (n₁ n₂ : ι) :
    etkiOmega G Γ u n₁ n₂ =
      ((1 : Matrix ι ι ℝ) + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u)⁻¹ n₁ n₂ := rfl

@[simp]
theorem etkiOmega_const [Nonempty ι] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (x : EuclideanSpace ℝ d) :
    etkiOmega G Γ (fun _ : ι ↦ x) = 1 := by
  rw [etkiOmega_def, etkiObsAnomaly_const, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.zero_mul, add_zero, inv_one]

/-- For positive-definite `Γ`, `1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u` is strictly
positive definite. -/
theorem posDef_one_add_etkiObsAnomaly (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    ((1 : Matrix ι ι ℝ) + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosDef.one (n := ι) (R := ℝ)).add_posSemidef
    (hΓ.inv.posSemidef.conjTranspose_mul_mul_same (etkiObsAnomaly G u))

/-- For positive-definite `Γ`, `1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u` is
invertible. -/
theorem isUnit_one_add_etkiObsAnomaly (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    IsUnit ((1 : Matrix ι ι ℝ) + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u) :=
  (posDef_one_add_etkiObsAnomaly G hΓ u).isUnit

/-- For positive-definite `Γ`, `Optimization.etkiOmega G Γ u` is strictly positive definite. -/
theorem posDef_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    (etkiOmega G Γ u).PosDef := by
  rw [etkiOmega_def]; exact (posDef_one_add_etkiObsAnomaly G hΓ u).inv

/-- For positive-definite `Γ`, `Optimization.etkiOmega G Γ u` is invertible. -/
theorem isUnit_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) : IsUnit (etkiOmega G Γ u) :=
  (posDef_etkiOmega G hΓ u).isUnit

/-- For positive-definite `Γ`, `Optimization.etkiOmega G Γ u` is symmetric. -/
theorem isSymm_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    (etkiOmega G Γ u).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_etkiOmega G hΓ u).isHermitian

/-- Left inverse identity `etkiOmega G Γ u * (1 + ΔGᵀ Γ⁻¹ ΔG) = 1` for `Γ.PosDef`. -/
theorem etkiOmega_mul_one_add (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    etkiOmega G Γ u * (1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u) = 1 := by
  rw [etkiOmega_def]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_etkiObsAnomaly G hΓ u))

/-- Right inverse identity `(1 + ΔGᵀ Γ⁻¹ ΔG) * etkiOmega G Γ u = 1` for `Γ.PosDef`. -/
theorem one_add_mul_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    (1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u) * etkiOmega G Γ u = 1 := by
  rw [etkiOmega_def]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_etkiObsAnomaly G hΓ u))

/-- Dual Sherman–Morrison–Woodbury representation: for `Γ.PosDef`,
`etkiOmega G Γ u = 1 - ΔG(u)ᵀ (Γ + sampleObsCov G u)⁻¹ ΔG(u)`. -/
theorem etkiOmega_eq_one_sub (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    etkiOmega G Γ u =
      1 - (etkiObsAnomaly G u)ᵀ * (Γ + sampleObsCov G u)⁻¹ * etkiObsAnomaly G u := by
  have hcap := Matrix.woodbury_capacitance_inv_eq_sub_of_isUnit
    (A₁ := Γ) (A₂ := etkiObsAnomaly G u) (A₃ := (1 : Matrix ι ι ℝ))
    (A₄ := (etkiObsAnomaly G u)ᵀ) hΓ.isUnit isUnit_one
    (by simpa only [inv_one] using isUnit_one_add_etkiObsAnomaly G hΓ u)
  simpa only [inv_one, Matrix.one_mul, Matrix.mul_one, ← etkiOmega_def, ← sampleObsCov_def]
    using hcap

/-- Sherman–Morrison–Woodbury push-through identity
`etkiOmega G Γ u * ΔG(u)ᵀ * Γ⁻¹ = ΔG(u)ᵀ * (Γ + sampleObsCov G u)⁻¹` for `Γ.PosDef`. -/
theorem etkiOmega_mul_transpose_etkiObsAnomaly_mul_inv
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    etkiOmega G Γ u * (etkiObsAnomaly G u)ᵀ * Γ⁻¹ =
      (etkiObsAnomaly G u)ᵀ * (Γ + sampleObsCov G u)⁻¹ := by
  have hpush := Matrix.mul_woodbury_inv_eq
    (A₁ := Γ) (A₂ := etkiObsAnomaly G u) (A₃ := (1 : Matrix ι ι ℝ))
    (A₄ := (etkiObsAnomaly G u)ᵀ) hΓ.isUnit isUnit_one
    (by simpa only [inv_one] using isUnit_one_add_etkiObsAnomaly G hΓ u)
  simpa only [inv_one, Matrix.one_mul, Matrix.mul_one, ← etkiOmega_def, ← sampleObsCov_def]
    using hpush.symm

/-- `CFC.sqrt (etkiOmega G Γ u)` is positive semidefinite. -/
theorem posSemidef_sqrt_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (u : ι → EuclideanSpace ℝ d) :
    (CFC.sqrt (etkiOmega G Γ u)).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (etkiOmega G Γ u))

/-- `CFC.sqrt (etkiOmega G Γ u)` is a symmetric real matrix. -/
theorem isSymm_sqrt_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (u : ι → EuclideanSpace ℝ d) :
    (CFC.sqrt (etkiOmega G Γ u)).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_sqrt_etkiOmega G Γ u).isHermitian

/-- For positive-definite `Γ`, `CFC.sqrt (etkiOmega G Γ u) * CFC.sqrt (etkiOmega G Γ u) =
etkiOmega G Γ u`. -/
theorem sqrt_etkiOmega_mul_self (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    CFC.sqrt (etkiOmega G Γ u) * CFC.sqrt (etkiOmega G Γ u) = etkiOmega G Γ u :=
  CFC.sqrt_mul_sqrt_self (etkiOmega G Γ u) (posDef_etkiOmega G hΓ u).posSemidef.nonneg

/-- For positive-definite `Γ`, `CFC.sqrt (etkiOmega G Γ u) * (CFC.sqrt (etkiOmega G Γ u))ᵀ =
etkiOmega G Γ u`. -/
theorem sqrt_etkiOmega_mul_transpose_self (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    CFC.sqrt (etkiOmega G Γ u) * (CFC.sqrt (etkiOmega G Γ u))ᵀ = etkiOmega G Γ u := by
  rw [(isSymm_sqrt_etkiOmega G Γ u).eq, sqrt_etkiOmega_mul_self G hΓ u]

/-- For positive-definite `Γ`, `CFC.sqrt (etkiOmega G Γ u)` is strictly positive definite. -/
theorem posDef_sqrt_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    (CFC.sqrt (etkiOmega G Γ u)).PosDef :=
  (posSemidef_sqrt_etkiOmega G Γ u).posDef_iff_isUnit.mpr
    ((posDef_etkiOmega G hΓ u).isStrictlyPositive.isUnit_cfcSqrt _)

/-- For positive-definite `Γ`, `CFC.sqrt (etkiOmega G Γ u)` is invertible. -/
theorem isUnit_sqrt_etkiOmega (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    IsUnit (CFC.sqrt (etkiOmega G Γ u)) :=
  (posDef_sqrt_etkiOmega G hΓ u).isUnit

/-- On a constant ensemble, the symmetric square root of `etkiOmega` is the identity matrix. -/
theorem sqrt_etkiOmega_const [Nonempty ι] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (x : EuclideanSpace ℝ d) :
    CFC.sqrt (etkiOmega G Γ (fun _ : ι ↦ x)) = 1 := by
  rw [etkiOmega_const, CFC.sqrt_one]

/-- For positive-definite `Γ`, `onesVec` is a right `1`-eigenvector of `etkiOmega G Γ u`. -/
theorem etkiOmega_mulVec_ones (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    etkiOmega G Γ u *ᵥ onesVec = onesVec := by
  have hA : (1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u) *ᵥ onesVec = onesVec := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      etkiObsAnomaly_mulVec_ones, Matrix.mulVec_zero, add_zero]
  calc etkiOmega G Γ u *ᵥ onesVec
      = etkiOmega G Γ u *ᵥ
          ((1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u) *ᵥ onesVec) := by rw [hA]
    _ = (etkiOmega G Γ u *
          (1 + (etkiObsAnomaly G u)ᵀ * Γ⁻¹ * etkiObsAnomaly G u)) *ᵥ onesVec :=
        Matrix.mulVec_mulVec _ _ _
    _ = onesVec := by rw [etkiOmega_mul_one_add G hΓ u, Matrix.one_mulVec]

/-- For positive-definite `Γ`, `CFC.sqrt (etkiOmega G Γ u)` fixes the all-ones vector `onesVec`. -/
theorem sqrt_etkiOmega_mulVec_ones (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) :
    CFC.sqrt (etkiOmega G Γ u) *ᵥ onesVec = onesVec := by
  set R : Matrix ι ι ℝ := CFC.sqrt (etkiOmega G Γ u)
  have h1R_pos : ((1 : Matrix ι ι ℝ) + R).PosDef :=
    (Matrix.PosDef.one (n := ι) (R := ℝ)).add_posSemidef (posSemidef_sqrt_etkiOmega G Γ u)
  have hinv : ((1 : Matrix ι ι ℝ) + R)⁻¹ * ((1 : Matrix ι ι ℝ) + R) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1R_pos.isUnit)
  have hprod : ((1 : Matrix ι ι ℝ) + R) * (R - 1) = etkiOmega G Γ u - 1 := by
    have hexp : ((1 : Matrix ι ι ℝ) + R) * (R - 1) = R * R - 1 := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hexp, sqrt_etkiOmega_mul_self G hΓ u]
  have hzero : ((1 : Matrix ι ι ℝ) + R) *ᵥ ((R - 1) *ᵥ onesVec) = 0 := by
    rw [Matrix.mulVec_mulVec, hprod, Matrix.sub_mulVec, etkiOmega_mulVec_ones G hΓ u,
      Matrix.one_mulVec, sub_self]
  have hdiff : (R - 1) *ᵥ onesVec = 0 := by
    calc (R - 1) *ᵥ onesVec
        = (((1 : Matrix ι ι ℝ) + R)⁻¹ * ((1 : Matrix ι ι ℝ) + R)) *ᵥ ((R - 1) *ᵥ onesVec) := by
          rw [hinv, Matrix.one_mulVec]
      _ = ((1 : Matrix ι ι ℝ) + R)⁻¹ *ᵥ (((1 : Matrix ι ι ℝ) + R) *ᵥ ((R - 1) *ᵥ onesVec)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hdiff

/-- For positive-definite `Γ`, every row of `CFC.sqrt (etkiOmega G Γ u)` sums to `1`. -/
theorem sum_sqrt_etkiOmega_row (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (u : ι → EuclideanSpace ℝ d) (m : ι) :
    ∑ n, CFC.sqrt (etkiOmega G Γ u) m n = 1 := by
  simpa only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one] using
    congr_fun (sqrt_etkiOmega_mulVec_ones G hΓ u) m

end TransformMatrixAndSqrt

/-! ### 3. ETKI weight, increment, single-step update, and exact Kalman posterior moments -/

section EtkiStepAndMoments

variable {ι d k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]

/-- Ensemble innovation weight vector
$w(u) = \Omega(u) \Delta \mathcal{G}(u)^\top \Gamma^{-1} (y - \overline{\mathcal{G}}(u))$. -/
def etkiWeight (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) : ι → ℝ :=
  (etkiOmega G Γ u * (etkiObsAnomaly G u)ᵀ * Γ⁻¹) *ᵥ (y - ensembleObsMean G u).ofLp

/-- Defining formula for `Optimization.etkiWeight`. -/
theorem etkiWeight_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    etkiWeight G Γ y u =
      (etkiOmega G Γ u * (etkiObsAnomaly G u)ᵀ * Γ⁻¹) *ᵥ (y - ensembleObsMean G u).ofLp := rfl

@[simp, grind =]
theorem etkiWeight_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiWeight G Γ y u n =
      ((etkiOmega G Γ u * (etkiObsAnomaly G u)ᵀ * Γ⁻¹) *ᵥ
        (y - ensembleObsMean G u).ofLp) n := rfl

/-- Observation-space Woodbury form of `Optimization.etkiWeight` for `Γ.PosDef`. -/
theorem etkiWeight_eq_transpose_mul_inv (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef) (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    etkiWeight G Γ y u =
      ((etkiObsAnomaly G u)ᵀ * (Γ + sampleObsCov G u)⁻¹) *ᵥ (y - ensembleObsMean G u).ofLp := by
  rw [etkiWeight_def, etkiOmega_mul_transpose_etkiObsAnomaly_mul_inv G hΓ u]

@[simp]
theorem etkiWeight_const [Nonempty ι] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (x : EuclideanSpace ℝ d) :
    etkiWeight G Γ y (fun _ : ι ↦ x) = 0 := by
  rw [etkiWeight_def, etkiObsAnomaly_const, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.zero_mulVec]

/-- Centered ETKI particle increment
$\delta u^{(n)} = \Delta u \bigl(w(u) + \sqrt{N - 1}\,\mathrm{col}_n(\sqrt{\Omega(u)})\bigr)$. -/
def etkiIncrement (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) : ι → EuclideanSpace ℝ d :=
  fun n ↦ (etkiParamAnomaly u).toEuclideanLin
    (WithLp.toLp 2 (fun m ↦
      etkiWeight G Γ y u m +
        Real.sqrt ((Fintype.card ι : ℝ) - 1) * CFC.sqrt (etkiOmega G Γ u) m n))

/-- Defining formula for `Optimization.etkiIncrement`. -/
theorem etkiIncrement_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    etkiIncrement G Γ y u =
      fun n ↦ (etkiParamAnomaly u).toEuclideanLin
        (WithLp.toLp 2 (fun m ↦
          etkiWeight G Γ y u m +
            Real.sqrt ((Fintype.card ι : ℝ) - 1) * CFC.sqrt (etkiOmega G Γ u) m n)) := rfl

@[simp, grind =]
theorem etkiIncrement_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiIncrement G Γ y u n =
      (etkiParamAnomaly u).toEuclideanLin
        (WithLp.toLp 2 (fun m ↦
          etkiWeight G Γ y u m +
            Real.sqrt ((Fintype.card ι : ℝ) - 1) * CFC.sqrt (etkiOmega G Γ u) m n)) := rfl

/-- Decomposition of `Optimization.etkiIncrement` into particle-independent mean shift plus
centered square-root perturbation. -/
theorem etkiIncrement_eq_add (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiIncrement G Γ y u n =
      (etkiParamAnomaly u).toEuclideanLin (WithLp.toLp 2 (etkiWeight G Γ y u)) +
        Real.sqrt ((Fintype.card ι : ℝ) - 1) •
          (etkiParamAnomaly u).toEuclideanLin
            (WithLp.toLp 2 (fun m ↦ CFC.sqrt (etkiOmega G Γ u) m n)) := by
  have hsplit :
      WithLp.toLp 2 (fun m ↦ etkiWeight G Γ y u m +
          Real.sqrt ((Fintype.card ι : ℝ) - 1) * CFC.sqrt (etkiOmega G Γ u) m n) =
        WithLp.toLp 2 (etkiWeight G Γ y u) + Real.sqrt ((Fintype.card ι : ℝ) - 1) •
          WithLp.toLp 2 (fun m ↦ CFC.sqrt (etkiOmega G Γ u) m n) := by ext m; simp
  rw [etkiIncrement_apply, hsplit, map_add, map_smul]

@[simp]
theorem etkiIncrement_const [Nonempty ι] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (x : EuclideanSpace ℝ d) :
    etkiIncrement G Γ y (fun _ : ι ↦ x) = 0 := by ext n i; simp [etkiIncrement_apply]

/-- Single-step Ensemble Transform Kalman Inversion update
$u^{(n)} \mapsto \overline{u} + \delta u^{(n)}$. -/
def etkiStep (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) : ι → EuclideanSpace ℝ d :=
  fun n ↦ ensembleMean u + etkiIncrement G Γ y u n

/-- Defining formula for `Optimization.etkiStep`. -/
theorem etkiStep_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    etkiStep G Γ y u = fun n ↦ ensembleMean u + etkiIncrement G Γ y u n := rfl

@[simp, grind =]
theorem etkiStep_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiStep G Γ y u n = ensembleMean u + etkiIncrement G Γ y u n := rfl

/-- Iterated standard ETKI trajectory `u_j = (etkiStep G Γ y)^[j] u₀`. -/
def etkiTrajectory (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) : ι → EuclideanSpace ℝ d :=
  (etkiStep G Γ y)^[j] u₀

/-- Defining formula for `Optimization.etkiTrajectory`. -/
theorem etkiTrajectory_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    etkiTrajectory G Γ y u₀ j = (etkiStep G Γ y)^[j] u₀ := rfl

@[simp, grind =]
theorem etkiTrajectory_zero (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) : etkiTrajectory G Γ y u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem etkiTrajectory_succ (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    etkiTrajectory G Γ y u₀ (j + 1) = etkiStep G Γ y (etkiTrajectory G Γ y u₀ j) :=
  Function.iterate_succ_apply' _ j u₀

/-- For a nonempty ensemble and `Γ.PosDef`, the square-root perturbation averages to zero, so
`ensembleMean (etkiIncrement G Γ y u)` equals
`(etkiParamAnomaly u).toEuclideanLin (WithLp.toLp 2 (etkiWeight G Γ y u))`. -/
theorem ensembleMean_etkiIncrement [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    ensembleMean (etkiIncrement G Γ y u) =
      (etkiParamAnomaly u).toEuclideanLin (WithLp.toLp 2 (etkiWeight G Γ y u)) := by
  have hfun : etkiIncrement G Γ y u =
      (fun _ : ι ↦ (etkiParamAnomaly u).toEuclideanLin (WithLp.toLp 2 (etkiWeight G Γ y u))) +
        Real.sqrt ((Fintype.card ι : ℝ) - 1) • fun n : ι ↦ (etkiParamAnomaly u).toEuclideanLin
          (WithLp.toLp 2 (fun m ↦ CFC.sqrt (etkiOmega G Γ u) m n)) := by
    ext n; rw [Pi.add_apply, Pi.smul_apply, etkiIncrement_eq_add]
  have hsum_zero : ∑ n : ι, (etkiParamAnomaly u).toEuclideanLin
      (WithLp.toLp 2 (fun m ↦ CFC.sqrt (etkiOmega G Γ u) m n)) = 0 := by
    rw [← map_sum]
    have hvec : (∑ n : ι, WithLp.toLp 2 (fun m ↦ CFC.sqrt (etkiOmega G Γ u) m n)) =
        WithLp.toLp 2 onesVec := by
      ext m; simp [WithLp.ofLp_sum, Finset.sum_apply, sum_sqrt_etkiOmega_row G hΓ u m]
    rw [hvec]; ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, etkiParamAnomaly_mulVec_ones,
      Pi.zero_apply, WithLp.ofLp_zero]
  rw [hfun, ensembleMean_add, ensembleMean_const, ensembleMean_smul, ensembleMean_def, hsum_zero,
    smul_zero, smul_zero, add_zero]

/-- Action of `(etkiParamAnomaly u).toEuclideanLin` on `etkiWeight G Γ y u` equals the Kalman
posterior mean increment. -/
theorem toEuclideanLin_etkiParamAnomaly_etkiWeight
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) :
    (etkiParamAnomaly u).toEuclideanLin (WithLp.toLp 2 (etkiWeight G Γ y u)) =
      (sampleCrossCov G u).toEuclideanLin
        ((Γ + sampleObsCov G u)⁻¹.toEuclideanLin (y - ensembleObsMean G u)) := by
  ext i; rw [etkiWeight_eq_transpose_mul_inv G hΓ y u]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← sampleCrossCov_def]

/-- **Exact Kalman posterior mean identity for ETKI**: for `1 < Fintype.card ι` and `Γ.PosDef`,
the empirical mean of `etkiStep G Γ y u` equals the exact Kalman mean update formed with
`sampleCrossCov G u` and `sampleObsCov G u`. -/
theorem ensembleMean_etkiStep (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef) :
    ensembleMean (etkiStep G Γ y u) =
      ensembleMean u + (sampleCrossCov G u).toEuclideanLin
        ((Γ + sampleObsCov G u)⁻¹.toEuclideanLin (y - ensembleObsMean G u)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hN)
  have hstep : etkiStep G Γ y u = (fun _ : ι ↦ ensembleMean u) + etkiIncrement G Γ y u :=
    etkiStep_def G Γ y u
  rw [hstep, ensembleMean_add, ensembleMean_const,
    ensembleMean_etkiIncrement G hΓ y u, toEuclideanLin_etkiParamAnomaly_etkiWeight G hΓ y u]

/-- Centered particle deviation after one ETKI step for a nonempty ensemble and `Γ.PosDef`. -/
theorem etkiStep_sub_ensembleMean [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) {Γ : Matrix k k ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiStep G Γ y u n - ensembleMean (etkiStep G Γ y u) =
      Real.sqrt ((Fintype.card ι : ℝ) - 1) • (etkiParamAnomaly u).toEuclideanLin
        (WithLp.toLp 2 (fun m ↦ CFC.sqrt (etkiOmega G Γ u) m n)) := by
  have hstep : etkiStep G Γ y u = (fun _ : ι ↦ ensembleMean u) + etkiIncrement G Γ y u :=
    etkiStep_def G Γ y u
  rw [hstep, ensembleMean_add, ensembleMean_const,
    ensembleMean_etkiIncrement G hΓ y u]
  simp only [Pi.add_apply, etkiIncrement_eq_add]; abel

/-- **Ensemble anomaly transform equation**: for `1 < Fintype.card ι` and `Γ.PosDef`, one ETKI
step right-multiplies `etkiParamAnomaly u` by `CFC.sqrt (etkiOmega G Γ u)`. -/
theorem etkiParamAnomaly_etkiStep (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef) :
    etkiParamAnomaly (etkiStep G Γ y u) = etkiParamAnomaly u * CFC.sqrt (etkiOmega G Γ u) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hN)
  have h1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr hN
  have hs_ne : Real.sqrt ((Fintype.card ι : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  ext i n
  have hdev := congr_fun (congr_arg WithLp.ofLp (etkiStep_sub_ensembleMean G hΓ y u n)) i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hdev
  rw [etkiParamAnomaly_apply, hdev, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul, Matrix.mul_apply]

/-- **Exact Kalman posterior sample covariance identity for ETKI**: for `1 < Fintype.card ι` and
`Γ.PosDef`, `sampleParamCov (etkiStep G Γ y u) = sampleParamCov u - sampleCrossCov G u *
(Γ + sampleObsCov G u)⁻¹ * (sampleCrossCov G u)ᵀ`. -/
theorem sampleParamCov_etkiStep (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d)
    (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef) :
    sampleParamCov (etkiStep G Γ y u) =
      sampleParamCov u -
        sampleCrossCov G u * (Γ + sampleObsCov G u)⁻¹ * (sampleCrossCov G u)ᵀ := by
  have htr_cross : (sampleCrossCov G u)ᵀ = etkiObsAnomaly G u * (etkiParamAnomaly u)ᵀ := by
    rw [sampleCrossCov_def, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc sampleParamCov (etkiStep G Γ y u)
      = (etkiParamAnomaly u * CFC.sqrt (etkiOmega G Γ u)) *
          (etkiParamAnomaly u * CFC.sqrt (etkiOmega G Γ u))ᵀ := by
        rw [sampleParamCov_def, etkiParamAnomaly_etkiStep G y u hN hΓ]
    _ = etkiParamAnomaly u * (CFC.sqrt (etkiOmega G Γ u) * (CFC.sqrt (etkiOmega G Γ u))ᵀ) *
          (etkiParamAnomaly u)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = etkiParamAnomaly u * etkiOmega G Γ u * (etkiParamAnomaly u)ᵀ := by
        rw [sqrt_etkiOmega_mul_transpose_self G hΓ u]
    _ = etkiParamAnomaly u *
          (1 - (etkiObsAnomaly G u)ᵀ * (Γ + sampleObsCov G u)⁻¹ * etkiObsAnomaly G u) *
            (etkiParamAnomaly u)ᵀ := by rw [etkiOmega_eq_one_sub G hΓ u]
    _ = sampleParamCov u -
          sampleCrossCov G u * (Γ + sampleObsCov G u)⁻¹ * (sampleCrossCov G u)ᵀ := by
        rw [htr_cross, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← sampleParamCov_def,
          sampleCrossCov_def]
        simp only [Matrix.mul_assoc]

end EtkiStepAndMoments

/-! ### 4. Nesterov-accelerated ETKI trajectory and zero-momentum reduction -/

section NesterovEtki

variable {ι d k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]

/-- Nesterov-accelerated ETKI trajectory `u_j` under momentum schedule `lam : ℕ → ℝ`. -/
def nesterovEtkiSeq (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ι → EuclideanSpace ℝ d :=
  (Nat.rec (motive := fun _ ↦ (ι → EuclideanSpace ℝ d) × (ι → EuclideanSpace ℝ d)) (u₀, u₀)
    (fun m st ↦ (etkiStep G Γ y (particleNudge (lam m) st.1 st.2), st.1)) j).1

/-- Defining formula for `Optimization.nesterovEtkiSeq`. -/
theorem nesterovEtkiSeq_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiSeq G Γ y lam u₀ j =
      (Nat.rec (motive := fun _ ↦ (ι → EuclideanSpace ℝ d) × (ι → EuclideanSpace ℝ d)) (u₀, u₀)
        (fun m st ↦ (etkiStep G Γ y (particleNudge (lam m) st.1 st.2), st.1)) j).1 := rfl

/-- Nudged intermediate ensemble `v_j = particleNudge (lam j) u_j u_{j - 1}` of Nesterov-ETKI. -/
def nesterovEtkiNudged (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ι → EuclideanSpace ℝ d :=
  particleNudge (lam j) (nesterovEtkiSeq G Γ y lam u₀ j) (nesterovEtkiSeq G Γ y lam u₀ (j - 1))

/-- Defining formula for `Optimization.nesterovEtkiNudged`. -/
theorem nesterovEtkiNudged_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiNudged G Γ y lam u₀ j = particleNudge (lam j)
      (nesterovEtkiSeq G Γ y lam u₀ j) (nesterovEtkiSeq G Γ y lam u₀ (j - 1)) := rfl

@[simp, grind =]
theorem nesterovEtkiNudged_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEtkiNudged G Γ y lam u₀ j n = nesterovEtkiSeq G Γ y lam u₀ j n +
      lam j • (nesterovEtkiSeq G Γ y lam u₀ j n - nesterovEtkiSeq G Γ y lam u₀ (j - 1) n) := rfl

@[simp, grind =]
theorem nesterovEtkiSeq_zero (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEtkiSeq G Γ y lam u₀ 0 = u₀ := rfl

@[simp]
theorem nesterovEtkiNudged_zero (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEtkiNudged G Γ y lam u₀ 0 = u₀ := by
  rw [nesterovEtkiNudged_def, Nat.zero_sub, nesterovEtkiSeq_zero, particleNudge_self]

/-- Every iterate `u_{j + 1}` equals `etkiStep` applied to `nesterovEtkiNudged`. -/
theorem nesterovEtkiSeq_succ_eq_etkiStep_nudged
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiSeq G Γ y lam u₀ (j + 1) = etkiStep G Γ y (nesterovEtkiNudged G Γ y lam u₀ j) := by
  cases j <;> rfl

/-- Coupled recursion formula for `Optimization.nesterovEtkiSeq`. -/
theorem nesterovEtkiSeq_succ (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiSeq G Γ y lam u₀ (j + 1) = etkiStep G Γ y
      (particleNudge (lam j) (nesterovEtkiSeq G Γ y lam u₀ j)
        (nesterovEtkiSeq G Γ y lam u₀ (j - 1))) :=
  nesterovEtkiSeq_succ_eq_etkiStep_nudged G Γ y lam u₀ j

@[simp]
theorem nesterovEtkiSeq_one (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEtkiSeq G Γ y lam u₀ 1 = etkiStep G Γ y u₀ := by
  rw [nesterovEtkiSeq_succ_eq_etkiStep_nudged, nesterovEtkiNudged_zero]

/-- Subtraction-free form of `Optimization.nesterovEtkiNudged` at `j + 1`. -/
theorem nesterovEtkiNudged_succ (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiNudged G Γ y lam u₀ (j + 1) = particleNudge (lam (j + 1))
      (nesterovEtkiSeq G Γ y lam u₀ (j + 1)) (nesterovEtkiSeq G Γ y lam u₀ j) := rfl

/-- Subtraction-free two-step recursion for `Optimization.nesterovEtkiSeq` at `j + 2`. -/
theorem nesterovEtkiSeq_add_two (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiSeq G Γ y lam u₀ (j + 2) = etkiStep G Γ y (particleNudge (lam (j + 1))
      (nesterovEtkiSeq G Γ y lam u₀ (j + 1)) (nesterovEtkiSeq G Γ y lam u₀ j)) :=
  nesterovEtkiSeq_succ G Γ y lam u₀ (j + 1)

/-- Output ensemble `u_{J + 1}` of Nesterov-accelerated ETKI using
`Optimization.originalMomentum`. -/
def nesterovEtkiAlgorithm (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) : ι → EuclideanSpace ℝ d :=
  nesterovEtkiSeq G Γ y originalMomentum u₀ (J + 1)

/-- Defining formula for `Optimization.nesterovEtkiAlgorithm`. -/
theorem nesterovEtkiAlgorithm_def (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) :
    nesterovEtkiAlgorithm G Γ y u₀ J = nesterovEtkiSeq G Γ y originalMomentum u₀ (J + 1) := rfl

@[simp, grind =]
theorem nesterovEtkiAlgorithm_apply (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) (n : ι) :
    nesterovEtkiAlgorithm G Γ y u₀ J n = nesterovEtkiSeq G Γ y originalMomentum u₀ (J + 1) n := rfl

@[simp]
theorem nesterovEtkiAlgorithm_zero (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) :
    nesterovEtkiAlgorithm G Γ y u₀ 0 = etkiStep G Γ y u₀ :=
  nesterovEtkiSeq_one G Γ y originalMomentum u₀

/-- One-step recursion for `Optimization.nesterovEtkiAlgorithm`. -/
theorem nesterovEtkiAlgorithm_succ (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) :
    nesterovEtkiAlgorithm G Γ y u₀ (J + 1) = etkiStep G Γ y
      (particleNudge (originalMomentum (J + 1)) (nesterovEtkiAlgorithm G Γ y u₀ J)
        (nesterovEtkiSeq G Γ y originalMomentum u₀ J)) :=
  nesterovEtkiSeq_add_two G Γ y originalMomentum u₀ J

/-- **Zero-momentum reduction**: when `∀ j, lam j = 0`, `nesterovEtkiSeq` equals
`(etkiStep G Γ y)^[j] u₀`. -/
theorem nesterovEtkiSeq_zero_momentum (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) {lam : ℕ → ℝ} (hlam : ∀ j, lam j = 0)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiSeq G Γ y lam u₀ j = (etkiStep G Γ y)^[j] u₀ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nesterovEtkiSeq_succ, hlam j, particleNudge_zero_left, ih, Function.iterate_succ_apply']

@[simp]
theorem nesterovEtkiSeq_zero_schedule (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    nesterovEtkiSeq G Γ y 0 u₀ j = (etkiStep G Γ y)^[j] u₀ :=
  nesterovEtkiSeq_zero_momentum G Γ y (fun _ ↦ rfl) u₀ j

/-- Exact Kalman mean transition along Nesterov-ETKI from `nesterovEtkiNudged` to `u_{j + 1}`. -/
theorem ensembleMean_nesterovEtkiSeq_succ (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef) (j : ℕ) :
    ensembleMean (nesterovEtkiSeq G Γ y lam u₀ (j + 1)) =
      ensembleMean (nesterovEtkiNudged G Γ y lam u₀ j) +
        (sampleCrossCov G (nesterovEtkiNudged G Γ y lam u₀ j)).toEuclideanLin
          ((Γ + sampleObsCov G (nesterovEtkiNudged G Γ y lam u₀ j))⁻¹.toEuclideanLin
            (y - ensembleObsMean G (nesterovEtkiNudged G Γ y lam u₀ j))) := by
  rw [nesterovEtkiSeq_succ_eq_etkiStep_nudged, ensembleMean_etkiStep G y _ hN hΓ]

/-- Exact Kalman sample covariance transition along Nesterov-ETKI from `nesterovEtkiNudged`. -/
theorem sampleParamCov_nesterovEtkiSeq_succ (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef) (j : ℕ) :
    sampleParamCov (nesterovEtkiSeq G Γ y lam u₀ (j + 1)) =
      sampleParamCov (nesterovEtkiNudged G Γ y lam u₀ j) -
        sampleCrossCov G (nesterovEtkiNudged G Γ y lam u₀ j) *
          (Γ + sampleObsCov G (nesterovEtkiNudged G Γ y lam u₀ j))⁻¹ *
            (sampleCrossCov G (nesterovEtkiNudged G Γ y lam u₀ j))ᵀ := by
  rw [nesterovEtkiSeq_succ_eq_etkiStep_nudged, sampleParamCov_etkiStep G y _ hN hΓ]

end NesterovEtki

/-! ### 5. Affine and linear subspace invariance of ETKI and Nesterov-ETKI -/

section SubspaceInvariance

/-- On a nonempty ensemble, `(etkiParamAnomaly u).toEuclideanLin v` lies in the direction of
`affineSpan ℝ (Set.range u)`. -/
theorem toEuclideanLin_etkiParamAnomaly_mem_direction_affineSpan {ι d : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] (u : ι → EuclideanSpace ℝ d) (v : EuclideanSpace ℝ ι) :
    (etkiParamAnomaly u).toEuclideanLin v ∈ (affineSpan ℝ (Set.range u)).direction := by
  rw [toEuclideanLin_etkiParamAnomaly]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_)
  exact AffineSubspace.vsub_mem_direction
    (mem_affineSpan ℝ (Set.mem_range_self n)) (ensembleMean_mem_affineSpan u)

/-- `(etkiParamAnomaly u).toEuclideanLin v` lies in `Submodule.span ℝ (Set.range u)`. -/
theorem toEuclideanLin_etkiParamAnomaly_mem_span {ι d : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → EuclideanSpace ℝ d) (v : EuclideanSpace ℝ ι) :
    (etkiParamAnomaly u).toEuclideanLin v ∈ Submodule.span ℝ (Set.range u) := by
  rw [toEuclideanLin_etkiParamAnomaly]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_)
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self n)) (ensembleMean_mem_span u)

variable {ι d k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]

/-- On a nonempty ensemble, `etkiIncrement G Γ y u n` lies in the direction of
`affineSpan ℝ (Set.range u)`. -/
theorem etkiIncrement_mem_direction_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiIncrement G Γ y u n ∈ (affineSpan ℝ (Set.range u)).direction := by
  rw [etkiIncrement_apply]; exact toEuclideanLin_etkiParamAnomaly_mem_direction_affineSpan u _

/-- `etkiIncrement G Γ y u n` lies in `Submodule.span ℝ (Set.range u)`. -/
theorem etkiIncrement_mem_span (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiIncrement G Γ y u n ∈ Submodule.span ℝ (Set.range u) := by
  rw [etkiIncrement_apply]; exact toEuclideanLin_etkiParamAnomaly_mem_span u _

/-- On a nonempty ensemble, `etkiStep G Γ y u n` lies in `affineSpan ℝ (Set.range u)`. -/
theorem etkiStep_mem_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiStep G Γ y u n ∈ affineSpan ℝ (Set.range u) := by
  rw [etkiStep_apply, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (etkiIncrement_mem_direction_affineSpan G Γ y u n) (ensembleMean_mem_affineSpan u)

/-- Affine subspace closure of `Optimization.etkiStep` on a nonempty ensemble. -/
theorem etkiStep_mem_of_mem_affineSubspace [Nonempty ι]
    {S : AffineSubspace ℝ (EuclideanSpace ℝ d)}
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {u : ι → EuclideanSpace ℝ d} (hu : ∀ m, u m ∈ S) (n : ι) :
    etkiStep G Γ y u n ∈ S :=
  (affineSpan_le.mpr (Set.range_subset_iff.mpr hu)) (etkiStep_mem_affineSpan G Γ y u n)

/-- `etkiStep G Γ y u n` lies in `Submodule.span ℝ (Set.range u)`. -/
theorem etkiStep_mem_span (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u : ι → EuclideanSpace ℝ d) (n : ι) :
    etkiStep G Γ y u n ∈ Submodule.span ℝ (Set.range u) := by
  rw [etkiStep_apply]
  exact Submodule.add_mem _ (ensembleMean_mem_span u) (etkiIncrement_mem_span G Γ y u n)

/-- Linear subspace closure of `Optimization.etkiStep`. -/
theorem etkiStep_mem_of_mem_submodule {S : Submodule ℝ (EuclideanSpace ℝ d)}
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) {u : ι → EuclideanSpace ℝ d} (hu : ∀ m, u m ∈ S) (n : ι) :
    etkiStep G Γ y u n ∈ S :=
  (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)) (etkiStep_mem_span G Γ y u n)

/-- All-time affine subspace invariance for standard ETKI. -/
theorem etkiTrajectory_mem_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    etkiTrajectory G Γ y u₀ j n ∈ affineSpan ℝ (Set.range u₀) := by
  induction j generalizing n with
  | zero => exact mem_affineSpan ℝ (Set.mem_range_self n)
  | succ j ih => rw [etkiTrajectory_succ]; exact etkiStep_mem_of_mem_affineSubspace G Γ y ih n

/-- All-time linear subspace invariance for standard ETKI. -/
theorem etkiTrajectory_mem_span (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    etkiTrajectory G Γ y u₀ j n ∈ Submodule.span ℝ (Set.range u₀) := by
  induction j generalizing n with
  | zero => exact Submodule.subset_span (Set.mem_range_self n)
  | succ j ih => rw [etkiTrajectory_succ]; exact etkiStep_mem_of_mem_submodule G Γ y ih n

/-- **All-time affine subspace invariance for Nesterov-accelerated ETKI** under any momentum
schedule `lam : ℕ → ℝ`. -/
theorem nesterovEtkiSeq_mem_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEtkiSeq G Γ y lam u₀ j n ∈ affineSpan ℝ (Set.range u₀) := by
  suffices hpair : ∀ m : ℕ,
      (∀ r, nesterovEtkiSeq G Γ y lam u₀ m r ∈ affineSpan ℝ (Set.range u₀)) ∧
      (∀ r, nesterovEtkiSeq G Γ y lam u₀ (m - 1) r ∈ affineSpan ℝ (Set.range u₀)) from
    (hpair j).1 n
  intro m; induction m with
  | zero => exact ⟨fun r ↦ mem_affineSpan ℝ (Set.mem_range_self r),
      fun r ↦ mem_affineSpan ℝ (Set.mem_range_self r)⟩
  | succ m ih =>
    refine ⟨fun r ↦ ?_, ih.1⟩; rw [nesterovEtkiSeq_succ]
    exact etkiStep_mem_of_mem_affineSubspace G Γ y
      (particleNudge_mem_affineSpan (lam m) ih.1 ih.2) r

/-- **All-time linear subspace invariance for Nesterov-accelerated ETKI** under any momentum
schedule `lam : ℕ → ℝ`. -/
theorem nesterovEtkiSeq_mem_span (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEtkiSeq G Γ y lam u₀ j n ∈ Submodule.span ℝ (Set.range u₀) := by
  suffices hpair : ∀ m : ℕ,
      (∀ r, nesterovEtkiSeq G Γ y lam u₀ m r ∈ Submodule.span ℝ (Set.range u₀)) ∧
      (∀ r, nesterovEtkiSeq G Γ y lam u₀ (m - 1) r ∈ Submodule.span ℝ (Set.range u₀)) from
    (hpair j).1 n
  intro m; induction m with
  | zero => exact ⟨fun r ↦ Submodule.subset_span (Set.mem_range_self r),
      fun r ↦ Submodule.subset_span (Set.mem_range_self r)⟩
  | succ m ih =>
    refine ⟨fun r ↦ ?_, ih.1⟩; rw [nesterovEtkiSeq_succ]
    exact etkiStep_mem_of_mem_submodule G Γ y (particleNudge_mem_span (lam m) ih.1 ih.2) r

/-- Every nudged particle of Nesterov-ETKI on a nonempty ensemble lies in
`affineSpan ℝ (Set.range u₀)`. -/
theorem nesterovEtkiNudged_mem_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEtkiNudged G Γ y lam u₀ j n ∈ affineSpan ℝ (Set.range u₀) :=
  particleNudge_mem_affineSpan (lam j) (nesterovEtkiSeq_mem_affineSpan G Γ y lam u₀ j)
    (nesterovEtkiSeq_mem_affineSpan G Γ y lam u₀ (j - 1)) n

/-- Every nudged particle of Nesterov-ETKI lies in `Submodule.span ℝ (Set.range u₀)`. -/
theorem nesterovEtkiNudged_mem_span (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ)
    (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) (n : ι) :
    nesterovEtkiNudged G Γ y lam u₀ j n ∈ Submodule.span ℝ (Set.range u₀) :=
  particleNudge_mem_span (lam j) (nesterovEtkiSeq_mem_span G Γ y lam u₀ j)
    (nesterovEtkiSeq_mem_span G Γ y lam u₀ (j - 1)) n

/-- Every output particle of `Optimization.nesterovEtkiAlgorithm` on a nonempty ensemble lies in
`affineSpan ℝ (Set.range u₀)`. -/
theorem nesterovEtkiAlgorithm_mem_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) (n : ι) :
    nesterovEtkiAlgorithm G Γ y u₀ J n ∈ affineSpan ℝ (Set.range u₀) :=
  nesterovEtkiSeq_mem_affineSpan G Γ y originalMomentum u₀ (J + 1) n

/-- Every output particle of `Optimization.nesterovEtkiAlgorithm` lies in
`Submodule.span ℝ (Set.range u₀)`. -/
theorem nesterovEtkiAlgorithm_mem_span (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) (u₀ : ι → EuclideanSpace ℝ d) (J : ℕ) (n : ι) :
    nesterovEtkiAlgorithm G Γ y u₀ J n ∈ Submodule.span ℝ (Set.range u₀) :=
  nesterovEtkiSeq_mem_span G Γ y originalMomentum u₀ (J + 1) n

/-- The empirical ensemble mean of `nesterovEtkiSeq` on a nonempty ensemble remains in
`affineSpan ℝ (Set.range u₀)`. -/
theorem ensembleMean_nesterovEtkiSeq_mem_affineSpan [Nonempty ι]
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ensembleMean (nesterovEtkiSeq G Γ y lam u₀ j) ∈ affineSpan ℝ (Set.range u₀) :=
  ensembleMean_mem_of_mem_affineSubspace (nesterovEtkiSeq_mem_affineSpan G Γ y lam u₀ j)

/-- The empirical ensemble mean of `nesterovEtkiSeq` remains in
`Submodule.span ℝ (Set.range u₀)`. -/
theorem ensembleMean_nesterovEtkiSeq_mem_span
    (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k) (Γ : Matrix k k ℝ)
    (y : EuclideanSpace ℝ k) (lam : ℕ → ℝ) (u₀ : ι → EuclideanSpace ℝ d) (j : ℕ) :
    ensembleMean (nesterovEtkiSeq G Γ y lam u₀ j) ∈ Submodule.span ℝ (Set.range u₀) :=
  ensembleMean_mem_of_mem_submodule (nesterovEtkiSeq_mem_span G Γ y lam u₀ j)

end SubspaceInvariance

/-! ### 6. Fixed-point consistency, doubled-mean discrepancy witnesses, and domain witness -/

section FixedPointAndDiscrepancy

/-- Every constant ensemble on a nonempty index type is a fixed point of `Optimization.etkiStep`. -/
theorem etkiStep_const {ι d k : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    (Γ : Matrix k k ℝ) (y : EuclideanSpace ℝ k) {u : ι → EuclideanSpace ℝ d}
    {uStar : EuclideanSpace ℝ d} (hu : ∀ n, u n = uStar) : etkiStep G Γ y u = u := by
  have hu_eq : u = fun _ : ι ↦ uStar := funext hu
  subst hu_eq; ext n i; simp [etkiStep_apply]

/-- **Exact-observation level-set fixed-point theorem**: for `1 < Fintype.card ι` and `Γ.PosDef`,
if `∀ n, G (u n) = y`, then `etkiStep G Γ y u = u`. -/
theorem etkiStep_eq_self_of_forall_obs_eq {ι d k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} {y : EuclideanSpace ℝ k} {u : ι → EuclideanSpace ℝ d}
    (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef) (hobs : ∀ n, G (u n) = y) :
    etkiStep G Γ y u = u := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (zero_lt_one.trans hN)
  have h1 : (1 : ℝ) < Fintype.card ι := Nat.one_lt_cast.mpr hN
  have hs_ne : Real.sqrt ((Fintype.card ι : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmean_obs : ensembleObsMean G u = y := by
    rw [ensembleObsMean_eq_ensembleMean_comp, show G ∘ u = fun _ : ι ↦ y from funext hobs,
      ensembleMean_const]
  have hanom : etkiObsAnomaly G u = 0 := by
    ext m n; rw [etkiObsAnomaly_apply, hobs n, hmean_obs, sub_self, mul_zero, Matrix.zero_apply]
  have homega : etkiOmega G Γ u = 1 := by
    rw [etkiOmega_eq_one_sub G hΓ u, hanom, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero]
  have hweight : etkiWeight G Γ y u = 0 := by
    rw [etkiWeight_eq_transpose_mul_inv G hΓ y u, hanom, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.zero_mulVec]
  ext n i
  rw [etkiStep_apply, PiLp.add_apply, etkiIncrement_apply]
  simp only [hweight, Pi.zero_apply, zero_add, homega, CFC.sqrt_one, Matrix.one_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    etkiParamAnomaly_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hcancel : (Real.sqrt ((Fintype.card ι : ℝ) - 1))⁻¹ * (u n i - ensembleMean u i) *
      Real.sqrt ((Fintype.card ι : ℝ) - 1) = u n i - ensembleMean u i := by
    rw [mul_right_comm, inv_mul_cancel₀ hs_ne, one_mul]
  rw [hcancel, add_sub_cancel]

/-- **Fixed-point consistency at an exact maximum-likelihood parameter**: for `1 < Fintype.card ι`
and `Γ.PosDef`, if `∀ n, u n = uStar` and `y = G uStar`, then `etkiStep G Γ y u = u`. -/
theorem etkiStep_const_of_exact_obs {ι d k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} {y : EuclideanSpace ℝ k} {u : ι → EuclideanSpace ℝ d}
    {uStar : EuclideanSpace ℝ d} (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef)
    (hu : ∀ n, u n = uStar) (hy : y = G uStar) : etkiStep G Γ y u = u :=
  etkiStep_eq_self_of_forall_obs_eq G hN hΓ fun n ↦ by rw [hu n, hy]

/-- Under any momentum schedule `lam : ℕ → ℝ`, Nesterov-ETKI preserves a constant
exact-observation ensemble across all iterations `j`. -/
theorem nesterovEtkiSeq_const_of_exact_obs {ι d k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype k] [DecidableEq k] (G : EuclideanSpace ℝ d → EuclideanSpace ℝ k)
    {Γ : Matrix k k ℝ} {y : EuclideanSpace ℝ k} (lam : ℕ → ℝ)
    {u₀ : ι → EuclideanSpace ℝ d} {uStar : EuclideanSpace ℝ d}
    (hN : 1 < Fintype.card ι) (hΓ : Γ.PosDef)
    (hu₀ : ∀ n, u₀ n = uStar) (hy : y = G uStar) (j : ℕ) :
    nesterovEtkiSeq G Γ y lam u₀ j = u₀ := by
  suffices hpair : ∀ m : ℕ, nesterovEtkiSeq G Γ y lam u₀ m = u₀ ∧
      nesterovEtkiSeq G Γ y lam u₀ (m - 1) = u₀ from (hpair j).1
  intro m; induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    refine ⟨?_, ih.1⟩
    rw [nesterovEtkiSeq_succ, ih.1, ih.2, particleNudge_self]
    exact etkiStep_const_of_exact_obs G hN hΓ hu₀ hy

/-- Concrete three-particle two-dimensional problem (`d = Fin 2`, `k = Fin 2`, `ι = Fin 3`,
`G = id`, `Γ = 1`, `uStar = ![1, 0] ≠ 0`, `u₀ = fun _ ↦ uStar`, `y = uStar`) showing that adding
`ensembleMean u₀` both inside `compute_increment` and again in the outer update produces
`(2 : ℝ) • uStar ≠ uStar`, whereas `etkiStep id 1 uStar u₀ n = uStar`. -/
theorem alg2_doubled_mean_discrepancy :
    let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let u₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ uStar
    1 < Fintype.card (Fin 3) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      uStar ≠ 0 ∧
      (∀ n : Fin 3,
        ensembleMean u₀ + (ensembleMean u₀ + etkiIncrement id 1 uStar u₀ n) = (2 : ℝ) • uStar) ∧
      (2 : ℝ) • uStar ≠ uStar ∧
      ∀ n : Fin 3, etkiStep id 1 uStar u₀ n = uStar := by
  dsimp only
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ uStar
  have huStar_ne : uStar ≠ 0 := fun h ↦ by
    have h0 : uStar 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congr_fun (congr_arg WithLp.ofLp h) 0
    norm_num [uStar] at h0
  refine ⟨by decide, Matrix.PosDef.one, huStar_ne, ?_, ?_, ?_⟩
  · intro n; rw [ensembleMean_const, etkiIncrement_const, Pi.zero_apply, add_zero, two_smul]
  · intro h
    have h0 : ((2 : ℝ) • uStar) 0 = uStar 0 := congr_fun (congr_arg WithLp.ofLp h) 0
    norm_num [uStar] at h0
  · intro n
    exact congr_fun (etkiStep_const_of_exact_obs (ι := Fin 3) (d := Fin 2) (k := Fin 2) id
      (Γ := 1) (y := uStar) (u := u₀) (uStar := uStar) (by decide) Matrix.PosDef.one
      (fun _ ↦ rfl) rfl) n

/-- Non-collapsed three-particle discrepancy witness with pairwise distinct particles in
`EuclideanSpace ℝ (Fin 2)`: `etkiStep` preserves `affineSpan ℝ (Set.range u₀)`, whereas the literal
doubled-mean update escapes `affineSpan ℝ (Set.range u₀)`. -/
theorem alg2_doubled_mean_affineSpan_discrepancy :
    ∃ (u₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)),
      1 < Fintype.card (Fin 3) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      Function.Injective u₀ ∧
      (∀ n : Fin 3, etkiStep id 1 y u₀ n ∈ affineSpan ℝ (Set.range u₀)) ∧
      ∀ n : Fin 3,
        ensembleMean u₀ + (ensembleMean u₀ + etkiIncrement id 1 y u₀ n) ∉
          affineSpan ℝ (Set.range u₀) := by
  let u₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]
  refine ⟨u₀, 0, by decide, Matrix.PosDef.one, ?_, etkiStep_mem_affineSpan id 1 0 u₀, ?_⟩
  · intro a b hab
    by_cases h : a = b
    · exact h
    · have h1 : (u₀ a) 1 = (u₀ b) 1 := congr_fun (congr_arg WithLp.ofLp hab) 1
      fin_cases a <;> fin_cases b <;> first | contradiction | norm_num [u₀] at h1
  · intro n hmem
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := {x | x 0 = 1}
        smul_vsub_vadd_mem' := by
          intro c p₁ p₂ p₃ hp₁ hp₂ hp₃
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
          rw [hp₁, hp₂, hp₃]; ring }
    have hrange : Set.range u₀ ⊆ (H : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro _ ⟨m, rfl⟩; change (u₀ m) 0 = 1; fin_cases m <;> norm_num [u₀]
    have hcoord1 : (ensembleMean u₀ + (ensembleMean u₀ + etkiIncrement id 1 0 u₀ n)) 0 = 1 :=
      (affineSpan_le.mpr hrange) hmem
    have hmean0 : ensembleMean u₀ 0 = 1 := by
      rw [ensembleMean_apply, Fin.sum_univ_three]; norm_num [u₀]
    have hinc0 : etkiIncrement id 1 0 u₀ n 0 = 0 := by
      rw [etkiIncrement_apply]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        etkiParamAnomaly_apply, Fin.sum_univ_three, hmean0]
      norm_num [u₀]
    have hcoord2 : (ensembleMean u₀ + (ensembleMean u₀ + etkiIncrement id 1 0 u₀ n)) 0 = 2 := by
      simp only [PiLp.add_apply, hmean0, hinc0]; norm_num
    linarith

/-- Non-degenerate three-particle two-dimensional domain witness (`ι = Fin 3`, `d = Fin 2`,
`k = Fin 2`) with strictly positive-definite sample parameter covariance jointly inhabiting all
hypotheses of the ETKI transform, square-root, Kalman moment, and subspace-invariance theorems. -/
theorem etki_fin3_fin2_nondegenerate_witness :
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Γ : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (u₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      1 < Fintype.card (Fin 3) ∧
      Γ.PosDef ∧
      (sampleParamCov u₀).PosDef ∧
      (etkiOmega G Γ u₀).PosDef ∧
      (CFC.sqrt (etkiOmega G Γ u₀)).PosDef ∧
      ensembleMean (etkiStep G Γ y u₀) =
        ensembleMean u₀ + (sampleCrossCov G u₀).toEuclideanLin
          ((Γ + sampleObsCov G u₀)⁻¹.toEuclideanLin (y - ensembleObsMean G u₀)) ∧
      sampleParamCov (etkiStep G Γ y u₀) =
        sampleParamCov u₀ -
          sampleCrossCov G u₀ * (Γ + sampleObsCov G u₀)⁻¹ * (sampleCrossCov G u₀)ᵀ ∧
      ∀ (lam : ℕ → ℝ) (j : ℕ) (n : Fin 3),
        nesterovEtkiSeq G Γ y lam u₀ j n ∈ affineSpan ℝ (Set.range u₀) := by
  let u₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  have hN : 1 < Fintype.card (Fin 3) := by decide
  have hΓ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hmean0 : ensembleMean u₀ 0 = 1 / 3 := by
    rw [ensembleMean_apply, Fin.sum_univ_three]; norm_num [u₀]
  have hmean1 : ensembleMean u₀ 1 = 1 / 3 := by
    rw [ensembleMean_apply, Fin.sum_univ_three]; norm_num [u₀]
  have hdet : (sampleParamCov u₀).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [sampleParamCov_apply_of_one_lt_card hN, hmean0, hmean1, Fin.sum_univ_three]
    norm_num [u₀]
  have hcov_pos : (sampleParamCov u₀).PosDef :=
    (posSemidef_sampleParamCov u₀).posDef_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  refine ⟨id, 1, WithLp.toLp 2 ![1, 1], u₀, hN, hΓ, hcov_pos,
    posDef_etkiOmega id hΓ u₀, posDef_sqrt_etkiOmega id hΓ u₀,
    ensembleMean_etkiStep id _ u₀ hN hΓ, sampleParamCov_etkiStep id _ u₀ hN hΓ,
    fun lam j n ↦ nesterovEtkiSeq_mem_affineSpan id 1 _ lam u₀ j n⟩

end FixedPointAndDiscrepancy

end Papers.arxiv_2501_08779
