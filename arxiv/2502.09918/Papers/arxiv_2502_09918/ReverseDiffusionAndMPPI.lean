module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_09918.ScoreIdentity

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Reverse Diffusion Disproofs, MPPI Reduction Refutation, and Exact Repairs

This module formalizes the discrete reverse SDE and ODE (`prop:reverse_sde`, `main.tex:531-557`),
the proposed receding-horizon denoising step (`thm:proposed_denoising`, `main.tex:691-706`), and
the MPPI reduction claim (`lem:mppi`, `main.tex:768-804`) of Knaup et al., `arXiv:2502.09918v1`,
together with standard-Lean-axioms formal disproofs and exact Gaussian/Tweedie repairs.

## Main declarations

* `Papers.«arxiv-2502.09918».forwardStepMeasure_multivariateGaussian_zero`,
  `Papers.«arxiv-2502.09918».gaussian_grad_log_pdf`: linear-Gaussian forward transition law and
  exact analytical score of centered multivariate Gaussians.
* `Papers.«arxiv-2502.09918».proposedReverseSDEDrift`,
  `Papers.«arxiv-2502.09918».proposedReverseSDELaw`,
  `Papers.«arxiv-2502.09918».proposedReverseODEMap`,
  `Papers.«arxiv-2502.09918».proposedReverseODELaw`: exact discrete reverse SDE and ODE operators
  of `prop:reverse_sde` / `thm:proposed_denoising`.
* `Papers.«arxiv-2502.09918».prop_reverse_sde_vpddpm_refuted`,
  `Papers.«arxiv-2502.09918».thm_proposed_denoising_refuted`: standard-Lean-axioms disproofs of
  `prop:reverse_sde` and `thm:proposed_denoising` under both stationary VP-DDPM schedules
  (`Ã = -1/2 I, B = √(3/4) I`) and pure-noise steps (`Ã = 0, B = I`).
* `Papers.«arxiv-2502.09918».mppiLargeSampleLimit`,
  `Papers.«arxiv-2502.09918».lem_mppi_literal_refuted`,
  `Papers.«arxiv-2502.09918».lem_mppi_A_zero_refuted`: standard-Lean-axioms disproofs of the
  MPPI reduction (`lem:mppi`, `eq:mppi`) under both literal `Ã = I` and corrected `Ã = 0`.
* `Papers.«arxiv-2502.09918».tweedie_posteriorMean_identity`,
  `Papers.«arxiv-2502.09918».tweedie_denoiser_eq_mppi`,
  `Papers.«arxiv-2502.09918».exact_gaussian_reverse_sde_recovers_prior`: exact Tweedie posterior
  mean, exact recovery of MPPI from single-step Tweedie denoising (`Ã = 0`), and exact Bayes
  Gaussian reverse SDE recovering `q⁰`.

## Source correspondence

* `main.tex:531-557` (`prop:reverse_sde`), `main.tex:691-706` (`thm:proposed_denoising`):
  `proposedReverseSDELaw`, `proposedReverseODELaw`, `prop_reverse_sde_vpddpm_refuted`,
  `thm_proposed_denoising_refuted`, `exact_gaussian_reverse_sde_recovers_prior`.
* `main.tex:768-804` (`lem:mppi`, `eq:mppi`): `mppiLargeSampleLimit`, `lem_mppi_literal_refuted`,
  `lem_mppi_A_zero_refuted`, `tweedie_posteriorMean_identity`, `tweedie_denoiser_eq_mppi`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory Real InnerProductSpace TauCeti.Probability
open scoped Gradient RealInnerProductSpace BigOperators NNReal

section GaussianLinearPushforwardAndScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single linear-Gaussian forward diffusion step `y' = F y + B z` (`z ~ N(0, I)`) maps
`N(0, V)` to `N(0, F V Fᵀ + B Bᵀ)`. -/
theorem forwardStepMeasure_multivariateGaussian_zero (F B : Matrix ι ι ℝ)
    {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    forwardStepMeasure F B (multivariateGaussian (0 : EuclideanSpace ℝ ι) V) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (F * V * F.transpose + B * B.transpose) := by
  rw [forwardStepMeasure_def]
  have hmap₁ := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hV F 0
  simp only [map_zero, add_zero] at hmap₁
  have hmap₂ := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one B 0
  simp only [map_zero, add_zero, multivariateGaussian_zero_one, Matrix.mul_one] at hmap₂
  have hS₁ : (F * V * F.transpose).PosSemidef := by
    have h := hV.mul_mul_conjTranspose_same F
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hS₂ : (B * B.transpose).PosSemidef := by
    have h := Matrix.PosSemidef.one (R := ℝ) (n := ι) |>.mul_mul_conjTranspose_same B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [show (Measure.map ⇑F.toEuclideanLin (multivariateGaussian 0 V)) =
      multivariateGaussian 0 (F * V * F.transpose) from hmap₁,
    show (Measure.map ⇑B.toEuclideanLin (stdGaussian (EuclideanSpace ℝ ι))) =
      multivariateGaussian 0 (B * B.transpose) from hmap₂,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hS₁ hS₂, add_zero]

/-- Exact analytical gradient score of a centered multivariate Gaussian PDF:
`∇ log N(y | 0, V) = -V⁻¹ y` for positive definite `V`. -/
theorem gaussian_grad_log_pdf {V : Matrix ι ι ℝ} (hV : V.PosDef) (y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z => Real.log (multivariateGaussianPDFReal 0 V z))
        (-V⁻¹.toEuclideanLin y) y ∧
      ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 V z)) y = -V⁻¹.toEuclideanLin y := by
  have hpos : 0 < multivariateGaussianPDFReal 0 V y :=
    multivariateGaussianPDFReal_pos hV.det_pos 0 y
  have hgrad := hasGradientAt_multivariateGaussianPDFReal hV 0 y
  have hlog := (Real.hasDerivAt_log hpos.ne').comp_hasGradientAt hgrad
  have hvec :
      (multivariateGaussianPDFReal 0 V y)⁻¹ •
        (-(multivariateGaussianPDFReal 0 V y • V⁻¹.toEuclideanLin (y - 0))) =
      -V⁻¹.toEuclideanLin y := by
    rw [sub_zero, smul_neg, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [hvec] at hlog
  exact ⟨hlog, hlog.gradient⟩

/-- Paper's discrete reverse SDE deterministic drift (`prop:reverse_sde`,
`eq:proposed_denoising_sde`, `main.tex:548, 694-695`) with score function `score`:
`y ↦ (I - Ã) y + B Bᵀ score(y)`. -/
noncomputable def proposedReverseSDEDrift (A_tilde B : Matrix ι ι ℝ)
    (score : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - A_tilde).toEuclideanLin y + (B * B.transpose).toEuclideanLin (score y)

/-- Paper's discrete reverse SDE one-step transition law (`prop:reverse_sde`,
`eq:proposed_denoising_sde`): `y' = (I - Ã) y + B Bᵀ score(y) + B z` with `y ~ μ_τ`,
`z ~ N(0, I)`. -/
noncomputable def proposedReverseSDELaw (A_tilde B : Matrix ι ι ℝ)
    (score : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ_τ : Measure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  (μ_τ.map (proposedReverseSDEDrift A_tilde B score)) ∗
    ((stdGaussian (EuclideanSpace ℝ ι)).map B.toEuclideanLin)

/-- Paper's discrete reverse probability-flow ODE map (`prop:reverse_sde`,
`eq:proposed_denoising_ode`, `main.tex:552, 699-700`):
`y ↦ (I - Ã) y + (1 / 2) B Bᵀ score(y)`. -/
noncomputable def proposedReverseODEMap (A_tilde B : Matrix ι ι ℝ)
    (score : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (1 - A_tilde).toEuclideanLin y + (1 / 2 : ℝ) • (B * B.transpose).toEuclideanLin (score y)

/-- Paper's discrete reverse ODE one-step pushforward law on marginal `μ_τ`. -/
noncomputable def proposedReverseODELaw (A_tilde B : Matrix ι ι ℝ)
    (score : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (μ_τ : Measure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  μ_τ.map (proposedReverseODEMap A_tilde B score)

/-- Closed-form Gaussian pushforward under `proposedReverseSDELaw` when `μ_τ = N(0, V)` and
`score(y) = ∇ log N(y | 0, V) = -V⁻¹ y`. -/
theorem proposedReverseSDELaw_gaussian (A_tilde B : Matrix ι ι ℝ) {V : Matrix ι ι ℝ}
    (hV : V.PosDef) :
    let score := fun y => ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 V z)) y
    let M_sde := (1 - A_tilde) - (B * B.transpose) * V⁻¹
    proposedReverseSDELaw A_tilde B score (multivariateGaussian (0 : EuclideanSpace ℝ ι) V) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (M_sde * V * M_sde.transpose + B * B.transpose) := by
  intro score M_sde
  have hdrift :
      proposedReverseSDEDrift A_tilde B score = M_sde.toEuclideanLin := by
    ext y i
    simp only [proposedReverseSDEDrift, score, (gaussian_grad_log_pdf hV _).2,
      M_sde, map_sub, map_neg, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.sub_apply]
    simp only [PiLp.add_apply, PiLp.neg_apply, sub_eq_add_neg]
  rw [proposedReverseSDELaw, hdrift]
  have hmap₁ := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hV.posSemidef M_sde 0
  simp only [map_zero, add_zero] at hmap₁
  have hmap₂ := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one B 0
  simp only [map_zero, add_zero, multivariateGaussian_zero_one, Matrix.mul_one] at hmap₂
  have hS₁ : (M_sde * V * M_sde.transpose).PosSemidef := by
    have h := hV.posSemidef.mul_mul_conjTranspose_same M_sde
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hS₂ : (B * B.transpose).PosSemidef := by
    have h := Matrix.PosSemidef.one (R := ℝ) (n := ι) |>.mul_mul_conjTranspose_same B
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  rw [show (Measure.map ⇑M_sde.toEuclideanLin (multivariateGaussian 0 V)) =
      multivariateGaussian 0 (M_sde * V * M_sde.transpose) from hmap₁,
    show (Measure.map ⇑B.toEuclideanLin (stdGaussian (EuclideanSpace ℝ ι))) =
      multivariateGaussian 0 (B * B.transpose) from hmap₂,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hS₁ hS₂, add_zero]

/-- Closed-form Gaussian pushforward under `proposedReverseODELaw` when `μ_τ = N(0, V)` and
`score(y) = ∇ log N(y | 0, V) = -V⁻¹ y`. -/
theorem proposedReverseODELaw_gaussian (A_tilde B : Matrix ι ι ℝ) {V : Matrix ι ι ℝ}
    (hV : V.PosDef) :
    let score := fun y => ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 V z)) y
    let M_ode := (1 - A_tilde) - (1 / 2 : ℝ) • ((B * B.transpose) * V⁻¹)
    proposedReverseODELaw A_tilde B score (multivariateGaussian (0 : EuclideanSpace ℝ ι) V) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (M_ode * V * M_ode.transpose) := by
  intro score M_ode
  have hmap_fn :
      proposedReverseODEMap A_tilde B score = M_ode.toEuclideanLin := by
    ext y i
    simp only [proposedReverseODEMap, score, (gaussian_grad_log_pdf hV _).2,
      M_ode, map_sub, map_smul, map_neg, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_neg,
      smul_eq_mul, sub_eq_add_neg]
  rw [proposedReverseODELaw, hmap_fn]
  have hmap₁ := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hV.posSemidef M_ode 0
  simpa using hmap₁

end GaussianLinearPushforwardAndScore

section ReverseDiffusionRefutations

private lemma finOne_matrix_ext {M N : Matrix (Fin 1) (Fin 1) ℝ} (h : M 0 0 = N 0 0) :
    M = N := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact h

private lemma multivariateGaussian_smul_one_ne_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (r • 1) ≠
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  intro heq
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hbilin := congrArg (fun ν => covarianceBilin ν e₀ e₀) heq
  rw [covarianceBilin_multivariateGaussian (Matrix.PosSemidef.one.smul hr0),
    covarianceBilin_multivariateGaussian Matrix.PosSemidef.one] at hbilin
  simp only [e₀, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, mul_one] at hbilin
  have hr : r = 1 := by simpa using hbilin
  exact hr1 hr

/-- Formal disproof of `prop:reverse_sde` (`main.tex:545-553`) and `thm:proposed_denoising`
(`eq:proposed_denoising_sde`, `eq:proposed_denoising_ode`, `main.tex:691-701`) under a stationary
contracting VP-DDPM forward schedule: on `EuclideanSpace ℝ (Fin 1)` with `q⁰ = N(0, I)`,
`Ã^τ = -(1/2) I` (contracting step `I + Ã = (1/2) I`), and `B^τ = √(3/4) I`, the forward step
exactly preserves `q¹ = q⁰ = N(0, I)`, yet the paper's reverse SDE gives `N(0, (21/16) I) ≠ q⁰`
and the paper's reverse ODE gives `N(0, (81/64) I) ≠ q⁰`. -/
theorem prop_reverse_sde_vpddpm_refuted :
    let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => (-(1 / 2 : ℝ)) • 1
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => √(3 / 4 : ℝ) • 1
    let q0 : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let q1 : Measure (EuclideanSpace ℝ (Fin 1)) := forwardStepMeasure (1 + A_tilde 0) (B 0) q0
    let score1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y => ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 1 z)) y
    q1 = q0 ∧
    proposedReverseSDELaw (A_tilde 1) (B 1) score1 q1 =
      multivariateGaussian 0 ((21 / 16 : ℝ) • 1) ∧
    proposedReverseODELaw (A_tilde 1) (B 1) score1 q1 =
      multivariateGaussian 0 ((81 / 64 : ℝ) • 1) ∧
    proposedReverseSDELaw (A_tilde 1) (B 1) score1 q1 ≠ q0 ∧
    proposedReverseODELaw (A_tilde 1) (B 1) score1 q1 ≠ q0 := by
  let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => (-(1 / 2 : ℝ)) • 1
  let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => √(3 / 4 : ℝ) • 1
  let q0 : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let q1 : Measure (EuclideanSpace ℝ (Fin 1)) := forwardStepMeasure (1 + A_tilde 0) (B 0) q0
  let score1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y => ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 1 z)) y
  have h1pA : (1 : Matrix (Fin 1) (Fin 1) ℝ) + A_tilde 0 = (1 / 2 : ℝ) • 1 := by
    refine finOne_matrix_ext ?_
    simp [A_tilde]
    norm_num
  have h1mA : (1 : Matrix (Fin 1) (Fin 1) ℝ) - A_tilde 1 = (3 / 2 : ℝ) • 1 := by
    refine finOne_matrix_ext ?_
    simp [A_tilde]
    norm_num
  have hBB : B 0 * (B 0).transpose = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine finOne_matrix_ext ?_
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rw [Real.mul_self_sqrt (by norm_num)]
  have hBB1 : B 1 * (B 1).transpose = (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := hBB
  have hq1_eq : q1 = q0 := by
    dsimp only [q1, q0]
    rw [forwardStepMeasure_multivariateGaussian_zero _ _ Matrix.PosSemidef.one, h1pA, hBB]
    congr 1
    refine finOne_matrix_ext ?_
    simp
    norm_num
  have hsde_eq :
      proposedReverseSDELaw (A_tilde 1) (B 1) score1 q1 =
        multivariateGaussian 0 ((21 / 16 : ℝ) • 1) := by
    rw [hq1_eq]
    dsimp only [q0]
    rw [proposedReverseSDELaw_gaussian (A_tilde 1) (B 1) Matrix.PosDef.one]
    congr 1
    refine finOne_matrix_ext ?_
    simp [h1mA, hBB1, Matrix.mul_apply]
    norm_num
  have hode_eq :
      proposedReverseODELaw (A_tilde 1) (B 1) score1 q1 =
        multivariateGaussian 0 ((81 / 64 : ℝ) • 1) := by
    rw [hq1_eq]
    dsimp only [q0]
    rw [proposedReverseODELaw_gaussian (A_tilde 1) (B 1) Matrix.PosDef.one]
    congr 1
    refine finOne_matrix_ext ?_
    simp [h1mA, hBB1, Matrix.mul_apply]
    norm_num
  refine ⟨hq1_eq, hsde_eq, hode_eq, ?_, ?_⟩
  · rw [hsde_eq]
    exact multivariateGaussian_smul_one_ne_one (by norm_num) (by norm_num)
  · rw [hode_eq]
    exact multivariateGaussian_smul_one_ne_one (by norm_num) (by norm_num)

/-- Formal disproof of `prop:reverse_sde` and `thm:proposed_denoising` even when `Ã = 0` (where
`(I - Ã) = (I + Ã)⁻¹ = I`) and `B = I`: starting from `q⁰ = N(0, I)`, the forward step gives
`q¹ = N(0, 2 I)`, whereas the paper's reverse SDE gives `N(0, (3/2) I) ≠ q⁰` and the paper's
reverse ODE gives `N(0, (9/8) I) ≠ q⁰`. -/
theorem thm_proposed_denoising_refuted :
    let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let q0 : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
    let q1 : Measure (EuclideanSpace ℝ (Fin 1)) := forwardStepMeasure (1 + A_tilde 0) (B 0) q0
    let score1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun y => ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) z)) y
    q1 = multivariateGaussian 0 ((2 : ℝ) • 1) ∧
    proposedReverseSDELaw (A_tilde 1) (B 1) score1 q1 =
      multivariateGaussian 0 ((3 / 2 : ℝ) • 1) ∧
    proposedReverseODELaw (A_tilde 1) (B 1) score1 q1 =
      multivariateGaussian 0 ((9 / 8 : ℝ) • 1) ∧
    proposedReverseSDELaw (A_tilde 1) (B 1) score1 q1 ≠ q0 ∧
    proposedReverseODELaw (A_tilde 1) (B 1) score1 q1 ≠ q0 := by
  let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
  let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
  let q0 : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let q1 : Measure (EuclideanSpace ℝ (Fin 1)) := forwardStepMeasure (1 + A_tilde 0) (B 0) q0
  let score1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun y => ∇ (fun z => Real.log (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) z)) y
  have hq1_eq : q1 = multivariateGaussian 0 ((2 : ℝ) • 1) := by
    dsimp only [q1, q0, A_tilde, B]
    rw [forwardStepMeasure_multivariateGaussian_zero _ _ Matrix.PosSemidef.one]
    congr 1
    refine finOne_matrix_ext ?_
    simp
    norm_num
  have h2pd : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h2inv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
    rw [inv_smul_one (by norm_num)]
    norm_num
  have hsde_eq :
      proposedReverseSDELaw (A_tilde 1) (B 1) score1 q1 =
        multivariateGaussian 0 ((3 / 2 : ℝ) • 1) := by
    rw [hq1_eq, proposedReverseSDELaw_gaussian (A_tilde 1) (B 1) h2pd]
    congr 1
    refine finOne_matrix_ext ?_
    simp [A_tilde, B, h2inv, Matrix.mul_apply]
    norm_num
  have hode_eq :
      proposedReverseODELaw (A_tilde 1) (B 1) score1 q1 =
        multivariateGaussian 0 ((9 / 8 : ℝ) • 1) := by
    rw [hq1_eq, proposedReverseODELaw_gaussian (A_tilde 1) (B 1) h2pd]
    congr 1
    refine finOne_matrix_ext ?_
    simp [A_tilde, B, h2inv, Matrix.mul_apply]
    norm_num
  refine ⟨hq1_eq, hsde_eq, hode_eq, ?_, ?_⟩
  · rw [hsde_eq]
    exact multivariateGaussian_smul_one_ne_one (by norm_num) (by norm_num)
  · rw [hode_eq]
    exact multivariateGaussian_smul_one_ne_one (by norm_num) (by norm_num)

end ReverseDiffusionRefutations

section MPPIAndReverseRepairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Large-sample MPPI policy expectation (`eq:mppi`, `main.tex:771`) under Gaussian sampling
proposal `N(m, Sigma_prop)` weighted by target density `s0`. -/
noncomputable def mppiLargeSampleLimit (s0 : EuclideanSpace ℝ ι → ℝ)
    (m : EuclideanSpace ℝ ι) (Sigma_prop : Matrix ι ι ℝ) : EuclideanSpace ℝ ι :=
  (∫ u₀, s0 u₀ ∂(multivariateGaussian m Sigma_prop))⁻¹ •
    ∫ u₀, s0 u₀ • u₀ ∂(multivariateGaussian m Sigma_prop)

private lemma mppiLargeSampleLimit_stdGaussian_prior {b : ℝ} (hb : 0 < b)
    (m : EuclideanSpace ℝ ι) :
    mppiLargeSampleLimit (multivariateGaussianPDFReal 0 1) m (b • 1) = (1 + b)⁻¹ • m := by
  have hb_pd : (b • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hb
  have hwith :
      multivariateGaussian m (b • (1 : Matrix ι ι ℝ)) =
        volume.withDensity
          (fun u₀ => ENNReal.ofReal (multivariateGaussianPDFReal m (b • 1) u₀)) := by
    rw [multivariateGaussian_eq_withDensity hb_pd m]
    congr 1
    ext u₀
    rw [multivariateGaussianPDF_def]
  rw [mppiLargeSampleLimit, hwith]
  have hden :
      (∫ u₀, multivariateGaussianPDFReal 0 1 u₀ ∂(volume.withDensity fun u₀ =>
          ENNReal.ofReal (multivariateGaussianPDFReal m (b • 1) u₀))) =
        multivariateGaussianPDFReal 0 ((1 + b) • 1) m := by
    rw [integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
    have hfun :
        (fun u₀ : EuclideanSpace ℝ ι =>
          multivariateGaussianPDFReal m (b • 1) u₀ • multivariateGaussianPDFReal 0 1 u₀) =
        fun u₀ =>
          multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) u₀ *
            multivariateGaussianPDFReal m (b • 1) u₀ := by
      ext u₀
      simp [one_smul, smul_eq_mul, mul_comm]
    rw [hfun, integral_multivariateGaussianPDFReal_smul_one_mul one_pos hb 0 m]
  have hnum :
      (∫ u₀, multivariateGaussianPDFReal 0 1 u₀ • u₀ ∂(volume.withDensity fun u₀ =>
          ENNReal.ofReal (multivariateGaussianPDFReal m (b • 1) u₀))) =
        multivariateGaussianPDFReal 0 ((1 + b) • 1) m • (((1⁻¹ + b⁻¹)⁻¹ * b⁻¹) • m) := by
    rw [integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
    have hfun :
        (fun u₀ : EuclideanSpace ℝ ι =>
          multivariateGaussianPDFReal m (b • 1) u₀ •
            (multivariateGaussianPDFReal 0 1 u₀ • u₀)) =
        fun u₀ =>
          (multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) u₀ *
            multivariateGaussianPDFReal m (b • 1) u₀) • u₀ := by
      ext u₀
      rw [smul_smul, one_smul, mul_comm]
    rw [hfun, integral_multivariateGaussianPDFReal_smul_one_mul_smul one_pos hb 0 m]
    simp only [smul_zero, zero_add, smul_smul]
  rw [hden, hnum]
  have hZ_pd : ((1 + b) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by linarith)
  have hZ_ne : multivariateGaussianPDFReal 0 ((1 + b) • 1) m ≠ 0 :=
    (multivariateGaussianPDFReal_pos hZ_pd.det_pos 0 m).ne'
  rw [smul_smul, inv_mul_cancel₀ hZ_ne, one_smul]
  congr 1
  have h1b : 1 + b ≠ 0 := by linarith
  field_simp [hb.ne', h1b]
  ring

private lemma noisyMarginalDensity_stdGaussian_finOne {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : EuclideanSpace ℝ (Fin 1)) :
    noisyMarginalDensity (multivariateGaussianPDFReal 0 1) (a • 1) (b • 1) u =
      multivariateGaussianPDFReal 0 ((a ^ 2 + b) • 1) u := by
  have hS_pd : (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hb
  have hA_det : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = a := by simp
  have hA_ne : (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det ≠ 0 := by
    rw [hA_det]; exact ha.ne'
  have h_reparam :
      reparamCov (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (b • 1) = (b / a ^ 2) • 1 := by
    rw [reparamCov_def, inv_smul_one ha.ne']
    refine finOne_matrix_ext ?_
    simp [Matrix.mul_apply]
    ring
  have hAinv_u :
      ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin u = a⁻¹ • u := by
    rw [inv_smul_one ha.ne', map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq]
  have hfun :
      (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
        multivariateGaussianPDFReal ((a • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin y₀)
          (b • 1) u * multivariateGaussianPDFReal 0 1 y₀) =
      fun y₀ =>
        a⁻¹ * (multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
          multivariateGaussianPDFReal (a⁻¹ • u) ((b / a ^ 2) • 1) y₀) := by
    ext y₀
    rw [multivariateGaussianPDFReal_reparam hS_pd hA_ne u y₀, hA_det, abs_of_pos ha,
      hAinv_u, h_reparam, one_smul]
    ring
  have hba_pos : 0 < b / a ^ 2 := div_pos hb (sq_pos_of_pos ha)
  rw [noisyMarginalDensity_def, hfun, integral_const_mul,
    integral_multivariateGaussianPDFReal_smul_one_mul one_pos hba_pos 0 (a⁻¹ • u)]
  have h1ba : 0 < 1 + b / a ^ 2 := by positivity
  have ha2b : 0 < a ^ 2 + b := by positivity
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_smul, Matrix.det_one, pow_one, mul_one,
    sub_zero]
  have h_pref :
      a⁻¹ * ((2 * π) ^ (-(1 : ℝ) / 2) * (1 + b / a ^ 2) ^ (-(1 : ℝ) / 2)) =
        (2 * π) ^ (-(1 : ℝ) / 2) * (a ^ 2 + b) ^ (-(1 : ℝ) / 2) := by
    have ha2 : (a ^ 2) ^ (-(1 : ℝ) / 2) = a⁻¹ := by
      rw [neg_div, Real.rpow_neg (sq_nonneg a), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
    calc a⁻¹ * ((2 * π) ^ (-(1 : ℝ) / 2) * (1 + b / a ^ 2) ^ (-(1 : ℝ) / 2))
        = (2 * π) ^ (-(1 : ℝ) / 2) *
            ((a ^ 2) ^ (-(1 : ℝ) / 2) * (1 + b / a ^ 2) ^ (-(1 : ℝ) / 2)) := by
          rw [ha2]; ring
      _ = (2 * π) ^ (-(1 : ℝ) / 2) * (a ^ 2 * (1 + b / a ^ 2)) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.mul_rpow (sq_nonneg a) h1ba.le]
      _ = (2 * π) ^ (-(1 : ℝ) / 2) * (a ^ 2 + b) ^ (-(1 : ℝ) / 2) := by
          congr 2
          field_simp [ha.ne']
  have h_quad :
      ⟪a⁻¹ • u, ((1 + b / a ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin
          (a⁻¹ • u)⟫_ℝ =
        ⟪u, ((a ^ 2 + b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin u⟫_ℝ := by
    rw [inv_smul_one h1ba.ne', inv_smul_one ha2b.ne']
    simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnum : a⁻¹ * ((1 + b / a ^ 2)⁻¹ * (a⁻¹ * ‖u‖ ^ 2)) = (a ^ 2 + b)⁻¹ * ‖u‖ ^ 2 := by
      field_simp [ha.ne', h1ba.ne', ha2b.ne']
    exact hnum
  rw [h_quad]
  calc a⁻¹ * ((2 * π) ^ (-(1 : ℝ) / 2) * (1 + b / a ^ 2) ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪u, ((a ^ 2 + b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin u⟫_ℝ / 2))
      = (a⁻¹ * ((2 * π) ^ (-(1 : ℝ) / 2) * (1 + b / a ^ 2) ^ (-(1 : ℝ) / 2))) *
          Real.exp
            (-⟪u, ((a ^ 2 + b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin u⟫_ℝ / 2) := by
          ring
    _ = (2 * π) ^ (-(1 : ℝ) / 2) * (a ^ 2 + b) ^ (-(1 : ℝ) / 2) *
          Real.exp
            (-⟪u, ((a ^ 2 + b) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin u⟫_ℝ / 2) := by
          rw [h_pref]

/-- Formal disproof of the MPPI reduction (`lem:mppi`, `eq:mppi`, `main.tex:768-804`) under its
literal assumption `N_d = 1`, `Ã^τ = I`: on `Fin 1` with `B = I` and `s⁰ = N(0, I)` at `u = (1)`,
the exact ODE step (`-(1/10) u`), the paper's IS-score ODE step (`-(2/5) u`), the MPPI formula
with `(1/2) B Bᵀ` (`(2/3) u`), and the proof's unit-variance MPPI formula with `B Bᵀ` (`(1/2) u`)
are four pairwise distinct vectors. -/
theorem lem_mppi_literal_refuted :
    let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let Abar : Matrix (Fin 1) (Fin 1) ℝ := cumForwardMat A_tilde 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := forwardCov A_tilde B 1
    let s0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let odeExact :=
      proposedReverseODEMap (A_tilde 1) (B 1)
        (fun y => ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) y) u
    let odeIS :=
      proposedReverseODEMap (A_tilde 1) (B 1) (proposedISScore s0 Abar S) u
    let mppiHalf := mppiLargeSampleLimit s0 u ((1 / 2 : ℝ) • (B 1 * (B 1).transpose))
    let mppiFull := mppiLargeSampleLimit s0 u (B 1 * (B 1).transpose)
    odeExact = (-(1 / 10 : ℝ)) • u ∧
    odeIS = (-(2 / 5 : ℝ)) • u ∧
    mppiHalf = (2 / 3 : ℝ) • u ∧
    mppiFull = (1 / 2 : ℝ) • u ∧
    odeExact ≠ mppiHalf ∧ odeExact ≠ mppiFull ∧ odeIS ≠ mppiHalf ∧ odeExact ≠ odeIS := by
  let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
  let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
  let Abar : Matrix (Fin 1) (Fin 1) ℝ := cumForwardMat A_tilde 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := forwardCov A_tilde B 1
  let s0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hAbar : Abar = (2 : ℝ) • 1 := by
    simp only [Abar, A_tilde, cumForwardMat_succ, cumForwardMat_zero, Matrix.mul_one]
    rw [← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
  have hS : S = 1 := by
    simp [S, B, forwardCov_succ, forwardCov_zero]
  have hS1 : S = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hS, one_smul]
  have h_marg_fun :
      (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) =
        fun z => Real.log (multivariateGaussianPDFReal 0 ((5 : ℝ) • 1) z) := by
    ext z
    dsimp only [s0]
    rw [hAbar, hS1,
      noisyMarginalDensity_stdGaussian_finOne (a := 2) (b := 1) (by norm_num) one_pos z]
    norm_num
  have h5pd : ((5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h_grad_exact :
      ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) u = (-(1 / 5 : ℝ)) • u := by
    rw [h_marg_fun, (gaussian_grad_log_pdf h5pd u).2, inv_smul_one (by norm_num)]
    simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      neg_smul]
    congr 1
    norm_num
  have h_odeExact :
      proposedReverseODEMap (A_tilde 1) (B 1)
          (fun y => ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) y) u =
        (-(1 / 10 : ℝ)) • u := by
    rw [proposedReverseODEMap, h_grad_exact]
    simp only [A_tilde, B, sub_self, map_zero, LinearMap.zero_apply, zero_add,
      Matrix.transpose_one, Matrix.mul_one, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
      smul_smul]
    congr 1
    norm_num
  have h_is_score : proposedISScore s0 Abar S u = (-(4 / 5 : ℝ)) • u := by
    rw [proposedISScore_def, proposedISCov_def, hAbar, hS]
    have hAbar_inv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
      rw [inv_smul_one (by norm_num)]
      norm_num
    have hIS_cov :
        ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).transpose * 1⁻¹ *
          ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = (4 : ℝ) • 1 := by
      refine finOne_matrix_ext ?_
      simp [Matrix.mul_apply]
      norm_num
    have h4pd : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    have hu_half : (((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin u =
        (1 / 2 : ℝ) • u := by
      rw [hAbar_inv]
      simp [Matrix.toLpLin_one]
    rw [hIS_cov, hu_half]
    have hwith :
        multivariateGaussian ((1 / 2 : ℝ) • u) ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          volume.withDensity
            (fun y₀ => ENNReal.ofReal
              (multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀)) := by
      rw [multivariateGaussian_eq_withDensity h4pd _]
      congr 1
      ext y₀
      rw [multivariateGaussianPDF_def]
    rw [hwith]
    have hden :
        (∫ y₀, s0 y₀ ∂(volume.withDensity fun y₀ =>
            ENNReal.ofReal (multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀))) =
          multivariateGaussianPDFReal 0 ((5 : ℝ) • 1) ((1 / 2 : ℝ) • u) := by
      rw [integral_withDensity_ofReal
        (measurable_multivariateGaussianPDFReal _ _).aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
      have hfun :
          (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
            multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀ • s0 y₀) =
          fun y₀ =>
            multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
              multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀ := by
        ext y₀
        simp [s0, one_smul, smul_eq_mul, mul_comm]
      rw [hfun, integral_multivariateGaussianPDFReal_smul_one_mul one_pos (by norm_num) 0
        ((1 / 2 : ℝ) • u)]
      norm_num
    have hnum :
        (∫ y₀, s0 y₀ • ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin y₀
            ∂(volume.withDensity fun y₀ =>
              ENNReal.ofReal
                (multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀))) =
          multivariateGaussianPDFReal 0 ((5 : ℝ) • 1) ((1 / 2 : ℝ) • u) •
            ((1 / 5 : ℝ) • u) := by
      rw [integral_withDensity_ofReal
        (measurable_multivariateGaussianPDFReal _ _).aemeasurable
        (ae_of_all _ (multivariateGaussianPDFReal_nonneg _ _))]
      have hpull :
          (fun y₀ : EuclideanSpace ℝ (Fin 1) =>
            multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀ •
              (s0 y₀ • ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin y₀)) =
          fun y₀ =>
            (2 : ℝ) • ((multivariateGaussianPDFReal 0 ((1 : ℝ) • 1) y₀ *
              multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀) • y₀) := by
        ext y₀
        simp only [s0, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe,
          id_eq, one_smul, smul_smul]
        have hs :
            multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀ *
                (multivariateGaussianPDFReal 0 1 y₀ * 2) =
              2 * (multivariateGaussianPDFReal 0 1 y₀ *
                multivariateGaussianPDFReal ((1 / 2 : ℝ) • u) ((4 : ℝ) • 1) y₀) := by
          ring
        rw [hs]
      rw [hpull, integral_smul,
        integral_multivariateGaussianPDFReal_smul_one_mul_smul one_pos (by norm_num) 0
          ((1 / 2 : ℝ) • u)]
      simp only [smul_zero, zero_add, smul_smul]
      rw [show (1 : ℝ) + 4 = 5 by norm_num]
      refine congrArg (· • u) ?_
      norm_num
      ring
    rw [hden, hnum]
    have hZ_ne : multivariateGaussianPDFReal 0 ((5 : ℝ) • 1) ((1 / 2 : ℝ) • u) ≠ 0 :=
      (multivariateGaussianPDFReal_pos h5pd.det_pos 0 ((1 / 2 : ℝ) • u)).ne'
    rw [smul_smul, inv_mul_cancel₀ hZ_ne, one_smul]
    simp only [inv_one, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, ← neg_one_smul ℝ u,
      ← add_smul]
    congr 1
    norm_num
  have h_odeIS :
      proposedReverseODEMap (A_tilde 1) (B 1) (proposedISScore s0 Abar S) u =
        (-(2 / 5 : ℝ)) • u := by
    rw [proposedReverseODEMap, h_is_score]
    simp only [A_tilde, B, sub_self, map_zero, LinearMap.zero_apply, zero_add,
      Matrix.transpose_one, Matrix.mul_one, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
      smul_smul]
    congr 1
    norm_num
  have h_mppiHalf :
      mppiLargeSampleLimit s0 u ((1 / 2 : ℝ) • (B 1 * (B 1).transpose)) = (2 / 3 : ℝ) • u := by
    dsimp only [s0, B]
    rw [Matrix.transpose_one, Matrix.mul_one,
      mppiLargeSampleLimit_stdGaussian_prior (b := 1 / 2) (by norm_num) u]
    congr 1
    norm_num
  have h_mppiFull :
      mppiLargeSampleLimit s0 u (B 1 * (B 1).transpose) = (1 / 2 : ℝ) • u := by
    have hBB1 : B 1 * (B 1).transpose = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [B]
    dsimp only [s0]
    rw [hBB1, mppiLargeSampleLimit_stdGaussian_prior (b := 1) one_pos u]
    congr 1
    norm_num
  refine ⟨h_odeExact, h_odeIS, h_mppiHalf, h_mppiFull, ?_, ?_, ?_, ?_⟩
  · rw [h_odeExact, h_mppiHalf]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0
  · rw [h_odeExact, h_mppiFull]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0
  · rw [h_odeIS, h_mppiHalf]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0
  · rw [h_odeExact, h_odeIS]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0

/-- Formal disproof of the MPPI reduction (`lem:mppi`, `main.tex:769-803`) even after replacing
`Ã^τ = I` with `Ã^τ = 0` (`I - Ã = I = I + Ã`): on `Fin 1` with `B = I`, `s⁰ = N(0, I)`,
`u = (1)`, the ODE step yields `(3/4) u`, whereas `eq:mppi` with covariance `(1/2) B Bᵀ` yields
`(2/3) u` and with covariance `B Bᵀ` yields `(1/2) u`. -/
theorem lem_mppi_A_zero_refuted :
    let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let Abar : Matrix (Fin 1) (Fin 1) ℝ := cumForwardMat A_tilde 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := forwardCov A_tilde B 1
    let s0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    let odeExact :=
      proposedReverseODEMap (A_tilde 1) (B 1)
        (fun y => ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) y) u
    let mppiHalf := mppiLargeSampleLimit s0 u ((1 / 2 : ℝ) • (B 1 * (B 1).transpose))
    let mppiFull := mppiLargeSampleLimit s0 u (B 1 * (B 1).transpose)
    odeExact = (3 / 4 : ℝ) • u ∧
    mppiHalf = (2 / 3 : ℝ) • u ∧
    mppiFull = (1 / 2 : ℝ) • u ∧
    odeExact ≠ mppiHalf ∧ odeExact ≠ mppiFull ∧ mppiHalf ≠ mppiFull := by
  let A_tilde : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
  let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
  let Abar : Matrix (Fin 1) (Fin 1) ℝ := cumForwardMat A_tilde 1
  let S : Matrix (Fin 1) (Fin 1) ℝ := forwardCov A_tilde B 1
  let s0 : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hAbar : Abar = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [Abar, A_tilde, cumForwardMat_succ, cumForwardMat_zero]
  have hS : S = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [S, B, forwardCov_succ, forwardCov_zero]
  have h_marg_fun :
      (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) =
        fun z => Real.log (multivariateGaussianPDFReal 0 ((2 : ℝ) • 1) z) := by
    ext z
    dsimp only [s0]
    rw [hAbar, hS, noisyMarginalDensity_stdGaussian_finOne (a := 1) (b := 1) one_pos one_pos z]
    norm_num
  have h2pd : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have h_grad_exact :
      ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) u = (-(1 / 2 : ℝ)) • u := by
    rw [h_marg_fun, (gaussian_grad_log_pdf h2pd u).2, inv_smul_one (by norm_num)]
    simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      neg_smul]
    congr 1
    norm_num
  have h_odeExact :
      proposedReverseODEMap (A_tilde 1) (B 1)
          (fun y => ∇ (fun z => Real.log (noisyMarginalDensity s0 Abar S z)) y) u =
        (3 / 4 : ℝ) • u := by
    rw [proposedReverseODEMap, h_grad_exact]
    simp only [A_tilde, B, sub_zero, Matrix.toLpLin_one, LinearMap.id_coe, id_eq,
      Matrix.transpose_one, Matrix.mul_one, smul_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h_mppiHalf :
      mppiLargeSampleLimit s0 u ((1 / 2 : ℝ) • (B 1 * (B 1).transpose)) = (2 / 3 : ℝ) • u := by
    dsimp only [s0, B]
    rw [Matrix.transpose_one, Matrix.mul_one,
      mppiLargeSampleLimit_stdGaussian_prior (b := 1 / 2) (by norm_num) u]
    congr 1
    norm_num
  have h_mppiFull :
      mppiLargeSampleLimit s0 u (B 1 * (B 1).transpose) = (1 / 2 : ℝ) • u := by
    have hBB1 : B 1 * (B 1).transpose = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [B]
    dsimp only [s0]
    rw [hBB1, mppiLargeSampleLimit_stdGaussian_prior (b := 1) one_pos u]
    congr 1
    norm_num
  refine ⟨h_odeExact, h_mppiHalf, h_mppiFull, ?_, ?_, ?_⟩
  · rw [h_odeExact, h_mppiHalf]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0
  · rw [h_odeExact, h_mppiFull]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0
  · rw [h_mppiHalf, h_mppiFull]
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
    simp [u] at h0
    norm_num at h0

private lemma coercive_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : EuclideanSpace ℝ ι, c * ‖z‖ ^ 2 ≤ ⟪z, M.toEuclideanLin z⟫_ℝ := by
  by_cases hne : Nonempty ι
  · have h_nonempty : (Metric.sphere (0 : EuclideanSpace ℝ ι) 1).Nonempty := by
      let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ => (1 : ℝ)
      have hv0 : v ≠ 0 := by
        intro hv
        have h0 := congrArg (fun x => x (Classical.arbitrary ι)) hv
        simp [v] at h0
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hcont : Continuous fun z : EuclideanSpace ℝ ι => ⟪z, M.toEuclideanLin z⟫_ℝ :=
      continuous_id.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.congr fun z => by
        simp [Matrix.toEuclideanCLM_apply])
    obtain ⟨z_min, hz_mem, hz_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn h_nonempty hcont.continuousOn
    have hz_norm : ‖z_min‖ = 1 := by simpa [Metric.mem_sphere] using hz_mem
    have hz_ne : z_min.ofLp ≠ 0 := by
      intro hz0
      have hz0' : z_min = 0 := WithLp.ofLp_injective 2 hz0
      simp [hz0'] at hz_norm
    have hdot_eq : ∀ w : EuclideanSpace ℝ ι,
        ⟪w, M.toEuclideanLin w⟫_ℝ = dotProduct w.ofLp (M.mulVec w.ofLp) := by
      intro w
      simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec, mul_comm]
    have hc_pos : 0 < ⟪z_min, M.toEuclideanLin z_min⟫_ℝ := by
      rw [hdot_eq]
      simpa using hM.dotProduct_mulVec_pos hz_ne
    refine ⟨⟪z_min, M.toEuclideanLin z_min⟫_ℝ, hc_pos, fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · let w : EuclideanSpace ℝ ι := ‖z‖⁻¹ • z
      have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      have hmin_w : ⟪z_min, M.toEuclideanLin z_min⟫_ℝ ≤ ⟪w, M.toEuclideanLin w⟫_ℝ :=
        hz_min hw_mem
      have hw_quad : ⟪w, M.toEuclideanLin w⟫_ℝ = (‖z‖ ^ 2)⁻¹ * ⟪z, M.toEuclideanLin z⟫_ℝ := by
        simp only [w, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hw_quad] at hmin_w
      have hsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hmul := mul_le_mul_of_nonneg_right hmin_w hsq_pos.le
      rw [mul_assoc, mul_comm ⟪z, M.toEuclideanLin z⟫_ℝ (‖z‖ ^ 2), ← mul_assoc,
        inv_mul_cancel₀ hsq_pos.ne', one_mul] at hmul
      exact hmul
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]

private lemma exp_norm_bound {c : ℝ} (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    r * Real.exp (-c * r ^ 2) ≤ max 1 c⁻¹ := by
  by_cases hr1 : r ≤ 1
  · have hexp : Real.exp (-c * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg r]
    exact (mul_le_mul hr1 hexp (Real.exp_nonneg _) zero_le_one).trans (by simp)
  · have hr1' : 1 ≤ r := le_of_not_ge hr1
    have hrr : r ≤ r ^ 2 := by nlinarith
    have hexp_bound : c * r ^ 2 * Real.exp (-c * r ^ 2) ≤ 1 := by
      set u : ℝ := c * r ^ 2
      have hexp_ge : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
      calc c * r ^ 2 * Real.exp (-c * r ^ 2) = u * Real.exp (-u) := by rw [← neg_mul]
        _ = u / Real.exp u := by rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (Real.exp_pos u)).mpr hexp_ge
    have h1 : r * Real.exp (-c * r ^ 2) ≤ c⁻¹ * (c * r ^ 2 * Real.exp (-c * r ^ 2)) := by
      have hle : r ≤ c⁻¹ * (c * r ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        exact hrr
      exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans_eq (by ring)
    exact (h1.trans (mul_le_mul_of_nonneg_left hexp_bound (inv_nonneg.mpr hc.le))).trans
      (by simp)

/-- Exact Tweedie posterior-mean identity: for any invertible forward matrix `F` (`det F ≠ 0`),
positive-definite noise covariance `S`, and nonnegative integrable prior `q0` with positive
mass, `F⁻¹ (y + S ∇ log q¹(y)) = E[y₀ | y¹ = y]`. -/
theorem tweedie_posteriorMean_identity {q0 : EuclideanSpace ℝ ι → ℝ} {F S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hF : F.det ≠ 0) (hq_nn : ∀ y₀, 0 ≤ q0 y₀) (hq_int : Integrable q0)
    (hq_pos : 0 < ∫ y₀, q0 y₀) (y : EuclideanSpace ℝ ι) :
    F⁻¹.toEuclideanLin
        (y + S.toEuclideanLin (∇ (fun z => Real.log (noisyMarginalDensity q0 F S z)) y)) =
      (noisyMarginalDensity q0 F S y)⁻¹ •
        ∫ y₀ : EuclideanSpace ℝ ι,
          (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀ := by
  rw [(prop_score_function hS hq_nn hq_int hq_pos y).2]
  have hS_inv :
      ∀ v : EuclideanSpace ℝ ι, S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := fun v => by
    simpa [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hS.det_pos.ne' v
  have hinner :
      y + S.toEuclideanLin (-S⁻¹.toEuclideanLin y +
        S⁻¹.toEuclideanLin ((noisyMarginalDensity q0 F S y)⁻¹ •
          noisyPosteriorFirstMoment q0 F S y)) =
        (noisyMarginalDensity q0 F S y)⁻¹ • noisyPosteriorFirstMoment q0 F S y := by
    rw [map_add, map_neg, hS_inv, hS_inv, add_neg_cancel_left]
  rw [hinner, map_smul]
  have hint_y0 :
      Integrable (fun y₀ : EuclideanSpace ℝ ι =>
        (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀) volume := by
    let Finv := Matrix.toEuclideanCLM (𝕜 := ℝ) F⁻¹
    obtain ⟨c, hc, hc_quad⟩ := coercive_posDef hS.inv
    have hSdet : 0 < S.det := hS.det_pos
    let C_S : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    let M : ℝ := max 1 (c / 2)⁻¹
    let C_bound : ℝ := C_S * ‖Finv‖ * (‖y‖ + M)
    have hC_nn : 0 ≤ C_S := by positivity
    have hcont_g : Continuous fun y₀ : EuclideanSpace ℝ ι =>
        multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y := by
      simp only [multivariateGaussianPDFReal_def]
      refine continuous_const.mul (Real.continuous_exp.comp ?_)
      refine Continuous.div_const (Continuous.neg ?_) 2
      have hdiff : Continuous fun y₀ : EuclideanSpace ℝ ι => y - F.toEuclideanLin y₀ :=
        continuous_const.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) F).continuous.congr fun y₀ => by
          simp [Matrix.toEuclideanCLM_apply])
      exact hdiff.inner (((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.congr fun w => by
        simp [Matrix.toEuclideanCLM_apply]).comp hdiff)
    have hmeas : AEStronglyMeasurable
        (fun y₀ : EuclideanSpace ℝ ι =>
          (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀) volume := by
      have hrew :
          (fun y₀ : EuclideanSpace ℝ ι =>
            (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀) =
          fun y₀ => q0 y₀ • (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y • y₀) := by
        ext y₀; simp [smul_smul, mul_comm]
      rw [hrew]
      exact hq_int.aestronglyMeasurable.smul (hcont_g.smul continuous_id).aestronglyMeasurable
    refine (hq_int.const_mul C_bound).mono' hmeas (ae_of_all _ fun y₀ => ?_)
    have hy0_eq : y₀ = Finv (F.toEuclideanLin y₀) := by
      have hF_inv : F⁻¹.toEuclideanLin (F.toEuclideanLin y₀) = y₀ := by
        have hF_unit : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.nonsing_inv_mul F hF_unit, Matrix.toLpLin_one, LinearMap.id_coe, id_eq]
      simpa [Finv, Matrix.toEuclideanCLM_apply] using hF_inv.symm
    have hnorm_y0 : ‖y₀‖ ≤ ‖Finv‖ * (‖y‖ + ‖y - F.toEuclideanLin y₀‖) := by
      calc ‖y₀‖ = ‖Finv (F.toEuclideanLin y₀)‖ := by rw [← hy0_eq]
        _ ≤ ‖Finv‖ * ‖F.toEuclideanLin y₀‖ := Finv.le_opNorm _
        _ ≤ ‖Finv‖ * (‖y‖ + ‖y - F.toEuclideanLin y₀‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ‖F.toEuclideanLin y₀‖ = ‖y - (y - F.toEuclideanLin y₀)‖ := by abel_nf
            _ ≤ ‖y‖ + ‖y - F.toEuclideanLin y₀‖ := norm_sub_le _ _
    have hpdf_le_const : multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y ≤ C_S := by
      have hquad_nn :
          0 ≤ ⟪y - F.toEuclideanLin y₀, S⁻¹.toEuclideanLin (y - F.toEuclideanLin y₀)⟫_ℝ :=
        le_trans (mul_nonneg hc.le (sq_nonneg _)) (hc_quad _)
      rw [multivariateGaussianPDFReal_def]
      exact mul_le_of_le_one_right hC_nn (Real.exp_le_one_iff.mpr (by linarith))
    have hpdf_norm :
        multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y *
            ‖y - F.toEuclideanLin y₀‖ ≤ C_S * M := by
      have hquad_le :
          (c / 2) * ‖y - F.toEuclideanLin y₀‖ ^ 2 ≤
            ⟪y - F.toEuclideanLin y₀, S⁻¹.toEuclideanLin (y - F.toEuclideanLin y₀)⟫_ℝ / 2 := by
        have := div_le_div_of_nonneg_right (hc_quad (y - F.toEuclideanLin y₀))
          (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hexp_le :
          Real.exp (-⟪y - F.toEuclideanLin y₀,
              S⁻¹.toEuclideanLin (y - F.toEuclideanLin y₀)⟫_ℝ / 2) ≤
            Real.exp (-(c / 2) * ‖y - F.toEuclideanLin y₀‖ ^ 2) := by
        rw [Real.exp_le_exp]; linarith
      have hpdf_le : multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y ≤
          C_S * Real.exp (-(c / 2) * ‖y - F.toEuclideanLin y₀‖ ^ 2) := by
        rw [multivariateGaussianPDFReal_def]
        exact mul_le_mul_of_nonneg_left hexp_le hC_nn
      calc multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * ‖y - F.toEuclideanLin y₀‖
          ≤ (C_S * Real.exp (-(c / 2) * ‖y - F.toEuclideanLin y₀‖ ^ 2)) *
              ‖y - F.toEuclideanLin y₀‖ := mul_le_mul_of_nonneg_right hpdf_le (norm_nonneg _)
        _ = C_S * (‖y - F.toEuclideanLin y₀‖ *
              Real.exp (-(c / 2) * ‖y - F.toEuclideanLin y₀‖ ^ 2)) := by ring
        _ ≤ C_S * M :=
          mul_le_mul_of_nonneg_left (exp_norm_bound (half_pos hc) _ (norm_nonneg _)) hC_nn
    have hprod_bound :
        multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * ‖y₀‖ ≤ C_bound := by
      calc multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * ‖y₀‖
          ≤ multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y *
              (‖Finv‖ * (‖y‖ + ‖y - F.toEuclideanLin y₀‖)) :=
            mul_le_mul_of_nonneg_left hnorm_y0 (multivariateGaussianPDFReal_nonneg _ _ _)
        _ = ‖Finv‖ * (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * ‖y‖ +
              multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y *
                ‖y - F.toEuclideanLin y₀‖) := by ring
        _ ≤ ‖Finv‖ * (C_S * ‖y‖ + C_S * M) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right hpdf_le_const (norm_nonneg _)) hpdf_norm)
              (norm_nonneg _)
        _ = C_bound := by simp only [C_bound]; ring
    simp only [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ _) (hq_nn y₀))]
    calc multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀ * ‖y₀‖
        = (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * ‖y₀‖) * q0 y₀ := by ring
      _ ≤ C_bound * q0 y₀ := mul_le_mul_of_nonneg_right hprod_bound (hq_nn y₀)
  have hF_pull :
      F⁻¹.toEuclideanLin (noisyPosteriorFirstMoment q0 F S y) =
        ∫ y₀ : EuclideanSpace ℝ ι,
          (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀ := by
    let Finv := Matrix.toEuclideanCLM (𝕜 := ℝ) F⁻¹
    have hrew :
        noisyPosteriorFirstMoment q0 F S y =
          ∫ y₀ : EuclideanSpace ℝ ι,
            (Matrix.toEuclideanCLM (𝕜 := ℝ) F)
              ((multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀) := by
      rw [noisyPosteriorFirstMoment_def]
      refine integral_congr_ae (ae_of_all _ fun y₀ => ?_)
      simp [Matrix.toEuclideanCLM_apply]
    rw [hrew, (Matrix.toEuclideanCLM (𝕜 := ℝ) F).integral_comp_comm hint_y0]
    change Finv ((Matrix.toEuclideanCLM (𝕜 := ℝ) F)
      (∫ y₀, (multivariateGaussianPDFReal (F.toEuclideanLin y₀) S y * q0 y₀) • y₀)) = _
    have hF_unit : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
    simp only [Finv, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul F hF_unit, Matrix.toLpLin_one,
      LinearMap.id_coe, id_eq]
  rw [hF_pull]

/-- Exact repair of the MPPI reduction (`lem:mppi`): when `Ã = 0` (`Ā = I`) and `S = B Bᵀ` is
positive definite, replacing the paper's `proposedReverseODEMap` (`(1/2) B Bᵀ`) by the full
single-step Tweedie posterior mean `u + (B Bᵀ) ∇ log s¹(u)` reproduces
`mppiLargeSampleLimit s0 u (B Bᵀ)` identically for every nonnegative integrable target `s0`. -/
theorem tweedie_denoiser_eq_mppi {s0 : EuclideanSpace ℝ ι → ℝ} {B : Matrix ι ι ℝ}
    (hS : (B * B.transpose).PosDef) (hs_nn : ∀ u₀, 0 ≤ s0 u₀) (hs_int : Integrable s0)
    (hs_pos : 0 < ∫ u₀, s0 u₀) (u : EuclideanSpace ℝ ι) :
    u + (B * B.transpose).toEuclideanLin
        (∇ (fun z => Real.log (noisyMarginalDensity s0 1 (B * B.transpose) z)) u) =
      mppiLargeSampleLimit s0 u (B * B.transpose) := by
  let S := B * B.transpose
  have hdet1 : (1 : Matrix ι ι ℝ).det ≠ 0 := by simp
  rw [score_repaired_is_exact hS hdet1 hs_nn hs_int hs_pos u]
  have hS_inv :
      ∀ v : EuclideanSpace ℝ ι, S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := fun v => by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) S) ((Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) v) = v
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hS.det_pos.ne' v
  change u + S.toEuclideanLin _ = _
  rw [map_add, map_neg, hS_inv, hS_inv, add_neg_cancel_left]
  simp only [inv_one, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, reparamCov_def,
    mppiLargeSampleLimit]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Exact Gaussian Bayes reverse SDE repair: for a forward step `y¹ = (f I) y⁰ + (b I) z⁰`
(`v₀ > 0`, `b ≠ 0`) mapping `q⁰ = N(0, v₀ I)` to `q¹ = N(0, (f² v₀ + b²) I)`, the Bayes
posterior transition `y⁰ = (f v₀ / v₁) y¹ + √(v₀ b² / v₁) z` (matching Tweedie's score denoiser
`f⁻¹ (y¹ + b² ∇ log q¹(y¹))` when `f ≠ 0`) recovers `q⁰ = N(0, v₀ I)` identically. -/
theorem exact_gaussian_reverse_sde_recovers_prior {v₀ f b : ℝ}
    (hv₀ : 0 < v₀) (hb : b ≠ 0) :
    let v₁ : ℝ := f ^ 2 * v₀ + b ^ 2
    let gain : ℝ := f * v₀ / v₁
    let σ_post : ℝ := √(v₀ * b ^ 2 / v₁)
    let q0 : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (v₀ • 1)
    let q1 : Measure (EuclideanSpace ℝ ι) :=
      forwardStepMeasure (f • (1 : Matrix ι ι ℝ)) (b • (1 : Matrix ι ι ℝ)) q0
    q1 = multivariateGaussian 0 (v₁ • 1) ∧
    forwardStepMeasure (gain • (1 : Matrix ι ι ℝ)) (σ_post • (1 : Matrix ι ι ℝ)) q1 = q0 := by
  let v₁ : ℝ := f ^ 2 * v₀ + b ^ 2
  let gain : ℝ := f * v₀ / v₁
  let σ_post : ℝ := √(v₀ * b ^ 2 / v₁)
  let q0 : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (v₀ • 1)
  let q1 : Measure (EuclideanSpace ℝ ι) :=
    forwardStepMeasure (f • (1 : Matrix ι ι ℝ)) (b • (1 : Matrix ι ι ℝ)) q0
  have hv₁_pos : 0 < v₁ := by
    have : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have : 0 ≤ f ^ 2 * v₀ := mul_nonneg (sq_nonneg f) hv₀.le
    linarith
  have hv0_psd : (v₀ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv₀.le
  have hv1_psd : (v₁ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv₁_pos.le
  have hq1_eq : q1 = multivariateGaussian 0 (v₁ • 1) := by
    dsimp only [q1, q0]
    rw [forwardStepMeasure_multivariateGaussian_zero _ _ hv0_psd]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, ← add_smul]
    congr 2
    dsimp only [v₁]
    ring
  refine ⟨hq1_eq, ?_⟩
  change forwardStepMeasure (gain • (1 : Matrix ι ι ℝ)) (σ_post • (1 : Matrix ι ι ℝ)) q1 = q0
  rw [hq1_eq, forwardStepMeasure_multivariateGaussian_zero _ _ hv1_psd]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, ← add_smul]
  have hsig : σ_post * σ_post = v₀ * b ^ 2 / v₁ :=
    Real.mul_self_sqrt (div_nonneg (mul_nonneg hv₀.le (sq_nonneg b)) hv₁_pos.le)
  have hv₁_ne : v₁ ≠ 0 := hv₁_pos.ne'
  have h_id : gain * (v₁ * gain) + σ_post * σ_post = v₀ := by
    rw [hsig]
    dsimp only [gain]
    have hf0 : v₁ = f ^ 2 * v₀ + b ^ 2 := rfl
    field_simp [hv₁_ne]
    rw [hf0]
  rw [h_id]

end MPPIAndReverseRepairs

end Papers.arxiv_2502_09918
