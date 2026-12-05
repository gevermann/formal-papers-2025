module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Schenk, Jacobo Ayensa Jiménez,
   and Ignacio Romero, "Bayesian Calibration and Model Assessment of Cell Migration Dynamics with
   Surrogate Model Integration", arXiv:2509.18998 (v1), https://arxiv.org/abs/2509.18998v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18998.CalibrationStrategies

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Model-Discrepancy Calibration (BCD, BCED), Loewner Dominance, and Empirical Bayes Priors

Formalizes Bayesian Calibration with Discrepancy (BCD), Bayesian Calibration with Emulator and
Discrepancy (BCED), the four-strategy Loewner covariance dominance diamond, Section 4.2 speedup
identities, Appendix B empirical Bayes Gamma hyperpriors, and a concrete joint non-vacuity
witness on $[0, 2] \times [0.1, 6]^4$ (`arXiv:2509.18998v1`, Section 3.5 `\label{BCD}`,
Section 4.2 lines 734–737, and Appendix B lines 797–820).

## Main declarations

* `Papers.arxiv_2509_18998.bcdCov`, `Papers.arxiv_2509_18998.bcdCov_zero_lamD`,
  `Papers.arxiv_2509_18998.bcdNegLogLik`, `Papers.arxiv_2509_18998.bcdNegLogLik_zero_lamD`,
  `Papers.arxiv_2509_18998.bcdDiscrepancyPostMean`,
  `Papers.arxiv_2509_18998.bcdDiscrepancyPostCov`,
  `Papers.arxiv_2509_18998.posSemidef_bcdCov`,
  `Papers.arxiv_2509_18998.posDef_bcdCov`,
  `Papers.arxiv_2509_18998.bcdObservation_hasLaw`,
  `Papers.arxiv_2509_18998.posSemidef_bcdDiscrepancyPostCov`,
  `Papers.arxiv_2509_18998.bcdDiscrepancyPostCov_le`,
  `Papers.arxiv_2509_18998.isProbabilityMeasure_bcdPosterior_fixed`, and
  `Papers.arxiv_2509_18998.isProbabilityMeasure_bcdPosterior_joint`: BCD observation covariance
  $\Sigma_{\mathrm{BCD}} = K_d + \sigma^2 I_M$, conditional discrepancy GP posterior mean and
  covariance, marginal observation law, and fixed/joint Gibbs posterior properness.
* `Papers.arxiv_2509_18998.bcedCov`, `Papers.arxiv_2509_18998.bcedCov_zero_lamD`,
  `Papers.arxiv_2509_18998.bcedNegLogLik`, `Papers.arxiv_2509_18998.posDef_bcedCov`,
  `Papers.arxiv_2509_18998.bcedObservation_hasLaw`,
  `Papers.arxiv_2509_18998.isProbabilityMeasure_bcedPosterior_fixed`,
  `Papers.arxiv_2509_18998.strategy_cov_loewner_diamond`,
  `Papers.arxiv_2509_18998.strategy_quadForm_diamond`, and
  `Papers.arxiv_2509_18998.section42_speedup_verification`: combined BCED covariance
  $\Sigma_{\mathrm{BCED}} = C_{\mathrm{surr}} + K_d + \sigma^2 I_M$, marginal observation law,
  posterior properness, Loewner covariance dominance diamond across `(BI, BCE, BCD, BCED)`, and
  Section 4.2 speedup verification.
* `Papers.arxiv_2509_18998.avgPairwiseDist`, `Papers.arxiv_2509_18998.meanAbsAmplitude`,
  `Papers.arxiv_2509_18998.lengthScalePrior`, `Papers.arxiv_2509_18998.signalVarPrior`,
  `Papers.arxiv_2509_18998.obsNoiseStdPrior`,
  `Papers.arxiv_2509_18998.appendixB_hyperpriors_moments`,
  `Papers.arxiv_2509_18998.nominalThetaBox`,
  `Papers.arxiv_2509_18998.lhsPoint_mem_nominalThetaBox`,
  `Papers.arxiv_2509_18998.appendixB_dataset_counts_and_box`, and
  `Papers.arxiv_2509_18998.witness_calibration_strategies_and_priors`: ACBICI 2.0.0 empirical
  Bayes Gamma hyperpriors, exact moments, hypercube $[0.1, 6]^4$, and concrete non-vacuity
  joint witness instantiating all four calibration strategies and priors.

## Source correspondence

From `ex_article.tex` (`arXiv:2509.18998v1`): Section 3.5, Section 4.2 (lines 734–737), and
Appendix B (lines 797–820).

## Formalization Notes

1. Section 4.2 (line 736) quotes 5 s/iter (BI, BCD) vs. 42 iter/s (BCE) and 22 iter/s (BCED)
   with 208-fold and 111-fold speedups; exact products are $5 \times 42 = 210$ and
   $5 \times 22 = 110$ (`section42_speedup_verification`).
2. Appendix B.2 (line 808) writes $\beta_t$ for $\beta_\theta$, and line 810 sets rate
   $\beta = 5/\sigma$ for $\lambda_x, \lambda_d$ using empirical standard deviation $\sigma$.
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open Finset Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

section BcdStrategy

section BcdDefs
variable {X Θ : Type*} [Norm X] [Sub X] {M Mpred : ℕ} (η : X → Θ → ℝ)
  (xs : Fin M → X) (xsPred : Fin Mpred → X) (z : EuclideanSpace ℝ (Fin M))
  (θ : Θ) (hd : BcdHyperparams) (σ : ℝ)
/-- Observation covariance matrix $\Sigma_{\mathrm{BCD}} = K_d + \sigma^2 I_M$. -/
noncomputable def bcdCov : Matrix (Fin M) (Fin M) ℝ :=
  nuggetMatrix (squaredExpGramMatrix hd.lamD hd.betaD xs) (σ ^ 2)
lemma bcdCov_def :
    bcdCov xs hd σ = nuggetMatrix (squaredExpGramMatrix hd.lamD hd.betaD xs) (σ ^ 2) := rfl
@[simp, grind =] lemma bcdCov_apply (i j : Fin M) : bcdCov xs hd σ i j =
    squaredExpKernel hd.lamD hd.betaD (xs i) (xs j) +
      σ ^ 2 * (1 : Matrix (Fin M) (Fin M) ℝ) i j := by
  rw [bcdCov_def, nuggetMatrix_apply, squaredExpGramMatrix_apply]
/-- Zero-discrepancy reduction: `bcdCov xs ⟨betaD, 0⟩ σ = biCov M σ`. -/
@[simp, grind =] theorem bcdCov_zero_lamD (betaD : ℝ) :
    bcdCov xs ⟨betaD, 0⟩ σ = biCov M σ := by ext i j; simp [bcdCov_apply, biCov_apply]
/-- Multivariate Gaussian negative log-likelihood potential for BCD. -/
noncomputable def bcdNegLogLik : ℝ := mvnNegLogLik (modelEvalLp η xs θ) (bcdCov xs hd σ) z
lemma bcdNegLogLik_def :
    bcdNegLogLik η xs z θ hd σ = mvnNegLogLik (modelEvalLp η xs θ) (bcdCov xs hd σ) z := rfl
/-- Zero-discrepancy reduction of `bcdNegLogLik` to `biNegLogLik`. -/
@[simp, grind =] theorem bcdNegLogLik_zero_lamD (betaD : ℝ) :
    bcdNegLogLik η xs z θ ⟨betaD, 0⟩ σ = biNegLogLik η xs z θ σ := by
  rw [bcdNegLogLik_def, bcdCov_zero_lamD, biNegLogLik_def]
/-- Conditional posterior mean of the discrepancy GP $\delta(x^*)$ on residuals. -/
noncomputable def bcdDiscrepancyPostMean : EuclideanSpace ℝ (Fin Mpred) :=
  WithLp.toLp 2 (simpleKrigingPredMean (bcdCov xs hd σ)
    (Matrix.of fun i j ↦ squaredExpKernel hd.lamD hd.betaD (xsPred i) (xs j))
    (fun i ↦ z i - η (xs i) θ) 0 0)
lemma bcdDiscrepancyPostMean_def : bcdDiscrepancyPostMean η xs xsPred z θ hd σ =
    WithLp.toLp 2 (simpleKrigingPredMean (bcdCov xs hd σ)
      (Matrix.of fun i j ↦ squaredExpKernel hd.lamD hd.betaD (xsPred i) (xs j))
      (fun i ↦ z i - η (xs i) θ) 0 0) := rfl
/-- Conditional posterior covariance of the discrepancy GP $\delta(x^*)$ at `xsPred`. -/
noncomputable def bcdDiscrepancyPostCov : Matrix (Fin Mpred) (Fin Mpred) ℝ :=
  simpleKrigingPredCov (squaredExpGramMatrix hd.lamD hd.betaD xsPred)
    (Matrix.of fun i j ↦ squaredExpKernel hd.lamD hd.betaD (xsPred i) (xs j)) (bcdCov xs hd σ)
lemma bcdDiscrepancyPostCov_def : bcdDiscrepancyPostCov xs xsPred hd σ =
    simpleKrigingPredCov (squaredExpGramMatrix hd.lamD hd.betaD xsPred)
      (Matrix.of fun i j ↦ squaredExpKernel hd.lamD hd.betaD (xsPred i) (xs j))
      (bcdCov xs hd σ) := rfl
end BcdDefs

section BcdTheory
variable {X Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Positive semidefiniteness of `bcdCov xs hd σ`. -/
theorem posSemidef_bcdCov {M : ℕ} (xs : Fin M → X) {hd : BcdHyperparams}
    (hlam : 0 ≤ hd.lamD) (hβD : hd.betaD ≠ 0) (σ : ℝ) : (bcdCov xs hd σ).PosSemidef := by
  rw [bcdCov_def, nuggetMatrix_def]
  exact (posSemidef_squaredExpGramMatrix xs hlam hβD).add (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- Strict positive definiteness of `bcdCov xs hd σ` whenever `σ ≠ 0`. -/
theorem posDef_bcdCov {M : ℕ} (xs : Fin M → X) {hd : BcdHyperparams}
    (hlam : 0 ≤ hd.lamD) (hβD : hd.betaD ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) : (bcdCov xs hd σ).PosDef :=
  (bcdCov_def xs hd σ).symm ▸ posDef_nuggetMatrix_squaredExpGramMatrix xs hlam hβD hσ

/-- **Exact marginal Gaussian observation law for BCD** via `squaredExpProcessLaw 0` and
`kohObservation_hasLaw`. -/
theorem bcdObservation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (η : X → Θ → ℝ) (xs : Fin M → X) (θ : Θ) {hd : BcdHyperparams} (hlam : 0 ≤ hd.lamD)
    (hβD : hd.betaD ≠ 0) {σ : ℝ} {δ : Ω → X → ℝ} {E : Ω → EuclideanSpace ℝ (Fin M)}
    (hδ : HasLaw δ (squaredExpProcessLaw 0 hd.lamD hd.betaD hlam hβD) P)
    (hE : HasLaw E (multivariateGaussian 0 (biCov M σ)) P)
    (hind : IndepFun (fun ω ↦ WithLp.toLp 2 fun i ↦ δ ω (xs i)) E P) :
    HasLaw (fun ω ↦ modelEvalLp η xs θ + (WithLp.toLp 2 fun i ↦ δ ω (xs i)) + E ω)
      (multivariateGaussian (modelEvalLp η xs θ) (bcdCov xs hd σ)) P := by
  have hΔ := hasLaw_toLp_fin_of_hasLaw_squaredExp hlam hβD hδ xs; rw [bcdCov_def]
  exact kohObservation_hasLaw hΔ (by simpa [biCov_def] using hE) hind
    (posSemidef_squaredExpGramMatrix xs hlam hβD) (modelEvalLp η xs θ)

/-- **Positive semidefiniteness of `bcdDiscrepancyPostCov`**. -/
theorem posSemidef_bcdDiscrepancyPostCov {M Mpred : ℕ} (xs : Fin M → X) (xsPred : Fin Mpred → X)
    {hd : BcdHyperparams} (hlam : 0 ≤ hd.lamD) (hβD : hd.betaD ≠ 0) {σ : ℝ} (hσ : σ ≠ 0) :
    (bcdDiscrepancyPostCov xs xsPred hd σ).PosSemidef := by
  rw [bcdDiscrepancyPostCov_def]
  refine posSemidef_simpleKrigingPredCov (posDef_bcdCov xs hlam hβD hσ) ?_
  let K_px : Matrix (Fin Mpred) (Fin M) ℝ :=
    Matrix.of fun i j ↦ squaredExpKernel hd.lamD hd.betaD (xsPred i) (xs j)
  have hjoint :
      Matrix.fromBlocks (bcdCov xs hd σ) K_pxᵀ K_px (squaredExpGramMatrix hd.lamD hd.betaD xsPred) =
        squaredExpGramMatrix hd.lamD hd.betaD (Sum.elim xs xsPred) +
          Matrix.diagonal (Sum.elim (fun _ : Fin M ↦ σ ^ 2) (fun _ : Fin Mpred ↦ (0 : ℝ))) := by
    ext a b; cases a with
    | inl i => cases b with
      | inl j =>
        by_cases hij : i = j
        · subst hij; simp [K_px, bcdCov_apply]
        · simp [K_px, bcdCov_apply, Matrix.one_apply_ne hij, hij]
      | inr j =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.of_apply,
          Matrix.add_apply, squaredExpGramMatrix_apply, Sum.elim_inl, Sum.elim_inr,
          Matrix.diagonal_apply, K_px]
        rw [ite_eq_right_iff.mpr (by simp), add_zero]
        exact squaredExpKernel_comm hd.lamD hd.betaD _ _
    | inr i => cases b with
      | inl j =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.add_apply,
          squaredExpGramMatrix_apply, Sum.elim_inr, Sum.elim_inl, Matrix.diagonal_apply, K_px]
        rw [ite_eq_right_iff.mpr (by simp), add_zero]
      | inr j => simp [K_px, Matrix.diagonal_apply]
  rw [hjoint]; refine (posSemidef_squaredExpGramMatrix (Sum.elim xs xsPred) hlam hβD).add ?_
  exact Matrix.PosSemidef.diagonal fun a ↦ by cases a <;> [exact sq_nonneg σ; exact le_rfl]

/-- Conditioning reduces discrepancy covariance in Loewner order. -/
theorem bcdDiscrepancyPostCov_le {M Mpred : ℕ} (xs : Fin M → X) (xsPred : Fin Mpred → X)
    {hd : BcdHyperparams} (hlam : 0 ≤ hd.lamD) (hβD : hd.betaD ≠ 0) (σ : ℝ) :
    bcdDiscrepancyPostCov xs xsPred hd σ ≤ squaredExpGramMatrix hd.lamD hd.betaD xsPred :=
  (bcdDiscrepancyPostCov_def xs xsPred hd σ).symm ▸
    simpleKrigingPredCov_le _ _ (posSemidef_bcdCov xs hlam hβD σ)

/-- Properness (`IsProbabilityMeasure`) of the fixed-`(hd, σ)` BCD Gibbs posterior. -/
theorem isProbabilityMeasure_bcdPosterior_fixed [MeasurableSpace Θ] {ψ₀ : Measure Θ}
    [IsFiniteMeasure ψ₀] [NeZero ψ₀] {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) {hd : BcdHyperparams} (hlam : 0 ≤ hd.lamD)
    (hβD : hd.betaD ≠ 0) (σ : ℝ) (hμ : AEStronglyMeasurable (modelEvalLp η xs) ψ₀) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ (fun θ ↦ bcdNegLogLik η xs z θ hd σ)) :=
  isProbabilityMeasure_gibbsPosterior_mvnNegLogLik_constCov hμ (posSemidef_bcdCov xs hlam hβD σ) z

/-- Properness (`IsProbabilityMeasure`) of the joint BCD Gibbs posterior over `(θ, hd, σ)`. -/
theorem isProbabilityMeasure_bcdPosterior_joint {P : Type*} [MeasurableSpace P]
    {ψ₀ : Measure P} [IsFiniteMeasure ψ₀] [NeZero ψ₀] {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (θ : P → Θ) (hd : P → BcdHyperparams) (σ : P → ℝ)
    {δ₀ : ℝ} (hδ : 0 < δ₀) (hμ : AEMeasurable (fun p ↦ modelEvalLp η xs (θ p)) ψ₀)
    (hlamD : AEMeasurable (fun p ↦ (hd p).lamD) ψ₀)
    (hβD : AEMeasurable (fun p ↦ (hd p).betaD) ψ₀) (hσ : AEMeasurable σ ψ₀)
    (hhd_ok : ∀ᵐ p ∂ψ₀, 0 ≤ (hd p).lamD ∧ (hd p).betaD ≠ 0) (hσ_bdd : ∀ᵐ p ∂ψ₀, δ₀ ≤ |σ p|) :
    IsProbabilityMeasure
      (gibbsPosterior ψ₀ (fun p ↦ bcdNegLogLik η xs z (θ p) (hd p) (σ p))) := by
  have hK : AEMeasurable (fun p ↦ squaredExpGramMatrix (hd p).lamD (hd p).betaD xs) ψ₀ :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ by
      have heq : (fun p ↦ squaredExpGramMatrix (hd p).lamD (hd p).betaD xs i j) =
          fun p ↦ (hd p).lamD * Real.exp (-‖xs i - xs j‖ ^ 2 / (2 * (hd p).betaD ^ 2)) := by
        ext p; exact squaredExpGramMatrix_apply _ _ xs i j
      rw [heq]; exact hlamD.mul (aemeasurable_const.div ((hβD.pow_const 2).const_mul 2)).exp
  have hK_psd : ∀ᵐ p ∂ψ₀, (squaredExpGramMatrix (hd p).lamD (hd p).betaD xs).PosSemidef :=
    hhd_ok.mono fun _ ⟨hl, hb⟩ ↦ posSemidef_squaredExpGramMatrix xs hl hb
  have heq : (fun p ↦ bcdNegLogLik η xs z (θ p) (hd p) (σ p)) = fun p ↦ mvnNegLogLik
      (modelEvalLp η xs (θ p))
      (nuggetMatrix (squaredExpGramMatrix (hd p).lamD (hd p).betaD xs) (σ p ^ 2)) z :=
    funext fun p ↦ by rw [bcdNegLogLik_def, bcdCov_def]
  rw [heq]; exact isProbabilityMeasure_gibbsPosterior_nugget hδ hμ hK hσ hK_psd hσ_bdd z

end BcdTheory

end BcdStrategy

section BcedStrategy

section BcedDefs
variable {X Θ : Type*} [Norm X] [Sub X] [Norm Θ] [Sub Θ] {M Msyn : ℕ}
  (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ) (ySyn : Fin Msyn → ℝ)
  (z : EuclideanSpace ℝ (Fin M)) (hs : BceHyperparams) (hd : BcdHyperparams) (θ : Θ) (σ : ℝ)
/-- Combined covariance $\Sigma_{\mathrm{BCED}} = C_{\mathrm{surr}} + K_d + \sigma^2 I_M$. -/
noncomputable def bcedCov : Matrix (Fin M) (Fin M) ℝ :=
  bceSurrogateCov xs pSyn hs θ + squaredExpGramMatrix hd.lamD hd.betaD xs +
    σ ^ 2 • (1 : Matrix (Fin M) (Fin M) ℝ)
lemma bcedCov_def : bcedCov xs pSyn hs hd θ σ = bceSurrogateCov xs pSyn hs θ +
    squaredExpGramMatrix hd.lamD hd.betaD xs + σ ^ 2 • (1 : Matrix (Fin M) (Fin M) ℝ) := rfl
@[simp, grind =] lemma bcedCov_apply (i j : Fin M) : bcedCov xs pSyn hs hd θ σ i j =
    bceSurrogateCov xs pSyn hs θ i j + squaredExpKernel hd.lamD hd.betaD (xs i) (xs j) +
      σ ^ 2 * (1 : Matrix (Fin M) (Fin M) ℝ) i j := by
  rw [bcedCov_def]
  simp only [Matrix.add_apply, squaredExpGramMatrix_apply, Matrix.smul_apply, smul_eq_mul]
/-- Zero-discrepancy reduction of `bcedCov` to `bceCov`. -/
@[simp, grind =] theorem bcedCov_zero_lamD (betaD : ℝ) :
    bcedCov xs pSyn hs ⟨betaD, 0⟩ θ σ = bceCov xs pSyn hs θ σ := by
  ext i j; simp [bcedCov_apply, bceCov_def]
/-- Multivariate Gaussian negative log-likelihood potential for BCED. -/
noncomputable def bcedNegLogLik : ℝ :=
  mvnNegLogLik (bceSurrogateMean xs pSyn ySyn hs θ) (bcedCov xs pSyn hs hd θ σ) z
lemma bcedNegLogLik_def : bcedNegLogLik xs pSyn ySyn z hs hd θ σ =
    mvnNegLogLik (bceSurrogateMean xs pSyn ySyn hs θ) (bcedCov xs pSyn hs hd θ σ) z := rfl
end BcedDefs

section BcedTheory
variable {X Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- Strict positive definiteness of `bcedCov` via `posDef_add_add_smul_one`. -/
theorem posDef_bcedCov {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {hs : BceHyperparams} (hlamX : 0 < hs.lamX)
    (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0) {hd : BcdHyperparams} (hlamD : 0 ≤ hd.lamD)
    (hβD : hd.betaD ≠ 0) (θ : Θ) {σ : ℝ} (hσ : σ ≠ 0) :
    (bcedCov xs pSyn hs hd θ σ).PosDef :=
  (bcedCov_def xs pSyn hs hd θ σ).symm ▸ posDef_add_add_smul_one
    (posSemidef_bceSurrogateCov xs hp hlamX hβX hβΘ θ)
    (posSemidef_squaredExpGramMatrix xs hlamD hβD) hσ

/-- **Exact marginal Gaussian observation law for BCED** via
`iIndepFun.surrogateDiscrepancyObservation_hasLaw`. -/
theorem bcedObservation_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M Msyn : ℕ}
    (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn)
    (ySyn : Fin Msyn → ℝ) {hs : BceHyperparams} (hlamX : 0 < hs.lamX) (hβX : hs.betaX ≠ 0)
    (hβΘ : hs.betaTheta ≠ 0) {hd : BcdHyperparams} (hlamD : 0 ≤ hd.lamD) (hβD : hd.betaD ≠ 0)
    (θ : Θ) {σ : ℝ} {S_pred E : Ω → EuclideanSpace ℝ (Fin M)} {δ : Ω → X → ℝ}
    (hS : HasLaw S_pred (multivariateGaussian (bceSurrogateMean xs pSyn ySyn hs θ)
      (bceSurrogateCov xs pSyn hs θ)) P)
    (hδ : HasLaw δ (squaredExpProcessLaw 0 hd.lamD hd.betaD hlamD hβD) P)
    (hE : HasLaw E (multivariateGaussian 0 (biCov M σ)) P)
    (hindep : iIndepFun ![S_pred, (fun ω ↦ WithLp.toLp 2 fun i ↦ δ ω (xs i)), E] P) :
    HasLaw (fun ω ↦ S_pred ω + (WithLp.toLp 2 fun i ↦ δ ω (xs i)) + E ω)
      (multivariateGaussian (bceSurrogateMean xs pSyn ySyn hs θ)
        (bcedCov xs pSyn hs hd θ σ)) P := by
  have hΔ := hasLaw_toLp_fin_of_hasLaw_squaredExp hlamD hβD hδ xs; rw [bcedCov_def]
  exact hindep.surrogateDiscrepancyObservation_hasLaw hS hΔ (by simpa [biCov_def] using hE)
    (posSemidef_bceSurrogateCov xs hp hlamX hβX hβΘ θ)
    (posSemidef_squaredExpGramMatrix xs hlamD hβD)

/-- Properness (`IsProbabilityMeasure`) of the fixed-`(hs, hd, σ)` BCED Gibbs posterior. -/
theorem isProbabilityMeasure_bcedPosterior_fixed {M Msyn : ℕ}
    [MeasurableSpace Θ] [BorelSpace Θ] {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀]
    (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn)
    (ySyn : Fin Msyn → ℝ) (z : EuclideanSpace ℝ (Fin M)) {hs : BceHyperparams}
    (hlamX : 0 < hs.lamX) (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0)
    {hd : BcdHyperparams} (hlamD : 0 ≤ hd.lamD) (hβD : hd.betaD ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityMeasure
      (gibbsPosterior ψ₀ (fun θ ↦ bcedNegLogLik xs pSyn ySyn z hs hd θ σ)) := by
  have heq : (fun θ ↦ bcedNegLogLik xs pSyn ySyn z hs hd θ σ) = fun θ ↦ mvnNegLogLik
      (bceSurrogateMean xs pSyn ySyn hs θ)
      (nuggetMatrix (bceSurrogateCov xs pSyn hs θ + squaredExpGramMatrix hd.lamD hd.betaD xs)
        (σ ^ 2)) z := funext fun θ ↦ by rw [bcedNegLogLik_def, bcedCov_def, nuggetMatrix_def]
  rw [heq]; exact isProbabilityMeasure_gibbsPosterior_nugget (abs_pos.mpr hσ)
    (continuous_bceSurrogateMean xs pSyn ySyn hs).measurable.aemeasurable
    ((continuous_bceSurrogateCov xs pSyn hs).add continuous_const).measurable.aemeasurable
    aemeasurable_const (ae_of_all _ fun θ ↦ (posSemidef_bceSurrogateCov xs hp hlamX hβX hβΘ θ).add
      (posSemidef_squaredExpGramMatrix xs hlamD hβD)) (ae_of_all _ fun _ ↦ le_rfl) z

/-- **Complete 4-strategy Loewner covariance ordering diamond**:
`biCov ≤ bceCov ≤ bcedCov` and `biCov ≤ bcdCov ≤ bcedCov`. -/
theorem strategy_cov_loewner_diamond {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {hs : BceHyperparams} (hlamX : 0 < hs.lamX)
    (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0) {hd : BcdHyperparams} (hlamD : 0 ≤ hd.lamD)
    (hβD : hd.betaD ≠ 0) (θ : Θ) (σ : ℝ) :
    (biCov M σ ≤ bceCov xs pSyn hs θ σ ∧ bceCov xs pSyn hs θ σ ≤ bcedCov xs pSyn hs hd θ σ) ∧
    (biCov M σ ≤ bcdCov xs hd σ ∧ bcdCov xs hd σ ≤ bcedCov xs pSyn hs hd θ σ) := by
  have hS := posSemidef_bceSurrogateCov xs hp hlamX hβX hβΘ θ
  have hD := posSemidef_squaredExpGramMatrix xs hlamD hβD
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Matrix.le_iff]
    rwa [show bceCov xs pSyn hs θ σ - biCov M σ = bceSurrogateCov xs pSyn hs θ by
      rw [bceCov_def, nuggetMatrix_def, biCov_def]; abel]
  · rw [bceCov_def, nuggetMatrix_def, bcedCov_def]; exact le_add_add_smul_one_right _ hD σ
  · rw [Matrix.le_iff]
    rwa [show bcdCov xs hd σ - biCov M σ = squaredExpGramMatrix hd.lamD hd.betaD xs by
      rw [bcdCov_def, nuggetMatrix_def, biCov_def]; abel]
  · rw [bcdCov_def, nuggetMatrix_def, bcedCov_def]; exact le_add_add_smul_one_left hS _ σ

private lemma quadForm_le_of_loewner {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℝ} (h : A ≤ B)
    (v : Fin M → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ ((B - A) *ᵥ v) := by
    simpa using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnn; linarith

/-- Quadratic-form predictive-variance ordering corollary of `strategy_cov_loewner_diamond`. -/
theorem strategy_quadForm_diamond {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {hs : BceHyperparams} (hlamX : 0 < hs.lamX)
    (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0) {hd : BcdHyperparams} (hlamD : 0 ≤ hd.lamD)
    (hβD : hd.betaD ≠ 0) (θ : Θ) (σ : ℝ) (v : Fin M → ℝ) :
    (v ⬝ᵥ (biCov M σ *ᵥ v) ≤ v ⬝ᵥ (bceCov xs pSyn hs θ σ *ᵥ v) ∧
      v ⬝ᵥ (bceCov xs pSyn hs θ σ *ᵥ v) ≤ v ⬝ᵥ (bcedCov xs pSyn hs hd θ σ *ᵥ v)) ∧
    (v ⬝ᵥ (biCov M σ *ᵥ v) ≤ v ⬝ᵥ (bcdCov xs hd σ *ᵥ v) ∧
      v ⬝ᵥ (bcdCov xs hd σ *ᵥ v) ≤ v ⬝ᵥ (bcedCov xs pSyn hs hd θ σ *ᵥ v)) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ :=
    strategy_cov_loewner_diamond xs hp hlamX hβX hβΘ hlamD hβD θ σ
  exact ⟨⟨quadForm_le_of_loewner h1 v, quadForm_le_of_loewner h2 v⟩,
    ⟨quadForm_le_of_loewner h3 v, quadForm_le_of_loewner h4 v⟩⟩

/-- Verification of Section 4.2 speedups: $5 \times 42 = 210$ (vs. reported $208$) and
$5 \times 22 = 110$ (vs. reported $111$). -/
theorem section42_speedup_verification :
    5 * 42 = 210 ∧ 5 * 22 = 110 ∧ |(210 : ℝ) - 208| = 2 ∧ |(110 : ℝ) - 111| = 1 ∧
      |(210 : ℝ) - 208| / 210 < (1 / 100 : ℝ) ∧ |(110 : ℝ) - 111| / 110 < (1 / 100 : ℝ) := by
  norm_num

end BcedTheory

end BcedStrategy

/-! ### 4. Appendix B Empirical Bayes Gamma Hyperpriors & Concrete Non-Vacuity Witness -/

section EmpiricalBayesPriorsAndWitnesses

/-- Empirical average pairwise distance $d$ across all off-diagonal pairs $i \ne j$. -/
noncomputable def avgPairwiseDist {X : Type*} [PseudoMetricSpace X] {M : ℕ} (xs : Fin M → X) :
    ℝ := ((Finset.univ : Finset (Fin M)).offDiag.sum fun p ↦ dist (xs p.1) (xs p.2)) /
  ((M : ℝ) * ((M : ℝ) - 1))
lemma avgPairwiseDist_def {X : Type*} [PseudoMetricSpace X] {M : ℕ} (xs : Fin M → X) :
    avgPairwiseDist xs = ((Finset.univ : Finset (Fin M)).offDiag.sum fun p ↦
      dist (xs p.1) (xs p.2)) / ((M : ℝ) * ((M : ℝ) - 1)) := rfl

/-- Nonnegativity of `avgPairwiseDist`. -/
theorem avgPairwiseDist_nonneg {X : Type*} [PseudoMetricSpace X] {M : ℕ} (xs : Fin M → X) :
    0 ≤ avgPairwiseDist xs := by
  rw [avgPairwiseDist_def]; refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
  rcases le_or_gt M 1 with hM | hM
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hM with rfl | rfl <;> norm_num
  · have hM1 : (1 : ℝ) < M := by exact_mod_cast hM
    exact mul_nonneg (by linarith) (by linarith)

/-- Strict positivity of `avgPairwiseDist` whenever `xs` attains two distinct points. -/
theorem avgPairwiseDist_pos {X : Type*} [MetricSpace X] {M : ℕ} {xs : Fin M → X}
    (hdist : ∃ i j : Fin M, xs i ≠ xs j) : 0 < avgPairwiseDist xs := by
  obtain ⟨i, j, hij⟩ := hdist; have hne : i ≠ j := fun h ↦ hij (congrArg xs h)
  have htwo : 2 ≤ M := by
    by_contra hlt; exact hne (Fin.subsingleton_iff_le_one.mpr (by omega) |>.elim i j)
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  rw [avgPairwiseDist_def]
  exact div_pos (Finset.sum_pos' (fun _ _ ↦ dist_nonneg) ⟨(i, j), Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ i, Finset.mem_univ j, hne⟩, dist_pos.mpr hij⟩)
    (mul_pos (by linarith) (by linarith))

/-- On `M = 2`, `avgPairwiseDist xs = dist (xs 0) (xs 1)`. -/
theorem avgPairwiseDist_fin_two {X : Type*} [PseudoMetricSpace X] (xs : Fin 2 → X) :
    avgPairwiseDist xs = dist (xs 0) (xs 1) := by
  have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  rw [avgPairwiseDist_def, hoff, Finset.sum_pair (by decide)]
  simp only [Nat.cast_ofNat, dist_comm (xs 1) (xs 0)]; ring

/-- Empirical mean absolute response amplitude $\bar{y} = M^{-1} \sum_{i=0}^{M-1} |y_i|$. -/
noncomputable def meanAbsAmplitude {M : ℕ} (yExp : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, |yExp i|
lemma meanAbsAmplitude_def {M : ℕ} (yExp : Fin M → ℝ) :
    meanAbsAmplitude yExp = (1 / (M : ℝ)) * ∑ i : Fin M, |yExp i| := rfl
/-- Nonnegativity of `meanAbsAmplitude`. -/
theorem meanAbsAmplitude_nonneg {M : ℕ} (yExp : Fin M → ℝ) : 0 ≤ meanAbsAmplitude yExp :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- Strict positivity of `meanAbsAmplitude` whenever `∃ i, yExp i ≠ 0`. -/
theorem meanAbsAmplitude_pos {M : ℕ} {yExp : Fin M → ℝ} (hne : ∃ i : Fin M, yExp i ≠ 0) :
    0 < meanAbsAmplitude yExp := by
  obtain ⟨i, hi⟩ := hne; rw [meanAbsAmplitude_def]
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr i.pos))
    (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩)

/-- ACBICI 2.0.0 empirical Bayes lengthscale hyperprior $\mathrm{Gamma}(5, 5/d)$. -/
noncomputable def lengthScalePrior (d : ℝ) : Measure ℝ := gammaMeasure 5 (gammaMeanMatchRate 5 d)
lemma lengthScalePrior_def (d : ℝ) :
    lengthScalePrior d = gammaMeasure 5 (gammaMeanMatchRate 5 d) := rfl
/-- ACBICI 2.0.0 empirical Bayes signal-variance hyperprior $\mathrm{Gamma}(5, 5/s_y)$. -/
noncomputable def signalVarPrior (sY : ℝ) : Measure ℝ := gammaMeasure 5 (gammaMeanMatchRate 5 sY)
lemma signalVarPrior_def (sY : ℝ) :
    signalVarPrior sY = gammaMeasure 5 (gammaMeanMatchRate 5 sY) := rfl
/-- ACBICI 2.0.0 empirical Bayes noise std hyperprior $\mathrm{Gamma}(100, 1000/\bar{y})$. -/
noncomputable def obsNoiseStdPrior (yBar : ℝ) : Measure ℝ :=
  gammaMeasure (gammaMeanStdShape ((0.1 : ℝ) * yBar) ((0.1 : ℝ) * ((0.1 : ℝ) * yBar)))
    (gammaMeanStdRate ((0.1 : ℝ) * yBar) ((0.1 : ℝ) * ((0.1 : ℝ) * yBar)))
lemma obsNoiseStdPrior_def (yBar : ℝ) : obsNoiseStdPrior yBar =
    gammaMeasure (gammaMeanStdShape ((0.1 : ℝ) * yBar) ((0.1 : ℝ) * ((0.1 : ℝ) * yBar)))
      (gammaMeanStdRate ((0.1 : ℝ) * yBar) ((0.1 : ℝ) * ((0.1 : ℝ) * yBar))) := rfl

/-- Exact probability-measure property, expectations, and variances for all three Appendix B.2
empirical Bayes Gamma hyperpriors (`d > 0`, `sY > 0`, `yBar > 0`). -/
theorem appendixB_hyperpriors_moments {d sY yBar : ℝ} (hd : 0 < d) (hsY : 0 < sY)
    (hyBar : 0 < yBar) :
    IsProbabilityMeasure (lengthScalePrior d) ∧ (∫ x, x ∂lengthScalePrior d = d) ∧
      Var[id; lengthScalePrior d] = d ^ 2 / 5 ∧
    IsProbabilityMeasure (signalVarPrior sY) ∧ (∫ x, x ∂signalVarPrior sY = sY) ∧
      Var[id; signalVarPrior sY] = sY ^ 2 / 5 ∧
    IsProbabilityMeasure (obsNoiseStdPrior yBar) ∧
      obsNoiseStdPrior yBar = gammaMeasure 100 (1000 / yBar) ∧
      (∫ x, x ∂obsNoiseStdPrior yBar = (0.1 : ℝ) * yBar) ∧
      Var[id; obsNoiseStdPrior yBar] = ((0.01 : ℝ) * yBar) ^ 2 := by
  have hμ₀ : 0 < (0.1 : ℝ) * yBar := mul_pos (by norm_num) hyBar
  have hs₀ : 0 < (0.1 : ℝ) * ((0.1 : ℝ) * yBar) := mul_pos (by norm_num) hμ₀
  have hshape : gammaMeanStdShape ((0.1 : ℝ) * yBar) ((0.1 : ℝ) * ((0.1 : ℝ) * yBar)) = 100 := by
    rw [gammaMeanStdShape_def]; field_simp [hμ₀.ne']; norm_num
  have hrate :
      gammaMeanStdRate ((0.1 : ℝ) * yBar) ((0.1 : ℝ) * ((0.1 : ℝ) * yBar)) = 1000 / yBar := by
    rw [gammaMeanStdRate_def]; field_simp [hyBar.ne']; norm_num
  refine ⟨isProbabilityMeasure_gammaMeasure_meanMatch (by norm_num) hd,
    integral_id_gammaMeasure_meanMatch (by norm_num) hd,
    variance_id_gammaMeasure_meanMatch (by norm_num) hd,
    isProbabilityMeasure_gammaMeasure_meanMatch (by norm_num) hsY,
    integral_id_gammaMeasure_meanMatch (by norm_num) hsY,
    variance_id_gammaMeasure_meanMatch (by norm_num) hsY,
    isProbabilityMeasure_gammaMeasure_meanStd hμ₀ hs₀, ?_,
    integral_id_gammaMeasure_meanStd hμ₀ hs₀, ?_⟩
  · rw [obsNoiseStdPrior_def, hshape, hrate]
  · rw [obsNoiseStdPrior_def, variance_id_gammaMeasure_meanStd hμ₀ hs₀,
      show (0.1 : ℝ) * ((0.1 : ℝ) * yBar) = (0.01 : ℝ) * yBar by ring]

/-- Nominal 4D parameter sampling hypercube $[0.1, 6]^4$ from Appendix B.1. -/
def nominalThetaBox : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (0.1 : ℝ) 6
lemma nominalThetaBox_def :
    nominalThetaBox = Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (0.1 : ℝ) 6 := rfl
/-- Any 4D LHS sample on `[0.1, 6]^4` with `0 ≤ u i r ≤ 1` lies in `nominalThetaBox`. -/
theorem lhsPoint_mem_nominalThetaBox {N : ℕ} (π : Fin 4 → Equiv.Perm (Fin N))
    {u : Fin N → Fin 4 → ℝ} (hu : ∀ i r, 0 ≤ u i r ∧ u i r ≤ 1) (i : Fin N) :
    (lhsPoint (0.1 : ℝ) 6 π u i).ofLp ∈ nominalThetaBox := fun r _ ↦
  lhsPoint_mem_Icc (by norm_num) π hu i r
/-- Appendix B.1 dataset count (`2 + 28 = 30`) and compactness/measurability of `nominalThetaBox`.
-/
theorem appendixB_dataset_counts_and_box :
    2 + 28 = 30 ∧ IsCompact nominalThetaBox ∧ MeasurableSet nominalThetaBox :=
  ⟨by norm_num, isCompact_univ_pi fun _ ↦ isCompact_Icc,
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc⟩

/-- **Concrete non-vacuity joint witness on `[0, 2] × [0.1, 6]^4`**: verifies stratified
injective LHS design, positive empirical statistics and Appendix B Gamma hyperpriors, strict
`PosDef` of `bceTrainGram` and all four covariances, the Loewner dominance diamond with strict
inequality `biCov ≠ bcdCov`, and properness of all four Bayesian posteriors. -/
theorem witness_calibration_strategies_and_priors :
    let η : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun x θ ↦ 1 + θ 0 * x ^ 2
    let xs : Fin 2 → ℝ := ![0, 2]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let xSyn : Fin 2 → ℝ := fun i ↦
      lhsPoint (0 : ℝ) 2 (fun _ : Fin 1 ↦ Equiv.refl (Fin 2)) (fun _ _ ↦ (1 / 2 : ℝ)) i 0
    let θSyn : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
      lhsPoint (0.1 : ℝ) 6 (fun _ : Fin 4 ↦ Equiv.refl (Fin 2)) (fun _ _ ↦ (1 / 2 : ℝ))
    let pSyn : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 4) := fun i ↦ (xSyn i, θSyn i)
    let ySyn : Fin 2 → ℝ := fun i ↦ η (xSyn i) (θSyn i)
    let prior : Measure (EuclideanSpace ℝ (Fin 4)) := multivariateGaussian 0 1
    let hs : BceHyperparams := ⟨1, 1, 1⟩
    let hd : BcdHyperparams := ⟨1, 1⟩
    let θ₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    Function.Injective pSyn ∧ (∀ i, xSyn i ∈ Set.Icc (0 : ℝ) 2) ∧
      (∀ i, (θSyn i).ofLp ∈ nominalThetaBox) ∧
      (∀ r : Fin 4, ∀ k : Fin 2, ∃! i : Fin 2, θSyn i r ∈ lhsStratum 0.1 6 k) ∧
      avgPairwiseDist xs = 2 ∧ meanAbsAmplitude z.ofLp = (3 / 2 : ℝ) ∧
      IsProbabilityMeasure (lengthScalePrior (avgPairwiseDist xs)) ∧
      IsProbabilityMeasure (signalVarPrior 1) ∧
      IsProbabilityMeasure (obsNoiseStdPrior (meanAbsAmplitude z.ofLp)) ∧
      (bceTrainGram pSyn hs).PosDef ∧ (biCov 2 1).PosDef ∧
      (bceCov xs pSyn hs θ₀ 1).PosDef ∧ (bcdCov xs hd 1).PosDef ∧
      (bcedCov xs pSyn hs hd θ₀ 1).PosDef ∧
      ((biCov 2 1 ≤ bceCov xs pSyn hs θ₀ 1 ∧
        bceCov xs pSyn hs θ₀ 1 ≤ bcedCov xs pSyn hs hd θ₀ 1) ∧
       (biCov 2 1 ≤ bcdCov xs hd 1 ∧
        bcdCov xs hd 1 ≤ bcedCov xs pSyn hs hd θ₀ 1)) ∧
      biCov 2 1 ≠ bcdCov xs hd 1 ∧
      IsProbabilityMeasure (gibbsPosterior prior (fun θ ↦ biNegLogLik η xs z θ 1)) ∧
      IsProbabilityMeasure (gibbsPosterior prior (fun θ ↦ bceNegLogLik xs pSyn ySyn z hs θ 1)) ∧
      IsProbabilityMeasure (gibbsPosterior prior (fun θ ↦ bcdNegLogLik η xs z θ hd 1)) ∧
      IsProbabilityMeasure (gibbsPosterior prior
        (fun θ ↦ bcedNegLogLik xs pSyn ySyn z hs hd θ 1)) := by
  intro η xs z xSyn θSyn pSyn ySyn prior hs hd θ₀
  have hu : ∀ (i : Fin 2) (r : Fin 4), (0 : ℝ) ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hθ_inj : Function.Injective θSyn := lhsPoint_injective (by norm_num : (0.1 : ℝ) < 6) _ hu
  have hp_inj : Function.Injective pSyn := fun i j hij ↦ hθ_inj (congrArg Prod.snd hij)
  have hx_mem : ∀ i, xSyn i ∈ Set.Icc (0 : ℝ) 2 := fun i ↦
    lhsPoint_mem_Icc (by norm_num) _ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) i 0
  have hθ_mem : ∀ i, (θSyn i).ofLp ∈ nominalThetaBox :=
    fun i ↦ lhsPoint_mem_nominalThetaBox _ (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) i
  have hstrat : ∀ r : Fin 4, ∀ k : Fin 2, ∃! i : Fin 2, θSyn i r ∈ lhsStratum 0.1 6 k :=
    fun r k ↦ (lhsPoint_marginal_stratification (by norm_num : (0.1 : ℝ) < 6) _ hu r k).1
  have hd_val : avgPairwiseDist xs = 2 := by
    rw [avgPairwiseDist_fin_two]; norm_num [xs, Real.dist_eq]
  have hy_val : meanAbsAmplitude z.ofLp = (3 / 2 : ℝ) := by
    rw [meanAbsAmplitude_def, Fin.sum_univ_two]; norm_num [z]
  have hpriors := appendixB_hyperpriors_moments (d := avgPairwiseDist xs) (sY := 1)
    (yBar := meanAbsAmplitude z.ofLp) (by rw [hd_val]; norm_num) one_pos (by rw [hy_val]; norm_num)
  have _ : IsProbabilityMeasure prior := by dsimp [prior]; infer_instance
  have hμ_meas : AEStronglyMeasurable (modelEvalLp η xs) prior :=
    aestronglyMeasurable_modelEvalLp xs fun i ↦ by
      have heq : (fun θ : EuclideanSpace ℝ (Fin 4) ↦ η (xs i) θ) =
          fun θ ↦ 1 + θ 0 * xs i ^ 2 := by ext θ; rfl
      rw [heq]; exact (Continuous.measurable (by fun_prop)).aemeasurable
  have hne : biCov 2 1 ≠ bcdCov xs hd 1 := by
    intro heq; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp [biCov_apply, bcdCov_apply, hd] at h00
  refine ⟨hp_inj, hx_mem, hθ_mem, hstrat, hd_val, hy_val,
    hpriors.1, hpriors.2.2.2.1, hpriors.2.2.2.2.2.2.1,
    (posDef_bceTrainGram hp_inj one_pos one_ne_zero one_ne_zero).1,
    posDef_biCov 2 one_ne_zero,
    posDef_bceCov xs hp_inj one_pos one_ne_zero one_ne_zero θ₀ one_ne_zero,
    posDef_bcdCov xs zero_le_one one_ne_zero one_ne_zero,
    posDef_bcedCov xs hp_inj one_pos one_ne_zero one_ne_zero zero_le_one one_ne_zero θ₀
      one_ne_zero,
    strategy_cov_loewner_diamond xs hp_inj (hs := hs) one_pos one_ne_zero one_ne_zero
      (hd := hd) zero_le_one one_ne_zero θ₀ 1,
    hne,
    isProbabilityMeasure_biPosterior_fixedSigma η xs z 1 hμ_meas,
    isProbabilityMeasure_bcePosterior_fixed xs hp_inj ySyn z
      one_pos one_ne_zero one_ne_zero one_ne_zero,
    isProbabilityMeasure_bcdPosterior_fixed η xs z zero_le_one one_ne_zero 1 hμ_meas,
    isProbabilityMeasure_bcedPosterior_fixed xs hp_inj ySyn z
      one_pos one_ne_zero one_ne_zero zero_le_one one_ne_zero one_ne_zero⟩

end EmpiricalBayesPriorsAndWitnesses

end Papers.arxiv_2509_18998
