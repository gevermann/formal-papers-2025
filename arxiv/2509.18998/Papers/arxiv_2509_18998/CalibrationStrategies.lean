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

public import Papers.arxiv_2509_18998.CalibrationDesign

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Bayesian Calibration with Emulator (BCE) and Uninformative-Surrogate Collapse

Formalizes the Bayesian Calibration with Emulator (BCE) Gaussian process surrogate strategy and
the uninformative-surrogate limit $\beta_\theta \to 0$ (`arXiv:2509.18998v1`, Section 3.5, and
Section 4.2, lines 601–654): anisotropic training Gram and cross-covariance
matrices, simple-kriging predictive mean and covariance, exact training-node interpolation,
Schur-complement positive semidefiniteness and Loewner variance reduction, BCE posterior
properness, and collapse to a $\theta$-independent potential and the prior $\pi_\Theta$ as
$\beta_\theta \to 0$.

## Main declarations

* `Papers.arxiv_2509_18998.bceTrainGram`, `Papers.arxiv_2509_18998.bceCrossCov`,
  `Papers.arxiv_2509_18998.bcePriorTargetGram`,
  `Papers.arxiv_2509_18998.bceSurrogateMean`, `Papers.arxiv_2509_18998.bceSurrogateCov`,
  `Papers.arxiv_2509_18998.bceCov`, and `Papers.arxiv_2509_18998.bceNegLogLik`: simple-kriging
  surrogate blocks, predictive mean/covariance, nugget-regularized covariance
  $\Sigma_{\mathrm{BCE}} = C_{\mathrm{surr}} + \sigma^2 I_M$, and BCE negative log-likelihood.
* `Papers.arxiv_2509_18998.anisoSquaredExpKernel_same_param`,
  `Papers.arxiv_2509_18998.bceJointBlock_eq_anisoGram`,
  `Papers.arxiv_2509_18998.continuous_bceSurrogateMean`, and
  `Papers.arxiv_2509_18998.continuous_bceSurrogateCov`: block-kernel identification and
  continuity of the surrogate predictive mean and covariance in $\theta$.
* `Papers.arxiv_2509_18998.posDef_bceTrainGram`,
  `Papers.arxiv_2509_18998.bceSurrogateMean_interpolates`,
  `Papers.arxiv_2509_18998.posSemidef_bceSurrogateCov`,
  `Papers.arxiv_2509_18998.bceSurrogateCov_le`,
  `Papers.arxiv_2509_18998.posDef_bceCov`, and
  `Papers.arxiv_2509_18998.isProbabilityMeasure_bcePosterior_fixed`: positive definiteness of
  the training Gram and BCE covariance matrices, exact interpolation at synthetic training nodes,
  Loewner reduction below the prior Gram matrix, and BCE Gibbs posterior properness.
* `Papers.arxiv_2509_18998.bceLimitTrainGram`,
  `Papers.arxiv_2509_18998.posDef_bceLimitTrainGram`,
  `Papers.arxiv_2509_18998.tendsto_bceCrossCov_zero`,
  `Papers.arxiv_2509_18998.tendsto_bceSurrogateMean_zero`,
  `Papers.arxiv_2509_18998.tendsto_bceSurrogateCov`,
  `Papers.arxiv_2509_18998.tendsto_bceNegLogLik_const`,
  `Papers.arxiv_2509_18998.gibbsPosterior_eq_self_of_ae_const`,
  `Papers.arxiv_2509_18998.gibbsPosterior_eq_self_of_const`, and
  `Papers.arxiv_2509_18998.gibbsPosterior_bceLimit_eq_prior`: fiber-block limiting Gram matrix
  and $\beta_\theta \to 0$ collapse of cross-covariance, surrogate mean/covariance, BCE
  potential, and Gibbs posterior to the prior $\pi_\Theta$.

## Source correspondence

From `ex_article.tex` (`arXiv:2509.18998v1`): Section 3.5
(`\label{BCE}`, equations for $C_{\mathrm{surr}}$ and $\Sigma_{\mathrm{BCE}}$) and Section 4.2
(lines 601–654, uninformative-surrogate limit $\beta_\theta \to 0$).
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open Finset Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

section BceStrategy

section BceDefs
variable {X Θ : Type*} [Norm X] [Sub X] [Norm Θ] [Sub Θ] {M Msyn : ℕ}
  (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ) (ySyn : Fin Msyn → ℝ)
  (z : EuclideanSpace ℝ (Fin M)) (hs : BceHyperparams) (θ : Θ) (σ : ℝ)
/-- Anisotropic squared-exponential training Gram matrix on `pSyn : Fin Msyn → X × Θ`. -/
noncomputable def bceTrainGram : Matrix (Fin Msyn) (Fin Msyn) ℝ :=
  anisoSquaredExpGramMatrix hs.lamX hs.betaX hs.betaTheta pSyn
lemma bceTrainGram_def :
    bceTrainGram pSyn hs = anisoSquaredExpGramMatrix hs.lamX hs.betaX hs.betaTheta pSyn := rfl
@[simp, grind =] lemma bceTrainGram_apply (i j : Fin Msyn) : bceTrainGram pSyn hs i j =
    anisoSquaredExpKernel hs.lamX hs.betaX hs.betaTheta (pSyn i) (pSyn j) := rfl
/-- Cross-covariance matrix between `(xs i, θ)` and synthetic training nodes `pSyn j`. -/
noncomputable def bceCrossCov : Matrix (Fin M) (Fin Msyn) ℝ :=
  Matrix.of fun i j ↦ anisoSquaredExpKernel hs.lamX hs.betaX hs.betaTheta (xs i, θ) (pSyn j)
lemma bceCrossCov_def : bceCrossCov xs pSyn hs θ = Matrix.of fun i j ↦
    anisoSquaredExpKernel hs.lamX hs.betaX hs.betaTheta (xs i, θ) (pSyn j) := rfl
@[simp, grind =] lemma bceCrossCov_apply (i : Fin M) (j : Fin Msyn) : bceCrossCov xs pSyn hs θ i j =
    anisoSquaredExpKernel hs.lamX hs.betaX hs.betaTheta (xs i, θ) (pSyn j) := rfl
/-- Prior target Gram matrix `squaredExpGramMatrix hs.lamX hs.betaX xs` at fixed `θ`. -/
noncomputable def bcePriorTargetGram : Matrix (Fin M) (Fin M) ℝ :=
  squaredExpGramMatrix hs.lamX hs.betaX xs
lemma bcePriorTargetGram_def :
    bcePriorTargetGram xs hs = squaredExpGramMatrix hs.lamX hs.betaX xs := rfl
@[simp, grind =] lemma bcePriorTargetGram_apply (i j : Fin M) :
    bcePriorTargetGram xs hs i j = squaredExpKernel hs.lamX hs.betaX (xs i) (xs j) := rfl
/-- Simple-kriging surrogate predictive mean in `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def bceSurrogateMean : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (simpleKrigingPredMean (bceTrainGram pSyn hs) (bceCrossCov xs pSyn hs θ) ySyn 0 0)
lemma bceSurrogateMean_def : bceSurrogateMean xs pSyn ySyn hs θ = WithLp.toLp 2
    (simpleKrigingPredMean (bceTrainGram pSyn hs) (bceCrossCov xs pSyn hs θ) ySyn 0 0) := rfl
/-- Simple-kriging surrogate predictive covariance matrix on `xs` at `θ`. -/
noncomputable def bceSurrogateCov : Matrix (Fin M) (Fin M) ℝ :=
  simpleKrigingPredCov (bcePriorTargetGram xs hs) (bceCrossCov xs pSyn hs θ)
    (bceTrainGram pSyn hs)
lemma bceSurrogateCov_def : bceSurrogateCov xs pSyn hs θ = simpleKrigingPredCov
    (bcePriorTargetGram xs hs) (bceCrossCov xs pSyn hs θ) (bceTrainGram pSyn hs) := rfl
/-- Total BCE observation covariance $\Sigma_{\mathrm{BCE}} = C_{\mathrm{surr}} + \sigma^2 I_M$. -/
noncomputable def bceCov : Matrix (Fin M) (Fin M) ℝ :=
  nuggetMatrix (bceSurrogateCov xs pSyn hs θ) (σ ^ 2)
lemma bceCov_def :
    bceCov xs pSyn hs θ σ = nuggetMatrix (bceSurrogateCov xs pSyn hs θ) (σ ^ 2) := rfl
/-- Gaussian negative log-likelihood potential for BCE. -/
noncomputable def bceNegLogLik : ℝ :=
  mvnNegLogLik (bceSurrogateMean xs pSyn ySyn hs θ) (bceCov xs pSyn hs θ σ) z
lemma bceNegLogLik_def : bceNegLogLik xs pSyn ySyn z hs θ σ =
    mvnNegLogLik (bceSurrogateMean xs pSyn ySyn hs θ) (bceCov xs pSyn hs θ σ) z := rfl
end BceDefs

/-- At a shared parameter `θ`, `anisoSquaredExpKernel` reduces to `squaredExpKernel`. -/
theorem anisoSquaredExpKernel_same_param {X Θ : Type*} [Norm X] [Sub X]
    [SeminormedAddCommGroup Θ] (lamX betaX betaTheta : ℝ) (x₁ x₂ : X) (θ : Θ) :
    anisoSquaredExpKernel lamX betaX betaTheta (x₁, θ) (x₂, θ) =
      squaredExpKernel lamX betaX x₁ x₂ := by
  rw [anisoSquaredExpKernel_apply, squaredExpKernel_apply]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero]

/-- Joint block covariance matrix identification for the BCE kriging system. -/
theorem bceJointBlock_eq_anisoGram {X Θ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Θ] {M Msyn : ℕ} (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ)
    (hs : BceHyperparams) (θ : Θ) :
    Matrix.fromBlocks (bceTrainGram pSyn hs) (bceCrossCov xs pSyn hs θ)ᵀ
        (bceCrossCov xs pSyn hs θ) (bcePriorTargetGram xs hs) =
      anisoSquaredExpGramMatrix hs.lamX hs.betaX hs.betaTheta
        (Sum.elim pSyn (fun i ↦ (xs i, θ))) := by
  ext a b; cases a with
  | inl j₁ => cases b with
    | inl j₂ => simp [bceTrainGram_apply]
    | inr i =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, bceCrossCov_apply,
        anisoSquaredExpGramMatrix_apply, Sum.elim_inl, Sum.elim_inr]
      exact anisoSquaredExpKernel_comm hs.lamX hs.betaX hs.betaTheta (xs i, θ) (pSyn j₁)
  | inr i => cases b with
    | inl j => simp [bceCrossCov_apply]
    | inr i₂ =>
      simp only [Matrix.fromBlocks_apply₂₂, bcePriorTargetGram_apply,
        anisoSquaredExpGramMatrix_apply, Sum.elim_inr]
      exact (anisoSquaredExpKernel_same_param hs.lamX hs.betaX hs.betaTheta
        (xs i) (xs i₂) θ).symm

private lemma continuous_bceCrossCov {X Θ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Θ] {M Msyn : ℕ} (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ)
    (hs : BceHyperparams) : Continuous (bceCrossCov xs pSyn hs) :=
  continuous_matrix fun _ _ ↦ continuous_anisoSquaredExpKernel_comp
    (continuous_const.prodMk continuous_id) continuous_const hs.lamX hs.betaX hs.betaTheta

/-- Continuity of the simple-kriging surrogate predictive mean `bceSurrogateMean xs pSyn ySyn hs`
in `θ`. -/
theorem continuous_bceSurrogateMean {X Θ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Θ] {M Msyn : ℕ} (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ)
    (ySyn : Fin Msyn → ℝ) (hs : BceHyperparams) :
    Continuous (bceSurrogateMean xs pSyn ySyn hs) := by
  have heq : bceSurrogateMean xs pSyn ySyn hs =
      fun θ ↦ WithLp.toLp 2 (bceCrossCov xs pSyn hs θ *ᵥ ((bceTrainGram pSyn hs)⁻¹ *ᵥ ySyn)) := by
    ext θ i; simp [bceSurrogateMean_def, simpleKrigingPredMean_def]
  rw [heq]; exact (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).comp
    ((continuous_bceCrossCov xs pSyn hs).matrix_mulVec continuous_const)

/-- Continuity of the simple-kriging surrogate predictive covariance `bceSurrogateCov xs pSyn hs`
in `θ`. -/
theorem continuous_bceSurrogateCov {X Θ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Θ] {M Msyn : ℕ} (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ)
    (hs : BceHyperparams) : Continuous (bceSurrogateCov xs pSyn hs) := by
  have heq : bceSurrogateCov xs pSyn hs = fun θ ↦ bcePriorTargetGram xs hs -
      bceCrossCov xs pSyn hs θ * (bceTrainGram pSyn hs)⁻¹ * (bceCrossCov xs pSyn hs θ)ᵀ := by
    ext θ i j; rw [bceSurrogateCov_def, simpleKrigingPredCov_apply]; rfl
  rw [heq]; have hcc := continuous_bceCrossCov xs pSyn hs
  exact continuous_const.sub ((hcc.matrix_mul continuous_const).matrix_mul hcc.matrix_transpose)

section BceTheory
variable {X Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- Strict positive definiteness, positive determinant, and invertibility of `bceTrainGram`. -/
theorem posDef_bceTrainGram {Msyn : ℕ} {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn)
    {hs : BceHyperparams} (hlam : 0 < hs.lamX) (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0) :
    (bceTrainGram pSyn hs).PosDef ∧ 0 < (bceTrainGram pSyn hs).det ∧
      IsUnit (bceTrainGram pSyn hs) :=
  (bceTrainGram_def pSyn hs).symm ▸ posDef_anisoSquaredExpGramMatrix_of_lhs hp hlam hβX hβΘ

/-- **Exact surrogate interpolation at training nodes**: when `(xs i, θ) = pSyn k`,
`bceSurrogateMean xs pSyn ySyn hs θ i = ySyn k`. -/
theorem bceSurrogateMean_interpolates {M Msyn : ℕ} {xs : Fin M → X} {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) (ySyn : Fin Msyn → ℝ) {hs : BceHyperparams}
    (hlam : 0 < hs.lamX) (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0)
    {θ : Θ} {i : Fin M} {k : Fin Msyn} (hik : (xs i, θ) = pSyn k) :
    bceSurrogateMean xs pSyn ySyn hs θ i = ySyn k := by
  have hunit := (posDef_bceTrainGram hp hlam hβX hβΘ).2.1.ne'.isUnit
  have hsymm : (bceTrainGram pSyn hs).IsSymm :=
    isSymm_anisoSquaredExpGramMatrix hs.lamX hs.betaX hs.betaTheta pSyn
  have hrow : bceCrossCov xs pSyn hs θ i = fun j ↦ bceTrainGram pSyn hs j k := by
    ext j; rw [bceCrossCov_apply, hik, anisoSquaredExpKernel_comm, bceTrainGram_apply]
  have h0n : (0 : Fin Msyn → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  have h0m : (0 : Fin M → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  rw [bceSurrogateMean_def, PiLp.toLp_apply, h0n, h0m,
    simpleKrigingPredMean_const_apply hsymm (bceCrossCov xs pSyn hs θ) ySyn 0 i, hrow]
  exact simpleKrigingMean_col_eq_of_isUnit_det hunit ySyn 0 k

/-- **Positive semidefiniteness of `bceSurrogateCov`** via Schur-complement reduction. -/
theorem posSemidef_bceSurrogateCov {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {hs : BceHyperparams} (hlam : 0 < hs.lamX)
    (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0) (θ : Θ) :
    (bceSurrogateCov xs pSyn hs θ).PosSemidef := by
  rw [bceSurrogateCov_def]
  refine posSemidef_simpleKrigingPredCov (posDef_bceTrainGram hp hlam hβX hβΘ).1 ?_
  rw [bceJointBlock_eq_anisoGram]; exact posSemidef_anisoSquaredExpGramMatrix _ hlam.le hβX hβΘ

/-- Conditioning on synthetic data reduces surrogate covariance in Loewner order. -/
theorem bceSurrogateCov_le {M Msyn : ℕ} (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ)
    {hs : BceHyperparams} (hlam : 0 ≤ hs.lamX) (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0)
    (θ : Θ) : bceSurrogateCov xs pSyn hs θ ≤ squaredExpGramMatrix hs.lamX hs.betaX xs := by
  rw [bceSurrogateCov_def, ← bcePriorTargetGram_def]
  exact simpleKrigingPredCov_le _ _ (posSemidef_anisoSquaredExpGramMatrix pSyn hlam hβX hβΘ)

/-- **Strict positive definiteness of `bceCov`** whenever `σ ≠ 0`. -/
theorem posDef_bceCov {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {hs : BceHyperparams} (hlam : 0 < hs.lamX)
    (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0) (θ : Θ) {σ : ℝ} (hσ : σ ≠ 0) :
    (bceCov xs pSyn hs θ σ).PosDef :=
  (bceCov_def xs pSyn hs θ σ).symm ▸ posDef_nuggetMatrix_of_posSemidef
    (posSemidef_bceSurrogateCov xs hp hlam hβX hβΘ θ) (sq_pos_of_ne_zero hσ)

/-- Properness (`IsProbabilityMeasure`) of the fixed-`(hs, σ)` BCE Gibbs posterior. -/
theorem isProbabilityMeasure_bcePosterior_fixed {M Msyn : ℕ}
    [MeasurableSpace Θ] [BorelSpace Θ] {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀]
    (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn)
    (ySyn : Fin Msyn → ℝ) (z : EuclideanSpace ℝ (Fin M)) {hs : BceHyperparams}
    (hlam : 0 < hs.lamX) (hβX : hs.betaX ≠ 0) (hβΘ : hs.betaTheta ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ (fun θ ↦ bceNegLogLik xs pSyn ySyn z hs θ σ)) := by
  have heq : (fun θ ↦ bceNegLogLik xs pSyn ySyn z hs θ σ) = fun θ ↦ mvnNegLogLik
      (bceSurrogateMean xs pSyn ySyn hs θ) (nuggetMatrix (bceSurrogateCov xs pSyn hs θ) (σ ^ 2))
      z := funext fun θ ↦ by rw [bceNegLogLik_def, bceCov_def]
  rw [heq]; exact isProbabilityMeasure_gibbsPosterior_nugget (abs_pos.mpr hσ)
    (continuous_bceSurrogateMean xs pSyn ySyn hs).measurable.aemeasurable
    (continuous_bceSurrogateCov xs pSyn hs).measurable.aemeasurable aemeasurable_const
    (ae_of_all _ fun θ ↦ posSemidef_bceSurrogateCov xs hp hlam hβX hβΘ θ)
    (ae_of_all _ fun _ ↦ le_rfl) z

end BceTheory

section UninformativeSurrogateCollapse

private lemma tendsto_finset_sum_fun {α ι : Type*} {F : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_anisoKernel_zero_of_snd_ne {X Θ : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Θ] {lamX betaX : ℝ} (x₁ x₂ : X) {θ₁ θ₂ : Θ} (hθ : θ₁ ≠ θ₂) :
    Tendsto (fun b : ℝ ↦ anisoSquaredExpKernel lamX betaX b (x₁, θ₁) (x₂, θ₂))
      (𝓝[≠] 0) (𝓝 0) := by
  have hc : 0 < ‖θ₁ - θ₂‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hθ))
  have h2b2_lim : Tendsto (fun b : ℝ ↦ 2 * b ^ 2) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun b : ℝ ↦ 2 * b ^ 2) := by fun_prop
    simpa using hcont.tendsto 0
  have h2b2 : Tendsto (fun b : ℝ ↦ 2 * b ^ 2) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h2b2_lim.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun b hb ↦ mul_pos zero_lt_two (sq_pos_of_ne_zero hb)))
  have hdiv : Tendsto (fun b : ℝ ↦ -(‖θ₁ - θ₂‖ ^ 2) / (2 * b ^ 2)) (𝓝[≠] 0) atBot := by
    rw [show (fun b : ℝ ↦ -(‖θ₁ - θ₂‖ ^ 2) / (2 * b ^ 2)) =
        fun b : ℝ ↦ -(‖θ₁ - θ₂‖ ^ 2 * (2 * b ^ 2)⁻¹) from funext fun b ↦ by ring]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_const_nhds.pos_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp h2b2))
  have heq : (fun b : ℝ ↦ anisoSquaredExpKernel lamX betaX b (x₁, θ₁) (x₂, θ₂)) =
      fun b : ℝ ↦ squaredExpKernel lamX betaX x₁ x₂ *
        Real.exp (-(‖θ₁ - θ₂‖ ^ 2) / (2 * b ^ 2)) := by
    ext b; rw [anisoSquaredExpKernel_eq_mul, squaredExpKernel_apply, squaredExpKernel_apply]
    ring_nf
  rw [heq]; have hlim := tendsto_const_nhds (x := squaredExpKernel lamX betaX x₁ x₂).mul
    (Real.tendsto_exp_atBot.comp hdiv)
  rwa [mul_zero] at hlim

/-- Fiber-block limiting training Gram matrix of `bceTrainGram pSyn ⟨betaX, betaTheta, lamX⟩` as
`betaTheta → 0` (`𝓝[≠] 0`). -/
noncomputable def bceLimitTrainGram {X Θ : Type*} [Norm X] [Sub X] {Msyn : ℕ}
    (pSyn : Fin Msyn → X × Θ) (lamX betaX : ℝ) : Matrix (Fin Msyn) (Fin Msyn) ℝ :=
  let _ := Classical.decEq Θ
  Matrix.of fun i j ↦
    if (pSyn i).2 = (pSyn j).2 then squaredExpKernel lamX betaX (pSyn i).1 (pSyn j).1 else 0

private lemma fiber_quadForm_eq {X : Type*} [Norm X] [Sub X] {Msyn : ℕ} (F : Finset (Fin Msyn))
    (x : Fin Msyn → X) (c : Fin Msyn → ℝ) (lamX betaX : ℝ) :
    (star (fun i : F ↦ c i.1)) ⬝ᵥ (squaredExpGramMatrix lamX betaX (fun i : F ↦ x i.1) *ᵥ
        (fun i : F ↦ c i.1)) =
      ∑ i ∈ F, ∑ j ∈ F, c i * squaredExpKernel lamX betaX (x i) (x j) * c j := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, squaredExpGramMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_coe_sort F (fun a ↦ ∑ b : F, c a * (squaredExpKernel lamX betaX (x a)
    (x b.1) * c b.1))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_coe_sort F (fun b ↦ c a * (squaredExpKernel lamX betaX (x a) (x b) * c b))]
  exact Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm

/-- Positive definiteness of `bceLimitTrainGram pSyn lamX betaX` for injective `pSyn`, `0 < lamX`,
and `betaX ≠ 0`. -/
theorem posDef_bceLimitTrainGram {X Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {Msyn : ℕ} {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn) {lamX betaX : ℝ}
    (hlam : 0 < lamX) (hβX : betaX ≠ 0) : (bceLimitTrainGram pSyn lamX betaX).PosDef := by
  classical
  have hH : (bceLimitTrainGram pSyn lamX betaX).IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
    simp only [bceLimitTrainGram, Matrix.of_apply, star_trivial]
    split_ifs with h1 h2 h3
    · exact squaredExpKernel_comm lamX betaX (pSyn j).1 (pSyn i).1
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rfl
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun c hc ↦ ?_⟩
  let S : Finset Θ := Finset.univ.image fun j ↦ (pSyn j).2
  have hfiber_nn : ∀ t ∈ S, 0 ≤ ∑ i ∈ Finset.univ.filter (fun j ↦ (pSyn j).2 = t),
      ∑ j ∈ Finset.univ.filter (fun j ↦ (pSyn j).2 = t),
        c i * squaredExpKernel lamX betaX (pSyn i).1 (pSyn j).1 * c j := fun t _ ↦ by
    rw [← fiber_quadForm_eq]
    exact (posSemidef_squaredExpGramMatrix _ hlam.le hβX).dotProduct_mulVec_nonneg _
  have hsplit : star c ⬝ᵥ (bceLimitTrainGram pSyn lamX betaX *ᵥ c) =
      ∑ t ∈ S, ∑ i ∈ Finset.univ.filter (fun j ↦ (pSyn j).2 = t),
        ∑ j ∈ Finset.univ.filter (fun j ↦ (pSyn j).2 = t),
          c i * squaredExpKernel lamX betaX (pSyn i).1 (pSyn j).1 * c j := by
    have hsum : star c ⬝ᵥ (bceLimitTrainGram pSyn lamX betaX *ᵥ c) =
        ∑ i : Fin Msyn, ∑ j : Fin Msyn, (if (pSyn i).2 = (pSyn j).2 then
          c i * squaredExpKernel lamX betaX (pSyn i).1 (pSyn j).1 * c j else 0) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, bceLimitTrainGram, Matrix.of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin Msyn ↦ (pSyn i).2) (t := S)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : (pSyn i).2 = t := (Finset.mem_filter.mp hi).2
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [hit, eq_comm]) fun _ _ ↦ rfl
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  let t₀ : Θ := (pSyn i₀).2; let F₀ := Finset.univ.filter fun j : Fin Msyn ↦ (pSyn j).2 = t₀
  have hF₀_inj : Function.Injective (fun i : F₀ ↦ (pSyn i.1).1) := fun a b hab ↦ Subtype.ext <|
    hp (Prod.ext hab ((Finset.mem_filter.mp a.2).2.trans (Finset.mem_filter.mp b.2).2.symm))
  have hd : (fun i : F₀ ↦ c i.1) ≠ 0 :=
    fun h ↦ hi₀ (congrFun h ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩)
  have hpos_t₀ : 0 < ∑ i ∈ F₀, ∑ j ∈ F₀,
      c i * squaredExpKernel lamX betaX (pSyn i).1 (pSyn j).1 * c j := by
    rw [← fiber_quadForm_eq]
    exact (posDef_squaredExpGramMatrix hF₀_inj hlam hβX).dotProduct_mulVec_pos hd
  rw [hsplit]
  exact Finset.sum_pos' hfiber_nn ⟨t₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀), hpos_t₀⟩

private lemma tendsto_bceTrainGram_limit {X Θ : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Θ] {Msyn : ℕ} (pSyn : Fin Msyn → X × Θ) (lamX betaX : ℝ) :
    Tendsto (fun b : ℝ ↦ bceTrainGram pSyn ⟨betaX, b, lamX⟩)
      (𝓝[≠] 0) (𝓝 (bceLimitTrainGram pSyn lamX betaX)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [bceTrainGram_apply, bceLimitTrainGram, Matrix.of_apply]; split_ifs with hij
  · have heq : (fun b : ℝ ↦ anisoSquaredExpKernel lamX betaX b (pSyn i) (pSyn j)) =
        fun _ ↦ squaredExpKernel lamX betaX (pSyn i).1 (pSyn j).1 := by
      ext b; have hp_i : pSyn i = ((pSyn i).1, (pSyn i).2) := Prod.eta (pSyn i)
      have hp_j : pSyn j = ((pSyn j).1, (pSyn i).2) := Prod.ext rfl hij.symm
      rw [hp_i, hp_j]; exact anisoSquaredExpKernel_same_param lamX betaX b _ _ _
    rw [heq]; exact tendsto_const_nhds
  · exact tendsto_anisoKernel_zero_of_snd_ne (pSyn i).1 (pSyn j).1 hij

/-- **Cross-covariance collapse as `betaTheta → 0`**: when `∀ j, θ ≠ (pSyn j).2` in `Θ`,
`bceCrossCov xs pSyn ⟨betaX, betaTheta, lamX⟩ θ → 0` along `𝓝[≠] 0`. -/
theorem tendsto_bceCrossCov_zero {X Θ : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Θ] {M Msyn : ℕ} (xs : Fin M → X) (pSyn : Fin Msyn → X × Θ)
    (betaX lamX : ℝ) {θ : Θ} (hθ : ∀ j : Fin Msyn, θ ≠ (pSyn j).2) :
    Tendsto (fun b : ℝ ↦ bceCrossCov xs pSyn ⟨betaX, b, lamX⟩ θ) (𝓝[≠] 0) (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    simpa [bceCrossCov_apply] using tendsto_anisoKernel_zero_of_snd_ne (xs i) (pSyn j).1 (hθ j)

private lemma tendsto_matrix_mulVec_zero {M Msyn : ℕ} {F : Filter ℝ}
    {f : ℝ → Matrix (Fin M) (Fin Msyn) ℝ} {g : ℝ → Matrix (Fin Msyn) (Fin Msyn) ℝ}
    {B : Matrix (Fin Msyn) (Fin Msyn) ℝ} (y : Fin Msyn → ℝ)
    (hf : Tendsto f F (𝓝 0)) (hg : Tendsto g F (𝓝 B)) :
    Tendsto (fun b ↦ f b *ᵥ (g b *ᵥ y)) F (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum := tendsto_finset_sum_fun (s := Finset.univ) (f := fun j b ↦
      f b i j * ∑ k : Fin Msyn, g b j k * y k) (a := fun _ ↦ (0 : ℝ)) fun j _ ↦ by
    have hfij : Tendsto (fun b ↦ f b i j) F (𝓝 0) :=
      (continuous_apply_apply i j).continuousAt.tendsto.comp hf
    have hgj : Tendsto (fun b ↦ ∑ k : Fin Msyn, g b j k * y k) F
        (𝓝 (∑ k : Fin Msyn, B j k * y k)) := tendsto_finset_sum_fun fun k _ ↦
      ((continuous_apply_apply j k).continuousAt.tendsto.comp hg).mul tendsto_const_nhds
    simpa using hfij.mul hgj
  simpa using hsum

private lemma tendsto_matrix_quad_zero {M Msyn : ℕ} {F : Filter ℝ}
    {f : ℝ → Matrix (Fin M) (Fin Msyn) ℝ} {g : ℝ → Matrix (Fin Msyn) (Fin Msyn) ℝ}
    {B : Matrix (Fin Msyn) (Fin Msyn) ℝ} (hf : Tendsto f F (𝓝 0)) (hg : Tendsto g F (𝓝 B)) :
    Tendsto (fun b ↦ f b * g b * (f b)ᵀ) F (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  have hsum := tendsto_finset_sum_fun (s := Finset.univ) (f := fun k b ↦
      (∑ l : Fin Msyn, f b i l * g b l k) * f b j k) (a := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
    have hrow : Tendsto (fun b ↦ ∑ l : Fin Msyn, f b i l * g b l k) F
        (𝓝 (∑ l : Fin Msyn, (0 : ℝ) * B l k)) := tendsto_finset_sum_fun fun l _ ↦
      ((continuous_apply_apply i l).continuousAt.tendsto.comp hf).mul
        ((continuous_apply_apply l k).continuousAt.tendsto.comp hg)
    have hfjk : Tendsto (fun b ↦ f b j k) F (𝓝 0) :=
      (continuous_apply_apply j k).continuousAt.tendsto.comp hf
    simpa using hrow.mul hfjk
  simpa using hsum

private lemma tendsto_mvnNegLogLik_zero_left {M : ℕ} {F : Filter ℝ}
    {μ : ℝ → EuclideanSpace ℝ (Fin M)} {S : ℝ → Matrix (Fin M) (Fin M) ℝ}
    {S₀ : Matrix (Fin M) (Fin M) ℝ} (hS₀ : S₀.PosDef)
    (hμ : Tendsto μ F (𝓝 0)) (hS : Tendsto S F (𝓝 S₀)) (z : EuclideanSpace ℝ (Fin M)) :
    Tendsto (fun b ↦ mvnNegLogLik (μ b) (S b) z) F (𝓝 (mvnNegLogLik 0 S₀ z)) := by
  have hinv_t : Tendsto (fun b ↦ (S b)⁻¹) F (𝓝 S₀⁻¹) :=
    (continuousAt_matrix_inv S₀ ((continuousAt_inv₀ hS₀.det_pos.ne').congr
      (Eventually.of_forall fun x ↦ by rw [Ring.inverse_eq_inv']))).tendsto.comp hS
  have hlog : Tendsto (fun b ↦ Real.log (S b).det) F (𝓝 (Real.log S₀.det)) :=
    ((Real.continuousAt_log hS₀.det_pos.ne').comp
      continuous_id.matrix_det.continuousAt).tendsto.comp hS
  have hdiff (j : Fin M) : Tendsto (fun b ↦ (z - μ b) j) F (𝓝 ((z - 0) j)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) j).comp
      (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hμ
  have hq (v : EuclideanSpace ℝ (Fin M)) (A : Matrix (Fin M) (Fin M) ℝ) :
      ⟪z - v, A.toEuclideanLin (z - v)⟫_ℝ =
        ∑ i : Fin M, (∑ j : Fin M, A i j * (z - v) j) * (z - v) i := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hquad : Tendsto (fun b ↦ ⟪z - μ b, (S b)⁻¹.toEuclideanLin (z - μ b)⟫_ℝ)
      F (𝓝 ⟪z - 0, S₀⁻¹.toEuclideanLin (z - 0)⟫_ℝ) := by
    simp_rw [hq]; exact tendsto_finset_sum_fun fun i _ ↦ (tendsto_finset_sum_fun fun j _ ↦
      ((continuous_apply_apply i j).continuousAt.tendsto.comp hinv_t).mul (hdiff j)).mul (hdiff i)
  simp_rw [mvnNegLogLik_def]; exact ((tendsto_const_nhds.add hlog).add hquad).div_const 2

private lemma tendsto_bceTrainGram_inv_limit {X Θ : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Θ] {Msyn : ℕ} {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {lamX betaX : ℝ} (hlam : 0 < lamX) (hβX : betaX ≠ 0) :
    Tendsto (fun b : ℝ ↦ (bceTrainGram pSyn ⟨betaX, b, lamX⟩)⁻¹)
      (𝓝[≠] 0) (𝓝 (bceLimitTrainGram pSyn lamX betaX)⁻¹) := by
  have hlim_pd := posDef_bceLimitTrainGram hp hlam hβX
  have hinv : ContinuousAt Ring.inverse (bceLimitTrainGram pSyn lamX betaX).det :=
    (continuousAt_inv₀ hlim_pd.det_pos.ne').congr
      (Eventually.of_forall fun x ↦ by rw [Ring.inverse_eq_inv'])
  exact (continuousAt_matrix_inv _ hinv).tendsto.comp (tendsto_bceTrainGram_limit pSyn lamX betaX)

variable {X Θ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Θ]

/-- **Surrogate predictive mean collapse as `betaTheta → 0`** for `θ` away from synthetic sites.
-/
theorem tendsto_bceSurrogateMean_zero {M Msyn : ℕ} (xs : Fin M → X)
    {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn) (ySyn : Fin Msyn → ℝ)
    {lamX betaX : ℝ} (hlam : 0 < lamX) (hβX : betaX ≠ 0) {θ : Θ}
    (hθ : ∀ j : Fin Msyn, θ ≠ (pSyn j).2) :
    Tendsto (fun b : ℝ ↦ bceSurrogateMean xs pSyn ySyn ⟨betaX, b, lamX⟩ θ) (𝓝[≠] 0) (𝓝 0) := by
  have hmul := tendsto_matrix_mulVec_zero ySyn (tendsto_bceCrossCov_zero xs pSyn betaX lamX hθ)
    (tendsto_bceTrainGram_inv_limit hp hlam hβX)
  have heq : (fun b : ℝ ↦ bceSurrogateMean xs pSyn ySyn ⟨betaX, b, lamX⟩ θ) = fun b : ℝ ↦
      WithLp.toLp 2 (bceCrossCov xs pSyn ⟨betaX, b, lamX⟩ θ *ᵥ
        ((bceTrainGram pSyn ⟨betaX, b, lamX⟩)⁻¹ *ᵥ ySyn)) := by
    ext b i; simp [bceSurrogateMean_def, simpleKrigingPredMean_def]
  rw [heq, show (0 : EuclideanSpace ℝ (Fin M)) = WithLp.toLp 2 (0 : Fin M → ℝ) from rfl]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).continuousAt.tendsto.comp hmul

/-- **Surrogate predictive covariance collapse to prior Gram matrix as `betaTheta → 0`**. -/
theorem tendsto_bceSurrogateCov {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) {lamX betaX : ℝ} (hlam : 0 < lamX) (hβX : betaX ≠ 0)
    {θ : Θ} (hθ : ∀ j : Fin Msyn, θ ≠ (pSyn j).2) :
    Tendsto (fun b : ℝ ↦ bceSurrogateCov xs pSyn ⟨betaX, b, lamX⟩ θ)
      (𝓝[≠] 0) (𝓝 (squaredExpGramMatrix lamX betaX xs)) := by
  have hquad := tendsto_matrix_quad_zero (tendsto_bceCrossCov_zero xs pSyn betaX lamX hθ)
    (tendsto_bceTrainGram_inv_limit hp hlam hβX)
  have heq : (fun b : ℝ ↦ bceSurrogateCov xs pSyn ⟨betaX, b, lamX⟩ θ) = fun b : ℝ ↦
      squaredExpGramMatrix lamX betaX xs - bceCrossCov xs pSyn ⟨betaX, b, lamX⟩ θ *
        (bceTrainGram pSyn ⟨betaX, b, lamX⟩)⁻¹ * (bceCrossCov xs pSyn ⟨betaX, b, lamX⟩ θ)ᵀ := by
    ext b i j; rw [bceSurrogateCov_def, simpleKrigingPredCov_apply, bcePriorTargetGram_apply]; rfl
  rw [heq]; have hlim := tendsto_const_nhds (x := squaredExpGramMatrix lamX betaX xs).sub hquad
  rwa [sub_zero] at hlim

/-- **BCE negative log-likelihood collapse to a `θ`-independent limit as `betaTheta → 0`**. -/
theorem tendsto_bceNegLogLik_const {M Msyn : ℕ} (xs : Fin M → X) {pSyn : Fin Msyn → X × Θ}
    (hp : Function.Injective pSyn) (ySyn : Fin Msyn → ℝ) (z : EuclideanSpace ℝ (Fin M))
    {lamX betaX : ℝ} (hlam : 0 < lamX) (hβX : betaX ≠ 0) {θ : Θ}
    (hθ : ∀ j : Fin Msyn, θ ≠ (pSyn j).2) {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun b : ℝ ↦ bceNegLogLik xs pSyn ySyn z ⟨betaX, b, lamX⟩ θ σ) (𝓝[≠] 0)
      (𝓝 (mvnNegLogLik 0 (nuggetMatrix (squaredExpGramMatrix lamX betaX xs) (σ ^ 2)) z)) := by
  let S₀ := nuggetMatrix (squaredExpGramMatrix lamX betaX xs) (σ ^ 2)
  have hcov : Tendsto (fun b : ℝ ↦ bceCov xs pSyn ⟨betaX, b, lamX⟩ θ σ) (𝓝[≠] 0) (𝓝 S₀) := by
    have heq : (fun b : ℝ ↦ bceCov xs pSyn ⟨betaX, b, lamX⟩ θ σ) = fun b : ℝ ↦
        bceSurrogateCov xs pSyn ⟨betaX, b, lamX⟩ θ + σ ^ 2 • (1 : Matrix (Fin M) (Fin M) ℝ) := by
      ext b i j; rw [bceCov_def, nuggetMatrix_apply]; rfl
    rw [heq, show S₀ = squaredExpGramMatrix lamX betaX xs + σ ^ 2 • 1 from nuggetMatrix_def _ _]
    exact (tendsto_bceSurrogateCov xs hp hlam hβX hθ).add tendsto_const_nhds
  exact tendsto_mvnNegLogLik_zero_left (posDef_nuggetMatrix_squaredExpGramMatrix xs hlam.le hβX hσ)
    (tendsto_bceSurrogateMean_zero xs hp ySyn hlam hβX hθ) hcov z

end UninformativeSurrogateCollapse

/-- **Constant-potential posterior collapse** (`π_Θ`-a.e. constant potential). -/
theorem gibbsPosterior_eq_self_of_ae_const {Θ : Type*} [MeasurableSpace Θ]
    (π_Θ : Measure Θ) [IsProbabilityMeasure π_Θ] {Φ : Θ → ℝ} {c : ℝ}
    (hΦ : ∀ᵐ θ ∂π_Θ, Φ θ = c) : gibbsPosterior π_Θ Φ = π_Θ := by
  have hZ : weightedGibbsPartition π_Θ (fun _ ↦ 1) Φ = Real.exp (-c) := by
    rw [← gibbsPartition_def, gibbsPartition_eq_integral]
    have hcongr : (fun θ ↦ Real.exp (-Φ θ)) =ᵐ[π_Θ] fun _ ↦ Real.exp (-c) := by
      filter_upwards [hΦ] with θ hθ; rw [hθ]
    rw [integral_congr_ae hcongr, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hd_ae : (fun θ ↦ ENNReal.ofReal (weightedGibbsDensity π_Θ (fun _ ↦ 1) Φ θ)) =ᵐ[π_Θ]
      (1 : Θ → ℝ≥0∞) := by
    filter_upwards [hΦ] with θ hθ
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, hZ, hθ, one_mul,
      inv_mul_cancel₀ (Real.exp_ne_zero _), ENNReal.ofReal_one, Pi.one_apply]
  rw [gibbsPosterior_def, weightedGibbsPosterior_def, withDensity_congr_ae hd_ae, withDensity_one]

/-- Everywhere-constant specialization: if `∀ θ, Φ θ = c`, `gibbsPosterior π_Θ Φ = π_Θ`. -/
theorem gibbsPosterior_eq_self_of_const {Θ : Type*} [MeasurableSpace Θ]
    (π_Θ : Measure Θ) [IsProbabilityMeasure π_Θ] {Φ : Θ → ℝ} {c : ℝ}
    (hΦ : ∀ θ, Φ θ = c) : gibbsPosterior π_Θ Φ = π_Θ :=
  gibbsPosterior_eq_self_of_ae_const π_Θ (ae_of_all π_Θ hΦ)

/-- At the `betaTheta → 0` uninformative-surrogate limit, `gibbsPosterior π_Θ` collapses to `π_Θ`.
-/
theorem gibbsPosterior_bceLimit_eq_prior {X Θ : Type*} [Norm X] [Sub X] [MeasurableSpace Θ]
    {M : ℕ} (π_Θ : Measure Θ) [IsProbabilityMeasure π_Θ] (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (lamX betaX σ : ℝ) : gibbsPosterior π_Θ
    (fun _ : Θ ↦ mvnNegLogLik 0 (nuggetMatrix (squaredExpGramMatrix lamX betaX xs) (σ ^ 2)) z) =
    π_Θ := gibbsPosterior_eq_self_of_const π_Θ (fun _ ↦ rfl)

end BceStrategy

end Papers.arxiv_2509_18998
