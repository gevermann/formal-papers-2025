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

public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Papers.arxiv_2509_18998.ErrorAndPosteriorStats

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Experimental Observation Models, Latin Hypercube Sampling, and Bayesian Inference (BI)

Formalizes the foundational observation/mismatch models, centered squared-exponential GP laws,
$d$-dimensional Latin Hypercube Sampling (LHS) stratification and empty-subcube clustering,
calibration strategy hyperparameter records, and Bayesian Inference (BI) covariance, likelihood,
MAP-mismatch equivalence, and posterior properness (`arXiv:2509.18998v1`, Sections 3.1–3.5 and
Section 4.2).

## Main declarations

* `Papers.arxiv_2509_18998.isProbabilityMeasure_weightedGibbsPosterior_nugget` and
  `Papers.arxiv_2509_18998.isProbabilityMeasure_gibbsPosterior_nugget`: general properness
  (`IsProbabilityMeasure`) criteria for Gaussian Gibbs posteriors with nugget covariance
  $K(p) + \sigma(p)^2 I_M$ under a uniform lower bound $|\sigma(p)| \ge \delta_0 > 0$.
* `Papers.arxiv_2509_18998.experimentalObs`, `Papers.arxiv_2509_18998.kohObs`,
  `Papers.arxiv_2509_18998.modelEvalLp`, `Papers.arxiv_2509_18998.euclideanMismatchSq`,
  `Papers.arxiv_2509_18998.euclideanMismatchSq_eq_sum_calibrationDeviation`,
  `Papers.arxiv_2509_18998.isMeanCovGaussianProcess_centeredSquaredExp`,
  `Papers.arxiv_2509_18998.hasLaw_toLp_fin_centeredSquaredExp`, and
  `Papers.arxiv_2509_18998.hasLaw_toLp_fin_of_hasLaw_squaredExp`: noisy experimental and
  Kennedy–O'Hagan observation decompositions, Euclidean mismatch functional, and finite-sample
  Gaussian process marginal laws.
* `Papers.arxiv_2509_18998.lhsStratum`, `Papers.arxiv_2509_18998.lhsPoint`,
  `Papers.arxiv_2509_18998.lhsPoint_mem_Icc`,
  `Papers.arxiv_2509_18998.lhsPoint_mem_lhsStratum_iff`,
  `Papers.arxiv_2509_18998.lhsPoint_marginal_stratification`,
  `Papers.arxiv_2509_18998.lhsPoint_injective`,
  `Papers.arxiv_2509_18998.posDef_anisoSquaredExpGramMatrix_of_lhs`,
  `Papers.arxiv_2509_18998.card_empty_cells_ge`,
  `Papers.arxiv_2509_18998.lhs_empty_subcubes`, and
  `Papers.arxiv_2509_18998.lhs_refl_diagonal_clustering`: $d$-dimensional LHS design box
  containment, 1D marginal stratification, pairwise distinctness, Gram positive definiteness,
  high-dimensional empty-subcube lower bound $N^d - N > 0$, and diagonal clustering.
* `Papers.arxiv_2509_18998.BceHyperparams`, `Papers.arxiv_2509_18998.BcdHyperparams`,
  `Papers.arxiv_2509_18998.BcedHyperparams`, and
  `Papers.arxiv_2509_18998.calibrationStrategy_param_counts`: hyperparameter records for
  BCE, BCD, and BCED together with the Section 4.2 parameter-count identities.
* `Papers.arxiv_2509_18998.biCov`, `Papers.arxiv_2509_18998.posSemidef_biCov`,
  `Papers.arxiv_2509_18998.posDef_biCov`, `Papers.arxiv_2509_18998.biNegLogLik`,
  `Papers.arxiv_2509_18998.biNegLogLik_eq_euclideanMismatchSq`,
  `Papers.arxiv_2509_18998.isMaxOn_biGibbsDensity_iff_isMinOn_euclideanMismatchSq`,
  `Papers.arxiv_2509_18998.isProbabilityMeasure_biPosterior_fixedSigma`,
  `Papers.arxiv_2509_18998.isProbabilityMeasure_weightedBiPosterior`, and
  `Papers.arxiv_2509_18998.isProbabilityMeasure_biPosterior`: isotropic noise covariance
  $\Sigma_{\mathrm{BI}} = \sigma^2 I_M$, BI negative log-likelihood, MAP-mismatch equivalence,
  and fixed-$\sigma$ / joint Gibbs posterior properness.

## Source correspondence

From `ex_article.tex` (`arXiv:2509.18998v1`): Sections 3.1–3.4, Section 3.5,
and Section 4.2 (lines 601–654).
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open Finset Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Topology

section NuggetPosteriorHelpers

private lemma det_nuggetMatrix_ge_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ Fintype.card ι ≤ (nuggetMatrix K τ).det := by
  have hB : (nuggetMatrix K τ).PosSemidef :=
    (nuggetMatrix_def K τ).symm ▸ hK.add (Matrix.PosSemidef.one.smul hτ)
  have heig : ∀ i : ι, τ ≤ hB.isHermitian.eigenvalues i := fun i ↦ by
    let v : ι → ℝ := ⇑(hB.isHermitian.eigenvectorBasis i)
    have hvv : star v ⬝ᵥ v = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq,
        hB.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hev : hB.isHermitian.eigenvalues i = star v ⬝ᵥ (nuggetMatrix K τ *ᵥ v) := by
      simpa [v] using hB.isHermitian.eigenvalues_eq i
    rw [hev, nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    linarith [hK.dotProduct_mulVec_nonneg v]
  rw [hB.isHermitian.det_eq_prod_eigenvalues]
  calc τ ^ Fintype.card ι = ∏ _ : ι, τ := by simp
    _ ≤ ∏ i : ι, hB.isHermitian.eigenvalues i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ hτ) (fun i _ ↦ heig i)

private lemma aestronglyMeasurable_mvnNegLogLik {P : Type*} [MeasurableSpace P] {ψ₀ : Measure P}
    {M : ℕ} {μ : P → EuclideanSpace ℝ (Fin M)} {S : P → Matrix (Fin M) (Fin M) ℝ}
    (hμ : AEMeasurable μ ψ₀) (hS : AEMeasurable S ψ₀) (z : EuclideanSpace ℝ (Fin M)) :
    AEStronglyMeasurable (fun p ↦ mvnNegLogLik (μ p) (S p) z) ψ₀ := by
  have hdet := continuous_id.matrix_det.measurable.comp_aemeasurable hS
  have hS_inv : AEMeasurable (fun p ↦ (S p)⁻¹) ψ₀ :=
    (funext fun p ↦ show (S p)⁻¹ = ((S p).det)⁻¹ • (S p).adjugate by
      ext i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']) ▸
      hdet.inv.smul (continuous_id.matrix_adjugate.measurable.comp_aemeasurable hS)
  have hdiff (j : Fin M) : AEMeasurable (fun p ↦ (z - μ p) j) ψ₀ :=
    (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) j).measurable.comp_aemeasurable
      (aemeasurable_const.sub hμ)
  have hquad : AEMeasurable (fun p ↦ ⟪z - μ p, (S p)⁻¹.toEuclideanLin (z - μ p)⟫_ℝ) ψ₀ := by
    have heq : (fun p ↦ ⟪z - μ p, (S p)⁻¹.toEuclideanLin (z - μ p)⟫_ℝ) =
        fun p ↦ ∑ i : Fin M, (∑ j : Fin M, (S p)⁻¹ i j * (z - μ p) j) * (z - μ p) i := by
      ext p; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [heq]; exact Finset.aemeasurable_fun_sum _ fun i _ ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Matrix.measurable_apply.comp_aemeasurable hS_inv).mul (hdiff j)).mul (hdiff i)
  have heq : (fun p ↦ mvnNegLogLik (μ p) (S p) z) =
      fun p ↦ ((Fintype.card (Fin M) : ℝ) * Real.log (2 * Real.pi) + Real.log (S p).det +
        ⟪z - μ p, (S p)⁻¹.toEuclideanLin (z - μ p)⟫_ℝ) / 2 := funext fun p ↦ mvnNegLogLik_def _ _ z
  rw [heq]; exact (((aemeasurable_const.add hdet.log).add hquad).div_const 2).aestronglyMeasurable

/-- Weighted properness (`IsProbabilityMeasure`) of a Gibbs posterior with nugget covariance
`nuggetMatrix (K p) (σ p ^ 2)` when `|σ p| ≥ δ₀ > 0` `ψ₀`-a.e. -/
theorem isProbabilityMeasure_weightedGibbsPosterior_nugget {P : Type*} [MeasurableSpace P]
    {ψ₀ : Measure P} [NeZero ψ₀] {A : P → ℝ} {M : ℕ}
    {μ : P → EuclideanSpace ℝ (Fin M)} {K : P → Matrix (Fin M) (Fin M) ℝ} {σ : P → ℝ}
    {δ₀ : ℝ} (hδ : 0 < δ₀) (hA_pos : ∀ᵐ p ∂ψ₀, 0 < A p) (hA_int : Integrable A ψ₀)
    (hμ : AEMeasurable μ ψ₀) (hK : AEMeasurable K ψ₀) (hσ : AEMeasurable σ ψ₀)
    (hK_psd : ∀ᵐ p ∂ψ₀, (K p).PosSemidef) (hσ_bdd : ∀ᵐ p ∂ψ₀, δ₀ ≤ |σ p|)
    (z : EuclideanSpace ℝ (Fin M)) : IsProbabilityMeasure (weightedGibbsPosterior ψ₀ A
      (fun p ↦ mvnNegLogLik (μ p) (nuggetMatrix (K p) (σ p ^ 2)) z)) := by
  have hS_meas : AEMeasurable (fun p ↦ nuggetMatrix (K p) (σ p ^ 2)) ψ₀ :=
    AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ by
      simp only [nuggetMatrix_apply]
      exact (Matrix.measurable_apply.comp_aemeasurable hK).add
        ((hσ.pow_const 2).mul aemeasurable_const)
  have hS_psd : ∀ᵐ p ∂ψ₀, (nuggetMatrix (K p) (σ p ^ 2)).PosSemidef := by
    filter_upwards [hK_psd] with p hp; rw [nuggetMatrix_def]
    exact hp.add ((Matrix.PosSemidef.one (R := ℝ)).smul (sq_nonneg _))
  have hdet_bdd : ∀ᵐ p ∂ψ₀,
      Real.log ((δ₀ ^ 2) ^ M) ≤ Real.log (nuggetMatrix (K p) (σ p ^ 2)).det := by
    filter_upwards [hK_psd, hσ_bdd] with p hp hσp
    have hτ : δ₀ ^ 2 ≤ σ p ^ 2 := by rw [← sq_abs (σ p)]; exact pow_le_pow_left₀ hδ.le hσp 2
    have hdet : (σ p ^ 2) ^ M ≤ (nuggetMatrix (K p) (σ p ^ 2)).det := by
      simpa using det_nuggetMatrix_ge_pow hp (sq_nonneg (σ p))
    exact Real.log_le_log (pow_pos (pow_pos hδ 2) M)
      ((pow_le_pow_left₀ (pow_nonneg hδ.le 2) hτ M).trans hdet)
  exact isProbabilityMeasure_weightedGibbsPosterior_mvnNegLogLik hA_pos hA_int
    (aestronglyMeasurable_mvnNegLogLik hμ hS_meas z) hS_psd hdet_bdd

/-- Properness (`IsProbabilityMeasure`) of a Gibbs posterior with nugget covariance
`nuggetMatrix (K p) (σ p ^ 2)` when `|σ p| ≥ δ₀ > 0` `ψ₀`-a.e. -/
theorem isProbabilityMeasure_gibbsPosterior_nugget {P : Type*} [MeasurableSpace P]
    {ψ₀ : Measure P} [IsFiniteMeasure ψ₀] [NeZero ψ₀] {M : ℕ}
    {μ : P → EuclideanSpace ℝ (Fin M)} {K : P → Matrix (Fin M) (Fin M) ℝ} {σ : P → ℝ}
    {δ₀ : ℝ} (hδ : 0 < δ₀) (hμ : AEMeasurable μ ψ₀) (hK : AEMeasurable K ψ₀)
    (hσ : AEMeasurable σ ψ₀) (hK_psd : ∀ᵐ p ∂ψ₀, (K p).PosSemidef)
    (hσ_bdd : ∀ᵐ p ∂ψ₀, δ₀ ≤ |σ p|) (z : EuclideanSpace ℝ (Fin M)) : IsProbabilityMeasure
      (gibbsPosterior ψ₀ (fun p ↦ mvnNegLogLik (μ p) (nuggetMatrix (K p) (σ p ^ 2)) z)) :=
  (gibbsPosterior_def ψ₀ _).symm ▸ isProbabilityMeasure_weightedGibbsPosterior_nugget hδ
    (ae_of_all _ fun _ ↦ zero_lt_one) (integrable_const 1) hμ hK hσ hK_psd hσ_bdd z

end NuggetPosteriorHelpers

/-! ### 1. Experimental Observations, Euclidean Mismatch, and Kennedy–O'Hagan GP Split -/

section ExperimentalAndKOH

/-- Noisy experimental observation model $z(x) = \varphi(x) + \varepsilon(x)$. -/
def experimentalObs {X : Type*} (phi eps : X → ℝ) (x : X) : ℝ := phi x + eps x
lemma experimentalObs_def {X : Type*} (phi eps : X → ℝ) :
    experimentalObs phi eps = fun x ↦ phi x + eps x := rfl
@[simp, grind =] lemma experimentalObs_apply {X : Type*} (phi eps : X → ℝ) (x : X) :
    experimentalObs phi eps x = phi x + eps x := rfl
/-- Kennedy–O'Hagan decomposition $z(x) = \eta(x; \theta) + \delta(x) + \varepsilon(x)$. -/
def kohObs {X Θ : Type*} (η : X → Θ → ℝ) (δ ε : X → ℝ) (θ : Θ) (x : X) : ℝ :=
  η x θ + δ x + ε x
lemma kohObs_def {X Θ : Type*} (η : X → Θ → ℝ) (δ ε : X → ℝ) (θ : Θ) :
    kohObs η δ ε θ = fun x ↦ η x θ + δ x + ε x := rfl
@[simp, grind =] lemma kohObs_apply {X Θ : Type*} (η : X → Θ → ℝ) (δ ε : X → ℝ) (θ : Θ)
    (x : X) : kohObs η δ ε θ x = η x θ + δ x + ε x := rfl

section EvalAndMismatch
variable {X Θ : Type*} {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
/-- Finite-dataset model evaluation vector $(\eta(x_i; \theta))_{i=0}^{M-1}$. -/
def modelEvalLp (θ : Θ) : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun i ↦ η (xs i) θ
lemma modelEvalLp_def (θ : Θ) : modelEvalLp η xs θ = WithLp.toLp 2 fun i ↦ η (xs i) θ := rfl
@[simp, grind =] lemma modelEvalLp_apply (θ : Θ) (i : Fin M) :
    modelEvalLp η xs θ i = η (xs i) θ := rfl
/-- Continuity of `modelEvalLp η xs` when every coordinate `θ ↦ η (xs i) θ` is continuous. -/
@[fun_prop] theorem continuous_modelEvalLp [TopologicalSpace Θ] {η : X → Θ → ℝ}
    (xs : Fin M → X) (hη : ∀ i, Continuous fun θ ↦ η (xs i) θ) : Continuous (modelEvalLp η xs) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℝ)).comp (continuous_pi hη)
/-- Almost-everywhere strong measurability of `modelEvalLp η xs`. -/
theorem aestronglyMeasurable_modelEvalLp [MeasurableSpace Θ] {ψ₀ : Measure Θ} {η : X → Θ → ℝ}
    (xs : Fin M → X) (hη : ∀ i, AEMeasurable (fun θ ↦ η (xs i) θ) ψ₀) :
    AEStronglyMeasurable (modelEvalLp η xs) ψ₀ :=
  ((WithLp.measurable_toLp 2 (Fin M → ℝ)).comp_aemeasurable
    (AEMeasurable.of_eval hη)).aestronglyMeasurable
/-- Finite-dataset squared Euclidean mismatch $\|z - \eta(\boldsymbol{x}; \theta)\|_2^2$. -/
noncomputable def euclideanMismatchSq (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) : ℝ :=
  ‖z - WithLp.toLp 2 (fun i ↦ η (xs i) θ)‖ ^ 2
lemma euclideanMismatchSq_def (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) :
    euclideanMismatchSq η xs z θ = ‖z - modelEvalLp η xs θ‖ ^ 2 := rfl
/-- Nonnegativity of `euclideanMismatchSq`. -/
theorem euclideanMismatchSq_nonneg (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) :
    0 ≤ euclideanMismatchSq η xs z θ := sq_nonneg _
/-- Coordinate-sum equivalence: `euclideanMismatchSq η xs z θ = ∑ i, (z i - η (xs i) θ) ^ 2`. -/
theorem euclideanMismatchSq_eq_sum (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) :
    euclideanMismatchSq η xs z θ = ∑ i : Fin M, (z i - η (xs i) θ) ^ 2 := by
  rw [euclideanMismatchSq_def, EuclideanSpace.real_norm_sq_eq]; simp [modelEvalLp_apply]
/-- Zero-mismatch characterization: `euclideanMismatchSq η xs z θ = 0 ↔ ∀ i, η (xs i) θ = z i`.
-/
theorem euclideanMismatchSq_eq_zero_iff (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) :
    euclideanMismatchSq η xs z θ = 0 ↔ ∀ i : Fin M, η (xs i) θ = z i := by
  rw [euclideanMismatchSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h i ↦ (congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v i) h).symm,
    fun h ↦ by ext i; exact (h i).symm⟩
end EvalAndMismatch

/-- Bridge to `Papers.arxiv_2509_18998.calibrationDeviation` on $X = \mathbb{R}$. -/
theorem euclideanMismatchSq_eq_sum_calibrationDeviation {Θ : Type*} {M : ℕ} (η : ℝ → Θ → ℝ)
    (xs : Fin M → ℝ) (z : ℝ → ℝ) (θ : Θ) : euclideanMismatchSq η xs
    (WithLp.toLp 2 fun i ↦ z (xs i)) θ = ∑ i : Fin M, calibrationDeviation z η θ (xs i) ^ 2 := by
  rw [euclideanMismatchSq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [calibrationDeviation_apply, PiLp.toLp_apply]

/-- Centered squared-exponential GP realization (`m ≡ 0`) on a real inner-product domain `X`. -/
theorem isMeanCovGaussianProcess_centeredSquaredExp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0) :
    IsMeanCovGaussianProcess (fun x (ω : X → ℝ) ↦ ω x) 0 (squaredExpKernel lam beta)
      (squaredExpProcessLaw 0 lam beta hlam hbeta) := by
  rw [squaredExpProcessLaw_def]
  exact isMeanCovGaussianProcess_gaussianProcessLaw 0
    (isCovarianceKernel_squaredExpKernel hlam hbeta)

/-- Finite-sample `EuclideanSpace ℝ (Fin M)` marginal law of `squaredExpProcessLaw 0 lam beta`.
-/
theorem hasLaw_toLp_fin_centeredSquaredExp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {M : ℕ} {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : beta ≠ 0)
    (xs : Fin M → X) : HasLaw (fun ω : X → ℝ ↦ WithLp.toLp 2 fun i ↦ ω (xs i))
      (multivariateGaussian 0 (squaredExpGramMatrix lam beta xs))
      (squaredExpProcessLaw 0 lam beta hlam hbeta) := by
  have hlaw := (isMeanCovGaussianProcess_centeredSquaredExp hlam hbeta).hasLaw_toLp_fin xs
  have hmean : (WithLp.toLp 2 fun i : Fin M ↦ (0 : X → ℝ) (xs i)) = 0 := by ext; simp
  have hcov : (Matrix.of fun i j : Fin M ↦ squaredExpKernel lam beta (xs i) (xs j)) =
      squaredExpGramMatrix lam beta xs := by
    ext i j; exact (squaredExpGramMatrix_apply lam beta xs i j).symm
  rwa [hmean, hcov] at hlaw

/-- Finite-sample pushforward law of any process `δ` distributed as `squaredExpProcessLaw 0`. -/
theorem hasLaw_toLp_fin_of_hasLaw_squaredExp {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {M : ℕ} {lam beta : ℝ} (hlam : 0 ≤ lam)
    (hbeta : beta ≠ 0) {δ : Ω → X → ℝ}
    (hδ : HasLaw δ (squaredExpProcessLaw 0 lam beta hlam hbeta) P) (xs : Fin M → X) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ δ ω (xs i))
      (multivariateGaussian 0 (squaredExpGramMatrix lam beta xs)) P :=
  (hasLaw_toLp_fin_centeredSquaredExp hlam hbeta xs).comp hδ

end ExperimentalAndKOH

/-! ### 2. Latin Hypercube Sampling (LHS) Designs and High-Dimensional Clustering -/

section LatinHypercubeSampling

/-- Half-open marginal LHS stratum $[a + (b - a)\frac{k}{N}, a + (b - a)\frac{k+1}{N})$. -/
noncomputable def lhsStratum {N : ℕ} (a b : ℝ) (k : Fin N) : Set ℝ :=
  Set.Ico (a + (b - a) * ((k : ℝ) / (N : ℝ))) (a + (b - a) * (((k : ℝ) + 1) / (N : ℝ)))
lemma lhsStratum_def {N : ℕ} (a b : ℝ) (k : Fin N) : lhsStratum a b k =
    Set.Ico (a + (b - a) * ((k : ℝ) / (N : ℝ))) (a + (b - a) * (((k : ℝ) + 1) / (N : ℝ))) := rfl
/-- $d$-dimensional Latin Hypercube sample $x_i \in [a, b]^d$. -/
noncomputable def lhsPoint {N d : ℕ} (a b : ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ a + (b - a) * (((π r i : ℕ) + u i r) / (N : ℝ))
lemma lhsPoint_def {N d : ℕ} (a b : ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (i : Fin N) : lhsPoint a b π u i =
      WithLp.toLp 2 fun r ↦ a + (b - a) * (((π r i : ℕ) + u i r) / (N : ℝ)) := rfl
@[simp, grind =] lemma lhsPoint_apply {N d : ℕ} (a b : ℝ) (π : Fin d → Equiv.Perm (Fin N))
    (u : Fin N → Fin d → ℝ) (i : Fin N) (r : Fin d) :
    lhsPoint a b π u i r = a + (b - a) * (((π r i : ℕ) + u i r) / (N : ℝ)) := rfl

/-- Box containment of `lhsPoint` inside `[a, b]^d` when `a ≤ b` and `0 ≤ u i r ≤ 1`. -/
theorem lhsPoint_mem_Icc {N d : ℕ} {a b : ℝ} (hab : a ≤ b) (π : Fin d → Equiv.Perm (Fin N))
    {u : Fin N → Fin d → ℝ} (hu : ∀ i r, 0 ≤ u i r ∧ u i r ≤ 1) (i : Fin N) (r : Fin d) :
    lhsPoint a b π u i r ∈ Set.Icc a b := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hk : ((π r i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (π r i).isLt
  have h0 : 0 ≤ (((π r i : ℕ) : ℝ) + u i r) / (N : ℝ) :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _) (hu i r).1) hNpos.le
  have h1 : (((π r i : ℕ) : ℝ) + u i r) / (N : ℝ) ≤ 1 :=
    (div_le_one hNpos).mpr (by linarith [(hu i r).2])
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab; rw [lhsPoint_apply]
  exact ⟨by linarith [mul_nonneg hba h0], by linarith [mul_le_of_le_one_right hba h1]⟩

/-- Exact stratum membership equivalence for `lhsPoint` when `a < b` and `0 ≤ u i r < 1`. -/
theorem lhsPoint_mem_lhsStratum_iff {N d : ℕ} {a b : ℝ} (hab : a < b)
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ}
    (hu : ∀ i r, 0 ≤ u i r ∧ u i r < 1) (i : Fin N) (r : Fin d) (k : Fin N) :
    lhsPoint a b π u i r ∈ lhsStratum a b k ↔ π r i = k := by
  have hba : 0 < b - a := sub_pos.mpr hab; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hlo : 0 ≤ u i r := (hu i r).1; have hhi : u i r < 1 := (hu i r).2
  simp only [lhsStratum_def, Set.mem_Ico, lhsPoint_apply]; constructor
  · rintro ⟨h1, h2⟩
    have h1' := (div_le_div_iff_of_pos_right hNpos).mp
      ((mul_le_mul_iff_right₀ hba).mp ((add_le_add_iff_left a).mp h1))
    have h2' := (div_lt_div_iff_of_pos_right hNpos).mp
      ((mul_lt_mul_iff_right₀ hba).mp ((add_lt_add_iff_left a).mp h2))
    have hk_le : (k : ℕ) < (π r i : ℕ) + 1 := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_one]; linarith
    have hpi_le : (π r i : ℕ) < (k : ℕ) + 1 := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_one]; linarith
    exact Fin.ext (by omega)
  · intro hik; subst hik
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hNpos.le) hba.le) a,
      add_lt_add_right (mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (by linarith) hNpos) hba) a⟩

/-- **Exact 1D marginal stratification of LHS**: for every `r : Fin d` and `k : Fin N`, a unique
sample `i = (π r).symm k` lies in `lhsStratum a b k` (`Finset.card = 1`). -/
theorem lhsPoint_marginal_stratification {N d : ℕ} {a b : ℝ} (hab : a < b)
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ}
    (hu : ∀ i r, 0 ≤ u i r ∧ u i r < 1) (r : Fin d) (k : Fin N) :
    (∃! i : Fin N, lhsPoint a b π u i r ∈ lhsStratum a b k) ∧
      ∀ [DecidablePred fun i : Fin N ↦ lhsPoint a b π u i r ∈ lhsStratum a b k],
        (Finset.univ.filter fun i : Fin N ↦ lhsPoint a b π u i r ∈ lhsStratum a b k).card = 1 := by
  have hiff (i : Fin N) : lhsPoint a b π u i r ∈ lhsStratum a b k ↔ i = (π r).symm k := by
    rw [lhsPoint_mem_lhsStratum_iff hab π hu i r k, eq_comm, (π r).eq_symm_apply, eq_comm]
  refine ⟨⟨(π r).symm k, (hiff _).mpr rfl, fun i hi ↦ (hiff i).mp hi⟩, @fun _ ↦ ?_⟩
  have hfilt : (Finset.univ.filter fun i : Fin N ↦
      lhsPoint a b π u i r ∈ lhsStratum a b k) = {(π r).symm k} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hiff]
  rw [hfilt, Finset.card_singleton]

/-- **Pairwise distinctness of LHS sample points** (`Nonempty (Fin d)`, `a < b`, `0 ≤ u < 1`). -/
theorem lhsPoint_injective {N d : ℕ} [Nonempty (Fin d)] {a b : ℝ} (hab : a < b)
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ}
    (hu : ∀ i r, 0 ≤ u i r ∧ u i r < 1) : Function.Injective (lhsPoint a b π u) := by
  intro i j hij; obtain ⟨r⟩ := ‹Nonempty (Fin d)›
  have hr : lhsPoint a b π u i r = lhsPoint a b π u j r :=
    congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) hij
  have hi := (lhsPoint_mem_lhsStratum_iff hab π hu i r (π r i)).mpr rfl
  exact (π r).injective ((lhsPoint_mem_lhsStratum_iff hab π hu j r (π r i)).mp (hr ▸ hi)).symm

/-- **Strictly positive-definite, invertible anisotropic Gram matrix from an LHS design**. -/
theorem posDef_anisoSquaredExpGramMatrix_of_lhs {X Θ : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] {Msyn : ℕ}
    {pSyn : Fin Msyn → X × Θ} (hp : Function.Injective pSyn) {lamX betaX betaTheta : ℝ}
    (hlam : 0 < lamX) (hβX : betaX ≠ 0) (hβΘ : betaTheta ≠ 0) :
    (anisoSquaredExpGramMatrix lamX betaX betaTheta pSyn).PosDef ∧
      0 < (anisoSquaredExpGramMatrix lamX betaX betaTheta pSyn).det ∧
      IsUnit (anisoSquaredExpGramMatrix lamX betaX betaTheta pSyn) :=
  ⟨posDef_anisoSquaredExpGramMatrix hp hlam hβX hβΘ,
    det_anisoSquaredExpGramMatrix_pos hp hlam hβX hβΘ,
    isUnit_anisoSquaredExpGramMatrix hp hlam hβX hβΘ⟩

/-- **High-dimensional empty-subcube theorem**: any `N`-point design in `(Fin d → Fin N)` with
`2 ≤ N`, `2 ≤ d` leaves at least `N ^ d - N > 0` grid cells unoccupied. -/
theorem card_empty_cells_ge {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) (cell : Fin N → (Fin d → Fin N)) :
    N ^ d - N ≤ (Finset.univ.filter fun c : Fin d → Fin N ↦ ∀ i : Fin N, cell i ≠ c).card ∧
      0 < N ^ d - N := by
  classical
  have hfilt : (Finset.univ.filter fun c : Fin d → Fin N ↦ ∀ i : Fin N, cell i ≠ c) =
      Finset.univ \ Finset.univ.image cell := by ext c; simp [Finset.mem_sdiff, Finset.mem_image]
  have himg_le : (Finset.univ.image cell).card ≤ N := (Finset.card_image_le).trans (by simp)
  have hsub : (Finset.univ \ Finset.univ.image cell).card =
      N ^ d - (Finset.univ.image cell).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hlt : N < N ^ d := by
    have hN2 : N < N * N := lt_mul_of_one_lt_right (by omega) (by omega)
    have hpow : N ^ 2 ≤ N ^ d := Nat.pow_le_pow_right (by omega) hd
    have hsq : N * N = N ^ 2 := by ring
    omega
  refine ⟨?_, Nat.sub_pos_of_lt hlt⟩; rw [hfilt, hsub]; exact Nat.sub_le_sub_left himg_le (N ^ d)

/-- Specialization of `card_empty_cells_ge` directly to `lhsPoint a b π u`. -/
theorem lhs_empty_subcubes {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) {a b : ℝ} (hab : a < b)
    (π : Fin d → Equiv.Perm (Fin N)) {u : Fin N → Fin d → ℝ}
    (hu : ∀ i r, 0 ≤ u i r ∧ u i r < 1) :
    (∀ [DecidablePred fun c : Fin d → Fin N ↦
        ∀ i : Fin N, ¬ ∀ r : Fin d, lhsPoint a b π u i r ∈ lhsStratum a b (c r)],
      N ^ d - N ≤ (Finset.univ.filter fun c : Fin d → Fin N ↦
        ∀ i : Fin N, ¬ ∀ r : Fin d, lhsPoint a b π u i r ∈ lhsStratum a b (c r)).card) ∧
      0 < N ^ d - N := by
  refine ⟨@fun _ ↦ ?_, (card_empty_cells_ge hN hd (fun i r ↦ π r i)).2⟩
  have hiff (c : Fin d → Fin N) :
      (∀ i : Fin N, ¬ ∀ r : Fin d, lhsPoint a b π u i r ∈ lhsStratum a b (c r)) ↔
        ∀ i : Fin N, (fun r ↦ π r i) ≠ c := by
    simp only [ne_eq, funext_iff]; exact forall_congr' fun i ↦ not_congr <| forall_congr' fun r ↦
      lhsPoint_mem_lhsStratum_iff hab π hu i r (c r)
  have hcard_eq : (Finset.univ.filter fun c : Fin d → Fin N ↦
      ∀ i : Fin N, ¬ ∀ r : Fin d, lhsPoint a b π u i r ∈ lhsStratum a b (c r)).card =
      (Finset.univ.filter fun c : Fin d → Fin N ↦ ∀ i : Fin N, (fun r ↦ π r i) ≠ c).card :=
    Finset.card_bij (fun c _ ↦ c) (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c,
      (hiff c).mp (Finset.mem_filter.mp hc).2⟩) (fun _ _ _ _ h ↦ h)
      (fun c hc ↦ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c,
        (hiff c).mpr (Finset.mem_filter.mp hc).2⟩, rfl⟩)
  rw [hcard_eq]; exact (card_empty_cells_ge hN hd (fun i r ↦ π r i)).1

/-- **Diagonal clustering under identical coordinate permutations** (`∀ r, π r = Equiv.refl`). -/
theorem lhs_refl_diagonal_clustering {N d : ℕ} {a b : ℝ} (hab : a < b)
    (π : Fin d → Equiv.Perm (Fin N)) (hπ : ∀ r, π r = Equiv.refl (Fin N))
    {u : Fin N → Fin d → ℝ} (hu : ∀ i r, 0 ≤ u i r ∧ u i r < 1) :
    (∀ i : Fin N, ∀ r : Fin d, lhsPoint a b π u i r ∈ lhsStratum a b i) ∧
      (∀ c : Fin d → Fin N, (∃ r s : Fin d, c r ≠ c s) →
        ∀ i : Fin N, ¬ ∀ r : Fin d, lhsPoint a b π u i r ∈ lhsStratum a b (c r)) := by
  refine ⟨fun i r ↦ (lhsPoint_mem_lhsStratum_iff hab π hu i r i).mpr (by simp [hπ r]), ?_⟩
  rintro c ⟨r, s, hrs⟩ i hc
  have hr := (lhsPoint_mem_lhsStratum_iff hab π hu i r (c r)).mp (hc r)
  have hs := (lhsPoint_mem_lhsStratum_iff hab π hu i s (c s)).mp (hc s)
  simp only [hπ r, hπ s, Equiv.refl_apply] at hr hs; exact hrs (hr.symm.trans hs)

end LatinHypercubeSampling

/-! ### 3. Calibration Hyperparameters and Bayesian Inference (BI) -/

section Hyperparameters

/-- Surrogate GP hyperparameters $(\beta_x, \beta_\theta, \lambda_x)$ for BCE/BCED. -/
@[ext] structure BceHyperparams where
  /-- Input lengthscale $\beta_x$. -/ betaX : ℝ
  /-- Parameter lengthscale $\beta_\theta$. -/ betaTheta : ℝ
  /-- Surrogate signal variance $\lambda_x$. -/ lamX : ℝ
/-- Discrepancy GP hyperparameters $(\beta_d, \lambda_d)$ for BCD/BCED. -/
@[ext] structure BcdHyperparams where
  /-- Discrepancy lengthscale $\beta_d$. -/ betaD : ℝ
  /-- Discrepancy signal variance $\lambda_d$. -/ lamD : ℝ
/-- Combined surrogate and discrepancy hyperparameters for BCED. -/
@[ext] structure BcedHyperparams where
  /-- Surrogate hyperparameters. -/ surrogate : BceHyperparams
  /-- Discrepancy hyperparameters. -/ discrepancy : BcdHyperparams
/-- Section 4.2 parameter counts: BI ($4+1=5$), BCE ($4+3+1=8$), BCD ($4+2+1=7$),
BCED ($4+3+2+1=10$). -/
theorem calibrationStrategy_param_counts :
    4 + 1 = 5 ∧ 4 + 3 + 1 = 8 ∧ 4 + 2 + 1 = 7 ∧ 4 + 3 + 2 + 1 = 10 := by norm_num

end Hyperparameters

section BiStrategy

/-- Isotropic observational noise covariance matrix $\Sigma_{\mathrm{BI}} = \sigma^2 I_M$. -/
noncomputable def biCov (M : ℕ) (σ : ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  σ ^ 2 • (1 : Matrix (Fin M) (Fin M) ℝ)
lemma biCov_def (M : ℕ) (σ : ℝ) : biCov M σ = σ ^ 2 • (1 : Matrix (Fin M) (Fin M) ℝ) := rfl
@[simp, grind =] lemma biCov_apply (M : ℕ) (σ : ℝ) (i j : Fin M) :
    biCov M σ i j = σ ^ 2 * (1 : Matrix (Fin M) (Fin M) ℝ) i j := rfl
/-- Positive semidefiniteness of `biCov M σ`. -/
theorem posSemidef_biCov (M : ℕ) (σ : ℝ) : (biCov M σ).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)
/-- Strict positive definiteness of `biCov M σ` whenever `σ ≠ 0`. -/
theorem posDef_biCov (M : ℕ) {σ : ℝ} (hσ : σ ≠ 0) : (biCov M σ).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Gaussian negative log-likelihood potential for Bayesian Inference (BI). -/
noncomputable def biNegLogLik {X Θ : Type*} {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) (σ : ℝ) : ℝ :=
  mvnNegLogLik (modelEvalLp η xs θ) (biCov M σ) z
lemma biNegLogLik_def {X Θ : Type*} {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) (σ : ℝ) :
    biNegLogLik η xs z θ σ = mvnNegLogLik (modelEvalLp η xs θ) (biCov M σ) z := rfl
/-- Exact `euclideanMismatchSq` representation of `biNegLogLik` for `σ ≠ 0`. -/
theorem biNegLogLik_eq_euclideanMismatchSq {X Θ : Type*} {M : ℕ} (η : X → Θ → ℝ)
    (xs : Fin M → X) (z : EuclideanSpace ℝ (Fin M)) (θ : Θ) {σ : ℝ} (hσ : σ ≠ 0) :
    biNegLogLik η xs z θ σ =
      ((M : ℝ) * Real.log (2 * Real.pi * σ ^ 2) + euclideanMismatchSq η xs z θ / σ ^ 2) / 2 := by
  rw [biNegLogLik_def, biCov_def, mvnNegLogLik_smul_one _ hσ, Fintype.card_fin,
    euclideanMismatchSq_def]

/-- **MAP vs. Euclidean mismatch equivalence for BI**: `θ₀` maximizes `gibbsDensity` on `s` iff
`θ₀` minimizes `euclideanMismatchSq η xs z` on `s`. -/
theorem isMaxOn_biGibbsDensity_iff_isMinOn_euclideanMismatchSq {X Θ : Type*}
    [MeasurableSpace Θ] {ψ₀ : Measure Θ} {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) {σ : ℝ} (hσ : σ ≠ 0)
    (hZ : 0 < gibbsPartition ψ₀ (fun θ ↦ biNegLogLik η xs z θ σ)) (s : Set Θ) (θ₀ : Θ) :
    IsMaxOn (gibbsDensity ψ₀ (fun θ ↦ biNegLogLik η xs z θ σ)) s θ₀ ↔
      IsMinOn (euclideanMismatchSq η xs z) s θ₀ := by
  rw [isMaxOn_gibbsDensity_iff_isMinOn_potential hZ]; refine forall₂_congr fun θ _ ↦ ?_
  change biNegLogLik η xs z θ₀ σ ≤ biNegLogLik η xs z θ σ ↔
    euclideanMismatchSq η xs z θ₀ ≤ euclideanMismatchSq η xs z θ
  rw [biNegLogLik_eq_euclideanMismatchSq η xs z θ₀ hσ,
    biNegLogLik_eq_euclideanMismatchSq η xs z θ hσ]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  exact ⟨fun h ↦ (div_le_div_iff_of_pos_right hσ2).mp (by linarith),
    fun h ↦ by have h1 := div_le_div_of_nonneg_right h hσ2.le; linarith⟩

/-- Properness (`IsProbabilityMeasure`) of the fixed-`σ` BI Gibbs posterior. -/
theorem isProbabilityMeasure_biPosterior_fixedSigma {X Θ : Type*} [MeasurableSpace Θ]
    {ψ₀ : Measure Θ} [IsFiniteMeasure ψ₀] [NeZero ψ₀] {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (σ : ℝ) (hμ : AEStronglyMeasurable (modelEvalLp η xs) ψ₀) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ (fun θ ↦ biNegLogLik η xs z θ σ)) :=
  isProbabilityMeasure_gibbsPosterior_mvnNegLogLik_constCov hμ (posSemidef_biCov M σ) z

/-- Weighted properness (`IsProbabilityMeasure`) of the joint BI Gibbs posterior when
`|σ p| ≥ δ₀ > 0` `ψ₀`-a.e. -/
theorem isProbabilityMeasure_weightedBiPosterior {P X Θ : Type*} [MeasurableSpace P]
    {ψ₀ : Measure P} [NeZero ψ₀] {A : P → ℝ} (hA_pos : ∀ᵐ p ∂ψ₀, 0 < A p)
    (hA_int : Integrable A ψ₀) {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (θ : P → Θ) (σ : P → ℝ) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hμ : AEMeasurable (fun p ↦ modelEvalLp η xs (θ p)) ψ₀) (hσ : AEMeasurable σ ψ₀)
    (hσ_bdd : ∀ᵐ p ∂ψ₀, δ₀ ≤ |σ p|) : IsProbabilityMeasure
      (weightedGibbsPosterior ψ₀ A (fun p ↦ biNegLogLik η xs z (θ p) (σ p))) := by
  have heq : (fun p ↦ biNegLogLik η xs z (θ p) (σ p)) = fun p ↦ mvnNegLogLik
      (modelEvalLp η xs (θ p)) (nuggetMatrix (0 : Matrix (Fin M) (Fin M) ℝ) (σ p ^ 2)) z := by
    ext p; rw [biNegLogLik_def, biCov_def, nuggetMatrix_def, zero_add]
  rw [heq]; exact isProbabilityMeasure_weightedGibbsPosterior_nugget hδ hA_pos hA_int hμ
    aemeasurable_const hσ (ae_of_all _ fun _ ↦ Matrix.PosSemidef.zero) hσ_bdd z

/-- Properness (`IsProbabilityMeasure`) of the joint BI Gibbs posterior when `|σ p| ≥ δ₀ > 0`
`ψ₀`-a.e. -/
theorem isProbabilityMeasure_biPosterior {P X Θ : Type*} [MeasurableSpace P] {ψ₀ : Measure P}
    [IsFiniteMeasure ψ₀] [NeZero ψ₀] {M : ℕ} (η : X → Θ → ℝ) (xs : Fin M → X)
    (z : EuclideanSpace ℝ (Fin M)) (θ : P → Θ) (σ : P → ℝ) {δ₀ : ℝ} (hδ : 0 < δ₀)
    (hμ : AEMeasurable (fun p ↦ modelEvalLp η xs (θ p)) ψ₀) (hσ : AEMeasurable σ ψ₀)
    (hσ_bdd : ∀ᵐ p ∂ψ₀, δ₀ ≤ |σ p|) :
    IsProbabilityMeasure (gibbsPosterior ψ₀ (fun p ↦ biNegLogLik η xs z (θ p) (σ p))) :=
  (gibbsPosterior_def ψ₀ _).symm ▸ isProbabilityMeasure_weightedBiPosterior
    (ae_of_all _ fun _ ↦ zero_lt_one) (integrable_const 1) η xs z θ σ hδ hμ hσ hσ_bdd

end BiStrategy

end Papers.arxiv_2509_18998
