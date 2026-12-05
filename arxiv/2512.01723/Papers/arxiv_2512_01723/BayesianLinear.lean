module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Probabilistic
   Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating Bayesian
   Inference, Causal Models, and Game-Theoretic Allocation", arXiv:2512.01723 (v1),
   https://arxiv.org/abs/2512.01723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Bayesian Linear Model, OLS Limitation, Posterior Concentration, and Variational ELBO

Formalization of the linear regression and Bayesian inference results from Saba Kublashvili,
"Probabilistic Neuro-Symbolic Reasoning for Sparse Historical Data: A Framework Integrating
Bayesian Inference, Causal Models, and Game-Theoretic Allocation" (arXiv:2512.01723v1),
under standard Lean axioms:

- **Proposition 3.2** (Fundamental Limitation of OLS) plus boundary erratum counterexample at
  `n = d` and sharp repair for `n < d`: `ols_nonidentifiable_of_lt`,
  `ols_residual_add_of_mulVec_eq_zero`, `ols_minimizer_not_unique_of_lt`,
  `gramMatrix_isUnit_iff_rank_eq`, `dim_le_of_isUnit_gramMatrix`, and
  `prop_3_2_counterexample_eq_dim`.
- **Definition 3.3 & Theorem 7.1** (Bayesian Historical Linear Model and Bayesian
  Identifiability): `posteriorPrecision`, `posteriorCov`, `posteriorMean`,
  `bayesianPosteriorMeasure`, `gaussian_likelihood_mul_prior_eq`,
  `integral_gaussian_likelihood_mul_prior`, and `bayesian_identifiability`.
- **Theorem 3.4** (Posterior Concentration with Informative Priors):
  `norm_posteriorMean_sub_le`, `posterior_concentration_informative_priors`, and the
  `n = 7, d = 8` sparse-data witness `posterior_concentration_sparse_witness`.
- **Section 4.6** (Variational ELBO): `bayesPosterior`, `elboLoss`,
  `log_evidence_eq_neg_elboLoss_add_klDiv`, `neg_elboLoss_le_log_evidence`, and
  `neg_elboLoss_eq_log_evidence_iff`.
-/

public section

namespace Papers.arxiv_2512_01723

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability InformationTheory
open scoped Real InnerProductSpace ENNReal

/-! ## Ordinary Least Squares: Gram Matrix, Rank Condition, and Identifiability -/

/-- The Gram matrix `Xᵀ * X` associated with a design matrix `X`. -/
def olsGramMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Xᵀ * X

/-- Definitional expansion of `olsGramMatrix`. -/
theorem olsGramMatrix_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    olsGramMatrix X = Xᵀ * X := by rfl

/-- The ordinary least-squares normal-equation estimator `(Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)`. -/
noncomputable def olsNormalSolution {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    Fin d → ℝ :=
  (olsGramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Definitional expansion of `olsNormalSolution`. -/
theorem olsNormalSolution_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    olsNormalSolution X y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by rfl

/-- When a design matrix has rank strictly less than the feature dimension `d`, its Gram matrix
has zero determinant and is not invertible. -/
theorem gramMatrix_det_eq_zero_of_rank_lt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (h : X.rank < d) :
    (olsGramMatrix X).det = 0 ∧ ¬ IsUnit (olsGramMatrix X) := by
  have hrank : (olsGramMatrix X).rank = X.rank := by
    rw [olsGramMatrix_def]
    exact Matrix.rank_transpose_mul_self X
  have hdet : (olsGramMatrix X).det = 0 := by
    by_contra hne
    have hfull : (olsGramMatrix X).rank = d := by simpa using Matrix.rank_of_det_ne_zero hne
    omega
  refine ⟨hdet, fun hu ↦ ?_⟩
  have hfull : (olsGramMatrix X).rank = d := by
    simpa using Matrix.rank_of_isUnit (olsGramMatrix X) hu
  omega

/-- When `n < d`, the design matrix is rank-deficient, the Gram matrix is singular, and there
exists a nonzero vector in the kernel of `X`. -/
theorem ols_nonidentifiable_of_lt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (hnd : n < d) :
    X.rank < d ∧ (olsGramMatrix X).det = 0 ∧ ¬ IsUnit (olsGramMatrix X) ∧
      ∃ v : Fin d → ℝ, v ≠ 0 ∧ X *ᵥ v = 0 := by
  have hrank : X.rank < d := lt_of_le_of_lt (Matrix.rank_le_height X) hnd
  obtain ⟨hdet, hnu⟩ := gramMatrix_det_eq_zero_of_rank_lt X hrank
  obtain ⟨v, hv0, hvG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [olsGramMatrix_def] at hvG
  have hvker : v ∈ LinearMap.ker (Xᵀ * X).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hvG
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at hvker
  have hvX : X *ᵥ v = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hvker
    exact hvker
  exact ⟨hrank, hdet, hnu, v, hv0, hvX⟩

/-- Adding a kernel vector `v` of `X` leaves the linear regression residual unchanged. -/
theorem ols_residual_add_of_mulVec_eq_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : Fin n → ℝ) (w v : Fin d → ℝ) (hv : X *ᵥ v = 0) :
    y - X *ᵥ (w + v) = y - X *ᵥ w := by
  rw [Matrix.mulVec_add, hv, add_zero]

/-- When `n < d`, every parameter vector `w` shares the exact same residual (and Euclidean
residual norm) with a distinct parameter vector `w' ≠ w`, so least-squares minimizers are never
unique. -/
theorem ols_minimizer_not_unique_of_lt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (hnd : n < d)
    (y : Fin n → ℝ) (w : Fin d → ℝ) :
    ∃ w' : Fin d → ℝ, w' ≠ w ∧ y - X *ᵥ w' = y - X *ᵥ w ∧
      ‖WithLp.toLp 2 (y - X *ᵥ w')‖ = ‖WithLp.toLp 2 (y - X *ᵥ w)‖ := by
  obtain ⟨_, _, _, v, hv0, hvX⟩ := ols_nonidentifiable_of_lt X hnd
  refine ⟨w + v, fun h ↦ hv0 (add_left_cancel (h.trans (add_zero w).symm)),
    ols_residual_add_of_mulVec_eq_zero X y w v hvX, ?_⟩
  rw [ols_residual_add_of_mulVec_eq_zero X y w v hvX]

/-- The Gram matrix `Xᵀ * X` is invertible if and only if `X` has full column rank `d`. -/
theorem gramMatrix_isUnit_iff_rank_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    IsUnit (olsGramMatrix X) ↔ X.rank = d := by
  constructor
  · intro hu
    have hfull : (olsGramMatrix X).rank = d := by
      simpa using Matrix.rank_of_isUnit (olsGramMatrix X) hu
    rwa [olsGramMatrix_def, Matrix.rank_transpose_mul_self] at hfull
  · intro hrank
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hvG⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hvker : v ∈ LinearMap.ker (olsGramMatrix X).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hvG
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (olsGramMatrix X).mulVecLin) :=
      Module.finrank_pos_iff.mpr
        ⟨⟨v, hvker⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩
    have hrank_add := LinearMap.finrank_range_add_finrank_ker (olsGramMatrix X).mulVecLin
    have hdom : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    have hrange : Module.finrank ℝ (LinearMap.range (olsGramMatrix X).mulVecLin) =
        (olsGramMatrix X).rank := rfl
    have hG_rank : (olsGramMatrix X).rank = d := by
      rw [olsGramMatrix_def, Matrix.rank_transpose_mul_self, hrank]
    omega

/-- Invertibility of the Gram matrix forces `d ≤ n` (rather than the strict inequality `d < n`). -/
theorem dim_le_of_isUnit_gramMatrix {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (hu : IsUnit (olsGramMatrix X)) : d ≤ n := by
  rw [← (gramMatrix_isUnit_iff_rank_eq X).mp hu]
  exact Matrix.rank_le_height X

/-- Counterexample showing that strict inequality `n > d` is not necessary for OLS
identifiability: for any `1 ≤ d` with `n = d` and `X = 1`, the index set `Fin d` is nonempty,
`n > d` fails, yet the Gram matrix is invertible and `olsNormalSolution X y` is the unique exact
solution and unique least-squares minimizer for every outcome vector `y`. -/
theorem prop_3_2_counterexample_eq_dim {d : ℕ} (hd : 1 ≤ d) :
    let X : Matrix (Fin d) (Fin d) ℝ := 1
    Nonempty (Fin d) ∧ ¬ (d < d) ∧ IsUnit (olsGramMatrix X) ∧
      ∀ y : Fin d → ℝ,
        (∀ w : Fin d → ℝ, X *ᵥ w = y ↔ w = olsNormalSolution X y) ∧
        (∀ w : Fin d → ℝ,
          (∀ u : Fin d → ℝ, ‖WithLp.toLp 2 (y - X *ᵥ w)‖ ≤ ‖WithLp.toLp 2 (y - X *ᵥ u)‖) ↔
            w = olsNormalSolution X y) := by
  intro X
  have hG : olsGramMatrix X = 1 := by simp [olsGramMatrix_def, X]
  have hsol : ∀ y : Fin d → ℝ, olsNormalSolution X y = y := fun y ↦ by
    simp [olsNormalSolution_def, X]
  refine ⟨⟨⟨0, hd⟩⟩, lt_irrefl d, hG ▸ isUnit_one, fun y ↦ ⟨fun w ↦ ?_, fun w ↦ ?_⟩⟩
  · simp [X, hsol y]
  · constructor
    · intro hmin
      have hzero : ‖WithLp.toLp 2 (y - X *ᵥ w)‖ ≤ 0 := by simpa [X] using hmin y
      have hsub0 : WithLp.toLp 2 (y - X *ᵥ w) = 0 :=
        norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
      have hwy : y - w = 0 := by simpa [X] using congrArg WithLp.ofLp hsub0
      rw [hsol y]
      exact (sub_eq_zero.mp hwy).symm
    · intro hw u
      rw [hw, hsol y]
      simp [X]

/-! ## Bayesian Historical Linear Model and Posterior Identifiability -/

/-- The posterior precision matrix `σ⁻² Xᵀ X + S₀⁻¹` of the Bayesian linear model. -/
noncomputable def posteriorPrecision {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ ^ 2)⁻¹ • (Xᵀ * X) + S₀⁻¹

/-- Definitional expansion of `posteriorPrecision`. -/
theorem posteriorPrecision_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    posteriorPrecision X σ S₀ = (σ ^ 2)⁻¹ • (Xᵀ * X) + S₀⁻¹ := by rfl

/-- The posterior covariance matrix `(σ⁻² Xᵀ X + S₀⁻¹)⁻¹` of the Bayesian linear model. -/
noncomputable def posteriorCov {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (posteriorPrecision X σ S₀)⁻¹

/-- Definitional expansion of `posteriorCov`. -/
theorem posteriorCov_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) :
    posteriorCov X σ S₀ = (posteriorPrecision X σ S₀)⁻¹ := by rfl

/-- The posterior mean vector `(σ⁻² Xᵀ X + S₀⁻¹)⁻¹ (σ⁻² Xᵀ y + S₀⁻¹ μ₀)`. -/
noncomputable def posteriorMean {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    ((posteriorCov X σ S₀) *ᵥ ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y.ofLp) + S₀⁻¹ *ᵥ μ₀.ofLp))

/-- Definitional expansion of `posteriorMean`. -/
theorem posteriorMean_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    posteriorMean X σ μ₀ S₀ y =
      WithLp.toLp 2
        ((posteriorCov X σ S₀) *ᵥ ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y.ofLp) + S₀⁻¹ *ᵥ μ₀.ofLp)) := by rfl

/-- The Gaussian posterior probability measure `N(posteriorMean, posteriorCov)`. -/
noncomputable def bayesianPosteriorMeasure {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀)

/-- Definitional expansion of `bayesianPosteriorMeasure`. -/
theorem bayesianPosteriorMeasure_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    bayesianPosteriorMeasure X σ μ₀ S₀ y =
      multivariateGaussian (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) := by rfl

/-- The posterior precision matrix is positive definite for all `n, d`, even when `Xᵀ * X` is
singular, provided `σ > 0` and `S₀` is positive definite. -/
theorem posDef_posteriorPrecision {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (posteriorPrecision X σ S₀).PosDef := by
  rw [posteriorPrecision_def]
  exact Matrix.PosDef.posSemidef_add
    ((Matrix.posSemidef_transpose_mul_self X).smul (by positivity)) hS₀.inv

/-- The posterior covariance matrix is positive definite whenever `σ > 0` and `S₀` is positive
definite. -/
theorem posDef_posteriorCov {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (posteriorCov X σ S₀).PosDef := by
  rw [posteriorCov_def]
  exact (posDef_posteriorPrecision X hσ hS₀).inv

/-- The expectation of the parameter vector under `bayesianPosteriorMeasure` equals
`posteriorMean`. -/
theorem integral_id_bayesianPosteriorMeasure {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫ w, w ∂bayesianPosteriorMeasure X σ μ₀ S₀ y = posteriorMean X σ μ₀ S₀ y := by
  rw [bayesianPosteriorMeasure_def]
  exact integral_id_multivariateGaussian

/-- The marginal evidence (normalizing constant) `Z = ∫ p(y | X, w) p(w) dw` for the conjugate
Gaussian linear model. -/
noncomputable def marginalEvidenceConstant {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * π) ^ (-(n : ℝ) / 2) *
    ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
      S₀.det ^ (-(1 : ℝ) / 2) * (posteriorCov X σ S₀).det ^ ((1 : ℝ) / 2)) *
    Real.exp (-((σ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ y.ofLp) + μ₀.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ μ₀.ofLp) -
      (posteriorMean X σ μ₀ S₀ y).ofLp ⬝ᵥ
        ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y.ofLp) + S₀⁻¹ *ᵥ μ₀.ofLp)) / 2)

/-- Definitional expansion of `marginalEvidenceConstant`. -/
theorem marginalEvidenceConstant_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin d)) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    marginalEvidenceConstant X σ μ₀ S₀ y =
      (2 * π) ^ (-(n : ℝ) / 2) *
        ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
          S₀.det ^ (-(1 : ℝ) / 2) * (posteriorCov X σ S₀).det ^ ((1 : ℝ) / 2)) *
        Real.exp (-((σ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ y.ofLp) + μ₀.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ μ₀.ofLp) -
          (posteriorMean X σ μ₀ S₀ y).ofLp ⬝ᵥ
            ((σ ^ 2)⁻¹ • (Xᵀ *ᵥ y.ofLp) + S₀⁻¹ *ᵥ μ₀.ofLp)) / 2) := by rfl

private lemma det_smul_one_pos {n : ℕ} {c : ℝ} (hc : 0 < c) :
    0 < (c • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  positivity

private lemma inv_smul_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_left_inv (by simp [hc])

private lemma inner_toEuclideanLin_eq_dotProduct {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma dotProduct_mulVec_symm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (u v : Fin k → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have hT : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

private lemma quadratic_sub_expand {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (u m : Fin k → ℝ) :
    (u - m) ⬝ᵥ (A *ᵥ (u - m)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (A *ᵥ m)) + m ⬝ᵥ (A *ᵥ m) := by
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hA m u]
  ring

private lemma posteriorPrecision_mulVec_posteriorMean {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (μ₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    posteriorPrecision X σ S₀ *ᵥ (posteriorMean X σ μ₀ S₀ y).ofLp =
      (σ ^ 2)⁻¹ • (Xᵀ *ᵥ y.ofLp) + S₀⁻¹ *ᵥ μ₀.ofLp := by
  have hΛ : (posteriorPrecision X σ S₀).PosDef := posDef_posteriorPrecision X hσ hS₀
  have hdet : IsUnit (posteriorPrecision X σ S₀).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hΛ.det_pos)
  rw [posteriorMean_def, posteriorCov_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- The marginal evidence constant is strictly positive whenever `σ > 0` and `S₀` is positive
definite. -/
theorem marginalEvidenceConstant_pos {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (μ₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    0 < marginalEvidenceConstant X σ μ₀ S₀ y := by
  have h1 : 0 < (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det := det_smul_one_pos (by positivity)
  have h2 : 0 < S₀.det := hS₀.det_pos
  have h3 : 0 < (posteriorCov X σ S₀).det := (posDef_posteriorCov X hσ hS₀).det_pos
  rw [marginalEvidenceConstant_def]
  positivity

/-- Completing-the-square Bayes density factorization: the product of the isotropic Gaussian
likelihood density and the Gaussian prior density equals `marginalEvidenceConstant` times the
posterior Gaussian density for every `w`. -/
theorem gaussian_likelihood_mul_prior_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (μ₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ w.ofLp)) (σ ^ 2 • 1) y *
      multivariateGaussianPDFReal μ₀ S₀ w =
    marginalEvidenceConstant X σ μ₀ S₀ y *
      multivariateGaussianPDFReal (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) w := by
  have hΛ : (posteriorPrecision X σ S₀).PosDef := posDef_posteriorPrecision X hσ hS₀
  have hCov : (posteriorCov X σ S₀).PosDef := posDef_posteriorCov X hσ hS₀
  have hdetΛ : IsUnit (posteriorPrecision X σ S₀).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hΛ.det_pos)
  have hCov_inv : (posteriorCov X σ S₀)⁻¹ = posteriorPrecision X σ S₀ := by
    rw [posteriorCov_def]
    exact Matrix.nonsing_inv_nonsing_inv _ hdetΛ
  have hσ2_ne : σ ^ 2 ≠ 0 := by positivity
  set μp := posteriorMean X σ μ₀ S₀ y
  set b : Fin d → ℝ := (σ ^ 2)⁻¹ • (Xᵀ *ᵥ y.ofLp) + S₀⁻¹ *ᵥ μ₀.ofLp
  set qL : ℝ := ⟪y - WithLp.toLp 2 (X *ᵥ w.ofLp),
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
      (y - WithLp.toLp 2 (X *ᵥ w.ofLp))⟫_ℝ
  set qP : ℝ := ⟪w - μ₀, S₀⁻¹.toEuclideanLin (w - μ₀)⟫_ℝ
  set qPost : ℝ := ⟪w - μp, (posteriorCov X σ S₀)⁻¹.toEuclideanLin (w - μp)⟫_ℝ
  set qRem : ℝ := (σ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ y.ofLp) + μ₀.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ μ₀.ofLp) - μp.ofLp ⬝ᵥ b
  have hΛμp : posteriorPrecision X σ S₀ *ᵥ μp.ofLp = b :=
    posteriorPrecision_mulVec_posteriorMean X hσ μ₀ hS₀ y
  have hquad_lik : qL = (σ ^ 2)⁻¹ * (y.ofLp ⬝ᵥ y.ofLp) -
      2 * ((σ ^ 2)⁻¹ * (w.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp))) +
      (σ ^ 2)⁻¹ * (w.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ w.ofLp)) := by
    dsimp only [qL]
    rw [inner_toEuclideanLin_eq_dotProduct, inv_smul_one hσ2_ne, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hsub : (y - WithLp.toLp 2 (X *ᵥ w.ofLp)).ofLp = y.ofLp - X *ᵥ w.ofLp := rfl
    rw [hsub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hcross1 : y.ofLp ⬝ᵥ (X *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hcross2 : (X *ᵥ w.ofLp) ⬝ᵥ y.ofLp = w.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp) := by
      rw [dotProduct_comm, hcross1]
    have hxx : (X *ᵥ w.ofLp) ⬝ᵥ (X *ᵥ w.ofLp) = w.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ w.ofLp) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec,
        dotProduct_comm]
    rw [hcross1, hcross2, hxx]
    ring
  have hquad_prior : qP = w.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ w.ofLp) -
      2 * (w.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ μ₀.ofLp)) + μ₀.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ μ₀.ofLp) := by
    dsimp only [qP]
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact quadratic_sub_expand hS₀.inv.isHermitian w.ofLp μ₀.ofLp
  have hquad_post : qPost = w.ofLp ⬝ᵥ (posteriorPrecision X σ S₀ *ᵥ w.ofLp) -
      2 * (w.ofLp ⬝ᵥ b) + μp.ofLp ⬝ᵥ b := by
    have hsub : (w - μp).ofLp = w.ofLp - μp.ofLp := rfl
    dsimp only [qPost]
    rw [inner_toEuclideanLin_eq_dotProduct, hCov_inv, hsub,
      quadratic_sub_expand hΛ.isHermitian w.ofLp μp.ofLp, hΛμp]
  have hquad_sum : qL + qP = qRem + qPost := by
    rw [hquad_lik, hquad_prior, hquad_post]
    have hΛw : w.ofLp ⬝ᵥ (posteriorPrecision X σ S₀ *ᵥ w.ofLp) =
        (σ ^ 2)⁻¹ * (w.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ w.ofLp)) + w.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ w.ofLp) := by
      simp [posteriorPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul]
    have hwb : w.ofLp ⬝ᵥ b =
        (σ ^ 2)⁻¹ * (w.ofLp ⬝ᵥ (Xᵀ *ᵥ y.ofLp)) + w.ofLp ⬝ᵥ (S₀⁻¹ *ᵥ μ₀.ofLp) := by
      simp [b, dotProduct_add, dotProduct_smul]
    dsimp only [qRem]
    rw [hΛw, hwb]
    ring
  have hdet_cancel :
      (posteriorCov X σ S₀).det ^ ((1 : ℝ) / 2) *
        (posteriorCov X σ S₀).det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hCov.det_pos]
    norm_num
  have hexp : Real.exp (-qL / 2) * Real.exp (-qP / 2) =
      Real.exp (-qRem / 2) * Real.exp (-qPost / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith [hquad_sum]
  simp only [multivariateGaussianPDFReal_def, marginalEvidenceConstant_def, Fintype.card_fin]
  change (2 * π) ^ (-(n : ℝ) / 2) * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
      Real.exp (-qL / 2) * ((2 * π) ^ (-(d : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-qP / 2)) =
    (2 * π) ^ (-(n : ℝ) / 2) * ((σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
      S₀.det ^ (-(1 : ℝ) / 2) * (posteriorCov X σ S₀).det ^ ((1 : ℝ) / 2)) *
      Real.exp (-qRem / 2) * ((2 * π) ^ (-(d : ℝ) / 2) *
        (posteriorCov X σ S₀).det ^ (-(1 : ℝ) / 2) * Real.exp (-qPost / 2))
  calc
    _ = (2 * π) ^ (-(n : ℝ) / 2) * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
          S₀.det ^ (-(1 : ℝ) / 2) * (2 * π) ^ (-(d : ℝ) / 2) * 1 *
          (Real.exp (-qL / 2) * Real.exp (-qP / 2)) := by ring
    _ = (2 * π) ^ (-(n : ℝ) / 2) * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).det ^ (-(1 : ℝ) / 2) *
          S₀.det ^ (-(1 : ℝ) / 2) * (2 * π) ^ (-(d : ℝ) / 2) *
          ((posteriorCov X σ S₀).det ^ ((1 : ℝ) / 2) *
            (posteriorCov X σ S₀).det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-qRem / 2) * Real.exp (-qPost / 2)) := by rw [hdet_cancel, hexp]
    _ = _ := by ring

private lemma lintegral_posteriorPDF_eq_one {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (μ₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ w, multivariateGaussianPDF (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) w = 1 := by
  have hCov : (posteriorCov X σ S₀).PosDef := posDef_posteriorCov X hσ hS₀
  have hdens : bayesianPosteriorMeasure X σ μ₀ S₀ y =
      volume.withDensity
        (multivariateGaussianPDF (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀)) := by
    rw [bayesianPosteriorMeasure_def]
    exact multivariateGaussian_eq_withDensity hCov (posteriorMean X σ μ₀ S₀ y)
  have hprob : (bayesianPosteriorMeasure X σ μ₀ S₀ y) Set.univ = 1 := by
    rw [bayesianPosteriorMeasure_def]
    exact measure_univ
  rw [hdens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  exact hprob

/-- The Lebesgue integral of the unnormalized joint density `p(y | X, w) p(w)` equals the
marginal evidence constant `marginalEvidenceConstant X σ μ₀ S₀ y`. -/
theorem integral_gaussian_likelihood_mul_prior {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (μ₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    ∫ w : EuclideanSpace ℝ (Fin d),
        multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ w.ofLp)) (σ ^ 2 • 1) y *
        multivariateGaussianPDFReal μ₀ S₀ w =
      marginalEvidenceConstant X σ μ₀ S₀ y := by
  have hpost_int : ∫ w : EuclideanSpace ℝ (Fin d),
      multivariateGaussianPDFReal (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) w = 1 := by
    have hnn : ∀ w, 0 ≤ multivariateGaussianPDFReal
        (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) w :=
      fun w ↦ multivariateGaussianPDFReal_nonneg _ _ w
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      (measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable]
    have hlin : ∫⁻ w, ENNReal.ofReal (multivariateGaussianPDFReal
        (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) w) = 1 := by
      simpa [multivariateGaussianPDF_def] using lintegral_posteriorPDF_eq_one X hσ μ₀ hS₀ y
    rw [hlin, ENNReal.toReal_one]
  simp_rw [gaussian_likelihood_mul_prior_eq X hσ μ₀ hS₀ y]
  rw [integral_const_mul, hpost_int, mul_one]

/-- Bayesian identifiability: for any sample size `n`, feature dimension `d`, design matrix `X`,
noise scale `σ > 0`, prior mean `μ₀`, positive definite prior covariance `S₀`, and outcome `y`,
the posterior covariance is positive definite, the posterior precision is invertible, the
normalized Bayes density defines `bayesianPosteriorMeasure`, and any probability measure with
density proportional to `likelihood * prior` must equal `bayesianPosteriorMeasure`. -/
theorem bayesian_identifiability {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (μ₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    (posteriorCov X σ S₀).PosDef ∧
      IsUnit (posteriorPrecision X σ S₀) ∧
      IsProbabilityMeasure (bayesianPosteriorMeasure X σ μ₀ S₀ y) ∧
      volume.withDensity (fun w : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal
          ((multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ w.ofLp)) (σ ^ 2 • 1) y *
            multivariateGaussianPDFReal μ₀ S₀ w) /
            marginalEvidenceConstant X σ μ₀ S₀ y)) =
        bayesianPosteriorMeasure X σ μ₀ S₀ y ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
        (∃ c : ℝ, 0 < c ∧
          ν = volume.withDensity (fun w : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (c *
              (multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ w.ofLp)) (σ ^ 2 • 1) y *
              multivariateGaussianPDFReal μ₀ S₀ w)))) →
        ν = bayesianPosteriorMeasure X σ μ₀ S₀ y := by
  have hΛ : (posteriorPrecision X σ S₀).PosDef := posDef_posteriorPrecision X hσ hS₀
  have hCov : (posteriorCov X σ S₀).PosDef := posDef_posteriorCov X hσ hS₀
  have hZpos : 0 < marginalEvidenceConstant X σ μ₀ S₀ y :=
    marginalEvidenceConstant_pos X hσ μ₀ hS₀ y
  have hZne : marginalEvidenceConstant X σ μ₀ S₀ y ≠ 0 := ne_of_gt hZpos
  have hdens : bayesianPosteriorMeasure X σ μ₀ S₀ y =
      volume.withDensity
        (multivariateGaussianPDF (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀)) := by
    rw [bayesianPosteriorMeasure_def]
    exact multivariateGaussian_eq_withDensity hCov (posteriorMean X σ μ₀ S₀ y)
  have hprob : IsProbabilityMeasure (bayesianPosteriorMeasure X σ μ₀ S₀ y) := by
    rw [bayesianPosteriorMeasure_def]
    infer_instance
  refine ⟨hCov, hΛ.isUnit, hprob, ?_, ?_⟩
  · rw [hdens]
    congr 1
    funext w
    rw [gaussian_likelihood_mul_prior_eq X hσ μ₀ hS₀ y w, mul_div_cancel_left₀ _ hZne,
      multivariateGaussianPDF_def]
  · intro ν hν ⟨c, hc, hν_eq⟩
    have hfun : (fun w : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (c *
          (multivariateGaussianPDFReal (WithLp.toLp 2 (X *ᵥ w.ofLp)) (σ ^ 2 • 1) y *
            multivariateGaussianPDFReal μ₀ S₀ w))) =
        fun w ↦ ENNReal.ofReal (c * marginalEvidenceConstant X σ μ₀ S₀ y) *
          multivariateGaussianPDF (posteriorMean X σ μ₀ S₀ y) (posteriorCov X σ S₀) w := by
      funext w
      rw [gaussian_likelihood_mul_prior_eq X hσ μ₀ hS₀ y w, ← mul_assoc,
        ENNReal.ofReal_mul (by positivity), multivariateGaussianPDF_def]
    have hcZ_one : ENNReal.ofReal (c * marginalEvidenceConstant X σ μ₀ S₀ y) = 1 := by
      have h1 : ν Set.univ = 1 := hν.measure_univ
      rw [hν_eq, hfun, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_const_mul _ (measurable_multivariateGaussianPDF _ _),
        lintegral_posteriorPDF_eq_one X hσ μ₀ hS₀ y, mul_one] at h1
      exact h1
    rw [hν_eq, hfun, hcZ_one, hdens]
    simp

/-! ## Posterior Concentration with Informative Priors -/

/-- Explicit finite-sample concentration bound for the posterior mean around the true parameter
`wStar` when the prior precision is bounded below by `m > 0`. -/
theorem norm_posteriorMean_sub_le {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (wStar : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ}
    (hS₀ : S₀.PosDef) (y : EuclideanSpace ℝ (Fin n)) {m : ℝ} (hm : 0 < m)
    (hm_bound : ∀ v : EuclideanSpace ℝ (Fin d), m * ‖v‖ ^ 2 ≤ ⟪v, S₀⁻¹.toEuclideanLin v⟫_ℝ) :
    ‖posteriorMean X σ wStar S₀ y - wStar‖ ≤
      ‖WithLp.toLp 2 (Xᵀ *ᵥ (y.ofLp - X *ᵥ wStar.ofLp))‖ / (σ ^ 2 * m) := by
  set δ : EuclideanSpace ℝ (Fin d) := posteriorMean X σ wStar S₀ y - wStar
  set r : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Xᵀ *ᵥ (y.ofLp - X *ᵥ wStar.ofLp))
  have hΛδ : posteriorPrecision X σ S₀ *ᵥ δ.ofLp = (σ ^ 2)⁻¹ • r.ofLp := by
    have hsub : δ.ofLp = (posteriorMean X σ wStar S₀ y).ofLp - wStar.ofLp := rfl
    rw [hsub, Matrix.mulVec_sub, posteriorPrecision_mulVec_posteriorMean X hσ wStar hS₀ y]
    simp only [posteriorPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_mulVec, r, Matrix.mulVec_sub, smul_sub]
    abel
  have hpsd_term : 0 ≤ ⟪δ, (Xᵀ * X).toEuclideanLin δ⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    have h : δ.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ δ.ofLp) = (X *ᵥ δ.ofLp) ⬝ᵥ (X *ᵥ δ.ofLp) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
    rw [h]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hlow : m * ‖δ‖ ^ 2 ≤ ⟪δ, (posteriorPrecision X σ S₀).toEuclideanLin δ⟫_ℝ := by
    have hsplit : ⟪δ, (posteriorPrecision X σ S₀).toEuclideanLin δ⟫_ℝ =
        (σ ^ 2)⁻¹ * ⟪δ, (Xᵀ * X).toEuclideanLin δ⟫_ℝ + ⟪δ, S₀⁻¹.toEuclideanLin δ⟫_ℝ := by
      simp only [inner_toEuclideanLin_eq_dotProduct, posteriorPrecision_def, Matrix.add_mulVec,
        Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hsplit]
    have h1 : 0 ≤ (σ ^ 2)⁻¹ * ⟪δ, (Xᵀ * X).toEuclideanLin δ⟫_ℝ := by positivity
    linarith [hm_bound δ]
  have hup : ⟪δ, (posteriorPrecision X σ S₀).toEuclideanLin δ⟫_ℝ ≤
      (σ ^ 2)⁻¹ * (‖δ‖ * ‖r‖) := by
    rw [inner_toEuclideanLin_eq_dotProduct, hΛδ, dotProduct_smul, smul_eq_mul]
    have hinner : δ.ofLp ⬝ᵥ r.ofLp = ⟪δ, r⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp
    rw [hinner]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm δ r) (by positivity)
  have hcomb : m * ‖δ‖ ^ 2 ≤ (σ ^ 2)⁻¹ * (‖δ‖ * ‖r‖) := le_trans hlow hup
  by_cases hδ0 : ‖δ‖ = 0
  · rw [hδ0]
    positivity
  · have hδpos : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg δ) (Ne.symm hδ0)
    rw [le_div_iff₀ (by positivity)]
    have h1 : (σ ^ 2 * m) * ‖δ‖ ^ 2 ≤ ‖δ‖ * ‖r‖ := by
      have h2 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ σ ^ 2)
      have hcancel : σ ^ 2 * ((σ ^ 2)⁻¹ * (‖δ‖ * ‖r‖)) = ‖δ‖ * ‖r‖ := by field_simp
      linarith
    nlinarith

/-- Posterior concentration with increasingly informative priors: if the prior precision diverges
along a sequence of positive definite prior covariances centered at `wStar`, then the posterior
mean converges to `wStar` even when `n < d`. -/
theorem posterior_concentration_informative_priors {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (wStar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (S₀ : ℕ → Matrix (Fin d) (Fin d) ℝ) (hS₀ : ∀ k, (S₀ k).PosDef)
    (m : ℕ → ℝ) (hm_tendsto : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_bound : ∀ k (v : EuclideanSpace ℝ (Fin d)),
      m k * ‖v‖ ^ 2 ≤ ⟪v, (S₀ k)⁻¹.toEuclideanLin v⟫_ℝ) :
    Filter.Tendsto
      (fun k ↦ ‖(∫ w, w ∂bayesianPosteriorMeasure X σ wStar (S₀ k) y) - wStar‖)
      Filter.atTop (nhds 0) := by
  set C : ℝ := ‖WithLp.toLp 2 (Xᵀ *ᵥ (y.ofLp - X *ᵥ wStar.ofLp))‖
  have hden : Filter.Tendsto (fun k ↦ σ ^ 2 * m k) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hm_tendsto
  have hbound_zero : Filter.Tendsto (fun k ↦ C / (σ ^ 2 * m k)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ norm_nonneg _) ?_ hbound_zero
  filter_upwards [hm_tendsto.eventually_gt_atTop 0] with k hk
  rw [integral_id_bayesianPosteriorMeasure]
  exact norm_posteriorMean_sub_le X hσ wStar (hS₀ k) y hk (hm_bound k)

/-- Non-vacuity witness in the sparse historical regime `n = 7 < 8 = d`: ordinary least squares
is non-identifiable (`¬ IsUnit (Xᵀ * X)`), while isotropic informative priors
`S₀ k = (k + 1)⁻¹ I` yield posterior concentration to `wStar`. -/
theorem posterior_concentration_sparse_witness (X : Matrix (Fin 7) (Fin 8) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (wStar : EuclideanSpace ℝ (Fin 8)) (y : EuclideanSpace ℝ (Fin 7)) :
    let S₀ : ℕ → Matrix (Fin 8) (Fin 8) ℝ :=
      fun k ↦ ((k + 1 : ℝ)⁻¹) • (1 : Matrix (Fin 8) (Fin 8) ℝ)
    ¬ IsUnit (olsGramMatrix X) ∧
      (∀ k, (S₀ k).PosDef) ∧
      Filter.Tendsto
        (fun k ↦ ‖(∫ w, w ∂bayesianPosteriorMeasure X σ wStar (S₀ k) y) - wStar‖)
        Filter.atTop (nhds 0) := by
  intro S₀
  have hnu : ¬ IsUnit (olsGramMatrix X) := (ols_nonidentifiable_of_lt X (by decide)).2.2.1
  have hS₀ : ∀ k, (S₀ k).PosDef := fun k ↦ Matrix.PosDef.one.smul (by positivity)
  have hm_tendsto : Filter.Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
  have hm_bound : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 8)),
      ((k : ℝ) + 1) * ‖v‖ ^ 2 ≤ ⟪v, (S₀ k)⁻¹.toEuclideanLin v⟫_ℝ := by
    intro k v
    have hne : (((k : ℝ) + 1)⁻¹) ≠ 0 := by positivity
    have hinv : (S₀ k)⁻¹ = ((k : ℝ) + 1) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
      simp [S₀, inv_smul_one hne]
    rw [hinv, inner_toEuclideanLin_eq_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [hvv]
  exact ⟨hnu, hS₀,
    posterior_concentration_informative_priors X hσ wStar y S₀ hS₀
      (fun k ↦ (k + 1 : ℝ)) hm_tendsto hm_bound⟩

/-! ## Variational Evidence Lower Bound (ELBO) -/

/-- The exact Bayes posterior measure obtained by exponentially tilting the prior `p` by the
log-likelihood `θ ↦ log (L θ)`. -/
noncomputable def bayesPosterior {Θ : Type*} [MeasurableSpace Θ] (p : Measure Θ)
    (L : Θ → ℝ) : Measure Θ :=
  p.tilted (fun θ ↦ Real.log (L θ))

/-- Definitional expansion of `bayesPosterior`. -/
theorem bayesPosterior_def {Θ : Type*} [MeasurableSpace Θ] (p : Measure Θ) (L : Θ → ℝ) :
    bayesPosterior p L = p.tilted (fun θ ↦ Real.log (L θ)) := by rfl

/-- The variational free-energy (negative ELBO) objective
`ℒ(q) = -𝔼_q[log L(θ)] + KL(q ‖ p)`. -/
noncomputable def elboLoss {Θ : Type*} [MeasurableSpace Θ] (q p : Measure Θ)
    (L : Θ → ℝ) : ℝ :=
  -(∫ θ, Real.log (L θ) ∂q) + (klDiv q p).toReal

/-- Definitional expansion of `elboLoss`. -/
theorem elboLoss_def {Θ : Type*} [MeasurableSpace Θ] (q p : Measure Θ) (L : Θ → ℝ) :
    elboLoss q p L = -(∫ θ, Real.log (L θ) ∂q) + (klDiv q p).toReal := by rfl

/-- For a strictly positive `p`-integrable likelihood `L`, the tilted Bayes posterior is a
probability measure. -/
theorem isProbabilityMeasure_bayesPosterior {Θ : Type*} [MeasurableSpace Θ]
    (p : Measure Θ) [IsProbabilityMeasure p] {L : Θ → ℝ} (hL_pos : ∀ θ, 0 < L θ)
    (hL_int : Integrable L p) :
    IsProbabilityMeasure (bayesPosterior p L) := by
  have hexp : (fun θ ↦ Real.exp (Real.log (L θ))) = L := funext fun θ ↦ Real.exp_log (hL_pos θ)
  rw [bayesPosterior_def]
  exact isProbabilityMeasure_tilted (by simpa [hexp] using hL_int)

/-- For a strictly positive `p`-integrable likelihood `L` under a probability prior `p`, the
marginal evidence `Z = ∫ θ, L θ ∂p` is strictly positive. -/
theorem marginalEvidence_pos {Θ : Type*} [MeasurableSpace Θ] (p : Measure Θ)
    [IsProbabilityMeasure p] {L : Θ → ℝ} (hL_pos : ∀ θ, 0 < L θ)
    (hL_int : Integrable L p) :
    0 < ∫ θ, L θ ∂p := by
  rw [integral_pos_iff_support_of_nonneg (fun θ ↦ le_of_lt (hL_pos θ)) hL_int]
  have hsupp : Function.support L = Set.univ := by ext θ; simp [ne_of_gt (hL_pos θ)]
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Fundamental ELBO decomposition: the log marginal evidence equals the negative ELBO loss
plus the KL divergence from the variational distribution `q` to the exact Bayes posterior. -/
theorem log_evidence_eq_neg_elboLoss_add_klDiv {Θ : Type*} [MeasurableSpace Θ]
    (q p : Measure Θ) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    {L : Θ → ℝ} (hqp : q ≪ p) (hL_pos : ∀ θ, 0 < L θ) (hL_int : Integrable L p)
    (hlogL_int : Integrable (fun θ ↦ Real.log (L θ)) q)
    (hllr_int : Integrable (llr q p) q) :
    Real.log (∫ θ, L θ ∂p) =
      -elboLoss q p L + (klDiv q (bayesPosterior p L)).toReal := by
  have hexp : (fun θ ↦ Real.exp (Real.log (L θ))) = L := funext fun θ ↦ Real.exp_log (hL_pos θ)
  have hexp_int : Integrable (fun θ ↦ Real.exp (Real.log (L θ))) p := by
    simpa [hexp] using hL_int
  have hpost_prob : IsProbabilityMeasure (bayesPosterior p L) :=
    isProbabilityMeasure_bayesPosterior p hL_pos hL_int
  have hq_post : q ≪ bayesPosterior p L := by
    rw [bayesPosterior_def]
    exact hqp.trans (absolutelyContinuous_tilted hexp_int)
  have hkl_post : (klDiv q (bayesPosterior p L)).toReal =
      ∫ θ, llr q (bayesPosterior p L) θ ∂q :=
    toReal_klDiv_of_measure_eq hq_post (by simp)
  have hkl_prior : (klDiv q p).toReal = ∫ θ, llr q p θ ∂q :=
    toReal_klDiv_of_measure_eq hqp (by simp)
  have hint_tilted := integral_llr_tilted_right hqp hlogL_int hexp_int hllr_int
  rw [elboLoss_def, hkl_post, hkl_prior, bayesPosterior_def, hint_tilted]
  simp only [hexp]
  ring

/-- The Evidence Lower Bound (ELBO) inequality: `-elboLoss q p L` is a lower bound on the log
marginal evidence `log (∫ θ, L θ ∂p)`. -/
theorem neg_elboLoss_le_log_evidence {Θ : Type*} [MeasurableSpace Θ]
    (q p : Measure Θ) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    {L : Θ → ℝ} (hqp : q ≪ p) (hL_pos : ∀ θ, 0 < L θ) (hL_int : Integrable L p)
    (hlogL_int : Integrable (fun θ ↦ Real.log (L θ)) q)
    (hllr_int : Integrable (llr q p) q) :
    -elboLoss q p L ≤ Real.log (∫ θ, L θ ∂p) := by
  rw [log_evidence_eq_neg_elboLoss_add_klDiv q p hqp hL_pos hL_int hlogL_int hllr_int]
  linarith [ENNReal.toReal_nonneg (a := klDiv q (bayesPosterior p L))]

/-- Tightness of the ELBO: `-elboLoss q p L` attains the log marginal evidence if and only if
the variational distribution `q` equals the exact Bayes posterior. -/
theorem neg_elboLoss_eq_log_evidence_iff {Θ : Type*} [MeasurableSpace Θ]
    (q p : Measure Θ) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    {L : Θ → ℝ} (hqp : q ≪ p) (hL_pos : ∀ θ, 0 < L θ) (hL_int : Integrable L p)
    (hlogL_int : Integrable (fun θ ↦ Real.log (L θ)) q)
    (hllr_int : Integrable (llr q p) q) :
    -elboLoss q p L = Real.log (∫ θ, L θ ∂p) ↔ q = bayesPosterior p L := by
  have hexp : (fun θ ↦ Real.exp (Real.log (L θ))) = L := funext fun θ ↦ Real.exp_log (hL_pos θ)
  have hexp_int : Integrable (fun θ ↦ Real.exp (Real.log (L θ))) p := by
    simpa [hexp] using hL_int
  have hpost_prob : IsProbabilityMeasure (bayesPosterior p L) :=
    isProbabilityMeasure_bayesPosterior p hL_pos hL_int
  have hq_post : q ≪ bayesPosterior p L := by
    rw [bayesPosterior_def]
    exact hqp.trans (absolutelyContinuous_tilted hexp_int)
  have hllr_post : Integrable (llr q (bayesPosterior p L)) q := by
    rw [bayesPosterior_def]
    exact integrable_llr_tilted_right hqp hlogL_int hllr_int hexp_int
  have hne_top : klDiv q (bayesPosterior p L) ≠ ∞ := klDiv_ne_top hq_post hllr_post
  rw [log_evidence_eq_neg_elboLoss_add_klDiv q p hqp hL_pos hL_int hlogL_int hllr_int]
  constructor
  · intro heq
    have hzero_real : (klDiv q (bayesPosterior p L)).toReal = 0 := by linarith
    have hzero : klDiv q (bayesPosterior p L) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right hne_top
    exact (klDiv_eq_zero_iff (μ := q) (ν := bayesPosterior p L)).mp hzero
  · intro hq
    rw [hq, klDiv_self]
    simp

end Papers.arxiv_2512_01723
