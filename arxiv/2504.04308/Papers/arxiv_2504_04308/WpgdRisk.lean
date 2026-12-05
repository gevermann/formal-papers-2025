module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# WPGD Correlated-Task Probability Model and Population Risk Expansion

This module formalizes the correlated-task probability model, the multitask in-context learning
distribution, and the closed-form population risk expansion for sample-wise Weighted Preconditioned
Gradient Descent (WPGD) from arXiv:2504.04308v1 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_04308.MultitaskSpace`: pure data carrier packaging the probability space,
  task vectors `(θ_i)`, features `(x_i)`, label noises `(ξ_i)`, feature covariance `covX`, noise
  level `noiseStd`, and full task-correlation matrix `taskCorrFull`.
* `Papers.arxiv_2504_04308.IsCorrelatedTaskLaw`: correlated-task law predicate together with
  derived isotropic cross-covariance `θ_crossCov`, positive semidefiniteness of `taskCorrFull` and
  `taskCorrMat`, and range membership `taskCorrVec ∈ LinearMap.range taskCorrMat.mulVecLin`.
* `Papers.arxiv_2504_04308.IsMultitaskLaw`: full multitask distribution predicate with mutually
  independent Gaussian features and noises and joint independence between `(θ, x)` and `ξ`.
* `Papers.arxiv_2504_04308.integral_quad_mul_quad_gaussian` and
  `Papers.arxiv_2504_04308.integral_sq_dotProduct_mul_vecMulVec_gaussian`: fourth-moment
  identities for centered multivariate Gaussian vectors and isotropic tasks.
* `Papers.arxiv_2504_04308.wpgdRisk`, `Papers.arxiv_2504_04308.wpgdRiskPoly`, and
  `Papers.arxiv_2504_04308.wpgdRisk_eq_wpgdRiskPoly`: exact equivalence between the population
  WPGD risk integral and its closed-form matrix-trace polynomial expansion, plus transformed
  `CFC.sqrt covX` coordinate trace identities.
* `Papers.arxiv_2504_04308.counterexampleSpace_not_residual_indep`: explicit `d = 2, n = 1`
  counterexample showing that bare joint Gaussianity with standard Gaussian marginals does not
  imply residual independence `θ_i - r_{ij} θ_j ⟂ θ_j`.

## Source correspondence

* Section `Optimization landscape of WPGD` (`sec/wpgd.tex`): correlated-task model
  (`corr task def`), residual-independence property, and multitask distribution (`def:multitask`).
* Appendix `Optimization landscape of WPGD` (`supp/supp_wpgd_unique.tex`): closed-form population
  risk expansion (`app:loss`) and transformed coordinate parametrization (`eqn:pt`).

## Formalization Notes

* In `sec/wpgd.tex`, the prose after `corr task def` asserts that joint Gaussianity of
  `(θ_i)_{i=1}^{n+1}` with `N(0, I_d)` marginals already implies `θ_i - r_{ij} θ_j` is independent
  of `θ_j` for all `i, j`. For `d ≥ 2`, cross-covariances `E[θ_i θ_jᵀ]` can fail to be scalar
  multiples of `I_d` while still giving `r_{ij} = E[θ_iᵀ θ_j] / d = 0`. `IsCorrelatedTaskLaw`
  therefore includes the residual-independence condition explicitly, and
  `counterexampleSpace_not_residual_indep` exhibits an explicit `d = 2` counterexample when it is
  omitted.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder RealInnerProductSpace ENNReal

namespace Papers.arxiv_2504_04308

/-! ### Pure Data Carrier for Multitask In-Context Learning -/

/-- Pure data carrier for a multitask in-context learning space with `n` context examples,
feature dimension `d`, task vectors `θ`, features `x`, label noise `ξ`, feature covariance `covX`,
noise standard deviation `noiseStd`, and full `(n + 1) × (n + 1)` task correlation matrix
`taskCorrFull`. -/
structure MultitaskSpace (n d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Task vectors `θ_0, ..., θ_n` (where `θ_n` is the query task). -/
  θ : Fin (n + 1) → Ω → Fin d → ℝ
  /-- Input feature vectors `x_0, ..., x_n` (where `x_n` is the query feature). -/
  x : Fin (n + 1) → Ω → Fin d → ℝ
  /-- Scalar label noises `ξ_0, ..., ξ_n`. -/
  ξ : Fin (n + 1) → Ω → ℝ
  /-- Feature covariance matrix `Σ`. -/
  covX : Matrix (Fin d) (Fin d) ℝ
  /-- Label noise standard deviation `σ`. -/
  noiseStd : ℝ
  /-- Pairwise task correlation matrix `[r_{ij}]` on all `n + 1` tasks. -/
  taskCorrFull : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

namespace MultitaskSpace

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : MultitaskSpace n d Ω)

/-- Top-left `n × n` context task correlation matrix `R`. -/
def taskCorrMat : Matrix (Fin n) (Fin n) ℝ := S.taskCorrFull.submatrix Fin.castSucc Fin.castSucc

/-- Defining formula for `MultitaskSpace.taskCorrMat`. -/
theorem taskCorrMat_def : S.taskCorrMat = S.taskCorrFull.submatrix Fin.castSucc Fin.castSucc := rfl

/-- Entry formula for `MultitaskSpace.taskCorrMat`. -/
@[simp, grind =]
theorem taskCorrMat_apply (i j : Fin n) :
    S.taskCorrMat i j = S.taskCorrFull i.castSucc j.castSucc := rfl

/-- Context-to-query task correlation vector `r`. -/
def taskCorrVec : Fin n → ℝ := fun i ↦ S.taskCorrFull i.castSucc (Fin.last n)

/-- Defining formula for `MultitaskSpace.taskCorrVec`. -/
theorem taskCorrVec_def : S.taskCorrVec = fun i ↦ S.taskCorrFull i.castSucc (Fin.last n) := rfl

/-- Entry formula for `MultitaskSpace.taskCorrVec`. -/
@[simp, grind =]
theorem taskCorrVec_apply (i : Fin n) :
    S.taskCorrVec i = S.taskCorrFull i.castSucc (Fin.last n) := rfl

/-- Linear regression label `y_i = θ_iᵀ x_i + ξ_i` for token `i`. -/
def label (i : Fin (n + 1)) (ω : Ω) : ℝ := S.θ i ω ⬝ᵥ S.x i ω + S.ξ i ω

/-- Defining formula for `MultitaskSpace.label`. -/
theorem label_def (i : Fin (n + 1)) (ω : Ω) : S.label i ω = S.θ i ω ⬝ᵥ S.x i ω + S.ξ i ω := rfl

/-- Context feature matrix `X ∈ ℝ^{n × d}` whose `i`th row is `x_i`. -/
def featureMatrix (ω : Ω) : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i ↦ S.x i.castSucc ω

/-- Defining formula for `MultitaskSpace.featureMatrix`. -/
theorem featureMatrix_def (ω : Ω) : S.featureMatrix ω = Matrix.of fun i ↦ S.x i.castSucc ω := rfl

/-- Entry formula for `MultitaskSpace.featureMatrix`. -/
@[simp, grind =]
theorem featureMatrix_apply (ω : Ω) (i : Fin n) (j : Fin d) :
    S.featureMatrix ω i j = S.x i.castSucc ω j := rfl

/-- Context label vector `y ∈ ℝ^n`. -/
def labelVec (ω : Ω) : Fin n → ℝ := fun i ↦ S.label i.castSucc ω

/-- Defining formula for `MultitaskSpace.labelVec`. -/
theorem labelVec_def (ω : Ω) : S.labelVec ω = fun i ↦ S.label i.castSucc ω := rfl

/-- Entry formula for `MultitaskSpace.labelVec`. -/
@[simp, grind =]
theorem labelVec_apply (ω : Ω) (i : Fin n) : S.labelVec ω i = S.label i.castSucc ω := rfl

/-- Query feature vector `x = x_n`. -/
def queryFeature (ω : Ω) : Fin d → ℝ := S.x (Fin.last n) ω

/-- Defining formula for `MultitaskSpace.queryFeature`. -/
theorem queryFeature_def (ω : Ω) : S.queryFeature ω = S.x (Fin.last n) ω := rfl

/-- Entry formula for `MultitaskSpace.queryFeature`. -/
@[simp, grind =]
theorem queryFeature_apply (ω : Ω) (j : Fin d) :
    S.queryFeature ω j = S.x (Fin.last n) ω j := rfl

/-- Query label `y = y_n`. -/
def queryLabel (ω : Ω) : ℝ := S.label (Fin.last n) ω

/-- Defining formula for `MultitaskSpace.queryLabel`. -/
theorem queryLabel_def (ω : Ω) : S.queryLabel ω = S.label (Fin.last n) ω := rfl

end MultitaskSpace

/-! ### General Gaussian Vector Moments and Lp Helpers -/

section GaussianMoments

private lemma memLp_real_mul_of_forall {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p μ)
    (hg : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp g p μ) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ f ω * g ω) p μ := by
  intro p hp; by_cases hp0 : p = 0
  · subst hp0; exact memLp_zero_iff_aestronglyMeasurable.2
      ((hf 1 (by simp)).aestronglyMeasurable.mul (hg 1 (by simp)).aestronglyMeasurable)
  let F : Fin 2 → Ω → ℝ := ![f, g]
  have hprod := MemLp.fun_prod (s := (Finset.univ : Finset (Fin 2)))
    (p := fun _ ↦ (Finset.univ : Finset (Fin 2)).card * p) (f := F) fun i _ ↦ by
      fin_cases i <;> [simpa [F] using hf (2 * p) (ENNReal.mul_ne_top (by simp) hp);
        simpa [F] using hg (2 * p) (ENNReal.mul_ne_top (by simp) hp)]
  have hexp : (∑ _i : Fin 2, ((Finset.univ : Finset (Fin 2)).card * p)⁻¹)⁻¹ = p := by
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hexp] at hprod; simpa [F, Fin.prod_univ_two] using hprod

private lemma memLp_real_sum_of_forall {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (f i) p μ) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := fun p hp ↦ by
  have h := memLp_finsetSum' s fun i hi ↦ hf i hi p hp
  rwa [show (∑ i ∈ s, f i) = fun ω ↦ ∑ i ∈ s, f i ω from funext fun ω ↦ by simp] at h

private lemma integrable_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg

private lemma integrable_mul3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ : Ω → ℝ} (h₁ : ∀ p ≠ ∞, MemLp f₁ p μ) (h₂ : ∀ p ≠ ∞, MemLp f₂ p μ)
    (h₃ : ∀ p ≠ ∞, MemLp f₃ p μ) : Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω) μ :=
  memLp_one_iff_integrable.1 (memLp_real_mul_of_forall (memLp_real_mul_of_forall h₁ h₂) h₃ 1
    (by simp))

private lemma integrable_mul4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h₁ : ∀ p ≠ ∞, MemLp f₁ p μ) (h₂ : ∀ p ≠ ∞, MemLp f₂ p μ)
    (h₃ : ∀ p ≠ ∞, MemLp f₃ p μ) (h₄ : ∀ p ≠ ∞, MemLp f₄ p μ) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) μ :=
  memLp_one_iff_integrable.1 (memLp_real_mul_of_forall
    (memLp_real_mul_of_forall (memLp_real_mul_of_forall h₁ h₂) h₃) h₄ 1 (by simp))

private lemma memLp_coord_of_hasLaw_isGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsGaussian ν]
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) ν μ) (a : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ X ω a) p μ := by
  simpa [Function.comp_def] using hX.memLp_comp (IsGaussian.memLp_dual ν (EuclideanSpace.proj a) p
    hp)

private lemma aemeasurable_vec_of_hasLaw_toLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) ν μ) : AEMeasurable X μ :=
  (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp_aemeasurable hX.aemeasurable

private lemma integral_coord_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (a : Fin d) : ∫ ω, X ω a ∂μ = 0 := by
  simpa [Function.comp_def] using
    (hX.integral_comp (f := fun z : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.proj a : StrongDual ℝ _) z) (by fun_prop)).trans
      (integral_strongDual_stdGaussian _)

private lemma integral_coord_mul_of_hasLaw_stdGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X : Ω → Fin d → ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (a b : Fin d) : ∫ ω, X ω a * X ω b ∂μ = if a = b then 1 else 0 := by
  have := hX.isProbabilityMeasure
  have hcov : cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] = ∫ ω, X ω a * X ω b ∂μ := by
    rw [covariance_eq_sub (memLp_coord_of_hasLaw_isGaussian hX a 2 (by simp))
      (memLp_coord_of_hasLaw_isGaussian hX b 2 (by simp)), Pi.mul_def]
    simp [integral_coord_of_hasLaw_stdGaussian hX]
  have hlaw : cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] =
      cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z a, fun z : EuclideanSpace ℝ (Fin d) ↦ z b;
        stdGaussian (EuclideanSpace ℝ (Fin d))] := by
    simpa [Function.comp_def] using
      hX.covariance_fun_comp (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z a)
        (g := fun z : EuclideanSpace ℝ (Fin d) ↦ z b) (by fun_prop) (by fun_prop)
  rw [← hcov, hlaw, ← multivariateGaussian_zero_one,
    covariance_eval_multivariateGaussian PosSemidef.one a b, Matrix.one_apply]

private lemma integral_coord_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X : Ω → Fin d → ℝ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 covX) μ) (a : Fin d) :
    ∫ ω, X ω a ∂μ = 0 := by
  simpa [Function.comp_def, TauCeti.Probability.integral_eval_multivariateGaussian] using
    hX.integral_comp (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z a) (by fun_prop)

private lemma integral_coord_mul_of_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X : Ω → Fin d → ℝ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 covX) μ)
    (hcov : covX.PosSemidef) (a b : Fin d) : ∫ ω, X ω a * X ω b ∂μ = covX a b := by
  have := hX.isProbabilityMeasure
  have hcov_eq : cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] = ∫ ω, X ω a * X ω b ∂μ := by
    rw [covariance_eq_sub (memLp_coord_of_hasLaw_isGaussian hX a 2 (by simp))
      (memLp_coord_of_hasLaw_isGaussian hX b 2 (by simp)), Pi.mul_def]
    simp [integral_coord_of_hasLaw_multivariateGaussian hX]
  have hlaw : cov[fun ω ↦ X ω a, fun ω ↦ X ω b; μ] =
      cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z a, fun z : EuclideanSpace ℝ (Fin d) ↦ z b;
        multivariateGaussian 0 covX] := by
    simpa [Function.comp_def] using
      hX.covariance_fun_comp (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z a)
        (g := fun z : EuclideanSpace ℝ (Fin d) ↦ z b) (by fun_prop) (by fun_prop)
  rw [← hcov_eq, hlaw, covariance_eval_multivariateGaussian hcov a b]

private lemma integral_coord_mul_four_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → ℝ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 covX) μ)
    (hcov : covX.PosSemidef) (a b c e : Fin d) :
    ∫ ω, X ω a * X ω b * X ω c * X ω e ∂μ =
      covX a b * covX c e + covX a c * covX b e + covX a e * covX b c := by
  simpa using hX.integral_mul_mul_mul_sub_multivariateGaussian hcov a b c e

/-- Fourth moment pairing a quadratic form `(X ⬝ᵥ Q *ᵥ X)` with coordinate outer products
`X a * X b` under a centered multivariate Gaussian law. -/
theorem integral_dotProduct_mulVec_mul_coord_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X : Ω → Fin d → ℝ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 covX) μ)
    (hcov : covX.PosSemidef) (Q : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    ∫ ω, (X ω ⬝ᵥ (Q *ᵥ X ω)) * (X ω a * X ω b) ∂μ =
      (Q * covX).trace * covX a b + (covX * Q * covX) a b + (covX * Qᵀ * covX) a b := by
  have hmem : ∀ i, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ X ω i) p μ :=
    fun i p hp ↦ memLp_coord_of_hasLaw_isGaussian hX i p hp
  have hint : ∀ c e, Integrable (fun ω ↦ Q c e * (X ω c * X ω e * X ω a * X ω b)) μ := fun c e ↦
    (integrable_mul4 (hmem c) (hmem e) (hmem a) (hmem b)).const_mul (Q c e)
  have hpt : (fun ω ↦ (X ω ⬝ᵥ (Q *ᵥ X ω)) * (X ω a * X ω b)) =
      fun ω ↦ ∑ c : Fin d, ∑ e : Fin d, Q c e * (X ω c * X ω e * X ω a * X ω b) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint c e]
  simp_rw [integral_finsetSum _ fun e _ ↦ hint _ e, integral_const_mul,
    integral_coord_mul_four_gaussian hX hcov]
  have hsym := hcov.isHermitian.isSymm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      rw [hsym.apply e c]; ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      rw [hsym.apply a c]; ring
  · exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      rw [hsym.apply a e]; ring

/-- Product moment `E[(X ⬝ᵥ A *ᵥ X) * (X ⬝ᵥ B *ᵥ X)]` of two quadratic forms of a centered
multivariate Gaussian vector. -/
theorem integral_quad_mul_quad_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Fin d → ℝ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 covX) μ)
    (hcov : covX.PosSemidef) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, (X ω ⬝ᵥ (A *ᵥ X ω)) * (X ω ⬝ᵥ (B *ᵥ X ω)) ∂μ =
      (A * covX).trace * (B * covX).trace +
        (covX * A * covX * B).trace + (covX * Aᵀ * covX * B).trace := by
  have hmem : ∀ i, ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ X ω i) p μ :=
    fun i p hp ↦ memLp_coord_of_hasLaw_isGaussian hX i p hp
  have hq : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ X ω ⬝ᵥ (A *ᵥ X ω)) p μ :=
    memLp_real_sum_of_forall Finset.univ fun c _ ↦ memLp_real_mul_of_forall (hmem c)
      (memLp_real_sum_of_forall Finset.univ fun e _ p hp ↦ (hmem e p hp).const_mul (A c e))
  have hint : ∀ a b, Integrable (fun ω ↦ B a b * ((X ω ⬝ᵥ (A *ᵥ X ω)) * (X ω a * X ω b))) μ :=
    fun a b ↦ ((integrable_mul3 hq (hmem a) (hmem b)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring)).const_mul (B a b)
  have hpt : (fun ω ↦ (X ω ⬝ᵥ (A *ᵥ X ω)) * (X ω ⬝ᵥ (B *ᵥ X ω))) =
      fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, B a b * ((X ω ⬝ᵥ (A *ᵥ X ω)) * (X ω a * X ω b)) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  simp_rw [integral_finsetSum _ fun b _ ↦ hint _ b, integral_const_mul,
    integral_dotProduct_mulVec_mul_coord_gaussian hX hcov, mul_add, Finset.sum_add_distrib]
  have hsym_M (M : Matrix (Fin d) (Fin d) ℝ) :
      ∑ a, ∑ b, B a b * (covX * M * covX) a b = (covX * Mᵀ * covX * B).trace := by
    have htr : (covX * M * covX)ᵀ = covX * Mᵀ * covX := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hcov.isHermitian.isSymm.eq]
    calc
      ∑ a, ∑ b, B a b * (covX * M * covX) a b = ∑ a, ∑ b, B a b * (covX * Mᵀ * covX) b a :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [← htr, Matrix.transpose_apply]
      _ = (B * (covX * Mᵀ * covX)).trace := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = (covX * Mᵀ * covX * B).trace := Matrix.trace_mul_comm _ _
  have h1 : ∑ a, ∑ b, B a b * ((A * covX).trace * covX a b) =
      (A * covX).trace * (B * covX).trace := by
    have h1_in (a b : Fin d) : B a b * ((A * covX).trace * covX a b) =
        (A * covX).trace * (B a b * covX b a) := by rw [hcov.isHermitian.isSymm.apply b a]; ring
    simp_rw [h1_in, ← Finset.mul_sum]; rfl
  rw [h1, hsym_M A, hsym_M Aᵀ, Matrix.transpose_transpose]; ring

/-- Matrix identity `E[(Xᵀ Θ)^2 X Xᵀ] = tr(covX) covX + 2 covX^2` for independent
`X ~ N(0, covX)` (`covX.PosSemidef`) and `Θ ~ N(0, I_d)`. -/
theorem integral_sq_dotProduct_mul_vecMulVec_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {X Θ : Ω → Fin d → ℝ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (X ω)) (multivariateGaussian 0 covX) μ)
    (hcov : covX.PosSemidef)
    (hΘ : HasLaw (fun ω ↦ WithLp.toLp 2 (Θ ω)) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hXΘ : IndepFun X Θ μ) :
    (Matrix.of fun a b ↦ ∫ ω, (X ω ⬝ᵥ Θ ω) ^ 2 * (X ω a * X ω b) ∂μ) =
      covX.trace • covX + (2 : ℝ) • (covX * covX) := by
  have hmemX (i : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) := memLp_coord_of_hasLaw_isGaussian hX i p hp
  have hmemΘ (i : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) := memLp_coord_of_hasLaw_isGaussian hΘ i p hp
  have hXm := aemeasurable_vec_of_hasLaw_toLp hX; have hΘm := aemeasurable_vec_of_hasLaw_toLp hΘ
  ext a b; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hint : ∀ c e, Integrable (fun ω ↦ (X ω c * X ω e * X ω a * X ω b) *
      (Θ ω c * Θ ω e)) μ := fun c e ↦ memLp_one_iff_integrable.1 (memLp_real_mul_of_forall
    (memLp_real_mul_of_forall (memLp_real_mul_of_forall (memLp_real_mul_of_forall (hmemX c)
      (hmemX e)) (hmemX a)) (hmemX b)) (memLp_real_mul_of_forall (hmemΘ c) (hmemΘ e)) 1 (by simp))
  have hpt : (fun ω ↦ (X ω ⬝ᵥ Θ ω) ^ 2 * (X ω a * X ω b)) =
      fun ω ↦ ∑ c : Fin d, ∑ e : Fin d, (X ω c * X ω e * X ω a * X ω b) * (Θ ω c * Θ ω e) := by
    ext ω; simp only [sq, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint c e]
  simp_rw [integral_finsetSum _ fun e _ ↦ hint _ e]
  have hfact : ∀ c e, ∫ ω, (X ω c * X ω e * X ω a * X ω b) * (Θ ω c * Θ ω e) ∂μ =
      (∫ ω, X ω c * X ω e * X ω a * X ω b ∂μ) * (if c = e then 1 else 0) := fun c e ↦ by
    let gX : (Fin d → ℝ) → ℝ := fun v ↦ v c * v e * v a * v b
    let gΘ : (Fin d → ℝ) → ℝ := fun v ↦ v c * v e
    have hind := hXΘ.comp₀ hXm hΘm (Measurable.aemeasurable (by fun_prop : Measurable gX))
      (Measurable.aemeasurable (by fun_prop : Measurable gΘ))
    change ∫ ω, (gX ∘ X) ω * (gΘ ∘ Θ) ω ∂μ = _
    rw [hind.integral_fun_mul_eq_mul_integral
      (integrable_mul4 (hmemX c) (hmemX e) (hmemX a) (hmemX b)).aestronglyMeasurable
      (memLp_real_mul_of_forall (hmemΘ c) (hmemΘ e) 1 (by simp)).aestronglyMeasurable]
    dsimp only [Function.comp_def, gX, gΘ]; rw [integral_coord_mul_of_hasLaw_stdGaussian hΘ c e]
  simp_rw [hfact]; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, integral_coord_mul_four_gaussian hX hcov]
  have hsym := hcov.isHermitian.isSymm
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  rw [add_assoc]; congr 1; rw [two_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ ↦ by rw [hsym.apply a c])
    (Finset.sum_congr rfl fun c _ ↦ by rw [hsym.apply a c]; ring)

end GaussianMoments

/-! ### Correlated Task Model and Multitask Distribution -/

/-- The correlated-task law predicate (`corr task def` and residual independence from
`sec/wpgd.tex`). -/
def IsCorrelatedTaskLaw {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) : Prop :=
  0 < d ∧ IsProbabilityMeasure S.μ ∧
  HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin (n + 1) × Fin d ↦ S.θ p.1 ω p.2)) S.μ ∧
  (∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (S.θ i ω))
    (stdGaussian (EuclideanSpace ℝ (Fin d))) S.μ) ∧
  (∀ i j, S.taskCorrFull i j = (∫ ω, S.θ i ω ⬝ᵥ S.θ j ω ∂S.μ) / d) ∧
  (∀ i j, IndepFun (fun ω ↦ S.θ i ω - S.taskCorrFull i j • S.θ j ω) (S.θ j) S.μ)

/-- Characterization of `IsCorrelatedTaskLaw`. -/
@[grind =]
theorem isCorrelatedTaskLaw_iff {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) :
    IsCorrelatedTaskLaw S ↔ 0 < d ∧ IsProbabilityMeasure S.μ ∧
      HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin (n + 1) × Fin d ↦ S.θ p.1 ω p.2)) S.μ ∧
      (∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (S.θ i ω))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) S.μ) ∧
      (∀ i j, S.taskCorrFull i j = (∫ ω, S.θ i ω ⬝ᵥ S.θ j ω ∂S.μ) / d) ∧
      (∀ i j, IndepFun (fun ω ↦ S.θ i ω - S.taskCorrFull i j • S.θ j ω) (S.θ j) S.μ) := Iff.rfl

namespace IsCorrelatedTaskLaw

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {S : MultitaskSpace n d Ω}

/-- Positive feature dimension projection of `IsCorrelatedTaskLaw`. -/
theorem pos_d (hS : IsCorrelatedTaskLaw S) : 0 < d := hS.1

/-- Probability measure projection of `IsCorrelatedTaskLaw`. -/
theorem isProbabilityMeasure (hS : IsCorrelatedTaskLaw S) : IsProbabilityMeasure S.μ := hS.2.1

/-- Joint Gaussianity projection of `IsCorrelatedTaskLaw`. -/
theorem θ_joint (hS : IsCorrelatedTaskLaw S) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin (n + 1) × Fin d ↦ S.θ p.1 ω p.2)) S.μ :=
  hS.2.2.1

/-- Marginal standard Gaussian law projection of `IsCorrelatedTaskLaw`. -/
theorem θ_std (hS : IsCorrelatedTaskLaw S) (i : Fin (n + 1)) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (S.θ i ω)) (stdGaussian (EuclideanSpace ℝ (Fin d))) S.μ :=
  hS.2.2.2.1 i

/-- Task correlation entry definition projection of `IsCorrelatedTaskLaw`. -/
theorem taskCorrFull_eq (hS : IsCorrelatedTaskLaw S) (i j : Fin (n + 1)) :
    S.taskCorrFull i j = (∫ ω, S.θ i ω ⬝ᵥ S.θ j ω ∂S.μ) / d := hS.2.2.2.2.1 i j

/-- Residual independence projection of `IsCorrelatedTaskLaw`. -/
theorem θ_residual_indep (hS : IsCorrelatedTaskLaw S) (i j : Fin (n + 1)) :
    IndepFun (fun ω ↦ S.θ i ω - S.taskCorrFull i j • S.θ j ω) (S.θ j) S.μ := hS.2.2.2.2.2 i j

/-- Measurability (a.e.) of each task vector `S.θ i`. -/
theorem aemeasurable_θ (hS : IsCorrelatedTaskLaw S) (i : Fin (n + 1)) : AEMeasurable (S.θ i) S.μ :=
  aemeasurable_vec_of_hasLaw_toLp (hS.θ_std i)

/-- Every coordinate of `S.θ i` belongs to `Lp` for all finite orders `p`. -/
theorem memLp_θ_coord (hS : IsCorrelatedTaskLaw S) (i : Fin (n + 1)) (a : Fin d)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω ↦ S.θ i ω a) p S.μ :=
  memLp_coord_of_hasLaw_isGaussian (hS.θ_std i) a p hp

/-- Every coordinate of `S.θ i` has zero expectation. -/
theorem integral_θ_coord (hS : IsCorrelatedTaskLaw S) (i : Fin (n + 1)) (a : Fin d) :
    ∫ ω, S.θ i ω a ∂S.μ = 0 := integral_coord_of_hasLaw_stdGaussian (hS.θ_std i) a

/-- Isotropic cross-covariance `E[θ_i(a) θ_j(b)] = δ_{ab} r_{ij}` derived from `θ_std` and
`θ_residual_indep`. -/
theorem θ_crossCov (hS : IsCorrelatedTaskLaw S) (i j : Fin (n + 1)) (a b : Fin d) :
    ∫ ω, S.θ i ω a * S.θ j ω b ∂S.μ = if a = b then S.taskCorrFull i j else 0 := by
  have := hS.isProbabilityMeasure
  have hi_a := hS.memLp_θ_coord i a 2 (by simp)
  have hj_a := hS.memLp_θ_coord j a 2 (by simp)
  have hj_b := hS.memLp_θ_coord j b 2 (by simp)
  have hind : IndepFun (fun ω ↦ S.θ i ω a - S.taskCorrFull i j * S.θ j ω a)
      (fun ω ↦ S.θ j ω b) S.μ := by
    simpa [Function.comp_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      (hS.θ_residual_indep i j).comp (measurable_pi_apply a : Measurable fun v : Fin d → ℝ ↦ v a)
        (measurable_pi_apply b : Measurable fun v : Fin d → ℝ ↦ v b)
  have hmean_res : ∫ ω, (S.θ i ω a - S.taskCorrFull i j * S.θ j ω a) ∂S.μ = 0 := by
    rw [integral_sub (hi_a.integrable one_le_two) ((hj_a.const_mul _).integrable one_le_two),
      integral_const_mul, hS.integral_θ_coord i a, hS.integral_θ_coord j a]; ring
  have hzero : ∫ ω, (S.θ i ω a - S.taskCorrFull i j * S.θ j ω a) * S.θ j ω b ∂S.μ = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral (hi_a.sub (hj_a.const_mul _)).aestronglyMeasurable
      hj_b.aestronglyMeasurable]
    change (∫ ω, S.θ i ω a - S.taskCorrFull i j * S.θ j ω a ∂S.μ) * (∫ ω, S.θ j ω b ∂S.μ) = 0
    rw [hmean_res, zero_mul]
  have hlin : ∫ ω, (S.θ i ω a - S.taskCorrFull i j * S.θ j ω a) * S.θ j ω b ∂S.μ =
      (∫ ω, S.θ i ω a * S.θ j ω b ∂S.μ) -
        S.taskCorrFull i j * (∫ ω, S.θ j ω a * S.θ j ω b ∂S.μ) := by
    rw [show (fun ω ↦ (S.θ i ω a - S.taskCorrFull i j * S.θ j ω a) * S.θ j ω b) =
        fun ω ↦ S.θ i ω a * S.θ j ω b - S.taskCorrFull i j * (S.θ j ω a * S.θ j ω b) by
      ext ω; ring, integral_sub (integrable_of_memLp_two_mul hi_a hj_b)
        ((integrable_of_memLp_two_mul hj_a hj_b).const_mul _), integral_const_mul]
  rw [hzero, integral_coord_mul_of_hasLaw_stdGaussian (hS.θ_std j) a b] at hlin
  by_cases hab : a = b <;> simp [hab] at hlin ⊢ <;> linarith

/-- Every diagonal entry of `S.taskCorrFull` equals `1`. -/
theorem taskCorrFull_diag (hS : IsCorrelatedTaskLaw S) (i : Fin (n + 1)) :
    S.taskCorrFull i i = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.pos_d.ne'
  rw [hS.taskCorrFull_eq i i]
  have hdot : (fun ω ↦ S.θ i ω ⬝ᵥ S.θ i ω) = fun ω ↦ ∑ a : Fin d, S.θ i ω a * S.θ i ω a := rfl
  rw [hdot, integral_finsetSum _ fun a _ ↦
    integrable_of_memLp_two_mul (hS.memLp_θ_coord i a 2 (by simp))
      (hS.memLp_θ_coord i a 2 (by simp))]
  simp_rw [integral_coord_mul_of_hasLaw_stdGaussian (hS.θ_std i)]; simp [hd]

/-- Symmetry of the full task-correlation matrix `S.taskCorrFull`. -/
theorem taskCorrFull_isSymm (hS : IsCorrelatedTaskLaw S) : S.taskCorrFull.IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, hS.taskCorrFull_eq]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ dotProduct_comm _ _)

/-- Positive semidefiniteness of the full task-correlation matrix `S.taskCorrFull`. -/
theorem taskCorrFull_posSemidef (hS : IsCorrelatedTaskLaw S) :
    S.taskCorrFull.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.2 hS.taskCorrFull_isSymm) fun v ↦ ?_
  have hint : ∀ i j, Integrable (fun ω ↦ v i * v j * (S.θ i ω ⬝ᵥ S.θ j ω)) S.μ := fun i j ↦
    (integrable_finsetSum _ fun a _ ↦ integrable_of_memLp_two_mul
      (hS.memLp_θ_coord i a 2 (by simp)) (hS.memLp_θ_coord j a 2 (by simp))).const_mul (v i * v j)
  have hsum_int : ∀ i, Integrable (fun ω ↦ ∑ j, v i * v j * (S.θ i ω ⬝ᵥ S.θ j ω)) S.μ :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hint i j
  have hquad : star v ⬝ᵥ (S.taskCorrFull *ᵥ v) =
      (∫ ω, (∑ i, v i • S.θ i ω) ⬝ᵥ (∑ j, v j • S.θ j ω) ∂S.μ) / d := by
    calc
      star v ⬝ᵥ (S.taskCorrFull *ᵥ v)
        = (∑ i, ∑ j, ∫ ω, v i * v j * (S.θ i ω ⬝ᵥ S.θ j ω) ∂S.μ) / d := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, hS.taskCorrFull_eq]
          have hterm : ∀ i j, v i * ((∫ ω, ∑ a, S.θ i ω a * S.θ j ω a ∂S.μ) / ↑d * v j) =
              (∫ ω, v i * v j * (S.θ i ω ⬝ᵥ S.θ j ω) ∂S.μ) / ↑d := fun i j ↦ by
            change v i * ((∫ ω, S.θ i ω ⬝ᵥ S.θ j ω ∂S.μ) / ↑d * v j) = _
            rw [show (∫ ω, v i * v j * (S.θ i ω ⬝ᵥ S.θ j ω) ∂S.μ) =
              (v i * v j) * ∫ ω, S.θ i ω ⬝ᵥ S.θ j ω ∂S.μ from integral_const_mul _ _]; ring
          simp_rw [hterm, ← Finset.sum_div]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
              simp [dotProduct, Finset.mul_sum])
      _ = (∫ ω, ∑ i, ∑ j, v i * v j * (S.θ i ω ⬝ᵥ S.θ j ω) ∂S.μ) / d := by
          congr 1; simp_rw [← integral_finsetSum _ fun j _ ↦ hint _ j]
          rw [← integral_finsetSum _ fun i _ ↦ hsum_int i]
      _ = (∫ ω, (∑ i, v i • S.θ i ω) ⬝ᵥ (∑ j, v j • S.θ j ω) ∂S.μ) / d := by
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [sum_dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
            simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [hquad]
  exact div_nonneg (integral_nonneg fun ω ↦ Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _)
    (Nat.cast_nonneg d)

/-- Positive semidefiniteness of the context task-correlation matrix `S.taskCorrMat`. -/
theorem taskCorrMat_posSemidef (hS : IsCorrelatedTaskLaw S) : S.taskCorrMat.PosSemidef :=
  hS.taskCorrFull_posSemidef.submatrix Fin.castSucc

/-- Every diagonal entry of `S.taskCorrMat` equals `1`. -/
theorem taskCorrMat_diag (hS : IsCorrelatedTaskLaw S) (i : Fin n) : S.taskCorrMat i i = 1 :=
  hS.taskCorrFull_diag i.castSucc

/-- The correlation vector `r` lies in the column space (range) of `R = S.taskCorrMat`. -/
theorem taskCorrVec_mem_range (hS : IsCorrelatedTaskLaw S) :
    S.taskCorrVec ∈ LinearMap.range S.taskCorrMat.mulVecLin := by
  have hker : ∀ v : Fin n → ℝ, S.taskCorrMat *ᵥ v = 0 → v ⬝ᵥ S.taskCorrVec = 0 := fun v hv ↦ by
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (v ⬝ᵥ S.taskCorrVec) + t ^ 2 := fun t ↦ by
      have hw := hS.taskCorrFull_posSemidef.dotProduct_mulVec_nonneg (Fin.snoc v t)
      have hexp : star (Fin.snoc v t) ⬝ᵥ (S.taskCorrFull *ᵥ Fin.snoc v t) =
          v ⬝ᵥ (S.taskCorrMat *ᵥ v) + 2 * t * (v ⬝ᵥ S.taskCorrVec) + t ^ 2 := by
        have hsym : ∀ i : Fin n, S.taskCorrFull (Fin.last n) i.castSucc = S.taskCorrVec i :=
          fun i ↦ by rw [hS.taskCorrFull_isSymm.apply i.castSucc (Fin.last n)]; rfl
        calc
          star (Fin.snoc v t) ⬝ᵥ (S.taskCorrFull *ᵥ Fin.snoc v t)
            = (∑ i : Fin n, v i * (∑ j : Fin n, S.taskCorrMat i j * v j +
                S.taskCorrVec i * t)) + t * (∑ i : Fin n, S.taskCorrVec i * v i + t) := by
              simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc,
                Fin.snoc_castSucc, Fin.snoc_last, hS.taskCorrFull_diag (Fin.last n), hsym,
                ← MultitaskSpace.taskCorrVec_apply, ← MultitaskSpace.taskCorrMat_apply, one_mul]
          _ = v ⬝ᵥ (S.taskCorrMat *ᵥ v) + 2 * t * (v ⬝ᵥ S.taskCorrVec) + t ^ 2 := by
              simp only [mul_add, Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
              have h2 : ∑ i : Fin n, 2 * t * (v i * S.taskCorrVec i) =
                  ∑ i : Fin n, v i * (S.taskCorrVec i * t) +
                    ∑ i : Fin n, t * (S.taskCorrVec i * v i) := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
              rw [h2]; ring
      rwa [hexp, hv, dotProduct_zero, zero_add] at hw
    nlinarith [hquad (-(v ⬝ᵥ S.taskCorrVec))]
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := S.taskCorrMat.toEuclideanLin
  have hTsym : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.taskCorrMat_posSemidef.isHermitian
  have hrange : (LinearMap.ker T)ᗮ = LinearMap.range T := by
    rw [LinearMap.orthogonal_ker, hTsym.adjoint_eq]
  let rE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 S.taskCorrVec
  have hr_orth : rE ∈ (LinearMap.ker T)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu; rw [LinearMap.mem_ker] at hu
    have hmul : S.taskCorrMat *ᵥ u.ofLp = 0 := by
      simpa [T, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hu
    simpa [rE, PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm] using hker u.ofLp hmul
  rw [hrange, LinearMap.mem_range] at hr_orth
  obtain ⟨wE, hwE⟩ := hr_orth
  exact ⟨wE.ofLp, by simpa [T, rE, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hwE⟩

end IsCorrelatedTaskLaw

/-- The multitask distribution (`def:multitask` in `sec/wpgd.tex`). -/
def IsMultitaskLaw {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) : Prop :=
  IsCorrelatedTaskLaw S ∧ 0 < n ∧ S.covX.PosDef ∧ 0 ≤ S.noiseStd ∧
  iIndepFun (fun i ω ↦ WithLp.toLp 2 (S.x i ω)) S.μ ∧
  (∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (S.x i ω)) (multivariateGaussian 0 S.covX) S.μ) ∧
  iIndepFun S.ξ S.μ ∧ (∀ i, HasLaw (S.ξ i) (gaussianReal 0 ⟨S.noiseStd ^ 2, sq_nonneg _⟩) S.μ) ∧
  IndepFun (fun ω i ↦ WithLp.toLp 2 (S.θ i ω)) (fun ω i ↦ WithLp.toLp 2 (S.x i ω)) S.μ ∧
  IndepFun (fun ω ↦ (fun i ↦ WithLp.toLp 2 (S.θ i ω), fun i ↦ WithLp.toLp 2 (S.x i ω)))
    (fun ω i ↦ S.ξ i ω) S.μ

/-- Characterization of `IsMultitaskLaw`. -/
@[grind =]
theorem isMultitaskLaw_iff {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) :
    IsMultitaskLaw S ↔ IsCorrelatedTaskLaw S ∧ 0 < n ∧ S.covX.PosDef ∧ 0 ≤ S.noiseStd ∧
      iIndepFun (fun i ω ↦ WithLp.toLp 2 (S.x i ω)) S.μ ∧
      (∀ i, HasLaw (fun ω ↦ WithLp.toLp 2 (S.x i ω)) (multivariateGaussian 0 S.covX) S.μ) ∧
      iIndepFun S.ξ S.μ ∧
      (∀ i, HasLaw (S.ξ i) (gaussianReal 0 ⟨S.noiseStd ^ 2, sq_nonneg _⟩) S.μ) ∧
      IndepFun (fun ω i ↦ WithLp.toLp 2 (S.θ i ω)) (fun ω i ↦ WithLp.toLp 2 (S.x i ω)) S.μ ∧
      IndepFun (fun ω ↦ (fun i ↦ WithLp.toLp 2 (S.θ i ω), fun i ↦ WithLp.toLp 2 (S.x i ω)))
        (fun ω i ↦ S.ξ i ω) S.μ := Iff.rfl

private def θFam {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : MultitaskSpace n d Ω)
    (ω : Ω) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (S.θ i ω)

private def xFam {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : MultitaskSpace n d Ω)
    (ω : Ω) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (S.x i ω)

namespace IsMultitaskLaw

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {S : MultitaskSpace n d Ω}

/-- Correlated-task law projection of `IsMultitaskLaw`. -/
theorem correlatedTask (hS : IsMultitaskLaw S) : IsCorrelatedTaskLaw S := hS.1

/-- Positive context length projection of `IsMultitaskLaw`. -/
theorem pos_n (hS : IsMultitaskLaw S) : 0 < n := hS.2.1

/-- Positive-definite feature covariance projection of `IsMultitaskLaw`. -/
theorem covX_posDef (hS : IsMultitaskLaw S) : S.covX.PosDef := hS.2.2.1

/-- Nonnegative noise level projection of `IsMultitaskLaw`. -/
theorem noiseStd_nonneg (hS : IsMultitaskLaw S) : 0 ≤ S.noiseStd := hS.2.2.2.1

/-- Mutual independence of feature vectors projection of `IsMultitaskLaw`. -/
theorem x_indep (hS : IsMultitaskLaw S) : iIndepFun (fun i ω ↦ WithLp.toLp 2 (S.x i ω)) S.μ :=
  hS.2.2.2.2.1

/-- Marginal feature law projection of `IsMultitaskLaw`. -/
theorem x_law (hS : IsMultitaskLaw S) (i : Fin (n + 1)) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (S.x i ω)) (multivariateGaussian 0 S.covX) S.μ :=
  hS.2.2.2.2.2.1 i

/-- Mutual independence of label noises projection of `IsMultitaskLaw`. -/
theorem ξ_indep (hS : IsMultitaskLaw S) : iIndepFun S.ξ S.μ := hS.2.2.2.2.2.2.1

/-- Marginal label noise law projection of `IsMultitaskLaw`. -/
theorem ξ_law (hS : IsMultitaskLaw S) (i : Fin (n + 1)) :
    HasLaw (S.ξ i) (gaussianReal 0 ⟨S.noiseStd ^ 2, sq_nonneg _⟩) S.μ := hS.2.2.2.2.2.2.2.1 i

/-- Independence between task vectors and features projection of `IsMultitaskLaw`. -/
theorem θ_indep_x (hS : IsMultitaskLaw S) :
    IndepFun (fun ω i ↦ WithLp.toLp 2 (S.θ i ω)) (fun ω i ↦ WithLp.toLp 2 (S.x i ω)) S.μ :=
  hS.2.2.2.2.2.2.2.2.1

/-- Independence between `(θ, x)` and `ξ` projection of `IsMultitaskLaw`. -/
theorem θx_indep_ξ (hS : IsMultitaskLaw S) :
    IndepFun (fun ω ↦ (fun i ↦ WithLp.toLp 2 (S.θ i ω), fun i ↦ WithLp.toLp 2 (S.x i ω)))
      (fun ω i ↦ S.ξ i ω) S.μ := hS.2.2.2.2.2.2.2.2.2

/-- Measurability (a.e.) of the task vector family. -/
theorem aemeasurable_θFam (hS : IsMultitaskLaw S) :
    AEMeasurable (fun ω i ↦ WithLp.toLp 2 (S.θ i ω)) S.μ :=
  aemeasurable_pi_iff.2 fun i ↦ (hS.correlatedTask.θ_std i).aemeasurable

/-- Measurability (a.e.) of the feature vector family. -/
theorem aemeasurable_xFam (hS : IsMultitaskLaw S) :
    AEMeasurable (fun ω i ↦ WithLp.toLp 2 (S.x i ω)) S.μ :=
  aemeasurable_pi_iff.2 fun i ↦ (hS.x_law i).aemeasurable

/-- Measurability (a.e.) of the noise family. -/
theorem aemeasurable_ξFam (hS : IsMultitaskLaw S) : AEMeasurable (fun ω i ↦ S.ξ i ω) S.μ :=
  aemeasurable_pi_iff.2 fun i ↦ (hS.ξ_law i).aemeasurable

/-- Every coordinate of `S.x i` belongs to `Lp` for all finite orders `p`. -/
theorem memLp_x_coord (hS : IsMultitaskLaw S) (i : Fin (n + 1)) (a : Fin d)
    (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun ω ↦ S.x i ω a) p S.μ :=
  memLp_coord_of_hasLaw_isGaussian (hS.x_law i) a p hp

/-- Every label noise `S.ξ i` belongs to `Lp` for all finite orders `p`. -/
theorem memLp_ξ (hS : IsMultitaskLaw S) (i : Fin (n + 1)) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (S.ξ i) p S.μ := (hS.ξ_law i).memLp (memLp_id_gaussianReal' p hp)

/-- Every label noise `S.ξ i` has zero mean. -/
theorem integral_ξ (hS : IsMultitaskLaw S) (i : Fin (n + 1)) : ∫ ω, S.ξ i ω ∂S.μ = 0 := by
  rw [(hS.ξ_law i).integral_eq]; exact integral_id_gaussianReal

/-- Every label noise `S.ξ i` has second moment `σ ^ 2`. -/
theorem integral_ξ_sq (hS : IsMultitaskLaw S) (i : Fin (n + 1)) :
    ∫ ω, S.ξ i ω ^ 2 ∂S.μ = S.noiseStd ^ 2 := by
  have hcomp := (hS.ξ_law i).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
  dsimp only [Function.comp_def] at hcomp
  have hsq := TauCeti.Probability.integral_sq_gaussianReal 0 ⟨S.noiseStd ^ 2, sq_nonneg _⟩
  rw [hcomp]; exact hsq.trans (by change S.noiseStd ^ 2 + 0 ^ 2 = S.noiseStd ^ 2; ring)

private lemma indepFun_comp_θ_x (hS : IsMultitaskLaw S)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → β}
    {g : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → γ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (θFam S ω)) (fun ω ↦ g (xFam S ω)) S.μ :=
  hS.θ_indep_x.comp₀ hS.aemeasurable_θFam hS.aemeasurable_xFam hf.aemeasurable hg.aemeasurable

private lemma indepFun_comp_θx_ξ (hS : IsMultitaskLaw S)
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → β} {g : (Fin (n + 1) → ℝ) → γ}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (θFam S ω, xFam S ω)) (fun ω ↦ g (fun i ↦ S.ξ i ω)) S.μ :=
  hS.θx_indep_ξ.comp₀ (hS.aemeasurable_θFam.prodMk hS.aemeasurable_xFam)
    hS.aemeasurable_ξFam hf.aemeasurable hg.aemeasurable

private lemma integral_θx_mul_ξ_eq_zero (hS : IsMultitaskLaw S)
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hfm : Measurable f) (hfLp : MemLp (fun ω ↦ f (θFam S ω, xFam S ω)) 1 S.μ)
    (k : Fin (n + 1)) : ∫ ω, f (θFam S ω, xFam S ω) * S.ξ k ω ∂S.μ = 0 := by
  have hind := hS.indepFun_comp_θx_ξ hfm (measurable_pi_apply k)
  change ∫ ω, f (θFam S ω, xFam S ω) * (fun ξf : Fin (n + 1) → ℝ ↦ ξf k) (fun i ↦ S.ξ i ω) ∂S.μ =
    0
  rw [hind.integral_fun_mul_eq_mul_integral hfLp.aestronglyMeasurable
    (hS.memLp_ξ k 1 (by simp)).aestronglyMeasurable]
  change _ * ∫ ω, S.ξ k ω ∂S.μ = 0; rw [hS.integral_ξ k, mul_zero]

private lemma integral_θx_mul_ξ_mul_ξ (hS : IsMultitaskLaw S)
    {f : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hfm : Measurable f) (hfLp : MemLp (fun ω ↦ f (θFam S ω, xFam S ω)) 1 S.μ)
    (i j : Fin (n + 1)) :
    ∫ ω, f (θFam S ω, xFam S ω) * (S.ξ i ω * S.ξ j ω) ∂S.μ =
      if i = j then (∫ ω, f (θFam S ω, xFam S ω) ∂S.μ) * S.noiseStd ^ 2 else 0 := by
  let gξ : (Fin (n + 1) → ℝ) → ℝ := fun ξf ↦ ξf i * ξf j
  have hind := hS.indepFun_comp_θx_ξ hfm (by fun_prop : Measurable gξ)
  have hξij := memLp_real_mul_of_forall (hS.memLp_ξ i) (hS.memLp_ξ j) 1 (by simp)
  change ∫ ω, f (θFam S ω, xFam S ω) * gξ (fun k ↦ S.ξ k ω) ∂S.μ = _
  rw [hind.integral_fun_mul_eq_mul_integral hfLp.aestronglyMeasurable hξij.aestronglyMeasurable]
  change (∫ ω, f (θFam S ω, xFam S ω) ∂S.μ) * (∫ ω, S.ξ i ω * S.ξ j ω ∂S.μ) = _
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hsq : ∫ ω, S.ξ i ω * S.ξ i ω ∂S.μ = S.noiseStd ^ 2 := by
      simpa [sq] using hS.integral_ξ_sq i
    rw [hsq]
  · simp only [hij, ↓reduceIte]
    have h0 : ∫ ω, S.ξ i ω * S.ξ j ω ∂S.μ = 0 := by
      rw [(hS.ξ_indep.indepFun hij).integral_fun_mul_eq_mul_integral
        (hS.memLp_ξ i 1 (by simp)).aestronglyMeasurable
        (hS.memLp_ξ j 1 (by simp)).aestronglyMeasurable]
      change (∫ ω, S.ξ i ω ∂S.μ) * (∫ ω, S.ξ j ω ∂S.μ) = 0; rw [hS.integral_ξ i, zero_mul]
    rw [h0, mul_zero]

private lemma indepFun_x_pair (hS : IsMultitaskLaw S) {i j : Fin (n + 1)} (hij : i ≠ j) :
    IndepFun (fun ω ↦ S.x i ω) (fun ω ↦ S.x j ω) S.μ :=
  (hS.x_indep.indepFun hij).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))
    (WithLp.measurable_ofLp 2 (Fin d → ℝ))

private lemma indepFun_x_last_pair (hS : IsMultitaskLaw S) (i j : Fin n) :
    IndepFun (fun ω ↦ S.x (Fin.last n) ω)
      (fun ω ↦ (S.x i.castSucc ω, S.x j.castSucc ω)) S.μ := by
  let S₁ : Finset (Fin (n + 1)) := {Fin.last n}
  let S₂ : Finset (Fin (n + 1)) := {i.castSucc, j.castSucc}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_left]; simp [S₂, (Fin.castSucc_lt_last _).ne']
  have hind := hS.x_indep.indepFun_finset₀ S₁ S₂ hdisj fun k ↦ (hS.x_law k).aemeasurable
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    WithLp.measurable_ofLp 2 (Fin d → ℝ)
  simpa [Function.comp_def] using hind.comp
    (hof.comp (measurable_pi_apply (⟨Fin.last n, by simp [S₁]⟩ : S₁)))
    ((hof.comp (measurable_pi_apply (⟨i.castSucc, by simp [S₂]⟩ : S₂))).prodMk
      (hof.comp (measurable_pi_apply (⟨j.castSucc, by simp [S₂]⟩ : S₂))))

private lemma integral_x_pair_prod (hS : IsMultitaskLaw S) {i j : Fin (n + 1)} (hij : i ≠ j)
    (a b c e : Fin d) :
    ∫ ω, (S.x i ω a * S.x i ω b) * (S.x j ω c * S.x j ω e) ∂S.μ = S.covX a b * S.covX c e := by
  let g1 : (Fin d → ℝ) → ℝ := fun v ↦ v a * v b
  let g2 : (Fin d → ℝ) → ℝ := fun v ↦ v c * v e
  have hind := (hS.indepFun_x_pair hij).comp (by fun_prop : Measurable g1)
    (by fun_prop : Measurable g2)
  have hi := memLp_real_mul_of_forall (hS.memLp_x_coord i a) (hS.memLp_x_coord i b) 1 (by simp)
  have hj := memLp_real_mul_of_forall (hS.memLp_x_coord j c) (hS.memLp_x_coord j e) 1 (by simp)
  change ∫ ω, (g1 ∘ fun ω ↦ S.x i ω) ω * (g2 ∘ fun ω ↦ S.x j ω) ω ∂S.μ = _
  rw [hind.integral_fun_mul_eq_mul_integral hi.aestronglyMeasurable hj.aestronglyMeasurable]
  change (∫ ω, S.x i ω a * S.x i ω b ∂S.μ) * (∫ ω, S.x j ω c * S.x j ω e ∂S.μ) = _
  rw [integral_coord_mul_of_hasLaw_multivariateGaussian (hS.x_law i) hS.covX_posDef.posSemidef,
    integral_coord_mul_of_hasLaw_multivariateGaussian (hS.x_law j) hS.covX_posDef.posSemidef]

private lemma integral_x_dot_mul_quad_pair_ne (hS : IsMultitaskLaw S)
    {i j : Fin (n + 1)} (hij : i ≠ j) (M : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ω, (S.x i ω ⬝ᵥ S.x j ω) * (S.x i ω ⬝ᵥ (M *ᵥ S.x j ω)) ∂S.μ =
      (S.covX * S.covX * M).trace := by
  have hint : ∀ a c e : Fin d, Integrable (fun ω ↦
      M c e * ((S.x i ω a * S.x i ω c) * (S.x j ω a * S.x j ω e))) S.μ := fun a c e ↦
    ((integrable_mul4 (hS.memLp_x_coord i a) (hS.memLp_x_coord i c)
      (hS.memLp_x_coord j a) (hS.memLp_x_coord j e)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring)).const_mul (M c e)
  have hpt : (fun ω ↦ (S.x i ω ⬝ᵥ S.x j ω) * (S.x i ω ⬝ᵥ (M *ᵥ S.x j ω))) =
      fun ω ↦ ∑ a : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        M c e * ((S.x i ω a * S.x i ω c) * (S.x j ω a * S.x j ω e)) := by
    ext ω; simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun e _ ↦ hint a c e]
  simp_rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint _ c e,
    integral_finsetSum _ fun e _ ↦ hint _ _ e, integral_const_mul, hS.integral_x_pair_prod hij]
  have hsym := hS.covX_posDef.posSemidef.isHermitian.isSymm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => enter [2, c]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun a _ ↦ by rw [hsym.apply e a]; ring

private lemma memLp_dotProduct_θ_x (hS : IsMultitaskLaw S) (i : Fin (n + 1)) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ S.θ i ω ⬝ᵥ S.x i ω) p S.μ :=
  memLp_real_sum_of_forall Finset.univ fun a _ ↦
    memLp_real_mul_of_forall (hS.correlatedTask.memLp_θ_coord i a) (hS.memLp_x_coord i a)

private lemma memLp_label (hS : IsMultitaskLaw S) (i : Fin (n + 1)) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (S.label i) p S.μ := fun p hp ↦
  (hS.memLp_dotProduct_θ_x i p hp).add (hS.memLp_ξ i p hp)

private lemma memLp_query_mul_x (hS : IsMultitaskLaw S) (P : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin n) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ S.queryFeature ω ⬝ᵥ (P *ᵥ S.x i.castSucc ω)) p S.μ :=
  memLp_real_sum_of_forall Finset.univ fun a _ ↦
    memLp_real_mul_of_forall (hS.memLp_x_coord (Fin.last n) a)
      (memLp_real_sum_of_forall Finset.univ fun b _ p hp ↦
        (hS.memLp_x_coord i.castSucc b p hp).const_mul (P a b))

private lemma integral_dotProduct_θ_mul_dotProduct_θ_mul (hS : IsMultitaskLaw S)
    (i j : Fin (n + 1)) {F : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hFm : Measurable F) (hFLp : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ F (xFam S ω)) p S.μ) :
    ∫ ω, (S.θ i ω ⬝ᵥ S.x i ω) * (S.θ j ω ⬝ᵥ S.x j ω) * F (xFam S ω) ∂S.μ =
      S.taskCorrFull i j * ∫ ω, (S.x i ω ⬝ᵥ S.x j ω) * F (xFam S ω) ∂S.μ := by
  have hint : ∀ a b : Fin d, Integrable (fun ω ↦ (S.θ i ω a * S.θ j ω b) *
      (S.x i ω a * S.x j ω b * F (xFam S ω))) S.μ := fun a b ↦
    memLp_one_iff_integrable.1 (memLp_real_mul_of_forall
      (memLp_real_mul_of_forall (hS.correlatedTask.memLp_θ_coord i a)
        (hS.correlatedTask.memLp_θ_coord j b))
      (memLp_real_mul_of_forall
        (memLp_real_mul_of_forall (hS.memLp_x_coord i a) (hS.memLp_x_coord j b)) hFLp) 1 (by simp))
  have hpt : (fun ω ↦ (S.θ i ω ⬝ᵥ S.x i ω) * (S.θ j ω ⬝ᵥ S.x j ω) * F (xFam S ω)) =
      fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, (S.θ i ω a * S.θ j ω b) *
        (S.x i ω a * S.x j ω b * F (xFam S ω)) := by
    ext ω; rw [dotProduct, dotProduct]; conv_lhs => arg 1; rw [Finset.sum_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  simp_rw [integral_finsetSum _ fun b _ ↦ hint _ b]
  have hfact : ∀ a b : Fin d,
      ∫ ω, (S.θ i ω a * S.θ j ω b) * (S.x i ω a * S.x j ω b * F (xFam S ω)) ∂S.μ =
        (if a = b then S.taskCorrFull i j else 0) *
          ∫ ω, S.x i ω a * S.x j ω b * F (xFam S ω) ∂S.μ := fun a b ↦ by
    have hind := hS.indepFun_comp_θ_x (f := fun θf ↦ (θf i).ofLp a * (θf j).ofLp b)
      (g := fun xf ↦ (xf i).ofLp a * (xf j).ofLp b * F xf) (by fun_prop) (by fun_prop)
    have hθab := memLp_real_mul_of_forall (hS.correlatedTask.memLp_θ_coord i a)
      (hS.correlatedTask.memLp_θ_coord j b) 1 (by simp)
    have hxab := memLp_real_mul_of_forall
      (memLp_real_mul_of_forall (hS.memLp_x_coord i a) (hS.memLp_x_coord j b)) hFLp 1 (by simp)
    change ∫ ω, (fun θf ↦ (θf i).ofLp a * (θf j).ofLp b) (θFam S ω) *
        (fun xf ↦ (xf i).ofLp a * (xf j).ofLp b * F xf) (xFam S ω) ∂S.μ = _
    rw [hind.integral_fun_mul_eq_mul_integral hθab.aestronglyMeasurable hxab.aestronglyMeasurable]
    change (∫ ω, S.θ i ω a * S.θ j ω b ∂S.μ) *
        (∫ ω, S.x i ω a * S.x j ω b * F (xFam S ω) ∂S.μ) = _
    rw [hS.correlatedTask.θ_crossCov i j a b]
  simp_rw [hfact]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]; congr 1
  rw [← integral_finsetSum _ fun a _ ↦
    integrable_mul3 (hS.memLp_x_coord i a) (hS.memLp_x_coord j a) hFLp]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [dotProduct, Finset.sum_mul])

private lemma integral_label_mul_label_mul (hS : IsMultitaskLaw S) (i j : Fin (n + 1))
    {F : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → ℝ} (hFm : Measurable F)
    (hFLp : ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun a ↦ F (xFam S a)) p S.μ) :
    ∫ a, S.label i a * S.label j a * F (xFam S a) ∂S.μ =
      S.taskCorrFull i j * ∫ a, (S.x i a ⬝ᵥ S.x j a) * F (xFam S a) ∂S.μ +
      if i = j then (∫ a, F (xFam S a) ∂S.μ) * S.noiseStd ^ 2 else 0 := by
  let sigI : Ω → ℝ := fun a ↦ S.θ i a ⬝ᵥ S.x i a
  let sigJ : Ω → ℝ := fun a ↦ S.θ j a ⬝ᵥ S.x j a
  let Fx : Ω → ℝ := fun a ↦ F (xFam S a)
  have hsigI := hS.memLp_dotProduct_θ_x i; have hsigJ := hS.memLp_dotProduct_θ_x j
  have h1 := integrable_mul3 hsigI hsigJ hFLp; have h2 := integrable_mul3 hsigI hFLp (hS.memLp_ξ j)
  have h3 := integrable_mul3 hsigJ hFLp (hS.memLp_ξ i)
  have h4 : Integrable (fun a ↦ Fx a * (S.ξ i a * S.ξ j a)) S.μ := memLp_one_iff_integrable.1
    (memLp_real_mul_of_forall hFLp (memLp_real_mul_of_forall (hS.memLp_ξ i) (hS.memLp_ξ j))
      1 (by simp))
  have h12 : Integrable (fun a ↦ sigI a * sigJ a * Fx a + (sigI a * Fx a) * S.ξ j a) S.μ :=
    h1.add h2
  have h123 : Integrable (fun a ↦
      sigI a * sigJ a * Fx a + (sigI a * Fx a) * S.ξ j a + (sigJ a * Fx a) * S.ξ i a) S.μ :=
    h12.add h3
  have hpt : (fun a ↦ S.label i a * S.label j a * Fx a) = fun a ↦ (sigI a * sigJ a * Fx a +
      (sigI a * Fx a) * S.ξ j a + (sigJ a * Fx a) * S.ξ i a) + Fx a * (S.ξ i a * S.ξ j a) := by
    ext a; simp only [MultitaskSpace.label_def, sigI, sigJ, Fx]; ring
  rw [show (fun a ↦ S.label i a * S.label j a * F (xFam S a)) =
      fun a ↦ S.label i a * S.label j a * Fx a from rfl, hpt,
    integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  have hz2 := hS.integral_θx_mul_ξ_eq_zero (f := fun p ↦ ((p.1 i).ofLp ⬝ᵥ (p.2 i).ofLp) * F p.2)
    (by fun_prop) (memLp_real_mul_of_forall hsigI hFLp 1 (by simp)) j
  have hz3 := hS.integral_θx_mul_ξ_eq_zero (f := fun p ↦ ((p.1 j).ofLp ⬝ᵥ (p.2 j).ofLp) * F p.2)
    (by fun_prop) (memLp_real_mul_of_forall hsigJ hFLp 1 (by simp)) i
  have hnoise := hS.integral_θx_mul_ξ_mul_ξ (f := fun p ↦ F p.2)
    (hFm.comp measurable_snd) (hFLp 1 (by simp)) i j
  have hsig := hS.integral_dotProduct_θ_mul_dotProduct_θ_mul i j hFm hFLp
  change ∫ a, sigI a * sigJ a * Fx a ∂S.μ + _ + _ + _ = _
  rw [show ∫ a, (sigI a * Fx a) * S.ξ j a ∂S.μ = 0 from hz2,
    show ∫ a, (sigJ a * Fx a) * S.ξ i a ∂S.μ = 0 from hz3, add_zero, add_zero,
    show ∫ a, Fx a * (S.ξ i a * S.ξ j a) ∂S.μ =
      if i = j then (∫ a, Fx a ∂S.μ) * S.noiseStd ^ 2 else 0 from hnoise,
    show ∫ a, sigI a * sigJ a * Fx a ∂S.μ =
      S.taskCorrFull i j * ∫ a, (S.x i a ⬝ᵥ S.x j a) * Fx a ∂S.μ from hsig]

end IsMultitaskLaw

/-! ### WPGD Population Risk and Closed-Form Expansion -/

/-- Sample-wise WPGD population risk `E[(y - xᵀ P Xᵀ (ω ⊙ y))²]`. -/
def wpgdRisk {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : ℝ :=
  ∫ a, (S.queryLabel a -
    S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ^ 2 ∂S.μ

/-- Defining formula for `wpgdRisk`. -/
theorem wpgdRisk_def {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRisk S P ω = ∫ a, (S.queryLabel a -
      S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ^ 2 ∂S.μ := rfl

/-- Closed-form polynomial risk function `wpgdRiskPoly` (`app:loss`). -/
def wpgdRiskPoly {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) : ℝ :=
  (covX.trace + σ ^ 2) - 2 * (covX * covX * P).trace * (ω ⬝ᵥ r) +
    (covX.trace + σ ^ 2) * (ω ⬝ᵥ ω) * (covX * Pᵀ * covX * P).trace +
    (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) * (covX * covX * Pᵀ * covX * P).trace

/-- Defining formula for `wpgdRiskPoly`. -/
theorem wpgdRiskPoly_def {n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (σ : ℝ)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRiskPoly covX R r σ P ω =
      (covX.trace + σ ^ 2) - 2 * (covX * covX * P).trace * (ω ⬝ᵥ r) +
        (covX.trace + σ ^ 2) * (ω ⬝ᵥ ω) * (covX * Pᵀ * covX * P).trace +
        (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) * (covX * covX * Pᵀ * covX * P).trace := rfl

private lemma query_mulVec_featureMatrix_transpose {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) (a : Ω) :
    S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a))) =
      ∑ i : Fin n, ω i * S.label i.castSucc a *
        (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) := by
  symm
  calc
    ∑ i : Fin n, ω i * S.label i.castSucc a * (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a))
      = ∑ i : Fin n, ∑ b : Fin d, ∑ k : Fin d,
          ω i * S.label i.castSucc a * (S.x (Fin.last n) a b * (P b k * S.x i.castSucc a k)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [dotProduct, Matrix.mulVec, MultitaskSpace.queryFeature_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; simp_rw [Finset.mul_sum]
    _ = ∑ b : Fin d, ∑ k : Fin d, ∑ i : Fin n,
          S.x (Fin.last n) a b * (P b k * (S.x i.castSucc a k * (ω i * S.label i.castSucc a))) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          by ring
    _ = S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
          MultitaskSpace.featureMatrix_apply, Pi.mul_apply, MultitaskSpace.labelVec_apply,
          MultitaskSpace.queryFeature_apply, ← Finset.mul_sum]

namespace IsMultitaskLaw

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {S : MultitaskSpace n d Ω}

/-- The query label belongs to `Lp` for every finite `p`. -/
theorem memLp_queryLabel (hS : IsMultitaskLaw S) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp S.queryLabel p S.μ := hS.memLp_label (Fin.last n) p hp

/-- The WPGD predictor `xᵀ P Xᵀ (ω ⊙ y)` belongs to `Lp` for every finite `p`. -/
theorem memLp_wpgdPred (hS : IsMultitaskLaw S) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun a ↦ S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a))))
      p S.μ := by
  rw [show (fun a ↦ S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) =
      fun a ↦ ∑ i : Fin n, ω i * S.label i.castSucc a *
        (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) from
    funext fun a ↦ query_mulVec_featureMatrix_transpose S P ω a]
  exact memLp_real_sum_of_forall Finset.univ (fun i _ ↦ memLp_real_mul_of_forall
    (fun q hq ↦ (hS.memLp_label i.castSucc q hq).const_mul (ω i)) (hS.memLp_query_mul_x P i)) p hp

/-- Integrability of the squared WPGD prediction error `(y - xᵀ P Xᵀ (ω ⊙ y))²`. -/
theorem integrable_wpgdLoss (hS : IsMultitaskLaw S) (P : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin n → ℝ) :
    Integrable (fun a ↦ (S.queryLabel a -
      S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ^ 2) S.μ := by
  have hdiff : MemLp (fun a ↦ S.queryLabel a -
      S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) 2 S.μ :=
    (hS.memLp_queryLabel 2 (by simp)).sub (hS.memLp_wpgdPred P ω 2 (by simp))
  simpa only [sq] using integrable_of_memLp_two_mul hdiff hdiff

private lemma integral_queryLabel_sq (hS : IsMultitaskLaw S) :
    ∫ a, S.queryLabel a ^ 2 ∂S.μ = S.covX.trace + S.noiseStd ^ 2 := by
  have := hS.correlatedTask.isProbabilityMeasure
  have h := hS.integral_label_mul_label_mul (Fin.last n) (Fin.last n)
    (F := fun _ ↦ 1) measurable_const (fun _ _ ↦ memLp_const 1)
  have hint (c : Fin d) := integrable_of_memLp_two_mul
    (hS.memLp_x_coord (Fin.last n) c 2 (by simp)) (hS.memLp_x_coord (Fin.last n) c 2 (by simp))
  have hdot : ∫ a, (S.x (Fin.last n) a ⬝ᵥ S.x (Fin.last n) a) * 1 ∂S.μ = S.covX.trace := by
    rw [show (fun a ↦ (S.x (Fin.last n) a ⬝ᵥ S.x (Fin.last n) a) * 1) =
        fun a ↦ ∑ c : Fin d, S.x (Fin.last n) a c * S.x (Fin.last n) a c by
      ext a; simp [dotProduct], integral_finsetSum _ fun c _ ↦ hint c]
    simp_rw [integral_coord_mul_of_hasLaw_multivariateGaussian (hS.x_law (Fin.last n))
      hS.covX_posDef.posSemidef]; rfl
  rw [hdot] at h
  simp only [↓reduceIte, integral_const, probReal_univ, smul_eq_mul, mul_one,
    hS.correlatedTask.taskCorrFull_diag (Fin.last n), one_mul] at h
  simpa [MultitaskSpace.queryLabel_def, sq] using h

private lemma integral_queryLabel_mul_pred (hS : IsMultitaskLaw S)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    ∫ a, S.queryLabel a *
        (S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ∂S.μ =
      (S.covX * S.covX * P).trace * (ω ⬝ᵥ S.taskCorrVec) := by
  have hterm : ∀ i : Fin n, ∫ a, S.label (Fin.last n) a * S.label i.castSucc a *
      (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) ∂S.μ =
      S.taskCorrVec i * (S.covX * S.covX * P).trace := fun i ↦ by
    have h := hS.integral_label_mul_label_mul (Fin.last n) i.castSucc
      (F := fun xf ↦ (xf (Fin.last n)).ofLp ⬝ᵥ (P *ᵥ (xf i.castSucc).ofLp))
      (by fun_prop) (hS.memLp_query_mul_x P i)
    dsimp only [xFam] at h; simp only [(Fin.castSucc_lt_last i).ne', ↓reduceIte, add_zero] at h
    rw [hS.integral_x_dot_mul_quad_pair_ne (Fin.castSucc_lt_last i).ne' P,
      hS.correlatedTask.taskCorrFull_isSymm.apply i.castSucc (Fin.last n)] at h
    exact h
  have hint (i : Fin n) := (integrable_mul3 (hS.memLp_label (Fin.last n))
    (hS.memLp_label i.castSucc) (hS.memLp_query_mul_x P i)).const_mul (ω i)
  have hpt : (fun a ↦ S.queryLabel a *
        (S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a))))) =
      fun a ↦ ∑ i : Fin n, ω i * (S.label (Fin.last n) a * S.label i.castSucc a *
        (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a))) := by
    ext a; rw [query_mulVec_featureMatrix_transpose, MultitaskSpace.queryLabel_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [integral_const_mul, hterm, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integral_x_dot_mul_x_quad_last (hS : IsMultitaskLaw S)
    (P : Matrix (Fin d) (Fin d) ℝ) (i j : Fin n) :
    ∫ a, (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x j.castSucc a)) ∂S.μ =
      ∫ a, (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
        (S.x i.castSucc a ⬝ᵥ ((Pᵀ * S.covX * P) *ᵥ S.x j.castSucc a)) ∂S.μ := by
  have hind := hS.indepFun_x_last_pair i j
  have hdot_x := memLp_real_sum_of_forall Finset.univ fun k _ ↦
    memLp_real_mul_of_forall (hS.memLp_x_coord i.castSucc k) (hS.memLp_x_coord j.castSucc k)
  have hPi (c : Fin d) := memLp_real_sum_of_forall Finset.univ fun k _ p hp ↦
    (hS.memLp_x_coord i.castSucc k p hp).const_mul (P c k)
  have hPj (e : Fin d) := memLp_real_sum_of_forall Finset.univ fun k _ p hp ↦
    (hS.memLp_x_coord j.castSucc k p hp).const_mul (P e k)
  have hxy (c e : Fin d) := integrable_mul3 hdot_x (hPi c) (hPj e)
  have hint (c e : Fin d) : Integrable (fun a ↦ (S.x (Fin.last n) a c * S.x (Fin.last n) a e) *
      ((S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) * (P *ᵥ S.x i.castSucc a) c *
        (P *ᵥ S.x j.castSucc a) e)) S.μ := memLp_one_iff_integrable.1 (memLp_real_mul_of_forall
    (memLp_real_mul_of_forall (hS.memLp_x_coord (Fin.last n) c) (hS.memLp_x_coord (Fin.last n) e))
    (memLp_real_mul_of_forall (memLp_real_mul_of_forall hdot_x (hPi c)) (hPj e)) 1 (by simp))
  have hpt : (fun a ↦ (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x j.castSucc a))) =
      fun a ↦ ∑ c : Fin d, ∑ e : Fin d, (S.x (Fin.last n) a c * S.x (Fin.last n) a e) *
        ((S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) * (P *ᵥ S.x i.castSucc a) c *
          (P *ᵥ S.x j.castSucc a) e) := by
    ext a; simp only [dotProduct]; conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint c e]
  simp_rw [integral_finsetSum _ fun e _ ↦ hint _ e]
  have hfact (c e : Fin d) : ∫ a, (S.x (Fin.last n) a c * S.x (Fin.last n) a e) *
        ((S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) * (P *ᵥ S.x i.castSucc a) c *
          (P *ᵥ S.x j.castSucc a) e) ∂S.μ = S.covX c e *
        ∫ a, (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) * (P *ᵥ S.x i.castSucc a) c *
          (P *ᵥ S.x j.castSucc a) e ∂S.μ := by
    let fL : (Fin d → ℝ) → ℝ := fun v ↦ v c * v e
    let fR : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun u ↦ (u.1 ⬝ᵥ u.2) * (P *ᵥ u.1) c * (P *ᵥ u.2) e
    have hind_ce := hind.comp (by fun_prop : Measurable fL) (by fun_prop : Measurable fR)
    have hl := memLp_real_mul_of_forall (hS.memLp_x_coord (Fin.last n) c)
      (hS.memLp_x_coord (Fin.last n) e) 1 (by simp)
    change ∫ a, (fL ∘ fun ω ↦ S.x (Fin.last n) ω) a *
        (fR ∘ fun ω ↦ (S.x i.castSucc ω, S.x j.castSucc ω)) a ∂S.μ = _
    rw [hind_ce.integral_fun_mul_eq_mul_integral hl.aestronglyMeasurable
      (memLp_one_iff_integrable.2 (hxy c e)).aestronglyMeasurable]
    simp only [Function.comp_def, fL, fR]
    rw [integral_coord_mul_of_hasLaw_multivariateGaussian (hS.x_law (Fin.last n))
      hS.covX_posDef.posSemidef]
  have hinner (c : Fin d) : ∑ e : Fin d, ∫ a, S.covX c e * ((S.x i.castSucc a ⬝ᵥ
      S.x j.castSucc a) * (P *ᵥ S.x i.castSucc a) c * (P *ᵥ S.x j.castSucc a) e) ∂S.μ =
      ∫ a, ∑ e : Fin d, S.covX c e * ((S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
        (P *ᵥ S.x i.castSucc a) c * (P *ᵥ S.x j.castSucc a) e) ∂S.μ :=
    (integral_finsetSum _ fun e _ ↦ (hxy c e).const_mul _).symm
  have hsum_int (c : Fin d) : Integrable (fun a ↦ ∑ e, S.covX c e * ((S.x i.castSucc a ⬝ᵥ
      S.x j.castSucc a) * (P *ᵥ S.x i.castSucc a) c * (P *ᵥ S.x j.castSucc a) e)) S.μ :=
    integrable_finsetSum _ fun e _ ↦ (hxy c e).const_mul _
  simp_rw [hfact, ← integral_const_mul, hinner]
  rw [← integral_finsetSum _ fun c _ ↦ hsum_int c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  have hquad_id (u v : Fin d → ℝ) :
      ∑ c, ∑ e, S.covX c e * (u c * v e) = u ⬝ᵥ (S.covX *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  calc
    ∑ c, ∑ e, S.covX c e * ((S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
        (P *ᵥ S.x i.castSucc a) c * (P *ᵥ S.x j.castSucc a) e)
      = (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
          ((P *ᵥ S.x i.castSucc a) ⬝ᵥ (S.covX *ᵥ (P *ᵥ S.x j.castSucc a))) := by
        rw [← hquad_id, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring
    _ = (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
          (S.x i.castSucc a ⬝ᵥ ((Pᵀ * S.covX * P) *ᵥ S.x j.castSucc a)) := by
        congr 1; symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose Pᵀ, Matrix.transpose_transpose]

private lemma integral_qPx_sq (hS : IsMultitaskLaw S) (P : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) :
    ∫ a, (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) ^ 2 ∂S.μ =
      (S.covX * Pᵀ * S.covX * P).trace := by
  have hint : ∀ a b c e : Fin d, Integrable (fun ω ↦ P a b * P c e *
      ((S.x (Fin.last n) ω a * S.x (Fin.last n) ω c) *
        (S.x i.castSucc ω b * S.x i.castSucc ω e))) S.μ := fun a b c e ↦
    ((integrable_mul4 (hS.memLp_x_coord (Fin.last n) a) (hS.memLp_x_coord (Fin.last n) c)
      (hS.memLp_x_coord i.castSucc b) (hS.memLp_x_coord i.castSucc e)).congr
      (Filter.Eventually.of_forall fun ω ↦ by ring)).const_mul _
  have hpt : (fun ω ↦ (S.x (Fin.last n) ω ⬝ᵥ (P *ᵥ S.x i.castSucc ω)) ^ 2) =
      fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        P a b * P c e * ((S.x (Fin.last n) ω a * S.x (Fin.last n) ω c) *
          (S.x i.castSucc ω b * S.x i.castSucc ω e)) := by
    ext ω; simp only [sq, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hint a b c e]
  simp_rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun e _ ↦ hint _ b c e, integral_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun e _ ↦ hint _ _ c e, integral_finsetSum _ fun e _ ↦ hint _ _ _ e,
    integral_const_mul, hS.integral_x_pair_prod (Fin.castSucc_lt_last i).ne']
  have hsym := hS.covX_posDef.posSemidef.isHermitian.isSymm
  rw [show (S.covX * Pᵀ * S.covX * P).trace = (P * S.covX * Pᵀ * S.covX).trace by
    rw [Matrix.trace_mul_comm (S.covX * Pᵀ * S.covX) P]; simp only [Matrix.mul_assoc]]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    rw [hsym.apply c a]; ring

private lemma integral_pred_term (hS : IsMultitaskLaw S) (P : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin n) :
    ∫ a, S.label i.castSucc a * S.label j.castSucc a *
        (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
        (S.queryFeature a ⬝ᵥ (P *ᵥ S.x j.castSucc a)) ∂S.μ =
      (if i = j then S.covX.trace * (S.covX * Pᵀ * S.covX * P).trace +
          S.noiseStd ^ 2 * (S.covX * Pᵀ * S.covX * P).trace +
          (S.covX * S.covX * Pᵀ * S.covX * P).trace
        else 0) +
      S.taskCorrMat i j * (S.covX * S.covX * Pᵀ * S.covX * P).trace := by
  have hqPij := memLp_real_mul_of_forall (hS.memLp_query_mul_x P i) (hS.memLp_query_mul_x P j)
  have h := hS.integral_label_mul_label_mul i.castSucc j.castSucc
    (F := fun xf ↦ ((xf (Fin.last n)).ofLp ⬝ᵥ (P *ᵥ (xf i.castSucc).ofLp)) *
      ((xf (Fin.last n)).ofLp ⬝ᵥ (P *ᵥ (xf j.castSucc).ofLp))) (by fun_prop) hqPij
  dsimp only [xFam] at h
  have hsig_val : ∫ a, (S.x i.castSucc a ⬝ᵥ S.x j.castSucc a) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x j.castSucc a)) ∂S.μ =
      (if i = j then S.covX.trace * (S.covX * Pᵀ * S.covX * P).trace +
          (S.covX * S.covX * Pᵀ * S.covX * P).trace else 0) +
        (S.covX * S.covX * Pᵀ * S.covX * P).trace := by
    rw [hS.integral_x_dot_mul_x_quad_last P i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.mul_assoc]
      have hquad := integral_quad_mul_quad_gaussian (hS.x_law i.castSucc)
        hS.covX_posDef.posSemidef (1 : Matrix (Fin d) (Fin d) ℝ) (Pᵀ * S.covX * P)
      simp only [one_mulVec, one_mul, transpose_one, Matrix.mul_assoc] at hquad
      have htr : (Pᵀ * (S.covX * (P * S.covX))).trace = (S.covX * (Pᵀ * (S.covX * P))).trace := by
        rw [← Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc (Pᵀ * S.covX) P,
          Matrix.trace_mul_comm (Pᵀ * S.covX * P) S.covX, Matrix.mul_assoc]
      rw [hquad, htr]
    · simp only [hij, ↓reduceIte, zero_add]
      simpa [Matrix.mul_assoc] using
        hS.integral_x_dot_mul_quad_pair_ne (fun h ↦ hij (Fin.castSucc_inj.1 h)) (Pᵀ * S.covX * P)
  have hnoise : (if i.castSucc = j.castSucc then (∫ a,
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
        (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x j.castSucc a)) ∂S.μ) * S.noiseStd ^ 2 else 0) =
      if i = j then S.noiseStd ^ 2 * (S.covX * Pᵀ * S.covX * P).trace else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [show (fun a ↦ (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
            (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a))) =
          fun a ↦ (S.x (Fin.last n) a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) ^ 2 by ext a; ring,
        hS.integral_qPx_sq P i, mul_comm]
    · simp [hij, Fin.castSucc_inj]
  dsimp only [MultitaskSpace.queryFeature_def]; simp_rw [← mul_assoc] at h; rw [h, hsig_val, hnoise]
  by_cases hij : i = j
  · subst hij; simp [hS.correlatedTask.taskCorrFull_diag i.castSucc]; ring
  · simp [hij]

private lemma integral_pred_sq (hS : IsMultitaskLaw S) (P : Matrix (Fin d) (Fin d) ℝ)
    (ω : Fin n → ℝ) :
    ∫ a, (S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ^ 2 ∂S.μ =
      (S.covX.trace + S.noiseStd ^ 2) * (ω ⬝ᵥ ω) * (S.covX * Pᵀ * S.covX * P).trace +
        (ω ⬝ᵥ ω + ω ⬝ᵥ (S.taskCorrMat *ᵥ ω)) * (S.covX * S.covX * Pᵀ * S.covX * P).trace := by
  have hint (i j : Fin n) := (integrable_mul4 (hS.memLp_label i.castSucc)
    (hS.memLp_label j.castSucc) (hS.memLp_query_mul_x P i)
    (hS.memLp_query_mul_x P j)).const_mul (ω i * ω j)
  have hpt : (fun a ↦ (S.queryFeature a ⬝ᵥ
        (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ^ 2) =
      fun a ↦ ∑ i : Fin n, ∑ j : Fin n, ω i * ω j *
        (S.label i.castSucc a * S.label j.castSucc a *
          (S.queryFeature a ⬝ᵥ (P *ᵥ S.x i.castSucc a)) *
          (S.queryFeature a ⬝ᵥ (P *ᵥ S.x j.castSucc a))) := by
    ext a; rw [query_mulVec_featureMatrix_transpose, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul, hS.integral_pred_term P]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have hdiag (c : ℝ) : ∑ i : Fin n, ω i * ω i * c = (ω ⬝ᵥ ω) * c := by rw [← Finset.sum_mul]; rfl
  have hoff : ∑ i : Fin n, ∑ j : Fin n,
      ω i * ω j * (S.taskCorrMat i j * (S.covX * S.covX * Pᵀ * S.covX * P).trace) =
      (ω ⬝ᵥ (S.taskCorrMat *ᵥ ω)) * (S.covX * S.covX * Pᵀ * S.covX * P).trace := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiag, hdiag, hdiag, hoff]; ring

end IsMultitaskLaw

/-- Exact closed-form population risk expansion (`app:loss` in `supp/supp_wpgd_unique.tex`):
under `IsMultitaskLaw S`, for every preconditioner `P` and gating weight vector `ω`,
`wpgdRisk S P ω = wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω`. -/
theorem wpgdRisk_eq_wpgdRiskPoly {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : MultitaskSpace n d Ω} (hS : IsMultitaskLaw S)
    (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRisk S P ω = wpgdRiskPoly S.covX S.taskCorrMat S.taskCorrVec S.noiseStd P ω := by
  let yQ : Ω → ℝ := S.queryLabel
  let pred : Ω → ℝ := fun a ↦
    S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))
  have hyQ2 : Integrable (fun a ↦ yQ a ^ 2) S.μ := by
    simp_rw [sq]; exact integrable_of_memLp_two_mul
      (hS.memLp_queryLabel 2 (by simp)) (hS.memLp_queryLabel 2 (by simp))
  have hcross2 : Integrable (fun a ↦ 2 * (yQ a * pred a)) S.μ :=
    (integrable_of_memLp_two_mul (hS.memLp_queryLabel 2 (by simp))
      (hS.memLp_wpgdPred P ω 2 (by simp))).const_mul 2
  have hpred2 : Integrable (fun a ↦ pred a ^ 2) S.μ := by
    simp_rw [sq]; exact integrable_of_memLp_two_mul
      (hS.memLp_wpgdPred P ω 2 (by simp)) (hS.memLp_wpgdPred P ω 2 (by simp))
  have hsub : Integrable (fun a ↦ yQ a ^ 2 - 2 * (yQ a * pred a)) S.μ := hyQ2.sub hcross2
  rw [wpgdRisk_def]
  have hpt : (fun a ↦ (yQ a - pred a) ^ 2) =
      fun a ↦ (yQ a ^ 2 - 2 * (yQ a * pred a)) + pred a ^ 2 := by ext a; ring
  change ∫ a, (yQ a - pred a) ^ 2 ∂S.μ = _
  rw [hpt, integral_add hsub hpred2, integral_sub hyQ2 hcross2, integral_const_mul]
  change (∫ a, S.queryLabel a ^ 2 ∂S.μ) - 2 * (∫ a, S.queryLabel a * (S.queryFeature a ⬝ᵥ
    (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ∂S.μ) +
    (∫ a, (S.queryFeature a ⬝ᵥ (P *ᵥ ((S.featureMatrix a)ᵀ *ᵥ (ω * S.labelVec a)))) ^ 2 ∂S.μ) = _
  rw [hS.integral_queryLabel_sq, hS.integral_queryLabel_mul_pred P ω, hS.integral_pred_sq P ω,
    wpgdRiskPoly_def]; ring

/-! ### Transformed Coordinate Identities (`eqn:pt`) -/

section TransformedCoordinates

private lemma cfc_sqrt_isSymm {d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt covX)ᵀ = CFC.sqrt covX := (CFC.sqrt_nonneg covX).posSemidef.isHermitian.isSymm.eq

private lemma cfc_sqrt_comm_self {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) : CFC.sqrt covX * covX = covX * CFC.sqrt covX := by
  have hsqrt := CFC.sqrt_mul_sqrt_self covX hcov.nonneg
  conv_lhs => arg 2; rw [← hsqrt]
  rw [← Matrix.mul_assoc, hsqrt]

/-- Trace identity `tr(covX^2 P) = tr(covX P̃)` where `P̃ = √covX P √covX`. -/
theorem trace_mul_mul_cfcSqrt_conj {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (P : Matrix (Fin d) (Fin d) ℝ) :
    (covX * covX * P).trace = (covX * (CFC.sqrt covX * P * CFC.sqrt covX)).trace := by
  have hsqrt := CFC.sqrt_mul_sqrt_self covX hcov.nonneg
  symm; calc
    (covX * (CFC.sqrt covX * P * CFC.sqrt covX)).trace
      = (CFC.sqrt covX * (covX * (CFC.sqrt covX * P))).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (covX * CFC.sqrt covX * P) _
    _ = (covX * covX * P).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt covX) covX, cfc_sqrt_comm_self hcov,
          Matrix.mul_assoc covX, ← Matrix.mul_assoc (CFC.sqrt covX) (CFC.sqrt covX), hsqrt,
          ← Matrix.mul_assoc]

/-- Trace identity `tr(covX Pᵀ covX P) = tr(P̃ᵀ P̃)` where `P̃ = √covX P √covX`. -/
theorem trace_mul_transpose_mul_cfcSqrt_conj {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (P : Matrix (Fin d) (Fin d) ℝ) :
    (covX * Pᵀ * covX * P).trace =
      ((CFC.sqrt covX * P * CFC.sqrt covX)ᵀ * (CFC.sqrt covX * P * CFC.sqrt covX)).trace := by
  have hsqrt := CFC.sqrt_mul_sqrt_self covX hcov.nonneg
  symm; calc
    ((CFC.sqrt covX * P * CFC.sqrt covX)ᵀ * (CFC.sqrt covX * P * CFC.sqrt covX)).trace
      = ((CFC.sqrt covX * Pᵀ * covX * P) * CFC.sqrt covX).trace := by
        simp only [Matrix.transpose_mul, cfc_sqrt_isSymm covX, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt covX) (CFC.sqrt covX) (P * CFC.sqrt covX), hsqrt]
    _ = (covX * Pᵀ * covX * P).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (CFC.sqrt covX) (CFC.sqrt covX), hsqrt]

/-- Trace identity `tr(covX^2 Pᵀ covX P) = tr(covX P̃ᵀ P̃)` where `P̃ = √covX P √covX`. -/
theorem trace_mul_mul_transpose_mul_cfcSqrt_conj {d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (P : Matrix (Fin d) (Fin d) ℝ) :
    (covX * covX * Pᵀ * covX * P).trace =
      (covX * (CFC.sqrt covX * P * CFC.sqrt covX)ᵀ *
        (CFC.sqrt covX * P * CFC.sqrt covX)).trace := by
  have hsqrt := CFC.sqrt_mul_sqrt_self covX hcov.nonneg
  symm; calc
    (covX * (CFC.sqrt covX * P * CFC.sqrt covX)ᵀ * (CFC.sqrt covX * P * CFC.sqrt covX)).trace
      = ((covX * CFC.sqrt covX * Pᵀ * covX * P) * CFC.sqrt covX).trace := by
        simp only [Matrix.transpose_mul, cfc_sqrt_isSymm covX, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt covX) (CFC.sqrt covX) (P * CFC.sqrt covX), hsqrt]
    _ = (covX * covX * Pᵀ * covX * P).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (CFC.sqrt covX) covX, cfc_sqrt_comm_self hcov,
          Matrix.mul_assoc covX, ← Matrix.mul_assoc (CFC.sqrt covX) (CFC.sqrt covX), hsqrt,
          ← Matrix.mul_assoc]

/-- Transformed-coordinate expression for `wpgdRiskPoly` in terms of `P̃ = √covX P √covX`. -/
theorem wpgdRiskPoly_eq_tilde {n d : ℕ} {covX : Matrix (Fin d) (Fin d) ℝ}
    (hcov : covX.PosSemidef) (R : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (σ : ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (ω : Fin n → ℝ) :
    wpgdRiskPoly covX R r σ P ω =
      let Ptilde := CFC.sqrt covX * P * CFC.sqrt covX
      (covX.trace + σ ^ 2) - 2 * (covX * Ptilde).trace * (ω ⬝ᵥ r) +
        (covX.trace + σ ^ 2) * (ω ⬝ᵥ ω) * (Ptildeᵀ * Ptilde).trace +
        (ω ⬝ᵥ ω + ω ⬝ᵥ (R *ᵥ ω)) * (covX * Ptildeᵀ * Ptilde).trace := by
  dsimp only; rw [wpgdRiskPoly_def, trace_mul_mul_cfcSqrt_conj hcov P,
    trace_mul_transpose_mul_cfcSqrt_conj hcov P, trace_mul_mul_transpose_mul_cfcSqrt_conj hcov P]

end TransformedCoordinates

/-! ### Counterexample: Bare Joint Gaussianity Does Not Imply Residual Independence -/

section Counterexample

/-- Explicit `n = 1, d = 2` space whose two tasks `(θ_0, θ_1)` are jointly Gaussian with
`stdGaussian` marginals and `r_{01} = 0`, yet `θ_0 - r_{01} θ_1` is not independent of `θ_1`. -/
def counterexampleSpace : MultitaskSpace 1 2 (EuclideanSpace ℝ (Fin 2)) where
  μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
  θ := fun i z j ↦ if i = 0 then z j else z (Equiv.swap 0 1 j)
  x := 0; ξ := 0; covX := 1; noiseStd := 0; taskCorrFull := 1

/-- `counterexampleSpace` has a probability measure. -/
theorem counterexampleSpace_isProbabilityMeasure : IsProbabilityMeasure counterexampleSpace.μ :=
  inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin 2))))

/-- `counterexampleSpace` has jointly Gaussian `(θ_0, θ_1)`. -/
theorem counterexampleSpace_θ_joint :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ counterexampleSpace.θ p.1 ω p.2))
      counterexampleSpace.μ := by
  let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun p : Fin 2 × Fin 2 ↦ counterexampleSpace.θ p.1 z p.2)
      map_add' := fun u v ↦ by ext ⟨i, j⟩; fin_cases i <;> simp [counterexampleSpace]
      map_smul' := fun c u ↦ by ext ⟨i, j⟩; fin_cases i <;> simp [counterexampleSpace] }
  have hgauss : HasGaussianLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := IsGaussian.hasGaussianLaw_id
  simpa [Llin, counterexampleSpace] using hgauss.map Llin.toContinuousLinearMap

/-- Both marginal tasks of `counterexampleSpace` follow `stdGaussian`. -/
theorem counterexampleSpace_θ_std (i : Fin 2) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (counterexampleSpace.θ i ω))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) counterexampleSpace.μ := by
  fin_cases i
  · change HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (counterexampleSpace.θ 0 ω))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (stdGaussian (EuclideanSpace ℝ (Fin 2)))
    rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (counterexampleSpace.θ 0 ω)) = id
      by ext z j; simp [counterexampleSpace]]; exact HasLaw.id
  · let sw := Equiv.swap (0 : Fin 2) 1
    let f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun z ↦ WithLp.toLp 2 (fun j ↦ z (sw j))
        invFun := fun z ↦ WithLp.toLp 2 (fun j ↦ z (sw j))
        map_add' := fun u v ↦ by ext j; simp, map_smul' := fun c u ↦ by ext j; simp
        left_inv := fun z ↦ by ext j; simp [sw], right_inv := fun z ↦ by ext j; simp [sw]
        norm_map' := fun z ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
            EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          exact Fintype.sum_equiv sw _ _ fun _ ↦ rfl }
    change HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (counterexampleSpace.θ 1 ω))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (stdGaussian (EuclideanSpace ℝ (Fin 2)))
    rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (counterexampleSpace.θ 1 ω)) = ⇑f
      by ext z j; simp [counterexampleSpace, f, sw]]
    exact ⟨f.continuous.measurable.aemeasurable, stdGaussian_map f⟩

private lemma fin2_forall {P : Fin 2 → Fin 2 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0) (h11 : P 1 1) (i j : Fin 2) : P i j := by
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

/-- The correlation matrix `counterexampleSpace.taskCorrFull` agrees with `(∫ θ_i · θ_j) / 2`
for all `i, j`. -/
theorem counterexampleSpace_taskCorrFull_eq (i j : Fin 2) :
    counterexampleSpace.taskCorrFull i j =
      (∫ ω, counterexampleSpace.θ i ω ⬝ᵥ counterexampleSpace.θ j ω ∂counterexampleSpace.μ) / 2 := by
  let μ0 := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hcov (a b : Fin 2) : ∫ z : EuclideanSpace ℝ (Fin 2), z a * z b ∂μ0 =
      if a = b then 1 else 0 := integral_coord_mul_of_hasLaw_stdGaussian
    (X := fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp) HasLaw.id a b
  have hint : ∀ a : Fin 2, Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z a * z a) μ0 :=
    fun a ↦ (IsGaussian.memLp_dual μ0 (EuclideanSpace.proj a) 2 (by simp)).integrable_mul
      (IsGaussian.memLp_dual μ0 (EuclideanSpace.proj a) 2 (by simp))
  have h01 : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 + z 1 * z 0 ∂μ0 = 0 := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1 + z 1 * z 0) =
      fun z ↦ 2 * (z 0 * z 1) by ext z; ring, integral_const_mul, hcov 0 1]; simp
  have hdiag : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 0 + z 1 * z 1 ∂μ0 = 2 := by
    rw [integral_add (hint 0) (hint 1), hcov 0 0, hcov 1 1]; norm_num
  refine fin2_forall (P := fun a b ↦ counterexampleSpace.taskCorrFull a b =
    (∫ ω, counterexampleSpace.θ a ω ⬝ᵥ counterexampleSpace.θ b ω ∂counterexampleSpace.μ) / 2)
    ?_ ?_ ?_ ?_ i j
  · simp only [counterexampleSpace, Matrix.one_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte]; rw [hdiag]; norm_num
  · simp only [counterexampleSpace, Matrix.one_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, Equiv.swap_apply_left, Equiv.swap_apply_right]; rw [h01]; norm_num
  · simp only [counterexampleSpace, Matrix.one_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 0 + z 0 * z 1) =
      fun z ↦ z 0 * z 1 + z 1 * z 0 by ext z; ring, h01]; norm_num
  · simp only [counterexampleSpace, Matrix.one_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 + z 0 * z 0) =
      fun z ↦ z 0 * z 0 + z 1 * z 1 by ext z; ring, hdiag]; norm_num

/-- `counterexampleSpace` has zero cross-correlation `r_{01} = 0`. -/
theorem counterexampleSpace_taskCorrFull_01 :
    counterexampleSpace.taskCorrFull 0 1 = 0 := by simp [counterexampleSpace]

/-- Despite joint Gaussianity, standard Gaussian marginals, and `r_{01} = 0`, residual
independence fails for `counterexampleSpace` (and hence `¬ IsCorrelatedTaskLaw`). -/
theorem counterexampleSpace_not_residual_indep :
    ¬ IndepFun (fun ω ↦ counterexampleSpace.θ 0 ω -
        counterexampleSpace.taskCorrFull 0 1 • counterexampleSpace.θ 1 ω)
      (counterexampleSpace.θ 1) counterexampleSpace.μ := by
  intro hind; let μ0 := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  have hcomp := hind.comp (measurable_pi_apply (0 : Fin 2)) (measurable_pi_apply (1 : Fin 2))
  rw [show ((fun v : Fin 2 → ℝ ↦ v 0) ∘ fun ω ↦ counterexampleSpace.θ 0 ω -
      counterexampleSpace.taskCorrFull 0 1 • counterexampleSpace.θ 1 ω) = f0 by
      ext z; simp [counterexampleSpace, f0],
    show ((fun v : Fin 2 → ℝ ↦ v 1) ∘ counterexampleSpace.θ 1) = f0 by
      ext z; simp [counterexampleSpace, f0]] at hcomp
  have hzero := hcomp.covariance_eq_zero
    (IsGaussian.memLp_dual μ0 (EuclideanSpace.proj (0 : Fin 2)) 2 (by simp))
    (IsGaussian.memLp_dual μ0 (EuclideanSpace.proj (0 : Fin 2)) 2 (by simp))
  change cov[f0, f0; μ0] = 0 at hzero
  have hone : cov[f0, f0; μ0] = 1 := by
    rw [show μ0 = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) from
      multivariateGaussian_zero_one.symm, covariance_eval_multivariateGaussian PosSemidef.one 0 0]
    simp
  linarith

/-- `counterexampleSpace` fails `IsCorrelatedTaskLaw`. -/
theorem counterexampleSpace_not_isCorrelatedTaskLaw : ¬ IsCorrelatedTaskLaw counterexampleSpace :=
  fun h ↦ counterexampleSpace_not_residual_indep (h.θ_residual_indep 0 1)

end Counterexample

end Papers.arxiv_2504_04308
