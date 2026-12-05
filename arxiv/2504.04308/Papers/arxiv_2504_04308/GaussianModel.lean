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

public import Papers.arxiv_2504_04308.WpgdRisk

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Product-Space Gaussian Realization of the Multitask Distribution

This module constructs a general product-space Gaussian `MultitaskSpace` builder parameterized by
a task-factor loading matrix `A`, a positive-definite feature covariance matrix `covX`, and a
nonnegative noise level `σ`, and proves under standard Lean axioms that whenever every row of `A`
has unit Euclidean norm, the resulting space satisfies `IsMultitaskLaw` with task correlation
matrix `A * Aᵀ`.

## Main declarations

* `Papers.arxiv_2504_04308.GaussianMultitaskCarrier`: product sample space carrying `m`
  independent standard Gaussian latent task factors in `ℝ^d`, `n + 1` feature vectors in `ℝ^d`,
  and `n + 1` scalar label noises.
* `Papers.arxiv_2504_04308.gaussianMultitaskMeasure`: product probability measure on
  `GaussianMultitaskCarrier m n d`.
* `Papers.arxiv_2504_04308.mkGaussianMultitaskSpace`: `MultitaskSpace` builder with linear
  latent-factor tasks `θ_i = ∑_s A_{is} g_s`, Gaussian features `x_i ~ N(0, covX)`, Gaussian
  label noises `ξ_i ~ N(0, σ^2)`, and full task-correlation matrix `A * Aᵀ`.
* `Papers.arxiv_2504_04308.mkGaussianMultitaskSpace_isMultitaskLaw`: any row-unit-norm factor
  matrix `A`, positive-definite `covX`, and `σ ≥ 0` (with `0 < d` and `0 < n`) yield a genuine
  `IsMultitaskLaw` probability space.

## Source correspondence

* Section `Optimization landscape of WPGD` (`sec/wpgd.tex`): correlated-task model
  (`corr task def`) and multitask distribution (`def:multitask`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal RealInnerProductSpace ENNReal

namespace Papers.arxiv_2504_04308

/-! ## Sample Space, Product Measure, and `MultitaskSpace` Builder -/

/-- Product sample space for a Gaussian multitask model with `m` latent task factors, `n`
in-context examples (plus one query token), and feature dimension `d`. -/
abbrev GaussianMultitaskCarrier (m n d : ℕ) : Type :=
  (Fin m → EuclideanSpace ℝ (Fin d)) ×
    (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) × (Fin (n + 1) → ℝ)

/-- Product Gaussian probability measure on `GaussianMultitaskCarrier m n d` with `m` independent
standard Gaussian latent factors, `n + 1` independent `N(0, covX)` features, and `n + 1`
independent `N(0, σ^2)` label noises. -/
def gaussianMultitaskMeasure (m n d : ℕ) (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Measure (GaussianMultitaskCarrier m n d) :=
  (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    ((Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian 0 covX).prod
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩))

/-- Defining formula for `gaussianMultitaskMeasure`. -/
theorem gaussianMultitaskMeasure_def (m n d : ℕ) (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    gaussianMultitaskMeasure m n d covX σ =
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian 0 covX).prod
          (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)) := by
  rfl

/-- `gaussianMultitaskMeasure` is always a probability measure. -/
instance instIsProbabilityMeasureGaussianMultitaskMeasure (m n d : ℕ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianMultitaskMeasure m n d covX σ) := by
  have : ∀ _ : Fin m, IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun _ ↦ inferInstance
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure (multivariateGaussian 0 covX) :=
    fun _ ↦ inferInstance
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  rw [gaussianMultitaskMeasure_def]
  infer_instance

/-- Product-space Gaussian `MultitaskSpace` associated with factor-loading matrix `A`, feature
covariance `covX`, and noise standard deviation `σ`. -/
def mkGaussianMultitaskSpace {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    MultitaskSpace n d (GaussianMultitaskCarrier m n d) where
  μ := gaussianMultitaskMeasure m n d covX σ
  θ := fun i ω a ↦ ∑ s : Fin m, A i s * (ω.1 s).ofLp a
  x := fun i ω a ↦ (ω.2.1 i).ofLp a
  ξ := fun i ω ↦ ω.2.2 i
  covX := covX
  noiseStd := σ
  taskCorrFull := A * Aᵀ

section ApiLemmas

variable {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ) (covX : Matrix (Fin d) (Fin d) ℝ)
  (σ : ℝ)

/-- Measure projection of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_μ :
    (mkGaussianMultitaskSpace A covX σ).μ = gaussianMultitaskMeasure m n d covX σ := by
  rfl

/-- Probability measure instance for `(mkGaussianMultitaskSpace A covX σ).μ`. -/
instance instIsProbabilityMeasureMkGaussianMultitaskSpace :
    IsProbabilityMeasure (mkGaussianMultitaskSpace A covX σ).μ := by
  rw [mkGaussianMultitaskSpace_μ]
  infer_instance

/-- Defining formula for the task family of `mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_θ_def :
    (mkGaussianMultitaskSpace A covX σ).θ =
      fun i ω a ↦ ∑ s : Fin m, A i s * (ω.1 s).ofLp a := by
  rfl

/-- Coordinate formula for a task vector of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_θ (i : Fin (n + 1)) (ω : GaussianMultitaskCarrier m n d)
    (a : Fin d) :
    (mkGaussianMultitaskSpace A covX σ).θ i ω a = ∑ s : Fin m, A i s * (ω.1 s).ofLp a := by
  rfl

/-- Defining formula for the feature family of `mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_x_def :
    (mkGaussianMultitaskSpace A covX σ).x = fun i ω a ↦ (ω.2.1 i).ofLp a := by
  rfl

/-- Coordinate formula for a feature vector of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_x (i : Fin (n + 1)) (ω : GaussianMultitaskCarrier m n d)
    (a : Fin d) :
    (mkGaussianMultitaskSpace A covX σ).x i ω a = (ω.2.1 i).ofLp a := by
  rfl

/-- Defining formula for the noise family of `mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_ξ_def :
    (mkGaussianMultitaskSpace A covX σ).ξ = fun i ω ↦ ω.2.2 i := by
  rfl

/-- Evaluation formula for a label noise variable of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_ξ (i : Fin (n + 1)) (ω : GaussianMultitaskCarrier m n d) :
    (mkGaussianMultitaskSpace A covX σ).ξ i ω = ω.2.2 i := by
  rfl

/-- Feature covariance projection of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_covX : (mkGaussianMultitaskSpace A covX σ).covX = covX := by
  rfl

/-- Noise standard deviation projection of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_noiseStd :
    (mkGaussianMultitaskSpace A covX σ).noiseStd = σ := by
  rfl

/-- Full task-correlation matrix projection of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_taskCorrFull :
    (mkGaussianMultitaskSpace A covX σ).taskCorrFull = A * Aᵀ := by
  rfl

/-- Entry formula for the full task-correlation matrix of `mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_taskCorrFull_apply (i j : Fin (n + 1)) :
    (mkGaussianMultitaskSpace A covX σ).taskCorrFull i j = A i ⬝ᵥ A j := by
  simp [Matrix.mul_apply, dotProduct]

/-- Context task-correlation matrix projection of `mkGaussianMultitaskSpace`. -/
@[simp, grind =]
theorem mkGaussianMultitaskSpace_taskCorrMat :
    (mkGaussianMultitaskSpace A covX σ).taskCorrMat =
      (A * Aᵀ).submatrix Fin.castSucc Fin.castSucc := by
  rfl

/-- Entry formula for the context task-correlation matrix of `mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_taskCorrMat_apply (i j : Fin n) :
    (mkGaussianMultitaskSpace A covX σ).taskCorrMat i j = A i.castSucc ⬝ᵥ A j.castSucc := by
  simp [Matrix.mul_apply, dotProduct]

/-- Defining formula for the context-to-query task-correlation vector of
`mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_taskCorrVec_def :
    (mkGaussianMultitaskSpace A covX σ).taskCorrVec =
      fun i ↦ (A * Aᵀ) i.castSucc (Fin.last n) := by
  rfl

/-- Entry formula for the context-to-query task-correlation vector of
`mkGaussianMultitaskSpace`. -/
theorem mkGaussianMultitaskSpace_taskCorrVec_apply (i : Fin n) :
    (mkGaussianMultitaskSpace A covX σ).taskCorrVec i = A i.castSucc ⬝ᵥ A (Fin.last n) := by
  simp [Matrix.mul_apply, dotProduct]

end ApiLemmas

/-! ## Verification of `IsMultitaskLaw` -/

section LawProofs

private lemma isProb_latent (m d : ℕ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have : ∀ _ : Fin m, IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun _ ↦ inferInstance
  infer_instance

private lemma isProb_feature (n d : ℕ) (covX : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian 0 covX) := by
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure (multivariateGaussian 0 covX) :=
    fun _ ↦ inferInstance
  infer_instance

private lemma isProb_noise (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  infer_instance

private lemma indepFun_map_equiv {Ω Ω' E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E₁] [MeasurableSpace E₂] {ν : Measure Ω} (e : Ω ≃ᵐ Ω')
    {f : Ω' → E₁} {g : Ω' → E₂} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ e) (g ∘ e) ν) : IndepFun f g (ν.map e) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [Measure.map_apply e.measurable ((hf hs).inter (hg ht)),
    Measure.map_apply e.measurable (hf hs), Measure.map_apply e.measurable (hg ht)]
  exact h s t hs ht

private lemma latent_hasLaw {m n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (s : Fin m) :
    HasLaw (fun ω : GaussianMultitaskCarrier m n d ↦ ω.1 s)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianMultitaskMeasure m n d covX σ) := by
  have := isProb_latent m d
  have := isProb_feature n d covX
  have := isProb_noise n σ
  have : ∀ _ : Fin m, IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    fun _ ↦ inferInstance
  rw [gaussianMultitaskMeasure_def]
  exact ((MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) s).comp
    MeasureTheory.measurePreserving_fst).hasLaw

private lemma latent_iIndepFun {m n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    iIndepFun (fun s (ω : GaussianMultitaskCarrier m n d) ↦ ω.1 s)
      (gaussianMultitaskMeasure m n d covX σ) := by
  have := isProb_latent m d
  have := isProb_feature n d covX
  have := isProb_noise n σ
  have hlaw := latent_hasLaw (m := m) (n := n) covX σ
  rw [iIndepFun_iff_map_fun_eq_pi_map fun s ↦ (hlaw s).aemeasurable]
  have hright : ∀ s : Fin m,
      (gaussianMultitaskMeasure m n d covX σ).map (fun ω ↦ ω.1 s) =
        stdGaussian (EuclideanSpace ℝ (Fin d)) := fun s ↦ (hlaw s).map_eq
  simp_rw [hright]
  rw [gaussianMultitaskMeasure_def]
  exact MeasureTheory.measurePreserving_fst.map_eq

private lemma latent_fst_hasGaussianLaw {m n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    HasGaussianLaw (Prod.fst : GaussianMultitaskCarrier m n d →
        Fin m → EuclideanSpace ℝ (Fin d))
      (gaussianMultitaskMeasure m n d covX σ) :=
  (latent_iIndepFun covX σ).hasGaussianLaw
    (fun s ↦ (latent_hasLaw covX σ s).hasGaussianLaw)

private lemma latent_coord_memLp {m n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (s : Fin m) (a : Fin d) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : GaussianMultitaskCarrier m n d ↦ (ω.1 s).ofLp a) p
      (gaussianMultitaskMeasure m n d covX σ) := by
  simpa [Function.comp_def] using (latent_hasLaw covX σ s).memLp_comp
    (IsGaussian.memLp_dual _ (EuclideanSpace.proj a) p hp)

private lemma latent_coord_integral {m n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (s : Fin m) (a : Fin d) :
    ∫ ω : GaussianMultitaskCarrier m n d, (ω.1 s).ofLp a
      ∂gaussianMultitaskMeasure m n d covX σ = 0 := by
  simpa [Function.comp_def] using
    ((latent_hasLaw covX σ s).integral_comp
      (f := fun z : EuclideanSpace ℝ (Fin d) ↦ (EuclideanSpace.proj a : StrongDual ℝ _) z)
      (by fun_prop)).trans (integral_strongDual_stdGaussian _)

private lemma latent_coord_mul_integral {m n d : ℕ} (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (s t : Fin m) (a b : Fin d) :
    ∫ ω : GaussianMultitaskCarrier m n d, (ω.1 s).ofLp a * (ω.1 t).ofLp b
      ∂gaussianMultitaskMeasure m n d covX σ = if s = t ∧ a = b then 1 else 0 := by
  let μ := gaussianMultitaskMeasure m n d covX σ
  have hcov_eq : cov[fun ω ↦ (ω.1 s).ofLp a, fun ω ↦ (ω.1 t).ofLp b; μ] =
      ∫ ω, (ω.1 s).ofLp a * (ω.1 t).ofLp b ∂μ := by
    rw [covariance_eq_sub (latent_coord_memLp covX σ s a 2 (by simp))
      (latent_coord_memLp covX σ t b 2 (by simp)), Pi.mul_def]
    simp [μ, latent_coord_integral]
  rw [← hcov_eq]
  by_cases hst : s = t
  · subst hst
    have hlaw : cov[fun ω ↦ (ω.1 s).ofLp a, fun ω ↦ (ω.1 s).ofLp b; μ] =
        cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z a, fun z : EuclideanSpace ℝ (Fin d) ↦ z b;
          stdGaussian (EuclideanSpace ℝ (Fin d))] := by
      simpa [Function.comp_def] using
        (latent_hasLaw covX σ s).covariance_fun_comp
          (f := fun z : EuclideanSpace ℝ (Fin d) ↦ z a)
          (g := fun z : EuclideanSpace ℝ (Fin d) ↦ z b) (by fun_prop) (by fun_prop)
    rw [hlaw, ← multivariateGaussian_zero_one,
      covariance_eval_multivariateGaussian PosSemidef.one a b, Matrix.one_apply]
    simp
  · have hind : IndepFun (fun ω : GaussianMultitaskCarrier m n d ↦ (ω.1 s).ofLp a)
        (fun ω : GaussianMultitaskCarrier m n d ↦ (ω.1 t).ofLp b) μ :=
      ((latent_iIndepFun covX σ).indepFun hst).comp
        (EuclideanSpace.proj a).continuous.measurable
        (EuclideanSpace.proj b).continuous.measurable
    rw [hind.covariance_eq_zero (latent_coord_memLp covX σ s a 2 (by simp))
      (latent_coord_memLp covX σ t b 2 (by simp))]
    simp [hst]

private lemma task_coord_memLp {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (i : Fin (n + 1)) (a : Fin d) :
    MemLp (fun ω ↦ (mkGaussianMultitaskSpace A covX σ).θ i ω a) 2
      (mkGaussianMultitaskSpace A covX σ).μ := by
  simp only [mkGaussianMultitaskSpace_μ, mkGaussianMultitaskSpace_θ]
  have h := memLp_finsetSum' (Finset.univ : Finset (Fin m)) fun s _ ↦
    (latent_coord_memLp (n := n) covX σ s a 2 (by simp)).const_mul (A i s)
  rwa [show (∑ s : Fin m, fun ω : GaussianMultitaskCarrier m n d ↦ A i s * (ω.1 s).ofLp a) =
    fun ω ↦ ∑ s : Fin m, A i s * (ω.1 s).ofLp a from funext fun ω ↦ by simp] at h

private lemma task_coord_integral {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (i : Fin (n + 1)) (a : Fin d) :
    ∫ ω, (mkGaussianMultitaskSpace A covX σ).θ i ω a ∂(mkGaussianMultitaskSpace A covX σ).μ =
      0 := by
  simp only [mkGaussianMultitaskSpace_μ, mkGaussianMultitaskSpace_θ]
  rw [integral_finsetSum _ fun s _ ↦
    ((latent_coord_memLp (n := n) covX σ s a 1 (by simp)).const_mul (A i s)).integrable le_rfl]
  simp [integral_const_mul, latent_coord_integral]

private lemma task_coord_mul_integral {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (i j : Fin (n + 1)) (a b : Fin d) :
    ∫ ω, (mkGaussianMultitaskSpace A covX σ).θ i ω a *
        (mkGaussianMultitaskSpace A covX σ).θ j ω b ∂(mkGaussianMultitaskSpace A covX σ).μ =
      if a = b then (A * Aᵀ) i j else 0 := by
  let μ := gaussianMultitaskMeasure m n d covX σ
  simp only [mkGaussianMultitaskSpace_μ, mkGaussianMultitaskSpace_θ]
  have hint : ∀ s t : Fin m, Integrable (fun ω : GaussianMultitaskCarrier m n d ↦
      (A i s * A j t) * ((ω.1 s).ofLp a * (ω.1 t).ofLp b)) μ := fun s t ↦
    ((latent_coord_memLp covX σ s a 2 (by simp)).integrable_mul
      (latent_coord_memLp covX σ t b 2 (by simp))).const_mul _
  have hpt : (fun ω : GaussianMultitaskCarrier m n d ↦
      (∑ s : Fin m, A i s * (ω.1 s).ofLp a) * (∑ t : Fin m, A j t * (ω.1 t).ofLp b)) =
      fun ω ↦ ∑ s : Fin m, ∑ t : Fin m, (A i s * A j t) * ((ω.1 s).ofLp a * (ω.1 t).ofLp b) := by
    ext ω
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hsum_eq : ∑ s : Fin m,
      ∫ ω, ∑ t : Fin m, (A i s * A j t) * ((ω.1 s).ofLp a * (ω.1 t).ofLp b) ∂μ =
      ∑ s : Fin m, ∑ t : Fin m, (A i s * A j t) * (if s = t ∧ a = b then 1 else 0) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [integral_finsetSum _ fun t _ ↦ hint s t]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [integral_const_mul, latent_coord_mul_integral]
  rw [hpt, integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint s t, hsum_eq]
  by_cases hab : a = b
  · subst hab
    rw [show (if a = a then (A * Aᵀ) i j else 0) = (A * Aᵀ) i j from
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hite : ∀ t : Fin m, A i s * A j t * (if s = t ∧ a = a then (1 : ℝ) else 0) =
        if t = s then A i s * Aᵀ s j else 0 := fun t ↦ by
      by_cases hts : t = s
      · subst hts
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, rfl⟩),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), mul_one, Matrix.transpose_apply]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hts h.1.symm),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hts h), mul_zero]
    rw [Finset.sum_congr rfl fun t _ ↦ hite t, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ s))]
  · rw [show (if a = b then (A * Aᵀ) i j else 0) = 0 from
      ite_eq_right_iff.mpr fun h ↦ False.elim (hab h)]
    refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h.2), mul_zero]

private lemma task_joint_hasGaussianLaw {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2
        (fun p : Fin (n + 1) × Fin d ↦ (mkGaussianMultitaskSpace A covX σ).θ p.1 ω p.2))
      (mkGaussianMultitaskSpace A covX σ).μ := by
  let S := mkGaussianMultitaskSpace A covX σ
  have hfst : HasGaussianLaw (Prod.fst : GaussianMultitaskCarrier m n d →
      Fin m → EuclideanSpace ℝ (Fin d)) S.μ := by
    rw [mkGaussianMultitaskSpace_μ]
    exact latent_fst_hasGaussianLaw covX σ
  let F : (Fin m → EuclideanSpace ℝ (Fin d)) → WithLp 2 (Fin (n + 1) × Fin d → ℝ) :=
    fun u ↦ WithLp.toLp 2 (fun p : Fin (n + 1) × Fin d ↦ ∑ s : Fin m, A p.1 s * (u s).ofLp p.2)
  have hF_cont : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
      continuous_finsetSum _ fun s _ ↦ continuous_const.mul
        ((continuous_apply p.2).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply s))))
  let X : GaussianMultitaskCarrier m n d → WithLp 2 (Fin (n + 1) × Fin d → ℝ) := F ∘ Prod.fst
  have hX_meas : Measurable X := hF_cont.measurable.comp measurable_fst
  have hX_eq : (fun ω ↦ WithLp.toLp 2 (fun p : Fin (n + 1) × Fin d ↦ S.θ p.1 ω p.2)) = X := by
    ext ω p
    simp [S, X, F]
  rw [hX_eq]
  refine ⟨hX_meas.aemeasurable, ⟨fun L ↦ ?_⟩⟩
  let L' : StrongDual ℝ (Fin m → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun u ↦ L (F u)
      map_add' := fun u v ↦ by
        have hadd : F (u + v) = F u + F v := by
          ext p; simp [F, mul_add, Finset.sum_add_distrib]
        rw [hadd, L.map_add]
      map_smul' := fun c u ↦ by
        have hsmul : F (c • u) = c • F u := by
          ext p
          simp only [F, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hsmul, L.map_smul]; rfl
      cont := L.continuous.comp hF_cont }
  have hgauss_L' := (hfst.map L').isGaussian_map
  have hL_meas : Measurable (L : WithLp 2 (Fin (n + 1) × Fin d → ℝ) → ℝ) :=
    L.continuous.measurable
  have hL'_meas : Measurable (L' : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ) :=
    L'.continuous.measurable
  have hid := hgauss_L'.map_eq_gaussianReal (ContinuousLinearMap.id ℝ ℝ)
  have hmap1 : Measure.map (⇑L) (Measure.map X S.μ) =
      Measure.map (⇑(ContinuousLinearMap.id ℝ ℝ))
        (Measure.map (⇑L' ∘ Prod.fst) S.μ) := by
    rw [Measure.map_map hL_meas hX_meas, ContinuousLinearMap.coe_id', Measure.map_id]; rfl
  have hint_eq : ∫ x, L x ∂Measure.map X S.μ =
      ∫ x, (ContinuousLinearMap.id ℝ ℝ) x ∂Measure.map (⇑L' ∘ Prod.fst) S.μ := by
    rw [integral_map hX_meas.aemeasurable hL_meas.aestronglyMeasurable,
      integral_map (hL'_meas.comp measurable_fst).aemeasurable
        (ContinuousLinearMap.id ℝ ℝ).continuous.aestronglyMeasurable]
    rfl
  have hvar_eq : Var[⇑L; Measure.map X S.μ] =
      Var[⇑(ContinuousLinearMap.id ℝ ℝ); Measure.map (⇑L' ∘ Prod.fst) S.μ] := by
    rw [variance_map hL_meas.aemeasurable hX_meas.aemeasurable,
      variance_map (ContinuousLinearMap.id ℝ ℝ).continuous.measurable.aemeasurable
        (hL'_meas.comp measurable_fst).aemeasurable]
    rfl
  rw [hmap1, hint_eq, hvar_eq]
  exact hid

private lemma task_marginal_hasLaw {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (i : Fin (n + 1)) (hi : A i ⬝ᵥ A i = 1) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ((mkGaussianMultitaskSpace A covX σ).θ i ω))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (mkGaussianMultitaskSpace A covX σ).μ := by
  have := isProb_latent m d
  have := isProb_feature n d covX
  have := isProb_noise n σ
  let E := EuclideanSpace ℝ (Fin d)
  let μθ : Measure (Fin m → E) := Measure.pi fun _ : Fin m ↦ stdGaussian E
  let T : (Fin m → E) →L[ℝ] E := ∑ s : Fin m, A i s • ContinuousLinearMap.proj s
  have hT_law : HasLaw T (stdGaussian E) μθ := by
    have : ∀ _ : Fin m, IsProbabilityMeasure (stdGaussian E) := fun _ ↦ inferInstance
    refine ⟨T.continuous.measurable.aemeasurable, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [charFun_apply, integral_map T.continuous.measurable.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    have hexp : ∀ u : Fin m → E,
        Complex.exp (↑⟪T u, t⟫ * Complex.I) =
          ∏ s : Fin m, Complex.exp (↑⟪u s, A i s • t⟫ * Complex.I) := fun u ↦ by
      have hTu : T u = ∑ s : Fin m, A i s • u s := by
        simp only [T, sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
      have hinner : ⟪T u, t⟫ = ∑ s : Fin m, ⟪u s, A i s • t⟫ := by
        rw [hTu, sum_inner]
        exact Finset.sum_congr rfl fun s _ ↦ by
          rw [real_inner_smul_left, real_inner_smul_right]
      rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hprod_eq :
        (∏ s : Fin m, ∫ v : E, Complex.exp (↑⟪v, A i s • t⟫ * Complex.I) ∂stdGaussian E) =
          ∏ s : Fin m, Complex.exp (-(↑(A i s ^ 2 * ‖t‖ ^ 2) : ℂ) / 2) :=
      Finset.prod_congr rfl fun s _ ↦ by
        rw [← charFun_apply, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
          ← Complex.ofReal_pow, mul_pow, sq_abs]
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_fintype_prod_eq_prod (f := fun s (v : E) ↦
        Complex.exp (↑⟪v, A i s • t⟫ * Complex.I)),
      hprod_eq, ← Complex.exp_sum, charFun_stdGaussian]
    congr 1
    have hsum : ∑ s : Fin m, (-(↑(A i s ^ 2 * ‖t‖ ^ 2) : ℂ) / 2) =
        -(↑((∑ s : Fin m, A i s * A i s) * ‖t‖ ^ 2) : ℂ) / 2 := by
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [sq, Complex.ofReal_mul]
    rw [hsum, show (∑ s : Fin m, A i s * A i s) = A i ⬝ᵥ A i from rfl, hi, one_mul,
      Complex.ofReal_pow]
  have hfst : HasLaw (Prod.fst : GaussianMultitaskCarrier m n d → Fin m → E) μθ
      (mkGaussianMultitaskSpace A covX σ).μ := by
    rw [mkGaussianMultitaskSpace_μ, gaussianMultitaskMeasure_def]
    exact MeasureTheory.measurePreserving_fst.hasLaw
  have hcomp := hT_law.comp hfst
  have heq : (T ∘ Prod.fst) =
      fun ω : GaussianMultitaskCarrier m n d ↦
        WithLp.toLp 2 ((mkGaussianMultitaskSpace A covX σ).θ i ω) := by
    ext ω a
    change EuclideanSpace.proj a (T ω.1) = (mkGaussianMultitaskSpace A covX σ).θ i ω a
    have hTω : T ω.1 = ∑ s : Fin m, A i s • ω.1 s := by
      simp only [T, sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [hTω, map_sum, mkGaussianMultitaskSpace_θ]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  rwa [heq] at hcomp

private lemma task_residual_indep {m n d : ℕ} (A : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (covX : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (i j : Fin (n + 1)) (hj : A j ⬝ᵥ A j = 1) :
    IndepFun (fun ω ↦ (mkGaussianMultitaskSpace A covX σ).θ i ω -
        (mkGaussianMultitaskSpace A covX σ).taskCorrFull i j •
          (mkGaussianMultitaskSpace A covX σ).θ j ω)
      ((mkGaussianMultitaskSpace A covX σ).θ j) (mkGaussianMultitaskSpace A covX σ).μ := by
  let S := mkGaussianMultitaskSpace A covX σ
  let r : ℝ := (A * Aᵀ) i j
  let Llin : (Fin m → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    { toFun := fun u ↦
        (fun a ↦ (∑ s : Fin m, A i s * (u s).ofLp a) - r * ∑ s : Fin m, A j s * (u s).ofLp a,
         fun b ↦ ∑ s : Fin m, A j s * (u s).ofLp b)
      map_add' := fun u v ↦ by
        ext a <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, WithLp.ofLp_add,
          mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        ext a <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          WithLp.ofLp_smul, smul_eq_mul]
        · rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun s _ ↦ by ring) ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by ring }
  have hL_cont : Continuous Llin :=
    Continuous.prodMk
      (continuous_pi fun a ↦
        (continuous_finsetSum _ fun s _ ↦ continuous_const.mul
          ((continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply s)))).sub
          (continuous_const.mul (continuous_finsetSum _ fun s _ ↦ continuous_const.mul
            ((continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply s))))))
      (continuous_pi fun b ↦
        continuous_finsetSum _ fun s _ ↦ continuous_const.mul
          ((continuous_apply b).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_apply s))))
  let L : (Fin m → EuclideanSpace ℝ (Fin d)) →L[ℝ] (Fin d → ℝ) × (Fin d → ℝ) :=
    { Llin with cont := hL_cont }
  have hXY : HasGaussianLaw
      (fun ω ↦ (fun a ↦ S.θ i ω a - r * S.θ j ω a, fun b ↦ S.θ j ω b)) S.μ := by
    have hmap := (latent_fst_hasGaussianLaw (n := n) covX σ).map_fun L
    simpa [L, Llin, S, r] using hmap
  have hcov : ∀ a b : Fin d,
      cov[fun ω ↦ S.θ i ω a - r * S.θ j ω a, fun ω ↦ S.θ j ω b; S.μ] = 0 := fun a b ↦ by
    have hmem_ia : MemLp (fun ω ↦ S.θ i ω a) 2 S.μ := task_coord_memLp A covX σ i a
    have hmem_ja : MemLp (fun ω ↦ S.θ j ω a) 2 S.μ := task_coord_memLp A covX σ j a
    have hmem_jb : MemLp (fun ω ↦ S.θ j ω b) 2 S.μ := task_coord_memLp A covX σ j b
    have hmem_res : MemLp (fun ω ↦ S.θ i ω a - r * S.θ j ω a) 2 S.μ :=
      hmem_ia.sub (hmem_ja.const_mul r)
    rw [covariance_eq_sub hmem_res hmem_jb, Pi.mul_def]
    have hmean_res : ∫ ω, S.θ i ω a - r * S.θ j ω a ∂S.μ = 0 := by
      rw [integral_sub (hmem_ia.integrable one_le_two)
        ((hmem_ja.const_mul r).integrable one_le_two), integral_const_mul,
        task_coord_integral A covX σ i a, task_coord_integral A covX σ j a]
      ring
    rw [hmean_res, zero_mul, sub_zero]
    have hlin : (fun ω ↦ (S.θ i ω a - r * S.θ j ω a) * S.θ j ω b) =
        fun ω ↦ S.θ i ω a * S.θ j ω b - r * (S.θ j ω a * S.θ j ω b) := by
      ext ω; ring
    have hint_ij : Integrable (fun ω ↦ S.θ i ω a * S.θ j ω b) S.μ :=
      hmem_ia.integrable_mul hmem_jb
    have hint_jj : Integrable (fun ω ↦ S.θ j ω a * S.θ j ω b) S.μ :=
      hmem_ja.integrable_mul hmem_jb
    rw [hlin, integral_sub hint_ij (hint_jj.const_mul r), integral_const_mul,
      task_coord_mul_integral A covX σ i j a b, task_coord_mul_integral A covX σ j j a b]
    split_ifs with hab
    · have hjj : (A * Aᵀ) j j = 1 := by
        rw [Matrix.mul_apply]
        simpa [dotProduct] using hj
      rw [hjj]
      simp [r]
    · ring
  have hind := hXY.indepFun_of_covariance_eval hcov
  have h1 : (fun ω a ↦ S.θ i ω a - r * S.θ j ω a) =
      fun ω ↦ S.θ i ω - S.taskCorrFull i j • S.θ j ω := by
    ext ω a
    change S.θ i ω a - r * S.θ j ω a = S.θ i ω a - S.taskCorrFull i j * S.θ j ω a
    rw [show S.taskCorrFull = A * Aᵀ from mkGaussianMultitaskSpace_taskCorrFull A covX σ]
  have h2 : (fun ω b ↦ S.θ j ω b) = S.θ j := rfl
  rwa [h1, h2] at hind

/-- Any row-unit-norm factor matrix `A`, positive-definite feature covariance `covX`, and
nonnegative noise standard deviation `σ` (with `0 < d` and `0 < n`) yield a genuine
`IsMultitaskLaw` probability space via `mkGaussianMultitaskSpace A covX σ`. -/
theorem mkGaussianMultitaskSpace_isMultitaskLaw {m n d : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin m) ℝ} {covX : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hcovX : covX.PosDef) (hσ : 0 ≤ σ)
    (hA : ∀ i : Fin (n + 1), A i ⬝ᵥ A i = 1) :
    IsMultitaskLaw (mkGaussianMultitaskSpace A covX σ) := by
  have := isProb_latent m d
  have := isProb_feature n d covX
  have := isProb_noise n σ
  let S := mkGaussianMultitaskSpace A covX σ
  have hθ_all : (fun ω i ↦ WithLp.toLp 2 (S.θ i ω)) =
      fun ω i ↦ WithLp.toLp 2 (fun a ↦ ∑ s : Fin m, A i s * (ω.1 s).ofLp a) := by
    ext ω i a
    simp [S]
  have hx_i : ∀ i : Fin (n + 1),
      (fun ω ↦ WithLp.toLp 2 (S.x i ω)) = fun ω ↦ ω.2.1 i := fun i ↦ by
    ext ω a
    simp [S]
  have hx_all : (fun ω i ↦ WithLp.toLp 2 (S.x i ω)) = fun ω ↦ ω.2.1 := by
    ext ω i a
    simp [S]
  have hξ_i : ∀ i : Fin (n + 1), S.ξ i = fun ω ↦ ω.2.2 i := fun i ↦ by
    ext ω
    simp [S]
  have hξ_all : (fun ω i ↦ S.ξ i ω) = fun ω ↦ ω.2.2 := by
    ext ω i
    simp [S]
  have hcorr_eq : ∀ i j : Fin (n + 1),
      S.taskCorrFull i j = (∫ ω, S.θ i ω ⬝ᵥ S.θ j ω ∂S.μ) / d := fun i j ↦ by
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hint_a : ∀ a : Fin d, Integrable (fun ω ↦ S.θ i ω a * S.θ j ω a) S.μ := fun a ↦
      (task_coord_memLp A covX σ i a).integrable_mul (task_coord_memLp A covX σ j a)
    have hdot : (fun ω ↦ S.θ i ω ⬝ᵥ S.θ j ω) =
        fun ω ↦ ∑ a : Fin d, S.θ i ω a * S.θ j ω a := rfl
    have hsum_const : ∑ a : Fin d, ∫ ω, S.θ i ω a * S.θ j ω a ∂S.μ =
        ∑ _a : Fin d, (A * Aᵀ) i j :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [task_coord_mul_integral A covX σ i j a a]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    rw [hdot, integral_finsetSum _ fun a _ ↦ hint_a a, hsum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hd_ne]
    exact congrFun (congrFun (mkGaussianMultitaskSpace_taskCorrFull A covX σ) i) j
  have hcorr_law : IsCorrelatedTaskLaw S :=
    ⟨hd, inferInstance, task_joint_hasGaussianLaw A covX σ,
      fun i ↦ task_marginal_hasLaw A covX σ i (hA i),
      hcorr_eq, fun i j ↦ task_residual_indep A covX σ i j (hA j)⟩
  have hx_law : ∀ i : Fin (n + 1),
      HasLaw (fun ω ↦ WithLp.toLp 2 (S.x i ω)) (multivariateGaussian 0 S.covX) S.μ := fun i ↦ by
    have hmp : MeasurePreserving (fun ω : GaussianMultitaskCarrier m n d ↦ ω.2.1 i)
        (gaussianMultitaskMeasure m n d covX σ) (multivariateGaussian 0 covX) := by
      rw [gaussianMultitaskMeasure_def]
      exact ((MeasureTheory.measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ multivariateGaussian 0 covX) i).comp
        MeasureTheory.measurePreserving_fst).comp MeasureTheory.measurePreserving_snd
    rw [hx_i i, show S.covX = covX from mkGaussianMultitaskSpace_covX A covX σ,
      show S.μ = gaussianMultitaskMeasure m n d covX σ from mkGaussianMultitaskSpace_μ A covX σ]
    exact hmp.hasLaw
  have hx_indep : iIndepFun (fun i ω ↦ WithLp.toLp 2 (S.x i ω)) S.μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hx_law i).aemeasurable]
    have hright : ∀ i : Fin (n + 1),
        S.μ.map (fun ω ↦ WithLp.toLp 2 (S.x i ω)) = multivariateGaussian 0 covX := fun i ↦ by
      simpa [S] using (hx_law i).map_eq
    simp_rw [hright]
    have hmp : MeasurePreserving (fun ω : GaussianMultitaskCarrier m n d ↦ ω.2.1)
        (gaussianMultitaskMeasure m n d covX σ)
        (Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian 0 covX) := by
      rw [gaussianMultitaskMeasure_def]
      exact MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd
    rw [hx_all,
      show S.μ = gaussianMultitaskMeasure m n d covX σ from mkGaussianMultitaskSpace_μ A covX σ]
    exact hmp.map_eq
  have hξ_law : ∀ i : Fin (n + 1),
      HasLaw (S.ξ i) (gaussianReal 0 ⟨S.noiseStd ^ 2, sq_nonneg _⟩) S.μ := fun i ↦ by
    have hprob_gr : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
    have hmp : MeasurePreserving (fun ω : GaussianMultitaskCarrier m n d ↦ ω.2.2 i)
        (gaussianMultitaskMeasure m n d covX σ) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
      rw [gaussianMultitaskMeasure_def]
      exact ((@MeasureTheory.measurePreserving_eval _ _ _ _
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (fun _ ↦ hprob_gr) i).comp
        MeasureTheory.measurePreserving_snd).comp MeasureTheory.measurePreserving_snd
    have hvar : (⟨S.noiseStd ^ 2, sq_nonneg S.noiseStd⟩ : ℝ≥0) = ⟨σ ^ 2, sq_nonneg σ⟩ := by
      ext; simp [S]
    rw [hξ_i i, hvar,
      show S.μ = gaussianMultitaskMeasure m n d covX σ from mkGaussianMultitaskSpace_μ A covX σ]
    exact hmp.hasLaw
  have hξ_indep : iIndepFun S.ξ S.μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hξ_law i).aemeasurable]
    have hright : ∀ i : Fin (n + 1),
        S.μ.map (S.ξ i) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := fun i ↦ by
      simpa [S] using (hξ_law i).map_eq
    simp_rw [hright]
    have hmp : MeasurePreserving (fun ω : GaussianMultitaskCarrier m n d ↦ ω.2.2)
        (gaussianMultitaskMeasure m n d covX σ)
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
      rw [gaussianMultitaskMeasure_def]
      exact MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd
    rw [hξ_all,
      show S.μ = gaussianMultitaskMeasure m n d covX σ from mkGaussianMultitaskSpace_μ A covX σ]
    exact hmp.map_eq
  let fθ : (Fin m → EuclideanSpace ℝ (Fin d)) → Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
    fun u i ↦ WithLp.toLp 2 (fun a ↦ ∑ s : Fin m, A i s * (u s).ofLp a)
  have hfθ_meas : Measurable fθ :=
    measurable_pi_iff.mpr fun i ↦ (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
      (measurable_pi_iff.mpr fun a ↦ Finset.measurable_sum _ fun s _ ↦
        measurable_const.mul ((EuclideanSpace.proj a).continuous.measurable.comp
          (measurable_pi_apply s)))
  have hθx : IndepFun (fun ω i ↦ WithLp.toLp 2 (S.θ i ω))
      (fun ω i ↦ WithLp.toLp 2 (S.x i ω)) S.μ := by
    have hprod : IndepFun (fun ω : GaussianMultitaskCarrier m n d ↦ fθ ω.1)
        (fun ω : GaussianMultitaskCarrier m n d ↦ ω.2.1)
        (gaussianMultitaskMeasure m n d covX σ) := by
      rw [gaussianMultitaskMeasure_def]
      exact indepFun_prod hfθ_meas measurable_fst
    rw [hθ_all, hx_all,
      show S.μ = gaussianMultitaskMeasure m n d covX σ from mkGaussianMultitaskSpace_μ A covX σ]
    exact hprod
  have hθx_ξ : IndepFun
      (fun ω ↦ (fun i ↦ WithLp.toLp 2 (S.θ i ω), fun i ↦ WithLp.toLp 2 (S.x i ω)))
      (fun ω i ↦ S.ξ i ω) S.μ := by
    let μθ := Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
    let μx := Measure.pi fun _ : Fin (n + 1) ↦ multivariateGaussian 0 covX
    let μξ := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
    have hassoc : S.μ = ((μθ.prod μx).prod μξ).map MeasurableEquiv.prodAssoc := by
      rw [mkGaussianMultitaskSpace_μ, gaussianMultitaskMeasure_def]
      exact (MeasureTheory.measurePreserving_prodAssoc μθ μx μξ).map_eq.symm
    let f : GaussianMultitaskCarrier m n d →
        (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) × (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
      fun ω ↦ (fθ ω.1, ω.2.1)
    let g : GaussianMultitaskCarrier m n d → Fin (n + 1) → ℝ := fun ω ↦ ω.2.2
    have hf_meas : Measurable f := (hfθ_meas.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)
    have hg_meas : Measurable g := measurable_snd.comp measurable_snd
    have hbase : IndepFun (f ∘ MeasurableEquiv.prodAssoc) (g ∘ MeasurableEquiv.prodAssoc)
        ((μθ.prod μx).prod μξ) :=
      indepFun_prod (hfθ_meas.prodMap measurable_id) measurable_id
    have hmap := indepFun_map_equiv MeasurableEquiv.prodAssoc hf_meas hg_meas hbase
    rw [← hassoc] at hmap
    have hfg : (fun ω ↦ (fun i ↦ WithLp.toLp 2 (S.θ i ω), fun i ↦ WithLp.toLp 2 (S.x i ω))) = f :=
      funext fun ω ↦ Prod.ext (congrFun hθ_all ω) (congrFun hx_all ω)
    rwa [hfg, hξ_all]
  exact ⟨hcorr_law, hn, hcovX, hσ, hx_indep, hx_law, hξ_indep, hξ_law, hθx, hθx_ξ⟩

end LawProofs

end Papers.arxiv_2504_04308
