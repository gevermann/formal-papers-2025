module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.FanoAndPacking
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Analysis.Matrix.MeasurableSpace

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Gaussian Observation Laws, Markov Kernels, and KL Geometry for Noisy IV Regression

This module formalizes the Gaussian observation product measures on
$(Y, Z_X, Z_W) \in \mathbb{R}^n \times \mathbb{R}^{n \times p} \times \mathbb{R}^{n \times q}$,
the exogenous and endogenous reduced-form Markov kernels, exact Frobenius-Euclidean Kullback-Leibler
divergence formulas, the Mahalanobis metric triangle inequality for fixed noise variances, and
global KL optimality of the rank-one variational covariate design under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.ObsIdx`, `Papers.arxiv_2512_22697.gaussianIVMean`,
  `Papers.arxiv_2512_22697.gaussianIVVar`, `Papers.arxiv_2512_22697.gaussianIVMeasure`,
  `Papers.arxiv_2512_22697.exogenousGaussianIVMeasure`,
  `Papers.arxiv_2512_22697.reducedFormGaussianIVMeasure`: coordinate indexing, mean/variance
  profiles, and Gaussian product probability laws.
* `Papers.arxiv_2512_22697.exogenousGaussianIVKernel`,
  `Papers.arxiv_2512_22697.reducedFormGaussianIVKernel`,
  `Papers.arxiv_2512_22697.instrument_orthog_endogenous_bias`: Markov kernels for exogenous and
  reduced-form IV models and instrument orthogonality of the endogenous residual.
* `Papers.arxiv_2512_22697.toReal_klDiv_gaussianIVMeasure`,
  `Papers.arxiv_2512_22697.sqrt_two_mul_toReal_klDiv_gaussianIVMeasure_triangle`,
  `Papers.arxiv_2512_22697.toReal_klDiv_gaussianIVMeasure_le_two_mul_add`,
  `Papers.arxiv_2512_22697.toReal_klDiv_klOptCovariate_eq_and_le`: exact KL divergence formulas,
  Mahalanobis metric triangle inequality, and optimality of `klOptCovariate`.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, Appendix `\label{sec:lower-bound-proof}` (`A_proofs.tex`,
Step 1 `A_proofs.tex:466-488`, Step 2 `A_proofs.tex:503-529`, and Step 4 `A_proofs.tex:540-569`).
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Gaussian IV Data Generating Process, Kernels, and KL Divergence -/

/-- Flattened coordinate index for observed data $(Y, Z_X, Z_W) \in \mathbb{R}^n \times
\mathbb{R}^{n \times p} \times \mathbb{R}^{n \times q}$. -/
abbrev ObsIdx (n p q : ℕ) : Type := Fin n ⊕ (Fin n × Fin p) ⊕ (Fin n × Fin q)

/-- Mean vector of $(Y, Z_X, Z_W)$ with outcome mean $\mu_Y$ and signals $(X, W)$. -/
def gaussianIVMean {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin q) ℝ)
    (μY : EuclideanSpace ℝ (Fin n)) : ObsIdx n p q → ℝ
  | Sum.inl i => μY.ofLp i
  | Sum.inr (Sum.inl ij) => X ij.1 ij.2
  | Sum.inr (Sum.inr ij) => W ij.1 ij.2

theorem gaussianIVMean_def {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (idx : ObsIdx n p q) :
    gaussianIVMean X W μY idx = match idx with
      | Sum.inl i => μY.ofLp i | Sum.inr (Sum.inl ij) => X ij.1 ij.2
      | Sum.inr (Sum.inr ij) => W ij.1 ij.2 := by rfl

@[simp] theorem gaussianIVMean_inl {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gaussianIVMean X W μY (Sum.inl i) = μY.ofLp i := by rfl

@[simp] theorem gaussianIVMean_inr_inl {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (ij : Fin n × Fin p) :
    gaussianIVMean X W μY (Sum.inr (Sum.inl ij)) = X ij.1 ij.2 := by rfl

@[simp] theorem gaussianIVMean_inr_inr {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (ij : Fin n × Fin q) :
    gaussianIVMean X W μY (Sum.inr (Sum.inr ij)) = W ij.1 ij.2 := by rfl

/-- Per-coordinate Gaussian variance profile $(\sigma_\varepsilon^2, \sigma_X^2, \sigma_W^2)$. -/
noncomputable def gaussianIVVar {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) : ObsIdx n p q → ℝ≥0
  | Sum.inl _ => Real.toNNReal (σ_ε ^ 2)
  | Sum.inr (Sum.inl _) => Real.toNNReal (σ_X ^ 2)
  | Sum.inr (Sum.inr _) => Real.toNNReal (σ_W ^ 2)

theorem gaussianIVVar_def {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) (idx : ObsIdx n p q) :
    gaussianIVVar (n := n) (p := p) (q := q) σ_ε σ_X σ_W idx = match idx with
      | Sum.inl _ => Real.toNNReal (σ_ε ^ 2) | Sum.inr (Sum.inl _) => Real.toNNReal (σ_X ^ 2)
      | Sum.inr (Sum.inr _) => Real.toNNReal (σ_W ^ 2) := by rfl

@[simp] theorem gaussianIVVar_inl {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) (i : Fin n) :
    gaussianIVVar (n := n) (p := p) (q := q) σ_ε σ_X σ_W (Sum.inl i) =
      Real.toNNReal (σ_ε ^ 2) := by rfl

@[simp] theorem gaussianIVVar_inr_inl {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) (ij : Fin n × Fin p) :
    gaussianIVVar (n := n) (p := p) (q := q) σ_ε σ_X σ_W (Sum.inr (Sum.inl ij)) =
      Real.toNNReal (σ_X ^ 2) := by rfl

@[simp] theorem gaussianIVVar_inr_inr {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) (ij : Fin n × Fin q) :
    gaussianIVVar (n := n) (p := p) (q := q) σ_ε σ_X σ_W (Sum.inr (Sum.inr ij)) =
      Real.toNNReal (σ_W ^ 2) := by rfl

theorem gaussianIVVar_ne_zero {n p q : ℕ} {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X)
    (hW : 0 < σ_W) (idx : ObsIdx n p q) :
    gaussianIVVar (n := n) (p := p) (q := q) σ_ε σ_X σ_W idx ≠ 0 := by
  rcases idx with _ | (_ | _) <;>
    first | exact (Real.toNNReal_pos.mpr (sq_pos_of_pos hε)).ne'
          | exact (Real.toNNReal_pos.mpr (sq_pos_of_pos hX)).ne'
          | exact (Real.toNNReal_pos.mpr (sq_pos_of_pos hW)).ne'

/-- Product Gaussian law $\mathcal{N}(\mu_Y, \sigma_\varepsilon^2 I_n) \otimes
\mathcal{N}(\mathrm{vec}(X), \sigma_X^2 I_{n p}) \otimes
\mathcal{N}(\mathrm{vec}(W), \sigma_W^2 I_{n q})$ on `ObsIdx n p q → ℝ`. -/
noncomputable def gaussianIVMeasure {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (σ_ε σ_X σ_W : ℝ) :
    Measure (ObsIdx n p q → ℝ) :=
  Measure.pi fun idx ↦ gaussianReal (gaussianIVMean X W μY idx) (gaussianIVVar σ_ε σ_X σ_W idx)

theorem gaussianIVMeasure_def {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (σ_ε σ_X σ_W : ℝ) :
    gaussianIVMeasure X W μY σ_ε σ_X σ_W = Measure.pi fun idx ↦
      gaussianReal (gaussianIVMean X W μY idx) (gaussianIVVar σ_ε σ_X σ_W idx) := by rfl

instance instIsProbabilityMeasureGaussianIVMeasure {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (σ_ε σ_X σ_W : ℝ) :
    IsProbabilityMeasure (gaussianIVMeasure X W μY σ_ε σ_X σ_W) := by
  rw [gaussianIVMeasure_def]; infer_instance

/-- Exogenous Gaussian IV law with outcome mean $\mathbb{E}[Y] = X \beta$. -/
noncomputable def exogenousGaussianIVMeasure {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X σ_W : ℝ) :
    Measure (ObsIdx n p q → ℝ) :=
  gaussianIVMeasure X W (X.toEuclideanLin β) σ_ε σ_X σ_W

theorem exogenousGaussianIVMeasure_def {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X σ_W : ℝ) :
    exogenousGaussianIVMeasure X W β σ_ε σ_X σ_W =
      gaussianIVMeasure X W (X.toEuclideanLin β) σ_ε σ_X σ_W := by rfl

instance instIsProbabilityMeasureExogenousGaussianIVMeasure {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p))
    (σ_ε σ_X σ_W : ℝ) : IsProbabilityMeasure (exogenousGaussianIVMeasure X W β σ_ε σ_X σ_W) :=
  instIsProbabilityMeasureGaussianIVMeasure _ _ _ _ _ _

/-- Endogenous reduced-form Gaussian IV law $Y = X \beta + \varepsilon^*$ with disturbance
$\varepsilon^* = -(I_n - \mathrm{proj}_W) X \beta + \xi$ satisfying
$W^\top \mathbb{E}[\varepsilon^*] = 0$. -/
noncomputable def reducedFormGaussianIVMeasure {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X σ_W : ℝ) :
    Measure (ObsIdx n p q → ℝ) :=
  gaussianIVMeasure X W ((colProj W * X).toEuclideanLin β) σ_ε σ_X σ_W

theorem reducedFormGaussianIVMeasure_def {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X σ_W : ℝ) :
    reducedFormGaussianIVMeasure X W β σ_ε σ_X σ_W =
      gaussianIVMeasure X W ((colProj W * X).toEuclideanLin β) σ_ε σ_X σ_W := by rfl

instance instIsProbabilityMeasureReducedFormGaussianIVMeasure {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p))
    (σ_ε σ_X σ_W : ℝ) : IsProbabilityMeasure (reducedFormGaussianIVMeasure X W β σ_ε σ_X σ_W) :=
  instIsProbabilityMeasureGaussianIVMeasure _ _ _ _ _ _

private theorem mul_toEuclideanLin_eq {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

/-- Instrument validity of the endogenous disturbance mean $-(I_n - \mathrm{proj}_W) X \beta$. -/
theorem instrument_orthog_endogenous_bias {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (colProj W).toEuclideanLin (-((1 - colProj W) * X).toEuclideanLin β) = 0 ∧
      Wᵀ.toEuclideanLin (-((1 - colProj W) * X).toEuclideanLin β) = 0 := by
  have h1 : colProj W * ((1 - colProj W) * X) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, colProj_mul_colProj, sub_self,
      Matrix.zero_mul]
  have h2 : Wᵀ * (1 - colProj W) = 0 := by
    have htr : (colProj W * W)ᵀ = Wᵀ := congrArg Matrix.transpose (colProj_mul_self W)
    rw [Matrix.transpose_mul, colProj_transpose] at htr
    rw [Matrix.mul_sub, Matrix.mul_one, htr, sub_self]
  refine ⟨?_, ?_⟩
  · rw [map_neg, ← mul_toEuclideanLin_eq, h1, map_zero, LinearMap.zero_apply, neg_zero]
  · rw [map_neg, ← mul_toEuclideanLin_eq, ← Matrix.mul_assoc, h2, Matrix.zero_mul, map_zero,
      LinearMap.zero_apply, neg_zero]

theorem reducedFormGaussianIVMeasure_eq_exogenous_of_colProj_mul_eq {n p q : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {W : Matrix (Fin n) (Fin q) ℝ} (hcol : colProj W * X = X)
    (β : EuclideanSpace ℝ (Fin p)) (σ_ε σ_X σ_W : ℝ) :
    reducedFormGaussianIVMeasure X W β σ_ε σ_X σ_W =
      exogenousGaussianIVMeasure X W β σ_ε σ_X σ_W := by
  rw [reducedFormGaussianIVMeasure_def, exogenousGaussianIVMeasure_def, hcol]

private noncomputable def meanShiftGaussianKernel {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) :
    Kernel (ObsIdx n p q → ℝ) (ObsIdx n p q → ℝ) :=
  ((Kernel.id : Kernel (ObsIdx n p q → ℝ) (ObsIdx n p q → ℝ)) ×ₖ
    Kernel.const (ObsIdx n p q → ℝ)
      (Measure.pi fun idx ↦ gaussianReal 0 (gaussianIVVar σ_ε σ_X σ_W idx))).map
    (fun z idx ↦ z.1 idx + z.2 idx)

private theorem measurable_add_obs {n p q : ℕ} :
    Measurable (fun z : (ObsIdx n p q → ℝ) × (ObsIdx n p q → ℝ) ↦ fun idx ↦ z.1 idx + z.2 idx) :=
  (continuous_fst.add continuous_snd).measurable

private instance instIsMarkovKernelMeanShiftGaussian {n p q : ℕ} (σ_ε σ_X σ_W : ℝ) :
    IsMarkovKernel (meanShiftGaussianKernel (n := n) (p := p) (q := q) σ_ε σ_X σ_W) :=
  Kernel.IsMarkovKernel.map _ measurable_add_obs

private theorem meanShiftGaussianKernel_apply {n p q : ℕ} (σ_ε σ_X σ_W : ℝ)
    (m : ObsIdx n p q → ℝ) :
    meanShiftGaussianKernel σ_ε σ_X σ_W m =
      Measure.pi fun idx ↦ gaussianReal (m idx) (gaussianIVVar σ_ε σ_X σ_W idx) := by
  dsimp [meanShiftGaussianKernel]
  rw [Kernel.map_apply _ measurable_add_obs, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_add_obs measurable_prodMk_left]
  have hcomp : ((fun z : (ObsIdx n p q → ℝ) × (ObsIdx n p q → ℝ) ↦ fun idx ↦ z.1 idx + z.2 idx) ∘
      Prod.mk m) = fun y idx ↦ m idx + y idx := rfl
  rw [hcomp, Measure.pi_map_pi (f := fun idx r ↦ m idx + r)
    fun _ ↦ (measurable_const.add measurable_id).aemeasurable]
  congr 1; ext idx; rw [gaussianReal_map_const_add, zero_add]

private theorem measurable_gaussianIVMean_mul {n p q : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) :
    Measurable (fun θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
      gaussianIVMean θ.1 W₀ ((M * θ.1).toEuclideanLin θ.2)) := by
  refine measurable_pi_iff.mpr fun idx ↦ ?_
  rcases idx with i | (ij | ij)
  · simp only [gaussianIVMean_inl]
    have hval : (fun θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
        ((M * θ.1).toEuclideanLin θ.2).ofLp i) = fun θ ↦ ∑ j : Fin p,
          (∑ l : Fin n, M i l * θ.1 l j) * (θ.2 : PiLp 2 fun _ : Fin p ↦ ℝ) j := rfl
    rw [hval]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).mul ?_
    · exact measurable_const.mul (measurable_fst.eval_matrix (i := l) (j := j))
    · exact (PiLp.continuous_apply (p := 2) (fun _ : Fin p ↦ ℝ) j).measurable.comp measurable_snd
  · simp only [gaussianIVMean_inr_inl]; exact measurable_fst.eval_matrix (i := ij.1) (j := ij.2)
  · simp only [gaussianIVMean_inr_inr]; exact measurable_const

private theorem measurable_exogenousGaussianIVMean {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ) :
    Measurable (fun θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p) ↦
      gaussianIVMean θ.1 W₀ (θ.1.toEuclideanLin θ.2)) := by
  simpa only [Matrix.one_mul] using measurable_gaussianIVMean_mul (p := p) 1 W₀

/-- Exogenous Markov kernel $(X, \beta) \mapsto \mathrm{exogenousGaussianIVMeasure}\; X\; W_0\;
\beta\; \sigma_\varepsilon\; \sigma_X\; \sigma_W$ on $\mathbb{R}^{n \times p} \times \mathbb{R}^p$.
-/
noncomputable def exogenousGaussianIVKernel {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (σ_ε σ_X σ_W : ℝ) :
    Kernel (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p)) (ObsIdx n p q → ℝ) :=
  (meanShiftGaussianKernel σ_ε σ_X σ_W).comap
    (fun θ ↦ gaussianIVMean θ.1 W₀ (θ.1.toEuclideanLin θ.2))
    (measurable_exogenousGaussianIVMean W₀)

instance instIsMarkovKernelExogenousGaussianIV {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (σ_ε σ_X σ_W : ℝ) : IsMarkovKernel (exogenousGaussianIVKernel (p := p) W₀ σ_ε σ_X σ_W) := by
  rw [exogenousGaussianIVKernel]; infer_instance

@[simp] theorem exogenousGaussianIVKernel_apply {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (σ_ε σ_X σ_W : ℝ) (θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p)) :
    exogenousGaussianIVKernel W₀ σ_ε σ_X σ_W θ =
      exogenousGaussianIVMeasure θ.1 W₀ θ.2 σ_ε σ_X σ_W := by
  rw [exogenousGaussianIVKernel, Kernel.comap_apply, meanShiftGaussianKernel_apply,
    exogenousGaussianIVMeasure_def, gaussianIVMeasure_def]

/-- Endogenous reduced-form Markov kernel $(X, \beta) \mapsto
\mathrm{reducedFormGaussianIVMeasure}\; X\; W_0\; \beta\; \sigma_\varepsilon\; \sigma_X\; \sigma_W$
on $\mathbb{R}^{n \times p} \times \mathbb{R}^p$. -/
noncomputable def reducedFormGaussianIVKernel {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (σ_ε σ_X σ_W : ℝ) :
    Kernel (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p)) (ObsIdx n p q → ℝ) :=
  (meanShiftGaussianKernel σ_ε σ_X σ_W).comap
    (fun θ ↦ gaussianIVMean θ.1 W₀ ((colProj W₀ * θ.1).toEuclideanLin θ.2))
    (measurable_gaussianIVMean_mul (colProj W₀) W₀)

instance instIsMarkovKernelReducedFormGaussianIV {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (σ_ε σ_X σ_W : ℝ) : IsMarkovKernel (reducedFormGaussianIVKernel (p := p) W₀ σ_ε σ_X σ_W) := by
  rw [reducedFormGaussianIVKernel]; infer_instance

@[simp] theorem reducedFormGaussianIVKernel_apply {n p q : ℕ} (W₀ : Matrix (Fin n) (Fin q) ℝ)
    (σ_ε σ_X σ_W : ℝ) (θ : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin p)) :
    reducedFormGaussianIVKernel W₀ σ_ε σ_X σ_W θ =
      reducedFormGaussianIVMeasure θ.1 W₀ θ.2 σ_ε σ_X σ_W := by
  rw [reducedFormGaussianIVKernel, Kernel.comap_apply, meanShiftGaussianKernel_apply,
    reducedFormGaussianIVMeasure_def, gaussianIVMeasure_def]

attribute [local irreducible] exogenousGaussianIVKernel reducedFormGaussianIVKernel

/-- Domain monotonicity of minimax risk along any measurable parameter-space map. -/
theorem minimaxRisk_comap_le {Θ₁ Θ₂ Obs E : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    [MeasurableSpace Obs] [MeasurableSpace E] [SeminormedAddCommGroup E]
    (P : Kernel Θ₂ Obs) (β : Θ₂ → E) {f : Θ₁ → Θ₂} (hf : Measurable f) :
    minimaxRisk (sqEuclideanLoss (β ∘ f)) (P.comap f hf) ≤ minimaxRisk (sqEuclideanLoss β) P := by
  refine le_minimaxRisk_iff.mpr fun κ hκ ↦ ?_
  refine (minimaxRisk_le_iSup_estimatorRisk _ (P.comap f hf) κ).trans (iSup_le fun θ₁ ↦ ?_)
  have heq : estimatorRisk (sqEuclideanLoss (β ∘ f)) (P.comap f hf) κ θ₁ =
      estimatorRisk (sqEuclideanLoss β) P κ (f θ₁) := by
    simp [estimatorRisk_def, Kernel.comp_apply, sqEuclideanLoss_apply]
  rw [heq]; exact le_iSup (estimatorRisk (sqEuclideanLoss β) P κ) (f θ₁)

/-- Subtype inclusion monotonicity of minimax squared Euclidean risk under restricted parameter
sets `p ≤ q`. -/
theorem minimaxRisk_comap_subtype_le {Θ Obs E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Obs] [MeasurableSpace E] [SeminormedAddCommGroup E]
    (K : Kernel Θ Obs) (β : Θ → E) {p q : Θ → Prop} (hpq : ∀ θ, p θ → q θ) :
    minimaxRisk (sqEuclideanLoss fun θ : Subtype p ↦ β θ.1)
        (K.comap Subtype.val measurable_subtype_coe) ≤
      minimaxRisk (sqEuclideanLoss fun θ : Subtype q ↦ β θ.1)
        (K.comap Subtype.val measurable_subtype_coe) := by
  let incl : Subtype p → Subtype q := fun θ ↦ ⟨θ.1, hpq θ.1 θ.2⟩
  have hincl : Measurable incl := measurable_subtype_coe.subtype_mk
  have hK : K.comap (Subtype.val : Subtype p → Θ) measurable_subtype_coe =
      (K.comap (Subtype.val : Subtype q → Θ) measurable_subtype_coe).comap incl hincl :=
    Kernel.ext fun _ ↦ by simp [incl]
  rw [hK]; exact minimaxRisk_comap_le _ (fun θ : Subtype q ↦ β θ.1) hincl

private theorem frobenius_norm_sq_eq {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num

/-- Finiteness of KL divergence between two Gaussian IV laws with positive noise scales. -/
theorem klDiv_gaussianIVMeasure_ne_top {n p q : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin q) ℝ) (μY₁ μY₂ : EuclideanSpace ℝ (Fin n))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
      (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W) ≠ ⊤ := by
  rw [gaussianIVMeasure_def, gaussianIVMeasure_def]
  exact klDiv_pi_gaussianReal_ne_top _ _ (gaussianIVVar_ne_zero hε hX hW)
    (gaussianIVVar_ne_zero hε hX hW)

/-- **Exact Frobenius-Euclidean KL formula** (`A_proofs.tex:486`):
$D_{\mathrm{KL}}(P_1 \| P_2) = \frac{\|\mu_{Y,1} - \mu_{Y,2}\|_2^2}{2 \sigma_\varepsilon^2} +
\frac{\|X_1 - X_2\|_{\mathrm{Fr}}^2}{2 \sigma_X^2} +
\frac{\|W_1 - W_2\|_{\mathrm{Fr}}^2}{2 \sigma_W^2}$. -/
theorem toReal_klDiv_gaussianIVMeasure {n p q : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin q) ℝ) (μY₁ μY₂ : EuclideanSpace ℝ (Fin n))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    (klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)).toReal =
      ‖μY₁ - μY₂‖ ^ 2 / (2 * σ_ε ^ 2) + ‖X₁ - X₂‖ ^ 2 / (2 * σ_X ^ 2) +
        ‖W₁ - W₂‖ ^ 2 / (2 * σ_W ^ 2) := by
  have hv := gaussianIVVar_ne_zero (n := n) (p := p) (q := q) hε hX hW
  rw [gaussianIVMeasure_def, gaussianIVMeasure_def, toReal_klDiv_pi_gaussianReal _ _ hv hv,
    Finset.mul_sum]
  have hterm : ∀ idx : ObsIdx n p q,
      2⁻¹ * (Real.log ((gaussianIVVar σ_ε σ_X σ_W idx : ℝ) / gaussianIVVar σ_ε σ_X σ_W idx) +
        ((gaussianIVVar σ_ε σ_X σ_W idx : ℝ) +
          (gaussianIVMean X₁ W₁ μY₁ idx - gaussianIVMean X₂ W₂ μY₂ idx) ^ 2) /
          gaussianIVVar σ_ε σ_X σ_W idx - 1) =
      (gaussianIVMean X₁ W₁ μY₁ idx - gaussianIVMean X₂ W₂ μY₂ idx) ^ 2 /
        (2 * (gaussianIVVar σ_ε σ_X σ_W idx : ℝ)) := fun idx ↦ by
    have hv_pos : (0 : ℝ) < gaussianIVVar σ_ε σ_X σ_W idx :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv idx))
    rw [div_self hv_pos.ne', Real.log_one, zero_add]; field_simp [hv_pos.ne']; ring
  simp_rw [hterm]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [gaussianIVMean_inl, gaussianIVMean_inr_inl, gaussianIVMean_inr_inr,
    gaussianIVVar_inl, gaussianIVVar_inr_inl, gaussianIVVar_inr_inr,
    Real.coe_toNNReal _ (sq_nonneg _), ← Finset.sum_div]
  rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq (X₁ - X₂), frobenius_norm_sq_eq (W₁ - W₂),
    add_assoc]
  simp only [Real.norm_eq_abs, sq_abs]; rfl

theorem toReal_klDiv_exogenousGaussianIVMeasure {n p q : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin q) ℝ) (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    (klDiv (exogenousGaussianIVMeasure X₁ W₁ β₁ σ_ε σ_X σ_W)
        (exogenousGaussianIVMeasure X₂ W₂ β₂ σ_ε σ_X σ_W)).toReal =
      ‖X₁.toEuclideanLin β₁ - X₂.toEuclideanLin β₂‖ ^ 2 / (2 * σ_ε ^ 2) +
        ‖X₁ - X₂‖ ^ 2 / (2 * σ_X ^ 2) + ‖W₁ - W₂‖ ^ 2 / (2 * σ_W ^ 2) :=
  toReal_klDiv_gaussianIVMeasure X₁ X₂ W₁ W₂ _ _ hε hX hW

theorem toReal_klDiv_reducedFormGaussianIVMeasure {n p q : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin q) ℝ) (β₁ β₂ : EuclideanSpace ℝ (Fin p))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    (klDiv (reducedFormGaussianIVMeasure X₁ W₁ β₁ σ_ε σ_X σ_W)
        (reducedFormGaussianIVMeasure X₂ W₂ β₂ σ_ε σ_X σ_W)).toReal =
      ‖(colProj W₁ * X₁).toEuclideanLin β₁ - (colProj W₂ * X₂).toEuclideanLin β₂‖ ^ 2 /
        (2 * σ_ε ^ 2) + ‖X₁ - X₂‖ ^ 2 / (2 * σ_X ^ 2) + ‖W₁ - W₂‖ ^ 2 / (2 * σ_W ^ 2) :=
  toReal_klDiv_gaussianIVMeasure X₁ X₂ W₁ W₂ _ _ hε hX hW

theorem klDiv_gaussianIVMeasure_symm {n p q : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin q) ℝ) (μY₁ μY₂ : EuclideanSpace ℝ (Fin n))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W) =
      klDiv (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W) := by
  rw [← ENNReal.ofReal_toReal (klDiv_gaussianIVMeasure_ne_top X₁ X₂ W₁ W₂ μY₁ μY₂ hε hX hW),
    ← ENNReal.ofReal_toReal (klDiv_gaussianIVMeasure_ne_top X₂ X₁ W₂ W₁ μY₂ μY₁ hε hX hW),
    toReal_klDiv_gaussianIVMeasure _ _ _ _ _ _ hε hX hW,
    toReal_klDiv_gaussianIVMeasure _ _ _ _ _ _ hε hX hW,
    norm_sub_rev μY₁ μY₂, norm_sub_rev X₁ X₂, norm_sub_rev W₁ W₂]

private noncomputable def mahalanobisVec {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (μY : EuclideanSpace ℝ (Fin n)) (σ_ε σ_X σ_W : ℝ) :
    EuclideanSpace ℝ (ObsIdx n p q) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl i => μY.ofLp i / σ_ε
    | Sum.inr (Sum.inl ij) => X ij.1 ij.2 / σ_X
    | Sum.inr (Sum.inr ij) => W ij.1 ij.2 / σ_W

private theorem norm_sq_mahalanobisVec_sub {n p q : ℕ} (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ)
    (W₁ W₂ : Matrix (Fin n) (Fin q) ℝ) (μY₁ μY₂ : EuclideanSpace ℝ (Fin n))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    ‖mahalanobisVec X₁ W₁ μY₁ σ_ε σ_X σ_W - mahalanobisVec X₂ W₂ μY₂ σ_ε σ_X σ_W‖ ^ 2 =
      2 * (klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)).toReal := by
  rw [toReal_klDiv_gaussianIVMeasure _ _ _ _ _ _ hε hX hW, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mahalanobisVec, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
    ← sub_div, div_pow, ← Finset.sum_div]
  rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq (X₁ - X₂), frobenius_norm_sq_eq (W₁ - W₂)]
  simp only [PiLp.sub_apply, Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
  have hε2 : σ_ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  have hX2 : σ_X ^ 2 ≠ 0 := (sq_pos_of_pos hX).ne'
  have hW2 : σ_W ^ 2 ≠ 0 := (sq_pos_of_pos hW).ne'
  field_simp [hε2, hX2, hW2]; ring

/-- **Mahalanobis metric triangle inequality** (`A_proofs.tex:565-569`): for fixed variances,
$\sqrt{2 D_{\mathrm{KL}}}$ is a metric and satisfies the triangle inequality. -/
theorem sqrt_two_mul_toReal_klDiv_gaussianIVMeasure_triangle {n p q : ℕ}
    (X₁ X₂ X₃ : Matrix (Fin n) (Fin p) ℝ) (W₁ W₂ W₃ : Matrix (Fin n) (Fin q) ℝ)
    (μY₁ μY₂ μY₃ : EuclideanSpace ℝ (Fin n)) {σ_ε σ_X σ_W : ℝ}
    (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    Real.sqrt (2 * (klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₃ W₃ μY₃ σ_ε σ_X σ_W)).toReal) ≤
      Real.sqrt (2 * (klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)).toReal) +
      Real.sqrt (2 * (klDiv (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₃ W₃ μY₃ σ_ε σ_X σ_W)).toReal) := by
  rw [← norm_sq_mahalanobisVec_sub X₁ X₃ W₁ W₃ μY₁ μY₃ hε hX hW,
    ← norm_sq_mahalanobisVec_sub X₁ X₂ W₁ W₂ μY₁ μY₂ hε hX hW,
    ← norm_sq_mahalanobisVec_sub X₂ X₃ W₂ W₃ μY₂ μY₃ hε hX hW,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **Quadratic KL doubling inequality** (`A_proofs.tex:562`):
$D_{\mathrm{KL}}(P_1 \| P_3) \le 2 D_{\mathrm{KL}}(P_1 \| P_2) + 2 D_{\mathrm{KL}}(P_2 \| P_3)$. -/
theorem toReal_klDiv_gaussianIVMeasure_le_two_mul_add {n p q : ℕ}
    (X₁ X₂ X₃ : Matrix (Fin n) (Fin p) ℝ) (W₁ W₂ W₃ : Matrix (Fin n) (Fin q) ℝ)
    (μY₁ μY₂ μY₃ : EuclideanSpace ℝ (Fin n)) {σ_ε σ_X σ_W : ℝ}
    (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    (klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₃ W₃ μY₃ σ_ε σ_X σ_W)).toReal ≤
      2 * (klDiv (gaussianIVMeasure X₁ W₁ μY₁ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)).toReal +
      2 * (klDiv (gaussianIVMeasure X₂ W₂ μY₂ σ_ε σ_X σ_W)
        (gaussianIVMeasure X₃ W₃ μY₃ σ_ε σ_X σ_W)).toReal := by
  have h13 := norm_sq_mahalanobisVec_sub X₁ X₃ W₁ W₃ μY₁ μY₃ hε hX hW
  have h12 := norm_sq_mahalanobisVec_sub X₁ X₂ W₁ W₂ μY₁ μY₂ hε hX hW
  have h23 := norm_sq_mahalanobisVec_sub X₂ X₃ W₂ W₃ μY₂ μY₃ hε hX hW
  set v₁ := mahalanobisVec X₁ W₁ μY₁ σ_ε σ_X σ_W
  set v₂ := mahalanobisVec X₂ W₂ μY₂ σ_ε σ_X σ_W
  set v₃ := mahalanobisVec X₃ W₃ μY₃ σ_ε σ_X σ_W
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub v₁ v₂ v₃) 2
  nlinarith [sq_nonneg (‖v₁ - v₂‖ - ‖v₂ - v₃‖)]

/-- Exact KL minimum and global optimality (`A_proofs.tex:505-509, 549`) of `klOptCovariate`
against the anchor law $P^0 = \mathrm{gaussianIVMeasure}\; X_0\; W_0\; 0$. -/
theorem toReal_klDiv_klOptCovariate_eq_and_le {n p q : ℕ} (X₀ X : Matrix (Fin n) (Fin p) ℝ)
    (W₀ : Matrix (Fin n) (Fin q) ℝ) (β : EuclideanSpace ℝ (Fin p))
    {σ_ε σ_X σ_W : ℝ} (hε : 0 < σ_ε) (hX : 0 < σ_X) (hW : 0 < σ_W) :
    (klDiv (reducedFormGaussianIVMeasure (klOptCovariate X₀ W₀ β σ_ε σ_X) W₀ β σ_ε σ_X σ_W)
        (gaussianIVMeasure X₀ W₀ 0 σ_ε σ_X σ_W)).toReal =
      (1 / 2) * (‖(colProj W₀ * X₀).toEuclideanLin β‖ ^ 2 / (σ_ε ^ 2 + σ_X ^ 2 * ‖β‖ ^ 2)) ∧
    (klDiv (reducedFormGaussianIVMeasure (klOptCovariate X₀ W₀ β σ_ε σ_X) W₀ β σ_ε σ_X σ_W)
        (gaussianIVMeasure X₀ W₀ 0 σ_ε σ_X σ_W)).toReal ≤
      (klDiv (reducedFormGaussianIVMeasure X W₀ β σ_ε σ_X σ_W)
        (gaussianIVMeasure X₀ W₀ 0 σ_ε σ_X σ_W)).toReal := by
  rw [reducedFormGaussianIVMeasure_def, reducedFormGaussianIVMeasure_def,
    toReal_klDiv_gaussianIVMeasure _ _ _ _ _ _ hε hX hW,
    toReal_klDiv_gaussianIVMeasure _ _ _ _ _ _ hε hX hW,
    sub_zero, sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, add_zero]
  exact ⟨klOptCovariate_objective_eq X₀ W₀ β hε hX, klOptCovariate_le_of_any X₀ X W₀ β hε hX⟩

end Papers.arxiv_2512_22697
