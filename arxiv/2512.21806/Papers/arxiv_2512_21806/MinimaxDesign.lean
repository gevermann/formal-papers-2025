module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas P. Wiens, "Minimum Variance Designs
   With Constrained Maximum Bias", arXiv:2512.21806 (v6), https://arxiv.org/abs/2512.21806.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2512_21806.BoundedLossDesigns

/-!
# Minimax Robustness of Experimental Designs under Model Misspecification

This module formalizes Section 2 (`\label{section: minimax}`) of Douglas P. Wiens, *Minimum
Variance Designs With Constrained Maximum Bias* (`arXiv:2512.21806v6`), connecting the
general measure-theoretic formulation to `ProbabilityTheory.DiscreteDesign` and
`ProbabilityTheory.infoMatrix` from `PaperLib.Statistics.OptimalDesign.Basic`.

## Main declarations

* `Papers.«arxiv-2512.21806».bgInfoMatrix`: Background regressor Gram matrix $\boldsymbol{A}$.
* `Papers.«arxiv-2512.21806».targetParam`, `Papers.«arxiv-2512.21806».misspecRemainder`:
  Best $L^2(\mu)$-linear approximation parameter $\boldsymbol{\theta}$ (`\ref{theta def}`) and
  misspecification remainder $\psi(\boldsymbol{x})$.
* `Papers.«arxiv-2512.21806».integral_mul_misspecRemainder_eq_zero`,
  `Papers.«arxiv-2512.21806».le_integral_sub_dotProduct_sq`: Orthogonality (`\ref{orthogonality}`)
  and $L^2(\mu)$-optimality of $\boldsymbol{\theta}$ (`\ref{theta def}`).
* `Papers.«arxiv-2512.21806».designInfoMatrix`, `Papers.«arxiv-2512.21806».designBiasVec`:
  Design information matrix $\boldsymbol{M}_\xi$ and bias vector $\boldsymbol{b}_{\psi,\xi}$,
  with bridge `Papers.«arxiv-2512.21806».designInfoMatrix_toMeasure_eq_infoMatrix` to
  `ProbabilityTheory.infoMatrix`.
* `Papers.«arxiv-2512.21806».estMseMatrix`, `Papers.«arxiv-2512.21806».predMse`,
  `Papers.«arxiv-2512.21806».imse`, `Papers.«arxiv-2512.21806».integral_predMse_eq_imse`:
  Parameter MSE matrix, prediction MSE, and integrated MSE formula (`\ref{imse}`).
* `Papers.«arxiv-2512.21806».IsUnitMisspec`, `Papers.«arxiv-2512.21806».condBias`,
  `Papers.«arxiv-2512.21806».imse_rescale_eq`, `Papers.«arxiv-2512.21806».varLoss`,
  `Papers.«arxiv-2512.21806».maxBiasLoss`, `Papers.«arxiv-2512.21806».one_le_condBias`,
  `Papers.«arxiv-2512.21806».maxBiasLoss_uniform_eq_one`: Rescaled bias (`\ref{conditional bias}`),
  $\mathrm{VAR}(\xi)$, $\mathrm{MAXBIAS}(\xi)$, and Lemma 1 uniform optimality.

## Source correspondence

From `boundedloss.tex` (`arXiv:2512.21806v6`):

* `\label{theta def}` & `\label{orthogonality}` (lines 130–155): `targetParam`,
  `misspecRemainder`, `integral_mul_misspecRemainder_eq_zero`, `le_integral_sub_dotProduct_sq`.
* `\label{imse}` (lines 158–203): `designInfoMatrix`, `designBiasVec`, `estMseMatrix`,
  `predMse`, `imse`, `integral_predMse_eq_imse`.
* `\label{conditional bias}` (lines 204–230): `IsUnitMisspec`, `condBias`, `imse_rescale_eq`,
  `varLoss`, `maxBiasLoss`, `one_le_condBias`, `maxBiasLoss_uniform_eq_one`.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2512_21806

private lemma integrable_finset_sum_aux {X κ : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) {g : κ → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x :=
      funext fun x ↦ Finset.sum_insert hat
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {X κ : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset κ) {g : κ → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ x, ∑ i ∈ s, g i x ∂μ) = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x :=
      funext fun x ↦ Finset.sum_insert hat
    rw [hfun, integral_add (hg a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert hat]

private lemma dotProduct_inv_mulVec_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M A : Matrix ι ι ℝ} (hM : Mᵀ = M) (b : ι → ℝ) :
    b ⬝ᵥ (M⁻¹ *ᵥ (A *ᵥ (M⁻¹ *ᵥ b))) = (M⁻¹ *ᵥ b) ⬝ᵥ (A *ᵥ (M⁻¹ *ᵥ b)) := by
  have hMinv : M⁻¹ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM]
  set w : ι → ℝ := A *ᵥ (M⁻¹ *ᵥ b)
  simp only [dotProduct, Matrix.mulVec]
  calc
    ∑ i, b i * ∑ k, M⁻¹ i k * w k = ∑ i, ∑ k, b i * (M⁻¹ i k * w k) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    _ = ∑ k, ∑ i, b i * (M⁻¹ i k * w k) := Finset.sum_comm
    _ = ∑ k, (∑ i, M⁻¹ k i * b i) * w k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hki : M⁻¹ k i = M⁻¹ i k := congrFun (congrFun hMinv i) k
      rw [hki]; ring

section BasicMatrices

variable {X ι : Type*} [MeasurableSpace X]

/-- The background regressor information matrix $\boldsymbol{A}$ with entries
$A_{ij} = \int_{\mathcal{X}} f_i(\boldsymbol{x}) f_j(\boldsymbol{x})\,\mu(d\boldsymbol{x})$. -/
@[expose] noncomputable def bgInfoMatrix (μ : Measure X) (f : X → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x, f x i * f x j ∂μ

theorem bgInfoMatrix_def (μ : Measure X) (f : X → ι → ℝ) :
    bgInfoMatrix μ f = Matrix.of fun i j ↦ ∫ x, f x i * f x j ∂μ := rfl

@[simp]
theorem bgInfoMatrix_apply (μ : Measure X) (f : X → ι → ℝ) (i j : ι) :
    bgInfoMatrix μ f i j = ∫ x, f x i * f x j ∂μ := rfl

theorem bgInfoMatrix_transpose (μ : Measure X) (f : X → ι → ℝ) :
    (bgInfoMatrix μ f)ᵀ = bgInfoMatrix μ f := by
  ext i j
  simp only [Matrix.transpose_apply, bgInfoMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

theorem bgInfoMatrix_isHermitian (μ : Measure X) (f : X → ι → ℝ) :
    (bgInfoMatrix μ f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact bgInfoMatrix_transpose μ f

/-- The design information matrix $\boldsymbol{M}_\xi$ with entries
$\int_{\mathcal{X}} f_i(\boldsymbol{x}) f_j(\boldsymbol{x})\,\xi(d\boldsymbol{x})$. -/
@[expose] noncomputable def designInfoMatrix (ξ : Measure X) (f : X → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x, f x i * f x j ∂ξ

theorem designInfoMatrix_def (ξ : Measure X) (f : X → ι → ℝ) :
    designInfoMatrix ξ f = Matrix.of fun i j ↦ ∫ x, f x i * f x j ∂ξ := rfl

@[simp]
theorem designInfoMatrix_apply (ξ : Measure X) (f : X → ι → ℝ) (i j : ι) :
    designInfoMatrix ξ f i j = ∫ x, f x i * f x j ∂ξ := rfl

theorem designInfoMatrix_transpose (ξ : Measure X) (f : X → ι → ℝ) :
    (designInfoMatrix ξ f)ᵀ = designInfoMatrix ξ f := by
  ext i j
  simp only [Matrix.transpose_apply, designInfoMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

theorem designInfoMatrix_isHermitian (ξ : Measure X) (f : X → ι → ℝ) :
    (designInfoMatrix ξ f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact designInfoMatrix_transpose ξ f

/-- Bridge connecting `designInfoMatrix` on a finitely supported
`ProbabilityTheory.DiscreteDesign` to `ProbabilityTheory.infoMatrix` from
`PaperLib.Statistics.OptimalDesign.Basic`. -/
theorem designInfoMatrix_toMeasure_eq_infoMatrix [MeasurableSingletonClass X]
    (ξ : ProbabilityTheory.DiscreteDesign X) (f : X → ι → ℝ) :
    designInfoMatrix ξ.toMeasure f = ProbabilityTheory.infoMatrix f ξ := by
  ext i j
  rw [designInfoMatrix_apply, ProbabilityTheory.DiscreteDesign.integral_toMeasure,
    ProbabilityTheory.infoMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [ProbabilityTheory.elemInfoMatrix_apply]

/-- The design bias vector $\boldsymbol{b}_{\psi,\xi}$ with coordinates
$\int_{\mathcal{X}} f_i(\boldsymbol{x})\psi(\boldsymbol{x})\,\xi(d\boldsymbol{x})$. -/
@[expose] noncomputable def designBiasVec (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ) : ι → ℝ :=
  fun i ↦ ∫ x, f x i * ψ x ∂ξ

theorem designBiasVec_def (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ) :
    designBiasVec ξ f ψ = fun i ↦ ∫ x, f x i * ψ x ∂ξ := rfl

@[simp]
theorem designBiasVec_apply (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ) (i : ι) :
    designBiasVec ξ f ψ i = ∫ x, f x i * ψ x ∂ξ := rfl

theorem designBiasVec_toMeasure_eq_sum [MeasurableSingletonClass X]
    (ξ : ProbabilityTheory.DiscreteDesign X) (f : X → ι → ℝ) (ψ : X → ℝ) (i : ι) :
    designBiasVec ξ.toMeasure f ψ i = ∑ x ∈ ξ.support, ξ x * (f x i * ψ x) := by
  rw [designBiasVec_apply, ProbabilityTheory.DiscreteDesign.integral_toMeasure]
  simp [smul_eq_mul]

/-- Normalized misspecification perturbation $\psi_0$ satisfying `\ref{orthogonality}` and
$\int_{\mathcal{X}} \psi_0(\boldsymbol{x})^2\,\mu(d\boldsymbol{x}) = 1$. -/
@[expose] def IsUnitMisspec (μ : Measure X) (f : X → ι → ℝ) (ψ₀ : X → ℝ) : Prop :=
  (∀ i, ∫ x, f x i * ψ₀ x ∂μ = 0) ∧ ∫ x, ψ₀ x ^ 2 ∂μ = 1

theorem isUnitMisspec_def (μ : Measure X) (f : X → ι → ℝ) (ψ₀ : X → ℝ) :
    IsUnitMisspec μ f ψ₀ ↔
      (∀ i, ∫ x, f x i * ψ₀ x ∂μ = 0) ∧ ∫ x, ψ₀ x ^ 2 ∂μ = 1 := Iff.rfl

end BasicMatrices

section FiniteIndex

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

/-- The $L^2(\mu)$-projection target parameter (`\ref{theta def}`)
$\boldsymbol{\theta} = \boldsymbol{A}^{-1} \int_{\mathcal{X}}
\boldsymbol{f}(\boldsymbol{x}) m(\boldsymbol{x})\,\mu(d\boldsymbol{x})$
where $m(\boldsymbol{x}) = E[Y(\boldsymbol{x})]$. -/
@[expose] noncomputable def targetParam (μ : Measure X) (f : X → ι → ℝ) (m : X → ℝ) : ι → ℝ :=
  (bgInfoMatrix μ f)⁻¹ *ᵥ (fun i ↦ ∫ x, f x i * m x ∂μ)

theorem targetParam_def (μ : Measure X) (f : X → ι → ℝ) (m : X → ℝ) :
    targetParam μ f m = (bgInfoMatrix μ f)⁻¹ *ᵥ (fun i ↦ ∫ x, f x i * m x ∂μ) := rfl

/-- The model misspecification remainder
$\psi(\boldsymbol{x}) = m(\boldsymbol{x}) - \boldsymbol{f}'(\boldsymbol{x})\boldsymbol{\theta}$. -/
@[expose] noncomputable def misspecRemainder (μ : Measure X) (f : X → ι → ℝ) (m : X → ℝ)
    (x : X) : ℝ :=
  m x - f x ⬝ᵥ targetParam μ f m

theorem misspecRemainder_def (μ : Measure X) (f : X → ι → ℝ) (m : X → ℝ) (x : X) :
    misspecRemainder μ f m x = m x - f x ⬝ᵥ targetParam μ f m := rfl

/-- **Orthogonality condition (`\ref{orthogonality}`)**: when $\boldsymbol{A}$ is positive
definite,
$\int_{\mathcal{X}} \boldsymbol{f}(\boldsymbol{x})\psi(\boldsymbol{x})\,\mu(d\boldsymbol{x})
= \boldsymbol{0}$. -/
theorem integral_mul_misspecRemainder_eq_zero {μ : Measure X} {f : X → ι → ℝ} {m : X → ℝ}
    (hA : (bgInfoMatrix μ f).PosDef)
    (hm : ∀ i, Integrable (fun x ↦ f x i * m x) μ)
    (hf : ∀ i j, Integrable (fun x ↦ f x i * f x j) μ) (i : ι) :
    ∫ x, f x i * misspecRemainder μ f m x ∂μ = 0 := by
  let θ := targetParam μ f m
  have hexp : (fun x ↦ f x i * misspecRemainder μ f m x) =
      fun x ↦ f x i * m x - ∑ j : ι, (f x i * f x j) * θ j := by
    ext x
    change f x i * (m x - f x ⬝ᵥ θ) = f x i * m x - ∑ j : ι, (f x i * f x j) * θ j
    simp only [dotProduct]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp,
    integral_sub (hm i) (integrable_finset_sum_aux Finset.univ fun j _ ↦ (hf i j).mul_const _),
    integral_finset_sum_aux Finset.univ fun j _ ↦ (hf i j).mul_const _]
  have hsum : (∑ j : ι, ∫ x, (f x i * f x j) * θ j ∂μ) = (bgInfoMatrix μ f *ᵥ θ) i := by
    simp only [integral_mul_const, Matrix.mulVec, dotProduct, bgInfoMatrix_apply]
  rw [hsum]
  have hmul : bgInfoMatrix μ f *ᵥ θ = fun k ↦ ∫ x, f x k * m x ∂μ := by
    dsimp [θ, targetParam]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
      Matrix.one_mulVec]
  rw [hmul, sub_self]

/-- **Pythagoras decomposition for $L^2(\mu)$-projection (`\ref{theta def}`)**:
$\int_{\mathcal{X}} (m(\boldsymbol{x}) - \boldsymbol{f}'(\boldsymbol{x})\boldsymbol{\eta})^2
\,\mu(d\boldsymbol{x}) =
\int_{\mathcal{X}} \psi(\boldsymbol{x})^2\,\mu(d\boldsymbol{x}) +
(\boldsymbol{\eta} - \boldsymbol{\theta})'\boldsymbol{A}
(\boldsymbol{\eta} - \boldsymbol{\theta})$. -/
theorem integral_sub_dotProduct_sq_eq {μ : Measure X} {f : X → ι → ℝ} {m : X → ℝ}
    (hA : (bgInfoMatrix μ f).PosDef)
    (hm2 : Integrable (fun x ↦ m x ^ 2) μ)
    (hmf : ∀ i, Integrable (fun x ↦ f x i * m x) μ)
    (hff : ∀ i j, Integrable (fun x ↦ f x i * f x j) μ) (η : ι → ℝ) :
    ∫ x, (m x - f x ⬝ᵥ η) ^ 2 ∂μ =
      ∫ x, misspecRemainder μ f m x ^ 2 ∂μ +
        (η - targetParam μ f m) ⬝ᵥ (bgInfoMatrix μ f *ᵥ (η - targetParam μ f m)) := by
  let θ := targetParam μ f m
  let δ := η - θ
  have hψ_sq : Integrable (fun x ↦ misspecRemainder μ f m x ^ 2) μ := by
    have h1 : (fun x ↦ misspecRemainder μ f m x ^ 2) =
        fun x ↦ m x ^ 2 - 2 * ∑ i, θ i * (f x i * m x) +
          ∑ i, ∑ j, (θ i * θ j) * (f x i * f x j) := by
      ext x
      change (m x - f x ⬝ᵥ θ) ^ 2 = _
      simp only [dotProduct, sq]
      rw [sub_mul, mul_sub, mul_sub, Finset.mul_sum, Finset.sum_mul]
      have hsq_sum : (∑ i, f x i * θ i) * ∑ j, f x j * θ j =
          ∑ i, ∑ j, (θ i * θ j) * (f x i * f x j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hlin1 : ∑ i, m x * (f x i * θ i) = ∑ i, θ i * (f x i * m x) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have hlin2 : ∑ i, (f x i * θ i) * m x = ∑ i, θ i * (f x i * m x) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq_sum, hlin1, hlin2]
      ring
    rw [h1]
    refine (hm2.sub
      ((integrable_finset_sum_aux Finset.univ fun i _ ↦ (hmf i).const_mul _).const_mul 2)).add
      (integrable_finset_sum_aux Finset.univ fun i _ ↦
        integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _)
  have hrem_int : ∀ i, Integrable (fun x ↦ f x i * misspecRemainder μ f m x) μ := by
    intro i
    have h2 : (fun x ↦ f x i * misspecRemainder μ f m x) =
        fun x ↦ f x i * m x - ∑ j, θ j * (f x i * f x j) := by
      ext x
      change f x i * (m x - f x ⬝ᵥ θ) = _
      simp only [dotProduct]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2]
    exact (hmf i).sub (integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _)
  have hcross_int : Integrable (fun x ↦ 2 * ∑ i, δ i * (f x i * misspecRemainder μ f m x)) μ :=
    (integrable_finset_sum_aux Finset.univ fun i _ ↦ (hrem_int i).const_mul _).const_mul 2
  have hquad_int : Integrable (fun x ↦ ∑ i, ∑ j, (δ i * δ j) * (f x i * f x j)) μ :=
    integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _
  have hexp : (fun x ↦ (m x - f x ⬝ᵥ η) ^ 2) =
      fun x ↦ (misspecRemainder μ f m x ^ 2 -
        2 * ∑ i, δ i * (f x i * misspecRemainder μ f m x)) +
        ∑ i, ∑ j, (δ i * δ j) * (f x i * f x j) := by
    ext x
    have hm_sub : m x - f x ⬝ᵥ η = misspecRemainder μ f m x - f x ⬝ᵥ δ := by
      change m x - f x ⬝ᵥ η = (m x - f x ⬝ᵥ θ) - f x ⬝ᵥ (η - θ)
      simp only [dotProduct, Pi.sub_apply]
      have hlin : ∑ i, f x i * (η i - θ i) = ∑ i, f x i * η i - ∑ i, f x i * θ i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rw [hm_sub]
    simp only [dotProduct, sq]
    rw [sub_mul, mul_sub, mul_sub, Finset.mul_sum, Finset.sum_mul]
    have hsq_sum : (∑ i, f x i * δ i) * ∑ j, f x j * δ j =
        ∑ i, ∑ j, (δ i * δ j) * (f x i * f x j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hlin1 : ∑ i, misspecRemainder μ f m x * (f x i * δ i) =
        ∑ i, δ i * (f x i * misspecRemainder μ f m x) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hlin2 : ∑ i, (f x i * δ i) * misspecRemainder μ f m x =
        ∑ i, δ i * (f x i * misspecRemainder μ f m x) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq_sum, hlin1, hlin2]
    ring
  have hsub_int : Integrable (fun x ↦ misspecRemainder μ f m x ^ 2 -
      2 * ∑ i, δ i * (f x i * misspecRemainder μ f m x)) μ := hψ_sq.sub hcross_int
  rw [hexp, integral_add hsub_int hquad_int, integral_sub hψ_sq hcross_int]
  have hcross0 : ∫ x, 2 * ∑ i, δ i * (f x i * misspecRemainder μ f m x) ∂μ = 0 := by
    rw [integral_const_mul,
      integral_finset_sum_aux Finset.univ fun i _ ↦ (hrem_int i).const_mul _]
    simp only [integral_const_mul, integral_mul_misspecRemainder_eq_zero hA hmf hff, mul_zero,
      Finset.sum_const_zero]
  have hquad_eq : (∫ x, ∑ i, ∑ j, (δ i * δ j) * (f x i * f x j) ∂μ) =
      δ ⬝ᵥ (bgInfoMatrix μ f *ᵥ δ) := by
    rw [integral_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _]
    simp only [dotProduct, Matrix.mulVec, bgInfoMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    ring
  rw [hcross0, sub_zero, hquad_eq]

/-- **Target parameter optimality (`\ref{theta def}`)**:
$\boldsymbol{\theta} = \mathrm{targetParam}\;\mu\;f\;m$ minimizes
$\boldsymbol{\eta} \mapsto \int_{\mathcal{X}}
(m(\boldsymbol{x}) - \boldsymbol{f}'(\boldsymbol{x})\boldsymbol{\eta})^2\,\mu(d\boldsymbol{x})$. -/
theorem le_integral_sub_dotProduct_sq {μ : Measure X} {f : X → ι → ℝ} {m : X → ℝ}
    (hA : (bgInfoMatrix μ f).PosDef)
    (hm2 : Integrable (fun x ↦ m x ^ 2) μ)
    (hmf : ∀ i, Integrable (fun x ↦ f x i * m x) μ)
    (hff : ∀ i j, Integrable (fun x ↦ f x i * f x j) μ) (η : ι → ℝ) :
    ∫ x, misspecRemainder μ f m x ^ 2 ∂μ ≤ ∫ x, (m x - f x ⬝ᵥ η) ^ 2 ∂μ := by
  rw [integral_sub_dotProduct_sq_eq hA hm2 hmf hff η]
  have hnn : 0 ≤ (η - targetParam μ f m) ⬝ᵥ (bgInfoMatrix μ f *ᵥ (η - targetParam μ f m)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (η - targetParam μ f m)
  linarith

/-! ### Estimator MSE Matrix, Pointwise Prediction MSE, and IMSE (`\ref{imse}`) -/

/-- The mean squared error matrix of the least-squares estimator $\hat{\boldsymbol{\theta}}$:
$\mathrm{MSE}[\hat{\boldsymbol{\theta}}] = (\sigma_\varepsilon^2 / n)\boldsymbol{M}_\xi^{-1} +
\boldsymbol{M}_\xi^{-1}\boldsymbol{b}_{\psi,\xi}
\boldsymbol{b}_{\psi,\xi}'\boldsymbol{M}_\xi^{-1}$. -/
@[expose] noncomputable def estMseMatrix (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ)
    (σSq : ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  (σSq / n) • (designInfoMatrix ξ f)⁻¹ +
    Matrix.vecMulVec ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ)
      ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ)

theorem estMseMatrix_def (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ) (σSq : ℝ) (n : ℕ) :
    estMseMatrix ξ f ψ σSq n =
      (σSq / n) • (designInfoMatrix ξ f)⁻¹ +
        Matrix.vecMulVec ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ)
          ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ) := rfl

/-- The pointwise mean squared error of the predicted response $\hat{Y}(\boldsymbol{x})$:
$\mathrm{MSE}[\hat{Y}(\boldsymbol{x})] = (\sigma_\varepsilon^2 / n)\boldsymbol{f}'(\boldsymbol{x})
\boldsymbol{M}_\xi^{-1}\boldsymbol{f}(\boldsymbol{x})
+ (\boldsymbol{f}'(\boldsymbol{x})\boldsymbol{M}_\xi^{-1}\boldsymbol{b}_{\psi,\xi})^2
+ \psi^2(\boldsymbol{x})$. -/
@[expose] noncomputable def predMse (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ)
    (σSq : ℝ) (n : ℕ) (x : X) : ℝ :=
  (σSq / n) * (f x ⬝ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ f x)) +
    (f x ⬝ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ)) ^ 2 + ψ x ^ 2

theorem predMse_def (ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ) (σSq : ℝ) (n : ℕ) (x : X) :
    predMse ξ f ψ σSq n x =
      (σSq / n) * (f x ⬝ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ f x)) +
        (f x ⬝ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ)) ^ 2 + ψ x ^ 2 := rfl

/-- The integrated mean squared error (`\ref{imse}`) of the predictions with respect to $\mu$:
$\mathrm{IMSE}(\xi \mid \psi) = (\sigma_\varepsilon^2 / n)
\mathrm{tr}(\boldsymbol{A}\boldsymbol{M}_\xi^{-1}) + \boldsymbol{b}_{\psi,\xi}'
\boldsymbol{M}_\xi^{-1}\boldsymbol{A}\boldsymbol{M}_\xi^{-1}\boldsymbol{b}_{\psi,\xi}
+ \int_{\mathcal{X}} \psi^2(\boldsymbol{x})\,\mu(d\boldsymbol{x})$. -/
@[expose] noncomputable def imse (μ ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ)
    (σSq : ℝ) (n : ℕ) : ℝ :=
  (σSq / n) * Matrix.trace (bgInfoMatrix μ f * (designInfoMatrix ξ f)⁻¹) +
    designBiasVec ξ f ψ ⬝ᵥ
      ((designInfoMatrix ξ f)⁻¹ *ᵥ
        (bgInfoMatrix μ f *ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ))) +
    ∫ x, ψ x ^ 2 ∂μ

theorem imse_def (μ ξ : Measure X) (f : X → ι → ℝ) (ψ : X → ℝ) (σSq : ℝ) (n : ℕ) :
    imse μ ξ f ψ σSq n =
      (σSq / n) * Matrix.trace (bgInfoMatrix μ f * (designInfoMatrix ξ f)⁻¹) +
        designBiasVec ξ f ψ ⬝ᵥ
          ((designInfoMatrix ξ f)⁻¹ *ᵥ
            (bgInfoMatrix μ f *ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ))) +
        ∫ x, ψ x ^ 2 ∂μ := rfl

/-- **Integrated MSE formula (`\ref{imse}`)**:
$\int_{\mathcal{X}} \mathrm{MSE}[\hat{Y}(\boldsymbol{x})]\,\mu(d\boldsymbol{x})
= \mathrm{IMSE}(\xi \mid \psi)$. -/
theorem integral_predMse_eq_imse {μ ξ : Measure X} {f : X → ι → ℝ} {ψ : X → ℝ}
    (hff : ∀ i j, Integrable (fun x ↦ f x i * f x j) μ)
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) μ) (σSq : ℝ) (n : ℕ) :
    ∫ x, predMse ξ f ψ σSq n x ∂μ = imse μ ξ f ψ σSq n := by
  let Minv := (designInfoMatrix ξ f)⁻¹
  let u := Minv *ᵥ designBiasVec ξ f ψ
  have hMinv_symm : Minvᵀ = Minv := by
    dsimp [Minv]
    rw [Matrix.transpose_nonsing_inv, designInfoMatrix_transpose]
  have h1_eq : (fun x ↦ f x ⬝ᵥ (Minv *ᵥ f x)) =
      fun x ↦ ∑ i, ∑ j, Minv i j * (f x i * f x j) := by
    ext x
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2_eq : (fun x ↦ (f x ⬝ᵥ u) ^ 2) =
      fun x ↦ ∑ i, ∑ j, (u i * u j) * (f x i * f x j) := by
    ext x
    simp only [dotProduct, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint1 : Integrable (fun x ↦ f x ⬝ᵥ (Minv *ᵥ f x)) μ := by
    rw [h1_eq]
    exact integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _
  have hint2 : Integrable (fun x ↦ (f x ⬝ᵥ u) ^ 2) μ := by
    rw [h2_eq]
    exact integrable_finset_sum_aux Finset.univ fun i _ ↦
      integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _
  have hleft : Integrable (fun x ↦ (σSq / n) * (f x ⬝ᵥ (Minv *ᵥ f x)) + (f x ⬝ᵥ u) ^ 2) μ :=
    (hint1.const_mul _).add hint2
  change ∫ x, ((σSq / n) * (f x ⬝ᵥ (Minv *ᵥ f x)) + (f x ⬝ᵥ u) ^ 2) + ψ x ^ 2 ∂μ =
    imse μ ξ f ψ σSq n
  rw [integral_add hleft hψ2, integral_add (hint1.const_mul _) hint2, integral_const_mul]
  unfold imse
  congr 1
  congr 1
  · congr 1
    rw [h1_eq, integral_finset_sum_aux (g := fun i x ↦ ∑ j, Minv i j * (f x i * f x j))
      Finset.univ fun i _ ↦
        integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bgInfoMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_aux (g := fun j x ↦ Minv i j * (f x i * f x j))
      Finset.univ fun j _ ↦ (hff i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hji : Minv j i = Minv i j := congrFun (congrFun hMinv_symm i) j
    change Minv i j * (∫ x, f x i * f x j ∂μ) = (∫ x, f x i * f x j ∂μ) * Minv j i
    rw [hji]; ring
  · rw [h2_eq, integral_finset_sum_aux (g := fun i x ↦ ∑ j, (u i * u j) * (f x i * f x j))
      Finset.univ fun i _ ↦
        integrable_finset_sum_aux Finset.univ fun j _ ↦ (hff i j).const_mul _]
    have hquad : designBiasVec ξ f ψ ⬝ᵥ (Minv *ᵥ (bgInfoMatrix μ f *ᵥ u)) =
        u ⬝ᵥ (bgInfoMatrix μ f *ᵥ u) :=
      dotProduct_inv_mulVec_comm (designInfoMatrix_transpose ξ f) (designBiasVec ξ f ψ)
    rw [hquad]
    simp only [dotProduct, Matrix.mulVec, bgInfoMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_aux (g := fun j x ↦ (u i * u j) * (f x i * f x j))
      Finset.univ fun j _ ↦ (hff i j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]; ring

/-! ### Rescaling, `VAR`, `MAXBIAS`, and Uniform Design Optimality (`\ref{conditional bias}`) -/

/-- Conditional integrated squared bias (`\ref{conditional bias}`):
$\mathrm{BIAS}(\xi \mid \psi_0) = \boldsymbol{b}_{\psi_0,\xi}'\boldsymbol{M}_\xi^{-1}
\boldsymbol{A}\boldsymbol{M}_\xi^{-1}\boldsymbol{b}_{\psi_0,\xi} + 1$. -/
@[expose] noncomputable def condBias (μ ξ : Measure X) (f : X → ι → ℝ) (ψ₀ : X → ℝ) : ℝ :=
  designBiasVec ξ f ψ₀ ⬝ᵥ
      ((designInfoMatrix ξ f)⁻¹ *ᵥ
        (bgInfoMatrix μ f *ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ₀))) + 1

theorem condBias_def (μ ξ : Measure X) (f : X → ι → ℝ) (ψ₀ : X → ℝ) :
    condBias μ ξ f ψ₀ =
      designBiasVec ξ f ψ₀ ⬝ᵥ
          ((designInfoMatrix ξ f)⁻¹ *ᵥ
            (bgInfoMatrix μ f *ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ₀))) + 1 := rfl

/-- Integrated variance of the predictors:
$\mathrm{VAR}(\xi) = \mathrm{tr}(\boldsymbol{A}\boldsymbol{M}_\xi^{-1})$. -/
@[expose] noncomputable def varLoss (μ ξ : Measure X) (f : X → ι → ℝ) : ℝ :=
  Matrix.trace (bgInfoMatrix μ f * (designInfoMatrix ξ f)⁻¹)

theorem varLoss_def (μ ξ : Measure X) (f : X → ι → ℝ) :
    varLoss μ ξ f = Matrix.trace (bgInfoMatrix μ f * (designInfoMatrix ξ f)⁻¹) := rfl

/-- Maximum integrated squared bias over normalized misspecifications:
$\mathrm{MAXBIAS}(\xi) = \sup_{\psi_0 \in \Psi_0} \mathrm{BIAS}(\xi \mid \psi_0)$. -/
@[expose] noncomputable def maxBiasLoss (μ ξ : Measure X) (f : X → ι → ℝ) : ℝ :=
  sSup (Set.range fun ψ₀ : {ψ₀ : X → ℝ // IsUnitMisspec μ f ψ₀} ↦ condBias μ ξ f ψ₀.1)

theorem maxBiasLoss_def (μ ξ : Measure X) (f : X → ι → ℝ) :
    maxBiasLoss μ ξ f =
      sSup (Set.range fun ψ₀ : {ψ₀ : X → ℝ // IsUnitMisspec μ f ψ₀} ↦ condBias μ ξ f ψ₀.1) := rfl

/-- **IMSE rescaling identity (`\ref{conditional bias}`)**: with
$\psi(\boldsymbol{x}) = (\tau / \sqrt{n})\psi_0(\boldsymbol{x})$ and
$\nu = \tau^2 / (\sigma_\varepsilon^2 + \tau^2)$,
$\mathrm{IMSE}(\xi \mid \psi) = \frac{\sigma_\varepsilon^2 + \tau^2}{n}
\bigl((1 - \nu)\mathrm{VAR}(\xi) + \nu\,\mathrm{BIAS}(\xi \mid \psi_0)\bigr)$. -/
theorem imse_rescale_eq {μ ξ : Measure X} {f : X → ι → ℝ} {ψ₀ : X → ℝ}
    (hψ₀ : IsUnitMisspec μ f ψ₀) {σSq τ : ℝ} (hσ : 0 < σSq) (hτ : 0 < τ)
    {n : ℕ} (hn : 0 < n) :
    let ψ : X → ℝ := fun x ↦ (τ / Real.sqrt n) * ψ₀ x
    let ν : ℝ := τ ^ 2 / (σSq + τ ^ 2)
    imse μ ξ f ψ σSq n =
      ((σSq + τ ^ 2) / n) * ((1 - ν) * varLoss μ ξ f + ν * condBias μ ξ f ψ₀) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hst_pos : 0 < σSq + τ ^ 2 := add_pos hσ (sq_pos_of_pos hτ)
  let c : ℝ := τ / Real.sqrt n
  let Q : ℝ := designBiasVec ξ f ψ₀ ⬝ᵥ
    ((designInfoMatrix ξ f)⁻¹ *ᵥ
      (bgInfoMatrix μ f *ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ₀)))
  have hbias_scale : designBiasVec ξ f (fun x ↦ c * ψ₀ x) = c • designBiasVec ξ f ψ₀ := by
    ext i
    simp only [designBiasVec_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : (fun x ↦ f x i * (c * ψ₀ x)) = fun x ↦ c * (f x i * ψ₀ x) :=
      funext fun x ↦ by ring
    rw [hmul, integral_const_mul]
  have hsq : c * c = τ ^ 2 / n := by
    dsimp [c]
    rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hn_pos.le]
  have hquad_scale :
      designBiasVec ξ f (fun x ↦ c * ψ₀ x) ⬝ᵥ
          ((designInfoMatrix ξ f)⁻¹ *ᵥ
            (bgInfoMatrix μ f *ᵥ
              ((designInfoMatrix ξ f)⁻¹ *ᵥ
                designBiasVec ξ f (fun x ↦ c * ψ₀ x)))) =
        (τ ^ 2 / n) * Q := by
    rw [hbias_scale]
    dsimp [Q]
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, hsq]
  have hint_scale : (∫ x, (c * ψ₀ x) ^ 2 ∂μ) = τ ^ 2 / n := by
    have hfun : (fun x ↦ (c * ψ₀ x) ^ 2) = fun x ↦ (τ ^ 2 / n) * ψ₀ x ^ 2 := by
      ext x
      rw [mul_pow, ← hsq, sq]
    rw [hfun, integral_const_mul, hψ₀.2, mul_one]
  unfold imse varLoss condBias
  change (σSq / n) * Matrix.trace (bgInfoMatrix μ f * (designInfoMatrix ξ f)⁻¹) +
      designBiasVec ξ f (fun x ↦ c * ψ₀ x) ⬝ᵥ
        ((designInfoMatrix ξ f)⁻¹ *ᵥ
          (bgInfoMatrix μ f *ᵥ
            ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f (fun x ↦ c * ψ₀ x)))) +
      ∫ x, (c * ψ₀ x) ^ 2 ∂μ =
    ((σSq + τ ^ 2) / n) *
      ((1 - τ ^ 2 / (σSq + τ ^ 2)) *
        Matrix.trace (bgInfoMatrix μ f * (designInfoMatrix ξ f)⁻¹) +
        (τ ^ 2 / (σSq + τ ^ 2)) * (Q + 1))
  rw [hquad_scale, hint_scale]
  have h1m : 1 - τ ^ 2 / (σSq + τ ^ 2) = σSq / (σSq + τ ^ 2) := by
    field_simp; ring
  rw [h1m]
  field_simp
  ring

/-- **Lower bound $\mathrm{BIAS}(\xi \mid \psi_0) \ge 1$ (`\ref{conditional bias}`)**:
when $\boldsymbol{A}$ is positive definite, $\mathrm{BIAS}(\xi \mid \psi_0) \ge 1$ for every
$\psi_0$. -/
theorem one_le_condBias {μ ξ : Measure X} {f : X → ι → ℝ}
    (hA : (bgInfoMatrix μ f).PosDef) (ψ₀ : X → ℝ) :
    1 ≤ condBias μ ξ f ψ₀ := by
  unfold condBias
  rw [dotProduct_inv_mulVec_comm (designInfoMatrix_transpose ξ f) (designBiasVec ξ f ψ₀)]
  have hnn : 0 ≤ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ₀) ⬝ᵥ
      (bgInfoMatrix μ f *ᵥ ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ₀)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg
      ((designInfoMatrix ξ f)⁻¹ *ᵥ designBiasVec ξ f ψ₀)
  linarith

/-- If $\Psi_0$ is nonempty and the conditional bias set is bounded above, then
$\mathrm{MAXBIAS}(\xi) \ge 1$. -/
theorem one_le_maxBiasLoss {μ ξ : Measure X} {f : X → ι → ℝ}
    (hA : (bgInfoMatrix μ f).PosDef) (hne : ∃ ψ₀, IsUnitMisspec μ f ψ₀)
    (hbdd : BddAbove (Set.range fun ψ₀ : {ψ₀ : X → ℝ // IsUnitMisspec μ f ψ₀} ↦
      condBias μ ξ f ψ₀.1)) :
    1 ≤ maxBiasLoss μ ξ f := by
  obtain ⟨ψ₀, hψ₀⟩ := hne
  exact (one_le_condBias hA ψ₀).trans (le_csSup hbdd ⟨⟨ψ₀, hψ₀⟩, rfl⟩)

/-- **Uniform design achieves $\mathrm{MAXBIAS}(\xi) = 1$ (Lemma 1, `\label{lemma: special}`)**:
for the uniform probability measure $\xi = (\mu(\mathcal{X}))^{-1}\mu$
($0 < \mu(\mathcal{X}) < \infty$), $\boldsymbol{b}_{\psi_0,\xi} = \boldsymbol{0}$ for every
$\psi_0 \in \Psi_0$, hence $\mathrm{BIAS}(\xi \mid \psi_0) = 1$ and
$\mathrm{MAXBIAS}(\xi) = 1$. -/
theorem maxBiasLoss_uniform_eq_one {μ : Measure X}
    {f : X → ι → ℝ} (hne : ∃ ψ₀, IsUnitMisspec μ f ψ₀) :
    let ξ_unif : Measure X := (μ Set.univ)⁻¹ • μ
    (∀ ψ₀, IsUnitMisspec μ f ψ₀ → designBiasVec ξ_unif f ψ₀ = 0) ∧
      (∀ ψ₀, IsUnitMisspec μ f ψ₀ → condBias μ ξ_unif f ψ₀ = 1) ∧
      maxBiasLoss μ ξ_unif f = 1 := by
  dsimp only
  have hbias0 : ∀ ψ₀, IsUnitMisspec μ f ψ₀ → designBiasVec ((μ Set.univ)⁻¹ • μ) f ψ₀ = 0 := by
    intro ψ₀ hψ₀
    ext i
    simp only [designBiasVec_apply, Pi.zero_apply, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, hψ₀.1 i, mul_zero]
  have hcond1 : ∀ ψ₀, IsUnitMisspec μ f ψ₀ → condBias μ ((μ Set.univ)⁻¹ • μ) f ψ₀ = 1 := by
    intro ψ₀ hψ₀
    simp [condBias, hbias0 ψ₀ hψ₀]
  refine ⟨hbias0, hcond1, ?_⟩
  obtain ⟨ψ₀, hψ₀⟩ := hne
  have hrange : (Set.range fun ψ : {ψ : X → ℝ // IsUnitMisspec μ f ψ} ↦
      condBias μ ((μ Set.univ)⁻¹ • μ) f ψ.1) = {1} := by
    ext r
    simp only [Set.mem_range, Subtype.exists, Set.mem_singleton_iff]
    exact ⟨fun ⟨ψ, hψ, hr⟩ ↦ hr ▸ hcond1 ψ hψ, fun hr ↦ ⟨ψ₀, hψ₀, hr ▸ hcond1 ψ₀ hψ₀⟩⟩
  rw [maxBiasLoss, hrange, csSup_singleton]

end FiniteIndex

end Papers.arxiv_2512_21806
