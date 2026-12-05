module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Cheng Lee, Francesco Orabona, "A Robust
   $\widetilde{\mathcal{O}}(1/\sqrt{T})$ Rate for Unprojected TD Learning with Linear Function
   Approximation", arXiv:2506.01052 (v3), https://arxiv.org/abs/2506.01052v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Papers.arxiv_2506_01052.BasicProperties

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Feature Covariance Curvature, Eigenvalue Bound, and Two-State Comparison

Formalizes the feature covariance matrix $\Phi^\top D \Phi$, its positive definiteness and minimum
eigenvalue $\omega = \lambda_{\min}(\Phi^\top D \Phi) > 0$, the curvature-based semi-gradient
contraction bound (`arxiv.tex`, §5), the two-state comparison example
exhibiting arbitrarily small $\omega = \varepsilon^2$ (`arxiv.tex`, §4.1),
and the quadratic-form / Hessian identity for the Liu--Olshevsky potential $f(\theta)$ of Lee and
Orabona (`arXiv:2506.01052v3`).

## Main declarations

* `stationaryDiagMatrix`, `symmetrizedEdgeMatrix`, `dirichletLaplacian`, `potentialHessianMatrix`,
  `featureCovMatrix`: stationary diagonal matrix $D = \mathrm{diag}(\pi)$, symmetrized transition
  flow $W$, Dirichlet Laplacian $L = D - W$, potential Hessian
  $2 \Phi^\top [(1 - \gamma) D + \gamma L] \Phi$, and feature covariance matrix
  $\Phi^\top D \Phi$.
* `featureCovMatrix_posDef`, `minEigenvalue_featureCovMatrix_pos`: positive definiteness of
  $\Phi^\top D \Phi$ and strict positivity $\omega = \lambda_{\min}(\Phi^\top D \Phi) > 0$
  (`arxiv.tex`, §3.2).
* `stationarySemiGrad_inner_le_neg_omega`: curvature contraction bound
  $\langle \bar{g}(\theta), \theta - \theta^* \rangle \le -\omega(1 - \gamma)\|\theta -
  \theta^*\|^2$
  (`arxiv.tex`, §5).
* `comparisonChain`, `comparisonFeatures`, `isProbDist_uniform_fin_two`,
  `isStochasticMatrix_comparisonChain`, `isErgodicChain_comparisonChain`,
  `isStationaryMeasure_comparisonChain`, `hasIndependentFeatures_comparisonFeatures`,
  `featureCovMatrix_comparisonFeatures`, `minEigenvalue_featureCovMatrix_comparisonFeatures`:
  two-state Markov chain and feature representation with $\omega = \varepsilon^2$
  (`arxiv.tex`, §4.1).
* `tdPotential_eq_quadratic`, `hessianMatrix_tdPotential`, `potentialHessianMatrix_isHermitian`,
  `exists_features_minEigenvalue_lt`: quadratic-form and Hessian representation of $f(\theta)$ and
  arbitrarily small potential curvature witness.

## Source correspondence

`arxiv.tex` (`arXiv:2506.01052v3`):
* §3.2 (`arxiv.tex:402`): `stationaryDiagMatrix`, `featureCovMatrix`, `featureCovMatrix_posDef`,
  `minEigenvalue_featureCovMatrix_pos`.
* §4.1 (`arxiv.tex:554-574`): `comparisonChain`, `comparisonFeatures`,
  `isProbDist_uniform_fin_two`, `isStochasticMatrix_comparisonChain`,
  `isErgodicChain_comparisonChain`, `isStationaryMeasure_comparisonChain`,
  `hasIndependentFeatures_comparisonFeatures`, `featureCovMatrix_comparisonFeatures`,
  `minEigenvalue_featureCovMatrix_comparisonFeatures`.
* §5 (`arxiv.tex:597-602`): `stationarySemiGrad_inner_le_neg_omega`.
-/

public section

namespace Papers.arxiv_2506_01052

open scoped BigOperators Matrix InnerProductSpace
open Finset Optimization ProbabilityTheory

/-! ### 1. Stationary Diagonal, Feature Covariance, Symmetrized Flow, and Laplacian Matrices -/

section HessianDefinitions
variable {S A : Type*} [DecidableEq S]

/-- Stationary diagonal matrix $D = \mathrm{diag}(\pi)$. -/
def stationaryDiagMatrix (π : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal π

lemma stationaryDiagMatrix_def (π : S → ℝ) :
    stationaryDiagMatrix π = Matrix.diagonal π := by
  delta stationaryDiagMatrix; rfl

@[simp]
lemma stationaryDiagMatrix_apply (π : S → ℝ) (s s' : S) :
    stationaryDiagMatrix π s s' = if s = s' then π s else 0 := by
  simp [stationaryDiagMatrix, Matrix.diagonal_apply]

/-- Feature covariance matrix $\Phi^\top D \Phi \in \mathbb{R}^{d \times d}$ (`arxiv.tex`, §3.2). -/
def featureCovMatrix [Fintype S] {d : ℕ} (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (featureMatrix ϕ)ᵀ * stationaryDiagMatrix π * featureMatrix ϕ

lemma featureCovMatrix_def [Fintype S] {d : ℕ} (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    featureCovMatrix π ϕ = (featureMatrix ϕ)ᵀ * stationaryDiagMatrix π * featureMatrix ϕ := by
  delta featureCovMatrix; rfl

@[simp]
lemma featureCovMatrix_apply [Fintype S] {d : ℕ} (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    featureCovMatrix π ϕ i j = ∑ s : S, π s * ϕ s i * ϕ s j := by
  simp only [featureCovMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, featureMatrix_apply,
    stationaryDiagMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

lemma featureCovMatrix_isSymm [Fintype S] {d : ℕ} (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    (featureCovMatrix π ϕ).IsSymm := by
  rw [Matrix.IsSymm, featureCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, stationaryDiagMatrix_def, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

lemma featureCovMatrix_isHermitian [Fintype S] {d : ℕ} (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    (featureCovMatrix π ϕ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (featureCovMatrix_isSymm π ϕ)

/-- Symmetrized stationary transition matrix $W = \frac{1}{2}(D P + P^\top D)$. -/
noncomputable def symmetrizedEdgeMatrix [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) :
    Matrix S S ℝ :=
  (1 / 2 : ℝ) • (stationaryDiagMatrix π * P + Pᵀ * stationaryDiagMatrix π)

lemma symmetrizedEdgeMatrix_def [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) :
    symmetrizedEdgeMatrix π P =
      (1 / 2 : ℝ) • (stationaryDiagMatrix π * P + Pᵀ * stationaryDiagMatrix π) := by
  delta symmetrizedEdgeMatrix; rfl

@[simp]
lemma symmetrizedEdgeMatrix_apply [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) (s s' : S) :
    symmetrizedEdgeMatrix π P s s' = (1 / 2 : ℝ) * (π s * P s s' + π s' * P s' s) := by
  simp only [symmetrizedEdgeMatrix, stationaryDiagMatrix, Matrix.smul_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, smul_eq_mul, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Reversibilized Dirichlet Laplacian $L = D - W$. -/
noncomputable def dirichletLaplacian [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  stationaryDiagMatrix π - symmetrizedEdgeMatrix π P

lemma dirichletLaplacian_def [Fintype S] (π : S → ℝ) (P : Matrix S S ℝ) :
    dirichletLaplacian π P = stationaryDiagMatrix π - symmetrizedEdgeMatrix π P := by
  delta dirichletLaplacian; rfl

/-- Hessian matrix $2 \Phi^\top [(1 - \gamma) D + \gamma L] \Phi$ of the TD(0) potential. -/
noncomputable def potentialHessianMatrix [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) • ((featureMatrix ϕ)ᵀ *
    (((1 - mdp.gamma) • stationaryDiagMatrix π +
      mdp.gamma • dirichletLaplacian π (inducedMatrix mdp μ)) * featureMatrix ϕ))

lemma potentialHessianMatrix_def [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    potentialHessianMatrix mdp μ π ϕ =
      (2 : ℝ) • ((featureMatrix ϕ)ᵀ *
        (((1 - mdp.gamma) • stationaryDiagMatrix π +
          mdp.gamma • dirichletLaplacian π (inducedMatrix mdp μ)) * featureMatrix ϕ)) := by
  delta potentialHessianMatrix; rfl

lemma potentialHessianMatrix_isSymm [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    (potentialHessianMatrix mdp μ π ϕ).IsSymm := by
  have hD : (stationaryDiagMatrix π)ᵀ = stationaryDiagMatrix π :=
    Matrix.diagonal_transpose π
  have hW : (symmetrizedEdgeMatrix π (inducedMatrix mdp μ))ᵀ =
      symmetrizedEdgeMatrix π (inducedMatrix mdp μ) := by
    rw [symmetrizedEdgeMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD, add_comm]
  have hL : (dirichletLaplacian π (inducedMatrix mdp μ))ᵀ =
      dirichletLaplacian π (inducedMatrix mdp μ) := by
    rw [dirichletLaplacian_def, Matrix.transpose_sub, hD, hW]
  have hM :
      ((1 - mdp.gamma) • stationaryDiagMatrix π +
        mdp.gamma • dirichletLaplacian π (inducedMatrix mdp μ))ᵀ =
      (1 - mdp.gamma) • stationaryDiagMatrix π +
        mdp.gamma • dirichletLaplacian π (inducedMatrix mdp μ) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hD, hL]
  rw [Matrix.IsSymm, potentialHessianMatrix_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]

lemma potentialHessianMatrix_isHermitian [Fintype S] [Fintype A] {d : ℕ}
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) :
    (potentialHessianMatrix mdp μ π ϕ).IsHermitian := by
  have hsymm := potentialHessianMatrix_isSymm mdp μ π ϕ
  unfold Matrix.IsSymm at hsymm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hsymm

end HessianDefinitions

/-! ### 2. Quadratic Representation and Second Fréchet Derivative -/

section HessianCalculation
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] {d : ℕ}

private lemma dNormSq_eq_dotProduct_mulVec (π V : S → ℝ) :
    dNormSq π V = V ⬝ᵥ (stationaryDiagMatrix π *ᵥ V) := by
  rw [dNormSq_apply]
  simp only [dotProduct, Matrix.mulVec, stationaryDiagMatrix_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

private lemma dirichletNormSq_eq_dotProduct_mulVec {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {π : S → ℝ} (hπ : IsStationaryMeasure P π) (V : S → ℝ) :
    dirichletNormSq π P V = V ⬝ᵥ (dirichletLaplacian π P *ᵥ V) := by
  rw [dirichletNormSq_apply]
  have h1 : ∑ s : S, ∑ s' : S, π s * P s s' * V s' ^ 2 = ∑ s' : S, π s' * V s' ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    have hstat := congrFun ((isStationaryMeasure_iff P π).mp hπ) s'
    simp only [Matrix.vecMul, dotProduct] at hstat
    rw [hstat]
  have h2 : ∑ s : S, ∑ s' : S, π s * P s s' * V s ^ 2 = ∑ s : S, π s * V s ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfac : ∀ s' : S, π s * P s s' * V s ^ 2 = (π s * V s ^ 2) * P s s' := fun s' ↦ by ring
    simp_rw [hfac, ← Finset.mul_sum, hP.2 s, mul_one]
  have h3 : (1 / 2 : ℝ) * ∑ s : S, ∑ s' : S, π s * P s s' * (V s' - V s) ^ 2 =
      ∑ s : S, π s * V s ^ 2 -
        ∑ s : S, ∑ s' : S, ((1 / 2 : ℝ) * (π s * P s s' + π s' * P s' s)) * V s * V s' := by
    have hexp : ∑ s : S, ∑ s' : S, π s * P s s' * (V s' - V s) ^ 2 =
        (∑ s : S, ∑ s' : S, π s * P s s' * V s' ^ 2) +
        (∑ s : S, ∑ s' : S, π s * P s s' * V s ^ 2) -
        2 * ∑ s : S, ∑ s' : S, π s * P s s' * V s * V s' := by
      simp_rw [show ∀ s s' : S, π s * P s s' * (V s' - V s) ^ 2 =
        π s * P s s' * V s' ^ 2 + π s * P s s' * V s ^ 2 - 2 * (π s * P s s' * V s * V s')
        from fun s s' ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hsym : ∑ s : S, ∑ s' : S, ((1 / 2 : ℝ) * (π s * P s s' + π s' * P s' s)) * V s * V s' =
        ∑ s : S, ∑ s' : S, π s * P s s' * V s * V s' := by
      have hsplit :
          ∑ s : S, ∑ s' : S, ((1 / 2 : ℝ) * (π s * P s s' + π s' * P s' s)) * V s * V s' =
          (1 / 2 : ℝ) * (∑ s : S, ∑ s' : S, π s * P s s' * V s * V s') +
          (1 / 2 : ℝ) * (∑ s : S, ∑ s' : S, π s' * P s' s * V s * V s') := by
        simp_rw [show ∀ s s' : S, ((1 / 2 : ℝ) * (π s * P s s' + π s' * P s' s)) * V s * V s' =
          (1 / 2 : ℝ) * (π s * P s s' * V s * V s') + (1 / 2 : ℝ) * (π s' * P s' s * V s * V s')
          from fun s s' ↦ by ring, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsplit]
      have hswap : ∑ s : S, ∑ s' : S, π s' * P s' s * V s * V s' =
          ∑ s : S, ∑ s' : S, π s * P s s' * V s * V s' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hswap]
      ring
    rw [hexp, h1, h2, hsym]
    ring
  rw [h3]
  simp only [dotProduct, Matrix.mulVec, dirichletLaplacian, Matrix.sub_apply,
    stationaryDiagMatrix_apply, symmetrizedEdgeMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun s _ ↦ by ring) ?_
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

omit [Fintype S] [DecidableEq S] in
private lemma linearValue_sub_eq_featureMatrix_mulVec (ϕ : S → EuclideanSpace ℝ (Fin d))
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) =
      featureMatrix ϕ *ᵥ (θ - θStar).ofLp := by
  ext s
  simp only [linearValue_apply, featureMatrix_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic-form representation of the TD(0) potential:
$f(\theta) = \frac{1}{2} (\theta - \theta^*)^\top H (\theta - \theta^*)$ where
$H = 2 \Phi^\top [(1 - \gamma) D + \gamma L] \Phi$. -/
theorem tdPotential_eq_quadratic
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ : IsStationaryMeasure (inducedMatrix mdp μ) π)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    tdPotential mdp μ π ϕ θStar θ =
      (1 / 2 : ℝ) *
        ((θ - θStar).ofLp ⬝ᵥ (potentialHessianMatrix mdp μ π ϕ *ᵥ (θ - θStar).ofLp)) := by
  rw [tdPotential_apply, dNormSq_eq_dotProduct_mulVec,
    dirichletNormSq_eq_dotProduct_mulVec hP hπ, linearValue_sub_eq_featureMatrix_mulVec]
  set v : Fin d → ℝ := (θ - θStar).ofLp
  set Φ : Matrix S (Fin d) ℝ := featureMatrix ϕ
  set M : Matrix S S ℝ :=
    (1 - mdp.gamma) • stationaryDiagMatrix π +
      mdp.gamma • dirichletLaplacian π (inducedMatrix mdp μ)
  have hΦv : Φ *ᵥ v = v ᵥ* Φᵀ := by
    have h := Matrix.mulVec_transpose Φᵀ v
    rwa [Matrix.transpose_transpose] at h
  have hquad : (Φ *ᵥ v) ⬝ᵥ (M *ᵥ (Φ *ᵥ v)) = v ⬝ᵥ ((Φᵀ * M * Φ) *ᵥ v) := by
    calc (Φ *ᵥ v) ⬝ᵥ (M *ᵥ (Φ *ᵥ v))
        = ((Φ *ᵥ v) ᵥ* M) ⬝ᵥ (Φ *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
      _ = (((Φ *ᵥ v) ᵥ* M) ᵥ* Φ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = ((v ᵥ* Φᵀ) ᵥ* M ᵥ* Φ) ⬝ᵥ v := by rw [hΦv]
      _ = (v ᵥ* (Φᵀ * M * Φ)) ⬝ᵥ v := by
          rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
      _ = v ⬝ᵥ ((Φᵀ * M * Φ) *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
  calc (1 - mdp.gamma) * ((Φ *ᵥ v) ⬝ᵥ (stationaryDiagMatrix π *ᵥ (Φ *ᵥ v))) +
        mdp.gamma * ((Φ *ᵥ v) ⬝ᵥ (dirichletLaplacian π (inducedMatrix mdp μ) *ᵥ (Φ *ᵥ v)))
      = (Φ *ᵥ v) ⬝ᵥ (M *ᵥ (Φ *ᵥ v)) := by
        simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
    _ = v ⬝ᵥ ((Φᵀ * M * Φ) *ᵥ v) := hquad
    _ = (1 / 2 : ℝ) * (v ⬝ᵥ (((2 : ℝ) • (Φᵀ * M * Φ)) *ᵥ v)) := by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        ring
    _ = (1 / 2 : ℝ) * (v ⬝ᵥ (potentialHessianMatrix mdp μ π ϕ *ᵥ v)) := by
        dsimp only [v, Φ, M]
        rw [potentialHessianMatrix_def, ← Matrix.mul_assoc]

private lemma hessianMatrix_symm_quadratic {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsSymm) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ((x - θStar).ofLp ⬝ᵥ (H *ᵥ (x - θStar).ofLp)))
      θ = H := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ((x - θStar).ofLp ⬝ᵥ (H *ᵥ (x - θStar).ofLp))
  let g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun x ↦ ∑ j : Fin d, ∑ k : Fin d,
      (H j k * (x.ofLp k - θStar.ofLp k)) • (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hq_eq : q = fun x ↦
      ∑ j : Fin d, ∑ k : Fin d,
        ((1 / 2 : ℝ) * H j k) * ((x.ofLp j - θStar.ofLp j) * (x.ofLp k - θStar.ofLp k)) := by
    ext x
    simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hg_fderiv : ∀ x : EuclideanSpace ℝ (Fin d), HasFDerivAt q (g x) x := by
    intro x
    rw [hq_eq]
    have hterm : ∀ j k : Fin d,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
            ((1 / 2 : ℝ) * H j k) * ((y.ofLp j - θStar.ofLp j) * (y.ofLp k - θStar.ofLp k)))
          (((1 / 2 : ℝ) * H j k * (x.ofLp k - θStar.ofLp k)) •
              EuclideanSpace.proj (𝕜 := ℝ) j +
            ((1 / 2 : ℝ) * H j k * (x.ofLp j - θStar.ofLp j)) •
              EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      intro j k
      have hj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp j - θStar.ofLp j)
          (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const (θStar.ofLp j)
      have hk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp k - θStar.ofLp k)
          (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.sub_const (θStar.ofLp k)
      have hmul := hj.mul hk
      have hsmul := hmul.const_mul ((1 / 2 : ℝ) * H j k)
      convert hsmul using 1
      ext u
      simp [add_apply, smul_apply, smul_eq_mul]
      ring
    have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
      HasFDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin d))) ↦ hterm j k
    convert hsum using 1
    ext u
    simp only [g, sum_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    have hswap : ∑ j : Fin d, ∑ k : Fin d,
        (1 / 2 : ℝ) * H j k * (x.ofLp j - θStar.ofLp j) * u.ofLp k =
        ∑ j : Fin d, ∑ k : Fin d,
          (1 / 2 : ℝ) * H j k * (x.ofLp k - θStar.ofLp k) * u.ofLp j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hjk : H k j = H j k := hH.apply j k
      rw [hjk]
    simp_rw [Finset.sum_add_distrib]
    rw [hswap]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hfderiv_eq : fderiv ℝ q = g := funext fun x ↦ (hg_fderiv x).fderiv
  let Dg : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    ∑ j : Fin d, ∑ k : Fin d,
      (H j k • (EuclideanSpace.proj (𝕜 := ℝ) k)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hDg_fderiv : HasFDerivAt g Dg θ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ H j k * (x.ofLp k - θStar.ofLp k))
        (H j k • (EuclideanSpace.proj (𝕜 := ℝ) k)) θ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.sub_const (θStar.ofLp k)).const_mul (H j k)
    exact hk.smul_const (EuclideanSpace.proj (𝕜 := ℝ) j)
  ext a b
  rw [hessianMatrix_apply]
  change fderiv ℝ (fderiv ℝ q) θ
    (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) = H a b
  rw [hfderiv_eq, hDg_fderiv.fderiv]
  simp [Dg, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.proj_apply, EuclideanSpace.single, smul_eq_mul, hH.apply a b]

/-- Potential Hessian identity:
$\nabla^2 f(\theta) = 2 \Phi^\top [(1 - \gamma) D + \gamma L] \Phi$. -/
theorem hessianMatrix_tdPotential
    (mdp : DiscountedMDP S A) (μ : StationaryPolicy S A)
    (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ : IsStationaryMeasure (inducedMatrix mdp μ) π)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (tdPotential mdp μ π ϕ θStar) θ = potentialHessianMatrix mdp μ π ϕ := by
  have hfun : tdPotential mdp μ π ϕ θStar =
      fun x ↦ (1 / 2 : ℝ) *
        ((x - θStar).ofLp ⬝ᵥ (potentialHessianMatrix mdp μ π ϕ *ᵥ (x - θStar).ofLp)) :=
    funext fun x ↦ tdPotential_eq_quadratic mdp μ hP hπ ϕ θStar x
  rw [hfun]
  exact hessianMatrix_symm_quadratic (potentialHessianMatrix_isSymm mdp μ π ϕ) θStar θ

/-! ### 3. Arbitrarily Small Potential Hessian Minimum Eigenvalue -/

private lemma euclideanSingle_apply (i j : Fin d) (a : ℝ) :
    (EuclideanSpace.single (𝕜 := ℝ) i a).ofLp j = if i = j then a else 0 := by
  simp [EuclideanSpace.single, eq_comm]

omit [DecidableEq S] in
private noncomputable def illConditionedFeatures
    (hd : 2 ≤ d) (ϕInf ε : ℝ)
    (s : S) : EuclideanSpace ℝ (Fin d) :=
  let idx : ℕ := (Fintype.equivFin S s).1
  if idx = 0 then
    (ϕInf / Real.sqrt 2) • (EuclideanSpace.single (𝕜 := ℝ) ⟨0, by omega⟩ (1 : ℝ) -
      EuclideanSpace.single (𝕜 := ℝ) ⟨1, by omega⟩ (1 : ℝ))
  else if h : idx < d then
    ε • EuclideanSpace.single (𝕜 := ℝ) ⟨idx, h⟩ (1 : ℝ)
  else
    0

omit [DecidableEq S] in
private lemma hasIndependentFeatures_illConditionedFeatures
    (hd : 2 ≤ d) (hdS : d ≤ Fintype.card S)
    {ϕInf ε : ℝ} (hϕ : 0 < ϕInf) (hε_pos : 0 < ε) (hε_le : ε ≤ ϕInf) :
    HasIndependentFeatures (illConditionedFeatures (S := S) hd ϕInf ε) ϕInf := by
  rw [hasIndependentFeatures_def]
  refine ⟨hϕ, ?_, ?_⟩
  · intro v₁ v₂ hv
    have hzero : ∀ v : Fin d → ℝ,
        (featureMatrix (illConditionedFeatures (S := S) hd ϕInf ε)) *ᵥ v = 0 → v = 0 := by
      intro v hmv
      have htail : ∀ k : ℕ, (hk0 : 1 ≤ k) → (hkd : k < d) → v ⟨k, hkd⟩ = 0 := by
        intro k hk0 hkd
        let s : S := (Fintype.equivFin S).symm ⟨k, by omega⟩
        have hrow := congrFun hmv s
        have hidx : (Fintype.equivFin S s).1 = k := by simp [s]
        have hne0 : k ≠ 0 := by omega
        simp only [Matrix.mulVec, dotProduct, featureMatrix_apply, Pi.zero_apply] at hrow
        dsimp only [illConditionedFeatures] at hrow
        simp only [hidx, hne0, ↓reduceIte, hkd, ↓reduceDIte] at hrow
        simp only [PiLp.smul_apply, euclideanSingle_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left hε_pos.ne'
      let s0 : S := (Fintype.equivFin S).symm ⟨0, by omega⟩
      have hrow0 := congrFun hmv s0
      have hidx0 : (Fintype.equivFin S s0).1 = 0 := by simp [s0]
      simp only [Matrix.mulVec, dotProduct, featureMatrix_apply,
        illConditionedFeatures, hidx0, ite_true, PiLp.smul_apply, PiLp.sub_apply,
        euclideanSingle_apply, smul_eq_mul, Pi.zero_apply] at hrow0
      have hsum0 : (∑ j : Fin d,
          (ϕInf / Real.sqrt 2 * ((if (⟨0, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) -
            if (⟨1, by omega⟩ : Fin d) = j then 1 else 0)) * v j) =
          (ϕInf / Real.sqrt 2) * (v ⟨0, by omega⟩ - v ⟨1, by omega⟩) := by
        have hsplit : ∀ j : Fin d,
            (ϕInf / Real.sqrt 2 * ((if (⟨0, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) -
              if (⟨1, by omega⟩ : Fin d) = j then 1 else 0)) * v j =
            (if (⟨0, by omega⟩ : Fin d) = j then (ϕInf / Real.sqrt 2) * v j else 0) -
            (if (⟨1, by omega⟩ : Fin d) = j then (ϕInf / Real.sqrt 2) * v j else 0) := by
          intro j; split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring
      rw [hsum0] at hrow0
      have hsc_ne : ϕInf / Real.sqrt 2 ≠ 0 :=
        div_ne_zero hϕ.ne' (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hv01 : v ⟨0, by omega⟩ - v ⟨1, by omega⟩ = 0 :=
        (mul_eq_zero.mp hrow0).resolve_left hsc_ne
      have hv1 : v ⟨1, by omega⟩ = 0 := htail 1 (by omega) (by omega)
      ext j
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq]
        simp only [Pi.zero_apply]
        linarith
      · exact htail j.1 (by omega) j.2
    have hsub : (featureMatrix (illConditionedFeatures (S := S) hd ϕInf ε)) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    exact sub_eq_zero.mp (hzero (v₁ - v₂) hsub)
  · intro s
    dsimp [illConditionedFeatures]
    split_ifs with h0 hlt
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hϕ (Real.sqrt_pos.mpr (by norm_num)))]
      have horth : inner ℝ (EuclideanSpace.single (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d) (1 : ℝ))
          (EuclideanSpace.single (𝕜 := ℝ) (⟨1, by omega⟩ : Fin d) (1 : ℝ)) = 0 := by
        rw [EuclideanSpace.inner_single_left, euclideanSingle_apply]
        simp [Fin.ext_iff]
      have hnsq : ‖EuclideanSpace.single (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d) (1 : ℝ) -
          EuclideanSpace.single (𝕜 := ℝ) (⟨1, by omega⟩ : Fin d) (1 : ℝ)‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, horth, PiLp.norm_single, PiLp.norm_single]
        norm_num
      have hn : ‖EuclideanSpace.single (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d) (1 : ℝ) -
          EuclideanSpace.single (𝕜 := ℝ) (⟨1, by omega⟩ : Fin d) (1 : ℝ)‖ = Real.sqrt 2 := by
        rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
      rw [hn, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num)).ne']
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, PiLp.norm_single]
      simpa using hε_le
    · rw [norm_zero]
      exact hϕ.le

/-- Arbitrarily small potential-Hessian curvature witness: for $1 \le d \le |S|$ and any
$\delta > 0$, there exist full-column-rank bounded features $\Phi$ whose potential Hessian has
minimum eigenvalue strictly less than $\delta$. -/
theorem exists_features_minEigenvalue_lt
    (hd : 1 ≤ d) (hdS : d ≤ Fintype.card S)
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    {ϕInf δ : ℝ} (hϕ : 0 < ϕInf) (hδ : 0 < δ) :
    ∃ ϕ : S → EuclideanSpace ℝ (Fin d),
      HasIndependentFeatures ϕ ϕInf ∧
        (@Matrix.IsHermitian.minEigenvalue ℝ (Fin d) _ _ _ ⟨⟨0, hd⟩⟩ _
          (potentialHessianMatrix_isHermitian mdp μ π ϕ)) < δ := by
  let ε : ℝ := min ϕInf (Real.sqrt (δ / 3))
  have hε_pos : 0 < ε := lt_min hϕ (Real.sqrt_pos.mpr (by linarith))
  have hε_le_ϕ : ε ≤ ϕInf := min_le_left _ _
  have hε_le_rt : ε ≤ Real.sqrt (δ / 3) := min_le_right _ _
  have hε_sq : ε ^ 2 ≤ δ / 3 := by
    calc ε ^ 2 ≤ Real.sqrt (δ / 3) ^ 2 := sq_le_sq' (by linarith) hε_le_rt
      _ = δ / 3 := Real.sq_sqrt (by linarith)
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have : Nonempty (Fin 1) := ⟨⟨0, hd⟩⟩
    let ϕ : S → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ ε • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)
    have hϕ_ind : HasIndependentFeatures ϕ ϕInf := by
      rw [hasIndependentFeatures_def]
      refine ⟨hϕ, fun v₁ v₂ hv ↦ ?_, fun _ ↦ ?_⟩
      · have hs : 0 < Fintype.card S := by omega
        let s₀ : S := (Fintype.equivFin S).symm ⟨0, hs⟩
        have hrow := congrFun hv s₀
        simp only [Matrix.mulVec, dotProduct, featureMatrix_apply, ϕ, Fin.sum_univ_one,
          PiLp.smul_apply, euclideanSingle_apply, ↓reduceIte, smul_eq_mul, mul_one] at hrow
        have hv0 : v₁ 0 = v₂ 0 := mul_left_cancel₀ hε_pos.ne' hrow
        ext i; fin_cases i; exact hv0
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, PiLp.norm_single]
        simpa using hε_le_ϕ
    refine ⟨ϕ, hϕ_ind, ?_⟩
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)
    let y : S → ℝ := featureMatrix ϕ *ᵥ x.ofLp
    have hy_eq : ∀ s : S, y s = ε := fun s ↦ by
      simp [y, ϕ, x, featureMatrix_apply]
    have hd_eq : dNormSq π y = ε ^ 2 := by
      rw [dNormSq_apply]
      simp_rw [hy_eq, ← Finset.sum_mul, hπ_prob.2, one_mul]
    have hdir_eq : dirichletNormSq π (inducedMatrix mdp μ) y = 0 := by
      rw [dirichletNormSq_apply]
      simp [hy_eq]
    have hquad_bound :
        x.ofLp ⬝ᵥ (potentialHessianMatrix mdp μ π ϕ *ᵥ x.ofLp) ≤ 2 * ε ^ 2 := by
      rw [isValidMDP_def] at hmdp
      have hpot := tdPotential_eq_quadratic mdp μ hP hπ_stat ϕ 0 x
      rw [sub_zero, tdPotential_apply] at hpot
      have hlin : (fun s ↦ linearValue ϕ x s - linearValue ϕ 0 s) = y := by
        have h0 := linearValue_sub_eq_featureMatrix_mulVec ϕ 0 x
        rwa [sub_zero] at h0
      rw [hlin, hd_eq, hdir_eq, mul_zero, add_zero] at hpot
      have h1m : (1 - mdp.gamma) * ε ^ 2 ≤ ε ^ 2 := by
        nlinarith [hmdp.1, hmdp.2.1, sq_nonneg ε]
      linarith
    have hHerm := potentialHessianMatrix_isHermitian mdp μ π ϕ
    have heig := hHerm.minEigenvalue_mul_dotProduct_le x.ofLp
    have hxdot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
      simp [x, dotProduct]
    rw [hxdot, mul_one] at heig
    linarith
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let ϕ := illConditionedFeatures (S := S) hd2 ϕInf ε
    refine ⟨ϕ, hasIndependentFeatures_illConditionedFeatures hd2 hdS hϕ hε_pos hε_le_ϕ, ?_⟩
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    let y : S → ℝ := featureMatrix ϕ *ᵥ x.ofLp
    have hy_abs : ∀ s : S, |y s| ≤ ε := by
      intro s
      simp only [y, ϕ, illConditionedFeatures, x, Matrix.mulVec, dotProduct, featureMatrix_apply]
      split_ifs with h0 hlt
      · have hsum : (∑ j : Fin d,
            ((ϕInf / Real.sqrt 2) •
              (EuclideanSpace.single (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d) (1 : ℝ) -
                EuclideanSpace.single (𝕜 := ℝ) (⟨1, by omega⟩ : Fin d) (1 : ℝ))).ofLp j * 1) =
            0 := by
          simp only [PiLp.smul_apply, PiLp.sub_apply, euclideanSingle_apply,
            smul_eq_mul, mul_one]
          have hsplit : ∀ j : Fin d,
              ϕInf / Real.sqrt 2 * ((if (⟨0, by omega⟩ : Fin d) = j then (1 : ℝ) else 0) -
                if (⟨1, by omega⟩ : Fin d) = j then 1 else 0) =
              (if (⟨0, by omega⟩ : Fin d) = j then ϕInf / Real.sqrt 2 else 0) -
              (if (⟨1, by omega⟩ : Fin d) = j then ϕInf / Real.sqrt 2 else 0) := by
            intro j; split_ifs <;> ring
          simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          ring
        rw [hsum, abs_zero]
        exact hε_pos.le
      · simp only [PiLp.smul_apply, euclideanSingle_apply, smul_eq_mul, mul_one,
          mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, abs_of_pos hε_pos,
          le_refl]
      · simp [hε_pos.le]
    have hd_bound : dNormSq π y ≤ ε ^ 2 := by
      rw [dNormSq_apply]
      calc ∑ s : S, π s * y s ^ 2
          ≤ ∑ s : S, π s * ε ^ 2 := by
            refine Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left ?_ (hπ_prob.1 s)
            have hsq : y s ^ 2 = |y s| ^ 2 := (sq_abs _).symm
            rw [hsq]
            exact sq_le_sq' (by linarith [abs_nonneg (y s)]) (hy_abs s)
        _ = (∑ s : S, π s) * ε ^ 2 := (Finset.sum_mul ..).symm
        _ = ε ^ 2 := by rw [hπ_prob.2, one_mul]
    have hdir_bound : dirichletNormSq π (inducedMatrix mdp μ) y ≤ 2 * ε ^ 2 := by
      rw [dirichletNormSq_apply]
      have hdiff : ∀ s s' : S, (y s' - y s) ^ 2 ≤ 4 * ε ^ 2 := by
        intro s s'
        have habs : |y s' - y s| ≤ 2 * ε := by
          calc |y s' - y s| ≤ |y s'| + |y s| := abs_sub _ _
            _ ≤ ε + ε := add_le_add (hy_abs s') (hy_abs s)
            _ = 2 * ε := by ring
        have hsq : (y s' - y s) ^ 2 = |y s' - y s| ^ 2 := (sq_abs _).symm
        rw [hsq]
        calc |y s' - y s| ^ 2 ≤ (2 * ε) ^ 2 :=
              sq_le_sq' (by linarith [abs_nonneg (y s' - y s)]) habs
          _ = 4 * ε ^ 2 := by ring
      have htot : ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' = 1 := by
        calc ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s'
            = ∑ s : S, π s * ∑ s' : S, inducedMatrix mdp μ s s' :=
              Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum ..).symm
          _ = ∑ s : S, π s := Finset.sum_congr rfl fun s _ ↦ by rw [hP.2 s, mul_one]
          _ = 1 := hπ_prob.2
      calc (1 / 2 : ℝ) * ∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s' * (y s' - y s) ^ 2
          ≤ (1 / 2 : ℝ) * ∑ s : S, ∑ s' : S, (π s * inducedMatrix mdp μ s s') * (4 * ε ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
              Finset.sum_le_sum fun s' _ ↦ ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left (hdiff s s')
              (mul_nonneg (hπ_prob.1 s) (hP.1 s s'))
        _ = (1 / 2 : ℝ) * ((∑ s : S, ∑ s' : S, π s * inducedMatrix mdp μ s s') * (4 * ε ^ 2)) := by
            simp_rw [← Finset.sum_mul]
        _ = 2 * ε ^ 2 := by rw [htot]; ring
    have hquad_bound :
        x.ofLp ⬝ᵥ (potentialHessianMatrix mdp μ π ϕ *ᵥ x.ofLp) ≤ 4 * ε ^ 2 := by
      rw [isValidMDP_def] at hmdp
      have hpot := tdPotential_eq_quadratic mdp μ hP hπ_stat ϕ 0 x
      rw [sub_zero, tdPotential_apply] at hpot
      have hlin : (fun s ↦ linearValue ϕ x s - linearValue ϕ 0 s) = y := by
        have h0 := linearValue_sub_eq_featureMatrix_mulVec ϕ 0 x
        rwa [sub_zero] at h0
      rw [hlin] at hpot
      have hγ0 : 0 < mdp.gamma := hmdp.1
      have hγ1 : mdp.gamma < 1 := hmdp.2.1
      have hdir_nn : 0 ≤ dirichletNormSq π (inducedMatrix mdp μ) y :=
        dirichletNormSq_nonneg hπ_prob.1 hP.1 y
      have h1 : (1 - mdp.gamma) * dNormSq π y ≤ (1 - mdp.gamma) * ε ^ 2 :=
        mul_le_mul_of_nonneg_left hd_bound (by linarith)
      have h2 : mdp.gamma * dirichletNormSq π (inducedMatrix mdp μ) y ≤
          mdp.gamma * (2 * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hdir_bound hγ0.le
      have h3 : (1 - mdp.gamma) * ε ^ 2 + mdp.gamma * (2 * ε ^ 2) ≤ 2 * ε ^ 2 := by
        nlinarith [sq_nonneg ε]
      linarith
    have hHerm := potentialHessianMatrix_isHermitian mdp μ π ϕ
    have heig := hHerm.minEigenvalue_mul_dotProduct_le x.ofLp
    have hxdot : x.ofLp ⬝ᵥ x.ofLp = (d : ℝ) := by
      simp [x, dotProduct]
    rw [hxdot] at heig
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hmin_le : hHerm.minEigenvalue ≤ 2 * ε ^ 2 := by
      nlinarith
    linarith

end HessianCalculation

/-! ### 4. Feature Covariance Positive Definiteness and Eigenvalue Contraction (`lem:eigenvalue`) -/

section FeatureCovariance
variable {S : Type*} [Fintype S] [DecidableEq S] {d : ℕ}

private lemma dotProduct_featureCovMatrix_mulVec (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    v ⬝ᵥ (featureCovMatrix π ϕ *ᵥ v) = dNormSq π (featureMatrix ϕ *ᵥ v) := by
  rw [dNormSq_eq_dotProduct_mulVec, featureCovMatrix_def]
  set Φ : Matrix S (Fin d) ℝ := featureMatrix ϕ
  have hΦv : Φ *ᵥ v = v ᵥ* Φᵀ := by
    have h := Matrix.mulVec_transpose Φᵀ v
    rwa [Matrix.transpose_transpose] at h
  calc v ⬝ᵥ ((Φᵀ * stationaryDiagMatrix π * Φ) *ᵥ v)
      = (v ᵥ* (Φᵀ * stationaryDiagMatrix π * Φ)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = ((v ᵥ* Φᵀ) ᵥ* stationaryDiagMatrix π ᵥ* Φ) ⬝ᵥ v := by
        rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    _ = ((Φ *ᵥ v) ᵥ* stationaryDiagMatrix π ᵥ* Φ) ⬝ᵥ v := by rw [← hΦv]
    _ = ((Φ *ᵥ v) ᵥ* stationaryDiagMatrix π) ⬝ᵥ (Φ *ᵥ v) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
    _ = (Φ *ᵥ v) ⬝ᵥ (stationaryDiagMatrix π *ᵥ (Φ *ᵥ v)) :=
        (Matrix.dotProduct_mulVec _ _ _).symm

/-- Positive definiteness of the feature covariance matrix $\Phi^\top D \Phi$ when $\pi > 0$ and
$\Phi$ has full column rank (`arxiv.tex`, §3.2). -/
theorem featureCovMatrix_posDef
    {π : S → ℝ} (hπ_pos : ∀ s : S, 0 < π s)
    {ϕ : S → EuclideanSpace ℝ (Fin d)}
    (hϕ_inj : Function.Injective (featureMatrix ϕ).mulVec) :
    (featureCovMatrix π ϕ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨featureCovMatrix_isHermitian π ϕ, fun v hv ↦ ?_⟩
  rw [star_trivial, dotProduct_featureCovMatrix_mulVec, dNormSq_apply]
  have hΦv_ne : featureMatrix ϕ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    apply hϕ_inj
    simpa [Matrix.mulVec_zero] using h0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, (featureMatrix ϕ *ᵥ v) s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hΦv_ne (funext h)
  have hterm_pos : 0 < π s₀ * (featureMatrix ϕ *ᵥ v) s₀ ^ 2 :=
    mul_pos (hπ_pos s₀) (sq_pos_of_ne_zero hs₀)
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun s _ ↦ mul_nonneg (hπ_pos s).le (sq_nonneg _)) (Finset.mem_univ s₀))

/-- Strict positivity of the minimum eigenvalue $\omega = \lambda_{\min}(\Phi^\top D \Phi) > 0$
(`arxiv.tex`, §3.2). -/
theorem minEigenvalue_featureCovMatrix_pos [NeZero d]
    {π : S → ℝ} (hπ_pos : ∀ s : S, 0 < π s)
    {ϕ : S → EuclideanSpace ℝ (Fin d)}
    (hϕ_inj : Function.Injective (featureMatrix ϕ).mulVec) :
    0 < (featureCovMatrix_isHermitian π ϕ).minEigenvalue :=
  (featureCovMatrix_isHermitian π ϕ).posDef_iff_minEigenvalue_pos.mp
    (featureCovMatrix_posDef hπ_pos hϕ_inj)

/-- Curvature-based semi-gradient contraction (`arxiv.tex`, §5):
$\langle \bar{g}(\theta), \theta - \theta^* \rangle
  \le -\omega (1 - \gamma) \|\theta - \theta^*\|^2$
for all $\theta \in \mathbb{R}^d$, where $\omega = \lambda_{\min}(\Phi^\top D \Phi)$. -/
theorem stationarySemiGrad_inner_le_neg_omega {A : Type*} [Fintype A] [NeZero d]
    {mdp : DiscountedMDP S A} (hmdp : IsValidMDP mdp)
    {μ : StationaryPolicy S A} (hP : IsStochasticMatrix (inducedMatrix mdp μ))
    {π : S → ℝ} (hπ_stat : IsStationaryMeasure (inducedMatrix mdp μ) π)
    (hπ_pos : ∀ s : S, 0 < π s)
    (ϕ : S → EuclideanSpace ℝ (Fin d))
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : IsProjectedBellmanFixedPoint mdp μ π ϕ θStar)
    (θ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (stationarySemiGrad mdp μ π ϕ θ) (θ - θStar) ≤
      -((featureCovMatrix_isHermitian π ϕ).minEigenvalue * (1 - mdp.gamma) *
        ‖θ - θStar‖ ^ 2) := by
  have hsplit := gradient_splitting hP hπ_stat ϕ hθStar θ
  rw [inner_neg_left, tdPotential_self, sub_zero, tdPotential_apply] at hsplit
  rw [isValidMDP_def] at hmdp
  have hdir_nn : 0 ≤ mdp.gamma * dirichletNormSq π (inducedMatrix mdp μ)
      (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) :=
    mul_nonneg hmdp.1.le (dirichletNormSq_nonneg (fun s ↦ (hπ_pos s).le) hP.1 _)
  have hd_eq : dNormSq π (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) =
      (θ - θStar).ofLp ⬝ᵥ (featureCovMatrix π ϕ *ᵥ (θ - θStar).ofLp) := by
    rw [linearValue_sub_eq_featureMatrix_mulVec, dotProduct_featureCovMatrix_mulVec]
  have heig := (featureCovMatrix_isHermitian π ϕ).minEigenvalue_mul_dotProduct_le (θ - θStar).ofLp
  have hnorm_sq : (θ - θStar).ofLp ⬝ᵥ (θ - θStar).ofLp = ‖θ - θStar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hnorm_sq, ← hd_eq] at heig
  have h1m : 0 ≤ 1 - mdp.gamma := by linarith [hmdp.2.1]
  have hscaled :
      (1 - mdp.gamma) * ((featureCovMatrix_isHermitian π ϕ).minEigenvalue * ‖θ - θStar‖ ^ 2) ≤
        (1 - mdp.gamma) * dNormSq π (fun s ↦ linearValue ϕ θ s - linearValue ϕ θStar s) :=
    mul_le_mul_of_nonneg_left heig h1m
  linarith

end FeatureCovariance

/-! ### 5. Two-State Comparison Example with Arbitrarily Small Curvature (`sec:comparison`) -/

section ComparisonExample

/-- Two-state transition matrix $P = \begin{bmatrix} (1-\alpha)/2 & (1+\alpha)/2 \\
(1+\alpha)/2 & (1-\alpha)/2 \end{bmatrix}$ (`arxiv.tex`, §4.1). -/
noncomputable def comparisonChain (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 - α) / 2, (1 + α) / 2], ![(1 + α) / 2, (1 - α) / 2]]

lemma comparisonChain_def (α : ℝ) :
    comparisonChain α =
      Matrix.of ![![(1 - α) / 2, (1 + α) / 2], ![(1 + α) / 2, (1 - α) / 2]] := by
  delta comparisonChain; rfl

@[simp]
lemma comparisonChain_apply (α : ℝ) (i j : Fin 2) :
    comparisonChain α i j = if i = j then (1 - α) / 2 else (1 + α) / 2 := by
  fin_cases i <;> fin_cases j <;> simp [comparisonChain]

/-- Two-state feature representation with rows $(\varepsilon, 1)$ and $(-\varepsilon, 1)$
(`arxiv.tex`, §4.1). -/
def comparisonFeatures (ε : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun s ↦ WithLp.toLp 2 (if s = 0 then ![ε, 1] else ![-ε, 1])

lemma comparisonFeatures_def (ε : ℝ) :
    comparisonFeatures ε = fun s ↦ WithLp.toLp 2 (if s = 0 then ![ε, 1] else ![-ε, 1]) := by
  delta comparisonFeatures; rfl

@[simp]
lemma comparisonFeatures_apply (ε : ℝ) (s i : Fin 2) :
    comparisonFeatures ε s i = (if s = 0 then ![ε, 1] else ![-ε, 1]) i := by
  delta comparisonFeatures; rfl

/-- The uniform distribution $(1/2, 1/2)$ on `Fin 2` is a probability distribution. -/
theorem isProbDist_uniform_fin_two : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by simp⟩

/-- The two-state comparison chain is row-stochastic for $\alpha \in (1/2, 1)$
(`arxiv.tex`, §4.1). -/
theorem isStochasticMatrix_comparisonChain {α : ℝ} (hα : 1 / 2 < α ∧ α < 1) :
    IsStochasticMatrix (comparisonChain α) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [comparisonChain_apply] <;> linarith
  · fin_cases i <;> simp [Fin.sum_univ_two, comparisonChain_apply] <;> ring

private lemma comparisonChain_pow_pos {α : ℝ} (hα : 1 / 2 < α ∧ α < 1) :
    ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin 2, 0 < (comparisonChain α ^ k) i j := by
  intro k hk
  have hentry : ∀ i j : Fin 2, 0 < comparisonChain α i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [comparisonChain_apply] <;> linarith
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa [pow_one] using hentry
    | succ n =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos
        (fun l _ ↦ mul_pos (ih (by omega) i l) (hentry l j)) Finset.univ_nonempty

/-- The two-state comparison chain is irreducible and aperiodic (ergodic) for
$\alpha \in (1/2, 1)$ (`arxiv.tex`, §4.1). -/
theorem isErgodicChain_comparisonChain {α : ℝ} (hα : 1 / 2 < α ∧ α < 1) :
    IsErgodicChain (comparisonChain α) := by
  rw [isErgodicChain_iff]
  have hprim : (comparisonChain α).IsPrimitive := by
    refine ⟨(isStochasticMatrix_comparisonChain hα).1, 1, by omega, ?_⟩
    simpa [pow_one] using comparisonChain_pow_pos hα 1 le_rfl
  refine ⟨hprim.isIrreducible, fun x ↦ ⟨1, fun k hk ↦ comparisonChain_pow_pos hα k hk x x⟩⟩

/-- The uniform distribution $(1/2, 1/2)$ is stationary for `comparisonChain α`
(`arxiv.tex`, §4.1). -/
theorem isStationaryMeasure_comparisonChain (α : ℝ) :
    IsStationaryMeasure (comparisonChain α) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isStationaryMeasure_iff]
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, comparisonChain_apply] <;> ring

/-- The two-state comparison features have full column rank and norm at most $\sqrt{2}$ for
$\varepsilon \in (0, 1)$ (`arxiv.tex`, §4.1). -/
theorem hasIndependentFeatures_comparisonFeatures {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    HasIndependentFeatures (comparisonFeatures ε) (Real.sqrt 2) := by
  rw [hasIndependentFeatures_def]
  refine ⟨Real.sqrt_pos.mpr (by norm_num), ?_, ?_⟩
  · intro v₁ v₂ hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, featureMatrix_apply,
      comparisonFeatures_apply, ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hv1 : v₁ 1 = v₂ 1 := by linarith
    have hv0 : v₁ 0 = v₂ 0 := by
      have hmul : ε * (v₁ 0 - v₂ 0) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hε.1.ne')
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  · intro s
    have hnsq : ‖comparisonFeatures ε s‖ ^ 2 = ε ^ 2 + 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases s <;> simp [comparisonFeatures_apply]
    have hle2 : ‖comparisonFeatures ε s‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [hnsq, Real.sq_sqrt (by norm_num)]
      nlinarith [hε.1, hε.2]
    have hnonneg : 0 ≤ ‖comparisonFeatures ε s‖ := norm_nonneg _
    nlinarith [Real.sqrt_nonneg 2]

/-- Direct feature-covariance calculation $\Phi^\top D \Phi = \mathrm{diag}(\varepsilon^2, 1)$
for the two-state comparison example (`arxiv.tex`, §4.1). -/
theorem featureCovMatrix_comparisonFeatures (ε : ℝ) :
    featureCovMatrix (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (comparisonFeatures ε) =
      Matrix.diagonal ![ε ^ 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [featureCovMatrix_apply, Fin.sum_univ_two, comparisonFeatures_apply] <;> ring

/-- Minimum eigenvalue $\omega = \lambda_{\min}(\Phi^\top D \Phi) = \varepsilon^2$ for the
two-state comparison example with $\varepsilon \in (0, 1)$ (`arxiv.tex`, §4.1). -/
theorem minEigenvalue_featureCovMatrix_comparisonFeatures {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    (featureCovMatrix_isHermitian (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (comparisonFeatures ε)).minEigenvalue = ε ^ 2 := by
  have hM := featureCovMatrix_isHermitian (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (comparisonFeatures ε)
  rw [hM.minEigenvalue_fin_two, featureCovMatrix_comparisonFeatures ε]
  have htr : (Matrix.diagonal (![ε ^ 2, (1 : ℝ)])).trace = ε ^ 2 + 1 := by
    simp [Matrix.trace_diagonal, Fin.sum_univ_two]
  have hdet : (Matrix.diagonal (![ε ^ 2, (1 : ℝ)])).det = ε ^ 2 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  rw [RCLike.re_to_real, RCLike.re_to_real, htr, hdet]
  have hdisc : (ε ^ 2 + 1) ^ 2 - 4 * ε ^ 2 = (1 - ε ^ 2) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq (by nlinarith [hε.1, hε.2])]
  ring

end ComparisonExample

end Papers.arxiv_2506_01052
