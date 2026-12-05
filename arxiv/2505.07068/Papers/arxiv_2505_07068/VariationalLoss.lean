module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Sui Tang, "A Sparse Bayesian
   Learning Algorithm for Estimation of Interaction Kernels in Motsch-Tadmor Model",
   arXiv:2505.07068, https://arxiv.org/abs/2505.07068. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Variational Empirical Loss and Subspace Reduction for Motsch--Tadmor Identification

This module formalizes the variational empirical-loss reformulation, multi-trajectory regression
matrices, Proposition 1 (repaired with non-trivial kernel existence and Rayleigh/Lagrange identity),
errata disproofs for the printed sign and unconstrained-criticality errors, and the
de-homogenized column-removal reduction from Sections 2--3 and the second-order Cucker--Smale
extension of Jinchao Feng and Sui Tang, *A Sparse Bayesian Learning Algorithm for Estimation of
Interaction Kernels in Motsch--Tadmor Model* (`arXiv:2505.07068`,
`main_SBL.tex`).

## Main declarations

* **Regression matrices and empirical loss**:
  `Papers.arxiv_2505_07068.RowIdx`, `Papers.arxiv_2505_07068.regressionMatrix`,
  `Papers.arxiv_2505_07068.sourcePrintedRegressionMatrix`,
  `Papers.arxiv_2505_07068.secondOrderRegressionMatrix`,
  `Papers.arxiv_2505_07068.empiricalLoss`, `Papers.arxiv_2505_07068.normalizedGramMatrix`, with
  `_def` and `@[simp, grind =]` `_apply` APIs.
* **Quadratic-form and kernel equivalences**:
  `Papers.arxiv_2505_07068.regressionMatrix_mulVec_apply`,
  `Papers.arxiv_2505_07068.secondOrderRegressionMatrix_mulVec_apply`,
  `Papers.arxiv_2505_07068.empiricalLoss_eq_inv_mul_norm_sq`,
  `Papers.arxiv_2505_07068.empiricalLoss_eq_dotProduct_normalizedGramMatrix`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_isSymm`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_posSemidef`,
  `Papers.arxiv_2505_07068.empiricalLoss_nonneg`,
  `Papers.arxiv_2505_07068.empiricalLoss_eq_zero_iff_mulVec_eq_zero`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2505_07068.empiricalLoss_eq_zero_iff_normalizedGramMatrix_mulVec_eq_zero`,
  `Papers.arxiv_2505_07068.regressionMatrix_mulVec_eq_zero_of_dynamics`,
  `Papers.arxiv_2505_07068.empiricalLoss_eq_zero_of_dynamics`,
  `Papers.arxiv_2505_07068.secondOrderRegressionMatrix_mulVec_eq_zero_of_dynamics`.
* **Unit-sphere minimization and Proposition 1**:
  `Papers.arxiv_2505_07068.exists_isMinOn_sphere_empiricalLoss`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_of_isMinOn_sphere`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_eq_zero_of_isMinOn_sphere`,
  `Papers.arxiv_2505_07068.normalizedGramMatrix_mulVec_eq_zero_iff_of_isMinOn_sphere`.
* **Counterexamples**:
  `Papers.arxiv_2505_07068.erratum_sourcePrintedRegressionMatrix_ne_zero`,
  `Papers.arxiv_2505_07068.erratum_prop1_sphere_minimizer_ne_zero`.
* **Column-removal de-homogenization**:
  `Papers.arxiv_2505_07068.skipIndex`, `Papers.arxiv_2505_07068.dropCoord`,
  `Papers.arxiv_2505_07068.insertZeroAt`,
  `Papers.arxiv_2505_07068.eq_single_add_insertZeroAt_dropCoord`,
  `Papers.arxiv_2505_07068.single_add_insertZeroAt_ne_zero`,
  `Papers.arxiv_2505_07068.reducedDesignMatrix`, `Papers.arxiv_2505_07068.targetRhsVector`,
  `Papers.arxiv_2505_07068.mulVec_reducedDesignMatrix_eq_targetRhsVector_iff`,
  `Papers.arxiv_2505_07068.reducedDesignMatrix_mulVec_of_mulVec_eq_zero`,
  `Papers.arxiv_2505_07068.regressionMatrix_dehomogenize_iff`.

## Source correspondence

From `main_SBL.tex`:
- Section 1–2 (first-order implicit equation, empirical loss, and regression matrix):
  `regressionMatrix`, `empiricalLoss`, `regressionMatrix_mulVec_eq_zero_of_dynamics`,
  `empiricalLoss_eq_zero_of_dynamics`.
- Section 2 (Proposition 1): `normalizedGramMatrix`, `empiricalLoss_eq_inv_mul_norm_sq`,
  `empiricalLoss_eq_dotProduct_normalizedGramMatrix`, `normalizedGramMatrix_mulVec_eq_zero_iff`,
  `exists_isMinOn_sphere_empiricalLoss`, `normalizedGramMatrix_mulVec_of_isMinOn_sphere`,
  `normalizedGramMatrix_mulVec_eq_zero_of_isMinOn_sphere`.
- Section 3 (column-removal de-homogenized system): `skipIndex`, `dropCoord`, `insertZeroAt`,
  `reducedDesignMatrix`, `targetRhsVector`, `mulVec_reducedDesignMatrix_eq_targetRhsVector_iff`,
  `reducedDesignMatrix_mulVec_of_mulVec_eq_zero`, `regressionMatrix_dehomogenize_iff`.
- Section 4.2 (second-order Cucker–Smale regression matrix): `secondOrderRegressionMatrix`,
  `secondOrderRegressionMatrix_mulVec_apply`,
  `secondOrderRegressionMatrix_mulVec_eq_zero_of_dynamics`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2505_07068

/-! ### Multi-Trajectory Regression Matrices and Empirical Loss -/

section RegressionDefs

/-- Multi-trajectory row index `(m, l, i, α)` over `M` trials, `L` time instants, `N` agents,
and `d` spatial coordinates. -/
abbrev RowIdx (M L N d : ℕ) : Type := Fin M × Fin L × Fin N × Fin d

/-- Repaired first-order regression matrix $\mathbb{A}_{M,L} \in \mathbb{R}^{(M L N d) \times K}$
with block entry
$\sum_{j=1}^N \xi_k(\|\mathbf{x}_j^{(m)}(t_l) - \mathbf{x}_i^{(m)}(t_l)\|)
  (\dot{\mathbf{x}}_i^{(m)}(t_l) - (\mathbf{x}_j^{(m)}(t_l) - \mathbf{x}_i^{(m)}(t_l)))$. -/
noncomputable def regressionMatrix {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (RowIdx M L N d) (Fin K) ℝ :=
  Matrix.of fun (m, l, i, α) k ↦
    (∑ j : Fin N, ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))).ofLp α

lemma regressionMatrix_def {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    regressionMatrix ξ x v = Matrix.of fun (m, l, i, α) k ↦
      (∑ j : Fin N, ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))).ofLp α := by
  rfl

@[simp, grind =]
lemma regressionMatrix_apply {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (m : Fin M) (l : Fin L) (i : Fin N) (α : Fin d) (k : Fin K) :
    regressionMatrix ξ x v (m, l, i, α) k =
      (∑ j : Fin N, ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))).ofLp α := by
  rfl

/-- Regression matrix variant using the reversed relative-position sign
`v m l i - (x m l i - x m l j)`, formalizing the relative-position sign bug. -/
noncomputable def sourcePrintedRegressionMatrix {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (RowIdx M L N d) (Fin K) ℝ :=
  Matrix.of fun (m, l, i, α) k ↦
    (∑ j : Fin N, ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l i - x m l j))).ofLp α

lemma sourcePrintedRegressionMatrix_def {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedRegressionMatrix ξ x v = Matrix.of fun (m, l, i, α) k ↦
      (∑ j : Fin N, ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l i - x m l j))).ofLp α := by
  rfl

@[simp, grind =]
lemma sourcePrintedRegressionMatrix_apply {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (m : Fin M) (l : Fin L) (i : Fin N) (α : Fin d) (k : Fin K) :
    sourcePrintedRegressionMatrix ξ x v (m, l, i, α) k =
      (∑ j : Fin N, ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l i - x m l j))).ofLp α := by
  rfl

/-- Repaired second-order (Cucker--Smale) regression matrix with block entry
$\sum_{j=1}^N \xi_k(\|\mathbf{x}_j^{(m)}(t_l) - \mathbf{x}_i^{(m)}(t_l)\|)
  (m_i \ddot{\mathbf{x}}_i^{(m)}(t_l) -
    (\dot{\mathbf{x}}_j^{(m)}(t_l) - \dot{\mathbf{x}}_i^{(m)}(t_l)))$. -/
noncomputable def secondOrderRegressionMatrix {M L N d K : ℕ} (m : Fin N → ℝ)
    (ξ : Fin K → ℝ → ℝ) (x v a : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (RowIdx M L N d) (Fin K) ℝ :=
  Matrix.of fun (tr, l, i, α) k ↦
    (∑ j : Fin N, ξ k ‖x tr l j - x tr l i‖ • (m i • a tr l i - (v tr l j - v tr l i))).ofLp α

lemma secondOrderRegressionMatrix_def {M L N d K : ℕ} (m : Fin N → ℝ)
    (ξ : Fin K → ℝ → ℝ) (x v a : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    secondOrderRegressionMatrix m ξ x v a = Matrix.of fun (tr, l, i, α) k ↦
      (∑ j : Fin N,
        ξ k ‖x tr l j - x tr l i‖ • (m i • a tr l i - (v tr l j - v tr l i))).ofLp α := by
  rfl

@[simp, grind =]
lemma secondOrderRegressionMatrix_apply {M L N d K : ℕ} (m : Fin N → ℝ)
    (ξ : Fin K → ℝ → ℝ) (x v a : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (tr : Fin M) (l : Fin L) (i : Fin N) (α : Fin d) (k : Fin K) :
    secondOrderRegressionMatrix m ξ x v a (tr, l, i, α) k =
      (∑ j : Fin N,
        ξ k ‖x tr l j - x tr l i‖ • (m i • a tr l i - (v tr l j - v tr l i))).ofLp α := by
  rfl

/-- Empirical implicit-ODE loss $\mathcal{E}_{M,L}(\mathbf{c})$ over `M` trajectories, `L` time
instants, and `N` agents with basis functions `ξ : Fin K → ℝ → ℝ`. -/
noncomputable def empiricalLoss {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) : ℝ :=
  ((N * M * L : ℝ))⁻¹ *
    ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N,
      ‖∑ j : Fin N, ∑ k : Fin K,
        c k • ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))‖ ^ 2

lemma empiricalLoss_def {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    empiricalLoss ξ x v c =
      ((N * M * L : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N,
          ‖∑ j : Fin N, ∑ k : Fin K,
            c k • ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))‖ ^ 2 := by
  rfl

@[simp, grind =]
lemma empiricalLoss_apply {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    empiricalLoss ξ x v c =
      ((N * M * L : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N,
          ‖∑ j : Fin N, ∑ k : Fin K,
            c k • ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))‖ ^ 2 := by
  rfl

/-- Normalized Gram matrix $\frac{1}{NML} \mathbb{A}_{M,L}^{\top} \mathbb{A}_{M,L}$ associated
with `regressionMatrix ξ x v`. -/
noncomputable def normalizedGramMatrix {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin K) (Fin K) ℝ :=
  ((N * M * L : ℝ))⁻¹ • ProbabilityTheory.gramMatrix (regressionMatrix ξ x v)

lemma normalizedGramMatrix_def {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    normalizedGramMatrix ξ x v =
      ((N * M * L : ℝ))⁻¹ • ProbabilityTheory.gramMatrix (regressionMatrix ξ x v) := by
  rfl

@[simp, grind =]
lemma normalizedGramMatrix_apply {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    normalizedGramMatrix ξ x v k₁ k₂ =
      ((N * M * L : ℝ))⁻¹ * ProbabilityTheory.gramMatrix (regressionMatrix ξ x v) k₁ k₂ := by
  rfl

end RegressionDefs

/-! ### Quadratic-Form Equivalence, Kernel Coincidence, and Dynamics Bridge -/

section QuadraticForm

private lemma ofLp_sum_eq {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    (∑ j ∈ s, f j).ofLp α = ∑ j ∈ s, (f j).ofLp α :=
  map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) α) f s

private lemma sum_vec_mulVec_ofLp {N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (r : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) (α : Fin d) :
    ∑ k : Fin K, (∑ j : Fin N, ξ k (r j) • w j).ofLp α * c k =
      (∑ j : Fin N, ∑ k : Fin K, c k • ξ k (r j) • w j).ofLp α := by
  simp_rw [ofLp_sum_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Entrywise expansion of `regressionMatrix ξ x v *ᵥ c`. -/
theorem regressionMatrix_mulVec_apply {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) (m : Fin M) (l : Fin L) (i : Fin N) (α : Fin d) :
    (regressionMatrix ξ x v *ᵥ c) (m, l, i, α) =
      (∑ j : Fin N, ∑ k : Fin K,
        c k • ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))).ofLp α := by
  simp only [Matrix.mulVec, dotProduct, regressionMatrix_apply]
  exact sum_vec_mulVec_ofLp ξ (fun j ↦ ‖x m l j - x m l i‖)
    (fun j ↦ v m l i - (x m l j - x m l i)) c α

/-- Entrywise expansion of `secondOrderRegressionMatrix m ξ x v a *ᵥ c`. -/
theorem secondOrderRegressionMatrix_mulVec_apply {M L N d K : ℕ} (m : Fin N → ℝ)
    (ξ : Fin K → ℝ → ℝ) (x v a : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ) (tr : Fin M) (l : Fin L) (i : Fin N) (α : Fin d) :
    (secondOrderRegressionMatrix m ξ x v a *ᵥ c) (tr, l, i, α) =
      (∑ j : Fin N, ∑ k : Fin K,
        c k • ξ k ‖x tr l j - x tr l i‖ • (m i • a tr l i - (v tr l j - v tr l i))).ofLp α := by
  simp only [Matrix.mulVec, dotProduct, secondOrderRegressionMatrix_apply]
  exact sum_vec_mulVec_ofLp ξ (fun j ↦ ‖x tr l j - x tr l i‖)
    (fun j ↦ m i • a tr l i - (v tr l j - v tr l i)) c α

private lemma sum_sq_regressionMatrix_mulVec {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    ∑ r : RowIdx M L N d, (regressionMatrix ξ x v *ᵥ c) r ^ 2 =
      ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N,
        ‖∑ j : Fin N, ∑ k : Fin K,
          c k • ξ k ‖x m l j - x m l i‖ • (v m l i - (x m l j - x m l i))‖ ^ 2 := by
  simp only [RowIdx, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [regressionMatrix_mulVec_apply]

/-- Exact Euclidean-norm reformulation of the empirical loss:
$\mathcal{E}_{M,L}(\mathbf{c}) = \frac{1}{NML} \|\mathbb{A}_{M,L} \mathbf{c}\|_2^2$. -/
theorem empiricalLoss_eq_inv_mul_norm_sq {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    empiricalLoss ξ x v c =
      ((N * M * L : ℝ))⁻¹ * ‖WithLp.toLp 2 (regressionMatrix ξ x v *ᵥ c)‖ ^ 2 := by
  rw [empiricalLoss_def, EuclideanSpace.real_norm_sq_eq]
  simp only [sum_sq_regressionMatrix_mulVec]

/-- Exact Gram quadratic-form identity:
$\mathcal{E}_{M,L}(\mathbf{c}) =
  \mathbf{c}^\top \left(\frac{1}{NML} \mathbb{A}_{M,L}^\top \mathbb{A}_{M,L}\right) \mathbf{c}$. -/
theorem empiricalLoss_eq_dotProduct_normalizedGramMatrix {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    empiricalLoss ξ x v c = c ⬝ᵥ (normalizedGramMatrix ξ x v *ᵥ c) := by
  rw [empiricalLoss_def, normalizedGramMatrix_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ProbabilityTheory.dotProduct_gramMatrix_mulVec, sum_sq_regressionMatrix_mulVec]

/-- The normalized Gram matrix `normalizedGramMatrix ξ x v` is symmetric. -/
theorem normalizedGramMatrix_isSymm {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    (normalizedGramMatrix ξ x v).IsSymm := by
  rw [Matrix.IsSymm, normalizedGramMatrix_def, Matrix.transpose_smul,
    ProbabilityTheory.gramMatrix_transpose]

/-- The normalized Gram matrix `normalizedGramMatrix ξ x v` is positive semidefinite. -/
theorem normalizedGramMatrix_posSemidef {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    (normalizedGramMatrix ξ x v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using normalizedGramMatrix_isSymm ξ x v
  · rw [star_trivial, ← empiricalLoss_eq_dotProduct_normalizedGramMatrix,
      empiricalLoss_eq_inv_mul_norm_sq]
    positivity

/-- The empirical loss `empiricalLoss ξ x v c` is unconditionally nonnegative. -/
theorem empiricalLoss_nonneg {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    0 ≤ empiricalLoss ξ x v c := by
  rw [empiricalLoss_eq_inv_mul_norm_sq]
  positivity

private lemma nml_inv_pos {N M L : ℕ} (hN : 0 < N) (hM : 0 < M) (hL : 0 < L) :
    (0 : ℝ) < ((N * M * L : ℝ))⁻¹ := by
  positivity

/-- Zero-loss characterization: when `0 < N`, `0 < M`, `0 < L`, `empiricalLoss ξ x v c = 0` if
and only if `regressionMatrix ξ x v *ᵥ c = 0`. -/
theorem empiricalLoss_eq_zero_iff_mulVec_eq_zero {M L N d K : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L) (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    empiricalLoss ξ x v c = 0 ↔ regressionMatrix ξ x v *ᵥ c = 0 := by
  have hpos : (0 : ℝ) < ((N * M * L : ℝ))⁻¹ := nml_inv_pos hN hM hL
  rw [empiricalLoss_eq_inv_mul_norm_sq, mul_eq_zero, or_iff_right hpos.ne', sq_eq_zero_iff,
    norm_eq_zero]
  exact WithLp.toLp_eq_zero 2

/-- Kernel coincidence: when `0 < N`, `0 < M`, `0 < L`,
`normalizedGramMatrix ξ x v *ᵥ c = 0` if and only if `regressionMatrix ξ x v *ᵥ c = 0`. -/
theorem normalizedGramMatrix_mulVec_eq_zero_iff {M L N d K : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L) (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    normalizedGramMatrix ξ x v *ᵥ c = 0 ↔ regressionMatrix ξ x v *ᵥ c = 0 := by
  have hpos : (0 : ℝ) < ((N * M * L : ℝ))⁻¹ := nml_inv_pos hN hM hL
  rw [normalizedGramMatrix_def, Matrix.smul_mulVec, smul_eq_zero, or_iff_right hpos.ne']
  exact ProbabilityTheory.gramMatrix_mulVec_eq_zero_iff (regressionMatrix ξ x v) c

/-- Zero-loss equivalence with the Gram kernel: when `0 < N`, `0 < M`, `0 < L`,
`empiricalLoss ξ x v c = 0` if and only if `normalizedGramMatrix ξ x v *ᵥ c = 0`. -/
theorem empiricalLoss_eq_zero_iff_normalizedGramMatrix_mulVec_eq_zero {M L N d K : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L) (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ) :
    empiricalLoss ξ x v c = 0 ↔ normalizedGramMatrix ξ x v *ᵥ c = 0 := by
  rw [empiricalLoss_eq_zero_iff_mulVec_eq_zero hN hM hL,
    normalizedGramMatrix_mulVec_eq_zero_iff hN hM hL]

private lemma sum_smul_sub_eq_zero_of_dynamics {N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (r : Fin N → ℝ) (lhs : EuclideanSpace ℝ (Fin d))
    (rhs : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ)
    (hdyn : (∑ j : Fin N, ∑ k : Fin K, c k * ξ k (r j)) • lhs =
      ∑ j : Fin N, (∑ k : Fin K, c k * ξ k (r j)) • rhs j) :
    (∑ j : Fin N, ∑ k : Fin K, c k • ξ k (r j) • (lhs - rhs j)) = 0 := by
  have hsplit : (∑ j : Fin N, ∑ k : Fin K, c k • ξ k (r j) • (lhs - rhs j)) =
      (∑ j : Fin N, ∑ k : Fin K, c k * ξ k (r j)) • lhs -
        ∑ j : Fin N, (∑ k : Fin K, c k * ξ k (r j)) • rhs j := by
    calc (∑ j : Fin N, ∑ k : Fin K, c k • ξ k (r j) • (lhs - rhs j))
        = ∑ j : Fin N, ∑ k : Fin K,
            ((c k * ξ k (r j)) • lhs - (c k * ξ k (r j)) • rhs j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_sub, smul_sub, ← smul_assoc, ← smul_assoc, smul_eq_mul]
      _ = (∑ j : Fin N, ∑ k : Fin K, (c k * ξ k (r j)) • lhs) -
            ∑ j : Fin N, ∑ k : Fin K, (c k * ξ k (r j)) • rhs j := by
          simp_rw [Finset.sum_sub_distrib]
      _ = (∑ j : Fin N, ∑ k : Fin K, c k * ξ k (r j)) • lhs -
            ∑ j : Fin N, (∑ k : Fin K, c k * ξ k (r j)) • rhs j := by
          congr 1
          · simp_rw [← Finset.sum_smul]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_smul]
  rw [hsplit, hdyn, sub_self]

/-- First-order implicit ODE bridge: if `(x, v)` satisfies the cleared-denominator Motsch--Tadmor
equation for $\phi = \sum_k c_k \xi_k$, then `regressionMatrix ξ x v *ᵥ c = 0`. -/
theorem regressionMatrix_mulVec_eq_zero_of_dynamics {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ)
    (hdyn : ∀ m l i,
      (∑ j : Fin N, ∑ k : Fin K, c k * ξ k ‖x m l j - x m l i‖) • v m l i =
        ∑ j : Fin N, (∑ k : Fin K, c k * ξ k ‖x m l j - x m l i‖) • (x m l j - x m l i)) :
    regressionMatrix ξ x v *ᵥ c = 0 := by
  ext ⟨m, l, i, α⟩
  rw [regressionMatrix_mulVec_apply, Pi.zero_apply]
  have hvec := sum_smul_sub_eq_zero_of_dynamics ξ (fun j ↦ ‖x m l j - x m l i‖)
    (v m l i) (fun j ↦ x m l j - x m l i) c (hdyn m l i)
  simp [hvec]

/-- Exact zero empirical loss when `(x, v)` satisfies the cleared-denominator Motsch--Tadmor
equation for $\phi = \sum_k c_k \xi_k$. -/
theorem empiricalLoss_eq_zero_of_dynamics {M L N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin K → ℝ)
    (hdyn : ∀ m l i,
      (∑ j : Fin N, ∑ k : Fin K, c k * ξ k ‖x m l j - x m l i‖) • v m l i =
        ∑ j : Fin N, (∑ k : Fin K, c k * ξ k ‖x m l j - x m l i‖) • (x m l j - x m l i)) :
    empiricalLoss ξ x v c = 0 := by
  rw [empiricalLoss_eq_inv_mul_norm_sq, regressionMatrix_mulVec_eq_zero_of_dynamics ξ x v c hdyn]
  simp

/-- Second-order implicit ODE bridge: if `(x, v, a)` satisfies the cleared-denominator second-order
Cucker--Smale / Motsch--Tadmor equation for $\phi = \sum_k c_k \xi_k$, then
`secondOrderRegressionMatrix m ξ x v a *ᵥ c = 0`. -/
theorem secondOrderRegressionMatrix_mulVec_eq_zero_of_dynamics {M L N d K : ℕ} (m : Fin N → ℝ)
    (ξ : Fin K → ℝ → ℝ) (x v a : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (c : Fin K → ℝ)
    (hdyn : ∀ tr l i,
      (∑ j : Fin N, ∑ k : Fin K, c k * ξ k ‖x tr l j - x tr l i‖) • (m i • a tr l i) =
        ∑ j : Fin N, (∑ k : Fin K, c k * ξ k ‖x tr l j - x tr l i‖) • (v tr l j - v tr l i)) :
    secondOrderRegressionMatrix m ξ x v a *ᵥ c = 0 := by
  ext ⟨tr, l, i, α⟩
  rw [secondOrderRegressionMatrix_mulVec_apply, Pi.zero_apply]
  have hvec := sum_smul_sub_eq_zero_of_dynamics ξ (fun j ↦ ‖x tr l j - x tr l i‖)
    (m i • a tr l i) (fun j ↦ v tr l j - v tr l i) c (hdyn tr l i)
  simp [hvec]

end QuadraticForm

/-! ### Unit-Sphere Minimization and Rayleigh Criticality -/

section PropositionOne

/-- Existence of a unit-sphere minimizer of `empiricalLoss ξ x v` whenever `0 < K`. -/
theorem exists_isMinOn_sphere_empiricalLoss {M L N d K : ℕ} (hK : 0 < K)
    (ξ : Fin K → ℝ → ℝ) (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ cHat : Fin K → ℝ, ‖WithLp.toLp 2 cHat‖ = 1 ∧
      IsMinOn (empiricalLoss ξ x v) {c : Fin K → ℝ | ‖WithLp.toLp 2 c‖ = 1} cHat := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let S : Set (EuclideanSpace ℝ (Fin K)) := Metric.sphere 0 1
  have hcomp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hK⟩ 1, by simp [S]⟩
  let f : EuclideanSpace ℝ (Fin K) → ℝ := fun u ↦ empiricalLoss ξ x v u.ofLp
  have hf_cont : Continuous f := by
    have heq : f = fun u : EuclideanSpace ℝ (Fin K) ↦
        ∑ k₁ : Fin K, u k₁ * ∑ k₂ : Fin K, normalizedGramMatrix ξ x v k₁ k₂ * u k₂ := by
      funext u
      simp only [f, empiricalLoss_eq_dotProduct_normalizedGramMatrix, dotProduct, Matrix.mulVec]
    rw [heq]
    fun_prop
  obtain ⟨uHat, huHat_mem, huHat_min⟩ := hcomp.exists_isMinOn hS_ne hf_cont.continuousOn
  refine ⟨uHat.ofLp, ?_, fun c hc ↦ ?_⟩
  · simpa [S] using huHat_mem
  · have hc_mem : WithLp.toLp 2 c ∈ S := by simpa [S] using hc
    exact huHat_min hc_mem

private lemma dotProduct_self_eq_norm_toLp_sq {K : ℕ} (c : Fin K → ℝ) :
    c ⬝ᵥ c = ‖WithLp.toLp 2 c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- First-order Lagrange-multiplier / Rayleigh identity for a unit-sphere minimizer of
`empiricalLoss ξ x v`: every sphere minimizer `cHat` is an eigenvector of
`normalizedGramMatrix ξ x v` with eigenvalue `empiricalLoss ξ x v cHat`. -/
theorem normalizedGramMatrix_mulVec_of_isMinOn_sphere {M L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ) (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    {cHat : Fin K → ℝ} (hcHat : ‖WithLp.toLp 2 cHat‖ = 1)
    (hmin : IsMinOn (empiricalLoss ξ x v) {c : Fin K → ℝ | ‖WithLp.toLp 2 c‖ = 1} cHat) :
    normalizedGramMatrix ξ x v *ᵥ cHat = empiricalLoss ξ x v cHat • cHat := by
  let G : Matrix (Fin K) (Fin K) ℝ := normalizedGramMatrix ξ x v
  let μ : ℝ := empiricalLoss ξ x v cHat
  let w : Fin K → ℝ := G *ᵥ cHat - μ • cHat
  suffices hw : w = 0 from sub_eq_zero.mp hw
  have hc_dot : cHat ⬝ᵥ cHat = 1 := by
    rw [dotProduct_self_eq_norm_toLp_sq, hcHat, one_pow]
  have hμ_dot : cHat ⬝ᵥ (G *ᵥ cHat) = μ := by
    simpa [G, μ] using (empiricalLoss_eq_dotProduct_normalizedGramMatrix ξ x v cHat).symm
  have hw_orth : cHat ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hμ_dot, hc_dot]
  have hw_comm : w ⬝ᵥ cHat = 0 := by
    rw [dotProduct_comm, hw_orth]
  have hw_G : w ⬝ᵥ (G *ᵥ cHat) = w ⬝ᵥ w := by
    have hGc : G *ᵥ cHat = w + μ • cHat := (sub_add_cancel (G *ᵥ cHat) (μ • cHat)).symm
    rw [hGc, dotProduct_add, dotProduct_smul, smul_eq_mul, hw_comm, mul_zero, add_zero]
  have hc_Gw : cHat ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ w := by
    have hsymm : Gᵀ = G := (normalizedGramMatrix_isSymm ξ x v).eq
    rw [Matrix.dotProduct_mulVec]
    conv_lhs => lhs; rhs; rw [← hsymm]
    rw [Matrix.vecMul_transpose, dotProduct_comm, hw_G]
  by_contra hw_ne
  set b : ℝ := w ⬝ᵥ w
  have hb_pos : 0 < b := by
    have hb_nn : 0 ≤ b := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w k)
    have hb_ne : b ≠ 0 := mt dotProduct_self_eq_zero.mp hw_ne
    exact lt_of_le_of_ne hb_nn hb_ne.symm
  set a : ℝ := w ⬝ᵥ (G *ᵥ w) - μ * b
  set t : ℝ := -b / (|a| + 1)
  set s : ℝ := 1 + t ^ 2 * b
  have hs_pos : 0 < s := by positivity
  let c_t : Fin K → ℝ := (Real.sqrt s)⁻¹ • (cHat + t • w)
  have hinner : (cHat + t • w) ⬝ᵥ (cHat + t • w) = s := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hc_dot, hw_orth, hw_comm]
    dsimp [s, b]
    ring
  have hc_t_dot : c_t ⬝ᵥ c_t = 1 := by
    simp only [c_t, dotProduct_smul, smul_dotProduct, smul_eq_mul, hinner]
    have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    field_simp [hsq_ne]
    exact (Real.sq_sqrt hs_pos.le).symm
  have hc_t_norm : ‖WithLp.toLp 2 c_t‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 c_t‖ ^ 2 = 1 ^ 2 := by
      rw [← dotProduct_self_eq_norm_toLp_sq, hc_t_dot, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hle : μ ≤ empiricalLoss ξ x v c_t := hmin hc_t_norm
  have hloss_ct : empiricalLoss ξ x v c_t =
      s⁻¹ * (μ + 2 * t * b + t ^ 2 * (w ⬝ᵥ (G *ᵥ w))) := by
    rw [empiricalLoss_eq_dotProduct_normalizedGramMatrix]
    have hquad : (cHat + t • w) ⬝ᵥ (G *ᵥ (cHat + t • w)) =
        μ + 2 * t * b + t ^ 2 * (w ⬝ᵥ (G *ᵥ w)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hμ_dot, hc_Gw, hw_G]
      dsimp [b]
      ring
    simp only [c_t, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show (cHat + t • w) ⬝ᵥ normalizedGramMatrix ξ x v *ᵥ (cHat + t • w) =
        μ + 2 * t * b + t ^ 2 * (w ⬝ᵥ (G *ᵥ w)) from hquad]
    have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    field_simp [hsq_ne, hs_pos.ne']
    rw [Real.sq_sqrt hs_pos.le, mul_comm]
  rw [hloss_ct] at hle
  have hmul : μ * s ≤ μ + 2 * t * b + t ^ 2 * (w ⬝ᵥ (G *ᵥ w)) := by
    have h := mul_le_mul_of_nonneg_left hle hs_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_comm] at h
    exact h
  have hquad_nn : 0 ≤ 2 * t * b + t ^ 2 * a := by
    dsimp [s, a] at hmul ⊢
    linarith
  have hden_pos : (0 : ℝ) < |a| + 1 := by positivity
  have ha_le : a ≤ |a| := le_abs_self a
  have hcalc : 2 * t * b + t ^ 2 * a =
      -(b ^ 2 * (2 * |a| + 2 - a)) / (|a| + 1) ^ 2 := by
    dsimp [t]
    field_simp [hden_pos.ne']
    ring
  rw [hcalc] at hquad_nn
  have hneg : -(b ^ 2 * (2 * |a| + 2 - a)) / (|a| + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb_pos
      have hlin : 0 < 2 * |a| + 2 - a := by linarith [abs_nonneg a]
      nlinarith
    · positivity
  linarith

/-- Zero-multiplication criterion on the unit sphere: if `cHat` minimizes
`empiricalLoss ξ x v` on `{c | ‖WithLp.toLp 2 c‖ = 1}` and there exists a nonzero vector `c₀`
attaining zero empirical loss, then `normalizedGramMatrix ξ x v *ᵥ cHat = 0`. -/
theorem normalizedGramMatrix_mulVec_eq_zero_of_isMinOn_sphere {M L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ) (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    {cHat : Fin K → ℝ} (hcHat : ‖WithLp.toLp 2 cHat‖ = 1)
    (hmin : IsMinOn (empiricalLoss ξ x v) {c : Fin K → ℝ | ‖WithLp.toLp 2 c‖ = 1} cHat)
    (hex : ∃ c₀ : Fin K → ℝ, c₀ ≠ 0 ∧ empiricalLoss ξ x v c₀ = 0) :
    normalizedGramMatrix ξ x v *ᵥ cHat = 0 := by
  obtain ⟨c₀, hc₀_ne, hc₀_loss⟩ := hex
  set u₀ : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 c₀
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hc₀_ne ((WithLp.toLp_eq_zero 2).mp h)
  have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let c₁ : Fin K → ℝ := ‖u₀‖⁻¹ • c₀
  have hc₁_norm : ‖WithLp.toLp 2 c₁‖ = 1 := by
    change ‖‖u₀‖⁻¹ • u₀‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu₀_norm_pos.ne']
  have hc₁_loss : empiricalLoss ξ x v c₁ = 0 := by
    rw [empiricalLoss_eq_dotProduct_normalizedGramMatrix]
    simp only [c₁, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← empiricalLoss_eq_dotProduct_normalizedGramMatrix, hc₀_loss, mul_zero, mul_zero]
  have hcHat_loss : empiricalLoss ξ x v cHat = 0 := by
    have hle : empiricalLoss ξ x v cHat ≤ empiricalLoss ξ x v c₁ := hmin hc₁_norm
    rw [hc₁_loss] at hle
    exact le_antisymm hle (empiricalLoss_nonneg ξ x v cHat)
  rw [normalizedGramMatrix_mulVec_of_isMinOn_sphere ξ x v hcHat hmin, hcHat_loss, zero_smul]

/-- Characterization of Gram-kernel membership on the unit sphere: for a unit-sphere minimizer
`cHat` of `empiricalLoss ξ x v`, `normalizedGramMatrix ξ x v *ᵥ cHat = 0` holds if and only if
`empiricalLoss ξ x v` admits a nonzero root. -/
theorem normalizedGramMatrix_mulVec_eq_zero_iff_of_isMinOn_sphere {M L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ) (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    {cHat : Fin K → ℝ} (hcHat : ‖WithLp.toLp 2 cHat‖ = 1)
    (hmin : IsMinOn (empiricalLoss ξ x v) {c : Fin K → ℝ | ‖WithLp.toLp 2 c‖ = 1} cHat) :
    normalizedGramMatrix ξ x v *ᵥ cHat = 0 ↔
      ∃ c₀ : Fin K → ℝ, c₀ ≠ 0 ∧ empiricalLoss ξ x v c₀ = 0 := by
  refine ⟨fun hzero ↦ ⟨cHat, ?_, ?_⟩,
    fun hex ↦ normalizedGramMatrix_mulVec_eq_zero_of_isMinOn_sphere ξ x v hcHat hmin hex⟩
  · intro hc_zero
    simp [hc_zero] at hcHat
  · rw [empiricalLoss_eq_dotProduct_normalizedGramMatrix, hzero, dotProduct_zero]

end PropositionOne

/-! ### Source Discrepancy Disproofs -/

section ErrataDisproofs

private lemma norm_toLp_fin_one (r : ℝ) : ‖WithLp.toLp 2 ![r]‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

/-- Counterexample to the reversed relative-position sign regression matrix: on a two-agent
trajectory satisfying the Motsch--Tadmor ODE with kernel `φ ≡ 1`, `regressionMatrix` annihilates
`c = ![1]` with zero empirical loss, whereas `sourcePrintedRegressionMatrix` fails to annihilate
`c`. -/
theorem erratum_sourcePrintedRegressionMatrix_ne_zero :
    let ξ : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
    let c : Fin 1 → ℝ := ![1]
    let x : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
    let v : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
    (∀ m l i,
      v m l i = ∑ j : Fin 2,
        ((∑ k : Fin 1, c k * ξ k ‖x m l j - x m l i‖) /
          (∑ r : Fin 2, ∑ k : Fin 1, c k * ξ k ‖x m l r - x m l i‖)) •
          (x m l j - x m l i)) ∧
      regressionMatrix ξ x v *ᵥ c = 0 ∧
      empiricalLoss ξ x v c = 0 ∧
      sourcePrintedRegressionMatrix ξ x v *ᵥ c ≠ 0 := by
  dsimp only
  let ξ : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
  let c : Fin 1 → ℝ := ![1]
  let x : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
  let v : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  have hode : ∀ m l i,
      v m l i = ∑ j : Fin 2,
        ((∑ k : Fin 1, c k * ξ k ‖x m l j - x m l i‖) /
          (∑ r : Fin 2, ∑ k : Fin 1, c k * ξ k ‖x m l r - x m l i‖)) •
          (x m l j - x m l i) := by
    intro m l i
    ext α
    fin_cases α
    fin_cases i <;>
    · simp only [v, x, ξ, c, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      norm_num
  have hdyn : ∀ m l i,
      (∑ j : Fin 2, ∑ k : Fin 1, c k * ξ k ‖x m l j - x m l i‖) • v m l i =
        ∑ j : Fin 2, (∑ k : Fin 1, c k * ξ k ‖x m l j - x m l i‖) • (x m l j - x m l i) := by
    intro m l i
    ext α
    fin_cases α
    fin_cases i
    · simp [v, x, ξ, c]
    · simp [v, x, ξ, c]
      norm_num
  have hreg : regressionMatrix ξ x v *ᵥ c = 0 :=
    regressionMatrix_mulVec_eq_zero_of_dynamics ξ x v c hdyn
  have hloss : empiricalLoss ξ x v c = 0 :=
    empiricalLoss_eq_zero_of_dynamics ξ x v c hdyn
  have hprinted : sourcePrintedRegressionMatrix ξ x v *ᵥ c ≠ 0 := by
    intro hzero
    have h0 := congrFun hzero (0, 0, 0, 0)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
      sourcePrintedRegressionMatrix_apply, v, x, ξ, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨hode, hreg, hloss, hprinted⟩

/-- Counterexample showing the need for a nontrivial kernel hypothesis in unit-sphere
criticality: without `∃ c₀ ≠ 0, empiricalLoss ξ x v c₀ = 0`, a unit-sphere minimizer `cHat` of
`empiricalLoss ξ x v` need not satisfy `normalizedGramMatrix ξ x v *ᵥ cHat = 0`. Here
`empiricalLoss ξ x v c = 2⁻¹ * ‖WithLp.toLp 2 c‖ ^ 2`, so every unit vector minimizes the loss
on the sphere while `normalizedGramMatrix ξ x v *ᵥ cHat ≠ 0`. -/
theorem erratum_prop1_sphere_minimizer_ne_zero :
    let ξ : Fin 2 → ℝ → ℝ := ![fun r ↦ 1 - r, fun r ↦ r]
    let x : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let v : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
    let cHat : Fin 2 → ℝ := ![1, 0]
    ‖WithLp.toLp 2 cHat‖ = 1 ∧
      IsMinOn (empiricalLoss ξ x v) {c : Fin 2 → ℝ | ‖WithLp.toLp 2 c‖ = 1} cHat ∧
      normalizedGramMatrix ξ x v *ᵥ cHat ≠ 0 ∧
      ∀ c : Fin 2 → ℝ, ‖WithLp.toLp 2 c‖ = 1 → normalizedGramMatrix ξ x v *ᵥ c ≠ 0 := by
  dsimp only
  let ξ : Fin 2 → ℝ → ℝ := ![fun r ↦ 1 - r, fun r ↦ r]
  let x : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
  let v : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
  let cHat : Fin 2 → ℝ := ![1, 0]
  have hdiff01 : x 0 0 1 - x 0 0 0 = WithLp.toLp 2 ![1] := by
    ext α; fin_cases α; simp [x]
  have hdiff10 : x 0 0 0 - x 0 0 1 = WithLp.toLp 2 ![-1] := by
    ext α; fin_cases α; simp [x]
  have hnorm01 : ‖x 0 0 1 - x 0 0 0‖ = 1 := by
    rw [hdiff01, norm_toLp_fin_one]; norm_num
  have hnorm10 : ‖x 0 0 0 - x 0 0 1‖ = 1 := by
    rw [hdiff10, norm_toLp_fin_one]; norm_num
  have hloss_formula : ∀ c : Fin 2 → ℝ,
      empiricalLoss ξ x v c = (2 : ℝ)⁻¹ * (c 0 ^ 2 + c 1 ^ 2) := by
    intro c
    rw [empiricalLoss_def]
    simp only [Nat.cast_ofNat, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
    have ht00 : (v 0 0 0 - (x 0 0 0 - x 0 0 0)) = WithLp.toLp 2 ![1] := by
      ext α; fin_cases α; simp [v, x]
    have ht01 : (v 0 0 0 - (x 0 0 1 - x 0 0 0)) = 0 := by
      ext α; fin_cases α; simp [v, x]
    have ht10 : (v 0 0 1 - (x 0 0 0 - x 0 0 1)) = WithLp.toLp 2 ![1] := by
      ext α; fin_cases α; simp [v, x]
    have ht11 : (v 0 0 1 - (x 0 0 1 - x 0 0 1)) = 0 := by
      ext α; fin_cases α; simp [v, x]
    have hnorm00 : ‖x 0 0 0 - x 0 0 0‖ = 0 := by simp
    have hnorm11 : ‖x 0 0 1 - x 0 0 1‖ = 0 := by simp
    rw [hnorm00, hnorm01, hnorm10, hnorm11, ht00, ht01, ht10, ht11]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, sub_self,
      zero_smul, smul_zero, add_zero, zero_add]
    have hsum0 : (c 0 • (1 : ℝ) • WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![c 0] := by
      ext α; fin_cases α; simp
    have hsum1 : (c 1 • (1 : ℝ) • WithLp.toLp 2 ![1]) = WithLp.toLp 2 ![c 1] := by
      ext α; fin_cases α; simp
    rw [hsum0, hsum1, norm_toLp_fin_one, norm_toLp_fin_one, sq_abs, sq_abs]
    ring
  have hsq_unit : ∀ c : Fin 2 → ℝ, ‖WithLp.toLp 2 c‖ = 1 → c 0 ^ 2 + c 1 ^ 2 = 1 := by
    intro c hc
    have h := congrArg (· ^ 2) hc
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
    simpa using h
  have hcHat_norm : ‖WithLp.toLp 2 cHat‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [cHat]
  have hcHat_min : IsMinOn (empiricalLoss ξ x v) {c : Fin 2 → ℝ | ‖WithLp.toLp 2 c‖ = 1} cHat := by
    intro c hc
    change empiricalLoss ξ x v cHat ≤ empiricalLoss ξ x v c
    rw [hloss_formula cHat, hloss_formula c, hsq_unit cHat hcHat_norm, hsq_unit c hc]
  have hall_ne : ∀ c : Fin 2 → ℝ, ‖WithLp.toLp 2 c‖ = 1 →
      normalizedGramMatrix ξ x v *ᵥ c ≠ 0 := by
    intro c hc hzero
    have hdot : c ⬝ᵥ (normalizedGramMatrix ξ x v *ᵥ c) = 0 := by simp [hzero]
    rw [← empiricalLoss_eq_dotProduct_normalizedGramMatrix, hloss_formula c,
      hsq_unit c hc] at hdot
    norm_num at hdot
  exact ⟨hcHat_norm, hcHat_min, hall_ne cHat hcHat_norm, hall_ne⟩

end ErrataDisproofs

/-! ### Column-Removal Index Map and De-Homogenized Reduction -/

section ColumnRemoval

/-- Column-removal embedding `Fin (K - 1) → Fin K` skipping index `k₀`. -/
def skipIndex {K : ℕ} (k₀ : Fin K) (j : Fin (K - 1)) : Fin K :=
  ⟨if j.1 < k₀.1 then j.1 else j.1 + 1, by
    have hj := j.isLt
    have hk := k₀.isLt
    split_ifs <;> omega⟩

lemma skipIndex_def {K : ℕ} (k₀ : Fin K) (j : Fin (K - 1)) :
    skipIndex k₀ j = ⟨if j.1 < k₀.1 then j.1 else j.1 + 1, by
      have hj := j.isLt
      have hk := k₀.isLt
      split_ifs <;> omega⟩ := by
  rfl

@[simp, grind =]
lemma skipIndex_val {K : ℕ} (k₀ : Fin K) (j : Fin (K - 1)) :
    (skipIndex k₀ j).1 = if j.1 < k₀.1 then j.1 else j.1 + 1 := by
  rfl

/-- `skipIndex k₀` never hits `k₀`. -/
@[simp]
lemma skipIndex_ne {K : ℕ} (k₀ : Fin K) (j : Fin (K - 1)) :
    skipIndex k₀ j ≠ k₀ := by
  intro h
  have hval := congrArg Fin.val h
  rw [skipIndex_val] at hval
  split_ifs at hval with hlt <;> omega

/-- `skipIndex k₀` is injective. -/
lemma skipIndex_injective {K : ℕ} (k₀ : Fin K) :
    Function.Injective (skipIndex k₀) := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  rw [skipIndex_val, skipIndex_val] at hval
  ext
  split_ifs at hval with h₁ h₂ <;> omega

/-- Every index `k ≠ k₀` in `Fin K` lies in the image of `skipIndex k₀`. -/
lemma exists_skipIndex_eq_of_ne {K : ℕ} {k₀ k : Fin K} (hk : k ≠ k₀) :
    ∃ j : Fin (K - 1), skipIndex k₀ j = k := by
  have hk_ne : k.1 ≠ k₀.1 := fun hval ↦ hk (Fin.ext hval)
  refine ⟨⟨if k.1 < k₀.1 then k.1 else k.1 - 1, by
    have hlt := k.isLt
    have hlt₀ := k₀.isLt
    split_ifs <;> omega⟩, ?_⟩
  ext
  rw [skipIndex_val]
  dsimp
  split_ifs <;> omega

/-- The range of `skipIndex k₀` is the complement `{k₀}ᶜ`. -/
lemma range_skipIndex {K : ℕ} (k₀ : Fin K) :
    Set.range (skipIndex k₀) = {k₀}ᶜ := by
  ext k
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ skipIndex_ne k₀ j, fun hk ↦ exists_skipIndex_eq_of_ne hk⟩

/-- Splitting a finite sum over `Fin K` at `k₀` and indexing the remaining terms via
`skipIndex k₀`. -/
lemma sum_univ_eq_add_sum_skipIndex {K : ℕ} {M : Type*} [AddCommMonoid M]
    (k₀ : Fin K) (f : Fin K → M) :
    ∑ k : Fin K, f k = f k₀ + ∑ j : Fin (K - 1), f (skipIndex k₀ j) := by
  have himg : Finset.univ.erase k₀ = Finset.image (skipIndex k₀) Finset.univ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨exists_skipIndex_eq_of_ne, fun ⟨j, hj⟩ ↦ hj ▸ skipIndex_ne k₀ j⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀), himg,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ skipIndex_injective k₀ h)]

/-- Coordinate projection dropping index `k₀` from `c : Fin K → ℝ`. -/
def dropCoord {K : ℕ} (k₀ : Fin K) (c : Fin K → ℝ) (j : Fin (K - 1)) : ℝ :=
  c (skipIndex k₀ j)

lemma dropCoord_def {K : ℕ} (k₀ : Fin K) (c : Fin K → ℝ) :
    dropCoord k₀ c = fun j ↦ c (skipIndex k₀ j) := by
  rfl

@[simp, grind =]
lemma dropCoord_apply {K : ℕ} (k₀ : Fin K) (c : Fin K → ℝ) (j : Fin (K - 1)) :
    dropCoord k₀ c j = c (skipIndex k₀ j) := by
  rfl

lemma dropCoord_add {K : ℕ} (k₀ : Fin K) (c₁ c₂ : Fin K → ℝ) :
    dropCoord k₀ (c₁ + c₂) = dropCoord k₀ c₁ + dropCoord k₀ c₂ := by
  ext j
  simp

lemma dropCoord_smul {K : ℕ} (k₀ : Fin K) (a : ℝ) (c : Fin K → ℝ) :
    dropCoord k₀ (a • c) = a • dropCoord k₀ c := by
  ext j
  simp

/-- Extension of `w : Fin (K - 1) → ℝ` into `Fin K → ℝ` inserting `0` at coordinate `k₀`. -/
def insertZeroAt {K : ℕ} (k₀ : Fin K) (w : Fin (K - 1) → ℝ) : Fin K → ℝ :=
  fun k ↦ if h : k = k₀ then 0 else
    w ⟨if k.1 < k₀.1 then k.1 else k.1 - 1, by
      have hk := k.isLt
      have hk₀ := k₀.isLt
      have hval : k.1 ≠ k₀.1 := fun heq ↦ h (Fin.ext heq)
      split_ifs <;> omega⟩

lemma insertZeroAt_def {K : ℕ} (k₀ : Fin K) (w : Fin (K - 1) → ℝ) :
    insertZeroAt k₀ w = fun k ↦ if h : k = k₀ then 0 else
      w ⟨if k.1 < k₀.1 then k.1 else k.1 - 1, by
        have hk := k.isLt
        have hk₀ := k₀.isLt
        have hval : k.1 ≠ k₀.1 := fun heq ↦ h (Fin.ext heq)
        split_ifs <;> omega⟩ := by
  rfl

@[simp, grind =]
lemma insertZeroAt_self {K : ℕ} (k₀ : Fin K) (w : Fin (K - 1) → ℝ) :
    insertZeroAt k₀ w k₀ = 0 := by
  rw [insertZeroAt_def]
  simp

@[simp, grind =]
lemma insertZeroAt_skipIndex {K : ℕ} (k₀ : Fin K) (w : Fin (K - 1) → ℝ) (j : Fin (K - 1)) :
    insertZeroAt k₀ w (skipIndex k₀ j) = w j := by
  simp only [insertZeroAt_def, skipIndex_ne, ↓reduceDIte]
  congr 1
  ext
  dsimp
  rw [skipIndex_val]
  split_ifs <;> omega

lemma insertZeroAt_add {K : ℕ} (k₀ : Fin K) (w₁ w₂ : Fin (K - 1) → ℝ) :
    insertZeroAt k₀ (w₁ + w₂) = insertZeroAt k₀ w₁ + insertZeroAt k₀ w₂ := by
  ext k
  by_cases hk : k = k₀
  · subst hk; simp
  · obtain ⟨j, rfl⟩ := exists_skipIndex_eq_of_ne hk
    simp

lemma insertZeroAt_smul {K : ℕ} (k₀ : Fin K) (a : ℝ) (w : Fin (K - 1) → ℝ) :
    insertZeroAt k₀ (a • w) = a • insertZeroAt k₀ w := by
  ext k
  by_cases hk : k = k₀
  · subst hk; simp
  · obtain ⟨j, rfl⟩ := exists_skipIndex_eq_of_ne hk
    simp

@[simp, grind =]
lemma dropCoord_insertZeroAt {K : ℕ} (k₀ : Fin K) (w : Fin (K - 1) → ℝ) :
    dropCoord k₀ (insertZeroAt k₀ w) = w := by
  ext j
  simp

/-- Canonical decomposition of `c : Fin K → ℝ` along coordinate `k₀`:
`c = c k₀ • Pi.single k₀ 1 + insertZeroAt k₀ (dropCoord k₀ c)`. -/
lemma eq_single_add_insertZeroAt_dropCoord {K : ℕ} (k₀ : Fin K) (c : Fin K → ℝ) :
    c = c k₀ • Pi.single k₀ 1 + insertZeroAt k₀ (dropCoord k₀ c) := by
  ext k
  by_cases hk : k = k₀
  · subst hk; simp
  · obtain ⟨j, rfl⟩ := exists_skipIndex_eq_of_ne hk
    simp

/-- The de-homogenized vector `Pi.single k₀ 1 + insertZeroAt k₀ w` has `k₀`-th coordinate `1`
and is therefore always nonzero. -/
lemma single_add_insertZeroAt_ne_zero {K : ℕ} (k₀ : Fin K) (w : Fin (K - 1) → ℝ) :
    Pi.single k₀ 1 + insertZeroAt k₀ w ≠ 0 := by
  intro h
  have hk₀ := congrFun h k₀
  simp at hk₀

/-- Column-removed design matrix $\mathbb{A}_{-k_0}$ obtained by dropping column `k₀`. -/
def reducedDesignMatrix {ι : Type*} {K : ℕ} (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K) :
    Matrix ι (Fin (K - 1)) ℝ :=
  Matrix.of fun i j ↦ A i (skipIndex k₀ j)

lemma reducedDesignMatrix_def {ι : Type*} {K : ℕ} (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K) :
    reducedDesignMatrix A k₀ = Matrix.of fun i j ↦ A i (skipIndex k₀ j) := by
  rfl

@[simp, grind =]
lemma reducedDesignMatrix_apply {ι : Type*} {K : ℕ} (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K)
    (i : ι) (j : Fin (K - 1)) :
    reducedDesignMatrix A k₀ i j = A i (skipIndex k₀ j) := by
  rfl

/-- Target right-hand side vector $\mathbf{b} = -\mathbb{A}_{k_0}$ formed from the negated
`k₀`-th column of `A`. -/
def targetRhsVector {ι : Type*} {K : ℕ} (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K) : ι → ℝ :=
  fun i ↦ - A i k₀

lemma targetRhsVector_def {ι : Type*} {K : ℕ} (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K) :
    targetRhsVector A k₀ = fun i ↦ - A i k₀ := by
  rfl

@[simp, grind =]
lemma targetRhsVector_apply {ι : Type*} {K : ℕ} (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K) (i : ι) :
    targetRhsVector A k₀ i = - A i k₀ := by
  rfl

/-- Exact equivalence with the de-homogenized column-removal system:
`reducedDesignMatrix A k₀ *ᵥ w = targetRhsVector A k₀` if and only if
`A *ᵥ (Pi.single k₀ 1 + insertZeroAt k₀ w) = 0`. -/
theorem mulVec_reducedDesignMatrix_eq_targetRhsVector_iff {ι : Type*} {K : ℕ}
    (A : Matrix ι (Fin K) ℝ) (k₀ : Fin K) (w : Fin (K - 1) → ℝ) :
    reducedDesignMatrix A k₀ *ᵥ w = targetRhsVector A k₀ ↔
      A *ᵥ (Pi.single k₀ 1 + insertZeroAt k₀ w) = 0 := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hrow : (A *ᵥ (Pi.single k₀ 1 + insertZeroAt k₀ w)) i =
      A i k₀ + (reducedDesignMatrix A k₀ *ᵥ w) i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_univ_eq_add_sum_skipIndex k₀]
    simp only [Pi.add_apply, Pi.single_eq_same, insertZeroAt_self, add_zero, mul_one,
      Pi.single_eq_of_ne (skipIndex_ne k₀ _), zero_add, insertZeroAt_skipIndex,
      reducedDesignMatrix_apply]
  rw [hrow, targetRhsVector_apply, Pi.zero_apply, eq_neg_iff_add_eq_zero, add_comm]

/-- Rescaling equivalence: if `A *ᵥ c = 0` and `c k₀ ≠ 0`, then
`w = (c k₀)⁻¹ • dropCoord k₀ c` solves `reducedDesignMatrix A k₀ *ᵥ w = targetRhsVector A k₀`,
and `Pi.single k₀ 1 + insertZeroAt k₀ w = (c k₀)⁻¹ • c`. -/
theorem reducedDesignMatrix_mulVec_of_mulVec_eq_zero {ι : Type*} {K : ℕ}
    {A : Matrix ι (Fin K) ℝ} {k₀ : Fin K} {c : Fin K → ℝ}
    (hA : A *ᵥ c = 0) (hc : c k₀ ≠ 0) :
    reducedDesignMatrix A k₀ *ᵥ ((c k₀)⁻¹ • dropCoord k₀ c) = targetRhsVector A k₀ ∧
      Pi.single k₀ 1 + insertZeroAt k₀ ((c k₀)⁻¹ • dropCoord k₀ c) = (c k₀)⁻¹ • c := by
  have hscaled : Pi.single k₀ 1 + insertZeroAt k₀ ((c k₀)⁻¹ • dropCoord k₀ c) = (c k₀)⁻¹ • c := by
    have hdecomp := congrArg ((c k₀)⁻¹ • ·) (eq_single_add_insertZeroAt_dropCoord k₀ c)
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, ← insertZeroAt_smul] at hdecomp
    exact hdecomp.symm
  refine ⟨(mulVec_reducedDesignMatrix_eq_targetRhsVector_iff A k₀ _).mpr ?_, hscaled⟩
  rw [hscaled, Matrix.mulVec_smul, hA, smul_zero]

/-- Specialization of the de-homogenized column-removal equivalence to `regressionMatrix`:
when `0 < N`, `0 < M`, `0 < L`, the reduced linear system is equivalent to zero empirical loss
at `Pi.single k₀ 1 + insertZeroAt k₀ w`. -/
theorem regressionMatrix_dehomogenize_iff {M L N d K : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L) (ξ : Fin K → ℝ → ℝ)
    (x v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (k₀ : Fin K)
    (w : Fin (K - 1) → ℝ) :
    reducedDesignMatrix (regressionMatrix ξ x v) k₀ *ᵥ w =
        targetRhsVector (regressionMatrix ξ x v) k₀ ↔
      empiricalLoss ξ x v (Pi.single k₀ 1 + insertZeroAt k₀ w) = 0 := by
  rw [mulVec_reducedDesignMatrix_eq_targetRhsVector_iff,
    ← empiricalLoss_eq_zero_iff_mulVec_eq_zero hN hM hL]

end ColumnRemoval

end Papers.arxiv_2505_07068
