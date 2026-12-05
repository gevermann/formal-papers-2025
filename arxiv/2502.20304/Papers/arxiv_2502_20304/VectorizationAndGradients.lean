module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Michael Solomon, Rosemary Renaut,
   Matthias Chung, "Fast $\ell_1$-Regularized EEG Source Localization Using Variable
   Projection", arXiv:2502.20304 (v1), https://arxiv.org/abs/2502.20304v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2502_20304.GraphTV

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vectorization, Kronecker Identities, Sylvester Optimality, and Variable Projection Gradients

Formalization of Section 3.1 and Appendices B.1–B.3 of Solomon, Renaut, and Chung, *Fast
$\ell_1$-Regularized EEG
Source Localization Using Variable Projection* (`arXiv:2502.20304v1`). All declarations are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Vectorization & Kronecker**: `vecEquiv`, `vecEquiv_apply`, `vecEquiv_symm_apply`,
  `inner_vecEquiv_eq_trace`, `sum_abs_vecEquiv_eq_matrixL11Norm`, `kronMat`, `kronMat_def`,
  `kronMat_apply`, `kronMat_transpose`, `vecEquiv_mul_mul`, `eegKronLead`, `eegKronTV`,
  `eegKronTemp`, `eegForwardMatrix`, `eegRhsVec`, `eegKronLead_mulVec`, `eegKronTV_mulVec`,
  `eegKronTemp_mulVec`, `eegForwardMatrix_sub_eegRhsVec_norm_sq`, `eegVecObj`,
  `eegVecObj_eq_eegElasticNetObj`, `eegVecAugLagrangian`,
  `eegVecAugLagrangian_eq_eegAugLagrangian`, `eegKronLead_transpose_mulVec`,
  `eegKronTemp_transpose_mulVec`, `eegKronTV_transpose_mulVec`.
- **ADMM Sylvester optimality**: `eegAdmmBlockH`, `eegAdmmBlockK`, `eegXUpdateObj_eq_block`,
  `isMinOn_eegXUpdateObj_iff_sylvester`.
- **Variable projection & step size**: `varProjSmooth`, `varProjNonsmooth`, `varProjJointObj`,
  `varProjSoftThresholdMap`, `varProjProjectedObj`, `varProjSmoothGrad`,
  `isMinOn_varProjJointObj_y_iff`, `lipschitzWith_varProjSoftThresholdMap`,
  `hasGradientAt_varProjSmooth`, `gradient_varProjSmooth`, `eeg_varProjSmoothGrad_eq_vec`,
  `hasGradientAt_varProjProjectedObj`, `gradient_varProjProjectedObj`, `linearizedStepSize`,
  `isMinOn_linearizedLineSearch_iff`, `eeg_linearizedStepSize_eq`,
  `eeg_linearizedStepSize_eq_norm_sq`.
- **Witnesses**: `vpal_gradient_step_benchmark_witness`,
  `linearizedStepSize_eq314_counterexample`.

## Source correspondence

Anchored to `mainarxiv.tex` (`arXiv:2502.20304v1`): Section 3.1
(`lines 211–260, 307–315`) and Appendices B.1–B.3 (`lines 803–958`).

## Formalization Notes

1. **Envelope gradient penalty (`arXiv:2502.20304v1`, Section 3.1, eq. (256))**: eq. (256) prints
   $\lambda^2$ instead of $\eta^2$ on $\tilde{\mathbf{D}}_2^\top(\tilde{\mathbf{D}}_2\mathbf{x} +
   \mathbf{c} - \mathbf{Z}(\mathbf{x}))$ (eq. (255) and Appendix B.3 eq. (956) display $\eta^2$;
   eq. (937) also prints $-\mathbf{c}$ for $+\mathbf{c}$). `hasGradientAt_varProjProjectedObj`
   proves the exact gradient with weight $\eta^2$.
2. **Linearized step-size numerator (`arXiv:2502.20304v1`, Section 3.1, eq. (314))**: eq. (314)
   prints $+\mathbf{D}_2^\top \mathbf{D}_2 (\mathbf{C}_k - \mathbf{Y}^{(j)})$ instead of
   $+\eta^2 \mathbf{D}_2^\top (\mathbf{C}_k - \mathbf{Y}^{(j)})$. `eeg_linearizedStepSize_eq`
   gives the exact formula and `linearizedStepSize_eq314_counterexample` gives a $2 \times 2$
   counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2502_20304

open Filter Matrix
open scoped Topology Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Column-major vectorization and Kronecker product identities -/

section VectorizationAndKronecker

/-- Column-major vectorization isometric equivalence. -/
noncomputable def vecEquiv (r c : ℕ) :
    Matrix (Fin r) (Fin c) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (c * r)) where
  toFun X := WithLp.toLp 2 fun idx ↦ X (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
  invFun x := Matrix.of fun i j ↦ x (finProdFinEquiv (j, i))
  left_inv _ := by ext; simp
  right_inv x := by
    ext idx; change x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, _)) = x idx
    rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' X := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      frobenius_norm_sq_eq_sum_sq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change X (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 _ ^ 2 = X i j ^ 2
    rw [Equiv.symm_apply_apply]

/-- Coordinate evaluation of `vecEquiv`. -/
@[simp, grind =] theorem vecEquiv_apply (r c : ℕ) (X : Matrix (Fin r) (Fin c) ℝ)
    (idx : Fin (c * r)) :
    vecEquiv r c X idx = X (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1 := rfl

/-- Entrywise evaluation of `(vecEquiv r c).symm`. -/
@[simp, grind =] theorem vecEquiv_symm_apply (r c : ℕ) (x : EuclideanSpace ℝ (Fin (c * r)))
    (i : Fin r) (j : Fin c) : (vecEquiv r c).symm x i j = x (finProdFinEquiv (j, i)) := rfl

/-- Inner product of vectorized matrices equals `\mathrm{tr}(Xᵀ Y)`. -/
theorem inner_vecEquiv_eq_trace (r c : ℕ) (X Y : Matrix (Fin r) (Fin c) ℝ) :
    ⟪vecEquiv r c X, vecEquiv r c Y⟫_ℝ = Matrix.trace (Xᵀ * Y) := by
  rw [PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [vecEquiv_apply, Equiv.symm_apply_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply, mul_comm]

/-- Entrywise `ℓ₁` norm of `vecEquiv r c X` equals `matrixL11Norm X`. -/
theorem sum_abs_vecEquiv_eq_matrixL11Norm (r c : ℕ) (X : Matrix (Fin r) (Fin c) ℝ) :
    (∑ idx : Fin (c * r), |(vecEquiv r c X) idx|) = matrixL11Norm X := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm,
    show matrixL11Norm X = ∑ i : Fin r, ∑ j : Fin c, |X i j| from rfl]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change |X (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2 _| = |X i j|
  rw [Equiv.symm_apply_apply]

/-- Reindexed Kronecker product `kronMat A B` on `Fin (l * n) × Fin (m * p)`. -/
def kronMat {l m n p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (l * n)) (Fin (m * p)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker A B)
/-- Definitional unfolding of `kronMat`. -/
theorem kronMat_def {l m n p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    kronMat A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kronecker A B) := rfl

/-- Entrywise evaluation of `kronMat A B`. -/
@[simp, grind =] theorem kronMat_apply {l m n p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (i : Fin (l * n)) (j : Fin (m * p)) :
    kronMat A B i j = A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by simp [kronMat]

/-- Transpose distributes over `kronMat`. -/
@[simp, grind =] theorem kronMat_transpose {l m n p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) : (kronMat A B)ᵀ = kronMat Aᵀ Bᵀ := by
  ext; simp [kronMat_apply]

/-- Kronecker-vectorization identity: `(Cᵀ ⊗ A) \mathrm{vec}(X) = \mathrm{vec}(A X C)`. -/
theorem vecEquiv_mul_mul {r c r' c' : ℕ} (A : Matrix (Fin r') (Fin r) ℝ)
    (X : Matrix (Fin r) (Fin c) ℝ) (C : Matrix (Fin c) (Fin c') ℝ) :
    WithLp.toLp 2 (kronMat Cᵀ A *ᵥ (vecEquiv r c X).ofLp) = vecEquiv r' c' (A * X * C) := by
  ext idx; rcases hq : finProdFinEquiv.symm idx with ⟨j', i'⟩
  simp only [Matrix.mulVec, dotProduct, vecEquiv_apply, hq]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [kronMat_apply, hq, Equiv.symm_apply_apply, Matrix.transpose_apply]; ring

/-- Kronecker lead-field operator `\tilde{L} = I_T ⊗ L`. -/
def eegKronLead (p n T : ℕ) (L : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin (T * p)) (Fin (T * n)) ℝ := kronMat (1 : Matrix (Fin T) (Fin T) ℝ) L
/-- Definitional unfolding of `eegKronLead`. -/
theorem eegKronLead_def (p n T : ℕ) (L : Matrix (Fin p) (Fin n) ℝ) :
    eegKronLead p n T L = kronMat (1 : Matrix (Fin T) (Fin T) ℝ) L := rfl

/-- Kronecker spatial graph-TV operator `\tilde{D}_2 = I_T ⊗ D_2`. -/
def eegKronTV {n m : ℕ} (T : ℕ) (G : WeightedEdgeGraph n m) :
    Matrix (Fin (T * m)) (Fin (T * n)) ℝ :=
  kronMat (1 : Matrix (Fin T) (Fin T) ℝ) (graphTVMatrix G)
/-- Definitional unfolding of `eegKronTV`. -/
theorem eegKronTV_def {n m : ℕ} (T : ℕ) (G : WeightedEdgeGraph n m) :
    eegKronTV T G = kronMat (1 : Matrix (Fin T) (Fin T) ℝ) (graphTVMatrix G) := rfl

/-- Kronecker temporal finite-difference operator `\tilde{D}_1 = D_1ᵀ ⊗ I_n`. -/
def eegKronTemp (n T : ℕ) : Matrix (Fin ((T - 1) * n)) (Fin (T * n)) ℝ :=
  kronMat (temporalDiffMatrix T)ᵀ (1 : Matrix (Fin n) (Fin n) ℝ)
/-- Definitional unfolding of `eegKronTemp`. -/
theorem eegKronTemp_def (n T : ℕ) :
    eegKronTemp n T = kronMat (temporalDiffMatrix T)ᵀ (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Stacked forward-temporal Kronecker matrix `A = [I_T ⊗ L ; λ (D_1ᵀ ⊗ I_n)]`. -/
def eegForwardMatrix {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin (T * p + (T - 1) * n)) (Fin (T * n)) ℝ := Matrix.of fun i j ↦
  match finSumFinEquiv.symm i with
  | Sum.inl i₁ => eegKronLead p n T L i₁ j | Sum.inr i₂ => (lam • eegKronTemp n T) i₂ j
/-- Definitional unfolding of `eegForwardMatrix`. -/
theorem eegForwardMatrix_def {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ) :
    eegForwardMatrix L lam = Matrix.of fun i j ↦ match finSumFinEquiv.symm i with
      | Sum.inl i₁ => eegKronLead p n T L i₁ j | Sum.inr i₂ => (lam • eegKronTemp n T) i₂ j := rfl

/-- Stacked right-hand-side vector `w = [\mathrm{vec}(B) ; 0_{n(T - 1)}]`. -/
noncomputable def eegRhsVec {p n T : ℕ} (B : Matrix (Fin p) (Fin T) ℝ) :
    EuclideanSpace ℝ (Fin (T * p + (T - 1) * n)) := WithLp.toLp 2 fun i ↦
  match finSumFinEquiv.symm i with | Sum.inl i₁ => vecEquiv p T B i₁ | Sum.inr _ => 0
/-- Definitional unfolding of `eegRhsVec`. -/
theorem eegRhsVec_def {p n T : ℕ} (B : Matrix (Fin p) (Fin T) ℝ) :
    eegRhsVec (n := n) B = WithLp.toLp 2 fun i ↦ match finSumFinEquiv.symm i with
      | Sum.inl i₁ => vecEquiv p T B i₁ | Sum.inr _ => 0 := rfl

/-- Action of `eegKronLead`: `(I_T ⊗ L) \mathrm{vec}(X) = \mathrm{vec}(L X)`. -/
theorem eegKronLead_mulVec {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) :
    WithLp.toLp 2 (eegKronLead p n T L *ᵥ (vecEquiv n T X).ofLp) = vecEquiv p T (L * X) := by
  rw [eegKronLead_def, ← Matrix.transpose_one, vecEquiv_mul_mul, Matrix.mul_one]

/-- Action of `eegKronTV`: `(I_T ⊗ D_2) \mathrm{vec}(X) = \mathrm{vec}(D_2 X)`. -/
theorem eegKronTV_mulVec {n m T : ℕ} (G : WeightedEdgeGraph n m)
    (X : Matrix (Fin n) (Fin T) ℝ) :
    WithLp.toLp 2 (eegKronTV T G *ᵥ (vecEquiv n T X).ofLp) =
      vecEquiv m T (graphTVMatrix G * X) := by
  rw [eegKronTV_def, ← Matrix.transpose_one, vecEquiv_mul_mul, Matrix.mul_one]

/-- Action of `eegKronTemp`: `(D_1ᵀ ⊗ I_n) \mathrm{vec}(X) = \mathrm{vec}(X D_1)`. -/
theorem eegKronTemp_mulVec {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) :
    WithLp.toLp 2 (eegKronTemp n T *ᵥ (vecEquiv n T X).ofLp) =
      vecEquiv n (T - 1) (X * temporalDiffMatrix T) := by
  rw [eegKronTemp_def, vecEquiv_mul_mul, Matrix.one_mul]

/-- Transpose action of `eegKronLead`: `(I_T ⊗ L)ᵀ \mathrm{vec}(Y) = \mathrm{vec}(Lᵀ Y)`. -/
theorem eegKronLead_transpose_mulVec {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (Y : Matrix (Fin p) (Fin T) ℝ) :
    WithLp.toLp 2 ((eegKronLead p n T L)ᵀ *ᵥ (vecEquiv p T Y).ofLp) = vecEquiv n T (Lᵀ * Y) := by
  rw [eegKronLead_def, kronMat_transpose, vecEquiv_mul_mul, Matrix.mul_one]

/-- Transpose action of `eegKronTemp`: `(D_1ᵀ ⊗ I_n)ᵀ \mathrm{vec}(Z) = \mathrm{vec}(Z D_1ᵀ)`. -/
theorem eegKronTemp_transpose_mulVec {n T : ℕ} (Z : Matrix (Fin n) (Fin (T - 1)) ℝ) :
    WithLp.toLp 2 ((eegKronTemp n T)ᵀ *ᵥ (vecEquiv n (T - 1) Z).ofLp) =
      vecEquiv n T (Z * (temporalDiffMatrix T)ᵀ) := by
  rw [eegKronTemp_def, kronMat_transpose, vecEquiv_mul_mul, Matrix.transpose_one, Matrix.one_mul]

/-- Transpose action of `eegKronTV`: `(I_T ⊗ D_2)ᵀ \mathrm{vec}(Y) = \mathrm{vec}(D_2ᵀ Y)`. -/
theorem eegKronTV_transpose_mulVec {n m T : ℕ} (G : WeightedEdgeGraph n m)
    (Y : Matrix (Fin m) (Fin T) ℝ) : WithLp.toLp 2 ((eegKronTV T G)ᵀ *ᵥ (vecEquiv m T Y).ofLp) =
      vecEquiv n T ((graphTVMatrix G)ᵀ * Y) := by
  rw [eegKronTV_def, kronMat_transpose, vecEquiv_mul_mul, Matrix.mul_one]

private lemma eegForwardMatrix_mulVec_inl {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin (T * n))) (i₁ : Fin (T * p)) :
    (eegForwardMatrix L lam *ᵥ v.ofLp) (finSumFinEquiv (Sum.inl i₁)) =
      (eegKronLead p n T L *ᵥ v.ofLp) i₁ := by
  simp [Matrix.mulVec, dotProduct, eegForwardMatrix_def]

private lemma eegForwardMatrix_mulVec_inr {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (lam : ℝ)
    (v : EuclideanSpace ℝ (Fin (T * n))) (i₂ : Fin ((T - 1) * n)) :
    (eegForwardMatrix L lam *ᵥ v.ofLp) (finSumFinEquiv (Sum.inr i₂)) =
      lam * (eegKronTemp n T *ᵥ v.ofLp) i₂ := by
  simp [Matrix.mulVec, dotProduct, eegForwardMatrix_def, mul_assoc, ← Finset.mul_sum]

/-- Least-squares norm identity `‖A \mathrm{vec}(X) - w‖₂² = ‖L X - B‖_F² + λ² ‖X D_1‖_F²`. -/
theorem eegForwardMatrix_sub_eegRhsVec_norm_sq {p n T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (lam : ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    ‖WithLp.toLp 2 (eegForwardMatrix L lam *ᵥ (vecEquiv n T X).ofLp) - eegRhsVec B‖ ^ 2 =
      ‖L * X - B‖ ^ 2 + lam ^ 2 * ‖X * temporalDiffMatrix T‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · rw [← (vecEquiv p T).norm_map, map_sub, ← eegKronLead_mulVec L X,
    EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, eegForwardMatrix_mulVec_inl, eegRhsVec_def,
      Equiv.symm_apply_apply]
  · rw [← (vecEquiv n (T - 1)).norm_map, ← eegKronTemp_mulVec X, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, eegForwardMatrix_mulVec_inr, eegRhsVec_def,
      Equiv.symm_apply_apply, sub_zero]; ring

/-- Vectorized EEG generalized elastic net objective `f(x)`. -/
noncomputable def eegVecObj {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam mu : ℝ)
    (x : EuclideanSpace ℝ (Fin (T * n))) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (eegForwardMatrix L lam *ᵥ x.ofLp) - eegRhsVec B‖ ^ 2 +
    mu * ∑ idx : Fin (T * m), |(eegKronTV T G *ᵥ x.ofLp) idx|
/-- Definitional unfolding of `eegVecObj`. -/
theorem eegVecObj_def {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin p) (Fin T) ℝ)
    (G : WeightedEdgeGraph n m) (lam mu : ℝ) (x : EuclideanSpace ℝ (Fin (T * n))) :
    eegVecObj L B G lam mu x =
      (1 / 2) * ‖WithLp.toLp 2 (eegForwardMatrix L lam *ᵥ x.ofLp) - eegRhsVec B‖ ^ 2 +
        mu * ∑ idx : Fin (T * m), |(eegKronTV T G *ᵥ x.ofLp) idx| := rfl

/-- Exact equivalence between `eegVecObj` and `eegElasticNetObj`. -/
theorem eegVecObj_eq_eegElasticNetObj {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam mu : ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) :
    eegVecObj L B G lam mu (vecEquiv n T X) = eegElasticNetObj L B G lam mu X := by
  have htv : (∑ idx : Fin (T * m), |(eegKronTV T G *ᵥ (vecEquiv n T X).ofLp) idx|) =
      matrixL11Norm (graphTVMatrix G * X) := by
    rw [← sum_abs_vecEquiv_eq_matrixL11Norm, ← eegKronTV_mulVec G X]
  rw [eegVecObj_def, eegForwardMatrix_sub_eegRhsVec_norm_sq, htv,
    show eegElasticNetObj L B G lam mu X = (1 / 2) * ‖L * X - B‖ ^ 2 +
      (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 +
      mu * matrixL11Norm (graphTVMatrix G * X) from rfl]; ring

/-- Vectorized EEG augmented Lagrangian `\mathcal{L}_{\mathrm{aug}}(x, y; c)`. -/
noncomputable def eegVecAugLagrangian {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam mu eta : ℝ)
    (x : EuclideanSpace ℝ (Fin (T * n))) (y c : EuclideanSpace ℝ (Fin (T * m))) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (eegForwardMatrix L lam *ᵥ x.ofLp) - eegRhsVec B‖ ^ 2 +
    (eta ^ 2 / 2) * ‖WithLp.toLp 2 (eegKronTV T G *ᵥ x.ofLp) - y + c‖ ^ 2 +
    mu * ∑ idx : Fin (T * m), |y idx| - (eta ^ 2 / 2) * ‖c‖ ^ 2
/-- Definitional unfolding of `eegVecAugLagrangian`. -/
theorem eegVecAugLagrangian_def {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam mu eta : ℝ)
    (x : EuclideanSpace ℝ (Fin (T * n))) (y c : EuclideanSpace ℝ (Fin (T * m))) :
    eegVecAugLagrangian L B G lam mu eta x y c =
      (1 / 2) * ‖WithLp.toLp 2 (eegForwardMatrix L lam *ᵥ x.ofLp) - eegRhsVec B‖ ^ 2 +
        (eta ^ 2 / 2) * ‖WithLp.toLp 2 (eegKronTV T G *ᵥ x.ofLp) - y + c‖ ^ 2 +
        mu * ∑ idx : Fin (T * m), |y idx| - (eta ^ 2 / 2) * ‖c‖ ^ 2 := rfl

/-- Exact equivalence between `eegVecAugLagrangian` and `eegAugLagrangian`. -/
theorem eegVecAugLagrangian_eq_eegAugLagrangian {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam mu eta : ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    eegVecAugLagrangian L B G lam mu eta (vecEquiv n T X) (vecEquiv m T Y) (vecEquiv m T C) =
      eegAugLagrangian L B G lam mu eta X Y C := by
  rw [eegVecAugLagrangian_def, eegForwardMatrix_sub_eegRhsVec_norm_sq, eegKronTV_mulVec,
    ← map_sub, ← map_add, (vecEquiv m T).norm_map, (vecEquiv m T).norm_map,
    sum_abs_vecEquiv_eq_matrixL11Norm, show eegAugLagrangian L B G lam mu eta X Y C =
      (1 / 2) * ‖L * X - B‖ ^ 2 + (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 +
      mu * matrixL11Norm Y + (eta ^ 2 / 2) * ‖graphTVMatrix G * X - Y + C‖ ^ 2 -
      (eta ^ 2 / 2) * ‖C‖ ^ 2 from rfl]; ring

end VectorizationAndKronecker

/-! ### 2. ADMM Sylvester equation optimality -/

section ADMMSylvester

/-- Block matrix `H = [L ; η D_2]` for the ADMM `X`-subproblem. -/
def eegAdmmBlockH {p n m : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (G : WeightedEdgeGraph n m)
    (eta : ℝ) : Matrix (Fin (p + m)) (Fin n) ℝ := Matrix.of fun i j ↦
  match finSumFinEquiv.symm i with
  | Sum.inl i₁ => L i₁ j | Sum.inr i₂ => eta * graphTVMatrix G i₂ j
/-- Definitional unfolding of `eegAdmmBlockH`. -/
theorem eegAdmmBlockH_def {p n m : ℕ} (L : Matrix (Fin p) (Fin n) ℝ) (G : WeightedEdgeGraph n m)
    (eta : ℝ) : eegAdmmBlockH L G eta = Matrix.of fun i j ↦ match finSumFinEquiv.symm i with
      | Sum.inl i₁ => L i₁ j | Sum.inr i₂ => eta * graphTVMatrix G i₂ j := rfl

/-- Block target matrix `K = [B ; η (Y - C)]` for the ADMM `X`-subproblem. -/
def eegAdmmBlockK {p m T : ℕ} (B : Matrix (Fin p) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ)
    (eta : ℝ) : Matrix (Fin (p + m)) (Fin T) ℝ := Matrix.of fun i t ↦
  match finSumFinEquiv.symm i with | Sum.inl i₁ => B i₁ t | Sum.inr i₂ => eta * (Y i₂ t - C i₂ t)
/-- Definitional unfolding of `eegAdmmBlockK`. -/
theorem eegAdmmBlockK_def {p m T : ℕ} (B : Matrix (Fin p) (Fin T) ℝ)
    (Y C : Matrix (Fin m) (Fin T) ℝ) (eta : ℝ) :
    eegAdmmBlockK B Y C eta = Matrix.of fun i t ↦ match finSumFinEquiv.symm i with
      | Sum.inl i₁ => B i₁ t | Sum.inr i₂ => eta * (Y i₂ t - C i₂ t) := rfl

/-- Block least-squares reformulation of the ADMM `X`-update objective `eegXUpdateObj`. -/
theorem eegXUpdateObj_eq_block {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (Y C : Matrix (Fin m) (Fin T) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    eegXUpdateObj L B G lam eta Y C X =
      (1 / 2) * ‖eegAdmmBlockH L G eta * X - eegAdmmBlockK B Y C eta‖ ^ 2 +
        (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 := by
  have hnorm : ‖eegAdmmBlockH L G eta * X - eegAdmmBlockK B Y C eta‖ ^ 2 =
      ‖L * X - B‖ ^ 2 + eta ^ 2 * ‖graphTVMatrix G * X - Y + C‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
      ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg (· ^ 2) ?_
      simp [Matrix.mul_apply, eegAdmmBlockH_def, eegAdmmBlockK_def]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hr : (eegAdmmBlockH L G eta * X - eegAdmmBlockK B Y C eta)
          (finSumFinEquiv (Sum.inr i₂)) t = eta * (graphTVMatrix G * X - Y + C) i₂ t := by
        simp [Matrix.mul_apply, eegAdmmBlockH_def, eegAdmmBlockK_def, mul_assoc, ← Finset.mul_sum]
        ring
      rw [hr, mul_pow]
  rw [show eegXUpdateObj L B G lam eta Y C X = (1 / 2) * ‖L * X - B‖ ^ 2 +
    (lam ^ 2 / 2) * ‖X * temporalDiffMatrix T‖ ^ 2 +
    (eta ^ 2 / 2) * ‖graphTVMatrix G * X - Y + C‖ ^ 2 from rfl, hnorm]; ring

private lemma trace_transpose_mul_mul_right {a b c : ℕ} (U : Matrix (Fin a) (Fin b) ℝ)
    (V : Matrix (Fin a) (Fin c) ℝ) (D : Matrix (Fin c) (Fin b) ℝ) :
    Matrix.trace (Uᵀ * (V * D)) = Matrix.trace ((U * Dᵀ)ᵀ * V) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eegXUpdateObj_add_expansion {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (Y C : Matrix (Fin m) (Fin T) ℝ) (X Δ : Matrix (Fin n) (Fin T) ℝ) :
    eegXUpdateObj L B G lam eta Y C (X + Δ) - eegXUpdateObj L B G lam eta Y C X =
      Matrix.trace (((Lᵀ * L + eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G)) * X +
          lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ) -
          (Lᵀ * B + eta ^ 2 • ((graphTVMatrix G)ᵀ * (Y - C))))ᵀ * Δ) +
        ((1 / 2) * ‖eegAdmmBlockH L G eta * Δ‖ ^ 2 +
          (lam ^ 2 / 2) * ‖Δ * temporalDiffMatrix T‖ ^ 2) := by
  rw [eegXUpdateObj_eq_block L B G lam eta Y C (X + Δ), eegXUpdateObj_eq_block]
  set H := eegAdmmBlockH L G eta; set K := eegAdmmBlockK B Y C eta; set D₁ := temporalDiffMatrix T
  have hHH : Hᵀ * H = Lᵀ * L + eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G) := by
    ext; simp only [H, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      eegAdmmBlockH_def, Matrix.of_apply, Equiv.symm_apply_apply, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hHK : Hᵀ * K = Lᵀ * B + eta ^ 2 • ((graphTVMatrix G)ᵀ * (Y - C)) := by
    ext; simp only [H, K, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Equiv.sum_comp finSumFinEquiv,
      Fintype.sum_sum_type, eegAdmmBlockH_def, eegAdmmBlockK_def, Matrix.of_apply,
      Equiv.symm_apply_apply, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h1 : (1 / 2 : ℝ) * ‖H * (X + Δ) - K‖ ^ 2 - (1 / 2 : ℝ) * ‖H * X - K‖ ^ 2 =
      Matrix.trace ((Hᵀ * H * X - Hᵀ * K)ᵀ * Δ) + (1 / 2 : ℝ) * ‖H * Δ‖ ^ 2 := by
    rw [← (vecEquiv (p + m) T).norm_map, ← (vecEquiv (p + m) T).norm_map,
      ← (vecEquiv (p + m) T).norm_map,
      show H * (X + Δ) - K = (H * X - K) + H * Δ by rw [Matrix.mul_add, add_sub_right_comm],
      map_add, norm_add_sq_real, inner_vecEquiv_eq_trace,
      show (H * X - K)ᵀ * (H * Δ) = (Hᵀ * H * X - Hᵀ * K)ᵀ * Δ by
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.sub_mul, Matrix.mul_assoc]]; ring
  have h2 : (lam ^ 2 / 2) * ‖(X + Δ) * D₁‖ ^ 2 - (lam ^ 2 / 2) * ‖X * D₁‖ ^ 2 =
      Matrix.trace ((lam ^ 2 • (X * D₁ * D₁ᵀ))ᵀ * Δ) + (lam ^ 2 / 2) * ‖Δ * D₁‖ ^ 2 := by
    rw [← (vecEquiv n (T - 1)).norm_map, ← (vecEquiv n (T - 1)).norm_map,
      ← (vecEquiv n (T - 1)).norm_map, Matrix.add_mul, map_add, norm_add_sq_real,
      inner_vecEquiv_eq_trace, trace_transpose_mul_mul_right (X * D₁) Δ D₁,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [add_sub_add_comm, h1, h2, add_add_add_comm, ← Matrix.trace_add, ← Matrix.add_mul,
    ← Matrix.transpose_add, hHH, hHK, add_sub_right_comm]

/-- First-order Sylvester optimality characterization for `eegXUpdateObj`: `X` minimizes
`eegXUpdateObj L B G lam eta Y C` on `Set.univ` iff
`(Lᵀ L + η² D₂ᵀ D₂) X + λ² X D₁ D₁ᵀ = Lᵀ B + η² D₂ᵀ (Y - C)`. -/
theorem isMinOn_eegXUpdateObj_iff_sylvester {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (Y C : Matrix (Fin m) (Fin T) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    IsMinOn (eegXUpdateObj L B G lam eta Y C) Set.univ X ↔
      (Lᵀ * L + eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G)) * X +
          lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ) =
        Lᵀ * B + eta ^ 2 • ((graphTVMatrix G)ᵀ * (Y - C)) := by
  set R : Matrix (Fin n) (Fin T) ℝ :=
    (Lᵀ * L + eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G)) * X +
      lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ) -
    (Lᵀ * B + eta ^ 2 • ((graphTVMatrix G)ᵀ * (Y - C)))
  rw [isMinOn_univ_iff, ← sub_eq_zero]
  change (∀ X', eegXUpdateObj L B G lam eta Y C X ≤ eegXUpdateObj L B G lam eta Y C X') ↔ R = 0
  refine ⟨fun hmin ↦ ?_, fun hR X' ↦ ?_⟩
  · ext i₀ t₀; rw [Matrix.zero_apply]
    let E : Matrix (Fin n) (Fin T) ℝ := Matrix.of fun i t ↦ if i = i₀ ∧ t = t₀ then 1 else 0
    set c₀ : ℝ := (1 / 2) * ‖eegAdmmBlockH L G eta * E‖ ^ 2 +
      (lam ^ 2 / 2) * ‖E * temporalDiffMatrix T‖ ^ 2
    have hquad (ε : ℝ) : 0 ≤ ε * R i₀ t₀ + ε ^ 2 * c₀ := by
      have hle := hmin (X + ε • E)
      have hexp := eegXUpdateObj_add_expansion L B G lam eta Y C X (ε • E)
      have htr : Matrix.trace (Rᵀ * (ε • E)) = ε * R i₀ t₀ := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
        have hcol (t : Fin T) : (Rᵀ * E) t t = if t = t₀ then R i₀ t₀ else 0 := by
          rw [Matrix.mul_apply]; by_cases ht : t = t₀
          · subst ht; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single i₀]
            · simp [E]
            · intro _ _ hi; simp [E, hi]
            · intro hi; exact absurd (Finset.mem_univ i₀) hi
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
            exact Finset.sum_eq_zero fun _ _ ↦ by simp [E, ht]
        simp_rw [Matrix.diag_apply, hcol, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [htr, Matrix.mul_smul, Matrix.smul_mul, norm_smul, norm_smul, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs] at hexp; dsimp [c₀]; linarith
    have hε := hquad (-R i₀ t₀ / (2 * (c₀ + 1))); have hden_pos : 0 < c₀ + 1 := by positivity
    rw [show (-R i₀ t₀ / (2 * (c₀ + 1))) * R i₀ t₀ + (-R i₀ t₀ / (2 * (c₀ + 1))) ^ 2 * c₀ =
      -(R i₀ t₀) ^ 2 * (c₀ + 2) / (4 * (c₀ + 1) ^ 2) by field_simp; ring] at hε
    have hnum_nonneg : 0 ≤ -(R i₀ t₀) ^ 2 * (c₀ + 2) := by
      by_contra hlt; push Not at hlt
      exact absurd hε (not_le_of_gt (div_neg_of_neg_of_pos hlt (by positivity)))
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [show (0 : ℝ) < c₀ + 2 by linarith])
      (sq_nonneg _))
  · have hexp := eegXUpdateObj_add_expansion L B G lam eta Y C X (X' - X)
    change eegXUpdateObj L B G lam eta Y C (X + (X' - X)) - eegXUpdateObj L B G lam eta Y C X =
        Matrix.trace (Rᵀ * (X' - X)) + ((1 / 2) * ‖eegAdmmBlockH L G eta * (X' - X)‖ ^ 2 +
          (lam ^ 2 / 2) * ‖(X' - X) * temporalDiffMatrix T‖ ^ 2) at hexp
    rw [add_sub_cancel, hR, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero,
      zero_add] at hexp
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖eegAdmmBlockH L G eta * (X' - X)‖ ^ 2 +
        (lam ^ 2 / 2) * ‖(X' - X) * temporalDiffMatrix T‖ ^ 2 := by positivity
    linarith

end ADMMSylvester

/-! ### 3. Variable projection objective, envelope gradient, and linearized step size -/

section VariableProjection

/-- Smooth coupling objective `\varphi(x, y; c) = (1/2)‖A x - w‖₂² + (η²/2)‖D_2 x - y + c‖₂²`. -/
noncomputable def varProjSmooth {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : ℝ :=
  (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - w‖ ^ 2 +
    (eta ^ 2 / 2) * ‖WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c‖ ^ 2
/-- Definitional unfolding of `varProjSmooth`. -/
theorem varProjSmooth_def {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : varProjSmooth A w D2 c eta x y =
      (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - w‖ ^ 2 +
        (eta ^ 2 / 2) * ‖WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c‖ ^ 2 := rfl

/-- Nonsmooth `ℓ₁` penalty term `r(y) = μ ‖y‖₁`. -/
noncomputable def varProjNonsmooth {ny : ℕ} (mu : ℝ) (y : EuclideanSpace ℝ (Fin ny)) : ℝ :=
  mu * ∑ i : Fin ny, |y i|
/-- Definitional unfolding of `varProjNonsmooth`. -/
theorem varProjNonsmooth_def {ny : ℕ} (mu : ℝ) (y : EuclideanSpace ℝ (Fin ny)) :
    varProjNonsmooth mu y = mu * ∑ i : Fin ny, |y i| := rfl

/-- Joint variable-projection objective `f_{\mathrm{joint}}(x, y) = \varphi(x, y; c) + r(y)`. -/
noncomputable def varProjJointObj {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta mu : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : ℝ := varProjSmooth A w D2 c eta x y + varProjNonsmooth mu y
/-- Definitional unfolding of `varProjJointObj`. -/
theorem varProjJointObj_def {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta mu : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : varProjJointObj A w D2 c eta mu x y =
      varProjSmooth A w D2 c eta x y + varProjNonsmooth mu y := rfl

/-- Closed-form soft-thresholding map `Z(x) = S_{μ / η²}(D_2 x + c)`. -/
noncomputable def varProjSoftThresholdMap {ny nx : ℕ} (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta mu : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    EuclideanSpace ℝ (Fin ny) :=
  EuclideanSpace.softThreshold (mu / eta ^ 2) (WithLp.toLp 2 (D2 *ᵥ x.ofLp) + c)
/-- Definitional unfolding of `varProjSoftThresholdMap`. -/
theorem varProjSoftThresholdMap_def {ny nx : ℕ} (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta mu : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    varProjSoftThresholdMap D2 c eta mu x =
      EuclideanSpace.softThreshold (mu / eta ^ 2) (WithLp.toLp 2 (D2 *ᵥ x.ofLp) + c) := rfl

/-- Variable-projected reduced objective `f_{\mathrm{proj}}(x) = f_{\mathrm{joint}}(x, Z(x))`. -/
noncomputable def varProjProjectedObj {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta mu : ℝ) (x : EuclideanSpace ℝ (Fin nx)) : ℝ :=
  varProjJointObj A w D2 c eta mu x (varProjSoftThresholdMap D2 c eta mu x)
/-- Definitional unfolding of `varProjProjectedObj`. -/
theorem varProjProjectedObj_def {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta mu : ℝ) (x : EuclideanSpace ℝ (Fin nx)) :
    varProjProjectedObj A w D2 c eta mu x =
      varProjJointObj A w D2 c eta mu x (varProjSoftThresholdMap D2 c eta mu x) := rfl

/-- Partial gradient `∇_x \varphi(x, y; c) = Aᵀ (A x - w) + η² D_2ᵀ (D_2 x - y + c)`. -/
noncomputable def varProjSmoothGrad {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : EuclideanSpace ℝ (Fin nx) :=
  WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) - w).ofLp) +
    eta ^ 2 • WithLp.toLp 2 (D2ᵀ *ᵥ (WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c).ofLp)
/-- Definitional unfolding of `varProjSmoothGrad`. -/
theorem varProjSmoothGrad_def {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : varProjSmoothGrad A w D2 c eta x y =
      WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) - w).ofLp) +
        eta ^ 2 • WithLp.toLp 2 (D2ᵀ *ᵥ (WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c).ofLp) := rfl

/-- Unique global optimality of `varProjSoftThresholdMap` (`0 ≤ μ`, `η ≠ 0`). -/
theorem isMinOn_varProjJointObj_y_iff {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) {eta mu : ℝ} (hmu : 0 ≤ mu) (hη : eta ≠ 0)
    (x : EuclideanSpace ℝ (Fin nx)) (y : EuclideanSpace ℝ (Fin ny)) :
    IsMinOn (fun y' ↦ varProjJointObj A w D2 c eta mu x y') Set.univ y ↔
      y = varProjSoftThresholdMap D2 c eta mu x := by
  set z : EuclideanSpace ℝ (Fin ny) := WithLp.toLp 2 (D2 *ᵥ x.ofLp) + c
  set τ : ℝ := mu / eta ^ 2; have hτ : 0 ≤ τ := div_nonneg hmu (sq_nonneg eta)
  have hη2 : eta ^ 2 ≠ 0 := pow_ne_zero 2 hη; have hη2_pos : 0 < eta ^ 2 := sq_pos_of_ne_zero hη
  have hrewrite (y' : EuclideanSpace ℝ (Fin ny)) : varProjJointObj A w D2 c eta mu x y' =
      (1 / 2) * ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - w‖ ^ 2 +
        eta ^ 2 * ((1 / 2) * ‖z - y'‖ ^ 2 + τ * ∑ i : Fin ny, |y' i|) := by
    rw [varProjJointObj_def, varProjSmooth_def, varProjNonsmooth_def,
      show WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y' + c = z - y' by ext; simp [z]; ring, mul_add,
      show eta ^ 2 * (τ * ∑ i : Fin ny, |y' i|) = mu * ∑ i : Fin ny, |y' i| by
        rw [← mul_assoc, mul_div_cancel₀ mu hη2]]; ring
  rw [isMinOn_univ_iff, varProjSoftThresholdMap_def,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hτ z y]
  exact forall_congr' fun y' ↦ by
    rw [hrewrite y, hrewrite y', add_le_add_iff_left]; exact mul_le_mul_iff_right₀ hη2_pos

/-- Global Lipschitz continuity of `varProjSoftThresholdMap` (`0 ≤ μ`, `η ≠ 0`). -/
theorem lipschitzWith_varProjSoftThresholdMap {ny nx : ℕ} (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) {eta mu : ℝ} (hmu : 0 ≤ mu) (hη : eta ≠ 0) :
    LipschitzWith ‖D2.toEuclideanLin.toContinuousLinearMap‖₊
      (varProjSoftThresholdMap D2 c eta mu) := by
  have hτ : 0 ≤ mu / eta ^ 2 := div_nonneg hmu (sq_pos_of_ne_zero hη).le
  have hadd : LipschitzWith 1 (fun u : EuclideanSpace ℝ (Fin ny) ↦ u + c) :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
  have h1 : LipschitzWith ‖D2.toEuclideanLin.toContinuousLinearMap‖₊
      (fun x : EuclideanSpace ℝ (Fin nx) ↦ WithLp.toLp 2 (D2 *ᵥ x.ofLp) + c) := by
    simpa [Function.comp_def, Matrix.toLpLin_apply] using
      hadd.comp D2.toEuclideanLin.toContinuousLinearMap.lipschitzWith
  have hcomp := (EuclideanSpace.lipschitzWith_softThreshold (J := Fin ny) hτ).comp h1
  rw [one_mul] at hcomp; exact hcomp

private lemma inner_toEuclideanLin_eq_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin.toContinuousLinearMap h⟫_ℝ = ⟪WithLp.toLp 2 (Mᵀ *ᵥ u.ofLp), h⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasGradientAt_half_norm_sq_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : HasGradientAt
      (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ u.ofLp) - v‖ ^ 2)
      (WithLp.toLp 2 (Mᵀ *ᵥ (WithLp.toLp 2 (M *ᵥ x.ofLp) - v).ofLp)) x := by
  let T := M.toEuclideanLin.toContinuousLinearMap
  have hTu (u) : T u = WithLp.toLp 2 (M *ᵥ u.ofLp) := Matrix.toLpLin_apply 2 2 M u
  rw [show (fun u : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ u.ofLp) - v‖ ^ 2) =
      fun u ↦ (1 / 2 : ℝ) * ‖T u - v‖ ^ 2 by ext u; rw [hTu u], hasGradientAt_iff_hasFDerivAt]
  have hf := ((T.hasFDerivAt (x := x)).sub_const v).norm_sq.const_mul (1 / 2 : ℝ)
  have hdual : ((1 / 2 : ℝ) • (2 • (innerSL ℝ) (T x - v) ∘SL T)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (WithLp.toLp 2 (Mᵀ *ᵥ (WithLp.toLp 2 (M *ᵥ x.ofLp) - v).ofLp)) := by
    ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    rw [inner_toEuclideanLin_eq_transpose M (T x - v) h, hTu x]; ring
  rwa [hdual] at hf

/-- Exact Fréchet gradient of `x ↦ varProjSmooth A w D2 c eta x y`. -/
theorem hasGradientAt_varProjSmooth {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : HasGradientAt
      (fun x' ↦ varProjSmooth A w D2 c eta x' y) (varProjSmoothGrad A w D2 c eta x y) x := by
  have h1 := hasGradientAt_half_norm_sq_sub A w x
  have h2 := hasGradientAt_half_norm_sq_sub D2 (y - c) x
  have hdiff (x' : EuclideanSpace ℝ (Fin nx)) :
      WithLp.toLp 2 (D2 *ᵥ x'.ofLp) - y + c = WithLp.toLp 2 (D2 *ᵥ x'.ofLp) - (y - c) := by
    ext; simp; ring
  rw [show (fun x' ↦ varProjSmooth A w D2 c eta x' y) =
      (fun x' ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ x'.ofLp) - w‖ ^ 2) +
        fun x' ↦ eta ^ 2 * ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (D2 *ᵥ x'.ofLp) - (y - c)‖ ^ 2) by
      ext x'; simp only [Pi.add_apply, varProjSmooth_def, hdiff x']; ring,
    show varProjSmoothGrad A w D2 c eta x y =
      WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) - w).ofLp) +
        eta ^ 2 • WithLp.toLp 2 (D2ᵀ *ᵥ (WithLp.toLp 2 (D2 *ᵥ x.ofLp) - (y - c)).ofLp) by
      rw [varProjSmoothGrad_def, hdiff x], hasGradientAt_iff_hasFDerivAt]
  rw [hasGradientAt_iff_hasFDerivAt] at h1 h2
  simpa only [map_add, map_smul] using h1.add (h2.const_mul (eta ^ 2))

/-- `gradient` formula for `x ↦ varProjSmooth A w D2 c eta x y`. -/
theorem gradient_varProjSmooth {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) :
    gradient (fun x' ↦ varProjSmooth A w D2 c eta x' y) x = varProjSmoothGrad A w D2 c eta x y :=
  (hasGradientAt_varProjSmooth A w D2 c eta x y).gradient

/-- Matrix-vectorized identity for `varProjSmoothGrad` (`mainarxiv.tex:260, 956`). -/
theorem eeg_varProjSmoothGrad_eq_vec {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (X : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    varProjSmoothGrad (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G)
        (vecEquiv m T C) eta (vecEquiv n T X) (vecEquiv m T Y) =
      vecEquiv n T (Lᵀ * (L * X - B) +
        lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ) +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * (graphTVMatrix G * X - Y + C))) := by
  have hFt (u : EuclideanSpace ℝ (Fin (T * p))) (v : EuclideanSpace ℝ (Fin ((T - 1) * n))) :
      (eegForwardMatrix L lam)ᵀ *ᵥ (WithLp.toLp 2 fun i ↦ match finSumFinEquiv.symm i with
            | Sum.inl i₁ => u i₁ | Sum.inr i₂ => v i₂).ofLp =
        (eegKronLead p n T L)ᵀ *ᵥ u.ofLp + lam • ((eegKronTemp n T)ᵀ *ᵥ v.ofLp) := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      eegForwardMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.smul_apply,
      Finset.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hrhs : WithLp.toLp 2 (eegForwardMatrix L lam *ᵥ (vecEquiv n T X).ofLp) -
      (eegRhsVec (n := n) B) = WithLp.toLp 2 fun i ↦ match finSumFinEquiv.symm i with
        | Sum.inl i₁ => vecEquiv p T (L * X - B) i₁
        | Sum.inr i₂ => (lam • vecEquiv n (T - 1) (X * temporalDiffMatrix T)) i₂ := by
    ext i; rcases hi : finSumFinEquiv.symm i with i₁ | i₂
    · rw [(Equiv.symm_apply_eq finSumFinEquiv).mp hi]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, eegForwardMatrix_mulVec_inl, eegRhsVec_def,
        Equiv.symm_apply_apply, ← eegKronLead_mulVec L X, map_sub]
    · rw [(Equiv.symm_apply_eq finSumFinEquiv).mp hi]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, eegForwardMatrix_mulVec_inr, eegRhsVec_def,
        Equiv.symm_apply_apply, sub_zero, ← eegKronTemp_mulVec X, PiLp.smul_apply, smul_eq_mul]
  rw [varProjSmoothGrad_def, hrhs, hFt, WithLp.ofLp_smul, Matrix.mulVec_smul,
    show WithLp.toLp 2 ((eegKronLead p n T L)ᵀ *ᵥ (vecEquiv p T (L * X - B)).ofLp +
      lam • (lam • ((eegKronTemp n T)ᵀ *ᵥ
        (vecEquiv n (T - 1) (X * temporalDiffMatrix T)).ofLp))) =
      WithLp.toLp 2 ((eegKronLead p n T L)ᵀ *ᵥ (vecEquiv p T (L * X - B)).ofLp) +
        lam ^ 2 • WithLp.toLp 2 ((eegKronTemp n T)ᵀ *ᵥ
          (vecEquiv n (T - 1) (X * temporalDiffMatrix T)).ofLp) by ext; simp [smul_eq_mul]; ring,
    eegKronLead_transpose_mulVec, eegKronTemp_transpose_mulVec, eegKronTV_mulVec,
    ← map_sub, ← map_add, eegKronTV_transpose_mulVec, ← map_smul, ← map_smul, ← map_add, ←
      map_add]

private lemma hasDerivAt_scalar_moreau_envelope {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - Real.softThreshold τ u) ^ 2 +
      τ * |Real.softThreshold τ u|) (t - Real.softThreshold τ t) t := by
  set M : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * (u - Real.softThreshold τ u) ^ 2 + τ * |Real.softThreshold τ u|
  have hquad (h : ℝ) :
      |M (t + h) - M t - (t - Real.softThreshold τ t) * h| ≤ (1 / 2 : ℝ) * h ^ 2 := by
    set s := Real.softThreshold τ t; set s' := Real.softThreshold τ (t + h)
    have hupper := Real.proximal_gap_softThreshold hτ (t + h) s
    have hlower := Real.proximal_gap_softThreshold hτ t s'
    have hmono : (t - s) * h ≤ (t + h - s') * h := by
      rcases le_total 0 h with hh | hh
      · exact mul_le_mul_of_nonneg_right (Real.monotone_sub_softThreshold hτ (by linarith)) hh
      · exact mul_le_mul_of_nonpos_right (Real.monotone_sub_softThreshold hτ (by linarith)) hh
    have h1 : 0 ≤ (1 / 2 : ℝ) * (s - s') ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * (s' - s) ^ 2 := by positivity
    change |((1 / 2 : ℝ) * (t + h - s') ^ 2 + τ * |s'|) -
      ((1 / 2 : ℝ) * (t - s) ^ 2 + τ * |s|) - (t - s) * h| ≤ (1 / 2 : ℝ) * h ^ 2
    rw [abs_le]; constructor <;> linarith [show (t + h - s) ^ 2 = (t - s) ^ 2 + 2 * (t - s) * h +
      h ^ 2 by ring, show (t - s') ^ 2 = (t + h - s') ^ 2 - 2 * (t + h - s') * h + h ^ 2 by ring]
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ y in 𝓝[≠] t,
      ‖slope M t y - (t - Real.softThreshold τ t)‖ ≤ (1 / 2 : ℝ) * ‖y - t‖ := by
    refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    have hne : y - t ≠ 0 := sub_ne_zero.mpr hy
    have hq := hquad (y - t); rw [add_sub_cancel] at hq
    rw [slope_def_field, Real.norm_eq_abs, Real.norm_eq_abs,
      show (M y - M t) / (y - t) - (t - Real.softThreshold τ t) =
        (M y - M t - (t - Real.softThreshold τ t) * (y - t)) / (y - t) by field_simp, abs_div]
    calc |M y - M t - (t - Real.softThreshold τ t) * (y - t)| / |y - t|
        ≤ ((1 / 2 : ℝ) * (y - t) ^ 2) / |y - t| := div_le_div_of_nonneg_right hq (abs_nonneg _)
      _ = (1 / 2 : ℝ) * |y - t| := by
            rw [← sq_abs (y - t)]; have habs : |y - t| ≠ 0 := abs_ne_zero.mpr hne; field_simp
  have hlim : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - t‖) (𝓝[≠] t) (𝓝 0) := by
    have h0 := (by fun_prop : Continuous fun y : ℝ ↦ (1 / 2 : ℝ) * ‖y - t‖).tendsto t
    simp only [sub_self, norm_zero, mul_zero] at h0; exact tendsto_nhdsWithin_of_tendsto_nhds h0
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- **Envelope Gradient Theorem (`mainarxiv.tex:252-257`)**: for `0 ≤ μ` and `η ≠ 0`,
`varProjProjectedObj` is everywhere Fréchet differentiable on `EuclideanSpace ℝ (Fin nx)`
with exact gradient `varProjSmoothGrad A w D2 c eta x (varProjSoftThresholdMap D2 c eta mu x)`. -/
theorem hasGradientAt_varProjProjectedObj {nw nx ny : ℕ}
    (A : Matrix (Fin nw) (Fin nx) ℝ) (w : EuclideanSpace ℝ (Fin nw))
    (D2 : Matrix (Fin ny) (Fin nx) ℝ) (c : EuclideanSpace ℝ (Fin ny))
    {eta mu : ℝ} (hmu : 0 ≤ mu) (hη : eta ≠ 0) (x : EuclideanSpace ℝ (Fin nx)) :
    HasGradientAt (varProjProjectedObj A w D2 c eta mu)
      (varProjSmoothGrad A w D2 c eta x (varProjSoftThresholdMap D2 c eta mu x)) x := by
  set τ : ℝ := mu / eta ^ 2
  have hτ : 0 ≤ τ := div_nonneg hmu (sq_nonneg eta); have hη2 : eta ^ 2 ≠ 0 := pow_ne_zero 2 hη
  set M : ℝ → ℝ := fun u ↦
    (1 / 2 : ℝ) * (u - Real.softThreshold τ u) ^ 2 + τ * |Real.softThreshold τ u|
  have hdecomp : varProjProjectedObj A w D2 c eta mu =
      (fun u : EuclideanSpace ℝ (Fin nx) ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ u.ofLp) - w‖ ^ 2) +
      fun u : EuclideanSpace ℝ (Fin nx) ↦ eta ^ 2 * ∑ i : Fin ny, M ((D2 *ᵥ u.ofLp) i + c i) := by
    ext u; simp only [Pi.add_apply, varProjProjectedObj_def, varProjJointObj_def,
      varProjSmooth_def, varProjNonsmooth_def, varProjSoftThresholdMap_def]
    have hnorm_eq : ‖WithLp.toLp 2 (D2 *ᵥ u.ofLp) -
        EuclideanSpace.softThreshold τ (WithLp.toLp 2 (D2 *ᵥ u.ofLp) + c) + c‖ ^ 2 =
        ∑ i : Fin ny,
          ((D2 *ᵥ u.ofLp) i + c i - Real.softThreshold τ ((D2 *ᵥ u.ofLp) i + c i)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
        EuclideanSpace.softThreshold_apply]; ring
    have hl1_eq : mu * ∑ i : Fin ny,
        |(EuclideanSpace.softThreshold τ (WithLp.toLp 2 (D2 *ᵥ u.ofLp) + c)) i| =
        eta ^ 2 * ∑ i : Fin ny, τ * |Real.softThreshold τ ((D2 *ᵥ u.ofLp) i + c i)| := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [EuclideanSpace.softThreshold_apply, WithLp.ofLp_add, Pi.add_apply]
      rw [← mul_assoc, mul_div_cancel₀ mu hη2]
    rw [hnorm_eq, hl1_eq]; simp only [M, Finset.mul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h1 := hasGradientAt_half_norm_sq_sub A w x; rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
  let L : Fin ny → EuclideanSpace ℝ (Fin nx) →L[ℝ] ℝ := fun i ↦
    (EuclideanSpace.proj i).comp D2.toEuclideanLin.toContinuousLinearMap
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin ny)),
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin nx) ↦ M ((D2 *ᵥ u.ofLp) i + c i))
        (((D2 *ᵥ x.ofLp) i + c i - Real.softThreshold τ ((D2 *ᵥ x.ofLp) i + c i)) • L i) x := by
    intro i _
    have hlin : HasFDerivAt (fun u ↦ (D2 *ᵥ u.ofLp) i + c i) (L i) x := by
      rw [show (fun u : EuclideanSpace ℝ (Fin nx) ↦ (D2 *ᵥ u.ofLp) i + c i) =
        fun u ↦ L i u + c i by ext u; simp [L, Matrix.toLpLin_apply]]
      simpa using (L i).hasFDerivAt.add_const (c i)
    exact (hasDerivAt_scalar_moreau_envelope hτ ((D2 *ᵥ x.ofLp) i + c i)).comp_hasFDerivAt x hlin
  have hs := HasFDerivAt.sum hterm
  rw [show (∑ i : Fin ny, fun u : EuclideanSpace ℝ (Fin nx) ↦ M ((D2 *ᵥ u.ofLp) i + c i)) =
    fun u ↦ ∑ i : Fin ny, M ((D2 *ᵥ u.ofLp) i + c i) by ext; simp] at hs
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nx)))
          (WithLp.toLp 2 (Aᵀ *ᵥ (WithLp.toLp 2 (A *ᵥ x.ofLp) - w).ofLp)) +
        eta ^ 2 • ∑ i : Fin ny,
          ((D2 *ᵥ x.ofLp) i + c i - Real.softThreshold τ ((D2 *ᵥ x.ofLp) i + c i)) • L i =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nx)))
        (varProjSmoothGrad A w D2 c eta x (varProjSoftThresholdMap D2 c eta mu x)) := by
    ext h; simp only [add_apply, smul_apply, sum_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, varProjSmoothGrad_def, map_add, map_smul]
    congr 1; congr 1; simp only [L, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
      Pi.sub_apply, varProjSoftThresholdMap_def, EuclideanSpace.softThreshold_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdecomp, ← hdual]; exact h1.add (hs.const_mul (eta ^ 2))

/-- `gradient` identity for `varProjProjectedObj` whenever `0 ≤ μ` and `η ≠ 0`. -/
theorem gradient_varProjProjectedObj {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) {eta mu : ℝ} (hmu : 0 ≤ mu) (hη : eta ≠ 0)
    (x : EuclideanSpace ℝ (Fin nx)) : gradient (varProjProjectedObj A w D2 c eta mu) x =
      varProjSmoothGrad A w D2 c eta x (varProjSoftThresholdMap D2 c eta mu x) :=
  (hasGradientAt_varProjProjectedObj A w D2 c hmu hη x).gradient

/-- Linearized optimal step size (`mainarxiv.tex:314`):
`α = ⟪s, ∇_x \varphi(x, y; c)⟫ / (‖A s‖₂² + η² ‖D_2 s‖₂²)`. -/
noncomputable def linearizedStepSize {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x s : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : ℝ :=
  ⟪s, varProjSmoothGrad A w D2 c eta x y⟫_ℝ /
    (‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 + eta ^ 2 * ‖WithLp.toLp 2 (D2 *ᵥ s.ofLp)‖ ^ 2)
/-- Definitional unfolding of `linearizedStepSize`. -/
theorem linearizedStepSize_def {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x s : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny)) : linearizedStepSize A w D2 c eta x s y =
      ⟪s, varProjSmoothGrad A w D2 c eta x y⟫_ℝ /
        (‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 + eta ^ 2 * ‖WithLp.toLp 2 (D2 *ᵥ s.ofLp)‖ ^ 2) := rfl

/-- Global line-search optimality of `linearizedStepSize` for
`α' ↦ varProjSmooth A w D2 c eta (x - α' • s) y`. -/
theorem isMinOn_linearizedLineSearch_iff {nw nx ny : ℕ} (A : Matrix (Fin nw) (Fin nx) ℝ)
    (w : EuclideanSpace ℝ (Fin nw)) (D2 : Matrix (Fin ny) (Fin nx) ℝ)
    (c : EuclideanSpace ℝ (Fin ny)) (eta : ℝ) (x s : EuclideanSpace ℝ (Fin nx))
    (y : EuclideanSpace ℝ (Fin ny))
    (hden : ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 + eta ^ 2 * ‖WithLp.toLp 2 (D2 *ᵥ s.ofLp)‖ ^ 2 ≠ 0)
    (α : ℝ) : IsMinOn (fun α' : ℝ ↦ varProjSmooth A w D2 c eta (x - α' • s) y) Set.univ α ↔
      α = linearizedStepSize A w D2 c eta x s y := by
  set num : ℝ := ⟪s, varProjSmoothGrad A w D2 c eta x y⟫_ℝ
  set den : ℝ :=
    ‖WithLp.toLp 2 (A *ᵥ s.ofLp)‖ ^ 2 + eta ^ 2 * ‖WithLp.toLp 2 (D2 *ᵥ s.ofLp)‖ ^ 2
  have hden_pos : 0 < den := lt_of_le_of_ne (by positivity) hden.symm
  have hgrad_ip : num = ⟪WithLp.toLp 2 (A *ᵥ x.ofLp) - w, WithLp.toLp 2 (A *ᵥ s.ofLp)⟫_ℝ +
      eta ^ 2 * ⟪WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c, WithLp.toLp 2 (D2 *ᵥ s.ofLp)⟫_ℝ := by
    have h1 := inner_toEuclideanLin_eq_transpose A (WithLp.toLp 2 (A *ᵥ x.ofLp) - w) s
    have h2 := inner_toEuclideanLin_eq_transpose D2 (WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c) s
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply] at h1 h2
    rw [show num = ⟪s, varProjSmoothGrad A w D2 c eta x y⟫_ℝ from rfl, varProjSmoothGrad_def,
      inner_add_right, inner_smul_right, h1, h2, real_inner_comm s, real_inner_comm s]
  have hsub (α' : ℝ) : varProjSmooth A w D2 c eta (x - α' • s) y =
      varProjSmooth A w D2 c eta x y - α' * num + (α' ^ 2 / 2) * den := by
    conv_lhs => rw [varProjSmooth_def,
      show WithLp.toLp 2 (A *ᵥ (x - α' • s).ofLp) - w =
        (WithLp.toLp 2 (A *ᵥ x.ofLp) - w) - α' • WithLp.toLp 2 (A *ᵥ s.ofLp) by
        ext; simp [Matrix.mulVec_sub, Matrix.mulVec_smul]; ring,
      show WithLp.toLp 2 (D2 *ᵥ (x - α' • s).ofLp) - y + c =
        (WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c) - α' • WithLp.toLp 2 (D2 *ᵥ s.ofLp) by
        ext; simp [Matrix.mulVec_sub, Matrix.mulVec_smul]; ring,
      norm_sub_sq_real (WithLp.toLp 2 (A *ᵥ x.ofLp) - w),
      norm_sub_sq_real (WithLp.toLp 2 (D2 *ᵥ x.ofLp) - y + c)]
    simp only [varProjSmooth_def, norm_smul, Real.norm_eq_abs, inner_smul_right, hgrad_ip,
      mul_pow, sq_abs, den]; ring
  have hdiff (α' : ℝ) :
      varProjSmooth A w D2 c eta (x - α' • s) y - varProjSmooth A w D2 c eta (x - α • s) y =
        (den / 2) * ((α' - num / den) ^ 2 - (α - num / den) ^ 2) := by
    rw [hsub α', hsub α]; field_simp; ring
  rw [isMinOn_univ_iff, linearizedStepSize_def]
  change (∀ α' : ℝ,
    varProjSmooth A w D2 c eta (x - α • s) y ≤ varProjSmooth A w D2 c eta (x - α' • s) y) ↔
    α = num / den
  refine ⟨fun hmin ↦ ?_, fun h α' ↦ ?_⟩
  · have hle := hmin (num / den); have hd := hdiff (num / den)
    rw [sub_self, sq, mul_zero, zero_sub] at hd
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  · subst h; have hd := hdiff α'; rw [sub_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hd
    have hnn : 0 ≤ (den / 2) * (α' - num / den) ^ 2 := by positivity
    linarith

/-- Norm-squared denominator form of `eeg_linearizedStepSize_eq`. -/
theorem eeg_linearizedStepSize_eq_norm_sq {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (X S : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    linearizedStepSize (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G)
        (vecEquiv m T C) eta (vecEquiv n T X) (vecEquiv n T S) (vecEquiv m T Y) =
      ⟪vecEquiv n T S, vecEquiv n T (Lᵀ * L * X - Lᵀ * B +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * (C - Y)) +
        lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ))⟫_ℝ /
      (‖L * S‖ ^ 2 + lam ^ 2 * ‖S * temporalDiffMatrix T‖ ^ 2 +
        eta ^ 2 * ‖graphTVMatrix G * S‖ ^ 2) := by
  rw [linearizedStepSize_def, eeg_varProjSmoothGrad_eq_vec]
  have hrhs0 : (eegRhsVec (p := p) (n := n) (T := T) 0) = 0 := by
    ext i; rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [eegRhsVec_def, hi]
  have hF := eegForwardMatrix_sub_eegRhsVec_norm_sq L (0 : Matrix (Fin p) (Fin T) ℝ) lam S
  rw [hrhs0, sub_zero, sub_zero] at hF
  rw [show Lᵀ * (L * X - B) + lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ) +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * (graphTVMatrix G * X - Y + C)) =
      Lᵀ * L * X - Lᵀ * B + eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * (C - Y)) +
        lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ) by
      rw [Matrix.mul_sub, Matrix.mul_assoc,
        show graphTVMatrix G * X - Y + C = graphTVMatrix G * X + (C - Y) by ext; simp; ring,
        Matrix.mul_add, smul_add, Matrix.mul_assoc, Matrix.mul_assoc]; abel,
    hF, eegKronTV_mulVec, (vecEquiv m T).norm_map]

/-- Closed-form matrix expression for `linearizedStepSize` (`mainarxiv.tex:314`). -/
theorem eeg_linearizedStepSize_eq {p n m T : ℕ} (L : Matrix (Fin p) (Fin n) ℝ)
    (B : Matrix (Fin p) (Fin T) ℝ) (G : WeightedEdgeGraph n m) (lam eta : ℝ)
    (X S : Matrix (Fin n) (Fin T) ℝ) (Y C : Matrix (Fin m) (Fin T) ℝ) :
    linearizedStepSize (eegForwardMatrix L lam) (eegRhsVec B) (eegKronTV T G)
        (vecEquiv m T C) eta (vecEquiv n T X) (vecEquiv n T S) (vecEquiv m T Y) =
      ⟪vecEquiv n T S, vecEquiv n T (Lᵀ * L * X - Lᵀ * B +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * (C - Y)) +
        lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ))⟫_ℝ /
      ⟪vecEquiv n T S, vecEquiv n T (Lᵀ * L * S +
        eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * S) +
        lam ^ 2 • (S * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ))⟫_ℝ := by
  rw [eeg_linearizedStepSize_eq_norm_sq]
  have hfl {a : ℕ} (M : Matrix (Fin a) (Fin n) ℝ) :
      ‖M * S‖ ^ 2 = Matrix.trace (Sᵀ * (Mᵀ * M * S)) := by
    rw [← (vecEquiv a T).norm_map, ← real_inner_self_eq_norm_sq, inner_vecEquiv_eq_trace,
      Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hfr : ‖S * temporalDiffMatrix T‖ ^ 2 =
      Matrix.trace (Sᵀ * (S * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ)) := by
    rw [← (vecEquiv n (T - 1)).norm_map, ← real_inner_self_eq_norm_sq, inner_vecEquiv_eq_trace,
      trace_transpose_mul_mul_right (S * temporalDiffMatrix T) S (temporalDiffMatrix T),
      ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hfl L, hfr, hfl (graphTVMatrix G)]
  refine congrArg (⟪vecEquiv n T S, vecEquiv n T (Lᵀ * L * X - Lᵀ * B +
    eta ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
    eta ^ 2 • ((graphTVMatrix G)ᵀ * (C - Y)) +
    lam ^ 2 • (X * temporalDiffMatrix T * (temporalDiffMatrix T)ᵀ))⟫_ℝ / ·) ?_
  rw [inner_vecEquiv_eq_trace, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]; ring

end VariableProjection

/-! ### 4. Benchmark witness and eq. (314) numerator erratum counterexample -/

section BenchmarkAndErratumWitnesses

/-- Positive non-vacuity benchmark witness on a 2-node, 1-edge graph over 2 time steps. -/
theorem vpal_gradient_step_benchmark_witness :
    let G : WeightedEdgeGraph 2 1 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2⟩
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 2 else 0
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 3 else 1
    let Y : Matrix (Fin 1) (Fin 2) ℝ := 0; let C : Matrix (Fin 1) (Fin 2) ℝ := 0
    let x := vecEquiv 2 2 X; let y := vecEquiv 1 2 Y; let c := vecEquiv 1 2 C
    let s := varProjSmoothGrad (eegForwardMatrix L 1) (eegRhsVec B) (eegKronTV 2 G) c 1 x y
    eegVecObj L B G 1 1 x = 10 ∧
      HasGradientAt (varProjProjectedObj (eegForwardMatrix L 1) (eegRhsVec B)
        (eegKronTV 2 G) c 1 1) (varProjSmoothGrad (eegForwardMatrix L 1) (eegRhsVec B)
          (eegKronTV 2 G) c 1 x (varProjSoftThresholdMap (eegKronTV 2 G) c 1 1 x)) x ∧
      IsMinOn (fun α' : ℝ ↦ varProjSmooth (eegForwardMatrix L 1) (eegRhsVec B)
        (eegKronTV 2 G) c 1 (x - α' • s) y) Set.univ
        (linearizedStepSize (eegForwardMatrix L 1) (eegRhsVec B) (eegKronTV 2 G) c 1 x s y) := by
  intro G L B X Y C x y c s
  have hobj : eegVecObj L B G 1 1 x = 10 := by
    rw [eegVecObj_eq_eegElasticNetObj]; exact two_node_benchmark_witness.2
  have hgrad := hasGradientAt_varProjProjectedObj (eegForwardMatrix L 1) (eegRhsVec B)
    (eegKronTV 2 G) c (eta := 1) (mu := 1) (by norm_num) (by norm_num) x
  have hden : ‖WithLp.toLp 2 (eegForwardMatrix L 1 *ᵥ s.ofLp)‖ ^ 2 +
      (1 : ℝ) ^ 2 * ‖WithLp.toLp 2 (eegKronTV 2 G *ᵥ s.ofLp)‖ ^ 2 ≠ 0 := by
    let S := (vecEquiv 2 2).symm s
    have hS : vecEquiv 2 2 S = s := (vecEquiv 2 2).apply_symm_apply s
    have hrhs0 : (eegRhsVec (p := 1) (n := 2) (T := 2) 0) = 0 := by
      ext i; rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [eegRhsVec_def, hi]
    have hF := eegForwardMatrix_sub_eegRhsVec_norm_sq L (0 : Matrix (Fin 1) (Fin 2) ℝ) 1 S
    rw [hrhs0, sub_zero, sub_zero, hS] at hF
    have hSmat : S = Lᵀ * (L * X - B) +
        (1 : ℝ) ^ 2 • (X * temporalDiffMatrix 2 * (temporalDiffMatrix 2)ᵀ) +
        (1 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * (graphTVMatrix G * X - Y + C)) := by
      apply (vecEquiv 2 2).injective; rw [hS]; exact eeg_varProjSmoothGrad_eq_vec L B G 1 1 X Y C
    have hGcol : ∀ k : Fin 1, ∀ i : Fin 2, graphTVMatrix G k i =
        if (i : ℕ) = 0 then (2 : ℝ) else -2 := by
      refine Fin.forall_fin_one.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · have he := graphTVMatrix_mul_apply G (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        rw [Matrix.mul_one] at he; rw [he]; norm_num [G]
      · have he := graphTVMatrix_mul_apply G (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
        rw [Matrix.mul_one] at he; rw [he]; norm_num [G]
    have hLS0 : (L * S) 0 0 = 6 := by
      have ht1 : (L * (Lᵀ * (L * X - B))) 0 0 = 4 := by
        simp [L, X, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      have ht2 : (L * (X * temporalDiffMatrix 2 * (temporalDiffMatrix 2)ᵀ)) 0 0 = 2 := by
        simp [L, X, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          temporalDiffMatrix_apply]; norm_num
      have ht3 : (L * ((graphTVMatrix G)ᵀ * (graphTVMatrix G * X - Y + C))) 0 0 = 0 := by
        rw [show Y = 0 from rfl, show C = 0 from rfl, sub_zero, add_zero, ← Matrix.mul_assoc,
          Matrix.mul_assoc L, two_node_benchmark_witness.1]
        simp [L, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hGcol]
      rw [hSmat, Matrix.mul_add, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        one_pow, one_mul, ht1, ht2, ht3]; norm_num
    have hLS_pos : 0 < ‖L * S‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_two, hLS0]; positivity
    rw [hF]; positivity
  exact ⟨hobj, hgrad, (isMinOn_linearizedLineSearch_iff
    (eegForwardMatrix L 1) (eegRhsVec B) (eegKronTV 2 G) c 1 x s y hden _).mpr rfl⟩

/-- Concrete counterexample to the misprinted numerator term `+ D₂ᵀ D₂ (C_k - Y^{(j)})` in eq.
(314) (`arXiv:2502.20304v1`, Section 3.1, line 314): true minimizer is `8 / 17` vs `4 / 17`. -/
theorem linearizedStepSize_eq314_counterexample :
    let G : WeightedEdgeGraph 2 2 := ⟨fun _ ↦ 0, fun _ ↦ 1, fun i ↦ if i.1 = 0 then 2 else 0⟩
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 1) ℝ := 0; let X : Matrix (Fin 2) (Fin 1) ℝ := 0
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let Y : Matrix (Fin 2) (Fin 1) ℝ := 0
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let x := vecEquiv 2 1 X; let s := vecEquiv 2 1 S
    let y := vecEquiv 2 1 Y; let c := vecEquiv 2 1 C
    let printedNumerator := ⟪s, vecEquiv 2 1 (Lᵀ * L * X - Lᵀ * B +
        (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
        (graphTVMatrix G)ᵀ * graphTVMatrix G * (C - Y) +
        (0 : ℝ) ^ 2 • (X * temporalDiffMatrix 1 * (temporalDiffMatrix 1)ᵀ))⟫_ℝ
    let printedDenominator := ⟪s, vecEquiv 2 1 (Lᵀ * L * S +
        (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * S) +
        (0 : ℝ) ^ 2 • (S * temporalDiffMatrix 1 * (temporalDiffMatrix 1)ᵀ))⟫_ℝ
    linearizedStepSize (eegForwardMatrix L 0) (eegRhsVec B) (eegKronTV 1 G) c 2 x s y = 8 / 17 ∧
      IsMinOn (fun α' : ℝ ↦ varProjSmooth (eegForwardMatrix L 0) (eegRhsVec B)
        (eegKronTV 1 G) c 2 (x - α' • s) y) Set.univ (8 / 17) ∧
      printedNumerator / printedDenominator = 4 / 17 := by
  intro G L B X S Y C x s y c printedNumerator printedDenominator
  have hD₂S : graphTVMatrix G * S = Matrix.of fun i _ ↦ if i.1 = 0 then (2 : ℝ) else 0 := by
    ext i j; rw [graphTVMatrix_mul_apply]; fin_cases i <;> fin_cases j <;> simp [G, S]
  have hCY : C - Y = S := by ext; simp [C, Y, S]
  have hden_val : printedDenominator = 17 := by
    dsimp only [printedDenominator]; rw [inner_vecEquiv_eq_trace, show Sᵀ * (Lᵀ * L * S +
        (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * S) +
        (0 : ℝ) ^ 2 • (S * temporalDiffMatrix 1 * (temporalDiffMatrix 1)ᵀ)) =
        Sᵀ * S + (4 : ℝ) • ((graphTVMatrix G * S)ᵀ * (graphTVMatrix G * S)) by
      simp only [L, Matrix.transpose_one, Matrix.one_mul, zero_pow (by norm_num : 2 ≠ 0),
        zero_smul, add_zero, Matrix.mul_add, Matrix.mul_smul, Matrix.transpose_mul]
      norm_num [Matrix.mul_assoc],
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hD₂S, Matrix.trace, Matrix.trace]
    simp [S, Matrix.mul_apply]; norm_num
  have hstep : linearizedStepSize (eegForwardMatrix L 0) (eegRhsVec B) (eegKronTV 1 G)
      c 2 x s y = 8 / 17 := by
    rw [eeg_linearizedStepSize_eq, show ⟪s, vecEquiv 2 1 (Lᵀ * L * X - Lᵀ * B +
        (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
        (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * (C - Y)) +
        (0 : ℝ) ^ 2 • (X * temporalDiffMatrix 1 * (temporalDiffMatrix 1)ᵀ))⟫_ℝ = 8 by
      rw [inner_vecEquiv_eq_trace, show Lᵀ * L * X - Lᵀ * B +
          (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
          (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * (C - Y)) +
          (0 : ℝ) ^ 2 • (X * temporalDiffMatrix 1 * (temporalDiffMatrix 1)ᵀ) =
          (4 : ℝ) • ((graphTVMatrix G)ᵀ * (C - Y)) by simp [X, B, L]; norm_num,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
        ← Matrix.transpose_mul, hCY, hD₂S, Matrix.trace]
      simp [S, Matrix.mul_apply]; norm_num]
    exact congrArg (8 / ·) hden_val
  have hden_ne : ‖WithLp.toLp 2 (eegForwardMatrix L 0 *ᵥ s.ofLp)‖ ^ 2 +
      (2 : ℝ) ^ 2 * ‖WithLp.toLp 2 (eegKronTV 1 G *ᵥ s.ofLp)‖ ^ 2 ≠ 0 := by
    have hrhs0 : (eegRhsVec (p := 2) (n := 2) (T := 1) 0) = 0 := by
      ext i; rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [eegRhsVec_def, hi]
    have hF := eegForwardMatrix_sub_eegRhsVec_norm_sq L (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 S
    rw [hrhs0, sub_zero, sub_zero, show vecEquiv 2 1 S = s from rfl] at hF
    rw [hF, eegKronTV_mulVec, hD₂S, (vecEquiv 2 1).norm_map]
    simp [L, S, frobenius_norm_sq_eq_sum_sq]; norm_num
  have hprint_num : printedNumerator = 4 := by
    dsimp only [printedNumerator]; rw [inner_vecEquiv_eq_trace, show Sᵀ * (Lᵀ * L * X - Lᵀ * B +
        (2 : ℝ) ^ 2 • ((graphTVMatrix G)ᵀ * graphTVMatrix G * X) +
        (graphTVMatrix G)ᵀ * graphTVMatrix G * (C - Y) +
        (0 : ℝ) ^ 2 • (X * temporalDiffMatrix 1 * (temporalDiffMatrix 1)ᵀ)) =
        (graphTVMatrix G * S)ᵀ * (graphTVMatrix G * (C - Y)) by
      simp [X, B, L, Matrix.transpose_mul, Matrix.mul_assoc], hCY, hD₂S, Matrix.trace]
    simp [Matrix.mul_apply]; norm_num
  refine ⟨hstep, ?_, by rw [hprint_num, hden_val]⟩
  rw [isMinOn_linearizedLineSearch_iff _ _ _ _ _ _ _ _ hden_ne (8 / 17), hstep]

end BenchmarkAndErratumWitnesses

end Papers.arxiv_2502_20304
