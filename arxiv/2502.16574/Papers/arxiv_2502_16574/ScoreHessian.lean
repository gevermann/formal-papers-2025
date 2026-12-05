module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2502_16574.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Score Vector, Block Design Matrices, Hessian, and Bartlett Identities

Formalizes Section 3.1 of Mouhamed Ndoye and Aba Diop, *"Regularized zero-inflated Bernoulli
regression model"* (`arXiv:2502.16574v1`), under standard Lean axioms: design matrices
$\mathbb{X}, \mathbb{Z}, \mathbb{W}$ (`main.tex:180-209`), auxiliary functions
(`main.tex:221-225`), exact score factorization $\nabla l_n = \mathbb{W}S^{\mathrm{exact}}$
(`main.tex:210-253`), exact Hessian factorization
$\nabla^2 l_n = -\mathbb{W}\mathbf{D}^{\mathrm{exact}}\mathbb{W}^T$ (`main.tex:254-271`),
Bartlett's identities (`expectedFisherMatrix`), verbatim formula counterexamples, $n = 1$
indefiniteness, and high-dimensional rank deficiency ($p + q > 2n$).
-/

public section

namespace Papers.arxiv_2502_16574

open scoped BigOperators Matrix

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
private lemma one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 := (one_add_exp_pos u).ne'

private lemma hasDerivAt_dotProduct_update {p : ℕ} (β x : Fin p → ℝ) (r : Fin p) (t : ℝ) :
    HasDerivAt (fun s ↦ (Function.update β r s) ⬝ᵥ x) (x r) t := by
  have hfun : (fun s ↦ (Function.update β r s) ⬝ᵥ x) =
      fun s ↦ s * x r + ∑ i ∈ Finset.univ.erase r, β i * x i := by
    ext s; have hs : ∑ i ∈ Finset.univ.erase r, Function.update β r s i * x i =
        ∑ i ∈ Finset.univ.erase r, β i * x i := Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simpa [dotProduct, hs] using (Finset.add_sum_erase Finset.univ
      (fun i ↦ Function.update β r s i * x i) (Finset.mem_univ r)).symm
  rw [hfun]; simpa using (((hasDerivAt_id t).mul_const (x r)).add_const
    (∑ i ∈ Finset.univ.erase r, β i * x i))

/-! ## Design Matrices $\mathbb{X}$, $\mathbb{Z}$, and $\mathbb{W}$ -/

/-- The $(p \times n)$ susceptible-state covariate design matrix $\mathbb{X}$. -/
def designMatrixX {p q n : ℕ} (s : Fin n → Observation p q) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun j i ↦ (s i).x j
/-- Definitional unfolding of `designMatrixX`. -/
theorem designMatrixX_def {p q n : ℕ} (s : Fin n → Observation p q) :
    designMatrixX s = Matrix.of fun j i ↦ (s i).x j := by rfl
/-- Entry formula for `designMatrixX`. -/
@[simp] theorem designMatrixX_apply {p q n : ℕ} (s : Fin n → Observation p q) (j : Fin p)
    (i : Fin n) : designMatrixX s j i = (s i).x j := by rfl
/-- The $(q \times n)$ zero-inflation covariate design matrix $\mathbb{Z}$. -/
def designMatrixZ {p q n : ℕ} (s : Fin n → Observation p q) : Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun k i ↦ (s i).z k
/-- Definitional unfolding of `designMatrixZ`. -/
theorem designMatrixZ_def {p q n : ℕ} (s : Fin n → Observation p q) :
    designMatrixZ s = Matrix.of fun k i ↦ (s i).z k := by rfl
/-- Entry formula for `designMatrixZ`. -/
@[simp] theorem designMatrixZ_apply {p q n : ℕ} (s : Fin n → Observation p q) (k : Fin q)
    (i : Fin n) : designMatrixZ s k i = (s i).z k := by rfl
/-- Block-diagonal design matrix $\mathbb{W} = \mathrm{diag}(\mathbb{X}, \mathbb{Z})$. -/
def designMatrixW {p q n : ℕ} (s : Fin n → Observation p q) :
    Matrix (Fin p ⊕ Fin q) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (designMatrixX s) 0 0 (designMatrixZ s)
/-- Definitional unfolding of `designMatrixW`. -/
theorem designMatrixW_def {p q n : ℕ} (s : Fin n → Observation p q) :
    designMatrixW s = Matrix.fromBlocks (designMatrixX s) 0 0 (designMatrixZ s) := by rfl
/-- Top-left block entry of `designMatrixW`. -/
@[simp] theorem designMatrixW_apply_inl_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (j : Fin p) (i : Fin n) : designMatrixW s (Sum.inl j) (Sum.inl i) = (s i).x j := by
  rw [designMatrixW_def, Matrix.fromBlocks_apply₁₁, designMatrixX_apply]
/-- Top-right zero block entry of `designMatrixW`. -/
@[simp] theorem designMatrixW_apply_inl_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (j : Fin p) (i : Fin n) : designMatrixW s (Sum.inl j) (Sum.inr i) = 0 := by
  rw [designMatrixW_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
/-- Bottom-left zero block entry of `designMatrixW`. -/
@[simp] theorem designMatrixW_apply_inr_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (k : Fin q) (i : Fin n) : designMatrixW s (Sum.inr k) (Sum.inl i) = 0 := by
  rw [designMatrixW_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
/-- Bottom-right block entry of `designMatrixW`. -/
@[simp] theorem designMatrixW_apply_inr_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (k : Fin q) (i : Fin n) : designMatrixW s (Sum.inr k) (Sum.inr i) = (s i).z k := by
  rw [designMatrixW_def, Matrix.fromBlocks_apply₂₂, designMatrixZ_apply]
/-- Column-sum decomposition $\mathbb{W} v = \sum_{j=1}^{2n} v_j \mathbb{W}_{\bullet j}$. -/
theorem designMatrixW_mulVec_eq_sum_col {p q n : ℕ} (s : Fin n → Observation p q)
    (v : Fin n ⊕ Fin n → ℝ) :
    designMatrixW s *ᵥ v = ∑ j : Fin n ⊕ Fin n, v j • fun r ↦ designMatrixW s r j := by
  ext r; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
/-- Intercept row property of $\mathbb{X}$ when the first covariate equals $1$. -/
theorem designMatrixX_row_zero {p q n : ℕ} (s : Fin n → Observation p q) (hp : 0 < p)
    (hx1 : ∀ i : Fin n, (s i).x ⟨0, hp⟩ = 1) (i : Fin n) : designMatrixX s ⟨0, hp⟩ i = 1 := by
  rw [designMatrixX_apply, hx1 i]
/-- Intercept row property of $\mathbb{Z}$ when the first zero-inflation covariate equals $1$. -/
theorem designMatrixZ_row_zero {p q n : ℕ} (s : Fin n → Observation p q) (hq : 0 < q)
    (hz1 : ∀ i : Fin n, (s i).z ⟨0, hq⟩ = 1) (i : Fin n) : designMatrixZ s ⟨0, hq⟩ i = 1 := by
  rw [designMatrixZ_apply, hz1 i]
/-- Top-left block action of $\mathbb{W}^T$ yields $\beta' X_i$. -/
@[simp] theorem designMatrixW_transpose_mulVec_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (i : Fin n) :
    ((designMatrixW s)ᵀ *ᵥ Sum.elim β γ) (Sum.inl i) = β ⬝ᵥ (s i).x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, designMatrixW_apply_inl_inl, designMatrixW_apply_inr_inl,
    zero_mul, Finset.sum_const_zero, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
/-- Bottom-right block action of $\mathbb{W}^T$ yields $\gamma' Z_i$. -/
@[simp] theorem designMatrixW_transpose_mulVec_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (i : Fin n) :
    ((designMatrixW s)ᵀ *ᵥ Sum.elim β γ) (Sum.inr i) = γ ⬝ᵥ (s i).z := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, designMatrixW_apply_inl_inr, designMatrixW_apply_inr_inr,
    zero_mul, Finset.sum_const_zero, zero_add]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-! ## Auxiliary Functions -/

/-- Auxiliary function $f(u, v) = 1 + e^u + e^v$. -/
noncomputable def auxF (u v : ℝ) : ℝ := 1 + Real.exp u + Real.exp v
/-- Auxiliary function $g(u, v) = e^u + e^v$. -/
noncomputable def auxG (u v : ℝ) : ℝ := Real.exp u + Real.exp v
/-- Auxiliary function $h(u, v) = e^v / ((1 + e^u) g(u, v))$. -/
noncomputable def auxH (u v : ℝ) : ℝ := Real.exp v / ((1 + Real.exp u) * auxG u v)
/-- Auxiliary function $k(u, v) = 1 + g(u, v) h(u, v)$. -/
noncomputable def auxK (u v : ℝ) : ℝ := 1 + auxG u v * auxH u v
/-- Zero-response denominator $M(u, v) = 1 + e^v (1 + e^u)$. -/
noncomputable def auxM (u v : ℝ) : ℝ := 1 + Real.exp v * (1 + Real.exp u)
/-- Verbatim auxiliary expression $Q(u, v) = 1 + e^u - f(u, v) - e^u$. -/
noncomputable def verbatimAuxQ (u v : ℝ) : ℝ := 1 + Real.exp u - auxF u v - Real.exp u
/-- Definitional unfolding of `auxF`. -/
theorem auxF_def (u v : ℝ) : auxF u v = 1 + Real.exp u + Real.exp v := by rfl
/-- Definitional unfolding of `auxG`. -/
theorem auxG_def (u v : ℝ) : auxG u v = Real.exp u + Real.exp v := by rfl
/-- Definitional unfolding of `auxH`. -/
theorem auxH_def (u v : ℝ) : auxH u v = Real.exp v / ((1 + Real.exp u) * auxG u v) := by rfl
/-- Definitional unfolding of `auxK`. -/
theorem auxK_def (u v : ℝ) : auxK u v = 1 + auxG u v * auxH u v := by rfl
/-- Definitional unfolding of `auxM`. -/
theorem auxM_def (u v : ℝ) : auxM u v = 1 + Real.exp v * (1 + Real.exp u) := by rfl
/-- Definitional unfolding of `verbatimAuxQ`. -/
theorem verbatimAuxQ_def (u v : ℝ) :
    verbatimAuxQ u v = 1 + Real.exp u - auxF u v - Real.exp u := by rfl
/-- Strict positivity $0 < f(u, v)$. -/
theorem auxF_pos (u v : ℝ) : 0 < auxF u v := by
  rw [auxF_def]; linarith [Real.exp_pos u, Real.exp_pos v]
/-- Strict positivity $0 < g(u, v)$. -/
theorem auxG_pos (u v : ℝ) : 0 < auxG u v := add_pos (Real.exp_pos u) (Real.exp_pos v)
/-- Strict positivity $0 < h(u, v)$. -/
theorem auxH_pos (u v : ℝ) : 0 < auxH u v :=
  div_pos (Real.exp_pos v) (mul_pos (one_add_exp_pos u) (auxG_pos u v))
/-- Strict positivity $0 < k(u, v)$. -/
theorem auxK_pos (u v : ℝ) : 0 < auxK u v := by
  rw [auxK_def]; linarith [mul_pos (auxG_pos u v) (auxH_pos u v)]
/-- Strict positivity $0 < M(u, v)$. -/
theorem auxM_pos (u v : ℝ) : 0 < auxM u v := by
  rw [auxM_def]; linarith [mul_pos (Real.exp_pos v) (one_add_exp_pos u)]
private lemma auxM_ne_zero (u v : ℝ) : auxM u v ≠ 0 := (auxM_pos u v).ne'
/-- Simplification $k(u, v) = 1 + e^v / (1 + e^u)$. -/
theorem auxK_eq (u v : ℝ) : auxK u v = 1 + Real.exp v / (1 + Real.exp u) := by
  rw [auxK_def, auxH_def]; field_simp [(auxG_pos u v).ne', one_add_exp_ne_zero u]
/-- Simplification $k(u, v) = f(u, v) / (1 + e^u)$. -/
theorem auxK_eq_div (u v : ℝ) : auxK u v = auxF u v / (1 + Real.exp u) := by
  rw [auxK_eq, auxF_def]; field_simp [one_add_exp_ne_zero u]
/-- Algebraic identity $Q(u, v) = -g(u, v)$. -/
theorem verbatimAuxQ_eq (u v : ℝ) : verbatimAuxQ u v = -auxG u v := by
  rw [verbatimAuxQ_def, auxF_def, auxG_def]; ring
/-- Key link $e^v + (1 + e^u)^{-1} = M(u, v) / (1 + e^u)$. -/
theorem exp_add_inv_one_add_exp_eq_auxM_div (u v : ℝ) :
    Real.exp v + (1 + Real.exp u)⁻¹ = auxM u v / (1 + Real.exp u) := by
  rw [auxM_def]; field_simp [one_add_exp_ne_zero u]; ring
/-- Expresses $\mathbb{P}(Y = 0)$ at logit parameters $(u, v)$ via $M(u, v)$. -/
theorem ziberPmfVal_sigmoid_zero (u v : ℝ) : ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 =
    auxM u v / ((1 + Real.exp u) * (1 + Real.exp v)) := by
  rw [ziberPmfVal_zero, sigmoid_eq_exp_div, sigmoid_eq_exp_div, auxM_def]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v]; ring
/-- Expresses $\mathbb{P}(Y = 1)$ at logit parameters $(u, v)$. -/
theorem ziberPmfVal_sigmoid_one (u v : ℝ) : ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 =
    Real.exp u / ((1 + Real.exp u) * (1 + Real.exp v)) := by
  rw [ziberPmfVal_one, sigmoid_eq_exp_div, sigmoid_eq_exp_div]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v]; ring
private noncomputable def obsLogLikScalar (y u v : ℝ) : ℝ :=
  zeroInd y * Real.log (Real.exp v + (1 + Real.exp u)⁻¹) -
    Real.log (1 + Real.exp v) + (1 - zeroInd y) * (y * u - Real.log (1 + Real.exp u))
private lemma obsLogLikScalar_eq_log_auxM (y u v : ℝ) : obsLogLikScalar y u v =
    zeroInd y * Real.log (auxM u v) - Real.log (1 + Real.exp u) -
      Real.log (1 + Real.exp v) + (1 - zeroInd y) * y * u := by
  rw [obsLogLikScalar, exp_add_inv_one_add_exp_eq_auxM_div,
    Real.log_div (auxM_ne_zero u v) (one_add_exp_ne_zero u)]; ring

/-! ## Exact Score Vector, Factorization, and Bartlett First Identity -/

/-- Exact scalar score with respect to $u = \beta' X_i$. -/
noncomputable def obsScoreBetaScalar (y u v : ℝ) : ℝ :=
  zeroInd y * (-Real.exp u / ((1 + Real.exp u) * auxM u v)) +
    (1 - zeroInd y) * (y - Real.sigmoid u)
/-- Exact scalar score with respect to $v = \gamma' Z_i$. -/
noncomputable def obsScoreGammaScalar (y u v : ℝ) : ℝ :=
  zeroInd y * (Real.exp v * (1 + Real.exp u) / auxM u v) - Real.sigmoid v
/-- Definitional unfolding of `obsScoreBetaScalar`. -/
theorem obsScoreBetaScalar_def (y u v : ℝ) : obsScoreBetaScalar y u v =
    zeroInd y * (-Real.exp u / ((1 + Real.exp u) * auxM u v)) +
      (1 - zeroInd y) * (y - Real.sigmoid u) := by rfl
/-- Definitional unfolding of `obsScoreGammaScalar`. -/
theorem obsScoreGammaScalar_def (y u v : ℝ) : obsScoreGammaScalar y u v =
    zeroInd y * (Real.exp v * (1 + Real.exp u) / auxM u v) - Real.sigmoid v := by rfl
private lemma obsScoreBetaScalar_eq (y u v : ℝ) : obsScoreBetaScalar y u v =
    zeroInd y * (Real.exp (u + v) / auxM u v) - Real.sigmoid u + (1 - zeroInd y) * y := by
  rw [obsScoreBetaScalar_def, sigmoid_eq_exp_div, auxM_def, Real.exp_add]
  have hm : 1 + Real.exp v * (1 + Real.exp u) ≠ 0 := by rw [← auxM_def]; exact auxM_ne_zero u v
  field_simp [one_add_exp_ne_zero u, hm]; ring
private lemma obsScoreGammaScalar_eq (y u v : ℝ) :
    obsScoreGammaScalar y u v = zeroInd y * (1 - (auxM u v)⁻¹) - Real.sigmoid v := by
  rw [obsScoreGammaScalar_def, auxM_def]
  have hm : 1 + Real.exp v * (1 + Real.exp u) ≠ 0 := by rw [← auxM_def]; exact auxM_ne_zero u v
  field_simp [hm]; ring
/-- Value of `obsScoreBetaScalar` at $y = 0$. -/
@[simp] theorem obsScoreBetaScalar_zero (u v : ℝ) :
    obsScoreBetaScalar 0 u v = -Real.exp u / ((1 + Real.exp u) * auxM u v) := by
  simp [obsScoreBetaScalar_def]
/-- Value of `obsScoreBetaScalar` at $y = 1$. -/
@[simp] theorem obsScoreBetaScalar_one (u v : ℝ) :
    obsScoreBetaScalar 1 u v = 1 - Real.sigmoid u := by simp [obsScoreBetaScalar_def]
/-- Value of `obsScoreGammaScalar` at $y = 0$. -/
@[simp] theorem obsScoreGammaScalar_zero (u v : ℝ) :
    obsScoreGammaScalar 0 u v = Real.exp (u + v) / ((1 + Real.exp v) * auxM u v) := by
  simp only [obsScoreGammaScalar_def, zeroInd_zero, one_mul, sigmoid_eq_exp_div, auxM_def,
    Real.exp_add]
  have hm : 1 + Real.exp v * (1 + Real.exp u) ≠ 0 := by rw [← auxM_def]; exact auxM_ne_zero u v
  field_simp [one_add_exp_ne_zero v, hm]; ring
/-- Value of `obsScoreGammaScalar` at $y = 1$. -/
@[simp] theorem obsScoreGammaScalar_one (u v : ℝ) :
    obsScoreGammaScalar 1 u v = -Real.sigmoid v := by simp [obsScoreGammaScalar_def]

private lemma hasDerivAt_auxM_u (u v : ℝ) :
    HasDerivAt (fun s ↦ auxM s v) (Real.exp (u + v)) u := by
  rw [show (fun s ↦ auxM s v) = fun s ↦ 1 + Real.exp v * (1 + Real.exp s) from rfl]
  simpa [Real.exp_add, mul_comm, mul_assoc] using
    (((Real.hasDerivAt_exp u).const_add 1).const_mul (Real.exp v)).const_add 1
private lemma hasDerivAt_auxM_v (u v : ℝ) :
    HasDerivAt (fun t ↦ auxM u t) (Real.exp v * (1 + Real.exp u)) v := by
  rw [show (fun t ↦ auxM u t) = fun t ↦ 1 + Real.exp t * (1 + Real.exp u) from rfl]
  simpa using (((Real.hasDerivAt_exp v).mul_const (1 + Real.exp u)).const_add 1)
private lemma hasDerivAt_obsLogLikScalar_u (y u v : ℝ) :
    HasDerivAt (fun s ↦ obsLogLikScalar y s v) (obsScoreBetaScalar y u v) u := by
  rw [show (fun s ↦ obsLogLikScalar y s v) = fun s ↦ zeroInd y * Real.log (auxM s v) -
      Real.log (1 + Real.exp s) - Real.log (1 + Real.exp v) + (1 - zeroInd y) * y * s from
    funext fun s ↦ obsLogLikScalar_eq_log_auxM y s v, obsScoreBetaScalar_eq]
  convert ((((hasDerivAt_auxM_u u v).log (auxM_ne_zero u v)).const_mul (zeroInd y)).sub
      (((Real.hasDerivAt_exp u).const_add 1).log (one_add_exp_ne_zero u))
    |>.sub (hasDerivAt_const u (Real.log (1 + Real.exp v)))).add
    ((hasDerivAt_id u).const_mul ((1 - zeroInd y) * y)) using 1
  · ext s; simp
  · simp [sigmoid_eq_exp_div]
private lemma hasDerivAt_obsLogLikScalar_v (y u v : ℝ) :
    HasDerivAt (fun t ↦ obsLogLikScalar y u t) (obsScoreGammaScalar y u v) v := by
  rw [show (fun t ↦ obsLogLikScalar y u t) = fun t ↦ zeroInd y * Real.log (auxM u t) -
      Real.log (1 + Real.exp u) - Real.log (1 + Real.exp t) + (1 - zeroInd y) * y * u from
    funext fun t ↦ obsLogLikScalar_eq_log_auxM y u t, obsScoreGammaScalar_def]
  convert ((((hasDerivAt_auxM_v u v).log (auxM_ne_zero u v)).const_mul (zeroInd y)).sub
      (hasDerivAt_const v (Real.log (1 + Real.exp u)))
    |>.sub (((Real.hasDerivAt_exp v).const_add 1).log (one_add_exp_ne_zero v))).add
    (hasDerivAt_const v ((1 - zeroInd y) * y * u)) using 1
  simp only [sigmoid_eq_exp_div, sub_zero, add_zero]

/-- Partial derivative of `obsLogLikelihood` with respect to $\beta_r$. -/
theorem hasDerivAt_obsLogLikelihood_beta {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (r : Fin p) :
    HasDerivAt (fun t ↦ obsLogLikelihood (Function.update β r t) γ obs)
      (obsScoreBetaScalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) * obs.x r) (β r) := by
  rw [show (fun t ↦ obsLogLikelihood (Function.update β r t) γ obs) =
      (fun u ↦ obsLogLikScalar obs.y u (γ ⬝ᵥ obs.z)) ∘ (fun t ↦ Function.update β r t ⬝ᵥ obs.x)
    from funext fun t ↦ obsLogLikelihood_def _ γ obs]
  exact (hasDerivAt_obsLogLikScalar_u obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z)).comp_of_eq (β r)
    (hasDerivAt_dotProduct_update β obs.x r (β r)) (by simp [Function.update_eq_self])
/-- Partial derivative of `obsLogLikelihood` with respect to $\gamma_s$. -/
theorem hasDerivAt_obsLogLikelihood_gamma {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (obs : Observation p q) (s : Fin q) :
    HasDerivAt (fun t ↦ obsLogLikelihood β (Function.update γ s t) obs)
      (obsScoreGammaScalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) * obs.z s) (γ s) := by
  rw [show (fun t ↦ obsLogLikelihood β (Function.update γ s t) obs) =
      (fun v ↦ obsLogLikScalar obs.y (β ⬝ᵥ obs.x) v) ∘ (fun t ↦ Function.update γ s t ⬝ᵥ obs.z)
    from funext fun t ↦ obsLogLikelihood_def β _ obs]
  exact (hasDerivAt_obsLogLikScalar_v obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z)).comp_of_eq (γ s)
    (hasDerivAt_dotProduct_update γ obs.z s (γ s)) (by simp [Function.update_eq_self])

/-- The $2n$-dimensional exact score vector $S^{\mathrm{exact}}(\theta)$. -/
noncomputable def exactScoreVec {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ obsScoreBetaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
    (fun i ↦ obsScoreGammaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
/-- Definitional unfolding of `exactScoreVec`. -/
theorem exactScoreVec_def {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : exactScoreVec s β γ = Sum.elim
      (fun i ↦ obsScoreBetaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (fun i ↦ obsScoreGammaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z)) := by rfl
/-- Top-half coordinate of `exactScoreVec`. -/
@[simp] theorem exactScoreVec_apply_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (i : Fin n) : exactScoreVec s β γ (Sum.inl i) =
      obsScoreBetaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) := by rfl
/-- Bottom-half coordinate of `exactScoreVec`. -/
@[simp] theorem exactScoreVec_apply_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (i : Fin n) : exactScoreVec s β γ (Sum.inr i) =
      obsScoreGammaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) := by rfl

private lemma mulVec_W_exactScore_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin p) :
    (designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inl r) = ∑ i : Fin n,
      obsScoreBetaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (s i).x r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, designMatrixW_apply_inl_inl,
    designMatrixW_apply_inl_inr, zero_mul, Finset.sum_const_zero, add_zero,
    exactScoreVec_apply_inl]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
private lemma mulVec_W_exactScore_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (k : Fin q) :
    (designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inr k) = ∑ i : Fin n,
      obsScoreGammaScalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (s i).z k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, designMatrixW_apply_inr_inl,
    designMatrixW_apply_inr_inr, zero_mul, Finset.sum_const_zero, zero_add,
    exactScoreVec_apply_inr]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact score factorization
$\partial l_n / \partial \beta_r = (\mathbb{W} S^{\mathrm{exact}})_r$. -/
theorem hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec {p q n : ℕ}
    (s : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin p) :
    HasDerivAt (fun t ↦ logLikelihood s (Function.update β r t) γ)
      ((designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inl r)) (β r) := by
  rw [show (fun t ↦ logLikelihood s (Function.update β r t) γ) =
      ∑ i : Fin n, fun t ↦ obsLogLikelihood (Function.update β r t) γ (s i) from by
    ext t; simp [logLikelihood_def], mulVec_W_exactScore_inl]
  exact HasDerivAt.sum fun i _ ↦ hasDerivAt_obsLogLikelihood_beta β γ (s i) r
/-- Exact score factorization
$\partial l_n / \partial \gamma_k = (\mathbb{W} S^{\mathrm{exact}})_{p+k}$. -/
theorem hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec {p q n : ℕ}
    (s : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ) (k : Fin q) :
    HasDerivAt (fun t ↦ logLikelihood s β (Function.update γ k t))
      ((designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inr k)) (γ k) := by
  rw [show (fun t ↦ logLikelihood s β (Function.update γ k t)) =
      ∑ i : Fin n, fun t ↦ obsLogLikelihood β (Function.update γ k t) (s i) from by
    ext t; simp [logLikelihood_def], mulVec_W_exactScore_inr]
  exact HasDerivAt.sum fun i _ ↦ hasDerivAt_obsLogLikelihood_gamma β γ (s i) k
/-- Partial derivative $\partial l_n / \partial \beta_r = (\mathbb{W} S^{\mathrm{exact}})_r$. -/
theorem deriv_logLikelihood_beta_eq_designMatrixW_mulVec {p q n : ℕ}
    (s : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin p) :
    deriv (fun t ↦ logLikelihood s (Function.update β r t) γ) (β r) =
      (designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inl r) :=
  (hasDerivAt_logLikelihood_beta_eq_designMatrixW_mulVec s β γ r).deriv
/-- Partial derivative
$\partial l_n / \partial \gamma_k = (\mathbb{W} S^{\mathrm{exact}})_{p+k}$. -/
theorem deriv_logLikelihood_gamma_eq_designMatrixW_mulVec {p q n : ℕ}
    (s : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ) (k : Fin q) :
    deriv (fun t ↦ logLikelihood s β (Function.update γ k t)) (γ k) =
      (designMatrixW s *ᵥ exactScoreVec s β γ) (Sum.inr k) :=
  (hasDerivAt_logLikelihood_gamma_eq_designMatrixW_mulVec s β γ k).deriv

/-- Bartlett's first identity for the $\beta$-score scalar at `(u, v)`. -/
theorem expected_obsScoreBetaScalar_eq_zero (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * obsScoreBetaScalar 0 u v +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * obsScoreBetaScalar 1 u v = 0 := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, obsScoreBetaScalar_zero,
    obsScoreBetaScalar_one, sigmoid_eq_exp_div]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]; ring
/-- Bartlett's first identity for the $\gamma$-score scalar at `(u, v)`. -/
theorem expected_obsScoreGammaScalar_eq_zero (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * obsScoreGammaScalar 0 u v +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * obsScoreGammaScalar 1 u v = 0 := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, obsScoreGammaScalar_zero,
    obsScoreGammaScalar_one, sigmoid_eq_exp_div, Real.exp_add]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]; ring
private lemma integral_ziberPMF_eq_sum (u v : ℝ) (f : ℝ → ℝ) :
    ∫ b, f (boolToReal b) ∂(ziberPMF (Real.sigmoid u) (Real.sigmoid v)
      (Real.sigmoid_nonneg u) (Real.sigmoid_le_one u)
      (Real.sigmoid_nonneg v) (Real.sigmoid_le_one v)).toMeasure =
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * f 0 +
        ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * f 1 := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [ziberPMF_apply_true, ziberPMF_apply_false, boolToReal_true, boolToReal_false,
    smul_eq_mul, ENNReal.toReal_ofReal (ziberPmfVal_one_nonneg (Real.sigmoid_nonneg u)
      (Real.sigmoid_le_one v)), ENNReal.toReal_ofReal (ziberPmfVal_zero_nonneg
      (Real.sigmoid_le_one u) (Real.sigmoid_nonneg v) (Real.sigmoid_le_one v)), add_comm]
/-- Bochner expectation of `obsScoreBetaScalar` under `ziberPMF` equals $0$. -/
theorem integral_obsScoreBetaScalar_ziberPMF_eq_zero (u v : ℝ) :
    ∫ b, obsScoreBetaScalar (boolToReal b) u v ∂(ziberPMF (Real.sigmoid u) (Real.sigmoid v)
      (Real.sigmoid_nonneg u) (Real.sigmoid_le_one u)
      (Real.sigmoid_nonneg v) (Real.sigmoid_le_one v)).toMeasure = 0 :=
  (integral_ziberPMF_eq_sum u v (fun y ↦ obsScoreBetaScalar y u v)).trans
    (expected_obsScoreBetaScalar_eq_zero u v)
/-- Bochner expectation of `obsScoreGammaScalar` under `ziberPMF` equals $0$. -/
theorem integral_obsScoreGammaScalar_ziberPMF_eq_zero (u v : ℝ) :
    ∫ b, obsScoreGammaScalar (boolToReal b) u v ∂(ziberPMF (Real.sigmoid u) (Real.sigmoid v)
      (Real.sigmoid_nonneg u) (Real.sigmoid_le_one u)
      (Real.sigmoid_nonneg v) (Real.sigmoid_le_one v)).toMeasure = 0 :=
  (integral_ziberPMF_eq_sum u v (fun y ↦ obsScoreGammaScalar y u v)).trans
    (expected_obsScoreGammaScalar_eq_zero u v)

/-- Verbatim scalar $\beta$-score expression written in the paper (with zero penalty term). -/
noncomputable def verbatimScoreBetaScalar (y u v z : ℝ) : ℝ :=
  -zeroInd y * (Real.exp u * verbatimAuxQ u v / ((1 + Real.exp u) * auxG u v * auxK u v)) +
    z * (Real.exp u / auxF u v + 1) - Real.exp u / auxF u v +
    Real.exp u * verbatimAuxQ u v / ((1 + Real.exp u) * auxG u v)
/-- Definitional unfolding of `verbatimScoreBetaScalar`. -/
theorem verbatimScoreBetaScalar_def (y u v z : ℝ) : verbatimScoreBetaScalar y u v z =
    -zeroInd y * (Real.exp u * verbatimAuxQ u v / ((1 + Real.exp u) * auxG u v * auxK u v)) +
      z * (Real.exp u / auxF u v + 1) - Real.exp u / auxF u v +
      Real.exp u * verbatimAuxQ u v / ((1 + Real.exp u) * auxG u v) := by rfl
/-- Verbatim scalar $\beta$-score ($5/6$) disagrees with $\partial l_1 / \partial \beta_1 = -1/6$
on a valid observation satisfying $X_{11} = Z_{11} = 1$. -/
theorem verbatim_score_ne_deriv_counterexample :
    let obs : Observation 1 1 := ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩
    let β : Fin 1 → ℝ := fun _ ↦ 0; let γ : Fin 1 → ℝ := fun _ ↦ 0
    verbatimScoreBetaScalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) (obs.z 0) = 5 / 6 ∧
      deriv (fun t ↦ obsLogLikelihood (Function.update β 0 t) γ obs) (β 0) = -1 / 6 ∧
      verbatimScoreBetaScalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) (obs.z 0) ≠
        deriv (fun t ↦ obsLogLikelihood (Function.update β 0 t) γ obs) (β 0) := by
  dsimp only
  have hv : verbatimScoreBetaScalar 0 ((fun _ : Fin 1 ↦ (0 : ℝ)) ⬝ᵥ fun _ ↦ 1)
      ((fun _ : Fin 1 ↦ (0 : ℝ)) ⬝ᵥ fun _ ↦ 1) 1 = 5 / 6 := by
    simp [verbatimScoreBetaScalar_def, verbatimAuxQ_def, auxF_def, auxG_def, auxH_def, auxK_def]
    norm_num
  have hd : deriv (fun t ↦ obsLogLikelihood (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t)
      (fun _ : Fin 1 ↦ (0 : ℝ)) ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩) 0 = -1 / 6 := by
    have h := (hasDerivAt_obsLogLikelihood_beta (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (0 : ℝ)) ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩ 0).deriv
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sigmoid_zero, obsScoreBetaScalar_def, zeroInd_zero, auxM_def,
      Real.exp_zero, mul_one] at h
    linarith
  exact ⟨hv, hd, by rw [hv, hd]; norm_num⟩

/-- Verbatim scalar $\gamma$-score expression written in the paper (`main.tex:219`, with zero
penalty term). -/
noncomputable def verbatimScoreGammaScalar (y u v z : ℝ) : ℝ :=
  -zeroInd y * ((Real.exp u + Real.exp v) / (auxG u v * auxK u v)) +
    z * (Real.exp v / auxF u v - 1) - Real.exp v / auxF u v +
    (Real.exp u + Real.exp v) / auxG u v
/-- Definitional unfolding of `verbatimScoreGammaScalar`. -/
theorem verbatimScoreGammaScalar_def (y u v z : ℝ) : verbatimScoreGammaScalar y u v z =
    -zeroInd y * ((Real.exp u + Real.exp v) / (auxG u v * auxK u v)) +
      z * (Real.exp v / auxF u v - 1) - Real.exp v / auxF u v +
      (Real.exp u + Real.exp v) / auxG u v := by rfl
/-- Verbatim scalar $\gamma$-score (`-2/3`) disagrees with $\partial l_1 / \partial \gamma_1 = 1/6$
on a valid observation satisfying $X_{11} = Z_{11} = 1$. -/
theorem verbatim_gamma_score_ne_deriv_counterexample :
    let obs : Observation 1 1 := ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩
    let β : Fin 1 → ℝ := fun _ ↦ 0; let γ : Fin 1 → ℝ := fun _ ↦ 0
    verbatimScoreGammaScalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) (obs.z 0) = -2 / 3 ∧
      deriv (fun t ↦ obsLogLikelihood β (Function.update γ 0 t) obs) (γ 0) = 1 / 6 ∧
      verbatimScoreGammaScalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) (obs.z 0) ≠
        deriv (fun t ↦ obsLogLikelihood β (Function.update γ 0 t) obs) (γ 0) := by
  dsimp only
  have hv : verbatimScoreGammaScalar 0 ((fun _ : Fin 1 ↦ (0 : ℝ)) ⬝ᵥ fun _ ↦ 1)
      ((fun _ : Fin 1 ↦ (0 : ℝ)) ⬝ᵥ fun _ ↦ 1) 1 = -2 / 3 := by
    simp [verbatimScoreGammaScalar_def, auxF_def, auxG_def, auxH_def, auxK_def]
    norm_num
  have hd : deriv (fun t ↦ obsLogLikelihood (fun _ : Fin 1 ↦ (0 : ℝ))
      (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩) 0 = 1 / 6 := by
    have h := (hasDerivAt_obsLogLikelihood_gamma (fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ : Fin 1 ↦ (0 : ℝ)) ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩ 0).deriv
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sigmoid_zero, obsScoreGammaScalar_def, zeroInd_zero, auxM_def,
      Real.exp_zero, mul_one] at h
    linarith
  exact ⟨hv, hd, by rw [hv, hd]; norm_num⟩

/-! ## Exact Hessian, Factorization, and Second Partial Derivatives -/

/-- Exact $(1, 1)$-weight $D_{1,ii}^{\mathrm{exact}} = -\partial^2 l_i / \partial u_i^2$. -/
noncomputable def exactD1Scalar (y u v : ℝ) : ℝ :=
  Real.sigmoid u * (1 - Real.sigmoid u) -
    zeroInd y * (Real.exp (u + v) * (1 + Real.exp v) / auxM u v ^ 2)
/-- Exact $(2, 2)$-weight $D_{2,ii}^{\mathrm{exact}} = -\partial^2 l_i / \partial v_i^2$. -/
noncomputable def exactD2Scalar (y u v : ℝ) : ℝ :=
  Real.sigmoid v * (1 - Real.sigmoid v) -
    zeroInd y * (Real.exp v * (1 + Real.exp u) / auxM u v ^ 2)
/-- Exact off-diagonal weight
$D_{0,ii}^{\mathrm{exact}} = -\partial^2 l_i / (\partial u_i \partial v_i)$. -/
noncomputable def exactD0Scalar (y u v : ℝ) : ℝ := -zeroInd y * (Real.exp (u + v) / auxM u v ^ 2)
/-- Definitional unfolding of `exactD1Scalar`. -/
theorem exactD1Scalar_def (y u v : ℝ) : exactD1Scalar y u v =
    Real.sigmoid u * (1 - Real.sigmoid u) -
      zeroInd y * (Real.exp (u + v) * (1 + Real.exp v) / auxM u v ^ 2) := by rfl
/-- Definitional unfolding of `exactD2Scalar`. -/
theorem exactD2Scalar_def (y u v : ℝ) : exactD2Scalar y u v =
    Real.sigmoid v * (1 - Real.sigmoid v) -
      zeroInd y * (Real.exp v * (1 + Real.exp u) / auxM u v ^ 2) := by rfl
/-- Definitional unfolding of `exactD0Scalar`. -/
theorem exactD0Scalar_def (y u v : ℝ) :
    exactD0Scalar y u v = -zeroInd y * (Real.exp (u + v) / auxM u v ^ 2) := by rfl

/-- Exact derivative of `obsScoreBetaScalar` with respect to $u$. -/
theorem hasDerivAt_obsScoreBetaScalar_u (y u v : ℝ) :
    HasDerivAt (fun s ↦ obsScoreBetaScalar y s v) (-exactD1Scalar y u v) u := by
  rw [show (fun s ↦ obsScoreBetaScalar y s v) = fun s ↦ zeroInd y * (Real.exp (s + v) /
      auxM s v) - Real.sigmoid s + (1 - zeroInd y) * y from funext fun s ↦
    obsScoreBetaScalar_eq y s v, exactD1Scalar_def]
  have hnum : HasDerivAt (fun s ↦ Real.exp (s + v)) (Real.exp (u + v)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (u + v)).comp u
      ((hasDerivAt_id u).add_const v)
  convert ((hnum.div (hasDerivAt_auxM_u u v) (auxM_ne_zero u v)).const_mul (zeroInd y)
    |>.sub (Real.hasDerivAt_sigmoid u)).add (hasDerivAt_const u ((1 - zeroInd y) * y)) using 1
  rw [show Real.exp (u + v) * auxM u v - Real.exp (u + v) * Real.exp (u + v) =
    Real.exp (u + v) * (1 + Real.exp v) from by rw [auxM_def, Real.exp_add]; ring]; ring
/-- Exact mixed derivative of `obsScoreBetaScalar` with respect to $v$. -/
theorem hasDerivAt_obsScoreBetaScalar_v (y u v : ℝ) :
    HasDerivAt (fun t ↦ obsScoreBetaScalar y u t) (-exactD0Scalar y u v) v := by
  rw [show (fun t ↦ obsScoreBetaScalar y u t) = fun t ↦ zeroInd y * (Real.exp (u + t) /
      auxM u t) - Real.sigmoid u + (1 - zeroInd y) * y from funext fun t ↦
    obsScoreBetaScalar_eq y u t, exactD0Scalar_def]
  have hnum : HasDerivAt (fun t ↦ Real.exp (u + t)) (Real.exp (u + v)) v := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (u + v)).comp v
      ((hasDerivAt_id v).const_add u)
  convert ((hnum.div (hasDerivAt_auxM_v u v) (auxM_ne_zero u v)).const_mul (zeroInd y)
    |>.sub (hasDerivAt_const v (Real.sigmoid u))).add
    (hasDerivAt_const v ((1 - zeroInd y) * y)) using 1
  rw [show Real.exp (u + v) * auxM u v - Real.exp (u + v) * (Real.exp v * (1 + Real.exp u)) =
    Real.exp (u + v) from by rw [auxM_def]; ring]; ring
/-- Exact mixed derivative of `obsScoreGammaScalar` with respect to $u$. -/
theorem hasDerivAt_obsScoreGammaScalar_u (y u v : ℝ) :
    HasDerivAt (fun s ↦ obsScoreGammaScalar y s v) (-exactD0Scalar y u v) u := by
  rw [show (fun s ↦ obsScoreGammaScalar y s v) = fun s ↦ zeroInd y * (1 - (auxM s v)⁻¹) -
      Real.sigmoid v from funext fun s ↦ obsScoreGammaScalar_eq y s v, exactD0Scalar_def]
  convert (((hasDerivAt_const u 1).sub ((hasDerivAt_auxM_u u v).inv (auxM_ne_zero u v))).const_mul
    (zeroInd y)).sub (hasDerivAt_const u (Real.sigmoid v)) using 1; ring
/-- Exact derivative of `obsScoreGammaScalar` with respect to $v$. -/
theorem hasDerivAt_obsScoreGammaScalar_v (y u v : ℝ) :
    HasDerivAt (fun t ↦ obsScoreGammaScalar y u t) (-exactD2Scalar y u v) v := by
  rw [show (fun t ↦ obsScoreGammaScalar y u t) = fun t ↦ zeroInd y * (1 - (auxM u t)⁻¹) -
      Real.sigmoid t from funext fun t ↦ obsScoreGammaScalar_eq y u t, exactD2Scalar_def]
  convert (((hasDerivAt_const v 1).sub ((hasDerivAt_auxM_v u v).inv (auxM_ne_zero u v))).const_mul
    (zeroInd y)).sub (Real.hasDerivAt_sigmoid v) using 1; ring

private noncomputable def weightBlock {n : ℕ} (d1 d0 d2 : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal d1) (Matrix.diagonal d0)
    (Matrix.diagonal d0) (Matrix.diagonal d2)
private lemma weightBlock_isSymm {n : ℕ} (d1 d0 d2 : Fin n → ℝ) :
    (weightBlock d1 d0 d2).IsSymm := Matrix.IsSymm.fromBlocks (Matrix.diagonal_transpose _)
  (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)
private lemma mul_diag_mulT {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (r : Fin m) (s : Fin k) :
    (A * Matrix.diagonal d * Bᵀ) r s = ∑ i : Fin n, d i * B s i * A r i := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
private lemma W_weightBlock_WT_eq {p q n : ℕ} (s : Fin n → Observation p q)
    (d1 d0 d2 : Fin n → ℝ) : designMatrixW s * weightBlock d1 d0 d2 * (designMatrixW s)ᵀ =
      Matrix.fromBlocks (designMatrixX s * Matrix.diagonal d1 * (designMatrixX s)ᵀ)
        (designMatrixX s * Matrix.diagonal d0 * (designMatrixZ s)ᵀ)
        (designMatrixZ s * Matrix.diagonal d0 * (designMatrixX s)ᵀ)
        (designMatrixZ s * Matrix.diagonal d2 * (designMatrixZ s)ᵀ) := by
  rw [designMatrixW_def, weightBlock, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
private lemma dotProduct_W_weightBlock_WT {p q n : ℕ} (s : Fin n → Observation p q)
    (d1 d0 d2 : Fin n → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Sum.elim a b ⬝ᵥ ((designMatrixW s * weightBlock d1 d0 d2 * (designMatrixW s)ᵀ) *ᵥ
        Sum.elim a b) = ∑ i : Fin n, (d1 i * (a ⬝ᵥ (s i).x) ^ 2 +
        2 * d0 i * (a ⬝ᵥ (s i).x) * (b ⬝ᵥ (s i).z) + d2 i * (b ⬝ᵥ (s i).z) ^ 2) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  have hD : ∀ w : Fin n ⊕ Fin n → ℝ, w ⬝ᵥ (weightBlock d1 d0 d2 *ᵥ w) = ∑ i : Fin n,
      (d1 i * w (Sum.inl i) ^ 2 + 2 * d0 i * w (Sum.inl i) * w (Sum.inr i) +
        d2 i * w (Sum.inr i) ^ 2) := fun w ↦ by
    simp only [weightBlock, dotProduct, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Function.comp_apply,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hD]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [designMatrixW_transpose_mulVec_inl, designMatrixW_transpose_mulVec_inr]

/-- The $(2n \times 2n)$ symmetric block weight matrix $\mathbf{D}^{\mathrm{exact}}(\theta)$. -/
noncomputable def exactWeightMatrixD {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  weightBlock (fun i ↦ exactD1Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
    (fun i ↦ exactD0Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
    (fun i ↦ exactD2Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
/-- Definitional unfolding of `exactWeightMatrixD`. -/
theorem exactWeightMatrixD_def {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : exactWeightMatrixD s β γ = Matrix.fromBlocks
      (Matrix.diagonal fun i ↦ exactD1Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (Matrix.diagonal fun i ↦ exactD0Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (Matrix.diagonal fun i ↦ exactD0Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (Matrix.diagonal fun i ↦ exactD2Scalar (s i).y (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z)) := by rfl
/-- Exact Hessian
$\ddot{l}_n(\theta) = -\mathbb{W} \mathbf{D}^{\mathrm{exact}}(\theta) \mathbb{W}^T$. -/
noncomputable def exactHessianMatrix {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  -(designMatrixW s * exactWeightMatrixD s β γ * (designMatrixW s)ᵀ)
/-- Definitional unfolding of `exactHessianMatrix`. -/
theorem exactHessianMatrix_def {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : exactHessianMatrix s β γ =
      -(designMatrixW s * exactWeightMatrixD s β γ * (designMatrixW s)ᵀ) := by rfl
/-- Symmetry of `exactHessianMatrix`. -/
theorem exactHessianMatrix_isSymm {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : (exactHessianMatrix s β γ).IsSymm := by
  rw [Matrix.IsSymm, exactHessianMatrix_def, exactWeightMatrixD, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (weightBlock_isSymm _ _ _).eq, Matrix.mul_assoc]
/-- Hermitian symmetry of `-exactHessianMatrix`. -/
theorem neg_exactHessianMatrix_isHermitian {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : (-exactHessianMatrix s β γ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    ((exactHessianMatrix_isSymm s β γ).neg).eq]

/-- Entry formula for the $(\beta, \beta)$-block of `exactHessianMatrix`. -/
theorem exactHessianMatrix_apply_inl_inl {p q n : ℕ} (samp : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r s : Fin p) :
    exactHessianMatrix samp β γ (Sum.inl r) (Sum.inl s) = ∑ i : Fin n,
      -exactD1Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) *
        (samp i).x s * (samp i).x r := by
  rw [exactHessianMatrix_def, exactWeightMatrixD, W_weightBlock_WT_eq]
  simp only [Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, mul_diag_mulT, designMatrixX_apply,
    ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Entry formula for the $(\beta, \gamma)$-block of `exactHessianMatrix`. -/
theorem exactHessianMatrix_apply_inl_inr {p q n : ℕ} (samp : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin p) (s : Fin q) :
    exactHessianMatrix samp β γ (Sum.inl r) (Sum.inr s) = ∑ i : Fin n,
      -exactD0Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) *
        (samp i).z s * (samp i).x r := by
  rw [exactHessianMatrix_def, exactWeightMatrixD, W_weightBlock_WT_eq]
  simp only [Matrix.neg_apply, Matrix.fromBlocks_apply₁₂, mul_diag_mulT, designMatrixX_apply,
    designMatrixZ_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Entry formula for the $(\gamma, \beta)$-block of `exactHessianMatrix`. -/
theorem exactHessianMatrix_apply_inr_inl {p q n : ℕ} (samp : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin q) (s : Fin p) :
    exactHessianMatrix samp β γ (Sum.inr r) (Sum.inl s) = ∑ i : Fin n,
      -exactD0Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) *
        (samp i).x s * (samp i).z r := by
  rw [exactHessianMatrix_def, exactWeightMatrixD, W_weightBlock_WT_eq]
  simp only [Matrix.neg_apply, Matrix.fromBlocks_apply₂₁, mul_diag_mulT, designMatrixX_apply,
    designMatrixZ_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Entry formula for the $(\gamma, \gamma)$-block of `exactHessianMatrix`. -/
theorem exactHessianMatrix_apply_inr_inr {p q n : ℕ} (samp : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r s : Fin q) :
    exactHessianMatrix samp β γ (Sum.inr r) (Sum.inr s) = ∑ i : Fin n,
      -exactD2Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) *
        (samp i).z s * (samp i).z r := by
  rw [exactHessianMatrix_def, exactWeightMatrixD, W_weightBlock_WT_eq]
  simp only [Matrix.neg_apply, Matrix.fromBlocks_apply₂₂, mul_diag_mulT, designMatrixZ_apply,
    ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Quadratic-form expansion of `-exactHessianMatrix` along `Sum.elim a b`. -/
theorem dotProduct_neg_exactHessianMatrix_mulVec {p q n : ℕ} (samp : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Sum.elim a b ⬝ᵥ ((-exactHessianMatrix samp β γ) *ᵥ Sum.elim a b) = ∑ i : Fin n,
      (exactD1Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) * (a ⬝ᵥ (samp i).x) ^ 2 +
        2 * exactD0Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) *
          (a ⬝ᵥ (samp i).x) * (b ⬝ᵥ (samp i).z) +
        exactD2Scalar (samp i).y (β ⬝ᵥ (samp i).x) (γ ⬝ᵥ (samp i).z) *
          (b ⬝ᵥ (samp i).z) ^ 2) := by
  rw [exactHessianMatrix_def, neg_neg, exactWeightMatrixD]
  exact dotProduct_W_weightBlock_WT samp _ _ _ a b

/-- Replaces coordinate `idx` of `θ : ParamSpace p q` with `t : ℝ`. -/
noncomputable def updateCoord {p q : ℕ} (θ : ParamSpace p q) (idx : Fin p ⊕ Fin q) (t : ℝ) :
    ParamSpace p q := match idx with
  | Sum.inl i => mkParam (Function.update (paramBeta θ) i t) (paramGamma θ)
  | Sum.inr j => mkParam (paramBeta θ) (Function.update (paramGamma θ) j t)
/-- Unfolding of `updateCoord` on a $\beta$-coordinate. -/
@[simp] theorem updateCoord_inl {p q : ℕ} (θ : ParamSpace p q) (i : Fin p) (t : ℝ) :
    updateCoord θ (Sum.inl i) t =
      mkParam (Function.update (paramBeta θ) i t) (paramGamma θ) := by rfl
/-- Unfolding of `updateCoord` on a $\gamma$-coordinate. -/
@[simp] theorem updateCoord_inr {p q : ℕ} (θ : ParamSpace p q) (j : Fin q) (t : ℝ) :
    updateCoord θ (Sum.inr j) t =
      mkParam (paramBeta θ) (Function.update (paramGamma θ) j t) := by rfl

private lemma hasDerivAt_deriv_score_aux {p n : ℕ} {F : ℝ → ℝ} (f : Fin n → ℝ → ℝ)
    (d : Fin n → ℝ) (x : Fin n → Fin p → ℝ) (w : Fin n → ℝ) (θ : Fin p → ℝ) (s : Fin p)
    (res : ℝ) (hF : ∀ t, F t = ∑ i : Fin n, f i (Function.update θ s t ⬝ᵥ x i) * w i)
    (hf : ∀ i, HasDerivAt (f i) (d i) (θ ⬝ᵥ x i))
    (hres : res = ∑ i : Fin n, d i * x i s * w i) : HasDerivAt F res (θ s) := by
  rw [show F = ∑ i : Fin n, fun t ↦ f i (Function.update θ s t ⬝ᵥ x i) * w i from
    funext fun t ↦ by simp [hF t], hres]
  exact HasDerivAt.sum fun i _ ↦ by
    simpa [Function.comp_def] using ((hf i).comp_of_eq (θ s)
      (hasDerivAt_dotProduct_update θ (x i) s (θ s))
      (by simp [Function.update_eq_self])).mul_const (w i)

/-- Exact second partial derivative of `logLikelihood` at `(r, s)` on `ParamSpace p q`. -/
theorem hasDerivAt_secondPartial_logLikelihood_eq_exactHessianMatrix {p q n : ℕ}
    (samp : Fin n → Observation p q) (θ : ParamSpace p q) (r s : Fin p ⊕ Fin q) :
    HasDerivAt (fun t ↦ deriv (fun τ ↦ logLikelihood samp
        (paramBeta (updateCoord (updateCoord θ s t) r τ))
        (paramGamma (updateCoord (updateCoord θ s t) r τ))) ((updateCoord θ s t) r))
      (exactHessianMatrix samp (paramBeta θ) (paramGamma θ) r s) (θ s) := by
  rcases r with r | r <;> rcases s with s | s
  · simp only [updateCoord_inl, paramBeta_mkParam, paramGamma_mkParam, mkParam_apply_inl]
    rw [show θ (Sum.inl s) = paramBeta θ s from (congr_fun (paramBeta_def θ) s).symm]
    refine hasDerivAt_deriv_score_aux (fun i u ↦ obsScoreBetaScalar (samp i).y u
        (paramGamma θ ⬝ᵥ (samp i).z)) _ (fun i ↦ (samp i).x) (fun i ↦ (samp i).x r)
      (paramBeta θ) s _ (fun t ↦ by rw [deriv_logLikelihood_beta_eq_designMatrixW_mulVec,
        mulVec_W_exactScore_inl]) (fun i ↦ hasDerivAt_obsScoreBetaScalar_u _ _ _)
      (by rw [exactHessianMatrix_apply_inl_inl])
  · simp only [updateCoord_inl, updateCoord_inr, paramBeta_mkParam, paramGamma_mkParam,
      mkParam_apply_inl]
    rw [show θ (Sum.inr s) = paramGamma θ s from (congr_fun (paramGamma_def θ) s).symm]
    refine hasDerivAt_deriv_score_aux (fun i v ↦ obsScoreBetaScalar (samp i).y
        (paramBeta θ ⬝ᵥ (samp i).x) v) _ (fun i ↦ (samp i).z) (fun i ↦ (samp i).x r)
      (paramGamma θ) s _ (fun t ↦ by rw [deriv_logLikelihood_beta_eq_designMatrixW_mulVec,
        mulVec_W_exactScore_inl]) (fun i ↦ hasDerivAt_obsScoreBetaScalar_v _ _ _)
      (by rw [exactHessianMatrix_apply_inl_inr])
  · simp only [updateCoord_inl, updateCoord_inr, paramBeta_mkParam, paramGamma_mkParam,
      mkParam_apply_inr]
    rw [show θ (Sum.inl s) = paramBeta θ s from (congr_fun (paramBeta_def θ) s).symm]
    refine hasDerivAt_deriv_score_aux (fun i u ↦ obsScoreGammaScalar (samp i).y u
        (paramGamma θ ⬝ᵥ (samp i).z)) _ (fun i ↦ (samp i).x) (fun i ↦ (samp i).z r)
      (paramBeta θ) s _ (fun t ↦ by rw [deriv_logLikelihood_gamma_eq_designMatrixW_mulVec,
        mulVec_W_exactScore_inr]) (fun i ↦ hasDerivAt_obsScoreGammaScalar_u _ _ _)
      (by rw [exactHessianMatrix_apply_inr_inl])
  · simp only [updateCoord_inr, paramBeta_mkParam, paramGamma_mkParam, mkParam_apply_inr]
    rw [show θ (Sum.inr s) = paramGamma θ s from (congr_fun (paramGamma_def θ) s).symm]
    refine hasDerivAt_deriv_score_aux (fun i v ↦ obsScoreGammaScalar (samp i).y
        (paramBeta θ ⬝ᵥ (samp i).x) v) _ (fun i ↦ (samp i).z) (fun i ↦ (samp i).z r)
      (paramGamma θ) s _ (fun t ↦ by rw [deriv_logLikelihood_gamma_eq_designMatrixW_mulVec,
        mulVec_W_exactScore_inr]) (fun i ↦ hasDerivAt_obsScoreGammaScalar_v _ _ _)
      (by rw [exactHessianMatrix_apply_inr_inr])

/-- Unified second-partial-derivative identity for `exactHessianMatrix` on `ParamSpace p q`. -/
theorem deriv_secondPartial_logLikelihood_eq_exactHessianMatrix {p q n : ℕ}
    (samp : Fin n → Observation p q) (θ : ParamSpace p q) (r s : Fin p ⊕ Fin q) :
    deriv (fun t ↦ deriv (fun τ ↦ logLikelihood samp
        (paramBeta (updateCoord (updateCoord θ s t) r τ))
        (paramGamma (updateCoord (updateCoord θ s t) r τ))) ((updateCoord θ s t) r)) (θ s) =
      exactHessianMatrix samp (paramBeta θ) (paramGamma θ) r s :=
  (hasDerivAt_secondPartial_logLikelihood_eq_exactHessianMatrix samp θ r s).deriv

/-! ## Expected Fisher Information and Bartlett Second Identity -/

/-- Closed-form expected Fisher $(\beta, \beta)$-weight $e^u / ((1 + e^u)^2 M(u, v))$. -/
noncomputable def expectedFisherD1 (u v : ℝ) : ℝ := Real.exp u / ((1 + Real.exp u) ^ 2 * auxM u v)
/-- Closed-form expected Fisher $(\gamma, \gamma)$-weight $e^{u + 2v} / ((1 + e^v)^2 M(u, v))$. -/
noncomputable def expectedFisherD2 (u v : ℝ) : ℝ :=
  Real.exp (u + 2 * v) / ((1 + Real.exp v) ^ 2 * auxM u v)
/-- Expected Fisher $(\beta, \gamma)$-weight $-e^{u + v} / ((1 + e^u)(1 + e^v) M(u, v))$. -/
noncomputable def expectedFisherD0 (u v : ℝ) : ℝ :=
  -Real.exp (u + v) / ((1 + Real.exp u) * (1 + Real.exp v) * auxM u v)
/-- Definitional unfolding of `expectedFisherD1`. -/
theorem expectedFisherD1_def (u v : ℝ) :
    expectedFisherD1 u v = Real.exp u / ((1 + Real.exp u) ^ 2 * auxM u v) := by rfl
/-- Definitional unfolding of `expectedFisherD2`. -/
theorem expectedFisherD2_def (u v : ℝ) :
    expectedFisherD2 u v = Real.exp (u + 2 * v) / ((1 + Real.exp v) ^ 2 * auxM u v) := by rfl
/-- Definitional unfolding of `expectedFisherD0`. -/
theorem expectedFisherD0_def (u v : ℝ) : expectedFisherD0 u v =
    -Real.exp (u + v) / ((1 + Real.exp u) * (1 + Real.exp v) * auxM u v) := by rfl
/-- Strict positivity $0 < \mathbb{E}[D_{1,ii}^{\mathrm{exact}}]$. -/
theorem expectedFisherD1_pos (u v : ℝ) : 0 < expectedFisherD1 u v :=
  div_pos (Real.exp_pos u) (mul_pos (pow_pos (one_add_exp_pos u) 2) (auxM_pos u v))
/-- Strict positivity $0 < \mathbb{E}[D_{2,ii}^{\mathrm{exact}}]$. -/
theorem expectedFisherD2_pos (u v : ℝ) : 0 < expectedFisherD2 u v :=
  div_pos (Real.exp_pos _) (mul_pos (pow_pos (one_add_exp_pos v) 2) (auxM_pos u v))

/-- Expectation of `exactD1Scalar` under `ZIBerRM` probabilities equals `expectedFisherD1`. -/
theorem expected_exactD1Scalar_eq (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * exactD1Scalar 0 u v +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * exactD1Scalar 1 u v =
      expectedFisherD1 u v := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, exactD1Scalar_def, exactD1Scalar_def,
    expectedFisherD1_def, sigmoid_eq_exp_div]
  simp only [zeroInd_zero, zeroInd_one, one_mul, zero_mul, sub_zero]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]
  rw [auxM_def, Real.exp_add]; ring
/-- Expectation of `exactD2Scalar` under `ZIBerRM` probabilities equals `expectedFisherD2`. -/
theorem expected_exactD2Scalar_eq (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * exactD2Scalar 0 u v +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * exactD2Scalar 1 u v =
      expectedFisherD2 u v := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, exactD2Scalar_def, exactD2Scalar_def,
    expectedFisherD2_def, sigmoid_eq_exp_div]
  simp only [zeroInd_zero, zeroInd_one, one_mul, zero_mul, sub_zero, Real.exp_add, two_mul]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]; rw [auxM_def]; ring
/-- Expectation of `exactD0Scalar` under `ZIBerRM` probabilities equals `expectedFisherD0`. -/
theorem expected_exactD0Scalar_eq (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * exactD0Scalar 0 u v +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * exactD0Scalar 1 u v =
      expectedFisherD0 u v := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, exactD0Scalar_def, exactD0Scalar_def,
    expectedFisherD0_def]; simp only [zeroInd_zero, zeroInd_one, neg_zero, zero_mul, mul_zero,
      add_zero]; field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]
/-- Bartlett's second identity for $(\beta, \beta)$. -/
theorem expected_sq_obsScoreBetaScalar_eq (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * (obsScoreBetaScalar 0 u v) ^ 2 +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * (obsScoreBetaScalar 1 u v) ^ 2 =
      expectedFisherD1 u v := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, obsScoreBetaScalar_zero,
    obsScoreBetaScalar_one, expectedFisherD1_def, sigmoid_eq_exp_div]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]; rw [auxM_def]; ring
/-- Bartlett's second identity for $(\gamma, \gamma)$. -/
theorem expected_sq_obsScoreGammaScalar_eq (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 * (obsScoreGammaScalar 0 u v) ^ 2 +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 * (obsScoreGammaScalar 1 u v) ^ 2 =
      expectedFisherD2 u v := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, obsScoreGammaScalar_zero,
    obsScoreGammaScalar_one, expectedFisherD2_def]
  simp only [sigmoid_eq_exp_div, Real.exp_add, two_mul]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]; rw [auxM_def]; ring
/-- Bartlett's second identity for $(\beta, \gamma)$. -/
theorem expected_mul_obsScore_eq (u v : ℝ) :
    ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 *
        (obsScoreBetaScalar 0 u v * obsScoreGammaScalar 0 u v) +
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 *
        (obsScoreBetaScalar 1 u v * obsScoreGammaScalar 1 u v) = expectedFisherD0 u v := by
  rw [ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one, obsScoreBetaScalar_zero,
    obsScoreBetaScalar_one, obsScoreGammaScalar_zero, obsScoreGammaScalar_one,
    expectedFisherD0_def]
  simp only [sigmoid_eq_exp_div, Real.exp_add]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v]; rw [auxM_def]; ring

/-- Rank-1 outer-product quadratic-form identity for the $2 \times 2$ expected Fisher block. -/
theorem expectedFisherQuad_eq_rankOne (u v v1 v2 : ℝ) :
    v1 * expectedFisherD1 u v * v1 + 2 * v1 * expectedFisherD0 u v * v2 +
        v2 * expectedFisherD2 u v * v2 =
      ((1 - Real.sigmoid v) * Real.sigmoid u *
          ((1 - Real.sigmoid u) * v1 - Real.sigmoid v * v2)) ^ 2 /
        (ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 *
          ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1) := by
  rw [expectedFisherD1_def, expectedFisherD2_def, expectedFisherD0_def,
    ziberPmfVal_sigmoid_zero, ziberPmfVal_sigmoid_one]
  simp only [sigmoid_eq_exp_div, Real.exp_add, two_mul]
  field_simp [one_add_exp_ne_zero u, one_add_exp_ne_zero v, auxM_ne_zero u v, Real.exp_ne_zero u]
  ring
/-- Non-negativity of the $2 \times 2$ expected Fisher quadratic form. -/
theorem expectedFisherQuad_nonneg (u v v1 v2 : ℝ) :
    0 ≤ v1 * expectedFisherD1 u v * v1 + 2 * v1 * expectedFisherD0 u v * v2 +
      v2 * expectedFisherD2 u v * v2 := by
  rw [expectedFisherQuad_eq_rankOne]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (ziberPmfVal_zero_nonneg (Real.sigmoid_le_one u)
      (Real.sigmoid_nonneg v) (Real.sigmoid_le_one v))
    (ziberPmfVal_one_nonneg (Real.sigmoid_nonneg u) (Real.sigmoid_le_one v)))
/-- Null-direction characterization of the $2 \times 2$ expected Fisher quadratic form. -/
theorem expectedFisherQuad_eq_zero_iff (u v v1 v2 : ℝ) :
    v1 * expectedFisherD1 u v * v1 + 2 * v1 * expectedFisherD0 u v * v2 +
        v2 * expectedFisherD2 u v * v2 = 0 ↔ (1 - Real.sigmoid u) * v1 = Real.sigmoid v * v2 := by
  rw [expectedFisherQuad_eq_rankOne]
  have hden : 0 < ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 0 *
      ziberPmfVal (Real.sigmoid u) (Real.sigmoid v) 1 := mul_pos
    (ziberPmfVal_zero_pos (Real.sigmoid_lt_one u) (Real.sigmoid_nonneg v) (Real.sigmoid_le_one v))
    (ziberPmfVal_one_pos (Real.sigmoid_pos u) (Real.sigmoid_lt_one v))
  have h1v : 1 - Real.sigmoid v ≠ 0 := (sub_pos.mpr (Real.sigmoid_lt_one v)).ne'
  rw [div_eq_zero_iff, sq_eq_zero_iff]
  simp only [hden.ne', or_false, mul_eq_zero, h1v, (Real.sigmoid_pos u).ne', false_or,
    sub_eq_zero]

/-- Expected $(2n \times 2n)$ block weight matrix for the expected sample Fisher information. -/
noncomputable def expectedFisherWeightMatrix {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  weightBlock (fun i ↦ expectedFisherD1 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
    (fun i ↦ expectedFisherD0 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
    (fun i ↦ expectedFisherD2 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
/-- Sample expected Fisher matrix
$\mathbb{W}\mathbb{E}[\mathbf{D}^{\mathrm{exact}}(\theta)]\mathbb{W}^T$. -/
noncomputable def expectedFisherMatrix {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  designMatrixW s * expectedFisherWeightMatrix s β γ * (designMatrixW s)ᵀ
/-- Definitional unfolding of `expectedFisherWeightMatrix`. -/
theorem expectedFisherWeightMatrix_def {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : expectedFisherWeightMatrix s β γ = Matrix.fromBlocks
      (Matrix.diagonal fun i ↦ expectedFisherD1 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (Matrix.diagonal fun i ↦ expectedFisherD0 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (Matrix.diagonal fun i ↦ expectedFisherD0 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z))
      (Matrix.diagonal fun i ↦ expectedFisherD2 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z)) := by rfl
/-- Definitional unfolding of `expectedFisherMatrix`. -/
theorem expectedFisherMatrix_def {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : expectedFisherMatrix s β γ =
      designMatrixW s * expectedFisherWeightMatrix s β γ * (designMatrixW s)ᵀ := by rfl
/-- Quadratic-form expansion of `expectedFisherMatrix` along `Sum.elim a b`. -/
theorem dotProduct_expectedFisherMatrix_mulVec {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (a : Fin p → ℝ) (b : Fin q → ℝ) :
    Sum.elim a b ⬝ᵥ (expectedFisherMatrix s β γ *ᵥ Sum.elim a b) = ∑ i : Fin n,
      ((a ⬝ᵥ (s i).x) * expectedFisherD1 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (a ⬝ᵥ (s i).x) +
        2 * (a ⬝ᵥ (s i).x) * expectedFisherD0 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (b ⬝ᵥ (s i).z) +
        (b ⬝ᵥ (s i).z) * expectedFisherD2 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) *
          (b ⬝ᵥ (s i).z)) := by
  rw [expectedFisherMatrix_def, expectedFisherWeightMatrix, dotProduct_W_weightBlock_WT]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Hermitian symmetry of `expectedFisherMatrix`. -/
theorem expectedFisherMatrix_isHermitian {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : (expectedFisherMatrix s β γ).IsHermitian := by
  have hs : (expectedFisherMatrix s β γ).IsSymm := by
    rw [Matrix.IsSymm, expectedFisherMatrix_def, expectedFisherWeightMatrix, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (weightBlock_isSymm _ _ _).eq,
      Matrix.mul_assoc]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs.eq]
/-- Positive semidefiniteness of `expectedFisherMatrix`. -/
theorem expectedFisherMatrix_posSemidef {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) : (expectedFisherMatrix s β γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (expectedFisherMatrix_isHermitian s β γ) fun v ↦ ?_
  have hv : v = Sum.elim (fun i ↦ v (Sum.inl i)) (fun j ↦ v (Sum.inr j)) := by
    ext idx; rcases idx with i | j <;> rfl
  rw [star_trivial, hv, dotProduct_expectedFisherMatrix_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ expectedFisherQuad_nonneg _ _ _ _

/-! ## Verbatim Hessian Counterexample and Definiteness Failures -/

/-- Verbatim $(1, 1)$ diagonal weight (interpreting $h_i(\beta)$ as `auxH u v`). -/
noncomputable def verbatimD1Scalar (y u v : ℝ) : ℝ :=
  zeroInd y * Real.exp u / auxK u v ^ 2 *
      (auxK u v - Real.exp u * (2 * Real.exp v * auxH u v + 1)) +
    (1 - zeroInd y) * Real.exp u / auxH u v ^ 2
/-- Verbatim $(2, 2)$ diagonal weight (interpreting $h_i(\beta)$ as `auxH u v`). -/
noncomputable def verbatimD2Scalar (y u v : ℝ) : ℝ :=
  zeroInd y * Real.exp v * auxH u v ^ 2 / auxK u v ^ 2 *
      (Real.exp v * auxH u v ^ 2 - auxK u v) + Real.exp v / (1 + Real.exp v)
/-- Verbatim $(1, 2)$ diagonal weight (interpreting $h_i(\beta)$ as `auxH u v`). -/
noncomputable def verbatimD0Scalar (y u v : ℝ) : ℝ :=
  zeroInd y * Real.exp (u + v) * auxH u v ^ 2 / auxK u v ^ 2
/-- Definitional unfolding of `verbatimD1Scalar`. -/
theorem verbatimD1Scalar_def (y u v : ℝ) : verbatimD1Scalar y u v =
    zeroInd y * Real.exp u / auxK u v ^ 2 *
        (auxK u v - Real.exp u * (2 * Real.exp v * auxH u v + 1)) +
      (1 - zeroInd y) * Real.exp u / auxH u v ^ 2 := by rfl
/-- Definitional unfolding of `verbatimD2Scalar`. -/
theorem verbatimD2Scalar_def (y u v : ℝ) : verbatimD2Scalar y u v =
    zeroInd y * Real.exp v * auxH u v ^ 2 / auxK u v ^ 2 *
        (Real.exp v * auxH u v ^ 2 - auxK u v) + Real.exp v / (1 + Real.exp v) := by rfl
/-- Definitional unfolding of `verbatimD0Scalar`. -/
theorem verbatimD0Scalar_def (y u v : ℝ) : verbatimD0Scalar y u v =
    zeroInd y * Real.exp (u + v) * auxH u v ^ 2 / auxK u v ^ 2 := by rfl

/-- Verbatim weight $D_{2,11} = 1/2$ disagrees with
$-\partial^2 l_1 / \partial \gamma_1^2 = 1/4$. -/
theorem verbatim_hessian_ne_exact_counterexample :
    let obs : Observation 1 1 := ⟨1, fun _ ↦ 1, fun _ ↦ 1⟩
    let β : Fin 1 → ℝ := fun _ ↦ 0; let γ : Fin 1 → ℝ := fun _ ↦ 0
    let sample : Fin 1 → Observation 1 1 := fun _ ↦ obs
    verbatimD2Scalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) = 1 / 2 ∧
      -(exactHessianMatrix sample β γ (Sum.inr 0) (Sum.inr 0)) = 1 / 4 ∧
      verbatimD2Scalar obs.y (β ⬝ᵥ obs.x) (γ ⬝ᵥ obs.z) ≠
        -(exactHessianMatrix sample β γ (Sum.inr 0) (Sum.inr 0)) := by
  dsimp only
  have hv : verbatimD2Scalar 1 ((fun _ : Fin 1 ↦ (0 : ℝ)) ⬝ᵥ fun _ ↦ 1)
      ((fun _ : Fin 1 ↦ (0 : ℝ)) ⬝ᵥ fun _ ↦ 1) = 1 / 2 := by simp [verbatimD2Scalar_def]; norm_num
  have he : -(exactHessianMatrix (fun _ : Fin 1 ↦ (⟨1, fun _ ↦ 1, fun _ ↦ 1⟩ : Observation 1 1))
      (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) (Sum.inr 0) (Sum.inr 0)) = 1 / 4 := by
    rw [exactHessianMatrix_apply_inr_inr]; simp [exactD2Scalar_def, Real.sigmoid_zero]; norm_num
  exact ⟨hv, he, by rw [hv, he]; norm_num⟩
/-- Concrete $n = 1$ indefiniteness counterexample: $-\ddot{l}_1(\theta)$ is neither positive
definite nor positive semidefinite at $Y_1 = 0, X_1 = (1), Z_1 = (1), \beta = (0), \gamma = (0)$. -/
theorem single_obs_exactHessian_indefinite_counterexample :
    let sample : Fin 1 → Observation 1 1 := fun _ ↦ ⟨0, fun _ ↦ 1, fun _ ↦ 1⟩
    let β : Fin 1 → ℝ := fun _ ↦ 0; let γ : Fin 1 → ℝ := fun _ ↦ 0
    let vec : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)
    vec ⬝ᵥ (exactHessianMatrix sample β γ *ᵥ vec) = 1 / 6 ∧
      ¬ (-exactHessianMatrix sample β γ).PosDef ∧
      ¬ (-exactHessianMatrix sample β γ).PosSemidef := by
  intro sample β γ vec
  have hq : vec ⬝ᵥ ((-exactHessianMatrix sample β γ) *ᵥ vec) = -1 / 6 := by
    change Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) ⬝ᵥ
        ((-exactHessianMatrix sample β γ) *ᵥ Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) = -1 / 6
    rw [dotProduct_neg_exactHessianMatrix_mulVec]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, dotProduct, mul_one,
      one_pow, Real.exp_zero, Real.sigmoid_zero, zeroInd_zero, exactD1Scalar_def,
      exactD2Scalar_def, exactD0Scalar_def, auxM_def, sample, β, γ]; norm_num
  have hpos : vec ⬝ᵥ (exactHessianMatrix sample β γ *ᵥ vec) = 1 / 6 := by
    have hneg : vec ⬝ᵥ ((-exactHessianMatrix sample β γ) *ᵥ vec) =
        -(vec ⬝ᵥ (exactHessianMatrix sample β γ *ᵥ vec)) := by
      simp [Matrix.neg_mulVec, dotProduct_neg]
    linarith
  have hnot_psd : ¬ (-exactHessianMatrix sample β γ).PosSemidef := fun hpsd ↦ by
    have hle := hpsd.dotProduct_mulVec_nonneg vec; rw [star_trivial, hq] at hle; norm_num at hle
  exact ⟨hpos, fun hpd ↦ hnot_psd hpd.posSemidef, hnot_psd⟩
/-- Rank deficiency: whenever $2n < p + q$, $-\ddot{l}_n(\beta, \gamma)$ is not positive
definite. -/
theorem not_posDef_neg_exactHessianMatrix_of_fin_lt {p q n : ℕ}
    (s : Fin n → Observation p q) (β : Fin p → ℝ) (γ : Fin q → ℝ)
    (hdim : 2 * n < p + q) : ¬ (-exactHessianMatrix s β γ).PosDef := by
  intro hpd
  let L : (Fin p ⊕ Fin q → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := (designMatrixW s)ᵀ.mulVecLin
  have hker : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simpa [Module.finrank_pi_fintype, two_mul] using hdim
  obtain ⟨v, hvmem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hWv : (designMatrixW s)ᵀ *ᵥ v = 0 := hvmem
  have hquad : v ⬝ᵥ ((-exactHessianMatrix s β γ) *ᵥ v) = 0 := by
    rw [exactHessianMatrix_def, neg_neg, ← Matrix.mulVec_mulVec, hWv, Matrix.mulVec_zero,
      dotProduct_zero]
  have hlt := hpd.dotProduct_mulVec_pos hv0
  rw [star_trivial, hquad] at hlt; exact lt_irrefl 0 hlt

end Papers.arxiv_2502_16574
