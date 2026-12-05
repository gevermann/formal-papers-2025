module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2504_19812.TraceClassPrior
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Prior Covariance Square-Root Factors, Sample Laws, and Expected Discrepancy Norms

This module formalizes the block upper-triangular square-root factorization `W_θ⁻¹ = T_θ T_θᵀ` of
the localized affine-operator Gaussian prior covariance, the exact Gaussian sample laws of prior
discrepancy evaluations and perturbations, the state variance hyperparameter initialization `α_u`,
and the expected squared discrepancy increment ratio theorem in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for Joseph Hart, Bart van Bloemen Waanders, Jixian
Li, Timbwaoga A. J. Ouermi, and Chris R. Johnson, *Hyper-differential sensitivity analysis with
respect to model discrepancy: Prior distributions* (`arXiv:2504.19812`,
`main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.priorFactor`, `Papers.arxiv-2504.19812.priorFactor_mul_transpose`,
  `Papers.arxiv-2504.19812.evalMatrix_mul_priorFactor`,
  `Papers.arxiv-2504.19812.delta_priorFactor_mulVec`,
  `Papers.arxiv-2504.19812.delta_add_sub_priorFactor_mulVec`: block upper-triangular covariance
  factor `T_θ`, factorization `T_θ T_θᵀ = W_θ⁻¹`, and sample evaluation/increment identities.
* `Papers.arxiv-2504.19812.integrable_weightedNormSq_linear_stdGaussian`,
  `Papers.arxiv-2504.19812.integral_weightedNormSq_linear_stdGaussian`,
  `Papers.arxiv-2504.19812.law_priorFactor_stdGaussian`,
  `Papers.arxiv-2504.19812.law_delta_priorFactor_stdGaussian`,
  `Papers.arxiv-2504.19812.law_delta_priorFactor_eq_twoSample_stdGaussian`,
  `Papers.arxiv-2504.19812.law_delta_diff_eq_singleSample_stdGaussian`: Gaussian quadratic-form
  expectations and Gaussian laws for `T_θ ω`, `δ(z, T_θ ω)`, and discrepancy increments.
* `Papers.arxiv-2504.19812.trace_sqrt_elliptic_eq_weightedTrace`,
  `Papers.arxiv-2504.19812.initAlphaU`,
  `Papers.arxiv-2504.19812.integral_delta_at_zTilde_eq_dataNormSq`,
  `Papers.arxiv-2504.19812.trace_kronecker_delta_diff`,
  `Papers.arxiv-2504.19812.integral_delta_diff_weightedNormSq`,
  `Papers.arxiv-2504.19812.ratio_expected_delta_diff_weightedNormSq`: state variance calibration,
  Kronecker trace identity, and expected increment ratio `α_z * Δzᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`):
* Section 3.4 (`eqn:prior_discrepancy_samples`, `eqn:prior_discrepancy_samples_2`, lines 348–376):
  `priorFactor`, `priorFactor_mul_transpose`, `evalMatrix_mul_priorFactor`,
  `linOp_priorFactor_mulVec`, `delta_priorFactor_mulVec`, `law_priorFactor_stdGaussian`,
  `law_delta_priorFactor_stdGaussian`, `law_delta_priorFactor_eq_twoSample_stdGaussian`.
* Section 4.3 (lines 392–408): `weightedNormSq_delta_at_zTilde_priorFactor`,
  `integral_delta_at_zTilde_weightedNormSq`, `trace_sqrt_elliptic_eq_weightedTrace`,
  `integral_delta_at_zTilde_weightedNormSq_elliptic`, `initAlphaU`, `initAlphaU_pos`,
  `integral_delta_at_zTilde_eq_dataNormSq`.
* Section 4.4 (line 413, Theorem 3 `thm:exp_delta_diff`, `eqn:exp_delta_diff_1_pert`, lines
  416–422, `eqn:delta_diff_pert`, lines 523–526) and Appendix C (`proof_thm:exp_delta_diff`, lines
  778–800): `delta_add_sub_priorFactor_mulVec`, `law_delta_diff_priorFactor_stdGaussian`,
  `law_delta_diff_eq_singleSample_stdGaussian`, `trace_kronecker_delta_diff`,
  `integral_delta_diff_weightedNormSq`, `ratio_expected_delta_diff_weightedNormSq`.

## Formalization Notes

See `README.md#formalization-notes`:
* Section 4.4 & Appendix C (`thm:exp_delta_diff`, `main.tex:419, 431, 787, 793, 796`): writes
  `L_θ` for the covariance factor `T_θ` (`priorFactor`, defined at `main.tex:351`).
-/

public section

namespace Papers.arxiv_2504_19812

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped Matrix Kronecker RealInnerProductSpace MatrixOrder

/-! ### 1. Prior covariance square-root factor and sample evaluation -/

section PriorFactor

variable {ι_u ι_z : Type*}

private lemma dotProduct_transpose_mulVec_self [Fintype ι_z]
    (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (x : ι_z → ℝ) :
    (T_zᵀ.mulVec (M_z.mulVec x)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec x)) =
      x ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec x := by
  calc (T_zᵀ.mulVec (M_z.mulVec x)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec x))
      = ((M_z.mulVec x) ᵥ* T_z) ⬝ᵥ T_zᵀ.mulVec (M_z.mulVec x) := by rw [← Matrix.mulVec_transpose]
    _ = (M_z.mulVec x) ⬝ᵥ T_z.mulVec (T_zᵀ.mulVec (M_z.mulVec x)) :=
        (Matrix.dotProduct_mulVec _ T_z _).symm
    _ = (x ᵥ* M_z) ⬝ᵥ (T_z * T_zᵀ).mulVec (M_z.mulVec x) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose, hMz_symm.eq]
    _ = x ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec x := by
        rw [← Matrix.dotProduct_mulVec x M_z, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Block upper-triangular square-root factor `T_θ` of the prior covariance matrix with blocks
`T_u`, `-T_u ⊗ z̃ᵀ M_z T_z`, `0`, and `T_u ⊗ T_z`. -/
def priorFactor [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ) (T_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) : Matrix (ι_u ⊕ (ι_u × ι_z)) (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.fromBlocks T_u
    (Matrix.of fun i (j, k) ↦ -(T_u i j * ((z_tilde ᵥ* M_z) ᵥ* T_z) k)) 0 (T_u ⊗ₖ T_z)

theorem priorFactor_def [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ) (T_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) :
    priorFactor T_u T_z M_z z_tilde = Matrix.fromBlocks T_u
      (Matrix.of fun i (j, k) ↦ -(T_u i j * ((z_tilde ᵥ* M_z) ᵥ* T_z) k)) 0 (T_u ⊗ₖ T_z) := by rfl

@[simp, grind =] theorem priorFactor_inl_inl [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) :
    priorFactor T_u T_z M_z z_tilde (Sum.inl i) (Sum.inl j) = T_u i j := by rfl

@[simp, grind =] theorem priorFactor_inl_inr [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) (k : ι_z) :
    priorFactor T_u T_z M_z z_tilde (Sum.inl i) (Sum.inr (j, k)) =
      -(T_u i j * ((z_tilde ᵥ* M_z) ᵥ* T_z) k) := by rfl

@[simp, grind =] theorem priorFactor_inr_inl [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) (k : ι_z) :
    priorFactor T_u T_z M_z z_tilde (Sum.inr (i, k)) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem priorFactor_inr_inr [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) (k l : ι_z) :
    priorFactor T_u T_z M_z z_tilde (Sum.inr (i, k)) (Sum.inr (j, l)) =
      T_u i j * T_z k l := by rfl

/-- Exact square-root factorization `T_θ * T_θᵀ = W_θ⁻¹` whenever `W_u⁻¹ = T_u * T_uᵀ`,
`W_z⁻¹ = T_z * T_zᵀ`, and `M_z` is symmetric. -/
theorem priorFactor_mul_transpose [Fintype ι_u] [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (z_tilde : ι_z → ℝ) :
    priorFactor T_u T_z M_z z_tilde * (priorFactor T_u T_z M_z z_tilde)ᵀ =
      priorCovariance (T_u * T_uᵀ) (T_z * T_zᵀ) M_z z_tilde := by
  set v := M_z.mulVec z_tilde
  have hv_eq : z_tilde ᵥ* M_z = v := by rw [← Matrix.mulVec_transpose, hMz_symm.eq]
  have hnorm : (v ᵥ* T_z) ⬝ᵥ (v ᵥ* T_z) = z_tilde ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec z_tilde := by
    rw [← Matrix.mulVec_transpose]; exact dotProduct_transpose_mulVec_self T_z hMz_symm z_tilde
  ext p₁ p₂; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases p₁ with i | ⟨i, k⟩ <;> rcases p₂ with j | ⟨j, l⟩
  · simp only [Matrix.transpose_apply, priorFactor_inl_inl, priorFactor_inl_inr,
      priorCovariance_inl_inl, hv_eq]
    have h1 : (∑ m : ι_u, T_u i m * T_u j m) = (T_u * T_uᵀ) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h2 : (∑ m : ι_u, ∑ k : ι_z, -(T_u i m * (v ᵥ* T_z) k) * -(T_u j m * (v ᵥ* T_z) k)) =
        ((v ᵥ* T_z) ⬝ᵥ (v ᵥ* T_z)) * (T_u * T_uᵀ) i j := by
      rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]; simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.transpose_apply]; ring
    rw [h1, h2, hnorm]; ring
  · simp only [Matrix.transpose_apply, priorFactor_inl_inl, priorFactor_inl_inr,
      priorFactor_inr_inl, priorFactor_inr_inr, mul_zero, Finset.sum_const_zero, zero_add,
      priorCovariance_inl_inr, hv_eq]
    rw [Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  · simp only [Matrix.transpose_apply, priorFactor_inr_inl, priorFactor_inr_inr,
      priorFactor_inl_inl, priorFactor_inl_inr, zero_mul, Finset.sum_const_zero, zero_add,
      priorCovariance_inr_inl, hv_eq]
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      change T_u i m * T_z k r * -(T_u j m * (v s * T_z s r)) =
        -(T_u i m * T_u j m * (T_z k r * T_z s r * v s)); ring
  · simp only [Matrix.transpose_apply, priorFactor_inr_inl, priorFactor_inr_inr, mul_zero,
      Finset.sum_const_zero, zero_add, priorCovariance_inr_inr]
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by simp only [Matrix.transpose_apply]; ring

/-- Product of the Kronecker evaluation matrix `[I_{n_u}, I_{n_u} ⊗ zᵀ M_z]` with `T_θ`: the left
block is `T_u` and the right `(j, k)` column has `(i, (j, k))` entry
`T_u i j * (((z - z̃) ᵥ* M_z) ᵥ* T_z) k`. -/
theorem evalMatrix_mul_priorFactor [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z]
    (T_u : Matrix ι_u ι_u ℝ) (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde z : ι_z → ℝ) :
    evalMatrix M_z z * priorFactor T_u T_z M_z z_tilde =
      Matrix.of fun i p ↦ match p with
        | Sum.inl j => T_u i j
        | Sum.inr (j, k) => T_u i j * (((z - z_tilde) ᵥ* M_z) ᵥ* T_z) k := by
  ext i p; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases p with j | ⟨j, k⟩
  · simp [evalMatrix_inl, evalMatrix_inr, priorFactor_inl_inl, priorFactor_inr_inl,
      Matrix.one_apply]
  · simp only [evalMatrix_inl, evalMatrix_inr, priorFactor_inl_inr, priorFactor_inr_inr,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.of_apply]
    have hite : (∑ x : ι_u, ∑ y : ι_z, if i = x then (z ᵥ* M_z) y * (T_u x j * T_z y k) else 0) =
        T_u i j * ((z ᵥ* M_z) ᵥ* T_z) k := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.vecMul, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hite, Matrix.sub_vecMul, Matrix.sub_vecMul, Pi.sub_apply]; ring

/-- Action of the linear-operator block map `linOp` on `T_θ ω`: `L(T_θ ω) = T_u * L(ω) * T_zᵀ`. -/
theorem linOp_priorFactor_mulVec [Fintype ι_u] [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (ω : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    linOp ((priorFactor T_u T_z M_z z_tilde).mulVec ω) = T_u * linOp ω * T_zᵀ := by
  ext i l; rw [linOp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [priorFactor_inr_inl, priorFactor_inr_inr, zero_mul, Finset.sum_const_zero, zero_add,
    Matrix.mul_apply, Matrix.transpose_apply, linOp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private def blockSampleMatrix (a : ℝ) (T_u : Matrix ι_u ι_u ℝ) (w : ι_z → ℝ) :
    Matrix ι_u (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.of fun i p ↦ match p with | Sum.inl j => a * T_u i j | Sum.inr (j, k) => T_u i j * w k

private lemma blockSampleMatrix_mulVec [Fintype ι_u] [Fintype ι_z] (a : ℝ)
    (T_u : Matrix ι_u ι_u ℝ) (w : ι_z → ℝ) (ω : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    (blockSampleMatrix a T_u w).mulVec ω =
      a • T_u.mulVec (u0 ω) + T_u.mulVec ((linOp ω).mulVec w) := by
  ext i
  simp only [blockSampleMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u0_apply,
    linOp_apply, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Prior discrepancy sample evaluation identity for symmetric `M_z`:
`δ(z, T_θ ω) = T_u u₀(ω) + T_u L(ω) T_zᵀ M_z (z - z̃)`. -/
theorem delta_priorFactor_mulVec [Fintype ι_u] [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm)
    (z_tilde z : ι_z → ℝ) (ω : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z z ((priorFactor T_u T_z M_z z_tilde).mulVec ω) =
      T_u.mulVec (u0 ω) + (T_u * linOp ω * T_zᵀ * M_z).mulVec (z - z_tilde) := by
  classical
  have hL : evalMatrix M_z z * priorFactor T_u T_z M_z z_tilde =
      blockSampleMatrix 1 T_u (((z - z_tilde) ᵥ* M_z) ᵥ* T_z) := by
    rw [evalMatrix_mul_priorFactor]; ext i p; cases p <;> simp [blockSampleMatrix]
  have hw : ((z - z_tilde) ᵥ* M_z) ᵥ* T_z = T_zᵀ.mulVec (M_z.mulVec (z - z_tilde)) := by
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hMz_symm.eq]
  rw [delta_eq_evalMatrix_mulVec hMz_symm, Matrix.mulVec_mulVec, hL, blockSampleMatrix_mulVec,
    one_smul, hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Prior discrepancy increment identity along a perturbation `Δz`:
`δ(z̃ + Δz, T_θ ω) - δ(z̃, T_θ ω) = (T_u * L(ω) * T_zᵀ * M_z) Δz`. -/
theorem delta_add_sub_priorFactor_mulVec [Fintype ι_u] [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ)
    (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde Δz : ι_z → ℝ) (ω : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z (z_tilde + Δz) ((priorFactor T_u T_z M_z z_tilde).mulVec ω) -
        delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω) =
      (T_u * linOp ω * T_zᵀ * M_z).mulVec Δz := by
  rw [delta_add_sub, linOp_priorFactor_mulVec, Matrix.mulVec_mulVec]

end PriorFactor

/-! ### 2. Standard Gaussian quadratic integrability, expectation, and sample laws -/

section GaussianSampleLaws

private lemma blockSampleMatrix_mul_transpose {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z]
    (a : ℝ) (T_u : Matrix ι_u ι_u ℝ) (w : ι_z → ℝ) :
    blockSampleMatrix a T_u w * (blockSampleMatrix a T_u w)ᵀ =
      (a ^ 2 + w ⬝ᵥ w) • (T_u * T_uᵀ) := by
  ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [blockSampleMatrix, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : (∑ m : ι_u, (a * T_u i m) * (a * T_u j m)) = a ^ 2 * (T_u * T_uᵀ) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by simp only [Matrix.transpose_apply]; ring
  have h2 : (∑ m : ι_u, ∑ k : ι_z, (T_u i m * w k) * (T_u j m * w k)) =
      (w ⬝ᵥ w) * (T_u * T_uᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]; ring

private lemma diff_eq_blockSampleMatrix_mulVec {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z]
    (T_u : Matrix ι_u ι_u ℝ) (T_z M_z : Matrix ι_z ι_z ℝ) (z_tilde Δz : ι_z → ℝ)
    (ω : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    delta M_z (z_tilde + Δz) ((priorFactor T_u T_z M_z z_tilde).mulVec ω) -
        delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω) =
      (blockSampleMatrix 0 T_u (T_zᵀ.mulVec (M_z.mulVec Δz))).mulVec ω := by
  rw [delta_add_sub_priorFactor_mulVec, blockSampleMatrix_mulVec, zero_smul, zero_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma weightedNormSq_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    weightedNormSq M (A.mulVec x) = x ⬝ᵥ (Aᵀ * M * A).mulVec x := by
  rw [weightedNormSq_def]
  calc A.mulVec x ⬝ᵥ M.mulVec (A.mulVec x)
      = (x ᵥ* Aᵀ) ⬝ᵥ M.mulVec (A.mulVec x) := by
        rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = x ⬝ᵥ (Aᵀ * M * A).mulVec x := by
        rw [← Matrix.dotProduct_mulVec x Aᵀ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma map_stdGaussian_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L : Matrix ι κ ℝ) :
    (stdGaussian (EuclideanSpace ℝ κ)).map (fun ω ↦ WithLp.toLp 2 (L.mulVec ω.ofLp)) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) (L * Lᵀ) := by
  classical
  have hfun : (fun ω : EuclideanSpace ℝ κ ↦ WithLp.toLp 2 (L.mulVec ω.ofLp)) =
      fun ω ↦ L.toEuclideanLin ω + (0 : EuclideanSpace ℝ ι) := by
    funext ω; rw [add_zero]; ext i
    have happly : (L.toEuclideanLin ω).ofLp = L.mulVec ω.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L ω
    simp [happly]
  have hstd : stdGaussian (EuclideanSpace ℝ κ) = multivariateGaussian 0 1 := by
    simp [multivariateGaussian]
  rw [hfun, hstd, map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0, map_zero, zero_add,
    Matrix.mul_one]

/-- Bochner integrability of the weighted quadratic form `ω ↦ ‖A ω‖_M²` under the standard
Gaussian measure on `EuclideanSpace ℝ κ`. -/
theorem integrable_weightedNormSq_linear_stdGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) :
    Integrable (fun ω : EuclideanSpace ℝ κ ↦ weightedNormSq M (A.mulVec ω.ofLp))
      (stdGaussian (EuclideanSpace ℝ κ)) := by
  have hcoord (k : κ) :
      MemLp (fun ω : EuclideanSpace ℝ κ ↦ ω k) 2 (stdGaussian (EuclideanSpace ℝ κ)) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ κ))).continuousLinearMap_comp
        (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hpt (ω : EuclideanSpace ℝ κ) : weightedNormSq M (A.mulVec ω.ofLp) =
      ∑ j : κ, ∑ k : κ, (Aᵀ * M * A) j k * (ω k * ω j) := by
    rw [weightedNormSq_mulVec]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    change ω j * ((Aᵀ * M * A) j k * ω k) = (Aᵀ * M * A) j k * (ω k * ω j); ring
  simp_rw [hpt]
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    ((hcoord k).integrable_mul (hcoord j)).const_mul _

/-- Expectation of a quadratic form `ω ↦ ‖A ω‖_M² = (A ω)ᵀ M (A ω)` under a standard Gaussian
random vector `ω ~ N(0, I)` equals `(M * (A * Aᵀ)).trace`. -/
theorem integral_weightedNormSq_linear_stdGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) :
    ∫ ω : EuclideanSpace ℝ κ, weightedNormSq M (A.mulVec ω.ofLp)
        ∂(stdGaussian (EuclideanSpace ℝ κ)) = (M * (A * Aᵀ)).trace := by
  classical
  have hstd_eq : stdGaussian (EuclideanSpace ℝ κ) =
      multivariateGaussian (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ) := by
    simp [multivariateGaussian]
  have hmean : ∫ y : EuclideanSpace ℝ κ, y ∂(stdGaussian (EuclideanSpace ℝ κ)) = 0 := by
    rw [hstd_eq, integral_id_multivariateGaussian]
  have hcov : covMatrix (stdGaussian (EuclideanSpace ℝ κ)) = (1 : Matrix κ κ ℝ) := by
    rw [hstd_eq, covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
  have hquad (ω : EuclideanSpace ℝ κ) : weightedNormSq M (A.mulVec ω.ofLp) =
      ⟪(Aᵀ * M * A).toEuclideanLin (ω - ∫ y, y ∂(stdGaussian (EuclideanSpace ℝ κ))),
        ω - ∫ y, y ∂(stdGaussian (EuclideanSpace ℝ κ))⟫ := by
    rw [hmean, sub_zero, weightedNormSq_mulVec, dotProduct_comm, PiLp.inner_apply]
    have happly : ((Aᵀ * M * A).toEuclideanLin ω).ofLp = (Aᵀ * M * A).mulVec ω.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) (Aᵀ * M * A) ω
    simp only [RCLike.inner_apply, conj_trivial, happly, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp_rw [hquad]
  rw [integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (stdGaussian (EuclideanSpace ℝ κ)) IsGaussian.memLp_two_id (Aᵀ * M * A), hcov, Matrix.mul_one,
    Matrix.mul_assoc Aᵀ M A, Matrix.trace_mul_comm Aᵀ (M * A), Matrix.mul_assoc]

/-- Pushforward law of the prior parameter sample `ω ↦ T_θ ω` under the standard Gaussian measure
on `EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))`: for symmetric `M_z`, it equals the centred Gaussian
prior `N(0, W_θ⁻¹)` with `W_u⁻¹ = T_u T_uᵀ` and `W_z⁻¹ = T_z T_zᵀ`. -/
theorem law_priorFactor_stdGaussian {ι_u ι_z : Type*}
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z] [DecidableEq ι_z]
    (T_u : Matrix ι_u ι_u ℝ) (T_z : Matrix ι_z ι_z ℝ)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (z_tilde : ι_z → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))).map
        (fun ω ↦ WithLp.toLp 2 ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))
        (priorCovariance (T_u * T_uᵀ) (T_z * T_zᵀ) M_z z_tilde) := by
  rw [map_stdGaussian_mulVec, priorFactor_mul_transpose T_u T_z hMz_symm z_tilde]

/-- Pushforward law of `ω ↦ δ(z, T_θ ω)` under the standard Gaussian measure on
`EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))`: for symmetric `M_z`, it is the centred multivariate
Gaussian with covariance `(1 + (z - z̃)ᵀ M_z (T_z T_zᵀ) M_z (z - z̃)) • (T_u T_uᵀ)`. -/
theorem law_delta_priorFactor_stdGaussian {ι_u ι_z : Type*}
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ) (T_z : Matrix ι_z ι_z ℝ)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (z_tilde z : ι_z → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))).map
        (fun ω ↦ WithLp.toLp 2 (delta M_z z ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp))) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((1 + (z - z_tilde) ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec (z - z_tilde)) •
          (T_u * T_uᵀ)) := by
  set w : ι_z → ℝ := ((z - z_tilde) ᵥ* M_z) ᵥ* T_z
  have hL : evalMatrix M_z z * priorFactor T_u T_z M_z z_tilde = blockSampleMatrix 1 T_u w := by
    rw [evalMatrix_mul_priorFactor]; ext i p; cases p <;> simp [blockSampleMatrix, w]
  have hpt : (fun ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)) ↦
      WithLp.toLp 2 (delta M_z z ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp))) =
      fun ω ↦ WithLp.toLp 2 ((blockSampleMatrix 1 T_u w).mulVec ω.ofLp) := by
    funext ω; rw [delta_eq_evalMatrix_mulVec hMz_symm, Matrix.mulVec_mulVec, hL]
  have hww : w ⬝ᵥ w = (z - z_tilde) ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec (z - z_tilde) := by
    have hv : (z - z_tilde) ᵥ* M_z = M_z.mulVec (z - z_tilde) := by
      rw [← Matrix.mulVec_transpose, hMz_symm.eq]
    dsimp only [w]; rw [hv, ← Matrix.mulVec_transpose]
    exact dotProduct_transpose_mulVec_self T_z hMz_symm (z - z_tilde)
  rw [hpt, map_stdGaussian_mulVec, blockSampleMatrix_mul_transpose, one_pow, hww]

/-- Two-sample Gaussian equivalence for elliptic prior discrepancy samples: for `α_u ≥ 0`,
`α_z ≥ 0`, positive-semidefinite `M_u` and `M_z`, and symmetric `E_u` and `E_z`, with
`s_z = (z - z̃)ᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z (z - z̃)`, `T_u = √α_u E_u⁻¹ M_u^{1/2}`, and
`T_z = √α_z E_z⁻¹ M_z^{1/2}`, the pushforward law of `δ(z, T_θ ω)` under `ω ~ N(0, I)` equals the
pushforward law of `T_u ω₁ + (√α_z √s_z) • T_u ω₂` under `(ω₁, ω₂) ~ N(0, I)` on
`EuclideanSpace ℝ (ι_u ⊕ ι_u)`, and both equal `N(0, (1 + α_z * s_z) • ellipticCov α_u E_u M_u)`. -/
theorem law_delta_priorFactor_eq_twoSample_stdGaussian {ι_u ι_z : Type*}
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z] [DecidableEq ι_z]
    {α_u α_z : ℝ} (hα_u : 0 ≤ α_u) (hα_z : 0 ≤ α_z)
    {M_u E_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosSemidef) (hEu_symm : E_u.IsSymm)
    {M_z E_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosSemidef) (hEz_symm : E_z.IsSymm)
    (z_tilde z : ι_z → ℝ) :
    let s_z := (z - z_tilde) ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec (z - z_tilde)
    let T_u := ellipticFactor α_u E_u M_u
    let T_z := ellipticFactor α_z E_z M_z
    let μ_sample := (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))).map
      (fun ω ↦ WithLp.toLp 2 (delta M_z z ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp)))
    μ_sample = (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ ι_u))).map
      (fun ω ↦ WithLp.toLp 2 (T_u.mulVec (ω.ofLp ∘ Sum.inl) +
        (Real.sqrt α_z * Real.sqrt s_z) • T_u.mulVec (ω.ofLp ∘ Sum.inr))) ∧
      μ_sample = multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((1 + α_z * s_z) • ellipticCov α_u E_u M_u) := by
  intro s_z T_u T_z μ_sample
  have hMz_symm : M_z.IsSymm := hMz.isHermitian.isSymm
  have hTu : T_u * T_uᵀ = ellipticCov α_u E_u M_u := ellipticFactor_mul_transpose hα_u hEu_symm hMu
  have hTz : T_z * T_zᵀ = ellipticCov α_z E_z M_z := ellipticFactor_mul_transpose hα_z hEz_symm hMz
  have hsz_nonneg : 0 ≤ s_z := by
    rw [show s_z = weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec (z - z_tilde)) by
      simpa [s_z, ellipticCov_def, Matrix.mul_assoc] using
        quadForm_ellipticCov 1 hEz_symm hMz_symm (z - z_tilde)]
    exact weightedNormSq_nonneg hMz _
  have hquad_z : (z - z_tilde) ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec (z - z_tilde) = α_z * s_z := by
    rw [hTz, ellipticCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]; simp only [s_z, Matrix.mul_assoc]
  have hlhs : μ_sample =
      multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((1 + α_z * s_z) • ellipticCov α_u E_u M_u) := by
    dsimp only [μ_sample]
    rw [law_delta_priorFactor_stdGaussian T_u T_z hMz_symm z_tilde z, hquad_z, hTu]
  set c : ℝ := Real.sqrt α_z * Real.sqrt s_z
  let R : Matrix ι_u (ι_u ⊕ ι_u) ℝ :=
    Matrix.of fun i p ↦ match p with | Sum.inl j => T_u i j | Sum.inr j => c * T_u i j
  have hpt2 : (fun ω : EuclideanSpace ℝ (ι_u ⊕ ι_u) ↦
      WithLp.toLp 2 (T_u.mulVec (ω.ofLp ∘ Sum.inl) + c • T_u.mulVec (ω.ofLp ∘ Sum.inr))) =
      fun ω ↦ WithLp.toLp 2 (R.mulVec ω.ofLp) := by
    funext ω; congr 1; ext i
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Function.comp_apply, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs : (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ ι_u))).map
      (fun ω ↦ WithLp.toLp 2 (T_u.mulVec (ω.ofLp ∘ Sum.inl) + c • T_u.mulVec (ω.ofLp ∘ Sum.inr))) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((1 + α_z * s_z) • ellipticCov α_u E_u M_u) := by
    rw [hpt2, map_stdGaussian_mulVec R]; congr 1
    have hc_sq : c ^ 2 = α_z * s_z := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt hα_z, Real.sq_sqrt hsz_nonneg]
    have hRRt : R * Rᵀ = (1 + c ^ 2) • (T_u * T_uᵀ) := by
      ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [R, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : (∑ m : ι_u, T_u i m * T_u j m) = (T_u * T_uᵀ) i j := by
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      have h2 : (∑ m : ι_u, (c * T_u i m) * (c * T_u j m)) = c ^ 2 * (T_u * T_uᵀ) i j := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by simp only [Matrix.transpose_apply]; ring
      rw [h1, h2]; ring
    rw [hRRt, hc_sq, hTu]
  exact ⟨hlhs.trans hrhs.symm, hlhs⟩

/-- Pushforward law of the prior discrepancy increment `δ(z̃ + Δz, T_θ ω) - δ(z̃, T_θ ω)` under
`ω ~ N(0, I)` for symmetric `M_z`: `N(0, (Δzᵀ M_z (T_z T_zᵀ) M_z Δz) • (T_u T_uᵀ))`. -/
theorem law_delta_diff_priorFactor_stdGaussian {ι_u ι_z : Type*}
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z] (T_u : Matrix ι_u ι_u ℝ) (T_z : Matrix ι_z ι_z ℝ)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (z_tilde Δz : ι_z → ℝ) :
    (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))).map (fun ω ↦ WithLp.toLp 2
        (delta M_z (z_tilde + Δz) ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp) -
          delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp))) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((Δz ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec Δz) • (T_u * T_uᵀ)) := by
  have hpt : (fun ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)) ↦ WithLp.toLp 2
      (delta M_z (z_tilde + Δz) ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp) -
        delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp))) =
      fun ω ↦ WithLp.toLp 2
        ((blockSampleMatrix 0 T_u (T_zᵀ.mulVec (M_z.mulVec Δz))).mulVec ω.ofLp) := by
    funext ω; rw [diff_eq_blockSampleMatrix_mulVec]
  rw [hpt, map_stdGaussian_mulVec, blockSampleMatrix_mul_transpose, zero_pow two_ne_zero, zero_add,
    dotProduct_transpose_mulVec_self T_z hMz_symm Δz]

/-- Single-sample Gaussian equivalence for elliptic prior discrepancy increments: for `α_u ≥ 0`,
`α_z ≥ 0`, positive-semidefinite `M_u` and `M_z`, and symmetric `E_u` and `E_z`, with
`s_Δz = Δzᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz`, `T_u = √α_u E_u⁻¹ M_u^{1/2}`, and
`T_z = √α_z E_z⁻¹ M_z^{1/2}`, the pushforward law of `δ(z̃ + Δz, T_θ ω) - δ(z̃, T_θ ω)` under
`ω ~ N(0, I)` equals that of `(√α_z √s_Δz) • T_u ω_u` under `ω_u ~ N(0, I)`, both equal
`N(0, (α_z * s_Δz) • ellipticCov α_u E_u M_u)`, and `s_Δz = ‖E_z⁻¹ M_z Δz‖_{M_z}²`. -/
theorem law_delta_diff_eq_singleSample_stdGaussian {ι_u ι_z : Type*}
    [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z] [DecidableEq ι_z]
    {α_u α_z : ℝ} (hα_u : 0 ≤ α_u) (hα_z : 0 ≤ α_z)
    {M_u E_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosSemidef) (hEu_symm : E_u.IsSymm)
    {M_z E_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosSemidef) (hEz_symm : E_z.IsSymm)
    (z_tilde Δz : ι_z → ℝ) :
    let s_Δz := Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz
    let T_u := ellipticFactor α_u E_u M_u
    let T_z := ellipticFactor α_z E_z M_z
    let μ_diff := (stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))).map (fun ω ↦ WithLp.toLp 2
      (delta M_z (z_tilde + Δz) ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp) -
        delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp)))
    μ_diff = (stdGaussian (EuclideanSpace ℝ ι_u)).map
      (fun ω_u ↦ WithLp.toLp 2 ((Real.sqrt α_z * Real.sqrt s_Δz) • T_u.mulVec ω_u.ofLp)) ∧
      μ_diff = multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((α_z * s_Δz) • ellipticCov α_u E_u M_u) ∧
      s_Δz = weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec Δz) := by
  intro s_Δz T_u T_z μ_diff
  have hMz_symm : M_z.IsSymm := hMz.isHermitian.isSymm
  have hTu : T_u * T_uᵀ = ellipticCov α_u E_u M_u := ellipticFactor_mul_transpose hα_u hEu_symm hMu
  have hTz : T_z * T_zᵀ = ellipticCov α_z E_z M_z := ellipticFactor_mul_transpose hα_z hEz_symm hMz
  have hs_eq : s_Δz = weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec Δz) := by
    simpa [s_Δz, ellipticCov_def, Matrix.mul_assoc] using
      quadForm_ellipticCov 1 hEz_symm hMz_symm Δz
  have hs_nonneg : 0 ≤ s_Δz := by rw [hs_eq]; exact weightedNormSq_nonneg hMz _
  have hquad_Δz : Δz ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec Δz = α_z * s_Δz := by
    rw [hTz, ellipticCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]; simp only [s_Δz, Matrix.mul_assoc]
  have hlhs : μ_diff =
      multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((α_z * s_Δz) • ellipticCov α_u E_u M_u) := by
    dsimp only [μ_diff]
    rw [law_delta_diff_priorFactor_stdGaussian T_u T_z hMz_symm z_tilde Δz, hquad_Δz, hTu]
  set c : ℝ := Real.sqrt α_z * Real.sqrt s_Δz
  have hpt2 : (fun ω_u : EuclideanSpace ℝ ι_u ↦ WithLp.toLp 2 (c • T_u.mulVec ω_u.ofLp)) =
      fun ω_u ↦ WithLp.toLp 2 ((c • T_u).mulVec ω_u.ofLp) := by
    funext ω_u; simp [Matrix.smul_mulVec]
  have hrhs : (stdGaussian (EuclideanSpace ℝ ι_u)).map
      (fun ω_u ↦ WithLp.toLp 2 (c • T_u.mulVec ω_u.ofLp)) =
      multivariateGaussian (0 : EuclideanSpace ℝ ι_u)
        ((α_z * s_Δz) • ellipticCov α_u E_u M_u) := by
    rw [hpt2, map_stdGaussian_mulVec (c • T_u)]; congr 1
    have hc_sq : c ^ 2 = α_z * s_Δz := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt hα_z, Real.sq_sqrt hs_nonneg]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hc_sq, hTu]
  exact ⟨hlhs.trans hrhs.symm, hlhs, hs_eq⟩

end GaussianSampleLaws

/-! ### 3. State variance initialization `α_u` and expected discrepancy increment ratio -/

section StateVarianceAndRatio

variable {ι_u ι_z : Type*} [Fintype ι_u] [Fintype ι_z]

/-- Pointwise quadratic form of the prior discrepancy at `z̃` for symmetric `M_z`:
`‖δ(z̃, T_θ ω)‖_{M_u}² = u₀(ω)ᵀ (T_uᵀ M_u T_u) u₀(ω)`. -/
theorem weightedNormSq_delta_at_zTilde_priorFactor (M_u T_u : Matrix ι_u ι_u ℝ)
    (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm)
    (z_tilde : ι_z → ℝ) (ω : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    weightedNormSq M_u (delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω)) =
      u0 ω ⬝ᵥ (T_uᵀ * M_u * T_u).mulVec (u0 ω) := by
  rw [delta_priorFactor_mulVec T_u T_z hMz_symm z_tilde z_tilde ω, sub_self, Matrix.mulVec_zero,
    add_zero, weightedNormSq_mulVec]

/-- Expected `M_u`-weighted squared norm of the prior discrepancy at `z̃` for symmetric `M_z`:
`𝔼[‖δ(z̃, T_θ ω)‖_{M_u}²] = Tr_{M_u}(T_u T_uᵀ)`. -/
theorem integral_delta_at_zTilde_weightedNormSq (M_u T_u : Matrix ι_u ι_u ℝ)
    (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm)
    (z_tilde : ι_z → ℝ) :
    ∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)),
        weightedNormSq M_u (delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))) =
      weightedTrace M_u (T_u * T_uᵀ) := by
  have hpt (ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))) :
      delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp) =
        (blockSampleMatrix 1 T_u (0 : ι_z → ℝ)).mulVec ω.ofLp := by
    rw [delta_priorFactor_mulVec T_u T_z hMz_symm z_tilde z_tilde ω.ofLp, sub_self,
      Matrix.mulVec_zero, add_zero, blockSampleMatrix_mulVec, one_smul, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero]
  simp_rw [hpt]
  rw [integral_weightedNormSq_linear_stdGaussian, blockSampleMatrix_mul_transpose, one_pow,
    dotProduct_zero, add_zero, one_smul, weightedTrace_def]

/-- Cyclic trace identity `Tr₂(M_u^{1/2} (E_u⁻¹ M_u E_u⁻¹) M_u^{1/2}) = Tr_{M_u}(E_u⁻¹ M_u E_u⁻¹)`
for positive-semidefinite `M_u`. -/
theorem trace_sqrt_elliptic_eq_weightedTrace [DecidableEq ι_u]
    {M_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosSemidef) (E_u : Matrix ι_u ι_u ℝ) :
    (CFC.sqrt M_u * (E_u⁻¹ * M_u * E_u⁻¹) * CFC.sqrt M_u).trace =
      weightedTrace M_u (E_u⁻¹ * M_u * E_u⁻¹) := by
  have hS_symm : (CFC.sqrt M_u)ᵀ = CFC.sqrt M_u := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M_u)).isHermitian.eq
  have hSS : CFC.sqrt M_u * CFC.sqrt M_u = M_u := by
    simpa [hS_symm] using hMu.sqrt_mul_transpose_sqrt
  rw [Matrix.trace_mul_comm _ (CFC.sqrt M_u), ← Matrix.mul_assoc, hSS, weightedTrace_def]

/-- Expected `M_u`-weighted squared norm at `z̃` for elliptic state covariance
`W_u⁻¹ = α_u E_u⁻¹ M_u E_u⁻¹`: `𝔼[‖δ(z̃, T_θ ω)‖_{M_u}²] = α_u Tr_{M_u}(E_u⁻¹ M_u E_u⁻¹)`. -/
theorem integral_delta_at_zTilde_weightedNormSq_elliptic [DecidableEq ι_u] {α_u : ℝ}
    (hα_u : 0 ≤ α_u) {M_u E_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosSemidef) (hEu_symm : E_u.IsSymm)
    (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm)
    (z_tilde : ι_z → ℝ) :
    ∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)), weightedNormSq M_u
        (delta M_z z_tilde
          ((priorFactor (ellipticFactor α_u E_u M_u) T_z M_z z_tilde).mulVec ω.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))) =
      α_u * weightedTrace M_u (E_u⁻¹ * M_u * E_u⁻¹) := by
  rw [integral_delta_at_zTilde_weightedNormSq M_u _ T_z hMz_symm z_tilde,
    ellipticFactor_mul_transpose hα_u hEu_symm hMu, ellipticCov_def, weightedTrace_smul]

/-- State variance hyperparameter initialization `α_u = ‖d₁‖_{M_u}² / Tr_{M_u}(E_u⁻¹ M_u E_u⁻¹)`
calibrating the expected squared discrepancy norm at `z̃` to a discrepancy observation `d₁`. -/
noncomputable def initAlphaU [DecidableEq ι_u] (M_u E_u : Matrix ι_u ι_u ℝ) (d₁ : ι_u → ℝ) : ℝ :=
  weightedNormSq M_u d₁ / weightedTrace M_u (E_u⁻¹ * M_u * E_u⁻¹)

theorem initAlphaU_def [DecidableEq ι_u] (M_u E_u : Matrix ι_u ι_u ℝ) (d₁ : ι_u → ℝ) :
    initAlphaU M_u E_u d₁ = weightedNormSq M_u d₁ / weightedTrace M_u (E_u⁻¹ * M_u * E_u⁻¹) := by
  rfl

/-- Strict positivity of `initAlphaU M_u E_u d₁` on a nonempty state index type when `M_u` is
positive definite, `E_u` is symmetric and nonsingular, and `d₁ ≠ 0`. -/
theorem initAlphaU_pos [Nonempty ι_u] [DecidableEq ι_u] {M_u E_u : Matrix ι_u ι_u ℝ}
    (hMu : M_u.PosDef) (hEu_symm : E_u.IsSymm) (hEu_unit : IsUnit E_u.det)
    {d₁ : ι_u → ℝ} (hd₁ : d₁ ≠ 0) : 0 < initAlphaU M_u E_u d₁ := by
  have htr_pos : 0 < weightedTrace M_u (E_u⁻¹ * M_u * E_u⁻¹) := by
    simpa [ellipticCov_def] using weightedTrace_ellipticCov_pos zero_lt_one hEu_symm hEu_unit hMu
  rw [initAlphaU_def]; exact div_pos (weightedNormSq_pos hMu hd₁) htr_pos

/-- Exact moment-matching identity for `initAlphaU`: on a nonempty state index type with
positive-definite `M_u`, symmetric nonsingular `E_u`, and symmetric `M_z`, setting
`α_u = initAlphaU M_u E_u d₁` yields `𝔼[‖δ(z̃, T_θ ω)‖_{M_u}²] = ‖d₁‖_{M_u}²`. -/
theorem integral_delta_at_zTilde_eq_dataNormSq [Nonempty ι_u] [DecidableEq ι_u]
    {M_u E_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosDef) (hEu_symm : E_u.IsSymm)
    (hEu_unit : IsUnit E_u.det) (T_z : Matrix ι_z ι_z ℝ) {M_z : Matrix ι_z ι_z ℝ}
    (hMz_symm : M_z.IsSymm) (z_tilde : ι_z → ℝ) (d₁ : ι_u → ℝ) :
    ∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)), weightedNormSq M_u
        (delta M_z z_tilde
          ((priorFactor (ellipticFactor (initAlphaU M_u E_u d₁) E_u M_u) T_z M_z z_tilde).mulVec
            ω.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))) = weightedNormSq M_u d₁ := by
  have htr_pos : 0 < weightedTrace M_u (E_u⁻¹ * M_u * E_u⁻¹) := by
    simpa [ellipticCov_def] using weightedTrace_ellipticCov_pos zero_lt_one hEu_symm hEu_unit hMu
  have hα_nonneg : 0 ≤ initAlphaU M_u E_u d₁ := by
    rw [initAlphaU_def]; exact div_nonneg (weightedNormSq_nonneg hMu.posSemidef d₁) htr_pos.le
  rw [integral_delta_at_zTilde_weightedNormSq_elliptic hα_nonneg hMu.posSemidef hEu_symm T_z
    hMz_symm z_tilde, initAlphaU_def, div_mul_cancel₀ _ htr_pos.ne']

/-- Kronecker trace identity
`Tr((T_uᵀ M_u T_u) ⊗ (T_zᵀ M_z Δz Δzᵀ M_z T_z)) = Tr_{M_u}(T_u T_uᵀ) *
  (Δzᵀ M_z (T_z T_zᵀ) M_z Δz)` for symmetric `M_z`. -/
theorem trace_kronecker_delta_diff (M_u T_u : Matrix ι_u ι_u ℝ) (T_z : Matrix ι_z ι_z ℝ)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (Δz : ι_z → ℝ) :
    ((T_uᵀ * M_u * T_u) ⊗ₖ (T_zᵀ * M_z * Matrix.vecMulVec Δz Δz * M_z * T_z)).trace =
      weightedTrace M_u (T_u * T_uᵀ) * (Δz ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec Δz) := by
  rw [Matrix.trace_kronecker]; congr 1
  · rw [Matrix.mul_assoc T_uᵀ M_u T_u, Matrix.trace_mul_comm T_uᵀ (M_u * T_u), Matrix.mul_assoc,
      weightedTrace_def]
  · set v : ι_z → ℝ := M_z.mulVec Δz
    have h1 : M_z * Matrix.vecMulVec Δz Δz * M_z = Matrix.vecMulVec v v := by
      ext r s
      simp only [Matrix.vecMulVec_apply, v, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hMz_symm.apply a s]; ring
    have h2 : T_zᵀ * Matrix.vecMulVec v v * T_z =
        Matrix.vecMulVec (T_zᵀ.mulVec v) (T_zᵀ.mulVec v) := by
      ext k₁ k₂
      simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hassoc : T_zᵀ * M_z * Matrix.vecMulVec Δz Δz * M_z * T_z =
        T_zᵀ * (M_z * Matrix.vecMulVec Δz Δz * M_z) * T_z := by simp only [Matrix.mul_assoc]
    have htr : (Matrix.vecMulVec (T_zᵀ.mulVec v) (T_zᵀ.mulVec v)).trace =
        (T_zᵀ.mulVec v) ⬝ᵥ (T_zᵀ.mulVec v) := by
      simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
    rw [hassoc, h1, h2, htr, dotProduct_transpose_mulVec_self T_z hMz_symm Δz]

/-- Expected `M_u`-weighted squared norm of a prior discrepancy increment for symmetric `M_z`:
`𝔼[‖δ(z̃ + Δz, T_θ ω) - δ(z̃, T_θ ω)‖_{M_u}²] =
  Tr_{M_u}(T_u T_uᵀ) * (Δzᵀ M_z (T_z T_zᵀ) M_z Δz)`. -/
theorem integral_delta_diff_weightedNormSq (M_u T_u : Matrix ι_u ι_u ℝ) (T_z : Matrix ι_z ι_z ℝ)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (z_tilde Δz : ι_z → ℝ) :
    ∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)), weightedNormSq M_u
        (delta M_z (z_tilde + Δz) ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp) -
          delta M_z z_tilde ((priorFactor T_u T_z M_z z_tilde).mulVec ω.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)))) =
      weightedTrace M_u (T_u * T_uᵀ) * (Δz ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec Δz) := by
  simp_rw [diff_eq_blockSampleMatrix_mulVec]
  rw [integral_weightedNormSq_linear_stdGaussian, blockSampleMatrix_mul_transpose,
    zero_pow two_ne_zero, zero_add, dotProduct_transpose_mulVec_self T_z hMz_symm Δz,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, weightedTrace_def, mul_comm]

/-- Expected squared discrepancy increment ratio for squared-inverse elliptic prior covariances:
on a nonempty state index type with `α_u > 0`, `α_z ≥ 0`, positive-definite `M_u`, symmetric
nonsingular `E_u`, positive-semidefinite `M_z`, and symmetric `E_z`, setting
`T_u = √α_u E_u⁻¹ M_u^{1/2}`, `T_z = √α_z E_z⁻¹ M_z^{1/2}`, and `T_θ = priorFactor T_u T_z M_z z̃`,
the expected squared discrepancy norm at `z̃` is strictly positive and the normalized expected
squared increment norm equals `α_z * (Δzᵀ M_z E_z⁻¹ M_z E_z⁻¹ M_z Δz)`. -/
theorem ratio_expected_delta_diff_weightedNormSq [Nonempty ι_u] [DecidableEq ι_u] [DecidableEq ι_z]
    {α_u α_z : ℝ} (hα_u : 0 < α_u) (hα_z : 0 ≤ α_z)
    {M_u E_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosDef) (hEu_symm : E_u.IsSymm)
    (hEu_unit : IsUnit E_u.det)
    {M_z E_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosSemidef) (hEz_symm : E_z.IsSymm)
    (z_tilde Δz : ι_z → ℝ) :
    let T_u := ellipticFactor α_u E_u M_u
    let T_z := ellipticFactor α_z E_z M_z
    let T_θ := priorFactor T_u T_z M_z z_tilde
    0 < (∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)),
        weightedNormSq M_u (delta M_z z_tilde (T_θ.mulVec ω.ofLp))
        ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))))) ∧
      (∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)), weightedNormSq M_u
          (delta M_z (z_tilde + Δz) (T_θ.mulVec ω.ofLp) - delta M_z z_tilde (T_θ.mulVec ω.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))))) /
        (∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)),
          weightedNormSq M_u (delta M_z z_tilde (T_θ.mulVec ω.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))))) =
        α_z * (Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz) := by
  intro T_u T_z T_θ
  have hMz_symm : M_z.IsSymm := hMz.isHermitian.isSymm
  have hTu : T_u * T_uᵀ = ellipticCov α_u E_u M_u :=
    ellipticFactor_mul_transpose hα_u.le hEu_symm hMu.posSemidef
  have hTz : T_z * T_zᵀ = ellipticCov α_z E_z M_z :=
    ellipticFactor_mul_transpose hα_z hEz_symm hMz
  have htr_pos : 0 < weightedTrace M_u (ellipticCov α_u E_u M_u) :=
    weightedTrace_ellipticCov_pos hα_u hEu_symm hEu_unit hMu
  have hden : (∫ ω : EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z)),
      weightedNormSq M_u (delta M_z z_tilde (T_θ.mulVec ω.ofLp))
      ∂(stdGaussian (EuclideanSpace ℝ (ι_u ⊕ (ι_u × ι_z))))) =
      weightedTrace M_u (ellipticCov α_u E_u M_u) := by
    rw [integral_delta_at_zTilde_weightedNormSq M_u T_u T_z hMz_symm z_tilde, hTu]
  refine ⟨by rwa [hden], ?_⟩
  rw [integral_delta_diff_weightedNormSq M_u T_u T_z hMz_symm z_tilde Δz, hden, hTu, hTz,
    mul_div_cancel_left₀ _ htr_pos.ne', ellipticCov_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [Matrix.mul_assoc]

end StateVarianceAndRatio

end Papers.arxiv_2504_19812
