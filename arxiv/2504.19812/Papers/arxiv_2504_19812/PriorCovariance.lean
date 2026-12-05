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

public import Papers.arxiv_2504_19812.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gaussian Prior Precision, Closed-Form Covariance, and Weighted Trace Decomposition

This module formalizes the localized affine-operator Gaussian prior precision matrix `W_θ`, its
exact closed-form block-Kronecker inverse `W_θ⁻¹`, positive definiteness of `W_θ`, `W_θ⁻¹`, and
`M_θ`, and the exact `M_θ`-weighted trace decomposition in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) for Joseph Hart, Bart van Bloemen Waanders,
Jixian Li, Timbwaoga A. J. Ouermi, and Chris R. Johnson, *Hyper-differential sensitivity analysis
with respect to model discrepancy: Prior distributions* (`arXiv:2504.19812`,
`main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.priorPrecision`, `Papers.arxiv-2504.19812.priorCovariance`: localized
  block-Kronecker prior precision matrix `W_θ` and closed-form prior covariance `W_θ⁻¹`.
* `Papers.arxiv-2504.19812.weightedNormSq_priorPrecision`: exact identity between the localized
  affine-operator norm `‖δ(z̃, θ)‖_{W_u}² + ‖L(θ) M_z‖²_{ℒ(M_z W_z⁻¹ M_z, W_u)}` and `θᵀ W_θ θ`.
* `Papers.arxiv-2504.19812.priorPrecision_mul_priorCovariance`,
  `Papers.arxiv-2504.19812.priorPrecision_inv_eq_priorCovariance`,
  `Papers.arxiv-2504.19812.posDef_priorPrecision`,
  `Papers.arxiv-2504.19812.posDef_priorCovariance`,
  `Papers.arxiv-2504.19812.posDef_paramMass`: exact block inversion `W_θ W_θ⁻¹ = I` and positive
  definiteness of `W_θ`, `W_θ⁻¹`, and `M_θ`.
* `Papers.arxiv-2504.19812.weightedTrace_priorCovariance`: exact `M_θ`-weighted trace formula
  `Tr_{M_θ}(W_θ⁻¹) = (1 + z̃ᵀ M_z W_z⁻¹ M_z z̃ + Tr_{M_z}(W_z⁻¹)) * Tr_{M_u}(W_u⁻¹)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`):
* Section 3.2 (`eqn:discrepancy_norm`, `eqn:W_theta`, lines 283–310): `priorPrecision`,
  `priorCovariance`, `weightedNormSq_priorPrecision`, `priorPrecision_mul_priorCovariance`,
  `priorPrecision_inv_eq_priorCovariance`, `posDef_priorPrecision`, `posDef_priorCovariance`,
  `priorModel_fin2_witness`.
* Section 3.3 / Appendix B (`proof_thm:trace_class_cov`, line 769):
  `weightedTrace_priorCovariance`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19812

open scoped Matrix Kronecker

section PriorCovariance

variable {ι_u ι_z : Type*}

private lemma sum_comm_quad' [Fintype ι_u] [Fintype ι_z]
    (f : ι_u → ι_z → ι_u → ι_z → ℝ) :
    (∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, ∑ l : ι_z, f i k j l) =
      ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u, f i k j l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Localized prior precision matrix `W_θ` with blocks `W_u`, `W_u ⊗ z̃ᵀ M_z`, `W_u ⊗ M_z z̃`, and
`W_u ⊗ (W_z + M_z z̃ z̃ᵀ M_z)`. -/
def priorPrecision [Fintype ι_z] (W_u : Matrix ι_u ι_u ℝ) (W_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) :
    Matrix (ι_u ⊕ (ι_u × ι_z)) (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.fromBlocks
    W_u
    (Matrix.of fun i (j, k) ↦ W_u i j * (M_z.mulVec z_tilde) k)
    (Matrix.of fun (i, k) j ↦ W_u i j * (M_z.mulVec z_tilde) k)
    (W_u ⊗ₖ (W_z + Matrix.vecMulVec (M_z.mulVec z_tilde) (M_z.mulVec z_tilde)))

theorem priorPrecision_def [Fintype ι_z] (W_u : Matrix ι_u ι_u ℝ) (W_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) :
    priorPrecision W_u W_z M_z z_tilde =
      Matrix.fromBlocks
        W_u
        (Matrix.of fun i (j, k) ↦ W_u i j * (M_z.mulVec z_tilde) k)
        (Matrix.of fun (i, k) j ↦ W_u i j * (M_z.mulVec z_tilde) k)
        (W_u ⊗ₖ (W_z + Matrix.vecMulVec (M_z.mulVec z_tilde) (M_z.mulVec z_tilde))) := by rfl

@[simp, grind =]
theorem priorPrecision_inl_inl [Fintype ι_z] (W_u : Matrix ι_u ι_u ℝ) (W_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) (i j : ι_u) :
    priorPrecision W_u W_z M_z z_tilde (Sum.inl i) (Sum.inl j) = W_u i j := by rfl

@[simp, grind =]
theorem priorPrecision_inl_inr [Fintype ι_z] (W_u : Matrix ι_u ι_u ℝ) (W_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) (i j : ι_u) (k : ι_z) :
    priorPrecision W_u W_z M_z z_tilde (Sum.inl i) (Sum.inr (j, k)) =
      W_u i j * (M_z.mulVec z_tilde) k := by rfl

@[simp, grind =]
theorem priorPrecision_inr_inl [Fintype ι_z] (W_u : Matrix ι_u ι_u ℝ) (W_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) (i j : ι_u) (k : ι_z) :
    priorPrecision W_u W_z M_z z_tilde (Sum.inr (i, k)) (Sum.inl j) =
      W_u i j * (M_z.mulVec z_tilde) k := by rfl

@[simp, grind =]
theorem priorPrecision_inr_inr [Fintype ι_z] (W_u : Matrix ι_u ι_u ℝ) (W_z M_z : Matrix ι_z ι_z ℝ)
    (z_tilde : ι_z → ℝ) (i j : ι_u) (k l : ι_z) :
    priorPrecision W_u W_z M_z z_tilde (Sum.inr (i, k)) (Sum.inr (j, l)) =
      W_u i j * (W_z k l + (M_z.mulVec z_tilde) k * (M_z.mulVec z_tilde) l) := by rfl

/-- Closed-form prior covariance matrix `W_θ⁻¹` with blocks `(1 + z̃ᵀ M_z W_z⁻¹ M_z z̃) W_u⁻¹`,
`-W_u⁻¹ ⊗ z̃ᵀ M_z W_z⁻¹`, `-W_u⁻¹ ⊗ W_z⁻¹ M_z z̃`, and `W_u⁻¹ ⊗ W_z⁻¹`. -/
def priorCovariance [Fintype ι_z] (W_u_inv : Matrix ι_u ι_u ℝ)
    (W_z_inv M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) :
    Matrix (ι_u ⊕ (ι_u × ι_z)) (ι_u ⊕ (ι_u × ι_z)) ℝ :=
  Matrix.fromBlocks
    ((1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) • W_u_inv)
    (Matrix.of fun i (j, k) ↦ -(W_u_inv i j * ((z_tilde ᵥ* M_z) ᵥ* W_z_inv) k))
    (Matrix.of fun (i, k) j ↦ -(W_u_inv i j * (W_z_inv.mulVec (M_z.mulVec z_tilde)) k))
    (W_u_inv ⊗ₖ W_z_inv)

theorem priorCovariance_def [Fintype ι_z] (W_u_inv : Matrix ι_u ι_u ℝ)
    (W_z_inv M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) :
    priorCovariance W_u_inv W_z_inv M_z z_tilde =
      Matrix.fromBlocks
        ((1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) • W_u_inv)
        (Matrix.of fun i (j, k) ↦ -(W_u_inv i j * ((z_tilde ᵥ* M_z) ᵥ* W_z_inv) k))
        (Matrix.of fun (i, k) j ↦ -(W_u_inv i j * (W_z_inv.mulVec (M_z.mulVec z_tilde)) k))
        (W_u_inv ⊗ₖ W_z_inv) := by rfl

@[simp, grind =]
theorem priorCovariance_inl_inl [Fintype ι_z] (W_u_inv : Matrix ι_u ι_u ℝ)
    (W_z_inv M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) :
    priorCovariance W_u_inv W_z_inv M_z z_tilde (Sum.inl i) (Sum.inl j) =
      (1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) * W_u_inv i j := by rfl

@[simp, grind =]
theorem priorCovariance_inl_inr [Fintype ι_z] (W_u_inv : Matrix ι_u ι_u ℝ)
    (W_z_inv M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) (k : ι_z) :
    priorCovariance W_u_inv W_z_inv M_z z_tilde (Sum.inl i) (Sum.inr (j, k)) =
      -(W_u_inv i j * ((z_tilde ᵥ* M_z) ᵥ* W_z_inv) k) := by rfl

@[simp, grind =]
theorem priorCovariance_inr_inl [Fintype ι_z] (W_u_inv : Matrix ι_u ι_u ℝ)
    (W_z_inv M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) (k : ι_z) :
    priorCovariance W_u_inv W_z_inv M_z z_tilde (Sum.inr (i, k)) (Sum.inl j) =
      -(W_u_inv i j * (W_z_inv.mulVec (M_z.mulVec z_tilde)) k) := by rfl

@[simp, grind =]
theorem priorCovariance_inr_inr [Fintype ι_z] (W_u_inv : Matrix ι_u ι_u ℝ)
    (W_z_inv M_z : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) (i j : ι_u) (k l : ι_z) :
    priorCovariance W_u_inv W_z_inv M_z z_tilde (Sum.inr (i, k)) (Sum.inr (j, l)) =
      W_u_inv i j * W_z_inv k l := by rfl

/-- Exact localized norm identity: for symmetric `W_u` and symmetric nonsingular `W_z` and `M_z`,
`‖δ(z̃, θ)‖_{W_u}² + ‖L(θ) M_z‖²_{ℒ(M_z W_z⁻¹ M_z, W_u)} = θᵀ W_θ θ`. -/
theorem weightedNormSq_priorPrecision [Fintype ι_u] [Fintype ι_z] [DecidableEq ι_z]
    {W_u : Matrix ι_u ι_u ℝ} (hWu_symm : W_u.IsSymm)
    {W_z M_z : Matrix ι_z ι_z ℝ} (hWz_symm : W_z.IsSymm) (hWz_unit : IsUnit W_z.det)
    (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    (z_tilde : ι_z → ℝ) (θ : ι_u ⊕ (ι_u × ι_z) → ℝ) :
    weightedNormSq W_u (delta M_z z_tilde θ) +
        schatten2NormSq (M_z * W_z⁻¹ * M_z) W_u (linOp θ * M_z) =
      weightedNormSq (priorPrecision W_u W_z M_z z_tilde) θ := by
  let v : ι_z → ℝ := M_z.mulVec z_tilde
  have hinv : (M_z * W_z⁻¹ * M_z)⁻¹ = M_z⁻¹ * W_z * M_z⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hWz_unit,
      Matrix.mul_assoc]
  have hschatten :
      schatten2NormSq (M_z * W_z⁻¹ * M_z) W_u (linOp θ * M_z) =
        ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
          θ (Sum.inr (i, k)) * W_u i j * θ (Sum.inr (j, l)) * W_z k l := by
    rw [schatten2NormSq_def, hinv, Matrix.transpose_mul, hMz_symm.eq]
    have hsimp : M_z⁻¹ * W_z * M_z⁻¹ * (M_z * (linOp θ)ᵀ) * W_u * (linOp θ * M_z) =
        M_z⁻¹ * (W_z * (linOp θ)ᵀ * W_u * linOp θ) * M_z := by
      calc M_z⁻¹ * W_z * M_z⁻¹ * (M_z * (linOp θ)ᵀ) * W_u * (linOp θ * M_z)
          = M_z⁻¹ * W_z * (M_z⁻¹ * M_z) * (linOp θ)ᵀ * W_u * linOp θ * M_z := by
            simp only [Matrix.mul_assoc]
        _ = M_z⁻¹ * (W_z * (linOp θ)ᵀ * W_u * linOp θ) * M_z := by
            rw [Matrix.nonsing_inv_mul _ hMz_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hMz_unit, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      linOp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hWz_symm.apply l k, hWu_symm.apply j i]
    ring
  have hdelta_norm :
      weightedNormSq W_u (delta M_z z_tilde θ) =
        (∑ i : ι_u, ∑ j : ι_u, θ (Sum.inl i) * W_u i j * θ (Sum.inl j)) +
        (∑ i : ι_u, ∑ j : ι_u, ∑ k : ι_z, θ (Sum.inl i) * (W_u i j * v k) * θ (Sum.inr (j, k))) +
        (∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, θ (Sum.inr (i, k)) * (W_u i j * v k) * θ (Sum.inl j)) +
        (∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, ∑ l : ι_z,
          θ (Sum.inr (i, k)) * (W_u i j * (v k * v l)) * θ (Sum.inr (j, l))) := by
    rw [weightedNormSq_def, delta_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
      add_dotProduct]
    have ht1 : u0 θ ⬝ᵥ W_u.mulVec (u0 θ) =
        ∑ i : ι_u, ∑ j : ι_u, θ (Sum.inl i) * W_u i j * θ (Sum.inl j) := by
      simp only [dotProduct, Matrix.mulVec, u0_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ht2 : u0 θ ⬝ᵥ W_u.mulVec ((linOp θ).mulVec v) =
        ∑ i : ι_u, ∑ j : ι_u, ∑ k : ι_z, θ (Sum.inl i) * (W_u i j * v k) * θ (Sum.inr (j, k)) := by
      simp only [dotProduct, Matrix.mulVec, u0_apply, linOp_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have ht3 : (linOp θ).mulVec v ⬝ᵥ W_u.mulVec (u0 θ) =
        ∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, θ (Sum.inr (i, k)) * (W_u i j * v k) * θ (Sum.inl j) := by
      simp only [dotProduct, Matrix.mulVec, u0_apply, linOp_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ht4 : (linOp θ).mulVec v ⬝ᵥ W_u.mulVec ((linOp θ).mulVec v) =
        ∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, ∑ l : ι_z,
          θ (Sum.inr (i, k)) * (W_u i j * (v k * v l)) * θ (Sum.inr (j, l)) := by
      simp only [dotProduct, Matrix.mulVec, linOp_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    change u0 θ ⬝ᵥ W_u.mulVec (u0 θ) + (linOp θ).mulVec v ⬝ᵥ W_u.mulVec (u0 θ) +
      (u0 θ ⬝ᵥ W_u.mulVec ((linOp θ).mulVec v) +
        (linOp θ).mulVec v ⬝ᵥ W_u.mulVec ((linOp θ).mulVec v)) = _
    rw [ht1, ht2, ht3, ht4]
    ring
  rw [hdelta_norm, hschatten]
  symm
  rw [weightedNormSq_def, dotProduct, Fintype.sum_sum_type]
  have hr1 :
      ∑ i : ι_u, θ (Sum.inl i) * (priorPrecision W_u W_z M_z z_tilde).mulVec θ (Sum.inl i) =
      (∑ i : ι_u, ∑ j : ι_u, θ (Sum.inl i) * W_u i j * θ (Sum.inl j)) +
      (∑ i : ι_u, ∑ j : ι_u, ∑ k : ι_z, θ (Sum.inl i) * (W_u i j * v k) * θ (Sum.inr (j, k))) := by
    have hstep (i : ι_u) :
        θ (Sum.inl i) * (priorPrecision W_u W_z M_z z_tilde).mulVec θ (Sum.inl i) =
        (∑ j : ι_u, θ (Sum.inl i) * W_u i j * θ (Sum.inl j)) +
        (∑ j : ι_u, ∑ k : ι_z, θ (Sum.inl i) * (W_u i j * v k) * θ (Sum.inr (j, k))) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [priorPrecision_inl_inl, priorPrecision_inl_inr, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          change θ (Sum.inl i) * (W_u i j * v k * θ (Sum.inr (j, k))) = _
          ring
    simp_rw [hstep, Finset.sum_add_distrib]
  have hr2 :
      ∑ p : ι_u × ι_z, θ (Sum.inr p) * (priorPrecision W_u W_z M_z z_tilde).mulVec θ (Sum.inr p) =
      (∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, θ (Sum.inr (i, k)) * (W_u i j * v k) * θ (Sum.inl j)) +
      (∑ i : ι_u, ∑ k : ι_z, ∑ j : ι_u, ∑ l : ι_z,
        θ (Sum.inr (i, k)) * (W_u i j * (v k * v l)) * θ (Sum.inr (j, l))) +
      (∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
        θ (Sum.inr (i, k)) * W_u i j * θ (Sum.inr (j, l)) * W_z k l) := by
    rw [Fintype.sum_prod_type]
    have hstep (i : ι_u) (k : ι_z) :
        θ (Sum.inr (i, k)) * (priorPrecision W_u W_z M_z z_tilde).mulVec θ (Sum.inr (i, k)) =
        (∑ j : ι_u, θ (Sum.inr (i, k)) * (W_u i j * v k) * θ (Sum.inl j)) +
        ((∑ j : ι_u, ∑ l : ι_z,
          θ (Sum.inr (i, k)) * (W_u i j * (v k * v l)) * θ (Sum.inr (j, l))) +
        (∑ j : ι_u, ∑ l : ι_z,
          θ (Sum.inr (i, k)) * W_u i j * θ (Sum.inr (j, l)) * W_z k l)) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [priorPrecision_inr_inl, priorPrecision_inr_inr]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by
          change θ (Sum.inr (i, k)) * (W_u i j * v k * θ (Sum.inl j)) = _
          ring
      · simp_rw [Finset.mul_sum]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          change θ (Sum.inr (i, k)) * (W_u i j * (W_z k l + v k * v l) * θ (Sum.inr (j, l))) = _
          ring
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [← add_assoc]
    congr 1
    rw [sum_comm_quad']
  rw [hr1, hr2]
  ring

/-- Exact block multiplication `W_θ * W_θ⁻¹ = I` whenever `W_u * W_u_inv = I`,
`W_z * W_z_inv = I`, and `M_z` is symmetric. -/
theorem priorPrecision_mul_priorCovariance [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_z] [DecidableEq ι_z]
    {W_u W_u_inv : Matrix ι_u ι_u ℝ} (hWu : W_u * W_u_inv = 1)
    {W_z W_z_inv M_z : Matrix ι_z ι_z ℝ} (hWz : W_z * W_z_inv = 1) (hMz_symm : M_z.IsSymm)
    (z_tilde : ι_z → ℝ) :
    priorPrecision W_u W_z M_z z_tilde * priorCovariance W_u_inv W_z_inv M_z z_tilde = 1 := by
  set v := M_z.mulVec z_tilde
  set q := W_z_inv.mulVec v
  set r := (z_tilde ᵥ* M_z) ᵥ* W_z_inv
  have hv_eq : z_tilde ᵥ* M_z = v := by
    rw [← Matrix.mulVec_transpose, hMz_symm.eq]
  have hscalar : z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde = v ⬝ᵥ q := by
    calc z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde
        = z_tilde ⬝ᵥ M_z.mulVec (W_z_inv.mulVec (M_z.mulVec z_tilde)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (z_tilde ᵥ* M_z) ⬝ᵥ q := Matrix.dotProduct_mulVec z_tilde M_z q
      _ = v ⬝ᵥ q := by rw [hv_eq]
  have hWz_q : W_z.mulVec q = v := by
    simp only [q, Matrix.mulVec_mulVec, hWz, Matrix.one_mulVec]
  ext p₁ p₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases p₁ with
  | inl i =>
    cases p₂ with
    | inl j =>
      have h1 : (∑ m : ι_u, W_u i m * ((1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) *
          W_u_inv m j)) = (1 + v ⬝ᵥ q) * (W_u * W_u_inv) i j := by
        rw [hscalar, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m : ι_u, ∑ k : ι_z, (W_u i m * v k) * -(W_u_inv m j * q k)) =
          -(v ⬝ᵥ q) * (W_u * W_u_inv) i j := by
        rw [Matrix.mul_apply, dotProduct, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      simp only [priorPrecision_inl_inl, priorPrecision_inl_inr, priorCovariance_inl_inl,
        priorCovariance_inr_inl, Matrix.one_apply, Sum.inl.injEq]
      change (∑ m : ι_u, W_u i m * ((1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) *
          W_u_inv m j)) +
          (∑ m : ι_u, ∑ k : ι_z, (W_u i m * v k) * -(W_u_inv m j * q k)) = _
      rw [h1, h2, hWu, Matrix.one_apply]
      ring_nf
    | inr jk =>
      rcases jk with ⟨j, l⟩
      simp only [priorPrecision_inl_inl, priorPrecision_inl_inr, priorCovariance_inl_inr,
        priorCovariance_inr_inr, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
      have h1 : (∑ m : ι_u, W_u i m * -(W_u_inv m j * r l)) = -(W_u * W_u_inv) i j * r l := by
        rw [Matrix.mul_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m : ι_u, ∑ k : ι_z, (W_u i m * v k) * (W_u_inv m j * W_z_inv k l)) =
          (W_u * W_u_inv) i j * r l := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [r, hv_eq, Matrix.vecMul, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      change (∑ m : ι_u, W_u i m * -(W_u_inv m j * r l)) +
          (∑ m : ι_u, ∑ k : ι_z, (W_u i m * v k) * (W_u_inv m j * W_z_inv k l)) = 0
      rw [h1, h2]
      ring
  | inr ik =>
    rcases ik with ⟨i, k⟩
    cases p₂ with
    | inl j =>
      simp only [priorPrecision_inr_inl, priorPrecision_inr_inr, priorCovariance_inl_inl,
        priorCovariance_inr_inl, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
      have h1 : (∑ m : ι_u, (W_u i m * v k) *
          ((1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) * W_u_inv m j)) =
          (W_u * W_u_inv) i j * (v k * (1 + v ⬝ᵥ q)) := by
        rw [hscalar, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m : ι_u, ∑ s : ι_z,
          (W_u i m * (W_z k s + v k * v s)) * -(W_u_inv m j * q s)) =
          -(W_u * W_u_inv) i j * ((W_z.mulVec q) k + v k * (v ⬝ᵥ q)) := by
        rw [Matrix.mul_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      change (∑ m : ι_u, (W_u i m * v k) *
          ((1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) * W_u_inv m j)) +
          (∑ m : ι_u, ∑ s : ι_z,
            (W_u i m * (W_z k s + v k * v s)) * -(W_u_inv m j * q s)) = 0
      rw [h1, h2, hWz_q]
      ring
    | inr jl =>
      rcases jl with ⟨j, l⟩
      simp only [priorPrecision_inr_inl, priorPrecision_inr_inr, priorCovariance_inl_inr,
        priorCovariance_inr_inr, Matrix.one_apply, Sum.inr.injEq, Prod.mk.injEq]
      have h1 : (∑ m : ι_u, (W_u i m * v k) * -(W_u_inv m j * r l)) =
          -(W_u * W_u_inv) i j * (v k * r l) := by
        rw [Matrix.mul_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      have h2 : (∑ m : ι_u, ∑ s : ι_z,
          (W_u i m * (W_z k s + v k * v s)) * (W_u_inv m j * W_z_inv s l)) =
          (W_u * W_u_inv) i j * ((W_z * W_z_inv) k l + v k * r l) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [Matrix.mul_apply, r, hv_eq, Matrix.vecMul, dotProduct, mul_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      change (∑ m : ι_u, (W_u i m * v k) * -(W_u_inv m j * r l)) +
          (∑ m : ι_u, ∑ s : ι_z,
            (W_u i m * (W_z k s + v k * v s)) * (W_u_inv m j * W_z_inv s l)) = _
      rw [h1, h2, hWu, hWz]
      have hprod : (1 : Matrix ι_u ι_u ℝ) i j * (1 : Matrix ι_z ι_z ℝ) k l =
          if i = j ∧ k = l then (1 : ℝ) else 0 := by
        by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [Matrix.one_apply, hij, hkl]
      calc -((1 : Matrix ι_u ι_u ℝ) i j) * (v k * r l) +
            (1 : Matrix ι_u ι_u ℝ) i j * ((1 : Matrix ι_z ι_z ℝ) k l + v k * r l)
          = (1 : Matrix ι_u ι_u ℝ) i j * (1 : Matrix ι_z ι_z ℝ) k l := by ring
        _ = if i = j ∧ k = l then (1 : ℝ) else 0 := hprod

/-- Exact matrix inverse identity `(priorPrecision W_u W_z M_z z̃)⁻¹ =
priorCovariance W_u⁻¹ W_z⁻¹ M_z z̃` for nonsingular `W_u`, `W_z` and symmetric `M_z`. -/
theorem priorPrecision_inv_eq_priorCovariance [Fintype ι_u] [DecidableEq ι_u]
    [Fintype ι_z] [DecidableEq ι_z]
    {W_u : Matrix ι_u ι_u ℝ} (hWu : IsUnit W_u.det)
    {W_z M_z : Matrix ι_z ι_z ℝ} (hWz : IsUnit W_z.det) (hMz_symm : M_z.IsSymm)
    (z_tilde : ι_z → ℝ) :
    (priorPrecision W_u W_z M_z z_tilde)⁻¹ = priorCovariance W_u⁻¹ W_z⁻¹ M_z z_tilde :=
  Matrix.inv_eq_right_inv (priorPrecision_mul_priorCovariance
    (Matrix.mul_nonsing_inv _ hWu) (Matrix.mul_nonsing_inv _ hWz) hMz_symm z_tilde)

/-- Positive definiteness of the prior precision matrix `W_θ` when `W_u`, `W_z` are positive
definite and `M_z` is symmetric and nonsingular. -/
theorem posDef_priorPrecision [Finite ι_u] [Fintype ι_z] [DecidableEq ι_z]
    {W_u : Matrix ι_u ι_u ℝ} (hWu : W_u.PosDef)
    {W_z : Matrix ι_z ι_z ℝ} (hWz : W_z.PosDef)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    (z_tilde : ι_z → ℝ) :
    (priorPrecision W_u W_z M_z z_tilde).PosDef := by
  classical
  let _ : Fintype ι_u := Fintype.ofFinite ι_u
  have hsymm : (priorPrecision W_u W_z M_z z_tilde).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext p₁ p₂
    cases p₁ with
    | inl i =>
      cases p₂ with
      | inl j => exact hWu.isHermitian.isSymm.apply i j
      | inr jk =>
        rcases jk with ⟨j, k⟩
        simp only [Matrix.transpose_apply, priorPrecision_inr_inl, priorPrecision_inl_inr]
        rw [hWu.isHermitian.isSymm.apply j i]
    | inr ik =>
      rcases ik with ⟨i, k⟩
      cases p₂ with
      | inl j =>
        simp only [Matrix.transpose_apply, priorPrecision_inl_inr, priorPrecision_inr_inl]
        rw [hWu.isHermitian.isSymm.apply j i]
      | inr jl =>
        rcases jl with ⟨j, l⟩
        simp only [Matrix.transpose_apply, priorPrecision_inr_inr]
        rw [hWu.isHermitian.isSymm.apply j i, hWz.isHermitian.isSymm.apply l k,
          mul_comm ((M_z.mulVec z_tilde) l)]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x hx ↦ ?_⟩
  have hWz_unit : IsUnit W_z.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hWz.isUnit
  have hquad := weightedNormSq_priorPrecision hWu.isHermitian.isSymm hWz.isHermitian.isSymm
    hWz_unit hMz_symm hMz_unit z_tilde x
  have hstep : star x ⬝ᵥ (priorPrecision W_u W_z M_z z_tilde).mulVec x =
      weightedNormSq W_u (delta M_z z_tilde x) +
        schatten2NormSq (M_z * W_z⁻¹ * M_z) W_u (linOp x * M_z) := by
    simpa [weightedNormSq_def] using hquad.symm
  rw [hstep]
  have hterm1 : 0 ≤ weightedNormSq W_u (delta M_z z_tilde x) :=
    weightedNormSq_nonneg hWu.posSemidef _
  set xr : ι_u × ι_z → ℝ := fun p ↦ x (Sum.inr p)
  have hschatten_eq :
      schatten2NormSq (M_z * W_z⁻¹ * M_z) W_u (linOp x * M_z) =
        xr ⬝ᵥ (W_u ⊗ₖ W_z).mulVec xr := by
    have hinv : (M_z * W_z⁻¹ * M_z)⁻¹ = M_z⁻¹ * W_z * M_z⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hWz_unit,
        Matrix.mul_assoc]
    rw [schatten2NormSq_def, hinv, Matrix.transpose_mul, hMz_symm.eq]
    have hsimp : M_z⁻¹ * W_z * M_z⁻¹ * (M_z * (linOp x)ᵀ) * W_u * (linOp x * M_z) =
        M_z⁻¹ * (W_z * (linOp x)ᵀ * W_u * linOp x) * M_z := by
      calc M_z⁻¹ * W_z * M_z⁻¹ * (M_z * (linOp x)ᵀ) * W_u * (linOp x * M_z)
          = M_z⁻¹ * W_z * (M_z⁻¹ * M_z) * (linOp x)ᵀ * W_u * linOp x * M_z := by
            simp only [Matrix.mul_assoc]
        _ = M_z⁻¹ * (W_z * (linOp x)ᵀ * W_u * linOp x) * M_z := by
            rw [Matrix.nonsing_inv_mul _ hMz_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hsimp, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hMz_unit, Matrix.one_mul]
    have hlhs : (W_z * (linOp x)ᵀ * W_u * linOp x).trace =
        ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
          xr (i, k) * (W_u i j * W_z k l * xr (j, l)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        linOp_apply, Finset.sum_mul, xr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hWz.isHermitian.isSymm.apply l k, hWu.isHermitian.isSymm.apply j i]
      ring
    have hrhs : xr ⬝ᵥ (W_u ⊗ₖ W_z).mulVec xr =
        ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
          xr (i, k) * (W_u i j * W_z k l * xr (j, l)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Finset.mul_sum]
      rw [sum_comm_quad']
    rw [hlhs, hrhs]
  have hkron_pd : (W_u ⊗ₖ W_z).PosDef := Matrix.PosDef.kronecker hWu hWz
  rw [hschatten_eq]
  by_cases hxr : xr = 0
  · have hlin0 : linOp x = 0 := by
      ext i j
      rw [linOp_apply]
      exact congrFun hxr (i, j)
    have hxl : u0 x ≠ 0 := by
      intro h0
      apply hx
      ext p
      cases p with
      | inl i => simpa [u0_apply] using congrFun h0 i
      | inr p => exact congrFun hxr p
    have hdelta_eq : delta M_z z_tilde x = u0 x := by
      simp [delta_def, hlin0]
    have hpos : 0 < weightedNormSq W_u (delta M_z z_tilde x) := by
      rw [hdelta_eq]
      exact weightedNormSq_pos hWu hxl
    have hterm2 : 0 ≤ xr ⬝ᵥ (W_u ⊗ₖ W_z).mulVec xr := by
      simp [hxr]
    linarith
  · have hpos2 : 0 < star xr ⬝ᵥ (W_u ⊗ₖ W_z).mulVec xr :=
      (Matrix.posDef_iff_dotProduct_mulVec.1 hkron_pd).2 hxr
    have hpos2' : 0 < xr ⬝ᵥ (W_u ⊗ₖ W_z).mulVec xr := by simpa using hpos2
    linarith

/-- Positive definiteness of the prior covariance matrix `W_θ⁻¹` when `W_u`, `W_z` are positive
definite and `M_z` is symmetric and nonsingular. -/
theorem posDef_priorCovariance [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_z] [DecidableEq ι_z]
    {W_u : Matrix ι_u ι_u ℝ} (hWu : W_u.PosDef)
    {W_z : Matrix ι_z ι_z ℝ} (hWz : W_z.PosDef)
    {M_z : Matrix ι_z ι_z ℝ} (hMz_symm : M_z.IsSymm) (hMz_unit : IsUnit M_z.det)
    (z_tilde : ι_z → ℝ) :
    (priorCovariance W_u⁻¹ W_z⁻¹ M_z z_tilde).PosDef := by
  have hWu_unit : IsUnit W_u.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hWu.isUnit
  have hWz_unit : IsUnit W_z.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hWz.isUnit
  rw [← priorPrecision_inv_eq_priorCovariance hWu_unit hWz_unit hMz_symm z_tilde]
  exact (posDef_priorPrecision hWu hWz hMz_symm hMz_unit z_tilde).inv

/-- Exact `M_θ`-weighted trace formula for `W_θ⁻¹`:
`Tr_{M_θ}(W_θ⁻¹) = (1 + z̃ᵀ M_z W_z⁻¹ M_z z̃ + Tr_{M_z}(W_z⁻¹)) * Tr_{M_u}(W_u⁻¹)`. -/
theorem weightedTrace_priorCovariance [Fintype ι_u] [Fintype ι_z]
    (M_u W_u_inv : Matrix ι_u ι_u ℝ) (M_z W_z_inv : Matrix ι_z ι_z ℝ) (z_tilde : ι_z → ℝ) :
    weightedTrace (paramMass M_u M_z) (priorCovariance W_u_inv W_z_inv M_z z_tilde) =
      (1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde + weightedTrace M_z W_z_inv) *
        weightedTrace M_u W_u_inv := by
  rw [weightedTrace_def, weightedTrace_def, weightedTrace_def, Matrix.trace, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have h1 : (∑ i : ι_u,
      (paramMass M_u M_z * priorCovariance W_u_inv W_z_inv M_z z_tilde).diag (Sum.inl i)) =
      (1 + z_tilde ⬝ᵥ (M_z * W_z_inv * M_z).mulVec z_tilde) * (M_u * W_u_inv).trace := by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      paramMass_inl_inl, paramMass_inl_inr, priorCovariance_inl_inl, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : ι_u, ∑ k : ι_z,
      (paramMass M_u M_z * priorCovariance W_u_inv W_z_inv M_z z_tilde).diag (Sum.inr (i, k))) =
      (M_z * W_z_inv).trace * (M_u * W_u_inv).trace := by
    have hlhs : (∑ i : ι_u, ∑ k : ι_z,
        (paramMass M_u M_z * priorCovariance W_u_inv W_z_inv M_z z_tilde).diag (Sum.inr (i, k))) =
        ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
          (M_z k l * W_z_inv l k) * (M_u i j * W_u_inv j i) := by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        paramMass_inr_inl, paramMass_inr_inr, priorCovariance_inr_inr, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [sum_comm_quad']
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs : (M_z * W_z_inv).trace * (M_u * W_u_inv).trace =
        ∑ k : ι_z, ∑ l : ι_z, ∑ i : ι_u, ∑ j : ι_u,
          (M_z k l * W_z_inv l k) * (M_u i j * W_u_inv j i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Finset.mul_sum]
    rw [hlhs, hrhs]
  rw [h1, h2]
  ring

/-- Positive definiteness of `paramMass M_u M_z` when `M_u` and `M_z` are positive definite. -/
theorem posDef_paramMass [Finite ι_u] [Finite ι_z]
    {M_u : Matrix ι_u ι_u ℝ} (hMu : M_u.PosDef)
    {M_z : Matrix ι_z ι_z ℝ} (hMz : M_z.PosDef) :
    (paramMass M_u M_z).PosDef := by
  let _ : Fintype ι_u := Fintype.ofFinite ι_u
  let _ : Fintype ι_z := Fintype.ofFinite ι_z
  have hkron : (M_u ⊗ₖ M_z).PosDef := Matrix.PosDef.kronecker hMu hMz
  rw [paramMass_def]
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · ext p q
    cases p with
    | inl i =>
      cases q with
      | inl j => simp [hMu.isHermitian.isSymm.apply i j]
      | inr q => simp
    | inr p =>
      cases q with
      | inl j => simp
      | inr q =>
        simpa [Matrix.transpose_apply] using hkron.isHermitian.isSymm.apply p q
  · let xl : ι_u → ℝ := fun i ↦ x (Sum.inl i)
    let xr : ι_u × ι_z → ℝ := fun p ↦ x (Sum.inr p)
    have hsplit : star x ⬝ᵥ (Matrix.fromBlocks M_u 0 0 (M_u ⊗ₖ M_z)).mulVec x =
        star xl ⬝ᵥ M_u.mulVec xl + star xr ⬝ᵥ (M_u ⊗ₖ M_z).mulVec xr := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, star_trivial,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, xl, xr]
    rw [hsplit]
    by_cases hxl : xl = 0 <;> by_cases hxr : xr = 0
    · exfalso
      apply hx
      ext p
      cases p with
      | inl i => exact congrFun hxl i
      | inr p => exact congrFun hxr p
    · have h2 := (Matrix.posDef_iff_dotProduct_mulVec.1 hkron).2 hxr
      simp only [hxl, star_zero, zero_dotProduct, zero_add]
      exact h2
    · have h1 := (Matrix.posDef_iff_dotProduct_mulVec.1 hMu).2 hxl
      simp only [hxr, star_zero, zero_dotProduct, add_zero]
      exact h1
    · exact add_pos ((Matrix.posDef_iff_dotProduct_mulVec.1 hMu).2 hxl)
        ((Matrix.posDef_iff_dotProduct_mulVec.1 hkron).2 hxr)

/-- Non-degenerate sanity check on `ℝ²` (`ι_u = Fin 2`, `ι_z = Fin 2`) with positive-definite
mass and precision matrices and nonzero `z̃`. -/
theorem priorModel_fin2_witness :
    let M_u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let M_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 5]
    let W_u : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let W_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 25]
    let z_tilde : Fin 2 → ℝ := ![1, 2]
    (priorPrecision W_u W_z M_z z_tilde).PosDef ∧
      (priorCovariance W_u⁻¹ W_z⁻¹ M_z z_tilde).PosDef ∧
      priorPrecision W_u W_z M_z z_tilde * priorCovariance W_u⁻¹ W_z⁻¹ M_z z_tilde = 1 ∧
      0 < weightedTrace (paramMass M_u M_z) (priorCovariance W_u⁻¹ W_z⁻¹ M_z z_tilde) := by
  intro M_u M_z W_u W_z z_tilde
  have hWu : W_u.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hWz : W_z.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hMz_pd : M_z.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hMz_unit : IsUnit M_z.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hMz_pd.isUnit
  have hWu_unit : IsUnit W_u.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hWu.isUnit
  have hWz_unit : IsUnit W_z.det := Matrix.isUnit_iff_isUnit_det _ |>.1 hWz.isUnit
  have hMu_pd : M_u.PosDef := Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hCov_pd := posDef_priorCovariance hWu hWz hMz_pd.isHermitian.isSymm hMz_unit z_tilde
  exact ⟨posDef_priorPrecision hWu hWz hMz_pd.isHermitian.isSymm hMz_unit z_tilde,
    hCov_pd,
    priorPrecision_mul_priorCovariance (Matrix.mul_nonsing_inv _ hWu_unit)
      (Matrix.mul_nonsing_inv _ hWz_unit) hMz_pd.isHermitian.isSymm z_tilde,
    weightedTrace_pos_of_posDef (posDef_paramMass hMu_pd hMz_pd) hCov_pd⟩

end PriorCovariance

end Papers.arxiv_2504_19812
