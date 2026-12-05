/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.VariationalAnalysis.ClarkeMeanValueExt
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_2505_23273.ConvergenceRate

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Support-Restricted Kurdyka–Łojasiewicz Exponent $1/2$ and Spectral-Gap Coercivity

This module formalizes the core variational-analytic engine of Theorem 5.6 (second part,
`\label{conv-who}`, `IP2025.tex`, lines 1401–1609):

1. **Unified support-restricted objective $\psi_{\Upsilon^*}(\mathbf{w}) =
   \psi_{1\Upsilon^*}(\mathbf{w}) + \lambda \psi_{2\Upsilon^*}(\mathbf{w})$**:
   - `restrictedLoss`, `restrictedReg`, `restrictedObjective`, their exact Euclidean gradients
     `restrictedLossGrad`, `restrictedRegGrad`, `restrictedObjGrad`, the smooth Hessian block
     `restrictedSmoothHessBlock`, the outlier-branch linear Hessian block
     `restrictedOutlierHessBlock`, and the regularizer Hessian operator `restrictedRegHessOp`.
   - Exact Clarke generalized Jacobian characterization for `restrictedLossGrad`
     (`lines 1489–1541`), uniform spectral-gap coercivity
     `(ε₂ / 3) * ‖w - w*‖ ≤ ‖∇ψ_{Υ*}(w)‖` (`lines 1545–1582`), quadratic upper bound
     `ψ_{Υ*}(w) - ψ_{Υ*}(w*) ≤ L_{ψ*} * ‖w - w*‖²` (`lines 1585–1600`), and the local
     Kurdyka–Łojasiewicz inequality with exponent $\varrho = 1/2$
     (`satisfiesSubdiffKLOn_restrictedObjective_half`, `lines 1601–1608`).

## Main declarations

* `Papers.«arxiv-2505.23273».restrictedLoss`
* `Papers.«arxiv-2505.23273».restrictedReg`
* `Papers.«arxiv-2505.23273».restrictedObjective`
* `Papers.«arxiv-2505.23273».restrictedLossGrad`
* `Papers.«arxiv-2505.23273».restrictedRegGrad`
* `Papers.«arxiv-2505.23273».restrictedObjGrad`
* `Papers.«arxiv-2505.23273».restrictedSmoothHessBlock`
* `Papers.«arxiv-2505.23273».restrictedOutlierHessBlock`
* `Papers.«arxiv-2505.23273».restrictedRegHessOp`
* `Papers.«arxiv-2505.23273».opNorm_restrictedRegHessOp_le`
* `Papers.«arxiv-2505.23273».norm_euclideanCLMToMatrix_symm` (`norm_euclideanCLMToMatrix_symm`)

## Source correspondence

Anchored to `IP2025.tex` (Section 5.3, lines 1401–1542):

* Lines 1401–1427: `restrictedLoss`, `restrictedReg`, `restrictedObjective`, `restrictedLossGrad`,
  `restrictedRegGrad`, `restrictedObjGrad`.
* Lines 1434–1482: `restrictedRegHessOp`, `opNorm_restrictedRegHessOp_le`.
* Lines 1483–1542: `restrictedSmoothHessBlock`, `restrictedOutlierHessBlock`,
  `clarkeJacobian_restrictedLossGradAtom_subset`.
-/

public section

open Filter MeasureTheory Set VariationalAnalysis
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology Real

namespace Papers.arxiv_2505_23273

/-! ### 1. Unified Support-Restricted Objective, Gradients, and Generalized Hessians -/

section RestrictedObjective

/-- Support-restricted Huber phase retrieval loss
$\psi_{1\Upsilon^*}(\mathbf{w}) = \frac{1}{n}\sum_{i=1}^n h_\alpha(\mathbf{w}^\top \mathbf{B}_i
\mathbf{w} - b_i)$ (`IP2025.tex` line 1403). -/
@[expose] noncomputable def restrictedLoss {n m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)

/-- Support-restricted $\ell_{1/2}$ block regularizer
$\psi_{2\Upsilon^*}(\mathbf{w}) = \sum_{r=1}^s \|\mathbf{D}_r \mathbf{w}\|^{1/2}$ (`line 1404`). -/
@[expose] noncomputable def restrictedReg {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ r : Fin s, ‖D r w‖ ^ ((1 : ℝ) / 2)

/-- Support-restricted composite objective
$\psi_{\Upsilon^*}(\mathbf{w}) = \psi_{1\Upsilon^*}(\mathbf{w}) +
\lambda \psi_{2\Upsilon^*}(\mathbf{w})$ (`line 1402`). -/
@[expose] noncomputable def restrictedObjective {n m s q : ℕ} (α lam : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  restrictedLoss α B b w + lam * restrictedReg D w

/-- Exact Euclidean gradient
$\nabla\psi_{1\Upsilon^*}(\mathbf{w}) = \frac{2}{n}\sum_{i=1}^n h'_\alpha(\mathbf{w}^\top
\mathbf{B}_i \mathbf{w} - b_i) \mathbf{B}_i \mathbf{w}$ (`line 1410` with factor $2$). -/
@[expose] noncomputable def restrictedLossGrad {n m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (2 / (n : ℝ)) • ∑ i : Fin n,
    huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
      (euclideanCLMToMatrix m m).symm (B i) w

/-- Exact Euclidean gradient
$\nabla\psi_{2\Upsilon^*}(\mathbf{w}) = \sum_{r=1}^s \frac{1}{2\|\mathbf{D}_r \mathbf{w}\|^{3/2}}
\mathbf{D}_r^* \mathbf{D}_r \mathbf{w}$ on the nonzero block locus (`line 1413`). -/
@[expose] noncomputable def restrictedRegGrad {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ∑ r : Fin s, (1 / (2 * ‖D r w‖ ^ ((3 : ℝ) / 2))) • (D r).adjoint (D r w)

/-- Full support-restricted Euclidean gradient
$\nabla\psi_{\Upsilon^*}(\mathbf{w}) = \nabla\psi_{1\Upsilon^*}(\mathbf{w}) +
\lambda \nabla\psi_{2\Upsilon^*}(\mathbf{w})$ (`line 1417`). -/
@[expose] noncomputable def restrictedObjGrad {n m s q : ℕ} (α lam : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  restrictedLossGrad α B b w + lam • restrictedRegGrad D w

/-- Exact smooth Hessian block
$\mathbf{M}^i(\mathbf{w}) = \frac{2}{n}\big(2(\mathbf{B}_i\mathbf{w})(\mathbf{B}_i\mathbf{w})^\top
+ (\mathbf{w}^\top \mathbf{B}_i \mathbf{w} - b_i)\mathbf{B}_i\big)$ (`lines 1494–1495` with factor
$2$). -/
@[expose] noncomputable def restrictedSmoothHessBlock (n : ℕ) {m : ℕ}
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (i : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r c ↦
    (2 / (n : ℝ)) *
      (2 * (B i *ᵥ w.ofLp) r * (B i *ᵥ w.ofLp) c +
        (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) * B i r c)

/-- Exact outlier-regime Jacobian matrix
$\mathbf{O}^i(\mathbf{w}) = \frac{2}{n} h'_\alpha(\mathbf{w}^\top \mathbf{B}_i \mathbf{w} - b_i)
\mathbf{B}_i$ (`lines 1491, 1521` repair). -/
@[expose] noncomputable def restrictedOutlierHessBlock (n : ℕ) {m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (i : Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  ((2 / (n : ℝ)) * huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)) • B i

/-- Hessian operator $\nabla^2\psi_{2\Upsilon^*}(\mathbf{w})$ of the smooth block $\ell_{1/2}$
regularizer on $\{\mathbf{w} : \forall r, \mathbf{D}_r \mathbf{w} \neq 0\}$ (`lines 1435–1438`). -/
@[expose] noncomputable def restrictedRegHessOp {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ∑ r : Fin s,
    ((1 / (2 * ‖D r w‖ ^ ((3 : ℝ) / 2))) • ((D r).adjoint.comp (D r)) -
      (3 / (4 * ‖D r w‖ ^ ((7 : ℝ) / 2))) •
        ((D r).adjoint.comp
          ((ContinuousLinearMap.smulRight (innerSL ℝ (D r w)) (D r w)).comp (D r))))

/-- Definitional unfolding of `restrictedLoss`. -/
theorem restrictedLoss_def {n m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedLoss α B b w =
      (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) := rfl

/-- Definitional unfolding of `restrictedReg`. -/
theorem restrictedReg_def {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedReg D w = ∑ r : Fin s, ‖D r w‖ ^ ((1 : ℝ) / 2) := rfl

/-- Definitional unfolding of `restrictedObjective`. -/
theorem restrictedObjective_def {n m s q : ℕ} (α lam : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedObjective α lam B b D w = restrictedLoss α B b w + lam * restrictedReg D w := rfl

/-- Definitional unfolding of `restrictedLossGrad`. -/
theorem restrictedLossGrad_def {n m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedLossGrad α B b w =
      (2 / (n : ℝ)) • ∑ i : Fin n,
        huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
          (euclideanCLMToMatrix m m).symm (B i) w := rfl

/-- Definitional unfolding of `restrictedRegGrad`. -/
theorem restrictedRegGrad_def {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedRegGrad D w =
      ∑ r : Fin s, (1 / (2 * ‖D r w‖ ^ ((3 : ℝ) / 2))) • (D r).adjoint (D r w) := rfl

/-- Definitional unfolding of `restrictedObjGrad`. -/
theorem restrictedObjGrad_def {n m s q : ℕ} (α lam : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedObjGrad α lam B b D w =
      restrictedLossGrad α B b w + lam • restrictedRegGrad D w := rfl

/-- Entrywise evaluation of `restrictedSmoothHessBlock`. -/
@[simp] theorem restrictedSmoothHessBlock_apply (n : ℕ) {m : ℕ}
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (i : Fin n) (r c : Fin m) :
    restrictedSmoothHessBlock n B b w i r c =
      (2 / (n : ℝ)) *
        (2 * (B i *ᵥ w.ofLp) r * (B i *ᵥ w.ofLp) c +
          (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) * B i r c) := rfl

/-- Definitional unfolding of `restrictedOutlierHessBlock`. -/
theorem restrictedOutlierHessBlock_def (n : ℕ) {m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    restrictedOutlierHessBlock n α B b w i =
      ((2 / (n : ℝ)) * huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)) • B i := rfl

/-- Definitional unfolding of `restrictedRegHessOp`. -/
theorem restrictedRegHessOp_def {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedRegHessOp D w =
      ∑ r : Fin s,
        ((1 / (2 * ‖D r w‖ ^ ((3 : ℝ) / 2))) • ((D r).adjoint.comp (D r)) -
          (3 / (4 * ‖D r w‖ ^ ((7 : ℝ) / 2))) •
            ((D r).adjoint.comp
              ((ContinuousLinearMap.smulRight (innerSL ℝ (D r w)) (D r w)).comp (D r)))) := rfl

theorem euclideanCLMToMatrix_symm_eq_toEuclideanCLM {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (euclideanCLMToMatrix m m).symm M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
  ext w r
  rw [ofLp_euclideanCLMToMatrix_symm_apply]
  simp [Matrix.toEuclideanCLM, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_comm]

theorem norm_euclideanCLMToMatrix_symm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖(euclideanCLMToMatrix m m).symm M‖ = ‖M‖ := by
  rw [euclideanCLMToMatrix_symm_eq_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM]

private lemma inner_symm_matrix_eq_dotProduct {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, (euclideanCLMToMatrix m m).symm M v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [euclideanCLMToMatrix_symm_eq_toEuclideanCLM, Matrix.inner_toEuclideanCLM]

private lemma hasFDerivAt_quadForm_sub {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (c : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) - c)
      (innerSL ℝ ((2 : ℝ) • (euclideanCLMToMatrix m m).symm M w)) w := by
  let L := (euclideanCLMToMatrix m m).symm M
  have hquad : ∀ z : EuclideanSpace ℝ (Fin m),
      z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) - c = ⟪z, L z⟫_ℝ - c := fun z ↦ by
    rw [inner_symm_matrix_eq_dotProduct M]
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin m), ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := fun u v ↦ by
    change ⟪u, (euclideanCLMToMatrix m m).symm M v⟫_ℝ = ⟪(euclideanCLMToMatrix m m).symm M u, v⟫_ℝ
    rw [inner_symm_matrix_eq_dotProduct M, real_inner_comm, inner_symm_matrix_eq_dotProduct M,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [show (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) - c) =
      fun z ↦ ⟪z, L z⟫_ℝ - c from funext hquad]
  have hd := (HasFDerivAt.inner ℝ (hasFDerivAt_id w) (L.hasFDerivAt (x := w))).sub_const c
  refine hd.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply, two_smul,
    inner_add_left]
  change ⟪w, L v⟫_ℝ + ⟪v, L w⟫_ℝ = ⟪L w, v⟫_ℝ + ⟪L w, v⟫_ℝ
  rw [hsym w v, real_inner_comm v (L w)]

theorem contDiff_quadForm_sub {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) - c) := by
  let L := (euclideanCLMToMatrix m m).symm M
  have hquad : (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) - c) =
      fun z ↦ ⟪z, L z⟫_ℝ - c :=
    funext fun z ↦ by rw [inner_symm_matrix_eq_dotProduct M]
  rw [hquad]
  exact (contDiff_id.inner ℝ L.contDiff).sub contDiff_const

/-- Exact Fréchet derivative of `restrictedLoss α B b` (`0 < α`, symmetric `B i`). -/
theorem hasFDerivAt_restrictedLoss {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (restrictedLoss α B b) (innerSL ℝ (restrictedLossGrad α B b w)) w := by
  have hitem : ∀ i : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦
        huberScore α (z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i))
        (huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
          innerSL ℝ ((2 : ℝ) • (euclideanCLMToMatrix m m).symm (B i) w)) w := fun i ↦
    (hasDerivAt_huberScore hα (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)).comp_hasFDerivAt
      (h₂ := huberScore α) w (hasFDerivAt_quadForm_sub (hB i) (b i) w)
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin n, huberScore α (z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i))
      (∑ i : Fin n, huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
        innerSL ℝ ((2 : ℝ) • (euclideanCLMToMatrix m m).symm (B i) w)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ hitem i
  have hloss : HasFDerivAt (restrictedLoss α B b)
      ((1 / (n : ℝ)) • ∑ i : Fin n, huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
        innerSL ℝ ((2 : ℝ) • (euclideanCLMToMatrix m m).symm (B i) w)) w := by
    rw [show restrictedLoss α B b = fun z ↦
        (1 / (n : ℝ)) * ∑ i : Fin n, huberScore α (z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) from rfl]
    exact hsum.const_mul (1 / (n : ℝ))
  refine hloss.congr_fderiv ?_
  ext v
  simp only [restrictedLossGrad, smul_apply, sum_apply,
    innerSL_apply_apply, smul_eq_mul, sum_inner, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `restrictedLoss` is $C^1$ everywhere (`0 < α`, symmetric `B i`). -/
theorem contDiff_one_restrictedLoss {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ) :
    ContDiff ℝ 1 (restrictedLoss α B b) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ (hasFDerivAt_restrictedLoss hα hB b w).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (restrictedLoss α B b) =
      fun w ↦ innerSL ℝ (restrictedLossGrad α B b w) :=
    funext fun w ↦ (hasFDerivAt_restrictedLoss hα hB b w).fderiv
  rw [hfeq]
  have hgrad_cont : Continuous (restrictedLossGrad α B b) := by
    have hi : ∀ i : Fin n, Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
        huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
          (euclideanCLMToMatrix m m).symm (B i) w) := fun i ↦ by
      have hc1 : Continuous (fun w : EuclideanSpace ℝ (Fin m) ↦
          huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)) :=
        (continuous_huberScoreDeriv α).comp (contDiff_quadForm_sub (B i) (b i)).continuous
      exact hc1.smul ((euclideanCLMToMatrix m m).symm (B i)).continuous
    unfold restrictedLossGrad
    fun_prop
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).continuous.comp hgrad_cont

private lemma hasFDerivAt_norm_clm_rpow_half {m q : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q))
    {w : EuclideanSpace ℝ (Fin m)} (hw : L w ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖L z‖ ^ ((1 : ℝ) / 2))
      (innerSL ℝ ((1 / (2 * ‖L w‖ ^ ((3 : ℝ) / 2))) • L.adjoint (L w))) w := by
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖L z‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (L w)).comp L) w :=
    (hasStrictFDerivAt_norm_sq (L w)).hasFDerivAt.comp w L.hasFDerivAt
  have hpos : 0 < ‖L w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hw)
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 4))
      (((1 : ℝ) / 4) * (‖L w‖ ^ 2) ^ ((1 : ℝ) / 4 - 1)) (‖L w‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖L z‖ ^ ((1 : ℝ) / 2)) =
      fun z ↦ (‖L z‖ ^ 2) ^ ((1 : ℝ) / 4) := by
    funext z
    rw [← Real.rpow_natCast ‖L z‖, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    norm_num
  rw [hfun]
  refine (hrpow.comp_hasFDerivAt w hsq).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left]
  have hn_pos : 0 < ‖L w‖ := norm_pos_iff.2 hw
  have hpow_eq : (‖L w‖ ^ 2) ^ ((1 : ℝ) / 4 - 1) = (‖L w‖ ^ ((3 : ℝ) / 2))⁻¹ := by
    have hneg : ‖L w‖ ^ (-((3 : ℝ) / 2)) = (‖L w‖ ^ ((3 : ℝ) / 2))⁻¹ :=
      Real.rpow_neg hn_pos.le ((3 : ℝ) / 2)
    rw [← Real.rpow_natCast ‖L w‖, ← Real.rpow_mul hn_pos.le,
      show (2 : ℕ) * ((1 : ℝ) / 4 - 1) = -((3 : ℝ) / 2) by norm_num, hneg]
  rw [hpow_eq]
  field_simp [hn_pos.ne']
  ring

/-- Exact Fréchet derivative of `restrictedReg D` at any point where all blocks `D r w ≠ 0`. -/
theorem hasFDerivAt_restrictedReg {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    HasFDerivAt (restrictedReg D) (innerSL ℝ (restrictedRegGrad D w)) w := by
  have hsum := HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
    hasFDerivAt_norm_clm_rpow_half (D r) (hw r)
  refine hsum.congr_fderiv ?_
  ext v
  simp [restrictedRegGrad, sum_apply]

/-- `restrictedReg D` is $C^1$ at any point where all blocks `D r w ≠ 0`. -/
theorem contDiffAt_one_restrictedReg {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    ContDiffAt ℝ 1 (restrictedReg D) w := by
  refine ContDiffAt.sum fun r _ ↦ ?_
  have hpos : 0 < ‖D r w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 (hw r))
  have hsq : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D r z‖ ^ 2) w :=
    (((contDiff_id.norm_sq ℝ).comp (D r).contDiff).of_le le_top).contDiffAt
  have hrpow : ContDiffAt ℝ 1 (fun t : ℝ ↦ t ^ ((1 : ℝ) / 4)) (‖D r w‖ ^ 2) :=
    Real.contDiffAt_rpow_const (n := 1) (Or.inl hpos.ne')
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D r z‖ ^ ((1 : ℝ) / 2)) =
      fun z ↦ (‖D r z‖ ^ 2) ^ ((1 : ℝ) / 4) := by
    funext z
    rw [← Real.rpow_natCast ‖D r z‖, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    norm_num
  rw [hfun]
  exact hrpow.comp w hsq

theorem hasFDerivAt_restrictedRegGrad {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0) :
    HasFDerivAt (restrictedRegGrad D) (restrictedRegHessOp D w) w := by
  refine HasFDerivAt.fun_sum fun r _ ↦ ?_
  let L := D r
  have hLw : L w ≠ 0 := hw r
  have hpos : 0 < ‖L w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hLw)
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖L z‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ (L w)).comp L) w :=
    (hasStrictFDerivAt_norm_sq (L w)).hasFDerivAt.comp w L.hasFDerivAt
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(3 : ℝ) / 4))
      ((1 / 2 : ℝ) * ((-(3 : ℝ) / 4) * (‖L w‖ ^ 2) ^ (-(3 : ℝ) / 4 - 1))) (‖L w‖ ^ 2) :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul (1 / 2 : ℝ)
  have hcomp := hrpow.comp_hasFDerivAt w hsq
  have hscalar_fun : (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 / (2 * ‖L z‖ ^ ((3 : ℝ) / 2))) =
      fun z ↦ (1 / 2 : ℝ) * (‖L z‖ ^ 2) ^ (-(3 : ℝ) / 4) := by
    funext z
    by_cases hLz : L z = 0
    · simp [hLz, Real.zero_rpow]
    · have hnp : 0 < ‖L z‖ := norm_pos_iff.2 hLz
      have hneg : ‖L z‖ ^ (-((3 : ℝ) / 2)) = (‖L z‖ ^ ((3 : ℝ) / 2))⁻¹ :=
        Real.rpow_neg hnp.le ((3 : ℝ) / 2)
      rw [← Real.rpow_natCast ‖L z‖, ← Real.rpow_mul hnp.le,
        show (2 : ℕ) * (-(3 : ℝ) / 4) = -((3 : ℝ) / 2) by norm_num, hneg]
      ring
  have hscalar : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 / (2 * ‖L z‖ ^ ((3 : ℝ) / 2)))
      (((1 / 2 : ℝ) * ((-(3 : ℝ) / 4) * (‖L w‖ ^ 2) ^ (-(3 : ℝ) / 4 - 1))) •
        (((2 : ℕ) • innerSL ℝ (L w)).comp L)) w := by
    rw [hscalar_fun]
    exact hcomp
  have hvec : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin m) ↦ L.adjoint (L z))
      (L.adjoint.comp L) w :=
    (L.adjoint.comp L).hasFDerivAt
  refine (hscalar.smul hvec).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  dsimp only [L]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul]
  have hn_pos : 0 < ‖D r w‖ := norm_pos_iff.2 (hw r)
  have hpow7 : (‖D r w‖ ^ 2) ^ (-(3 : ℝ) / 4 - 1) = (‖D r w‖ ^ ((7 : ℝ) / 2))⁻¹ := by
    have hneg : ‖D r w‖ ^ (-((7 : ℝ) / 2)) = (‖D r w‖ ^ ((7 : ℝ) / 2))⁻¹ :=
      Real.rpow_neg hn_pos.le ((7 : ℝ) / 2)
    rw [← Real.rpow_natCast ‖D r w‖, ← Real.rpow_mul hn_pos.le,
      show (2 : ℕ) * (-(3 : ℝ) / 4 - 1) = -((7 : ℝ) / 2) by norm_num, hneg]
  rw [hpow7]
  have hcoef :
      (1 / 2 : ℝ) * (-(3 : ℝ) / 4 * (‖D r w‖ ^ ((7 : ℝ) / 2))⁻¹) * (2 * ⟪D r w, D r v⟫_ℝ) =
        -(3 / (4 * ‖D r w‖ ^ ((7 : ℝ) / 2)) * ⟪D r w, D r v⟫_ℝ) := by
    field_simp [hn_pos.ne']
  rw [hcoef, neg_smul, sub_eq_add_neg, smul_smul, add_comm]

private lemma norm_sq_sum_of_pairwise_orthogonal {s m : ℕ}
    (y : Fin s → EuclideanSpace ℝ (Fin m))
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → ⟪y r₁, y r₂⟫_ℝ = 0) :
    ‖∑ r : Fin s, y r‖ ^ 2 = ∑ r : Fin s, ‖y r‖ ^ 2 := by
  classical
  have hgen : ∀ S : Finset (Fin s), ‖∑ r ∈ S, y r‖ ^ 2 = ∑ r ∈ S, ‖y r‖ ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih, inner_sum]
      have hzero : ∑ r ∈ T, ⟪y a, y r⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun r hr ↦ horth a r (fun heq ↦ ha (heq ▸ hr))
      rw [hzero]
      ring
  exact hgen Finset.univ

/-- Operator-norm bound on `restrictedRegHessOp D w` for pairwise orthogonal partial-isometry
coordinate blocks `D r` with block constant `c_block ∈ {1/2, 1}` (`lines 1457, 1465`). -/
theorem opNorm_restrictedRegHessOp_le {m s q : ℕ}
    (D : Fin s → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin q)))
    (horth_cross : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → ∀ (y₁ y₂ : EuclideanSpace ℝ (Fin q)),
      ⟪(D r₁).adjoint y₁, (D r₂).adjoint y₂⟫_ℝ = 0)
    (hiso : ∀ r : Fin s, ∀ y : EuclideanSpace ℝ (Fin q), ‖(D r).adjoint y‖ = ‖y‖)
    (hsum_sq : ∀ v : EuclideanSpace ℝ (Fin m), ∑ r : Fin s, ‖D r v‖ ^ 2 ≤ ‖v‖ ^ 2)
    {c_block : ℝ} (hc_pos : 0 < c_block)
    (hblock : ∀ (_r : Fin s) (y z : EuclideanSpace ℝ (Fin q)), y ≠ 0 →
      ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ ≤ c_block * ‖z‖)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ∀ r, D r w ≠ 0)
    {M_reg : ℝ} (hM_nn : 0 ≤ M_reg) (hM_reg : ∀ r : Fin s, ‖D r w‖ ^ (-(3 : ℝ) / 2) ≤ M_reg) :
    ‖restrictedRegHessOp D w‖ ≤ (c_block / 2) * M_reg := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hM_nn) fun v ↦ ?_
  let u : Fin s → EuclideanSpace ℝ (Fin q) := fun r ↦
    (1 / (2 * ‖D r w‖ ^ ((3 : ℝ) / 2))) •
      (D r v - (3 * ⟪D r w, D r v⟫_ℝ / (2 * ‖D r w‖ ^ 2)) • D r w)
  have hhv : restrictedRegHessOp D w v = ∑ r : Fin s, (D r).adjoint (u r) := by
    simp only [restrictedRegHessOp, sum_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnw : 0 < ‖D r w‖ := norm_pos_iff.2 (hw r)
    have hpow : ‖D r w‖ ^ ((7 : ℝ) / 2) = ‖D r w‖ ^ ((3 : ℝ) / 2) * ‖D r w‖ ^ 2 := by
      rw [← Real.rpow_natCast ‖D r w‖, ← Real.rpow_add hnw]
      congr 1
      norm_num
    dsimp only [u]
    simp only [map_sub, map_smul, smul_sub, smul_smul]
    rw [hpow]
    congr 2
    field_simp [hnw.ne']
    ring
  have hsq_sum : ‖restrictedRegHessOp D w v‖ ^ 2 = ∑ r : Fin s, ‖u r‖ ^ 2 := by
    rw [hhv, norm_sq_sum_of_pairwise_orthogonal (fun r ↦ (D r).adjoint (u r))
      (fun r₁ r₂ hne ↦ horth_cross r₁ r₂ hne (u r₁) (u r₂))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hiso r (u r)]
  have hu_le : ∀ r : Fin s, ‖u r‖ ≤ (c_block / 2) * M_reg * ‖D r v‖ := fun r ↦ by
    have hnw : 0 < ‖D r w‖ := norm_pos_iff.2 (hw r)
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hinv : (2 * ‖D r w‖ ^ ((3 : ℝ) / 2))⁻¹ = (1 / 2) * ‖D r w‖ ^ (-((3 : ℝ) / 2)) := by
      rw [Real.rpow_neg hnw.le]
      ring
    rw [one_div, hinv, show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring]
    calc (1 / 2) * ‖D r w‖ ^ (-(3 : ℝ) / 2) *
          ‖D r v - (3 * ⟪D r w, D r v⟫_ℝ / (2 * ‖D r w‖ ^ 2)) • D r w‖
        ≤ (1 / 2) * M_reg * (c_block * ‖D r v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hM_reg r) (by positivity))
            (hblock r (D r w) (D r v) (hw r)) (norm_nonneg _) (by positivity)
      _ = (c_block / 2) * M_reg * ‖D r v‖ := by ring
  have hsq_le : ‖restrictedRegHessOp D w v‖ ^ 2 ≤ ((c_block / 2) * M_reg * ‖v‖) ^ 2 := by
    rw [hsq_sum]
    calc ∑ r : Fin s, ‖u r‖ ^ 2
        ≤ ∑ r : Fin s, ((c_block / 2) * M_reg * ‖D r v‖) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ sq_le_sq.2 (by
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hM_nn) (norm_nonneg _))]
            exact hu_le r)
      _ = ((c_block / 2) * M_reg) ^ 2 * ∑ r : Fin s, ‖D r v‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ ≤ ((c_block / 2) * M_reg) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hsum_sq v) (sq_nonneg _)
      _ = ((c_block / 2) * M_reg * ‖v‖) ^ 2 := by ring
  have h1 : 0 ≤ ‖restrictedRegHessOp D w v‖ := norm_nonneg _
  have h2 : 0 ≤ (c_block / 2) * M_reg * ‖v‖ := by positivity
  nlinarith

/-- Individual measurement summand of `restrictedLossGrad`. -/
@[expose] noncomputable def restrictedLossGradAtom {n m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (2 / (n : ℝ)) • (huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
    (euclideanCLMToMatrix m m).symm (B i) w)

/-- Definitional unfolding of `restrictedLossGradAtom`. -/
theorem restrictedLossGradAtom_def {n m : ℕ} (α : ℝ)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin m)) :
    restrictedLossGradAtom α B b i w =
      (2 / (n : ℝ)) • (huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) •
        (euclideanCLMToMatrix m m).symm (B i) w) := rfl

private lemma hasFDerivAt_restrictedSmoothQuad {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (c : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) - c) • (euclideanCLMToMatrix m m).symm M z)
      ((euclideanCLMToMatrix m m).symm
        (Matrix.of fun r col ↦
          2 * (M *ᵥ w.ofLp) r * (M *ᵥ w.ofLp) col +
            (w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) - c) * M r col)) w := by
  let L := (euclideanCLMToMatrix m m).symm M
  refine ((hasFDerivAt_quadForm_sub hM c w).smul (L.hasFDerivAt (x := w))).congr_fderiv ?_
  ext v r
  dsimp only [L]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ofLp_euclideanCLMToMatrix_symm_apply]
  rw [real_inner_comm, inner_symm_matrix_eq_dotProduct M]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun col _ ↦ ?_
    ring

theorem locallyLipschitzAt_restrictedLossGradAtom {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (b : Fin n → ℝ)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin m)) :
    LocallyLipschitzAt (restrictedLossGradAtom α B b i) w := by
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i
  let L := (euclideanCLMToMatrix m m).symm (B i)
  have hq_lip : LocallyLipschitzAt q w :=
    (((contDiff_quadForm_sub (B i) (b i)).of_le le_top).contDiffAt (n := 1)).locallyLipschitzAt
  have hd_lip : LocallyLipschitzAt (fun z ↦ huberScoreDeriv α (q z)) w :=
    ((lipschitzWith_one_huberScoreDeriv hα.le).locallyLipschitzAt (q w)).comp hq_lip
  obtain ⟨K₁, U₁, hU₁, hl₁⟩ := hd_lip
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU₁
  let R : ℝ := ‖w‖ + r
  have hR_nn : 0 ≤ R := by positivity
  have hK_nn : 0 ≤ (2 / (n : ℝ)) * ((K₁ : ℝ) * (‖L‖ * R) + α * ‖L‖) := by
    have : 0 ≤ (K₁ : ℝ) := K₁.coe_nonneg
    positivity
  let K : ℝ≥0 := ⟨(2 / (n : ℝ)) * ((K₁ : ℝ) * (‖L‖ * R) + α * ‖L‖), hK_nn⟩
  refine ⟨K, Metric.ball w r, Metric.ball_mem_nhds w hr,
    lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by
    have : ‖x - w‖ < r := by simpa [dist_eq_norm] using hx
    linarith [norm_sub_norm_le x w]
  rw [dist_eq_norm]
  have hsplit : restrictedLossGradAtom α B b i x - restrictedLossGradAtom α B b i y =
      (2 / (n : ℝ)) •
        ((huberScoreDeriv α (q x) - huberScoreDeriv α (q y)) • L x +
          huberScoreDeriv α (q y) • (L x - L y)) := by
    dsimp only [restrictedLossGradAtom, q, L]
    rw [sub_smul, smul_sub, ← smul_sub]
    congr 1
    abel
  rw [hsplit, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖(huberScoreDeriv α (q x) - huberScoreDeriv α (q y)) • L x‖ ≤
      (K₁ * (‖L‖ * R)) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hq_sub : |huberScoreDeriv α (q x) - huberScoreDeriv α (q y)| ≤ K₁ * ‖x - y‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hl₁.dist_le_mul x (hball hx) y (hball hy)
    have hLx : ‖L x‖ ≤ ‖L‖ * R :=
      (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))
    calc |huberScoreDeriv α (q x) - huberScoreDeriv α (q y)| * ‖L x‖
        ≤ (K₁ * ‖x - y‖) * (‖L‖ * R) :=
          mul_le_mul hq_sub hLx (norm_nonneg _) (by positivity)
      _ = (K₁ * (‖L‖ * R)) * ‖x - y‖ := by ring
  have h2 : ‖huberScoreDeriv α (q y) • (L x - L y)‖ ≤ (α * ‖L‖) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, ← map_sub]
    calc |huberScoreDeriv α (q y)| * ‖L (x - y)‖
        ≤ α * (‖L‖ * ‖x - y‖) :=
          mul_le_mul (abs_huberScoreDeriv_le hα.le _) (L.le_opNorm _) (norm_nonneg _) hα.le
      _ = (α * ‖L‖) * ‖x - y‖ := by ring
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  calc (2 / (n : ℝ)) *
        ‖(huberScoreDeriv α (q x) - huberScoreDeriv α (q y)) • L x +
          huberScoreDeriv α (q y) • (L x - L y)‖
      ≤ (2 / (n : ℝ)) * ((K₁ * (‖L‖ * R)) * ‖x - y‖ + (α * ‖L‖) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (K : ℝ) * ‖x - y‖ := by
        change _ = ((2 / (n : ℝ)) * ((K₁ : ℝ) * (‖L‖ * R) + α * ‖L‖)) * ‖x - y‖
        ring

private lemma fderiv_restrictedLossGradAtom_of_lt {n m : ℕ} {α : ℝ} (_hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (i : Fin n) {w : EuclideanSpace ℝ (Fin m)}
    (hlt : |w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i| < α) :
    HasFDerivAt (restrictedLossGradAtom α B b i)
      ((euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b w i)) w := by
  let U : Set (EuclideanSpace ℝ (Fin m)) :=
    {z | |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| < α}
  have hU_open : IsOpen U :=
    isOpen_lt (contDiff_quadForm_sub (B i) (b i)).continuous.abs continuous_const
  have hev : restrictedLossGradAtom α B b i =ᶠ[𝓝 w]
      fun z ↦ (2 / (n : ℝ)) •
        ((z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) • (euclideanCLMToMatrix m m).symm (B i) z) := by
    filter_upwards [hU_open.mem_nhds hlt] with z hz
    simp only [restrictedLossGradAtom, huberScoreDeriv_of_abs_le (le_of_lt hz)]
  refine (((hasFDerivAt_restrictedSmoothQuad (hB i) (b i) w).const_smul (2 / (n : ℝ))).congr_fderiv
    ?_).congr_of_eventuallyEq hev
  rw [← map_smul]
  congr 1

private lemma fderiv_restrictedLossGradAtom_of_gt {n m : ℕ} {α : ℝ} (hα : 0 < α)
    (B : Fin n → Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ)
    (i : Fin n) {w : EuclideanSpace ℝ (Fin m)}
    (hgt : α < |w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i|) :
    HasFDerivAt (restrictedLossGradAtom α B b i)
      ((euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b w i)) w := by
  let L := (euclideanCLMToMatrix m m).symm (B i)
  let c_out : ℝ := (2 / (n : ℝ)) * huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)
  have hconst_deriv : HasFDerivAt (fun z ↦ c_out • L z) (c_out • L) w :=
    L.hasFDerivAt.const_smul c_out
  have hev : restrictedLossGradAtom α B b i =ᶠ[𝓝 w] fun z ↦ c_out • L z := by
    rcases le_or_gt 0 (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) with hnn | hneg
    · have hw_pos : α < w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i := by rwa [abs_of_nonneg hnn] at hgt
      have hU2 : IsOpen {z : EuclideanSpace ℝ (Fin m) | α < z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i} :=
        isOpen_lt continuous_const (contDiff_quadForm_sub (B i) (b i)).continuous
      filter_upwards [hU2.mem_nhds hw_pos] with z (hz : α < z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i)
      have hznn : 0 ≤ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i := hα.le.trans hz.le
      have hzabs : α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| := by rwa [abs_of_nonneg hznn]
      dsimp only [restrictedLossGradAtom, c_out, L]
      rw [huberScoreDeriv_of_lt_abs_of_nonneg hzabs hznn,
        huberScoreDeriv_of_lt_abs_of_nonneg hgt hnn, smul_smul]
    · have hw_neg : w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i < -α := by
        rw [abs_of_neg hneg] at hgt
        linarith
      have hU2 : IsOpen {z : EuclideanSpace ℝ (Fin m) | z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i < -α} :=
        isOpen_lt (contDiff_quadForm_sub (B i) (b i)).continuous continuous_const
      filter_upwards [hU2.mem_nhds hw_neg] with z (hz : z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i < -α)
      have hzneg : z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i < 0 := by linarith
      have hzabs : α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| := by rw [abs_of_neg hzneg]; linarith
      dsimp only [restrictedLossGradAtom, c_out, L]
      rw [huberScoreDeriv_of_lt_abs_of_neg hα.le hzabs hzneg,
        huberScoreDeriv_of_lt_abs_of_neg hα.le hgt hneg, smul_smul]
  refine (hconst_deriv.congr_of_eventuallyEq hev).congr_fderiv ?_
  dsimp only [c_out, L]
  rw [restrictedOutlierHessBlock, map_smul]

private lemma fderiv_restrictedLossGradAtom_dichotomy {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (i : Fin n) {w : EuclideanSpace ℝ (Fin m)}
    (hd : DifferentiableAt ℝ (restrictedLossGradAtom α B b i) w) :
    fderiv ℝ (restrictedLossGradAtom α B b i) w =
        (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b w i) ∨
      fderiv ℝ (restrictedLossGradAtom α B b i) w =
        (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b w i) := by
  by_cases hn0 : n = 0
  · subst hn0
    left
    have h0 : restrictedLossGradAtom α B b i = fun _ ↦ 0 := by
      ext z r
      simp [restrictedLossGradAtom]
    have ho0 : restrictedOutlierHessBlock 0 α B b w i = 0 := by
      ext r c
      simp [restrictedOutlierHessBlock]
    rw [h0, ho0]
    simp
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  let q : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i
  let L := (euclideanCLMToMatrix m m).symm (B i)
  rcases lt_trichotomy |q w| α with hlt | heq | hgt
  · exact Or.inr (fderiv_restrictedLossGradAtom_of_lt hα hB b i hlt).fderiv
  · by_cases hLw : L w = 0
    · right
      have hBi_w : B i *ᵥ w.ofLp = 0 := by
        have := congrArg WithLp.ofLp hLw
        simpa [L, ofLp_euclideanCLMToMatrix_symm_apply] using this
      have hgrad_at : HasFDerivAt (restrictedLossGradAtom α B b i)
          ((2 / (n : ℝ) * huberScoreDeriv α (q w)) • L) w := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        have hq_quad : ∀ h : EuclideanSpace ℝ (Fin m),
            q (w + h) - q w = h.ofLp ⬝ᵥ (B i *ᵥ h.ofLp) := fun h ↦ by
          have hwBi_h : w.ofLp ⬝ᵥ (B i *ᵥ h.ofLp) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hB i).eq, hBi_w,
              zero_dotProduct]
          dsimp only [q]
          rw [WithLp.ofLp_add, Matrix.mulVec_add, hBi_w, zero_add, add_dotProduct,
            dotProduct_zero, hwBi_h]
          ring
        have hdiff_eq : ∀ h : EuclideanSpace ℝ (Fin m),
            restrictedLossGradAtom α B b i (w + h) - restrictedLossGradAtom α B b i w -
              ((2 / (n : ℝ) * huberScoreDeriv α (q w)) • L) h =
            (2 / (n : ℝ)) • ((huberScoreDeriv α (q (w + h)) - huberScoreDeriv α (q w)) • L h) :=
          fun h ↦ by
            have hLwh : L (w + h) = L h := by rw [map_add, hLw, zero_add]
            dsimp only [restrictedLossGradAtom, q, L]
            rw [hLwh, hLw, smul_zero, smul_zero, sub_zero, smul_apply, sub_smul, smul_sub,
              smul_smul, smul_smul]
        have hbound : ∀ h : EuclideanSpace ℝ (Fin m),
            ‖restrictedLossGradAtom α B b i (w + h) - restrictedLossGradAtom α B b i w -
              ((2 / (n : ℝ) * huberScoreDeriv α (q w)) • L) h‖ ≤
            ((2 / (n : ℝ)) * ‖L‖ ^ 2) * (‖h‖ ^ 2 * ‖h‖) := fun h ↦ by
          rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs]
          have h1 : |huberScoreDeriv α (q (w + h)) - huberScoreDeriv α (q w)| ≤ ‖L‖ * ‖h‖ ^ 2 := by
            calc |huberScoreDeriv α (q (w + h)) - huberScoreDeriv α (q w)|
                ≤ |q (w + h) - q w| := abs_huberScoreDeriv_sub_le hα.le _ _
              _ = |h.ofLp ⬝ᵥ (B i *ᵥ h.ofLp)| := by rw [hq_quad]
              _ = |⟪h, L h⟫_ℝ| := by rw [inner_symm_matrix_eq_dotProduct (B i)]
              _ ≤ ‖h‖ * ‖L h‖ := abs_real_inner_le_norm h (L h)
              _ ≤ ‖h‖ * (‖L‖ * ‖h‖) := mul_le_mul_of_nonneg_left (L.le_opNorm h) (norm_nonneg _)
              _ = ‖L‖ * ‖h‖ ^ 2 := by ring
          calc (2 / (n : ℝ)) *
                (|huberScoreDeriv α (q (w + h)) - huberScoreDeriv α (q w)| * ‖L h‖)
              ≤ (2 / (n : ℝ)) * ((‖L‖ * ‖h‖ ^ 2) * (‖L‖ * ‖h‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 (L.le_opNorm h) (norm_nonneg _) (by positivity)) (by positivity)
            _ = ((2 / (n : ℝ)) * ‖L‖ ^ 2) * (‖h‖ ^ 2 * ‖h‖) := by ring
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        let C : ℝ := (2 / (n : ℝ)) * ‖L‖ ^ 2 + 1
        have hC : 0 < C := by positivity
        let δ : ℝ := min 1 (c / C)
        have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc hC)
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hδ] with h hh
        have hh_lt : ‖h‖ < δ := by simpa [dist_zero_right] using hh
        have hh_le1 : ‖h‖ ≤ 1 := hh_lt.le.trans (min_le_left _ _)
        have hh_lec : ‖h‖ ≤ c / C := hh_lt.le.trans (min_le_right _ _)
        calc ‖restrictedLossGradAtom α B b i (w + h) - restrictedLossGradAtom α B b i w -
                ((2 / (n : ℝ) * huberScoreDeriv α (q w)) • L) h‖
            ≤ ((2 / (n : ℝ)) * ‖L‖ ^ 2) * (‖h‖ ^ 2 * ‖h‖) := hbound h
          _ ≤ C * (‖h‖ * ‖h‖) := by
              have hsq_le : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
              have hleC : (2 / (n : ℝ)) * ‖L‖ ^ 2 ≤ C := by dsimp [C]; linarith
              exact mul_le_mul hleC (mul_le_mul_of_nonneg_right hsq_le (norm_nonneg h))
                (by positivity) hC.le
          _ = (C * ‖h‖) * ‖h‖ := by ring
          _ ≤ c * ‖h‖ :=
              mul_le_mul_of_nonneg_right ((le_div_iff₀' hC).1 hh_lec) (norm_nonneg h)
      rw [hgrad_at.fderiv, huberScoreDeriv_of_abs_le heq.le]
      rw [← map_smul]
      congr 1
      ext r c
      simp only [restrictedSmoothHessBlock, Matrix.smul_apply, Matrix.of_apply, hBi_w,
        Pi.zero_apply, mul_zero, zero_add, smul_eq_mul, q]
      ring
    · exfalso
      let v : EuclideanSpace ℝ (Fin m) := L w
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hLw)
      let φ : ℝ → ℝ := fun t ↦ ⟪v, restrictedLossGradAtom α B b i (w + t • v)⟫_ℝ
      have hφ_diff : DifferentiableAt ℝ φ 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
        have hd0 : HasFDerivAt (restrictedLossGradAtom α B b i)
            (fderiv ℝ (restrictedLossGradAtom α B b i) w) (w + (0 : ℝ) • v) := by
          simpa using hd.hasFDerivAt
        have hcomp1 : HasDerivAt (fun t : ℝ ↦ restrictedLossGradAtom α B b i (w + t • v))
            (fderiv ℝ (restrictedLossGradAtom α B b i) w v) 0 :=
          hd0.comp_hasDerivAt (l := restrictedLossGradAtom α B b i) 0 hline
        exact ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt (l := ⇑(innerSL ℝ v)) 0
          hcomp1).differentiableAt
      have hslope := hasDerivAt_iff_tendsto_slope.1 hφ_diff.hasDerivAt
      have hq_line : ∀ t : ℝ, q (w + t • v) = q w + 2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, L v⟫_ℝ := by
        intro t
        have hsym_wv : ⟪w, L v⟫_ℝ = ⟪v, v⟫_ℝ := by
          dsimp only [v, L]
          rw [inner_symm_matrix_eq_dotProduct (B i), real_inner_comm,
            inner_symm_matrix_eq_dotProduct (B i), Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, (hB i).eq, dotProduct_comm]
        dsimp only [q]
        rw [← inner_symm_matrix_eq_dotProduct (B i), ← inner_symm_matrix_eq_dotProduct (B i),
          map_add, map_smul, inner_add_left,
          inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hsym_wv, real_inner_self_eq_norm_sq]
        ring
      have hquad_small : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * |⟪v, L v⟫_ℝ| < ‖v‖ ^ 2 := by
        have ht0 : Tendsto (fun t : ℝ ↦ |t| * |⟪v, L v⟫_ℝ|) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ)).mul_const |⟪v, L v⟫_ℝ|
        exact ht0.eventually (gt_mem_nhds hv_pos)
      have hquad_2a : ∀ᶠ t in 𝓝 (0 : ℝ), |2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, L v⟫_ℝ| < α := by
        have ht0 : Tendsto (fun t : ℝ ↦ |2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, L v⟫_ℝ|) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ |2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, L v⟫_ℝ|) := by
            fun_prop
          simpa using hc.tendsto (0 : ℝ)
        exact ht0.eventually (gt_mem_nhds hα)
      have hφ_val : ∀ t : ℝ,
          φ t = (2 / (n : ℝ)) * huberScoreDeriv α (q (w + t • v)) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) :=
        fun t ↦ by
          dsimp only [φ, restrictedLossGradAtom]
          rw [map_add, map_smul, inner_smul_right, inner_smul_right, inner_add_right,
            inner_smul_right, real_inner_self_eq_norm_sq]
          ring
      have hsign : ∀ t : ℝ, |t| * |⟪v, L v⟫_ℝ| < ‖v‖ ^ 2 →
          0 < t → 0 < 2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, L v⟫_ℝ := fun t h1 ht ↦ by
        have habs : |t * ⟪v, L v⟫_ℝ| < ‖v‖ ^ 2 := by simpa [abs_mul] using h1
        have hgt1 : -‖v‖ ^ 2 < t * ⟪v, L v⟫_ℝ := by linarith [(abs_lt.1 habs).1]
        nlinarith
      have hsign_neg : ∀ t : ℝ, |t| * |⟪v, L v⟫_ℝ| < ‖v‖ ^ 2 →
          t < 0 → 2 * t * ‖v‖ ^ 2 + t ^ 2 * ⟪v, L v⟫_ℝ < 0 := fun t h1 ht ↦ by
        have habs : |t * ⟪v, L v⟫_ℝ| < ‖v‖ ^ 2 := by simpa [abs_mul] using h1
        have hgt1 : -‖v‖ ^ 2 < t * ⟪v, L v⟫_ℝ := by linarith [(abs_lt.1 habs).1]
        have hneg_t : 0 < -t := by linarith
        have hprod : (-t) * (-‖v‖ ^ 2) < (-t) * (t * ⟪v, L v⟫_ℝ) :=
          mul_lt_mul_of_pos_left hgt1 hneg_t
        nlinarith
      have hioi_sub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (hx : 0 < _) ↦ hx.ne'
      have hiio_sub : Set.Iio (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ (hx : _ < 0) ↦ hx.ne
      rcases abs_eq hα.le |>.1 heq with hpos_a | hneg_a
      · have hpos_side : Tendsto (slope φ 0) (𝓝[>] 0)
            (𝓝 ((2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ)) := by
          have hev_p : ∀ᶠ t in 𝓝[>] (0 : ℝ),
              slope φ 0 t = (2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ := by
            filter_upwards [nhdsWithin_le_nhds hquad_small, nhdsWithin_le_nhds hquad_2a,
              self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
            have hp := hsign t h1 ht
            have hq_nn : 0 ≤ q (w + t • v) := by rw [hq_line, hpos_a]; linarith
            have hq_gt : α < |q (w + t • v)| := by
              rw [abs_of_nonneg hq_nn, hq_line, hpos_a]
              linarith
            have hq0_le : |q w| ≤ α := le_of_eq heq
            rw [slope_def_field, sub_zero, hφ_val t, hφ_val 0, zero_smul, add_zero,
              huberScoreDeriv_of_lt_abs_of_nonneg hq_gt hq_nn,
              huberScoreDeriv_of_abs_le hq0_le, hpos_a]
            simp only [zero_mul, add_zero]
            field_simp [ht.ne']
            ring
          exact tendsto_const_nhds.congr' (hev_p.mono fun _ h ↦ h.symm)
        have hneg_side : Tendsto (slope φ 0) (𝓝[<] 0)
            (𝓝 ((2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ +
              (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2)) := by
          have hev_n : ∀ᶠ t in 𝓝[<] (0 : ℝ),
              slope φ 0 t = (2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ +
                (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) := by
            filter_upwards [nhdsWithin_le_nhds hquad_small, nhdsWithin_le_nhds hquad_2a,
              self_mem_nhdsWithin] with t h1 h2 (ht : t < 0)
            have hn := hsign_neg t h1 ht
            have hq_le : |q (w + t • v)| ≤ α := by
              rw [hq_line, hpos_a, abs_le]
              have hlt_a := (abs_lt.1 h2).1
              constructor <;> linarith
            have hq0_le : |q w| ≤ α := le_of_eq heq
            rw [slope_def_field, sub_zero, hφ_val t, hφ_val 0, zero_smul, add_zero,
              huberScoreDeriv_of_abs_le hq_le, huberScoreDeriv_of_abs_le hq0_le, hq_line, hpos_a]
            simp only [zero_mul, add_zero]
            field_simp [ht.ne]
            ring
          have hlim_n : Tendsto (fun t : ℝ ↦ (2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ +
              (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ))
              (𝓝[<] 0) (𝓝 ((2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ +
                (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2)) := by
            have hc : Continuous (fun t : ℝ ↦ (2 / (n : ℝ)) * α * ⟪v, L v⟫_ℝ +
                (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ)) := by
              fun_prop
            simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          exact hlim_n.congr' (hev_n.mono fun _ h ↦ h.symm)
        have hd_p := tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 hioi_sub)) hpos_side
        have hd_n := tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 hiio_sub)) hneg_side
        have hpos_term : 0 < (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 := by positivity
        linarith
      · have hneg_side : Tendsto (slope φ 0) (𝓝[<] 0)
            (𝓝 ((2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ)) := by
          have hev_n : ∀ᶠ t in 𝓝[<] (0 : ℝ),
              slope φ 0 t = (2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ := by
            filter_upwards [nhdsWithin_le_nhds hquad_small, nhdsWithin_le_nhds hquad_2a,
              self_mem_nhdsWithin] with t h1 h2 (ht : t < 0)
            have hn := hsign_neg t h1 ht
            have hq_neg : q (w + t • v) < 0 := by rw [hq_line, hneg_a]; linarith
            have hq_gt : α < |q (w + t • v)| := by
              rw [abs_of_neg hq_neg, hq_line, hneg_a]
              linarith
            have hq0_le : |q w| ≤ α := le_of_eq heq
            rw [slope_def_field, sub_zero, hφ_val t, hφ_val 0, zero_smul, add_zero,
              huberScoreDeriv_of_lt_abs_of_neg hα.le hq_gt hq_neg,
              huberScoreDeriv_of_abs_le hq0_le, hneg_a]
            simp only [zero_mul, add_zero]
            field_simp [ht.ne]
            ring
          exact tendsto_const_nhds.congr' (hev_n.mono fun _ h ↦ h.symm)
        have hpos_side : Tendsto (slope φ 0) (𝓝[>] 0)
            (𝓝 ((2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ +
              (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2)) := by
          have hev_p : ∀ᶠ t in 𝓝[>] (0 : ℝ),
              slope φ 0 t = (2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ +
                (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) := by
            filter_upwards [nhdsWithin_le_nhds hquad_small, nhdsWithin_le_nhds hquad_2a,
              self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
            have hp := hsign t h1 ht
            have hq_le : |q (w + t • v)| ≤ α := by
              rw [hq_line, hneg_a, abs_le]
              have hgt_a := (abs_lt.1 h2).2
              constructor <;> linarith
            have hq0_le : |q w| ≤ α := le_of_eq heq
            rw [slope_def_field, sub_zero, hφ_val t, hφ_val 0, zero_smul, add_zero,
              huberScoreDeriv_of_abs_le hq_le, huberScoreDeriv_of_abs_le hq0_le, hq_line, hneg_a]
            simp only [zero_mul, add_zero]
            field_simp [ht.ne']
            ring
          have hlim_p : Tendsto (fun t : ℝ ↦ (2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ +
              (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ))
              (𝓝[>] 0) (𝓝 ((2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ +
                (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2)) := by
            have hc : Continuous (fun t : ℝ ↦ (2 / (n : ℝ)) * (-α) * ⟪v, L v⟫_ℝ +
                (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ) * (‖v‖ ^ 2 + t * ⟪v, L v⟫_ℝ)) := by
              fun_prop
            simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          exact hlim_p.congr' (hev_p.mono fun _ h ↦ h.symm)
        have hd_n := tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 hiio_sub)) hneg_side
        have hd_p := tendsto_nhds_unique (hslope.mono_left (nhdsWithin_mono 0 hioi_sub)) hpos_side
        have hpos_term : 0 < (2 / (n : ℝ)) * (2 * ‖v‖ ^ 2) * ‖v‖ ^ 2 := by positivity
        linarith
  · exact Or.inl (fderiv_restrictedLossGradAtom_of_gt hα B b i hgt).fderiv

theorem clarkeJacobian_restrictedLossGradAtom_subset {n m : ℕ} {α : ℝ} (hα : 0 < α)
    {B : Fin n → Matrix (Fin m) (Fin m) ℝ} (hB : ∀ i, (B i).IsSymm) (b : Fin n → ℝ)
    (i : Fin n) (w : EuclideanSpace ℝ (Fin m))
    {M : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hM : M ∈ clarkeJacobian (restrictedLossGradAtom α B b i) w) :
    (∃ κ ∈ Set.Icc (0 : ℝ) 1,
        M = (1 - κ) • (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b w i) +
          κ • (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b w i)) ∧
      (|w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i| < α →
        M = (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b w i)) ∧
      (α < |w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i| →
        M = (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b w i)) := by
  let Hw := (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b w i)
  let Ow := (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b w i)
  have hconv_seg :
      ∃ κ ∈ Set.Icc (0 : ℝ) 1, M = (1 - κ) • Ow + κ • Hw := by
    let S : Set (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      segment ℝ Ow Hw
    have hS_conv : Convex ℝ S := convex_segment Ow Hw
    have hboul : bouligandJacobian (restrictedLossGradAtom α B b i) w ⊆ S := by
      rintro L ⟨u, hu_lim, hd_u, hf_lim⟩
      have hH_cont : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
          (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b z i)) := by
        let e := (euclideanCLMToMatrix m m).symm.toContinuousLinearEquiv
        refine e.continuous.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
        have hq : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) :=
          (contDiff_quadForm_sub (B i) (b i)).continuous
        have hmul : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (B i *ᵥ z.ofLp) r) := by
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
        have hmulc : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ (B i *ᵥ z.ofLp) c) := by
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
        simp only [restrictedSmoothHessBlock, Matrix.of_apply]
        fun_prop
      have hO_cont : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
          (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b z i)) := by
        let e := (euclideanCLMToMatrix m m).symm.toContinuousLinearEquiv
        refine e.continuous.comp (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
        have hd : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
            huberScoreDeriv α (z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i)) :=
          (continuous_huberScoreDeriv α).comp (contDiff_quadForm_sub (B i) (b i)).continuous
        simp only [restrictedOutlierHessBlock, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      by_cases hfreq : ∃ᶠ k in atTop,
          fderiv ℝ (restrictedLossGradAtom α B b i) (u k) =
            (euclideanCLMToMatrix m m).symm (restrictedOutlierHessBlock n α B b (u k) i)
      · obtain ⟨φ, hφ_mono, hφ0⟩ := extraction_of_frequently_atTop hfreq
        have hLO : L = Ow := tendsto_nhds_unique (hf_lim.comp hφ_mono.tendsto_atTop)
          ((hO_cont.tendsto w).comp (hu_lim.comp hφ_mono.tendsto_atTop) |>.congr'
            (.of_forall fun k ↦ (hφ0 k).symm))
        rw [hLO]
        exact left_mem_segment ℝ Ow Hw
      · rw [Filter.not_frequently] at hfreq
        have hev1 : ∀ᶠ k in atTop,
            fderiv ℝ (restrictedLossGradAtom α B b i) (u k) =
              (euclideanCLMToMatrix m m).symm (restrictedSmoothHessBlock n B b (u k) i) :=
          hfreq.mono fun k hk ↦
            (fderiv_restrictedLossGradAtom_dichotomy hα hB b i (hd_u k)).resolve_left hk
        have hLw : L = Hw := tendsto_nhds_unique hf_lim
          ((hH_cont.tendsto w).comp hu_lim |>.congr' (hev1.mono fun _ h ↦ h.symm))
        rw [hLw]
        exact right_mem_segment ℝ Ow Hw
    have hsub : clarkeJacobian (restrictedLossGradAtom α B b i) w ⊆ S := by
      rw [clarkeJacobian_def]
      exact convexHull_min hboul hS_conv
    obtain ⟨a, b_coef, ha0, hb0, hab1, hcomb⟩ := hsub hM
    exact ⟨b_coef, ⟨hb0, by linarith⟩, by
      rw [show a = 1 - b_coef by linarith] at hcomb
      exact hcomb.symm⟩
  refine ⟨hconv_seg, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hstrict : HasStrictFDerivAt (restrictedLossGradAtom α B b i) Hw w := by
      let U : Set (EuclideanSpace ℝ (Fin m)) := {z | |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| < α}
      have hU_open : IsOpen U :=
        isOpen_lt (contDiff_quadForm_sub (B i) (b i)).continuous.abs continuous_const
      have hev : restrictedLossGradAtom α B b i =ᶠ[𝓝 w]
          fun z ↦ (2 / (n : ℝ)) •
            ((z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) • (euclideanCLMToMatrix m m).symm (B i) z) := by
        filter_upwards [hU_open.mem_nhds hlt] with z hz
        simp only [restrictedLossGradAtom, huberScoreDeriv_of_abs_le (le_of_lt hz)]
      have hcd : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin m) ↦ (2 / (n : ℝ)) •
          ((z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i) • (euclideanCLMToMatrix m m).symm (B i) z)) :=
        (((contDiff_quadForm_sub (B i) (b i)).smul
          ((euclideanCLMToMatrix m m).symm (B i)).contDiff).const_smul _).of_le le_top
      have hf_lt :=
        (fderiv_restrictedLossGradAtom_of_lt hα hB b i hlt).congr_of_eventuallyEq hev.symm
      have hs1 := (hcd.contDiffAt (n := 1)).hasStrictFDerivAt hf_lt one_ne_zero
      exact hs1.congr_of_eventuallyEq hev.symm
    rw [hstrict.clarkeJacobian_eq_singleton, mem_singleton_iff] at hM
    exact hM
  · have hstrict : HasStrictFDerivAt (restrictedLossGradAtom α B b i) Ow w := by
      let L := (euclideanCLMToMatrix m m).symm (B i)
      let f_lin : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
        fun z ↦ ((2 / (n : ℝ)) * huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i)) • L z
      have hstrict_lin : HasStrictFDerivAt f_lin Ow w := by
        dsimp only [f_lin, Ow]
        refine (L.hasStrictFDerivAt.const_smul
          ((2 / (n : ℝ)) * huberScoreDeriv α (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i))).congr_fderiv ?_
        rw [restrictedOutlierHessBlock, map_smul]
      have hev : restrictedLossGradAtom α B b i =ᶠ[𝓝 w] f_lin := by
        rcases le_or_gt 0 (w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i) with hnn | hneg
        · have hw_pos : α < w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i := by rwa [abs_of_nonneg hnn] at hgt
          have hU2 : IsOpen {z : EuclideanSpace ℝ (Fin m) | α < z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i} :=
            isOpen_lt continuous_const (contDiff_quadForm_sub (B i) (b i)).continuous
          filter_upwards [hU2.mem_nhds hw_pos] with z (hz : α < z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i)
          have hznn : 0 ≤ z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i := hα.le.trans hz.le
          have hzabs : α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| := by rwa [abs_of_nonneg hznn]
          dsimp only [restrictedLossGradAtom, f_lin, L]
          rw [huberScoreDeriv_of_lt_abs_of_nonneg hzabs hznn,
            huberScoreDeriv_of_lt_abs_of_nonneg hgt hnn, smul_smul]
        · have hw_neg : w.ofLp ⬝ᵥ (B i *ᵥ w.ofLp) - b i < -α := by
            rw [abs_of_neg hneg] at hgt
            linarith
          have hU2 : IsOpen {z : EuclideanSpace ℝ (Fin m) | z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i < -α} :=
            isOpen_lt (contDiff_quadForm_sub (B i) (b i)).continuous continuous_const
          filter_upwards [hU2.mem_nhds hw_neg] with z (hz : z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i < -α)
          have hzneg : z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i < 0 := by linarith
          have hzabs : α < |z.ofLp ⬝ᵥ (B i *ᵥ z.ofLp) - b i| := by rw [abs_of_neg hzneg]; linarith
          dsimp only [restrictedLossGradAtom, f_lin, L]
          rw [huberScoreDeriv_of_lt_abs_of_neg hα.le hzabs hzneg,
            huberScoreDeriv_of_lt_abs_of_neg hα.le hgt hneg, smul_smul]
      exact hstrict_lin.congr_of_eventuallyEq hev.symm
    rw [hstrict.clarkeJacobian_eq_singleton, mem_singleton_iff] at hM
    exact hM

end RestrictedObjective

end Papers.arxiv_2505_23273
