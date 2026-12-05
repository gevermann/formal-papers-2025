module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas de Jong, Siep Weiland, Mircea Lazar, "A Kernelized Operator Approach to Nonlinear
Data-Enabled Predictive Control", arXiv:2501.17500v1, https://arxiv.org/abs/2501.17500. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.KroneckerPinv
public import Papers.arxiv_2501_17500.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Computationally Efficient KerODeePC Reduction, Model Equivalence, and Output Projection

This module formalizes Section IV ("Computationally Efficient KerODeePC") of Thomas de Jong, Siep
Weiland, and Mircea Lazar, *"A Kernelized Operator Approach to Nonlinear Data-Enabled Predictive
Control"* (`arXiv:2501.17500v1`, `root.tex` lines 365--453):

1. **Kronecker reduction operator and oblique right inverse**: `omegaLift`, `omegaMatrix`,
   `omegaRightInv`, `productPredictor`, and `ReducedWillemsSystem`, together with explicit entry
   and matrix-vector evaluations (`omegaMatrix_apply`, `prodKernelVec_eq_omegaLift_mulVec`,
   `omegaMatrix_mul_omegaRightInv`, `omegaRightInv_mulVec_kernelVec`,
   `productPredictor_eq_omegaRightInv`).
2. **Product-kernel to reduced Willems system reduction**:
   `willemsSystem_implies_reducedWillemsSystem` (valid whenever $\mathbf{k}_x(x) \neq \mathbf{0}$),
   exact equivalence for single initial conditions $T_x = 1$
   (`willemsSystem_iff_reducedWillemsSystem_of_T_x_eq_one`), affine solution and output coset
   characterizations (`reducedWillemsSystem_sol_iff`, `reducedWillemsSystem_output_iff`), and a
   concrete Gaussian-kernel counterexample for $T_x = 2$ refuting the converse implication
   (`counterexample_lemma_1_not_equiv`).
3. **Prediction-error norm equivalence and nullspace criterion**: `AreEquivalentModels`,
   `AreEquivalentToRelation`, `reduced_eq_product_iff_nullspace`, and `lemma_reduction_equiv_iff`
   (proved unconditionally over every `StateSpaceSystem` via the Hilbert-space parallelogram law),
   together with a Gaussian-kernel witness separating `omegaRightInv` from `(omegaMatrix ...).pinv`
   (`counterexample_omegaRightInv_ne_pinv`).
4. **Output-space slack projection**: `ProjectedReducedSystem`, its alignment with the oblique
   right-inverse predictor (`projectedReducedSystem_iff_omegaRightInv`), full-row-rank lifting back
   to `ReducedWillemsSystem` (`projectedReducedSystem_lift_to_reduced`), and recovery of
   `productPredictor` at zero slack (`projectedReducedSystem_zero_slack_eq_productPredictor`).

## Main declarations

* `Papers.«arxiv-2501.17500».omegaLift`, `Papers.«arxiv-2501.17500».omegaMatrix`,
  `Papers.«arxiv-2501.17500».omegaMatrix_apply`, `Papers.«arxiv-2501.17500».omegaRightInv`,
  `Papers.«arxiv-2501.17500».productPredictor`, `Papers.«arxiv-2501.17500».ReducedWillemsSystem`.
* `Papers.«arxiv-2501.17500».prodKernelVec_eq_omegaLift_mulVec`,
  `Papers.«arxiv-2501.17500».willemsSystem_implies_reducedWillemsSystem`,
  `Papers.«arxiv-2501.17500».willemsSystem_iff_reducedWillemsSystem_of_T_x_eq_one`,
  `Papers.«arxiv-2501.17500».counterexample_lemma_1_not_equiv`.
* `Papers.«arxiv-2501.17500».omegaMatrix_mul_omegaRightInv`,
  `Papers.«arxiv-2501.17500».reducedWillemsSystem_sol_iff`,
  `Papers.«arxiv-2501.17500».productPredictor_eq_omegaRightInv`,
  `Papers.«arxiv-2501.17500».reducedWillemsSystem_output_iff`.
* `Papers.«arxiv-2501.17500».AreEquivalentModels`,
  `Papers.«arxiv-2501.17500».areEquivalentModels_of_eq`,
  `Papers.«arxiv-2501.17500».AreEquivalentToRelation`.
* `Papers.«arxiv-2501.17500».reduced_eq_product_iff_nullspace`,
  `Papers.«arxiv-2501.17500».lemma_reduction_equiv_iff`,
  `Papers.«arxiv-2501.17500».counterexample_omegaRightInv_ne_pinv`.
* `Papers.«arxiv-2501.17500».ProjectedReducedSystem`,
  `Papers.«arxiv-2501.17500».projectedReducedSystem_iff_omegaRightInv`,
  `Papers.«arxiv-2501.17500».projectedReducedSystem_lift_to_reduced`,
  `Papers.«arxiv-2501.17500».projectedReducedSystem_zero_slack_eq_productPredictor`.

## Source correspondence

* `root.tex` (`arXiv:2501.17500v1`, Section IV, lines 365--453):
  - Lemma 4.1 and Eqs. (11)--(12) (lines 367--387) — `omegaLift`, `omegaMatrix`,
    `omegaMatrix_apply`, `ReducedWillemsSystem`, `prodKernelVec_eq_omegaLift_mulVec`,
    `willemsSystem_implies_reducedWillemsSystem`,
    `willemsSystem_iff_reducedWillemsSystem_of_T_x_eq_one`, `counterexample_lemma_1_not_equiv`.
  - Definition 4.2 and Eq. (13) (lines 395--403) — `AreEquivalentModels`,
    `AreEquivalentModels.refl`, `AreEquivalentModels.symm`, `AreEquivalentModels.trans`,
    `areEquivalentModels_of_eq`, `AreEquivalentToRelation`,
    `areEquivalentToRelation_eq_iff`.
  - Lemma 4.3 (lines 404--427) — `omegaRightInv`, `productPredictor`,
    `omegaMatrix_mul_omegaRightInv`, `reducedWillemsSystem_sol_iff`,
    `productPredictor_eq_omegaRightInv`, `reducedWillemsSystem_output_iff`,
    `reduced_eq_product_iff_nullspace`, `lemma_reduction_equiv_iff`,
    `counterexample_omegaRightInv_ne_pinv`.
  - Nullspace-shifted system Eq. (14) (lines 429--435) —
    `reducedWillemsSystem_exists_iff_ker_shift`.
  - Problem 4.4 and Eqs. (15b)--(15c) (lines 436--452) — `ProjectedReducedSystem`,
    `projectedReducedSystem_iff_omegaRightInv`, `projectedReducedSystem_lift_to_reduced`,
    `projectedReducedSystem_zero_iff`, `projectedReducedSystem_zero_slack_eq_productPredictor`.

## Formalization notes

* Lemma 4.1 (`root.tex`, lines 367--387) states that when
  $\mathbf{k}_x(x) \neq \mathbf{0}$ for all $x \in \mathcal{X}$ and $K_x, K_u$ are full-rank
  matrices, the product-kernel system (7) (`WillemsSystem`) can be equivalently rewritten as the
  reduced system (11) (`ReducedWillemsSystem`). Left-multiplication by the left inverse
  $\left(I_{T_u} \otimes \mathbf{k}_x(x)\right)^\dagger$ proves the forward implication
  (`willemsSystem_implies_reducedWillemsSystem`), and the converse holds when $T_x = 1$
  (`willemsSystem_iff_reducedWillemsSystem_of_T_x_eq_one`). For $T_x \ge 2$, however,
  $\Omega(x) \in \mathbb{R}^{T_u \times T_u T_x}$ has a nontrivial nullspace, so solutions of (11)
  form an affine coset and need not satisfy (7) unless $\mathbf{Y}\mathcal{N}(\Omega(x)) = \{0\}$
  (witnessed on Gaussian kernels by `counterexample_lemma_1_not_equiv`, consistent with Lemma 4.3).
* In the proof of Lemma 4.3 (`root.tex`, lines 415--419), the matrix
  $R_\Omega(x) := K_\otimes^{-1}(I_{T_u} \otimes \mathbf{k}_x(x))$ (`omegaRightInv`) is written with
  the pseudoinverse notation $\Omega^\dagger(x)$. Although $R_\Omega(x)$ is a genuine right inverse
  satisfying $\Omega(x) R_\Omega(x) = I_{T_u}$ (`omegaMatrix_mul_omegaRightInv`) and
  $\mathbf{Y} R_\Omega(x) \mathbf{k}_u(\mathbf{u}) = \mathbf{y}^\otimes$
  (`productPredictor_eq_omegaRightInv`)—so the affine solution-set formula and the equivalence
  characterization in Lemma 4.3 hold (`lemma_reduction_equiv_iff`)—the product
  $R_\Omega(x) \Omega(x)$ need not be symmetric, so $R_\Omega(x)$ differs in general from the
  Moore--Penrose pseudoinverse $(\Omega(x))^\dagger$ (`counterexample_omegaRightInv_ne_pinv`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17500

open Matrix
open scoped InnerProductSpace Kronecker

/-! ### Reduction operator $\Omega(x)$, oblique right inverse, and reduced Willems system -/

section ReductionDefs

variable {N m n p T_u T_x : ℕ}

/-- Kronecker state-kernel lift matrix $I_{T_u} \otimes \mathbf{k}_x(x) \in
\mathbb{R}^{(T_u T_x) \times T_u}$, represented with column index `Fin T_u × Fin 1` for direct
alignment with `Matrix.replicateCol (Fin 1)`. -/
def omegaLift (k_x : StateSpace n → StateSpace n → ℝ)
    (X₀ : Fin T_x → StateSpace n) (x : StateSpace n) :
    Matrix (Fin T_u × Fin T_x) (Fin T_u × Fin 1) ℝ :=
  (1 : Matrix (Fin T_u) (Fin T_u) ℝ) ⊗ₖ replicateCol (Fin 1) (RKHS.kernelVec k_x X₀ x)

/-- Definitional equation for `Papers.«arxiv-2501.17500».omegaLift`. -/
theorem omegaLift_def (k_x : StateSpace n → StateSpace n → ℝ)
    (X₀ : Fin T_x → StateSpace n) (x : StateSpace n) :
    omegaLift (T_u := T_u) k_x X₀ x =
      (1 : Matrix (Fin T_u) (Fin T_u) ℝ) ⊗ₖ replicateCol (Fin 1) (RKHS.kernelVec k_x X₀ x) :=
  rfl

@[simp, grind =]
theorem omegaLift_apply (k_x : StateSpace n → StateSpace n → ℝ)
    (X₀ : Fin T_x → StateSpace n) (x : StateSpace n)
    (ij : Fin T_u × Fin T_x) (kl : Fin T_u × Fin 1) :
    omegaLift (T_u := T_u) k_x X₀ x ij kl =
      if ij.1 = kl.1 then k_x x (X₀ ij.2) else 0 := by
  rw [omegaLift_def]
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Reduced kernel operator matrix $\Omega(x) = (I_{T_u} \otimes \mathbf{k}_x(x))^\dagger
K_\otimes \in \mathbb{R}^{T_u \times (T_u T_x)}$ mapping decision vectors `g` in
`Fin T_u × Fin T_x → ℝ` to `Fin T_u → ℝ`. -/
noncomputable def omegaMatrix (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (x : StateSpace n) : Matrix (Fin T_u) (Fin T_u × Fin T_x) ℝ :=
  ((omegaLift (T_u := T_u) k_x X₀ x).pinv * prodGram k_u k_x U X₀).submatrix (fun i ↦ (i, 0)) id

/-- Definitional equation for `Papers.«arxiv-2501.17500».omegaMatrix`. -/
theorem omegaMatrix_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (x : StateSpace n) :
    omegaMatrix k_u k_x U X₀ x =
      ((omegaLift (T_u := T_u) k_x X₀ x).pinv * prodGram k_u k_x U X₀).submatrix
        (fun i ↦ (i, 0)) id :=
  rfl

private lemma star_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    star v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, star_trivial, sq]

/-- Closed-form entry formula for `omegaMatrix`: when `RKHS.kernelVec k_x X₀ x ≠ 0`,
`omegaMatrix k_u k_x U X₀ x i (j, l)` equals
`(‖WithLp.toLp 2 (RKHS.kernelVec k_x X₀ x)‖ ^ 2)⁻¹ * k_u (U i) (U j) *
  ∑ r, k_x x (X₀ r) * k_x (X₀ r) (X₀ l)`. -/
theorem omegaMatrix_apply (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    {x : StateSpace n} (hkx : RKHS.kernelVec k_x X₀ x ≠ 0)
    (i : Fin T_u) (jl : Fin T_u × Fin T_x) :
    omegaMatrix k_u k_x U X₀ x i jl =
      (‖WithLp.toLp 2 (RKHS.kernelVec k_x X₀ x)‖ ^ 2)⁻¹ * k_u (U i) (U jl.1) *
        ∑ r : Fin T_x, k_x x (X₀ r) * k_x (X₀ r) (X₀ jl.2) := by
  rcases jl with ⟨j, l⟩
  rw [omegaMatrix_def, Matrix.submatrix_apply, id_eq, omegaLift_def,
    Matrix.pinv_one_kronecker_replicateCol hkx, star_dotProduct_self_eq_norm_sq]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, conjTranspose_replicateCol, replicateRow_apply, star_trivial,
    RKHS.kernelVec_apply, prodGram_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Oblique right inverse $R_\Omega(x) := K_\otimes^{-1} (I_{T_u} \otimes \mathbf{k}_x(x)) \in
\mathbb{R}^{(T_u T_x) \times T_u}$ of `omegaMatrix`. -/
noncomputable def omegaRightInv (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (x : StateSpace n) : Matrix (Fin T_u × Fin T_x) (Fin T_u) ℝ :=
  ((prodGram k_u k_x U X₀)⁻¹ * omegaLift (T_u := T_u) k_x X₀ x).submatrix id (fun i ↦ (i, 0))

/-- Definitional equation for `Papers.«arxiv-2501.17500».omegaRightInv`. -/
theorem omegaRightInv_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (x : StateSpace n) :
    omegaRightInv k_u k_x U X₀ x =
      ((prodGram k_u k_x U X₀)⁻¹ * omegaLift (T_u := T_u) k_x X₀ x).submatrix
        id (fun i ↦ (i, 0)) :=
  rfl

/-- Closed-form product-RKHS predictor $\mathbf{y}^\otimes(\mathbf{u}, x) = \mathbf{Y}
K_\otimes^{-1} \mathbf{k}_\otimes(\mathbf{u}, x)$ valued in `OutputSpace N p`. -/
noncomputable def productPredictor (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) : OutputSpace N p :=
  WithLp.toLp 2 (Y *ᵥ ((prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x))

/-- Definitional equation for `Papers.«arxiv-2501.17500».productPredictor`. -/
theorem productPredictor_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) :
    productPredictor k_u k_x U X₀ Y u x =
      WithLp.toLp 2 (Y *ᵥ ((prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x)) :=
  rfl

@[simp, grind =]
theorem ofLp_productPredictor (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) :
    WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) =
      Y *ᵥ ((prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x) :=
  rfl

/-- Reduced kernelized Willems system $\Omega(x)\mathbf{g} = \mathbf{k}_u(\mathbf{u})$ and
$\mathbf{Y}\mathbf{g} = \mathbf{y}$. -/
def ReducedWillemsSystem (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (g : Fin T_u × Fin T_x → ℝ) (y : OutputSpace N p) : Prop :=
  omegaMatrix k_u k_x U X₀ x *ᵥ g = RKHS.kernelVec k_u U u ∧ Y *ᵥ g = WithLp.ofLp y

/-- Definitional equation for `Papers.«arxiv-2501.17500».ReducedWillemsSystem`. -/
theorem reducedWillemsSystem_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (g : Fin T_u × Fin T_x → ℝ) (y : OutputSpace N p) :
    ReducedWillemsSystem k_u k_x U X₀ Y u x g y =
      (omegaMatrix k_u k_x U X₀ x *ᵥ g = RKHS.kernelVec k_u U u ∧ Y *ᵥ g = WithLp.ofLp y) :=
  rfl

@[simp, grind =]
theorem reducedWillemsSystem_iff (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (g : Fin T_u × Fin T_x → ℝ) (y : OutputSpace N p) :
    ReducedWillemsSystem k_u k_x U X₀ Y u x g y ↔
      omegaMatrix k_u k_x U X₀ x *ᵥ g = RKHS.kernelVec k_u U u ∧ Y *ᵥ g = WithLp.ofLp y :=
  Iff.rfl

end ReductionDefs

/-! ### Kronecker factorization, forward reduction, and affine solution structure -/

section ReductionAlgebra

variable {N m n p T_u T_x : ℕ}

/-- Mixed-product factorization $\mathbf{k}_\otimes(\mathbf{u}, x) = (I_{T_u} \otimes
\mathbf{k}_x(x)) \mathbf{k}_u(\mathbf{u})$ expressing `prodKernelVec` as `omegaLift` applied to
the lifted input kernel evaluation vector. -/
theorem prodKernelVec_eq_omegaLift_mulVec (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (u : InputSpace N m) (x : StateSpace n) :
    prodKernelVec k_u k_x U X₀ u x =
      omegaLift (T_u := T_u) k_x X₀ x *ᵥ (fun ik ↦ RKHS.kernelVec k_u U u ik.1) := by
  rw [omegaLift_def, Matrix.mulVec_one_kronecker_replicateCol]
  ext ⟨i, j⟩
  exact prodKernelVec_apply k_u k_x U X₀ u x (i, j)

private lemma omegaMatrix_mulVec_apply (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (x : StateSpace n) (g : Fin T_u × Fin T_x → ℝ) (i : Fin T_u) :
    (omegaMatrix k_u k_x U X₀ x *ᵥ g) i =
      ((omegaLift (T_u := T_u) k_x X₀ x).pinv *ᵥ (prodGram k_u k_x U X₀ *ᵥ g)) (i, 0) := by
  rw [omegaMatrix_def]
  change (((omegaLift (T_u := T_u) k_x X₀ x).pinv * prodGram k_u k_x U X₀) *ᵥ g) (i, 0) = _
  rw [← Matrix.mulVec_mulVec]

/-- Whenever `RKHS.kernelVec k_x X₀ x ≠ 0`, every solution `(g, y)` of the full product-kernel
Willems system satisfies `ReducedWillemsSystem k_u k_x U X₀ Y u x g y` (without requiring
invertibility of `inputGram` or `stateGram`). -/
theorem willemsSystem_implies_reducedWillemsSystem
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ}
    {u : InputSpace N m} {x : StateSpace n}
    (hkx : RKHS.kernelVec k_x X₀ x ≠ 0)
    {g : Fin T_u × Fin T_x → ℝ} {y : OutputSpace N p}
    (hw : WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x)
      Y g (WithLp.ofLp y)) :
    ReducedWillemsSystem k_u k_x U X₀ Y u x g y := by
  rw [willemsSystem_iff] at hw
  refine ⟨?_, hw.2⟩
  ext i
  rw [omegaMatrix_mulVec_apply, hw.1, prodKernelVec_eq_omegaLift_mulVec, Matrix.mulVec_mulVec,
    omegaLift_def, Matrix.pinv_one_kronecker_replicateCol_mul_self hkx, Matrix.one_mulVec]

/-- When `T_x = 1` and `RKHS.kernelVec k_x X₀ x ≠ 0`, the full product-kernel Willems system and
`ReducedWillemsSystem` are equivalent for every `(g, y)`. -/
theorem willemsSystem_iff_reducedWillemsSystem_of_T_x_eq_one
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    (U : Fin T_u → InputSpace N m) (X₀ : Fin 1 → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin 1) ℝ)
    (u : InputSpace N m) {x : StateSpace n}
    (hkx : RKHS.kernelVec k_x X₀ x ≠ 0)
    (g : Fin T_u × Fin 1 → ℝ) (y : OutputSpace N p) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x)
        Y g (WithLp.ofLp y) ↔
      ReducedWillemsSystem k_u k_x U X₀ Y u x g y := by
  refine ⟨willemsSystem_implies_reducedWillemsSystem hkx, fun hred ↦ ?_⟩
  rw [reducedWillemsSystem_iff] at hred
  rw [willemsSystem_iff]
  refine ⟨?_, hred.2⟩
  have hleft : (omegaLift (T_u := T_u) k_x X₀ x).pinv * omegaLift (T_u := T_u) k_x X₀ x = 1 := by
    rw [omegaLift_def]
    exact Matrix.pinv_one_kronecker_replicateCol_mul_self hkx
  have hright : omegaLift (T_u := T_u) k_x X₀ x * (omegaLift (T_u := T_u) k_x X₀ x).pinv = 1 :=
    mul_eq_one_comm.mp hleft
  have hlift : (omegaLift (T_u := T_u) k_x X₀ x).pinv *ᵥ (prodGram k_u k_x U X₀ *ᵥ g) =
      fun ik : Fin T_u × Fin 1 ↦ RKHS.kernelVec k_u U u ik.1 := by
    ext ⟨i, k⟩
    rw [Fin.eq_zero k, ← omegaMatrix_mulVec_apply, hred.1]
  calc prodGram k_u k_x U X₀ *ᵥ g
      = (omegaLift (T_u := T_u) k_x X₀ x * (omegaLift (T_u := T_u) k_x X₀ x).pinv) *ᵥ
          (prodGram k_u k_x U X₀ *ᵥ g) := by rw [hright, Matrix.one_mulVec]
    _ = omegaLift (T_u := T_u) k_x X₀ x *ᵥ
          ((omegaLift (T_u := T_u) k_x X₀ x).pinv *ᵥ (prodGram k_u k_x U X₀ *ᵥ g)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = prodKernelVec k_u k_x U X₀ u x := by
          rw [hlift, ← prodKernelVec_eq_omegaLift_mulVec]

/-- When `prodGram k_u k_x U X₀` is invertible, `WillemsSystem` has the unique solution
`g = (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x` and
`y = productPredictor k_u k_x U X₀ Y u x`. -/
theorem willemsSystem_iff_productPredictor_of_isUnit
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀))
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (g : Fin T_u × Fin T_x → ℝ) (y : OutputSpace N p) :
    WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ u x)
        Y g (WithLp.ofLp y) ↔
      g = (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x ∧
        y = productPredictor k_u k_x U X₀ Y u x := by
  rw [willemsSystem_unique_output_of_isUnit hK]
  refine and_congr_right fun _ ↦ ?_
  rw [productPredictor_def]
  exact ⟨fun hy ↦ WithLp.ofLp_injective 2 hy, fun hy ↦ congrArg WithLp.ofLp hy⟩

/-- Right-inverse identity $\Omega(x) R_\Omega(x) = I_{T_u}$ when `prodGram k_u k_x U X₀` is
invertible and `RKHS.kernelVec k_x X₀ x ≠ 0`. -/
theorem omegaMatrix_mul_omegaRightInv
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀))
    {x : StateSpace n} (hkx : RKHS.kernelVec k_x X₀ x ≠ 0) :
    omegaMatrix k_u k_x U X₀ x * omegaRightInv k_u k_x U X₀ x = 1 := by
  have hprod :
      ((omegaLift (T_u := T_u) k_x X₀ x).pinv * prodGram k_u k_x U X₀) *
        ((prodGram k_u k_x U X₀)⁻¹ * omegaLift (T_u := T_u) k_x X₀ x) = 1 := by
    rw [omegaLift_def]
    exact Matrix.mul_inv_mul_one_kronecker_replicateCol hK hkx
  have hsub :
      omegaMatrix k_u k_x U X₀ x * omegaRightInv k_u k_x U X₀ x =
        (((omegaLift (T_u := T_u) k_x X₀ x).pinv * prodGram k_u k_x U X₀) *
          ((prodGram k_u k_x U X₀)⁻¹ * omegaLift (T_u := T_u) k_x X₀ x)).submatrix
          (fun i ↦ (i, 0)) (fun j ↦ (j, 0)) := by
    ext i j
    simp [omegaMatrix_def, omegaRightInv_def, Matrix.mul_apply]
  rw [hsub, hprod]
  ext i j
  simp [Matrix.one_apply]

/-- Affine parametrization of all solutions `g` to `omegaMatrix k_u k_x U X₀ x *ᵥ g =
RKHS.kernelVec k_u U u` when `prodGram` is invertible and `RKHS.kernelVec k_x X₀ x ≠ 0`. -/
theorem reducedWillemsSystem_sol_iff
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀))
    {x : StateSpace n} (hkx : RKHS.kernelVec k_x X₀ x ≠ 0)
    (u : InputSpace N m) (g : Fin T_u × Fin T_x → ℝ) :
    omegaMatrix k_u k_x U X₀ x *ᵥ g = RKHS.kernelVec k_u U u ↔
      ∃ gHat : Fin T_u × Fin T_x → ℝ,
        omegaMatrix k_u k_x U X₀ x *ᵥ gHat = 0 ∧
          g = omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u + gHat :=
  Matrix.mulVec_eq_iff_exists_ker_of_mul_eq_one (omegaMatrix_mul_omegaRightInv hK hkx)

/-- Action of `omegaRightInv` on the input kernel evaluation vector:
`R_Ω(x) k_u(u) = K_⊗⁻¹ k_⊗(u, x)` (valid unconditionally). -/
theorem omegaRightInv_mulVec_kernelVec (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (u : InputSpace N m) (x : StateSpace n) :
    omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u =
      (prodGram k_u k_x U X₀)⁻¹ *ᵥ prodKernelVec k_u k_x U X₀ u x := by
  rw [prodKernelVec_eq_omegaLift_mulVec, Matrix.mulVec_mulVec]
  ext p
  simp [omegaRightInv_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Expresses `productPredictor` via the oblique right inverse `omegaRightInv`:
`WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) = Y *ᵥ (omegaRightInv k_u k_x U X₀ x *ᵥ
RKHS.kernelVec k_u U u)` (valid unconditionally). -/
theorem productPredictor_eq_omegaRightInv (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) :
    WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) =
      Y *ᵥ (omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u) := by
  rw [ofLp_productPredictor, omegaRightInv_mulVec_kernelVec]

/-- Nullspace-shifted output characterization of `ReducedWillemsSystem`: when `prodGram` is
invertible and `RKHS.kernelVec k_x X₀ x ≠ 0`, `y` is an output of `ReducedWillemsSystem` if and
only if `y = productPredictor k_u k_x U X₀ Y u x + WithLp.toLp 2 (Y *ᵥ gHat)` for some
`gHat ∈ ker(omegaMatrix k_u k_x U X₀ x)`. -/
theorem reducedWillemsSystem_output_iff
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀))
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) {x : StateSpace n}
    (hkx : RKHS.kernelVec k_x X₀ x ≠ 0) (y : OutputSpace N p) :
    (∃ g : Fin T_u × Fin T_x → ℝ, ReducedWillemsSystem k_u k_x U X₀ Y u x g y) ↔
      ∃ gHat : Fin T_u × Fin T_x → ℝ,
        omegaMatrix k_u k_x U X₀ x *ᵥ gHat = 0 ∧
          y = productPredictor k_u k_x U X₀ Y u x + WithLp.toLp 2 (Y *ᵥ gHat) := by
  constructor
  · rintro ⟨g, hg, hy⟩
    obtain ⟨gHat, hgHat, rfl⟩ := (reducedWillemsSystem_sol_iff hK hkx u g).mp hg
    refine ⟨gHat, hgHat, ?_⟩
    apply WithLp.ofLp_injective 2
    rw [← hy, Matrix.mulVec_add, ← productPredictor_eq_omegaRightInv]
    rfl
  · rintro ⟨gHat, hgHat, rfl⟩
    refine ⟨omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u + gHat,
      (reducedWillemsSystem_sol_iff hK hkx u _).mpr ⟨gHat, hgHat, rfl⟩, ?_⟩
    rw [Matrix.mulVec_add, ← productPredictor_eq_omegaRightInv]
    rfl

/-- Reformulation of the feasible output set of `ReducedWillemsSystem` in terms of a nullspace
decision vector `gHat` satisfying `omegaMatrix ... *ᵥ gHat = 0` and
`Y *ᵥ (omegaRightInv ... *ᵥ RKHS.kernelVec k_u U u + gHat) = WithLp.ofLp y`. -/
theorem reducedWillemsSystem_exists_iff_ker_shift
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : IsUnit (prodGram k_u k_x U X₀))
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) {x : StateSpace n}
    (hkx : RKHS.kernelVec k_x X₀ x ≠ 0) (y : OutputSpace N p) :
    (∃ g : Fin T_u × Fin T_x → ℝ, ReducedWillemsSystem k_u k_x U X₀ Y u x g y) ↔
      ∃ gHat : Fin T_u × Fin T_x → ℝ,
        omegaMatrix k_u k_x U X₀ x *ᵥ gHat = 0 ∧
          Y *ᵥ (omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u + gHat) =
            WithLp.ofLp y := by
  rw [reducedWillemsSystem_output_iff hK Y u hkx y]
  refine exists_congr fun gHat ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.mulVec_add, ← productPredictor_eq_omegaRightInv]
  exact ⟨fun hy ↦ by rw [hy]; rfl, fun hy ↦ WithLp.ofLp_injective 2 hy.symm⟩

end ReductionAlgebra

/-! ### Prediction-error norm equivalence and nullspace reduction criterion -/

section ModelEquivalence

variable {N m n p T_u T_x : ℕ}

/-- Two single-valued multi-step prediction models `G₁, G₂ : InputSpace N m → StateSpace n →
OutputSpace N p` are *equivalent* with respect to `sys : StateSpaceSystem n m p` if they incur
identical Euclidean prediction-error norms `‖G₁ u x - sys.horizonOutput u x‖ =
‖G₂ u x - sys.horizonOutput u x‖` for every initial state `x` and input trajectory `u`. -/
def AreEquivalentModels (sys : StateSpaceSystem n m p)
    (G₁ G₂ : InputSpace N m → StateSpace n → OutputSpace N p) : Prop :=
  ∀ (x : StateSpace n) (u : InputSpace N m),
    ‖G₁ u x - sys.horizonOutput u x‖ = ‖G₂ u x - sys.horizonOutput u x‖

/-- Definitional equation for `Papers.«arxiv-2501.17500».AreEquivalentModels`. -/
theorem areEquivalentModels_def (sys : StateSpaceSystem n m p)
    (G₁ G₂ : InputSpace N m → StateSpace n → OutputSpace N p) :
    AreEquivalentModels sys G₁ G₂ =
      (∀ (x : StateSpace n) (u : InputSpace N m),
        ‖G₁ u x - sys.horizonOutput u x‖ = ‖G₂ u x - sys.horizonOutput u x‖) :=
  rfl

@[simp, grind =]
theorem areEquivalentModels_iff (sys : StateSpaceSystem n m p)
    (G₁ G₂ : InputSpace N m → StateSpace n → OutputSpace N p) :
    AreEquivalentModels sys G₁ G₂ ↔
      ∀ (x : StateSpace n) (u : InputSpace N m),
        ‖G₁ u x - sys.horizonOutput u x‖ = ‖G₂ u x - sys.horizonOutput u x‖ :=
  Iff.rfl

/-- Reflexivity of `AreEquivalentModels`. -/
@[refl]
theorem AreEquivalentModels.refl (sys : StateSpaceSystem n m p)
    (G : InputSpace N m → StateSpace n → OutputSpace N p) :
    AreEquivalentModels sys G G :=
  fun _ _ ↦ rfl

/-- Symmetry of `AreEquivalentModels`. -/
@[symm]
theorem AreEquivalentModels.symm {sys : StateSpaceSystem n m p}
    {G₁ G₂ : InputSpace N m → StateSpace n → OutputSpace N p}
    (h : AreEquivalentModels sys G₁ G₂) :
    AreEquivalentModels sys G₂ G₁ :=
  fun x u ↦ (h x u).symm

/-- Transitivity of `AreEquivalentModels`. -/
theorem AreEquivalentModels.trans {sys : StateSpaceSystem n m p}
    {G₁ G₂ G₃ : InputSpace N m → StateSpace n → OutputSpace N p}
    (h₁₂ : AreEquivalentModels sys G₁ G₂) (h₂₃ : AreEquivalentModels sys G₂ G₃) :
    AreEquivalentModels sys G₁ G₃ :=
  fun x u ↦ (h₁₂ x u).trans (h₂₃ x u)

/-- Pointwise output equality `∀ x u, G₁ u x = G₂ u x` implies `AreEquivalentModels sys G₁ G₂`. -/
theorem areEquivalentModels_of_eq (sys : StateSpaceSystem n m p)
    {G₁ G₂ : InputSpace N m → StateSpace n → OutputSpace N p}
    (h : ∀ (x : StateSpace n) (u : InputSpace N m), G₁ u x = G₂ u x) :
    AreEquivalentModels sys G₁ G₂ :=
  fun x u ↦ by rw [h x u]

/-- Model equivalence between a single-valued predictor `G₁` and a (possibly set-valued) output
prediction relation `R₂`, requiring every output `y₂` satisfying `R₂ u x y₂` to have the same
prediction-error norm against `sys.horizonOutput u x` as `G₁ u x`. -/
def AreEquivalentToRelation (sys : StateSpaceSystem n m p)
    (G₁ : InputSpace N m → StateSpace n → OutputSpace N p)
    (R₂ : InputSpace N m → StateSpace n → OutputSpace N p → Prop) : Prop :=
  ∀ (x : StateSpace n) (u : InputSpace N m) (y₂ : OutputSpace N p),
    R₂ u x y₂ → ‖G₁ u x - sys.horizonOutput u x‖ = ‖y₂ - sys.horizonOutput u x‖

/-- Definitional equation for `Papers.«arxiv-2501.17500».AreEquivalentToRelation`. -/
theorem areEquivalentToRelation_def (sys : StateSpaceSystem n m p)
    (G₁ : InputSpace N m → StateSpace n → OutputSpace N p)
    (R₂ : InputSpace N m → StateSpace n → OutputSpace N p → Prop) :
    AreEquivalentToRelation sys G₁ R₂ =
      (∀ (x : StateSpace n) (u : InputSpace N m) (y₂ : OutputSpace N p),
        R₂ u x y₂ → ‖G₁ u x - sys.horizonOutput u x‖ = ‖y₂ - sys.horizonOutput u x‖) :=
  rfl

@[simp, grind =]
theorem areEquivalentToRelation_iff (sys : StateSpaceSystem n m p)
    (G₁ : InputSpace N m → StateSpace n → OutputSpace N p)
    (R₂ : InputSpace N m → StateSpace n → OutputSpace N p → Prop) :
    AreEquivalentToRelation sys G₁ R₂ ↔
      ∀ (x : StateSpace n) (u : InputSpace N m) (y₂ : OutputSpace N p),
        R₂ u x y₂ → ‖G₁ u x - sys.horizonOutput u x‖ = ‖y₂ - sys.horizonOutput u x‖ :=
  Iff.rfl

/-- For the graph relation `fun u x y ↦ y = G₂ u x` of a single-valued predictor `G₂`,
`AreEquivalentToRelation` coincides with `AreEquivalentModels`. -/
theorem areEquivalentToRelation_eq_iff (sys : StateSpaceSystem n m p)
    (G₁ G₂ : InputSpace N m → StateSpace n → OutputSpace N p) :
    AreEquivalentToRelation sys G₁ (fun u x y ↦ y = G₂ u x) ↔ AreEquivalentModels sys G₁ G₂ := by
  simp [areEquivalentToRelation_iff, areEquivalentModels_iff]

/-- Pointwise output coincidence between `ReducedWillemsSystem` and `productPredictor`: when
`prodGram` is positive definite and `∀ x, RKHS.kernelVec k_x X₀ x ≠ 0`, every solution `(g, y)`
of `ReducedWillemsSystem` satisfies `y = productPredictor k_u k_x U X₀ Y u x` if and only if
`Y` annihilates the nullspace of `omegaMatrix k_u k_x U X₀ x` for every `x`. -/
theorem reduced_eq_product_iff_nullspace
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : (prodGram k_u k_x U X₀).PosDef)
    (hkx : ∀ x : StateSpace n, RKHS.kernelVec k_x X₀ x ≠ 0)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ) :
    (∀ (x : StateSpace n) (u : InputSpace N m) (g : Fin T_u × Fin T_x → ℝ)
        (y : OutputSpace N p),
        ReducedWillemsSystem k_u k_x U X₀ Y u x g y →
          y = productPredictor k_u k_x U X₀ Y u x) ↔
      ∀ (x : StateSpace n) (gHat : Fin T_u × Fin T_x → ℝ),
        omegaMatrix k_u k_x U X₀ x *ᵥ gHat = 0 → Y *ᵥ gHat = 0 := by
  constructor
  · intro heq x gHat hgHat
    let y : OutputSpace N p :=
      productPredictor k_u k_x U X₀ Y 0 x + WithLp.toLp 2 (Y *ᵥ gHat)
    obtain ⟨g, hred⟩ :=
      (reducedWillemsSystem_output_iff hK.isUnit Y 0 (hkx x) y).mpr ⟨gHat, hgHat, rfl⟩
    have hy : productPredictor k_u k_x U X₀ Y 0 x + WithLp.toLp 2 (Y *ᵥ gHat) =
        productPredictor k_u k_x U X₀ Y 0 x := heq x 0 g y hred
    have hzero : WithLp.toLp 2 (Y *ᵥ gHat) = (0 : OutputSpace N p) :=
      add_eq_left.mp hy
    exact congrArg WithLp.ofLp hzero
  · intro hnull x u g y hred
    obtain ⟨gHat, hgHat, rfl⟩ :=
      (reducedWillemsSystem_output_iff hK.isUnit Y u (hkx x) y).mp ⟨g, hred⟩
    rw [hnull x gHat hgHat]
    have h0 : (WithLp.toLp 2 (0 : Fin N × Fin p → ℝ) : OutputSpace N p) = 0 := rfl
    rw [h0, add_zero]

/-- Prediction-error norm equivalence between `productPredictor` and `ReducedWillemsSystem`: when
`prodGram` is positive definite and `∀ x, RKHS.kernelVec k_x X₀ x ≠ 0`, `productPredictor` and the
reduced system relation are equivalent models for `sys` if and only if `Y *ᵥ gHat = 0` for all
`gHat` in the nullspace of `omegaMatrix k_u k_x U X₀ x` and all `x`. -/
theorem lemma_reduction_equiv_iff (sys : StateSpaceSystem n m p)
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    (hK : (prodGram k_u k_x U X₀).PosDef)
    (hkx : ∀ x : StateSpace n, RKHS.kernelVec k_x X₀ x ≠ 0)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ) :
    AreEquivalentToRelation sys (productPredictor k_u k_x U X₀ Y)
        (fun u x y ↦ ∃ g, ReducedWillemsSystem k_u k_x U X₀ Y u x g y) ↔
      ∀ (x : StateSpace n) (gHat : Fin T_u × Fin T_x → ℝ),
        omegaMatrix k_u k_x U X₀ x *ᵥ gHat = 0 → Y *ᵥ gHat = 0 := by
  constructor
  · intro hequiv x gHat hgHat
    let p₀ : OutputSpace N p := productPredictor k_u k_x U X₀ Y 0 x
    let e : OutputSpace N p := p₀ - sys.horizonOutput 0 x
    let v : OutputSpace N p := WithLp.toLp 2 (Y *ᵥ gHat)
    have hpos_mem : ∃ g, ReducedWillemsSystem k_u k_x U X₀ Y 0 x g (p₀ + v) :=
      (reducedWillemsSystem_output_iff hK.isUnit Y 0 (hkx x) (p₀ + v)).mpr ⟨gHat, hgHat, rfl⟩
    have hgHat_neg : omegaMatrix k_u k_x U X₀ x *ᵥ (-gHat) = 0 := by
      rw [Matrix.mulVec_neg, hgHat, neg_zero]
    have hv_neg : WithLp.toLp 2 (Y *ᵥ (-gHat)) = -v := by
      ext ij
      simp [v, Matrix.mulVec_neg]
    have hneg_mem : ∃ g, ReducedWillemsSystem k_u k_x U X₀ Y 0 x g (p₀ - v) := by
      refine (reducedWillemsSystem_output_iff hK.isUnit Y 0 (hkx x) (p₀ - v)).mpr
        ⟨-gHat, hgHat_neg, ?_⟩
      rw [hv_neg, sub_eq_add_neg]
    have hnorm_add : ‖e + v‖ = ‖e‖ := by
      have h1 := (hequiv x 0 (p₀ + v) hpos_mem).symm
      have hsub : p₀ + v - sys.horizonOutput 0 x = e + v := by
        dsimp [e]
        abel
      rwa [hsub] at h1
    have hnorm_sub : ‖e - v‖ = ‖e‖ := by
      have h2 := (hequiv x 0 (p₀ - v) hneg_mem).symm
      have hsub : p₀ - v - sys.horizonOutput 0 x = e - v := by
        dsimp [e]
        abel
      rwa [hsub] at h2
    have hpar := parallelogram_law_with_norm ℝ e v
    rw [hnorm_add, hnorm_sub] at hpar
    have hv_sq : ‖v‖ * ‖v‖ = 0 := by linarith
    have hv_zero : v = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hv_sq)
    exact congrArg WithLp.ofLp hv_zero
  · intro hnull x u y₂ ⟨g, hred⟩
    have hy₂ := (reduced_eq_product_iff_nullspace hK hkx Y).mpr hnull x u g y₂ hred
    rw [hy₂]

end ModelEquivalence

/-! ### Output-space slack projection for efficient KerODeePC -/

section OutputProjection

variable {N m n p T_u T_x : ℕ}

/-- Output-space projected reduced constraint system:
`(omegaMatrix k_u k_x U X₀ x * Y.pinv) *ᵥ gTilde = 0` and
`WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) + gTilde = WithLp.ofLp y`. -/
def ProjectedReducedSystem (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (gTilde : Fin N × Fin p → ℝ) (y : OutputSpace N p) : Prop :=
  (omegaMatrix k_u k_x U X₀ x * Y.pinv) *ᵥ gTilde = 0 ∧
    WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) + gTilde = WithLp.ofLp y

/-- Definitional equation for `Papers.«arxiv-2501.17500».ProjectedReducedSystem`. -/
theorem projectedReducedSystem_def (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (gTilde : Fin N × Fin p → ℝ) (y : OutputSpace N p) :
    ProjectedReducedSystem k_u k_x U X₀ Y u x gTilde y =
      ((omegaMatrix k_u k_x U X₀ x * Y.pinv) *ᵥ gTilde = 0 ∧
        WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) + gTilde = WithLp.ofLp y) :=
  rfl

@[simp, grind =]
theorem projectedReducedSystem_iff (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (gTilde : Fin N × Fin p → ℝ) (y : OutputSpace N p) :
    ProjectedReducedSystem k_u k_x U X₀ Y u x gTilde y ↔
      (omegaMatrix k_u k_x U X₀ x * Y.pinv) *ᵥ gTilde = 0 ∧
        WithLp.ofLp (productPredictor k_u k_x U X₀ Y u x) + gTilde = WithLp.ofLp y :=
  Iff.rfl

/-- Exact alignment between `ProjectedReducedSystem` and the oblique right-inverse form
`Y *ᵥ (omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u) + gTilde = WithLp.ofLp y`. -/
theorem projectedReducedSystem_iff_omegaRightInv (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n)
    (gTilde : Fin N × Fin p → ℝ) (y : OutputSpace N p) :
    ProjectedReducedSystem k_u k_x U X₀ Y u x gTilde y ↔
      (omegaMatrix k_u k_x U X₀ x * Y.pinv) *ᵥ gTilde = 0 ∧
        Y *ᵥ (omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u) + gTilde = WithLp.ofLp y := by
  rw [projectedReducedSystem_iff, productPredictor_eq_omegaRightInv]

private lemma mul_pinv_eq_one_of_rank_eq_card {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] {M : Matrix r c ℝ} (hM : M.rank = Fintype.card r) :
    M * M.pinv = 1 := by
  have hUnit : IsUnit (M * Mᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mpr hM
  have hinj : Function.Injective M.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mp hUnit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact (M * Mᴴ).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)

/-- When the output data matrix `Y` has full row rank `Y.rank = Fintype.card (Fin N × Fin p)`,
`prodGram` is invertible, and `RKHS.kernelVec k_x X₀ x ≠ 0`, every solution `(gTilde, y)` of
`ProjectedReducedSystem` lifts via
`g = omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u + Y.pinv *ᵥ gTilde` to a solution
`(g, y)` of `ReducedWillemsSystem`. -/
theorem projectedReducedSystem_lift_to_reduced
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ}
    (hY : Y.rank = Fintype.card (Fin N × Fin p))
    (hK : IsUnit (prodGram k_u k_x U X₀))
    {u : InputSpace N m} {x : StateSpace n}
    (hkx : RKHS.kernelVec k_x X₀ x ≠ 0)
    {gTilde : Fin N × Fin p → ℝ} {y : OutputSpace N p}
    (hproj : ProjectedReducedSystem k_u k_x U X₀ Y u x gTilde y) :
    ReducedWillemsSystem k_u k_x U X₀ Y u x
      (omegaRightInv k_u k_x U X₀ x *ᵥ RKHS.kernelVec k_u U u + Y.pinv *ᵥ gTilde) y := by
  rw [projectedReducedSystem_iff] at hproj
  rw [reducedWillemsSystem_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, omegaMatrix_mul_omegaRightInv hK hkx,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, hproj.1, add_zero]
  · rw [Matrix.mulVec_add, ← productPredictor_eq_omegaRightInv, Matrix.mulVec_mulVec,
      mul_pinv_eq_one_of_rank_eq_card hY, Matrix.one_mulVec, hproj.2]

/-- At zero projected slack `gTilde = 0`, `ProjectedReducedSystem` holds if and only if
`y = productPredictor k_u k_x U X₀ Y u x`. -/
theorem projectedReducedSystem_zero_iff (k_u : InputSpace N m → InputSpace N m → ℝ)
    (k_x : StateSpace n → StateSpace n → ℝ)
    (U : Fin T_u → InputSpace N m) (X₀ : Fin T_x → StateSpace n)
    (Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ)
    (u : InputSpace N m) (x : StateSpace n) (y : OutputSpace N p) :
    ProjectedReducedSystem k_u k_x U X₀ Y u x 0 y ↔
      y = productPredictor k_u k_x U X₀ Y u x := by
  simp only [projectedReducedSystem_iff, Matrix.mulVec_zero, add_zero, true_and]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h.symm, fun h ↦ by rw [h]⟩

/-- At zero projected slack `gTilde = 0`, `ProjectedReducedSystem` forces `y` to coincide with
`productPredictor k_u k_x U X₀ Y u x`. -/
theorem projectedReducedSystem_zero_slack_eq_productPredictor
    {k_u : InputSpace N m → InputSpace N m → ℝ}
    {k_x : StateSpace n → StateSpace n → ℝ}
    {U : Fin T_u → InputSpace N m} {X₀ : Fin T_x → StateSpace n}
    {Y : Matrix (Fin N × Fin p) (Fin T_u × Fin T_x) ℝ}
    {u : InputSpace N m} {x : StateSpace n} {y : OutputSpace N p}
    (h : ProjectedReducedSystem k_u k_x U X₀ Y u x 0 y) :
    y = productPredictor k_u k_x U X₀ Y u x :=
  (projectedReducedSystem_zero_iff k_u k_x U X₀ Y u x y).mp h

end OutputProjection

/-! ### Gaussian-kernel counterexamples on `T_u = 1, T_x = 2` -/

section GaussianCounterexamples

private noncomputable def ceUnitState : StateSpace 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private noncomputable def ceU : Fin 1 → InputSpace 1 1 :=
  ![0]

private noncomputable def ceX₀ : Fin 2 → StateSpace 1 :=
  ![0, ceUnitState]

private noncomputable def ceSys : StateSpaceSystem 1 1 1 where
  dynamics x u := x + u
  outputMap x := x

private noncomputable def ceKu : InputSpace 1 1 → InputSpace 1 1 → ℝ :=
  RKHS.gaussianKernel 1

private noncomputable def ceKx : StateSpace 1 → StateSpace 1 → ℝ :=
  RKHS.gaussianKernel 1

private noncomputable def ceY : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 2) ℝ :=
  ceSys.outputDataMatrix ceU ceX₀

private lemma ceU_injective : Function.Injective ceU :=
  fun i j _ ↦ Subsingleton.elim i j

private lemma ceX₀_injective : Function.Injective ceX₀ := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrArg (fun z : StateSpace 1 ↦ z 0) hij
    simp [ceX₀, ceUnitState] at h0
  · exfalso
    have h0 := congrArg (fun z : StateSpace 1 ↦ z 0) hij
    simp [ceX₀, ceUnitState] at h0
  · rfl

private lemma ceInputGram_posDef : (inputGram ceKu ceU).PosDef := by
  rw [inputGram_def]
  exact (RKHS.isStrictPdKernel_gaussianKernel (E := InputSpace 1 1) zero_lt_one).posDef_gramMatrix
    ceU_injective

private lemma ceStateGram_posDef : (stateGram ceKx ceX₀).PosDef := by
  rw [stateGram_def]
  exact (RKHS.isStrictPdKernel_gaussianKernel (E := StateSpace 1) zero_lt_one).posDef_gramMatrix
    ceX₀_injective

private lemma ceProdGram_posDef : (prodGram ceKu ceKx ceU ceX₀).PosDef :=
  posDef_prodGram_of_posDef ceInputGram_posDef ceStateGram_posDef

private lemma ceKernelVec_ne_zero (x : StateSpace 1) :
    RKHS.kernelVec ceKx ceX₀ x ≠ 0 := by
  intro h0
  have hpos : 0 < RKHS.gaussianKernel 1 x (ceX₀ 0) := RKHS.gaussianKernel_pos 1 x (ceX₀ 0)
  have heval : RKHS.kernelVec ceKx ceX₀ x 0 = 0 := congrFun h0 0
  rw [RKHS.kernelVec_apply] at heval
  change RKHS.gaussianKernel 1 x (ceX₀ 0) = 0 at heval
  linarith

private lemma ceKx_01 : ceKx (ceX₀ 0) (ceX₀ 1) = Real.exp (-1) := by
  change RKHS.gaussianKernel 1 (0 : StateSpace 1) ceUnitState = Real.exp (-1)
  rw [RKHS.gaussianKernel_def]
  have hnorm : ‖(0 : StateSpace 1) - ceUnitState‖ ^ 2 = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq]
    simp [ceUnitState]
  rw [hnorm]
  norm_num

private lemma ceKx_10 : ceKx (ceX₀ 1) (ceX₀ 0) = Real.exp (-1) := by
  change RKHS.gaussianKernel 1 ceUnitState (0 : StateSpace 1) = Real.exp (-1)
  rw [RKHS.gaussianKernel_symm]
  exact ceKx_01

private lemma ceKx_00 : ceKx (ceX₀ 0) (ceX₀ 0) = 1 :=
  RKHS.gaussianKernel_self 1 (ceX₀ 0)

private lemma ceKx_11 : ceKx (ceX₀ 1) (ceX₀ 1) = 1 :=
  RKHS.gaussianKernel_self 1 (ceX₀ 1)

private lemma ceKu_00 : ceKu (ceU 0) (ceU 0) = 1 :=
  RKHS.gaussianKernel_self 1 (ceU 0)

private lemma ceNormSq_kx0 :
    ‖WithLp.toLp 2 (RKHS.kernelVec ceKx ceX₀ (ceX₀ 0))‖ ^ 2 = 1 + Real.exp (-1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [RKHS.kernelVec_apply, ceKx_00, ceKx_01]
  norm_num

private lemma ceOmegaMatrix_00 :
    omegaMatrix ceKu ceKx ceU ceX₀ (ceX₀ 0) 0 (0, 0) = 1 := by
  rw [omegaMatrix_apply ceKu ceKx ceU ceX₀ (ceKernelVec_ne_zero (ceX₀ 0)) 0 (0, 0),
    ceNormSq_kx0, Fin.sum_univ_two, ceKu_00, ceKx_00, ceKx_01, ceKx_10]
  have hden : 1 + Real.exp (-1) ^ 2 ≠ 0 := by positivity
  field_simp [hden]

private lemma ceOmegaMatrix_01 :
    omegaMatrix ceKu ceKx ceU ceX₀ (ceX₀ 0) 0 (0, 1) =
      2 * Real.exp (-1) / (1 + Real.exp (-1) ^ 2) := by
  rw [omegaMatrix_apply ceKu ceKx ceU ceX₀ (ceKernelVec_ne_zero (ceX₀ 0)) 0 (0, 1),
    ceNormSq_kx0, Fin.sum_univ_two, ceKu_00, ceKx_00, ceKx_01, ceKx_11]
  ring

private lemma ceY_00 : ceY (0, 0) (0, 0) = 0 := by
  change ceSys.outputDataMatrix ceU ceX₀ (0, 0) (0, 0) = 0
  rw [StateSpaceSystem.outputDataMatrix_apply, StateSpaceSystem.horizonOutput_apply,
    StateSpaceSystem.horizonState_succ, Fin.castSucc_zero, StateSpaceSystem.horizonState_zero]
  simp [ceSys, ceU, ceX₀]

private lemma ceY_01 : ceY (0, 0) (0, 1) = 1 := by
  change ceSys.outputDataMatrix ceU ceX₀ (0, 0) (0, 1) = 1
  rw [StateSpaceSystem.outputDataMatrix_apply, StateSpaceSystem.horizonOutput_apply,
    StateSpaceSystem.horizonState_succ, Fin.castSucc_zero, StateSpaceSystem.horizonState_zero]
  simp [ceSys, ceU, ceX₀, ceUnitState]

private lemma ceBasis0_solves_prodGram :
    prodGram ceKu ceKx ceU ceX₀ *ᵥ (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0) =
      prodKernelVec ceKu ceKx ceU ceX₀ (ceU 0) (ceX₀ 0) := by
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ceKu_00, ceKx_00, ceKx_01, ceKx_10]

private lemma ceInv_mulVec_prodKernelVec :
    (prodGram ceKu ceKx ceU ceX₀)⁻¹ *ᵥ prodKernelVec ceKu ceKx ceU ceX₀ (ceU 0) (ceX₀ 0) =
      fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0 := by
  have hdet : IsUnit (prodGram ceKu ceKx ceU ceX₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ceProdGram_posDef.isUnit
  rw [← ceBasis0_solves_prodGram, Matrix.mulVec_mulVec,
    (prodGram ceKu ceKx ceU ceX₀).nonsing_inv_mul hdet, Matrix.one_mulVec]

private lemma ceProductPredictor_eq_zero :
    productPredictor ceKu ceKx ceU ceX₀ ceY (ceU 0) (ceX₀ 0) = 0 := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_productPredictor, ceInv_mulVec_prodKernelVec]
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ceY_00]

private lemma ceOmegaRightInv_eq :
    omegaRightInv ceKu ceKx ceU ceX₀ (ceX₀ 0) =
      Matrix.of fun p (_ : Fin 1) ↦ if p.2 = 0 then (1 : ℝ) else 0 := by
  ext ⟨i, j⟩ k
  fin_cases i
  fin_cases k
  have hvec := omegaRightInv_mulVec_kernelVec ceKu ceKx ceU ceX₀ (ceU 0) (ceX₀ 0)
  rw [ceInv_mulVec_prodKernelVec] at hvec
  have hk1 : RKHS.kernelVec ceKu ceU (ceU 0) = fun _ ↦ (1 : ℝ) := by
    ext r
    fin_cases r
    rw [RKHS.kernelVec_apply]
    exact ceKu_00
  rw [hk1] at hvec
  have hj := congrFun hvec (0, j)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hj

/-- Gaussian-kernel counterexample for $T_u = 1$, $T_x = 2$, $N = n = m = p = 1$: with strictly
positive-definite Gaussian kernels ($\sigma = 1$), distinct samples `U = ![0]` and
`X₀ = ![0, e₁]`, and output matrix `Y = sys.outputDataMatrix U X₀` of the discrete-time state-space
system $x_{k+1} = x_k + u_k$, $y_k = x_k$, both `inputGram` and `stateGram` are positive definite
(hence full rank) and `RKHS.kernelVec k_x X₀ x ≠ 0` holds for every `x : StateSpace 1`, yet at
`(U 0, X₀ 0)` there exists a solution `(g, y)` of `ReducedWillemsSystem` whose output `y` differs
from `productPredictor` and therefore fails `WillemsSystem` for every `g'`. -/
theorem counterexample_lemma_1_not_equiv :
    ∃ (sys : StateSpaceSystem 1 1 1)
      (k_u : InputSpace 1 1 → InputSpace 1 1 → ℝ)
      (k_x : StateSpace 1 → StateSpace 1 → ℝ)
      (U : Fin 1 → InputSpace 1 1) (X₀ : Fin 2 → StateSpace 1),
      let Y := sys.outputDataMatrix U X₀
      Function.Injective U ∧ Function.Injective X₀ ∧
      (inputGram k_u U).PosDef ∧ (stateGram k_x X₀).PosDef ∧
      (prodGram k_u k_x U X₀).PosDef ∧
      (inputGram k_u U).rank = Fintype.card (Fin 1) ∧
      (stateGram k_x X₀).rank = Fintype.card (Fin 2) ∧
      (∀ x : StateSpace 1, RKHS.kernelVec k_x X₀ x ≠ 0) ∧
      ∃ (g : Fin 1 × Fin 2 → ℝ) (y : OutputSpace 1 1),
        ReducedWillemsSystem k_u k_x U X₀ Y (U 0) (X₀ 0) g y ∧
        y ≠ productPredictor k_u k_x U X₀ Y (U 0) (X₀ 0) ∧
        ¬ WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ (U 0) (X₀ 0))
            Y g (WithLp.ofLp y) ∧
        ∀ g' : Fin 1 × Fin 2 → ℝ,
          ¬ WillemsSystem (prodGram k_u k_x U X₀) (prodKernelVec k_u k_x U X₀ (U 0) (X₀ 0))
              Y g' (WithLp.ofLp y) := by
  refine ⟨ceSys, ceKu, ceKx, ceU, ceX₀, ?_⟩
  intro Y
  have hY_eq : Y = ceY := rfl
  have hrank_u : (inputGram ceKu ceU).rank = Fintype.card (Fin 1) :=
    Matrix.rank_of_isUnit _ ceInputGram_posDef.isUnit
  have hrank_x : (stateGram ceKx ceX₀).rank = Fintype.card (Fin 2) :=
    Matrix.rank_of_isUnit _ ceStateGram_posDef.isUnit
  refine ⟨ceU_injective, ceX₀_injective, ceInputGram_posDef, ceStateGram_posDef,
    ceProdGram_posDef, hrank_u, hrank_x, ceKernelVec_ne_zero, ?_⟩
  let c : ℝ := (1 + Real.exp (-1) ^ 2) / (2 * Real.exp (-1))
  have ha_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hc_pos : 0 < c := by positivity
  let g : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 0 else c
  let y : OutputSpace 1 1 := WithLp.toLp 2 (ceY *ᵥ g)
  have hred : ReducedWillemsSystem ceKu ceKx ceU ceX₀ Y (ceU 0) (ceX₀ 0) g y := by
    rw [hY_eq, reducedWillemsSystem_iff]
    refine ⟨?_, rfl⟩
    ext i
    fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte, g,
      mul_zero, zero_add, ceOmegaMatrix_01, RKHS.kernelVec_apply, ceKu_00, c]
    have hden : 1 + Real.exp (-1) ^ 2 ≠ 0 := by positivity
    field_simp [ha_pos.ne', hden]
  have hy_ne : y ≠ productPredictor ceKu ceKx ceU ceX₀ Y (ceU 0) (ceX₀ 0) := by
    rw [hY_eq, ceProductPredictor_eq_zero]
    intro hy0
    have hcoord := congrArg (fun z : OutputSpace 1 1 ↦ z (0, 0)) hy0
    simp only [y, PiLp.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, ceY_00,
      ceY_01, g] at hcoord
    linarith
  have hnot_all : ∀ g' : Fin 1 × Fin 2 → ℝ,
      ¬ WillemsSystem (prodGram ceKu ceKx ceU ceX₀)
          (prodKernelVec ceKu ceKx ceU ceX₀ (ceU 0) (ceX₀ 0)) Y g' (WithLp.ofLp y) := by
    intro g' hw
    have hy_eq := ((willemsSystem_iff_productPredictor_of_isUnit ceProdGram_posDef.isUnit
      Y (ceU 0) (ceX₀ 0) g' y).mp hw).2
    exact hy_ne hy_eq
  exact ⟨g, y, hred, hy_ne, hnot_all g, hnot_all⟩

/-- Gaussian-kernel separation witness for $T_u = 1$, $T_x = 2$, $N = n = m = p = 1$: with
strictly positive-definite Gaussian kernels ($\sigma = 1$), distinct samples `U = ![0]` and
`X₀ = ![0, e₁]`, and `Y = sys.outputDataMatrix U X₀`, `prodGram` is positive definite,
`RKHS.kernelVec k_x X₀ (X₀ 0) ≠ 0`, and `omegaMatrix * omegaRightInv = 1`, yet
`omegaRightInv ≠ (omegaMatrix).pinv`, `¬ IsMoorePenroseInverse omegaMatrix omegaRightInv`, and
replacing `omegaRightInv` by `(omegaMatrix).pinv` changes the predicted output away from
`productPredictor`. -/
theorem counterexample_omegaRightInv_ne_pinv :
    ∃ (sys : StateSpaceSystem 1 1 1)
      (k_u : InputSpace 1 1 → InputSpace 1 1 → ℝ)
      (k_x : StateSpace 1 → StateSpace 1 → ℝ)
      (U : Fin 1 → InputSpace 1 1) (X₀ : Fin 2 → StateSpace 1),
      let Y := sys.outputDataMatrix U X₀
      let Ω := omegaMatrix k_u k_x U X₀ (X₀ 0)
      let R₀ := omegaRightInv k_u k_x U X₀ (X₀ 0)
      Function.Injective U ∧ Function.Injective X₀ ∧
      (prodGram k_u k_x U X₀).PosDef ∧
      RKHS.kernelVec k_x X₀ (X₀ 0) ≠ 0 ∧
      Ω * R₀ = 1 ∧
      R₀ ≠ Ω.pinv ∧
      ¬ Matrix.IsMoorePenroseInverse Ω R₀ ∧
      Y *ᵥ (Ω.pinv *ᵥ RKHS.kernelVec k_u U (U 0)) ≠
        WithLp.ofLp (productPredictor k_u k_x U X₀ Y (U 0) (X₀ 0)) := by
  refine ⟨ceSys, ceKu, ceKx, ceU, ceX₀, ?_⟩
  intro Y Ω R₀
  have hY_eq : Y = ceY := rfl
  have hΩ_eq : Ω = omegaMatrix ceKu ceKx ceU ceX₀ (ceX₀ 0) := rfl
  have hR₀_eq : R₀ = omegaRightInv ceKu ceKx ceU ceX₀ (ceX₀ 0) := rfl
  have hmul : Ω * R₀ = 1 :=
    omegaMatrix_mul_omegaRightInv ceProdGram_posDef.isUnit (ceKernelVec_ne_zero (ceX₀ 0))
  let b : ℝ := 2 * Real.exp (-1) / (1 + Real.exp (-1) ^ 2)
  have ha_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hb_pos : 0 < b := by positivity
  have hden_pos : 0 < 1 + b ^ 2 := by positivity
  let G : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ :=
    Matrix.of fun p _ ↦ if p.2 = 0 then 1 / (1 + b ^ 2) else b / (1 + b ^ 2)
  have hΩ_mat : Ω = Matrix.of fun (_ : Fin 1) p ↦ if p.2 = 0 then (1 : ℝ) else b := by
    ext i ⟨j, l⟩
    fin_cases i
    fin_cases j
    fin_cases l
    · exact ceOmegaMatrix_00
    · exact ceOmegaMatrix_01
  have hΩG : Ω * G = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [hΩ_mat]
    simp only [G, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, one_mul, Matrix.one_apply]
    field_simp [hden_pos.ne']
  have hMP_G : Matrix.IsMoorePenroseInverse Ω G := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hΩG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hΩG, Matrix.mul_one]
    · rw [hΩG]
      exact Matrix.isHermitian_one
    · refine Matrix.IsHermitian.ext fun ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ ↦ ?_
      fin_cases i₁
      fin_cases i₂
      rw [hΩ_mat]
      fin_cases l₁ <;> fin_cases l₂ <;>
        simp [G, Matrix.mul_apply] <;>
        ring
  have hpinv_eq : Ω.pinv = G := Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hMP_G
  have hR₀_ne : R₀ ≠ Ω.pinv := by
    rw [hpinv_eq, hR₀_eq, ceOmegaRightInv_eq]
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ ↦ M (0, 1) 0) heq
    simp only [G, Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte] at h01
    have hpos : 0 < b / (1 + b ^ 2) := div_pos hb_pos hden_pos
    linarith
  have hnotMP : ¬ Matrix.IsMoorePenroseInverse Ω R₀ :=
    fun hMP ↦ hR₀_ne (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr hMP)
  have hpred_ne :
      Y *ᵥ (Ω.pinv *ᵥ RKHS.kernelVec ceKu ceU (ceU 0)) ≠
        WithLp.ofLp (productPredictor ceKu ceKx ceU ceX₀ Y (ceU 0) (ceX₀ 0)) := by
    rw [hY_eq, ceProductPredictor_eq_zero, hpinv_eq]
    intro heq
    have hcoord := congrFun heq (0, 0)
    simp only [PiLp.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte, G,
      Matrix.of_apply, RKHS.kernelVec_apply, ceKu_00, ceY_00, ceY_01] at hcoord
    have hpos : 0 < b / (1 + b ^ 2) := div_pos hb_pos hden_pos
    linarith
  exact ⟨ceU_injective, ceX₀_injective, ceProdGram_posDef, ceKernelVec_ne_zero (ceX₀ 0),
    hmul, hR₀_ne, hnotMP, hpred_ne⟩

end GaussianCounterexamples

end Papers.arxiv_2501_17500
