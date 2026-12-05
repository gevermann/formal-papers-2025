module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Matrix.PosDef.Rank
import PaperLib.Optimization.Conic.SProcedure

/-!
# Set-Valued Regression, Worst-Case Parameter Bounds, Gradients, and Uncertainty

This module formalizes Sections II, III-A, and III-B of Jaap Eising and Jorge Cortés,
*Set-valued regression and cautious suboptimization: From noisy data to optimality*
(`arXiv:2506.07622v1`), under standard Lean axioms:

1. **Linear basis-function parameterization**: `basisVec`, `paramFun`, and `featureMatrix`.
2. **Partitioned matrices, Schur complements, and quadratic noise models**: `block11`–`block22`,
   `schurComp`, `quadSet`, `quadForm_eq_schurComp_sub`, `le_zero_iff_schurComp_nonpos`,
   `IsNoiseMatrix`, and `energyNoiseMatrix`.
3. **Set-valued regression, excitation, least-squares estimates, and informativity**:
   `consistentParams`, `regressionMatrix`, `consistentParams_eq_quadSet`, persistent-excitation
   equivalences, `lseParam`, `phiLSE`, and `IsInformativeForSubopt`.
4. **Worst-case realizations, closed-form bounds, gradients, and weighted uncertainty**:
   `phiUpper`, `phiLower`, closed-form formulas, explicit gradients via `coeffUpper` and
   `coeffLower`, `uncertainty`, and `weightedMatrix`.

## Main declarations

- `Papers.arxiv_2506_07622.basisVec`, `Papers.arxiv_2506_07622.paramFun`,
  `Papers.arxiv_2506_07622.featureMatrix`, `Papers.arxiv_2506_07622.schurComp`,
  `Papers.arxiv_2506_07622.quadSet`, `Papers.arxiv_2506_07622.quadForm_eq_schurComp_sub`,
  `Papers.arxiv_2506_07622.IsNoiseMatrix`, `Papers.arxiv_2506_07622.energyNoiseMatrix`.
- `Papers.arxiv_2506_07622.consistentParams`, `Papers.arxiv_2506_07622.regressionMatrix`,
  `Papers.arxiv_2506_07622.consistentParams_eq_quadSet`,
  `Papers.arxiv_2506_07622.isBounded_consistentParams_iff_neg_block22_posDef`,
  `Papers.arxiv_2506_07622.lseParam`, `Papers.arxiv_2506_07622.phiLSE`,
  `Papers.arxiv_2506_07622.IsInformativeForSubopt`.
- `Papers.arxiv_2506_07622.phiUpper`, `Papers.arxiv_2506_07622.phiLower`,
  `Papers.arxiv_2506_07622.phiUpper_quadSet`, `Papers.arxiv_2506_07622.phiLower_quadSet`,
  `Papers.arxiv_2506_07622.coeffUpper`, `Papers.arxiv_2506_07622.coeffLower`,
  `Papers.arxiv_2506_07622.gradient_phiUpper_quadSet`, `Papers.arxiv_2506_07622.uncertainty`,
  `Papers.arxiv_2506_07622.weightedMatrix`,
  `Papers.arxiv_2506_07622.phiUpper_add_mul_uncertainty`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Section II, lines 301–472 (`\eqref{eq:Y-W}`, Assumption 1 `\label{as:noise model}`,
  `\eqref{eq:def Gamma}`, `\eqref{eq:defN}`, Remarks II.1–II.2, Problem 1): `basisVec`, `paramFun`,
  `featureMatrix`, `block11`–`block22`, `schurComp`, `quadSet`, `IsNoiseMatrix`,
  `consistentParams`, `regressionMatrix`, `lseParam`, `phiLSE`, `IsInformativeForSubopt`.
- Section III-A & III-B, lines 473–790 (`\eqref{eq:def g h}`, Theorem III.1, Corollary III.2,
  `\eqref{eq:weighted cs}`, Lemma III.3): `phiUpper`, `phiLower`, `phiUpper_quadSet`,
  `phiLower_quadSet`, `coeffUpper`, `coeffLower`, `gradient_phiUpper_quadSet`,
  `uncertainty_eq_closedForm`, `weightedMatrix`, `phiUpper_add_mul_uncertainty`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter
open scoped Matrix MatrixOrder InnerProductSpace Gradient Topology

namespace Papers.arxiv_2506_07622

/-! ### Basis Functions, Linear Parameterization, and Feature Matrices -/

section BasisParameterization
variable {n k T : ℕ}

/-- Feature vector `b(z) = [φ₁(z), …, φₖ(z)]ᵀ` evaluating `k` basis functions at `z`. -/
def basisVec (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Fin k → ℝ := fun i ↦ φ i z
/-- Definitional expansion of `basisVec`. -/
lemma basisVec_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    basisVec φ z = fun i ↦ φ i z := by rfl
/-- Coordinate evaluation of `basisVec`. -/
@[simp, grind =] lemma basisVec_apply (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin k) : basisVec φ z i = φ i z := by rfl

/-- Linearly parameterized function `φ^γ(z) = γᵀ b(z) = ∑ i, γᵢ φᵢ(z)`. -/
def paramFun (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (γ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := γ ⬝ᵥ basisVec φ z
/-- Definitional expansion of `paramFun` as `γ ⬝ᵥ basisVec φ z`. -/
lemma paramFun_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (γ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : paramFun φ γ z = γ ⬝ᵥ basisVec φ z := by rfl
/-- Explicit finite-sum expansion `paramFun φ γ z = ∑ i, γ i * φ i z`. -/
lemma paramFun_eq_sum (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (γ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : paramFun φ γ z = ∑ i : Fin k, γ i * φ i z := by rfl
/-- Evaluating `paramFun` at `γ = 0` yields `0`. -/
@[simp, grind =] lemma paramFun_zero (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : paramFun φ 0 z = 0 := by simp [paramFun_def]
/-- Additivity of `paramFun` in `γ`. -/
lemma paramFun_add (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (γ₁ γ₂ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    paramFun φ (γ₁ + γ₂) z = paramFun φ γ₁ z + paramFun φ γ₂ z := by
  simp [paramFun_def, add_dotProduct]
/-- Scalar homogeneity of `paramFun` in `γ`. -/
lemma paramFun_smul (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ) (γ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : paramFun φ (c • γ) z = c * paramFun φ γ z := by
  simp [paramFun_def, smul_dotProduct]
/-- Parameter negation negates `paramFun`. -/
@[simp, grind =] lemma paramFun_neg (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (γ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : paramFun φ (-γ) z = -paramFun φ γ z := by simp [paramFun_def]
/-- Linearity of `paramFun` under parameter subtraction. -/
lemma paramFun_sub (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (γ₁ γ₂ : Fin k → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    paramFun φ (γ₁ - γ₂) z = paramFun φ γ₁ z - paramFun φ γ₂ z := by
  simp [paramFun_def, sub_dotProduct]
/-- Continuity of `paramFun φ γ` when every basis function `φ i` is continuous. -/
lemma continuous_paramFun {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (γ : Fin k → ℝ) : Continuous (paramFun φ γ) := by
  unfold paramFun basisVec dotProduct; fun_prop
/-- Continuity of `γ ↦ paramFun φ γ z` for fixed `z`. -/
lemma continuous_paramFun_left (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Continuous (fun γ : Fin k → ℝ ↦ paramFun φ γ z) := by
  unfold paramFun basisVec dotProduct; fun_prop

/-- Sample feature matrix `Φ = [b(z₁) ⋯ b(z_T)]` of size `k × T`. -/
def featureMatrix (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin n)) : Matrix (Fin k) (Fin T) ℝ :=
  Matrix.of fun i j ↦ φ i (z j)
/-- Definitional expansion of `featureMatrix`. -/
lemma featureMatrix_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin n)) :
    featureMatrix φ z = Matrix.of fun i j ↦ φ i (z j) := by rfl
/-- Matrix entry evaluation for `featureMatrix`. -/
@[simp, grind =] lemma featureMatrix_apply (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin n)) (i : Fin k) (j : Fin T) :
    featureMatrix φ z i j = φ i (z j) := by rfl
/-- Column `j` of `featureMatrix φ z` equals `basisVec φ (z j)`. -/
lemma featureMatrix_col (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin n)) (j : Fin T) :
    (featureMatrix φ z).col j = basisVec φ (z j) := by rfl
/-- Right multiplication `γ ᵥ* featureMatrix φ z` evaluates `paramFun φ γ` at each sample `z j`. -/
@[simp, grind =] lemma vecMul_featureMatrix_apply (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : Fin T → EuclideanSpace ℝ (Fin n)) (γ : Fin k → ℝ) (j : Fin T) :
    (γ ᵥ* featureMatrix φ z) j = paramFun φ γ (z j) := by
  simp [Matrix.vecMul, dotProduct, paramFun_eq_sum]

end BasisParameterization

/-! ### Partitioned Matrices, Schur Complements, and Quadratic Noise Sets -/

section PartitionedQuadSet
variable {ℓ T : ℕ}

/-- Scalar `(1, 1)` block `M₁₁ ∈ ℝ` of a `(1 + ℓ) × (1 + ℓ)` partitioned matrix `M`. -/
def block11 (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : ℝ := M (Sum.inl ()) (Sum.inl ())
/-- Definitional expansion of `block11`. -/
lemma block11_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    block11 M = M (Sum.inl ()) (Sum.inl ()) := by rfl
/-- Top-right `(1, 2)` row block `M₁₂ ∈ ℝ^ℓ` of a `(1 + ℓ) × (1 + ℓ)` partitioned matrix `M`. -/
def block12 (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : Fin ℓ → ℝ :=
  fun i ↦ M (Sum.inl ()) (Sum.inr i)
/-- Definitional expansion of `block12`. -/
lemma block12_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    block12 M = fun i ↦ M (Sum.inl ()) (Sum.inr i) := by rfl
/-- Coordinate evaluation of `block12`. -/
@[simp, grind =] lemma block12_apply (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) (i : Fin ℓ) :
    block12 M i = M (Sum.inl ()) (Sum.inr i) := by rfl
/-- Bottom-left `(2, 1)` column block `M₂₁ ∈ ℝ^ℓ` of a `(1 + ℓ) × (1 + ℓ)` partitioned matrix. -/
def block21 (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : Fin ℓ → ℝ :=
  fun i ↦ M (Sum.inr i) (Sum.inl ())
/-- Definitional expansion of `block21`. -/
lemma block21_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    block21 M = fun i ↦ M (Sum.inr i) (Sum.inl ()) := by rfl
/-- Coordinate evaluation of `block21`. -/
@[simp, grind =] lemma block21_apply (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) (i : Fin ℓ) :
    block21 M i = M (Sum.inr i) (Sum.inl ()) := by rfl
/-- Bottom-right `ℓ × ℓ` block `M₂₂` of a `(1 + ℓ) × (1 + ℓ)` partitioned matrix `M`. -/
def block22 (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : Matrix (Fin ℓ) (Fin ℓ) ℝ := M.toBlocks₂₂
/-- Definitional expansion of `block22`. -/
lemma block22_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : block22 M = M.toBlocks₂₂ := by rfl
/-- Matrix entry evaluation of `block22`. -/
@[simp, grind =] lemma block22_apply (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) (i j : Fin ℓ) :
    block22 M i j = M (Sum.inr i) (Sum.inr j) := by rfl
/-- `block11` of `Matrix.fromBlocks`. -/
@[simp, grind =] lemma block11_fromBlocks (A : Matrix Unit Unit ℝ) (B : Matrix Unit (Fin ℓ) ℝ)
    (C : Matrix (Fin ℓ) Unit ℝ) (D : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    block11 (Matrix.fromBlocks A B C D) = A () () := by rfl
/-- `block12` of `Matrix.fromBlocks`. -/
@[simp, grind =] lemma block12_fromBlocks (A : Matrix Unit Unit ℝ) (B : Matrix Unit (Fin ℓ) ℝ)
    (C : Matrix (Fin ℓ) Unit ℝ) (D : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    block12 (Matrix.fromBlocks A B C D) = B () := by rfl
/-- `block21` of `Matrix.fromBlocks`. -/
@[simp, grind =] lemma block21_fromBlocks (A : Matrix Unit Unit ℝ) (B : Matrix Unit (Fin ℓ) ℝ)
    (C : Matrix (Fin ℓ) Unit ℝ) (D : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    block21 (Matrix.fromBlocks A B C D) = fun i ↦ C i () := by rfl
/-- `block22` of `Matrix.fromBlocks`. -/
@[simp, grind =] lemma block22_fromBlocks (A : Matrix Unit Unit ℝ) (B : Matrix Unit (Fin ℓ) ℝ)
    (C : Matrix (Fin ℓ) Unit ℝ) (D : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    block22 (Matrix.fromBlocks A B C D) = D := by rfl

/-- Reconstruction of a `(1 + ℓ) × (1 + ℓ)` matrix from its four blocks. -/
lemma eq_fromBlocks (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    M = Matrix.fromBlocks (Matrix.of fun _ _ ↦ block11 M)
      (Matrix.of fun _ j ↦ block12 M j) (Matrix.of fun i _ ↦ block21 M i) (block22 M) := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl

/-- Symmetry of a `(1 + ℓ) × (1 + ℓ)` partitioned matrix in terms of its blocks. -/
theorem isSymm_iff_blocks {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ} :
    M.IsSymm ↔ block12 M = block21 M ∧ (block22 M).IsSymm := by
  refine ⟨fun hM ↦ ⟨funext fun i ↦ (congr_fun₂ hM (Sum.inl ()) (Sum.inr i)).symm, ?_⟩, ?_⟩
  · ext i j; exact congr_fun₂ hM (Sum.inr i) (Sum.inr j)
  · rintro ⟨h12, h22⟩; ext (⟨⟩ | i) (⟨⟩ | j)
    · rfl
    · exact congrFun h12.symm j
    · exact congrFun h12 i
    · exact congr_fun₂ h22 i j
/-- If `M` is symmetric, then `block12 M = block21 M`. -/
lemma block12_eq_block21_of_isSymm {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ} (hM : M.IsSymm) :
    block12 M = block21 M := (isSymm_iff_blocks.mp hM).1
/-- If `M` is symmetric, then `block22 M` is symmetric. -/
lemma block22_isSymm_of_isSymm {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ} (hM : M.IsSymm) :
    (block22 M).IsSymm := (isSymm_iff_blocks.mp hM).2

/-- Schur complement `M | M₂₂ = M₁₁ - M₁₂ M₂₂⁻¹ M₂₁` with respect to `block22 M`. -/
def schurComp (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : ℝ :=
  block11 M - block12 M ⬝ᵥ (block22 M)⁻¹ *ᵥ block21 M
/-- Definitional expansion of `schurComp`. -/
lemma schurComp_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    schurComp M = block11 M - block12 M ⬝ᵥ (block22 M)⁻¹ *ᵥ block21 M := by rfl

/-- Quadratic set `mathcal{Z}(M) = {v ∈ ℝ^ℓ | [1; v]ᵀ M [1; v] ≥ 0}`. -/
def quadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : Set (Fin ℓ → ℝ) :=
  {v | 0 ≤ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v)}
/-- Definitional expansion of `quadSet`. -/
lemma quadSet_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    quadSet M = {v | 0 ≤ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ
      M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v)} := by rfl
/-- Membership characterization for `quadSet`. -/
@[simp, grind =] lemma mem_quadSet_iff {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    {v : Fin ℓ → ℝ} : v ∈ quadSet M ↔ 0 ≤ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ
      M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) := by rfl

/-- Blockwise expansion of `[1; v]ᵀ M [1; v]`. -/
lemma quadForm_eq_blocks (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) (v : Fin ℓ → ℝ) :
    (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) =
      block11 M + block12 M ⬝ᵥ v + v ⬝ᵥ block21 M + v ⬝ᵥ block22 M *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, one_mul, mul_one, mul_add, Finset.sum_add_distrib,
    block11_def, block12_apply, block21_apply, block22_apply]; ring

private lemma isUnit_of_neg_posDef {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : (-A).PosDef) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hu : IsUnit (-A).det := (Matrix.isUnit_iff_isUnit_det (-A)).mp hA.isUnit
  rw [Matrix.det_neg, IsUnit.mul_iff] at hu; exact hu.2

/-- When `(-block22 M).PosDef`, `(-block22 M)⁻¹ = -(block22 M)⁻¹`. -/
lemma inv_neg_block22 {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ} (h22 : (-block22 M).PosDef) :
    (-block22 M)⁻¹ = -(block22 M)⁻¹ := by
  let _ : Invertible (block22 M) := (isUnit_of_neg_posDef h22).invertible
  exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_inv_of_invertible])

/-- Completing-the-square identity for symmetric `M` with `(-block22 M).PosDef`. -/
theorem quadForm_eq_schurComp_sub {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) (v : Fin ℓ → ℝ) :
    (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) =
      schurComp M - (v - (-(block22 M)⁻¹ *ᵥ block21 M)) ⬝ᵥ (-block22 M) *ᵥ
        (v - (-(block22 M)⁻¹ *ᵥ block21 M)) := by
  set A := block22 M; set c : Fin ℓ → ℝ := -A⁻¹ *ᵥ block21 M
  let _ : Invertible A := (isUnit_of_neg_posDef h22).invertible
  have hAsymm : A.IsSymm := block22_isSymm_of_isSymm hSymm
  have h12 : block12 M = block21 M := block12_eq_block21_of_isSymm hSymm
  have hAc : A *ᵥ c = -block21 M := by
    simp only [c, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hcAv : c ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ block21 M) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm.eq, hAc, neg_dotProduct,
      dotProduct_comm]
  have hcAc : c ⬝ᵥ A *ᵥ c = block12 M ⬝ᵥ A⁻¹ *ᵥ block21 M := by
    rw [hAc]; dsimp only [c]
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_comm, h12]
  rw [quadForm_eq_blocks, schurComp_def, Matrix.neg_mulVec, dotProduct_neg, sub_neg_eq_add]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hcAc, hcAv, hAc, dotProduct_neg]
  have hv12 : block12 M ⬝ᵥ v = v ⬝ᵥ block21 M := by rw [h12, dotProduct_comm]
  linarith

/-- Ellipsoidal membership characterization of `quadSet M`. -/
theorem mem_quadSet_iff_schurComp {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) {v : Fin ℓ → ℝ} :
    v ∈ quadSet M ↔ (v - (-(block22 M)⁻¹ *ᵥ block21 M)) ⬝ᵥ (-block22 M) *ᵥ
      (v - (-(block22 M)⁻¹ *ᵥ block21 M)) ≤ schurComp M := by
  rw [mem_quadSet_iff, quadForm_eq_schurComp_sub hSymm h22, sub_nonneg]

/-- For symmetric `M` with `(-block22 M).PosDef`, `quadSet M` is nonempty iff `0 ≤ schurComp M`. -/
theorem quadSet_nonempty_iff_schurComp_nonneg {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) :
    (quadSet M).Nonempty ↔ 0 ≤ schurComp M := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hs ↦ ⟨-(block22 M)⁻¹ *ᵥ block21 M, ?_⟩⟩
  · rw [mem_quadSet_iff_schurComp hSymm h22] at hv
    have hnn : 0 ≤ (v - (-(block22 M)⁻¹ *ᵥ block21 M)) ⬝ᵥ (-block22 M) *ᵥ
        (v - (-(block22 M)⁻¹ *ᵥ block21 M)) := by
      simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg _
    exact hnn.trans hv
  · rwa [mem_quadSet_iff_schurComp hSymm h22, sub_self, Matrix.mulVec_zero, dotProduct_zero]

/-- For symmetric `M` with `(-block22 M).PosDef`, `M ≤ 0` iff `schurComp M ≤ 0`. -/
theorem le_zero_iff_schurComp_nonpos {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) : M ≤ 0 ↔ schurComp M ≤ 0 := by
  rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun hs ↦ ⟨hSymm, fun x ↦ ?_⟩⟩
  · have h := hall (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (-(block22 M)⁻¹ *ᵥ block21 M))
    rwa [quadForm_eq_schurComp_sub hSymm h22, sub_self, Matrix.mulVec_zero, dotProduct_zero,
      sub_zero] at h
  · set t := x (Sum.inl ()); set y : Fin ℓ → ℝ := fun i ↦ x (Sum.inr i)
    by_cases ht : t = 0
    · have hx : x = Sum.elim (fun _ : Unit ↦ (0 : ℝ)) y := by ext (⟨⟩ | i) <;> simp [t, y, ht]
      have hq : x ⬝ᵥ M *ᵥ x = -(y ⬝ᵥ (-block22 M) *ᵥ y) := by
        rw [hx]
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
          Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, zero_add, Matrix.neg_apply, block22_apply]
        simp [mul_neg, Finset.sum_neg_distrib]
      rw [hq, neg_nonpos]
      simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg y
    · have hx : x = t • Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (t⁻¹ • y) := by
        ext (⟨⟩ | i) <;> simp [t, y, mul_inv_cancel_left₀ ht]
      rw [hx, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        quadForm_eq_schurComp_sub hSymm h22]
      have hnn : 0 ≤ (t⁻¹ • y - (-(block22 M)⁻¹ *ᵥ block21 M)) ⬝ᵥ (-block22 M) *ᵥ
          (t⁻¹ • y - (-(block22 M)⁻¹ *ᵥ block21 M)) := by
        simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg _
      nlinarith [mul_self_nonneg t]

/-- Every quadratic set `quadSet M` is closed. -/
theorem isClosed_quadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : IsClosed (quadSet M) := by
  rw [quadSet_def]; simp_rw [quadForm_eq_blocks]
  refine isClosed_le continuous_const ?_; simp only [dotProduct, Matrix.mulVec]; fun_prop

/-- If `M` is symmetric and `(-block22 M).PosDef`, then `quadSet M` is convex. -/
theorem convex_quadSet {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) : Convex ℝ (quadSet M) := by
  set Q := -block22 M; set c := -(block22 M)⁻¹ *ᵥ block21 M
  have hQsymm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, (block22_isSymm_of_isSymm hSymm).eq]
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab; obtain rfl : b = 1 - a := by linarith
  rw [mem_quadSet_iff_schurComp hSymm h22] at hv₁ hv₂ ⊢
  set u₁ := v₁ - c; set u₂ := v₂ - c
  have hcomb : a • v₁ + (1 - a) • v₂ - c = a • u₁ + (1 - a) • u₂ := by
    ext i; simp only [u₁, u₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu12 : u₂ ⬝ᵥ Q *ᵥ u₁ = u₁ ⬝ᵥ Q *ᵥ u₂ := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm.eq]
  have hid : (a • u₁ + (1 - a) • u₂) ⬝ᵥ Q *ᵥ (a • u₁ + (1 - a) • u₂) =
      a * (u₁ ⬝ᵥ Q *ᵥ u₁) + (1 - a) * (u₂ ⬝ᵥ Q *ᵥ u₂) -
        a * (1 - a) * ((u₁ - u₂) ⬝ᵥ Q *ᵥ (u₁ - u₂)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hu12]; ring
  have hdiff_nn : 0 ≤ (u₁ - u₂) ⬝ᵥ Q *ᵥ (u₁ - u₂) := by
    simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg (u₁ - u₂)
  have hab_nn := mul_nonneg (mul_nonneg ha hb) hdiff_nn
  have hlin := add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
  rw [hcomb, hid]; linarith

/-- If `M` is symmetric and `(-block22 M).PosDef`, then `quadSet M` is compact. -/
theorem isCompact_quadSet {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) : IsCompact (quadSet M) := by
  set A := -block22 M; set c := -(block22 M)⁻¹ *ᵥ block21 M
  set r : ℝ := max (schurComp M) 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let _ : Invertible A := h22.isUnit.invertible
  set Q : Matrix (Fin ℓ) (Fin ℓ) ℝ := r • A⁻¹
  have hQinv : Q⁻¹ = r⁻¹ • A := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
      Matrix.inv_mul_of_invertible]
  have hK := (Matrix.isCompact_quadraticEllipsoid (WithLp.toLp 2 c) (h22.inv.smul hr)).image
    (PiLp.continuous_ofLp 2 (fun _ : Fin ℓ ↦ ℝ))
  refine hK.of_isClosed_subset (isClosed_quadSet M) fun v hv ↦ ⟨WithLp.toLp 2 v, ?_, rfl⟩
  rw [mem_quadSet_iff_schurComp hSymm h22] at hv
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, hQinv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  calc r⁻¹ * ((WithLp.toLp 2 v - WithLp.toLp 2 c).ofLp ⬝ᵥ A *ᵥ
        (WithLp.toLp 2 v - WithLp.toLp 2 c).ofLp)
      = r⁻¹ * ((v - c) ⬝ᵥ A *ᵥ (v - c)) := rfl
    _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (hv.trans (le_max_left _ _)) (inv_nonneg.mpr hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'
/-- If `M` is symmetric and `(-block22 M).PosDef`, then `quadSet M` is bounded. -/
theorem isBounded_quadSet {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) : Bornology.IsBounded (quadSet M) :=
  (isCompact_quadSet hSymm h22).isBounded

/-- Bounded-noise matrix predicate: `P.IsSymm ∧ (-block22 P).PosDef ∧ 0 ≤ schurComp P`. -/
def IsNoiseMatrix (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) : Prop :=
  P.IsSymm ∧ (-block22 P).PosDef ∧ 0 ≤ schurComp P
/-- Definitional expansion of `IsNoiseMatrix`. -/
lemma isNoiseMatrix_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) :
    IsNoiseMatrix P = (P.IsSymm ∧ (-block22 P).PosDef ∧ 0 ≤ schurComp P) := by rfl
/-- Logical equivalence for `IsNoiseMatrix`. -/
@[simp, grind =] lemma isNoiseMatrix_iff {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} :
    IsNoiseMatrix P ↔ P.IsSymm ∧ (-block22 P).PosDef ∧ 0 ≤ schurComp P := by rfl

namespace IsNoiseMatrix
/-- Symmetry component of `IsNoiseMatrix`. -/
lemma isSymm {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) : P.IsSymm := hP.1
/-- Negative-definiteness of `block22 P` from `IsNoiseMatrix`. -/
lemma neg_block22_posDef {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) :
    (-block22 P).PosDef := hP.2.1
/-- Nonnegativity of `schurComp P` from `IsNoiseMatrix`. -/
lemma schurComp_nonneg {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) :
    0 ≤ schurComp P := hP.2.2
/-- Under `IsNoiseMatrix P`, `quadSet P` is nonempty. -/
theorem quadSet_nonempty {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) :
    (quadSet P).Nonempty :=
  (quadSet_nonempty_iff_schurComp_nonneg hP.isSymm hP.neg_block22_posDef).mpr hP.schurComp_nonneg
/-- Under `IsNoiseMatrix P`, `quadSet P` is convex. -/
theorem convex_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) :
    Convex ℝ (quadSet P) :=
  Papers.arxiv_2506_07622.convex_quadSet hP.isSymm hP.neg_block22_posDef
/-- Under `IsNoiseMatrix P`, `quadSet P` is closed. -/
theorem isClosed_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (_hP : IsNoiseMatrix P) :
    IsClosed (quadSet P) := Papers.arxiv_2506_07622.isClosed_quadSet P
/-- Under `IsNoiseMatrix P`, `quadSet P` is bounded. -/
theorem isBounded_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) :
    Bornology.IsBounded (quadSet P) :=
  Papers.arxiv_2506_07622.isBounded_quadSet hP.isSymm hP.neg_block22_posDef
/-- Under `IsNoiseMatrix P`, `quadSet P` is compact. -/
theorem isCompact_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) :
    IsCompact (quadSet P) :=
  Papers.arxiv_2506_07622.isCompact_quadSet hP.isSymm hP.neg_block22_posDef
end IsNoiseMatrix

/-- Bounded-energy noise matrix `diag(q, -I_T)` modeling disturbances `w` with `w ⬝ᵥ w ≤ q`. -/
def energyNoiseMatrix (T : ℕ) (q : ℝ) : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ q) 0 0 (-1)
/-- Definitional expansion of `energyNoiseMatrix`. -/
lemma energyNoiseMatrix_def (T : ℕ) (q : ℝ) :
    energyNoiseMatrix T q = Matrix.fromBlocks (Matrix.of fun _ _ ↦ q) 0 0 (-1) := by rfl
/-- Top-left block of `energyNoiseMatrix T q`. -/
@[simp, grind =] lemma block11_energyNoiseMatrix (T : ℕ) (q : ℝ) :
    block11 (energyNoiseMatrix T q) = q := by rfl
/-- Top-right block of `energyNoiseMatrix T q`. -/
@[simp, grind =] lemma block12_energyNoiseMatrix (T : ℕ) (q : ℝ) :
    block12 (energyNoiseMatrix T q) = 0 := by rfl
/-- Bottom-left block of `energyNoiseMatrix T q`. -/
@[simp, grind =] lemma block21_energyNoiseMatrix (T : ℕ) (q : ℝ) :
    block21 (energyNoiseMatrix T q) = 0 := by rfl
/-- Bottom-right block of `energyNoiseMatrix T q`. -/
@[simp, grind =] lemma block22_energyNoiseMatrix (T : ℕ) (q : ℝ) :
    block22 (energyNoiseMatrix T q) = -1 := by rfl
/-- Schur complement of `energyNoiseMatrix T q`. -/
@[simp, grind =] lemma schurComp_energyNoiseMatrix (T : ℕ) (q : ℝ) :
    schurComp (energyNoiseMatrix T q) = q := by simp [schurComp_def]
/-- `energyNoiseMatrix T q` satisfies `IsNoiseMatrix` if and only if `0 ≤ q`. -/
@[grind =] theorem isNoiseMatrix_energyNoiseMatrix_iff {q : ℝ} :
    IsNoiseMatrix (energyNoiseMatrix T q) ↔ 0 ≤ q := by
  rw [isNoiseMatrix_iff, isSymm_iff_blocks]; simp [Matrix.IsSymm, Matrix.PosDef.one]
/-- For `0 ≤ q`, `energyNoiseMatrix T q` is a valid bounded-noise model. -/
theorem isNoiseMatrix_energyNoiseMatrix {q : ℝ} (hq : 0 ≤ q) :
    IsNoiseMatrix (energyNoiseMatrix T q) := isNoiseMatrix_energyNoiseMatrix_iff.mpr hq
/-- Membership in `quadSet (energyNoiseMatrix T q)` is equivalent to `v ⬝ᵥ v ≤ q`. -/
@[grind =] theorem mem_quadSet_energyNoiseMatrix_iff {q : ℝ} {v : Fin T → ℝ} :
    v ∈ quadSet (energyNoiseMatrix T q) ↔ v ⬝ᵥ v ≤ q := by
  rw [mem_quadSet_iff, quadForm_eq_blocks]
  simp only [block11_energyNoiseMatrix, block12_energyNoiseMatrix, block21_energyNoiseMatrix,
    block22_energyNoiseMatrix, zero_dotProduct, dotProduct_zero, add_zero, Matrix.neg_mulVec,
    Matrix.one_mulVec, dotProduct_neg]
  constructor <;> intro h <;> linarith

end PartitionedQuadSet

/-! ### Set-Valued Regression, Excitation, Least-Squares Estimates, and Informativity -/

section SetValuedRegression
variable {n k T : ℕ}

/-- Set `Γ` of parameters `γ ∈ ℝ^k` consistent with measurements `(Y, Φ)` and noise `quadSet P`. -/
def consistentParams (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) : Set (Fin k → ℝ) := {γ | ∃ w ∈ quadSet P, Y = γ ᵥ* Φ + w}
/-- Definitional expansion of `consistentParams`. -/
lemma consistentParams_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) :
    consistentParams P Y Φ = {γ | ∃ w ∈ quadSet P, Y = γ ᵥ* Φ + w} := by rfl
/-- Parameter `γ` belongs to `consistentParams P Y Φ` iff `Y - γ ᵥ* Φ ∈ quadSet P`. -/
@[simp, grind =] theorem mem_consistentParams_iff {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} {γ : Fin k → ℝ} :
    γ ∈ consistentParams P Y Φ ↔ Y - γ ᵥ* Φ ∈ quadSet P := by
  refine ⟨?_, fun hw ↦ ⟨Y - γ ᵥ* Φ, hw, (add_sub_cancel _ _).symm⟩⟩
  rintro ⟨w, hw, rfl⟩; simpa using hw
/-- True-parameter consistency: `Y = γ_hat ᵥ* Φ + w` with `w ∈ quadSet P` implies
`γ_hat ∈ consistentParams P Y Φ`. -/
theorem trueParam_mem_consistentParams {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y w : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} {γ_hat : Fin k → ℝ}
    (hw : w ∈ quadSet P) (hY : Y = γ_hat ᵥ* Φ + w) : γ_hat ∈ consistentParams P Y Φ := ⟨w, hw, hY⟩

/-- Partitioned `(1 + k) × (1 + k)` regression matrix `N = [1, Y; 0, -Φ] * P * [1, Y; 0, -Φ]ᵀ`. -/
def regressionMatrix (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  let B : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin T) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ j ↦ Y j) 0 (-Φ)
  B * P * Bᵀ
/-- Definitional expansion of `regressionMatrix`. -/
lemma regressionMatrix_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) :
    regressionMatrix P Y Φ = (Matrix.fromBlocks 1 (Matrix.of fun _ j ↦ Y j) 0 (-Φ)) * P *
      (Matrix.fromBlocks 1 (Matrix.of fun _ j ↦ Y j) 0 (-Φ))ᵀ := by rfl
/-- Symmetry of `regressionMatrix P Y Φ` when `P` is symmetric. -/
theorem regressionMatrix_isSymm {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : P.IsSymm)
    (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ) : (regressionMatrix P Y Φ).IsSymm := by
  rw [regressionMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
/-- Bottom-right `k × k` block of `regressionMatrix P Y Φ`: `N₂₂ = Φ * P₂₂ * Φᵀ`. -/
@[simp, grind =] theorem block22_regressionMatrix (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ)
    (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ) :
    block22 (regressionMatrix P Y Φ) = Φ * block22 P * Φᵀ := by
  ext i j
  simp only [block22_apply, regressionMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.transpose_apply, Matrix.zero_apply, Matrix.neg_apply]
  simp [Finset.sum_mul, mul_assoc]

/-- Quadratic-form congruence identity relating `regressionMatrix P Y Φ` to `Y - γ ᵥ* Φ`. -/
theorem quadForm_regressionMatrix (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) (γ : Fin k → ℝ) :
    (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) γ) ⬝ᵥ
        (regressionMatrix P Y Φ) *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) γ) =
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Y - γ ᵥ* Φ)) ⬝ᵥ
        P *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Y - γ ᵥ* Φ)) := by
  rw [regressionMatrix_def]
  set B : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin T) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ j ↦ Y j) 0 (-Φ)
  set γ_ext : Unit ⊕ Fin k → ℝ := Sum.elim (fun _ : Unit ↦ (1 : ℝ)) γ
  have hB : Bᵀ *ᵥ γ_ext = Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Y - γ ᵥ* Φ) := by
    ext (⟨⟩ | j)
    · simp [B, γ_ext, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [B, γ_ext, Matrix.mulVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
        sub_eq_add_neg, mul_comm]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hB]
/-- Top-left `(1, 1)` block of `regressionMatrix P Y Φ`. -/
lemma block11_regressionMatrix (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) :
    block11 (regressionMatrix P Y Φ) =
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) Y) ⬝ᵥ P *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) Y) := by
  have h := quadForm_regressionMatrix P Y Φ 0
  rw [quadForm_eq_blocks, Matrix.zero_vecMul, sub_zero] at h
  simpa [dotProduct_zero, zero_dotProduct, Matrix.mulVec_zero] using h

/-- Set-valued regression identity `consistentParams P Y Φ = quadSet (regressionMatrix P Y Φ)`. -/
theorem consistentParams_eq_quadSet (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) :
    consistentParams P Y Φ = quadSet (regressionMatrix P Y Φ) := by
  ext γ; rw [mem_consistentParams_iff, mem_quadSet_iff, mem_quadSet_iff, quadForm_regressionMatrix]
/-- Nonnegativity of `schurComp (regressionMatrix P Y Φ)` under nonemptiness and excitation. -/
theorem schurComp_regressionMatrix_nonneg {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} (hP : P.IsSymm)
    (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) :
    0 ≤ schurComp (regressionMatrix P Y Φ) := by
  rw [consistentParams_eq_quadSet] at hne
  exact (quadSet_nonempty_iff_schurComp_nonneg (regressionMatrix_isSymm hP Y Φ) h22).mp hne
/-- Under symmetry, nonemptiness, and excitation, `regressionMatrix P Y Φ` is a noise matrix. -/
theorem isNoiseMatrix_regressionMatrix {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} (hP : P.IsSymm)
    (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) :
    IsNoiseMatrix (regressionMatrix P Y Φ) :=
  ⟨regressionMatrix_isSymm hP Y Φ, h22, schurComp_regressionMatrix_nonneg hP hne h22⟩
/-- The consistent parameter set `consistentParams P Y Φ` is closed. -/
theorem isClosed_consistentParams (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ)
    (Φ : Matrix (Fin k) (Fin T) ℝ) : IsClosed (consistentParams P Y Φ) := by
  rw [consistentParams_eq_quadSet]; exact isClosed_quadSet _

/-- Injectivity excitation criterion for `-block22 (regressionMatrix P Y Φ)`. -/
theorem neg_block22_regressionMatrix_posDef_iff_vecMul_injective
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (h22 : (-block22 P).PosDef)
    (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ) :
    (-block22 (regressionMatrix P Y Φ)).PosDef ↔ Function.Injective Φ.vecMul := by
  have hneg : -block22 (regressionMatrix P Y Φ) = Φ * (-block22 P) * Φᴴ := by
    rw [block22_regressionMatrix, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg,
      Matrix.neg_mul]
  rw [hneg]; exact h22.mul_mul_conjTranspose_same_iff_vecMul_injective Φ
/-- Full-row-rank excitation criterion `(-block22 (regressionMatrix P Y Φ)).PosDef ↔ Φ.rank = k`. -/
theorem neg_block22_regressionMatrix_posDef_iff_rank_eq
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (h22 : (-block22 P).PosDef)
    (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ) :
    (-block22 (regressionMatrix P Y Φ)).PosDef ↔ Φ.rank = k := by
  have hneg : -block22 (regressionMatrix P Y Φ) = Φ * (-block22 P) * Φᵀ := by
    rw [block22_regressionMatrix, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg, h22.mul_mul_transpose_same_iff_rank_eq_card Φ, Fintype.card_fin]
/-- Surjectivity excitation criterion for `Φ.mulVec`. -/
theorem neg_block22_regressionMatrix_posDef_iff_mulVec_surjective
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (h22 : (-block22 P).PosDef)
    (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ) :
    (-block22 (regressionMatrix P Y Φ)).PosDef ↔ Function.Surjective Φ.mulVec := by
  rw [neg_block22_regressionMatrix_posDef_iff_rank_eq h22,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

/-- Under `IsNoiseMatrix P` and `(consistentParams P Y Φ).Nonempty`, `consistentParams P Y Φ` is
bounded if and only if `(-block22 (regressionMatrix P Y Φ)).PosDef`. -/
theorem isBounded_consistentParams_iff_neg_block22_posDef
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty) :
    Bornology.IsBounded (consistentParams P Y Φ) ↔
      (-block22 (regressionMatrix P Y Φ)).PosDef := by
  refine ⟨fun hbdd ↦ ?_, fun h22 ↦ ?_⟩
  · rw [neg_block22_regressionMatrix_posDef_iff_vecMul_injective hP.neg_block22_posDef]
    intro γ₁ γ₂ hγ; by_contra hne_γ
    set u : Fin k → ℝ := γ₁ - γ₂
    obtain ⟨i, hui⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne_γ : u ≠ 0)
    have hu_ker : u ᵥ* Φ = 0 := by simp [u, Matrix.sub_vecMul, hγ]
    obtain ⟨γ₀, hγ₀⟩ := hne; rw [mem_consistentParams_iff] at hγ₀
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    set t : ℝ := (max R 0 + ‖γ₀‖ + 1) / |u i|
    have ht_mem : γ₀ + t • u ∈ consistentParams P Y Φ := by
      rw [mem_consistentParams_iff, Matrix.add_vecMul, Matrix.smul_vecMul, hu_ker, smul_zero,
        add_zero]; exact hγ₀
    have hcoord : |γ₀ i + t * u i| ≤ ‖γ₀ + t • u‖ := by
      simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        norm_le_pi_norm (γ₀ + t • u) i
    have hcoord_le : |γ₀ i + t * u i| ≤ R := hcoord.trans (hR _ ht_mem)
    have hγ₀_coord : |γ₀ i| ≤ ‖γ₀‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm γ₀ i
    have ht_prod : |t * u i| = max R 0 + ‖γ₀‖ + 1 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by positivity) (abs_nonneg _)),
        div_mul_cancel₀ _ (abs_ne_zero.mpr hui)]
    have htri : |t * u i| - |γ₀ i| ≤ |γ₀ i + t * u i| := by
      simpa only [abs_neg, sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (t * u i) (-γ₀ i)
    linarith [le_max_left R 0]
  · rw [consistentParams_eq_quadSet]
    exact isBounded_quadSet (regressionMatrix_isSymm hP.isSymm Y Φ) h22
/-- Under `IsNoiseMatrix P` and `(consistentParams P Y Φ).Nonempty`, `consistentParams P Y Φ` is
bounded iff `Φ.rank = k`. -/
theorem isBounded_consistentParams_iff_rank_eq
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty) :
    Bornology.IsBounded (consistentParams P Y Φ) ↔ Φ.rank = k :=
  (isBounded_consistentParams_iff_neg_block22_posDef hP hne).trans
    (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ)
/-- Under `IsNoiseMatrix P` and `(consistentParams P Y Φ).Nonempty`, `consistentParams P Y Φ` is
compact iff `(-block22 (regressionMatrix P Y Φ)).PosDef`. -/
theorem isCompact_consistentParams_iff_neg_block22_posDef
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty) :
    IsCompact (consistentParams P Y Φ) ↔ (-block22 (regressionMatrix P Y Φ)).PosDef := by
  refine ⟨fun hK ↦ (isBounded_consistentParams_iff_neg_block22_posDef hP hne).mp hK.isBounded,
    fun h22 ↦ ?_⟩
  rw [consistentParams_eq_quadSet]
  exact isCompact_quadSet (regressionMatrix_isSymm hP.isSymm Y Φ) h22
/-- Under `IsNoiseMatrix P` and `(consistentParams P Y Φ).Nonempty`, `consistentParams P Y Φ` is
compact iff `Φ.rank = k`. -/
theorem isCompact_consistentParams_iff_rank_eq
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hne : (consistentParams P Y Φ).Nonempty) :
    IsCompact (consistentParams P Y Φ) ↔ Φ.rank = k :=
  (isCompact_consistentParams_iff_neg_block22_posDef hP hne).trans
    (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ)

/-- Least-squares parameter estimate `γ^{lse} = -N₂₂⁻¹ N₂₁`. -/
def lseParam (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) : Fin k → ℝ := -(block22 N)⁻¹ *ᵥ block21 N
/-- Definitional expansion of `lseParam`. -/
lemma lseParam_def (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) :
    lseParam N = -(block22 N)⁻¹ *ᵥ block21 N := by rfl
/-- Least-squares function estimate `φ^{lse}(z; Γ) = (γ^{lse})ᵀ b(z)`. -/
def phiLSE (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  paramFun φ (lseParam N) z
/-- Definitional expansion of `phiLSE`. -/
lemma phiLSE_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    phiLSE φ N z = paramFun φ (lseParam N) z := by rfl
/-- For symmetric `N`, `phiLSE φ N z = -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ z)`. -/
theorem phiLSE_eq_neg_dotProduct (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (z : EuclideanSpace ℝ (Fin n)) :
    phiLSE φ N z = -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ z) := by
  have h12 : block12 N = block21 N := block12_eq_block21_of_isSymm hSymm
  have h22 : (block22 N).IsSymm := block22_isSymm_of_isSymm hSymm
  have hinv : ((block22 N)⁻¹)ᵀ = (block22 N)⁻¹ := by rw [Matrix.transpose_nonsing_inv, h22.eq]
  rw [phiLSE_def, paramFun_def, lseParam_def, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinv, h12, dotProduct_comm]

/-- At `lseParam N`, the quadratic form `[1; γ]ᵀ N [1; γ]` equals `schurComp N`. -/
theorem quadForm_lseParam {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) :
    (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (lseParam N)) ⬝ᵥ
      N *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (lseParam N)) = schurComp N := by
  rw [quadForm_eq_schurComp_sub hSymm h22, ← lseParam_def, sub_self, Matrix.mulVec_zero,
    dotProduct_zero, sub_zero]
/-- When `N.IsSymm`, `(-block22 N).PosDef`, and `0 ≤ schurComp N`, `lseParam N ∈ quadSet N`. -/
theorem lseParam_mem_quadSet {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hs : 0 ≤ schurComp N) :
    lseParam N ∈ quadSet N := by rwa [mem_quadSet_iff, quadForm_lseParam hSymm h22]
/-- When `N.IsSymm`, `(-block22 N).PosDef`, and `(quadSet N).Nonempty`, `lseParam N ∈ quadSet N`. -/
theorem lseParam_mem_quadSet_of_nonempty {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) :
    lseParam N ∈ quadSet N :=
  lseParam_mem_quadSet hSymm h22 ((quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne)
/-- Under `P.IsSymm`, `(consistentParams P Y Φ).Nonempty`, and
`(-block22 (regressionMatrix P Y Φ)).PosDef`, `lseParam (regressionMatrix P Y Φ)` belongs to
`consistentParams P Y Φ`. -/
theorem lseParam_mem_consistentParams {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} (hP : P.IsSymm)
    (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) :
    lseParam (regressionMatrix P Y Φ) ∈ consistentParams P Y Φ := by
  rw [consistentParams_eq_quadSet] at hne ⊢
  exact lseParam_mem_quadSet_of_nonempty (regressionMatrix_isSymm hP Y Φ) h22 hne
/-- `lseParam N` maximizes `[1; γ]ᵀ N [1; γ]` over all `γ : Fin k → ℝ`. -/
theorem quadForm_le_quadForm_lseParam {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (γ : Fin k → ℝ) :
    (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) γ) ⬝ᵥ N *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) γ) ≤
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (lseParam N)) ⬝ᵥ
        N *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (lseParam N)) := by
  rw [quadForm_lseParam hSymm h22, quadForm_eq_schurComp_sub hSymm h22]
  have hnn : 0 ≤ (γ - (-(block22 N)⁻¹ *ᵥ block21 N)) ⬝ᵥ (-block22 N) *ᵥ
      (γ - (-(block22 N)⁻¹ *ᵥ block21 N)) := by
    simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- If `schurComp N = 0`, then `quadSet N` collapses to `{lseParam N}`. -/
theorem quadSet_eq_singleton_lseParam_of_schurComp_eq_zero
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hs : schurComp N = 0) :
    quadSet N = {lseParam N} := by
  ext γ; rw [mem_quadSet_iff_schurComp hSymm h22, hs, ← lseParam_def, Set.mem_singleton_iff]
  refine ⟨fun hle ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos : 0 < (γ - lseParam N) ⬝ᵥ (-block22 N) *ᵥ (γ - lseParam N) := by
    simpa only [star_trivial] using h22.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith
/-- For `0 < k`, `quadSet N = {lseParam N}` if and only if `schurComp N = 0`. -/
theorem quadSet_eq_singleton_lseParam_iff_schurComp_eq_zero
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hk : 0 < k)
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) :
    quadSet N = {lseParam N} ↔ schurComp N = 0 := by
  refine ⟨fun hsing ↦ ?_, quadSet_eq_singleton_lseParam_of_schurComp_eq_zero hSymm h22⟩
  have hmem : lseParam N ∈ quadSet N := by rw [hsing]; exact Set.mem_singleton _
  have hs_nn : 0 ≤ schurComp N :=
    (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp ⟨lseParam N, hmem⟩
  by_contra hs_ne
  have hs_pos : 0 < schurComp N := lt_of_le_of_ne hs_nn (Ne.symm hs_ne)
  let i₀ : Fin k := ⟨0, hk⟩; let u : Fin k → ℝ := Pi.single i₀ 1
  have hu_ne : u ≠ 0 := fun h0 ↦ by simpa [u] using congrFun h0 i₀
  have hd_pos : 0 < u ⬝ᵥ (-block22 N) *ᵥ u := by
    simpa only [star_trivial] using h22.dotProduct_mulVec_pos hu_ne
  set t : ℝ := Real.sqrt (schurComp N / (u ⬝ᵥ (-block22 N) *ᵥ u))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hs_pos hd_pos)
  have hmem' : lseParam N + t • u ∈ quadSet N := by
    rw [mem_quadSet_iff_schurComp hSymm h22, ← lseParam_def, add_sub_cancel_left,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, Real.sq_sqrt (div_nonneg hs_nn hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
  rw [hsing, Set.mem_singleton_iff] at hmem'
  have hi₀ := congrFun (add_eq_left.mp hmem') i₀
  simp [u, ht_pos.ne'] at hi₀

/-- Data-informativity predicate for `δ`-suboptimization on `S`. -/
def IsInformativeForSubopt (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : Prop :=
  ∃ z ∈ S, ∀ γ ∈ consistentParams P Y Φ, paramFun φ γ z ≤ δ
/-- Definitional expansion of `IsInformativeForSubopt`. -/
lemma isInformativeForSubopt_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (Y : Fin T → ℝ) (Φ : Matrix (Fin k) (Fin T) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    IsInformativeForSubopt φ P Y Φ S δ =
      (∃ z ∈ S, ∀ γ ∈ consistentParams P Y Φ, paramFun φ γ z ≤ δ) := by rfl
/-- Logical equivalence for `IsInformativeForSubopt`. -/
@[simp, grind =] lemma isInformativeForSubopt_iff {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ} :
    IsInformativeForSubopt φ P Y Φ S δ ↔
      ∃ z ∈ S, ∀ γ ∈ consistentParams P Y Φ, paramFun φ γ z ≤ δ := by rfl
/-- Soundness of `IsInformativeForSubopt` for any true parameter `γ_hat` generating `(Y, Φ)`. -/
theorem IsInformativeForSubopt.exists_trueParam_le
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {Y w : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {γ_hat : Fin k → ℝ} (hinfo : IsInformativeForSubopt φ P Y Φ S δ)
    (hw : w ∈ quadSet P) (hY : Y = γ_hat ᵥ* Φ + w) :
    ∃ z ∈ S, paramFun φ γ_hat z ≤ δ := by
  obtain ⟨z, hz, hall⟩ := hinfo; exact ⟨z, hz, hall γ_hat (trueParam_mem_consistentParams hw hY)⟩

end SetValuedRegression

/-! ### Worst-Case Bounds, Closed-Form Expressions, Gradients, and Weighted Uncertainty -/

section BoundsGradientUncertainty
variable {n k T : ℕ}

/-- Pointwise worst-case upper bound `φ⁺(z; Γ) = sup_{γ ∈ Γ} φ^γ(z)`. -/
def phiUpper (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Set (Fin k → ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := sSup ((fun γ ↦ paramFun φ γ z) '' Γ)
/-- Definitional expansion of `phiUpper`. -/
lemma phiUpper_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Set (Fin k → ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : phiUpper φ Γ z = sSup ((fun γ ↦ paramFun φ γ z) '' Γ) := by rfl
/-- Pointwise worst-case lower bound `φ⁻(z; Γ) = inf_{γ ∈ Γ} φ^γ(z)`. -/
def phiLower (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Set (Fin k → ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := sInf ((fun γ ↦ paramFun φ γ z) '' Γ)
/-- Definitional expansion of `phiLower`. -/
lemma phiLower_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Set (Fin k → ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : phiLower φ Γ z = sInf ((fun γ ↦ paramFun φ γ z) '' Γ) := by rfl

private lemma abs_paramFun_le_norm_mul_sum (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : Fin k → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    |paramFun φ γ z| ≤ ‖γ‖ * ∑ i : Fin k, |φ i z| := by
  rw [paramFun_eq_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm γ i) (abs_nonneg _)

/-- On bounded `Γ`, `(fun γ ↦ paramFun φ γ z) '' Γ` is bounded above. -/
theorem bddAbove_image_paramFun (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (z : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun γ ↦ paramFun φ γ z) '' Γ) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΓ
  refine ⟨max R 0 * ∑ i : Fin k, |φ i z|, ?_⟩; rintro _ ⟨γ, hγ, rfl⟩
  exact (le_abs_self _).trans <| (abs_paramFun_le_norm_mul_sum φ γ z).trans <|
    mul_le_mul_of_nonneg_right ((hR γ hγ).trans (le_max_left R 0))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- On bounded `Γ`, `(fun γ ↦ paramFun φ γ z) '' Γ` is bounded below. -/
theorem bddBelow_image_paramFun (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (z : EuclideanSpace ℝ (Fin n)) :
    BddBelow ((fun γ ↦ paramFun φ γ z) '' Γ) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΓ
  refine ⟨-(max R 0 * ∑ i : Fin k, |φ i z|), ?_⟩; rintro _ ⟨γ, hγ, rfl⟩
  exact neg_le_of_abs_le <| (abs_paramFun_le_norm_mul_sum φ γ z).trans <|
    mul_le_mul_of_nonneg_right ((hR γ hγ).trans (le_max_left R 0))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- For bounded `Γ` and `γ ∈ Γ`, `paramFun φ γ z ≤ phiUpper φ Γ z`. -/
theorem paramFun_le_phiUpper (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) {γ : Fin k → ℝ} (hγ : γ ∈ Γ)
    (z : EuclideanSpace ℝ (Fin n)) : paramFun φ γ z ≤ phiUpper φ Γ z :=
  le_csSup (bddAbove_image_paramFun φ hΓ z) ⟨γ, hγ, rfl⟩
/-- For bounded `Γ` and `γ ∈ Γ`, `phiLower φ Γ z ≤ paramFun φ γ z`. -/
theorem phiLower_le_paramFun (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) {γ : Fin k → ℝ} (hγ : γ ∈ Γ)
    (z : EuclideanSpace ℝ (Fin n)) : phiLower φ Γ z ≤ paramFun φ γ z :=
  csInf_le (bddBelow_image_paramFun φ hΓ z) ⟨γ, hγ, rfl⟩
/-- For nonempty bounded `Γ`, `phiLower φ Γ z ≤ phiUpper φ Γ z`. -/
theorem phiLower_le_phiUpper (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (hne : Γ.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) : phiLower φ Γ z ≤ phiUpper φ Γ z := by
  obtain ⟨γ, hγ⟩ := hne
  exact (phiLower_le_paramFun φ hΓ hγ z).trans (paramFun_le_phiUpper φ hΓ hγ z)
/-- Verification equivalence: for nonempty bounded `Γ`, `phiUpper φ Γ z ≤ δ` iff
`∀ γ ∈ Γ, paramFun φ γ z ≤ δ`. -/
theorem phiUpper_le_iff (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (hne : Γ.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) {δ : ℝ} :
    phiUpper φ Γ z ≤ δ ↔ ∀ γ ∈ Γ, paramFun φ γ z ≤ δ := by
  rw [phiUpper_def, csSup_le_iff (bddAbove_image_paramFun φ hΓ z) (hne.image _), forall_mem_image]
/-- Dual lower-bound equivalence: for nonempty bounded `Γ`, `δ ≤ phiLower φ Γ z` iff
`∀ γ ∈ Γ, δ ≤ paramFun φ γ z`. -/
theorem le_phiLower_iff (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (hne : Γ.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) {δ : ℝ} :
    δ ≤ phiLower φ Γ z ↔ ∀ γ ∈ Γ, δ ≤ paramFun φ γ z := by
  rw [phiLower_def, le_csInf_iff (bddBelow_image_paramFun φ hΓ z) (hne.image _), forall_mem_image]
/-- Equivalence between `IsInformativeForSubopt` and
`∃ z ∈ S, phiUpper φ (consistentParams P Y Φ) z ≤ δ` on nonempty bounded `consistentParams`. -/
theorem isInformativeForSubopt_iff_exists_phiUpper_le
    (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hbdd : Bornology.IsBounded (consistentParams P Y Φ))
    (hne : (consistentParams P Y Φ).Nonempty)
    (S : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    IsInformativeForSubopt φ P Y Φ S δ ↔
      ∃ z ∈ S, phiUpper φ (consistentParams P Y Φ) z ≤ δ := by
  simp_rw [isInformativeForSubopt_iff, phiUpper_le_iff φ hbdd hne]

/-- Attainment of `phiUpper` on any nonempty compact parameter set `Γ`. -/
theorem isGreatest_phiUpper (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun γ ↦ paramFun φ γ z) '' Γ) (phiUpper φ Γ z) := by
  have hK := hΓ.image (continuous_paramFun_left φ z)
  exact ⟨hK.sSup_mem (hne.image _), mem_upperBounds.mpr fun _ hx ↦ le_csSup hK.bddAbove hx⟩
/-- Attainment of `phiLower` on any nonempty compact parameter set `Γ`. -/
theorem isLeast_phiLower (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    IsLeast ((fun γ ↦ paramFun φ γ z) '' Γ) (phiLower φ Γ z) := by
  have hK := hΓ.image (continuous_paramFun_left φ z)
  exact ⟨hK.sInf_mem (hne.image _), mem_lowerBounds.mpr fun _ hx ↦ csInf_le hK.bddBelow hx⟩
/-- On any nonempty compact set `Γ`, some parameter `γ ∈ Γ` attains `phiUpper φ Γ z`. -/
theorem exists_mem_eq_phiUpper (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ γ ∈ Γ, paramFun φ γ z = phiUpper φ Γ z := (isGreatest_phiUpper φ hΓ hne z).1
/-- On any nonempty compact set `Γ`, some parameter `γ ∈ Γ` attains `phiLower φ Γ z`. -/
theorem exists_mem_eq_phiLower (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    ∃ γ ∈ Γ, paramFun φ γ z = phiLower φ Γ z := (isLeast_phiLower φ hΓ hne z).1
/-- Set inclusion monotonicity of `phiUpper` for `Γ₁ ⊆ Γ₂`. -/
theorem phiUpper_mono (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ₁ Γ₂ : Set (Fin k → ℝ)} (hsub : Γ₁ ⊆ Γ₂) (hne : Γ₁.Nonempty)
    (hbdd : Bornology.IsBounded Γ₂) (z : EuclideanSpace ℝ (Fin n)) :
    phiUpper φ Γ₁ z ≤ phiUpper φ Γ₂ z :=
  csSup_le_csSup (bddAbove_image_paramFun φ hbdd z) (hne.image _) (image_mono hsub)
/-- Set inclusion antitonicity of `phiLower` for `Γ₁ ⊆ Γ₂`. -/
theorem phiLower_anti (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ₁ Γ₂ : Set (Fin k → ℝ)} (hsub : Γ₁ ⊆ Γ₂) (hne : Γ₁.Nonempty)
    (hbdd : Bornology.IsBounded Γ₂) (z : EuclideanSpace ℝ (Fin n)) :
    phiLower φ Γ₂ z ≤ phiLower φ Γ₁ z :=
  csInf_le_csInf (bddBelow_image_paramFun φ hbdd z) (hne.image _) (image_mono hsub)

/-- Continuity of `phiUpper φ Γ` when each `φ i` is continuous and `Γ` is nonempty and bounded. -/
theorem continuous_phiUpper {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ)
    (hne : Γ.Nonempty) : Continuous (phiUpper φ Γ) := by
  rw [continuous_iff_continuousAt]; intro z₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΓ
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hsum_cont : Continuous (fun z ↦ ∑ i : Fin k, |φ i z - φ i z₀|) := by fun_prop
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hsum_cont.continuousAt (ε / (2 * M))
    (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩; intro z hz
  have hsum_lt : (∑ i : Fin k, |φ i z - φ i z₀|) < ε / (2 * M) := by
    have hdist := hδ hz
    rwa [Real.dist_eq, show (∑ i : Fin k, |φ i z₀ - φ i z₀|) = 0 by simp, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hdist
  have hdiff_le : ∀ γ ∈ Γ, |paramFun φ γ z - paramFun φ γ z₀| ≤ ε / 2 := fun γ hγ ↦ by
    have hsub_eq : paramFun φ γ z - paramFun φ γ z₀ =
        paramFun (fun i y ↦ φ i y - φ i z₀) γ z := by
      simp [paramFun_eq_sum, ← Finset.sum_sub_distrib, mul_sub]
    have hnorm : ‖γ‖ ≤ M := (hR γ hγ).trans ((le_max_left R 0).trans (by linarith))
    calc |paramFun φ γ z - paramFun φ γ z₀|
        ≤ ‖γ‖ * ∑ i : Fin k, |φ i z - φ i z₀| := by
          rw [hsub_eq]; exact abs_paramFun_le_norm_mul_sum _ γ z
      _ ≤ M * (ε / (2 * M)) :=
          mul_le_mul hnorm hsum_lt.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hM_pos.le
      _ = ε / 2 := by field_simp
  have hle₁ : phiUpper φ Γ z ≤ phiUpper φ Γ z₀ + ε / 2 := (phiUpper_le_iff φ hΓ hne z).mpr
    fun γ hγ ↦ by linarith [(abs_le.mp (hdiff_le γ hγ)).2, paramFun_le_phiUpper φ hΓ hγ z₀]
  have hle₂ : phiUpper φ Γ z₀ ≤ phiUpper φ Γ z + ε / 2 := (phiUpper_le_iff φ hΓ hne z₀).mpr
    fun γ hγ ↦ by linarith [(abs_le.mp (hdiff_le γ hγ)).1, paramFun_le_phiUpper φ hΓ hγ z]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Duality identity `phiLower φ Γ z = -phiUpper (-φ) Γ z` on bounded nonempty `Γ`. -/
lemma phiLower_eq_neg_phiUpper_neg (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (hne : Γ.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) : phiLower φ Γ z = -phiUpper (-φ) Γ z := by
  have hneg_param : ∀ γ, paramFun (-φ) γ z = -paramFun φ γ z := fun γ ↦ by
    simp [paramFun_eq_sum, Finset.sum_neg_distrib]
  apply le_antisymm
  · rw [le_neg, phiUpper_le_iff _ hΓ hne]
    intro γ hγ; rw [hneg_param]; linarith [phiLower_le_paramFun φ hΓ hγ z]
  · rw [neg_le_iff_add_nonneg, ← sub_neg_eq_add, sub_nonneg, le_phiLower_iff φ hΓ hne]
    intro γ hγ; have h := paramFun_le_phiUpper (-φ) hΓ hγ z; rw [hneg_param] at h; linarith
/-- Continuity of `phiLower φ Γ` when each `φ i` is continuous and `Γ` is nonempty and bounded. -/
theorem continuous_phiLower {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ)
    (hne : Γ.Nonempty) : Continuous (phiLower φ Γ) := by
  have heq : phiLower φ Γ = fun z ↦ -phiUpper (-φ) Γ z :=
    funext fun z ↦ phiLower_eq_neg_phiUpper_neg φ hΓ hne z
  rw [heq]; exact (continuous_phiUpper (fun i ↦ (hφ i).neg) hΓ hne).neg

private lemma sq_dotProduct_le_posDef_mul_inv {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) (u b : Fin k → ℝ) :
    (u ⬝ᵥ b) ^ 2 ≤ (u ⬝ᵥ A *ᵥ u) * (b ⬝ᵥ A⁻¹ *ᵥ b) := by
  by_cases hb : b = 0
  · simp [hb]
  · let _ : Invertible A := hA.isUnit.invertible
    have hAsymm : A.IsSymm := hA.isHermitian
    set d : ℝ := b ⬝ᵥ A⁻¹ *ᵥ b
    have hd_pos : 0 < d := by simpa only [d, star_trivial] using hA.inv.dotProduct_mulVec_pos hb
    set t : ℝ := (u ⬝ᵥ b) / d; set w : Fin k → ℝ := u - t • (A⁻¹ *ᵥ b)
    have hw_nn : 0 ≤ w ⬝ᵥ A *ᵥ w := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
    have hAw : A *ᵥ w = A *ᵥ u - t • b := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hcross : (A⁻¹ *ᵥ b) ⬝ᵥ A *ᵥ u = u ⬝ᵥ b := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm.eq, Matrix.mulVec_mulVec,
        Matrix.mul_inv_of_invertible, Matrix.one_mulVec, dotProduct_comm]
    have hw_expand : w ⬝ᵥ A *ᵥ w = u ⬝ᵥ A *ᵥ u - 2 * t * (u ⬝ᵥ b) + t ^ 2 * d := by
      rw [hAw]
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hcross, show (A⁻¹ *ᵥ b) ⬝ᵥ b = d from dotProduct_comm _ _]; ring
    rw [hw_expand] at hw_nn
    have hmul := mul_nonneg hw_nn hd_pos.le
    have htd : t * d = u ⬝ᵥ b := div_mul_cancel₀ _ hd_pos.ne'
    have ht2d : t ^ 2 * d * d = (u ⬝ᵥ b) ^ 2 := by
      rw [show t ^ 2 * d * d = (t * d) ^ 2 by ring, htd]
    nlinarith

/-- Closed-form expression for `phiUpper φ (quadSet N) z` over any nonempty quadratic set
`quadSet N` with symmetric `N` and `(-block22 N).PosDef`. -/
theorem phiUpper_quadSet (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    phiUpper φ (quadSet N) z =
      -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ z) +
        Real.sqrt (schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)) := by
  set A := -block22 N; set b := basisVec φ z; set c := lseParam N; set s := schurComp N
  have hs : 0 ≤ s := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne
  have hAinv : (-(block22 N)⁻¹) = A⁻¹ := (inv_neg_block22 h22).symm
  have hc_dot : c ⬝ᵥ b = -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ b) := phiLSE_eq_neg_dotProduct φ hSymm z
  rw [← hc_dot, hAinv]
  set d := b ⬝ᵥ A⁻¹ *ᵥ b
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · by_cases hb : b = 0
    · refine ⟨c, lseParam_mem_quadSet hSymm h22 hs, ?_⟩
      dsimp only; rw [paramFun_def]; simp [b, d, hb]
    · let _ : Invertible A := h22.isUnit.invertible
      have hd_pos : 0 < d := by simpa only [d, star_trivial] using h22.inv.dotProduct_mulVec_pos hb
      set α : ℝ := Real.sqrt (s / d)
      refine ⟨c + α • (A⁻¹ *ᵥ b), ?_, ?_⟩
      · rw [mem_quadSet_iff_schurComp hSymm h22, ← lseParam_def, add_sub_cancel_left,
          Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec,
          dotProduct_comm _ b, ← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hs hd_pos.le),
          div_mul_cancel₀ _ hd_pos.ne']
      · have hαd : α * d = Real.sqrt (s * d) := by
          calc α * d = Real.sqrt (s / d) * Real.sqrt (d ^ 2) := by rw [Real.sqrt_sq hd_pos.le]
            _ = Real.sqrt (s / d * d ^ 2) := (Real.sqrt_mul (div_nonneg hs hd_pos.le) _).symm
            _ = Real.sqrt (s * d) := by congr 1; field_simp
        have hbd : (A⁻¹ *ᵥ b) ⬝ᵥ b = d := dotProduct_comm _ _
        dsimp only
        rw [paramFun_def, show basisVec φ z = b from rfl, add_dotProduct, smul_dotProduct,
          smul_eq_mul, hbd, hαd]
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [mem_quadSet_iff_schurComp hSymm h22, ← lseParam_def] at hγ
    have hd_nn : 0 ≤ d := by
      simpa only [d, star_trivial] using h22.inv.posSemidef.dotProduct_mulVec_nonneg b
    have hcs : ((γ - c) ⬝ᵥ b) ^ 2 ≤ s * d :=
      (sq_dotProduct_le_posDef_mul_inv h22 (γ - c) b).trans (mul_le_mul_of_nonneg_right hγ hd_nn)
    have hub : (γ - c) ⬝ᵥ b ≤ Real.sqrt (s * d) :=
      (le_abs_self _).trans <| (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hcs)
    have hdecomp : paramFun φ γ z = c ⬝ᵥ b + (γ - c) ⬝ᵥ b := by
      rw [paramFun_def, show basisVec φ z = b from rfl, sub_dotProduct]; ring
    linarith

/-- Closed-form expression for `phiLower φ (quadSet N) z` over any nonempty quadratic set
`quadSet N` with symmetric `N` and `(-block22 N).PosDef`. -/
theorem phiLower_quadSet (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    phiLower φ (quadSet N) z =
      -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ z) -
        Real.sqrt (schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)) := by
  have hb : basisVec (-φ) z = -basisVec φ z := by rfl
  rw [phiLower_eq_neg_phiUpper_neg φ (isBounded_quadSet hSymm h22) hne z,
    phiUpper_quadSet (-φ) hSymm h22 hne z, hb, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, Matrix.mulVec_neg, dotProduct_neg, neg_neg]; ring
/-- Closed-form expression for `phiUpper` over `consistentParams P Y Φ`. -/
theorem phiUpper_consistentParams (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    let N := regressionMatrix P Y Φ
    phiUpper φ (consistentParams P Y Φ) z =
      -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ z) +
        Real.sqrt (schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)) := by
  intro N; rw [consistentParams_eq_quadSet] at hne ⊢
  exact phiUpper_quadSet φ (regressionMatrix_isSymm hP Y Φ) h22 hne z
/-- Closed-form expression for `phiLower` over `consistentParams P Y Φ`. -/
theorem phiLower_consistentParams (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    let N := regressionMatrix P Y Φ
    phiLower φ (consistentParams P Y Φ) z =
      -(block12 N ⬝ᵥ (block22 N)⁻¹ *ᵥ basisVec φ z) -
        Real.sqrt (schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)) := by
  intro N; rw [consistentParams_eq_quadSet] at hne ⊢
  exact phiLower_quadSet φ (regressionMatrix_isSymm hP Y Φ) h22 hne z

/-- Coefficient vector `-N₂₂⁻¹ N₂₁ + (√(N | N₂₂) / √(bᵀ (-N₂₂⁻¹) b)) • ((-N₂₂⁻¹) b)` for `∇φ⁺`. -/
def coeffUpper (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (b : Fin k → ℝ) : Fin k → ℝ :=
  -((block22 N)⁻¹ *ᵥ block21 N) +
    (Real.sqrt (schurComp N) / Real.sqrt (b ⬝ᵥ (-(block22 N)⁻¹) *ᵥ b)) • ((-(block22 N)⁻¹) *ᵥ b)
/-- Definitional expansion of `coeffUpper`. -/
lemma coeffUpper_def (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (b : Fin k → ℝ) :
    coeffUpper N b = -((block22 N)⁻¹ *ᵥ block21 N) +
      (Real.sqrt (schurComp N) / Real.sqrt (b ⬝ᵥ (-(block22 N)⁻¹) *ᵥ b)) •
        ((-(block22 N)⁻¹) *ᵥ b) := by rfl
/-- Coordinate evaluation of `coeffUpper`. -/
@[simp, grind =] lemma coeffUpper_apply (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (b : Fin k → ℝ) (i : Fin k) :
    coeffUpper N b i = -((block22 N)⁻¹ *ᵥ block21 N) i +
      (Real.sqrt (schurComp N) / Real.sqrt (b ⬝ᵥ (-(block22 N)⁻¹) *ᵥ b)) *
        ((-(block22 N)⁻¹) *ᵥ b) i := by rfl
/-- Coefficient vector `-N₂₂⁻¹ N₂₁ - (√(N | N₂₂) / √(bᵀ (-N₂₂⁻¹) b)) • ((-N₂₂⁻¹) b)` for `∇φ⁻`. -/
def coeffLower (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (b : Fin k → ℝ) : Fin k → ℝ :=
  -((block22 N)⁻¹ *ᵥ block21 N) -
    (Real.sqrt (schurComp N) / Real.sqrt (b ⬝ᵥ (-(block22 N)⁻¹) *ᵥ b)) • ((-(block22 N)⁻¹) *ᵥ b)
/-- Definitional expansion of `coeffLower`. -/
lemma coeffLower_def (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (b : Fin k → ℝ) :
    coeffLower N b = -((block22 N)⁻¹ *ᵥ block21 N) -
      (Real.sqrt (schurComp N) / Real.sqrt (b ⬝ᵥ (-(block22 N)⁻¹) *ᵥ b)) •
        ((-(block22 N)⁻¹) *ᵥ b) := by rfl
/-- Coordinate evaluation of `coeffLower`. -/
@[simp, grind =] lemma coeffLower_apply (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (b : Fin k → ℝ) (i : Fin k) :
    coeffLower N b i = -((block22 N)⁻¹ *ᵥ block21 N) i -
      (Real.sqrt (schurComp N) / Real.sqrt (b ⬝ᵥ (-(block22 N)⁻¹) *ᵥ b)) *
        ((-(block22 N)⁻¹) *ᵥ b) i := by rfl

section GradientHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_add {f g : E → ℝ} {f' g' z : E}
    (hf : HasGradientAt f f' z) (hg : HasGradientAt g g' z) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt
private lemma hasGradientAt_neg {f : E → ℝ} {f' z : E} (hf : HasGradientAt f f' z) :
    HasGradientAt (fun y ↦ -f y) (-f') z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]; exact hf.hasFDerivAt.neg
private lemma hasGradientAt_const_mul {f : E → ℝ} {f' z : E} (c : ℝ) (hf : HasGradientAt f f' z) :
    HasGradientAt (fun y ↦ c * f y) (c • f') z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_smul c
private lemma hasGradientAt_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {z : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) z) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact (HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Finset.sum_apply y s f).symm)
private lemma hasGradientAt_mul {f g : E → ℝ} {f' g' z : E}
    (hf : HasGradientAt f f' z) (hg : HasGradientAt g g' z) :
    HasGradientAt (fun y ↦ f y * g y) (f z • g' + g z • f') z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact hf.hasFDerivAt.mul hg.hasFDerivAt
end GradientHelpers

private lemma hasGradientAt_quadBasis {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.IsSymm) {z : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i, DifferentiableAt ℝ (φ i) z) :
    HasGradientAt (fun y ↦ basisVec φ y ⬝ᵥ Q *ᵥ basisVec φ y)
      ((2 : ℝ) • ∑ i : Fin k, (Q *ᵥ basisVec φ z) i • ∇ (φ i) z) z := by
  have hexp : (fun y ↦ basisVec φ y ⬝ᵥ Q *ᵥ basisVec φ y) =
      fun y ↦ ∑ i : Fin k, ∑ j : Fin k, Q i j * (φ i y * φ j y) := by
    ext y; simp only [dotProduct, Matrix.mulVec, basisVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  have hsum := hasGradientAt_sum Finset.univ fun i _ ↦
    hasGradientAt_sum Finset.univ fun j _ ↦
      hasGradientAt_const_mul (Q i j)
        (hasGradientAt_mul (hdiff i).hasGradientAt (hdiff j).hasGradientAt)
  convert hsum using 1
  have h1 : (∑ i : Fin k, ∑ j : Fin k, Q i j • (φ i z • ∇ (φ j) z + φ j z • ∇ (φ i) z)) =
      (∑ i : Fin k, ∑ j : Fin k, (Q i j * φ i z) • ∇ (φ j) z) +
        (∑ i : Fin k, ∑ j : Fin k, (Q i j * φ j z) • ∇ (φ i) z) := by
    simp only [smul_add, smul_smul, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin k, ∑ j : Fin k, (Q i j * φ i z) • ∇ (φ j) z) =
      ∑ i : Fin k, ((Q *ᵥ basisVec φ z) i) • ∇ (φ i) z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1
    simp only [Matrix.mulVec, dotProduct, basisVec_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [show Q j i = Q i j from congr_fun₂ hQ i j]
  have h3 : (∑ i : Fin k, ∑ j : Fin k, (Q i j * φ j z) • ∇ (φ i) z) =
      ∑ i : Fin k, ((Q *ᵥ basisVec φ z) i) • ∇ (φ i) z :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_smul]; rfl
  rw [h1, h2, h3, two_smul]

/-- Pointwise `HasGradientAt` formula for `phiUpper φ (quadSet N)` at `z` when each `φ i` is
differentiable at `z` and `basisVec φ z ≠ 0`. -/
theorem hasGradientAt_phiUpper_quadSet {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty)
    {z : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ i, DifferentiableAt ℝ (φ i) z)
    (hb : basisVec φ z ≠ 0) :
    HasGradientAt (phiUpper φ (quadSet N))
      (∑ i : Fin k, coeffUpper N (basisVec φ z) i • ∇ (φ i) z) z := by
  have hs : 0 ≤ schurComp N := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne
  set Q : Matrix (Fin k) (Fin k) ℝ := -(block22 N)⁻¹
  have hQpos : Q.PosDef := by
    rw [show Q = (-block22 N)⁻¹ from (inv_neg_block22 h22).symm]; exact h22.inv
  have hQsymm : Q.IsSymm := hQpos.isHermitian
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ basisVec φ y ⬝ᵥ Q *ᵥ basisVec φ y
  have hq_pos : 0 < q z := by simpa only [q, star_trivial] using hQpos.dotProduct_mulVec_pos hb
  have hfun_eq : phiUpper φ (quadSet N) = fun y ↦
      (∑ i : Fin k, lseParam N i * φ i y) + Real.sqrt (schurComp N) * Real.sqrt (q y) := by
    ext y
    rw [phiUpper_quadSet φ hSymm h22 hne y, ← phiLSE_eq_neg_dotProduct φ hSymm y,
      phiLSE_def, paramFun_eq_sum, Real.sqrt_mul hs]
  rw [hfun_eq]
  have hlin := hasGradientAt_sum Finset.univ fun i _ ↦
    hasGradientAt_const_mul (lseParam N i) (hdiff i).hasGradientAt
  have hsqrt : HasGradientAt (fun y ↦ Real.sqrt (schurComp N) * Real.sqrt (q y))
      ((Real.sqrt (schurComp N) / Real.sqrt (q z)) •
        ∑ i : Fin k, (Q *ᵥ basisVec φ z) i • ∇ (φ i) z) z := by
    have hcomp := (Real.hasDerivAt_sqrt hq_pos.ne').comp_hasGradientAt
      (hasGradientAt_quadBasis hQsymm hdiff)
    have hmul : HasGradientAt (fun y ↦ Real.sqrt (schurComp N) * Real.sqrt (q y))
        (Real.sqrt (schurComp N) • (1 / (2 * Real.sqrt (q z))) •
          (2 : ℝ) • ∑ i : Fin k, (Q *ᵥ basisVec φ z) i • ∇ (φ i) z) z :=
      hasGradientAt_const_mul (Real.sqrt (schurComp N)) hcomp
    convert hmul using 1
    rw [smul_smul, smul_smul]; congr 1
    have hrz : Real.sqrt (q z) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp
  convert hasGradientAt_add hlin hsqrt using 1
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlse : lseParam N i = -((block22 N)⁻¹ *ᵥ block21 N) i := by
    rw [lseParam_def, Matrix.neg_mulVec, Pi.neg_apply]
  rw [coeffUpper_apply, hlse, smul_smul, add_smul]

/-- Pointwise `HasGradientAt` formula for `phiLower φ (quadSet N)` at `z` when each `φ i` is
differentiable at `z` and `basisVec φ z ≠ 0`. -/
theorem hasGradientAt_phiLower_quadSet {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty)
    {z : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ i, DifferentiableAt ℝ (φ i) z)
    (hb : basisVec φ z ≠ 0) :
    HasGradientAt (phiLower φ (quadSet N))
      (∑ i : Fin k, coeffLower N (basisVec φ z) i • ∇ (φ i) z) z := by
  have heq : phiLower φ (quadSet N) = fun y ↦ -phiUpper (-φ) (quadSet N) y :=
    funext fun y ↦ phiLower_eq_neg_phiUpper_neg φ (isBounded_quadSet hSymm h22) hne y
  have hb' : basisVec (-φ) z ≠ 0 := neg_ne_zero.mpr hb
  have hup := hasGradientAt_neg <|
    hasGradientAt_phiUpper_quadSet hSymm h22 hne (fun i ↦ (hdiff i).neg) hb'
  rw [heq]; convert hup using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgn : ∇ (-φ i) z = -∇ (φ i) z := TauCeti.gradient_neg
  have hbn : basisVec (fun j ↦ -φ j) z = -basisVec φ z := by rfl
  rw [hgn, smul_neg, neg_neg, hbn, coeffUpper_apply, coeffLower_apply, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg, Pi.neg_apply, mul_neg, sub_eq_add_neg]

/-- Gradient formula for `phiUpper φ (quadSet N)` at `z`. -/
theorem gradient_phiUpper_quadSet {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty)
    {z : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ i, DifferentiableAt ℝ (φ i) z)
    (hb : basisVec φ z ≠ 0) :
    ∇ (phiUpper φ (quadSet N)) z = ∑ i : Fin k, coeffUpper N (basisVec φ z) i • ∇ (φ i) z :=
  (hasGradientAt_phiUpper_quadSet hSymm h22 hne hdiff hb).gradient
/-- Gradient formula for `phiLower φ (quadSet N)` at `z`. -/
theorem gradient_phiLower_quadSet {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty)
    {z : EuclideanSpace ℝ (Fin n)} (hdiff : ∀ i, DifferentiableAt ℝ (φ i) z)
    (hb : basisVec φ z ≠ 0) :
    ∇ (phiLower φ (quadSet N)) z = ∑ i : Fin k, coeffLower N (basisVec φ z) i • ∇ (φ i) z :=
  (hasGradientAt_phiLower_quadSet hSymm h22 hne hdiff hb).gradient
/-- Data-driven gradient formula for `phiUpper φ (consistentParams P Y Φ)` on `S`. -/
theorem gradient_phiUpper_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hP : P.IsSymm)
    (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef)
    (hdiff : ∀ i, Differentiable ℝ (φ i)) (hb : ∀ z ∈ S, basisVec φ z ≠ 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S) :
    ∇ (phiUpper φ (consistentParams P Y Φ)) z =
      ∑ i : Fin k, coeffUpper (regressionMatrix P Y Φ) (basisVec φ z) i • ∇ (φ i) z := by
  rw [consistentParams_eq_quadSet] at hne ⊢
  exact gradient_phiUpper_quadSet (regressionMatrix_isSymm hP Y Φ) h22 hne
    (fun i ↦ (hdiff i).differentiableAt) (hb z hz)
/-- Data-driven gradient formula for `phiLower φ (consistentParams P Y Φ)` on `S`. -/
theorem gradient_phiLower_consistentParams {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hP : P.IsSymm)
    (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef)
    (hdiff : ∀ i, Differentiable ℝ (φ i)) (hb : ∀ z ∈ S, basisVec φ z ≠ 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ S) :
    ∇ (phiLower φ (consistentParams P Y Φ)) z =
      ∑ i : Fin k, coeffLower (regressionMatrix P Y Φ) (basisVec φ z) i • ∇ (φ i) z := by
  rw [consistentParams_eq_quadSet] at hne ⊢
  exact gradient_phiLower_quadSet (regressionMatrix_isSymm hP Y Φ) h22 hne
    (fun i ↦ (hdiff i).differentiableAt) (hb z hz)

/-- Uncertainty `U(z; Γ) = φ⁺(z; Γ) - φ⁻(z; Γ)` of the unknown function value at `z`. -/
def uncertainty (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Set (Fin k → ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ := phiUpper φ Γ z - phiLower φ Γ z
/-- Definitional expansion of `uncertainty`. -/
lemma uncertainty_def (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (Γ : Set (Fin k → ℝ))
    (z : EuclideanSpace ℝ (Fin n)) : uncertainty φ Γ z = phiUpper φ Γ z - phiLower φ Γ z := by rfl
/-- Nonnegativity of `uncertainty φ Γ z` on any nonempty bounded parameter set `Γ`. -/
theorem uncertainty_nonneg (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ) (hne : Γ.Nonempty)
    (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ uncertainty φ Γ z :=
  sub_nonneg.mpr (phiLower_le_phiUpper φ hΓ hne z)
/-- Set inclusion monotonicity of `uncertainty` for `Γ₁ ⊆ Γ₂`. -/
theorem uncertainty_mono (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {Γ₁ Γ₂ : Set (Fin k → ℝ)} (hsub : Γ₁ ⊆ Γ₂) (hne : Γ₁.Nonempty)
    (hbdd : Bornology.IsBounded Γ₂) (z : EuclideanSpace ℝ (Fin n)) :
    uncertainty φ Γ₁ z ≤ uncertainty φ Γ₂ z :=
  sub_le_sub (phiUpper_mono φ hsub hne hbdd z) (phiLower_anti φ hsub hne hbdd z)
/-- Continuity of `uncertainty φ Γ` when each `φ i` is continuous and `Γ` is nonempty bounded. -/
theorem continuous_uncertainty {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ i, Continuous (φ i)) {Γ : Set (Fin k → ℝ)} (hΓ : Bornology.IsBounded Γ)
    (hne : Γ.Nonempty) : Continuous (uncertainty φ Γ) :=
  (continuous_phiUpper hφ hΓ hne).sub (continuous_phiLower hφ hΓ hne)

/-- Explicit closed-form formula for `uncertainty φ (quadSet N) z`. -/
theorem uncertainty_eq_closedForm (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    uncertainty φ (quadSet N) z =
      2 * Real.sqrt (schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)) := by
  rw [uncertainty_def, phiUpper_quadSet φ hSymm h22 hne z, phiLower_quadSet φ hSymm h22 hne z]; ring
/-- Closed-form expression for `uncertainty` over `consistentParams P Y Φ`. -/
theorem uncertainty_consistentParams (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    let N := regressionMatrix P Y Φ
    uncertainty φ (consistentParams P Y Φ) z =
      2 * Real.sqrt (schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)) := by
  intro N; rw [consistentParams_eq_quadSet] at hne ⊢
  exact uncertainty_eq_closedForm φ (regressionMatrix_isSymm hP Y Φ) h22 hne z
/-- Decomposition `φ⁺(z; Γ) = φ^{lse}(z; Γ) + (1 / 2) * U(z; Γ)` over `quadSet N`. -/
theorem phiUpper_eq_phiLSE_add_half_uncertainty (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    phiUpper φ (quadSet N) z = phiLSE φ N z + (1 / 2 : ℝ) * uncertainty φ (quadSet N) z := by
  rw [phiUpper_quadSet φ hSymm h22 hne z, uncertainty_eq_closedForm φ hSymm h22 hne z,
    phiLSE_eq_neg_dotProduct φ hSymm z]; ring
/-- Decomposition `φ⁻(z; Γ) = φ^{lse}(z; Γ) - (1 / 2) * U(z; Γ)` over `quadSet N`. -/
theorem phiLower_eq_phiLSE_sub_half_uncertainty (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (z : EuclideanSpace ℝ (Fin n)) :
    phiLower φ (quadSet N) z = phiLSE φ N z - (1 / 2 : ℝ) * uncertainty φ (quadSet N) z := by
  rw [phiLower_quadSet φ hSymm h22 hne z, uncertainty_eq_closedForm φ hSymm h22 hne z,
    phiLSE_eq_neg_dotProduct φ hSymm z]; ring
/-- Every `γ ∈ quadSet N` deviates from `phiLSE φ N z` by at most `(1 / 2) * U(z; quadSet N)`. -/
theorem abs_paramFun_sub_phiLSE_le_half_uncertainty (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) {γ : Fin k → ℝ} (hγ : γ ∈ quadSet N)
    (z : EuclideanSpace ℝ (Fin n)) :
    |paramFun φ γ z - phiLSE φ N z| ≤ (1 / 2 : ℝ) * uncertainty φ (quadSet N) z := by
  have hne : (quadSet N).Nonempty := ⟨γ, hγ⟩
  have hbdd : Bornology.IsBounded (quadSet N) := isBounded_quadSet hSymm h22
  have hup := paramFun_le_phiUpper φ hbdd hγ z
  have hlo := phiLower_le_paramFun φ hbdd hγ z
  rw [phiUpper_eq_phiLSE_add_half_uncertainty φ hSymm h22 hne z] at hup
  rw [phiLower_eq_phiLSE_sub_half_uncertainty φ hSymm h22 hne z] at hlo
  rw [abs_le]; constructor <;> linarith

/-- Shifted data matrix `N_λ = N + diag(4 λ (1 + λ) (N | N₂₂), 0)` for weighted suboptimization. -/
def weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (lam : ℝ) :
    Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ :=
  N + Matrix.fromBlocks (Matrix.of fun _ _ ↦ 4 * lam * (1 + lam) * schurComp N) 0 0 0
/-- Definitional expansion of `weightedMatrix`. -/
lemma weightedMatrix_def (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (lam : ℝ) :
    weightedMatrix N lam =
      N + Matrix.fromBlocks (Matrix.of fun _ _ ↦ 4 * lam * (1 + lam) * schurComp N) 0 0 0 := by rfl
/-- At `lam = 0`, `weightedMatrix N 0 = N`. -/
@[simp, grind =] lemma weightedMatrix_zero (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) :
    weightedMatrix N 0 = N := by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [weightedMatrix_def]
/-- Top-left block of `weightedMatrix N lam`. -/
@[simp, grind =] lemma block11_weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (lam : ℝ) : block11 (weightedMatrix N lam) = block11 N + 4 * lam * (1 + lam) * schurComp N := by
  rfl
/-- Top-right block of `weightedMatrix N lam`. -/
@[simp, grind =] lemma block12_weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (lam : ℝ) : block12 (weightedMatrix N lam) = block12 N := by ext i; simp [weightedMatrix_def]
/-- Bottom-left block of `weightedMatrix N lam`. -/
@[simp, grind =] lemma block21_weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (lam : ℝ) : block21 (weightedMatrix N lam) = block21 N := by ext i; simp [weightedMatrix_def]
/-- Bottom-right block of `weightedMatrix N lam`. -/
@[simp, grind =] lemma block22_weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (lam : ℝ) : block22 (weightedMatrix N lam) = block22 N := by ext i j; simp [weightedMatrix_def]
/-- Least-squares parameter invariance under `weightedMatrix`. -/
@[simp, grind =] lemma lseParam_weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (lam : ℝ) : lseParam (weightedMatrix N lam) = lseParam N := by simp [lseParam_def]
/-- Least-squares function estimate invariance under `weightedMatrix`. -/
@[simp, grind =] lemma phiLSE_weightedMatrix (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    phiLSE φ (weightedMatrix N lam) z = phiLSE φ N z := by simp [phiLSE_def]
/-- Symmetry preservation for `weightedMatrix`. -/
theorem weightedMatrix_isSymm {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (lam : ℝ) : (weightedMatrix N lam).IsSymm := by
  rw [isSymm_iff_blocks] at hSymm ⊢; simpa using hSymm
/-- Schur-complement scaling identity `N_λ | N₂₂ = (1 + 2 λ)² (N | N₂₂)`. -/
@[simp, grind =] theorem schurComp_weightedMatrix (N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ)
    (lam : ℝ) : schurComp (weightedMatrix N lam) = (1 + 2 * lam) ^ 2 * schurComp N := by
  simp only [schurComp_def, block11_weightedMatrix, block12_weightedMatrix,
    block21_weightedMatrix, block22_weightedMatrix]; ring
/-- Nonemptiness of `quadSet (weightedMatrix N lam)` whenever `quadSet N` is nonempty. -/
theorem quadSet_weightedMatrix_nonempty {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ}
    (hSymm : N.IsSymm) (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) (lam : ℝ) :
    (quadSet (weightedMatrix N lam)).Nonempty := by
  have hs : 0 ≤ schurComp N := (quadSet_nonempty_iff_schurComp_nonneg hSymm h22).mp hne
  rw [quadSet_nonempty_iff_schurComp_nonneg (weightedMatrix_isSymm hSymm lam)
    (by simpa using h22), schurComp_weightedMatrix]
  exact mul_nonneg (sq_nonneg _) hs

/-- Weighted cautious suboptimization reduction for `0 ≤ lam`. -/
theorem phiUpper_add_mul_uncertainty (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {N : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℝ} (hSymm : N.IsSymm)
    (h22 : (-block22 N).PosDef) (hne : (quadSet N).Nonempty) {lam : ℝ} (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin n)) :
    phiUpper φ (quadSet N) z + lam * uncertainty φ (quadSet N) z =
      phiUpper φ (quadSet (weightedMatrix N lam)) z := by
  have hne_lam := quadSet_weightedMatrix_nonempty hSymm h22 hne lam
  rw [phiUpper_quadSet φ hSymm h22 hne z, uncertainty_eq_closedForm φ hSymm h22 hne z,
    phiUpper_quadSet φ (weightedMatrix_isSymm hSymm lam) (by simpa using h22) hne_lam z]
  simp only [block12_weightedMatrix, block22_weightedMatrix, schurComp_weightedMatrix]
  set M_term := schurComp N * (basisVec φ z ⬝ᵥ (-(block22 N)⁻¹) *ᵥ basisVec φ z)
  have hsqrt_scale : Real.sqrt ((1 + 2 * lam) ^ 2 * M_term) =
      (1 + 2 * lam) * Real.sqrt M_term := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  rw [mul_assoc, hsqrt_scale]; ring
/-- Regression specialization of `phiUpper_add_mul_uncertainty` for `consistentParams P Y Φ`. -/
theorem phiUpper_consistentParams_add_mul_uncertainty (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {Y : Fin T → ℝ} {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hP : P.IsSymm) (hne : (consistentParams P Y Φ).Nonempty)
    (h22 : (-block22 (regressionMatrix P Y Φ)).PosDef) {lam : ℝ} (hlam : 0 ≤ lam)
    (z : EuclideanSpace ℝ (Fin n)) :
    phiUpper φ (consistentParams P Y Φ) z + lam * uncertainty φ (consistentParams P Y Φ) z =
      phiUpper φ (quadSet (weightedMatrix (regressionMatrix P Y Φ) lam)) z := by
  rw [consistentParams_eq_quadSet] at hne ⊢
  exact phiUpper_add_mul_uncertainty φ (regressionMatrix_isSymm hP Y Φ) h22 hne hlam z

end BoundsGradientUncertainty

/-! ### Joint Non-Vacuity Witness on Two-Parameter Affine Regression -/

/-- Joint non-vacuity witness on two-parameter affine regression (`n = 1, k = 2, T = 2`):
for `φ₀(z) = 1` and `φ₁(z) = z₀` sampled at `z₁ = 1` and `z₂ = -1` under bounded-energy noise
`q = 1` with `Y = (1, 1)`, all hypotheses of the noise model, persistent excitation, closed-form
bounds, gradient formula, and weighted uncertainty reduction hold simultaneously. -/
theorem exists_affine_regression_benchmark :
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (P : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ)
      (Y : Fin 2 → ℝ) (zSamp : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      let Φ := featureMatrix φ zSamp
      IsNoiseMatrix P ∧ (consistentParams P Y Φ).Nonempty ∧ Φ.rank = 2 ∧
        (-block22 (regressionMatrix P Y Φ)).PosDef ∧ (∀ i, Differentiable ℝ (φ i)) ∧
        (∀ z : EuclideanSpace ℝ (Fin 1), basisVec φ z ≠ 0) ∧
        phiUpper φ (consistentParams P Y Φ) 0 = 1 + Real.sqrt (1 / 2) := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![fun _ ↦ 1, fun z ↦ z 0]
  let P : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ := energyNoiseMatrix 2 1
  let Y : Fin 2 → ℝ := ![1, 1]
  let zSamp : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  let Φ := featureMatrix φ zSamp
  have hP : IsNoiseMatrix P := isNoiseMatrix_energyNoiseMatrix (by norm_num)
  have hne : (consistentParams P Y Φ).Nonempty := by
    refine ⟨![1, 0], trueParam_mem_consistentParams (w := 0)
      (mem_quadSet_energyNoiseMatrix_iff.mpr (by simp)) ?_⟩
    ext j; fin_cases j <;> simp [Y, Φ, φ, zSamp, Matrix.vecMul, dotProduct]
  have hN22 : block22 (regressionMatrix P Y Φ) = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [block22_regressionMatrix]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Φ, φ, zSamp, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h22 : (-block22 (regressionMatrix P Y Φ)).PosDef := by
    rw [hN22, neg_smul, neg_neg]; exact Matrix.PosDef.one.smul (by norm_num)
  have hrank : Φ.rank = 2 :=
    (neg_block22_regressionMatrix_posDef_iff_rank_eq hP.neg_block22_posDef Y Φ).mp h22
  have hdiff : ∀ i, Differentiable ℝ (φ i) := fun i ↦ by
    fin_cases i
    · exact differentiable_const 1
    · exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).differentiable
  have hb_ne : ∀ z : EuclideanSpace ℝ (Fin 1), basisVec φ z ≠ 0 := fun z h0 ↦ by
    simpa [basisVec_apply, φ] using congrFun h0 0
  refine ⟨φ, P, Y, zSamp, hP, hne, hrank, h22, hdiff, hb_ne, ?_⟩
  rw [phiUpper_consistentParams φ hP.isSymm hne h22 0]; set N := regressionMatrix P Y Φ
  have hN22_inv : (block22 N)⁻¹ = (-1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv; rw [hN22]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hN11 : block11 N = -1 := by
    rw [block11_regressionMatrix, quadForm_eq_blocks]
    simp [P, energyNoiseMatrix_def, Y, Matrix.neg_mulVec, dotProduct, Fin.sum_univ_two]
  have hN12 : block12 N = ![2, 0] := by
    ext i; change block12 (regressionMatrix P Y Φ) i = ![2, 0] i
    rw [block12_apply, regressionMatrix_def]; fin_cases i <;>
      simp [P, energyNoiseMatrix_def, Y, Φ, φ, zSamp, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two]; norm_num
  have hN21 : block21 N = ![2, 0] := by
    rw [← block12_eq_block21_of_isSymm (regressionMatrix_isSymm hP.isSymm Y Φ), hN12]
  have hb0 : basisVec φ 0 = ![1, 0] := by ext i; fin_cases i <;> simp [basisVec_apply, φ]
  have hschur : schurComp N = 1 := by
    rw [schurComp_def, hN11, hN12, hN21, hN22_inv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  rw [hschur, hN12, hN22_inv, hb0]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
end Papers.arxiv_2506_07622
