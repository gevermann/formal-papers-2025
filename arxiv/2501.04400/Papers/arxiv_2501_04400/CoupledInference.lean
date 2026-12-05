module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Nicole Aretz, Marco
   Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox, "Non-intrusive reduced-order
   modeling for dynamical systems with spatially localized features", arXiv:2501.04400,
   https://arxiv.org/abs/2501.04400, DOI: https://doi.org/10.1016/j.cma.2025.118115. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2501_04400.SparseInference

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Domain-Decomposed Coupled ROM/FOM Inference, Kronecker Deduplication, and Overlap Interpolation

This module formalizes Subsection 3.1 of Leonidas Gkimisis, Nicole Aretz, Marco Tezzele,
Thomas Richter, Peter Benner, and Karen E. Willcox, *Non-intrusive reduced-order modeling for
dynamical systems with spatially localized features* (`arXiv:2501.04400`), inside
`namespace Papers.«arxiv-2501.04400»`:

1. **ROM/FOM state splitting and block isometric lifting**: `splitState`, `coupledBasis`,
   `coupledLift`, column orthonormality preservation, and Euclidean projection error localization.
2. **Linear autonomous coupled ROM-FOM derivation and inference**: coupled linear vector fields,
   continuous-time trajectory predicate and intrusive block Galerkin reduction, interface support
   reduction `A_RF *ᵥ x_F = A_RI *ᵥ x_I`, stacked OpInf and Kronecker-delta gated sFOM designs,
   exact Moore–Penrose recovery, and interface sub-selection and boundary projection variations.
3. **Nonlinear quadratic coupled ROM-FOM system and Kronecker deduplication**: coupled quadratic
   vector fields and trajectory predicate, Galerkin reduction with `(F,R)`/`(R,F)` Kronecker
   permutation absorption, coupled quadratic OpInf and gated sFOM designs and exact Moore–Penrose
   recovery, and upper-triangular symmetric Kronecker compression (`SymQuadIdx`,
   `compressQuadMatrix`).
4. **ROM/FOM interface overlap post-processing interpolation**: 1D linear and 2D bilinear overlap
   interpolants, `ContDiffOn` smoothness preservation, global continuity of the spliced composite
   field, and pointwise convex error bounds.

## Main declarations

- `splitState`, `coupledBasis`, `coupledLift`, `isUnitaryCols_coupledBasis_iff`,
  `norm_splitState_sub_coupledLift_sq`.
- `coupledLinearRomField`, `coupledLinearFomField`, `IsCoupledLinearTrajectoryOn`,
  `coupledBasis_galerkin_fromBlocks`, `isCoupledLinearTrajectoryOn_galerkin_of_splitState`,
  `mulVec_eq_submatrix_mulVec_restrictVec`, `coupledLinOpInfOperator`, `coupledLinOpInfDesign`,
  `coupledLinSfomDesign`, `coupledLinSfomStencil`, `pinv_coupledLinOpInfDesign_eq`,
  `pinv_coupledLinSfomDesign_eq`, `submatrix_transpose_mulVec_restrictRow_eq_row`.
- `coupledQuadRomField`, `coupledQuadFomField`, `IsCoupledQuadTrajectoryOn`,
  `transpose_mulVec_quadVectorField_coupledBasis`,
  `isCoupledQuadTrajectoryOn_galerkin_of_coupledLift`, `CoupledQuadOpInfIdx`,
  `coupledQuadOpInfOperator`, `coupledQuadOpInfDesign`, `pinv_coupledQuadOpInfDesign_eq`,
  `CoupledQuadSfomIdx`, `coupledQuadSfomStencil`, `coupledQuadSfomDesign`,
  `pinv_coupledQuadSfomDesign_eq`, `SymQuadIdx`, `card_symQuadIdx`, `compressQuadMatrix`,
  `compressQuadMatrix_mulVec_eq`.
- `overlapWeight`, `overlapFieldBlend`, `overlapEndpointInterp`, `overlapBilinearInterp`,
  `overlapFieldBlend_contDiffOn`, `continuous_overlapComposite`, `norm_overlapFieldBlend_sub_le`.

## Source correspondence

- `sfom_opinf.tex` (`arXiv:2501.04400`, Section `\label{sec:dd}`,
  Subsection 3.1):
  - `\label{split_vector}`, `\label{red_vector}`: `splitState`, `coupledBasis`, `coupledLift`,
    `isUnitaryCols_coupledBasis_iff`, `norm_splitState_sub_coupledLift_sq`.
  - `\label{fom_linear}`, `\label{coupled_structure_linear}`, `\label{coupled_inference}`,
    `\label{data_coupled_linear}`, `\label{fig:matrix_structures}`: `coupledLinearRomField`,
    `coupledLinearFomField`, `IsCoupledLinearTrajectoryOn`, `coupledBasis_galerkin_fromBlocks`,
    `isCoupledLinearTrajectoryOn_galerkin_of_splitState`, `mulVec_eq_submatrix_mulVec_restrictVec`,
    `coupledLinOpInfOperator`, `coupledLinOpInfDesign`, `coupledLinSfomDesign`,
    `coupledLinSfomStencil`, `pinv_coupledLinOpInfDesign_eq`, `pinv_coupledLinSfomDesign_eq`,
    `submatrix_transpose_mulVec_restrictRow_eq_row`.
  - `\label{coupled_structure_quad}`, `\label{data_coupled_quad}`: `coupledQuadRomField`,
    `coupledQuadFomField`, `IsCoupledQuadTrajectoryOn`,
    `transpose_mulVec_quadVectorField_coupledBasis`,
    `isCoupledQuadTrajectoryOn_galerkin_of_coupledLift`, `coupledQuadOpInfOperator`,
    `coupledQuadOpInfDesign`, `pinv_coupledQuadOpInfDesign_eq`, `coupledQuadSfomStencil`,
    `coupledQuadSfomDesign`, `pinv_coupledQuadSfomDesign_eq`, `SymQuadIdx`, `compressQuadMatrix`,
    `compressQuadMatrix_mulVec_eq`.
  - `\label{fig:overlap}`: `overlapWeight`, `overlapFieldBlend`, `overlapEndpointInterp`,
    `overlapBilinearInterp`, `overlapFieldBlend_contDiffOn`, `continuous_overlapComposite`,
    `norm_overlapFieldBlend_sub_le`.
-/

@[expose] public section

open scoped Matrix Kronecker InnerProductSpace ContDiff

namespace Papers.arxiv_2501_04400

/-! ### 1. ROM/FOM state vector splitting and block isometric lifting -/

section StateSplittingAndLifting

/-- Partitioned full-order state vector `[xR; xF] : nR ⊕ nF → R` stacking ROM-subdomain DOFs
`xR` and FOM-subdomain DOFs `xF`. -/
def splitState {nR nF R : Type*} (xR : nR → R) (xF : nF → R) : nR ⊕ nF → R :=
  Sum.elim xR xF

/-- Definitional expansion of `Papers.«arxiv-2501.04400».splitState`. -/
theorem splitState_def {nR nF R : Type*} (xR : nR → R) (xF : nF → R) :
    splitState xR xF = Sum.elim xR xF := rfl

@[simp, grind =] theorem splitState_inl {nR nF R : Type*} (xR : nR → R) (xF : nF → R)
    (i : nR) : splitState xR xF (Sum.inl i) = xR i := rfl

@[simp, grind =] theorem splitState_inr {nR nF R : Type*} (xR : nR → R) (xF : nF → R)
    (j : nF) : splitState xR xF (Sum.inr j) = xF j := rfl

@[simp, grind =] theorem splitState_zero {nR nF R : Type*} [Zero R] :
    splitState (0 : nR → R) (0 : nF → R) = 0 := by
  ext i; rcases i with i | j <;> rfl

/-- `splitState` preserves pointwise addition. -/
theorem splitState_add {nR nF R : Type*} [Add R] (xR₁ xR₂ : nR → R) (xF₁ xF₂ : nF → R) :
    splitState (xR₁ + xR₂) (xF₁ + xF₂) = splitState xR₁ xF₁ + splitState xR₂ xF₂ := by
  ext i; rcases i with i | j <;> rfl
/-- `splitState` preserves pointwise subtraction. -/
theorem splitState_sub {nR nF R : Type*} [Sub R] (xR₁ xR₂ : nR → R) (xF₁ xF₂ : nF → R) :
    splitState (xR₁ - xR₂) (xF₁ - xF₂) = splitState xR₁ xF₁ - splitState xR₂ xF₂ := by
  ext i; rcases i with i | j <;> rfl
/-- `splitState` commutes with scalar multiplication. -/
theorem splitState_smul {nR nF R S : Type*} [SMul S R] (a : S) (xR : nR → R) (xF : nF → R) :
    splitState (a • xR) (a • xF) = a • splitState xR xF := by
  ext i; rcases i with i | j <;> rfl

/-- Restricting `snapshotMatrix (fun s ↦ splitState (xR s) (xF s))` to ROM rows recovers
`snapshotMatrix xR`. -/
theorem snapshotMatrix_splitState_inl {nR nF τ : Type*} (xR : τ → nR → ℝ) (xF : τ → nF → ℝ)
    (i : nR) (s : τ) :
    snapshotMatrix (fun s ↦ splitState (xR s) (xF s)) (Sum.inl i) s = snapshotMatrix xR i s := by
  simp only [snapshotMatrix_apply, splitState_inl]

/-- Restricting `snapshotMatrix (fun s ↦ splitState (xR s) (xF s))` to FOM rows recovers
`snapshotMatrix xF`. -/
theorem snapshotMatrix_splitState_inr {nR nF τ : Type*} (xR : τ → nR → ℝ) (xF : τ → nF → ℝ)
    (j : nF) (s : τ) :
    snapshotMatrix (fun s ↦ splitState (xR s) (xF s)) (Sum.inr j) s = snapshotMatrix xF j s := by
  simp only [snapshotMatrix_apply, splitState_inr]

/-- Block-diagonal coupled ROM/FOM lifting matrix `fromBlocks VR 0 0 1` mapping `r ⊕ nF` to
`nR ⊕ nF`. -/
def coupledBasis {nR r nF : Type*} [DecidableEq nF] (VR : Matrix nR r ℝ) :
    Matrix (nR ⊕ nF) (r ⊕ nF) ℝ :=
  Matrix.fromBlocks VR (0 : Matrix nR nF ℝ) (0 : Matrix nF r ℝ) (1 : Matrix nF nF ℝ)

/-- Definitional expansion of `Papers.«arxiv-2501.04400».coupledBasis`. -/
theorem coupledBasis_def {nR r nF : Type*} [DecidableEq nF] (VR : Matrix nR r ℝ) :
    coupledBasis VR =
      Matrix.fromBlocks VR (0 : Matrix nR nF ℝ) (0 : Matrix nF r ℝ) (1 : Matrix nF nF ℝ) := rfl

/-- Transpose of `coupledBasis VR` equals `Matrix.fromBlocks VRᵀ 0 0 1`. -/
theorem coupledBasis_transpose {nR r nF : Type*} [DecidableEq nF] (VR : Matrix nR r ℝ) :
    (coupledBasis VR)ᵀ =
      Matrix.fromBlocks VRᵀ (0 : Matrix r nF ℝ) (0 : Matrix nF nR ℝ) (1 : Matrix nF nF ℝ) := by
  rw [coupledBasis_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one]
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

/-- Reduced coupled state reconstruction `[VR *ᵥ xHatR; xF] : nR ⊕ nF → ℝ`. -/
def coupledLift {nR r nF : Type*} [Fintype r] (VR : Matrix nR r ℝ) (xHatR : r → ℝ)
    (xF : nF → ℝ) : nR ⊕ nF → ℝ :=
  splitState (VR *ᵥ xHatR) xF

/-- Definitional expansion of `Papers.«arxiv-2501.04400».coupledLift`. -/
theorem coupledLift_def {nR r nF : Type*} [Fintype r] (VR : Matrix nR r ℝ) (xHatR : r → ℝ)
    (xF : nF → ℝ) : coupledLift VR xHatR xF = splitState (VR *ᵥ xHatR) xF := rfl

/-- `coupledLift VR xHatR xF` equals `coupledBasis VR *ᵥ splitState xHatR xF`. -/
@[simp, grind =] theorem coupledLift_eq_coupledBasis_mulVec {nR r nF : Type*} [Fintype r]
    [Fintype nF] [DecidableEq nF] (VR : Matrix nR r ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) :
    coupledLift VR xHatR xF = coupledBasis VR *ᵥ splitState xHatR xF := by
  rw [coupledLift_def, coupledBasis_def, splitState_def, Matrix.fromBlocks_mulVec]
  ext idx; rcases idx with i | j
  · change (VR *ᵥ xHatR) i =
      (VR *ᵥ (fun x ↦ Sum.elim xHatR xF (Sum.inl x)) +
        (0 : Matrix nR nF ℝ) *ᵥ (fun x ↦ Sum.elim xHatR xF (Sum.inr x))) i
    simp
  · change xF j =
      ((0 : Matrix nF r ℝ) *ᵥ (fun x ↦ Sum.elim xHatR xF (Sum.inl x)) +
        (1 : Matrix nF nF ℝ) *ᵥ (fun x ↦ Sum.elim xHatR xF (Sum.inr x))) j
    simp

/-- `coupledBasis VR` has orthonormal columns if and only if `VR` has orthonormal columns. -/
theorem isUnitaryCols_coupledBasis_iff {nR r nF : Type*} [Fintype nR] [Fintype nF]
    [DecidableEq r] [DecidableEq nF] (VR : Matrix nR r ℝ) :
    (coupledBasis (nF := nF) VR).IsUnitaryCols ↔ VR.IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.isUnitaryCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    coupledBasis_transpose, coupledBasis_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
  constructor
  · intro h; ext a b
    simpa [Matrix.one_apply] using congrFun (congrFun h (Sum.inl a)) (Sum.inl b)
  · intro h; ext a b; rcases a with a | a <;> rcases b with b | b
    · simpa [Matrix.one_apply] using congrFun (congrFun h a) b
    · simp
    · simp
    · simp [Matrix.one_apply]

/-- **Subdomain localization of Euclidean projection error**: projecting only the ROM block via `VR`
and keeping the FOM state exact localizes the full-order squared `L₂` residual to the ROM
subdomain. -/
theorem norm_splitState_sub_coupledLift_sq {nR r nF : Type*} [Fintype nR] [Fintype r]
    [Fintype nF] (VR : Matrix nR r ℝ) (xR : nR → ℝ) (xF : nF → ℝ) :
    ‖WithLp.toLp 2 (splitState xR xF - coupledLift VR (VRᵀ *ᵥ xR) xF)‖ ^ 2 =
      ‖WithLp.toLp 2 (xR - VR *ᵥ (VRᵀ *ᵥ xR))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hzero : (∑ j : nF,
      ‖(WithLp.toLp 2 (splitState xR xF - coupledLift VR (VRᵀ *ᵥ xR) xF)).ofLp
        (Sum.inr j)‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [coupledLift_def, splitState_inr]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [coupledLift_def, splitState_inl]

end StateSplittingAndLifting

/-! ### 2. Linear autonomous coupled ROM-FOM derivation and inference -/

section LinearCoupledSystem

/-- Coupled linear ROM vector field `ARR *ᵥ xHatR + ARF *ᵥ xF : r → ℝ`. -/
def coupledLinearRomField {r nF : Type*} [Fintype r] [Fintype nF] (ARR : Matrix r r ℝ)
    (ARF : Matrix r nF ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) : r → ℝ :=
  ARR *ᵥ xHatR + ARF *ᵥ xF

/-- Definitional expansion of `Papers.«arxiv-2501.04400».coupledLinearRomField`. -/
theorem coupledLinearRomField_def {r nF : Type*} [Fintype r] [Fintype nF] (ARR : Matrix r r ℝ)
    (ARF : Matrix r nF ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) :
    coupledLinearRomField ARR ARF xHatR xF = ARR *ᵥ xHatR + ARF *ᵥ xF := rfl

@[simp, grind =] theorem coupledLinearRomField_apply {r nF : Type*} [Fintype r] [Fintype nF]
    (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (i : r) :
    coupledLinearRomField ARR ARF xHatR xF i = (ARR *ᵥ xHatR) i + (ARF *ᵥ xF) i := rfl

/-- Coupled linear FOM vector field `AFF *ᵥ xF + AFR *ᵥ xHatR : nF → ℝ`. -/
def coupledLinearFomField {r nF : Type*} [Fintype r] [Fintype nF] (AFF : Matrix nF nF ℝ)
    (AFR : Matrix nF r ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) : nF → ℝ :=
  AFF *ᵥ xF + AFR *ᵥ xHatR

/-- Definitional expansion of `Papers.«arxiv-2501.04400».coupledLinearFomField`. -/
theorem coupledLinearFomField_def {r nF : Type*} [Fintype r] [Fintype nF] (AFF : Matrix nF nF ℝ)
    (AFR : Matrix nF r ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) :
    coupledLinearFomField AFF AFR xHatR xF = AFF *ᵥ xF + AFR *ᵥ xHatR := rfl

@[simp, grind =] theorem coupledLinearFomField_apply {r nF : Type*} [Fintype r] [Fintype nF]
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (i : nF) :
    coupledLinearFomField AFF AFR xHatR xF i = (AFF *ᵥ xF) i + (AFR *ᵥ xHatR) i := rfl

/-- Combined block multiplication `Matrix.fromBlocks ARR ARF AFR AFF *ᵥ splitState xHatR xF`. -/
theorem fromBlocks_mulVec_splitState {r nF : Type*} [Fintype r] [Fintype nF] (ARR : Matrix r r ℝ)
    (ARF : Matrix r nF ℝ) (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (xHatR : r → ℝ)
    (xF : nF → ℝ) :
    Matrix.fromBlocks ARR ARF AFR AFF *ᵥ splitState xHatR xF =
      splitState (coupledLinearRomField ARR ARF xHatR xF)
        (coupledLinearFomField AFF AFR xHatR xF) := by
  rw [splitState_def, Matrix.fromBlocks_mulVec, coupledLinearRomField_def,
    coupledLinearFomField_def]
  ext idx; rcases idx with j | i <;> simp [Sum.elim_inl, Sum.elim_inr, add_comm]

/-- Continuous-time trajectory predicate for the coupled linear ROM/FOM system on `S`. -/
def IsCoupledLinearTrajectoryOn {r nF : Type*} [Fintype r] [Fintype nF] (ARR : Matrix r r ℝ)
    (ARF : Matrix r nF ℝ) (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ)
    (xHatR : ℝ → r → ℝ) (xF : ℝ → nF → ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, ∀ j : r,
      HasDerivAt (fun s ↦ xHatR s j) (coupledLinearRomField ARR ARF (xHatR t) (xF t) j) t) ∧
    (∀ t ∈ S, ∀ i : nF,
      HasDerivAt (fun s ↦ xF s i) (coupledLinearFomField AFF AFR (xHatR t) (xF t) i) t)

/-- Definitional unfolding of `Papers.«arxiv-2501.04400».IsCoupledLinearTrajectoryOn`. -/
theorem isCoupledLinearTrajectoryOn_def {r nF : Type*} [Fintype r] [Fintype nF]
    (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ)
    (xHatR : ℝ → r → ℝ) (xF : ℝ → nF → ℝ) (S : Set ℝ) :
    IsCoupledLinearTrajectoryOn ARR ARF AFF AFR xHatR xF S ↔
      (∀ t ∈ S, ∀ j : r,
        HasDerivAt (fun s ↦ xHatR s j) (coupledLinearRomField ARR ARF (xHatR t) (xF t) j) t) ∧
      (∀ t ∈ S, ∀ i : nF,
        HasDerivAt (fun s ↦ xF s i) (coupledLinearFomField AFF AFR (xHatR t) (xF t) i) t) :=
  Iff.rfl

/-- Bridge identifying `IsCoupledLinearTrajectoryOn ARR ARF AFF AFR xHatR xF S` with
`IsLinearTrajectoryOn (Matrix.fromBlocks ARR ARF AFR AFF) (fun t ↦ splitState (xHatR t) (xF t))
S`. -/
@[simp, grind =] theorem isCoupledLinearTrajectoryOn_iff_isLinearTrajectoryOn {r nF : Type*}
    [Fintype r] [Fintype nF] (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (AFF : Matrix nF nF ℝ)
    (AFR : Matrix nF r ℝ) (xHatR : ℝ → r → ℝ) (xF : ℝ → nF → ℝ) (S : Set ℝ) :
    IsCoupledLinearTrajectoryOn ARR ARF AFF AFR xHatR xF S ↔
      IsLinearTrajectoryOn (Matrix.fromBlocks ARR ARF AFR AFF)
        (fun t ↦ splitState (xHatR t) (xF t)) S := by
  rw [isLinearTrajectoryOn_iff, isCoupledLinearTrajectoryOn_def]
  simp_rw [fromBlocks_mulVec_splitState]
  constructor
  · rintro ⟨hR, hF⟩ t ht idx
    rcases idx with j | i
    · exact hR t ht j
    · exact hF t ht i
  · intro h; exact ⟨fun t ht j ↦ h t ht (Sum.inl j), fun t ht i ↦ h t ht (Sum.inr i)⟩

/-- **Block Galerkin projection of the full-order linear operator**:
`(coupledBasis VR)ᵀ * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * coupledBasis VR` produces the coupled
block matrix `fromBlocks (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) (A₂₁ * VR) A₂₂`. -/
theorem coupledBasis_galerkin_fromBlocks {nR r nF : Type*} [Fintype nR] [Fintype nF]
    [DecidableEq nF] (VR : Matrix nR r ℝ) (A₁₁ : Matrix nR nR ℝ) (A₁₂ : Matrix nR nF ℝ)
    (A₂₁ : Matrix nF nR ℝ) (A₂₂ : Matrix nF nF ℝ) :
    (coupledBasis VR)ᵀ * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * coupledBasis VR =
      Matrix.fromBlocks (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) (A₂₁ * VR) A₂₂ := by
  rw [coupledBasis_transpose, coupledBasis_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- **Continuous-time linear Galerkin reduction**: if `VR.IsUnitaryCols` and the lifted trajectory
`t ↦ coupledLift VR (xHatR t) (xF t)` solves `IsLinearTrajectoryOn A · S` for
`A = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`, then `(xHatR, xF)` solves `IsCoupledLinearTrajectoryOn` with
projected operators `(VRᵀ * A₁₁ * VR, VRᵀ * A₁₂, A₂₂, A₂₁ * VR)`. -/
theorem isCoupledLinearTrajectoryOn_galerkin_of_splitState {nR r nF : Type*} [Fintype nR]
    [Fintype r] [Fintype nF] [DecidableEq r] (VR : Matrix nR r ℝ)
    (hVR : VR.IsUnitaryCols) (A₁₁ : Matrix nR nR ℝ) (A₁₂ : Matrix nR nF ℝ) (A₂₁ : Matrix nF nR ℝ)
    (A₂₂ : Matrix nF nF ℝ) {xHatR : ℝ → r → ℝ} {xF : ℝ → nF → ℝ} {S : Set ℝ}
    (htraj : IsLinearTrajectoryOn (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
      (fun t ↦ coupledLift VR (xHatR t) (xF t)) S) :
    IsCoupledLinearTrajectoryOn (VRᵀ * A₁₁ * VR) (VRᵀ * A₁₂) A₂₂ (A₂₁ * VR) xHatR xF S := by
  classical
  rw [isCoupledLinearTrajectoryOn_iff_isLinearTrajectoryOn,
    ← coupledBasis_galerkin_fromBlocks VR A₁₁ A₁₂ A₂₁ A₂₂, isLinearTrajectoryOn_iff]
  have hU : (coupledBasis (nF := nF) VR).IsUnitaryCols :=
    (isUnitaryCols_coupledBasis_iff VR).mpr hVR
  have hUT : (coupledBasis (nF := nF) VR)ᵀ * coupledBasis (nF := nF) VR = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hU
  intro t ht idx
  have hsum : HasDerivAt
      (fun s ↦ ∑ k : nR ⊕ nF, coupledBasis VR k idx *
        (coupledBasis VR *ᵥ splitState (xHatR s) (xF s)) k)
      (∑ k : nR ⊕ nF, coupledBasis VR k idx *
        ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) *ᵥ
          (coupledBasis VR *ᵥ splitState (xHatR t) (xF t))) k) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      have hderiv := (isLinearTrajectoryOn_iff.mp htraj) t ht k
      simp only [coupledLift_eq_coupledBasis_mulVec] at hderiv
      exact hderiv.const_mul (coupledBasis VR k idx)
  have hfun : (fun s ↦ ∑ k : nR ⊕ nF, coupledBasis VR k idx *
      (coupledBasis VR *ᵥ splitState (xHatR s) (xF s)) k) =
      fun s ↦ splitState (xHatR s) (xF s) idx := by
    ext s
    have hmul : ((coupledBasis VR)ᵀ *ᵥ (coupledBasis VR *ᵥ splitState (xHatR s) (xF s))) idx =
        splitState (xHatR s) (xF s) idx := by
      rw [Matrix.mulVec_mulVec, hUT, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using hmul
  have hrhs : (∑ k : nR ⊕ nF, coupledBasis VR k idx *
      ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) *ᵥ
        (coupledBasis VR *ᵥ splitState (xHatR t) (xF t))) k) =
      (((coupledBasis VR)ᵀ * Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * coupledBasis VR) *ᵥ
        splitState (xHatR t) (xF t)) idx := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  rwa [hfun, hrhs] at hsum

/-- **Interface support simplification**: if `M : Matrix m nF ℝ` vanishes outside `I : Finset nF`,
then `M *ᵥ xF = M.submatrix id Subtype.val *ᵥ restrictVec I xF`. -/
theorem mulVec_eq_submatrix_mulVec_restrictVec {m nF : Type*} [Fintype nF] (I : Finset nF)
    (M : Matrix m nF ℝ) (xF : nF → ℝ) (hM : ∀ i j, j ∉ I → M i j = 0) :
    M *ᵥ xF = M.submatrix id Subtype.val *ᵥ restrictVec I xF := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, restrictVec_apply]
  rw [Finset.sum_coe_sort I (fun j ↦ M i j * xF j)]
  exact (Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by rw [hM i j hj, zero_mul]).symm

/-- Column index type `r ⊕ I` for the coupled linear OpInf operator `[ARR, ARI]`. -/
abbrev CoupledLinOpInfIdx (r : Type*) {nF : Type*} (I : Finset nF) := r ⊕ I
/-- Coupled linear OpInf operator matrix `[ARR, ARI] : Matrix r (CoupledLinOpInfIdx r I) ℝ`. -/
def coupledLinOpInfOperator {r nF : Type*} (I : Finset nF) (ARR : Matrix r r ℝ)
    (ARI : Matrix r I ℝ) : Matrix r (CoupledLinOpInfIdx r I) ℝ :=
  Matrix.of fun i ↦ Sum.elim (ARR i) (ARI i)
theorem coupledLinOpInfOperator_def {r nF : Type*} (I : Finset nF) (ARR : Matrix r r ℝ)
    (ARI : Matrix r I ℝ) :
    coupledLinOpInfOperator I ARR ARI = Matrix.of fun i ↦ Sum.elim (ARR i) (ARI i) := rfl
@[simp, grind =] theorem coupledLinOpInfOperator_apply_inl {r nF : Type*} (I : Finset nF)
    (ARR : Matrix r r ℝ) (ARI : Matrix r I ℝ) (i j : r) :
    coupledLinOpInfOperator I ARR ARI i (Sum.inl j) = ARR i j := rfl
@[simp, grind =] theorem coupledLinOpInfOperator_apply_inr {r nF : Type*} (I : Finset nF)
    (ARR : Matrix r r ℝ) (ARI : Matrix r I ℝ) (i : r) (j : I) :
    coupledLinOpInfOperator I ARR ARI i (Sum.inr j) = ARI i j := rfl
/-- Total column count `card r + I.card` of `Papers.«arxiv-2501.04400».CoupledLinOpInfIdx`. -/
theorem card_coupledLinOpInfIdx (r : Type*) {nF : Type*} [Fintype r] (I : Finset nF) :
    Fintype.card (CoupledLinOpInfIdx r I) = Fintype.card r + I.card := by
  simp only [Fintype.card_sum, Fintype.card_coe]
/-- Stacked coupled linear OpInf design matrix `[XhatR; X_I] : Matrix (r ⊕ I) τ ℝ`. -/
def coupledLinOpInfDesign {r nF τ : Type*} (XhatR : Matrix r τ ℝ) (XF : Matrix nF τ ℝ)
    (I : Finset nF) : Matrix (r ⊕ I) τ ℝ :=
  Matrix.of fun idx s ↦ Sum.elim (fun j ↦ XhatR j s) (fun j ↦ XF j.1 s) idx
theorem coupledLinOpInfDesign_def {r nF τ : Type*} (XhatR : Matrix r τ ℝ) (XF : Matrix nF τ ℝ)
    (I : Finset nF) :
    coupledLinOpInfDesign XhatR XF I =
      Matrix.of fun idx s ↦ Sum.elim (fun j ↦ XhatR j s) (fun j ↦ XF j.1 s) idx := rfl
@[simp, grind =] theorem coupledLinOpInfDesign_apply_inl {r nF τ : Type*} (XhatR : Matrix r τ ℝ)
    (XF : Matrix nF τ ℝ) (I : Finset nF) (j : r) (s : τ) :
    coupledLinOpInfDesign XhatR XF I (Sum.inl j) s = XhatR j s := rfl
@[simp, grind =] theorem coupledLinOpInfDesign_apply_inr {r nF τ : Type*} (XhatR : Matrix r τ ℝ)
    (XF : Matrix nF τ ℝ) (I : Finset nF) (j : I) (s : τ) :
    coupledLinOpInfDesign XhatR XF I (Sum.inr j) s = XF j.1 s := rfl
/-- Column `s` of `coupledLinOpInfOperator * coupledLinOpInfDesign`. -/
theorem col_coupledLinOpInfOperator_mul_design {r nF τ : Type*} [Fintype r] (I : Finset nF)
    (ARR : Matrix r r ℝ) (ARI : Matrix r I ℝ) (XhatR : Matrix r τ ℝ) (XF : Matrix nF τ ℝ)
    (s : τ) :
    (coupledLinOpInfOperator I ARR ARI * coupledLinOpInfDesign XhatR XF I).col s =
      ARR *ᵥ XhatR.col s + ARI *ᵥ restrictVec I (XF.col s) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    coupledLinOpInfOperator_apply_inl, coupledLinOpInfOperator_apply_inr,
    coupledLinOpInfDesign_apply_inl, coupledLinOpInfDesign_apply_inr, Pi.add_apply,
    Matrix.mulVec, dotProduct, restrictVec_apply]
/-- Coupled linear sFOM row design matrix `[XF_{Qi}; δ_i^I * XhatR]`. -/
noncomputable def coupledLinSfomDesign {r nF τ : Type*} (Qi I : Finset nF) (i : nF)
    (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) : Matrix (Qi ⊕ r) τ ℝ := by
  classical exact Matrix.of fun idx s ↦
    Sum.elim (fun j ↦ XF j.1 s) (fun j ↦ (if i ∈ I then (1 : ℝ) else 0) * XhatR j s) idx
theorem coupledLinSfomDesign_def {r nF τ : Type*} (Qi I : Finset nF) (i : nF)
    (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) :
    coupledLinSfomDesign Qi I i XF XhatR = by
      classical exact Matrix.of fun idx s ↦
        Sum.elim (fun j ↦ XF j.1 s) (fun j ↦ (if i ∈ I then (1 : ℝ) else 0) * XhatR j s) idx :=
  rfl
@[simp, grind =] theorem coupledLinSfomDesign_apply_inl {r nF τ : Type*} (Qi I : Finset nF)
    (i : nF) (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (j : Qi) (s : τ) :
    coupledLinSfomDesign Qi I i XF XhatR (Sum.inl j) s = XF j.1 s := by
  classical simp [coupledLinSfomDesign_def]
@[simp, grind =] theorem coupledLinSfomDesign_apply_inr {r nF τ : Type*} (Qi I : Finset nF)
    (i : nF) (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (j : r) (s : τ) [Decidable (i ∈ I)] :
    coupledLinSfomDesign Qi I i XF XhatR (Sum.inr j) s =
      (if i ∈ I then (1 : ℝ) else 0) * XhatR j s := by
  classical simp [coupledLinSfomDesign_def]
/-- Local index type `Qi ⊕ r` for the coupled linear sFOM stencil vector. -/
abbrev CoupledLinSfomIdx {nF : Type*} (Qi : Finset nF) (r : Type*) := Qi ⊕ r
/-- Coupled linear sFOM stencil vector `[AFF_{i, Qi}; AFR_{i, :}] : CoupledLinSfomIdx Qi r → ℝ`. -/
def coupledLinSfomStencil {r nF : Type*} (Qi : Finset nF) (AFF : Matrix nF nF ℝ)
    (AFR : Matrix nF r ℝ) (i : nF) : CoupledLinSfomIdx Qi r → ℝ :=
  Sum.elim (restrictRow AFF i Qi) (AFR i)
theorem coupledLinSfomStencil_def {r nF : Type*} (Qi : Finset nF) (AFF : Matrix nF nF ℝ)
    (AFR : Matrix nF r ℝ) (i : nF) :
    coupledLinSfomStencil Qi AFF AFR i = Sum.elim (restrictRow AFF i Qi) (AFR i) := rfl
@[simp, grind =] theorem coupledLinSfomStencil_apply_inl {r nF : Type*} (Qi : Finset nF)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (i : nF) (j : Qi) :
    coupledLinSfomStencil Qi AFF AFR i (Sum.inl j) = AFF i j.1 := rfl
@[simp, grind =] theorem coupledLinSfomStencil_apply_inr {r nF : Type*} (Qi : Finset nF)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (i : nF) (j : r) :
    coupledLinSfomStencil Qi AFF AFR i (Sum.inr j) = AFR i j := rfl
/-- Total unknown dimension `Qi.card + card r` of `Papers.«arxiv-2501.04400».CoupledLinSfomIdx`. -/
theorem card_coupledLinSfomIdx {nF : Type*} (Qi : Finset nF) (r : Type*) [Fintype r] :
    Fintype.card (CoupledLinSfomIdx Qi r) = Qi.card + Fintype.card r := by
  simp only [Fintype.card_sum, Fintype.card_coe]

/-- Exact rowwise evaluation of the coupled linear sFOM design: when `AFF i` is supported on `Qi`
and `AFR i = 0` for `i ∉ I`, `(coupledLinSfomDesign Qi I i XF XhatR)ᵀ *ᵥ
coupledLinSfomStencil Qi AFF AFR i` equals
`s ↦ coupledLinearFomField AFF AFR (XhatR.col s) (XF.col s) i`. -/
theorem transpose_coupledLinSfomDesign_mulVec_stencil {r nF τ : Type*} [Fintype r] [Fintype nF]
    (Qi I : Finset nF) (i : nF) (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ)
    (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ)
    (hAFF : ∀ j ∉ Qi, AFF i j = 0) (hAFR : i ∉ I → AFR i = 0) (s : τ) :
    ((coupledLinSfomDesign Qi I i XF XhatR)ᵀ *ᵥ coupledLinSfomStencil Qi AFF AFR i) s =
      coupledLinearFomField AFF AFR (XhatR.col s) (XF.col s) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    coupledLinSfomDesign_apply_inl, coupledLinSfomDesign_apply_inr, coupledLinSfomStencil_apply_inl,
    coupledLinSfomStencil_apply_inr, coupledLinearFomField_apply]
  have h1 : (∑ j : Qi, XF j.1 s * AFF i j.1) = (AFF *ᵥ XF.col s) i := by
    rw [Finset.sum_coe_sort Qi (fun j ↦ XF j s * AFF i j)]
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [← Finset.sum_subset (Finset.subset_univ Qi) fun j _ hj ↦ by rw [hAFF j hj, zero_mul]]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : (∑ j : r, (if i ∈ I then (1 : ℝ) else 0) * XhatR j s * AFR i j) =
      (AFR *ᵥ XhatR.col s) i := by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, Matrix.col_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · simp only [hi, ↓reduceIte, zero_mul, Finset.sum_const_zero, Matrix.mulVec, dotProduct,
        hAFR hi, Pi.zero_apply]
  rw [h1, h2]; simp [Matrix.mulVec, dotProduct]

/-- **Exact coupled linear OpInf recovery**: if `dXhatR.col s = ARR *ᵥ XhatR.col s +
ARF *ᵥ XF.col s`, `ARF` is supported on `I`, and `D_R = coupledLinOpInfDesign XhatR XF I` has full
row rank, then the Moore–Penrose solution `dXhatR * D_R.pinv` uniquely recovers
`coupledLinOpInfOperator I ARR (ARF.submatrix id Subtype.val)`. -/
theorem pinv_coupledLinOpInfDesign_eq {r nF τ : Type*} [Fintype r] [Fintype nF] [Fintype τ]
    (I : Finset nF) (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (XhatR : Matrix r τ ℝ)
    (XF : Matrix nF τ ℝ) (dXhatR : Matrix r τ ℝ)
    (hARF : ∀ i j, j ∉ I → ARF i j = 0)
    (hdX : ∀ s : τ, dXhatR.col s = coupledLinearRomField ARR ARF (XhatR.col s) (XF.col s))
    (hD : Function.Injective (coupledLinOpInfDesign XhatR XF I)ᵀ.mulVec) :
    dXhatR * (coupledLinOpInfDesign XhatR XF I).pinv =
      coupledLinOpInfOperator I ARR (ARF.submatrix id Subtype.val) := by
  let D := coupledLinOpInfDesign XhatR XF I
  let O := coupledLinOpInfOperator I ARR (ARF.submatrix id Subtype.val)
  have hOD : O * D = dXhatR := by
    ext j s
    have hcol := congrFun (col_coupledLinOpInfOperator_mul_design I ARR
      (ARF.submatrix id Subtype.val) XhatR XF s) j
    rw [← mulVec_eq_submatrix_mulVec_restrictVec I ARF (XF.col s) hARF] at hcol
    change (O * D).col s j = dXhatR.col s j
    rw [hcol, ← coupledLinearRomField_def, ← hdX s]
  have hmin : ∀ O' : Matrix r (r ⊕ I) ℝ, opInfObjective O D dXhatR ≤ opInfObjective O' D dXhatR :=
    fun O' ↦ by rw [opInfObjective_eq_zero_iff.mpr hOD]; exact opInfObjective_nonneg O' D dXhatR
  exact ((forall_opInfObjective_le_iff_eq_mul_pinv hD dXhatR O).mp hmin).symm

/-- **Exact coupled linear sFOM row recovery**: if `dXF i s = coupledLinearFomField AFF AFR
(XhatR.col s) (XF.col s) i`, `AFF i` is supported on `Qi`, `AFR i = 0` for `i ∉ I`, and
`D_F = coupledLinSfomDesign Qi I i XF XhatR` has full row rank, then `(D_Fᵀ).pinv *ᵥ dXF i`
uniquely recovers `coupledLinSfomStencil Qi AFF AFR i`. -/
theorem pinv_coupledLinSfomDesign_eq {r nF τ : Type*} [Fintype r] [Fintype nF] [Fintype τ]
    (Qi I : Finset nF) (i : nF) (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ)
    (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (dXF : Matrix nF τ ℝ)
    (hAFF : ∀ j ∉ Qi, AFF i j = 0) (hAFR : i ∉ I → AFR i = 0)
    (hdX : ∀ s : τ, dXF i s = coupledLinearFomField AFF AFR (XhatR.col s) (XF.col s) i)
    (hD : Function.Injective (coupledLinSfomDesign Qi I i XF XhatR)ᵀ.mulVec) :
    ((coupledLinSfomDesign Qi I i XF XhatR)ᵀ).pinv *ᵥ dXF i =
      coupledLinSfomStencil Qi AFF AFR i := by
  let D := coupledLinSfomDesign Qi I i XF XhatR
  let β := coupledLinSfomStencil Qi AFF AFR i
  have hDβ : Dᵀ *ᵥ β = dXF i := by
    ext s; rw [hdX s]; exact transpose_coupledLinSfomDesign_mulVec_stencil Qi I i AFF AFR XF XhatR
      hAFF hAFR s
  have hmin : ∀ β' : Qi ⊕ r → ℝ,
      sfomRowObjective D (dXF i) β ≤ sfomRowObjective D (dXF i) β' := fun β' ↦ by
    rw [sfomRowObjective_eq_zero_iff.mpr hDβ]; exact sfomRowObjective_nonneg D (dXF i) β'
  exact ((forall_sfomRowObjective_le_iff_eq_pinv_mulVec hD (dXF i) β).mp hmin).symm

/-- **Algorithmic variation (a) — interface sub-selection**: if `ARF` vanishes outside a refined
interface subset `I' ⊆ I`, then `coupledLinOpInfOperator I' ARR (ARF.submatrix id Subtype.val) *
coupledLinOpInfDesign XhatR XF I'` yields the same column predictions as using `I`. -/
theorem col_coupledLinOpInf_subselection {r nF τ : Type*} [Fintype r]
    {I' I : Finset nF} (hsub : I' ⊆ I) (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ)
    (XhatR : Matrix r τ ℝ) (XF : Matrix nF τ ℝ)
    (hARF : ∀ i j, j ∉ I' → ARF i j = 0) (s : τ) :
    (coupledLinOpInfOperator I' ARR (ARF.submatrix id Subtype.val) *
      coupledLinOpInfDesign XhatR XF I').col s =
      (coupledLinOpInfOperator I ARR (ARF.submatrix id Subtype.val) *
        coupledLinOpInfDesign XhatR XF I).col s := by
  rw [col_coupledLinOpInfOperator_mul_design, col_coupledLinOpInfOperator_mul_design]
  congr 1; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, restrictVec_apply]
  rw [Finset.sum_coe_sort I' (fun j ↦ ARF i j * XF.col s j),
    Finset.sum_coe_sort I (fun j ↦ ARF i j * XF.col s j)]
  exact Finset.sum_subset hsub fun j _ hj ↦ by rw [hARF i j hj, zero_mul]

/-- **Algorithmic variation (b) — two-step FOM-to-ROM boundary projection**: if row `i` of
`A₂₁ : Matrix nF nR ℝ` is supported on ROM boundary DOFs `JR_i : Finset nR`, then row `i` of
`A₂₁ * VR` equals `(VR.submatrix Subtype.val id)ᵀ *ᵥ restrictRow A₂₁ i JR_i`. -/
theorem submatrix_transpose_mulVec_restrictRow_eq_row {nF nR r : Type*} [Fintype nR]
    (A₂₁ : Matrix nF nR ℝ) (VR : Matrix nR r ℝ) (i : nF) (JR_i : Finset nR)
    (hA₂₁ : ∀ j ∉ JR_i, A₂₁ i j = 0) :
    (VR.submatrix Subtype.val id)ᵀ *ᵥ restrictRow A₂₁ i JR_i = (A₂₁ * VR) i := by
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, restrictRow_apply, Matrix.mul_apply]
  rw [Finset.sum_coe_sort JR_i (fun j ↦ VR j k * A₂₁ i j)]
  rw [← Finset.sum_subset (Finset.subset_univ JR_i) fun j _ hj ↦ by rw [hA₂₁ j hj, zero_mul]]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Dot-product boundary input identity for variation (b):
`((A₂₁ * VR) *ᵥ xHatR) i = restrictRow A₂₁ i JR_i ⬝ᵥ restrictVec JR_i (VR *ᵥ xHatR)`. -/
theorem mul_mulVec_eq_restrictRow_dotProduct_restrictVec_mulVec {nF nR r : Type*} [Fintype nR]
    [Fintype r] (A₂₁ : Matrix nF nR ℝ) (VR : Matrix nR r ℝ) (i : nF) (JR_i : Finset nR)
    (xHatR : r → ℝ) (hA₂₁ : ∀ j ∉ JR_i, A₂₁ i j = 0) :
    ((A₂₁ * VR) *ᵥ xHatR) i = restrictRow A₂₁ i JR_i ⬝ᵥ restrictVec JR_i (VR *ᵥ xHatR) := by
  rw [← Matrix.mulVec_mulVec]; simp only [Matrix.mulVec, dotProduct, restrictRow_apply,
    restrictVec_apply]
  rw [Finset.sum_coe_sort JR_i (fun j ↦ A₂₁ i j * ∑ x, VR j x * xHatR x)]
  exact (Finset.sum_subset (Finset.subset_univ JR_i) fun j _ hj ↦ by rw [hA₂₁ j hj, zero_mul]).symm

end LinearCoupledSystem

/-! ### 3. Quadratic coupled ROM-FOM system, inference, and symmetric deduplication -/

section QuadraticCoupledSystem

/-- Coupled quadratic ROM vector field:
`ARR *ᵥ xHatR + ARF *ᵥ xF + HRRR *ᵥ (xHatR ⊗ xHatR) + HRFF *ᵥ (xF ⊗ xF) + HRRF *ᵥ (xHatR ⊗ xF)
+ BR *ᵥ uR + cR`. -/
def coupledQuadRomField {r nF kR : Type*} [Fintype r] [Fintype nF] [Fintype kR]
    (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (HRRR : Matrix r (r × r) ℝ)
    (HRFF : Matrix r (nF × nF) ℝ) (HRRF : Matrix r (r × nF) ℝ) (BR : Matrix r kR ℝ)
    (cR : r → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (uR : kR → ℝ) : r → ℝ :=
  ARR *ᵥ xHatR + ARF *ᵥ xF + HRRR *ᵥ vecKron xHatR xHatR + HRFF *ᵥ vecKron xF xF +
    HRRF *ᵥ vecKron xHatR xF + BR *ᵥ uR + cR

/-- Definitional expansion of `Papers.«arxiv-2501.04400».coupledQuadRomField`. -/
theorem coupledQuadRomField_def {r nF kR : Type*} [Fintype r] [Fintype nF] [Fintype kR]
    (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (HRRR : Matrix r (r × r) ℝ)
    (HRFF : Matrix r (nF × nF) ℝ) (HRRF : Matrix r (r × nF) ℝ) (BR : Matrix r kR ℝ)
    (cR : r → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (uR : kR → ℝ) :
    coupledQuadRomField ARR ARF HRRR HRFF HRRF BR cR xHatR xF uR =
      ARR *ᵥ xHatR + ARF *ᵥ xF + HRRR *ᵥ vecKron xHatR xHatR + HRFF *ᵥ vecKron xF xF +
        HRRF *ᵥ vecKron xHatR xF + BR *ᵥ uR + cR := rfl

@[simp, grind =] theorem coupledQuadRomField_apply {r nF kR : Type*} [Fintype r] [Fintype nF]
    [Fintype kR] (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (HRRR : Matrix r (r × r) ℝ)
    (HRFF : Matrix r (nF × nF) ℝ) (HRRF : Matrix r (r × nF) ℝ) (BR : Matrix r kR ℝ)
    (cR : r → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (uR : kR → ℝ) (i : r) :
    coupledQuadRomField ARR ARF HRRR HRFF HRRF BR cR xHatR xF uR i =
      (ARR *ᵥ xHatR) i + (ARF *ᵥ xF) i + (HRRR *ᵥ vecKron xHatR xHatR) i +
        (HRFF *ᵥ vecKron xF xF) i + (HRRF *ᵥ vecKron xHatR xF) i + (BR *ᵥ uR) i + cR i := rfl

/-- Coupled quadratic FOM vector field:
`AFF *ᵥ xF + AFR *ᵥ xHatR + HFFF *ᵥ (xF ⊗ xF) + HFRR *ᵥ (xHatR ⊗ xHatR) + HFFR *ᵥ (xF ⊗ xHatR)
+ BF *ᵥ uF + cF`. -/
def coupledQuadFomField {r nF kF : Type*} [Fintype r] [Fintype nF] [Fintype kF]
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (uF : kF → ℝ) : nF → ℝ :=
  AFF *ᵥ xF + AFR *ᵥ xHatR + HFFF *ᵥ vecKron xF xF + HFRR *ᵥ vecKron xHatR xHatR +
    HFFR *ᵥ vecKron xF xHatR + BF *ᵥ uF + cF

/-- Definitional expansion of `Papers.«arxiv-2501.04400».coupledQuadFomField`. -/
theorem coupledQuadFomField_def {r nF kF : Type*} [Fintype r] [Fintype nF] [Fintype kF]
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (uF : kF → ℝ) :
    coupledQuadFomField AFF AFR HFFF HFRR HFFR BF cF xHatR xF uF =
      AFF *ᵥ xF + AFR *ᵥ xHatR + HFFF *ᵥ vecKron xF xF + HFRR *ᵥ vecKron xHatR xHatR +
        HFFR *ᵥ vecKron xF xHatR + BF *ᵥ uF + cF := rfl

@[simp, grind =] theorem coupledQuadFomField_apply {r nF kF : Type*} [Fintype r] [Fintype nF]
    [Fintype kF] (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ) (uF : kF → ℝ) (i : nF) :
    coupledQuadFomField AFF AFR HFFF HFRR HFFR BF cF xHatR xF uF i =
      (AFF *ᵥ xF) i + (AFR *ᵥ xHatR) i + (HFFF *ᵥ vecKron xF xF) i +
        (HFRR *ᵥ vecKron xHatR xHatR) i + (HFFR *ᵥ vecKron xF xHatR) i + (BF *ᵥ uF) i + cF i :=
  rfl

/-- Continuous-time coupled quadratic ROM/FOM trajectory predicate on `S`. -/
def IsCoupledQuadTrajectoryOn {r nF kR kF : Type*} [Fintype r] [Fintype nF] [Fintype kR]
    [Fintype kF] (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (HRRR : Matrix r (r × r) ℝ)
    (HRFF : Matrix r (nF × nF) ℝ) (HRRF : Matrix r (r × nF) ℝ) (BR : Matrix r kR ℝ) (cR : r → ℝ)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (uR : ℝ → kR → ℝ) (uF : ℝ → kF → ℝ) (xHatR : ℝ → r → ℝ) (xF : ℝ → nF → ℝ)
    (S : Set ℝ) : Prop :=
  (∀ t ∈ S, ∀ j : r, HasDerivAt (fun s ↦ xHatR s j)
      (coupledQuadRomField ARR ARF HRRR HRFF HRRF BR cR (xHatR t) (xF t) (uR t) j) t) ∧
    (∀ t ∈ S, ∀ i : nF, HasDerivAt (fun s ↦ xF s i)
      (coupledQuadFomField AFF AFR HFFF HFRR HFFR BF cF (xHatR t) (xF t) (uF t) i) t)

/-- Definitional unfolding of `Papers.«arxiv-2501.04400».IsCoupledQuadTrajectoryOn`. -/
theorem isCoupledQuadTrajectoryOn_def {r nF kR kF : Type*} [Fintype r] [Fintype nF] [Fintype kR]
    [Fintype kF] (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ) (HRRR : Matrix r (r × r) ℝ)
    (HRFF : Matrix r (nF × nF) ℝ) (HRRF : Matrix r (r × nF) ℝ) (BR : Matrix r kR ℝ) (cR : r → ℝ)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (uR : ℝ → kR → ℝ) (uF : ℝ → kF → ℝ) (xHatR : ℝ → r → ℝ) (xF : ℝ → nF → ℝ)
    (S : Set ℝ) :
    IsCoupledQuadTrajectoryOn ARR ARF HRRR HRFF HRRF BR cR AFF AFR HFFF HFRR HFFR BF cF uR uF
      xHatR xF S ↔
      (∀ t ∈ S, ∀ j : r, HasDerivAt (fun s ↦ xHatR s j)
        (coupledQuadRomField ARR ARF HRRR HRFF HRRF BR cR (xHatR t) (xF t) (uR t) j) t) ∧
      (∀ t ∈ S, ∀ i : nF, HasDerivAt (fun s ↦ xF s i)
        (coupledQuadFomField AFF AFR HFFF HFRR HFFR BF cF (xHatR t) (xF t) (uF t) i) t) :=
  Iff.rfl

private lemma split_quad_sum {r nF : Type*} [Fintype r] [Fintype nF]
    (f : (r ⊕ nF) × (r ⊕ nF) → ℝ) :
    (∑ p : (r ⊕ nF) × (r ⊕ nF), f p) =
      (∑ p : r × r, f (Sum.inl p.1, Sum.inl p.2)) +
      (∑ p : nF × nF, f (Sum.inr p.1, Sum.inr p.2)) +
      (∑ p : r × nF, (f (Sum.inl p.1, Sum.inr p.2) + f (Sum.inr p.2, Sum.inl p.1))) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have h1 : (∑ x : r, ∑ y : r, f (Sum.inl x, Sum.inl y)) =
      ∑ p : r × r, f (Sum.inl p.1, Sum.inl p.2) :=
    (Fintype.sum_prod_type (fun p : r × r ↦ f (Sum.inl p.1, Sum.inl p.2))).symm
  have h2 : (∑ x : nF, ∑ y : nF, f (Sum.inr x, Sum.inr y)) =
      ∑ p : nF × nF, f (Sum.inr p.1, Sum.inr p.2) :=
    (Fintype.sum_prod_type (fun p : nF × nF ↦ f (Sum.inr p.1, Sum.inr p.2))).symm
  have h3 : (∑ x : r, ∑ y : nF, f (Sum.inl x, Sum.inr y)) =
      ∑ p : r × nF, f (Sum.inl p.1, Sum.inr p.2) :=
    (Fintype.sum_prod_type (fun p : r × nF ↦ f (Sum.inl p.1, Sum.inr p.2))).symm
  have h4 : (∑ x : nF, ∑ y : r, f (Sum.inr x, Sum.inl y)) =
      ∑ p : r × nF, f (Sum.inr p.2, Sum.inl p.1) := by
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun p : r × nF ↦ f (Sum.inr p.2, Sum.inl p.1))).symm
  rw [h1, h2, h3, h4]
  ring

/-- Absorbed bilinear Kronecker coupling matrix on the ROM side, combining `(R, F)` and swapped
`(F, R)` columns of `Hhat = (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)`. -/
def galerkinCoupledQuadRRF {nR r nF : Type*} [Fintype nR] [Fintype nF] [DecidableEq nF]
    (VR : Matrix nR r ℝ) (H : Matrix (nR ⊕ nF) ((nR ⊕ nF) × (nR ⊕ nF)) ℝ) :
    Matrix r (r × nF) ℝ :=
  let Hhat := (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)
  Matrix.of fun j p ↦
    Hhat (Sum.inl j) (Sum.inl p.1, Sum.inr p.2) + Hhat (Sum.inl j) (Sum.inr p.2, Sum.inl p.1)

/-- Absorbed bilinear Kronecker coupling matrix on the FOM side, combining `(F, R)` and swapped
`(R, F)` columns of `Hhat = (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)`. -/
def galerkinCoupledQuadFFR {nR r nF : Type*} [Fintype nR] [Fintype nF] [DecidableEq nF]
    (VR : Matrix nR r ℝ) (H : Matrix (nR ⊕ nF) ((nR ⊕ nF) × (nR ⊕ nF)) ℝ) :
    Matrix nF (nF × r) ℝ :=
  let Hhat := (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)
  Matrix.of fun i p ↦
    Hhat (Sum.inr i) (Sum.inr p.1, Sum.inl p.2) + Hhat (Sum.inr i) (Sum.inl p.2, Sum.inr p.1)

/-- **Exact Galerkin derivation for the coupled quadratic ROM/FOM system with Kronecker
permutation absorption**: projecting `quadVectorField A H (fromBlocks B_R 0 0 B_F) c
(coupledLift VR xHatR xF) (splitState uR uF)` by `(coupledBasis VR)ᵀ` splits into
`coupledQuadRomField` on `Sum.inl` and `coupledQuadFomField` on `Sum.inr` identically. -/
theorem transpose_mulVec_quadVectorField_coupledBasis {nR r nF kR kF : Type*} [Fintype nR]
    [Fintype r] [Fintype nF] [Fintype kR] [Fintype kF] [DecidableEq nF] (VR : Matrix nR r ℝ)
    (A : Matrix (nR ⊕ nF) (nR ⊕ nF) ℝ) (H : Matrix (nR ⊕ nF) ((nR ⊕ nF) × (nR ⊕ nF)) ℝ)
    (BR : Matrix nR kR ℝ) (BF : Matrix nF kF ℝ) (c : nR ⊕ nF → ℝ) (xHatR : r → ℝ) (xF : nF → ℝ)
    (uR : kR → ℝ) (uF : kF → ℝ) :
    (coupledBasis VR)ᵀ *ᵥ
        quadVectorField A H (Matrix.fromBlocks BR 0 0 BF) c (coupledLift VR xHatR xF)
          (splitState uR uF) =
      let Ahat := (coupledBasis VR)ᵀ * A * coupledBasis VR
      let Hhat := (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)
      let chat := (coupledBasis VR)ᵀ *ᵥ c
      splitState
        (coupledQuadRomField
          (Matrix.of fun i j ↦ Ahat (Sum.inl i) (Sum.inl j))
          (Matrix.of fun i j ↦ Ahat (Sum.inl i) (Sum.inr j))
          (Matrix.of fun i p ↦ Hhat (Sum.inl i) (Sum.inl p.1, Sum.inl p.2))
          (Matrix.of fun i p ↦ Hhat (Sum.inl i) (Sum.inr p.1, Sum.inr p.2))
          (galerkinCoupledQuadRRF VR H)
          (VRᵀ * BR)
          (fun i ↦ chat (Sum.inl i)) xHatR xF uR)
        (coupledQuadFomField
          (Matrix.of fun i j ↦ Ahat (Sum.inr i) (Sum.inr j))
          (Matrix.of fun i j ↦ Ahat (Sum.inr i) (Sum.inl j))
          (Matrix.of fun i p ↦ Hhat (Sum.inr i) (Sum.inr p.1, Sum.inr p.2))
          (Matrix.of fun i p ↦ Hhat (Sum.inr i) (Sum.inl p.1, Sum.inl p.2))
          (galerkinCoupledQuadFFR VR H)
          BF
          (fun i ↦ chat (Sum.inr i)) xHatR xF uF) := by
  let B : Matrix (nR ⊕ nF) (kR ⊕ kF) ℝ := Matrix.fromBlocks BR 0 0 BF
  have hproj := transpose_mulVec_quadVectorField (coupledBasis VR) A H B c
    (splitState xHatR xF) (splitState uR uF)
  rw [coupledLift_eq_coupledBasis_mulVec, hproj]
  let Ahat := (coupledBasis VR)ᵀ * A * coupledBasis VR
  let Hhat := (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)
  have hBhat : galerkinInput (coupledBasis VR) B = Matrix.fromBlocks (VRᵀ * BR) 0 0 BF := by
    rw [galerkinInput_def, coupledBasis_transpose]
    dsimp [B]
    rw [Matrix.fromBlocks_multiply]
    simp
  ext idx; rcases idx with j | i
  · rw [splitState_inl, coupledQuadRomField_apply, quadVectorField_apply]
    have hinp : (galerkinInput (coupledBasis VR) B *ᵥ splitState uR uF) (Sum.inl j) =
        ((VRᵀ * BR) *ᵥ uR) j := by
      rw [hBhat, splitState_def, Matrix.fromBlocks_mulVec]
      change ((VRᵀ * BR) *ᵥ (fun x ↦ Sum.elim uR uF (Sum.inl x)) +
        (0 : Matrix r kF ℝ) *ᵥ (fun x ↦ Sum.elim uR uF (Sum.inr x))) j = _
      simp
    have hlin : (galerkinLinear (coupledBasis VR) A *ᵥ splitState xHatR xF) (Sum.inl j) =
        ∑ k : r, Ahat (Sum.inl j) (Sum.inl k) * xHatR k +
        ∑ k : nF, Ahat (Sum.inl j) (Sum.inr k) * xF k := by
      simp [Ahat, galerkinLinear_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        splitState_def]
    have hquad : (galerkinQuad (coupledBasis VR) H *ᵥ
        vecKron (splitState xHatR xF) (splitState xHatR xF)) (Sum.inl j) =
        (∑ p : r × r, Hhat (Sum.inl j) (Sum.inl p.1, Sum.inl p.2) * vecKron xHatR xHatR p) +
        (∑ p : nF × nF, Hhat (Sum.inl j) (Sum.inr p.1, Sum.inr p.2) * vecKron xF xF p) +
        (∑ p : r × nF, (galerkinCoupledQuadRRF VR H) j p * vecKron xHatR xF p) := by
      rw [galerkinQuad_def, Matrix.mulVec, dotProduct, split_quad_sum]
      have hRR : (∑ p : r × r, Hhat (Sum.inl j) (Sum.inl p.1, Sum.inl p.2) *
          vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inl p.1, Sum.inl p.2)) =
          ∑ p : r × r, Hhat (Sum.inl j) (Sum.inl p.1, Sum.inl p.2) * vecKron xHatR xHatR p :=
        Finset.sum_congr rfl fun p _ ↦ by simp [vecKron_apply, splitState_inl]
      have hFF : (∑ p : nF × nF, Hhat (Sum.inl j) (Sum.inr p.1, Sum.inr p.2) *
          vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inr p.1, Sum.inr p.2)) =
          ∑ p : nF × nF, Hhat (Sum.inl j) (Sum.inr p.1, Sum.inr p.2) * vecKron xF xF p :=
        Finset.sum_congr rfl fun p _ ↦ by simp [vecKron_apply, splitState_inr]
      have hRF : (∑ p : r × nF, (Hhat (Sum.inl j) (Sum.inl p.1, Sum.inr p.2) *
            vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inl p.1, Sum.inr p.2) +
          Hhat (Sum.inl j) (Sum.inr p.2, Sum.inl p.1) *
            vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inr p.2, Sum.inl p.1))) =
          ∑ p : r × nF, (galerkinCoupledQuadRRF VR H) j p * vecKron xHatR xF p :=
        Finset.sum_congr rfl fun p _ ↦ by
          simp only [Hhat, galerkinCoupledQuadRRF, Matrix.of_apply, vecKron_apply, splitState_inl,
            splitState_inr]; ring
      change (∑ p : r × r, Hhat (Sum.inl j) (Sum.inl p.1, Sum.inl p.2) *
          vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inl p.1, Sum.inl p.2)) +
        (∑ p : nF × nF, Hhat (Sum.inl j) (Sum.inr p.1, Sum.inr p.2) *
          vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inr p.1, Sum.inr p.2)) +
        (∑ p : r × nF, (Hhat (Sum.inl j) (Sum.inl p.1, Sum.inr p.2) *
            vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inl p.1, Sum.inr p.2) +
          Hhat (Sum.inl j) (Sum.inr p.2, Sum.inl p.1) *
            vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inr p.2, Sum.inl p.1))) = _
      rw [hRR, hFF, hRF]
    rw [hlin, hquad, hinp]; simp only [galerkinConst_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, vecKron_apply]; ring
  · rw [splitState_inr, coupledQuadFomField_apply, quadVectorField_apply]
    have hinp : (galerkinInput (coupledBasis VR) B *ᵥ splitState uR uF) (Sum.inr i) =
        (BF *ᵥ uF) i := by
      rw [hBhat, splitState_def, Matrix.fromBlocks_mulVec]
      change ((0 : Matrix nF kR ℝ) *ᵥ (fun x ↦ Sum.elim uR uF (Sum.inl x)) +
        BF *ᵥ (fun x ↦ Sum.elim uR uF (Sum.inr x))) i = _
      simp
    have hlin : (galerkinLinear (coupledBasis VR) A *ᵥ splitState xHatR xF) (Sum.inr i) =
        ∑ k : r, Ahat (Sum.inr i) (Sum.inl k) * xHatR k +
        ∑ k : nF, Ahat (Sum.inr i) (Sum.inr k) * xF k := by
      simp [Ahat, galerkinLinear_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        splitState_def]
    have hquad : (galerkinQuad (coupledBasis VR) H *ᵥ
        vecKron (splitState xHatR xF) (splitState xHatR xF)) (Sum.inr i) =
        (∑ p : nF × nF, Hhat (Sum.inr i) (Sum.inr p.1, Sum.inr p.2) * vecKron xF xF p) +
        (∑ p : r × r, Hhat (Sum.inr i) (Sum.inl p.1, Sum.inl p.2) * vecKron xHatR xHatR p) +
        (∑ p : nF × r, (galerkinCoupledQuadFFR VR H) i p * vecKron xF xHatR p) := by
      rw [galerkinQuad_def, Matrix.mulVec, dotProduct, split_quad_sum]
      have hcomm : (∑ p : r × nF,
          (Hhat (Sum.inr i) (Sum.inl p.1, Sum.inr p.2) *
            vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inl p.1, Sum.inr p.2) +
          Hhat (Sum.inr i) (Sum.inr p.2, Sum.inl p.1) *
            vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inr p.2, Sum.inl p.1))) =
          ∑ p : nF × r, (galerkinCoupledQuadFFR VR H) i p * vecKron xF xHatR p := by
        rw [← Equiv.sum_comp (Equiv.prodComm r nF)]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Equiv.prodComm_apply, Prod.swap, galerkinCoupledQuadFFR, Hhat, Matrix.of_apply,
          vecKron_apply, splitState_inl, splitState_inr]; ring
      rw [hcomm]
      have hFF : (∑ p : nF × nF, Hhat (Sum.inr i) (Sum.inr p.1, Sum.inr p.2) *
          vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inr p.1, Sum.inr p.2)) =
          ∑ p : nF × nF, Hhat (Sum.inr i) (Sum.inr p.1, Sum.inr p.2) * vecKron xF xF p :=
        Finset.sum_congr rfl fun p _ ↦ by simp [Hhat, vecKron_apply, splitState_inr]
      have hRR : (∑ p : r × r, Hhat (Sum.inr i) (Sum.inl p.1, Sum.inl p.2) *
          vecKron (splitState xHatR xF) (splitState xHatR xF) (Sum.inl p.1, Sum.inl p.2)) =
          ∑ p : r × r, Hhat (Sum.inr i) (Sum.inl p.1, Sum.inl p.2) * vecKron xHatR xHatR p :=
        Finset.sum_congr rfl fun p _ ↦ by simp [Hhat, vecKron_apply, splitState_inl]
      rw [hFF, hRR]; ring
    rw [hlin, hquad, hinp]; simp only [galerkinConst_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, vecKron_apply]; ring

/-- **Continuous-time quadratic Galerkin trajectory reduction** for the coupled ROM/FOM system. -/
theorem isCoupledQuadTrajectoryOn_galerkin_of_coupledLift {nR r nF kR kF : Type*} [Fintype nR]
    [Fintype r] [Fintype nF] [Fintype kR] [Fintype kF] [DecidableEq r]
    (VR : Matrix nR r ℝ) (hVR : VR.IsUnitaryCols) (A : Matrix (nR ⊕ nF) (nR ⊕ nF) ℝ)
    (H : Matrix (nR ⊕ nF) ((nR ⊕ nF) × (nR ⊕ nF)) ℝ) (BR : Matrix nR kR ℝ) (BF : Matrix nF kF ℝ)
    (c : nR ⊕ nF → ℝ) {uR : ℝ → kR → ℝ} {uF : ℝ → kF → ℝ} {xHatR : ℝ → r → ℝ}
    {xF : ℝ → nF → ℝ} {S : Set ℝ}
    (htraj : IsQuadTrajectoryOn A H (Matrix.fromBlocks BR 0 0 BF) c
      (fun t ↦ splitState (uR t) (uF t)) (fun t ↦ coupledLift VR (xHatR t) (xF t)) S) :
    let _ : DecidableEq nF := Classical.decEq nF
    let Ahat := (coupledBasis VR)ᵀ * A * coupledBasis VR
    let Hhat := (coupledBasis VR)ᵀ * H * (coupledBasis VR ⊗ₖ coupledBasis VR)
    let chat := (coupledBasis VR)ᵀ *ᵥ c
    IsCoupledQuadTrajectoryOn
      (Matrix.of fun i j ↦ Ahat (Sum.inl i) (Sum.inl j))
      (Matrix.of fun i j ↦ Ahat (Sum.inl i) (Sum.inr j))
      (Matrix.of fun i p ↦ Hhat (Sum.inl i) (Sum.inl p.1, Sum.inl p.2))
      (Matrix.of fun i p ↦ Hhat (Sum.inl i) (Sum.inr p.1, Sum.inr p.2))
      (galerkinCoupledQuadRRF VR H)
      (VRᵀ * BR)
      (fun i ↦ chat (Sum.inl i))
      (Matrix.of fun i j ↦ Ahat (Sum.inr i) (Sum.inr j))
      (Matrix.of fun i j ↦ Ahat (Sum.inr i) (Sum.inl j))
      (Matrix.of fun i p ↦ Hhat (Sum.inr i) (Sum.inr p.1, Sum.inr p.2))
      (Matrix.of fun i p ↦ Hhat (Sum.inr i) (Sum.inl p.1, Sum.inl p.2))
      (galerkinCoupledQuadFFR VR H)
      BF
      (fun i ↦ chat (Sum.inr i))
      uR uF xHatR xF S := by
  classical
  have hU : (coupledBasis (nF := nF) VR).IsUnitaryCols :=
    (isUnitaryCols_coupledBasis_iff VR).mpr hVR
  have hgal := isQuadTrajectoryOn_galerkin_of_mulVec hU
    (xHat := fun t ↦ splitState (xHatR t) (xF t)) (u := fun t ↦ splitState (uR t) (uF t))
    (by
      convert htraj using 2 with t
      exact (coupledLift_eq_coupledBasis_mulVec VR (xHatR t) (xF t)).symm)
  rw [isCoupledQuadTrajectoryOn_def]
  constructor
  · intro t ht j
    have hd := (isQuadTrajectoryOn_iff.mp hgal) t ht (Sum.inl j)
    have hval := congrFun (transpose_mulVec_quadVectorField_coupledBasis VR A H BR BF c
      (xHatR t) (xF t) (uR t) (uF t)) (Sum.inl j)
    rw [← transpose_mulVec_quadVectorField (coupledBasis VR) A H (Matrix.fromBlocks BR 0 0 BF) c
      (splitState (xHatR t) (xF t)) (splitState (uR t) (uF t)),
      ← coupledLift_eq_coupledBasis_mulVec VR (xHatR t) (xF t)] at hd
    rwa [hval, splitState_inl] at hd
  · intro t ht i
    have hd := (isQuadTrajectoryOn_iff.mp hgal) t ht (Sum.inr i)
    have hval := congrFun (transpose_mulVec_quadVectorField_coupledBasis VR A H BR BF c
      (xHatR t) (xF t) (uR t) (uF t)) (Sum.inr i)
    rw [← transpose_mulVec_quadVectorField (coupledBasis VR) A H (Matrix.fromBlocks BR 0 0 BF) c
      (splitState (xHatR t) (xF t)) (splitState (uR t) (uF t)),
      ← coupledLift_eq_coupledBasis_mulVec VR (xHatR t) (xF t)] at hd
    rwa [hval, splitState_inr] at hd

/-- Column index type for the coupled quadratic OpInf operator
`[ARR, ARI, HRRR, HRII, HRRI, BR, cR]`. -/
abbrev CoupledQuadOpInfIdx (r : Type*) {nF : Type*} (I : Finset nF) (kR : Type*) :=
  ((r ⊕ I) ⊕ ((r × r) ⊕ (I × I))) ⊕ ((r × I) ⊕ (kR ⊕ Unit))

/-- Column dimension `card r + I.card + card r ^ 2 + I.card ^ 2 + card r * I.card + card kR + 1`
of `Papers.«arxiv-2501.04400».CoupledQuadOpInfIdx`. -/
theorem card_coupledQuadOpInfIdx (r : Type*) {nF : Type*} (I : Finset nF) (kR : Type*)
    [Fintype r] [Fintype kR] :
    Fintype.card (CoupledQuadOpInfIdx r I kR) =
      Fintype.card r + I.card + Fintype.card r ^ 2 + I.card ^ 2 +
        Fintype.card r * I.card + Fintype.card kR + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_unit, sq]; ring

/-- Coupled quadratic OpInf operator matrix `[ARR, ARI, HRRR, HRII, HRRI, BR, cR]`. -/
def coupledQuadOpInfOperator {r nF kR : Type*} (I : Finset nF) (ARR : Matrix r r ℝ)
    (ARI : Matrix r I ℝ) (HRRR : Matrix r (r × r) ℝ) (HRII : Matrix r (I × I) ℝ)
    (HRRI : Matrix r (r × I) ℝ) (BR : Matrix r kR ℝ) (cR : r → ℝ) :
    Matrix r (CoupledQuadOpInfIdx r I kR) ℝ :=
  Matrix.of fun i ↦ Sum.elim (Sum.elim (Sum.elim (ARR i) (ARI i)) (Sum.elim (HRRR i) (HRII i)))
    (Sum.elim (HRRI i) (Sum.elim (BR i) (fun _ ↦ cR i)))

theorem coupledQuadOpInfOperator_def {r nF kR : Type*} (I : Finset nF) (ARR : Matrix r r ℝ)
    (ARI : Matrix r I ℝ) (HRRR : Matrix r (r × r) ℝ) (HRII : Matrix r (I × I) ℝ)
    (HRRI : Matrix r (r × I) ℝ) (BR : Matrix r kR ℝ) (cR : r → ℝ) :
    coupledQuadOpInfOperator I ARR ARI HRRR HRII HRRI BR cR =
      Matrix.of fun i ↦ Sum.elim (Sum.elim (Sum.elim (ARR i) (ARI i))
        (Sum.elim (HRRR i) (HRII i))) (Sum.elim (HRRI i) (Sum.elim (BR i) (fun _ ↦ cR i))) := rfl

/-- Coupled quadratic Operator Inference design matrix stacking reduced snapshots `XhatR`,
interface full-order snapshots `XF|_I`, their pure and bilinear Khatri–Rao products, `UR`,
and `1`. -/
def coupledQuadOpInfDesign {r nF kR τ : Type*} (I : Finset nF) (XhatR : Matrix r τ ℝ)
    (XF : Matrix nF τ ℝ) (UR : Matrix kR τ ℝ) : Matrix (CoupledQuadOpInfIdx r I kR) τ ℝ :=
  Matrix.of fun idx s ↦ Sum.elim
    (Sum.elim (Sum.elim (fun j ↦ XhatR j s) (fun j ↦ XF j.1 s))
      (Sum.elim (fun p ↦ XhatR p.1 s * XhatR p.2 s) (fun p ↦ XF p.1.1 s * XF p.2.1 s)))
    (Sum.elim (fun p ↦ XhatR p.1 s * XF p.2.1 s) (Sum.elim (fun l ↦ UR l s) (fun _ ↦ 1))) idx

theorem coupledQuadOpInfDesign_def {r nF kR τ : Type*} (I : Finset nF) (XhatR : Matrix r τ ℝ)
    (XF : Matrix nF τ ℝ) (UR : Matrix kR τ ℝ) :
    coupledQuadOpInfDesign I XhatR XF UR = Matrix.of fun idx s ↦ Sum.elim
      (Sum.elim (Sum.elim (fun j ↦ XhatR j s) (fun j ↦ XF j.1 s))
        (Sum.elim (fun p ↦ XhatR p.1 s * XhatR p.2 s) (fun p ↦ XF p.1.1 s * XF p.2.1 s)))
      (Sum.elim (fun p ↦ XhatR p.1 s * XF p.2.1 s)
        (Sum.elim (fun l ↦ UR l s) (fun _ ↦ 1))) idx := rfl

/-- Column `s` of `coupledQuadOpInfOperator * coupledQuadOpInfDesign` evaluates the coupled
quadratic ROM vector field restricted to interface FOM subset `I`. -/
theorem col_coupledQuadOpInfOperator_mul_design {r nF kR τ : Type*} [Fintype r] [Fintype kR]
    (I : Finset nF) (ARR : Matrix r r ℝ) (ARI : Matrix r I ℝ) (HRRR : Matrix r (r × r) ℝ)
    (HRII : Matrix r (I × I) ℝ) (HRRI : Matrix r (r × I) ℝ) (BR : Matrix r kR ℝ) (cR : r → ℝ)
    (XhatR : Matrix r τ ℝ) (XF : Matrix nF τ ℝ) (UR : Matrix kR τ ℝ) (s : τ) :
    (coupledQuadOpInfOperator I ARR ARI HRRR HRII HRRI BR cR *
      coupledQuadOpInfDesign I XhatR XF UR).col s =
      coupledQuadRomField ARR ARI HRRR HRII HRRI BR cR (XhatR.col s)
        (restrictVec I (XF.col s)) (UR.col s) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, coupledQuadOpInfOperator_def,
    coupledQuadOpInfDesign_def, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, mul_one, coupledQuadRomField_apply, Matrix.mulVec, dotProduct,
    vecKron_apply, restrictVec_apply]; ring

/-- Local index type for the coupled quadratic sFOM row unknown vector `β_i` with `E_i = Q_i × Q_i`
and `G_i = Q_i × r`. -/
abbrev CoupledQuadSfomIdx {nF kF : Type*} (Qi : Finset nF) (r : Type*) (Li : Finset kF) :=
  ((Qi ⊕ r) ⊕ ((Qi × Qi) ⊕ (r × r))) ⊕ ((Qi × r) ⊕ (Li ⊕ Unit))

/-- Total unknown count
`Qi.card + card r + Qi.card ^ 2 + card r ^ 2 + Qi.card * card r + Li.card + 1`
of `Papers.«arxiv-2501.04400».CoupledQuadSfomIdx`. -/
theorem card_coupledQuadSfomIdx {nF kF : Type*} (Qi : Finset nF) (r : Type*) (Li : Finset kF)
    [Fintype r] :
    Fintype.card (CoupledQuadSfomIdx Qi r Li) =
      Qi.card + Fintype.card r + Qi.card ^ 2 + Fintype.card r ^ 2 +
        Qi.card * Fintype.card r + Li.card + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_unit, sq]; ring

/-- Coupled quadratic sFOM row stencil vector `β_i` packing
`[AFF_{i, Qi}, AFR_{i, :}, HFFF_{i, Qi×Qi}, HFRR_{i, :}, HFFR_{i, Qi×r}, BF_{i, Li}, cF_i]`. -/
def coupledQuadSfomStencil {nF r kF : Type*} (Qi : Finset nF) (Li : Finset kF)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (i : nF) : CoupledQuadSfomIdx Qi r Li → ℝ :=
  Sum.elim (Sum.elim (Sum.elim (restrictRow AFF i Qi) (AFR i))
      (Sum.elim (fun q : Qi × Qi ↦ HFFF i (q.1.1, q.2.1)) (HFRR i)))
    (Sum.elim (fun q : Qi × r ↦ HFFR i (q.1.1, q.2))
      (Sum.elim (restrictRow BF i Li) (fun _ ↦ cF i)))

theorem coupledQuadSfomStencil_def {nF r kF : Type*} (Qi : Finset nF) (Li : Finset kF)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (i : nF) :
    coupledQuadSfomStencil Qi Li AFF AFR HFFF HFRR HFFR BF cF i =
      Sum.elim (Sum.elim (Sum.elim (restrictRow AFF i Qi) (AFR i))
          (Sum.elim (fun q : Qi × Qi ↦ HFFF i (q.1.1, q.2.1)) (HFRR i)))
        (Sum.elim (fun q : Qi × r ↦ HFFR i (q.1.1, q.2))
          (Sum.elim (restrictRow BF i Li) (fun _ ↦ cF i))) := rfl

/-- Coupled quadratic sFOM row design matrix for degree of freedom `i`, gating the reduced-order
linear, quadratic, and bilinear cross blocks by the interface indicator `if i ∈ I then 1 else 0`. -/
noncomputable def coupledQuadSfomDesign {nF r kF τ : Type*} (Qi I : Finset nF) (Li : Finset kF)
    (i : nF) (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (UF : Matrix kF τ ℝ) :
    Matrix (CoupledQuadSfomIdx Qi r Li) τ ℝ := by
  classical
  exact Matrix.of fun idx s ↦
    let δ : ℝ := if i ∈ I then 1 else 0
    Sum.elim
      (Sum.elim (Sum.elim (fun j ↦ XF j.1 s) (fun j ↦ δ * XhatR j s))
        (Sum.elim (fun q ↦ XF q.1.1 s * XF q.2.1 s) (fun q ↦ δ * (XhatR q.1 s * XhatR q.2 s))))
      (Sum.elim (fun q ↦ δ * (XF q.1.1 s * XhatR q.2 s))
        (Sum.elim (fun l ↦ UF l.1 s) (fun _ ↦ 1))) idx

theorem coupledQuadSfomDesign_def {nF r kF τ : Type*} (Qi I : Finset nF) (Li : Finset kF)
    (i : nF) (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (UF : Matrix kF τ ℝ) :
    coupledQuadSfomDesign Qi I Li i XF XhatR UF = by
      classical
      exact Matrix.of fun idx s ↦
        let δ : ℝ := if i ∈ I then 1 else 0
        Sum.elim
          (Sum.elim (Sum.elim (fun j ↦ XF j.1 s) (fun j ↦ δ * XhatR j s))
            (Sum.elim (fun q ↦ XF q.1.1 s * XF q.2.1 s)
              (fun q ↦ δ * (XhatR q.1 s * XhatR q.2 s))))
          (Sum.elim (fun q ↦ δ * (XF q.1.1 s * XhatR q.2 s))
            (Sum.elim (fun l ↦ UF l.1 s) (fun _ ↦ 1))) idx := rfl

private lemma sum_prod_fst_mem_eq {α β : Type*} [Fintype α] [Fintype β] (S : Finset α)
    (f : α × β → ℝ) (hf : ∀ a ∉ S, ∀ b, f (a, b) = 0) :
    ∑ p : α × β, f p = ∑ p : S × β, f (p.1.1, p.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_coe_sort S (fun a ↦ ∑ b : β, f (a, b))]
  exact (Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦
    Finset.sum_eq_zero fun b _ ↦ hf a ha b).symm

/-- Exact rowwise evaluation of the coupled quadratic sFOM design under row-support and
interface-gating hypotheses. -/
theorem transpose_coupledQuadSfomDesign_mulVec_stencil {nF r kF τ : Type*} [Fintype nF]
    [Fintype r] [Fintype kF] (Qi I : Finset nF) (Li : Finset kF) (i : nF)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (UF : Matrix kF τ ℝ)
    (hAFF : ∀ j ∉ Qi, AFF i j = 0) (hAFR : i ∉ I → AFR i = 0)
    (hHFFF : ∀ p ∉ quadSupport Qi, HFFF i p = 0) (hHFRR : i ∉ I → HFRR i = 0)
    (hHFFR_supp : ∀ p : nF × r, p.1 ∉ Qi → HFFR i p = 0) (hHFFR_gate : i ∉ I → HFFR i = 0)
    (hBF : ∀ l ∉ Li, BF i l = 0) (s : τ) :
    ((coupledQuadSfomDesign Qi I Li i XF XhatR UF)ᵀ *ᵥ
        coupledQuadSfomStencil Qi Li AFF AFR HFFF HFRR HFFR BF cF i) s =
      coupledQuadFomField AFF AFR HFFF HFRR HFFR BF cF (XhatR.col s) (XF.col s) (UF.col s) i := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coupledQuadSfomDesign_def,
    coupledQuadSfomStencil_def, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, coupledQuadFomField_apply, restrictRow_apply, vecKron_apply]
  have hlin : (∑ j : Qi, XF j.1 s * AFF i j.1) = (AFF *ᵥ XF.col s) i := by
    rw [Finset.sum_coe_sort Qi (fun j ↦ XF j s * AFF i j)]
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [← Finset.sum_subset (Finset.subset_univ Qi) fun j _ hj ↦ by rw [hAFF j hj, zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hquadF : (∑ q : Qi × Qi, XF q.1.1 s * XF q.2.1 s * HFFF i (q.1.1, q.2.1)) =
      (HFFF *ᵥ vecKron (XF.col s) (XF.col s)) i := by
    simp only [Matrix.mulVec, dotProduct, vecKron_apply, Matrix.col_apply]
    rw [← Equiv.sum_comp (quadSupportEquiv Qi)]
    have hq_eq : (∑ p : quadSupport Qi, XF p.1.1 s * XF p.1.2 s * HFFF i (p.1.1, p.1.2)) =
        ∑ p ∈ quadSupport Qi, HFFF i p * (XF p.1 s * XF p.2 s) := by
      rw [Finset.sum_coe_sort (quadSupport Qi) (fun p ↦ XF p.1 s * XF p.2 s * HFFF i (p.1, p.2))]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    simp only [quadSupportEquiv_apply, Prod.mk.eta]
    rw [hq_eq, ← Finset.sum_subset (Finset.subset_univ (quadSupport Qi)) fun p _ hp ↦ by
      rw [hHFFF p hp, zero_mul]]
  have hinp : (∑ l : Li, UF l.1 s * BF i l.1) = (BF *ᵥ UF.col s) i := by
    rw [Finset.sum_coe_sort Li (fun l ↦ UF l s * BF i l)]
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [← Finset.sum_subset (Finset.subset_univ Li) fun l _ hl ↦ by rw [hBF l hl, zero_mul]]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hFR : (∑ j : r, (if i ∈ I then (1 : ℝ) else 0) * XhatR j s * AFR i j) =
      (AFR *ᵥ XhatR.col s) i := by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, Matrix.col_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · simp [hi, hAFR hi, Matrix.mulVec, dotProduct]
  have hFRR : (∑ q : r × r, (if i ∈ I then (1 : ℝ) else 0) *
        (XhatR q.1 s * XhatR q.2 s) * HFRR i q) =
      (HFRR *ᵥ vecKron (XhatR.col s) (XhatR.col s)) i := by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, vecKron_apply,
        Matrix.col_apply]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    · simp [hi, hHFRR hi, Matrix.mulVec, dotProduct]
  have hFFR : (∑ q : Qi × r, (if i ∈ I then (1 : ℝ) else 0) *
        (XF q.1.1 s * XhatR q.2 s) * HFFR i (q.1.1, q.2)) =
      (HFFR *ᵥ vecKron (XF.col s) (XhatR.col s)) i := by
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, vecKron_apply,
        Matrix.col_apply]
      rw [sum_prod_fst_mem_eq Qi (fun p ↦ HFFR i p * (XF p.1 s * XhatR p.2 s)) fun a ha b ↦ by
        rw [hHFFR_supp (a, b) ha, zero_mul]]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    · simp [hi, hHFFR_gate hi, Matrix.mulVec, dotProduct]
  rw [hlin, hquadF, hinp, hFR, hFRR, hFFR]
  simp only [Matrix.mulVec, dotProduct, vecKron_apply, Matrix.col_apply]; ring

/-- **Exact coupled quadratic OpInf recovery**: under interface support of `ARF`, `HRFF`, `HRRF` on
`I`, exact coupled quadratic ROM derivative data `dXhatR`, and full row rank of
`D_R = coupledQuadOpInfDesign I XhatR XF UR`, the Moore–Penrose estimator `dXhatR * D_R.pinv`
uniquely recovers the stacked coupled quadratic OpInf operator. -/
theorem pinv_coupledQuadOpInfDesign_eq {r nF kR τ : Type*} [Fintype r] [Fintype nF] [Fintype kR]
    [Fintype τ] (I : Finset nF) (ARR : Matrix r r ℝ) (ARF : Matrix r nF ℝ)
    (HRRR : Matrix r (r × r) ℝ) (HRFF : Matrix r (nF × nF) ℝ) (HRRF : Matrix r (r × nF) ℝ)
    (BR : Matrix r kR ℝ) (cR : r → ℝ) (XhatR : Matrix r τ ℝ) (XF : Matrix nF τ ℝ)
    (UR : Matrix kR τ ℝ) (dXhatR : Matrix r τ ℝ)
    (hARF : ∀ i j, j ∉ I → ARF i j = 0)
    (hHRFF : ∀ i p, p ∉ quadSupport I → HRFF i p = 0)
    (hHRRF : ∀ i (p : r × nF), p.2 ∉ I → HRRF i p = 0)
    (hdX : ∀ s : τ, dXhatR.col s =
      coupledQuadRomField ARR ARF HRRR HRFF HRRF BR cR (XhatR.col s) (XF.col s) (UR.col s))
    (hD : Function.Injective (coupledQuadOpInfDesign I XhatR XF UR)ᵀ.mulVec) :
    dXhatR * (coupledQuadOpInfDesign I XhatR XF UR).pinv =
      coupledQuadOpInfOperator I ARR (ARF.submatrix id Subtype.val) HRRR
        (Matrix.of fun i (q : I × I) ↦ HRFF i (q.1.1, q.2.1))
        (Matrix.of fun i (q : r × I) ↦ HRRF i (q.1, q.2.1)) BR cR := by
  let D := coupledQuadOpInfDesign I XhatR XF UR
  let O := coupledQuadOpInfOperator I ARR (ARF.submatrix id Subtype.val) HRRR
    (Matrix.of fun i (q : I × I) ↦ HRFF i (q.1.1, q.2.1))
    (Matrix.of fun i (q : r × I) ↦ HRRF i (q.1, q.2.1)) BR cR
  have hOD : O * D = dXhatR := by
    ext j s
    have hcol := congrFun (col_coupledQuadOpInfOperator_mul_design I ARR
      (ARF.submatrix id Subtype.val) HRRR
      (Matrix.of fun i (q : I × I) ↦ HRFF i (q.1.1, q.2.1))
      (Matrix.of fun i (q : r × I) ↦ HRRF i (q.1, q.2.1)) BR cR XhatR XF UR s) j
    have h1 := congrFun (mulVec_eq_submatrix_mulVec_restrictVec I ARF (XF.col s) hARF) j
    have h2 : ((Matrix.of fun i (q : I × I) ↦ HRFF i (q.1.1, q.2.1)) *ᵥ
        vecKron (restrictVec I (XF.col s)) (restrictVec I (XF.col s))) j =
        (HRFF *ᵥ vecKron (XF.col s) (XF.col s)) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, vecKron_apply, restrictVec_apply]
      rw [← Equiv.sum_comp (quadSupportEquiv I)]
      simp only [quadSupportEquiv_apply]
      rw [Finset.sum_coe_sort (quadSupport I)
        (fun p ↦ HRFF j (p.1, p.2) * (XF.col s p.1 * XF.col s p.2))]
      exact Finset.sum_subset (Finset.subset_univ (quadSupport I)) fun p _ hp ↦ by
        rw [hHRFF j p hp, zero_mul]
    have h3 : ((Matrix.of fun i (q : r × I) ↦ HRRF i (q.1, q.2.1)) *ᵥ
        vecKron (XhatR.col s) (restrictVec I (XF.col s))) j =
        (HRRF *ᵥ vecKron (XhatR.col s) (XF.col s)) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, vecKron_apply, restrictVec_apply]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_coe_sort I (fun l ↦ HRRF j (k, l) * (XhatR.col s k * XF.col s l))]
      exact Finset.sum_subset (Finset.subset_univ I) fun l _ hl ↦ by
        rw [hHRRF j (k, l) hl, zero_mul]
    change (O * D).col s j = dXhatR.col s j
    rw [hcol, hdX s, coupledQuadRomField_apply, coupledQuadRomField_apply, ← h1, h2, h3]
  have hmin : ∀ O', opInfObjective O D dXhatR ≤ opInfObjective O' D dXhatR := fun O' ↦ by
    rw [opInfObjective_eq_zero_iff.mpr hOD]; exact opInfObjective_nonneg O' D dXhatR
  exact ((forall_opInfObjective_le_iff_eq_mul_pinv hD dXhatR O).mp hmin).symm

/-- **Exact coupled quadratic sFOM row recovery**: under row-support and interface-gating hypotheses
and full row rank of `D_F = coupledQuadSfomDesign Qi I Li i XF XhatR UF`, the Moore–Penrose
estimator `(D_Fᵀ).pinv *ᵥ dXF i` uniquely recovers `coupledQuadSfomStencil`. -/
theorem pinv_coupledQuadSfomDesign_eq {nF r kF τ : Type*} [Fintype nF] [Fintype r] [Fintype kF]
    [Fintype τ] (Qi I : Finset nF) (Li : Finset kF) (i : nF)
    (AFF : Matrix nF nF ℝ) (AFR : Matrix nF r ℝ) (HFFF : Matrix nF (nF × nF) ℝ)
    (HFRR : Matrix nF (r × r) ℝ) (HFFR : Matrix nF (nF × r) ℝ) (BF : Matrix nF kF ℝ)
    (cF : nF → ℝ) (XF : Matrix nF τ ℝ) (XhatR : Matrix r τ ℝ) (UF : Matrix kF τ ℝ)
    (dXF : Matrix nF τ ℝ)
    (hAFF : ∀ j ∉ Qi, AFF i j = 0) (hAFR : i ∉ I → AFR i = 0)
    (hHFFF : ∀ p ∉ quadSupport Qi, HFFF i p = 0) (hHFRR : i ∉ I → HFRR i = 0)
    (hHFFR_supp : ∀ p : nF × r, p.1 ∉ Qi → HFFR i p = 0) (hHFFR_gate : i ∉ I → HFFR i = 0)
    (hBF : ∀ l ∉ Li, BF i l = 0)
    (hdX : ∀ s : τ, dXF i s =
      coupledQuadFomField AFF AFR HFFF HFRR HFFR BF cF (XhatR.col s) (XF.col s) (UF.col s) i)
    (hD : Function.Injective (coupledQuadSfomDesign Qi I Li i XF XhatR UF)ᵀ.mulVec) :
    ((coupledQuadSfomDesign Qi I Li i XF XhatR UF)ᵀ).pinv *ᵥ dXF i =
      coupledQuadSfomStencil Qi Li AFF AFR HFFF HFRR HFFR BF cF i := by
  let D := coupledQuadSfomDesign Qi I Li i XF XhatR UF
  let β := coupledQuadSfomStencil Qi Li AFF AFR HFFF HFRR HFFR BF cF i
  have hDβ : Dᵀ *ᵥ β = dXF i := by
    ext s; rw [hdX s]
    exact transpose_coupledQuadSfomDesign_mulVec_stencil Qi I Li i AFF AFR HFFF HFRR HFFR BF cF
      XF XhatR UF hAFF hAFR hHFFF hHFRR hHFFR_supp hHFFR_gate hBF s
  have hmin : ∀ β', sfomRowObjective D (dXF i) β ≤ sfomRowObjective D (dXF i) β' := fun β' ↦ by
    rw [sfomRowObjective_eq_zero_iff.mpr hDβ]; exact sfomRowObjective_nonneg D (dXF i) β'
  exact ((forall_sfomRowObjective_le_iff_eq_pinv_mulVec hD (dXF i) β).mp hmin).symm

/-- Upper-triangular symmetric Kronecker index subtype `{(j₁, j₂) | j₁ ≤ j₂}` on `Fin m`. -/
abbrev SymQuadIdx (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}

/-- Cardinality of `SymQuadIdx m` equals `m * (m + 1) / 2`. -/
theorem card_symQuadIdx (m : ℕ) : Fintype.card (SymQuadIdx m) = m * (m + 1) / 2 := by
  have heq : (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2)).card =
      ∑ a : Fin m, (Finset.univ.filter (fun b : Fin m ↦ a ≤ b)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simpa using h) (fun ⟨a, b⟩ hab ↦ ?_)
    · simpa using hp
    · exact ⟨(a, b), by simpa using hab, rfl⟩
  have hsum : (∑ a : Fin m, (Finset.univ.filter (fun b : Fin m ↦ a ≤ b)).card) =
      ∑ a : Fin m, (m - a.1) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hbij : (Finset.univ.filter (fun b : Fin m ↦ a ≤ b)).card = (Finset.Ico a.1 m).card := by
      refine Finset.card_bij (fun b _ ↦ b.1) (fun b hb ↦ ?_)
        (fun b₁ _ b₂ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_Ico.mpr ⟨hb, b.2⟩
      · obtain ⟨hak, hkm⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, hkm⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
          (Fin.le_def.mpr hak), rfl⟩
    rw [hbij, Nat.card_Ico]
  have hnat : (∑ a : Fin m, (m - a.1)) = m * (m + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ m - k) m]
    have hrev : ∀ n : ℕ, ∑ k ∈ Finset.range n, (n - k) = ∑ k ∈ Finset.range (n + 1), k := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ]; simp only [Nat.sub_zero]
        have hstep : ∑ x ∈ Finset.range k, (k + 1 - (x + 1)) = ∑ x ∈ Finset.range k, (k - x) :=
          Finset.sum_congr rfl fun x _ ↦ Nat.succ_sub_succ_eq_sub k x
        rw [hstep, ih, Finset.sum_range_succ]
    rw [hrev m]
    have hmul := Finset.sum_range_id_mul_two (m + 1)
    simp only [Nat.add_sub_cancel] at hmul
    rw [← Nat.mul_div_cancel (∑ k ∈ Finset.range (m + 1), k) Nat.zero_lt_two, hmul, Nat.mul_comm]
  rw [Fintype.card_subtype, heq, hsum, hnat]

/-- Compressed quadratic operator summing off-diagonal symmetric Kronecker pairs `(j₁, j₂)` and
`(j₂, j₁)` onto `SymQuadIdx m`. -/
def compressQuadMatrix {ρ : Type*} {m : ℕ} (H : Matrix ρ (Fin m × Fin m) ℝ) :
    Matrix ρ (SymQuadIdx m) ℝ :=
  Matrix.of fun i p ↦ if p.1.1 = p.1.2 then H i p.1 else H i p.1 + H i p.1.swap

/-- Definitional expansion of `Papers.«arxiv-2501.04400».compressQuadMatrix`. -/
theorem compressQuadMatrix_def {ρ : Type*} {m : ℕ} (H : Matrix ρ (Fin m × Fin m) ℝ) :
    compressQuadMatrix H =
      Matrix.of fun i p ↦ if p.1.1 = p.1.2 then H i p.1 else H i p.1 + H i p.1.swap := rfl

/-- **Exact symmetric Kronecker deduplication identity**: for every `z : Fin m → ℝ`,
`H *ᵥ vecKron z z = compressQuadMatrix H *ᵥ (fun p : SymQuadIdx m ↦ z p.1.1 * z p.1.2)`. -/
theorem compressQuadMatrix_mulVec_eq {ρ : Type*} {m : ℕ} (H : Matrix ρ (Fin m × Fin m) ℝ)
    (z : Fin m → ℝ) :
    H *ᵥ vecKron z z = compressQuadMatrix H *ᵥ (fun p : SymQuadIdx m ↦ z p.1.1 * z p.1.2) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, vecKron_apply, compressQuadMatrix_def, Matrix.of_apply]
  have hsplit : (∑ p : Fin m × Fin m, H i p * (z p.1 * z p.2)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 = p.2), H i p * (z p.1 * z p.2)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (H i p + H i p.swap) * (z p.1 * z p.2)) := by
    have hltgt : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
        H i p * (z p.1 * z p.2)) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
          H i p * (z p.1 * z p.2)) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1),
          H i p * (z p.1 * z p.2)) := by
      have hset : Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
          Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt
      rw [hset, Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2)]
    have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1),
        H i p * (z p.1 * z p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
          H i p.swap * (z p.1 * z p.2) :=
      Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨p.swap, by simpa using hp, by ext <;> rfl⟩)
        (fun p _ ↦ by simp [Prod.swap, mul_comm (z p.1) (z p.2)])
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : Fin m × Fin m ↦ p.1 = p.2), hltgt, hswap, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hrhs : (∑ p : SymQuadIdx m,
      (if p.1.1 = p.1.2 then H i p.1 else H i p.1 + H i p.1.swap) * (z p.1.1 * z p.1.2)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 = p.2), H i p * (z p.1 * z p.2)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (H i p + H i p.swap) * (z p.1 * z p.2)) := by
    have hsub : (∑ p : SymQuadIdx m,
        (if p.1.1 = p.1.2 then H i p.1 else H i p.1 + H i p.1.swap) * (z p.1.1 * z p.1.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2),
          (if p.1 = p.2 then H i p else H i p + H i p.swap) * (z p.1 * z p.2) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2))
        (fun p ↦ (if p.1 = p.2 then H i p else H i p + H i p.swap) * (z p.1 * z p.2))]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1, by simpa using p.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun p _ ↦ ⟨⟨p.1, (Finset.mem_filter.mp p.2).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≤ p.2))
      (p := fun p : Fin m × Fin m ↦ p.1 = p.2)]
    congr 1
    · simp only [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
        by_cases h : x.1 = x.2 <;> simp [h]
    · simp only [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : x.1 ≤ x.2 <;> by_cases h2 : x.1 = x.2
      · simp [h2]
      · have hlt : x.1 < x.2 := lt_of_le_of_ne h1 h2; simp [h1, h2, hlt]
      · have hnlt : ¬ x.1 < x.2 := fun h ↦ h1 (le_of_lt h); simp [h1, hnlt]
      · have hnlt : ¬ x.1 < x.2 := fun h ↦ h1 (le_of_lt h); simp [h1, hnlt]
  rw [hsplit, hrhs]

end QuadraticCoupledSystem

/-! ### 4. ROM/FOM interface overlap post-processing interpolation -/

section OverlapInterpolation

/-- Normalized linear blending weight `(z - a) / (b - a)` across `[a, b]`. -/
noncomputable def overlapWeight (a b z : ℝ) : ℝ := (z - a) / (b - a)
theorem overlapWeight_def (a b z : ℝ) : overlapWeight a b z = (z - a) / (b - a) := rfl
@[simp, grind =] theorem overlapWeight_left (a b : ℝ) : overlapWeight a b a = 0 := by
  simp [overlapWeight_def]
@[simp, grind =] theorem overlapWeight_right {a b : ℝ} (hab : a < b) :
    overlapWeight a b b = 1 := by simp [overlapWeight_def, div_self (sub_ne_zero.mpr hab.ne')]

/-- Nonnegativity and unit upper bound `0 ≤ overlapWeight a b z ≤ 1` for `z ∈ [a, b]`. -/
theorem overlapWeight_mem_Icc {a b z : ℝ} (hab : a < b) (hz : z ∈ Set.Icc a b) :
    0 ≤ overlapWeight a b z ∧ overlapWeight a b z ≤ 1 := by
  have hden : 0 < b - a := sub_pos.mpr hab
  refine ⟨div_nonneg (sub_nonneg.mpr hz.1) hden.le, ?_⟩
  rw [overlapWeight_def, div_le_one hden]; linarith [hz.2]

/-- Weighted linear combination `(1 - w(z)) • uR z + w(z) • uF z` across `[a, b]`. -/
noncomputable def overlapFieldBlend {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a b : ℝ)
    (uR uF : ℝ → E) (z : ℝ) : E :=
  (1 - overlapWeight a b z) • uR z + overlapWeight a b z • uF z
theorem overlapFieldBlend_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a b : ℝ) (uR uF : ℝ → E)
    (z : ℝ) :
    overlapFieldBlend a b uR uF z = (1 - overlapWeight a b z) • uR z + overlapWeight a b z • uF z :=
  rfl
@[simp, grind =] theorem overlapFieldBlend_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (uR uF : ℝ → E) : overlapFieldBlend a b uR uF a = uR a := by
  simp [overlapFieldBlend_def]
@[simp, grind =] theorem overlapFieldBlend_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a < b) (uR uF : ℝ → E) : overlapFieldBlend a b uR uF b = uF b := by
  simp [overlapFieldBlend_def, overlapWeight_right hab]

/-- Endpoint linear interpolant `(1 - w(z)) • vRa + w(z) • vFb` on `[a, b]`. -/
noncomputable def overlapEndpointInterp {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a b : ℝ)
    (vRa vFb : E) (z : ℝ) : E :=
  (1 - overlapWeight a b z) • vRa + overlapWeight a b z • vFb
theorem overlapEndpointInterp_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a b : ℝ) (vRa vFb : E)
    (z : ℝ) :
    overlapEndpointInterp a b vRa vFb z =
      (1 - overlapWeight a b z) • vRa + overlapWeight a b z • vFb := rfl
@[simp, grind =] theorem overlapEndpointInterp_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : ℝ) (vRa vFb : E) : overlapEndpointInterp a b vRa vFb a = vRa := by
  simp [overlapEndpointInterp_def]
@[simp, grind =] theorem overlapEndpointInterp_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (hab : a < b) (vRa vFb : E) : overlapEndpointInterp a b vRa vFb b = vFb := by
  simp [overlapEndpointInterp_def, overlapWeight_right hab]

/-- 2D bilinear overlap interpolant on `[a₁, b₁] × [a₂, b₂]` using tensor-product weights
`(1 - w₁)(1 - w₂)`, `w₁(1 - w₂)`, `(1 - w₁)w₂`, `w₁w₂`. -/
noncomputable def overlapBilinearInterp {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a₁ b₁ a₂ b₂ : ℝ)
    (v₀₀ v₁₀ v₀₁ v₁₁ : E) (z₁ z₂ : ℝ) : E :=
  let w₁ := overlapWeight a₁ b₁ z₁
  let w₂ := overlapWeight a₂ b₂ z₂
  ((1 - w₁) * (1 - w₂)) • v₀₀ + (w₁ * (1 - w₂)) • v₁₀ +
    ((1 - w₁) * w₂) • v₀₁ + (w₁ * w₂) • v₁₁

/-- Definitional expansion of `Papers.«arxiv-2501.04400».overlapBilinearInterp`. -/
theorem overlapBilinearInterp_def {E : Type*} [AddCommMonoid E] [SMul ℝ E] (a₁ b₁ a₂ b₂ : ℝ)
    (v₀₀ v₁₀ v₀₁ v₁₁ : E) (z₁ z₂ : ℝ) :
    overlapBilinearInterp a₁ b₁ a₂ b₂ v₀₀ v₁₀ v₀₁ v₁₁ z₁ z₂ =
      ((1 - overlapWeight a₁ b₁ z₁) * (1 - overlapWeight a₂ b₂ z₂)) • v₀₀ +
        (overlapWeight a₁ b₁ z₁ * (1 - overlapWeight a₂ b₂ z₂)) • v₁₀ +
        ((1 - overlapWeight a₁ b₁ z₁) * overlapWeight a₂ b₂ z₂) • v₀₁ +
        (overlapWeight a₁ b₁ z₁ * overlapWeight a₂ b₂ z₂) • v₁₁ := rfl

@[simp] theorem overlapBilinearInterp_corners {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (v₀₀ v₁₀ v₀₁ v₁₁ : E) :
    overlapBilinearInterp a₁ b₁ a₂ b₂ v₀₀ v₁₀ v₀₁ v₁₁ a₁ a₂ = v₀₀ ∧
      overlapBilinearInterp a₁ b₁ a₂ b₂ v₀₀ v₁₀ v₀₁ v₁₁ b₁ a₂ = v₁₀ ∧
      overlapBilinearInterp a₁ b₁ a₂ b₂ v₀₀ v₁₀ v₀₁ v₁₁ a₁ b₂ = v₀₁ ∧
      overlapBilinearInterp a₁ b₁ a₂ b₂ v₀₀ v₁₀ v₀₁ v₁₁ b₁ b₂ = v₁₁ := by
  simp [overlapBilinearInterp_def, overlapWeight_right h₁, overlapWeight_right h₂]

/-- Smoothness (`ContDiffOn ℝ m`) of `overlapWeight a b` on any set `s`. -/
theorem overlapWeight_contDiffOn (a b : ℝ) (m : ℕ∞ω) (s : Set ℝ) :
    ContDiffOn ℝ m (overlapWeight a b) s :=
  (((contDiff_id.sub contDiff_const).div_const (b - a))).contDiffOn

/-- **Smoothness preservation on `[a, b]`**: if `uR` and `uF` are `ContDiffOn ℝ m` on `[a, b]`,
then so is `overlapFieldBlend a b uR uF`. -/
theorem overlapFieldBlend_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {m : ℕ∞ω} {uR uF : ℝ → E} (huR : ContDiffOn ℝ m uR (Set.Icc a b))
    (huF : ContDiffOn ℝ m uF (Set.Icc a b)) :
    ContDiffOn ℝ m (overlapFieldBlend a b uR uF) (Set.Icc a b) :=
  ((contDiffOn_const.sub (overlapWeight_contDiffOn a b m _)).smul huR).add
    ((overlapWeight_contDiffOn a b m _).smul huF)

/-- **Global continuity of the spliced composite prediction**: splicing `uR` on `(-∞, a]`,
`overlapFieldBlend a b uR uF` on `[a, b]`, and `uF` on `[b, ∞)` is globally continuous on `ℝ`
whenever `a < b`, `uR` is continuous on `(-∞, b]`, and `uF` is continuous on `[a, ∞)`. -/
theorem continuous_overlapComposite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {uR uF : ℝ → E}
    (huR : ContinuousOn uR (Set.Iic b)) (huF : ContinuousOn uF (Set.Ici a)) :
    Continuous (fun z : ℝ ↦
      if z ≤ a then uR z else if z ≤ b then overlapFieldBlend a b uR uF z else uF z) := by
  have hblend_cont : ContinuousOn (overlapFieldBlend a b uR uF) (Set.Icc a b) :=
    ((continuousOn_const.sub (overlapWeight_contDiffOn a b 0 _).continuousOn).smul
      (huR.mono Set.Icc_subset_Iic_self)).add
      ((overlapWeight_contDiffOn a b 0 _).continuousOn.smul (huF.mono Set.Icc_subset_Ici_self))
  have hright_on : ContinuousOn (fun z : ℝ ↦ if z ≤ b then overlapFieldBlend a b uR uF z else uF z)
      (Set.Ici a) := by
    let s1 : Set ℝ := Set.Icc a b; let s2 : Set ℝ := Set.Ici b
    have hs1 : IsClosed s1 := isClosed_Icc; have hs2 : IsClosed s2 := isClosed_Ici
    have hunion : Set.Ici a ⊆ s1 ∪ s2 := fun z hz ↦ by
      by_cases hzb : z ≤ b
      · exact Or.inl ⟨hz, hzb⟩
      · exact Or.inr (le_of_not_ge hzb)
    refine (ContinuousOn.union_of_isClosed (f := fun z ↦
        if z ≤ b then overlapFieldBlend a b uR uF z else uF z) ?_ ?_ hs1 hs2).mono hunion
    · refine hblend_cont.congr fun z hz ↦ ?_; simp [hz.2]
    · refine (huF.mono (fun z hz ↦ le_trans hab.le hz)).congr fun z hz ↦ ?_
      by_cases hzb : z ≤ b
      · have hzb_eq : z = b := le_antisymm hzb hz; simp [hzb_eq, overlapFieldBlend_right hab]
      · simp [hzb]
  refine continuous_if_le continuous_id continuous_const (huR.mono (Set.Iic_subset_Iic.mpr hab.le))
    hright_on ?_
  intro z hz; have hz_eq : z = a := hz; rw [hz_eq]; simp [hab.le, overlapFieldBlend_left]

/-- Pointwise convex error bound on `[a, b]` for `overlapFieldBlend`. -/
theorem norm_overlapFieldBlend_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (uR uF uTrue : ℝ → E) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    ‖overlapFieldBlend a b uR uF z - uTrue z‖ ≤
        (1 - overlapWeight a b z) * ‖uR z - uTrue z‖ +
          overlapWeight a b z * ‖uF z - uTrue z‖ ∧
      ‖overlapFieldBlend a b uR uF z - uTrue z‖ ≤ max ‖uR z - uTrue z‖ ‖uF z - uTrue z‖ := by
  obtain ⟨hw0, hw1⟩ := overlapWeight_mem_Icc hab hz
  have h1w : 0 ≤ 1 - overlapWeight a b z := sub_nonneg.mpr hw1
  have hsub : overlapFieldBlend a b uR uF z - uTrue z =
      (1 - overlapWeight a b z) • (uR z - uTrue z) + overlapWeight a b z • (uF z - uTrue z) := by
    rw [overlapFieldBlend_def]; module
  have hconv : ‖overlapFieldBlend a b uR uF z - uTrue z‖ ≤
      (1 - overlapWeight a b z) * ‖uR z - uTrue z‖ + overlapWeight a b z * ‖uF z - uTrue z‖ := by
    rw [hsub]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h1w, Real.norm_of_nonneg hw0]
  refine ⟨hconv, hconv.trans ?_⟩
  have hm1 := mul_le_mul_of_nonneg_left (le_max_left ‖uR z - uTrue z‖ ‖uF z - uTrue z‖) h1w
  have hm2 := mul_le_mul_of_nonneg_left (le_max_right ‖uR z - uTrue z‖ ‖uF z - uTrue z‖) hw0
  linarith

/-- Concrete `Fin 2` non-vacuity witness for coupled linear OpInf recovery. -/
theorem exists_coupled_linear_recovery_fin_two :
    ∃ (I : Finset (Fin 2)) (ARR : Matrix (Fin 2) (Fin 2) ℝ) (ARF : Matrix (Fin 2) (Fin 2) ℝ)
      (XhatR XF dXhatR : Matrix (Fin 2) (Fin 4) ℝ),
      (∀ i j, j ∉ I → ARF i j = 0) ∧
      (∀ s, dXhatR.col s = coupledLinearRomField ARR ARF (XhatR.col s) (XF.col s)) ∧
      Function.Injective (coupledLinOpInfDesign XhatR XF I)ᵀ.mulVec ∧
      dXhatR * (coupledLinOpInfDesign XhatR XF I).pinv =
        coupledLinOpInfOperator I ARR (ARF.submatrix id Subtype.val) := by
  let I : Finset (Fin 2) := {0}
  let ARR : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ARF : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let XhatR : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]
  let XF : Matrix (Fin 2) (Fin 4) ℝ := !![0, 0, 1, 0; 0, 0, 0, 1]
  let dXhatR : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i s ↦
    coupledLinearRomField ARR ARF (XhatR.col s) (XF.col s) i
  have hARF : ∀ i j, j ∉ I → ARF i j = 0 := fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [I, ARF]
  have hdX : ∀ s, dXhatR.col s = coupledLinearRomField ARR ARF (XhatR.col s) (XF.col s) :=
    fun s ↦ by ext i; rfl
  have hD : Function.Injective (coupledLinOpInfDesign XhatR XF I)ᵀ.mulVec := by
    intro v w hvw
    have h0 := congrFun hvw 0; have h1 := congrFun hvw 1; have h2 := congrFun hvw 2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, coupledLinOpInfDesign_apply_inl, coupledLinOpInfDesign_apply_inr,
      Finset.univ_eq_attach, Finset.sum_attach_eq_sum_dite] at h0 h1 h2
    have hv0 : v (Sum.inl 0) = w (Sum.inl 0) := by simpa [XhatR, XF, I] using h0
    have hv1 : v (Sum.inl 1) = w (Sum.inl 1) := by simpa [XhatR, XF, I] using h1
    have hv2 : v (Sum.inr ⟨0, Finset.mem_singleton_self 0⟩) =
        w (Sum.inr ⟨0, Finset.mem_singleton_self 0⟩) := by simpa [XhatR, XF, I] using h2
    ext x; rcases x with i | ⟨j, hj⟩
    · fin_cases i
      · exact hv0
      · exact hv1
    · have hj0 : j = 0 := by simpa [I] using hj
      subst hj0; exact hv2
  exact ⟨I, ARR, ARF, XhatR, XF, dXhatR, hARF, hdX, hD,
    pinv_coupledLinOpInfDesign_eq I ARR ARF XhatR XF dXhatR hARF hdX hD⟩

end OverlapInterpolation

end Papers.arxiv_2501_04400
