module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Arnold Bruna, "Schur-Convex
   Curvature on Dihedral Exponential Families and the Golden-Ratio Stationary Point",
   arXiv:2510.20845 (v1), https://arxiv.org/abs/2510.20845. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20845.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Variational Schur Representation, Matrix Convexity, and Dihedral Decoupling

This module formalizes Sections 2, 3, and 4 of Michael Arnold Bruna, *"Schur-Convex Curvature
on Dihedral Exponential Families and the Golden-Ratio Stationary Point"* (`arXiv:2510.20845v1`):

1. **Variational Schur representation (Lemma 4.1)**: exact completion of squares
   `schurQuadraticForm_eq_add_sq`, Loewner lower bound `schurComplementBlock_le_schurQuadraticForm`,
   attainment and uniqueness at `Y_⋆ = -H_{OO}⁻¹ H_{OB}`, greatest-lower-bound characterization
   `isGLB_schurQuadraticForm`, and variational infimum formula `schurCurvature_eq_sInf_trace`.
2. **PSD weight matrix and trace linearization (Lemma 4.2)**: block decomposition
   `psdWeightMatrix_eq_fromBlocks`, positive semidefiniteness `psdWeightMatrix_posSemidef`, trace
   pairings `trace_mul_psdWeightMatrix` and `trace_transpose_mul_psdWeightMatrix`, and
   nonnegativity `trace_mul_psdWeightMatrix_nonneg`.
3. **Matrix convexity of PSD exponential sums (Proposition 4.3)**: `psdExpSum_matrix_convex` and
   `psdExpSum_matrix_convexOn`.
4. **Decoupled convexity and strict convexity**: `schurCurvature_eq_trace_bb_of_offDiag_zero`,
   `schurCurvature_convexOn_of_offDiag_zero`, `schurCurvature_strictConvexOn_of_offDiag_zero`, and
   the compact-interval second-derivative lower bound
   `schurCurvature_second_deriv_ge_on_Icc_of_offDiag_zero`.
5. **Canonical `D_N`-equivariance and automatic `B ⊕ O` decoupling (Section 2, Theorem 3.1,
   Lemma 4.4)**: algebraic closure of `IsDihedralEquivariantMatrix`, equivalence with symmetric
   circulant matrices, characterizations of `collectiveSubspace` and `bandSubspace`, automatic
   vanishing `dihedralBlockBO_eq_zero_of_equivariant` and `dihedralBlockOB_eq_zero_of_equivariant`,
   positivity preservation `dihedralBlockBB_posSemidef` and `dihedralBlockOO_posDef_of_posDef`,
   convexity (`dihedralSchurCurvature_convexOn`) and strict convexity
   (`dihedralSchurCurvature_strictConvexOn`), and the compact-interval second-derivative lower
   bound `dihedralSchurCurvature_second_deriv_ge_on_Icc`.
-/

public section

namespace Papers.arxiv_2510_20845

open Matrix
open scoped InnerProductSpace MatrixOrder Real

/-! ### 1. Variational Schur Representation (Lemma 4.1) -/

section VariationalSchur

/-- Completing the square for the matrix quadratic form `schurQuadraticForm` around
`Y_⋆ = -H_{OO}⁻¹ H_{OB}` when `H_{OB} = H_{BO}ᵀ` and `H_{OO} ≻ 0` (Lemma 4.1). -/
theorem schurQuadraticForm_eq_add_sq {m n : Type*} [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) (Y : Matrix n m ℝ) :
    schurQuadraticForm H_BB H_BO H_OB H_OO Y =
      schurComplementBlock H_BB H_BO H_OB H_OO +
        (Y - schurMinimizer H_OB H_OO)ᵀ * H_OO * (Y - schurMinimizer H_OB H_OO) := by
  have hOO_symm : H_OO.IsSymm := isHermitian_iff_isSymm.mp hOO.isHermitian
  have hOO_det : IsUnit H_OO.det := (Matrix.isUnit_iff_isUnit_det H_OO).mp hOO.isUnit
  have hOO_inv_symm : (H_OO⁻¹)ᵀ = H_OO⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hOO_symm.eq]
  have h_sub : Y - schurMinimizer H_OB H_OO = Y + H_OO⁻¹ * H_OB := by
    simp only [schurMinimizer_def, sub_neg_eq_add]
  rw [h_sub, Matrix.transpose_add, Matrix.transpose_mul, hOO_inv_symm, hOB,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_assoc H_BO H_OO⁻¹ H_OO,
    Matrix.nonsing_inv_mul H_OO hOO_det, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.mul_assoc Yᵀ H_OO (H_OO⁻¹ * H_BOᵀ), ← Matrix.mul_assoc H_OO H_OO⁻¹ H_BOᵀ,
    Matrix.mul_nonsing_inv H_OO hOO_det, Matrix.one_mul]
  simp only [schurQuadraticForm_def, schurComplementBlock_def, sub_eq_add_neg, Matrix.mul_assoc]
  abel

/-- Loewner lower bound
`H_{BB} - H_{BO} H_{OO}⁻¹ H_{OB} ≤ H_{BB} + H_{BO} Y + Yᵀ H_{OB} + Yᵀ H_{OO} Y`
for every `Y` when `H_{OB} = H_{BO}ᵀ` and `H_{OO} ≻ 0` (Lemma 4.1). -/
theorem schurComplementBlock_le_schurQuadraticForm {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq n] (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ)
    {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) (Y : Matrix n m ℝ) :
    schurComplementBlock H_BB H_BO H_OB H_OO ≤ schurQuadraticForm H_BB H_BO H_OB H_OO Y := by
  rw [schurQuadraticForm_eq_add_sq H_BB H_BO hOB hOO Y, Matrix.le_iff, add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hOO.posSemidef.conjTranspose_mul_mul_same (Y - schurMinimizer H_OB H_OO)

/-- Exact attainment of the Schur complement at `Y_⋆ = -H_{OO}⁻¹ H_{OB}` (Lemma 4.1). -/
theorem schurQuadraticForm_minimizer {m n : Type*} [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) :
    schurQuadraticForm H_BB H_BO H_OB H_OO (schurMinimizer H_OB H_OO) =
      schurComplementBlock H_BB H_BO H_OB H_OO := by
  rw [schurQuadraticForm_eq_add_sq H_BB H_BO hOB hOO, sub_self,
    Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Uniqueness of the variational minimizer: equality in the Loewner bound holds if and only if
`Y = Y_⋆ = -H_{OO}⁻¹ H_{OB}` when `H_{OO} ≻ 0` (Lemma 4.1). -/
theorem schurQuadraticForm_eq_schurComplementBlock_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) (Y : Matrix n m ℝ) :
    schurQuadraticForm H_BB H_BO H_OB H_OO Y = schurComplementBlock H_BB H_BO H_OB H_OO ↔
      Y = schurMinimizer H_OB H_OO := by
  rw [schurQuadraticForm_eq_add_sq H_BB H_BO hOB hOO Y, add_eq_left]
  refine ⟨fun hZ ↦ ?_, fun hY ↦ by rw [hY, sub_self, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.zero_mul]⟩
  have hOO_symm : H_OO.IsSymm := isHermitian_iff_isSymm.mp hOO.isHermitian
  rw [← sub_eq_zero]
  ext i j
  have hcol : (fun r ↦ (Y - schurMinimizer H_OB H_OO) r j) = 0 := by
    by_contra hne
    have hpos := hOO.dotProduct_mulVec_pos hne
    have hzero : (star fun r ↦ (Y - schurMinimizer H_OB H_OO) r j) ⬝ᵥ
        (H_OO *ᵥ fun r ↦ (Y - schurMinimizer H_OB H_OO) r j) = 0 := by
      have hentry := congrFun₂ hZ j j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        Finset.sum_mul] at hentry
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_).trans hentry
      have hrs : H_OO r s = H_OO s r := by
        simpa only [Matrix.transpose_apply] using congrFun₂ hOO_symm.eq s r
      rw [hrs]
      ring
    linarith
  exact congrFun hcol i

/-- Greatest-lower-bound characterization of `schurComplementBlock` in the Loewner order
(Lemma 4.1). -/
theorem isGLB_schurQuadraticForm {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) :
    IsGLB (Set.range (schurQuadraticForm H_BB H_BO H_OB H_OO))
      (schurComplementBlock H_BB H_BO H_OB H_OO) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨Y, rfl⟩
    exact schurComplementBlock_le_schurQuadraticForm H_BB H_BO hOB hOO Y
  · intro M hM
    exact (schurQuadraticForm_minimizer H_BB H_BO hOB hOO) ▸
      hM ⟨schurMinimizer H_OB H_OO, rfl⟩

/-- Variational infimum formula for the band-normalized Schur curvature (Lemma 4.1). -/
theorem schurCurvature_eq_sInf_trace {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) :
    schurCurvature H_BB H_BO H_OB H_OO =
      sInf (Set.range fun Y ↦
        (schurQuadraticForm H_BB H_BO H_OB H_OO Y).trace / (Fintype.card m : ℝ)) := by
  refine (IsLeast.csInf_eq (s := Set.range fun Y ↦
      (schurQuadraticForm H_BB H_BO H_OB H_OO Y).trace / (Fintype.card m : ℝ))
    ⟨⟨schurMinimizer H_OB H_OO, ?_⟩, ?_⟩).symm
  · simp only [schurCurvature_def, schurQuadraticForm_minimizer H_BB H_BO hOB hOO]
  · rintro _ ⟨Y, rfl⟩
    have hpsd := Matrix.le_iff.mp
      (schurComplementBlock_le_schurQuadraticForm H_BB H_BO hOB hOO Y)
    have htr : (schurComplementBlock H_BB H_BO H_OB H_OO).trace ≤
        (schurQuadraticForm H_BB H_BO H_OB H_OO Y).trace := by
      have h0 := hpsd.trace_nonneg
      rw [Matrix.trace_sub, sub_nonneg] at h0
      exact h0
    exact div_le_div_of_nonneg_right htr (Nat.cast_pos.mpr Fintype.card_pos).le

/-- Bridge to `PaperLib.Analysis.Matrix.SchurLoewner`: evaluating the quadratic form of
`schurQuadraticForm H_BB H_BO H_BOᵀ H_OO Y` at `x` equals the block quadratic form of
`Matrix.fromBlocks H_BB H_BO H_BOᴴ H_OO` at `Sum.elim x (Y *ᵥ x)`. -/
theorem dotProduct_schurQuadraticForm_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) (H_OO : Matrix n n ℝ)
    (Y : Matrix n m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (schurQuadraticForm H_BB H_BO H_BOᵀ H_OO Y *ᵥ x) =
      star (Sum.elim x (Y *ᵥ x)) ⬝ᵥ
        (Matrix.fromBlocks H_BB H_BO H_BOᴴ H_OO *ᵥ Sum.elim x (Y *ᵥ x)) := by
  rw [Matrix.star_sumElim_dotProduct_fromBlocks_mulVec, schurQuadraticForm_def]
  simp only [star_trivial, conjTranspose_eq_transpose_of_trivial, Matrix.add_mulVec,
    dotProduct_add, Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc Yᵀ H_OO Y, ← Matrix.mulVec_mulVec x Yᵀ H_BOᵀ,
    ← Matrix.mulVec_mulVec x Yᵀ (H_OO * Y), Matrix.dotProduct_mulVec x Yᵀ (H_BOᵀ *ᵥ x),
    Matrix.dotProduct_mulVec x Yᵀ ((H_OO * Y) *ᵥ x), Matrix.vecMul_transpose]

/-- Vector variational lower bound bridging `schurComplementBlock` to
`Matrix.le_fromBlocks_quadratic` in `PaperLib.Analysis.Matrix.SchurLoewner`. -/
theorem dotProduct_schurComplementBlock_le_fromBlocks_quadratic {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OO : Matrix n n ℝ}
    (hOO : H_OO.PosDef) (x : m → ℝ) (u : n → ℝ) :
    x ⬝ᵥ (schurComplementBlock H_BB H_BO H_BOᵀ H_OO *ᵥ x) ≤
      Sum.elim x u ⬝ᵥ (Matrix.fromBlocks H_BB H_BO H_BOᵀ H_OO *ᵥ Sum.elim x u) := by
  rw [schurComplementBlock_eq_schurComplement]
  simpa only [star_trivial, conjTranspose_eq_transpose_of_trivial] using
    Matrix.le_fromBlocks_quadratic H_BB H_BO hOO x u

/-- Variational `IsLeast` characterization bridging `schurComplementBlock` to
`Matrix.isLeast_re_fromBlocks_quadratic` in `PaperLib.Analysis.Matrix.SchurLoewner`. -/
theorem isLeast_fromBlocks_quadratic_schurComplementBlock {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OO : Matrix n n ℝ}
    (hOO : H_OO.PosDef) (x : m → ℝ) :
    IsLeast
      {r : ℝ | ∃ u : n → ℝ,
        r = Sum.elim x u ⬝ᵥ (Matrix.fromBlocks H_BB H_BO H_BOᵀ H_OO *ᵥ Sum.elim x u)}
      (x ⬝ᵥ (schurComplementBlock H_BB H_BO H_BOᵀ H_OO *ᵥ x)) := by
  rw [schurComplementBlock_eq_schurComplement]
  simpa only [RCLike.re_to_real, star_trivial, conjTranspose_eq_transpose_of_trivial] using
    Matrix.isLeast_re_fromBlocks_quadratic H_BB H_BO hOO x

end VariationalSchur

/-! ### 2. PSD Weight Matrix and Trace Linearization (Lemma 4.2) -/

section PsdWeight

private lemma trace_fromBlocks_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- Block matrix representation `M(Y) = [I, Yᵀ; Y, Y Yᵀ]` of `psdWeightMatrix Y` (Lemma 4.2). -/
theorem psdWeightMatrix_eq_fromBlocks {m n : Type*} [Fintype m] [DecidableEq m]
    (Y : Matrix n m ℝ) :
    psdWeightMatrix Y = Matrix.fromBlocks (1 : Matrix m m ℝ) Yᵀ Y (Y * Yᵀ) := by
  ext (i | i) (j | j) <;>
    simp [psdWeightMatrix_def, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply]

/-- Positive semidefiniteness `M(Y) = W(Y) W(Y)ᵀ ⪰ 0` for every `Y` (Lemma 4.2). -/
theorem psdWeightMatrix_posSemidef {m n : Type*} [Fintype m] [DecidableEq m] [Finite n]
    (Y : Matrix n m ℝ) :
    (psdWeightMatrix Y).PosSemidef := by
  simpa only [psdWeightMatrix_def, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (psdWeightFactor Y)

/-- Trace linearization `Tr(H M(Y)) = Tr(H_{BB} + H_{BO} Y + Yᵀ H_{OB} + Yᵀ H_{OO} Y)`
(Lemma 4.2). -/
theorem trace_mul_psdWeightMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ)
    (Y : Matrix n m ℝ) :
    (Matrix.fromBlocks H_BB H_BO H_OB H_OO * psdWeightMatrix Y).trace =
      (schurQuadraticForm H_BB H_BO H_OB H_OO Y).trace := by
  rw [psdWeightMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply, trace_fromBlocks_eq]
  simp only [Matrix.mul_one, Matrix.trace_add, schurQuadraticForm_def]
  have h1 : (H_OB * Yᵀ).trace = (Yᵀ * H_OB).trace := Matrix.trace_mul_comm H_OB Yᵀ
  have h2 : (H_OO * (Y * Yᵀ)).trace = (Yᵀ * H_OO * Y).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (H_OO * Y) Yᵀ, ← Matrix.mul_assoc]
  rw [h1, h2]
  ring

/-- Frobenius inner-product trace pairing `⟨H, M(Y)⟩ = Tr(Hᵀ M(Y)) = Tr(H_{BB} + H_{BO} Y +
Yᵀ H_{OB} + Yᵀ H_{OO} Y)` from Eq. (5) (`eq:trace-linearization`) of Lemma 4.2. -/
theorem trace_transpose_mul_psdWeightMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) (H_OB : Matrix n m ℝ) (H_OO : Matrix n n ℝ)
    (Y : Matrix n m ℝ) :
    ((Matrix.fromBlocks H_BB H_BO H_OB H_OO)ᵀ * psdWeightMatrix Y).trace =
      (schurQuadraticForm H_BB H_BO H_OB H_OO Y).trace := by
  have hsymm : (psdWeightMatrix Y).IsSymm := by
    rw [psdWeightMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, hsymm.eq, Matrix.transpose_transpose,
    Matrix.trace_mul_comm, trace_mul_psdWeightMatrix]

/-- Nonnegativity `0 ≤ Tr(H M(Y))` whenever `H ⪰ 0` (Lemma 4.2). -/
theorem trace_mul_psdWeightMatrix_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {H : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hH : H.PosSemidef) (Y : Matrix n m ℝ) :
    0 ≤ (H * psdWeightMatrix Y).trace := by
  let W := psdWeightFactor Y
  have htr : (H * psdWeightMatrix Y).trace = (Wᴴ * H * W).trace := by
    rw [psdWeightMatrix_def]
    calc
      (H * (W * Wᵀ)).trace = ((H * W) * Wᵀ).trace := by rw [Matrix.mul_assoc]
      _ = (Wᵀ * (H * W)).trace := Matrix.trace_mul_comm (H * W) Wᵀ
      _ = (Wᴴ * H * W).trace := by
        simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [htr]
  exact (hH.conjTranspose_mul_mul_same W).trace_nonneg

/-- Combined variational-linearized trace identity (Lemmas 4.1 and 4.2):
`Tr(H_{BB} - H_{BO} H_{OO}⁻¹ H_{OB}) = inf_Y Tr(H M(Y))` for
`H = fromBlocks H_BB H_BO H_OB H_OO` when `H_OB = H_BOᵀ` and `H_OO ≻ 0`. -/
theorem trace_schurComplementBlock_eq_sInf_trace_psdWeightMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) :
    (schurComplementBlock H_BB H_BO H_OB H_OO).trace =
      sInf (Set.range fun Y ↦
        (Matrix.fromBlocks H_BB H_BO H_OB H_OO * psdWeightMatrix Y).trace) := by
  refine (IsLeast.csInf_eq (s := Set.range fun Y ↦
      (Matrix.fromBlocks H_BB H_BO H_OB H_OO * psdWeightMatrix Y).trace)
    ⟨⟨schurMinimizer H_OB H_OO, ?_⟩, ?_⟩).symm
  · dsimp only
    rw [trace_mul_psdWeightMatrix, schurQuadraticForm_minimizer H_BB H_BO hOB hOO]
  · rintro _ ⟨Y, rfl⟩
    dsimp only
    rw [trace_mul_psdWeightMatrix]
    have hpsd := Matrix.le_iff.mp
      (schurComplementBlock_le_schurQuadraticForm H_BB H_BO hOB hOO Y)
    have h0 := hpsd.trace_nonneg
    rwa [Matrix.trace_sub, sub_nonneg] at h0

/-- Combined variational-linearized representation of `schurCurvature` (Lemmas 4.1 and 4.2):
`κ_Schur = inf_Y (1 / dim B) Tr(H M(Y))` for `H = fromBlocks H_BB H_BO H_OB H_OO` when
`H_OB = H_BOᵀ` and `H_OO ≻ 0`. -/
theorem schurCurvature_eq_sInf_trace_psdWeightMatrix {m n : Type*}
    [Fintype m] [Nonempty m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (H_BB : Matrix m m ℝ) (H_BO : Matrix m n ℝ) {H_OB : Matrix n m ℝ} {H_OO : Matrix n n ℝ}
    (hOB : H_OB = H_BOᵀ) (hOO : H_OO.PosDef) :
    schurCurvature H_BB H_BO H_OB H_OO =
      sInf (Set.range fun Y ↦
        (Matrix.fromBlocks H_BB H_BO H_OB H_OO * psdWeightMatrix Y).trace /
          (Fintype.card m : ℝ)) := by
  rw [schurCurvature_eq_sInf_trace H_BB H_BO hOB hOO]
  congr 1
  ext r
  simp only [Set.mem_range, trace_mul_psdWeightMatrix]

end PsdWeight

/-! ### 3. Matrix Convexity of PSD Exponential Sums (Proposition 4.3) -/

section PsdExpSumConvex

private lemma psdExpSum_diff_eq {ι : Type*}
    (C₀ : Matrix ι ι ℝ) (S : Finset ℤ) (C : ℤ → Matrix ι ι ℝ)
    (t θ₁ θ₂ : ℝ) :
    t • psdExpSum C₀ S C θ₁ + (1 - t) • psdExpSum C₀ S C θ₂ -
        psdExpSum C₀ S C (t * θ₁ + (1 - t) * θ₂) =
      ∑ s ∈ S,
        (t * Real.exp ((s : ℝ) * θ₁) + (1 - t) * Real.exp ((s : ℝ) * θ₂) -
          Real.exp ((s : ℝ) * (t * θ₁ + (1 - t) * θ₂))) • C s := by
  simp only [psdExpSum_def, smul_add, Finset.smul_sum, smul_smul]
  have hC0 : t • C₀ + (1 - t) • C₀ - C₀ = 0 := by
    rw [← add_smul, add_sub_cancel, one_smul, sub_self]
  calc
    t • C₀ + ∑ s ∈ S, (t * Real.exp ((s : ℝ) * θ₁)) • C s +
        ((1 - t) • C₀ + ∑ s ∈ S, ((1 - t) * Real.exp ((s : ℝ) * θ₂)) • C s) -
        (C₀ + ∑ s ∈ S, Real.exp ((s : ℝ) * (t * θ₁ + (1 - t) * θ₂)) • C s)
      = (t • C₀ + (1 - t) • C₀ - C₀) +
          (∑ s ∈ S, ((t * Real.exp ((s : ℝ) * θ₁)) • C s +
            ((1 - t) * Real.exp ((s : ℝ) * θ₂)) • C s) -
            ∑ s ∈ S, Real.exp ((s : ℝ) * (t * θ₁ + (1 - t) * θ₂)) • C s) := by
        rw [Finset.sum_add_distrib]
        abel
    _ = ∑ s ∈ S,
          (t * Real.exp ((s : ℝ) * θ₁) + (1 - t) * Real.exp ((s : ℝ) * θ₂) -
            Real.exp ((s : ℝ) * (t * θ₁ + (1 - t) * θ₂))) • C s := by
        rw [hC0, zero_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← add_smul, ← sub_smul]

/-- Matrix convexity of `θ ↦ C₀ + ∑_{s ∈ S} e^{s θ} C_s` in the Loewner order for `C_s ⪰ 0` and
`t ∈ [0, 1]` (Proposition 4.3). -/
theorem psdExpSum_matrix_convex {ι : Type*}
    (C₀ : Matrix ι ι ℝ) {S : Finset ℤ} {C : ℤ → Matrix ι ι ℝ}
    (hC : ∀ s ∈ S, (C s).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (θ₁ θ₂ : ℝ) :
    psdExpSum C₀ S C (t * θ₁ + (1 - t) * θ₂) ≤
      t • psdExpSum C₀ S C θ₁ + (1 - t) • psdExpSum C₀ S C θ₂ := by
  rw [Matrix.le_iff, psdExpSum_diff_eq]
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℝ ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun s hs ↦ ?_
  refine (hC s hs).smul ?_
  have hconv := convexOn_exp.2 (Set.mem_univ ((s : ℝ) * θ₁)) (Set.mem_univ ((s : ℝ) * θ₂))
    ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  have harg : (s : ℝ) * (t * θ₁ + (1 - t) * θ₂) =
      t • ((s : ℝ) * θ₁) + (1 - t) • ((s : ℝ) * θ₂) := by
    simp only [smul_eq_mul]
    ring
  rw [harg, sub_nonneg]
  simpa only [smul_eq_mul] using hconv

/-- `ConvexOn ℝ Set.univ` formulation of Proposition 4.3. -/
theorem psdExpSum_matrix_convexOn {ι : Type*}
    (C₀ : Matrix ι ι ℝ) {S : Finset ℤ} {C : ℤ → Matrix ι ι ℝ}
    (hC : ∀ s ∈ S, (C s).PosSemidef) :
    ConvexOn ℝ Set.univ (psdExpSum C₀ S C) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  simpa only [smul_eq_mul] using
    psdExpSum_matrix_convex C₀ hC ⟨ha, by linarith⟩ θ₁ θ₂

end PsdExpSumConvex

/-! ### 4. General Decoupled Convexity and Strict Convexity (`H_{BO} = 0`) -/

section DecoupledConvexity

private lemma convexOn_exp_mul (s : ℤ) :
    ConvexOn ℝ Set.univ (fun θ : ℝ ↦ Real.exp ((s : ℝ) * θ)) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have harg : (s : ℝ) * (a • θ₁ + b • θ₂) = a • ((s : ℝ) * θ₁) + b • ((s : ℝ) * θ₂) := by
    simp only [smul_eq_mul]
    ring
  rw [harg]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma strictConvexOn_exp_mul {s : ℤ} (hs : s ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun θ : ℝ ↦ Real.exp ((s : ℝ) * θ)) := by
  have hs' : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  have harg : (s : ℝ) * (a • θ₁ + b • θ₂) = a • ((s : ℝ) * θ₁) + b • ((s : ℝ) * θ₂) := by
    simp only [smul_eq_mul]
    ring
  rw [harg]
  exact strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
    ((mul_right_injective₀ hs').ne hne) ha hb hab

private lemma strictConvexOn_smul_pos {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ c * f θ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  simpa only [smul_eq_mul, mul_add, mul_left_comm] using
    mul_lt_mul_of_pos_left (hf.2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) hne ha hb hab) hc

private lemma convexOn_finset_sum_exp {m : Type*} [Fintype m] [Nonempty m]
    (T : Finset ℤ) (B : ℤ → Matrix m m ℝ) (hB : ∀ s ∈ T, (B s).PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun θ : ℝ ↦ ∑ s ∈ T, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)) := by
  have hsum : ConvexOn ℝ Set.univ
      (∑ s ∈ T, fun θ : ℝ ↦ ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)) := by
    refine Finset.sum_induction _ (fun g : ℝ → ℝ ↦ ConvexOn ℝ Set.univ g)
      (fun _ _ hf hg ↦ hf.add hg) (convexOn_const _ convex_univ) fun s hs ↦ ?_
    have hc : 0 ≤ (B s).trace / (Fintype.card m : ℝ) :=
      div_nonneg (hB s hs).trace_nonneg (Nat.cast_pos.mpr Fintype.card_pos).le
    exact (convexOn_exp_mul s).smul hc
  have hfn : (∑ s ∈ T, fun θ : ℝ ↦
      ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)) =
      fun θ : ℝ ↦ ∑ s ∈ T, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ) := by
    ext θ
    exact Finset.sum_apply θ T _
  rwa [← hfn]

private lemma posSemidef_trace_pos {m : Type*} [Fintype m]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (hM_ne : M ≠ 0) :
    0 < M.trace := by
  classical
  refine lt_of_le_of_ne hM.trace_nonneg fun htr0 ↦ hM_ne ?_
  have hdiag0 : ∀ i : m, M i i = 0 := by
    have hsum0 : ∑ i : m, M i i = 0 := by
      simpa only [Matrix.trace, Matrix.diag] using htr0.symm
    exact fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hM.diag_nonneg).mp hsum0 i (Finset.mem_univ i)
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag0 i
  · by_contra hMij
    have hsingle : ∀ (a b : m) (x y : ℝ),
        (Pi.single a x : m → ℝ) ⬝ᵥ (M *ᵥ Pi.single b y) = x * (M a b * y) := by
      intro a b x y
      simp [dotProduct, mulVec, Pi.single_apply]
    let v : m → ℝ := Pi.single i (-M i j) + Pi.single j 1
    have hnonneg : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
    have hquad : v ⬝ᵥ (M *ᵥ v) = -2 * (M i j) ^ 2 := by
      have hsym : M j i = M i j := by
        simpa only [Matrix.transpose_apply] using
          congrFun₂ (isHermitian_iff_isSymm.mp hM.isHermitian).eq i j
      simp only [v, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsingle,
        hdiag0 i, hdiag0 j, hsym]
      ring
    nlinarith [sq_pos_of_ne_zero hMij]

private lemma trace_psdExpSum_div {m : Type*} [Fintype m]
    (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ) (θ : ℝ) :
    (psdExpSum B₀ S B θ).trace / (Fintype.card m : ℝ) =
      B₀.trace / (Fintype.card m : ℝ) +
        ∑ s ∈ S, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ) := by
  simp only [psdExpSum_def, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ by ring

private lemma hasDerivAt_exp_mul (s : ℤ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp ((s : ℝ) * t)) ((s : ℝ) * Real.exp ((s : ℝ) * θ)) θ := by
  have hcomp := (Real.hasDerivAt_exp ((s : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (s : ℝ))
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · rfl
  · simp only [mul_one, mul_comm]

/-- When `H_{BO} = 0`, `schurCurvature` reduces to `(1 / dim B) Tr(H_{BB})`. -/
theorem schurCurvature_eq_trace_bb_of_offDiag_zero {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (H_BB : Matrix m m ℝ) {H_BO : Matrix m n ℝ}
    (H_OB : Matrix n m ℝ) {H_OO : Matrix n n ℝ} (hOO : H_OO.PosDef) (hBO : H_BO = 0) :
    schurCurvature H_BB H_BO H_OB H_OO = H_BB.trace / (Fintype.card m : ℝ) := by
  have _ := hOO
  simp only [schurCurvature_def, schurComplementBlock_def, hBO, Matrix.zero_mul, sub_zero]

/-- Convexity of `schurCurvature` when `H_{BO}(θ) = 0`, `H_{OO}(θ) ≻ 0`, and `H_{BB}(θ)` is a
PSD exponential sum. -/
theorem schurCurvature_convexOn_of_offDiag_zero {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ)
    (H_BO : ℝ → Matrix m n ℝ) (H_OB : ℝ → Matrix n m ℝ) (H_OO : ℝ → Matrix n n ℝ)
    (hBO : ∀ θ, H_BO θ = 0) (hOO : ∀ θ, (H_OO θ).PosDef)
    (hB : ∀ s ∈ S, (B s).PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun θ ↦ schurCurvature (psdExpSum B₀ S B θ) (H_BO θ) (H_OB θ) (H_OO θ)) := by
  have heq : (fun θ ↦ schurCurvature (psdExpSum B₀ S B θ) (H_BO θ) (H_OB θ) (H_OO θ)) =
      fun θ ↦ B₀.trace / (Fintype.card m : ℝ) +
        ∑ s ∈ S, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ) := by
    ext θ
    rw [schurCurvature_eq_trace_bb_of_offDiag_zero _ _ (hOO θ) (hBO θ), trace_psdExpSum_div]
  rw [heq]
  exact (convexOn_const _ convex_univ).add (convexOn_finset_sum_exp S B hB)

/-- Strict convexity of `schurCurvature` when `H_{BO}(θ) = 0`, `H_{OO}(θ) ≻ 0`, `m` is nonempty,
`H_{BB}(θ)` is a PSD exponential sum, and at least one nonzero frequency `s₀ ∈ S` has
`B_{s₀} ≠ 0`. -/
theorem schurCurvature_strictConvexOn_of_offDiag_zero {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n]
    (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ)
    (H_BO : ℝ → Matrix m n ℝ) (H_OB : ℝ → Matrix n m ℝ) (H_OO : ℝ → Matrix n n ℝ)
    (hBO : ∀ θ, H_BO θ = 0) (hOO : ∀ θ, (H_OO θ).PosDef)
    (hB : ∀ s ∈ S, (B s).PosSemidef) (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ B s₀ ≠ 0) :
    StrictConvexOn ℝ Set.univ
      (fun θ ↦ schurCurvature (psdExpSum B₀ S B θ) (H_BO θ) (H_OB θ) (H_OO θ)) := by
  rcases hs₀ with ⟨s₀, hs₀_mem, hs₀_ne, hBs₀_ne⟩
  have heq : (fun θ ↦ schurCurvature (psdExpSum B₀ S B θ) (H_BO θ) (H_OB θ) (H_OO θ)) =
      (fun θ ↦ B₀.trace / (Fintype.card m : ℝ) +
        ∑ s ∈ S.erase s₀, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)) +
      (fun θ ↦ ((B s₀).trace / (Fintype.card m : ℝ)) * Real.exp ((s₀ : ℝ) * θ)) := by
    ext θ
    rw [schurCurvature_eq_trace_bb_of_offDiag_zero _ _ (hOO θ) (hBO θ), trace_psdExpSum_div,
      ← Finset.add_sum_erase S _ hs₀_mem]
    simp only [Pi.add_apply]
    ring
  rw [heq]
  have hconv_rest : ConvexOn ℝ Set.univ
      (fun θ ↦ B₀.trace / (Fintype.card m : ℝ) +
        ∑ s ∈ S.erase s₀, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)) :=
    (convexOn_const _ convex_univ).add
      (convexOn_finset_sum_exp (S.erase s₀) B fun s hs ↦ hB s (Finset.mem_of_mem_erase hs))
  have hc₀_pos : 0 < (B s₀).trace / (Fintype.card m : ℝ) :=
    div_pos (posSemidef_trace_pos (hB s₀ hs₀_mem) hBs₀_ne) (Nat.cast_pos.mpr Fintype.card_pos)
  exact hconv_rest.add_strictConvexOn
    (strictConvexOn_smul_pos (strictConvexOn_exp_mul hs₀_ne) hc₀_pos)

/-- Explicit uniform positive lower bound `κ''_Schur(θ) ≥ c_I > 0` on every compact interval
`[a, b]` when `H_{BO}(θ) = 0`, `H_{OO}(θ) ≻ 0`, `m` is nonempty, `H_{BB}(θ)` is a PSD
exponential sum, and some nonzero frequency `s₀ ∈ S` has `B_{s₀} ≠ 0` (Lemma 4.4). -/
theorem schurCurvature_second_deriv_ge_on_Icc_of_offDiag_zero {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n]
    (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ)
    (H_BO : ℝ → Matrix m n ℝ) (H_OB : ℝ → Matrix n m ℝ) (H_OO : ℝ → Matrix n n ℝ)
    (hBO : ∀ θ, H_BO θ = 0) (hOO : ∀ θ, (H_OO θ).PosDef)
    (hB : ∀ s ∈ S, (B s).PosSemidef) (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ B s₀ ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ cI : ℝ, 0 < cI ∧ ∃ κ'' : ℝ → ℝ,
      ∀ θ ∈ Set.Icc a b,
        HasDerivAt (deriv (fun t ↦ schurCurvature (psdExpSum B₀ S B t) (H_BO t) (H_OB t) (H_OO t)))
          (κ'' θ) θ ∧ cI ≤ κ'' θ := by
  rcases hs₀ with ⟨s₀, hs₀_mem, hs₀_ne, hBs₀_ne⟩
  let w : ℤ → ℝ := fun s ↦ (B s).trace / (Fintype.card m : ℝ)
  let κ'' : ℝ → ℝ := fun θ ↦ ∑ s ∈ S, w s * ((s : ℝ) ^ 2 * Real.exp ((s : ℝ) * θ))
  let g₀ : ℝ → ℝ := fun θ ↦ w s₀ * ((s₀ : ℝ) ^ 2 * Real.exp ((s₀ : ℝ) * θ))
  have hw_nonneg : ∀ s ∈ S, 0 ≤ w s := fun s hs ↦
    div_nonneg (hB s hs).trace_nonneg (Nat.cast_nonneg _)
  have hw₀_pos : 0 < w s₀ :=
    div_pos (posSemidef_trace_pos (hB s₀ hs₀_mem) hBs₀_ne) (Nat.cast_pos.mpr Fintype.card_pos)
  have hs₀_sq_pos : 0 < (s₀ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hs₀_ne)
  have hg₀_cont : Continuous g₀ :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  obtain ⟨θmin, _, hθmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hg₀_cont.continuousOn
  have hcI_pos : 0 < g₀ θmin :=
    mul_pos hw₀_pos (mul_pos hs₀_sq_pos (Real.exp_pos _))
  have hderiv1 : deriv (fun t ↦ schurCurvature (psdExpSum B₀ S B t) (H_BO t) (H_OB t) (H_OO t)) =
      fun t ↦ ∑ s ∈ S, w s * ((s : ℝ) * Real.exp ((s : ℝ) * t)) := by
    ext t
    have hfn : (fun u ↦ schurCurvature (psdExpSum B₀ S B u) (H_BO u) (H_OB u) (H_OO u)) =
        fun u ↦ B₀.trace / (Fintype.card m : ℝ) + ∑ s ∈ S, w s * Real.exp ((s : ℝ) * u) := by
      ext u
      rw [schurCurvature_eq_trace_bb_of_offDiag_zero _ _ (hOO u) (hBO u), trace_psdExpSum_div]
    rw [hfn]
    have hdsum : HasDerivAt (fun u ↦ ∑ s ∈ S, w s * Real.exp ((s : ℝ) * u))
        (∑ s ∈ S, w s * ((s : ℝ) * Real.exp ((s : ℝ) * t))) t :=
      HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_exp_mul s t).const_mul (w s)
    exact (hdsum.const_add (B₀.trace / (Fintype.card m : ℝ))).deriv
  refine ⟨g₀ θmin, hcI_pos, κ'', fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · rw [hderiv1]
    have hd2 : HasDerivAt (fun t ↦ ∑ s ∈ S, w s * ((s : ℝ) * Real.exp ((s : ℝ) * t)))
        (∑ s ∈ S, w s * ((s : ℝ) * ((s : ℝ) * Real.exp ((s : ℝ) * θ)))) θ :=
      HasDerivAt.fun_sum fun s _ ↦ ((hasDerivAt_exp_mul s θ).const_mul (s : ℝ)).const_mul (w s)
    refine hd2.congr_deriv ?_
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  · have hsingle : g₀ θ ≤ κ'' θ := by
      refine Finset.single_le_sum (f := fun s ↦ w s * ((s : ℝ) ^ 2 * Real.exp ((s : ℝ) * θ)))
        (fun s hs ↦ mul_nonneg (hw_nonneg s hs) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
        hs₀_mem
    exact (hθmin hθ).trans hsingle

/-- Domain-localized convexity of `schurCurvature` on `(thetaMin, thetaMax)` when `H_{BO}(θ) = 0`,
`H_{OO}(θ) ≻ 0` on `(thetaMin, thetaMax)`, and `H_{BB}(θ)` is a PSD exponential sum. -/
theorem schurCurvature_convexOn_Ioo_of_offDiag_zero {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {thetaMin thetaMax : ℝ}
    (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ)
    (H_BO : ℝ → Matrix m n ℝ) (H_OB : ℝ → Matrix n m ℝ) (H_OO : ℝ → Matrix n n ℝ)
    (hBO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, H_BO θ = 0)
    (hOO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, (H_OO θ).PosDef)
    (hB : ∀ s ∈ S, (B s).PosSemidef) :
    ConvexOn ℝ (Set.Ioo thetaMin thetaMax)
      (fun θ ↦ schurCurvature (psdExpSum B₀ S B θ) (H_BO θ) (H_OB θ) (H_OO θ)) := by
  let g : ℝ → ℝ := fun θ ↦ B₀.trace / (Fintype.card m : ℝ) +
    ∑ s ∈ S, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)
  have hconv : ConvexOn ℝ (Set.Ioo thetaMin thetaMax) g :=
    ((convexOn_const _ convex_univ).add (convexOn_finset_sum_exp S B hB)).subset
      (Set.subset_univ _) (convex_Ioo thetaMin thetaMax)
  refine hconv.congr fun θ hθ ↦ ?_
  dsimp only [g]
  rw [← trace_psdExpSum_div,
    ← schurCurvature_eq_trace_bb_of_offDiag_zero _ _ (hOO θ hθ) (hBO θ hθ)]

/-- Domain-localized strict convexity of `schurCurvature` on `(thetaMin, thetaMax)` when
`H_{BO}(θ) = 0`, `H_{OO}(θ) ≻ 0` on `(thetaMin, thetaMax)`, `m` is nonempty, `H_{BB}(θ)` is a PSD
exponential sum, and at least one nonzero frequency `s₀ ∈ S` has `B_{s₀} ≠ 0`. -/
theorem schurCurvature_strictConvexOn_Ioo_of_offDiag_zero {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {thetaMin thetaMax : ℝ}
    (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ)
    (H_BO : ℝ → Matrix m n ℝ) (H_OB : ℝ → Matrix n m ℝ) (H_OO : ℝ → Matrix n n ℝ)
    (hBO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, H_BO θ = 0)
    (hOO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, (H_OO θ).PosDef)
    (hB : ∀ s ∈ S, (B s).PosSemidef) (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ B s₀ ≠ 0) :
    StrictConvexOn ℝ (Set.Ioo thetaMin thetaMax)
      (fun θ ↦ schurCurvature (psdExpSum B₀ S B θ) (H_BO θ) (H_OB θ) (H_OO θ)) := by
  rcases hs₀ with ⟨s₀, hs₀_mem, hs₀_ne, hBs₀_ne⟩
  let g_rest : ℝ → ℝ := fun θ ↦ B₀.trace / (Fintype.card m : ℝ) +
    ∑ s ∈ S.erase s₀, ((B s).trace / (Fintype.card m : ℝ)) * Real.exp ((s : ℝ) * θ)
  let g₀ : ℝ → ℝ := fun θ ↦ ((B s₀).trace / (Fintype.card m : ℝ)) * Real.exp ((s₀ : ℝ) * θ)
  have hconv_rest : ConvexOn ℝ Set.univ g_rest :=
    (convexOn_const _ convex_univ).add
      (convexOn_finset_sum_exp (S.erase s₀) B fun s hs ↦ hB s (Finset.mem_of_mem_erase hs))
  have hc₀_pos : 0 < (B s₀).trace / (Fintype.card m : ℝ) :=
    div_pos (posSemidef_trace_pos (hB s₀ hs₀_mem) hBs₀_ne) (Nat.cast_pos.mpr Fintype.card_pos)
  have hstrict : StrictConvexOn ℝ (Set.Ioo thetaMin thetaMax) (g_rest + g₀) :=
    (hconv_rest.add_strictConvexOn
      (strictConvexOn_smul_pos (strictConvexOn_exp_mul hs₀_ne) hc₀_pos)).subset
      (Set.subset_univ _) (convex_Ioo thetaMin thetaMax)
  refine hstrict.congr fun θ hθ ↦ ?_
  simp only [Pi.add_apply, g_rest, g₀]
  rw [schurCurvature_eq_trace_bb_of_offDiag_zero _ _ (hOO θ hθ) (hBO θ hθ), trace_psdExpSum_div,
    ← Finset.add_sum_erase S _ hs₀_mem]
  ring

/-- Explicit uniform positive lower bound `κ''_Schur(θ) ≥ c_I > 0` on every compact interval
`[a, b] ⊆ (thetaMin, thetaMax)` when `H_{BO}(θ) = 0` and `H_{OO}(θ) ≻ 0` on
`(thetaMin, thetaMax)`, `m` is nonempty, `H_{BB}(θ)` is a PSD exponential sum, and some nonzero
frequency `s₀ ∈ S` has `B_{s₀} ≠ 0` (Lemma 4.4). -/
theorem schurCurvature_second_deriv_ge_on_Icc_of_Ioo_of_offDiag_zero {m n : Type*}
    [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n] {thetaMin thetaMax : ℝ}
    (B₀ : Matrix m m ℝ) (S : Finset ℤ) (B : ℤ → Matrix m m ℝ)
    (H_BO : ℝ → Matrix m n ℝ) (H_OB : ℝ → Matrix n m ℝ) (H_OO : ℝ → Matrix n n ℝ)
    (hBO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, H_BO θ = 0)
    (hOO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, (H_OO θ).PosDef)
    (hB : ∀ s ∈ S, (B s).PosSemidef) (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ B s₀ ≠ 0)
    {a b : ℝ} (ha : thetaMin < a) (hab : a ≤ b) (hb : b < thetaMax) :
    ∃ cI : ℝ, 0 < cI ∧ ∃ κ'' : ℝ → ℝ,
      ∀ θ ∈ Set.Icc a b,
        HasDerivAt (deriv (fun t ↦ schurCurvature (psdExpSum B₀ S B t) (H_BO t) (H_OB t) (H_OO t)))
          (κ'' θ) θ ∧ cI ≤ κ'' θ := by
  rcases hs₀ with ⟨s₀, hs₀_mem, hs₀_ne, hBs₀_ne⟩
  let w : ℤ → ℝ := fun s ↦ (B s).trace / (Fintype.card m : ℝ)
  let f : ℝ → ℝ := fun t ↦ schurCurvature (psdExpSum B₀ S B t) (H_BO t) (H_OB t) (H_OO t)
  let g : ℝ → ℝ := fun t ↦ B₀.trace / (Fintype.card m : ℝ) + ∑ s ∈ S, w s * Real.exp ((s : ℝ) * t)
  let g' : ℝ → ℝ := fun t ↦ ∑ s ∈ S, w s * ((s : ℝ) * Real.exp ((s : ℝ) * t))
  let κ'' : ℝ → ℝ := fun θ ↦ ∑ s ∈ S, w s * ((s : ℝ) ^ 2 * Real.exp ((s : ℝ) * θ))
  let g₀ : ℝ → ℝ := fun θ ↦ w s₀ * ((s₀ : ℝ) ^ 2 * Real.exp ((s₀ : ℝ) * θ))
  have hw_nonneg : ∀ s ∈ S, 0 ≤ w s := fun s hs ↦
    div_nonneg (hB s hs).trace_nonneg (Nat.cast_nonneg _)
  have hw₀_pos : 0 < w s₀ :=
    div_pos (posSemidef_trace_pos (hB s₀ hs₀_mem) hBs₀_ne) (Nat.cast_pos.mpr Fintype.card_pos)
  have hs₀_sq_pos : 0 < (s₀ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hs₀_ne)
  have hg₀_cont : Continuous g₀ :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  obtain ⟨θmin, _, hθmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hg₀_cont.continuousOn
  have hcI_pos : 0 < g₀ θmin :=
    mul_pos hw₀_pos (mul_pos hs₀_sq_pos (Real.exp_pos _))
  have hfg_eq : ∀ u ∈ Set.Ioo thetaMin thetaMax, f u = g u := fun u hu ↦ by
    dsimp only [f, g, w]
    rw [schurCurvature_eq_trace_bb_of_offDiag_zero _ _ (hOO u hu) (hBO u hu), trace_psdExpSum_div]
  have hderiv1_on : ∀ t ∈ Set.Ioo thetaMin thetaMax, deriv f t = g' t := fun t ht ↦ by
    have hev : f =ᶠ[nhds t] g :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo thetaMin thetaMax, isOpen_Ioo.mem_nhds ht,
        hfg_eq⟩
    have hdsum : HasDerivAt (fun u ↦ ∑ s ∈ S, w s * Real.exp ((s : ℝ) * u)) (g' t) t :=
      HasDerivAt.fun_sum fun s _ ↦ (hasDerivAt_exp_mul s t).const_mul (w s)
    exact hev.deriv_eq.trans (hdsum.const_add (B₀.trace / (Fintype.card m : ℝ))).deriv
  refine ⟨g₀ θmin, hcI_pos, κ'', fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · have hθ_Ioo : θ ∈ Set.Ioo thetaMin thetaMax := ⟨lt_of_lt_of_le ha hθ.1, lt_of_le_of_lt hθ.2 hb⟩
    have hev1 : deriv f =ᶠ[nhds θ] g' :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo thetaMin thetaMax,
        isOpen_Ioo.mem_nhds hθ_Ioo, hderiv1_on⟩
    have hd2 : HasDerivAt g'
        (∑ s ∈ S, w s * ((s : ℝ) * ((s : ℝ) * Real.exp ((s : ℝ) * θ)))) θ :=
      HasDerivAt.fun_sum fun s _ ↦ ((hasDerivAt_exp_mul s θ).const_mul (s : ℝ)).const_mul (w s)
    refine (hd2.congr_deriv ?_).congr_of_eventuallyEq hev1
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  · have hsingle : g₀ θ ≤ κ'' θ := by
      refine Finset.single_le_sum (f := fun s ↦ w s * ((s : ℝ) ^ 2 * Real.exp ((s : ℝ) * θ)))
        (fun s hs ↦ mul_nonneg (hw_nonneg s hs) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
        hs₀_mem
    exact (hθmin hθ).trans hsingle

end DecoupledConvexity

/-! ### 5. Canonical `D_N`-Equivariance and Subspace Structure (Section 2) -/

section DihedralEquivariance

private lemma dihedralVecAction_smul (N : ℕ) (g : DihedralGroup N) (c : ℝ) (v : ZMod N → ℝ) :
    dihedralVecAction N g (c • v) = c • dihedralVecAction N g v := by
  cases g <;> ext k <;> simp

private lemma dihedralVecAction_add (N : ℕ) (g : DihedralGroup N) (v w : ZMod N → ℝ) :
    dihedralVecAction N g (v + w) = dihedralVecAction N g v + dihedralVecAction N g w := by
  cases g <;> ext k <;> simp

/-- The identity matrix is `D_N`-equivariant. -/
theorem isDihedralEquivariantMatrix_one (N : ℕ) [NeZero N] :
    IsDihedralEquivariantMatrix N (1 : Matrix (ZMod N) (ZMod N) ℝ) := by
  intro g v
  simp only [Matrix.one_mulVec]

/-- Scalar multiples of `D_N`-equivariant matrices are `D_N`-equivariant. -/
theorem isDihedralEquivariantMatrix_smul {N : ℕ} [NeZero N] (c : ℝ)
    {M : Matrix (ZMod N) (ZMod N) ℝ} (hM : IsDihedralEquivariantMatrix N M) :
    IsDihedralEquivariantMatrix N (c • M) := by
  intro g v
  simp only [Matrix.smul_mulVec, dihedralVecAction_smul, hM g v]

/-- Sums of `D_N`-equivariant matrices are `D_N`-equivariant. -/
theorem isDihedralEquivariantMatrix_add {N : ℕ} [NeZero N]
    {M₁ M₂ : Matrix (ZMod N) (ZMod N) ℝ}
    (h₁ : IsDihedralEquivariantMatrix N M₁) (h₂ : IsDihedralEquivariantMatrix N M₂) :
    IsDihedralEquivariantMatrix N (M₁ + M₂) := by
  intro g v
  simp only [Matrix.add_mulVec, dihedralVecAction_add, h₁ g v, h₂ g v]

/-- Finite sums of `D_N`-equivariant matrices are `D_N`-equivariant. -/
theorem isDihedralEquivariantMatrix_sum {N : ℕ} [NeZero N] {ι : Type*}
    (s : Finset ι) (M : ι → Matrix (ZMod N) (ZMod N) ℝ)
    (hM : ∀ i ∈ s, IsDihedralEquivariantMatrix N (M i)) :
    IsDihedralEquivariantMatrix N (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g v
    rw [Finset.sum_empty, Matrix.zero_mulVec]
    cases g <;> ext k <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDihedralEquivariantMatrix_add
      (hM a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

/-- Every `D_N`-equivariant matrix is symmetric, via reflection symmetry (Section 2). -/
theorem isDihedralEquivariantMatrix_isSymm {N : ℕ} [NeZero N]
    {M : Matrix (ZMod N) (ZMod N) ℝ} (hM : IsDihedralEquivariantMatrix N M) :
    M.IsSymm := by
  ext i j
  have hact : dihedralVecAction N (.sr (i + j)) (Pi.single j (1 : ℝ)) = Pi.single i 1 := by
    ext k
    simp only [dihedralVecAction_sr, Pi.single_apply]
    have hiff : (i + j) - k = j ↔ k = i := by
      constructor
      · intro h; linear_combination -h
      · intro h; subst h; ring
    simp only [hiff]
  have heq := congrFun (hM (.sr (i + j)) (Pi.single j (1 : ℝ))) j
  rw [hact] at heq
  simpa [mulVec, dotProduct, Pi.single_apply] using heq

/-- Every `D_N`-equivariant matrix is circulant, via rotation equivariance (Section 2). -/
theorem isDihedralEquivariantMatrix_eq_circulant {N : ℕ} [NeZero N]
    {M : Matrix (ZMod N) (ZMod N) ℝ} (hM : IsDihedralEquivariantMatrix N M) :
    M = Matrix.circulant (fun k ↦ M k 0) := by
  ext i j
  have hact : dihedralVecAction N (.r (-j)) (Pi.single (0 : ZMod N) (1 : ℝ)) = Pi.single j 1 := by
    ext k
    simp only [dihedralVecAction_r, Pi.single_apply]
    have hiff : k + -j = 0 ↔ k = j := by
      constructor
      · intro h; linear_combination h
      · intro h; subst h; ring
    simp only [hiff]
  have heq := congrFun (hM (.r (-j)) (Pi.single (0 : ZMod N) (1 : ℝ))) i
  rw [hact] at heq
  simpa [Matrix.circulant_apply, mulVec, dotProduct, Pi.single_apply, sub_eq_add_neg] using heq

/-- Characterization of `D_N`-equivariance: `M` is `D_N`-equivariant if and only if `M` is a
symmetric circulant matrix. -/
theorem isDihedralEquivariantMatrix_iff_isSymm_circulant {N : ℕ} [NeZero N]
    (M : Matrix (ZMod N) (ZMod N) ℝ) :
    IsDihedralEquivariantMatrix N M ↔
      M.IsSymm ∧ ∃ c : ZMod N → ℝ, M = Matrix.circulant c := by
  refine ⟨fun hM ↦ ⟨isDihedralEquivariantMatrix_isSymm hM,
    ⟨fun k ↦ M k 0, isDihedralEquivariantMatrix_eq_circulant hM⟩⟩, ?_⟩
  rintro ⟨hSymm, c, rfl⟩ g v
  have hc_neg : ∀ x : ZMod N, c (-x) = c x := by
    intro x
    have h0 := congrFun₂ hSymm x 0
    simpa [Matrix.circulant_apply] using h0
  cases g with
  | r i =>
    ext k
    simp only [dihedralVecAction_r, mulVec, dotProduct, Matrix.circulant_apply]
    refine Equiv.sum_comp (Equiv.subRight i)
      (fun m ↦ Matrix.circulant c k m * v (m + i)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, Matrix.circulant_apply]
    congr 2
    ring
  | sr i =>
    ext k
    simp only [dihedralVecAction_sr, mulVec, dotProduct, Matrix.circulant_apply]
    refine Equiv.sum_comp (Equiv.subLeft i)
      (fun m ↦ Matrix.circulant c k m * v (i - m)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel, Matrix.circulant_apply]
    have hidx : k - (i - m) = -((i - k) - m) := by ring
    rw [hidx, hc_neg]

/-- Membership in `collectiveSubspace N = span {1}` is equivalent to being a constant vector. -/
theorem mem_collectiveSubspace_iff {N : ℕ} (v : EuclideanSpace ℝ (ZMod N)) :
    v ∈ collectiveSubspace N ↔ ∃ c : ℝ, ∀ k : ZMod N, v k = c := by
  rw [collectiveSubspace_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun k ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [← hc]
    simp
  · ext k
    simp [hc k]

/-- Membership in `bandSubspace N = 1⊥` is equivalent to having zero coordinate sum. -/
theorem mem_bandSubspace_iff_sum_zero {N : ℕ} [NeZero N] (v : EuclideanSpace ℝ (ZMod N)) :
    v ∈ bandSubspace N ↔ ∑ k : ZMod N, v k = 0 := by
  rw [bandSubspace_def, collectiveSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- The all-ones vector `1` does not lie in `bandSubspace N = 1⊥` for `N ≠ 0`. -/
theorem allOnesVec_not_mem_bandSubspace (N : ℕ) [NeZero N] :
    allOnesVec N ∉ bandSubspace N := by
  rw [mem_bandSubspace_iff_sum_zero]
  simp [NeZero.ne N]

/-- For `2 ≤ N`, the band subspace `B = 1⊥ ⊂ ℝ^N` has strictly positive dimension. -/
theorem finrank_bandSubspace_pos {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    0 < Module.finrank ℝ (bandSubspace N) := by
  have horth := Submodule.finrank_add_finrank_orthogonal (collectiveSubspace N)
  rw [finrank_euclideanSpace, ZMod.card, ← bandSubspace_def] at horth
  have hcol : Module.finrank ℝ (collectiveSubspace N) ≤ 1 := by
    rw [collectiveSubspace_def]
    exact (finrank_span_le_card ({allOnesVec N} : Set (EuclideanSpace ℝ (ZMod N)))).trans
      (by simp)
  omega

/-- For `N ≠ 0`, the collective subspace `O = span {1} ⊂ ℝ^N` has dimension `1`. -/
theorem finrank_collectiveSubspace (N : ℕ) :
    Module.finrank ℝ (collectiveSubspace N) = 1 := by
  rw [collectiveSubspace_def]
  refine finrank_span_singleton ?_
  intro h0
  have h1 : allOnesVec N 0 = (0 : ℝ) := by rw [h0]; rfl
  simp only [allOnesVec_apply, one_ne_zero] at h1

/-- For `N ≠ 0`, the band subspace `B = 1⊥ ⊂ ℝ^N` has dimension `N - 1`. -/
theorem finrank_bandSubspace_eq (N : ℕ) [NeZero N] :
    Module.finrank ℝ (bandSubspace N) = N - 1 := by
  have horth := Submodule.finrank_add_finrank_orthogonal (collectiveSubspace N)
  rw [finrank_euclideanSpace, ZMod.card, ← bandSubspace_def, finrank_collectiveSubspace N] at horth
  omega

private lemma inner_toEuclideanLin_eq {N : ℕ} [NeZero N]
    (H : Matrix (ZMod N) (ZMod N) ℝ) (u v : EuclideanSpace ℝ (ZMod N)) :
    ⟪u, Matrix.toEuclideanLin H v⟫_ℝ = u.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma inner_toEuclideanLin_symm {N : ℕ} [NeZero N]
    {H : Matrix (ZMod N) (ZMod N) ℝ} (hH : H.IsSymm) (u v : EuclideanSpace ℝ (ZMod N)) :
    ⟪u, Matrix.toEuclideanLin H v⟫_ℝ = ⟪v, Matrix.toEuclideanLin H u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq, inner_toEuclideanLin_eq, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

/-- Automatic `B ⊕ O` decoupling: for every `D_N`-equivariant matrix `H`, the off-diagonal
block `H_{BO}` vanishes identically (Section 2). -/
theorem dihedralBlockBO_eq_zero_of_equivariant {N : ℕ} [NeZero N]
    {H : Matrix (ZMod N) (ZMod N) ℝ} (hH : IsDihedralEquivariantMatrix N H) :
    dihedralBlockBO N H = 0 := by
  have hcirc := isDihedralEquivariantMatrix_eq_circulant hH
  ext i j
  let b := stdOrthonormalBasis ℝ (bandSubspace N)
  let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
  rcases (mem_collectiveSubspace_iff (c j : EuclideanSpace ℝ (ZMod N))).mp (c j).2 with ⟨α, hα⟩
  have hcol : Matrix.toEuclideanLin H (c j : EuclideanSpace ℝ (ZMod N)) ∈ collectiveSubspace N := by
    rw [mem_collectiveSubspace_iff]
    refine ⟨(∑ m : ZMod N, H m 0) * α, fun k ↦ ?_⟩
    change (H *ᵥ (c j : EuclideanSpace ℝ (ZMod N)).ofLp) k = (∑ m : ZMod N, H m 0) * α
    simp only [mulVec, dotProduct]
    have hsum : ∑ m : ZMod N, H k m * (c j : EuclideanSpace ℝ (ZMod N)) m =
        ∑ m : ZMod N, H (k - m) 0 * α := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hα m, congrFun₂ hcirc k m, Matrix.circulant_apply]
    rw [hsum, ← Finset.sum_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.subLeft k) (fun m ↦ H m 0)
  have horth : (b i : EuclideanSpace ℝ (ZMod N)) ∈ (collectiveSubspace N)ᗮ := (b i).2
  have hinner := (Submodule.mem_orthogonal _ _).mp horth _ hcol
  rw [real_inner_comm] at hinner
  simpa only [dihedralBlockBO_apply, b, c, Matrix.zero_apply] using hinner

/-- Automatic `B ⊕ O` decoupling: for every `D_N`-equivariant matrix `H`, the off-diagonal
block `H_{OB}` vanishes identically (Section 2). -/
theorem dihedralBlockOB_eq_zero_of_equivariant {N : ℕ} [NeZero N]
    {H : Matrix (ZMod N) (ZMod N) ℝ} (hH : IsDihedralEquivariantMatrix N H) :
    dihedralBlockOB N H = 0 := by
  have hSymm := isDihedralEquivariantMatrix_isSymm hH
  have hBO := dihedralBlockBO_eq_zero_of_equivariant hH
  ext i j
  have h0 := congrFun₂ hBO j i
  simp only [dihedralBlockOB_apply, dihedralBlockBO_apply, Matrix.zero_apply] at h0 ⊢
  rwa [inner_toEuclideanLin_symm hSymm]

/-- Restriction to the band subspace preserves matrix symmetry. -/
theorem dihedralBlockBB_isSymm (N : ℕ) [NeZero N]
    {H : Matrix (ZMod N) (ZMod N) ℝ} (hH : H.IsSymm) :
    (dihedralBlockBB N H).IsSymm := by
  ext i j
  simp only [dihedralBlockBB_apply, Matrix.transpose_apply]
  exact inner_toEuclideanLin_symm hH _ _

/-- Restriction to the band subspace preserves positive semidefiniteness. -/
theorem dihedralBlockBB_posSemidef (N : ℕ) [NeZero N]
    {H : Matrix (ZMod N) (ZMod N) ℝ} (hH : H.PosSemidef) :
    (dihedralBlockBB N H).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr
      (dihedralBlockBB_isSymm N (isHermitian_iff_isSymm.mp hH.isHermitian))) fun x ↦ ?_
  let b := stdOrthonormalBasis ℝ (bandSubspace N)
  let v : EuclideanSpace ℝ (ZMod N) := ∑ j, x j • (b j : EuclideanSpace ℝ (ZMod N))
  have hquad : star x ⬝ᵥ (dihedralBlockBB N H *ᵥ x) = ⟪v, Matrix.toEuclideanLin H v⟫_ℝ := by
    have hinner : ⟪v, Matrix.toEuclideanLin H v⟫_ℝ =
        ∑ i, ∑ j, x i * (⟪(b i : EuclideanSpace ℝ (ZMod N)),
          Matrix.toEuclideanLin H (b j)⟫_ℝ * x j) := by
      simp only [v, sum_inner, map_sum, inner_sum, inner_smul_left, map_smul, inner_smul_right,
        RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_toEuclideanLin_symm (isHermitian_iff_isSymm.mp hH.isHermitian)]
      ring
    rw [hinner]
    simp only [dihedralBlockBB_apply, b, star_trivial, dotProduct, mulVec, Finset.mul_sum]
  rw [hquad, inner_toEuclideanLin_eq]
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg v.ofLp

/-- Restriction to the collective subspace `O = span {1}` preserves positive definiteness:
if `H ≻ 0`, then `H_{OO} ≻ 0`. -/
theorem dihedralBlockOO_posDef_of_posDef {N : ℕ} [NeZero N]
    {H : Matrix (ZMod N) (ZMod N) ℝ} (hH : H.PosDef) :
    (dihedralBlockOO N H).PosDef := by
  have hSymm : (dihedralBlockOO N H).IsSymm := by
    ext i j
    simp only [dihedralBlockOO_apply, Matrix.transpose_apply]
    exact inner_toEuclideanLin_symm (isHermitian_iff_isSymm.mp hH.isHermitian) _ _
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
  let c := stdOrthonormalBasis ℝ (collectiveSubspace N)
  let v : EuclideanSpace ℝ (ZMod N) := ∑ j, x j • (c j : EuclideanSpace ℝ (ZMod N))
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by ext k; exact congr_fun h0 k
    have hv_sub : (∑ j, x j • c j) = 0 := by
      apply Subtype.ext
      simpa only [v, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] using hv0
    have hli := (Fintype.linearIndependent_iff.mp c.orthonormal.linearIndependent) x hv_sub
    exact hx (funext hli)
  have hquad : star x ⬝ᵥ (dihedralBlockOO N H *ᵥ x) = ⟪v, Matrix.toEuclideanLin H v⟫_ℝ := by
    have hinner : ⟪v, Matrix.toEuclideanLin H v⟫_ℝ =
        ∑ i, ∑ j, x i * (⟪(c i : EuclideanSpace ℝ (ZMod N)),
          Matrix.toEuclideanLin H (c j)⟫_ℝ * x j) := by
      simp only [v, sum_inner, map_sum, inner_sum, inner_smul_left, map_smul, inner_smul_right,
        RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_toEuclideanLin_symm (isHermitian_iff_isSymm.mp hH.isHermitian)]
      ring
    rw [hinner]
    simp only [dihedralBlockOO_apply, c, star_trivial, dotProduct, mulVec, Finset.mul_sum]
  rw [hquad, inner_toEuclideanLin_eq]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv_ne

private lemma dihedralBlockBB_add (N : ℕ) [NeZero N]
    (H₁ H₂ : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockBB N (H₁ + H₂) = dihedralBlockBB N H₁ + dihedralBlockBB N H₂ := by
  ext i j
  simp only [dihedralBlockBB_apply, Matrix.add_apply, map_add,
    LinearMap.add_apply, inner_add_right]

private lemma dihedralBlockBB_smul (N : ℕ) [NeZero N]
    (a : ℝ) (H : Matrix (ZMod N) (ZMod N) ℝ) :
    dihedralBlockBB N (a • H) = a • dihedralBlockBB N H := by
  ext i j
  simp only [dihedralBlockBB_apply, Matrix.smul_apply, map_smul,
    LinearMap.smul_apply, inner_smul_right, smul_eq_mul]

/-- Band-block extraction commutes with `psdExpSum`. -/
theorem dihedralBlockBB_psdExpSum (N : ℕ) [NeZero N]
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (θ : ℝ) :
    dihedralBlockBB N (psdExpSum C₀ S C θ) =
      psdExpSum (dihedralBlockBB N C₀) S (fun s ↦ dihedralBlockBB N (C s)) θ := by
  rw [psdExpSum_def, psdExpSum_def, dihedralBlockBB_add]
  congr 1
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    ext i j
    simp only [dihedralBlockBB_apply, Matrix.zero_apply, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dihedralBlockBB_add,
      dihedralBlockBB_smul, ih]

private lemma dihedralBlockBO_psdExpSum_eq_zero (N : ℕ) [NeZero N]
    {C₀ : Matrix (ZMod N) (ZMod N) ℝ} {S : Finset ℤ} {C : ℤ → Matrix (ZMod N) (ZMod N) ℝ}
    (hC₀ : IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, IsDihedralEquivariantMatrix N (C s)) (θ : ℝ) :
    dihedralBlockBO N (psdExpSum C₀ S C θ) = 0 :=
  dihedralBlockBO_eq_zero_of_equivariant (isDihedralEquivariantMatrix_add hC₀
    (isDihedralEquivariantMatrix_sum S _ fun s hs ↦ isDihedralEquivariantMatrix_smul _ (hC s hs)))

private lemma dihedralSchurCurvature_eq_schurCurvature_psdExpSum (N : ℕ) [NeZero N]
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ) :
    (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) =
      fun θ ↦ schurCurvature
        (psdExpSum (dihedralBlockBB N C₀) S (fun s ↦ dihedralBlockBB N (C s)) θ)
        (dihedralBlockBO N (psdExpSum C₀ S C θ))
        (dihedralBlockOB N (psdExpSum C₀ S C θ))
        (dihedralBlockOO N (psdExpSum C₀ S C θ)) := by
  ext θ
  rw [dihedralSchurCurvature_def, dihedralBlockBB_psdExpSum]

/-- **Theorem 3.1 (Convexity of `κ_Schur` on `D_N`-equivariant exponential families)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` for all `θ`,
`θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)` is convex on `ℝ`. -/
theorem dihedralSchurCurvature_convexOn (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef) :
    ConvexOn ℝ Set.univ (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) := by
  have : Nonempty (Fin (Module.finrank ℝ (bandSubspace N))) :=
    Fin.pos_iff_nonempty.mp (finrank_bandSubspace_pos hN)
  rw [dihedralSchurCurvature_eq_schurCurvature_psdExpSum]
  exact schurCurvature_convexOn_of_offDiag_zero _ S _ _ _ _
    (dihedralBlockBO_psdExpSum_eq_zero N hC₀.2 fun s hs ↦ (hC s hs).2) hOO
    fun s hs ↦ dihedralBlockBB_posSemidef N (hC s hs).1

/-- **Lemma 4.4 (Strict convexity of `κ_Schur` on `D_N`-equivariant exponential families)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` for all `θ`, if at least
one nonzero frequency `s₀ ∈ S` has nontrivial band block `dihedralBlockBB N (C s₀) ≠ 0`, then
`θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)` is strictly convex on `ℝ`. -/
theorem dihedralSchurCurvature_strictConvexOn (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef)
    (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ dihedralBlockBB N (C s₀) ≠ 0) :
    StrictConvexOn ℝ Set.univ (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) := by
  have : Nonempty (Fin (Module.finrank ℝ (bandSubspace N))) :=
    Fin.pos_iff_nonempty.mp (finrank_bandSubspace_pos hN)
  rw [dihedralSchurCurvature_eq_schurCurvature_psdExpSum]
  exact schurCurvature_strictConvexOn_of_offDiag_zero _ S _ _ _ _
    (dihedralBlockBO_psdExpSum_eq_zero N hC₀.2 fun s hs ↦ (hC s hs).2) hOO
    (fun s hs ↦ dihedralBlockBB_posSemidef N (hC s hs).1) hs₀

/-- **Lemma 4.4 (Uniform second-derivative lower bound on compact intervals)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` for all `θ`, if at least
one nonzero frequency `s₀ ∈ S` has nontrivial band block `dihedralBlockBB N (C s₀) ≠ 0`, then on
every compact interval `[a, b]` there exists `c_I > 0` such that `κ''_Schur(θ) ≥ c_I` for all
`θ ∈ [a, b]`. -/
theorem dihedralSchurCurvature_second_deriv_ge_on_Icc (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef)
    (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ dihedralBlockBB N (C s₀) ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ cI : ℝ, 0 < cI ∧ ∃ κ'' : ℝ → ℝ,
      ∀ θ ∈ Set.Icc a b,
        HasDerivAt (deriv (fun t ↦ dihedralSchurCurvature N (psdExpSum C₀ S C t)))
          (κ'' θ) θ ∧ cI ≤ κ'' θ := by
  have : Nonempty (Fin (Module.finrank ℝ (bandSubspace N))) :=
    Fin.pos_iff_nonempty.mp (finrank_bandSubspace_pos hN)
  rw [dihedralSchurCurvature_eq_schurCurvature_psdExpSum]
  exact schurCurvature_second_deriv_ge_on_Icc_of_offDiag_zero _ S _ _ _ _
    (dihedralBlockBO_psdExpSum_eq_zero N hC₀.2 fun s hs ↦ (hC s hs).2) hOO
    (fun s hs ↦ dihedralBlockBB_posSemidef N (hC s hs).1) hs₀ hab

/-- **Theorem 3.1 (Convexity of `κ_Schur` on `θ ∈ (-∞, 0)`, i.e. `q ∈ (0, 1)`)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` for all `θ`,
`θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)` is convex on `Set.Iio 0`. -/
theorem dihedralSchurCurvature_convexOn_Iio (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef) :
    ConvexOn ℝ (Set.Iio (0 : ℝ)) (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) :=
  (dihedralSchurCurvature_convexOn N hN C₀ S C hC₀ hC hOO).subset
    (Set.subset_univ _) (convex_Iio (0 : ℝ))

/-- **Theorem 3.1 (Domain-localized convexity of `κ_Schur` on `(thetaMin, thetaMax)`)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` on `(thetaMin, thetaMax)`,
`θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)` is convex on `Set.Ioo thetaMin thetaMax`. -/
theorem dihedralSchurCurvature_convexOn_Ioo (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    {thetaMin thetaMax : ℝ}
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef) :
    ConvexOn ℝ (Set.Ioo thetaMin thetaMax)
      (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) := by
  have : Nonempty (Fin (Module.finrank ℝ (bandSubspace N))) :=
    Fin.pos_iff_nonempty.mp (finrank_bandSubspace_pos hN)
  rw [dihedralSchurCurvature_eq_schurCurvature_psdExpSum]
  exact schurCurvature_convexOn_Ioo_of_offDiag_zero _ S _ _ _ _
    (fun θ _ ↦ dihedralBlockBO_psdExpSum_eq_zero N hC₀.2 (fun s hs ↦ (hC s hs).2) θ) hOO
    fun s hs ↦ dihedralBlockBB_posSemidef N (hC s hs).1

/-- **Lemma 4.4 (Domain-localized strict convexity of `κ_Schur` on `(thetaMin, thetaMax)`)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` on `(thetaMin, thetaMax)`,
if at least one nonzero frequency `s₀ ∈ S` has nontrivial band block
`dihedralBlockBB N (C s₀) ≠ 0`, then `θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)` is
strictly convex on `Set.Ioo thetaMin thetaMax`. -/
theorem dihedralSchurCurvature_strictConvexOn_Ioo (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    {thetaMin thetaMax : ℝ}
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef)
    (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ dihedralBlockBB N (C s₀) ≠ 0) :
    StrictConvexOn ℝ (Set.Ioo thetaMin thetaMax)
      (fun θ ↦ dihedralSchurCurvature N (psdExpSum C₀ S C θ)) := by
  have : Nonempty (Fin (Module.finrank ℝ (bandSubspace N))) :=
    Fin.pos_iff_nonempty.mp (finrank_bandSubspace_pos hN)
  rw [dihedralSchurCurvature_eq_schurCurvature_psdExpSum]
  exact schurCurvature_strictConvexOn_Ioo_of_offDiag_zero _ S _ _ _ _
    (fun θ _ ↦ dihedralBlockBO_psdExpSum_eq_zero N hC₀.2 (fun s hs ↦ (hC s hs).2) θ) hOO
    (fun s hs ↦ dihedralBlockBB_posSemidef N (hC s hs).1) hs₀

/-- **Lemma 4.4 (Uniform second-derivative lower bound on `[a, b] ⊆ (thetaMin, thetaMax)`)**:
for `2 ≤ N`, under the standing assumptions `C₀ ⪰ 0` (`D_N`-equivariant),
`C_s ⪰ 0` (`D_N`-equivariant) for all `s ∈ S`, and `H_{OO}(θ) ≻ 0` on `(thetaMin, thetaMax)`,
if at least one nonzero frequency `s₀ ∈ S` has nontrivial band block
`dihedralBlockBB N (C s₀) ≠ 0`, then on every compact interval `[a, b] ⊆ (thetaMin, thetaMax)`
there exists `c_I > 0` such that `κ''_Schur(θ) ≥ c_I` for all `θ ∈ [a, b]`. -/
theorem dihedralSchurCurvature_second_deriv_ge_on_Icc_of_Ioo (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    {thetaMin thetaMax : ℝ}
    (C₀ : Matrix (ZMod N) (ZMod N) ℝ) (S : Finset ℤ) (C : ℤ → Matrix (ZMod N) (ZMod N) ℝ)
    (hC₀ : C₀.PosSemidef ∧ IsDihedralEquivariantMatrix N C₀)
    (hC : ∀ s ∈ S, (C s).PosSemidef ∧ IsDihedralEquivariantMatrix N (C s))
    (hOO : ∀ θ ∈ Set.Ioo thetaMin thetaMax, (dihedralBlockOO N (psdExpSum C₀ S C θ)).PosDef)
    (hs₀ : ∃ s₀ ∈ S, s₀ ≠ 0 ∧ dihedralBlockBB N (C s₀) ≠ 0)
    {a b : ℝ} (ha : thetaMin < a) (hab : a ≤ b) (hb : b < thetaMax) :
    ∃ cI : ℝ, 0 < cI ∧ ∃ κ'' : ℝ → ℝ,
      ∀ θ ∈ Set.Icc a b,
        HasDerivAt (deriv (fun t ↦ dihedralSchurCurvature N (psdExpSum C₀ S C t)))
          (κ'' θ) θ ∧ cI ≤ κ'' θ := by
  have : Nonempty (Fin (Module.finrank ℝ (bandSubspace N))) :=
    Fin.pos_iff_nonempty.mp (finrank_bandSubspace_pos hN)
  rw [dihedralSchurCurvature_eq_schurCurvature_psdExpSum]
  exact schurCurvature_second_deriv_ge_on_Icc_of_Ioo_of_offDiag_zero _ S _ _ _ _
    (fun θ _ ↦ dihedralBlockBO_psdExpSum_eq_zero N hC₀.2 (fun s hs ↦ (hC s hs).2) θ) hOO
    (fun s hs ↦ dihedralBlockBB_posSemidef N (hC s hs).1) hs₀ ha hab hb

end DihedralEquivariance

end Papers.arxiv_2510_20845
