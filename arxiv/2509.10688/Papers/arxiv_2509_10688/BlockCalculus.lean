module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Shan Chen, Hongguo Xu, "Combined
   perturbation bounds for eigenstructure of Hermitian matrices and singular structure of
   general matrices", arXiv:2509.10688v1, https://arxiv.org/abs/2509.10688v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10688.Foundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Block Partitions, Block Spectra, and Matrix Calculus for `arXiv:2509.10688`

This module builds the block-partitioned unitary decomposition API, singular-value set unions,
cast-free tall SVD column-slice decompositions, and the matrix-valued differential/integral
calculus on top of `Papers.«arxiv-2509.10688».Foundations` under standard Lean axioms:

- Order-preserving block index equivalences `blockEquiv` between `Fin (∑ j, n j)` and
  `(j : Fin k) × Fin (n j)`, with explicit prefix-sum offsets `blockOffset` and forward/inverse
  lemmas.
- Column-block slicing `colSlice` ($U = [U_1, \dots, U_k]$) and block-diagonal assembly
  `blockDiagMat` ($\mathrm{diag}(\Lambda_1, \dots, \Lambda_k)$), including Frobenius block-sum
  decompositions, unitary block multiplication/adjoint orthogonality identities, and exact
  complex/real block-diagonal spectra (`spectrum_blockDiagMat`, `spectrum_real_blockDiagMat`).
- Singular-value set `singValSet` with unitary and zero-padding invariance and the block-diagonal
  singular-value union theorem `singValSet_blockDiagMat`.
- Cast-free tall SVD column-slicing `tallSlice` and `tallNullSlice` for `m × m` matrices
  ($W = [W_1, \dots, W_k, W_{k+1}]$ with $\sum_{i=1}^k s_i \le m$), padded tall block assembly
  `tallBlockDiagPad`, unitary block orthogonality, resolution of the identity, block SVD
  expansion, and rectangular $(k + 1) \times k$ Frobenius decompositions
  (`frobNorm_sq_eq_sum_tallBlocks`).
- Entrywise time derivative `matrixDeriv` ($\dot{X}(t)$) with Leibniz product rules,
  conjugate-transpose commutation, affine path derivative `matrixDeriv_one_sub_smul_add_smul`,
  block-slice commutation (`matrixDeriv_colSlice`, `matrixDeriv_tallSlice`,
  `matrixDeriv_tallNullSlice`), skew-Hermiticity of `U(t)ᴴ * matrixDeriv U t` for unitary paths,
  and the integral Frobenius Cauchy–Schwarz / Jensen bounds on `[0, τ]` and `[0, 1]`.

## Main declarations

- `Papers.«arxiv-2509.10688».blockOffset`, `Papers.«arxiv-2509.10688».blockEquiv`,
  `Papers.«arxiv-2509.10688».colSlice`, `Papers.«arxiv-2509.10688».blockDiagMat`.
- `Papers.«arxiv-2509.10688».singValSet`, `Papers.«arxiv-2509.10688».singValSet_blockDiagMat`.
- `Papers.«arxiv-2509.10688».tallBlockDiagPad`, `Papers.«arxiv-2509.10688».tallSlice`,
  `Papers.«arxiv-2509.10688».tallNullSlice`,
  `Papers.«arxiv-2509.10688».frobNorm_sq_eq_sum_tallBlocks`.
- `Papers.«arxiv-2509.10688».frobNorm_sq_eq_sum_colSlice`,
  `Papers.«arxiv-2509.10688».frobNorm_sq_eq_sum_blocks`,
  `Papers.«arxiv-2509.10688».spectrum_blockDiagMat`,
  `Papers.«arxiv-2509.10688».singDown_tallBlockDiagPad`.
- `Papers.«arxiv-2509.10688».matrixDeriv`,
  `Papers.«arxiv-2509.10688».matrixDeriv_mul`,
  `Papers.«arxiv-2509.10688».isSkewHermitian_conjTranspose_mul_matrixDeriv_of_mem_unitaryGroup`,
  `Papers.«arxiv-2509.10688».frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq`,
  `Papers.«arxiv-2509.10688».frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit`.

## Source correspondence

- `combinedbounds-arXiv.tex`, Section 2 (Eq. (2.17),
  Remark 2.2) and Section 3 (Eqs. (3.2)–(3.3), Remark 3.4, Remark 3.5).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2509_10688

/-! ### 4. Block Partitions, Block-Diagonal Matrices, and Block Spectra -/

/-- Prefix sum offset $\sum_{i < j} s(i)$ for a block-size tuple `s : Fin k → ℕ`. -/
def blockOffset {k : ℕ} (s : Fin k → ℕ) (j : Fin k) : ℕ :=
  ∑ i : Fin j.1, s ⟨i.1, i.2.trans j.2⟩

/-- Definitional expansion of `blockOffset`. -/
theorem blockOffset_def {k : ℕ} (s : Fin k → ℕ) (j : Fin k) :
    blockOffset s j = ∑ i : Fin j.1, s ⟨i.1, i.2.trans j.2⟩ := rfl

/-- The initial prefix offset `blockOffset s 0` vanishes. -/
@[simp, grind =]
theorem blockOffset_zero {k : ℕ} (s : Fin (k + 1) → ℕ) : blockOffset s 0 = 0 := by
  simp [blockOffset_def]

/-- Stepping `blockOffset` along `Fin.succ` adds `s j.castSucc`. -/
theorem blockOffset_succ {k : ℕ} (s : Fin (k + 1) → ℕ) (j : Fin k) :
    blockOffset s j.succ = blockOffset s j.castSucc + s j.castSucc := by
  rw [blockOffset_def, blockOffset_def]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl) (congrArg s (Fin.ext rfl))

private theorem sum_filter_lt_eq_blockOffset {k : ℕ} (s : Fin k → ℕ) (j : Fin k) :
    ∑ i ∈ Finset.univ.filter (· < j), s i = blockOffset s j := by
  rw [blockOffset_def]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b _ ↦ ⟨⟨b.1, b.2.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Every block interval `[blockOffset s j, blockOffset s j + s j)` fits inside `∑ i, s i`. -/
theorem blockOffset_add_le_sum {k : ℕ} (s : Fin k → ℕ) (j : Fin k) :
    blockOffset s j + s j ≤ ∑ i : Fin k, s i := by
  rw [← sum_filter_lt_eq_blockOffset, add_comm]
  have hj : j ∉ Finset.univ.filter (· < j) := by simp
  rw [← Finset.sum_insert hj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem blockOffset_add_le_of_lt {k : ℕ} {s : Fin k → ℕ} {j₁ j₂ : Fin k}
    (hj : j₁ < j₂) : blockOffset s j₁ + s j₁ ≤ blockOffset s j₂ := by
  rw [← sum_filter_lt_eq_blockOffset s j₁, ← sum_filter_lt_eq_blockOffset s j₂, add_comm]
  have hj₁ : j₁ ∉ Finset.univ.filter (· < j₁) := by simp
  rw [← Finset.sum_insert hj₁]
  refine Finset.sum_le_sum_of_subset fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hj
  · exact (Finset.mem_filter.mp hx').2.trans hj

/-- Order-preserving index map sending `⟨j, r⟩ : (j : Fin k) × Fin (s j)` to
`blockOffset s j + r` in `Fin (∑ j, s j)`. -/
def blockEmbed {k : ℕ} (s : Fin k → ℕ) (p : (j : Fin k) × Fin (s j)) : Fin (∑ j, s j) :=
  ⟨blockOffset s p.1 + p.2.1,
    lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _) (blockOffset_add_le_sum s p.1)⟩

/-- `blockEmbed s` is a bijection between `(j : Fin k) × Fin (s j)` and `Fin (∑ j, s j)`. -/
theorem blockEmbed_bijective {k : ℕ} (s : Fin k → ℕ) : Function.Bijective (blockEmbed s) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h ↦ ?_, by simp [Fintype.card_sigma]⟩
  have hval : blockOffset s j₁ + r₁.1 = blockOffset s j₂ + r₂.1 := Fin.mk.inj h
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle := blockOffset_add_le_of_lt (s := s) hlt; have := r₁.2; omega
    · have hle := blockOffset_add_le_of_lt (s := s) hlt; have := r₂.2; omega
  subst hj
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval)))

/-- Order-preserving equivalence between `Fin (∑ j, s j)` and the sigma index
`(j : Fin k) × Fin (s j)`, matching block concatenation `[U_0, ..., U_{k-1}]`. -/
def blockEquiv {k : ℕ} (s : Fin k → ℕ) : Fin (∑ j, s j) ≃ (j : Fin k) × Fin (s j) :=
  (Equiv.ofBijective (blockEmbed s) (blockEmbed_bijective s)).symm

/-- Forward formula for `(blockEquiv s).symm`. -/
@[simp, grind =]
theorem blockEquiv_symm_apply_val {k : ℕ} (s : Fin k → ℕ) (p : (j : Fin k) × Fin (s j)) :
    ((blockEquiv s).symm p).1 = blockOffset s p.1 + p.2.1 := rfl

/-- Explicit characterization of `blockEquiv s a = ⟨j, r⟩`. -/
theorem blockEquiv_eq_iff {k : ℕ} (s : Fin k → ℕ) (a : Fin (∑ j, s j))
    (j : Fin k) (r : Fin (s j)) :
    blockEquiv s a = ⟨j, r⟩ ↔ a.1 = blockOffset s j + r.1 := by
  rw [← (blockEquiv s).eq_symm_apply, Fin.ext_iff, blockEquiv_symm_apply_val]

/-- Extraction of the `j`-th column block `U_j : Matrix m (Fin (s j)) ℂ` from
`U : Matrix m (Fin (∑ j, s j)) ℂ`. -/
def colSlice {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) : Matrix m (Fin (s j)) ℂ :=
  Matrix.of fun r c ↦ U r ((blockEquiv s).symm ⟨j, c⟩)

/-- Definitional expansion of `colSlice`. -/
theorem colSlice_def {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) :
    colSlice U j = Matrix.of fun r c ↦ U r ((blockEquiv s).symm ⟨j, c⟩) := rfl

/-- Entrywise expansion of `colSlice`. -/
@[simp, grind =] theorem colSlice_apply {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) (r : m) (c : Fin (s j)) :
    colSlice U j r c = U r ((blockEquiv s).symm ⟨j, c⟩) := rfl

/-- `colSlice` respects matrix addition. -/
@[simp, grind =] theorem colSlice_add {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U V : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) :
    colSlice (U + V) j = colSlice U j + colSlice V j := rfl

/-- `colSlice` respects matrix subtraction. -/
@[simp, grind =] theorem colSlice_sub {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U V : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) :
    colSlice (U - V) j = colSlice U j - colSlice V j := rfl

/-- `colSlice` commutes with scalar multiplication. -/
@[simp, grind =] theorem colSlice_smul {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (c : ℂ) (U : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) :
    colSlice (c • U) j = c • colSlice U j := rfl

/-- `colSlice` of zero is zero. -/
@[simp, grind =] theorem colSlice_zero {m : Type*} {k : ℕ} {s : Fin k → ℕ} (j : Fin k) :
    colSlice (0 : Matrix m (Fin (∑ j, s j)) ℂ) j = 0 := rfl

/-- Left multiplication commutes with `colSlice`: `colSlice (A * U) j = A * colSlice U j`. -/
theorem colSlice_mul_left {l m : Type*} [Fintype m] {k : ℕ} {s : Fin k → ℕ}
    (A : Matrix l m ℂ) (U : Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) :
    colSlice (A * U) j = A * colSlice U j := by
  ext r c; simp only [colSlice_apply, Matrix.mul_apply]

/-- Assembling column slices back from a family `B : ∀ j : Fin k, Matrix m (Fin (s j)) ℂ`. -/
def ofColSlices {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (B : ∀ j : Fin k, Matrix m (Fin (s j)) ℂ) : Matrix m (Fin (∑ j, s j)) ℂ :=
  Matrix.of fun r a ↦ B (blockEquiv s a).1 r (blockEquiv s a).2

/-- Slicing `ofColSlices B` at block `j` recovers `B j`. -/
@[simp, grind =] theorem colSlice_ofColSlices {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (B : ∀ j : Fin k, Matrix m (Fin (s j)) ℂ) (j : Fin k) :
    colSlice (ofColSlices B) j = B j := by
  ext r c; simp only [colSlice_apply, ofColSlices, Matrix.of_apply]
  exact congrArg (fun p : (i : Fin k) × Fin (s i) ↦ B p.1 r p.2)
    ((blockEquiv s).apply_symm_apply ⟨j, c⟩)

/-- Reassembling the column slices of `U` recovers `U`. -/
@[simp, grind =] theorem ofColSlices_colSlice {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ) : ofColSlices (colSlice U) = U := by
  ext r a; simp only [ofColSlices, colSlice_apply, Matrix.of_apply]
  rw [Sigma.eta, Equiv.symm_apply_apply]

/-- Squared Frobenius norm of `U` decomposes as the sum of squared Frobenius norms of its column
slices `colSlice U j`. -/
theorem frobNorm_sq_eq_sum_colSlice {m : Type*} [Fintype m] {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ) :
    frobNorm U ^ 2 = ∑ j : Fin k, frobNorm (colSlice U j) ^ 2 := by
  simp only [frobNorm_sq_eq_sum_norm_sq, colSlice_apply]
  rw [Finset.sum_comm]
  have hcol := (Equiv.sum_comp (blockEquiv s).symm (fun a ↦ ∑ r : m, ‖U r a‖ ^ 2)).symm
  rw [hcol, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Block-diagonal matrix $\mathrm{diag}(\Lambda_0, \ldots, \Lambda_{k-1})$ indexed on both sides
by `Fin (∑ j, s j)`. -/
def blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ :=
  Matrix.reindex (blockEquiv s).symm (blockEquiv s).symm (Matrix.blockDiagonal' L)

/-- Definitional expansion of `blockDiagMat`. -/
theorem blockDiagMat_def {k : ℕ} {s : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    blockDiagMat L =
      Matrix.reindex (blockEquiv s).symm (blockEquiv s).symm (Matrix.blockDiagonal' L) := rfl

/-- `blockDiagMat` maps `0` to `0`. -/
@[simp, grind =] theorem blockDiagMat_zero {k : ℕ} {s : Fin k → ℕ} :
    blockDiagMat (0 : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) = 0 := by
  simp [blockDiagMat_def]

/-- `blockDiagMat` of identity blocks is the identity matrix. -/
@[simp] theorem blockDiagMat_one {k : ℕ} {s : Fin k → ℕ} :
    blockDiagMat (fun j : Fin k ↦ (1 : Matrix (Fin (s j)) (Fin (s j)) ℂ)) = 1 := by
  rw [blockDiagMat_def,
    show (fun j : Fin k ↦ (1 : Matrix (Fin (s j)) (Fin (s j)) ℂ)) = 1 from rfl,
    Matrix.blockDiagonal'_one]
  ext a b; simp [Matrix.one_apply]

/-- `blockDiagMat` respects pointwise block addition. -/
@[simp] theorem blockDiagMat_add {k : ℕ} {s : Fin k → ℕ}
    (L₁ L₂ : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    blockDiagMat (fun j ↦ L₁ j + L₂ j) = blockDiagMat L₁ + blockDiagMat L₂ := by
  rw [blockDiagMat_def, show (fun j ↦ L₁ j + L₂ j) = L₁ + L₂ from rfl, Matrix.blockDiagonal'_add]
  ext a b; simp [blockDiagMat_def]

/-- `blockDiagMat` respects pointwise block subtraction. -/
@[simp] theorem blockDiagMat_sub {k : ℕ} {s : Fin k → ℕ}
    (L₁ L₂ : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    blockDiagMat (fun j ↦ L₁ j - L₂ j) = blockDiagMat L₁ - blockDiagMat L₂ := by
  rw [blockDiagMat_def, show (fun j ↦ L₁ j - L₂ j) = L₁ - L₂ from rfl, Matrix.blockDiagonal'_sub]
  ext a b; simp [blockDiagMat_def]

/-- `blockDiagMat` commutes with scalar multiplication. -/
@[simp] theorem blockDiagMat_smul {k : ℕ} {s : Fin k → ℕ} (c : ℂ)
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    blockDiagMat (fun j ↦ c • L j) = c • blockDiagMat L := by
  rw [blockDiagMat_def, show (fun j ↦ c • L j) = c • L from rfl, Matrix.blockDiagonal'_smul]
  ext a b; simp [blockDiagMat_def]

/-- `blockDiagMat` commutes with conjugate transposition. -/
@[simp] theorem blockDiagMat_conjTranspose {k : ℕ} {s : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    (blockDiagMat L)ᴴ = blockDiagMat (fun j ↦ (L j)ᴴ) := by simp [blockDiagMat_def]

/-- `blockDiagMat` respects pointwise block multiplication. -/
@[simp] theorem blockDiagMat_mul {k : ℕ} {s : Fin k → ℕ}
    (L₁ L₂ : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    blockDiagMat L₁ * blockDiagMat L₂ = blockDiagMat (fun j ↦ L₁ j * L₂ j) := by
  simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.blockDiagonal'_mul]

/-- A block-diagonal matrix with Hermitian blocks is Hermitian. -/
theorem isHermitian_blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    {L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hL : ∀ j, (L j).IsHermitian) : (blockDiagMat L).IsHermitian := by
  rw [Matrix.IsHermitian, blockDiagMat_conjTranspose]; congr 1; funext j; exact (hL j).eq

/-- A block-diagonal matrix with unitary blocks is unitary. -/
theorem mem_unitaryGroup_blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    {Q : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hQ : ∀ j, Q j ∈ Matrix.unitaryGroup (Fin (s j)) ℂ) :
    blockDiagMat Q ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockDiagMat_conjTranspose,
    blockDiagMat_mul]
  have h1 : (fun j ↦ Q j * (Q j)ᴴ) = fun j ↦ (1 : Matrix (Fin (s j)) (Fin (s j)) ℂ) :=
    funext fun j ↦ by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hQ j)
  rw [h1, blockDiagMat_one]

/-- Squared Frobenius norm of `blockDiagMat L` equals the sum of squared Frobenius norms of its
diagonal blocks. -/
theorem frobNorm_blockDiagMat_sq {k : ℕ} {s : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    frobNorm (blockDiagMat L) ^ 2 = ∑ j : Fin k, frobNorm (L j) ^ 2 := by
  rw [blockDiagMat_def, frobNorm_reindex]
  simp only [frobNorm_sq_eq_sum_norm_sq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hzero : ∀ j' : Fin k, j' ≠ j →
      ∑ c : Fin (s j'), ‖Matrix.blockDiagonal' L ⟨j, r⟩ ⟨j', c⟩‖ ^ 2 = 0 := fun j' hne ↦ by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne L r c hne.symm, norm_zero, sq, mul_zero]
  rw [Finset.sum_eq_single j (fun j' _ hne ↦ hzero j' hne)
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.blockDiagonal'_apply_eq]

/-- Product with a block-diagonal matrix slices columnwise:
`colSlice (U * blockDiagMat L) j = colSlice U j * L j`. -/
@[simp, grind =]
theorem colSlice_mul_blockDiagMat {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ)
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) (j : Fin k) :
    colSlice (U * blockDiagMat L) j = colSlice U j * L j := by
  ext r c
  simp only [colSlice_apply, Matrix.mul_apply]
  have hsum : ∑ a : Fin (∑ i, s i), U r a * blockDiagMat L a ((blockEquiv s).symm ⟨j, c⟩) =
      ∑ p : (i : Fin k) × Fin (s i),
        U r ((blockEquiv s).symm p) *
          blockDiagMat L ((blockEquiv s).symm p) ((blockEquiv s).symm ⟨j, c⟩) :=
    (Equiv.sum_comp (blockEquiv s).symm _).symm
  rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.blockDiagonal'_apply_eq]
  · intro i _ hij
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [blockDiagMat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [Matrix.blockDiagonal'_apply_ne L l c hij, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Block multiplication by a column-sliced matrix:
`U * V = ∑ j, colSlice U j * (colSlice Vᴴ j)ᴴ` when `U : Matrix m (Fin (∑ j, s j)) ℂ` and
`V : Matrix (Fin (∑ j, s j)) n ℂ`. -/
theorem mul_eq_sum_colSlice {m n : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : Matrix m (Fin (∑ j, s j)) ℂ) (V : Matrix (Fin (∑ j, s j)) n ℂ) :
    U * V = ∑ j : Fin k, colSlice U j * (colSlice Vᴴ j)ᴴ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply]
  have hsum := (Equiv.sum_comp (blockEquiv s).symm fun a ↦ U r a * V a c).symm
  rw [hsum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [colSlice_apply, Matrix.conjTranspose_apply, star_star]

/-- If `U` is unitary (`U ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ`), its column slices satisfy
`(colSlice U i)ᴴ * colSlice U j = if i = j then 1 else 0`. -/
theorem colSlice_conjTranspose_mul_colSlice_of_mem_unitaryGroup {k : ℕ} {s : Fin k → ℕ}
    {U : Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ) (i j : Fin k) :
    (colSlice U i)ᴴ * colSlice U j =
      if h : i = j then cast (by subst h; rfl) (1 : Matrix (Fin (s i)) (Fin (s i)) ℂ) else 0 := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  ext r c
  rw [Matrix.mul_apply]
  have hent := congrFun (congrFun hUU ((blockEquiv s).symm ⟨i, r⟩)) ((blockEquiv s).symm ⟨j, c⟩)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hent
  change ∑ a : Fin (∑ j, s j), star (U a ((blockEquiv s).symm ⟨i, r⟩)) *
      U a ((blockEquiv s).symm ⟨j, c⟩) = _
  rw [hent]
  split_ifs with hij
  · subst hij
    rw [cast_eq, Matrix.one_apply, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
  · rw [Matrix.one_apply_ne (fun h ↦ hij (congrArg Sigma.fst ((blockEquiv s).symm.injective h)))]
    simp

/-- For unitary `U`, each column slice `colSlice U j` has orthonormal columns:
`(colSlice U j)ᴴ * colSlice U j = 1`. -/
theorem colSlice_orthonormalCols_of_mem_unitaryGroup {k : ℕ} {s : Fin k → ℕ}
    {U : Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ) (j : Fin k) :
    (colSlice U j)ᴴ * colSlice U j = 1 := by
  simpa using colSlice_conjTranspose_mul_colSlice_of_mem_unitaryGroup hU j j

/-- For unitary `U`, off-diagonal slice inner products vanish:
`i ≠ j → (colSlice U i)ᴴ * colSlice U j = 0`. -/
theorem colSlice_conjTranspose_mul_colSlice_ne {k : ℕ} {s : Fin k → ℕ}
    {U : Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ) {i j : Fin k} (hij : i ≠ j) :
    (colSlice U i)ᴴ * colSlice U j = 0 := by
  simpa [hij] using colSlice_conjTranspose_mul_colSlice_of_mem_unitaryGroup hU i j

/-- Resolution of the identity into slice projectors: for unitary `U`,
`∑ j : Fin k, colSlice U j * (colSlice U j)ᴴ = 1`. -/
theorem sum_colSlice_mul_conjTranspose_of_mem_unitaryGroup {k : ℕ} {s : Fin k → ℕ}
    {U : Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ) :
    ∑ j : Fin k, colSlice U j * (colSlice U j)ᴴ = 1 := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hmul := mul_eq_sum_colSlice U Uᴴ
  rw [hUU, Matrix.conjTranspose_conjTranspose] at hmul
  exact hmul.symm

/-- Generalized block Frobenius norm decomposition: for unitary `U` and `V` partitioned by `s₁`
and `s₂`, `frobNorm A ^ 2 = ∑ i, ∑ j, frobNorm ((colSlice U i)ᴴ * A * colSlice V j) ^ 2`. -/
theorem frobNorm_sq_eq_sum_blocks {k₁ k₂ : ℕ} {s₁ : Fin k₁ → ℕ} {s₂ : Fin k₂ → ℕ}
    {U : Matrix (Fin (∑ i, s₁ i)) (Fin (∑ i, s₁ i)) ℂ}
    {V : Matrix (Fin (∑ j, s₂ j)) (Fin (∑ j, s₂ j)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ i, s₁ i)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j, s₂ j)) ℂ)
    (A : Matrix (Fin (∑ i, s₁ i)) (Fin (∑ j, s₂ j)) ℂ) :
    frobNorm A ^ 2 = ∑ i : Fin k₁, ∑ j : Fin k₂,
      frobNorm ((colSlice U i)ᴴ * A * colSlice V j) ^ 2 := by
  have hUV : frobNorm (Uᴴ * A * V) ^ 2 = frobNorm A ^ 2 := by
    have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin (∑ i, s₁ i)) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    rw [frobNorm_mul_mem_unitaryGroup hV, frobNorm_mem_unitaryGroup_mul hUstar]
  rw [← hUV, frobNorm_sq_eq_sum_colSlice (Uᴴ * A * V), Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcolV : colSlice (Uᴴ * A * V) j = Uᴴ * A * colSlice V j := by
    simp only [Matrix.mul_assoc, colSlice_mul_left]
  rw [hcolV, ← frobNorm_conjTranspose (Uᴴ * A * colSlice V j),
    frobNorm_sq_eq_sum_colSlice ((Uᴴ * A * colSlice V j)ᴴ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrowU : colSlice (Uᴴ * A * colSlice V j)ᴴ i = ((colSlice U i)ᴴ * A * colSlice V j)ᴴ := by
    ext c r
    simp only [colSlice_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul',
      star_star, Finset.sum_mul]
  rw [hrowU, frobNorm_conjTranspose]

private def diagBlock {k : ℕ} {s : Fin k → ℕ}
    (X : Matrix (Fin (∑ i, s i)) (Fin (∑ i, s i)) ℂ) (j : Fin k) :
    Matrix (Fin (s j)) (Fin (s j)) ℂ :=
  Matrix.of fun r c ↦ X ((blockEquiv s).symm ⟨j, r⟩) ((blockEquiv s).symm ⟨j, c⟩)

private theorem diagBlock_mul_eq_one_of_mul_blockDiagMat_eq_one {k : ℕ} {s : Fin k → ℕ}
    {X : Matrix (Fin (∑ i, s i)) (Fin (∑ i, s i)) ℂ}
    {M : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hXM : X * blockDiagMat M = 1) (j : Fin k) : diagBlock X j * M j = 1 := by
  have hslice := congrArg (fun Y ↦ colSlice Y j) hXM
  rw [colSlice_mul_blockDiagMat] at hslice
  ext r c
  have hent := congrFun (congrFun hslice ((blockEquiv s).symm ⟨j, r⟩)) c
  simp only [Matrix.mul_apply, colSlice_apply, diagBlock, Matrix.of_apply] at hent ⊢
  rw [hent, Matrix.one_apply, Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq, Sigma.mk.injEq, heq_eq_eq, true_and]

/-- `blockDiagMat M` is a unit if and only if every block `M j` is a unit. -/
theorem isUnit_blockDiagMat_iff {k : ℕ} {s : Fin k → ℕ}
    (M : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    IsUnit (blockDiagMat M) ↔ ∀ j : Fin k, IsUnit (M j) := by
  constructor
  · rintro ⟨u, hu⟩ j
    let X : Matrix (Fin (∑ i, s i)) (Fin (∑ i, s i)) ℂ := u⁻¹.val
    have hleft : X * blockDiagMat M = 1 := by change u⁻¹.val * _ = 1; rw [← hu, Units.inv_mul]
    have hright : blockDiagMat M * X = 1 := by change _ * u⁻¹.val = 1; rw [← hu, Units.mul_inv]
    have hright' : Xᴴ * blockDiagMat (fun i ↦ (M i)ᴴ) = 1 := by
      simpa only [Matrix.conjTranspose_mul, blockDiagMat_conjTranspose,
        Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hright
    have h1 := diagBlock_mul_eq_one_of_mul_blockDiagMat_eq_one hleft j
    have h2 := congrArg Matrix.conjTranspose
      (diagBlock_mul_eq_one_of_mul_blockDiagMat_eq_one hright' j)
    have hdb : (diagBlock Xᴴ j)ᴴ = diagBlock X j := by ext r c; simp [diagBlock]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdb,
      Matrix.conjTranspose_one] at h2
    exact ⟨⟨M j, diagBlock X j, h2, h1⟩, rfl⟩
  · intro h
    let N : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ := fun j ↦ (h j).unit⁻¹.val
    have hMN : blockDiagMat M * blockDiagMat N = 1 := by
      rw [blockDiagMat_mul, show (fun j ↦ M j * N j) = fun _ ↦ 1 from
        funext fun j ↦ (h j).mul_val_inv, blockDiagMat_one]
    have hNM : blockDiagMat N * blockDiagMat M = 1 := by
      rw [blockDiagMat_mul, show (fun j ↦ N j * M j) = fun _ ↦ 1 from
        funext fun j ↦ (h j).val_inv_mul, blockDiagMat_one]
    exact ⟨⟨blockDiagMat M, blockDiagMat N, hMN, hNM⟩, rfl⟩

/-- Complex spectrum of a block-diagonal matrix:
`spectrum ℂ (blockDiagMat L) = ⋃ j, spectrum ℂ (L j)`. -/
theorem spectrum_blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    spectrum ℂ (blockDiagMat L) = ⋃ j : Fin k, spectrum ℂ (L j) := by
  ext μ; simp only [spectrum.mem_iff, Set.mem_iUnion]
  have halg : algebraMap ℂ (Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ) μ - blockDiagMat L =
      blockDiagMat (fun j ↦ algebraMap ℂ (Matrix (Fin (s j)) (Fin (s j)) ℂ) μ - L j) := by
    simp only [Algebra.algebraMap_eq_smul_one, ← blockDiagMat_one, ← blockDiagMat_smul,
      ← blockDiagMat_sub]
  rw [halg, isUnit_blockDiagMat_iff, not_forall]

/-- Real spectrum of a block-diagonal complex matrix:
`spectrum ℝ (blockDiagMat L) = ⋃ j, spectrum ℝ (L j)`. -/
theorem spectrum_real_blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    (L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    spectrum ℝ (blockDiagMat L) = ⋃ j : Fin k, spectrum ℝ (L j) := by
  ext r; simp only [spectrum.mem_iff, Set.mem_iUnion]
  have hsmul : ∀ {N : ℕ},
      algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) r = (r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro N; rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have halg : algebraMap ℝ (Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ) r - blockDiagMat L =
      blockDiagMat (fun j ↦ algebraMap ℝ (Matrix (Fin (s j)) (Fin (s j)) ℂ) r - L j) := by
    simp only [hsmul, ← blockDiagMat_one, ← blockDiagMat_smul, ← blockDiagMat_sub]
  rw [halg, isUnit_blockDiagMat_iff, not_forall]

/-- Characterization of `blockDiagMat L` block-diagonalizing a matrix `A`:
`Uᴴ * A * U = blockDiagMat L` implies `A * colSlice U j = colSlice U j * L j` for every `j`. -/
theorem mul_colSlice_eq_colSlice_mul_of_conjTranspose_mul_eq_blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    {U : Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (∑ j, s j)) ℂ)
    {A : Matrix (Fin (∑ j, s j)) (Fin (∑ j, s j)) ℂ}
    {L : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hdiag : Uᴴ * A * U = blockDiagMat L) (j : Fin k) :
    A * colSlice U j = colSlice U j * L j := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hAU : A * U = U * blockDiagMat L := by
    rw [← Matrix.one_mul A, ← hUU, Matrix.mul_assoc U, Matrix.mul_assoc U, hdiag]
  rw [← colSlice_mul_left A U j, hAU, colSlice_mul_blockDiagMat]

/-! ### 4B. Singular-Value Sets and Block-Diagonal Singular-Value Unions -/

/-- Set of the `Fintype.card n` singular values `singDownVec B` of `B : Matrix m n ℂ`. -/
def singValSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) : Set ℝ :=
  Set.range (singDownVec B)

/-- Definitional expansion of `singValSet`. -/
theorem singValSet_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    singValSet B = Set.range (singDownVec B) := rfl

/-- When `n` is nonempty, `singValSet B` is nonempty. -/
theorem singValSet_nonempty {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    (B : Matrix m n ℂ) : (singValSet B).Nonempty := by
  have : Nonempty (Fin (Fintype.card n)) := ⟨⟨0, Fintype.card_pos⟩⟩
  exact Set.range_nonempty (singDownVec B)

/-- `singValSet B` is finite. -/
theorem singValSet_finite {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) : (singValSet B).Finite := Set.finite_range (singDownVec B)

/-- Every element of `singValSet B` is nonnegative. -/
theorem nonneg_of_mem_singValSet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B : Matrix m n ℂ} {σ : ℝ} (hσ : σ ∈ singValSet B) : 0 ≤ σ := by
  rcases hσ with ⟨i, rfl⟩; exact singDownVec_nonneg B i

/-- Two-sided unitary invariance of `singDownVec` (`W * B * Vᴴ`). -/
theorem singDownVec_unitary_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (B : Matrix m n ℂ) :
    singDownVec (W * B * Vᴴ) = singDownVec B := by
  ext i
  have hdiag := congrFun (congrFun (singDown_unitary_mul_conjTranspose hW hV B) i) i
  simp only [singDown_apply_same] at hdiag; exact Complex.ofReal_injective hdiag

/-- `tallDiagPad` preserves `singDownVec`. -/
@[simp, grind =] theorem singDownVec_tallDiagPad {m n : ℕ} (hmn : n ≤ m)
    (S : Matrix (Fin n) (Fin n) ℂ) : singDownVec (tallDiagPad hmn S) = singDownVec S := by
  ext i
  have hdiag := congrFun (congrFun (singDown_tallDiagPad hmn S) i) i
  simp only [singDown_apply_same] at hdiag; exact Complex.ofReal_injective hdiag

/-- Left multiplication by an isometric matrix (`Wᴴ * W = 1`) preserves `singValSet`. -/
theorem singValSet_isometry_mul {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix p m ℂ} (hW : Wᴴ * W = 1) (B : Matrix m n ℂ) :
    singValSet (W * B) = singValSet B := by
  simp only [singValSet_def, singDownVec_isometry_mul hW]

/-- Two-sided unitary invariance of `singValSet` (`W * B * Vᴴ`). -/
theorem singValSet_unitary_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (B : Matrix m n ℂ) :
    singValSet (W * B * Vᴴ) = singValSet B := by
  simp only [singValSet_def, singDownVec_unitary_mul_conjTranspose hW hV]

/-- Two-sided unitary invariance of `singValSet` (`W * B * V`). -/
theorem singValSet_unitary_mul_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {W : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) (B : Matrix m n ℂ) :
    singValSet (W * B * V) = singValSet B := by
  have hVstar : Vᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV
  simpa only [Matrix.conjTranspose_conjTranspose] using
    singValSet_unitary_mul_conjTranspose hW hVstar B

/-- `tallDiagPad` preserves `singValSet`. -/
@[simp, grind =] theorem singValSet_tallDiagPad {m n : ℕ} (hmn : n ≤ m)
    (S : Matrix (Fin n) (Fin n) ℂ) : singValSet (tallDiagPad hmn S) = singValSet S := by
  simp only [singValSet_def, singDownVec_tallDiagPad]

private theorem isUnit_diagonal_iff {N : ℕ} (d : Fin N → ℂ) :
    IsUnit (Matrix.diagonal d) ↔ ∀ i : Fin N, d i ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ i hdi
    have hmul : Matrix.diagonal d * u⁻¹.val = 1 := by rw [← hu, Units.mul_inv]
    have hii := congrFun (congrFun hmul i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    have hzero : ∑ k : Fin N, Matrix.diagonal d i k * u⁻¹.val k i = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      obtain rfl | hik := eq_or_ne i k
      · simp [hdi]
      · simp [Matrix.diagonal_apply_ne _ hik]
    rw [hzero] at hii; exact zero_ne_one hii
  · intro hd
    refine ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹), ?_, ?_⟩, rfl⟩
    · rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 from
        funext fun i ↦ mul_inv_cancel₀ (hd i), Matrix.diagonal_one]
    · rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 from
        funext fun i ↦ inv_mul_cancel₀ (hd i), Matrix.diagonal_one]

private theorem spectrum_real_conjTranspose_unitary_mul {N : ℕ}
    {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (D : Matrix (Fin N) (Fin N) ℂ) : spectrum ℝ (Vᴴ * D * V) = spectrum ℝ D := by
  have hVV1 : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hVV2 : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  let uV : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨V, Vᴴ, hVV1, hVV2⟩
  ext x; simp only [spectrum.mem_iff]
  have hconj : algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) x - Vᴴ * D * V =
      uV⁻¹.val * (algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) x - D) * uV.val := by
    change algebraMap ℝ _ x - Vᴴ * D * V = Vᴴ * (algebraMap ℝ _ x - D) * V
    rw [Matrix.mul_sub, Matrix.sub_mul, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      smul_mul_assoc, Matrix.mul_one, hVV2]
  rw [hconj, IsUnit.mul_iff, IsUnit.mul_iff]; simp [uV.isUnit]

/-- For a square complex matrix `M`, `σ ∈ singValSet M` if and only if `0 ≤ σ` and
`σ ^ 2 ∈ spectrum ℝ (Mᴴ * M)`. -/
theorem mem_singValSet_iff_sq_mem_spectrum_real {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (σ : ℝ) :
    σ ∈ singValSet M ↔ 0 ≤ σ ∧ σ ^ 2 ∈ spectrum ℝ (Mᴴ * M) := by
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  set d : Fin N → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i.1
  have hrange : singValSet M = Set.range d := by
    ext x; simp only [singValSet_def, Set.mem_range, singDownVec_apply, d]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨finCongr (Fintype.card_fin N) i, hi⟩,
      fun ⟨j, hj⟩ ↦ ⟨(finCongr (Fintype.card_fin N)).symm j, hj⟩⟩
  have hU1 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hM' : M = U * Matrix.diagonal (fun i : Fin N ↦ (d i : ℂ)) * V := hM
  have hgram : Mᴴ * M = Vᴴ * Matrix.diagonal (fun i : Fin N ↦ ((d i ^ 2 : ℝ) : ℂ)) * V := by
    conv_lhs => rw [hM']
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; simp [RCLike.star_def, sq]
  have hspec : ∀ x : ℝ,
      x ∈ spectrum ℝ (Matrix.diagonal fun i : Fin N ↦ ((d i ^ 2 : ℝ) : ℂ)) ↔
        ∃ i : Fin N, d i ^ 2 = x := fun x ↦ by
    rw [spectrum.mem_iff]
    have hdiag : algebraMap ℝ (Matrix (Fin N) (Fin N) ℂ) x -
        Matrix.diagonal (fun i : Fin N ↦ ((d i ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin N ↦ ((x - d i ^ 2 : ℝ) : ℂ)) := by
      ext i j
      rw [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
        RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_apply, smul_eq_mul]
      obtain rfl | hij := eq_or_ne i j
      · simp
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, isUnit_diagonal_iff, not_forall]
    simp only [not_ne_iff, Complex.ofReal_eq_zero, sub_eq_zero]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [hrange, hgram, spectrum_real_conjTranspose_unitary_mul hV, hspec]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨ hi ▸ LinearMap.singularValues_nonneg _ i.1, i, hi ▸ rfl⟩,
    fun ⟨hσ, i, hi⟩ ↦ ⟨i, (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ i.1) hσ).mp hi⟩⟩

/-- Singular-value set of a block-diagonal square matrix equals the union of the singular-value
sets of its blocks: `singValSet (blockDiagMat S) = ⋃ j : Fin k, singValSet (S j)`. -/
theorem singValSet_blockDiagMat {k : ℕ} {s : Fin k → ℕ}
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    singValSet (blockDiagMat S) = ⋃ j : Fin k, singValSet (S j) := by
  ext σ
  rw [mem_singValSet_iff_sq_mem_spectrum_real, blockDiagMat_conjTranspose, blockDiagMat_mul,
    spectrum_real_blockDiagMat]
  simp only [Set.mem_iUnion, mem_singValSet_iff_sq_mem_spectrum_real]
  exact ⟨fun ⟨hσ, j, hj⟩ ↦ ⟨j, hσ, hj⟩, fun ⟨j, hσ, hj⟩ ↦ ⟨hσ, j, hj⟩⟩

/-! ### 4C. Cast-Free Tall SVD Column Slicing and Block Frobenius Decompositions -/

/-- Size tuple `(s₀, ..., s_{k-1}, m - ∑ j, s j)` for the `(k + 1)`-block tall SVD decomposition. -/
def tallSizes (m : ℕ) {k : ℕ} (s : Fin k → ℕ) : Fin (k + 1) → ℕ :=
  Fin.snoc s (m - ∑ j : Fin k, s j)

/-- Sum of `tallSizes m s` equals `m` whenever `∑ j, s j ≤ m`. -/
@[simp, grind =]
theorem sum_tallSizes {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m) :
    ∑ j : Fin (k + 1), tallSizes m s j = m := by
  rw [Fin.sum_univ_castSucc]; simp only [tallSizes, Fin.snoc_castSucc, Fin.snoc_last]; omega

/-- Cast equivalence from `Fin (∑ j, tallSizes m s j)` to `Fin m` when `∑ j, s j ≤ m`. -/
def tallSizesEquiv {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m) :
    Fin (∑ j : Fin (k + 1), tallSizes m s j) ≃ Fin m :=
  finCongr (sum_tallSizes hle)

/-- Order-preserving index equivalence between `(Fin (∑ j, s j)) ⊕ Fin (m - ∑ j, s j)` and
`Fin m` when `∑ j, s j ≤ m`. -/
def tallSplitEquiv {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m) :
    Fin (∑ j : Fin k, s j) ⊕ Fin (m - ∑ j : Fin k, s j) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))

/-- Left branch of `tallSplitEquiv` casts into `Fin m` via `Fin.castLE`. -/
@[simp, grind =] theorem tallSplitEquiv_inl {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m)
    (a : Fin (∑ j : Fin k, s j)) : tallSplitEquiv hle (Sum.inl a) = Fin.castLE hle a := by
  ext; simp [tallSplitEquiv]

/-- Right branch of `tallSplitEquiv` shifts by `∑ j, s j`. -/
@[simp, grind =] theorem tallSplitEquiv_inr {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m)
    (c : Fin (m - ∑ j : Fin k, s j)) :
    (tallSplitEquiv hle (Sum.inr c)).1 = (∑ j : Fin k, s j) + c.1 := by simp [tallSplitEquiv]

/-- Tall zero-padded block-diagonal matrix $\begin{bmatrix} \mathrm{diag}(S_0, \dots, S_{k-1}) \\
0 \end{bmatrix} \in \mathbb{C}^{m \times (\sum_j s_j)}$ when `∑ j, s j ≤ m`. -/
def tallBlockDiagPad {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    Matrix (Fin m) (Fin (∑ j : Fin k, s j)) ℂ :=
  tallDiagPad hle (blockDiagMat S)

/-- Definitional expansion of `tallBlockDiagPad`. -/
theorem tallBlockDiagPad_def {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    tallBlockDiagPad hle S = tallDiagPad hle (blockDiagMat S) := rfl

/-- `singDown` of `tallBlockDiagPad` agrees with `singDown (blockDiagMat S)`. -/
@[simp, grind =]
theorem singDown_tallBlockDiagPad {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    singDown (tallBlockDiagPad hle S) = singDown (blockDiagMat S) :=
  singDown_tallDiagPad hle (blockDiagMat S)

/-- Unitary invariance for `tallBlockDiagPad`:
`singDown (W * tallBlockDiagPad hle S * Vᴴ) = singDown (blockDiagMat S)`. -/
theorem singDown_unitary_mul_tallBlockDiagPad_mul_conjTranspose {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ j : Fin k, s j ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ}
    {V : Matrix (Fin (∑ j : Fin k, s j)) (Fin (∑ j : Fin k, s j)) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, s j)) ℂ)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    singDown (W * tallBlockDiagPad hle S * Vᴴ) = singDown (blockDiagMat S) := by
  rw [singDown_unitary_mul_conjTranspose hW hV, singDown_tallBlockDiagPad]

/-- Singular-value set of `tallBlockDiagPad hle S` equals the union of block singular-value sets. -/
@[simp, grind =]
theorem singValSet_tallBlockDiagPad {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ j : Fin k, s j ≤ m)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    singValSet (tallBlockDiagPad hle S) = ⋃ j : Fin k, singValSet (S j) := by
  rw [tallBlockDiagPad_def, singValSet_tallDiagPad, singValSet_blockDiagMat]

/-- Singular-value set of a tall block SVD `W * tallBlockDiagPad hle S * Vᴴ` equals the union of
the singular-value sets of the diagonal blocks `S j`. -/
theorem singValSet_unitary_mul_tallBlockDiagPad_mul_conjTranspose {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ j : Fin k, s j ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ}
    {V : Matrix (Fin (∑ j : Fin k, s j)) (Fin (∑ j : Fin k, s j)) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, s j)) ℂ)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    singValSet (W * tallBlockDiagPad hle S * Vᴴ) = ⋃ j : Fin k, singValSet (S j) := by
  rw [singValSet_unitary_mul_conjTranspose hW hV, singValSet_tallBlockDiagPad]

/-- Cast-free extraction of the `j`-th leading column block `W_j : Matrix p (Fin (s j)) ℂ` from a
matrix `W : Matrix p (Fin m) ℂ` when `hle : ∑ i : Fin k, s i ≤ m`. -/
def tallSlice {p : Type*} {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    (W : Matrix p (Fin m) ℂ) (j : Fin k) : Matrix p (Fin (s j)) ℂ :=
  Matrix.of fun r c ↦ W r (Fin.castLE hle ((blockEquiv s).symm ⟨j, c⟩))

/-- Definitional expansion of `tallSlice`. -/
theorem tallSlice_def {p : Type*} {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    (W : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hle W j =
      Matrix.of fun r c ↦ W r (Fin.castLE hle ((blockEquiv s).symm ⟨j, c⟩)) := rfl

/-- Entrywise expansion of `tallSlice`. -/
@[simp, grind =] theorem tallSlice_apply {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : Matrix p (Fin m) ℂ) (j : Fin k) (r : p) (c : Fin (s j)) :
    tallSlice hle W j r c = W r (Fin.castLE hle ((blockEquiv s).symm ⟨j, c⟩)) := rfl

/-- Cast-free extraction of the trailing `(k + 1)`-st column block
`W_{k+1} : Matrix p (Fin (m - ∑ i, s i)) ℂ` from `W : Matrix p (Fin m) ℂ` when
`hle : ∑ i : Fin k, s i ≤ m`. -/
def tallNullSlice {p : Type*} {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    (W : Matrix p (Fin m) ℂ) : Matrix p (Fin (m - ∑ i : Fin k, s i)) ℂ :=
  Matrix.of fun r c ↦ W r ⟨(∑ i : Fin k, s i) + c.1, by omega⟩

/-- Definitional expansion of `tallNullSlice`. -/
theorem tallNullSlice_def {p : Type*} {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    (W : Matrix p (Fin m) ℂ) :
    tallNullSlice hle W = Matrix.of fun r c ↦ W r ⟨(∑ i : Fin k, s i) + c.1, by omega⟩ := rfl

/-- Entrywise expansion of `tallNullSlice`. -/
@[simp, grind =] theorem tallNullSlice_apply {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : Matrix p (Fin m) ℂ) (r : p)
    (c : Fin (m - ∑ i : Fin k, s i)) :
    tallNullSlice hle W r c = W r ⟨(∑ i : Fin k, s i) + c.1, by omega⟩ := rfl

/-- `tallSlice` respects matrix addition. -/
@[simp, grind =] theorem tallSlice_add {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W₁ W₂ : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hle (W₁ + W₂) j = tallSlice hle W₁ j + tallSlice hle W₂ j := rfl

/-- `tallSlice` respects matrix subtraction. -/
@[simp, grind =] theorem tallSlice_sub {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W₁ W₂ : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hle (W₁ - W₂) j = tallSlice hle W₁ j - tallSlice hle W₂ j := rfl

/-- `tallSlice` commutes with scalar multiplication. -/
@[simp, grind =] theorem tallSlice_smul {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (c : ℂ) (W : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hle (c • W) j = c • tallSlice hle W j := rfl

/-- `tallSlice` of zero is zero. -/
@[simp, grind =] theorem tallSlice_zero {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (j : Fin k) :
    tallSlice hle (0 : Matrix p (Fin m) ℂ) j = 0 := rfl

/-- `tallNullSlice` respects matrix addition. -/
@[simp, grind =] theorem tallNullSlice_add {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W₁ W₂ : Matrix p (Fin m) ℂ) :
    tallNullSlice hle (W₁ + W₂) = tallNullSlice hle W₁ + tallNullSlice hle W₂ := rfl

/-- `tallNullSlice` respects matrix subtraction. -/
@[simp, grind =] theorem tallNullSlice_sub {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W₁ W₂ : Matrix p (Fin m) ℂ) :
    tallNullSlice hle (W₁ - W₂) = tallNullSlice hle W₁ - tallNullSlice hle W₂ := rfl

/-- `tallNullSlice` commutes with scalar multiplication. -/
@[simp, grind =] theorem tallNullSlice_smul {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (c : ℂ) (W : Matrix p (Fin m) ℂ) :
    tallNullSlice hle (c • W) = c • tallNullSlice hle W := rfl

/-- `tallNullSlice` of zero is zero. -/
@[simp, grind =] theorem tallNullSlice_zero {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) :
    tallNullSlice hle (0 : Matrix p (Fin m) ℂ) = 0 := rfl

/-- Left multiplication commutes with `tallSlice`:
`tallSlice hle (A * W) j = A * tallSlice hle W j`. -/
theorem tallSlice_mul_left {q p : Type*} [Fintype p] {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (A : Matrix q p ℂ) (W : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hle (A * W) j = A * tallSlice hle W j := by
  ext r c; simp only [tallSlice_apply, Matrix.mul_apply]

/-- Left multiplication commutes with `tallNullSlice`:
`tallNullSlice hle (A * W) = A * tallNullSlice hle W`. -/
theorem tallNullSlice_mul_left {q p : Type*} [Fintype p] {m k : ℕ}
    {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m) (A : Matrix q p ℂ) (W : Matrix p (Fin m) ℂ) :
    tallNullSlice hle (A * W) = A * tallNullSlice hle W := by
  ext r c; simp only [tallNullSlice_apply, Matrix.mul_apply]

/-- When `m` is definitionally `∑ i, s i`, `tallSlice` coincides with `colSlice`. -/
theorem tallSlice_self {p : Type*} {k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ ∑ i : Fin k, s i)
    (W : Matrix p (Fin (∑ i : Fin k, s i)) ℂ) (j : Fin k) :
    tallSlice hle W j = colSlice W j := rfl

/-- When `hm : ∑ i, s i = m`, `tallSlice` agrees with `colSlice` after column `finCongr`. -/
theorem tallSlice_eq_colSlice {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hm : ∑ i : Fin k, s i = m) (W : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hm.le W j = colSlice (W.submatrix id (finCongr hm)) j := by
  ext r c
  simp only [tallSlice_apply, colSlice_apply, Matrix.submatrix_apply, id_eq]
  exact congrArg (W r) (Fin.ext rfl)

/-- Leading column submatrix of `W : Matrix p (Fin m) ℂ` renders `tallSlice hle W j` as
`colSlice`. -/
theorem tallSlice_eq_colSlice_submatrix {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : Matrix p (Fin m) ℂ) (j : Fin k) :
    tallSlice hle W j = colSlice (W.submatrix id (Fin.castLE hle)) j := rfl

/-- Squared Frobenius norm of `X : Matrix p (Fin m) ℂ` decomposes into its `k` leading `tallSlice`
blocks plus its `tallNullSlice` block. -/
theorem frobNorm_sq_eq_sum_tallSlice_add_tallNullSlice {p : Type*} [Fintype p] {m k : ℕ}
    {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m) (X : Matrix p (Fin m) ℂ) :
    frobNorm X ^ 2 =
      (∑ j : Fin k, frobNorm (tallSlice hle X j) ^ 2) + frobNorm (tallNullSlice hle X) ^ 2 := by
  rw [frobNorm_sq_eq_sum_norm_sq, Finset.sum_comm]
  have hsplit := (Equiv.sum_comp (tallSplitEquiv hle) (fun col ↦ ∑ r : p, ‖X r col‖ ^ 2)).symm
  rw [hsplit, Fintype.sum_sum_type]
  have hleft : ∑ a : Fin (∑ i : Fin k, s i), ∑ r : p, ‖X r (tallSplitEquiv hle (Sum.inl a))‖ ^ 2 =
      ∑ j : Fin k, frobNorm (tallSlice hle X j) ^ 2 := by
    simp only [tallSplitEquiv_inl]
    have hsub : ∑ r : p, ∑ a : Fin (∑ i : Fin k, s i), ‖X r (Fin.castLE hle a)‖ ^ 2 =
        frobNorm (X.submatrix id (Fin.castLE hle)) ^ 2 := by
      rw [frobNorm_sq_eq_sum_norm_sq]; rfl
    rw [Finset.sum_comm, hsub, frobNorm_sq_eq_sum_colSlice]; rfl
  have hright :
      ∑ c : Fin (m - ∑ i : Fin k, s i), ∑ r : p, ‖X r (tallSplitEquiv hle (Sum.inr c))‖ ^ 2 =
        frobNorm (tallNullSlice hle X) ^ 2 := by
    rw [Finset.sum_comm, frobNorm_sq_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hidx : tallSplitEquiv hle (Sum.inr c) = ⟨(∑ i : Fin k, s i) + c.1, by omega⟩ :=
      Fin.ext (tallSplitEquiv_inr hle c)
    rw [hidx, tallNullSlice_apply]
  rw [hleft, hright]

/-- For any `W : Matrix (Fin m) (Fin m) ℂ` and `M : Matrix (Fin m) p ℂ`, `frobNorm (Wᴴ * M) ^ 2`
splits across `(tallSlice hle W i)ᴴ * M` and `(tallNullSlice hle W)ᴴ * M`. -/
theorem frobNorm_conjTranspose_mul_sq_eq_sum_tallSlice {p : Type*} [Fintype p] {m k : ℕ}
    {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    (W : Matrix (Fin m) (Fin m) ℂ) (M : Matrix (Fin m) p ℂ) :
    frobNorm (Wᴴ * M) ^ 2 =
      (∑ i : Fin k, frobNorm ((tallSlice hle W i)ᴴ * M) ^ 2) +
        frobNorm ((tallNullSlice hle W)ᴴ * M) ^ 2 := by
  rw [← frobNorm_conjTranspose (Wᴴ * M), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,
    frobNorm_sq_eq_sum_tallSlice_add_tallNullSlice hle (Mᴴ * W)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tallSlice_mul_left, ← frobNorm_conjTranspose (Mᴴ * tallSlice hle W i),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [tallNullSlice_mul_left, ← frobNorm_conjTranspose (Mᴴ * tallNullSlice hle W),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- For unitary `W ∈ Matrix.unitaryGroup (Fin m) ℂ` and any `M : Matrix (Fin m) p ℂ`,
`frobNorm M ^ 2` splits into `(tallSlice hle W i)ᴴ * M` and `(tallNullSlice hle W)ᴴ * M`. -/
theorem frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul {p : Type*} [Fintype p] {m k : ℕ}
    {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin m) p ℂ) :
    frobNorm M ^ 2 =
      (∑ i : Fin k, frobNorm ((tallSlice hle W i)ᴴ * M) ^ 2) +
        frobNorm ((tallNullSlice hle W)ᴴ * M) ^ 2 := by
  have hWstar : Wᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hW
  rw [← frobNorm_mem_unitaryGroup_mul hWstar M,
    frobNorm_conjTranspose_mul_sq_eq_sum_tallSlice hle W M]

/-- Rectangular $(k_1 + 1) \times k_2$ block Frobenius norm decomposition for tall matrices:
for unitary `W` of size `m` (`∑ i, s₁ i ≤ m`) and unitary `V` of size `∑ j, s₂ j`,
`frobNorm B ^ 2` equals the sum over all `k₁ × k₂` main blocks plus the `k₂` null-row blocks. -/
theorem frobNorm_sq_eq_sum_tallBlocks {m k₁ k₂ : ℕ} {s₁ : Fin k₁ → ℕ} {s₂ : Fin k₂ → ℕ}
    (hle : ∑ i : Fin k₁, s₁ i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ}
    {V : Matrix (Fin (∑ j, s₂ j)) (Fin (∑ j, s₂ j)) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j, s₂ j)) ℂ)
    (B : Matrix (Fin m) (Fin (∑ j, s₂ j)) ℂ) :
    frobNorm B ^ 2 =
      (∑ i : Fin k₁, ∑ j : Fin k₂, frobNorm ((tallSlice hle W i)ᴴ * B * colSlice V j) ^ 2) +
        ∑ j : Fin k₂, frobNorm ((tallNullSlice hle W)ᴴ * B * colSlice V j) ^ 2 := by
  have hright : ∀ {q : Type} [Fintype q] (M : Matrix q (Fin (∑ j, s₂ j)) ℂ),
      frobNorm M ^ 2 = ∑ j : Fin k₂, frobNorm (M * colSlice V j) ^ 2 := by
    intro q _ M
    rw [← frobNorm_mul_mem_unitaryGroup hV M, frobNorm_sq_eq_sum_colSlice (M * V)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [colSlice_mul_left]
  rw [frobNorm_sq_eq_sum_tallSlice_conjTranspose_mul hle hW B, hright ((tallNullSlice hle W)ᴴ * B)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hright ((tallSlice hle W i)ᴴ * B)

/-- Orthogonality of `tallSlice` blocks for `W ∈ Matrix.unitaryGroup (Fin m) ℂ`:
`(tallSlice hle W i)ᴴ * tallSlice hle W j = if i = j then 1 else 0`. -/
theorem tallSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) (i j : Fin k) :
    (tallSlice hle W i)ᴴ * tallSlice hle W j =
      if h : i = j then cast (by subst h; rfl) (1 : Matrix (Fin (s i)) (Fin (s i)) ℂ) else 0 := by
  have hWW : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  ext r c
  rw [Matrix.mul_apply]
  have hent := congrFun (congrFun hWW (Fin.castLE hle ((blockEquiv s).symm ⟨i, r⟩)))
    (Fin.castLE hle ((blockEquiv s).symm ⟨j, c⟩))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hent
  change ∑ a : Fin m, star (W a (Fin.castLE hle ((blockEquiv s).symm ⟨i, r⟩))) *
      W a (Fin.castLE hle ((blockEquiv s).symm ⟨j, c⟩)) = _
  rw [hent]
  have hinj : Function.Injective (Fin.castLE hle) := fun _ _ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using h)
  split_ifs with hij
  · subst hij
    rw [cast_eq, Matrix.one_apply, Matrix.one_apply]
    simp only [hinj.eq_iff, Equiv.apply_eq_iff_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
  · rw [Matrix.one_apply_ne (fun h ↦
      hij (congrArg Sigma.fst ((blockEquiv s).symm.injective (hinj h))))]
    simp

/-- For unitary `W`, each `tallSlice hle W j` has orthonormal columns:
`(tallSlice hle W j)ᴴ * tallSlice hle W j = 1`. -/
theorem tallSlice_orthonormalCols_of_mem_unitaryGroup {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) (j : Fin k) :
    (tallSlice hle W j)ᴴ * tallSlice hle W j = 1 := by
  simpa using tallSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup hle hW j j

/-- For unitary `W`, distinct `tallSlice` blocks are mutually orthogonal:
`i ≠ j → (tallSlice hle W i)ᴴ * tallSlice hle W j = 0`. -/
theorem tallSlice_conjTranspose_mul_tallSlice_ne {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {i j : Fin k} (hij : i ≠ j) :
    (tallSlice hle W i)ᴴ * tallSlice hle W j = 0 := by
  simpa [hij] using tallSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup hle hW i j

/-- For unitary `W`, `tallNullSlice hle W` has orthonormal columns:
`(tallNullSlice hle W)ᴴ * tallNullSlice hle W = 1`. -/
theorem tallNullSlice_orthonormalCols_of_mem_unitaryGroup {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    (tallNullSlice hle W)ᴴ * tallNullSlice hle W = 1 := by
  have hWW : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  ext r c
  rw [Matrix.mul_apply]
  have hent := congrFun (congrFun hWW ⟨(∑ i : Fin k, s i) + r.1, by omega⟩)
    ⟨(∑ i : Fin k, s i) + c.1, by omega⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hent
  change ∑ a : Fin m, star (W a ⟨(∑ i : Fin k, s i) + r.1, by omega⟩) *
      W a ⟨(∑ i : Fin k, s i) + c.1, by omega⟩ = _
  rw [hent, Matrix.one_apply, Matrix.one_apply]; simp [Fin.ext_iff]

/-- For unitary `W`, every leading block `tallSlice hle W j` is orthogonal to `tallNullSlice hle W`:
`(tallSlice hle W j)ᴴ * tallNullSlice hle W = 0`. -/
theorem tallSlice_conjTranspose_mul_tallNullSlice_of_mem_unitaryGroup {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) (j : Fin k) :
    (tallSlice hle W j)ᴴ * tallNullSlice hle W = 0 := by
  have hWW : Wᴴ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hent := congrFun (congrFun hWW (Fin.castLE hle ((blockEquiv s).symm ⟨j, r⟩)))
    ⟨(∑ i : Fin k, s i) + c.1, by omega⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hent
  change ∑ a : Fin m, star (W a (Fin.castLE hle ((blockEquiv s).symm ⟨j, r⟩))) *
      W a ⟨(∑ i : Fin k, s i) + c.1, by omega⟩ = 0
  rw [hent, Matrix.one_apply_ne]
  intro h
  have hval : ((blockEquiv s).symm ⟨j, r⟩).1 = (∑ i : Fin k, s i) + c.1 := by
    simpa [Fin.ext_iff] using h
  have hlt := ((blockEquiv s).symm ⟨j, r⟩).2; omega

/-- For unitary `W`, `tallNullSlice hle W` is orthogonal to every `tallSlice hle W j`:
`(tallNullSlice hle W)ᴴ * tallSlice hle W j = 0`. -/
theorem tallNullSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) (j : Fin k) :
    (tallNullSlice hle W)ᴴ * tallSlice hle W j = 0 := by
  rw [← Matrix.conjTranspose_conjTranspose ((tallNullSlice hle W)ᴴ * tallSlice hle W j),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    tallSlice_conjTranspose_mul_tallNullSlice_of_mem_unitaryGroup hle hW j,
    Matrix.conjTranspose_zero]

/-- Block expansion of a product `X * Y` along `(tallSlice, tallNullSlice)` of size `m`. -/
theorem mul_eq_sum_tallSlice_add_tallNullSlice {p q : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    (X : Matrix p (Fin m) ℂ) (Y : Matrix (Fin m) q ℂ) :
    X * Y =
      (∑ j : Fin k, tallSlice hle X j * (tallSlice hle Yᴴ j)ᴴ) +
        tallNullSlice hle X * (tallNullSlice hle Yᴴ)ᴴ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply]
  have hsplit := (Equiv.sum_comp (tallSplitEquiv hle) fun col : Fin m ↦ X r col * Y col c).symm
  rw [hsplit, Fintype.sum_sum_type]
  congr 1
  · simp only [tallSplitEquiv_inl]
    have hsub := congrFun (congrFun
      (mul_eq_sum_colSlice (X.submatrix id (Fin.castLE hle))
        (Y.submatrix (Fin.castLE hle) id)) r) c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.sum_apply] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [colSlice_apply, tallSlice_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hidx : tallSplitEquiv hle (Sum.inr d) = ⟨(∑ i : Fin k, s i) + d.1, by omega⟩ :=
      Fin.ext (tallSplitEquiv_inr hle d)
    rw [hidx]
    simp only [tallNullSlice_apply, Matrix.conjTranspose_apply, star_star]

/-- Resolution of the identity into `k` leading block projectors plus the trailing null-block
projector for `W ∈ Matrix.unitaryGroup (Fin m) ℂ`. -/
theorem sum_tallSlice_mul_conjTranspose_add_tallNullSlice_of_mem_unitaryGroup
    {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    (∑ j : Fin k, tallSlice hle W j * (tallSlice hle W j)ᴴ) +
      tallNullSlice hle W * (tallNullSlice hle W)ᴴ = 1 := by
  have hWW : W * Wᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
  have hmul := mul_eq_sum_tallSlice_add_tallNullSlice hle W Wᴴ
  rw [hWW, Matrix.conjTranspose_conjTranspose] at hmul
  exact hmul.symm

/-- Column-block slicing of `W * tallBlockDiagPad hle S`:
`colSlice (W * tallBlockDiagPad hle S) j = tallSlice hle W j * S j`. -/
@[simp, grind =]
theorem colSlice_mul_tallBlockDiagPad {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : Matrix p (Fin m) ℂ)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) (j : Fin k) :
    colSlice (W * tallBlockDiagPad hle S) j = tallSlice hle W j * S j := by
  have hprod : W * tallBlockDiagPad hle S =
      W.submatrix id (Fin.castLE hle) * blockDiagMat S := by
    ext r a
    simp only [Matrix.mul_apply, tallBlockDiagPad_def, tallDiagPad_apply]
    have hsplit := (Equiv.sum_comp (tallSplitEquiv hle) fun col : Fin m ↦
      W r col * if h : col.1 < ∑ i : Fin k, s i then blockDiagMat S ⟨col.1, h⟩ a else 0).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hright : ∑ c : Fin (m - ∑ i : Fin k, s i),
        W r (tallSplitEquiv hle (Sum.inr c)) *
          (if h : (tallSplitEquiv hle (Sum.inr c)).1 < ∑ i : Fin k, s i then
            blockDiagMat S ⟨(tallSplitEquiv hle (Sum.inr c)).1, h⟩ a else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnlt : ¬ (tallSplitEquiv hle (Sum.inr c)).1 < ∑ i : Fin k, s i := by
        rw [tallSplitEquiv_inr]; omega
      rw [dite_eq_right hnlt, mul_zero]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [tallSplitEquiv_inl, Fin.val_castLE, dite_eq_left b.2, Fin.eta,
      Matrix.submatrix_apply, id_eq]
  rw [hprod, colSlice_mul_blockDiagMat, tallSlice_eq_colSlice_submatrix]

/-- `W * tallBlockDiagPad hle S` reassembles from the column blocks `tallSlice hle W j * S j`. -/
theorem mul_tallBlockDiagPad {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : Matrix p (Fin m) ℂ)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    W * tallBlockDiagPad hle S = ofColSlices fun j ↦ tallSlice hle W j * S j := by
  rw [← ofColSlices_colSlice (W * tallBlockDiagPad hle S)]
  congr 1; funext j; exact colSlice_mul_tallBlockDiagPad hle W S j

/-- Cast-free block expansion of the tall SVD product:
`W * tallBlockDiagPad hle S * Vᴴ = ∑ j : Fin k, tallSlice hle W j * S j * (colSlice V j)ᴴ`. -/
theorem mul_tallBlockDiagPad_mul_conjTranspose {p q : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : Matrix p (Fin m) ℂ)
    (V : Matrix q (Fin (∑ j : Fin k, s j)) ℂ)
    (S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ) :
    W * tallBlockDiagPad hle S * Vᴴ =
      ∑ j : Fin k, tallSlice hle W j * S j * (colSlice V j)ᴴ := by
  rw [mul_eq_sum_colSlice (W * tallBlockDiagPad hle S) Vᴴ, Matrix.conjTranspose_conjTranspose]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [colSlice_mul_tallBlockDiagPad]

/-- Right action of `B = W * tallBlockDiagPad hle S * Vᴴ` on `colSlice V j` for unitary `V`:
`B * colSlice V j = tallSlice hle W j * S j`. -/
theorem mul_colSlice_of_eq_tallBlockDiagPad_svd {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m)
    {B : Matrix p (Fin (∑ j : Fin k, s j)) ℂ} {W : Matrix p (Fin m) ℂ}
    {V : Matrix (Fin (∑ j : Fin k, s j)) (Fin (∑ j : Fin k, s j)) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin (∑ j : Fin k, s j)) ℂ)
    {S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hB : B = W * tallBlockDiagPad hle S * Vᴴ) (j : Fin k) :
    B * colSlice V j = tallSlice hle W j * S j := by
  have hVV : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  rw [hB, Matrix.mul_assoc _ Vᴴ, ← colSlice_mul_left Vᴴ V j, hVV,
    ← colSlice_mul_left (W * tallBlockDiagPad hle S) 1 j, Matrix.mul_one,
    colSlice_mul_tallBlockDiagPad]

/-- Adjoint action of `B = W * tallBlockDiagPad hle S * Vᴴ` on `tallSlice hle W j` for unitary
`W`: `Bᴴ * tallSlice hle W j = colSlice V j * (S j)ᴴ`. -/
theorem conjTranspose_mul_tallSlice_of_eq_tallBlockDiagPad_svd {q : Type*}
    {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    {B : Matrix (Fin m) q ℂ}
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {V : Matrix q (Fin (∑ j : Fin k, s j)) ℂ}
    {S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hB : B = W * tallBlockDiagPad hle S * Vᴴ) (j : Fin k) :
    Bᴴ * tallSlice hle W j = colSlice V j * (S j)ᴴ := by
  rw [hB, mul_tallBlockDiagPad_mul_conjTranspose hle W V S, Matrix.conjTranspose_sum,
    Matrix.sum_mul, Finset.sum_eq_single j]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [tallSlice_orthonormalCols_of_mem_unitaryGroup hle hW j, Matrix.mul_one]
  · intro i _ hij
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [tallSlice_conjTranspose_mul_tallSlice_ne hle hW hij, Matrix.mul_zero, Matrix.mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Adjoint of `tallNullSlice hle W` annihilates `B = W * tallBlockDiagPad hle S * Vᴴ` for
unitary `W`. -/
theorem tallNullSlice_conjTranspose_mul_of_eq_tallBlockDiagPad_svd {q : Type*}
    {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    {B : Matrix (Fin m) q ℂ}
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {V : Matrix q (Fin (∑ j : Fin k, s j)) ℂ}
    {S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hB : B = W * tallBlockDiagPad hle S * Vᴴ) :
    (tallNullSlice hle W)ᴴ * B = 0 := by
  rw [hB, mul_tallBlockDiagPad_mul_conjTranspose hle W V S, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    tallNullSlice_conjTranspose_mul_tallSlice_of_mem_unitaryGroup hle hW j,
    Matrix.zero_mul, Matrix.zero_mul]

/-- Adjoint `Bᴴ` annihilates `tallNullSlice hle W` for `B = W * tallBlockDiagPad hle S * Vᴴ`. -/
theorem conjTranspose_mul_tallNullSlice_of_eq_tallBlockDiagPad_svd {q : Type*}
    {m k : ℕ} {s : Fin k → ℕ} (hle : ∑ i : Fin k, s i ≤ m)
    {B : Matrix (Fin m) q ℂ}
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ)
    {V : Matrix q (Fin (∑ j : Fin k, s j)) ℂ}
    {S : ∀ j : Fin k, Matrix (Fin (s j)) (Fin (s j)) ℂ}
    (hB : B = W * tallBlockDiagPad hle S * Vᴴ) :
    Bᴴ * tallNullSlice hle W = 0 := by
  rw [← Matrix.conjTranspose_conjTranspose (Bᴴ * tallNullSlice hle W),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    tallNullSlice_conjTranspose_mul_of_eq_tallBlockDiagPad_svd hle hW hB,
    Matrix.conjTranspose_zero]

/-! ### 5. Matrix-Valued Differential and Integral Calculus -/

/-- Entrywise time derivative $\dot{X}(t)$ of a time-dependent matrix `X : ℝ → Matrix m n ℂ`. -/
def matrixDeriv {m n : Type*} (X : ℝ → Matrix m n ℂ) (t : ℝ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ X s i j) t

/-- Definitional expansion of `matrixDeriv`. -/
theorem matrixDeriv_def {m n : Type*} (X : ℝ → Matrix m n ℂ) (t : ℝ) :
    matrixDeriv X t = Matrix.of fun i j ↦ deriv (fun s ↦ X s i j) t := rfl

/-- Entrywise formula for `matrixDeriv`. -/
@[simp, grind =] theorem matrixDeriv_apply {m n : Type*} (X : ℝ → Matrix m n ℂ)
    (t : ℝ) (i : m) (j : n) : matrixDeriv X t i j = deriv (fun s ↦ X s i j) t := rfl

/-- Entrywise `ContDiff ℝ 1` implies entrywise `Differentiable ℝ`. -/
theorem differentiable_entry_of_contDiff {m n : Type*} {X : ℝ → Matrix m n ℂ}
    (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) (i : m) (j : n) :
    Differentiable ℝ (fun t ↦ X t i j) := (hX i j).differentiable one_ne_zero

/-- `matrixDeriv` of a constant matrix path vanishes. -/
@[simp] theorem matrixDeriv_const {m n : Type*} (A : Matrix m n ℂ) (t : ℝ) :
    matrixDeriv (fun _ ↦ A) t = 0 := by ext i j; simp [matrixDeriv_apply]

/-- `matrixDeriv` is additive for differentiable paths. -/
theorem matrixDeriv_add {m n : Type*} {X Y : ℝ → Matrix m n ℂ} {t : ℝ}
    (hX : ∀ i j, DifferentiableAt ℝ (fun s ↦ X s i j) t)
    (hY : ∀ i j, DifferentiableAt ℝ (fun s ↦ Y s i j) t) :
    matrixDeriv (fun s ↦ X s + Y s) t = matrixDeriv X t + matrixDeriv Y t := by
  ext i j; simp only [matrixDeriv_apply, Matrix.add_apply]; exact deriv_add (hX i j) (hY i j)

/-- `matrixDeriv` respects subtraction for differentiable paths. -/
theorem matrixDeriv_sub {m n : Type*} {X Y : ℝ → Matrix m n ℂ} {t : ℝ}
    (hX : ∀ i j, DifferentiableAt ℝ (fun s ↦ X s i j) t)
    (hY : ∀ i j, DifferentiableAt ℝ (fun s ↦ Y s i j) t) :
    matrixDeriv (fun s ↦ X s - Y s) t = matrixDeriv X t - matrixDeriv Y t := by
  ext i j; simp only [matrixDeriv_apply, Matrix.sub_apply]; exact deriv_sub (hX i j) (hY i j)

/-- `matrixDeriv` commutes with conjugate transposition: `(Xᴴ)'(t) = (X'(t))ᴴ`. -/
@[simp] theorem matrixDeriv_conjTranspose {m n : Type*} (X : ℝ → Matrix m n ℂ) (t : ℝ) :
    matrixDeriv (fun s ↦ (X s)ᴴ) t = (matrixDeriv X t)ᴴ := by
  ext j i; simp only [matrixDeriv_apply, Matrix.conjTranspose_apply]; exact deriv.star

/-- Leibniz product rule for `matrixDeriv`:
`(X * Y)'(t) = X'(t) * Y(t) + X(t) * Y'(t)`. -/
theorem matrixDeriv_mul {l m n : Type*} [Fintype m]
    {X : ℝ → Matrix l m ℂ} {Y : ℝ → Matrix m n ℂ} {t : ℝ}
    (hX : ∀ i k, DifferentiableAt ℝ (fun s ↦ X s i k) t)
    (hY : ∀ k j, DifferentiableAt ℝ (fun s ↦ Y s k j) t) :
    matrixDeriv (fun s ↦ X s * Y s) t = matrixDeriv X t * Y t + X t * matrixDeriv Y t := by
  ext i j; simp only [matrixDeriv_apply, Matrix.add_apply, Matrix.mul_apply]
  have hf := HasDerivAt.sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) ↦
    (hX i k).hasDerivAt.mul (hY k j).hasDerivAt
  have hfn : (fun s ↦ ∑ k : m, X s i k * Y s k j) =
      ∑ k ∈ Finset.univ, (fun s ↦ X s i k) * (fun s ↦ Y s k j) := by funext s; simp
  rw [hfn, hf.deriv, Finset.sum_add_distrib]

/-- Triple product rule for `matrixDeriv`:
`(X * Y * Z)'(t) = X'(t) * Y(t) * Z(t) + X(t) * Y'(t) * Z(t) + X(t) * Y(t) * Z'(t)`. -/
theorem matrixDeriv_mul_three {l m p n : Type*} [Fintype m] [Fintype p]
    {X : ℝ → Matrix l m ℂ} {Y : ℝ → Matrix m p ℂ} {Z : ℝ → Matrix p n ℂ} {t : ℝ}
    (hX : ∀ i k, DifferentiableAt ℝ (fun s ↦ X s i k) t)
    (hY : ∀ k q, DifferentiableAt ℝ (fun s ↦ Y s k q) t)
    (hZ : ∀ q j, DifferentiableAt ℝ (fun s ↦ Z s q j) t) :
    matrixDeriv (fun s ↦ X s * Y s * Z s) t =
      matrixDeriv X t * Y t * Z t + X t * matrixDeriv Y t * Z t +
        X t * Y t * matrixDeriv Z t := by
  have hXY : ∀ i q, DifferentiableAt ℝ (fun s ↦ (X s * Y s) i q) t := fun i q ↦ by
    simp only [Matrix.mul_apply]; exact DifferentiableAt.fun_sum fun k _ ↦ (hX i k).mul (hY k q)
  rw [matrixDeriv_mul hXY hZ, matrixDeriv_mul hX hY, Matrix.add_mul]

/-- Affine matrix homotopy derivative:
`matrixDeriv (fun s ↦ (1 - s) • A + s • B) t = B - A`. -/
theorem matrixDeriv_one_sub_smul_add_smul {m n : Type*} (A B : Matrix m n ℂ) (t : ℝ) :
    matrixDeriv (fun s : ℝ ↦ (1 - s) • A + s • B) t = B - A := by
  ext i j
  simp only [matrixDeriv_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * A i j) ((0 - 1 : ℂ) * A i j) t :=
    ((hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_id t).ofReal_comp).mul_const (A i j)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * B i j) ((1 : ℂ) * B i j) t :=
    (hasDerivAt_id t).ofReal_comp.mul_const (B i j)
  change deriv ((fun s : ℝ ↦ (1 - (s : ℂ)) * A i j) + fun s : ℝ ↦ (s : ℂ) * B i j) t = _
  rw [(h1.add h2).deriv]; ring

/-- Commutation of `matrixDeriv` with `colSlice`. -/
@[simp] theorem matrixDeriv_colSlice {m : Type*} {k : ℕ} {s : Fin k → ℕ}
    (U : ℝ → Matrix m (Fin (∑ j, s j)) ℂ) (j : Fin k) (t : ℝ) :
    matrixDeriv (fun x ↦ colSlice (U x) j) t = colSlice (matrixDeriv U t) j := by
  ext r c; simp [matrixDeriv_apply, colSlice_apply]

/-- Commutation of `matrixDeriv` with `tallSlice`. -/
@[simp] theorem matrixDeriv_tallSlice {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : ℝ → Matrix p (Fin m) ℂ) (j : Fin k) (t : ℝ) :
    matrixDeriv (fun x ↦ tallSlice hle (W x) j) t = tallSlice hle (matrixDeriv W t) j := by
  ext r c; simp [matrixDeriv_apply, tallSlice_apply]

/-- Commutation of `matrixDeriv` with `tallNullSlice`. -/
@[simp] theorem matrixDeriv_tallNullSlice {p : Type*} {m k : ℕ} {s : Fin k → ℕ}
    (hle : ∑ i : Fin k, s i ≤ m) (W : ℝ → Matrix p (Fin m) ℂ) (t : ℝ) :
    matrixDeriv (fun x ↦ tallNullSlice hle (W x)) t = tallNullSlice hle (matrixDeriv W t) := by
  ext r c; simp [matrixDeriv_apply, tallNullSlice_apply]

/-- Skew-Hermiticity of `U(t)ᴴ * matrixDeriv U t` for any differentiable unitary path
`U(t) ∈ unitaryGroup m ℂ`. -/
theorem isSkewHermitian_conjTranspose_mul_matrixDeriv_of_mem_unitaryGroup
    {m : Type*} [Fintype m] [DecidableEq m] {U : ℝ → Matrix m m ℂ} {t : ℝ}
    (hU : ∀ s, U s ∈ Matrix.unitaryGroup m ℂ)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ U s i j) t) :
    (U t)ᴴ * matrixDeriv U t + (matrixDeriv U t)ᴴ * U t = 0 := by
  have hid : (fun s ↦ (U s)ᴴ * U s) = fun _ ↦ (1 : Matrix m m ℂ) := funext fun s ↦ by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hU s)
  have hdiff_star : ∀ i j, DifferentiableAt ℝ (fun s ↦ (U s)ᴴ i j) t := fun i j ↦ by
    simp only [Matrix.conjTranspose_apply]; exact (hdiff j i).star
  have hderiv := congrArg (fun F ↦ matrixDeriv F t) hid
  rw [matrixDeriv_mul hdiff_star hdiff, matrixDeriv_conjTranspose, matrixDeriv_const] at hderiv
  simpa only [add_comm] using hderiv

/-- Real-analytic / `ContDiffOn ℝ 1` paths of matrices satisfy the entrywise Fundamental Theorem
of Calculus: `X b i j - X a i j = ∫ t in a..b, matrixDeriv X t i j`. -/
theorem sub_apply_eq_intervalIntegral_matrixDeriv {m n : Type*}
    {X : ℝ → Matrix m n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hX : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ X t i j) (Set.Icc a b)) (i : m) (j : n) :
    X b i j - X a i j = ∫ t in a..b, matrixDeriv X t i j :=
  (intervalIntegral.integral_deriv_of_contDiffOn_Icc (hX i j) hab).symm

/-- Entrywise continuity of `matrixDeriv` on `[a, b]` when `X` is `ContDiff ℝ 1`. -/
theorem continuousOn_matrixDeriv_entry_of_contDiff {m n : Type*}
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j))
    (a b : ℝ) (i : m) (j : n) :
    ContinuousOn (fun t ↦ matrixDeriv X t i j) (Set.Icc a b) :=
  ((hX i j).continuous_deriv le_rfl).continuousOn

private theorem continuous_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun t ↦ ∑ i : ι, f i t := by
  classical
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun i s his ih ↦ ?_
  simp_rw [Finset.sum_insert his]
  exact (hf i).add ih

/-- Continuity of `t ↦ frobNorm (matrixDeriv X t) ^ 2` on `[a, b]` when `X` is `ContDiff ℝ 1`. -/
theorem continuousOn_frobNorm_matrixDeriv_sq_of_contDiff {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) (a b : ℝ) :
    ContinuousOn (fun t ↦ frobNorm (matrixDeriv X t) ^ 2) (Set.Icc a b) := by
  have hcont : Continuous fun t ↦ ∑ i : m, ∑ j : n, ‖matrixDeriv X t i j‖ ^ 2 :=
    continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
      ((hX i j).continuous_deriv le_rfl).norm.pow 2
  exact hcont.continuousOn.congr fun t _ ↦ frobNorm_sq_eq_sum_norm_sq (matrixDeriv X t)

private theorem intervalIntegral_sq_le_sub_mul_integral_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg1 : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set L : ℝ := b - a
  set I₁ : ℝ := ∫ t in a..b, g t
  set I₂ : ℝ := ∫ t in a..b, g t ^ 2
  have hL : 0 < L := sub_pos.mpr hlt
  have hquad_eq : (fun t ↦ (L * g t - I₁) ^ 2) =
      fun t ↦ (L ^ 2 * g t ^ 2 - (2 * L * I₁) * g t) + I₁ ^ 2 := by funext t; ring
  have hint_sub : IntervalIntegrable (fun t ↦ L ^ 2 * g t ^ 2 - (2 * L * I₁) * g t) volume a b :=
    (hg2.const_mul (L ^ 2)).sub (hg1.const_mul (2 * L * I₁))
  have hnonneg : 0 ≤ ∫ t in a..b, (L * g t - I₁) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (L * g t - I₁)
  rw [hquad_eq, intervalIntegral.integral_add hint_sub intervalIntegrable_const,
    intervalIntegral.integral_sub (hg2.const_mul (L ^ 2)) (hg1.const_mul (2 * L * I₁)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  have hprod : 0 ≤ (L * I₂ - I₁ ^ 2) * L := by
    change 0 ≤ L ^ 2 * I₂ - 2 * L * I₁ * I₁ + L * I₁ ^ 2 at hnonneg
    linarith [show L ^ 2 * I₂ - 2 * L * I₁ * I₁ + L * I₁ ^ 2 = (L * I₂ - I₁ ^ 2) * L by ring]
  linarith [nonneg_of_mul_nonneg_left hprod hL]

/-- Integral Frobenius Cauchy–Schwarz / Jensen bound over `[a, b]` (`a ≤ b`) under `ContDiffOn ℝ 1`
and `IntervalIntegrable` squared entrywise derivatives:
`frobNorm (X b - X a) ^ 2 ≤ (b - a) * ∫ t in a..b, frobNorm (matrixDeriv X t) ^ 2`. -/
theorem frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq_of_integrable
    {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hX : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ X t i j) (Set.Icc a b))
    (hint : ∀ i j, IntervalIntegrable (fun t ↦ ‖matrixDeriv X t i j‖ ^ 2) volume a b) :
    frobNorm (X b - X a) ^ 2 ≤ (b - a) * ∫ t in a..b, frobNorm (matrixDeriv X t) ^ 2 := by
  have hint_norm : ∀ i j, IntervalIntegrable (fun t ↦ ‖matrixDeriv X t i j‖) volume a b := by
    intro i j
    have hmeas : AEStronglyMeasurable (fun t ↦ matrixDeriv X t i j)
        (volume.restrict (Set.uIoc a b)) :=
      (measurable_deriv (fun s ↦ X s i j)).aestronglyMeasurable.restrict
    have hdom : IntervalIntegrable (fun t ↦ 1 + ‖matrixDeriv X t i j‖ ^ 2) volume a b :=
      intervalIntegrable_const.add (hint i j)
    refine hdom.mono_fun hmeas.norm (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖matrixDeriv X t i j‖ - 1)]
  have hentry : ∀ i j, ‖X b i j - X a i j‖ ^ 2 ≤
      (b - a) * ∫ t in a..b, ‖matrixDeriv X t i j‖ ^ 2 := fun i j ↦ by
    rw [sub_apply_eq_intervalIntegral_matrixDeriv hab hX i j]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans
      (intervalIntegral_sq_le_sub_mul_integral_sq hab (hint_norm i j) (hint i j))
  calc
    frobNorm (X b - X a) ^ 2
        = ∑ i : m, ∑ j : n, ‖X b i j - X a i j‖ ^ 2 := frobNorm_sq_eq_sum_norm_sq _
    _ ≤ ∑ i : m, ∑ j : n, (b - a) * ∫ t in a..b, ‖matrixDeriv X t i j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (b - a) * ∑ i : m, ∑ j : n, ∫ t in a..b, ‖matrixDeriv X t i j‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
    _ = (b - a) * ∑ i : m, ∫ t in a..b, ∑ j : n, ‖matrixDeriv X t i j‖ ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          (intervalIntegral.integral_finsetSum fun j _ ↦ hint i j).symm
    _ = (b - a) * ∫ t in a..b, ∑ i : m, ∑ j : n, ‖matrixDeriv X t i j‖ ^ 2 := by
        congr 1
        refine (intervalIntegral.integral_finsetSum fun i _ ↦ ?_).symm
        have hfn : (fun t ↦ ∑ j : n, ‖matrixDeriv X t i j‖ ^ 2) =
            ∑ j : n, fun t ↦ ‖matrixDeriv X t i j‖ ^ 2 := by funext t; simp
        rw [hfn]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
    _ = (b - a) * ∫ t in a..b, frobNorm (matrixDeriv X t) ^ 2 := by
        congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ (frobNorm_sq_eq_sum_norm_sq _).symm

/-- Integral Frobenius Cauchy–Schwarz / Jensen bound over `[0, τ]` (`0 ≤ τ`) for `ContDiff ℝ 1`
matrix paths:
`frobNorm (X τ - X 0) ^ 2 ≤ τ * ∫ t in (0 : ℝ)..τ, frobNorm (matrixDeriv X t) ^ 2`. -/
theorem frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq
    {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) :
    frobNorm (X τ - X 0) ^ 2 ≤ τ * ∫ t in (0 : ℝ)..τ, frobNorm (matrixDeriv X t) ^ 2 := by
  have hint : ∀ i j, IntervalIntegrable (fun t ↦ ‖matrixDeriv X t i j‖ ^ 2) volume 0 τ :=
    fun i j ↦ (((hX i j).continuous_deriv le_rfl).norm.pow 2).intervalIntegrable 0 τ
  simpa only [sub_zero] using frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq_of_integrable
    hτ (fun i j ↦ (hX i j).contDiffOn) hint

/-- Integral Frobenius Cauchy–Schwarz / Jensen bound on `[0, 1]`:
`frobNorm (X 1 - X 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv X t) ^ 2`. -/
theorem frobNorm_sub_sq_le_integral_frobNorm_matrixDeriv_sq_unit
    {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℂ} (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) :
    frobNorm (X 1 - X 0) ^ 2 ≤ ∫ t in (0 : ℝ)..1, frobNorm (matrixDeriv X t) ^ 2 := by
  simpa only [one_mul] using
    frobNorm_sub_sq_le_mul_integral_frobNorm_matrixDeriv_sq (zero_le_one' ℝ) hX

/-- Entrywise `ContDiff ℝ 1` preservation under matrix multiplication. -/
theorem contDiff_mul {l m n : Type*} [Fintype m]
    {X : ℝ → Matrix l m ℂ} {Y : ℝ → Matrix m n ℂ}
    (hX : ∀ i k, ContDiff ℝ 1 (fun t ↦ X t i k))
    (hY : ∀ k j, ContDiff ℝ 1 (fun t ↦ Y t k j)) (i : l) (j : n) :
    ContDiff ℝ 1 (fun t ↦ (X t * Y t) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ ↦ (hX i k).mul (hY k j)

/-- Entrywise `ContDiff ℝ 1` preservation under conjugate transposition. -/
theorem contDiff_conjTranspose {m n : Type*} {X : ℝ → Matrix m n ℂ}
    (hX : ∀ i j, ContDiff ℝ 1 (fun t ↦ X t i j)) (j : n) (i : m) :
    ContDiff ℝ 1 (fun t ↦ (X t)ᴴ j i) := by
  simp only [Matrix.conjTranspose_apply, RCLike.star_def]
  exact Complex.conjCLE.contDiff.comp (hX i j)

/-- Entrywise `ContDiffOn ℝ 1` from `AnalyticOnNhd ℝ` on `Set.Icc a b`. -/
theorem contDiff_of_analyticOnNhd_Icc {m n : Type*} {X : ℝ → Matrix m n ℂ} {a b : ℝ}
    (hX : ∀ i j, AnalyticOnNhd ℝ (fun t ↦ X t i j) (Set.Icc a b)) (i : m) (j : n) :
    ContDiffOn ℝ 1 (fun t ↦ X t i j) (Set.Icc a b) :=
  fun t ht ↦ (hX i j t ht).contDiffAt.contDiffWithinAt

/-- Entrywise `ContDiff ℝ 1` from global `AnalyticOnNhd ℝ`. -/
theorem contDiff_of_analyticOnNhd_univ {m n : Type*} {X : ℝ → Matrix m n ℂ}
    (hX : ∀ i j, AnalyticOnNhd ℝ (fun t ↦ X t i j) Set.univ) (i : m) (j : n) :
    ContDiff ℝ 1 (fun t ↦ X t i j) :=
  contDiff_iff_contDiffAt.mpr fun t ↦ (hX i j t trivial).contDiffAt

end Papers.arxiv_2509_10688
