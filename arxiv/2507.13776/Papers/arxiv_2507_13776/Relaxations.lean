module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SDP-RLT and Doubly Nonnegative Relaxations for Mixed-Binary Quadratic Programs

This module formalizes Sections 1 and 2.1–2.2 of Di Hou, Tianyun Tang, and Kim-Chuan Toh,
"RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs"
(`arXiv:2507.13776v1`, `main.tex`), under standard Lean axioms.

## Main declarations

- **Block symmetric matrices & cones**: `blockSymm`, `blockZ`, `blockVec`, `blockMat`,
  `blockSymm_eta`, `reindexFinEquiv`, `IsNonnegMat`, `outerSelf_isNonnegMat`.
- **Mixed-binary quadratic programs**: `MBQPProblem`, `MBQPProblem.HasStandardAssumptions`,
  `mbqpObj`, `mbqpFeasible`, `mbqpOptVal`, `mbqpRealOptVal`, `mbqpSlackFeasible`,
  `mbqpSlackOptVal`, `mbqpSlackRealOptVal`.
- **Convex relaxations & lifting map**: `mbqpCostMatrix`, `shorEqSet`, `shorIneqSet`,
  `shorFeasible`, `shorOptVal`, `shorRealOptVal`, `gQuadMap`, `sdpRltEqSet`, `sdpRltIneqSet`,
  `sdpRltFeasible`, `sdpRltOptVal`, `sdpRltRealOptVal`, `dnnCostMatrix`, `dnnEqMatrix`,
  `dnnRhsVec`, `dnnEqSet`, `dnnFeasible`, `dnnOptVal`, `dnnRealOptVal`, `phiLinearMap`,
  `phiInvProj`, `phiInvProj_phiLinearMap`, `phiLinearMap_mem_psdCone`,
  `phiInvProj_mem_psdCone`, `inner_dnnCostMatrix_phiLinearMap`.
- **Main theorems & QCQP extension**: `lemma_F1_F2`, `thm_1`, `thm_1_real`, `QCQPProblem`,
  `QCQPProblem.HasNonzeroQuadMatrices`, `qcqpFeasible`, `qcqpSdpFeasible`, `qcqpOptVal`,
  `qcqpSdpOptVal`, `complementarity_outerSelf_iff`, `qcqpSdpOptVal_le_qcqpOptVal`, and
  `sampleMixedBinaryProblem`.

## Source correspondence

From `main.tex` (`arXiv:2507.13776`):
- `\eqref{MBQP}`: `MBQPProblem`, `MBQPProblem.HasStandardAssumptions`, `mbqpObj`, `mbqpFeasible`,
  `mbqpOptVal`, `mbqpRealOptVal`.
- `\eqref{prob-MBQP-2}`: `mbqpSlackFeasible`, `mbqpSlackOptVal`, `mbqpSlackRealOptVal`.
- `\eqref{SHOR}`: `mbqpCostMatrix`, `shorEqSet`, `shorIneqSet`, `shorFeasible`, `shorOptVal`,
  `shorRealOptVal`.
- `\eqref{def-G}`, `\eqref{SDP-RLT}`: `gQuadMap`, `sdpRltEqSet`, `sdpRltIneqSet`, `sdpRltFeasible`,
  `sdpRltOptVal`, `sdpRltRealOptVal`.
- `\eqref{DNN}`: `dnnCostMatrix`, `dnnEqMatrix`, `dnnRhsVec`, `dnnEqSet`, `dnnFeasible`,
  `dnnOptVal`, `dnnRealOptVal`.
- `\eqref{phi}`: `phiLinearMap`, `toMatrix_phiLinearMap`, `phiLinearMap_mem_psdCone`,
  `inner_dnnCostMatrix_phiLinearMap`, `phiInvProj`, `phiInvProj_phiLinearMap`,
  `phiInvProj_mem_psdCone`.
- `Lemma~\ref{lemma-F1-F2}`: `lemma_F1_F2`.
- `Theorem~\ref{thm-1}`: `thm_1`, `thm_1_real`.
- `Remark~\ref{remark-QCQP}`, `\eqref{eq-QCQP}`, `\eqref{ieq-QCQP-lift}`, `\eqref{eq-QCQP-lift}`:
  `QCQPProblem`, `QCQPProblem.HasNonzeroQuadMatrices`, `qcqpObj`, `qcqpFeasible`, `qcqpOptVal`,
  `qcqpRealOptVal`, `qcqpCostMatrix`, `qcqpSdpFeasible`, `qcqpSdpOptVal`, `qcqpSdpRealOptVal`,
  `complementarity_outerSelf_iff`, `qcqpSdpOptVal_le_qcqpOptVal`,
  `qcqpSdpRealOptVal_le_qcqpRealOptVal`.

-/

namespace Papers.arxiv_2507_13776

@[expose] public section

open Matrix

/-! ### Block symmetric matrices, reindexing, and entrywise nonnegativity -/

section BlockMatrices

/-- Constructs a block symmetric matrix `[z, xᵀ; x, X]` in `Matrix.SymmFrobenius (Unit ⊕ n)`. -/
def blockSymm {n : Type*} (z : ℝ) (x : n → ℝ) (X : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius (Unit ⊕ n) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ match a, b with
      | .inl (), .inl () => z | .inl (), .inr j => x j
      | .inr i, .inl () => x i | .inr i, .inr j => X.toMatrix i j)
    (by
      ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
      · rfl
      · rfl
      · rfl
      · exact X.toMatrix_apply_comm j i)

/-- Definitional matrix formula for `blockSymm z x X`. -/
lemma blockSymm_def {n : Type*} (z : ℝ) (x : n → ℝ) (X : Matrix.SymmFrobenius n) :
    (blockSymm z x X).toMatrix = Matrix.of fun a b ↦ match a, b with
      | .inl (), .inl () => z | .inl (), .inr j => x j
      | .inr i, .inl () => x i | .inr i, .inr j => X.toMatrix i j := rfl

@[simp, grind =] lemma toMatrix_blockSymm_inl_inl {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) : (blockSymm z x X).toMatrix (.inl ()) (.inl ()) = z := rfl

@[simp, grind =] lemma toMatrix_blockSymm_inl_inr {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) (j : n) :
    (blockSymm z x X).toMatrix (.inl ()) (.inr j) = x j := rfl

@[simp, grind =] lemma toMatrix_blockSymm_inr_inl {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) (i : n) :
    (blockSymm z x X).toMatrix (.inr i) (.inl ()) = x i := rfl

@[simp, grind =] lemma toMatrix_blockSymm_inr_inr {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) (i j : n) :
    (blockSymm z x X).toMatrix (.inr i) (.inr j) = X.toMatrix i j := rfl

/-- Extracts the top-left scalar entry `Y (.inl ()) (.inl ())`. -/
def blockZ {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) : ℝ := Y.toMatrix (.inl ()) (.inl ())

/-- Definitional formula for `blockZ Y`. -/
lemma blockZ_def {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockZ Y = Y.toMatrix (.inl ()) (.inl ()) := rfl

/-- Extracts the border column vector `i ↦ Y (.inr i) (.inl ())`. -/
def blockVec {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) : n → ℝ :=
  fun i ↦ Y.toMatrix (.inr i) (.inl ())

/-- Definitional formula for `blockVec Y`. -/
lemma blockVec_def {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockVec Y = fun i ↦ Y.toMatrix (.inr i) (.inl ()) := rfl

/-- Coordinate evaluation of `blockVec Y`. -/
lemma blockVec_apply {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) (i : n) :
    blockVec Y i = Y.toMatrix (.inr i) (.inl ()) := rfl

/-- Extracts the bottom-right `n × n` principal symmetric submatrix of `Y`. -/
def blockMat {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm
    (Y.toMatrix.submatrix Sum.inr Sum.inr) (Y.isSymm_toMatrix.submatrix Sum.inr)

/-- Definitional matrix formula for `blockMat Y`. -/
lemma blockMat_def {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    (blockMat Y).toMatrix = Y.toMatrix.submatrix Sum.inr Sum.inr := rfl

@[simp, grind =] lemma toMatrix_blockMat_apply {n : Type*}
    (Y : Matrix.SymmFrobenius (Unit ⊕ n)) (i j : n) :
    (blockMat Y).toMatrix i j = Y.toMatrix (.inr i) (.inr j) := rfl

@[simp, grind =] theorem blockZ_blockSymm {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) : blockZ (blockSymm z x X) = z := rfl

@[simp, grind =] theorem blockVec_blockSymm {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) : blockVec (blockSymm z x X) = x := rfl

@[simp, grind =] theorem blockMat_blockSymm {n : Type*} (z : ℝ) (x : n → ℝ)
    (X : Matrix.SymmFrobenius n) : blockMat (blockSymm z x X) = X := by ext i j; rfl

@[simp, grind =] theorem blockSymm_eta {n : Type*} (Y : Matrix.SymmFrobenius (Unit ⊕ n)) :
    blockSymm (blockZ Y) (blockVec Y) (blockMat Y) = Y := by
  ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · rfl
  · exact Y.toMatrix_apply_comm (.inr j) (.inl ())
  · rfl
  · rfl

/-- Frobenius inner product of two block symmetric matrices `[z₁, cᵀ; c, Q]` and
`[z₂, xᵀ; x, X]` equals `z₁ * z₂ + 2 * (c ⬝ᵥ x) + inner ℝ Q X`. -/
theorem inner_blockSymm {n : Type*} [Fintype n] (z₁ z₂ : ℝ) (c x : n → ℝ)
    (Q X : Matrix.SymmFrobenius n) :
    inner ℝ (blockSymm z₁ c Q) (blockSymm z₂ x X) =
      z₁ * z₂ + 2 * (c ⬝ᵥ x) + inner ℝ Q X := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, toMatrix_blockSymm_inl_inl, toMatrix_blockSymm_inl_inr,
    toMatrix_blockSymm_inr_inl, toMatrix_blockSymm_inr_inr, dotProduct]
  rw [Finset.sum_add_distrib]; ring

/-- Canonical equivalence `Unit ⊕ Fin n ≃ Fin (1 + n)` induced by `finSumFinEquiv`. -/
def unitSumFinEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (1 + n) :=
  Equiv.trans (Equiv.sumCongr
    (⟨fun _ ↦ 0, fun _ ↦ (), fun ⟨⟩ ↦ rfl, fun ⟨0, _⟩ ↦ rfl⟩ : Unit ≃ Fin 1)
    (Equiv.refl (Fin n))) finSumFinEquiv

/-- Definitional formula for `unitSumFinEquiv`. -/
lemma unitSumFinEquiv_def (n : ℕ) : unitSumFinEquiv n =
    Equiv.trans (Equiv.sumCongr
      (⟨fun _ ↦ 0, fun _ ↦ (), fun ⟨⟩ ↦ rfl, fun ⟨0, _⟩ ↦ rfl⟩ : Unit ≃ Fin 1)
      (Equiv.refl (Fin n))) finSumFinEquiv := rfl

@[simp, grind =] lemma unitSumFinEquiv_inl (n : ℕ) : unitSumFinEquiv n (.inl ()) = 0 := rfl

@[simp, grind =] lemma unitSumFinEquiv_inr (n : ℕ) (i : Fin n) :
    unitSumFinEquiv n (.inr i) = Fin.natAdd 1 i := rfl

/-- Linear isometric equivalence between `Matrix.SymmFrobenius (Unit ⊕ Fin n)` and
`Matrix.SymmFrobenius (Fin (1 + n))` induced by `finSumFinEquiv`. -/
noncomputable def reindexFinEquiv (n : ℕ) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) ≃ₗᵢ[ℝ] Matrix.SymmFrobenius (Fin (1 + n)) where
  toFun Y := Matrix.SymmFrobenius.ofIsSymm
    (Y.toMatrix.submatrix (unitSumFinEquiv n).symm (unitSumFinEquiv n).symm)
    (Y.isSymm_toMatrix.submatrix (unitSumFinEquiv n).symm)
  invFun Y := Matrix.SymmFrobenius.ofIsSymm
    (Y.toMatrix.submatrix (unitSumFinEquiv n) (unitSumFinEquiv n))
    (Y.isSymm_toMatrix.submatrix (unitSumFinEquiv n))
  left_inv Y := by
    ext a b
    exact congrArg₂ Y.toMatrix ((unitSumFinEquiv n).left_inv a) ((unitSumFinEquiv n).left_inv b)
  right_inv Y := by
    ext i j
    exact congrArg₂ Y.toMatrix ((unitSumFinEquiv n).right_inv i) ((unitSumFinEquiv n).right_inv j)
  map_add' Y₁ Y₂ := by ext i j; rfl
  map_smul' r Y := by ext i j; rfl
  norm_map' Y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    exact Fintype.sum_equiv (unitSumFinEquiv n).symm _ _ fun i ↦
      Fintype.sum_equiv (unitSumFinEquiv n).symm _ _ fun j ↦ rfl

/-- Definitional matrix formula for `reindexFinEquiv n Y`. -/
lemma reindexFinEquiv_def (n : ℕ) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (reindexFinEquiv n Y).toMatrix =
      Y.toMatrix.submatrix (unitSumFinEquiv n).symm (unitSumFinEquiv n).symm := rfl

@[simp, grind =] lemma toMatrix_reindexFinEquiv_apply (n : ℕ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (i j : Fin (1 + n)) :
    (reindexFinEquiv n Y).toMatrix i j =
      Y.toMatrix ((unitSumFinEquiv n).symm i) ((unitSumFinEquiv n).symm j) := rfl

@[simp, grind =] lemma toMatrix_reindexFinEquiv_symm_apply (n : ℕ)
    (Y : Matrix.SymmFrobenius (Fin (1 + n))) (a b : Unit ⊕ Fin n) :
    ((reindexFinEquiv n).symm Y).toMatrix a b =
      Y.toMatrix (unitSumFinEquiv n a) (unitSumFinEquiv n b) := rfl

/-- `reindexFinEquiv n` preserves membership in `ProperCone.psdCone`. -/
theorem reindexFinEquiv_mem_psdCone_iff (n : ℕ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    reindexFinEquiv n Y ∈ ProperCone.psdCone (Fin (1 + n)) ↔
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) := by
  rw [ProperCone.mem_psdCone_iff, ProperCone.mem_psdCone_iff, reindexFinEquiv_def]
  exact Matrix.posSemidef_submatrix_equiv (unitSumFinEquiv n).symm

/-- Entrywise nonnegativity predicate on `Matrix.SymmFrobenius k` ($\mathbb{N}^k$). -/
def IsNonnegMat {k : Type*} (Y : Matrix.SymmFrobenius k) : Prop := ∀ i j, 0 ≤ Y.toMatrix i j

/-- Definitional formula for `IsNonnegMat`. -/
lemma isNonnegMat_def {k : Type*} (Y : Matrix.SymmFrobenius k) :
    IsNonnegMat Y = ∀ i j, 0 ≤ Y.toMatrix i j := rfl

@[simp, grind =] lemma isNonnegMat_iff {k : Type*} (Y : Matrix.SymmFrobenius k) :
    IsNonnegMat Y ↔ ∀ i j, 0 ≤ Y.toMatrix i j := .rfl

/-- Rank-one outer product `outerSelf v` is entrywise nonnegative when `∀ i, 0 ≤ v i`. -/
theorem outerSelf_isNonnegMat {k : Type*} {v : EuclideanSpace ℝ k} (hv : ∀ i, 0 ≤ v i) :
    IsNonnegMat (Matrix.SymmFrobenius.outerSelf v) := fun i j ↦ mul_nonneg (hv i) (hv j)

/-- Entrywise nonnegativity of `blockSymm z x X` in terms of its blocks. -/
theorem isNonnegMat_blockSymm_iff {n : Type*} {z : ℝ} {x : n → ℝ}
    {X : Matrix.SymmFrobenius n} :
    IsNonnegMat (blockSymm z x X) ↔ 0 ≤ z ∧ (∀ i, 0 ≤ x i) ∧ IsNonnegMat X := by
  rw [isNonnegMat_iff, isNonnegMat_iff]
  refine ⟨fun h ↦ ⟨h (.inl ()) (.inl ()), fun i ↦ h (.inr i) (.inl ()),
    fun i j ↦ h (.inr i) (.inr j)⟩, fun ⟨hz, hx, hX⟩ a b ↦ ?_⟩
  rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · exact hz
  · exact hx j
  · exact hx i
  · exact hX i j

end BlockMatrices

/-! ### Mixed-binary quadratic program `(MBQP)` and slack reformulation `(P_2)` -/

section MBQP

/-- Data specifying a mixed-binary quadratic program with `n` decision variables, `m` equality
constraints, `l` inequality constraints, and binary variable index subset `B`. -/
@[ext]
structure MBQPProblem (m l n : ℕ) where
  /-- Symmetric quadratic cost matrix $Q \in \mathbb{S}^n$. -/
  Q : Matrix.SymmFrobenius (Fin n)
  /-- Linear cost vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Equality constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Inequality constraint matrix $G \in \mathbb{R}^{l \times n}$. -/
  G : Matrix (Fin l) (Fin n) ℝ
  /-- Equality right-hand side vector $b \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Inequality right-hand side vector $d \in \mathbb{R}^l$. -/
  d : Fin l → ℝ
  /-- Index set $B \subseteq \mathrm{Fin}\,n$ of binary variables $x_i \in \{0, 1\}$. -/
  B : Finset (Fin n)

/-- Standing regularity assumptions for an `MBQPProblem`: `A.rank = m` and `∀ i, 0 ≤ b i`. -/
def MBQPProblem.HasStandardAssumptions {m l n : ℕ} (prob : MBQPProblem m l n) : Prop :=
  prob.A.rank = m ∧ ∀ i, 0 ≤ prob.b i

/-- Definitional formula for `MBQPProblem.HasStandardAssumptions`. -/
lemma MBQPProblem.hasStandardAssumptions_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    prob.HasStandardAssumptions = (prob.A.rank = m ∧ ∀ i, 0 ≤ prob.b i) := rfl

@[simp, grind =] lemma MBQPProblem.hasStandardAssumptions_iff {m l n : ℕ}
    (prob : MBQPProblem m l n) :
    prob.HasStandardAssumptions ↔ prob.A.rank = m ∧ ∀ i, 0 ≤ prob.b i := .rfl

/-- Quadratic objective function $x^\top Q x + 2 c^\top x$ of an `MBQPProblem`. -/
def mbqpObj {m l n : ℕ} (prob : MBQPProblem m l n) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x)

/-- Definitional formula for `mbqpObj`. -/
lemma mbqpObj_def {m l n : ℕ} (prob : MBQPProblem m l n) (x : Fin n → ℝ) :
    mbqpObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x) := rfl

@[simp, grind =] lemma mbqpObj_apply {m l n : ℕ} (prob : MBQPProblem m l n) (x : Fin n → ℝ) :
    mbqpObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x) := rfl

/-- Feasible set of an `MBQPProblem`: `A x = b`, `G x ≤ d`, binary on `B`, and `0 ≤ x`. -/
def mbqpFeasible {m l n : ℕ} (prob : MBQPProblem m l n) : Set (Fin n → ℝ) :=
  {x | prob.A *ᵥ x = prob.b ∧ prob.G *ᵥ x ≤ prob.d ∧
    (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i}

/-- Definitional set formula for `mbqpFeasible`. -/
lemma mbqpFeasible_def {m l n : ℕ} (prob : MBQPProblem m l n) : mbqpFeasible prob =
    {x | prob.A *ᵥ x = prob.b ∧ prob.G *ᵥ x ≤ prob.d ∧
      (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i} := rfl

@[simp, grind =] lemma mem_mbqpFeasible_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (x : Fin n → ℝ) : x ∈ mbqpFeasible prob ↔ prob.A *ᵥ x = prob.b ∧
      prob.G *ᵥ x ≤ prob.d ∧ (∀ i ∈ prob.B, x i = 0 ∨ x i = 1) ∧ ∀ i, 0 ≤ x i := .rfl

/-- Extended-real optimal value of an `MBQPProblem`. -/
noncomputable def mbqpOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : EReal :=
  sInf ((fun x ↦ (mbqpObj prob x : EReal)) '' mbqpFeasible prob)

/-- Definitional formula for `mbqpOptVal`. -/
lemma mbqpOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpOptVal prob = sInf ((fun x ↦ (mbqpObj prob x : EReal)) '' mbqpFeasible prob) := rfl

/-- Real-valued optimal value of an `MBQPProblem`. -/
noncomputable def mbqpRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : ℝ :=
  sInf (mbqpObj prob '' mbqpFeasible prob)

/-- Definitional formula for `mbqpRealOptVal`. -/
lemma mbqpRealOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpRealOptVal prob = sInf (mbqpObj prob '' mbqpFeasible prob) := rfl

/-- Feasible set of the slack reformulation: `(x, s)` with `A x = b`, `G x + s = d`,
binary on `B`, `0 ≤ x`, and `0 ≤ s`. -/
def mbqpSlackFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set ((Fin n → ℝ) × (Fin l → ℝ)) :=
  {xs | prob.A *ᵥ xs.1 = prob.b ∧ prob.G *ᵥ xs.1 + xs.2 = prob.d ∧
    (∀ i ∈ prob.B, xs.1 i = 0 ∨ xs.1 i = 1) ∧ (∀ i, 0 ≤ xs.1 i) ∧ ∀ j, 0 ≤ xs.2 j}

/-- Definitional set formula for `mbqpSlackFeasible`. -/
lemma mbqpSlackFeasible_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpSlackFeasible prob = {xs | prob.A *ᵥ xs.1 = prob.b ∧ prob.G *ᵥ xs.1 + xs.2 = prob.d ∧
      (∀ i ∈ prob.B, xs.1 i = 0 ∨ xs.1 i = 1) ∧ (∀ i, 0 ≤ xs.1 i) ∧ ∀ j, 0 ≤ xs.2 j} := rfl

@[simp, grind =] lemma mem_mbqpSlackFeasible_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (xs : (Fin n → ℝ) × (Fin l → ℝ)) :
    xs ∈ mbqpSlackFeasible prob ↔ prob.A *ᵥ xs.1 = prob.b ∧ prob.G *ᵥ xs.1 + xs.2 = prob.d ∧
      (∀ i ∈ prob.B, xs.1 i = 0 ∨ xs.1 i = 1) ∧ (∀ i, 0 ≤ xs.1 i) ∧ ∀ j, 0 ≤ xs.2 j := .rfl

/-- Extended-real optimal value of the slack reformulation. -/
noncomputable def mbqpSlackOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : EReal :=
  sInf ((fun xs : (Fin n → ℝ) × (Fin l → ℝ) ↦ (mbqpObj prob xs.1 : EReal)) ''
    mbqpSlackFeasible prob)

/-- Definitional formula for `mbqpSlackOptVal`. -/
lemma mbqpSlackOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : mbqpSlackOptVal prob =
    sInf ((fun xs : (Fin n → ℝ) × (Fin l → ℝ) ↦ (mbqpObj prob xs.1 : EReal)) ''
      mbqpSlackFeasible prob) := rfl

/-- Real-valued optimal value of the slack reformulation. -/
noncomputable def mbqpSlackRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : ℝ :=
  sInf ((fun xs : (Fin n → ℝ) × (Fin l → ℝ) ↦ mbqpObj prob xs.1) '' mbqpSlackFeasible prob)

/-- Definitional formula for `mbqpSlackRealOptVal`. -/
lemma mbqpSlackRealOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : mbqpSlackRealOptVal prob =
    sInf ((fun xs : (Fin n → ℝ) × (Fin l → ℝ) ↦ mbqpObj prob xs.1) ''
      mbqpSlackFeasible prob) := rfl

private lemma image_coe_ereal {α : Type*} (f : α → ℝ) (S : Set α) :
    ((fun x ↦ (f x : EReal)) '' S) = ((fun r : ℝ ↦ (r : EReal)) '' (f '' S)) := by
  ext z; simp [Set.mem_image]

/-- Objective value images of `mbqpSlackFeasible prob` and `mbqpFeasible prob` coincide. -/
theorem image_mbqpSlackFeasible_eq {m l n : ℕ} (prob : MBQPProblem m l n) :
    (fun xs : (Fin n → ℝ) × (Fin l → ℝ) ↦ mbqpObj prob xs.1) '' mbqpSlackFeasible prob =
      mbqpObj prob '' mbqpFeasible prob := by
  ext r; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, s⟩, ⟨hAx, hGxs, hB, hx, hs⟩, rfl⟩
    exact ⟨x, ⟨hAx, fun j ↦ by
      have hj : (prob.G *ᵥ x) j + s j = prob.d j := congrFun hGxs j
      linarith [hs j], hB, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hAx, hGx, hB, hx⟩, rfl⟩
    exact ⟨(x, prob.d - prob.G *ᵥ x),
      ⟨hAx, by ext j; simp, hB, hx, fun j ↦ sub_nonneg.mpr (hGx j)⟩, rfl⟩

/-- Exact equivalence of real optimal values between `(MBQP)` and its slack reformulation. -/
theorem mbqpRealOptVal_eq_mbqpSlackRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpRealOptVal prob = mbqpSlackRealOptVal prob := by
  rw [mbqpRealOptVal_def, mbqpSlackRealOptVal_def, image_mbqpSlackFeasible_eq]

/-- Exact equivalence of extended-real optimal values between `(MBQP)` and its slack
reformulation. -/
theorem mbqpOptVal_eq_mbqpSlackOptVal {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpOptVal prob = mbqpSlackOptVal prob := by
  rw [mbqpOptVal_def, mbqpSlackOptVal_def, image_coe_ereal (mbqpObj prob),
    image_coe_ereal (fun xs : (Fin n → ℝ) × (Fin l → ℝ) ↦ mbqpObj prob xs.1),
    image_mbqpSlackFeasible_eq]

end MBQP

/-! ### Shor, SDP-RLT, and Doubly Nonnegative (DNN) relaxations -/

section Relaxations

/-- Homogenized symmetric cost matrix `C = [0, cᵀ; c, Q]`. -/
def mbqpCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) := blockSymm 0 prob.c prob.Q

/-- Definitional formula for `mbqpCostMatrix`. -/
lemma mbqpCostMatrix_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    mbqpCostMatrix prob = blockSymm 0 prob.c prob.Q := rfl

@[simp, grind =] lemma blockZ_mbqpCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    blockZ (mbqpCostMatrix prob) = 0 := rfl

@[simp, grind =] lemma blockVec_mbqpCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    blockVec (mbqpCostMatrix prob) = prob.c := rfl

@[simp, grind =] lemma blockMat_mbqpCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    blockMat (mbqpCostMatrix prob) = prob.Q := blockMat_blockSymm 0 prob.c prob.Q

/-- Pairing `mbqpCostMatrix prob` with `[1, xᵀ; x, x xᵀ]` recovers `mbqpObj prob x`. -/
@[simp] theorem inner_mbqpCostMatrix_outerSelf {m l n : ℕ} (prob : MBQPProblem m l n)
    (x : Fin n → ℝ) :
    inner ℝ (mbqpCostMatrix prob)
      (blockSymm 1 x (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x))) = mbqpObj prob x := by
  rw [mbqpCostMatrix_def, inner_blockSymm, Matrix.SymmFrobenius.inner_outerSelf_right,
    WithLp.ofLp_toLp, mbqpObj_apply]
  ring

/-- Equality constraint set $\mathcal{F}_S$ of the Shor relaxation. -/
def shorEqSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | prob.A *ᵥ blockVec Y = prob.b ∧
    (∀ i ∈ prob.B, (blockMat Y).toMatrix i i = blockVec Y i) ∧ blockZ Y = 1}

/-- Definitional set formula for `shorEqSet`. -/
lemma shorEqSet_def {m l n : ℕ} (prob : MBQPProblem m l n) : shorEqSet prob =
    {Y | prob.A *ᵥ blockVec Y = prob.b ∧
      (∀ i ∈ prob.B, (blockMat Y).toMatrix i i = blockVec Y i) ∧ blockZ Y = 1} := rfl

@[simp, grind =] lemma mem_shorEqSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ shorEqSet prob ↔ prob.A *ᵥ blockVec Y = prob.b ∧
      (∀ i ∈ prob.B, (blockMat Y).toMatrix i i = blockVec Y i) ∧ blockZ Y = 1 := .rfl

/-- Inequality constraint set $\mathcal{I}_S$ of the Shor relaxation. -/
def shorIneqSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d ∧ ∀ i, 0 ≤ blockVec Y i}

/-- Definitional set formula for `shorIneqSet`. -/
lemma shorIneqSet_def {m l n : ℕ} (prob : MBQPProblem m l n) : shorIneqSet prob =
    {Y | prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d ∧ ∀ i, 0 ≤ blockVec Y i} := rfl

@[simp, grind =] lemma mem_shorIneqSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ shorIneqSet prob ↔
      prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d ∧ ∀ i, 0 ≤ blockVec Y i := .rfl

/-- Feasible set $\mathcal{F}_S \cap \mathcal{I}_S \cap \mathbb{S}_+^{n+1}$ of `(SHOR)`. -/
def shorFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) | Y ∈ shorEqSet prob ∧ Y ∈ shorIneqSet prob}

/-- Definitional set formula for `shorFeasible`. -/
lemma shorFeasible_def {m l n : ℕ} (prob : MBQPProblem m l n) : shorFeasible prob =
    {Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) | Y ∈ shorEqSet prob ∧ Y ∈ shorIneqSet prob} := rfl

@[simp, grind =] lemma mem_shorFeasible_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ shorFeasible prob ↔
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ Y ∈ shorEqSet prob ∧ Y ∈ shorIneqSet prob := .rfl

/-- Extended-real optimal value of the Shor relaxation. -/
noncomputable def shorOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : EReal :=
  sInf ((fun Y ↦ (inner ℝ (mbqpCostMatrix prob) Y : EReal)) '' shorFeasible prob)

/-- Definitional formula for `shorOptVal`. -/
lemma shorOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : shorOptVal prob =
    sInf ((fun Y ↦ (inner ℝ (mbqpCostMatrix prob) Y : EReal)) '' shorFeasible prob) := rfl

/-- Real-valued optimal value of the Shor relaxation. -/
noncomputable def shorRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : ℝ :=
  sInf ((fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' shorFeasible prob)

/-- Definitional formula for `shorRealOptVal`. -/
lemma shorRealOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    shorRealOptVal prob = sInf ((fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' shorFeasible prob) :=
  rfl

/-- Linear RLT quadratic slack mapping
$\mathcal{G}(Y) = G X G^\top - G x d^\top - d x^\top G^\top + z d d^\top$. -/
def gQuadMap {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →ₗ[ℝ] Matrix.SymmFrobenius (Fin l) where
  toFun Y := Matrix.SymmFrobenius.ofIsSymm
    (G * (blockMat Y).toMatrix * Gᵀ - Matrix.vecMulVec (G *ᵥ blockVec Y) d -
      Matrix.vecMulVec d (G *ᵥ blockVec Y) + blockZ Y • Matrix.vecMulVec d d)
    (by
      ext i j
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, (blockMat Y).transpose_toMatrix, Matrix.transpose_vecMulVec,
        Matrix.transpose_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.mul_assoc]
      ring)
  map_add' Y₁ Y₂ := by
    ext i j
    simp only [map_add, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, blockZ_def, blockVec_def,
      toMatrix_blockMat_apply, smul_eq_mul, Finset.sum_add_distrib, add_mul, mul_add]
    ring
  map_smul' r Y := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    change G * (r • (blockMat Y).toMatrix) * Gᵀ -
        Matrix.vecMulVec (G *ᵥ (r • blockVec Y)) d -
        Matrix.vecMulVec d (G *ᵥ (r • blockVec Y)) +
        (r * blockZ Y) • Matrix.vecMulVec d d =
      r • (G * (blockMat Y).toMatrix * Gᵀ - Matrix.vecMulVec (G *ᵥ blockVec Y) d -
        Matrix.vecMulVec d (G *ᵥ blockVec Y) + blockZ Y • Matrix.vecMulVec d d)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mulVec_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Definitional matrix formula for `gQuadMap G d Y`. -/
lemma gQuadMap_def {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : (gQuadMap G d Y).toMatrix =
      G * (blockMat Y).toMatrix * Gᵀ - Matrix.vecMulVec (G *ᵥ blockVec Y) d -
        Matrix.vecMulVec d (G *ᵥ blockVec Y) + blockZ Y • Matrix.vecMulVec d d := rfl

/-- Entrywise formula for `(gQuadMap G d Y).toMatrix i j`. -/
@[simp, grind =] lemma toMatrix_gQuadMap_apply {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ)
    (d : Fin l → ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (i j : Fin l) :
    (gQuadMap G d Y).toMatrix i j =
      (G * (blockMat Y).toMatrix * Gᵀ) i j - (G *ᵥ blockVec Y) i * d j -
        d i * (G *ᵥ blockVec Y) j + blockZ Y * (d i * d j) := rfl

/-- On a rank-one lift `[1, xᵀ; x, x xᵀ]`, `gQuadMap G d` evaluates to `(d - G x)(d - G x)ᵀ`. -/
theorem toMatrix_gQuadMap_outerSelf {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (x : Fin n → ℝ) (i j : Fin l) :
    (gQuadMap G d (blockSymm 1 x (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)))).toMatrix
      i j = (d i - (G *ᵥ x) i) * (d j - (G *ᵥ x) j) := by
  rw [toMatrix_gQuadMap_apply, blockZ_blockSymm, blockVec_blockSymm, blockMat_blockSymm]
  have hmul : (G * (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)).toMatrix * Gᵀ) i j =
      (G *ᵥ x) i * (G *ᵥ x) j := by
    simp only [Matrix.mul_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hmul]
  ring

/-- Equality constraint set $\mathcal{F}$ of the `(SDP-RLT)` relaxation. -/
def sdpRltEqSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | Y ∈ shorEqSet prob ∧ prob.A * (blockMat Y).toMatrix = Matrix.vecMulVec prob.b (blockVec Y)}

/-- Definitional set formula for `sdpRltEqSet`. -/
lemma sdpRltEqSet_def {m l n : ℕ} (prob : MBQPProblem m l n) : sdpRltEqSet prob =
    {Y | Y ∈ shorEqSet prob ∧
      prob.A * (blockMat Y).toMatrix = Matrix.vecMulVec prob.b (blockVec Y)} := rfl

@[simp, grind =] lemma mem_sdpRltEqSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ sdpRltEqSet prob ↔ Y ∈ shorEqSet prob ∧
      prob.A * (blockMat Y).toMatrix = Matrix.vecMulVec prob.b (blockVec Y) := .rfl

/-- RLT inequality constraint set $\mathcal{I}_R$ of the `(SDP-RLT)` relaxation. -/
def sdpRltIneqSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | IsNonnegMat (gQuadMap prob.G prob.d Y) ∧
    (∀ i j, (prob.G * (blockMat Y).toMatrix) i j ≤ prob.d i * blockVec Y j) ∧
    prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d}

/-- Definitional set formula for `sdpRltIneqSet`. -/
lemma sdpRltIneqSet_def {m l n : ℕ} (prob : MBQPProblem m l n) : sdpRltIneqSet prob =
    {Y | IsNonnegMat (gQuadMap prob.G prob.d Y) ∧
      (∀ i j, (prob.G * (blockMat Y).toMatrix) i j ≤ prob.d i * blockVec Y j) ∧
      prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d} := rfl

@[simp, grind =] lemma mem_sdpRltIneqSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ sdpRltIneqSet prob ↔
      IsNonnegMat (gQuadMap prob.G prob.d Y) ∧
      (∀ i j, (prob.G * (blockMat Y).toMatrix) i j ≤ prob.d i * blockVec Y j) ∧
      prob.G *ᵥ blockVec Y ≤ blockZ Y • prob.d := .rfl

/-- Feasible set $\mathrm{F}_R = \mathcal{F} \cap \mathcal{I}_R \cap \mathbb{S}_+^{n+1} \cap
\mathbb{N}^{n+1}$ of the `(SDP-RLT)` relaxation. -/
def sdpRltFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | Y ∈ sdpRltEqSet prob ∧ Y ∈ sdpRltIneqSet prob ∧
    Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ IsNonnegMat Y}

/-- Definitional set formula for `sdpRltFeasible`. -/
lemma sdpRltFeasible_def {m l n : ℕ} (prob : MBQPProblem m l n) : sdpRltFeasible prob =
    {Y | Y ∈ sdpRltEqSet prob ∧ Y ∈ sdpRltIneqSet prob ∧
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ IsNonnegMat Y} := rfl

@[simp, grind =] lemma mem_sdpRltFeasible_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ sdpRltFeasible prob ↔
      Y ∈ sdpRltEqSet prob ∧ Y ∈ sdpRltIneqSet prob ∧
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ IsNonnegMat Y := .rfl

/-- Extended-real optimal value of the `(SDP-RLT)` relaxation. -/
noncomputable def sdpRltOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : EReal :=
  sInf ((fun Y ↦ (inner ℝ (mbqpCostMatrix prob) Y : EReal)) '' sdpRltFeasible prob)

/-- Definitional formula for `sdpRltOptVal`. -/
lemma sdpRltOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : sdpRltOptVal prob =
    sInf ((fun Y ↦ (inner ℝ (mbqpCostMatrix prob) Y : EReal)) '' sdpRltFeasible prob) := rfl

/-- Real-valued optimal value of the `(SDP-RLT)` relaxation. -/
noncomputable def sdpRltRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : ℝ :=
  sInf ((fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' sdpRltFeasible prob)

/-- Definitional formula for `sdpRltRealOptVal`. -/
lemma sdpRltRealOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : sdpRltRealOptVal prob =
    sInf ((fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' sdpRltFeasible prob) := rfl

/-- Every `(SDP-RLT)`-feasible matrix is also Shor-feasible. -/
theorem sdpRltFeasible_subset_shorFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    sdpRltFeasible prob ⊆ shorFeasible prob :=
  fun _ ⟨hEq, hIneq, hPsd, hNN⟩ ↦ ⟨hPsd, hEq.1, hIneq.2.2, fun i ↦ hNN (.inr i) (.inl ())⟩

/-- Every feasible vector `x` of `prob` lifts via `[1, xᵀ; x, x xᵀ]` to a point in
`sdpRltFeasible prob`. -/
theorem outerSelf_mem_sdpRltFeasible {m l n : ℕ} (prob : MBQPProblem m l n)
    {x : Fin n → ℝ} (hx : x ∈ mbqpFeasible prob) :
    blockSymm 1 x (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)) ∈ sdpRltFeasible prob := by
  rcases hx with ⟨hAx, hGx, hB, hx0⟩
  set X := Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)
  set Y := blockSymm 1 x X
  refine ⟨⟨⟨hAx, fun i hi ↦ ?_, rfl⟩, ?_⟩, ⟨?_, fun i j ↦ ?_, ?_⟩, ?_, ?_⟩
  · simp only [Y, X, blockMat_blockSymm, blockVec_blockSymm,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    cases hB i hi with | inl h0 => simp [h0] | inr h1 => simp [h1]
  · ext i j
    simp only [Y, X, Matrix.mul_apply, blockMat_blockSymm,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.vecMulVec_apply, blockVec_blockSymm,
      ← mul_assoc, ← Finset.sum_mul]
    rw [← congrFun hAx i]; rfl
  · intro i j; rw [toMatrix_gQuadMap_outerSelf]
    exact mul_nonneg (sub_nonneg.mpr (hGx i)) (sub_nonneg.mpr (hGx j))
  · simp only [Y, X, Matrix.mul_apply, blockMat_blockSymm,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, blockVec_blockSymm,
      ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hGx i) (hx0 j)
  · simp [Y, hGx]
  · have hY : Y = Matrix.SymmFrobenius.outerSelf
        (WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) x)) := by
      ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | _ <;> simp [Y, X]
    rw [hY]; exact ProperCone.outerSelf_mem_psdCone _
  · rw [isNonnegMat_blockSymm_iff]; exact ⟨zero_le_one, hx0, outerSelf_isNonnegMat hx0⟩

/-- Lifted symmetric cost matrix `C' = [0, (c')ᵀ; c', Q']` with `Q' = [Q, 0; 0, 0]` and
`c' = [c; 0]` for the `(DNN)` relaxation. -/
def dnnCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l)) :=
  blockSymm 0 (Sum.elim prob.c 0)
    (Matrix.SymmFrobenius.ofIsSymm (Matrix.fromBlocks prob.Q.toMatrix 0 0 0)
      (by ext (i | _) (j | _) <;> simp [prob.Q.toMatrix_apply_comm]))

/-- Definitional formula for `dnnCostMatrix`. -/
lemma dnnCostMatrix_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    dnnCostMatrix prob = blockSymm 0 (Sum.elim prob.c 0)
      (Matrix.SymmFrobenius.ofIsSymm (Matrix.fromBlocks prob.Q.toMatrix 0 0 0)
        (by ext (i | _) (j | _) <;> simp [prob.Q.toMatrix_apply_comm])) := rfl

@[simp, grind =] lemma blockZ_dnnCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    blockZ (dnnCostMatrix prob) = 0 := rfl

@[simp, grind =] lemma blockVec_dnnCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    blockVec (dnnCostMatrix prob) = Sum.elim prob.c 0 := rfl

@[grind =] lemma toMatrix_blockMat_dnnCostMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    (blockMat (dnnCostMatrix prob)).toMatrix = Matrix.fromBlocks prob.Q.toMatrix 0 0 0 := by
  ext (i | i) (j | j) <;> rfl

/-- Lifted equality constraint matrix `A' = [A, 0; G, I_l]` for the `(DNN)` relaxation. -/
def dnnEqMatrix {m l n : ℕ} (prob : MBQPProblem m l n) :
    Matrix (Fin m ⊕ Fin l) (Fin n ⊕ Fin l) ℝ := Matrix.fromBlocks prob.A 0 prob.G 1

/-- Definitional block formula for `dnnEqMatrix`. -/
lemma dnnEqMatrix_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    dnnEqMatrix prob = Matrix.fromBlocks prob.A 0 prob.G 1 := rfl

@[simp, grind =] lemma dnnEqMatrix_inl_inl {m l n : ℕ} (prob : MBQPProblem m l n)
    (i : Fin m) (j : Fin n) : dnnEqMatrix prob (.inl i) (.inl j) = prob.A i j := rfl

@[simp, grind =] lemma dnnEqMatrix_inl_inr {m l n : ℕ} (prob : MBQPProblem m l n)
    (i : Fin m) (j : Fin l) : dnnEqMatrix prob (.inl i) (.inr j) = 0 := rfl

@[simp, grind =] lemma dnnEqMatrix_inr_inl {m l n : ℕ} (prob : MBQPProblem m l n)
    (i : Fin l) (j : Fin n) : dnnEqMatrix prob (.inr i) (.inl j) = prob.G i j := rfl

@[simp, grind =] lemma dnnEqMatrix_inr_inr {m l n : ℕ} (prob : MBQPProblem m l n)
    (i j : Fin l) : dnnEqMatrix prob (.inr i) (.inr j) = if i = j then 1 else 0 := rfl

/-- Lifted right-hand side vector `b' = [b; d]` for the `(DNN)` relaxation. -/
def dnnRhsVec {m l n : ℕ} (prob : MBQPProblem m l n) : Fin m ⊕ Fin l → ℝ :=
  Sum.elim prob.b prob.d

/-- Definitional formula for `dnnRhsVec`. -/
lemma dnnRhsVec_def {m l n : ℕ} (prob : MBQPProblem m l n) :
    dnnRhsVec prob = Sum.elim prob.b prob.d := rfl

@[simp, grind =] lemma dnnRhsVec_inl {m l n : ℕ} (prob : MBQPProblem m l n) (i : Fin m) :
    dnnRhsVec prob (.inl i) = prob.b i := rfl

@[simp, grind =] lemma dnnRhsVec_inr {m l n : ℕ} (prob : MBQPProblem m l n) (i : Fin l) :
    dnnRhsVec prob (.inr i) = prob.d i := rfl

/-- Linear equality constraint set $\mathcal{F}_D$ of the `(DNN)` relaxation. -/
def dnnEqSet {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :=
  {Y' | dnnEqMatrix prob *ᵥ blockVec Y' = dnnRhsVec prob ∧
    dnnEqMatrix prob * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec prob) (blockVec Y') ∧
    (∀ i ∈ prob.B, (blockMat Y').toMatrix (.inl i) (.inl i) = blockVec Y' (.inl i)) ∧
    blockZ Y' = 1}

/-- Definitional set formula for `dnnEqSet`. -/
lemma dnnEqSet_def {m l n : ℕ} (prob : MBQPProblem m l n) : dnnEqSet prob =
    {Y' | dnnEqMatrix prob *ᵥ blockVec Y' = dnnRhsVec prob ∧
      dnnEqMatrix prob * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec prob) (blockVec Y') ∧
      (∀ i ∈ prob.B, (blockMat Y').toMatrix (.inl i) (.inl i) = blockVec Y' (.inl i)) ∧
      blockZ Y' = 1} := rfl

@[simp, grind =] lemma mem_dnnEqSet_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) : Y' ∈ dnnEqSet prob ↔
      dnnEqMatrix prob *ᵥ blockVec Y' = dnnRhsVec prob ∧
      dnnEqMatrix prob * (blockMat Y').toMatrix = Matrix.vecMulVec (dnnRhsVec prob) (blockVec Y') ∧
      (∀ i ∈ prob.B, (blockMat Y').toMatrix (.inl i) (.inl i) = blockVec Y' (.inl i)) ∧
      blockZ Y' = 1 := .rfl

/-- Feasible set $\mathrm{F}_D = \mathcal{F}_D \cap \mathbb{S}_+^{n+l+1} \cap \mathbb{N}^{n+l+1}$
of the `(DNN)` relaxation. -/
def dnnFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :=
  {Y' | Y' ∈ dnnEqSet prob ∧ Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) ∧ IsNonnegMat Y'}

/-- Definitional set formula for `dnnFeasible`. -/
lemma dnnFeasible_def {m l n : ℕ} (prob : MBQPProblem m l n) : dnnFeasible prob =
    {Y' | Y' ∈ dnnEqSet prob ∧ Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) ∧
      IsNonnegMat Y'} := rfl

@[simp, grind =] lemma mem_dnnFeasible_iff {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) : Y' ∈ dnnFeasible prob ↔
      Y' ∈ dnnEqSet prob ∧ Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) ∧
      IsNonnegMat Y' := .rfl

/-- Extended-real optimal value of the `(DNN)` relaxation. -/
noncomputable def dnnOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : EReal :=
  sInf ((fun Y' ↦ (inner ℝ (dnnCostMatrix prob) Y' : EReal)) '' dnnFeasible prob)

/-- Definitional formula for `dnnOptVal`. -/
lemma dnnOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : dnnOptVal prob =
    sInf ((fun Y' ↦ (inner ℝ (dnnCostMatrix prob) Y' : EReal)) '' dnnFeasible prob) := rfl

/-- Real-valued optimal value of the `(DNN)` relaxation. -/
noncomputable def dnnRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) : ℝ :=
  sInf ((fun Y' ↦ inner ℝ (dnnCostMatrix prob) Y') '' dnnFeasible prob)

/-- Definitional formula for `dnnRealOptVal`. -/
lemma dnnRealOptVal_def {m l n : ℕ} (prob : MBQPProblem m l n) : dnnRealOptVal prob =
    sInf ((fun Y' ↦ inner ℝ (dnnCostMatrix prob) Y') '' dnnFeasible prob) := rfl

end Relaxations

/-! ### Lifting map `Φ` and left inverse projection -/

section LiftingMap

/-- Congruence lifting matrix `M = [1, 0; 0, I_n; d, -G]` mapping `Unit ⊕ Fin n` to
`Unit ⊕ (Fin n ⊕ Fin l)`. -/
def phiLiftMatrix {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ) :
    Matrix (Unit ⊕ (Fin n ⊕ Fin l)) (Unit ⊕ Fin n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl (), .inl () => 1 | .inl (), .inr _ => 0
    | .inr (.inl _), .inl () => 0 | .inr (.inl i), .inr j => if i = j then 1 else 0
    | .inr (.inr k), .inl () => d k | .inr (.inr k), .inr j => -G k j

/-- Definitional formula for `phiLiftMatrix`. -/
lemma phiLiftMatrix_def {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ) :
    phiLiftMatrix G d = Matrix.of fun a b ↦ match a, b with
      | .inl (), .inl () => 1 | .inl (), .inr _ => 0
      | .inr (.inl _), .inl () => 0 | .inr (.inl i), .inr j => if i = j then 1 else 0
      | .inr (.inr k), .inl () => d k | .inr (.inr k), .inr j => -G k j := rfl

/-- Linear lifting map $\Phi(Y) = M Y M^\top$ with $M = [1, 0; 0, I_n; d, -G]$. -/
def phiLinearMap {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →ₗ[ℝ]
      Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l)) where
  toFun Y := Matrix.SymmFrobenius.ofIsSymm
    (phiLiftMatrix G d * Y.toMatrix * (phiLiftMatrix G d)ᵀ)
    (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Y.transpose_toMatrix, Matrix.mul_assoc])
  map_add' Y₁ Y₂ := by ext a b; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Y := by ext a b; simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional matrix formula for `phiLinearMap G d Y`. -/
lemma phiLinearMap_def {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (phiLinearMap G d Y).toMatrix = phiLiftMatrix G d * Y.toMatrix * (phiLiftMatrix G d)ᵀ := rfl

private lemma sum_unit_fin_eq {n : ℕ} (f : Unit ⊕ Fin n → ℝ) :
    (∑ u : Unit ⊕ Fin n, f u) = f (.inl ()) + ∑ j : Fin n, f (.inr j) := by
  simp [Fintype.sum_sum_type]

private lemma phiLift_mul_apply {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (∀ b, (phiLiftMatrix G d * Y.toMatrix) (.inl ()) b = Y.toMatrix (.inl ()) b) ∧
    (∀ i b, (phiLiftMatrix G d * Y.toMatrix) (.inr (.inl i)) b = Y.toMatrix (.inr i) b) ∧
    (∀ k b, (phiLiftMatrix G d * Y.toMatrix) (.inr (.inr k)) b =
      d k * Y.toMatrix (.inl ()) b - ∑ p : Fin n, G k p * Y.toMatrix (.inr p) b) := by
  refine ⟨fun b ↦ ?_, fun i b ↦ ?_, fun k b ↦ ?_⟩
  · simp [Matrix.mul_apply, phiLiftMatrix]
  · simp [Matrix.mul_apply, phiLiftMatrix]
  · simp only [Matrix.mul_apply, sum_unit_fin_eq, phiLiftMatrix, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib]
    ring

private lemma phiLinearMap_block_entries {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    ((phiLinearMap G d Y).toMatrix (.inl ()) (.inl ()) = blockZ Y) ∧
    (∀ j, (phiLinearMap G d Y).toMatrix (.inl ()) (.inr (.inl j)) = blockVec Y j) ∧
    (∀ r, (phiLinearMap G d Y).toMatrix (.inl ()) (.inr (.inr r)) =
      (blockZ Y • d - G *ᵥ blockVec Y) r) ∧
    (∀ i, (phiLinearMap G d Y).toMatrix (.inr (.inl i)) (.inl ()) = blockVec Y i) ∧
    (∀ i j, (phiLinearMap G d Y).toMatrix (.inr (.inl i)) (.inr (.inl j)) =
      (blockMat Y).toMatrix i j) ∧
    (∀ i r, (phiLinearMap G d Y).toMatrix (.inr (.inl i)) (.inr (.inr r)) =
      d r * blockVec Y i - (G * (blockMat Y).toMatrix) r i) ∧
    (∀ k, (phiLinearMap G d Y).toMatrix (.inr (.inr k)) (.inl ()) =
      (blockZ Y • d - G *ᵥ blockVec Y) k) ∧
    (∀ k j, (phiLinearMap G d Y).toMatrix (.inr (.inr k)) (.inr (.inl j)) =
      d k * blockVec Y j - (G * (blockMat Y).toMatrix) k j) ∧
    (∀ k r, (phiLinearMap G d Y).toMatrix (.inr (.inr k)) (.inr (.inr r)) =
      (gQuadMap G d Y).toMatrix k r) := by
  obtain ⟨hL1, hL2, hL3⟩ := phiLift_mul_apply G d Y
  have hmul : ∀ (A : Matrix (Unit ⊕ (Fin n ⊕ Fin l)) (Unit ⊕ Fin n) ℝ) a b,
      (A * (phiLiftMatrix G d)ᵀ) a b =
        ∑ u : Unit ⊕ Fin n, A a u * phiLiftMatrix G d b u := fun _ _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL1]; simp [phiLiftMatrix, blockZ_def]
  · intro j; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL1]
    simp [phiLiftMatrix, blockVec_def, Y.toMatrix_apply_comm]
  · intro r; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL1]
    simp only [phiLiftMatrix, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, blockZ_def, blockVec_def]
    rw [Finset.sum_congr rfl fun x _ ↦ show Y.toMatrix (.inl ()) (.inr x) * -G r x =
        -(G r x * Y.toMatrix (.inr x) (.inl ())) from by rw [Y.toMatrix_apply_comm]; ring,
      Finset.sum_neg_distrib]
    ring
  · intro i; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL2]
    simp [phiLiftMatrix, blockVec_def]
  · intro i j; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL2]
    simp [phiLiftMatrix, toMatrix_blockMat_apply]
  · intro i r; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL2]
    simp only [phiLiftMatrix, Matrix.of_apply, Matrix.mul_apply, blockVec_def,
      toMatrix_blockMat_apply, Y.toMatrix_apply_comm (.inr i)]
    rw [Finset.sum_congr rfl fun x _ ↦ show Y.toMatrix (.inr x) (.inr i) * -G r x =
        -(G r x * Y.toMatrix (.inr x) (.inr i)) from by ring,
      Finset.sum_neg_distrib]
    ring
  · intro k; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL3]
    simp only [phiLiftMatrix, Matrix.of_apply, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, blockZ_def, blockVec_def]
    ring
  · intro k j; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL3]
    simp only [phiLiftMatrix, Matrix.of_apply, mul_zero, mul_one, mul_ite, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, zero_add, Matrix.mul_apply, blockVec_def,
      toMatrix_blockMat_apply, Y.toMatrix_apply_comm (.inl ())]
  · intro k r; rw [phiLinearMap_def, hmul, sum_unit_fin_eq]; simp_rw [hL3]
    simp only [phiLiftMatrix, Matrix.of_apply, toMatrix_gQuadMap_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, blockZ_def, blockVec_def,
      toMatrix_blockMat_apply, Y.toMatrix_apply_comm (.inl ()), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ show (d k * Y.toMatrix (.inr x) (.inl ()) -
        ∑ p : Fin n, G k p * Y.toMatrix (.inr p) (.inr x)) * -G r x =
      (∑ p : Fin n, G k p * Y.toMatrix (.inr p) (.inr x) * G r x) -
        d k * (G r x * Y.toMatrix (.inr x) (.inl ())) from by
          rw [sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun _ _ ↦ mul_neg _ _,
            Finset.sum_neg_distrib]; ring,
      Finset.sum_sub_distrib, sub_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun x _ ↦ show G k x * Y.toMatrix (.inr x) (.inl ()) * d r =
        d r * G k x * Y.toMatrix (.inr x) (.inl ()) from by ring]
    ring

/-- Explicit `3 × 3` block representation of `phiLinearMap G d Y`. -/
theorem toMatrix_phiLinearMap {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (phiLinearMap G d Y).toMatrix =
      (blockSymm (blockZ Y) (Sum.elim (blockVec Y) (blockZ Y • d - G *ᵥ blockVec Y))
        (Matrix.SymmFrobenius.ofIsSymm
          (Matrix.fromBlocks (blockMat Y).toMatrix
            (Matrix.vecMulVec d (blockVec Y) - G * (blockMat Y).toMatrix)ᵀ
            (Matrix.vecMulVec d (blockVec Y) - G * (blockMat Y).toMatrix)
            (gQuadMap G d Y).toMatrix)
          (Matrix.IsSymm.fromBlocks (blockMat Y).isSymm_toMatrix (Matrix.transpose_transpose _)
            (gQuadMap G d Y).isSymm_toMatrix))).toMatrix := by
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := phiLinearMap_block_entries G d Y
  have hsym : ∀ (i : Fin n) (r : Fin l), d r * blockVec Y i - (G * (blockMat Y).toMatrix) r i =
      (Matrix.vecMulVec d (blockVec Y) - G * (blockMat Y).toMatrix)ᵀ i r := fun i r ↦ by
    rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
  ext a b; rcases a with ⟨⟨⟩⟩ | (i | k) <;> rcases b with ⟨⟨⟩⟩ | (j | r)
  · exact h11
  · exact h12 j
  · exact h13 r
  · exact h21 i
  · exact h22 i j
  · exact (h23 i r).trans (hsym i r)
  · exact h31 k
  · exact h32 k j
  · exact h33 k r

@[simp, grind =] lemma blockZ_phiLinearMap {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ)
    (d : Fin l → ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    blockZ (phiLinearMap G d Y) = blockZ Y := (phiLinearMap_block_entries G d Y).1

@[simp, grind =] lemma blockVec_phiLinearMap {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ)
    (d : Fin l → ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    blockVec (phiLinearMap G d Y) = Sum.elim (blockVec Y) (blockZ Y • d - G *ᵥ blockVec Y) := by
  ext (i | k)
  · exact (phiLinearMap_block_entries G d Y).2.2.2.1 i
  · exact (phiLinearMap_block_entries G d Y).2.2.2.2.2.2.1 k

/-- Congruence lifting `phiLinearMap` preserves membership in `ProperCone.psdCone`. -/
theorem phiLinearMap_mem_psdCone {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ) (d : Fin l → ℝ)
    {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)} (hY : Y ∈ ProperCone.psdCone (Unit ⊕ Fin n)) :
    phiLinearMap G d Y ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l)) := by
  rw [ProperCone.mem_psdCone_iff] at hY ⊢
  rw [phiLinearMap_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hY.mul_mul_conjTranspose_same (phiLiftMatrix G d)

/-- `phiLinearMap` preserves the Frobenius inner product against the lifted cost matrix. -/
@[simp] theorem inner_dnnCostMatrix_phiLinearMap {m l n : ℕ} (prob : MBQPProblem m l n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    inner ℝ (dnnCostMatrix prob) (phiLinearMap prob.G prob.d Y) =
      inner ℝ (mbqpCostMatrix prob) Y := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Matrix.SymmFrobenius.inner_eq_sum]
  obtain ⟨_, h12, _, h21, h22, _, _, _, _⟩ := phiLinearMap_block_entries prob.G prob.d Y
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, dnnCostMatrix_def, mbqpCostMatrix_def, toMatrix_blockSymm_inl_inl,
    toMatrix_blockSymm_inl_inr, toMatrix_blockSymm_inr_inl, toMatrix_blockSymm_inr_inr,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, add_zero, Finset.sum_const_zero,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, h12, h21, h22,
    blockVec_def, toMatrix_blockMat_apply, Y.toMatrix_apply_comm (.inl ())]

/-- Principal submatrix projection extracting the leading `(Unit ⊕ Fin n) × (Unit ⊕ Fin n)` block
of `Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))`. -/
def phiInvProj {l n : ℕ} (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Y'.toMatrix.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl))
    (Y'.isSymm_toMatrix.submatrix (Sum.map id Sum.inl))

/-- Definitional matrix formula for `phiInvProj Y'`. -/
lemma phiInvProj_def {l n : ℕ} (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :
    (phiInvProj Y').toMatrix =
      Y'.toMatrix.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl) := rfl

@[simp, grind =] lemma toMatrix_phiInvProj_apply {l n : ℕ}
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) (a b : Unit ⊕ Fin n) :
    (phiInvProj Y').toMatrix a b =
      Y'.toMatrix (Sum.map id Sum.inl a) (Sum.map id Sum.inl b) := rfl

@[simp, grind =] lemma blockZ_phiInvProj {l n : ℕ}
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) : blockZ (phiInvProj Y') = blockZ Y' := rfl

@[simp, grind =] lemma blockVec_phiInvProj {l n : ℕ}
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) :
    blockVec (phiInvProj Y') = fun i ↦ blockVec Y' (.inl i) := rfl

@[simp, grind =] lemma toMatrix_blockMat_phiInvProj {l n : ℕ}
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))) (i j : Fin n) :
    (blockMat (phiInvProj Y')).toMatrix i j = (blockMat Y').toMatrix (.inl i) (.inl j) := rfl

/-- `phiInvProj` is a left inverse to `phiLinearMap G d`. -/
@[simp] theorem phiInvProj_phiLinearMap {l n : ℕ} (G : Matrix (Fin l) (Fin n) ℝ)
    (d : Fin l → ℝ) (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    phiInvProj (phiLinearMap G d Y) = Y := by
  obtain ⟨h11, h12, _, h21, h22, _, _, _, _⟩ := phiLinearMap_block_entries G d Y
  ext a b
  rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · exact h11
  · exact (h12 j).trans (Y.toMatrix_apply_comm (.inr j) (.inl ()))
  · exact h21 i
  · exact h22 i j

/-- Principal submatrix projection `phiInvProj` preserves membership in `ProperCone.psdCone`. -/
theorem phiInvProj_mem_psdCone {l n : ℕ}
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))}
    (hY' : Y' ∈ ProperCone.psdCone (Unit ⊕ (Fin n ⊕ Fin l))) :
    phiInvProj Y' ∈ ProperCone.psdCone (Unit ⊕ Fin n) := by
  rw [ProperCone.mem_psdCone_iff] at hY' ⊢; exact hY'.submatrix _

/-- Principal submatrix projection `phiInvProj` preserves entrywise nonnegativity. -/
theorem isNonnegMat_phiInvProj {l n : ℕ}
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))} (hY' : IsNonnegMat Y') :
    IsNonnegMat (phiInvProj Y') :=
  fun a b ↦ hY' (Sum.map id Sum.inl a) (Sum.map id Sum.inl b)

end LiftingMap

/-! ### Equivalence of `(SDP-RLT)` and `(DNN)` and relaxation bound hierarchy -/

section MainTheorems

private lemma sum_mul_mul_const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (c : ℝ) (i : Fin m) :
    (∑ p : Fin n, A i p * (c * x p)) = (A *ᵥ x) i * c := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

private lemma sum_mul_mul_symm {m l n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin l) (Fin n) ℝ) (X : Matrix.SymmFrobenius (Fin n)) (i : Fin m) (r : Fin l) :
    (∑ p : Fin n, A i p * ∑ q : Fin n, G r q * X.toMatrix q p) =
      ∑ q : Fin n, (A * X.toMatrix) i q * G r q := by
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [X.toMatrix_apply_comm q p]
  ring

private lemma phiLinearMap_mapsTo_dnnFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set.MapsTo (phiLinearMap prob.G prob.d) (sdpRltFeasible prob) (dnnFeasible prob) := by
  rintro Y ⟨⟨⟨hAx, hB, hz⟩, hAX⟩, ⟨hGquad, hGX, hGx⟩, hPsd, hNN⟩
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
    phiLinearMap_block_entries prob.G prob.d Y
  set x := blockVec Y
  set X := blockMat Y
  refine ⟨⟨?_, ?_, fun i hi ↦ ?_, ?_⟩, phiLinearMap_mem_psdCone prob.G prob.d hPsd, ?_⟩
  · ext (i | k)
    · simp only [dnnEqMatrix_def, blockVec_phiLinearMap, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, Sum.elim_inl, dnnRhsVec_inl]
      exact congrFun hAx i
    · simp only [dnnEqMatrix_def, blockVec_phiLinearMap, Matrix.fromBlocks_mulVec,
        Matrix.one_mulVec, Sum.elim_inr, dnnRhsVec_inr, hz, one_smul]
      simp
  · ext (i | k) (j | r)
    · simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, h22,
        Matrix.vecMulVec_apply, blockVec_phiLinearMap] using congrFun (congrFun hAX i) j
    · simp only [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, toMatrix_blockMat_apply, h23, Matrix.vecMulVec_apply,
        dnnRhsVec_inl, blockVec_phiLinearMap, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hz, one_mul, mul_sub, Finset.sum_sub_distrib]
      rw [sum_mul_mul_const prob.A x, sum_mul_mul_symm prob.A prob.G X, congrFun hAx i]
      refine congrArg (prob.b i * prob.d r - ·) ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [congrFun (congrFun hAX i) q, Matrix.vecMulVec_apply]; dsimp only [x]; ring
    · simp only [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, toMatrix_blockMat_apply, h22,
        h32, Matrix.vecMulVec_apply, dnnRhsVec_inr, blockVec_phiLinearMap, Sum.elim_inl]; ring
    · simp only [dnnEqMatrix_def, Matrix.mul_apply, Sum.elim_inr, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, toMatrix_blockMat_apply, h23,
        h33, toMatrix_gQuadMap_apply, Matrix.vecMulVec_apply, dnnRhsVec_inr,
        blockVec_phiLinearMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, one_mul, mul_sub,
        Finset.sum_sub_distrib]
      rw [sum_mul_mul_const prob.G x, sum_mul_mul_symm prob.G prob.G X]
      dsimp only [X]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix_blockMat_apply]; ring
  · simpa [h22, blockVec_phiLinearMap] using hB i hi
  · rw [blockZ_phiLinearMap, hz]
  · rw [isNonnegMat_iff]
    intro a b
    rcases a with ⟨⟨⟩⟩ | (i | k) <;> rcases b with ⟨⟨⟩⟩ | (j | r)
    · rw [h11]; exact hNN (.inl ()) (.inl ())
    · rw [h12 j]; exact hNN (.inr j) (.inl ())
    · rw [h13 r]; exact sub_nonneg.mpr (hGx r)
    · rw [h21 i]; exact hNN (.inr i) (.inl ())
    · rw [h22 i j]; exact hNN (.inr i) (.inr j)
    · rw [h23 i r]; exact sub_nonneg.mpr (hGX r i)
    · rw [h31 k]; exact sub_nonneg.mpr (hGx k)
    · rw [h32 k j]; exact sub_nonneg.mpr (hGX k j)
    · rw [h33 k r]; exact hGquad k r

private lemma phiInvProj_mapsTo_and_rightInv {m l n : ℕ} (prob : MBQPProblem m l n)
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))} (hY' : Y' ∈ dnnFeasible prob) :
    phiInvProj Y' ∈ sdpRltFeasible prob ∧
      phiLinearMap prob.G prob.d (phiInvProj Y') = Y' := by
  rcases hY' with ⟨⟨hAx', hAX', hB', hz'⟩, hPsd', hNN'⟩
  set x : Fin n → ℝ := fun i ↦ blockVec Y' (.inl i)
  set s : Fin l → ℝ := fun k ↦ blockVec Y' (.inr k)
  have hx' : blockVec Y' = Sum.elim x s := by ext (i | k) <;> rfl
  have hAx : prob.A *ᵥ x = prob.b := by
    ext i; simpa [dnnEqMatrix_def, hx', Matrix.fromBlocks_mulVec, dnnRhsVec_inl] using
      congrFun hAx' (.inl i)
  have hs : s = prob.d - prob.G *ᵥ x := by
    ext k
    have hk' : (prob.G *ᵥ x) k + s k = prob.d k := by
      simpa [dnnEqMatrix_def, hx', Matrix.fromBlocks_mulVec, dnnRhsVec_inr] using
        congrFun hAx' (.inr k)
    rw [Pi.sub_apply]; linarith
  have hAX : prob.A * (blockMat (phiInvProj Y')).toMatrix = Matrix.vecMulVec prob.b x := by
    ext i j
    simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
      hx'] using congrFun (congrFun hAX' (.inl i)) (.inl j)
  have hZ : ∀ k j, (blockMat Y').toMatrix (.inr k) (.inl j) =
      prob.d k * x j - (prob.G * (blockMat (phiInvProj Y')).toMatrix) k j := by
    intro k j
    have hkj' : (prob.G * (blockMat (phiInvProj Y')).toMatrix) k j +
        (blockMat Y').toMatrix (.inr k) (.inl j) = prob.d k * x j := by
      simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
        hx', Matrix.one_apply] using congrFun (congrFun hAX' (.inr k)) (.inl j)
    linarith
  have hW : ∀ k r, (blockMat Y').toMatrix (.inr k) (.inr r) =
      (gQuadMap prob.G prob.d (phiInvProj Y')).toMatrix k r := by
    intro k r
    have hkr' : (∑ p : Fin n, prob.G k p * (blockMat Y').toMatrix (.inl p) (.inr r)) +
        (blockMat Y').toMatrix (.inr k) (.inr r) = prob.d k * s r := by
      simpa [dnnEqMatrix_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
        hx', Matrix.one_apply] using congrFun (congrFun hAX' (.inr k)) (.inr r)
    rw [Finset.sum_congr rfl fun p _ ↦ show prob.G k p * (blockMat Y').toMatrix (.inl p) (.inr r) =
      prob.G k p * (prob.d r * x p) -
        prob.G k p * ∑ q : Fin n, prob.G r q * (blockMat (phiInvProj Y')).toMatrix q p from by
          rw [(blockMat Y').toMatrix_apply_comm (.inl p) (.inr r), hZ r p, Matrix.mul_apply]; ring,
      Finset.sum_sub_distrib, sum_mul_mul_const prob.G x,
      sum_mul_mul_symm prob.G prob.G (blockMat (phiInvProj Y')),
      show (∑ q : Fin n, (prob.G * (blockMat (phiInvProj Y')).toMatrix) k q * prob.G r q) =
        (prob.G * (blockMat (phiInvProj Y')).toMatrix * prob.Gᵀ) k r from rfl,
      congrFun hs r, Pi.sub_apply] at hkr'
    rw [toMatrix_gQuadMap_apply, blockZ_phiInvProj, hz', blockVec_phiInvProj]; linarith
  refine ⟨⟨⟨⟨hAx, fun i hi ↦ hB' i hi, hz'⟩, hAX⟩,
    ⟨fun k r ↦ hW k r ▸ hNN' (.inr (.inr k)) (.inr (.inr r)),
     fun i j ↦ sub_nonneg.mp (hZ i j ▸ hNN' (.inr (.inr i)) (.inr (.inl j))),
     fun k ↦ by
       have hk : 0 ≤ s k := hNN' (.inr (.inr k)) (.inl ())
       rw [congrFun hs k, Pi.sub_apply, sub_nonneg] at hk; simpa [hz', x] using hk⟩,
    phiInvProj_mem_psdCone hPsd', isNonnegMat_phiInvProj hNN'⟩, ?_⟩
  · obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
      phiLinearMap_block_entries prob.G prob.d (phiInvProj Y')
    ext a b; rcases a with ⟨⟨⟩⟩ | (i | k) <;> rcases b with ⟨⟨⟩⟩ | (j | r)
    · exact h11
    · exact (h12 j).trans (Y'.toMatrix_apply_comm (.inr (.inl j)) (.inl ()))
    · rw [h13 r, blockZ_phiInvProj, hz', blockVec_phiInvProj, one_smul, ← congrFun hs r,
        Y'.toMatrix_apply_comm (.inl ()) (.inr (.inr r))]; rfl
    · exact h21 i
    · exact h22 i j
    · rw [h23 i r, blockVec_phiInvProj, ← hZ r i,
        (blockMat Y').toMatrix_apply_comm (.inr r) (.inl i)]; rfl
    · rw [h31 k, blockZ_phiInvProj, hz', blockVec_phiInvProj, one_smul, ← congrFun hs k]; rfl
    · rw [h32 k j, blockVec_phiInvProj]; exact (hZ k j).symm
    · rw [h33 k r]; exact (hW k r).symm

/-- `phiInvProj` maps `dnnFeasible prob` into `sdpRltFeasible prob`. -/
theorem phiInvProj_mapsTo_sdpRltFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set.MapsTo phiInvProj (dnnFeasible prob) (sdpRltFeasible prob) :=
  fun _ hY' ↦ (phiInvProj_mapsTo_and_rightInv prob hY').1

/-- `phiLinearMap prob.G prob.d` is a right inverse to `phiInvProj` on `dnnFeasible prob`. -/
theorem phiLinearMap_phiInvProj_of_mem_dnnFeasible {m l n : ℕ} (prob : MBQPProblem m l n)
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin l))} (hY' : Y' ∈ dnnFeasible prob) :
    phiLinearMap prob.G prob.d (phiInvProj Y') = Y' :=
  (phiInvProj_mapsTo_and_rightInv prob hY').2

/-- The linear lifting map `phiLinearMap prob.G prob.d` is a bijection from `sdpRltFeasible prob`
to `dnnFeasible prob`, with explicit inverse `phiInvProj`. -/
theorem lemma_F1_F2 {m l n : ℕ} (prob : MBQPProblem m l n) :
    Set.BijOn (phiLinearMap prob.G prob.d) (sdpRltFeasible prob) (dnnFeasible prob) :=
  ⟨phiLinearMap_mapsTo_dnnFeasible prob,
   fun Y₁ _ Y₂ _ h ↦ by
     rw [← phiInvProj_phiLinearMap prob.G prob.d Y₁, h, phiInvProj_phiLinearMap],
   fun Y' hY' ↦ ⟨phiInvProj Y', phiInvProj_mapsTo_sdpRltFeasible prob hY',
     phiLinearMap_phiInvProj_of_mem_dnnFeasible prob hY'⟩⟩

/-- Exact equality of objective value images between `(DNN)` and `(SDP-RLT)`. -/
theorem image_dnnFeasible_eq_image_sdpRltFeasible {m l n : ℕ} (prob : MBQPProblem m l n) :
    (fun Y' ↦ inner ℝ (dnnCostMatrix prob) Y') '' dnnFeasible prob =
      (fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' sdpRltFeasible prob := by
  rw [← (lemma_F1_F2 prob).image_eq, Set.image_image]
  exact Set.image_congr fun Y _ ↦ inner_dnnCostMatrix_phiLinearMap prob Y

/-- Real-valued optimal values of `(DNN)` and `(SDP-RLT)` coincide unconditionally. -/
theorem dnnRealOptVal_eq_sdpRltRealOptVal {m l n : ℕ} (prob : MBQPProblem m l n) :
    dnnRealOptVal prob = sdpRltRealOptVal prob := by
  rw [dnnRealOptVal_def, sdpRltRealOptVal_def, image_dnnFeasible_eq_image_sdpRltFeasible]

/-- Extended-real optimal value hierarchy:
$v^{\mathrm{SHOR}} \le v^{\mathrm{DNN}} = v^{\mathrm{SDP-RLT}} \le v^{P_1} = v^{P_2}$. -/
theorem thm_1 {m l n : ℕ} (prob : MBQPProblem m l n) :
    shorOptVal prob ≤ dnnOptVal prob ∧ dnnOptVal prob = sdpRltOptVal prob ∧
      sdpRltOptVal prob ≤ mbqpOptVal prob ∧ mbqpOptVal prob = mbqpSlackOptVal prob := by
  have hdnn : dnnOptVal prob = sdpRltOptVal prob := by
    rw [dnnOptVal_def, sdpRltOptVal_def, image_coe_ereal (fun Y' ↦ inner ℝ (dnnCostMatrix prob) Y'),
      image_coe_ereal (fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y),
      image_dnnFeasible_eq_image_sdpRltFeasible]
  refine ⟨(sInf_le_sInf (Set.image_mono (sdpRltFeasible_subset_shorFeasible prob))).trans_eq
    hdnn.symm, hdnn, sInf_le_sInf ?_, mbqpOptVal_eq_mbqpSlackOptVal prob⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, outerSelf_mem_sdpRltFeasible prob hx,
    congrArg _ (inner_mbqpCostMatrix_outerSelf prob x)⟩

/-- Real-valued optimal value hierarchy under primal feasibility and Shor boundedness below:
$v^{\mathrm{SHOR}} \le v^{\mathrm{DNN}} = v^{\mathrm{SDP-RLT}} \le v^{P_1} = v^{P_2}$. -/
theorem thm_1_real {m l n : ℕ} (prob : MBQPProblem m l n)
    (hFeas : (mbqpFeasible prob).Nonempty)
    (hBdd : BddBelow ((fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' shorFeasible prob)) :
    shorRealOptVal prob ≤ dnnRealOptVal prob ∧ dnnRealOptVal prob = sdpRltRealOptVal prob ∧
      sdpRltRealOptVal prob ≤ mbqpRealOptVal prob ∧
      mbqpRealOptVal prob = mbqpSlackRealOptVal prob := by
  have hdnn := dnnRealOptVal_eq_sdpRltRealOptVal prob
  have hSub1 := Set.image_mono (f := fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y)
    (sdpRltFeasible_subset_shorFeasible prob)
  have hSub2 : (mbqpObj prob '' mbqpFeasible prob) ⊆
      ((fun Y ↦ inner ℝ (mbqpCostMatrix prob) Y) '' sdpRltFeasible prob) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, outerSelf_mem_sdpRltFeasible prob hx, inner_mbqpCostMatrix_outerSelf prob x⟩
  exact ⟨(csInf_le_csInf hBdd ((hFeas.image _).mono hSub2) hSub1).trans_eq hdnn.symm, hdnn,
    csInf_le_csInf (hBdd.mono hSub1) (hFeas.image _) hSub2,
    mbqpRealOptVal_eq_mbqpSlackRealOptVal prob⟩

end MainTheorems

/-! ### Quadratically constrained quadratic program (QCQP) extension -/

section QCQPRemark

/-- Data specifying a quadratically constrained quadratic program with `m₁` quadratic inequality
constraints and `m₂` quadratic equality constraints. -/
@[ext]
structure QCQPProblem (m₁ m₂ n : ℕ) where
  /-- Symmetric objective quadratic matrix $Q \in \mathbb{S}^n$. -/
  Q : Matrix.SymmFrobenius (Fin n)
  /-- Objective linear vector $c \in \mathbb{R}^n$. -/
  c : Fin n → ℝ
  /-- Symmetric quadratic matrices $A_i \in \mathbb{S}^n$ for inequality constraints. -/
  ineqQuad : Fin m₁ → Matrix.SymmFrobenius (Fin n)
  /-- Linear coefficient vectors $b_i \in \mathbb{R}^n$ for inequality constraints. -/
  ineqLin : Fin m₁ → (Fin n → ℝ)
  /-- Constant terms $c_i \in \mathbb{R}$ for inequality constraints. -/
  ineqConst : Fin m₁ → ℝ
  /-- Symmetric quadratic matrices $A_j \in \mathbb{S}^n$ for equality constraints. -/
  eqQuad : Fin m₂ → Matrix.SymmFrobenius (Fin n)
  /-- Linear coefficient vectors $b_j \in \mathbb{R}^n$ for equality constraints. -/
  eqLin : Fin m₂ → (Fin n → ℝ)
  /-- Constant terms $c_j \in \mathbb{R}$ for equality constraints. -/
  eqConst : Fin m₂ → ℝ

/-- Regularity predicate requiring all quadratic constraint matrices $A_i$ to be nonzero. -/
def QCQPProblem.HasNonzeroQuadMatrices {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : Prop :=
  (∀ i, prob.ineqQuad i ≠ 0) ∧ (∀ j, prob.eqQuad j ≠ 0)

/-- Definitional formula for `QCQPProblem.HasNonzeroQuadMatrices`. -/
lemma QCQPProblem.hasNonzeroQuadMatrices_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    prob.HasNonzeroQuadMatrices = ((∀ i, prob.ineqQuad i ≠ 0) ∧ (∀ j, prob.eqQuad j ≠ 0)) := rfl

@[simp, grind =] lemma QCQPProblem.hasNonzeroQuadMatrices_iff {m₁ m₂ n : ℕ}
    (prob : QCQPProblem m₁ m₂ n) : prob.HasNonzeroQuadMatrices ↔
      (∀ i, prob.ineqQuad i ≠ 0) ∧ (∀ j, prob.eqQuad j ≠ 0) := .rfl

/-- Quadratic objective $x^\top Q x + 2 c^\top x$ of a `QCQPProblem`. -/
def qcqpObj {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x)

/-- Definitional formula for `qcqpObj`. -/
lemma qcqpObj_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) (x : Fin n → ℝ) :
    qcqpObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x) := rfl

@[simp, grind =] lemma qcqpObj_apply {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) (x : Fin n → ℝ) :
    qcqpObj prob x = x ⬝ᵥ (prob.Q.toMatrix *ᵥ x) + 2 * (prob.c ⬝ᵥ x) := rfl

/-- Feasible set of a `QCQPProblem`. -/
def qcqpFeasible {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : Set (Fin n → ℝ) :=
  {x | (∀ i, x ⬝ᵥ ((prob.ineqQuad i).toMatrix *ᵥ x) + prob.ineqLin i ⬝ᵥ x + prob.ineqConst i ≤ 0)
    ∧ ∀ j, x ⬝ᵥ ((prob.eqQuad j).toMatrix *ᵥ x) + prob.eqLin j ⬝ᵥ x + prob.eqConst j = 0}

/-- Definitional set formula for `qcqpFeasible`. -/
lemma qcqpFeasible_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : qcqpFeasible prob =
    {x | (∀ i, x ⬝ᵥ ((prob.ineqQuad i).toMatrix *ᵥ x) + prob.ineqLin i ⬝ᵥ x +
        prob.ineqConst i ≤ 0) ∧
      ∀ j, x ⬝ᵥ ((prob.eqQuad j).toMatrix *ᵥ x) + prob.eqLin j ⬝ᵥ x + prob.eqConst j = 0} := rfl

@[simp, grind =] lemma mem_qcqpFeasible_iff {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n)
    (x : Fin n → ℝ) : x ∈ qcqpFeasible prob ↔
      (∀ i, x ⬝ᵥ ((prob.ineqQuad i).toMatrix *ᵥ x) + prob.ineqLin i ⬝ᵥ x +
        prob.ineqConst i ≤ 0) ∧
      ∀ j, x ⬝ᵥ ((prob.eqQuad j).toMatrix *ᵥ x) + prob.eqLin j ⬝ᵥ x + prob.eqConst j = 0 := .rfl

/-- Extended-real optimal value of a `QCQPProblem`. -/
noncomputable def qcqpOptVal {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : EReal :=
  sInf ((fun x ↦ (qcqpObj prob x : EReal)) '' qcqpFeasible prob)

/-- Definitional formula for `qcqpOptVal`. -/
lemma qcqpOptVal_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    qcqpOptVal prob = sInf ((fun x ↦ (qcqpObj prob x : EReal)) '' qcqpFeasible prob) := rfl

/-- Real-valued optimal value of a `QCQPProblem`. -/
noncomputable def qcqpRealOptVal {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : ℝ :=
  sInf (qcqpObj prob '' qcqpFeasible prob)

/-- Definitional formula for `qcqpRealOptVal`. -/
lemma qcqpRealOptVal_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    qcqpRealOptVal prob = sInf (qcqpObj prob '' qcqpFeasible prob) := rfl

/-- Homogenized symmetric cost matrix `[0, cᵀ; c, Q]` of a `QCQPProblem`. -/
def qcqpCostMatrix {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) := blockSymm 0 prob.c prob.Q

/-- Definitional formula for `qcqpCostMatrix`. -/
lemma qcqpCostMatrix_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    qcqpCostMatrix prob = blockSymm 0 prob.c prob.Q := rfl

@[simp, grind =] lemma blockZ_qcqpCostMatrix {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    blockZ (qcqpCostMatrix prob) = 0 := rfl

@[simp, grind =] lemma blockVec_qcqpCostMatrix {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    blockVec (qcqpCostMatrix prob) = prob.c := rfl

@[simp, grind =] lemma blockMat_qcqpCostMatrix {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    blockMat (qcqpCostMatrix prob) = prob.Q := blockMat_blockSymm 0 prob.c prob.Q

/-- Lifted SDP feasible set for a `QCQPProblem`. -/
def qcqpSdpFeasible {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ blockZ Y = 1 ∧
    (∀ i, inner ℝ (prob.ineqQuad i) (blockMat Y) + prob.ineqLin i ⬝ᵥ blockVec Y +
      prob.ineqConst i ≤ 0) ∧
    ∀ j, inner ℝ (prob.eqQuad j) (blockMat Y) + prob.eqLin j ⬝ᵥ blockVec Y + prob.eqConst j = 0}

/-- Definitional set formula for `qcqpSdpFeasible`. -/
lemma qcqpSdpFeasible_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    qcqpSdpFeasible prob = {Y | Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ blockZ Y = 1 ∧
      (∀ i, inner ℝ (prob.ineqQuad i) (blockMat Y) + prob.ineqLin i ⬝ᵥ blockVec Y +
        prob.ineqConst i ≤ 0) ∧
      ∀ j, inner ℝ (prob.eqQuad j) (blockMat Y) + prob.eqLin j ⬝ᵥ blockVec Y +
        prob.eqConst j = 0} := rfl

@[simp, grind =] lemma mem_qcqpSdpFeasible_iff {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Y ∈ qcqpSdpFeasible prob ↔
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧ blockZ Y = 1 ∧
      (∀ i, inner ℝ (prob.ineqQuad i) (blockMat Y) + prob.ineqLin i ⬝ᵥ blockVec Y +
        prob.ineqConst i ≤ 0) ∧
      ∀ j, inner ℝ (prob.eqQuad j) (blockMat Y) + prob.eqLin j ⬝ᵥ blockVec Y +
        prob.eqConst j = 0 := .rfl

/-- Extended-real optimal value of the lifted SDP relaxation of a `QCQPProblem`. -/
noncomputable def qcqpSdpOptVal {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : EReal :=
  sInf ((fun Y ↦ (inner ℝ (qcqpCostMatrix prob) Y : EReal)) '' qcqpSdpFeasible prob)

/-- Definitional formula for `qcqpSdpOptVal`. -/
lemma qcqpSdpOptVal_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : qcqpSdpOptVal prob =
    sInf ((fun Y ↦ (inner ℝ (qcqpCostMatrix prob) Y : EReal)) '' qcqpSdpFeasible prob) := rfl

/-- Real-valued optimal value of the lifted SDP relaxation of a `QCQPProblem`. -/
noncomputable def qcqpSdpRealOptVal {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : ℝ :=
  sInf ((fun Y ↦ inner ℝ (qcqpCostMatrix prob) Y) '' qcqpSdpFeasible prob)

/-- Definitional formula for `qcqpSdpRealOptVal`. -/
lemma qcqpSdpRealOptVal_def {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) : qcqpSdpRealOptVal prob =
    sInf ((fun Y ↦ inner ℝ (qcqpCostMatrix prob) Y) '' qcqpSdpFeasible prob) := rfl

/-- Complementarity pair lift: `x i * x j = 0 ↔ (outerSelf x).toMatrix i j = 0`. -/
theorem complementarity_outerSelf_iff {n : Type*} (x : EuclideanSpace ℝ n) (i j : n) :
    x i * x j = 0 ↔ (Matrix.SymmFrobenius.outerSelf x).toMatrix i j = 0 := Iff.rfl

/-- Lifted complementarity pairing identity for distinct indices `i ≠ j`:
`inner ℝ ((1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle i j) X = X.toMatrix i j`. -/
theorem inner_half_symmSingle_of_ne {n : Type*} [Fintype n] {i j : n} (hij : i ≠ j)
    (X : Matrix.SymmFrobenius n) :
    inner ℝ ((1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle i j) X = X.toMatrix i j := by
  rw [real_inner_smul_left, Matrix.SymmFrobenius.inner_symmSingle_left_of_ne hij]; ring

private lemma outerSelf_mem_qcqpSdpFeasible {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n)
    {x : Fin n → ℝ} (hx : x ∈ qcqpFeasible prob) :
    blockSymm 1 x (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)) ∈ qcqpSdpFeasible prob := by
  rcases hx with ⟨hineq, heq⟩
  set X := Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)
  set Y := blockSymm 1 x X
  have hY : Y = Matrix.SymmFrobenius.outerSelf
      (WithLp.toLp 2 (Sum.elim (fun _ ↦ (1 : ℝ)) x)) := by
    ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | _ <;> simp [Y, X]
  refine ⟨hY ▸ ProperCone.outerSelf_mem_psdCone _, rfl, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [Y, X, Matrix.SymmFrobenius.inner_outerSelf_right, WithLp.ofLp_toLp] using hineq i
  · simpa [Y, X, Matrix.SymmFrobenius.inner_outerSelf_right, WithLp.ofLp_toLp] using heq j

private lemma inner_qcqpCostMatrix_outerSelf {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n)
    (x : Fin n → ℝ) :
    inner ℝ (qcqpCostMatrix prob)
      (blockSymm 1 x (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x))) = qcqpObj prob x := by
  rw [qcqpCostMatrix_def, inner_blockSymm, Matrix.SymmFrobenius.inner_outerSelf_right,
    WithLp.ofLp_toLp, qcqpObj_apply]; ring

/-- Weak relaxation bound for `QCQPProblem` in `EReal`: `qcqpSdpOptVal prob ≤ qcqpOptVal prob`. -/
theorem qcqpSdpOptVal_le_qcqpOptVal {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n) :
    qcqpSdpOptVal prob ≤ qcqpOptVal prob := by
  refine sInf_le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, outerSelf_mem_qcqpSdpFeasible prob hx,
    congrArg _ (inner_qcqpCostMatrix_outerSelf prob x)⟩

/-- Weak relaxation bound for `QCQPProblem` in `ℝ` under primal feasibility and SDP boundedness
below. -/
theorem qcqpSdpRealOptVal_le_qcqpRealOptVal {m₁ m₂ n : ℕ} (prob : QCQPProblem m₁ m₂ n)
    (hFeas : (qcqpFeasible prob).Nonempty)
    (hBdd : BddBelow ((fun Y ↦ inner ℝ (qcqpCostMatrix prob) Y) '' qcqpSdpFeasible prob)) :
    qcqpSdpRealOptVal prob ≤ qcqpRealOptVal prob := by
  refine csInf_le_csInf hBdd (hFeas.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, outerSelf_mem_qcqpSdpFeasible prob hx, inner_qcqpCostMatrix_outerSelf prob x⟩

end QCQPRemark

/-! ### Non-vacuity witness on `MBQPProblem 1 2 3` -/

section Witness

/-- Concrete non-degenerate mixed-binary quadratic program with 3 variables (two binary variables
`0, 1` and one continuous nonnegative variable `2`), 1 full-row-rank equality constraint
`x₀ + x₁ + x₂ = 2`, and 2 inequality constraints `x₀ + 2 x₂ ≤ 3` and `x₁ + x₂ ≤ 2`. -/
noncomputable def sampleMixedBinaryProblem : MBQPProblem 1 2 3 :=
  { Q := Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 +
      Matrix.SymmFrobenius.symmSingle 2 2
    c := ![1, -2, 3], A := Matrix.of fun _ j ↦ ![1, 1, 1] j
    G := Matrix.of fun i j ↦ match i with | 0 => ![1, 0, 2] j | 1 => ![0, 1, 1] j
    b := fun _ ↦ 2, d := ![3, 2], B := insert 0 {1} }

/-- Definitional formula for `sampleMixedBinaryProblem`. -/
lemma sampleMixedBinaryProblem_def : sampleMixedBinaryProblem = {
    Q := Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 +
      Matrix.SymmFrobenius.symmSingle 2 2
    c := ![1, -2, 3], A := Matrix.of fun _ j ↦ ![1, 1, 1] j
    G := Matrix.of fun i j ↦ match i with | 0 => ![1, 0, 2] j | 1 => ![0, 1, 1] j
    b := fun _ ↦ 2, d := ![3, 2], B := insert 0 {1} } := rfl

/-- `sampleMixedBinaryProblem` satisfies `HasStandardAssumptions` (`A.rank = 1` and `0 ≤ b`). -/
theorem sampleMixedBinaryProblem_hasStandardAssumptions :
    sampleMixedBinaryProblem.HasStandardAssumptions := by
  rw [MBQPProblem.hasStandardAssumptions_iff]
  refine ⟨le_antisymm (by simpa using sampleMixedBinaryProblem.A.rank_le_card_height) ?_,
    fun i ↦ by fin_cases i; norm_num [sampleMixedBinaryProblem]⟩
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 1), ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩, by
    simp only [Fin.isValue, Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply,
      Function.Embedding.refl_apply, ne_eq]; exact one_ne_zero⟩

/-- The mixed-binary vector `![1, 0, 1]` (with binary components `x₀ = 1`, `x₁ = 0` and positive
continuous component `x₂ = 1`) is feasible for `sampleMixedBinaryProblem`. -/
theorem sampleMixedBinaryProblem_mem_feasible :
    ![1, 0, 1] ∈ mbqpFeasible sampleMixedBinaryProblem := by
  rw [mem_mbqpFeasible_iff]
  refine ⟨?_, ?_, fun i hi ↦ by
      simp only [sampleMixedBinaryProblem, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp, fun i ↦ by fin_cases i <;> norm_num⟩
  · ext i; fin_cases i
    simp [sampleMixedBinaryProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · intro i; fin_cases i
    · simp [sampleMixedBinaryProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · simp [sampleMixedBinaryProblem, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- All feasible sets `(MBQP)`, `(P_2)`, `(SDP-RLT)`, `(DNN)`, and `(SHOR)` are nonempty for
`sampleMixedBinaryProblem`. -/
theorem sampleMixedBinaryProblem_all_feasible_nonempty :
    (mbqpFeasible sampleMixedBinaryProblem).Nonempty ∧
      (mbqpSlackFeasible sampleMixedBinaryProblem).Nonempty ∧
      (sdpRltFeasible sampleMixedBinaryProblem).Nonempty ∧
      (dnnFeasible sampleMixedBinaryProblem).Nonempty ∧
      (shorFeasible sampleMixedBinaryProblem).Nonempty := by
  obtain ⟨hAx, hGx, hB, hx0⟩ := sampleMixedBinaryProblem_mem_feasible
  set Y := blockSymm 1 (![1, 0, 1] : Fin 3 → ℝ)
    (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 ![1, 0, 1]))
  have hY :=
    outerSelf_mem_sdpRltFeasible sampleMixedBinaryProblem sampleMixedBinaryProblem_mem_feasible
  exact ⟨⟨_, sampleMixedBinaryProblem_mem_feasible⟩,
    ⟨(![1, 0, 1], sampleMixedBinaryProblem.d - sampleMixedBinaryProblem.G *ᵥ ![1, 0, 1]),
      hAx, by ext j; simp, hB, hx0, fun j ↦ sub_nonneg.mpr (hGx j)⟩,
    ⟨Y, hY⟩, ⟨_, phiLinearMap_mapsTo_dnnFeasible sampleMixedBinaryProblem hY⟩,
    ⟨Y, sdpRltFeasible_subset_shorFeasible sampleMixedBinaryProblem hY⟩⟩

end Witness

end

end Papers.arxiv_2507_13776
