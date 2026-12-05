module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "Digraphs of potential
   barriers: properties of their tree structure and algorithm for constructing minimum spanning
   forests", arXiv:2504.14484, https://arxiv.org/abs/2504.14484. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2504_14484.PotentialGraph
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entering and Outgoing Forests, Conductance Matrices, and Reversal Duality

This module formalizes Section 10 of V. A. Buslov, *Digraphs of potential barriers: properties
of their tree structure and algorithm for constructing minimum spanning forests*
(`arXiv:2504.14484`, snapshot dated 2025-04-20) under standard Lean axioms:

1. **Outgoing and incoming conductance matrices over commutative rings**:
   diagonal out-degree and in-degree matrices `outDegreeDiag` ($\mathbf{D}^{\mathrm{out}}$) and
   `inDegreeDiag` ($\mathbf{D}^{\mathrm{in}}$), outgoing conductance (Laplace) matrix
   `outConductance` ($\mathbf{C}^{\mathrm{out}} = \mathbf{D}^{\mathrm{out}} - \mathbf{V}$, with
   zero row sums), incoming conductance (untransposed Kirchhoff) matrix `inConductance`
   ($\mathbf{C}^{\mathrm{in}} = \mathbf{D}^{\mathrm{in}} - \mathbf{V}$, with zero column sums),
   the transpose identity `outConductance Aᵀ = (inConductance A)ᵀ` connecting the reversed-arc
   Laplace matrix to `inConductance`, equality of determinants and principal minors without
   forced transposition, and coincidence `inConductance A = outConductance A` for symmetric
   (undirected) and weight-balanced matrices over arbitrary commutative rings (including `ℝ` and
   `ℂ`).
2. **Asymmetry between incoming and outgoing spanning forest structures**:
   finite source-root and out-component sets `outRootFinset`, `outTreeVerts`, `outTreeFinset`,
   spanning $k$-component out-forests `IsOutForestK` and `outForestsK`, and the 3-vertex witness
   `inStarDigraph3` admitting a unique 1-tree spanning entering forest while admitting zero
   1-tree spanning out-forests.
3. **Equivalence with out-forests under arc reversal and incoming subset weights**:
   incoming subset weight `inArcWeightOn` (summing weights of arcs entering a vertex subset $S$),
   total incoming weight `inArcWeight`, minimum $k$-component out-forests `outPhi` and
   `minOutForestsK`, and exact arc-reversal equivalences identifying `outForestsK D k`,
   `outPhi D v k`, and `minOutForestsK D v k` with `enteringForestsK D.reverse k`,
   `phi D.reverse (fun i j ↦ v j i) k`, and `minEnteringForestsK D.reverse (fun i j ↦ v j i) k`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `outDegreeDiag`, `inDegreeDiag`, `outConductance`, `inConductance`
- `sum_row_outConductance`, `outConductance_mulVec_one`, `sum_col_inConductance`,
  `one_vecMul_inConductance`, `outConductance_transpose`, `inConductance_transpose`,
  `det_outConductance_transpose`, `det_submatrix_outConductance_transpose`,
  `inConductance_eq_outConductance_iff`, `inConductance_eq_outConductance_of_isSymm`
- `outRootFinset`, `outTreeVerts`, `outTreeFinset`, `IsOutForestK`, `outForestsK`,
  `inStarDigraph3`, `entering_outgoing_forest_structure_asymmetry`
- `inArcWeightOn`, `inArcWeight`, `outPhi`, `IsMinOutForestK`, `minOutForestsK`,
  `inArcWeightOn_eq_arcWeightOn_reverse`, `inArcWeight_eq_arcWeight`,
  `mem_outForestsK_iff_reverse`, `outPhi_eq_phi_reverse`, `mem_minOutForestsK_iff_reverse`,
  `minOutForestsKEquivMinEnteringForestsKReverse`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 10 (`lines 1135–1141`): `outDegreeDiag`, `inDegreeDiag`, `outConductance`,
    `inConductance`, `sum_row_outConductance`, `sum_col_inConductance`,
    `outConductance_transpose`, `det_submatrix_outConductance_transpose`,
    `inConductance_eq_outConductance_of_isSymm`.
  - Section 10 (`line 1142`): `inStarDigraph3`, `enteringForestsK_inStarDigraph3_one`,
    `outForestsK_inStarDigraph3_one_eq_empty`, `entering_outgoing_forest_structure_asymmetry`.
  - Section 10 (`lines 1144–1147`): `inArcWeightOn`, `inArcWeight`, `outForestsK`, `outPhi`,
    `minOutForestsK`, `inArcWeightOn_eq_arcWeightOn_reverse`, `mem_outForestsK_iff_reverse`,
    `outPhi_eq_phi_reverse`, `mem_minOutForestsK_iff_reverse`,
    `minOutForestsKEquivMinEnteringForestsKReverse`.

-/

public section

open Finset Function Relation Digraph SimpleGraph Matrix

namespace Papers.arxiv_2504_14484

/-! ### Outgoing and incoming conductance matrices over commutative rings -/

section ConductanceMatrices
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Diagonal matrix of weighted exit half-degrees `Matrix.diagonal A.outWeight`. -/
def outDegreeDiag (A : Matrix V V R) : Matrix V V R := Matrix.diagonal A.outWeight
lemma outDegreeDiag_def (A : Matrix V V R) : outDegreeDiag A = Matrix.diagonal A.outWeight := by
  rfl
@[simp, grind =] theorem outDegreeDiag_apply (A : Matrix V V R) (i j : V) :
    outDegreeDiag A i j = if i = j then A.outWeight i else 0 := by
  rw [outDegreeDiag_def, Matrix.diagonal_apply]
theorem outDegreeDiag_diag (A : Matrix V V R) (i : V) : outDegreeDiag A i i = A.outWeight i := by
  simp
theorem outDegreeDiag_apply_of_ne (A : Matrix V V R) {i j : V} (hij : i ≠ j) :
    outDegreeDiag A i j = 0 := by simp [hij]

/-- Diagonal matrix of weighted entry half-degrees `Matrix.diagonal A.inWeight`. -/
def inDegreeDiag (A : Matrix V V R) : Matrix V V R := Matrix.diagonal A.inWeight
lemma inDegreeDiag_def (A : Matrix V V R) : inDegreeDiag A = Matrix.diagonal A.inWeight := by rfl
@[simp, grind =] theorem inDegreeDiag_apply (A : Matrix V V R) (i j : V) :
    inDegreeDiag A i j = if i = j then A.inWeight i else 0 := by
  rw [inDegreeDiag_def, Matrix.diagonal_apply]
theorem inDegreeDiag_diag (A : Matrix V V R) (i : V) : inDegreeDiag A i i = A.inWeight i := by
  simp
theorem inDegreeDiag_apply_of_ne (A : Matrix V V R) {i j : V} (hij : i ≠ j) :
    inDegreeDiag A i j = 0 := by simp [hij]

/-- For a loopless weighted adjacency matrix (`∀ k, A k k = 0`), the exit half-degree at `i` is
`∑ j ∈ Finset.univ.erase i, A i j`. -/
theorem outWeight_eq_sum_erase_of_diag_zero {A : Matrix V V R} (hA : ∀ k : V, A k k = 0)
    (i : V) : A.outWeight i = ∑ j ∈ Finset.univ.erase i, A i j := by
  rw [Matrix.outWeight_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i),
    hA i, zero_add]

/-- For a loopless weighted adjacency matrix (`∀ k, A k k = 0`), the entry half-degree at `i` is
`∑ j ∈ Finset.univ.erase i, A j i`. -/
theorem inWeight_eq_sum_erase_of_diag_zero {A : Matrix V V R} (hA : ∀ k : V, A k k = 0)
    (i : V) : A.inWeight i = ∑ j ∈ Finset.univ.erase i, A j i := by
  rw [Matrix.inWeight_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ A j i) (Finset.mem_univ i),
    hA i, zero_add]

theorem outDegreeDiag_diag_eq_sum_erase_of_diag_zero {A : Matrix V V R}
    (hA : ∀ k : V, A k k = 0) (i : V) :
    outDegreeDiag A i i = ∑ j ∈ Finset.univ.erase i, A i j := by
  rw [outDegreeDiag_diag, outWeight_eq_sum_erase_of_diag_zero hA]
theorem inDegreeDiag_diag_eq_sum_erase_of_diag_zero {A : Matrix V V R}
    (hA : ∀ k : V, A k k = 0) (i : V) :
    inDegreeDiag A i i = ∑ j ∈ Finset.univ.erase i, A j i := by
  rw [inDegreeDiag_diag, inWeight_eq_sum_erase_of_diag_zero hA]
@[simp] theorem outDegreeDiag_transpose (A : Matrix V V R) :
    outDegreeDiag Aᵀ = inDegreeDiag A := by ext i j; simp
@[simp] theorem inDegreeDiag_transpose (A : Matrix V V R) :
    inDegreeDiag Aᵀ = outDegreeDiag A := by ext i j; simp

/-- Entry and exit degree matrices coincide if and only if `A` is weight-balanced. -/
theorem inDegreeDiag_eq_outDegreeDiag_iff (A : Matrix V V R) :
    inDegreeDiag A = outDegreeDiag A ↔ A.IsWeightBalanced := by
  rw [Matrix.isWeightBalanced_iff]
  refine ⟨fun h i ↦ by simpa using (congrFun (congrFun h i) i).symm, fun h ↦ ext fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp [h i]
  · simp [hij]

/-- For a symmetric adjacency matrix, entry and exit degree matrices coincide. -/
theorem inDegreeDiag_eq_outDegreeDiag_of_isSymm {A : Matrix V V R} (hA : A.IsSymm) :
    inDegreeDiag A = outDegreeDiag A :=
  (inDegreeDiag_eq_outDegreeDiag_iff A).mpr hA.isWeightBalanced

/-- Outgoing conductance matrix `outDegreeDiag A - A` (the standard Laplace matrix of a weighted
digraph, equal to `A.outLaplacian`). -/
def outConductance (A : Matrix V V R) : Matrix V V R := A.outLaplacian
lemma outConductance_def (A : Matrix V V R) : outConductance A = A.outLaplacian := by rfl
theorem outConductance_eq_sub (A : Matrix V V R) : outConductance A = outDegreeDiag A - A := by
  rw [outConductance_def, Matrix.outLaplacian_def, outDegreeDiag_def]
@[simp, grind =] theorem outConductance_apply (A : Matrix V V R) (i j : V) :
    outConductance A i j = (if i = j then A.outWeight i else 0) - A i j := by
  rw [outConductance_def, Matrix.outLaplacian_apply]
theorem outConductance_diag (A : Matrix V V R) (i : V) :
    outConductance A i i = A.outWeight i - A i i := by simp
theorem outConductance_diag_of_diag_zero {A : Matrix V V R} (hA : ∀ k : V, A k k = 0) (i : V) :
    outConductance A i i = A.outWeight i := by simp [hA i]
theorem outConductance_apply_of_ne (A : Matrix V V R) {i j : V} (hij : i ≠ j) :
    outConductance A i j = -A i j := by simp [hij]

/-- Diagonal entry of `outConductance A` as the sum of off-diagonal outgoing weights. -/
theorem outConductance_diag_eq_sum_erase (A : Matrix V V R) (i : V) :
    outConductance A i i = ∑ j ∈ Finset.univ.erase i, A i j := by
  rw [outConductance_diag, Matrix.outWeight_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)]
  ring

/-- Diagonal entry of `outConductance A` equals the negated sum of off-diagonal row entries. -/
theorem outConductance_diag_eq_neg_sum_row_offDiag (A : Matrix V V R) (i : V) :
    outConductance A i i = -∑ j ∈ Finset.univ.erase i, outConductance A i j := by
  rw [outConductance_diag_eq_sum_erase]
  have hsum : ∑ j ∈ Finset.univ.erase i, outConductance A i j =
      ∑ j ∈ Finset.univ.erase i, (-A i j) :=
    Finset.sum_congr rfl fun j hj ↦ outConductance_apply_of_ne A (Finset.mem_erase.mp hj).1.symm
  rw [hsum, Finset.sum_neg_distrib, neg_neg]

/-- Every row of `outConductance A` sums to zero. -/
theorem sum_row_outConductance (A : Matrix V V R) (i : V) :
    ∑ j : V, outConductance A i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ outConductance A i j) (Finset.mem_univ i),
    outConductance_diag_eq_neg_sum_row_offDiag, neg_add_cancel]

/-- Right multiplication of `outConductance A` by the all-ones vector vanishes. -/
@[simp] theorem outConductance_mulVec_one (A : Matrix V V R) :
    outConductance A *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  rw [outConductance_def]; exact Matrix.outLaplacian_mulVec_const A (1 : R)

/-- Column sum of `outConductance A` equals the out-minus-in degree defect. -/
theorem sum_col_outConductance (A : Matrix V V R) (j : V) :
    ∑ i : V, outConductance A i j = A.outWeight j - A.inWeight j := by
  simpa [outConductance_def, Matrix.vecMul, dotProduct] using Matrix.vecMul_outLaplacian_apply A j

/-- Incoming conductance (untransposed Kirchhoff) matrix `inDegreeDiag A - A`. -/
def inConductance (A : Matrix V V R) : Matrix V V R := inDegreeDiag A - A
lemma inConductance_def (A : Matrix V V R) : inConductance A = inDegreeDiag A - A := by rfl
@[simp, grind =] theorem inConductance_apply (A : Matrix V V R) (i j : V) :
    inConductance A i j = (if i = j then A.inWeight i else 0) - A i j := by
  rw [inConductance_def, Matrix.sub_apply, inDegreeDiag_apply]
theorem inConductance_diag (A : Matrix V V R) (i : V) :
    inConductance A i i = A.inWeight i - A i i := by simp
theorem inConductance_diag_of_diag_zero {A : Matrix V V R} (hA : ∀ k : V, A k k = 0) (i : V) :
    inConductance A i i = A.inWeight i := by simp [hA i]
theorem inConductance_apply_of_ne (A : Matrix V V R) {i j : V} (hij : i ≠ j) :
    inConductance A i j = -A i j := by simp [hij]

/-- Diagonal entry of `inConductance A` as the sum of off-diagonal incoming weights. -/
theorem inConductance_diag_eq_sum_erase (A : Matrix V V R) (i : V) :
    inConductance A i i = ∑ j ∈ Finset.univ.erase i, A j i := by
  rw [inConductance_diag, Matrix.inWeight_def,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ A j i) (Finset.mem_univ i)]
  ring

/-- Diagonal entry of `inConductance A` equals the negated sum of off-diagonal column entries. -/
theorem inConductance_diag_eq_neg_sum_col_offDiag (A : Matrix V V R) (j : V) :
    inConductance A j j = -∑ i ∈ Finset.univ.erase j, inConductance A i j := by
  rw [inConductance_diag_eq_sum_erase]
  have hsum : ∑ i ∈ Finset.univ.erase j, inConductance A i j =
      ∑ i ∈ Finset.univ.erase j, (-A i j) :=
    Finset.sum_congr rfl fun i hi ↦ inConductance_apply_of_ne A (Finset.mem_erase.mp hi).1
  rw [hsum, Finset.sum_neg_distrib, neg_neg]

/-- Action of `inConductance A` on a row vector `x : V → R` from the left. -/
theorem vecMul_inConductance_apply (A : Matrix V V R) (x : V → R) (j : V) :
    (x ᵥ* inConductance A) j = ∑ i : V, A i j * (x j - x i) := by
  simp only [Matrix.vecMul, dotProduct, inConductance_apply, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.inWeight_def,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every column of `inConductance A` sums to zero. -/
theorem sum_col_inConductance (A : Matrix V V R) (j : V) :
    ∑ i : V, inConductance A i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ inConductance A i j) (Finset.mem_univ j),
    inConductance_diag_eq_neg_sum_col_offDiag, neg_add_cancel]

/-- Left multiplication of `inConductance A` by any constant row vector vanishes. -/
theorem const_vecMul_inConductance (A : Matrix V V R) (c : R) :
    (fun _ ↦ c) ᵥ* inConductance A = 0 := by ext j; simp [vecMul_inConductance_apply]

/-- Left multiplication of `inConductance A` by the all-ones vector vanishes. -/
@[simp] theorem one_vecMul_inConductance (A : Matrix V V R) :
    (fun _ ↦ (1 : R)) ᵥ* inConductance A = 0 := const_vecMul_inConductance A (1 : R)

/-- Row sum of `inConductance A` equals the in-minus-out degree defect. -/
theorem sum_row_inConductance (A : Matrix V V R) (i : V) :
    ∑ j : V, inConductance A i j = A.inWeight i - A.outWeight i := by
  simp only [inConductance_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Matrix.outWeight_def]

/-- Reversal-transpose relation: forming the zero-row-sum Laplace matrix `outConductance Aᵀ` of the
arc-reversed digraph yields the transpose `(inConductance A)ᵀ` of the incoming conductance
matrix. -/
theorem outConductance_transpose (A : Matrix V V R) :
    outConductance Aᵀ = (inConductance A)ᵀ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Dual reversal-transpose relation: `inConductance Aᵀ = (outConductance A)ᵀ`. -/
theorem inConductance_transpose (A : Matrix V V R) :
    inConductance Aᵀ = (outConductance A)ᵀ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Off-diagonal entries of the reversed-arc Laplace matrix `outConductance Aᵀ` satisfy
`outConductance Aᵀ i j = -A j i`, while its row sums vanish. -/
theorem outConductance_transpose_offDiag_and_row_sum (A : Matrix V V R) :
    (∀ i j : V, i ≠ j → outConductance Aᵀ i j = -A j i) ∧
      ∀ i : V, ∑ j : V, outConductance Aᵀ i j = 0 :=
  ⟨fun _ _ hij ↦ outConductance_apply_of_ne Aᵀ hij, sum_row_outConductance Aᵀ⟩

/-- Determinants of `outConductance Aᵀ` and `inConductance A` coincide without transposition. -/
theorem det_outConductance_transpose (A : Matrix V V R) :
    (outConductance Aᵀ).det = (inConductance A).det := by
  rw [outConductance_transpose, Matrix.det_transpose]

/-- Every principal minor determinant of the reversed-arc Laplace matrix `outConductance Aᵀ` equals
the corresponding principal minor determinant of `inConductance A`. -/
theorem det_submatrix_outConductance_transpose {W : Type*} [Fintype W] [DecidableEq W]
    (A : Matrix V V R) (f : W → V) :
    ((outConductance Aᵀ).submatrix f f).det = ((inConductance A).submatrix f f).det := by
  rw [outConductance_transpose, ← Matrix.transpose_submatrix, Matrix.det_transpose]

/-- Incoming and outgoing conductance matrices coincide if and only if `A` is weight-balanced. -/
theorem inConductance_eq_outConductance_iff (A : Matrix V V R) :
    inConductance A = outConductance A ↔ A.IsWeightBalanced := by
  rw [inConductance_def, outConductance_eq_sub, sub_left_inj, inDegreeDiag_eq_outDegreeDiag_iff]

/-- For a symmetric adjacency matrix (an undirected weighted graph), incoming and outgoing
conductance matrices coincide. -/
theorem inConductance_eq_outConductance_of_isSymm {A : Matrix V V R} (hA : A.IsSymm) :
    inConductance A = outConductance A :=
  (inConductance_eq_outConductance_iff A).mpr hA.isWeightBalanced

end ConductanceMatrices

/-! ### Asymmetry of incoming and outgoing spanning forest structures -/

section OutgoingForestFamilies

section GeneralRoots
variable {V : Type*}

/-- Set of vertices reachable from a root `r` by directed walks in `F`. -/
def outTreeVerts (F : Digraph V) (r : V) : Set V := {v | ReflTransGen F.Adj r v}

lemma outTreeVerts_def (F : Digraph V) (r : V) :
    outTreeVerts F r = {v | ReflTransGen F.Adj r v} := by rfl

@[simp, grind =] theorem mem_outTreeVerts_iff {F : Digraph V} {r v : V} :
    v ∈ outTreeVerts F r ↔ ReflTransGen F.Adj r v := by rfl

@[simp] theorem outTreeVerts_reverse (F : Digraph V) (r : V) :
    outTreeVerts F.reverse r = F.enteringTreeVerts r := by
  ext v; simp [Digraph.mem_enteringTreeVerts_iff, Digraph.reflTransGen_reverse_iff]

@[simp] theorem enteringTreeVerts_reverse (F : Digraph V) (r : V) :
    F.reverse.enteringTreeVerts r = outTreeVerts F r := by
  ext v; simp [Digraph.mem_enteringTreeVerts_iff, Digraph.reflTransGen_reverse_iff]

end GeneralRoots

section FiniteOutForests
variable {V : Type*} [Fintype V]

/-- Finite set of source roots (vertices with no incoming arcs) of a digraph `F`. -/
noncomputable def outRootFinset (F : Digraph V) : Finset V :=
  @Finset.filter V F.IsSource (Classical.decPred _) Finset.univ

lemma outRootFinset_def (F : Digraph V) :
    outRootFinset F = @Finset.filter V F.IsSource (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_outRootFinset_iff {F : Digraph V} {v : V} :
    v ∈ outRootFinset F ↔ F.IsSource v := by simp [outRootFinset_def]

theorem coe_outRootFinset (F : Digraph V) : (outRootFinset F : Set V) = F.rootSet := by
  ext v; simp

@[simp] theorem outRootFinset_bot : outRootFinset (⊥ : Digraph V) = Finset.univ := by ext v; simp

@[simp] theorem outRootFinset_reverse (F : Digraph V) :
    outRootFinset F.reverse = F.enteringRootFinset := by
  ext v; simp [Digraph.isSource_reverse_iff]

@[simp] theorem enteringRootFinset_reverse (F : Digraph V) :
    F.reverse.enteringRootFinset = outRootFinset F := by
  ext v; simp [Digraph.isSink_reverse_iff]

/-- Finite vertex set of the out-tree rooted at `r` in `F`. -/
noncomputable def outTreeFinset (F : Digraph V) (r : V) : Finset V :=
  @Finset.filter V (fun v ↦ ReflTransGen F.Adj r v) (Classical.decPred _) Finset.univ

lemma outTreeFinset_def (F : Digraph V) (r : V) :
    outTreeFinset F r =
      @Finset.filter V (fun v ↦ ReflTransGen F.Adj r v) (Classical.decPred _) Finset.univ := by rfl

@[simp] theorem mem_outTreeFinset_iff {F : Digraph V} {r v : V} :
    v ∈ outTreeFinset F r ↔ ReflTransGen F.Adj r v := by simp [outTreeFinset_def]

theorem coe_outTreeFinset (F : Digraph V) (r : V) :
    (outTreeFinset F r : Set V) = outTreeVerts F r := by ext v; simp

@[simp] theorem outTreeFinset_reverse (F : Digraph V) (r : V) :
    outTreeFinset F.reverse r = F.enteringTreeFinset r := by
  ext v; simp [Digraph.reflTransGen_reverse_iff]

@[simp] theorem enteringTreeFinset_reverse (F : Digraph V) (r : V) :
    F.reverse.enteringTreeFinset r = outTreeFinset F r := by
  ext v; simp [Digraph.reflTransGen_reverse_iff]

/-- Predicate for `F` being a spanning out-forest of `D` consisting of `k` trees (`k` sources). -/
def IsOutForestK (D F : Digraph V) (k : ℕ) : Prop :=
  F ≤ D ∧ F.IsOutForest ∧ (outRootFinset F).card = k

lemma isOutForestK_def (D F : Digraph V) (k : ℕ) :
    IsOutForestK D F k ↔ F ≤ D ∧ F.IsOutForest ∧ (outRootFinset F).card = k := by rfl

@[simp] theorem isOutForestK_iff {D F : Digraph V} {k : ℕ} :
    IsOutForestK D F k ↔ F ≤ D ∧ F.IsOutForest ∧ (outRootFinset F).card = k := by rfl

/-- Finite family of all spanning $k$-tree out-forests of `D`. -/
noncomputable def outForestsK (D : Digraph V) (k : ℕ) : Finset (Digraph V) :=
  digraphFinset (fun F ↦ IsOutForestK D F k)

lemma outForestsK_def (D : Digraph V) (k : ℕ) :
    outForestsK D k = digraphFinset (fun F ↦ IsOutForestK D F k) := by rfl

@[simp] theorem mem_outForestsK_iff {D F : Digraph V} {k : ℕ} :
    F ∈ outForestsK D k ↔ F ≤ D ∧ F.IsOutForest ∧ (outRootFinset F).card = k := by
  simp [outForestsK_def]

end FiniteOutForests

/-- Concrete 3-vertex inward star digraph with arcs `0 → 2` and `1 → 2`, witnessing the structural
asymmetry between incoming and outgoing spanning trees of a digraph. -/
def inStarDigraph3 : Digraph (Fin 3) where
  Adj i j := (i = 0 ∨ i = 1) ∧ j = 2

lemma inStarDigraph3_def : inStarDigraph3 = ⟨fun i j ↦ (i = 0 ∨ i = 1) ∧ j = 2⟩ := by rfl

@[simp, grind =] theorem inStarDigraph3_adj (i j : Fin 3) :
    inStarDigraph3.Adj i j ↔ (i = 0 ∨ i = 1) ∧ j = 2 := by rfl

private lemma inStarDigraph3_isEnteringForest : inStarDigraph3.IsEnteringForest := by
  rw [Digraph.isEnteringForest_iff]
  refine ⟨fun x hx ↦ ?_, fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm⟩
  obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hx
  have hy2 : y = 2 := hxy.2
  subst hy2
  rcases Relation.ReflTransGen.cases_head hyx with rfl | ⟨z, h2z, _⟩
  · rcases hxy.1 with h0 | h1 <;> omega
  · rcases h2z.1 with h0 | h1 <;> omega

private lemma inStarDigraph3_enteringRootFinset :
    inStarDigraph3.enteringRootFinset = {(2 : Fin 3)} := by
  ext v
  simp only [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_iff, inStarDigraph3_adj,
    Finset.mem_singleton]
  fin_cases v <;> simp

/-- `inStarDigraph3` has a unique 1-tree spanning entering forest (namely itself, rooted at `2`).
-/
theorem enteringForestsK_inStarDigraph3_one :
    enteringForestsK inStarDigraph3 1 = {inStarDigraph3} := by
  ext F
  simp only [mem_enteringForestsK_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hFD, _, hcard⟩
    have h2 : (2 : Fin 3) ∈ F.enteringRootFinset := by
      rw [Digraph.mem_enteringRootFinset_iff, Digraph.isSink_iff]
      intro w h2w; rcases (hFD h2w).1 with h0 | h1 <;> omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    rw [hr, Finset.mem_singleton] at h2
    subst h2
    have h0_not : ¬ F.IsSink 0 := fun hs ↦ by
      have hm : (0 : Fin 3) ∈ F.enteringRootFinset := Digraph.mem_enteringRootFinset_iff.mpr hs
      rw [hr, Finset.mem_singleton] at hm; omega
    have h1_not : ¬ F.IsSink 1 := fun hs ↦ by
      have hm : (1 : Fin 3) ∈ F.enteringRootFinset := Digraph.mem_enteringRootFinset_iff.mpr hs
      rw [hr, Finset.mem_singleton] at hm; omega
    rw [Digraph.isSink_iff] at h0_not h1_not
    push Not at h0_not h1_not
    obtain ⟨w₀, hw₀⟩ := h0_not
    obtain ⟨w₁, hw₁⟩ := h1_not
    have h02 : F.Adj 0 2 := (hFD hw₀).2 ▸ hw₀
    have h12 : F.Adj 1 2 := (hFD hw₁).2 ▸ hw₁
    ext i j
    refine ⟨fun h ↦ hFD h, ?_⟩
    rintro ⟨rfl | rfl, rfl⟩
    exacts [h02, h12]
  · rintro rfl
    exact ⟨le_rfl, inStarDigraph3_isEnteringForest, by simp [inStarDigraph3_enteringRootFinset]⟩

/-- `inStarDigraph3` has zero 1-tree spanning out-forests because both `0` and `1` have no incoming
arcs and must be distinct roots of every spanning out-forest. -/
theorem outForestsK_inStarDigraph3_one_eq_empty :
    outForestsK inStarDigraph3 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro F hF
  rw [mem_outForestsK_iff] at hF
  obtain ⟨hFD, _, hcard⟩ := hF
  have h0 : (0 : Fin 3) ∈ outRootFinset F := by
    rw [mem_outRootFinset_iff, Digraph.isSource_iff]
    intro u hu0; have h2 := (hFD hu0).2; omega
  have h1 : (1 : Fin 3) ∈ outRootFinset F := by
    rw [mem_outRootFinset_iff, Digraph.isSource_iff]
    intro u hu1; have h2 := (hFD hu1).2; omega
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ outRootFinset F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact h0
    · rw [Finset.mem_singleton.mp hx1]; exact h1
  have hle : 2 ≤ (outRootFinset F).card := by simpa using Finset.card_le_card hsub
  omega

/-- Structural asymmetry of incoming and outgoing spanning trees: `inStarDigraph3` admits a unique
spanning entering tree (`(enteringForestsK inStarDigraph3 1).card = 1`) while admitting no
spanning out-tree (`outForestsK inStarDigraph3 1 = ∅`). -/
theorem entering_outgoing_forest_structure_asymmetry :
    (enteringForestsK inStarDigraph3 1).Nonempty ∧
      outForestsK inStarDigraph3 1 = ∅ ∧
      (enteringForestsK inStarDigraph3 1).card ≠ (outForestsK inStarDigraph3 1).card := by
  rw [enteringForestsK_inStarDigraph3_one, outForestsK_inStarDigraph3_one_eq_empty]; simp

end OutgoingForestFamilies

/-! ### Incoming subset arc weights and equivalence with out-forests under arc reversal -/

section OutForestReversalDuality
variable {V : Type*} [Fintype V]

/-- Incoming arc weight of a digraph `G` on a vertex subset `S`: the sum of `v i j` over all arcs
`(i, j)` of `G` whose head `j` belongs to `S`. -/
noncomputable def inArcWeightOn (v : V → V → ℝ) (G : Digraph V) (S : Finset V) : ℝ :=
  ∑ j ∈ S, ∑ i : V, by classical exact if G.Adj i j then v i j else 0

lemma inArcWeightOn_def (v : V → V → ℝ) (G : Digraph V) (S : Finset V) :
    inArcWeightOn v G S =
      ∑ j ∈ S, ∑ i : V, by classical exact if G.Adj i j then v i j else 0 := by rfl

/-- Total incoming arc weight of a digraph `G` across all vertices. -/
noncomputable def inArcWeight (v : V → V → ℝ) (G : Digraph V) : ℝ :=
  inArcWeightOn v G Finset.univ

lemma inArcWeight_def (v : V → V → ℝ) (G : Digraph V) :
    inArcWeight v G = inArcWeightOn v G Finset.univ := by rfl

@[simp] theorem inArcWeightOn_empty (v : V → V → ℝ) (G : Digraph V) :
    inArcWeightOn v G ∅ = 0 := by simp [inArcWeightOn_def]

@[simp] theorem inArcWeightOn_bot (v : V → V → ℝ) (S : Finset V) :
    inArcWeightOn v (⊥ : Digraph V) S = 0 := by simp [inArcWeightOn_def]

@[simp] theorem inArcWeight_bot (v : V → V → ℝ) : inArcWeight v (⊥ : Digraph V) = 0 := by
  simp [inArcWeight_def]

theorem inArcWeightOn_union [DecidableEq V] (v : V → V → ℝ) (G : Digraph V) {S T : Finset V}
    (hdj : Disjoint S T) :
    inArcWeightOn v G (S ∪ T) = inArcWeightOn v G S + inArcWeightOn v G T := by
  simp [inArcWeightOn_def, Finset.sum_union hdj]

/-- Subset-weight reversal identity: the incoming arc weight of `G` on `S` equals the outgoing arc
weight `arcWeightOn` of `G.reverse` on `S` under transposed weights `fun i j ↦ v j i`. -/
theorem inArcWeightOn_eq_arcWeightOn_reverse (v : V → V → ℝ) (G : Digraph V) (S : Finset V) :
    inArcWeightOn v G S = arcWeightOn (fun i j ↦ v j i) G.reverse S := by
  rw [inArcWeightOn_def, arcWeightOn_def]; rfl

/-- Dual subset-weight reversal identity. -/
theorem arcWeightOn_eq_inArcWeightOn_reverse (v : V → V → ℝ) (G : Digraph V) (S : Finset V) :
    arcWeightOn v G S = inArcWeightOn (fun i j ↦ v j i) G.reverse S := by
  rw [arcWeightOn_def, inArcWeightOn_def]; rfl

/-- Total incoming arc weight equals total outgoing arc weight on `Finset.univ`. -/
theorem inArcWeight_eq_arcWeight (v : V → V → ℝ) (G : Digraph V) :
    inArcWeight v G = arcWeight v G := by
  rw [inArcWeight_def, inArcWeightOn_def, arcWeight_def, arcWeightOn_def]
  exact Finset.sum_comm

/-- Reversing all arcs and transposing arc weights preserves total arc weight. -/
theorem arcWeight_reverse_swap (v : V → V → ℝ) (G : Digraph V) :
    arcWeight (fun i j ↦ v j i) G.reverse = arcWeight v G := by
  rw [← inArcWeight_eq_arcWeight (fun i j ↦ v j i) G.reverse, inArcWeight_def,
    inArcWeightOn_eq_arcWeightOn_reverse, Digraph.reverse_reverse, arcWeight_def]

/-- Total incoming arc weight of `G` equals total outgoing arc weight of `G.reverse` with
transposed weights. -/
theorem inArcWeight_eq_arcWeight_reverse (v : V → V → ℝ) (G : Digraph V) :
    inArcWeight v G = arcWeight (fun i j ↦ v j i) G.reverse := by
  rw [inArcWeight_eq_arcWeight, arcWeight_reverse_swap]

/-- Minimum total weight of a spanning $k$-tree out-forest of `D` (defaulting to `⊤` when
`outForestsK D k` is empty). -/
noncomputable def outPhi (D : Digraph V) (v : V → V → ℝ) (k : ℕ) : WithTop ℝ :=
  (outForestsK D k).inf (fun F ↦ (inArcWeight v F : WithTop ℝ))

lemma outPhi_def (D : Digraph V) (v : V → V → ℝ) (k : ℕ) :
    outPhi D v k = (outForestsK D k).inf (fun F ↦ (inArcWeight v F : WithTop ℝ)) := by rfl

/-- Predicate for `F` being a minimum-weight spanning $k$-tree out-forest of `D`. -/
def IsMinOutForestK (D : Digraph V) (v : V → V → ℝ) (k : ℕ) (F : Digraph V) : Prop :=
  F ∈ outForestsK D k ∧ (inArcWeight v F : WithTop ℝ) = outPhi D v k

lemma isMinOutForestK_def (D : Digraph V) (v : V → V → ℝ) (k : ℕ) (F : Digraph V) :
    IsMinOutForestK D v k F ↔
      F ∈ outForestsK D k ∧ (inArcWeight v F : WithTop ℝ) = outPhi D v k := by rfl

/-- Finite set of minimum-weight spanning $k$-tree out-forests of `D`. -/
noncomputable def minOutForestsK (D : Digraph V) (v : V → V → ℝ) (k : ℕ) : Finset (Digraph V) :=
  digraphFinset (IsMinOutForestK D v k)

lemma minOutForestsK_def (D : Digraph V) (v : V → V → ℝ) (k : ℕ) :
    minOutForestsK D v k = digraphFinset (IsMinOutForestK D v k) := by rfl

@[simp] theorem mem_minOutForestsK_iff {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} :
    F ∈ minOutForestsK D v k ↔
      F ∈ outForestsK D k ∧ (inArcWeight v F : WithTop ℝ) = outPhi D v k := by
  simp [minOutForestsK_def, isMinOutForestK_def]

theorem outPhi_le_inArcWeight {D F : Digraph V} {v : V → V → ℝ} {k : ℕ}
    (hF : F ∈ outForestsK D k) : outPhi D v k ≤ (inArcWeight v F : WithTop ℝ) :=
  Finset.inf_le hF

theorem exists_mem_minOutForestsK {D : Digraph V} (v : V → V → ℝ) {k : ℕ}
    (hne : (outForestsK D k).Nonempty) :
    ∃ F, F ∈ minOutForestsK D v k := by
  obtain ⟨F, hF, heq⟩ := Finset.exists_mem_eq_inf (outForestsK D k) hne
    (fun F ↦ (inArcWeight v F : WithTop ℝ))
  exact ⟨F, mem_minOutForestsK_iff.mpr ⟨hF, heq.symm⟩⟩

theorem isMinOutForestK_iff_forall {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} :
    F ∈ minOutForestsK D v k ↔
      F ∈ outForestsK D k ∧ ∀ G ∈ outForestsK D k, inArcWeight v F ≤ inArcWeight v G := by
  rw [mem_minOutForestsK_iff]
  refine and_congr_right fun hF ↦ ?_
  constructor
  · intro heq G hG
    exact WithTop.coe_le_coe.mp (heq ▸ outPhi_le_inArcWeight hG)
  · intro hmin
    refine le_antisymm ?_ (outPhi_le_inArcWeight hF)
    exact Finset.le_inf fun G hG ↦ WithTop.coe_le_coe.mpr (hmin G hG)

/-- `F` is a spanning $k$-tree out-forest of `D` if and only if `F.reverse` is a spanning $k$-tree
entering forest of `D.reverse`. -/
theorem isOutForestK_iff_isEnteringForestK_reverse {D F : Digraph V} {k : ℕ} :
    IsOutForestK D F k ↔ IsEnteringForestK D.reverse F.reverse k := by
  rw [isOutForestK_def, isEnteringForestK_def, Digraph.reverse_le_reverse_iff,
    Digraph.isEnteringForest_reverse_iff, enteringRootFinset_reverse]

/-- Membership equivalence between `outForestsK D k` and `enteringForestsK D.reverse k` via
`Digraph.reverse`. -/
theorem mem_outForestsK_iff_reverse {D F : Digraph V} {k : ℕ} :
    F ∈ outForestsK D k ↔ F.reverse ∈ enteringForestsK D.reverse k := by
  rw [mem_outForestsK_iff, mem_enteringForestsK_iff, Digraph.reverse_le_reverse_iff,
    Digraph.isEnteringForest_reverse_iff, enteringRootFinset_reverse]

/-- Dual membership equivalence on reversed digraphs. -/
theorem mem_enteringForestsK_reverse_iff {D F : Digraph V} {k : ℕ} :
    F ∈ enteringForestsK D.reverse k ↔ F.reverse ∈ outForestsK D k := by
  rw [mem_outForestsK_iff_reverse, Digraph.reverse_reverse]

/-- Mapping `outForestsK D k` along `Digraph.reverse` produces `enteringForestsK D.reverse k`. -/
theorem outForestsK_map_reverse (D : Digraph V) (k : ℕ) :
    (outForestsK D k).map (Digraph.reverseOrderIso V).toEquiv.toEmbedding =
      enteringForestsK D.reverse k := by
  ext F
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding,
    Digraph.reverseOrderIso_apply]
  refine ⟨?_, fun hF ↦ ⟨F.reverse, mem_enteringForestsK_reverse_iff.mp hF,
    Digraph.reverse_reverse F⟩⟩
  rintro ⟨G, hG, rfl⟩
  exact mem_outForestsK_iff_reverse.mp hG

/-- Exact equality between the minimum $k$-tree out-forest weight of `(D, v)` and the minimum
$k$-tree entering-forest weight of `(D.reverse, fun i j ↦ v j i)`. -/
theorem outPhi_eq_phi_reverse (D : Digraph V) (v : V → V → ℝ) (k : ℕ) :
    outPhi D v k = phi D.reverse (fun i j ↦ v j i) k := by
  rw [phi_def, ← outForestsK_map_reverse D k, Finset.inf_map, outPhi_def]
  refine Finset.inf_congr rfl fun F _ ↦ ?_
  simp [Digraph.reverseOrderIso_apply, inArcWeight_eq_arcWeight_reverse]

/-- `F` is a minimum $k$-tree out-forest of `(D, v)` if and only if `F.reverse` is a minimum
$k$-tree entering forest of `(D.reverse, fun i j ↦ v j i)`. -/
theorem mem_minOutForestsK_iff_reverse {D F : Digraph V} {v : V → V → ℝ} {k : ℕ} :
    F ∈ minOutForestsK D v k ↔
      F.reverse ∈ minEnteringForestsK D.reverse (fun i j ↦ v j i) k := by
  rw [mem_minOutForestsK_iff, mem_minEnteringForestsK_iff, mem_outForestsK_iff_reverse,
    outPhi_eq_phi_reverse, inArcWeight_eq_arcWeight_reverse]

/-- Mapping `minOutForestsK D v k` along `Digraph.reverse` produces
`minEnteringForestsK D.reverse (fun i j ↦ v j i) k`. -/
theorem minOutForestsK_map_reverse (D : Digraph V) (v : V → V → ℝ) (k : ℕ) :
    (minOutForestsK D v k).map (Digraph.reverseOrderIso V).toEquiv.toEmbedding =
      minEnteringForestsK D.reverse (fun i j ↦ v j i) k := by
  ext F
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding,
    Digraph.reverseOrderIso_apply]
  refine ⟨?_, fun hF ↦ ⟨F.reverse, ?_, Digraph.reverse_reverse F⟩⟩
  · rintro ⟨G, hG, rfl⟩
    exact mem_minOutForestsK_iff_reverse.mp hG
  · rw [mem_minOutForestsK_iff_reverse, Digraph.reverse_reverse]
    exact hF

/-- Canonical bijection via `Digraph.reverse` between minimum $k$-tree out-forests of `(D, v)` and
minimum $k$-tree entering forests of `(D.reverse, fun i j ↦ v j i)`. -/
noncomputable def minOutForestsKEquivMinEnteringForestsKReverse (D : Digraph V) (v : V → V → ℝ)
    (k : ℕ) :
    {F : Digraph V // F ∈ minOutForestsK D v k} ≃
      {F : Digraph V // F ∈ minEnteringForestsK D.reverse (fun i j ↦ v j i) k} where
  toFun F := ⟨F.1.reverse, mem_minOutForestsK_iff_reverse.mp F.2⟩
  invFun F := ⟨F.1.reverse, by
    rw [mem_minOutForestsK_iff_reverse, Digraph.reverse_reverse]
    exact F.2⟩
  left_inv F := Subtype.ext (Digraph.reverse_reverse F.1)
  right_inv F := Subtype.ext (Digraph.reverse_reverse F.1)

@[simp] theorem minOutForestsKEquivMinEnteringForestsKReverse_apply (D : Digraph V)
    (v : V → V → ℝ) (k : ℕ) (F : {F : Digraph V // F ∈ minOutForestsK D v k}) :
    (minOutForestsKEquivMinEnteringForestsKReverse D v k F).1 = F.1.reverse := by rfl

@[simp] theorem minOutForestsKEquivMinEnteringForestsKReverse_symm_apply (D : Digraph V)
    (v : V → V → ℝ) (k : ℕ)
    (F : {F : Digraph V // F ∈ minEnteringForestsK D.reverse (fun i j ↦ v j i) k}) :
    ((minOutForestsKEquivMinEnteringForestsKReverse D v k).symm F).1 = F.1.reverse := by rfl

/-- Component-weight preservation under arc reversal: the incoming arc weight of any out-tree
component `outTreeFinset F r` equals the outgoing arc weight of the reversed entering-tree
component `F.reverse.enteringTreeFinset r` under transposed weights. -/
theorem inArcWeightOn_outTreeFinset_eq_arcWeightOn_reverse (v : V → V → ℝ) (F : Digraph V)
    (r : V) :
    inArcWeightOn v F (outTreeFinset F r) =
      arcWeightOn (fun i j ↦ v j i) F.reverse (F.reverse.enteringTreeFinset r) := by
  rw [enteringTreeFinset_reverse, inArcWeightOn_eq_arcWeightOn_reverse]

end OutForestReversalDuality

end Papers.arxiv_2504_14484
