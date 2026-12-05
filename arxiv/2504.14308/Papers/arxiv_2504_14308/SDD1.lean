module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Jianzhou Liu, Wenlong Zeng, "The
   Schur complements for $SDD_{1}$ matrices and their application to linear complementarity
   problems", arXiv:2504.14308, https://arxiv.org/abs/2504.14308. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14308.SubsetSchur

/-!
# Row-Partitioned Sums, $\mathrm{SDD}_1$ Matrices, and Peña's Hierarchy

This module formalizes the preliminary definitions, row-sum notation, scalar inequalities, and
matrix-class hierarchy from Section 2 and the notation setup of Section 3 of Yang Hu, Jianzhou Liu,
and Wenlong Zeng, *The Schur complements for $SDD_1$ matrices and their application to linear
complementarity problems* (`arXiv:2504.14308v1`):

1. **Row-dominance partition sets**: the non-diagonally dominant row set `nondomRowSet`
   ($N_1(A) = \{i : |a_{ii}| \le R_i(A)\}$) and strictly diagonally dominant row set
   `domRowSet` ($N_2(A) = \{i : R_i(A) < |a_{ii}|\}$), together with complement/partition
   identities, diagonal positivity on $N_2(A)$, characterization of strict row diagonal dominance,
   and invariance under comparison matrices, negation, principal reindexing, and nonsingular left
   diagonal scaling.
2. **Subset-restricted and scaled row sums**: `subsetOffDiagRowSum` ($R^S_i(A)$),
   `subsetScaledRowSum` ($Q^S_i(A)$), Peña's modified row sum `sdd1RowSum`
   ($P_i(A) = R^{N_1}_i(A) + Q^{N_2}_i(A)$), and the $D_1$-diagonally dominant degree
   `sdd1DomMargin` ($\delta_i(A) = |a_{ii}| - P_i(A)$), including `submatrixBlock`
   identification `(A.submatrixBlock α α).offDiagRowSum u = subsetOffDiagRowSum A α u.1` and strict
   row diagonal dominance of `A.submatrixBlock α α` for $\alpha \subseteq N_2(A)$.
3. **$\mathrm{SDD}_1$ matrices and Peña's inclusion hierarchy**: `IsSDD1`, invertibility and
   positive-diagonal $P$-matrix consequences (`isPMatrix_of_isHMatrix_of_diag_pos`,
   `isPMatrix_of_isSDD1_of_diag_pos`), the inclusions
   `isSDD1_of_isStrictlyRowDiagDominant` and `isHMatrix_of_isSDD1`, coincidence of
   `IsSDD1` and `IsHMatrix` on index types of cardinality at most $2$
   (`isSDD1_iff_isHMatrix_of_card_le_two`), and strictness
   $\{\mathrm{SDD}\} \subsetneq \{\mathrm{SDD}_1\} \subsetneq \{H\}$ via concrete real witnesses on
   `Fin 2` and `Fin 3` and general `RCLike` extensions for $n \ge 2$ and $n \ge 3$.
4. **Scalar fractional and convex-interpolation inequalities**:
   `div_le_add_div_add_of_le`, `div_le_add_div_add`,
   `min_le_one_sub_add_mul`, `one_sub_add_mul_le_max`,
   `one_sub_add_mul_pos`, and `mul_div_one_sub_add_mul_le`.

## Main declarations

* `nondomRowSet`, `domRowSet`, `mem_nondomRowSet`, `mem_domRowSet`,
  `compl_domRowSet`, `compl_nondomRowSet`,
  `isStrictlyRowDiagDominant_iff_domRowSet_eq_univ`,
  `isStrictlyRowDiagDominant_iff_nondomRowSet_eq_empty`.
* `subsetOffDiagRowSum`, `subsetScaledRowSum`, `sdd1RowSum`,
  `sdd1DomMargin`, `offDiagRowSum_submatrixBlock`,
  `isStrictlyRowDiagDominant_submatrixBlock_of_subset_domRowSet`,
  `sdd1RowSum_le_of_subset_domRowSet`, `sdd1RowSum_le_offDiagRowSum`.
* `IsSDD1`, `isSDD1_iff_sdd1DomMargin_pos`, `domRowSet_nonempty_of_isSDD1`,
  `isSDD1_of_isStrictlyRowDiagDominant`, `isHMatrix_of_isSDD1`, `isUnit_of_isSDD1`,
  `det_ne_zero_of_isSDD1`, `isPMatrix_of_isHMatrix_of_diag_pos`,
  `isPMatrix_of_isSDD1_of_diag_pos`.
* `exists_isSDD1_not_isStrictlyRowDiagDominant_twoByTwo`,
  `ssubset_sdd_sdd1_of_two_le_card`, `ssubset_sdd_sdd1_fin`,
  `isSDD1_iff_isHMatrix_of_card_le_two`,
  `exists_isHMatrix_not_isSDD1_threeByThree`,
  `ssubset_sdd1_hMatrix_of_three_le_card`, `ssubset_sdd1_hMatrix_fin`.
* `div_le_add_div_add_of_le`, `div_le_add_div_add`,
  `min_le_one_sub_add_mul`, `one_sub_add_mul_le_max`,
  `one_sub_add_mul_pos`, `mul_div_one_sub_add_mul_le`.

## Source correspondence

Corresponds to `SDD1_matrices_and_prior_construction_of_Schur_complements.tex`
(`arXiv:2504.14308v1`), Section 2 (`\label{section.2}`) and Section 3 notation/remarks
(`\label{section.3}`):
* Section 2 (`\label{section.2}`, lines 276–300, 315–336): modulus/comparison matrices, SDD
  matrices, M-matrices, and H-matrices are provided upstream by `Matrix.entrywiseAbs`,
  `Matrix.comparisonMatrix`, `Matrix.IsStrictlyRowDiagDominant`, `Matrix.IsNonsingularMMatrix`, and
  `Matrix.IsHMatrix` in `PaperLib.LinearAlgebra.Matrix.HMatrix`, `MMatrix`, and `DiagDominant`;
  the row partition sets $N_1(A)$ and $N_2(A)$ (lines 281–284) are formalized by `nondomRowSet` and
  `domRowSet`.
* Section 2 (`\label{eq 2.1}`, lines 305–310) and Section 3 (`\label{section.3}`, lines 431–435,
  720–725): $R^S_i(A)$, $Q^S_i(A)$, $P_i(A)$, $\delta_i = |a_{ii}| - P_i(A)$, and $\mathrm{SDD}_1$
  matrices are formalized by `subsetOffDiagRowSum`, `subsetScaledRowSum`, `sdd1RowSum`,
  `sdd1DomMargin`, `IsSDD1`, and `isSDD1_iff_sdd1DomMargin_pos`.
* Section 2 (`\label{Lemma 2.1}`, lines 339–344): Ostrowski's inequality $\langle A\rangle^{-1} \ge
  |A^{-1}|$ is `Matrix.IsHMatrix.norm_inv_apply_le` in `PaperLib.LinearAlgebra.Matrix.HMatrix`.
* Section 2 (Peña's hierarchy lemma, lines 351–355): $\{\mathrm{SDD}\} \subsetneq \{\mathrm{SDD}_1\}
  \subsetneq \{H\}$ is formalized by `isSDD1_of_isStrictlyRowDiagDominant`,
  `isHMatrix_of_isSDD1`, `exists_isSDD1_not_isStrictlyRowDiagDominant_twoByTwo`,
  `ssubset_sdd_sdd1_of_two_le_card`, `ssubset_sdd_sdd1_fin`,
  `exists_isHMatrix_not_isSDD1_threeByThree`, `ssubset_sdd1_hMatrix_of_three_le_card`,
  and `ssubset_sdd1_hMatrix_fin` (with the $n \le 2$ boundary given by
  `isSDD1_iff_isHMatrix_of_card_le_two`).
* Section 2 (`\label{Lemma 2.2}`, `\label{Lemma 2.3}`, `\label{Lemma 2.4}`, lines 359–394):
  nonnegative matrix-vector monotonicity, the Crabtree–Haynsworth quotient formula, and Schur's
  determinant formula are `mulVec_mono_of_isEntrywiseNonneg`, `subsetSchur_quotient`, and
  `det_eq_det_submatrixBlock_mul_det_subsetSchur` in `Papers.«arxiv-2504.14308».SubsetSchur`.
* Section 2 (`\label{Lemma 2.5}`, lines 400–401): `div_le_add_div_add` and its boundary
  extension `div_le_add_div_add_of_le`.
* Section 2 (`\label{Lemma 2.6}`, lines 405–413): `mul_div_one_sub_add_mul_le`,
  `min_le_one_sub_add_mul`, `one_sub_add_mul_le_max`, and
  `one_sub_add_mul_pos`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2504_14308

/-! ### 1. Scalar fractional and convex-interpolation inequalities -/

section RealInequalities

/-- For real numbers $b \le a$ with $0 < a$ and $0 \le c$, adding $c$ to both numerator and
denominator does not decrease the fraction: $b / a \le (b + c) / (a + c)$. -/
theorem div_le_add_div_add_of_le {a b c : ℝ} (ha : 0 < a) (hba : b ≤ a) (hc : 0 ≤ c) :
    b / a ≤ (b + c) / (a + c) := by
  have hac : 0 < a + c := add_pos_of_pos_of_nonneg ha hc
  rw [div_le_div_iff₀ ha hac]
  have hmul : b * c ≤ a * c := mul_le_mul_of_nonneg_right hba hc
  linarith

/-- For real numbers $0 < b < a$ and $0 \le c$, one has $b / a \le (b + c) / (a + c)$. -/
theorem div_le_add_div_add {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 ≤ c) :
    b / a ≤ (b + c) / (a + c) :=
  div_le_add_div_add_of_le (hb.trans hba) hba.le hc

/-- For any $\gamma \in \mathbb{R}$ and $x \in [0, 1]$, the affine interpolation
$1 - x + \gamma x$ is bounded below by $\min(\gamma, 1)$. -/
theorem min_le_one_sub_add_mul {γ x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    min γ 1 ≤ 1 - x + γ * x := by
  rcases hx with ⟨hx0, hx1⟩
  rcases le_total γ 1 with hγ1 | h1γ
  · rw [min_eq_left hγ1]
    nlinarith
  · rw [min_eq_right h1γ]
    nlinarith

/-- For any $\gamma \in \mathbb{R}$ and $x \in [0, 1]$, the affine interpolation
$1 - x + \gamma x$ is bounded above by $\max(\gamma, 1)$. -/
theorem one_sub_add_mul_le_max {γ x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - x + γ * x ≤ max γ 1 := by
  rcases hx with ⟨hx0, hx1⟩
  rcases le_total γ 1 with hγ1 | h1γ
  · rw [max_eq_right hγ1]
    nlinarith
  · rw [max_eq_left h1γ]
    nlinarith

/-- For $\gamma > 0$ and $x \in [0, 1]$, the affine interpolation $1 - x + \gamma x$ is strictly
positive. -/
theorem one_sub_add_mul_pos {γ x : ℝ} (hγ : 0 < γ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - x + γ * x :=
  (lt_min hγ zero_lt_one).trans_le (min_le_one_sub_add_mul hx)

/-- For $\gamma > 0$, $\eta \ge 0$, and $x \in [0, 1]$, one has
$\eta x / (1 - x + \gamma x) \le \eta / \gamma$. -/
theorem mul_div_one_sub_add_mul_le {γ η x : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : η * x / (1 - x + γ * x) ≤ η / γ := by
  have hpos : 0 < 1 - x + γ * x := one_sub_add_mul_pos hγ hx
  rw [div_le_div_iff₀ hpos hγ]
  have hprod : 0 ≤ η * (1 - x) := mul_nonneg hη (sub_nonneg.mpr hx.2)
  linarith

end RealInequalities

/-! ### 2. Row-partition sets $N_1(A)$ and $N_2(A)$ -/

section RowPartition

section Norm

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Norm R]

/-- The **non-diagonally dominant row set** $N_1(A) = \{i : \|A_{ii}\| \le R_i(A)\}$ of a finite
square matrix `A`. -/
noncomputable def nondomRowSet (A : Matrix ι ι R) : Finset ι :=
  Finset.univ.filter fun i ↦ ‖A i i‖ ≤ A.offDiagRowSum i

/-- Definitional expansion of `(nondomRowSet Matrix)`. -/
theorem nondomRowSet_def (A : Matrix ι ι R) :
    (nondomRowSet A) = Finset.univ.filter fun i ↦ ‖A i i‖ ≤ A.offDiagRowSum i := rfl

/-- The **strictly diagonally dominant row set** $N_2(A) = \{i : R_i(A) < \|A_{ii}\|\}$ of a finite
square matrix `A`. -/
noncomputable def domRowSet (A : Matrix ι ι R) : Finset ι :=
  Finset.univ.filter fun i ↦ A.offDiagRowSum i < ‖A i i‖

/-- Definitional expansion of `(domRowSet Matrix)`. -/
theorem domRowSet_def (A : Matrix ι ι R) :
    (domRowSet A) = Finset.univ.filter fun i ↦ A.offDiagRowSum i < ‖A i i‖ := rfl

@[simp, grind =]
theorem mem_nondomRowSet {A : Matrix ι ι R} {i : ι} :
    i ∈ (nondomRowSet A) ↔ ‖A i i‖ ≤ A.offDiagRowSum i := by
  simp [nondomRowSet_def]

@[simp, grind =]
theorem mem_domRowSet {A : Matrix ι ι R} {i : ι} :
    i ∈ (domRowSet A) ↔ A.offDiagRowSum i < ‖A i i‖ := by
  simp [domRowSet_def]

/-- The row sets `(nondomRowSet A)` and `(domRowSet A)` are disjoint. -/
theorem disjoint_nondomRowSet_domRowSet (A : Matrix ι ι R) :
    Disjoint (nondomRowSet A) (domRowSet A) :=
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    (not_lt_of_ge (mem_nondomRowSet.mp hi₁)) (mem_domRowSet.mp hi₂)

/-- Symmetric form of `Matrix.disjoint_nondomRowSet_domRowSet`. -/
theorem disjoint_domRowSet_nondomRowSet (A : Matrix ι ι R) :
    Disjoint (domRowSet A) (nondomRowSet A) :=
  (disjoint_nondomRowSet_domRowSet A).symm

/-- The row sets `(nondomRowSet A)` and `(domRowSet A)` cover `Finset.univ`. -/
theorem nondomRowSet_union_domRowSet (A : Matrix ι ι R) :
    (nondomRowSet A) ∪ (domRowSet A) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_nondomRowSet, mem_domRowSet, Finset.mem_univ, iff_true]
  exact le_or_gt (‖A i i‖) (A.offDiagRowSum i)

/-- Symmetric union identity `(domRowSet A) ∪ (nondomRowSet A) = Finset.univ`. -/
theorem domRowSet_union_nondomRowSet (A : Matrix ι ι R) :
    (domRowSet A) ∪ (nondomRowSet A) = Finset.univ := by
  rw [Finset.union_comm, nondomRowSet_union_domRowSet]

@[simp, grind =]
theorem compl_domRowSet (A : Matrix ι ι R) : (domRowSet A)ᶜ = (nondomRowSet A) := by
  ext i
  simp [not_lt]

@[simp, grind =]
theorem compl_nondomRowSet (A : Matrix ι ι R) : (nondomRowSet A)ᶜ = (domRowSet A) := by
  ext i
  simp [not_le]

/-- Non-membership in `(nondomRowSet A)` is equivalent to membership in `(domRowSet A)`. -/
theorem notMem_nondomRowSet_iff {A : Matrix ι ι R} {i : ι} :
    i ∉ (nondomRowSet A) ↔ i ∈ (domRowSet A) := by
  rw [← Finset.mem_compl, compl_nondomRowSet]

/-- Non-membership in `(domRowSet A)` is equivalent to membership in `(nondomRowSet A)`. -/
theorem notMem_domRowSet_iff {A : Matrix ι ι R} {i : ι} :
    i ∉ (domRowSet A) ↔ i ∈ (nondomRowSet A) := by
  rw [← Finset.mem_compl, compl_domRowSet]

/-- The cardinalities of `(nondomRowSet A)` and `(domRowSet A)` sum to `Fintype.card ι`. -/
theorem card_nondomRowSet_add_card_domRowSet (A : Matrix ι ι R) :
    (nondomRowSet A).card + (domRowSet A).card = Fintype.card ι := by
  rw [← Finset.card_union_of_disjoint (disjoint_nondomRowSet_domRowSet A),
    nondomRowSet_union_domRowSet, Finset.card_univ]

/-- `A` is strictly row diagonally dominant if and only if `(domRowSet A) = Finset.univ`. -/
theorem isStrictlyRowDiagDominant_iff_domRowSet_eq_univ {A : Matrix ι ι R} :
    A.IsStrictlyRowDiagDominant ↔ (domRowSet A) = Finset.univ := by
  simp [isStrictlyRowDiagDominant_iff, Finset.eq_univ_iff_forall]

/-- `A` is strictly row diagonally dominant if and only if `(nondomRowSet A) = ∅`. -/
theorem isStrictlyRowDiagDominant_iff_nondomRowSet_eq_empty {A : Matrix ι ι R} :
    A.IsStrictlyRowDiagDominant ↔ (nondomRowSet A) = ∅ := by
  simp [isStrictlyRowDiagDominant_iff, Finset.eq_empty_iff_forall_notMem]

end Norm

section Reindex

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Norm R]

@[grind =]
theorem mem_nondomRowSet_submatrix_equiv (A : Matrix ι ι R) (e : κ ≃ ι) (i : κ) :
    i ∈ (nondomRowSet (A.submatrix e e)) ↔ e i ∈ (nondomRowSet A) := by
  simp

@[grind =]
theorem mem_domRowSet_submatrix_equiv (A : Matrix ι ι R) (e : κ ≃ ι) (i : κ) :
    i ∈ (domRowSet (A.submatrix e e)) ↔ e i ∈ (domRowSet A) := by
  simp

/-- Reindexing `A` along `e : κ ≃ ι` maps `(nondomRowSet A)` along `e.symm`. -/
theorem nondomRowSet_submatrix_equiv (A : Matrix ι ι R) (e : κ ≃ ι) :
    (nondomRowSet (A.submatrix e e)) = (nondomRowSet A).map e.symm.toEmbedding := by
  ext i
  simp [Finset.mem_map_equiv]

/-- Reindexing `A` along `e : κ ≃ ι` maps `(domRowSet A)` along `e.symm`. -/
theorem domRowSet_submatrix_equiv (A : Matrix ι ι R) (e : κ ≃ ι) :
    (domRowSet (A.submatrix e e)) = (domRowSet A).map e.symm.toEmbedding := by
  ext i
  simp [Finset.mem_map_equiv]

end Reindex

section SeminormedAddCommGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup R]

@[simp, grind =]
theorem nondomRowSet_comparisonMatrix (A : Matrix ι ι R) :
    (nondomRowSet A.comparisonMatrix) = (nondomRowSet A) := by
  ext i
  simp [offDiagRowSum_comparisonMatrix]

@[simp, grind =]
theorem domRowSet_comparisonMatrix (A : Matrix ι ι R) :
    (domRowSet A.comparisonMatrix) = (domRowSet A) := by
  ext i
  simp [offDiagRowSum_comparisonMatrix]

@[simp, grind =]
theorem nondomRowSet_neg (A : Matrix ι ι R) : (nondomRowSet (-A)) = (nondomRowSet A) := by
  rw [← nondomRowSet_comparisonMatrix (-A), comparisonMatrix_neg, nondomRowSet_comparisonMatrix]

@[simp, grind =]
theorem domRowSet_neg (A : Matrix ι ι R) : (domRowSet (-A)) = (domRowSet A) := by
  rw [← domRowSet_comparisonMatrix (-A), comparisonMatrix_neg, domRowSet_comparisonMatrix]

/-- Every row in `(domRowSet A)` has a diagonal entry of strictly positive seminorm. -/
theorem norm_diag_pos_of_mem_domRowSet {A : Matrix ι ι R} {i : ι} (hi : i ∈ (domRowSet A)) :
    0 < ‖A i i‖ :=
  (A.offDiagRowSum_nonneg i).trans_lt (mem_domRowSet.mp hi)

/-- Every row in `(domRowSet A)` has a nonzero diagonal entry. -/
theorem diag_ne_zero_of_mem_domRowSet {A : Matrix ι ι R} {i : ι} (hi : i ∈ (domRowSet A)) :
    A i i ≠ 0 := by
  intro h0
  have hpos := norm_diag_pos_of_mem_domRowSet hi
  rw [h0, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Every row in `(domRowSet A)` has strictly positive row dominance margin. -/
theorem rowDomMargin_pos_of_mem_domRowSet {A : Matrix ι ι R} {i : ι} (hi : i ∈ (domRowSet A)) :
    0 < A.rowDomMargin i := by
  rw [rowDomMargin_def]
  exact sub_pos.mpr (mem_domRowSet.mp hi)

/-- Every row in `(nondomRowSet A)` has nonpositive row dominance margin. -/
theorem rowDomMargin_nonpos_of_mem_nondomRowSet {A : Matrix ι ι R} {i : ι}
    (hi : i ∈ (nondomRowSet A)) : A.rowDomMargin i ≤ 0 := by
  rw [rowDomMargin_def]
  exact sub_nonpos.mpr (mem_nondomRowSet.mp hi)

/-- The scaled off-diagonal ratio `A.offDiagRowSum i / ‖A i i‖` is always nonnegative. -/
theorem offDiagRowSum_div_norm_diag_nonneg (A : Matrix ι ι R) (i : ι) :
    0 ≤ A.offDiagRowSum i / ‖A i i‖ :=
  div_nonneg (A.offDiagRowSum_nonneg i) (norm_nonneg _)

/-- For every row `i ∈ (domRowSet A)`, the ratio `A.offDiagRowSum i / ‖A i i‖` is strictly below
`1`. -/
theorem offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet {A : Matrix ι ι R} {i : ι}
    (hi : i ∈ (domRowSet A)) : A.offDiagRowSum i / ‖A i i‖ < 1 :=
  (div_lt_one (norm_diag_pos_of_mem_domRowSet hi)).mpr (mem_domRowSet.mp hi)

end SeminormedAddCommGroup

section DiagonalMul

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

/-- Left multiplication by a nonsingular diagonal matrix preserves `(nondomRowSet Matrix)`. -/
theorem nondomRowSet_diagonal_mul {d : ι → K} (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι K) :
    (nondomRowSet (diagonal d * A)) = (nondomRowSet A) := by
  ext i
  simp only [mem_nondomRowSet, offDiagRowSum_diagonal_mul, Matrix.diagonal_mul, norm_mul]
  exact mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hd i))

/-- Left multiplication by a nonsingular diagonal matrix preserves `(domRowSet Matrix)`. -/
theorem domRowSet_diagonal_mul {d : ι → K} (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι K) :
    (domRowSet (diagonal d * A)) = (domRowSet A) := by
  rw [← compl_nondomRowSet, nondomRowSet_diagonal_mul hd, compl_nondomRowSet]

end DiagonalMul

end RowPartition

/-! ### 3. Subset-restricted sums $R^S_i(A)$, scaled sums $Q^S_i(A)$, and $P_i(A)$ -/

section SubsetRowSums

section SubsetOffDiagBasic

variable {ι R : Type*} [DecidableEq ι] [Norm R]

/-- The **subset-restricted off-diagonal row sum**
$R^S_i(A) = \sum_{j \in S \setminus \{i\}} \|A_{ij}\|$ of `A` over `S : Finset ι`. -/
noncomputable def subsetOffDiagRowSum (A : Matrix ι ι R) (S : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ S.erase i, ‖A i j‖

/-- Definitional expansion of `(subsetOffDiagRowSum Matrix)`. -/
theorem subsetOffDiagRowSum_def (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum A) S i = ∑ j ∈ S.erase i, ‖A i j‖ := rfl

@[simp, grind =]
theorem subsetOffDiagRowSum_empty (A : Matrix ι ι R) (i : ι) :
    (subsetOffDiagRowSum A) ∅ i = 0 := by
  simp [subsetOffDiagRowSum_def]

@[simp, grind =]
theorem subsetOffDiagRowSum_singleton_self (A : Matrix ι ι R) (i : ι) :
    (subsetOffDiagRowSum A) {i} i = 0 := by
  simp [subsetOffDiagRowSum_def]

/-- On a singleton `{j}` with `i ≠ j`, `(subsetOffDiagRowSum A) {j} i = ‖A i j‖`. -/
theorem subsetOffDiagRowSum_singleton_of_ne (A : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    (subsetOffDiagRowSum A) {j} i = ‖A i j‖ := by
  have her : ({j} : Finset ι).erase i = {j} :=
    Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hij)
  rw [subsetOffDiagRowSum_def, her, Finset.sum_singleton]

@[simp, grind =]
theorem subsetOffDiagRowSum_erase_self (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum A) (S.erase i) i = (subsetOffDiagRowSum A) S i := by
  simp [subsetOffDiagRowSum_def]

@[simp, grind =]
theorem subsetOffDiagRowSum_insert_self (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum A) (insert i S) i = (subsetOffDiagRowSum A) S i := by
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def, Finset.erase_insert_eq_erase]

/-- Inserting `j ∉ S` with `j ≠ i` adds `‖A i j‖` to `(subsetOffDiagRowSum A) S i`. -/
theorem subsetOffDiagRowSum_insert_of_notMem (A : Matrix ι ι R) {S : Finset ι} {i j : ι}
    (hjS : j ∉ S) (hji : j ≠ i) :
    (subsetOffDiagRowSum A) (insert j S) i = ‖A i j‖ + (subsetOffDiagRowSum A) S i := by
  have her : (insert j S).erase i = insert j (S.erase i) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_insert]
    exact ⟨fun ⟨hki, hkjS⟩ ↦ hkjS.elim Or.inl fun hkS ↦ Or.inr ⟨hki, hkS⟩,
      fun h ↦ h.elim (fun hkj ↦ ⟨hkj ▸ hji, Or.inl hkj⟩) fun ⟨hki, hkS⟩ ↦ ⟨hki, Or.inr hkS⟩⟩
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def, her,
    Finset.sum_insert (fun h ↦ hjS (Finset.mem_of_mem_erase h))]

/-- Additivity of `(subsetOffDiagRowSum Matrix)` across disjoint index subsets. -/
theorem subsetOffDiagRowSum_union_disjoint (A : Matrix ι ι R) {S T : Finset ι}
    (hST : Disjoint S T) (i : ι) :
    (subsetOffDiagRowSum A) (S ∪ T) i =
      (subsetOffDiagRowSum A) S i + (subsetOffDiagRowSum A) T i := by
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def, subsetOffDiagRowSum_def,
    Finset.erase_union_distrib,
    Finset.sum_union (hST.mono (Finset.erase_subset i S) (Finset.erase_subset i T))]

/-- The off-diagonal row sum of the principal block `A.submatrixBlock α α` at `u : ↥α` equals the
subset-restricted off-diagonal row sum `(subsetOffDiagRowSum A) α u.1`. -/
@[simp, grind =]
theorem offDiagRowSum_submatrixBlock (A : Matrix ι ι R) (α : Finset ι) (u : ↥α) :
    (submatrixBlock A α α).offDiagRowSum u = (subsetOffDiagRowSum A) α u.1 := by
  rw [offDiagRowSum_def, subsetOffDiagRowSum_def]
  refine Finset.sum_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
  · intro v hv
    exact Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hv).1, v.2⟩
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hju, hjα⟩
    exact ⟨⟨j, hjα⟩, Finset.mem_erase.mpr ⟨fun h ↦ hju (congrArg Subtype.val h),
      Finset.mem_univ _⟩, rfl⟩

end SubsetOffDiagBasic

section SubsetOffDiagFintype

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Norm R]

@[simp, grind =]
theorem subsetOffDiagRowSum_univ (A : Matrix ι ι R) (i : ι) :
    (subsetOffDiagRowSum A) Finset.univ i = A.offDiagRowSum i := by
  rw [subsetOffDiagRowSum_def, offDiagRowSum_def]

/-- Complementary subsets split the full off-diagonal row sum `A.offDiagRowSum i`. -/
theorem subsetOffDiagRowSum_add_compl (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum A) S i + (subsetOffDiagRowSum A) Sᶜ i = A.offDiagRowSum i := by
  rw [← subsetOffDiagRowSum_union_disjoint A disjoint_compl_right i, Finset.union_compl,
    subsetOffDiagRowSum_univ]

/-- Partitioning `Finset.univ` into `(nondomRowSet A)` and `(domRowSet A)` splits
`A.offDiagRowSum i`. -/
theorem offDiagRowSum_eq_subsetOffDiagRowSum_nondom_add_dom (A : Matrix ι ι R) (i : ι) :
    A.offDiagRowSum i =
      (subsetOffDiagRowSum A) (nondomRowSet A) i + (subsetOffDiagRowSum A) (domRowSet A) i := by
  rw [← compl_nondomRowSet, subsetOffDiagRowSum_add_compl]

end SubsetOffDiagFintype

section ScaledAndSDD1Sums

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Norm R]

/-- The **subset-restricted scaled row sum**
$Q^S_i(A) = \sum_{j \in S \setminus \{i\}} \|A_{ij}\| (R_j(A) / \|A_{jj}\|)$ of `A`. -/
noncomputable def subsetScaledRowSum (A : Matrix ι ι R) (S : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ S.erase i, ‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖)

/-- Definitional expansion of `(subsetScaledRowSum Matrix)`. -/
theorem subsetScaledRowSum_def (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetScaledRowSum A) S i = ∑ j ∈ S.erase i, ‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖) := rfl

@[simp, grind =]
theorem subsetScaledRowSum_empty (A : Matrix ι ι R) (i : ι) :
    (subsetScaledRowSum A) ∅ i = 0 := by
  simp [subsetScaledRowSum_def]

@[simp, grind =]
theorem subsetScaledRowSum_singleton_self (A : Matrix ι ι R) (i : ι) :
    (subsetScaledRowSum A) {i} i = 0 := by
  simp [subsetScaledRowSum_def]

/-- On a singleton `{j}` with `i ≠ j`, `(subsetScaledRowSum A) {j} i` evaluates to the single scaled
off-diagonal term `‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖)`. -/
theorem subsetScaledRowSum_singleton_of_ne (A : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    (subsetScaledRowSum A) {j} i = ‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖) := by
  have her : ({j} : Finset ι).erase i = {j} :=
    Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hij)
  rw [subsetScaledRowSum_def, her, Finset.sum_singleton]

@[simp, grind =]
theorem subsetScaledRowSum_erase_self (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetScaledRowSum A) (S.erase i) i = (subsetScaledRowSum A) S i := by
  simp [subsetScaledRowSum_def]

@[simp, grind =]
theorem subsetScaledRowSum_insert_self (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetScaledRowSum A) (insert i S) i = (subsetScaledRowSum A) S i := by
  rw [subsetScaledRowSum_def, subsetScaledRowSum_def, Finset.erase_insert_eq_erase]

/-- Additivity of `(subsetScaledRowSum Matrix)` across disjoint index subsets. -/
theorem subsetScaledRowSum_union_disjoint (A : Matrix ι ι R) {S T : Finset ι}
    (hST : Disjoint S T) (i : ι) :
    (subsetScaledRowSum A) (S ∪ T) i = (subsetScaledRowSum A) S i + (subsetScaledRowSum A) T i := by
  rw [subsetScaledRowSum_def, subsetScaledRowSum_def, subsetScaledRowSum_def,
    Finset.erase_union_distrib,
    Finset.sum_union (hST.mono (Finset.erase_subset i S) (Finset.erase_subset i T))]

/-- Peña's **$\mathrm{SDD}_1$ modified row sum**
$P_i(A) = R^{N_1(A)}_i(A) + Q^{N_2(A)}_i(A)$ of a finite square matrix `A`. -/
noncomputable def sdd1RowSum (A : Matrix ι ι R) (i : ι) : ℝ :=
  (subsetOffDiagRowSum A) (nondomRowSet A) i + (subsetScaledRowSum A) (domRowSet A) i

/-- Definitional expansion of `(sdd1RowSum Matrix)`. -/
theorem sdd1RowSum_def (A : Matrix ι ι R) (i : ι) :
    (sdd1RowSum A) i =
      (subsetOffDiagRowSum A) (nondomRowSet A) i + (subsetScaledRowSum A) (domRowSet A) i := rfl

/-- The **$D_1$-diagonally dominant degree** (margin) $\delta_i(A) = \|A_{ii}\| - P_i(A)$ of row
`i` of `A`. -/
noncomputable def sdd1DomMargin (A : Matrix ι ι R) (i : ι) : ℝ :=
  ‖A i i‖ - (sdd1RowSum A) i

/-- Definitional expansion of `(sdd1DomMargin Matrix)`. -/
theorem sdd1DomMargin_def (A : Matrix ι ι R) (i : ι) :
    (sdd1DomMargin A) i = ‖A i i‖ - (sdd1RowSum A) i := rfl

end ScaledAndSDD1Sums

section SeminormedMono

variable {ι R : Type*} [DecidableEq ι] [SeminormedAddCommGroup R]

/-- Subset-restricted off-diagonal row sums are nonnegative. -/
theorem subsetOffDiagRowSum_nonneg (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    0 ≤ (subsetOffDiagRowSum A) S i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Monotonicity of `(subsetOffDiagRowSum Matrix)` with respect to subset inclusion. -/
theorem subsetOffDiagRowSum_mono (A : Matrix ι ι R) {S T : Finset ι} (hST : S ⊆ T) (i : ι) :
    (subsetOffDiagRowSum A) S i ≤ (subsetOffDiagRowSum A) T i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hST) fun _ _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem subsetOffDiagRowSum_comparisonMatrix (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum A.comparisonMatrix) S i = (subsetOffDiagRowSum A) S i := by
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]

@[simp, grind =]
theorem subsetOffDiagRowSum_neg (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum (-A)) S i = (subsetOffDiagRowSum A) S i := by
  simp [subsetOffDiagRowSum_def]

end SeminormedMono

section SeminormedFintype

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup R]

/-- Every subset-restricted off-diagonal row sum is bounded above by the full off-diagonal row
sum. -/
theorem subsetOffDiagRowSum_le_offDiagRowSum (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum A) S i ≤ A.offDiagRowSum i := by
  rw [← subsetOffDiagRowSum_univ]
  exact subsetOffDiagRowSum_mono A (Finset.subset_univ S) i

/-- Every principal block `submatrixBlock A α α` indexed by a subset `α ⊆ (domRowSet A)` is strictly
row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_submatrixBlock_of_subset_domRowSet {A : Matrix ι ι R}
    {α : Finset ι} (hα : α ⊆ (domRowSet A)) :
    (submatrixBlock A α α).IsStrictlyRowDiagDominant := fun u ↦ by
  rw [offDiagRowSum_submatrixBlock, submatrixBlock_apply]
  exact (subsetOffDiagRowSum_le_offDiagRowSum A α u.1).trans_lt (mem_domRowSet.mp (hα u.2))

/-- Every principal block `submatrixBlock A α α` indexed by a subset `α ⊆ (domRowSet A)` is an
H-matrix. -/
theorem isHMatrix_submatrixBlock_of_subset_domRowSet {A : Matrix ι ι R} {α : Finset ι}
    (hα : α ⊆ (domRowSet A)) : (submatrixBlock A α α).IsHMatrix :=
  (isStrictlyRowDiagDominant_submatrixBlock_of_subset_domRowSet hα).isHMatrix

/-- Subset-restricted scaled row sums are nonnegative. -/
theorem subsetScaledRowSum_nonneg (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    0 ≤ (subsetScaledRowSum A) S i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (offDiagRowSum_div_norm_diag_nonneg A j)

/-- Monotonicity of `(subsetScaledRowSum Matrix)` with respect to subset inclusion. -/
theorem subsetScaledRowSum_mono (A : Matrix ι ι R) {S T : Finset ι} (hST : S ⊆ T) (i : ι) :
    (subsetScaledRowSum A) S i ≤ (subsetScaledRowSum A) T i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hST) fun j _ _ ↦
    mul_nonneg (norm_nonneg _) (offDiagRowSum_div_norm_diag_nonneg A j)

/-- On any subset `S ⊆ domRowSet A`, `subsetScaledRowSum A S i` does not exceed the
unscaled sum `(subsetOffDiagRowSum A) S i`. -/
theorem subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet {A : Matrix ι ι R}
    {S : Finset ι} (hS : S ⊆ (domRowSet A)) (i : ι) :
    (subsetScaledRowSum A) S i ≤ (subsetOffDiagRowSum A) S i := by
  rw [subsetScaledRowSum_def, subsetOffDiagRowSum_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_dom : j ∈ (domRowSet A) := hS (Finset.mem_of_mem_erase hj)
  exact mul_le_of_le_one_right (norm_nonneg _)
    (offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet hj_dom).le

@[simp, grind =]
theorem subsetScaledRowSum_comparisonMatrix (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetScaledRowSum A.comparisonMatrix) S i = (subsetScaledRowSum A) S i := by
  rw [subsetScaledRowSum_def, subsetScaledRowSum_def]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp [(Finset.mem_erase.mp hj).1.symm, offDiagRowSum_comparisonMatrix]

@[simp, grind =]
theorem subsetScaledRowSum_neg (A : Matrix ι ι R) (S : Finset ι) (i : ι) :
    (subsetScaledRowSum (-A)) S i = (subsetScaledRowSum A) S i := by
  rw [← subsetScaledRowSum_comparisonMatrix (-A), comparisonMatrix_neg,
    subsetScaledRowSum_comparisonMatrix]

/-- Peña's modified row sum `(sdd1RowSum A) i` is always nonnegative. -/
theorem sdd1RowSum_nonneg (A : Matrix ι ι R) (i : ι) : 0 ≤ (sdd1RowSum A) i :=
  add_nonneg (subsetOffDiagRowSum_nonneg A _ i) (subsetScaledRowSum_nonneg A _ i)

/-- For every subset `S ⊆ domRowSet A`, Peña's modified row sum `sdd1RowSum A i` is bounded above
by `(subsetOffDiagRowSum A) Sᶜ i + (subsetScaledRowSum A) S i`. -/
theorem sdd1RowSum_le_of_subset_domRowSet {A : Matrix ι ι R} {S : Finset ι}
    (hS : S ⊆ (domRowSet A)) (i : ι) :
    (sdd1RowSum A) i ≤ (subsetOffDiagRowSum A) Sᶜ i + (subsetScaledRowSum A) S i := by
  have hdom_split : ((domRowSet A) \ S) ∪ S = (domRowSet A) := Finset.sdiff_union_of_subset hS
  have hcompl_eq : Sᶜ = (nondomRowSet A) ∪ ((domRowSet A) \ S) := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hjS
      by_cases hj : j ∈ (domRowSet A)
      · exact Or.inr ⟨hj, hjS⟩
      · exact Or.inl (notMem_domRowSet_iff.mp hj)
    · rintro (hj₁ | ⟨_, hjS⟩)
      · exact fun hj ↦ Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hj₁ (hS hj)
      · exact hjS
  have hdisj₁ : Disjoint (nondomRowSet A) ((domRowSet A) \ S) :=
    (disjoint_nondomRowSet_domRowSet A).mono_right Finset.sdiff_subset
  have hdisj₂ : Disjoint ((domRowSet A) \ S) S := Finset.sdiff_disjoint
  have hle : (subsetScaledRowSum A) ((domRowSet A) \ S) i ≤
      (subsetOffDiagRowSum A) ((domRowSet A) \ S) i :=
    subsetScaledRowSum_le_subsetOffDiagRowSum_of_subset_domRowSet Finset.sdiff_subset i
  rw [sdd1RowSum_def, ← hdom_split, subsetScaledRowSum_union_disjoint A hdisj₂ i, hcompl_eq,
    subsetOffDiagRowSum_union_disjoint A hdisj₁ i]
  linarith

/-- Peña's modified row sum never exceeds the unscaled off-diagonal row sum:
`(sdd1RowSum A) i ≤ A.offDiagRowSum i`. -/
theorem sdd1RowSum_le_offDiagRowSum (A : Matrix ι ι R) (i : ι) :
    (sdd1RowSum A) i ≤ A.offDiagRowSum i := by
  simpa using sdd1RowSum_le_of_subset_domRowSet (Finset.empty_subset (domRowSet A)) i

/-- Every standard row dominance margin is bounded above by the $D_1$-dominance margin. -/
theorem rowDomMargin_le_sdd1DomMargin (A : Matrix ι ι R) (i : ι) :
    A.rowDomMargin i ≤ (sdd1DomMargin A) i := by
  rw [rowDomMargin_def, sdd1DomMargin_def]
  linarith [sdd1RowSum_le_offDiagRowSum A i]

/-- On a non-diagonally dominant row `i ∈ (nondomRowSet A)`, the $D_1$-dominance margin
`(sdd1DomMargin A) i` is bounded above by `(subsetOffDiagRowSum A) (domRowSet A) i`. -/
theorem sdd1DomMargin_le_subsetOffDiagRowSum_domRowSet {A : Matrix ι ι R} {i : ι}
    (hi : i ∈ (nondomRowSet A)) :
    (sdd1DomMargin A) i ≤ (subsetOffDiagRowSum A) (domRowSet A) i := by
  have hle : ‖A i i‖ ≤
      (subsetOffDiagRowSum A) (nondomRowSet A) i + (subsetOffDiagRowSum A) (domRowSet A) i :=
    (mem_nondomRowSet.mp hi).trans_eq (offDiagRowSum_eq_subsetOffDiagRowSum_nondom_add_dom A i)
  have hnn : 0 ≤ (subsetScaledRowSum A) (domRowSet A) i := subsetScaledRowSum_nonneg A _ i
  rw [sdd1DomMargin_def, sdd1RowSum_def]
  linarith

@[simp, grind =]
theorem sdd1RowSum_comparisonMatrix (A : Matrix ι ι R) (i : ι) :
    (sdd1RowSum A.comparisonMatrix) i = (sdd1RowSum A) i := by
  simp [sdd1RowSum_def]

@[simp, grind =]
theorem sdd1DomMargin_comparisonMatrix (A : Matrix ι ι R) (i : ι) :
    (sdd1DomMargin A.comparisonMatrix) i = (sdd1DomMargin A) i := by
  simp [sdd1DomMargin_def]

@[simp, grind =]
theorem sdd1RowSum_neg (A : Matrix ι ι R) (i : ι) : (sdd1RowSum (-A)) i = (sdd1RowSum A) i := by
  simp [sdd1RowSum_def]

@[simp, grind =]
theorem sdd1DomMargin_neg (A : Matrix ι ι R) (i : ι) :
    (sdd1DomMargin (-A)) i = (sdd1DomMargin A) i := by
  simp [sdd1DomMargin_def]

end SeminormedFintype

section ReindexSums

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Norm R]

/-- Reindexing `A` along `e : κ ≃ ι` transports `(subsetOffDiagRowSum Matrix)` via `S.map`. -/
theorem subsetOffDiagRowSum_submatrix_equiv (A : Matrix ι ι R) (e : κ ≃ ι) (S : Finset κ)
    (i : κ) :
    (subsetOffDiagRowSum (A.submatrix e e)) S i =
      (subsetOffDiagRowSum A) (S.map e.toEmbedding) (e i) := by
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def]
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ fun _ _ ↦ rfl
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji, hjS⟩
    exact Finset.mem_erase.mpr ⟨e.injective.ne hji, Finset.mem_map_of_mem e.toEmbedding hjS⟩
  · intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hbe, hbmap⟩
    rcases Finset.mem_map.mp hbmap with ⟨j, hjS, rfl⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hbe (congrArg e h), hjS⟩, rfl⟩

/-- Reindexing `A` along `e : κ ≃ ι` transports `(subsetScaledRowSum Matrix)` via `S.map`. -/
theorem subsetScaledRowSum_submatrix_equiv [Fintype ι] [Fintype κ] (A : Matrix ι ι R) (e : κ ≃ ι)
    (S : Finset κ) (i : κ) :
    (subsetScaledRowSum (A.submatrix e e)) S i =
      (subsetScaledRowSum A) (S.map e.toEmbedding) (e i) := by
  rw [subsetScaledRowSum_def, subsetScaledRowSum_def]
  refine Finset.sum_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ fun j _ ↦ ?_
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji, hjS⟩
    exact Finset.mem_erase.mpr ⟨e.injective.ne hji, Finset.mem_map_of_mem e.toEmbedding hjS⟩
  · intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hbe, hbmap⟩
    rcases Finset.mem_map.mp hbmap with ⟨j, hjS, rfl⟩
    exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hbe (congrArg e h), hjS⟩, rfl⟩
  · simp

@[simp, grind =]
theorem sdd1RowSum_submatrix_equiv [Fintype ι] [Fintype κ] (A : Matrix ι ι R) (e : κ ≃ ι)
    (i : κ) : (sdd1RowSum (A.submatrix e e)) i = (sdd1RowSum A) (e i) := by
  have hmap₁ : ((nondomRowSet (A.submatrix e e))).map e.toEmbedding = (nondomRowSet A) := by
    ext b
    simp [nondomRowSet_submatrix_equiv, Finset.mem_map_equiv]
  have hmap₂ : ((domRowSet (A.submatrix e e))).map e.toEmbedding = (domRowSet A) := by
    ext b
    simp [domRowSet_submatrix_equiv, Finset.mem_map_equiv]
  rw [sdd1RowSum_def, subsetOffDiagRowSum_submatrix_equiv, subsetScaledRowSum_submatrix_equiv,
    hmap₁, hmap₂, sdd1RowSum_def]

@[simp, grind =]
theorem sdd1DomMargin_submatrix_equiv [Fintype ι] [Fintype κ] (A : Matrix ι ι R) (e : κ ≃ ι)
    (i : κ) : (sdd1DomMargin (A.submatrix e e)) i = (sdd1DomMargin A) (e i) := by
  simp [sdd1DomMargin_def]

end ReindexSums

section DiagonalMulSums

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedField K]

@[simp, grind =]
theorem subsetOffDiagRowSum_diagonal_mul (d : ι → K) (A : Matrix ι ι K) (S : Finset ι) (i : ι) :
    (subsetOffDiagRowSum (diagonal d * A)) S i = ‖d i‖ * (subsetOffDiagRowSum A) S i := by
  rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Left multiplication by a nonsingular diagonal matrix scales `(subsetScaledRowSum Matrix)` at row
`i` by `‖d i‖`. -/
theorem subsetScaledRowSum_diagonal_mul {d : ι → K} (hd : ∀ i, d i ≠ 0)
    (A : Matrix ι ι K) (S : Finset ι) (i : ι) :
    (subsetScaledRowSum (diagonal d * A)) S i = ‖d i‖ * (subsetScaledRowSum A) S i := by
  rw [subsetScaledRowSum_def, subsetScaledRowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdj : ‖d j‖ ≠ 0 := norm_ne_zero_iff.mpr (hd j)
  simp only [Matrix.diagonal_mul, norm_mul, offDiagRowSum_diagonal_mul]
  rw [mul_div_mul_left _ _ hdj, mul_assoc]

/-- Left multiplication by a nonsingular diagonal matrix scales `(sdd1RowSum Matrix)` at row `i` by
`‖d i‖`. -/
theorem sdd1RowSum_diagonal_mul {d : ι → K} (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι K)
    (i : ι) : (sdd1RowSum (diagonal d * A)) i = ‖d i‖ * (sdd1RowSum A) i := by
  rw [sdd1RowSum_def, nondomRowSet_diagonal_mul hd, domRowSet_diagonal_mul hd,
    subsetOffDiagRowSum_diagonal_mul, subsetScaledRowSum_diagonal_mul hd, ← mul_add,
    sdd1RowSum_def]

/-- Left multiplication by a nonsingular diagonal matrix scales `(sdd1DomMargin Matrix)` at row `i`
by `‖d i‖`. -/
theorem sdd1DomMargin_diagonal_mul {d : ι → K} (hd : ∀ i, d i ≠ 0) (A : Matrix ι ι K)
    (i : ι) : (sdd1DomMargin (diagonal d * A)) i = ‖d i‖ * (sdd1DomMargin A) i := by
  rw [sdd1DomMargin_def, sdd1RowSum_diagonal_mul hd, Matrix.diagonal_mul, norm_mul, ← mul_sub,
    sdd1DomMargin_def]

end DiagonalMulSums

end SubsetRowSums

/-! ### 4. $\mathrm{SDD}_1$ matrices and Peña's inclusion hierarchy -/

section SDD1

section Defs

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Norm R]

/-- A finite square matrix `A : Matrix ι ι R` is an **$\mathrm{SDD}_1$ matrix** (in the sense of
Peña) if every row satisfies `(sdd1RowSum A) i < ‖A i i‖`. -/
def IsSDD1 (A : Matrix ι ι R) : Prop := ∀ i, (sdd1RowSum A) i < ‖A i i‖

/-- Definitional expansion of `IsSDD1`. -/
theorem isSDD1_def (A : Matrix ι ι R) : (IsSDD1 A) ↔ ∀ i, (sdd1RowSum A) i < ‖A i i‖ := Iff.rfl

@[grind =]
theorem isSDD1_iff {A : Matrix ι ι R} : (IsSDD1 A) ↔ ∀ i, (sdd1RowSum A) i < ‖A i i‖ := Iff.rfl

/-- `A` is an $\mathrm{SDD}_1$ matrix if and only if all of its $D_1$-diagonally dominant degrees
`(sdd1DomMargin A) i` are strictly positive. -/
theorem isSDD1_iff_sdd1DomMargin_pos {A : Matrix ι ι R} :
    (IsSDD1 A) ↔ ∀ i, 0 < (sdd1DomMargin A) i := by
  simp [isSDD1_iff, sdd1DomMargin_def, sub_pos]

end Defs

section Reindex

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Norm R]

/-- Principal reindexing along `e : κ ≃ ι` preserves `IsSDD1`. -/
theorem isSDD1_submatrix_equiv {A : Matrix ι ι R} (hA : (IsSDD1 A)) (e : κ ≃ ι) :
    (IsSDD1 (A.submatrix e e)) := fun i ↦ by
  simpa using hA (e i)

/-- Principal reindexing along `e : κ ≃ ι` preserves and reflects `IsSDD1`. -/
theorem isSDD1_submatrix_equiv_iff {A : Matrix ι ι R} (e : κ ≃ ι) :
    (IsSDD1 (A.submatrix e e)) ↔ (IsSDD1 A) :=
  ⟨fun h ↦ by simpa using isSDD1_submatrix_equiv h e.symm, fun h ↦ isSDD1_submatrix_equiv h e⟩

end Reindex

section SeminormedAddCommGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup R]

/-- `A.comparisonMatrix` is $\mathrm{SDD}_1$ if and only if `A` is $\mathrm{SDD}_1$. -/
theorem isSDD1_comparisonMatrix_iff {A : Matrix ι ι R} :
    (IsSDD1 A.comparisonMatrix) ↔ (IsSDD1 A) := by
  simp [isSDD1_iff]

/-- Negation preserves `IsSDD1`. -/
theorem isSDD1_neg {A : Matrix ι ι R} (hA : (IsSDD1 A)) : (IsSDD1 (-A)) := by
  simpa [isSDD1_iff] using hA

/-- Negation preserves and reflects `IsSDD1`. -/
theorem isSDD1_neg_iff {A : Matrix ι ι R} : (IsSDD1 (-A)) ↔ (IsSDD1 A) :=
  ⟨fun h ↦ by simpa using isSDD1_neg h, isSDD1_neg⟩

/-- Every diagonal entry of an $\mathrm{SDD}_1$ matrix has strictly positive seminorm. -/
theorem norm_diag_pos_of_isSDD1 {A : Matrix ι ι R} (hA : (IsSDD1 A)) (i : ι) : 0 < ‖A i i‖ :=
  (sdd1RowSum_nonneg A i).trans_lt (hA i)

/-- Every diagonal entry of an $\mathrm{SDD}_1$ matrix is nonzero. -/
theorem diag_ne_zero_of_isSDD1 {A : Matrix ι ι R} (hA : (IsSDD1 A)) (i : ι) : A i i ≠ 0 := by
  intro h0
  have hpos := norm_diag_pos_of_isSDD1 hA i
  rw [h0, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Every $D_1$-dominance margin of an $\mathrm{SDD}_1$ matrix is strictly positive. -/
theorem sdd1DomMargin_pos_of_isSDD1 {A : Matrix ι ι R} (hA : (IsSDD1 A)) (i : ι) :
    0 < (sdd1DomMargin A) i :=
  isSDD1_iff_sdd1DomMargin_pos.mp hA i

/-- For every row `i` of an $\mathrm{SDD}_1$ matrix, `(sdd1RowSum A) i / ‖A i i‖ < 1`. -/
theorem sdd1RowSum_div_norm_diag_lt_one_of_isSDD1 {A : Matrix ι ι R} (hA : (IsSDD1 A)) (i : ι) :
    (sdd1RowSum A) i / ‖A i i‖ < 1 :=
  (div_lt_one (norm_diag_pos_of_isSDD1 hA i)).mpr (hA i)

/-- In an $\mathrm{SDD}_1$ matrix, every non-diagonally dominant row `i ∈ (nondomRowSet A)` has
strictly positive off-diagonal row sum `0 < (subsetOffDiagRowSum A) (domRowSet A) i` into
`(domRowSet A)`. -/
theorem subsetOffDiagRowSum_domRowSet_pos_of_isSDD1_of_mem_nondomRowSet {A : Matrix ι ι R}
    (hA : (IsSDD1 A)) {i : ι} (hi : i ∈ (nondomRowSet A)) :
    0 < (subsetOffDiagRowSum A) (domRowSet A) i :=
  (sdd1DomMargin_pos_of_isSDD1 hA i).trans_le (sdd1DomMargin_le_subsetOffDiagRowSum_domRowSet hi)

/-- For every row `i ∈ (nondomRowSet A)` of an $\mathrm{SDD}_1$ matrix, the normalized margin ratio
`(sdd1DomMargin A) i / (subsetOffDiagRowSum A) (domRowSet A) i` is strictly positive. -/
theorem sdd1DomMargin_div_subsetOffDiagRowSum_domRowSet_pos_of_isSDD1 {A : Matrix ι ι R}
    (hA : (IsSDD1 A)) {i : ι} (hi : i ∈ (nondomRowSet A)) :
    0 < (sdd1DomMargin A) i / (subsetOffDiagRowSum A) (domRowSet A) i :=
  div_pos (sdd1DomMargin_pos_of_isSDD1 hA i)
    (subsetOffDiagRowSum_domRowSet_pos_of_isSDD1_of_mem_nondomRowSet hA hi)

/-- For every row `i ∈ (nondomRowSet A)` of an $\mathrm{SDD}_1$ matrix, the normalized margin ratio
`(sdd1DomMargin A) i / (subsetOffDiagRowSum A) (domRowSet A) i` does not exceed `1`. -/
theorem sdd1DomMargin_div_subsetOffDiagRowSum_domRowSet_le_one_of_isSDD1 {A : Matrix ι ι R}
    (hA : (IsSDD1 A)) {i : ι} (hi : i ∈ (nondomRowSet A)) :
    (sdd1DomMargin A) i / (subsetOffDiagRowSum A) (domRowSet A) i ≤ 1 :=
  (div_le_one (subsetOffDiagRowSum_domRowSet_pos_of_isSDD1_of_mem_nondomRowSet hA hi)).mpr
    (sdd1DomMargin_le_subsetOffDiagRowSum_domRowSet hi)

/-- Every $\mathrm{SDD}_1$ matrix on a nonempty finite index type has at least one strictly
diagonally dominant row (`(domRowSet A).Nonempty`). -/
theorem domRowSet_nonempty_of_isSDD1 [Nonempty ι] {A : Matrix ι ι R} (hA : (IsSDD1 A)) :
    (domRowSet A).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  by_cases hi₀ : i₀ ∈ (domRowSet A)
  · exact ⟨i₀, hi₀⟩
  · have hpos := subsetOffDiagRowSum_domRowSet_pos_of_isSDD1_of_mem_nondomRowSet hA
      (notMem_domRowSet_iff.mp hi₀)
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, subsetOffDiagRowSum_empty] at hpos
    exact lt_irrefl 0 hpos

/-- Every strictly row diagonally dominant matrix is an $\mathrm{SDD}_1$ matrix. -/
theorem isSDD1_of_isStrictlyRowDiagDominant {A : Matrix ι ι R}
    (hA : A.IsStrictlyRowDiagDominant) : (IsSDD1 A) := fun i ↦
  (sdd1RowSum_le_offDiagRowSum A i).trans_lt (hA i)

private lemma comparisonMatrix_mulVec_apply (A : Matrix ι ι R) (w : ι → ℝ) (i : ι) :
    (A.comparisonMatrix *ᵥ w) i =
      ‖A i i‖ * w i - ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ A.comparisonMatrix i j * w j) (Finset.mem_univ i)).symm
  have herase : (∑ j ∈ Finset.univ.erase i, A.comparisonMatrix i j * w j) =
      -∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [comparisonMatrix_apply_ne A (Finset.mem_erase.mp hj).1.symm, neg_mul]
  change ∑ j, A.comparisonMatrix i j * w j = _
  rw [hsplit, comparisonMatrix_apply_self, herase, sub_eq_add_neg]

/-- **Peña's inclusion theorem ($\mathrm{SDD}_1 \subseteq H$)**: every $\mathrm{SDD}_1$ matrix is
an H-matrix. -/
theorem isHMatrix_of_isSDD1 {A : Matrix ι ι R} (hA : (IsSDD1 A)) : A.IsHMatrix := by
  rcases (nondomRowSet A).eq_empty_or_nonempty with hemp | hne
  · exact (isStrictlyRowDiagDominant_iff_nondomRowSet_eq_empty.mpr hemp).isHMatrix
  · have ⟨i₀, _⟩ := hne
    have : Nonempty ι := ⟨i₀⟩
    have hdom_ne : (domRowSet A).Nonempty := domRowSet_nonempty_of_isSDD1 hA
    let ε₁ : ℝ := (nondomRowSet A).inf' hne fun i ↦
      (sdd1DomMargin A) i / (subsetOffDiagRowSum A) (domRowSet A) i
    let ε₂ : ℝ := (domRowSet A).inf' hdom_ne fun j ↦ 1 - A.offDiagRowSum j / ‖A j j‖
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hne).mpr fun i hi ↦
      sdd1DomMargin_div_subsetOffDiagRowSum_domRowSet_pos_of_isSDD1 hA hi
    have hε₂_pos : 0 < ε₂ := (Finset.lt_inf'_iff hdom_ne).mpr fun j hj ↦
      sub_pos.mpr (offDiagRowSum_div_norm_diag_lt_one_of_mem_domRowSet hj)
    let ε : ℝ := min ε₁ ε₂ / 2
    have hε_pos : 0 < ε := half_pos (lt_min hε₁_pos hε₂_pos)
    have hε_lt₁ : ε < ε₁ := (half_lt_self (lt_min hε₁_pos hε₂_pos)).trans_le (min_le_left _ _)
    have hε_lt₂ : ε < ε₂ := (half_lt_self (lt_min hε₁_pos hε₂_pos)).trans_le (min_le_right _ _)
    let w : ι → ℝ := fun j ↦ if j ∈ (domRowSet A) then A.offDiagRowSum j / ‖A j j‖ + ε else 1
    have hw_pos : ∀ j, 0 < w j := fun j ↦ by
      by_cases hj : j ∈ (domRowSet A)
      · simp only [w, hj, ↓reduceIte]
        exact add_pos_of_nonneg_of_pos (offDiagRowSum_div_norm_diag_nonneg A j) hε_pos
      · simp only [w, hj, ↓reduceIte]
        exact zero_lt_one
    have hw_le_one : ∀ j, w j ≤ 1 := fun j ↦ by
      by_cases hj : j ∈ (domRowSet A)
      · simp only [w, hj, ↓reduceIte]
        have hlt := hε_lt₂.trans_le (Finset.inf'_le _ hj)
        linarith
      · simp only [w, hj, ↓reduceIte]
        exact le_rfl
    refine (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A).mpr ⟨w, hw_pos, fun i ↦ ?_⟩
    rw [comparisonMatrix_mulVec_apply]
    by_cases hi : i ∈ (domRowSet A)
    · have hwi : w i = A.offDiagRowSum i / ‖A i i‖ + ε := by simp only [w, hi, ↓reduceIte]
      have hdiag_pos : 0 < ‖A i i‖ := norm_diag_pos_of_mem_domRowSet hi
      have hdiag_mul : ‖A i i‖ * w i = A.offDiagRowSum i + ‖A i i‖ * ε := by
        rw [hwi, mul_add, mul_div_cancel₀ _ hdiag_pos.ne']
      have hsum_le : (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) ≤ A.offDiagRowSum i := by
        rw [offDiagRowSum_def]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (norm_nonneg _) (hw_le_one j)
      linarith [mul_pos hdiag_pos hε_pos]
    · have hi₁ : i ∈ (nondomRowSet A) := notMem_domRowSet_iff.mp hi
      have hwi : w i = 1 := by simp only [w, hi, ↓reduceIte]
      have huniv : Finset.univ.erase i = (nondomRowSet A).erase i ∪ (domRowSet A).erase i := by
        rw [← Finset.erase_union_distrib, nondomRowSet_union_domRowSet]
      have hdisj : Disjoint ((nondomRowSet A).erase i) ((domRowSet A).erase i) :=
        (disjoint_nondomRowSet_domRowSet A).mono
          (Finset.erase_subset i _) (Finset.erase_subset i _)
      have hsum₁ : (∑ j ∈ (nondomRowSet A).erase i, ‖A i j‖ * w j) =
          (subsetOffDiagRowSum A) (nondomRowSet A) i := by
        rw [subsetOffDiagRowSum_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_not : j ∉ (domRowSet A) :=
          Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) (Finset.mem_of_mem_erase hj)
        simp only [w, hj_not, ↓reduceIte, mul_one]
      have hsum₂ : (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * w j) =
          (subsetScaledRowSum A) (domRowSet A) i + (subsetOffDiagRowSum A) (domRowSet A) i * ε := by
        have hcongr : (∑ j ∈ (domRowSet A).erase i, ‖A i j‖ * w j) =
            ∑ j ∈ (domRowSet A).erase i,
              (‖A i j‖ * (A.offDiagRowSum j / ‖A j j‖) + ‖A i j‖ * ε) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp only [w, Finset.mem_of_mem_erase hj, ↓reduceIte, mul_add]
        rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, subsetScaledRowSum_def,
          subsetOffDiagRowSum_def]
      have hr_pos : 0 < (subsetOffDiagRowSum A) (domRowSet A) i :=
        subsetOffDiagRowSum_domRowSet_pos_of_isSDD1_of_mem_nondomRowSet hA hi₁
      have hε_bound : (subsetOffDiagRowSum A) (domRowSet A) i * ε < (sdd1DomMargin A) i := by
        have hlt : ε < (sdd1DomMargin A) i / (subsetOffDiagRowSum A) (domRowSet A) i :=
          hε_lt₁.trans_le (Finset.inf'_le _ hi₁)
        rwa [lt_div_iff₀ hr_pos, mul_comm] at hlt
      rw [hwi, mul_one, huniv, Finset.sum_union hdisj, hsum₁, hsum₂]
      have hdef := sdd1DomMargin_def A i
      have hpdef := sdd1RowSum_def A i
      linarith

/-- Set-inclusion form of `Matrix.IsStrictlyRowDiagDominant.isSDD1`. -/
theorem subset_sdd_sdd1 :
    {A : Matrix ι ι R | A.IsStrictlyRowDiagDominant} ⊆ {A : Matrix ι ι R | (IsSDD1 A)} :=
  fun _ hA ↦ isSDD1_of_isStrictlyRowDiagDominant hA

/-- Set-inclusion form of `(IsSDD1 Matrix).isHMatrix`. -/
theorem subset_sdd1_hMatrix :
    {A : Matrix ι ι R | (IsSDD1 A)} ⊆ {A : Matrix ι ι R | A.IsHMatrix} :=
  fun _ hA ↦ isHMatrix_of_isSDD1 hA

/-- On any finite index type of cardinality at most `2`, `IsSDD1` and `Matrix.IsHMatrix`
coincide. -/
theorem isSDD1_iff_isHMatrix_of_card_le_two (hcard : Fintype.card ι ≤ 2) {A : Matrix ι ι R} :
    (IsSDD1 A) ↔ A.IsHMatrix := by
  refine ⟨isHMatrix_of_isSDD1, fun hA i ↦ ?_⟩
  by_cases hi : i ∈ (domRowSet A)
  · exact (sdd1RowSum_le_offDiagRowSum A i).trans_lt (mem_domRowSet.mp hi)
  · obtain ⟨d, hd, hMd⟩ := (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A).mp hA
    have herase_le : (Finset.univ.erase i).card ≤ 1 := by
      have hc := Finset.card_erase_of_mem (Finset.mem_univ i)
      rw [Finset.card_univ] at hc
      omega
    rcases Nat.eq_zero_or_pos (Finset.univ.erase i).card with hc0 | hcpos
    · have hR0 : A.offDiagRowSum i = 0 := by
        rw [offDiagRowSum_def, Finset.card_eq_zero.mp hc0, Finset.sum_empty]
      have hlt : A.offDiagRowSum i < ‖A i i‖ := hR0.trans_lt (hA.norm_diag_pos i)
      exact absurd (mem_domRowSet.mpr hlt) hi
    · have hc1 : (Finset.univ.erase i).card = 1 := by omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hc1
      have hji : j ≠ i :=
        (Finset.mem_erase.mp (hj_eq ▸ Finset.mem_singleton_self j)).1
      have hj_erase : Finset.univ.erase j = {i} := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        constructor
        · intro hkj
          by_contra hki
          have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
          rw [hj_eq, Finset.mem_singleton] at hk_mem
          exact hkj hk_mem
        · rintro rfl
          exact hji.symm
      have hRi : A.offDiagRowSum i = ‖A i j‖ := by
        rw [offDiagRowSum_def, hj_eq, Finset.sum_singleton]
      have hRj : A.offDiagRowSum j = ‖A j i‖ := by
        rw [offDiagRowSum_def, hj_erase, Finset.sum_singleton]
      have hMi : ‖A i j‖ * d j < ‖A i i‖ * d i := by
        have h := hMd i
        rw [comparisonMatrix_mulVec_apply, hj_eq, Finset.sum_singleton] at h
        linarith
      have hMj : ‖A j i‖ * d i < ‖A j j‖ * d j := by
        have h := hMd j
        rw [comparisonMatrix_mulVec_apply, hj_erase, Finset.sum_singleton] at h
        linarith
      have hAii_le : ‖A i i‖ ≤ ‖A i j‖ := hRi ▸ mem_nondomRowSet.mp (notMem_domRowSet_iff.mp hi)
      have hAij_pos : 0 < ‖A i j‖ := (hA.norm_diag_pos i).trans_le hAii_le
      have hdj_lt_di : d j < d i := by
        have hmul : ‖A i j‖ * d j < ‖A i j‖ * d i :=
          hMi.trans_le (mul_le_mul_of_nonneg_right hAii_le (hd i).le)
        exact lt_of_mul_lt_mul_left hmul hAij_pos.le
      have hj_dom : j ∈ (domRowSet A) := by
        rw [mem_domRowSet, hRj]
        have hmul : ‖A j i‖ * d i < ‖A j j‖ * d i :=
          hMj.trans (mul_lt_mul_of_pos_left hdj_lt_di (hA.norm_diag_pos j))
        exact lt_of_mul_lt_mul_right hmul (hd i).le
      have hnondom_erase : (nondomRowSet A).erase i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hki, hk₁⟩
        have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        rw [hj_eq, Finset.mem_singleton] at hk_mem
        subst hk_mem
        exact Finset.disjoint_left.mp (disjoint_nondomRowSet_domRowSet A) hk₁ hj_dom
      have hdom_erase : (domRowSet A).erase i = {j} := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hki, _⟩
          have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
          rwa [hj_eq, Finset.mem_singleton] at hk_mem
        · rintro rfl
          exact ⟨hji, hj_dom⟩
      have hPi : (sdd1RowSum A) i = ‖A i j‖ * (‖A j i‖ / ‖A j j‖) := by
        rw [sdd1RowSum_def, subsetOffDiagRowSum_def, hnondom_erase, Finset.sum_empty, zero_add,
          subsetScaledRowSum_def, hdom_erase, Finset.sum_singleton, hRj]
      have hprod_lt : ‖A i j‖ * ‖A j i‖ < ‖A i i‖ * ‖A j j‖ := by
        have h1 : ‖A i j‖ * (‖A j i‖ * d i) < ‖A i j‖ * (‖A j j‖ * d j) :=
          mul_lt_mul_of_pos_left hMj hAij_pos
        have h2 : ‖A j j‖ * (‖A i j‖ * d j) < ‖A j j‖ * (‖A i i‖ * d i) :=
          mul_lt_mul_of_pos_left hMi (hA.norm_diag_pos j)
        have hdi_pos : 0 < d i := hd i
        have hmul_di : (‖A i j‖ * ‖A j i‖) * d i < (‖A i i‖ * ‖A j j‖) * d i := by linarith
        exact lt_of_mul_lt_mul_right hmul_di hdi_pos.le
      rw [hPi, mul_div_assoc', div_lt_iff₀ (hA.norm_diag_pos j)]
      exact hprod_lt

end SeminormedAddCommGroup

section InvertibilityAndPMatrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]

/-- Every $\mathrm{SDD}_1$ matrix over a normed field acts injectively via
`Matrix.mulVec`. -/
theorem mulVec_injective_of_isSDD1 [NormedField K] {A : Matrix ι ι K} (hA : (IsSDD1 A)) :
    Function.Injective A.mulVec :=
  (isHMatrix_of_isSDD1 hA).mulVec_injective

/-- Every $\mathrm{SDD}_1$ matrix over a normed field is a unit. -/
theorem isUnit_of_isSDD1 [NormedField K] {A : Matrix ι ι K} (hA : (IsSDD1 A)) : IsUnit A :=
  (isHMatrix_of_isSDD1 hA).isUnit

/-- Every $\mathrm{SDD}_1$ matrix over a normed field has nonzero determinant. -/
theorem det_ne_zero_of_isSDD1 [NormedField K] {A : Matrix ι ι K} (hA : (IsSDD1 A)) : A.det ≠ 0 :=
  (isHMatrix_of_isSDD1 hA).det_ne_zero

/-- Left multiplication by a nonsingular diagonal matrix preserves `IsSDD1`. -/
theorem isSDD1_diagonal_mul [NormedField K] {A : Matrix ι ι K} (hA : (IsSDD1 A)) {d : ι → K}
    (hd : ∀ i, d i ≠ 0) : (IsSDD1 (diagonal d * A)) := fun i ↦ by
  rw [sdd1RowSum_diagonal_mul hd, Matrix.diagonal_mul, norm_mul]
  exact mul_lt_mul_of_pos_left (hA i) (norm_pos_iff.mpr (hd i))

/-- Left multiplication by a nonsingular diagonal matrix preserves and reflects
`IsSDD1`. -/
theorem isSDD1_diagonal_mul_iff [NormedField K] {d : ι → K} (hd : ∀ i, d i ≠ 0)
    {A : Matrix ι ι K} : (IsSDD1 (diagonal d * A)) ↔ (IsSDD1 A) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ isSDD1_diagonal_mul h hd⟩
  have hi := h i
  rw [sdd1RowSum_diagonal_mul hd, Matrix.diagonal_mul, norm_mul] at hi
  exact lt_of_mul_lt_mul_left hi (norm_nonneg (d i))

/-- Every real H-matrix with strictly positive diagonal entries is a P-matrix. -/
theorem isPMatrix_of_isHMatrix_of_diag_pos {A : Matrix ι ι ℝ} (hA : A.IsHMatrix)
    (hdiag : ∀ i, 0 < A i i) : A.IsPMatrix := by
  obtain ⟨d, hd, hdom⟩ := (isHMatrix_iff_exists_pos_mul_diagonal_isStrictlyRowDiagDominant A).mp hA
  have hdom' : (A * diagonal d).IsStrictlyRowDiagDominant := hdom
  have hdiag' : ∀ i, 0 < (A * diagonal d) i i := fun i ↦ by
    rw [Matrix.mul_diagonal]
    exact mul_pos (hdiag i) (hd i)
  exact (isPMatrix_mul_diagonal_iff hd).mp
    (isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom' hdiag')

/-- Every real $\mathrm{SDD}_1$ matrix with strictly positive diagonal entries is a P-matrix. -/
theorem isPMatrix_of_isSDD1_of_diag_pos {A : Matrix ι ι ℝ} (hA : (IsSDD1 A))
    (hdiag : ∀ i, 0 < A i i) : A.IsPMatrix :=
  isPMatrix_of_isHMatrix_of_diag_pos (isHMatrix_of_isSDD1 hA) hdiag

end InvertibilityAndPMatrix

/-! ### 5. Strictness of Peña's inclusions $\{\mathrm{SDD}\} \subsetneq \{\mathrm{SDD}_1\}
\subsetneq \{H\}$ -/

section StrictInclusions

private lemma fromBlocks_ofReal_one_props {κ τ 𝕜 : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ]
    [DecidableEq τ] [RCLike 𝕜] (B : Matrix κ κ ℝ) :
    let M : Matrix (κ ⊕ τ) (κ ⊕ τ) 𝕜 := fromBlocks (B.map (algebraMap ℝ 𝕜)) 0 0 1
    ((M.IsStrictlyRowDiagDominant ↔ B.IsStrictlyRowDiagDominant) ∧
      ((IsSDD1 M) ↔ (IsSDD1 B)) ∧
      (B.IsHMatrix → M.IsHMatrix)) := by
  intro M
  have hnorm_inl : ∀ i j : κ, ‖M (Sum.inl i) (Sum.inl j)‖ = ‖B i j‖ := fun i j ↦ by
    change ‖(algebraMap ℝ 𝕜) (B i j)‖ = ‖B i j‖
    rw [RCLike.norm_ofReal, Real.norm_eq_abs]
  have hnorm_inr_same : ∀ t : τ, ‖M (Sum.inr t) (Sum.inr t)‖ = 1 := fun t ↦ by
    change ‖(1 : Matrix τ τ 𝕜) t t‖ = 1
    simp
  have hR_inl : ∀ i : κ, M.offDiagRowSum (Sum.inl i) = B.offDiagRowSum i := fun i ↦ by
    dsimp only [M]
    rw [offDiagRowSum_fromBlocks_inl, add_eq_left.mpr (by simp), offDiagRowSum_def,
      offDiagRowSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ hnorm_inl i j
  have hR_inr : ∀ t : τ, M.offDiagRowSum (Sum.inr t) = 0 := fun t ↦ by
    dsimp only [M]
    rw [offDiagRowSum_fromBlocks_inr]
    have h0 : ((1 : Matrix τ τ 𝕜).offDiagRowSum t) = 0 := by
      rw [← diagonal_one, offDiagRowSum_diagonal]
    simp [h0]
  have hdom_inl : ∀ i : κ, Sum.inl i ∈ (domRowSet M) ↔ i ∈ (domRowSet B) := fun i ↦ by
    rw [mem_domRowSet, mem_domRowSet, hR_inl, hnorm_inl]
  have hnondom_inl : ∀ i : κ, Sum.inl i ∈ (nondomRowSet M) ↔ i ∈ (nondomRowSet B) := fun i ↦ by
    rw [mem_nondomRowSet, mem_nondomRowSet, hR_inl, hnorm_inl]
  have hdom_inr : ∀ t : τ, Sum.inr t ∈ (domRowSet M) := fun t ↦ by
    rw [mem_domRowSet, hR_inr, hnorm_inr_same]
    exact zero_lt_one
  have hnondom_inr : ∀ t : τ, Sum.inr t ∉ (nondomRowSet M) := fun t ↦
    notMem_nondomRowSet_iff.mpr (hdom_inr t)
  have hP_inl : ∀ i : κ, (sdd1RowSum M) (Sum.inl i) = (sdd1RowSum B) i := fun i ↦ by
    have hS₁ : (subsetOffDiagRowSum M) (nondomRowSet M) (Sum.inl i) =
        (subsetOffDiagRowSum B) (nondomRowSet B) i := by
      rw [subsetOffDiagRowSum_def, subsetOffDiagRowSum_def]
      refine Finset.sum_bij (fun j _ ↦ Sum.inl j) ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
          (fun j _ ↦ (hnorm_inl i j).symm) |>.symm
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hji, hjB⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hji (Sum.inl.inj h), (hnondom_inl j).mpr hjB⟩
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxi, hxM⟩
        cases x with
        | inl j => exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hxi (congrArg Sum.inl h),
            (hnondom_inl j).mp hxM⟩, rfl⟩
        | inr t => exact absurd hxM (hnondom_inr t)
    have hS₂ : (subsetScaledRowSum M) (domRowSet M) (Sum.inl i) =
        (subsetScaledRowSum B) (domRowSet B) i := by
      rw [subsetScaledRowSum_def, subsetScaledRowSum_def]
      have hsplit : (∑ x ∈ (domRowSet M).erase (Sum.inl i),
            ‖M (Sum.inl i) x‖ * (M.offDiagRowSum x / ‖M x x‖)) =
          ∑ x ∈ ((domRowSet M).erase (Sum.inl i)).filter (fun x : κ ⊕ τ ↦ x.isLeft),
            ‖M (Sum.inl i) x‖ * (M.offDiagRowSum x / ‖M x x‖) := by
        refine (Finset.sum_filter_of_ne fun x _ hne ↦ ?_).symm
        cases x with
        | inl _ => rfl
        | inr t => simp [M] at hne
      rw [hsplit]
      refine Finset.sum_bij (fun j _ ↦ Sum.inl j) ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
          (fun j _ ↦ ?_) |>.symm
      · intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hji, hjB⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ hji (Sum.inl.inj h), (hdom_inl j).mpr hjB⟩, rfl⟩
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_er, hx_left⟩
        rcases Finset.mem_erase.mp hx_er with ⟨hxi, hxM⟩
        cases x with
        | inl j => exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hxi (congrArg Sum.inl h),
            (hdom_inl j).mp hxM⟩, rfl⟩
        | inr _ => simp at hx_left
      · rw [hnorm_inl, hR_inl, hnorm_inl]
    rw [sdd1RowSum_def, hS₁, hS₂, sdd1RowSum_def]
  have hP_inr : ∀ t : τ, (sdd1RowSum M) (Sum.inr t) = 0 := fun t ↦
    le_antisymm ((sdd1RowSum_le_offDiagRowSum M (Sum.inr t)).trans_eq (hR_inr t))
      (sdd1RowSum_nonneg M (Sum.inr t))
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hM i
      have h := hM (Sum.inl i)
      rwa [hR_inl, hnorm_inl] at h
    · intro hB x
      cases x with
      | inl i => rw [hR_inl, hnorm_inl]; exact hB i
      | inr t => rw [hR_inr, hnorm_inr_same]; exact zero_lt_one
  · constructor
    · intro hM i
      have h := hM (Sum.inl i)
      rwa [hP_inl, hnorm_inl] at h
    · intro hB x
      cases x with
      | inl i => rw [hP_inl, hnorm_inl]; exact hB i
      | inr t => rw [hP_inr, hnorm_inr_same]; exact zero_lt_one
  · intro hBH
    obtain ⟨d, hd, hBd⟩ := (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos B).mp hBH
    refine (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos M).mpr
      ⟨Sum.elim d (fun _ ↦ 1), fun x ↦ by cases x with | inl i => exact hd i | inr _ => norm_num,
        fun x ↦ ?_⟩
    cases x with
    | inl i =>
      have heq : (M.comparisonMatrix *ᵥ Sum.elim d (fun _ ↦ 1)) (Sum.inl i) =
          (B.comparisonMatrix *ᵥ d) i := by
        change ∑ y : κ ⊕ τ, M.comparisonMatrix (Sum.inl i) y * Sum.elim d (fun _ ↦ 1) y =
          ∑ j : κ, B.comparisonMatrix i j * d j
        rw [Fintype.sum_sum_type]
        have hright : (∑ t : τ, M.comparisonMatrix (Sum.inl i) (Sum.inr t) * 1) = 0 :=
          Finset.sum_eq_zero fun t _ ↦ by simp [M]
        simp only [Sum.elim_inl, Sum.elim_inr, hright, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases eq_or_ne i j with rfl | hij
        · simp [hnorm_inl]
        · rw [comparisonMatrix_apply_ne _ (fun h ↦ hij (Sum.inl.inj h)),
            comparisonMatrix_apply_ne _ hij, hnorm_inl]
      rw [heq]
      exact hBd i
    | inr t =>
      change 0 < ∑ y : κ ⊕ τ, M.comparisonMatrix (Sum.inr t) y * Sum.elim d (fun _ ↦ 1) y
      rw [Fintype.sum_sum_type]
      have hleft : (∑ j : κ, M.comparisonMatrix (Sum.inr t) (Sum.inl j) * d j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [M]
      have hright : (∑ s : τ, M.comparisonMatrix (Sum.inr t) (Sum.inr s) * (1 : ℝ)) = 1 := by
        rw [Finset.sum_eq_single t (fun s _ hst ↦ ?_) (fun h ↦ absurd (Finset.mem_univ t) h)]
        · simp [hnorm_inr_same]
        · rw [comparisonMatrix_apply_ne _ (fun h ↦ hst.symm (Sum.inr.inj h))]
          change -‖(1 : Matrix τ τ 𝕜) t s‖ * 1 = 0
          simp [hst.symm]
      simp only [Sum.elim_inl, Sum.elim_inr, hleft, hright, zero_add, zero_lt_one]

/-- Concrete $2 \times 2$ real separation witness: `![![2, -2], ![-1, 4]]` is an $\mathrm{SDD}_1$
matrix that is not strictly row diagonally dominant. -/
theorem exists_isSDD1_not_isStrictlyRowDiagDominant_twoByTwo :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (IsSDD1 A) ∧ ¬ A.IsStrictlyRowDiagDominant := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![-1, 4]]
  have hR0 : A.offDiagRowSum 0 = 2 := by simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hR1 : A.offDiagRowSum 1 = 1 := by simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have h0_nondom : (0 : Fin 2) ∈ (nondomRowSet A) := by
    rw [mem_nondomRowSet, hR0]; norm_num [A]
  have h1_dom : (1 : Fin 2) ∈ (domRowSet A) := by
    rw [mem_domRowSet, hR1]; norm_num [A]
  have hnondom : (nondomRowSet A) = {0} := by
    ext i
    fin_cases i
    · simp [h0_nondom]
    · simp [notMem_nondomRowSet_iff.mpr h1_dom]
  have hdom : (domRowSet A) = {1} := by
    ext i
    fin_cases i
    · simp [notMem_domRowSet_iff.mpr h0_nondom]
    · simp [h1_dom]
  have hP0 : (sdd1RowSum A) 0 < ‖A 0 0‖ := by
    rw [sdd1RowSum_def, hnondom, hdom, subsetOffDiagRowSum_singleton_self,
      subsetScaledRowSum_singleton_of_ne A (by decide : (0 : Fin 2) ≠ 1), hR1]
    norm_num [A]
  have hP1 : (sdd1RowSum A) 1 < ‖A 1 1‖ := by
    rw [sdd1RowSum_def, hnondom, hdom,
      subsetOffDiagRowSum_singleton_of_ne A (by decide : (1 : Fin 2) ≠ 0),
      subsetScaledRowSum_singleton_self]
    norm_num [A]
  have hSDD1 : (IsSDD1 A) := fun i ↦ by
    fin_cases i
    · exact hP0
    · exact hP1
  have hnSDD : ¬ A.IsStrictlyRowDiagDominant := fun h ↦ by
    have h0 := h 0
    rw [hR0] at h0
    norm_num [A] at h0
  exact ⟨A, hSDD1, hnSDD⟩

/-- Strict inclusion $\{\mathrm{SDD}\} \subsetneq \{\mathrm{SDD}_1\}$ over any `RCLike` scalar
field (`ℝ` or `ℂ`) on any finite index type of cardinality at least `2`. -/
theorem ssubset_sdd_sdd1_of_two_le_card {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (hcard : 2 ≤ Fintype.card ι) :
    {A : Matrix ι ι 𝕜 | A.IsStrictlyRowDiagDominant} ⊂ {A : Matrix ι ι 𝕜 | (IsSDD1 A)} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨subset_sdd_sdd1, fun heq ↦ ?_⟩
  obtain ⟨B, hB₁, hnB⟩ := exists_isSDD1_not_isStrictlyRowDiagDominant_twoByTwo
  let e : Fin 2 ⊕ Fin (Fintype.card ι - 2) ≃ ι :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hcard))).trans (Fintype.equivFin ι).symm
  let M : Matrix (Fin 2 ⊕ Fin (Fintype.card ι - 2)) (Fin 2 ⊕ Fin (Fintype.card ι - 2)) 𝕜 :=
    fromBlocks (B.map (algebraMap ℝ 𝕜)) 0 0 1
  obtain ⟨hM_sdd, hM_sdd1, _⟩ := fromBlocks_ofReal_one_props (τ := Fin (Fintype.card ι - 2))
    (𝕜 := 𝕜) B
  let A : Matrix ι ι 𝕜 := M.submatrix e.symm e.symm
  have hA_sdd1 : A ∈ {X : Matrix ι ι 𝕜 | (IsSDD1 X)} :=
    (isSDD1_submatrix_equiv_iff e.symm).mpr (hM_sdd1.mpr hB₁)
  rw [← heq] at hA_sdd1
  exact hnB (hM_sdd.mp ((isStrictlyRowDiagDominant_submatrix_equiv M e.symm).mp hA_sdd1))

/-- Strict inclusion $\{\mathrm{SDD}\} \subsetneq \{\mathrm{SDD}_1\}$ on `Matrix (Fin n) (Fin n) 𝕜`
for all $n \ge 2$ and `[RCLike 𝕜]`. -/
theorem ssubset_sdd_sdd1_fin {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 2 ≤ n) :
    {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsStrictlyRowDiagDominant} ⊂
      {A : Matrix (Fin n) (Fin n) 𝕜 | (IsSDD1 A)} :=
  ssubset_sdd_sdd1_of_two_le_card (by simpa using hn)

/-- Concrete $3 \times 3$ real separation witness: `![![2, -3, 0], ![0, 2, -3], ![-1, 0, 4]]` is an
H-matrix that is not an $\mathrm{SDD}_1$ matrix. -/
theorem exists_isHMatrix_not_isSDD1_threeByThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsHMatrix ∧ ¬ (IsSDD1 A) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), -3, 0], ![0, 2, -3], ![-1, 0, 4]]
  have hH : A.IsHMatrix :=
    (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A).mpr
      ⟨![3, 9 / 5, 1], fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by
        fin_cases i <;>
          norm_num [A, mulVec, dotProduct, Fin.sum_univ_three, comparisonMatrix_def]⟩
  have h1_nondom : (1 : Fin 3) ∈ (nondomRowSet A) := by
    rw [mem_nondomRowSet, offDiagRowSum_def]
    have her : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [her, Finset.sum_pair (by decide)]
    norm_num [A]
  have hnSDD1 : ¬ (IsSDD1 A) := fun h ↦ by
    have h0 := h 0
    have hsub : {(1 : Fin 3)} ⊆ (nondomRowSet A) := Finset.singleton_subset_iff.mpr h1_nondom
    have hle1 : (3 : ℝ) ≤ (subsetOffDiagRowSum A) (nondomRowSet A) 0 := by
      have hsing : (subsetOffDiagRowSum A) {(1 : Fin 3)} 0 = 3 := by
        rw [subsetOffDiagRowSum_singleton_of_ne A (by decide : (0 : Fin 3) ≠ 1)]
        norm_num [A]
      exact hsing ▸ subsetOffDiagRowSum_mono A hsub 0
    have hnn : 0 ≤ (subsetScaledRowSum A) (domRowSet A) 0 := subsetScaledRowSum_nonneg A _ 0
    have hA00 : ‖A 0 0‖ = 2 := by norm_num [A]
    rw [sdd1RowSum_def, hA00] at h0
    linarith
  exact ⟨A, hH, hnSDD1⟩

/-- Strict inclusion $\{\mathrm{SDD}_1\} \subsetneq \{H\}$ over any `RCLike` scalar field (`ℝ` or
`ℂ`) on any finite index type of cardinality at least `3`. -/
theorem ssubset_sdd1_hMatrix_of_three_le_card {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (hcard : 3 ≤ Fintype.card ι) :
    {A : Matrix ι ι 𝕜 | (IsSDD1 A)} ⊂ {A : Matrix ι ι 𝕜 | A.IsHMatrix} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨subset_sdd1_hMatrix, fun heq ↦ ?_⟩
  obtain ⟨B, hBH, hnB⟩ := exists_isHMatrix_not_isSDD1_threeByThree
  let e : Fin 3 ⊕ Fin (Fintype.card ι - 3) ≃ ι :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hcard))).trans (Fintype.equivFin ι).symm
  let M : Matrix (Fin 3 ⊕ Fin (Fintype.card ι - 3)) (Fin 3 ⊕ Fin (Fintype.card ι - 3)) 𝕜 :=
    fromBlocks (B.map (algebraMap ℝ 𝕜)) 0 0 1
  obtain ⟨_, hM_sdd1, hM_H⟩ := fromBlocks_ofReal_one_props (τ := Fin (Fintype.card ι - 3))
    (𝕜 := 𝕜) B
  let A : Matrix ι ι 𝕜 := M.submatrix e.symm e.symm
  have hA_H : A ∈ {X : Matrix ι ι 𝕜 | X.IsHMatrix} :=
    (isHMatrix_submatrix_equiv_iff e.symm).mpr (hM_H hBH)
  rw [← heq] at hA_H
  exact hnB (hM_sdd1.mp ((isSDD1_submatrix_equiv_iff e.symm).mp hA_H))

/-- Strict inclusion $\{\mathrm{SDD}_1\} \subsetneq \{H\}$ on `Matrix (Fin n) (Fin n) 𝕜` for all
$n \ge 3$ and `[RCLike 𝕜]`. -/
theorem ssubset_sdd1_hMatrix_fin {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hn : 3 ≤ n) :
    {A : Matrix (Fin n) (Fin n) 𝕜 | (IsSDD1 A)} ⊂
      {A : Matrix (Fin n) (Fin n) 𝕜 | A.IsHMatrix} :=
  ssubset_sdd1_hMatrix_of_three_le_card (by simpa using hn)

end StrictInclusions

end SDD1

end Papers.arxiv_2504_14308
