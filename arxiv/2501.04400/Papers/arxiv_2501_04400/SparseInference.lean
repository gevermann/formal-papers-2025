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
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Papers.arxiv_2501_04400.OperatorInference

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sparse Full-Order Model Inference, Global Sparsity Decoupling, and Out-of-Span Reachability

Adjacency-based sparse Full-Order Model (sFOM) inference, rowwise least-squares decoupling, exact
stencil recovery, uniform-mesh multi-DOF concatenation, and out-of-span prediction reachability from
Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter, Peter Benner, and Karen E. Willcox,
*Non-intrusive reduced-order modeling for dynamical systems with spatially localized features*
(`arXiv:2501.04400`), inside `namespace Papers.«arxiv-2501.04400»`.

## Main declarations

- `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sum_vecKron`,
  `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sum`,
  `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn.hasDerivAt_eq_sum`,
  `Papers.«arxiv-2501.04400».restrictVec`,
  `Papers.«arxiv-2501.04400».restrictVecLinearMap`, `Papers.«arxiv-2501.04400».quadSupport`,
  `Papers.«arxiv-2501.04400».card_quadSupport`,
  `Papers.«arxiv-2501.04400».quadSupportEquiv`,
  `Papers.«arxiv-2501.04400».restrictVec_quadSupport_vecKron_comp_symm`,
  `Papers.«arxiv-2501.04400».restrictRow`, `Papers.«arxiv-2501.04400».rowSparsityPattern`,
  `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_restrict_dotProduct`.
- `Papers.«arxiv-2501.04400».SfomIdx`, `Papers.«arxiv-2501.04400».card_sfomIdx`,
  `Papers.«arxiv-2501.04400».sfomFeatureVec`,
  `Papers.«arxiv-2501.04400».sfomStencilVec`, `Papers.«arxiv-2501.04400».assembleSfomLinear`,
  `Papers.«arxiv-2501.04400».assembleSfomQuad`,
  `Papers.«arxiv-2501.04400».assembleSfomInput`, `Papers.«arxiv-2501.04400».assembleSfomConst`,
  `Papers.«arxiv-2501.04400».sfomStencilVec_assemble`,
  `Papers.«arxiv-2501.04400».sfomSparseLinearEquiv`,
  `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sfomFeatureVec_dotProduct`,
  `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn.hasDerivAt_sfomFeatureVec_dotProduct`.
- `Papers.«arxiv-2501.04400».sfomDesign`, `Papers.«arxiv-2501.04400».sfomRowObjective`,
  `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_isLeastSquaresSol`,
  `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_normal_eq`,
  `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_eq_closed_form`,
  `Papers.«arxiv-2501.04400».opInfObjective_eq_sum_sfomRowObjective`,
  `Papers.«arxiv-2501.04400».forall_sparse_opInfObjective_le_iff_forall_sfomRowObjective_le`,
  `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_eq_sfomStencilVec`,
  `Papers.«arxiv-2501.04400».assembleSfom_pinv_eq_operators`,
  `Papers.«arxiv-2501.04400».concatDesign`,
  `Papers.«arxiv-2501.04400».concatDeriv`,
  `Papers.«arxiv-2501.04400».sfomRowObjective_concatDesign`,
  `Papers.«arxiv-2501.04400».forall_sum_sfomRowObjective_le_iff_eq_common`,
  `Papers.«arxiv-2501.04400».exists_concatDesign_recovery_of_rank_deficient_rows`,
  `Papers.«arxiv-2501.04400».exists_sfom_exact_recovery_and_out_of_span_trajectory_fin_two`.

## Source correspondence

- `sfom_opinf.tex` (`arXiv:2501.04400`), Subsection `\label{sFOM}`:
  - `\label{eq:sfom:derivation:1}`:
    `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sum_vecKron`,
    `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sum`,
    `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn.hasDerivAt_eq_sum`.
  - `\label{eq:sfom:derivation:2}`: `Papers.«arxiv-2501.04400».restrictVec`,
    `Papers.«arxiv-2501.04400».quadSupport`,
    `Papers.«arxiv-2501.04400».quadSupportEquiv`,
    `Papers.«arxiv-2501.04400».restrictVec_quadSupport_vecKron_comp_symm`,
    `Papers.«arxiv-2501.04400».restrictRow`, `Papers.«arxiv-2501.04400».rowSparsityPattern`,
    `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sum_finset`,
    `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_dotProduct_of_support`,
    `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_restrict_dotProduct`.
  - `\label{coefs}`, `\label{fom_variables_i}`: `Papers.«arxiv-2501.04400».SfomIdx`,
    `Papers.«arxiv-2501.04400».card_sfomIdx`,
    `Papers.«arxiv-2501.04400».sfomFeatureVec`, `Papers.«arxiv-2501.04400».sfomStencilVec`,
    `Papers.«arxiv-2501.04400».assembleSfomLinear`,
    `Papers.«arxiv-2501.04400».assembleSfomQuad`, `Papers.«arxiv-2501.04400».assembleSfomInput`,
    `Papers.«arxiv-2501.04400».assembleSfomConst`,
    `Papers.«arxiv-2501.04400».sfomSparseLinearEquiv`,
    `Papers.«arxiv-2501.04400».quadVectorField_apply_eq_sfomFeatureVec_dotProduct`,
    `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn.hasDerivAt_sfomFeatureVec_dotProduct`.
  - `\label{sfom_ls}`, `\label{data_sfom}`: `Papers.«arxiv-2501.04400».sfomDesign`,
    `Papers.«arxiv-2501.04400».sfomRowObjective`,
    `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_normal_eq`,
    `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_eq_closed_form`,
    `Papers.«arxiv-2501.04400».opInfObjective_eq_sum_sfomRowObjective`,
    `Papers.«arxiv-2501.04400».forall_sparse_opInfObjective_le_iff_forall_sfomRowObjective_le`,
    `Papers.«arxiv-2501.04400».forall_sfomRowObjective_le_iff_eq_sfomStencilVec`,
    `Papers.«arxiv-2501.04400».concatDesign`,
    `Papers.«arxiv-2501.04400».forall_sum_sfomRowObjective_le_iff_eq_common`,
    `Papers.«arxiv-2501.04400».exists_concatDesign_recovery_of_rank_deficient_rows`,
    `Papers.«arxiv-2501.04400».exists_sfom_exact_recovery_and_out_of_span_trajectory_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2501_04400

/-! ### 1. Rowwise coordinate expansion and adjacency-based sparsity collapse -/

section RestrictionAndSupport

variable {α m n R : Type*}

/-- Restricts a vector `x : α → R` onto `S : Finset α`, yielding `j ↦ x j.1`. -/
def restrictVec (S : Finset α) (x : α → R) : S → R := fun j ↦ x j.1
/-- Definitional expansion of `Papers.«arxiv-2501.04400».restrictVec`. -/
theorem restrictVec_def (S : Finset α) (x : α → R) : restrictVec S x = fun j ↦ x j.1 := rfl
/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».restrictVec`. -/
@[simp, grind =] theorem restrictVec_apply (S : Finset α) (x : α → R) (j : S) :
    restrictVec S x j = x j.1 := rfl
/-- Restricting the zero vector onto `S` yields `0`. -/
@[simp, grind =] theorem restrictVec_zero [Zero R] (S : Finset α) :
    restrictVec S (0 : α → R) = 0 := rfl
/-- Subvector restriction preserves vector addition. -/
theorem restrictVec_add [Add R] (S : Finset α) (x y : α → R) :
    restrictVec S (x + y) = restrictVec S x + restrictVec S y := rfl
/-- Subvector restriction commutes with scalar multiplication. -/
theorem restrictVec_smul {M : Type*} [SMul M R] (S : Finset α) (a : M) (x : α → R) :
    restrictVec S (a • x) = a • restrictVec S x := rfl
/-- Subvector restriction bundled as an `R`-linear map `(α → M) →ₗ[R] (S → M)`. -/
def restrictVecLinearMap (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Finset α) : (α → M) →ₗ[R] (S → M) :=
  { toFun := restrictVec S, map_add' := restrictVec_add S, map_smul' := restrictVec_smul S }
/-- Definitional expansion of `Papers.«arxiv-2501.04400».restrictVecLinearMap`. -/
theorem restrictVecLinearMap_def (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (S : Finset α) (x : α → M) : restrictVecLinearMap R S x = restrictVec S x := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».restrictVecLinearMap`. -/
@[simp, grind =] theorem restrictVecLinearMap_apply (R : Type*) {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (S : Finset α) (x : α → M) :
    restrictVecLinearMap R S x = restrictVec S x := rfl

/-- Quadratic interaction index set `Q_i ×ˢ Q_i : Finset (n × n)` of pairs in `Q_i : Finset n`. -/
def quadSupport (Q_i : Finset n) : Finset (n × n) := Q_i ×ˢ Q_i
/-- Definitional expansion of `Papers.«arxiv-2501.04400».quadSupport`. -/
theorem quadSupport_def (Q_i : Finset n) : quadSupport Q_i = Q_i ×ˢ Q_i := rfl
/-- Membership characterization for `Papers.«arxiv-2501.04400».quadSupport`. -/
@[simp, grind =] theorem mem_quadSupport_iff {Q_i : Finset n} {p : n × n} :
    p ∈ quadSupport Q_i ↔ p.1 ∈ Q_i ∧ p.2 ∈ Q_i := Finset.mem_product
/-- The quadratic interaction support `quadSupport Q_i` has cardinality `Q_i.card ^ 2`. -/
@[simp, grind =] theorem card_quadSupport (Q_i : Finset n) :
    (quadSupport Q_i).card = Q_i.card ^ 2 := by rw [quadSupport_def, Finset.card_product, sq]

/-- Canonical equivalence identifying elements of `quadSupport Q_i` with pairs in `Q_i × Q_i`. -/
def quadSupportEquiv (Q_i : Finset n) : quadSupport Q_i ≃ Q_i × Q_i where
  toFun p := (⟨p.1.1, (mem_quadSupport_iff.mp p.2).1⟩, ⟨p.1.2, (mem_quadSupport_iff.mp p.2).2⟩)
  invFun q := ⟨(q.1.1, q.2.1), mem_quadSupport_iff.mpr ⟨q.1.2, q.2.2⟩⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl
/-- Definitional expansion of `Papers.«arxiv-2501.04400».quadSupportEquiv`. -/
theorem quadSupportEquiv_def (Q_i : Finset n) (p : quadSupport Q_i) : quadSupportEquiv Q_i p =
    (⟨p.1.1, (mem_quadSupport_iff.mp p.2).1⟩, ⟨p.1.2, (mem_quadSupport_iff.mp p.2).2⟩) := rfl
/-- Forward evaluation of `Papers.«arxiv-2501.04400».quadSupportEquiv`. -/
@[simp, grind =] theorem quadSupportEquiv_apply (Q_i : Finset n) (p : quadSupport Q_i) :
    quadSupportEquiv Q_i p =
      (⟨p.1.1, (mem_quadSupport_iff.mp p.2).1⟩, ⟨p.1.2, (mem_quadSupport_iff.mp p.2).2⟩) := rfl
/-- Inverse evaluation of `Papers.«arxiv-2501.04400».quadSupportEquiv`. -/
@[simp, grind =] theorem quadSupportEquiv_symm_apply (Q_i : Finset n) (q : Q_i × Q_i) :
    (quadSupportEquiv Q_i).symm q = ⟨(q.1.1, q.2.1), mem_quadSupport_iff.mpr ⟨q.1.2, q.2.2⟩⟩ := rfl
/-- Pointwise Kronecker subvector restriction identity along `quadSupportEquiv Q_i`. -/
theorem restrictVec_quadSupport_vecKron_apply [Mul R] (Q_i : Finset n) (x y : n → R)
    (p : quadSupport Q_i) : restrictVec (quadSupport Q_i) (vecKron x y) p =
      vecKron (restrictVec Q_i x) (restrictVec Q_i y) (quadSupportEquiv Q_i p) := by
  simp only [restrictVec_apply, vecKron_apply, quadSupportEquiv_apply]
/-- Kronecker subvector restriction identity `restrictVec (quadSupport Q_i) (vecKron x y) ∘
(quadSupportEquiv Q_i).symm = vecKron (restrictVec Q_i x) (restrictVec Q_i y)`. -/
theorem restrictVec_quadSupport_vecKron_comp_symm [Mul R] (Q_i : Finset n) (x y : n → R) :
    restrictVec (quadSupport Q_i) (vecKron x y) ∘ (quadSupportEquiv Q_i).symm =
      vecKron (restrictVec Q_i x) (restrictVec Q_i y) := by
  ext ⟨q₁, q₂⟩
  simp only [Function.comp_apply, quadSupportEquiv_symm_apply, restrictVec_apply, vecKron_apply]

/-- Restricts the `i`-th row of `M : Matrix m α R` to columns in `S : Finset α`. -/
def restrictRow (M : Matrix m α R) (i : m) (S : Finset α) : S → R := fun j ↦ M i j.1
/-- Definitional expansion of `Papers.«arxiv-2501.04400».restrictRow`. -/
theorem restrictRow_def (M : Matrix m α R) (i : m) (S : Finset α) :
    restrictRow M i S = fun j ↦ M i j.1 := rfl
/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».restrictRow`. -/
@[simp, grind =] theorem restrictRow_apply (M : Matrix m α R) (i : m) (S : Finset α) (j : S) :
    restrictRow M i S j = M i j.1 := rfl
/-- `restrictRow M i S` equals `restrictVec S (M i)`. -/
theorem restrictRow_eq_restrictVec (M : Matrix m α R) (i : m) (S : Finset α) :
    restrictRow M i S = restrictVec S (M i) := rfl

/-- Global matrix sparsity pattern `{(i, j) | j ∈ Q i}` induced by `Q : m → Finset α`. -/
def rowSparsityPattern (Q : m → Finset α) : Set (m × α) := {p | p.2 ∈ Q p.1}
/-- Definitional expansion of `Papers.«arxiv-2501.04400».rowSparsityPattern`. -/
theorem rowSparsityPattern_def (Q : m → Finset α) :
    rowSparsityPattern Q = {p : m × α | p.2 ∈ Q p.1} := rfl
/-- Membership characterization for `Papers.«arxiv-2501.04400».rowSparsityPattern`. -/
@[simp, grind =] theorem mem_rowSparsityPattern_iff {Q : m → Finset α} {p : m × α} :
    p ∈ rowSparsityPattern Q ↔ p.2 ∈ Q p.1 := Iff.rfl
/-- Bridge between rowwise support vanishing and `Matrix.sparsitySubmodule`. -/
theorem mem_sparsitySubmodule_rowSparsityPattern_iff [Semiring R] {Q : m → Finset α}
    {M : Matrix m α R} :
    M ∈ Matrix.sparsitySubmodule R (rowSparsityPattern Q) ↔ ∀ i : m, ∀ j ∉ Q i, M i j = 0 :=
  Iff.rfl
/-- Bridge between rowwise support vanishing and `Matrix.supportPattern`. -/
theorem supportPattern_subset_rowSparsityPattern_iff [Zero R] {Q : m → Finset α}
    {M : Matrix m α R} :
    M.supportPattern ⊆ rowSparsityPattern Q ↔ ∀ i : m, ∀ j ∉ Q i, M i j = 0 :=
  ⟨fun h i j hj ↦ by_contra fun hne ↦ hj (@h (i, j) hne),
   fun h ⟨i, j⟩ hij ↦ by_contra fun hj ↦ hij (h i j hj)⟩

private lemma sum_mul_eq_sum_finset_of_support [Fintype α] {M : Matrix m α ℝ} {i : m}
    {S : Finset α} (x : α → ℝ) (hM : ∀ j ∉ S, M i j = 0) :
    ∑ j : α, M i j * x j = ∑ j ∈ S, M i j * x j :=
  (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by rw [hM j hj, zero_mul]).symm

private lemma sum_finset_eq_restrictRow_dotProduct (M : Matrix m α ℝ) (i : m) (S : Finset α)
    (x : α → ℝ) : ∑ j ∈ S, M i j * x j = restrictRow M i S ⬝ᵥ restrictVec S x := by
  rw [← Finset.sum_coe_sort S]; rfl

end RestrictionAndSupport

section RowwiseCollapse

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Rowwise coordinate sum expansion of `quadVectorField A H B c x u i` in terms of `vecKron`. -/
theorem quadVectorField_apply_eq_sum_vecKron (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) (i : n) :
    quadVectorField A H B c x u i = (∑ j : n, A i j * x j) +
      (∑ p : n × n, H i p * vecKron x x p) + (∑ l : k, B i l * u l) + c i := by
  rw [quadVectorField_apply]; simp only [Matrix.mulVec, dotProduct]

/-- Rowwise coordinate sum expansion of `quadVectorField A H B c x u i`. -/
theorem quadVectorField_apply_eq_sum (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) (i : n) :
    quadVectorField A H B c x u i = (∑ j : n, A i j * x j) +
      (∑ p : n × n, H i p * (x p.1 * x p.2)) + (∑ l : k, B i l * u l) + c i := by
  rw [quadVectorField_apply_eq_sum_vecKron]; simp only [vecKron_apply]

/-- Continuous-time row derivative expansion along a solution of `IsQuadTrajectoryOn`. -/
theorem IsQuadTrajectoryOn.hasDerivAt_eq_sum {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ}
    {B : Matrix n k ℝ} {c : n → ℝ} {u : ℝ → k → ℝ} {x : ℝ → n → ℝ} {S : Set ℝ}
    (htraj : IsQuadTrajectoryOn A H B c u x S) {t : ℝ} (ht : t ∈ S) (i : n) :
    HasDerivAt (fun s ↦ x s i)
      ((∑ j : n, A i j * x t j) + (∑ p : n × n, H i p * (x t p.1 * x t p.2)) +
        (∑ l : k, B i l * u t l) + c i) t := by
  rw [← quadVectorField_apply_eq_sum]; exact isQuadTrajectoryOn_iff.mp htraj t ht i

section SparseRow
variable {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ}

/-- Sparse row summation collapse of `quadVectorField A H B c x u i` onto `(Q_i, E_i, L_i)`. -/
theorem quadVectorField_apply_eq_sum_finset (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) {i : n}
    {Q_i : Finset n} {E_i : Finset (n × n)} {L_i : Finset k}
    (hA : ∀ j ∉ Q_i, A i j = 0) (hH : ∀ p ∉ E_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0) :
    quadVectorField A H B c x u i = (∑ j ∈ Q_i, A i j * x j) +
      (∑ p ∈ E_i, H i p * vecKron x x p) + (∑ l ∈ L_i, B i l * u l) + c i := by
  rw [quadVectorField_apply_eq_sum_vecKron, sum_mul_eq_sum_finset_of_support x hA,
    sum_mul_eq_sum_finset_of_support (vecKron x x) hH, sum_mul_eq_sum_finset_of_support u hB]
/-- Sparse row inner-product collapse of `quadVectorField` for general interaction set `E_i`. -/
theorem quadVectorField_apply_eq_dotProduct_of_support (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) {i : n}
    {Q_i : Finset n} {E_i : Finset (n × n)} {L_i : Finset k}
    (hA : ∀ j ∉ Q_i, A i j = 0) (hH : ∀ p ∉ E_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0) :
    quadVectorField A H B c x u i = restrictRow A i Q_i ⬝ᵥ restrictVec Q_i x +
      restrictRow H i E_i ⬝ᵥ restrictVec E_i (vecKron x x) +
      restrictRow B i L_i ⬝ᵥ restrictVec L_i u + c i := by
  rw [quadVectorField_apply_eq_sum_finset c x u hA hH hB, sum_finset_eq_restrictRow_dotProduct,
    sum_finset_eq_restrictRow_dotProduct, sum_finset_eq_restrictRow_dotProduct]
/-- Adjacency-based sparse row collapse onto `(Q_i, quadSupport Q_i, L_i)`. -/
theorem quadVectorField_apply_eq_restrict_dotProduct (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) {i : n}
    {Q_i : Finset n} {L_i : Finset k} (hA : ∀ j ∉ Q_i, A i j = 0)
    (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0) :
    quadVectorField A H B c x u i = restrictRow A i Q_i ⬝ᵥ restrictVec Q_i x +
      (fun q : Q_i × Q_i ↦ H i (q.1.1, q.2.1)) ⬝ᵥ
        vecKron (restrictVec Q_i x) (restrictVec Q_i x) +
      restrictRow B i L_i ⬝ᵥ restrictVec L_i u + c i := by
  have hquad : restrictRow H i (quadSupport Q_i) ⬝ᵥ restrictVec (quadSupport Q_i) (vecKron x x) =
      (fun q : Q_i × Q_i ↦ H i (q.1.1, q.2.1)) ⬝ᵥ
        vecKron (restrictVec Q_i x) (restrictVec Q_i x) := by
    simp only [dotProduct]; rw [← Equiv.sum_comp (quadSupportEquiv Q_i)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [quadSupportEquiv_apply, restrictRow_apply, restrictVec_apply, vecKron_apply]
  rw [quadVectorField_apply_eq_dotProduct_of_support c x u hA hH hB, hquad]
end SparseRow
end RowwiseCollapse

/-! ### 2. Local stencil indexing, feature and stencil vectors, and sparse global assembly -/

section StencilAndAssembly
variable {n k : Type*}

/-- Local stencil index type `(Q_i ⊕ (Q_i × Q_i)) ⊕ (L_i ⊕ Unit)` for degree of freedom `i`. -/
abbrev SfomIdx (Q_i : Finset n) (L_i : Finset k) := (Q_i ⊕ (Q_i × Q_i)) ⊕ (L_i ⊕ Unit)
/-- Total number of local sFOM unknowns `Q_i.card + Q_i.card ^ 2 + L_i.card + 1` for row `i`. -/
theorem card_sfomIdx (Q_i : Finset n) (L_i : Finset k) :
    Fintype.card (SfomIdx Q_i L_i) = Q_i.card + Q_i.card ^ 2 + L_i.card + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_unit, sq]; omega

section LocalVectors
variable (Q_i : Finset n) (L_i : Finset k)
/-- Local auxiliary feature vector `f_{Q_i}(x, u) : SfomIdx Q_i L_i → ℝ`. -/
def sfomFeatureVec (x : n → ℝ) (u : k → ℝ) : SfomIdx Q_i L_i → ℝ :=
  Sum.elim (Sum.elim (restrictVec Q_i x) (vecKron (restrictVec Q_i x) (restrictVec Q_i x)))
    (Sum.elim (restrictVec L_i u) (fun _ ↦ 1))
/-- Definitional expansion of `Papers.«arxiv-2501.04400».sfomFeatureVec`. -/
theorem sfomFeatureVec_def (x : n → ℝ) (u : k → ℝ) : sfomFeatureVec Q_i L_i x u =
    Sum.elim (Sum.elim (restrictVec Q_i x) (vecKron (restrictVec Q_i x) (restrictVec Q_i x)))
      (Sum.elim (restrictVec L_i u) (fun _ ↦ 1)) := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomFeatureVec` on linear state coordinates. -/
@[simp, grind =] theorem sfomFeatureVec_apply_linear (x : n → ℝ) (u : k → ℝ) (j : Q_i) :
    sfomFeatureVec Q_i L_i x u (Sum.inl (Sum.inl j)) = x j.1 := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomFeatureVec` on quadratic interaction coordinates.
-/
@[simp, grind =] theorem sfomFeatureVec_apply_quad (x : n → ℝ) (u : k → ℝ) (q : Q_i × Q_i) :
    sfomFeatureVec Q_i L_i x u (Sum.inl (Sum.inr q)) = x q.1.1 * x q.2.1 := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomFeatureVec` on control input coordinates. -/
@[simp, grind =] theorem sfomFeatureVec_apply_input (x : n → ℝ) (u : k → ℝ) (l : L_i) :
    sfomFeatureVec Q_i L_i x u (Sum.inr (Sum.inl l)) = u l.1 := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomFeatureVec` on the constant coordinate. -/
@[simp, grind =] theorem sfomFeatureVec_apply_const (x : n → ℝ) (u : k → ℝ) (u₀ : Unit) :
    sfomFeatureVec Q_i L_i x u (Sum.inr (Sum.inr u₀)) = 1 := rfl

/-- Local stencil coefficient vector `β_i : SfomIdx Q_i L_i → ℝ` for degree of freedom `i`. -/
def sfomStencilVec (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ)
    (i : n) : SfomIdx Q_i L_i → ℝ :=
  Sum.elim (Sum.elim (restrictRow A i Q_i) (fun q : Q_i × Q_i ↦ H i (q.1.1, q.2.1)))
    (Sum.elim (restrictRow B i L_i) (fun _ ↦ c i))
/-- Definitional expansion of `Papers.«arxiv-2501.04400».sfomStencilVec`. -/
theorem sfomStencilVec_def (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ)
    (c : n → ℝ) (i : n) : sfomStencilVec Q_i L_i A H B c i =
      Sum.elim (Sum.elim (restrictRow A i Q_i) (fun q : Q_i × Q_i ↦ H i (q.1.1, q.2.1)))
        (Sum.elim (restrictRow B i L_i) (fun _ ↦ c i)) := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomStencilVec` on linear stencil entries. -/
@[simp, grind =] theorem sfomStencilVec_apply_linear (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (i : n) (j : Q_i) :
    sfomStencilVec Q_i L_i A H B c i (Sum.inl (Sum.inl j)) = A i j.1 := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomStencilVec` on quadratic stencil entries. -/
@[simp, grind =] theorem sfomStencilVec_apply_quad (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (i : n) (q : Q_i × Q_i) :
    sfomStencilVec Q_i L_i A H B c i (Sum.inl (Sum.inr q)) = H i (q.1.1, q.2.1) := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomStencilVec` on control input stencil entries. -/
@[simp, grind =] theorem sfomStencilVec_apply_input (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (i : n) (l : L_i) :
    sfomStencilVec Q_i L_i A H B c i (Sum.inr (Sum.inl l)) = B i l.1 := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».sfomStencilVec` on the constant entry. -/
@[simp, grind =] theorem sfomStencilVec_apply_const (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (i : n) (u₀ : Unit) :
    sfomStencilVec Q_i L_i A H B c i (Sum.inr (Sum.inr u₀)) = c i := rfl
/-- Extracting the stencil of four zero operators yields `0`. -/
@[simp, grind =] theorem sfomStencilVec_zero (i : n) :
    sfomStencilVec Q_i L_i (0 : Matrix n n ℝ) 0 (0 : Matrix n k ℝ) 0 i = 0 := by
  ext idx; rcases idx with (j | q) | (l | u₀) <;> simp
end LocalVectors

section AssembleState
variable (Q : n → Finset n) {L : n → Finset k} (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ)
/-- Assembles a sparse global linear operator `Matrix n n ℝ` supported on `rowSparsityPattern Q`. -/
noncomputable def assembleSfomLinear : Matrix n n ℝ := Matrix.of fun i j ↦
  by classical exact (if h : j ∈ Q i then β i (Sum.inl (Sum.inl ⟨j, h⟩)) else 0)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».assembleSfomLinear`. -/
theorem assembleSfomLinear_def : assembleSfomLinear Q β = Matrix.of fun i j ↦
    by classical exact (if h : j ∈ Q i then β i (Sum.inl (Sum.inl ⟨j, h⟩)) else 0) := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».assembleSfomLinear` at an active index `j ∈ Q i`. -/
@[simp, grind =] theorem assembleSfomLinear_apply_of_mem {i j : n} (hj : j ∈ Q i) :
    assembleSfomLinear Q β i j = β i (Sum.inl (Sum.inl ⟨j, hj⟩)) := by
  classical rw [assembleSfomLinear_def, Matrix.of_apply, dite_eq_left hj]
/-- Vanishing of `Papers.«arxiv-2501.04400».assembleSfomLinear` outside `Q i`. -/
@[simp, grind =] theorem assembleSfomLinear_apply_of_notMem {i j : n} (hj : j ∉ Q i) :
    assembleSfomLinear Q β i j = 0 := by
  classical rw [assembleSfomLinear_def, Matrix.of_apply, dite_eq_right hj]
/-- `assembleSfomLinear Q β` belongs to `Matrix.sparsitySubmodule ℝ (rowSparsityPattern Q)`. -/
theorem assembleSfomLinear_mem_sparsitySubmodule :
    assembleSfomLinear Q β ∈ Matrix.sparsitySubmodule ℝ (rowSparsityPattern Q) :=
  fun _ _ hj ↦ assembleSfomLinear_apply_of_notMem Q β hj
/-- The support pattern of `assembleSfomLinear Q β` is contained in `rowSparsityPattern Q`. -/
theorem supportPattern_assembleSfomLinear_subset :
    (assembleSfomLinear Q β).supportPattern ⊆ rowSparsityPattern Q :=
  supportPattern_subset_rowSparsityPattern_iff.mpr (assembleSfomLinear_mem_sparsitySubmodule Q β)

/-- Assembles a sparse quadratic operator supported on `rowSparsityPattern (quadSupport ∘ Q)`. -/
noncomputable def assembleSfomQuad : Matrix n (n × n) ℝ := Matrix.of fun i p ↦ by
  classical exact (if h : p ∈ quadSupport (Q i) then
    β i (Sum.inl (Sum.inr (quadSupportEquiv (Q i) ⟨p, h⟩))) else 0)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».assembleSfomQuad`. -/
theorem assembleSfomQuad_def : assembleSfomQuad Q β = Matrix.of fun i p ↦ by
    classical exact (if h : p ∈ quadSupport (Q i) then
      β i (Sum.inl (Sum.inr (quadSupportEquiv (Q i) ⟨p, h⟩))) else 0) := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».assembleSfomQuad` at `p ∈ quadSupport (Q i)`. -/
@[simp, grind =] theorem assembleSfomQuad_apply_of_mem {i : n} {p : n × n}
    (hp : p ∈ quadSupport (Q i)) :
    assembleSfomQuad Q β i p = β i (Sum.inl (Sum.inr (quadSupportEquiv (Q i) ⟨p, hp⟩))) := by
  classical rw [assembleSfomQuad_def, Matrix.of_apply, dite_eq_left hp]
/-- Vanishing of `Papers.«arxiv-2501.04400».assembleSfomQuad` outside `quadSupport (Q i)`. -/
@[simp, grind =] theorem assembleSfomQuad_apply_of_notMem {i : n} {p : n × n}
    (hp : p ∉ quadSupport (Q i)) : assembleSfomQuad Q β i p = 0 := by
  classical rw [assembleSfomQuad_def, Matrix.of_apply, dite_eq_right hp]
/-- `assembleSfomQuad Q β` belongs to `Matrix.sparsitySubmodule ℝ (rowSparsityPattern ...)`. -/
theorem assembleSfomQuad_mem_sparsitySubmodule :
    assembleSfomQuad Q β ∈ Matrix.sparsitySubmodule ℝ (rowSparsityPattern (quadSupport ∘ Q)) :=
  fun _ _ hp ↦ assembleSfomQuad_apply_of_notMem Q β hp
/-- The support pattern of `assembleSfomQuad Q β` lies in `rowSparsityPattern (quadSupport ∘ Q)`. -/
theorem supportPattern_assembleSfomQuad_subset :
    (assembleSfomQuad Q β).supportPattern ⊆ rowSparsityPattern (quadSupport ∘ Q) :=
  supportPattern_subset_rowSparsityPattern_iff.mpr (assembleSfomQuad_mem_sparsitySubmodule Q β)
end AssembleState

section AssembleInputConst
variable {Q : n → Finset n} (L : n → Finset k)
/-- Assembles a sparse global input matrix `Matrix n k ℝ` supported on `rowSparsityPattern L`. -/
noncomputable def assembleSfomInput (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) : Matrix n k ℝ :=
  Matrix.of fun i l ↦
    by classical exact (if h : l ∈ L i then β i (Sum.inr (Sum.inl ⟨l, h⟩)) else 0)
/-- Definitional expansion of `Papers.«arxiv-2501.04400».assembleSfomInput`. -/
theorem assembleSfomInput_def (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) :
    assembleSfomInput L β = Matrix.of fun i l ↦
      by classical exact (if h : l ∈ L i then β i (Sum.inr (Sum.inl ⟨l, h⟩)) else 0) := rfl
/-- Evaluation of `Papers.«arxiv-2501.04400».assembleSfomInput` at `l ∈ L i`. -/
@[simp, grind =] theorem assembleSfomInput_apply_of_mem (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ)
    {i : n} {l : k} (hl : l ∈ L i) :
    assembleSfomInput L β i l = β i (Sum.inr (Sum.inl ⟨l, hl⟩)) := by
  classical rw [assembleSfomInput_def, Matrix.of_apply, dite_eq_left hl]
/-- Vanishing of `Papers.«arxiv-2501.04400».assembleSfomInput` outside `L i`. -/
@[simp, grind =] theorem assembleSfomInput_apply_of_notMem (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ)
    {i : n} {l : k} (hl : l ∉ L i) : assembleSfomInput L β i l = 0 := by
  classical rw [assembleSfomInput_def, Matrix.of_apply, dite_eq_right hl]
/-- `assembleSfomInput L β` belongs to `Matrix.sparsitySubmodule ℝ (rowSparsityPattern L)`. -/
theorem assembleSfomInput_mem_sparsitySubmodule (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) :
    assembleSfomInput L β ∈ Matrix.sparsitySubmodule ℝ (rowSparsityPattern L) :=
  fun _ _ hl ↦ assembleSfomInput_apply_of_notMem L β hl
/-- The support pattern of `assembleSfomInput L β` is contained in `rowSparsityPattern L`. -/
theorem supportPattern_assembleSfomInput_subset (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) :
    (assembleSfomInput L β).supportPattern ⊆ rowSparsityPattern L :=
  supportPattern_subset_rowSparsityPattern_iff.mpr (assembleSfomInput_mem_sparsitySubmodule L β)
end AssembleInputConst

/-- Assembles the global constant term `n → ℝ` from `β : ∀ i, SfomIdx (Q i) (L i) → ℝ`. -/
def assembleSfomConst {Q : n → Finset n} {L : n → Finset k}
    (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) : n → ℝ := fun i ↦ β i (Sum.inr (Sum.inr ()))
/-- Definitional expansion of `Papers.«arxiv-2501.04400».assembleSfomConst`. -/
theorem assembleSfomConst_def {Q : n → Finset n} {L : n → Finset k}
    (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) :
    assembleSfomConst β = fun i ↦ β i (Sum.inr (Sum.inr ())) := rfl
/-- Coordinate evaluation of `Papers.«arxiv-2501.04400».assembleSfomConst`. -/
@[simp, grind =] theorem assembleSfomConst_apply {Q : n → Finset n} {L : n → Finset k}
    (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) (i : n) :
    assembleSfomConst β i = β i (Sum.inr (Sum.inr ())) := rfl

section RoundTrip
variable (Q : n → Finset n) (L : n → Finset k)
/-- Extracting row `i`'s stencil from assembled sparse operators recovers `β i`. -/
@[simp, grind =] theorem sfomStencilVec_assemble (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) (i : n) :
    sfomStencilVec (Q i) (L i) (assembleSfomLinear Q β) (assembleSfomQuad Q β)
      (assembleSfomInput L β) (assembleSfomConst β) i = β i := by
  ext idx; rcases idx with (⟨j, hj⟩ | ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩) | (⟨l, hl⟩ | u₀)
  · simp [hj]
  · rw [sfomStencilVec_apply_quad,
      assembleSfomQuad_apply_of_mem Q β (mem_quadSupport_iff.mpr ⟨hq₁, hq₂⟩)]; rfl
  · simp [hl]
  · cases u₀; rfl
/-- Assembling `sfomStencilVec` for `A` supported on `Q` recovers `A`. -/
theorem assembleSfomLinear_sfomStencilVec {A : Matrix n n ℝ} (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) (hA : ∀ i : n, ∀ j ∉ Q i, A i j = 0) :
    assembleSfomLinear Q (fun i ↦ sfomStencilVec (Q i) (L i) A H B c i) = A := by
  classical ext i j; by_cases hj : j ∈ Q i <;> simp [hj, hA i j]
/-- Assembling `sfomStencilVec` for `H` supported on `quadSupport ∘ Q` recovers `H`. -/
theorem assembleSfomQuad_sfomStencilVec (A : Matrix n n ℝ) {H : Matrix n (n × n) ℝ}
    (B : Matrix n k ℝ) (c : n → ℝ) (hH : ∀ i : n, ∀ p ∉ quadSupport (Q i), H i p = 0) :
    assembleSfomQuad Q (fun i ↦ sfomStencilVec (Q i) (L i) A H B c i) = H := by
  ext i ⟨p₁, p₂⟩; by_cases hp : (p₁, p₂) ∈ quadSupport (Q i)
  · rw [assembleSfomQuad_apply_of_mem Q _ hp]; rfl
  · rw [assembleSfomQuad_apply_of_notMem Q _ hp, hH i (p₁, p₂) hp]
/-- Assembling `sfomStencilVec` for `B` supported on `L` recovers `B`. -/
theorem assembleSfomInput_sfomStencilVec (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    {B : Matrix n k ℝ} (c : n → ℝ) (hB : ∀ i : n, ∀ l ∉ L i, B i l = 0) :
    assembleSfomInput L (fun i ↦ sfomStencilVec (Q i) (L i) A H B c i) = B := by
  classical ext i l; by_cases hl : l ∈ L i <;> simp [hl, hB i l]
/-- Assembling `sfomStencilVec` recovers the constant vector `c`. -/
@[simp] theorem assembleSfomConst_sfomStencilVec (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ)
    (B : Matrix n k ℝ) (c : n → ℝ) :
    assembleSfomConst (fun i ↦ sfomStencilVec (Q i) (L i) A H B c i) = c := rfl

/-- `ℝ`-linear equivalence between `(Q, quadSupport ∘ Q, L)`-sparse operators and local stencils. -/
noncomputable def sfomSparseLinearEquiv :
    (Matrix.sparsitySubmodule ℝ (rowSparsityPattern Q) ×
      Matrix.sparsitySubmodule ℝ (rowSparsityPattern (quadSupport ∘ Q)) ×
      Matrix.sparsitySubmodule ℝ (rowSparsityPattern L) × (n → ℝ)) ≃ₗ[ℝ]
      (∀ i : n, SfomIdx (Q i) (L i) → ℝ) where
  toFun p i := sfomStencilVec (Q i) (L i) p.1.1 p.2.1.1 p.2.2.1 p.2.2.2 i
  invFun β := (⟨assembleSfomLinear Q β, assembleSfomLinear_mem_sparsitySubmodule Q β⟩,
    ⟨assembleSfomQuad Q β, assembleSfomQuad_mem_sparsitySubmodule Q β⟩,
    ⟨assembleSfomInput L β, assembleSfomInput_mem_sparsitySubmodule L β⟩, assembleSfomConst β)
  map_add' _ _ := by ext i idx; rcases idx with (j | q) | (l | u₀) <;> simp
  map_smul' _ _ := by ext i idx; rcases idx with (j | q) | (l | u₀) <;> simp
  left_inv p := by
    rcases p with ⟨⟨A, hA⟩, ⟨H, hH⟩, ⟨B, hB⟩, c⟩
    exact Prod.ext (Subtype.ext (assembleSfomLinear_sfomStencilVec Q L H B c hA))
      (Prod.ext (Subtype.ext (assembleSfomQuad_sfomStencilVec Q L A B c hH))
        (Prod.ext (Subtype.ext (assembleSfomInput_sfomStencilVec Q L A H c hB)) rfl))
  right_inv β := funext (sfomStencilVec_assemble Q L β)
/-- Forward evaluation of `Papers.«arxiv-2501.04400».sfomSparseLinearEquiv`. -/
@[simp, grind =] theorem sfomSparseLinearEquiv_apply
    (p : Matrix.sparsitySubmodule ℝ (rowSparsityPattern Q) ×
      Matrix.sparsitySubmodule ℝ (rowSparsityPattern (quadSupport ∘ Q)) ×
      Matrix.sparsitySubmodule ℝ (rowSparsityPattern L) × (n → ℝ)) (i : n) :
    sfomSparseLinearEquiv Q L p i =
      sfomStencilVec (Q i) (L i) p.1.1 p.2.1.1 p.2.2.1 p.2.2.2 i := rfl
/-- Inverse evaluation of `Papers.«arxiv-2501.04400».sfomSparseLinearEquiv`. -/
@[simp, grind =] theorem sfomSparseLinearEquiv_symm_apply (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) :
    (sfomSparseLinearEquiv Q L).symm β =
      (⟨assembleSfomLinear Q β, assembleSfomLinear_mem_sparsitySubmodule Q β⟩,
       ⟨assembleSfomQuad Q β, assembleSfomQuad_mem_sparsitySubmodule Q β⟩,
       ⟨assembleSfomInput L β, assembleSfomInput_mem_sparsitySubmodule L β⟩,
       assembleSfomConst β) := rfl
end RoundTrip
end StencilAndAssembly

section CondensedDynamics

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Condensed inner-product representation `quadVectorField A H B c x u i =
sfomFeatureVec Q_i L_i x u ⬝ᵥ sfomStencilVec Q_i L_i A H B c i` under row-support hypotheses. -/
theorem quadVectorField_apply_eq_sfomFeatureVec_dotProduct {A : Matrix n n ℝ}
    {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) {i : n}
    {Q_i : Finset n} {L_i : Finset k} (hA : ∀ j ∉ Q_i, A i j = 0)
    (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0) :
    quadVectorField A H B c x u i =
      sfomFeatureVec Q_i L_i x u ⬝ᵥ sfomStencilVec Q_i L_i A H B c i := by
  rw [quadVectorField_apply_eq_restrict_dotProduct c x u hA hH hB]
  conv_rhs => rw [dotProduct_comm]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, sfomFeatureVec_apply_linear,
    sfomFeatureVec_apply_quad, sfomFeatureVec_apply_input, sfomFeatureVec_apply_const,
    sfomStencilVec_apply_linear, sfomStencilVec_apply_quad, sfomStencilVec_apply_input,
    sfomStencilVec_apply_const, restrictRow_apply, restrictVec_apply, vecKron_apply, mul_one]
  ring

/-- Evaluating `quadVectorField` on assembled sparse operators at row `i` computes
`sfomFeatureVec (Q i) (L i) x u ⬝ᵥ β i`. -/
theorem quadVectorField_assembleSfom_apply (Q : n → Finset n) (L : n → Finset k)
    (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ) (x : n → ℝ) (u : k → ℝ) (i : n) :
    quadVectorField (assembleSfomLinear Q β) (assembleSfomQuad Q β)
        (assembleSfomInput L β) (assembleSfomConst β) x u i =
      sfomFeatureVec (Q i) (L i) x u ⬝ᵥ β i := by
  rw [quadVectorField_apply_eq_sfomFeatureVec_dotProduct
    (A := assembleSfomLinear Q β) (H := assembleSfomQuad Q β) (B := assembleSfomInput L β)
    (assembleSfomConst β) x u (fun j hj ↦ assembleSfomLinear_apply_of_notMem Q β hj)
    (fun p hp ↦ assembleSfomQuad_apply_of_notMem Q β hp)
    (fun l hl ↦ assembleSfomInput_apply_of_notMem L β hl), sfomStencilVec_assemble]

/-- Continuous-time condensed sFOM trajectory derivative along `IsQuadTrajectoryOn`. -/
theorem IsQuadTrajectoryOn.hasDerivAt_sfomFeatureVec_dotProduct {A : Matrix n n ℝ}
    {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ} {u : ℝ → k → ℝ} {x : ℝ → n → ℝ}
    {S : Set ℝ} (htraj : IsQuadTrajectoryOn A H B c u x S) {t : ℝ} (ht : t ∈ S) {i : n}
    {Q_i : Finset n} {L_i : Finset k} (hA : ∀ j ∉ Q_i, A i j = 0)
    (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0) :
    HasDerivAt (fun s ↦ x s i)
      (sfomFeatureVec Q_i L_i (x t) (u t) ⬝ᵥ sfomStencilVec Q_i L_i A H B c i) t := by
  rw [← quadVectorField_apply_eq_sfomFeatureVec_dotProduct c (x t) (u t) hA hH hB]
  exact isQuadTrajectoryOn_iff.mp htraj t ht i

end CondensedDynamics

/-! ### 3. Rowwise sFOM least squares, global sparsity decoupling, and exact recovery -/

section SfomDesignMatrix
variable {n k τ : Type*} (Q_i : Finset n) (L_i : Finset k) (X : Matrix n τ ℝ) (U : Matrix k τ ℝ)
/-- Local sFOM design matrix `D_i : Matrix (SfomIdx Q_i L_i) τ ℝ` stacking snapshot features. -/
def sfomDesign : Matrix (SfomIdx Q_i L_i) τ ℝ :=
  Matrix.of fun idx s ↦ sfomFeatureVec Q_i L_i (X.col s) (U.col s) idx
/-- Definitional expansion of `Papers.«arxiv-2501.04400».sfomDesign`. -/
theorem sfomDesign_def : sfomDesign Q_i L_i X U =
    Matrix.of fun idx s ↦ sfomFeatureVec Q_i L_i (X.col s) (U.col s) idx := rfl
/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».sfomDesign`. -/
@[simp, grind =] theorem sfomDesign_apply (idx : SfomIdx Q_i L_i) (s : τ) :
    sfomDesign Q_i L_i X U idx s = sfomFeatureVec Q_i L_i (X.col s) (U.col s) idx := rfl
/-- Column `s` of `sfomDesign Q_i L_i X U` equals `sfomFeatureVec Q_i L_i (X.col s) (U.col s)`. -/
@[simp, grind =] theorem sfomDesign_col (s : τ) :
    (sfomDesign Q_i L_i X U).col s = sfomFeatureVec Q_i L_i (X.col s) (U.col s) := rfl
/-- Evaluating `(sfomDesign Q_i L_i X U)ᵀ *ᵥ β` at `s` computes the feature inner product. -/
theorem transpose_sfomDesign_mulVec_apply (β : SfomIdx Q_i L_i → ℝ) (s : τ) :
    ((sfomDesign Q_i L_i X U)ᵀ *ᵥ β) s = sfomFeatureVec Q_i L_i (X.col s) (U.col s) ⬝ᵥ β := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sfomDesign_apply]
end SfomDesignMatrix

section RowwiseLeastSquares
variable {κ τ : Type*} [Fintype κ] [Fintype τ]
/-- Squared Euclidean rowwise least-squares objective `‖WithLp.toLp 2 (D_iᵀ *ᵥ β - dx_i)‖ ^ 2`. -/
noncomputable def sfomRowObjective (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (D_iᵀ *ᵥ β - dx_i)‖ ^ 2
/-- Definitional expansion of `Papers.«arxiv-2501.04400».sfomRowObjective`. -/
theorem sfomRowObjective_def (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ) :
    sfomRowObjective D_i dx_i β = ‖WithLp.toLp 2 (D_iᵀ *ᵥ β - dx_i)‖ ^ 2 := rfl
/-- Row-vector formulation `‖WithLp.toLp 2 (β ᵥ* D_i - dx_i)‖ ^ 2` of `sfomRowObjective`. -/
theorem sfomRowObjective_eq_norm_vecMul_sub_sq (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ) :
    sfomRowObjective D_i dx_i β = ‖WithLp.toLp 2 (β ᵥ* D_i - dx_i)‖ ^ 2 := by
  rw [sfomRowObjective_def, Matrix.mulVec_transpose]
/-- Explicit snapshot-sum expansion `∑ s : τ, (β ⬝ᵥ D_i.col s - dx_i s) ^ 2`. -/
theorem sfomRowObjective_eq_sum (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ) :
    sfomRowObjective D_i dx_i β = ∑ s : τ, (β ⬝ᵥ D_i.col s - dx_i s) ^ 2 := by
  rw [sfomRowObjective_def, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdot : (D_iᵀ *ᵥ β) s = β ⬝ᵥ D_i.col s := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply, mul_comm]
  simp only [Pi.sub_apply, hdot, Real.norm_eq_abs, sq_abs]
/-- `Papers.«arxiv-2501.04400».sfomRowObjective` is nonnegative everywhere. -/
theorem sfomRowObjective_nonneg (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β : κ → ℝ) :
    0 ≤ sfomRowObjective D_i dx_i β := sq_nonneg _
/-- `sfomRowObjective D_i dx_i β` vanishes iff `D_iᵀ *ᵥ β = dx_i`. -/
@[simp, grind =] theorem sfomRowObjective_eq_zero_iff {D_i : Matrix κ τ ℝ} {dx_i : τ → ℝ}
    {β : κ → ℝ} : sfomRowObjective D_i dx_i β = 0 ↔ D_iᵀ *ᵥ β = dx_i := by
  rw [sfomRowObjective_def, sq_eq_zero_iff, norm_eq_zero,
    ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_toLp, WithLp.ofLp_zero, sub_eq_zero]

/-- Bridge between minimizing `sfomRowObjective D_i dx_i` and `Matrix.IsLeastSquaresSol D_iᵀ`. -/
theorem forall_sfomRowObjective_le_iff_isLeastSquaresSol [DecidableEq κ] (D_i : Matrix κ τ ℝ)
    (dx_i : τ → ℝ) (β : κ → ℝ) :
    (∀ β' : κ → ℝ, sfomRowObjective D_i dx_i β ≤ sfomRowObjective D_i dx_i β') ↔
      D_iᵀ.IsLeastSquaresSol (WithLp.toLp 2 dx_i) (WithLp.toLp 2 β) := by
  have hlin (v : κ → ℝ) : D_iᵀ.toEuclideanLin (WithLp.toLp 2 v) - WithLp.toLp 2 dx_i =
      WithLp.toLp 2 (D_iᵀ *ᵥ v - dx_i) := WithLp.ofLp_injective 2 rfl
  rw [Matrix.isLeastSquaresSol_iff]; refine ⟨fun h y ↦ ?_, fun h β' ↦ ?_⟩
  · have hy := h y.ofLp
    rw [sfomRowObjective_def, sfomRowObjective_def, ← hlin β, ← hlin y.ofLp,
      WithLp.toLp_ofLp] at hy
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy
  · rw [sfomRowObjective_def, sfomRowObjective_def, ← hlin β, ← hlin β']
    exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 β')) 2

/-- Normal-equation characterization `(D_i * D_iᵀ) *ᵥ β = D_i *ᵥ dx_i` of `sfomRowObjective`. -/
theorem forall_sfomRowObjective_le_iff_normal_eq (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ)
    (β : κ → ℝ) :
    (∀ β' : κ → ℝ, sfomRowObjective D_i dx_i β ≤ sfomRowObjective D_i dx_i β') ↔
      (D_i * D_iᵀ) *ᵥ β = D_i *ᵥ dx_i := by
  classical
  rw [forall_sfomRowObjective_le_iff_isLeastSquaresSol, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- Universal Moore–Penrose optimality of `(D_iᵀ).pinv *ᵥ dx_i` for `sfomRowObjective`. -/
theorem sfomRowObjective_pinv_mulVec_le (D_i : Matrix κ τ ℝ) (dx_i : τ → ℝ) (β' : κ → ℝ) :
    sfomRowObjective D_i dx_i ((D_iᵀ).pinv *ᵥ dx_i) ≤ sfomRowObjective D_i dx_i β' := by
  classical exact (forall_sfomRowObjective_le_iff_isLeastSquaresSol D_i dx_i
    ((D_iᵀ).pinv *ᵥ dx_i)).mpr (Matrix.isLeastSquaresSol_pinv D_iᵀ (WithLp.toLp 2 dx_i)) β'

/-- Uniqueness of the Moore–Penrose rowwise estimator under `Function.Injective D_iᵀ.mulVec`. -/
theorem forall_sfomRowObjective_le_iff_eq_pinv_mulVec {D_i : Matrix κ τ ℝ}
    (hD : Function.Injective D_iᵀ.mulVec) (dx_i : τ → ℝ) (β : κ → ℝ) :
    (∀ β' : κ → ℝ, sfomRowObjective D_i dx_i β ≤ sfomRowObjective D_i dx_i β') ↔
      β = (D_iᵀ).pinv *ᵥ dx_i := by
  refine ⟨fun hβ ↦ ?_, fun h ↦ h ▸ sfomRowObjective_pinv_mulVec_le D_i dx_i⟩
  classical
  have hproj := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    ((forall_sfomRowObjective_le_iff_isLeastSquaresSol D_i dx_i β).mp hβ)
  exact hD <| by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec] using congrArg (WithLp.ofLp (p := 2)) hproj

/-- Closed-form normal-equation formula `(D_iᵀ).pinv *ᵥ dx_i = (D_i * D_iᵀ)⁻¹ *ᵥ (D_i *ᵥ dx_i)`
under `Function.Injective D_iᵀ.mulVec`. -/
theorem pinv_transpose_mulVec_eq_inv_mulVec [DecidableEq κ] {D_i : Matrix κ τ ℝ}
    (hD : Function.Injective D_iᵀ.mulVec) (dx_i : τ → ℝ) :
    (D_iᵀ).pinv *ᵥ dx_i = (D_i * D_iᵀ)⁻¹ *ᵥ (D_i *ᵥ dx_i) := by
  rw [Matrix.pinv_eq_of_mulVec_injective hD, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec]

/-- Closed-form uniqueness `(D_i * D_iᵀ)⁻¹ *ᵥ (D_i *ᵥ dx_i)` under full row rank of `D_i`. -/
theorem forall_sfomRowObjective_le_iff_eq_closed_form [DecidableEq κ] {D_i : Matrix κ τ ℝ}
    (hD : Function.Injective D_iᵀ.mulVec) (dx_i : τ → ℝ) (β : κ → ℝ) :
    (∀ β' : κ → ℝ, sfomRowObjective D_i dx_i β ≤ sfomRowObjective D_i dx_i β') ↔
      β = (D_i * D_iᵀ)⁻¹ *ᵥ (D_i *ᵥ dx_i) := by
  rw [forall_sfomRowObjective_le_iff_eq_pinv_mulVec hD, pinv_transpose_mulVec_eq_inv_mulVec hD]
/-- Existence and uniqueness of the `sfomRowObjective` minimizer under full row rank of `D_i`. -/
theorem existsUnique_sfomRowObjective_minimizer {D_i : Matrix κ τ ℝ}
    (hD : Function.Injective D_iᵀ.mulVec) (dx_i : τ → ℝ) :
    ∃! β : κ → ℝ, ∀ β' : κ → ℝ, sfomRowObjective D_i dx_i β ≤ sfomRowObjective D_i dx_i β' :=
  ⟨(D_iᵀ).pinv *ᵥ dx_i, sfomRowObjective_pinv_mulVec_le D_i dx_i,
    fun β hβ ↦ (forall_sfomRowObjective_le_iff_eq_pinv_mulVec hD dx_i β).mp hβ⟩
end RowwiseLeastSquares

section DecouplingAndRecovery
variable {n k τ : Type*} [Fintype n] [Fintype k]
  {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ}
  {X : Matrix n τ ℝ} {U : Matrix k τ ℝ} {dX : Matrix n τ ℝ}

/-- Exact linear factorization `(sfomDesign Q_i L_i X U)ᵀ *ᵥ sfomStencilVec ... = dX i`. -/
theorem transpose_sfomDesign_mulVec_sfomStencilVec {i : n} {Q_i : Finset n} {L_i : Finset k}
    (hA : ∀ j ∉ Q_i, A i j = 0) (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0)
    (hdX : ∀ s : τ, dX i s = quadVectorField A H B c (X.col s) (U.col s) i) :
    (sfomDesign Q_i L_i X U)ᵀ *ᵥ sfomStencilVec Q_i L_i A H B c i = dX i := by
  ext s; rw [transpose_sfomDesign_mulVec_apply, hdX s,
    quadVectorField_apply_eq_sfomFeatureVec_dotProduct c (X.col s) (U.col s) hA hH hB]

variable [Fintype τ]
/-- Global-to-rowwise decomposition of `opInfObjective` for `(Q, quadSupport ∘ Q, L)`-sparse FOM. -/
theorem opInfObjective_eq_sum_sfomRowObjective {Q : n → Finset n} {L : n → Finset k}
    (c : n → ℝ) (X : Matrix n τ ℝ) (U : Matrix k τ ℝ) (dX : Matrix n τ ℝ)
    (hA : ∀ i : n, ∀ j ∉ Q i, A i j = 0) (hH : ∀ i : n, ∀ p ∉ quadSupport (Q i), H i p = 0)
    (hB : ∀ i : n, ∀ l ∉ L i, B i l = 0) :
    opInfObjective (opInfOperator A H B c) (opInfDesign X U) dX =
      ∑ i : n, sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i)
        (sfomStencilVec (Q i) (L i) A H B c i) := by
  rw [opInfObjective_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sfomRowObjective_eq_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcol := congrFun (col_opInfOperator_mul_opInfDesign A H B c X U s) i
  simp only [Matrix.col_apply] at hcol
  rw [Matrix.sub_apply, hcol,
    quadVectorField_apply_eq_sfomFeatureVec_dotProduct c (X.col s) (U.col s) (hA i) (hH i) (hB i),
    sfomDesign_col, dotProduct_comm]
/-- Evaluating `opInfObjective` on sparse operators assembled from `β` sums `sfomRowObjective`. -/
theorem opInfObjective_assembleSfom_eq_sum_sfomRowObjective (Q : n → Finset n)
    (L : n → Finset k) (β : ∀ i : n, SfomIdx (Q i) (L i) → ℝ)
    (X : Matrix n τ ℝ) (U : Matrix k τ ℝ) (dX : Matrix n τ ℝ) :
    opInfObjective (opInfOperator (assembleSfomLinear Q β) (assembleSfomQuad Q β)
        (assembleSfomInput L β) (assembleSfomConst β)) (opInfDesign X U) dX =
      ∑ i : n, sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i) (β i) := by
  rw [opInfObjective_eq_sum_sfomRowObjective
    (A := assembleSfomLinear Q β) (H := assembleSfomQuad Q β) (B := assembleSfomInput L β)
    (assembleSfomConst β) X U dX (assembleSfomLinear_mem_sparsitySubmodule Q β)
    (assembleSfomQuad_mem_sparsitySubmodule Q β) (assembleSfomInput_mem_sparsitySubmodule L β)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sfomStencilVec_assemble]

/-- **Global-to-rowwise sparse decoupling**: minimizing `opInfObjective` over `(Q, quadSupport ∘ Q,
L)`-sparse operators is equivalent to independently minimizing `sfomRowObjective` for each `i`. -/
theorem forall_sparse_opInfObjective_le_iff_forall_sfomRowObjective_le
    {Q : n → Finset n} {L : n → Finset k} (c : n → ℝ)
    (X : Matrix n τ ℝ) (U : Matrix k τ ℝ) (dX : Matrix n τ ℝ)
    (hA : ∀ i : n, ∀ j ∉ Q i, A i j = 0) (hH : ∀ i : n, ∀ p ∉ quadSupport (Q i), H i p = 0)
    (hB : ∀ i : n, ∀ l ∉ L i, B i l = 0) :
    (∀ (A' : Matrix n n ℝ) (H' : Matrix n (n × n) ℝ) (B' : Matrix n k ℝ) (c' : n → ℝ),
        (∀ i : n, ∀ j ∉ Q i, A' i j = 0) → (∀ i : n, ∀ p ∉ quadSupport (Q i), H' i p = 0) →
        (∀ i : n, ∀ l ∉ L i, B' i l = 0) →
        opInfObjective (opInfOperator A H B c) (opInfDesign X U) dX ≤
          opInfObjective (opInfOperator A' H' B' c') (opInfDesign X U) dX) ↔
      ∀ (i : n) (β'_i : SfomIdx (Q i) (L i) → ℝ),
        sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i)
            (sfomStencilVec (Q i) (L i) A H B c i) ≤
          sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i) β'_i := by
  constructor
  · intro hglob i₀ β'_i₀; classical
    let β₀ : ∀ i : n, SfomIdx (Q i) (L i) → ℝ := fun i ↦ sfomStencilVec (Q i) (L i) A H B c i
    let β' : ∀ i : n, SfomIdx (Q i) (L i) → ℝ := Function.update β₀ i₀ β'_i₀
    have hle := hglob (assembleSfomLinear Q β') (assembleSfomQuad Q β')
      (assembleSfomInput L β') (assembleSfomConst β')
      (assembleSfomLinear_mem_sparsitySubmodule Q β') (assembleSfomQuad_mem_sparsitySubmodule Q β')
      (assembleSfomInput_mem_sparsitySubmodule L β')
    rw [opInfObjective_eq_sum_sfomRowObjective c X U dX hA hH hB,
      opInfObjective_assembleSfom_eq_sum_sfomRowObjective Q L β' X U dX] at hle
    have herase : ∑ i ∈ Finset.univ.erase i₀,
        sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i) (β' i) =
      ∑ i ∈ Finset.univ.erase i₀, sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i) (β₀ i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        dsimp only [β']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ (fun i ↦
      sfomRowObjective (sfomDesign (Q i) (L i) X U) (dX i) (β' i)) (Finset.mem_univ i₀), herase]
      at hle
    dsimp only [β', β₀] at hle; rw [Function.update_self] at hle; linarith
  · intro hrow A' H' B' c' hA' hH' hB'
    rw [opInfObjective_eq_sum_sfomRowObjective c X U dX hA hH hB,
      opInfObjective_eq_sum_sfomRowObjective c' X U dX hA' hH' hB']
    exact Finset.sum_le_sum fun i _ ↦ hrow i (sfomStencilVec (Q i) (L i) A' H' B' c' i)
/-- `sfomRowObjective` vanishes at `sfomStencilVec` under exact sparse FOM derivative data. -/
theorem sfomRowObjective_sfomStencilVec_eq_zero {i : n} {Q_i : Finset n} {L_i : Finset k}
    (hA : ∀ j ∉ Q_i, A i j = 0) (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0)
    (hdX : ∀ s : τ, dX i s = quadVectorField A H B c (X.col s) (U.col s) i) :
    sfomRowObjective (sfomDesign Q_i L_i X U) (dX i) (sfomStencilVec Q_i L_i A H B c i) = 0 :=
  sfomRowObjective_eq_zero_iff.mpr (transpose_sfomDesign_mulVec_sfomStencilVec hA hH hB hdX)
/-- **Exact non-intrusive stencil recovery** under full row rank of `sfomDesign Q_i L_i X U`. -/
theorem forall_sfomRowObjective_le_iff_eq_sfomStencilVec {i : n} {Q_i : Finset n} {L_i : Finset k}
    (hA : ∀ j ∉ Q_i, A i j = 0) (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0)
    (hdX : ∀ s : τ, dX i s = quadVectorField A H B c (X.col s) (U.col s) i)
    (hD : Function.Injective (sfomDesign Q_i L_i X U)ᵀ.mulVec) (β : SfomIdx Q_i L_i → ℝ) :
    (∀ β' : SfomIdx Q_i L_i → ℝ, sfomRowObjective (sfomDesign Q_i L_i X U) (dX i) β ≤
        sfomRowObjective (sfomDesign Q_i L_i X U) (dX i) β') ↔
      β = sfomStencilVec Q_i L_i A H B c i := by
  let β_true := sfomStencilVec Q_i L_i A H B c i
  have htrue_eq : β_true = ((sfomDesign Q_i L_i X U)ᵀ).pinv *ᵥ dX i :=
    (forall_sfomRowObjective_le_iff_eq_pinv_mulVec hD (dX i) β_true).mp fun β' ↦ by
      rw [sfomRowObjective_sfomStencilVec_eq_zero hA hH hB hdX]
      exact sfomRowObjective_nonneg _ _ β'
  rw [forall_sfomRowObjective_le_iff_eq_pinv_mulVec hD (dX i) β, ← htrue_eq]
/-- Moore–Penrose exact stencil recovery under full row rank of `sfomDesign Q_i L_i X U`. -/
theorem pinv_sfomDesign_mulVec_eq_sfomStencilVec {i : n} {Q_i : Finset n} {L_i : Finset k}
    (hA : ∀ j ∉ Q_i, A i j = 0) (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0)
    (hdX : ∀ s : τ, dX i s = quadVectorField A H B c (X.col s) (U.col s) i)
    (hD : Function.Injective (sfomDesign Q_i L_i X U)ᵀ.mulVec) :
    ((sfomDesign Q_i L_i X U)ᵀ).pinv *ᵥ dX i = sfomStencilVec Q_i L_i A H B c i :=
  (forall_sfomRowObjective_le_iff_eq_sfomStencilVec hA hH hB hdX hD _).mp
    (sfomRowObjective_pinv_mulVec_le (sfomDesign Q_i L_i X U) (dX i))
/-- Closed-form normal-equation exact stencil recovery under full row rank of `sfomDesign`. -/
theorem closed_form_sfomDesign_eq_sfomStencilVec [DecidableEq n] [DecidableEq k] {i : n}
    {Q_i : Finset n} {L_i : Finset k} (hA : ∀ j ∉ Q_i, A i j = 0)
    (hH : ∀ p ∉ quadSupport Q_i, H i p = 0) (hB : ∀ l ∉ L_i, B i l = 0)
    (hdX : ∀ s : τ, dX i s = quadVectorField A H B c (X.col s) (U.col s) i)
    (hD : Function.Injective (sfomDesign Q_i L_i X U)ᵀ.mulVec) :
    (sfomDesign Q_i L_i X U * (sfomDesign Q_i L_i X U)ᵀ)⁻¹ *ᵥ (sfomDesign Q_i L_i X U *ᵥ dX i) =
      sfomStencilVec Q_i L_i A H B c i := by
  rw [← pinv_transpose_mulVec_eq_inv_mulVec hD (dX i)]
  exact pinv_sfomDesign_mulVec_eq_sfomStencilVec hA hH hB hdX hD
/-- **Global sparse operator recovery** by assembling the rowwise Moore–Penrose estimators. -/
theorem assembleSfom_pinv_eq_operators {Q : n → Finset n} {L : n → Finset k}
    (hA : ∀ i : n, ∀ j ∉ Q i, A i j = 0) (hH : ∀ i : n, ∀ p ∉ quadSupport (Q i), H i p = 0)
    (hB : ∀ i : n, ∀ l ∉ L i, B i l = 0)
    (hdX : ∀ s : τ, dX.col s = quadVectorField A H B c (X.col s) (U.col s))
    (hD : ∀ i : n, Function.Injective (sfomDesign (Q i) (L i) X U)ᵀ.mulVec) :
    let βHat : ∀ i : n, SfomIdx (Q i) (L i) → ℝ :=
      fun i ↦ ((sfomDesign (Q i) (L i) X U)ᵀ).pinv *ᵥ dX i
    assembleSfomLinear Q βHat = A ∧ assembleSfomQuad Q βHat = H ∧
      assembleSfomInput L βHat = B ∧ assembleSfomConst βHat = c := by
  intro βHat
  have hβ : βHat = fun i ↦ sfomStencilVec (Q i) (L i) A H B c i := funext fun i ↦
    pinv_sfomDesign_mulVec_eq_sfomStencilVec (hA i) (hH i) (hB i)
      (fun s ↦ congrFun (hdX s) i) (hD i)
  rw [hβ]; exact ⟨assembleSfomLinear_sfomStencilVec Q L H B c hA,
    assembleSfomQuad_sfomStencilVec Q L A B c hH, assembleSfomInput_sfomStencilVec Q L A H c hB,
    assembleSfomConst_sfomStencilVec Q L A H B c⟩
end DecouplingAndRecovery

/-! ### 4. Uniform-mesh multi-DOF concatenation and out-of-span prediction reachability -/

section UniformMeshConcatenation
variable {ι κ τ : Type*}
/-- Horizontal concatenation of local design matrices `D : ι → Matrix κ τ ℝ` on `M : Finset ι`. -/
def concatDesign (M : Finset ι) (D : ι → Matrix κ τ ℝ) : Matrix κ (M × τ) ℝ :=
  Matrix.of fun idx p ↦ D p.1.1 idx p.2
/-- Definitional expansion of `Papers.«arxiv-2501.04400».concatDesign`. -/
theorem concatDesign_def (M : Finset ι) (D : ι → Matrix κ τ ℝ) :
    concatDesign M D = Matrix.of fun idx p ↦ D p.1.1 idx p.2 := rfl
/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».concatDesign`. -/
@[simp, grind =] theorem concatDesign_apply (M : Finset ι) (D : ι → Matrix κ τ ℝ)
    (idx : κ) (p : M × τ) : concatDesign M D idx p = D p.1.1 idx p.2 := rfl
/-- Column extraction on `Papers.«arxiv-2501.04400».concatDesign`. -/
@[simp, grind =] theorem concatDesign_col (M : Finset ι) (D : ι → Matrix κ τ ℝ) (p : M × τ) :
    (concatDesign M D).col p = (D p.1.1).col p.2 := rfl
/-- Concatenated time-derivative target vector `M × τ → ℝ` across `M : Finset ι`. -/
def concatDeriv (M : Finset ι) (dx : ι → τ → ℝ) : M × τ → ℝ := fun p ↦ dx p.1.1 p.2
/-- Definitional expansion of `Papers.«arxiv-2501.04400».concatDeriv`. -/
theorem concatDeriv_def (M : Finset ι) (dx : ι → τ → ℝ) :
    concatDeriv M dx = fun p ↦ dx p.1.1 p.2 := rfl
/-- Coordinate evaluation of `Papers.«arxiv-2501.04400».concatDeriv`. -/
@[simp, grind =] theorem concatDeriv_apply (M : Finset ι) (dx : ι → τ → ℝ) (p : M × τ) :
    concatDeriv M dx p = dx p.1.1 p.2 := rfl
/-- The Gram matrix `concatDesign M D * (concatDesign M D)ᵀ` equals `∑ i ∈ M, D i * (D i)ᵀ`. -/
theorem concatDesign_mul_transpose [Fintype τ] (M : Finset ι) (D : ι → Matrix κ τ ℝ) :
    concatDesign M D * (concatDesign M D)ᵀ = ∑ i ∈ M, D i * (D i)ᵀ := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, concatDesign_apply,
    Fintype.sum_prod_type, Matrix.sum_apply, ← Finset.sum_coe_sort M]
/-- `concatDesign M D *ᵥ concatDeriv M dx` equals `∑ i ∈ M, D i *ᵥ dx i`. -/
theorem concatDesign_mulVec_concatDeriv [Fintype τ] (M : Finset ι) (D : ι → Matrix κ τ ℝ)
    (dx : ι → τ → ℝ) : concatDesign M D *ᵥ concatDeriv M dx = ∑ i ∈ M, D i *ᵥ dx i := by
  ext a; simp only [Matrix.mulVec, dotProduct, concatDesign_apply, concatDeriv_apply,
    Fintype.sum_prod_type, Finset.sum_apply, ← Finset.sum_coe_sort M]
/-- `sfomRowObjective` on `(concatDesign M D, concatDeriv M dx)` sums `sfomRowObjective`. -/
theorem sfomRowObjective_concatDesign [Fintype κ] [Fintype τ] (M : Finset ι)
    (D : ι → Matrix κ τ ℝ) (dx : ι → τ → ℝ) (β : κ → ℝ) :
    sfomRowObjective (concatDesign M D) (concatDeriv M dx) β =
      ∑ i ∈ M, sfomRowObjective (D i) (dx i) β := by
  rw [sfomRowObjective_eq_sum, Fintype.sum_prod_type, ← Finset.sum_coe_sort M]
  exact Finset.sum_congr rfl fun i _ ↦ (sfomRowObjective_eq_sum (D i) (dx i) β).symm
/-- Normal-equation characterization `(∑ i ∈ M, D i * (D i)ᵀ) *ᵥ β = ∑ i ∈ M, D i *ᵥ dx i`. -/
theorem forall_sum_sfomRowObjective_le_iff_normal_eq [Fintype κ] [Fintype τ] (M : Finset ι)
    (D : ι → Matrix κ τ ℝ) (dx : ι → τ → ℝ) (β : κ → ℝ) :
    (∀ β' : κ → ℝ, (∑ i ∈ M, sfomRowObjective (D i) (dx i) β) ≤
        ∑ i ∈ M, sfomRowObjective (D i) (dx i) β') ↔
      (∑ i ∈ M, D i * (D i)ᵀ) *ᵥ β = ∑ i ∈ M, D i *ᵥ dx i := by
  simp_rw [← sfomRowObjective_concatDesign, ← concatDesign_mul_transpose,
    ← concatDesign_mulVec_concatDeriv]
  exact forall_sfomRowObjective_le_iff_normal_eq (concatDesign M D) (concatDeriv M dx) β
private lemma concatDesign_injective_of_isUnit [Fintype κ] [Fintype τ] [DecidableEq κ]
    {M : Finset ι} {D : ι → Matrix κ τ ℝ} (hG : IsUnit (∑ i ∈ M, D i * (D i)ᵀ)) :
    Function.Injective (concatDesign M D)ᵀ.mulVec := by
  rwa [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    concatDesign_mul_transpose]
/-- **Uniform-mesh common-stencil recovery** when `∑ i ∈ M, D i * (D i)ᵀ` is invertible. -/
theorem forall_sum_sfomRowObjective_le_iff_eq_common [Fintype κ] [Fintype τ] [DecidableEq κ]
    {M : Finset ι} {D : ι → Matrix κ τ ℝ} {dx : ι → τ → ℝ} {β_common : κ → ℝ}
    (hdx : ∀ i ∈ M, dx i = (D i)ᵀ *ᵥ β_common) (hG : IsUnit (∑ i ∈ M, D i * (D i)ᵀ)) (β : κ → ℝ) :
    (∀ β' : κ → ℝ, (∑ i ∈ M, sfomRowObjective (D i) (dx i) β) ≤
        ∑ i ∈ M, sfomRowObjective (D i) (dx i) β') ↔ β = β_common := by
  have hinj := concatDesign_injective_of_isUnit hG
  have hzero : sfomRowObjective (concatDesign M D) (concatDeriv M dx) β_common = 0 := by
    rw [sfomRowObjective_eq_zero_iff]; ext ⟨⟨i, hi⟩, s⟩
    simpa [Matrix.mulVec, dotProduct, concatDesign_apply, concatDeriv_apply] using
      congrFun (hdx i hi).symm s
  have hcommon_eq : β_common = ((concatDesign M D)ᵀ).pinv *ᵥ concatDeriv M dx :=
    (forall_sfomRowObjective_le_iff_eq_pinv_mulVec hinj (concatDeriv M dx) β_common).mp
      fun β' ↦ hzero ▸ sfomRowObjective_nonneg _ _ β'
  simp_rw [← sfomRowObjective_concatDesign]
  rw [forall_sfomRowObjective_le_iff_eq_pinv_mulVec hinj (concatDeriv M dx) β, ← hcommon_eq]
/-- Closed-form normal-equation recovery `(∑ i ∈ M, D i * (D i)ᵀ)⁻¹ *ᵥ (∑ i ∈ M, D i *ᵥ dx i) =
β_common` under `∀ i ∈ M, dx i = (D i)ᵀ *ᵥ β_common` and `IsUnit (∑ i ∈ M, D i * (D i)ᵀ)`. -/
theorem closed_form_sum_sfomRowObjective_eq_common [Fintype κ] [Fintype τ] [DecidableEq κ]
    {M : Finset ι} {D : ι → Matrix κ τ ℝ} {dx : ι → τ → ℝ} {β_common : κ → ℝ}
    (hdx : ∀ i ∈ M, dx i = (D i)ᵀ *ᵥ β_common) (hG : IsUnit (∑ i ∈ M, D i * (D i)ᵀ)) :
    (∑ i ∈ M, D i * (D i)ᵀ)⁻¹ *ᵥ (∑ i ∈ M, D i *ᵥ dx i) = β_common := by
  rw [← concatDesign_mul_transpose, ← concatDesign_mulVec_concatDeriv,
    ← pinv_transpose_mulVec_eq_inv_mulVec (concatDesign_injective_of_isUnit hG)]
  refine (forall_sum_sfomRowObjective_le_iff_eq_common hdx hG _).mp fun β' ↦ ?_
  simp_rw [← sfomRowObjective_concatDesign]
  exact sfomRowObjective_pinv_mulVec_le (concatDesign M D) (concatDeriv M dx) β'
/-- **Multi-DOF concatenation advantage**: rank-deficient single-DOF designs `D i` on `Fin 2`
whose concatenated Gram matrix `∑ i, D i * (D i)ᵀ` is invertible and recovers `β_common`. -/
theorem exists_concatDesign_recovery_of_rank_deficient_rows :
    ∃ (D : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (dx : Fin 2 → Fin 1 → ℝ) (β_common : Fin 2 → ℝ),
      β_common ≠ 0 ∧ (∀ i : Fin 2, ¬ Function.Injective (D i)ᵀ.mulVec) ∧
        (∀ i : Fin 2, dx i = (D i)ᵀ *ᵥ β_common) ∧
        IsUnit (∑ i ∈ (Finset.univ : Finset (Fin 2)), D i * (D i)ᵀ) ∧ ∀ β : Fin 2 → ℝ,
          (∀ β' : Fin 2 → ℝ,
              (∑ i ∈ (Finset.univ : Finset (Fin 2)), sfomRowObjective (D i) (dx i) β) ≤
                ∑ i ∈ (Finset.univ : Finset (Fin 2)), sfomRowObjective (D i) (dx i) β') ↔
            β = β_common := by
  let D : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦ Matrix.of fun idx _ ↦ if idx = i then 1 else 0
  let β_common : Fin 2 → ℝ := ![2, 3]; let dx : Fin 2 → Fin 1 → ℝ := fun i ↦ (D i)ᵀ *ᵥ β_common
  have hnot_inj : ∀ i : Fin 2, ¬ Function.Injective (D i)ᵀ.mulVec := by
    intro i hinj; fin_cases i
    · have hmul : (D 0)ᵀ *ᵥ ![0, 1] = (D 0)ᵀ *ᵥ 0 := by
        ext s; fin_cases s; simp [D, Matrix.mulVec, dotProduct]
      have heq := congrFun (hinj hmul) 1; norm_num at heq
    · have hmul : (D 1)ᵀ *ᵥ ![1, 0] = (D 1)ᵀ *ᵥ 0 := by
        ext s; fin_cases s; simp [D, Matrix.mulVec, dotProduct]
      have heq := congrFun (hinj hmul) 0; norm_num at heq
  have hsum_eq : (∑ i ∈ (Finset.univ : Finset (Fin 2)), D i * (D i)ᵀ) = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [D, Matrix.mul_apply]
  have hG : IsUnit (∑ i ∈ (Finset.univ : Finset (Fin 2)), D i * (D i)ᵀ) := hsum_eq ▸ isUnit_one
  exact ⟨D, dx, β_common, fun h0 ↦ by simpa [β_common] using congrFun h0 0, hnot_inj,
    fun _ ↦ rfl, hG, forall_sum_sfomRowObjective_le_iff_eq_common (fun _ _ ↦ rfl) hG⟩
end UniformMeshConcatenation

section OutOfSpanReachability
/-- **Prediction beyond the training snapshot span**: concrete `Fin 2` sparse FOM whose inferred
sFOM uniquely recovers the true operators from `X` and whose predicted trajectory starts inside
`LinearMap.range X.mulVecLin` yet strictly leaves it for every `t ≠ 0`. -/
theorem exists_sfom_exact_recovery_and_out_of_span_trajectory_fin_two :
    ∃ (Q : Fin 2 → Finset (Fin 2)) (L : Fin 2 → Finset (Fin 0))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 0) ℝ) (c : Fin 2 → ℝ)
      (X : Matrix (Fin 2) (Fin 3) ℝ) (U : Matrix (Fin 0) (Fin 3) ℝ)
      (dX : Matrix (Fin 2) (Fin 3) ℝ) (u : ℝ → Fin 0 → ℝ) (x : ℝ → Fin 2 → ℝ),
      (∀ i : Fin 2, i ∈ Q i) ∧ A ≠ 0 ∧
        (∀ i : Fin 2, ∀ j ∉ Q i, A i j = 0) ∧
        (∀ i : Fin 2, ∀ p ∉ quadSupport (Q i), H i p = 0) ∧
        (∀ i : Fin 2, ∀ l ∉ L i, B i l = 0) ∧
        (∀ s : Fin 3, dX.col s = quadVectorField A H B c (X.col s) (U.col s)) ∧
        (∀ i : Fin 2, Function.Injective (sfomDesign (Q i) (L i) X U)ᵀ.mulVec) ∧
        (let βHat := fun i ↦ ((sfomDesign (Q i) (L i) X U)ᵀ).pinv *ᵥ dX i;
          assembleSfomLinear Q βHat = A ∧ assembleSfomQuad Q βHat = H ∧
            assembleSfomInput L βHat = B ∧ assembleSfomConst βHat = c ∧
            IsQuadTrajectoryOn (assembleSfomLinear Q βHat) (assembleSfomQuad Q βHat)
              (assembleSfomInput L βHat) (assembleSfomConst βHat) u x Set.univ) ∧
        x 0 ∈ LinearMap.range X.mulVecLin ∧
        ∀ t : ℝ, t ≠ 0 →
          x t ∉ LinearMap.range X.mulVecLin ∧
            ∀ {r : Type*} [Fintype r] [DecidableEq r] {V : Matrix (Fin 2) r ℝ},
              V.IsUnitaryCols → LinearMap.range V.mulVecLin ≤ LinearMap.range X.mulVecLin →
              ∃ δ : ℝ, 0 < δ ∧ ∀ xHat : r → ℝ, δ ≤ ‖WithLp.toLp 2 (x t - V *ᵥ xHat)‖ := by
  let Q : Fin 2 → Finset (Fin 2) := fun i ↦ {i}; let L : Fin 2 → Finset (Fin 0) := fun _ ↦ ∅
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 2) else 0
  let H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := 0; let B : Matrix (Fin 2) (Fin 0) ℝ := 0
  let c : Fin 2 → ℝ := 0; let U : Matrix (Fin 0) (Fin 3) ℝ := 0; let u : ℝ → Fin 0 → ℝ := 0
  let X : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun _ s ↦ if s = 1 then 1 else if s = 2 then -1 else 0
  let dX : Matrix (Fin 2) (Fin 3) ℝ :=
    snapshotMatrix fun s ↦ quadVectorField A H B c (X.col s) (U.col s)
  let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then Real.exp t else Real.exp (2 * t)
  have hA_supp : ∀ i : Fin 2, ∀ j ∉ Q i, A i j = 0 := fun i j hj ↦ by
    simp [A, show i ≠ j from fun h ↦ hj (h ▸ Finset.mem_singleton_self i)]
  have hH_supp : ∀ i : Fin 2, ∀ p ∉ quadSupport (Q i), H i p = 0 := fun _ _ _ ↦ rfl
  have hB_supp : ∀ i : Fin 2, ∀ l ∉ L i, B i l = 0 := fun _ l _ ↦ Fin.elim0 l
  have hdX : ∀ s : Fin 3, dX.col s = quadVectorField A H B c (X.col s) (U.col s) := fun _ ↦ rfl
  have hD : ∀ i : Fin 2, Function.Injective (sfomDesign (Q i) (L i) X U)ᵀ.mulVec := by
    intro i w₁ w₂ hw; let d := w₁ - w₂
    have hs (s : Fin 3) : ((sfomDesign (Q i) (L i) X U)ᵀ *ᵥ d) s = 0 :=
      congrFun (by rw [Matrix.mulVec_sub, hw, sub_self] : (sfomDesign (Q i) (L i) X U)ᵀ *ᵥ d = 0) s
    have hd_const : d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Q, L, X, U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type] using hs 0
    have h1 : d (Sum.inl (Sum.inl default)) + d (Sum.inl (Sum.inr (default, default))) +
        d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Q, L, X, U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type] using hs 1
    have h2 : -d (Sum.inl (Sum.inl default)) + d (Sum.inl (Sum.inr (default, default))) +
        d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Q, L, X, U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type] using hs 2
    ext idx
    have hd0 : d idx = 0 := by
      rcases idx with (j | ⟨q₁, q₂⟩) | (⟨l, _⟩ | u₀)
      · rw [Subsingleton.elim j default]; linarith
      · rw [Subsingleton.elim q₁ default, Subsingleton.elim q₂ default]; linarith
      · exact Fin.elim0 l
      · cases u₀; exact hd_const
    exact sub_eq_zero.mp hd0
  have hrec := assembleSfom_pinv_eq_operators hA_supp hH_supp hB_supp hdX hD
  have htraj : IsQuadTrajectoryOn A H B c u x Set.univ := by
    rw [isQuadTrajectoryOn_zero_iff_isLinearTrajectoryOn, isLinearTrajectoryOn_iff]
    intro t _ i; fin_cases i
    · have h0 : (A *ᵥ x t) 0 = Real.exp t := by simp [A, x, Matrix.mulVec, dotProduct]
      change HasDerivAt (fun s ↦ Real.exp s) ((A *ᵥ x t) 0) t; rw [h0]; exact Real.hasDerivAt_exp t
    · have h1 : (A *ᵥ x t) 1 = Real.exp (2 * t) * 2 := by
        simp [A, x, Matrix.mulVec, dotProduct, mul_comm]
      change HasDerivAt (fun s ↦ Real.exp (2 * s)) ((A *ᵥ x t) 1) t
      rw [h1]; simpa [mul_one] using ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hx0_mem : x 0 ∈ LinearMap.range X.mulVecLin := ⟨![0, 1, 0], by
    ext i; fin_cases i <;> simp [X, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hx_out : ∀ t : ℝ, t ≠ 0 → x t ∉ LinearMap.range X.mulVecLin := fun t ht ⟨w, hw⟩ ↦ by
    have hX_eq : (X *ᵥ w) 0 = (X *ᵥ w) 1 := rfl
    rw [Matrix.mulVecLin_apply] at hw
    have hx_eq : x t 0 = x t 1 := by rw [← hw, hX_eq]
    have ht_eq : t = 2 * t := Real.exp_injective (by simpa [x] using hx_eq)
    exact ht (by linarith)
  refine ⟨Q, L, A, H, B, c, X, U, dX, u, x, fun i ↦ Finset.mem_singleton_self i,
    fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0,
    hA_supp, hH_supp, hB_supp, hdX, hD, ?_, hx0_mem, fun t ht ↦ ⟨hx_out t ht, fun hV hspan ↦
      exists_pos_lower_bound_of_not_mem_range hV fun hmem ↦ hx_out t ht (hspan hmem)⟩⟩
  rcases hrec with ⟨hA_eq, hH_eq, hB_eq, hc_eq⟩
  exact ⟨hA_eq, hH_eq, hB_eq, hc_eq, by rwa [hA_eq, hH_eq, hB_eq, hc_eq]⟩
end OutOfSpanReachability

end Papers.arxiv_2501_04400
