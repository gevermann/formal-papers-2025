module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan S. Mihai, Florin Stoican,
Martin Monnigmann, Bogdan D. Ciubotaru, "Explicit MPC for the constrained zonotope case with
low-rank matrix updates", arXiv:2511.02433 (v2), https://arxiv.org/abs/2511.02433.
Original paper copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PermutedGrevilleUpdate
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Low-Rank Matrix, Null-Space, and Pseudoinverse Updates for Constrained Zonotope Explicit MPC

Formalizes Section 4.2 of Stefan S. Mihai, Florin Stoican, Martin Monnigmann, and Bogdan D.
Ciubotaru, *Explicit MPC for the constrained zonotope case with low-rank matrix updates*
(`arXiv:2511.02433v2`), inside `namespace Papers.arxiv_2511_02433`, reusing
`PaperLib.LinearAlgebra.Matrix.PermutedGrevilleUpdate` and
`PaperLib.LinearAlgebra.Matrix.Woodbury`.

## Main declarations

* **Iterative null-space intersection update (Lemma 4.3, Eq. (61))**:
  `mulVec_eq_zero_and_dotProduct_eq_zero_iff_exists`,
  `range_mul_eq_ker_inter_of_range_eq_ker`, `mulVec_mul_injective`,
  `range_mul_eq_ker_inter_fromRows`.
* **Sparse hyperplane kernel basis (Lemma 4.4)**:
  `sparseKernelRow`, `sparseKernelMatrix`, `submatrix_succAbove_sparseKernelMatrix`,
  `mulVec_sparseKernelMatrix_succAbove`, `mulVec_sparseKernelMatrix_self`,
  `mulVec_sparseKernelMatrix_injective`, `linearIndependent_cols_sparseKernelMatrix`,
  `vecMul_sparseKernelMatrix_eq_zero`, `dotProduct_mulVec_sparseKernelMatrix_eq_zero`,
  `dotProduct_eq_zero_iff_eq_mulVec_sparseKernelMatrix`,
  `dotProduct_eq_zero_iff_exists_sparseKernelMatrix`, `mul_sparseKernelMatrix_apply`,
  `range_mul_sparseKernelMatrix_eq_ker_inter`,
  `range_mul_sparseKernelMatrix_eq_ker_inter_fromRows`,
  `mulVec_mul_sparseKernelMatrix_injective`.
* **Rank-two KKT inverse update (Proposition 4.5, Remark 4.7, Eqs. (62)–(64))**:
  `rowPermMatrix`, `kktUpdateU`, `kktUpdateW`, `add_kktUpdateU_mul_kktUpdateW_apply_inl_self`,
  `add_kktUpdateU_mul_kktUpdateW_apply_inl_succAbove`, `add_kktUpdateU_mul_kktUpdateW_apply_inr`,
  `transpose_mul_sparseKernelMatrix_mul_apply`, `isUnit_rowPermMatrix_mul_add_mul_iff`,
  `inv_rowPermMatrix_mul_add_mul`, `kktBlockMatrix`, `kktSquareMatrix`, `insertZeroRowEquiv`,
  `insertActiveEquiv`, `kktRowPermEquiv`, `kktBlockMatrix_appendRow_eq`, `kktSquarePerm`,
  `kktSquareMatrix_appendRow_eq`, `isUnit_kktSquareMatrix_appendRow_iff`,
  `inv_kktSquareMatrix_appendRow`.
* **Permuted Greville pseudoinverse update (Remark 4.8, Eq. (66))**:
  `appendColEquiv`, `pinv_czMatrixT_insert_sum`, `pinv_czMatrixT_insert_fin`,
  `grevilleBTol_czMatrixT_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02433

open Matrix

/-! ### 1. Iterative null-space intersection update -/

section NullUpdate

/-- When `range Z = ker Tᵀ`, `z ∈ ker Tᵀ` and `y ⬝ᵥ z = 0` iff `z = Z *ᵥ v` with
`(y ᵥ* Z) ⬝ᵥ v = 0`. -/
theorem mulVec_eq_zero_and_dotProduct_eq_zero_iff_exists {D κ d : Type*}
    [Fintype D] [Fintype d] {T : Matrix D κ ℝ} {Z : Matrix D d ℝ}
    (hZ : ∀ z : D → ℝ, Tᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, Z *ᵥ v = z) (y z : D → ℝ) :
    (Tᵀ *ᵥ z = 0 ∧ y ⬝ᵥ z = 0) ↔ ∃ v : d → ℝ, (y ᵥ* Z) ⬝ᵥ v = 0 ∧ z = Z *ᵥ v := by
  constructor
  · rintro ⟨hzT, hzy⟩
    obtain ⟨v, rfl⟩ := (hZ z).mp hzT
    exact ⟨v, by rw [← dotProduct_mulVec]; exact hzy, rfl⟩
  · rintro ⟨v, hvy, rfl⟩
    exact ⟨(hZ (Z *ᵥ v)).mpr ⟨v, rfl⟩, by rw [dotProduct_mulVec]; exact hvy⟩

/-- If `Z` spans `ker Tᵀ` and `V` spans `ker (y ᵥ* Z)`, then `Z * V` spans
`{z | Tᵀ *ᵥ z = 0 ∧ y ⬝ᵥ z = 0}`. -/
theorem range_mul_eq_ker_inter_of_range_eq_ker {D κ d d' : Type*}
    [Fintype D] [Fintype d] [Fintype d'] {T : Matrix D κ ℝ} {Z : Matrix D d ℝ}
    {V : Matrix d d' ℝ} (hZ : ∀ z : D → ℝ, Tᵀ *ᵥ z = 0 ↔ ∃ v : d → ℝ, Z *ᵥ v = z)
    (y : D → ℝ) (hV : ∀ v : d → ℝ, (y ᵥ* Z) ⬝ᵥ v = 0 ↔ ∃ w : d' → ℝ, V *ᵥ w = v) :
    ∀ z : D → ℝ, (Tᵀ *ᵥ z = 0 ∧ y ⬝ᵥ z = 0) ↔ ∃ w : d' → ℝ, (Z * V) *ᵥ w = z := by
  intro z
  rw [mulVec_eq_zero_and_dotProduct_eq_zero_iff_exists hZ y z]
  constructor
  · rintro ⟨v, hv0, rfl⟩
    obtain ⟨w, rfl⟩ := (hV v).mp hv0
    exact ⟨w, by rw [← mulVec_mulVec]⟩
  · rintro ⟨w, hw⟩
    exact ⟨V *ᵥ w, (hV (V *ᵥ w)).mpr ⟨w, rfl⟩, by rw [← hw, mulVec_mulVec]⟩

/-- Composition of column-injective matrices preserves injectivity of `mulVec`. -/
theorem mulVec_mul_injective {D d d' : Type*} [Fintype d] [Fintype d']
    {Z : Matrix D d ℝ} {V : Matrix d d' ℝ}
    (hZ : Function.Injective Z.mulVec) (hV : Function.Injective V.mulVec) :
    Function.Injective (Z * V).mulVec := fun w₁ w₂ hw ↦
  hV (hZ (by simpa only [mulVec_mulVec] using hw))

/-- Specialization of `range_mul_eq_ker_inter_of_range_eq_ker` to `[FD; YA; y]`. -/
theorem range_mul_eq_ker_inter_fromRows {D nc A d d' : Type*}
    [Fintype D] [Fintype d] [Fintype d']
    {FD : Matrix nc D ℝ} {YA : Matrix A D ℝ} {ZA : Matrix D d ℝ} {V : Matrix d d' ℝ}
    (hZA : ∀ z : D → ℝ, fromRows FD YA *ᵥ z = 0 ↔ ∃ v : d → ℝ, ZA *ᵥ v = z)
    (y : D → ℝ) (hV : ∀ v : d → ℝ, (y ᵥ* ZA) ⬝ᵥ v = 0 ↔ ∃ w : d' → ℝ, V *ᵥ w = v) :
    ∀ z : D → ℝ,
      fromRows FD (fromRows YA (replicateRow Unit y)) *ᵥ z = 0 ↔
        ∃ w : d' → ℝ, (ZA * V) *ᵥ w = z := by
  intro z
  have hker :
      fromRows FD (fromRows YA (replicateRow Unit y)) *ᵥ z = 0 ↔
        (fromRows FD YA)ᵀᵀ *ᵥ z = 0 ∧ y ⬝ᵥ z = 0 := by
    rw [transpose_transpose]
    refine ⟨fun h ↦ ⟨?_, congr_fun h (Sum.inr (Sum.inr ()))⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · ext (r | a)
      · exact congr_fun h (Sum.inl r)
      · exact congr_fun h (Sum.inr (Sum.inl a))
    · ext (r | (a | u))
      · exact congr_fun h1 (Sum.inl r)
      · exact congr_fun h1 (Sum.inr a)
      · exact h2
  rw [hker]
  exact range_mul_eq_ker_inter_of_range_eq_ker
    (T := (fromRows FD YA)ᵀ) (by simpa only [transpose_transpose] using hZA) y hV z

end NullUpdate

/-! ### 2. Sparse basis of the hyperplane kernel `ker(z)` -/

section SparseKernel

/-- Pivot row `k ↦ -z (j.succAbove k) / z j` of the sparse kernel basis matrix. -/
noncomputable def sparseKernelRow {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    Fin d → ℝ :=
  fun k ↦ -z (j.succAbove k) / z j

/-- Definitional unfolding of `sparseKernelRow`. -/
theorem sparseKernelRow_def {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    sparseKernelRow z j = fun k ↦ -z (j.succAbove k) / z j := by
  unfold sparseKernelRow; rfl

/-- Entry evaluation for `sparseKernelRow`. -/
@[simp, grind =]
theorem sparseKernelRow_apply {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (k : Fin d) :
    sparseKernelRow z j k = -z (j.succAbove k) / z j := by
  rw [sparseKernelRow_def]

/-- `(d + 1) × d` sparse kernel matrix `V` for `z : Fin (d + 1) → ℝ` with pivot `j`. -/
noncomputable def sparseKernelMatrix {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    Matrix (Fin (d + 1)) (Fin d) ℝ :=
  Matrix.of fun i k ↦
    if i = j.succAbove k then 1 else if i = j then sparseKernelRow z j k else 0

/-- Definitional unfolding of `sparseKernelMatrix`. -/
theorem sparseKernelMatrix_def {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    sparseKernelMatrix z j =
      Matrix.of fun i k ↦
        if i = j.succAbove k then 1 else if i = j then sparseKernelRow z j k else 0 := by
  unfold sparseKernelMatrix; rfl

/-- Entry formula for `sparseKernelMatrix`. -/
theorem sparseKernelMatrix_apply {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (i : Fin (d + 1)) (k : Fin d) :
    sparseKernelMatrix z j i k =
      if i = j.succAbove k then 1 else if i = j then sparseKernelRow z j k else 0 := by
  rw [sparseKernelMatrix_def]; rfl

/-- Diagonal entry of the non-pivot submatrix of `sparseKernelMatrix`. -/
@[simp, grind =]
theorem sparseKernelMatrix_apply_succAbove {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (k : Fin d) :
    sparseKernelMatrix z j (j.succAbove k) k = 1 := by
  simp [sparseKernelMatrix_def]

/-- Entry in the pivot row `j` of `sparseKernelMatrix`. -/
@[simp, grind =]
theorem sparseKernelMatrix_apply_self {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (k : Fin d) :
    sparseKernelMatrix z j j k = sparseKernelRow z j k := by
  simp [sparseKernelMatrix_def, Fin.ne_succAbove]

/-- Deleting row `j` of `sparseKernelMatrix z j` produces the `d × d` identity matrix. -/
theorem submatrix_succAbove_sparseKernelMatrix {d : ℕ} (z : Fin (d + 1) → ℝ)
    (j : Fin (d + 1)) :
    (sparseKernelMatrix z j).submatrix j.succAbove id = 1 := by
  ext k₁ k₂; simp [sparseKernelMatrix_apply, Matrix.one_apply, Fin.succAbove_ne]

/-- At non-pivot indices `j.succAbove k`, `(sparseKernelMatrix z j *ᵥ w) (j.succAbove k) = w k`. -/
theorem mulVec_sparseKernelMatrix_succAbove {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (w : Fin d → ℝ) (k : Fin d) :
    (sparseKernelMatrix z j *ᵥ w) (j.succAbove k) = w k := by
  have hsub : ((sparseKernelMatrix z j).submatrix j.succAbove id *ᵥ w) k =
      (sparseKernelMatrix z j *ᵥ w) (j.succAbove k) := rfl
  rw [← hsub, submatrix_succAbove_sparseKernelMatrix, Matrix.one_mulVec]

/-- At pivot index `j`, `(sparseKernelMatrix z j *ᵥ w) j = sparseKernelRow z j ⬝ᵥ w`. -/
theorem mulVec_sparseKernelMatrix_self {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1))
    (w : Fin d → ℝ) :
    (sparseKernelMatrix z j *ᵥ w) j = sparseKernelRow z j ⬝ᵥ w := by
  simp [Matrix.mulVec, dotProduct]

/-- `sparseKernelMatrix z j` has injective `mulVec` for every `z` and `j`. -/
theorem mulVec_sparseKernelMatrix_injective {d : ℕ} (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    Function.Injective (sparseKernelMatrix z j).mulVec := fun w₁ w₂ hw ↦ by
  ext k; simpa only [mulVec_sparseKernelMatrix_succAbove] using congr_fun hw (j.succAbove k)

/-- The columns of `sparseKernelMatrix z j` are linearly independent over `ℝ`. -/
theorem linearIndependent_cols_sparseKernelMatrix {d : ℕ} (z : Fin (d + 1) → ℝ)
    (j : Fin (d + 1)) :
    LinearIndependent ℝ (sparseKernelMatrix z j)ᵀ :=
  Matrix.mulVec_injective_iff.mp (mulVec_sparseKernelMatrix_injective z j)

private lemma sum_succAbove_mul_sparseKernelMatrix {d : ℕ} (f : Fin (d + 1) → ℝ)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (k : Fin d) :
    ∑ i : Fin d, f (j.succAbove i) * sparseKernelMatrix z j (j.succAbove i) k =
      f (j.succAbove k) := by
  have hsub := congrFun₂ (submatrix_succAbove_sparseKernelMatrix z j)
  have hsum' : ∑ i : Fin d, f (j.succAbove i) * sparseKernelMatrix z j (j.succAbove i) k =
      ∑ i : Fin d, f (j.succAbove i) * (1 : Matrix (Fin d) (Fin d) ℝ) i k :=
    Finset.sum_congr rfl fun i _ ↦ by congr 1; exact hsub i k
  rw [hsum']; simp [Matrix.one_apply]

/-- Whenever `z j ≠ 0`, `z ᵥ* sparseKernelMatrix z j = 0`. -/
theorem vecMul_sparseKernelMatrix_eq_zero {d : ℕ} {z : Fin (d + 1) → ℝ} {j : Fin (d + 1)}
    (hz : z j ≠ 0) :
    z ᵥ* sparseKernelMatrix z j = 0 := by
  ext k
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [Fin.sum_univ_succAbove _ j, sparseKernelMatrix_apply_self, sparseKernelRow_apply,
    sum_succAbove_mul_sparseKernelMatrix, mul_div_cancel₀ _ hz]
  linarith

/-- Whenever `z j ≠ 0`, `z ⬝ᵥ (sparseKernelMatrix z j *ᵥ w) = 0`. -/
theorem dotProduct_mulVec_sparseKernelMatrix_eq_zero {d : ℕ} {z : Fin (d + 1) → ℝ}
    {j : Fin (d + 1)} (hz : z j ≠ 0) (w : Fin d → ℝ) :
    z ⬝ᵥ (sparseKernelMatrix z j *ᵥ w) = 0 := by
  rw [dotProduct_mulVec, vecMul_sparseKernelMatrix_eq_zero hz, zero_dotProduct]

/-- When `z j ≠ 0`, `z ⬝ᵥ x = 0` iff `x = sparseKernelMatrix z j *ᵥ (x ∘ j.succAbove)`. -/
theorem dotProduct_eq_zero_iff_eq_mulVec_sparseKernelMatrix {d : ℕ} {z : Fin (d + 1) → ℝ}
    {j : Fin (d + 1)} (hz : z j ≠ 0) (x : Fin (d + 1) → ℝ) :
    z ⬝ᵥ x = 0 ↔ x = sparseKernelMatrix z j *ᵥ (x ∘ j.succAbove) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ dotProduct_mulVec_sparseKernelMatrix_eq_zero hz _⟩
  ext i
  by_cases hij : i = j
  · subst i
    rw [mulVec_sparseKernelMatrix_self]
    have hsum : z j * x j + ∑ k : Fin d, z (j.succAbove k) * x (j.succAbove k) = 0 := by
      simpa only [dotProduct, Fin.sum_univ_succAbove _ j] using hx
    have hx_eq : x j = (-∑ k : Fin d, z (j.succAbove k) * x (j.succAbove k)) / z j :=
      (eq_div_iff_mul_eq hz).mpr (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hsum)
    rw [hx_eq, div_eq_mul_inv, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    simp only [dotProduct, Function.comp_apply, sparseKernelRow_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    rw [mulVec_sparseKernelMatrix_succAbove, Function.comp_apply]

/-- When `z j ≠ 0`, the columns of `sparseKernelMatrix z j` span `ker z`. -/
theorem dotProduct_eq_zero_iff_exists_sparseKernelMatrix {d : ℕ} {z : Fin (d + 1) → ℝ}
    {j : Fin (d + 1)} (hz : z j ≠ 0) (x : Fin (d + 1) → ℝ) :
    z ⬝ᵥ x = 0 ↔ ∃ w : Fin d → ℝ, sparseKernelMatrix z j *ᵥ w = x := by
  rw [dotProduct_eq_zero_iff_eq_mulVec_sparseKernelMatrix hz x]
  refine ⟨fun h ↦ ⟨x ∘ j.succAbove, h.symm⟩, ?_⟩
  rintro ⟨w, rfl⟩
  congr 1; ext k; simp [mulVec_sparseKernelMatrix_succAbove]

/-- Column update formula `(Z * sparseKernelMatrix z j) r k`. -/
theorem mul_sparseKernelMatrix_apply {D : Type*} {d : ℕ} (Z : Matrix D (Fin (d + 1)) ℝ)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) (r : D) (k : Fin d) :
    (Z * sparseKernelMatrix z j) r k =
      Z r (j.succAbove k) + sparseKernelRow z j k * Z r j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ j, sparseKernelMatrix_apply_self,
    sum_succAbove_mul_sparseKernelMatrix, add_comm, mul_comm (Z r j)]

/-- Combined null-space intersection update with `sparseKernelMatrix (y ᵥ* Z) j`. -/
theorem range_mul_sparseKernelMatrix_eq_ker_inter {D κ : Type*} {d : ℕ} [Fintype D]
    {T : Matrix D κ ℝ} {Z : Matrix D (Fin (d + 1)) ℝ}
    (hZ : ∀ z : D → ℝ, Tᵀ *ᵥ z = 0 ↔ ∃ v : Fin (d + 1) → ℝ, Z *ᵥ v = z)
    (y : D → ℝ) {j : Fin (d + 1)} (hy : (y ᵥ* Z) j ≠ 0) :
    ∀ z : D → ℝ,
      (Tᵀ *ᵥ z = 0 ∧ y ⬝ᵥ z = 0) ↔
        ∃ w : Fin d → ℝ, (Z * sparseKernelMatrix (y ᵥ* Z) j) *ᵥ w = z :=
  range_mul_eq_ker_inter_of_range_eq_ker hZ y
    (dotProduct_eq_zero_iff_exists_sparseKernelMatrix hy)

/-- Specialization of `range_mul_sparseKernelMatrix_eq_ker_inter` to `[FD; YA; y]`. -/
theorem range_mul_sparseKernelMatrix_eq_ker_inter_fromRows {D nc A : Type*} {d : ℕ} [Fintype D]
    {FD : Matrix nc D ℝ} {YA : Matrix A D ℝ} {ZA : Matrix D (Fin (d + 1)) ℝ}
    (hZA : ∀ z : D → ℝ, fromRows FD YA *ᵥ z = 0 ↔ ∃ v : Fin (d + 1) → ℝ, ZA *ᵥ v = z)
    (y : D → ℝ) {j : Fin (d + 1)} (hy : (y ᵥ* ZA) j ≠ 0) :
    ∀ z : D → ℝ,
      fromRows FD (fromRows YA (replicateRow Unit y)) *ᵥ z = 0 ↔
        ∃ w : Fin d → ℝ, (ZA * sparseKernelMatrix (y ᵥ* ZA) j) *ᵥ w = z :=
  range_mul_eq_ker_inter_fromRows hZA y (dotProduct_eq_zero_iff_exists_sparseKernelMatrix hy)

/-- If `Z.mulVec` is injective, then `(Z * sparseKernelMatrix z j).mulVec` is injective. -/
theorem mulVec_mul_sparseKernelMatrix_injective {D : Type*} {d : ℕ}
    {Z : Matrix D (Fin (d + 1)) ℝ} (hZ : Function.Injective Z.mulVec)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    Function.Injective (Z * sparseKernelMatrix z j).mulVec :=
  mulVec_mul_injective hZ (mulVec_sparseKernelMatrix_injective z j)

end SparseKernel

/-! ### 3. Row permutations and rank-two KKT inverse updates -/

section KKTUpdate

/-- Real row-permutation matrix `Equiv.Perm.permMatrix ℝ σ`:
`(rowPermMatrix σ * M) i c = M (σ i) c`. -/
abbrev rowPermMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  Equiv.Perm.permMatrix ℝ σ

/-- Definitional unfolding of `rowPermMatrix`. -/
theorem rowPermMatrix_def {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) :
    rowPermMatrix σ = Equiv.Perm.permMatrix ℝ σ := rfl

/-- Entry evaluation of `rowPermMatrix`. -/
theorem rowPermMatrix_apply {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    rowPermMatrix σ i j = if σ i = j then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    eq_comm]

/-- Orthogonality: `rowPermMatrix σ * (rowPermMatrix σ)ᵀ = 1`. -/
theorem rowPermMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    rowPermMatrix σ * (rowPermMatrix σ)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, rowPermMatrix_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ i)]
  · simp [σ.injective.eq_iff, eq_comm]
  · intro x _ hx; simp [hx.symm]
  · simp

/-- Orthogonality: `(rowPermMatrix σ)ᵀ * rowPermMatrix σ = 1`. -/
theorem transpose_mul_rowPermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (rowPermMatrix σ)ᵀ * rowPermMatrix σ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : ι, (rowPermMatrix σ)ᵀ i k * rowPermMatrix σ k j =
      ∑ k : ι, (if k = σ.symm i then 1 else 0) * (if k = σ.symm j then 1 else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [transpose_apply, rowPermMatrix_apply, σ.eq_symm_apply]
  rw [hsum]; simp [Finset.sum_ite_eq', σ.symm.injective.eq_iff, eq_comm]

/-- Every `rowPermMatrix σ` is a unit. -/
theorem isUnit_rowPermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    IsUnit (rowPermMatrix σ) :=
  ⟨⟨rowPermMatrix σ, (rowPermMatrix σ)ᵀ, rowPermMatrix_mul_transpose σ,
    transpose_mul_rowPermMatrix σ⟩, rfl⟩

/-- `(rowPermMatrix σ)⁻¹ = (rowPermMatrix σ)ᵀ`. -/
theorem inv_rowPermMatrix_eq_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (rowPermMatrix σ)⁻¹ = (rowPermMatrix σ)ᵀ :=
  Matrix.inv_eq_right_inv (rowPermMatrix_mul_transpose σ)

/-- Left multiplication by `rowPermMatrix σ` permutes rows by `σ`. -/
theorem rowPermMatrix_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (M : Matrix ι κ ℝ) (i : ι) (c : κ) :
    (rowPermMatrix σ * M) i c = M (σ i) c := by
  rw [Matrix.mul_apply]
  simp only [rowPermMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Left rank-2 update factor `U`. -/
def kktUpdateU {d : ℕ} {ρ : Type*} (j : Fin (d + 1)) (v : Fin d → ℝ) :
    Matrix (Fin (d + 1) ⊕ ρ) (Fin 2) ℝ :=
  Matrix.of
    (Sum.elim
      (fun i ↦ ![if i = j then (1 : ℝ) else 0, Fin.insertNth (α := fun _ ↦ ℝ) j (-1) v i])
      (fun _ _ ↦ 0))

/-- Definitional unfolding of `kktUpdateU`. -/
theorem kktUpdateU_def {d : ℕ} {ρ : Type*} (j : Fin (d + 1)) (v : Fin d → ℝ) :
    kktUpdateU (ρ := ρ) j v =
      Matrix.of
        (Sum.elim
          (fun i ↦ ![if i = j then (1 : ℝ) else 0, Fin.insertNth (α := fun _ ↦ ℝ) j (-1) v i])
          (fun _ _ ↦ 0)) := by
  unfold kktUpdateU; rfl

/-- Entry `(Sum.inl j, 0)` of `kktUpdateU j v` is `1`. -/
@[simp, grind =]
theorem kktUpdateU_apply_inl_self_zero {d : ℕ} {ρ : Type*} (j : Fin (d + 1)) (v : Fin d → ℝ) :
    kktUpdateU (ρ := ρ) j v (Sum.inl j) 0 = 1 := by simp [kktUpdateU_def]

/-- Entry `(Sum.inl (j.succAbove k), 0)` of `kktUpdateU j v` is `0`. -/
@[simp, grind =]
theorem kktUpdateU_apply_inl_succAbove_zero {d : ℕ} {ρ : Type*} (j : Fin (d + 1))
    (v : Fin d → ℝ) (k : Fin d) :
    kktUpdateU (ρ := ρ) j v (Sum.inl (j.succAbove k)) 0 = 0 := by
  simp [kktUpdateU_def, Fin.succAbove_ne]

/-- Entry `(Sum.inl j, 1)` of `kktUpdateU j v` is `-1`. -/
@[simp, grind =]
theorem kktUpdateU_apply_inl_self_one {d : ℕ} {ρ : Type*} (j : Fin (d + 1)) (v : Fin d → ℝ) :
    kktUpdateU (ρ := ρ) j v (Sum.inl j) 1 = -1 := by simp [kktUpdateU_def]

/-- Entry `(Sum.inl (j.succAbove k), 1)` of `kktUpdateU j v` is `v k`. -/
@[simp, grind =]
theorem kktUpdateU_apply_inl_succAbove_one {d : ℕ} {ρ : Type*} (j : Fin (d + 1))
    (v : Fin d → ℝ) (k : Fin d) :
    kktUpdateU (ρ := ρ) j v (Sum.inl (j.succAbove k)) 1 = v k := by simp [kktUpdateU_def]

/-- Entries in the `Sum.inr` block of `kktUpdateU j v` vanish identically. -/
@[simp, grind =]
theorem kktUpdateU_apply_inr {d : ℕ} {ρ : Type*} (j : Fin (d + 1)) (v : Fin d → ℝ)
    (r : ρ) (t : Fin 2) :
    kktUpdateU j v (Sum.inr r) t = 0 := by simp [kktUpdateU_def]

/-- Right rank-2 update factor `W` stacking row `y` over pivot row `h_j`. -/
def kktUpdateW {D : Type*} (y h_j : D → ℝ) : Matrix (Fin 2) D ℝ := Matrix.of (![y, h_j])

/-- Definitional unfolding of `kktUpdateW`. -/
theorem kktUpdateW_def {D : Type*} (y h_j : D → ℝ) :
    kktUpdateW y h_j = Matrix.of (![y, h_j]) := by unfold kktUpdateW; rfl

/-- Row `0` of `kktUpdateW y h_j` equals `y`. -/
@[simp, grind =]
theorem kktUpdateW_apply_zero {D : Type*} (y h_j : D → ℝ) (c : D) :
    kktUpdateW y h_j 0 c = y c := by simp [kktUpdateW_def]

/-- Row `1` of `kktUpdateW y h_j` equals `h_j`. -/
@[simp, grind =]
theorem kktUpdateW_apply_one {D : Type*} (y h_j : D → ℝ) (c : D) :
    kktUpdateW y h_j 1 c = h_j c := by simp [kktUpdateW_def]

/-- Adding `kktUpdateU j v * kktUpdateW y h_j` replaces row `Sum.inl j` of `K` with `y`. -/
theorem add_kktUpdateU_mul_kktUpdateW_apply_inl_self {d : ℕ} {ρ D : Type*}
    (K : Matrix (Fin (d + 1) ⊕ ρ) D ℝ) (j : Fin (d + 1)) (v : Fin d → ℝ) (y h_j : D → ℝ)
    (hK : ∀ c : D, K (Sum.inl j) c = h_j c) (c : D) :
    (K + kktUpdateU (ρ := ρ) j v * kktUpdateW y h_j) (Sum.inl j) c = y c := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    kktUpdateU_apply_inl_self_zero, kktUpdateW_apply_zero, kktUpdateU_apply_inl_self_one,
    kktUpdateW_apply_one, hK c]
  ring

/-- Adding `kktUpdateU j v * kktUpdateW y h_j` adds `v k * h_j` to row `Sum.inl (j.succAbove k)`. -/
theorem add_kktUpdateU_mul_kktUpdateW_apply_inl_succAbove {d : ℕ} {ρ D : Type*}
    (K : Matrix (Fin (d + 1) ⊕ ρ) D ℝ) (j : Fin (d + 1)) (v : Fin d → ℝ) (y h_j : D → ℝ)
    (k : Fin d) (c : D) :
    (K + kktUpdateU (ρ := ρ) j v * kktUpdateW y h_j) (Sum.inl (j.succAbove k)) c =
      K (Sum.inl (j.succAbove k)) c + v k * h_j c := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    kktUpdateU_apply_inl_succAbove_zero, kktUpdateW_apply_zero,
    kktUpdateU_apply_inl_succAbove_one, kktUpdateW_apply_one, zero_mul, zero_add]

/-- Adding `kktUpdateU j v * kktUpdateW y h_j` leaves every `Sum.inr r` row unchanged. -/
theorem add_kktUpdateU_mul_kktUpdateW_apply_inr {d : ℕ} {ρ D : Type*}
    (K : Matrix (Fin (d + 1) ⊕ ρ) D ℝ) (j : Fin (d + 1)) (v : Fin d → ℝ) (y h_j : D → ℝ)
    (r : ρ) (c : D) :
    (K + kktUpdateU (ρ := ρ) j v * kktUpdateW y h_j) (Sum.inr r) c = K (Sum.inr r) c := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, kktUpdateU_apply_inr, zero_mul,
    add_zero]

/-- Row-update compatibility of the null-space Hessian block `(Z * sparseKernelMatrix z j)ᵀ * M`. -/
theorem transpose_mul_sparseKernelMatrix_mul_apply {D D' : Type*} [Fintype D] {d : ℕ}
    (Z : Matrix D (Fin (d + 1)) ℝ) (M : Matrix D D' ℝ) (z : Fin (d + 1) → ℝ)
    (j : Fin (d + 1)) (k : Fin d) (c : D') :
    ((Z * sparseKernelMatrix z j)ᵀ * M) k c =
      (Zᵀ * M) (j.succAbove k) c + sparseKernelRow z j k * (Zᵀ * M) j c := by
  rw [Matrix.mul_apply]
  have hterm : ∀ x : D, (Z * sparseKernelMatrix z j)ᵀ k x * M x c =
      Z x (j.succAbove k) * M x c + sparseKernelRow z j k * (Z x j * M x c) := fun x ↦ by
    rw [transpose_apply, mul_sparseKernelMatrix_apply, add_mul, mul_assoc]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Matrix.mul_apply, transpose_apply]

/-- **Capacitance singularity test** (Remark 4.7, `main.tex:929–930`): for invertible `K`,
`IsUnit (rowPermMatrix σ * (K + U * W)) ↔ IsUnit (1 + W * K⁻¹ * U)`. -/
theorem isUnit_rowPermMatrix_mul_add_mul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsUnit K) (U : Matrix ι (Fin 2) ℝ) (W : Matrix (Fin 2) ι ℝ)
    (σ : Equiv.Perm ι) :
    IsUnit (rowPermMatrix σ * (K + U * W)) ↔
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + W * K⁻¹ * U) := by
  have hP : IsUnit (rowPermMatrix σ * (K + U * W)) ↔ IsUnit (K + U * W) := by
    refine ⟨fun h ↦ ?_, fun h ↦ (isUnit_rowPermMatrix σ).mul h⟩
    have hPt : IsUnit (rowPermMatrix σ)ᵀ :=
      ⟨⟨(rowPermMatrix σ)ᵀ, rowPermMatrix σ, transpose_mul_rowPermMatrix σ,
        rowPermMatrix_mul_transpose σ⟩, rfl⟩
    simpa only [← Matrix.mul_assoc, transpose_mul_rowPermMatrix, Matrix.one_mul] using hPt.mul h
  exact hP.trans (Matrix.isUnit_add_mul_iff U W hK)

/-- **Woodbury inverse formula for permuted rank-two KKT updates**. -/
theorem inv_rowPermMatrix_mul_add_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : IsUnit K) {U : Matrix ι (Fin 2) ℝ} {W : Matrix (Fin 2) ι ℝ}
    (hC : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + W * K⁻¹ * U)) (σ : Equiv.Perm ι) :
    (rowPermMatrix σ * (K + U * W))⁻¹ =
      (K⁻¹ - K⁻¹ * U * ((1 : Matrix (Fin 2) (Fin 2) ℝ) + W * K⁻¹ * U)⁻¹ * W * K⁻¹) *
        (rowPermMatrix σ)ᵀ := by
  rw [Matrix.mul_inv_rev, inv_rowPermMatrix_eq_transpose, Matrix.woodbury_inv_add_mul hK hC]

/-- Block KKT system matrix `K_{(\mathbb{A})}`. -/
def kktBlockMatrix {D U nc A d : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) :
    Matrix (d ⊕ (nc ⊕ A)) D ℝ :=
  fromRows (ZAᵀ * GDᵀ * Qtilde * GD) (fromRows FD YA)

/-- Definitional unfolding of `kktBlockMatrix`. -/
theorem kktBlockMatrix_def {D U nc A d : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) :
    kktBlockMatrix GD Qtilde FD YA ZA =
      fromRows (ZAᵀ * GDᵀ * Qtilde * GD) (fromRows FD YA) := by
  unfold kktBlockMatrix; rfl

/-- Null-space Hessian block entry of `kktBlockMatrix`. -/
@[simp, grind =]
theorem kktBlockMatrix_apply_inl {D U nc A d : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) (i : d) (c : D) :
    kktBlockMatrix GD Qtilde FD YA ZA (Sum.inl i) c = (ZAᵀ * GDᵀ * Qtilde * GD) i c := by
  simp [kktBlockMatrix_def]

/-- Equality constraint block entry of `kktBlockMatrix`. -/
@[simp, grind =]
theorem kktBlockMatrix_apply_inr_inl {D U nc A d : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) (r : nc) (c : D) :
    kktBlockMatrix GD Qtilde FD YA ZA (Sum.inr (Sum.inl r)) c = FD r c := by
  simp [kktBlockMatrix_def]

/-- Active inequality block entry of `kktBlockMatrix`. -/
@[simp, grind =]
theorem kktBlockMatrix_apply_inr_inr {D U nc A d : Type*} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) (a : A) (c : D) :
    kktBlockMatrix GD Qtilde FD YA ZA (Sum.inr (Sum.inr a)) c = YA a c := by
  simp [kktBlockMatrix_def]

/-- Square `D × D` KKT matrix obtained by reindexing rows via `e`. -/
def kktSquareMatrix {D U nc A d : Type*} [Fintype D] [Fintype U]
    (e : (d ⊕ (nc ⊕ A)) ≃ D) (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) : Matrix D D ℝ :=
  (kktBlockMatrix GD Qtilde FD YA ZA).submatrix e.symm id

/-- Definitional unfolding of `kktSquareMatrix`. -/
theorem kktSquareMatrix_def {D U nc A d : Type*} [Fintype D] [Fintype U]
    (e : (d ⊕ (nc ⊕ A)) ≃ D) (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ)
    (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ) :
    kktSquareMatrix e GD Qtilde FD YA ZA =
      (kktBlockMatrix GD Qtilde FD YA ZA).submatrix e.symm id := by
  unfold kktSquareMatrix; rfl

/-- Bijection moving row `Sum.inl j` to the appended active constraint slot
`Sum.inr (Sum.inr (Sum.inr ()))`. -/
def insertZeroRowEquiv {d : ℕ} {nc A : Type*} (j : Fin (d + 1)) :
    (Fin d ⊕ (nc ⊕ (A ⊕ Unit))) ≃ (Fin (d + 1) ⊕ (nc ⊕ A)) where
  toFun
    | Sum.inl k => Sum.inl (j.succAbove k)
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl r)
    | Sum.inr (Sum.inr (Sum.inl a)) => Sum.inr (Sum.inr a)
    | Sum.inr (Sum.inr (Sum.inr ())) => Sum.inl j
  invFun
    | Sum.inl i => j.succAboveCases (Sum.inr (Sum.inr (Sum.inr ()))) Sum.inl i
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl r)
    | Sum.inr (Sum.inr a) => Sum.inr (Sum.inr (Sum.inl a))
  left_inv x := by
    rcases x with k | (r | (a | u))
    · simp
    · rfl
    · rfl
    · cases u; simp
  right_inv x := by
    rcases x with i | (r | a)
    · refine j.succAboveCases ?_ ?_ i <;> simp
    · rfl
    · rfl

/-- Definitional unfolding of `insertZeroRowEquiv`. -/
theorem insertZeroRowEquiv_def {d : ℕ} {nc A : Type*} (j : Fin (d + 1)) :
    (insertZeroRowEquiv (nc := nc) (A := A) j :
      (Fin d ⊕ (nc ⊕ (A ⊕ Unit))) → (Fin (d + 1) ⊕ (nc ⊕ A))) =
      fun
        | Sum.inl k => Sum.inl (j.succAbove k)
        | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl r)
        | Sum.inr (Sum.inr (Sum.inl a)) => Sum.inr (Sum.inr a)
        | Sum.inr (Sum.inr (Sum.inr ())) => Sum.inl j := by
  unfold insertZeroRowEquiv; rfl

@[simp, grind =]
theorem insertZeroRowEquiv_apply_inl {d : ℕ} {nc A : Type*} (j : Fin (d + 1)) (k : Fin d) :
    insertZeroRowEquiv (nc := nc) (A := A) j (Sum.inl k) = Sum.inl (j.succAbove k) := by
  simp [insertZeroRowEquiv_def]

@[simp, grind =]
theorem insertZeroRowEquiv_apply_inr_inl {d : ℕ} {nc A : Type*} (j : Fin (d + 1)) (r : nc) :
    insertZeroRowEquiv (nc := nc) (A := A) j (Sum.inr (Sum.inl r)) = Sum.inr (Sum.inl r) := by
  simp [insertZeroRowEquiv_def]

@[simp, grind =]
theorem insertZeroRowEquiv_apply_inr_inr_inl {d : ℕ} {nc A : Type*} (j : Fin (d + 1)) (a : A) :
    insertZeroRowEquiv (nc := nc) (A := A) j (Sum.inr (Sum.inr (Sum.inl a))) =
      Sum.inr (Sum.inr a) := by
  simp [insertZeroRowEquiv_def]

@[simp, grind =]
theorem insertZeroRowEquiv_apply_inr_inr_inr {d : ℕ} {nc A : Type*} (j : Fin (d + 1)) :
    insertZeroRowEquiv (nc := nc) (A := A) j (Sum.inr (Sum.inr (Sum.inr ()))) = Sum.inl j := by
  simp [insertZeroRowEquiv_def]

/-- Bijection inserting a new active constraint at position `p : Fin (nA + 1)`. -/
def insertActiveEquiv {nA : ℕ} (p : Fin (nA + 1)) : (Fin nA ⊕ Unit) ≃ Fin (nA + 1) where
  toFun | Sum.inl a => p.succAbove a | Sum.inr () => p
  invFun := p.succAboveCases (Sum.inr ()) Sum.inl
  left_inv x := by
    rcases x with a | u
    · simp
    · cases u; simp
  right_inv x := by
    refine p.succAboveCases ?_ ?_ x <;> simp

/-- Definitional unfolding of `insertActiveEquiv`. -/
theorem insertActiveEquiv_def {nA : ℕ} (p : Fin (nA + 1)) :
    (insertActiveEquiv p : (Fin nA ⊕ Unit) → Fin (nA + 1)) =
      fun | Sum.inl a => p.succAbove a | Sum.inr () => p := by
  unfold insertActiveEquiv; rfl

@[simp, grind =]
theorem insertActiveEquiv_symm_apply_self {nA : ℕ} (p : Fin (nA + 1)) :
    (insertActiveEquiv p).symm p = Sum.inr () := by
  rw [Equiv.symm_apply_eq, insertActiveEquiv_def]

@[simp, grind =]
theorem insertActiveEquiv_symm_apply_succAbove {nA : ℕ} (p : Fin (nA + 1)) (a : Fin nA) :
    (insertActiveEquiv p).symm (p.succAbove a) = Sum.inl a := by
  rw [Equiv.symm_apply_eq, insertActiveEquiv_def]

/-- Combined KKT row bijection extracting row `Sum.inl j` and inserting it at active position
`p`. -/
def kktRowPermEquiv {d nA : ℕ} {nc : Type*} (j : Fin (d + 1)) (p : Fin (nA + 1)) :
    (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) :=
  (Equiv.sumCongr (Equiv.refl (Fin d))
    (Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm)).trans
    (insertZeroRowEquiv j)

/-- Definitional unfolding of `kktRowPermEquiv`. -/
theorem kktRowPermEquiv_def {d nA : ℕ} {nc : Type*} (j : Fin (d + 1)) (p : Fin (nA + 1)) :
    kktRowPermEquiv (nc := nc) j p =
      (Equiv.sumCongr (Equiv.refl (Fin d))
        (Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm)).trans
        (insertZeroRowEquiv j) := by
  unfold kktRowPermEquiv; rfl

@[simp, grind =]
theorem kktRowPermEquiv_apply_inl {d nA : ℕ} {nc : Type*} (j : Fin (d + 1)) (p : Fin (nA + 1))
    (k : Fin d) :
    kktRowPermEquiv (nc := nc) j p (Sum.inl k) = Sum.inl (j.succAbove k) := by
  simp [kktRowPermEquiv_def]

@[simp, grind =]
theorem kktRowPermEquiv_apply_inr_inl {d nA : ℕ} {nc : Type*} (j : Fin (d + 1)) (p : Fin (nA + 1))
    (r : nc) :
    kktRowPermEquiv (nc := nc) j p (Sum.inr (Sum.inl r)) = Sum.inr (Sum.inl r) := by
  simp [kktRowPermEquiv_def]

@[simp, grind =]
theorem kktRowPermEquiv_apply_inr_inr_self {d nA : ℕ} {nc : Type*} (j : Fin (d + 1))
    (p : Fin (nA + 1)) :
    kktRowPermEquiv (nc := nc) j p (Sum.inr (Sum.inr p)) = Sum.inl j := by
  simp [kktRowPermEquiv_def]

@[simp, grind =]
theorem kktRowPermEquiv_apply_inr_inr_succAbove {d nA : ℕ} {nc : Type*} (j : Fin (d + 1))
    (p : Fin (nA + 1)) (a : Fin nA) :
    kktRowPermEquiv (nc := nc) j p (Sum.inr (Sum.inr (p.succAbove a))) = Sum.inr (Sum.inr a) := by
  simp [kktRowPermEquiv_def]

/-- **End-to-end block KKT update identity**. -/
theorem kktBlockMatrix_appendRow_eq {D U nc : Type*} {d nA : ℕ} [Fintype D] [Fintype U]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ)
    (YA : Matrix (Fin nA) D ℝ) (ZA : Matrix D (Fin (d + 1)) ℝ)
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) :
    kktBlockMatrix GD Qtilde FD
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
        (ZA * sparseKernelMatrix (y ᵥ* ZA) j) =
      (kktBlockMatrix GD Qtilde FD YA ZA +
        kktUpdateU j (sparseKernelRow (y ᵥ* ZA) j) *
          kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j)).submatrix (kktRowPermEquiv j p) id := by
  ext row c
  rcases row with k | (r | q)
  · simp only [kktBlockMatrix_apply_inl, submatrix_apply, kktRowPermEquiv_apply_inl, id_eq]
    rw [add_kktUpdateU_mul_kktUpdateW_apply_inl_succAbove, kktBlockMatrix_apply_inl]
    simpa only [Matrix.mul_assoc] using
      transpose_mul_sparseKernelMatrix_mul_apply ZA (GDᵀ * Qtilde * GD) (y ᵥ* ZA) j k c
  · simp only [kktBlockMatrix_apply_inr_inl, submatrix_apply, kktRowPermEquiv_apply_inr_inl, id_eq]
    rw [add_kktUpdateU_mul_kktUpdateW_apply_inr, kktBlockMatrix_apply_inr_inl]
  · refine p.succAboveCases ?_ ?_ q
    · simp only [kktBlockMatrix_apply_inr_inr, submatrix_apply, insertActiveEquiv_symm_apply_self,
        fromRows_apply_inr, replicateRow_apply, kktRowPermEquiv_apply_inr_inr_self, id_eq]
      exact (add_kktUpdateU_mul_kktUpdateW_apply_inl_self _ _ _ _ _ (fun _ ↦ rfl) c).symm
    · intro a
      simp only [kktBlockMatrix_apply_inr_inr, submatrix_apply,
        insertActiveEquiv_symm_apply_succAbove, fromRows_apply_inl,
        kktRowPermEquiv_apply_inr_inr_succAbove, id_eq]
      rw [add_kktUpdateU_mul_kktUpdateW_apply_inr, kktBlockMatrix_apply_inr_inr]

/-- Row permutation on `D` induced by row-indexing equivalences `e` and `ebar`. -/
def kktSquarePerm {D nc : Type*} {d nA : ℕ}
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (j : Fin (d + 1)) (p : Fin (nA + 1)) : Equiv.Perm D :=
  ebar.symm.trans ((kktRowPermEquiv j p).trans e)

/-- Definitional unfolding of `kktSquarePerm`. -/
theorem kktSquarePerm_def {D nc : Type*} {d nA : ℕ}
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (j : Fin (d + 1)) (p : Fin (nA + 1)) :
    kktSquarePerm e ebar j p = ebar.symm.trans ((kktRowPermEquiv j p).trans e) := by
  unfold kktSquarePerm; rfl

/-- **End-to-end square KKT matrix factorization** (`K_{(\bar{\mathbb{A}})} = P (K_{(\mathbb{A})} +
U W)` in Proposition 4.5). -/
theorem kktSquareMatrix_appendRow_eq {D U nc : Type*} {d nA : ℕ} [Fintype D] [DecidableEq D]
    [Fintype U] (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ)
    (YA : Matrix (Fin nA) D ℝ) (ZA : Matrix D (Fin (d + 1)) ℝ)
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) :
    kktSquareMatrix ebar GD Qtilde FD
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
        (ZA * sparseKernelMatrix (y ᵥ* ZA) j) =
      rowPermMatrix (kktSquarePerm e ebar j p) *
        (kktSquareMatrix e GD Qtilde FD YA ZA +
          (kktUpdateU j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id *
            kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j)) := by
  ext r c
  rw [kktSquareMatrix_def, kktSquareMatrix_def, rowPermMatrix_mul_apply, Matrix.add_apply,
    submatrix_apply, submatrix_apply, id_eq, kktBlockMatrix_appendRow_eq, submatrix_apply, id_eq,
    Matrix.add_apply]
  have hidx : kktRowPermEquiv j p (ebar.symm r) = e.symm (kktSquarePerm e ebar j p r) := by
    simp [kktSquarePerm_def]
  rw [hidx]; rfl

/-- **End-to-end Remark 4.7 capacitance singularity test** on `K_{(\bar{\mathbb{A}})}`. -/
theorem isUnit_kktSquareMatrix_appendRow_iff {D U nc : Type*} {d nA : ℕ}
    [Fintype D] [DecidableEq D] [Fintype U]
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ)
    (YA : Matrix (Fin nA) D ℝ) (ZA : Matrix D (Fin (d + 1)) ℝ)
    (hK : IsUnit (kktSquareMatrix e GD Qtilde FD YA ZA))
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) :
    IsUnit (kktSquareMatrix ebar GD Qtilde FD
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
        (ZA * sparseKernelMatrix (y ᵥ* ZA) j)) ↔
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) *
          (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ *
          (kktUpdateU j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id) := by
  rw [kktSquareMatrix_appendRow_eq e ebar]
  exact isUnit_rowPermMatrix_mul_add_mul_iff hK _ _ _

/-- **End-to-end Proposition 4.5 Woodbury inverse formula** on
`K_{(\bar{\mathbb{A}})}` (`main.tex:889–908`). -/
theorem inv_kktSquareMatrix_appendRow {D U nc : Type*} {d nA : ℕ}
    [Fintype D] [DecidableEq D] [Fintype U]
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ)
    (YA : Matrix (Fin nA) D ℝ) (ZA : Matrix D (Fin (d + 1)) ℝ)
    (hK : IsUnit (kktSquareMatrix e GD Qtilde FD YA ZA))
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1))
    (hC : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) *
        (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ *
        (kktUpdateU j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id)) :
    (kktSquareMatrix ebar GD Qtilde FD
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
        (ZA * sparseKernelMatrix (y ᵥ* ZA) j))⁻¹ =
      ((kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ -
        (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ *
          (kktUpdateU j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id *
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) *
              (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ *
              (kktUpdateU j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id)⁻¹ *
          kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) *
          (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹) *
        (rowPermMatrix (kktSquarePerm e ebar j p))ᵀ := by
  rw [kktSquareMatrix_appendRow_eq e ebar]
  exact inv_rowPermMatrix_mul_add_mul hK hC _

end KKTUpdate

/-! ### 4. Permuted Greville pseudoinverse update (Equation (66), Remark 4.8) -/

section PermutedGreville

/-- Equivalence identifying `Fin m ⊕ Unit` with `Fin (m + 1)` by appending at `Fin.last m`. -/
def appendColEquiv (m : ℕ) : (Fin m ⊕ Unit) ≃ Fin (m + 1) where
  toFun | Sum.inl i => i.castSucc | Sum.inr () => Fin.last m
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by
    rcases x with i | u
    · simp
    · cases u; simp
  right_inv x := by
    refine Fin.lastCases ?_ ?_ x <;> simp

/-- Definitional unfolding of `appendColEquiv`. -/
theorem appendColEquiv_def (m : ℕ) :
    (appendColEquiv m : (Fin m ⊕ Unit) → Fin (m + 1)) =
      fun | Sum.inl i => i.castSucc | Sum.inr () => Fin.last m := by
  unfold appendColEquiv; rfl

/-- **Permuted Greville column-append pseudoinverse update** on sum-indexed
`T_{(\mathbb{A})} = [F_{\mathcal{D}}^\top \; Y_{\mathbb{A}}^\top]` (Remark 4.8). -/
theorem pinv_czMatrixT_insert_sum {D nc A : Type*} [Fintype D] [Fintype nc] [Fintype A]
    [DecidableEq nc] [DecidableEq A] (FD : Matrix nc D ℝ) (YA : Matrix A D ℝ)
    (y : D → ℝ) (σ : Equiv.Perm ((nc ⊕ A) ⊕ Unit)) :
    (Matrix.fromCols (Matrix.fromCols FDᵀ YAᵀ) (Matrix.replicateCol Unit y) *
      σ.permMatrix ℝ).pinv =
      (σ.permMatrix ℝ)ᵀ * Matrix.grevillePinvAppend (Matrix.fromCols FDᵀ YAᵀ) y :=
  Matrix.pinv_fromCols_replicateCol_mul_permMatrix (Matrix.fromCols FDᵀ YAᵀ) y σ

/-- **Permuted Greville pseudoinverse update for $T_{(\bar{\mathbb{A}})}^+$** (Remark 4.8):
appending column `y` to `T : Matrix D (Fin (nc + nA)) ℝ` and
moving it to column `k : Fin (nc + nA + 1)` via `(Matrix.cycleLastTo k).permMatrix ℝ`. -/
theorem pinv_czMatrixT_insert_fin {D : Type*} [Fintype D] {nc nA : ℕ}
    (T : Matrix D (Fin (nc + nA)) ℝ) (y : D → ℝ) (k : Fin (nc + nA + 1)) :
    ((Matrix.fromCols T (Matrix.replicateCol Unit y)).submatrix id
        (appendColEquiv (nc + nA)).symm *
      (Matrix.cycleLastTo k).permMatrix ℝ).pinv =
      ((Matrix.cycleLastTo k).permMatrix ℝ)ᵀ *
        (Matrix.grevillePinvAppend T y).submatrix (appendColEquiv (nc + nA)).symm id := by
  have hsub :
      (Matrix.fromCols T (Matrix.replicateCol Unit y)).submatrix id
        (appendColEquiv (nc + nA)).symm =
      (Matrix.fromCols T (Matrix.replicateCol Unit y)).submatrix
        (Equiv.refl D) (appendColEquiv (nc + nA)).symm := rfl
  rw [Matrix.pinv_mul_permMatrix, hsub, Matrix.pinv_submatrix, Matrix.pinv_fromCols_replicateCol]
  rfl

/-- At zero tolerance `ε = 0`, `Matrix.grevilleBTol T y 0` agrees with `Matrix.grevilleB T y`. -/
theorem grevilleBTol_czMatrixT_zero {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    Matrix.grevilleBTol T y 0 = Matrix.grevilleB T y :=
  Matrix.grevilleBTol_zero T y

end PermutedGreville

attribute [nolint defsWithUnderscore]
  sparseKernelRow sparseKernelMatrix rowPermMatrix kktUpdateU kktUpdateW kktBlockMatrix
  kktSquareMatrix insertZeroRowEquiv insertActiveEquiv kktRowPermEquiv kktSquarePerm
  appendColEquiv

end Papers.arxiv_2511_02433
