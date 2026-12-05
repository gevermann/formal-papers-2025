module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austen J. Nelson, Panayot S. Vassilevski,
   "Characterization of the near-null error components utilized in composite adaptive AMG
   solvers", arXiv:2509.09023, https://arxiv.org/abs/2509.09023. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2509_09023.Basic

/-!
# Modularity-Based Coarsening, Parallel Luby Matching, and Smoothed Aggregation

Formalization of modularity-based graph coarsening, parallel Luby weighted matching, coarsening
invariance, near-null strength-of-connection matrices, and smoothed aggregation AMG (SA-AMG) for
`arXiv:2509.09023` (*Characterization of the near-null error components utilized in composite
adaptive AMG solvers* by Austen J. Nelson and Panayot S. Vassilevski), built directly on
`Matrix.aggProlongation`, `Matrix.IsAggregateFamily`, `Matrix.IsAggregatePartition`, and
`Matrix.amgCoarseMatrix`.

## Main declarations

- Weighted degrees & modularity: `rowSums`, `totalRowSum`, `modularityMatrix`,
  `modularityMatrix_mulVec_const_one`, `modularityFunctional`, and `modularityFunctional_eq_trace`.
- Positive weights: `exists_pos_apply_of_pos_rowSums`, `modularityMatrix_apply_lt`,
  `pos_of_modularityMatrix_pos`, `exists_nonneg_modularityMatrix`,
  `exists_pos_modularityMatrix_of_posDef`, and `exists_offDiag_pos_modularityMatrix_of_zero_diag`.
- Parallel Luby matching & aggregation: `symEdgeWeight`, `edgeNeighbor`, `lubyMatching`,
  `lubyMatching_pairwise_disjoint`, `lubyAggregateSet`, `lubyAggregates`,
  `isAggregatePartition_lubyAggregates`, `card_lubyAggregates_le_two`, and
  `card_lubyAggregateSet_add_card_lubyMatching`.
- Coarsening invariance: `rowSums_amgCoarseMatrix_aggProlongation`,
  `totalRowSum_amgCoarseMatrix_aggProlongation`, `amgCoarseMatrix_modularityMatrix_eq`,
  `modularityMatrix_coarse_mulVec_const_one`, `modularityFunctional_eq_trace_coarse`, and
  `posDef_coarseMatrix_of_aggPartition`.
- Strength & SA-AMG: `nearNullStrengthMatrix`, `rowSums_nearNullStrengthMatrix`,
  `pos_rowSums_nearNullStrengthMatrix_of_norm_lt`, `saProlongation`, `saCoarseMatrix`,
  `posDef_saCoarseMatrix`, `posDef_saCoarseMatrix_of_posDef_le`,
  `saCoarseMatrix_le_amgCoarseMatrix_of_posDef_two_smul_sub`, and
  `exists_modularity_luby_sa_witness_fin_four`.

## Source correspondence

- `main.tex`, Section 5, including `\eqref{weighetd vertex degree}`,
  `\eqref{zero row sums of B}`, Newman modularity matrix and functional, parallel Luby weighted
  matching, coarsening invariance `B_c = Pᵀ B P`, auxiliary strength-of-connection matrix, and
  Subsection 5.1 (`SA-AMG`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_09023

open scoped MatrixOrder Matrix.Norms.L2Operator Matrix

/-! ### 1. Weighted degrees, modularity matrix, and modularity functional -/

section ModularityMatrix

variable {n : Type*} [Fintype n]

/-- Vector of weighted vertex degrees (matrix row sums) `r i = ∑ j, A i j`. -/
def rowSums (A : Matrix n n ℝ) (i : n) : ℝ := ∑ j : n, A i j

/-- Definitional expansion of `rowSums`. -/
theorem rowSums_def (A : Matrix n n ℝ) : rowSums A = fun i ↦ ∑ j : n, A i j := by rfl

/-- Entrywise evaluation of `rowSums`. -/
@[simp] theorem rowSums_apply (A : Matrix n n ℝ) (i : n) :
    rowSums A i = ∑ j : n, A i j := by rfl

/-- The row-sum vector equals `A *ᵥ (fun _ ↦ 1)`. -/
theorem rowSums_eq_mulVec (A : Matrix n n ℝ) : rowSums A = A *ᵥ (fun _ ↦ 1) := by
  ext i; simp [rowSums_apply, Matrix.mulVec, dotProduct]

/-- Total matrix entry sum `T = ∑ i, r i`. -/
def totalRowSum (A : Matrix n n ℝ) : ℝ := ∑ i : n, rowSums A i

/-- Definitional expansion of `totalRowSum`. -/
theorem totalRowSum_def (A : Matrix n n ℝ) : totalRowSum A = ∑ i : n, rowSums A i := by rfl

/-- Double-sum expansion of `totalRowSum`. -/
theorem totalRowSum_eq_sum (A : Matrix n n ℝ) : totalRowSum A = ∑ i : n, ∑ j : n, A i j := by rfl

/-- Quadratic-form formula `totalRowSum A = 1 ⬝ᵥ (A *ᵥ 1)`. -/
theorem totalRowSum_eq_dotProduct (A : Matrix n n ℝ) :
    totalRowSum A = dotProduct (fun _ ↦ 1) (A *ᵥ (fun _ ↦ 1)) := by
  rw [totalRowSum_def, rowSums_eq_mulVec]; simp [dotProduct]

/-- On a nonempty vertex set, strictly positive row sums imply a strictly positive total sum. -/
theorem totalRowSum_pos_of_pos_rowSums [Nonempty n] {A : Matrix n n ℝ}
    (hr : ∀ i : n, 0 < rowSums A i) : 0 < totalRowSum A :=
  Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty

/-- The Newman modularity matrix `B = A - T⁻¹ • (r rᵀ)` associated with `A`. -/
noncomputable def modularityMatrix (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A - (totalRowSum A)⁻¹ • Matrix.vecMulVec (rowSums A) (rowSums A)

/-- Definitional expansion of `modularityMatrix`. -/
theorem modularityMatrix_def (A : Matrix n n ℝ) :
    modularityMatrix A = A - (totalRowSum A)⁻¹ • Matrix.vecMulVec (rowSums A) (rowSums A) := by
  rfl

/-- Entrywise evaluation `b i j = a i j - T⁻¹ * (r i * r j)` of `modularityMatrix`. -/
@[simp] theorem modularityMatrix_apply (A : Matrix n n ℝ) (i j : n) :
    modularityMatrix A i j = A i j - (totalRowSum A)⁻¹ * (rowSums A i * rowSums A j) := by
  simp [modularityMatrix_def, Matrix.vecMulVec_apply]

/-- If `A` is symmetric, then `modularityMatrix A` is symmetric. -/
theorem isSymm_modularityMatrix {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (modularityMatrix A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, modularityMatrix_apply, hA.apply i j]; ring

/-- **Zero row-sum identity**: whenever `totalRowSum A ≠ 0`, `modularityMatrix A *ᵥ 1 = 0`. -/
theorem modularityMatrix_mulVec_const_one {A : Matrix n n ℝ} (hT : totalRowSum A ≠ 0) :
    modularityMatrix A *ᵥ (fun _ ↦ 1) = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, modularityMatrix_apply, mul_one, Pi.zero_apply]
  rw [Finset.sum_sub_distrib, ← rowSums_apply]
  have hsum : ∑ j : n, (totalRowSum A)⁻¹ * (rowSums A i * rowSums A j) =
      (totalRowSum A)⁻¹ * (rowSums A i * totalRowSum A) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← totalRowSum_def]
  rw [hsum, show (totalRowSum A)⁻¹ * (rowSums A i * totalRowSum A) = rowSums A i by
    field_simp [hT], sub_self]

/-- On a nonempty vertex set with strictly positive row sums, `modularityMatrix A *ᵥ 1 = 0`. -/
theorem modularityMatrix_mulVec_const_one_of_pos_rowSums [Nonempty n] {A : Matrix n n ℝ}
    (hr : ∀ i : n, 0 < rowSums A i) : modularityMatrix A *ᵥ (fun _ ↦ 1) = 0 :=
  modularityMatrix_mulVec_const_one (totalRowSum_pos_of_pos_rowSums hr).ne'

/-- Entrywise row-sum vanishing of `modularityMatrix A` when `totalRowSum A ≠ 0`. -/
theorem sum_modularityMatrix_row {A : Matrix n n ℝ} (hT : totalRowSum A ≠ 0) (i : n) :
    ∑ j : n, modularityMatrix A i j = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congr_fun (modularityMatrix_mulVec_const_one hT) i

/-- The modularity functional `Q(A, G) = T⁻¹ * ∑ c, ∑ i ∈ G c, ∑ j ∈ G c, (modularityMatrix A) i j`
associated with an aggregate collection `G : J → Finset n`. -/
noncomputable def modularityFunctional {J : Type*} [Fintype J] (A : Matrix n n ℝ)
    (G : J → Finset n) : ℝ :=
  (totalRowSum A)⁻¹ * ∑ c : J, ∑ i ∈ G c, ∑ j ∈ G c, modularityMatrix A i j

/-- Definitional expansion of `modularityFunctional`. -/
theorem modularityFunctional_def {J : Type*} [Fintype J] (A : Matrix n n ℝ) (G : J → Finset n) :
    modularityFunctional A G =
      (totalRowSum A)⁻¹ * ∑ c : J, ∑ i ∈ G c, ∑ j ∈ G c, modularityMatrix A i j := by rfl

/-- Entrywise expansion of `modularityFunctional` in `A`, `rowSums A`, and `totalRowSum A`. -/
theorem modularityFunctional_eq_entrywise {J : Type*} [Fintype J] (A : Matrix n n ℝ)
    (G : J → Finset n) :
    modularityFunctional A G =
      (totalRowSum A)⁻¹ * ∑ c : J, ∑ i ∈ G c, ∑ j ∈ G c,
        (A i j - (totalRowSum A)⁻¹ * (rowSums A i * rowSums A j)) := by
  simp only [modularityFunctional_def, modularityMatrix_apply]

/-- **Trace identity for the modularity functional**: `modularityFunctional A G` equals
`(totalRowSum A)⁻¹` times the trace of the Galerkin coarse modularity matrix
`Matrix.amgCoarseMatrix (Matrix.aggProlongation G)ᵀ (modularityMatrix A)`
`(Matrix.aggProlongation G)`. -/
theorem modularityFunctional_eq_trace {J : Type*} [Fintype J] (A : Matrix n n ℝ)
    (G : J → Finset n) :
    modularityFunctional A G =
      (totalRowSum A)⁻¹ *
        (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ
          (modularityMatrix A) (Matrix.aggProlongation G)).trace := by
  rw [modularityFunctional_def, Matrix.trace]; congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simpa only [Matrix.diag_apply] using
    (Matrix.amgCoarseMatrix_aggProlongation_apply G (modularityMatrix A) c c).symm

end ModularityMatrix

/-! ### 2. Positive modularity weight existence -/

section PositiveModularityWeights

variable {n : Type*} [Fintype n]

/-- If vertex `i` has strictly positive degree `0 < rowSums A i`, it has an entry `A i j > 0`. -/
theorem exists_pos_apply_of_pos_rowSums {A : Matrix n n ℝ} {i : n} (hr : 0 < rowSums A i) :
    ∃ j : n, 0 < A i j := by
  by_contra h; push Not at h
  have hle : rowSums A i ≤ 0 := Finset.sum_nonpos fun j _ ↦ h j; linarith

/-- Whenever `r i > 0`, `r j > 0`, and `T > 0`, every modularity entry satisfies `b i j < a i j`.
-/
theorem modularityMatrix_apply_lt {A : Matrix n n ℝ} {i j : n} (hi : 0 < rowSums A i)
    (hj : 0 < rowSums A j) (hT : 0 < totalRowSum A) : modularityMatrix A i j < A i j := by
  rw [modularityMatrix_apply]; linarith [mul_pos (inv_pos.mpr hT) (mul_pos hi hj)]

/-- Under strictly positive row sums, `0 ≤ modularityMatrix A i j` forces `0 < A i j`. -/
theorem pos_of_modularityMatrix_nonneg {A : Matrix n n ℝ} {i j : n}
    (hr : ∀ k : n, 0 < rowSums A k) (hb : 0 ≤ modularityMatrix A i j) : 0 < A i j := by
  have : Nonempty n := ⟨i⟩
  exact lt_of_le_of_lt hb
    (modularityMatrix_apply_lt (hr i) (hr j) (totalRowSum_pos_of_pos_rowSums hr))

/-- Under strictly positive row sums, `0 < modularityMatrix A i j` forces `0 < A i j`. -/
theorem pos_of_modularityMatrix_pos {A : Matrix n n ℝ} {i j : n} (hr : ∀ k : n, 0 < rowSums A k)
    (hb : 0 < modularityMatrix A i j) : 0 < A i j := pos_of_modularityMatrix_nonneg hr hb.le

/-- Under strictly positive row sums, every vertex `i` has an adjacent vertex `j` in the sparsity
graph (`A i j ≠ 0`) with nonnegative modularity weight `0 ≤ modularityMatrix A i j`. -/
theorem exists_nonneg_modularityMatrix {A : Matrix n n ℝ} (hr : ∀ k : n, 0 < rowSums A k)
    (i : n) : ∃ j : n, A i j ≠ 0 ∧ 0 ≤ modularityMatrix A i j := by
  have : Nonempty n := ⟨i⟩
  have hsum := sum_modularityMatrix_row (totalRowSum_pos_of_pos_rowSums hr).ne' i
  have hex : ∃ j : n, 0 ≤ modularityMatrix A i j := by
    by_contra h; push Not at h
    have hpos : 0 < ∑ j : n, (-modularityMatrix A i j) :=
      Finset.sum_pos (fun j _ ↦ neg_pos.mpr (h j)) Finset.univ_nonempty
    rw [Finset.sum_neg_distrib, hsum, neg_zero] at hpos; exact lt_irrefl 0 hpos
  rcases hex with ⟨j, hj⟩; exact ⟨j, (pos_of_modularityMatrix_nonneg hr hj).ne', hj⟩

/-- **Strict positive modularity weight for SPD matrices of order `≥ 2`**: if `A` is positive
definite, `2 ≤ Fintype.card n`, and every row sum is strictly positive, then every vertex `i`
admits `j` with `A i j ≠ 0` and `0 < modularityMatrix A i j`. -/
theorem exists_pos_modularityMatrix_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef)
    (hcard : 2 ≤ Fintype.card n) (hr : ∀ k : n, 0 < rowSums A k) (i : n) :
    ∃ j : n, A i j ≠ 0 ∧ 0 < modularityMatrix A i j := by
  classical
  have : Nonempty n := ⟨i⟩
  have hsum := sum_modularityMatrix_row (totalRowSum_pos_of_pos_rowSums hr).ne' i
  have hex : ∃ j : n, 0 < modularityMatrix A i j := by
    by_contra h; push Not at h
    have hrow_zero : ∀ j : n, modularityMatrix A i j = 0 := fun j ↦ by
      have hnz : ∑ k : n, (-modularityMatrix A i k) = 0 := by
        rw [Finset.sum_neg_distrib, hsum, neg_zero]
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ neg_nonneg.mpr (h k)).mp
        hnz j (Finset.mem_univ j)]
    have hAsym := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    let c : ℝ := (totalRowSum A)⁻¹ * rowSums A i
    have hmul : A *ᵥ (Pi.single i (1 : ℝ)) = A *ᵥ (c • fun _ : n ↦ (1 : ℝ)) := by
      ext j; have hj := hrow_zero j; rw [modularityMatrix_apply] at hj
      have hAji : A j i = c * rowSums A j := by rw [hAsym.apply i j]; dsimp only [c]; linarith
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul, ← rowSums_eq_mulVec, hAji]
    have hvec := (Matrix.mulVec_injective_of_isUnit hA.isUnit) hmul
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card n)
    obtain ⟨k, hki⟩ : ∃ k : n, k ≠ i := if ha : a = i then ⟨b, ha ▸ hab.symm⟩ else ⟨a, ha⟩
    have hi_val := congr_fun hvec i; have hk_val := congr_fun hvec k
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hki, Pi.smul_apply, smul_eq_mul,
      mul_one] at hi_val hk_val; linarith
  rcases hex with ⟨j, hj⟩; exact ⟨j, (pos_of_modularityMatrix_pos hr hj).ne', hj⟩

/-- **Strict off-diagonal positive modularity weight for zero-diagonal matrices**: if `A` has zero
diagonal (`∀ k, A k k = 0`) and strictly positive row sums, then every vertex `i` has a distinct
neighbor `j ≠ i` with `A i j ≠ 0` and `0 < modularityMatrix A i j`. -/
theorem exists_offDiag_pos_modularityMatrix_of_zero_diag {A : Matrix n n ℝ}
    (hdiag : ∀ k : n, A k k = 0) (hr : ∀ k : n, 0 < rowSums A k) (i : n) :
    ∃ j : n, j ≠ i ∧ A i j ≠ 0 ∧ 0 < modularityMatrix A i j := by
  classical
  have : Nonempty n := ⟨i⟩; have hT := totalRowSum_pos_of_pos_rowSums hr
  have hBii : modularityMatrix A i i < 0 := by
    rw [modularityMatrix_apply, hdiag i, zero_sub, neg_lt_zero]
    exact mul_pos (inv_pos.mpr hT) (mul_pos (hr i) (hr i))
  have herase := (Finset.add_sum_erase Finset.univ
    (fun j ↦ modularityMatrix A i j) (Finset.mem_univ i)).trans (sum_modularityMatrix_row hT.ne' i)
  have hex : ∃ j ∈ Finset.univ.erase i, 0 < modularityMatrix A i j := by
    by_contra h; push Not at h; linarith [Finset.sum_nonpos h]
  rcases hex with ⟨j, hjmem, hjpos⟩
  exact ⟨j, (Finset.mem_erase.mp hjmem).1, (pos_of_modularityMatrix_pos hr hjpos).ne', hjpos⟩

end PositiveModularityWeights

/-! ### 3. Parallel Luby weighted matching and pairwise-plus-singleton aggregation -/

section LubyMatching

variable {n : Type*}

/-- Symmetric undirected edge weight `(W u v + W v u) / 2` evaluated on unordered pairs `Sym2 n`.
When `W` is symmetric, this agrees identically with `W u v`. -/
noncomputable def symEdgeWeight (W : Matrix n n ℝ) (e : Sym2 n) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (W u v + W v u) / 2, fun u v ↦ by ring⟩ e

/-- Definitional expansion of `symEdgeWeight`. -/
theorem symEdgeWeight_def (W : Matrix n n ℝ) (e : Sym2 n) :
    symEdgeWeight W e = Sym2.lift ⟨fun u v ↦ (W u v + W v u) / 2, fun u v ↦ by ring⟩ e := by rfl

/-- Evaluation of `symEdgeWeight` on an unordered pair `s(u, v)`. -/
@[simp] theorem symEdgeWeight_mk (W : Matrix n n ℝ) (u v : n) :
    symEdgeWeight W s(u, v) = (W u v + W v u) / 2 := by rfl

/-- On a symmetric matrix `W`, `symEdgeWeight W s(u, v) = W u v`. -/
theorem symEdgeWeight_mk_of_isSymm {W : Matrix n n ℝ} (hW : W.IsSymm) (u v : n) :
    symEdgeWeight W s(u, v) = W u v := by rw [symEdgeWeight_mk, hW.apply u v]; ring

/-- Evaluation of `symEdgeWeight` on a diagonal pair `s(u, u)`. -/
theorem symEdgeWeight_mk_self (W : Matrix n n ℝ) (u : n) :
    symEdgeWeight W s(u, u) = W u u := by rw [symEdgeWeight_mk]; ring

/-- Adjacency of distinct undirected edges: `e₁` and `e₂` are distinct unordered pairs sharing at
least one vertex `v`. -/
def edgeNeighbor (e₁ e₂ : Sym2 n) : Prop :=
  e₁ ≠ e₂ ∧ ∃ v : n, v ∈ e₁ ∧ v ∈ e₂

/-- Definitional expansion of `edgeNeighbor`. -/
theorem edgeNeighbor_def (e₁ e₂ : Sym2 n) :
    edgeNeighbor e₁ e₂ = (e₁ ≠ e₂ ∧ ∃ v : n, v ∈ e₁ ∧ v ∈ e₂) := by rfl

/-- Characterization of `edgeNeighbor`. -/
@[simp] theorem edgeNeighbor_iff (e₁ e₂ : Sym2 n) :
    edgeNeighbor e₁ e₂ ↔ e₁ ≠ e₂ ∧ ∃ v : n, v ∈ e₁ ∧ v ∈ e₂ := by rfl

/-- Symmetry of the edge-adjacency relation `edgeNeighbor`. -/
theorem edgeNeighbor_symm {e₁ e₂ : Sym2 n} : edgeNeighbor e₁ e₂ ↔ edgeNeighbor e₂ e₁ := by
  simp only [edgeNeighbor_iff, ne_comm]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_comm

section LubyPartition

variable [Fintype n]

/-- **Parallel Luby local-maximum weighted matching**: all non-diagonal unordered pairs `e` with
strictly positive edge weight `symEdgeWeight W e > 0` whose weight strictly exceeds that of every
non-diagonal neighboring edge `e'`. -/
noncomputable def lubyMatching (W : Matrix n n ℝ) : Finset (Sym2 n) := by
  classical
  exact Finset.univ.filter fun e ↦
    ¬ e.IsDiag ∧ 0 < symEdgeWeight W e ∧
      ∀ e' : Sym2 n, edgeNeighbor e e' → ¬ e'.IsDiag → symEdgeWeight W e' < symEdgeWeight W e

/-- Membership characterization for `lubyMatching`. -/
@[simp] theorem mem_lubyMatching_iff (W : Matrix n n ℝ) (e : Sym2 n) :
    e ∈ lubyMatching W ↔
      ¬ e.IsDiag ∧ 0 < symEdgeWeight W e ∧
        ∀ e' : Sym2 n, edgeNeighbor e e' → ¬ e'.IsDiag →
          symEdgeWeight W e' < symEdgeWeight W e := by
  classical
  simp [lubyMatching]

/-- Any edge in `lubyMatching W` is non-diagonal. -/
theorem not_isDiag_of_mem_lubyMatching {W : Matrix n n ℝ} {e : Sym2 n} (he : e ∈ lubyMatching W) :
    ¬ e.IsDiag := ((mem_lubyMatching_iff W e).mp he).1

/-- Any edge in `lubyMatching W` has strictly positive weight. -/
theorem symEdgeWeight_pos_of_mem_lubyMatching {W : Matrix n n ℝ} {e : Sym2 n}
    (he : e ∈ lubyMatching W) : 0 < symEdgeWeight W e := ((mem_lubyMatching_iff W e).mp he).2.1

/-- **Matching correctness**: distinct edges in `lubyMatching W` share no common vertex. -/
theorem lubyMatching_pairwise_disjoint (W : Matrix n n ℝ) {e₁ e₂ : Sym2 n}
    (he₁ : e₁ ∈ lubyMatching W) (he₂ : e₂ ∈ lubyMatching W) (hne : e₁ ≠ e₂) :
    ∀ v : n, ¬ (v ∈ e₁ ∧ v ∈ e₂) := by
  intro v ⟨hv₁, hv₂⟩; rw [mem_lubyMatching_iff] at he₁ he₂
  exact lt_asymm (he₁.2.2 e₂ ⟨hne, v, hv₁, hv₂⟩ he₂.1)
    (he₂.2.2 e₁ ⟨hne.symm, v, hv₂, hv₁⟩ he₁.1)

/-- Vertices not incident to any edge in `lubyMatching W`. -/
noncomputable def lubyUnmatched (W : Matrix n n ℝ) : Finset n := by
  classical
  exact Finset.univ.filter fun v ↦ ∀ e ∈ lubyMatching W, v ∉ e

/-- Membership characterization for `lubyUnmatched`. -/
@[simp] theorem mem_lubyUnmatched_iff (W : Matrix n n ℝ) (v : n) :
    v ∈ lubyUnmatched W ↔ ∀ e ∈ lubyMatching W, v ∉ e := by
  classical
  simp [lubyUnmatched]

variable [DecidableEq n]

/-- Set of Luby aggregates: two-vertex aggregates `e.toFinset` from `lubyMatching W` together with
singleton aggregates `{v}` for unmatched vertices `v ∈ lubyUnmatched W`. -/
noncomputable def lubyAggregateSet (W : Matrix n n ℝ) : Finset (Finset n) :=
  (lubyMatching W).image Sym2.toFinset ∪ (lubyUnmatched W).image singleton

/-- Membership characterization for `lubyAggregateSet`. -/
@[simp] theorem mem_lubyAggregateSet_iff (W : Matrix n n ℝ) (S : Finset n) :
    S ∈ lubyAggregateSet W ↔
      (∃ e ∈ lubyMatching W, e.toFinset = S) ∨ (∃ v ∈ lubyUnmatched W, {v} = S) := by
  simp [lubyAggregateSet]

/-- Indexed family of Luby aggregates `Subtype.val : lubyAggregateSet W → Finset n`. -/
noncomputable def lubyAggregates (W : Matrix n n ℝ) : lubyAggregateSet W → Finset n :=
  Subtype.val

/-- Definitional expansion of `lubyAggregates`. -/
theorem lubyAggregates_def (W : Matrix n n ℝ) : lubyAggregates W = Subtype.val := by rfl

/-- Evaluation of `lubyAggregates`. -/
@[simp] theorem lubyAggregates_apply (W : Matrix n n ℝ) (j : lubyAggregateSet W) :
    lubyAggregates W j = j.1 := by rfl

/-- Every Luby aggregate is nonempty. -/
theorem lubyAggregates_nonempty (W : Matrix n n ℝ) (j : lubyAggregateSet W) :
    (lubyAggregates W j).Nonempty := by
  rcases (mem_lubyAggregateSet_iff W j.1).mp j.2 with ⟨e, _, he⟩ | ⟨v, _, hv⟩
  · rw [lubyAggregates_apply, ← he]
    exact Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  · rw [lubyAggregates_apply, ← hv]; exact Finset.singleton_nonempty v

/-- Every Luby aggregate has cardinality at least `1`. -/
theorem one_le_card_lubyAggregates (W : Matrix n n ℝ) (j : lubyAggregateSet W) :
    1 ≤ (lubyAggregates W j).card := Finset.Nonempty.card_pos (lubyAggregates_nonempty W j)

/-- Every Luby aggregate has cardinality at most `2` (a matched pair or a singleton). -/
theorem card_lubyAggregates_le_two (W : Matrix n n ℝ) (j : lubyAggregateSet W) :
    (lubyAggregates W j).card ≤ 2 := by
  rcases (mem_lubyAggregateSet_iff W j.1).mp j.2 with ⟨e, he_mem, he⟩ | ⟨v, _, hv⟩
  · rw [lubyAggregates_apply, ← he,
      Sym2.card_toFinset_of_not_isDiag e (not_isDiag_of_mem_lubyMatching he_mem)]
  · rw [lubyAggregates_apply, ← hv, Finset.card_singleton]; norm_num

/-- **Aggregate-partition theorem for Luby matching**: `lubyAggregates W` is a valid
`Matrix.IsAggregatePartition` of the vertex set `n`. -/
theorem isAggregatePartition_lubyAggregates (W : Matrix n n ℝ) :
    Matrix.IsAggregatePartition (lubyAggregates W) := by
  refine ⟨fun j₁ j₂ hne ↦ ?_, fun v ↦ ?_⟩
  · have hS_ne : j₁.1 ≠ j₂.1 := Subtype.coe_ne_coe.mpr hne
    rcases (mem_lubyAggregateSet_iff W j₁.1).mp j₁.2 with ⟨e₁, he₁, he₁_eq⟩ | ⟨v₁, hv₁, hv₁_eq⟩ <;>
      rcases (mem_lubyAggregateSet_iff W j₂.1).mp j₂.2 with
        ⟨e₂, he₂, he₂_eq⟩ | ⟨v₂, hv₂, hv₂_eq⟩
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [lubyAggregates_apply, ← he₁_eq, Sym2.mem_toFinset] at hx₁
      rw [lubyAggregates_apply, ← he₂_eq, Sym2.mem_toFinset] at hx₂
      exact lubyMatching_pairwise_disjoint W he₁ he₂
        (fun heq ↦ hS_ne (by rw [← he₁_eq, ← he₂_eq, heq])) x ⟨hx₁, hx₂⟩
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [lubyAggregates_apply, ← he₁_eq, Sym2.mem_toFinset] at hx₁
      rw [lubyAggregates_apply, ← hv₂_eq, Finset.mem_singleton] at hx₂
      exact ((mem_lubyUnmatched_iff W v₂).mp hv₂ e₁ he₁) (hx₂ ▸ hx₁)
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [lubyAggregates_apply, ← hv₁_eq, Finset.mem_singleton] at hx₁
      rw [lubyAggregates_apply, ← he₂_eq, Sym2.mem_toFinset] at hx₂
      exact ((mem_lubyUnmatched_iff W v₁).mp hv₁ e₂ he₂) (hx₁ ▸ hx₂)
    · dsimp only [Function.onFun]
      rw [lubyAggregates_apply, lubyAggregates_apply, ← hv₁_eq, ← hv₂_eq]
      exact Finset.disjoint_singleton.mpr fun heq ↦ hS_ne (by rw [← hv₁_eq, ← hv₂_eq, heq])
  · by_cases hm : ∃ e ∈ lubyMatching W, v ∈ e
    · rcases hm with ⟨e, he, hve⟩
      exact ⟨⟨e.toFinset, (mem_lubyAggregateSet_iff W e.toFinset).mpr (Or.inl ⟨e, he, rfl⟩)⟩,
        Sym2.mem_toFinset.mpr hve⟩
    · push Not at hm
      exact ⟨⟨{v}, (mem_lubyAggregateSet_iff W {v}).mpr
        (Or.inr ⟨v, (mem_lubyUnmatched_iff W v).mpr hm, rfl⟩)⟩, Finset.mem_singleton_self v⟩

/-- **Aggregate count reduction identity**: each matched edge reduces the coarse vertex count by
one, so `(lubyAggregateSet W).card + (lubyMatching W).card = Fintype.card n`. -/
theorem card_lubyAggregateSet_add_card_lubyMatching (W : Matrix n n ℝ) :
    (lubyAggregateSet W).card + (lubyMatching W).card = Fintype.card n := by
  let M : Finset (Finset n) := (lubyMatching W).image Sym2.toFinset
  let U : Finset (Finset n) := (lubyUnmatched W).image singleton
  have hdisjMU : Disjoint M U := Finset.disjoint_left.mpr fun S hSM hSU ↦ by
    rcases Finset.mem_image.mp hSM with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hSU with ⟨v, _, hv⟩
    have h2 := Sym2.card_toFinset_of_not_isDiag e (not_isDiag_of_mem_lubyMatching he)
    rw [← hv, Finset.card_singleton] at h2; norm_num at h2
  have hM_card : M.card = (lubyMatching W).card :=
    Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e₁) with ⟨v, hv⟩
      exact lubyMatching_pairwise_disjoint W he₁ he₂ hne v
        ⟨Sym2.mem_toFinset.mp hv, Sym2.mem_toFinset.mp (heq ▸ hv)⟩
  have hU_card : U.card = (lubyUnmatched W).card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h
  have hpart := isAggregatePartition_lubyAggregates W
  have hsum_card : ∑ S ∈ lubyAggregateSet W, S.card = Fintype.card n := by
    have hdisj : Set.PairwiseDisjoint (lubyAggregateSet W : Set (Finset n)) id :=
      fun S₁ hS₁ S₂ hS₂ hne ↦ @hpart.1 ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ fun h ↦ hne (congrArg Subtype.val h)
    have hbiUnion : (lubyAggregateSet W).biUnion id = Finset.univ := by
      ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      rcases hpart.2 v with ⟨⟨S, hS⟩, hvS⟩; exact ⟨S, hS, hvS⟩
    simpa [id_eq, hbiUnion] using (Finset.card_biUnion hdisj).symm
  have hsumM : ∑ S ∈ M, S.card = 2 * M.card := by
    rw [Finset.sum_congr rfl fun S hS ↦ show S.card = 2 from by
      rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩
      exact Sym2.card_toFinset_of_not_isDiag e (not_isDiag_of_mem_lubyMatching he),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumU : ∑ S ∈ U, S.card = U.card := by
    rw [Finset.sum_congr rfl fun S hS ↦ show S.card = 1 from by
      rcases Finset.mem_image.mp hS with ⟨v, _, rfl⟩; exact Finset.card_singleton v,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_split : ∑ S ∈ lubyAggregateSet W, S.card = 2 * M.card + U.card := by
    change ∑ S ∈ M ∪ U, S.card = _; rw [Finset.sum_union hdisjMU, hsumM, hsumU]
  have hcard_agg : (lubyAggregateSet W).card = M.card + U.card :=
    Finset.card_union_of_disjoint hdisjMU
  omega

end LubyPartition

end LubyMatching

/-! ### 4. Coarsening invariance of the modularity matrix -/

section CoarseningInvariance

variable {n J : Type*} [Fintype n]

section WithFintypeJ

variable [Fintype J]

/-- **Coarse degree preservation**: under an aggregate partition `G`, the row sums of
`A_c = Pᵀ A P` equal `Pᵀ *ᵥ rowSums A`. -/
theorem rowSums_amgCoarseMatrix_aggProlongation {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) (A : Matrix n n ℝ) :
    rowSums (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G)) = (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ *ᵥ rowSums A := by
  rw [rowSums_eq_mulVec, Matrix.amgCoarseMatrix_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hG.aggProlongation_mulVec_const_one, ← rowSums_eq_mulVec]

/-- Under an aggregate partition with nonempty aggregates, strictly positive fine row sums imply
strictly positive coarse row sums. -/
theorem pos_rowSums_amgCoarseMatrix_aggProlongation {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) {A : Matrix n n ℝ} (hr : ∀ i : n, 0 < rowSums A i)
    (hne : ∀ j : J, (G j).Nonempty) (j : J) :
    0 < rowSums (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G)) j := by
  rw [rowSums_amgCoarseMatrix_aggProlongation hG A, Matrix.aggProlongation_transpose_mulVec]
  exact Finset.sum_pos (fun i _ ↦ hr i) (hne j)

/-- **Total degree conservation**: `totalRowSum (Pᵀ A P) = totalRowSum A` under any aggregate
partition `G`. -/
theorem totalRowSum_amgCoarseMatrix_aggProlongation {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) (A : Matrix n n ℝ) :
    totalRowSum (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G)) = totalRowSum A := by
  simpa only [totalRowSum_def, rowSums_apply] using
    hG.sum_amgCoarseMatrix_aggProlongation (R := ℝ) A

/-- **Coarse modularity matrix invariance**: `Pᵀ B P = modularityMatrix (Pᵀ A P)` under any
aggregate partition `G`. -/
theorem amgCoarseMatrix_modularityMatrix_eq {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) (A : Matrix n n ℝ) :
    Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ (modularityMatrix A)
      (Matrix.aggProlongation G) =
      modularityMatrix (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
        (Matrix.aggProlongation G)) := by
  ext j₁ j₂; simp only [Matrix.amgCoarseMatrix_aggProlongation_apply, modularityMatrix_apply]
  have hT := totalRowSum_amgCoarseMatrix_aggProlongation hG A
  have hr (j : J) : rowSums (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G)) j = ∑ k ∈ G j, rowSums A k := by
    rw [rowSums_amgCoarseMatrix_aggProlongation hG A, Matrix.aggProlongation_transpose_mulVec]
  rw [hT, hr j₁, hr j₂]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The coarse modularity matrix `modularityMatrix (Pᵀ A P)` also has zero row sums whenever
`totalRowSum A ≠ 0`. -/
theorem modularityMatrix_coarse_mulVec_const_one {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) {A : Matrix n n ℝ} (hT : totalRowSum A ≠ 0) :
    modularityMatrix (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G)) *ᵥ (fun _ ↦ 1) = 0 :=
  modularityMatrix_mulVec_const_one (by rwa [totalRowSum_amgCoarseMatrix_aggProlongation hG A])

/-- **Trace equivalence for modularity functional under coarsening**: `modularityFunctional A G`
equals `(totalRowSum A)⁻¹` times the trace of `modularityMatrix (Pᵀ A P)`. -/
theorem modularityFunctional_eq_trace_coarse {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) (A : Matrix n n ℝ) :
    modularityFunctional A G =
      (totalRowSum A)⁻¹ *
        (modularityMatrix (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
          (Matrix.aggProlongation G))).trace := by
  rw [modularityFunctional_eq_trace, amgCoarseMatrix_modularityMatrix_eq hG A]

end WithFintypeJ

/-- **Positive-definiteness inheritance under aggregate partition**: if `A` is positive definite
and every aggregate in `G` is nonempty, then `Pᵀ A P` is positive definite. -/
theorem posDef_coarseMatrix_of_aggPartition [Finite J] {G : J → Finset n}
    (hG : Matrix.IsAggregatePartition G) (hne : ∀ j : J, (G j).Nonempty) {A : Matrix n n ℝ}
    (hA : A.PosDef) :
    (Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G)).PosDef :=
  Matrix.posDef_amgCoarseMatrix_aggProlongation hA hG.isAggregateFamily hne

/-- **Coarse-graph sparsity correspondence**: a nonzero coarse entry `(Pᵀ A P) j₁ j₂ ≠ 0` implies
at least one fine edge `(k, l)` between `G j₁` and `G j₂` with `A k l ≠ 0`. -/
theorem exists_mem_ne_zero_of_amgCoarseMatrix_aggProlongation_ne_zero {G : J → Finset n}
    {A : Matrix n n ℝ} {j₁ j₂ : J}
    (h : Matrix.amgCoarseMatrix (Matrix.aggProlongation G : Matrix n J ℝ)ᵀ A
      (Matrix.aggProlongation G) j₁ j₂ ≠ 0) :
    ∃ k ∈ G j₁, ∃ l ∈ G j₂, A k l ≠ 0 := by
  rw [Matrix.amgCoarseMatrix_aggProlongation_apply] at h; by_contra hzero; push Not at hzero
  exact h (Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ hzero k hk l hl)

end CoarseningInvariance

/-! ### 5. Auxiliary near-null strength-of-connection matrix -/

section NearNullStrength

variable {n : Type*}

/-- Auxiliary strength-of-connection matrix `Ā` derived from `A` and a near-null vector `w`:
`Ā i j = -(w i * A i j * w j)` for `i ≠ j`, and `Ā i i = 0`. -/
def nearNullStrengthMatrix [DecidableEq n] (A : Matrix n n ℝ) (w : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -(w i * A i j * w j)

/-- Definitional expansion of `nearNullStrengthMatrix`. -/
theorem nearNullStrengthMatrix_def [DecidableEq n] (A : Matrix n n ℝ) (w : n → ℝ) :
    nearNullStrengthMatrix A w =
      Matrix.of fun i j ↦ if i = j then 0 else -(w i * A i j * w j) := by rfl

/-- Diagonal entries of `nearNullStrengthMatrix A w` vanish. -/
@[simp] theorem nearNullStrengthMatrix_apply_eq [DecidableEq n] (A : Matrix n n ℝ)
    (w : n → ℝ) (i : n) : nearNullStrengthMatrix A w i i = 0 := by
  simp [nearNullStrengthMatrix_def]

/-- Off-diagonal entries of `nearNullStrengthMatrix A w` equal `-(w i * A i j * w j)`. -/
@[simp] theorem nearNullStrengthMatrix_apply_ne [DecidableEq n] (A : Matrix n n ℝ)
    (w : n → ℝ) {i j : n} (hij : i ≠ j) :
    nearNullStrengthMatrix A w i j = -(w i * A i j * w j) := by
  simp [nearNullStrengthMatrix_def, hij]

/-- Zero-diagonal property of `nearNullStrengthMatrix A w`. -/
theorem nearNullStrengthMatrix_diag [DecidableEq n] (A : Matrix n n ℝ) (w : n → ℝ) (i : n) :
    nearNullStrengthMatrix A w i i = 0 := nearNullStrengthMatrix_apply_eq A w i

/-- If `A` is symmetric, then `nearNullStrengthMatrix A w` is symmetric. -/
theorem isSymm_nearNullStrengthMatrix [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (w : n → ℝ) : (nearNullStrengthMatrix A w).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp only [Matrix.transpose_apply, nearNullStrengthMatrix_apply_ne _ _ hij,
      nearNullStrengthMatrix_apply_ne _ _ (Ne.symm hij), hA.apply i j]; ring

/-- **Row-sum identity for `nearNullStrengthMatrix`**:
`rowSums (nearNullStrengthMatrix A w) i = A i i * w i ^ 2 - w i * (A *ᵥ w) i`. -/
theorem rowSums_nearNullStrengthMatrix [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (w : n → ℝ) (i : n) :
    rowSums (nearNullStrengthMatrix A w) i = A i i * w i ^ 2 - w i * (A *ᵥ w) i := by
  rw [rowSums_apply]
  have hsplit : ∑ j : n, nearNullStrengthMatrix A w i j =
      (∑ j : n, -(w i * A i j * w j)) + w i * A i i * w i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ -(w i * A i j * w j)) (Finset.mem_univ i),
      nearNullStrengthMatrix_apply_eq, zero_add, Finset.sum_congr rfl fun j hj ↦
        nearNullStrengthMatrix_apply_ne A w (Finset.mem_erase.mp hj).1.symm]; ring
  rw [hsplit]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]; ring

/-- Characterization of positive row sums for `nearNullStrengthMatrix A w`. -/
theorem pos_rowSums_nearNullStrengthMatrix_iff [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (w : n → ℝ) (i : n) :
    0 < rowSums (nearNullStrengthMatrix A w) i ↔ w i * (A *ᵥ w) i < A i i * w i ^ 2 := by
  rw [rowSums_nearNullStrengthMatrix, sub_pos]

/-- **Near-null residual criterion for positive strength row sums**: if `w i ≠ 0` and
`‖(A *ᵥ w) i‖ < A i i * |w i|`, then `0 < rowSums (nearNullStrengthMatrix A w) i`. -/
theorem pos_rowSums_nearNullStrengthMatrix_of_norm_lt [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {w : n → ℝ} {i : n} (hwi : w i ≠ 0) (hlt : ‖(A *ᵥ w) i‖ < A i i * |w i|) :
    0 < rowSums (nearNullStrengthMatrix A w) i := by
  rw [pos_rowSums_nearNullStrengthMatrix_iff]; rw [Real.norm_eq_abs] at hlt
  calc w i * (A *ᵥ w) i
    _ ≤ |w i * (A *ᵥ w) i| := le_abs_self _
    _ = |w i| * |(A *ᵥ w) i| := abs_mul _ _
    _ < |w i| * (A i i * |w i|) := mul_lt_mul_of_pos_left hlt (abs_pos.mpr hwi)
    _ = A i i * w i ^ 2 := by rw [← sq_abs (w i)]; ring

/-- Combining zero diagonal with the near-null residual condition guarantees a strictly positive
off-diagonal modularity weight incident to every vertex in `nearNullStrengthMatrix A w`. -/
theorem exists_offDiag_pos_modularityMatrix_nearNullStrengthMatrix [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {w : n → ℝ} (hw : ∀ i : n, w i ≠ 0)
    (hlt : ∀ i : n, ‖(A *ᵥ w) i‖ < A i i * |w i|) (i : n) :
    ∃ j : n, j ≠ i ∧
      nearNullStrengthMatrix A w i j ≠ 0 ∧ 0 < modularityMatrix (nearNullStrengthMatrix A w) i j :=
  exists_offDiag_pos_modularityMatrix_of_zero_diag (nearNullStrengthMatrix_diag A w)
    (fun k ↦ pos_rowSums_nearNullStrengthMatrix_of_norm_lt A (hw k) (hlt k)) i

end NearNullStrength

/-! ### 6. Smoothed aggregation AMG (SA-AMG) and concrete `Fin 4` witness -/

section SmoothedAggregation

/-- If `D` is positive definite, `A ≤ D` in Loewner order, and `0 ≤ ω < 1`, then `D - ω • A` is
positive definite. -/
theorem posDef_sub_smul_of_posDef_le {n : Type*} {A D : Matrix n n ℝ} (hD : D.PosDef)
    (hAD : A ≤ D) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) : (D - ω • A).PosDef := by
  have heq : D - ω • A = (1 - ω) • D + ω • (D - A) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq]; exact (hD.smul (sub_pos.mpr hω1)).add_posSemidef ((Matrix.le_iff.mp hAD).smul hω0)

variable {n J : Type*} [Fintype n] [DecidableEq n]

/-- The SA-AMG smoothed prolongation operator `P̃ = (1 - ω • D⁻¹ * A) * P`. -/
noncomputable def saProlongation (A D : Matrix n n ℝ) (ω : ℝ) (P : Matrix n J ℝ) : Matrix n J ℝ :=
  (1 - ω • D⁻¹ * A) * P

/-- Definitional expansion of `saProlongation`. -/
theorem saProlongation_def (A D : Matrix n n ℝ) (ω : ℝ) (P : Matrix n J ℝ) :
    saProlongation A D ω P = (1 - ω • D⁻¹ * A) * P := by rfl

/-- At smoothing weight `ω = 0`, `saProlongation` reduces to the unsmoothed prolongation `P`. -/
@[simp] theorem saProlongation_zero_omega (A D : Matrix n n ℝ) (P : Matrix n J ℝ) :
    saProlongation A D 0 P = P := by simp [saProlongation_def]

/-- Smoothed prolongation of `0` vanishes. -/
@[simp] theorem saProlongation_zero_prolongation (A D : Matrix n n ℝ) (ω : ℝ) :
    saProlongation A D ω (0 : Matrix n J ℝ) = 0 := by simp [saProlongation_def]

/-- Vector action of `saProlongation`. -/
theorem saProlongation_mulVec [Fintype J] (A D : Matrix n n ℝ) (ω : ℝ) (P : Matrix n J ℝ)
    (u : J → ℝ) : saProlongation A D ω P *ᵥ u = (1 - ω • D⁻¹ * A) *ᵥ (P *ᵥ u) := by
  rw [saProlongation_def, Matrix.mulVec_mulVec]

/-- The SA-AMG Galerkin coarse-grid matrix `A_c = P̃ᵀ * A * P̃`. -/
noncomputable def saCoarseMatrix (A D : Matrix n n ℝ) (ω : ℝ) (P : Matrix n J ℝ) : Matrix J J ℝ :=
  Matrix.amgCoarseMatrix (saProlongation A D ω P)ᵀ A (saProlongation A D ω P)

/-- Definitional expansion of `saCoarseMatrix`. -/
theorem saCoarseMatrix_def (A D : Matrix n n ℝ) (ω : ℝ) (P : Matrix n J ℝ) :
    saCoarseMatrix A D ω P =
      Matrix.amgCoarseMatrix (saProlongation A D ω P)ᵀ A (saProlongation A D ω P) := by rfl

/-- Symmetry inheritance for `saCoarseMatrix`. -/
theorem isSymm_saCoarseMatrix {A : Matrix n n ℝ} (hA : A.IsSymm) (D : Matrix n n ℝ) (ω : ℝ)
    (P : Matrix n J ℝ) : (saCoarseMatrix A D ω P).IsSymm := by
  simpa only [saCoarseMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_amgCoarseMatrix
      (Matrix.isHermitian_iff_isSymm.mpr hA) (saProlongation A D ω P))

/-- Positive-semidefiniteness inheritance for `saCoarseMatrix`. -/
theorem posSemidef_saCoarseMatrix [Finite J] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (D : Matrix n n ℝ) (ω : ℝ) (P : Matrix n J ℝ) : (saCoarseMatrix A D ω P).PosSemidef := by
  cases nonempty_fintype J; rw [saCoarseMatrix_def, Matrix.amgCoarseMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same (saProlongation A D ω P)

/-- **Positive-definiteness of `saCoarseMatrix`**: if `A` is positive definite, the smoother
propagation matrix `1 - ω • D⁻¹ * A` is invertible, and `P.mulVec` is injective, then
`saCoarseMatrix A D ω P` is positive definite. -/
theorem posDef_saCoarseMatrix [Fintype J] {A : Matrix n n ℝ} (hA : A.PosDef) {D : Matrix n n ℝ}
    {ω : ℝ} (hS : IsUnit (1 - ω • D⁻¹ * A)) {P : Matrix n J ℝ}
    (hP : Function.Injective P.mulVec) : (saCoarseMatrix A D ω P).PosDef := by
  have hinj : Function.Injective (saProlongation A D ω P).mulVec := by
    intro u₁ u₂ hu; rw [saProlongation_mulVec, saProlongation_mulVec] at hu
    exact hP (Matrix.mulVec_injective_of_isUnit hS hu)
  simpa only [saCoarseMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_amgCoarseMatrix hA hinj

/-- Invertibility criterion for the smoother propagation factor: if `D.PosDef` and
`(D - ω • A).PosDef`, then `1 - ω • D⁻¹ * A` is a unit. -/
theorem isUnit_one_sub_smul_inv_mul_of_posDef_sub {A D : Matrix n n ℝ} (hD : D.PosDef) {ω : ℝ}
    (hS : (D - ω • A).PosDef) : IsUnit (1 - ω • D⁻¹ * A) := by
  have hfac : D⁻¹ * (D - ω • A) = 1 - ω • D⁻¹ * A := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul D (D.isUnit_iff_isUnit_det.mp hD.isUnit),
      Matrix.mul_smul, Matrix.smul_mul]
  rw [← hfac]; exact (Matrix.isUnit_nonsing_inv_iff.mpr hD.isUnit).mul hS.isUnit

/-- Positive definiteness of `saCoarseMatrix` whenever `A.PosDef`, `D.PosDef`, `(D - ω • A).PosDef`,
and `P.mulVec` is injective. -/
theorem posDef_saCoarseMatrix_of_posDef_sub [Fintype J] {A D : Matrix n n ℝ} (hA : A.PosDef)
    (hD : D.PosDef) {ω : ℝ} (hS : (D - ω • A).PosDef) {P : Matrix n J ℝ}
    (hP : Function.Injective P.mulVec) : (saCoarseMatrix A D ω P).PosDef :=
  posDef_saCoarseMatrix hA (isUnit_one_sub_smul_inv_mul_of_posDef_sub hD hS) hP

/-- **SA-AMG coarse positive definiteness for `A ≤ D` smoothers**: if `A.PosDef`, `D.PosDef`,
`A ≤ D` (covering e.g. the `ℓ₁` smoother), `0 ≤ ω < 1`, and `P.mulVec` is injective, then
`saCoarseMatrix A D ω P` is positive definite. -/
theorem posDef_saCoarseMatrix_of_posDef_le [Fintype J] {A D : Matrix n n ℝ} (hA : A.PosDef)
    (hD : D.PosDef) (hAD : A ≤ D) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1) {P : Matrix n J ℝ}
    (hP : Function.Injective P.mulVec) : (saCoarseMatrix A D ω P).PosDef :=
  posDef_saCoarseMatrix_of_posDef_sub hA hD (posDef_sub_smul_of_posDef_le hD hAD hω0 hω1) hP

/-- **SA-AMG coarse positive definiteness for aggregation prolongation**: for any aggregate family
`G` of nonempty aggregates with `A.PosDef`, `D.PosDef`, `A ≤ D`, and `0 ≤ ω < 1`,
`saCoarseMatrix A D ω (Matrix.aggProlongation G)` is positive definite. -/
theorem posDef_saCoarseMatrix_aggProlongation_of_posDef_le [Finite J] {A D : Matrix n n ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (hAD : A ≤ D) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω < 1)
    {G : J → Finset n} (hG : Matrix.IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) :
    (saCoarseMatrix A D ω (Matrix.aggProlongation G)).PosDef := by
  cases nonempty_fintype J
  exact posDef_saCoarseMatrix_of_posDef_le hA hD hAD hω0 hω1
    (hG.aggProlongation_mulVec_injective (R := ℝ) hne)

/-- Specialization of `posDef_saCoarseMatrix_aggProlongation_of_posDef_le` to `ω = 2 / 3`. -/
theorem posDef_saCoarseMatrix_two_thirds_of_posDef_le [Finite J] {A D : Matrix n n ℝ}
    (hA : A.PosDef) (hD : D.PosDef) (hAD : A ≤ D) {G : J → Finset n}
    (hG : Matrix.IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) :
    (saCoarseMatrix A D (2 / 3 : ℝ) (Matrix.aggProlongation G)).PosDef :=
  posDef_saCoarseMatrix_aggProlongation_of_posDef_le hA hD hAD (by norm_num) (by norm_num) hG hne

/-- **Loewner energy smoothing bound**: when `A.PosDef`, `D.PosDef`, `0 < ω`, and
`(2 • D - ω • A).PosDef` (e.g. damped Jacobi with `0 < ω < 2 / ρ(D⁻¹ A)`), the smoothed
prolongation reduces the coarse quadratic form: `saCoarseMatrix A D ω P ≤ Pᵀ * A * P`. -/
theorem saCoarseMatrix_le_amgCoarseMatrix_of_posDef_two_smul_sub [Finite J] {A D : Matrix n n ℝ}
    (hA : A.PosDef) (hD : D.PosDef) {ω : ℝ} (hω : 0 < ω) (h2D : (2 • D - ω • A).PosDef)
    (P : Matrix n J ℝ) :
    saCoarseMatrix A D ω P ≤ Matrix.amgCoarseMatrix Pᵀ A P := by
  cases nonempty_fintype J
  have hAsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hDsym : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  have hsymm : (Matrix.amgCoarseMatrix Pᵀ A P - saCoarseMatrix A D ω P).IsSymm :=
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_amgCoarseMatrix hA.isHermitian P) :
      (Matrix.amgCoarseMatrix Pᵀ A P).IsSymm).sub (isSymm_saCoarseMatrix hAsym D ω P)
  rw [loewner_le_iff_dotProduct_mulVec hsymm]; intro u
  set v : n → ℝ := P *ᵥ u; set B : Matrix n n ℝ := ω⁻¹ • D
  have hB : B.PosDef := hD.smul (inv_pos.mpr hω)
  have hBinv : B⁻¹ = ω • D⁻¹ := Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hω.ne', one_smul,
      Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hD.isUnit)])
  have hid := energyQuad_sub_one_sub_inv_mul hAsym hB.isUnit v
  have hBA_pd : (Bᵀ + B - A).PosDef := by
    rw [show Bᵀ + B - A = ω⁻¹ • (2 • D - ω • A) by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
        hDsym.apply i j, B, Matrix.smul_apply, smul_eq_mul]; field_simp [hω.ne']; ring]
    exact h2D.smul (inv_pos.mpr hω)
  have hnonneg : 0 ≤ dotProduct (B⁻¹ *ᵥ (A *ᵥ v)) ((Bᵀ + B - A) *ᵥ (B⁻¹ *ᵥ (A *ᵥ v))) := by
    simpa only [star_trivial] using hBA_pd.posSemidef.dotProduct_mulVec_nonneg (B⁻¹ *ᵥ (A *ᵥ v))
  have hlhs : dotProduct u (saCoarseMatrix A D ω P *ᵥ u) =
      Matrix.energyQuad A ((1 - ω • D⁻¹ * A) *ᵥ v) := by
    rw [saCoarseMatrix_def, Matrix.amgCoarseMatrix_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      saProlongation_mulVec, Matrix.energyQuad_apply]
  have hrhs : dotProduct u (Matrix.amgCoarseMatrix Pᵀ A P *ᵥ u) = Matrix.energyQuad A v := by
    rw [Matrix.amgCoarseMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.energyQuad_apply]
  rw [hlhs, hrhs]; rw [show 1 - B⁻¹ * A = 1 - ω • D⁻¹ * A by rw [hBinv, Matrix.smul_mul]] at hid
  linarith

end SmoothedAggregation

section Witness

private def witStrength : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 3
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

private def witA : Matrix (Fin 4) (Fin 4) ℝ :=
  (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - witStrength

private lemma witStrength_eq_nearNull :
    nearNullStrengthMatrix witA (fun _ : Fin 4 ↦ (1 : ℝ)) = witStrength := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nearNullStrengthMatrix, witA, witStrength]

private lemma witA_quad (v : Fin 4 → ℝ) :
    dotProduct v (witA *ᵥ v) =
      4 * (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + 3 * (v 2 - v 3) ^ 2 +
        (6 * v 0 ^ 2 + 5 * v 1 ^ 2 + 6 * v 2 ^ 2 + 7 * v 3 ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, witA, witStrength, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue]; norm_num; ring

private lemma witA_posDef : witA.PosDef := by
  have hsym : witA.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [witA, witStrength]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun v hv ↦ ?_
  rw [star_trivial, witA_quad]; rcases Function.ne_iff.mp hv with ⟨i, hi⟩
  fin_cases i <;> dsimp at hi <;> nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (v 0),
    sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 0 - v 1),
    sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3)]

private lemma witA_le_twenty : witA ≤ (20 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [loewner_le_iff_dotProduct_mulVec
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [witA, witStrength])]
  intro v; rw [witA_quad]
  simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, Pi.smul_apply,
    Fin.sum_univ_four, Fin.isValue]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2), sq_nonneg (v 2 + v 3)]

private lemma witStrength_rowSums (i : Fin 4) : rowSums witStrength i = ![4, 5, 4, 3] i := by
  rw [rowSums_apply, Fin.sum_univ_four]; simp only [witStrength, Matrix.of_apply]
  fin_cases i <;> norm_num

private lemma witStrength_totalRowSum : totalRowSum witStrength = 16 := by
  rw [totalRowSum_def, Fin.sum_univ_four]; simp only [witStrength_rowSums]; norm_num

private lemma witMod_isSymm : (modularityMatrix witStrength).IsSymm :=
  isSymm_modularityMatrix (by ext i j; fin_cases i <;> fin_cases j <;> simp [witStrength])

private lemma witMod_offDiag_neg_other (u v : Fin 4) (huv : u ≠ v)
    (hs1 : s(u, v) ≠ s(0, 1)) (hs2 : s(u, v) ≠ s(2, 3)) :
    modularityMatrix witStrength u v < 0 := by
  rw [modularityMatrix_apply, witStrength_totalRowSum, witStrength_rowSums, witStrength_rowSums]
  fin_cases u <;> fin_cases v <;>
    first | exact absurd rfl huv | exact absurd rfl hs1 | exact absurd rfl hs2 |
      exact absurd Sym2.eq_swap hs1 | exact absurd Sym2.eq_swap hs2 |
      (simp [witStrength]; done) | (simp [witStrength]; norm_num)

private lemma wit_lubyMatching_eq :
    lubyMatching (modularityMatrix witStrength) = {s(0, 1), s(2, 3)} := by
  have hmem (a b c d : Fin 4) (hab : a ≠ b) (hval : 0 < modularityMatrix witStrength a b)
      (hdisj : ∀ x, x ∈ s(a, b) → x ∉ s(c, d))
      (hother : ∀ u v, u ≠ v → s(u, v) ≠ s(a, b) → s(u, v) ≠ s(c, d) →
        modularityMatrix witStrength u v < 0) :
      s(a, b) ∈ lubyMatching (modularityMatrix witStrength) := by
    rw [mem_lubyMatching_iff]; refine ⟨by simpa using hab, ?_, fun e' hne' hdiag' ↦ ?_⟩
    · rwa [symEdgeWeight_mk_of_isSymm witMod_isSymm]
    · induction e' using Sym2.ind with | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hdiag'
      rw [symEdgeWeight_mk_of_isSymm witMod_isSymm, symEdgeWeight_mk_of_isSymm witMod_isSymm]
      by_cases hcd : s(u, v) = s(c, d)
      · rcases (edgeNeighbor_iff _ _).mp hne' with ⟨_, x, hx1, hx2⟩
        exact absurd (hcd ▸ hx2) (hdisj x hx1)
      · exact (hother u v hdiag' hne'.1.symm hcd).trans hval
  have he01 : s(0, 1) ∈ lubyMatching (modularityMatrix witStrength) :=
    hmem 0 1 2 3 (by decide) (by rw [modularityMatrix_apply, witStrength_totalRowSum,
        witStrength_rowSums, witStrength_rowSums]; simp [witStrength]; norm_num)
      (by simp) witMod_offDiag_neg_other
  have he23 : s(2, 3) ∈ lubyMatching (modularityMatrix witStrength) :=
    hmem 2 3 0 1 (by decide) (by rw [modularityMatrix_apply, witStrength_totalRowSum,
        witStrength_rowSums, witStrength_rowSums]; simp [witStrength]; norm_num)
      (by simp) (fun u v huv h1 h2 ↦ witMod_offDiag_neg_other u v huv h2 h1)
  ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ he01) (fun h2 ↦ h2 ▸ he23)⟩
  induction e using Sym2.ind with | _ u v =>
  have hdiag := not_isDiag_of_mem_lubyMatching he; rw [Sym2.mk_isDiag_iff] at hdiag
  by_contra hneither; push Not at hneither
  have hpos := symEdgeWeight_pos_of_mem_lubyMatching he
  rw [symEdgeWeight_mk_of_isSymm witMod_isSymm] at hpos
  exact absurd (witMod_offDiag_neg_other u v hdiag hneither.1 hneither.2) (not_lt_of_gt hpos)

private lemma wit_not_mem_lubyUnmatched (v : Fin 4) :
    v ∉ lubyUnmatched (modularityMatrix witStrength) := by
  rw [mem_lubyUnmatched_iff, wit_lubyMatching_eq]; intro hv
  fin_cases v <;>
    first | exact hv s(0, 1) (by simp) (by decide) | exact hv s(2, 3) (by simp) (by decide)

/-- **Concrete `Fin 4` modularity, Luby matching, and SA-AMG witness**: there exist an SPD matrix
`A` of order `4` with near-null vector `w = 1` such that `W = nearNullStrengthMatrix A w` has
strictly positive row sums, `modularityMatrix W` has `lubyMatching` equal to `{s(0, 1), s(2, 3)}`,
the Luby aggregate partition has `2` aggregates of size `2`, coarse modularity satisfies
`amgCoarseMatrix Pᵀ (modularityMatrix W) P = modularityMatrix (amgCoarseMatrix Pᵀ W P)` with
zero coarse row sums and strictly positive modularity functional, and the `(2 / 3)`-smoothed
SA-AMG coarse matrix for `D = 20 • 1` is positive definite. -/
theorem exists_modularity_luby_sa_witness_fin_four :
    ∃ (A D : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ),
      A.PosDef ∧ D.PosDef ∧ A ≤ D ∧
      (∀ i : Fin 4, ‖(A *ᵥ w) i‖ < A i i * |w i|) ∧
      let W := nearNullStrengthMatrix A w
      let B := modularityMatrix W
      let G := lubyAggregates B
      let P := Matrix.aggProlongation G
      (∀ i : Fin 4, 0 < rowSums W i) ∧ (lubyMatching B = {s(0, 1), s(2, 3)}) ∧
      Matrix.IsAggregatePartition G ∧ (lubyAggregateSet B).card = 2 ∧ (∀ j, (G j).card = 2) ∧
      Matrix.amgCoarseMatrix Pᵀ B P = modularityMatrix (Matrix.amgCoarseMatrix Pᵀ W P) ∧
      modularityMatrix (Matrix.amgCoarseMatrix Pᵀ W P) *ᵥ (fun _ ↦ 1) = 0 ∧
      0 < modularityFunctional W G ∧ (saCoarseMatrix A D (2 / 3 : ℝ) P).PosDef := by
  let D : Matrix (Fin 4) (Fin 4) ℝ := (20 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let w : Fin 4 → ℝ := fun _ ↦ 1
  have hD : D.PosDef := (Matrix.PosDef.one).smul (by norm_num)
  have hnorm : ∀ i : Fin 4, ‖(witA *ᵥ w) i‖ < witA i i * |w i| := fun i ↦ by
    fin_cases i <;>
      simp [witA, witStrength, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
  refine ⟨witA, D, w, witA_posDef, hD, witA_le_twenty, hnorm, ?_⟩
  dsimp only; rw [witStrength_eq_nearNull]
  set B := modularityMatrix witStrength; set G := lubyAggregates B
  set P : Matrix (Fin 4) (lubyAggregateSet B) ℝ := Matrix.aggProlongation G
  have hrW : ∀ i : Fin 4, 0 < rowSums witStrength i := fun i ↦ by
    rw [witStrength_rowSums]; fin_cases i <;> norm_num
  have hpart : Matrix.IsAggregatePartition G := isAggregatePartition_lubyAggregates B
  have hcard_agg : (lubyAggregateSet B).card = 2 := by
    have := card_lubyAggregateSet_add_card_lubyMatching B
    have : (lubyMatching B).card = 2 := by rw [wit_lubyMatching_eq]; decide
    have := Fintype.card_fin 4; omega
  have hcard_each : ∀ j : lubyAggregateSet B, (G j).card = 2 := fun j ↦ by
    rcases (mem_lubyAggregateSet_iff B j.1).mp j.2 with ⟨e, he, hje⟩ | ⟨v, hv, _⟩
    · dsimp only [G]; rw [lubyAggregates_apply, ← hje,
        Sym2.card_toFinset_of_not_isDiag e (not_isDiag_of_mem_lubyMatching he)]
    · exact absurd hv (wit_not_mem_lubyUnmatched v)
  have hQ_pos : 0 < modularityFunctional witStrength G := by
    rw [modularityFunctional_def, witStrength_totalRowSum]
    have : Nonempty (lubyAggregateSet B) := ⟨⟨{0, 1}, (mem_lubyAggregateSet_iff B {0, 1}).mpr
      (Or.inl ⟨s(0, 1), by rw [wit_lubyMatching_eq]; simp, Sym2.toFinset_mk_eq⟩)⟩⟩
    refine mul_pos (by norm_num) (Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty)
    rcases (mem_lubyAggregateSet_iff B j.1).mp j.2 with ⟨e, he, hje⟩ | ⟨v, hv, _⟩
    · rw [wit_lubyMatching_eq] at he; dsimp only [G]; rw [lubyAggregates_apply, ← hje]
      rcases Finset.mem_insert.mp he with rfl | h2
      · rw [Sym2.toFinset_mk_eq]; simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
          modularityMatrix_apply, witStrength_totalRowSum, witStrength_rowSums]
        simp [witStrength]; norm_num
      · obtain rfl := Finset.mem_singleton.mp h2; rw [Sym2.toFinset_mk_eq]
        simp only [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), modularityMatrix_apply,
          witStrength_totalRowSum, witStrength_rowSums]; simp [witStrength]; norm_num
    · exact absurd hv (by simpa [B] using wit_not_mem_lubyUnmatched v)
  refine ⟨hrW, wit_lubyMatching_eq, hpart, hcard_agg, hcard_each,
    amgCoarseMatrix_modularityMatrix_eq hpart witStrength,
    modularityMatrix_coarse_mulVec_const_one hpart (totalRowSum_pos_of_pos_rowSums hrW).ne',
    hQ_pos, posDef_saCoarseMatrix_two_thirds_of_posDef_le witA_posDef hD witA_le_twenty
      hpart.isAggregateFamily (fun j ↦ lubyAggregates_nonempty B j)⟩

end Witness

end Papers.arxiv_2509_09023
