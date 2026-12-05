module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Mukherjee, Suvra Kanti
   Chakraborty, Arpita Das, "Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs",
   arXiv:2509.12342, https://arxiv.org/abs/2509.12342. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.LinearAlgebra.Matrix.BlockTrace
public import PaperLib.Combinatorics.SpectralGraph.CoronalEvaluation
public import PaperLib.Combinatorics.SpectralGraph.LineGraphSpectrum
public import Papers.arxiv_2509_12342.EdgeCoronaGraph

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Block Matrices, Kronecker Contractions, and Incidence Identities

This module develops the block-matrix and spectral-determinant toolkit used in Section 2 of
Mukherjee, Chakraborty, and Das, *Spectra of T-vertex and T-edge neighbourhood corona of Two
Graphs* (`arXiv:2509.12342v1`):

1. **Kronecker all-ones blocks and quadratic contractions**: `onesCol`, `kronOnesRight`, and
   `sumKronOnesRight` together with their contractions against `(1 : Matrix k k R) ⊗ₖ Q`.
2. **Edge-set incidence matrix `edgeIncSetMatrix`**: reindexing `SimpleGraph.edgeIncMatrix` from
   `G.edgeFinset` to `G.edgeSet` along `G.edgeFinsetEquivEdgeSet`, inheriting the signless
   Laplacian identity $R(G) R(G)^T = D(G) + A(G)$, the regular identities
   $R(G) R(G)^T = A(G) + r I = 2 r I - L(G)$, the line-graph Gram identity
   $R(G)^T R(G) = A(\mathcal{L}(G)) + 2 I_m$, and the rectangular determinant factorization of
   $a I_m - b R(G)^T R(G)$.
3. **Block adjacency and Laplacian matrices of `tVertexNbrCorona` and `tEdgeNbrCorona`**: exact
   block decompositions `adjMatrix_tVertexNbrCorona`, `lapMatrix_tVertexNbrCorona_of_regular`,
   `adjMatrix_tEdgeNbrCorona`, and `lapMatrix_tEdgeNbrCorona_of_regular`.
4. **Spectral determinant and regularity helpers**: `eval_charpoly_eq_det_sub`,
   `det_quad_poly_of_charpoly_eq`, `det_quad_poly_adjMatrix`, `det_quad_poly_lapMatrix`, and
   `card_le_card_edgeSet_of_isRegularOfDegree`.

## Main declarations

- **Kronecker all-ones calculus**: `onesCol`, `onesCol_def`, `onesCol_apply`, `kronOnesRight`,
  `kronOnesRight_def`, `kronOnesRight_apply`, `kronOnesRight_neg`, `kronOnesRight_smul`,
  `kronOnesRight_zero`, `kronOnesRight_submatrix_prodPUnit`,
  `kronOnesRight_mul_one_kronecker_mul_transpose`, `sumKronOnesRight`, `sumKronOnesRight_def`,
  `sumKronOnesRight_apply_inl`, `sumKronOnesRight_apply_inr`, `sumKronOnesRight_neg`,
  `sumKronOnesRight_mul_one_kronecker_mul_transpose`.
- **Edge-set incidence matrix**: `edgeIncSetMatrix`, `edgeIncSetMatrix_def`,
  `edgeIncSetMatrix_apply`, `edgeIncSetMatrix_mul_transpose`,
  `edgeIncSetMatrix_mul_transpose_of_regular`,
  `edgeIncSetMatrix_mul_transpose_eq_two_mul_sub_lapMatrix`,
  `transpose_edgeIncSetMatrix_mul_self`,
  `det_smul_one_sub_smul_transpose_edgeIncSetMatrix_mul_self`.
- **Corona block matrices**: `adjMatrix_tVertexNbrCorona`,
  `lapMatrix_tVertexNbrCorona_of_regular`, `adjMatrix_tEdgeNbrCorona`,
  `lapMatrix_tEdgeNbrCorona_of_regular`.
- **Spectral determinant and regularity helpers**: `eval_charpoly_eq_det_sub`,
  `det_quad_poly_of_charpoly_eq`, `det_quad_poly_adjMatrix`, `det_quad_poly_lapMatrix`,
  `card_le_card_edgeSet_of_isRegularOfDegree`.
- **Section 1 & Section 2.0 recalls (`PaperRecalls`)**: `schur_det_bottomRight`,
  `schur_det_topLeft`, `spectrumMultiset_lineGraph_adj`, `spectrumMultiset_lineGraph_lap`,
  `matrixCoronal`, `coronal_of_rowSum_eq`.

## Source correspondence

- `main__2_.tex` (`arXiv:2509.12342v1`):
  - Section 1 (lines 68, 70–79, 80–88): Kronecker contractions, Schur complement (Lemma 1.1
    `\label{schur}`), vertex-edge incidence identities, and line-graph spectral reduction (Lemmas
    1.2–1.3 `\label{line1}`).
  - Section 2.0 (lines 91–102): $M$-coronal $\Gamma_M(x)$ (Definition 2.1) and constant-row-sum
    evaluation (Lemma 2.1 `\label{le2}`).
  - Section 2.1 (lines 114–122, 190–198): block forms of $A(G_1 \boxdot_T G_2)$ and
    $L(G_1 \boxdot_T G_2)$ for $r_1$-regular $G_1$.
  - Section 2.2 (lines 271–279, 397–405): block forms of $A(G_1 \boxminus_T G_2)$ and
    $L(G_1 \boxminus_T G_2)$ for $r_1$-regular $G_1$.

## Formalization notes

None in this module (using the endpoint-joining `tEdgeNbrCorona` convention matching Section 2.2
and Figure 1).
-/

public section

namespace Papers.arxiv_2509_12342

open Matrix SimpleGraph
open scoped Matrix Polynomial Kronecker Papers.arxiv_2509_12342

/-! ### 1. Kronecker All-Ones Blocks and Quadratic Contractions -/

section KroneckerOnes

/-- The `n × Unit` all-ones column matrix `1_n` over `R`. -/
def onesCol (n R : Type*) [One R] : Matrix n Unit R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `onesCol`. -/
theorem onesCol_def (n R : Type*) [One R] :
    onesCol n R = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Entrywise evaluation of `onesCol`. -/
@[simp, grind =]
theorem onesCol_apply (n R : Type*) [One R] (i : n) (u : Unit) :
    onesCol n R i u = 1 := by
  rfl

/-- Right Kronecker tensor with an all-ones row over `W`, represented directly on index type
`m × (k × W)` without `Unit` reindexing: entry `(i, (j, w))` equals `M i j`. -/
def kronOnesRight {m k R : Type*} (M : Matrix m k R) (W : Type*) : Matrix m (k × W) R :=
  Matrix.of fun i p ↦ M i p.1

/-- Definitional expansion of `kronOnesRight`. -/
theorem kronOnesRight_def {m k R : Type*} (M : Matrix m k R) (W : Type*) :
    kronOnesRight M W = Matrix.of fun i p ↦ M i p.1 := by
  rfl

/-- Entrywise evaluation of `kronOnesRight`. -/
@[simp, grind =]
theorem kronOnesRight_apply {m k R : Type*} (M : Matrix m k R) (W : Type*)
    (i : m) (p : k × W) :
    kronOnesRight M W i p = M i p.1 := by
  rfl

/-- Negation commutes with `kronOnesRight`. -/
@[simp]
theorem kronOnesRight_neg {m k R : Type*} [Neg R] (M : Matrix m k R) (W : Type*) :
    kronOnesRight (-M) W = -kronOnesRight M W := by
  ext
  simp

/-- Scalar multiplication commutes with `kronOnesRight`. -/
@[simp]
theorem kronOnesRight_smul {m k S R : Type*} [SMul S R] (c : S) (M : Matrix m k R) (W : Type*) :
    kronOnesRight (c • M) W = c • kronOnesRight M W := by
  ext
  simp

/-- Applying `kronOnesRight` to `0` yields `0`. -/
@[simp]
theorem kronOnesRight_zero (m k W R : Type*) [Zero R] :
    kronOnesRight (0 : Matrix m k R) W = 0 := by
  ext
  simp

/-- Reindexing the rows of `kronOnesRight M W` along `Equiv.prodPUnit m : m × Unit ≃ m` recovers
the Kronecker product `M ⊗ₖ (onesCol W R)ᵀ`. -/
theorem kronOnesRight_submatrix_prodPUnit {m k R : Type*} [MulOneClass R]
    (M : Matrix m k R) (W : Type*) :
    (kronOnesRight M W).submatrix (Equiv.prodPUnit m : m × Unit ≃ m) id =
      M ⊗ₖ (onesCol W R)ᵀ := by
  ext ⟨i, ⟨⟩⟩ ⟨j, w⟩
  simp

/-- **Quadratic contraction of `kronOnesRight` against `1_k ⊗ₖ Q`**:
`(A ⊗ 1_Wᵀ) (I_k ⊗ Q) (B ⊗ 1_Wᵀ)ᵀ = (∑ u, ∑ v, Q u v) • (A * Bᵀ)`. -/
theorem kronOnesRight_mul_one_kronecker_mul_transpose {m₁ m₂ k W R : Type*}
    [Fintype k] [DecidableEq k] [Fintype W] [CommSemiring R]
    (A : Matrix m₁ k R) (B : Matrix m₂ k R) (Q : Matrix W W R) :
    kronOnesRight A W * ((1 : Matrix k k R) ⊗ₖ Q) * (kronOnesRight B W)ᵀ =
      (∑ u : W, ∑ v : W, Q u v) • (A * Bᵀ) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, kronOnesRight_apply, transpose_apply, kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hinner (x : k) (v : W) :
      (∑ y : k, ∑ u : W, A i y * ((if y = x then (1 : R) else 0) * Q u v)) =
        ∑ u : W, A i x * Q u v := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hinner]
  calc
    (∑ x : k, ∑ v : W, (∑ u : W, A i x * Q u v) * B j x)
        = ∑ x : k, (A i x * B j x) * (∑ u : W, ∑ v : W, Q u v) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            simp only [mul_assoc, mul_comm (Q u v) (B j x)]
    _ = (∑ u : W, ∑ v : W, Q u v) * ∑ x : k, A i x * B j x := by
          rw [← Finset.sum_mul, mul_comm]

/-- Vertical block stacking `[A₁ ⊗ 1_Wᵀ; A₂ ⊗ 1_Wᵀ]` on `(m₁ ⊕ m₂) × (k × W)`. -/
def sumKronOnesRight {m₁ m₂ k R : Type*} (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R) (W : Type*) :
    Matrix (m₁ ⊕ m₂) (k × W) R :=
  Matrix.of (Sum.elim (kronOnesRight A₁ W) (kronOnesRight A₂ W))

/-- Definitional expansion of `sumKronOnesRight`. -/
theorem sumKronOnesRight_def {m₁ m₂ k R : Type*} (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R)
    (W : Type*) :
    sumKronOnesRight A₁ A₂ W =
      Matrix.of (Sum.elim (kronOnesRight A₁ W) (kronOnesRight A₂ W)) := by
  rfl

/-- Left-block entry evaluation of `sumKronOnesRight`. -/
@[simp, grind =]
theorem sumKronOnesRight_apply_inl {m₁ m₂ k R : Type*} (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R)
    (W : Type*) (i : m₁) (p : k × W) :
    sumKronOnesRight A₁ A₂ W (.inl i) p = A₁ i p.1 := by
  rfl

/-- Right-block entry evaluation of `sumKronOnesRight`. -/
@[simp, grind =]
theorem sumKronOnesRight_apply_inr {m₁ m₂ k R : Type*} (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R)
    (W : Type*) (i : m₂) (p : k × W) :
    sumKronOnesRight A₁ A₂ W (.inr i) p = A₂ i p.1 := by
  rfl

/-- Negation distributes into `sumKronOnesRight`. -/
@[simp]
theorem sumKronOnesRight_neg {m₁ m₂ k R : Type*} [Neg R] (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R)
    (W : Type*) :
    sumKronOnesRight (-A₁) (-A₂) W = -sumKronOnesRight A₁ A₂ W := by
  ext (i | i) p <;> simp

/-- **Block quadratic contraction of `sumKronOnesRight` against `1_k ⊗ₖ Q`**. -/
theorem sumKronOnesRight_mul_one_kronecker_mul_transpose {m₁ m₂ n₁ n₂ k W R : Type*}
    [Fintype k] [DecidableEq k] [Fintype W] [CommSemiring R]
    (A₁ : Matrix m₁ k R) (A₂ : Matrix m₂ k R)
    (B₁ : Matrix n₁ k R) (B₂ : Matrix n₂ k R) (Q : Matrix W W R) :
    sumKronOnesRight A₁ A₂ W * ((1 : Matrix k k R) ⊗ₖ Q) * (sumKronOnesRight B₁ B₂ W)ᵀ =
      Matrix.fromBlocks
        ((∑ u : W, ∑ v : W, Q u v) • (A₁ * B₁ᵀ))
        ((∑ u : W, ∑ v : W, Q u v) • (A₁ * B₂ᵀ))
        ((∑ u : W, ∑ v : W, Q u v) • (A₂ * B₁ᵀ))
        ((∑ u : W, ∑ v : W, Q u v) • (A₂ * B₂ᵀ)) := by
  ext (i | i) (j | j)
  · exact congrArg (fun M ↦ M i j) (kronOnesRight_mul_one_kronecker_mul_transpose A₁ B₁ Q)
  · exact congrArg (fun M ↦ M i j) (kronOnesRight_mul_one_kronecker_mul_transpose A₁ B₂ Q)
  · exact congrArg (fun M ↦ M i j) (kronOnesRight_mul_one_kronecker_mul_transpose A₂ B₁ Q)
  · exact congrArg (fun M ↦ M i j) (kronOnesRight_mul_one_kronecker_mul_transpose A₂ B₂ Q)

end KroneckerOnes

/-! ### 2. Edge-Set Incidence Matrix and Gram Identities -/

section EdgeIncSetMatrix

/-- Unoriented vertex-edge incidence matrix of `G` indexed by `V × G.edgeSet`, obtained by
reindexing `G.edgeIncMatrix R` along `G.edgeFinsetEquivEdgeSet`. -/
def edgeIncSetMatrix {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [Fintype G.edgeSet] [Semiring R] : Matrix V G.edgeSet R :=
  (G.edgeIncMatrix R).reindex (Equiv.refl V) G.edgeFinsetEquivEdgeSet

/-- Definitional expansion of `edgeIncSetMatrix`. -/
theorem edgeIncSetMatrix_def {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [Fintype G.edgeSet] [Semiring R] :
    edgeIncSetMatrix G R =
      (G.edgeIncMatrix R).reindex (Equiv.refl V) G.edgeFinsetEquivEdgeSet := by
  rfl

/-- Entrywise formula for `edgeIncSetMatrix`. -/
@[simp, grind =]
theorem edgeIncSetMatrix_apply {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V]
    [Fintype G.edgeSet] [Semiring R] (v : V) (e : G.edgeSet) :
    edgeIncSetMatrix G R v e = if v ∈ (e : Sym2 V) then 1 else 0 := by
  simp [edgeIncSetMatrix_def, SimpleGraph.edgeIncMatrix_apply]

private lemma edgeIncSetMatrix_mul_transpose_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (R : Type*) [Semiring R] :
    edgeIncSetMatrix G R * (edgeIncSetMatrix G R)ᵀ =
      G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ := by
  rw [edgeIncSetMatrix_def]
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  exact Fintype.sum_equiv G.edgeFinsetEquivEdgeSet.symm _ _ fun _ ↦ rfl

/-- Over any semiring `R`, $R(G) R(G)^T = D(G) + A(G)$. -/
theorem edgeIncSetMatrix_mul_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    edgeIncSetMatrix G R * (edgeIncSetMatrix G R)ᵀ = G.degMatrix R + G.adjMatrix R := by
  rw [edgeIncSetMatrix_mul_transpose_eq, G.edgeIncMatrix_mul_transpose R]

/-- For an `r`-regular finite simple graph `G`, $R(G) R(G)^T = A(G) + r I_n$. -/
theorem edgeIncSetMatrix_mul_transpose_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (R : Type*) [Semiring R] :
    edgeIncSetMatrix G R * (edgeIncSetMatrix G R)ᵀ = G.adjMatrix R + (r : R) • 1 := by
  rw [edgeIncSetMatrix_mul_transpose_eq, hG.edgeIncMatrix_mul_transpose_eq_adjMatrix_add R]

/-- For an `r`-regular finite simple graph `G` over a ring `R`,
$R(G) R(G)^T = 2 r I_n - L(G)$. -/
theorem edgeIncSetMatrix_mul_transpose_eq_two_mul_sub_lapMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (R : Type*) [Ring R] :
    edgeIncSetMatrix G R * (edgeIncSetMatrix G R)ᵀ = (2 * (r : R)) • 1 - G.lapMatrix R := by
  rw [edgeIncSetMatrix_mul_transpose_eq,
    hG.edgeIncMatrix_mul_transpose_eq_two_mul_sub_lapMatrix R]

/-- Over any semiring `R`, $R(G)^T R(G) = A(\mathcal{L}(G)) + 2 I_m$. -/
theorem transpose_edgeIncSetMatrix_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]
    (R : Type*) [Semiring R] :
    (edgeIncSetMatrix G R)ᵀ * edgeIncSetMatrix G R = G.lineGraph.adjMatrix R + (2 : R) • 1 := by
  rw [← G.reindex_transpose_edgeIncMatrix_mul_self R, edgeIncSetMatrix_def]
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]

/-- Real determinant factorization of `a • I_m - b • (R(G)ᵀ * R(G))` for an `r`-regular graph `G`
when `a ≠ 0`, valid for arbitrary vertex and edge counts via integer-exponent scaling
`a ^ (|E(G)| - |V|)`. -/
theorem det_smul_one_sub_smul_transpose_edgeIncSetMatrix_mul_self {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a • (1 : Matrix G.edgeSet G.edgeSet ℝ) -
        b • ((edgeIncSetMatrix G ℝ)ᵀ * edgeIncSetMatrix G ℝ)).det =
      a ^ ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ)) *
        ∏ i : Fin (Fintype.card V), (a - b * (G.adjEigenvalues i + (r : ℝ))) := by
  let _ : DecidableRel G.lineGraph.Adj := instDecidableRelLineGraphAdj
  rw [transpose_edgeIncSetMatrix_mul_self G ℝ]
  exact hG.det_smul_one_sub_smul_add_two_adjMatrix_lineGraph ha b

end EdgeIncSetMatrix

/-! ### 3. Block Matrix Forms of T-Vertex and T-Edge Neighbourhood Coronas -/

section CoronaBlockMatrices

/-- Block adjacency matrix of the T-vertex neighbourhood corona `tVertexNbrCorona G₁ G₂` over any
semiring `R`. -/
theorem adjMatrix_tVertexNbrCorona {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₁.lineGraph.Adj]
    [DecidableRel (tVertexNbrCorona G₁ G₂).Adj] (R : Type*) [Semiring R] :
    (tVertexNbrCorona G₁ G₂).adjMatrix R =
      Matrix.fromBlocks
        (Matrix.fromBlocks (G₁.adjMatrix R) (edgeIncSetMatrix G₁ R)
          (edgeIncSetMatrix G₁ R)ᵀ (G₁.lineGraph.adjMatrix R))
        (sumKronOnesRight (G₁.adjMatrix R) (edgeIncSetMatrix G₁ R)ᵀ V₂)
        (sumKronOnesRight (G₁.adjMatrix R) (edgeIncSetMatrix G₁ R)ᵀ V₂)ᵀ
        ((1 : Matrix V₁ V₁ R) ⊗ₖ G₂.adjMatrix R) := by
  ext ((u | e₁) | ⟨i, u₂⟩) ((v | e₂) | ⟨j, v₂⟩)
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp only [SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, tVertexNbrCorona_adj_inl_inl,
      totalGraph_adj_inr_inr_iff_lineGraph]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply, G₁.adj_comm]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp only [SimpleGraph.adjMatrix_apply, tVertexNbrCorona_adj_inr_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hadj : G₂.Adj u₂ v₂ <;> simp [hij, hadj]

/-- Block combinatorial Laplacian matrix of `tVertexNbrCorona G₁ G₂` over any ring `R` when `G₁`
is `r₁`-regular. -/
theorem lapMatrix_tVertexNbrCorona_of_regular {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₁.lineGraph.Adj] [DecidableRel (tVertexNbrCorona G₁ G₂).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (R : Type*) [Ring R] :
    (tVertexNbrCorona G₁ G₂).lapMatrix R =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (G₁.lapMatrix R + ((r₁ : R) * (1 + (Fintype.card V₂ : R))) • (1 : Matrix V₁ V₁ R))
          (-edgeIncSetMatrix G₁ R)
          (-(edgeIncSetMatrix G₁ R)ᵀ)
          ((2 * (Fintype.card V₂ : R) + 2 * (r₁ : R)) •
            (1 : Matrix G₁.edgeSet G₁.edgeSet R) - G₁.lineGraph.adjMatrix R))
        (-sumKronOnesRight (G₁.adjMatrix R) (edgeIncSetMatrix G₁ R)ᵀ V₂)
        (-(sumKronOnesRight (G₁.adjMatrix R) (edgeIncSetMatrix G₁ R)ᵀ V₂)ᵀ)
        ((1 : Matrix V₁ V₁ R) ⊗ₖ
          (G₂.lapMatrix R + (2 * (r₁ : R)) • (1 : Matrix V₂ V₂ R))) := by
  have hdeg1 (v : V₁) :
      ((tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) : R) =
        (G₁.degree v : R) + (r₁ : R) * (1 + (Fintype.card V₂ : R)) := by
    have hd := degree_tVertexNbrCorona_inl_inl_of_regular G₂ hG₁ v
    have hc : (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) =
        G₁.degree v + r₁ * (1 + Fintype.card V₂) := by
      convert hd
    rw [hc]
    push_cast
    rfl
  have hdeg2 (e : G₁.edgeSet) :
      ((tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) : R) =
        2 * (Fintype.card V₂ : R) + 2 * (r₁ : R) := by
    have hd := degree_tVertexNbrCorona_inl_inr_of_regular G₂ hG₁ e
    have hc : (tVertexNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) =
        2 * Fintype.card V₂ + 2 * r₁ := by
      convert hd
    rw [hc]
    push_cast
    rfl
  have hdeg3 (p : V₁ × V₂) :
      ((tVertexNbrCorona G₁ G₂).degree (Sum.inr p) : R) =
        (G₂.degree p.2 : R) + 2 * (r₁ : R) := by
    have hd := degree_tVertexNbrCorona_inr_of_regular G₂ hG₁ p
    have hc : (tVertexNbrCorona G₁ G₂).degree (Sum.inr p) = G₂.degree p.2 + 2 * r₁ := by
      convert hd
    rw [hc]
    push_cast
    rfl
  rw [SimpleGraph.lapMatrix, adjMatrix_tVertexNbrCorona]
  ext ((u | e₁) | ⟨i, u₂⟩) ((v | e₂) | ⟨j, v₂⟩)
  · by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, hdeg1 u]
    · simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, huv]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases he : e₁ = e₂
    · subst he
      simp [SimpleGraph.degMatrix, hdeg2 e₁]
    · simp [SimpleGraph.degMatrix, he]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases hij : i = j <;> by_cases huv : u₂ = v₂
    · subst hij; subst huv
      simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, hdeg3 (i, u₂)]
    · subst hij
      simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, huv]
    · simp [SimpleGraph.degMatrix, hij]
    · simp [SimpleGraph.degMatrix, hij]

/-- Block adjacency matrix of the T-edge neighbourhood corona `tEdgeNbrCorona G₁ G₂` over any
semiring `R`. -/
theorem adjMatrix_tEdgeNbrCorona {V₁ V₂ : Type*} [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [Fintype G₁.edgeSet]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₁.lineGraph.Adj]
    [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj] (R : Type*) [Semiring R] :
    (tEdgeNbrCorona G₁ G₂).adjMatrix R =
      Matrix.fromBlocks
        (Matrix.fromBlocks (G₁.adjMatrix R) (edgeIncSetMatrix G₁ R)
          (edgeIncSetMatrix G₁ R)ᵀ (G₁.lineGraph.adjMatrix R))
        (sumKronOnesRight (edgeIncSetMatrix G₁ R) 0 V₂)
        (sumKronOnesRight (edgeIncSetMatrix G₁ R) 0 V₂)ᵀ
        ((1 : Matrix G₁.edgeSet G₁.edgeSet R) ⊗ₖ G₂.adjMatrix R) := by
  ext ((u | e₁) | ⟨e₁', u₂⟩) ((v | e₂) | ⟨e₂', v₂⟩)
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp only [SimpleGraph.adjMatrix_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, tEdgeNbrCorona_adj_inl_inl,
      totalGraph_adj_inr_inr_iff_lineGraph]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp [SimpleGraph.adjMatrix_apply]
  · simp only [SimpleGraph.adjMatrix_apply, tEdgeNbrCorona_adj_inr_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases he : e₁' = e₂' <;> by_cases hadj : G₂.Adj u₂ v₂ <;> simp [he, hadj]

/-- Block combinatorial Laplacian matrix of `tEdgeNbrCorona G₁ G₂` over any ring `R` when `G₁` is
`r₁`-regular. -/
theorem lapMatrix_tEdgeNbrCorona_of_regular {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    [Fintype G₁.edgeSet] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel G₁.lineGraph.Adj] [DecidableRel (tEdgeNbrCorona G₁ G₂).Adj]
    {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (R : Type*) [Ring R] :
    (tEdgeNbrCorona G₁ G₂).lapMatrix R =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (G₁.lapMatrix R + ((r₁ : R) * (1 + (Fintype.card V₂ : R))) • (1 : Matrix V₁ V₁ R))
          (-edgeIncSetMatrix G₁ R)
          (-(edgeIncSetMatrix G₁ R)ᵀ)
          ((2 * (r₁ : R)) • (1 : Matrix G₁.edgeSet G₁.edgeSet R) - G₁.lineGraph.adjMatrix R))
        (-sumKronOnesRight (edgeIncSetMatrix G₁ R) 0 V₂)
        (-(sumKronOnesRight (edgeIncSetMatrix G₁ R) 0 V₂)ᵀ)
        ((1 : Matrix G₁.edgeSet G₁.edgeSet R) ⊗ₖ
          (G₂.lapMatrix R + (2 : R) • (1 : Matrix V₂ V₂ R))) := by
  have hdeg1 (v : V₁) :
      ((tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) : R) =
        (G₁.degree v : R) + (r₁ : R) * (1 + (Fintype.card V₂ : R)) := by
    have hd := degree_tEdgeNbrCorona_inl_inl_of_regular G₂ hG₁ v
    have hc : (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) =
        G₁.degree v + r₁ * (1 + Fintype.card V₂) := by
      convert hd
    rw [hc]
    push_cast
    rfl
  have hdeg2 (e : G₁.edgeSet) :
      ((tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) : R) = 2 * (r₁ : R) := by
    have hd := degree_tEdgeNbrCorona_inl_inr_of_regular G₂ hG₁ e
    have hc : (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) = 2 * r₁ := by
      convert hd
    rw [hc]
    push_cast
    rfl
  have hdeg3 (p : G₁.edgeSet × V₂) :
      ((tEdgeNbrCorona G₁ G₂).degree (Sum.inr p) : R) = (G₂.degree p.2 : R) + 2 := by
    have hd := degree_tEdgeNbrCorona_inr G₁ G₂ p
    have hc : (tEdgeNbrCorona G₁ G₂).degree (Sum.inr p) = G₂.degree p.2 + 2 := by
      convert hd
    rw [hc]
    push_cast
    rfl
  rw [SimpleGraph.lapMatrix, adjMatrix_tEdgeNbrCorona]
  ext ((u | e₁) | ⟨e₁', u₂⟩) ((v | e₂) | ⟨e₂', v₂⟩)
  · by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, hdeg1 u]
    · simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, huv]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases he : e₁ = e₂
    · subst he
      simp [SimpleGraph.degMatrix, hdeg2 e₁]
    · simp [SimpleGraph.degMatrix, he]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · simp [SimpleGraph.degMatrix]
  · by_cases he : e₁' = e₂' <;> by_cases huv : u₂ = v₂
    · subst he; subst huv
      simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, hdeg3 (e₁', u₂)]
    · subst he
      simp [SimpleGraph.degMatrix, SimpleGraph.lapMatrix, huv]
    · simp [SimpleGraph.degMatrix, he]
    · simp [SimpleGraph.degMatrix, he]

end CoronaBlockMatrices

/-! ### 4. Spectral Determinant and Regularity Helpers -/

section SpectralAndRegularity

/-- Characteristic polynomial evaluation identity `M.charpoly.eval x = det (x • 1 - M)` over any
commutative ring `R`. -/
theorem eval_charpoly_eq_det_sub {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.charpoly.eval x = (x • (1 : Matrix n n R) - M).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Determinant factorization of a quadratic matrix polynomial `a • 1 + b • M + c • M ^ 2` over
`ℝ` given a linear factorization `M.charpoly = ∏ i, (X - C (α i))`. -/
theorem det_quad_poly_of_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (α : Fin (Fintype.card V) → ℝ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (α i)))
    (a b c : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • M + c • M ^ 2).det =
      ∏ i : Fin (Fintype.card V), (a + b * α i + c * α i ^ 2) := by
  let ι : ℝ →+* RatFunc ℝ := RatFunc.C (K := ℝ)
  apply RingHom.injective ι
  have hmap :
      (a • (1 : Matrix V V ℝ) + b • M + c • M ^ 2).map ι =
        ι a • (1 : Matrix V V (RatFunc ℝ)) + ι b • M.map ι + ι c • (M.map ι) ^ 2 := by
    ext i j
    simp [ι, sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ι]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap,
    Matrix.det_quad_poly_ratFunc_of_charpoly_eq M α hchar (ι a) (ι b) (ι c)]
  simp [ι]

/-- Quadratic polynomial determinant factorization for the real adjacency matrix `G.adjMatrix ℝ`:
`det (a • 1 + b • A(G) + c • A(G)^2) = ∏ i, (a + b * λᵢ(G) + c * λᵢ(G)^2)`. -/
theorem det_quad_poly_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • G.adjMatrix ℝ + c • (G.adjMatrix ℝ) ^ 2).det =
      ∏ i : Fin (Fintype.card V), (a + b * G.adjEigenvalues i + c * G.adjEigenvalues i ^ 2) :=
  det_quad_poly_of_charpoly_eq (G.adjMatrix ℝ) G.adjEigenvalues
    G.charpoly_adjMatrix_real_eq_prod a b c

/-- Quadratic polynomial determinant factorization for the real Laplacian matrix `G.lapMatrix ℝ`:
`det (a • 1 + b • L(G) + c • L(G)^2) = ∏ i, (a + b * μᵢ(G) + c * μᵢ(G)^2)`. -/
theorem det_quad_poly_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b c : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • G.lapMatrix ℝ + c • (G.lapMatrix ℝ) ^ 2).det =
      ∏ i : Fin (Fintype.card V),
        (a + b * G.lapEigenvaluesAsc i + c * G.lapEigenvaluesAsc i ^ 2) :=
  det_quad_poly_of_charpoly_eq (G.lapMatrix ℝ) G.lapEigenvaluesAsc
    G.charpoly_lapMatrix_real_eq_prod a b c

/-- Every `r`-regular finite simple graph with `2 ≤ r` satisfies `|V| ≤ |E(G)|`. -/
theorem card_le_card_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    Fintype.card V ≤ Fintype.card G.edgeSet := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hsum : Fintype.card V * r = 2 * Fintype.card G.edgeSet := by
    calc
      Fintype.card V * r = ∑ _v : V, G.degree _v := by simp [hG.degree_eq]
      _ = 2 * Fintype.card G.edgeSet := by
        rw [hdeg]
        congr 1
        convert G.edgeFinset_card
  have hmul : Fintype.card V * 2 ≤ Fintype.card V * r := Nat.mul_le_mul_left (Fintype.card V) hr
  omega

end SpectralAndRegularity

/-! ### 5. Section 1 and Section 2.0 Paper Recalls -/

section PaperRecalls

/-- **Lemma 1.1 (`\label{schur}`, invertible bottom-right block)**: Schur complement determinant
formula `(fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det` when `Q` is invertible. -/
theorem schur_det_bottomRight {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] (M : Matrix m m R) (N : Matrix m n R) (P : Matrix n m R)
    {Q : Matrix n n R} (hQ : IsUnit Q) :
    (Matrix.fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det :=
  Matrix.det_fromBlocks_of_isUnit_bottomRight M N P hQ

/-- **Lemma 1.1 (`\label{schur}`, invertible top-left block)**: Schur complement determinant
formula `(fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det` when `M` is invertible. -/
theorem schur_det_topLeft {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing R] {M : Matrix m m R} (N : Matrix m n R) (P : Matrix n m R)
    (Q : Matrix n n R) (hM : IsUnit M) :
    (Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det :=
  Matrix.det_fromBlocks_of_isUnit_topLeft N P Q hM

/-- **Lemma 1.2**: adjacency spectrum of `G.lineGraph` for an `r`-regular graph
`G` with `card V ≤ card E(G)`. -/
theorem spectrumMultiset_lineGraph_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.spectrumMultiset =
      (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly.roots +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) :=
  hG.spectrumMultiset_lineGraph hle

/-- **Lemma 1.3**: adjacency spectrum of `G.lineGraph` for an `r`-regular graph
`G` with `card V ≤ card E(G)` in terms of `2 * (r - 1) • 1 - L(G)`. -/
theorem spectrumMultiset_lineGraph_lap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.spectrumMultiset =
      ((2 * ((r : ℝ) - 1)) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).charpoly.roots +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) :=
  hG.spectrumMultiset_lineGraph_lapMatrix hle

/-- **Definition 2.1**: the `$M$-coronal` $\Gamma_M(x) = \mathbf{1}_n^T (x I_n - M)^{-1}
\mathbf{1}_n$, recalled from `Matrix.coronalAt`. -/
noncomputable abbrev matrixCoronal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) : R :=
  Matrix.coronalAt M x

/-- **Lemma 2.1**: if every row of `M` sums to `t`, `x • 1 - M` is invertible, and
`x ≠ t`, then `matrixCoronal M x = (Fintype.card n : K) / (x - t)`. -/
theorem coronal_of_rowSum_eq {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {M : Matrix n n K} {t x : K} (hrow : ∀ i : n, ∑ j : n, M i j = t)
    (hU : IsUnit (x • (1 : Matrix n n K) - M)) (hxt : x ≠ t) :
    matrixCoronal M x = (Fintype.card n : K) / (x - t) :=
  Matrix.coronalAt_of_rowSum_eq hrow hU hxt

end PaperRecalls

end Papers.arxiv_2509_12342
