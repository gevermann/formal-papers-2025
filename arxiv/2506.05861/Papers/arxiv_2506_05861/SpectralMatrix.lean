module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2506_05861.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# The Spectral Matrix `M(G) = A(A + 2I)` and Interlacing Obstructions (`arXiv:2506.05861v1`)

This module defines the real symmetric matrix `M(G) = A(G)(A(G) + 2I)` associated with a finite
simple graph `G`, proves its combinatorial entry formula, characterizes
`NoEigenvaluesInOpenNegTwoZero` by positive semidefiniteness of `M(G)`, establishes
principal-submatrix determinant and `-1`-eigenvector obstructions, and formalizes Lemma
`lem:mtau` via Cauchy interlacing.

## Main declarations

- `Papers.«arxiv-2506.05861».mMatrix`: the matrix `M(G) = A(G) * (A(G) + 2I)` over `ℝ`.
- `Papers.«arxiv-2506.05861».isHermitian_mMatrix`,
  `Papers.«arxiv-2506.05861».mMatrix_apply`,
  `Papers.«arxiv-2506.05861».mMatrix_apply_of_isRegularOfDegree_three`: Hermiticity and
  combinatorial entry formula for `M(G)`.
- `Papers.«arxiv-2506.05861».mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero`:
  `M(G).PosSemidef ↔ NoEigenvaluesInOpenNegTwoZero G`.
- `Papers.«arxiv-2506.05861».not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg`: any
  principal submatrix of `M(G)` with negative determinant witnesses an eigenvalue in `(-2, 0)`.
- `Papers.«arxiv-2506.05861».neg_one_mem_range_adjEigenvalues_of_mulVec`: any nonzero vector `x`
  with `A *ᵥ x = -x` witnesses `-1` as an eigenvalue of `G`.
- `Papers.«arxiv-2506.05861».exists_adjEigenvalues_in_Icc_of_submatrix` (`lem:mtau`): if a
  principal submatrix `M'` of `M(G)` has least eigenvalue `τ'`, then `G` has an eigenvalue in
  `[-1 - √(1 + τ'), -1 + √(1 + τ')]`.

## Source correspondence

- `outline.tex` (`7-20`): `mMatrix`, `mMatrix_apply`,
  `mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero`,
  `not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg`.
- `outline.tex` (`34-52`, `\label{lem:mtau}`): `exists_adjEigenvalues_in_Icc_of_submatrix`.
-/

@[expose] public section

open scoped BigOperators Finset Matrix ComplexOrder

namespace Papers.arxiv_2506_05861

section SpectralMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real matrix `M(G) = A(G)(A(G) + 2I)` associated with a finite simple graph `G`. -/
noncomputable def mMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.adjMatrix ℝ * (G.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix V V ℝ))

/-- Definitional expansion of `mMatrix`. -/
theorem mMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    mMatrix G = G.adjMatrix ℝ * (G.adjMatrix ℝ + (2 : ℝ) • (1 : Matrix V V ℝ)) := rfl

/-- The matrix `mMatrix G` is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_mMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mMatrix G).IsHermitian := by
  have hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  have hAeq : (G.adjMatrix ℝ)ᴴ = G.adjMatrix ℝ := hA.eq
  rw [Matrix.IsHermitian, mMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, hAeq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- Combinatorial entry formula for `mMatrix G`. -/
theorem mMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    mMatrix G u v =
      if u = v then (G.degree u : ℝ)
      else (if G.Adj u v then (2 : ℝ) else 0) +
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
  have hmul : mMatrix G u v = (G.adjMatrix ℝ * G.adjMatrix ℝ) u v + 2 * (G.adjMatrix ℝ u v) := by
    simp only [mMatrix_def, Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, smul_eq_mul]
  have hsq : (G.adjMatrix ℝ * G.adjMatrix ℝ) u v =
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
    rw [Matrix.mul_apply]
    have hsum : (∑ w : V, G.adjMatrix ℝ u w * G.adjMatrix ℝ w v) =
        ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v, (1 : ℝ) := by
      rw [show G.neighborFinset u ∩ G.neighborFinset v =
          Finset.univ.filter (fun w ↦ G.Adj u w ∧ G.Adj v w) from by
        ext w; simp [SimpleGraph.mem_neighborFinset]]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [SimpleGraph.adjMatrix_apply, G.adj_comm w v]
      split_ifs <;> simp_all
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hmul, hsq]
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.adjMatrix_apply, G.card_neighborFinset_eq_degree]
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), SimpleGraph.adjMatrix_apply,
      mul_ite, mul_one, mul_zero]
    ring

/-- Entry formula for `mMatrix G` when `G` is cubic (`3`-regular). -/
theorem mMatrix_apply_of_isRegularOfDegree_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (u v : V) :
    mMatrix G u v =
      if u = v then (3 : ℝ)
      else (if G.Adj u v then (2 : ℝ) else 0) +
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp [mMatrix_apply, hreg u]
  · simp [mMatrix_apply, huv]

/-- Diagonal entry of `mMatrix G` in a cubic graph is `3`. -/
@[simp]
theorem mMatrix_apply_self_of_isRegularOfDegree_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (u : V) :
    mMatrix G u u = 3 := by
  simp [mMatrix_apply_of_isRegularOfDegree_three G hreg]

/-- Off-diagonal adjacent entry of `mMatrix G` is `2 + |N(u) ∩ N(v)|`. -/
theorem mMatrix_apply_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) :
    mMatrix G u v = 2 + ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
  simp [mMatrix_apply, huv.ne, huv]

/-- Off-diagonal non-adjacent entry of `mMatrix G` is `|N(u) ∩ N(v)|`. -/
theorem mMatrix_apply_of_ne_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    mMatrix G u v = ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
  simp [mMatrix_apply, hne, hnot]

private lemma mMatrix_eq_conjStarAlgAut_diagonal (G : SimpleGraph V) [DecidableRel G.Adj] :
    let hA := G.isHermitian_adjMatrix_real
    mMatrix G =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal fun v ↦ hA.eigenvalues v * (hA.eigenvalues v + 2)) := by
  intro hA
  let e := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : G.adjMatrix ℝ = e D := by
    simpa [D, e, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  have hDmul : D * (D + (2 : ℝ) • (1 : Matrix V V ℝ)) =
      Matrix.diagonal (fun v ↦ hA.eigenvalues v * (hA.eigenvalues v + 2)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, mul_add]
    · simp [D, hij]
  rw [mMatrix_def]
  conv_lhs => rw [hspec]
  rw [← map_one e, ← map_smul e, ← map_add e, ← map_mul e, hDmul]

private lemma mul_add_two_nonneg_iff (t : ℝ) : 0 ≤ t * (t + 2) ↔ ¬ (-2 < t ∧ t < 0) := by
  constructor
  · intro h ⟨hm2, h0⟩
    have : t * (t + 2) < 0 := mul_neg_of_neg_of_pos h0 (by linarith)
    linarith
  · intro h
    by_cases h0 : 0 ≤ t
    · exact mul_nonneg h0 (by linarith)
    · have ht : t ≤ -2 := by
        by_contra hlt
        exact h ⟨by linarith, by linarith⟩
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- `M(G) = A(G)(A(G) + 2I)` is positive semidefinite iff `G` has no eigenvalues in `(-2, 0)`. -/
theorem mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (mMatrix G).PosSemidef ↔ NoEigenvaluesInOpenNegTwoZero G := by
  have hm := mMatrix_eq_conjStarAlgAut_diagonal G
  dsimp only at hm
  rw [hm, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe)]
  simp only [Matrix.posSemidef_diagonal_iff, mul_add_two_nonneg_iff,
    noEigenvaluesInOpenNegTwoZero_iff]
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨fun h i ↦ ?_, fun h v ↦ ?_⟩
  · simpa [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, eqv] using h (eqv i)
  · simpa [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, eqv] using
      h (eqv.symm v)

/-- If some principal submatrix of `M(G)` is not positive semidefinite, then `G` has an eigenvalue
in `(-2, 0)`. -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_not_posSemidef_submatrix
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : Type*} (ι : κ → V)
    (hnot : ¬ ((mMatrix G).submatrix ι ι).PosSemidef) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  intro hno
  have hpsd := (mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero G).mpr hno
  exact hnot (hpsd.submatrix ι)

/-- If some principal submatrix of `M(G)` has negative determinant, then `G` has an eigenvalue in
`(-2, 0)`. -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → V) (hdet : ((mMatrix G).submatrix ι ι).det < 0) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  refine not_noEigenvaluesInOpenNegTwoZero_of_not_posSemidef_submatrix G ι fun hpsd ↦ ?_
  linarith [hpsd.det_nonneg]

/-- If `x : V → ℝ` is nonzero and `A(G) *ᵥ x = -x`, then `-1` is an eigenvalue of `G` (and hence
`G` fails `NoEigenvaluesInOpenNegTwoZero`). -/
theorem neg_one_mem_range_adjEigenvalues_of_mulVec
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : x ≠ 0)
    (hmul : (G.adjMatrix ℝ) *ᵥ x = (-1 : ℝ) • x) :
    (∃ i : Fin (Fintype.card V), G.adjEigenvalues i = -1) ∧
      ¬ NoEigenvaluesInOpenNegTwoZero G := by
  have hker : (G.adjMatrix ℝ - (-1 : ℝ) • (1 : Matrix V V ℝ)) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_self]
  have hdet : (G.adjMatrix ℝ - (-1 : ℝ) • (1 : Matrix V V ℝ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, hker⟩
  have heval : (G.signedAdjCharpoly ℝ).eval (-1) = 0 := by
    rw [G.eval_signedAdjCharpoly ℝ (-1), hdet]
  have hnot : ¬ NoEigenvaluesInOpenNegTwoZero G := by
    rw [noEigenvaluesInOpenNegTwoZero_iff_forall_eval_signedAdjCharpoly_ne_zero]
    push Not
    exact ⟨-1, ⟨by norm_num, by norm_num⟩, heval⟩
  refine ⟨?_, hnot⟩
  rw [G.signedAdjCharpoly_real_eq_prod, Polynomial.eval_prod] at heval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp heval
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_eq_zero] at hi
  exact ⟨i, hi⟩

/-- Lemma `lem:mtau` (`outline.tex:34-38`): if `M' = M(G)[ι, ι]` is a nonempty principal submatrix
of `M(G)` with least eigenvalue `τ'`, then `0 ≤ 1 + τ'` and `G` has an adjacency eigenvalue in
`[-1 - √(1 + τ'), -1 + √(1 + τ')]`. -/
theorem exists_adjEigenvalues_in_Icc_of_submatrix
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (ι : κ ↪ V) :
    let hM := isHermitian_mMatrix G
    let hM' := hM.submatrix ι
    let idx' : Fin (Fintype.card κ) :=
      ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
    let τ' : ℝ := hM'.eigenvalues₀ idx'
    0 ≤ 1 + τ' ∧
      ∃ i : Fin (Fintype.card V),
        G.adjEigenvalues i ∈ Set.Icc (-1 - Real.sqrt (1 + τ')) (-1 + Real.sqrt (1 + τ')) := by
  intro hM hM' idx' τ'
  have hV_nonempty : Nonempty V := ⟨ι (Classical.arbitrary κ)⟩
  have hcard_le : Fintype.card κ ≤ Fintype.card V := Fintype.card_le_of_embedding ι
  have hκ_pos : 0 < Fintype.card κ := Fintype.card_pos
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hV_pos zero_lt_one⟩
  let τ : ℝ := hM.eigenvalues₀ idx
  have hle_interlace : τ ≤ τ' := by
    have h := hM.eigenvalues₀_le_eigenvalues₀_submatrix ι idx'
    have hidx : Fin.cast (Nat.add_sub_of_le hcard_le)
        (idx'.addNat (Fintype.card V - Fintype.card κ)) = idx := by
      ext
      simp only [Fin.val_cast, Fin.val_addNat, idx', idx]
      omega
    rwa [hidx] at h
  have hchar : (mMatrix G).charpoly =
      (Matrix.diagonal fun v ↦
        G.isHermitian_adjMatrix_real.eigenvalues v *
          (G.isHermitian_adjMatrix_real.eigenvalues v + 2)).charpoly := by
    have hm := mMatrix_eq_conjStarAlgAut_diagonal G
    dsimp only at hm
    rw [hm, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  have hmem_roots : τ ∈ (mMatrix G).charpoly.roots := by
    rw [hM.roots_charpoly_eq_eigenvalues₀, Multiset.mem_map]
    exact ⟨idx, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have heval_zero : (Matrix.diagonal fun v ↦
      G.isHermitian_adjMatrix_real.eigenvalues v *
        (G.isHermitian_adjMatrix_real.eigenvalues v + 2)).charpoly.eval τ = 0 := by
    rw [← hchar]
    exact Polynomial.isRoot_of_mem_roots hmem_roots
  rw [Matrix.charpoly_diagonal, Polynomial.eval_prod] at heval_zero
  obtain ⟨v, _, hv⟩ := Finset.prod_eq_zero_iff.mp heval_zero
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hv
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i : Fin (Fintype.card V) := eqv.symm v
  have hlam_eq : G.adjEigenvalues i * (G.adjEigenvalues i + 2) = τ := by
    simpa [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, i, eqv] using hv.symm
  have hsq : (G.adjEigenvalues i + 1) ^ 2 = 1 + τ := by linarith [hlam_eq]
  have htau_ge : -1 ≤ τ := by linarith [sq_nonneg (G.adjEigenvalues i + 1)]
  have hpos : 0 ≤ 1 + τ' := by linarith
  refine ⟨hpos, i, ?_⟩
  have hsq_le : (G.adjEigenvalues i + 1) ^ 2 ≤ (Real.sqrt (1 + τ')) ^ 2 := by
    rw [Real.sq_sqrt hpos]
    linarith
  rcases abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg _) with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- If the least eigenvalue of a nonempty principal submatrix `M(G)[ι, ι]` is strictly negative,
then `G` has an eigenvalue in `(-2, 0)`. -/
theorem not_noEigenvaluesInOpenNegTwoZero_of_submatrix_eigenvalue_lt_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (ι : κ ↪ V)
    (hlt : ((isHermitian_mMatrix G).submatrix ι).eigenvalues₀
      ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ < 0) :
    ¬ NoEigenvaluesInOpenNegTwoZero G := by
  obtain ⟨hpos, i, hi⟩ := exists_adjEigenvalues_in_Icc_of_submatrix G ι
  have hsq : Real.sqrt (1 + ((isHermitian_mMatrix G).submatrix ι).eigenvalues₀
      ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  intro hno
  exact hno i ⟨by linarith [hi.1], by linarith [hi.2]⟩

end SpectralMatrix

end Papers.arxiv_2506_05861
