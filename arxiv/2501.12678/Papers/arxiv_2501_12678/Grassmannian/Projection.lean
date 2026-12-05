module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BorderedGram
public import PaperLib.LinearAlgebra.Matrix.StructuralPredicates
public import PaperLib.Topology.Grassmannian.GapMetric
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Grassmannian Projectors, Ehresmann Charts, and Matrix Ingestion

This module formalizes §4.1.1 (`sec:ehresmann`, `eqn:permutation_indices`) and Appendix F.1
(`sec:ingestion`, `eqn:ingestion_general`), together with Algorithms 3–4, of Robinett, Orecchia,
and Riesenfeld (`arXiv:2501.12678v1`), bridging the paper's orthogonal-projector Grassmannian model
(`Matrix.IsOrthProjMatrix`, `Matrix.colProjMatrix`, and `Equiv.Perm.permMatrix`) to
`TauCeti.finiteGrassmannian` and `PaperLib`'s `starProjectionMap`/`projectorLocus`.

## Main declarations

* `Matrix.IsOrthProjMatrix`, `Papers.«arxiv-2501.12678».isOrthProjMatrix_conj_of_orthogonal`,
  `Papers.«arxiv-2501.12678».IsGrassmannProj`, `Matrix.colProjMatrix`,
  `Papers.«arxiv-2501.12678».posDef_colGram_of_isUnit_det`,
  `Papers.«arxiv-2501.12678».isGrassmannProj_colProjMatrix`: Orthogonal projection matrices,
  rank-$k$ Grassmannians $\mathbf{Gr}_{n,k}$, and column-space projector
  $\mathbf{colproj}(X) = X(X^\top X)^{-1} X^\top$ with full-rank `IsUnit (Xᵀ * X).det` API.
* `Equiv.Perm.permMatrix`, `Papers.«arxiv-2501.12678».orderedEhresmannPerm`,
  `Papers.«arxiv-2501.12678».ehresmannCenter₀`, `Papers.«arxiv-2501.12678».ehresmannCenter`,
  `Papers.«arxiv-2501.12678».ehresmannCenter_orderedEhresmannPerm_injective`:
  Permutation matrices, strictly increasing index-set Ehresmann permutations
  (`eqn:permutation_indices`), Ehresmann chart centers, and their $\binom{n}{k}$ one-to-one
  correspondence.
* `Papers.«arxiv-2501.12678».ehresmannLift`, `Papers.«arxiv-2501.12678».ehresmannChartInv₀`,
  `Papers.«arxiv-2501.12678».ehresmannChartInv`,
  `Papers.«arxiv-2501.12678».ehresmannChartInv₀_injective`,
  `Papers.«arxiv-2501.12678».ehresmannChartInv_injective`,
  `Papers.«arxiv-2501.12678».exists_ehresmannChartInv_eq_of_isGrassmannProj`,
  `Papers.«arxiv-2501.12678».exists_orderedEhresmannChartInv_eq_of_isGrassmannProj`:
  Ehresmann graph-lifting, inverse coordinate chart maps $\varphi_0^{-1}$ and $\varphi_\pi^{-1}$,
  injectivity, and Ehresmann / ordered Ehresmann chart covering of $\mathbf{Gr}_{n,k}$.
* `Papers.«arxiv-2501.12678».upperBlock`, `Papers.«arxiv-2501.12678».lowerBlock`,
  `Papers.«arxiv-2501.12678».ingestMatrix₀`, `Papers.«arxiv-2501.12678».ingestMatrix`,
  `Papers.«arxiv-2501.12678».trace_mul_ehresmannCenter_le_topK`: Matrix ingestion (Alg. 4,
  Eq. (F.1)) and top-$k$ diagonal optimality of Alg. 3.
* `Papers.«arxiv-2501.12678».starProjectionMap_graph_transpose`,
  `Papers.«arxiv-2501.12678».starProjectionMap_permGraph_transpose`,
  `Papers.«arxiv-2501.12678».exists_ehresmannChartInv_eq_of_mem_projectorLocus`,
  `Papers.«arxiv-2501.12678».exists_orderedEhresmannChartInv_eq_of_mem_projectorLocus`:
  Canonical bridges identifying `ehresmannChartInv₀ A` and `ehresmannChartInv π A` with
  `TauCeti.finiteGrassmannian.starProjectionMap` and `projectorLocus`.

## Source correspondence

* §4.1.1 (`sec:ehresmann`, `eqn:permutation_indices`, `ex_article.tex` lines 300–332):
  `Matrix.IsOrthProjMatrix`, `IsGrassmannProj`, `Matrix.colProjMatrix`,
  `isGrassmannProj_colProjMatrix`, `Equiv.Perm.permMatrix`, `orderedEhresmannPerm`,
  `ehresmannCenter₀`, `ehresmannCenter`, `ehresmannCenter_orderedEhresmannPerm_injective`,
  `ehresmannLift`, `ehresmannChartInv₀`, `ehresmannChartInv`,
  `ehresmannChartInv₀_injective`, `ehresmannChartInv_injective`,
  `exists_ehresmannChartInv_eq_of_isGrassmannProj`,
  `exists_orderedEhresmannChartInv_eq_of_isGrassmannProj`,
  `exists_orderedEhresmannChartInv_eq_of_mem_projectorLocus`.
* Appendix F.1 (`sec:ingestion`, `eqn:ingestion_general`, `ex_supplement.tex` lines 491–515) and
  Algorithms 3–4 (`alg:grass_identify`, `alg:grass_ingest`, `ex_supplement.tex` lines 231–254):
  `trace_mul_sum_single_diag`, `colProjMatrix_diag_nonneg`, `trace_mul_ehresmannCenter_le_topK`,
  `upperBlock`, `lowerBlock`, `ingestMatrix₀`, `ingestMatrix`,
  `conj_ehresmannChartInv₀_ingestMatrix`.
-/

public section

open Matrix

namespace Papers.arxiv_2501_12678

/-! ### 1. Grassmannian Projection Matrices and Column-Space Projectors -/

/-- Conjugation by an orthogonal matrix preserves `Matrix.IsOrthProjMatrix` (§4.1.2). -/
lemma isOrthProjMatrix_conj_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.IsOrthProjMatrix) (hQ : Qᵀ * Q = 1) :
    (Q * P * Qᵀ).IsOrthProjMatrix := by
  rw [Matrix.isOrthProjMatrix_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · calc
      (Q * P * Qᵀ) * (Q * P * Qᵀ) = Q * P * (Qᵀ * Q) * P * Qᵀ := by
        simp only [Matrix.mul_assoc]
      _ = Q * (P * P) * Qᵀ := by
        rw [hQ, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Q * P * Qᵀ := by rw [hP.1]
  · simp [Matrix.mul_assoc, hP.2]

/-- An $n \times n$ real matrix $P$ represents a point of $\mathbf{Gr}_{n,k}$ if it is an
orthogonal projection matrix of trace $k$ (§4.1.1). -/
def IsGrassmannProj {n : Type*} [Fintype n] (k : ℕ) (P : Matrix n n ℝ) : Prop :=
  P.IsOrthProjMatrix ∧ P.trace = (k : ℝ)

lemma isGrassmannProj_iff {n : Type*} [Fintype n] (k : ℕ) (P : Matrix n n ℝ) :
    IsGrassmannProj k P ↔ P.IsOrthProjMatrix ∧ P.trace = (k : ℝ) := Iff.rfl

lemma IsGrassmannProj.isOrthProjMatrix {n : Type*} [Fintype n] {k : ℕ}
    {P : Matrix n n ℝ} (hP : IsGrassmannProj k P) : P.IsOrthProjMatrix := hP.1

lemma IsGrassmannProj.trace_eq {n : Type*} [Fintype n] {k : ℕ}
    {P : Matrix n n ℝ} (hP : IsGrassmannProj k P) : P.trace = (k : ℝ) := hP.2

/-- Conjugation by an orthogonal matrix preserves `IsGrassmannProj` (§4.1.2). -/
lemma IsGrassmannProj.conj_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}
    {P Q : Matrix n n ℝ} (hP : IsGrassmannProj k P) (hQ : Qᵀ * Q = 1) :
    IsGrassmannProj k (Q * P * Qᵀ) := by
  refine ⟨isOrthProjMatrix_conj_of_orthogonal hP.1 hQ, ?_⟩
  rw [trace_mul_comm (Q * P) Qᵀ, ← Matrix.mul_assoc, hQ, Matrix.one_mul, hP.2]

/-- When $X^\top X$ has unit determinant, the column Gram matrix `Matrix.colGram X` is positive
definite. -/
lemma posDef_colGram_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (Matrix.colGram X).PosDef :=
  (Matrix.colGram_posSemidef X).posDef_iff_det_ne_zero.mpr <| by
    rw [Matrix.colGram_def]
    exact hX.ne_zero

/-- When $X^\top X$ is invertible, `Matrix.colProjMatrix X * X = X`. -/
private lemma colProjMatrix_mul_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    Matrix.colProjMatrix X * X = X :=
  Matrix.colProjMatrix_mul (posDef_colGram_of_isUnit_det hX)

/-- When $X^\top X$ is invertible, `Xᵀ * Matrix.colProjMatrix X = Xᵀ`. -/
lemma self_transpose_mul_colProjMatrix_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    Xᵀ * Matrix.colProjMatrix X = Xᵀ := by
  calc
    Xᵀ * Matrix.colProjMatrix X = (Matrix.colProjMatrix X * X)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_colProjMatrix]
    _ = Xᵀ := by rw [colProjMatrix_mul_of_isUnit_det hX]

/-- When $X^\top X$ is invertible, `Matrix.colProjMatrix X` is idempotent. -/
private lemma colProjMatrix_mul_self_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    Matrix.colProjMatrix X * Matrix.colProjMatrix X = Matrix.colProjMatrix X :=
  Matrix.colProjMatrix_mul_self (posDef_colGram_of_isUnit_det hX)

/-- When $X^\top X$ is invertible, `Matrix.colProjMatrix X` is an orthogonal projection matrix. -/
private lemma isOrthProjMatrix_colProjMatrix_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (Matrix.colProjMatrix X).IsOrthProjMatrix :=
  Matrix.isOrthProjMatrix_iff.mpr
    ⟨colProjMatrix_mul_self_of_isUnit_det hX, Matrix.transpose_colProjMatrix X⟩

/-- When $X^\top X$ is invertible, $\mathrm{Tr}(\mathbf{colproj}(X)) = |k|$. -/
lemma trace_colProjMatrix_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (Matrix.colProjMatrix X).trace = (Fintype.card k : ℝ) := by
  rw [Matrix.colProjMatrix_def, Matrix.colGram_def, trace_mul_comm (X * (Xᵀ * X)⁻¹) Xᵀ,
    ← Matrix.mul_assoc, mul_nonsing_inv _ hX, trace_one]

/-- When $X^\top X$ is invertible, `Matrix.colProjMatrix X` belongs to $\mathbf{Gr}_{n,|k|}$. -/
lemma isGrassmannProj_colProjMatrix {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    IsGrassmannProj (Fintype.card k) (Matrix.colProjMatrix X) :=
  ⟨isOrthProjMatrix_colProjMatrix_of_isUnit_det hX, trace_colProjMatrix_of_isUnit_det hX⟩

/-- When $X^\top X$ is invertible, `Matrix.colProjMatrix X` is positive semidefinite
(Appendix F.1). -/
lemma posSemidef_colProjMatrix_of_isUnit_det {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) :
    (Matrix.colProjMatrix X).PosSemidef :=
  (isOrthProjMatrix_colProjMatrix_of_isUnit_det hX).posSemidef

/-- Every diagonal entry of `Matrix.colProjMatrix X` is nonnegative when $X$ has full column rank
(Appendix F.1, line 498). -/
lemma colProjMatrix_diag_nonneg {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {X : Matrix n k ℝ} (hX : IsUnit (Xᵀ * X).det) (i : n) :
    0 ≤ Matrix.colProjMatrix X i i :=
  (posSemidef_colProjMatrix_of_isUnit_det hX).diag_nonneg

/-- Right $\mathrm{GL}_k$-invariance: $\mathbf{colproj}(X G) = \mathbf{colproj}(X)$ for every
invertible $k \times k$ matrix $G$. -/
lemma colProjMatrix_mul_invertible {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (X : Matrix n k ℝ) {G : Matrix k k ℝ} (hG : IsUnit G.det) :
    Matrix.colProjMatrix (X * G) = Matrix.colProjMatrix X := by
  have hGt : IsUnit Gᵀ.det := by simpa [det_transpose] using hG
  have hinv : ((X * G)ᵀ * (X * G))⁻¹ = G⁻¹ * (Xᵀ * X)⁻¹ * (Gᵀ)⁻¹ := by
    have hmul : (X * G)ᵀ * (X * G) = Gᵀ * ((Xᵀ * X) * G) := by
      simp [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  rw [Matrix.colProjMatrix_def, Matrix.colProjMatrix_def, Matrix.colGram_def, Matrix.colGram_def,
    hinv]
  calc
    (X * G) * (G⁻¹ * (Xᵀ * X)⁻¹ * (Gᵀ)⁻¹) * (X * G)ᵀ
      = X * ((G * G⁻¹) * (Xᵀ * X)⁻¹ * ((Gᵀ)⁻¹ * Gᵀ)) * Xᵀ := by
      simp [Matrix.mul_assoc]
    _ = X * (Xᵀ * X)⁻¹ * Xᵀ := by
      rw [mul_nonsing_inv _ hG, nonsing_inv_mul _ hGt, Matrix.one_mul, Matrix.mul_one]

/-- Left multiplication of $X$ by a matrix $Q$ with $Q^\top Q = I$ conjugates
`Matrix.colProjMatrix X` by $Q$. -/
lemma colProjMatrix_left_mul_orthogonal {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    (X : Matrix n k ℝ) {Q : Matrix n n ℝ} (hQ : Qᵀ * Q = 1) :
    Matrix.colProjMatrix (Q * X) = Q * Matrix.colProjMatrix X * Qᵀ := by
  have hinner : (Q * X)ᵀ * (Q * X) = Xᵀ * X := by
    calc
      (Q * X)ᵀ * (Q * X) = Xᵀ * (Qᵀ * Q) * X := by simp [Matrix.mul_assoc]
      _ = Xᵀ * X := by rw [hQ, Matrix.mul_one]
  rw [Matrix.colProjMatrix_def, Matrix.colProjMatrix_def, Matrix.colGram_def, Matrix.colGram_def,
    hinner]
  simp [Matrix.mul_assoc]

/-- Appendix F.1 identity (`ex_supplement.tex` lines 493–497): Frobenius inner product of $P$ with
$\sum_{j \in S} e_j e_j^\top$ equals $\sum_{j \in S} P_{jj}$. -/
lemma trace_mul_sum_single_diag {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (S : Finset n) :
    (P * ∑ j ∈ S, Matrix.single j j (1 : ℝ)).trace = ∑ j ∈ S, P j j := by
  rw [Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single, ite_and]

/-- Specialized Appendix F.1 identity for $P = \mathbf{colproj}(X)$. -/
lemma trace_colProjMatrix_mul_sum_single_diag {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (X : Matrix n k ℝ) (S : Finset n) :
    (Matrix.colProjMatrix X * ∑ j ∈ S, Matrix.single j j (1 : ℝ)).trace =
      ∑ j ∈ S, Matrix.colProjMatrix X j j :=
  trace_mul_sum_single_diag (Matrix.colProjMatrix X) S

/-! ### 2. Permutation Matrices, Ehresmann Charts, and Matrix Ingestion -/

/-- Orthogonality of the row-permutation matrix `π⁻¹.permMatrix ℝ` (`P_π P_πᵀ = I`). -/
private lemma symm_permMatrix_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) :
    π⁻¹.permMatrix ℝ * (π⁻¹.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Orthogonality of the row-permutation matrix `π⁻¹.permMatrix ℝ` (`P_πᵀ P_π = I`). -/
private lemma transpose_mul_symm_permMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) :
    (π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- The ordered Ehresmann permutation $\pi_{i_1,\ldots,i_k}$ (`eqn:permutation_indices`,
`ex_article.tex` lines 302–307) determined by a $k$-element subset
$S \subseteq \mathrm{Fin}\,(k+m)$: it sends the first $k$ indices in increasing order to $S$ and
the remaining $m$ indices in increasing order to $S^c$. -/
noncomputable def orderedEhresmannPerm {k m : ℕ} (S : Finset (Fin (k + m)))
    (hS : S.card = k) : Equiv.Perm (Fin k ⊕ Fin m) :=
  let hSc : Sᶜ.card = m := by
    have h := S.card_add_card_compl
    simp only [Fintype.card_fin] at h
    omega
  let e : Fin k ↪o Fin (k + m) := S.orderEmbOfFin hS
  let e' : Fin m ↪o Fin (k + m) := Sᶜ.orderEmbOfFin hSc
  let g : Fin k ⊕ Fin m → Fin (k + m) := Sum.elim e e'
  have hginj : Function.Injective g := by
    rintro (i | l) (i' | l') h
    · exact congrArg Sum.inl (e.injective h)
    · have hi : e i ∈ S := S.orderEmbOfFin_mem hS i
      have hl' : e' l' ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem hSc l'
      change e i = e' l' at h
      rw [h] at hi
      exact False.elim (Finset.mem_compl.mp hl' hi)
    · have hl : e' l ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem hSc l
      have hi' : e i' ∈ S := S.orderEmbOfFin_mem hS i'
      change e' l = e i' at h
      rw [← h] at hi'
      exact False.elim (Finset.mem_compl.mp hl hi')
    · exact congrArg Sum.inr (e'.injective h)
  (Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, by simp⟩)).trans
    finSumFinEquiv.symm

lemma orderedEhresmannPerm_apply_inl {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k)
    (j : Fin k) :
    finSumFinEquiv (orderedEhresmannPerm S hS (Sum.inl j)) = S.orderEmbOfFin hS j := by
  simp [orderedEhresmannPerm]

lemma orderedEhresmannPerm_apply_inr {k m : ℕ} (S : Finset (Fin (k + m))) (hS : S.card = k)
    (l : Fin m) :
    finSumFinEquiv (orderedEhresmannPerm S hS (Sum.inr l)) =
      Sᶜ.orderEmbOfFin
        (by have h := S.card_add_card_compl; simp only [Fintype.card_fin] at h; omega)
        l := by
  simp [orderedEhresmannPerm]

/-- The standard Ehresmann chart center $\varphi_0^{-1}(0) = \mathrm{diag}(I_k, 0_m)$ on
$\mathrm{Fin}\ k \oplus \mathrm{Fin}\ m$ (§4.1.1 and Eq. (4.2)). -/
def ehresmannCenter₀ (k m : ℕ) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 0 0

lemma ehresmannCenter₀_def (k m : ℕ) :
    ehresmannCenter₀ k m = Matrix.fromBlocks 1 0 0 0 := by rfl

@[simp]
lemma ehresmannCenter₀_transpose (k m : ℕ) :
    (ehresmannCenter₀ k m)ᵀ = ehresmannCenter₀ k m := by
  simp [ehresmannCenter₀, fromBlocks_transpose]

@[simp]
lemma ehresmannCenter₀_mul_self (k m : ℕ) :
    ehresmannCenter₀ k m * ehresmannCenter₀ k m = ehresmannCenter₀ k m := by
  simp [ehresmannCenter₀, fromBlocks_multiply]

lemma isOrthProjMatrix_ehresmannCenter₀ (k m : ℕ) :
    (ehresmannCenter₀ k m).IsOrthProjMatrix :=
  Matrix.isOrthProjMatrix_iff.mpr
    ⟨ehresmannCenter₀_mul_self k m, ehresmannCenter₀_transpose k m⟩

@[simp]
lemma trace_ehresmannCenter₀ (k m : ℕ) :
    (ehresmannCenter₀ k m).trace = (k : ℝ) := by
  simp [ehresmannCenter₀, Matrix.trace, Fintype.sum_sum_type]

lemma isGrassmannProj_ehresmannCenter₀ (k m : ℕ) :
    IsGrassmannProj k (ehresmannCenter₀ k m) :=
  ⟨isOrthProjMatrix_ehresmannCenter₀ k m, trace_ehresmannCenter₀ k m⟩

/-- The Ehresmann chart center $P_\pi \mathrm{diag}(I_k, 0_m) P_\pi^\top$ associated with a
permutation $\pi$ of $\mathrm{Fin}\ k \oplus \mathrm{Fin}\ m$ (§4.1.1). -/
def ehresmannCenter {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  π⁻¹.permMatrix ℝ * ehresmannCenter₀ k m * (π⁻¹.permMatrix ℝ)ᵀ

lemma ehresmannCenter_def {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    ehresmannCenter π =
      π⁻¹.permMatrix ℝ * ehresmannCenter₀ k m * (π⁻¹.permMatrix ℝ)ᵀ := by rfl

@[simp]
lemma ehresmannCenter_one (k m : ℕ) :
    ehresmannCenter (1 : Equiv.Perm (Fin k ⊕ Fin m)) = ehresmannCenter₀ k m := by
  simp [ehresmannCenter]

lemma isOrthProjMatrix_ehresmannCenter {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    (ehresmannCenter π).IsOrthProjMatrix :=
  isOrthProjMatrix_conj_of_orthogonal
    (isOrthProjMatrix_ehresmannCenter₀ k m) (transpose_mul_symm_permMatrix π)

@[simp]
lemma trace_ehresmannCenter {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    (ehresmannCenter π).trace = (k : ℝ) :=
  ((isGrassmannProj_ehresmannCenter₀ k m).conj_of_orthogonal (transpose_mul_symm_permMatrix π)).2

lemma isGrassmannProj_ehresmannCenter {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    IsGrassmannProj k (ehresmannCenter π) :=
  (isGrassmannProj_ehresmannCenter₀ k m).conj_of_orthogonal (transpose_mul_symm_permMatrix π)

lemma ehresmannCenter_diag_apply {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (i : Fin k ⊕ Fin m) :
    ehresmannCenter π i i = if (π.symm i).isLeft then 1 else 0 := by
  rw [ehresmannCenter, Matrix.transpose_permMatrix, inv_inv,
    Matrix.mul_permMatrix_eq_colSlice, Matrix.permMatrix_mul_eq_rowSlice]
  simp only [Matrix.submatrix_apply, id_eq, Equiv.Perm.coe_inv]
  cases h : π.symm i <;> simp [ehresmannCenter₀]

private lemma mem_iff_ehresmannCenter_orderedEhresmannPerm_diag {k m : ℕ}
    (S : Finset (Fin (k + m))) (hS : S.card = k) (x : Fin (k + m)) :
    x ∈ S ↔
      ehresmannCenter (orderedEhresmannPerm S hS)
        (finSumFinEquiv.symm x) (finSumFinEquiv.symm x) = 1 := by
  rw [ehresmannCenter_diag_apply]
  constructor
  · intro hx
    obtain ⟨u, hu⟩ : ∃ u, finSumFinEquiv (orderedEhresmannPerm S hS u) = x :=
      ⟨(orderedEhresmannPerm S hS).symm (finSumFinEquiv.symm x), by simp⟩
    rcases u with j | l
    · have hij : (orderedEhresmannPerm S hS).symm (finSumFinEquiv.symm x) = Sum.inl j := by
        rw [Equiv.symm_apply_eq]
        exact finSumFinEquiv.injective (by simpa using hu.symm)
      simp [hij]
    · have hnot : finSumFinEquiv (orderedEhresmannPerm S hS (Sum.inr l)) ∉ S := by
        rw [orderedEhresmannPerm_apply_inr]
        exact Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem _ l)
      exact False.elim (hnot (hu.symm ▸ hx))
  · intro h
    by_cases hleft : ((orderedEhresmannPerm S hS).symm (finSumFinEquiv.symm x)).isLeft
    · obtain ⟨j, hj⟩ := Sum.isLeft_iff.mp hleft
      have hpeq := congrArg (fun u ↦ finSumFinEquiv (orderedEhresmannPerm S hS u)) hj
      have hxeq : x = finSumFinEquiv (orderedEhresmannPerm S hS (Sum.inl j)) := by
        simpa using hpeq
      rw [hxeq, orderedEhresmannPerm_apply_inl]
      exact S.orderEmbOfFin_mem hS j
    · simp [hleft] at h

/-- Injectivity of the ordered Ehresmann chart center map
$S \mapsto \mathrm{ehresmannCenter}(\pi_S)$ witnessing the $\binom{n}{k}$ one-to-one correspondence
between $k$-element subsets of $\mathrm{Fin}\,(k + m)$ and Ehresmann chart centers
(§4.1.1, `ex_article.tex` line 301). -/
theorem ehresmannCenter_orderedEhresmannPerm_injective {k m : ℕ}
    {S₁ S₂ : Finset (Fin (k + m))} {hS₁ : S₁.card = k} {hS₂ : S₂.card = k}
    (h : ehresmannCenter (orderedEhresmannPerm S₁ hS₁) =
      ehresmannCenter (orderedEhresmannPerm S₂ hS₂)) :
    S₁ = S₂ := by
  ext x
  rw [mem_iff_ehresmannCenter_orderedEhresmannPerm_diag S₁ hS₁ x,
    mem_iff_ehresmannCenter_orderedEhresmannPerm_diag S₂ hS₂ x, h]

/-- The Frobenius inner product $\mathrm{Tr}(P \cdot \mathrm{ehresmannCenter}(\pi))$ equals the
sum of the $k$ diagonal entries of $P$ selected by $\pi \circ \mathrm{inl}$ (Appendix F.1). -/
lemma trace_mul_ehresmannCenter {k m : ℕ}
    (P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ) (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    (P * ehresmannCenter π).trace = ∑ i : Fin k, P (π (Sum.inl i)) (π (Sum.inl i)) := by
  have hcyc : (P * ehresmannCenter π).trace =
      (((π⁻¹.permMatrix ℝ)ᵀ * P * π⁻¹.permMatrix ℝ) * ehresmannCenter₀ k m).trace := by
    rw [ehresmannCenter]
    calc
      (P * (π⁻¹.permMatrix ℝ * ehresmannCenter₀ k m * (π⁻¹.permMatrix ℝ)ᵀ)).trace
        = ((π⁻¹.permMatrix ℝ)ᵀ *
            (P * (π⁻¹.permMatrix ℝ * ehresmannCenter₀ k m))).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm]
      _ = (((π⁻¹.permMatrix ℝ)ᵀ * P * π⁻¹.permMatrix ℝ) * ehresmannCenter₀ k m).trace := by
        simp [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type]
  have hright : ∑ x : Fin m,
      (((π⁻¹.permMatrix ℝ)ᵀ * P * π⁻¹.permMatrix ℝ) * ehresmannCenter₀ k m)
        (Sum.inr x) (Sum.inr x) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [Matrix.mul_apply, ehresmannCenter₀, Fintype.sum_sum_type]
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleft : (((π⁻¹.permMatrix ℝ)ᵀ * P * π⁻¹.permMatrix ℝ) * ehresmannCenter₀ k m)
      (Sum.inl i) (Sum.inl i) =
      ((π⁻¹.permMatrix ℝ)ᵀ * P * π⁻¹.permMatrix ℝ) (Sum.inl i) (Sum.inl i) := by
    simp [Matrix.mul_apply, ehresmannCenter₀, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hleft, Matrix.transpose_permMatrix, inv_inv,
    Matrix.mul_permMatrix_eq_colSlice, Matrix.permMatrix_mul_eq_rowSlice]
  simp [Equiv.Perm.inv_def]

@[simp]
lemma trace_mul_ehresmannCenter₀ {k m : ℕ}
    (P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ) :
    (P * ehresmannCenter₀ k m).trace = ∑ i : Fin k, P (Sum.inl i) (Sum.inl i) := by
  simpa using trace_mul_ehresmannCenter P 1

/-- Optimality of Algorithm 3 (`alg:grass_identify`, `ex_supplement.tex` lines 231–242):
if permutation $\pi_0$ places $k$ diagonal entries of $P$ into the upper block that dominate every
remaining diagonal entry of $P$, then $\mathrm{Tr}(P \cdot \mathrm{ehresmannCenter}(\pi_0))$
maximizes $\mathrm{Tr}(P \cdot \mathrm{ehresmannCenter}(\pi))$ over all permutations $\pi$. -/
theorem trace_mul_ehresmannCenter_le_topK {k m : ℕ}
    (P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)
    (π₀ : Equiv.Perm (Fin k ⊕ Fin m))
    (htop : ∀ (j : Fin k) (r : Fin m),
      P (π₀ (Sum.inr r)) (π₀ (Sum.inr r)) ≤ P (π₀ (Sum.inl j)) (π₀ (Sum.inl j)))
    (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    (P * ehresmannCenter π).trace ≤ (P * ehresmannCenter π₀).trace := by
  rw [trace_mul_ehresmannCenter, trace_mul_ehresmannCenter]
  classical
  let f : Fin k ⊕ Fin m → ℝ := fun x ↦ P (π₀ x) (π₀ x)
  let σ : Equiv.Perm (Fin k ⊕ Fin m) := π₀.symm * π
  have hπ : (∑ i : Fin k, P (π (Sum.inl i)) (π (Sum.inl i))) =
      ∑ i : Fin k, f (σ (Sum.inl i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [f, σ]
  have hπ₀ : (∑ j : Fin k, P (π₀ (Sum.inl j)) (π₀ (Sum.inl j))) =
      ∑ j : Fin k, f (Sum.inl j) := rfl
  rw [hπ, hπ₀]
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ (σ (Sum.inl i)).isLeft
  let T : Finset (Fin k) := Finset.univ.filter fun j ↦ ∃ i : Fin k, Sum.inl j = σ (Sum.inl i)
  have hST_sum : (∑ i ∈ S, f (σ (Sum.inl i))) = ∑ j ∈ T, f (Sum.inl j) := by
    refine Finset.sum_bij (fun i hi ↦ (σ (Sum.inl i)).getLeft
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi))
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, Sum.inl_getLeft (σ (Sum.inl i)) hi⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 := Sum.inl_getLeft (σ (Sum.inl i₁)) hi₁
      have h2 := Sum.inl_getLeft (σ (Sum.inl i₂)) hi₂
      exact Sum.inl.inj (σ.injective (by rw [← h1, ← h2, heq]))
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨i, hi⟩
      exact ⟨i, by simp [S, ← hi], by simp [← hi]⟩
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Sum.inl_getLeft (σ (Sum.inl i)) hi]
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun i hi ↦ (σ (Sum.inl i)).getLeft
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi))
      ?_ ?_ ?_
    · intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, Sum.inl_getLeft (σ (Sum.inl i)) hi⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h1 := Sum.inl_getLeft (σ (Sum.inl i₁)) hi₁
      have h2 := Sum.inl_getLeft (σ (Sum.inl i₂)) hi₂
      exact Sum.inl.inj (σ.injective (by rw [← h1, ← h2, heq]))
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨i, hi⟩
      exact ⟨i, by simp [S, ← hi], by simp [← hi]⟩
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl T, hST_sum]
  refine add_le_add le_rfl ?_
  by_cases hSc : Sᶜ.Nonempty
  · have hcard_compl : Sᶜ.card = Tᶜ.card := by
      have h1 := Finset.card_add_card_compl S
      have h2 := Finset.card_add_card_compl T
      omega
    have hTc : Tᶜ.Nonempty := Finset.card_pos.mp (hcard_compl ▸ Finset.card_pos.mpr hSc)
    obtain ⟨jₘ, _, hjₘ⟩ := Tᶜ.exists_min_image (fun j ↦ f (Sum.inl j)) hTc
    calc
      ∑ i ∈ Sᶜ, f (σ (Sum.inl i))
        ≤ ∑ _i ∈ Sᶜ, f (Sum.inl jₘ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Sum.not_isLeft] at hi
        obtain ⟨r, hr⟩ := Sum.isRight_iff.mp hi
        rw [hr]
        exact htop jₘ r
      _ = ∑ _j ∈ Tᶜ, f (Sum.inl jₘ) := by simp [hcard_compl]
      _ ≤ ∑ j ∈ Tᶜ, f (Sum.inl j) := Finset.sum_le_sum fun j hj ↦ hjₘ j hj
  · rw [Finset.not_nonempty_iff_eq_empty] at hSc
    have hcard_compl : Tᶜ.card = 0 := by
      have h1 := Finset.card_add_card_compl S
      have h2 := Finset.card_add_card_compl T
      rw [hSc, Finset.card_empty] at h1
      omega
    rw [hSc, Finset.card_eq_zero.mp hcard_compl]
    simp

/-- The Ehresmann graph-lifting map $A \mapsto \binom{I_k}{A}$ (§4.1.1). -/
def ehresmannLift {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k) ℝ :=
  Matrix.of (Sum.elim (1 : Matrix (Fin k) (Fin k) ℝ) A)

@[simp]
lemma ehresmannLift_inl {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (i j : Fin k) :
    ehresmannLift A (Sum.inl i) j = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by rfl

@[simp]
lemma ehresmannLift_inr {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    ehresmannLift A (Sum.inr i) j = A i j := by rfl

/-- For any $A, B \in \mathbb{R}^{m \times k}$,
$\binom{I_k}{A}^\top \binom{I_k}{B} = I_k + A^\top B$. -/
@[simp]
lemma ehresmannLift_transpose_mul {k m : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    (ehresmannLift A)ᵀ * ehresmannLift B = 1 + Aᵀ * B := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hij, Ne.symm hij]

/-- Block decomposition of $\binom{I_k}{A} M \binom{I_k}{B}^\top$. -/
lemma ehresmannLift_mul_transpose {k m : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    ehresmannLift A * M * (ehresmannLift B)ᵀ =
      Matrix.fromBlocks M (M * Bᵀ) (A * M) (A * M * Bᵀ) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- For every matrix $A \in \mathbb{R}^{m \times k}$, $I_k + A^\top A$ is positive definite. -/
lemma posDef_one_add_transpose_mul_self {k m : Type*} [DecidableEq k] [Fintype m]
    (A : Matrix m k ℝ) : (1 + Aᵀ * A).PosDef := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  exact PosDef.one.add_posSemidef hpsd

/-- For every matrix $A \in \mathbb{R}^{m \times k}$, $I_m + A A^\top$ is positive definite. -/
lemma posDef_one_add_self_mul_transpose {k m : Type*} [Fintype k] [DecidableEq m]
    (A : Matrix m k ℝ) : (1 + A * Aᵀ).PosDef := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  exact PosDef.one.add_posSemidef hpsd

lemma isUnit_one_add_transpose_mul_self {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    (A : Matrix m k ℝ) : IsUnit (1 + Aᵀ * A) :=
  (posDef_one_add_transpose_mul_self A).isUnit

lemma isUnit_det_one_add_transpose_mul_self {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    (A : Matrix m k ℝ) : IsUnit (1 + Aᵀ * A).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul_self A)

lemma isUnit_one_add_self_mul_transpose {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (A : Matrix m k ℝ) : IsUnit (1 + A * Aᵀ) :=
  (posDef_one_add_self_mul_transpose A).isUnit

lemma isUnit_det_one_add_self_mul_transpose {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]
    (A : Matrix m k ℝ) : IsUnit (1 + A * Aᵀ).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_one_add_self_mul_transpose A)

/-- The inverse Ehresmann coordinate chart map
$\varphi_0^{-1}(A) = \mathbf{colproj}\binom{I_k}{A}$ (§4.1.1). -/
noncomputable def ehresmannChartInv₀ {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.colProjMatrix (ehresmannLift A)

/-- Block matrix representation of $\varphi_0^{-1}(A)$ (`ex_supplement.tex` line 729). -/
lemma ehresmannChartInv₀_eq_fromBlocks {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ehresmannChartInv₀ A =
      Matrix.fromBlocks (1 + Aᵀ * A)⁻¹ ((1 + Aᵀ * A)⁻¹ * Aᵀ)
        (A * (1 + Aᵀ * A)⁻¹) (A * (1 + Aᵀ * A)⁻¹ * Aᵀ) := by
  rw [ehresmannChartInv₀, Matrix.colProjMatrix_def, Matrix.colGram_def,
    ehresmannLift_transpose_mul, ehresmannLift_mul_transpose]

@[simp]
lemma ehresmannChartInv₀_zero (k m : ℕ) :
    ehresmannChartInv₀ (0 : Matrix (Fin m) (Fin k) ℝ) = ehresmannCenter₀ k m := by
  simp [ehresmannChartInv₀_eq_fromBlocks, ehresmannCenter₀]

lemma isOrthProjMatrix_ehresmannChartInv₀ {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    (ehresmannChartInv₀ A).IsOrthProjMatrix := by
  refine isOrthProjMatrix_colProjMatrix_of_isUnit_det ?_
  rw [ehresmannLift_transpose_mul]
  exact isUnit_det_one_add_transpose_mul_self A

lemma isGrassmannProj_ehresmannChartInv₀ {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    IsGrassmannProj k (ehresmannChartInv₀ A) := by
  have h := isGrassmannProj_colProjMatrix (X := ehresmannLift A) (by
    rw [ehresmannLift_transpose_mul]
    exact isUnit_det_one_add_transpose_mul_self A)
  simpa [ehresmannChartInv₀] using h

/-- The general Ehresmann inverse chart map
$\varphi_\pi^{-1}(A) = \mathbf{colproj}\left(P_\pi \binom{I_k}{A}\right)$ (§4.1.1). -/
noncomputable def ehresmannChartInv {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  Matrix.colProjMatrix (π⁻¹.permMatrix ℝ * ehresmannLift A)

lemma ehresmannChartInv_def {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    ehresmannChartInv π A =
      Matrix.colProjMatrix (π⁻¹.permMatrix ℝ * ehresmannLift A) := by rfl

lemma ehresmannChartInv_eq_conj {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    ehresmannChartInv π A =
      π⁻¹.permMatrix ℝ * ehresmannChartInv₀ A * (π⁻¹.permMatrix ℝ)ᵀ :=
  colProjMatrix_left_mul_orthogonal (ehresmannLift A) (transpose_mul_symm_permMatrix π)

@[simp]
lemma ehresmannChartInv_zero {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    ehresmannChartInv π (0 : Matrix (Fin m) (Fin k) ℝ) = ehresmannCenter π := by
  rw [ehresmannChartInv_eq_conj, ehresmannChartInv₀_zero, ehresmannCenter]

lemma isGrassmannProj_ehresmannChartInv {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    IsGrassmannProj k (ehresmannChartInv π A) := by
  rw [ehresmannChartInv_eq_conj]
  exact (isGrassmannProj_ehresmannChartInv₀ A).conj_of_orthogonal
    (transpose_mul_symm_permMatrix π)

/-- The upper $k \times r$ block $(I_k \mid 0_{k,m}) X$ (Appendix F.1, line 514). -/
def upperBlock {k m r : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ) : Matrix (Fin k) (Fin r) ℝ :=
  Matrix.of fun i j ↦ X (Sum.inl i) j

lemma upperBlock_def {k m r : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ) :
    upperBlock X = Matrix.of fun i j ↦ X (Sum.inl i) j := by rfl

/-- The lower $m \times r$ block $(0_{m,k} \mid I_m) X$ (Appendix F.1, line 514). -/
def lowerBlock {k m r : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ X (Sum.inr i) j

lemma lowerBlock_def {k m r : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ) :
    lowerBlock X = Matrix.of fun i j ↦ X (Sum.inr i) j := by rfl

@[simp]
lemma upperBlock_apply {k m r : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ)
    (i : Fin k) (j : Fin r) : upperBlock X i j = X (Sum.inl i) j := by rfl

@[simp]
lemma lowerBlock_apply {k m r : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin r) ℝ)
    (i : Fin m) (j : Fin r) : lowerBlock X i j = X (Sum.inr i) j := by rfl

@[simp]
lemma upperBlock_ehresmannLift {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    upperBlock (ehresmannLift A) = 1 := by rfl

@[simp]
lemma lowerBlock_ehresmannLift {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    lowerBlock (ehresmannLift A) = A := by rfl

/-- Matrix ingestion $X \mapsto X_L X_U^{-1}$ into the standard Ehresmann chart $\mathcal{V}_0$
(Algorithm 4 and Appendix F.1, Eq. (F.1)). -/
noncomputable def ingestMatrix₀ {k m : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin k) ℝ :=
  lowerBlock X * (upperBlock X)⁻¹

lemma ingestMatrix₀_def {k m : ℕ} (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) :
    ingestMatrix₀ X = lowerBlock X * (upperBlock X)⁻¹ := by rfl

/-- General matrix ingestion $X \mapsto (Q^\top X)_L ((Q^\top X)_U)^{-1}$ into the chart centered
at $Q \mathrm{diag}(I_k, 0_m) Q^\top$ (Algorithms 1 & 4 and Eq. (F.1)). -/
noncomputable def ingestMatrix {k m : ℕ} (Q : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)
    (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  ingestMatrix₀ (Qᵀ * X)

lemma ingestMatrix_def {k m : ℕ} (Q : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ)
    (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) :
    ingestMatrix Q X = ingestMatrix₀ (Qᵀ * X) := by rfl

@[simp]
lemma ingestMatrix₀_ehresmannLift {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ingestMatrix₀ (ehresmannLift A) = A := by
  simp [ingestMatrix₀]

/-- When the upper block $X_U$ is invertible, $X = \binom{I_k}{X_L X_U^{-1}} X_U$. -/
lemma ehresmannLift_ingestMatrix₀_mul_upperBlock {k m : ℕ}
    (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) (hU : IsUnit (upperBlock X).det) :
    ehresmannLift (ingestMatrix₀ X) * upperBlock X = X := by
  ext (i | i) j
  · simp [Matrix.mul_apply, Matrix.one_apply]
  · change (lowerBlock X * (upperBlock X)⁻¹ * upperBlock X) i j = X (Sum.inr i) j
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hU, Matrix.mul_one]
    rfl

/-- Right-inverse identity $\varphi_0^{-1}(\mathrm{ingestMatrix}_0(X)) = \mathbf{colproj}(X)$
whenever $X_U$ is invertible (§4.1.1 and Appendix F.1). -/
lemma ehresmannChartInv₀_ingestMatrix₀ {k m : ℕ}
    (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) (hU : IsUnit (upperBlock X).det) :
    ehresmannChartInv₀ (ingestMatrix₀ X) = Matrix.colProjMatrix X := by
  rw [ehresmannChartInv₀, ← colProjMatrix_mul_invertible (ehresmannLift (ingestMatrix₀ X)) hU,
    ehresmannLift_ingestMatrix₀_mul_upperBlock X hU]

@[simp]
lemma ingestMatrix_symm_permMatrix_ehresmannLift {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    ingestMatrix (π⁻¹.permMatrix ℝ) (π⁻¹.permMatrix ℝ * ehresmannLift A) = A := by
  rw [ingestMatrix, ← Matrix.mul_assoc, transpose_mul_symm_permMatrix, Matrix.one_mul,
    ingestMatrix₀_ehresmannLift]

/-- For any orthogonal $Q$ and spanning matrix $X$ with invertible $(Q^\top X)_U$,
$Q \varphi_0^{-1}(\mathrm{ingestMatrix}(Q, X)) Q^\top = \mathbf{colproj}(X)$ (Eq. (F.1)). -/
lemma conj_ehresmannChartInv₀_ingestMatrix {k m : ℕ}
    {Q : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ} (hQ : Q * Qᵀ = 1)
    (X : Matrix (Fin k ⊕ Fin m) (Fin k) ℝ) (hU : IsUnit (upperBlock (Qᵀ * X)).det) :
    Q * ehresmannChartInv₀ (ingestMatrix Q X) * Qᵀ = Matrix.colProjMatrix X := by
  have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by simpa using hQ
  rw [ingestMatrix, ehresmannChartInv₀_ingestMatrix₀ (Qᵀ * X) hU,
    colProjMatrix_left_mul_orthogonal X hQt, transpose_transpose]
  calc
    Q * (Qᵀ * Matrix.colProjMatrix X * Q) * Qᵀ
      = (Q * Qᵀ) * Matrix.colProjMatrix X * (Q * Qᵀ) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.colProjMatrix X := by
      rw [hQ, Matrix.one_mul, Matrix.mul_one]

/-! ### 3. Bridges to `TauCeti.finiteGrassmannian` and `PaperLib` Projector Locus -/

/-- Canonical bridge identifying the reindexed Ehresmann chart projection `ehresmannChartInv₀ A`
with `TauCeti.finiteGrassmannian.starProjectionMap` of the graph plane `graph Aᵀ` (and hence an
element of `TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m)`). -/
theorem starProjectionMap_graph_transpose {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A)) =
      TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A)) ∈
        TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m) := by
  let P_mat : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A)
  let P_clm : EuclideanSpace ℝ (Fin (k + m)) →L[ℝ] EuclideanSpace ℝ (Fin (k + m)) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) P_mat
  have hP := Matrix.isOrthProjMatrix_iff.mp (isOrthProjMatrix_ehresmannChartInv₀ A)
  have hidem_mat : P_mat * P_mat = P_mat := by
    simp [P_mat, reindex_apply, submatrix_mul_equiv, hP.1]
  have hsa_mat : P_matᴴ = P_mat := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [P_mat, hP.2]
  have hidem : IsIdempotentElem P_clm := by
    change P_clm * P_clm = P_clm
    rw [← map_mul, hidem_mat]
  have hsa : IsSelfAdjoint P_clm := by
    change star P_clm = P_clm
    rw [← map_star, star_eq_conjTranspose, hsa_mat]
  let V := TauCeti.finiteGrassmannian.graph (𝕜 := ℝ) Aᵀ
  have hcol : ∀ (j : Fin k) (p : Fin (k + m)),
      (TauCeti.finiteGrassmannian.graphFrame (𝕜 := ℝ) Aᵀ).1 j p =
        ehresmannLift A (finSumFinEquiv.symm p) j := fun j p ↦ by
    obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective p
    rcases q with i | l
    · change (TauCeti.finiteGrassmannian.graphFrame Aᵀ).1 j (Fin.castAdd m i) = _
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · change (TauCeti.finiteGrassmannian.graphFrame Aᵀ).1 j (Fin.natAdd k l) = _
      simp [Matrix.transpose_apply]
  let X_mat : Matrix (Fin (k + m)) (Fin k) ℝ :=
    Matrix.of fun p j ↦ ehresmannLift A (finSumFinEquiv.symm p) j
  have hX_det : IsUnit (X_matᵀ * X_mat).det := by
    have hmul : X_matᵀ * X_mat = (ehresmannLift A)ᵀ * ehresmannLift A := by
      ext i j
      simp [X_mat, Matrix.mul_apply, Function.swap, ← finSumFinEquiv.sum_comp]
    rw [hmul, ehresmannLift_transpose_mul]
    exact isUnit_det_one_add_transpose_mul_self A
  have hP_colproj : P_mat = Matrix.colProjMatrix X_mat := by
    have hXtX : (X_matᵀ * X_mat)⁻¹ = ((ehresmannLift A)ᵀ * ehresmannLift A)⁻¹ := by
      congr 1
      ext i j
      simp [X_mat, Matrix.mul_apply, Function.swap, ← finSumFinEquiv.sum_comp]
    ext p q
    simp only [P_mat, ehresmannChartInv₀, Matrix.colProjMatrix_def, Matrix.colGram_def,
      reindex_apply, submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, X_mat,
      Matrix.of_apply, hXtX]
  have hP_range : LinearMap.range P_clm.toLinearMap = V.toEuclidean := by
    ext v
    dsimp only [V]
    rw [TauCeti.finiteGrassmannian.mem_toEuclidean,
      ← TauCeti.finiteGrassmannian.frameSpan_graphFrame Aᵀ,
      TauCeti.finiteGrassmannian.coe_frameSpan,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨w, rfl⟩
      let c : Fin k → ℝ := ((X_matᵀ * X_mat)⁻¹ * X_matᵀ).mulVec w.ofLp
      refine ⟨c, ?_⟩
      ext p
      change (∑ i : Fin k, c i • (TauCeti.finiteGrassmannian.graphFrame Aᵀ).1 i) p =
        (P_mat.mulVec w.ofLp) p
      rw [hP_colproj, Matrix.colProjMatrix_def, Matrix.colGram_def, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]
      simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, hcol j p]
      rfl
    · rintro ⟨c, hc⟩
      refine ⟨v, ?_⟩
      have hv_eq : v.ofLp = X_mat.mulVec c := by
        ext p
        rw [← congrFun hc p]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm, hcol j p]
        rfl
      apply PiLp.ext
      intro p
      change (P_mat.mulVec v.ofLp) p = v.ofLp p
      rw [hv_eq, hP_colproj, Matrix.mulVec_mulVec, colProjMatrix_mul_of_isUnit_det hX_det]
  have hsp := (isStarProjection_iff_eq_starProjection_range.mp ⟨hidem, hsa⟩).2
  have hstar : P_clm = TauCeti.finiteGrassmannian.starProjectionMap V := by
    rw [hsp, TauCeti.finiteGrassmannian.starProjectionMap_def]
    congr 1
  refine ⟨hstar, ?_⟩
  change P_clm ∈ TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m)
  rw [hstar]
  exact TauCeti.finiteGrassmannian.starProjectionMap_mem_projectorLocus V

/-- Canonical bridge identifying the conjugated Ehresmann chart projection `ehresmannChartInv π A`
with `TauCeti.finiteGrassmannian.starProjectionMap (permGraph σ Aᵀ)` for the corresponding
coordinate permutation $\sigma \in S_{k+m}$. -/
theorem starProjectionMap_permGraph_transpose {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m))
    (A : Matrix (Fin m) (Fin k) ℝ) :
    let σ : Equiv.Perm (Fin (k + m)) :=
      (finSumFinEquiv.symm.trans π).trans finSumFinEquiv
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv π A)) =
      TauCeti.finiteGrassmannian.starProjectionMap
        (TauCeti.finiteGrassmannian.permGraph (𝕜 := ℝ) σ Aᵀ) := by
  intro σ
  let U_mat : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (π⁻¹.permMatrix ℝ)
  have hU_orth : U_mat ∈ Matrix.unitaryGroup (Fin (k + m)) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change U_matᵀ * U_mat = 1
    simp [U_mat, reindex_apply, submatrix_mul_equiv, ← Matrix.permMatrix_mul]
  let U : Matrix.unitaryGroup (Fin (k + m)) ℝ := ⟨U_mat, hU_orth⟩
  have hU_inv : ((U⁻¹ : Matrix.unitaryGroup (Fin (k + m)) ℝ) :
      Matrix (Fin (k + m)) (Fin (k + m)) ℝ) = U_matᵀ := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
  have hconj : Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv π A) =
      U_mat * Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A) * U_matᵀ := by
    rw [ehresmannChartInv_eq_conj]
    simp [U_mat, reindex_apply, submatrix_mul_equiv]
  rw [hconj, map_mul, map_mul, ← hU_inv,
    (starProjectionMap_graph_transpose A).1,
    ← TauCeti.finiteGrassmannian.starProjectionMap_mapLinearIsometryEquiv_unitary U]
  congr 1
  apply Subtype.ext
  ext w
  rw [TauCeti.finiteGrassmannian.mapLinearIsometryEquiv_apply,
    TauCeti.finiteGrassmannian.mem_mapLinearIsometry_iff,
    TauCeti.finiteGrassmannian.permGraph_def,
    TauCeti.finiteGrassmannian.mem_permEquiv_iff]
  have hU_mulVec (v : Fin (k + m) → ℝ) (i : Fin (k + m)) :
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearIsometry
        (WithLp.toLp 2 v)).ofLp i = v (σ.symm i) := by
    rw [LinearIsometryEquiv.coe_toLinearIsometry,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    change (U_mat *ᵥ v) i = v (σ.symm i)
    have hmul : (U_mat *ᵥ v) i =
        (π⁻¹.permMatrix ℝ *ᵥ (v ∘ finSumFinEquiv)) (finSumFinEquiv.symm i) := by
      simp only [U_mat, Matrix.mulVec, dotProduct, reindex_apply, submatrix_apply,
        Function.comp_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp
    rw [hmul, Matrix.permMatrix_mulVec]
    rfl
  constructor
  · rintro ⟨v, hv, rfl⟩
    convert hv using 1
    ext i
    rw [hU_mulVec]
    simp
  · intro hw
    refine ⟨fun i ↦ w (σ i), hw, ?_⟩
    ext i
    rw [hU_mulVec]
    simp

/-- Injectivity of the standard inverse Ehresmann coordinate chart map $\varphi_0^{-1}$
(§4.1.1). -/
theorem ehresmannChartInv₀_injective {k m : ℕ} :
    Function.Injective (ehresmannChartInv₀ (k := k) (m := m)) := by
  intro A B h
  have hclm :
      Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ A)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv₀ B)) :=
    congrArg
      (fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex finSumFinEquiv finSumFinEquiv M)) h
  rw [(starProjectionMap_graph_transpose A).1, (starProjectionMap_graph_transpose B).1] at hclm
  have htr := TauCeti.finiteGrassmannian.graph_injective
    (TauCeti.finiteGrassmannian.starProjectionMap_injective hclm)
  exact Matrix.transpose_inj.mp htr

/-- Injectivity of every inverse Ehresmann coordinate chart map $\varphi_\pi^{-1}$ (§4.1.1). -/
theorem ehresmannChartInv_injective {k m : ℕ} (π : Equiv.Perm (Fin k ⊕ Fin m)) :
    Function.Injective (ehresmannChartInv (k := k) (m := m) π) := by
  intro A B h
  rw [ehresmannChartInv_eq_conj, ehresmannChartInv_eq_conj] at h
  have hconj := congrArg (fun M ↦ (π⁻¹.permMatrix ℝ)ᵀ * M * π⁻¹.permMatrix ℝ) h
  have hL : (π⁻¹.permMatrix ℝ)ᵀ *
      (π⁻¹.permMatrix ℝ * ehresmannChartInv₀ A * (π⁻¹.permMatrix ℝ)ᵀ) *
      π⁻¹.permMatrix ℝ = ehresmannChartInv₀ A := by
    calc
      (π⁻¹.permMatrix ℝ)ᵀ *
          (π⁻¹.permMatrix ℝ * ehresmannChartInv₀ A * (π⁻¹.permMatrix ℝ)ᵀ) *
          π⁻¹.permMatrix ℝ
        = ((π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ) * ehresmannChartInv₀ A *
            ((π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ) := by simp only [Matrix.mul_assoc]
      _ = ehresmannChartInv₀ A := by
        rw [transpose_mul_symm_permMatrix, Matrix.one_mul, Matrix.mul_one]
  have hR : (π⁻¹.permMatrix ℝ)ᵀ *
      (π⁻¹.permMatrix ℝ * ehresmannChartInv₀ B * (π⁻¹.permMatrix ℝ)ᵀ) *
      π⁻¹.permMatrix ℝ = ehresmannChartInv₀ B := by
    calc
      (π⁻¹.permMatrix ℝ)ᵀ *
          (π⁻¹.permMatrix ℝ * ehresmannChartInv₀ B * (π⁻¹.permMatrix ℝ)ᵀ) *
          π⁻¹.permMatrix ℝ
        = ((π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ) * ehresmannChartInv₀ B *
            ((π⁻¹.permMatrix ℝ)ᵀ * π⁻¹.permMatrix ℝ) := by simp only [Matrix.mul_assoc]
      _ = ehresmannChartInv₀ B := by
        rw [transpose_mul_symm_permMatrix, Matrix.one_mul, Matrix.mul_one]
  rw [hL, hR] at hconj
  exact ehresmannChartInv₀_injective hconj

/-- Ehresmann chart covering of `TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m)`:
every orthogonal projection operator of rank $k$ on $\mathbb{R}^{k+m}$ equals
`ehresmannChartInv π A` for some Ehresmann chart permutation $\pi$ and chart matrix $A$
(§4.1.1, `ex_article.tex` line 319). -/
theorem exists_ehresmannChartInv_eq_of_mem_projectorLocus {k m : ℕ}
    {P : EuclideanSpace ℝ (Fin (k + m)) →L[ℝ] EuclideanSpace ℝ (Fin (k + m))}
    (hP : P ∈ TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m)) :
    ∃ (π : Equiv.Perm (Fin k ⊕ Fin m)) (A : Matrix (Fin m) (Fin k) ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (ehresmannChartInv π A)) = P := by
  rw [← TauCeti.finiteGrassmannian.range_starProjectionMap_eq_projectorLocus] at hP
  rcases hP with ⟨V, rfl⟩
  obtain ⟨σ, B, rfl⟩ := TauCeti.finiteGrassmannian.exists_permGraph_eq V
  let π : Equiv.Perm (Fin k ⊕ Fin m) := (finSumFinEquiv.trans σ).trans finSumFinEquiv.symm
  refine ⟨π, Bᵀ, ?_⟩
  have hperm : (finSumFinEquiv.symm.trans π).trans finSumFinEquiv = σ := by
    ext i; simp [π]
  simpa [hperm] using starProjectionMap_permGraph_transpose π Bᵀ

/-- Ehresmann chart covering of `IsGrassmannProj`: every $(k+m) \times (k+m)$ orthogonal
projection matrix $P$ of trace $k$ lies in the image of some Ehresmann inverse chart
$\varphi_\pi^{-1}$ (§4.1.1, `ex_article.tex` line 319). -/
theorem exists_ehresmannChartInv_eq_of_isGrassmannProj {k m : ℕ}
    {P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ} (hP : IsGrassmannProj k P) :
    ∃ (π : Equiv.Perm (Fin k ⊕ Fin m)) (A : Matrix (Fin m) (Fin k) ℝ),
      ehresmannChartInv π A = P := by
  let P_mat : Matrix (Fin (k + m)) (Fin (k + m)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv P
  let P_clm : EuclideanSpace ℝ (Fin (k + m)) →L[ℝ] EuclideanSpace ℝ (Fin (k + m)) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) P_mat
  have hP_orth := Matrix.isOrthProjMatrix_iff.mp hP.1
  have hidem_mat : P_mat * P_mat = P_mat := by
    simp [P_mat, reindex_apply, submatrix_mul_equiv, hP_orth.1]
  have hsa_mat : P_matᴴ = P_mat := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [P_mat, hP_orth.2]
  have hidem : IsIdempotentElem P_clm := by
    change P_clm * P_clm = P_clm
    rw [← map_mul, hidem_mat]
  have hsa : IsSelfAdjoint P_clm := by
    change star P_clm = P_clm
    rw [← map_star, star_eq_conjTranspose, hsa_mat]
  let e : (Fin (k + m) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + m)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (k + m) → ℝ)).symm
  have hconj : P_clm.toLinearMap = e.conj (Matrix.toLin' P_mat) := by
    ext v i
    change (P_clm (WithLp.toLp 2 v)).ofLp i = (Matrix.toLin' P_mat v) i
    simp [P_clm, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.toLin'_apply]
  have htrace_lin : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + m))) P_clm.toLinearMap =
      (k : ℝ) := by
    rw [hconj, LinearMap.trace_conj',
      LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin (k + m))) (Matrix.toLin' P_mat)]
    calc
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin (k + m))) (Pi.basisFun ℝ (Fin (k + m)))
          (Matrix.toLin' P_mat)).trace
        = ∑ i : Fin (k + m), P_mat i i := by simp [Matrix.trace]
      _ = P.trace := by
        simpa [P_mat, Matrix.trace, Matrix.diag_apply] using
          finSumFinEquiv.symm.sum_comp (fun x ↦ P x x)
      _ = (k : ℝ) := hP.2
  have hidem_lin : IsIdempotentElem P_clm.toLinearMap :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap hidem
  have hfinrank_cast :
      (Module.finrank ℝ (LinearMap.range P_clm.toLinearMap) : ℝ) = (k : ℝ) := by
    rw [← (LinearMap.IsIdempotentElem.isProj_range _ hidem_lin).trace]
    exact htrace_lin
  have hmem : P_clm ∈ TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m) :=
    TauCeti.finiteGrassmannian.mem_projectorLocus_iff.mpr
      ⟨hidem, hsa, Nat.cast_injective hfinrank_cast⟩
  obtain ⟨π, A, hcov⟩ := exists_ehresmannChartInv_eq_of_mem_projectorLocus hmem
  refine ⟨π, A, ?_⟩
  apply (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective
  ext i j
  let ej : EuclideanSpace ℝ (Fin (k + m)) := WithLp.toLp 2 (Pi.single j 1)
  have hcol := congrArg (fun T ↦ (T ej).ofLp i) hcov
  simpa [P_clm, P_mat, ej, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_single]
    using hcol

private lemma symm_permMatrix_sumCongr_mul_ehresmannLift {k m : ℕ}
    (σ₁ : Equiv.Perm (Fin k)) (σ₂ : Equiv.Perm (Fin m)) (B : Matrix (Fin m) (Fin k) ℝ) :
    Equiv.Perm.permMatrix ℝ ((Equiv.sumCongr σ₁ σ₂ : Equiv.Perm (Fin k ⊕ Fin m))⁻¹) *
        ehresmannLift (B.submatrix σ₂ σ₁) =
      ehresmannLift B * σ₁⁻¹.permMatrix ℝ := by
  rw [Matrix.permMatrix_mul_eq_rowSlice, Matrix.mul_permMatrix_eq_colSlice]
  ext (a | b) j
  · simp [Matrix.one_apply, Equiv.symm_apply_eq, Equiv.Perm.inv_def]
  · simp [Equiv.Perm.inv_def]

private lemma isUnit_det_symm_permMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : IsUnit (σ⁻¹.permMatrix ℝ).det := by
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    ⟨⟨σ⁻¹.permMatrix ℝ, (σ⁻¹.permMatrix ℝ)ᵀ,
      symm_permMatrix_mul_transpose σ, transpose_mul_symm_permMatrix σ⟩, rfl⟩

private lemma exists_orderedEhresmannChartInv_eq_ehresmannChartInv {k m : ℕ}
    (π : Equiv.Perm (Fin k ⊕ Fin m)) (B : Matrix (Fin m) (Fin k) ℝ) :
    ∃ (S : Finset (Fin (k + m))) (hS : S.card = k) (A : Matrix (Fin m) (Fin k) ℝ),
      ehresmannChartInv (orderedEhresmannPerm S hS) A = ehresmannChartInv π B := by
  let S : Finset (Fin (k + m)) :=
    Finset.univ.image fun j : Fin k ↦ finSumFinEquiv (π (Sum.inl j))
  have hinj : Function.Injective fun j : Fin k ↦ finSumFinEquiv (π (Sum.inl j)) :=
    finSumFinEquiv.injective.comp (π.injective.comp fun _ _ h ↦ Sum.inl.inj h)
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let π₀ : Equiv.Perm (Fin k ⊕ Fin m) := orderedEhresmannPerm S hS
  let τ : Equiv.Perm (Fin k ⊕ Fin m) := π.symm * π₀
  have hτ_left : ∀ j : Fin k, (τ (Sum.inl j)).isLeft := by
    intro j
    have hmem : finSumFinEquiv (π₀ (Sum.inl j)) ∈ S := by
      rw [orderedEhresmannPerm_apply_inl]
      exact S.orderEmbOfFin_mem hS j
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
    have hpeq : π (Sum.inl j') = π₀ (Sum.inl j) := finSumFinEquiv.injective hj'
    have hτeq : τ (Sum.inl j) = Sum.inl j' := by
      change π.symm (π₀ (Sum.inl j)) = Sum.inl j'
      rw [← hpeq, Equiv.symm_apply_apply]
    simp [hτeq]
  have hτ_right : ∀ l : Fin m, (τ (Sum.inr l)).isRight := by
    intro l
    cases h : τ (Sum.inr l) with
    | inl j' =>
      have hpeq : π (Sum.inl j') = π₀ (Sum.inr l) := by
        have h' := congrArg π h
        simpa [τ] using h'.symm
      have hmem : finSumFinEquiv (π₀ (Sum.inr l)) ∈ S := by
        rw [← hpeq]
        exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩
      have hnot : finSumFinEquiv (π₀ (Sum.inr l)) ∉ S := by
        dsimp only [π₀]
        rw [orderedEhresmannPerm_apply_inr]
        exact Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem _ l)
      exact False.elim (hnot hmem)
    | inr l' => rfl
  have hτ_symm_left : ∀ j : Fin k, (τ.symm (Sum.inl j)).isLeft := by
    intro j
    cases h : τ.symm (Sum.inl j) with
    | inl j' => rfl
    | inr l' =>
      have h' : τ (Sum.inr l') = Sum.inl j := by
        have := congrArg τ h
        simpa using this.symm
      have hr := hτ_right l'
      simp [h'] at hr
  have hτ_symm_right : ∀ l : Fin m, (τ.symm (Sum.inr l)).isRight := by
    intro l
    cases h : τ.symm (Sum.inr l) with
    | inl j' =>
      have h' : τ (Sum.inl j') = Sum.inr l := by
        have := congrArg τ h
        simpa using this.symm
      have hl := hτ_left j'
      simp [h'] at hl
    | inr l' => rfl
  let σ₁ : Equiv.Perm (Fin k) :=
    { toFun := fun j ↦ (τ (Sum.inl j)).getLeft (hτ_left j)
      invFun := fun j ↦ (τ.symm (Sum.inl j)).getLeft (hτ_symm_left j)
      left_inv := fun j ↦ @Sum.inl.inj (Fin k) (Fin m) _ _ (by simp [Sum.inl_getLeft])
      right_inv := fun j ↦ @Sum.inl.inj (Fin k) (Fin m) _ _ (by simp [Sum.inl_getLeft]) }
  let σ₂ : Equiv.Perm (Fin m) :=
    { toFun := fun l ↦ (τ (Sum.inr l)).getRight (hτ_right l)
      invFun := fun l ↦ (τ.symm (Sum.inr l)).getRight (hτ_symm_right l)
      left_inv := fun l ↦ @Sum.inr.inj (Fin k) (Fin m) _ _ (by simp [Sum.inr_getRight])
      right_inv := fun l ↦ @Sum.inr.inj (Fin k) (Fin m) _ _ (by simp [Sum.inr_getRight]) }
  have hτ_eq : Equiv.sumCongr σ₁ σ₂ = τ := by
    ext (j | l)
    · simp [σ₁, Sum.inl_getLeft]
    · simp [σ₂, Sum.inr_getRight]
  have hπ₀ : orderedEhresmannPerm S hS = π * Equiv.sumCongr σ₁ σ₂ := by
    rw [hτ_eq]
    ext x
    change π₀ x = π (π.symm (π₀ x))
    simp
  refine ⟨S, hS, B.submatrix σ₂ σ₁, ?_⟩
  rw [ehresmannChartInv, hπ₀, _root_.mul_inv_rev, Matrix.permMatrix_mul, Matrix.mul_assoc,
    symm_permMatrix_sumCongr_mul_ehresmannLift, ← Matrix.mul_assoc,
    colProjMatrix_mul_invertible _ (isUnit_det_symm_permMatrix σ₁), ehresmannChartInv]

/-- Ordered Ehresmann chart covering of `TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m)`:
every orthogonal projection operator of rank $k$ on $\mathbb{R}^{k+m}$ equals
`ehresmannChartInv (orderedEhresmannPerm S hS) A` for some $k$-element subset
$S \subseteq \mathrm{Fin}\,(k + m)$ and chart matrix $A$ (§4.1.1, `ex_article.tex` line 319). -/
theorem exists_orderedEhresmannChartInv_eq_of_mem_projectorLocus {k m : ℕ}
    {P : EuclideanSpace ℝ (Fin (k + m)) →L[ℝ] EuclideanSpace ℝ (Fin (k + m))}
    (hP : P ∈ TauCeti.finiteGrassmannian.projectorLocus ℝ k (k + m)) :
    ∃ (S : Finset (Fin (k + m))) (hS : S.card = k) (A : Matrix (Fin m) (Fin k) ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (ehresmannChartInv (orderedEhresmannPerm S hS) A)) = P := by
  obtain ⟨π, B, hπB⟩ := exists_ehresmannChartInv_eq_of_mem_projectorLocus hP
  obtain ⟨S, hS, A, hSA⟩ := exists_orderedEhresmannChartInv_eq_ehresmannChartInv π B
  exact ⟨S, hS, A, by rw [hSA, hπB]⟩

/-- Ordered Ehresmann chart covering of `IsGrassmannProj`: every $(k+m) \times (k+m)$ orthogonal
projection matrix $P$ of trace $k$ lies in the image of $\varphi_{\pi_{i_1,\ldots,i_k}}^{-1}$
for some $k$-element index set $S \subseteq \mathrm{Fin}\,(k + m)$
(§4.1.1, `ex_article.tex` line 319). -/
theorem exists_orderedEhresmannChartInv_eq_of_isGrassmannProj {k m : ℕ}
    {P : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ} (hP : IsGrassmannProj k P) :
    ∃ (S : Finset (Fin (k + m))) (hS : S.card = k) (A : Matrix (Fin m) (Fin k) ℝ),
      ehresmannChartInv (orderedEhresmannPerm S hS) A = P := by
  obtain ⟨π, B, hπB⟩ := exists_ehresmannChartInv_eq_of_isGrassmannProj hP
  obtain ⟨S, hS, A, hSA⟩ := exists_orderedEhresmannChartInv_eq_ehresmannChartInv π B
  exact ⟨S, hS, A, hSA.trans hπB⟩

end Papers.arxiv_2501_12678
