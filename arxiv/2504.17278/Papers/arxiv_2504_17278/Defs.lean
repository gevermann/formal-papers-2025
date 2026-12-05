module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Raza, Obaid Ullah Ahmad, Mudassir
   Shabbir, Xenofon Koutsoukos, Waseem Abbas, "An upper bound on generalized cospectral mates of
   oriented graphs using skew-walk matrices", arXiv:2504.17278,
   https://arxiv.org/abs/2504.17278, DOI: https://doi.org/10.1016/j.laa.2026.06.009. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SkewSpectrum.SkewAdjacency
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Definitions and Spectral Preliminaries for Oriented Graphs

This module defines the fundamental objects and properties studied in Raza, Ahmad, Shabbir,
Koutsoukos, and Abbas (*An upper bound on generalized cospectral mates of oriented graphs using
skew-walk matrices*, `arXiv:2504.17278`):

* Skew-adjacency matrices `skewAdjMatrix` (bridged to `SimpleGraph.skewAdjMatrix`), all-ones
  vector `allOnesVec` and matrix `allOnesMat`, and skew-walk matrices `skewWalkMatrix` and
  `finSkewWalkMatrix`.
* Controllability (`IsControllable`), generalized skew cospectrality
  (`AreGeneralizedSkewCospectral`), generalized cospectral mates
  (`IsGeneralizedSkewCospectralMate`), self-transpose oriented graphs (`IsSelfTranspose`),
  `IsDGSS`, and `IsWDGSS`.
* The square-free walk-determinant family `InFamilyF`, the rational orthogonal transformation set
  `gammaSet`, integrality `IsIntegralMatrix`, and the rational matrix level `level`.
* Basic invariance lemmas: generalized skew cospectrality of `D` and `D.reverse`, isomorphism
  invariance, equivalence between `level Q = 1` and permutation matrices in `gammaSet D`, and
  divisibility properties of `level`.

## Main declarations

* `orientationSign`, `skewAdjMatrix`, `allOnesVec`, `allOnesMat`
* `skewWalkMatrix`, `finSkewWalkMatrix`
* `IsControllable`, `AreGeneralizedSkewCospectral`, `IsGeneralizedSkewCospectralMate`
* `IsSelfTranspose`, `IsDGSS`, `IsWDGSS`, `InFamilyF`
* `gammaSet`, `IsIntegralMatrix`, `level`

## Source correspondence

Corresponds to Sections `\label{section:intro}` and `\label{section:prelim}` of
`root.tex` (`arXiv:2504.17278`):
* Skew-adjacency matrix $S(D)$, walk matrix $W(D)$, controllability, generalized skew spectrum,
  mates, DGSS, transpose $D^T$, self-transpose, WDGSS, and $\mathcal{F}_n$.
* The transformation set $\Gamma(D)$, rational orthogonal level $\ell(Q)$, and characterization
  $\ell(Q) = 1 \iff Q$ is a permutation matrix for $Q \in \Gamma(D)$.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement-level notes on later
sections.
-/

public section

namespace Papers.arxiv_2504_17278

open Matrix Polynomial

/-! ### 1. Orientation Signs, Skew-Adjacency Matrices, and Skew-Walk Matrices -/

section SkewMatrix

variable {V W R : Type*}

/-- The `{-1, 0, 1}` orientation sign function of a digraph `D`, equal to `1` on arcs `(i, j)`,
`-1` on reverse arcs `(j, i)` (without a forward arc `(i, j)`), and `0` otherwise. -/
noncomputable def orientationSign (D : Digraph V) (i j : V) : ℤ :=
  by classical exact if D.Adj i j then 1 else if D.Adj j i then -1 else 0

/-- Definitional unfolding of `orientationSign`. -/
lemma orientationSign_def (D : Digraph V) (i j : V) :
    orientationSign D i j =
      @ite _ (D.Adj i j) (Classical.propDecidable _) 1
        (@ite _ (D.Adj j i) (Classical.propDecidable _) (-1) 0) := by
  rfl

/-- Evaluation of `orientationSign` on an arc `(i, j)`. -/
@[simp]
lemma orientationSign_of_adj {D : Digraph V} {i j : V} (h : D.Adj i j) :
    orientationSign D i j = 1 := by
  classical
  simp [orientationSign, h]

/-- Evaluation of `orientationSign` on a reverse arc `(j, i)` in an oriented graph. -/
@[simp]
lemma orientationSign_of_rev {D : Digraph V} (hD : D.IsOriented) {i j : V} (h : D.Adj j i) :
    orientationSign D i j = -1 := by
  classical
  have hnot : ¬ D.Adj i j := fun hij ↦ hD hij h
  simp [orientationSign, hnot, h]

/-- Evaluation of `orientationSign` when neither `(i, j)` nor `(j, i)` is an arc. -/
@[simp]
lemma orientationSign_of_not_adj {D : Digraph V} {i j : V} (h1 : ¬ D.Adj i j) (h2 : ¬ D.Adj j i) :
    orientationSign D i j = 0 := by
  classical
  simp [orientationSign, h1, h2]

/-- Antisymmetry of `orientationSign` for an oriented graph. -/
lemma orientationSign_symm {D : Digraph V} (hD : D.IsOriented) (i j : V) :
    orientationSign D j i = -orientationSign D i j := by
  by_cases hij : D.Adj i j
  · rw [orientationSign_of_adj hij, orientationSign_of_rev hD hij]
  · by_cases hji : D.Adj j i
    · rw [orientationSign_of_adj hji, orientationSign_of_rev hD hji, neg_neg]
    · rw [orientationSign_of_not_adj hji hij, orientationSign_of_not_adj hij hji, neg_zero]

/-- Reversing all arcs transposes `orientationSign`. -/
@[simp]
lemma orientationSign_reverse (D : Digraph V) (i j : V) :
    orientationSign D.reverse i j = orientationSign D j i := by
  rfl

/-- For an oriented graph `D`, `orientationSign D` is a valid `SimpleGraph.IsOrientation` of
`D.toSimpleGraphInclusive`. -/
theorem isOrientation_orientationSign {D : Digraph V} (hD : D.IsOriented) :
    D.toSimpleGraphInclusive.IsOrientation (orientationSign D) := by
  refine ⟨fun i j ↦ orientationSign_symm hD i j, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases hij.2 with h | h
    · exact Or.inl (orientationSign_of_adj h)
    · exact Or.inr (orientationSign_of_rev hD h)
  · simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, not_and, not_or] at hij
    by_cases hne : i = j
    · subst hne
      exact orientationSign_of_not_adj (hD.isLoopless i) (hD.isLoopless i)
    · exact orientationSign_of_not_adj (hij hne).1 (hij hne).2

/-- Reindexing `orientationSign` along a digraph isomorphism leaves values unchanged. -/
@[simp]
lemma orientationSign_iso {D : Digraph V} {C : Digraph W} (φ : D.Iso C) (i j : V) :
    orientationSign C (φ i) (φ j) = orientationSign D i j := by
  classical
  simp [orientationSign, φ.map_rel_iff]

/-- The skew-adjacency matrix `S(D)` of a digraph `D` over a ring `R`, defined via
`SimpleGraph.skewAdjMatrix`. -/
noncomputable def skewAdjMatrix (R : Type*) [Ring R] (D : Digraph V) : Matrix V V R :=
  SimpleGraph.skewAdjMatrix R (orientationSign D)

/-- Definitional unfolding of `skewAdjMatrix`. -/
lemma skewAdjMatrix_def (R : Type*) [Ring R] (D : Digraph V) :
    skewAdjMatrix R D = SimpleGraph.skewAdjMatrix R (orientationSign D) := by
  rfl

/-- Entrywise evaluation of `skewAdjMatrix`. -/
@[simp]
lemma skewAdjMatrix_apply (R : Type*) [Ring R] (D : Digraph V) (i j : V) :
    skewAdjMatrix R D i j = (orientationSign D i j : R) := by
  rfl

/-- Entry of `skewAdjMatrix R D` on an arc `(i, j)`. -/
lemma skewAdjMatrix_apply_of_adj (R : Type*) [Ring R] {D : Digraph V} {i j : V} (h : D.Adj i j) :
    skewAdjMatrix R D i j = 1 := by
  simp [h]

/-- Entry of `skewAdjMatrix R D` on a reverse arc `(j, i)` in an oriented graph. -/
lemma skewAdjMatrix_apply_of_rev (R : Type*) [Ring R] {D : Digraph V} (hD : D.IsOriented)
    {i j : V} (h : D.Adj j i) :
    skewAdjMatrix R D i j = -1 := by
  simp [hD, h]

/-- Entry of `skewAdjMatrix R D` on a non-adjacent pair. -/
lemma skewAdjMatrix_apply_of_not_adj (R : Type*) [Ring R] {D : Digraph V} {i j : V}
    (h1 : ¬ D.Adj i j) (h2 : ¬ D.Adj j i) :
    skewAdjMatrix R D i j = 0 := by
  simp [h1, h2]

/-- Mapping `skewAdjMatrix R D` along a ring homomorphism yields `skewAdjMatrix S D`. -/
@[simp]
lemma skewAdjMatrix_map {S : Type*} [Ring R] [Ring S] (φ : R →+* S) (D : Digraph V) :
    (skewAdjMatrix R D).map φ = skewAdjMatrix S D := by
  ext i j
  simp

/-- The skew-adjacency matrix of an oriented graph satisfies `S(D)ᵀ = -S(D)`. -/
theorem transpose_skewAdjMatrix (R : Type*) [Ring R] {D : Digraph V} (hD : D.IsOriented) :
    (skewAdjMatrix R D)ᵀ = -skewAdjMatrix R D :=
  (isOrientation_orientationSign hD).transpose_skewAdjMatrix R

/-- The real skew-adjacency matrix of an oriented graph satisfies `SimpleGraph.IsSkewAdjMatrix`. -/
theorem isSkewAdjMatrix_skewAdjMatrix {D : Digraph V} (hD : D.IsOriented) :
    D.toSimpleGraphInclusive.IsSkewAdjMatrix (skewAdjMatrix ℝ D) :=
  (isOrientation_orientationSign hD).isSkewAdjMatrix

/-- The skew-adjacency matrix of the converse `D.reverse` is the transpose of `S(D)`. -/
@[simp]
theorem skewAdjMatrix_reverse (R : Type*) [Ring R] (D : Digraph V) :
    skewAdjMatrix R D.reverse = (skewAdjMatrix R D)ᵀ := by
  rfl

/-- For an oriented graph `D`, `S(D.reverse) = -S(D)`. -/
theorem skewAdjMatrix_reverse_eq_neg (R : Type*) [Ring R] {D : Digraph V} (hD : D.IsOriented) :
    skewAdjMatrix R D.reverse = -skewAdjMatrix R D := by
  rw [skewAdjMatrix_reverse, transpose_skewAdjMatrix R hD]

/-- An oriented graph `D` is determined uniquely by its skew-adjacency matrix over any ring with
`1 ≠ -1` and `1 ≠ 0` (such as `ℤ`, `ℚ`, `ℝ`). -/
theorem adj_iff_skewAdjMatrix_eq_one (R : Type*) [Ring R] (h10 : (1 : R) ≠ 0)
    (h1neg1 : (1 : R) ≠ -1) {D : Digraph V} (hD : D.IsOriented) (i j : V) :
    D.Adj i j ↔ skewAdjMatrix R D i j = 1 := by
  refine ⟨fun h ↦ skewAdjMatrix_apply_of_adj R h, fun h ↦ ?_⟩
  by_cases hij : D.Adj i j
  · exact hij
  · by_cases hji : D.Adj j i
    · rw [skewAdjMatrix_apply_of_rev R hD hji] at h
      exact False.elim (h1neg1 h.symm)
    · rw [skewAdjMatrix_apply_of_not_adj R hij hji] at h
      exact False.elim (h10 h.symm)

/-- Equality of skew-adjacency matrices implies equality of oriented graphs. -/
theorem eq_of_skewAdjMatrix_eq (R : Type*) [Ring R] (h10 : (1 : R) ≠ 0) (h1neg1 : (1 : R) ≠ -1)
    {D C : Digraph V} (hD : D.IsOriented) (hC : C.IsOriented)
    (hS : skewAdjMatrix R D = skewAdjMatrix R C) :
    D = C := by
  ext i j
  rw [adj_iff_skewAdjMatrix_eq_one R h10 h1neg1 hD,
    adj_iff_skewAdjMatrix_eq_one R h10 h1neg1 hC, hS]

/-- Reindexing `skewAdjMatrix R D` along a digraph isomorphism `φ : D.Iso C` yields
`skewAdjMatrix R C`. -/
theorem skewAdjMatrix_reindex (R : Type*) [Ring R] {D : Digraph V} {C : Digraph W}
    (φ : D.Iso C) :
    Matrix.reindex φ.toEquiv φ.toEquiv (skewAdjMatrix R D) = skewAdjMatrix R C := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, skewAdjMatrix_apply]
  congr 1
  have h := orientationSign_iso φ (φ.symm i) (φ.symm j)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
  exact h.symm

/-- Conjugating `skewAdjMatrix R D` by a permutation matrix `σ.permMatrix R` yields its
reindexing by `σ.symm`. -/
theorem permMatrix_mul_skewAdjMatrix_mul_transpose [Fintype V] [DecidableEq V]
    (R : Type*) [CommRing R] (D : Digraph V) (σ : Equiv.Perm V) :
    σ.permMatrix R * skewAdjMatrix R D * (σ.permMatrix R)ᵀ =
      Matrix.reindex σ.symm σ.symm (skewAdjMatrix R D) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm]

end SkewMatrix

/-! ### 2. All-Ones Objects and Skew-Walk Matrices -/

section WalkMatrix

variable {V W R : Type*}

/-- The all-ones column vector `e : V → R`. -/
def allOnesVec (V R : Type*) [One R] : V → R := fun _ ↦ 1

/-- Definitional unfolding of `allOnesVec`. -/
lemma allOnesVec_def (V R : Type*) [One R] : allOnesVec V R = fun _ ↦ 1 := by
  rfl

/-- Evaluation of `allOnesVec`. -/
@[simp]
lemma allOnesVec_apply (V R : Type*) [One R] (i : V) : allOnesVec V R i = 1 := by
  rfl

/-- The all-ones matrix `J : Matrix V W R`. -/
def allOnesMat (V W R : Type*) [One R] : Matrix V W R :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMat`. -/
lemma allOnesMat_def (V W R : Type*) [One R] : allOnesMat V W R = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Entrywise evaluation of `allOnesMat`. -/
@[simp]
lemma allOnesMat_apply (V W R : Type*) [One R] (i : V) (j : W) : allOnesMat V W R i j = 1 := by
  rfl

/-- Transposing `allOnesMat V W R` gives `allOnesMat W V R`. -/
@[simp]
lemma allOnesMat_transpose (V W R : Type*) [One R] :
    (allOnesMat V W R)ᵀ = allOnesMat W V R := by
  rfl

/-- Mapping `allOnesMat` along a ring homomorphism preserves all-ones entries. -/
@[simp]
lemma allOnesMat_map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (V W : Type*) :
    (allOnesMat V W R).map φ = allOnesMat V W S := by
  ext i j
  simp

/-- The skew-walk matrix `W(D) = [e, S(D)e, ..., S(D)^{n-1}e]` of a digraph `D` on a finite
vertex type `V`, with rows indexed by `V` and columns indexed by `Fin (Fintype.card V)`. -/
noncomputable def skewWalkMatrix (R : Type*) [Fintype V] [DecidableEq V] [Ring R] (D : Digraph V) :
    Matrix V (Fin (Fintype.card V)) R :=
  Matrix.of fun i (j : Fin (Fintype.card V)) ↦
    ((skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec V R) i

/-- Definitional unfolding of `skewWalkMatrix`. -/
lemma skewWalkMatrix_def (R : Type*) [Fintype V] [DecidableEq V] [Ring R] (D : Digraph V) :
    skewWalkMatrix R D =
      Matrix.of fun i (j : Fin (Fintype.card V)) ↦
        ((skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec V R) i := by
  rfl

/-- Entrywise evaluation of `skewWalkMatrix`. -/
@[simp]
lemma skewWalkMatrix_apply (R : Type*) [Fintype V] [DecidableEq V] [Ring R] (D : Digraph V)
    (i : V) (j : Fin (Fintype.card V)) :
    skewWalkMatrix R D i j = ((skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec V R) i := by
  rfl

/-- Column `j` of `skewWalkMatrix R D` is `(S(D)^j) *ᵥ e`. -/
lemma skewWalkMatrix_col [Fintype V] [DecidableEq V] [Ring R] (D : Digraph V)
    (j : Fin (Fintype.card V)) :
    (fun i ↦ skewWalkMatrix R D i j) = (skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec V R := by
  rfl

/-- The square `n × n` skew-walk matrix `W(D)` of a digraph `D` on `Fin n`. -/
noncomputable def finSkewWalkMatrix (R : Type*) {n : ℕ} [Ring R] (D : Digraph (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦ ((skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec (Fin n) R) i

/-- Definitional unfolding of `finSkewWalkMatrix`. -/
lemma finSkewWalkMatrix_def (R : Type*) {n : ℕ} [Ring R] (D : Digraph (Fin n)) :
    finSkewWalkMatrix R D =
      Matrix.of fun i (j : Fin n) ↦ ((skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec (Fin n) R) i := by
  rfl

/-- Entrywise evaluation of `finSkewWalkMatrix`. -/
@[simp]
lemma finSkewWalkMatrix_apply (R : Type*) {n : ℕ} [Ring R] (D : Digraph (Fin n))
    (i j : Fin n) :
    finSkewWalkMatrix R D i j = ((skewAdjMatrix R D ^ (j : ℕ)) *ᵥ allOnesVec (Fin n) R) i := by
  rfl

/-- `finSkewWalkMatrix` agrees with `skewWalkMatrix` via `finCongr (Fintype.card_fin n)`. -/
lemma finSkewWalkMatrix_eq_reindex (R : Type*) {n : ℕ} [Ring R] (D : Digraph (Fin n)) :
    finSkewWalkMatrix R D =
      (skewWalkMatrix R D).reindex (Equiv.refl (Fin n)) (finCongr (Fintype.card_fin n)) := by
  ext i j
  simp

/-- Mapping `skewWalkMatrix R D` along a ring homomorphism yields `skewWalkMatrix S D`. -/
@[simp]
lemma skewWalkMatrix_map {S : Type*} [Fintype V] [DecidableEq V] [Ring R] [Ring S]
    (φ : R →+* S) (D : Digraph V) :
    (skewWalkMatrix R D).map φ = skewWalkMatrix S D := by
  ext i j
  rw [Matrix.map_apply, skewWalkMatrix_apply, skewWalkMatrix_apply]
  have hpow : (skewAdjMatrix R D ^ (j : ℕ)).map φ = skewAdjMatrix S D ^ (j : ℕ) := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, skewAdjMatrix_map]
  have hvec : (fun k ↦ φ (allOnesVec V R k)) = allOnesVec V S := by
    ext k
    simp
  rw [← hpow, ← hvec]
  simp [Matrix.mulVec, dotProduct]

/-- Mapping `finSkewWalkMatrix R D` along a ring homomorphism yields `finSkewWalkMatrix S D`. -/
@[simp]
lemma finSkewWalkMatrix_map {S : Type*} {n : ℕ} [Ring R] [Ring S]
    (φ : R →+* S) (D : Digraph (Fin n)) :
    (finSkewWalkMatrix R D).map φ = finSkewWalkMatrix S D := by
  ext i j
  rw [Matrix.map_apply, finSkewWalkMatrix_apply, finSkewWalkMatrix_apply]
  have hpow : (skewAdjMatrix R D ^ (j : ℕ)).map φ = skewAdjMatrix S D ^ (j : ℕ) := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, skewAdjMatrix_map]
  have hvec : (fun k ↦ φ (allOnesVec (Fin n) R k)) = allOnesVec (Fin n) S := by
    ext k
    simp
  rw [← hpow, ← hvec]
  simp [Matrix.mulVec, dotProduct]

private lemma reindex_mul [Fintype V] [Fintype W] [Semiring R]
    (e : V ≃ W) (A B : Matrix V V R) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private lemma reindex_one [DecidableEq V] [DecidableEq W] [Zero R] [One R]
    (e : V ≃ W) :
    Matrix.reindex e e (1 : Matrix V V R) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]

private lemma reindex_pow [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Semiring R]
    (e : V ≃ W) (A : Matrix V V R) (k : ℕ) :
    Matrix.reindex e e (A ^ k) = Matrix.reindex e e A ^ k := by
  induction k with
  | zero => simp [reindex_one e]
  | succ k ih => rw [pow_succ, pow_succ, reindex_mul, ih]

private lemma reindex_mulVec [Fintype V] [Fintype W] [Semiring R]
    (e : V ≃ W) (A : Matrix V V R) (v : V → R) :
    (Matrix.reindex e e A) *ᵥ (v ∘ e.symm) = (A *ᵥ v) ∘ e.symm := by
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact e.symm.sum_comp fun k ↦ A (e.symm i) k * v k

/-- Every digraph isomorphism `φ : D.Iso C` preserves `skewWalkMatrix` via row reindexing and
`finCongr` on column indices. -/
theorem skewWalkMatrix_iso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (R : Type*) [Ring R] {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    (skewWalkMatrix R D).submatrix φ.symm (finCongr (Fintype.card_congr φ.toEquiv).symm) =
      skewWalkMatrix R C := by
  ext i j
  simp only [Matrix.submatrix_apply, skewWalkMatrix_apply, finCongr_apply, Fin.val_cast]
  have hS : skewAdjMatrix R C = Matrix.reindex φ.toEquiv φ.toEquiv (skewAdjMatrix R D) :=
    (skewAdjMatrix_reindex R φ).symm
  have hpow : skewAdjMatrix R C ^ (j : ℕ) =
      Matrix.reindex φ.toEquiv φ.toEquiv (skewAdjMatrix R D ^ (j : ℕ)) := by
    rw [hS, reindex_pow]
  have he : allOnesVec W R = allOnesVec V R ∘ φ.toEquiv.symm := rfl
  rw [hpow, he, reindex_mulVec]
  rfl

private lemma neg_matrix_pow [Fintype V] [DecidableEq V] [CommRing R] (A : Matrix V V R) (k : ℕ) :
    (-A) ^ k = ((-1 : R) ^ k) • (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (-A), pow_succ (-1), pow_succ A, ih, Matrix.smul_mul, Matrix.mul_neg, smul_neg,
      ← neg_smul, mul_neg_one]

/-- For an oriented graph `D`, reversing all arcs scales column `j` of `W(D)` by `(-1)^j`. -/
theorem skewWalkMatrix_reverse [Fintype V] [DecidableEq V] (R : Type*) [CommRing R]
    (D : Digraph V) (hD : D.IsOriented) :
    skewWalkMatrix R D.reverse =
      skewWalkMatrix R D * diagonal (fun j : Fin (Fintype.card V) ↦ (-1 : R) ^ (j : ℕ)) := by
  ext i j
  rw [skewWalkMatrix_apply, skewAdjMatrix_reverse_eq_neg R hD, neg_matrix_pow, mul_diagonal,
    skewWalkMatrix_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- For an oriented graph `D` on `Fin n`, reversing all arcs scales column `j` of `W(D)` by
`(-1)^j`. -/
theorem finSkewWalkMatrix_reverse (R : Type*) {n : ℕ} [CommRing R]
    (D : Digraph (Fin n)) (hD : D.IsOriented) :
    finSkewWalkMatrix R D.reverse =
      finSkewWalkMatrix R D * diagonal (fun j : Fin n ↦ (-1 : R) ^ (j : ℕ)) := by
  ext i j
  rw [finSkewWalkMatrix_apply, skewAdjMatrix_reverse_eq_neg R hD, neg_matrix_pow, mul_diagonal,
    finSkewWalkMatrix_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]

end WalkMatrix

/-! ### 3. Controllability, Generalized Skew Spectrum, Mates, DGSS, WDGSS, and `ℱ_n` -/

section SpectralProperties

variable {V W : Type*}

/-- An oriented graph `D` is *controllable* if its skew-walk matrix `W(D)` has full rank
`Fintype.card V` over `ℝ` (equivalently nonsingular when indexed as a square matrix). -/
def IsControllable [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  (skewWalkMatrix ℝ D).rank = Fintype.card V

/-- Definitional unfolding of `IsControllable`. -/
lemma isControllable_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsControllable D = ((skewWalkMatrix ℝ D).rank = Fintype.card V) := by
  rfl

/-- Helper equating rank over a field `K` to non-vanishing determinant after choosing an
identification `e : V ≃ Fin (Fintype.card V)`. -/
lemma rank_skewWalkMatrix_eq_card_iff_det_ne_zero {K : Type*} [Field K]
    [Fintype V] [DecidableEq V] (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) :
    (skewWalkMatrix K D).rank = Fintype.card V ↔
      ((skewWalkMatrix K D).submatrix e.symm id).det ≠ 0 := by
  set M : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) K :=
    (skewWalkMatrix K D).submatrix e.symm id
  have hr : M.rank = (skewWalkMatrix K D).rank := by
    change (Matrix.reindex e (Equiv.refl _) (skewWalkMatrix K D)).rank = _
    rw [Matrix.rank_reindex]
  refine ⟨fun h ↦ ?_, fun h ↦ hr.symm.trans (by simpa using Matrix.rank_of_det_ne_zero h)⟩
  have hsurj : M.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (hr.trans (by simpa using h))
  choose cols hcols using fun j ↦ hsurj (Pi.single j 1)
  have hMN : M * Matrix.of (fun i j ↦ cols j i) = 1 := by
    ext i j
    have hij := congrFun (hcols j) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply,
      eq_comm] using hij
  intro hdet
  have h1 := congrArg Matrix.det hMN
  rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- Controllability is equivalent to full rank of `skewWalkMatrix ℚ D` over `ℚ`. -/
theorem isControllable_iff_rank_rat [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsControllable D ↔ (skewWalkMatrix ℚ D).rank = Fintype.card V := by
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  rw [isControllable_def, rank_skewWalkMatrix_eq_card_iff_det_ne_zero D e,
    rank_skewWalkMatrix_eq_card_iff_det_ne_zero D e]
  have hdet : ((skewWalkMatrix ℝ D).submatrix e.symm id).det =
      (((skewWalkMatrix ℚ D).submatrix e.symm id).det : ℝ) := by
    rw [← skewWalkMatrix_map (algebraMap ℚ ℝ), Matrix.submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdet, Rat.cast_ne_zero]

/-- On `Fin n`, `(finSkewWalkMatrix R D).det` agrees with `skewWalkMatrix R D` reindexed via
`finCongr (Fintype.card_fin n)`. -/
lemma finSkewWalkMatrix_det_eq_submatrix (R : Type*) {n : ℕ} [CommRing R]
    (D : Digraph (Fin n)) :
    (finSkewWalkMatrix R D).det =
      ((skewWalkMatrix R D).submatrix (finCongr (Fintype.card_fin n)) id).det := by
  have heq : (skewWalkMatrix R D).submatrix (finCongr (Fintype.card_fin n)) id =
      Matrix.reindex (finCongr (Fintype.card_fin n)).symm (finCongr (Fintype.card_fin n)).symm
        (finSkewWalkMatrix R D) := by
    ext i j
    simp [finSkewWalkMatrix_apply, skewWalkMatrix_apply]
  rw [heq, Matrix.det_reindex_self]

/-- On `Fin n`, controllability is equivalent to `(finSkewWalkMatrix ℝ D).det ≠ 0`. -/
theorem isControllable_fin_iff_det_real_ne_zero {n : ℕ} (D : Digraph (Fin n)) :
    IsControllable D ↔ (finSkewWalkMatrix ℝ D).det ≠ 0 := by
  rw [isControllable_def,
    rank_skewWalkMatrix_eq_card_iff_det_ne_zero D (finCongr (Fintype.card_fin n)).symm,
    Equiv.symm_symm, ← finSkewWalkMatrix_det_eq_submatrix]

/-- On `Fin n`, controllability is equivalent to `(finSkewWalkMatrix ℚ D).det ≠ 0`. -/
theorem isControllable_fin_iff_det_rat_ne_zero {n : ℕ} (D : Digraph (Fin n)) :
    IsControllable D ↔ (finSkewWalkMatrix ℚ D).det ≠ 0 := by
  rw [isControllable_fin_iff_det_real_ne_zero]
  have hdet : (finSkewWalkMatrix ℝ D).det = ((finSkewWalkMatrix ℚ D).det : ℝ) := by
    rw [← finSkewWalkMatrix_map (algebraMap ℚ ℝ), ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdet, Rat.cast_ne_zero]

/-- On `Fin n`, controllability is equivalent to `(finSkewWalkMatrix ℤ D).det ≠ 0`. -/
theorem isControllable_fin_iff_det_int_ne_zero {n : ℕ} (D : Digraph (Fin n)) :
    IsControllable D ↔ (finSkewWalkMatrix ℤ D).det ≠ 0 := by
  rw [isControllable_fin_iff_det_rat_ne_zero]
  have hdet : (finSkewWalkMatrix ℚ D).det = (((finSkewWalkMatrix ℤ D).det : ℤ) : ℚ) := by
    rw [← finSkewWalkMatrix_map (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdet, Int.cast_ne_zero]

/-- Controllability is invariant under digraph isomorphism. -/
theorem Iso.isControllable_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    IsControllable D ↔ IsControllable C := by
  have hrank : (skewWalkMatrix ℝ C).rank = (skewWalkMatrix ℝ D).rank := by
    rw [← skewWalkMatrix_iso ℝ φ]
    exact Matrix.rank_reindex φ.toEquiv (finCongr (Fintype.card_congr φ.toEquiv))
      (skewWalkMatrix ℝ D)
  rw [isControllable_def, isControllable_def, hrank, ← Fintype.card_congr φ.toEquiv]

/-- For an oriented graph `D`, `D.reverse` is controllable iff `D` is controllable. -/
theorem isControllable_reverse_iff [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) :
    IsControllable D.reverse ↔ IsControllable D := by
  rw [isControllable_def, isControllable_def, skewWalkMatrix_reverse ℝ D hD]
  have hunit : IsUnit (diagonal (fun j : Fin (Fintype.card V) ↦ (-1 : ℝ) ^ (j : ℕ))).det := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by simp) |>.isUnit
  exact Iff.of_eq (congrArg (· = Fintype.card V)
    (Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit))

/-- Two oriented graphs `D` and `C` share the same *generalized skew spectrum* if `S(D)` and
`S(C)` have the same characteristic polynomial (eigenvalue multiset) and `J - S(D)` and
`J - S(C)` have the same characteristic polynomial. -/
def AreGeneralizedSkewCospectral [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) (C : Digraph W) : Prop :=
  (skewAdjMatrix ℝ D).charpoly = (skewAdjMatrix ℝ C).charpoly ∧
    (allOnesMat V V ℝ - skewAdjMatrix ℝ D).charpoly =
      (allOnesMat W W ℝ - skewAdjMatrix ℝ C).charpoly

/-- Definitional unfolding of `AreGeneralizedSkewCospectral`. -/
lemma areGeneralizedSkewCospectral_def [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) (C : Digraph W) :
    AreGeneralizedSkewCospectral D C =
      ((skewAdjMatrix ℝ D).charpoly = (skewAdjMatrix ℝ C).charpoly ∧
        (allOnesMat V V ℝ - skewAdjMatrix ℝ D).charpoly =
          (allOnesMat W W ℝ - skewAdjMatrix ℝ C).charpoly) := by
  rfl

/-- Characterization of `AreGeneralizedSkewCospectral`. -/
@[simp]
lemma areGeneralizedSkewCospectral_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) (C : Digraph W) :
    AreGeneralizedSkewCospectral D C ↔
      (skewAdjMatrix ℝ D).charpoly = (skewAdjMatrix ℝ C).charpoly ∧
        (allOnesMat V V ℝ - skewAdjMatrix ℝ D).charpoly =
          (allOnesMat W W ℝ - skewAdjMatrix ℝ C).charpoly :=
  Iff.rfl

/-- Sharing the generalized skew spectrum forces the vertex cardinalities to agree. -/
lemma AreGeneralizedSkewCospectral.card_eq [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {D : Digraph V} {C : Digraph W}
    (h : AreGeneralizedSkewCospectral D C) :
    Fintype.card V = Fintype.card W := by
  have h1 := congrArg Polynomial.natDegree h.1
  rwa [Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim] at h1

/-- Reflexivity of `AreGeneralizedSkewCospectral`. -/
lemma areGeneralizedSkewCospectral_refl [Fintype V] [DecidableEq V] (D : Digraph V) :
    AreGeneralizedSkewCospectral D D :=
  ⟨rfl, rfl⟩

/-- Symmetry of `AreGeneralizedSkewCospectral`. -/
lemma AreGeneralizedSkewCospectral.symm [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {C : Digraph W} (h : AreGeneralizedSkewCospectral D C) :
    AreGeneralizedSkewCospectral C D :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `AreGeneralizedSkewCospectral`. -/
lemma AreGeneralizedSkewCospectral.trans {U : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    {D : Digraph V} {C : Digraph W} {B : Digraph U}
    (h1 : AreGeneralizedSkewCospectral D C) (h2 : AreGeneralizedSkewCospectral C B) :
    AreGeneralizedSkewCospectral D B :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private lemma charpoly_skewAdjMatrix_map_eq {U R S : Type*} [Fintype U] [DecidableEq U]
    [CommRing R] [CommRing S] (φ : R →+* S) (E : Digraph U) :
    (skewAdjMatrix S E).charpoly = (skewAdjMatrix R E).charpoly.map φ := by
  rw [← skewAdjMatrix_map φ, Matrix.charpoly_map]

private lemma charpoly_allOnes_sub_skewAdjMatrix_map_eq {U R S : Type*} [Fintype U] [DecidableEq U]
    [CommRing R] [CommRing S] (φ : R →+* S) (E : Digraph U) :
    (allOnesMat U U S - skewAdjMatrix S E).charpoly =
      (allOnesMat U U R - skewAdjMatrix R E).charpoly.map φ := by
  have hmap : allOnesMat U U S - skewAdjMatrix S E =
      (allOnesMat U U R - skewAdjMatrix R E).map φ := by
    ext i j
    simp
  rw [hmap, Matrix.charpoly_map]

/-- Characterization of `AreGeneralizedSkewCospectral` over `ℚ`. -/
theorem areGeneralizedSkewCospectral_iff_rat [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (D : Digraph V) (C : Digraph W) :
    AreGeneralizedSkewCospectral D C ↔
      (skewAdjMatrix ℚ D).charpoly = (skewAdjMatrix ℚ C).charpoly ∧
        (allOnesMat V V ℚ - skewAdjMatrix ℚ D).charpoly =
          (allOnesMat W W ℚ - skewAdjMatrix ℚ C).charpoly := by
  rw [areGeneralizedSkewCospectral_iff,
    charpoly_skewAdjMatrix_map_eq (algebraMap ℚ ℝ) D,
    charpoly_skewAdjMatrix_map_eq (algebraMap ℚ ℝ) C,
    charpoly_allOnes_sub_skewAdjMatrix_map_eq (algebraMap ℚ ℝ) D,
    charpoly_allOnes_sub_skewAdjMatrix_map_eq (algebraMap ℚ ℝ) C]
  exact and_congr (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective).eq_iff
    (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective).eq_iff

/-- Characterization of `AreGeneralizedSkewCospectral` via multisets of complex eigenvalues
(roots of characteristic polynomials over `ℂ`). -/
theorem areGeneralizedSkewCospectral_iff_complex_roots [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (D : Digraph V) (C : Digraph W) :
    AreGeneralizedSkewCospectral D C ↔
      (skewAdjMatrix ℂ D).charpoly.roots = (skewAdjMatrix ℂ C).charpoly.roots ∧
        (allOnesMat V V ℂ - skewAdjMatrix ℂ D).charpoly.roots =
          (allOnesMat W W ℂ - skewAdjMatrix ℂ C).charpoly.roots := by
  have hmonic_eq {p q : ℝ[X]} (hp : p.Monic) (hq : q.Monic) :
      (p.map (algebraMap ℝ ℂ)).roots = (q.map (algebraMap ℝ ℂ)).roots ↔ p = q := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hpS := IsAlgClosed.splits (p.map (algebraMap ℝ ℂ))
    have hqS := IsAlgClosed.splits (q.map (algebraMap ℝ ℂ))
    have hpC : (p.map (algebraMap ℝ ℂ)).Monic := hp.map _
    have hqC : (q.map (algebraMap ℝ ℂ)).Monic := hq.map _
    have hmap_eq : p.map (algebraMap ℝ ℂ) = q.map (algebraMap ℝ ℂ) := by
      rw [hpS.eq_prod_roots, hqS.eq_prod_roots, hpC.leadingCoeff, hqC.leadingCoeff, h]
    exact Polynomial.map_injective _ (algebraMap ℝ ℂ).injective hmap_eq
  rw [areGeneralizedSkewCospectral_iff,
    charpoly_skewAdjMatrix_map_eq (algebraMap ℝ ℂ) D,
    charpoly_skewAdjMatrix_map_eq (algebraMap ℝ ℂ) C,
    charpoly_allOnes_sub_skewAdjMatrix_map_eq (algebraMap ℝ ℂ) D,
    charpoly_allOnes_sub_skewAdjMatrix_map_eq (algebraMap ℝ ℂ) C]
  exact and_congr (hmonic_eq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)).symm
    (hmonic_eq (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)).symm

/-- Isomorphic digraphs share the same generalized skew spectrum. -/
theorem Iso.areGeneralizedSkewCospectral [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    AreGeneralizedSkewCospectral D C := by
  refine ⟨?_, ?_⟩
  · rw [← skewAdjMatrix_reindex ℝ φ, Matrix.charpoly_reindex]
  · have hJ : Matrix.reindex φ.toEquiv φ.toEquiv (allOnesMat V V ℝ - skewAdjMatrix ℝ D) =
        allOnesMat W W ℝ - skewAdjMatrix ℝ C := by
      rw [← skewAdjMatrix_reindex ℝ φ]
      ext i j
      simp
    rw [← hJ, Matrix.charpoly_reindex]

/-- Every digraph `D` and its transpose `D.reverse` share the same generalized skew spectrum. -/
theorem areGeneralizedSkewCospectral_reverse [Fintype V] [DecidableEq V] (D : Digraph V) :
    AreGeneralizedSkewCospectral D D.reverse := by
  refine ⟨?_, ?_⟩
  · rw [skewAdjMatrix_reverse, Matrix.charpoly_transpose]
  · have htr : allOnesMat V V ℝ - skewAdjMatrix ℝ D.reverse =
        (allOnesMat V V ℝ - skewAdjMatrix ℝ D)ᵀ := by
      ext i j
      simp
    rw [htr, Matrix.charpoly_transpose]

/-- Congruence of `AreGeneralizedSkewCospectral` under digraph isomorphisms. -/
theorem areGeneralizedSkewCospectral_congr {U Z : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    {D : Digraph V} {D' : Digraph U} {C : Digraph W} {C' : Digraph Z}
    (φ : D.Iso D') (ψ : C.Iso C') :
    AreGeneralizedSkewCospectral D C ↔ AreGeneralizedSkewCospectral D' C' :=
  ⟨fun h ↦ ((Iso.areGeneralizedSkewCospectral φ).symm.trans h).trans
      (Iso.areGeneralizedSkewCospectral ψ),
   fun h ↦ ((Iso.areGeneralizedSkewCospectral φ).trans h).trans
      (Iso.areGeneralizedSkewCospectral ψ).symm⟩

/-- An oriented graph `C` is a *generalized cospectral mate* of `D` if `C` is oriented, shares
the generalized skew spectrum with `D`, and is not isomorphic to `D`. -/
def IsGeneralizedSkewCospectralMate [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) (C : Digraph W) : Prop :=
  C.IsOriented ∧ AreGeneralizedSkewCospectral D C ∧ ¬ Nonempty (D.Iso C)

/-- Definitional unfolding of `IsGeneralizedSkewCospectralMate`. -/
lemma isGeneralizedSkewCospectralMate_def [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (D : Digraph V) (C : Digraph W) :
    IsGeneralizedSkewCospectralMate D C =
      (C.IsOriented ∧ AreGeneralizedSkewCospectral D C ∧ ¬ Nonempty (D.Iso C)) := by
  rfl

/-- Characterization of `IsGeneralizedSkewCospectralMate`. -/
@[simp]
lemma isGeneralizedSkewCospectralMate_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (D : Digraph V) (C : Digraph W) :
    IsGeneralizedSkewCospectralMate D C ↔
      C.IsOriented ∧ AreGeneralizedSkewCospectral D C ∧ ¬ Nonempty (D.Iso C) :=
  Iff.rfl

/-- Isomorphism invariance of `IsGeneralizedSkewCospectralMate`. -/
theorem isGeneralizedSkewCospectralMate_congr {U Z : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    {D : Digraph V} {D' : Digraph U} {C : Digraph W} {C' : Digraph Z}
    (φ : D.Iso D') (ψ : C.Iso C') :
    IsGeneralizedSkewCospectralMate D C ↔ IsGeneralizedSkewCospectralMate D' C' := by
  simp only [isGeneralizedSkewCospectralMate_iff, ψ.isOriented_iff,
    areGeneralizedSkewCospectral_congr φ ψ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_congr ?_
  exact ⟨fun ⟨e⟩ ↦ ⟨(φ.symm.trans e).trans ψ⟩, fun ⟨e⟩ ↦ ⟨(φ.trans e).trans ψ.symm⟩⟩

/-- An oriented graph `D` is *self-transpose* if `D` is isomorphic to its converse `D.reverse`. -/
def IsSelfTranspose (D : Digraph V) : Prop :=
  Nonempty (D.Iso D.reverse)

/-- Definitional unfolding of `IsSelfTranspose`. -/
lemma isSelfTranspose_def (D : Digraph V) :
    IsSelfTranspose D = Nonempty (D.Iso D.reverse) := by
  rfl

/-- Characterization of `IsSelfTranspose`. -/
@[simp]
lemma isSelfTranspose_iff (D : Digraph V) : IsSelfTranspose D ↔ Nonempty (D.Iso D.reverse) :=
  Iff.rfl

/-- A digraph isomorphism transfers `IsSelfTranspose`. -/
theorem Iso.isSelfTranspose_iff {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    IsSelfTranspose D ↔ IsSelfTranspose C := by
  let φrev : D.reverse.Iso C.reverse := ⟨φ.toEquiv, fun {_ _} ↦ φ.map_rel_iff⟩
  exact ⟨fun ⟨ψ⟩ ↦ ⟨(φ.symm.trans ψ).trans φrev⟩, fun ⟨ψ⟩ ↦ ⟨(φ.trans ψ).trans φrev.symm⟩⟩

/-- An oriented graph `D` is *determined by the generalized skew spectrum* (DGSS) if it admits
no generalized cospectral mates. -/
def IsDGSS [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ∀ C : Digraph V, ¬ IsGeneralizedSkewCospectralMate D C

/-- Definitional unfolding of `IsDGSS`. -/
lemma isDGSS_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsDGSS D = ∀ C : Digraph V, ¬ IsGeneralizedSkewCospectralMate D C := by
  rfl

/-- An oriented graph `D` is *weakly determined by the generalized skew spectrum* (WDGSS) if it
is not self-transpose and every generalized cospectral mate of `D` is isomorphic to `D.reverse`.
-/
def IsWDGSS [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ¬ IsSelfTranspose D ∧
    ∀ C : Digraph V, IsGeneralizedSkewCospectralMate D C → Nonempty (C.Iso D.reverse)

/-- Definitional unfolding of `IsWDGSS`. -/
lemma isWDGSS_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsWDGSS D = (¬ IsSelfTranspose D ∧
      ∀ C : Digraph V, IsGeneralizedSkewCospectralMate D C → Nonempty (C.Iso D.reverse)) := by
  rfl

/-- Any oriented mate `C` on an arbitrary vertex type `W` pulls back along an equivalence to an
isomorphic mate on `V` when `C` shares the generalized skew spectrum with `D`. -/
lemma exists_iso_mate_on_same_type [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {C : Digraph W} (hC : IsGeneralizedSkewCospectralMate D C) :
    ∃ C' : Digraph V, Nonempty (C.Iso C') ∧ IsGeneralizedSkewCospectralMate D C' := by
  have hcard : Fintype.card W = Fintype.card V := hC.2.1.card_eq.symm
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  let C' : Digraph V := ⟨fun u v ↦ C.Adj (e.symm u) (e.symm v)⟩
  let ψ : C.Iso C' := ⟨e, fun {a b} ↦ by simp [C', e.symm_apply_apply]⟩
  refine ⟨C', ⟨ψ⟩, ?_⟩
  exact (isGeneralizedSkewCospectralMate_congr (RelIso.refl D.Adj) ψ).mp hC

/-- `IsDGSS D` rules out generalized cospectral mates on arbitrary finite vertex types `W` in any
universe. -/
theorem IsDGSS.not_mate [Fintype V] [DecidableEq V] {D : Digraph V} (hD : IsDGSS D)
    {W : Type*} [Fintype W] [DecidableEq W] (C : Digraph W) :
    ¬ IsGeneralizedSkewCospectralMate D C := by
  intro hC
  obtain ⟨C', _, hC'⟩ := exists_iso_mate_on_same_type hC
  exact hD C' hC'

/-- `IsDGSS D` is equivalent to having no mates on `Fin (Fintype.card V)`. -/
theorem isDGSS_iff_forall_fin [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsDGSS D ↔ ∀ C : Digraph (Fin (Fintype.card V)), ¬ IsGeneralizedSkewCospectralMate D C := by
  refine ⟨fun h C ↦ h.not_mate C, fun h C hC ↦ ?_⟩
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let C' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ C.Adj (e.symm i) (e.symm j)⟩
  let ψ : C.Iso C' := ⟨e, fun {a b} ↦ by simp [C', e.symm_apply_apply]⟩
  exact h C' ((isGeneralizedSkewCospectralMate_congr (RelIso.refl D.Adj) ψ).mp hC)

/-- `IsWDGSS D` characterizes generalized cospectral mates up to isomorphism across arbitrary
finite vertex types `W` in any universe. -/
theorem IsWDGSS.iso_reverse_of_mate [Fintype V] [DecidableEq V] {D : Digraph V} (hD : IsWDGSS D)
    {W : Type*} [Fintype W] [DecidableEq W] (C : Digraph W)
    (hC : IsGeneralizedSkewCospectralMate D C) :
    Nonempty (C.Iso D.reverse) := by
  obtain ⟨C', ⟨ψ⟩, hC'⟩ := exists_iso_mate_on_same_type hC
  obtain ⟨ρ⟩ := hD.2 C' hC'
  exact ⟨ψ.trans ρ⟩

/-- `IsWDGSS D` is equivalent to `¬ IsSelfTranspose D` plus classifying mates on
`Fin (Fintype.card V)`. -/
theorem isWDGSS_iff_forall_fin [Fintype V] [DecidableEq V] (D : Digraph V) :
    IsWDGSS D ↔
      ¬ IsSelfTranspose D ∧
        ∀ C : Digraph (Fin (Fintype.card V)),
          IsGeneralizedSkewCospectralMate D C → Nonempty (C.Iso D.reverse) := by
  refine ⟨fun ⟨hnot, h⟩ ↦ ⟨hnot, fun C hC ↦ IsWDGSS.iso_reverse_of_mate ⟨hnot, h⟩ C hC⟩,
    fun ⟨hnot, h⟩ ↦ ⟨hnot, fun C hC ↦ ?_⟩⟩
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let C' : Digraph (Fin (Fintype.card V)) := ⟨fun i j ↦ C.Adj (e.symm i) (e.symm j)⟩
  let ψ : C.Iso C' := ⟨e, fun {a b} ↦ by simp [C', e.symm_apply_apply]⟩
  obtain ⟨ρ⟩ := h C' ((isGeneralizedSkewCospectralMate_congr (RelIso.refl D.Adj) ψ).mp hC)
  exact ⟨ψ.trans ρ⟩

/-- If an oriented graph `D` is not self-transpose, then `D.reverse` is a generalized cospectral
mate of `D` (in particular, `D` is not DGSS). -/
theorem isGeneralizedSkewCospectralMate_reverse [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) (hnot : ¬ IsSelfTranspose D) :
    IsGeneralizedSkewCospectralMate D D.reverse :=
  ⟨Digraph.isOriented_reverse_iff.mpr hD, areGeneralizedSkewCospectral_reverse D, hnot⟩

/-- The family `ℱ_n` of oriented graphs `D` of order `n = Fintype.card V` for which
`2^{-⌊n/2⌋} det W(D)` (under any vertex ordering `e : V ≃ Fin n`) is an odd square-free integer.
-/
def InFamilyF [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  D.IsOriented ∧ ∃ (e : V ≃ Fin (Fintype.card V)) (b : ℤ),
    ((skewWalkMatrix ℤ D).submatrix e.symm id).det = (2 : ℤ) ^ (Fintype.card V / 2) * b ∧
      Odd b ∧ Squarefree b

/-- Definitional unfolding of `InFamilyF`. -/
lemma inFamilyF_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    InFamilyF D = (D.IsOriented ∧ ∃ (e : V ≃ Fin (Fintype.card V)) (b : ℤ),
      ((skewWalkMatrix ℤ D).submatrix e.symm id).det = (2 : ℤ) ^ (Fintype.card V / 2) * b ∧
        Odd b ∧ Squarefree b) := by
  rfl

/-- Changing vertex ordering multiplies the skew-walk determinant by `±1`. -/
lemma det_skewWalkMatrix_submatrix_eq_sign_mul [Fintype V] [DecidableEq V]
    (D : Digraph V) (e₁ e₂ : V ≃ Fin (Fintype.card V)) :
    ((skewWalkMatrix ℤ D).submatrix e₁.symm id).det =
      ((Equiv.Perm.sign (e₁.symm.trans e₂) : ℤˣ) : ℤ) *
        ((skewWalkMatrix ℤ D).submatrix e₂.symm id).det := by
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e₁.symm.trans e₂
  have hsub : (skewWalkMatrix ℤ D).submatrix e₁.symm id =
      ((skewWalkMatrix ℤ D).submatrix e₂.symm id).submatrix σ id := by
    ext i j
    simp [σ]
  simpa [σ] using congrArg Matrix.det hsub |>.trans
    (Matrix.det_permute σ ((skewWalkMatrix ℤ D).submatrix e₂.symm id))

/-- Independence of `InFamilyF` on the vertex ordering `e : V ≃ Fin (Fintype.card V)`. -/
theorem inFamilyF_iff_of_equiv [Fintype V] [DecidableEq V] (D : Digraph V)
    (e : V ≃ Fin (Fintype.card V)) :
    InFamilyF D ↔
      D.IsOriented ∧ ∃ b : ℤ,
        ((skewWalkMatrix ℤ D).submatrix e.symm id).det = (2 : ℤ) ^ (Fintype.card V / 2) * b ∧
          Odd b ∧ Squarefree b := by
  refine ⟨fun ⟨hD, e', b', hdet, hodd, hsq⟩ ↦ ?_,
    fun ⟨hD, b, hdet, hodd, hsq⟩ ↦ ⟨hD, e, b, hdet, hodd, hsq⟩⟩
  let u : ℤˣ := Equiv.Perm.sign (e.symm.trans e')
  let s : ℤ := (u : ℤ)
  have hs : s = 1 ∨ s = -1 :=
    (Int.units_eq_one_or u).imp (congrArg Units.val) (congrArg Units.val)
  refine ⟨hD, s * b', ?_, ?_, ?_⟩
  · rw [det_skewWalkMatrix_submatrix_eq_sign_mul D e e', hdet]
    change s * ((2 : ℤ) ^ (Fintype.card V / 2) * b') = _
    ring
  · rcases hs with hs1 | hs1 <;> simp [hs1, hodd]
  · rcases hs with hs1 | hs1
    · simpa [hs1] using hsq
    · simpa [hs1] using hsq.neg

/-- On `Fin n`, `InFamilyF D` states directly that `D.IsOriented` and
`det W(D) = 2^{n/2} * b` for an odd square-free integer `b`. -/
theorem inFamilyF_fin_iff {n : ℕ} (D : Digraph (Fin n)) :
    InFamilyF D ↔
      D.IsOriented ∧ ∃ b : ℤ,
        (finSkewWalkMatrix ℤ D).det = (2 : ℤ) ^ (n / 2) * b ∧ Odd b ∧ Squarefree b := by
  rw [inFamilyF_iff_of_equiv D (finCongr (Fintype.card_fin n)).symm, Equiv.symm_symm,
    ← finSkewWalkMatrix_det_eq_submatrix, Fintype.card_fin]

/-- Every graph in `InFamilyF` is oriented. -/
lemma InFamilyF.isOriented [Fintype V] [DecidableEq V] {D : Digraph V} (hD : InFamilyF D) :
    D.IsOriented :=
  hD.1

/-- Every graph in `InFamilyF` is controllable (`0` is not square-free). -/
theorem InFamilyF.isControllable [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : InFamilyF D) :
    IsControllable D := by
  rcases hD with ⟨_, e, b, hdet, _, hsq⟩
  have hb0 : b ≠ 0 := hsq.ne_zero
  rw [isControllable_iff_rank_rat, rank_skewWalkMatrix_eq_card_iff_det_ne_zero D e]
  have hq : ((skewWalkMatrix ℚ D).submatrix e.symm id).det =
      (((skewWalkMatrix ℤ D).submatrix e.symm id).det : ℚ) := by
    rw [← skewWalkMatrix_map (Int.castRingHom ℚ), Matrix.submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hq, Int.cast_ne_zero, hdet]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hb0

/-- Digraph isomorphism preserves `InFamilyF`. -/
theorem Iso.inFamilyF_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D : Digraph V} {C : Digraph W} (φ : D.Iso C) :
    InFamilyF D ↔ InFamilyF C := by
  obtain ⟨eD⟩ := Fintype.truncEquivFin V
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let eC : W ≃ Fin (Fintype.card W) :=
    φ.toEquiv.symm.trans (eD.trans (finCongr hcard))
  rw [inFamilyF_iff_of_equiv D eD, inFamilyF_iff_of_equiv C eC, φ.isOriented_iff]
  have hsub : (skewWalkMatrix ℤ C).submatrix eC.symm id =
      Matrix.reindex (finCongr hcard) (finCongr hcard)
        ((skewWalkMatrix ℤ D).submatrix eD.symm id) := by
    rw [← skewWalkMatrix_iso ℤ φ]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, id_eq, eC, Equiv.symm_trans_apply,
      Equiv.symm_symm, finCongr_symm]
    exact congrArg (fun v ↦ skewWalkMatrix ℤ D v ((finCongr hcard.symm) j))
      (φ.symm_apply_apply _)
  have hdet : ((skewWalkMatrix ℤ C).submatrix eC.symm id).det =
      ((skewWalkMatrix ℤ D).submatrix eD.symm id).det := by
    rw [hsub, Matrix.det_reindex_self]
  have heq : Fintype.card V / 2 = Fintype.card W / 2 := congrArg (· / 2) hcard
  rw [hdet, heq]

private lemma inFamilyF_reverse_of_inFamilyF [Fintype V] [DecidableEq V] {D : Digraph V}
    (h : InFamilyF D) :
    InFamilyF D.reverse := by
  have hD : D.IsOriented := h.1
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  rcases (inFamilyF_iff_of_equiv D e).mp h with ⟨_, b, hdet, hodd, hsq⟩
  rw [inFamilyF_iff_of_equiv D.reverse e]
  refine ⟨Digraph.isOriented_reverse_iff.mpr hD, ?_⟩
  rw [skewWalkMatrix_reverse ℤ D hD]
  have hm : (skewWalkMatrix ℤ D *
      diagonal (fun j : Fin (Fintype.card V) ↦ (-1 : ℤ) ^ (j : ℕ))).submatrix e.symm id =
      (skewWalkMatrix ℤ D).submatrix e.symm id *
        diagonal (fun j : Fin (Fintype.card V) ↦ (-1 : ℤ) ^ (j : ℕ)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hm, Matrix.det_mul, Matrix.det_diagonal, hdet]
  let s : ℤ := ∏ j : Fin (Fintype.card V), (-1 : ℤ) ^ (j : ℕ)
  have hs : s = 1 ∨ s = -1 := by
    have hp : s ^ 2 = 1 := by
      dsimp [s]
      rw [sq, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by rw [← mul_pow]; norm_num
    exact sq_eq_one_iff.mp hp
  refine ⟨s * b, by ring, ?_, ?_⟩
  · rcases hs with hs1 | hs1 <;> simp [hs1, hodd]
  · rcases hs with hs1 | hs1
    · simpa [hs1] using hsq
    · simpa [hs1] using hsq.neg

/-- Reversing all arcs preserves membership in `InFamilyF`. -/
theorem inFamilyF_reverse_iff [Fintype V] [DecidableEq V] (D : Digraph V) :
    InFamilyF D.reverse ↔ InFamilyF D :=
  ⟨fun h ↦ by simpa [Digraph.reverse_reverse] using inFamilyF_reverse_of_inFamilyF h,
    inFamilyF_reverse_of_inFamilyF⟩

end SpectralProperties

/-! ### 4. The Rational Orthogonal Set `Γ(D)`, Integrality, and Matrix Level -/

section GammaAndLevel

variable {V W U : Type*}

/-- The set `Γ(D)` of rational orthogonal matrices `Q ∈ O_n(ℚ)` satisfying `Q e = e` such that
`Qᵀ S(D) Q = S(C)` for some oriented graph `C` on `V`. -/
def gammaSet [Fintype V] [DecidableEq V] (D : Digraph V) : Set (Matrix V V ℚ) :=
  {Q | Q ∈ Matrix.orthogonalGroup V ℚ ∧ Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ ∧
    ∃ C : Digraph V, C.IsOriented ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C}

/-- Membership characterization for `gammaSet`. -/
@[simp]
lemma mem_gammaSet_iff [Fintype V] [DecidableEq V] {D : Digraph V} {Q : Matrix V V ℚ} :
    Q ∈ gammaSet D ↔
      Q ∈ Matrix.orthogonalGroup V ℚ ∧ Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ ∧
        ∃ C : Digraph V, C.IsOriented ∧ Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C :=
  Iff.rfl

/-- Any `Q ∈ gammaSet D` lies in `Matrix.orthogonalGroup V ℚ`. -/
lemma mem_orthogonalGroup_of_mem_gammaSet [Fintype V] [DecidableEq V] {D : Digraph V}
    {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    Q ∈ Matrix.orthogonalGroup V ℚ :=
  hQ.1

/-- Any `Q ∈ gammaSet D` satisfies `Qᵀ * Q = 1`. -/
lemma transpose_mul_of_mem_gammaSet [Fintype V] [DecidableEq V] {D : Digraph V}
    {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hQ.1

/-- Any `Q ∈ gammaSet D` satisfies `Q * Qᵀ = 1`. -/
lemma mul_transpose_of_mem_gammaSet [Fintype V] [DecidableEq V] {D : Digraph V}
    {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hQ.1

/-- Any `Q ∈ gammaSet D` preserves the all-ones vector `e`. -/
lemma mulVec_allOnes_of_mem_gammaSet [Fintype V] [DecidableEq V] {D : Digraph V}
    {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ :=
  hQ.2.1

/-- Any `Q ∈ Matrix.orthogonalGroup V ℚ` fixing `e` also satisfies `Qᵀ *ᵥ e = e`. -/
lemma transpose_mulVec_allOnes_of_mem_orthogonalGroup [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℚ} (hQ : Q ∈ Matrix.orthogonalGroup V ℚ)
    (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    Qᵀ *ᵥ allOnesVec V ℚ = allOnesVec V ℚ := by
  calc
    Qᵀ *ᵥ allOnesVec V ℚ = Qᵀ *ᵥ (Q *ᵥ allOnesVec V ℚ) := by rw [he]
    _ = (Qᵀ * Q) *ᵥ allOnesVec V ℚ := by rw [Matrix.mulVec_mulVec]
    _ = (1 : Matrix V V ℚ) *ᵥ allOnesVec V ℚ := by
      rw [(Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hQ]
    _ = allOnesVec V ℚ := Matrix.one_mulVec _

/-- Every permutation matrix fixes the all-ones vector. -/
lemma permMatrix_mulVec_allOnes [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    σ.permMatrix ℚ *ᵥ allOnesVec V ℚ = allOnesVec V ℚ := by
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- Right-multiplying `Q ∈ gammaSet D` by a permutation matrix preserves `gammaSet D`. -/
theorem mul_permMatrix_mem_gammaSet [Fintype V] [DecidableEq V] {D : Digraph V}
    {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) (σ : Equiv.Perm V) :
    Q * σ.permMatrix ℚ ∈ gammaSet D := by
  rcases hQ with ⟨hO, he, C, hC, hS⟩
  let P := σ.permMatrix ℚ
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.orthogonalGroup V ℚ |>.mul_mem hO (Matrix.permMatrix_mem_orthogonalGroup ℚ σ)
  · rw [← Matrix.mulVec_mulVec, permMatrix_mulVec_allOnes σ, he]
  · let C' : Digraph V := ⟨fun i j ↦ C.Adj (σ.symm i) (σ.symm j)⟩
    let ψ : C'.Iso C := ⟨σ.symm, fun {_ _} ↦ Iff.rfl⟩
    refine ⟨C', ψ.isOriented_iff.mpr hC, ?_⟩
    have hconj : (Q * P)ᵀ * skewAdjMatrix ℚ D * (Q * P) =
        Pᵀ * (Qᵀ * skewAdjMatrix ℚ D * Q) * P := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [hconj, hS, Matrix.transpose_permMatrix,
      show (σ⁻¹).permMatrix ℚ * skewAdjMatrix ℚ C * σ.permMatrix ℚ =
        (σ⁻¹).permMatrix ℚ * skewAdjMatrix ℚ C * ((σ⁻¹).permMatrix ℚ)ᵀ by
          rw [Matrix.transpose_permMatrix, inv_inv],
      permMatrix_mul_skewAdjMatrix_mul_transpose ℚ C σ⁻¹]
    have hre := skewAdjMatrix_reindex ℚ ψ.symm
    simpa [ψ, RelIso.symm, Equiv.symm_symm, inv_inv] using hre

/-- `1 ∈ gammaSet D` whenever `D` is oriented. -/
lemma one_mem_gammaSet [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsOriented) :
    (1 : Matrix V V ℚ) ∈ gammaSet D :=
  ⟨(Matrix.orthogonalGroup V ℚ).one_mem, Matrix.one_mulVec _, D, hD, by simp⟩

/-- A rational matrix `M : Matrix V W ℚ` is *integral* if every entry is an integer cast. -/
def IsIntegralMatrix (M : Matrix V W ℚ) : Prop :=
  ∀ i j, ∃ z : ℤ, M i j = (z : ℚ)

/-- Definitional unfolding of `IsIntegralMatrix`. -/
lemma isIntegralMatrix_def (M : Matrix V W ℚ) :
    IsIntegralMatrix M = ∀ i j, ∃ z : ℤ, M i j = (z : ℚ) := by
  rfl

/-- Characterization of `IsIntegralMatrix` via denominator `1`. -/
theorem isIntegralMatrix_iff_den_eq_one (M : Matrix V W ℚ) :
    IsIntegralMatrix M ↔ ∀ i j, (M i j).den = 1 := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h i j
    rw [hz, Rat.den_intCast]
  · exact ⟨(M i j).num, (Rat.num_div_den (M i j)).symm.trans (by simp [h i j])⟩

/-- Characterization of `IsIntegralMatrix` via existence of an integer matrix `Mℤ`. -/
theorem isIntegralMatrix_iff_exists_matrix (M : Matrix V W ℚ) :
    IsIntegralMatrix M ↔ ∃ Mℤ : Matrix V W ℤ, M = Mℤ.map (Int.castRingHom ℚ) := by
  refine ⟨fun h ↦ ?_, fun ⟨Mℤ, hM⟩ i j ↦ ⟨Mℤ i j, by rw [hM]; rfl⟩⟩
  choose f hf using h
  exact ⟨Matrix.of f, Matrix.ext fun i j ↦ hf i j⟩

/-- Mapping an integer matrix into `ℚ` via `Int.cast` yields an integral matrix. -/
@[simp]
lemma isIntegralMatrix_map_intCast (Mℤ : Matrix V W ℤ) :
    IsIntegralMatrix (Mℤ.map (Int.cast : ℤ → ℚ)) :=
  fun i j ↦ ⟨Mℤ i j, rfl⟩

/-- Mapping an integer matrix into `ℚ` via `Int.castRingHom ℚ` yields an integral matrix. -/
lemma isIntegralMatrix_map_int (Mℤ : Matrix V W ℤ) :
    IsIntegralMatrix (Mℤ.map (Int.castRingHom ℚ)) :=
  fun i j ↦ ⟨Mℤ i j, rfl⟩

/-- Transposing preserves integrality of rational matrices. -/
@[simp]
lemma isIntegralMatrix_transpose_iff {M : Matrix V W ℚ} :
    IsIntegralMatrix Mᵀ ↔ IsIntegralMatrix M :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Differences of integral matrices are integral. -/
lemma IsIntegralMatrix.sub {M N : Matrix V W ℚ} (hM : IsIntegralMatrix M)
    (hN : IsIntegralMatrix N) :
    IsIntegralMatrix (M - N) := by
  intro i j
  obtain ⟨a, ha⟩ := hM i j
  obtain ⟨b, hb⟩ := hN i j
  exact ⟨a - b, by rw [Matrix.sub_apply, ha, hb, Int.cast_sub]⟩

/-- Integer scalar multiples of integral matrices are integral. -/
lemma IsIntegralMatrix.zsmul {M : Matrix V W ℚ} (c : ℤ) (hM : IsIntegralMatrix M) :
    IsIntegralMatrix ((c : ℚ) • M) := by
  intro i j
  obtain ⟨a, ha⟩ := hM i j
  exact ⟨c * a, by rw [Matrix.smul_apply, smul_eq_mul, ha, Int.cast_mul]⟩

/-- Products of integral matrices are integral. -/
lemma IsIntegralMatrix.mul [Fintype W] {M : Matrix V W ℚ} {N : Matrix W U ℚ}
    (hM : IsIntegralMatrix M) (hN : IsIntegralMatrix N) :
    IsIntegralMatrix (M * N) := by
  intro i k
  choose a ha using hM
  choose b hb using hN
  refine ⟨∑ j : W, a i j * b j k, ?_⟩
  rw [Matrix.mul_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha i j, hb j k, Int.cast_mul]

/-- Every finite rational matrix becomes integral after scaling by a positive integer. -/
theorem exists_pos_smul_isIntegralMatrix [Finite V] [Finite W] (Q : Matrix V W ℚ) :
    ∃ x : ℕ, 0 < x ∧ IsIntegralMatrix ((x : ℚ) • Q) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let d : ℕ := ∏ p : V × W, (Q p.1 p.2).den
  have hd_pos : 0 < d := Finset.prod_pos fun p _ ↦ (Q p.1 p.2).pos
  refine ⟨d, hd_pos, fun i j ↦ ?_⟩
  have hdvd : ((Q i j).den : ℤ) ∣ (d : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem (fun p : V × W ↦ (Q p.1 p.2).den) (Finset.mem_univ (i, j))
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m * (Q i j).num, ?_⟩
  have hden0 : ((Q i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q i j).den_nz
  rw [Matrix.smul_apply, smul_eq_mul]
  calc
    (d : ℚ) * Q i j = (((d : ℤ) : ℚ)) * ((Q i j).num / (Q i j).den) := by
      rw [Rat.num_div_den]
      rfl
    _ = ((Q i j).den : ℚ) * (m : ℚ) * ((Q i j).num / (Q i j).den) := by
      rw [hm, Int.cast_mul, Int.cast_natCast]
    _ = ((m * (Q i j).num : ℤ) : ℚ) := by
      rw [Int.cast_mul]
      field_simp [hden0]

/-- The *level* `ℓ(Q)` of a finite rational matrix `Q`, defined as the smallest positive integer
`x` such that `x Q` is an integral matrix. -/
noncomputable def level [Finite V] [Finite W] (Q : Matrix V W ℚ) : ℕ := by
  classical exact Nat.find (exists_pos_smul_isIntegralMatrix Q)

/-- Definitional unfolding of `level`. -/
lemma level_def [Finite V] [Finite W] (Q : Matrix V W ℚ) :
    level Q = by classical exact Nat.find (exists_pos_smul_isIntegralMatrix Q) := by
  rfl

/-- `level Q` is strictly positive. -/
lemma level_pos [Finite V] [Finite W] (Q : Matrix V W ℚ) : 0 < level Q := by
  classical exact (Nat.find_spec (exists_pos_smul_isIntegralMatrix Q)).1

/-- `level Q ≠ 0`. -/
lemma level_ne_zero [Finite V] [Finite W] (Q : Matrix V W ℚ) : level Q ≠ 0 :=
  (level_pos Q).ne'

/-- `(level Q : ℚ) • Q` is an integral matrix. -/
theorem isIntegralMatrix_level_smul [Finite V] [Finite W] (Q : Matrix V W ℚ) :
    IsIntegralMatrix ((level Q : ℚ) • Q) := by
  classical exact (Nat.find_spec (exists_pos_smul_isIntegralMatrix Q)).2

/-- If `0 < m` and `(m : ℚ) • Q` is integral, then `level Q ≤ m`. -/
lemma level_le_of_isIntegralMatrix [Finite V] [Finite W] {Q : Matrix V W ℚ} {m : ℕ}
    (hm : 0 < m) (h : IsIntegralMatrix ((m : ℚ) • Q)) :
    level Q ≤ m := by
  classical exact Nat.find_min' (exists_pos_smul_isIntegralMatrix Q) ⟨hm, h⟩

/-- `(m : ℚ) • Q` is an integral matrix if and only if `level Q ∣ m`. -/
theorem level_dvd_iff [Finite V] [Finite W] (Q : Matrix V W ℚ) (m : ℕ) :
    level Q ∣ m ↔ IsIntegralMatrix ((m : ℚ) • Q) := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hm ↦ ?_⟩
  · subst hk
    rw [Nat.cast_mul, mul_comm, mul_smul]
    exact (isIntegralMatrix_level_smul Q).zsmul (k : ℤ)
  · let ℓ := level Q
    let r := m % ℓ
    let q := m / ℓ
    have hdiv : q * ℓ + r = m := Nat.div_add_mod' m ℓ
    have hr_lt : r < ℓ := Nat.mod_lt m (level_pos Q)
    have hr_int : IsIntegralMatrix ((r : ℚ) • Q) := by
      have heq : (r : ℚ) • Q = (m : ℚ) • Q - ((q : ℤ) : ℚ) • ((ℓ : ℚ) • Q) := by
        have hq : (m : ℚ) = (q : ℚ) * (ℓ : ℚ) + (r : ℚ) := by exact_mod_cast hdiv.symm
        rw [hq, add_smul, mul_smul]
        simp
      rw [heq]
      exact hm.sub ((isIntegralMatrix_level_smul Q).zsmul (q : ℤ))
    have hr0 : r = 0 := by
      by_contra hrne
      have hrpos : 0 < r := Nat.pos_of_ne_zero hrne
      exact Nat.not_le_of_gt hr_lt (level_le_of_isIntegralMatrix hrpos hr_int)
    exact Nat.dvd_of_mod_eq_zero hr0

/-- Integer scaling version: `((z : ℤ) : ℚ) • Q` is integral iff `(level Q : ℤ) ∣ z`. -/
theorem intCast_level_dvd_iff [Finite V] [Finite W] (Q : Matrix V W ℚ) (z : ℤ) :
    (level Q : ℤ) ∣ z ↔ IsIntegralMatrix ((z : ℚ) • Q) := by
  have hneg : IsIntegralMatrix (((-z : ℤ) : ℚ) • Q) ↔ IsIntegralMatrix ((z : ℚ) • Q) :=
    ⟨fun h ↦ by simpa [smul_smul] using h.zsmul (-1),
     fun h ↦ by simpa [smul_smul] using h.zsmul (-1)⟩
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    conv_rhs => rw [h]
    rw [Int.natCast_dvd_natCast, level_dvd_iff Q z.natAbs, Int.cast_natCast]
  · rw [← Int.dvd_neg, ← hneg]
    have hne : -z = (z.natAbs : ℤ) := by omega
    conv_lhs => rw [hne]
    conv_rhs => rw [hne]
    rw [Int.natCast_dvd_natCast, level_dvd_iff Q z.natAbs, Int.cast_natCast]

/-- Transposing preserves `level`. -/
@[simp]
lemma level_transpose [Finite V] [Finite W] (Q : Matrix V W ℚ) :
    level Qᵀ = level Q := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [level_dvd_iff, ← Matrix.transpose_smul, isIntegralMatrix_transpose_iff]
    exact isIntegralMatrix_level_smul Q
  · rw [level_dvd_iff]
    have h := isIntegralMatrix_level_smul Qᵀ
    rwa [← Matrix.transpose_smul, isIntegralMatrix_transpose_iff] at h

/-- `level (1 : Matrix V V ℚ) = 1`. -/
@[simp]
lemma level_one [Finite V] [DecidableEq V] : level (1 : Matrix V V ℚ) = 1 := by
  have h1 : IsIntegralMatrix (((1 : ℕ) : ℚ) • (1 : Matrix V V ℚ)) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, by simp [hij]⟩
    · exact ⟨0, by simp [hij]⟩
  have hle : level (1 : Matrix V V ℚ) ≤ 1 := level_le_of_isIntegralMatrix Nat.one_pos h1
  have hpos := level_pos (1 : Matrix V V ℚ)
  omega

/-- `level Q = 1` if and only if `Q` is an integral matrix. -/
theorem level_eq_one_iff_isIntegralMatrix [Finite V] [Finite W] (Q : Matrix V W ℚ) :
    level Q = 1 ↔ IsIntegralMatrix Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := isIntegralMatrix_level_smul Q
    rwa [h, Nat.cast_one, one_smul] at h1
  · have hle : level Q ≤ 1 := level_le_of_isIntegralMatrix Nat.one_pos (by simpa using h)
    have hpos := level_pos Q
    omega

/-- Submultiplicativity of `level`: `level (Q₁ * Q₂) ∣ level Q₁ * level Q₂`. -/
theorem level_mul_dvd [Finite V] [Fintype W] [Finite U]
    (Q₁ : Matrix V W ℚ) (Q₂ : Matrix W U ℚ) :
    level (Q₁ * Q₂) ∣ level Q₁ * level Q₂ := by
  rw [level_dvd_iff]
  have heq : ((level Q₁ * level Q₂ : ℕ) : ℚ) • (Q₁ * Q₂) =
      ((level Q₁ : ℚ) • Q₁) * ((level Q₂ : ℚ) • Q₂) := by
    ext i k
    simp only [Nat.cast_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact (isIntegralMatrix_level_smul Q₁).mul (isIntegralMatrix_level_smul Q₂)

private lemma int_sum_sq_eq_one_and_sum_eq_one [Fintype V] {r : V → ℤ}
    (hsq : ∑ j : V, r j ^ 2 = 1) (hsum : ∑ j : V, r j = 1) :
    ∃ j : V, r j = 1 ∧ ∀ k : V, k ≠ j → r k = 0 := by
  classical
  have hpos : ∃ j : V, r j ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at hsq
  obtain ⟨j₀, hj₀⟩ := hpos
  have hj₀_ge : 1 ≤ r j₀ ^ 2 := by
    have : 0 < r j₀ ^ 2 := sq_pos_of_ne_zero hj₀
    omega
  have hrest : ∀ k : V, k ≠ j₀ → r k = 0 := by
    intro k hkne
    by_contra hk0
    have hk_ge : 1 ≤ r k ^ 2 := by
      have : 0 < r k ^ 2 := sq_pos_of_ne_zero hk0
      omega
    have hsplit : ∑ x : V, r x ^ 2 = r j₀ ^ 2 + (∑ x ∈ Finset.univ.erase j₀, r x ^ 2) :=
      (Finset.add_sum_erase Finset.univ (fun x ↦ r x ^ 2) (Finset.mem_univ j₀)).symm
    have hmem : k ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩
    have hle : r k ^ 2 ≤ ∑ x ∈ Finset.univ.erase j₀, r x ^ 2 :=
      Finset.single_le_sum (fun x _ ↦ sq_nonneg (r x)) hmem
    omega
  have hj₀_eq : r j₀ = 1 := by
    have hsum' : ∑ x : V, r x = r j₀ := by
      rw [← Finset.add_sum_erase Finset.univ r (Finset.mem_univ j₀)]
      have h0 : ∑ x ∈ Finset.univ.erase j₀, r x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ hrest x (Finset.mem_erase.mp hx).1
      rw [h0, add_zero]
    omega
  exact ⟨j₀, hj₀_eq, hrest⟩

/-- An orthogonal rational matrix fixing `e` has level `1` if and only if it is a permutation
matrix. -/
theorem level_eq_one_iff_isPermutationMatrix [Fintype V] [DecidableEq V] {Q : Matrix V V ℚ}
    (hO : Q ∈ Matrix.orthogonalGroup V ℚ) (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    level Q = 1 ↔ Q.IsPermutationMatrix := by
  rw [level_eq_one_iff_isIntegralMatrix]
  refine ⟨fun hInt ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := (isIntegralMatrix_iff_exists_matrix Q).mp hInt
    have hrow : ∀ i : V, ∃ j : V, Q i j = 1 ∧ ∀ k, k ≠ j → Q i k = 0 := by
      intro i
      have h1 : (Q * Qᵀ) i i = 1 := by
        rw [(Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO, Matrix.one_apply_eq]
      have hsq : ∑ j : V, A i j ^ 2 = 1 := by
        exact_mod_cast (by simpa [Matrix.mul_apply, hA, sq] using h1 :
          ∑ j : V, ((A i j ^ 2 : ℤ) : ℚ) = 1)
      have hsum : ∑ j : V, A i j = 1 := by
        have h2 := congrFun he i
        exact_mod_cast (by simpa [Matrix.mulVec, dotProduct, hA] using h2 :
          ∑ j : V, ((A i j : ℤ) : ℚ) = 1)
      obtain ⟨j, hj1, hj0⟩ := int_sum_sq_eq_one_and_sum_eq_one hsq hsum
      refine ⟨j, ?_, fun k hk ↦ ?_⟩
      · rw [hA, Matrix.map_apply, hj1]; norm_num
      · rw [hA, Matrix.map_apply, hj0 k hk]; norm_num
    have hcol : ∀ j : V, ∃ i : V, Q i j = 1 ∧ ∀ k, k ≠ i → Q k j = 0 := by
      intro j
      have h1 : (Qᵀ * Q) j j = 1 := by
        rw [(Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hO, Matrix.one_apply_eq]
      have hsq : ∑ i : V, A i j ^ 2 = 1 := by
        exact_mod_cast (by simpa [Matrix.mul_apply, hA, sq] using h1 :
          ∑ i : V, ((A i j ^ 2 : ℤ) : ℚ) = 1)
      have hsum : ∑ i : V, A i j = 1 := by
        have h2 := congrFun (transpose_mulVec_allOnes_of_mem_orthogonalGroup hO he) j
        exact_mod_cast (by simpa [Matrix.mulVec, dotProduct, hA] using h2 :
          ∑ i : V, ((A i j : ℤ) : ℚ) = 1)
      obtain ⟨i, hi1, hi0⟩ := int_sum_sq_eq_one_and_sum_eq_one hsq hsum
      refine ⟨i, ?_, fun k hk ↦ ?_⟩
      · rw [hA, Matrix.map_apply, hi1]; norm_num
      · rw [hA, Matrix.map_apply, hi0 k hk]; norm_num
    exact (Matrix.isPermutationMatrix_iff_unique_one Q).mpr ⟨hrow, hcol⟩
  · subst hσ
    intro i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩

/-- For any `Q ∈ gammaSet D`, `level Q = 1` if and only if `Q` is a permutation matrix. -/
theorem level_eq_one_iff_isPermutationMatrix_of_mem_gammaSet [Fintype V] [DecidableEq V]
    {D : Digraph V} {Q : Matrix V V ℚ} (hQ : Q ∈ gammaSet D) :
    level Q = 1 ↔ Q.IsPermutationMatrix :=
  level_eq_one_iff_isPermutationMatrix hQ.1 hQ.2.1

/-- If `Q ∈ O_n(ℚ)` conjugates `S(D)` to `S(C)` and fixes `e`, then `W(C) = Qᵀ * W(D)`. -/
theorem skewWalkMatrix_eq_transpose_mul [Fintype V] [DecidableEq V] {D C : Digraph V}
    {Q : Matrix V V ℚ} (hO : Q ∈ Matrix.orthogonalGroup V ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    skewWalkMatrix ℚ C = Qᵀ * skewWalkMatrix ℚ D := by
  have hmul : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO
  have hpow (k : ℕ) : Qᵀ * (skewAdjMatrix ℚ D ^ k) * Q = skewAdjMatrix ℚ C ^ k := by
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hO
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc
        Qᵀ * (skewAdjMatrix ℚ D ^ k * skewAdjMatrix ℚ D) * Q
            = Qᵀ * skewAdjMatrix ℚ D ^ k * 1 * skewAdjMatrix ℚ D * Q := by simp [Matrix.mul_assoc]
        _ = Qᵀ * skewAdjMatrix ℚ D ^ k * (Q * Qᵀ) * skewAdjMatrix ℚ D * Q := by rw [hmul]
        _ = (Qᵀ * skewAdjMatrix ℚ D ^ k * Q) * (Qᵀ * skewAdjMatrix ℚ D * Q) := by
            simp only [Matrix.mul_assoc]
        _ = (Qᵀ * skewAdjMatrix ℚ D ^ k * Q) * skewAdjMatrix ℚ C := by rw [hS]
  ext i j
  rw [skewWalkMatrix_apply, Matrix.mul_apply, ← hpow (j : ℕ)]
  have hcol : ((Qᵀ * skewAdjMatrix ℚ D ^ (j : ℕ) * Q) *ᵥ allOnesVec V ℚ) i =
      (Qᵀ *ᵥ ((skewAdjMatrix ℚ D ^ (j : ℕ)) *ᵥ allOnesVec V ℚ)) i := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he]
  rw [hcol, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [skewWalkMatrix_apply]

/-- If `Q ∈ O_n(ℚ)` conjugates `S(D)` to `S(C)` and fixes `e`, then `Q * W(C) = W(D)`. -/
theorem mul_skewWalkMatrix_eq [Fintype V] [DecidableEq V] {D C : Digraph V}
    {Q : Matrix V V ℚ} (hO : Q ∈ Matrix.orthogonalGroup V ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec V ℚ = allOnesVec V ℚ) :
    Q * skewWalkMatrix ℚ C = skewWalkMatrix ℚ D := by
  rw [skewWalkMatrix_eq_transpose_mul hO hS he, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO, Matrix.one_mul]

/-- `Fin n` specialization of `skewWalkMatrix_eq_transpose_mul`. -/
theorem finSkewWalkMatrix_eq_transpose_mul {n : ℕ} {D C : Digraph (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℚ} (hO : Q ∈ Matrix.orthogonalGroup (Fin n) ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec (Fin n) ℚ = allOnesVec (Fin n) ℚ) :
    finSkewWalkMatrix ℚ C = Qᵀ * finSkewWalkMatrix ℚ D := by
  have h := skewWalkMatrix_eq_transpose_mul hO hS he
  ext i j
  have hij := congrFun (congrFun h i) (finCongr (Fintype.card_fin n).symm j)
  simpa [finSkewWalkMatrix_apply, skewWalkMatrix_apply, Matrix.mul_apply] using hij

/-- `Fin n` specialization of `mul_skewWalkMatrix_eq`. -/
theorem mul_finSkewWalkMatrix_eq {n : ℕ} {D C : Digraph (Fin n)}
    {Q : Matrix (Fin n) (Fin n) ℚ} (hO : Q ∈ Matrix.orthogonalGroup (Fin n) ℚ)
    (hS : Qᵀ * skewAdjMatrix ℚ D * Q = skewAdjMatrix ℚ C)
    (he : Q *ᵥ allOnesVec (Fin n) ℚ = allOnesVec (Fin n) ℚ) :
    Q * finSkewWalkMatrix ℚ C = finSkewWalkMatrix ℚ D := by
  rw [finSkewWalkMatrix_eq_transpose_mul hO hS he, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hO, Matrix.one_mul]

end GammaAndLevel

end Papers.arxiv_2504_17278
