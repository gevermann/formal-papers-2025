module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17743.DirectedRecursion

import Mathlib.Tactic.Ring

/-!
# Directed Graph Matrix Hook Immanantal Polynomial and Immanant Applications

This module derives the directed specializations of the hook immanantal polynomial and hook
immanant vertex-expansion and arc-deletion recursions for loopless finite digraphs $D$ over
arbitrary commutative rings $R$, covering `digraphLapMatrix D R`, `digraphSignlessLapMatrix D R`,
`D.adjMatrix R`, and `digraphAAlphaMatrix D α`, together with the $k = 1$ (`Matrix.charpoly`,
`Matrix.det`), $k = 2$ (`hookImmanantPoly 2`, `hookImmanant 2`), and $k = |V|$ (`permanentPoly`,
`Matrix.permanent`) boundary specializations corresponding to Tables 1 and 2.

## Main declarations

- **General-$k$ directed polynomial and immanant recursions**: vertex-expansion and arc-deletion
  identities for `hookImmanantPoly k` and `hookImmanant k` on all four directed graph matrices.
- **Directed $k = 1$, $k = 2$, and $k = |V|$ specializations**: `Matrix.charpoly`, `Matrix.det`,
  `permanentPoly`, and `Matrix.permanent` recursions on all four matrices, plus $k = 2$ expansions
  for `digraphLinearCombMatrix` and its four specializations.

## Source correspondence

Corresponds to the directed graph matrix specializations of `arXiv:2508.17743v1` in Section 1,
Section 5, Table `\label{tab1}` (lines 1021–1045), and Table `\label{tab2}` (lines 1050–1077)
under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2508_17743

open Digraph

section Helpers

variable {V R : Type*} [CommRing R]

private theorem neg_one_pow_mul_self_dir (n : ℕ) : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem neg_one_pow_sub_one_mul_self_dir {n : ℕ} (hn : 1 ≤ n) :
    (-1 : R) ^ (n - 1) * (-1 : R) ^ n = -1 := by
  rw [← pow_add, show n - 1 + n = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
    one_pow, one_mul]

private theorem neg_one_pow_mul_sub_neg_one_pow_dir (n : ℕ) (a b : R) :
    (-1 : R) ^ n * (a - (-1 : R) ^ n * b) = (-1 : R) ^ n * a - b := by
  rw [mul_sub, ← mul_assoc, neg_one_pow_mul_self_dir, one_mul]

private theorem c_neg_one_pow_mul_sub_dir (n : ℕ) (a b : R[X]) :
    Polynomial.C ((-1 : R) ^ n) * ((-1 : R[X]) ^ n * a - b) = a - (-1 : R[X]) ^ n * b := by
  rw [show Polynomial.C ((-1 : R) ^ n) = (-1 : R[X]) ^ n by simp, mul_sub, ← mul_assoc,
    neg_one_pow_mul_self_dir, one_mul]

private theorem c_neg_one_pow_mul_pow_dir (n : ℕ) :
    (-1 : R[X]) ^ n * Polynomial.C ((-1 : R) ^ n) = 1 := by
  rw [show Polynomial.C ((-1 : R) ^ n) = (-1 : R[X]) ^ n by simp, neg_one_pow_mul_self_dir]

private theorem sum_neg_one_pow_sub_one_eq_neg {D : Digraph V} (F : Finset (DirectedCycle D))
    (f : DirectedCycle D → R) :
    ∑ C ∈ F, (-1 : R) ^ (C.length - 1) * (-1 : R) ^ C.length * f C = -∑ C ∈ F, f C := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun C _ ↦ by
    rw [neg_one_pow_sub_one_mul_self_dir (Nat.one_le_of_lt C.two_le_length), neg_one_mul]

private theorem neg_sum_neg_one_pow_sub_one {D : Digraph V} (F : Finset (DirectedCycle D))
    (f : DirectedCycle D → R) :
    -∑ C ∈ F, (-1 : R) ^ (C.length - 1) * (-1 : R) ^ C.length * f C = ∑ C ∈ F, f C := by
  rw [sum_neg_one_pow_sub_one_eq_neg, neg_neg]

end Helpers

section DirectedHookImmanantPolySpecializations

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Directed vertex-expansion recursion for `hookImmanantPoly k (digraphLapMatrix D R)`. -/
theorem hookImmanantPoly_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) (k : ℤ) :
    hookImmanantPoly k (digraphLapMatrix D R) = (Polynomial.X - Polynomial.C (D.outDegree v : R)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (digraphLapMatrix D R) {v}) +
          hookImmanantPoly k (principalSubmatrix (digraphLapMatrix D R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (hookImmanantPoly (k - C.length) (principalSubmatrix (digraphLapMatrix D R) C.verts) -
          (-1 : R[X]) ^ C.length *
            hookImmanantPoly k (principalSubmatrix (digraphLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v k, one_mul]
  congr 1; exact Finset.sum_congr rfl fun C _ ↦ c_neg_one_pow_mul_sub_dir C.length _ _
/-- Directed arc-deletion recursion for `hookImmanantPoly k (digraphLapMatrix D R)`. -/
theorem hookImmanantPoly_digraphLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanantPoly k (digraphLapMatrix D R) =
      hookImmanantPoly k (digraphLapMatrix (D.deleteArc v u) R) -
        (hookImmanantPoly k (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (hookImmanantPoly (k - C.length) (principalSubmatrix (digraphLapMatrix D R) C.verts) -
          (-1 : R[X]) ^ C.length *
            hookImmanantPoly k (principalSubmatrix (digraphLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_neg_one, ← digraphLinearCombMatrix_one_neg_one,
    hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop (1 : R) (-1) harc k, map_one, one_mul]
  congr 1; exact Finset.sum_congr rfl fun C _ ↦ c_neg_one_pow_mul_sub_dir C.length _ _
/-- Directed vertex-expansion recursion for `hookImmanantPoly k` of
`digraphSignlessLapMatrix D R`. -/
theorem hookImmanantPoly_digraphSignlessLapMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (v : V) (k : ℤ) :
    hookImmanantPoly k (digraphSignlessLapMatrix D R) =
      (Polynomial.X - Polynomial.C (D.outDegree v : R)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (digraphSignlessLapMatrix D R) {v}) +
          hookImmanantPoly k (principalSubmatrix (digraphSignlessLapMatrix D R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        ((-1 : R[X]) ^ C.length * hookImmanantPoly (k - C.length)
            (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts) -
          hookImmanantPoly k (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_one,
    hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v k]
  simp only [one_mul, one_pow, map_one]
/-- Directed arc-deletion recursion for `hookImmanantPoly k (digraphSignlessLapMatrix D R)`. -/
theorem hookImmanantPoly_digraphSignlessLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanantPoly k (digraphSignlessLapMatrix D R) =
      hookImmanantPoly k (digraphSignlessLapMatrix (D.deleteArc v u) R) -
        (hookImmanantPoly k
            (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        ((-1 : R[X]) ^ C.length * hookImmanantPoly (k - C.length)
            (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts) -
          hookImmanantPoly k (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_one, ← digraphLinearCombMatrix_one_one,
    hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop (1 : R) 1 harc k]
  simp only [one_pow, map_one, one_mul]
/-- Directed vertex-expansion recursion for `hookImmanantPoly k (D.adjMatrix R)`. -/
theorem hookImmanantPoly_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) (k : ℤ) :
    hookImmanantPoly k (D.adjMatrix R) =
      Polynomial.X * (hookImmanantPoly (k - 1) (principalSubmatrix (D.adjMatrix R) {v}) +
          hookImmanantPoly k (principalSubmatrix (D.adjMatrix R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        ((-1 : R[X]) ^ C.length *
            hookImmanantPoly (k - C.length) (principalSubmatrix (D.adjMatrix R) C.verts) -
          hookImmanantPoly k (principalSubmatrix (D.adjMatrix R) C.verts)) := by
  rw [← digraphLinearCombMatrix_zero_one,
    hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v k]
  simp only [zero_mul, map_zero, sub_zero, one_pow, map_one, one_mul]
/-- Directed arc-deletion recursion for `hookImmanantPoly k (D.adjMatrix R)`. -/
theorem hookImmanantPoly_digraphAdjMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanantPoly k (D.adjMatrix R) = hookImmanantPoly k ((D.deleteArc v u).adjMatrix R) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        ((-1 : R[X]) ^ C.length *
            hookImmanantPoly (k - C.length) (principalSubmatrix (D.adjMatrix R) C.verts) -
          hookImmanantPoly k (principalSubmatrix (D.adjMatrix R) C.verts)) := by
  rw [← digraphLinearCombMatrix_zero_one, ← digraphLinearCombMatrix_zero_one,
    hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop (0 : R) 1 harc k]
  simp only [map_zero, zero_mul, sub_zero, one_pow, map_one, one_mul]
/-- Directed vertex-expansion recursion for `hookImmanantPoly k (digraphAAlphaMatrix D α)`. -/
theorem hookImmanantPoly_digraphAAlphaMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) (v : V) (k : ℤ) :
    hookImmanantPoly k (digraphAAlphaMatrix D α) =
      (Polynomial.X - Polynomial.C (α * D.outDegree v)) *
        (hookImmanantPoly (k - 1) (principalSubmatrix (digraphAAlphaMatrix D α) {v}) +
          hookImmanantPoly k (principalSubmatrix (digraphAAlphaMatrix D α) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), Polynomial.C ((1 - α) ^ C.length) *
        ((-1 : R[X]) ^ C.length * hookImmanantPoly (k - C.length)
            (principalSubmatrix (digraphAAlphaMatrix D α) C.verts) -
          hookImmanantPoly k (principalSubmatrix (digraphAAlphaMatrix D α) C.verts)) :=
  (digraphAAlphaMatrix_def D α).symm ▸
    hookImmanantPoly_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v k
/-- Directed arc-deletion recursion for `hookImmanantPoly k (digraphAAlphaMatrix D α)`. -/
theorem hookImmanantPoly_digraphAAlphaMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanantPoly k (digraphAAlphaMatrix D α) =
      hookImmanantPoly k (digraphAAlphaMatrix (D.deleteArc v u) α) - Polynomial.C α *
        (hookImmanantPoly k (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v}) +
          hookImmanantPoly (k - 1)
            (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), Polynomial.C ((1 - α) ^ C.length) *
        ((-1 : R[X]) ^ C.length * hookImmanantPoly (k - C.length)
            (principalSubmatrix (digraphAAlphaMatrix D α) C.verts) -
          hookImmanantPoly k (principalSubmatrix (digraphAAlphaMatrix D α) C.verts)) := by
  simpa only [← digraphAAlphaMatrix_def] using
    hookImmanantPoly_digraphLinearCombMatrix_deleteArc hloop α (1 - α) harc k

end DirectedHookImmanantPolySpecializations

section DirectedHookImmanantSpecializations

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Directed vertex-expansion recursion for `hookImmanant k (digraphLapMatrix D R)`. -/
theorem hookImmanant_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) (k : ℤ) :
    hookImmanant k (digraphLapMatrix D R) =
      (D.outDegree v : R) * (hookImmanant (k - 1) (principalSubmatrix (digraphLapMatrix D R) {v}) +
          hookImmanant k (principalSubmatrix (digraphLapMatrix D R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), ((-1 : R) ^ C.length *
          hookImmanant (k - C.length) (principalSubmatrix (digraphLapMatrix D R) C.verts) -
        hookImmanant k (principalSubmatrix (digraphLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    hookImmanant_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v k, one_mul]; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ neg_one_pow_mul_sub_neg_one_pow_dir C.length _ _
/-- Directed arc-deletion recursion for `hookImmanant k (digraphLapMatrix D R)`. -/
theorem hookImmanant_digraphLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanant k (digraphLapMatrix D R) = hookImmanant k (digraphLapMatrix (D.deleteArc v u) R) +
        (hookImmanant k (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v}) +
          hookImmanant (k - 1)
            (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), ((-1 : R) ^ C.length *
          hookImmanant (k - C.length) (principalSubmatrix (digraphLapMatrix D R) C.verts) -
        hookImmanant k (principalSubmatrix (digraphLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_neg_one, ← digraphLinearCombMatrix_one_neg_one,
    hookImmanant_digraphLinearCombMatrix_deleteArc hloop (1 : R) (-1) harc k, one_mul]; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ neg_one_pow_mul_sub_neg_one_pow_dir C.length _ _
/-- Directed vertex-expansion recursion for `hookImmanant k (digraphSignlessLapMatrix D R)`. -/
theorem hookImmanant_digraphSignlessLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) (k : ℤ) :
    hookImmanant k (digraphSignlessLapMatrix D R) = (D.outDegree v : R) *
        (hookImmanant (k - 1) (principalSubmatrix (digraphSignlessLapMatrix D R) {v}) +
          hookImmanant k (principalSubmatrix (digraphSignlessLapMatrix D R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (hookImmanant (k - C.length) (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_one,
    hookImmanant_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v k]
  simp only [one_mul, one_pow]
/-- Directed arc-deletion recursion for `hookImmanant k (digraphSignlessLapMatrix D R)`. -/
theorem hookImmanant_digraphSignlessLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanant k (digraphSignlessLapMatrix D R) =
      hookImmanant k (digraphSignlessLapMatrix (D.deleteArc v u) R) +
        (hookImmanant k (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v}) +
          hookImmanant (k - 1)
            (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (hookImmanant (k - C.length) (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts)) := by
  rw [← digraphLinearCombMatrix_one_one, ← digraphLinearCombMatrix_one_one,
    hookImmanant_digraphLinearCombMatrix_deleteArc hloop (1 : R) 1 harc k]
  simp only [one_mul, one_pow]
/-- Directed vertex-expansion recursion for `hookImmanant k (D.adjMatrix R)`. -/
theorem hookImmanant_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) (k : ℤ) :
    hookImmanant k (D.adjMatrix R) = ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (hookImmanant (k - C.length) (principalSubmatrix (D.adjMatrix R) C.verts) -
          (-1 : R) ^ C.length * hookImmanant k (principalSubmatrix (D.adjMatrix R) C.verts)) := by
  rw [← digraphLinearCombMatrix_zero_one,
    hookImmanant_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v k]
  simp only [zero_mul, zero_add, one_pow, one_mul]
/-- Directed arc-deletion recursion for `hookImmanant k (D.adjMatrix R)`. -/
theorem hookImmanant_digraphAdjMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanant k (D.adjMatrix R) = hookImmanant k ((D.deleteArc v u).adjMatrix R) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (hookImmanant (k - C.length) (principalSubmatrix (D.adjMatrix R) C.verts) -
          (-1 : R) ^ C.length * hookImmanant k (principalSubmatrix (D.adjMatrix R) C.verts)) := by
  rw [← digraphLinearCombMatrix_zero_one, ← digraphLinearCombMatrix_zero_one,
    hookImmanant_digraphLinearCombMatrix_deleteArc hloop (0 : R) 1 harc k]
  simp only [zero_mul, add_zero, one_pow, one_mul]
/-- Directed vertex-expansion recursion for `hookImmanant k (digraphAAlphaMatrix D α)`. -/
theorem hookImmanant_digraphAAlphaMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) (v : V) (k : ℤ) :
    hookImmanant k (digraphAAlphaMatrix D α) = α * D.outDegree v *
        (hookImmanant (k - 1) (principalSubmatrix (digraphAAlphaMatrix D α) {v}) +
          hookImmanant k (principalSubmatrix (digraphAAlphaMatrix D α) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), (1 - α) ^ C.length *
        (hookImmanant (k - C.length) (principalSubmatrix (digraphAAlphaMatrix D α) C.verts) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (digraphAAlphaMatrix D α) C.verts)) :=
  (digraphAAlphaMatrix_def D α).symm ▸
    hookImmanant_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v k
/-- Directed arc-deletion recursion for `hookImmanant k (digraphAAlphaMatrix D α)`. -/
theorem hookImmanant_digraphAAlphaMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) {v u : V} (harc : D.Adj v u) (k : ℤ) :
    hookImmanant k (digraphAAlphaMatrix D α) =
      hookImmanant k (digraphAAlphaMatrix (D.deleteArc v u) α) +
        α * (hookImmanant k (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v}) +
          hookImmanant (k - 1)
            (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v})) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), (1 - α) ^ C.length *
        (hookImmanant (k - C.length) (principalSubmatrix (digraphAAlphaMatrix D α) C.verts) -
          (-1 : R) ^ C.length *
            hookImmanant k (principalSubmatrix (digraphAAlphaMatrix D α) C.verts)) := by
  simpa only [← digraphAAlphaMatrix_def] using
    hookImmanant_digraphLinearCombMatrix_deleteArc hloop α (1 - α) harc k

end DirectedHookImmanantSpecializations

section DirectedBoundarySpecializations

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Directed characteristic-polynomial vertex-expansion recursion for `digraphLapMatrix D R`. -/
theorem charpoly_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (digraphLapMatrix D R).charpoly = (Polynomial.X - Polynomial.C (D.outDegree v : R)) *
        (principalSubmatrix (digraphLapMatrix D R) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R[X]) ^ C.length * (principalSubmatrix (digraphLapMatrix D R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    charpoly_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v]
  simp only [one_mul, map_pow, map_neg, map_one]
/-- Directed characteristic-polynomial arc-deletion recursion for `digraphLapMatrix D R`. -/
theorem charpoly_digraphLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (digraphLapMatrix D R).charpoly = (digraphLapMatrix (D.deleteArc v u) R).charpoly -
        (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R[X]) ^ C.length * (principalSubmatrix (digraphLapMatrix D R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_one_neg_one, ← digraphLinearCombMatrix_one_neg_one,
    charpoly_digraphLinearCombMatrix_deleteArc hloop (1 : R) (-1) harc]
  simp only [map_one, one_mul, map_pow, map_neg]
/-- Directed characteristic-polynomial vertex-expansion for `digraphSignlessLapMatrix D R`. -/
theorem charpoly_digraphSignlessLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    (digraphSignlessLapMatrix D R).charpoly = (Polynomial.X - Polynomial.C (D.outDegree v : R)) *
        (principalSubmatrix (digraphSignlessLapMatrix D R) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_one_one,
    charpoly_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v]
  simp only [one_mul, one_pow, map_one]
/-- Directed characteristic-polynomial arc-deletion for `digraphSignlessLapMatrix D R`. -/
theorem charpoly_digraphSignlessLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) :
    (digraphSignlessLapMatrix D R).charpoly =
      (digraphSignlessLapMatrix (D.deleteArc v u) R).charpoly -
        (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_one_one, ← digraphLinearCombMatrix_one_one,
    charpoly_digraphLinearCombMatrix_deleteArc hloop (1 : R) 1 harc]
  simp only [one_pow, map_one, one_mul]
/-- Directed characteristic-polynomial vertex-expansion recursion for `D.adjMatrix R`. -/
theorem charpoly_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (D.adjMatrix R).charpoly = Polynomial.X * (principalSubmatrix (D.adjMatrix R) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (D.adjMatrix R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_zero_one,
    charpoly_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v]
  simp only [zero_mul, map_zero, sub_zero, one_pow, map_one, one_mul]
/-- Directed characteristic-polynomial arc-deletion recursion for `D.adjMatrix R`. -/
theorem charpoly_digraphAdjMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (D.adjMatrix R).charpoly = ((D.deleteArc v u).adjMatrix R).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (principalSubmatrix (D.adjMatrix R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_zero_one, ← digraphLinearCombMatrix_zero_one,
    charpoly_digraphLinearCombMatrix_deleteArc hloop (0 : R) 1 harc]
  simp only [map_zero, zero_mul, sub_zero, one_pow, map_one, one_mul]
/-- Directed characteristic-polynomial vertex-expansion recursion for `digraphAAlphaMatrix D α`. -/
theorem charpoly_digraphAAlphaMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) (v : V) :
    (digraphAAlphaMatrix D α).charpoly = (Polynomial.X - Polynomial.C (α * D.outDegree v)) *
        (principalSubmatrix (digraphAAlphaMatrix D α) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), Polynomial.C ((1 - α) ^ C.length) *
        (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).charpoly :=
  (digraphAAlphaMatrix_def D α).symm ▸
    charpoly_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v
/-- Directed characteristic-polynomial arc-deletion recursion for `digraphAAlphaMatrix D α`. -/
theorem charpoly_digraphAAlphaMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) (α : R)
    {v u : V} (harc : D.Adj v u) :
    (digraphAAlphaMatrix D α).charpoly = (digraphAAlphaMatrix (D.deleteArc v u) α).charpoly -
        Polynomial.C α *
          (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v}).charpoly -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), Polynomial.C ((1 - α) ^ C.length) *
        (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).charpoly := by
  simpa only [← digraphAAlphaMatrix_def] using
    charpoly_digraphLinearCombMatrix_deleteArc hloop α (1 - α) harc
/-- Directed permanental-polynomial vertex-expansion recursion for `digraphLapMatrix D R`. -/
theorem permanentPoly_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    permanentPoly (digraphLapMatrix D R) = (Polynomial.X - Polynomial.C (D.outDegree v : R)) *
        permanentPoly (principalSubmatrix (digraphLapMatrix D R) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        permanentPoly (principalSubmatrix (digraphLapMatrix D R) C.verts) := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    permanentPoly_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v, one_mul]; congr 1
  exact Finset.sum_congr rfl fun C _ ↦ by rw [c_neg_one_pow_mul_pow_dir, one_mul]
/-- Directed permanental-polynomial arc-deletion recursion for `digraphLapMatrix D R`. -/
theorem permanentPoly_digraphLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    permanentPoly (digraphLapMatrix D R) = permanentPoly (digraphLapMatrix (D.deleteArc v u) R) -
        permanentPoly (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        permanentPoly (principalSubmatrix (digraphLapMatrix D R) C.verts) := by
  rw [← digraphLinearCombMatrix_one_neg_one, ← digraphLinearCombMatrix_one_neg_one,
    permanentPoly_digraphLinearCombMatrix_deleteArc hloop (1 : R) (-1) harc, map_one, one_mul]
  congr 1; exact Finset.sum_congr rfl fun C _ ↦ by rw [c_neg_one_pow_mul_pow_dir, one_mul]
/-- Directed permanental-polynomial vertex-expansion for `digraphSignlessLapMatrix D R`. -/
theorem permanentPoly_digraphSignlessLapMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (v : V) :
    permanentPoly (digraphSignlessLapMatrix D R) =
      (Polynomial.X - Polynomial.C (D.outDegree v : R)) *
        permanentPoly (principalSubmatrix (digraphSignlessLapMatrix D R) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), (-1 : R[X]) ^ C.length *
        permanentPoly (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts) := by
  rw [← digraphLinearCombMatrix_one_one,
    permanentPoly_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v]
  simp only [one_mul, one_pow, map_one, mul_one]
/-- Directed permanental-polynomial arc-deletion for `digraphSignlessLapMatrix D R`. -/
theorem permanentPoly_digraphSignlessLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) :
    permanentPoly (digraphSignlessLapMatrix D R) =
      permanentPoly (digraphSignlessLapMatrix (D.deleteArc v u) R) -
        permanentPoly (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), (-1 : R[X]) ^ C.length *
        permanentPoly (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts) := by
  rw [← digraphLinearCombMatrix_one_one, ← digraphLinearCombMatrix_one_one,
    permanentPoly_digraphLinearCombMatrix_deleteArc hloop (1 : R) 1 harc]
  simp only [one_pow, map_one, one_mul, mul_one]
/-- Directed permanental-polynomial vertex-expansion recursion for `D.adjMatrix R`. -/
theorem permanentPoly_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    permanentPoly (D.adjMatrix R) =
      Polynomial.X * permanentPoly (principalSubmatrix (D.adjMatrix R) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R[X]) ^ C.length * permanentPoly (principalSubmatrix (D.adjMatrix R) C.verts) := by
  rw [← digraphLinearCombMatrix_zero_one,
    permanentPoly_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v]
  simp only [zero_mul, map_zero, sub_zero, one_pow, map_one, mul_one]
/-- Directed permanental-polynomial arc-deletion recursion for `D.adjMatrix R`. -/
theorem permanentPoly_digraphAdjMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    permanentPoly (D.adjMatrix R) = permanentPoly ((D.deleteArc v u).adjMatrix R) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R[X]) ^ C.length * permanentPoly (principalSubmatrix (D.adjMatrix R) C.verts) := by
  rw [← digraphLinearCombMatrix_zero_one, ← digraphLinearCombMatrix_zero_one,
    permanentPoly_digraphLinearCombMatrix_deleteArc hloop (0 : R) 1 harc]
  simp only [map_zero, zero_mul, sub_zero, one_pow, map_one, mul_one]
/-- Directed permanental-polynomial vertex-expansion recursion for `digraphAAlphaMatrix D α`. -/
theorem permanentPoly_digraphAAlphaMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) (v : V) :
    permanentPoly (digraphAAlphaMatrix D α) = (Polynomial.X - Polynomial.C (α * D.outDegree v)) *
        permanentPoly (principalSubmatrix (digraphAAlphaMatrix D α) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R[X]) ^ C.length * Polynomial.C ((1 - α) ^ C.length) *
          permanentPoly (principalSubmatrix (digraphAAlphaMatrix D α) C.verts) :=
  (digraphAAlphaMatrix_def D α).symm ▸
    permanentPoly_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v
/-- Directed permanental-polynomial arc-deletion recursion for `digraphAAlphaMatrix D α`. -/
theorem permanentPoly_digraphAAlphaMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) {v u : V} (harc : D.Adj v u) :
    permanentPoly (digraphAAlphaMatrix D α) =
      permanentPoly (digraphAAlphaMatrix (D.deleteArc v u) α) - Polynomial.C α *
        permanentPoly (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v}) +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R[X]) ^ C.length * Polynomial.C ((1 - α) ^ C.length) *
          permanentPoly (principalSubmatrix (digraphAAlphaMatrix D α) C.verts) := by
  simpa only [← digraphAAlphaMatrix_def] using
    permanentPoly_digraphLinearCombMatrix_deleteArc hloop α (1 - α) harc
/-- Directed determinant vertex-expansion recursion for `digraphLapMatrix D R`. -/
theorem det_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (digraphLapMatrix D R).det =
      (D.outDegree v : R) * (principalSubmatrix (digraphLapMatrix D R) {v}).det -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (digraphLapMatrix D R) C.verts).det := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    det_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v, one_mul, sub_eq_add_neg]
  congr 1; exact sum_neg_one_pow_sub_one_eq_neg _ _
/-- Directed determinant arc-deletion recursion for `digraphLapMatrix D R`. -/
theorem det_digraphLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (digraphLapMatrix D R).det = (digraphLapMatrix (D.deleteArc v u) R).det +
        (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v}).det -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (principalSubmatrix (digraphLapMatrix D R) C.verts).det := by
  rw [← digraphLinearCombMatrix_one_neg_one, ← digraphLinearCombMatrix_one_neg_one,
    det_digraphLinearCombMatrix_deleteArc hloop (1 : R) (-1) harc, one_mul, sub_eq_add_neg]
  congr 1; exact sum_neg_one_pow_sub_one_eq_neg _ _
/-- Directed determinant vertex-expansion recursion for `digraphSignlessLapMatrix D R`. -/
theorem det_digraphSignlessLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    (digraphSignlessLapMatrix D R).det =
      (D.outDegree v : R) * (principalSubmatrix (digraphSignlessLapMatrix D R) {v}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), (-1 : R) ^ (C.length - 1) *
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).det := by
  rw [← digraphLinearCombMatrix_one_one,
    det_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v]
  simp only [one_mul, one_pow, mul_one]
/-- Directed determinant arc-deletion recursion for `digraphSignlessLapMatrix D R`. -/
theorem det_digraphSignlessLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (digraphSignlessLapMatrix D R).det = (digraphSignlessLapMatrix (D.deleteArc v u) R).det +
        (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u), (-1 : R) ^ (C.length - 1) *
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).det := by
  rw [← digraphLinearCombMatrix_one_one, ← digraphLinearCombMatrix_one_one,
    det_digraphLinearCombMatrix_deleteArc hloop (1 : R) 1 harc]
  simp only [one_mul, one_pow, mul_one]
/-- Directed determinant vertex-expansion recursion for `D.adjMatrix R`. -/
theorem det_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (D.adjMatrix R).det = ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ (C.length - 1) * (principalSubmatrix (D.adjMatrix R) C.verts).det := by
  rw [← digraphLinearCombMatrix_zero_one,
    det_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v]
  simp only [zero_mul, zero_add, one_pow, mul_one]
/-- Directed determinant arc-deletion recursion for `D.adjMatrix R`. -/
theorem det_digraphAdjMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (D.adjMatrix R).det = ((D.deleteArc v u).adjMatrix R).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R) ^ (C.length - 1) * (principalSubmatrix (D.adjMatrix R) C.verts).det := by
  rw [← digraphLinearCombMatrix_zero_one, ← digraphLinearCombMatrix_zero_one,
    det_digraphLinearCombMatrix_deleteArc hloop (0 : R) 1 harc]
  simp only [zero_mul, add_zero, one_pow, mul_one]
/-- Directed determinant vertex-expansion recursion for `digraphAAlphaMatrix D α`. -/
theorem det_digraphAAlphaMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (α : R)
    (v : V) :
    (digraphAAlphaMatrix D α).det =
      α * D.outDegree v * (principalSubmatrix (digraphAAlphaMatrix D α) {v}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ (C.length - 1) * (1 - α) ^ C.length *
          (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).det :=
  (digraphAAlphaMatrix_def D α).symm ▸
    det_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v
/-- Directed determinant arc-deletion recursion for `digraphAAlphaMatrix D α`. -/
theorem det_digraphAAlphaMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) (α : R)
    {v u : V} (harc : D.Adj v u) :
    (digraphAAlphaMatrix D α).det = (digraphAAlphaMatrix (D.deleteArc v u) α).det +
        α * (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R) ^ (C.length - 1) * (1 - α) ^ C.length *
          (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).det := by
  simpa only [← digraphAAlphaMatrix_def] using
    det_digraphLinearCombMatrix_deleteArc hloop α (1 - α) harc
/-- Directed permanent vertex-expansion recursion for `digraphLapMatrix D R`. -/
theorem permanent_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (digraphLapMatrix D R).permanent =
      (D.outDegree v : R) * (principalSubmatrix (digraphLapMatrix D R) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ C.length * (principalSubmatrix (digraphLapMatrix D R) C.verts).permanent := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    permanent_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v, one_mul]
/-- Directed permanent arc-deletion recursion for `digraphLapMatrix D R`. -/
theorem permanent_digraphLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (digraphLapMatrix D R).permanent = (digraphLapMatrix (D.deleteArc v u) R).permanent +
        (principalSubmatrix (digraphLapMatrix (D.deleteArc v u) R) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (-1 : R) ^ C.length * (principalSubmatrix (digraphLapMatrix D R) C.verts).permanent := by
  rw [← digraphLinearCombMatrix_one_neg_one, ← digraphLinearCombMatrix_one_neg_one,
    permanent_digraphLinearCombMatrix_deleteArc hloop (1 : R) (-1) harc, one_mul]
/-- Directed permanent vertex-expansion recursion for `digraphSignlessLapMatrix D R`. -/
theorem permanent_digraphSignlessLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    (digraphSignlessLapMatrix D R).permanent =
      (D.outDegree v : R) * (principalSubmatrix (digraphSignlessLapMatrix D R) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).permanent := by
  rw [← digraphLinearCombMatrix_one_one,
    permanent_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v]
  simp only [one_mul, one_pow]
/-- Directed permanent arc-deletion recursion for `digraphSignlessLapMatrix D R`. -/
theorem permanent_digraphSignlessLapMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless)
    {v u : V} (harc : D.Adj v u) :
    (digraphSignlessLapMatrix D R).permanent =
      (digraphSignlessLapMatrix (D.deleteArc v u) R).permanent +
        (principalSubmatrix (digraphSignlessLapMatrix (D.deleteArc v u) R) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).permanent := by
  rw [← digraphLinearCombMatrix_one_one, ← digraphLinearCombMatrix_one_one,
    permanent_digraphLinearCombMatrix_deleteArc hloop (1 : R) 1 harc]
  simp only [one_mul, one_pow]
/-- Directed permanent vertex-expansion recursion for `D.adjMatrix R`. -/
theorem permanent_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (D.adjMatrix R).permanent = ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (D.adjMatrix R) C.verts).permanent := by
  rw [← digraphLinearCombMatrix_zero_one,
    permanent_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v]
  simp only [zero_mul, zero_add, one_pow, one_mul]
/-- Directed permanent arc-deletion recursion for `D.adjMatrix R`. -/
theorem permanent_digraphAdjMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) {v u : V}
    (harc : D.Adj v u) :
    (D.adjMatrix R).permanent = ((D.deleteArc v u).adjMatrix R).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (principalSubmatrix (D.adjMatrix R) C.verts).permanent := by
  rw [← digraphLinearCombMatrix_zero_one, ← digraphLinearCombMatrix_zero_one,
    permanent_digraphLinearCombMatrix_deleteArc hloop (0 : R) 1 harc]
  simp only [zero_mul, add_zero, one_pow, one_mul]
/-- Directed permanent vertex-expansion recursion for `digraphAAlphaMatrix D α`. -/
theorem permanent_digraphAAlphaMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (α : R) (v : V) :
    (digraphAAlphaMatrix D α).permanent =
      α * D.outDegree v * (principalSubmatrix (digraphAAlphaMatrix D α) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (1 - α) ^ C.length * (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).permanent :=
  (digraphAAlphaMatrix_def D α).symm ▸
    permanent_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v
/-- Directed permanent arc-deletion recursion for `digraphAAlphaMatrix D α`. -/
theorem permanent_digraphAAlphaMatrix_deleteArc {D : Digraph V} (hloop : D.IsLoopless) (α : R)
    {v u : V} (harc : D.Adj v u) :
    (digraphAAlphaMatrix D α).permanent = (digraphAAlphaMatrix (D.deleteArc v u) α).permanent +
        α * (principalSubmatrix (digraphAAlphaMatrix (D.deleteArc v u) α) {v}).permanent +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ C.hasArc v u),
        (1 - α) ^ C.length * (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).permanent := by
  simpa only [← digraphAAlphaMatrix_def] using
    permanent_digraphLinearCombMatrix_deleteArc hloop α (1 - α) harc

end DirectedBoundarySpecializations

section DirectedSecondImmanantSpecializations

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Directed second hook immanantal polynomial vertex-expansion formula for
`digraphLinearCombMatrix D β γ`. -/
theorem hookImmanantPoly_two_digraphLinearCombMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (β γ : R) (v : V) :
    hookImmanantPoly 2 (digraphLinearCombMatrix D β γ) = ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (β * D.outDegree w)) *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) {w}).charpoly +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), Polynomial.C (γ ^ C.length) *
        (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).charpoly := by
  have : Nonempty V := ⟨v⟩
  rw [hookImmanantPoly_two_eq_charpoly, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    digraphLinearCombMatrix_apply_eq hloop,
    charpoly_digraphLinearCombMatrix_expand_vertex hloop β γ v]
  have hsum : ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (digraphLinearCombMatrix D β γ w w)) *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) {w}).charpoly =
      ∑ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (β * D.outDegree w)) *
        (principalSubmatrix (digraphLinearCombMatrix D β γ) {w}).charpoly :=
    Finset.sum_congr rfl fun w _ ↦ by rw [digraphLinearCombMatrix_apply_eq hloop]
  rw [hsum]; ring
/-- Directed second hook immanant vertex-expansion formula for `digraphLinearCombMatrix D β γ`. -/
theorem hookImmanant_two_digraphLinearCombMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (β γ : R) (v : V) :
    hookImmanant 2 (digraphLinearCombMatrix D β γ) = ∑ w ∈ Finset.univ.erase v,
        (β * D.outDegree w) * (principalSubmatrix (digraphLinearCombMatrix D β γ) {w}).det -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ (C.length - 1) * γ ^ C.length *
          (principalSubmatrix (digraphLinearCombMatrix D β γ) C.verts).det := by
  have : Nonempty V := ⟨v⟩
  rw [hookImmanant_two_eq_principalSubmatrix,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    digraphLinearCombMatrix_apply_eq hloop,
    det_digraphLinearCombMatrix_expand_vertex hloop β γ v]
  have hsum : ∑ w ∈ Finset.univ.erase v, digraphLinearCombMatrix D β γ w w *
        (principalSubmatrix (digraphLinearCombMatrix D β γ) {w}).det =
      ∑ w ∈ Finset.univ.erase v, (β * D.outDegree w) *
        (principalSubmatrix (digraphLinearCombMatrix D β γ) {w}).det :=
    Finset.sum_congr rfl fun w _ ↦ by rw [digraphLinearCombMatrix_apply_eq hloop]
  rw [hsum]; ring
/-- Directed second hook immanantal polynomial vertex-expansion for `digraphLapMatrix D R`. -/
theorem hookImmanantPoly_two_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    hookImmanantPoly 2 (digraphLapMatrix D R) = ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (D.outDegree w : R)) *
          (principalSubmatrix (digraphLapMatrix D R) {w}).charpoly +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R[X]) ^ C.length * (principalSubmatrix (digraphLapMatrix D R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_one_neg_one,
    hookImmanantPoly_two_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v]
  simp only [one_mul, map_pow, map_neg, map_one]
/-- Directed second hook immanant vertex-expansion formula for `digraphLapMatrix D R`. -/
theorem hookImmanant_two_digraphLapMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    hookImmanant 2 (digraphLapMatrix D R) = ∑ w ∈ Finset.univ.erase v,
        (D.outDegree w : R) * (principalSubmatrix (digraphLapMatrix D R) {w}).det +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (digraphLapMatrix D R) C.verts).det := by
  have h := hookImmanant_two_digraphLinearCombMatrix_expand_vertex hloop (1 : R) (-1) v
  rw [digraphLinearCombMatrix_one_neg_one] at h; rw [h, sub_eq_add_neg]; congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by rw [one_mul]
  · exact neg_sum_neg_one_pow_sub_one _ _
/-- Directed second hook immanantal polynomial vertex-expansion for
`digraphSignlessLapMatrix D R`. -/
theorem hookImmanantPoly_two_digraphSignlessLapMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (v : V) :
    hookImmanantPoly 2 (digraphSignlessLapMatrix D R) = ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (D.outDegree w : R)) *
          (principalSubmatrix (digraphSignlessLapMatrix D R) {w}).charpoly +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_one_one,
    hookImmanantPoly_two_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v]
  simp only [one_mul, one_pow, map_one]
/-- Directed second hook immanant vertex-expansion formula for `digraphSignlessLapMatrix D R`. -/
theorem hookImmanant_two_digraphSignlessLapMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (v : V) :
    hookImmanant 2 (digraphSignlessLapMatrix D R) = ∑ w ∈ Finset.univ.erase v,
        (D.outDegree w : R) * (principalSubmatrix (digraphSignlessLapMatrix D R) {w}).det -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), (-1 : R) ^ (C.length - 1) *
        (principalSubmatrix (digraphSignlessLapMatrix D R) C.verts).det := by
  rw [← digraphLinearCombMatrix_one_one,
    hookImmanant_two_digraphLinearCombMatrix_expand_vertex hloop (1 : R) 1 v]
  simp only [one_mul, one_pow, mul_one]
/-- Directed second hook immanantal polynomial vertex-expansion formula for `D.adjMatrix R`. -/
theorem hookImmanantPoly_two_digraphAdjMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (v : V) :
    hookImmanantPoly 2 (D.adjMatrix R) = ∑ w ∈ Finset.univ.erase v,
        Polynomial.X * (principalSubmatrix (D.adjMatrix R) {w}).charpoly +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (principalSubmatrix (D.adjMatrix R) C.verts).charpoly := by
  rw [← digraphLinearCombMatrix_zero_one,
    hookImmanantPoly_two_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v]
  simp only [zero_mul, map_zero, sub_zero, one_pow, map_one, one_mul]
/-- Directed second hook immanant vertex-expansion formula for `D.adjMatrix R`. -/
theorem hookImmanant_two_digraphAdjMatrix_expand_vertex {D : Digraph V} (hloop : D.IsLoopless)
    (v : V) :
    hookImmanant 2 (D.adjMatrix R) =
      -∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ (C.length - 1) * (principalSubmatrix (D.adjMatrix R) C.verts).det := by
  rw [← digraphLinearCombMatrix_zero_one,
    hookImmanant_two_digraphLinearCombMatrix_expand_vertex hloop (0 : R) 1 v]
  simp only [zero_mul, Finset.sum_const_zero, one_pow, mul_one, zero_sub]
/-- Directed second hook immanantal polynomial vertex-expansion for `digraphAAlphaMatrix D α`. -/
theorem hookImmanantPoly_two_digraphAAlphaMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (α : R) (v : V) :
    hookImmanantPoly 2 (digraphAAlphaMatrix D α) = ∑ w ∈ Finset.univ.erase v,
        (Polynomial.X - Polynomial.C (α * D.outDegree w)) *
          (principalSubmatrix (digraphAAlphaMatrix D α) {w}).charpoly +
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts), Polynomial.C ((1 - α) ^ C.length) *
        (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).charpoly :=
  (digraphAAlphaMatrix_def D α).symm ▸
    hookImmanantPoly_two_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v
/-- Directed second hook immanant vertex-expansion formula for `digraphAAlphaMatrix D α`. -/
theorem hookImmanant_two_digraphAAlphaMatrix_expand_vertex {D : Digraph V}
    (hloop : D.IsLoopless) (α : R) (v : V) :
    hookImmanant 2 (digraphAAlphaMatrix D α) = ∑ w ∈ Finset.univ.erase v,
        (α * D.outDegree w) * (principalSubmatrix (digraphAAlphaMatrix D α) {w}).det -
      ∑ C ∈ (allDirectedCycles D).filter (fun C ↦ v ∈ C.verts),
        (-1 : R) ^ (C.length - 1) * (1 - α) ^ C.length *
          (principalSubmatrix (digraphAAlphaMatrix D α) C.verts).det :=
  (digraphAAlphaMatrix_def D α).symm ▸
    hookImmanant_two_digraphLinearCombMatrix_expand_vertex hloop α (1 - α) v

end DirectedSecondImmanantSpecializations

end Papers.arxiv_2508_17743
