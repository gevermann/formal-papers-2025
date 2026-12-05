module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2504_04233.FloodPolynomial

/-!
# Parallel Path Property, Path Graphs, and Fibonacci Flood Polynomials

Formalizes the Section 4.1 parallel-path obstructions (`\label{parallel path empty column}`,
border-row corollary, `\label{2 column gap parallel paths}`, parallel path property) and all of
Section 4.1.1 (`\label{Pn}`): the characterization of flooding cascade sets of
`SimpleGraph.pathGraph n`, the recurrence $F_{P_{n+2}}(x) = x F_{P_{n+1}}(x) + x F_{P_n}(x)$,
evaluation at `1` giving Fibonacci numbers `Nat.fib n`, and identification with the Fibonacci
polynomials `floodFibPoly n` defined via `LinearRecurrence.lucasU Polynomial.X (-Polynomial.X) n`.

## Main declarations

- **Grid slices and path isomorphism**: `Papers.«arxiv-2504.04233».rectGridOneIsoPathGraph`,
  `gridCol`, `gridRow`, `image_rectGridSwapIso_gridRow`.
- **Parallel path property**: `first_gridCol_inter_nonempty_of_isFloodingCascadeSet`,
  `last_gridCol_inter_nonempty_of_isFloodingCascadeSet`,
  `border_gridCol_inter_nonempty_of_isFloodingCascadeSet`,
  `border_gridRow_inter_nonempty_of_isFloodingCascadeSet`,
  `consecutive_gridCol_inter_nonempty_of_isFloodingCascadeSet`,
  `HasParallelPathProperty`, `hasParallelPathProperty_iff_interior`,
  `hasParallelPathProperty_of_isFloodingCascadeSet`.
- **Path graphs and Fibonacci flood polynomials**: `HasPathFloodProperty`,
  `isFloodingCascadeSet_pathGraph_iff`, `isFloodingCascadeSet_rectGridGraph_one_iff`,
  `floodPolynomial_pathGraph_one`, `floodPolynomial_pathGraph_two`,
  `floodPolynomial_pathGraph_add_two`, `floodPolynomial_pathGraph_rec`, `floodFibPoly`,
  `floodPolynomial_pathGraph_eq_floodFibPoly`, `eval_one_floodPolynomial_pathGraph`,
  `card_floodFinsets_pathGraph`, `coeff_floodFibPoly_eq_floodCount_pathGraph`.

## Source correspondence

Formalizes Section 4.1 (up to Section 4.1.1 `\label{Pn}`) of `arXiv:2504.04233`
(`main.tex`), including `\label{parallel path empty column}`,
`\label{2 column gap parallel paths}`, `\label{PPP Path}`, `\label{path polynomial}`,
`\label{fibonacci numbers}`, and `\label{fibonacci polynomial}`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

open Combinatorics.Grid SimpleGraph

section GridSlices

/-- Canonical graph isomorphism between `Combinatorics.Grid.rectGridGraph 1 n` and
`SimpleGraph.pathGraph n` projecting onto the column coordinate. -/
def rectGridOneIsoPathGraph (n : ℕ) : rectGridGraph 1 n ≃g pathGraph n where
  toEquiv :=
    { toFun := Prod.snd
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨i, _⟩ ↦ Prod.ext (Fin.eq_zero i).symm rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    rw [Equiv.coe_fn_mk, pathGraph_adj, rectGridGraph_adj_iff]
    have hu : u.1 = 0 := Fin.eq_zero u.1
    have hv : v.1 = 0 := Fin.eq_zero v.1
    have hlt1 : (u.1 : ℕ) < 1 := u.1.isLt
    have hlt2 : (v.1 : ℕ) < 1 := v.1.isLt
    exact ⟨fun h ↦ Or.inl ⟨hu.trans hv.symm, h⟩, fun h ↦ h.elim And.right fun ⟨_, hc⟩ ↦ by omega⟩

lemma rectGridOneIsoPathGraph_def (n : ℕ) :
    (rectGridOneIsoPathGraph n : Fin 1 × Fin n → Fin n) = Prod.snd := rfl

@[simp, grind =] lemma rectGridOneIsoPathGraph_apply {n : ℕ} (u : Fin 1 × Fin n) :
    rectGridOneIsoPathGraph n u = u.2 := rfl

@[simp, grind =] lemma rectGridOneIsoPathGraph_symm_apply {n : ℕ} (j : Fin n) :
    (rectGridOneIsoPathGraph n).symm j = (0, j) := rfl

/-- Column `j` of the $m \times n$ grid $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def gridCol (m : ℕ) {n : ℕ} (j : Fin n) : Set (Fin m × Fin n) := {v | v.2 = j}

lemma gridCol_def (m : ℕ) {n : ℕ} (j : Fin n) : gridCol m j = {v | v.2 = j} := rfl

@[simp, grind =] lemma mem_gridCol {m n : ℕ} {j : Fin n} {v : Fin m × Fin n} :
    v ∈ gridCol m j ↔ v.2 = j := Iff.rfl

/-- Row `i` of the $m \times n$ grid $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
def gridRow {m : ℕ} (n : ℕ) (i : Fin m) : Set (Fin m × Fin n) := {v | v.1 = i}

lemma gridRow_def {m : ℕ} (n : ℕ) (i : Fin m) : gridRow n i = {v | v.1 = i} := rfl

@[simp, grind =] lemma mem_gridRow {m n : ℕ} {i : Fin m} {v : Fin m × Fin n} :
    v ∈ gridRow n i ↔ v.1 = i := Iff.rfl

@[simp] lemma image_rectGridSwapIso_gridRow {m n : ℕ} (i : Fin m) :
    rectGridSwapIso m n '' gridRow n i = gridCol n i := by
  ext ⟨j, k⟩; simp only [Set.mem_image, mem_gridRow, rectGridSwapIso_apply, mem_gridCol]
  exact ⟨fun ⟨_, hu1, hus⟩ ↦ (congrArg Prod.snd hus).symm.trans hu1, fun hk ↦ ⟨(k, j), hk, rfl⟩⟩

end GridSlices

section FloodFibPoly

/-- The path-flood Fibonacci polynomial sequence $f_n(x) \in \mathbb{Z}[x]$ defined via
`LinearRecurrence.lucasU Polynomial.X (-Polynomial.X) n`, satisfying $f_0(x) = 0$,
$f_1(x) = x$, and $f_{n + 2}(x) = x f_{n + 1}(x) + x f_n(x)$. -/
noncomputable def floodFibPoly (n : ℕ) : Polynomial ℤ :=
  Polynomial.X * LinearRecurrence.lucasU Polynomial.X (-Polynomial.X) n

lemma floodFibPoly_def (n : ℕ) :
    floodFibPoly n = Polynomial.X * LinearRecurrence.lucasU Polynomial.X (-Polynomial.X) n := rfl

@[simp] lemma floodFibPoly_zero : floodFibPoly 0 = 0 := by simp [floodFibPoly_def]

@[simp] lemma floodFibPoly_one : floodFibPoly 1 = Polynomial.X := by simp [floodFibPoly_def]

@[simp] lemma floodFibPoly_add_two (n : ℕ) :
    floodFibPoly (n + 2) = Polynomial.X * floodFibPoly (n + 1) + Polynomial.X * floodFibPoly n := by
  simp only [floodFibPoly_def, LinearRecurrence.lucasU_add_two]; ring

lemma floodFibPoly_two : floodFibPoly 2 = Polynomial.X ^ 2 := by simp [sq]

/-- Evaluating `floodFibPoly n` at `1` yields the `n`th Fibonacci number `Nat.fib n`. -/
@[simp] theorem eval_one_floodFibPoly (n : ℕ) : (floodFibPoly n).eval 1 = (Nat.fib n : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [floodFibPoly_add_two, Nat.fib_add_two]
      simp [ih (n + 1) (by omega), ih n (by omega), add_comm]

end FloodFibPoly

section ParallelPathProperty

private lemma rectGridGraph_adj_of_col_ne {m n : ℕ} {x u : Fin m × Fin n}
    (hadj : (rectGridGraph m n).Adj x u) (hne : u.2 ≠ x.2) :
    x.1 = u.1 ∧ ((x.2 : ℕ) + 1 = u.2 ∨ (u.2 : ℕ) + 1 = x.2) := by
  rcases rectGridGraph_adj_iff.mp hadj with ⟨h1, h2⟩ | ⟨h2, _⟩
  · exact ⟨h1, h2⟩
  · exact absurd h2.symm hne

/-- Every flooding cascade set of `rectGridGraph m n` (`1 ≤ m`, `1 ≤ n`) intersects the
leftmost column. -/
theorem first_gridCol_inter_nonempty_of_isFloodingCascadeSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {C : Set (Fin m × Fin n)} (hC : IsFloodingCascadeSet (rectGridGraph m n) C) :
    (gridCol m ⟨0, hn⟩ ∩ C).Nonempty := by
  rw [Set.inter_comm, ← Set.not_disjoint_iff_nonempty_inter]; intro hdisj
  refine not_isFloodingCascadeSet_of_disjoint_unstable ⟨(⟨0, hm⟩, ⟨0, hn⟩), rfl⟩ hdisj
    (fun x hx u hu w hw ↦ ?_) hC
  have hx2 : (x.2 : ℕ) = 0 := congrArg Fin.val hx
  obtain ⟨hu1, hu2⟩ := rectGridGraph_adj_of_col_ne hu.1 fun h ↦ hu.2 (h.trans hx)
  obtain ⟨hw1, hw2⟩ := rectGridGraph_adj_of_col_ne hw.1 fun h ↦ hw.2 (h.trans hx)
  exact Prod.ext (hu1.symm.trans hw1) (Fin.ext (by omega))

/-- Every flooding cascade set of `rectGridGraph m n` (`1 ≤ m`, `1 ≤ n`) intersects the
rightmost column. -/
theorem last_gridCol_inter_nonempty_of_isFloodingCascadeSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {C : Set (Fin m × Fin n)} (hC : IsFloodingCascadeSet (rectGridGraph m n) C) :
    (gridCol m ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∩ C).Nonempty := by
  rw [Set.inter_comm, ← Set.not_disjoint_iff_nonempty_inter]; intro hdisj
  refine not_isFloodingCascadeSet_of_disjoint_unstable
    ⟨(⟨0, hm⟩, ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩), rfl⟩ hdisj (fun x hx u hu w hw ↦ ?_) hC
  have hx2 : (x.2 : ℕ) = n - 1 := congrArg Fin.val hx
  obtain ⟨hu1, hu2⟩ := rectGridGraph_adj_of_col_ne hu.1 fun h ↦ hu.2 (h.trans hx)
  obtain ⟨hw1, hw2⟩ := rectGridGraph_adj_of_col_ne hw.1 fun h ↦ hw.2 (h.trans hx)
  exact Prod.ext (hu1.symm.trans hw1) (Fin.ext (by omega))

/-- Every flooding cascade set of `rectGridGraph m n` (`1 ≤ m`, `1 ≤ n`) intersects both border
columns. -/
theorem border_gridCol_inter_nonempty_of_isFloodingCascadeSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {C : Set (Fin m × Fin n)} (hC : IsFloodingCascadeSet (rectGridGraph m n) C) :
    (gridCol m ⟨0, hn⟩ ∩ C).Nonempty ∧
      (gridCol m ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∩ C).Nonempty :=
  ⟨first_gridCol_inter_nonempty_of_isFloodingCascadeSet hm hn hC,
   last_gridCol_inter_nonempty_of_isFloodingCascadeSet hm hn hC⟩

/-- Every flooding cascade set of `rectGridGraph m n` (`1 ≤ m`, `1 ≤ n`) intersects both the
top row and the bottom row. -/
theorem border_gridRow_inter_nonempty_of_isFloodingCascadeSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {C : Set (Fin m × Fin n)} (hC : IsFloodingCascadeSet (rectGridGraph m n) C) :
    (gridRow n ⟨0, hm⟩ ∩ C).Nonempty ∧
      (gridRow n ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∩ C).Nonempty := by
  have himg := (iso_isFloodingCascadeSet_image_iff (rectGridSwapIso m n) C).mpr hC
  obtain ⟨h0, hm1⟩ := border_gridCol_inter_nonempty_of_isFloodingCascadeSet hn hm himg
  rw [← image_rectGridSwapIso_gridRow, ← Set.image_inter (rectGridSwapIso m n).injective] at h0 hm1
  exact ⟨h0.of_image, hm1.of_image⟩

/-- Every flooding cascade set of `rectGridGraph m n` (`1 ≤ m`) intersects every pair of
consecutive columns `l` and `l + 1` (`l + 1 < n`). -/
theorem consecutive_gridCol_inter_nonempty_of_isFloodingCascadeSet {m n : ℕ} (hm : 1 ≤ m)
    {l : ℕ} (hl : l + 1 < n) {C : Set (Fin m × Fin n)}
    (hC : IsFloodingCascadeSet (rectGridGraph m n) C) :
    ((gridCol m ⟨l, Nat.lt_of_succ_lt hl⟩ ∪ gridCol m ⟨l + 1, hl⟩) ∩ C).Nonempty := by
  rw [Set.inter_comm, ← Set.not_disjoint_iff_nonempty_inter]; intro hdisj
  refine not_isFloodingCascadeSet_of_disjoint_unstable
    ⟨(⟨0, hm⟩, ⟨l, Nat.lt_of_succ_lt hl⟩), Or.inl rfl⟩ hdisj (fun x hx u hu w hw ↦ ?_) hC
  have hx2 : (x.2 : ℕ) = l ∨ (x.2 : ℕ) = l + 1 :=
    hx.elim (fun h ↦ Or.inl (congrArg Fin.val h)) (fun h ↦ Or.inr (congrArg Fin.val h))
  have hu_ne : (u.2 : ℕ) ≠ l ∧ (u.2 : ℕ) ≠ l + 1 :=
    ⟨fun h ↦ hu.2 (Or.inl (Fin.ext h)), fun h ↦ hu.2 (Or.inr (Fin.ext h))⟩
  have hw_ne : (w.2 : ℕ) ≠ l ∧ (w.2 : ℕ) ≠ l + 1 :=
    ⟨fun h ↦ hw.2 (Or.inl (Fin.ext h)), fun h ↦ hw.2 (Or.inr (Fin.ext h))⟩
  obtain ⟨hu1, hu2⟩ := rectGridGraph_adj_of_col_ne hu.1 fun h ↦ by
    have : (u.2 : ℕ) = (x.2 : ℕ) := congrArg Fin.val h; omega
  obtain ⟨hw1, hw2⟩ := rectGridGraph_adj_of_col_ne hw.1 fun h ↦ by
    have : (w.2 : ℕ) = (x.2 : ℕ) := congrArg Fin.val h; omega
  exact Prod.ext (hu1.symm.trans hw1) (Fin.ext (by omega))

/-- The parallel path property on a vertex subset `C` of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$:
whenever `1 ≤ n`, `C` intersects both border columns, and `C` intersects every consecutive column
pair `l` and `l + 1` (`l + 1 < n`). -/
def HasParallelPathProperty {m n : ℕ} (C : Set (Fin m × Fin n)) : Prop :=
  (∀ hn : 1 ≤ n,
    (gridCol m ⟨0, hn⟩ ∩ C).Nonempty ∧
      (gridCol m ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∩ C).Nonempty) ∧
    ∀ (l : ℕ) (hl : l + 1 < n),
      ((gridCol m ⟨l, Nat.lt_of_succ_lt hl⟩ ∪ gridCol m ⟨l + 1, hl⟩) ∩ C).Nonempty

lemma hasParallelPathProperty_def {m n : ℕ} (C : Set (Fin m × Fin n)) :
    HasParallelPathProperty C =
      ((∀ hn : 1 ≤ n,
        (gridCol m ⟨0, hn⟩ ∩ C).Nonempty ∧
          (gridCol m ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∩ C).Nonempty) ∧
        ∀ (l : ℕ) (hl : l + 1 < n),
          ((gridCol m ⟨l, Nat.lt_of_succ_lt hl⟩ ∪ gridCol m ⟨l + 1, hl⟩) ∩ C).Nonempty) := rfl

@[grind =] lemma hasParallelPathProperty_iff {m n : ℕ} {C : Set (Fin m × Fin n)} :
    HasParallelPathProperty C ↔
      (∀ hn : 1 ≤ n,
        (gridCol m ⟨0, hn⟩ ∩ C).Nonempty ∧
          (gridCol m ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∩ C).Nonempty) ∧
        ∀ (l : ℕ) (hl : l + 1 < n),
          ((gridCol m ⟨l, Nat.lt_of_succ_lt hl⟩ ∪ gridCol m ⟨l + 1, hl⟩) ∩ C).Nonempty := Iff.rfl

/-- Equivalent formulation of `HasParallelPathProperty` restricting the consecutive column
condition to interior indices `0 < l` with `l + 1 < n`. -/
theorem hasParallelPathProperty_iff_interior {m n : ℕ} {C : Set (Fin m × Fin n)} :
    HasParallelPathProperty C ↔
      (∀ hn : 1 ≤ n,
        (gridCol m ⟨0, hn⟩ ∩ C).Nonempty ∧
          (gridCol m ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∩ C).Nonempty) ∧
        ∀ (l : ℕ), 0 < l → ∀ (hl : l + 1 < n),
          ((gridCol m ⟨l, Nat.lt_of_succ_lt hl⟩ ∪ gridCol m ⟨l + 1, hl⟩) ∩ C).Nonempty := by
  rw [hasParallelPathProperty_iff]
  refine and_congr_right fun hborder ↦ ⟨fun h l _ hl ↦ h l hl, fun h l hl ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · obtain ⟨v, hv⟩ := (hborder (by omega)).1; exact ⟨v, Or.inl hv.1, hv.2⟩
  · exact h l hl0 hl

/-- Every flooding cascade set of `rectGridGraph m n` (`1 ≤ m`) satisfies
`HasParallelPathProperty`. -/
theorem hasParallelPathProperty_of_isFloodingCascadeSet {m n : ℕ} (hm : 1 ≤ m)
    {C : Set (Fin m × Fin n)} (hC : IsFloodingCascadeSet (rectGridGraph m n) C) :
    HasParallelPathProperty C :=
  ⟨fun hn ↦ border_gridCol_inter_nonempty_of_isFloodingCascadeSet hm hn hC,
   fun _ hl ↦ consecutive_gridCol_inter_nonempty_of_isFloodingCascadeSet hm hl hC⟩

end ParallelPathProperty

section PathGraphs

/-- The parallel path flooding condition directly on vertices of `SimpleGraph.pathGraph n`:
whenever `1 ≤ n`, both endpoints belong to `C`, and every consecutive pair `{i, i + 1}` intersects
`C`. -/
def HasPathFloodProperty {n : ℕ} (C : Set (Fin n)) : Prop :=
  (∀ hn : 1 ≤ n, ⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
    ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C

lemma hasPathFloodProperty_def {n : ℕ} (C : Set (Fin n)) :
    HasPathFloodProperty C =
      ((∀ hn : 1 ≤ n, ⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C) := rfl

@[grind =] lemma hasPathFloodProperty_iff {n : ℕ} {C : Set (Fin n)} :
    HasPathFloodProperty C ↔
      (∀ hn : 1 ≤ n, ⟨0, hn⟩ ∈ C ∧ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∈ C) ∧
        ∀ (i : ℕ) (hi : i + 1 < n), ⟨i, Nat.lt_of_succ_lt hi⟩ ∈ C ∨ ⟨i + 1, hi⟩ ∈ C := Iff.rfl

private lemma gridCol_one_inter_nonempty_iff {n : ℕ} (j : Fin n) (C : Set (Fin 1 × Fin n)) :
    (gridCol 1 j ∩ C).Nonempty ↔ (0, j) ∈ C :=
  ⟨fun ⟨⟨i, k⟩, hj, hC⟩ ↦ by rw [← Fin.eq_zero i, ← (hj : k = j)]; exact hC,
   fun h ↦ ⟨(0, j), rfl, h⟩⟩

/-- Equivalence between `HasParallelPathProperty` on `Fin 1 × Fin n` and `HasPathFloodProperty`
under `rectGridOneIsoPathGraph`. -/
theorem hasParallelPathProperty_iff_hasPathFloodProperty {n : ℕ} (C : Set (Fin 1 × Fin n)) :
    HasParallelPathProperty C ↔ HasPathFloodProperty (rectGridOneIsoPathGraph n '' C) := by
  have himg : ∀ j : Fin n, j ∈ rectGridOneIsoPathGraph n '' C ↔ (0, j) ∈ C := fun j ↦
    ⟨fun ⟨⟨i, k⟩, hC, hk⟩ ↦ by rw [← Fin.eq_zero i, ← (hk : k = j)]; exact hC,
     fun h ↦ ⟨(0, j), h, rfl⟩⟩
  rw [hasParallelPathProperty_iff, hasPathFloodProperty_iff]
  refine and_congr (forall_congr' fun hn ↦ ?_) (forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_)
  · rw [gridCol_one_inter_nonempty_iff, gridCol_one_inter_nonempty_iff, himg, himg]
  · rw [Set.union_inter_distrib_right, Set.union_nonempty, gridCol_one_inter_nonempty_iff,
      gridCol_one_inter_nonempty_iff, himg, himg]

/-- A subset `C` of `Fin n` floods `SimpleGraph.pathGraph n` iff it satisfies
`HasPathFloodProperty`. -/
theorem isFloodingCascadeSet_pathGraph_iff {n : ℕ} {C : Set (Fin n)} :
    IsFloodingCascadeSet (pathGraph n) C ↔ HasPathFloodProperty C := by
  constructor
  · intro hC
    have hpre : IsFloodingCascadeSet (rectGridGraph 1 n)
        ((rectGridOneIsoPathGraph n).symm '' C) :=
      (iso_isFloodingCascadeSet_image_iff (rectGridOneIsoPathGraph n).symm C).mpr hC
    have hppp := (hasParallelPathProperty_iff_hasPathFloodProperty _).mp
      (hasParallelPathProperty_of_isFloodingCascadeSet le_rfl hpre)
    have heq : rectGridOneIsoPathGraph n '' ((rectGridOneIsoPathGraph n).symm '' C) = C := by
      ext j; simp
    rwa [heq] at hppp
  · intro hC
    rw [← isFloodingCascadeSet_cascadeStep_iff]
    suffices hstep : cascadeStep (pathGraph n) C = Set.univ by
      rw [hstep]; exact isFloodingCascadeSet_univ _
    ext x; simp only [Set.mem_univ, iff_true, mem_cascadeStep]
    by_cases hx : x ∈ C
    · exact Or.inl hx
    · right
      have hn : 1 ≤ n := by have := x.isLt; omega
      obtain ⟨h0, hn1⟩ := hC.1 hn
      have hx0 : (x : ℕ) ≠ 0 := fun h ↦ hx ((Fin.ext h : x = ⟨0, hn⟩) ▸ h0)
      have hxn : (x : ℕ) ≠ n - 1 :=
        fun h ↦ hx ((Fin.ext h : x = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ▸ hn1)
      have hxlt : (x : ℕ) + 1 < n := by have := x.isLt; omega
      let u : Fin n := ⟨(x : ℕ) - 1, by omega⟩
      let w : Fin n := ⟨(x : ℕ) + 1, hxlt⟩
      have hu : u ∈ C := (hC.2 ((x : ℕ) - 1) (by omega)).resolve_right fun h ↦
        hx ((Fin.ext (by dsimp; omega) : (⟨(x : ℕ) - 1 + 1, by omega⟩ : Fin n) = x) ▸ h)
      refine ⟨u, hu, w, (hC.2 x hxlt).resolve_left hx, fun h ↦ ?_,
        pathGraph_adj.mpr (Or.inr (by dsimp [u]; omega)), pathGraph_adj.mpr (Or.inl rfl)⟩
      have hv := congrArg Fin.val h; dsimp [u, w] at hv; omega

/-- A subset `C` of `Fin 1 × Fin n` floods `rectGridGraph 1 n` iff it satisfies
`HasParallelPathProperty`. -/
theorem isFloodingCascadeSet_rectGridGraph_one_iff {n : ℕ} {C : Set (Fin 1 × Fin n)} :
    IsFloodingCascadeSet (rectGridGraph 1 n) C ↔ HasParallelPathProperty C := by
  rw [← iso_isFloodingCascadeSet_image_iff (rectGridOneIsoPathGraph n),
    isFloodingCascadeSet_pathGraph_iff, hasParallelPathProperty_iff_hasPathFloodProperty]

/-- The flood polynomial of `SimpleGraph.pathGraph 1` is $x$. -/
theorem floodPolynomial_pathGraph_one :
    floodPolynomial (pathGraph 1) = Polynomial.X :=
  floodPolynomial_of_unique (pathGraph 1)

/-- The flood polynomial of `SimpleGraph.pathGraph 2` is $x^2$. -/
@[simp] theorem floodPolynomial_pathGraph_two :
    floodPolynomial (pathGraph 2) = Polynomial.X ^ 2 := by
  have hfin : floodFinsets (pathGraph 2) = {Finset.univ} := by
    ext C; simp only [mem_floodFinsets, isFloodingCascadeSet_pathGraph_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ Finset.eq_univ_of_forall fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨h0, h1⟩ := h.1 (by omega)
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
    · subst h; exact ⟨fun _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        fun _ _ ↦ Or.inl (Finset.mem_univ _)⟩
  rw [floodPolynomial_def, hfin, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]

private def gluePathLast {k m : ℕ} (hkm : k < m) (D : Finset (Fin k)) : Finset (Fin m) :=
  insert ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ (D.map (Fin.castLEEmb hkm.le))

private lemma card_gluePathLast {k m : ℕ} (hkm : k < m) (D : Finset (Fin k)) :
    (gluePathLast hkm D).card = D.card + 1 := by
  have hnot : ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∉ D.map (Fin.castLEEmb hkm.le) := by
    simp only [Finset.mem_map, Fin.castLEEmb_apply, not_exists, not_and]
    intro y _ hy; have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
  rw [gluePathLast, Finset.card_insert_of_notMem hnot, Finset.card_map]

private lemma mem_gluePathLast_lt {k m : ℕ} (hkm : k < m) {D : Finset (Fin k)} {i : ℕ}
    (hi : i < k) : (⟨i, by omega⟩ : Fin m) ∈ gluePathLast hkm D ↔ (⟨i, hi⟩ : Fin k) ∈ D := by
  rw [gluePathLast, Finset.mem_insert, Finset.mem_map]
  refine ⟨?_, fun h ↦ Or.inr ⟨⟨i, hi⟩, h, rfl⟩⟩
  rintro (hlast | ⟨y, hy, heq⟩)
  · have hv := congrArg Fin.val hlast; dsimp at hv; omega
  · exact (Fin.ext (by simpa using congrArg Fin.val heq) : y = ⟨i, hi⟩) ▸ hy

private lemma gluePathLast_injective {k m : ℕ} (hkm : k < m) :
    Function.Injective (gluePathLast hkm) := fun D₁ D₂ heq ↦ by
  ext ⟨i, hi⟩; rw [← mem_gluePathLast_lt hkm hi, heq, mem_gluePathLast_lt hkm hi]

/-- Second-order linear recurrence for the flood polynomial of `SimpleGraph.pathGraph`:
for all `n ≥ 1`, $F_{P_{n + 2}}(x) = x F_{P_{n + 1}}(x) + x F_{P_n}(x)$. -/
theorem floodPolynomial_pathGraph_add_two {n : ℕ} (hn : 1 ≤ n) :
    floodPolynomial (pathGraph (n + 2)) =
      Polynomial.X * floodPolynomial (pathGraph (n + 1)) +
        Polynomial.X * floodPolynomial (pathGraph n) := by
  classical
  let vPrev : Fin (n + 2) := ⟨n, by omega⟩
  let F := floodFinsets (pathGraph (n + 2))
  let F₁ := F.filter fun C : Finset (Fin (n + 2)) ↦ vPrev ∈ C
  let F₂ := F.filter fun C : Finset (Fin (n + 2)) ↦ vPrev ∉ C
  have hlt1 : n + 1 < n + 2 := by omega
  have hlt2 : n < n + 2 := by omega
  have himg1 : F₁ = (floodFinsets (pathGraph (n + 1))).image (gluePathLast hlt1) := by
    ext C; simp only [F₁, F, Finset.mem_filter, Finset.mem_image, mem_floodFinsets,
      isFloodingCascadeSet_pathGraph_iff, hasPathFloodProperty_iff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨hb, hcon⟩, hprev⟩
      refine ⟨Finset.univ.filter fun x : Fin (n + 1) ↦
          (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
        ⟨fun _ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb (by omega)).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩⟩,
          fun i hi ↦ by simpa using hcon i (by omega)⟩, ?_⟩
      ext ⟨i, hi⟩
      by_cases hil : i = n + 1
      · subst hil; have hlast : (⟨n + 1, hi⟩ : Fin (n + 2)) ∈ C := (hb (by omega)).2
        simp [gluePathLast, hlast]
      · rw [mem_gluePathLast_lt hlt1 (by omega)]; simp
    · rintro ⟨D, ⟨hb, hcon⟩, rfl⟩
      obtain ⟨h0, hn0⟩ := hb (by omega)
      refine ⟨⟨fun _ ↦ ⟨(mem_gluePathLast_lt hlt1 (by omega)).mpr h0, Finset.mem_insert_self _ _⟩,
          fun i hi ↦ ?_⟩, (mem_gluePathLast_lt hlt1 (by omega)).mpr hn0⟩
      by_cases hi1 : i + 1 < n + 1
      · exact (hcon i hi1).imp (mem_gluePathLast_lt hlt1 (by omega)).mpr
          (mem_gluePathLast_lt hlt1 hi1).mpr
      · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n + 1, hlt1⟩ := Fin.ext (by dsimp; omega)
        exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
  have himg2 : F₂ = (floodFinsets (pathGraph n)).image (gluePathLast hlt2) := by
    ext C; simp only [F₂, F, Finset.mem_filter, Finset.mem_image, mem_floodFinsets,
      isFloodingCascadeSet_pathGraph_iff, hasPathFloodProperty_iff, Finset.mem_coe]
    constructor
    · rintro ⟨⟨hb, hcon⟩, hnprev⟩
      have hn1 : (⟨n - 1, by omega⟩ : Fin (n + 2)) ∈ C :=
        (hcon (n - 1) (by omega)).resolve_right fun h ↦
          hnprev ((Fin.ext (by dsimp [vPrev]; omega) : ⟨n - 1 + 1, _⟩ = vPrev) ▸ h)
      refine ⟨Finset.univ.filter fun x : Fin n ↦
          (⟨x, by have := x.isLt; omega⟩ : Fin (n + 2)) ∈ C,
        ⟨fun _ ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb (by omega)).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn1⟩⟩,
          fun i hi ↦ by simpa using hcon i (by omega)⟩, ?_⟩
      ext ⟨i, hi⟩
      by_cases hil : i = n + 1
      · subst hil; have hlast : (⟨n + 1, hi⟩ : Fin (n + 2)) ∈ C := (hb (by omega)).2
        simp [gluePathLast, hlast]
      · by_cases hip : i = n
        · subst hip
          simp only [gluePathLast, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply]
          refine ⟨?_, fun hc ↦ (hnprev hc).elim⟩
          rintro (hlast | ⟨y, _, hy⟩)
          · have hv := congrArg Fin.val hlast; dsimp at hv; omega
          · have hv := congrArg Fin.val hy; dsimp at hv; have := y.isLt; omega
        · rw [mem_gluePathLast_lt hlt2 (by omega)]; simp
    · rintro ⟨D, ⟨hb, hcon⟩, rfl⟩
      obtain ⟨h0, hn1⟩ := hb hn
      refine ⟨⟨fun _ ↦ ⟨(mem_gluePathLast_lt hlt2 hn).mpr h0, Finset.mem_insert_self _ _⟩,
          fun i hi ↦ ?_⟩, ?_⟩
      · by_cases hi1 : i + 1 < n
        · exact (hcon i hi1).imp (mem_gluePathLast_lt hlt2 (by omega)).mpr
            (mem_gluePathLast_lt hlt2 hi1).mpr
        · by_cases hi2 : i + 1 = n
          · have heq : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (n + 2)) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            exact Or.inl (heq ▸ (mem_gluePathLast_lt hlt2 (by omega)).mpr hn1)
          · have heq : (⟨i + 1, hi⟩ : Fin (n + 2)) = ⟨n + 1, hlt1⟩ := Fin.ext (by dsimp; omega)
            exact Or.inr (heq ▸ Finset.mem_insert_self _ _)
      · simp only [gluePathLast, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply, not_or]
        refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [vPrev] at hv; omega, ?_⟩
        rintro ⟨y, _, hy⟩; have hv := congrArg Fin.val hy; dsimp [vPrev] at hv
        have := y.isLt; omega
  have hsum1 : ∑ C ∈ F₁, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * floodPolynomial (pathGraph (n + 1)) := by
    rw [himg1, Finset.sum_image fun _ _ _ _ h ↦ gluePathLast_injective hlt1 h,
      floodPolynomial_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_gluePathLast, pow_succ']
  have hsum2 : ∑ C ∈ F₂, (Polynomial.X : Polynomial ℤ) ^ C.card =
      Polynomial.X * floodPolynomial (pathGraph n) := by
    rw [himg2, Finset.sum_image fun _ _ _ _ h ↦ gluePathLast_injective hlt2 h,
      floodPolynomial_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [card_gluePathLast, pow_succ']
  rw [floodPolynomial_def,
    ← Finset.sum_filter_add_sum_filter_not F (fun C : Finset (Fin (n + 2)) ↦ vPrev ∈ C)]
  exact congrArg₂ (· + ·) hsum1 hsum2

/-- Subtraction-indexed recurrence $F_{P_n}(x) = x F_{P_{n - 1}}(x) + x F_{P_{n - 2}}(x)$ for
`3 ≤ n`. -/
theorem floodPolynomial_pathGraph_rec {n : ℕ} (hn : 3 ≤ n) :
    floodPolynomial (pathGraph n) =
      Polynomial.X * floodPolynomial (pathGraph (n - 1)) +
        Polynomial.X * floodPolynomial (pathGraph (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact floodPolynomial_pathGraph_add_two (n := k + 1) (by omega)

/-- For `1 ≤ n`, the flood polynomial of `SimpleGraph.pathGraph n` coincides with
`floodFibPoly n`. -/
theorem floodPolynomial_pathGraph_eq_floodFibPoly {n : ℕ} (hn : 1 ≤ n) :
    floodPolynomial (pathGraph n) = floodFibPoly n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · omega
    · simp
    · rw [floodPolynomial_pathGraph_two, floodFibPoly_two]
    · rw [floodPolynomial_pathGraph_add_two (by omega), floodFibPoly_add_two,
        ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega)]

/-- For `1 ≤ n`, evaluating `floodPolynomial (pathGraph n)` at `1` gives the `n`th Fibonacci
number `Nat.fib n`. -/
theorem eval_one_floodPolynomial_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (floodPolynomial (pathGraph n)).eval 1 = (Nat.fib n : ℤ) := by
  rw [floodPolynomial_pathGraph_eq_floodFibPoly hn, eval_one_floodFibPoly]

/-- For `1 ≤ n`, the number of flooding cascade finsets of `SimpleGraph.pathGraph n` equals
`Nat.fib n`. -/
theorem card_floodFinsets_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (floodFinsets (pathGraph n)).card = Nat.fib n := by
  have h := eval_one_floodPolynomial_pathGraph hn
  rw [eval_one_floodPolynomial] at h; exact Int.ofNat.inj h

/-- For `1 ≤ n`, the degree-`k` coefficient of `floodFibPoly n` equals the number of
`k`-element flooding cascade sets of `SimpleGraph.pathGraph n`. -/
theorem coeff_floodFibPoly_eq_floodCount_pathGraph {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (floodFibPoly n).coeff k = (floodCount (pathGraph n) k : ℤ) := by
  rw [← floodPolynomial_pathGraph_eq_floodFibPoly hn, coeff_floodPolynomial]

end PathGraphs

end Papers.arxiv_2504_04233
