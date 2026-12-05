module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Deterministic Graph-Step Operations and Degree Counts

Deterministic graph-level building blocks for the two duplication-divergence models with edge
deletion on `SimpleGraph (Fin n)`:

1. **Vertex degrees, degree sets, and degree-neighbor counts**: `vertexDegree`, `degreeSet`,
   `degreeCount`, `degNeighborCountOfVert`, `degNeighborSet`, and `degNeighborCount` defined via
   `Set.ncard` without decidability binders, with fiberwise moment identities
   `sum_range_mul_degreeCount`, `sum_degNeighborCountOfVert`, and
   `sum_range_mul_degNeighborCount`.
2. **Graph-step transformations**: index-equality transport `castFinGraph`, duplication-divergence
   step `dupDivStepGraph`, deletion-and-addition step `delAddStepGraph`, and deletion-only step
   `delOnlyStepGraph`, with `@[simp]` adjacency, vertex-degree, and degree-count formulas.

## Main declarations

* `Papers.«arxiv-2501.11077».vertexDegree`, `Papers.«arxiv-2501.11077».degreeSet`,
  `Papers.«arxiv-2501.11077».degreeCount`, `Papers.«arxiv-2501.11077».sum_range_mul_degreeCount`
* `Papers.«arxiv-2501.11077».degNeighborCountOfVert`,
  `Papers.«arxiv-2501.11077».degNeighborSet`, `Papers.«arxiv-2501.11077».degNeighborCount`
* `Papers.«arxiv-2501.11077».castFinGraph`, `Papers.«arxiv-2501.11077».dupDivStepGraph`,
  `Papers.«arxiv-2501.11077».delAddStepGraph`, `Papers.«arxiv-2501.11077».delOnlyStepGraph`

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* `\label{sec:newmodel}` (Section 2, lines 214–234): `dupDivStepGraph`, `delAddStepGraph`, and
  `delOnlyStepGraph`.
* `\label{sec:results}` (Section 3, lines 252–255) and Section 4 setup (lines 1080–1083):
  `vertexDegree`, `degreeSet`, `degreeCount`, `degNeighborCountOfVert`, `degNeighborSet`, and
  `degNeighborCount`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset SimpleGraph

/-! ### 1. Vertex degrees, degree counts, and degree-restricted neighbor counts -/

private lemma ncard_fiber_eq_sum_ite {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    {v : Fin n | d v = k}.ncard = ∑ v : Fin n, if d v = k then 1 else 0 := by
  classical rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]; simp

private lemma sum_range_mul_ncard_fiber {n : ℕ} (d : Fin n → ℕ) (hd : ∀ v, d v < n)
    (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, f k * ({v : Fin n | d v = k}.ncard : ℝ) = ∑ v : Fin n, f (d v) := by
  have hcast (k : ℕ) :
      ({v : Fin n | d v = k}.ncard : ℝ) = ∑ v : Fin n, if d v = k then (1 : ℝ) else 0 := by
    rw [ncard_fiber_eq_sum_ite]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single (d v)]
  · simp
  · exact fun k _ hkv ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkv, mul_zero]
  · exact fun habs ↦ absurd (Finset.mem_range.mpr (hd v)) habs

/-- Degree `(G.neighborSet v).ncard` of vertex `v` in `G : SimpleGraph (Fin n)`. -/
def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := (G.neighborSet v).ncard

theorem vertexDegree_def {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    vertexDegree G v = (G.neighborSet v).ncard := by rfl

/-- Compatibility between `vertexDegree` and `SimpleGraph.degree`. -/
theorem vertexDegree_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    [Fintype (G.neighborSet v)] : vertexDegree G v = G.degree v := G.ncard_neighborSet v

/-- Every vertex in `SimpleGraph (Fin n)` has degree strictly less than `n`. -/
theorem vertexDegree_lt {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : vertexDegree G v < n := by
  classical
  rw [vertexDegree_eq_degree]
  exact (G.degree_lt_card_verts v).trans_eq (Fintype.card_fin n)

/-- Every vertex in `SimpleGraph (Fin n)` has degree at most `n - 1`. -/
theorem vertexDegree_le_pred {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    vertexDegree G v ≤ n - 1 := Nat.le_sub_one_of_lt (vertexDegree_lt G v)

@[simp] theorem vertexDegree_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    vertexDegree G v = 0 ↔ ∀ u, ¬ G.Adj v u := by
  rw [vertexDegree_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]; simp

/-- A vertex has positive `vertexDegree` if and only if it has at least one neighbor. -/
theorem vertexDegree_pos_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    0 < vertexDegree G v ↔ ∃ u, G.Adj v u := by
  rw [Nat.pos_iff_ne_zero, ne_eq, vertexDegree_eq_zero_iff]; push Not; rfl

/-- A vertex has `vertexDegree` equal to `1` if and only if it has a unique neighbor. -/
theorem vertexDegree_eq_one_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    vertexDegree G v = 1 ↔ ∃! u, G.Adj v u := by
  classical rw [vertexDegree_eq_degree, G.degree_eq_one_iff_existsUnique_adj]

@[simp] theorem vertexDegree_bot {n : ℕ} (v : Fin n) :
    vertexDegree (⊥ : SimpleGraph (Fin n)) v = 0 := by simp

@[simp] theorem vertexDegree_top {n : ℕ} (v : Fin n) :
    vertexDegree (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  have hset : (⊤ : SimpleGraph (Fin n)).neighborSet v = Set.univ \ {v} := by ext u; simp [ne_comm]
  rw [vertexDegree_def, hset, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v)]; simp

/-- Monotonicity of `vertexDegree` under subgraph inclusion. -/
theorem vertexDegree_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (h : G ≤ H) (v : Fin n) :
    vertexDegree G v ≤ vertexDegree H v :=
  Set.ncard_le_ncard (G.neighborSet_mono h v) (Set.toFinite _)

/-- Set `{v : Fin n | vertexDegree G v = k}` of vertices of degree `k` in `G`. -/
def degreeSet {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Set (Fin n) :=
  {v | vertexDegree G v = k}

theorem degreeSet_def {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    degreeSet G k = {v | vertexDegree G v = k} := by rfl

@[simp] theorem mem_degreeSet_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    v ∈ degreeSet G k ↔ vertexDegree G v = k := by rfl

/-- Degree sets for distinct degrees are disjoint. -/
theorem disjoint_degreeSet {n : ℕ} (G : SimpleGraph (Fin n)) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (degreeSet G k) (degreeSet G l) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hkl (h₁.symm.trans h₂)

/-- Number `(degreeSet G k).ncard` of vertices of degree `k` in `G`. -/
def degreeCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := (degreeSet G k).ncard

theorem degreeCount_def {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    degreeCount G k = (degreeSet G k).ncard := by rfl

/-- Indicator-sum representation of `degreeCount G k` over `Fin n`. -/
theorem degreeCount_eq_sum_ite {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    degreeCount G k = ∑ v : Fin n, if vertexDegree G v = k then 1 else 0 :=
  ncard_fiber_eq_sum_ite (vertexDegree G) k

/-- Real-cast indicator-sum representation of `degreeCount G k`. -/
theorem degreeCount_cast_eq_sum_ite {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (degreeCount G k : ℝ) = ∑ v : Fin n, if vertexDegree G v = k then (1 : ℝ) else 0 := by
  rw [degreeCount_eq_sum_ite]; push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- For `k ≥ n`, no vertex of `SimpleGraph (Fin n)` has degree `k`, so `degreeCount G k = 0`. -/
theorem degreeCount_eq_zero_of_ge {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : n ≤ k) :
    degreeCount G k = 0 := by
  rw [degreeCount_eq_sum_ite]
  exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hv ↦
    absurd (hv ▸ vertexDegree_lt G v) (not_lt.mpr hk)

@[simp] theorem degreeCount_zero_verts (G : SimpleGraph (Fin 0)) (k : ℕ) : degreeCount G k = 0 :=
  degreeCount_eq_zero_of_ge G (Nat.zero_le k)

/-- `degreeCount G k` never exceeds the total vertex count `n`. -/
theorem degreeCount_le {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : degreeCount G k ≤ n := by
  calc degreeCount G k
      ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n := by simp

/-- Fiberwise weighted sum of `f k * degreeCount G k` over `k ∈ Finset.range n`. -/
theorem sum_range_mul_degreeCount {n : ℕ} (G : SimpleGraph (Fin n)) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, f k * (degreeCount G k : ℝ) = ∑ v : Fin n, f (vertexDegree G v) :=
  sum_range_mul_ncard_fiber (vertexDegree G) (vertexDegree_lt G) f

/-- Partition identity `∑ k < n, degreeCount G k = n`. -/
@[simp] theorem sum_degreeCount_range {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ k ∈ Finset.range n, degreeCount G k = n := by
  have h := sum_range_mul_degreeCount G (fun _ ↦ (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  exact_mod_cast h

@[simp] theorem degreeCount_bot_zero (n : ℕ) : degreeCount (⊥ : SimpleGraph (Fin n)) 0 = n := by
  simp [degreeCount_eq_sum_ite]

/-- On the empty graph `⊥`, `degreeCount ⊥ k = 0` for every positive degree `0 < k`. -/
theorem degreeCount_bot_of_pos {n k : ℕ} (hk : 0 < k) :
    degreeCount (⊥ : SimpleGraph (Fin n)) k = 0 := by
  rw [degreeCount_eq_sum_ite]
  refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
  rw [vertexDegree_bot] at h; omega

/-- Number of neighbors of `v` in `G` whose degree in `G` equals `k`. -/
def degNeighborCountOfVert {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) : ℕ :=
  {u : Fin n | G.Adj v u ∧ vertexDegree G u = k}.ncard

theorem degNeighborCountOfVert_def {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    degNeighborCountOfVert G k v = {u : Fin n | G.Adj v u ∧ vertexDegree G u = k}.ncard := by rfl

/-- `degNeighborCountOfVert G k v` is bounded above by `vertexDegree G v`. -/
theorem degNeighborCountOfVert_le_vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (v : Fin n) : degNeighborCountOfVert G k v ≤ vertexDegree G v :=
  Set.ncard_le_ncard (fun _ hu ↦ hu.1) (Set.toFinite _)

/-- `degNeighborCountOfVert G k v` is strictly less than `n`. -/
theorem degNeighborCountOfVert_lt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (v : Fin n) :
    degNeighborCountOfVert G k v < n :=
  (degNeighborCountOfVert_le_vertexDegree G k v).trans_lt (vertexDegree_lt G v)

/-- Double-counting identity `∑ v, degNeighborCountOfVert G k v = k * degreeCount G k`. -/
theorem sum_degNeighborCountOfVert {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ∑ v : Fin n, degNeighborCountOfVert G k v = k * degreeCount G k := by
  classical
  have hvert (v : Fin n) : degNeighborCountOfVert G k v =
      ∑ u : Fin n, if G.Adj v u ∧ vertexDegree G u = k then 1 else 0 := by
    rw [degNeighborCountOfVert_def, Set.ncard_eq_toFinset_card', ← Finset.card_filter]; simp
  simp_rw [hvert]; rw [Finset.sum_comm]
  have hinner (u : Fin n) :
      (∑ v : Fin n, if G.Adj v u ∧ vertexDegree G u = k then 1 else 0) =
        if vertexDegree G u = k then k else 0 := by
    by_cases hu : vertexDegree G u = k
    · simp only [hu, and_true, ↓reduceIte]
      have hdeg : vertexDegree G u = ∑ v : Fin n, if G.Adj u v then 1 else 0 := by
        rw [vertexDegree_def, Set.ncard_eq_toFinset_card', ← Finset.card_filter]; simp
      rw [← hu, hdeg]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]
    · simp [hu]
  simp_rw [hinner, degreeCount_eq_sum_ite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Set of vertices in `G` having exactly `j` neighbors of degree `k`. -/
def degNeighborSet {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) : Set (Fin n) :=
  {v | degNeighborCountOfVert G k v = j}

theorem degNeighborSet_def {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) :
    degNeighborSet G k j = {v | degNeighborCountOfVert G k v = j} := by rfl

@[simp] theorem mem_degNeighborSet_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) (v : Fin n) :
    v ∈ degNeighborSet G k j ↔ degNeighborCountOfVert G k v = j := by rfl

/-- Sets `degNeighborSet G k j` and `degNeighborSet G k l` are disjoint for `j ≠ l`. -/
theorem disjoint_degNeighborSet {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) {j l : ℕ}
    (hjl : j ≠ l) : Disjoint (degNeighborSet G k j) (degNeighborSet G k l) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hjl (h₁.symm.trans h₂)

/-- Number of vertices in `G` having exactly `j` neighbors of degree `k`. -/
def degNeighborCount {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) : ℕ :=
  (degNeighborSet G k j).ncard

theorem degNeighborCount_def {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) :
    degNeighborCount G k j = (degNeighborSet G k j).ncard := by rfl

/-- Indicator-sum representation of `degNeighborCount G k j`. -/
theorem degNeighborCount_eq_sum_ite {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) :
    degNeighborCount G k j = ∑ v : Fin n, if degNeighborCountOfVert G k v = j then 1 else 0 :=
  ncard_fiber_eq_sum_ite (degNeighborCountOfVert G k) j

/-- For `j ≥ n`, `degNeighborCount G k j = 0`. -/
theorem degNeighborCount_eq_zero_of_ge {n k j : ℕ} (G : SimpleGraph (Fin n)) (hj : n ≤ j) :
    degNeighborCount G k j = 0 := by
  rw [degNeighborCount_eq_sum_ite]
  exact Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hv ↦
    absurd (hv ▸ degNeighborCountOfVert_lt G k v) (not_lt.mpr hj)

/-- `degNeighborCount G k j` never exceeds `n`. -/
theorem degNeighborCount_le {n : ℕ} (G : SimpleGraph (Fin n)) (k j : ℕ) :
    degNeighborCount G k j ≤ n := by
  calc degNeighborCount G k j
      ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = n := by simp

/-- Fiberwise weighted sum of `f j * degNeighborCount G k j` over `j ∈ Finset.range n`. -/
theorem sum_range_mul_degNeighborCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, f j * (degNeighborCount G k j : ℝ) =
      ∑ v : Fin n, f (degNeighborCountOfVert G k v) :=
  sum_range_mul_ncard_fiber (degNeighborCountOfVert G k) (degNeighborCountOfVert_lt G k) f

/-- Partition identity `∑ j < n, degNeighborCount G k j = n`. -/
@[simp] theorem sum_degNeighborCount_range {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ∑ j ∈ Finset.range n, degNeighborCount G k j = n := by
  have h := sum_range_mul_degNeighborCount G k (fun _ ↦ (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  exact_mod_cast h

/-! ### 2. Index transport and deterministic graph-step operations -/

/-- Transport `SimpleGraph (Fin m)` along `h : m = n` via `Fin.cast`. -/
def castFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin n) where
  Adj x y := G.Adj (Fin.cast h.symm x) (Fin.cast h.symm y)
  symm := ⟨fun _ _ hxy ↦ hxy.symm⟩
  loopless := ⟨fun _ hxx ↦ G.loopless.irrefl _ hxx⟩

@[simp] theorem castFinGraph_adj {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) (x y : Fin n) :
    (castFinGraph h G).Adj x y ↔ G.Adj (Fin.cast h.symm x) (Fin.cast h.symm y) := by rfl

@[simp] theorem castFinGraph_rfl {n : ℕ} (G : SimpleGraph (Fin n)) : castFinGraph rfl G = G := by
  ext x y; rfl

@[simp] theorem castFinGraph_trans {l m n : ℕ} (h₁ : l = m) (h₂ : m = n)
    (G : SimpleGraph (Fin l)) :
    castFinGraph h₂ (castFinGraph h₁ G) = castFinGraph (h₁.trans h₂) G := by
  cases h₁; cases h₂; rfl

@[simp] theorem vertexDegree_castFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (x : Fin n) : vertexDegree (castFinGraph h G) x = vertexDegree G (Fin.cast h.symm x) := by
  cases h; rfl

@[simp] theorem degreeCount_castFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (k : ℕ) : degreeCount (castFinGraph h G) k = degreeCount G k := by
  cases h; rfl

@[simp] theorem degNeighborCount_castFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (k j : ℕ) : degNeighborCount (castFinGraph h G) k j = degNeighborCount G k j := by
  cases h; rfl

/-- Duplication-divergence step on `G : SimpleGraph (Fin n)` with parent `v`, parent-child edge
flag `keepParent`, and neighbor-retention flags `keepNbr`. Existing vertices embed via
`Fin.castSucc`; the new child vertex is `Fin.last n`. -/
def dupDivStepGraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (keepParent : Bool)
    (keepNbr : Fin n → Bool) : SimpleGraph (Fin (n + 1)) where
  Adj a b :=
    (∃ x y : Fin n, a = Fin.castSucc x ∧ b = Fin.castSucc y ∧ G.Adj x y) ∨
    (∃ u : Fin n, a = Fin.last n ∧ b = Fin.castSucc u ∧
      ((u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true))) ∨
    (∃ u : Fin n, a = Fin.castSucc u ∧ b = Fin.last n ∧
      ((u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true)))
  symm := ⟨by
    rintro a b (⟨x, y, rfl, rfl, hxy⟩ | ⟨u, rfl, rfl, hu⟩ | ⟨u, rfl, rfl, hu⟩)
    · exact Or.inl ⟨y, x, rfl, rfl, hxy.symm⟩
    · exact Or.inr (Or.inr ⟨u, rfl, rfl, hu⟩)
    · exact Or.inr (Or.inl ⟨u, rfl, rfl, hu⟩)⟩
  loopless := ⟨by
    rintro a (⟨x, y, hx, hy, hxy⟩ | ⟨u, hx, hy, _⟩ | ⟨u, hx, hy, _⟩)
    · exact G.loopless.irrefl x (Fin.castSucc_injective n (hx.symm.trans hy) ▸ hxy)
    · exact Fin.castSucc_ne_last u (hy.symm.trans hx)
    · exact Fin.castSucc_ne_last u (hx.symm.trans hy)⟩

@[simp] theorem dupDivStepGraph_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (keepParent : Bool) (keepNbr : Fin n → Bool) (x y : Fin n) :
    (dupDivStepGraph G v keepParent keepNbr).Adj (Fin.castSucc x) (Fin.castSucc y) ↔
      G.Adj x y := by
  refine ⟨?_, fun hxy ↦ Or.inl ⟨x, y, rfl, rfl, hxy⟩⟩
  rintro (⟨_, _, hx, hy, hxy⟩ | ⟨_, hx, _, _⟩ | ⟨_, _, hy, _⟩)
  · rwa [Fin.castSucc_injective n hx, Fin.castSucc_injective n hy]
  · exact absurd hx (Fin.castSucc_ne_last x)
  · exact absurd hy (Fin.castSucc_ne_last y)

@[simp] theorem dupDivStepGraph_adj_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (keepParent : Bool) (keepNbr : Fin n → Bool) (u : Fin n) :
    (dupDivStepGraph G v keepParent keepNbr).Adj (Fin.last n) (Fin.castSucc u) ↔
      (u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true) := by
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨u, rfl, rfl, h⟩)⟩
  rintro (⟨x, _, hx, _, _⟩ | ⟨_, _, hu, h⟩ | ⟨_, _, hy, _⟩)
  · exact absurd hx.symm (Fin.castSucc_ne_last x)
  · rwa [Fin.castSucc_injective n hu]
  · exact absurd hy (Fin.castSucc_ne_last u)

@[simp] theorem dupDivStepGraph_adj_castSucc_last {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (keepParent : Bool) (keepNbr : Fin n → Bool) (u : Fin n) :
    (dupDivStepGraph G v keepParent keepNbr).Adj (Fin.castSucc u) (Fin.last n) ↔
      (u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true) := by
  rw [SimpleGraph.adj_comm, dupDivStepGraph_adj_last_castSucc]

/-- Values of `keepNbr` outside `G.neighborSet v` do not affect `dupDivStepGraph`. -/
theorem dupDivStepGraph_congr {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (keepParent : Bool)
    {keepNbr₁ keepNbr₂ : Fin n → Bool} (h : ∀ u, G.Adj v u → keepNbr₁ u = keepNbr₂ u) :
    dupDivStepGraph G v keepParent keepNbr₁ = dupDivStepGraph G v keepParent keepNbr₂ := by
  ext a b
  refine Fin.lastCases ?_ (fun x ↦ ?_) a <;> refine Fin.lastCases ?_ (fun y ↦ ?_) b
  · simp
  · simp only [dupDivStepGraph_adj_last_castSucc]
    exact or_congr_right (and_congr_right fun hvy ↦ by rw [h y hvy])
  · simp only [dupDivStepGraph_adj_castSucc_last]
    exact or_congr_right (and_congr_right fun hvx ↦ by rw [h x hvx])
  · simp

private lemma vertexDegree_dupDivStepGraph_castSucc_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (keepParent : Bool) (keepNbr : Fin n → Bool) (u : Fin n) {d : ℕ}
    (hd : (((u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true)) ∧ d = 1) ∨
      (¬ ((u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true)) ∧ d = 0)) :
    vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.castSucc u) =
      vertexDegree G u + d := by
  classical
  let H := dupDivStepGraph G v keepParent keepNbr
  let P : Prop := (u = v ∧ keepParent = true) ∨ (G.Adj v u ∧ keepNbr u = true)
  have hset : H.neighborSet (Fin.castSucc u) =
      (Fin.castSucc '' G.neighborSet u) ∪ (if P then {Fin.last n} else ∅) := by
    ext w; refine Fin.lastCases ?_ (fun y ↦ ?_) w
    · simp only [mem_neighborSet, H, dupDivStepGraph_adj_castSucc_last, Set.mem_union,
        Set.mem_image, P]
      have hnot : ¬ ∃ x, G.Adj u x ∧ Fin.castSucc x = Fin.last n :=
        fun ⟨x, _, hx⟩ ↦ Fin.castSucc_ne_last x hx
      rw [or_iff_right hnot]; split_ifs with hP <;> simp [hP]
    · simp only [mem_neighborSet, H, dupDivStepGraph_adj_castSucc_castSucc, Set.mem_union,
        Set.mem_image, Fin.castSucc_inj, exists_eq_right]
      have hnot : Fin.castSucc y ∉ (if P then ({Fin.last n} : Set (Fin (n + 1))) else ∅) := by
        split_ifs <;> simp [Fin.castSucc_ne_last]
      exact (or_iff_left hnot).symm
  have hdisj : Disjoint (Fin.castSucc '' G.neighborSet u)
      (if P then ({Fin.last n} : Set (Fin (n + 1))) else ∅) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, _, rfl⟩ hw; split_ifs at hw <;> simp [Fin.castSucc_ne_last] at hw
  rw [vertexDegree_def, hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Fin.castSucc_injective n), ← vertexDegree_def]
  congr 1; rcases hd with ⟨hP, rfl⟩ | ⟨hnP, rfl⟩ <;> simp [P, *]

/-- Degree of the chosen parent `Fin.castSucc v` after `dupDivStepGraph`. -/
@[simp] theorem vertexDegree_dupDivStepGraph_castSucc_self {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (keepParent : Bool) (keepNbr : Fin n → Bool) :
    vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.castSucc v) =
      vertexDegree G v + if keepParent = true then 1 else 0 := by
  refine vertexDegree_dupDivStepGraph_castSucc_eq G v keepParent keepNbr v ?_
  cases keepParent <;> simp

/-- Degree of a neighbor `Fin.castSucc u` (`G.Adj v u`) of the parent after `dupDivStepGraph`. -/
theorem vertexDegree_dupDivStepGraph_castSucc_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} (keepParent : Bool) (keepNbr : Fin n → Bool) (hvu : G.Adj v u) :
    vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.castSucc u) =
      vertexDegree G u + if keepNbr u = true then 1 else 0 := by
  have hu : u ≠ v := G.ne_of_adj hvu.symm
  refine vertexDegree_dupDivStepGraph_castSucc_eq G v keepParent keepNbr u ?_
  cases keepNbr u <;> simp [hu, hvu]

/-- Degree of a non-parent non-neighbor `Fin.castSucc u` (`u ≠ v`, `¬ G.Adj v u`) is unchanged. -/
theorem vertexDegree_dupDivStepGraph_castSucc_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} (keepParent : Bool) (keepNbr : Fin n → Bool) (hu : u ≠ v)
    (hvu : ¬ G.Adj v u) :
    vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.castSucc u) =
      vertexDegree G u := by
  simpa using vertexDegree_dupDivStepGraph_castSucc_eq G v keepParent keepNbr u (d := 0)
    (Or.inr ⟨by simp [hu, hvu], rfl⟩)

/-- Degree of the newly added child vertex `Fin.last n` after `dupDivStepGraph`. -/
@[simp] theorem vertexDegree_dupDivStepGraph_last {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (keepParent : Bool) (keepNbr : Fin n → Bool) :
    vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.last n) =
      (if keepParent = true then 1 else 0) +
        {u : Fin n | G.Adj v u ∧ keepNbr u = true}.ncard := by
  let H := dupDivStepGraph G v keepParent keepNbr
  let S₁ : Set (Fin n) := if keepParent = true then {v} else ∅
  let S₂ : Set (Fin n) := {u : Fin n | G.Adj v u ∧ keepNbr u = true}
  have hset : H.neighborSet (Fin.last n) = Fin.castSucc '' (S₁ ∪ S₂) := by
    ext w; refine Fin.lastCases ?_ (fun u ↦ ?_) w
    · simp only [mem_neighborSet, H, SimpleGraph.irrefl, Set.mem_image, false_iff]
      exact fun ⟨u, _, hu⟩ ↦ Fin.castSucc_ne_last u hu
    · simp only [mem_neighborSet, H, dupDivStepGraph_adj_last_castSucc, Set.mem_image,
        Fin.castSucc_inj, exists_eq_right, Set.mem_union, S₁, S₂, Set.mem_ofPred_eq]
      cases keepParent <;> simp
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; intro u hu₁ hu₂; dsimp [S₁] at hu₁
    cases keepParent
    · simp at hu₁
    · simp only [↓reduceIte, Set.mem_singleton_iff] at hu₁
      exact G.loopless.irrefl u (hu₁ ▸ hu₂.1)
  rw [vertexDegree_def, hset, Set.ncard_image_of_injective _ (Fin.castSucc_injective n),
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  congr 1; dsimp [S₁]; cases keepParent <;> simp

/-- Deletion-and-addition step on `G : SimpleGraph (Fin n)` at vertex `v`: deletes all edges
incident to `v` and adds an isolated vertex at `Fin.last n`. -/
def delAddStepGraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph (Fin (n + 1)) where
  Adj a b := ∃ x y : Fin n, a = Fin.castSucc x ∧ b = Fin.castSucc y ∧ G.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ ⟨x, y, hx, hy, hxy, hxv, hyv⟩ ↦ ⟨y, x, hy, hx, hxy.symm, hyv, hxv⟩⟩
  loopless := ⟨fun _ ⟨x, _, hx, hy, hxy, _, _⟩ ↦
    G.loopless.irrefl x (Fin.castSucc_injective n (hx.symm.trans hy) ▸ hxy)⟩

@[simp] theorem delAddStepGraph_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (v x y : Fin n) :
    (delAddStepGraph G v).Adj (Fin.castSucc x) (Fin.castSucc y) ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v :=
  ⟨fun ⟨_, _, hx, hy, h⟩ ↦ by rwa [Fin.castSucc_injective n hx, Fin.castSucc_injective n hy],
    fun h ↦ ⟨x, y, rfl, rfl, h⟩⟩

@[simp] theorem delAddStepGraph_adj_last_left {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (w : Fin (n + 1)) : ¬ (delAddStepGraph G v).Adj (Fin.last n) w :=
  fun ⟨x, _, hx, _, _⟩ ↦ Fin.castSucc_ne_last x hx.symm

@[simp] theorem delAddStepGraph_adj_last_right {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (w : Fin (n + 1)) : ¬ (delAddStepGraph G v).Adj w (Fin.last n) := by
  rw [SimpleGraph.adj_comm]; exact delAddStepGraph_adj_last_left G v w

/-- Deletion-only step on `G : SimpleGraph (Fin n)` at vertex `v`: deletes all edges incident to
`v` while keeping vertex set `Fin n`. -/
def delOnlyStepGraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ x ≠ v ∧ y ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x hx ↦ G.loopless.irrefl x hx.1⟩

@[simp] theorem delOnlyStepGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v x y : Fin n) :
    (delOnlyStepGraph G v).Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by rfl

/-- `delOnlyStepGraph G v` is always a subgraph of `G`. -/
theorem delOnlyStepGraph_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    delOnlyStepGraph G v ≤ G := fun _ _ h ↦ h.1

@[simp] theorem vertexDegree_delAddStepGraph_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (v u : Fin n) :
    vertexDegree (delAddStepGraph G v) (Fin.castSucc u) =
      vertexDegree (delOnlyStepGraph G v) u := by
  have hset : (delAddStepGraph G v).neighborSet (Fin.castSucc u) =
      Fin.castSucc '' (delOnlyStepGraph G v).neighborSet u := by
    ext w; refine Fin.lastCases ?_ (fun y ↦ ?_) w
    · simp only [mem_neighborSet, delAddStepGraph_adj_last_right, false_iff, Set.mem_image]
      exact fun ⟨y, _, hy⟩ ↦ Fin.castSucc_ne_last y hy
    · simp [Fin.castSucc_inj]
  rw [vertexDegree_def, hset, Set.ncard_image_of_injective _ (Fin.castSucc_injective n),
    ← vertexDegree_def]

@[simp] theorem vertexDegree_delOnlyStepGraph_self {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    vertexDegree (delOnlyStepGraph G v) v = 0 := by simp

/-- Degree of a neighbor `u` (`G.Adj v u`) drops by `1` after `delOnlyStepGraph G v`. -/
theorem vertexDegree_delOnlyStepGraph_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {v u : Fin n}
    (hvu : G.Adj v u) : vertexDegree (delOnlyStepGraph G v) u = vertexDegree G u - 1 := by
  have hset : (delOnlyStepGraph G v).neighborSet u = G.neighborSet u \ {v} := by
    ext w; simp [G.ne_of_adj hvu.symm]
  rw [vertexDegree_def, hset, Set.ncard_sdiff_singleton_of_mem hvu.symm, ← vertexDegree_def]

/-- Degree of a non-neighbor `u ≠ v` (`¬ G.Adj v u`) is unchanged by `delOnlyStepGraph G v`. -/
theorem vertexDegree_delOnlyStepGraph_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} (hu : u ≠ v) (hvu : ¬ G.Adj v u) :
    vertexDegree (delOnlyStepGraph G v) u = vertexDegree G u := by
  have hset : (delOnlyStepGraph G v).neighborSet u = G.neighborSet u \ {v} := by ext w; simp [hu]
  have hvnot : v ∉ G.neighborSet u := fun h ↦ hvu h.symm
  rw [vertexDegree_def, hset, Set.sdiff_singleton_eq_self hvnot, ← vertexDegree_def]

@[simp] theorem vertexDegree_delAddStepGraph_last {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    vertexDegree (delAddStepGraph G v) (Fin.last n) = 0 := by simp

/-- Degree of `Fin.castSucc v` in `delAddStepGraph G v` is `0`. -/
theorem vertexDegree_delAddStepGraph_castSucc_self {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) : vertexDegree (delAddStepGraph G v) (Fin.castSucc v) = 0 := by simp

/-- Degree of a neighbor `Fin.castSucc u` (`G.Adj v u`) drops by `1` in `delAddStepGraph G v`. -/
theorem vertexDegree_delAddStepGraph_castSucc_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} (hvu : G.Adj v u) :
    vertexDegree (delAddStepGraph G v) (Fin.castSucc u) = vertexDegree G u - 1 := by
  rw [vertexDegree_delAddStepGraph_castSucc, vertexDegree_delOnlyStepGraph_of_adj G hvu]

/-- Degree of a non-neighbor `Fin.castSucc u` (`u ≠ v`, `¬ G.Adj v u`) is unchanged in
`delAddStepGraph G v`. -/
theorem vertexDegree_delAddStepGraph_castSucc_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {v u : Fin n} (hu : u ≠ v) (hvu : ¬ G.Adj v u) :
    vertexDegree (delAddStepGraph G v) (Fin.castSucc u) = vertexDegree G u := by
  rw [vertexDegree_delAddStepGraph_castSucc, vertexDegree_delOnlyStepGraph_of_not_adj G hu hvu]

/-- `delAddStepGraph G v` has one more isolated vertex than `delOnlyStepGraph G v`. -/
@[simp] theorem degreeCount_delAddStepGraph_zero {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degreeCount (delAddStepGraph G v) 0 = degreeCount (delOnlyStepGraph G v) 0 + 1 := by
  rw [degreeCount_eq_sum_ite, Fin.sum_univ_castSucc, vertexDegree_delAddStepGraph_last,
    degreeCount_eq_sum_ite]
  simp only [vertexDegree_delAddStepGraph_castSucc, ↓reduceIte]

/-- For `k ≥ 1`, `delAddStepGraph G v` and `delOnlyStepGraph G v` have equal degree-`k` counts. -/
theorem degreeCount_delAddStepGraph_of_pos {n k : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (hk : 0 < k) :
    degreeCount (delAddStepGraph G v) k = degreeCount (delOnlyStepGraph G v) k := by
  rw [degreeCount_eq_sum_ite, Fin.sum_univ_castSucc, vertexDegree_delAddStepGraph_last,
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk.ne', add_zero, degreeCount_eq_sum_ite]
  simp only [vertexDegree_delAddStepGraph_castSucc]

end Papers.arxiv_2501_11077
