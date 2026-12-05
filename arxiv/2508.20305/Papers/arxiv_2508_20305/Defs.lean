module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Fischer, Yonggang Jiang, Sagnik
   Mukhopadhyay, Sorrachai Yingchareonthawornchai, "Directed and Undirected Vertex Connectivity
   Problems are Equivalent for Dense Graphs", arXiv:2508.20305,
   https://arxiv.org/abs/2508.20305. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Core Definitions for Directed and Undirected Vertex Cuts

This module defines vertex-weighted directed and undirected vertex cuts, external neighborhoods,
and minimum vertex cut invariants (global, all-pairs, single-source, single-sink, and Steiner)
used in Fischer, Jiang, Mukhopadhyay, and Yingchareonthawornchai (`arXiv:2508.20305`, Section 2).

## Main definitions

* `Papers.arxiv_2508_20305.vertexWeight`, `Papers.arxiv_2508_20305.totalWeight`:
  vertex-set weight `w(S) = ∑ v ∈ S, w(v)` and total graph weight `w(V)`.
* `Papers.arxiv_2508_20305.externalInNeighborFinset`,
  `Papers.arxiv_2508_20305.externalOutNeighborFinset`,
  `Papers.arxiv_2508_20305.externalNeighborFinset`:
  external directed in- and out-neighborhoods `N_G^in(R)`, `N_G^out(L)` in a `Digraph V` and
  external undirected neighborhood `N_H(R)` in a `SimpleGraph W`.
* `Papers.arxiv_2508_20305.DirectedVertexCut`,
  `Papers.arxiv_2508_20305.UndirectedVertexCut`:
  tri-partition vertex cuts `(L, S, R)` with `L, R` nonempty and no edges from `L` to `R`.
* `Papers.arxiv_2508_20305.directedMinVertexCut`,
  `Papers.arxiv_2508_20305.undirectedMinVertexCut`,
  `Papers.arxiv_2508_20305.directedPairMinVertexCut`,
  `Papers.arxiv_2508_20305.undirectedPairMinVertexCut`,
  `Papers.arxiv_2508_20305.directedSingleSourceMinVertexCut`,
  `Papers.arxiv_2508_20305.directedSingleSinkMinVertexCut`,
  `Papers.arxiv_2508_20305.undirectedSingleVertexMinVertexCut`,
  `Papers.arxiv_2508_20305.directedSteinerMinVertexCut`,
  `Papers.arxiv_2508_20305.undirectedSteinerMinVertexCut`:
  weighted minimum vertex cut invariants valued in `ℕ∞`.

## Main results

* `Papers.arxiv_2508_20305.DirectedVertexCut.sep_eq_externalInNeighborFinset_of_isMin`,
  `Papers.arxiv_2508_20305.UndirectedVertexCut.sep_eq_externalNeighborFinset_of_isMin`:
  for positive vertex weights, any minimum cut satisfies `S = N_G^in(R)` (or `S = N_H(R)`).
* `Papers.arxiv_2508_20305.directedSingleSourceMinVertexCut_eq_iInf_pair`,
  `Papers.arxiv_2508_20305.directedSingleSinkMinVertexCut_eq_iInf_pair`,
  `Papers.arxiv_2508_20305.undirectedSingleVertexMinVertexCut_eq_iInf_pair`,
  `Papers.arxiv_2508_20305.directedSteinerMinVertexCut_eq_iInf_pair`,
  `Papers.arxiv_2508_20305.undirectedSteinerMinVertexCut_eq_iInf_pair`:
  characterizations of single-source/sink and Steiner cuts as infima of pairwise cuts.
* `Papers.arxiv_2508_20305.exists_min_directedVertexCut`,
  `Papers.arxiv_2508_20305.exists_min_undirectedVertexCut`:
  attainment of finite minimum vertex cuts on finite graphs.
-/

public section

namespace Papers.arxiv_2508_20305

universe u v

/-! ### Vertex Weights and Directed Neighborhoods -/

/-- The total weight `w(S) = ∑ v ∈ S, w(v)` of a finite vertex subset `S`. -/
def vertexWeight {V : Type u} (w : V → ℕ) (S : Finset V) : ℕ :=
  ∑ x ∈ S, w x

/-- The total vertex weight `w(V) = ∑ v ∈ V, w(v)` of a finite vertex type `V`. -/
def totalWeight {V : Type u} [Fintype V] (w : V → ℕ) : ℕ :=
  ∑ x : V, w x

@[simp]
theorem vertexWeight_empty {V : Type u} (w : V → ℕ) :
    vertexWeight w (∅ : Finset V) = 0 := by
  simp [vertexWeight]

@[simp]
theorem vertexWeight_singleton {V : Type u} (w : V → ℕ) (x : V) :
    vertexWeight w {x} = w x := by
  simp [vertexWeight]

theorem vertexWeight_insert_of_notMem {V : Type u} [DecidableEq V] (w : V → ℕ) {S : Finset V}
    {x : V} (hx : x ∉ S) :
    vertexWeight w (insert x S) = w x + vertexWeight w S := by
  simp [vertexWeight, Finset.sum_insert hx]

theorem totalWeight_eq_sum {V : Type u} [Fintype V] (w : V → ℕ) :
    totalWeight w = ∑ x : V, w x := by
  simp [totalWeight]

@[simp]
theorem vertexWeight_univ {V : Type u} [Fintype V] (w : V → ℕ) :
    vertexWeight w (Finset.univ : Finset V) = totalWeight w := by
  simp [vertexWeight, totalWeight]

@[simp]
theorem vertexWeight_one {V : Type u} (S : Finset V) :
    vertexWeight (fun _ : V ↦ 1) S = S.card := by
  simp [vertexWeight]

@[simp]
theorem totalWeight_one {V : Type u} [Fintype V] :
    totalWeight (fun _ : V ↦ 1) = Fintype.card V := by
  simp [totalWeight]

@[gcongr]
theorem vertexWeight_mono {V : Type u} {w : V → ℕ} {S T : Finset V} (hST : S ⊆ T) :
    vertexWeight w S ≤ vertexWeight w T :=
  Finset.sum_le_sum_of_subset hST

theorem vertexWeight_union_of_disjoint {V : Type u} [DecidableEq V] {w : V → ℕ}
    {S T : Finset V} (h : Disjoint S T) :
    vertexWeight w (S ∪ T) = vertexWeight w S + vertexWeight w T :=
  Finset.sum_union h

theorem vertexWeight_sdiff_add_vertexWeight {V : Type u} [DecidableEq V] {w : V → ℕ}
    {S T : Finset V} (h : S ⊆ T) :
    vertexWeight w (T \ S) + vertexWeight w S = vertexWeight w T :=
  Finset.sum_sdiff h

theorem vertexWeight_compl_add {V : Type u} [Fintype V] [DecidableEq V] (w : V → ℕ)
    (S : Finset V) :
    vertexWeight w (Finset.univ \ S) + vertexWeight w S = totalWeight w := by
  simpa [vertexWeight_univ] using
    vertexWeight_sdiff_add_vertexWeight (w := w) (Finset.subset_univ S)

theorem vertexWeight_map {V : Type u} {W : Type v} (w : W → ℕ) (S : Finset V) (f : V ↪ W) :
    vertexWeight w (S.map f) = vertexWeight (w ∘ f) S := by
  simp [vertexWeight, Finset.sum_map]

theorem vertexWeight_congr {V : Type u} {w₁ w₂ : V → ℕ} {S : Finset V}
    (h : ∀ x ∈ S, w₁ x = w₂ x) : vertexWeight w₁ S = vertexWeight w₂ S :=
  Finset.sum_congr rfl h

theorem single_le_vertexWeight {V : Type u} {w : V → ℕ} {S : Finset V} {x : V} (hx : x ∈ S) :
    w x ≤ vertexWeight w S :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx

private theorem eq_of_subset_of_vertexWeight_le {V : Type u} {w : V → ℕ}
    (hw : ∀ x, 0 < w x) {A B : Finset V} (hsub : A ⊆ B)
    (hle : vertexWeight w B ≤ vertexWeight w A) : B = A := by
  classical
  apply Finset.Subset.antisymm _ hsub
  intro x hx
  by_contra hxA
  have hsub' : A ⊆ B.erase x := fun y hy ↦
    Finset.mem_erase.2 ⟨fun hyx ↦ hxA (hyx ▸ hy), hsub hy⟩
  have h1 : vertexWeight w A ≤ vertexWeight w (B.erase x) := vertexWeight_mono hsub'
  have h2 : vertexWeight w (B.erase x) + w x = vertexWeight w B := Finset.sum_erase_add B w hx
  have hpos : 0 < w x := hw x
  omega

/-- The external in-neighborhood `N_G^in(R) = {u ∈ V \ R : ∃ v ∈ R, (u, v) ∈ E}` of a vertex
subset `R` in a directed graph `G` (Section 2 and Lemma 3.4 of `arXiv:2508.20305`). -/
noncomputable def externalInNeighborFinset {V : Type u} [Fintype V] (G : Digraph V)
    (R : Finset V) : Finset V :=
  @Finset.filter V (fun x ↦ x ∉ R ∧ ∃ y ∈ R, G.Adj x y) (Classical.decPred _) Finset.univ

/-- The external out-neighborhood `N_G^out(L) = {v ∈ V \ L : ∃ u ∈ L, (u, v) ∈ E}` of a vertex
subset `L` in a directed graph `G`. -/
noncomputable def externalOutNeighborFinset {V : Type u} [Fintype V] (G : Digraph V)
    (L : Finset V) : Finset V :=
  @Finset.filter V (fun y ↦ y ∉ L ∧ ∃ x ∈ L, G.Adj x y) (Classical.decPred _) Finset.univ

theorem mem_externalInNeighborFinset {V : Type u} [Fintype V] {G : Digraph V}
    {R : Finset V} {x : V} :
    x ∈ externalInNeighborFinset G R ↔ x ∉ R ∧ ∃ y ∈ R, G.Adj x y := by
  simp [externalInNeighborFinset]

theorem mem_externalOutNeighborFinset {V : Type u} [Fintype V] {G : Digraph V}
    {L : Finset V} {y : V} :
    y ∈ externalOutNeighborFinset G L ↔ y ∉ L ∧ ∃ x ∈ L, G.Adj x y := by
  simp [externalOutNeighborFinset]

theorem disjoint_externalInNeighborFinset {V : Type u} [Fintype V] (G : Digraph V)
    (R : Finset V) : Disjoint (externalInNeighborFinset G R) R :=
  Finset.disjoint_left.2 fun _ hx ↦ (mem_externalInNeighborFinset.1 hx).1

/-- The external neighborhood `N_H(R) = {u ∈ W \ R : ∃ v ∈ R, {u, v} ∈ E(H)}` of a vertex subset
`R` in a simple graph `H` (Section 2 and Lemma 3.4 of `arXiv:2508.20305`). -/
noncomputable def externalNeighborFinset {W : Type u} [Fintype W] (H : SimpleGraph W)
    (R : Finset W) : Finset W :=
  @Finset.filter W (fun x ↦ x ∉ R ∧ ∃ y ∈ R, H.Adj y x) (Classical.decPred _) Finset.univ

theorem mem_externalNeighborFinset {W : Type u} [Fintype W] {H : SimpleGraph W}
    {R : Finset W} {x : W} :
    x ∈ externalNeighborFinset H R ↔ x ∉ R ∧ ∃ y ∈ R, H.Adj y x := by
  simp [externalNeighborFinset]

theorem disjoint_externalNeighborFinset {W : Type u} [Fintype W] (H : SimpleGraph W)
    (R : Finset W) : Disjoint (externalNeighborFinset H R) R :=
  Finset.disjoint_left.2 fun _ hx ↦ (mem_externalNeighborFinset.1 hx).1

theorem disjoint_externalOutNeighborFinset {V : Type u} [Fintype V] (G : Digraph V)
    (L : Finset V) : Disjoint (externalOutNeighborFinset G L) L :=
  Finset.disjoint_left.2 fun _ hy ↦ (mem_externalOutNeighborFinset.1 hy).1

/-! ### Directed and Undirected Vertex Cuts -/

/-- A directed vertex cut `(L, S, R)` of a directed graph `G`: a tri-partition of the vertex set
into pairwise disjoint finite sets `L`, `S`, `R` with `L` and `R` nonempty and no directed edge
from `L` to `R` (Section 2 of `arXiv:2508.20305`). -/
@[ext]
structure DirectedVertexCut {V : Type u} (G : Digraph V) where
  /-- The source side `L` of the vertex cut. -/
  left : Finset V
  /-- The separator `S` of the vertex cut. -/
  sep : Finset V
  /-- The sink side `R` of the vertex cut. -/
  right : Finset V
  /-- The left side `L` is nonempty. -/
  left_nonempty : left.Nonempty
  /-- The right side `R` is nonempty. -/
  right_nonempty : right.Nonempty
  /-- `L` and `S` are disjoint. -/
  disjoint_left_sep : Disjoint left sep
  /-- `L` and `R` are disjoint. -/
  disjoint_left_right : Disjoint left right
  /-- `S` and `R` are disjoint. -/
  disjoint_sep_right : Disjoint sep right
  /-- `L`, `S`, and `R` cover all vertices of `V`. -/
  cover : ∀ x : V, x ∈ left ∨ x ∈ sep ∨ x ∈ right
  /-- There is no directed edge from `L` to `R`. -/
  no_edge : ∀ x ∈ left, ∀ y ∈ right, ¬G.Adj x y

/-- An undirected vertex cut `(L, S, R)` of a simple graph `H`: a tri-partition of the vertex set
into pairwise disjoint finite sets `L`, `S`, `R` with `L` and `R` nonempty and no edge between `L`
and `R` (Section 2 of `arXiv:2508.20305`). -/
@[ext]
structure UndirectedVertexCut {W : Type u} (H : SimpleGraph W) where
  /-- One side `L` of the vertex cut. -/
  left : Finset W
  /-- The separator `S` of the vertex cut. -/
  sep : Finset W
  /-- The opposite side `R` of the vertex cut. -/
  right : Finset W
  /-- The left side `L` is nonempty. -/
  left_nonempty : left.Nonempty
  /-- The right side `R` is nonempty. -/
  right_nonempty : right.Nonempty
  /-- `L` and `S` are disjoint. -/
  disjoint_left_sep : Disjoint left sep
  /-- `L` and `R` are disjoint. -/
  disjoint_left_right : Disjoint left right
  /-- `S` and `R` are disjoint. -/
  disjoint_sep_right : Disjoint sep right
  /-- `L`, `S`, and `R` cover all vertices of `W`. -/
  cover : ∀ x : W, x ∈ left ∨ x ∈ sep ∨ x ∈ right
  /-- There is no edge between `L` and `R`. -/
  no_edge : ∀ x ∈ left, ∀ y ∈ right, ¬H.Adj x y

namespace DirectedVertexCut

variable {V : Type u} {G : Digraph V}

/-- The weight `w(S)` of a directed vertex cut `(L, S, R)`. -/
def weight (c : DirectedVertexCut G) (w : V → ℕ) : ℕ :=
  vertexWeight w c.sep

/-- The cardinality `|S|` of a directed vertex cut `(L, S, R)`. -/
def size (c : DirectedVertexCut G) : ℕ :=
  c.sep.card

theorem weight_eq (c : DirectedVertexCut G) (w : V → ℕ) :
    c.weight w = vertexWeight w c.sep := by
  simp [weight]

theorem size_eq (c : DirectedVertexCut G) : c.size = c.sep.card := by
  simp [size]

@[simp]
theorem weight_one (c : DirectedVertexCut G) : c.weight (fun _ : V ↦ 1) = c.size :=
  vertexWeight_one c.sep

/-- `(L, S, R)` is an `(s, t)`-vertex cut (`s ∈ L` and `t ∈ R`). -/
def IsPairCut (c : DirectedVertexCut G) (s t : V) : Prop :=
  s ∈ c.left ∧ t ∈ c.right

theorem isPairCut_iff (c : DirectedVertexCut G) (s t : V) :
    c.IsPairCut s t ↔ s ∈ c.left ∧ t ∈ c.right := by
  simp [IsPairCut]

/-- `(L, S, R)` is a single-source `s`-vertex cut (`s ∈ L`). -/
def IsSourceCut (c : DirectedVertexCut G) (s : V) : Prop :=
  s ∈ c.left

theorem isSourceCut_iff (c : DirectedVertexCut G) (s : V) :
    c.IsSourceCut s ↔ s ∈ c.left := by
  simp [IsSourceCut]

/-- `(L, S, R)` is a single-sink `t`-vertex cut (`t ∈ R`). -/
def IsSinkCut (c : DirectedVertexCut G) (t : V) : Prop :=
  t ∈ c.right

theorem isSinkCut_iff (c : DirectedVertexCut G) (t : V) :
    c.IsSinkCut t ↔ t ∈ c.right := by
  simp [IsSinkCut]

/-- `(L, S, R)` is a Steiner vertex cut for a terminal set `T` (`T ∩ L ≠ ∅` and `T ∩ R ≠ ∅`). -/
def IsSteinerCut (c : DirectedVertexCut G) (T : Finset V) : Prop :=
  (∃ s ∈ T, s ∈ c.left) ∧ (∃ t ∈ T, t ∈ c.right)

theorem isSteinerCut_iff (c : DirectedVertexCut G) (T : Finset V) :
    c.IsSteinerCut T ↔ (∃ s ∈ T, s ∈ c.left) ∧ (∃ t ∈ T, t ∈ c.right) := by
  simp [IsSteinerCut]

theorem sep_eq_univ_sdiff [Fintype V] [DecidableEq V] (c : DirectedVertexCut G) :
    c.sep = Finset.univ \ (c.left ∪ c.right) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  constructor
  · intro hx
    exact ⟨Finset.disjoint_right.1 c.disjoint_left_sep hx,
      Finset.disjoint_left.1 c.disjoint_sep_right hx⟩
  · rintro ⟨hL, hR⟩
    rcases c.cover x with hx | hx | hx
    · exact (hL hx).elim
    · exact hx
    · exact (hR hx).elim

theorem totalWeight_eq_sum [Fintype V] (c : DirectedVertexCut G) (w : V → ℕ) :
    totalWeight w = vertexWeight w c.left + c.weight w + vertexWeight w c.right := by
  classical
  have hdisj1 : Disjoint c.left c.sep := c.disjoint_left_sep
  have hdisj2 : Disjoint (c.left ∪ c.sep) c.right :=
    Finset.disjoint_union_left.2 ⟨c.disjoint_left_right, c.disjoint_sep_right⟩
  have huniv : c.left ∪ c.sep ∪ c.right = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases c.cover x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [← vertexWeight_univ, ← huniv, vertexWeight_union_of_disjoint hdisj2,
    vertexWeight_union_of_disjoint hdisj1]
  rfl

theorem externalInNeighborFinset_subset_sep [Fintype V] (c : DirectedVertexCut G) :
    externalInNeighborFinset G c.right ⊆ c.sep := by
  intro x hx
  rcases mem_externalInNeighborFinset.1 hx with ⟨hxR, y, hyR, hadj⟩
  rcases c.cover x with hxL | hxS | hxR'
  · exact (c.no_edge x hxL y hyR hadj).elim
  · exact hxS
  · exact (hxR hxR').elim

/-- Tightening a directed vertex cut `(L, S, R)` to `(L ∪ X, N_G^in(R), R)` where
`X = V \ (L ∪ R ∪ N_G^in(R))` yields a valid directed vertex cut preserving `L ⊆ L'` and `R`. -/
noncomputable def tightenRight [Fintype V] (c : DirectedVertexCut G) : DirectedVertexCut G := by
  classical
  refine
    { left := c.left ∪ (Finset.univ \ (c.left ∪ c.right ∪ externalInNeighborFinset G c.right))
      sep := externalInNeighborFinset G c.right
      right := c.right
      left_nonempty := c.left_nonempty.mono Finset.subset_union_left
      right_nonempty := c.right_nonempty
      disjoint_left_sep := ?_
      disjoint_left_right := ?_
      disjoint_sep_right := disjoint_externalInNeighborFinset G c.right
      cover := ?_
      no_edge := ?_ }
  · refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
    · exact c.disjoint_left_sep.mono_right c.externalInNeighborFinset_subset_sep
    · rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
      exact hx.2
  · refine Finset.disjoint_union_left.2 ⟨c.disjoint_left_right, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
    exact hx.1.2
  · intro x
    by_cases hxL : x ∈ c.left
    · exact Or.inl (Finset.mem_union_left _ hxL)
    · by_cases hxR : x ∈ c.right
      · exact Or.inr (Or.inr hxR)
      · by_cases hxN : x ∈ externalInNeighborFinset G c.right
        · exact Or.inr (Or.inl hxN)
        · refine Or.inl (Finset.mem_union_right _ ?_)
          simp [hxL, hxR, hxN]
  · intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxL | hxX
    · exact c.no_edge x hxL y hy hadj
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hxX
      exact hxX.2 (mem_externalInNeighborFinset.2 ⟨hxX.1.2, y, hy, hadj⟩)

theorem left_subset_tightenRight [Fintype V] (c : DirectedVertexCut G) :
    c.left ⊆ c.tightenRight.left := by
  classical
  intro x hx
  exact Finset.mem_union_left _ hx

@[simp]
theorem tightenRight_sep [Fintype V] (c : DirectedVertexCut G) :
    c.tightenRight.sep = externalInNeighborFinset G c.right := by
  simp [tightenRight]

@[simp]
theorem tightenRight_right [Fintype V] (c : DirectedVertexCut G) :
    c.tightenRight.right = c.right := by
  simp [tightenRight]

theorem weight_tightenRight_le [Fintype V] (c : DirectedVertexCut G) (w : V → ℕ) :
    c.tightenRight.weight w ≤ c.weight w :=
  vertexWeight_mono c.externalInNeighborFinset_subset_sep

/-- For positive vertex weights, any global minimum directed vertex cut `(L, S, R)` satisfies
`S = N_G^in(R)` (used in Lemma 3.5 of `arXiv:2508.20305`). -/
theorem sep_eq_externalInNeighborFinset_of_isMin [Fintype V] {w : V → ℕ}
    (hw : ∀ x, 0 < w x) {c : DirectedVertexCut G}
    (hmin : ∀ d : DirectedVertexCut G, c.weight w ≤ d.weight w) :
    c.sep = externalInNeighborFinset G c.right :=
  eq_of_subset_of_vertexWeight_le hw c.externalInNeighborFinset_subset_sep (hmin c.tightenRight)

/-- For positive vertex weights, any minimum directed `(s, t)`-vertex cut `(L, S, R)` satisfies
`S = N_G^in(R)` (used in Lemma 3.6 of `arXiv:2508.20305`). -/
theorem sep_eq_externalInNeighborFinset_of_isMin_pair [Fintype V] {w : V → ℕ}
    (hw : ∀ x, 0 < w x) {s t : V} {c : DirectedVertexCut G} (hc : c.IsPairCut s t)
    (hmin : ∀ d : DirectedVertexCut G, d.IsPairCut s t → c.weight w ≤ d.weight w) :
    c.sep = externalInNeighborFinset G c.right :=
  eq_of_subset_of_vertexWeight_le hw c.externalInNeighborFinset_subset_sep
    (hmin c.tightenRight ⟨c.left_subset_tightenRight hc.1, hc.2⟩)

/-- Given `s ≠ t` with `(s, t) ∉ E`, `({s}, V \ {s, t}, {t})` is a directed `(s, t)`-vertex cut. -/
def ofNonEdge [Fintype V] [DecidableEq V] {s t : V} (hne : s ≠ t) (hnadj : ¬G.Adj s t) :
    DirectedVertexCut G where
  left := {s}
  sep := Finset.univ \ {s, t}
  right := {t}
  left_nonempty := Finset.singleton_nonempty s
  right_nonempty := Finset.singleton_nonempty t
  disjoint_left_sep := by simp
  disjoint_left_right := by simp [hne]
  disjoint_sep_right := by simp [Finset.disjoint_left]
  cover x := by
    by_cases hxs : x = s
    · exact Or.inl (by simp [hxs])
    · by_cases hxt : x = t
      · exact Or.inr (Or.inr (by simp [hxt]))
      · exact Or.inr (Or.inl (by simp [hxs, hxt]))
  no_edge x hx y hy := by
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact hnadj

theorem ofNonEdge_isPairCut [Fintype V] [DecidableEq V] {s t : V} (hne : s ≠ t)
    (hnadj : ¬G.Adj s t) : (ofNonEdge (G := G) hne hnadj).IsPairCut s t :=
  ⟨Finset.mem_singleton_self s, Finset.mem_singleton_self t⟩

end DirectedVertexCut

namespace UndirectedVertexCut

variable {W : Type u} {H : SimpleGraph W}

/-- Swap the left and right sides of an undirected vertex cut `(L, S, R)` to obtain `(R, S, L)`. -/
def swap (c : UndirectedVertexCut H) : UndirectedVertexCut H where
  left := c.right
  sep := c.sep
  right := c.left
  left_nonempty := c.right_nonempty
  right_nonempty := c.left_nonempty
  disjoint_left_sep := c.disjoint_sep_right.symm
  disjoint_left_right := c.disjoint_left_right.symm
  disjoint_sep_right := c.disjoint_left_sep.symm
  cover x := by
    rcases c.cover x with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  no_edge x hx y hy hadj := c.no_edge y hy x hx hadj.symm

@[simp]
theorem swap_left (c : UndirectedVertexCut H) : c.swap.left = c.right := by
  simp [swap]

@[simp]
theorem swap_sep (c : UndirectedVertexCut H) : c.swap.sep = c.sep := by
  simp [swap]

@[simp]
theorem swap_right (c : UndirectedVertexCut H) : c.swap.right = c.left := by
  simp [swap]

@[simp]
theorem swap_swap (c : UndirectedVertexCut H) : c.swap.swap = c := by
  ext <;> simp [swap]

/-- The weight `w(S)` of an undirected vertex cut `(L, S, R)`. -/
def weight (c : UndirectedVertexCut H) (w : W → ℕ) : ℕ :=
  vertexWeight w c.sep

/-- The cardinality `|S|` of an undirected vertex cut `(L, S, R)`. -/
def size (c : UndirectedVertexCut H) : ℕ :=
  c.sep.card

theorem weight_eq (c : UndirectedVertexCut H) (w : W → ℕ) :
    c.weight w = vertexWeight w c.sep := by
  simp [weight]

theorem size_eq (c : UndirectedVertexCut H) : c.size = c.sep.card := by
  simp [size]

@[simp]
theorem swap_weight (c : UndirectedVertexCut H) (w : W → ℕ) : c.swap.weight w = c.weight w := by
  simp [weight]

@[simp]
theorem weight_one (c : UndirectedVertexCut H) : c.weight (fun _ : W ↦ 1) = c.size :=
  vertexWeight_one c.sep

/-- `(L, S, R)` is an `(s, t)`-vertex cut (`s ∈ L` and `t ∈ R`). -/
def IsPairCut (c : UndirectedVertexCut H) (s t : W) : Prop :=
  s ∈ c.left ∧ t ∈ c.right

theorem isPairCut_iff (c : UndirectedVertexCut H) (s t : W) :
    c.IsPairCut s t ↔ s ∈ c.left ∧ t ∈ c.right := by
  simp [IsPairCut]

/-- `(L, S, R)` is a `v`-vertex cut (`v ∈ L`). -/
def IsVertexCutAt (c : UndirectedVertexCut H) (v : W) : Prop :=
  v ∈ c.left

theorem isVertexCutAt_iff (c : UndirectedVertexCut H) (v : W) :
    c.IsVertexCutAt v ↔ v ∈ c.left := by
  simp [IsVertexCutAt]

/-- `(L, S, R)` is a Steiner vertex cut for a terminal set `T` (`T ∩ L ≠ ∅` and `T ∩ R ≠ ∅`). -/
def IsSteinerCut (c : UndirectedVertexCut H) (T : Finset W) : Prop :=
  (∃ s ∈ T, s ∈ c.left) ∧ (∃ t ∈ T, t ∈ c.right)

theorem isSteinerCut_iff (c : UndirectedVertexCut H) (T : Finset W) :
    c.IsSteinerCut T ↔ (∃ s ∈ T, s ∈ c.left) ∧ (∃ t ∈ T, t ∈ c.right) := by
  simp [IsSteinerCut]

theorem externalNeighborFinset_subset_sep [Fintype W] (c : UndirectedVertexCut H) :
    externalNeighborFinset H c.right ⊆ c.sep := by
  intro x hx
  rcases mem_externalNeighborFinset.1 hx with ⟨hxR, y, hyR, hadj⟩
  rcases c.cover x with hxL | hxS | hxR'
  · exact (c.no_edge x hxL y hyR hadj.symm).elim
  · exact hxS
  · exact (hxR hxR').elim

/-- Tightening an undirected vertex cut `(L, S, R)` to `(L ∪ X, N_H(R), R)` where
`X = W \ (L ∪ R ∪ N_H(R))` yields a valid undirected vertex cut preserving `L ⊆ L'` and `R`. -/
noncomputable def tightenRight [Fintype W] (c : UndirectedVertexCut H) : UndirectedVertexCut H := by
  classical
  refine
    { left := c.left ∪ (Finset.univ \ (c.left ∪ c.right ∪ externalNeighborFinset H c.right))
      sep := externalNeighborFinset H c.right
      right := c.right
      left_nonempty := c.left_nonempty.mono Finset.subset_union_left
      right_nonempty := c.right_nonempty
      disjoint_left_sep := ?_
      disjoint_left_right := ?_
      disjoint_sep_right := disjoint_externalNeighborFinset H c.right
      cover := ?_
      no_edge := ?_ }
  · refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
    · exact c.disjoint_left_sep.mono_right c.externalNeighborFinset_subset_sep
    · rw [Finset.disjoint_left]
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
      exact hx.2
  · refine Finset.disjoint_union_left.2 ⟨c.disjoint_left_right, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx
    exact hx.1.2
  · intro x
    by_cases hxL : x ∈ c.left
    · exact Or.inl (Finset.mem_union_left _ hxL)
    · by_cases hxR : x ∈ c.right
      · exact Or.inr (Or.inr hxR)
      · by_cases hxN : x ∈ externalNeighborFinset H c.right
        · exact Or.inr (Or.inl hxN)
        · refine Or.inl (Finset.mem_union_right _ ?_)
          simp [hxL, hxR, hxN]
  · intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxL | hxX
    · exact c.no_edge x hxL y hy hadj
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hxX
      exact hxX.2 (mem_externalNeighborFinset.2 ⟨hxX.1.2, y, hy, hadj.symm⟩)

theorem left_subset_tightenRight [Fintype W] (c : UndirectedVertexCut H) :
    c.left ⊆ c.tightenRight.left := by
  classical
  intro x hx
  exact Finset.mem_union_left _ hx

@[simp]
theorem tightenRight_sep [Fintype W] (c : UndirectedVertexCut H) :
    c.tightenRight.sep = externalNeighborFinset H c.right := by
  simp [tightenRight]

@[simp]
theorem tightenRight_right [Fintype W] (c : UndirectedVertexCut H) :
    c.tightenRight.right = c.right := by
  simp [tightenRight]

/-- For positive vertex weights, any global minimum undirected vertex cut `(L', S', R')` satisfies
`S' = N_H(R')` (used in Lemma 3.5 of `arXiv:2508.20305`). -/
theorem sep_eq_externalNeighborFinset_of_isMin [Fintype W] {w : W → ℕ}
    (hw : ∀ x, 0 < w x) {c : UndirectedVertexCut H}
    (hmin : ∀ d : UndirectedVertexCut H, c.weight w ≤ d.weight w) :
    c.sep = externalNeighborFinset H c.right :=
  eq_of_subset_of_vertexWeight_le hw c.externalNeighborFinset_subset_sep (hmin c.tightenRight)

/-- For positive vertex weights, any minimum undirected `(s, t)`-vertex cut `(L', S', R')` satisfies
`S' = N_H(R')` (used in Lemma 3.6 of `arXiv:2508.20305`). -/
theorem sep_eq_externalNeighborFinset_of_isMin_pair [Fintype W] {w : W → ℕ}
    (hw : ∀ x, 0 < w x) {s t : W} {c : UndirectedVertexCut H} (hc : c.IsPairCut s t)
    (hmin : ∀ d : UndirectedVertexCut H, d.IsPairCut s t → c.weight w ≤ d.weight w) :
    c.sep = externalNeighborFinset H c.right :=
  eq_of_subset_of_vertexWeight_le hw c.externalNeighborFinset_subset_sep
    (hmin c.tightenRight ⟨c.left_subset_tightenRight hc.1, hc.2⟩)

/-- Given `s ≠ t` with `{s, t} ∉ E(H)`, `({s}, W \ {s, t}, {t})` is an undirected `(s, t)`-cut. -/
def ofNonEdge [Fintype W] [DecidableEq W] {s t : W} (hne : s ≠ t) (hnadj : ¬H.Adj s t) :
    UndirectedVertexCut H where
  left := {s}
  sep := Finset.univ \ {s, t}
  right := {t}
  left_nonempty := Finset.singleton_nonempty s
  right_nonempty := Finset.singleton_nonempty t
  disjoint_left_sep := by simp
  disjoint_left_right := by simp [hne]
  disjoint_sep_right := by simp [Finset.disjoint_left]
  cover x := by
    by_cases hxs : x = s
    · exact Or.inl (by simp [hxs])
    · by_cases hxt : x = t
      · exact Or.inr (Or.inr (by simp [hxt]))
      · exact Or.inr (Or.inl (by simp [hxs, hxt]))
  no_edge x hx y hy := by
    simp only [Finset.mem_singleton] at hx hy
    subst hx; subst hy
    exact hnadj

theorem ofNonEdge_isPairCut [Fintype W] [DecidableEq W] {s t : W} (hne : s ≠ t)
    (hnadj : ¬H.Adj s t) : (ofNonEdge (H := H) hne hnadj).IsPairCut s t :=
  ⟨Finset.mem_singleton_self s, Finset.mem_singleton_self t⟩

theorem ofNonEdge_sep [Fintype W] [DecidableEq W] {s t : W} (hne : s ≠ t) (hnadj : ¬H.Adj s t) :
    (ofNonEdge (H := H) hne hnadj).sep = Finset.univ \ {s, t} := by
  simp [ofNonEdge]

end UndirectedVertexCut

/-! ### Minimum Vertex Cut Invariants (`ℕ∞`-Valued) -/

/-- The global minimum weighted directed vertex cut `κ_G` (valued in `ℕ∞`; equals `⊤` iff `G` has
no directed vertex cut, i.e., `G` is complete). -/
noncomputable def directedMinVertexCut {V : Type u} (G : Digraph V) (w : V → ℕ) : ℕ∞ :=
  ⨅ c : DirectedVertexCut G, (c.weight w : ℕ∞)

/-- The global minimum weighted undirected vertex cut `κ_H` (valued in `ℕ∞`; equals `⊤` iff `H`
has no undirected vertex cut, i.e., `H = ⊤`). -/
noncomputable def undirectedMinVertexCut {W : Type u} (H : SimpleGraph W) (w : W → ℕ) : ℕ∞ :=
  ⨅ c : UndirectedVertexCut H, (c.weight w : ℕ∞)

/-- The minimum weighted directed `(s, t)`-vertex cut `κ_G(s, t)` (valued in `ℕ∞`; equals `⊤` when
`s = t` or `(s, t) ∈ E`). -/
noncomputable def directedPairMinVertexCut {V : Type u} (G : Digraph V) (w : V → ℕ)
    (s t : V) : ℕ∞ :=
  ⨅ (c : DirectedVertexCut G) (_ : c.IsPairCut s t), (c.weight w : ℕ∞)

/-- The minimum weighted undirected `(s, t)`-vertex cut `κ_H(s, t)` (valued in `ℕ∞`; equals `⊤`
when `s = t` or `{s, t} ∈ E(H)`). -/
noncomputable def undirectedPairMinVertexCut {W : Type u} (H : SimpleGraph W) (w : W → ℕ)
    (s t : W) : ℕ∞ :=
  ⨅ (c : UndirectedVertexCut H) (_ : c.IsPairCut s t), (c.weight w : ℕ∞)

/-- The single-source minimum weighted directed vertex cut `κ_G(s, *)`. -/
noncomputable def directedSingleSourceMinVertexCut {V : Type u} (G : Digraph V) (w : V → ℕ)
    (s : V) : ℕ∞ :=
  ⨅ (c : DirectedVertexCut G) (_ : c.IsSourceCut s), (c.weight w : ℕ∞)

/-- The single-sink minimum weighted directed vertex cut `κ_G(*, t)`. -/
noncomputable def directedSingleSinkMinVertexCut {V : Type u} (G : Digraph V) (w : V → ℕ)
    (t : V) : ℕ∞ :=
  ⨅ (c : DirectedVertexCut G) (_ : c.IsSinkCut t), (c.weight w : ℕ∞)

/-- The single-vertex minimum weighted undirected vertex cut `κ_H(v)`. -/
noncomputable def undirectedSingleVertexMinVertexCut {W : Type u} (H : SimpleGraph W) (w : W → ℕ)
    (v : W) : ℕ∞ :=
  ⨅ (c : UndirectedVertexCut H) (_ : c.IsVertexCutAt v), (c.weight w : ℕ∞)

/-- The Steiner minimum weighted directed vertex cut for terminal set `T`. -/
noncomputable def directedSteinerMinVertexCut {V : Type u} (G : Digraph V) (w : V → ℕ)
    (T : Finset V) : ℕ∞ :=
  ⨅ (c : DirectedVertexCut G) (_ : c.IsSteinerCut T), (c.weight w : ℕ∞)

/-- The Steiner minimum weighted undirected vertex cut for terminal set `T`. -/
noncomputable def undirectedSteinerMinVertexCut {W : Type u} (H : SimpleGraph W) (w : W → ℕ)
    (T : Finset W) : ℕ∞ :=
  ⨅ (c : UndirectedVertexCut H) (_ : c.IsSteinerCut T), (c.weight w : ℕ∞)

/-! ### Basic Properties of the Cut Invariants -/

/-- Pull a finite natural-number shift `+ k` inside an indexed infimum in `ℕ∞`. -/
theorem iInf_add_natCast {ι : Sort*} (f : ι → ℕ∞) (k : ℕ) :
    (⨅ i, f i) + (k : ℕ∞) = ⨅ i, (f i + (k : ℕ∞)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ add_le_add_left (iInf_le f i) _
  · by_cases htop : (⨅ i, (f i + (k : ℕ∞))) = ⊤
    · have hall : ∀ i, f i = ⊤ := fun i ↦ by
        have hi : f i + (k : ℕ∞) = ⊤ := top_unique (htop ▸ iInf_le _ i)
        cases hfi : f i with
        | top => rfl
        | coe a =>
          rw [hfi, ← Nat.cast_add] at hi
          exact absurd hi (ENat.natCast_ne_top _)
      have hinf : (⨅ i, f i) = ⊤ := top_unique (le_iInf fun i ↦ (hall i).ge)
      rw [hinf, htop]
      simp
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      have hle : ∀ i, (m : ℕ∞) ≤ f i + (k : ℕ∞) := fun i ↦ hm ▸ iInf_le _ i
      have hsub : ((m - k : ℕ) : ℕ∞) ≤ ⨅ i, f i := by
        refine le_iInf fun i ↦ ?_
        have hi := hle i
        cases hfi : f i with
        | top => exact le_top
        | coe a =>
          rw [hfi] at hi
          norm_cast at hi ⊢
          omega
      have hk_le : k ≤ m := by
        by_contra hlt
        push Not at hlt
        have hall_top : (k : ℕ∞) ≤ ⨅ i, (f i + (k : ℕ∞)) := le_iInf fun _ ↦ le_add_self
        rw [← hm] at hall_top
        exact absurd (Nat.cast_le.1 hall_top) (by omega)
      rw [← hm]
      calc
        (m : ℕ∞) = ((m - k : ℕ) : ℕ∞) + (k : ℕ∞) := by norm_cast; omega
        _ ≤ (⨅ i, f i) + (k : ℕ∞) := add_le_add_left hsub _

theorem directedMinVertexCut_le {V : Type u} {G : Digraph V} {w : V → ℕ}
    (c : DirectedVertexCut G) : directedMinVertexCut G w ≤ (c.weight w : ℕ∞) :=
  iInf_le _ c

theorem le_directedMinVertexCut {V : Type u} {G : Digraph V} {w : V → ℕ} {a : ℕ∞}
    (h : ∀ c : DirectedVertexCut G, a ≤ (c.weight w : ℕ∞)) : a ≤ directedMinVertexCut G w :=
  le_iInf h

theorem le_directedMinVertexCut_add {V : Type u} {G : Digraph V} {w : V → ℕ} {a : ℕ∞} {k : ℕ}
    (h : ∀ c : DirectedVertexCut G, a ≤ (c.weight w : ℕ∞) + (k : ℕ∞)) :
    a ≤ directedMinVertexCut G w + (k : ℕ∞) := by
  rw [directedMinVertexCut, iInf_add_natCast]
  exact le_iInf h

theorem undirectedMinVertexCut_le {W : Type u} {H : SimpleGraph W} {w : W → ℕ}
    (c : UndirectedVertexCut H) : undirectedMinVertexCut H w ≤ (c.weight w : ℕ∞) :=
  iInf_le _ c

theorem le_undirectedMinVertexCut {W : Type u} {H : SimpleGraph W} {w : W → ℕ} {a : ℕ∞}
    (h : ∀ c : UndirectedVertexCut H, a ≤ (c.weight w : ℕ∞)) : a ≤ undirectedMinVertexCut H w :=
  le_iInf h

theorem directedPairMinVertexCut_le {V : Type u} {G : Digraph V} {w : V → ℕ} {s t : V}
    (c : DirectedVertexCut G) (hc : c.IsPairCut s t) :
    directedPairMinVertexCut G w s t ≤ (c.weight w : ℕ∞) :=
  iInf₂_le c hc

theorem le_directedPairMinVertexCut {V : Type u} {G : Digraph V} {w : V → ℕ} {s t : V} {a : ℕ∞}
    (h : ∀ c : DirectedVertexCut G, c.IsPairCut s t → a ≤ (c.weight w : ℕ∞)) :
    a ≤ directedPairMinVertexCut G w s t :=
  le_iInf₂ h

theorem le_directedPairMinVertexCut_add {V : Type u} {G : Digraph V} {w : V → ℕ} {s t : V}
    {a : ℕ∞} {k : ℕ}
    (h : ∀ c : DirectedVertexCut G, c.IsPairCut s t → a ≤ (c.weight w : ℕ∞) + (k : ℕ∞)) :
    a ≤ directedPairMinVertexCut G w s t + (k : ℕ∞) := by
  rw [directedPairMinVertexCut, iInf_add_natCast]
  refine le_iInf fun c ↦ ?_
  rw [iInf_add_natCast]
  exact le_iInf fun hc ↦ h c hc

theorem undirectedPairMinVertexCut_le {W : Type u} {H : SimpleGraph W} {w : W → ℕ} {s t : W}
    (c : UndirectedVertexCut H) (hc : c.IsPairCut s t) :
    undirectedPairMinVertexCut H w s t ≤ (c.weight w : ℕ∞) :=
  iInf₂_le c hc

theorem le_undirectedPairMinVertexCut {W : Type u} {H : SimpleGraph W} {w : W → ℕ} {s t : W}
    {a : ℕ∞} (h : ∀ c : UndirectedVertexCut H, c.IsPairCut s t → a ≤ (c.weight w : ℕ∞)) :
    a ≤ undirectedPairMinVertexCut H w s t :=
  le_iInf₂ h

theorem undirectedPairMinVertexCut_comm {W : Type u} (H : SimpleGraph W) (w : W → ℕ)
    (s t : W) :
    undirectedPairMinVertexCut H w s t = undirectedPairMinVertexCut H w t s := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c.swap ⟨hc.2, hc.1⟩
  · refine le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c.swap ⟨hc.2, hc.1⟩

theorem directedPairMinVertexCut_self {V : Type u} (G : Digraph V) (w : V → ℕ) (s : V) :
    directedPairMinVertexCut G w s s = ⊤ := by
  refine top_unique (le_iInf₂ fun c hc ↦ ?_)
  exact (Finset.disjoint_left.1 c.disjoint_left_right hc.1 hc.2).elim

theorem directedPairMinVertexCut_of_adj {V : Type u} {G : Digraph V} (w : V → ℕ) {s t : V}
    (hadj : G.Adj s t) : directedPairMinVertexCut G w s t = ⊤ := by
  refine top_unique (le_iInf₂ fun c hc ↦ ?_)
  exact (c.no_edge s hc.1 t hc.2 hadj).elim

theorem undirectedPairMinVertexCut_self {W : Type u} (H : SimpleGraph W) (w : W → ℕ) (s : W) :
    undirectedPairMinVertexCut H w s s = ⊤ := by
  refine top_unique (le_iInf₂ fun c hc ↦ ?_)
  exact (Finset.disjoint_left.1 c.disjoint_left_right hc.1 hc.2).elim

theorem undirectedPairMinVertexCut_of_adj {W : Type u} {H : SimpleGraph W} (w : W → ℕ) {s t : W}
    (hadj : H.Adj s t) : undirectedPairMinVertexCut H w s t = ⊤ := by
  refine top_unique (le_iInf₂ fun c hc ↦ ?_)
  exact (c.no_edge s hc.1 t hc.2 hadj).elim

theorem directedSingleSourceMinVertexCut_eq_iInf_pair {V : Type u} (G : Digraph V) (w : V → ℕ)
    (s : V) :
    directedSingleSourceMinVertexCut G w s = ⨅ t : V, directedPairMinVertexCut G w s t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t ↦ le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c hc.1
  · refine le_iInf₂ fun c hc ↦ ?_
    obtain ⟨t, ht⟩ := c.right_nonempty
    exact (iInf_le _ t).trans (iInf₂_le c ⟨hc, ht⟩)

theorem directedSingleSinkMinVertexCut_eq_iInf_pair {V : Type u} (G : Digraph V) (w : V → ℕ)
    (t : V) :
    directedSingleSinkMinVertexCut G w t = ⨅ s : V, directedPairMinVertexCut G w s t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s ↦ le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c hc.2
  · refine le_iInf₂ fun c hc ↦ ?_
    obtain ⟨s, hs⟩ := c.left_nonempty
    exact (iInf_le _ s).trans (iInf₂_le c ⟨hs, hc⟩)

theorem undirectedSingleVertexMinVertexCut_eq_iInf_pair {W : Type u} (H : SimpleGraph W)
    (w : W → ℕ) (v : W) :
    undirectedSingleVertexMinVertexCut H w v = ⨅ u : W, undirectedPairMinVertexCut H w v u := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c hc.1
  · refine le_iInf₂ fun c hc ↦ ?_
    obtain ⟨u, hu⟩ := c.right_nonempty
    exact (iInf_le _ u).trans (iInf₂_le c ⟨hc, hu⟩)

theorem undirectedSingleVertexMinVertexCut_eq_right {W : Type u} (H : SimpleGraph W)
    (w : W → ℕ) (v : W) :
    undirectedSingleVertexMinVertexCut H w v =
      ⨅ (c : UndirectedVertexCut H) (_ : v ∈ c.right), (c.weight w : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c.swap hc
  · refine le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c.swap hc

theorem directedSteinerMinVertexCut_eq_iInf_pair {V : Type u} (G : Digraph V) (w : V → ℕ)
    (T : Finset V) :
    directedSteinerMinVertexCut G w T = ⨅ s ∈ T, ⨅ t ∈ T, directedPairMinVertexCut G w s t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun s hs ↦ le_iInf₂ fun t ht ↦ le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c ⟨⟨s, hs, hc.1⟩, ⟨t, ht, hc.2⟩⟩
  · refine le_iInf₂ fun c ⟨⟨s, hs, hsL⟩, ⟨t, ht, htR⟩⟩ ↦ ?_
    exact (iInf₂_le s hs).trans ((iInf₂_le t ht).trans (iInf₂_le c ⟨hsL, htR⟩))

theorem undirectedSteinerMinVertexCut_eq_iInf_pair {W : Type u} (H : SimpleGraph W) (w : W → ℕ)
    (T : Finset W) :
    undirectedSteinerMinVertexCut H w T =
      ⨅ s ∈ T, ⨅ t ∈ T, undirectedPairMinVertexCut H w s t := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun s hs ↦ le_iInf₂ fun t ht ↦ le_iInf₂ fun c hc ↦ ?_
    exact iInf₂_le c ⟨⟨s, hs, hc.1⟩, ⟨t, ht, hc.2⟩⟩
  · refine le_iInf₂ fun c ⟨⟨s, hs, hsL⟩, ⟨t, ht, htR⟩⟩ ↦ ?_
    exact (iInf₂_le s hs).trans ((iInf₂_le t ht).trans (iInf₂_le c ⟨hsL, htR⟩))

/-- Any nonempty indexed family of natural numbers attains its `ℕ∞` infimum. -/
private theorem exists_eq_iInf_natCast {ι : Sort*} [Nonempty ι] (f : ι → ℕ) :
    ∃ i : ι, (f i : ℕ∞) = ⨅ j : ι, (f j : ℕ∞) := by
  classical
  have hne : (Set.range f).Nonempty := Set.range_nonempty f
  let m := Nat.find (show ∃ k, k ∈ Set.range f from hne)
  obtain ⟨i, hi⟩ := Nat.find_spec (show ∃ k, k ∈ Set.range f from hne)
  refine ⟨i, le_antisymm ?_ (iInf_le (fun j ↦ (f j : ℕ∞)) i)⟩
  refine le_iInf fun j ↦ ?_
  rw [hi]
  exact Nat.cast_le.2 (Nat.find_min' _ ⟨j, rfl⟩)

/-- A directed graph on a finite vertex type has a directed vertex cut iff it is non-complete. -/
theorem nonempty_directedVertexCut_iff {V : Type u} [Finite V] {G : Digraph V} :
    Nonempty (DirectedVertexCut G) ↔ ∃ s t : V, s ≠ t ∧ ¬G.Adj s t := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨c⟩
    obtain ⟨s, hs⟩ := c.left_nonempty
    obtain ⟨t, ht⟩ := c.right_nonempty
    have hne : s ≠ t := fun h ↦ Finset.disjoint_left.1 c.disjoint_left_right hs (h ▸ ht)
    exact ⟨s, t, hne, c.no_edge s hs t ht⟩
  · rintro ⟨s, t, hne, hnadj⟩
    exact ⟨DirectedVertexCut.ofNonEdge hne hnadj⟩

/-- An undirected simple graph on a finite vertex type has an undirected vertex cut iff it is
non-complete (`H ≠ ⊤`). -/
theorem nonempty_undirectedVertexCut_iff {W : Type u} [Finite W] {H : SimpleGraph W} :
    Nonempty (UndirectedVertexCut H) ↔ H ≠ ⊤ := by
  classical
  have := Fintype.ofFinite W
  constructor
  · rintro ⟨c⟩ htop
    obtain ⟨s, hs⟩ := c.left_nonempty
    obtain ⟨t, ht⟩ := c.right_nonempty
    have hne : s ≠ t := fun h ↦ Finset.disjoint_left.1 c.disjoint_left_right hs (h ▸ ht)
    exact c.no_edge s hs t ht (by simp [htop, hne])
  · intro hne
    have hex : ∃ s t : W, s ≠ t ∧ ¬H.Adj s t := by
      by_contra h
      push Not at h
      apply hne
      ext s t
      simp only [SimpleGraph.top_adj]
      exact ⟨fun hadj ↦ hadj.ne, fun hst ↦ h s t hst⟩
    rcases hex with ⟨s, t, hst, hnadj⟩
    exact ⟨UndirectedVertexCut.ofNonEdge hst hnadj⟩

/-- If `G` admits a directed vertex cut, then `directedMinVertexCut G w` is attained by some cut. -/
theorem exists_directedVertexCut_weight_eq {V : Type u} {G : Digraph V} (w : V → ℕ)
    (h : Nonempty (DirectedVertexCut G)) :
    ∃ c : DirectedVertexCut G, (c.weight w : ℕ∞) = directedMinVertexCut G w :=
  exists_eq_iInf_natCast (fun c : DirectedVertexCut G ↦ c.weight w)

/-- If `H` admits an undirected vertex cut, then `undirectedMinVertexCut H w` is attained. -/
theorem exists_undirectedVertexCut_weight_eq {W : Type u} {H : SimpleGraph W} (w : W → ℕ)
    (h : Nonempty (UndirectedVertexCut H)) :
    ∃ c : UndirectedVertexCut H, (c.weight w : ℕ∞) = undirectedMinVertexCut H w :=
  exists_eq_iInf_natCast (fun c : UndirectedVertexCut H ↦ c.weight w)

/-- If `s ≠ t` and `(s, t) ∉ E`, then `directedPairMinVertexCut G w s t` is attained. -/
theorem exists_directedPairCut_weight_eq {V : Type u} [Finite V] {G : Digraph V} (w : V → ℕ)
    {s t : V} (hne : s ≠ t) (hnadj : ¬G.Adj s t) :
    ∃ c : DirectedVertexCut G, c.IsPairCut s t ∧
      (c.weight w : ℕ∞) = directedPairMinVertexCut G w s t := by
  classical
  have := Fintype.ofFinite V
  let α := {c : DirectedVertexCut G // c.IsPairCut s t}
  have : Nonempty α :=
    ⟨⟨DirectedVertexCut.ofNonEdge hne hnadj, DirectedVertexCut.ofNonEdge_isPairCut hne hnadj⟩⟩
  obtain ⟨⟨c, hc⟩, hmin⟩ := exists_eq_iInf_natCast (fun x : α ↦ x.1.weight w)
  refine ⟨c, hc, ?_⟩
  rw [hmin]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦ iInf_le (fun x : α ↦ (x.1.weight w : ℕ∞)) ⟨d, hd⟩
  · refine le_iInf fun x ↦ iInf₂_le x.1 x.2

/-- If `s ≠ t` and `{s, t} ∉ E(H)`, then `undirectedPairMinVertexCut H w s t` is attained. -/
theorem exists_undirectedPairCut_weight_eq {W : Type u} [Finite W] {H : SimpleGraph W} (w : W → ℕ)
    {s t : W} (hne : s ≠ t) (hnadj : ¬H.Adj s t) :
    ∃ c : UndirectedVertexCut H, c.IsPairCut s t ∧
      (c.weight w : ℕ∞) = undirectedPairMinVertexCut H w s t := by
  classical
  have := Fintype.ofFinite W
  let α := {c : UndirectedVertexCut H // c.IsPairCut s t}
  have : Nonempty α :=
    ⟨⟨UndirectedVertexCut.ofNonEdge hne hnadj, UndirectedVertexCut.ofNonEdge_isPairCut hne hnadj⟩⟩
  obtain ⟨⟨c, hc⟩, hmin⟩ := exists_eq_iInf_natCast (fun x : α ↦ x.1.weight w)
  refine ⟨c, hc, ?_⟩
  rw [hmin]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun d hd ↦ iInf_le (fun x : α ↦ (x.1.weight w : ℕ∞)) ⟨d, hd⟩
  · refine le_iInf fun x ↦ iInf₂_le x.1 x.2

end Papers.arxiv_2508_20305
