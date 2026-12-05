module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum

/-!
# Critical $r$-Degenerate Bipartite Graph Construction

For every integer `r ≥ 2`, this module constructs the bipartite critical `r`-degenerate graph
`SimpleGraph.criticalDegenerateGraph r` on `3 * r + 2` vertices from Section 1 of Dong, Gao, and
Liu, *Bipartite Turán problems via graph gluing* (`arXiv:2501.12953`):

1. Start with a complete bipartite graph $K_{r, r + 1}$ with parts $X = \{x_0, \dots, x_{r-1}\}$
   and $Y = \{y_0, \dots, y_r\}$.
2. For each $i \in \{0, \dots, r - 1\}$, add a vertex $z_i$ adjacent to all vertices of
   $Y \setminus \{y_i\}$ (all $r$-element subsets of $Y$ except $Y \setminus \{y_r\}$).
3. Add a vertex $w$ adjacent to all $z_0, \dots, z_{r - 1}$.

We prove that `criticalDegenerateGraph r` is bipartite (with explicit bipartition
`(X ∪ Z, Y ∪ {w})`), connected for `1 ≤ r`, `r`-subgraph-degenerate via an explicit
`r`-degeneracy ordering `(X, Y, Z, w)`, has exact vertex degrees with `w` being the unique
vertex of degree `r` and every other vertex having degree at least `r + 1` for `2 ≤ r`, and has
at least `2` edges for `2 ≤ r`.

## Main declarations

- `SimpleGraph.CriticalDegenerateVertex`, `SimpleGraph.criticalDegenerateVertexEquiv`,
  `SimpleGraph.card_criticalDegenerateVertex`
- `SimpleGraph.criticalDegenerateGraph`, `SimpleGraph.criticalDegenerateGraph_adj_iff`,
  `SimpleGraph.criticalDegenerateGraph_isBipartiteWith`,
  `SimpleGraph.criticalDegenerateGraph_isBipartite`
- `SimpleGraph.criticalDegenerateGraph_connected`
- `SimpleGraph.degree_criticalDegenerateGraph_w`,
  `SimpleGraph.degree_criticalDegenerateGraph_x`,
  `SimpleGraph.degree_criticalDegenerateGraph_z`,
  `SimpleGraph.degree_criticalDegenerateGraph_y`,
  `SimpleGraph.criticalDegenerateGraph_degree_ge_of_ne_w`
- `SimpleGraph.criticalDegenerateOrdering`,
  `SimpleGraph.criticalDegenerateGraph_isDegeneracyOrdering`,
  `SimpleGraph.criticalDegenerateGraph_isSubgraphDegenerate`,
  `SimpleGraph.two_le_card_edgeSet_criticalDegenerateGraph`

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (Section 1, lines 143–189,
Figure 1):
- Three-step construction of a bipartite critical $r$-degenerate graph for $r \ge 2$:
  `CriticalDegenerateVertex`, `criticalDegenerateGraph`,
  `criticalDegenerateGraph_isBipartiteWith`, `criticalDegenerateGraph_isBipartite`,
  `criticalDegenerateGraph_connected`.
- Degree counts showing $w$ is the unique vertex of degree $r$ and every other vertex has degree
  at least $r + 1$: `degree_criticalDegenerateGraph_w`, `degree_criticalDegenerateGraph_x`,
  `degree_criticalDegenerateGraph_z`, `degree_criticalDegenerateGraph_y`,
  `criticalDegenerateGraph_degree_ge_of_ne_w`.
- $r$-degeneracy and nontriviality: `criticalDegenerateOrdering`,
  `criticalDegenerateGraph_isDegeneracyOrdering`,
  `criticalDegenerateGraph_isSubgraphDegenerate`,
  `two_le_card_edgeSet_criticalDegenerateGraph`.
-/

@[expose] public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2501_12953

/-! ### Vertex Type and Cardinality -/

/-- Vertex type of the critical `r`-degenerate bipartite graph on `3 * r + 2` vertices:
parts `X = {x i | i : Fin r}`, `Y = {y j | j : Fin (r + 1)}`, `Z = {z i | i : Fin r}`, and the
unique degree-`r` vertex `w`. -/
inductive CriticalDegenerateVertex (r : ℕ) : Type
  /-- Left vertices of the base complete bipartite graph $K_{r, r + 1}$. -/
  | x : Fin r → CriticalDegenerateVertex r
  /-- Right vertices of the base complete bipartite graph $K_{r, r + 1}$. -/
  | y : Fin (r + 1) → CriticalDegenerateVertex r
  /-- Vertices adjacent to $r$-element subsets $Y \setminus \{y_i\}$ for $i < r$. -/
  | z : Fin r → CriticalDegenerateVertex r
  /-- The unique vertex of degree $r$, adjacent to every $z_i$. -/
  | w : CriticalDegenerateVertex r
  deriving DecidableEq

/-- Explicit equivalence identifying `CriticalDegenerateVertex r` with a disjoint sum of finite
index types. -/
def criticalDegenerateVertexEquiv (r : ℕ) :
    CriticalDegenerateVertex r ≃ (Fin r ⊕ Fin (r + 1)) ⊕ (Fin r ⊕ Unit) where
  toFun
    | .x i => .inl (.inl i)
    | .y j => .inl (.inr j)
    | .z i => .inr (.inl i)
    | .w => .inr (.inr ())
  invFun
    | .inl (.inl i) => .x i
    | .inl (.inr j) => .y j
    | .inr (.inl i) => .z i
    | .inr (.inr ()) => .w
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with (i | j) | (i | ⟨⟩) <;> rfl

/-- `Fintype` instance on `CriticalDegenerateVertex r` transported from the sum equivalence. -/
instance instFintypeCriticalDegenerateVertex (r : ℕ) :
    Fintype (CriticalDegenerateVertex r) :=
  Fintype.ofEquiv _ (criticalDegenerateVertexEquiv r).symm

/-- `CriticalDegenerateVertex r` has cardinality `3 * r + 2`. -/
@[simp]
theorem card_criticalDegenerateVertex (r : ℕ) :
    Fintype.card (CriticalDegenerateVertex r) = 3 * r + 2 := by
  rw [Fintype.card_congr (criticalDegenerateVertexEquiv r)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-! ### Graph Definition, Adjacency, and Bipartition -/

/-- Adjacency predicate for `SimpleGraph.criticalDegenerateGraph r`. -/
def criticalDegenerateAdj (r : ℕ) :
    CriticalDegenerateVertex r → CriticalDegenerateVertex r → Prop
  | .x _, .y _ => True
  | .y _, .x _ => True
  | .z i, .y j => j.val ≠ i.val
  | .y j, .z i => j.val ≠ i.val
  | .w, .z _ => True
  | .z _, .w => True
  | _, _ => False

/-- Decidability of `SimpleGraph.criticalDegenerateAdj`. -/
instance instDecidableRelCriticalDegenerateAdj (r : ℕ) :
    DecidableRel (criticalDegenerateAdj r) := by
  intro u v
  cases u <;> cases v <;> dsimp [criticalDegenerateAdj] <;> infer_instance

/-- The bipartite critical `r`-degenerate graph on `CriticalDegenerateVertex r`:
- `x i ~ y j` for all `i : Fin r`, `j : Fin (r + 1)`;
- `z i ~ y j` iff `j.val ≠ i.val`;
- `w ~ z i` for all `i : Fin r`. -/
def criticalDegenerateGraph (r : ℕ) : SimpleGraph (CriticalDegenerateVertex r) where
  Adj := criticalDegenerateAdj r
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun v h ↦ by cases v <;> exact h⟩

/-- Decidable adjacency instance for `SimpleGraph.criticalDegenerateGraph`. -/
instance instDecidableRelCriticalDegenerateGraphAdj (r : ℕ) :
    DecidableRel (criticalDegenerateGraph r).Adj :=
  instDecidableRelCriticalDegenerateAdj r

/-- Adjacency characterization for `SimpleGraph.criticalDegenerateGraph`. -/
theorem criticalDegenerateGraph_adj_iff (r : ℕ) (u v : CriticalDegenerateVertex r) :
    (criticalDegenerateGraph r).Adj u v ↔ criticalDegenerateAdj r u v :=
  Iff.rfl

@[simp]
theorem criticalDegenerateGraph_adj_x_y (r : ℕ) (i : Fin r) (j : Fin (r + 1)) :
    (criticalDegenerateGraph r).Adj (.x i) (.y j) := trivial

@[simp]
theorem criticalDegenerateGraph_adj_y_x (r : ℕ) (j : Fin (r + 1)) (i : Fin r) :
    (criticalDegenerateGraph r).Adj (.y j) (.x i) := trivial

@[simp]
theorem criticalDegenerateGraph_adj_z_y (r : ℕ) (i : Fin r) (j : Fin (r + 1)) :
    (criticalDegenerateGraph r).Adj (.z i) (.y j) ↔ j.val ≠ i.val := Iff.rfl

@[simp]
theorem criticalDegenerateGraph_adj_y_z (r : ℕ) (j : Fin (r + 1)) (i : Fin r) :
    (criticalDegenerateGraph r).Adj (.y j) (.z i) ↔ j.val ≠ i.val := Iff.rfl

@[simp]
theorem criticalDegenerateGraph_adj_w_z (r : ℕ) (i : Fin r) :
    (criticalDegenerateGraph r).Adj .w (.z i) := trivial

@[simp]
theorem criticalDegenerateGraph_adj_z_w (r : ℕ) (i : Fin r) :
    (criticalDegenerateGraph r).Adj (.z i) .w := trivial

/-- The left bipartition class `{x i | i : Fin r} ∪ {z i | i : Fin r}` of
`SimpleGraph.criticalDegenerateGraph r`. -/
def criticalDegenerateLeftPart (r : ℕ) : Set (CriticalDegenerateVertex r) :=
  {v | (∃ i, v = .x i) ∨ ∃ i, v = .z i}

/-- The right bipartition class `{y j | j : Fin (r + 1)} ∪ {w}` of
`SimpleGraph.criticalDegenerateGraph r`. -/
def criticalDegenerateRightPart (r : ℕ) : Set (CriticalDegenerateVertex r) :=
  {v | (∃ j, v = .y j) ∨ v = .w}

@[simp]
theorem mem_criticalDegenerateLeftPart_x (r : ℕ) (i : Fin r) :
    CriticalDegenerateVertex.x i ∈ criticalDegenerateLeftPart r :=
  Or.inl ⟨i, rfl⟩

@[simp]
theorem mem_criticalDegenerateLeftPart_z (r : ℕ) (i : Fin r) :
    CriticalDegenerateVertex.z i ∈ criticalDegenerateLeftPart r :=
  Or.inr ⟨i, rfl⟩

@[simp]
theorem mem_criticalDegenerateRightPart_y (r : ℕ) (j : Fin (r + 1)) :
    CriticalDegenerateVertex.y j ∈ criticalDegenerateRightPart r :=
  Or.inl ⟨j, rfl⟩

@[simp]
theorem mem_criticalDegenerateRightPart_w (r : ℕ) :
    CriticalDegenerateVertex.w ∈ criticalDegenerateRightPart r :=
  Or.inr rfl

/-- `criticalDegenerateGraph r` is bipartite with parts `{x i, z i}` and `{y j, w}`. -/
theorem criticalDegenerateGraph_isBipartiteWith (r : ℕ) :
    (criticalDegenerateGraph r).IsBipartiteWith
      (criticalDegenerateLeftPart r) (criticalDegenerateRightPart r) where
  disjoint := by
    rw [Set.disjoint_left]
    intro v hvL hvR
    rcases hvL with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases hvR with ⟨j, h⟩ | h <;> cases h
  mem_of_adj u v huv := by
    cases u with
    | x i =>
      cases v with
      | y j => exact Or.inl ⟨Or.inl ⟨i, rfl⟩, Or.inl ⟨j, rfl⟩⟩
      | x _ | z _ | w => cases huv
    | y j =>
      cases v with
      | x i => exact Or.inr ⟨Or.inl ⟨j, rfl⟩, Or.inl ⟨i, rfl⟩⟩
      | z i => exact Or.inr ⟨Or.inl ⟨j, rfl⟩, Or.inr ⟨i, rfl⟩⟩
      | y _ | w => cases huv
    | z i =>
      cases v with
      | y j => exact Or.inl ⟨Or.inr ⟨i, rfl⟩, Or.inl ⟨j, rfl⟩⟩
      | w => exact Or.inl ⟨Or.inr ⟨i, rfl⟩, Or.inr rfl⟩
      | x _ | z _ => cases huv
    | w =>
      cases v with
      | z i => exact Or.inr ⟨Or.inr rfl, Or.inr ⟨i, rfl⟩⟩
      | x _ | y _ | w => cases huv

/-- `criticalDegenerateGraph r` is bipartite for every `r : ℕ`. -/
theorem criticalDegenerateGraph_isBipartite (r : ℕ) :
    (criticalDegenerateGraph r).IsBipartite :=
  (criticalDegenerateGraph_isBipartiteWith r).isBipartite

/-! ### Connectivity -/

/-- For every `1 ≤ r`, `criticalDegenerateGraph r` is connected. -/
theorem criticalDegenerateGraph_connected {r : ℕ} (hr : 1 ≤ r) :
    (criticalDegenerateGraph r).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let i0 : Fin r := ⟨0, hr⟩
  let jr : Fin (r + 1) := Fin.last r
  refine ⟨.y jr, fun v ↦ ?_⟩
  have hyz0 : (criticalDegenerateGraph r).Adj (.y jr) (.z i0) := by
    change jr.val ≠ i0.val
    simp only [jr, i0, Fin.val_last]
    omega
  cases v with
  | x i => exact (criticalDegenerateGraph_adj_y_x r jr i).reachable
  | y j =>
    exact (criticalDegenerateGraph_adj_y_x r jr i0).reachable.trans
      (criticalDegenerateGraph_adj_x_y r i0 j).reachable
  | z i =>
    exact hyz0.reachable.trans <|
      (criticalDegenerateGraph_adj_z_w r i0).reachable.trans
        (criticalDegenerateGraph_adj_w_z r i).reachable
  | w =>
    exact hyz0.reachable.trans (criticalDegenerateGraph_adj_z_w r i0).reachable

/-! ### Exact Vertex Degrees -/

/-- The vertex `w` has degree `r` in `criticalDegenerateGraph r`. -/
theorem degree_criticalDegenerateGraph_w (r : ℕ) :
    (criticalDegenerateGraph r).degree .w = r := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (criticalDegenerateGraph r).neighborFinset .w =
      (Finset.univ : Finset (Fin r)).image CriticalDegenerateVertex.z := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    cases v <;> simp [criticalDegenerateGraph, criticalDegenerateAdj]
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  simp

/-- Every vertex `x i` has degree `r + 1` in `criticalDegenerateGraph r`. -/
theorem degree_criticalDegenerateGraph_x (r : ℕ) (i : Fin r) :
    (criticalDegenerateGraph r).degree (.x i) = r + 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (criticalDegenerateGraph r).neighborFinset (.x i) =
      (Finset.univ : Finset (Fin (r + 1))).image CriticalDegenerateVertex.y := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
    cases v <;> simp [criticalDegenerateGraph, criticalDegenerateAdj]
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
  simp

/-- Every vertex `z i` has degree `r + 1` in `criticalDegenerateGraph r`. -/
theorem degree_criticalDegenerateGraph_z (r : ℕ) (i : Fin r) :
    (criticalDegenerateGraph r).degree (.z i) = r + 1 := by
  rw [← card_neighborFinset_eq_degree]
  let iY : Fin (r + 1) := i.castSucc
  have hset : (criticalDegenerateGraph r).neighborFinset (.z i) =
      insert .w ((Finset.univ.erase iY).image CriticalDegenerateVertex.y) := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    cases v with
    | x _ => simp [criticalDegenerateGraph, criticalDegenerateAdj]
    | y j =>
      simp only [criticalDegenerateGraph_adj_z_y, reduceCtorEq, false_or,
        CriticalDegenerateVertex.y.injEq]
      exact ⟨fun h ↦ ⟨j, fun heq ↦ h (by simpa [iY] using congrArg Fin.val heq), rfl⟩,
        fun ⟨k, hk, hkj⟩ ↦ hkj ▸ fun h ↦ hk (Fin.ext (by simpa [iY] using h))⟩
    | z _ => simp [criticalDegenerateGraph, criticalDegenerateAdj]
    | w => simp
  have hy_inj : Function.Injective (CriticalDegenerateVertex.y (r := r)) :=
    fun _ _ h ↦ by cases h; rfl
  rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hy_inj,
    Finset.card_erase_of_mem (Finset.mem_univ iY), Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact degree of `y j` in `criticalDegenerateGraph r`: `2 * r` when `j.val = r`, and
`2 * r - 1` when `j.val < r`. -/
theorem degree_criticalDegenerateGraph_y {r : ℕ} (j : Fin (r + 1)) :
    (criticalDegenerateGraph r).degree (.y j) = if j.val = r then 2 * r else 2 * r - 1 := by
  rw [← card_neighborFinset_eq_degree]
  let sx : Finset (CriticalDegenerateVertex r) :=
    (Finset.univ : Finset (Fin r)).image CriticalDegenerateVertex.x
  let sz : Finset (CriticalDegenerateVertex r) :=
    ((Finset.univ : Finset (Fin r)).filter fun i : Fin r ↦ j.val ≠ i.val).image
      CriticalDegenerateVertex.z
  have hset : (criticalDegenerateGraph r).neighborFinset (.y j) = sx ∪ sz := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, sx, sz]
    cases v with
    | x i => simp
    | y _ => simp [criticalDegenerateGraph, criticalDegenerateAdj]
    | z i => simp
    | w => simp [criticalDegenerateGraph, criticalDegenerateAdj]
  have hdisj : Disjoint sx sz := by
    rw [Finset.disjoint_left]
    intro v hvx hvz
    rcases Finset.mem_image.mp hvx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hvz with ⟨k, _, h⟩
    cases h
  have hcardx : #sx = r := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
    simp
  have hcardz : #sz = #((Finset.univ : Finset (Fin r)).filter fun i : Fin r ↦ j.val ≠ i.val) :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)
  rw [hset, Finset.card_union_of_disjoint hdisj, hcardx, hcardz]
  split_ifs with hj
  · have hfilt : ((Finset.univ : Finset (Fin r)).filter fun i : Fin r ↦ j.val ≠ i.val) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, ne_eq]
      omega
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega
  · have hjlt : j.val < r := by omega
    let jZ : Fin r := ⟨j.val, hjlt⟩
    have hfilt : ((Finset.univ : Finset (Fin r)).filter fun i : Fin r ↦ j.val ≠ i.val) =
        Finset.univ.erase jZ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff, jZ]
      exact ne_comm
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ jZ), Finset.card_univ, Fintype.card_fin]
    omega

/-- For `2 ≤ r`, every vertex other than `w` has degree at least `r + 1` in
`criticalDegenerateGraph r`. -/
theorem criticalDegenerateGraph_degree_ge_of_ne_w {r : ℕ} (hr : 2 ≤ r)
    {v : CriticalDegenerateVertex r} (hv : v ≠ .w) :
    r + 1 ≤ (criticalDegenerateGraph r).degree v := by
  cases v with
  | x i => rw [degree_criticalDegenerateGraph_x]
  | z i => rw [degree_criticalDegenerateGraph_z]
  | y j =>
    rw [degree_criticalDegenerateGraph_y]
    split_ifs <;> omega
  | w => exact (hv rfl).elim

/-! ### Explicit `r`-Degeneracy Ordering and Edge Lower Bound -/

/-- Explicit vertex ordering `Fin (3 * r + 2) ≃ CriticalDegenerateVertex r` placing
`X` at indices `[0, r)`, `Y` at `[r, 2 * r + 1)`, `Z` at `[2 * r + 1, 3 * r + 1)`, and
`w` at index `3 * r + 1`. -/
def criticalDegenerateOrdering (r : ℕ) : Fin (3 * r + 2) ≃ CriticalDegenerateVertex r where
  toFun k :=
    if h1 : k.val < r then .x ⟨k.val, h1⟩
    else if h2 : k.val < 2 * r + 1 then .y ⟨k.val - r, by omega⟩
    else if h3 : k.val < 3 * r + 1 then .z ⟨k.val - (2 * r + 1), by omega⟩
    else .w
  invFun
    | .x i => ⟨i.val, by omega⟩
    | .y j => ⟨r + j.val, by omega⟩
    | .z i => ⟨2 * r + 1 + i.val, by omega⟩
    | .w => ⟨3 * r + 1, by omega⟩
  left_inv k := by
    apply Fin.ext
    by_cases h1 : k.val < r
    · simp [h1]
    · by_cases h2 : k.val < 2 * r + 1
      · simp only [h1, ↓reduceDIte, h2]
        omega
      · by_cases h3 : k.val < 3 * r + 1
        · simp only [h1, ↓reduceDIte, h2, h3]
          omega
        · simp only [h1, ↓reduceDIte, h2, h3]
          omega
  right_inv v := by
    cases v with
    | x i => simp [i.isLt]
    | y j =>
      have h1 : ¬ (r + j.val < r) := by omega
      have h2 : r + j.val < 2 * r + 1 := by omega
      simp [h1, h2]
    | z i =>
      have h1 : ¬ (2 * r + 1 + i.val < r) := by omega
      have h2 : ¬ (2 * r + 1 + i.val < 2 * r + 1) := by omega
      have h3 : 2 * r + 1 + i.val < 3 * r + 1 := by omega
      simp [h1, h2, h3]
    | w =>
      have h1 : ¬ (3 * r + 1 < r) := by omega
      have h2 : ¬ (3 * r + 1 < 2 * r + 1) := by omega
      simp [h1, h2]

@[simp]
private lemma criticalDegenerateOrdering_symm_x (r : ℕ) (i : Fin r) :
    ((criticalDegenerateOrdering r).symm (.x i)).val = i.val := rfl

@[simp]
private lemma criticalDegenerateOrdering_symm_y (r : ℕ) (j : Fin (r + 1)) :
    ((criticalDegenerateOrdering r).symm (.y j)).val = r + j.val := rfl

@[simp]
private lemma criticalDegenerateOrdering_symm_z (r : ℕ) (i : Fin r) :
    ((criticalDegenerateOrdering r).symm (.z i)).val = 2 * r + 1 + i.val := rfl

@[simp]
private lemma criticalDegenerateOrdering_symm_w (r : ℕ) :
    ((criticalDegenerateOrdering r).symm .w).val = 3 * r + 1 := rfl

private lemma criticalDegenerateOrdering_val_eq {r : ℕ} {k : Fin (3 * r + 2)}
    {v : CriticalDegenerateVertex r} (h : criticalDegenerateOrdering r k = v) :
    k.val = ((criticalDegenerateOrdering r).symm v).val := by
  simpa using congrArg (fun u ↦ ((criticalDegenerateOrdering r).symm u).val) h

/-- `criticalDegenerateOrdering r` is an `r`-degeneracy ordering of `criticalDegenerateGraph r`. -/
theorem criticalDegenerateGraph_isDegeneracyOrdering (r : ℕ) :
    (criticalDegenerateGraph r).IsDegeneracyOrdering r (criticalDegenerateOrdering r) := by
  rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  intro k
  let ord := criticalDegenerateOrdering r
  cases hv : ord k with
  | x i =>
    have hk : k.val = i.val := criticalDegenerateOrdering_val_eq hv
    have hempty : (criticalDegenerateGraph r).earlierNeighborFinset ord k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rcases mem_earlierNeighborFinset.mp hm with ⟨hmlt, hadj⟩
      rw [hv] at hadj
      cases hmv : ord m with
      | y j =>
        have hmval : m.val = r + j.val := criticalDegenerateOrdering_val_eq hmv
        have hlt : m.val < k.val := hmlt
        omega
      | x _ | z _ | w => rw [hmv] at hadj; exact hadj
    rw [hempty]
    simp
  | y j =>
    have hk : k.val = r + j.val := criticalDegenerateOrdering_val_eq hv
    have hsub : (criticalDegenerateGraph r).earlierNeighborFinset ord k ⊆
        (Finset.univ : Finset (Fin r)).image fun i ↦ ord.symm (.x i) := by
      intro m hm
      rcases mem_earlierNeighborFinset.mp hm with ⟨hmlt, hadj⟩
      rw [hv] at hadj
      cases hmv : ord m with
      | x i =>
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← hmv, ord.symm_apply_apply]⟩
      | z i =>
        have hmval : m.val = 2 * r + 1 + i.val := criticalDegenerateOrdering_val_eq hmv
        have hlt : m.val < k.val := hmlt
        omega
      | y _ | w => rw [hmv] at hadj; exact hadj.elim
    calc #((criticalDegenerateGraph r).earlierNeighborFinset ord k)
        ≤ #((Finset.univ : Finset (Fin r)).image fun i ↦ ord.symm (.x i)) :=
          Finset.card_le_card hsub
      _ ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_image_le
      _ = r := by simp
  | z i =>
    have hk : k.val = 2 * r + 1 + i.val := criticalDegenerateOrdering_val_eq hv
    let iY : Fin (r + 1) := i.castSucc
    have hsub : (criticalDegenerateGraph r).earlierNeighborFinset ord k ⊆
        ((Finset.univ : Finset (Fin (r + 1))).erase iY).image fun j ↦ ord.symm (.y j) := by
      intro m hm
      rcases mem_earlierNeighborFinset.mp hm with ⟨hmlt, hadj⟩
      rw [hv] at hadj
      cases hmv : ord m with
      | y j =>
        rw [hmv] at hadj
        have hne : j ≠ iY := fun heq ↦ hadj (by simpa [iY] using congrArg Fin.val heq)
        exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩,
          by rw [← hmv, ord.symm_apply_apply]⟩
      | w =>
        have hmval : m.val = 3 * r + 1 := criticalDegenerateOrdering_val_eq hmv
        have hlt : m.val < k.val := hmlt
        omega
      | x _ | z _ => rw [hmv] at hadj; exact hadj.elim
    calc #((criticalDegenerateGraph r).earlierNeighborFinset ord k)
        ≤ #(((Finset.univ : Finset (Fin (r + 1))).erase iY).image fun j ↦ ord.symm (.y j)) :=
          Finset.card_le_card hsub
      _ ≤ #((Finset.univ : Finset (Fin (r + 1))).erase iY) := Finset.card_image_le
      _ = r := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ iY), Finset.card_univ, Fintype.card_fin]
          omega
  | w =>
    have hsub : (criticalDegenerateGraph r).earlierNeighborFinset ord k ⊆
        (Finset.univ : Finset (Fin r)).image fun i ↦ ord.symm (.z i) := by
      intro m hm
      rcases mem_earlierNeighborFinset.mp hm with ⟨_, hadj⟩
      rw [hv] at hadj
      cases hmv : ord m with
      | z i =>
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← hmv, ord.symm_apply_apply]⟩
      | x _ | y _ | w => rw [hmv] at hadj; exact hadj.elim
    calc #((criticalDegenerateGraph r).earlierNeighborFinset ord k)
        ≤ #((Finset.univ : Finset (Fin r)).image fun i ↦ ord.symm (.z i)) :=
          Finset.card_le_card hsub
      _ ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_image_le
      _ = r := by simp

/-- For every `r : ℕ`, `criticalDegenerateGraph r` is `r`-subgraph-degenerate. -/
theorem criticalDegenerateGraph_isSubgraphDegenerate (r : ℕ) :
    (criticalDegenerateGraph r).IsSubgraphDegenerate r :=
  (criticalDegenerateGraph_isDegeneracyOrdering r).isSubgraphDegenerate

/-- For every `2 ≤ r`, `criticalDegenerateGraph r` has at least `2` edges. -/
theorem two_le_card_edgeSet_criticalDegenerateGraph {r : ℕ} (hr : 2 ≤ r) :
    2 ≤ (criticalDegenerateGraph r).edgeSet.ncard := by
  let i0 : Fin r := ⟨0, by omega⟩
  let j0 : Fin (r + 1) := ⟨0, by omega⟩
  let j1 : Fin (r + 1) := ⟨1, by omega⟩
  let e0 : Sym2 (CriticalDegenerateVertex r) := s(.x i0, .y j0)
  let e1 : Sym2 (CriticalDegenerateVertex r) := s(.x i0, .y j1)
  have hne : e0 ≠ e1 := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_, hy⟩ | ⟨hxy, _⟩
    · have := congrArg Fin.val (CriticalDegenerateVertex.y.inj hy)
      simp [j0, j1] at this
    · cases hxy
  have hsub : ({e0, e1} : Set (Sym2 (CriticalDegenerateVertex r))) ⊆
      (criticalDegenerateGraph r).edgeSet := by
    intro e he
    rcases he with rfl | rfl
    · exact criticalDegenerateGraph_adj_x_y r i0 j0
    · exact criticalDegenerateGraph_adj_x_y r i0 j1
  calc 2 = ({e0, e1} : Set (Sym2 (CriticalDegenerateVertex r))).ncard :=
        (Set.ncard_pair hne).symm
    _ ≤ (criticalDegenerateGraph r).edgeSet.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

end Papers.arxiv_2501_12953
