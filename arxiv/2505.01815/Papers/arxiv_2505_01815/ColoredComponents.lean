module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Michael A. Henning, "Paired
   domination in graphs with minimum degree four", arXiv:2505.01815,
   https://arxiv.org/abs/2505.01815, DOI: https://doi.org/10.1016/j.disc.2025.114923. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01815.ColoredGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Amber Path/Cycle Components and Colored-Graph Component Dichotomy

Structural decomposition of the amber graph $G[A]$ and of the active (non-cyan) colored graph
$G_D[A \cup B]$ for the paired-domination upper bound on minimum-degree-$4$ graphs:

1. **Amber-graph components, path/cycle coordinate extractors, and $P_1$/$P_2$ dichotomy**:
   equality of component degree in `amberGraph G D` with ambient `amberDegree G D`, explicit
   injective vertex numberings `Fin k → V` for path components $P_k$ and cycle components $C_k$ of
   $G[A]$ together with exact `amberNeighborFinset` and `amberDegree` formulas at endpoints,
   interior vertices, and cycle vertices, and the post-long-path/cycle $P_1$/$P_2$ dichotomy
   forcing $\Delta_A(A) \le 1$ (via
   `SimpleGraph.Connected.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two` from
   `PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount`).
2. **Active colored graph $G_D[A \cup B]$, Type-1 / Type-2 components, and alternating cycles**:
   the induced active colored graph `activeColoredGraph`, component-support closure
   between amber and beige vertices, Type-1 and Type-2 component predicates
   (`IsTypeOneComponent`, `IsTypeTwoComponent`), the Type-1 / Type-2
   component dichotomy when $\Delta_A(A) \le 1$, $B = B_2$, and no $B_2$-vertex bridges $P_1$- and
   $P_2$-vertices, and extraction of an alternating amber–beige cycle $v_0 u_0 v_1 u_1 \dots
   v_{k-1} u_{k-1} v_0$ ($k \ge 2$) in any Type-1 component when $\delta(G) \ge 4$.

## Main declarations

- **Amber-graph components and $P_k$ / $C_k$ coordinate extractors**:
  `degree_toSimpleGraph_amberGraph`,
  `exists_amber_path_of_iso_pathGraph`,
  `amberNeighborFinset_eq_empty_of_amber_path_one`,
  `amberDegree_eq_zero_of_amber_path_one`,
  `amberNeighborFinset_zero_of_amber_path_two`,
  `amberNeighborFinset_one_of_amber_path_two`,
  `amberDegree_eq_one_of_amber_path_two`,
  `amberNeighborFinset_zero_of_amber_path`,
  `amberDegree_zero_of_amber_path`,
  `amberNeighborFinset_last_of_amber_path`,
  `amberDegree_last_of_amber_path`,
  `amberNeighborFinset_interior_of_amber_path`,
  `amberDegree_interior_of_amber_path`,
  `exists_amber_cycle_of_iso_cycleGraph`,
  `nonempty_iso_pathGraph_one_or_two_of_no_long_path_or_cycle`,
  `maxAmberDegreeAmber_le_one_of_no_long_path_or_cycle`,
  `nonempty_iso_pathGraph_one_iff_amberDegree_eq_zero`,
  `nonempty_iso_pathGraph_two_iff_amberDegree_eq_one`.
- **Active colored graph $G_D[A \cup B]$, Type-1 / Type-2 components, and alternating cycles**:
  `activeColoredGraph`, `activeColoredGraph_adj`,
  `mem_supp_activeColoredGraph_of_coloredGraph_adj`,
  `mem_amberSet_union_beigeSet_and_mem_supp_of_coloredGraph_adj`,
  `IsTypeOneComponent`, `isTypeOneComponent_iff`,
  `IsTypeTwoComponent`, `isTypeTwoComponent_iff`,
  `isTypeOneComponent_or_isTypeTwoComponent`,
  `IsTypeOneComponent.four_le_beigeDegree`,
  `IsTypeOneComponent.exists_alternating_cycle`,
  `IsTypeTwoComponent.three_le_beigeDegree`,
  `IsTypeTwoComponent.exists_isPerfectMatching_amber`.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- Preamble to `\label{c:claim6}` and `\label{c:claim6}`–`\label{c:claim7}` (path and cycle
  component decomposition of $G[A]$ when $\Delta_A(A) \le 2$, coordinate numberings of $P_k$- and
  $C_k$-components, and post-elimination reduction to $P_1$- and $P_2$-components with
  $\Delta_A(A) \le 1$ through `\label{c:claim9}`):
  `degree_toSimpleGraph_amberGraph`,
  `exists_amber_path_of_iso_pathGraph`,
  `exists_amber_cycle_of_iso_cycleGraph`,
  `nonempty_iso_pathGraph_one_or_two_of_no_long_path_or_cycle`,
  `maxAmberDegreeAmber_le_one_of_no_long_path_or_cycle`,
  `nonempty_iso_pathGraph_one_iff_amberDegree_eq_zero`,
  `nonempty_iso_pathGraph_two_iff_amberDegree_eq_one`.
- Preamble to `\label{c:claim11}` and `\label{c:claim11}`–`\label{c:claim12}` (active colored
  graph $G_D[A \cup B]$, decomposition into Type-1 and Type-2 components once $B = B_2$ and no
  beige vertex bridges $P_1$- and $P_2$-components, and alternating even amber–beige cycle
  $C^1 \colon v_1 u_1 \dots v_k u_k v_1$ in a Type-1 component):
  `activeColoredGraph`, `IsTypeOneComponent`,
  `IsTypeTwoComponent`, `isTypeOneComponent_or_isTypeTwoComponent`,
  `IsTypeOneComponent.four_le_beigeDegree`,
  `IsTypeOneComponent.exists_alternating_cycle`,
  `IsTypeTwoComponent.three_le_beigeDegree`,
  `IsTypeTwoComponent.exists_isPerfectMatching_amber`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01815

open SimpleGraph

/-! ### 2. Amber-Graph Components, Coordinate Extractors, and $P_1$/$P_2$ Dichotomy -/

section AmberComponents

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Set V}

/-- For any connected component `C` of `amberGraph G D` and vertex `x : C`, the degree of `x` in
`C.toSimpleGraph` equals its ambient amber-degree `amberDegree G D x.1.1`. -/
theorem degree_toSimpleGraph_amberGraph
    (C : (amberGraph G D).ConnectedComponent) (x : C)
    [Fintype (C.toSimpleGraph.neighborSet x)] :
    C.toSimpleGraph.degree x = amberDegree G D x.1.1 := by
  classical
  rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, amberDegree_def]
  refine Finset.card_bij (fun y _ ↦ y.1.1) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
    (fun u hu ↦ ?_)
  · exact mem_amberNeighborFinset.mpr ⟨(C.toSimpleGraph.mem_neighborFinset _ _).mp hy, y.1.2⟩
  · exact Subtype.ext (Subtype.ext h)
  · obtain ⟨hadj, huA⟩ := mem_amberNeighborFinset.mp hu
    have hadjA : (amberGraph G D).Adj x.1 ⟨u, huA⟩ := amberGraph_adj.mpr hadj
    exact ⟨⟨⟨u, huA⟩, C.mem_supp_of_adj_mem_supp x.2 hadjA⟩,
      (C.toSimpleGraph.mem_neighborFinset _ _).mpr hadjA, rfl⟩

lemma degree_toSimpleGraph_amberGraph_le_maxAmberDegreeAmber
    (C : (amberGraph G D).ConnectedComponent) (x : C)
    [Fintype (C.toSimpleGraph.neighborSet x)] :
    C.toSimpleGraph.degree x ≤ maxAmberDegreeAmber G D := by
  rw [degree_toSimpleGraph_amberGraph C x]
  exact amberDegree_le_maxAmberDegreeAmber x.1.2

/-- **Path-component coordinate extractor** for `amberGraph G D`: an isomorphism
`C.toSimpleGraph ≃g pathGraph k` yields an injective vertex numbering `v : Fin k → V` parametrizing
`C` with consecutive-index `G`-adjacency and `amberNeighborFinset` characterization. -/
theorem exists_amber_path_of_iso_pathGraph {C : (amberGraph G D).ConnectedComponent} {k : ℕ}
    (e : C.toSimpleGraph ≃g pathGraph k) :
    ∃ v : Fin k → V,
      Function.Injective v ∧
      (∀ i, v i ∈ amberSet G D) ∧
      (∀ y : V, (∃ hy : y ∈ amberSet G D,
        (amberGraph G D).connectedComponentMk ⟨y, hy⟩ = C) ↔ y ∈ Set.range v) ∧
      (∀ i j : Fin k, G.Adj (v i) (v j) ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) ∧
      (∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
        ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) := by
  let v : Fin k → V := fun i ↦ (e.symm i).1.1
  have hvinj : Function.Injective v := fun i j hij ↦
    e.symm.injective (Subtype.ext (Subtype.ext hij))
  have hvA : ∀ i, v i ∈ amberSet G D := fun i ↦ (e.symm i).1.2
  have hvsupp : ∀ y : V, (∃ hy : y ∈ amberSet G D,
      (amberGraph G D).connectedComponentMk ⟨y, hy⟩ = C) ↔ y ∈ Set.range v := by
    intro y
    refine ⟨fun ⟨hy, hC⟩ ↦ ⟨e ⟨⟨y, hy⟩, hC⟩, ?_⟩, ?_⟩
    · simp [v]
    · rintro ⟨i, rfl⟩
      exact ⟨(e.symm i).1.2, (e.symm i).2⟩
  have hvadj : ∀ i j : Fin k,
      G.Adj (v i) (v j) ↔ (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by
    intro i j
    change C.toSimpleGraph.Adj (e.symm i) (e.symm j) ↔ _
    rw [e.adj_iff_of_pathGraph]
    simp
  refine ⟨v, hvinj, hvA, hvsupp, hvadj, fun i u ↦ ?_⟩
  rw [mem_amberNeighborFinset]
  refine ⟨fun ⟨hadj, huA⟩ ↦ ?_, ?_⟩
  · have hadjA : (amberGraph G D).Adj (e.symm i).1 ⟨u, huA⟩ := amberGraph_adj.mpr hadj
    have huC : (amberGraph G D).connectedComponentMk ⟨u, huA⟩ = C :=
      C.mem_supp_of_adj_mem_supp (e.symm i).2 hadjA
    obtain ⟨j, rfl⟩ := (hvsupp u).mp ⟨huA, huC⟩
    exact ⟨j, rfl, (hvadj i j).mp hadj⟩
  · rintro ⟨j, rfl, hconsec⟩
    exact ⟨(hvadj i j).mpr hconsec, hvA j⟩

/-- On a $P_1$-component of `amberGraph G D`, the single vertex has empty `amberNeighborFinset`. -/
theorem amberNeighborFinset_eq_empty_of_amber_path_one {v : Fin 1 → V}
    (hvnbhd : ∀ (i : Fin 1) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin 1, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    (i : Fin 1) : amberNeighborFinset G D (v i) = ∅ := by
  ext u
  rw [hvnbhd i u]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j _
  have := i.isLt
  have := j.isLt
  omega

/-- On a $P_1$-component of `amberGraph G D`, the single vertex has `amberDegree` equal to `0`. -/
theorem amberDegree_eq_zero_of_amber_path_one {v : Fin 1 → V}
    (hvnbhd : ∀ (i : Fin 1) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin 1, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    (i : Fin 1) : amberDegree G D (v i) = 0 := by
  rw [amberDegree_def, amberNeighborFinset_eq_empty_of_amber_path_one hvnbhd i, Finset.card_empty]

/-- On an amber path of order `k ≥ 2`, the initial endpoint `(i : ℕ) = 0` has
`amberNeighborFinset` equal to `{v ⟨1, _⟩}`. -/
theorem amberNeighborFinset_zero_of_amber_path {k : ℕ} (hk : 2 ≤ k)
    {v : Fin k → V}
    (hvnbhd : ∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    {i : Fin k} (hi : (i : ℕ) = 0) :
    amberNeighborFinset G D (v i) = {v ⟨1, by omega⟩} := by
  ext u
  rw [hvnbhd i u, Finset.mem_singleton]
  refine ⟨?_, fun hu ↦ ⟨⟨1, by omega⟩, hu, Or.inl (by dsimp; omega)⟩⟩
  rintro ⟨j, rfl, h⟩
  have hj : j = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hj]

/-- On an amber path of order `k ≥ 2`, the initial endpoint `(i : ℕ) = 0` has `amberDegree = 1`. -/
theorem amberDegree_zero_of_amber_path {k : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hvnbhd : ∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    {i : Fin k} (hi : (i : ℕ) = 0) :
    amberDegree G D (v i) = 1 := by
  rw [amberDegree_def, amberNeighborFinset_zero_of_amber_path hk hvnbhd hi, Finset.card_singleton]

/-- On an amber path of order `k ≥ 2`, the terminal endpoint `(i : ℕ) = k - 1` has
`amberNeighborFinset` equal to `{v ⟨k - 2, _⟩}`. -/
theorem amberNeighborFinset_last_of_amber_path {k : ℕ} (hk : 2 ≤ k)
    {v : Fin k → V}
    (hvnbhd : ∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    {i : Fin k} (hi : (i : ℕ) = k - 1) :
    amberNeighborFinset G D (v i) = {v ⟨k - 2, by omega⟩} := by
  ext u
  rw [hvnbhd i u, Finset.mem_singleton]
  refine ⟨?_, fun hu ↦ ⟨⟨k - 2, by omega⟩, hu, Or.inr (by dsimp; omega)⟩⟩
  rintro ⟨j, rfl, h⟩
  have := j.isLt
  have hj : j = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hj]

/-- On an amber path of order `k ≥ 2`, the terminal endpoint `(i : ℕ) = k - 1` has
`amberDegree = 1`. -/
theorem amberDegree_last_of_amber_path {k : ℕ} (hk : 2 ≤ k) {v : Fin k → V}
    (hvnbhd : ∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    {i : Fin k} (hi : (i : ℕ) = k - 1) :
    amberDegree G D (v i) = 1 := by
  rw [amberDegree_def, amberNeighborFinset_last_of_amber_path hk hvnbhd hi, Finset.card_singleton]

/-- On a $P_2$-component of `amberGraph G D`, vertex `v 0` has `amberNeighborFinset = {v 1}`. -/
theorem amberNeighborFinset_zero_of_amber_path_two {v : Fin 2 → V}
    (hvnbhd : ∀ (i : Fin 2) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin 2, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) :
    amberNeighborFinset G D (v 0) = {v 1} :=
  amberNeighborFinset_zero_of_amber_path (by omega) hvnbhd rfl

/-- On a $P_2$-component of `amberGraph G D`, vertex `v 1` has `amberNeighborFinset = {v 0}`. -/
theorem amberNeighborFinset_one_of_amber_path_two {v : Fin 2 → V}
    (hvnbhd : ∀ (i : Fin 2) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin 2, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ))) :
    amberNeighborFinset G D (v 1) = {v 0} :=
  amberNeighborFinset_last_of_amber_path (by omega) hvnbhd rfl

/-- On a $P_2$-component of `amberGraph G D`, both vertices have `amberDegree` equal to `1`. -/
theorem amberDegree_eq_one_of_amber_path_two {v : Fin 2 → V}
    (hvnbhd : ∀ (i : Fin 2) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin 2, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    (i : Fin 2) : amberDegree G D (v i) = 1 := by
  fin_cases i
  · exact amberDegree_zero_of_amber_path (by omega) hvnbhd rfl
  · exact amberDegree_last_of_amber_path (by omega) hvnbhd rfl

/-- At an interior vertex `0 < i < k - 1` of an amber path component, `amberNeighborFinset`
equals `{v (i - 1), v (i + 1)}`. -/
theorem amberNeighborFinset_interior_of_amber_path [DecidableEq V] {k : ℕ} {v : Fin k → V}
    (hvnbhd : ∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    {i : Fin k} (hi0 : 0 < (i : ℕ)) (hik : (i : ℕ) < k - 1) :
    amberNeighborFinset G D (v i) =
      {v ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, v ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩} := by
  have hi_lt := i.isLt
  ext u
  rw [hvnbhd i u, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl, h | h⟩
    · right
      exact congrArg v (Fin.ext (by dsimp; omega))
    · left
      exact congrArg v (Fin.ext (by dsimp; omega))
  · rintro (rfl | rfl)
    · exact ⟨⟨(i : ℕ) - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
    · exact ⟨⟨(i : ℕ) + 1, by omega⟩, rfl, Or.inl (by dsimp)⟩

/-- At an interior vertex `0 < i < k - 1` of an amber path component, `amberDegree` equals `2`. -/
theorem amberDegree_interior_of_amber_path {k : ℕ} {v : Fin k → V} (hvinj : Function.Injective v)
    (hvnbhd : ∀ (i : Fin k) (u : V), u ∈ amberNeighborFinset G D (v i) ↔
      ∃ j : Fin k, u = v j ∧ ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))
    {i : Fin k} (hi0 : 0 < (i : ℕ)) (hik : (i : ℕ) < k - 1) :
    amberDegree G D (v i) = 2 := by
  classical
  have hi_lt := i.isLt
  rw [amberDegree_def, amberNeighborFinset_interior_of_amber_path hvnbhd hi0 hik]
  refine Finset.card_pair fun h ↦ ?_
  have heq := congrArg Fin.val (hvinj h)
  dsimp at heq
  omega

/-- **Cycle-component coordinate extractor** for `amberGraph G D`: for `3 ≤ k`, an isomorphism
`C.toSimpleGraph ≃g cycleGraph k` yields an injective cyclic vertex numbering `v : Fin k → V`
parametrizing `C` with cyclic `G`-adjacency, `amberNeighborFinset = {v (i - 1), v (i + 1)}`, and
`amberDegree = 2` at every vertex. -/
theorem exists_amber_cycle_of_iso_cycleGraph [DecidableEq V]
    {C : (amberGraph G D).ConnectedComponent} {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (e : C.toSimpleGraph ≃g cycleGraph k) :
    ∃ v : Fin k → V,
      Function.Injective v ∧
      (∀ i, v i ∈ amberSet G D) ∧
      (∀ y : V, (∃ hy : y ∈ amberSet G D,
        (amberGraph G D).connectedComponentMk ⟨y, hy⟩ = C) ↔ y ∈ Set.range v) ∧
      (∀ i : Fin k, G.Adj (v i) (v (i + 1))) ∧
      (∀ i j : Fin k, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) ∧
      (∀ i : Fin k, amberNeighborFinset G D (v i) = {v (i - 1), v (i + 1)}) ∧
      (∀ i : Fin k, amberDegree G D (v i) = 2) := by
  let v : Fin k → V := fun i ↦ (e.symm i).1.1
  have hvinj : Function.Injective v := fun i j hij ↦
    e.symm.injective (Subtype.ext (Subtype.ext hij))
  have hvA : ∀ i, v i ∈ amberSet G D := fun i ↦ (e.symm i).1.2
  have hvsupp : ∀ y : V, (∃ hy : y ∈ amberSet G D,
      (amberGraph G D).connectedComponentMk ⟨y, hy⟩ = C) ↔ y ∈ Set.range v := by
    intro y
    refine ⟨fun ⟨hy, hC⟩ ↦ ⟨e ⟨⟨y, hy⟩, hC⟩, ?_⟩, ?_⟩
    · simp [v]
    · rintro ⟨i, rfl⟩
      exact ⟨(e.symm i).1.2, (e.symm i).2⟩
  have hvsucc : ∀ i : Fin k, G.Adj (v i) (v (i + 1)) := fun i ↦ by
    change C.toSimpleGraph.Adj (e.symm i) (e.symm (i + 1))
    exact e.symm.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one hk i)
  have hvadj : ∀ i j : Fin k, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1 := by
    intro i j
    refine ⟨fun hadj ↦ ?_, ?_⟩
    · have hcyc : (cycleGraph k).Adj i j := by
        simpa using e.symm.map_adj_iff.mp (show C.toSimpleGraph.Adj (e.symm i) (e.symm j) from hadj)
      exact TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc
    · rintro (rfl | rfl)
      · exact hvsucc i
      · exact (hvsucc j).symm
  have hvnbhd : ∀ i : Fin k, amberNeighborFinset G D (v i) = {v (i - 1), v (i + 1)} := by
    intro i
    ext u
    rw [mem_amberNeighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, huA⟩ ↦ ?_, ?_⟩
    · have hadjA : (amberGraph G D).Adj (e.symm i).1 ⟨u, huA⟩ := amberGraph_adj.mpr hadj
      have huC : (amberGraph G D).connectedComponentMk ⟨u, huA⟩ = C :=
        C.mem_supp_of_adj_mem_supp (e.symm i).2 hadjA
      obtain ⟨j, rfl⟩ := (hvsupp u).mp ⟨huA, huC⟩
      rcases (hvadj i j).mp hadj with rfl | hprev
      · exact Or.inr rfl
      · exact Or.inl (congrArg v (eq_sub_of_add_eq hprev.symm))
    · rintro (rfl | rfl)
      · exact ⟨(hvadj i (i - 1)).mpr (Or.inr (sub_add_cancel i 1).symm), hvA (i - 1)⟩
      · exact ⟨hvsucc i, hvA (i + 1)⟩
  have hvdeg : ∀ i : Fin k, amberDegree G D (v i) = 2 := fun i ↦ by
    rw [amberDegree_def, hvnbhd i]
    exact Finset.card_pair fun h ↦ (TauCeti.add_one_ne_sub_one hk i).symm (hvinj h)
  exact ⟨v, hvinj, hvA, hvsupp, hvsucc, hvadj, hvnbhd, hvdeg⟩

/-- When $\Delta_A(A) \le 2$ and `amberGraph G D` has neither path components of order $\ge 3$ nor
cycle components of order $\ge 3$, every connected component of `amberGraph G D` is isomorphic to
`pathGraph 1` or `pathGraph 2`. -/
theorem nonempty_iso_pathGraph_one_or_two_of_no_long_path_or_cycle
    (hΔ : maxAmberDegreeAmber G D ≤ 2)
    (hnoP : ∀ (C : (amberGraph G D).ConnectedComponent) (k : ℕ),
      3 ≤ k → IsEmpty (C.toSimpleGraph ≃g pathGraph k))
    (hnoC : ∀ (C : (amberGraph G D).ConnectedComponent) (k : ℕ),
      3 ≤ k → IsEmpty (C.toSimpleGraph ≃g cycleGraph k))
    (C : (amberGraph G D).ConnectedComponent) :
    Nonempty (C.toSimpleGraph ≃g pathGraph 1) ∨ Nonempty (C.toSimpleGraph ≃g pathGraph 2) := by
  classical
  have hdeg : ∀ x : C, C.toSimpleGraph.degree x ≤ 2 := fun x ↦
    (degree_toSimpleGraph_amberGraph_le_maxAmberDegreeAmber C x).trans hΔ
  have : Nonempty C := C.connected_toSimpleGraph.nonempty
  have h1 : 1 ≤ Fintype.card C := Fintype.card_pos
  rcases C.connected_toSimpleGraph.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
    h | ⟨h3, ⟨e⟩⟩
  · obtain ⟨e⟩ := h
    by_cases hlt : Fintype.card C < 3
    · obtain hcard1 | hcard2 : Fintype.card C = 1 ∨ Fintype.card C = 2 := by omega
      · exact Or.inl ⟨hcard1 ▸ e⟩
      · exact Or.inr ⟨hcard2 ▸ e⟩
    · exact ((hnoP C (Fintype.card C) (by omega)).false e).elim
  · exact ((hnoC C (Fintype.card C) h3).false e).elim

/-- When $\Delta_A(A) \le 2$ and `amberGraph G D` has neither path components of order $\ge 3$ nor
cycle components of order $\ge 3$, $\Delta_A(A) \le 1$. -/
theorem maxAmberDegreeAmber_le_one_of_no_long_path_or_cycle
    (hΔ : maxAmberDegreeAmber G D ≤ 2)
    (hnoP : ∀ (C : (amberGraph G D).ConnectedComponent) (k : ℕ),
      3 ≤ k → IsEmpty (C.toSimpleGraph ≃g pathGraph k))
    (hnoC : ∀ (C : (amberGraph G D).ConnectedComponent) (k : ℕ),
      3 ≤ k → IsEmpty (C.toSimpleGraph ≃g cycleGraph k)) :
    maxAmberDegreeAmber G D ≤ 1 := by
  rw [maxAmberDegreeAmber_le_iff]
  intro u hu
  have huA : u ∈ amberSet G D := mem_amberFinset.mp hu
  rcases nonempty_iso_pathGraph_one_or_two_of_no_long_path_or_cycle hΔ hnoP hnoC
      ((amberGraph G D).connectedComponentMk ⟨u, huA⟩) with h1 | h2
  · obtain ⟨e⟩ := h1
    obtain ⟨v, -, -, hvsupp, -, hvnbhd⟩ := exists_amber_path_of_iso_pathGraph e
    obtain ⟨i, rfl⟩ := (hvsupp u).mp ⟨huA, rfl⟩
    rw [amberDegree_eq_zero_of_amber_path_one hvnbhd i]
    omega
  · obtain ⟨e⟩ := h2
    obtain ⟨v, -, -, hvsupp, -, hvnbhd⟩ := exists_amber_path_of_iso_pathGraph e
    obtain ⟨i, rfl⟩ := (hvsupp u).mp ⟨huA, rfl⟩
    rw [amberDegree_eq_one_of_amber_path_two hvnbhd i]

/-- For any amber vertex `u`, its component in `amberGraph G D` is isomorphic to `pathGraph 1`
if and only if `amberDegree G D u = 0`. -/
theorem nonempty_iso_pathGraph_one_iff_amberDegree_eq_zero {u : V} (hu : u ∈ amberSet G D) :
    Nonempty (((amberGraph G D).connectedComponentMk ⟨u, hu⟩).toSimpleGraph ≃g pathGraph 1) ↔
      amberDegree G D u = 0 := by
  set C := (amberGraph G D).connectedComponentMk ⟨u, hu⟩
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hdeg0 ↦ ?_⟩
  · obtain ⟨v, -, -, hvsupp, -, hvnbhd⟩ := exists_amber_path_of_iso_pathGraph e
    obtain ⟨i, rfl⟩ := (hvsupp u).mp ⟨hu, rfl⟩
    exact amberDegree_eq_zero_of_amber_path_one hvnbhd i
  · have hno_adj : ∀ z : amberSet G D, ¬ (amberGraph G D).Adj ⟨u, hu⟩ z := fun z hz ↦
      amberDegree_eq_zero_iff.mp hdeg0 z.1 z.2 (amberGraph_adj.mp hz)
    have hsupp_eq : ∀ x : C, x = ⟨⟨u, hu⟩, rfl⟩ := by
      rintro ⟨x₁, hx₂⟩
      obtain ⟨p⟩ := C.reachable_of_mem_supp (u := ⟨u, hu⟩) (v := x₁) rfl hx₂
      cases p with
      | nil => rfl
      | cons hadj _ => exact (hno_adj _ hadj).elim
    refine ⟨{
      toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨⟨u, hu⟩, rfl⟩
      left_inv := fun x ↦ (hsupp_eq x).symm
      right_inv := fun i ↦ Subsingleton.elim _ _
      map_rel_iff' := fun {a b} ↦ by
        rw [hsupp_eq a, hsupp_eq b]
        simp }⟩

/-- When $\Delta_A(A) \le 1$, for any amber vertex `u`, its component in `amberGraph G D` is
isomorphic to `pathGraph 2` if and only if `amberDegree G D u = 1`. -/
theorem nonempty_iso_pathGraph_two_iff_amberDegree_eq_one
    (hΔ : maxAmberDegreeAmber G D ≤ 1) {u : V} (hu : u ∈ amberSet G D) :
    Nonempty (((amberGraph G D).connectedComponentMk ⟨u, hu⟩).toSimpleGraph ≃g pathGraph 2) ↔
      amberDegree G D u = 1 := by
  set C := (amberGraph G D).connectedComponentMk ⟨u, hu⟩
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hdeg1 ↦ ?_⟩
  · obtain ⟨v, -, -, hvsupp, -, hvnbhd⟩ := exists_amber_path_of_iso_pathGraph e
    obtain ⟨i, rfl⟩ := (hvsupp u).mp ⟨hu, rfl⟩
    exact amberDegree_eq_one_of_amber_path_two hvnbhd i
  · obtain ⟨w, hwnbhd⟩ := Finset.card_eq_one.mp (amberDegree_def G D u ▸ hdeg1)
    have hwu_mem : w ∈ amberNeighborFinset G D u := hwnbhd ▸ Finset.mem_singleton_self w
    obtain ⟨huw, hwA⟩ := mem_amberNeighborFinset.mp hwu_mem
    have hu_in_w : u ∈ amberNeighborFinset G D w := mem_amberNeighborFinset.mpr ⟨huw.symm, hu⟩
    have hw_deg_le : amberDegree G D w ≤ 1 := (amberDegree_le_maxAmberDegreeAmber hwA).trans hΔ
    have hw_deg_ge : 1 ≤ amberDegree G D w :=
      (amberDegree_def G D w).symm ▸ Finset.one_le_card.mpr ⟨u, hu_in_w⟩
    have hunbhd : amberNeighborFinset G D w = {u} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show (amberNeighborFinset G D w).card = 1 by
        rw [← amberDegree_def]; omega)
      have hzu : u = z := Finset.mem_singleton.mp (hz ▸ hu_in_w)
      exact hzu ▸ hz
    have hpair_closed : ∀ {a b : amberSet G D}, (amberGraph G D).Adj a b →
        (a.1 = u ∨ a.1 = w) → (b.1 = u ∨ b.1 = w) := by
      rintro a b hab (ha | ha)
      · right
        have hb : b.1 ∈ amberNeighborFinset G D u :=
          mem_amberNeighborFinset.mpr ⟨ha ▸ amberGraph_adj.mp hab, b.2⟩
        exact Finset.mem_singleton.mp (hwnbhd ▸ hb)
      · left
        have hb : b.1 ∈ amberNeighborFinset G D w :=
          mem_amberNeighborFinset.mpr ⟨ha ▸ amberGraph_adj.mp hab, b.2⟩
        exact Finset.mem_singleton.mp (hunbhd ▸ hb)
    have hwalk_pair : ∀ {a b : amberSet G D} (p : (amberGraph G D).Walk a b),
        (a.1 = u ∨ a.1 = w) → (b.1 = u ∨ b.1 = w) := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hab _ ih => exact ih (hpair_closed hab ha)
    have huC : ⟨u, hu⟩ ∈ C.supp := by rfl
    have hwC : ⟨w, hwA⟩ ∈ C.supp :=
      C.mem_supp_of_adj_mem_supp huC (amberGraph_adj.mpr huw)
    let x₀ : C := ⟨⟨u, hu⟩, huC⟩
    let x₁ : C := ⟨⟨w, hwA⟩, hwC⟩
    have hx_cases : ∀ x : C, x = x₀ ∨ x = x₁ := by
      intro x
      obtain ⟨p⟩ := C.reachable_of_mem_supp huC x.2
      rcases hwalk_pair p (Or.inl rfl) with h | h
      · exact Or.inl (Subtype.ext (Subtype.ext h))
      · exact Or.inr (Subtype.ext (Subtype.ext h))
    have huw_ne : u ≠ w := huw.ne
    classical
    refine ⟨({
      toFun := fun i : Fin 2 ↦ if i = 0 then x₀ else x₁
      invFun := fun x ↦ if x = x₀ then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · have hne : x₁ ≠ x₀ := fun h ↦ huw_ne (congrArg (fun z : C ↦ z.1.1) h).symm
          simp [hne]
      right_inv := fun x ↦ by
        rcases hx_cases x with rfl | rfl
        · simp
        · have hne : x₁ ≠ x₀ := fun h ↦ huw_ne (congrArg (fun z : C ↦ z.1.1) h).symm
          simp [hne]
      map_rel_iff' := fun {i j} ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [x₀, x₁, pathGraph_adj, C.toSimpleGraph_adj, huw, huw.symm] } :
      pathGraph 2 ≃g C.toSimpleGraph).symm⟩

end AmberComponents

/-! ### 3. Active Colored Graph $G_D[A \cup B]$, Type-1 / Type-2 Components, Alternating Cycles -/

section ActiveColoredGraph

variable {V : Type*}

/-- The active (non-cyan) colored graph $G_D[A \cup B]$ induced by `coloredGraph G D` on
`amberSet G D ∪ beigeSet G D`. -/
def activeColoredGraph (G : SimpleGraph V) (D : Set V) :
    SimpleGraph ↑(amberSet G D ∪ beigeSet G D) :=
  (coloredGraph G D).induce (amberSet G D ∪ beigeSet G D)

lemma activeColoredGraph_def (G : SimpleGraph V) (D : Set V) :
    activeColoredGraph G D = (coloredGraph G D).induce (amberSet G D ∪ beigeSet G D) := by rfl

instance instDecidableRelActiveColoredGraphAdj (G : SimpleGraph V) (D : Set V)
    [DecidableRel (coloredGraph G D).Adj] : DecidableRel (activeColoredGraph G D).Adj :=
  inferInstanceAs (DecidableRel ((coloredGraph G D).induce (amberSet G D ∪ beigeSet G D)).Adj)

@[simp, grind =]
lemma activeColoredGraph_adj {G : SimpleGraph V} {D : Set V}
    {x y : ↑(amberSet G D ∪ beigeSet G D)} :
    (activeColoredGraph G D).Adj x y ↔
      G.Adj x.1 y.1 ∧ (x.1 ∈ amberSet G D ∨ y.1 ∈ amberSet G D) := by
  rw [activeColoredGraph_def, induce_adj, coloredGraph_adj]

lemma activeColoredGraph_adj_iff_coloredGraph_adj {G : SimpleGraph V} {D : Set V}
    {x y : ↑(amberSet G D ∪ beigeSet G D)} :
    (activeColoredGraph G D).Adj x y ↔ (coloredGraph G D).Adj x.1 y.1 := by
  rw [activeColoredGraph_def, induce_adj]

/-- Component support in `activeColoredGraph G D` is closed under `(coloredGraph G D).Adj`. -/
theorem mem_supp_activeColoredGraph_of_coloredGraph_adj {G : SimpleGraph V} {D : Set V}
    {Q : (activeColoredGraph G D).ConnectedComponent}
    {x y : ↑(amberSet G D ∪ beigeSet G D)} (hx : x ∈ Q.supp)
    (hadj : (coloredGraph G D).Adj x.1 y.1) : y ∈ Q.supp :=
  Q.mem_supp_of_adj_mem_supp hx (activeColoredGraph_adj_iff_coloredGraph_adj.mpr hadj)

/-- When `G[D]` admits a perfect matching, any `(coloredGraph G D)`-neighbor `v` of a vertex in
a component `Q` of `activeColoredGraph G D` lies in `amberSet G D ∪ beigeSet G D` and in `Q`. -/
theorem mem_amberSet_union_beigeSet_and_mem_supp_of_coloredGraph_adj {G : SimpleGraph V}
    {D : Set V} (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {Q : (activeColoredGraph G D).ConnectedComponent}
    {x : ↑(amberSet G D ∪ beigeSet G D)} (hx : x ∈ Q.supp) {v : V}
    (hadj : (coloredGraph G D).Adj x.1 v) :
    ∃ hv : v ∈ amberSet G D ∪ beigeSet G D, ⟨v, hv⟩ ∈ Q.supp := by
  have hv : v ∈ amberSet G D ∪ beigeSet G D := by
    rcases coloredGraph_edge_cases hD hadj with ⟨-, hvA⟩ | ⟨-, hvB⟩ | ⟨-, hvA⟩
    · exact Or.inl hvA
    · exact Or.inr hvB
    · exact Or.inl hvA
  exact ⟨hv, mem_supp_activeColoredGraph_of_coloredGraph_adj hx hadj⟩

end ActiveColoredGraph

section TypeOneAndTypeTwo

variable {V : Type*} [Fintype V]

/-- A connected component `Q` of `activeColoredGraph G D` is a **type-1 component** if every
amber vertex in `Q` has amber-degree `0` and every beige vertex in `Q` belongs to `B_2`. -/
def IsTypeOneComponent (G : SimpleGraph V) (D : Set V)
    (Q : (activeColoredGraph G D).ConnectedComponent) : Prop :=
  (∀ x ∈ Q.supp, x.1 ∈ amberSet G D → amberDegree G D x.1 = 0) ∧
    (∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2)

lemma isTypeOneComponent_def (G : SimpleGraph V) (D : Set V)
    (Q : (activeColoredGraph G D).ConnectedComponent) :
    IsTypeOneComponent G D Q =
      ((∀ x ∈ Q.supp, x.1 ∈ amberSet G D → amberDegree G D x.1 = 0) ∧
        (∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2)) := by rfl

@[simp, grind =]
lemma isTypeOneComponent_iff {G : SimpleGraph V} {D : Set V}
    {Q : (activeColoredGraph G D).ConnectedComponent} :
    IsTypeOneComponent G D Q ↔
      (∀ x ∈ Q.supp, x.1 ∈ amberSet G D → amberDegree G D x.1 = 0) ∧
        (∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2) := by rfl

/-- A connected component `Q` of `activeColoredGraph G D` is a **type-2 component** if every
amber vertex in `Q` has amber-degree `1` and every beige vertex in `Q` belongs to `B_2`. -/
def IsTypeTwoComponent (G : SimpleGraph V) (D : Set V)
    (Q : (activeColoredGraph G D).ConnectedComponent) : Prop :=
  (∀ x ∈ Q.supp, x.1 ∈ amberSet G D → amberDegree G D x.1 = 1) ∧
    (∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2)

lemma isTypeTwoComponent_def (G : SimpleGraph V) (D : Set V)
    (Q : (activeColoredGraph G D).ConnectedComponent) :
    IsTypeTwoComponent G D Q =
      ((∀ x ∈ Q.supp, x.1 ∈ amberSet G D → amberDegree G D x.1 = 1) ∧
        (∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2)) := by rfl

@[simp, grind =]
lemma isTypeTwoComponent_iff {G : SimpleGraph V} {D : Set V}
    {Q : (activeColoredGraph G D).ConnectedComponent} :
    IsTypeTwoComponent G D Q ↔
      (∀ x ∈ Q.supp, x.1 ∈ amberSet G D → amberDegree G D x.1 = 1) ∧
        (∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2) := by rfl

lemma mem_supp_activeColoredGraph_of_mem_amberNeighborFinset {G : SimpleGraph V} {D : Set V}
    {Q : (activeColoredGraph G D).ConnectedComponent}
    {x : ↑(amberSet G D ∪ beigeSet G D)} (hx : x ∈ Q.supp) {u : V}
    (hu : u ∈ amberNeighborFinset G D x.1) :
    ⟨u, Or.inl (mem_amberNeighborFinset.mp hu).2⟩ ∈ Q.supp :=
  mem_supp_activeColoredGraph_of_coloredGraph_adj hx
    (mem_amberNeighborFinset_iff_coloredGraph_adj.mp hu).1

lemma mem_supp_activeColoredGraph_of_mem_beigeNeighborFinset {G : SimpleGraph V} {D : Set V}
    {Q : (activeColoredGraph G D).ConnectedComponent}
    {x : ↑(amberSet G D ∪ beigeSet G D)} (hx : x ∈ Q.supp) {w : V}
    (hw : w ∈ beigeNeighborFinset G D x.1) :
    ⟨w, Or.inr (mem_beigeNeighborFinset.mp hw).2⟩ ∈ Q.supp :=
  mem_supp_activeColoredGraph_of_coloredGraph_adj hx (mem_beigeNeighborFinset.mp hw).1

/-- **Type-1 / Type-2 component dichotomy** for `activeColoredGraph G D`: when `G[D]` admits a
perfect matching, $\Delta_A(A) \le 1$, $\Delta_A(B) \le 2$, $B_1 = \emptyset$, and no beige vertex
is adjacent both to an amber vertex of amber-degree `0` and to an amber vertex of amber-degree `1`,
every connected component of `activeColoredGraph G D` is either a type-1 component or a type-2
component. -/
theorem isTypeOneComponent_or_isTypeTwoComponent {G : SimpleGraph V} {D : Set V}
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    (hΔA : maxAmberDegreeAmber G D ≤ 1)
    (hΔB : maxAmberDegreeBeige G D ≤ 2)
    (hB1 : beigeOfDeg G D 1 = ∅)
    (hnoBridge : ∀ w ∈ beigeSet G D, ∀ u₁ ∈ amberNeighborFinset G D w,
      ∀ u₂ ∈ amberNeighborFinset G D w, amberDegree G D u₁ = 0 → amberDegree G D u₂ ≠ 1)
    (Q : (activeColoredGraph G D).ConnectedComponent) :
    IsTypeOneComponent G D Q ∨ IsTypeTwoComponent G D Q := by
  have hB2 : ∀ y ∈ Q.supp, y.1 ∈ beigeSet G D → y.1 ∈ beigeOfDeg G D 2 := by
    intro y _ hyB
    have hge1 : 1 ≤ amberDegree G D y.1 := one_le_amberDegree_of_mem_beigeSet hD hyB
    have hle2 : amberDegree G D y.1 ≤ 2 := (amberDegree_le_maxAmberDegreeBeige hyB).trans hΔB
    have hne1 : amberDegree G D y.1 ≠ 1 := fun h1 ↦
      Finset.notMem_empty y.1 (hB1 ▸ mem_beigeOfDeg.mpr ⟨hyB, h1⟩)
    exact mem_beigeOfDeg.mpr ⟨hyB, by omega⟩
  by_cases h0 : ∃ z ∈ Q.supp, z.1 ∈ amberSet G D ∧ amberDegree G D z.1 = 0
  · obtain ⟨z₀, hz₀Q, hz₀A, hz₀deg⟩ := h0
    left
    refine ⟨fun x hxQ hxA ↦ ?_, hB2⟩
    let P : ↑(amberSet G D ∪ beigeSet G D) → Prop := fun a ↦
      (a.1 ∈ amberSet G D → amberDegree G D a.1 = 0) ∧
        (a.1 ∈ beigeSet G D → ∃ u ∈ amberNeighborFinset G D a.1, amberDegree G D u = 0)
    have hP_step : ∀ {a b : ↑(amberSet G D ∪ beigeSet G D)},
        (activeColoredGraph G D).Adj a b → P a → P b := by
      intro a b hab haP
      obtain ⟨hadj, haA_or_hbA⟩ := activeColoredGraph_adj.mp hab
      rcases a.2 with haA | haB
      · have hadeg0 : amberDegree G D a.1 = 0 := haP.1 haA
        rcases b.2 with hbA | hbB
        · exact (amberDegree_eq_zero_iff.mp hadeg0 b.1 hbA hadj).elim
        · exact ⟨fun hbA' ↦ (notMem_amberSet_of_mem_beigeSet hbB hbA').elim,
            fun _ ↦ ⟨a.1, mem_amberNeighborFinset.mpr ⟨hadj.symm, haA⟩, hadeg0⟩⟩
      · rcases b.2 with hbA | hbB
        · obtain ⟨u₁, hu₁, hu₁deg⟩ := haP.2 haB
          have hb_nbhd : b.1 ∈ amberNeighborFinset G D a.1 :=
            mem_amberNeighborFinset.mpr ⟨hadj, hbA⟩
          have hb_ne1 : amberDegree G D b.1 ≠ 1 := hnoBridge a.1 haB u₁ hu₁ b.1 hb_nbhd hu₁deg
          have hb_le1 : amberDegree G D b.1 ≤ 1 :=
            (amberDegree_le_maxAmberDegreeAmber hbA).trans hΔA
          exact ⟨fun _ ↦ by omega,
            fun hbB' ↦ (notMem_amberSet_of_mem_beigeSet hbB' hbA).elim⟩
        · rcases haA_or_hbA with haA | hbA
          · exact (notMem_amberSet_of_mem_beigeSet haB haA).elim
          · exact (notMem_amberSet_of_mem_beigeSet hbB hbA).elim
    have hP_walk : ∀ {a b : ↑(amberSet G D ∪ beigeSet G D)}
        (p : (activeColoredGraph G D).Walk a b), P a → P b := by
      intro a b p haP
      induction p with
      | nil => exact haP
      | cons hab _ ih => exact ih (hP_step hab haP)
    have hz₀P : P z₀ := ⟨fun _ ↦ hz₀deg,
      fun hz₀B ↦ (notMem_amberSet_of_mem_beigeSet hz₀B hz₀A).elim⟩
    obtain ⟨p⟩ := Q.reachable_of_mem_supp hz₀Q hxQ
    exact (hP_walk p hz₀P).1 hxA
  · right
    push Not at h0
    refine ⟨fun x hxQ hxA ↦ ?_, hB2⟩
    have hne0 : amberDegree G D x.1 ≠ 0 := h0 x hxQ hxA
    have hle1 : amberDegree G D x.1 ≤ 1 := (amberDegree_le_maxAmberDegreeAmber hxA).trans hΔA
    omega

/-- **Alternating even cycle extractor for Type-1 components**: when `4 ≤ G.minDegree` and `G[D]`
admits a perfect matching, every type-1 component `Q` of `activeColoredGraph G D` contains an
alternating cycle $v_0 u_0 v_1 u_1 \dots v_{k-1} u_{k-1} v_0$ of length $2k$ ($k \ge 2$) with
injective amber vertices $v_i \in A$ ($\deg_A(v_i) = 0$) and injective beige vertices
$u_i \in B_2$ satisfying $N_A(u_i) = \{v_i, v_{(i+1) \bmod k}\}$. -/
theorem IsTypeOneComponent.exists_alternating_cycle [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Set V} (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {Q : (activeColoredGraph G D).ConnectedComponent} (hQ : IsTypeOneComponent G D Q) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (v u : Fin k → V),
      Function.Injective v ∧ Function.Injective u ∧
      (∀ i, v i ∈ amberSet G D ∧ amberDegree G D (v i) = 0 ∧
        (∃ hv : v i ∈ amberSet G D ∪ beigeSet G D, ⟨v i, hv⟩ ∈ Q.supp)) ∧
      (∀ i, u i ∈ beigeOfDeg G D 2 ∧
        (∃ hu : u i ∈ amberSet G D ∪ beigeSet G D, ⟨u i, hu⟩ ∈ Q.supp)) ∧
      (∀ i : Fin k, G.Adj (v i) (u i) ∧
        G.Adj (u i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin k, amberNeighborFinset G D (u i) =
        {v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩}) := by
  classical
  obtain ⟨hQA, hQB⟩ := isTypeOneComponent_iff.mp hQ
  have hadj_flip : ∀ {x y : Q}, Q.toSimpleGraph.Adj x y →
      (x.1.1 ∈ amberSet G D ↔ y.1.1 ∉ amberSet G D) := by
    intro x y hxy
    obtain ⟨hadj, hxA_or_hyA⟩ := activeColoredGraph_adj.mp hxy
    refine ⟨fun hxA hyA ↦ ?_, fun hy_notA ↦ ?_⟩
    · exact amberDegree_eq_zero_iff.mp (hQA x.1 x.2 hxA) y.1.1 hyA hadj
    · exact hxA_or_hyA.resolve_right hy_notA
  have hwalk_parity : ∀ {a b : Q} (p : Q.toSimpleGraph.Walk a b) {m : ℕ}, m ≤ p.length →
      ((p.getVert m).1.1 ∈ amberSet G D ↔ (Even m ↔ a.1.1 ∈ amberSet G D)) := by
    intro a b p m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < p.length := by omega
      have hstep := hadj_flip (p.adj_getVert_succ hm_lt)
      have hih := ih (by omega)
      rw [Nat.even_add_one]
      tauto
  have hdeg_ge2 : ∀ z : Q, 2 ≤ Q.toSimpleGraph.degree z := by
    intro z
    let π : Function.Embedding Q V := ⟨fun q ↦ q.1.1, fun q₁ q₂ h ↦ Subtype.ext (Subtype.ext h)⟩
    rw [← Q.toSimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map π (s := Q.toSimpleGraph.neighborFinset z)]
    rcases z.1.2 with hzA | hzB
    · have hcard4 : 4 ≤ (G.neighborFinset z.1.1).card := by
        rw [G.card_neighborFinset_eq_degree]
        exact hδ.trans (G.minDegree_le_degree z.1.1)
      have hsub : G.neighborFinset z.1.1 ⊆ (Q.toSimpleGraph.neighborFinset z).map π := by
        intro w hw
        have hw' : G.Adj z.1.1 w := (G.mem_neighborFinset _ _).mp hw
        have hwAB : w ∈ amberSet G D ∪ beigeSet G D := by
          rcases (amberSet_union_beigeSet_union_cyanSet G D ▸ Set.mem_univ w :
              w ∈ amberSet G D ∪ beigeSet G D ∪ cyanSet G D) with hAB | hwC
          · exact hAB
          · exact (not_adj_of_mem_amberSet_of_mem_cyanSet hD hzA hwC hw').elim
        have hadjQ : (activeColoredGraph G D).Adj z.1 ⟨w, hwAB⟩ :=
          activeColoredGraph_adj.mpr ⟨hw', Or.inl hzA⟩
        exact Finset.mem_map.mpr ⟨⟨⟨w, hwAB⟩, Q.mem_supp_of_adj_mem_supp z.2 hadjQ⟩,
          (Q.toSimpleGraph.mem_neighborFinset _ _).mpr hadjQ, rfl⟩
      exact (by omega : 2 ≤ 4).trans (hcard4.trans (Finset.card_le_card hsub))
    · have hzB2 : amberDegree G D z.1.1 = 2 := (mem_beigeOfDeg.mp (hQB z.1 z.2 hzB)).2
      have hsub : amberNeighborFinset G D z.1.1 ⊆ (Q.toSimpleGraph.neighborFinset z).map π := by
        intro w hw
        obtain ⟨hadj, hwA⟩ := mem_amberNeighborFinset.mp hw
        let wAB : ↑(amberSet G D ∪ beigeSet G D) := ⟨w, Or.inl hwA⟩
        have hadjQ : (activeColoredGraph G D).Adj z.1 wAB :=
          activeColoredGraph_adj.mpr ⟨hadj, Or.inr hwA⟩
        exact Finset.mem_map.mpr ⟨⟨wAB, Q.mem_supp_of_adj_mem_supp z.2 hadjQ⟩,
          (Q.toSimpleGraph.mem_neighborFinset _ _).mpr hadjQ, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [← amberDegree_def] at hle
      omega
  have : Nonempty Q := Q.connected_toSimpleGraph.nonempty
  have hnotAcyc : ¬ Q.toSimpleGraph.IsAcyclic := by
    intro hAcyc
    obtain ⟨z, hz⟩ := hAcyc.exists_degree_le_one
    have := hdeg_ge2 z
    omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnotAcyc
  push Not at hnotAcyc
  obtain ⟨x₀, c₀, hc₀⟩ := hnotAcyc
  have hexists_amber_cycle : ∃ (a₀ : Q) (c : Q.toSimpleGraph.Walk a₀ a₀),
      a₀.1.1 ∈ amberSet G D ∧ c.IsCycle := by
    by_cases hx₀A : x₀.1.1 ∈ amberSet G D
    · exact ⟨x₀, c₀, hx₀A, hc₀⟩
    · have hlen3 : 3 ≤ c₀.length := hc₀.three_le_length
      let a₀ : Q := c₀.getVert 1
      have ha₀_mem : a₀ ∈ c₀.support := c₀.getVert_mem_support 1
      have ha₀A : a₀.1.1 ∈ amberSet G D := by
        have hp := hwalk_parity c₀ (m := 1) (by omega)
        simpa [a₀, hx₀A] using hp
      exact ⟨a₀, c₀.rotate a₀ ha₀_mem, ha₀A, hc₀.rotate ha₀_mem⟩
  obtain ⟨a₀, c, ha₀A, hc⟩ := hexists_amber_cycle
  have hclen3 : 3 ≤ c.length := hc.three_le_length
  have hceven : Even c.length := by
    have hp := hwalk_parity c (m := c.length) le_rfl
    rw [Walk.getVert_length] at hp
    exact (hp.mp ha₀A).mpr ha₀A
  obtain ⟨k, hck⟩ := hceven
  have hlen_eq : c.length = 2 * k := by omega
  have hk : 2 ≤ k := by omega
  let v : Fin k → V := fun i ↦ (c.getVert (2 * i.val)).1.1
  let u : Fin k → V := fun i ↦ (c.getVert (2 * i.val + 1)).1.1
  have hvinj : Function.Injective v := by
    intro i j hij
    have hi_le : 2 * i.val ≤ c.length - 1 := by have := i.isLt; omega
    have hj_le : 2 * j.val ≤ c.length - 1 := by have := j.isLt; omega
    have hq : c.getVert (2 * i.val) = c.getVert (2 * j.val) := Subtype.ext (Subtype.ext hij)
    have hidx : 2 * i.val = 2 * j.val := hc.getVert_injOn' hi_le hj_le hq
    exact Fin.ext (by omega)
  have huinj : Function.Injective u := by
    intro i j hij
    have hi_le : 2 * i.val + 1 ≤ c.length - 1 := by have := i.isLt; omega
    have hj_le : 2 * j.val + 1 ≤ c.length - 1 := by have := j.isLt; omega
    have hq : c.getVert (2 * i.val + 1) = c.getVert (2 * j.val + 1) :=
      Subtype.ext (Subtype.ext hij)
    have hidx : 2 * i.val + 1 = 2 * j.val + 1 := hc.getVert_injOn' hi_le hj_le hq
    exact Fin.ext (by omega)
  have hv_mem : ∀ i : Fin k, v i ∈ amberSet G D ∧ amberDegree G D (v i) = 0 ∧
      (∃ hv : v i ∈ amberSet G D ∪ beigeSet G D, ⟨v i, hv⟩ ∈ Q.supp) := by
    intro i
    have hi_le : 2 * i.val ≤ c.length := by have := i.isLt; omega
    have hviA : v i ∈ amberSet G D :=
      (hwalk_parity c hi_le).mpr ⟨fun _ ↦ ha₀A, fun _ ↦ ⟨i.val, by ring⟩⟩
    let q := c.getVert (2 * i.val)
    exact ⟨hviA, hQA q.1 q.2 hviA, q.1.2, q.2⟩
  have hu_mem : ∀ i : Fin k, u i ∈ beigeOfDeg G D 2 ∧
      (∃ hu : u i ∈ amberSet G D ∪ beigeSet G D, ⟨u i, hu⟩ ∈ Q.supp) := by
    intro i
    have hi_le : 2 * i.val + 1 ≤ c.length := by have := i.isLt; omega
    have hui_notA : u i ∉ amberSet G D := by
      intro hA
      have hev : Even (2 * i.val + 1) := ((hwalk_parity c hi_le).mp hA).mpr ha₀A
      obtain ⟨r, hr⟩ := hev
      omega
    let q := c.getVert (2 * i.val + 1)
    have huiB : u i ∈ beigeSet G D := q.1.2.resolve_left hui_notA
    exact ⟨hQB q.1 q.2 huiB, q.1.2, q.2⟩
  have hadj_vu : ∀ i : Fin k, G.Adj (v i) (u i) ∧
      G.Adj (u i) (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have h1 : 2 * i.val < c.length := by have := i.isLt; omega
    have h2 : 2 * i.val + 1 < c.length := by have := i.isLt; omega
    have hadj1 : G.Adj (v i) (u i) := (activeColoredGraph_adj.mp (c.adj_getVert_succ h1)).1
    have hadj2_raw : G.Adj (u i) (c.getVert (2 * i.val + 2)).1.1 :=
      (activeColoredGraph_adj.mp (c.adj_getVert_succ h2)).1
    have hwrap : (c.getVert (2 * i.val + 2)).1.1 =
        v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      rcases lt_or_ge (i.val + 1) k with hlt | hge
      · simp only [v, Nat.mod_eq_of_lt hlt]
        rfl
      · have hik : i.val + 1 = k := by have := i.isLt; omega
        have hlen_i : 2 * i.val + 2 = c.length := by omega
        simp only [v, hik, Nat.mod_self, Nat.mul_zero, hlen_i, Walk.getVert_length,
          Walk.getVert_zero]
    exact ⟨hadj1, hwrap ▸ hadj2_raw⟩
  have hunbhd : ∀ i : Fin k, amberNeighborFinset G D (u i) =
      {v i, v ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩} := by
    intro i
    let i' : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact mem_amberNeighborFinset.mpr ⟨(hadj_vu i).1.symm, (hv_mem i).1⟩
      · obtain rfl := Finset.mem_singleton.mp hw'
        exact mem_amberNeighborFinset.mpr ⟨(hadj_vu i).2, (hv_mem i').1⟩
    · have hne_idx : i ≠ i' := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [i'] at hval
        rcases lt_or_ge (i.val + 1) k with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have hik : i.val + 1 = k := by have := i.isLt; omega
          rw [hik, Nat.mod_self] at hval
          omega
      rw [Finset.card_pair (fun h ↦ hne_idx (hvinj h)), ← amberDegree_def,
        (mem_beigeOfDeg.mp (hu_mem i).1).2]
  exact ⟨k, hk, v, u, hvinj, huinj, hv_mem, hu_mem, hadj_vu, hunbhd⟩

/-- When `4 ≤ G.minDegree` and `G[D]` admits a perfect matching, every amber vertex in a type-1
component `Q` of `activeColoredGraph G D` has beige-degree at least `4`. -/
theorem IsTypeOneComponent.four_le_beigeDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Set V} (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {Q : (activeColoredGraph G D).ConnectedComponent} (hQ : IsTypeOneComponent G D Q)
    {x : ↑(amberSet G D ∪ beigeSet G D)} (hxQ : x ∈ Q.supp) (hxA : x.1 ∈ amberSet G D) :
    4 ≤ beigeDegree G D x.1 := by
  have hsum := amberDegree_add_beigeDegree_eq_degree hD hxA
  have h0 : amberDegree G D x.1 = 0 := (isTypeOneComponent_iff.mp hQ).1 x hxQ hxA
  have hdeg : 4 ≤ G.degree x.1 := hδ.trans (G.minDegree_le_degree x.1)
  omega

/-- When `4 ≤ G.minDegree` and `G[D]` admits a perfect matching, every amber vertex in a type-2
component `Q` of `activeColoredGraph G D` has beige-degree at least `3`. -/
theorem IsTypeTwoComponent.three_le_beigeDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Set V} (hδ : 4 ≤ G.minDegree)
    (hD : ∃ M : (G.induce D).Subgraph, M.IsPerfectMatching)
    {Q : (activeColoredGraph G D).ConnectedComponent} (hQ : IsTypeTwoComponent G D Q)
    {x : ↑(amberSet G D ∪ beigeSet G D)} (hxQ : x ∈ Q.supp) (hxA : x.1 ∈ amberSet G D) :
    3 ≤ beigeDegree G D x.1 := by
  have hsum := amberDegree_add_beigeDegree_eq_degree hD hxA
  have h1 : amberDegree G D x.1 = 1 := (isTypeTwoComponent_iff.mp hQ).1 x hxQ hxA
  have hdeg : 4 ≤ G.degree x.1 := hδ.trans (G.minDegree_le_degree x.1)
  omega

/-- The subgraph of `G` induced by the amber vertices of a type-2 component `Q` of
`activeColoredGraph G D` admits a perfect matching. -/
theorem IsTypeTwoComponent.exists_isPerfectMatching_amber {G : SimpleGraph V} {D : Set V}
    {Q : (activeColoredGraph G D).ConnectedComponent} (hQ : IsTypeTwoComponent G D Q) :
    ∃ M : (G.induce {v : V | ∃ hv : v ∈ amberSet G D, ⟨v, Or.inl hv⟩ ∈ Q.supp}).Subgraph,
      M.IsPerfectMatching := by
  refine ⟨⊤, Subgraph.isPerfectMatching_iff.mpr ?_⟩
  rintro ⟨v, hvA, hvQ⟩
  have hdeg1 : (amberNeighborFinset G D v).card = 1 := by
    rw [← amberDegree_def]
    exact (isTypeTwoComponent_iff.mp hQ).1 ⟨v, Or.inl hvA⟩ hvQ hvA
  obtain ⟨w, hwnbhd⟩ := Finset.card_eq_one.mp hdeg1
  have hw_mem : w ∈ amberNeighborFinset G D v := hwnbhd ▸ Finset.mem_singleton_self w
  obtain ⟨hvw, hwA⟩ := mem_amberNeighborFinset.mp hw_mem
  have hwQ : ⟨w, Or.inl hwA⟩ ∈ Q.supp :=
    mem_supp_activeColoredGraph_of_mem_amberNeighborFinset hvQ hw_mem
  refine ⟨⟨w, hwA, hwQ⟩, Subgraph.top_adj.mpr hvw, fun ⟨z, hzA, _⟩ hzadj ↦ Subtype.ext ?_⟩
  have hz_mem : z ∈ amberNeighborFinset G D v :=
    mem_amberNeighborFinset.mpr ⟨Subgraph.top_adj.mp hzadj, hzA⟩
  exact Finset.mem_singleton.mp (hwnbhd ▸ hz_mem)

end TypeOneAndTypeTwo

end Papers.arxiv_2505_01815
