module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Alejandro-Soto, Joel Antonio
   Trejo-Sanchez, Carlos Segura, "A Practical Linear Time Algorithm for Optimal Tree
   Decomposition of Halin Graphs", arXiv:2506.02346, https://arxiv.org/abs/2506.02346. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02346.AlmostHalin
public import Papers.arxiv_2506_02346.BagTree
public import Papers.arxiv_2506_02346.LinearPreprocess
import Mathlib.Logic.Relation

/-!
# The `Ah-Td` and `H-Td` Algorithms and Optimal Tree Decomposition of Halin Graphs

This module formalizes Sections 5 and 6 and Appendix B of Alejandro-Soto, Trejo-Sanchez, and Segura
(`arXiv:2506.02346`), implementing the recursive algorithm `Ah-Td(t, v, i, j)` and the top-level
algorithm `H-Td(H)` and proving all main results of the paper:

- **Corollary 1** (`Coro:NoCiclos`, `main.tex:434-437`): the induced recursive call digraph `𝔾` is
  acyclic (`ahCallEdge_acyclic`).
- **Proposition 2** (`AH-Linear`, `main.tex:426-432`): exact per-vertex call counts
  `2(j - i + 1) - 1` at `v` and `2 δ_c(u) - 1` at every internal `u ∈ V_0(v, i, j) \ {v}`,
  yielding linear total call count (`≤ 2 |V(AH_t)|`) and linear output tree size (`≤ 4 |V(AH_t)|`).
- **Appendix B** (`appendix:BaseCase`, `main.tex:651-660`): base-case validity and exact base-case
  width (`2` for `type1`, `1` for `type2`).
- **Proposition 3** (`AH-TreeDecomposition`, `main.tex:445-487`): `Ah-Td(t, v, i, j)` computes a
  valid tree decomposition of `AH_t(v, i, j)` of width at most `3` (sharp repair; see Formalization
  Note 1).
- **Proposition 4** (`section:HalinPropuesta`, `main.tex:509-514`): `H-Td(H)` computes an optimal
  tree decomposition of `H.graph` of exact width `3` in linear time (combining Appendix A climbing
  preprocessing and `Ah-Td`), establishing `H.graph.treewidth = 3` for every Halin graph.

## Main definitions

- `Papers.arxiv_2506_02346.AdjacencyOrder.AHCall`: A well-defined `Ah-Td` call `(t, v, i, j)`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahCallEdge`: Edge relation of the recursive call
  digraph `𝔾` (`main.tex:439`).
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahLocalGadget`: Local node gadget `T(t, w, a, b)`
  (Notation, `main.tex:441-443`).
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahTd`, `ahTdRootedDecomp`, `ahTdDecomp`: The
  `Ah-Td(t, v, i, j)` algorithm and its `SimpleGraph.RootedTreeDecomposition` / `TreeDecomposition`.
- `Papers.arxiv_2506_02346.AdjacencyOrder.ahCallCount`, `ahCallsAtRoot`: Call-count metrics.
- `Papers.arxiv_2506_02346.HalinGraph.hTd`, `HalinGraph.hTdDecomp`: The `H-Td(H)` algorithm.

## Main results

- `Papers.arxiv_2506_02346.AdjacencyOrder.ahCallEdge_acyclic`: Corollary 1 (`Coro:NoCiclos`).
- `Papers.arxiv_2506_02346.AdjacencyOrder.proposition_ah_linear`: Proposition 2 (`AH-Linear`).
- `Papers.arxiv_2506_02346.AdjacencyOrder.appendixB_baseCase`: Appendix B base-case theorem.
- `Papers.arxiv_2506_02346.AdjacencyOrder.proposition_ah_treeDecomposition`: Proposition 3
  (`AH-TreeDecomposition`, width `≤ 3`).
- `Papers.arxiv_2506_02346.HalinGraph.proposition_hTd_optimal_linear`: Proposition 4 (exact
  width `3` and linear complexity bounds).
- `Papers.arxiv_2506_02346.HalinGraph.treewidth_eq_three` and
  `Papers.arxiv_2506_02346.IsHalinGraph.treewidth_eq_three`: Every Halin graph has treewidth `3`.
-/

public section

namespace Papers.arxiv_2506_02346

open SimpleGraph

namespace AdjacencyOrder

variable {V : Type*} [Fintype V] [DecidableEq V] {H : HalinGraph V}

/-! ### Recursive Calls, Call Digraph `𝔾`, and Corollary 1 (`Coro:NoCiclos`) -/

/-- A well-defined invocation `(t, v, i, j)` of `Ah-Td` (`main.tex:393`). -/
structure AHCall (O : AdjacencyOrder H) where
  /-- Almost Halin type (`type1` or `type2`). -/
  t : AHType
  /-- Root vertex `v` of the Almost Halin subgraph. -/
  v : V
  /-- Left child index `i` (1-based). -/
  i : ℕ
  /-- Right child index `j` (1-based). -/
  j : ℕ
  /-- Proof that `AH_t(v, i, j)` is well-defined (`1 ≤ i ≤ j ≤ δ_c(v)` and not full `AH_1`). -/
  hwf : O.IsWellDefinedAH t v i j

/-- Termination measure for `Ah-Td`: cardinality of the skeleton vertex block `V_0(v, i, j)`. -/
noncomputable def ahMeasure (O : AdjacencyOrder H) (c : AHCall O) : ℕ :=
  (O.skeletonBlockVerts c.v c.i c.j).card

/-- Child call invoked in the 1-dependency branch (`i = j`, `h(c_{v, i}) > 0`). -/
noncomputable def oneDepCall (O : AdjacencyOrder H) (c : AHCall O)
    (hint : IsInternal H.skeleton (O.childAt c.v c.i c.hwf.hi1 (by
      have := c.hwf.hij; have := c.hwf.hj; omega))) : AHCall O :=
  let ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
  ⟨c.t, ch, 1, childCount H.isTree O.root ch,
    O.isWellDefinedAH_one_dep c.t c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega) hint⟩

/-- Left recursive call `Ah-Td(1, v, i, i)` invoked in the 2-dependency branch (`i < j`). -/
noncomputable def twoDepLeftCall (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    AHCall O :=
  ⟨.type1, c.v, c.i, c.i, (O.isWellDefinedAH_two_dep c.t c.hwf.hi1 hij c.hwf.hj).1⟩

/-- Right recursive call `Ah-Td(t, v, i + 1, j)` invoked in the 2-dependency branch (`i < j`). -/
noncomputable def twoDepRightCall (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    AHCall O :=
  ⟨c.t, c.v, c.i + 1, c.j, (O.isWellDefinedAH_two_dep c.t c.hwf.hi1 hij c.hwf.hj).2⟩

theorem ahMeasure_oneDepCall_lt (O : AdjacencyOrder H) (c : AHCall O) (heq : c.i = c.j)
    (hint : IsInternal H.skeleton (O.childAt c.v c.i c.hwf.hi1 (by
      have := c.hwf.hij; have := c.hwf.hj; omega))) :
    O.ahMeasure (O.oneDepCall c hint) < O.ahMeasure c := by
  simp only [ahMeasure, oneDepCall]
  rw [← heq]
  exact O.card_skeletonBlockVerts_one_dep_lt c.hwf.hi1 (by have := c.hwf.hj; omega) hint

theorem ahMeasure_twoDepLeftCall_lt (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    O.ahMeasure (O.twoDepLeftCall c hij) < O.ahMeasure c :=
  (O.card_skeletonBlockVerts_two_dep_lt c.hwf.hi1 hij c.hwf.hj).1

theorem ahMeasure_twoDepRightCall_lt (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    O.ahMeasure (O.twoDepRightCall c hij) < O.ahMeasure c :=
  (O.card_skeletonBlockVerts_two_dep_lt c.hwf.hi1 hij c.hwf.hj).2

/-- Directed edge relation of the induced digraph `𝔾` of recursive calls (`main.tex:439`):
`c₁ → c₂` when `Ah-Td(c₁)` directly invokes `Ah-Td(c₂)`. -/
def ahCallEdge (O : AdjacencyOrder H) (c₁ c₂ : AHCall O) : Prop :=
  (∃ (heq : c₁.i = c₁.j) (hint : IsInternal H.skeleton (O.childAt c₁.v c₁.i c₁.hwf.hi1
      (by have := c₁.hwf.hij; have := c₁.hwf.hj; omega))),
    c₂ = O.oneDepCall c₁ hint) ∨
  (∃ (hij : c₁.i < c₁.j), c₂ = O.twoDepLeftCall c₁ hij ∨ c₂ = O.twoDepRightCall c₁ hij)

theorem ahCallEdge_oneDep (O : AdjacencyOrder H) (c : AHCall O) (heq : c.i = c.j)
    (hint : IsInternal H.skeleton (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega))) :
    O.ahCallEdge c (O.oneDepCall c hint) :=
  Or.inl ⟨heq, hint, rfl⟩

theorem ahCallEdge_twoDepLeft (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    O.ahCallEdge c (O.twoDepLeftCall c hij) :=
  Or.inr ⟨hij, Or.inl rfl⟩

theorem ahCallEdge_twoDepRight (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    O.ahCallEdge c (O.twoDepRightCall c hij) :=
  Or.inr ⟨hij, Or.inr rfl⟩

theorem ahVerts_twoDepLeftCall_eq_of_leaf_next (O : AdjacencyOrder H) (c : AHCall O)
    (ht : c.t = .type2) (hj : c.j = c.i + 1)
    (hleaf : IsLeaf H.skeleton (O.childAt c.v (c.i + 1) (by have := c.hwf.hi1; omega)
      (by have := c.hwf.hj; omega))) :
    let c₂ := O.twoDepLeftCall c (by omega)
    O.ahVerts c₂.t c₂.v c₂.i c₂.j c₂.hwf.hi1 c₂.hwf.hij c₂.hwf.hj =
      O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj := by
  cases c with
  | mk t v i j hwf =>
    dsimp only [twoDepLeftCall] at ht hj hleaf ⊢
    subst ht hj
    exact O.ahVerts_left_eq_of_leaf_next hwf.hi1 hwf.hj hleaf

theorem ahMeasure_lt_of_ahCallEdge (O : AdjacencyOrder H) {c₁ c₂ : AHCall O}
    (h : O.ahCallEdge c₁ c₂) : O.ahMeasure c₂ < O.ahMeasure c₁ := by
  rcases h with ⟨heq, hint, rfl⟩ | ⟨hij, rfl | rfl⟩
  · exact O.ahMeasure_oneDepCall_lt c₁ heq hint
  · exact O.ahMeasure_twoDepLeftCall_lt c₁ hij
  · exact O.ahMeasure_twoDepRightCall_lt c₁ hij

/-- **Corollary 1** (`Coro:NoCiclos`, `main.tex:434-437`): the recursive call digraph `𝔾` of
`Ah-Td` is a directed acyclic graph (contains no directed cycle). -/
theorem ahCallEdge_acyclic (O : AdjacencyOrder H) :
    ∀ c : AHCall O, ¬ Relation.TransGen O.ahCallEdge c c := by
  have hlt : ∀ {c₁ c₂ : AHCall O}, Relation.TransGen O.ahCallEdge c₁ c₂ →
      O.ahMeasure c₂ < O.ahMeasure c₁ := by
    intro c₁ c₂ h
    induction h with
    | single hstep => exact O.ahMeasure_lt_of_ahCallEdge hstep
    | tail _ hstep ih => exact (O.ahMeasure_lt_of_ahCallEdge hstep).trans ih
  intro c hcyc
  exact lt_irrefl _ (hlt hcyc)

/-- The reverse of `ahCallEdge` is well-founded, justifying reversed topological induction on `𝔾`
(`main.tex:452`). -/
theorem wellFounded_ahCallEdge (O : AdjacencyOrder H) :
    WellFounded (fun c₂ c₁ : AHCall O ↦ O.ahCallEdge c₁ c₂) :=
  Subrelation.wf (fun h ↦ O.ahMeasure_lt_of_ahCallEdge h) (InvImage.wf O.ahMeasure wellFounded_lt)

/-! ### Notation `T(t, w, a, b)` and Algorithm `Ah-Td(t, v, i, j)` -/

/-- **Notation `T(t, w, a, b)`** (`main.tex:441-443`): the local gadget of bags (`R`, optional `S`,
and optional attachment bags `A`, `B`) created directly by a single call `Ah-Td(t, w, a, b)`. -/
inductive LocalGadget (V : Type*) where
  /-- Base case (`a = b`, `h(c_{w, a}) = 0`): single node `R`. -/
  | base (rBag : Finset V)
  /-- 1-dependency case (`a = b`, `h(c_{w, a}) > 0`): path `R — S — A`. -/
  | oneDep (rBag sBag aBag : Finset V)
  /-- 2-dependency case (`a < b`): tree `R — S` with children `A` and `B`. -/
  | twoDep (rBag sBag aBag bBag : Finset V)

/-- Local gadget `T(t, w, a, b)` constructed during call `c` (`main.tex:397-423, 441-443`). -/
noncomputable def ahLocalGadget (O : AdjacencyOrder H) (c : AHCall O) : LocalGadget V := by
  classical
  have := H.nontrivial
  let rBag := O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj
  exact if heq : c.i = c.j then
    let ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
    if h0 : vertexHeight H.isTree O.root ch = 0 then
      .base rBag
    else
      let hint : IsInternal H.skeleton ch := by
        rw [isInternal_iff]
        intro hleaf
        exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
      let childCall := O.oneDepCall c hint
      let aBag := O.ahReps childCall.t childCall.v childCall.i childCall.j
        childCall.hwf.hi1 childCall.hwf.hij childCall.hwf.hj
      .oneDep rBag (insert ch rBag) aBag
  else
    have hij : c.i < c.j := by have := c.hwf.hij; omega
    let x := O.firstLeaf (O.childAt c.v (c.i + 1) (by have := c.hwf.hi1; omega)
      (by have := c.hwf.hj; omega))
    let leftCall := O.twoDepLeftCall c hij
    let rightCall := O.twoDepRightCall c hij
    let aBag := O.ahReps leftCall.t leftCall.v leftCall.i leftCall.j
      leftCall.hwf.hi1 leftCall.hwf.hij leftCall.hwf.hj
    let bBag := O.ahReps rightCall.t rightCall.v rightCall.i rightCall.j
      rightCall.hwf.hi1 rightCall.hwf.hij rightCall.hwf.hj
    .twoDep rBag (insert x rBag) aBag bBag

/-- **Algorithm `Ah-Td(t, v, i, j)`** (`main.tex:393-424`): constructs the bag tree for a
well-defined Almost Halin subgraph `AH_t(v, i, j)` by well-founded recursion on `O.ahMeasure c`. -/
noncomputable def ahTd (O : AdjacencyOrder H) (c : AHCall O) : BagTree V :=
  let rBag := O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj
  if heq : c.i = c.j then
    let ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
    if h0 : vertexHeight H.isTree O.root ch = 0 then
      .leaf rBag
    else
      have hint : IsInternal H.skeleton ch := by
        have := H.nontrivial
        rw [isInternal_iff]
        intro hleaf
        exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
      have _hdec : O.ahMeasure (O.oneDepCall c hint) < O.ahMeasure c :=
        O.ahMeasure_oneDepCall_lt c heq hint
      .unary rBag (insert ch rBag) (O.ahTd (O.oneDepCall c hint))
  else
    have hij : c.i < c.j := by have := c.hwf.hij; omega
    let x := O.firstLeaf (O.childAt c.v (c.i + 1) (by have := c.hwf.hi1; omega)
      (by have := c.hwf.hj; omega))
    have _hdecL : O.ahMeasure (O.twoDepLeftCall c hij) < O.ahMeasure c :=
      O.ahMeasure_twoDepLeftCall_lt c hij
    have _hdecR : O.ahMeasure (O.twoDepRightCall c hij) < O.ahMeasure c :=
      O.ahMeasure_twoDepRightCall_lt c hij
    .binary rBag (insert x rBag)
      (O.ahTd (O.twoDepLeftCall c hij))
      (O.ahTd (O.twoDepRightCall c hij))
termination_by O.ahMeasure c

private theorem ahTd_base (O : AdjacencyOrder H) (c : AHCall O) (heq : c.i = c.j)
    (h0 : vertexHeight H.isTree O.root (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega)) = 0) :
    O.ahTd c = .leaf (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj) := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at heq h0 ⊢
    subst heq
    rw [ahTd]; simp only [h0, ↓reduceDIte]

private theorem ahTd_oneDep (O : AdjacencyOrder H) (c : AHCall O) (heq : c.i = c.j)
    (h0 : vertexHeight H.isTree O.root (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega)) ≠ 0)
    (hint : IsInternal H.skeleton (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega))) :
    O.ahTd c = .unary (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj)
      (insert (O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega))
        (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj))
      (O.ahTd (O.oneDepCall c hint)) := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at heq h0 hint ⊢
    subst heq
    rw [ahTd]; simp only [h0, ↓reduceDIte]

private theorem ahTd_twoDep (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    O.ahTd c = .binary (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj)
      (insert (O.firstLeaf (O.childAt c.v (c.i + 1) (by have := c.hwf.hi1; omega)
        (by have := c.hwf.hj; omega)))
        (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj))
      (O.ahTd (O.twoDepLeftCall c hij)) (O.ahTd (O.twoDepRightCall c hij)) := by
  have hne : c.i ≠ c.j := by omega
  rw [ahTd]; simp only [hne, ↓reduceDIte]

/-! ### Proposition 2 (`AH-Linear`): Exact Call Counts and Linear Time/Size Bounds -/

/-- Total number of recursive calls executed during `Ah-Td(c)` (including `c` itself). -/
noncomputable def ahCallCount (O : AdjacencyOrder H) (c : AHCall O) : ℕ :=
  if heq : c.i = c.j then
    let ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
    if h0 : vertexHeight H.isTree O.root ch = 0 then
      1
    else
      have hint : IsInternal H.skeleton ch := by
        have := H.nontrivial
        rw [isInternal_iff]
        intro hleaf
        exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
      have _hdec : O.ahMeasure (O.oneDepCall c hint) < O.ahMeasure c :=
        O.ahMeasure_oneDepCall_lt c heq hint
      1 + O.ahCallCount (O.oneDepCall c hint)
  else
    have hij : c.i < c.j := by have := c.hwf.hij; omega
    have _hdecL : O.ahMeasure (O.twoDepLeftCall c hij) < O.ahMeasure c :=
      O.ahMeasure_twoDepLeftCall_lt c hij
    have _hdecR : O.ahMeasure (O.twoDepRightCall c hij) < O.ahMeasure c :=
      O.ahMeasure_twoDepRightCall_lt c hij
    1 + O.ahCallCount (O.twoDepLeftCall c hij) + O.ahCallCount (O.twoDepRightCall c hij)
termination_by O.ahMeasure c

private theorem ahCallCount_base (O : AdjacencyOrder H) (c : AHCall O) (heq : c.i = c.j)
    (h0 : vertexHeight H.isTree O.root (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega)) = 0) :
    O.ahCallCount c = 1 := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at heq h0 ⊢
    subst heq
    rw [ahCallCount]; simp only [h0, ↓reduceDIte]

private theorem ahCallCount_oneDep (O : AdjacencyOrder H) (c : AHCall O) (heq : c.i = c.j)
    (h0 : vertexHeight H.isTree O.root (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega)) ≠ 0)
    (hint : IsInternal H.skeleton (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega))) :
    O.ahCallCount c = 1 + O.ahCallCount (O.oneDepCall c hint) := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at heq h0 hint ⊢
    subst heq
    rw [ahCallCount]; simp only [h0, ↓reduceDIte]

private theorem ahCallCount_twoDep (O : AdjacencyOrder H) (c : AHCall O) (hij : c.i < c.j) :
    O.ahCallCount c =
      1 + O.ahCallCount (O.twoDepLeftCall c hij) + O.ahCallCount (O.twoDepRightCall c hij) := by
  have hne : c.i ≠ c.j := by omega
  rw [ahCallCount]; simp only [hne, ↓reduceDIte]

/-- Number of recursive calls in `Ah-Td(c)` whose root vertex equals `u` (`main.tex:431`). -/
noncomputable def ahCallsAtRoot (O : AdjacencyOrder H) (c : AHCall O) (u : V) : ℕ :=
  (if c.v = u then 1 else 0) +
  if heq : c.i = c.j then
    let ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
    if h0 : vertexHeight H.isTree O.root ch = 0 then
      0
    else
      have hint : IsInternal H.skeleton ch := by
        have := H.nontrivial
        rw [isInternal_iff]
        intro hleaf
        exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
      have _hdec : O.ahMeasure (O.oneDepCall c hint) < O.ahMeasure c :=
        O.ahMeasure_oneDepCall_lt c heq hint
      O.ahCallsAtRoot (O.oneDepCall c hint) u
  else
    have hij : c.i < c.j := by have := c.hwf.hij; omega
    have _hdecL : O.ahMeasure (O.twoDepLeftCall c hij) < O.ahMeasure c :=
      O.ahMeasure_twoDepLeftCall_lt c hij
    have _hdecR : O.ahMeasure (O.twoDepRightCall c hij) < O.ahMeasure c :=
      O.ahMeasure_twoDepRightCall_lt c hij
    O.ahCallsAtRoot (O.twoDepLeftCall c hij) u + O.ahCallsAtRoot (O.twoDepRightCall c hij) u
termination_by O.ahMeasure c

private theorem ahCallsAtRoot_base (O : AdjacencyOrder H) (c : AHCall O) (u : V)
    (heq : c.i = c.j)
    (h0 : vertexHeight H.isTree O.root (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega)) = 0) :
    O.ahCallsAtRoot c u = if c.v = u then 1 else 0 := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at heq h0 ⊢
    subst heq
    rw [ahCallsAtRoot]; simp only [h0, ↓reduceDIte, Nat.add_zero]

private theorem ahCallsAtRoot_oneDep (O : AdjacencyOrder H) (c : AHCall O) (u : V)
    (heq : c.i = c.j)
    (h0 : vertexHeight H.isTree O.root (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega)) ≠ 0)
    (hint : IsInternal H.skeleton (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega))) :
    O.ahCallsAtRoot c u = (if c.v = u then 1 else 0) + O.ahCallsAtRoot (O.oneDepCall c hint) u := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at heq h0 hint ⊢
    subst heq
    rw [ahCallsAtRoot]; simp only [h0, ↓reduceDIte]

private theorem ahCallsAtRoot_twoDep (O : AdjacencyOrder H) (c : AHCall O) (u : V)
    (hij : c.i < c.j) :
    O.ahCallsAtRoot c u = (if c.v = u then 1 else 0) +
      (O.ahCallsAtRoot (O.twoDepLeftCall c hij) u + O.ahCallsAtRoot (O.twoDepRightCall c hij) u) :=
  by
    have hne : c.i ≠ c.j := by omega
    rw [ahCallsAtRoot]; simp only [hne, ↓reduceDIte]

/-- Exact per-vertex call counts (`main.tex:431`):
- `u = c.v` is the root in `2 * (c.j - c.i + 1) - 1` calls;
- every internal `u ∈ V_0(c.v, c.i, c.j) \ {c.v}` is the root in `2 * δ_c(u) - 1` calls;
- every other vertex `u` is the root in `0` calls. -/
theorem ahCallsAtRoot_spec (O : AdjacencyOrder H) (c : AHCall O) (u : V) :
    (u = c.v → O.ahCallsAtRoot c u = 2 * (c.j - c.i + 1) - 1) ∧
    (u ≠ c.v → u ∈ O.skeletonBlockVerts c.v c.i c.j → IsInternal H.skeleton u →
      O.ahCallsAtRoot c u = 2 * childCount H.isTree O.root u - 1) ∧
    (u ≠ c.v → (u ∉ O.skeletonBlockVerts c.v c.i c.j ∨ ¬ IsInternal H.skeleton u) →
      O.ahCallsAtRoot c u = 0) := by
  have := H.nontrivial
  suffices h : ∀ (m : ℕ) (c : AHCall O), O.ahMeasure c = m →
      (u = c.v → O.ahCallsAtRoot c u = 2 * (c.j - c.i + 1) - 1) ∧
      (u ≠ c.v → u ∈ O.skeletonBlockVerts c.v c.i c.j → IsInternal H.skeleton u →
        O.ahCallsAtRoot c u = 2 * childCount H.isTree O.root u - 1) ∧
      (u ≠ c.v → (u ∉ O.skeletonBlockVerts c.v c.i c.j ∨ ¬ IsInternal H.skeleton u) →
        O.ahCallsAtRoot c u = 0) from h _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c hm
    by_cases heq : c.i = c.j
    · set ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
      by_cases h0 : vertexHeight H.isTree O.root ch = 0
      · rw [O.ahCallsAtRoot_base c u heq h0]
        have hleaf : IsLeaf H.skeleton ch :=
          (vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mp h0
        have hblk : O.skeletonBlockVerts c.v c.i c.j = {c.v, ch} := by
          rw [← heq, O.skeletonBlockVerts_singleton c.v c.i c.hwf.hi1
            (by have := c.hwf.hij; have := c.hwf.hj; omega)]
          have hsub : subtreeFinset H.isTree O.root ch = {ch} := by
            ext w
            rw [mem_subtreeFinset_iff, Finset.mem_singleton]
            constructor
            · intro hanc
              by_contra hne
              obtain ⟨c', ⟨hcc', -⟩, -⟩ :=
                (H.isTree.mem_sector_ne_iff_existsUnique_child (o := O.root) (u := ch)
                  (v := w)).mp ⟨hanc, hne⟩
              classical
              have hpos : 0 < childCount H.isTree O.root ch := by
                rw [childCount_eq_card_childrenFinset]
                exact Finset.card_pos.mpr ⟨c', (H.isTree.mem_childrenFinset_iff).mpr hcc'⟩
              have hz : childCount H.isTree O.root ch = 0 :=
                (isLeaf_iff_childCount_eq_zero H.isTree
                  (O.isChild_childAt c.v c.i c.hwf.hi1
                    (by have := c.hwf.hij; have := c.hwf.hj; omega)).ne_root).mp hleaf
              omega
            · intro hw; rw [hw]; exact H.isTree.isAncestor_refl O.root ch
          rw [hsub]
        refine ⟨fun huv ↦ by subst huv; simp [heq], fun huv hu_blk hu_int ↦ ?_,
          fun huv _ ↦ by simp [Ne.symm huv]⟩
        exfalso
        rw [hblk, Finset.mem_insert, Finset.mem_singleton] at hu_blk
        rcases hu_blk with rfl | rfl
        · exact huv rfl
        · exact isInternal_iff.mp hu_int hleaf
      · have hint : IsInternal H.skeleton ch := by
          rw [isInternal_iff]
          intro hleaf
          exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
        rw [O.ahCallsAtRoot_oneDep c u heq h0 hint]
        have hlt : O.ahMeasure (O.oneDepCall c hint) < m :=
          hm ▸ O.ahMeasure_oneDepCall_lt c heq hint
        obtain ⟨ih1, ih2, ih3⟩ := ih _ hlt (O.oneDepCall c hint) rfl
        have hblk_c : O.skeletonBlockVerts ch 1 (childCount H.isTree O.root ch) =
            subtreeFinset H.isTree O.root ch := O.skeletonBlockVerts_full ch
        have hblk_v : O.skeletonBlockVerts c.v c.i c.j =
            insert c.v (subtreeFinset H.isTree O.root ch) := by
          rw [← heq]
          exact O.skeletonBlockVerts_singleton c.v c.i c.hwf.hi1
            (by have := c.hwf.hij; have := c.hwf.hj; omega)
        have hv_not_c : c.v ∉ subtreeFinset H.isTree O.root ch :=
          O.notMem_subtreeFinset_childAt c.v c.i c.hwf.hi1
            (by have := c.hwf.hij; have := c.hwf.hj; omega)
        have hv_ne_ch : c.v ≠ ch :=
          (O.isChild_childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)).ne
        refine ⟨fun huv ↦ ?_, fun huv hu_blk hu_int ↦ ?_, fun huv hbad ↦ ?_⟩
        · have hzero : O.ahCallsAtRoot (O.oneDepCall c hint) u = 0 :=
            ih3 (by rw [huv]; exact hv_ne_ch)
              (Or.inl (by
                change u ∉ O.skeletonBlockVerts ch 1 (childCount H.isTree O.root ch)
                rw [hblk_c, huv]; exact hv_not_c))
          rw [hzero]; simp only [huv, ↓reduceIte]; omega
        · have hcv : ¬ c.v = u := Ne.symm huv
          simp only [hcv, ↓reduceIte, Nat.zero_add]
          by_cases huch : u = ch
          · have h1 := ih1 huch
            have h2 := O.two_le_childCount_of_internal hint
            change O.ahCallsAtRoot (O.oneDepCall c hint) u =
              2 * (childCount H.isTree O.root ch - 1 + 1) - 1 at h1
            rw [h1, huch]; omega
          · exact ih2 huch
              (by change u ∈ O.skeletonBlockVerts ch 1 (childCount H.isTree O.root ch)
                  rw [hblk_c]
                  rw [hblk_v, Finset.mem_insert] at hu_blk; exact hu_blk.resolve_left huv)
              hu_int
        · have hcv : ¬ c.v = u := Ne.symm huv
          simp only [hcv, ↓reduceIte, Nat.zero_add]
          have huch : u ≠ ch := by
            intro h
            subst h
            rcases hbad with hnot | hnint
            · apply hnot
              rw [hblk_v]
              exact Finset.mem_insert_of_mem
                ((mem_subtreeFinset_iff H.isTree).mpr (H.isTree.isAncestor_refl _ _))
            · exact hnint hint
          refine ih3 huch (hbad.imp (fun hnot ↦ ?_) id)
          change u ∉ O.skeletonBlockVerts ch 1 (childCount H.isTree O.root ch)
          rw [hblk_c]
          intro hu_c
          exact hnot (hblk_v ▸ Finset.mem_insert_of_mem hu_c)
    · have hij : c.i < c.j := by have := c.hwf.hij; omega
      rw [O.ahCallsAtRoot_twoDep c u hij]
      have hltL : O.ahMeasure (O.twoDepLeftCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepLeftCall_lt c hij
      have hltR : O.ahMeasure (O.twoDepRightCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepRightCall_lt c hij
      obtain ⟨ihL1, ihL2, ihL3⟩ := ih _ hltL (O.twoDepLeftCall c hij) rfl
      obtain ⟨ihR1, ihR2, ihR3⟩ := ih _ hltR (O.twoDepRightCall c hij) rfl
      have ⟨hunion, hinter⟩ := O.skeletonBlockVerts_two_dep c.hwf.hi1 hij c.hwf.hj
      refine ⟨fun huv ↦ ?_, fun huv hu_blk hu_int ↦ ?_, fun huv hbad ↦ ?_⟩
      · have hL := ihL1 huv
        have hR := ihR1 huv
        change O.ahCallsAtRoot (O.twoDepLeftCall c hij) u = 2 * (c.i - c.i + 1) - 1 at hL
        change O.ahCallsAtRoot (O.twoDepRightCall c hij) u = 2 * (c.j - (c.i + 1) + 1) - 1 at hR
        rw [hL, hR]; simp only [huv, ↓reduceIte]; omega
      · have hcv : ¬ c.v = u := Ne.symm huv
        simp only [hcv, ↓reduceIte, Nat.zero_add]
        rw [hunion, Finset.mem_union] at hu_blk
        rcases hu_blk with huL | huR
        · have hnotR : u ∉ O.skeletonBlockVerts c.v (c.i + 1) c.j := by
            intro hR
            have hin : u ∈ ({c.v} : Finset V) := hinter ▸ Finset.mem_inter.mpr ⟨huL, hR⟩
            exact huv (Finset.mem_singleton.mp hin)
          rw [ihL2 huv huL hu_int, ihR3 huv (Or.inl hnotR), Nat.add_zero]
        · have hnotL : u ∉ O.skeletonBlockVerts c.v c.i c.i := by
            intro hL
            have hin : u ∈ ({c.v} : Finset V) := hinter ▸ Finset.mem_inter.mpr ⟨hL, huR⟩
            exact huv (Finset.mem_singleton.mp hin)
          rw [ihL3 huv (Or.inl hnotL), ihR2 huv huR hu_int, Nat.zero_add]
      · have hcv : ¬ c.v = u := Ne.symm huv
        simp only [hcv, ↓reduceIte, Nat.zero_add]
        have hL0 : O.ahCallsAtRoot (O.twoDepLeftCall c hij) u = 0 :=
          ihL3 huv (hbad.imp (fun hnot hL ↦ hnot (hunion ▸ Finset.mem_union_left _ hL)) id)
        have hR0 : O.ahCallsAtRoot (O.twoDepRightCall c hij) u = 0 :=
          ihR3 huv (hbad.imp (fun hnot hR ↦ hnot (hunion ▸ Finset.mem_union_right _ hR)) id)
        rw [hL0, hR0]

/-- `O.ahCallCount c = ∑ u : V, O.ahCallsAtRoot c u`. -/
theorem ahCallCount_eq_sum_ahCallsAtRoot (O : AdjacencyOrder H) (c : AHCall O) :
    O.ahCallCount c = ∑ u : V, O.ahCallsAtRoot c u := by
  have := H.nontrivial
  suffices h : ∀ (m : ℕ) (c : AHCall O), O.ahMeasure c = m →
      O.ahCallCount c = ∑ u : V, O.ahCallsAtRoot c u from h _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c hm
    have hsum1 : (∑ u : V, if c.v = u then 1 else 0) = 1 := by simp
    by_cases heq : c.i = c.j
    · set ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
      by_cases h0 : vertexHeight H.isTree O.root ch = 0
      · rw [O.ahCallCount_base c heq h0, ← hsum1]
        exact Finset.sum_congr rfl fun u _ ↦ (O.ahCallsAtRoot_base c u heq h0).symm
      · have hint : IsInternal H.skeleton ch := by
          rw [isInternal_iff]
          intro hleaf
          exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
        have hlt : O.ahMeasure (O.oneDepCall c hint) < m :=
          hm ▸ O.ahMeasure_oneDepCall_lt c heq hint
        rw [O.ahCallCount_oneDep c heq h0 hint, ih _ hlt (O.oneDepCall c hint) rfl,
          ← hsum1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (O.ahCallsAtRoot_oneDep c u heq h0 hint).symm
    · have hij : c.i < c.j := by have := c.hwf.hij; omega
      have hltL : O.ahMeasure (O.twoDepLeftCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepLeftCall_lt c hij
      have hltR : O.ahMeasure (O.twoDepRightCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepRightCall_lt c hij
      rw [O.ahCallCount_twoDep c hij, ih _ hltL (O.twoDepLeftCall c hij) rfl,
        ih _ hltR (O.twoDepRightCall c hij) rfl, ← hsum1, add_assoc,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ (O.ahCallsAtRoot_twoDep c u hij).symm

/-- Linear upper bounds on both the recursive call count (`≤ 2 |V_0| - 3`) and the output bag-tree
node count (`≤ 2 * ahCallCount - 1`). -/
theorem ahCallCount_and_numNodes_le (O : AdjacencyOrder H) (c : AHCall O) :
    O.ahCallCount c + 3 ≤ 2 * (O.skeletonBlockVerts c.v c.i c.j).card ∧
    (O.ahTd c).numNodes + 1 ≤ 2 * O.ahCallCount c ∧
    1 ≤ O.ahCallCount c := by
  have := H.nontrivial
  suffices h : ∀ (m : ℕ) (c : AHCall O), O.ahMeasure c = m →
      O.ahCallCount c + 3 ≤ 2 * (O.skeletonBlockVerts c.v c.i c.j).card ∧
      (O.ahTd c).numNodes + 1 ≤ 2 * O.ahCallCount c ∧
      1 ≤ O.ahCallCount c from h _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c hm
    by_cases heq : c.i = c.j
    · set ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
      by_cases h0 : vertexHeight H.isTree O.root ch = 0
      · rw [O.ahCallCount_base c heq h0, O.ahTd_base c heq h0, BagTree.numNodes_leaf]
        have h2le : 2 ≤ (O.skeletonBlockVerts c.v c.i c.j).card := by
          have hv : c.v ∈ O.skeletonBlockVerts c.v c.i c.j :=
            O.mem_skeletonBlockVerts_iff.mpr (Or.inl rfl)
          have hch : ch ∈ O.skeletonBlockVerts c.v c.i c.j :=
            O.mem_skeletonBlockVerts_iff.mpr
              (Or.inr ⟨c.i, c.hwf.hi1, by have := c.hwf.hij; have := c.hwf.hj; omega,
                le_rfl, c.hwf.hij,
                (mem_subtreeFinset_iff H.isTree).mpr (H.isTree.isAncestor_refl _ _)⟩)
          have hne : c.v ≠ ch :=
            (O.isChild_childAt c.v c.i c.hwf.hi1
              (by have := c.hwf.hij; have := c.hwf.hj; omega)).ne
          have hsub : ({c.v, ch} : Finset V) ⊆ O.skeletonBlockVerts c.v c.i c.j := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hcard2 : ({c.v, ch} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
          exact hcard2 ▸ Finset.card_le_card hsub
        exact ⟨by omega, by omega, le_rfl⟩
      · have hint : IsInternal H.skeleton ch := by
          rw [isInternal_iff]
          intro hleaf
          exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
        rw [O.ahCallCount_oneDep c heq h0 hint, O.ahTd_oneDep c heq h0 hint, BagTree.numNodes_unary]
        have hlt : O.ahMeasure (O.oneDepCall c hint) < m :=
          hm ▸ O.ahMeasure_oneDepCall_lt c heq hint
        obtain ⟨h1, h2, h3⟩ := ih _ hlt (O.oneDepCall c hint) rfl
        have h1' : O.ahCallCount (O.oneDepCall c hint) + 3 ≤
            2 * (O.skeletonBlockVerts ch 1 (childCount H.isTree O.root ch)).card := h1
        have hcard_eq : (O.skeletonBlockVerts c.v c.i c.j).card =
            (O.skeletonBlockVerts ch 1 (childCount H.isTree O.root ch)).card + 1 := by
          rw [← heq, O.skeletonBlockVerts_singleton c.v c.i c.hwf.hi1
            (by have := c.hwf.hij; have := c.hwf.hj; omega),
            O.skeletonBlockVerts_full ch,
            Finset.card_insert_of_notMem (O.notMem_subtreeFinset_childAt c.v c.i c.hwf.hi1
              (by have := c.hwf.hij; have := c.hwf.hj; omega))]
        exact ⟨by omega, by omega, by omega⟩
    · have hij : c.i < c.j := by have := c.hwf.hij; omega
      rw [O.ahCallCount_twoDep c hij, O.ahTd_twoDep c hij, BagTree.numNodes_binary]
      have hltL : O.ahMeasure (O.twoDepLeftCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepLeftCall_lt c hij
      have hltR : O.ahMeasure (O.twoDepRightCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepRightCall_lt c hij
      obtain ⟨hL1, hL2, hL3⟩ := ih _ hltL (O.twoDepLeftCall c hij) rfl
      obtain ⟨hR1, hR2, hR3⟩ := ih _ hltR (O.twoDepRightCall c hij) rfl
      have hL1' : O.ahCallCount (O.twoDepLeftCall c hij) + 3 ≤
          2 * (O.skeletonBlockVerts c.v c.i c.i).card := hL1
      have hR1' : O.ahCallCount (O.twoDepRightCall c hij) + 3 ≤
          2 * (O.skeletonBlockVerts c.v (c.i + 1) c.j).card := hR1
      have ⟨hunion, hinter⟩ := O.skeletonBlockVerts_two_dep c.hwf.hi1 hij c.hwf.hj
      have hcard_union := Finset.card_union_add_card_inter
        (O.skeletonBlockVerts c.v c.i c.i) (O.skeletonBlockVerts c.v (c.i + 1) c.j)
      rw [← hunion, hinter, Finset.card_singleton] at hcard_union
      exact ⟨by omega, by omega, by omega⟩

/-- **Proposition 2** (`AH-Linear`, `main.tex:426-432`): `Ah-Td(t, v, i, j)` terminates with exact
per-vertex call counts `2(j - i + 1) - 1` at `v` and `2 δ_c(u) - 1` at every internal vertex
`u ∈ V_0(v, i, j) \ {v}`, executes at most `2 |V(AH_t(v, i, j))|` recursive calls (each doing
`O(1)` work), and produces a bag tree with at most `4 |V(AH_t(v, i, j))|` nodes. -/
theorem proposition_ah_linear (O : AdjacencyOrder H) (c : AHCall O) :
    O.ahCallsAtRoot c c.v = 2 * (c.j - c.i + 1) - 1 ∧
    (∀ u ∈ O.skeletonBlockVerts c.v c.i c.j, u ≠ c.v → IsInternal H.skeleton u →
      O.ahCallsAtRoot c u = 2 * childCount H.isTree O.root u - 1) ∧
    O.ahCallCount c ≤ 2 * (O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card ∧
    (O.ahTd c).numNodes ≤ 4 * (O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card := by
  obtain ⟨hcnt, hnodes, _⟩ := O.ahCallCount_and_numNodes_le c
  have hle_card : (O.skeletonBlockVerts c.v c.i c.j).card ≤
      (O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card :=
    Finset.card_le_card (O.skeletonBlockVerts_subset_ahVerts c.t c.v c.i c.j _ _ _)
  exact ⟨(O.ahCallsAtRoot_spec c c.v).1 rfl,
    fun u hu hne hint ↦ (O.ahCallsAtRoot_spec c u).2.1 hne hu hint,
    by omega, by omega⟩

/-! ### Proposition 3 (`AH-TreeDecomposition`) and Appendix B -/

/-- Full inductive specification of `O.ahTd c`: root bag = `ahReps`, vertex set = `ahVerts`,
coherence (`IsCoherent`), edge coverage of `ahSubgraph`, and every bag has cardinality `≤ 4`. -/
theorem ahTd_spec (O : AdjacencyOrder H) (c : AHCall O) :
    (O.ahTd c).rootBag = O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj ∧
    (O.ahTd c).allVerts = O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj ∧
    (O.ahTd c).IsCoherent ∧
    (∀ ⦃u w : V⦄, (O.ahSubgraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).Adj u w →
      ∃ idx, u ∈ (O.ahTd c).bagAt idx ∧ w ∈ (O.ahTd c).bagAt idx) ∧
    (∀ idx, ((O.ahTd c).bagAt idx).card ≤ 4) := by
  have := H.nontrivial
  suffices h : ∀ (m : ℕ) (c : AHCall O), O.ahMeasure c = m →
      (O.ahTd c).rootBag = O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj ∧
      (O.ahTd c).allVerts = O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj ∧
      (O.ahTd c).IsCoherent ∧
      (∀ ⦃u w : V⦄, (O.ahSubgraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).Adj u w →
        ∃ idx, u ∈ (O.ahTd c).bagAt idx ∧ w ∈ (O.ahTd c).bagAt idx) ∧
      (∀ idx, ((O.ahTd c).bagAt idx).card ≤ 4) from h _ c rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro c hm
    set rBag := O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj
    have hrCard : rBag.card ≤ 3 := O.card_ahReps_le_three c.t c.v c.i c.j _ _ _
    have hrSub : rBag ⊆ O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj :=
      O.ahReps_subset_ahVerts c.t c.v c.i c.j _ _ _
    have hv_in_rBag : c.v ∈ rBag := (O.mem_ahReps_iff c.t c.v c.i c.j _ _ _).mpr (Or.inl rfl)
    by_cases heq : c.i = c.j
    · set ch := O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)
      by_cases h0 : vertexHeight H.isTree O.root ch = 0
      · rw [O.ahTd_base c heq h0]
        have hleaf : IsLeaf H.skeleton ch :=
          (vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mp h0
        have hv_eq : rBag = O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj := by
          cases c with
          | mk t v i j hwf =>
            dsimp only at heq hleaf ⊢
            subst heq
            exact (O.ahVerts_eq_ahReps_of_leaf t hwf.hi1 hwf.hj hleaf).symm
        refine ⟨BagTree.rootBag_leaf _, (BagTree.allVerts_leaf _).trans hv_eq, .leaf _, ?_, ?_⟩
        · intro u w hadj
          have hu : u ∈ rBag := by
            rw [hv_eq]
            have := (O.ahSubgraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).edge_vert hadj
            rwa [O.ahSubgraph_verts_eq, Finset.mem_coe] at this
          have hw : w ∈ rBag := by
            rw [hv_eq]
            have := (O.ahSubgraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).edge_vert hadj.symm
            rwa [O.ahSubgraph_verts_eq, Finset.mem_coe] at this
          exact ⟨0, by rw [BagTree.bagAt_leaf]; exact hu, by rw [BagTree.bagAt_leaf]; exact hw⟩
        · intro idx
          rw [BagTree.bagAt_leaf]
          exact hrCard.trans (by decide)
      · have hint : IsInternal H.skeleton ch := by
          rw [isInternal_iff]
          intro hleaf
          exact h0 ((vertexHeight_eq_zero_iff H.isTree O.root_internal ch).mpr hleaf)
        rw [O.ahTd_oneDep c heq h0 hint]
        have hlt : O.ahMeasure (O.oneDepCall c hint) < m :=
          hm ▸ O.ahMeasure_oneDepCall_lt c heq hint
        obtain ⟨hrootC, hvertsC, hcohC, hedgesC, hcardC⟩ := ih _ hlt (O.oneDepCall c hint) rfl
        have hsCard : (insert ch rBag).card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (by omega)
        have hverts_one :
            O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj =
              insert c.v (O.ahVerts (O.oneDepCall c hint).t (O.oneDepCall c hint).v
                (O.oneDepCall c hint).i (O.oneDepCall c hint).j
                (O.oneDepCall c hint).hwf.hi1 (O.oneDepCall c hint).hwf.hij
                (O.oneDepCall c hint).hwf.hj) ∧
            c.v ∉ O.ahVerts (O.oneDepCall c hint).t (O.oneDepCall c hint).v
              (O.oneDepCall c hint).i (O.oneDepCall c hint).j
              (O.oneDepCall c hint).hwf.hi1 (O.oneDepCall c hint).hwf.hij
              (O.oneDepCall c hint).hwf.hj := by
          cases c with
          | mk t v i j hwf =>
            dsimp only [oneDepCall] at heq hint ⊢
            subst heq
            exact O.ahVerts_one_dep t hwf.hi1 hwf.hj hint
        set ω := O.omegaVertex c.t c.v c.j (by have := c.hwf.hi1; have := c.hwf.hij; omega) c.hwf.hj
        have hrepsC_eq :
            O.ahReps (O.oneDepCall c hint).t (O.oneDepCall c hint).v
              (O.oneDepCall c hint).i (O.oneDepCall c hint).j
              (O.oneDepCall c hint).hwf.hi1 (O.oneDepCall c hint).hwf.hij
              (O.oneDepCall c hint).hwf.hj = {ch, O.firstLeaf ch, ω} := by
          cases c with
          | mk t v i j hwf =>
            dsimp only [oneDepCall, ω] at heq hint ⊢
            subst heq
            exact O.ahReps_one_dep t hwf.hi1 hwf.hj hint
        have hch_in_V : ch ∈ O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj := by
          rw [hverts_one.1]
          apply Finset.mem_insert_of_mem
          apply O.ahReps_subset_ahVerts (O.oneDepCall c hint).t (O.oneDepCall c hint).v
            (O.oneDepCall c hint).i (O.oneDepCall c hint).j _ _ _
          rw [hrepsC_eq]
          exact Finset.mem_insert_self _ _
        refine ⟨BagTree.rootBag_unary _ _ _, ?_, ?_, ?_, ?_⟩
        · rw [BagTree.allVerts_unary, hvertsC]
          ext u
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro ((hu | (rfl | hu)) | hu)
            · exact hrSub hu
            · exact hch_in_V
            · exact hrSub hu
            · rw [hverts_one.1]; exact Finset.mem_insert_of_mem hu
          · intro hu
            rw [hverts_one.1, Finset.mem_insert] at hu
            rcases hu with rfl | huC
            · exact Or.inl (Or.inl hv_in_rBag)
            · exact Or.inr huC
        · refine .unary hcohC (Finset.subset_insert ch rBag) ?_
          intro u huS huC
          rw [hvertsC] at huC
          rw [hrootC, hrepsC_eq]
          have huv : u ≠ c.v := fun h ↦ hverts_one.2 (h ▸ huC)
          rw [Finset.mem_insert, O.mem_ahReps_iff] at huS
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases huS with rfl | (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact absurd rfl huv
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · intro u w hadj
          have hdecomp : ((u = c.v ∧ w = ch) ∨ (u = ch ∧ w = c.v)) ∨
              (O.ahSubgraph (O.oneDepCall c hint).t (O.oneDepCall c hint).v
                (O.oneDepCall c hint).i (O.oneDepCall c hint).j
                (O.oneDepCall c hint).hwf.hi1 (O.oneDepCall c hint).hwf.hij
                (O.oneDepCall c hint).hwf.hj).Adj u w := by
            cases c with
            | mk t v i j hwf =>
              dsimp only [oneDepCall] at heq hint hadj ⊢
              subst heq
              exact O.ahSubgraph_adj_one_dep hwf.hi1 hwf.hj hint hadj
          rcases hdecomp with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hadjC
          · exact BagTree.exists_bagAt_unary_of_sBag
              (Finset.mem_insert_of_mem hv_in_rBag) (Finset.mem_insert_self _ _)
          · exact BagTree.exists_bagAt_unary_of_sBag
              (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hv_in_rBag)
          · exact BagTree.exists_bagAt_unary_of_child (hedgesC hadjC)
        · exact BagTree.card_bagAt_unary_le (hrCard.trans (by decide)) hsCard hcardC
    · have hij : c.i < c.j := by have := c.hwf.hij; omega
      rw [O.ahTd_twoDep c hij]
      set x := O.firstLeaf (O.childAt c.v (c.i + 1) (by have := c.hwf.hi1; omega)
        (by have := c.hwf.hj; omega))
      set l1 := O.firstLeaf (O.childAt c.v c.i c.hwf.hi1
        (by have := c.hwf.hij; have := c.hwf.hj; omega))
      set ω := O.omegaVertex c.t c.v c.j (by have := c.hwf.hi1; have := c.hwf.hij; omega) c.hwf.hj
      have hltL : O.ahMeasure (O.twoDepLeftCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepLeftCall_lt c hij
      have hltR : O.ahMeasure (O.twoDepRightCall c hij) < m :=
        hm ▸ O.ahMeasure_twoDepRightCall_lt c hij
      obtain ⟨hrootL, hvertsL, hcohL, hedgesL, hcardL⟩ := ih _ hltL (O.twoDepLeftCall c hij) rfl
      obtain ⟨hrootR, hvertsR, hcohR, hedgesR, hcardR⟩ := ih _ hltR (O.twoDepRightCall c hij) rfl
      have hsCard : (insert x rBag).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
      have ⟨hunionV, hinterV⟩ := O.ahVerts_two_dep c.hwf hij
      have hrepsL_eq :
          O.ahReps (O.twoDepLeftCall c hij).t (O.twoDepLeftCall c hij).v
            (O.twoDepLeftCall c hij).i (O.twoDepLeftCall c hij).j
            (O.twoDepLeftCall c hij).hwf.hi1 (O.twoDepLeftCall c hij).hwf.hij
            (O.twoDepLeftCall c hij).hwf.hj = {c.v, l1, x} :=
        O.ahReps_two_dep_left c.hwf.hi1 hij c.hwf.hj
      have hrepsR_eq :
          O.ahReps (O.twoDepRightCall c hij).t (O.twoDepRightCall c hij).v
            (O.twoDepRightCall c hij).i (O.twoDepRightCall c hij).j
            (O.twoDepRightCall c hij).hwf.hi1 (O.twoDepRightCall c hij).hwf.hij
            (O.twoDepRightCall c hij).hwf.hj = {c.v, x, ω} :=
        O.ahReps_two_dep_right c.t c.hwf.hi1 hij c.hwf.hj
      have hl1_in_L : l1 ∈
          O.ahVerts (O.twoDepLeftCall c hij).t (O.twoDepLeftCall c hij).v
            (O.twoDepLeftCall c hij).i (O.twoDepLeftCall c hij).j
            (O.twoDepLeftCall c hij).hwf.hi1 (O.twoDepLeftCall c hij).hwf.hij
            (O.twoDepLeftCall c hij).hwf.hj := by
        apply O.ahReps_subset_ahVerts
        rw [hrepsL_eq]
        simp
      have hω_in_R : ω ∈
          O.ahVerts (O.twoDepRightCall c hij).t (O.twoDepRightCall c hij).v
            (O.twoDepRightCall c hij).i (O.twoDepRightCall c hij).j
            (O.twoDepRightCall c hij).hwf.hi1 (O.twoDepRightCall c hij).hwf.hij
            (O.twoDepRightCall c hij).hwf.hj := by
        apply O.ahReps_subset_ahVerts
        rw [hrepsR_eq]
        simp
      have hx_in_V : x ∈ O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj := by
        rw [← hunionV]
        apply Finset.mem_union_left
        apply O.ahReps_subset_ahVerts
        rw [O.ahReps_two_dep_left c.hwf.hi1 hij c.hwf.hj]
        simp [x]
      refine ⟨BagTree.rootBag_binary _ _ _ _, ?_, ?_, ?_, ?_⟩
      · rw [BagTree.allVerts_binary, hvertsL, hvertsR]
        ext u
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (((hu | (rfl | hu)) | huL) | huR)
          · exact hrSub hu
          · exact hx_in_V
          · exact hrSub hu
          · exact hunionV ▸ Finset.mem_union_left _ huL
          · exact hunionV ▸ Finset.mem_union_right _ huR
        · intro hu
          rw [← hunionV, Finset.mem_union] at hu
          rcases hu with huL | huR
          · exact Or.inl (Or.inr huL)
          · exact Or.inr huR
      · refine .binary hcohL hcohR (Finset.subset_insert x rBag) ?_ ?_ ?_
        · intro u huL huR
          rw [hvertsL] at huL
          rw [hvertsR] at huR
          have hmem : u ∈ ({c.v, x} : Finset V) :=
            hinterV ▸ Finset.mem_inter.mpr ⟨huL, huR⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rw [Finset.mem_insert]
          rcases hmem with rfl | rfl
          · exact Or.inr hv_in_rBag
          · exact Or.inl rfl
        · intro u huS huL
          rw [hvertsL] at huL
          rw [hrootL, hrepsL_eq]
          rw [Finset.mem_insert, O.mem_ahReps_iff] at huS
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases huS with rfl | (rfl | rfl | rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · have hmem : ω ∈ ({c.v, x} : Finset V) :=
              hinterV ▸ Finset.mem_inter.mpr ⟨huL, hω_in_R⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
        · intro u huS huR
          rw [hvertsR] at huR
          rw [hrootR, hrepsR_eq]
          rw [Finset.mem_insert, O.mem_ahReps_iff] at huS
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases huS with rfl | (rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · have hmem : l1 ∈ ({c.v, x} : Finset V) :=
              hinterV ▸ Finset.mem_inter.mpr ⟨hl1_in_L, huR⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr rfl)
      · intro u w hadj
        rcases O.ahSubgraph_adj_two_dep c.hwf hij hadj with hadjL | hadjR
        · exact BagTree.exists_bagAt_binary_of_left (hedgesL hadjL)
        · exact BagTree.exists_bagAt_binary_of_right (hedgesR hadjR)
      · exact BagTree.card_bagAt_binary_le (hrCard.trans (by decide)) hsCard hcardL hcardR

/-- The `SimpleGraph.RootedTreeDecomposition` of `AH_t(v, i, j)` produced by `Ah-Td(t, v, i, j)`. -/
noncomputable def ahTdRootedDecomp (O : AdjacencyOrder H) (c : AHCall O) :
    (O.ahGraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).RootedTreeDecomposition
      (O.ahTd c).size :=
  let hsp := O.ahTd_spec c
  (O.ahTd c).toSubgraphRootedTreeDecomposition
    (O.ahSubgraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj)
    hsp.2.2.1
    (fun u ↦ by rw [hsp.2.1, O.ahSubgraph_verts_eq, Finset.mem_coe])
    hsp.2.2.2.1

/-- The `SimpleGraph.TreeDecomposition` of `AH_t(v, i, j)` produced by `Ah-Td(t, v, i, j)`. -/
noncomputable def ahTdDecomp (O : AdjacencyOrder H) (c : AHCall O) :
    (O.ahGraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).TreeDecomposition
      (Fin ((O.ahTd c).size + 1)) :=
  (O.ahTdRootedDecomp c).toTreeDecomposition

/-- **Proposition 3** (`AH-TreeDecomposition`, `main.tex:445-487`, sharp repair):
`Ah-Td(t, v, i, j)` computes a valid tree decomposition of `AH_t(v, i, j)` of width at most `3`
(every bag has cardinality at most `4`), with root bag equal to `ahReps`. -/
theorem proposition_ah_treeDecomposition (O : AdjacencyOrder H) (c : AHCall O) :
    (O.ahTdDecomp c).width ≤ 3 ∧
    (O.ahTd c).rootBag = O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj := by
  refine ⟨?_, (O.ahTd_spec c).1⟩
  rw [ahTdDecomp, ahTdRootedDecomp, BagTree.toSubgraphRootedTreeDecomposition_width_le_iff]
  exact (O.ahTd_spec c).2.2.2.2

/-- **Appendix B** (`appendix:BaseCase`, `main.tex:651-660`): when `c.i = c.j` and
`h(c_{v, i}) = 0` (`c_{v, i}` is a leaf), `Ah-Td(c)` invokes no recursive call, returns the
single-node bag tree `.leaf (ahReps ...)`, and its tree decomposition has exact width `2` (for
`type1`) or `1` (for `type2`) — supporting Formalization Note 1. -/
theorem appendixB_baseCase (O : AdjacencyOrder H) (c : AHCall O)
    (heq : c.i = c.j)
    (hleaf : IsLeaf H.skeleton (O.childAt c.v c.i c.hwf.hi1
      (by have := c.hwf.hij; have := c.hwf.hj; omega))) :
    O.ahTd c = .leaf (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj) ∧
    (O.ahTdDecomp c).width = match c.t with | .type1 => 2 | .type2 => 1 := by
  have := H.nontrivial
  have h0 : vertexHeight H.isTree O.root
      (O.childAt c.v c.i c.hwf.hi1 (by have := c.hwf.hij; have := c.hwf.hj; omega)) = 0 :=
    (vertexHeight_eq_zero_iff H.isTree O.root_internal _).mpr hleaf
  have htd_eq : O.ahTd c = .leaf (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj) :=
    O.ahTd_base c heq h0
  have hcard : (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card =
      match c.t with | .type1 => 3 | .type2 => 2 := by
    cases c with
    | mk t v i j hwf =>
      dsimp only at heq hleaf ⊢
      subst heq
      exact O.card_ahReps_of_leaf t hwf.hi1 hwf.hj hleaf
  have hcard_pos : 1 ≤ (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card := by
    rw [hcard]
    cases c.t <;> decide
  have hbag_leaf : ∀ (bt : BagTree V) (B : Finset V), bt = .leaf B →
      ∀ (idx : Fin (bt.size + 1)), (bt.bagAt idx).card = B.card := by
    rintro _ B rfl idx
    rw [BagTree.bagAt_leaf]
  refine ⟨htd_eq, ?_⟩
  have hw_le : (O.ahTdDecomp c).width ≤
      (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card - 1 := by
    rw [ahTdDecomp, ahTdRootedDecomp, BagTree.toSubgraphRootedTreeDecomposition_width_le_iff]
    intro idx
    rw [hbag_leaf _ _ htd_eq idx]
    omega
  have hge : (O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).card - 1 ≤
      (O.ahTdDecomp c).width := by
    apply TreeDecomposition.le_width_of_le_card (t := 0)
    rw [ahTdDecomp, RootedTreeDecomposition.toTreeDecomposition_bag, ahTdRootedDecomp,
      BagTree.card_bag_toSubgraphRootedTreeDecomposition, BagTree.bagAt_zero,
      (O.ahTd_spec c).1]
    omega
  have heq_w := le_antisymm hw_le hge
  rw [heq_w, hcard]
  cases c.t <;> rfl

end AdjacencyOrder

/-! ### Section 6: Algorithm `H-Td(H)`, Proposition 4, and Optimal Treewidth `3` -/

namespace HalinGraph

section HTd

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Choose the root vertex `r` of skeleton degree `≥ 3` (Remark 3) and construct the Section 4
adjacency order (`H-Td` Step 2, `main.tex:505`). -/
noncomputable def hTdOrder (H : HalinGraph V) : AdjacencyOrder H := by
  classical
  let h := H.exists_internal_degree_ge_three
  exact AdjacencyOrder.ofRoot H h.choose (by
    rw [isInternal_iff_degree_ne_one]
    have := h.choose_spec
    omega)

/-- The top-level call `Ah-Td(2, r, 1, δ_c(r))` invoked by `H-Td(H)` Step 3 (`main.tex:506`). -/
noncomputable def hTdCall (H : HalinGraph V) : AdjacencyOrder.AHCall H.hTdOrder :=
  let O := H.hTdOrder
  ⟨.type2, O.root, 1, childCount H.isTree O.root O.root,
    ⟨le_rfl, by have := O.two_le_childCount_of_internal O.root_internal; omega, le_rfl,
      fun h ↦ by cases h.1⟩⟩

private theorem ahVerts_of_root_type2 {H : HalinGraph V}
    (O : AdjacencyOrder H) (c : AdjacencyOrder.AHCall O)
    (ht : c.t = .type2) (hv : c.v = O.root) (hi : c.i = 1)
    (hj : c.j = childCount H.isTree O.root O.root) :
    O.ahVerts c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj = Finset.univ := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at ht hv hi hj ⊢
    subst ht hv hi hj
    rw [O.ahVerts_type2_eq, O.skeletonBlockVerts_root_full]

private theorem mem_ahReps_of_root_type2 {H : HalinGraph V}
    (O : AdjacencyOrder H) (c : AdjacencyOrder.AHCall O)
    (ht : c.t = .type2) (hv : c.v = O.root) (hi : c.i = 1)
    (hj : c.j = childCount H.isTree O.root O.root)
    (h1 : 1 ≤ childCount H.isTree O.root O.root) :
    O.firstLeaf (O.childAt O.root 1 le_rfl h1) ∈
      O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj ∧
    O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root) h1 le_rfl) ∈
      O.ahReps c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at ht hv hi hj ⊢
    subst ht hv hi hj
    refine ⟨(O.mem_ahReps_iff _ _ _ _ _ _ _).mpr (Or.inr (Or.inl rfl)), ?_⟩
    rw [O.mem_ahReps_iff, O.omegaVertex_type2_eq]
    exact Or.inr (Or.inr rfl)

private theorem ahSubgraph_adj_of_root_type2 {H : HalinGraph V} (O : AdjacencyOrder H)
    (c : AdjacencyOrder.AHCall O)
    (ht : c.t = .type2) (hv : c.v = O.root) (hi : c.i = 1)
    (hj : c.j = childCount H.isTree O.root O.root)
    (h1 : 1 ≤ childCount H.isTree O.root O.root) {u w : V}
    (hadj : H.graph.Adj u w)
    (hnot : ¬ ((u = O.firstLeaf (O.childAt O.root 1 le_rfl h1) ∧
                w = O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root) h1 le_rfl)) ∨
               (u = O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root) h1 le_rfl) ∧
                w = O.firstLeaf (O.childAt O.root 1 le_rfl h1)))) :
    (O.ahSubgraph c.t c.v c.i c.j c.hwf.hi1 c.hwf.hij c.hwf.hj).Adj u w := by
  cases c with
  | mk t v i j hwf =>
    dsimp only at ht hv hi hj ⊢
    subst ht hv hi hj
    rw [O.ahSubgraph_type2_adj_iff, O.skeletonBlockVerts_root_full]
    exact ⟨Finset.mem_univ u, Finset.mem_univ w, hadj, fun ⟨_, _, _, h⟩ ↦ hnot h⟩

/-- **Algorithm `H-Td(H)`** (`main.tex:502-507`): computes a `SimpleGraph.RootedTreeDecomposition`
of `H.graph` by running `Ah-Td(2, r, 1, δ_c(r))` on `H.hTdOrder`. -/
noncomputable def hTd (H : HalinGraph V) :
    H.graph.RootedTreeDecomposition (H.hTdOrder.ahTd H.hTdCall).size :=
  let O := H.hTdOrder
  let c := H.hTdCall
  let hsp := O.ahTd_spec c
  have h1 : 1 ≤ childCount H.isTree O.root O.root := by
    have := O.two_le_childCount_of_internal O.root_internal; omega
  (O.ahTd c).toRootedTreeDecomposition H.graph hsp.2.2.1
    (fun v ↦ by
      rw [hsp.2.1, ahVerts_of_root_type2 O c rfl rfl rfl rfl]
      exact Finset.mem_univ v)
    (fun u w hadj ↦ by
      set lfirst := O.firstLeaf (O.childAt O.root 1 le_rfl h1)
      set llast := O.lastLeaf (O.childAt O.root (childCount H.isTree O.root O.root) h1 le_rfl)
      have ⟨hlfirst_mem, hllast_mem⟩ := mem_ahReps_of_root_type2 O c rfl rfl rfl rfl h1
      by_cases hwrap : (u = lfirst ∧ w = llast) ∨ (u = llast ∧ w = lfirst)
      · refine ⟨0, ?_, ?_⟩
        · rw [BagTree.bagAt_zero, hsp.1]
          rcases hwrap with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hlfirst_mem
          · exact hllast_mem
        · rw [BagTree.bagAt_zero, hsp.1]
          rcases hwrap with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hllast_mem
          · exact hlfirst_mem
      · exact hsp.2.2.2.1 (ahSubgraph_adj_of_root_type2 O c rfl rfl rfl rfl h1 hadj hwrap))

/-- The `SimpleGraph.TreeDecomposition` of `H.graph` returned by `H-Td(H)`. -/
noncomputable def hTdDecomp (H : HalinGraph V) :
    H.graph.TreeDecomposition (Fin ((H.hTdOrder.ahTd H.hTdCall).size + 1)) :=
  H.hTd.toTreeDecomposition

/-- **Proposition 4** (`section:HalinPropuesta`, `main.tex:509-514`):
`H-Td(H)` computes a valid tree decomposition of `H.graph` of **exact** width `3` in linear time:
- `(H.hTdDecomp).width = 3`;
- Appendix A climbing `x`-assignment takes `≤ 2 |V|` steps;
- Appendix A climbing sorted-children construction takes `≤ 2 |V|` steps;
- `Ah-Td` performs `≤ 2 |V|` recursive calls;
- the resulting decomposition tree has `≤ 4 |V|` nodes. -/
theorem proposition_hTd_optimal_linear (H : HalinGraph V) :
    H.hTdDecomp.width = 3 ∧
    H.hTdOrder.climbAssignX.steps ≤ 2 * Fintype.card V ∧
    H.hTdOrder.climbBuildChildren.steps ≤ 2 * Fintype.card V ∧
    H.hTdOrder.ahCallCount H.hTdCall ≤ 2 * Fintype.card V ∧
    (H.hTdOrder.ahTd H.hTdCall).numNodes ≤ 4 * Fintype.card V := by
  have hw_le : H.hTdDecomp.width ≤ 3 := by
    rw [hTdDecomp, hTd, BagTree.toRootedTreeDecomposition_width_le_iff]
    exact (H.hTdOrder.ahTd_spec H.hTdCall).2.2.2.2
  have hw_ge : 3 ≤ H.hTdDecomp.width :=
    H.three_le_treewidth.trans (SimpleGraph.treewidth_le_width H.hTdDecomp)
  have hlin := H.hTdOrder.proposition_ah_linear H.hTdCall
  have hcard_ah : (H.hTdOrder.ahVerts H.hTdCall.t H.hTdCall.v H.hTdCall.i H.hTdCall.j
      H.hTdCall.hwf.hi1 H.hTdCall.hwf.hij H.hTdCall.hwf.hj).card = Fintype.card V := by
    rw [ahVerts_of_root_type2 H.hTdOrder H.hTdCall rfl rfl rfl rfl, Finset.card_univ]
  refine ⟨le_antisymm hw_le hw_ge,
    (H.hTdOrder.climbAssignX_correct_and_linear).2,
    (H.hTdOrder.climbBuildChildren_correct_and_linear).2,
    hcard_ah ▸ hlin.2.2.1,
    hcard_ah ▸ hlin.2.2.2⟩

end HTd

/-- Every Halin graph has exact treewidth `3` (`main.tex:55, 232, 510`). -/
theorem treewidth_eq_three {V : Type*} [Finite V] (H : HalinGraph V) : H.graph.treewidth = 3 := by
  classical
  have := Fintype.ofFinite V
  have hle : H.graph.treewidth ≤ 3 :=
    (SimpleGraph.treewidth_le_width H.hTdDecomp).trans (H.proposition_hTd_optimal_linear.1.le)
  exact le_antisymm hle H.three_le_treewidth

end HalinGraph

/-- Any simple graph `G` that is a Halin graph (`IsHalinGraph G`) has exact treewidth `3`. -/
theorem IsHalinGraph.treewidth_eq_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsHalinGraph G) : G.treewidth = 3 := by
  obtain ⟨H, rfl⟩ := isHalinGraph_iff.mp hG
  exact H.treewidth_eq_three

end Papers.arxiv_2506_02346
