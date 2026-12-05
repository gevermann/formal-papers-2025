module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06564.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Lattice.Nat

/-!
# Adaptive Decision Trees and Partial Decision Trees (Section 2.1)

This module formalizes full and partial adaptive vertex-query decision trees for the Graph Search
Problem (`main.tex:108, 277-307`, `arXiv:2511.06564`):

## Main definitions

* `DecisionTreeOn`, `DecisionTree`: full adaptive vertex-query decision trees on connected
  subgraphs and on the full graph `G`.
* `DecisionTreeOn.querySeq`, `DecisionTreeOn.candidateSet`: the query sequence `Q_G(D, x)` and
  candidate subgraph `V(G_{D, v})`.
* `DecisionTreeOn.costOn`, `cost`, `optCost`: weighted average-case search cost `c_G(D)` and
  optimal cost `OPT(G)`.
* `PartialDecisionTree`, `buildPartialOnSeparator`, `PartialDecisionTree.graft`: partial decision
  trees built on a separator `S` and grafting recursive subtrees onto unexpanded components.
-/

public section

namespace Papers.arxiv_2511_06564

section DecisionTrees

variable {V : Type*}

/-- A full adaptive vertex-query decision tree on a connected subgraph carrier `U ⊆ V`
(`main.tex:108, 277-279`). Each node queries a root vertex `r ∈ U` and assigns a decision tree
to each connected component of `G[U \ {r}]`. -/
inductive DecisionTreeOn (G : SimpleGraph V) : Finset V → Type _
  | node {U : Finset V} (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
      (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C) :
      DecisionTreeOn G U

/-- A full decision tree for the entire graph `G`. -/
abbrev DecisionTree [Fintype V] (G : SimpleGraph V) := DecisionTreeOn G Finset.univ

/-- The root vertex queried first by a decision tree. -/
def DecisionTreeOn.root {G : SimpleGraph V} {U : Finset V} : DecisionTreeOn G U → V
  | .node _ r _ _ => r

/-- The root query belongs to `U`. -/
theorem DecisionTreeOn.root_mem {G : SimpleGraph V} {U : Finset V} (D : DecisionTreeOn G U) :
    D.root ∈ U := by
  cases D with
  | node _ _ hr _ => exact hr

/-- The domain of any `DecisionTreeOn G U` is a connected subset. -/
theorem DecisionTreeOn.connectedSubset {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) : IsConnectedSubset G U := by
  cases D with
  | node hU _ _ _ => exact hU

/-- The sequence of queries `Q_G(D, x)` performed to locate `x ∈ U` (`main.tex:112, 281`).
Returns `[]` for `x ∉ U`. -/
noncomputable def DecisionTreeOn.querySeq {G : SimpleGraph V} :
    {U : Finset V} → DecisionTreeOn G U → V → List V
  | U, .node _ r _ children, x => by
    classical
    exact if hx : x ∈ U then
      if hxr : x = r then [r]
      else
        have hxr' : x ∉ ({r} : Finset V) := Finset.notMem_singleton.mpr hxr
        let hEx := existsUnique_mem_componentsAfterDelete (G := G) hx hxr'
        r :: querySeq (children hEx.choose hEx.choose_spec.1.1) x
    else []

/-- For `x ∉ U`, `querySeq` is empty. -/
theorem DecisionTreeOn.querySeq_of_notMem {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {x : V} (hx : x ∉ U) : D.querySeq x = [] := by
  cases D with
  | node hU r hr children =>
    classical
    simp [DecisionTreeOn.querySeq, hx]

/-- When `x = r`, `querySeq` is `[r]`. -/
theorem DecisionTreeOn.querySeq_root {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C) :
    (DecisionTreeOn.node hU r hr children).querySeq r = [r] := by
  classical
  simp [DecisionTreeOn.querySeq, hr]

/-- When `x ∈ C` for a component `C ∈ G[U \ {r}]`, `querySeq` prepends `r` to the child's
`querySeq`. -/
theorem DecisionTreeOn.querySeq_child {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C)
    {C : Finset V} (hC : C ∈ componentsAfterDelete G U {r}) {x : V} (hxC : x ∈ C) :
    (DecisionTreeOn.node hU r hr children).querySeq x = r :: (children C hC).querySeq x := by
  classical
  obtain ⟨hxU, hxNotR⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC hxC
  have hxr : x ≠ r := Finset.notMem_singleton.mp hxNotR
  simp only [DecisionTreeOn.querySeq, hxU, ↓reduceDIte, hxr]
  have hEx := existsUnique_mem_componentsAfterDelete (G := G) hxU hxNotR
  have hEq : hEx.choose = C := hEx.unique hEx.choose_spec.1 ⟨hC, hxC⟩
  congr 1
  cases hEq
  rfl

/-- Every vertex in `D.querySeq x` belongs to `U`. -/
theorem DecisionTreeOn.mem_of_mem_querySeq {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {x q : V} (hq : q ∈ D.querySeq x) : q ∈ U := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hxU : x ∈ U
    · by_cases hxr : x = r
      · subst hxr
        rw [DecisionTreeOn.querySeq_root] at hq
        simp only [List.mem_singleton] at hq
        exact hq ▸ hr
      · obtain ⟨C, ⟨hC, hxC⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hxU (Finset.notMem_singleton.mpr hxr)
        rw [DecisionTreeOn.querySeq_child hU r hr children hC hxC] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hr
        · exact subset_of_mem_componentsAfterDelete hC (ih C hC hq')
    · rw [DecisionTreeOn.querySeq_of_notMem _ hxU] at hq
      simp at hq

/-- Every query sequence `D.querySeq x` is duplicate-free. -/
theorem DecisionTreeOn.nodup_querySeq {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) (x : V) : (D.querySeq x).Nodup := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hxU : x ∈ U
    · by_cases hxr : x = r
      · rcases hxr with rfl
        rw [DecisionTreeOn.querySeq_root]
        exact List.nodup_singleton x
      · obtain ⟨C, ⟨hC, hxC⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hxU (Finset.notMem_singleton.mpr hxr)
        rw [DecisionTreeOn.querySeq_child hU r hr children hC hxC, List.nodup_cons]
        refine ⟨fun hrMem => ?_, ih C hC⟩
        have hrC := (children C hC).mem_of_mem_querySeq hrMem
        exact (mem_and_notMem_of_mem_componentsAfterDelete hC hrC).2 (Finset.mem_singleton_self r)
    · rw [DecisionTreeOn.querySeq_of_notMem _ hxU]
      exact List.nodup_nil

/-- The candidate vertex set `V(G_{D, v})` in which vertex `v` is queried when executing `D`
(`main.tex:298-299`). Returns `∅` for `v ∉ U`. -/
noncomputable def DecisionTreeOn.candidateSet {G : SimpleGraph V} :
    {U : Finset V} → DecisionTreeOn G U → V → Finset V
  | U, .node _ r _ children, v => by
    classical
    exact if hv : v ∈ U then
      if hvr : v = r then U
      else
        have hvr' : v ∉ ({r} : Finset V) := Finset.notMem_singleton.mpr hvr
        let hEx := existsUnique_mem_componentsAfterDelete (G := G) hv hvr'
        candidateSet (children hEx.choose hEx.choose_spec.1.1) v
    else ∅

/-- For `v ∉ U`, `candidateSet D v = ∅`. -/
theorem DecisionTreeOn.candidateSet_of_notMem {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {v : V} (hv : v ∉ U) : D.candidateSet v = ∅ := by
  cases D with
  | node hU r hr children =>
    classical
    simp [DecisionTreeOn.candidateSet, hv]

/-- At the root `r`, `candidateSet` is the full domain `U`. -/
theorem DecisionTreeOn.candidateSet_root {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C) :
    (DecisionTreeOn.node hU r hr children).candidateSet r = U := by
  classical
  simp [DecisionTreeOn.candidateSet, hr]

/-- For `v ∈ C` in a component `C ∈ G[U \ {r}]`, `candidateSet` delegates to the child on `C`. -/
theorem DecisionTreeOn.candidateSet_child {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C)
    {C : Finset V} (hC : C ∈ componentsAfterDelete G U {r}) {v : V} (hvC : v ∈ C) :
    (DecisionTreeOn.node hU r hr children).candidateSet v = (children C hC).candidateSet v := by
  classical
  obtain ⟨hvU, hvNotR⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC hvC
  have hvr : v ≠ r := Finset.notMem_singleton.mp hvNotR
  simp only [DecisionTreeOn.candidateSet, hvU, ↓reduceDIte, hvr]
  have hEx := existsUnique_mem_componentsAfterDelete (G := G) hvU hvNotR
  have hEq : hEx.choose = C := hEx.unique hEx.choose_spec.1 ⟨hC, hvC⟩
  congr 1
  cases hEq
  rfl

/-- Every candidate set `D.candidateSet v` is a subset of `U`. -/
theorem DecisionTreeOn.candidateSet_subset {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) (v : V) : D.candidateSet v ⊆ U := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hvU : v ∈ U
    · by_cases hvr : v = r
      · subst hvr
        rw [DecisionTreeOn.candidateSet_root]
      · obtain ⟨C, ⟨hC, hvC⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
        rw [DecisionTreeOn.candidateSet_child hU r hr children hC hvC]
        exact (ih C hC).trans (subset_of_mem_componentsAfterDelete hC)
    · rw [DecisionTreeOn.candidateSet_of_notMem _ hvU]
      exact Finset.empty_subset U

/-- Every vertex `v ∈ U` belongs to its own candidate set `D.candidateSet v`. -/
theorem DecisionTreeOn.self_mem_candidateSet {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {v : V} (hv : v ∈ U) : v ∈ D.candidateSet v := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hvr : v = r
    · subst hvr
      rw [DecisionTreeOn.candidateSet_root]
      exact hr
    · obtain ⟨C, ⟨hC, hvC⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := G) hv (Finset.notMem_singleton.mpr hvr)
      rw [DecisionTreeOn.candidateSet_child hU r hr children hC hvC]
      exact ih C hC hvC

/-- Every candidate set `D.candidateSet v` for `v ∈ U` is a connected subset of `G`. -/
theorem DecisionTreeOn.isConnectedSubset_candidateSet {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {v : V} (hv : v ∈ U) :
    IsConnectedSubset G (D.candidateSet v) := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hvr : v = r
    · subst hvr
      rw [DecisionTreeOn.candidateSet_root]
      exact hU
    · obtain ⟨C, ⟨hC, hvC⟩, _⟩ :=
        existsUnique_mem_componentsAfterDelete (G := G) hv (Finset.notMem_singleton.mpr hvr)
      rw [DecisionTreeOn.candidateSet_child hU r hr children hC hvC]
      exact ih C hC hvC

/-- Key duality: `v` is queried while searching for `x` iff `x` belongs to `v`'s candidate set. -/
theorem DecisionTreeOn.mem_querySeq_iff_mem_candidateSet {G : SimpleGraph V} {U : Finset V}
    (D : DecisionTreeOn G U) {x v : V} : v ∈ D.querySeq x ↔ x ∈ D.candidateSet v := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hxU : x ∈ U
    · by_cases hvr : v = r
      · rcases hvr with rfl
        rw [DecisionTreeOn.candidateSet_root]
        constructor
        · intro _
          exact hxU
        · intro _
          by_cases hxr : x = v
          · rcases hxr with rfl
            rw [DecisionTreeOn.querySeq_root]
            simp
          · obtain ⟨C, ⟨hC, hxC⟩, _⟩ :=
              existsUnique_mem_componentsAfterDelete (G := G) hxU (Finset.notMem_singleton.mpr hxr)
            rw [DecisionTreeOn.querySeq_child hU v hr children hC hxC]
            simp
      · by_cases hvU : v ∈ U
        · obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ :=
            existsUnique_mem_componentsAfterDelete (G := G) hvU (Finset.notMem_singleton.mpr hvr)
          rw [DecisionTreeOn.candidateSet_child hU r hr children hCv hvCv]
          by_cases hxr : x = r
          · rcases hxr with rfl
            rw [DecisionTreeOn.querySeq_root]
            simp only [List.mem_singleton, hvr, false_iff]
            intro hrMem
            have hrCv := (children Cv hCv).candidateSet_subset v hrMem
            exact (mem_and_notMem_of_mem_componentsAfterDelete hCv hrCv).2
              (Finset.mem_singleton_self x)
          · obtain ⟨Cx, ⟨hCx, hxCx⟩, _⟩ :=
              existsUnique_mem_componentsAfterDelete (G := G) hxU (Finset.notMem_singleton.mpr hxr)
            rw [DecisionTreeOn.querySeq_child hU r hr children hCx hxCx, List.mem_cons]
            simp only [hvr, false_or]
            by_cases hEq : Cx = Cv
            · subst hEq
              exact ih Cx hCx
            · constructor
              · intro hvIn
                have hvCx := (children Cx hCx).mem_of_mem_querySeq hvIn
                have hdisj := pairwiseDisjoint_componentsAfterDelete G U {r} hCx hCv hEq
                exact absurd hvCv (Finset.disjoint_left.mp hdisj hvCx)
              · intro hxIn
                have hxCv := (children Cv hCv).candidateSet_subset v hxIn
                have hdisj := pairwiseDisjoint_componentsAfterDelete G U {r} hCx hCv hEq
                exact absurd hxCv (Finset.disjoint_left.mp hdisj hxCx)
        · rw [DecisionTreeOn.candidateSet_of_notMem _ hvU]
          simp only [Finset.notMem_empty, iff_false]
          intro hvIn
          exact hvU ((DecisionTreeOn.node hU r hr children).mem_of_mem_querySeq hvIn)
    · rw [DecisionTreeOn.querySeq_of_notMem _ hxU]
      simp only [List.not_mem_nil, false_iff]
      intro hxIn
      exact hxU ((DecisionTreeOn.node hU r hr children).candidateSet_subset v hxIn)

/-- Weighted average-case search cost `c_U(D) = ∑ x ∈ U, w(x) · ∑ q ∈ Q(D, x), c(q)` on a
connected subset `U` (`main.tex:115, 288`). -/
noncomputable def DecisionTreeOn.costOn {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : DecisionTreeOn G U) : ℕ :=
  ∑ x ∈ U, w x * ((D.querySeq x).map c).sum

/-- Sum expression for `DecisionTreeOn.costOn`. -/
theorem DecisionTreeOn.costOn_eq_sum {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : DecisionTreeOn G U) :
    D.costOn c w = ∑ x ∈ U, w x * ((D.querySeq x).map c).sum := by
  rfl

/-- Weighted average-case search cost `c_G(D)` of a decision tree for `G`. -/
noncomputable abbrev cost [Fintype V] (G : SimpleGraph V) (c w : V → ℕ) (D : DecisionTree G) : ℕ :=
  D.costOn c w

/-- Whole-graph cost `cost` equals `DecisionTreeOn.costOn`. -/
theorem cost_eq_costOn [Fintype V] (G : SimpleGraph V) (c w : V → ℕ) (D : DecisionTree G) :
    cost G c w D = D.costOn c w := by
  rfl

/-- Existence of a decision tree on any connected subset `U` (by recursion on `|U|`). -/
noncomputable def arbitraryDecisionTreeOn (G : SimpleGraph V) (U : Finset V)
    (hU : IsConnectedSubset G U) : DecisionTreeOn G U :=
  let r := hU.nonempty.choose
  have hr : r ∈ U := hU.nonempty.choose_spec
  DecisionTreeOn.node hU r hr fun C hC =>
    have _hlt : C.card < U.card := card_lt_of_mem_componentsAfterDelete_singleton hr hC
    arbitraryDecisionTreeOn G C (isConnectedSubset_of_mem_componentsAfterDelete hC)
termination_by U.card

/-- Every connected graph admits at least one full decision tree. -/
theorem exists_decisionTree [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    Nonempty (DecisionTree G) :=
  ⟨arbitraryDecisionTreeOn G Finset.univ (isConnectedSubset_univ hG)⟩

/-- Optimal weighted average-case cost `OPT(G)` (`main.tex:292`). -/
noncomputable def optCost [Fintype V] (G : SimpleGraph V) (c w : V → ℕ) : ℕ :=
  sInf {k : ℕ | ∃ D : DecisionTree G, cost G c w D = k}

/-- Every decision tree has cost at least `optCost G c w`. -/
theorem optCost_le [Fintype V] {G : SimpleGraph V} (c w : V → ℕ) (D : DecisionTree G) :
    optCost G c w ≤ cost G c w D :=
  Nat.sInf_le ⟨D, rfl⟩

/-- On a connected graph, an optimal decision tree achieving `optCost G c w` exists. -/
theorem exists_optDecisionTree [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (c w : V → ℕ) :
    ∃ D : DecisionTree G, cost G c w D = optCost G c w := by
  obtain ⟨D₀⟩ := exists_decisionTree hG
  exact Nat.sInf_mem (s := {k : ℕ | ∃ D : DecisionTree G, cost G c w D = k})
    ⟨cost G c w D₀, D₀, rfl⟩

/-- A partial decision tree on a connected subset `U ⊆ V` (`main.tex:293-296`): either stops
without querying `U` (leaving `U` as an unexpanded leaf component), or queries a root `r ∈ U`
and assigns a partial decision tree to each component of `G[U \ {r}]`. -/
inductive PartialDecisionTree (G : SimpleGraph V) : Finset V → Type _
  | stop {U : Finset V} (hU : IsConnectedSubset G U) : PartialDecisionTree G U
  | node {U : Finset V} (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
      (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) :
      PartialDecisionTree G U

/-- The set of vertices queried in a partial decision tree. -/
noncomputable def PartialDecisionTree.queriedSet {G : SimpleGraph V} :
    {U : Finset V} → PartialDecisionTree G U → Finset V
  | _, .stop _ => ∅
  | U, .node _ r _ children => by
    classical
    exact insert r ((componentsAfterDelete G U {r}).attach.biUnion
      fun C => queriedSet (children C.1 C.2))

/-- The set of unexpanded `.stop` component leaves of a partial decision tree. -/
noncomputable def PartialDecisionTree.stopLeaves {G : SimpleGraph V} :
    {U : Finset V} → PartialDecisionTree G U → Finset (Finset V)
  | U, .stop _ => {U}
  | U, .node _ r _ children => by
    classical
    exact (componentsAfterDelete G U {r}).attach.biUnion fun C => stopLeaves (children C.1 C.2)

/-- The weighted contribution of all queries performed in a partial decision tree. -/
noncomputable def PartialDecisionTree.partialCostOn {G : SimpleGraph V} (c w : V → ℕ) :
    {U : Finset V} → PartialDecisionTree G U → ℕ
  | _, .stop _ => 0
  | U, .node _ r _ children =>
    setWeight w U * c r +
      ∑ C ∈ (componentsAfterDelete G U {r}).attach, partialCostOn c w (children C.1 C.2)

/-- Every queried vertex of a partial decision tree on `U` lies in `U`. -/
theorem PartialDecisionTree.queriedSet_subset {G : SimpleGraph V} {U : Finset V}
    (D : PartialDecisionTree G U) : D.queriedSet ⊆ U := by
  induction D with
  | stop _ => exact Finset.empty_subset _
  | @node U hU r hr children ih =>
    classical
    intro v hv
    simp only [PartialDecisionTree.queriedSet] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hr
    · obtain ⟨⟨C, hC⟩, _, hvC⟩ := Finset.mem_biUnion.mp hv'
      exact subset_of_mem_componentsAfterDelete hC (ih C hC hvC)

/-- Every unexpanded `.stop` leaf of a partial decision tree on `U` is a connected subset of `U`. -/
theorem PartialDecisionTree.isConnectedSubset_of_mem_stopLeaves {G : SimpleGraph V}
    {U H : Finset V} (D : PartialDecisionTree G U) (hH : H ∈ D.stopLeaves) :
    IsConnectedSubset G H := by
  induction D with
  | stop hU =>
    simp only [PartialDecisionTree.stopLeaves, Finset.mem_singleton] at hH
    exact hH ▸ hU
  | @node U hU r hr children ih =>
    classical
    simp only [PartialDecisionTree.stopLeaves] at hH
    obtain ⟨⟨C, hC⟩, _, hHC⟩ := Finset.mem_biUnion.mp hH
    exact ih C hC hHC

/-- Every unexpanded `.stop` leaf of a partial decision tree on `U` is a subset of `U`. -/
theorem PartialDecisionTree.subset_of_mem_stopLeaves {G : SimpleGraph V} {U H : Finset V}
    (D : PartialDecisionTree G U) (hH : H ∈ D.stopLeaves) : H ⊆ U := by
  induction D with
  | stop _ =>
    simp only [PartialDecisionTree.stopLeaves, Finset.mem_singleton] at hH
    exact hH ▸ Finset.Subset.refl _
  | @node U hU r hr children ih =>
    classical
    simp only [PartialDecisionTree.stopLeaves] at hH
    obtain ⟨⟨C, hC⟩, _, hHC⟩ := Finset.mem_biUnion.mp hH
    exact (ih C hC hHC).trans (subset_of_mem_componentsAfterDelete hC)

/-- The partial cost of `D` on `U` is at most `w(U) * c(queriedSet D)`. -/
theorem PartialDecisionTree.partialCostOn_le {G : SimpleGraph V} {U : Finset V}
    (c w : V → ℕ) (D : PartialDecisionTree G U) :
    D.partialCostOn c w ≤ setWeight w U * setCost c D.queriedSet := by
  induction D with
  | stop _ => simp [PartialDecisionTree.partialCostOn, PartialDecisionTree.queriedSet]
  | @node U hU r hr children ih =>
    classical
    simp only [PartialDecisionTree.partialCostOn, PartialDecisionTree.queriedSet]
    have hdisj_children : ((componentsAfterDelete G U {r}).attach :
        Set {C // C ∈ componentsAfterDelete G U {r}}).PairwiseDisjoint
        (fun C => (children C.1 C.2).queriedSet) := by
      intro C₁ _ C₂ _ hne
      have hne' : C₁.1 ≠ C₂.1 := fun h => hne (Subtype.ext h)
      exact Disjoint.mono (children C₁.1 C₁.2).queriedSet_subset
        (children C₂.1 C₂.2).queriedSet_subset
        (pairwiseDisjoint_componentsAfterDelete G U {r} C₁.2 C₂.2 hne')
    have hr_notMem : r ∉ (componentsAfterDelete G U {r}).attach.biUnion
        (fun C => (children C.1 C.2).queriedSet) := by
      intro hmem
      obtain ⟨⟨C, hC⟩, _, hrC⟩ := Finset.mem_biUnion.mp hmem
      have hrInC := (children C hC).queriedSet_subset hrC
      exact (mem_and_notMem_of_mem_componentsAfterDelete hC hrInC).2 (Finset.mem_singleton_self r)
    have hcost_eq : setCost c (insert r ((componentsAfterDelete G U {r}).attach.biUnion
        fun C => (children C.1 C.2).queriedSet)) =
        c r + ∑ C ∈ (componentsAfterDelete G U {r}).attach,
          setCost c (children C.1 C.2).queriedSet := by
      rw [setCost_eq_sum, Finset.sum_insert hr_notMem, Finset.sum_biUnion hdisj_children]
      simp only [setCost_eq_sum]
    rw [hcost_eq, mul_add, Finset.mul_sum]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro C _
    exact (ih C.1 C.2).trans (Nat.mul_le_mul_right _
      (setWeight_mono w (subset_of_mem_componentsAfterDelete C.2)))

/-- Build a partial decision tree on a connected subset `U` whose queried vertices are precisely
`S` (for `S ⊆ U`) and whose unexpanded `.stop` leaves are `componentsAfterDelete G U S`. -/
noncomputable def buildPartialOnSeparator (G : SimpleGraph V) (U : Finset V)
    (hU : IsConnectedSubset G U) (S : Finset V) (hSU : S ⊆ U) : PartialDecisionTree G U := by
  classical
  exact if hS : S.Nonempty then
    let r := hS.choose
    have hrS : r ∈ S := hS.choose_spec
    have hrU : r ∈ U := hSU hrS
    PartialDecisionTree.node hU r hrU fun C hC =>
      have _hlt : C.card < U.card := card_lt_of_mem_componentsAfterDelete_singleton hrU hC
      buildPartialOnSeparator G C (isConnectedSubset_of_mem_componentsAfterDelete hC)
        (S ∩ C) Finset.inter_subset_right
  else PartialDecisionTree.stop hU
termination_by U.card

/-- The queried set of `buildPartialOnSeparator G U hU S hSU` is exactly `S`. -/
theorem queriedSet_buildPartialOnSeparator (G : SimpleGraph V) (U : Finset V)
    (hU : IsConnectedSubset G U) (S : Finset V) (hSU : S ⊆ U) :
    (buildPartialOnSeparator G U hU S hSU).queriedSet = S := by
  induction hN : U.card using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    classical
    rw [buildPartialOnSeparator]
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, PartialDecisionTree.queriedSet]
      let r := hS.choose
      have hrS : r ∈ S := hS.choose_spec
      have hrU : r ∈ U := hSU hrS
      ext v
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro (rfl | ⟨C, hC, hv⟩)
        · exact hrS
        · have hlt : C.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_singleton hrU hC
          rw [ih C.card hlt C (isConnectedSubset_of_mem_componentsAfterDelete hC)
            (S ∩ C) Finset.inter_subset_right rfl] at hv
          exact (Finset.mem_inter.mp hv).1
      · intro hvS
        by_cases hvr : v = r
        · exact Or.inl hvr
        · right
          obtain ⟨C, ⟨hC, hvC⟩, _⟩ :=
            existsUnique_mem_componentsAfterDelete (G := G) (hSU hvS)
              (Finset.notMem_singleton.mpr hvr)
          refine ⟨C, hC, ?_⟩
          have hlt : C.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_singleton hrU hC
          rw [ih C.card hlt C (isConnectedSubset_of_mem_componentsAfterDelete hC)
            (S ∩ C) Finset.inter_subset_right rfl]
          exact Finset.mem_inter.mpr ⟨hvS, hvC⟩
    · simp only [hS, ↓reduceDIte, PartialDecisionTree.queriedSet]
      exact (Finset.not_nonempty_iff_eq_empty.mp hS).symm

/-- The unexpanded `.stop` leaves of `buildPartialOnSeparator G U hU S hSU` are precisely
`componentsAfterDelete G U S`. -/
theorem stopLeaves_buildPartialOnSeparator (G : SimpleGraph V) (U : Finset V)
    (hU : IsConnectedSubset G U) (S : Finset V) (hSU : S ⊆ U) :
    (buildPartialOnSeparator G U hU S hSU).stopLeaves = componentsAfterDelete G U S := by
  induction hN : U.card using Nat.strong_induction_on generalizing U S with
  | ind n ih =>
    classical
    rw [buildPartialOnSeparator]
    by_cases hS : S.Nonempty
    · simp only [hS, ↓reduceDIte, PartialDecisionTree.stopLeaves]
      let r := hS.choose
      have hrS : r ∈ S := hS.choose_spec
      have hrU : r ∈ U := hSU hrS
      ext H
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨C, hC, hHC⟩
        have hlt : C.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_singleton hrU hC
        rw [ih C.card hlt C (isConnectedSubset_of_mem_componentsAfterDelete hC)
          (S ∩ C) Finset.inter_subset_right rfl] at hHC
        have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hHC
        have hHU : H ⊆ U :=
          (subset_of_mem_componentsAfterDelete hHC).trans (subset_of_mem_componentsAfterDelete hC)
        have hHdisj : Disjoint H S := by
          rw [Finset.disjoint_left]
          intro v hv hvS
          obtain ⟨hvC, hvNotSC⟩ := mem_and_notMem_of_mem_componentsAfterDelete hHC hv
          exact hvNotSC (Finset.mem_inter.mpr ⟨hvS, hvC⟩)
        apply mem_componentsAfterDelete_of_closed hHconn hHU hHdisj
        intro u hu v hvU hvNotS hadj
        have hvNotR : v ∉ ({r} : Finset V) :=
          fun h => hvNotS (Finset.mem_singleton.mp h ▸ hrS)
        have huC : u ∈ C := subset_of_mem_componentsAfterDelete hHC hu
        have hvC : v ∈ C := by
          obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvU hvNotR
          by_cases hEq : C = Cv
          · rwa [hEq]
          · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hC hCv hEq huC hvCv)
        have hvNotSC : v ∉ S ∩ C := fun h => hvNotS (Finset.mem_inter.mp h).1
        obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvC hvNotSC
        by_cases hEq : H = Hv
        · rwa [hEq]
        · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hHC hHv hEq hu hvHv)
      · intro hH
        have hHconn := isConnectedSubset_of_mem_componentsAfterDelete hH
        have hHU : H ⊆ U := subset_of_mem_componentsAfterDelete hH
        have hHdisjR : Disjoint H {r} := by
          rw [Finset.disjoint_singleton_right]
          exact fun hrH => (mem_and_notMem_of_mem_componentsAfterDelete hH hrH).2 hrS
        obtain ⟨C, ⟨hC, hHC⟩, _⟩ := existsUnique_superset_componentsAfterDelete hHconn hHU hHdisjR
        refine ⟨C, hC, ?_⟩
        have hlt : C.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_singleton hrU hC
        rw [ih C.card hlt C (isConnectedSubset_of_mem_componentsAfterDelete hC)
          (S ∩ C) Finset.inter_subset_right rfl]
        have hHdisjSC : Disjoint H (S ∩ C) :=
          Finset.disjoint_of_subset_right Finset.inter_subset_left
            (disjoint_of_mem_componentsAfterDelete hH)
        apply mem_componentsAfterDelete_of_closed hHconn hHC hHdisjSC
        intro u hu v hvC hvNotSC hadj
        have hvU : v ∈ U := subset_of_mem_componentsAfterDelete hC hvC
        have hvNotS : v ∉ S := fun hvS => hvNotSC (Finset.mem_inter.mpr ⟨hvS, hvC⟩)
        obtain ⟨Hv, ⟨hHv, hvHv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G) hvU hvNotS
        by_cases hEq : H = Hv
        · rwa [hEq]
        · exact absurd hadj (not_adj_of_mem_componentsAfterDelete_ne hH hHv hEq hu hvHv)
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      rw [dite_eq_right_of_eq_false (eq_false hS), hSempty]
      exact (componentsAfterDelete_empty_of_connected hU).symm

/-- Grafting full decision trees onto every unexpanded `.stop` leaf of a partial decision tree
produces a full decision tree on `U`. -/
noncomputable def PartialDecisionTree.graft {G : SimpleGraph V} :
    {U : Finset V} → (D : PartialDecisionTree G U) →
      (∀ H ∈ D.stopLeaves, DecisionTreeOn G H) → DecisionTreeOn G U
  | U, .stop _, f => f U (Finset.mem_singleton_self U)
  | U, .node hU r hr children, f =>
    DecisionTreeOn.node hU r hr fun C hC =>
      graft (children C hC) fun H hH => by
        classical
        exact f H (by
          simp only [PartialDecisionTree.stopLeaves]
          exact Finset.mem_biUnion.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, hH⟩)

@[simp]
theorem PartialDecisionTree.queriedSet_stop {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) : (PartialDecisionTree.stop hU).queriedSet = ∅ := by
  rfl

/-- Membership in the queried set of a `.node` partial decision tree. -/
theorem PartialDecisionTree.mem_queriedSet_node_iff {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) {v : V} :
    v ∈ (PartialDecisionTree.node hU r hr children).queriedSet ↔
      v = r ∨ ∃ (C : Finset V) (hC : C ∈ componentsAfterDelete G U {r}),
        v ∈ (children C hC).queriedSet := by
  classical
  simp [PartialDecisionTree.queriedSet]

/-- The root of a `.node` partial decision tree belongs to its queried set. -/
theorem PartialDecisionTree.root_mem_queriedSet {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) :
    r ∈ (PartialDecisionTree.node hU r hr children).queriedSet :=
  (PartialDecisionTree.mem_queriedSet_node_iff hU r hr children).mpr (Or.inl rfl)

@[simp]
theorem PartialDecisionTree.stopLeaves_stop {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) : (PartialDecisionTree.stop hU).stopLeaves = {U} := by
  rfl

/-- Membership in `stopLeaves` of a `.node` partial decision tree. -/
theorem PartialDecisionTree.mem_stopLeaves_node_iff {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) {H : Finset V} :
    H ∈ (PartialDecisionTree.node hU r hr children).stopLeaves ↔
      ∃ (C : Finset V) (hC : C ∈ componentsAfterDelete G U {r}),
        H ∈ (children C hC).stopLeaves := by
  classical
  simp [PartialDecisionTree.stopLeaves]

/-- Exact `biUnion` expression for `stopLeaves` of a `.node` partial decision tree. -/
theorem PartialDecisionTree.stopLeaves_node_eq_biUnion [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) :
    (PartialDecisionTree.node hU r hr children).stopLeaves =
      (componentsAfterDelete G U {r}).attach.biUnion
        fun C => (children C.1 C.2).stopLeaves := by
  ext H
  rw [PartialDecisionTree.mem_stopLeaves_node_iff]
  simp

@[simp]
theorem PartialDecisionTree.partialCostOn_stop {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (c w : V → ℕ) :
    (PartialDecisionTree.stop hU).partialCostOn c w = 0 := by
  rfl

@[simp]
theorem PartialDecisionTree.partialCostOn_node {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C) (c w : V → ℕ) :
    (PartialDecisionTree.node hU r hr children).partialCostOn c w =
      setWeight w U * c r +
        ∑ C ∈ (componentsAfterDelete G U {r}).attach,
          (children C.1 C.2).partialCostOn c w := by
  rfl

@[simp]
theorem PartialDecisionTree.graft_stop {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U)
    (f : ∀ H ∈ (PartialDecisionTree.stop hU).stopLeaves, DecisionTreeOn G H) :
    (PartialDecisionTree.stop hU).graft f =
      f U (by rw [PartialDecisionTree.stopLeaves_stop]; exact Finset.mem_singleton_self U) := by
  rfl

/-- Equation lemma for grafting at a `.node` partial decision tree. -/
theorem PartialDecisionTree.graft_node {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, PartialDecisionTree G C)
    (f : ∀ H ∈ (PartialDecisionTree.node hU r hr children).stopLeaves, DecisionTreeOn G H) :
    (PartialDecisionTree.node hU r hr children).graft f =
      DecisionTreeOn.node hU r hr fun C hC =>
        (children C hC).graft fun H hH =>
          f H ((PartialDecisionTree.mem_stopLeaves_node_iff hU r hr children).mpr ⟨C, hC, hH⟩) := by
  rfl

/-- At a `.node`, the candidate set of the root query `r` is the entire subset `U`. -/
theorem DecisionTreeOn.candidateSet_node_root {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C) :
    (DecisionTreeOn.node hU r hr children).candidateSet r = U := by
  classical
  simp [DecisionTreeOn.candidateSet, hr]

/-- At a `.node`, for any vertex `x` inside a child component `C ∈ G[U \ {r}]`, its candidate set
in the parent equals its candidate set in `children C hC`. -/
theorem DecisionTreeOn.candidateSet_node_of_mem {G : SimpleGraph V} {U : Finset V}
    (hU : IsConnectedSubset G U) (r : V) (hr : r ∈ U)
    (children : ∀ C ∈ componentsAfterDelete G U {r}, DecisionTreeOn G C)
    {C : Finset V} (hC : C ∈ componentsAfterDelete G U {r}) {x : V} (hx : x ∈ C) :
    (DecisionTreeOn.node hU r hr children).candidateSet x = (children C hC).candidateSet x := by
  classical
  obtain ⟨hxU, hxNotR⟩ := mem_and_notMem_of_mem_componentsAfterDelete hC hx
  have hneR : x ≠ r := Finset.notMem_singleton.mp hxNotR
  simp only [DecisionTreeOn.candidateSet, hxU, ↓reduceDIte, hneR]
  have hEx := existsUnique_mem_componentsAfterDelete (G := G) hxU hxNotR
  have hEq : hEx.choose = C := hEx.unique hEx.choose_spec.1 ⟨hC, hx⟩
  cases hEq
  rfl

end DecisionTrees

section IsoTransport

variable {V₁ V₂ : Type*}

/-- Transporting `IsConnectedSubset` across a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem IsConnectedSubset.mapIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {U : Finset V₁} (hU : IsConnectedSubset G₁ U) :
    IsConnectedSubset G₂ (U.map e.toEquiv.toEmbedding) := by
  rw [isConnectedSubset_iff]
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  have hu₀' : e u₀ ∈ U.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hu₀
  refine ⟨⟨e u₀, hu₀'⟩, { preconnected := fun x y => ?_, nonempty := ⟨⟨e u₀, hu₀'⟩⟩ }⟩
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨p⟩ := hU.connected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G₁.induce (U : Set V₁) →g
      G₂.induce ((U.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) :=
    ⟨fun z => ⟨e z.1, Finset.mem_map_of_mem _ z.2⟩, fun h => e.map_rel_iff.mpr h⟩
  exact ⟨p.map f⟩

/-- Transporting `componentsAfterDelete` across a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem componentsAfterDelete_mapIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (U S : Finset V₁) :
    componentsAfterDelete G₂ (U.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding) =
      (componentsAfterDelete G₁ U S).map
        ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩ := by
  classical
  ext C₂
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hC₂
    let C₁ : Finset V₁ := C₂.map e.symm.toEquiv.toEmbedding
    have hC₁map : C₁.map e.toEquiv.toEmbedding = C₂ := by
      ext y
      simp only [C₁, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
    have hC₁mem : C₁ ∈ componentsAfterDelete G₁ U S := by
      have hConn₁ : IsConnectedSubset G₁ C₁ :=
        (isConnectedSubset_of_mem_componentsAfterDelete hC₂).mapIso e.symm
      have hSub₁ : C₁ ⊆ U := by
        intro x hx
        obtain ⟨y, hyC₂, rfl⟩ := Finset.mem_map.mp hx
        have hyU := subset_of_mem_componentsAfterDelete hC₂ hyC₂
        obtain ⟨x', hx'U, hx'Eq⟩ := Finset.mem_map.mp hyU
        have hEq : e.symm y = x' := by
          dsimp [Equiv.toEmbedding] at hx'Eq
          rw [← hx'Eq]
          exact e.symm_apply_apply x'
        exact hEq ▸ hx'U
      have hDisj₁ : Disjoint C₁ S := by
        rw [Finset.disjoint_left]
        intro x hxC₁ hxS
        obtain ⟨y, hyC₂, rfl⟩ := Finset.mem_map.mp hxC₁
        have hyS : y ∈ S.map e.toEquiv.toEmbedding :=
          Finset.mem_map.mpr ⟨e.symm y, hxS, e.apply_symm_apply y⟩
        exact Finset.disjoint_left.mp (disjoint_of_mem_componentsAfterDelete hC₂) hyC₂ hyS
      apply mem_componentsAfterDelete_of_closed hConn₁ hSub₁ hDisj₁
      intro u hu v hvU hvNotS hadj
      have huC₂ : e u ∈ C₂ := by
        rw [← hC₁map]
        exact Finset.mem_map_of_mem _ hu
      have hvU₂ : e v ∈ U.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hvU
      have hvNotS₂ : e v ∉ S.map e.toEquiv.toEmbedding := by
        intro h
        obtain ⟨v', hv'S, hv'Eq⟩ := Finset.mem_map.mp h
        exact hvNotS (e.injective hv'Eq ▸ hv'S)
      have hadj₂ : G₂.Adj (e u) (e v) := e.map_rel_iff.mpr hadj
      obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G₂) hvU₂ hvNotS₂
      have hEqC : C₂ = Cv := by
        by_contra hne
        exact not_adj_of_mem_componentsAfterDelete_ne hC₂ hCv hne huC₂ hvCv hadj₂
      have hvC₂ : e v ∈ C₂ := hEqC ▸ hvCv
      refine Finset.mem_map.mpr ⟨e v, hvC₂, e.symm_apply_apply v⟩
    exact ⟨C₁, hC₁mem, hC₁map⟩
  · rintro ⟨C₁, hC₁, rfl⟩
    have hConn₂ := (isConnectedSubset_of_mem_componentsAfterDelete hC₁).mapIso e
    have hSub₂ : C₁.map e.toEquiv.toEmbedding ⊆ U.map e.toEquiv.toEmbedding :=
      Finset.map_subset_map.mpr (subset_of_mem_componentsAfterDelete hC₁)
    have hDisj₂ : Disjoint (C₁.map e.toEquiv.toEmbedding) (S.map e.toEquiv.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp hy₁
      obtain ⟨x₂, hx₂, hEq⟩ := Finset.mem_map.mp hy₂
      exact Finset.disjoint_left.mp (disjoint_of_mem_componentsAfterDelete hC₁) hx₁
        (e.injective hEq ▸ hx₂)
    apply mem_componentsAfterDelete_of_closed hConn₂ hSub₂ hDisj₂
    intro u₂ hu₂ v₂ hv₂U hv₂NotS hadj₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hu₂
    obtain ⟨v₁, hv₁U, rfl⟩ := Finset.mem_map.mp hv₂U
    have hv₁NotS : v₁ ∉ S := fun h => hv₂NotS (Finset.mem_map_of_mem _ h)
    have hadj₁ : G₁.Adj u₁ v₁ := e.map_rel_iff.mp hadj₂
    obtain ⟨Cv, ⟨hCv, hvCv⟩, _⟩ := existsUnique_mem_componentsAfterDelete (G := G₁) hv₁U hv₁NotS
    have hEqC : C₁ = Cv := by
      by_contra hne
      exact not_adj_of_mem_componentsAfterDelete_ne hC₁ hCv hne hu₁ hvCv hadj₁
    exact Finset.mem_map_of_mem _ (hEqC ▸ hvCv)

/-- Helper casting `DecisionTreeOn G U₁` along `U₁ = U₂`. -/
def DecisionTreeOn.cast {G : SimpleGraph V₁} {U₁ U₂ : Finset V₁} (h : U₁ = U₂)
    (D : DecisionTreeOn G U₁) : DecisionTreeOn G U₂ :=
  h ▸ D

/-- Casting preserves `costOn`. -/
theorem DecisionTreeOn.costOn_cast {G : SimpleGraph V₁} (c w : V₁ → ℕ) {U₁ U₂ : Finset V₁}
    (h : U₁ = U₂) (D : DecisionTreeOn G U₁) :
    (D.cast h).costOn c w = D.costOn c w := by
  subst h
  rfl

/-- Transport a `DecisionTreeOn` along a graph isomorphism `e : G₁ ≃g G₂`, preserving cost. -/
noncomputable def DecisionTreeOn.mapIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : {U : Finset V₁} → DecisionTreeOn G₁ U →
      DecisionTreeOn G₂ (U.map e.toEquiv.toEmbedding)
  | U, .node hU r hr children =>
    DecisionTreeOn.node (hU.mapIso e) (e r) (Finset.mem_map_of_mem _ hr) fun C₂ hC₂ => by
      have hEx : ∃ C₁ ∈ componentsAfterDelete G₁ U {r}, C₁.map e.toEquiv.toEmbedding = C₂ := by
        have h := componentsAfterDelete_mapIso e U {r}
        simp only [Finset.map_singleton, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at h
        rw [h, Finset.mem_map] at hC₂
        exact hC₂
      exact (children hEx.choose hEx.choose_spec.1).mapIso e |>.cast hEx.choose_spec.2

/-- Query sequence under `DecisionTreeOn.cast`. -/
theorem DecisionTreeOn.querySeq_cast {G : SimpleGraph V₁} {U₁ U₂ : Finset V₁}
    (h : U₁ = U₂) (D : DecisionTreeOn G U₁) (x : V₁) :
    (D.cast h).querySeq x = D.querySeq x := by
  subst h
  rfl

/-- Candidate set under `DecisionTreeOn.cast`. -/
theorem DecisionTreeOn.candidateSet_cast {G : SimpleGraph V₁} {U₁ U₂ : Finset V₁}
    (h : U₁ = U₂) (D : DecisionTreeOn G U₁) (x : V₁) :
    (D.cast h).candidateSet x = D.candidateSet x := by
  subst h
  rfl

/-- Transporting a `DecisionTreeOn` along a graph isomorphism maps every query sequence by `e`. -/
theorem DecisionTreeOn.querySeq_mapIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {U : Finset V₁} (D : DecisionTreeOn G₁ U) (x : V₁) :
    (D.mapIso e).querySeq (e x) = (D.querySeq x).map e := by
  induction D with
  | @node U hU r hr children ih =>
    by_cases hxU : x ∈ U
    · by_cases hxr : x = r
      · subst hxr
        rw [DecisionTreeOn.mapIso, DecisionTreeOn.querySeq_root, DecisionTreeOn.querySeq_root]
        rfl
      · obtain ⟨C, ⟨hC, hxC⟩, _⟩ :=
          existsUnique_mem_componentsAfterDelete (G := G₁) hxU (Finset.notMem_singleton.mpr hxr)
        have hC₂ : C.map e.toEquiv.toEmbedding ∈
            componentsAfterDelete G₂ (U.map e.toEquiv.toEmbedding) {e r} := by
          have hmap := componentsAfterDelete_mapIso e U {r}
          simp only [Finset.map_singleton, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hmap
          rw [hmap]
          exact Finset.mem_map_of_mem _ hC
        have hxC₂ : e x ∈ C.map e.toEquiv.toEmbedding := Finset.mem_map_of_mem _ hxC
        rw [DecisionTreeOn.mapIso, DecisionTreeOn.querySeq_child _ _ _ _ hC₂ hxC₂,
          DecisionTreeOn.querySeq_child hU r hr children hC hxC, List.map_cons]
        congr 1
        rw [DecisionTreeOn.querySeq_cast]
        have hEqC : ∀ (C' : Finset V₁) (hC' : C' ∈ componentsAfterDelete G₁ U {r}),
            C'.map e.toEquiv.toEmbedding = C.map e.toEquiv.toEmbedding →
            ((children C' hC').mapIso e).querySeq (e x) = ((children C hC).querySeq x).map e := by
          intro C' hC' hEq
          have hEq' : C' = C := Finset.map_injective _ hEq
          subst hEq'
          exact ih C' hC'
        have hEx : ∃ C₁ ∈ componentsAfterDelete G₁ U {r},
            C₁.map e.toEquiv.toEmbedding = C.map e.toEquiv.toEmbedding := ⟨C, hC, rfl⟩
        exact hEqC hEx.choose hEx.choose_spec.1 hEx.choose_spec.2
    · have hexNot : e x ∉ U.map e.toEquiv.toEmbedding := by
        intro h
        obtain ⟨y, hyU, hyEq⟩ := Finset.mem_map.mp h
        exact hxU (e.injective hyEq ▸ hyU)
      rw [DecisionTreeOn.querySeq_of_notMem _ hexNot, DecisionTreeOn.querySeq_of_notMem _ hxU]
      rfl

/-- Transporting a `DecisionTreeOn` along a graph isomorphism preserves its cost. -/
theorem DecisionTreeOn.costOn_mapIso {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (c₂ w₂ : V₂ → ℕ) {U : Finset V₁} (D : DecisionTreeOn G₁ U) :
    (D.mapIso e).costOn c₂ w₂ = D.costOn (fun v => c₂ (e v)) (fun v => w₂ (e v)) := by
  rw [DecisionTreeOn.costOn, DecisionTreeOn.costOn, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, D.querySeq_mapIso e x, List.map_map]
  rfl

/-- Transport a whole-graph `DecisionTree` across a graph isomorphism, preserving cost. -/
theorem exists_decisionTree_cost_le_of_iso [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (c₂ w₂ : V₂ → ℕ) (K : ℕ) :
    (∃ D₁ : DecisionTree G₁, cost G₁ (fun v => c₂ (e v)) (fun v => w₂ (e v)) D₁ ≤ K) ↔
      (∃ D₂ : DecisionTree G₂, cost G₂ c₂ w₂ D₂ ≤ K) := by
  have hMapUniv : (Finset.univ : Finset V₁).map e.toEquiv.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  have hMapUnivSymm : (Finset.univ : Finset V₂).map e.symm.toEquiv.toEmbedding = Finset.univ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨e x, e.symm_apply_apply x⟩
  constructor
  · rintro ⟨D₁, hD₁⟩
    refine ⟨(D₁.mapIso e).cast hMapUniv, ?_⟩
    rw [cost, DecisionTreeOn.costOn_cast, DecisionTreeOn.costOn_mapIso]
    exact hD₁
  · rintro ⟨D₂, hD₂⟩
    refine ⟨(D₂.mapIso e.symm).cast hMapUnivSymm, ?_⟩
    rw [cost, DecisionTreeOn.costOn_cast, DecisionTreeOn.costOn_mapIso]
    have hCompC : (fun v : V₂ => c₂ (e (e.symm v))) = c₂ := by funext v; simp
    have hCompW : (fun v : V₂ => w₂ (e (e.symm v))) = w₂ := by funext v; simp
    rw [hCompC, hCompW]
    exact hD₂

end IsoTransport

end Papers.arxiv_2511_06564
