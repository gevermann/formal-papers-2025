module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2501_19226.Chainmails

/-!
# Typical Connectivity Lattices, Connectivity Spaces, and Serra Connections

Theory of point-set connectivity spaces, downward-growing rooted-tree posets, non-representable
chainmails, Serra connections, typical connectivity lattices, and the Galois characterization of
typical connectivity, formalizing Section 2 of *What is connectivity?* by Jean F. Du Plessis,
Zurab Janelidze, and Bernardus A. Wessels (`arXiv:2501.19226`) inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Connectivity spaces and hypergraph connectivity:** `isCs0_diff_empty`,
  `isCs1_diff_empty_iff`, `isCs2_diff_empty_iff`, `isConnectivitySpace_diff_empty_iff`,
  `isSubchainmail_of_isCs0_of_isCs1`, `isChainmail_of_isCs0_of_isCs1`,
  `IsConnectivitySpace.isSubchainmail`, `IsConnectivitySpace.isChainmail`,
  `isConnectivitySpace_simpleGraph_connected`, `isConnectivitySpace_isConnected`,
  `isConnectivitySpace_isPathConnected`, `isCs0_isEdgeChainConnected`,
  `isCs1_isEdgeChainConnected`, `exists_hypergraph_not_isCs2`.
- **Downward-growing rooted forests:**
  `forall_existsUnique_le_Ioo_eq_empty_iff_forall_le_eq`,
  `bool_ici_isChain_and_not_literal_exaG_i`,
  `forall_existsUnique_max_or_covBy_iff_forall_subsingleton_covBy`,
  `downwardRootedForest_tfae`, `forall_isMail_isChain_iff_forall_ici_isChain`,
  `forall_existsUnique_max_or_covBy_iff_forall_isMail_isChain`,
  `forall_existsUnique_max_or_covBy_iff_forall_ici_isChain`,
  `forall_ici_isChain_iff_hasse_isAcyclic_and_rootedTree`,
  `forall_isMail_isChain_iff_hasse_isAcyclic_and_rootedTree`,
  `forall_existsUnique_max_or_covBy_iff_hasse_isAcyclic_and_rootedTree`,
  `isChainmail_of_forall_ici_isChain`, `principalDownSets`, `isCs0_principalDownSets`,
  `isCs1_principalDownSets_of_forall_ici_isChain`, `isCs2_principalDownSets_iff`,
  `not_isCs2_principalDownSets_iff`, `isCs1_principalDownSets_bool`,
  `not_isCs2_principalDownSets_bool`.
- **Seven-element non-representable chainmail:**
  `isChainmail_of_forall_isAntichain_isMail_exists_isLUB`,
  `sevenElemChainmail_isLUB_e2_e3`, `sevenElemChainmail_isLUB_e2_e6`,
  `sevenElemChainmail_isLUB_e5_e6`, `sevenElemChainmail_not_exists_isLUB_e3_e4`,
  `instIsChainmailSevenElemChainmail`, `sevenElemChainmail_isEmpty_orderIso_of_isCs1`.
- **Serra connections, typical connectivity, and Galois characterization:**
  `isCl0_set_iff`, `isCl1_set_iff`, `isCl2_set_iff_isCs2Prime`, `isCl2_set_iff_isCs2`,
  `isTypicalConnectivity_set_iff`, `isSerraConnectivity_set_iff`, `isCl1_diff_bot_iff`,
  `isCl2_diff_bot_iff`, `IsCl1.isSubchainmail_diff_bot`, `IsCl1.isChainmail_diff_bot`,
  `isSerraConnection_univ`, `isSubchainmail_ne_bot`, `instIsChainmailNeBot`,
  `isCl1_iff_isCl1Prime`, `IsTypicalConnectivity.isSubchainmail`,
  `IsTypicalConnectivity.isChainmail`,
  `IsTypicalConnectivity.sSup_mem_of_isMailConnected_ne_bot`,
  `IsTypicalConnectivity.sSup_mem_of_preimage_ne_bot`,
  `IsTypicalConnectivity.existsUnique_connComponents_ge`,
  `IsTypicalConnectivity.sSup_maximal_isMailConnected_ne_bot_eq_connComponents`,
  `IsTypicalConnectivity.connComponents_subset_ne_bot`,
  `IsTypicalConnectivity.isTotallyMailDisconnectedIn_ne_bot_connComponents`,
  `IsTypicalConnectivity.isTotallyMailDisconnectedIn_connComponents`,
  `IsTypicalConnectivity.isTotallyMailDisconnected_preimage_connComponents`,
  `IsTypicalConnectivity.typicalConnAdjRight`,
  `IsTypicalConnectivity.typicalGaloisConnection`,
  `IsTypicalConnectivity.eq_connKernel_iff_exists_sSup`,
  `isTypicalConnectivity_of_galoisConnection`,
  `isTypicalConnectivity_iff_exists_galoisConnection`,
  `isSerraConnectivity_iff_isTypicalConnectivity_and_forall_eq_connKernel`,
  `isSerraConnection_iff_bot_mem_and_isSerraConnectivity_diff_bot`.

## Source correspondence

From `main.tex`, Section 2 (lines 398–517):
- Connectivity spaces (`\label{cond:CS0}`, lines 400–414): `isCs1_diff_empty_iff`,
  `isCs2_diff_empty_iff`,
  `isSubchainmail_of_isCs0_of_isCs1`, `isChainmail_of_isCs0_of_isCs1`,
  `IsConnectivitySpace.isSubchainmail`, `IsConnectivitySpace.isChainmail`,
  `isConnectivitySpace_simpleGraph_connected`, `isConnectivitySpace_isConnected`,
  `isConnectivitySpace_isPathConnected`, `isCs0_isEdgeChainConnected`,
  `isCs1_isEdgeChainConnected`, `exists_hypergraph_not_isCs2`.
- `\label{exaG}` (lines 415–425): `forall_existsUnique_le_Ioo_eq_empty_iff_forall_le_eq`,
  `bool_ici_isChain_and_not_literal_exaG_i`,
  `forall_existsUnique_max_or_covBy_iff_forall_subsingleton_covBy`,
  `downwardRootedForest_tfae`, `isChainmail_of_forall_ici_isChain`,
  `principalDownSets`, `isCs0_principalDownSets`,
  `isCs1_principalDownSets_of_forall_ici_isChain`, `not_isCs2_principalDownSets_iff`,
  `not_isCs2_principalDownSets_bool`.
- `\label{exaA}` (lines 429–450): `isChainmail_of_forall_isAntichain_isMail_exists_isLUB`,
  `sevenElemChainmail_isLUB_e2_e3`, `sevenElemChainmail_isLUB_e2_e6`,
  `sevenElemChainmail_isLUB_e5_e6`, `sevenElemChainmail_not_exists_isLUB_e3_e4`,
  `instIsChainmailSevenElemChainmail`, `sevenElemChainmail_isEmpty_orderIso_of_isCs1`.
- Serra connections and `\label{thmW}` (`\label{cond:CL0}`,
  lines 452–477): `isCl1_diff_bot_iff`, `isCl2_diff_bot_iff`,
  `IsCl1.isChainmail_diff_bot`, `isSerraConnection_univ`, `instIsChainmailNeBot`,
  `isCl1_iff_isCl1Prime`.
- Typical connectivity and `\label{lemC}` (lines 479–488):
  `IsTypicalConnectivity.sSup_mem_of_isMailConnected_ne_bot`,
  `IsTypicalConnectivity.sSup_mem_of_preimage_ne_bot`.
- `\label{lemB}`, `\label{thmJ}` (lines 490–498):
  `IsTypicalConnectivity.sSup_maximal_isMailConnected_ne_bot_eq_connComponents`,
  `IsTypicalConnectivity.connComponents_subset_ne_bot`,
  `IsTypicalConnectivity.isTotallyMailDisconnectedIn_ne_bot_connComponents`,
  `IsTypicalConnectivity.typicalConnAdjRight`,
  `IsTypicalConnectivity.typicalGaloisConnection`,
  `IsTypicalConnectivity.eq_connKernel_iff_exists_sSup`.
- `\label{thmK}` (lines 502–508): `isTypicalConnectivity_of_galoisConnection`,
  `isTypicalConnectivity_iff_exists_galoisConnection`.
- Serra connectivity bridge (lines 512–517):
  `isSerraConnectivity_iff_isTypicalConnectivity_and_forall_eq_connKernel`,
  `isSerraConnection_iff_bot_mem_and_isSerraConnectivity_diff_bot`.

## Formalization Notes

- **`arXiv:2501.19226`, `main.tex`, Example `\label{exaG}`, line 417 (statement discrepancy in
  condition `(i)`):** Condition `(i)` is written literally as "For every element `x` of `X` there
  is exactly one element `y` of `X` such that `x ≤ y` and `{z | x < z < y} = ∅`." Because `y = x`
  always satisfies `x ≤ x` and `Set.Ioo x x = ∅`, and any covering element `x ⋖ z` provides a
  second distinct witness `y = z`, literal `(i)` holds on a finite poset `X` if and only if `X` is
  an antichain (`forall_existsUnique_le_Ioo_eq_empty_iff_forall_le_eq`). On the two-element
  chain `Bool` (`false < true`), conditions `(ii)`, `(iii)`, and `(iv)` hold while literal `(i)`
  fails at `x = false` (`bool_ici_isChain_and_not_literal_exaG_i`). Replacing the weak cover
  condition `x ≤ y ∧ Set.Ioo x y = ∅` at non-maximal elements by `(IsMax x ∧ y = x) ∨ x ⋖ y` (or
  equivalently `Subsingleton {y : X // x ⋖ y}`) restores the intended four-way equivalence on all
  finite posets (`downwardRootedForest_tfae`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

/-! ### Connectivity Spaces and Combinatorial/Topological Instances -/

section ConnectivitySpaces
variable {X : Type*}

/-- Discarding `∅` from any family `C : Set (Set X)` enforces `(CS0)`. -/
theorem isCs0_diff_empty (C : Set (Set X)) : IsCs0 (C \ {∅}) := by
  simp [isCs0_iff]

/-- Condition `(CS1)` on `C \ {∅}` is equivalent to `(CS1)` on `C`. -/
@[simp, grind =] theorem isCs1_diff_empty_iff {C : Set (Set X)} :
    IsCs1 (C \ {∅}) ↔ IsCs1 C := by
  rw [isCs1_iff, isCs1_iff]
  refine ⟨fun h Z hZC hne hinter ↦ ?_, fun h Z hZC hne hinter ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hinter
    have hZ' : Z ⊆ C \ {∅} := fun S hS ↦ ⟨hZC hS, Set.nonempty_iff_ne_empty.mp ⟨x, hx S hS⟩⟩
    exact (h hZ' hne ⟨x, hx⟩).1
  · obtain ⟨S₀, hS₀⟩ := hne
    obtain ⟨x, hx⟩ := hinter
    exact ⟨h (hZC.trans Set.sdiff_subset) ⟨S₀, hS₀⟩ ⟨x, hx⟩,
      Set.nonempty_iff_ne_empty.mp ⟨x, Set.mem_sUnion.mpr ⟨S₀, hS₀, hx S₀ hS₀⟩⟩⟩

/-- Condition `(CS2)` on `C \ {∅}` is equivalent to `(CS2)` on `C`. -/
@[simp, grind =] theorem isCs2_diff_empty_iff {C : Set (Set X)} :
    IsCs2 (C \ {∅}) ↔ IsCs2 C := by
  simp [isCs2_iff, Set.singleton_ne_empty]

/-- For any `C : Set (Set X)`, `C \ {∅}` is a connectivity space iff `C` satisfies `(CS1)` and
`(CS2)`. -/
theorem isConnectivitySpace_diff_empty_iff {C : Set (Set X)} :
    IsConnectivitySpace (C \ {∅}) ↔ IsCs1 C ∧ IsCs2 C := by
  simp [isConnectivitySpace_iff]

/-- Any family `C : Set (Set X)` satisfying `(CS0)` and `(CS1)` is a subchainmail of `Set X`. -/
theorem isSubchainmail_of_isCs0_of_isCs1 {C : Set (Set X)} (h0 : IsCs0 C) (h1 : IsCs1 C) :
    IsSubchainmail C := by
  rw [isSubchainmail_iff_forall_isMail_exists]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, b, hb⟩ := isMail_iff.mp hM
  have hb_ne : (b : Set X).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h_emp ↦ isCs0_iff.mp h0 (h_emp ▸ b.2)
  obtain ⟨x, hxb⟩ := hb_ne
  let Z : Set (Set X) := (↑) '' M
  have hZC : Z ⊆ C := by rintro _ ⟨m, -, rfl⟩; exact m.2
  have hZ_ne : Z.Nonempty := ⟨m₀.1, m₀, hm₀, rfl⟩
  have hinter : (⋂₀ Z).Nonempty :=
    ⟨x, Set.mem_sInter.mpr fun _ ⟨m, hmM, hme⟩ ↦ hme ▸ hb m hmM hxb⟩
  exact ⟨⋃₀ Z, isCs1_iff.mp h1 hZC hZ_ne hinter, isLUB_sSup Z⟩

/-- Any family `C : Set (Set X)` satisfying `(CS0)` and `(CS1)` forms a chainmail under subset
inclusion. -/
theorem isChainmail_of_isCs0_of_isCs1 {C : Set (Set X)} (h0 : IsCs0 C) (h1 : IsCs1 C) :
    IsChainmail ↥C :=
  (isSubchainmail_of_isCs0_of_isCs1 h0 h1).isChainmail

/-- Every connectivity space `C : Set (Set X)` is a subchainmail of `Set X`. -/
theorem IsConnectivitySpace.isSubchainmail {C : Set (Set X)} (hC : IsConnectivitySpace C) :
    IsSubchainmail C :=
  let ⟨h0, h1, _⟩ := isConnectivitySpace_iff.mp hC
  isSubchainmail_of_isCs0_of_isCs1 h0 h1

/-- Every connectivity space `C : Set (Set X)` is a chainmail under subset inclusion. -/
theorem IsConnectivitySpace.isChainmail {C : Set (Set X)} (hC : IsConnectivitySpace C) :
    IsChainmail ↥C :=
  hC.isSubchainmail.isChainmail

/-- Vertex-induced connected subsets of a simple graph `G` form a connectivity space. -/
theorem isConnectivitySpace_simpleGraph_connected {V : Type*} (G : SimpleGraph V) :
    IsConnectivitySpace {C : Set V | (G.induce C).Connected} := by
  rw [isConnectivitySpace_iff, isCs0_iff, isCs1_iff, isCs2_iff]
  refine ⟨fun h ↦ let ⟨v⟩ := h.nonempty; v.2,
    fun _ hZ hne hinter ↦ simpleGraph_connected_induce_sUnion hne (fun _ hC ↦ hZ hC) hinter,
    fun x ↦ { preconnected := fun u w ↦ Subsingleton.elim u w ▸ SimpleGraph.Reachable.refl u
              nonempty := ⟨⟨x, Set.mem_singleton x⟩⟩ }⟩

/-- Connected subsets of a topological space `X` form a connectivity space. -/
theorem isConnectivitySpace_isConnected [TopologicalSpace X] :
    IsConnectivitySpace {C : Set X | IsConnected C} := by
  rw [isConnectivitySpace_iff, isCs0_iff, isCs1_iff, isCs2_iff]
  refine ⟨fun h ↦ Set.not_nonempty_empty h.nonempty, ?_, fun _ ↦ isConnected_singleton⟩
  intro Z hZ ⟨C₀, hC₀⟩ ⟨x, hx⟩
  exact ⟨⟨x, Set.mem_sUnion.mpr ⟨C₀, hC₀, hx C₀ hC₀⟩⟩,
    isPreconnected_sUnion x Z (fun C hC ↦ hx C hC) fun C hC ↦ (hZ hC).isPreconnected⟩

/-- Path-connected subsets of a topological space `X` form a connectivity space. -/
theorem isConnectivitySpace_isPathConnected [TopologicalSpace X] :
    IsConnectivitySpace {C : Set X | IsPathConnected C} := by
  rw [isConnectivitySpace_iff, isCs0_iff, isCs1_iff, isCs2_iff]
  refine ⟨fun h ↦ Set.not_nonempty_empty h.nonempty, ?_, isPathConnected_singleton⟩
  intro Z hZ ⟨C₀, hC₀⟩ ⟨x, hx⟩
  exact ⟨x, Set.mem_sUnion.mpr ⟨C₀, hC₀, hx C₀ hC₀⟩, fun y hy ↦
    let ⟨C, hCZ, hyC⟩ := Set.mem_sUnion.mp hy
    ((hZ hCZ).joinedIn x (hx C hCZ) y hyC).mono (Set.subset_sUnion_of_mem hCZ)⟩

/-- Edge-chain connected subsets of a hypergraph `H` satisfy `(CS0)`. -/
theorem isCs0_isEdgeChainConnected {V : Type*} (H : Hypergraph V) :
    IsCs0 {C : Set V | IsEdgeChainConnected H C} :=
  isCs0_iff.mpr (not_isEdgeChainConnected_empty H)

/-- Edge-chain connected subsets of a hypergraph `H` satisfy `(CS1)`. -/
theorem isCs1_isEdgeChainConnected {V : Type*} (H : Hypergraph V) :
    IsCs1 {C : Set V | IsEdgeChainConnected H C} :=
  isCs1_iff.mpr fun _ hZ hne hinter ↦
    hypergraph_isEdgeChainConnected_sUnion hne (fun _ hC ↦ hZ hC) hinter

/-- Hypergraph edge-chain connectivity need not satisfy `(CS2)`: on `Fin 2` with the single
two-vertex hyperedge `Set.univ`, `Set.univ` is edge-chain connected whereas `{0}` is not. -/
theorem exists_hypergraph_not_isCs2 :
    ∃ H : Hypergraph (Fin 2), ¬ IsCs2 {C : Set (Fin 2) | IsEdgeChainConnected H C} := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, fun hcs2 ↦ ?_⟩
  have h0 : IsEdgeChainConnected H {(0 : Fin 2)} := isCs2_iff.mp hcs2 0
  obtain ⟨es, -, hmem, ⟨E₀, hhead, -⟩, -, -⟩ :=
    (isEdgeChainConnected_iff.mp h0).2 (Set.mem_singleton 0) (Set.mem_singleton 0)
  obtain ⟨hE₀_edge, hE₀_sub⟩ := hmem E₀ (List.mem_of_head? hhead)
  have hE₀_eq : E₀ = Set.univ := Set.mem_singleton_iff.mp hE₀_edge
  have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := hE₀_sub (hE₀_eq ▸ Set.mem_univ 1)
  exact absurd (Set.mem_singleton_iff.mp h1) (by decide)

end ConnectivitySpaces

/-! ### Downward-Growing Rooted Forests and Compiled-Source Discrepancy on `(i)` -/

section DownwardGrowingRootedForests

/-- In any poset `X`, every mail is linearly ordered if and only if every principal upper set
`Set.Ici x` is linearly ordered. -/
theorem forall_isMail_isChain_iff_forall_ici_isChain {X : Type*} [PartialOrder X] :
    (∀ M : Set X, IsMail M → IsChain (· ≤ ·) M) ↔ ∀ x : X, IsChain (· ≤ ·) (Set.Ici x) :=
  ⟨fun h x ↦ h (Set.Ici x) (isMail_iff.mpr ⟨Set.nonempty_Ici, x, fun _ hy ↦ hy⟩),
   fun h _ hM ↦ let ⟨_, b, hb⟩ := isMail_iff.mp hM; (h b).mono fun x hx ↦ hb x hx⟩

private lemma forall_subsingleton_covBy_of_forall_ici_isChain {X : Type*} [PartialOrder X]
    (hch : ∀ x : X, IsChain (· ≤ ·) (Set.Ici x)) :
    ∀ x : X, Subsingleton {y : X // x ⋖ y} := fun x ↦ ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ by
  by_contra hne
  have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (Subtype.ext h)
  rcases hch x hy₁.le hy₂.le hy_ne with hle | hle
  · exact not_covBy_of_lt_of_lt hy₁.lt (lt_of_le_of_ne hle hy_ne) hy₂
  · exact not_covBy_of_lt_of_lt hy₂.lt (lt_of_le_of_ne hle hy_ne.symm) hy₁⟩

private lemma le_of_reachable_hasse_of_isMax {X : Type*} [PartialOrder X]
    (hch : ∀ x : X, IsChain (· ≤ ·) (Set.Ici x)) {r : X} (hr : IsMax r) {u v : X}
    (hreach : (SimpleGraph.hasse X).Reachable u v) (hur : u ≤ r) : v ≤ r := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hur
  | @cons a b _ hadj _ ih =>
    apply ih
    rcases hadj with hcov | hcov
    · by_cases hbr : b = r
      · exact hbr.le
      · exact (hch a hcov.le hur hbr).elim id fun hle ↦ hr hle
    · exact hcov.le.trans hur

section FinitePosetForests
variable {X : Type*} [PartialOrder X] [Finite X]

/-- On a finite poset `X`, the literal condition `∀ x, ∃! y, x ≤ y ∧ Set.Ioo x y = ∅` holds if and
only if `X` is an antichain (`∀ x y, x ≤ y → x = y`), because `y = x` is always a solution and any
strictly larger element yields a second solution `x ⋖ z`. -/
theorem forall_existsUnique_le_Ioo_eq_empty_iff_forall_le_eq :
    (∀ x : X, ∃! y : X, x ≤ y ∧ Set.Ioo x y = ∅) ↔ ∀ x y : X, x ≤ y → x = y := by
  refine ⟨fun h x y hxy ↦ ?_, fun hanti x ↦ ⟨x, ⟨le_rfl, Set.Ioo_self x⟩,
    fun y hy ↦ (hanti x y hy.1).symm⟩⟩
  by_contra hne
  obtain ⟨z, hxz, -⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne hxy hne)
  obtain ⟨w, -, huniq⟩ := h x
  exact hxz.ne ((huniq x ⟨le_rfl, Set.Ioo_self x⟩).trans (huniq z ⟨hxz.le, hxz.Ioo_eq⟩).symm)

/-- On a finite poset `X`, repaired condition `(i)` (`∀ x, ∃! y, (IsMax x ∧ y = x) ∨ x ⋖ y`) is
equivalent to every element having at most one upper cover
(`∀ x, Subsingleton {y : X // x ⋖ y}`). -/
theorem forall_existsUnique_max_or_covBy_iff_forall_subsingleton_covBy :
    (∀ x : X, ∃! y : X, (IsMax x ∧ y = x) ∨ x ⋖ y) ↔
      ∀ x : X, Subsingleton {y : X // x ⋖ y} := by
  refine ⟨fun h x ↦ ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ Subtype.ext ?_⟩, fun h x ↦ ?_⟩
  · obtain ⟨w, -, huniq⟩ := h x
    exact (huniq y₁ (Or.inr hy₁)).trans (huniq y₂ (Or.inr hy₂)).symm
  · classical
    by_cases hm : IsMax x
    · refine ⟨x, Or.inl ⟨hm, rfl⟩, fun y hy ↦ ?_⟩
      rcases hy with ⟨-, rfl⟩ | hcov
      · rfl
      · exact absurd (hm hcov.le) hcov.lt.not_ge
    · obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedLT hm
      refine ⟨y, Or.inr hy, fun y' hy' ↦ ?_⟩
      rcases hy' with ⟨hm', -⟩ | hcov
      · exact absurd hm' hm
      · exact congrArg Subtype.val ((h x).elim ⟨y', hcov⟩ ⟨y, hy⟩)

private lemma forall_ici_isChain_of_forall_subsingleton_covBy
    (hsub : ∀ x : X, Subsingleton {y : X // x ⋖ y}) :
    ∀ x : X, IsChain (· ≤ ·) (Set.Ici x) := by
  have hwf : WellFounded ((· > ·) : X → X → Prop) := wellFounded_gt
  intro x
  induction x using hwf.induction with
  | h x ih =>
    intro u hu v hv _
    rcases eq_or_lt_of_le hu with rfl | hxu
    · exact Or.inl hv
    rcases eq_or_lt_of_le hv with rfl | hxv
    · exact Or.inr hu
    obtain ⟨z₁, hxz₁, hz₁u⟩ := exists_covBy_le_of_lt hxu
    obtain ⟨z₂, hxz₂, hz₂v⟩ := exists_covBy_le_of_lt hxv
    have hz : z₁ = z₂ := congrArg Subtype.val ((hsub x).elim ⟨z₁, hxz₁⟩ ⟨z₂, hxz₂⟩)
    subst hz
    by_cases huv : u = v
    · exact Or.inl huv.le
    · exact ih z₁ hxz₁.lt hz₁u hz₂v huv

private lemma reachable_hasse_of_le {x y : X} (hxy : x ≤ y) :
    (SimpleGraph.hasse X).Reachable x y := by
  have hwf : WellFounded ((· > ·) : X → X → Prop) := wellFounded_gt
  induction x using hwf.induction with
  | h x ih =>
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact SimpleGraph.Reachable.refl x
    · obtain ⟨z, hxz, hzy⟩ := exists_covBy_le_of_lt hlt
      exact (SimpleGraph.Adj.reachable (Or.inl hxz)).trans (ih z hxz.lt hzy)

private lemma exists_downward_isPath_hasse_of_le (K : (SimpleGraph.hasse X).ConnectedComponent)
    {u v : ↥K.supp} (huv : (u : X) ≤ (v : X)) :
    ∃ p : ((SimpleGraph.hasse X).induce K.supp).Walk v u,
      p.IsPath ∧ ∀ w ∈ p.support, (u : X) ≤ (w : X) ∧ (w : X) ≤ (v : X) := by
  have hwf : WellFounded ((· > ·) : ↥K.supp → ↥K.supp → Prop) := wellFounded_gt
  induction u using hwf.induction with
  | h u ih =>
    rcases eq_or_lt_of_le huv with h_eq | hlt
    · cases Subtype.ext h_eq
      exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun w hw ↦ by
        cases List.mem_singleton.mp hw; exact ⟨le_rfl, le_rfl⟩⟩
    · obtain ⟨z, huz, hzv⟩ := exists_covBy_le_of_lt hlt
      have hzK : z ∈ K.supp := K.mem_supp_of_adj_mem_supp u.2 (Or.inl huz)
      let z' : ↥K.supp := ⟨z, hzK⟩
      have hlt' : u < z' := huz.lt
      obtain ⟨q, hq, hq_supp⟩ := ih z' hlt' hzv
      have hu_not_mem : u ∉ q.support := fun hu_mem ↦
        huz.lt.not_ge (hq_supp u hu_mem).1
      have hadj : ((SimpleGraph.hasse X).induce K.supp).Adj z' u := Or.inr huz
      refine ⟨q.concat hadj, hq.concat hu_not_mem hadj, fun w hw ↦ ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwq | rfl
      · exact ⟨huz.le.trans (hq_supp w hwq).1, (hq_supp w hwq).2⟩
      · exact ⟨le_rfl, huv⟩

private lemma hasse_isAcyclic_of_forall_subsingleton_covBy
    (hsub : ∀ x : X, Subsingleton {y : X // x ⋖ y}) :
    (SimpleGraph.hasse X).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨m, hm, hmin⟩ :=
    wellFounded_lt.has_min {u : X | u ∈ c.support} ⟨v, c.start_mem_support⟩
  let c' := c.rotate m hm
  have hc' : c'.IsCycle := hc.rotate hm
  let u₁ : X := c'.snd
  let u₂ : X := c'.penultimate
  have hu₁_supp : u₁ ∈ c.support :=
    (c.mem_support_rotate_iff m hm).mp (c'.getVert_mem_support 1)
  have hu₂_supp : u₂ ∈ c.support := by
    have hrev : c'.penultimate ∈ c'.reverse.support := by
      rw [← SimpleGraph.Walk.snd_reverse]; exact c'.reverse.getVert_mem_support 1
    exact (c.mem_support_rotate_iff m hm).mp ((SimpleGraph.Walk.support_reverse c' ▸
      List.mem_reverse).mp hrev)
  have hadj₁ : (SimpleGraph.hasse X).Adj m u₁ := c'.adj_snd hc'.not_nil
  have hadj₂ : (SimpleGraph.hasse X).Adj u₂ m := c'.adj_penultimate hc'.not_nil
  have hcov₁ : m ⋖ u₁ := hadj₁.resolve_right fun hcov ↦ hmin u₁ hu₁_supp hcov.lt
  have hcov₂ : m ⋖ u₂ := hadj₂.resolve_left fun hcov ↦ hmin u₂ hu₂_supp hcov.lt
  exact hc'.snd_ne_penultimate (congrArg Subtype.val ((hsub m).elim ⟨u₁, hcov₁⟩ ⟨u₂, hcov₂⟩))

private lemma hasse_isAcyclic_and_rootedTree_of_forall_ici_isChain
    (hch : ∀ x : X, IsChain (· ≤ ·) (Set.Ici x)) :
    (SimpleGraph.hasse X).IsAcyclic ∧
      ∀ K : (SimpleGraph.hasse X).ConnectedComponent,
        ∃ (hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree) (r : ↥K.supp),
          ∀ u v : ↥K.supp, (u : X) ≤ (v : X) ↔ hTree.IsAncestor r v u := by
  have hsub := forall_subsingleton_covBy_of_forall_ici_isChain hch
  have hacyc := hasse_isAcyclic_of_forall_subsingleton_covBy hsub
  refine ⟨hacyc, fun K ↦ ?_⟩
  have hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree := hacyc.isTree_connectedComponent K
  obtain ⟨x₀, hx₀K⟩ := K.nonempty_supp
  obtain ⟨r₀, hx₀r₀, hmax_r₀⟩ := wellFounded_gt.has_min {z : X | x₀ ≤ z} ⟨x₀, le_rfl⟩
  have hr₀_max : IsMax r₀ := fun z hrz ↦ by
    by_contra hnot_le
    exact hmax_r₀ z (hx₀r₀.trans hrz) (lt_of_le_not_ge hrz hnot_le)
  have hr₀K : r₀ ∈ K.supp :=
    (K.mem_supp_iff r₀).mpr (Eq.symm <| ((K.mem_supp_iff x₀).mp hx₀K).symm.trans <|
      SimpleGraph.ConnectedComponent.sound (reachable_hasse_of_le hx₀r₀))
  let r : ↥K.supp := ⟨r₀, hr₀K⟩
  have hle_r : ∀ w : ↥K.supp, (w : X) ≤ (r : X) := fun w ↦
    le_of_reachable_hasse_of_isMax hch hr₀_max (K.reachable_of_mem_supp hr₀K w.2) le_rfl
  refine ⟨hTree, r, fun u v ↦ ⟨fun huv ↦ ?_, fun hanc ↦ ?_⟩⟩
  · obtain ⟨p₁, hp₁, hp₁_supp⟩ := exists_downward_isPath_hasse_of_le K (hle_r v)
    obtain ⟨p₂, hp₂, hp₂_supp⟩ := exists_downward_isPath_hasse_of_le K huv
    have happ_path : (p₁.append p₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
      refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun w hw₁ _ hw₂ h_eq ↦ ?_⟩
      subst h_eq
      have hw_eq_v : w = v :=
        Subtype.ext (le_antisymm (hp₂_supp w (List.mem_of_mem_tail hw₂)).2 (hp₁_supp w hw₁).1)
      subst hw_eq_v
      rcases p₂ with _ | ⟨hadj, q⟩
      · exact List.not_mem_nil hw₂
      · exact (List.nodup_cons.mp hp₂.support_nodup).1 hw₂
    rw [hTree.isAncestor_def, ← hTree.uniquePath_eq_of_isPath happ_path]
    exact (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)
  · obtain ⟨p, hp, hp_supp⟩ := exists_downward_isPath_hasse_of_le K (hle_r u)
    rw [hTree.isAncestor_def, ← hTree.uniquePath_eq_of_isPath hp] at hanc
    exact (hp_supp v hanc).1

private lemma forall_ici_isChain_of_hasse_rootedTree
    (h : ∀ K : (SimpleGraph.hasse X).ConnectedComponent,
      ∃ (hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree) (r : ↥K.supp),
        ∀ u v : ↥K.supp, (u : X) ≤ (v : X) ↔ hTree.IsAncestor r v u) :
    ∀ x : X, IsChain (· ≤ ·) (Set.Ici x) := by
  intro x a ha b hb _
  let K := (SimpleGraph.hasse X).connectedComponentMk x
  have hxK : x ∈ K.supp := (K.mem_supp_iff x).mpr rfl
  have haK : a ∈ K.supp :=
    (K.mem_supp_iff a).mpr (SimpleGraph.ConnectedComponent.sound (reachable_hasse_of_le ha)).symm
  have hbK : b ∈ K.supp :=
    (K.mem_supp_iff b).mpr (SimpleGraph.ConnectedComponent.sound (reachable_hasse_of_le hb)).symm
  obtain ⟨hTree, r, hord⟩ := h K
  let x' : ↥K.supp := ⟨x, hxK⟩
  let a' : ↥K.supp := ⟨a, haK⟩
  let b' : ↥K.supp := ⟨b, hbK⟩
  have hax : hTree.IsAncestor r a' x' := (hord x' a').mp ha
  have hbx : hTree.IsAncestor r b' x' := (hord x' b').mp hb
  have hsplit := hTree.uniquePath_append_of_mem_support hax
  have hb_mem : b' ∈ ((hTree.uniquePath r a').append (hTree.uniquePath a' x')).support := by
    rwa [hsplit]
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hb_mem with hba | hab
  · exact Or.inl ((hord a' b').mpr hba)
  · refine Or.inr ((hord b' a').mpr (hTree.isAncestor_iff_dist_add_dist_eq.mpr ?_))
    have hd1 := hTree.isAncestor_iff_dist_add_dist_eq.mp hax
    have hd2 := hTree.isAncestor_iff_dist_add_dist_eq.mp hbx
    have hd3 := hTree.dist_add_dist_eq_of_mem_uniquePath_support hab
    omega

/-- Equivalence of repaired `(i)` and `(iii)` on `[PartialOrder X] [Finite X]`. -/
theorem forall_existsUnique_max_or_covBy_iff_forall_ici_isChain :
    (∀ x : X, ∃! y : X, (IsMax x ∧ y = x) ∨ x ⋖ y) ↔
      ∀ x : X, IsChain (· ≤ ·) (Set.Ici x) :=
  forall_existsUnique_max_or_covBy_iff_forall_subsingleton_covBy.trans
    ⟨forall_ici_isChain_of_forall_subsingleton_covBy,
     forall_subsingleton_covBy_of_forall_ici_isChain⟩

/-- Equivalence of repaired `(i)` and `(ii)` on `[PartialOrder X] [Finite X]`. -/
theorem forall_existsUnique_max_or_covBy_iff_forall_isMail_isChain :
    (∀ x : X, ∃! y : X, (IsMax x ∧ y = x) ∨ x ⋖ y) ↔
      ∀ M : Set X, IsMail M → IsChain (· ≤ ·) M :=
  forall_existsUnique_max_or_covBy_iff_forall_ici_isChain.trans
    forall_isMail_isChain_iff_forall_ici_isChain.symm

/-- Equivalence of `(iii)` and `(iv)` on `[PartialOrder X] [Finite X]`. -/
theorem forall_ici_isChain_iff_hasse_isAcyclic_and_rootedTree :
    (∀ x : X, IsChain (· ≤ ·) (Set.Ici x)) ↔
      ((SimpleGraph.hasse X).IsAcyclic ∧
        ∀ K : (SimpleGraph.hasse X).ConnectedComponent,
          ∃ (hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree) (r : ↥K.supp),
            ∀ u v : ↥K.supp, (u : X) ≤ (v : X) ↔ hTree.IsAncestor r v u) :=
  ⟨hasse_isAcyclic_and_rootedTree_of_forall_ici_isChain,
   fun h ↦ forall_ici_isChain_of_hasse_rootedTree h.2⟩

/-- Equivalence of `(ii)` and `(iv)` on `[PartialOrder X] [Finite X]`. -/
theorem forall_isMail_isChain_iff_hasse_isAcyclic_and_rootedTree :
    (∀ M : Set X, IsMail M → IsChain (· ≤ ·) M) ↔
      ((SimpleGraph.hasse X).IsAcyclic ∧
        ∀ K : (SimpleGraph.hasse X).ConnectedComponent,
          ∃ (hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree) (r : ↥K.supp),
            ∀ u v : ↥K.supp, (u : X) ≤ (v : X) ↔ hTree.IsAncestor r v u) :=
  forall_isMail_isChain_iff_forall_ici_isChain.trans
    forall_ici_isChain_iff_hasse_isAcyclic_and_rootedTree

/-- Equivalence of repaired `(i)` and `(iv)` on `[PartialOrder X] [Finite X]`. -/
theorem forall_existsUnique_max_or_covBy_iff_hasse_isAcyclic_and_rootedTree :
    (∀ x : X, ∃! y : X, (IsMax x ∧ y = x) ∨ x ⋖ y) ↔
      ((SimpleGraph.hasse X).IsAcyclic ∧
        ∀ K : (SimpleGraph.hasse X).ConnectedComponent,
          ∃ (hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree) (r : ↥K.supp),
            ∀ u v : ↥K.supp, (u : X) ≤ (v : X) ↔ hTree.IsAncestor r v u) :=
  forall_existsUnique_max_or_covBy_iff_forall_ici_isChain.trans
    forall_ici_isChain_iff_hasse_isAcyclic_and_rootedTree

variable (X) in
/-- Four-way equivalence for downward-growing rooted-tree posets on `[PartialOrder X] [Finite X]`:
`(i)` every element is either maximal or covered by a unique element,
`(ii)` every mail in `X` is linearly ordered,
`(iii)` every principal upper set `Set.Ici x` is linearly ordered, and
`(iv)` the Hasse diagram `SimpleGraph.hasse X` is acyclic and each connected component is a tree
admitting a root whose geodesic ancestor order is dual to the induced partial order. -/
theorem downwardRootedForest_tfae :
    List.TFAE
      [∀ x : X, ∃! y : X, (IsMax x ∧ y = x) ∨ x ⋖ y,
       ∀ M : Set X, IsMail M → IsChain (· ≤ ·) M,
       ∀ x : X, IsChain (· ≤ ·) (Set.Ici x),
       (SimpleGraph.hasse X).IsAcyclic ∧
         ∀ K : (SimpleGraph.hasse X).ConnectedComponent,
           ∃ (hTree : ((SimpleGraph.hasse X).induce K.supp).IsTree) (r : ↥K.supp),
             ∀ u v : ↥K.supp, (u : X) ≤ (v : X) ↔ hTree.IsAncestor r v u] := by
  tfae_have 1 ↔ 3 := forall_existsUnique_max_or_covBy_iff_forall_ici_isChain
  tfae_have 2 ↔ 3 := forall_isMail_isChain_iff_forall_ici_isChain
  tfae_have 3 ↔ 4 := forall_ici_isChain_iff_hasse_isAcyclic_and_rootedTree
  tfae_finish

private lemma exists_isGreatest_of_nonempty_isChain {M : Set X} (hne : M.Nonempty)
    (hch : IsChain (· ≤ ·) M) : ∃ m : X, IsGreatest M m := by
  obtain ⟨m, hmM, hmax⟩ := wellFounded_gt.has_min M hne
  refine ⟨m, hmM, fun y hyM ↦ ?_⟩
  by_cases hmy : y = m
  · exact hmy.le
  · rcases hch hyM hmM hmy with hle | hle
    · exact hle
    · exact False.elim (hmax y hyM (lt_of_le_of_ne hle (Ne.symm hmy)))

/-- Every finite poset `X` in which all principal upper sets `Set.Ici x` are chains is a
chainmail. -/
theorem isChainmail_of_forall_ici_isChain (hch : ∀ x : X, IsChain (· ≤ ·) (Set.Ici x)) :
    IsChainmail X := by
  rw [isChainmail_iff_forall_isMail_exists_isLUB]
  intro M hM
  obtain ⟨m, hm⟩ := exists_isGreatest_of_nonempty_isChain (isMail_iff.mp hM).1
    (forall_isMail_isChain_iff_forall_ici_isChain.mpr hch M hM)
  exact ⟨m, hm.isLUB⟩

end FinitePosetForests

/-- On `Bool` (`false < true`), conditions `(ii)`, `(iii)`, and `(iv)` hold, whereas the literal
formulation of `(i)` (`∀ x, ∃! y, x ≤ y ∧ Set.Ioo x y = ∅`) fails. -/
theorem bool_ici_isChain_and_not_literal_exaG_i :
    (∀ M : Set Bool, IsMail M → IsChain (· ≤ ·) M) ∧
      (∀ x : Bool, IsChain (· ≤ ·) (Set.Ici x)) ∧
      ((SimpleGraph.hasse Bool).IsAcyclic ∧
        ∀ K : (SimpleGraph.hasse Bool).ConnectedComponent,
          ∃ (hTree : ((SimpleGraph.hasse Bool).induce K.supp).IsTree) (r : ↥K.supp),
            ∀ u v : ↥K.supp, (u : Bool) ≤ (v : Bool) ↔ hTree.IsAncestor r v u) ∧
      ¬ ∀ x : Bool, ∃! y : Bool, x ≤ y ∧ Set.Ioo x y = ∅ := by
  have hici : ∀ x : Bool, IsChain (· ≤ ·) (Set.Ici x) := fun _ _ _ _ _ _ ↦ le_total _ _
  refine ⟨forall_isMail_isChain_iff_forall_ici_isChain.mpr hici, hici,
    forall_ici_isChain_iff_hasse_isAcyclic_and_rootedTree.mp hici, fun hlit ↦ ?_⟩
  have h_eq : false = true :=
    forall_existsUnique_le_Ioo_eq_empty_iff_forall_le_eq.mp hlit false true (by decide)
  exact Bool.false_ne_true h_eq

/-- The family `{Set.Iic x | x : X}` of all principal down-sets of a poset `X`. -/
def principalDownSets (X : Type*) [PartialOrder X] : Set (Set X) :=
  Set.range Set.Iic

lemma principalDownSets_def (X : Type*) [PartialOrder X] :
    principalDownSets X = Set.range Set.Iic := rfl

@[simp, grind =] lemma mem_principalDownSets_iff {X : Type*} [PartialOrder X] {S : Set X} :
    S ∈ principalDownSets X ↔ ∃ x : X, Set.Iic x = S := Iff.rfl

/-- Principal down-sets of any poset `X` satisfy `(CS0)` (`∅ ∉ principalDownSets X`). -/
theorem isCs0_principalDownSets (X : Type*) [PartialOrder X] :
    IsCs0 (principalDownSets X) := by
  rw [isCs0_iff, mem_principalDownSets_iff]
  rintro ⟨x, hx⟩
  exact Set.notMem_empty x (hx ▸ Set.self_mem_Iic)

/-- On any finite poset `X` whose principal upper sets `Set.Ici x` are chains, `principalDownSets X`
satisfies `(CS1)`. -/
theorem isCs1_principalDownSets_of_forall_ici_isChain {X : Type*} [PartialOrder X] [Finite X]
    (hch : ∀ x : X, IsChain (· ≤ ·) (Set.Ici x)) :
    IsCs1 (principalDownSets X) := by
  rw [isCs1_iff]
  intro Z hZ ⟨S₀, hS₀⟩ ⟨b, hb⟩
  obtain ⟨x₀, rfl⟩ := mem_principalDownSets_iff.mp (hZ hS₀)
  let M : Set X := {x : X | Set.Iic x ∈ Z}
  have hM_ne : M.Nonempty := ⟨x₀, hS₀⟩
  have hM_sub : M ⊆ Set.Ici b := fun x hxM ↦ hb (Set.Iic x) hxM
  obtain ⟨m, hmM, hm_max⟩ :=
    exists_isGreatest_of_nonempty_isChain hM_ne ((hch b).mono hM_sub)
  refine mem_principalDownSets_iff.mpr ⟨m, Set.Subset.antisymm ?_ ?_⟩
  · exact Set.subset_sUnion_of_mem hmM
  · refine Set.sUnion_subset fun S hSZ ↦ ?_
    obtain ⟨x, rfl⟩ := mem_principalDownSets_iff.mp (hZ hSZ)
    exact Set.Iic_subset_Iic.mpr (hm_max hSZ)

/-- For any poset `X`, `principalDownSets X` satisfies `(CS2)` if and only if `X` is an
antichain. -/
theorem isCs2_principalDownSets_iff {X : Type*} [PartialOrder X] :
    IsCs2 (principalDownSets X) ↔ ∀ a b : X, a ≤ b → a = b := by
  rw [isCs2_iff]
  refine ⟨fun h a b hab ↦ ?_, fun hanti x ↦ mem_principalDownSets_iff.mpr ⟨x, ?_⟩⟩
  · obtain ⟨c, hc⟩ := mem_principalDownSets_iff.mp (h b)
    have hbc : b ≤ c := Set.mem_Iic.mp (hc.symm ▸ Set.mem_singleton b)
    have hcb : c = b := Set.mem_singleton_iff.mp (hc ▸ Set.self_mem_Iic)
    subst hcb
    exact Set.mem_singleton_iff.mp (hc ▸ Set.mem_Iic.mpr hab)
  · ext y
    simp only [Set.mem_Iic, Set.mem_singleton_iff]
    exact ⟨fun hyx ↦ hanti y x hyx, fun h ↦ h.le⟩

/-- For any poset `X`, `principalDownSets X` fails `(CS2)` if and only if `X` contains a strict
inequality `a < b`. -/
theorem not_isCs2_principalDownSets_iff {X : Type*} [PartialOrder X] :
    ¬ IsCs2 (principalDownSets X) ↔ ∃ a b : X, a < b := by
  rw [isCs2_principalDownSets_iff]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, hab⟩ h ↦ hab.ne (h a b hab.le)⟩
  push Not at h
  obtain ⟨a, b, hab, hne⟩ := h
  exact ⟨a, b, lt_of_le_of_ne hab hne⟩

/-- On `Bool`, `principalDownSets Bool` satisfies `(CS1)`. -/
theorem isCs1_principalDownSets_bool : IsCs1 (principalDownSets Bool) :=
  isCs1_principalDownSets_of_forall_ici_isChain fun _ _ _ _ _ _ ↦ le_total _ _

/-- On `Bool`, `principalDownSets Bool` fails `(CS2)`. -/
theorem not_isCs2_principalDownSets_bool : ¬ IsCs2 (principalDownSets Bool) :=
  not_isCs2_principalDownSets_iff.mpr ⟨false, true, by decide⟩

end DownwardGrowingRootedForests

/-! ### Example `SevenElemChainmail`: Reduced Mails and Non-Representability -/

section SevenElemChainmail

/-- A finite poset `P` is a chainmail whenever every reduced mail (a mail forming an antichain)
admits a least upper bound in `P`. -/
theorem isChainmail_of_forall_isAntichain_isMail_exists_isLUB {P : Type*} [PartialOrder P]
    [Finite P] (hred : ∀ ⦃R : Set P⦄, IsAntichain (· ≤ ·) R → IsMail R → ∃ a : P, IsLUB R a) :
    IsChainmail P := by
  rw [isChainmail_iff_forall_isMail_exists_isLUB]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, b, hb⟩ := isMail_iff.mp hM
  let R : Set P := {x : P | Maximal (· ∈ M) x}
  have hcofinal : ∀ y ∈ M, ∃ x ∈ R, y ≤ x := fun y hyM ↦ by
    obtain ⟨x, ⟨hxM, hyx⟩, hmax⟩ := wellFounded_gt.has_min {z : P | z ∈ M ∧ y ≤ z} ⟨y, hyM, le_rfl⟩
    refine ⟨x, ⟨hxM, fun z hzM hxz ↦ ?_⟩, hyx⟩
    by_contra hzx
    exact hmax z ⟨hzM, hyx.trans hxz⟩ (lt_of_le_of_ne hxz fun h ↦ hzx h.ge)
  obtain ⟨r₀, hr₀R, -⟩ := hcofinal m₀ hm₀
  have hR_anti : IsAntichain (· ≤ ·) R := fun x hxR y hyR hne hxy ↦
    hne (le_antisymm hxy (hxR.2 hyR.1 hxy))
  have hR_mail : IsMail R := isMail_iff.mpr ⟨⟨r₀, hr₀R⟩, b, fun x hxR ↦ hb x hxR.1⟩
  obtain ⟨a, ha⟩ := hred hR_anti hR_mail
  refine ⟨a, fun y hyM ↦ ?_, fun u hu ↦ ha.2 fun x hxR ↦ hu hxR.1⟩
  obtain ⟨x, hxR, hyx⟩ := hcofinal y hyM
  exact hyx.trans (ha.1 hxR)

/-- In `SevenElemChainmail`, the reduced mail `{e2, e3}` has least upper bound `e5`. -/
theorem sevenElemChainmail_isLUB_e2_e3 :
    IsLUB ({.e2, .e3} : Set SevenElemChainmail) .e5 := by
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hx with rfl | h3
    · decide
    · cases Set.mem_singleton_iff.mp h3; decide
  · have h2 : .e2 ≤ u := hu (Or.inl rfl)
    have h3 : .e3 ≤ u := hu (Or.inr rfl)
    cases u <;> revert h2 h3 <;> decide

/-- In `SevenElemChainmail`, the reduced mail `{e2, e6}` has least upper bound `e7`. -/
theorem sevenElemChainmail_isLUB_e2_e6 :
    IsLUB ({.e2, .e6} : Set SevenElemChainmail) .e7 := by
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hx with rfl | h6
    · decide
    · cases Set.mem_singleton_iff.mp h6; decide
  · have h2 : .e2 ≤ u := hu (Or.inl rfl)
    have h6 : .e6 ≤ u := hu (Or.inr rfl)
    cases u <;> revert h2 h6 <;> decide

/-- In `SevenElemChainmail`, the reduced mail `{e5, e6}` has least upper bound `e7`. -/
theorem sevenElemChainmail_isLUB_e5_e6 :
    IsLUB ({.e5, .e6} : Set SevenElemChainmail) .e7 := by
  refine ⟨fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hx with rfl | h6
    · decide
    · cases Set.mem_singleton_iff.mp h6; decide
  · have h5 : .e5 ≤ u := hu (Or.inl rfl)
    have h6 : .e6 ≤ u := hu (Or.inr rfl)
    cases u <;> revert h5 h6 <;> decide

/-- In `SevenElemChainmail`, `{e3, e4}` has no least upper bound (since `e5` and `e6` are minimal
incomparable upper bounds). -/
theorem sevenElemChainmail_not_exists_isLUB_e3_e4 :
    ¬ ∃ u : SevenElemChainmail, IsLUB ({.e3, .e4} : Set SevenElemChainmail) u := by
  rintro ⟨u, hu⟩
  have h3 : .e3 ≤ u := hu.1 (Or.inl rfl)
  have h4 : .e4 ≤ u := hu.1 (Or.inr rfl)
  have h5 : u ≤ .e5 := hu.2 fun x hx ↦ by
    rcases hx with rfl | hx4
    · decide
    · cases Set.mem_singleton_iff.mp hx4; decide
  have h6 : u ≤ .e6 := hu.2 fun x hx ↦ by
    rcases hx with rfl | hx4
    · decide
    · cases Set.mem_singleton_iff.mp hx4; decide
  cases u <;> revert h3 h4 h5 h6 <;> decide

/-- `SevenElemChainmail` is a chainmail, verified via its reduced mails `{e2, e3}`, `{e2, e6}`, and
`{e5, e6}`. -/
instance instIsChainmailSevenElemChainmail : IsChainmail SevenElemChainmail := by
  refine isChainmail_of_forall_isAntichain_isMail_exists_isLUB fun R hanti hmail ↦ ?_
  classical
  obtain ⟨⟨r₀, hr₀⟩, b, hb⟩ := isMail_iff.mp hmail
  by_cases hsub : R.Subsingleton
  · exact (Set.Subset.antisymm (fun x hx ↦ hsub hx hr₀) (Set.singleton_subset_iff.mpr hr₀)) ▸
      ⟨r₀, isLUB_singleton⟩
  have sub_eq : ∀ c, (∀ x ∈ R, x = c) → False :=
    fun c hall ↦ hsub fun x hx y hy ↦ (hall x hx).trans (hall y hy).symm
  have hnot1 : SevenElemChainmail.e1 ∉ R := fun h1 ↦ sub_eq .e1 fun x hx ↦ by
    by_contra hne
    have hnot : ¬ (.e1 ≤ x) := hanti h1 hx (Ne.symm hne)
    have hx4 : x = .e4 := by cases x <;> revert hnot <;> decide
    subst hx4
    have hb1 := hb .e1 h1; have hb4 := hb .e4 hx
    cases b <;> revert hb1 hb4 <;> decide
  have hnot4 : SevenElemChainmail.e4 ∉ R := fun h4 ↦ sub_eq .e4 fun x hx ↦ by
    have hb4 : b = .e4 := by have h := hb .e4 h4; cases b <;> revert h <;> decide
    subst hb4
    by_contra hne
    exact hanti h4 hx (Ne.symm hne) (hb x hx)
  have hnot7 : SevenElemChainmail.e7 ∉ R := fun h7 ↦ sub_eq .e7 fun x hx ↦ by
    by_contra hne
    exact hanti hx h7 hne (by cases x <;> decide)
  by_cases h3 : SevenElemChainmail.e3 ∈ R
  · have hnot5 : SevenElemChainmail.e5 ∉ R := fun h5 ↦ hanti h3 h5 (by decide) (by decide)
    have hnot6 : SevenElemChainmail.e6 ∉ R := fun h6 ↦ hanti h3 h6 (by decide) (by decide)
    have h2 : SevenElemChainmail.e2 ∈ R := by
      by_contra hnot2; exact sub_eq .e3 fun x hx ↦ by cases x <;> simp_all
    have hR_eq : R = {.e2, .e3} := Set.ext fun x ↦
      ⟨fun hx ↦ by cases x <;> simp_all, by rintro (rfl | rfl); exacts [h2, h3]⟩
    exact hR_eq ▸ ⟨.e5, sevenElemChainmail_isLUB_e2_e3⟩
  · have h6 : SevenElemChainmail.e6 ∈ R := by
      by_contra hnot6
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hsub
      have hx25 : x = .e2 ∨ x = .e5 := by cases x <;> simp_all
      have hy25 : y = .e2 ∨ y = .e5 := by cases y <;> simp_all
      rcases hx25 with rfl | rfl <;> rcases hy25 with rfl | rfl
      exacts [hxy rfl, hanti hx hy hxy (by decide), hanti hy hx hxy.symm (by decide), hxy rfl]
    by_cases h2 : SevenElemChainmail.e2 ∈ R
    · have hnot5 : SevenElemChainmail.e5 ∉ R := fun h5 ↦ hanti h2 h5 (by decide) (by decide)
      have hR_eq : R = {.e2, .e6} := Set.ext fun x ↦
        ⟨fun hx ↦ by cases x <;> simp_all, by rintro (rfl | rfl); exacts [h2, h6]⟩
      exact hR_eq ▸ ⟨.e7, sevenElemChainmail_isLUB_e2_e6⟩
    · have h5 : SevenElemChainmail.e5 ∈ R := by
        by_contra hnot5; exact sub_eq .e6 fun x hx ↦ by cases x <;> simp_all
      have hR_eq : R = {.e5, .e6} := Set.ext fun x ↦
        ⟨fun hx ↦ by cases x <;> simp_all, by rintro (rfl | rfl); exacts [h5, h6]⟩
      exact hR_eq ▸ ⟨.e7, sevenElemChainmail_isLUB_e5_e6⟩

/-- `SevenElemChainmail` is not order-isomorphic to `↥C` for any family `C : Set (Set X)` satisfying
`(CS1)` (even without assuming `(CS0)` or `(CS2)`). -/
theorem sevenElemChainmail_isEmpty_orderIso_of_isCs1 {X : Type*} {C : Set (Set X)}
    (hC : IsCs1 C) : IsEmpty (SevenElemChainmail ≃o ↥C) := by
  refine ⟨fun e ↦ ?_⟩
  let S : SevenElemChainmail → Set X := fun i ↦ (e i : Set X)
  have hle_iff : ∀ i j : SevenElemChainmail, S i ⊆ S j ↔ i ≤ j :=
    fun i j ↦ e.le_iff_le (x := i) (y := j)
  have hnot_14 : ¬ S .e1 ⊆ S .e4 := by
    rw [hle_iff]; decide
  obtain ⟨x₀, hx₀1, -⟩ := Set.not_subset.mp hnot_14
  have h12 : S .e1 ⊆ S .e2 := (hle_iff .e1 .e2).mpr (by decide)
  have h13 : S .e1 ⊆ S .e3 := (hle_iff .e1 .e3).mpr (by decide)
  have h23_mem : S .e2 ∪ S .e3 ∈ C := by
    have hZ : ({S .e2, S .e3} : Set (Set X)) ⊆ C := by
      rintro _ (rfl | h); exacts [(e .e2).2, (Set.mem_singleton_iff.mp h) ▸ (e .e3).2]
    have hinter : (⋂₀ ({S .e2, S .e3} : Set (Set X))).Nonempty := by
      rw [Set.sInter_pair]
      exact ⟨x₀, h12 hx₀1, h13 hx₀1⟩
    simpa [Set.sUnion_pair] using isCs1_iff.mp hC hZ ⟨S .e2, Or.inl rfl⟩ hinter
  let u₂₃ : ↥C := ⟨S .e2 ∪ S .e3, h23_mem⟩
  have he2_u : e .e2 ≤ u₂₃ := Set.subset_union_left
  have he3_u : e .e3 ≤ u₂₃ := Set.subset_union_right
  have hu_e5 : u₂₃ ≤ e .e5 :=
    Set.union_subset ((hle_iff .e2 .e5).mpr (by decide)) ((hle_iff .e3 .e5).mpr (by decide))
  have hw_lub : e.symm u₂₃ = .e5 := by
    have h2w : .e2 ≤ e.symm u₂₃ := (e.le_symm_apply).mpr he2_u
    have h3w : .e3 ≤ e.symm u₂₃ := (e.le_symm_apply).mpr he3_u
    have hw5 : e.symm u₂₃ ≤ .e5 := (e.symm_apply_le).mpr hu_e5
    exact le_antisymm hw5 (sevenElemChainmail_isLUB_e2_e3.2 fun z hz ↦ by
      rcases hz with rfl | hz3
      · exact h2w
      · exact (Set.mem_singleton_iff.mp hz3) ▸ h3w)
  have h5_eq : S .e5 = S .e2 ∪ S .e3 := by
    have hu_eq : u₂₃ = e .e5 := (e.symm_apply_eq).mp hw_lub
    exact (congrArg Subtype.val hu_eq).symm
  have h45 : S .e4 ⊆ S .e2 ∪ S .e3 := h5_eq ▸ (hle_iff .e4 .e5).mpr (by decide)
  have hnot_42 : ¬ S .e4 ⊆ S .e2 := by rw [hle_iff]; decide
  obtain ⟨y₀, hy₀4, hy₀_not2⟩ := Set.not_subset.mp hnot_42
  have hy₀3 : y₀ ∈ S .e3 := (h45 hy₀4).resolve_left hy₀_not2
  have h34_mem : S .e3 ∪ S .e4 ∈ C := by
    have hZ : ({S .e3, S .e4} : Set (Set X)) ⊆ C := by
      rintro _ (rfl | h); exacts [(e .e3).2, (Set.mem_singleton_iff.mp h) ▸ (e .e4).2]
    have hinter : (⋂₀ ({S .e3, S .e4} : Set (Set X))).Nonempty := by
      rw [Set.sInter_pair]
      exact ⟨y₀, hy₀3, hy₀4⟩
    simpa [Set.sUnion_pair] using isCs1_iff.mp hC hZ ⟨S .e3, Or.inl rfl⟩ hinter
  let v₃₄ : ↥C := ⟨S .e3 ∪ S .e4, h34_mem⟩
  refine sevenElemChainmail_not_exists_isLUB_e3_e4 ⟨e.symm v₃₄, fun z hz ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hz with rfl | hz4
    · exact (e.le_symm_apply).mpr Set.subset_union_left
    · cases Set.mem_singleton_iff.mp hz4
      exact (e.le_symm_apply).mpr Set.subset_union_right
  · refine (e.symm_apply_le).mpr (Set.union_subset ?_ ?_)
    · exact (hle_iff .e3 b).mpr (hb (Or.inl rfl))
    · exact (hle_iff .e4 b).mpr (hb (Or.inr rfl))

end SevenElemChainmail

/-! ### Serra Connections, Typical Connectivity, and Galois Characterization -/

section PointSetPointFreeDictionary
variable {X : Type*} {C : Set (Set X)}

/-- On `Set X`, `(CL0)` holds iff `(CS0)` fails (`∅ ∈ C`). -/
@[grind =] theorem isCl0_set_iff : IsCl0 C ↔ ¬ IsCs0 C := by
  simp [isCl0_iff, isCs0_iff]

/-- On `Set X`, `(CL1)` coincides with `(CS1)`. -/
@[simp, grind =] theorem isCl1_set_iff : IsCl1 C ↔ IsCs1 C := by
  rw [isCl1_iff, isCs1_iff]
  refine ⟨fun h Z hZC hne ⟨x, hx⟩ ↦ ?_, fun h Z hZC hne ⟨B, hB_ne, hBZ⟩ ↦ ?_⟩
  · simpa [Set.sSup_eq_sUnion] using h hZC hne
      ⟨{x}, Set.singleton_ne_empty x, fun S hS ↦ Set.singleton_subset_iff.mpr (hx S hS)⟩
  · obtain ⟨x, hxB⟩ := Set.nonempty_iff_ne_empty.mpr hB_ne
    simpa [Set.sSup_eq_sUnion] using
      h hZC hne ⟨x, Set.mem_sInter.mpr fun S hS ↦ hBZ S hS hxB⟩

/-- On `Set X`, `(CL2)` coincides with `(CS2')`. -/
theorem isCl2_set_iff_isCs2Prime : IsCl2 C ↔ IsCs2Prime C := by
  simp [isCl2_iff, isCs2Prime_iff, Set.sSup_eq_sUnion]

/-- On `Set X`, `(CL2)` coincides with `(CS2)`. -/
@[simp, grind =] theorem isCl2_set_iff_isCs2 : IsCl2 C ↔ IsCs2 C :=
  isCl2_set_iff_isCs2Prime.trans isCs2_iff_isCs2Prime.symm

/-- On `Set X`, `C` is a typical connectivity iff `(CS0)` and `(CS1)` hold. -/
theorem isTypicalConnectivity_set_iff : IsTypicalConnectivity C ↔ IsCs0 C ∧ IsCs1 C := by
  rw [isTypicalConnectivity_iff, isCl1_set_iff, isCl0_set_iff, not_not, and_comm]

/-- On `Set X`, `C` is a Serra connectivity iff `C` is a connectivity space. -/
theorem isSerraConnectivity_set_iff : IsSerraConnectivity C ↔ IsConnectivitySpace C := by
  rw [isSerraConnectivity_iff, isTypicalConnectivity_set_iff, isCl2_set_iff_isCs2,
    isConnectivitySpace_iff, and_assoc]

end PointSetPointFreeDictionary

section TypicalAndSerraConnectivity
variable {L : Type*} [CompleteLattice L]

/-- Condition `(CL1)` on `C \ {⊥}` is equivalent to `(CL1)` on `C`. -/
@[simp, grind =] theorem isCl1_diff_bot_iff {C : Set L} :
    IsCl1 (C \ {⊥}) ↔ IsCl1 C := by
  rw [isCl1_iff, isCl1_iff]
  refine ⟨fun h X hXC hne ⟨b, hb_ne, hbX⟩ ↦ ?_, fun h X hXC hne ⟨b, hb_ne, hbX⟩ ↦ ?_⟩
  · have hX' : X ⊆ C \ {⊥} := fun x hx ↦
      ⟨hXC hx, fun hxb ↦ hb_ne (le_bot_iff.mp (hxb ▸ hbX x hx))⟩
    exact (h hX' hne ⟨b, hb_ne, hbX⟩).1
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨h (hXC.trans Set.sdiff_subset) ⟨x₀, hx₀⟩ ⟨b, hb_ne, hbX⟩,
      fun hs ↦ hb_ne (le_bot_iff.mp ((hbX x₀ hx₀).trans (hs ▸ le_sSup hx₀)))⟩

/-- Condition `(CL2)` on `C \ {⊥}` is equivalent to `(CL2)` on `C`. -/
@[simp, grind =] theorem isCl2_diff_bot_iff {C : Set L} :
    IsCl2 (C \ {⊥}) ↔ IsCl2 C := by
  rw [isCl2_iff, isCl2_iff]
  refine ⟨fun h a ↦ let ⟨X, hXC, ha⟩ := h a; ⟨X, hXC.trans Set.sdiff_subset, ha⟩, fun h a ↦ ?_⟩
  obtain ⟨X, hXC, rfl⟩ := h a
  refine ⟨X \ {⊥}, Set.sdiff_subset_sdiff_left hXC, le_antisymm ?_ (sSup_le_sSup Set.sdiff_subset)⟩
  refine sSup_le fun x hx ↦ ?_
  classical
  by_cases hx0 : x = ⊥
  · subst hx0; exact bot_le
  · exact le_sSup ⟨hx, hx0⟩

/-- If `C : Set L` satisfies `(CL1)`, then `C \ {⊥}` is a subchainmail of `L`. -/
theorem IsCl1.isSubchainmail_diff_bot {C : Set L} (hC : IsCl1 C) :
    IsSubchainmail (C \ {⊥}) := by
  rw [isSubchainmail_iff_forall_isMail]
  intro M hM a ha
  obtain ⟨⟨m₀, hm₀⟩, b, hb⟩ := isMail_iff.mp hM
  have ha_eq : a = sSup ((↑) '' M : Set L) := ha.unique (isLUB_sSup _)
  rw [ha_eq]
  exact isCl1_iff.mp (isCl1_diff_bot_iff.mpr hC)
    (by rintro _ ⟨m, -, rfl⟩; exact m.2)
    ⟨m₀.1, m₀, hm₀, rfl⟩
    ⟨b.1, b.2.2, by rintro _ ⟨m, hmM, rfl⟩; exact hb m hmM⟩

/-- If `C : Set L` satisfies `(CL1)`, then `↥(C \ {⊥})` is a chainmail under the induced partial
order. -/
theorem IsCl1.isChainmail_diff_bot {C : Set L} (hC : IsCl1 C) :
    IsChainmail ↥(C \ {⊥}) :=
  hC.isSubchainmail_diff_bot.isChainmail

/-- The whole complete lattice `Set.univ : Set L` defines a connection in the sense of Serra. -/
theorem isSerraConnection_univ : IsSerraConnection (Set.univ : Set L) :=
  isSerraConnection_iff.mpr
    ⟨isCl0_iff.mpr trivial,
     isCl1_iff.mpr fun _ _ _ _ ↦ trivial,
     isCl2_iff.mpr fun a ↦ ⟨{a}, Set.subset_univ _, sSup_singleton.symm⟩⟩

/-- In any complete lattice `L`, the set `L⁺ = {x : L | x ≠ ⊥}` is a subchainmail of `L`. -/
theorem isSubchainmail_ne_bot : IsSubchainmail {x : L | x ≠ ⊥} := by
  have heq : {x : L | x ≠ ⊥} = (Set.univ : Set L) \ {⊥} := by
    ext x; simp
  rw [heq]
  exact (isSerraConnection_iff.mp isSerraConnection_univ).2.1.isSubchainmail_diff_bot

/-- In any complete lattice `L`, the poset `↥{x : L | x ≠ ⊥}` of non-bottom elements is a
chainmail. -/
instance instIsChainmailNeBot : IsChainmail ↥{x : L | x ≠ ⊥} :=
  isSubchainmail_ne_bot.isChainmail

/-- Condition `(CL1)` is equivalent to the interval-greatest condition `(CL1')` on any subset `C` of
a complete lattice `L`. -/
theorem isCl1_iff_isCl1Prime {C : Set L} : IsCl1 C ↔ IsCl1Prime C := by
  rw [isCl1_iff, isCl1Prime_iff]
  refine ⟨fun h1 x y _ hx_ne ⟨z₀, hz₀⟩ ↦ ?_, fun h1' X hXC ⟨z₀, hz₀⟩ ⟨x, hx_ne, hxX⟩ ↦ ?_⟩
  · let S : Set L := Set.Icc x y ∩ C
    have hSC : S ⊆ C := Set.inter_subset_right
    have hsSup_mem : sSup S ∈ C :=
      h1 hSC ⟨z₀, hz₀⟩ ⟨x, hx_ne, fun z hz ↦ hz.1.1⟩
    have hx_le : x ≤ sSup S := hz₀.1.1.trans (le_sSup hz₀)
    have hsSup_le : sSup S ≤ y := sSup_le fun z hz ↦ hz.1.2
    exact ⟨sSup S, ⟨⟨hx_le, hsSup_le⟩, hsSup_mem⟩, fun z hz ↦ le_sSup hz⟩
  · have hxy : x ≤ sSup X := (hxX z₀ hz₀).trans (le_sSup hz₀)
    have hz₀_mem : z₀ ∈ Set.Icc x (sSup X) ∩ C := ⟨⟨hxX z₀ hz₀, le_sSup hz₀⟩, hXC hz₀⟩
    obtain ⟨m, ⟨⟨-, hm_le⟩, hmC⟩, hm_ub⟩ := h1' hxy hx_ne ⟨z₀, hz₀_mem⟩
    have hsSup_le : sSup X ≤ m := sSup_le fun z hz ↦ hm_ub ⟨⟨hxX z hz, le_sSup hz⟩, hXC hz⟩
    exact le_antisymm hsSup_le hm_le ▸ hmC

/-- In a typical connectivity `C`, the bottom element `⊥` does not belong to `C`. -/
theorem IsTypicalConnectivity.bot_notMem {C : Set L} (hC : IsTypicalConnectivity C) :
    (⊥ : L) ∉ C :=
  fun hb ↦ (isTypicalConnectivity_iff.mp hC).2 (isCl0_iff.mpr hb)

/-- Every element of a typical connectivity `C` is non-bottom. -/
theorem IsTypicalConnectivity.ne_bot_of_mem {C : Set L} (hC : IsTypicalConnectivity C)
    {c : L} (hc : c ∈ C) : c ≠ ⊥ :=
  fun h ↦ hC.bot_notMem (h ▸ hc)

/-- Every typical connectivity `C` in `L` is a subchainmail of `L`. -/
theorem IsTypicalConnectivity.isSubchainmail {C : Set L} (hC : IsTypicalConnectivity C) :
    IsSubchainmail C := by
  have heq : C \ {⊥} = C := Set.sdiff_singleton_eq_self hC.bot_notMem
  exact heq ▸ (isTypicalConnectivity_iff.mp hC).1.isSubchainmail_diff_bot

/-- Every typical connectivity `C` in `L` forms a chainmail `↥C` under the induced partial order. -/
theorem IsTypicalConnectivity.isChainmail {C : Set L} (hC : IsTypicalConnectivity C) :
    IsChainmail ↥C :=
  hC.isSubchainmail.isChainmail

private lemma sSup_mem_of_ne_bot_chain {C : Set L} (h1 : IsCl1 C) :
    ∀ {l : List ↥{x : L | x ≠ ⊥}}, l ≠ [] → (∀ z ∈ l, (z : L) ∈ C) →
      l.IsChain (fun a b ↦ IsMail ({a, b} : Set ↥{x : L | x ≠ ⊥})) →
      sSup ((↑) '' {z : ↥{x : L | x ≠ ⊥} | z ∈ l} : Set L) ∈ C
  | [], hne, _, _ => absurd rfl hne
  | [x], _, hmem, _ => by
    have himg : ((↑) '' {z : ↥{x : L | x ≠ ⊥} | z ∈ [x]} : Set L) = {(x : L)} := by
      ext w; simp
    rw [himg, sSup_singleton]
    exact hmem x List.mem_cons_self
  | x :: y :: t, _, hmem, hch => by
    obtain ⟨hxy, hyt⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨q, hqx, hqy⟩ := isMail_pair_iff.mp hxy
    let u : L := sSup {(x : L), (y : L)}
    have huC : u ∈ C := isCl1_iff.mp h1
      (Set.pair_subset (hmem x List.mem_cons_self)
        (hmem y (List.mem_cons_of_mem x List.mem_cons_self)))
      ⟨x.1, Or.inl rfl⟩
      ⟨q.1, q.2, fun w hw ↦ hw.elim (fun hwx ↦ hwx ▸ hqx) fun hwy ↦
        (Set.mem_singleton_iff.mp hwy) ▸ hqy⟩
    let v : L := sSup ((↑) '' {z : ↥{x : L | x ≠ ⊥} | z ∈ y :: t} : Set L)
    have hvC : v ∈ C := sSup_mem_of_ne_bot_chain h1 (List.cons_ne_nil y t)
      (fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)) hyt
    have hyu : (y : L) ≤ u := le_sSup (Or.inr rfl)
    have hyv : (y : L) ≤ v := le_sSup ⟨y, List.mem_cons_self, rfl⟩
    have huvC : sSup {u, v} ∈ C := isCl1_iff.mp h1 (Set.pair_subset huC hvC) ⟨u, Or.inl rfl⟩
      ⟨y.1, y.2, fun w hw ↦ hw.elim (fun hwu ↦ hwu ▸ hyu) fun hwv ↦
        (Set.mem_singleton_iff.mp hwv) ▸ hyv⟩
    have heq : sSup ((↑) '' {z : ↥{x : L | x ≠ ⊥} | z ∈ x :: y :: t} : Set L) = sSup {u, v} := by
      refine le_antisymm ?_ ?_
      · refine sSup_le ?_
        rintro _ ⟨z, hz, rfl⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact (le_sSup (Or.inl rfl) : (z : L) ≤ u).trans (le_sSup (Or.inl rfl))
        · exact (le_sSup ⟨z, hzt, rfl⟩ : (z : L) ≤ v).trans (le_sSup (Or.inr rfl))
      · refine sSup_le ?_
        rintro w (rfl | hwv)
        · refine sSup_le ?_
          rintro _ (rfl | hwy)
          · exact le_sSup ⟨x, List.mem_cons_self, rfl⟩
          · cases Set.mem_singleton_iff.mp hwy
            exact le_sSup ⟨y, List.mem_cons_of_mem x List.mem_cons_self, rfl⟩
        · cases Set.mem_singleton_iff.mp hwv
          refine sSup_le ?_
          rintro _ ⟨z, hzt, rfl⟩
          exact le_sSup ⟨z, List.mem_cons_of_mem x hzt, rfl⟩
    exact heq ▸ huvC

/-- In a typical connectivity lattice `(L, C)`, the supremum in `L` of any `L⁺`-mail-connected set
`M : Set ↥{x : L | x ≠ ⊥}` of connected elements belongs to `C`. -/
theorem IsTypicalConnectivity.sSup_mem_of_isMailConnected_ne_bot {C : Set L}
    (hC : IsTypicalConnectivity C) {M : Set ↥{x : L | x ≠ ⊥}}
    (hMC : ((↑) '' M : Set L) ⊆ C) (hM : IsMailConnected M) :
    sSup ((↑) '' M : Set L) ∈ C := by
  have h1 : IsCl1 C := (isTypicalConnectivity_iff.mp hC).1
  obtain ⟨⟨c, hcM⟩, hpath⟩ := isMailConnected_iff.mp hM
  let T : Set L := {u : L | ∃ d ∈ M, ∃ l : List ↥{x : L | x ≠ ⊥},
    IsMailPath M c d l ∧ u = sSup ((↑) '' {z : ↥{x : L | x ≠ ⊥} | z ∈ l} : Set L)}
  have hTC : T ⊆ C := by
    rintro _ ⟨_, -, l, hl, rfl⟩
    obtain ⟨hne, hmem, -, -, hch⟩ := isMailPath_iff.mp hl
    exact sSup_mem_of_ne_bot_chain h1 hne (fun z hz ↦ hMC ⟨z, hmem z hz, rfl⟩) hch
  obtain ⟨l₀, hl₀⟩ := (mailJoinedIn_def M c c).mp (MailJoinedIn.refl hcM)
  have hT_ne : T.Nonempty := ⟨_, c, hcM, l₀, hl₀, rfl⟩
  have hcT : ∀ u ∈ T, (c : L) ≤ u := by
    rintro _ ⟨_, -, l, hl, rfl⟩
    exact le_sSup ⟨c, List.mem_of_head? (isMailPath_iff.mp hl).2.2.1, rfl⟩
  have hsSupT : sSup T ∈ C := isCl1_iff.mp h1 hTC hT_ne ⟨c.1, c.2, hcT⟩
  have heq : sSup ((↑) '' M : Set L) = sSup T := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨d, hdM, rfl⟩
      obtain ⟨l, hl⟩ := (mailJoinedIn_def M c d).mp (hpath hcM hdM)
      have hdl : d ∈ l := List.mem_of_getLast? (isMailPath_iff.mp hl).2.2.2.1
      have hd_le : (d : L) ≤ sSup ((↑) '' {z : ↥{x : L | x ≠ ⊥} | z ∈ l} : Set L) :=
        le_sSup ⟨d, hdl, rfl⟩
      exact hd_le.trans (le_sSup ⟨d, hdM, l, hl, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨_, -, l, hl, rfl⟩
      refine sSup_le ?_
      rintro _ ⟨z, hzl, rfl⟩
      exact le_sSup ⟨z, (isMailPath_iff.mp hl).2.1 z hzl, rfl⟩
  exact heq ▸ hsSupT

/-- If `S ⊆ C` has an `L⁺`-mail-connected preimage in `↥{x : L | x ≠ ⊥}` for a typical
connectivity `C`, then `sSup S ∈ C`. -/
theorem IsTypicalConnectivity.sSup_mem_of_preimage_ne_bot {C : Set L}
    (hC : IsTypicalConnectivity C) {S : Set L} (hSC : S ⊆ C)
    (hS : IsMailConnected (Subtype.val ⁻¹' S : Set ↥{x : L | x ≠ ⊥})) :
    sSup S ∈ C := by
  have himg : ((↑) '' (Subtype.val ⁻¹' S : Set ↥{x : L | x ≠ ⊥}) : Set L) = S := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_ofPred_eq,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hC.ne_bot_of_mem (hSC hy), hy⟩⟩
  have hMC : ((↑) '' (Subtype.val ⁻¹' S : Set ↥{x : L | x ≠ ⊥}) : Set L) ⊆ C := by
    rwa [himg]
  have hmem := hC.sSup_mem_of_isMailConnected_ne_bot hMC hS
  rwa [himg] at hmem

/-- Every `C`-component of `x` in a typical connectivity lattice `(L, C)` is non-bottom. -/
theorem IsTypicalConnectivity.connComponents_subset_ne_bot {C : Set L}
    (hC : IsTypicalConnectivity C) (x : L) :
    connComponents C x ⊆ {y : L | y ≠ ⊥} :=
  fun _ hc ↦ hC.ne_bot_of_mem (connComponents_subset C x hc)

/-- For a typical connectivity `C` in `L`, the set `connComponents C x` of `C`-components of `x` is
totally mail-disconnected in `L⁺ = {y : L | y ≠ ⊥}`. -/
theorem IsTypicalConnectivity.isTotallyMailDisconnectedIn_ne_bot_connComponents {C : Set L}
    (hC : IsTypicalConnectivity C) (x : L) :
    IsTotallyMailDisconnectedIn {y : L | y ≠ ⊥} (connComponents C x) := by
  rw [isTotallyMailDisconnectedIn_iff]
  refine ⟨hC.connComponents_subset_ne_bot x, fun c₁ hc₁ c₂ hc₂ ⟨q, hq, hqc₁, hqc₂⟩ ↦ ?_⟩
  have h1 : IsCl1 C := (isTypicalConnectivity_iff.mp hC).1
  have hm₁ := mem_connComponents_iff.mp hc₁
  have hm₂ := mem_connComponents_iff.mp hc₂
  have hu_mem : sSup {c₁, c₂} ∈ C := isCl1_iff.mp h1
    (Set.pair_subset hm₁.prop.1 hm₂.prop.1) ⟨c₁, Or.inl rfl⟩
    ⟨q, hq, fun z hz ↦ hz.elim (fun hzc₁ ↦ hzc₁ ▸ hqc₁) fun hzc₂ ↦
      (Set.mem_singleton_iff.mp hzc₂) ▸ hqc₂⟩
  have hu_le : sSup {c₁, c₂} ≤ x := sSup_le fun z hz ↦
    hz.elim (fun hzc₁ ↦ hzc₁ ▸ hm₁.prop.2) fun hzc₂ ↦ (Set.mem_singleton_iff.mp hzc₂) ▸ hm₂.prop.2
  have hc₁_eq : c₁ = sSup {c₁, c₂} :=
    le_antisymm (le_sSup (Or.inl rfl)) (hm₁.2 ⟨hu_mem, hu_le⟩ (le_sSup (Or.inl rfl)))
  have hc₂_eq : c₂ = sSup {c₁, c₂} :=
    le_antisymm (le_sSup (Or.inr rfl)) (hm₂.2 ⟨hu_mem, hu_le⟩ (le_sSup (Or.inr rfl)))
  exact hc₁_eq.trans hc₂_eq.symm

/-- For a typical connectivity `C` in `L`, `connComponents C x` is totally mail-disconnected in
`C`. -/
theorem IsTypicalConnectivity.isTotallyMailDisconnectedIn_connComponents {C : Set L}
    (hC : IsTypicalConnectivity C) (x : L) :
    IsTotallyMailDisconnectedIn C (connComponents C x) := by
  rw [isTotallyMailDisconnectedIn_iff]
  refine ⟨connComponents_subset C x, fun c₁ hc₁ c₂ hc₂ ⟨q, hqC, hqc₁, hqc₂⟩ ↦ ?_⟩
  exact (isTotallyMailDisconnectedIn_iff.mp
    (hC.isTotallyMailDisconnectedIn_ne_bot_connComponents x)).2 hc₁ hc₂
      ⟨q, hC.ne_bot_of_mem hqC, hqc₁, hqc₂⟩

/-- For a typical connectivity `C` in `L`, the preimage of `connComponents C x` in `↥C` is totally
mail-disconnected. -/
theorem IsTypicalConnectivity.isTotallyMailDisconnected_preimage_connComponents {C : Set L}
    (hC : IsTypicalConnectivity C) (x : L) :
    IsTotallyMailDisconnected (Subtype.val ⁻¹' connComponents C x : Set ↥C) :=
  (isTotallyMailDisconnectedIn_iff_preimage.mp
    (hC.isTotallyMailDisconnectedIn_connComponents x)).2

/-- In a typical connectivity lattice `(L, C)`, every connected element `a ∈ C` with `a ≤ x` lies
below a unique `C`-component of `x`. -/
theorem IsTypicalConnectivity.existsUnique_connComponents_ge {C : Set L}
    (hC : IsTypicalConnectivity C) {a x : L} (ha : a ∈ C) (hax : a ≤ x) :
    ∃! c : L, c ∈ connComponents C x ∧ a ≤ c := by
  have h1' : IsCl1Prime C := isCl1_iff_isCl1Prime.mp (isTypicalConnectivity_iff.mp hC).1
  obtain ⟨c, ⟨⟨hac, hcx⟩, hcC⟩, hmax_Icc⟩ :=
    isCl1Prime_iff.mp h1' hax (hC.ne_bot_of_mem ha) ⟨a, ⟨le_rfl, hax⟩, ha⟩
  have hc_comp : c ∈ connComponents C x := mem_connComponents_iff.mpr
    ⟨⟨hcC, hcx⟩, fun d ⟨hdC, hdx⟩ hcd ↦ hmax_Icc ⟨⟨hac.trans hcd, hdx⟩, hdC⟩⟩
  refine ⟨c, ⟨hc_comp, hac⟩, fun c' ⟨hc'_comp, hac'⟩ ↦ ?_⟩
  exact (isTotallyMailDisconnectedIn_iff.mp
    (hC.isTotallyMailDisconnectedIn_ne_bot_connComponents x)).2 hc'_comp hc_comp
      ⟨a, hC.ne_bot_of_mem ha, hac', hac⟩

/-- In a typical connectivity lattice `(L, C)`, the suprema in `L` of the maximal
`L⁺`-mail-connected subsets of `{u : ↥{y : L | y ≠ ⊥} | (u : L) ∈ C ∧ (u : L) ≤ x}` coincide with
the `C`-components `connComponents C x`. -/
theorem IsTypicalConnectivity.sSup_maximal_isMailConnected_ne_bot_eq_connComponents {C : Set L}
    (hC : IsTypicalConnectivity C) (x : L) :
    {c : L | ∃ K : Set ↥{y : L | y ≠ ⊥},
      Maximal (fun M : Set ↥{y : L | y ≠ ⊥} ↦
        M ⊆ {u : ↥{y : L | y ≠ ⊥} | (u : L) ∈ C ∧ (u : L) ≤ x} ∧ IsMailConnected M) K ∧
      c = sSup ((↑) '' K : Set L)} = connComponents C x := by
  let downC : L → Set ↥{y : L | y ≠ ⊥} :=
    fun d ↦ {u : ↥{y : L | y ≠ ⊥} | (u : L) ∈ C ∧ (u : L) ≤ d}
  have hdown_conn : ∀ {d : L}, d ∈ C → IsMailConnected (downC d) := fun {d} hdC ↦ by
    let d' : ↥{y : L | y ≠ ⊥} := ⟨d, hC.ne_bot_of_mem hdC⟩
    have hd'_mem : d' ∈ downC d := ⟨hdC, le_rfl⟩
    have hjoin : ∀ u ∈ downC d, OrderJoinedIn (downC d) u d' := fun u hu ↦
      (orderJoinedIn_def (downC d) u d').mpr ⟨[u, d'], isOrderPath_iff.mpr
        ⟨List.cons_ne_nil u [d'], fun z hz ↦ (List.mem_cons.mp hz).elim
          (fun hzu ↦ hzu ▸ hu) fun hzd ↦ (List.mem_singleton.mp hzd) ▸ hd'_mem,
         rfl, rfl, List.isChain_pair.mpr (Or.inl hu.2)⟩⟩
    exact (isOrderConnected_iff.mpr ⟨⟨d', hd'_mem⟩,
      fun u hu v hv ↦ (hjoin u hu).trans (hjoin v hv).symm⟩).isMailConnected
  have hdown_sSup : ∀ {d : L}, d ∈ C → sSup ((↑) '' downC d : Set L) = d := fun {d} hdC ↦
    le_antisymm (sSup_le fun _ ⟨u, hu, hze⟩ ↦ hze ▸ hu.2)
      (le_sSup ⟨⟨d, hC.ne_bot_of_mem hdC⟩, ⟨hdC, le_rfl⟩, rfl⟩)
  ext c
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨K, hK_max, rfl⟩
    have hKC : ((↑) '' K : Set L) ⊆ C := by
      rintro _ ⟨u, huK, rfl⟩; exact (hK_max.prop.1 huK).1
    have hcC : sSup ((↑) '' K : Set L) ∈ C :=
      hC.sSup_mem_of_isMailConnected_ne_bot hKC hK_max.prop.2
    have hcx : sSup ((↑) '' K : Set L) ≤ x :=
      sSup_le fun _ ⟨u, huK, hze⟩ ↦ hze ▸ (hK_max.prop.1 huK).2
    have hK_sub : K ⊆ downC (sSup ((↑) '' K : Set L)) := fun u huK ↦
      ⟨(hK_max.prop.1 huK).1, le_sSup ⟨u, huK, rfl⟩⟩
    have hK_eq : K = downC (sSup ((↑) '' K : Set L)) :=
      Set.Subset.antisymm hK_sub (hK_max.2
        ⟨fun u hu ↦ ⟨hu.1, hu.2.trans hcx⟩, hdown_conn hcC⟩ hK_sub)
    refine mem_connComponents_iff.mpr ⟨⟨hcC, hcx⟩, fun d ⟨hdC, hdx⟩ hcd ↦ ?_⟩
    have hd_sub : downC d ⊆ K := hK_max.2
      ⟨fun u hu ↦ ⟨hu.1, hu.2.trans hdx⟩, hdown_conn hdC⟩
      (hK_eq ▸ fun u hu ↦ ⟨hu.1, hu.2.trans hcd⟩)
    have hd_mem : (⟨d, hC.ne_bot_of_mem hdC⟩ : ↥{y : L | y ≠ ⊥}) ∈
        downC (sSup ((↑) '' K : Set L)) := hK_eq ▸ hd_sub ⟨hdC, le_rfl⟩
    exact hd_mem.2
  · obtain ⟨⟨hcC, hcx⟩, hc_max⟩ := mem_connComponents_iff.mp hc
    refine ⟨downC c, ⟨⟨fun u hu ↦ ⟨hu.1, hu.2.trans hcx⟩, hdown_conn hcC⟩,
      fun M ⟨hMA, hM_conn⟩ hsub ↦ ?_⟩, (hdown_sSup hcC).symm⟩
    have hMC : ((↑) '' M : Set L) ⊆ C := by rintro _ ⟨u, huM, rfl⟩; exact (hMA huM).1
    have hdC : sSup ((↑) '' M : Set L) ∈ C := hC.sSup_mem_of_isMailConnected_ne_bot hMC hM_conn
    have hdx : sSup ((↑) '' M : Set L) ≤ x :=
      sSup_le fun _ ⟨u, huM, hze⟩ ↦ hze ▸ (hMA huM).2
    have hcd : c ≤ sSup ((↑) '' M : Set L) :=
      le_sSup ⟨⟨c, hC.ne_bot_of_mem hcC⟩, hsub ⟨hcC, le_rfl⟩, rfl⟩
    have hdc : sSup ((↑) '' M : Set L) ≤ c := hc_max ⟨hdC, hdx⟩ hcd
    exact fun u huM ↦
      ⟨(hMA huM).1, (le_sSup (s := ((↑) '' M : Set L)) ⟨u, huM, rfl⟩).trans hdc⟩

/-- Right Galois adjoint `L → Exterior ↥C` for a typical connectivity `C`, mapping each `x : L` to
its exterior element of `C`-components `connComponents C x`. -/
def IsTypicalConnectivity.typicalConnAdjRight {C : Set L} (hC : IsTypicalConnectivity C)
    (x : L) : Exterior ↥C :=
  Exterior.ofTotallyMailDisconnectedIn (hC.isTotallyMailDisconnectedIn_connComponents x)

lemma IsTypicalConnectivity.typicalConnAdjRight_def {C : Set L} (hC : IsTypicalConnectivity C)
    (x : L) :
    hC.typicalConnAdjRight x =
      Exterior.ofTotallyMailDisconnectedIn (hC.isTotallyMailDisconnectedIn_connComponents x) := rfl

@[simp, grind =] lemma IsTypicalConnectivity.mem_typicalConnAdjRight_iff {C : Set L}
    (hC : IsTypicalConnectivity C) {x : L} {c : ↥C} :
    c ∈ hC.typicalConnAdjRight x ↔ (c : L) ∈ connComponents C x :=
  Exterior.mem_ofTotallyMailDisconnectedIn_iff _ c

@[simp, grind =] lemma IsTypicalConnectivity.toAmbientSet_typicalConnAdjRight {C : Set L}
    (hC : IsTypicalConnectivity C) (x : L) :
    (hC.typicalConnAdjRight x).toAmbientSet = connComponents C x :=
  Exterior.toAmbientSet_ofTotallyMailDisconnectedIn _

/-- Galois connection `connAdjLeft C ⊣ hC.typicalConnAdjRight` between `Exterior ↥C` and `L` for any
typical connectivity `C` in `L`. -/
theorem IsTypicalConnectivity.typicalGaloisConnection {C : Set L}
    (hC : IsTypicalConnectivity C) :
    GaloisConnection (connAdjLeft C) hC.typicalConnAdjRight := by
  intro D x
  rw [connAdjLeft_def, Exterior.le_iff_toAmbientSet, hC.toAmbientSet_typicalConnAdjRight]
  refine ⟨fun h a ha ↦ ?_, fun h ↦ sSup_le fun a ha ↦ ?_⟩
  · obtain ⟨c, ⟨hc, hac⟩, -⟩ :=
      hC.existsUnique_connComponents_ge (D.toAmbientSet_subset ha) ((le_sSup ha).trans h)
    exact ⟨c, hc, hac⟩
  · obtain ⟨c, hc, hac⟩ := h a ha
    exact hac.trans (connComponents_le hc)

/-- In a typical connectivity lattice `(L, C)`, an element `x : L` coincides with its `C`-kernel
`connKernel C x = ⋁ 𝓒(x)` if and only if `x` is a supremum of elements of `C`. -/
theorem IsTypicalConnectivity.eq_connKernel_iff_exists_sSup {C : Set L}
    (hC : IsTypicalConnectivity C) {x : L} :
    x = connKernel C x ↔ ∃ X ⊆ C, x = sSup X := by
  refine ⟨fun hx ↦ ⟨connComponents C x, connComponents_subset C x, hx.trans (connKernel_def C x)⟩,
    ?_⟩
  rintro ⟨X, hXC, rfl⟩
  refine le_antisymm (sSup_le fun a ha ↦ ?_) (connKernel_le C (sSup X))
  obtain ⟨c, ⟨hc, hac⟩, -⟩ := hC.existsUnique_connComponents_ge (hXC ha) (le_sSup ha)
  rw [connKernel_def]
  exact hac.trans (le_sSup hc)

/-- Galois characterization of typical connectivity: if `connAdjLeft C` admits a right Galois
adjoint `R : L → Exterior ↥C` such that `(R x).toAmbientSet` is totally mail-disconnected in `L⁺`
for every `x : L`, then `(⊥ : L) ∉ C`, `C` is a typical connectivity in `L`, and
`(R x).toAmbientSet = connComponents C x` for every `x : L`. -/
theorem isTypicalConnectivity_of_galoisConnection {C : Set L} {R : L → Exterior ↥C}
    (hgc : GaloisConnection (connAdjLeft C) R)
    (hdis : ∀ x : L, IsTotallyMailDisconnectedIn {y : L | y ≠ ⊥} (R x).toAmbientSet) :
    (⊥ : L) ∉ C ∧ IsTypicalConnectivity C ∧ ∀ x : L, (R x).toAmbientSet = connComponents C x := by
  have hbot_notMem : (⊥ : L) ∉ C := fun hb ↦ by
    have hle_R : Exterior.singleton (⟨⊥, hb⟩ : ↥C) ≤ R ⊥ :=
      (hgc (Exterior.singleton (⟨⊥, hb⟩ : ↥C)) ⊥).mp (connAdjLeft_singleton C ⟨⊥, hb⟩).le
    have hmem_amb : (⊥ : L) ∈ (Exterior.singleton (⟨⊥, hb⟩ : ↥C)).toAmbientSet := by
      rw [Exterior.toAmbientSet_singleton]; exact Set.mem_singleton ⊥
    obtain ⟨y, hyR, -⟩ := Exterior.le_iff_toAmbientSet.mp hle_R ⊥ hmem_amb
    have hy_le : y ≤ ⊥ := (le_sSup hyR).trans (connAdjLeft_def C (R ⊥) ▸ hgc.l_u_le ⊥)
    have hy_eq : y = ⊥ := le_bot_iff.mp hy_le
    exact (isTotallyMailDisconnectedIn_iff.mp (hdis ⊥)).1 (hy_eq ▸ hyR) rfl
  have hcl1 : IsCl1 C := isCl1_iff.mpr fun X hXC ⟨x₀, hx₀⟩ ⟨b, hb_ne, hbX⟩ ↦ by
    have hex : ∀ x ∈ X, ∃ y ∈ (R (sSup X)).toAmbientSet, x ≤ y := fun x hx ↦ by
      have hle_R : Exterior.singleton (⟨x, hXC hx⟩ : ↥C) ≤ R (sSup X) :=
        (hgc (Exterior.singleton (⟨x, hXC hx⟩ : ↥C)) (sSup X)).mp
          ((connAdjLeft_singleton C ⟨x, hXC hx⟩).trans_le (le_sSup hx))
      have hmem_amb : x ∈ (Exterior.singleton (⟨x, hXC hx⟩ : ↥C)).toAmbientSet := by
        rw [Exterior.toAmbientSet_singleton]; exact Set.mem_singleton x
      exact Exterior.le_iff_toAmbientSet.mp hle_R x hmem_amb
    obtain ⟨y₀, hy₀R, hx₀y₀⟩ := hex x₀ hx₀
    have hupper : ∀ x ∈ X, x ≤ y₀ := fun x hx ↦ by
      obtain ⟨y, hyR, hxy⟩ := hex x hx
      have hy_eq : y = y₀ := (isTotallyMailDisconnectedIn_iff.mp (hdis (sSup X))).2 hyR hy₀R
        ⟨b, hb_ne, (hbX x hx).trans hxy, (hbX x₀ hx₀).trans hx₀y₀⟩
      exact hy_eq ▸ hxy
    have hsSup_le : sSup X ≤ y₀ := sSup_le hupper
    have hy₀_le : y₀ ≤ sSup X :=
      (le_sSup hy₀R).trans (connAdjLeft_def C (R (sSup X)) ▸ hgc.l_u_le (sSup X))
    exact le_antisymm hsSup_le hy₀_le ▸ (R (sSup X)).toAmbientSet_subset hy₀R
  have htyp : IsTypicalConnectivity C :=
    isTypicalConnectivity_iff.mpr ⟨hcl1, fun h0 ↦ hbot_notMem (isCl0_iff.mp h0)⟩
  refine ⟨hbot_notMem, htyp, fun x ↦ ?_⟩
  have hR_eq : R x = htyp.typicalConnAdjRight x := le_antisymm
    ((htyp.typicalGaloisConnection (R x) x).mp (hgc.l_u_le x))
    ((hgc (htyp.typicalConnAdjRight x) x).mp (htyp.typicalGaloisConnection.l_u_le x))
  rw [hR_eq, htyp.toAmbientSet_typicalConnAdjRight]

/-- Equivalence between `IsTypicalConnectivity C` and the existence of a right Galois adjoint
`R : L → Exterior ↥C` to `connAdjLeft C` whose images are totally mail-disconnected in `L⁺`. -/
theorem isTypicalConnectivity_iff_exists_galoisConnection {C : Set L} :
    IsTypicalConnectivity C ↔
      ∃ R : L → Exterior ↥C, GaloisConnection (connAdjLeft C) R ∧
        ∀ x : L, IsTotallyMailDisconnectedIn {y : L | y ≠ ⊥} (R x).toAmbientSet :=
  ⟨fun hC ↦ ⟨hC.typicalConnAdjRight, hC.typicalGaloisConnection,
      fun x ↦ by simpa using hC.isTotallyMailDisconnectedIn_ne_bot_connComponents x⟩,
   fun ⟨_, hgc, hdis⟩ ↦ (isTypicalConnectivity_of_galoisConnection hgc hdis).2.1⟩

/-- A subset `C` of a complete lattice `L` is a Serra connectivity if and only if `C` is a typical
connectivity in which every element coincides with its `C`-kernel. -/
theorem isSerraConnectivity_iff_isTypicalConnectivity_and_forall_eq_connKernel {C : Set L} :
    IsSerraConnectivity C ↔ IsTypicalConnectivity C ∧ ∀ x : L, x = connKernel C x := by
  rw [isSerraConnectivity_iff, isCl2_iff]
  exact and_congr_right fun hC ↦ forall_congr' fun _ ↦ hC.eq_connKernel_iff_exists_sSup.symm

/-- A subset `C` of a complete lattice `L` is a connection in the sense of Serra if and only if
`(⊥ : L) ∈ C` and `C \ {⊥}` is a Serra connectivity in `L`. -/
theorem isSerraConnection_iff_bot_mem_and_isSerraConnectivity_diff_bot {C : Set L} :
    IsSerraConnection C ↔ (⊥ : L) ∈ C ∧ IsSerraConnectivity (C \ {⊥}) := by
  simp [isSerraConnection_iff, isSerraConnectivity_iff, isTypicalConnectivity_iff]

end TypicalAndSerraConnectivity

end Papers.arxiv_2501_19226
