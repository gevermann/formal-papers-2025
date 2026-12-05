module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import Papers.arxiv_2503_11907.TreeWinningCriterion
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# MBD Dominator-Critical Graphs and Trees

Formalization of Section 6.2 (`\label{obs:D-critical}`, `\label{prop:D-critical-tree}`, and the
concrete MBD Dominator-critical tree witnesses) of `arXiv:2503.11907v1` (*Criticality for
Maker-Breaker domination games with predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi
Klavžar, and Miloš Stojaković), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».not_isMBDDominatorCritical_of_ssubset`,
  `Papers.«arxiv-2503.11907».not_isMBDDominatorCritical_of_ssuperset`,
  `Papers.«arxiv-2503.11907».exists_isMBDDominatorCritical_iff_stallerWins_empty`:
  antichain/non-extendability and existence characterization for `IsMBDDominatorCritical`
  (Observation 6.4).
- `Papers.«arxiv-2503.11907».treeSubstructureHypergraph`,
  `Papers.«arxiv-2503.11907».isMBDDominatorCritical_tree_iff`: the substructure hypergraph
  `𝒳_T` and minimal-transversal characterization of MBD Dominator-critical trees
  (Proposition 6.5).
- `Papers.«arxiv-2503.11907».starFourSubdividedTwice`,
  `Papers.«arxiv-2503.11907».isTree_starFourSubdividedTwice`,
  `Papers.«arxiv-2503.11907».isMBDDominatorCritical_starFourSubdividedTwice`:
  the 4-leaf twice-subdivided star `R` with `{ℓ₁, ℓ₂, ℓ₃}` predominated.
- `Papers.«arxiv-2503.11907».figTree`, `Papers.«arxiv-2503.11907».isTree_figTree`,
  `Papers.«arxiv-2503.11907».isMBDDominatorCritical_figTree`: the 13-vertex tree from
  `fig:D-critical` with `{v6, v9, v14}` predominated.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `main.tex:1054`: `starFourSubdividedTwice`, `isMBDDominatorCritical_starFourSubdividedTwice`.
  - `\label{fig:D-critical}` (`main.tex:437-496`, `1058-1178`): `figTree`,
    `isMBDDominatorCritical_figTree`.
  - `\label{obs:D-critical}` (`main.tex:1181-1187`):
    `not_isMBDDominatorCritical_of_ssubset`, `not_isMBDDominatorCritical_of_ssuperset`,
    `exists_isMBDDominatorCritical_iff_stallerWins_empty`.
  - `\label{prop:D-critical-tree}` (`main.tex:1189-1205`):
    `treeSubstructureHypergraph`, `isMBDDominatorCritical_tree_iff`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

/-! ### 1. General Properties of MBD Dominator-Criticality (Observation 6.4) -/

section ObservationDCritical
variable {V : Type*}

/-- **Observation 6.4 (`obs:D-critical`) (i, subset)**: If `(G, D)` is MBD Dominator-critical
and `D' ⊂ D`, then `(G, D')` is not MBD Dominator-critical. -/
theorem not_isMBDDominatorCritical_of_ssubset {G : SimpleGraph V} {D' D : Set V}
    (hCrit : IsMBDDominatorCritical G D) (hSub : D' ⊂ D) : ¬ IsMBDDominatorCritical G D' := by
  rw [isMBDDominatorCritical_iff] at hCrit
  obtain ⟨_, _, hSt⟩ := hCrit
  obtain ⟨v, hvD, hvD'⟩ := Set.exists_of_ssubset hSub
  have hSubDiff : D' ⊆ D \ {v} := fun u hu ↦ ⟨hSub.subset hu, fun heq ↦ hvD' (heq ▸ hu)⟩
  have hSt' : StallerWins G D' := (hSt v hvD).anti_predominated hSubDiff
  intro hCrit'
  exact hSt'.not_dominatorWins (isMBDDominatorCritical_iff.mp hCrit').2.1

/-- **Observation 6.4 (`obs:D-critical`) (i, superset)**: If `(G, D)` is MBD Dominator-critical
and `D ⊂ D''`, then `(G, D'')` is not MBD Dominator-critical. -/
theorem not_isMBDDominatorCritical_of_ssuperset [Finite V] {G : SimpleGraph V} {D D'' : Set V}
    (hCrit : IsMBDDominatorCritical G D) (hSup : D ⊂ D'') : ¬ IsMBDDominatorCritical G D'' := by
  rw [isMBDDominatorCritical_iff] at hCrit
  obtain ⟨_, hDom, _⟩ := hCrit
  obtain ⟨v, hvD'', hvD⟩ := Set.exists_of_ssubset hSup
  have hSubDiff : D ⊆ D'' \ {v} := fun u hu ↦ ⟨hSup.subset hu, fun heq ↦ hvD (heq ▸ hu)⟩
  have hDom' : DominatorWins G (D'' \ {v}) := hDom.mono_predominated hSubDiff
  intro hCrit''
  exact ((isMBDDominatorCritical_iff.mp hCrit'').2.2 v hvD'').not_dominatorWins hDom'

/-- **Observation 6.4 (`obs:D-critical`) (ii)**: On a finite graph `G`, there exists `D` making
`(G, D)` MBD Dominator-critical if and only if Staller wins the unpredominated game on `G`. -/
theorem exists_isMBDDominatorCritical_iff_stallerWins_empty [Finite V] {G : SimpleGraph V} :
    (∃ D, IsMBDDominatorCritical G D) ↔ StallerWins G ∅ := by
  constructor
  · rintro ⟨D, hCrit⟩
    obtain ⟨⟨v, hvD⟩, _, hSt⟩ := isMBDDominatorCritical_iff.mp hCrit
    exact (hSt v hvD).anti_predominated (Set.empty_subset _)
  · intro hSt
    have hFin : {S : Set V | DominatorWins G S}.Finite := Set.toFinite _
    obtain ⟨D, hMin⟩ := hFin.exists_minimal ⟨Set.univ, dominatorWins_univ G⟩
    have hDom : DominatorWins G D := hMin.prop
    have hNE : D.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      exact hSt.not_dominatorWins hDom
    refine ⟨D, isMBDDominatorCritical_iff.mpr ⟨hNE, hDom, fun v hv ↦ ?_⟩⟩
    rw [stallerWins_iff_not_dominatorWins]
    intro hDomDiff
    have hEq := hMin.eq_of_le hDomDiff Set.sdiff_subset
    have hMem : v ∈ D \ {v} := by rw [hEq]; exact hv
    exact hMem.2 rfl

end ObservationDCritical

/-! ### 2. The Substructure Hypergraph `𝒳_T` and Proposition 6.5 -/

section PropositionDCriticalTree
variable {V : Type*}

/-- The substructure hypergraph `𝒳_G` on vertex set `Set.univ` whose hyperedges are the
fixed-degree (black) vertex sets `X(F)` of substructures `(F, X)` in `G`. -/
def treeSubstructureHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {X : Set V | ∃ F : G.Subgraph, IsTreeSubstructure G F X}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma treeSubstructureHypergraph_def (G : SimpleGraph V) :
    treeSubstructureHypergraph G =
      ⟨Set.univ, {X : Set V | ∃ F : G.Subgraph, IsTreeSubstructure G F X},
        fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp] theorem treeSubstructureHypergraph_vertexSet (G : SimpleGraph V) :
    V(treeSubstructureHypergraph G) = Set.univ := by rfl

@[simp, grind =] theorem mem_treeSubstructureHypergraph_edgeSet_iff {G : SimpleGraph V}
    {X : Set V} :
    X ∈ E(treeSubstructureHypergraph G) ↔ ∃ F : G.Subgraph, IsTreeSubstructure G F X := by rfl

private lemma isVertexCover_treeSubstructureHypergraph_iff_dominatorWins [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Set V} :
    (treeSubstructureHypergraph T).IsVertexCover D ↔ DominatorWins T D := by
  rw [Hypergraph.isVertexCover_iff, dominatorWins_iff_not_stallerWins, stallerWins_tree_iff hT]
  push Not
  constructor
  · intro h F X hSub
    rw [Set.not_disjoint_iff_nonempty_inter]
    exact h X ⟨F, hSub⟩
  · rintro h X ⟨F, hSub⟩
    exact Set.not_disjoint_iff_nonempty_inter.mp (h F X hSub)

/-- **Proposition 6.5 (`prop:D-critical-tree`)**: A finite predominated tree `(T, D)` is MBD
Dominator-critical if and only if `𝒳_T` has at least one hyperedge and `D` is a minimal
transversal (`IsMinimalVertexCover`) of `𝒳_T`. -/
theorem isMBDDominatorCritical_tree_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} :
    IsMBDDominatorCritical T D ↔
      E(treeSubstructureHypergraph T).Nonempty ∧
        (treeSubstructureHypergraph T).IsMinimalVertexCover D := by
  rw [isMBDDominatorCritical_iff, Hypergraph.isMinimalVertexCover_iff]
  constructor
  · rintro ⟨⟨v, hvD⟩, hDom, hSt⟩
    have hSt' := hSt v hvD
    rw [stallerWins_tree_iff hT] at hSt'
    obtain ⟨F, X, hSub, _⟩ := hSt'
    refine ⟨⟨X, F, hSub⟩,
      (isVertexCover_treeSubstructureHypergraph_iff_dominatorWins hT).mpr hDom, ?_⟩
    intro T' hCover hSubT'
    by_contra hNe
    have hSSub : T' ⊂ D := ssubset_iff_subset_ne.mpr ⟨hSubT', fun h ↦ hNe h.symm⟩
    obtain ⟨w, hwD, hwT'⟩ := Set.exists_of_ssubset hSSub
    have hDomT' : DominatorWins T T' :=
      (isVertexCover_treeSubstructureHypergraph_iff_dominatorWins hT).mp hCover
    have hDomDiff : DominatorWins T (D \ {w}) :=
      hDomT'.mono_predominated fun u hu ↦ ⟨hSubT' hu, fun heq ↦ hwT' (heq ▸ hu)⟩
    exact (hSt w hwD).not_dominatorWins hDomDiff
  · rintro ⟨⟨X, hX⟩, hCover, hMin⟩
    obtain ⟨x, _, hxD⟩ := (Hypergraph.isVertexCover_iff.mp hCover) X hX
    refine ⟨⟨x, hxD⟩,
      (isVertexCover_treeSubstructureHypergraph_iff_dominatorWins hT).mp hCover, fun v hvD ↦ ?_⟩
    rw [stallerWins_iff_not_dominatorWins,
      ← isVertexCover_treeSubstructureHypergraph_iff_dominatorWins hT]
    intro hCoverDiff
    have hEq := hMin hCoverDiff Set.sdiff_subset
    have hMem : v ∈ D \ {v} := by rw [← hEq]; exact hvD
    exact hMem.2 rfl

end PropositionDCriticalTree

/-! ### 3. Tree and Substructure Witness Helpers -/

section WitnessHelpers
universe u

private lemma isTree_of_parent_depth {V : Type*} (root : V) (parent : V → V) (depth : V → ℕ)
    {G : SimpleGraph V} (hRoot : parent root = root)
    (hDep : ∀ v, v ≠ root → depth (parent v) < depth v)
    (hAdj : ∀ u v, G.Adj u v ↔ (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)) :
    G.IsTree := by
  have hReachRoot : ∀ n v, depth v ≤ n → G.Reachable v root := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hvr : v = root
      · rw [hvr]
      · have hlt := hDep v hvr
        omega
    | succ n ih =>
      intro v hv
      by_cases hvr : v = root
      · rw [hvr]
      · have hstep : G.Adj v (parent v) := (hAdj v (parent v)).mpr (Or.inl ⟨hvr, rfl⟩)
        have hlt := hDep v hvr
        exact hstep.reachable.trans (ih (parent v) (by omega))
  have : Nonempty V := ⟨root⟩
  have hConn : G.Connected :=
    ⟨fun u v ↦ (hReachRoot _ u le_rfl).trans (hReachRoot _ v le_rfl).symm⟩
  have hDepLe : ∀ k x, depth (parent^[k] x) ≤ depth x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply']
      by_cases hxr : parent^[k] x = root
      · rw [hxr, hRoot]; exact (hxr ▸ ih x)
      · exact (hDep _ hxr).le.trans (ih x)
  have hAcyc : G.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    suffices hBridge : ∀ v, v ≠ root → G.IsBridge s(v, parent v) by
      rcases (hAdj a b).mp hab with ⟨har, rfl⟩ | ⟨hbr, rfl⟩
      · exact hBridge a har
      · rw [Sym2.eq_swap]; exact hBridge b hbr
    intro v hvr
    rw [isBridge_iff]
    rintro ⟨p⟩
    let P : V → Prop := fun w ↦ ∃ k : ℕ, parent^[k] w = v
    have hPstep : ∀ {c d : V},
        (G.deleteEdges {s(v, parent v)}).Adj c d → P c → P d := by
      intro c d hcd ⟨k, hk⟩
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hcd
      rcases (hAdj c d).mp hcd.1 with ⟨_, hpc⟩ | ⟨_, hpd⟩
      · have hcv : c ≠ v := fun hEq ↦ by
          subst hEq; rw [hpc] at hcd; exact hcd.2 rfl
        cases k with
        | zero => exact False.elim (hcv hk)
        | succ m =>
          rw [Function.iterate_succ_apply, hpc] at hk
          exact ⟨m, hk⟩
      · rw [← hpd] at hk
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    have hPwalk : ∀ {c d : V} (q : (G.deleteEdges {s(v, parent v)}).Walk c d), P c → P d := by
      intro c d q
      induction q with
      | nil => exact id
      | cons hcd _ ih => exact fun h ↦ ih (hPstep hcd h)
    obtain ⟨k, hk⟩ := hPwalk p ⟨0, rfl⟩
    have hle := hDepLe k (parent v)
    have hlt := hDep v hvr
    rw [hk] at hle
    omega
  exact ⟨hConn, hAcyc⟩

private lemma IsTreeSubstructure.ncard_neighborSet_eq_two_of_notMem {V : Type*}
    {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (hSub : IsTreeSubstructure G F X) {v : V} (hvF : v ∈ F.verts) (hvX : v ∉ X) :
    (F.neighborSet v).ncard = 2 := by
  have hInS := (isTreeSubstructure_iff.mp hSub).2.1
  have hDeg := hInS.nonempty_and_bipartite_and_deg_two.2.2 ⟨v, hvF⟩ hvX
  have hEq : Subtype.val '' F.coe.neighborSet ⟨v, hvF⟩ = F.neighborSet v := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj,
      SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun ⟨_, h, hw⟩ ↦ hw ▸ h, fun hw ↦ ⟨⟨w, F.edge_vert hw.symm⟩, hw, rfl⟩⟩
  rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hDeg

private lemma IsTreeSubstructure.notMem_verts_of_ncard_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (hSub : IsTreeSubstructure G F X) {v : V}
    (hDeg : (G.neighborSet v).ncard = 1) (hvX : v ∉ X) : v ∉ F.verts := by
  intro hvF
  have h2 := hSub.ncard_neighborSet_eq_two_of_notMem hvF hvX
  have hLe := Set.ncard_le_ncard (F.neighborSet_subset v) (Set.toFinite _)
  omega

private lemma IsTreeSubstructure.notMem_X_of_adj_ncard_eq_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (hSub : IsTreeSubstructure G F X) {u w : V} (hadj : G.Adj u w)
    (hDeg : (G.neighborSet w).ncard = 1) : u ∉ X := by
  intro huX
  have hwF : w ∈ F.neighborSet u := (hSub.neighborSet_eq huX).symm ▸ hadj
  have hwV : w ∈ F.verts := F.edge_vert hwF.symm
  have hBip := (isTreeSubstructure_iff.mp hSub).2.1.nonempty_and_bipartite_and_deg_two.2.1
  have huF : u ∈ F.verts := (isTreeSubstructure_iff.mp hSub).1 huX
  have hwX : w ∉ X := by
    rcases hBip.2 (show F.coe.Adj ⟨u, huF⟩ ⟨w, hwV⟩ from hwF) with ⟨_, hw⟩ | ⟨hu, _⟩
    · exact hw
    · exact False.elim (hu huX)
  exact hSub.notMem_verts_of_ncard_eq_one hDeg hwX hwV

private lemma IsTreeSubstructure.notMem_verts_of_ncard_eq_two_adj_notMem {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (hSub : IsTreeSubstructure G F X) {v w : V}
    (hDeg : (G.neighborSet v).ncard = 2) (hadj : G.Adj v w) (hwF : w ∉ F.verts) :
    v ∉ F.verts := by
  intro hvF
  have hF2 : (F.neighborSet v).ncard = 2 := by
    by_cases hvX : v ∈ X
    · exact (isTreeSubstructure_iff.mp hSub).2.2 v hvX |>.symm.trans hDeg
    · exact hSub.ncard_neighborSet_eq_two_of_notMem hvF hvX
  have hEq : F.neighborSet v = G.neighborSet v :=
    Set.eq_of_subset_of_ncard_le (F.neighborSet_subset v) (by omega) (Set.toFinite _)
  have hwMem : w ∈ F.neighborSet v := hEq.symm ▸ hadj
  exact hwF (F.edge_vert hwMem.symm)

private lemma IsTreeSubstructure.notMem_verts_of_notMem_X {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : G.Subgraph} {X : Set V}
    (hSub : IsTreeSubstructure G F X) {v : V} (hvX : v ∉ X)
    (hSubS : {w : V | G.Adj v w ∧ w ∈ X}.Subsingleton) : v ∉ F.verts := by
  intro hvF
  have h2 := hSub.ncard_neighborSet_eq_two_of_notMem hvF hvX
  have hBip := (isTreeSubstructure_iff.mp hSub).2.1.nonempty_and_bipartite_and_deg_two.2.1
  have hSubN : F.neighborSet v ⊆ {w : V | G.Adj v w ∧ w ∈ X} := by
    intro w hw
    refine ⟨F.neighborSet_subset v hw, ?_⟩
    rcases hBip.2 (show F.coe.Adj ⟨v, hvF⟩ ⟨w, F.edge_vert hw.symm⟩ from hw) with
      ⟨hv', _⟩ | ⟨_, hw'⟩
    · exact False.elim (hvX hv')
    · exact hw'
  have hLe : (F.neighborSet v).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr (hSubS.anti hSubN)
  omega

private lemma IsTreeSubstructure.notMem_X_of_adj_notMem_verts {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : G.Subgraph} {X : Set V} (hSub : IsTreeSubstructure G F X)
    {u w : V} (hadj : G.Adj u w) (hwF : w ∉ F.verts) : u ∉ X := by
  intro huX
  have hw : w ∈ F.neighborSet u := (hSub.neighborSet_eq huX).symm ▸ hadj
  exact hwF (F.edge_vert hw.symm)

private lemma isTreeSubstructure_induce_of_fin
    {V W : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {T₀ : SimpleGraph W} (hT₀ : T₀.IsTree) (S X : Finset V) (toV : W ⊕ T₀.edgeSet → V)
    (invV : V → W ⊕ T₀.edgeSet)
    (hXS : X ⊆ S) (hMem : ∀ x, toV x ∈ S) (hLeft : ∀ x, invV (toV x) = x)
    (hRight : ∀ y ∈ S, toV (invV y) = y)
    (hAdjInlInr : ∀ (w : W) (ed : T₀.edgeSet),
      w ∈ (ed : Sym2 W) ↔ G.Adj (toV (.inl w)) (toV (.inr ed)))
    (hAdjInlInl : ∀ (w₁ w₂ : W), ¬ G.Adj (toV (.inl w₁)) (toV (.inl w₂)))
    (hAdjInrInr : ∀ (e₁ e₂ : T₀.edgeSet), ¬ G.Adj (toV (.inr e₁)) (toV (.inr e₂)))
    (hBlack : ∀ y ∈ S, y ∈ X ↔ ∃ w : W, toV (.inl w) = y)
    (hDeg : ∀ v ∈ X,
      (Finset.univ.filter (G.Adj v)).card =
        (Finset.univ.filter (fun u ↦ u ∈ S ∧ G.Adj v u)).card) :
    IsTreeSubstructure G ((⊤ : G.Subgraph).induce (S : Set V)) (X : Set V) := by
  classical
  let F := (⊤ : G.Subgraph).induce (S : Set V)
  have hVerts : F.verts = (S : Set V) := Subgraph.induce_verts _ _
  have hAdjF : ∀ u v, F.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
    intro u v
    rw [Subgraph.induce_adj]
    simp
  let φ : W ⊕ T₀.edgeSet ≃ F.verts :=
    { toFun := fun x ↦ ⟨toV x, by simpa [hVerts] using hMem x⟩
      invFun := fun y ↦ invV y.1
      left_inv := fun x ↦ hLeft x
      right_inv := fun y ↦ Subtype.ext (hRight y.1 (by simpa [hVerts] using y.2)) }
  let eIso : subdivideGraph T₀ ≃g F.coe :=
    { toEquiv := φ
      map_rel_iff' := by
        intro a b
        simp only [Subgraph.coe_adj, hAdjF]
        rcases a with w₁ | e₁ <;> rcases b with w₂ | e₂
        · simp [φ, hAdjInlInl w₁ w₂]
        · rw [subdivideGraph_adj_inl_inr]
          refine ⟨fun ⟨_, _, hadj⟩ ↦ (hAdjInlInr w₁ e₂).mpr hadj, fun h ↦ ?_⟩
          exact ⟨hMem _, hMem _, (hAdjInlInr w₁ e₂).mp h⟩
        · rw [subdivideGraph_adj_inr_inl]
          refine ⟨fun ⟨_, _, hadj⟩ ↦ (hAdjInlInr w₂ e₁).mpr hadj.symm, fun h ↦ ?_⟩
          exact ⟨hMem _, hMem _, ((hAdjInlInr w₂ e₁).mp h).symm⟩
        · simp [φ, hAdjInrInr e₁ e₂] }
  rw [isTreeSubstructure_iff]
  refine ⟨fun v hv ↦ by simpa [hVerts] using hXS hv, ?_, ?_⟩
  · refine inClassS_iff_exists_tree.mpr ⟨W, T₀, eIso, hT₀, ?_⟩
    ext ⟨y, hy⟩
    have hyS : y ∈ S := by simpa [hVerts] using hy
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, subdivideBlackSet_def,
      Set.mem_range]
    rw [hBlack y hyS]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hEq⟩
      exact ⟨w, congrArg Subtype.val hEq⟩
    · rintro ⟨w, hw⟩
      exact ⟨.inl w, ⟨w, rfl⟩, Subtype.ext hw⟩
  · intro v hv
    have hvS : v ∈ S := hXS hv
    have hN1 : G.neighborSet v = (Finset.univ.filter (G.Adj v) : Set V) := by
      ext u; simp [SimpleGraph.mem_neighborSet]
    have hN2 : F.neighborSet v = (Finset.univ.filter (fun u ↦ u ∈ S ∧ G.Adj v u) : Set V) := by
      ext u
      simp only [SimpleGraph.Subgraph.mem_neighborSet, hAdjF, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hu, hadj⟩ ↦ ⟨hu, hadj⟩, fun ⟨hu, hadj⟩ ↦ ⟨hvS, hu, hadj⟩⟩
    rw [hN1, hN2, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hDeg v hv

end WitnessHelpers

/-! ### 4. Concrete MBD Dominator-Critical Tree Witnesses -/

section ConcreteWitnesses

/-- The 4-leaf twice-subdivided star `R` on `Fin 13`, with center `0` and four `3`-edge paths
`0-1-2-3`, `0-4-5-6`, `0-7-8-9`, and `0-10-11-12` (`main.tex:1054`). -/
def starFourSubdividedTwice : SimpleGraph (Fin 13) where
  Adj u v :=
    let p : Fin 13 → Fin 13 := ![0, 0, 1, 2, 0, 4, 5, 0, 7, 8, 0, 10, 11]
    (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

theorem starFourSubdividedTwice_adj_iff (u v : Fin 13) :
    starFourSubdividedTwice.Adj u v ↔
      let p : Fin 13 → Fin 13 := ![0, 0, 1, 2, 0, 4, 5, 0, 7, 8, 0, 10, 11]
      (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u) := by rfl

private instance instDecidableRelStarFourSubdividedTwiceAdj :
    DecidableRel starFourSubdividedTwice.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u ≠ 0 ∧ (![0, 0, 1, 2, 0, 4, 5, 0, 7, 8, 0, 10, 11] : Fin 13 → Fin 13) u = v) ∨
      (v ≠ 0 ∧ (![0, 0, 1, 2, 0, 4, 5, 0, 7, 8, 0, 10, 11] : Fin 13 → Fin 13) v = u)))

/-- `starFourSubdividedTwice` is a tree. -/
theorem isTree_starFourSubdividedTwice : starFourSubdividedTwice.IsTree := by
  let p : Fin 13 → Fin 13 := ![0, 0, 1, 2, 0, 4, 5, 0, 7, 8, 0, 10, 11]
  let d : Fin 13 → ℕ := ![0, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3]
  exact isTree_of_parent_depth 0 p d rfl (by decide) (fun u v ↦ by rfl)

private lemma starFourSubdividedTwice_neighborSet_ncard (v : Fin 13) :
    (starFourSubdividedTwice.neighborSet v).ncard =
      (Finset.univ.filter (starFourSubdividedTwice.Adj v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborSet]

/-- `(starFourSubdividedTwice, {3, 6, 9})` is MBD Dominator-critical (`main.tex:1054`). -/
theorem isMBDDominatorCritical_starFourSubdividedTwice :
    IsMBDDominatorCritical starFourSubdividedTwice ({3, 6, 9} : Set (Fin 13)) := by
  rw [isMBDDominatorCritical_iff]
  refine ⟨⟨3, by simp⟩, ?_, ?_⟩
  · rw [dominatorWins_iff_not_stallerWins, stallerWins_tree_iff isTree_starFourSubdividedTwice]
    rintro ⟨F, X, hSub, hDisj⟩
    have h3 : (3 : Fin 13) ∉ X := fun h ↦ Set.disjoint_left.mp hDisj h (by simp)
    have h6 : (6 : Fin 13) ∉ X := fun h ↦ Set.disjoint_left.mp hDisj h (by simp)
    have h9 : (9 : Fin 13) ∉ X := fun h ↦ Set.disjoint_left.mp hDisj h (by simp)
    have hdeg1 : ∀ v ∈ ({3, 6, 9, 12} : Finset (Fin 13)),
        (starFourSubdividedTwice.neighborSet v).ncard = 1 := by
      intro v hv
      rw [starFourSubdividedTwice_neighborSet_ncard]
      fin_cases v <;> simp at hv <;> decide
    have hdeg2 : ∀ v ∈ ({1, 2, 4, 5, 7, 8, 10, 11} : Finset (Fin 13)),
        (starFourSubdividedTwice.neighborSet v).ncard = 2 := by
      intro v hv
      rw [starFourSubdividedTwice_neighborSet_ncard]
      fin_cases v <;> simp at hv <;> decide
    have h3F : (3 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 3 (by decide)) h3
    have h2F : (2 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 2 (by decide)) (by decide) h3F
    have h1F : (1 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 1 (by decide)) (by decide) h2F
    have h6F : (6 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 6 (by decide)) h6
    have h5F : (5 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 5 (by decide)) (by decide) h6F
    have h4F : (4 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 4 (by decide)) (by decide) h5F
    have h9F : (9 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 9 (by decide)) h9
    have h8F : (8 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 8 (by decide)) (by decide) h9F
    have h7F : (7 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 7 (by decide)) (by decide) h8F
    have h1X : (1 : Fin 13) ∉ X := fun h ↦ h1F ((isTreeSubstructure_iff.mp hSub).1 h)
    have h4X : (4 : Fin 13) ∉ X := fun h ↦ h4F ((isTreeSubstructure_iff.mp hSub).1 h)
    have h7X : (7 : Fin 13) ∉ X := fun h ↦ h7F ((isTreeSubstructure_iff.mp hSub).1 h)
    have h0X : (0 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h1F
    have h0F : (0 : Fin 13) ∉ F.verts := by
      have h0Adj : ∀ w : Fin 13, starFourSubdividedTwice.Adj 0 w →
          w = 1 ∨ w = 4 ∨ w = 7 ∨ w = 10 := by decide
      refine hSub.notMem_verts_of_notMem_X h0X fun a ha b hb ↦ ?_
      have hsub0 : ∀ w, starFourSubdividedTwice.Adj 0 w → w ∈ X → w = 10 := by
        intro w hw hwX
        rcases h0Adj w hw with rfl | rfl | rfl | rfl
        · exact False.elim (h1X hwX)
        · exact False.elim (h4X hwX)
        · exact False.elim (h7X hwX)
        · rfl
      exact (hsub0 a ha.1 ha.2).trans (hsub0 b hb.1 hb.2).symm
    have h10X : (10 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h0F
    have h11F : (11 : Fin 13) ∉ F.verts := by
      have h11X : (11 : Fin 13) ∉ X :=
        hSub.notMem_X_of_adj_ncard_eq_one (by decide : starFourSubdividedTwice.Adj 11 12)
          (hdeg1 12 (by decide))
      have h11Adj : ∀ w : Fin 13, starFourSubdividedTwice.Adj 11 w →
          w = 10 ∨ w = 12 := by decide
      refine hSub.notMem_verts_of_notMem_X h11X fun a ha b hb ↦ ?_
      have hsub11 : ∀ w, starFourSubdividedTwice.Adj 11 w → w ∈ X → w = 12 := by
        intro w hw hwX
        rcases h11Adj w hw with rfl | rfl
        · exact False.elim (h10X hwX)
        · rfl
      exact (hsub11 a ha.1 ha.2).trans (hsub11 b hb.1 hb.2).symm
    have h12X : (12 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h11F
    have h12F : (12 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 12 (by decide)) h12X
    have h10F : (10 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 10 (by decide)) (by decide) h11F
    have hXne := (isTreeSubstructure_iff.mp hSub).2.1.nonempty_and_bipartite_and_deg_two.1
    obtain ⟨⟨v, hvF⟩, _⟩ := hXne
    have hAllF : ∀ u : Fin 13, u ∉ F.verts
      | 0 => h0F | 1 => h1F | 2 => h2F | 3 => h3F | 4 => h4F | 5 => h5F | 6 => h6F
      | 7 => h7F | 8 => h8F | 9 => h9F | 10 => h10F | 11 => h11F | 12 => h12F
    exact hAllF v hvF
  · intro v hv
    rw [stallerWins_tree_iff isTree_starFourSubdividedTwice]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · let toV : Fin 4 ⊕ (pathGraph 4).edgeSet → Fin 13
        | .inl 0 => 3
        | .inl 1 => 1
        | .inl 2 => 10
        | .inl 3 => 12
        | .inr ⟨s, _⟩ => if s = s(0, 1) then 2 else if s = s(1, 2) then 0 else 11
      let invV : Fin 13 → Fin 4 ⊕ (pathGraph 4).edgeSet
        | 3 => .inl 0
        | 2 => .inr ⟨s(0, 1), by decide⟩
        | 1 => .inl 1
        | 0 => .inr ⟨s(1, 2), by decide⟩
        | 10 => .inl 2
        | 11 => .inr ⟨s(2, 3), by decide⟩
        | _ => .inl 3
      refine ⟨_, _, isTreeSubstructure_induce_of_fin starFourSubdividedTwice
        (isTree_pathGraph.mpr (by decide))
        {3, 2, 1, 0, 10, 11, 12} {3, 1, 10, 12} toV invV
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
      simp only [Set.disjoint_left, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · let toV : Fin 4 ⊕ (pathGraph 4).edgeSet → Fin 13
        | .inl 0 => 6
        | .inl 1 => 4
        | .inl 2 => 10
        | .inl 3 => 12
        | .inr ⟨s, _⟩ => if s = s(0, 1) then 5 else if s = s(1, 2) then 0 else 11
      let invV : Fin 13 → Fin 4 ⊕ (pathGraph 4).edgeSet
        | 6 => .inl 0
        | 5 => .inr ⟨s(0, 1), by decide⟩
        | 4 => .inl 1
        | 0 => .inr ⟨s(1, 2), by decide⟩
        | 10 => .inl 2
        | 11 => .inr ⟨s(2, 3), by decide⟩
        | _ => .inl 3
      refine ⟨_, _, isTreeSubstructure_induce_of_fin starFourSubdividedTwice
        (isTree_pathGraph.mpr (by decide))
        {6, 5, 4, 0, 10, 11, 12} {6, 4, 10, 12} toV invV
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
      simp only [Set.disjoint_left, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · let toV : Fin 4 ⊕ (pathGraph 4).edgeSet → Fin 13
        | .inl 0 => 9
        | .inl 1 => 7
        | .inl 2 => 10
        | .inl 3 => 12
        | .inr ⟨s, _⟩ => if s = s(0, 1) then 8 else if s = s(1, 2) then 0 else 11
      let invV : Fin 13 → Fin 4 ⊕ (pathGraph 4).edgeSet
        | 9 => .inl 0
        | 8 => .inr ⟨s(0, 1), by decide⟩
        | 7 => .inl 1
        | 0 => .inr ⟨s(1, 2), by decide⟩
        | 10 => .inl 2
        | 11 => .inr ⟨s(2, 3), by decide⟩
        | _ => .inl 3
      refine ⟨_, _, isTreeSubstructure_induce_of_fin starFourSubdividedTwice
        (isTree_pathGraph.mpr (by decide))
        {9, 8, 7, 0, 10, 11, 12} {9, 7, 10, 12} toV invV
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
      simp only [Set.disjoint_left, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide

/-- The 13-vertex tree `T` from Figure 2 (`\label{fig:D-critical}`, `main.tex:437-496, 1058-1178`)
with vertex numbering:
`0 ↦ v1`, `1 ↦ v2`, `2 ↦ v4`, `3 ↦ v5`, `4 ↦ v6`, `5 ↦ v7`, `6 ↦ v8`, `7 ↦ v9`, `8 ↦ v10`,
`9 ↦ v11`, `10 ↦ v12`, `11 ↦ v13`, `12 ↦ v14`. -/
def figTree : SimpleGraph (Fin 13) where
  Adj u v :=
    let p : Fin 13 → Fin 13 := ![0, 3, 0, 2, 3, 6, 3, 6, 6, 10, 8, 8, 11]
    (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

theorem figTree_adj_iff (u v : Fin 13) :
    figTree.Adj u v ↔
      let p : Fin 13 → Fin 13 := ![0, 3, 0, 2, 3, 6, 3, 6, 6, 10, 8, 8, 11]
      (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u) := by rfl

private instance instDecidableRelFigTreeAdj : DecidableRel figTree.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u ≠ 0 ∧ (![0, 3, 0, 2, 3, 6, 3, 6, 6, 10, 8, 8, 11] : Fin 13 → Fin 13) u = v) ∨
      (v ≠ 0 ∧ (![0, 3, 0, 2, 3, 6, 3, 6, 6, 10, 8, 8, 11] : Fin 13 → Fin 13) v = u)))

/-- `figTree` is a tree. -/
theorem isTree_figTree : figTree.IsTree := by
  let p : Fin 13 → Fin 13 := ![0, 3, 0, 2, 3, 6, 3, 6, 6, 10, 8, 8, 11]
  let d : Fin 13 → ℕ := ![0, 3, 1, 2, 3, 4, 3, 4, 4, 6, 5, 5, 6]
  exact isTree_of_parent_depth 0 p d rfl (by decide) (fun u v ↦ by rfl)

private lemma figTree_neighborSet_ncard (v : Fin 13) :
    (figTree.neighborSet v).ncard = (Finset.univ.filter (figTree.Adj v)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborSet]

/-- `(figTree, {4, 7, 12})` (predominating `{v6, v9, v14}`) is MBD Dominator-critical
(`\label{fig:D-critical}`, `main.tex:1056-1178`). -/
theorem isMBDDominatorCritical_figTree :
    IsMBDDominatorCritical figTree ({4, 7, 12} : Set (Fin 13)) := by
  rw [isMBDDominatorCritical_iff]
  refine ⟨⟨4, by simp⟩, ?_, ?_⟩
  · rw [dominatorWins_iff_not_stallerWins, stallerWins_tree_iff isTree_figTree]
    rintro ⟨F, X, hSub, hDisj⟩
    have h4 : (4 : Fin 13) ∉ X := fun h ↦ Set.disjoint_left.mp hDisj h (by simp)
    have h7 : (7 : Fin 13) ∉ X := fun h ↦ Set.disjoint_left.mp hDisj h (by simp)
    have h12 : (12 : Fin 13) ∉ X := fun h ↦ Set.disjoint_left.mp hDisj h (by simp)
    have hdeg1 : ∀ v ∈ ({0, 1, 4, 5, 7, 9, 12} : Finset (Fin 13)),
        (figTree.neighborSet v).ncard = 1 := by
      intro v hv
      rw [figTree_neighborSet_ncard]
      fin_cases v <;> simp at hv <;> decide
    have hdeg2 : ∀ v ∈ ({2, 10, 11} : Finset (Fin 13)),
        (figTree.neighborSet v).ncard = 2 := by
      intro v hv
      rw [figTree_neighborSet_ncard]
      fin_cases v <;> simp at hv <;> decide
    have h2X : (2 : Fin 13) ∉ X :=
      hSub.notMem_X_of_adj_ncard_eq_one (by decide : figTree.Adj 2 0) (hdeg1 0 (by decide))
    have h3X : (3 : Fin 13) ∉ X :=
      hSub.notMem_X_of_adj_ncard_eq_one (by decide : figTree.Adj 3 4) (hdeg1 4 (by decide))
    have h6X : (6 : Fin 13) ∉ X :=
      hSub.notMem_X_of_adj_ncard_eq_one (by decide : figTree.Adj 6 7) (hdeg1 7 (by decide))
    have h10X : (10 : Fin 13) ∉ X :=
      hSub.notMem_X_of_adj_ncard_eq_one (by decide : figTree.Adj 10 9) (hdeg1 9 (by decide))
    have h11X : (11 : Fin 13) ∉ X :=
      hSub.notMem_X_of_adj_ncard_eq_one (by decide : figTree.Adj 11 12) (hdeg1 12 (by decide))
    have h12F : (12 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 12 (by decide)) h12
    have h11F : (11 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 11 (by decide)) (by decide) h12F
    have h8X : (8 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h11F
    have h3F : (3 : Fin 13) ∉ F.verts := by
      have h3Adj : ∀ w : Fin 13, figTree.Adj 3 w → w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 6 := by decide
      refine hSub.notMem_verts_of_notMem_X h3X fun a ha b hb ↦ ?_
      have hsub3 : ∀ w, figTree.Adj 3 w → w ∈ X → w = 1 := by
        intro w hw hwX
        rcases h3Adj w hw with rfl | rfl | rfl | rfl
        · rfl
        · exact False.elim (h2X hwX)
        · exact False.elim (h4 hwX)
        · exact False.elim (h6X hwX)
      exact (hsub3 a ha.1 ha.2).trans (hsub3 b hb.1 hb.2).symm
    have h6F : (6 : Fin 13) ∉ F.verts := by
      have h6Adj : ∀ w : Fin 13, figTree.Adj 6 w → w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 8 := by decide
      refine hSub.notMem_verts_of_notMem_X h6X fun a ha b hb ↦ ?_
      have hsub6 : ∀ w, figTree.Adj 6 w → w ∈ X → w = 5 := by
        intro w hw hwX
        rcases h6Adj w hw with rfl | rfl | rfl | rfl
        · exact False.elim (h3X hwX)
        · rfl
        · exact False.elim (h7 hwX)
        · exact False.elim (h8X hwX)
      exact (hsub6 a ha.1 ha.2).trans (hsub6 b hb.1 hb.2).symm
    have h8F : (8 : Fin 13) ∉ F.verts := by
      have h8Adj : ∀ w : Fin 13, figTree.Adj 8 w → w = 6 ∨ w = 10 ∨ w = 11 := by decide
      refine hSub.notMem_verts_of_notMem_X h8X fun a ha _ _ ↦ ?_
      rcases h8Adj a ha.1 with rfl | rfl | rfl
      · exact False.elim (h6X ha.2)
      · exact False.elim (h10X ha.2)
      · exact False.elim (h11X ha.2)
    have h10F : (10 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 10 (by decide)) (by decide) h8F
    have h2F : (2 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_two_adj_notMem (hdeg2 2 (by decide)) (by decide) h3F
    have h0X : (0 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h2F
    have h1X : (1 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h3F
    have h5X : (5 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h6F
    have h9X : (9 : Fin 13) ∉ X := hSub.notMem_X_of_adj_notMem_verts (by decide) h10F
    have h0F : (0 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 0 (by decide)) h0X
    have h1F : (1 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 1 (by decide)) h1X
    have h4F : (4 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 4 (by decide)) h4
    have h5F : (5 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 5 (by decide)) h5X
    have h7F : (7 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 7 (by decide)) h7
    have h9F : (9 : Fin 13) ∉ F.verts :=
      hSub.notMem_verts_of_ncard_eq_one (hdeg1 9 (by decide)) h9X
    have hXne := (isTreeSubstructure_iff.mp hSub).2.1.nonempty_and_bipartite_and_deg_two.1
    obtain ⟨⟨v, hvF⟩, _⟩ := hXne
    have hAllF : ∀ u : Fin 13, u ∉ F.verts
      | 0 => h0F | 1 => h1F | 2 => h2F | 3 => h3F | 4 => h4F | 5 => h5F | 6 => h6F
      | 7 => h7F | 8 => h8F | 9 => h9F | 10 => h10F | 11 => h11F | 12 => h12F
    exact hAllF v hvF
  · intro v hv
    rw [stallerWins_tree_iff isTree_figTree]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · let toV : Fin 2 ⊕ (pathGraph 2).edgeSet → Fin 13
        | .inl 0 => 1
        | .inl 1 => 4
        | .inr _ => 3
      let invV : Fin 13 → Fin 2 ⊕ (pathGraph 2).edgeSet
        | 1 => .inl 0
        | 4 => .inl 1
        | _ => .inr ⟨s(0, 1), by decide⟩
      refine ⟨_, _, isTreeSubstructure_induce_of_fin figTree (isTree_pathGraph.mpr (by decide))
        {1, 3, 4} {1, 4} toV invV
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
      simp only [Set.disjoint_left, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · let toV : Fin 2 ⊕ (pathGraph 2).edgeSet → Fin 13
        | .inl 0 => 5
        | .inl 1 => 7
        | .inr _ => 6
      let invV : Fin 13 → Fin 2 ⊕ (pathGraph 2).edgeSet
        | 5 => .inl 0
        | 7 => .inl 1
        | _ => .inr ⟨s(0, 1), by decide⟩
      refine ⟨_, _, isTreeSubstructure_induce_of_fin figTree (isTree_pathGraph.mpr (by decide))
        {5, 6, 7} {5, 7} toV invV
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
      simp only [Set.disjoint_left, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · let toV : Fin 4 ⊕ (starGraph (0 : Fin 4)).edgeSet → Fin 13
        | .inl 0 => 8
        | .inl 1 => 5
        | .inl 2 => 9
        | .inl 3 => 12
        | .inr ⟨s, _⟩ => if s = s(0, 1) then 6 else if s = s(0, 2) then 10 else 11
      let invV : Fin 13 → Fin 4 ⊕ (starGraph (0 : Fin 4)).edgeSet
        | 8 => .inl 0
        | 5 => .inl 1
        | 9 => .inl 2
        | 12 => .inl 3
        | 6 => .inr ⟨s(0, 1), by decide⟩
        | 10 => .inr ⟨s(0, 2), by decide⟩
        | _ => .inr ⟨s(0, 3), by decide⟩
      refine ⟨_, _, isTreeSubstructure_induce_of_fin figTree (isTree_starGraph (0 : Fin 4))
        {5, 6, 8, 9, 10, 11, 12} {5, 8, 9, 12} toV invV
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
      simp only [Set.disjoint_left, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      decide

end ConcreteWitnesses

end Papers.arxiv_2503_11907
