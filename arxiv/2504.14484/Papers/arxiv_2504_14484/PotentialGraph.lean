module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. A. Buslov (Vasily Buslov), "Digraphs of potential barriers: properties of their tree
structure and algorithm for constructing minimum spanning forests", arXiv:2504.14484
(2025-04-20), https://arxiv.org/abs/2504.14484. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import «Papers».arxiv_2504_14484.RelatedForests

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential Graphs, Barrier Digraphs, and Tree-Weight Equivalences (Section 6)

This module formalizes Section 6 of V. A. Buslov, *Digraphs of potential barriers: properties
of their tree structure and algorithm for constructing minimum spanning forests*
(`arXiv:2504.14484`, snapshot dated 2025-04-20):

1. **Undirected weights, spanning forests, and subset trees (Section 6.2)**:
   `simpleGraphEdgeFinset`, `undirEdgeWeight`, `undirWeightOn`, `undirWeight` (Eq. (20)),
   `undirForestsK`, `minUndirForestsK`, `undirTreesOn`, `nu`, `minUndirTreesOn` (Eq. (21)), plus
   existence of undirected subset trees and $k$-forests under connectedness.
2. **Barrier digraph of a potential graph (Section 6.3)**:
   `barrierWeight` ($v_{ij} = p_{ij} - p_{ii}$, Eq. (22)), strong connectivity of `G.toDigraph`
   (`toDigraph_isStronglyConnected`), and antisymmetric barrier differences
   (`barrierWeight_sub_swap`, `barrierWeight_lt_swap_iff`).
3. **Potential shift invariance (Section 6.4, Claim 1)**:
   `claim1_weight_diff` and `claim1`.
4. **Orientation removal and giving with weight replacement (Section 6.5)**:
   `claim2`, `claim2_orient`, `theorem3`, `theorem3_orient`, and `claim3`.
5. **Relations between $\lambda$-weights and $\nu$-weights (Section 6.6)**:
   `claim4`, `lambdaBulletAt_eq_nu`, `claim5`, `boundaryEdgeMinWeight`, `claim6`, `claim7`,
   `claim8`, and `claim9`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2504.14484»`:

- `simpleGraphEdgeFinset`, `undirEdgeWeight`, `undirWeightOn`, `undirWeight`,
  `undirWeightOn_eq_undirWeight_restrictVerts`
- `IsUndirForestK`, `undirForestsK`, `undirPhi`, `minUndirForestsK`,
  `undirForestK_card_edgeFinset`
- `undirTreesOn`, `nu`, `minUndirTreesOn`, `exists_mem_undirTreesOn_of_connected`,
  `exists_mem_undirForestsK_of_connected`
- `barrierWeight`, `toDigraph_isStronglyConnected`, `barrierWeight_sub_swap`,
  `barrierWeight_lt_swap_iff`
- `claim1_weight_diff`, `claim1`
- `claim2`, `claim2_orient`, `theorem3`, `theorem3_orient`, `claim3`
- `boundaryEdgeFinset`, `boundaryEdgeMinWeight`, `claim4`, `lambdaBulletAt_eq_nu`, `claim5`,
  `claim6`, `claim7`, `claim8`, `claim9`

## Source correspondence

- `main.tex` (snapshot dated 2025-04-20):
  - Section 6.2 (`lines 515–534`): `undirWeightOn`, `undirWeight`,
    `undirWeightOn_eq_undirWeight_restrictVerts`, `undirForestsK`, `minUndirForestsK`,
    `undirTreesOn`, `nu`, `minUndirTreesOn`.
  - Section 6.3 (`lines 588–619`): `barrierWeight`, `toDigraph_isStronglyConnected`,
    `barrierWeight_sub_swap`, `barrierWeight_lt_swap_iff`.
  - Section 6.4 (`lines 620–637`), Claim 1: `claim1_weight_diff`, `claim1`.
  - Section 6.5 (`lines 638–709`), Claim 2, Theorem 3, Claim 3: `claim2`, `claim2_orient`,
    `theorem3`, `theorem3_orient`, `claim3`.
  - Section 6.6 (`lines 711–847`), Claims 4–9: `claim4`, `lambdaBulletAt_eq_nu`, `claim5`,
    `claim6`, `claim7`, `claim8`, `claim9`.

-/

@[expose] public section

open Finset Function Relation Digraph SimpleGraph

namespace Papers.arxiv_2504_14484

section UndirectedWeightsAndFamilies
variable {V : Type*}

/-- Lift a simple graph on `↥S` back to a `SimpleGraph V` supported on `S`. -/
def liftSimpleGraph (S : Set V) (U : SimpleGraph S) : SimpleGraph V where
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, U.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ U.loopless.irrefl _ h⟩

lemma liftSimpleGraph_def (S : Set V) (U : SimpleGraph S) :
    liftSimpleGraph S U =
      ⟨fun u v ↦ ∃ hu : u ∈ S, ∃ hv : v ∈ S, U.Adj ⟨u, hu⟩ ⟨v, hv⟩,
        ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩,
        ⟨fun _ ⟨_, _, h⟩ ↦ U.loopless.irrefl _ h⟩⟩ := rfl

@[simp, grind =] theorem liftSimpleGraph_adj (S : Set V) (U : SimpleGraph S) (u v : V) :
    (liftSimpleGraph S U).Adj u v ↔ ∃ hu : u ∈ S, ∃ hv : v ∈ S, U.Adj ⟨u, hu⟩ ⟨v, hv⟩ := .rfl

theorem liftSimpleGraph_supportedOn (S : Set V) (U : SimpleGraph S) :
    (liftSimpleGraph S U).SupportedOn S :=
  fun _ _ ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩

theorem induce_liftSimpleGraph (S : Set V) (U : SimpleGraph S) :
    (liftSimpleGraph S U).induce S = U := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, liftSimpleGraph_adj]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hu, hv, h⟩⟩

/-- Symmetric edge weight on unordered pairs `Sym2 V`: equals `p i j` on `s(i, j)` whenever
`p` is symmetric. -/
noncomputable def undirEdgeWeight (p : V → V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦ (p i j + p j i) / 2, fun i j ↦ by ring⟩ e

lemma undirEdgeWeight_def (p : V → V → ℝ) (e : Sym2 V) :
    undirEdgeWeight p e =
      Sym2.lift ⟨fun i j ↦ (p i j + p j i) / 2, fun i j ↦ by ring⟩ e := rfl

@[simp] theorem undirEdgeWeight_mk (p : V → V → ℝ) (i j : V) :
    undirEdgeWeight p s(i, j) = (p i j + p j i) / 2 := rfl

theorem undirEdgeWeight_mk_of_symm {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) (i j : V) :
    undirEdgeWeight p s(i, j) = p i j := by
  rw [undirEdgeWeight_mk, hp j i]
  ring

/-- Predicate for `U` being a spanning undirected forest of `G` with `k` connected components
($U \in \textsc{F}^k$). -/
def IsUndirForestK (G U : SimpleGraph V) (k : ℕ) : Prop :=
  U ≤ G ∧ U.IsAcyclic ∧ Nat.card U.ConnectedComponent = k

lemma isUndirForestK_def (G U : SimpleGraph V) (k : ℕ) :
    IsUndirForestK G U k ↔ U ≤ G ∧ U.IsAcyclic ∧ Nat.card U.ConnectedComponent = k := Iff.rfl

section FiniteUndir
variable [Fintype V]

/-- Finite set of edges of a simple graph `U : SimpleGraph V` using `Classical.decPred`. -/
noncomputable def simpleGraphEdgeFinset (U : SimpleGraph V) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (· ∈ U.edgeSet) (Classical.decPred _) Finset.univ

lemma simpleGraphEdgeFinset_def (U : SimpleGraph V) :
    simpleGraphEdgeFinset U =
      @Finset.filter (Sym2 V) (· ∈ U.edgeSet) (Classical.decPred _) Finset.univ := rfl

@[simp] theorem mem_simpleGraphEdgeFinset_iff {U : SimpleGraph V} {e : Sym2 V} :
    e ∈ simpleGraphEdgeFinset U ↔ e ∈ U.edgeSet := by
  simp [simpleGraphEdgeFinset_def]

theorem coe_simpleGraphEdgeFinset (U : SimpleGraph V) :
    (simpleGraphEdgeFinset U : Set (Sym2 V)) = U.edgeSet := by
  ext e; simp

theorem card_simpleGraphEdgeFinset_eq_ncard (U : SimpleGraph V) :
    (simpleGraphEdgeFinset U).card = U.edgeSet.ncard := by
  rw [← coe_simpleGraphEdgeFinset, Set.ncard_coe_finset]

@[simp] theorem simpleGraphEdgeFinset_bot :
    simpleGraphEdgeFinset (⊥ : SimpleGraph V) = ∅ := by
  ext e; simp

/-- Undirected edge weight $\Upsilon^{\mathsf{G}}_{\mathcal{S}}$ on vertex subset `S`: sum of
`p_{ij}` over edges of `U` with both endpoints in `S`. -/
noncomputable def undirWeightOn (p : V → V → ℝ) (U : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ e ∈ @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ e, v ∈ S) (Classical.decPred _)
      (simpleGraphEdgeFinset U),
    undirEdgeWeight p e

lemma undirWeightOn_def (p : V → V → ℝ) (U : SimpleGraph V) (S : Finset V) :
    undirWeightOn p U S =
      ∑ e ∈ @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ e, v ∈ S) (Classical.decPred _)
          (simpleGraphEdgeFinset U),
        undirEdgeWeight p e :=
  rfl

/-- Total undirected edge weight $\Upsilon^{\mathsf{G}} = \Upsilon^{\mathsf{G}}_{\mathcal{N}}$. -/
noncomputable def undirWeight (p : V → V → ℝ) (U : SimpleGraph V) : ℝ :=
  undirWeightOn p U Finset.univ

lemma undirWeight_def (p : V → V → ℝ) (U : SimpleGraph V) :
    undirWeight p U = undirWeightOn p U Finset.univ := rfl

theorem undirWeight_eq_sum (p : V → V → ℝ) (U : SimpleGraph V) :
    undirWeight p U = ∑ e ∈ simpleGraphEdgeFinset U, undirEdgeWeight p e := by
  rw [undirWeight_def, undirWeightOn_def]
  congr 1
  ext e
  simp

@[simp] theorem undirWeightOn_empty (p : V → V → ℝ) (U : SimpleGraph V) :
    undirWeightOn p U ∅ = 0 := by
  have h : @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ e, v ∈ (∅ : Finset V))
      (Classical.decPred _) (simpleGraphEdgeFinset U) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at he
    induction e using Sym2.ind with | _ a b =>
    exact (Finset.notMem_empty a) (he.2 a (Sym2.mem_mk_left a b))
  rw [undirWeightOn_def, h, Finset.sum_empty]

@[simp] theorem undirWeightOn_bot (p : V → V → ℝ) (S : Finset V) :
    undirWeightOn p (⊥ : SimpleGraph V) S = 0 := by
  have h : @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ e, v ∈ S) (Classical.decPred _)
      (simpleGraphEdgeFinset (⊥ : SimpleGraph V)) = ∅ := by
    simp
  rw [undirWeightOn_def, h, Finset.sum_empty]

@[simp] theorem undirWeight_bot (p : V → V → ℝ) :
    undirWeight p (⊥ : SimpleGraph V) = 0 := by
  simp [undirWeight_def]

/-- Restriction of undirected edge weights to a vertex subset `S`:
$\Upsilon^{\mathsf{G}}_{\mathcal{S}} = \Upsilon^{\mathsf{G}|_{\mathcal{S}}}$. -/
theorem undirWeightOn_eq_undirWeight_restrictVerts (p : V → V → ℝ) (U : SimpleGraph V)
    (S : Finset V) :
    undirWeightOn p U S = undirWeight p (U.restrictVerts (S : Set V)) := by
  rw [undirWeight_eq_sum, undirWeightOn_def]
  congr 1
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Finset.mem_filter, mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet,
    SimpleGraph.restrictVerts_adj, Finset.mem_coe]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)⟩
  · rintro ⟨ha, hb⟩ v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

theorem undirWeight_eq_undirWeightOn_of_supportedOn (p : V → V → ℝ) {U : SimpleGraph V}
    {S : Finset V} (hsupp : U.SupportedOn (S : Set V)) :
    undirWeight p U = undirWeightOn p U S := by
  rw [undirWeightOn_eq_undirWeight_restrictVerts, hsupp.restrictVerts_eq]

theorem undirWeight_shift (p p' : V → V → ℝ) (d : ℝ) (hshift : ∀ i j, p i j = p' i j + d)
    (U : SimpleGraph V) :
    undirWeight p U = undirWeight p' U + d * ((simpleGraphEdgeFinset U).card : ℝ) := by
  rw [undirWeight_eq_sum, undirWeight_eq_sum]
  have hterm : ∀ e : Sym2 V, undirEdgeWeight p e = undirEdgeWeight p' e + d := by
    intro e
    induction e using Sym2.ind with | _ i j =>
    simp only [undirEdgeWeight_mk, hshift i j, hshift j i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm d]

/-- The finite set $\textsc{F}^k$ of spanning undirected $k$-forests of `G`. -/
noncomputable def undirForestsK (G : SimpleGraph V) (k : ℕ) : Finset (SimpleGraph V) :=
  simpleGraphFinset (fun U ↦ IsUndirForestK G U k)

@[simp] theorem mem_undirForestsK_iff {G U : SimpleGraph V} {k : ℕ} :
    U ∈ undirForestsK G k ↔ U ≤ G ∧ U.IsAcyclic ∧ Nat.card U.ConnectedComponent = k := by
  simp [undirForestsK, isUndirForestK_def]

/-- Minimum total weight of an undirected spanning $k$-forest of `G`. -/
noncomputable def undirPhi (G : SimpleGraph V) (p : V → V → ℝ) (k : ℕ) : WithTop ℝ :=
  (undirForestsK G k).inf (fun U ↦ (undirWeight p U : WithTop ℝ))

lemma undirPhi_def (G : SimpleGraph V) (p : V → V → ℝ) (k : ℕ) :
    undirPhi G p k = (undirForestsK G k).inf (fun U ↦ (undirWeight p U : WithTop ℝ)) := rfl

/-- Predicate for `U` being a minimal undirected spanning $k$-forest of `G`
($U \in \tilde{\textsc{F}}^k$). -/
def IsMinUndirForestK (G : SimpleGraph V) (p : V → V → ℝ) (k : ℕ) (U : SimpleGraph V) : Prop :=
  U ∈ undirForestsK G k ∧ (undirWeight p U : WithTop ℝ) = undirPhi G p k

/-- The finite set $\tilde{\textsc{F}}^k$ of minimal undirected $k$-forests of `G`. -/
noncomputable def minUndirForestsK (G : SimpleGraph V) (p : V → V → ℝ) (k : ℕ) :
    Finset (SimpleGraph V) :=
  simpleGraphFinset (IsMinUndirForestK G p k)

@[simp] theorem mem_minUndirForestsK_iff {G U : SimpleGraph V} {p : V → V → ℝ} {k : ℕ} :
    U ∈ minUndirForestsK G p k ↔
      U ∈ undirForestsK G k ∧ (undirWeight p U : WithTop ℝ) = undirPhi G p k := by
  simp [minUndirForestsK, IsMinUndirForestK]

theorem undirPhi_le_undirWeight {G U : SimpleGraph V} {p : V → V → ℝ} {k : ℕ}
    (hU : U ∈ undirForestsK G k) : undirPhi G p k ≤ (undirWeight p U : WithTop ℝ) :=
  Finset.inf_le hU

theorem exists_mem_minUndirForestsK {G : SimpleGraph V} (p : V → V → ℝ) {k : ℕ}
    (hne : (undirForestsK G k).Nonempty) :
    ∃ U, U ∈ minUndirForestsK G p k := by
  obtain ⟨U, hU, heq⟩ := Finset.exists_mem_eq_inf (undirForestsK G k) hne
    (fun U ↦ (undirWeight p U : WithTop ℝ))
  exact ⟨U, mem_minUndirForestsK_iff.mpr ⟨hU, heq.symm⟩⟩

theorem isMinUndirForestK_iff_forall {G U : SimpleGraph V} {p : V → V → ℝ} {k : ℕ} :
    U ∈ minUndirForestsK G p k ↔
      U ∈ undirForestsK G k ∧ ∀ W ∈ undirForestsK G k, undirWeight p U ≤ undirWeight p W := by
  rw [mem_minUndirForestsK_iff]
  refine and_congr_right fun hU ↦ ?_
  constructor
  · intro heq W hW
    exact WithTop.coe_le_coe.mp (heq ▸ undirPhi_le_undirWeight (p := p) hW)
  · intro hmin
    refine le_antisymm ?_ (undirPhi_le_undirWeight hU)
    exact Finset.le_inf fun W hW ↦ WithTop.coe_le_coe.mpr (hmin W hW)

/-- Every undirected $k$-forest on $N$ vertices contains $N - k$ edges. -/
theorem undirForestK_card_edgeFinset {G U : SimpleGraph V} {k : ℕ}
    (hU : U ∈ undirForestsK G k) :
    (simpleGraphEdgeFinset U).card + k = Fintype.card V := by
  rw [mem_undirForestsK_iff] at hU
  have heuler := hU.2.1.ncard_edgeSet_add_card_connectedComponent
  rw [← card_simpleGraphEdgeFinset_eq_ncard, hU.2.2, Nat.card_eq_fintype_card] at heuler
  exact heuler

private lemma exists_undirForest_add_components {G T : SimpleGraph V} (hT_le : T ≤ G)
    (hT_acyc : T.IsAcyclic) (c : ℕ) (hc : Nat.card T.ConnectedComponent = c) :
    ∀ m : ℕ, m ≤ (simpleGraphEdgeFinset T).card →
      ∃ U ≤ G, U.IsAcyclic ∧ Nat.card U.ConnectedComponent = c + m ∧
        (simpleGraphEdgeFinset U).card + m = (simpleGraphEdgeFinset T).card := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨T, hT_le, hT_acyc, by simpa using hc, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨U, hUG, hU_acyc, hU_cc, hU_card⟩ := ih (by omega)
    have hpos : 0 < (simpleGraphEdgeFinset U).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    let U' := U.deleteEdges {e}
    have hU'_le_U : U' ≤ U := SimpleGraph.deleteEdges_le {e}
    have hU'_le_G : U' ≤ G := le_trans hU'_le_U hUG
    have hU'_acyc : U'.IsAcyclic := hU_acyc.anti hU'_le_U
    have h_edge_eq : simpleGraphEdgeFinset U' = (simpleGraphEdgeFinset U).erase e := by
      ext e'
      simp only [mem_simpleGraphEdgeFinset_iff, SimpleGraph.edgeSet_deleteEdges,
        Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm, U']
    have h_card_U' : (simpleGraphEdgeFinset U').card + 1 = (simpleGraphEdgeFinset U).card := by
      rw [h_edge_eq, Finset.card_erase_add_one he]
    have heuler_U := hU_acyc.ncard_edgeSet_add_card_connectedComponent
    have heuler_U' := hU'_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [← card_simpleGraphEdgeFinset_eq_ncard] at heuler_U heuler_U'
    have hU'_cc : Nat.card U'.ConnectedComponent = c + (m + 1) := by omega
    exact ⟨U', hU'_le_G, hU'_acyc, hU'_cc, by omega⟩

/-- A connected graph on $N$ vertices has at least one spanning undirected $k$-forest for every
$1 \le k \le N$. -/
theorem exists_mem_undirForestsK_of_connected {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card V) :
    (undirForestsK G k).Nonempty := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hT_cc : Nat.card T.ConnectedComponent = 1 := by
    have : Nonempty V := hT.connected.nonempty
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b ↦ a.ind fun x ↦ b.ind fun y ↦ ConnectedComponent.sound (hT.connected x y)⟩,
        ⟨T.connectedComponentMk (Classical.arbitrary V)⟩⟩
  have hT_edge : (simpleGraphEdgeFinset T).card + 1 = Fintype.card V := by
    have he := hT.ncard_edgeSet_add_one
    rwa [← card_simpleGraphEdgeFinset_eq_ncard, Nat.card_eq_fintype_card] at he
  obtain ⟨U, hUG, hU_acyc, hU_cc, _⟩ :=
    exists_undirForest_add_components hTG hT.isAcyclic 1 hT_cc (k - 1) (by omega)
  refine ⟨U, mem_undirForestsK_iff.mpr ⟨hUG, hU_acyc, by omega⟩⟩

/-- The finite set $\textsc{T}_{\mathcal{S}}$ of undirected trees of `G` on `S`. -/
noncomputable def undirTreesOn (G : SimpleGraph V) (S : Finset V) : Finset (SimpleGraph V) :=
  simpleGraphFinset (fun U ↦ G.IsUndirTreeOn (S : Set V) U)

@[simp] theorem mem_undirTreesOn_iff {G U : SimpleGraph V} {S : Finset V} :
    U ∈ undirTreesOn G S ↔ G.IsUndirTreeOn (S : Set V) U := by
  simp [undirTreesOn]

/-- Minimum undirected tree weight
$\nu_{\mathcal{S}} = \min_{\mathsf{T} \in \textsc{T}_{\mathcal{S}}} \Upsilon^{\mathsf{T}}$,
defaulting to `⊤` (`∞`) when $\textsc{T}_{\mathcal{S}} = \emptyset$. -/
noncomputable def nu (G : SimpleGraph V) (p : V → V → ℝ) (S : Finset V) : WithTop ℝ :=
  (undirTreesOn G S).inf (fun U ↦ (undirWeight p U : WithTop ℝ))

lemma nu_def (G : SimpleGraph V) (p : V → V → ℝ) (S : Finset V) :
    nu G p S = (undirTreesOn G S).inf (fun U ↦ (undirWeight p U : WithTop ℝ)) := rfl

/-- Minimal undirected subset trees $\tilde{\textsc{T}}_{\mathcal{S}}$. -/
noncomputable def minUndirTreesOn (G : SimpleGraph V) (p : V → V → ℝ) (S : Finset V) :
    Finset (SimpleGraph V) :=
  simpleGraphFinset (fun U ↦ U ∈ undirTreesOn G S ∧ (undirWeight p U : WithTop ℝ) = nu G p S)

@[simp] theorem mem_minUndirTreesOn_iff {G U : SimpleGraph V} {p : V → V → ℝ} {S : Finset V} :
    U ∈ minUndirTreesOn G p S ↔
      U ∈ undirTreesOn G S ∧ (undirWeight p U : WithTop ℝ) = nu G p S := by
  simp [minUndirTreesOn]

theorem nu_le_undirWeight {G U : SimpleGraph V} {p : V → V → ℝ} {S : Finset V}
    (hU : U ∈ undirTreesOn G S) : nu G p S ≤ (undirWeight p U : WithTop ℝ) :=
  Finset.inf_le hU

theorem exists_mem_minUndirTreesOn {G : SimpleGraph V} (p : V → V → ℝ) {S : Finset V}
    (hne : (undirTreesOn G S).Nonempty) :
    ∃ U, U ∈ minUndirTreesOn G p S := by
  obtain ⟨U, hU, heq⟩ := Finset.exists_mem_eq_inf (undirTreesOn G S) hne
    (fun U ↦ (undirWeight p U : WithTop ℝ))
  exact ⟨U, mem_minUndirTreesOn_iff.mpr ⟨hU, heq.symm⟩⟩

theorem isMinUndirTreesOn_iff_forall {G U : SimpleGraph V} {p : V → V → ℝ} {S : Finset V} :
    U ∈ minUndirTreesOn G p S ↔
      U ∈ undirTreesOn G S ∧ ∀ W ∈ undirTreesOn G S, undirWeight p U ≤ undirWeight p W := by
  rw [mem_minUndirTreesOn_iff]
  refine and_congr_right fun hU ↦ ?_
  constructor
  · intro heq W hW
    exact WithTop.coe_le_coe.mp (heq ▸ nu_le_undirWeight (p := p) hW)
  · intro hmin
    refine le_antisymm ?_ (nu_le_undirWeight hU)
    exact Finset.le_inf fun W hW ↦ WithTop.coe_le_coe.mpr (hmin W hW)

theorem exists_mem_undirTreesOn_of_connected {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) :
    (undirTreesOn G S).Nonempty := by
  obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hconn.exists_isTree_le
  refine ⟨liftSimpleGraph (S : Set V) T₀, mem_undirTreesOn_iff.mpr ?_⟩
  refine ⟨fun u v ⟨hu, hv, huv⟩ ↦ hT₀_le huv, liftSimpleGraph_supportedOn _ _, hS, ?_⟩
  rwa [induce_liftSimpleGraph]

theorem undirTreesOn_nonempty_iff {G : SimpleGraph V} {S : Finset V} :
    (undirTreesOn G S).Nonempty ↔ S.Nonempty ∧ (G.induce (S : Set V)).Connected := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨hS, hconn⟩ ↦ exists_mem_undirTreesOn_of_connected hS hconn⟩
  rw [mem_undirTreesOn_iff, isUndirTreeOn_def] at hU
  exact ⟨hU.2.2.1, hU.2.2.2.connected.mono fun ⟨_, _⟩ ⟨_, _⟩ huv ↦ hU.1 huv⟩

end FiniteUndir

end UndirectedWeightsAndFamilies

section BarrierWeightAndDigraph
variable {V : Type*}

/-- Potential-barrier arc weight $v_{ij} = p_{ij} - p_{ii}$. -/
def barrierWeight (p : V → V → ℝ) (i j : V) : ℝ := p i j - p i i

lemma barrierWeight_def (p : V → V → ℝ) (i j : V) :
    barrierWeight p i j = p i j - p i i := rfl

@[simp] theorem barrierWeight_apply (p : V → V → ℝ) (i j : V) :
    barrierWeight p i j = p i j - p i i := rfl

/-- Shifting all weights of `p` by a constant leaves `barrierWeight p` unchanged. -/
theorem barrierWeight_shift (p : V → V → ℝ) (d : ℝ) (i j : V) :
    barrierWeight (fun x y ↦ p x y + d) i j = barrierWeight p i j := by
  simp [barrierWeight]

/-- Antisymmetric barrier-weight difference $v_{ij} - v_{ji} = p_{jj} - p_{ii}$ for symmetric `p`.
-/
theorem barrierWeight_sub_swap {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) (i j : V) :
    barrierWeight p i j - barrierWeight p j i = p j j - p i i := by
  simp only [barrierWeight, hp i j]
  ring

/-- For symmetric `p`, $v_{ij} < v_{ji} \iff p_{jj} < p_{ii}$. -/
theorem barrierWeight_lt_swap_iff {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) (i j : V) :
    barrierWeight p i j < barrierWeight p j i ↔ p j j < p i i := by
  have h := barrierWeight_sub_swap hp i j
  constructor <;> intro <;> linarith

/-- The barrier digraph `G.toDigraph` of a connected potential graph `G` is strongly connected. -/
theorem toDigraph_isStronglyConnected {G : SimpleGraph V} (hG : G.Connected) :
    G.toDigraph.IsStronglyConnected := by
  intro u v
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => exact .refl
  | @cons a b c hab _ ih => exact .head hab ih

end BarrierWeightAndDigraph

section ClaimOne
variable {V : Type*} [Fintype V]

/-- Shifting potential weights by `d` shifts every undirected $k$-forest weight by `d * (N - k)`,
preserving pairwise weight differences. -/
theorem claim1_weight_diff {G : SimpleGraph V} (p p' : V → V → ℝ) (d : ℝ)
    (hshift : ∀ i j, p i j = p' i j + d) {k : ℕ} {U : SimpleGraph V}
    (hU : U ∈ undirForestsK G k) :
    undirWeight p U - undirWeight p' U = d * ((Fintype.card V - k : ℕ) : ℝ) := by
  have hcard := undirForestK_card_edgeFinset hU
  have hsh := undirWeight_shift p p' d hshift U
  have hsub : (simpleGraphEdgeFinset U).card = Fintype.card V - k := by omega
  rw [hsh, hsub]
  ring

/-- Adding a uniform constant `d` to all weights of a potential graph preserves the family
$\tilde{\textsc{F}}^k$ of minimal $k$-forests. -/
theorem claim1 {G : SimpleGraph V} (p p' : V → V → ℝ) (d : ℝ)
    (hshift : ∀ i j, p i j = p' i j + d) {k : ℕ} (U : SimpleGraph V) :
    U ∈ minUndirForestsK G p k ↔ U ∈ minUndirForestsK G p' k := by
  rw [isMinUndirForestK_iff_forall, isMinUndirForestK_iff_forall]
  refine and_congr_right fun hU ↦ forall₂_congr fun W hW ↦ ?_
  have hU_diff := claim1_weight_diff p p' d hshift hU
  have hW_diff := claim1_weight_diff p p' d hshift hW
  constructor <;> intro <;> linarith

end ClaimOne

section OrientationAndWeights
variable {V : Type*} [Fintype V]

private theorem arcWeight_eq_sum_arcFinset (v : V → V → ℝ) (D : Digraph V) :
    arcWeight v D = ∑ e ∈ arcFinset D, v e.1 e.2 := by
  classical
  simp only [arcWeight_def, arcWeightOn_def, arcFinset]
  rw [← Fintype.sum_prod_type', Finset.sum_filter]

/-- For an oriented digraph `T`, the sum of symmetric edge weights over arcs equals the undirected
edge weight of `T.toSimpleGraphInclusive`. -/
private theorem arcWeight_eq_undirWeight_of_isOriented {p : V → V → ℝ}
    (hp : ∀ i j, p i j = p j i) {T : Digraph V} (hT : T.IsOriented) :
    arcWeight p T = undirWeight p T.toSimpleGraphInclusive := by
  classical
  rw [arcWeight_eq_sum_arcFinset, undirWeight_eq_sum]
  refine Finset.sum_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_arcFinset_iff] at he
    rw [mem_simpleGraphEdgeFinset_iff, SimpleGraph.mem_edgeSet, toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    exact ⟨hT.isLoopless.ne_of_adj he, Or.inl he⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_arcFinset_iff] at he₁ he₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hT he₁ (h1 ▸ h2 ▸ he₂)).elim
  · intro e he
    rw [mem_simpleGraphEdgeFinset_iff] at he
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet, toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at he
    rcases he.2 with hab | hba
    · exact ⟨(a, b), mem_arcFinset_iff.mpr hab, rfl⟩
    · exact ⟨(b, a), mem_arcFinset_iff.mpr hba, Sym2.eq_swap⟩
  · intro e _
    exact (undirEdgeWeight_mk_of_symm hp e.1 e.2).symm

private theorem sum_diag_over_arcFinset_of_isEnteringTreeOn {D T : Digraph V} {S : Finset V}
    {q : V} (hT : D.IsEnteringTreeOn (S : Set V) q T) (p : V → V → ℝ) :
    ∑ e ∈ arcFinset T, p e.1 e.1 = ∑ t ∈ S, p t t - p q q := by
  classical
  have hqS : q ∈ S := Finset.mem_coe.mp hT.root_mem
  have h_bij : ∑ e ∈ arcFinset T, p e.1 e.1 = ∑ t ∈ S.erase q, p t t := by
    refine Finset.sum_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro e he
      rw [mem_arcFinset_iff] at he
      rw [Finset.mem_erase]
      refine ⟨fun h ↦ hT.isSink e.2 (h ▸ he), Finset.mem_coe.mp (hT.supportedOn he).1⟩
    · intro e₁ he₁ e₂ he₂ hfst
      rw [mem_arcFinset_iff] at he₁ he₂
      exact Prod.ext hfst (hT.isEnteringForest.eq_of_adj_left (hfst ▸ he₁) he₂)
    · intro t ht
      rw [Finset.mem_erase] at ht
      have hreach : ReflTransGen T.Adj t q := hT.reaches (Finset.mem_coe.mpr ht.2)
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact (ht.1 rfl).elim
      | @head _ w htw _ => exact ⟨(t, w), mem_arcFinset_iff.mpr htw, rfl⟩
    · intro _ _; rfl
  rw [h_bij, ← Finset.add_sum_erase S (fun t ↦ p t t) hqS]
  ring

/-- Weight formula for forgetting orientation: for `T ∈ \mathcal{T}^{\bullet q}_S` and its
corresponding undirected tree `U = T.toSimpleGraphInclusive`, `U ∈ \textsc{T}_S` and
$\Upsilon^T = \Upsilon^{\mathsf{T}} - \sum_{t \in \mathcal{S}} p_{tt} + p_{qq}$. -/
theorem claim2 {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} {q : V} (hq : q ∈ S) {T : Digraph V}
    (hT : G.toDigraph.IsEnteringTreeOn (S : Set V) q T) :
    T.toSimpleGraphInclusive ∈ undirTreesOn G S ∧
      arcWeight (barrierWeight p) T =
        undirWeight p T.toSimpleGraphInclusive - ∑ t ∈ S, p t t + p q q := by
  have hU : T.toSimpleGraphInclusive ∈ undirTreesOn G S :=
    mem_undirTreesOn_iff.mpr
      ((SimpleGraph.enteringTreeOnEquivUndirTreeOn G (S : Set V) hq ⟨T, hT⟩).2)
  refine ⟨hU, ?_⟩
  have hbar : arcWeight (barrierWeight p) T =
      arcWeight p T - ∑ e ∈ arcFinset T, p e.1 e.1 := by
    rw [arcWeight_eq_sum_arcFinset, arcWeight_eq_sum_arcFinset]
    simp only [barrierWeight, Finset.sum_sub_distrib]
  rw [hbar, arcWeight_eq_undirWeight_of_isOriented hp hT.isEnteringForest.isOriented,
    sum_diag_over_arcFinset_of_isEnteringTreeOn hT p]
  ring

/-- Weight formula for giving orientation: orienting an undirected tree `U ∈ \textsc{T}_S`
toward `q ∈ S` produces `T_q = orientToRootOn U S hq ∈ \mathcal{T}^{\bullet q}_S` with
$\Upsilon^{T_q} = \Upsilon^{\mathsf{T}} - \sum_{t \in \mathcal{S}} p_{tt} + p_{qq}$. -/
theorem claim2_orient {G U : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hU : G.IsUndirTreeOn (S : Set V) U) {q : V} (hq : q ∈ S) :
    SimpleGraph.orientToRootOn U (S : Set V) hq ∈ enteringTreesOn G.toDigraph S q ∧
      arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hq) =
        undirWeight p U - ∑ t ∈ S, p t t + p q q := by
  have hT : G.toDigraph.IsEnteringTreeOn (S : Set V) q
      (SimpleGraph.orientToRootOn U (S : Set V) hq) :=
    SimpleGraph.isEnteringTreeOn_orientToRootOn hU hq
  have hc2 := (claim2 hp hq hT).2
  rw [SimpleGraph.toSimpleGraphInclusive_orientToRootOn hU hq] at hc2
  exact ⟨mem_enteringTreesOn_iff.mpr hT, hc2⟩

/-- Minimality equivalence between directed and undirected subset trees: an entering tree
`T ∈ \mathcal{T}^{\bullet q}_S` is minimal in $\tilde{\mathcal{T}}^{\bullet q}_S$ if and only
if its underlying undirected tree `T.toSimpleGraphInclusive` is minimal in $\tilde{\textsc{T}}_S$.
-/
theorem theorem3 {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} {q : V} (hq : q ∈ S) {T : Digraph V}
    (hT : G.toDigraph.IsEnteringTreeOn (S : Set V) q T) :
    T ∈ minEnteringTreesOnAt G.toDigraph (barrierWeight p) S q ↔
      T.toSimpleGraphInclusive ∈ minUndirTreesOn G p S := by
  classical
  have hT_mem : T ∈ enteringTreesOn G.toDigraph S q := mem_enteringTreesOn_iff.mpr hT
  have hU_mem : T.toSimpleGraphInclusive ∈ undirTreesOn G S := (claim2 hp hq hT).1
  have hw_T := (claim2 hp hq hT).2
  rw [mem_minEnteringTreesOnAt_iff, mem_minUndirTreesOn_iff, lambdaBulletAt_def, nu_def]
  simp only [hT_mem, hU_mem, true_and]
  constructor
  · intro heq
    refine le_antisymm ?_ (Finset.inf_le hU_mem)
    refine Finset.le_inf fun W hW ↦ ?_
    rw [mem_undirTreesOn_iff] at hW
    obtain ⟨hTW_mem, hw_TW⟩ := claim2_orient hp hW hq
    have hle : (arcWeight (barrierWeight p) T : WithTop ℝ) ≤
        (arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn W (S : Set V) hq) : WithTop ℝ) :=
      heq ▸ Finset.inf_le hTW_mem
    rw [WithTop.coe_le_coe, hw_T, hw_TW] at hle
    exact WithTop.coe_le_coe.mpr (by linarith)
  · intro heq
    refine le_antisymm ?_ (Finset.inf_le hT_mem)
    refine Finset.le_inf fun T' hT' ↦ ?_
    rw [mem_enteringTreesOn_iff] at hT'
    obtain ⟨hUT'_mem, hw_T'⟩ := claim2 hp hq hT'
    have hle : (undirWeight p T.toSimpleGraphInclusive : WithTop ℝ) ≤
        (undirWeight p T'.toSimpleGraphInclusive : WithTop ℝ) :=
      heq ▸ Finset.inf_le hUT'_mem
    rw [WithTop.coe_le_coe] at hle
    exact WithTop.coe_le_coe.mpr (by linarith)

/-- Oriented form of minimality equivalence: orienting an undirected tree `U ∈ \textsc{T}_S`
toward `q ∈ S` belongs to $\tilde{\mathcal{T}}^{\bullet q}_S$ iff `U ∈ \tilde{\textsc{T}}_S`. -/
theorem theorem3_orient {G U : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hU : G.IsUndirTreeOn (S : Set V) U) {q : V} (hq : q ∈ S) :
    SimpleGraph.orientToRootOn U (S : Set V) hq ∈
        minEnteringTreesOnAt G.toDigraph (barrierWeight p) S q ↔
      U ∈ minUndirTreesOn G p S := by
  have hT := SimpleGraph.isEnteringTreeOn_orientToRootOn hU hq
  have h3 := theorem3 hp hq hT
  rwa [SimpleGraph.toSimpleGraphInclusive_orientToRootOn hU hq] at h3

/-- Root-difference invariance for a fixed undirected tree `U ∈ \textsc{T}_S` and roots
`q, q' ∈ S`: $\Upsilon^{T_q} - p_{qq} = \Upsilon^{T_{q'}} - p_{q'q'}$. -/
theorem claim3 {G U : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hU : G.IsUndirTreeOn (S : Set V) U) {q q' : V} (hq : q ∈ S)
    (hq' : q' ∈ S) :
    arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hq) - p q q =
      arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hq') - p q' q' := by
  have hq_w := (claim2_orient hp hU hq).2
  have hq'_w := (claim2_orient hp hU hq').2
  linarith

end OrientationAndWeights

section LambdaAndNu
variable {V : Type*} [Fintype V]

/-- Unconditional `WithTop ℝ` formula for rooted barrier tree minima: for any symmetric
potential `p`, subset `S`, and vertex `q ∈ S`,
$\lambda^{\bullet q}_{\mathcal{S}} = \nu_{\mathcal{S}} - \sum_{t \in \mathcal{S}} p_{tt} + p_{qq}$.
-/
theorem lambdaBulletAt_eq_nu (G : SimpleGraph V) {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} {q : V} (hq : q ∈ S) :
    lambdaBulletAt G.toDigraph (barrierWeight p) S q =
      nu G p S + ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) := by
  classical
  rw [lambdaBulletAt_def, nu_def, finset_inf_add_const]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun U hU ↦ ?_
    rw [mem_undirTreesOn_iff] at hU
    obtain ⟨hT_mem, hw⟩ := claim2_orient hp hU hq
    have hle : (enteringTreesOn G.toDigraph S q).inf (fun T ↦
        (arcWeight (barrierWeight p) T : WithTop ℝ)) ≤
        (arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hq) : WithTop ℝ) :=
      Finset.inf_le hT_mem
    have heq : (arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hq) :
        WithTop ℝ) =
        (undirWeight p U : WithTop ℝ) + ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add, hw]
      exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
    exact heq ▸ hle
  · refine Finset.le_inf fun T hT ↦ ?_
    rw [mem_enteringTreesOn_iff] at hT
    obtain ⟨hU_mem, hw⟩ := claim2 hp hq hT
    have hle : (undirTreesOn G S).inf (fun U ↦
        (undirWeight p U : WithTop ℝ) + ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ)) ≤
        (undirWeight p T.toSimpleGraphInclusive : WithTop ℝ) +
          ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) :=
      Finset.inf_le hU_mem
    have heq : (undirWeight p T.toSimpleGraphInclusive : WithTop ℝ) +
        ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) =
        (arcWeight (barrierWeight p) T : WithTop ℝ) := by
      rw [← WithTop.coe_add, hw]
      exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
    exact heq ▸ hle

/-- For $\{q, q'\} \subseteq \mathcal{S}$ with $\tilde{\textsc{T}}_{\mathcal{S}} \neq \emptyset$,
$\lambda^{\bullet q}_{\mathcal{S}}$ and $\lambda^{\bullet q'}_{\mathcal{S}}$ are finite and
$\lambda^{\bullet q}_{\mathcal{S}} - p_{qq} = \lambda^{\bullet q'}_{\mathcal{S}} - p_{q'q'}$.
-/
theorem claim4 {G U : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hU : U ∈ minUndirTreesOn G p S) {q q' : V} (hq : q ∈ S) (hq' : q' ∈ S) :
    lambdaBulletAt G.toDigraph (barrierWeight p) S q ≠ ⊤ ∧
      lambdaBulletAt G.toDigraph (barrierWeight p) S q' ≠ ⊤ ∧
      withTopSub (lambdaBulletAt G.toDigraph (barrierWeight p) S q) (p q q : WithTop ℝ) =
        withTopSub (lambdaBulletAt G.toDigraph (barrierWeight p) S q') (p q' q' : WithTop ℝ) := by
  rw [mem_minUndirTreesOn_iff] at hU
  have hnu : nu G p S = (undirWeight p U : WithTop ℝ) := hU.2.symm
  have hq_eq := lambdaBulletAt_eq_nu G hp hq
  have hq'_eq := lambdaBulletAt_eq_nu G hp hq'
  rw [hnu, ← WithTop.coe_add] at hq_eq hq'_eq
  refine ⟨hq_eq ▸ WithTop.coe_ne_top, hq'_eq ▸ WithTop.coe_ne_top, ?_⟩
  rw [hq_eq, hq'_eq, withTopSub_coe_coe, withTopSub_coe_coe]
  exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)

/-- Unconditional `WithTop ℝ` root-difference invariance for any `q, q' ∈ S`. -/
theorem claim4_withTop (G : SimpleGraph V) {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} {q q' : V} (hq : q ∈ S) (hq' : q' ∈ S) :
    withTopSub (lambdaBulletAt G.toDigraph (barrierWeight p) S q) (p q q : WithTop ℝ) =
      withTopSub (lambdaBulletAt G.toDigraph (barrierWeight p) S q') (p q' q' : WithTop ℝ) := by
  rw [lambdaBulletAt_eq_nu G hp hq, lambdaBulletAt_eq_nu G hp hq', withTopSub_coe, withTopSub_coe,
    add_assoc, add_assoc]
  have h1 : ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) + ((-p q q : ℝ) : WithTop ℝ) =
      ((- ∑ t ∈ S, p t t : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add]; exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  have h2 : ((- ∑ t ∈ S, p t t + p q' q' : ℝ) : WithTop ℝ) + ((-p q' q' : ℝ) : WithTop ℝ) =
      ((- ∑ t ∈ S, p t t : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add]; exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  rw [h1, h2]

/-- Given `U ∈ \tilde{\textsc{T}}_S`, `q ∈ S`, and a minimum-loop vertex `y ∈ S`
($p_{yy} = \min_{t \in S} p_{tt}$),
$\lambda^{\bullet q}_{\mathcal{S}} = \nu_{\mathcal{S}} - \sum_{t \in \mathcal{S}} p_{tt} + p_{qq}$
and $\lambda^\bullet_{\mathcal{S}} = \lambda^{\bullet y}_{\mathcal{S}} = \Upsilon^{T_y}$. -/
theorem claim5 {G U : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hU : U ∈ minUndirTreesOn G p S) {q y : V} (hq : q ∈ S) (hy : y ∈ S)
    (hy_min : ∀ t ∈ S, p y y ≤ p t t) :
    lambdaBulletAt G.toDigraph (barrierWeight p) S q =
        nu G p S + ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) ∧
      lambdaBullet G.toDigraph (barrierWeight p) S =
        lambdaBulletAt G.toDigraph (barrierWeight p) S y ∧
      lambdaBullet G.toDigraph (barrierWeight p) S =
        (arcWeight (barrierWeight p)
          (SimpleGraph.orientToRootOn U (S : Set V) hy) : WithTop ℝ) := by
  have hq_eq := lambdaBulletAt_eq_nu G hp hq
  have hy_eq := lambdaBulletAt_eq_nu G hp hy
  have hU_tree : G.IsUndirTreeOn (S : Set V) U :=
    mem_undirTreesOn_iff.mp (mem_minUndirTreesOn_iff.mp hU).1
  have hnu : nu G p S = (undirWeight p U : WithTop ℝ) := (mem_minUndirTreesOn_iff.mp hU).2.symm
  have hlam_eq : lambdaBullet G.toDigraph (barrierWeight p) S =
      lambdaBulletAt G.toDigraph (barrierWeight p) S y := by
    rw [lambdaBullet_def]
    refine le_antisymm (Finset.inf_le hy) ?_
    refine Finset.le_inf fun t ht ↦ ?_
    rw [hy_eq, lambdaBulletAt_eq_nu G hp ht, hnu, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_le_coe]
    linarith [hy_min t ht]
  have hTy_w : (arcWeight (barrierWeight p) (SimpleGraph.orientToRootOn U (S : Set V) hy) :
      WithTop ℝ) = lambdaBulletAt G.toDigraph (barrierWeight p) S y := by
    rw [(claim2_orient hp hU_tree hy).2, hy_eq, hnu, ← WithTop.coe_add]
    exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  exact ⟨hq_eq, hlam_eq, hlam_eq.trans hTy_w.symm⟩

/-- Directed edges leaving `S` in `G`: pairs `(q, r)` with `q ∈ S`, `r ∉ S`, `G.Adj q r`. -/
noncomputable def boundaryEdgeFinset (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)
    (Classical.decPred _) Finset.univ

lemma boundaryEdgeFinset_def (G : SimpleGraph V) (S : Finset V) :
    boundaryEdgeFinset G S =
      @Finset.filter (V × V) (fun e ↦ e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)
        (Classical.decPred _) Finset.univ := rfl

@[simp] theorem mem_boundaryEdgeFinset_iff {G : SimpleGraph V} {S : Finset V} {e : V × V} :
    e ∈ boundaryEdgeFinset G S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2 := by
  simp [boundaryEdgeFinset_def]

/-- Minimum potential weight $\min_{q \in \mathcal{S}, r \notin \mathcal{S}} p_{qr}$ of an edge of
`G` crossing from `S` to $\overline{\mathcal{S}}$, defaulting to `⊤` (`∞`) when no edge leaves
`S`. -/
noncomputable def boundaryEdgeMinWeight (G : SimpleGraph V) (p : V → V → ℝ) (S : Finset V) :
    WithTop ℝ :=
  (boundaryEdgeFinset G S).inf fun e ↦ (p e.1 e.2 : WithTop ℝ)

lemma boundaryEdgeMinWeight_def (G : SimpleGraph V) (p : V → V → ℝ) (S : Finset V) :
    boundaryEdgeMinWeight G p S = (boundaryEdgeFinset G S).inf fun e ↦ (p e.1 e.2 : WithTop ℝ) :=
  rfl

theorem boundaryEdgeMinWeight_eq_inf_exitingArc (G : SimpleGraph V) (p : V → V → ℝ)
    (S : Finset V) :
    boundaryEdgeMinWeight G p S =
      S.inf fun q ↦ (exitingArcFinset G.toDigraph S q).inf fun r ↦ (p q r : WithTop ℝ) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun q hq ↦ Finset.le_inf fun r hr ↦ ?_
    rw [mem_exitingArcFinset_iff] at hr
    exact Finset.inf_le (f := fun e : V × V ↦ (p e.1 e.2 : WithTop ℝ))
      (mem_boundaryEdgeFinset_iff (e := (q, r)).mpr ⟨hq, hr.1, (hr.2 : G.Adj q r)⟩)
  · refine Finset.le_inf fun e he ↦ ?_
    rw [mem_boundaryEdgeFinset_iff] at he
    exact le_trans (Finset.inf_le he.1)
      (Finset.inf_le (f := fun r ↦ (p e.1 r : WithTop ℝ))
        (mem_exitingArcFinset_iff.mpr ⟨he.2.1, he.2.2⟩))

/-- Exiting-tree minimum in terms of $\nu_{\mathcal{S}}$ and boundary potential weight:
$\lambda^\circ_{\mathcal{S}} = \nu_{\mathcal{S}} - \sum_{t \in \mathcal{S}} p_{tt} +
\min_{q \in \mathcal{S}, r \notin \mathcal{S}} p_{qr}$. -/
theorem claim6 (G : SimpleGraph V) {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i) (S : Finset V) :
    lambdaCirc G.toDigraph (barrierWeight p) S =
      nu G p S + ((- ∑ t ∈ S, p t t : ℝ) : WithTop ℝ) + boundaryEdgeMinWeight G p S := by
  rw [proposition1, boundaryEdgeMinWeight_eq_inf_exitingArc, add_comm (nu G p S + _),
    finset_inf_add_const]
  refine Finset.inf_congr rfl fun q hq ↦ ?_
  rw [lambdaBulletAt_eq_nu G hp hq, exitingArcMinWeight_def]
  have hshift : ((exitingArcFinset G.toDigraph S q).inf fun r ↦
      (barrierWeight p q r : WithTop ℝ)) =
      ((exitingArcFinset G.toDigraph S q).inf fun r ↦ (p q r : WithTop ℝ)) +
        ((-p q q : ℝ) : WithTop ℝ) := by
    rw [finset_inf_add_const]
    refine Finset.inf_congr rfl fun r _ ↦ ?_
    rw [← WithTop.coe_add, barrierWeight_apply, sub_eq_add_neg]
  rw [hshift]
  have hconst : ((- ∑ t ∈ S, p t t + p q q : ℝ) : WithTop ℝ) =
      ((- ∑ t ∈ S, p t t : ℝ) : WithTop ℝ) + (p q q : WithTop ℝ) := by
    rw [← WithTop.coe_add]
  have hcancel : (p q q : WithTop ℝ) + ((-p q q : ℝ) : WithTop ℝ) = (0 : WithTop ℝ) := by
    rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
  rw [hconst]
  calc
    (nu G p S + (((-∑ t ∈ S, p t t : ℝ) : WithTop ℝ) + (p q q : WithTop ℝ))) +
        (((exitingArcFinset G.toDigraph S q).inf fun r ↦ (p q r : WithTop ℝ)) +
          ((-p q q : ℝ) : WithTop ℝ))
      = nu G p S + ((-∑ t ∈ S, p t t : ℝ) : WithTop ℝ) +
          ((p q q : WithTop ℝ) + ((-p q q : ℝ) : WithTop ℝ)) +
          ((exitingArcFinset G.toDigraph S q).inf fun r ↦ (p q r : WithTop ℝ)) := by
            ac_rfl
    _ = ((exitingArcFinset G.toDigraph S q).inf fun r ↦ (p q r : WithTop ℝ)) +
          (nu G p S + ((-∑ t ∈ S, p t t : ℝ) : WithTop ℝ)) := by
            rw [hcancel, add_zero, add_comm]

/-- If `a ∈ S` and `b` satisfy `p a b = boundaryEdgeMinWeight G p S`, then
$\lambda^\circ_{\mathcal{S}} = \lambda^{\bullet a}_{\mathcal{S}} + v_{ab}$. -/
theorem claim7 {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} {a b : V} (ha : a ∈ S)
    (hmin : (p a b : WithTop ℝ) = boundaryEdgeMinWeight G p S) :
    lambdaCirc G.toDigraph (barrierWeight p) S =
      lambdaBulletAt G.toDigraph (barrierWeight p) S a + (barrierWeight p a b : WithTop ℝ) := by
  rw [claim6 G hp S, lambdaBulletAt_eq_nu G hp ha, ← hmin]
  have hsplit : ((- ∑ t ∈ S, p t t + p a a : ℝ) : WithTop ℝ) + (barrierWeight p a b : WithTop ℝ) =
      ((- ∑ t ∈ S, p t t : ℝ) : WithTop ℝ) + (p a b : WithTop ℝ) := by
    rw [← WithTop.coe_add, barrierWeight_apply]
    exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  rw [add_assoc (nu G p S), add_assoc (nu G p S), hsplit]

/-- For any `t, a ∈ S` and `b` achieving `p a b = boundaryEdgeMinWeight G p S`,
$\lambda^\circ_{\mathcal{S}} = \lambda^{\bullet t}_{\mathcal{S}} - p_{tt} + p_{ab}$. -/
theorem claim8 {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} {t a b : V} (ht : t ∈ S) (ha : a ∈ S)
    (hmin : (p a b : WithTop ℝ) = boundaryEdgeMinWeight G p S) :
    lambdaCirc G.toDigraph (barrierWeight p) S =
      withTopSub (lambdaBulletAt G.toDigraph (barrierWeight p) S t) (p t t : WithTop ℝ) +
        (p a b : WithTop ℝ) := by
  have hbar : (barrierWeight p a b : WithTop ℝ) =
      ((-p a a : ℝ) : WithTop ℝ) + (p a b : WithTop ℝ) := by
    rw [← WithTop.coe_add, barrierWeight_apply]
    exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  rw [claim7 hp ha hmin, hbar, ← add_assoc, ← withTopSub_coe, claim4_withTop G hp ha ht]

/-- When `S` is nonempty and induces a connected subgraph of `G`,
$\lambda^\circ_{\mathcal{S}} - \lambda^\bullet_{\mathcal{S}} =
\min_{q \in \mathcal{S}, r \notin \mathcal{S}} p_{qr} - \min_{t \in \mathcal{S}} p_{tt}$. -/
theorem claim9 {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected) :
    withTopSub (lambdaCirc G.toDigraph (barrierWeight p) S)
        (lambdaBullet G.toDigraph (barrierWeight p) S) =
      withTopSub (boundaryEdgeMinWeight G p S) (S.inf fun t ↦ (p t t : WithTop ℝ)) := by
  obtain ⟨U, hU⟩ := exists_mem_minUndirTreesOn p (exists_mem_undirTreesOn_of_connected hS hconn)
  obtain ⟨y, hy, hy_min⟩ := S.exists_min_image (fun t ↦ p t t) hS
  have h5 := claim5 hp hU hy hy hy_min
  have hnu : nu G p S = (undirWeight p U : WithTop ℝ) := (mem_minUndirTreesOn_iff.mp hU).2.symm
  have hinf_y : (S.inf fun t ↦ (p t t : WithTop ℝ)) = (p y y : WithTop ℝ) := by
    refine le_antisymm (Finset.inf_le hy) (Finset.le_inf fun t ht ↦ ?_)
    exact WithTop.coe_le_coe.mpr (hy_min t ht)
  have hlam_y : lambdaBullet G.toDigraph (barrierWeight p) S =
      ((undirWeight p U - ∑ t ∈ S, p t t + p y y : ℝ) : WithTop ℝ) := by
    rw [h5.2.1, h5.1, hnu, ← WithTop.coe_add]
    exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  rw [hinf_y, hlam_y, claim6 G hp S, hnu, ← WithTop.coe_add, withTopSub_coe, withTopSub_coe,
    add_assoc, add_comm (boundaryEdgeMinWeight G p S), ← add_assoc]
  have hc : ((undirWeight p U + -∑ t ∈ S, p t t : ℝ) : WithTop ℝ) +
      ((-(undirWeight p U - ∑ t ∈ S, p t t + p y y) : ℝ) : WithTop ℝ) =
      ((-p y y : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add]
    exact congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (by ring)
  rw [hc, add_comm]

/-- Given explicit minimizers `y ∈ S` for `p_{tt}` and `(a, b)` for
`boundaryEdgeMinWeight G p S`,
$\lambda^\circ_{\mathcal{S}} = \lambda^\bullet_{\mathcal{S}} - p_{yy} + p_{ab}$. -/
theorem claim9_eq_sub_add {G : SimpleGraph V} {p : V → V → ℝ} (hp : ∀ i j, p i j = p j i)
    {S : Finset V} (hS : S.Nonempty) (hconn : (G.induce (S : Set V)).Connected)
    {y a b : V} (hy : y ∈ S) (hy_min : ∀ t ∈ S, p y y ≤ p t t)
    (ha : a ∈ S) (hmin : (p a b : WithTop ℝ) = boundaryEdgeMinWeight G p S) :
    lambdaCirc G.toDigraph (barrierWeight p) S =
      withTopSub (lambdaBullet G.toDigraph (barrierWeight p) S) (p y y : WithTop ℝ) +
        (p a b : WithTop ℝ) := by
  obtain ⟨U, hU⟩ := exists_mem_minUndirTreesOn p (exists_mem_undirTreesOn_of_connected hS hconn)
  have h5 := claim5 hp hU hy hy hy_min
  rw [h5.2.1]
  exact claim8 hp hy ha hmin

end LambdaAndNu

end Papers.arxiv_2504_14484
