module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Manas, "Sorting with constraints",
   arXiv:2509.02616, https://arxiv.org/abs/2509.02616. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.QueriedPairs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.Linarith
import all Cslib.Algorithms.Lean.Sort.Merge

/-!
# Core Definitions for Sorting with Constraints

Foundational graph, orientation, query-oracle, and Hamiltonian-path definitions for the
formalization of A. Manas, "Sorting with constraints" (`arXiv:2509.02616`, Sections 1–2).

## Main definitions

- `Papers.arxiv_2509_02616.IsAcyclic`: acyclicity of a `Digraph V`.
- `Papers.arxiv_2509_02616.IsOrientation`: orientation of an undirected `SimpleGraph V`.
- `Papers.arxiv_2509_02616.IsAcyclicOrientation`: acyclic orientation of `G`.
- `Papers.arxiv_2509_02616.reverseDigraph`: edge-reversed digraph.
- `Papers.arxiv_2509_02616.inducedDigraph`: induced subdigraph on a `Finset V`.
- `Papers.arxiv_2509_02616.HasNoEmptyInduced`: every `k`-vertex induced subdigraph has an edge.
- `Papers.arxiv_2509_02616.IsProbeOracle`: comparison oracle answering `LEQuery.le u v` on edges
  of `G` according to `D`.
- `Papers.arxiv_2509_02616.OnlyValidProbes`: every queried pair is an edge of `G`.
- `Papers.arxiv_2509_02616.IsHamiltonianPath`: directed Hamiltonian path in a digraph.

## Main results

- `Papers.arxiv_2509_02616.hasNoEmptyInduced_iff_compl_cliqueFree`: `HasNoEmptyInduced D k`
  is equivalent to `Gᶜ.CliqueFree k` for any orientation `D` of `G`.
- `Papers.arxiv_2509_02616.onlyValidProbes_mergeSort_of_clique` and
  `Papers.arxiv_2509_02616.mergeSort_sorted_of_clique`: `Cslib.Query.mergeSort` queries only
  allowed edges and sorts any clique of `G` strictly by `D.Adj`.
- `Papers.arxiv_2509_02616.isHamiltonianPath_unique`: a Hamiltonian path in a DAG is uniquely
  determined by the DAG.
-/

public section

namespace Papers.arxiv_2509_02616

open Cslib Cslib.FreeM Cslib.Query

/-! ### Acyclic Digraphs and Orientations -/

section Digraphs

variable {V : Type*}

/-- A directed graph `D` is acyclic (a DAG) if no vertex has a nonempty directed path to itself. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen D.Adj v v

/-- `D` is an orientation of the simple graph `G`: every directed edge of `D` underlies an edge
of `G`, every edge of `G` is oriented in at least one direction, and no edge is oriented in both
directions. -/
structure IsOrientation (G : SimpleGraph V) (D : Digraph V) : Prop where
  /-- Every directed edge of `D` is an undirected edge of `G`. -/
  adj_of_dir : ∀ {u v : V}, D.Adj u v → G.Adj u v
  /-- Every undirected edge of `G` receives at least one orientation in `D`. -/
  dir_of_adj : ∀ {u v : V}, G.Adj u v → D.Adj u v ∨ D.Adj v u
  /-- No pair of vertices has directed edges in both directions. -/
  asymm : ∀ {u v : V}, D.Adj u v → ¬ D.Adj v u

/-- `D` is an acyclic orientation of the undirected graph `G`. -/
structure IsAcyclicOrientation (G : SimpleGraph V) (D : Digraph V) : Prop
    extends IsOrientation G D where
  /-- The directed graph `D` has no directed cycles. -/
  acyclic : IsAcyclic D

/-- The digraph obtained by reversing every directed edge of `D`. -/
def reverseDigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj v u

/-- The subdigraph of `D` induced on a finite vertex subset `S`. -/
def inducedDigraph (D : Digraph V) (S : Finset V) : Digraph S where
  Adj u v := D.Adj u.1 v.1

/-- Every induced subdigraph of `D` on `k` vertices contains at least one directed edge. -/
def HasNoEmptyInduced (D : Digraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.card = k → ∃ u ∈ S, ∃ v ∈ S, D.Adj u v

/-- Characterization of `HasNoEmptyInduced`. -/
theorem hasNoEmptyInduced_iff (D : Digraph V) (k : ℕ) :
    HasNoEmptyInduced D k ↔ ∀ S : Finset V, S.card = k → ∃ u ∈ S, ∃ v ∈ S, D.Adj u v :=
  Iff.rfl

@[simp]
theorem reverseDigraph_adj (D : Digraph V) (u v : V) :
    (reverseDigraph D).Adj u v ↔ D.Adj v u :=
  Iff.rfl

@[simp]
theorem reverseDigraph_reverseDigraph (D : Digraph V) :
    reverseDigraph (reverseDigraph D) = D := by
  ext u v
  rfl

@[simp]
theorem inducedDigraph_adj (D : Digraph V) (S : Finset V) (u v : S) :
    (inducedDigraph D S).Adj u v ↔ D.Adj u.1 v.1 :=
  Iff.rfl

/-- Reachability in `reverseDigraph D` is the transpose of reachability in `D`. -/
theorem transGen_reverseDigraph_iff (D : Digraph V) (u v : V) :
    Relation.TransGen (reverseDigraph D).Adj u v ↔ Relation.TransGen D.Adj v u := by
  exact Relation.transGen_swap (r := D.Adj)

/-- Characterization of `IsAcyclic`: no vertex has a nonempty directed cycle to itself. -/
theorem isAcyclic_iff (D : Digraph V) :
    IsAcyclic D ↔ ∀ v : V, ¬ Relation.TransGen D.Adj v v :=
  Iff.rfl

/-- An acyclic digraph has no nonempty directed cycle at any vertex. -/
theorem IsAcyclic.not_transGen_self {D : Digraph V} (hD : IsAcyclic D) (v : V) :
    ¬ Relation.TransGen D.Adj v v :=
  hD v

/-- An acyclic digraph has no self-loops. -/
theorem IsAcyclic.not_adj_self {D : Digraph V} (hD : IsAcyclic D) (v : V) : ¬ D.Adj v v :=
  fun h ↦ hD v (Relation.TransGen.single h)

/-- An acyclic digraph is asymmetric. -/
theorem IsAcyclic.asymm {D : Digraph V} (hD : IsAcyclic D) {u v : V}
    (huv : D.Adj u v) : ¬ D.Adj v u :=
  fun hvu ↦ hD u (Relation.TransGen.tail (Relation.TransGen.single huv) hvu)

/-- Reachability in an acyclic digraph is asymmetric. -/
theorem IsAcyclic.transGen_asymm {D : Digraph V} (hD : IsAcyclic D) {u v : V}
    (huv : Relation.TransGen D.Adj u v) : ¬ Relation.TransGen D.Adj v u :=
  fun hvu ↦ hD u (Relation.TransGen.trans huv hvu)

/-- Distinctness of vertices linked by a directed path in an acyclic digraph. -/
theorem IsAcyclic.ne_of_transGen {D : Digraph V} (hD : IsAcyclic D) {u v : V}
    (huv : Relation.TransGen D.Adj u v) : u ≠ v := by
  rintro rfl
  exact hD u huv

/-- Distinctness of endpoints of an edge in an acyclic digraph. -/
theorem IsAcyclic.ne_of_adj {D : Digraph V} (hD : IsAcyclic D) {u v : V}
    (huv : D.Adj u v) : u ≠ v :=
  hD.ne_of_transGen (Relation.TransGen.single huv)

/-- Reversing an acyclic digraph preserves acyclicity. -/
theorem isAcyclic_reverseDigraph_iff (D : Digraph V) :
    IsAcyclic (reverseDigraph D) ↔ IsAcyclic D := by
  constructor <;> intro h v hv
  · exact h v ((transGen_reverseDigraph_iff D v v).mpr hv)
  · exact h v ((transGen_reverseDigraph_iff D v v).mp hv)

/-- An induced subdigraph of an acyclic digraph is acyclic. -/
theorem IsAcyclic.induced {D : Digraph V} (hD : IsAcyclic D) (S : Finset V) :
    IsAcyclic (inducedDigraph D S) := by
  intro v hv
  have hlift : Relation.TransGen D.Adj v.1 v.1 :=
    Relation.TransGen.lift Subtype.val (fun _ _ h ↦ h) v v hv
  exact hD v.1 hlift

/-- Directed paths in an induced subdigraph lift to directed paths in the ambient digraph. -/
theorem transGen_inducedDigraph_to_ambient {D : Digraph V} {S : Finset V} {u v : S}
    (h : Relation.TransGen (inducedDigraph D S).Adj u v) :
    Relation.TransGen D.Adj u.1 v.1 :=
  Relation.TransGen.lift Subtype.val (fun _ _ h' ↦ h') u v h

/-- Every acyclic digraph admits a linear order extending its adjacency relation. -/
theorem IsAcyclic.exists_linearExtension {D : Digraph V} (hD : IsAcyclic D) :
    ∃ r : V → V → Prop, IsLinearOrder V r ∧ ∀ u v, D.Adj u v → r u v := by
  have hAnti : Std.Antisymm (Relation.ReflTransGen D.Adj) := by
    refine ⟨fun a b hab hba ↦ ?_⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab'
    · rfl
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with rfl | hba'
      · rfl
      · exact False.elim (hD.transGen_asymm hab' hba')
  have hPO : IsPartialOrder V (Relation.ReflTransGen D.Adj) :=
    { refl := fun a ↦ Relation.ReflTransGen.refl
      trans := fun _ _ _ h1 h2 ↦ Relation.ReflTransGen.trans h1 h2
      antisymm := hAnti.antisymm }
  obtain ⟨r, hrLin, hrExt⟩ := extend_partialOrder (Relation.ReflTransGen D.Adj)
  exact ⟨r, hrLin, fun u v huv ↦ hrExt u v (Relation.ReflTransGen.single huv)⟩

/-- For an orientation `D` of `G`, undirected adjacency equals symmetric directed adjacency. -/
theorem IsOrientation.adj_iff {G : SimpleGraph V} {D : Digraph V} (hO : IsOrientation G D)
    (u v : V) : G.Adj u v ↔ D.Adj u v ∨ D.Adj v u :=
  ⟨hO.dir_of_adj, fun h ↦ h.elim hO.adj_of_dir (fun hvu ↦ (hO.adj_of_dir hvu).symm)⟩

/-- The inclusive underlying simple graph of an orientation `D` of `G` equals `G`. -/
theorem IsOrientation.toSimpleGraphInclusive_eq {G : SimpleGraph V} {D : Digraph V}
    (hO : IsOrientation G D) : D.toSimpleGraphInclusive = G := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, hO.adj_iff]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro h
    refine ⟨?_, h⟩
    have hadj : G.Adj u v := (hO.adj_iff u v).mpr h
    exact G.ne_of_adj hadj

/-- Reversing an orientation yields an orientation of the same simple graph. -/
theorem isOrientation_reverseDigraph_iff (G : SimpleGraph V) (D : Digraph V) :
    IsOrientation G (reverseDigraph D) ↔ IsOrientation G D := by
  constructor <;> intro h
  · exact
      { adj_of_dir := fun huv ↦ (h.adj_of_dir huv).symm
        dir_of_adj := fun huv ↦ (h.dir_of_adj huv).symm
        asymm := fun huv hvu ↦ h.asymm hvu huv }
  · exact
      { adj_of_dir := fun huv ↦ (h.adj_of_dir huv).symm
        dir_of_adj := fun huv ↦ (h.dir_of_adj huv).symm
        asymm := fun huv hvu ↦ h.asymm hvu huv }

/-- Reversing an acyclic orientation yields an acyclic orientation of the same simple graph. -/
theorem isAcyclicOrientation_reverseDigraph_iff (G : SimpleGraph V) (D : Digraph V) :
    IsAcyclicOrientation G (reverseDigraph D) ↔ IsAcyclicOrientation G D := by
  constructor <;> intro h
  · exact
      { toIsOrientation := (isOrientation_reverseDigraph_iff G D).mp h.toIsOrientation
        acyclic := (isAcyclic_reverseDigraph_iff D).mp h.acyclic }
  · exact
      { toIsOrientation := (isOrientation_reverseDigraph_iff G D).mpr h.toIsOrientation
        acyclic := (isAcyclic_reverseDigraph_iff D).mpr h.acyclic }

/-- In an acyclic orientation `D` of `G`, an edge of `G` is directed from `u` to `v` if there is a
directed path from `u` to `v` in `D`. -/
theorem IsAcyclicOrientation.adj_of_transGen {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {u v : V} (hG : G.Adj u v)
    (hpath : Relation.TransGen D.Adj u v) : D.Adj u v := by
  rcases hOD.dir_of_adj hG with huv | hvu
  · exact huv
  · exact False.elim (hOD.acyclic.transGen_asymm hpath (Relation.TransGen.single hvu))

/-- Reversing `D` preserves `HasNoEmptyInduced D k`. -/
theorem hasNoEmptyInduced_reverseDigraph_iff (D : Digraph V) (k : ℕ) :
    HasNoEmptyInduced (reverseDigraph D) k ↔ HasNoEmptyInduced D k := by
  constructor <;> intro h S hS
  · obtain ⟨u, hu, v, hv, huv⟩ := h S hS
    exact ⟨v, hv, u, hu, huv⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := h S hS
    exact ⟨v, hv, u, hu, huv⟩

/-- `HasNoEmptyInduced` is hereditary on induced subdigraphs. -/
theorem HasNoEmptyInduced.induced {D : Digraph V} {k : ℕ} (h : HasNoEmptyInduced D k)
    (T : Finset V) : HasNoEmptyInduced (inducedDigraph D T) k := by
  classical
  intro S hS
  let S' : Finset V := S.image Subtype.val
  have hcard : S'.card = k := by
    rw [Finset.card_image_of_injective S Subtype.val_injective, hS]
  obtain ⟨u, hu, v, hv, huv⟩ := h S' hcard
  rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
  rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
  exact ⟨u', hu', v', hv', huv⟩

/-- For an orientation `D` of `G`, every `k`-vertex induced subdigraph of `D` has an edge if and
only if the forbidden graph `Gᶜ` is `k`-clique-free. -/
theorem hasNoEmptyInduced_iff_compl_cliqueFree {G : SimpleGraph V} {D : Digraph V}
    (hO : IsOrientation G D) (k : ℕ) :
    HasNoEmptyInduced D k ↔ Gᶜ.CliqueFree k := by
  constructor
  · intro h S hS
    obtain ⟨u, hu, v, hv, huv⟩ := h S hS.card_eq
    have hG : G.Adj u v := hO.adj_of_dir huv
    have hne : u ≠ v := G.ne_of_adj hG
    have hcompl : Gᶜ.Adj u v := hS.isClique hu hv hne
    exact hcompl.2 hG
  · intro hCF S hS
    have hnot : ¬ Gᶜ.IsClique (S : Set V) := fun hC ↦ hCF S ⟨hC, hS⟩
    rw [SimpleGraph.not_isClique_iff] at hnot
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hne, hnadj⟩ := hnot
    have huv_ne : u ≠ v := fun heq ↦ hne (Subtype.ext heq)
    have hG : G.Adj u v := by
      by_contra hno
      exact hnadj ⟨huv_ne, hno⟩
    rcases hO.dir_of_adj hG with huv | hvu
    · exact ⟨u, hu, v, hv, huv⟩
    · exact ⟨v, hv, u, hu, hvu⟩

/-- For any finite vertex type and orientation `D` of `G`, every induced subdigraph on
`ω(Gᶜ) + 1` vertices contains at least one directed edge. -/
theorem hasNoEmptyInduced_cliqueNum_succ [Finite V] {G : SimpleGraph V} {D : Digraph V}
    (hO : IsOrientation G D) :
    HasNoEmptyInduced D (Gᶜ.cliqueNum + 1) := by
  rw [hasNoEmptyInduced_iff_compl_cliqueFree hO]
  intro S hS
  have hle : S.card ≤ Gᶜ.cliqueNum := hS.isClique.card_le_cliqueNum
  have heq : S.card = Gᶜ.cliqueNum + 1 := hS.card_eq
  omega

/-- On a finite acyclic digraph with more than `10 * k` vertices and no empty `k`-vertex induced
subdigraph, necessarily `2 ≤ k`. -/
theorem two_le_of_hasNoEmptyInduced [Fintype V] {D : Digraph V} {k : ℕ}
    (hA : IsAcyclic D) (hNo : HasNoEmptyInduced D k) (hn : 10 * k < Fintype.card V) :
    2 ≤ k := by
  by_contra hk
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · obtain ⟨u, hu, _⟩ := hNo ∅ Finset.card_empty
    exact (Finset.notMem_empty u hu).elim
  · have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨u, hu, w, hw, huw⟩ := hNo {v} (Finset.card_singleton v)
    rw [Finset.mem_singleton] at hu hw
    rw [hu, hw] at huw
    exact hA.not_adj_self v huw

/-! ### Hamiltonian Paths in DAGs -/

/-- A list `l` is a directed Hamiltonian path in `D` if it visits every vertex of `V` exactly
once and every consecutive pair is a directed edge of `D`. -/
structure IsHamiltonianPath (D : Digraph V) (l : List V) : Prop where
  /-- No vertex appears twice in `l`. -/
  nodup : l.Nodup
  /-- Every vertex of `V` occurs in `l`. -/
  complete : ∀ v : V, v ∈ l
  /-- Every consecutive pair in `l` is a directed edge of `D`. -/
  chain : l.IsChain D.Adj

private theorem transGen_of_isChain_getElem {r : V → V → Prop} {l : List V}
    (hc : l.IsChain r) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    Relation.TransGen r l[i] l[j] := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : r l[k] l[k + 1] := by
      have hiff := List.isChain_iff_getElem.mp hc k (by omega)
      exact hiff
    by_cases hik : i = k
    · subst hik
      exact Relation.TransGen.single hstep
    · have hik' : i < k := by omega
      exact Relation.TransGen.tail (ih (by omega) hik') hstep

/-- An acyclic digraph contains at most one directed Hamiltonian path. Thus recovering `D`
uniquely determines the Hamiltonian path when one exists, with zero additional probes. -/
theorem isHamiltonianPath_unique {D : Digraph V} (hD : IsAcyclic D) {l₁ l₂ : List V}
    (h₁ : IsHamiltonianPath D l₁) (h₂ : IsHamiltonianPath D l₂) : l₁ = l₂ := by
  have hperm : l₁.Perm l₂ :=
    (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr fun v ↦
      ⟨fun _ ↦ h₂.complete v, fun _ ↦ h₁.complete v⟩
  have hlen : l₁.length = l₂.length := hperm.length_eq
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  by_contra hne
  obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem (h₂.complete l₁[i])
  obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem (h₁.complete l₂[i])
  -- Inductively compare prefixes by choosing the minimal index where `l₁` and `l₂` differ.
  have hdiff : ∃ m : ℕ, ∃ hm₁ : m < l₁.length, ∃ hm₂ : m < l₂.length, l₁[m] ≠ l₂[m] :=
    ⟨i, hi₁, hi₂, hne⟩
  classical
  let m := Nat.find hdiff
  have hm_spec : ∃ hm₁ : m < l₁.length, ∃ hm₂ : m < l₂.length, l₁[m] ≠ l₂[m] :=
    Nat.find_spec hdiff
  rcases hm_spec with ⟨hm₁, hm₂, hm_ne⟩
  have hm_min : ∀ t, t < m → ∀ (ht₁ : t < l₁.length) (ht₂ : t < l₂.length), l₁[t] = l₂[t] := by
    intro t ht ht₁ ht₂
    by_contra hne_t
    exact Nat.find_min hdiff ht ⟨ht₁, ht₂, hne_t⟩
  obtain ⟨j', hj', hlj'⟩ := List.getElem_of_mem (h₂.complete l₁[m])
  obtain ⟨k', hk', hlk'⟩ := List.getElem_of_mem (h₁.complete l₂[m])
  have hmj : m < j' := by
    by_contra hle
    have hlt_or_eq : j' < m ∨ j' = m := by omega
    rcases hlt_or_eq with hlt | rfl
    · have heq := hm_min j' hlt (by omega) hj'
      have hdup : l₁[j'] = l₁[m] := heq.trans hlj'
      have := (List.Nodup.getElem_inj_iff h₁.nodup).mp hdup
      omega
    · exact hm_ne hlj'.symm
  have hmk : m < k' := by
    by_contra hle
    have hlt_or_eq : k' < m ∨ k' = m := by omega
    rcases hlt_or_eq with hlt | rfl
    · have heq := hm_min k' hlt hk' (by omega)
      have hdup : l₂[k'] = l₂[m] := heq.symm.trans hlk'
      have := (List.Nodup.getElem_inj_iff h₂.nodup).mp hdup
      omega
    · exact hm_ne hlk'
  have hpath1 : Relation.TransGen D.Adj l₂[m] l₁[m] := by
    rw [← hlj']
    exact transGen_of_isChain_getElem h₂.chain hm₂ hj' hmj
  have hpath2 : Relation.TransGen D.Adj l₁[m] l₂[m] := by
    rw [← hlk']
    exact transGen_of_isChain_getElem h₁.chain hm₁ hk' hmk
  exact hD.transGen_asymm hpath2 hpath1

end Digraphs

/-! ### Comparison Probe Oracles and Valid-Probe Tracking -/

section Oracles

variable {V : Type}

/-- An oracle answers comparison probes `LEQuery.le u v` faithfully with respect to `(G, D)` if
on every allowed edge `(u, v)` of `G` it returns `true` iff `D.Adj u v`. -/
def IsProbeOracle (G : SimpleGraph V) (D : Digraph V)
    (oracle : {ι : Type} → LEQuery V ι → ι) : Prop :=
  ∀ u v : V, G.Adj u v → (oracle (.le u v) = true ↔ D.Adj u v)

/-- The canonical comparison probe oracle induced by a decidable digraph `D`. -/
def probeOracle (D : Digraph V) [DecidableRel D.Adj] : {ι : Type} → LEQuery V ι → ι :=
  LEQuery.oracleOf fun u v ↦ decide (D.Adj u v)

/-- Characterization of `IsProbeOracle`. -/
theorem isProbeOracle_iff (G : SimpleGraph V) (D : Digraph V)
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    IsProbeOracle G D oracle ↔ ∀ u v : V, G.Adj u v → (oracle (.le u v) = true ↔ D.Adj u v) :=
  Iff.rfl

/-- A faithful probe oracle answers `true` on an edge `(u, v)` of `G` iff `D.Adj u v`. -/
theorem IsProbeOracle.eq_true_iff {G : SimpleGraph V} {D : Digraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) {u v : V} (hG : G.Adj u v) :
    oracle (.le u v) = true ↔ D.Adj u v :=
  hP u v hG

/-- Evaluating `probeOracle D` on a comparison query returns `decide (D.Adj u v)`. -/
@[simp]
theorem probeOracle_le (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    probeOracle D (.le u v) = decide (D.Adj u v) :=
  LEQuery.oracleOf_le (fun a b ↦ decide (D.Adj a b)) u v

/-- `probeOracle D` satisfies `IsProbeOracle G D` for every graph `G`. -/
theorem isProbeOracle_probeOracle (G : SimpleGraph V) (D : Digraph V) [DecidableRel D.Adj] :
    IsProbeOracle G D (probeOracle D) := by
  intro u v _
  simp [probeOracle, LEQuery.oracleOf_le]

/-- Under an orientation `D` of `G`, a faithful probe oracle returns `false` on an edge `(u, v)`
iff `D.Adj v u`. -/
theorem IsProbeOracle.eq_false_iff {G : SimpleGraph V} {D : Digraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι}
    (hO : IsOrientation G D) (hP : IsProbeOracle G D oracle)
    {u v : V} (hG : G.Adj u v) :
    oracle (.le u v) = false ↔ D.Adj v u := by
  have ht := hP u v hG
  constructor
  · intro hf
    rcases hO.dir_of_adj hG with huv | hvu
    · exact absurd (ht.mpr huv) (by simp [hf])
    · exact hvu
  · intro hvu
    cases h : oracle (.le u v)
    · rfl
    · exact absurd (ht.mp h) (fun huv ↦ hO.asymm huv hvu)

/-- Every pair queried during the execution of `p` under `oracle` is an allowed edge of `G`. -/
def OnlyValidProbes {α : Type} (G : SimpleGraph V)
    (oracle : {ι : Type} → LEQuery V ι → ι) (p : FreeM (LEQuery V) α) : Prop :=
  ∀ u v : V, (u, v) ∈ LEQuery.queriedPairs oracle p → G.Adj u v

/-- Characterization of `OnlyValidProbes`. -/
theorem onlyValidProbes_iff {α : Type} (G : SimpleGraph V)
    (oracle : {ι : Type} → LEQuery V ι → ι) (p : FreeM (LEQuery V) α) :
    OnlyValidProbes G oracle p ↔
      ∀ u v : V, (u, v) ∈ LEQuery.queriedPairs oracle p → G.Adj u v :=
  Iff.rfl

/-- `LEQuery.queriedPairs` distributes over monadic bind. -/
theorem queriedPairs_bind {α β : Type} (oracle : {ι : Type} → LEQuery V ι → ι)
    (t : FreeM (LEQuery V) α) (f : α → FreeM (LEQuery V) β) :
    LEQuery.queriedPairs oracle (t >>= f) =
      LEQuery.queriedPairs oracle t ++ LEQuery.queriedPairs oracle (f (t.eval oracle)) := by
  induction t with
  | pure a =>
    rw [LawfulMonad.pure_bind, LEQuery.queriedPairs_pure, FreeM.eval_pure, List.nil_append]
  | lift_bind op cont ih =>
    rcases op with ⟨a, b⟩
    rw [FreeM.bind_eq_bind, bind_assoc, LEQuery.queriedPairs_liftBind,
      LEQuery.queriedPairs_liftBind, FreeM.eval_liftBind, List.cons_append, ih]

/-- `LEQuery.queriedPairs` is unchanged by `Functor.map`. -/
theorem queriedPairs_map {α β : Type} (oracle : {ι : Type} → LEQuery V ι → ι)
    (t : FreeM (LEQuery V) α) (f : α → β) :
    LEQuery.queriedPairs oracle (f <$> t) = LEQuery.queriedPairs oracle t := by
  rw [map_eq_pure_bind, queriedPairs_bind]
  simp only [LEQuery.queriedPairs_pure, List.append_nil]

/-- `LEQuery.queriedPairs` of a single `LEQuery.ask` is the singleton pair. -/
theorem queriedPairs_ask (oracle : {ι : Type} → LEQuery V ι → ι) (a b : V) :
    LEQuery.queriedPairs oracle (LEQuery.ask a b) = [(a, b)] := by
  have h : LEQuery.ask a b = (FreeM.lift (LEQuery.le a b) >>= pure) := by
    rw [_root_.bind_pure]
  rw [h, LEQuery.queriedPairs_liftBind, LEQuery.queriedPairs_pure]

/-- `pure` makes no invalid probes. -/
theorem onlyValidProbes_pure {α : Type} (G : SimpleGraph V)
    (oracle : {ι : Type} → LEQuery V ι → ι) (a : α) :
    OnlyValidProbes G oracle (pure a) := by
  intro u v h
  simp only [LEQuery.queriedPairs_pure, List.not_mem_nil] at h

/-- Asking about an edge of `G` makes only valid probes. -/
theorem onlyValidProbes_ask {G : SimpleGraph V} (oracle : {ι : Type} → LEQuery V ι → ι)
    {a b : V} (h : G.Adj a b) :
    OnlyValidProbes G oracle (LEQuery.ask a b) := by
  intro u v hmem
  rw [queriedPairs_ask, List.mem_singleton] at hmem
  rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
  exact h

/-- `OnlyValidProbes` is preserved by monadic bind. -/
theorem onlyValidProbes_bind {α β : Type} {G : SimpleGraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι}
    {t : FreeM (LEQuery V) α} {f : α → FreeM (LEQuery V) β}
    (ht : OnlyValidProbes G oracle t)
    (hf : OnlyValidProbes G oracle (f (t.eval oracle))) :
    OnlyValidProbes G oracle (t >>= f) := by
  intro u v hmem
  rw [queriedPairs_bind, List.mem_append] at hmem
  exact hmem.elim (ht u v) (hf u v)

/-- `OnlyValidProbes` is preserved by `Functor.map`. -/
theorem onlyValidProbes_map {α β : Type} {G : SimpleGraph V}
    {oracle : {ι : Type} → LEQuery V ι → ι}
    {t : FreeM (LEQuery V) α} (f : α → β) (ht : OnlyValidProbes G oracle t) :
    OnlyValidProbes G oracle (f <$> t) := by
  intro u v hmem
  rw [queriedPairs_map] at hmem
  exact ht u v hmem

/-- Every pair compared by `Cslib.Query.merge xs ys` has first entry in `xs` and second in `ys`. -/
theorem queriedPairs_merge_mem (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ (xs ys : List V) {a b : V},
      (a, b) ∈ LEQuery.queriedPairs oracle (merge xs ys) → a ∈ xs ∧ b ∈ ys
  | [], ys, _, _, h => by
    have h0 : merge ([] : List V) ys = pure ys := List.nil_mergeM ys LEQuery.ask
    rw [h0, LEQuery.queriedPairs_pure] at h
    exact (List.not_mem_nil h).elim
  | x :: xs', [], _, _, h => by
    have h0 : merge (x :: xs') ([] : List V) = pure (x :: xs') :=
      List.mergeM_right (x :: xs') LEQuery.ask
    rw [h0, LEQuery.queriedPairs_pure] at h
    exact (List.not_mem_nil h).elim
  | x :: xs', y :: ys', a, b, h => by
    have hstep : merge (x :: xs') (y :: ys') =
        (LEQuery.ask x y >>= fun c ↦
          if c then (x :: ·) <$> merge xs' (y :: ys')
          else (y :: ·) <$> merge (x :: xs') ys') := by
      have hc := List.cons_mergeM_cons (m := FreeM (LEQuery V)) x y xs' ys' LEQuery.ask
      simpa only [map_eq_pure_bind, bind_assoc] using hc
    rw [hstep, queriedPairs_bind, queriedPairs_ask, List.mem_append, List.mem_singleton] at h
    rcases h with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, List.mem_cons_self⟩
    · rw [LEQuery.eval_ask] at htail
      split_ifs at htail with hc
      · rw [queriedPairs_map] at htail
        obtain ⟨ha, hb⟩ := queriedPairs_merge_mem oracle xs' (y :: ys') htail
        exact ⟨List.mem_cons_of_mem x ha, hb⟩
      · rw [queriedPairs_map] at htail
        obtain ⟨ha, hb⟩ := queriedPairs_merge_mem oracle (x :: xs') ys' htail
        exact ⟨ha, List.mem_cons_of_mem y hb⟩
termination_by xs ys => xs.length + ys.length

/-- Every pair compared by `Cslib.Query.mergeSort xs` on a duplicate-free list `xs` consists of two
distinct elements of `xs`. -/
theorem queriedPairs_mergeSort_mem_ne (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ {xs : List V}, xs.Nodup → ∀ {a b : V},
      (a, b) ∈ LEQuery.queriedPairs oracle (mergeSort xs) → a ∈ xs ∧ b ∈ xs ∧ a ≠ b
  | [], _, _, _, h => by
    have h0 : mergeSort ([] : List V) = pure [] := List.mergeSortM_nil LEQuery.ask
    rw [h0, LEQuery.queriedPairs_pure] at h
    exact (List.not_mem_nil h).elim
  | [x], _, _, _, h => by
    have h0 : mergeSort [x] = pure [x] := List.mergeSortM_singleton x LEQuery.ask
    rw [h0, LEQuery.queriedPairs_pure] at h
    exact (List.not_mem_nil h).elim
  | x :: y :: zs, hnd, a, b, h => by
    have hsplit_eq : (x :: y :: zs).split.1 ++ (x :: y :: zs).split.2 = x :: y :: zs :=
      List.split_fst_append_split_snd (x :: y :: zs)
    have hlen₁ : (x :: y :: zs).split.1.length < (x :: y :: zs).length := by
      have h1 := (List.MergeSort.Internal.splitInTwo ⟨x :: y :: zs, rfl⟩).1.2
      rw [List.splitInTwo_fst] at h1
      simp only [List.length_cons] at h1 ⊢
      omega
    have hlen₂ : (x :: y :: zs).split.2.length < (x :: y :: zs).length := by
      have h2 := (List.MergeSort.Internal.splitInTwo ⟨x :: y :: zs, rfl⟩).2.2
      rw [List.splitInTwo_snd] at h2
      simp only [List.length_cons] at h2 ⊢
      omega
    have hnd_app : ((x :: y :: zs).split.1 ++ (x :: y :: zs).split.2).Nodup := by
      rwa [hsplit_eq]
    rw [List.nodup_append] at hnd_app
    rcases hnd_app with ⟨hnd₁, hnd₂, hdisj⟩
    have hmem₁ : ∀ u, u ∈ (x :: y :: zs).split.1 → u ∈ x :: y :: zs := fun u hu ↦ by
      rw [← hsplit_eq]; exact List.mem_append_left _ hu
    have hmem₂ : ∀ u, u ∈ (x :: y :: zs).split.2 → u ∈ x :: y :: zs := fun u hu ↦ by
      rw [← hsplit_eq]; exact List.mem_append_right _ hu
    have hprog : mergeSort (x :: y :: zs) =
        (mergeSort (x :: y :: zs).split.1 >>= fun l₁ ↦
          mergeSort (x :: y :: zs).split.2 >>= fun l₂ ↦ merge l₁ l₂) := by
      change List.mergeSortM (x :: y :: zs) LEQuery.ask = _
      rw [List.mergeSortM]
      simp only [List.splitInTwo_fst, List.splitInTwo_snd]
    rw [hprog, queriedPairs_bind, List.mem_append] at h
    rcases h with hl | hrest
    · obtain ⟨ha, hb, hne⟩ := queriedPairs_mergeSort_mem_ne oracle hnd₁ hl
      exact ⟨hmem₁ a ha, hmem₁ b hb, hne⟩
    · rw [queriedPairs_bind, List.mem_append] at hrest
      rcases hrest with hr | hm
      · obtain ⟨ha, hb, hne⟩ := queriedPairs_mergeSort_mem_ne oracle hnd₂ hr
        exact ⟨hmem₂ a ha, hmem₂ b hb, hne⟩
      · obtain ⟨ha, hb⟩ := queriedPairs_merge_mem oracle _ _ hm
        have ha' : a ∈ (x :: y :: zs).split.1 := (mergeSort_perm oracle _).subset ha
        have hb' : b ∈ (x :: y :: zs).split.2 := (mergeSort_perm oracle _).subset hb
        exact ⟨hmem₁ a ha', hmem₂ b hb', hdisj a ha' b hb'⟩
termination_by xs => xs.length

/-- `Cslib.Query.mergeSort xs` queries only edges of `G` when `xs` is a duplicate-free list whose
vertices form a clique in `G`. -/
theorem onlyValidProbes_mergeSort_of_clique {G : SimpleGraph V}
    (oracle : {ι : Type} → LEQuery V ι → ι) {xs : List V}
    (hnd : xs.Nodup) (hclique : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    OnlyValidProbes G oracle (mergeSort xs) := by
  intro a b hmem
  obtain ⟨ha, hb, hne⟩ := queriedPairs_mergeSort_mem_ne oracle hnd hmem
  exact hclique a ha b hb hne

/-- Evaluating `Cslib.Query.mergeSort xs` under any faithful probe oracle of an acyclic orientation
`D` sorts a duplicate-free `G`-clique strictly in `D.Adj` order. -/
theorem mergeSort_sorted_of_clique {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    {xs : List V} (hnd : xs.Nodup) (hclique : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    ((mergeSort xs).eval oracle).Pairwise D.Adj := by
  classical
  obtain ⟨r, hrLin, hrExt⟩ := hOD.acyclic.exists_linearExtension
  let oracle' : {ι : Type} → LEQuery V ι → ι := LEQuery.oracleOf fun a b ↦ decide (r a b)
  have hagree : ∀ a b, (a, b) ∈ LEQuery.queriedPairs oracle (mergeSort xs) →
      oracle (.le a b) = oracle' (.le a b) := by
    intro a b hmem
    have hG : G.Adj a b := onlyValidProbes_mergeSort_of_clique oracle hnd hclique a b hmem
    have hne : a ≠ b := G.ne_of_adj hG
    simp only [oracle', LEQuery.oracleOf_le]
    rcases hOD.dir_of_adj hG with hab | hba
    · have h1 : oracle (.le a b) = true := (hP a b hG).mpr hab
      have h2 : r a b := hrExt a b hab
      simp [h1, h2]
    · have h1 : oracle (.le a b) = false := (hP.eq_false_iff hOD.toIsOrientation hG).mpr hba
      have h2 : ¬ r a b := fun hab' ↦ hne (hrLin.antisymm a b hab' (hrExt b a hba))
      simp [h1, h2]
  have heq : (mergeSort xs).eval oracle = (mergeSort xs).eval oracle' :=
    (LEQuery.eval_eq_of_agree oracle oracle' (mergeSort xs) hagree).symm
  have hpw_r : ((mergeSort xs).eval oracle).Pairwise r := by
    rw [heq]
    exact mergeSort_sorted r oracle' (fun a b ↦ by simp [oracle', LEQuery.oracleOf_le]) xs
  have hperm : List.Perm ((mergeSort xs).eval oracle) xs := mergeSort_perm oracle xs
  have hnd' : ((mergeSort xs).eval oracle).Nodup := hperm.nodup_iff.mpr hnd
  have hpw_ne : ((mergeSort xs).eval oracle).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnd'
  have hsub : ∀ u ∈ (mergeSort xs).eval oracle, u ∈ xs := fun u hu ↦ hperm.subset hu
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  have hr_ij : r ((mergeSort xs).eval oracle)[i] ((mergeSort xs).eval oracle)[j] :=
    List.pairwise_iff_getElem.mp hpw_r i j hi hj hij
  have hne_ij : ((mergeSort xs).eval oracle)[i] ≠ ((mergeSort xs).eval oracle)[j] :=
    List.pairwise_iff_getElem.mp hpw_ne i j hi hj hij
  have hG_ij : G.Adj ((mergeSort xs).eval oracle)[i] ((mergeSort xs).eval oracle)[j] :=
    hclique _ (hsub _ (List.getElem_mem hi)) _ (hsub _ (List.getElem_mem hj)) hne_ij
  rcases hOD.dir_of_adj hG_ij with hab | hba
  · exact hab
  · exact False.elim (hne_ij (hrLin.antisymm _ _ hr_ij (hrExt _ _ hba)))

end Oracles

end Papers.arxiv_2509_02616
