module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, Sayinath Udupa N. V., B. R.
   Rakshith, "Secure coalitions in graphs", arXiv:2511.21170, https://arxiv.org/abs/2511.21170.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2511_21170.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2511_21170.ExistenceBounds
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Secure Coalitions in Trees

Exact values and sharp structural characterizations for the secure coalition number
$\mathrm{SEC}(T)$ of finite trees $T$ of order $n = |V(T)|$, formalized in Lean with standard
axioms.

We compute the exact secure domination numbers and secure coalition numbers of small path graphs
($P_1, P_2, P_4, P_5, P_6$) and general star graphs $S_n$ ($n \ge 3$), prove that no tree of order
$n \ge 5$ admits a two-vertex secure dominating set ($\gamma_s(T) \ge 3$), characterize trees
achieving $\mathrm{SEC}(T) = n$ as precisely the path graphs $P_n$ with $n \le 4$, establish the
sharp upper bound $\mathrm{SEC}(T) \le n - 2$ for every tree $T \not\cong P_5$ of order $n \ge 5$
(attained by $P_6$ and $S_5$), and deduce that $\mathrm{SEC}(T) = n - 1$ holds if and only if
$T \cong S_4$ or $T \cong P_5$.

## Main declarations

- **Exact values on small path graphs and star graphs**:
  `Papers.arxiv_2511_21170.secureDominationNumber_pathGraph_one`,
  `Papers.arxiv_2511_21170.secureDominationNumber_pathGraph_two`,
  `Papers.arxiv_2511_21170.secureDominationNumber_pathGraph_four`,
  `Papers.arxiv_2511_21170.secureDominationNumber_pathGraph_five`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_one`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_two`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_four`,
  `Papers.arxiv_2511_21170.p5SecWitness`,
  `Papers.arxiv_2511_21170.isSecPartition_p5SecWitness`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_five`,
  `Papers.arxiv_2511_21170.secureDominationNumber_starGraph`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_starGraph`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_starGraph_fin_four`.
- **Two-vertex secure dominating sets and full-order coalitions in trees**:
  `Papers.arxiv_2511_21170.card_le_four_of_isTree_of_pair_isSecureDominatingSet`,
  `Papers.arxiv_2511_21170.three_le_secureDominationNumber_of_isTree`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_lt_card_of_isTree`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_iff_of_isTree`.
- **Upper bound $\mathrm{SEC}(T) \le n - 2$ and characterization of $\mathrm{SEC}(T) = n - 1$**:
  `Papers.arxiv_2511_21170.secCoalitionNumber_le_card_sub_two_of_isTree`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_pathGraph_six`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_sub_one_iff_star_or_path_of_isTree`,
  `Papers.arxiv_2511_21170.secCoalitionNumber_eq_card_sub_one_iff_of_isTree`.

## Source correspondence

Corresponds to Section 4 of `securecoalitioningraphsupdated.tex`
(`arXiv:2511.21170`, lines 390–531):
- Corollary 4.1 (`\label{nsecnumber1}`, lines 391–396):
  `secCoalitionNumber_eq_card_iff_of_isTree` (together with `secCoalitionNumber_pathGraph_one`,
  `secCoalitionNumber_pathGraph_two`, `secCoalitionNumber_pathGraph_three`,
  `secCoalitionNumber_pathGraph_four`, and `secCoalitionNumber_starGraph_fin_four`).
- Theorem 4.2 (`\label{treen-2}`, lines 397–525):
  `secCoalitionNumber_le_card_sub_two_of_isTree` (sharpness witnessed by
  `secCoalitionNumber_pathGraph_six` and `secCoalitionNumber_starGraph`).
- Corollary 4.3 (lines 528–531):
  `secCoalitionNumber_eq_card_sub_one_iff_star_or_path_of_isTree`,
  `secCoalitionNumber_eq_card_sub_one_iff_of_isTree`, `secCoalitionNumber_pathGraph_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_21170

/-! ### 1. Acyclic Structural Helpers and Five-Vertex Path Identification -/

section TreeHelpers

variable {V W : Type*}

/-- An acyclic graph contains no triangle. -/
private lemma not_adj_triangle_of_isAcyclic {G : SimpleGraph V} (hA : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  let p₁ : G.Walk a c := .cons hac .nil
  let p₂ : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp₁ : p₁.IsPath := by
    simp [p₁, SimpleGraph.Walk.cons_isPath_iff, hac.ne]
  have hp₂ : p₂.IsPath := by
    simp [p₂, SimpleGraph.Walk.cons_isPath_iff, hab.ne, hac.ne, hbc.ne]
  have hlen := congrArg (fun q : G.Path a c ↦ q.1.length)
    ((hA.subsingleton_path a c).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  simp [p₁, p₂] at hlen

/-- In an acyclic graph, any two distinct vertices have at most one common neighbor ($C_4$-free). -/
private lemma eq_of_common_neighbors_of_isAcyclic {G : SimpleGraph V} (hA : G.IsAcyclic)
    {u z w₁ w₂ : V} (huz : u ≠ z)
    (huw₁ : G.Adj u w₁) (hzw₁ : G.Adj z w₁) (huw₂ : G.Adj u w₂) (hzw₂ : G.Adj z w₂) :
    w₁ = w₂ := by
  let p₁ : G.Walk u z := .cons huw₁ (.cons hzw₁.symm .nil)
  let p₂ : G.Walk u z := .cons huw₂ (.cons hzw₂.symm .nil)
  have hp₁ : p₁.IsPath := by
    simp [p₁, SimpleGraph.Walk.cons_isPath_iff, huw₁.ne, huz, hzw₁.ne.symm]
  have hp₂ : p₂.IsPath := by
    simp [p₂, SimpleGraph.Walk.cons_isPath_iff, huw₂.ne, huz, hzw₂.ne.symm]
  have hsupp := congrArg (fun q : G.Path u z ↦ q.1.support)
    ((hA.subsingleton_path u z).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  simpa [p₁, p₂] using hsupp

/-- In a finite acyclic graph, the common neighborhood of two distinct vertices has cardinality at
most `1`. -/
private lemma card_inter_neighborFinset_le_one_of_isAcyclic [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hA : G.IsAcyclic) {u z : V} (huz : u ≠ z) :
    (G.neighborFinset u ∩ G.neighborFinset z).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  exact eq_of_common_neighbors_of_isAcyclic hA huz
    ((G.mem_neighborFinset u w₁).mp (Finset.mem_inter.mp hw₁).1)
    ((G.mem_neighborFinset z w₁).mp (Finset.mem_inter.mp hw₁).2)
    ((G.mem_neighborFinset u w₂).mp (Finset.mem_inter.mp hw₂).1)
    ((G.mem_neighborFinset z w₂).mp (Finset.mem_inter.mp hw₂).2)

/-- An acyclic graph on at least three vertices is not complete. -/
private lemma ne_top_of_isAcyclic_of_three_le [Fintype V] {G : SimpleGraph V}
    (hA : G.IsAcyclic) (hV : 3 ≤ Fintype.card V) : G ≠ ⊤ := by
  rintro rfl
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let a : V := e.symm ⟨0, by omega⟩
  let b : V := e.symm ⟨1, by omega⟩
  let c : V := e.symm ⟨2, by omega⟩
  have hab : a ≠ b := e.symm.injective.ne (by simp [Fin.ext_iff])
  have hbc : b ≠ c := e.symm.injective.ne (by simp [Fin.ext_iff])
  have hac : a ≠ c := e.symm.injective.ne (by simp [Fin.ext_iff])
  exact not_adj_triangle_of_isAcyclic hA hab hbc hac

/-- If a five-vertex tree contains a four-edge simple path `v₀ - v₁ - v₂ - v₃ - v₄`, then its four
edges exhaust the tree and the tree is isomorphic to `SimpleGraph.pathGraph 5`. -/
private lemma nonempty_iso_pathGraph_five_of_walk [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 5) {v₀ v₁ v₂ v₃ v₄ : V}
    (hnodup : [v₀, v₁, v₂, v₃, v₄].Nodup)
    (h01 : T.Adj v₀ v₁) (h12 : T.Adj v₁ v₂) (h23 : T.Adj v₂ v₃) (h34 : T.Adj v₃ v₄) :
    Nonempty (T ≃g SimpleGraph.pathGraph 5) := by
  classical
  let p : T.Walk v₀ v₄ := .cons h01 (.cons h12 (.cons h23 (.cons h34 .nil)))
  have hsupp_eq : p.support = [v₀, v₁, v₂, v₃, v₄] := rfl
  have hp : p.IsPath := SimpleGraph.Walk.isPath_def _ |>.mpr (hsupp_eq ▸ hnodup)
  have hverts : p.support.toFinset = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (fun _ _ ↦ Finset.mem_univ _) ?_
    rw [Finset.card_univ, hcard, hsupp_eq, List.toFinset_card_of_nodup hnodup]
    rfl
  have hsupp_all : ∀ x : V, x ∈ p.support := fun x ↦
    List.mem_toFinset.mp (hverts.symm ▸ Finset.mem_univ x)
  have hedges : p.edges.toFinset = T.edgeFinset := by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · exact T.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · rw [List.toFinset_card_of_nodup (SimpleGraph.Walk.edges_nodup_of_support_nodup
        hp.support_nodup), SimpleGraph.Walk.length_edges]
      have htree_edges := hT.card_edgeFinset
      have hplen : p.length = 4 := rfl
      omega
  have htop : p.toSubgraph = ⊤ := by
    ext a b
    · simpa using hsupp_all a
    · rw [SimpleGraph.Subgraph.top_adj]
      refine ⟨fun h ↦ h.adj_sub, fun h ↦ SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr ?_⟩
      rw [← List.mem_toFinset, hedges]
      exact T.mem_edgeFinset.mpr h
  have hiso : p.toSubgraph.coe ≃g T := by
    rw [htop]
    exact SimpleGraph.Subgraph.topIso
  exact ⟨(hp.pathGraphIsoToSubgraph.trans hiso).symm⟩

/-- Two star graphs on finite types of equal cardinality are isomorphic via any center-preserving
bijection. -/
private noncomputable def starGraphIsoOfCardEq [Fintype V] [Fintype W] (r : V) (s : W)
    (hcard : Fintype.card V = Fintype.card W) :
    SimpleGraph.starGraph r ≃g SimpleGraph.starGraph s := by
  classical
  let e₀ : V ≃ W := Fintype.equivOfCardEq hcard
  let e : V ≃ W := e₀.trans (Equiv.swap (e₀ r) s)
  have her : e r = s := by simp [e]
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro x y
  simp only [SimpleGraph.starGraph_adj, e.injective.ne_iff]
  rw [← her, e.injective.eq_iff, e.injective.eq_iff]

end TreeHelpers

/-! ### 2. Exact Values on Small Path Graphs and Star Graphs -/

section SmallPathsAndStars

variable {V : Type*}

/-- The secure domination number of the one-vertex path $P_1$ is `1`. -/
theorem secureDominationNumber_pathGraph_one :
    secureDominationNumber (SimpleGraph.pathGraph 1) = 1 := by
  have htop : SimpleGraph.pathGraph 1 = ⊤ := by
    ext x y
    simp [Subsingleton.elim x y]
  rw [htop, secureDominationNumber_top]

/-- The secure domination number of the two-vertex path $P_2$ is `1`. -/
theorem secureDominationNumber_pathGraph_two :
    secureDominationNumber (SimpleGraph.pathGraph 2) = 1 := by
  rw [SimpleGraph.pathGraph_two_eq_top, secureDominationNumber_top]

/-- The secure domination number of the four-vertex path $P_4$ is `2`. -/
theorem secureDominationNumber_pathGraph_four :
    secureDominationNumber (SimpleGraph.pathGraph 4) = 2 := by
  have hsd : IsSecureDominatingSet (SimpleGraph.pathGraph 4)
      (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hle2 : secureDominationNumber (SimpleGraph.pathGraph 4) ≤ 2 :=
    secureDominationNumber_le_of_isSecureDominatingSet hsd
  have hge1 : 1 ≤ secureDominationNumber (SimpleGraph.pathGraph 4) :=
    one_le_secureDominationNumber (SimpleGraph.pathGraph 4)
  have hne1 : secureDominationNumber (SimpleGraph.pathGraph 4) ≠ 1 := by
    intro h1
    rw [secureDominationNumber_eq_one_iff] at h1
    have hadj : (SimpleGraph.pathGraph 4).Adj 0 2 := by rw [h1]; decide
    exact absurd hadj (by decide)
  omega

/-- The secure domination number of the five-vertex path $P_5$ is `3`. -/
theorem secureDominationNumber_pathGraph_five :
    secureDominationNumber (SimpleGraph.pathGraph 5) = 3 := by
  have hsd : IsSecureDominatingSet (SimpleGraph.pathGraph 5)
      (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by decide
  have hle3 : secureDominationNumber (SimpleGraph.pathGraph 5) ≤ 3 :=
    secureDominationNumber_le_of_isSecureDominatingSet hsd
  have hno_le2 : ∀ S : Finset (Fin 5),
      IsSecureDominatingSet (SimpleGraph.pathGraph 5) (S : Set (Fin 5)) → 3 ≤ S.card := by
    decide
  obtain ⟨S, hS, hcard⟩ :=
    exists_isSecureDominatingSet_card_eq_secureDominationNumber (SimpleGraph.pathGraph 5)
  exact le_antisymm hle3 (hcard ▸ hno_le2 S hS)

/-- The secure coalition number of the one-vertex path $P_1$ is `1`. -/
theorem secCoalitionNumber_pathGraph_one :
    secCoalitionNumber (SimpleGraph.pathGraph 1) = 1 := by
  simpa using secCoalitionNumber_of_subsingleton (SimpleGraph.pathGraph 1)

/-- The secure coalition number of the two-vertex path $P_2$ is `2`. -/
theorem secCoalitionNumber_pathGraph_two :
    secCoalitionNumber (SimpleGraph.pathGraph 2) = 2 := by
  rw [SimpleGraph.pathGraph_two_eq_top, secCoalitionNumber_top, Fintype.card_fin]

/-- The secure coalition number of the four-vertex path $P_4$ is `4`. -/
theorem secCoalitionNumber_pathGraph_four :
    secCoalitionNumber (SimpleGraph.pathGraph 4) = 4 := by
  have hbot : IsSecPartition (SimpleGraph.pathGraph 4) ⊥ := by decide
  simpa using
    (secCoalitionNumber_eq_card_iff_isSecPartition_bot (SimpleGraph.pathGraph 4)).mpr hbot

/-- Explicit four-part `sec`-partition `{{0, 4}, {1}, {2}, {3}}` of the five-vertex path $P_5$, in
which the leaf pair `{0, 4}` forms a secure coalition with each interior singleton `{1}`, `{2}`,
and `{3}`. -/
def p5SecWitness : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0, 4}, {1}, {2}, {3}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    exact (by decide : ∀ A ∈ ({{0, 4}, {1}, {2}, {3}} : Finset (Finset (Fin 5))),
      ∀ B ∈ ({{0, 4}, {1}, {2}, {3}} : Finset (Finset (Fin 5))), A ≠ B → Disjoint A B)
      X (Finset.mem_coe.mp hX) Y (Finset.mem_coe.mp hY) hXY
  sup_parts := by decide
  bot_notMem := by decide

/-- `p5SecWitness` is a secure coalition partition of $P_5$ of cardinality `4`. -/
theorem isSecPartition_p5SecWitness :
    IsSecPartition (SimpleGraph.pathGraph 5) p5SecWitness ∧ p5SecWitness.parts.card = 4 := by
  decide

/-- The secure coalition number of the five-vertex path $P_5$ is `4`. -/
theorem secCoalitionNumber_pathGraph_five :
    secCoalitionNumber (SimpleGraph.pathGraph 5) = 4 := by
  have hge : 4 ≤ secCoalitionNumber (SimpleGraph.pathGraph 5) := by
    have h := isSecPartition_p5SecWitness
    exact h.2 ▸ card_le_secCoalitionNumber_of_isSecPartition h.1
  have hle : secCoalitionNumber (SimpleGraph.pathGraph 5) ≤ 4 := by
    have h := secCoalitionNumber_le_card_sub_secureDominationNumber_add_two
      (SimpleGraph.pathGraph 5)
    rw [Fintype.card_fin, secureDominationNumber_pathGraph_five] at h
    exact h
  exact le_antisymm hle hge

/-- For any finite vertex type `V` with $|V| \ge 3$ and center `r : V`, the secure domination
number of the star graph `SimpleGraph.starGraph r` equals $|V| - 1$. -/
theorem secureDominationNumber_starGraph [Fintype V] (r : V) (hV : 3 ≤ Fintype.card V) :
    secureDominationNumber (SimpleGraph.starGraph r) = Fintype.card V - 1 := by
  classical
  let L : Finset V := Finset.univ.erase r
  have hL_card : L.card = Fintype.card V - 1 := by
    have hc : L.card + 1 = (Finset.univ : Finset V).card :=
      Finset.card_erase_add_one (Finset.mem_univ r)
    rw [Finset.card_univ] at hc
    omega
  have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hL_sd : IsSecureDominatingSet (SimpleGraph.starGraph r) (L : Set V) := by
    rw [isSecureDominatingSet_iff_forall]
    intro u hu
    have hur : u = r := by
      by_contra hne
      exact hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩))
    subst hur
    obtain ⟨ℓ, hℓ⟩ := hL_ne
    have hℓr : ℓ ≠ u := (Finset.mem_erase.mp hℓ).1
    refine ⟨ℓ, Finset.mem_coe.mpr hℓ, SimpleGraph.starGraph_center_adj hℓr.symm, ?_⟩
    rw [SimpleGraph.isDominatingSet_iff]
    intro z hz
    have hzu : z ≠ u := fun heq ↦ hz (Or.inr (Set.mem_singleton_iff.mpr heq))
    exact ⟨u, Or.inr (Set.mem_singleton u), SimpleGraph.starGraph_center_adj' hzu.symm⟩
  have hle : secureDominationNumber (SimpleGraph.starGraph r) ≤ Fintype.card V - 1 :=
    (secureDominationNumber_le_of_isSecureDominatingSet hL_sd).trans_eq hL_card
  obtain ⟨S, hS, hScard⟩ :=
    exists_isSecureDominatingSet_card_eq_secureDominationNumber (SimpleGraph.starGraph r)
  refine le_antisymm hle ?_
  rw [← hScard]
  by_cases hrS : r ∈ S
  · by_contra hlt
    have hcompl_card : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    have hu₁S : u₁ ∉ (S : Set V) := fun hm ↦ (Finset.mem_sdiff.mp hu₁).2 hm
    have hu₂S : u₂ ∉ (S : Set V) := fun hm ↦ (Finset.mem_sdiff.mp hu₂).2 hm
    have hu₁r : u₁ ≠ r := fun heq ↦ hu₁S (heq ▸ hrS)
    have hu₂r : u₂ ≠ r := fun heq ↦ hu₂S (heq ▸ hrS)
    obtain ⟨v, _, hadj, hdom⟩ := hS.2 u₁ hu₁S
    have hvr : v = r := by
      rcases (SimpleGraph.starGraph_adj.mp hadj).2 with h | h
      · exact absurd h hu₁r
      · exact h
    subst hvr
    have hu₂_not : u₂ ∉ (((S : Set V) \ {v}) ∪ {u₁}) := by
      simp [hu₂S, hu12.symm]
    obtain ⟨w, hw, hadj₂⟩ :=
      ((SimpleGraph.starGraph v).isDominatingSet_iff _).mp hdom u₂ hu₂_not
    have hwr : w = v := by
      rcases (SimpleGraph.starGraph_adj.mp hadj₂).2 with h | h
      · exact absurd h hu₂r
      · exact h
    subst hwr
    rcases hw with ⟨_, hne⟩ | heq
    · exact hne rfl
    · exact hu₁r (Set.mem_singleton_iff.mp heq).symm
  · have hsub : L ⊆ S := fun v hv ↦ by
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      by_contra hvS
      obtain ⟨w, hwS, hadj⟩ := ((SimpleGraph.starGraph r).isDominatingSet_iff _).mp
        hS.isDominatingSet v hvS
      rcases (SimpleGraph.starGraph_adj.mp hadj).2 with h | h
      · exact hvr h
      · exact hrS (h ▸ hwS)
    exact hL_card ▸ Finset.card_le_card hsub

/-- For any finite vertex type `V` with $|V| \ge 3$ and center `r : V`, the secure coalition number
of the star graph `SimpleGraph.starGraph r` equals `3`. -/
theorem secCoalitionNumber_starGraph [Fintype V] (r : V) (hV : 3 ≤ Fintype.card V) :
    secCoalitionNumber (SimpleGraph.starGraph r) = 3 := by
  classical
  have : Nonempty V := ⟨r⟩
  have hle : secCoalitionNumber (SimpleGraph.starGraph r) ≤ 3 := by
    have h := secCoalitionNumber_le_card_sub_secureDominationNumber_add_two
      (SimpleGraph.starGraph r)
    rw [secureDominationNumber_starGraph r hV] at h
    omega
  have hTop : SimpleGraph.starGraph r ≠ ⊤ :=
    ne_top_of_isAcyclic_of_three_le (SimpleGraph.isAcyclic_starGraph r) hV
  have hBot : SimpleGraph.starGraph r ≠ ⊥ := by
    intro hbot
    have hcard_erase : 0 < (Finset.univ.erase r).card := by
      have hc := Finset.card_erase_add_one (Finset.mem_univ r)
      rw [Finset.card_univ] at hc
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard_erase
    have hadj : (SimpleGraph.starGraph r).Adj r v :=
      SimpleGraph.starGraph_center_adj (Finset.mem_erase.mp hv).1.symm
    rw [hbot] at hadj
    exact hadj
  exact le_antisymm hle (three_le_secCoalitionNumber hTop hBot)

/-- The four-vertex star $S_4$ centered at `(0 : Fin 4)` has secure coalition number `3`. -/
theorem secCoalitionNumber_starGraph_fin_four :
    secCoalitionNumber (SimpleGraph.starGraph (0 : Fin 4)) = 3 :=
  secCoalitionNumber_starGraph 0 (by simp)

end SmallPathsAndStars

/-! ### 3. Two-Vertex Secure Dominating Sets and Trees Achieving $\mathrm{SEC}(T) = n$ -/

section FullOrderTrees

variable {V : Type*}

private lemma isDominatingSet_pair_iff_adj {G : SimpleGraph V} {x y : V} :
    G.IsDominatingSet ({x, y} : Set V) ↔
      ∀ w : V, w ≠ x → w ≠ y → G.Adj w x ∨ G.Adj w y := by
  rw [SimpleGraph.isDominatingSet_iff]
  refine ⟨fun h w hwx hwy ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw : w ∉ ({x, y} : Set V) := by simp [hwx, hwy]
    obtain ⟨v, hv, hadj⟩ := h w hw
    rcases hv with rfl | rfl
    · exact Or.inl hadj
    · exact Or.inr hadj
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    rcases h w hw.1 hw.2 with hadj | hadj
    · exact ⟨x, Or.inl rfl, hadj⟩
    · exact ⟨y, Or.inr rfl, hadj⟩

/-- In an acyclic graph, if `{u, z}` (`u ≠ z`) is a secure dominating set, then `u` has at most one
neighbor outside the closed neighborhood of `z`. -/
private lemma card_sdiff_closedNeighbor_le_one_of_pair_sd [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hA : T.IsAcyclic) {u z : V} (huz : u ≠ z)
    (hsd : IsSecureDominatingSet T ({u, z} : Set V)) :
    (T.neighborFinset u \ T.closedNeighborFinset z).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  by_contra hw12
  obtain ⟨huw₁, hnw₁z⟩ := Finset.mem_sdiff.mp hw₁
  obtain ⟨huw₂, hnw₂z⟩ := Finset.mem_sdiff.mp hw₂
  have hadj_uw₁ : T.Adj u w₁ := (T.mem_neighborFinset u w₁).mp huw₁
  have hadj_uw₂ : T.Adj u w₂ := (T.mem_neighborFinset u w₂).mp huw₂
  have hw₁z : w₁ ≠ z := fun heq ↦ hnw₁z (heq ▸ T.self_mem_closedNeighborFinset z)
  have hw₂z : w₂ ≠ z := fun heq ↦ hnw₂z (heq ▸ T.self_mem_closedNeighborFinset z)
  have hnadj_zw₁ : ¬ T.Adj z w₁ := fun hadj ↦
    hnw₁z ((T.mem_closedNeighborFinset z w₁).mpr (Or.inr hadj))
  have hnadj_zw₂ : ¬ T.Adj z w₂ := fun hadj ↦
    hnw₂z ((T.mem_closedNeighborFinset z w₂).mpr (Or.inr hadj))
  rcases (isSecureDominatingSet_pair_iff huz).mp hsd w₁ hadj_uw₁.ne.symm hw₁z with
    ⟨_, hdom⟩ | ⟨hadj, _⟩
  · rcases (isDominatingSet_pair_iff_adj.mp hdom) w₂ (Ne.symm hw12) hw₂z with hadj12 | hadj2z
    · exact not_adj_triangle_of_isAcyclic hA hadj_uw₁ hadj12.symm hadj_uw₂
    · exact hnadj_zw₂ hadj2z.symm
  · exact hnadj_zw₁ hadj.symm

/-- Every finite tree admitting a two-vertex secure dominating set has order at most `4`. -/
theorem card_le_four_of_isTree_of_pair_isSecureDominatingSet [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u z : V} (huz : u ≠ z)
    (hsd : IsSecureDominatingSet T ({u, z} : Set V)) :
    Fintype.card V ≤ 4 := by
  classical
  let Su : Finset V := T.neighborFinset u \ T.closedNeighborFinset z
  let Sz : Finset V := T.neighborFinset z \ T.closedNeighborFinset u
  let M : Finset V := T.neighborFinset u ∩ T.neighborFinset z
  have hSu : Su.card ≤ 1 := card_sdiff_closedNeighbor_le_one_of_pair_sd hT.isAcyclic huz hsd
  have hSz : Sz.card ≤ 1 := card_sdiff_closedNeighbor_le_one_of_pair_sd hT.isAcyclic huz.symm
    (Set.pair_comm u z ▸ hsd)
  have hM : M.card ≤ 1 := card_inter_neighborFinset_le_one_of_isAcyclic hT.isAcyclic huz
  have hcov : (Finset.univ : Finset V) ⊆ ({u, z} : Finset V) ∪ Su ∪ Sz ∪ M := by
    intro v _
    by_cases hvu : v = u
    · simp [hvu]
    · by_cases hvz : v = z
      · simp [hvz]
      · have hdom := isDominatingSet_pair_iff_adj.mp hsd.isDominatingSet v hvu hvz
        by_cases hadju : T.Adj u v <;> by_cases hadjz : T.Adj z v
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨(T.mem_neighborFinset u v).mpr hadju, (T.mem_neighborFinset z v).mpr hadjz⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          exact Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset u v).mpr hadju,
            fun hm ↦ ((T.mem_closedNeighborFinset z v).mp hm).elim hvz hadjz⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_sdiff.mpr ⟨(T.mem_neighborFinset z v).mpr hadjz,
            fun hm ↦ ((T.mem_closedNeighborFinset u v).mp hm).elim hvu hadju⟩
        · rcases hdom with h | h
          · exact absurd h.symm hadju
          · exact absurd h.symm hadjz
  have hnot_all : ¬ (Su.Nonempty ∧ Sz.Nonempty ∧ M.Nonempty) := by
    rintro ⟨⟨ℓu, hℓu⟩, ⟨ℓz, hℓz⟩, ⟨m, hm⟩⟩
    obtain ⟨huℓu, hnℓuz⟩ := Finset.mem_sdiff.mp hℓu
    obtain ⟨hzℓz, hnℓzu⟩ := Finset.mem_sdiff.mp hℓz
    obtain ⟨hum_f, hzm_f⟩ := Finset.mem_inter.mp hm
    have hadj_uℓu : T.Adj u ℓu := (T.mem_neighborFinset u ℓu).mp huℓu
    have hadj_zℓz : T.Adj z ℓz := (T.mem_neighborFinset z ℓz).mp hzℓz
    have hadj_um : T.Adj u m := (T.mem_neighborFinset u m).mp hum_f
    have hadj_zm : T.Adj z m := (T.mem_neighborFinset z m).mp hzm_f
    have hℓuz : ℓu ≠ z := fun heq ↦ hnℓuz (heq ▸ T.self_mem_closedNeighborFinset z)
    have hℓzu : ℓz ≠ u := fun heq ↦ hnℓzu (heq ▸ T.self_mem_closedNeighborFinset u)
    have hnadj_zℓu : ¬ T.Adj z ℓu := fun h ↦
      hnℓuz ((T.mem_closedNeighborFinset z ℓu).mpr (Or.inr h))
    have hnadj_uℓz : ¬ T.Adj u ℓz := fun h ↦
      hnℓzu ((T.mem_closedNeighborFinset u ℓz).mpr (Or.inr h))
    have hℓum : ℓu ≠ m := fun heq ↦ hnadj_zℓu (heq ▸ hadj_zm)
    have hℓzm : ℓz ≠ m := fun heq ↦ hnadj_uℓz (heq ▸ hadj_um)
    rcases (isSecureDominatingSet_pair_iff huz).mp hsd m hadj_um.ne.symm hadj_zm.ne.symm with
      ⟨_, hdom_mz⟩ | ⟨_, hdom_um⟩
    · rcases (isDominatingSet_pair_iff_adj.mp hdom_mz) ℓu hℓum hℓuz with hadj | hadj
      · exact not_adj_triangle_of_isAcyclic hT.isAcyclic hadj_uℓu hadj hadj_um
      · exact hnadj_zℓu hadj.symm
    · rcases (isDominatingSet_pair_iff_adj.mp hdom_um) ℓz hℓzu hℓzm with hadj | hadj
      · exact hnadj_uℓz hadj.symm
      · exact not_adj_triangle_of_isAcyclic hT.isAcyclic hadj_zℓz hadj hadj_zm
  have hsum_le2 : Su.card + Sz.card + M.card ≤ 2 := by
    by_cases h1 : Su.card = 0
    · omega
    · by_cases h2 : Sz.card = 0
      · omega
      · by_cases h3 : M.card = 0
        · omega
        · exfalso
          exact hnot_all ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega),
            Finset.card_pos.mp (by omega)⟩
  have hcard_cov : Fintype.card V ≤ (({u, z} : Finset V) ∪ Su ∪ Sz ∪ M).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card hcov
  have hcard_union : (({u, z} : Finset V) ∪ Su ∪ Sz ∪ M).card ≤
      ({u, z} : Finset V).card + Su.card + Sz.card + M.card := by
    calc (({u, z} : Finset V) ∪ Su ∪ Sz ∪ M).card
        ≤ (({u, z} : Finset V) ∪ Su ∪ Sz).card + M.card := Finset.card_union_le _ _
      _ ≤ (({u, z} : Finset V) ∪ Su).card + Sz.card + M.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ({u, z} : Finset V).card + Su.card + Sz.card + M.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  rw [Finset.card_pair huz] at hcard_union
  omega

/-- Every finite tree `T` of order $|V| \ge 5$ has secure domination number $\gamma_s(T) \ge 3$. -/
theorem three_le_secureDominationNumber_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 5 ≤ Fintype.card V) :
    3 ≤ secureDominationNumber T := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq_secureDominationNumber T
  rw [← hcard]
  by_contra hlt
  have hpos : 1 ≤ S.card := by
    rw [hcard]
    exact one_le_secureDominationNumber T
  rcases (by omega : S.card = 1 ∨ S.card = 2) with hc1 | hc2
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
    rw [hv] at hS
    have htop : T = ⊤ := (isSecureDominatingSet_singleton_iff T v).mp (by simpa using hS)
    exact ne_top_of_isAcyclic_of_three_le hT.isAcyclic (by omega) htop
  · obtain ⟨u, z, huz, hSeq⟩ := Finset.card_eq_two.mp hc2
    rw [hSeq] at hS
    have hle4 := card_le_four_of_isTree_of_pair_isSecureDominatingSet hT huz (by simpa using hS)
    omega

/-- Every finite tree `T` of order $|V| \ge 5$ satisfies $\mathrm{SEC}(T) < |V|$. -/
theorem secCoalitionNumber_lt_card_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 5 ≤ Fintype.card V) :
    secCoalitionNumber T < Fintype.card V := by
  have : Nonempty V := hT.connected.nonempty
  have hle := secCoalitionNumber_le_card_sub_secureDominationNumber_add_two T
  have hγ := three_le_secureDominationNumber_of_isTree hT hn
  omega

/-- If a vertex `r` in a finite graph has degree `|V| - 1`, then `r` is universal. -/
private lemma isUniversal_of_degree_eq_card_sub_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : V} (hdeg : G.degree r = Fintype.card V - 1) :
    G.IsUniversal r := by
  classical
  have hsub : G.neighborFinset r ⊆ Finset.univ.erase r := fun v hv ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset r v).mp hv).ne.symm, Finset.mem_univ v⟩
  have hcard_erase : (Finset.univ.erase r).card = Fintype.card V - 1 := by
    have hc := Finset.card_erase_add_one (Finset.mem_univ r)
    rw [Finset.card_univ] at hc
    omega
  have heq : G.neighborFinset r = Finset.univ.erase r :=
    Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hdeg, hcard_erase])
  intro v hvr
  exact (G.mem_neighborFinset r v).mp (heq ▸ Finset.mem_erase.mpr ⟨hvr.symm, Finset.mem_univ v⟩)

/-- A finite tree `T` of order $n = |V|$ satisfies $\mathrm{SEC}(T) = n$ if and only if $n \le 4$
and $T \cong P_n$. -/
theorem secCoalitionNumber_eq_card_iff_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    secCoalitionNumber T = Fintype.card V ↔
      Fintype.card V ≤ 4 ∧ Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  refine ⟨fun hsec ↦ ?_, fun ⟨hn4, ⟨iso⟩⟩ ↦ ?_⟩
  · have hn4 : Fintype.card V ≤ 4 := by
      by_contra hge5
      have hlt := secCoalitionNumber_lt_card_of_isTree hT (by omega)
      omega
    refine ⟨hn4, ?_⟩
    classical
    by_cases hdeg : ∀ x : V, T.degree x ≤ 2
    · exact hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
    · push Not at hdeg
      obtain ⟨r, hr⟩ := hdeg
      have hlt_card : T.degree r < Fintype.card V := T.degree_lt_card_verts r
      have hcard4 : Fintype.card V = 4 := by omega
      have hdegr : T.degree r = Fintype.card V - 1 := by omega
      have hstar : T = SimpleGraph.starGraph r :=
        SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three
          (isUniversal_of_degree_eq_card_sub_one hdegr) hT.isAcyclic.cliqueFree_three
      rw [hstar, secCoalitionNumber_starGraph r (by omega), hcard4] at hsec
      omega
  · rw [secCoalitionNumber_eq_of_iso iso]
    rcases (by omega :
      Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 ∨ Fintype.card V = 4) with
      h1 | h2 | h3 | h4
    · rw [h1, secCoalitionNumber_pathGraph_one]
    · rw [h2, secCoalitionNumber_pathGraph_two]
    · rw [h3, secCoalitionNumber_pathGraph_three]
    · rw [h4, secCoalitionNumber_pathGraph_four]

end FullOrderTrees

/-! ### 4. Bound $\mathrm{SEC}(T) \le n - 2$ and Trees with $\mathrm{SEC}(T) = n - 1$ -/

section SubTwoBoundAndCharacterization

variable {V : Type*}

/-- Every vertex partition of `V` into `|V| - 1` parts (`|V| ≥ 2`) consists of a unique two-element
part `{a, b}` (`a ≠ b`) together with all singletons `{x}` for `x ∉ {a, b}`. -/
private lemma exists_pair_and_singletons_of_card_parts_eq_card_sub_one [Fintype V] [DecidableEq V]
    {π : Finpartition (Finset.univ : Finset V)} (hV : 2 ≤ Fintype.card V)
    (hcard : π.parts.card = Fintype.card V - 1) :
    ∃ a b : V, a ≠ b ∧ ({a, b} : Finset V) ∈ π.parts ∧
      (∀ P ∈ π.parts, P ≠ {a, b} → P.card = 1) ∧
      (∀ x : V, x ≠ a → x ≠ b → ({x} : Finset V) ∈ π.parts) := by
  have hsum : ∑ P ∈ π.parts, P.card = Fintype.card V := by
    have hbi : π.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion]
      exact π.sup_parts
    have hdisj : (π.parts : Set (Finset V)).PairwiseDisjoint id :=
      Finset.supIndep_iff_pairwiseDisjoint.mp π.supIndep
    have hcard_bi : (π.parts.biUnion id).card = ∑ P ∈ π.parts, P.card :=
      Finset.card_biUnion hdisj
    rw [← hcard_bi, hbi, Finset.card_univ]
  have hone : ∀ P ∈ π.parts, 1 ≤ P.card := fun P hP ↦
    Finset.one_le_card.mpr (π.nonempty_of_mem_parts hP)
  have hex2 : ∃ A ∈ π.parts, 2 ≤ A.card := by
    by_contra hall
    push Not at hall
    have heq1 : ∀ P ∈ π.parts, P.card = 1 := fun P hP ↦ by
      have := hone P hP
      have := hall P hP
      omega
    have hsum1 : ∑ P ∈ π.parts, P.card = π.parts.card := by
      calc ∑ P ∈ π.parts, P.card = ∑ _ ∈ π.parts, 1 := Finset.sum_congr rfl heq1
        _ = π.parts.card := by simp
    omega
  obtain ⟨A, hA, hA2⟩ := hex2
  have herase_sum : ∑ P ∈ π.parts.erase A, P.card + A.card = Fintype.card V := by
    rw [add_comm, Finset.add_sum_erase _ _ hA, hsum]
  have herase_card : (π.parts.erase A).card + 1 = Fintype.card V - 1 := by
    rw [Finset.card_erase_add_one hA, hcard]
  have herase_ge : (π.parts.erase A).card ≤ ∑ P ∈ π.parts.erase A, P.card := by
    calc (π.parts.erase A).card = ∑ _ ∈ π.parts.erase A, 1 := by simp
      _ ≤ ∑ P ∈ π.parts.erase A, P.card :=
          Finset.sum_le_sum fun P hP ↦ hone P (Finset.erase_subset A π.parts hP)
  have hA_eq2 : A.card = 2 := by omega
  have herase_eq : ∑ P ∈ π.parts.erase A, 1 = ∑ P ∈ π.parts.erase A, P.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hone_other : ∀ P ∈ π.parts, P ≠ A → P.card = 1 := fun P hP hPA ↦
    ((Finset.sum_eq_sum_iff_of_le fun Q hQ ↦ hone Q (Finset.erase_subset A π.parts hQ)).mp
      herase_eq P (Finset.mem_erase.mpr ⟨hPA, hP⟩)).symm
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA_eq2
  refine ⟨a, b, hab, hA, hone_other, fun x hxa hxb ↦ ?_⟩
  let Px : Finset V := π.part x
  have hPx_mem : Px ∈ π.parts := π.part_mem.mpr (Finset.mem_univ x)
  have hx_in : x ∈ Px := π.mem_part (Finset.mem_univ x)
  have hPx_ne : Px ≠ {a, b} := fun heq ↦ by
    rcases Finset.mem_insert.mp (heq ▸ hx_in) with rfl | hxb'
    · exact hxa rfl
    · exact hxb (Finset.mem_singleton.mp hxb')
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hone_other Px hPx_mem hPx_ne)
  have hxw : x = w := Finset.mem_singleton.mp (hw ▸ hx_in)
  exact (hxw ▸ hw) ▸ hPx_mem

/-- If two distinct leaves `ℓ₁ ≠ ℓ₂` share the same unique neighbor `c`, then no three-element set
`{c, d, x}` disjoint from `{ℓ₁, ℓ₂}` can securely dominate the graph: swapping at `ℓ₁` forces `c`
to leave the set, leaving `ℓ₂` undominated. -/
private lemma not_isSecureDominatingSet_triple_of_two_leaves {G : SimpleGraph V}
    {c d x ℓ₁ ℓ₂ : V} (hℓ12 : ℓ₁ ≠ ℓ₂)
    (hN₁ : ∀ z : V, G.Adj ℓ₁ z ↔ z = c) (hN₂ : ∀ z : V, G.Adj ℓ₂ z ↔ z = c)
    (hℓ₁_not : ℓ₁ ∉ ({c, d, x} : Set V)) (hℓ₂_not : ℓ₂ ∉ ({c, d, x} : Set V)) :
    ¬ IsSecureDominatingSet G ({c, d, x} : Set V) := by
  intro hsd
  obtain ⟨v, _, hadj₁, hdom⟩ := hsd.2 ℓ₁ hℓ₁_not
  have hvc : v = c := (hN₁ v).mp hadj₁
  subst hvc
  have hℓ₂_out : ℓ₂ ∉ ((({v, d, x} : Set V) \ {v}) ∪ {ℓ₁}) := fun hm ↦
    hm.elim (fun h ↦ hℓ₂_not h.1) (fun h ↦ hℓ12.symm (Set.mem_singleton_iff.mp h))
  obtain ⟨w, hw, hadj₂⟩ := (G.isDominatingSet_iff _).mp hdom ℓ₂ hℓ₂_out
  have hwc : w = v := (hN₂ w).mp hadj₂
  subst hwc
  rcases hw with ⟨_, hne⟩ | heq
  · exact hne rfl
  · exact G.loopless.irrefl w (Set.mem_singleton_iff.mp heq ▸ hadj₁)

/-- On a vertex type of cardinality at least `5`, any four vertices omit at least one vertex. -/
private lemma exists_vert_notMem_four [Fintype V] (hn : 5 ≤ Fintype.card V) (a b c d : V) :
    ∃ x : V, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  classical
  have hrem_pos : 0 < (Finset.univ \ ({a, b, c, d} : Finset V)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hc : ({a, b, c, d} : Finset V).card ≤ 4 := by
      calc ({a, b, c, d} : Finset V).card
          ≤ ({b, c, d} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, d} : Finset V).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hrem_pos
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hx
  exact ⟨x, hx⟩

/-- In a tree `T ≄ P_5` of order at least `5`, if `{a, b, x}` securely dominates `T` for every
`x ∉ {a, b}`, then `{a, b}` already dominates `T`. -/
private lemma adj_pair_of_forall_triple_sd [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 5 ≤ Fintype.card V)
    (hnotP5 : ¬ Nonempty (T ≃g SimpleGraph.pathGraph 5)) {a b : V} (hab : a ≠ b)
    (htriple_sd : ∀ x : V, x ≠ a → x ≠ b → IsSecureDominatingSet T ({a, b, x} : Set V)) :
    ∀ z : V, z ≠ a → z ≠ b → T.Adj a z ∨ T.Adj b z := by
  classical
  let U : Finset V := Finset.univ \ (T.closedNeighborFinset a ∪ T.closedNeighborFinset b)
  have hmem_U_iff : ∀ w : V, w ∈ U ↔ w ≠ a ∧ ¬ T.Adj a w ∧ w ≠ b ∧ ¬ T.Adj b w := fun w ↦ by
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union,
      SimpleGraph.mem_closedNeighborFinset, true_and, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩⟩
  have hadj_of_mem_U : ∀ w ∈ U, ∀ x : V, x ≠ a → x ≠ b → x ≠ w → T.Adj x w := by
    intro w hwU x hxa hxb hxw
    obtain ⟨hwa, hnaw, hwb, hnbw⟩ := (hmem_U_iff w).mp hwU
    have hdom := (htriple_sd x hxa hxb).isDominatingSet
    have hw_not : w ∉ ({a, b, x} : Set V) := by simp [hwa, hwb, hxw.symm]
    obtain ⟨v, hv, hadj⟩ := (T.isDominatingSet_iff _).mp hdom w hw_not
    rcases hv with rfl | rfl | rfl
    · exact absurd hadj.symm hnaw
    · exact absurd hadj.symm hnbw
    · exact hadj.symm
  have hU_le1 : U.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    by_contra hu12
    obtain ⟨hu₁a, _, hu₁b, _⟩ := (hmem_U_iff u₁).mp hu₁
    have hadj12 : T.Adj u₁ u₂ := hadj_of_mem_U u₂ hu₂ u₁ hu₁a hu₁b hu12
    obtain ⟨x, hxa, hxb, hxu₁, hxu₂⟩ := exists_vert_notMem_four hn a b u₁ u₂
    exact not_adj_triangle_of_isAcyclic hT.isAcyclic
      (hadj_of_mem_U u₁ hu₁ x hxa hxb hxu₁) hadj12 (hadj_of_mem_U u₂ hu₂ x hxa hxb hxu₂)
  have hU_empty : U = ∅ := by
    by_contra hUne
    have hU_card1 : U.card = 1 :=
      le_antisymm hU_le1 (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hUne))
    obtain ⟨w, hwU_eq⟩ := Finset.card_eq_one.mp hU_card1
    have hwU : w ∈ U := hwU_eq ▸ Finset.mem_singleton_self w
    obtain ⟨hwa, _, hwb, _⟩ := (hmem_U_iff w).mp hwU
    let R : Finset V := Finset.univ \ ({a, b, w} : Finset V)
    have hcard_abw : ({a, b, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hwa.symm]),
        Finset.card_pair hwb.symm]
    have hR_card : R.card = Fintype.card V - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_abw]
    let Ra : Finset V := R ∩ T.neighborFinset a
    let Rb : Finset V := R ∩ T.neighborFinset b
    have hR_sub : R ⊆ Ra ∪ Rb := fun x hxR ↦ by
      have hx_not : x ≠ a ∧ x ≠ b ∧ x ≠ w := by
        simpa [R, Finset.mem_sdiff] using hxR
      have hx_notU : x ∉ U := by
        rw [hwU_eq, Finset.mem_singleton]
        exact hx_not.2.2
      have hx_dom : T.Adj a x ∨ T.Adj b x := by
        rw [hmem_U_iff] at hx_notU
        tauto
      rcases hx_dom with hadja | hadjb
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hxR, (T.mem_neighborFinset a x).mpr hadja⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hxR, (T.mem_neighborFinset b x).mpr hadjb⟩)
    have hRa_le1 : Ra.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      obtain ⟨hx₁R, hx₁a⟩ := Finset.mem_inter.mp hx₁
      obtain ⟨hx₂R, hx₂a⟩ := Finset.mem_inter.mp hx₂
      have h1 : x₁ ≠ a ∧ x₁ ≠ b ∧ x₁ ≠ w := by simpa [R, Finset.mem_sdiff] using hx₁R
      have h2 : x₂ ≠ a ∧ x₂ ≠ b ∧ x₂ ≠ w := by simpa [R, Finset.mem_sdiff] using hx₂R
      exact eq_of_common_neighbors_of_isAcyclic hT.isAcyclic hwa.symm
        ((T.mem_neighborFinset a x₁).mp hx₁a) (hadj_of_mem_U w hwU x₁ h1.1 h1.2.1 h1.2.2).symm
        ((T.mem_neighborFinset a x₂).mp hx₂a) (hadj_of_mem_U w hwU x₂ h2.1 h2.2.1 h2.2.2).symm
    have hRb_le1 : Rb.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
      obtain ⟨hx₁R, hx₁b⟩ := Finset.mem_inter.mp hx₁
      obtain ⟨hx₂R, hx₂b⟩ := Finset.mem_inter.mp hx₂
      have h1 : x₁ ≠ a ∧ x₁ ≠ b ∧ x₁ ≠ w := by simpa [R, Finset.mem_sdiff] using hx₁R
      have h2 : x₂ ≠ a ∧ x₂ ≠ b ∧ x₂ ≠ w := by simpa [R, Finset.mem_sdiff] using hx₂R
      exact eq_of_common_neighbors_of_isAcyclic hT.isAcyclic hwb.symm
        ((T.mem_neighborFinset b x₁).mp hx₁b) (hadj_of_mem_U w hwU x₁ h1.1 h1.2.1 h1.2.2).symm
        ((T.mem_neighborFinset b x₂).mp hx₂b) (hadj_of_mem_U w hwU x₂ h2.1 h2.2.1 h2.2.2).symm
    have hR_le_sum : R.card ≤ Ra.card + Rb.card :=
      (Finset.card_le_card hR_sub).trans (Finset.card_union_le Ra Rb)
    have hcard5 : Fintype.card V = 5 := by omega
    have hRa_eq1 : Ra.card = 1 := by omega
    have hRb_eq1 : Rb.card = 1 := by omega
    obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hRa_eq1
    obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hRb_eq1
    have hx₁Ra : x₁ ∈ Ra := hx₁_eq ▸ Finset.mem_singleton_self x₁
    have hx₂Rb : x₂ ∈ Rb := hx₂_eq ▸ Finset.mem_singleton_self x₂
    have hx12 : x₁ ≠ x₂ := fun heq ↦ by
      subst heq
      have hsub1 : R ⊆ {x₁} := fun z hz ↦ by
        simpa [hx₁_eq, hx₂_eq] using hR_sub hz
      have hle1 : R.card ≤ 1 :=
        (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton x₁)
      omega
    have h1 : x₁ ≠ a ∧ x₁ ≠ b ∧ x₁ ≠ w := by
      simpa [R, Finset.mem_sdiff] using (Finset.mem_inter.mp hx₁Ra).1
    have h2 : x₂ ≠ a ∧ x₂ ≠ b ∧ x₂ ≠ w := by
      simpa [R, Finset.mem_sdiff] using (Finset.mem_inter.mp hx₂Rb).1
    have hnodup : [a, x₁, w, x₂, b].Nodup := by
      simp [h1.1.symm, hwa.symm, h2.1.symm, hab, h1.2.2, hx12, h1.2.1, h2.2.2.symm, hwb, h2.2.1]
    exact hnotP5 (nonempty_iso_pathGraph_five_of_walk hT hcard5 hnodup
      ((T.mem_neighborFinset a x₁).mp (Finset.mem_inter.mp hx₁Ra).2)
      (hadj_of_mem_U w hwU x₁ h1.1 h1.2.1 h1.2.2)
      (hadj_of_mem_U w hwU x₂ h2.1 h2.2.1 h2.2.2).symm
      ((T.mem_neighborFinset b x₂).mp (Finset.mem_inter.mp hx₂Rb).2).symm)
  intro z hza hzb
  have hz_notU : z ∉ U := by simp [hU_empty]
  rw [hmem_U_iff] at hz_notU
  tauto

/-- For every finite tree `T` of order $n = |V| \ge 5$ not isomorphic to $P_5$,
$\mathrm{SEC}(T) \le n - 2$. -/
theorem secCoalitionNumber_le_card_sub_two_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 5 ≤ Fintype.card V)
    (hnotP5 : ¬ Nonempty (T ≃g SimpleGraph.pathGraph 5)) :
    secCoalitionNumber T ≤ Fintype.card V - 2 := by
  classical
  have hlt_n := secCoalitionNumber_lt_card_of_isTree hT hn
  by_contra hgt
  have hsec_eq : secCoalitionNumber T = Fintype.card V - 1 := by omega
  obtain ⟨π, hπ, hπcard⟩ := exists_isSecPartition_card_eq_secCoalitionNumber T
  rw [hsec_eq] at hπcard
  obtain ⟨a, b, hab, _, hone_other, hsing_mem⟩ :=
    exists_pair_and_singletons_of_card_parts_eq_card_sub_one (by omega) hπcard
  have hne_top : T ≠ ⊤ := ne_top_of_isAcyclic_of_three_le hT.isAcyclic (by omega)
  have htriple_sd : ∀ x : V, x ≠ a → x ≠ b → IsSecureDominatingSet T ({a, b, x} : Set V) := by
    intro x hxa hxb
    obtain ⟨B, hB, hcoal⟩ :=
      (isSecPartition_iff_of_ne_top hne_top π).mp hπ {x} (hsing_mem x hxa hxb)
    by_cases hBab : B = {a, b}
    · subst hBab
      have hset : (({x} : Finset V) : Set V) ∪ (({a, b} : Finset V) : Set V) =
          ({a, b, x} : Set V) := by
        ext z
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        tauto
      exact hset ▸ hcoal.isSecureDominatingSet_union
    · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (hone_other B hB hBab)
      simp only [Finset.coe_singleton, isSecureCoalition_singleton_iff] at hcoal
      have hle4 := card_le_four_of_isTree_of_pair_isSecureDominatingSet hT hcoal.1 hcoal.2.2
      omega
  have hdom_ab := adj_pair_of_forall_triple_sd hT hn hnotP5 hab htriple_sd
  let Sa : Finset V := T.neighborFinset a \ T.closedNeighborFinset b
  let Sb : Finset V := T.neighborFinset b \ T.closedNeighborFinset a
  let M : Finset V := T.neighborFinset a ∩ T.neighborFinset b
  have hmem_Sa : ∀ v : V, v ∈ Sa ↔ T.Adj a v ∧ v ≠ b ∧ ¬ T.Adj b v := fun v ↦ by
    simp [Sa, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_closedNeighborFinset, eq_comm]
  have hmem_Sb : ∀ v : V, v ∈ Sb ↔ T.Adj b v ∧ v ≠ a ∧ ¬ T.Adj a v := fun v ↦ by
    simp [Sb, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_closedNeighborFinset, eq_comm]
  have hmem_M : ∀ v : V, v ∈ M ↔ T.Adj a v ∧ T.Adj b v := fun v ↦ by
    simp [M, SimpleGraph.mem_neighborFinset]
  have hdisj_ab_Sa : Disjoint ({a, b} : Finset V) Sa := by
    refine Finset.disjoint_left.mpr fun v hv hvSa ↦ ?_
    obtain ⟨hadj, hvb, _⟩ := (hmem_Sa v).mp hvSa
    rcases Finset.mem_insert.mp hv with rfl | hvb'
    · exact hadj.ne rfl
    · exact hvb (Finset.mem_singleton.mp hvb')
  have hdisj_ab_Sb : Disjoint ({a, b} : Finset V) Sb := by
    refine Finset.disjoint_left.mpr fun v hv hvSb ↦ ?_
    obtain ⟨hadj, hva, _⟩ := (hmem_Sb v).mp hvSb
    rcases Finset.mem_insert.mp hv with rfl | hvb'
    · exact hva rfl
    · exact hadj.ne (Finset.mem_singleton.mp hvb').symm
  have hdisj_Sa_Sb : Disjoint Sa Sb :=
    Finset.disjoint_left.mpr fun v hvSa hvSb ↦ ((hmem_Sb v).mp hvSb).2.2 ((hmem_Sa v).mp hvSa).1
  have hdisj_M : Disjoint (({a, b} : Finset V) ∪ Sa ∪ Sb) M := by
    refine Finset.disjoint_right.mpr fun v hvM hvL ↦ ?_
    obtain ⟨hadja, hadjb⟩ := (hmem_M v).mp hvM
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvL
    rcases hvL with ((rfl | rfl) | hvSa) | hvSb
    · exact hadja.ne rfl
    · exact hadjb.ne rfl
    · exact ((hmem_Sa v).mp hvSa).2.2 hadjb
    · exact ((hmem_Sb v).mp hvSb).2.2 hadja
  have huniv_part : ({a, b} : Finset V) ∪ Sa ∪ Sb ∪ M = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases hva : v = a
    · exact Or.inl (Or.inl (Or.inl (Or.inl hva)))
    · by_cases hvb : v = b
      · exact Or.inl (Or.inl (Or.inl (Or.inr hvb)))
      · by_cases hadja : T.Adj a v <;> by_cases hadjb : T.Adj b v
        · exact Or.inr ((hmem_M v).mpr ⟨hadja, hadjb⟩)
        · exact Or.inl (Or.inl (Or.inr ((hmem_Sa v).mpr ⟨hadja, hvb, hadjb⟩)))
        · exact Or.inl (Or.inr ((hmem_Sb v).mpr ⟨hadjb, hva, hadja⟩))
        · rcases hdom_ab v hva hvb with h | h
          · exact absurd h hadja
          · exact absurd h hadjb
  have hsum_parts : 2 + Sa.card + Sb.card + M.card = Fintype.card V := by
    have hc := congrArg Finset.card huniv_part
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj_M,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ab_Sb, hdisj_Sa_Sb⟩),
      Finset.card_union_of_disjoint hdisj_ab_Sa, Finset.card_pair hab] at hc
    exact hc
  have hM_le1 : M.card ≤ 1 := card_inter_neighborFinset_le_one_of_isAcyclic hT.isAcyclic hab
  have hadj_of_Sa : ∀ v ∈ Sa, ∀ z : V, T.Adj v z → z = a ∨ z ∈ Sb := by
    intro v hvSa z hadj
    obtain ⟨hadj_av, hvb, hnadj_bv⟩ := (hmem_Sa v).mp hvSa
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · subst hzb
        exact absurd hadj.symm hnadj_bv
      · rcases hdom_ab z hza hzb with hadj_az | hadj_bz
        · exact absurd hadj (fun h ↦ not_adj_triangle_of_isAcyclic hT.isAcyclic hadj_av h hadj_az)
        · refine Or.inr ((hmem_Sb z).mpr ⟨hadj_bz, hza, fun hadj_az ↦ ?_⟩)
          exact not_adj_triangle_of_isAcyclic hT.isAcyclic hadj_av hadj hadj_az
  have hadj_of_Sb : ∀ v ∈ Sb, ∀ z : V, T.Adj v z → z = b ∨ z ∈ Sa := by
    intro v hvSb z hadj
    obtain ⟨hadj_bv, hva, hnadj_av⟩ := (hmem_Sb v).mp hvSb
    by_cases hzb : z = b
    · exact Or.inl hzb
    · by_cases hza : z = a
      · subst hza
        exact absurd hadj.symm hnadj_av
      · rcases hdom_ab z hza hzb with hadj_az | hadj_bz
        · refine Or.inr ((hmem_Sa z).mpr ⟨hadj_az, hzb, fun hadj_bz ↦ ?_⟩)
          exact not_adj_triangle_of_isAcyclic hT.isAcyclic hadj_bv hadj hadj_bz
        · exact absurd hadj (fun h ↦ not_adj_triangle_of_isAcyclic hT.isAcyclic hadj_bv h hadj_bz)
  by_cases hcross : ∃ ua ∈ Sa, ∃ ub ∈ Sb, T.Adj ua ub
  · -- Case with a cross-edge ua ~ ub between Sa and Sb.
    obtain ⟨ua, huaSa, ub, hubSb, hadj_uab⟩ := hcross
    obtain ⟨hadj_aua, huab_ne_b, _⟩ := (hmem_Sa ua).mp huaSa
    obtain ⟨hadj_bub, huba_ne_a, _⟩ := (hmem_Sb ub).mp hubSb
    let p_ab : T.Walk a b := .cons hadj_aua (.cons hadj_uab (.cons hadj_bub.symm .nil))
    have hp_ab : p_ab.IsPath := by
      simp [p_ab, SimpleGraph.Walk.cons_isPath_iff, hadj_aua.ne, hadj_uab.ne, huab_ne_b,
        hadj_bub.ne.symm, huba_ne_a.symm, hab]
    have hM_empty : M = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun m hm ↦ ?_
      obtain ⟨hadj_am, hadj_bm⟩ := (hmem_M m).mp hm
      let q_ab : T.Walk a b := .cons hadj_am (.cons hadj_bm.symm .nil)
      have hq_ab : q_ab.IsPath := by
        simp [q_ab, SimpleGraph.Walk.cons_isPath_iff, hadj_am.ne, hadj_bm.ne.symm, hab]
      have hlen := congrArg (fun r : T.Path a b ↦ r.1.length)
        ((hT.isAcyclic.subsingleton_path a b).elim ⟨p_ab, hp_ab⟩ ⟨q_ab, hq_ab⟩)
      simp [p_ab, q_ab] at hlen
    have hcross_unique : ∀ x ∈ Sa, ∀ y ∈ Sb, T.Adj x y → x = ua ∧ y = ub := by
      intro x hxSa y hySb hxy
      obtain ⟨hadj_ax, hxb, _⟩ := (hmem_Sa x).mp hxSa
      obtain ⟨hadj_by, hya, _⟩ := (hmem_Sb y).mp hySb
      let q_ab : T.Walk a b := .cons hadj_ax (.cons hxy (.cons hadj_by.symm .nil))
      have hq_ab : q_ab.IsPath := by
        simp [q_ab, SimpleGraph.Walk.cons_isPath_iff, hadj_ax.ne, hxy.ne, hxb,
          hadj_by.ne.symm, hya.symm, hab]
      have hsupp := congrArg (fun r : T.Path a b ↦ r.1.support)
        ((hT.isAcyclic.subsingleton_path a b).elim ⟨q_ab, hq_ab⟩ ⟨p_ab, hp_ab⟩)
      simpa [p_ab, q_ab] using hsupp
    have hleaf_Sa : ∀ ℓ ∈ Sa.erase ua, ∀ z : V, T.Adj ℓ z ↔ z = a := by
      intro ℓ hℓ z
      obtain ⟨hℓua, hℓSa⟩ := Finset.mem_erase.mp hℓ
      refine ⟨fun hadj ↦ ?_, fun heq ↦ heq ▸ ((hmem_Sa ℓ).mp hℓSa).1.symm⟩
      rcases hadj_of_Sa ℓ hℓSa z hadj with rfl | hzSb
      · rfl
      · exact absurd (hcross_unique ℓ hℓSa z hzSb hadj).1 hℓua
    have hleaf_Sb : ∀ ℓ ∈ Sb.erase ub, ∀ z : V, T.Adj ℓ z ↔ z = b := by
      intro ℓ hℓ z
      obtain ⟨hℓub, hℓSb⟩ := Finset.mem_erase.mp hℓ
      refine ⟨fun hadj ↦ ?_, fun heq ↦ heq ▸ ((hmem_Sb ℓ).mp hℓSb).1.symm⟩
      rcases hadj_of_Sb ℓ hℓSb z hadj with rfl | hzSa
      · rfl
      · exact absurd (hcross_unique z hzSa ℓ hℓSb hadj.symm).2 hℓub
    have hM_card0 : M.card = 0 := by simp [hM_empty]
    have hc_Sa : (Sa.erase ua).card + 1 = Sa.card := Finset.card_erase_add_one huaSa
    have hc_Sb : (Sb.erase ub).card + 1 = Sb.card := Finset.card_erase_add_one hubSb
    by_cases hLa : (Sa.erase ua).Nonempty <;> by_cases hLb : (Sb.erase ub).Nonempty
    · obtain ⟨ℓa, hℓa⟩ := hLa
      obtain ⟨ℓb, hℓb⟩ := hLb
      obtain ⟨hℓaua, hℓaSa⟩ := Finset.mem_erase.mp hℓa
      obtain ⟨hℓbub, hℓbSb⟩ := Finset.mem_erase.mp hℓb
      have hℓa_ne_a : ℓa ≠ a := ((hmem_Sa ℓa).mp hℓaSa).1.ne.symm
      have hℓa_ne_b : ℓa ≠ b := ((hmem_Sa ℓa).mp hℓaSa).2.1
      have hsd := htriple_sd ℓa hℓa_ne_a hℓa_ne_b
      have hub_ne_ℓa : ub ≠ ℓa := fun heq ↦ Finset.disjoint_left.mp hdisj_Sa_Sb hℓaSa (heq ▸ hubSb)
      have hub_not : ub ∉ ({a, b, ℓa} : Set V) := by
        simp [huba_ne_a, hadj_bub.ne.symm, hub_ne_ℓa]
      obtain ⟨v, hv, hadj_ubv, hdom⟩ := hsd.2 ub hub_not
      have hvb : v = b := by
        rcases hv with rfl | rfl | hv_eq
        · exact absurd hadj_ubv.symm ((hmem_Sb ub).mp hubSb).2.2
        · rfl
        · rw [hv_eq] at hadj_ubv
          exact absurd ((hleaf_Sa ℓa hℓa ub).mp hadj_ubv.symm) huba_ne_a
      subst hvb
      have hℓb_ne_a : ℓb ≠ a := ((hmem_Sb ℓb).mp hℓbSb).2.1
      have hℓb_ne_ℓa : ℓb ≠ ℓa := fun heq ↦ Finset.disjoint_left.mp hdisj_Sa_Sb hℓaSa (heq ▸ hℓbSb)
      have hℓb_out : ℓb ∉ ((({a, v, ℓa} : Set V) \ {v}) ∪ {ub}) := by
        simp [hℓb_ne_a, hℓb_ne_ℓa, hℓbub]
      obtain ⟨w, hw, hadj_ℓbw⟩ := (T.isDominatingSet_iff _).mp hdom ℓb hℓb_out
      have hwb : w = v := (hleaf_Sb ℓb hℓb w).mp hadj_ℓbw
      subst hwb
      rcases hw with ⟨_, hne⟩ | heq
      · exact hne rfl
      · exact hadj_bub.ne (Set.mem_singleton_iff.mp heq)
    · rw [Finset.not_nonempty_iff_eq_empty] at hLb
      have hLb0 : (Sb.erase ub).card = 0 := by simp [hLb]
      by_cases hLa2 : 2 ≤ (Sa.erase ua).card
      · obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Sa.erase ua).card)
        have hℓ₁Sa := Finset.erase_subset ua Sa hℓ₁
        have hℓ₂Sa := Finset.erase_subset ua Sa hℓ₂
        have hsd := htriple_sd ub huba_ne_a hadj_bub.ne.symm
        have hℓ₁ub : ℓ₁ ≠ ub :=
          fun heq ↦ Finset.disjoint_left.mp hdisj_Sa_Sb hℓ₁Sa (heq ▸ hubSb)
        have hℓ₂ub : ℓ₂ ≠ ub :=
          fun heq ↦ Finset.disjoint_left.mp hdisj_Sa_Sb hℓ₂Sa (heq ▸ hubSb)
        have hℓ₁_not : ℓ₁ ∉ ({a, b, ub} : Set V) := by
          simp [((hmem_Sa ℓ₁).mp hℓ₁Sa).1.ne.symm, ((hmem_Sa ℓ₁).mp hℓ₁Sa).2.1, hℓ₁ub]
        have hℓ₂_not : ℓ₂ ∉ ({a, b, ub} : Set V) := by
          simp [((hmem_Sa ℓ₂).mp hℓ₂Sa).1.ne.symm, ((hmem_Sa ℓ₂).mp hℓ₂Sa).2.1, hℓ₂ub]
        exact not_isSecureDominatingSet_triple_of_two_leaves hℓ12
          (hleaf_Sa ℓ₁ hℓ₁) (hleaf_Sa ℓ₂ hℓ₂) hℓ₁_not hℓ₂_not hsd
      · have hcard5 : Fintype.card V = 5 := by omega
        have hLa1 : (Sa.erase ua).card = 1 := by omega
        obtain ⟨ℓa, hℓa_eq⟩ := Finset.card_eq_one.mp hLa1
        have hℓa : ℓa ∈ Sa.erase ua := hℓa_eq ▸ Finset.mem_singleton_self ℓa
        obtain ⟨hℓaua, hℓaSa⟩ := Finset.mem_erase.mp hℓa
        have hℓaub : ℓa ≠ ub :=
          fun h ↦ Finset.disjoint_left.mp hdisj_Sa_Sb hℓaSa (h ▸ hubSb)
        have hnodup : [ℓa, a, ua, ub, b].Nodup := by
          simp [((hmem_Sa ℓa).mp hℓaSa).1.ne.symm, hℓaua, hℓaub,
            ((hmem_Sa ℓa).mp hℓaSa).2.1, hadj_aua.ne, huba_ne_a.symm, hab, hadj_uab.ne,
            huab_ne_b, hadj_bub.ne.symm]
        exact hnotP5 (nonempty_iso_pathGraph_five_of_walk hT hcard5 hnodup
          ((hmem_Sa ℓa).mp hℓaSa).1.symm hadj_aua hadj_uab hadj_bub.symm)
    · rw [Finset.not_nonempty_iff_eq_empty] at hLa
      have hLa0 : (Sa.erase ua).card = 0 := by simp [hLa]
      by_cases hLb2 : 2 ≤ (Sb.erase ub).card
      · obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Sb.erase ub).card)
        have hℓ₁Sb := Finset.erase_subset ub Sb hℓ₁
        have hℓ₂Sb := Finset.erase_subset ub Sb hℓ₂
        have hsd : IsSecureDominatingSet T ({b, a, ua} : Set V) := by
          have hset : ({a, b, ua} : Set V) = {b, a, ua} := by ext z; simp [or_left_comm]
          exact hset ▸ htriple_sd ua hadj_aua.ne.symm huab_ne_b
        have hℓ₁ua : ℓ₁ ≠ ua :=
          fun heq ↦ Finset.disjoint_left.mp hdisj_Sa_Sb huaSa (heq ▸ hℓ₁Sb)
        have hℓ₂ua : ℓ₂ ≠ ua :=
          fun heq ↦ Finset.disjoint_left.mp hdisj_Sa_Sb huaSa (heq ▸ hℓ₂Sb)
        have hℓ₁_not : ℓ₁ ∉ ({b, a, ua} : Set V) := by
          simp [((hmem_Sb ℓ₁).mp hℓ₁Sb).1.ne.symm, ((hmem_Sb ℓ₁).mp hℓ₁Sb).2.1, hℓ₁ua]
        have hℓ₂_not : ℓ₂ ∉ ({b, a, ua} : Set V) := by
          simp [((hmem_Sb ℓ₂).mp hℓ₂Sb).1.ne.symm, ((hmem_Sb ℓ₂).mp hℓ₂Sb).2.1, hℓ₂ua]
        exact not_isSecureDominatingSet_triple_of_two_leaves hℓ12
          (hleaf_Sb ℓ₁ hℓ₁) (hleaf_Sb ℓ₂ hℓ₂) hℓ₁_not hℓ₂_not hsd
      · have hcard5 : Fintype.card V = 5 := by omega
        have hLb1 : (Sb.erase ub).card = 1 := by omega
        obtain ⟨ℓb, hℓb_eq⟩ := Finset.card_eq_one.mp hLb1
        have hℓb : ℓb ∈ Sb.erase ub := hℓb_eq ▸ Finset.mem_singleton_self ℓb
        obtain ⟨hℓbub, hℓbSb⟩ := Finset.mem_erase.mp hℓb
        have huaℓb : ua ≠ ℓb :=
          fun h ↦ Finset.disjoint_left.mp hdisj_Sa_Sb huaSa (h ▸ hℓbSb)
        have hnodup : [a, ua, ub, b, ℓb].Nodup := by
          simp [hadj_aua.ne, huba_ne_a.symm, hab, ((hmem_Sb ℓb).mp hℓbSb).2.1.symm,
            hadj_uab.ne, huab_ne_b, huaℓb,
            hadj_bub.ne.symm, hℓbub.symm, ((hmem_Sb ℓb).mp hℓbSb).1.ne]
        exact hnotP5 (nonempty_iso_pathGraph_five_of_walk hT hcard5 hnodup
          hadj_aua hadj_uab hadj_bub.symm ((hmem_Sb ℓb).mp hℓbSb).1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hLa hLb
      have hLa0 : (Sa.erase ua).card = 0 := by simp [hLa]
      have hLb0 : (Sb.erase ub).card = 0 := by simp [hLb]
      omega
  · -- Case with zero cross-edges between Sa and Sb.
    have hleaf_Sa : ∀ ℓ ∈ Sa, ∀ z : V, T.Adj ℓ z ↔ z = a := by
      intro ℓ hℓSa z
      refine ⟨fun hadj ↦ ?_, fun heq ↦ heq ▸ ((hmem_Sa ℓ).mp hℓSa).1.symm⟩
      rcases hadj_of_Sa ℓ hℓSa z hadj with rfl | hzSb
      · rfl
      · exact absurd ⟨ℓ, hℓSa, z, hzSb, hadj⟩ hcross
    have hleaf_Sb : ∀ ℓ ∈ Sb, ∀ z : V, T.Adj ℓ z ↔ z = b := by
      intro ℓ hℓSb z
      refine ⟨fun hadj ↦ ?_, fun heq ↦ heq ▸ ((hmem_Sb ℓ).mp hℓSb).1.symm⟩
      rcases hadj_of_Sb ℓ hℓSb z hadj with rfl | hzSa
      · rfl
      · exact absurd ⟨z, hzSa, ℓ, hℓSb, hadj.symm⟩ hcross
    by_cases hSa2 : 2 ≤ Sa.card
    · obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sa.card)
      obtain ⟨x, hxa, hxb, hxℓ₁, hxℓ₂⟩ := exists_vert_notMem_four hn a b ℓ₁ ℓ₂
      have hℓ₁_not : ℓ₁ ∉ ({a, b, x} : Set V) := by
        simp [((hmem_Sa ℓ₁).mp hℓ₁).1.ne.symm, ((hmem_Sa ℓ₁).mp hℓ₁).2.1, hxℓ₁.symm]
      have hℓ₂_not : ℓ₂ ∉ ({a, b, x} : Set V) := by
        simp [((hmem_Sa ℓ₂).mp hℓ₂).1.ne.symm, ((hmem_Sa ℓ₂).mp hℓ₂).2.1, hxℓ₂.symm]
      exact not_isSecureDominatingSet_triple_of_two_leaves hℓ12
        (hleaf_Sa ℓ₁ hℓ₁) (hleaf_Sa ℓ₂ hℓ₂) hℓ₁_not hℓ₂_not (htriple_sd x hxa hxb)
    · by_cases hSb2 : 2 ≤ Sb.card
      · obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sb.card)
        obtain ⟨x, hxa, hxb, hxℓ₁, hxℓ₂⟩ := exists_vert_notMem_four hn a b ℓ₁ ℓ₂
        have hsd : IsSecureDominatingSet T ({b, a, x} : Set V) := by
          have hset : ({a, b, x} : Set V) = {b, a, x} := by ext z; simp [or_left_comm]
          exact hset ▸ htriple_sd x hxa hxb
        have hℓ₁_not : ℓ₁ ∉ ({b, a, x} : Set V) := by
          simp [((hmem_Sb ℓ₁).mp hℓ₁).1.ne.symm, ((hmem_Sb ℓ₁).mp hℓ₁).2.1, hxℓ₁.symm]
        have hℓ₂_not : ℓ₂ ∉ ({b, a, x} : Set V) := by
          simp [((hmem_Sb ℓ₂).mp hℓ₂).1.ne.symm, ((hmem_Sb ℓ₂).mp hℓ₂).2.1, hxℓ₂.symm]
        exact not_isSecureDominatingSet_triple_of_two_leaves hℓ12
          (hleaf_Sb ℓ₁ hℓ₁) (hleaf_Sb ℓ₂ hℓ₂) hℓ₁_not hℓ₂_not hsd
      · have hcard5 : Fintype.card V = 5 := by omega
        have hSa1 : Sa.card = 1 := by omega
        have hSb1 : Sb.card = 1 := by omega
        have hM1 : M.card = 1 := by omega
        obtain ⟨ℓa, hℓa_eq⟩ := Finset.card_eq_one.mp hSa1
        obtain ⟨ℓb, hℓb_eq⟩ := Finset.card_eq_one.mp hSb1
        obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hM1
        have hℓa : ℓa ∈ Sa := hℓa_eq ▸ Finset.mem_singleton_self ℓa
        have hℓb : ℓb ∈ Sb := hℓb_eq ▸ Finset.mem_singleton_self ℓb
        have hm : m ∈ M := hm_eq ▸ Finset.mem_singleton_self m
        obtain ⟨hadj_am, hadj_bm⟩ := (hmem_M m).mp hm
        have hℓam : ℓa ≠ m :=
          fun h ↦ Finset.disjoint_right.mp hdisj_M hm (by simp [h ▸ hℓa])
        have hℓaℓb : ℓa ≠ ℓb :=
          fun h ↦ Finset.disjoint_left.mp hdisj_Sa_Sb hℓa (h ▸ hℓb)
        have hmℓb : m ≠ ℓb :=
          fun h ↦ Finset.disjoint_right.mp hdisj_M hm (by simp [h ▸ hℓb])
        have hnodup : [ℓa, a, m, b, ℓb].Nodup := by
          simp [((hmem_Sa ℓa).mp hℓa).1.ne.symm, hℓam, ((hmem_Sa ℓa).mp hℓa).2.1, hℓaℓb,
            hadj_am.ne, hab, ((hmem_Sb ℓb).mp hℓb).2.1.symm, hadj_bm.ne.symm, hmℓb,
            ((hmem_Sb ℓb).mp hℓb).1.ne]
        exact hnotP5 (nonempty_iso_pathGraph_five_of_walk hT hcard5 hnodup
          ((hmem_Sa ℓa).mp hℓa).1.symm hadj_am hadj_bm.symm ((hmem_Sb ℓb).mp hℓb).1)

/-- The six-vertex path $P_6$ has secure coalition number `4 = 6 - 2`, witnessing sharpness of the
tree bound $\mathrm{SEC}(T) \le |V| - 2$. -/
theorem secCoalitionNumber_pathGraph_six :
    secCoalitionNumber (SimpleGraph.pathGraph 6) = 4 := by
  have hge : 4 ≤ secCoalitionNumber (SimpleGraph.pathGraph 6) := by
    have hcard : p6Pi2.parts.card = 4 := by decide
    exact hcard ▸ card_le_secCoalitionNumber_of_isSecPartition
      isSecPartition_p6Pi2_and_not_isCoalitionPartition.1
  have hnotP5 : ¬ Nonempty (SimpleGraph.pathGraph 6 ≃g SimpleGraph.pathGraph 5) := by
    rintro ⟨iso⟩
    have hcard := Fintype.card_congr iso.toEquiv
    simp at hcard
  have hle : secCoalitionNumber (SimpleGraph.pathGraph 6) ≤ 4 := by
    simpa using secCoalitionNumber_le_card_sub_two_of_isTree
      (SimpleGraph.isTree_pathGraph_add_one 5) (by simp) hnotP5
  exact le_antisymm hle hge

/-- Explicit star/path characterization of trees achieving $\mathrm{SEC}(T) = |V| - 1$: either
$|V| = 4$ and `T = SimpleGraph.starGraph r` for some center `r : V`, or $|V| = 5$ and
$T \cong P_5$. -/
theorem secCoalitionNumber_eq_card_sub_one_iff_star_or_path_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    secCoalitionNumber T = Fintype.card V - 1 ↔
      (Fintype.card V = 4 ∧ ∃ r : V, T = SimpleGraph.starGraph r) ∨
        (Fintype.card V = 5 ∧ Nonempty (T ≃g SimpleGraph.pathGraph 5)) := by
  have : Nonempty V := hT.connected.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  refine ⟨fun hsec ↦ ?_, ?_⟩
  · by_cases hn4 : Fintype.card V ≤ 4
    · have hne_card : secCoalitionNumber T ≠ Fintype.card V := by omega
      have hnot_path : ¬ Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := fun hiso ↦
        hne_card ((secCoalitionNumber_eq_card_iff_of_isTree hT).mpr ⟨hn4, hiso⟩)
      classical
      have hnot_deg2 : ¬ ∀ x : V, T.degree x ≤ 2 := fun hdeg ↦
        hnot_path (hT.nonempty_iso_pathGraph_of_degree_le_two hdeg)
      push Not at hnot_deg2
      obtain ⟨r, hr⟩ := hnot_deg2
      have hlt_card : T.degree r < Fintype.card V := T.degree_lt_card_verts r
      have hcard4 : Fintype.card V = 4 := by omega
      have hdegr : T.degree r = Fintype.card V - 1 := by omega
      exact Or.inl ⟨hcard4, r,
        SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three
          (isUniversal_of_degree_eq_card_sub_one hdegr) hT.isAcyclic.cliqueFree_three⟩
    · have hn5 : 5 ≤ Fintype.card V := by omega
      have hP5 : Nonempty (T ≃g SimpleGraph.pathGraph 5) := by
        by_contra hnotP5
        have hle := secCoalitionNumber_le_card_sub_two_of_isTree hT hn5 hnotP5
        omega
      obtain ⟨iso⟩ := hP5
      have hcard5 : Fintype.card V = 5 := by simpa using Fintype.card_congr iso.toEquiv
      exact Or.inr ⟨hcard5, ⟨iso⟩⟩
  · rintro (⟨hcard4, r, rfl⟩ | ⟨hcard5, ⟨iso⟩⟩)
    · rw [secCoalitionNumber_starGraph r (by omega), hcard4]
    · rw [secCoalitionNumber_eq_of_iso iso, secCoalitionNumber_pathGraph_five, hcard5]

/-- A finite tree `T` of order $n = |V|$ satisfies $\mathrm{SEC}(T) = n - 1$ if and only if
$T \cong S_4$ or $T \cong P_5$. -/
theorem secCoalitionNumber_eq_card_sub_one_iff_of_isTree [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    secCoalitionNumber T = Fintype.card V - 1 ↔
      Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 4)) ∨
        Nonempty (T ≃g SimpleGraph.pathGraph 5) := by
  rw [secCoalitionNumber_eq_card_sub_one_iff_star_or_path_of_isTree hT]
  refine ⟨?_, ?_⟩
  · rintro (⟨hcard4, r, rfl⟩ | ⟨_, hP5⟩)
    · exact Or.inl ⟨starGraphIsoOfCardEq r (0 : Fin 4) (by simpa using hcard4)⟩
    · exact Or.inr hP5
  · rintro (hstar | hpath)
    · obtain ⟨iso⟩ := hstar
      have hcard4 : Fintype.card V = 4 := by simpa using Fintype.card_congr iso.toEquiv
      refine Or.inl ⟨hcard4, iso.symm 0, ?_⟩
      ext x y
      rw [← iso.map_adj_iff]
      simp only [SimpleGraph.starGraph_adj, iso.injective.ne_iff]
      have hx : iso x = 0 ↔ x = iso.symm 0 :=
        ⟨fun h ↦ (iso.symm_apply_apply x).symm.trans (congrArg (fun z : Fin 4 ↦ iso.symm z) h),
          fun h ↦ by rw [h, iso.apply_symm_apply]⟩
      have hy : iso y = 0 ↔ y = iso.symm 0 :=
        ⟨fun h ↦ (iso.symm_apply_apply y).symm.trans (congrArg (fun z : Fin 4 ↦ iso.symm z) h),
          fun h ↦ by rw [h, iso.apply_symm_apply]⟩
      rw [hx, hy]
    · obtain ⟨iso⟩ := hpath
      have hcard5 : Fintype.card V = 5 := by simpa using Fintype.card_congr iso.toEquiv
      exact Or.inr ⟨hcard5, ⟨iso⟩⟩

end SubTwoBoundAndCharacterization

end Papers.arxiv_2511_21170
