module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadian, Milad Poursoltani, Behruz
   Tayfeh-Rezaie, "On saturation numbers of complete multipartite graphs and even cycles",
   arXiv:2506.09767, https://arxiv.org/abs/2506.09767. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_09767/README.md.
-/

public import Papers.arxiv_2506_09767.DischargingFamilies

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_09767.CycleNeighbors
import Papers.arxiv_2506_09767.CyclePaths
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Core-Neighbor Bound on the Exceptional Family `ℱ`

Formalizes under standard Lean axioms Lemma `\ref{3Mcaseii}` in `C_{2ℓ}`-saturated graphs
(`14 ≤ ℓ`): root injectivity on `ℱ`, common-neighbor forcing of gray leaf-to-leaf edges between
distinct members of `ℱ` adjacent to the same core vertex, and the resulting linear bound
`|ℱ| ≤ 3|M| = O(1)`.

## Main declarations

* `Papers.arxiv_2506_09767.CoreSetup.two_le_degree_of_mem_core_adj_notMem_core`: core vertices
  adjacent outside `M` have degree at least `2`.
* `Papers.arxiv_2506_09767.CoreSetup.injOn_rootOf_familyF`: root assignment `u ↦ r(T_u)` is
  injective on `ℱ`.
* `Papers.arxiv_2506_09767.CoreSetup.card_familyF_le_three_mul_card_core`: `|ℱ| ≤ 3|M|`.
* `Papers.arxiv_2506_09767.exists_card_familyF_le`: uniform `O(1)` bound on `|ℱ|`.

## Source correspondence

Corresponds to `arXiv:2506.09767v1` (`MultipartiteCycleSat_6_11.tex`):
* Section 4.2, Lemma 4.12 (`\label{3Mcaseii}`, lines 1382–1402).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2506_09767

namespace CoreSetup

variable {ℓ : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### 1. Walk-Peeling and Leaf Extraction Helpers -/

private lemma penultimate_append_of_one_le_length {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (hq : 1 ≤ q.length) :
    (p.append q).penultimate = q.penultimate := by
  rw [Walk.penultimate, Walk.penultimate, Walk.getVert_append, Walk.length_append]
  split_ifs <;> [omega; (congr 1; omega)]

private lemma peel_head_of_isPath {V : Type*} {G : SimpleGraph V} {a b a' : V}
    (P : G.Walk a b) (hP : P.IsPath) (hlen : 1 ≤ P.length) (hsnd : P.snd = a') :
    ∃ Q : G.Walk a' b, Q.IsPath ∧ Q.length + 1 = P.length ∧ a ∉ Q.support ∧
      (2 ≤ P.length → Q.penultimate = P.penultimate) ∧ ∀ z ∈ Q.support, z ∈ P.support := by
  subst a'; have hPnil : ¬P.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hpair :=
    (Walk.cons_isPath_iff (P.adj_snd hPnil) P.tail).mp ((P.cons_tail_eq hPnil).symm ▸ hP)
  refine ⟨P.tail, hpair.1, P.length_tail_add_one hPnil, hpair.2, fun h2 ↦ ?_,
    fun z hz ↦ mem_support_of_mem_tail_support hPnil hz⟩
  have hlen_tail := P.length_tail_add_one hPnil
  rw [Walk.penultimate, Walk.penultimate, show P.tail.length - 1 = P.length - 2 by omega,
    show P.length - 1 = P.length - 2 + 1 by omega]
  have hcon : P.getVert (P.length - 2 + 1) =
      (Walk.cons (P.adj_snd hPnil) P.tail).getVert (P.length - 2 + 1) := by
    rw [P.cons_tail_eq hPnil]
  rw [hcon]; exact (Walk.getVert_cons_succ P.tail (P.adj_snd hPnil)).symm

private lemma peel_ends_of_isPath {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (P : G.Walk a b) (hP : P.IsPath) (hlen : 2 ≤ P.length) (hsnd : P.snd = a')
    (hpen : P.penultimate = b') :
    ∃ W : G.Walk a' b', W.IsPath ∧ W.length + 2 = P.length ∧
      a ∉ W.support ∧ b ∉ W.support ∧ ∀ z ∈ W.support, z ∈ P.support := by
  obtain ⟨P₁, hP₁, hP₁len, ha_not, hP₁pen, hP₁sub⟩ := peel_head_of_isPath P hP (by omega) hsnd
  obtain ⟨Wr, hWr, hWrlen, hb_not, _, hWrsub⟩ := peel_head_of_isPath P₁.reverse hP₁.reverse
    (by rw [Walk.length_reverse]; omega) (by rw [Walk.snd_reverse, hP₁pen hlen, hpen])
  rw [Walk.length_reverse] at hWrlen
  refine ⟨Wr.reverse, hWr.reverse, by rw [Walk.length_reverse]; omega, ?_, ?_, ?_⟩
  · intro hm; rw [Walk.support_reverse, List.mem_reverse] at hm
    exact ha_not (by simpa [Walk.support_reverse] using hWrsub _ hm)
  · intro hm; rw [Walk.support_reverse, List.mem_reverse] at hm; exact hb_not hm
  · intro z hz; rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hP₁sub z (by simpa [Walk.support_reverse] using hWrsub z hz)

private lemma leaf_spec_of_isLeafGrayChain (cs : CoreSetup ℓ G) {c : V} {tc : ℕ}
    (hc : cs.IsLeafGrayChain c tc) :
    ∃ w ∈ cs.subtreeVerts c, w ∈ cs.layerD tc ∧ cs.grayDeg w = 1 ∧ cs.treeChildren w = ∅ ∧
      ∀ x ∈ cs.subtreeVerts c, x ≠ w → cs.grayDeg x = 0 := by
  obtain ⟨_, w, hwL, _, hch, hgw1, hrest⟩ := cs.isLeafGrayChain_iff.mp hc
  exact ⟨w, (cs.isBlackChain_iff.mp hch).1, hwL, hgw1, (cs.isBlackChain_iff.mp hch).2.1, hrest⟩

/-! ### 2. Lemma `\ref{3Mcaseii}`: Core-Neighbor Bound `|ℱ| ≤ 3|M| = O(1)` -/

/-- Any vertex in the core `M` adjacent to a vertex outside `M` has degree at least `2`. -/
theorem two_le_degree_of_mem_core_adj_notMem_core (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {v x : V} (hv : v ∈ cs.core) (hx : x ∉ cs.core) (hadj : G.Adj v x) :
    2 ≤ G.degree v := by
  have hv1 : 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨x, (mem_neighborFinset G v x).mpr hadj⟩
  by_contra hlt2; have hv_deg1 : G.degree v = 1 := by omega
  obtain ⟨c, hcS, hv_ball⟩ := cs.mem_core.mp hv
  by_cases hvc : v = c
  · subst v; exact hx (cs.mem_core.mpr ⟨c, hcS, ballFinset_mono (by omega : 1 ≤ ℓ - 1) c
      (mem_ballFinset_succ_of_adj (self_mem_ballFinset G 0 c) hadj)⟩)
  · obtain ⟨p, hp_len⟩ := mem_ballFinset_iff_exists_walk.mp hv_ball
    have hpnil : ¬p.Nil := fun h ↦ hvc h.eq.symm
    have hx_eq : x = p.penultimate :=
      ((adj_iff_of_degree_eq_one hv_deg1 hadj p.penultimate).mp
        (p.adj_penultimate hpnil).symm).symm
    subst x; exact hx (cs.mem_core.mpr ⟨c, hcS, mem_ballFinset_iff_exists_walk.mpr
      ⟨p.dropLast, by rw [Walk.length_dropLast]; omega⟩⟩)

private lemma mem_setD0_and_neighbors_of_mem_familyF (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    {u : V} (hu : u ∈ cs.familyF) :
    cs.rootOf u ∈ cs.setD0 ∧ G.degree u = 3 ∧
      ∃ m ∈ cs.core, ∃ y : V, G.degree y = 1 ∧ u ≠ m ∧ u ≠ y ∧ m ≠ y ∧
        G.neighborFinset (cs.rootOf u) = {u, m, y} := by
  obtain ⟨_, hfig4, hdeg_r, _, heps_r, _⟩ := cs.mem_familyF.mp hu
  obtain ⟨hu1, hgu0, c₁, c₂, h12, hch_u, _⟩ := cs.isFigFourShape_iff.mp hfig4
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hu_deg3 : G.degree u = 3 := by
    rw [cs.degree_eq_of_mem_setD huD, hch_u, card_pair h12, hgu0]
  have hr_roots := cs.rootOf_mem_roots (by omega) hu1
  have hrD0 : cs.rootOf u ∈ cs.setD0 := by
    rcases cs.mem_roots.mp hr_roots with hrB | hrD0
    · have := (cs.mem_setB.mp hrB).2; rw [degCutoff_apply] at this; omega
    · exact hrD0
  obtain ⟨m, hmM, _, hrm⟩ := cs.exists_blackParent_of_mem_setD0 hrD0
  obtain ⟨y, hry, hy1⟩ : ∃ y : V, G.Adj (cs.rootOf u) y ∧ G.degree y = 1 := by
    by_contra! hall
    have := epsVal_eq_one_of_no_pendant (by omega : 2 ≤ G.degree (cs.rootOf u)) hall; omega
  have hum : u ≠ m := fun h ↦ by subst m; exact (cs.mem_remD.mp (cs.setD_subset_remD huD)).1 hmM
  have huy : u ≠ y := fun h ↦ by subst y; omega
  have hm2 := cs.two_le_degree_of_mem_core_adj_notMem_core hℓ hmM
    (cs.notMem_core_of_mem_roots hr_roots) hrm.symm
  have hmy : m ≠ y := fun h ↦ by subst y; omega
  have hsub : ({u, m, y} : Finset V) ⊆ G.neighborFinset (cs.rootOf u) := fun z hz ↦ by
    rw [mem_insert, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
    · exact (mem_neighborFinset G _ _).mpr (cs.adj_rootOf (by omega) hu1).symm
    · exact (mem_neighborFinset G _ _).mpr hrm
    · exact (mem_neighborFinset G _ _).mpr hry
  have hcard : (G.neighborFinset (cs.rootOf u)).card ≤ ({u, m, y} : Finset V).card := by
    rw [card_neighborFinset_eq_degree, hdeg_r, card_insert_of_notMem (by simp [hum, huy]),
      card_pair hmy]
  exact ⟨hrD0, hu_deg3, m, hmM, y, hy1, hum, huy, hmy,
    (eq_of_subset_of_card_le hsub hcard).symm⟩

/-- Root assignment `u ↦ r(T_u)` is injective on `ℱ`. -/
theorem injOn_rootOf_familyF (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (_hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    (cs.familyF : Set V).InjOn cs.rootOf := by
  intro u₁ hu₁ u₂ hu₂ heq; by_contra hne
  obtain ⟨_, _, m₁, hm₁M, _, _, _, _, _, hnb₁⟩ :=
    cs.mem_setD0_and_neighbors_of_mem_familyF hℓ hu₁
  obtain ⟨_, hu₂_deg3, _⟩ := cs.mem_setD0_and_neighbors_of_mem_familyF hℓ hu₂
  have hu₂1 := (cs.isPositiveTree_iff.mp (cs.mem_familyF.mp hu₂).1).1
  have hu₂_mem : u₂ ∈ G.neighborFinset (cs.rootOf u₁) := by
    rw [heq, mem_neighborFinset]; exact (cs.adj_rootOf (by omega) hu₂1).symm
  rw [hnb₁, mem_insert, mem_insert, mem_singleton] at hu₂_mem; rcases hu₂_mem with rfl | rfl | rfl
  · exact hne rfl
  · exact (cs.mem_remD.mp
      (cs.setD_subset_remD (cs.mem_setD_of_mem_layerD_one (by omega) hu₂1))).1 hm₁M
  · omega

private lemma exists_mem_roots_dist_lt_of_walk_to_core (cs : CoreSetup ℓ G) {v m : V}
    (hv : v ∈ cs.remD) (hm : m ∈ cs.core) {p : G.Walk v m} (hp : p.IsPath) :
    ∃ r ∈ cs.roots, G.Reachable v r ∧ G.dist v r + 1 ≤ p.length := by
  obtain ⟨b, B, _, hB_eq, hbM, hb_first, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support cs.core p ⟨m, p.end_mem_support, hm⟩
  have hBP : B.IsPath := (hB_eq ▸ hp).of_append_left
  have hBnil : ¬B.Nil := fun h ↦ (cs.mem_remD.mp hv).1 (h.eq ▸ hbM)
  let u := B.penultimate; have hub_adj : G.Adj u b := B.adj_penultimate hBnil
  have huM : u ∉ cs.core := hb_first u (B.getVert_mem_support (B.length - 1)) hub_adj.ne
  have huA : u ∉ cs.setA := fun hu_in_A ↦ by
    have hQnil : ¬B.dropLast.Nil := fun h ↦ (cs.mem_remD.mp hv).2.1 (h.eq ▸ hu_in_A)
    have hpen_eq : B.dropLast.penultimate = b :=
      (adj_iff_of_degree_eq_one (cs.mem_setA.mp hu_in_A).2.1 hub_adj _).mp
        (B.dropLast.adj_penultimate hQnil).symm
    have hmem : B.dropLast.penultimate ∈ B.dropLast.support :=
      B.dropLast.getVert_mem_support (B.dropLast.length - 1)
    rw [hpen_eq] at hmem
    exact ((Walk.isPath_concat hub_adj).mp ((B.concat_dropLast hub_adj).symm ▸ hBP)).2 hmem
  have hu_roots : u ∈ cs.roots := by
    by_cases hdeg : degCutoff ℓ ≤ G.degree u
    · exact cs.mem_roots.mpr (Or.inl (cs.mem_setB.mpr ⟨huM, hdeg⟩))
    · exact cs.mem_roots.mpr (Or.inr (cs.mem_setD0.mpr
        ⟨huM, huA, fun hB ↦ hdeg (cs.mem_setB.mp hB).2, b, hbM, hub_adj⟩))
  have hQlen := B.length_dropLast_add_one hBnil
  have hB_le_p : B.length ≤ p.length := by
    have := congrArg Walk.length hB_eq; rw [Walk.length_append] at this; omega
  exact ⟨u, hu_roots, B.dropLast.reachable,
    (Nat.add_le_add_right (G.dist_le B.dropLast) 1).trans (by omega)⟩

private lemma familyF_leaf_step_to_nullTree (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u c w z : V} (hu : u ∈ cs.familyF)
    (hcC : c ∈ cs.treeChildren u) (hc : cs.IsLeafGrayChain c (ℓ - 3))
    (hwL : w ∈ cs.layerD (ℓ - 3)) (hw_sub : w ∈ cs.subtreeVerts c) (hgw : cs.grayDeg w = 1)
    (q : G.Walk c w) (hqlen : q.length = ℓ - 5) (hqsup : q.support.toFinset = cs.subtreeVerts c)
    (hqdeg : ∀ y ∈ q.support, G.degree y = 2) {R : G.Walk w z} (hR : R.IsPath)
    (hRlen : 1 ≤ R.length) (hdisj : q.support.Disjoint R.support.tail) :
    ∃ o ∈ cs.connectedNullTrees u, ∃ b ∈ cs.layerD (ℓ - 2), ∃ R' : G.Walk b z,
      R'.IsPath ∧ R'.length + 1 = R.length ∧ w ∉ R'.support ∧ G.Adj w b ∧
      b ∈ cs.subtreeVerts o ∧
      ∃ q_o : G.Walk o b, q_o.IsPath ∧ q_o.length = ℓ - 3 ∧
        q_o.support.toFinset = cs.subtreeVerts o ∧ ∀ y ∈ q_o.support, G.degree y = 2 := by
  obtain ⟨hu_pos, _, _, _, _, hleaf_iff⟩ := cs.mem_familyF.mp hu
  have hu1 := (cs.isPositiveTree_iff.mp hu_pos).1
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  obtain ⟨w₀, _, _, _, hw₀_ch, hrest_c⟩ := cs.leaf_spec_of_isLeafGrayChain hc
  have hw_eq : w = w₀ := by by_contra hne; have := hrest_c w hw_sub hne; omega
  obtain ⟨o, hoZ, b, hb_o, hwb⟩ :=
    (hleaf_iff w (cs.exists_subtreeVerts_mem_of_mem_child huD hcC hw_sub) (hw_eq ▸ hw₀_ch)).mpr hwL
  have ho_null := (cs.mem_connectedNullTrees.mp hoZ).1
  have ho1 := (cs.isNullTree_iff.mp ho_null).1
  have hou := cs.ne_of_mem_connectedNullTrees hℓ hG hu1 hoZ
  have hRnil : ¬R.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hqnil : ¬q.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hqpen_ne_R : R.snd ≠ q.penultimate := fun heq ↦ by
    have hmem := R.getVert_mem_tail_support hRnil one_ne_zero
    change R.snd ∈ R.support.tail at hmem; rw [heq] at hmem
    exact hdisj (q.getVert_mem_support (q.length - 1)) hmem
  have hqpen_ne_b : q.penultimate ≠ b := fun heq ↦
    Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu1 ho1 hou.symm)
      (cs.exists_subtreeVerts_mem_of_mem_child huD hcC
        (hqsup ▸ List.mem_toFinset.mpr (q.getVert_mem_support (q.length - 1)))) (heq ▸ hb_o)
  have hwb_adj : G.Adj w b := mem_edgeFinset.mp (cs.grayEdges_subset_edgeFinset hwb)
  have hRsnd : R.snd = b := ((adj_iff_of_degree_eq_two (hqdeg w q.end_mem_support)
    (q.adj_penultimate hqnil).symm hwb_adj hqpen_ne_b R.snd).mp
    (R.adj_snd hRnil)).resolve_left hqpen_ne_R
  obtain ⟨R', hR', hR'len, hw_not_R', _, _⟩ := peel_head_of_isPath R hR hRlen hRsnd
  have ho_fig := (cs.isNullTree_iff_isFigOneTree hℓ hG ho1).mp ho_null
  obtain ⟨wb, hwbL, _, hgwb, q_o, hqo, hqo_len, hqo_sup, hqo_deg⟩ :=
    cs.exists_walk_of_isLeafGrayChain (cs.isFigOneTree_iff.mp ho_fig)
  obtain ⟨wb', _, _, _, _, hrest_o⟩ :=
    cs.leaf_spec_of_isLeafGrayChain (cs.isFigOneTree_iff.mp ho_fig)
  have hb_eq' : b = wb' := by
    by_contra hne'; have := hrest_o b hb_o hne'
    have := cs.pos_grayDeg_of_mem_grayEdges hwb (Sym2.mem_mk_right _ _); omega
  have hwb_eq' : wb = wb' := by
    by_contra hne'; have := hrest_o wb (hqo_sup ▸ List.mem_toFinset.mpr q_o.end_mem_support) hne'
    omega
  rcases hwb_eq'.trans hb_eq'.symm with rfl
  have hdo : cs.distToRoots o = 1 := (cs.mem_layerD.mp ho1).2.2.2
  exact ⟨o, hoZ, wb, hwbL, R', hR', hR'len, hw_not_R', hwb_adj, hb_o,
    q_o, hqo, by omega, hqo_sup, hqo_deg⟩

private lemma false_of_walk_familyF_to_core (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u v : V} (hu : u ∈ cs.familyF)
    (hv : v ∈ cs.core) {W : G.Walk u v} (hW : W.IsPath) (hWlen : W.length = 2 * ℓ - 5)
    (hx_not : cs.rootOf u ∉ W.support) : False := by
  obtain ⟨_, hfig4, _⟩ := cs.mem_familyF.mp hu
  obtain ⟨hu1, hgu0, c₁, c₂, _, hch_u, hc₁, hc₂⟩ := cs.isFigFourShape_iff.mp hfig4
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hWnil : ¬W.Nil := fun h ↦ by have := h.length_eq_zero; omega
  have hcC : W.snd ∈ cs.treeChildren u := by
    rcases (cs.adj_iff_of_grayDeg_eq_zero huD (cs.blackParent_eq_some_rootOf (by omega) hu1).1
        hgu0 W.snd).mp (W.adj_snd hWnil) with h | hC
    · exact absurd (h ▸ W.getVert_mem_support 1) hx_not
    · exact hC
  let c := W.snd
  have hc_chain_or : cs.IsLeafGrayChain c (ℓ - 2) ∨ cs.IsLeafGrayChain c (ℓ - 3) := by
    have hmem : c ∈ ({c₁, c₂} : Finset V) := hch_u ▸ hcC
    rw [mem_insert, mem_singleton] at hmem; rcases hmem with rfl | rfl <;> assumption
  obtain ⟨W₁, hW₁, hW₁len, hu_not_W₁, _, _⟩ := peel_head_of_isPath W hW (by omega) rfl
  have hdc : cs.distToRoots c = 2 := by
    rw [cs.distToRoots_of_mem_treeChildren hcC, (cs.mem_layerD.mp hu1).2.2.2]
  have hwalk_case : ∀ {tc : ℕ}, (tc = ℓ - 2 ∨ tc = ℓ - 3) → cs.IsLeafGrayChain c tc → False := by
    intro tc htc hc_chain
    obtain ⟨w, hwL, _, hgw1, q, hq, hqlen, hqsup, hqdeg⟩ :=
      cs.exists_walk_of_isLeafGrayChain hc_chain
    have hu_not_q : u ∉ q.support := fun hm ↦ by
      have := cs.distToRoots_le_of_mem_subtreeVerts (hqsup ▸ List.mem_toFinset.mpr hm)
      have := (cs.mem_layerD.mp hu1).2.2.2; omega
    have hv_not_q : v ∉ q.support := fun hm ↦
      (cs.mem_remD.mp (cs.setD_subset_remD
        (cs.mem_subtreeVerts.mp (hqsup ▸ List.mem_toFinset.mpr hm)).2.1)).1 hv
    obtain ⟨Q, hQ_eq⟩ := deg_two_chain_forced q hq hu_not_q
      (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hcC).2.2).symm
      (fun z hz _ ↦ hqdeg z hz) W₁ hW₁ hu_not_W₁ (fun z hz _ heq ↦ hv_not_q (heq ▸ hz))
    have hQ : Q.IsPath := (hQ_eq ▸ hW₁).of_append_right
    have hQlen : Q.length + (tc - 2) = 2 * ℓ - 6 := by
      have := congrArg Walk.length hQ_eq; rw [Walk.length_append, hqlen, hdc] at this; omega
    have hw_sub_c : w ∈ cs.subtreeVerts c := hqsup ▸ List.mem_toFinset.mpr q.end_mem_support
    have hwD := (cs.mem_subtreeVerts.mp hw_sub_c).2.1
    rcases htc with rfl | rfl
    · obtain ⟨r, hr, hreach, _⟩ :=
        cs.exists_mem_roots_dist_lt_of_walk_to_core (cs.setD_subset_remD hwD) hv hQ
      have := cs.distToRoots_le_of_reachable hr hreach
      have := (cs.mem_layerD.mp hwL).2.2.2; omega
    · obtain ⟨o, _, b, hbL, R', hR', hR'len, _, _, hb_o, _⟩ :=
        cs.familyF_leaf_step_to_nullTree hℓ hG hu hcC hc_chain hwL hw_sub_c hgw1 q (by omega)
          hqsup hqdeg hQ (by omega) ((Walk.isPath_append q Q).mp (hQ_eq ▸ hW₁)).2.2
      obtain ⟨r, hr, hreach, _⟩ := cs.exists_mem_roots_dist_lt_of_walk_to_core
        (cs.setD_subset_remD (cs.mem_subtreeVerts.mp hb_o).2.1) hv hR'
      have := cs.distToRoots_le_of_reachable hr hreach
      have := (cs.mem_layerD.mp hbL).2.2.2; omega
  exact hc_chain_or.elim (hwalk_case (Or.inl rfl)) (hwalk_case (Or.inr rfl))

private lemma false_of_leaf_ell_sub_three (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {u₁ u₂ c₁ w₁ w₂ : V}
    (hu₁ : u₁ ∈ cs.familyF) (hu₂ : u₂ ∈ cs.familyF) (hc₁C : c₁ ∈ cs.treeChildren u₁)
    (hc₁ : cs.IsLeafGrayChain c₁ (ℓ - 3)) (hw₁L : w₁ ∈ cs.layerD (ℓ - 3))
    (hw₁_sub : w₁ ∈ cs.subtreeVerts c₁) (hgw₁ : cs.grayDeg w₁ = 1) (q₁ : G.Walk c₁ w₁)
    (hq₁_len : q₁.length = ℓ - 5) (hq₁_sup : q₁.support.toFinset = cs.subtreeVerts c₁)
    (hq₁_deg : ∀ z ∈ q₁.support, G.degree z = 2) (hw₂_sub : w₂ ∈ cs.subtreeVerts u₂)
    {R : G.Walk w₁ w₂} (hR : R.IsPath) (hRlen1 : 1 ≤ R.length) (hRlen2 : R.length ≤ 3)
    (hdisj : q₁.support.Disjoint R.support.tail) : False := by
  have hu₁1 := (cs.isPositiveTree_iff.mp (cs.mem_familyF.mp hu₁).1).1
  have hu₂_pos := (cs.mem_familyF.mp hu₂).1
  have hu₁D := cs.mem_setD_of_mem_layerD_one (by omega) hu₁1
  obtain ⟨o, hoZ, b, _, R', hR', hR'len, hw₁_not_R', hwb_adj, _, q_o, hqo, hqo_len, hqo_sup,
      hqo_deg⟩ := cs.familyF_leaf_step_to_nullTree hℓ hG hu₁ hc₁C hc₁ hw₁L hw₁_sub hgw₁ q₁ hq₁_len
      hq₁_sup hq₁_deg hR hRlen1 hdisj
  have ho_null := (cs.mem_connectedNullTrees.mp hoZ).1
  have ho1 := (cs.isNullTree_iff.mp ho_null).1
  have hou₁ := cs.ne_of_mem_connectedNullTrees hℓ hG hu₁1 hoZ
  have hou₂ : o ≠ u₂ := fun h ↦ by
    subst o; linarith [(cs.isNullTree_iff.mp ho_null).2, (cs.isPositiveTree_iff.mp hu₂_pos).2]
  have hw₁_not_qo : w₁ ∉ q_o.reverse.support := fun hm ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hm
    exact Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu₁1 ho1 hou₁.symm)
      (cs.exists_subtreeVerts_mem_of_mem_child hu₁D hc₁C hw₁_sub)
      (hqo_sup ▸ List.mem_toFinset.mpr hm)
  have hw₂_not_qo : w₂ ∉ q_o.reverse.support := fun hm ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hm
    exact Finset.disjoint_left.mp
      (cs.subtreeVerts_disjoint_of_layerD_one (cs.isPositiveTree_iff.mp hu₂_pos).1 ho1 hou₂.symm)
      hw₂_sub (hqo_sup ▸ List.mem_toFinset.mpr hm)
  obtain ⟨T, hT⟩ := deg_two_chain_forced q_o.reverse hqo.reverse hw₁_not_qo hwb_adj
    (fun z hz _ ↦ hqo_deg z (by rw [Walk.support_reverse, List.mem_reverse] at hz; exact hz))
    R' hR' hw₁_not_R' (fun z hz _ heq ↦ hw₂_not_qo (heq ▸ hz))
  have hTlen := congrArg Walk.length hT
  rw [Walk.length_append, Walk.length_reverse, hqo_len] at hTlen; omega

private lemma exists_grayEdge_leaf_of_pair (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) {v u u' : V} (hv : v ∈ cs.core)
    (hu : u ∈ cs.familyF) (hu' : u' ∈ cs.familyF) (hne : u ≠ u')
    (huv : G.Adj (cs.rootOf u) v) (hu'v : G.Adj (cs.rootOf u') v) :
    ∃ w ∈ cs.subtreeVerts u ∩ cs.layerD (ℓ - 2),
      ∃ w' ∈ cs.subtreeVerts u' ∩ cs.layerD (ℓ - 2), s(w, w') ∈ cs.grayEdges := by
  have hu1 := (cs.isPositiveTree_iff.mp (cs.mem_familyF.mp hu).1).1
  have hu'1 := (cs.isPositiveTree_iff.mp (cs.mem_familyF.mp hu').1).1
  have huD := cs.mem_setD_of_mem_layerD_one (by omega) hu1
  have hu'D := cs.mem_setD_of_mem_layerD_one (by omega) hu'1
  obtain ⟨_, _, m, _, y, hy1, _, _, _, hnb_x⟩ := cs.mem_setD0_and_neighbors_of_mem_familyF hℓ hu
  obtain ⟨_, _, m', _, y', hy'1, _, _, _, hnb_x'⟩ :=
    cs.mem_setD0_and_neighbors_of_mem_familyF hℓ hu'
  have get_m : ∀ {a m₀ y₀ : V}, a ∈ cs.layerD 1 → G.Adj (cs.rootOf a) v →
      G.neighborFinset (cs.rootOf a) = {a, m₀, y₀} → G.degree y₀ = 1 → v = m₀ :=
    fun {a m₀ y₀} ha1 hav hnb hy01 ↦ by
      have hmem : v ∈ ({a, m₀, y₀} : Finset V) := hnb ▸ (mem_neighborFinset G _ _).mpr hav
      rw [mem_insert, mem_insert, mem_singleton] at hmem; rcases hmem with rfl | rfl | rfl
      · exact absurd hv (cs.mem_remD.mp (cs.setD_subset_remD
          (cs.mem_setD_of_mem_layerD_one (by omega) ha1))).1
      · rfl
      · have := cs.two_le_degree_of_mem_core_adj_notMem_core hℓ hv
          (cs.notMem_core_of_mem_roots (cs.rootOf_mem_roots (by omega) ha1)) hav.symm; omega
  obtain rfl := get_m hu1 huv hnb_x hy1; obtain rfl := get_m hu'1 hu'v hnb_x' hy'1
  have hyx : G.Adj y (cs.rootOf u) := ((mem_neighborFinset G _ _).mp (by rw [hnb_x]; simp)).symm
  have hy'x' : G.Adj y' (cs.rootOf u') :=
    ((mem_neighborFinset G _ _).mp (by rw [hnb_x']; simp)).symm
  have hxx' : cs.rootOf u ≠ cs.rootOf u' := fun h ↦ hne (cs.injOn_rootOf_familyF hℓ hG hu hu' h)
  have hyy' : y ≠ y' := fun h ↦ by
    subst y'; exact hxx' ((adj_iff_of_degree_eq_one hy1 hyx (cs.rootOf u')).mp hy'x').symm
  have hnadj_yy' : ¬G.Adj y y' := fun hadj ↦ by
    have := (adj_iff_of_degree_eq_one hy1 hyx y').mp hadj
    have := (cs.mem_familyF.mp hu).2.2.1; subst y'; omega
  have hsat := (isSaturated_cycleGraph_iff (by omega : 3 ≤ 2 * ℓ)).mp hG
  obtain ⟨P, hP, hPlen⟩ := hsat.2 hyy' hnadj_yy'; have hPnil : ¬P.Nil := fun h ↦ hyy' h.eq
  obtain ⟨P_mid, hP_mid, hP_mid_len, hy_not, hy'_not, _⟩ := peel_ends_of_isPath P hP (by omega)
    ((adj_iff_of_degree_eq_one hy1 hyx P.snd).mp (P.adj_snd hPnil))
    ((adj_iff_of_degree_eq_one hy'1 hy'x' P.penultimate).mp (P.adj_penultimate hPnil).symm)
  have hP_mid_nil : ¬P_mid.Nil := fun h ↦ hxx' h.eq
  have hmid_snd : P_mid.snd = u ∨ P_mid.snd = v := by
    have hmem : P_mid.snd ∈ ({u, v, y} : Finset V) :=
      hnb_x ▸ (mem_neighborFinset G _ _).mpr (P_mid.adj_snd hP_mid_nil)
    rw [mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h <;> [exact Or.inl h; exact Or.inr h;
      exact absurd (h ▸ P_mid.getVert_mem_support 1) hy_not]
  have hmid_pen : P_mid.penultimate = u' ∨ P_mid.penultimate = v := by
    have hmem : P_mid.penultimate ∈ ({u', v, y'} : Finset V) :=
      hnb_x' ▸ (mem_neighborFinset G _ _).mpr (P_mid.adj_penultimate hP_mid_nil).symm
    rw [mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h <;> [exact Or.inl h; exact Or.inr h;
      exact absurd (h ▸ P_mid.getVert_mem_support (P_mid.length - 1)) hy'_not]
  rcases hmid_snd with hsnd_u | hsnd_v
  · rcases hmid_pen with hpen_u' | hpen_v
    · obtain ⟨W, hW, hWlen, hx_not, hx'_not, _⟩ :=
        peel_ends_of_isPath P_mid hP_mid (by omega) hsnd_u hpen_u'
      have hWnil : ¬W.Nil := fun h ↦ hne h.eq
      have hgu0 := (cs.isFigFourShape_iff.mp (cs.mem_familyF.mp hu).2.1).2.1
      have hgu'0 := (cs.isFigFourShape_iff.mp (cs.mem_familyF.mp hu').2.1).2.1
      have hcC : W.snd ∈ cs.treeChildren u := by
        rcases (cs.adj_iff_of_grayDeg_eq_zero huD (cs.blackParent_eq_some_rootOf (by omega) hu1).1
            hgu0 W.snd).mp (W.adj_snd hWnil) with h | hC
        · exact absurd (h ▸ W.getVert_mem_support 1) hx_not
        · exact hC
      have hc'C : W.penultimate ∈ cs.treeChildren u' := by
        rcases (cs.adj_iff_of_grayDeg_eq_zero hu'D
            (cs.blackParent_eq_some_rootOf (by omega) hu'1).1 hgu'0 W.penultimate).mp
            (W.adj_penultimate hWnil).symm with h | hC
        · exact absurd (h ▸ W.getVert_mem_support (W.length - 1)) hx'_not
        · exact hC
      let c := W.snd; let c' := W.penultimate
      have hch_or : ∀ {a : V}, a ∈ cs.familyF → ∀ x ∈ cs.treeChildren a,
          ∃ tc, (tc = ℓ - 2 ∨ tc = ℓ - 3) ∧ cs.IsLeafGrayChain x tc := fun ha x hx ↦ by
        obtain ⟨_, _, d₁, d₂, _, hch, hd₁, hd₂⟩ :=
          cs.isFigFourShape_iff.mp (cs.mem_familyF.mp ha).2.1
        rw [hch, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
        · rcases hd₁ with h | h <;> [exact ⟨ℓ - 2, Or.inl rfl, h⟩; exact ⟨ℓ - 3, Or.inr rfl, h⟩]
        · rcases hd₂ with h | h <;> [exact ⟨ℓ - 2, Or.inl rfl, h⟩; exact ⟨ℓ - 3, Or.inr rfl, h⟩]
      obtain ⟨tc, htc_or, hc_chain⟩ := hch_or hu c hcC
      obtain ⟨tc', htc'_or, hc'_chain⟩ := hch_or hu' c' hc'C
      obtain ⟨w, hwL, _, hgw1, q, hq, hqlen, hqsup, hqdeg⟩ :=
        cs.exists_walk_of_isLeafGrayChain hc_chain
      obtain ⟨w', hw'L, _, hgw'1, q', hq', hq'len, hq'sup, hq'deg⟩ :=
        cs.exists_walk_of_isLeafGrayChain hc'_chain
      have hdc : cs.distToRoots c = 2 := by
        rw [cs.distToRoots_of_mem_treeChildren hcC, (cs.mem_layerD.mp hu1).2.2.2]
      have hdc' : cs.distToRoots c' = 2 := by
        rw [cs.distToRoots_of_mem_treeChildren hc'C, (cs.mem_layerD.mp hu'1).2.2.2]
      have hdisj_uu' := cs.subtreeVerts_disjoint_of_layerD_one hu1 hu'1 hne
      have hc_sub_u := cs.exists_subtreeVerts_mem_of_mem_child huD hcC
      have hc'_sub_u' := cs.exists_subtreeVerts_mem_of_mem_child hu'D hc'C
      obtain ⟨W₁, hW₁, hW₁len, hu_not_W₁, hW₁pen, _⟩ := peel_head_of_isPath W hW (by omega) rfl
      have hu_not_q : u ∉ q.support := fun hm ↦ by
        have := cs.distToRoots_le_of_mem_subtreeVerts (hqsup ▸ List.mem_toFinset.mpr hm)
        have := (cs.mem_layerD.mp hu1).2.2.2; omega
      have hu'_not_q : u' ∉ q.support := fun hm ↦
        Finset.disjoint_left.mp hdisj_uu' (hc_sub_u (hqsup ▸ List.mem_toFinset.mpr hm))
          (cs.self_mem_subtreeVerts hu'D)
      obtain ⟨W₂, hW₂_eq⟩ := deg_two_chain_forced q hq hu_not_q
        (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hcC).2.2).symm
        (fun z hz _ ↦ hqdeg z hz) W₁ hW₁ hu_not_W₁ (fun z hz _ heq ↦ hu'_not_q (heq ▸ hz))
      have hW₂ : W₂.IsPath := (hW₂_eq ▸ hW₁).of_append_right
      have hW₂len : W₂.length + (tc - 2) = 2 * ℓ - 6 := by
        have := congrArg Walk.length hW₂_eq; rw [Walk.length_append, hqlen, hdc] at this; omega
      have hW₂nil : ¬W₂.Nil := fun h ↦ by have := h.length_eq_zero; omega
      have hW₂rev_snd : W₂.reverse.snd = c' := by
        rw [Walk.snd_reverse, ← penultimate_append_of_one_le_length q W₂ (by omega), ← hW₂_eq,
          hW₁pen (by omega)]
      obtain ⟨W₃, hW₃, hW₃len, hu'_not_W₃, _, hW₃sub⟩ :=
        peel_head_of_isPath W₂.reverse hW₂.reverse (by rw [Walk.length_reverse]; omega) hW₂rev_snd
      rw [Walk.length_reverse] at hW₃len
      have hu'_not_q' : u' ∉ q'.support := fun hm ↦ by
        have := cs.distToRoots_le_of_mem_subtreeVerts (hq'sup ▸ List.mem_toFinset.mpr hm)
        have := (cs.mem_layerD.mp hu'1).2.2.2; omega
      have hw_not_q' : w ∉ q'.support := fun hm ↦ Finset.disjoint_left.mp hdisj_uu'
        (hc_sub_u (hqsup ▸ List.mem_toFinset.mpr q.end_mem_support))
        (hc'_sub_u' (hq'sup ▸ List.mem_toFinset.mpr hm))
      obtain ⟨R, hR_eq⟩ := deg_two_chain_forced q' hq' hu'_not_q'
        (cs.adj_of_blackParent_eq_some (cs.mem_treeChildren.mp hc'C).2.2).symm
        (fun z hz _ ↦ hq'deg z hz) W₃ hW₃ hu'_not_W₃ (fun z hz _ heq ↦ hw_not_q' (heq ▸ hz))
      have hR : R.IsPath := (hR_eq ▸ hW₃).of_append_right
      have hRlen : tc + tc' + R.length = 2 * ℓ - 3 := by
        have := congrArg Walk.length hR_eq; rw [Walk.length_append, hq'len, hdc'] at this; omega
      have hw_sub_c : w ∈ cs.subtreeVerts c := hqsup ▸ List.mem_toFinset.mpr q.end_mem_support
      have hw'_sub_c' : w' ∈ cs.subtreeVerts c' := hq'sup ▸ List.mem_toFinset.mpr q'.end_mem_support
      have hw_sub_u := hc_sub_u hw_sub_c; have hw'_sub_u' := hc'_sub_u' hw'_sub_c'
      rcases htc_or with rfl | rfl
      · rcases htc'_or with rfl | rfl
        · have hadj_w : G.Adj w w' := (R.adj_of_length_eq_one (by omega)).symm
          have hnot_blk : s(w, w') ∉ cs.blackEdges := fun hbe ↦ by
            obtain ⟨a, b, hbp, he⟩ := cs.mem_blackEdges.mp hbe
            have hwD := (cs.mem_subtreeVerts.mp hw_sub_u).2.1
            have hw'D := (cs.mem_subtreeVerts.mp hw'_sub_u').2.1
            have := (cs.mem_layerD.mp hwL).2.2.2; have := (cs.mem_layerD.mp hw'L).2.2.2
            rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := cs.distToRoots_of_mem_treeChildren (cs.mem_treeChildren.mpr ⟨hw'D, hwD, hbp⟩)
              omega
            · have := cs.distToRoots_of_mem_treeChildren (cs.mem_treeChildren.mpr ⟨hwD, hw'D, hbp⟩)
              omega
          exact ⟨w, mem_inter.mpr ⟨hw_sub_u, hwL⟩, w', mem_inter.mpr ⟨hw'_sub_u', hw'L⟩,
            cs.mem_grayEdges.mpr ⟨mem_edgeFinset.mpr hadj_w, hnot_blk⟩⟩
        · exact absurd (cs.false_of_leaf_ell_sub_three hℓ hG hu' hu hc'C hc'_chain
            hw'L hw'_sub_c' hgw'1 q' (by omega) hq'sup hq'deg hw_sub_u hR (by omega) (by omega)
            ((Walk.isPath_append q' R).mp (hR_eq ▸ hW₃)).2.2) id
      · have hdisj_qRrev : q.support.Disjoint R.reverse.support.tail := fun z hzq hzR ↦ by
          refine ((Walk.isPath_append q W₂).mp (hW₂_eq ▸ hW₁)).2.2 hzq ?_
          have hRrev_nil : ¬R.reverse.Nil := fun h ↦ by
            have := h.length_eq_zero; rw [Walk.length_reverse] at this; omega
          have hzne_w : z ≠ w := fun heq ↦ by
            have hnodup := hR.reverse.support_nodup
            rw [← R.reverse.cons_tail_eq hRrev_nil, Walk.support_cons, List.nodup_cons,
              R.reverse.support_tail_of_not_nil hRrev_nil] at hnodup
            exact hnodup.1 (heq ▸ hzR)
          have hz_R : z ∈ R.support := by
            have hmem := List.mem_of_mem_tail hzR
            rwa [Walk.support_reverse, List.mem_reverse] at hmem
          have hz_W₂ : z ∈ W₂.support := by
            have hmem := hW₃sub z (by rw [hR_eq, Walk.mem_support_append_iff]; exact Or.inr hz_R)
            rwa [Walk.support_reverse, List.mem_reverse] at hmem
          rw [← W₂.cons_tail_eq hW₂nil, Walk.support_cons, List.mem_cons,
            W₂.support_tail_of_not_nil hW₂nil] at hz_W₂
          exact hz_W₂.resolve_left hzne_w
        exact absurd (cs.false_of_leaf_ell_sub_three hℓ hG hu hu' hcC hc_chain
          hwL hw_sub_c hgw1 q (by omega) hqsup hqdeg hw'_sub_u' hR.reverse
          (by rw [Walk.length_reverse]; omega) (by rw [Walk.length_reverse]; omega)
          hdisj_qRrev) id
    · obtain ⟨W, hW, hWlen, hx_not, _⟩ := peel_ends_of_isPath P_mid hP_mid (by omega) hsnd_u hpen_v
      exact absurd (cs.false_of_walk_familyF_to_core hℓ hG hu hv hW (by omega) hx_not) id
  · rcases hmid_pen with hpen_u' | hpen_v
    · obtain ⟨W, hW, hWlen, _, hx'_not, _⟩ :=
        peel_ends_of_isPath P_mid hP_mid (by omega) hsnd_v hpen_u'
      exact absurd (cs.false_of_walk_familyF_to_core hℓ hG hu' hv hW.reverse
        (by rw [Walk.length_reverse]; omega)
        (fun hm ↦ by rw [Walk.support_reverse, List.mem_reverse] at hm; exact hx'_not hm)) id
    · have h1lt : 1 < P_mid.support.length := by rw [Walk.length_support]; omega
      have hjlt : P_mid.length - 1 < P_mid.support.length := by rw [Walk.length_support]; omega
      have heq1 : P_mid.support[1]'h1lt = P_mid.support[P_mid.length - 1]'hjlt := by
        rw [← P_mid.getVert_eq_support_getElem (by omega),
          ← P_mid.getVert_eq_support_getElem (by omega)]; exact hsnd_v.trans hpen_v.symm
      have := (hP_mid.support_nodup.getElem_inj_iff (hi := h1lt) (hj := hjlt)).mp heq1; omega

/-- Core-neighbor cardinality bound on the exceptional family `ℱ`: `|ℱ| ≤ 3|M|`. -/
theorem card_familyF_le_three_mul_card_core (cs : CoreSetup ℓ G) (hℓ : 14 ≤ ℓ)
    (hG : IsSaturated (cycleGraph (2 * ℓ)) G) :
    cs.familyF.card ≤ 3 * cs.core.card := by
  classical
  have hcover : cs.familyF = cs.core.biUnion fun v ↦
      cs.familyF.filter fun u ↦ G.Adj (cs.rootOf u) v := by
    ext u; simp only [mem_biUnion, mem_filter]
    refine ⟨fun hu ↦ ?_, fun ⟨_, _, hu, _⟩ ↦ hu⟩
    obtain ⟨_, _, m, hmM, _, _, _, _, _, hnb⟩ := cs.mem_setD0_and_neighbors_of_mem_familyF hℓ hu
    exact ⟨m, hmM, hu, (mem_neighborFinset G _ _).mp (by rw [hnb]; simp)⟩
  have hle_sum : cs.familyF.card ≤
      ∑ v ∈ cs.core, (cs.familyF.filter fun u ↦ G.Adj (cs.rootOf u) v).card := by
    conv_lhs => rw [hcover]
    exact card_biUnion_le
  refine hle_sum.trans (le_trans (sum_le_sum fun v hv ↦ ?_)
    (by rw [sum_const, smul_eq_mul, mul_comm]))
  let F_v := cs.familyF.filter fun u ↦ G.Adj (cs.rootOf u) v
  change F_v.card ≤ 3
  by_cases hne : F_v.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀F := (mem_filter.mp hu₀).1; have hu₀v := (mem_filter.mp hu₀).2
    have hsg2 : cs.subtreeGray u₀ = 2 := by
      obtain ⟨hu₀1, hgu₀0, c₁, c₂, h12, hch, hc₁, hc₂⟩ :=
        cs.isFigFourShape_iff.mp (cs.mem_familyF.mp hu₀F).2.1
      have hc_sg : ∀ c ∈ cs.treeChildren u₀, cs.subtreeGray c = 1 := fun c hc ↦ by
        rw [hch, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
        · rcases hc₁ with h | h <;> exact cs.subtreeGray_of_isLeafGrayChain h
        · rcases hc₂ with h | h <;> exact cs.subtreeGray_of_isLeafGrayChain h
      rw [cs.subtreeGray_eq (cs.mem_setD_of_mem_layerD_one (by omega) hu₀1), hgu₀0, zero_add,
        sum_congr rfl hc_sg, sum_const, smul_eq_mul, mul_one, hch, card_pair h12]
    let GPairs : Finset (V × Sym2 V) := (cs.subtreeVerts u₀).biUnion fun w ↦
      (cs.grayEdges.filter fun e ↦ w ∈ e).image fun e ↦ (w, e)
    have hGPairs_card : GPairs.card = 2 := by
      rw [card_biUnion]
      · simp only [← hsg2, subtreeGray_def]; refine sum_congr rfl fun w _ ↦ ?_
        rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), grayDeg_apply]
      · intro w₁ _ w₂ _ hww; change Disjoint _ _; rw [Finset.disjoint_left]; rintro ⟨z, e⟩ h1 h2
        obtain ⟨_, _, he1⟩ := mem_image.mp h1; obtain ⟨_, _, he2⟩ := mem_image.mp h2
        exact hww ((Prod.mk.inj he1).1.trans (Prod.mk.inj he2).1.symm)
    have hex_pair : ∀ u ∈ F_v.erase u₀,
        ∃ w ∈ cs.subtreeVerts u₀, ∃ w' ∈ cs.subtreeVerts u, s(w, w') ∈ cs.grayEdges := by
      intro u hu_er
      obtain ⟨w, hw, w', hw', hww'⟩ := cs.exists_grayEdge_leaf_of_pair hℓ hG hv hu₀F
        (mem_filter.mp (mem_of_mem_erase hu_er)).1 (ne_of_mem_erase hu_er).symm hu₀v
        (mem_filter.mp (mem_of_mem_erase hu_er)).2
      exact ⟨w, (mem_inter.mp hw).1, w', (mem_inter.mp hw').1, hww'⟩
    let pairOf : {u : V // u ∈ F_v.erase u₀} → V × Sym2 V := fun u ↦
      ((hex_pair u.1 u.2).choose,
        s((hex_pair u.1 u.2).choose, (hex_pair u.1 u.2).choose_spec.2.choose))
    have her_le : (F_v.erase u₀).card ≤ GPairs.card := by
      rw [← card_attach (s := F_v.erase u₀)]
      refine card_le_card_of_injOn pairOf (fun ⟨u, hu⟩ _ ↦ ?_)
          (fun ⟨u₁, hu₁⟩ _ ⟨u₂, hu₂⟩ _ heq ↦ ?_)
      · have hsp := (hex_pair u hu).choose_spec
        exact mem_biUnion.mpr ⟨(hex_pair u hu).choose, hsp.1, mem_image.mpr
          ⟨s((hex_pair u hu).choose, hsp.2.choose),
            mem_filter.mpr ⟨hsp.2.choose_spec.2, Sym2.mem_mk_left _ _⟩, rfl⟩⟩
      · obtain ⟨hw_eq, he_eq⟩ := Prod.mk.inj heq
        have hsp₁ := (hex_pair u₁ hu₁).choose_spec; have hsp₂ := (hex_pair u₂ hu₂).choose_spec
        have hu₀1 := (cs.isPositiveTree_iff.mp (cs.mem_familyF.mp hu₀F).1).1
        have hu₁1 := (cs.isPositiveTree_iff.mp
          (cs.mem_familyF.mp (mem_filter.mp (mem_of_mem_erase hu₁)).1).1).1
        have hu₂1 := (cs.isPositiveTree_iff.mp
          (cs.mem_familyF.mp (mem_filter.mp (mem_of_mem_erase hu₂)).1).1).1
        have hw'_eq : hsp₁.2.choose = hsp₂.2.choose := by
          rcases Sym2.eq_iff.mp he_eq with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact absurd (h1 ▸ hsp₂.2.choose_spec.1) (Finset.disjoint_left.mp
              (cs.subtreeVerts_disjoint_of_layerD_one hu₀1 hu₂1 (ne_of_mem_erase hu₂).symm)
              (hw_eq ▸ hsp₁.1))
        ext; by_contra hne_u
        exact Finset.disjoint_left.mp (cs.subtreeVerts_disjoint_of_layerD_one hu₁1 hu₂1 hne_u)
          hsp₁.2.choose_spec.1 (hw'_eq ▸ hsp₂.2.choose_spec.1)
    have := card_erase_add_one hu₀; omega
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

end CoreSetup

/-- Uniform `O(1)` upper bound on `|ℱ|` in every finite `C_{2ℓ}`-saturated graph (`14 ≤ ℓ`). -/
theorem exists_card_familyF_le {ℓ : ℕ} (hℓ : 14 ≤ ℓ) :
    ∃ C : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsSaturated (cycleGraph (2 * ℓ)) G → ∀ cs : CoreSetup ℓ G, cs.familyF.card ≤ C := by
  obtain ⟨C, hC⟩ := exists_card_core_le hℓ
  exact ⟨3 * C, fun {V} _ _ G _ hG cs ↦
    (cs.card_familyF_le_three_mul_card_core hℓ hG).trans (Nat.mul_le_mul_left 3 (hC G hG cs))⟩

end Papers.arxiv_2506_09767
