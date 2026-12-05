module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.SupportCompression
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Generic Best-Deviation Dynamic Programming (`prop:generic best deviation`)

This module formalizes Lemma `prop:generic best deviation` from `app_upper_bound.tex`, which
simultaneously drives the linear-programming best-deviation characterizations for EFCE, EFCCE,
and NFCCE (`LPSystems.lean`) as well as the behavioral best-response constraints for Nash
equilibria (`NashUpperBound.lean`).
-/

public section

namespace Papers.arxiv_2507_11509

open Finset BigOperators

/-- Transitivity with an optional starting information set `I₀ ⪯ J ⪯ K → I₀ ⪯ K`. -/
theorem EFG.optInfoSetLe_trans {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    {I₀ : Option (G.InfoSet i)} {J K : G.InfoSet i}
    (h1 : G.optInfoSetLe i I₀ J) (h2 : G.infoSetLe i J K) :
    G.optInfoSetLe i I₀ K := by
  cases I₀ with
  | none => trivial
  | some I => exact G.infoSetLe_trans hG h1 h2

/-- Every information set of a valid game has strictly positive arity. -/
theorem EFG.arity_pos_of_infoSet {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    (I : G.InfoSet i) : 0 < G.arity i.1 I.1 := by
  obtain ⟨u, edges, hu⟩ := (G.mem_infoSetsList_iff i.1 I.1).mp I.2
  rw [G.arity_eq_of_decision hG (v := u) hu]
  have hv := hG.2.1 u
  rw [hu] at hv
  exact List.length_pos_of_ne_nil hv.2

/-- Length of `G.rootPath v` is bounded by `v`. -/
theorem EFG.rootPath_length_le (G : EFG) (v : ℕ) : (G.rootPath v).length ≤ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    cases hpar : G.parent? v with
    | none => simp [G.rootPath_eq_nil_of_parent_none hpar]
    | some p =>
      rcases p with ⟨u, a⟩
      have huv := G.parent?_lt hpar
      rw [G.rootPath_eq_of_parent hpar, List.length_append, List.length_singleton]
      have := ih u huv
      omega

/-- Every player history of a valid node has length strictly less than `G.nodes.length`. -/
theorem EFG.playerHistory_length_lt (G : EFG) (p : ℕ) (v : Fin G.nodes.length) :
    (G.playerHistory p v.1).length < G.nodes.length := by
  have h1 : (G.playerHistory p v.1).length ≤ (G.rootPath v.1).length := List.length_filterMap_le ..
  have h2 := G.rootPath_length_le v.1
  omega

/-- The set `H` of player-`i` histories strictly below `I₀` (for `I₀ = some I`, histories of nodes
containing some `(I, a)`; for `I₀ = none`, all player-`i` histories of nodes in `G`). -/
noncomputable def EFG.optHistSet (G : EFG) {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i)) : Finset (List (ℕ × ℕ)) := by
  classical
  exact match I₀ with
    | some I =>
      (univ.image fun v : Fin G.nodes.length => G.playerHistory i.1 v.1).filter
        fun h => ∃ a : ℕ, G.infoSetHistory I ++ [(I.1, a)] <+: h
    | none =>
      univ.image fun v : Fin G.nodes.length => G.playerHistory i.1 v.1

theorem EFG.mem_optHistSet_some_iff {G : EFG} {i : Fin G.numPlayers}
    {I : G.InfoSet i} {h : List (ℕ × ℕ)} :
    h ∈ G.optHistSet (some I) ↔
      (∃ v : Fin G.nodes.length, G.playerHistory i.1 v.1 = h) ∧
        ∃ a : ℕ, G.infoSetHistory I ++ [(I.1, a)] <+: h := by
  classical
  simp [EFG.optHistSet]

theorem EFG.mem_optHistSet_none_iff {G : EFG} {i : Fin G.numPlayers}
    {h : List (ℕ × ℕ)} :
    h ∈ G.optHistSet (i := i) none ↔
      ∃ v : Fin G.nodes.length, G.playerHistory i.1 v.1 = h := by
  classical
  simp [EFG.optHistSet]

theorem EFG.mem_optHistSet_exists_node {G : EFG} {i : Fin G.numPlayers}
    {I₀ : Option (G.InfoSet i)} {h : List (ℕ × ℕ)} (hh : h ∈ G.optHistSet I₀) :
    ∃ v : Fin G.nodes.length, G.playerHistory i.1 v.1 = h := by
  classical
  cases I₀ with
  | none =>
    simp only [EFG.optHistSet, mem_image, mem_univ, true_and] at hh
    exact hh
  | some I =>
    simp only [EFG.optHistSet, mem_filter, mem_image, mem_univ, true_and] at hh
    exact hh.1

theorem EFG.optInfoSetLe_of_infoSetHistory_mem_optHistSet {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I₀ : Option (G.InfoSet i)} {h : List (ℕ × ℕ)}
    (hh : h ∈ G.optHistSet I₀) {J : G.InfoSet i} (hJ : G.infoSetHistory J = h) :
    G.optInfoSetLe i I₀ J := by
  classical
  cases I₀ with
  | none => trivial
  | some I =>
    simp only [EFG.optHistSet, mem_filter] at hh
    obtain ⟨a, ha⟩ := hh.2
    have hmem : (I.1, a) ∈ G.infoSetHistory J := by
      rw [hJ]
      exact ha.subset (by simp)
    exact (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mpr (Or.inr ⟨a, hmem⟩)

theorem EFG.infoSetHistory_append_mem_optHistSet {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I₀ : Option (G.InfoSet i)} {I' : G.InfoSet i}
    (hle : G.optInfoSetLe i I₀ I') (a' : G.Actions i I') :
    G.infoSetHistory I' ++ [(I'.1, a'.1)] ∈ G.optHistSet I₀ := by
  classical
  obtain ⟨u, edges, hu⟩ := (G.mem_infoSetsList_iff i.1 I'.1).mp I'.2
  have har : G.arity i.1 I'.1 = edges.length := G.arity_eq_of_decision hG (v := u) hu
  have ha_ch : a'.1 < G.nodes[u].children.length := by
    have : G.nodes[u].children = edges := by
      simp [hu, NodeSpec.children_decision]
    rw [this, ← har]; exact a'.2
  set c := G.nodes[u].children[a'.1]
  have hc_lt : c < G.nodes.length := (hG.1.2.1 u c (List.getElem_mem ha_ch)).2
  have hu_dec : G.isDecisionOf u.1 i.1 I'.1 = true := by
    have hu' : G.nodes[u.1] = .decision i.1 I'.1 edges := hu
    simp [EFG.isDecisionOf_eq, hu']
  have hph_c : G.playerHistory i.1 c = G.infoSetHistory I' ++ [(I'.1, a'.1)] := by
    rw [G.playerHistory_child hG.1 ha_ch i.1, ← G.infoSetHistory_eq_of_isDecisionOf hG hu_dec]
    simp [hu]
  cases I₀ with
  | none =>
    simp only [EFG.optHistSet, mem_image, mem_univ, true_and]
    exact ⟨⟨c, hc_lt⟩, hph_c⟩
  | some I =>
    simp only [EFG.optHistSet, mem_filter, mem_image, mem_univ, true_and]
    refine ⟨⟨⟨c, hc_lt⟩, hph_c⟩, ?_⟩
    rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp hle with rfl | ⟨a, ha⟩
    · exact ⟨a'.1, List.prefix_rfl⟩
    · obtain ⟨w, hw⟩ := G.exists_node_in_infoSet I'
      rw [G.infoSetHistory_eq_of_isDecisionOf hG hw] at ha ⊢
      exact ⟨a, (G.infoSetHistory_prefix_of_mem_playerHistory hG ha).trans
        (List.prefix_append _ _)⟩

/-- For any node `v`, there exists a subgame partial strategy `β ∈ Σ_i^{I₀ ⪯}` consistent with
`h_i(v)`. -/
theorem EFG.exists_optSubgameDev_matchesPartial {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} (I₀ : Option (G.InfoSet i)) (v : Fin G.nodes.length) :
    ∃ β : G.PartialStrategy i,
      G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.playerHistory i.1 v.1) := by
  classical
  let pickAct : ∀ J : G.InfoSet i, G.Actions i J := fun J =>
    match (G.playerHistory i.1 v.1).find? (fun p => decide (p.1 = J.1)) with
    | some p =>
      if hp : p.2 < G.arity i.1 J.1 then ⟨p.2, hp⟩
      else ⟨0, G.arity_pos_of_infoSet hG J⟩
    | none => ⟨0, G.arity_pos_of_infoSet hG J⟩
  let β : G.PartialStrategy i := fun J =>
    if G.optInfoSetLe i I₀ J then some (pickAct J) else none
  refine ⟨β, fun J => by simp only [β]; split_ifs with h <;> simp [h], ?_⟩
  rintro ⟨J, b⟩ hmem hJ a ha
  simp only [β] at ha
  split_ifs at ha with hle
  cases ha
  have hnodup := G.playerHistory_nodup_infoSets hG i v.1
  have hblt : b < G.arity i.1 J := G.action_lt_arity_of_mem_playerHistory hG hmem
  cases hf : (G.playerHistory i.1 v.1).find? (fun p => decide (p.1 = J)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (J, b) hmem
    simp at this
  | some p =>
    have hp_mem : p ∈ G.playerHistory i.1 v.1 := List.mem_of_find?_eq_some hf
    have hp_fst : p.1 = J := by
      have := List.find?_some (p := fun p : ℕ × ℕ => decide (p.1 = J)) hf
      simpa using this
    have hp_eq : p = (J, b) := by
      rcases p with ⟨J', b'⟩
      dsimp only at hp_fst
      subst hp_fst
      have huniq : ∀ (l : List (ℕ × ℕ)) (x y₁ y₂ : ℕ),
          (l.map Prod.fst).Nodup → (x, y₁) ∈ l → (x, y₂) ∈ l → y₁ = y₂ := by
        intro l x y₁ y₂ hnd h1 h2
        induction l with
        | nil => cases h1
        | cons hd tl ih =>
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp h1 with rfl | h1' <;>
            rcases List.mem_cons.mp h2 with heq | h2'
          · exact (Prod.mk.inj heq).2.symm
          · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(x, y₂), h2', rfl⟩)
          · cases heq; exfalso; exact hnd.1 (List.mem_map.mpr ⟨(x, y₁), h1', rfl⟩)
          · exact ih hnd.2 h1' h2'
      exact Prod.ext rfl (huniq _ J' b' b hnodup hp_mem hmem)
    dsimp only [pickAct]
    rw [hf, hp_eq]
    simp [hblt]

/-- Leaf-partition identity (`eq:proof-split g beta`): leaves with `h ⪯ h_i(v)` partition into
those with `h_i(v) = h` and those descending from each next information set `J` with `h_i(J) = h`.
-/
theorem EFG.sum_leaves_prefix_eq {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    (h : List (ℕ × ℕ)) (F : Fin G.nodes.length → ℝ) :
    (∑ v ∈ G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1), F v) =
      (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), F v) +
      ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 J.1 v.1 = true), F v := by
  classical
  let L_pre := G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1)
  let L_eq := G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h)
  let L_strict := G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1 ∧
    G.playerHistory i.1 v.1 ≠ h)
  let nextIS := univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h)
  have hpart1 : L_pre = L_eq ∪ L_strict := by
    ext v
    simp only [L_pre, L_eq, L_strict, mem_filter, mem_union]
    constructor
    · rintro ⟨hv, hpre⟩
      by_cases heq : G.playerHistory i.1 v.1 = h
      · exact Or.inl ⟨hv, heq⟩
      · exact Or.inr ⟨hv, hpre, heq⟩
    · rintro (⟨hv, heq⟩ | ⟨hv, hpre, _⟩)
      · exact ⟨hv, heq ▸ List.prefix_rfl⟩
      · exact ⟨hv, hpre⟩
  have hdisj1 : Disjoint L_eq L_strict := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [L_eq, L_strict, mem_filter] at hv1 hv2
    exact hv2.2.2 hv1.2
  rw [show ∑ v ∈ L_pre, F v = (∑ v ∈ L_eq, F v) + ∑ v ∈ L_strict, F v by
    rw [hpart1, Finset.sum_union hdisj1]]
  congr 1
  have hbiUnion : L_strict = nextIS.biUnion (fun J =>
      G.leaves.filter (fun v => G.descendantOfInfoSet i.1 J.1 v.1 = true)) := by
    ext v
    simp only [L_strict, nextIS, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨hv, ⟨t, ht⟩, hne⟩
      cases ht_eq : t with
      | nil =>
        rw [ht_eq, List.append_nil] at ht
        exact absurd ht.symm hne
      | cons hd tl =>
        rcases hd with ⟨J, b⟩
        rw [ht_eq] at ht
        have hmem_Jb : (J, b) ∈ G.playerHistory i.1 v.1 := by
          rw [← ht]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have hJ_mem : J ∈ G.infoSetsList i.1 := G.mem_infoSetsList_of_mem_playerHistory hmem_Jb
        let J' : G.InfoSet i := ⟨J, hJ_mem⟩
        have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
        have hdesc : G.descendantOfInfoSet i.1 J'.1 v.1 = true :=
          (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mpr ⟨b, hmem_Jb⟩
        have hpref := G.infoSetHistory_prefix_of_mem_playerHistory hG (I := J') hmem_Jb
        obtain ⟨r, hr⟩ := hpref
        have hJ_hist : G.infoSetHistory J' = h := by
          have hnodup := G.playerHistory_nodup_infoSets hG i v.1
          have hlen_eq : (G.infoSetHistory J').length = h.length := by
            by_contra hne_len
            rcases lt_or_gt_of_ne hne_len with hlt | hgt
            · have h1 : J ∈ (h.map Prod.fst) := by
                have htake := congrArg (List.take h.length) (hr.trans ht.symm)
                have hmem_l : (J, b) ∈ ((G.infoSetHistory J' ++ [(J, b)]) ++ r).take h.length := by
                  rw [List.take_append, List.take_of_length_le (by simp; omega)]
                  simp
                rw [htake, List.take_left' rfl] at hmem_l
                exact List.mem_map.mpr ⟨(J, b), hmem_l, rfl⟩
              rw [← ht, List.map_append, List.map_cons, List.nodup_append] at hnodup
              exact hnodup.2.2 J h1 J (List.mem_cons_self ..) rfl
            · have h1 : J ∈ (G.infoSetHistory J').map Prod.fst := by
                have htake := congrArg (List.take (G.infoSetHistory J').length) (ht.trans hr.symm)
                have hmem_l : (J, b) ∈ (h ++ (J, b) :: tl).take (G.infoSetHistory J').length := by
                  have hsub : h ++ [(J, b)] <+: h ++ (J, b) :: tl :=
                    ⟨tl, by simp [List.append_assoc]⟩
                  obtain ⟨s, hs⟩ := hsub
                  rw [← hs, List.take_append, List.take_of_length_le (by simp; omega)]
                  simp
                rw [htake, show (G.infoSetHistory J' ++ [(J, b)]) ++ r =
                  G.infoSetHistory J' ++ ([(J, b)] ++ r) by simp [List.append_assoc],
                  List.take_left' rfl] at hmem_l
                exact List.mem_map.mpr ⟨(J, b), hmem_l, rfl⟩
              rw [← hr, List.map_append, List.map_append, List.map_singleton,
                List.nodup_append, List.nodup_append] at hnodup
              exact hnodup.1.2.2 J h1 J (List.mem_singleton_self J) rfl
          have htake := congrArg (List.take h.length) (hr.trans ht.symm)
          rw [show (G.infoSetHistory J' ++ [(J, b)]) ++ r =
            G.infoSetHistory J' ++ ([(J, b)] ++ r) by simp [List.append_assoc],
            List.take_left' hlen_eq, List.take_left' rfl] at htake
          exact htake
        exact ⟨J', hJ_hist, hv, hdesc⟩
    · rintro ⟨J, hJ_hist, hv, hdesc⟩
      have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
      obtain ⟨b, hb⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
      have hpref := G.infoSetHistory_prefix_of_mem_playerHistory hG hb
      rw [hJ_hist] at hpref
      refine ⟨hv, (List.prefix_append _ _).trans hpref, ?_⟩
      intro heq
      have hlen := hpref.length_le
      rw [heq, List.length_append, List.length_singleton] at hlen
      omega
  have hpw : (nextIS : Set (G.InfoSet i)).PairwiseDisjoint (fun J =>
      G.leaves.filter (fun v => G.descendantOfInfoSet i.1 J.1 v.1 = true)) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    simp only [nextIS, mem_coe, mem_filter, mem_univ, true_and] at hJ₁ hJ₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_filter] at hv1 hv2
    have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp hv1.1).2
    obtain ⟨b₁, hb₁⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hv1.2
    obtain ⟨b₂, hb₂⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hv2.2
    obtain ⟨t₁, ht₁⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG hb₁
    obtain ⟨t₂, ht₂⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG hb₂
    rw [hJ₁] at ht₁; rw [hJ₂] at ht₂
    have heq : (J₁.1, b₁) :: t₁ = (J₂.1, b₂) :: t₂ := by
      have h12 := ht₁.trans ht₂.symm
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h12
      exact List.append_cancel_left h12
    exact hne (Subtype.ext (Prod.mk.inj (List.cons.inj heq).1).1)
  rw [hbiUnion, Finset.sum_biUnion hpw]

/-- Canonical optimal best-deviation value `θ*(V_h)` for a player-`i` history `h` under payoff
function `g` (`prop:generic best deviation`). -/
noncomputable def EFG.bestDevValH {G : EFG} {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i)) (g : G.PartialStrategy i → Fin G.nodes.length → ℝ)
    (h : List (ℕ × ℕ)) : ℝ := by
  classical
  let S := (univ : Finset (G.PartialStrategy i)).filter
    fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h
  exact if hS : S.Nonempty then
    S.sup' hS fun β =>
      ∑ v ∈ G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1), g β v
  else 0

/-- Canonical optimal best-deviation value `θ*(V_{I'})` for an information set `I' ⪰ I₀` under
payoff function `g` (`prop:generic best deviation`). -/
noncomputable def EFG.bestDevValI {G : EFG} {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i)) (g : G.PartialStrategy i → Fin G.nodes.length → ℝ)
    (I' : G.InfoSet i) : ℝ := by
  classical
  let S := (univ : Finset (G.PartialStrategy i)).filter
    fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')
  exact if hS : S.Nonempty then
    S.sup' hS fun β =>
      ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v
  else 0

theorem EFG.bestDevValH_eq_sup' {G : EFG} {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i)) (g : G.PartialStrategy i → Fin G.nodes.length → ℝ)
    (h : List (ℕ × ℕ))
    [DecidablePred fun β : G.PartialStrategy i => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h]
    [DecidablePred fun v : Fin G.nodes.length => h <+: G.playerHistory i.1 v.1]
    (hS : ((univ : Finset (G.PartialStrategy i)).filter
      fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h).Nonempty) :
    G.bestDevValH I₀ g h =
      ((univ : Finset (G.PartialStrategy i)).filter
        fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h).sup' hS
        fun β => ∑ v ∈ G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1), g β v := by
  simp only [EFG.bestDevValH]
  split_ifs with hne
  · congr 1
    · ext β; simp
    · funext β
      congr 1; ext v; simp
  · exact absurd (by convert hS) hne

theorem EFG.bestDevValI_eq_sup' {G : EFG} {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i)) (g : G.PartialStrategy i → Fin G.nodes.length → ℝ)
    (I' : G.InfoSet i)
    [DecidablePred fun β : G.PartialStrategy i =>
      G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')]
    (hS : ((univ : Finset (G.PartialStrategy i)).filter
      fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')).Nonempty) :
    G.bestDevValI I₀ g I' =
      ((univ : Finset (G.PartialStrategy i)).filter
        fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')).sup' hS
        fun β =>
          ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v := by
  simp only [EFG.bestDevValI]
  split_ifs with hne
  · congr 1
    ext β; simp
  · exact absurd (by convert hS) hne

/-- **Generic best-deviation dynamic programming** (`prop:generic best deviation`):
1. The canonical maximum values `θ*_h = bestDevValH I₀ g` and `θ*_I = bestDevValI I₀ g` satisfy
   the linear DP equations (`eq:generic-bestpayoff-h`) and relaxation inequalities
   (`eq:generic-bestpayoff-I`).
2. Any solution `(θ_h, θ_I)` of those linear constraints dominates `(θ*_h, θ*_I)` componentwise. -/
theorem prop_generic_best_deviation {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i))
    (f : Fin G.nodes.length → ℝ)
    (g : G.PartialStrategy i → Fin G.nodes.length → ℝ)
    (hg_supp : ∀ (I' : G.InfoSet i) (a' : G.Actions i I') (β : G.PartialStrategy i)
      (v : Fin G.nodes.length), G.optInfoSetLe i I₀ I' → G.IsOptSubgameDev I₀ β →
      v ∈ G.leaves → G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)]) →
      G.descendantOfInfoSet i.1 I'.1 v.1 = true → g β v ≠ 0 →
      G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1)
    (hg_local : ∀ (β β' : G.PartialStrategy i) (v : Fin G.nodes.length),
      G.IsOptSubgameDev I₀ β → G.IsOptSubgameDev I₀ β' → v ∈ G.leaves →
      (G.matchesPartial β (G.playerHistory i.1 v.1) ↔
        G.matchesPartial β' (G.playerHistory i.1 v.1)) → g β v = g β' v)
    (hfg_eq : ∀ h ∈ G.optHistSet I₀, ∀ (β : G.PartialStrategy i),
      G.IsOptSubgameDev I₀ β → G.matchesPartial β h →
      (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) =
        ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), g β v) :
    ((∀ h ∈ G.optHistSet I₀,
        G.bestDevValH I₀ g h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
            G.bestDevValI I₀ g J) ∧
      (∀ (I' : G.InfoSet i), G.optInfoSetLe i I₀ I' → ∀ a' : G.Actions i I',
        G.bestDevValI I₀ g I' ≥ G.bestDevValH I₀ g (G.infoSetHistory I' ++ [(I'.1, a'.1)]))) ∧
    (∀ (θ_h : List (ℕ × ℕ) → ℝ) (θ_I : G.InfoSet i → ℝ),
      (∀ h ∈ G.optHistSet I₀,
        θ_h h =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) +
          ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ_I J) →
      (∀ (I' : G.InfoSet i), G.optInfoSetLe i I₀ I' → ∀ a' : G.Actions i I',
        θ_I I' ≥ θ_h (G.infoSetHistory I' ++ [(I'.1, a'.1)])) →
      (∀ h ∈ G.optHistSet I₀, θ_h h ≥ G.bestDevValH I₀ g h) ∧
      (∀ (I' : G.InfoSet i), G.optInfoSetLe i I₀ I' → θ_I I' ≥ G.bestDevValI I₀ g I')) := by
  classical
  have hS_ne_h : ∀ h ∈ G.optHistSet I₀,
      ((univ : Finset (G.PartialStrategy i)).filter
        fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h).Nonempty := by
    intro h hh
    obtain ⟨v, rfl⟩ := G.mem_optHistSet_exists_node hh
    obtain ⟨β, hβ1, hβ2⟩ := G.exists_optSubgameDev_matchesPartial hG I₀ v
    exact ⟨β, mem_filter.mpr ⟨mem_univ _, hβ1, hβ2⟩⟩
  have hS_ne_I : ∀ I' : G.InfoSet i,
      ((univ : Finset (G.PartialStrategy i)).filter
        fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')).Nonempty := by
    intro I'
    obtain ⟨u, hu⟩ := G.exists_node_in_infoSet I'
    obtain ⟨β, hβ1, hβ2⟩ := G.exists_optSubgameDev_matchesPartial hG I₀ u
    rw [← G.infoSetHistory_eq_of_isDecisionOf hG hu] at hβ2
    exact ⟨β, mem_filter.mpr ⟨mem_univ _, hβ1, hβ2⟩⟩
  have hvalH_eq : ∀ h (hh : h ∈ G.optHistSet I₀),
      G.bestDevValH I₀ g h =
        ((univ : Finset (G.PartialStrategy i)).filter
          fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h).sup' (hS_ne_h h hh)
          (fun β => ∑ v ∈ G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1), g β v) := by
    intro h hh
    simp only [EFG.bestDevValH, hS_ne_h h hh, ↓reduceDIte]
  have hvalI_eq : ∀ I' : G.InfoSet i,
      G.bestDevValI I₀ g I' =
        ((univ : Finset (G.PartialStrategy i)).filter
          fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')).sup'
          (hS_ne_I I') (fun β =>
            ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v) :=
    fun I' => by simp only [EFG.bestDevValI, hS_ne_I I', ↓reduceDIte]
  -- Part 1a: exact DP equation at every h ∈ H
  have hDP_h : ∀ h ∈ G.optHistSet I₀,
      G.bestDevValH I₀ g h =
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) +
        ∑ J ∈ univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h),
          G.bestDevValI I₀ g J := by
    intro h hh
    let nextIS := univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h)
    have hle_rhs : G.bestDevValH I₀ g h ≤
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) +
        ∑ J ∈ nextIS, G.bestDevValI I₀ g J := by
      rw [hvalH_eq h hh]
      apply Finset.sup'_le
      intro β hβ_mem
      obtain ⟨hβ_dev, hβ_h⟩ := (mem_filter.mp hβ_mem).2
      rw [G.sum_leaves_prefix_eq hG h (g β), ← hfg_eq h hh β hβ_dev hβ_h]
      gcongr with J hJ
      have hJh : G.infoSetHistory J = h := (mem_filter.mp hJ).2
      rw [hvalI_eq J]
      have hmemJ : β ∈ (univ : Finset (G.PartialStrategy i)).filter
          (fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory J)) :=
        mem_filter.mpr ⟨mem_univ β, hβ_dev, hJh.symm ▸ hβ_h⟩
      exact Finset.le_sup' (f := fun β =>
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 J.1 v.1 = true), g β v) hmemJ
    have hge_rhs :
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) +
        ∑ J ∈ nextIS, G.bestDevValI I₀ g J ≤ G.bestDevValH I₀ g h := by
      obtain ⟨β₀, hβ₀_mem⟩ := hS_ne_h h hh
      obtain ⟨hβ₀_dev, hβ₀_h⟩ := (mem_filter.mp hβ₀_mem).2
      have hex_max : ∀ J : G.InfoSet i, ∃ β_J : G.PartialStrategy i,
          G.IsOptSubgameDev I₀ β_J ∧ G.matchesPartial β_J (G.infoSetHistory J) ∧
          G.bestDevValI I₀ g J =
            ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 J.1 v.1 = true),
              g β_J v := by
        intro J
        obtain ⟨β_J, hmem, heq⟩ := Finset.exists_mem_eq_sup' (hS_ne_I J)
          (fun β => ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 J.1 v.1 = true),
            g β v)
        obtain ⟨h1, h2⟩ := (mem_filter.mp hmem).2
        exact ⟨β_J, h1, h2, by rw [hvalI_eq J, heq]⟩
      choose β_of hβ_of_dev hβ_of_h hβ_of_val using hex_max
      let β_max : G.PartialStrategy i := fun K =>
        if hex : ∃ J ∈ nextIS, G.infoSetLe i J K then
          β_of (Classical.choose hex) K
        else β₀ K
      have hβ_max_dev : G.IsOptSubgameDev I₀ β_max := by
        intro K
        simp only [β_max]
        split_ifs with hex
        · exact hβ_of_dev (Classical.choose hex) K
        · exact hβ₀_dev K
      have hβ_max_h : G.matchesPartial β_max h := by
        rintro ⟨K, b⟩ hmem hK a ha
        simp only [β_max] at ha
        have hnot_ex : ¬ ∃ J ∈ nextIS, G.infoSetLe i J ⟨K, hK⟩ := by
          rintro ⟨J, hJ, hle⟩
          have hJh : G.infoSetHistory J = h := (mem_filter.mp hJ).2
          have hlen1 := (G.infoSetHistory_prefix_of_infoSetLe hG hle).length_le
          obtain ⟨u, hu⟩ := G.exists_node_in_infoSet J
          have hmem_u : (K, b) ∈ G.playerHistory i.1 u.1 := by
            rwa [← G.infoSetHistory_eq_of_isDecisionOf hG hu, hJh]
          have hlen2 := (G.infoSetHistory_prefix_of_mem_playerHistory hG (I := ⟨K, hK⟩)
            hmem_u).length_le
          rw [← G.infoSetHistory_eq_of_isDecisionOf hG hu, hJh] at hlen2
          rw [hJh] at hlen1
          simp at hlen2; omega
        simp only [hnot_ex, ↓reduceDIte] at ha
        exact hβ₀_h (K, b) hmem hK a ha
      have hβ_max_J : ∀ J ∈ nextIS, ∀ v ∈ G.leaves,
          G.descendantOfInfoSet i.1 J.1 v.1 = true → g β_max v = g (β_of J) v := by
        intro J hJ v hv hdesc
        have hJh : G.infoSetHistory J = h := (mem_filter.mp hJ).2
        have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
        apply hg_local β_max (β_of J) v hβ_max_dev (hβ_of_dev J) hv
        obtain ⟨bJ, hbJ⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
        obtain ⟨t, ht0⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG hbJ
        have ht : h ++ (J.1, bJ) :: t = G.playerHistory i.1 v.1 := by
          rw [← hJh]; simpa [List.append_assoc] using ht0
        have hpost_eq : ∀ p ∈ (J.1, bJ) :: t, ∀ (hK : p.1 ∈ G.infoSetsList i.1),
            β_max ⟨p.1, hK⟩ = β_of J ⟨p.1, hK⟩ := by
          rintro ⟨K, c⟩ hp hK
          have hle_JK : G.infoSetLe i J ⟨K, hK⟩ := by
            rcases List.mem_cons.mp hp with heq | hpt
            · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact G.infoSetLe_refl J
            · have hpv : (K, c) ∈ G.playerHistory i.1 v.1 := by
                rw [← ht]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpt)
              obtain ⟨t', ht'⟩ :=
                G.infoSetHistory_prefix_of_mem_playerHistory hG (I := ⟨K, hK⟩) hpv
              have hlen_lt : (G.infoSetHistory J).length <
                  (G.infoSetHistory (⟨K, hK⟩ : G.InfoSet i)).length := by
                have hnodup := G.playerHistory_nodup_infoSets hG i v.1
                by_contra hge
                push Not at hge
                have hmem_K : (K, c) ∈ G.infoSetHistory J ++ [(J.1, bJ)] := by
                  have htake := congrArg (List.take ((G.infoSetHistory J).length + 1))
                    (ht'.trans ht0.symm)
                  have hml : (K, c) ∈ ((G.infoSetHistory (⟨K, hK⟩ : G.InfoSet i) ++ [(K, c)]) ++
                      t').take ((G.infoSetHistory J).length + 1) := by
                    rw [List.take_append, List.take_of_length_le (by simp; omega)]
                    simp
                  rw [htake, List.take_left' (by simp)] at hml
                  exact hml
                rw [← ht0, List.map_append, List.nodup_append] at hnodup
                exact hnodup.2.2 K (List.mem_map.mpr ⟨(K, c), hmem_K, rfl⟩) K
                  (List.mem_map.mpr ⟨(K, c), hpt, rfl⟩) rfl
              have hmem_JbJ : (J.1, bJ) ∈ G.infoSetHistory (⟨K, hK⟩ : G.InfoSet i) := by
                have htake := congrArg (List.take (G.infoSetHistory (⟨K, hK⟩ : G.InfoSet i)).length)
                  (ht0.trans ht'.symm)
                rw [show (G.infoSetHistory (⟨K, hK⟩ : G.InfoSet i) ++ [(K, c)]) ++ t' =
                  G.infoSetHistory (⟨K, hK⟩ : G.InfoSet i) ++ ([(K, c)] ++ t') by
                    simp [List.append_assoc],
                  List.take_left' rfl] at htake
                rw [← htake, List.take_append, List.take_of_length_le (by simp; omega)]
                simp
              exact (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mpr (Or.inr ⟨bJ, hmem_JbJ⟩)
          have hex : ∃ J' ∈ nextIS, G.infoSetLe i J' ⟨K, hK⟩ := ⟨J, hJ, hle_JK⟩
          simp only [β_max, hex, ↓reduceDIte]
          have hch := Classical.choose_spec hex
          have hJ_eq : Classical.choose hex = J := by
            by_contra hne
            have hch_h : G.infoSetHistory (Classical.choose hex) = h := (mem_filter.mp hch.1).2
            exact G.infoSetLe_disjoint_of_same_history hG (hch_h.trans hJh.symm) hne hch.2 hle_JK
          rw [hJ_eq]
        constructor <;> intro hm p hp hK a ha
        · rw [← ht, List.mem_append] at hp
          rcases hp with hp | hp
          · exact (hJh ▸ hβ_of_h J) p hp hK a ha
          · exact hm p (by rw [← ht]; exact List.mem_append_right _ hp) hK a
              ((hpost_eq p hp hK).trans ha)
        · rw [← ht, List.mem_append] at hp
          rcases hp with hp | hp
          · exact hβ_max_h p hp hK a ha
          · exact hm p (by rw [← ht]; exact List.mem_append_right _ hp) hK a
              ((hpost_eq p hp hK).symm.trans ha)
      have hsum_eq :
          (∑ v ∈ G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1), g β_max v) =
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h), f v) +
          ∑ J ∈ nextIS, G.bestDevValI I₀ g J := by
        rw [G.sum_leaves_prefix_eq hG h (g β_max), ← hfg_eq h hh β_max hβ_max_dev hβ_max_h]
        congr 1
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [hβ_of_val J]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv' := mem_filter.mp hv
        exact hβ_max_J J hJ v hv'.1 hv'.2
      rw [← hsum_eq, hvalH_eq h hh]
      have hmemMax : β_max ∈ (univ : Finset (G.PartialStrategy i)).filter
          (fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β h) :=
        mem_filter.mpr ⟨mem_univ β_max, hβ_max_dev, hβ_max_h⟩
      exact Finset.le_sup' (f := fun β =>
        ∑ v ∈ G.leaves.filter (fun v => h <+: G.playerHistory i.1 v.1), g β v) hmemMax
    exact le_antisymm hle_rhs hge_rhs
  -- Part 1b: exact max equation at every I' ⪰ I₀
  have hDP_I : ∀ (I' : G.InfoSet i), G.optInfoSetLe i I₀ I' →
      G.bestDevValI I₀ g I' =
        (univ : Finset (G.Actions i I')).sup'
          ⟨⟨0, G.arity_pos_of_infoSet hG I'⟩, mem_univ _⟩
          (fun a' => G.bestDevValH I₀ g (G.infoSetHistory I' ++ [(I'.1, a'.1)])) := by
    intro I' hle
    apply le_antisymm
    · rw [hvalI_eq I']
      apply Finset.sup'_le
      intro β hβ_mem
      obtain ⟨hβ_dev, hβ_h⟩ := (mem_filter.mp hβ_mem).2
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp ((hβ_dev I').mpr hle)
      have hβ_ext : G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)]) := by
        intro p hp hK c hc
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hβ_h p hp hK c hc
        · have hc' : β I' = some c := hc
          rw [ha'] at hc'
          cases hc'
          rfl
      have hsum_eq :
          (∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v) =
          ∑ v ∈ G.leaves.filter (fun v =>
            G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1), g β v := by
        symm
        apply Finset.sum_subset
        · intro v hv
          simp only [mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv.1).2
          exact (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mpr
            ⟨a'.1, hv.2.subset (by simp)⟩
        · intro v hv hv_not
          simp only [mem_filter] at hv hv_not
          by_contra hne
          exact hv_not ⟨hv.1, hg_supp I' a' β v hle hβ_dev hv.1 hβ_ext hv.2 hne⟩
      have hmem_opt := G.infoSetHistory_append_mem_optHistSet hG hle a'
      have hmemβ : β ∈ (univ : Finset (G.PartialStrategy i)).filter
          (fun β => G.IsOptSubgameDev I₀ β ∧
            G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)])) :=
        mem_filter.mpr ⟨mem_univ β, hβ_dev, hβ_ext⟩
      calc ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v
          = ∑ v ∈ G.leaves.filter (fun v =>
              G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1), g β v := hsum_eq
        _ ≤ G.bestDevValH I₀ g (G.infoSetHistory I' ++ [(I'.1, a'.1)]) := by
            rw [hvalH_eq _ hmem_opt]
            exact Finset.le_sup' (f := fun β =>
              ∑ v ∈ G.leaves.filter (fun v =>
                G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1), g β v) hmemβ
        _ ≤ _ := Finset.le_sup' (f := fun a' : G.Actions i I' =>
              G.bestDevValH I₀ g (G.infoSetHistory I' ++ [(I'.1, a'.1)])) (mem_univ a')
    · apply Finset.sup'_le
      intro a' _
      have hmem_opt := G.infoSetHistory_append_mem_optHistSet hG hle a'
      rw [hvalH_eq _ hmem_opt]
      apply Finset.sup'_le
      intro β hβ_mem
      obtain ⟨hβ_dev, hβ_ext⟩ := (mem_filter.mp hβ_mem).2
      have hβ_h : G.matchesPartial β (G.infoSetHistory I') :=
        fun p hp hK c hc => hβ_ext p (List.mem_append_left _ hp) hK c hc
      have hsum_eq :
          (∑ v ∈ G.leaves.filter (fun v =>
            G.infoSetHistory I' ++ [(I'.1, a'.1)] <+: G.playerHistory i.1 v.1), g β v) =
          ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v := by
        apply Finset.sum_subset
        · intro v hv
          simp only [mem_filter] at hv ⊢
          refine ⟨hv.1, ?_⟩
          have hleaf : G.isLeaf v.1 = true := (mem_filter.mp hv.1).2
          exact (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mpr
            ⟨a'.1, hv.2.subset (by simp)⟩
        · intro v hv hv_not
          simp only [mem_filter] at hv hv_not
          by_contra hne
          exact hv_not ⟨hv.1, hg_supp I' a' β v hle hβ_dev hv.1 hβ_ext hv.2 hne⟩
      have hmemβ : β ∈ (univ : Finset (G.PartialStrategy i)).filter
          (fun β => G.IsOptSubgameDev I₀ β ∧ G.matchesPartial β (G.infoSetHistory I')) :=
        mem_filter.mpr ⟨mem_univ β, hβ_dev, hβ_h⟩
      rw [hsum_eq, hvalI_eq I']
      exact Finset.le_sup' (f := fun β =>
        ∑ v ∈ G.leaves.filter (fun v => G.descendantOfInfoSet i.1 I'.1 v.1 = true), g β v) hmemβ
  refine ⟨⟨hDP_h, fun I' hle a' => ?_⟩, ?_⟩
  · rw [hDP_I I' hle]
    exact Finset.le_sup' (f := fun a' : G.Actions i I' =>
      G.bestDevValH I₀ g (G.infoSetHistory I' ++ [(I'.1, a'.1)])) (mem_univ a')
  -- Part 2: bottom-up induction on G.nodes.length - h.length
  · intro θ_h θ_I hθ_h hθ_I
    have hind : ∀ k : ℕ,
        (∀ h ∈ G.optHistSet I₀, G.nodes.length - h.length ≤ k →
          θ_h h ≥ G.bestDevValH I₀ g h) ∧
        (∀ I' : G.InfoSet i, G.optInfoSetLe i I₀ I' →
          G.nodes.length - (G.infoSetHistory I').length ≤ k →
          θ_I I' ≥ G.bestDevValI I₀ g I') := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        have hI_step : ∀ I' : G.InfoSet i, G.optInfoSetLe i I₀ I' →
            G.nodes.length - (G.infoSetHistory I').length ≤ k →
            θ_I I' ≥ G.bestDevValI I₀ g I' := by
          intro I' hle hlen_I
          obtain ⟨u, hu⟩ := G.exists_node_in_infoSet I'
          have hlt_I : (G.infoSetHistory I').length < G.nodes.length := by
            rw [G.infoSetHistory_eq_of_isDecisionOf hG hu]
            exact G.playerHistory_length_lt i.1 u
          rw [hDP_I I' hle]
          apply Finset.sup'_le
          intro a' _
          have hmem_ext := G.infoSetHistory_append_mem_optHistSet hG hle a'
          have hk_lt : G.nodes.length - (G.infoSetHistory I' ++ [(I'.1, a'.1)]).length < k := by
            rw [List.length_append, List.length_singleton]; omega
          exact le_trans ((ih _ hk_lt).1 _ hmem_ext le_rfl) (hθ_I I' hle a')
        refine ⟨fun h hh hlen_h => ?_, hI_step⟩
        rw [hθ_h h hh, hDP_h h hh]
        gcongr with J hJ
        have hJh : G.infoSetHistory J = h := (mem_filter.mp hJ).2
        have hle_J := G.optInfoSetLe_of_infoSetHistory_mem_optHistSet hG hh hJh
        exact hI_step J hle_J (hJh.symm ▸ hlen_h)
    exact ⟨fun h hh => (hind G.nodes.length).1 h hh (Nat.sub_le _ _),
      fun I' hle => (hind G.nodes.length).2 I' hle (Nat.sub_le _ _)⟩

end Papers.arxiv_2507_11509
