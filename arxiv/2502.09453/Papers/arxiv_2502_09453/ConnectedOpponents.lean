module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.ConnectedVCD
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Opponents of Connected Sets

Formalizes Lemma `lem:opponents` and the Claim inside the proof of Theorem `th:con-rtd-vcd` from
Section 3.2 of `arXiv:2502.09453`:
- Lemma `lem:opponents`: for every nonempty $X \in \mathcal{C}_{\mathrm{con}}(G)$ and every
  maximal opponent $Y$ of $X$, $N_G^o(Y) \subseteq N_G^o(X)$, and $N_G^o(Y) = \emptyset$ if $X$
  and $Y$ lie in distinct connected components of $G$,
- Claim in Theorem `th:con-rtd-vcd`: when $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le
  \ell(G)$ and $|N_G^o(X)| = \ell(G)$, every maximal opponent $Y$ of $X$ satisfies the strict
  inclusion $N_G^o(Y) \subsetneq N_G^o(X)$.
-/

public section

namespace Papers.arxiv_2502_09453

section Opponents

variable {V : Type*} [Fintype V]

/-- Basic API: every maximal opponent `Y` of `X` is a nonempty connected set disjoint from
`setClosedNeighborhood G X`. -/
theorem isMaximalOpponent_mem_conConcepts {G : SimpleGraph V} {X Y : Finset V}
    (hY : IsMaximalOpponent G X Y) :
    Y ∈ conConcepts G ∧ Y.Nonempty ∧ Disjoint Y (setClosedNeighborhood G X) := by
  classical
  rcases hY with ⟨_, _, c, hcY⟩
  have hYsub : ∀ y ∈ Y, y ∈ ((setClosedNeighborhood G X)ᶜ : Set V) := fun y hy ↦
    (hcY y).1 hy |>.1
  have hdisj : Disjoint Y (setClosedNeighborhood G X) := by
    rw [Finset.disjoint_left]
    intro y hyY hyN
    exact hYsub y hyY (Finset.mem_coe.2 hyN)
  obtain ⟨y₀, hy₀c⟩ := c.nonempty_supp
  have hYne : Y.Nonempty := ⟨y₀.1, (hcY y₀.1).2 ⟨y₀.2, hy₀c⟩⟩
  have hYcon : Y ∈ conConcepts G := by
    rw [mem_conConcepts]
    intro a b
    obtain ⟨ha, hac⟩ := (hcY a.1).1 (Finset.mem_coe.1 a.2)
    obtain ⟨hb, hbc⟩ := (hcY b.1).1 (Finset.mem_coe.1 b.2)
    have hreach : (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ :=
      SimpleGraph.ConnectedComponent.eq.1 (hac.trans hbc.symm)
    obtain ⟨p⟩ := hreach
    have hlift : ∀ {u w : ((setClosedNeighborhood G X)ᶜ : Set V)}
        (q : (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).Walk u w),
        u ∈ c.supp →
        ∃ (hu : u.1 ∈ (Y : Set V)) (hw : w.1 ∈ (Y : Set V)),
          (G.induce (Y : Set V)).Reachable ⟨u.1, hu⟩ ⟨w.1, hw⟩ := by
      intro u w q
      induction q with
      | @nil u =>
        intro huc
        have huY : u.1 ∈ (Y : Set V) := Finset.mem_coe.2 ((hcY u.1).2 ⟨u.2, huc⟩)
        exact ⟨huY, huY, SimpleGraph.Reachable.refl _⟩
      | @cons u v w huv _ ih =>
        intro huc
        have huY : u.1 ∈ (Y : Set V) := Finset.mem_coe.2 ((hcY u.1).2 ⟨u.2, huc⟩)
        have hvc : v ∈ c.supp := by
          change (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).connectedComponentMk v = c
          rw [← huc]
          exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable huv.symm)
        obtain ⟨hvY, hwY, hr⟩ := ih hvc
        exact ⟨huY, hwY, (SimpleGraph.Adj.reachable
          (show (G.induce (Y : Set V)).Adj ⟨u.1, huY⟩ ⟨v.1, hvY⟩ from huv)).trans hr⟩
    obtain ⟨_, _, hr⟩ := hlift p hac
    exact hr
  exact ⟨hYcon, hYne, hdisj⟩

/-- Every nonempty connected set `Z` disjoint from `setClosedNeighborhood G X` is contained in a
unique maximal opponent `Y` of `X`. -/
theorem exists_isMaximalOpponent_of_disjoint {G : SimpleGraph V} {X Z : Finset V}
    (hX : X ∈ conConcepts G) (hXne : X.Nonempty) (hZ : Z ∈ conConcepts G) (hZne : Z.Nonempty)
    (hdisj : Disjoint Z (setClosedNeighborhood G X)) :
    ∃ Y : Finset V, IsMaximalOpponent G X Y ∧ Z ⊆ Y := by
  classical
  obtain ⟨z₀, hz₀⟩ := hZne
  have hZnot : ∀ z ∈ Z, z ∈ ((setClosedNeighborhood G X)ᶜ : Set V) := fun z hz hN ↦
    Finset.disjoint_left.1 hdisj hz (Finset.mem_coe.1 hN)
  let c : (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).ConnectedComponent :=
    (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).connectedComponentMk ⟨z₀, hZnot z₀ hz₀⟩
  let Y : Finset V := Finset.univ.filter fun y ↦
    ∃ hy : y ∈ ((setClosedNeighborhood G X)ᶜ : Set V), (⟨y, hy⟩ : _) ∈ c.supp
  have hYmax : IsMaximalOpponent G X Y := by
    refine ⟨hX, hXne, c, fun y ↦ ?_⟩
    simp [Y]
  have hZY : Z ⊆ Y := by
    intro z hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ z, hZnot z hz, ?_⟩
    obtain ⟨p⟩ := (mem_conConcepts.1 hZ) ⟨z, hz⟩ ⟨z₀, hz₀⟩
    have hlift : ∀ {a b : (Z : Set V)}, (G.induce (Z : Set V)).Walk a b →
        (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).Walk
          ⟨a.1, hZnot a.1 (Finset.mem_coe.1 a.2)⟩
          ⟨b.1, hZnot b.1 (Finset.mem_coe.1 b.2)⟩ := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Walk.nil
      | @cons a b d hab _ ih =>
        exact SimpleGraph.Walk.cons
          (show (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).Adj
            ⟨a.1, hZnot a.1 (Finset.mem_coe.1 a.2)⟩
            ⟨b.1, hZnot b.1 (Finset.mem_coe.1 b.2)⟩ from hab) ih
    exact SimpleGraph.ConnectedComponent.eq.2 ⟨hlift p⟩
  exact ⟨Y, hYmax, hZY⟩

/-- Lemma `lem:opponents` (part 1, `main.tex:1073-1075`): for any nonempty
$X \in \mathcal{C}_{\mathrm{con}}(G)$ and any maximal opponent $Y$ of $X$,
$N_G^o(Y) \subseteq N_G^o(X)$. -/
theorem setOpenNeighborhood_maximalOpponent_subset {G : SimpleGraph V} {X Y : Finset V}
    (hY : IsMaximalOpponent G X Y) :
    setOpenNeighborhood G Y ⊆ setOpenNeighborhood G X := by
  classical
  rcases hY with ⟨_, _, c, hcY⟩
  intro z hz
  obtain ⟨hzY, y, hyY, hyz⟩ := mem_setOpenNeighborhood.1 hz
  obtain ⟨hyOut, hyc⟩ := (hcY y).1 hyY
  have hzX : z ∉ X := fun hzX ↦
    hyOut (Finset.mem_coe.2 (mem_setClosedNeighborhood.2 (Or.inr ⟨z, hzX, hyz.symm⟩)))
  have hzN : z ∈ setClosedNeighborhood G X := by
    by_contra hzOut
    have hzOut' : z ∈ ((setClosedNeighborhood G X)ᶜ : Set V) := fun h ↦ hzOut (Finset.mem_coe.1 h)
    have hzc : (⟨z, hzOut'⟩ : ((setClosedNeighborhood G X)ᶜ : Set V)) ∈ c.supp := by
      change (G.induce _).connectedComponentMk ⟨z, hzOut'⟩ = c
      rw [← hyc]
      exact SimpleGraph.ConnectedComponent.eq.2
        (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨z, hzOut'⟩ ⟨y, hyOut⟩ from hyz.symm))
    exact hzY ((hcY z).2 ⟨hzOut', hzc⟩)
  rcases mem_setClosedNeighborhood.1 hzN with h | ⟨x, hxX, hxz⟩
  · exact (hzX h).elim
  · exact mem_setOpenNeighborhood.2 ⟨hzX, x, hxX, hxz⟩

/-- Lemma `lem:opponents` (part 2, `main.tex:1076-1077`): if a nonempty
$X \in \mathcal{C}_{\mathrm{con}}(G)$ and a maximal opponent $Y$ of $X$ lie in distinct connected
components of $G$, then $N_G^o(Y) = \emptyset$. -/
theorem setOpenNeighborhood_maximalOpponent_eq_empty_of_ne_component {G : SimpleGraph V}
    {X Y : Finset V} (hY : IsMaximalOpponent G X Y) {x y : V} (hx : x ∈ X) (hy : y ∈ Y)
    (hne : G.connectedComponentMk x ≠ G.connectedComponentMk y) :
    setOpenNeighborhood G Y = ∅ := by
  obtain ⟨hYcon, _, _⟩ := isMaximalOpponent_mem_conConcepts hY
  have hXcon : X ∈ conConcepts G := hY.1
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  have hzX := setOpenNeighborhood_maximalOpponent_subset hY hz
  obtain ⟨_, y', hy'Y, hy'z⟩ := mem_setOpenNeighborhood.1 hz
  obtain ⟨_, x', hx'X, hx'z⟩ := mem_setOpenNeighborhood.1 hzX
  obtain ⟨px⟩ := (mem_conConcepts.1 hXcon) ⟨x, hx⟩ ⟨x', hx'X⟩
  obtain ⟨py⟩ := (mem_conConcepts.1 hYcon) ⟨y', hy'Y⟩ ⟨y, hy⟩
  have hrx : G.Reachable x x' := ⟨px.map (SimpleGraph.Embedding.induce (G := G) (X : Set V)).toHom⟩
  have hry : G.Reachable y' y := ⟨py.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).toHom⟩
  have hr : G.Reachable x y :=
    ((hrx.trans (SimpleGraph.Adj.reachable hx'z)).trans
      (SimpleGraph.Adj.reachable hy'z.symm)).trans hry
  exact hne (SimpleGraph.ConnectedComponent.eq.2 hr)

/-- Claim in the proof of Theorem `th:con-rtd-vcd` (connected version, `main.tex:1132-1152`):
for a connected graph `G` with $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G)$, if
$|N_G^o(X)| = \ell(G)$ and $Y$ is a maximal opponent of $X$, then
$N_G^o(Y) \subsetneq N_G^o(X)$. -/
theorem setOpenNeighborhood_maximalOpponent_ssubset_of_connected [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected)
    (hvcd : (conConcepts G).vcDim ≤ maxLeafConnected G)
    {X Y : Finset V} (hY : IsMaximalOpponent G X Y)
    (hXcard : (setOpenNeighborhood G X).card = maxLeafConnected G) :
    setOpenNeighborhood G Y ⊂ setOpenNeighborhood G X := by
  classical
  have hsub := setOpenNeighborhood_maximalOpponent_subset hY
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hsub, fun hEq ↦ ?_⟩
  obtain ⟨hYcon, _, hdisj⟩ := isMaximalOpponent_mem_conConcepts hY
  have hXcon : X ∈ conConcepts G := hY.1
  have hXne : X.Nonempty := hY.2.1
  obtain ⟨T, hTle, hTtree, hTleaves⟩ := exists_spanningTree_induce_closedNeighborhood hXcon hXne
  let _ : Fintype (setClosedNeighborhood G X : Set V) := Fintype.ofFinite _
  let TX : G.Subgraph :=
    { verts := (setClosedNeighborhood G X : Set V)
      Adj := fun u v ↦
        ∃ (hu : u ∈ setClosedNeighborhood G X) (hv : v ∈ setClosedNeighborhood G X),
          T.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨_, _, h⟩ ↦ hTle h
      edge_vert := fun ⟨hu, _, _⟩ ↦ hu
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
  let e : TX.coe ≃g T :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
  have hTX_tree : TX.coe.IsTree := (e.isTree_iff).2 hTtree
  let _ : Fintype TX.verts := Fintype.ofFinite _
  have hleaf_sub : setOpenNeighborhood G X ⊆ (treeLeaves TX.coe).image Subtype.val := by
    intro z hz
    obtain ⟨_, x, hxX, hxz⟩ := mem_setOpenNeighborhood.1 hz
    have hzN : z ∈ TX.verts :=
      Finset.mem_coe.2 (mem_setClosedNeighborhood.2 (Or.inr ⟨x, hxX, hxz⟩))
    have hzlT : (⟨z, hzN⟩ : (setClosedNeighborhood G X : Set V)) ∈ treeLeaves T :=
      hTleaves ⟨z, hzN⟩ hz
    have hzlTX : (⟨z, hzN⟩ : TX.verts) ∈ treeLeaves TX.coe := by
      rw [mem_treeLeaves_iff_card] at hzlT ⊢
      have hN : openNeighborhood TX.coe ⟨z, hzN⟩ = openNeighborhood T ⟨z, hzN⟩ := by
        ext w
        rw [mem_openNeighborhood, mem_openNeighborhood]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hzN, w.2, h⟩⟩
      simpa [hN] using hzlT
    exact Finset.mem_image.2 ⟨⟨z, hzN⟩, hzlTX, rfl⟩
  have hTX_le_ell : subgraphLeaves TX ≤ maxLeafConnected G := by
    obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
      exists_spanningTree_extending_tree_leaves_ge hG TX hTX_tree
    exact hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)
  have hTX_eq_ell : subgraphLeaves TX = maxLeafConnected G := by
    apply le_antisymm hTX_le_ell
    rw [← hXcard, subgraphLeaves_eq TX, numTreeLeaves_eq_card]
    exact (Finset.card_le_card hleaf_sub).trans Finset.card_image_le
  have hleaf_eq : (treeLeaves TX.coe).image Subtype.val = setOpenNeighborhood G X := by
    apply (Finset.eq_of_subset_of_card_le hleaf_sub ?_).symm
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← numTreeLeaves_eq_card,
      ← subgraphLeaves_eq TX, hTX_eq_ell, hXcard]
  obtain ⟨x₀, hx₀X⟩ := hXne
  have hx₀N : x₀ ∈ TX.verts := Finset.mem_coe.2 (mem_setClosedNeighborhood.2 (Or.inl hx₀X))
  have hx₀_int : (⟨x₀, hx₀N⟩ : TX.verts) ∉ treeLeaves TX.coe := by
    intro hl
    have hmem : x₀ ∈ setOpenNeighborhood G X :=
      hleaf_eq ▸ Finset.mem_image.2 ⟨⟨x₀, hx₀N⟩, hl, rfl⟩
    exact (mem_setOpenNeighborhood.1 hmem).1 hx₀X
  have hpaths : ∀ v w : TX.verts,
      let _ : Fintype TX.verts := Fintype.ofFinite _
      v ∈ treeLeaves TX.coe → w ∈ treeLeaves TX.coe → v ≠ w →
      ∃ p : G.Walk v.1 w.1, x₀ ∉ p.support ∧
        ∀ z : TX.verts, z ∈ treeLeaves TX.coe → z ≠ v → z ≠ w → z.1 ∉ p.support := by
    intro v w
    dsimp only
    intro hv hw hvw
    have hvN : v.1 ∈ setOpenNeighborhood G Y :=
      hEq.symm ▸ hleaf_eq ▸ Finset.mem_image.2 ⟨v, hv, rfl⟩
    have hwN : w.1 ∈ setOpenNeighborhood G Y :=
      hEq.symm ▸ hleaf_eq ▸ Finset.mem_image.2 ⟨w, hw, rfl⟩
    obtain ⟨_, yv, hyvY, hyvv⟩ := mem_setOpenNeighborhood.1 hvN
    obtain ⟨_, yw, hywY, hyww⟩ := mem_setOpenNeighborhood.1 hwN
    obtain ⟨pY⟩ := (mem_conConcepts.1 hYcon) ⟨yv, hyvY⟩ ⟨yw, hywY⟩
    let qY : G.Walk yv yw := pY.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).toHom
    have hqY_sub : ∀ t ∈ qY.support, t ∈ Y := by
      have hmap : ∀ {a b : (Y : Set V)} (r : (G.induce (Y : Set V)).Walk a b) (t : V),
          t ∈ (r.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).toHom).support →
            t ∈ Y := by
        intro a b r
        induction r with
        | @nil a =>
          intro t ht
          simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at ht
          exact ht ▸ Finset.mem_coe.1 a.2
        | @cons a b d hab r' ih =>
          intro t ht
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact Finset.mem_coe.1 a.2
          · exact ih t ht'
      exact fun t ht ↦ hmap pY t ht
    let p : G.Walk v.1 w.1 :=
      SimpleGraph.Walk.cons hyvv.symm (qY.concat hyww)
    have hp_supp : ∀ t ∈ p.support, t = v.1 ∨ t = w.1 ∨ t ∈ Y := by
      intro t ht
      simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | htY | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hqY_sub t htY))
      · exact Or.inr (Or.inl rfl)
    refine ⟨p, ?_, ?_⟩
    · intro hx₀p
      rcases hp_supp x₀ hx₀p with h1 | h2 | h3
      · exact hx₀_int ((Subtype.ext h1 : (⟨x₀, hx₀N⟩ : TX.verts) = v) ▸ hv)
      · exact hx₀_int ((Subtype.ext h2 : (⟨x₀, hx₀N⟩ : TX.verts) = w) ▸ hw)
      · exact Finset.disjoint_left.1 hdisj h3 (Finset.mem_coe.1 hx₀N)
    · intro z hz hzv hzw hzp
      rcases hp_supp z.1 hzp with h1 | h2 | h3
      · exact hzv (Subtype.ext h1)
      · exact hzw (Subtype.ext h2)
      · exact Finset.disjoint_left.1 hdisj h3 (Finset.mem_coe.1 z.2)
  have hge := vcDim_conConcepts_ge_of_tree_leaf_paths TX hTX_tree ⟨x₀, hx₀N⟩ hx₀_int hpaths
  rw [hTX_eq_ell] at hge
  omega

/-- Claim in the proof of Theorem `th:con-rtd-vcd` (general version for arbitrary finite graphs,
`main.tex:1132-1152`): if $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G)$,
$|N_G^o(X)| = \ell(G)$, and $Y$ is a maximal opponent of $X$, then
$N_G^o(Y) \subsetneq N_G^o(X)$. -/
theorem setOpenNeighborhood_maximalOpponent_ssubset [DecidableEq V] {G : SimpleGraph V}
    (hvcd : (conConcepts G).vcDim ≤ maxLeafParam G)
    {X Y : Finset V} (hY : IsMaximalOpponent G X Y)
    (hXcard : (setOpenNeighborhood G X).card = maxLeafParam G) :
    setOpenNeighborhood G Y ⊂ setOpenNeighborhood G X := by
  classical
  have hsub := setOpenNeighborhood_maximalOpponent_subset hY
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hsub, fun hEq ↦ ?_⟩
  obtain ⟨hYcon, ⟨y₀, hy₀Y⟩, hdisj⟩ := isMaximalOpponent_mem_conConcepts hY
  have hXcon : X ∈ conConcepts G := hY.1
  obtain ⟨x₀, hx₀X⟩ := hY.2.1
  let c : G.ConnectedComponent := G.connectedComponentMk x₀
  let _ : Fintype c.supp := Fintype.ofFinite _
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h1_le_ell : 1 ≤ maxLeafParam G := by
    obtain ⟨T₀, hT₀le, hT₀⟩ := c.connected_toSimpleGraph.exists_isTree_le
    exact (one_le_numTreeLeaves_of_isTree hT₀).trans
      ((numTreeLeaves_le_maxLeafConnected hT₀le hT₀).trans
        (maxLeafConnected_component_le_maxLeafParam c (inst := Fintype.ofFinite _)))
  have hsame_comp : G.connectedComponentMk x₀ = G.connectedComponentMk y₀ := by
    by_contra hne
    have hempty := setOpenNeighborhood_maximalOpponent_eq_empty_of_ne_component hY hx₀X hy₀Y hne
    rw [hempty] at hEq
    have h0 : (setOpenNeighborhood G X).card = 0 := by rw [← hEq]; simp
    omega
  have hXc : ∀ x ∈ X, x ∈ c.supp := fun x hx ↦ by
    obtain ⟨p⟩ := (mem_conConcepts.1 hXcon) ⟨x, hx⟩ ⟨x₀, hx₀X⟩
    exact SimpleGraph.ConnectedComponent.eq.2
      ⟨p.map (SimpleGraph.Embedding.induce (G := G) (X : Set V)).toHom⟩
  have hYc : ∀ y ∈ Y, y ∈ c.supp := fun y hy ↦ by
    obtain ⟨p⟩ := (mem_conConcepts.1 hYcon) ⟨y, hy⟩ ⟨y₀, hy₀Y⟩
    have hr : G.Reachable y y₀ :=
      ⟨p.map (SimpleGraph.Embedding.induce (G := G) (Y : Set V)).toHom⟩
    change G.connectedComponentMk y = c
    rw [SimpleGraph.ConnectedComponent.eq.2 hr, ← hsame_comp]
  let X' : Finset c.supp := Finset.univ.filter fun u ↦ u.1 ∈ X
  let Y' : Finset c.supp := Finset.univ.filter fun u ↦ u.1 ∈ Y
  have hX'con : X' ∈ conConcepts c.toSimpleGraph := by
    rw [mem_conConcepts]
    intro a b
    have haX : a.1.1 ∈ X := (Finset.mem_filter.1 (Finset.mem_coe.1 a.2)).2
    have hbX : b.1.1 ∈ X := (Finset.mem_filter.1 (Finset.mem_coe.1 b.2)).2
    obtain ⟨p⟩ := (mem_conConcepts.1 hXcon) ⟨a.1.1, haX⟩ ⟨b.1.1, hbX⟩
    have hlift : ∀ {u w : (X : Set V)}, (G.induce (X : Set V)).Walk u w →
        (c.toSimpleGraph.induce (X' : Set c.supp)).Walk
          ⟨⟨u.1, hXc u.1 u.2⟩,
            Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩)⟩
          ⟨⟨w.1, hXc w.1 w.2⟩,
            Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2⟩)⟩ := by
      intro u w q
      induction q with
      | nil => exact SimpleGraph.Walk.nil
      | @cons u v w huv _ ih =>
        exact SimpleGraph.Walk.cons
          (show (c.toSimpleGraph.induce (X' : Set c.supp)).Adj
            ⟨⟨u.1, hXc u.1 u.2⟩,
              Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩)⟩
            ⟨⟨v.1, hXc v.1 v.2⟩,
              Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩)⟩
            from (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c
              (hXc u.1 u.2) (hXc v.1 v.2)).2 huv) ih
    exact ⟨hlift p⟩
  have hX'ne : X'.Nonempty :=
    ⟨⟨x₀, hXc x₀ hx₀X⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀X⟩⟩
  have hclosed_iff : ∀ u : c.supp,
      u ∈ setClosedNeighborhood c.toSimpleGraph X' ↔ u.1 ∈ setClosedNeighborhood G X := by
    intro u
    rw [mem_setClosedNeighborhood, mem_setClosedNeighborhood]
    constructor
    · rintro (huX' | ⟨a, haX', hau⟩)
      · exact Or.inl (Finset.mem_filter.1 huX').2
      · exact Or.inr ⟨a.1, (Finset.mem_filter.1 haX').2,
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c a.2 u.2).1 hau⟩
    · rintro (huX | ⟨a, haX, hau⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, huX⟩)
      · exact Or.inr ⟨⟨a, hXc a haX⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, haX⟩,
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c (hXc a haX) u.2).2 hau⟩
  have hopen_eq_X : (setOpenNeighborhood c.toSimpleGraph X').map
      ⟨Subtype.val, Subtype.val_injective⟩ = setOpenNeighborhood G X := by
    ext z
    rw [Finset.mem_map, mem_setOpenNeighborhood]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨huX', a, haX', hau⟩ := mem_setOpenNeighborhood.1 hu
      exact ⟨fun huX ↦ huX' (Finset.mem_filter.2 ⟨Finset.mem_univ _, huX⟩), a.1,
        (Finset.mem_filter.1 haX').2,
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c a.2 u.2).1 hau⟩
    · rintro ⟨hzX, a, haX, haz⟩
      have hzc : z ∈ c.supp := by
        change G.connectedComponentMk z = c
        rw [← hXc a haX]
        exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable haz.symm)
      refine ⟨⟨z, hzc⟩, mem_setOpenNeighborhood.2 ?_, rfl⟩
      exact ⟨fun hzX' ↦ hzX (Finset.mem_filter.1 hzX').2, ⟨a, hXc a haX⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, haX⟩,
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c (hXc a haX) hzc).2 haz⟩
  have hopen_eq_Y : (setOpenNeighborhood c.toSimpleGraph Y').map
      ⟨Subtype.val, Subtype.val_injective⟩ = setOpenNeighborhood G Y := by
    ext z
    rw [Finset.mem_map, mem_setOpenNeighborhood]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨huY', a, haY', hau⟩ := mem_setOpenNeighborhood.1 hu
      exact ⟨fun huY ↦ huY' (Finset.mem_filter.2 ⟨Finset.mem_univ _, huY⟩), a.1,
        (Finset.mem_filter.1 haY').2,
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c a.2 u.2).1 hau⟩
    · rintro ⟨hzY, a, haY, haz⟩
      have hzc : z ∈ c.supp := by
        change G.connectedComponentMk z = c
        rw [← hYc a haY]
        exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable haz.symm)
      refine ⟨⟨z, hzc⟩, mem_setOpenNeighborhood.2 ?_, rfl⟩
      exact ⟨fun hzY' ↦ hzY (Finset.mem_filter.1 hzY').2, ⟨a, hYc a haY⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, haY⟩,
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c (hYc a haY) hzc).2 haz⟩
  have hY'max : IsMaximalOpponent c.toSimpleGraph X' Y' := by
    rcases hY with ⟨_, _, cy, hcy⟩
    have hy₀_out : (⟨y₀, hYc y₀ hy₀Y⟩ : c.supp) ∈
        ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp) := by
      intro hmem
      exact Finset.disjoint_left.1 hdisj hy₀Y ((hclosed_iff _).1 (Finset.mem_coe.1 hmem))
    let cy' : (c.toSimpleGraph.induce
        ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp)).ConnectedComponent :=
      (c.toSimpleGraph.induce _).connectedComponentMk ⟨⟨y₀, hYc y₀ hy₀Y⟩, hy₀_out⟩
    refine ⟨hX'con, hX'ne, cy', fun u ↦ ?_⟩
    constructor
    · intro huY'
      have huY : u.1 ∈ Y := (Finset.mem_filter.1 huY').2
      have hu_out : u ∈ ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp) := fun hmem ↦
        Finset.disjoint_left.1 hdisj huY ((hclosed_iff u).1 (Finset.mem_coe.1 hmem))
      refine ⟨hu_out, ?_⟩
      obtain ⟨p⟩ := (mem_conConcepts.1 hYcon) ⟨u.1, huY⟩ ⟨y₀, hy₀Y⟩
      have hlift : ∀ {a b : (Y : Set V)}, (G.induce (Y : Set V)).Walk a b →
          (c.toSimpleGraph.induce
            ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp)).Walk
            ⟨⟨a.1, hYc a.1 a.2⟩, fun hm ↦
              Finset.disjoint_left.1 hdisj a.2 ((hclosed_iff _).1 (Finset.mem_coe.1 hm))⟩
            ⟨⟨b.1, hYc b.1 b.2⟩, fun hm ↦
              Finset.disjoint_left.1 hdisj b.2 ((hclosed_iff _).1 (Finset.mem_coe.1 hm))⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Walk.nil
        | @cons a b d hab _ ih =>
          exact SimpleGraph.Walk.cons
            (show (c.toSimpleGraph.induce
              ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp)).Adj
              ⟨⟨a.1, hYc a.1 a.2⟩, _⟩ ⟨⟨b.1, hYc b.1 b.2⟩, _⟩ from
              (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c
                (hYc a.1 a.2) (hYc b.1 b.2)).2 hab) ih
      exact SimpleGraph.ConnectedComponent.eq.2 ⟨hlift p⟩
    · rintro ⟨hu_out, hucy'⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ u, ?_⟩
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.1 hucy'
      have hlift : ∀ {a b : ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp)},
          (c.toSimpleGraph.induce
            ((setClosedNeighborhood c.toSimpleGraph X')ᶜ : Set c.supp)).Walk a b →
          (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).Walk
            ⟨a.1.1, fun hm ↦ a.2 (Finset.mem_coe.2
              ((hclosed_iff a.1).2 (Finset.mem_coe.1 hm)))⟩
            ⟨b.1.1, fun hm ↦ b.2 (Finset.mem_coe.2
              ((hclosed_iff b.1).2 (Finset.mem_coe.1 hm)))⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Walk.nil
        | @cons a b d hab _ ih =>
          exact SimpleGraph.Walk.cons
            (show (G.induce ((setClosedNeighborhood G X)ᶜ : Set V)).Adj
              ⟨a.1.1, _⟩ ⟨b.1.1, _⟩ from
              (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c a.1.2 b.1.2).1 hab) ih
      obtain ⟨hy₀G, hy₀cy⟩ := (hcy y₀).1 hy₀Y
      have hucy : (⟨u.1, fun hm ↦ hu_out (Finset.mem_coe.2
          ((hclosed_iff u).2 (Finset.mem_coe.1 hm)))⟩ : _) ∈ cy.supp := by
        change (G.induce _).connectedComponentMk _ = cy
        rw [← hy₀cy]
        exact SimpleGraph.ConnectedComponent.eq.2 ⟨hlift p⟩
      exact (hcy u.1).2 ⟨_, hucy⟩
  have hell_c_eq : @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph =
      maxLeafParam G := by
    apply le_antisymm (maxLeafConnected_component_le_maxLeafParam c (inst := Fintype.ofFinite _))
    rw [← hXcard, ← hopen_eq_X, Finset.card_map]
    exact card_setOpenNeighborhood_le_maxLeafConnected c.connected_toSimpleGraph hX'con
  have hvcd_c : (conConcepts c.toSimpleGraph).vcDim ≤
      @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph := by
    rw [hell_c_eq]
    have hsup := vcDim_conConcepts_eq_sup_components G
    dsimp only at hsup
    have hle : (conConcepts c.toSimpleGraph).vcDim ≤ (conConcepts G).vcDim := by
      rw [hsup]
      exact Finset.le_sup (f := fun c' : G.ConnectedComponent ↦
        let _ : Fintype c'.supp := Fintype.ofFinite _
        (conConcepts c'.toSimpleGraph).vcDim) (Finset.mem_univ c)
    exact hle.trans hvcd
  have hX'card : (setOpenNeighborhood c.toSimpleGraph X').card =
      @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph := by
    rw [hell_c_eq, ← hXcard, ← hopen_eq_X, Finset.card_map]
  have hssub := setOpenNeighborhood_maximalOpponent_ssubset_of_connected
    c.connected_toSimpleGraph hvcd_c hY'max hX'card
  have hEq' : setOpenNeighborhood c.toSimpleGraph Y' = setOpenNeighborhood c.toSimpleGraph X' :=
    Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩
      (hopen_eq_Y.trans (hEq.trans hopen_eq_X.symm))
  exact hssub.ne hEq'

end Opponents

end Papers.arxiv_2502_09453
