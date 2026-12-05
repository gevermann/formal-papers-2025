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

public import Papers.arxiv_2502_09453.ConnectedTrees
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# VC-Dimension and RTD Bounds for Connected-Set Concept Classes

Formalizes the VC-dimension and basic RTD theorems of Section 3.2 of `arXiv:2502.09453`:
- Lemma `lem:con-tree`: for every finite tree $T$, $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(T)) =
  \ell(T)$,
- Theorem `th:con-vcd` and its Corollary: for every finite graph $G$,
  $\ell(G) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$,
- Theorem `th:con-rtd`:
  - (1) $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(T)) = \ell(T)$ for every finite tree $T$,
  - (2) $\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \ge \ell(G)$ for connected $G$,
  - (3) $\ell(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$ for every
    finite graph $G$,
- Lemma `lem:con-vcd`:
  - Claim (path-between-leaves shattering criterion),
  - Equivalence $(2) \iff (3)$ and implication $(1) \implies (2)$ characterizing
    $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) = \ell(G) + 1$,
  - Public disproof of $(3) \implies (1)$ (and $(2) \implies (1)$) on the 9-vertex 1-subdivision
    of the doubled triangle $2K_3$.
-/

public section

namespace Papers.arxiv_2502_09453

section TreeDeletingLeaves

variable {V : Type*} [Fintype V]

/-- Deleting any subset `D ⊆ treeLeaves T` of leaves from a finite tree `T` leaves a connected
vertex set `Finset.univ \ D` in `T`. -/
theorem isConnectedSet_sdiff_subset_treeLeaves [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {D : Finset V} (hD : D ⊆ treeLeaves T) :
    IsConnectedSet T (Finset.univ \ D) := by
  intro u w
  obtain ⟨p, hp⟩ := (SimpleGraph.isTree_iff_existsUnique_path.1 hT).2 u.1 w.1
  have hsupp : ∀ z ∈ p.support, z ∈ Finset.univ \ D := by
    intro z hz
    by_cases hzu : z = u.1
    · exact hzu ▸ Finset.mem_coe.1 u.2
    · by_cases hzw : z = w.1
      · exact hzw ▸ Finset.mem_coe.1 w.2
      · refine Finset.mem_sdiff.2 ⟨Finset.mem_univ z, fun hzD ↦ ?_⟩
        have hzleaf : (openNeighborhood T z).card ≤ 1 := mem_treeLeaves_iff_card.1 (hD hzD)
        let p₁ := p.takeUntil z hz
        let p₂ := p.dropUntil z hz
        have hp₁_ne : ¬ p₁.Nil := fun hnil ↦ hzu (SimpleGraph.Walk.Nil.eq hnil).symm
        have hp₂_ne : ¬ p₂.Nil := fun hnil ↦ hzw (SimpleGraph.Walk.Nil.eq hnil)
        cases hr1 : p₁.reverse with
        | nil =>
          have : p₁.length = 0 := by
            have := SimpleGraph.Walk.length_reverse p₁; rw [hr1] at this; simpa using this.symm
          exact hp₁_ne (SimpleGraph.Walk.length_eq_zero_iff.1 this)
        | @cons _ a _ hza _ =>
          cases hp2 : p₂ with
          | nil => exact hp₂_ne (hp2 ▸ SimpleGraph.Walk.Nil.nil)
          | @cons _ b _ hzb _ =>
            have hab : a ≠ b := by
              intro hEq
              subst hEq
              have ha_in_p1 : a ∈ p₁.support := by
                have hmem : a ∈ p₁.reverse.support := by
                  rw [hr1]; exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
                simpa [SimpleGraph.Walk.support_reverse] using hmem
              have ha_in_p2 : a ∈ p₂.support.tail := by
                rw [hp2]; exact SimpleGraph.Walk.start_mem_support _
              have hcat : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hz
              have hnodup : p.support.Nodup := hp.1.support_nodup
              rw [← hcat, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
              exact hnodup.2.2 a ha_in_p1 a ha_in_p2 rfl
            have hpair : ({a, b} : Finset V) ⊆ openNeighborhood T z := by
              intro x hx
              rw [mem_openNeighborhood]
              rcases Finset.mem_insert.1 hx with rfl | hx'
              · exact hza
              · rw [Finset.mem_singleton.1 hx']; exact hzb
            have hge2 : 2 ≤ (openNeighborhood T z).card := by
              simpa [Finset.card_pair hab] using Finset.card_le_card hpair
            omega
  have hlift : ∀ {a b : V} (q : T.Walk a b), (∀ z ∈ q.support, z ∈ Finset.univ \ D) →
      ∃ (ha : a ∈ ((Finset.univ \ D : Finset V) : Set V))
        (hb : b ∈ ((Finset.univ \ D : Finset V) : Set V)),
        (T.induce ((Finset.univ \ D : Finset V) : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | @nil a =>
      intro hmem
      have ha : a ∈ ((Finset.univ \ D : Finset V) : Set V) :=
        Finset.mem_coe.2 (hmem a (SimpleGraph.Walk.start_mem_support _))
      exact ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hab _ ih =>
      intro hmem
      have ha : a ∈ ((Finset.univ \ D : Finset V) : Set V) :=
        Finset.mem_coe.2 (hmem a (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨hb, hc, hreach⟩ := ih fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)
      exact ⟨ha, hc, (SimpleGraph.Adj.reachable
        (show (T.induce ((Finset.univ \ D : Finset V) : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
          hab)).trans hreach⟩
  obtain ⟨_, _, hreach⟩ := hlift p hsupp
  exact hreach

/-- Helper: induced subgraph of `G` on a vertex finset `X`. -/
private def finsetInducedSubgraph (G : SimpleGraph V) (X : Finset V) : G.Subgraph where
  verts := (X : Set V)
  Adj u v := u ∈ X ∧ v ∈ X ∧ G.Adj u v
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- Lemma `lem:con-tree` (`main.tex:905-907`, Kranakis et al. 1997): for every finite tree `T`,
$\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(T)) = \ell(T)$. -/
theorem vcDim_conConcepts_of_isTree [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) :
    (conConcepts T).vcDim = numTreeLeaves T := by
  classical
  apply le_antisymm
  · rw [vcDim_le_iff]
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · let cands : Finset (Finset V) := (conConcepts T).filter fun C ↦ S ⊆ C
      have hcands_ne : cands.Nonempty := by
        refine ⟨Finset.univ, Finset.mem_filter.2 ⟨mem_conConcepts.2 ?_, Finset.subset_univ S⟩⟩
        intro u w
        obtain ⟨p⟩ := hT.connected u.1 w.1
        have hlift : ∀ {a b : V}, T.Walk a b →
            (T.induce ((Finset.univ : Finset V) : Set V)).Walk
              ⟨a, Finset.mem_coe.2 (Finset.mem_univ a)⟩
              ⟨b, Finset.mem_coe.2 (Finset.mem_univ b)⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Walk.nil
          | @cons a b c hab _ ih =>
            exact SimpleGraph.Walk.cons
              (show (T.induce ((Finset.univ : Finset V) : Set V)).Adj
                ⟨a, Finset.mem_coe.2 (Finset.mem_univ a)⟩
                ⟨b, Finset.mem_coe.2 (Finset.mem_univ b)⟩ from hab) ih
        exact ⟨hlift p⟩
      obtain ⟨X, hXcands, hXmin⟩ := Finset.exists_min_image cands Finset.card hcands_ne
      rcases Finset.mem_filter.1 hXcands with ⟨hXcon, hSX⟩
      let T' : T.Subgraph := finsetInducedSubgraph T X
      let _ : Fintype T'.verts := Fintype.ofFinite _
      have hXne : X.Nonempty := hSne.mono hSX
      have hT'_conn : T'.coe.Connected := by
        let _ : Nonempty T'.verts := let ⟨x, hx⟩ := hXne; ⟨⟨x, hx⟩⟩
        refine ⟨fun u w ↦ ?_⟩
        obtain ⟨p⟩ := (mem_conConcepts.1 hXcon)
          ⟨u.1, Finset.mem_coe.1 u.2⟩ ⟨w.1, Finset.mem_coe.1 w.2⟩
        have hlift : ∀ {a b : (X : Set V)}, (T.induce (X : Set V)).Walk a b →
            T'.coe.Walk ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Walk.nil
          | @cons a b c hab _ ih =>
            exact SimpleGraph.Walk.cons ⟨Finset.mem_coe.1 a.2, Finset.mem_coe.1 b.2, hab⟩ ih
        exact ⟨hlift p⟩
      have hT'_tree : T'.coe.IsTree := isTree_of_connected_subgraph_of_isTree hT T' hT'_conn
      have hleaves_sub_S : ∀ u : T'.verts, u ∈ treeLeaves T'.coe → u.1 ∈ S := by
        intro u huleaf
        by_contra huS
        have hconn_erase : IsConnectedSet T (X.erase u.1) := by
          have hdel := isConnectedSet_sdiff_subset_treeLeaves hT'_tree
            (Finset.singleton_subset_iff.2 huleaf)
          intro a b
          have haX : a.1 ∈ X := Finset.mem_of_mem_erase (Finset.mem_coe.1 a.2)
          have haNe : a.1 ≠ u.1 := Finset.ne_of_mem_erase (Finset.mem_coe.1 a.2)
          have hbX : b.1 ∈ X := Finset.mem_of_mem_erase (Finset.mem_coe.1 b.2)
          have hbNe : b.1 ≠ u.1 := Finset.ne_of_mem_erase (Finset.mem_coe.1 b.2)
          have haD : (⟨a.1, haX⟩ : T'.verts) ∈ Finset.univ \ ({u} : Finset T'.verts) :=
            Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h ↦ haNe (congrArg Subtype.val
              (Finset.mem_singleton.1 h))⟩
          have hbD : (⟨b.1, hbX⟩ : T'.verts) ∈ Finset.univ \ ({u} : Finset T'.verts) :=
            Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h ↦ hbNe (congrArg Subtype.val
              (Finset.mem_singleton.1 h))⟩
          obtain ⟨p⟩ := hdel ⟨⟨a.1, haX⟩, haD⟩ ⟨⟨b.1, hbX⟩, hbD⟩
          have hmap : ∀ {x y :
                ((Finset.univ \ ({u} : Finset T'.verts) : Finset T'.verts) : Set T'.verts)},
              (T'.coe.induce _).Walk x y →
              (T.induce ((X.erase u.1 : Finset V) : Set V)).Walk
                ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_erase.2
                  ⟨fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_coe.1 x.2)).2
                    (Finset.mem_singleton.2 (Subtype.ext h)), Finset.mem_coe.1 x.1.2⟩)⟩
                ⟨y.1.1, Finset.mem_coe.2 (Finset.mem_erase.2
                  ⟨fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_coe.1 y.2)).2
                    (Finset.mem_singleton.2 (Subtype.ext h)), Finset.mem_coe.1 y.1.2⟩)⟩ := by
            intro x y q
            induction q with
            | nil => exact SimpleGraph.Walk.nil
            | @cons x y z hxy _ ih =>
              exact SimpleGraph.Walk.cons
                (show (T.induce ((X.erase u.1 : Finset V) : Set V)).Adj
                  ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_erase.2
                    ⟨fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_coe.1 x.2)).2
                      (Finset.mem_singleton.2 (Subtype.ext h)), Finset.mem_coe.1 x.1.2⟩)⟩
                  ⟨y.1.1, Finset.mem_coe.2 (Finset.mem_erase.2
                    ⟨fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_coe.1 y.2)).2
                      (Finset.mem_singleton.2 (Subtype.ext h)), Finset.mem_coe.1 y.1.2⟩)⟩
                  from hxy.2.2) ih
          exact ⟨hmap p⟩
        have hcand' : X.erase u.1 ∈ cands := by
          refine Finset.mem_filter.2 ⟨mem_conConcepts.2 hconn_erase, ?_⟩
          intro s hs
          exact Finset.mem_erase.2 ⟨fun hEq ↦ huS (hEq ▸ hs), hSX hs⟩
        have hle := hXmin (X.erase u.1) hcand'
        have hlt : (X.erase u.1).card < X.card := Finset.card_erase_lt_of_mem (Finset.mem_coe.1 u.2)
        omega
      have hS_sub_leaves : S ⊆ (treeLeaves T'.coe).image Subtype.val := by
        intro w hwS
        have hwX : w ∈ T'.verts := hSX hwS
        by_contra hnot_leaf
        have hwnl : (⟨w, hwX⟩ : T'.verts) ∉ treeLeaves T'.coe := fun h ↦
          hnot_leaf (Finset.mem_image.2 ⟨⟨w, hwX⟩, h, rfl⟩)
        obtain ⟨C, hCcon, hSC⟩ := hS (Finset.erase_subset w S)
        have hC_leaves : ∀ u : T'.verts,
            let _ : Fintype T'.verts := Fintype.ofFinite _
            u ∈ treeLeaves T'.coe → u.1 ∈ C := by
          intro u
          dsimp only
          intro huleaf
          have huS : u.1 ∈ S := hleaves_sub_S u huleaf
          have huw : u.1 ≠ w := fun hEq ↦ hwnl ((Subtype.ext hEq : u = ⟨w, hwX⟩) ▸ huleaf)
          have hu_er : u.1 ∈ S.erase w := Finset.mem_erase.2 ⟨huw, huS⟩
          exact (Finset.mem_inter.1 (hSC.symm ▸ hu_er)).2
        have hwC : w ∈ C := verts_subset_of_leaves_subset_of_isTree hT T' hT'_conn hCcon
          hC_leaves ⟨w, hwX⟩
        have hmem : w ∈ S.erase w := hSC ▸ Finset.mem_inter.2 ⟨hwS, hwC⟩
        exact (Finset.mem_erase.1 hmem).1 rfl
      have h1 : S.card ≤ (treeLeaves T'.coe).card :=
        (Finset.card_le_card hS_sub_leaves).trans Finset.card_image_le
      have h2 : subgraphLeaves T' ≤ numTreeLeaves T := subgraphLeaves_le_of_isTree hT T' hT'_conn
      rw [subgraphLeaves_eq T', numTreeLeaves_eq_card] at h2
      exact h1.trans h2
  · have hshat : (conConcepts T).Shatters (treeLeaves T) := by
      intro S hS
      let D : Finset V := treeLeaves T \ S
      have hD : D ⊆ treeLeaves T := Finset.sdiff_subset
      refine ⟨Finset.univ \ D, mem_conConcepts.2 (isConnectedSet_sdiff_subset_treeLeaves hT hD), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, D]
      constructor
      · rintro ⟨hxL, hnot⟩
        by_contra hxS
        exact hnot ⟨hxL, hxS⟩
      · intro hxS
        exact ⟨hS hxS, fun h ↦ h.2 hxS⟩
    rw [numTreeLeaves_eq_card]
    exact hshat.card_le_vcDim

end TreeDeletingLeaves

section PathAttachmentAndVCD

/-- Attach a simple path `q : G.Walk w z` of length `≥ 1` (with `w ∈ T₀.verts` and all vertices
in `q.support.tail` outside `T₀.verts`) to a tree subgraph `T₀ : G.Subgraph` by iterating
`addLeafSubgraph`. -/
theorem exists_attachPathSubgraph {V : Type*} [Finite V] {G : SimpleGraph V} {T₀ : G.Subgraph}
    (hT₀ : T₀.coe.IsTree) {w z : V} (hw : w ∈ T₀.verts) (q : G.Walk w z)
    (hq : q.IsPath) (hlen : 1 ≤ q.length) (hdisj : ∀ y ∈ q.support.tail, y ∉ T₀.verts) :
    ∃ T₁ : G.Subgraph,
      T₁.coe.IsTree ∧
      T₁.verts = T₀.verts ∪ {y : V | y ∈ q.support} ∧
      (∀ (u : T₀.verts) (hu : u.1 ∈ T₁.verts), u.1 ≠ w →
        let _ : Fintype T₀.verts := Fintype.ofFinite _
        let _ : Fintype T₁.verts := Fintype.ofFinite _
        (openNeighborhood T₁.coe ⟨u.1, hu⟩).card =
          (openNeighborhood T₀.coe u).card) ∧
      (∀ hw₁ : w ∈ T₁.verts,
        let _ : Fintype T₀.verts := Fintype.ofFinite _
        let _ : Fintype T₁.verts := Fintype.ofFinite _
        (openNeighborhood T₁.coe ⟨w, hw₁⟩).card =
          (openNeighborhood T₀.coe ⟨w, hw⟩).card + 1) ∧
      (∀ y ∈ q.support.tail, y ≠ z → ∀ hy : y ∈ T₁.verts,
        let _ : Fintype T₁.verts := Fintype.ofFinite _
        (openNeighborhood T₁.coe ⟨y, hy⟩).card = 2) ∧
      (∀ hz : z ∈ T₁.verts,
        let _ : Fintype T₁.verts := Fintype.ofFinite _
        (openNeighborhood T₁.coe ⟨z, hz⟩).card = 1) := by
  classical
  induction q generalizing T₀ with
  | nil => simp at hlen
  | @cons a b c hab r ih =>
    have hb_not : b ∉ T₀.verts := hdisj b (SimpleGraph.Walk.start_mem_support r)
    let T_step := addLeafSubgraph T₀ hw hab
    have hT_step_tree : T_step.coe.IsTree := isTree_addLeafSubgraph hT₀ hw hb_not hab
    have hverts_step : T_step.verts = insert b T₀.verts := addLeafSubgraph_verts T₀ hw hab
    have hb_step : b ∈ T_step.verts := hverts_step ▸ Set.mem_insert b T₀.verts
    have ha_step : a ∈ T_step.verts := hverts_step ▸ Set.mem_insert_of_mem b hw
    let _ : Fintype T₀.verts := Fintype.ofFinite _
    let _ : Fintype T_step.verts := Fintype.ofFinite _
    let emb : T₀.verts ↪ T_step.verts :=
      ⟨fun x ↦ ⟨x.1, hverts_step ▸ Set.mem_insert_of_mem b x.2⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hdeg_other_step : ∀ (u : T₀.verts) (hu : u.1 ∈ T_step.verts), u.1 ≠ a →
        (openNeighborhood T_step.coe ⟨u.1, hu⟩).card =
          (openNeighborhood T₀.coe u).card := by
      intro u hu hua
      have hN : openNeighborhood T_step.coe (emb u) = (openNeighborhood T₀.coe u).map emb := by
        ext x; rcases x with ⟨x, hx⟩
        rw [mem_openNeighborhood, Finset.mem_map]
        constructor
        · intro h
          have h' := (addLeafSubgraph_adj T₀ hw hab).1 h
          rcases h' with hTadj | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact ⟨⟨x, T₀.edge_vert (T₀.adj_symm hTadj)⟩, mem_openNeighborhood.2 hTadj, rfl⟩
          · exact (hua h1).elim
          · exact (hb_not (h1 ▸ u.2)).elim
        · rintro ⟨⟨x₀, hx₀⟩, hmem, hEq⟩
          cases hEq; exact (addLeafSubgraph_adj T₀ hw hab).2 (Or.inl (mem_openNeighborhood.1 hmem))
      change (openNeighborhood T_step.coe (emb u)).card = _
      rw [hN, Finset.card_map]
    have hdeg_a_step : (openNeighborhood T_step.coe ⟨a, ha_step⟩).card =
        (openNeighborhood T₀.coe ⟨a, hw⟩).card + 1 := by
      have hN : openNeighborhood T_step.coe ⟨a, ha_step⟩ =
          insert ⟨b, hb_step⟩ ((openNeighborhood T₀.coe ⟨a, hw⟩).map emb) := by
        ext x; rcases x with ⟨x, hx⟩
        rw [mem_openNeighborhood, Finset.mem_insert, Finset.mem_map]
        constructor
        · intro h
          have h' := (addLeafSubgraph_adj T₀ hw hab).1 h
          rcases h' with hTadj | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr ⟨⟨x, T₀.edge_vert (T₀.adj_symm hTadj)⟩,
              mem_openNeighborhood.2 hTadj, rfl⟩
          · exact Or.inl (Subtype.ext h2)
          · exact (hb_not (h1 ▸ hw)).elim
        · rintro (hEq | ⟨⟨x₀, hx₀⟩, hmem, hEq⟩)
          · cases hEq; exact (addLeafSubgraph_adj T₀ hw hab).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · cases hEq
            exact (addLeafSubgraph_adj T₀ hw hab).2 (Or.inl (mem_openNeighborhood.1 hmem))
      rw [hN, Finset.card_insert_of_notMem, Finset.card_map]
      intro hmem
      rcases Finset.mem_map.1 hmem with ⟨x, _, hEq⟩
      exact hb_not ((Subtype.mk.inj hEq) ▸ x.2)
    have hdeg_b_step : (openNeighborhood T_step.coe ⟨b, hb_step⟩).card = 1 := by
      have hN : openNeighborhood T_step.coe ⟨b, hb_step⟩ = {⟨a, ha_step⟩} := by
        ext x; rcases x with ⟨x, hx⟩
        rw [mem_openNeighborhood, Finset.mem_singleton]
        constructor
        · intro h
          have h' := (addLeafSubgraph_adj T₀ hw hab).1 h
          rcases h' with hTadj | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact (hb_not (T₀.edge_vert hTadj)).elim
          · change b = a at h1
            exact (hb_not (h1 ▸ hw)).elim
          · exact Subtype.ext h2
        · intro hEq; cases hEq
          exact (addLeafSubgraph_adj T₀ hw hab).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rw [hN]; simp
    cases r with
    | nil =>
      refine ⟨T_step, hT_step_tree, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hverts_step]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (rfl | hxT)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl hxT
        · rintro (hxT | rfl | rfl)
          · exact Or.inr hxT
          · exact Or.inr hw
          · exact Or.inl rfl
      · intro u hu hua
        exact hdeg_other_step u hu hua
      · intro _
        exact hdeg_a_step
      · intro y hy hne _
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hy
        exact (hne hy).elim
      · intro _
        exact hdeg_b_step
    | @cons _ d _ hbd r' =>
      have hr_path : (SimpleGraph.Walk.cons hbd r').IsPath := hq.of_cons
      have hnodup := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      have hnodup2 := hnodup.2
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup2
      have hdisj_r : ∀ y ∈ (SimpleGraph.Walk.cons hbd r').support.tail, y ∉ T_step.verts := by
        intro y hy hyS
        rw [hverts_step] at hyS
        rcases Set.mem_insert_iff.1 hyS with rfl | hyT₀
        · exact hnodup2.1 hy
        · exact hdisj y (List.mem_cons_of_mem _ hy) hyT₀
      obtain ⟨T₁, hT₁_tree, hT₁_verts, hT₁_other, hT₁_b, hT₁_int, hT₁_end⟩ :=
        ih hT_step_tree hb_step hr_path (by simp) hdisj_r
      have hverts_eq : T₁.verts = T₀.verts ∪ {y : V | y ∈ (SimpleGraph.Walk.cons hab
          (SimpleGraph.Walk.cons hbd r')).support} := by
        rw [hT₁_verts, hverts_step]
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq,
          SimpleGraph.Walk.support_cons, List.mem_cons]
        constructor
        · rintro ((rfl | hxT₀) | (rfl | hx))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl hxT₀
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr hx))
        · rintro (hxT₀ | rfl | rfl | hx)
          · exact Or.inl (Or.inr hxT₀)
          · exact Or.inl (Or.inr hw)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr hx)
      refine ⟨T₁, hT₁_tree, hverts_eq, ?_, ?_, ?_, ?_⟩
      · intro u hu hua
        have hub : u.1 ≠ b := fun h ↦ hb_not (h ▸ u.2)
        have hu_step : u.1 ∈ T_step.verts := hverts_step ▸ Set.mem_insert_of_mem b u.2
        have h1 := hT₁_other ⟨u.1, hu_step⟩ hu hub
        have h2 := hdeg_other_step u hu_step hua
        dsimp only at h1 ⊢
        exact h1.trans h2
      · intro ha₁
        have hab_ne : a ≠ b := hab.ne
        have h1 := hT₁_other ⟨a, ha_step⟩ ha₁ hab_ne
        dsimp only at h1 ⊢
        exact h1.trans hdeg_a_step
      · intro y hy hyc hyT₁
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have hb₁ := hT₁_b hyT₁
          dsimp only at hb₁ ⊢
          omega
        · exact hT₁_int y hy' hyc hyT₁
      · intro hc
        exact hT₁_end hc

variable {V : Type*} [Fintype V]

/-- Shattered-set-to-tree lemma: if `S : Finset V` with `v₀ ∈ S` is shattered by `conConcepts G`,
then there exists a tree subgraph `T : G.Subgraph` containing `S` such that every `z ∈ S.erase v₀`
has degree `1` in `T`, and every vertex of `T` outside `S` has degree `≥ 2` in `T`. -/
theorem exists_treeSubgraph_of_shatters_conConcepts [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : (conConcepts G).Shatters S) {v₀ : V} (hv₀ : v₀ ∈ S) :
    ∃ T : G.Subgraph,
      T.coe.IsTree ∧
      v₀ ∈ T.verts ∧
      (∀ z ∈ S.erase v₀, z ∈ T.verts) ∧
      (∀ z : T.verts,
        let _ : Fintype T.verts := Fintype.ofFinite _;
        z.1 ∈ S.erase v₀ → (openNeighborhood T.coe z).card = 1) ∧
      (∀ z : T.verts,
        let _ : Fintype T.verts := Fintype.ofFinite _;
        z.1 ∉ S → 2 ≤ (openNeighborhood T.coe z).card) := by
  classical
  let L : Finset V := S.erase v₀
  suffices h : ∀ A : Finset V, A ⊆ L →
      ∃ T : G.Subgraph,
        T.coe.IsTree ∧
        v₀ ∈ T.verts ∧
        (∀ z ∈ A, z ∈ T.verts) ∧
        (∀ z ∈ L, z ∉ A → z ∉ T.verts) ∧
        (∀ z : T.verts,
          let _ : Fintype T.verts := Fintype.ofFinite _;
          z.1 ∈ A → (openNeighborhood T.coe z).card = 1) ∧
        (∀ z : T.verts,
          let _ : Fintype T.verts := Fintype.ofFinite _;
          z.1 ∉ A → z.1 ≠ v₀ → 2 ≤ (openNeighborhood T.coe z).card) by
    obtain ⟨T, hT, hv₀T, hAT, _, hdeg1, hdeg2⟩ := h L (Finset.Subset.refl L)
    refine ⟨T, hT, hv₀T, hAT, hdeg1, fun z hzS ↦ ?_⟩
    exact hdeg2 z (fun h ↦ hzS (Finset.mem_of_mem_erase h)) (fun h ↦ hzS (h ▸ hv₀))
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    let T0 : G.Subgraph :=
      { verts := {v₀}
        Adj := fun _ _ ↦ False
        adj_sub := False.elim
        edge_vert := False.elim
        symm := ⟨fun _ _ ↦ False.elim⟩ }
    have hT0_tree : T0.coe.IsTree := by
      let _ : Nonempty T0.verts := ⟨⟨v₀, Set.mem_singleton v₀⟩⟩
      refine ⟨⟨fun a b ↦ ?_⟩, fun a p hp ↦ ?_⟩
      · have hEq : a = b := Subtype.ext ((Set.mem_singleton_iff.1 a.2).trans
          (Set.mem_singleton_iff.1 b.2).symm)
        rw [hEq]
      · cases p with
        | nil => exact (hp.ne_nil rfl).elim
        | cons hab _ => exact hab.elim
    refine ⟨T0, hT0_tree, Set.mem_singleton v₀, by simp, ?_, ?_, ?_⟩
    · intro z hzL _ hzT
      exact (Finset.mem_erase.1 hzL).1 (Set.mem_singleton_iff.1 hzT)
    · intro z; dsimp only; intro h; exact (Finset.notMem_empty _ h).elim
    · intro z; dsimp only; intro _ hne; exact (hne (Set.mem_singleton_iff.1 z.2)).elim
  | @insert z A hzA ih =>
    intro hsub
    have hzL : z ∈ L := hsub (Finset.mem_insert_self z A)
    have hAL : A ⊆ L := (Finset.subset_insert z A).trans hsub
    obtain ⟨T₀, hT₀, hv₀T, hAT, hnotA, hdeg1, hdeg2⟩ := ih hAL
    have hzS : z ∈ S := Finset.mem_of_mem_erase hzL
    have hzv₀ : z ≠ v₀ := Finset.ne_of_mem_erase hzL
    have hpair_sub : ({v₀, z} : Finset V) ⊆ S :=
      Finset.insert_subset hv₀ (Finset.singleton_subset_iff.2 hzS)
    obtain ⟨C, hCcon, hSC⟩ := hS hpair_sub
    have hv₀C : v₀ ∈ C := (Finset.mem_inter.1 (hSC.symm ▸ Finset.mem_insert_self v₀ {z})).2
    have hzC : z ∈ C := (Finset.mem_inter.1
      (hSC.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))).2
    have hC_disj : ∀ y ∈ L, y ≠ z → y ∉ C := by
      intro y hyL hyz hyC
      have hyS : y ∈ S := Finset.mem_of_mem_erase hyL
      have hyv₀ : y ≠ v₀ := Finset.ne_of_mem_erase hyL
      have hmem : y ∈ ({v₀, z} : Finset V) := hSC ▸ Finset.mem_inter.2 ⟨hyS, hyC⟩
      rcases Finset.mem_insert.1 hmem with rfl | h2
      · exact hyv₀ rfl
      · exact hyz (Finset.mem_singleton.1 h2)
    obtain ⟨pC⟩ := (mem_conConcepts.1 hCcon) ⟨z, hzC⟩ ⟨v₀, hv₀C⟩
    let p : G.Walk z v₀ := pC.toPath.1.map (SimpleGraph.Embedding.induce (G := G) (C : Set V)).toHom
    have hp_path : p.IsPath :=
      pC.toPath.2.map (SimpleGraph.Embedding.induce (G := G) (C : Set V)).injective
    have hp_subC : ∀ y ∈ p.support, y ∈ C := by
      have hmap_sub : ∀ {a b : (C : Set V)} (q : (G.induce (C : Set V)).Walk a b) (y : V),
          y ∈ (q.map (SimpleGraph.Embedding.induce (G := G) (C : Set V)).toHom).support →
            y ∈ C := by
        intro a b q
        induction q with
        | @nil a =>
          intro y hy
          simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hy
          exact hy ▸ Finset.mem_coe.1 a.2
        | @cons a b c hab q' ih =>
          intro y hy
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact Finset.mem_coe.1 a.2
          · exact ih y hy'
      exact fun y hy ↦ hmap_sub pC.toPath.1 y hy
    -- Extract the shortest prefix of `p` from `z ∉ T₀.verts` to its first hit `w ∈ T₀.verts`.
    have hex_hit : ∀ {a b : V} (q : G.Walk a b), q.IsPath → a ∉ T₀.verts → b ∈ T₀.verts →
        ∃ (w : V) (r : G.Walk a w), w ∈ T₀.verts ∧ r.IsPath ∧ 1 ≤ r.length ∧
          (∀ y ∈ r.support, y ∈ q.support) ∧
          (∀ y ∈ r.support, y ≠ w → y ∉ T₀.verts) := by
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact (ha hb).elim
      | @cons a b c hab q' ihq =>
        intro hq ha hc
        by_cases hb : b ∈ T₀.verts
        · refine ⟨b, SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil, hb, ?_, by simp, ?_, ?_⟩
          · rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [hab.ne]⟩
          · intro y hy
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact SimpleGraph.Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
          · intro y hy hyb
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact ha
            · exact (hyb rfl).elim
        · obtain ⟨w, r, hwT, hr_path, hr_len, hr_sub, hr_out⟩ := ihq hq.of_cons hb hc
          have ha_not_r : a ∉ r.support := fun har ↦ by
            have hnodup := hq.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.1 (hr_sub a har)
          refine ⟨w, SimpleGraph.Walk.cons hab r, hwT, ?_, by simp, ?_, ?_⟩
          · exact (SimpleGraph.Walk.cons_isPath_iff hab r).2 ⟨hr_path, ha_not_r⟩
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | hy'
            · exact SimpleGraph.Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (hr_sub y hy')
          · intro y hy hyw
            rcases List.mem_cons.1 hy with rfl | hy'
            · exact ha
            · exact hr_out y hy' hyw
    obtain ⟨w, r, hwT, hr_path, hr_len, hr_sub, hr_out⟩ :=
      hex_hit p hp_path (hnotA z hzL hzA) hv₀T
    let rrev : G.Walk w z := r.reverse
    have hrrev_path : rrev.IsPath := hr_path.reverse
    have hrrev_len : 1 ≤ rrev.length := by simpa [rrev] using hr_len
    have hrrev_sup : rrev.support = w :: rrev.support.tail := by
      generalize hq : rrev = q
      cases q <;> rfl
    have hrrev_disj : ∀ y ∈ rrev.support.tail, y ∉ T₀.verts := by
      intro y hy
      have hy_in_r : y ∈ r.support := by
        have : y ∈ rrev.support := List.mem_of_mem_tail hy
        simpa [rrev, SimpleGraph.Walk.support_reverse] using this
      have hy_ne_w : y ≠ w := by
        intro hEq
        subst hEq
        have hnodup := hrrev_path.support_nodup
        rw [hrrev_sup, List.nodup_cons] at hnodup
        exact hnodup.1 hy
      exact hr_out y hy_in_r hy_ne_w
    obtain ⟨T₁, hT₁_tree, hT₁_verts, hT₁_other, hT₁_w, hT₁_int, hT₁_end⟩ :=
      exists_attachPathSubgraph hT₀ hwT rrev hrrev_path hrrev_len hrrev_disj
    have hw_not_A : w ∉ A := by
      intro hwA
      have hwL : w ∈ L := hAL hwA
      have hwz : w ≠ z := fun h ↦ hzA (h ▸ hwA)
      exact hC_disj w hwL hwz (hp_subC w (hr_sub w (SimpleGraph.Walk.end_mem_support r)))
    have hverts_sub : ∀ y ∈ T₁.verts, y ∈ T₀.verts ∨ y ∈ C := by
      intro y hy
      rw [hT₁_verts] at hy
      rcases hy with hyT₀ | hyr
      · exact Or.inl hyT₀
      · right
        have hy_in_r : y ∈ r.support := by simpa [rrev, SimpleGraph.Walk.support_reverse] using hyr
        exact hp_subC y (hr_sub y hy_in_r)
    refine ⟨T₁, hT₁_tree, hT₁_verts ▸ Set.mem_union_left _ hv₀T, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxA
      · rw [hT₁_verts]; exact Set.mem_union_right _ (SimpleGraph.Walk.end_mem_support rrev)
      · rw [hT₁_verts]; exact Set.mem_union_left _ (hAT x hxA)
    · intro x hxL hxnot hxT₁
      have hxz : x ≠ z := fun h ↦ hxnot (h ▸ Finset.mem_insert_self z A)
      have hxA : x ∉ A := fun h ↦ hxnot (Finset.mem_insert_of_mem h)
      rcases hverts_sub x hxT₁ with hxT₀ | hxC
      · exact hnotA x hxL hxA hxT₀
      · exact hC_disj x hxL hxz hxC
    · intro x
      dsimp only
      intro hx
      rcases Finset.mem_insert.1 hx with hxz | hxA
      · have hxEq : x = ⟨z, hxz ▸ x.2⟩ := Subtype.ext hxz
        rw [hxEq]
        exact hT₁_end (hxz ▸ x.2)
      · have hxT₀ : x.1 ∈ T₀.verts := hAT x.1 hxA
        have hxw : x.1 ≠ w := fun h ↦ hw_not_A (h ▸ hxA)
        have h1 := hT₁_other ⟨x.1, hxT₀⟩ x.2 hxw
        have h2 := hdeg1 ⟨x.1, hxT₀⟩ hxA
        dsimp only at h1 h2
        exact h1.trans h2
    · intro x
      dsimp only
      intro hxnot hxv₀
      have hxz : x.1 ≠ z := fun h ↦ hxnot (h ▸ Finset.mem_insert_self z A)
      have hxA : x.1 ∉ A := fun h ↦ hxnot (Finset.mem_insert_of_mem h)
      by_cases hxT₀ : x.1 ∈ T₀.verts
      · by_cases hxw : x.1 = w
        · have hxEq : x = ⟨w, hT₁_verts ▸ Set.mem_union_left _ hwT⟩ := Subtype.ext hxw
          rw [hxEq]
          have h1 := hT₁_w (hT₁_verts ▸ Set.mem_union_left _ hwT)
          have h2 := hdeg2 ⟨w, hwT⟩ hw_not_A (hxw ▸ hxv₀)
          dsimp only at h1 h2
          omega
        · have h1 := hT₁_other ⟨x.1, hxT₀⟩ x.2 hxw
          have h2 := hdeg2 ⟨x.1, hxT₀⟩ hxA hxv₀
          exact Eq.subst (motive := fun n ↦ 2 ≤ n) h1.symm h2
      · have hxr : x.1 ∈ rrev.support := by
          have hx' : x.1 ∈ T₀.verts ∪ {y : V | y ∈ rrev.support} := hT₁_verts ▸ x.2
          exact hx'.resolve_left hxT₀
        have hxtail : x.1 ∈ rrev.support.tail := by
          rw [hrrev_sup, List.mem_cons] at hxr
          exact hxr.resolve_left (fun h ↦ hxT₀ (h ▸ hwT))
        exact le_of_eq (hT₁_int x.1 hxtail hxz x.2).symm

/-- Lower bound of Theorem `th:con-vcd` (`main.tex:909-911`): for any connected graph `G`,
$\ell(G) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G))$. -/
theorem maxLeafConnected_le_vcDim_conConcepts [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) : maxLeafConnected G ≤ (conConcepts G).vcDim := by
  obtain ⟨T, hTG, hT, hleaves⟩ := exists_spanningTree_numTreeLeaves_eq hG
  rw [← hleaves, ← vcDim_conConcepts_of_isTree hT]
  exact Finset.vcDim_mono (conConcepts_mono hTG)

/-- Upper bound of Theorem `th:con-vcd` (`main.tex:909-911`): for any connected graph `G`,
$\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$. -/
theorem vcDim_conConcepts_le_maxLeafConnected_add_one [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) : (conConcepts G).vcDim ≤ maxLeafConnected G + 1 := by
  classical
  rw [vcDim_le_iff]
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  · obtain ⟨T, hT, _, hLT, hdeg1, _⟩ := exists_treeSubgraph_of_shatters_conConcepts hS hv₀
    let _ : Fintype T.verts := Fintype.ofFinite _
    have hLsub : S.erase v₀ ⊆ (treeLeaves T.coe).image Subtype.val := by
      intro z hz
      have hzT : z ∈ T.verts := hLT z hz
      refine Finset.mem_image.2 ⟨⟨z, hzT⟩, mem_treeLeaves_iff_card.2 ?_, rfl⟩
      have h1 := hdeg1 ⟨z, hzT⟩ hz
      omega
    have hcardL : (S.erase v₀).card ≤ subgraphLeaves T := by
      rw [subgraphLeaves_eq T, numTreeLeaves_eq_card]
      exact (Finset.card_le_card hLsub).trans Finset.card_image_le
    obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
      exists_spanningTree_extending_tree_leaves_ge hG T hT
    have hstar_le : numTreeLeaves Tstar ≤ maxLeafConnected G :=
      numTreeLeaves_le_maxLeafConnected hle hstar
    have hcard_er : (S.erase v₀).card + 1 = S.card := by
      rw [Finset.card_erase_of_mem hv₀]
      have := Finset.card_pos.2 ⟨v₀, hv₀⟩
      omega
    omega

/-- Corollary to Theorem `th:con-vcd` (`main.tex:913-922`): for any finite graph `G`,
$\ell(G) \le \mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$. -/
theorem maxLeafParam_le_vcDim_conConcepts [DecidableEq V] (G : SimpleGraph V) :
    maxLeafParam G ≤ (conConcepts G).vcDim := by
  classical
  rw [maxLeafParam_le_iff]
  intro c
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype c.supp := Fintype.ofFinite _
  have h1 : @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph ≤
      (conConcepts c.toSimpleGraph).vcDim :=
    maxLeafConnected_le_vcDim_conConcepts c.connected_toSimpleGraph
  have h2 := vcDim_conConcepts_eq_sup_components G
  dsimp only at h2
  rw [h2]
  exact h1.trans (Finset.le_sup (f := fun c' : G.ConnectedComponent ↦
    let _ : Fintype c'.supp := Fintype.ofFinite _
    (conConcepts c'.toSimpleGraph).vcDim) (Finset.mem_univ c))

/-- Upper bound of the Corollary to Theorem `th:con-vcd` (`main.tex:913-922`): for any finite
graph `G`, $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$. -/
theorem vcDim_conConcepts_le_maxLeafParam_add_one [DecidableEq V] (G : SimpleGraph V) :
    (conConcepts G).vcDim ≤ maxLeafParam G + 1 := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have h2 := vcDim_conConcepts_eq_sup_components G
  dsimp only at h2
  rw [h2]
  refine Finset.sup_le fun c _ ↦ ?_
  let _ : Fintype c.supp := Fintype.ofFinite _
  have h1 := vcDim_conConcepts_le_maxLeafConnected_add_one c.connected_toSimpleGraph
  have hle := maxLeafConnected_component_le_maxLeafParam c (inst := Fintype.ofFinite _)
  omega

end PathAttachmentAndVCD

section TheoremConRTD

variable {V : Type*} [Fintype V]

/-- Theorem `th:con-rtd`(1) (`main.tex:929-930`): for every finite tree `T`,
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(T)) = \ell(T)$. -/
theorem rtd_conConcepts_of_isTree {T : SimpleGraph V} (hT : T.IsTree) :
    rtd (conConcepts T) = numTreeLeaves T := by
  classical
  apply le_antisymm
  · let r : Finset V → Finset V → Prop := fun a b ↦ b ⊂ a
    have hr : IsPreferenceRel (conConcepts T) r :=
      ⟨fun _ _ h ↦ h.ne rfl, fun _ _ _ _ _ _ hab hbc ↦ hbc.trans hab⟩
    let Tmap : Finset V → Finset V := fun X ↦
      if X.Nonempty then
        let T' := finsetInducedSubgraph T X
        let _ : Fintype T'.verts := Fintype.ofFinite _
        (treeLeaves T'.coe).image Subtype.val
      else ∅
    have hconn_ind : ∀ {X : Finset V}, X ∈ conConcepts T → X.Nonempty →
        (finsetInducedSubgraph T X).coe.Connected := by
      intro X hX hne
      let T' := finsetInducedSubgraph T X
      let _ : Nonempty T'.verts := let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
      refine ⟨fun u w ↦ ?_⟩
      obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨u.1, Finset.mem_coe.1 u.2⟩ ⟨w.1, Finset.mem_coe.1 w.2⟩
      have hlift : ∀ {a b : (X : Set V)}, (T.induce (X : Set V)).Walk a b →
          T'.coe.Walk ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Walk.nil
        | @cons a b c hab _ ih =>
          exact SimpleGraph.Walk.cons ⟨Finset.mem_coe.1 a.2, Finset.mem_coe.1 b.2, hab⟩ ih
      exact ⟨hlift p⟩
    have hpb : IsPBTeacher (conConcepts T) Tmap r := by
      refine ⟨hr, fun X hX C hC hne hnr ↦ ?_⟩
      rcases X.eq_empty_or_nonempty with rfl | hXne
      · exact (hnr (Finset.ssubset_iff_subset_ne.2 ⟨Finset.empty_subset C, hne.symm⟩)).elim
      · by_contra hno
        push Not at hno
        let T' := finsetInducedSubgraph T X
        let _ : Fintype T'.verts := Fintype.ofFinite _
        have hTmapX : Tmap X = (treeLeaves T'.coe).image Subtype.val := by
          simp only [Tmap, hXne, ↓reduceIte]; rfl
        have hleaves_C : ∀ u : T'.verts,
            let _ : Fintype T'.verts := Fintype.ofFinite _
            u ∈ treeLeaves T'.coe → u.1 ∈ C := by
          intro u
          dsimp only
          intro huleaf
          have huT : u.1 ∈ Tmap X := by
            rw [hTmapX]
            exact Finset.mem_image.2 ⟨u, huleaf, rfl⟩
          exact (hno u.1 huT).to_iff.mp (Finset.mem_coe.1 u.2)
        have hXC : X ⊆ C := fun x hxX ↦
          verts_subset_of_leaves_subset_of_isTree hT T' (hconn_ind hX hXne) hC hleaves_C ⟨x, hxX⟩
        exact hnr (Finset.ssubset_iff_subset_ne.2 ⟨hXC, hne.symm⟩)
    refine rtd_le_of_isPBTeacher hpb fun X hX ↦ ?_
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · simp [Tmap]
    · simp only [Tmap, hXne, ↓reduceIte]
      let T' := finsetInducedSubgraph T X
      let _ : Fintype T'.verts := Fintype.ofFinite _
      have h1 : ((treeLeaves T'.coe).image Subtype.val).card ≤ (treeLeaves T'.coe).card :=
        Finset.card_image_le
      have h2 : subgraphLeaves T' ≤ numTreeLeaves T :=
        subgraphLeaves_le_of_isTree hT T' (hconn_ind hX hXne)
      rw [subgraphLeaves_eq T', numTreeLeaves_eq_card] at h2
      exact h1.trans h2
  · let X₀ : Finset V := Finset.univ \ treeLeaves T
    let C₀ : Finset (Finset V) := (treeLeaves T).powerset.image fun L ↦ X₀ ∪ L
    have hsub : C₀ ⊆ conConcepts T := by
      intro C hC
      rcases Finset.mem_image.1 hC with ⟨L, hL, rfl⟩
      have hEq : X₀ ∪ L = Finset.univ \ (treeLeaves T \ L) := by
        ext x
        simp only [X₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        have hLsub : L ⊆ treeLeaves T := Finset.mem_powerset.1 hL
        constructor
        · rintro (hnl | hxL)
          · exact fun h ↦ hnl h.1
          · exact fun h ↦ h.2 hxL
        · intro hnot
          by_cases hxL : x ∈ treeLeaves T
          · right; by_contra hx; exact hnot ⟨hxL, hx⟩
          · left; exact hxL
      rw [hEq]
      exact mem_conConcepts.2 (isConnectedSet_sdiff_subset_treeLeaves hT Finset.sdiff_subset)
    have hdisj : Disjoint X₀ (treeLeaves T) := Finset.sdiff_disjoint
    have htd : tdMin C₀ = numTreeLeaves T := by
      rw [tdMin_shifted_powerset hdisj, numTreeLeaves_eq_card]
    rw [← htd]
    exact tdMin_le_rtd_of_subset hsub

/-- Theorem `th:con-rtd`(2) (`main.tex:931-932`): for every connected graph `G`,
$\ell(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G))$. -/
theorem maxLeafConnected_le_rtd_conConcepts {G : SimpleGraph V} (hG : G.Connected) :
    maxLeafConnected G ≤ rtd (conConcepts G) := by
  obtain ⟨T, hTG, hT, hleaves⟩ := exists_spanningTree_numTreeLeaves_eq hG
  rw [← hleaves, ← rtd_conConcepts_of_isTree hT]
  exact rtd_mono (conConcepts_mono hTG)

/-- Lower bound of Theorem `th:con-rtd`(3) (`main.tex:933-934`): for every finite graph `G`,
$\ell(G) \le \mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G))$. -/
theorem maxLeafParam_le_rtd_conConcepts (G : SimpleGraph V) :
    maxLeafParam G ≤ rtd (conConcepts G) := by
  classical
  rw [maxLeafParam_le_iff]
  intro c
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype c.supp := Fintype.ofFinite _
  have h1 : @maxLeafConnected c.supp (Fintype.ofFinite _) c.toSimpleGraph ≤
      rtd (conConcepts c.toSimpleGraph) :=
    maxLeafConnected_le_rtd_conConcepts c.connected_toSimpleGraph
  have h2 := sup_rtd_components_le_rtd_conConcepts G
  dsimp only at h2
  exact (h1.trans (Finset.le_sup (f := fun c' : G.ConnectedComponent ↦
    let _ : Fintype c'.supp := Fintype.ofFinite _
    rtd (conConcepts c'.toSimpleGraph)) (Finset.mem_univ c))).trans h2

/-- Upper bound of Theorem `th:con-rtd`(3) (`main.tex:933-934`): for every finite graph `G`,
$\mathrm{RTD}(\mathcal{C}_{\mathrm{con}}(G)) \le \ell(G) + 1$. -/
theorem rtd_conConcepts_le_maxLeafParam_add_one (G : SimpleGraph V) :
    rtd (conConcepts G) ≤ maxLeafParam G + 1 := by
  classical
  let r : Finset V → Finset V → Prop := fun a b ↦
    (a.Nonempty ∧ b = ∅) ∨ (a.Nonempty ∧ b.Nonempty ∧ a ⊂ b)
  have hr : IsPreferenceRel (conConcepts G) r := by
    refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
    · rcases hrc with ⟨hne, rfl⟩ | ⟨_, _, hlt⟩
      · exact (Finset.not_nonempty_empty hne).elim
      · exact hlt.ne rfl
    · rcases hab with ⟨_, rfl⟩ | ⟨ha, _, hab'⟩
      · rcases hbc with ⟨hb, _⟩ | ⟨hb, _, _⟩
        · exact (Finset.not_nonempty_empty hb).elim
        · exact (Finset.not_nonempty_empty hb).elim
      · rcases hbc with ⟨_, rfl⟩ | ⟨_, hc, hbc'⟩
        · exact Or.inl ⟨ha, rfl⟩
        · exact Or.inr ⟨ha, hc, hab'.trans hbc'⟩
  let T : Finset V → Finset V := fun X ↦
    if h : X.Nonempty then insert h.choose (setOpenNeighborhood G X) else ∅
  have hpb : IsPBTeacher (conConcepts G) T r := by
    refine ⟨hr, fun X hX C hC hne hnr ↦ ?_⟩
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · rcases C.eq_empty_or_nonempty with rfl | hCne
      · exact (hne rfl).elim
      · exact (hnr (Or.inl ⟨hCne, rfl⟩)).elim
    · have hTX : T X = insert hXne.choose (setOpenNeighborhood G X) := by
        simp only [T, hXne, ↓reduceDIte]
      rw [hTX]
      by_contra hno
      push Not at hno
      have huX : hXne.choose ∈ X := hXne.choose_spec
      have huC : hXne.choose ∈ C := (hno _ (Finset.mem_insert_self _ _)).to_iff.mp huX
      have hdisj : Disjoint C (setOpenNeighborhood G X) := by
        rw [Finset.disjoint_left]
        intro y hyC hyN
        have hyX : y ∈ X := (hno y (Finset.mem_insert_of_mem hyN)).to_iff.mpr hyC
        exact (mem_setOpenNeighborhood.1 hyN).1 hyX
      have hsub : C ⊆ X :=
        subset_of_isConnectedSet_of_disjoint_setOpenNeighborhood (mem_conConcepts.1 hC) huX huC
          hdisj
      exact hnr (Or.inr ⟨⟨hXne.choose, huC⟩, hXne, Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩⟩)
  refine rtd_le_of_isPBTeacher hpb fun X hX ↦ ?_
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp [T]
  · have hTX : T X = insert hXne.choose (setOpenNeighborhood G X) := by
      simp only [T, hXne, ↓reduceDIte]
    rw [hTX]
    have hcard_ins : (insert hXne.choose (setOpenNeighborhood G X)).card ≤
        (setOpenNeighborhood G X).card + 1 := Finset.card_insert_le _ _
    -- Lift `X` into its connected component `c` to bound `|N_G^o(X)| ≤ ℓ(G_c) ≤ ℓ(G)`.
    let c : G.ConnectedComponent := G.connectedComponentMk hXne.choose
    let _ : Fintype c.supp := Fintype.ofFinite _
    have hXc : (X : Set V) ⊆ c.supp := by
      intro x hx
      change G.connectedComponentMk x = G.connectedComponentMk hXne.choose
      obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨x, hx⟩ ⟨hXne.choose, hXne.choose_spec⟩
      exact SimpleGraph.ConnectedComponent.eq.2 ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    let Y : Finset c.supp := Finset.univ.filter fun y ↦ y.1 ∈ X
    have hYmap : Y.map ⟨Subtype.val, Subtype.val_injective⟩ = X := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (Finset.mem_filter.1 hy).2
      · intro hx; exact ⟨⟨x, hXc hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
    have hYcon : Y ∈ conConcepts c.toSimpleGraph := by
      rw [mem_conConcepts]
      intro a b
      have haX : a.1.1 ∈ X := (Finset.mem_filter.1 (Finset.mem_coe.1 a.2)).2
      have hbX : b.1.1 ∈ X := (Finset.mem_filter.1 (Finset.mem_coe.1 b.2)).2
      obtain ⟨p⟩ := (mem_conConcepts.1 hX) ⟨a.1.1, haX⟩ ⟨b.1.1, hbX⟩
      have hlift : ∀ {u w : (X : Set V)}, (G.induce (X : Set V)).Walk u w →
          (c.toSimpleGraph.induce (Y : Set c.supp)).Walk
            ⟨⟨u.1, hXc u.2⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩)⟩
            ⟨⟨w.1, hXc w.2⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, w.2⟩)⟩ := by
        intro u w q
        induction q with
        | nil => exact SimpleGraph.Walk.nil
        | @cons u v w huv _ ih =>
          exact SimpleGraph.Walk.cons
            (show (c.toSimpleGraph.induce (Y : Set c.supp)).Adj
              ⟨⟨u.1, hXc u.2⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2⟩)⟩
              ⟨⟨v.1, hXc v.2⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩)⟩
              from (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c (hXc u.2) (hXc v.2)).2 huv)
            ih
      exact ⟨hlift p⟩
    have hopen_eq : (setOpenNeighborhood c.toSimpleGraph Y).map
        ⟨Subtype.val, Subtype.val_injective⟩ = setOpenNeighborhood G X := by
      ext z
      rw [Finset.mem_map, mem_setOpenNeighborhood]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hyY, x, hxY, hxy⟩ := mem_setOpenNeighborhood.1 hy
        refine ⟨fun hyX ↦ hyY (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyX⟩),
          x.1, (Finset.mem_filter.1 hxY).2,
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c x.2 y.2).1 hxy⟩
      · rintro ⟨hzX, x, hxX, hxz⟩
        have hzc : z ∈ c.supp := by
          change G.connectedComponentMk z = c
          have hxc : G.connectedComponentMk x = c := hXc hxX
          rw [← hxc]
          exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable hxz.symm)
        refine ⟨⟨z, hzc⟩, mem_setOpenNeighborhood.2 ?_, rfl⟩
        refine ⟨fun hzY ↦ hzX (Finset.mem_filter.1 hzY).2,
          ⟨x, hXc hxX⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxX⟩,
          (SimpleGraph.ConnectedComponent.toSimpleGraph_adj c (hXc hxX) hzc).2 hxz⟩
    have hopen_le : (setOpenNeighborhood G X).card ≤ maxLeafParam G := by
      rw [← hopen_eq, Finset.card_map]
      exact (card_setOpenNeighborhood_le_maxLeafConnected c.connected_toSimpleGraph hYcon).trans
        (maxLeafConnected_component_le_maxLeafParam c (inst := Fintype.ofFinite _))
    omega

end TheoremConRTD

section LemmaConVCD

variable {V : Type*} [Fintype V]

/-- Claim in the proof of Lemma `lem:con-vcd` (`main.tex:1026-1049`): if `T : G.Subgraph` is a
tree with `k = subgraphLeaves T` leaves and an interior vertex `u` such that every pair of
distinct leaves of `T` can be connected by a walk in `G` avoiding `u` and all other leaves of
`T`, then `k + 1 ≤ (conConcepts G).vcDim`. -/
theorem vcDim_conConcepts_ge_of_tree_leaf_paths [DecidableEq V] {G : SimpleGraph V}
    (T : G.Subgraph) (hT : T.coe.IsTree) (u : T.verts)
    (hu_int : let _ : Fintype T.verts := Fintype.ofFinite _; u ∉ treeLeaves T.coe)
    (hpaths : ∀ v w : T.verts,
      let _ : Fintype T.verts := Fintype.ofFinite _;
      v ∈ treeLeaves T.coe → w ∈ treeLeaves T.coe → v ≠ w →
      ∃ p : G.Walk v.1 w.1,
        u.1 ∉ p.support ∧
        ∀ z : T.verts, z ∈ treeLeaves T.coe → z ≠ v → z ≠ w → z.1 ∉ p.support) :
    subgraphLeaves T + 1 ≤ (conConcepts G).vcDim := by
  classical
  let _ : Fintype T.verts := Fintype.ofFinite _
  let L : Finset V := (treeLeaves T.coe).image Subtype.val
  have hu_not_L : u.1 ∉ L := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨z, hz, hzu⟩
    exact hu_int (Subtype.ext hzu ▸ hz)
  have hLcard : L.card = subgraphLeaves T := by
    rw [subgraphLeaves_eq T, numTreeLeaves_eq_card]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hshat : (conConcepts G).Shatters (insert u.1 L) := by
    intro A hA
    by_cases huA : u.1 ∈ A
    · let S : Finset V := A.erase u.1
      have hSL : S ⊆ L := by
        intro x hx
        have hxA := hA (Finset.mem_of_mem_erase hx)
        exact (Finset.mem_insert.1 hxA).resolve_left (Finset.ne_of_mem_erase hx)
      let D : Finset T.verts := (treeLeaves T.coe).filter fun z ↦ z.1 ∉ S
      have hdel := isConnectedSet_sdiff_subset_treeLeaves hT
        (Finset.filter_subset (fun z : T.verts ↦ z.1 ∉ S) (treeLeaves T.coe))
      let X' : Finset V := (Finset.univ \ D).image Subtype.val
      have hX'con : X' ∈ conConcepts G := by
        rw [mem_conConcepts]
        intro a b
        rcases Finset.mem_image.1 (Finset.mem_coe.1 a.2) with ⟨a', ha', haEq⟩
        rcases Finset.mem_image.1 (Finset.mem_coe.1 b.2) with ⟨b', hb', hbEq⟩
        obtain ⟨p⟩ := hdel ⟨a', ha'⟩ ⟨b', hb'⟩
        have hmap : ∀ {x y : ((Finset.univ \ D : Finset T.verts) : Set T.verts)},
            (T.coe.induce _).Walk x y →
            (G.induce (X' : Set V)).Walk
              ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 x.2))⟩
              ⟨y.1.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 y.2))⟩ := by
          intro x y q
          induction q with
          | nil => exact SimpleGraph.Walk.nil
          | @cons x y z hxy _ ih =>
            exact SimpleGraph.Walk.cons
              (show (G.induce (X' : Set V)).Adj
                ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 x.2))⟩
                ⟨y.1.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 y.2))⟩
                from T.adj_sub hxy) ih
        have haSub : a = ⟨a'.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha')⟩ :=
          Subtype.ext haEq.symm
        have hbSub : b = ⟨b'.1, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hb')⟩ :=
          Subtype.ext hbEq.symm
        rw [haSub, hbSub]
        exact ⟨hmap p⟩
      refine ⟨X', hX'con, ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, X', Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and, D, Finset.mem_filter]
      constructor
      · rintro ⟨hx1 | hxL, z, hznot, hEq⟩
        · exact hx1 ▸ huA
        · rcases Finset.mem_image.1 hxL with ⟨z', hz'L, hz'Eq⟩
          have hzz' : z' = z := Subtype.ext (hz'Eq.trans hEq.symm)
          subst hzz'
          have hzS : z'.1 ∈ S := by
            by_contra h
            exact hznot ⟨hz'L, h⟩
          exact hEq ▸ Finset.mem_of_mem_erase hzS
      · intro hxA
        by_cases hxu : x = u.1
        · subst hxu
          exact ⟨Or.inl rfl, u, fun h ↦ hu_int h.1, rfl⟩
        · have hxS : x ∈ S := Finset.mem_erase.2 ⟨hxu, hxA⟩
          have hxL : x ∈ L := hSL hxS
          rcases Finset.mem_image.1 hxL with ⟨z, hzL, rfl⟩
          exact ⟨Or.inr hxL, z, fun h ↦ h.2 hxS, rfl⟩
    · have hAL : A ⊆ L := by
        intro x hx
        exact (Finset.mem_insert.1 (hA hx)).resolve_left (fun h ↦ huA (h ▸ hx))
      rcases A.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀A⟩
      · exact ⟨∅, empty_mem_conConcepts G, by simp⟩
      · rcases Finset.mem_image.1 (hAL hv₀A) with ⟨v₀T, hv₀L, rfl⟩
        have hex_p : ∀ w ∈ A, ∃ p : G.Walk v₀T.1 w,
            u.1 ∉ p.support ∧
            ∀ z : T.verts, z ∈ treeLeaves T.coe → z.1 ≠ v₀T.1 → z.1 ≠ w → z.1 ∉ p.support := by
          intro w hwA
          by_cases hwv : w = v₀T.1
          · subst hwv
            refine ⟨SimpleGraph.Walk.nil, ?_, ?_⟩
            · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
              intro h; exact hu_not_L (h ▸ hAL hv₀A)
            · intro z _ hzv _; simp [hzv]
          · rcases Finset.mem_image.1 (hAL hwA) with ⟨wT, hwL, rfl⟩
            have hne : v₀T ≠ wT := fun h ↦ hwv (congrArg Subtype.val h).symm
            obtain ⟨p, hu_not, hother⟩ := hpaths v₀T wT hv₀L hwL hne
            exact ⟨p, hu_not, fun z hzL hzv hzw ↦
              hother z hzL (fun h ↦ hzv (congrArg Subtype.val h))
                (fun h ↦ hzw (congrArg Subtype.val h))⟩
        choose pW hpW_u hpW_other using hex_p
        let X : Finset V := A.biUnion fun w ↦ if h : w ∈ A then (pW w h).support.toFinset else ∅
        have hXcon : X ∈ conConcepts G := by
          rw [mem_conConcepts]
          have hv₀X : v₀T.1 ∈ X := Finset.mem_biUnion.2 ⟨v₀T.1, hv₀A, by
            simp only [hv₀A, ↓reduceDIte, List.mem_toFinset]
            exact SimpleGraph.Walk.start_mem_support _⟩
          have hreach_v₀ : ∀ x : (X : Set V),
              (G.induce (X : Set V)).Reachable ⟨v₀T.1, hv₀X⟩ x := by
            intro x
            rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 x.2) with ⟨w, hwA, hxw⟩
            simp only [hwA, ↓reduceDIte, List.mem_toFinset] at hxw
            let q := (pW w hwA).takeUntil x.1 hxw
            have hq_sub : ∀ y ∈ q.support, y ∈ X := fun y hy ↦ by
              refine Finset.mem_biUnion.2 ⟨w, hwA, ?_⟩
              simp only [hwA, ↓reduceDIte, List.mem_toFinset]
              exact SimpleGraph.Walk.support_takeUntil_subset_support _ _ hy
            have hlift : ∀ {a b : V} (r : G.Walk a b), (∀ y ∈ r.support, y ∈ X) →
                ∃ (ha : a ∈ (X : Set V)) (hb : b ∈ (X : Set V)),
                  (G.induce (X : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
              intro a b r
              induction r with
              | @nil a =>
                intro hm
                have ha : a ∈ X := hm a (SimpleGraph.Walk.start_mem_support _)
                exact ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
              | @cons a b c hab _ ih =>
                intro hm
                have ha : a ∈ X := hm a (SimpleGraph.Walk.start_mem_support _)
                obtain ⟨hb, hc, hr⟩ := ih fun y hy ↦ hm y (List.mem_cons_of_mem _ hy)
                exact ⟨ha, hc, (SimpleGraph.Adj.reachable
                  (show (G.induce (X : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).trans hr⟩
            obtain ⟨_, _, hr⟩ := hlift q hq_sub
            exact hr
          intro a b
          exact (hreach_v₀ a).symm.trans (hreach_v₀ b)
        refine ⟨X, hXcon, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxL, hxX⟩
          · rcases Finset.mem_biUnion.1 hxX with ⟨w, hwA, hxu⟩
            simp only [hwA, ↓reduceDIte, List.mem_toFinset] at hxu
            exact (hpW_u w hwA hxu).elim
          · rcases Finset.mem_image.1 hxL with ⟨z, hzL, rfl⟩
            rcases Finset.mem_biUnion.1 hxX with ⟨w, hwA, hxz⟩
            simp only [hwA, ↓reduceDIte, List.mem_toFinset] at hxz
            by_cases h1 : z.1 = v₀T.1
            · exact h1 ▸ hv₀A
            · by_cases h2 : z.1 = w
              · exact h2 ▸ hwA
              · exact (hpW_other w hwA z hzL h1 h2 hxz).elim
        · intro hxA
          refine ⟨Or.inr (hAL hxA), Finset.mem_biUnion.2 ⟨x, hxA, ?_⟩⟩
          simp only [hxA, ↓reduceDIte, List.mem_toFinset]
          exact SimpleGraph.Walk.end_mem_support _
  have hcard : (insert u.1 L).card = subgraphLeaves T + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_L, hLcard]
  simpa [hcard] using hshat.card_le_vcDim

/-- Implication (1) $\implies$ (2) of Lemma `lem:con-vcd` (`main.tex:1005-1013`): any maximum-leaf
spanning tree `T*` with the leaf-path property directly yields a tree subgraph `T ≤ G` with
`subgraphLeaves T = maxLeafConnected G` and the same property. -/
theorem exists_tree_leaf_paths_of_spanningTree {G : SimpleGraph V}
    (Tstar : SimpleGraph V) (hTG : Tstar ≤ G) (hT : Tstar.IsTree)
    (hleaves : numTreeLeaves Tstar = maxLeafConnected G)
    (u : V) (hu_int : u ∉ treeLeaves Tstar)
    (hpaths : ∀ v w : V, v ∈ treeLeaves Tstar → w ∈ treeLeaves Tstar → v ≠ w →
      ∃ p : G.Walk v w, u ∉ p.support ∧
        ∀ z ∈ treeLeaves Tstar, z ≠ v → z ≠ w → z ∉ p.support) :
    ∃ (T : G.Subgraph) (u' : T.verts),
      T.coe.IsTree ∧
      subgraphLeaves T = maxLeafConnected G ∧
      (let _ : Fintype T.verts := Fintype.ofFinite _; u' ∉ treeLeaves T.coe) ∧
      (∀ v w : T.verts,
        let _ : Fintype T.verts := Fintype.ofFinite _;
        v ∈ treeLeaves T.coe → w ∈ treeLeaves T.coe → v ≠ w →
        ∃ p : G.Walk v.1 w.1, u'.1 ∉ p.support ∧
          ∀ z : T.verts, z ∈ treeLeaves T.coe → z ≠ v → z ≠ w → z.1 ∉ p.support) := by
  classical
  let T : G.Subgraph :=
    { verts := Set.univ
      Adj := Tstar.Adj
      adj_sub := fun h ↦ hTG h
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  let _ : Fintype T.verts := Fintype.ofFinite _
  let e : T.coe ≃g Tstar :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hleaf_iff : ∀ z : T.verts, z ∈ treeLeaves T.coe ↔ z.1 ∈ treeLeaves Tstar := by
    intro z
    rw [mem_treeLeaves_iff_card, mem_treeLeaves_iff_card]
    have hN : (openNeighborhood T.coe z).map e.toEquiv.toEmbedding =
        openNeighborhood Tstar z.1 := by
      ext y
      rw [Finset.mem_map, mem_openNeighborhood]
      refine ⟨fun ⟨a, ha, hEq⟩ ↦ ?_,
        fun h ↦ ⟨⟨y, Set.mem_univ y⟩, mem_openNeighborhood.2 h, rfl⟩⟩
      have hadj : T.coe.Adj z a := mem_openNeighborhood.1 ha
      exact hEq ▸ hadj
    rw [← hN, Finset.card_map]
  refine ⟨T, ⟨u, Set.mem_univ u⟩, (e.isTree_iff).2 hT, ?_, ?_, ?_⟩
  · rw [subgraphLeaves_eq T, numTreeLeaves_congr e, hleaves]
  · dsimp only
    rwa [hleaf_iff]
  · intro v w
    dsimp only
    intro hv hw hne
    obtain ⟨p, hu_not, hother⟩ := hpaths v.1 w.1 ((hleaf_iff v).1 hv) ((hleaf_iff w).1 hw)
      (fun h ↦ hne (Subtype.ext h))
    exact ⟨p, hu_not, fun z hz hzv hzw ↦
      hother z.1 ((hleaf_iff z).1 hz) (fun h ↦ hzv (Subtype.ext h)) (fun h ↦ hzw (Subtype.ext h))⟩

/-- Equivalence (2) $\iff$ (3) of Lemma `lem:con-vcd` (`main.tex:1002-1062`): for every connected
graph `G`, $\mathrm{VCD}(\mathcal{C}_{\mathrm{con}}(G)) = \ell(G) + 1$ iff there exists a tree
subgraph `T ≤ G` with $\ell(G)$ leaves and an interior vertex `u` such that every pair of
distinct leaves of `T` can be connected by a walk in `G` avoiding `u` and all other leaves of `T`.
(Condition (1) is strictly stronger: `(3) → (1)` is refuted below on `subdivDoubleK3`.) -/
theorem vcDim_conConcepts_eq_maxLeafConnected_add_one_iff_exists_tree [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (conConcepts G).vcDim = maxLeafConnected G + 1 ↔
      ∃ (T : G.Subgraph) (u : T.verts),
        T.coe.IsTree ∧
        subgraphLeaves T = maxLeafConnected G ∧
        (let _ : Fintype T.verts := Fintype.ofFinite _; u ∉ treeLeaves T.coe) ∧
        (∀ v w : T.verts,
          let _ : Fintype T.verts := Fintype.ofFinite _;
          v ∈ treeLeaves T.coe → w ∈ treeLeaves T.coe → v ≠ w →
          ∃ p : G.Walk v.1 w.1, u.1 ∉ p.support ∧
            ∀ z : T.verts, z ∈ treeLeaves T.coe → z ≠ v → z ≠ w → z.1 ∉ p.support) := by
  classical
  constructor
  · intro hvcd
    have hne : (conConcepts G).Nonempty := ⟨∅, empty_mem_conConcepts G⟩
    obtain ⟨S, hS, hScard⟩ := exists_shatters_card_eq_vcDim hne
    rw [hvcd] at hScard
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v₀, hv₀⟩ := hSne
    obtain ⟨T, hT, hv₀T, hLT, hdeg1, hdeg2⟩ := exists_treeSubgraph_of_shatters_conConcepts hS hv₀
    let _ : Fintype T.verts := Fintype.ofFinite _
    have hLsub : S.erase v₀ ⊆ (treeLeaves T.coe).image Subtype.val := by
      intro z hz
      have hzT : z ∈ T.verts := hLT z hz
      refine Finset.mem_image.2 ⟨⟨z, hzT⟩, mem_treeLeaves_iff_card.2 ?_, rfl⟩
      have h1 := hdeg1 ⟨z, hzT⟩ hz
      omega
    have hle_ell : subgraphLeaves T ≤ maxLeafConnected G := by
      obtain ⟨Tstar, hle, hstar, _, hge, _⟩ :=
        exists_spanningTree_extending_tree_leaves_ge hG T hT
      exact hge.trans (numTreeLeaves_le_maxLeafConnected hle hstar)
    have hcard_er : (S.erase v₀).card = maxLeafConnected G := by
      rw [Finset.card_erase_of_mem hv₀]
      omega
    have hcard_ge : maxLeafConnected G ≤ subgraphLeaves T := by
      rw [← hcard_er, subgraphLeaves_eq T, numTreeLeaves_eq_card]
      exact (Finset.card_le_card hLsub).trans Finset.card_image_le
    have hsub_eq : subgraphLeaves T = maxLeafConnected G := le_antisymm hle_ell hcard_ge
    have himg_eq : (treeLeaves T.coe).image Subtype.val = S.erase v₀ := by
      apply (Finset.eq_of_subset_of_card_le hLsub ?_).symm
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← numTreeLeaves_eq_card,
        ← subgraphLeaves_eq T, hsub_eq, hcard_er]
    have hv₀_not_leaf : (⟨v₀, hv₀T⟩ : T.verts) ∉ treeLeaves T.coe := by
      intro hl
      have hv₀_in : v₀ ∈ S.erase v₀ := himg_eq ▸ Finset.mem_image.2 ⟨⟨v₀, hv₀T⟩, hl, rfl⟩
      exact (Finset.mem_erase.1 hv₀_in).1 rfl
    refine ⟨T, ⟨v₀, hv₀T⟩, hT, hsub_eq, hv₀_not_leaf, ?_⟩
    intro v w
    dsimp only
    intro hv hw hvw
    have hv_in : v.1 ∈ S.erase v₀ := himg_eq ▸ Finset.mem_image.2 ⟨v, hv, rfl⟩
    have hw_in : w.1 ∈ S.erase v₀ := himg_eq ▸ Finset.mem_image.2 ⟨w, hw, rfl⟩
    have hpair_sub : ({v.1, w.1} : Finset V) ⊆ S :=
      Finset.insert_subset (Finset.mem_of_mem_erase hv_in)
        (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase hw_in))
    obtain ⟨C, hCcon, hSC⟩ := hS hpair_sub
    have hvC : v.1 ∈ C := (Finset.mem_inter.1 (hSC.symm ▸ Finset.mem_insert_self v.1 {w.1})).2
    have hwC : w.1 ∈ C := (Finset.mem_inter.1
      (hSC.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w.1))).2
    obtain ⟨pC⟩ := (mem_conConcepts.1 hCcon) ⟨v.1, hvC⟩ ⟨w.1, hwC⟩
    let p : G.Walk v.1 w.1 := pC.map (SimpleGraph.Embedding.induce (C : Set V)).toHom
    have hpC : ∀ y ∈ p.support, y ∈ C := by
      have hmap_sub : ∀ {a b : (C : Set V)} (q : (G.induce (C : Set V)).Walk a b) (y : V),
          y ∈ (q.map (SimpleGraph.Embedding.induce (G := G) (C : Set V)).toHom).support →
            y ∈ C := by
        intro a b q
        induction q with
        | @nil a =>
          intro y hy
          simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hy
          exact hy ▸ Finset.mem_coe.1 a.2
        | @cons a b c hab q' ih =>
          intro y hy
          simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · exact Finset.mem_coe.1 a.2
          · exact ih y hy'
      exact fun y hy ↦ hmap_sub pC y hy
    refine ⟨p, ?_, ?_⟩
    · intro hv₀p
      have hmem : v₀ ∈ ({v.1, w.1} : Finset V) := hSC ▸ Finset.mem_inter.2 ⟨hv₀, hpC v₀ hv₀p⟩
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · exact (Finset.mem_erase.1 hv_in).1 h1.symm
      · exact (Finset.mem_erase.1 hw_in).1 (Finset.mem_singleton.1 h2).symm
    · intro z hz hzv hzw hzp
      have hz_in : z.1 ∈ S.erase v₀ := himg_eq ▸ Finset.mem_image.2 ⟨z, hz, rfl⟩
      have hmem : z.1 ∈ ({v.1, w.1} : Finset V) :=
        hSC ▸ Finset.mem_inter.2 ⟨Finset.mem_of_mem_erase hz_in, hpC z.1 hzp⟩
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · exact hzv (Subtype.ext h1)
      · exact hzw (Subtype.ext (Finset.mem_singleton.1 h2))
  · rintro ⟨T, u, hT, hleaves, hu_int, hpaths⟩
    apply le_antisymm (vcDim_conConcepts_le_maxLeafConnected_add_one hG)
    have hge := vcDim_conConcepts_ge_of_tree_leaf_paths T hT u hu_int hpaths
    omega


end LemmaConVCD

end Papers.arxiv_2502_09453
