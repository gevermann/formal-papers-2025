module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.DependencyGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Papers.arxiv_2502_11522.ArakiEquivalence

/-!
# Completely Independent Spanning Trees in the Square of a 2-Connected Graph

This module formalizes Araki's theorem that the square $G^2$ of every finite $2$-connected simple
graph $G$ of order $n \ge 4$ has two completely independent spanning trees, proved under standard
Lean axioms via the stronger criterion for finite connected non-acyclic graphs of order $n \ge 4$.

## Main declarations

* `Papers.arxiv_2502_11522.hasCISTPartition_two_graphPower_two_of_connected_of_not_isAcyclic`:
  the square of every finite connected non-acyclic graph on at least $4$ vertices admits a
  $2$-CIST-partition.
* `Papers.arxiv_2502_11522.hasCISTs_two_graphPower_two_of_connected_of_not_isAcyclic`:
  the square of every finite connected non-acyclic graph on at least $4$ vertices has two
  completely independent spanning trees.
* `Papers.arxiv_2502_11522.hasCISTPartition_two_graphPower_two`:
  the square of every finite $2$-connected graph on at least $4$ vertices admits a
  $2$-CIST-partition.
* `Papers.arxiv_2502_11522.hasCISTs_two_graphPower_two`:
  the square of every finite $2$-connected graph on at least $4$ vertices has two completely
  independent spanning trees.

## Source correspondence

* Theorem 1.3 (`CIST.tex` lines 110–112, citing T. Araki, 2014) of Jie Ma and Junqing Cai,
  *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`:
  `Papers.arxiv_2502_11522.hasCISTPartition_two_graphPower_two_of_connected_of_not_isAcyclic`,
  `Papers.arxiv_2502_11522.hasCISTs_two_graphPower_two_of_connected_of_not_isAcyclic`,
  `Papers.arxiv_2502_11522.hasCISTPartition_two_graphPower_two`,
  `Papers.arxiv_2502_11522.hasCISTs_two_graphPower_two`.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Adjacency and connectivity in the square of a graph -/

private lemma le_graphPower_two {V : Type*} (G : SimpleGraph V) : G ≤ G.graphPower 2 := by
  intro u v hadj
  rw [graphPower_adj]
  refine ⟨hadj.ne, ?_⟩
  rw [G.edist_eq_one_iff_adj.mpr hadj]
  decide

private lemma graphPower_two_adj_of_adj_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (hne : u ≠ v) (h₁ : G.Adj u w) (h₂ : G.Adj w v) :
    (G.graphPower 2).Adj u v := by
  rw [graphPower_adj]
  refine ⟨hne, ?_⟩
  calc
    G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
    _ = 1 + 1 := by rw [G.edist_eq_one_iff_adj.mpr h₁, G.edist_eq_one_iff_adj.mpr h₂]
    _ = 2 := rfl

private lemma connected_graphPower_two {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    (G.graphPower 2).Connected :=
  hG.mono (le_graphPower_two G)

/-! ### Extending a simple path to a spanning tree -/

private lemma isAcyclic_spanningCoe_toSubgraph_of_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.spanningCoe.IsAcyclic := by
  induction p with
  | @nil u' =>
    have hbot : (Walk.nil : G.Walk u' u').toSubgraph.spanningCoe = ⊥ := by
      ext a b
      simp
    rw [hbot]
    exact isAcyclic_bot
  | @cons u w v hadj q ih =>
    obtain ⟨hq, hu_not_mem⟩ := (Walk.cons_isPath_iff hadj q).mp hp
    have hsup :
        (Walk.cons hadj q).toSubgraph.spanningCoe =
          q.toSubgraph.spanningCoe ⊔ SimpleGraph.edge u w := by
      ext a b
      simp only [Subgraph.spanningCoe_adj, sup_adj, Walk.adj_toSubgraph_iff_mem_edges,
        Walk.edges_cons, List.mem_cons, edge_adj, Sym2.eq_iff]
      constructor
      · rintro (heq | hmem)
        · refine .inr ⟨heq, ?_⟩
          rintro rfl
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hadj.ne rfl
        · exact .inl hmem
      · rintro (hmem | ⟨heq, _⟩)
        · exact .inr hmem
        · exact .inl heq
    have hnreach : ¬ q.toSubgraph.spanningCoe.Reachable u w := by
      rintro ⟨r⟩
      cases r with
      | nil => exact hadj.ne rfl
      | cons hstep _ =>
        exact hu_not_mem (Walk.mem_support_of_adj_toSubgraph hstep)
    rw [hsup]
    exact (ih hq).sup_edge_of_not_reachable hnreach

private lemma exists_isTree_le_of_isPath {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    ∃ (T : SimpleGraph V) (q : T.Walk u v),
      T ≤ G ∧ T.IsTree ∧ q.IsPath ∧ q.length = p.length := by
  have hacyc : p.toSubgraph.spanningCoe.IsAcyclic :=
    isAcyclic_spanningCoe_toSubgraph_of_isPath hp
  obtain ⟨T, hsub, hTG, hT⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic p.toSubgraph.spanningCoe_le hacyc
  have hedges : ∀ e, e ∈ p.edges → e ∈ T.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet]
      exact hsub (p.adj_toSubgraph_iff_mem_edges.mpr he)
  let q : T.Walk u v := p.transfer T hedges
  have hq_path : q.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [p.support_transfer hedges]
    exact hp.support_nodup
  exact ⟨T, q, hTG, hT, hq_path, p.length_transfer hedges⟩

private lemma dist_eq_length_of_isTree_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {q : T.Walk u v} (hq : q.IsPath) :
    T.dist u v = q.length := by
  obtain ⟨q₀, hq₀_path, hq₀_len⟩ := hT.connected.exists_path_of_dist u v
  have heq : q = q₀ :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path u v).elim ⟨q, hq⟩ ⟨q₀, hq₀_path⟩)
  rw [heq, hq₀_len]

/-! ### Tree parity bipartition criterion for `G.graphPower 2` -/

private lemma even_dist_iff_not_even_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {a b : V} (hadj : T.Adj a b) :
    Even (T.dist r a) ↔ ¬ Even (T.dist r b) := by
  rcases hT.dist_eq_dist_add_one_of_adj r hadj with h | h
  · rw [h, Nat.even_add_one]
  · rw [h, Nat.even_add_one, Classical.not_not]

private lemma reachable_induce_even_dist {V : Type*} {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (r : V) :
    ∀ (k : ℕ) (u : V) (hu : u ∈ ({v : V | Even (T.dist r v)} : Set V)),
      T.dist r u = k →
      ((G.graphPower 2).induce {v : V | Even (T.dist r v)}).Reachable
        ⟨r, by simp⟩ ⟨u, hu⟩ := by
  let V₁ : Set V := {v : V | Even (T.dist r v)}
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu hk
    by_cases hk0 : k = 0
    · have hru : r = u := hT.connected.dist_eq_zero_iff.mp (hk.trans hk0)
      subst hru
      exact Reachable.refl _
    · have h2k : 2 ≤ k := by
        have hev : Even k := hk ▸ hu
        obtain ⟨m, rfl⟩ := hev
        omega
      obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist u r
      have hp_k : p.length = k := by rw [hp_len, T.dist_comm, hk]
      cases p with
      | nil => simp at hp_k; omega
      | @cons _ w _ h₁ p₁ =>
        cases p₁ with
        | nil => simp at hp_k; omega
        | @cons _ g _ h₂ q =>
          have hug : u ≠ g := by
            rintro rfl
            have hnot : u ∉ (Walk.cons h₂ q).support :=
              (Walk.cons_isPath_iff h₁ _).mp hp_path |>.2
            exact hnot (List.mem_cons_of_mem w q.start_mem_support)
          have hnw : ¬ Even (T.dist r w) :=
            (even_dist_iff_not_even_of_isTree hT r h₁).mp hu
          have hg : g ∈ V₁ := by
            change Even (T.dist r g)
            by_contra hng
            exact hnw ((even_dist_iff_not_even_of_isTree hT r h₂).mpr hng)
          have hdist_g : T.dist r g < k := by
            have hle : T.dist g r ≤ q.length := T.dist_le q
            rw [T.dist_comm] at hle
            simp only [Walk.length_cons] at hp_k
            omega
          have hreach_rg := ih (T.dist r g) hdist_g g hg rfl
          have hadj_gu : ((G.graphPower 2).induce V₁).Adj ⟨g, hg⟩ ⟨u, hu⟩ :=
            graphPower_two_adj_of_adj_adj hug.symm (hTG h₂.symm) (hTG h₁.symm)
          exact hreach_rg.trans (Adj.reachable (G := (G.graphPower 2).induce V₁) hadj_gu)

private lemma reachable_induce_odd_dist {V : Type*} {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (r c₀ : V) (hrc₀ : T.Adj r c₀)
    (hc₀ : c₀ ∈ ({v : V | Even (T.dist r v)} : Set V)ᶜ) :
    ∀ (k : ℕ) (v : V) (hv : v ∈ ({w : V | Even (T.dist r w)} : Set V)ᶜ),
      T.dist r v = k →
      ((G.graphPower 2).induce ({w : V | Even (T.dist r w)} : Set V)ᶜ).Reachable
        ⟨c₀, hc₀⟩ ⟨v, hv⟩ := by
  let V₂ : Set V := ({w : V | Even (T.dist r w)} : Set V)ᶜ
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hv hk
    have hodd_k : Odd k := Nat.not_even_iff_odd.mp (hk ▸ hv)
    by_cases hk1 : k = 1
    · have hadj_rv : T.Adj r v := T.dist_eq_one_iff_adj.mp (hk.trans hk1)
      by_cases hvc₀ : v = c₀
      · subst hvc₀
        exact Reachable.refl _
      · have hadj_ind : ((G.graphPower 2).induce V₂).Adj ⟨c₀, hc₀⟩ ⟨v, hv⟩ :=
          graphPower_two_adj_of_adj_adj (Ne.symm hvc₀) (hTG hrc₀.symm) (hTG hadj_rv)
        exact Adj.reachable (G := (G.graphPower 2).induce V₂) hadj_ind
    · have h3k : 3 ≤ k := by
        obtain ⟨m, rfl⟩ := hodd_k
        omega
      obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist v r
      have hp_k : p.length = k := by rw [hp_len, T.dist_comm, hk]
      cases p with
      | nil => simp at hp_k; omega
      | @cons _ w _ h₁ p₁ =>
        cases p₁ with
        | nil => simp at hp_k; omega
        | @cons _ g _ h₂ q =>
          have hvg : v ≠ g := by
            rintro rfl
            have hnot : v ∉ (Walk.cons h₂ q).support :=
              (Walk.cons_isPath_iff h₁ _).mp hp_path |>.2
            exact hnot (List.mem_cons_of_mem w q.start_mem_support)
          have hwev : Even (T.dist r w) := by
            by_contra hnw
            have hev_v : Even (T.dist r v) :=
              (even_dist_iff_not_even_of_isTree hT r h₁).mpr hnw
            exact hv hev_v
          have hg : g ∈ V₂ :=
            (even_dist_iff_not_even_of_isTree hT r h₂).mp hwev
          have hdist_g : T.dist r g < k := by
            have hle : T.dist g r ≤ q.length := T.dist_le q
            rw [T.dist_comm] at hle
            simp only [Walk.length_cons] at hp_k
            omega
          have hreach_c₀g := ih (T.dist r g) hdist_g g hg rfl
          have hadj_gv : ((G.graphPower 2).induce V₂).Adj ⟨g, hg⟩ ⟨v, hv⟩ :=
            graphPower_two_adj_of_adj_adj hvg.symm (hTG h₂.symm) (hTG h₁.symm)
          exact hreach_c₀g.trans (Adj.reachable (G := (G.graphPower 2).induce V₂) hadj_gv)

private lemma hasCISTPartition_two_graphPower_two_of_isTree {V : Type*} {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {r y : V}
    (hodd : Odd (T.dist r y)) (hnadj : ¬ T.Adj r y) (hpow : (G.graphPower 2).Adj r y) :
    HasCISTPartition (G.graphPower 2) 2 := by
  let V₁ : Set V := {v : V | Even (T.dist r v)}
  let V₂ : Set V := V₁ᶜ
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
  have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
  have hr : r ∈ V₁ := by simp [V₁]
  have hy : y ∈ V₂ := Nat.not_even_iff_odd.mpr hodd
  have hry : r ≠ y := fun h => hy (h ▸ hr)
  have hconn₁ : ((G.graphPower 2).induce V₁).Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨r, hr⟩, fun ⟨u, hu⟩ => reachable_induce_even_dist hTG hT r (T.dist r u) u hu rfl⟩
  obtain ⟨py, _, hpy_len⟩ := hT.connected.exists_path_of_dist r y
  have hpy_pos : 0 < py.length := by
    rw [hpy_len]
    exact hT.connected.pos_dist_of_ne hry
  have hc₀_ex : ∃ c₀ : V, T.Adj r c₀ := by
    cases py with
    | nil => simp at hpy_pos
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨c₀, hrc₀⟩ := hc₀_ex
  have hc₀ : c₀ ∈ V₂ := (even_dist_iff_not_even_of_isTree hT r hrc₀).mp hr
  have hconn₂ : ((G.graphPower 2).induce V₂).Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨c₀, hc₀⟩,
        fun ⟨v, hv⟩ => reachable_induce_odd_dist hTG hT r c₀ hrc₀ hc₀ (T.dist r v) v hv rfl⟩
  let homTB : T →g bipartiteCutGraph (G.graphPower 2) V₁ V₂ :=
    { toFun := fun x => ⟨x, huniv ▸ Set.mem_univ x⟩
      map_rel' := by
        intro a b hadj
        rw [bipartiteCutGraph_adj]
        refine ⟨le_graphPower_two G (hTG hadj), ?_⟩
        by_cases ha : a ∈ V₁
        · exact .inl ⟨ha, (even_dist_iff_not_even_of_isTree hT r hadj).mp ha⟩
        · have hb : b ∈ V₁ := by
            change Even (T.dist r b)
            by_contra hnb
            exact ha ((even_dist_iff_not_even_of_isTree hT r hadj).mpr hnb)
          exact .inr ⟨ha, hb⟩ }
  have homTB_inj : Function.Injective homTB := fun _ _ h => congrArg Subtype.val h
  have hconnB : (bipartiteCutGraph (G.graphPower 2) V₁ V₂).Connected :=
    (connected_iff_exists_forall_reachable _).mpr
      ⟨homTB r, fun z => by
        have hz : homTB z.1 = z := Subtype.ext rfl
        rw [← hz]
        exact (hT.connected r z.1).map homTB⟩
  obtain ⟨q, hq_path, _⟩ := hT.existsUnique_path r y
  let qB := q.map homTB
  have hqB_path : qB.IsPath := hq_path.map homTB_inj
  have he_yr : (bipartiteCutGraph (G.graphPower 2) V₁ V₂).Adj (homTB y) (homTB r) :=
    ⟨hpow.symm, .inr ⟨hy, hr⟩⟩
  have hnot_mem : s(homTB y, homTB r) ∉ qB.edges := by
    intro hmem
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, heq_mem, he_eq⟩ := hmem
    have he_yr_sym : e = s(y, r) := Sym2.map.injective homTB_inj he_eq
    have hadj_yr : T.Adj y r :=
      (mem_edgeSet (G := T)).mp (q.edges_subset_edgeSet (he_yr_sym ▸ heq_mem))
    exact hnadj hadj_yr.symm
  have hcyc : (Walk.cons he_yr qB).IsCycle :=
    (Walk.cons_isCycle_iff qB he_yr).mpr ⟨hqB_path, hnot_mem⟩
  exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
    ⟨homTB y, Walk.cons he_yr qB, hcyc⟩

private lemma hasCISTPartition_two_graphPower_two_of_odd_path {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {r y : V} {p : G.Walk r y} (hp : p.IsPath)
    (h3 : 3 ≤ p.length) (hodd : Odd p.length) (hpow : (G.graphPower 2).Adj r y) :
    HasCISTPartition (G.graphPower 2) 2 := by
  obtain ⟨T, q, hTG, hT, hq_path, hq_len⟩ := exists_isTree_le_of_isPath hG hp
  have hdist : T.dist r y = p.length :=
    (dist_eq_length_of_isTree_of_isPath hT hq_path).trans hq_len
  have hodd_dist : Odd (T.dist r y) := hdist ▸ hodd
  have hnadj : ¬ T.Adj r y := by
    intro hadj
    have h1 : T.dist r y = 1 := T.dist_eq_one_iff_adj.mpr hadj
    omega
  exact hasCISTPartition_two_graphPower_two_of_isTree hTG hT hodd_dist hnadj hpow

/-! ### Cycle case analysis in connected non-acyclic graphs of order at least 4 -/

private lemma exists_adj_boundary_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (w : G.Walk a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ z w', z ∉ S ∧ w' ∈ S ∧ G.Adj z w' := by
  induction w with
  | nil => exact (ha hb).elim
  | @cons a c b hstep rest ih =>
    by_cases hc : c ∈ S
    · exact ⟨a, c, ha, hc, hstep⟩
    · exact ih hc hb

private lemma hasCISTPartition_two_graphPower_two_of_paw {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {z a b d : V}
    (hza_ne : z ≠ a) (hzb_ne : z ≠ b) (hzd_ne : z ≠ d)
    (hab_ne : a ≠ b) (had_ne : a ≠ d) (hbd_ne : b ≠ d)
    (hza : G.Adj z a) (hab : G.Adj a b) (hbd : G.Adj b d) (hda : G.Adj d a) :
    HasCISTPartition (G.graphPower 2) 2 := by
  let p : G.Walk z d := .cons hza (.cons hab (.cons hbd .nil))
  have hp : p.IsPath := by
    refine Walk.IsPath.mk' ?_
    simp [p, hza_ne, hzb_ne, hzd_ne, hab_ne, had_ne, hbd_ne]
  have hpow : (G.graphPower 2).Adj z d :=
    graphPower_two_adj_of_adj_adj hzd_ne hza hda.symm
  exact hasCISTPartition_two_graphPower_two_of_odd_path hG hp (by simp [p]) ⟨1, rfl⟩ hpow

/-- The square of every finite connected non-acyclic graph on at least `4` vertices admits a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_graphPower_two_of_connected_of_not_isAcyclic
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hacyc : ¬ G.IsAcyclic) (hn : 4 ≤ Fintype.card V) :
    HasCISTPartition (G.graphPower 2) 2 := by
  classical
  obtain ⟨u, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
  have hc3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hc3
  | @cons _ x₁ _ hadj p₀ =>
    have hp₀ : p₀.IsPath := (Walk.cons_isCycle_iff p₀ hadj).mp hc |>.1
    have hp₀_len : 2 ≤ p₀.length := by
      simp only [Walk.length_cons] at hc3
      omega
    rcases eq_or_lt_of_le hp₀_len with hlen2 | hlen3
    · cases p₀ with
      | nil => simp at hlen2
      | @cons _ x₂ _ h₁₂ p₁ =>
        cases p₁ with
        | nil => simp at hlen2
        | @cons _ x₃ _ h₂u p₂ =>
          cases p₂ with
          | nil =>
            have hux₁ : u ≠ x₁ := hadj.ne
            have hx₁₂ : x₁ ≠ x₂ := h₁₂.ne
            have hx₂u : x₂ ≠ u := h₂u.ne
            have hlt : ({u, x₁, x₂} : Finset V).card < (Finset.univ : Finset V).card := by
              have hle3 : ({u, x₁, x₂} : Finset V).card ≤ 3 := Finset.card_le_three
              rw [Finset.card_univ]
              omega
            obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            let S : Set V := ({u, x₁, x₂} : Finset V)
            have hv₀S : v₀ ∉ S := hv₀
            have huS : u ∈ S := by simp [S]
            obtain ⟨wlk⟩ := hconn v₀ u
            obtain ⟨z, w', hzS, hw'S, hzw'⟩ := exists_adj_boundary_of_walk wlk hv₀S huS
            have hzu : z ≠ u := fun h => hzS (by simp [S, h])
            have hzx₁ : z ≠ x₁ := fun h => hzS (by simp [S, h])
            have hzx₂ : z ≠ x₂ := fun h => hzS (by simp [S, h])
            have hw'_cases : w' = u ∨ w' = x₁ ∨ w' = x₂ := by
              simpa [S] using hw'S
            rcases hw'_cases with rfl | rfl | rfl
            · exact hasCISTPartition_two_graphPower_two_of_paw hconn
                hzu hzx₁ hzx₂ hux₁ hx₂u.symm hx₁₂ hzw' hadj h₁₂ h₂u
            · exact hasCISTPartition_two_graphPower_two_of_paw hconn
                hzx₁ hzx₂ hzu hx₁₂ hux₁.symm hx₂u hzw' h₁₂ h₂u hadj
            · exact hasCISTPartition_two_graphPower_two_of_paw hconn
                hzx₂ hzu hzx₁ hx₂u hx₁₂.symm hux₁ hzw' h₂u hadj h₁₂
          | cons _ _ =>
            simp only [Walk.length_cons] at hlen2
            omega
    · by_cases hodd : Odd p₀.length
      · have hpow : (G.graphPower 2).Adj x₁ u := le_graphPower_two G hadj.symm
        exact hasCISTPartition_two_graphPower_two_of_odd_path hconn hp₀ hlen3 hodd hpow
      · have hev : Even p₀.length := Nat.not_odd_iff_even.mp hodd
        have hlen4 : 4 ≤ p₀.length := by
          obtain ⟨m, hm⟩ := hev
          omega
        cases p₀ with
        | nil => simp at hlen4
        | cons hfirst rest =>
          obtain ⟨x, q, hxu, hcat⟩ := Walk.exists_cons_eq_concat hfirst rest
          have hq_path : q.IsPath := by
            refine Walk.IsPath.mk' ?_
            have hnd : (q.concat hxu).support.Nodup := hcat ▸ hp₀.support_nodup
            rw [Walk.support_concat] at hnd
            exact (List.nodup_append.mp hnd).1
          have hq_len_eq : q.length + 1 = (Walk.cons hfirst rest).length := by
            rw [hcat, Walk.length_concat]
          have hq_len3 : 3 ≤ q.length := by omega
          have hq_odd : Odd q.length := by
            obtain ⟨m, hm⟩ := hev
            refine ⟨m - 1, ?_⟩
            omega
          have hx₁x : x₁ ≠ x := by
            rintro rfl
            cases Walk.isPath_iff_nil.mp hq_path
            simp at hq_len3
          have hpow : (G.graphPower 2).Adj x₁ x :=
            graphPower_two_adj_of_adj_adj hx₁x hadj.symm hxu.symm
          exact hasCISTPartition_two_graphPower_two_of_odd_path hconn hq_path hq_len3 hq_odd hpow

/-- The square of every finite connected non-acyclic graph on at least `4` vertices has two
completely independent spanning trees. -/
theorem hasCISTs_two_graphPower_two_of_connected_of_not_isAcyclic
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hacyc : ¬ G.IsAcyclic) (hn : 4 ≤ Fintype.card V) :
    HasCISTs (G.graphPower 2) 2 :=
  hasCISTs_of_hasCISTPartition (connected_graphPower_two hconn) (by decide)
    (hasCISTPartition_two_graphPower_two_of_connected_of_not_isAcyclic hconn hacyc hn)

private lemma not_isAcyclic_of_isVertexConnected_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hn : 4 ≤ Fintype.card V) :
    ¬ G.IsAcyclic := by
  classical
  intro hacyc
  have hG_conn : G.Connected := hconn.connected (by decide)
  have htree : G.IsTree := ⟨hG_conn, hacyc⟩
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv1⟩ := htree.exists_vert_degree_one_of_nontrivial
  have h2min : 2 ≤ G.minDegree := by exact_mod_cast hconn.isEdgeConnected.le_minDegree
  have hmin_le : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
  omega

/-- The square of every finite `2`-connected graph on at least `4` vertices admits a
`2`-CIST-partition. -/
theorem hasCISTPartition_two_graphPower_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hn : 4 ≤ Fintype.card V) :
    HasCISTPartition (G.graphPower 2) 2 :=
  hasCISTPartition_two_graphPower_two_of_connected_of_not_isAcyclic
    (hconn.connected (by decide)) (not_isAcyclic_of_isVertexConnected_two hconn hn) hn

/-- Araki's square-graph theorem: the square of every finite `2`-connected graph on at least `4`
vertices has two completely independent spanning trees. -/
theorem hasCISTs_two_graphPower_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2) (hn : 4 ≤ Fintype.card V) :
    HasCISTs (G.graphPower 2) 2 :=
  hasCISTs_two_graphPower_two_of_connected_of_not_isAcyclic
    (hconn.connected (by decide)) (not_isAcyclic_of_isVertexConnected_two hconn hn) hn

end Papers.arxiv_2502_11522
