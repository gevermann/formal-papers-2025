module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749v3, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.UnrootedDefs
public import PaperLib.Combinatorics.SimpleGraph.StarPartition
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2508_21749.Bounds
import Papers.arxiv_2508_21749.UnrootedTreeEquiv
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Counting Leaf-Connecting Unrooted Phylogenetic Networks (`prop:u-num-networks`)

Formalizes the enumeration of leaf-connecting unrooted binary phylogenetic networks in Section 4
of Weller and Zeh, *When Many Trees Go to War: On Sets of Phylogenetic Trees With Almost No
Common Structure* (`arXiv:2508.21749v3`):
1. Canonical Trémaux spanning tree `canonTremaux` rooted at leaf `1` (`leafOne`), resolving the
   edge-fixing gap in `main.tex:1106-1108` (see `ErrataCounterexamples.lean` and
   `README.md#formalization-notes`).
2. Rigidity of Trémaux-labelled tuples (`uRetLabIso_eq`, `URetLabNet`, `card_uRetLabNet`).
3. Injective tree coding `uTauMap : URetLabNet hn → UnrootedTree (n + 2 * r)` and Proposition
   `prop:u-num-networks` (`prop_u_num_networks`).

## Source correspondence (`main.tex`, `arXiv:2508.21749v3`)

- Proposition 14 (`prop:u-num-networks`, `1021-1132`): `canonTremaux`, `URetLabTuple`, `URetLabIso`,
  `uRetLabIso_eq`, `URetLabNet`, `uTauMap`, `uTauMap_injective`,
  `card_leafConnectingNetwork_mul_factorial_le`, `card_leafConnectingNetwork_le`,
  `prop_u_num_networks`.
-/

public section

open Finset Function SimpleGraph
open scoped Nat

namespace Papers.arxiv_2508_21749

/-! ### 1. Trémaux Switchings and Rigidity of Reticulation-Labelled Unrooted Networks -/

section TremauxLabelling

private lemma leafOne_aux {n r : ℕ} (N : LeafConnectingNetwork n r) (hn : 1 ≤ n) :
    ∃! v : Fin (2 * n + 2 * r - 2), N.toUnrootedNetwork.rep.1.leafLab v = 1 :=
  N.toUnrootedNetwork.rep.1.existsUnique_leafLab 1 le_rfl hn

/-- Unique vertex carrying leaf label `1` in a leaf-connecting unrooted network (`1 ≤ n`). -/
noncomputable def leafOneVertex {n r : ℕ} (N : LeafConnectingNetwork n r) (hn : 1 ≤ n) :
    Fin (2 * n + 2 * r - 2) :=
  (leafOne_aux N hn).choose

theorem leafOneVertex_spec {n r : ℕ} (N : LeafConnectingNetwork n r) (hn : 1 ≤ n) :
    N.toUnrootedNetwork.rep.1.leafLab (leafOneVertex N hn) = 1 ∧
      ∀ w : Fin (2 * n + 2 * r - 2),
        N.toUnrootedNetwork.rep.1.leafLab w = 1 → w = leafOneVertex N hn :=
  (leafOne_aux N hn).choose_spec

/-- Canonical Trémaux spanning tree of `N.toUnrootedNetwork.rep.1` rooted at leaf `1`
(`leafOneVertex N hn`). -/
noncomputable def canonTremaux {n r : ℕ} (hn : 1 ≤ n) (N : LeafConnectingNetwork n r) :
    {T : SimpleGraph (Fin (2 * n + 2 * r - 2)) //
      N.toUnrootedNetwork.rep.1.adj.IsTremauxTree (leafOneVertex N hn) T} :=
  let hex := N.toUnrootedNetwork.rep.1.connected.exists_isTremauxTree (leafOneVertex N hn)
  ⟨hex.choose, hex.choose_spec⟩

/-- Set of non-tree edges of `G` with respect to a spanning tree `T`. -/
noncomputable def nonTreeEdges {n : ℕ} {V : Type*} [Fintype V]
    (G : RawUnrootedNetwork n V) (T : SimpleGraph V) : Finset (Sym2 V) := by
  classical exact G.adj.edgeFinset \ T.edgeFinset

theorem mem_nonTreeEdges {n : ℕ} {V : Type*} [Fintype V]
    {G : RawUnrootedNetwork n V} {T : SimpleGraph V} {e : Sym2 V} :
    e ∈ nonTreeEdges G T ↔ e ∈ G.adj.edgeSet ∧ e ∉ T.edgeSet := by
  classical simp [nonTreeEdges]

theorem card_nonTreeEdges {n : ℕ} {V : Type*} [Fintype V]
    {G : RawUnrootedNetwork n V} {T : SimpleGraph V} (hle : T ≤ G.adj) (hT : T.IsTree) :
    (nonTreeEdges G T).card = G.reticCount := by
  classical
  have hsub : T.edgeFinset ⊆ G.adj.edgeFinset := fun e he ↦ by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hle he
  have hcard_T : #T.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have hle_card := Finset.card_le_card hsub
  have hv2 := G.two_le_card_vertices
  rw [nonTreeEdges, Finset.card_sdiff_of_subset hsub, G.reticCount_eq]; omega

/-- Pair of a leaf-connecting unrooted network `N` and a bijection from its `r` non-tree
edges (outside `canonTremaux hn N`) to `Fin r`. -/
abbrev URetLabTuple {n r : ℕ} (hn : 1 ≤ n) : Type :=
  (N : LeafConnectingNetwork n r) ×
    (nonTreeEdges N.toUnrootedNetwork.rep.1 (canonTremaux hn N).1 ≃ Fin r)

theorem card_uRetLabTuple {n r : ℕ} (hn : 1 ≤ n) :
    Fintype.card (URetLabTuple (n := n) (r := r) hn) =
      Fintype.card (LeafConnectingNetwork n r) * r ! := by
  classical
  rw [Fintype.card_sigma, Finset.sum_congr rfl fun N _ ↦ ?_, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  have hc : Fintype.card (nonTreeEdges N.toUnrootedNetwork.rep.1 (canonTremaux hn N).1) =
      Fintype.card (Fin r) := by
    rw [Fintype.card_coe, card_nonTreeEdges (canonTremaux hn N).2.le
      (canonTremaux hn N).2.isTree, N.toUnrootedNetwork.rep.2, Fintype.card_fin]
  rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hc) (.refl _)),
    Fintype.card_perm, Fintype.card_fin]

/-- Isomorphism of Trémaux-labelled unrooted networks preserving adjacency, leaf labels, the
canonical Trémaux tree, and non-tree edge permutations. -/
@[ext]
structure URetLabIso {n r : ℕ} {hn : 1 ≤ n} (t₁ t₂ : URetLabTuple (n := n) (r := r) hn) where
  /-- Underlying simple graph isomorphism between representatives. -/
  toSimpleGraphIso : t₁.1.toUnrootedNetwork.rep.1.adj ≃g t₂.1.toUnrootedNetwork.rep.1.adj
  /-- Preservation of leaf labels. -/
  leafLab_map : ∀ v,
    t₂.1.toUnrootedNetwork.rep.1.leafLab (toSimpleGraphIso v) =
      t₁.1.toUnrootedNetwork.rep.1.leafLab v
  /-- Preservation of the canonical Trémaux spanning tree. -/
  tree_map : ∀ u v, (canonTremaux hn t₁.1).1.Adj u v ↔
    (canonTremaux hn t₂.1).1.Adj (toSimpleGraphIso u) (toSimpleGraphIso v)
  /-- Preservation of the non-tree edge labelling bijection. -/
  perm_map : ∀ e : nonTreeEdges t₁.1.toUnrootedNetwork.rep.1 (canonTremaux hn t₁.1).1,
    t₂.2 ⟨Sym2.map toSimpleGraphIso e.1, mem_nonTreeEdges.mpr <| by
      have he := mem_nonTreeEdges.mp e.2
      refine Sym2.inductionOn e.1 (fun u v huv hnt ↦ ?_) he.1 he.2
      exact ⟨toSimpleGraphIso.map_rel_iff.mpr huv, fun ht ↦ hnt ((tree_map u v).mpr ht)⟩⟩ = t₁.2 e

namespace URetLabIso

/-- Reflexive isomorphism of Trémaux-labelled unrooted networks. -/
noncomputable def refl {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) : URetLabIso t t where
  toSimpleGraphIso := SimpleGraph.Iso.refl; leafLab_map _ := rfl
  tree_map _ _ := Iff.rfl; perm_map _ := by simp

/-- Symmetric isomorphism of Trémaux-labelled unrooted networks. -/
noncomputable def symm {n r : ℕ} {hn : 1 ≤ n} {t₁ t₂ : URetLabTuple (n := n) (r := r) hn}
    (iso : URetLabIso t₁ t₂) : URetLabIso t₂ t₁ where
  toSimpleGraphIso := iso.toSimpleGraphIso.symm
  leafLab_map w := by
    have h := iso.leafLab_map (iso.toSimpleGraphIso.symm w)
    rwa [iso.toSimpleGraphIso.apply_symm_apply, eq_comm] at h
  tree_map u v := by
    have h := iso.tree_map (iso.toSimpleGraphIso.symm u) (iso.toSimpleGraphIso.symm v)
    simp only [iso.toSimpleGraphIso.apply_symm_apply] at h; exact h.symm
  perm_map e := by
    have he := mem_nonTreeEdges.mp e.2
    have hmem₁ : Sym2.map iso.toSimpleGraphIso.symm e.1 ∈
        nonTreeEdges t₁.1.toUnrootedNetwork.rep.1 (canonTremaux hn t₁.1).1 :=
      mem_nonTreeEdges.mpr <| by
        refine Sym2.inductionOn e.1 (fun u v huv hnt ↦ ?_) he.1 he.2
        exact ⟨iso.toSimpleGraphIso.symm.map_rel_iff.mpr huv, fun ht ↦
          hnt (by simpa [iso.toSimpleGraphIso.apply_symm_apply] using (iso.tree_map _ _).mp ht)⟩
    have hp := iso.perm_map ⟨Sym2.map iso.toSimpleGraphIso.symm e.1, hmem₁⟩
    refine hp.symm.trans (congrArg t₂.2 (Subtype.ext ?_))
    change Sym2.map iso.toSimpleGraphIso (Sym2.map iso.toSimpleGraphIso.symm e.1) = e.1
    induction e.1 using Sym2.ind with
    | _ a b => simp

/-- Transitive composition of isomorphisms of Trémaux-labelled unrooted networks. -/
noncomputable def trans {n r : ℕ} {hn : 1 ≤ n} {t₁ t₂ t₃ : URetLabTuple (n := n) (r := r) hn}
    (iso₁ : URetLabIso t₁ t₂) (iso₂ : URetLabIso t₂ t₃) : URetLabIso t₁ t₃ where
  toSimpleGraphIso := iso₁.toSimpleGraphIso.trans iso₂.toSimpleGraphIso
  leafLab_map v := (iso₂.leafLab_map _).trans (iso₁.leafLab_map v)
  tree_map u v := (iso₁.tree_map u v).trans (iso₂.tree_map _ _)
  perm_map e := by
    have he := mem_nonTreeEdges.mp e.2
    have hmem₂ : Sym2.map iso₁.toSimpleGraphIso e.1 ∈
        nonTreeEdges t₂.1.toUnrootedNetwork.rep.1 (canonTremaux hn t₂.1).1 :=
      mem_nonTreeEdges.mpr <| by
        refine Sym2.inductionOn e.1 (fun u v huv hnt ↦ ?_) he.1 he.2
        exact ⟨iso₁.toSimpleGraphIso.map_rel_iff.mpr huv, fun ht ↦ hnt ((iso₁.tree_map u v).mpr ht)⟩
    have hp := (iso₂.perm_map ⟨Sym2.map iso₁.toSimpleGraphIso e.1, hmem₂⟩).trans (iso₁.perm_map e)
    refine Eq.trans ?_ hp; congr 1; apply Subtype.ext; simp [Sym2.map_map]

end URetLabIso

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (psi : G ≃g H) (u v : V) : H.dist (psi u) (psi v) = G.dist u v := by
  rw [SimpleGraph.dist, SimpleGraph.dist, psi.edist_eq]

private lemma walk_split_avoiding {V : Type*} {G : SimpleGraph V} {p v : V} (hpv : p ≠ v) :
    ∀ {x y : V} (q : G.Walk x y), q.IsPath → s(p, v) ∈ q.edges →
      (∃ q₁ : G.Walk v x, p ∉ q₁.support) ∨ (∃ q₂ : G.Walk v y, p ∉ q₂.support)
  | _, _, .nil, _, h => by simp at h
  | x, _, .cons (v := z) hxz q', hpath, hed => by
    rw [Walk.edges_cons, List.mem_cons] at hed
    have hnd := (Walk.cons_isPath_iff hxz q').mp hpath
    rcases hed with he | hed'
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨q', hnd.2⟩
      · exact .inl ⟨.nil, fun hm ↦ hpv (by simpa using hm)⟩
    · have hxp : x ≠ p := fun h ↦ hnd.2 (h ▸ q'.fst_mem_support_of_mem_edges hed')
      rcases walk_split_avoiding hpv q' hnd.1 hed' with ⟨q₁, hq₁⟩ | ⟨q₂, hq₂⟩
      · exact .inl ⟨q₁.concat hxz.symm, fun hm ↦ by
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
          exact hm.elim hq₁ hxp.symm⟩
      · exact .inr ⟨q₂, hq₂⟩

private lemma walk_exit {V : Type*} {G : SimpleGraph V} {S : V → Prop} :
    ∀ {a b : V} (w : G.Walk a b), S a → ¬ S b →
      ∃ u w', G.Adj u w' ∧ S u ∧ ¬ S w' ∧ w' ∈ w.support
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, .cons (v := c) _ w', ha, hb => by
    by_cases hc : S c
    · obtain ⟨u, w'', hadj, hu, hw, hsupp⟩ := walk_exit w' hc hb
      exact ⟨u, w'', hadj, hu, hw, .tail a hsupp⟩
    · exact ⟨a, c, ‹_›, ha, hc, .tail a (Walk.start_mem_support w')⟩

/-- Trémaux automorphism rigidity (repaired Claim (a) of `prop:u-num-networks`,
`main.tex:1085-1118`): an isomorphism of Trémaux-labelled unrooted networks forces equality of
tuples, since any automorphism fixing the leaves and a Trémaux spanning tree in a binary
leaf-connecting network is the identity. -/
theorem uRetLabIso_eq {n r : ℕ} {hn : 1 ≤ n}
    {t₁ t₂ : URetLabTuple (n := n) (r := r) hn} (iso : URetLabIso t₁ t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨N₁, π₁⟩; rcases t₂ with ⟨N₂, π₂⟩
  have hN : N₁ = N₂ := by
    apply LeafConnectingNetwork.toUnrootedNetwork_injective
    rw [← UnrootedNetwork.mk_rep N₁.toUnrootedNetwork,
      ← UnrootedNetwork.mk_rep N₂.toUnrootedNetwork]
    exact (UnrootedNetwork.mk_eq_mk_iff N₁.toUnrootedNetwork.rep.2
      N₂.toUnrootedNetwork.rep.2).mpr ⟨⟨iso.toSimpleGraphIso, iso.leafLab_map⟩⟩
  subst hN
  classical
  let G := N₁.toUnrootedNetwork.rep.1; let u₀ := leafOneVertex N₁ hn
  let T := (canonTremaux hn N₁).1; let hTr := (canonTremaux hn N₁).2; let hT := hTr.isTree
  let psi := iso.toSimpleGraphIso
  let psiT : T ≃g T := ⟨psi.toEquiv, fun {u v} ↦ (iso.tree_map u v).symm⟩
  have hu₀ : psi u₀ = u₀ :=
    (leafOneVertex_spec N₁ hn).2 _ (by rw [iso.leafLab_map, (leafOneVertex_spec N₁ hn).1])
  have hdist : ∀ w, T.dist u₀ (psi w) = T.dist u₀ w := fun w ↦ by
    have h := iso_dist_eq psiT u₀ w
    change T.dist (psi u₀) (psi w) = T.dist u₀ w at h
    rwa [hu₀] at h
  have hanc : ∀ a b, hT.IsAncestor u₀ a b → hT.IsAncestor u₀ (psi a) (psi b) := fun a b hab ↦ by
    rw [hT.isAncestor_iff_dist_add_dist_eq] at hab ⊢
    have h := iso_dist_eq psiT a b
    change T.dist (psi a) (psi b) = T.dist a b at h
    rw [hdist a, hdist b, h]; exact hab
  have hleaf : ∀ ℓ, G.leafLab ℓ ≠ 0 → psi ℓ = ℓ := fun ℓ hℓ ↦
    G.leaf_eq_of_leafLab_eq hℓ (iso.leafLab_map ℓ).symm |>.symm
  have hfix : ∀ w, psi w = w := fun w₀ ↦ by
    by_contra hw₀
    let S_ne := Finset.univ.filter fun w ↦ psi w ≠ w
    obtain ⟨v, hv_mem, hv_min⟩ := S_ne.exists_min_image (fun w ↦ T.dist u₀ w)
      ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
    have hv_ne : psi v ≠ v := (Finset.mem_filter.mp hv_mem).2
    have hvu₀ : v ≠ u₀ := fun h ↦ hv_ne (h ▸ hu₀)
    let p := hT.treeParent u₀ v
    have hcpv : hT.IsChild u₀ p v := hT.isChild_treeParent hvu₀
    have hdist_p : T.dist u₀ p < T.dist u₀ v := by
      have := hT.vertexLength_treeParent_add_one hvu₀
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      change T.dist u₀ p + 1 = T.dist u₀ v at this
      omega
    have hp_fix : psi p = p := by_contra fun hne ↦ by
      have := hv_min p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩); omega
    have hcpv' : hT.IsChild u₀ p (psi v) := by
      rw [← hp_fix, hT.isChild_def]
      exact ⟨psiT.map_rel_iff.mpr hcpv.adj, hanc _ _ hcpv.isAncestor⟩
    have hdisj : Disjoint (hT.sector u₀ v) (hT.sector u₀ (psi v)) :=
      hT.disjoint_sector_of_isChild_ne hcpv hcpv' hv_ne.symm
    have hlc : G.IsLeafConnecting :=
      (UnrootedNetwork.isLeafConnecting_rep_iff N₁.toUnrootedNetwork).mp N₁.isLeafConnecting
    obtain ⟨x, y, hx, hy, q, hq, hep⟩ :=
      ((RawUnrootedNetwork.isLeafConnecting_def _).mp hlc) s(p, v) (hTr.le hcpv.adj)
    have hnot_sec : ∀ ℓ, G.leafLab ℓ ≠ 0 → ℓ ∉ hT.sector u₀ v := fun ℓ hℓ hmem ↦ by
      have hm' : psi ℓ ∈ hT.sector u₀ (psi v) := hanc _ _ ((hT.mem_sector_iff).mp hmem)
      rw [hleaf ℓ hℓ] at hm'
      exact Set.disjoint_left.mp hdisj hmem hm'
    have hwalk : ∃ ℓ, ∃ w : G.adj.Walk v ℓ, ¬ ℓ ∈ hT.sector u₀ v ∧ p ∉ w.support := by
      rcases walk_split_avoiding hcpv.ne q hq hep with ⟨q₁, hq₁⟩ | ⟨q₂, hq₂⟩
      · exact ⟨x, q₁, hnot_sec x hx, hq₁⟩
      · exact ⟨y, q₂, hnot_sec y hy, hq₂⟩
    obtain ⟨ℓ, w, hℓ_out, hp_out⟩ := hwalk
    obtain ⟨a, b, hab, ha_sec, hb_out, hb_supp⟩ :=
      walk_exit w (hT.self_mem_sector u₀ v) hℓ_out
    have hbp : b ≠ p := fun h ↦ hp_out (h ▸ hb_supp)
    have ha_anc : hT.IsAncestor u₀ v a := (hT.mem_sector_iff).mp ha_sec
    have hanc_ba : hT.IsAncestor u₀ b a := (hTr.ancestor_or_ancestor hab).resolve_left fun hba ↦
      hb_out ((hT.mem_sector_iff).mpr (hT.isAncestor_trans ha_anc hba))
    have hanc_bv : hT.IsAncestor u₀ b v := by
      have hu := hT.uniquePath_append_of_mem_support ((hT.isAncestor_def u₀ v a).mp ha_anc)
      have hb_mem := (hT.isAncestor_def u₀ b a).mp hanc_ba
      rw [← hu, Walk.mem_support_append_iff] at hb_mem
      refine hb_mem.elim (fun hm ↦ (hT.isAncestor_def u₀ b v).mpr hm) fun hm ↦ False.elim ?_
      have d1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm
      have d2 := (hT.isAncestor_iff_dist_add_dist_eq).mp ha_anc
      have d3 := (hT.isAncestor_iff_dist_add_dist_eq).mp hanc_ba
      exact hb_out ((hT.mem_sector_iff).mpr
        ((hT.isAncestor_iff_dist_add_dist_eq).mpr (by omega)))
    have hanc_bp : hT.IsAncestor u₀ b p := ((hT.isAncestor_iff_eq_or_isAncestor_treeParent
      hvu₀).mp hanc_bv).resolve_left fun h ↦ hb_out (h ▸ hT.self_mem_sector u₀ v)
    have hdist_bp : T.dist u₀ b < T.dist u₀ p := by
      have := hT.vertexLength_lt_of_isAncestor_ne hanc_bp hbp
      simpa only [SimpleGraph.vertexLength_def] using this
    have hb_fix : psi b = b := by_contra fun hne ↦ by
      have := hv_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩); omega
    have hbu₀ : b ≠ u₀ := fun h ↦ by
      subst h
      have hdeg1 : G.adj.degree u₀ = 1 :=
        (G.leafLab_ne_zero_iff_degree_eq_one u₀).mp (by rw [(leafOneVertex_spec N₁ hn).1]; omega)
      obtain ⟨c_u, ⟨hc_u, hpc_u⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp
        ⟨(hT.mem_sector_iff).mpr hanc_bp, hbp.symm⟩
      have hdist_cu : T.dist u₀ c_u = 1 := by
        simpa [SimpleGraph.dist_self] using (hT.isChild_iff_adj_and_dist_eq.mp hc_u).2
      have hdist_p_cu : T.dist u₀ c_u ≤ T.dist u₀ p := by
        have := hT.vertexLength_le_of_isAncestor ((hT.mem_sector_iff).mp hpc_u)
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
        change T.dist u₀ c_u ≤ T.dist u₀ p at this; exact this
      have hdist_a0 : T.dist u₀ v ≤ T.dist u₀ a := by
        have := hT.vertexLength_le_of_isAncestor ha_anc
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
        change T.dist u₀ v ≤ T.dist u₀ a at this; exact this
      have hne_ac : a ≠ c_u := fun hac ↦ by
        have := congrArg (T.dist u₀) hac; omega
      have hc_mem : c_u ∈ G.adj.neighborFinset u₀ :=
        (SimpleGraph.mem_neighborFinset G.adj u₀ c_u).mpr (hTr.le hc_u.adj)
      have ha_mem : a ∈ G.adj.neighborFinset u₀ :=
        (SimpleGraph.mem_neighborFinset G.adj u₀ a).mpr hab.symm
      have hle2 : 2 ≤ (G.adj.neighborFinset u₀).card := calc
        2 = ({a, c_u} : Finset _).card := (Finset.card_pair hne_ac).symm
        _ ≤ (G.adj.neighborFinset u₀).card := Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨ha_mem, Finset.singleton_subset_iff.mpr hc_mem⟩)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hle2; omega
    let p_b := hT.treeParent u₀ b
    have hcp_b : hT.IsChild u₀ p_b b := hT.isChild_treeParent hbu₀
    obtain ⟨c_b, ⟨hc_b, hpc_b⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp
      ⟨(hT.mem_sector_iff).mpr hanc_bp, hbp.symm⟩
    have hdist_pb : T.dist u₀ p_b + 1 = T.dist u₀ b := by
      have := hT.vertexLength_treeParent_add_one hbu₀
      simpa only [SimpleGraph.vertexLength_def] using this
    have hdist_cb : T.dist u₀ c_b = T.dist u₀ b + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hc_b).2
    have hdist_p_cb : T.dist u₀ c_b ≤ T.dist u₀ p := by
      have := hT.vertexLength_le_of_isAncestor ((hT.mem_sector_iff).mp hpc_b)
      simpa only [SimpleGraph.vertexLength_def] using this
    have hdist_a : T.dist u₀ v ≤ T.dist u₀ a := by
      have := hT.vertexLength_le_of_isAncestor ha_anc
      simpa only [SimpleGraph.vertexLength_def] using this
    have hdist_psia : T.dist u₀ (psi a) = T.dist u₀ a := hdist a
    have hpsia_ne_a : psi a ≠ a := fun h ↦ by
      have hm' : psi a ∈ hT.sector u₀ (psi v) := hanc _ _ ha_anc
      rw [h] at hm'; exact Set.disjoint_left.mp hdisj ha_sec hm'
    have h4 : ({p_b, c_b, a, psi a} : Finset _) ⊆ G.adj.neighborFinset b := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hTr.le hcp_b.adj.symm
      · exact hTr.le hc_b.adj
      · exact hab.symm
      · have := psi.map_rel_iff.mpr hab.symm; rwa [hb_fix] at this
    have hnd4 : ({p_b, c_b, a, psi a} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hpsia_ne_a.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> have := congrArg (T.dist u₀) h <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> have := congrArg (T.dist u₀) h <;> omega
    have hcard_le :=
      (Finset.card_le_card h4).trans_eq (SimpleGraph.card_neighborFinset_eq_degree _ _)
    have hbin : G.adj.degree b ≤ 3 := by convert G.binary_degree b
    omega
  have hpi : π₁ = π₂ := Equiv.ext fun e ↦ by
    have hid : (psi : Fin (2 * n + 2 * r - 2) → Fin _) = id := funext hfix
    have he_mem : Sym2.map psi e.1 ∈ nonTreeEdges G T := by rw [hid, Sym2.map_id]; exact e.2
    have he_eq : (⟨Sym2.map psi e.1, he_mem⟩ : nonTreeEdges G T) = e :=
      Subtype.ext (by change Sym2.map psi e.1 = e.1; rw [hid, Sym2.map_id]; rfl)
    exact (iso.perm_map e).symm.trans (congrArg π₂ he_eq)
  subst hpi; rfl

/-- Setoid of Trémaux-labelled unrooted networks modulo isomorphism. -/
def uRetLabSetoid {n r : ℕ} (hn : 1 ≤ n) : Setoid (URetLabTuple (n := n) (r := r) hn) where
  r t₁ t₂ := Nonempty (URetLabIso t₁ t₂)
  iseqv := ⟨fun t ↦ ⟨URetLabIso.refl t⟩, fun ⟨i⟩ ↦ ⟨i.symm⟩, fun ⟨i₁⟩ ⟨i₂⟩ ↦ ⟨i₁.trans i₂⟩⟩

/-- Isomorphism classes of Trémaux-labelled leaf-connecting unrooted networks (`Λ^u_{n,r}`). -/
def URetLabNet {n r : ℕ} (hn : 1 ≤ n) : Type := Quotient (uRetLabSetoid (r := r) hn)

noncomputable instance instFiniteURetLabNet {n r : ℕ} (hn : 1 ≤ n) :
    Finite (URetLabNet (r := r) hn) :=
  Quotient.finite _

noncomputable instance instFintypeURetLabNet {n r : ℕ} (hn : 1 ≤ n) :
    Fintype (URetLabNet (r := r) hn) :=
  Fintype.ofFinite _

/-- Bijection between Trémaux-labelled tuples and isomorphism classes (`prop:u-num-networks` (a)).
-/
noncomputable def uRetLabTupleEquivURetLabNet {n r : ℕ} (hn : 1 ≤ n) :
    URetLabTuple (n := n) (r := r) hn ≃ URetLabNet (r := r) hn :=
  Equiv.ofBijective (Quotient.mk _)
    ⟨fun _ _ h ↦ let ⟨iso⟩ := Quotient.exact h; uRetLabIso_eq iso, Quotient.exists_rep⟩

/-- Exact cardinality `|Λ^u_{n,r}| = |𝒩^u_{n,r}| * r!`. -/
theorem card_uRetLabNet {n r : ℕ} (hn : 1 ≤ n) :
    Fintype.card (URetLabNet (r := r) hn) = Fintype.card (LeafConnectingNetwork n r) * r ! := by
  rw [← Fintype.card_congr (uRetLabTupleEquivURetLabNet hn), card_uRetLabTuple]

end TremauxLabelling

/-! ### 2. Unrooted Tree Injection `τ^u` and `prop:u-num-networks` -/

section UnrootedTau

private lemma existsUnique_lt_pair_of_edge {n : ℕ} (e : Sym2 (Fin n)) (hnd : ¬ e.IsDiag) :
    ∃ u v : Fin n, u < v ∧ s(u, v) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := hnd
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact ⟨a, b, hlt, rfl⟩
    · exact (hne heq).elim
    · exact ⟨b, a, hgt, Sym2.eq_swap⟩

private lemma not_isDiag_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ¬ e.IsDiag :=
  Sym2.inductionOn e (fun _ _ h ↦ G.ne_of_adj h) he

private noncomputable def edgeEndpoints {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) (k : Fin r) :
    Fin (2 * n + 2 * r - 2) × Fin (2 * n + 2 * r - 2) :=
  let h := existsUnique_lt_pair_of_edge (t.2.symm k).1
    (not_isDiag_of_mem_edgeSet (mem_nonTreeEdges.mp (t.2.symm k).2).1)
  (h.choose, h.choose_spec.choose)

private lemma edgeEndpoints_spec {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) (k : Fin r) :
    (edgeEndpoints t k).1 < (edgeEndpoints t k).2 ∧
      s((edgeEndpoints t k).1, (edgeEndpoints t k).2) = (t.2.symm k).1 :=
  let h := existsUnique_lt_pair_of_edge (t.2.symm k).1
    (not_isDiag_of_mem_edgeSet (mem_nonTreeEdges.mp (t.2.symm k).2).1)
  h.choose_spec.choose_spec

private abbrev UTauVert (n r : ℕ) : Type := Fin (2 * n + 2 * r - 2) ⊕ Fin r ⊕ Fin r

private noncomputable def uTauAdj {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) : SimpleGraph (UTauVert n r) where
  Adj
  | .inl u, .inl v => (canonTremaux hn t.1).1.Adj u v
  | .inl u, .inr (.inl k) => u = (edgeEndpoints t k).1
  | .inr (.inl k), .inl u => u = (edgeEndpoints t k).1
  | .inl u, .inr (.inr k) => u = (edgeEndpoints t k).2
  | .inr (.inr k), .inl u => u = (edgeEndpoints t k).2
  | _, _ => False
  symm := ⟨by
    rintro (u | k | k) (v | k' | k') h
    exacts [h.symm, h, h, h, False.elim h, False.elim h, h, False.elim h, False.elim h]⟩
  loopless := ⟨by
    rintro (u | k | k) h
    exacts [(canonTremaux hn t.1).1.ne_of_adj h rfl, False.elim h, False.elim h]⟩

private noncomputable def uTauLeafLab {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) : UTauVert n r → ℕ
  | .inl v => t.1.toUnrootedNetwork.rep.1.leafLab v
  | .inr (.inl k) => n + 2 * k.1 + 1
  | .inr (.inr k) => n + 2 * k.1 + 2

private lemma uTauAdj_degree_inl {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) (v : Fin (2 * n + 2 * r - 2))
    [Fintype ((uTauAdj t).neighborSet (.inl v))]
    [Fintype (t.1.toUnrootedNetwork.rep.1.adj.neighborSet v)] :
    (uTauAdj t).degree (.inl v) = t.1.toUnrootedNetwork.rep.1.adj.degree v := by
  classical
  let G := t.1.toUnrootedNetwork.rep.1
  let T := (canonTremaux hn t.1).1; let hTr := (canonTremaux hn t.1).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let f : UTauVert n r → Fin (2 * n + 2 * r - 2) := fun
    | .inl w => w | .inr (.inl k) => (edgeEndpoints t k).2 | .inr (.inr k) => (edgeEndpoints t k).1
  refine Finset.card_bij (fun x _ ↦ f x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun w hw ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    rcases x with w | k | k
    · exact hTr.le hx
    · have hspec := (edgeEndpoints_spec t k).2
      have he : s(v, (edgeEndpoints t k).2) ∈ G.adj.edgeSet := by
        have := (hx : v = (edgeEndpoints t k).1)
        rw [this, hspec]; exact (mem_nonTreeEdges.mp (t.2.symm k).2).1
      exact he
    · have hspec := (edgeEndpoints_spec t k).2
      have he : s((edgeEndpoints t k).1, v) ∈ G.adj.edgeSet := by
        have := (hx : v = (edgeEndpoints t k).2)
        rw [this, hspec]; exact (mem_nonTreeEdges.mp (t.2.symm k).2).1
      exact he.symm
  · rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
    have hnotT : ∀ k : Fin r, ¬ T.Adj (edgeEndpoints t k).1 (edgeEndpoints t k).2 := fun k ht ↦
      (mem_nonTreeEdges.mp (t.2.symm k).2).2 ((edgeEndpoints_spec t k).2 ▸ ht)
    rcases x₁ with w₁ | k₁ | k₁ <;> rcases x₂ with w₂ | k₂ | k₂ <;> dsimp only [f] at heq
    · subst heq; rfl
    · exact absurd (by subst w₁; rw [← (hx₂ : v = (edgeEndpoints t k₂).1)]; exact hx₁) (hnotT k₂)
    · exact absurd (by subst w₁; rw [← (hx₂ : v = (edgeEndpoints t k₂).2)]; exact hx₁.symm)
        (hnotT k₂)
    · exact absurd (by subst w₂; rw [← (hx₁ : v = (edgeEndpoints t k₁).1)]; exact hx₂) (hnotT k₁)
    · have hv1 : v = (edgeEndpoints t k₁).1 := hx₁
      have hv2 : v = (edgeEndpoints t k₂).1 := hx₂
      have hs : (t.2.symm k₁).1 = (t.2.symm k₂).1 := by
        rw [← (edgeEndpoints_spec t k₁).2, ← (edgeEndpoints_spec t k₂).2, ← hv1, ← hv2, heq]
      obtain rfl := t.2.symm.injective (Subtype.ext hs); rfl
    · have h1 := (edgeEndpoints_spec t k₁).1; have h2 := (edgeEndpoints_spec t k₂).1
      have hv1 : v = (edgeEndpoints t k₁).1 := hx₁
      have hv2 : v = (edgeEndpoints t k₂).2 := hx₂
      omega
    · exact absurd (by subst w₂; rw [← (hx₁ : v = (edgeEndpoints t k₁).2)]; exact hx₂.symm)
        (hnotT k₁)
    · have h1 := (edgeEndpoints_spec t k₁).1; have h2 := (edgeEndpoints_spec t k₂).1
      have hv1 : v = (edgeEndpoints t k₁).2 := hx₁
      have hv2 : v = (edgeEndpoints t k₂).1 := hx₂
      omega
    · have hv1 : v = (edgeEndpoints t k₁).2 := hx₁
      have hv2 : v = (edgeEndpoints t k₂).2 := hx₂
      have hs : (t.2.symm k₁).1 = (t.2.symm k₂).1 := by
        rw [← (edgeEndpoints_spec t k₁).2, ← (edgeEndpoints_spec t k₂).2, ← hv1, ← hv2, heq]
      obtain rfl := t.2.symm.injective (Subtype.ext hs); rfl
  · rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases htw : T.Adj v w
    · exact ⟨.inl w, (SimpleGraph.mem_neighborFinset _ _ _).mpr htw, rfl⟩
    · have hmem : s(v, w) ∈ nonTreeEdges G T := mem_nonTreeEdges.mpr ⟨hw, htw⟩
      let k := t.2 ⟨s(v, w), hmem⟩
      have hspec : s((edgeEndpoints t k).1, (edgeEndpoints t k).2) = s(v, w) :=
        (edgeEndpoints_spec t k).2.trans (congrArg Subtype.val (t.2.symm_apply_apply _))
      have hlt := (edgeEndpoints_spec t k).1
      rw [Sym2.eq_iff] at hspec
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨.inr (.inl k), (SimpleGraph.mem_neighborFinset _ _ _).mpr h1.symm, h2⟩
      · exact ⟨.inr (.inr k), (SimpleGraph.mem_neighborFinset _ _ _).mpr h2.symm, h1⟩

private lemma uTauAdj_degree_inr_inl {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) (k : Fin r)
    [Fintype ((uTauAdj t).neighborSet (.inr (.inl k)))] :
    (uTauAdj t).degree (.inr (.inl k)) = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (uTauAdj t).neighborFinset (.inr (.inl k)) =
    {.inl (edgeEndpoints t k).1} from by
    ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases x with u | k' | k' <;> simp [uTauAdj], Finset.card_singleton]

private lemma uTauAdj_degree_inr_inr {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) (k : Fin r)
    [Fintype ((uTauAdj t).neighborSet (.inr (.inr k)))] :
    (uTauAdj t).degree (.inr (.inr k)) = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (uTauAdj t).neighborFinset (.inr (.inr k)) =
    {.inl (edgeEndpoints t k).2} from by
    ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rcases x with u | k' | k' <;> simp [uTauAdj], Finset.card_singleton]

private lemma uTauLeafLab_unique_gt {n r : ℕ} {hn : 1 ≤ n}
    {t₁ t₂ : URetLabTuple (n := n) (r := r) hn} {x y : UTauVert n r} {m : ℕ}
    (hm : n < m) (hx : uTauLeafLab t₁ x = m) (hy : uTauLeafLab t₂ y = m) : x = y := by
  rcases x with u | k₁ | k₁ <;> rcases y with v | k₂ | k₂ <;> dsimp [uTauLeafLab] at hx hy <;>
    first | (have := t₁.1.toUnrootedNetwork.rep.1.leafLab_le u; omega) |
      (have := t₂.1.toUnrootedNetwork.rep.1.leafLab_le v; omega) |
      omega | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega)) |
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

private noncomputable def uTauRaw {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) : RawUnrootedNetwork (n + 2 * r) (UTauVert n r) :=
  let G := t.1.toUnrootedNetwork.rep.1; let hT := (canonTremaux hn t.1).2.isTree
  have hdeg_inl' : ∀ (v : Fin (2 * n + 2 * r - 2))
      [Fintype ((uTauAdj t).neighborSet (.inl v))] [Fintype (G.adj.neighborSet v)],
      (uTauAdj t).degree (.inl v) = G.adj.degree v := fun v ↦ uTauAdj_degree_inl t v
  have hdeg_il : ∀ (k : Fin r) [Fintype ((uTauAdj t).neighborSet (.inr (.inl k)))],
      (uTauAdj t).degree (.inr (.inl k)) = 1 := fun k ↦ uTauAdj_degree_inr_inl t k
  have hdeg_ir : ∀ (k : Fin r) [Fintype ((uTauAdj t).neighborSet (.inr (.inr k)))],
      (uTauAdj t).degree (.inr (.inr k)) = 1 := fun k ↦ uTauAdj_degree_inr_inr t k
  { adj := uTauAdj t, leafLab := uTauLeafLab t
    connected := by
      have hreach_inl : ∀ u v : Fin (2 * n + 2 * r - 2),
          (uTauAdj t).Reachable (.inl u) (.inl v) := fun u v ↦ by
        obtain ⟨p⟩ := hT.connected u v; induction p with
        | nil => exact .rfl
        | @cons _ _ _ h _ ih =>
          exact (Adj.reachable (show (uTauAdj t).Adj (.inl _) (.inl _) from h)).trans ih
      have h0 : Fin (2 * n + 2 * r - 2) := leafOneVertex t.1 hn
      refine SimpleGraph.Connected.mk (nonempty := ⟨.inl h0⟩) fun x y ↦ ?_
      have hx0 : ∀ z : UTauVert n r, (uTauAdj t).Reachable (.inl h0) z := by
        rintro (v | k | k)
        · exact hreach_inl h0 v
        · exact (hreach_inl h0 _).trans (Adj.reachable (show (uTauAdj t).Adj _ _ from rfl))
        · exact (hreach_inl h0 _).trans (Adj.reachable (show (uTauAdj t).Adj _ _ from rfl))
      exact (hx0 x).symm.trans (hx0 y)
    leaf_iff_degree_one
      | .inl v => by
        classical
        change G.leafLab v ≠ 0 ↔ (uTauAdj t).degree (.inl v) = 1
        rw [hdeg_inl' v]; exact G.leafLab_ne_zero_iff_degree_eq_one v
      | .inr (.inl k) => by
        classical
        change n + 2 * k.1 + 1 ≠ 0 ↔ (uTauAdj t).degree (.inr (.inl k)) = 1
        rw [hdeg_il k]; omega
      | .inr (.inr k) => by
        classical
        change n + 2 * k.1 + 2 ≠ 0 ↔ (uTauAdj t).degree (.inr (.inr k)) = 1
        rw [hdeg_ir k]; omega
    internal_three_le_degree
      | .inl v, hv => by
        classical
        rw [hdeg_inl' v]; exact G.degree_eq_three_of_leafLab_eq_zero hv |>.symm.le
      | .inr (.inl k), hv | .inr (.inr k), hv => by dsimp [uTauLeafLab] at hv; omega
    binary_degree
      | .inl v => by classical rw [hdeg_inl' v]; convert G.binary_degree v
      | .inr (.inl k) => by classical rw [hdeg_il k]; omega
      | .inr (.inr k) => by classical rw [hdeg_ir k]; omega
    leafLab_le
      | .inl v => (G.leafLab_le v).trans (Nat.le_add_right n (2 * r))
      | .inr (.inl k) | .inr (.inr k) => by dsimp [uTauLeafLab]; have := k.isLt; omega
    existsUnique_leafLab m hm1 hmn := by
      by_cases hle : m ≤ n
      · obtain ⟨v, hv, huniq⟩ := G.existsUnique_leafLab m hm1 hle
        refine ⟨.inl v, hv, fun x hx ↦ ?_⟩
        rcases x with w | k | k
        · exact congrArg Sum.inl (huniq w hx)
        all_goals dsimp [uTauLeafLab] at hx; omega
      · let k : Fin r := ⟨(m - (n + 1)) / 2, by omega⟩
        by_cases he : (m - (n + 1)) % 2 = 0
        · refine ⟨.inr (.inl k), ?_, fun _ h ↦ uTauLeafLab_unique_gt (t₂ := t) (by omega) h ?_⟩ <;>
            (dsimp [uTauLeafLab, k]; omega)
        · refine ⟨.inr (.inr k), ?_, fun _ h ↦ uTauLeafLab_unique_gt (t₂ := t) (by omega) h ?_⟩ <;>
            (dsimp [uTauLeafLab, k]; omega) }

private lemma uTauRaw_reticCount {n r : ℕ} {hn : 1 ≤ n}
    (t : URetLabTuple (n := n) (r := r) hn) : (uTauRaw t).reticCount = 0 := by
  classical
  let G := t.1.toUnrootedNetwork.rep.1
  have hsum_T := SimpleGraph.sum_degrees_eq_twice_card_edges (uTauAdj t)
  have hsum_G := SimpleGraph.sum_degrees_eq_twice_card_edges G.adj
  have hsum_eq : ∑ x : UTauVert n r, (uTauAdj t).degree x =
      (∑ v : Fin (2 * n + 2 * r - 2), G.adj.degree v) + r + r := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun v _ ↦ uTauAdj_degree_inl t v
      · simp_rw [uTauAdj_degree_inr_inl]; simp
    · simp_rw [uTauAdj_degree_inr_inr]; simp
  have hretG : G.reticCount = r := t.1.toUnrootedNetwork.rep.2
  have hcard_G : #G.adj.edgeFinset = 2 * n + 3 * r - 3 := by
    have := G.card_edges_eq; rw [hretG] at this; convert this
  have h2nr : 2 ≤ n + r := by have := G.two_le_n_add_reticCount; omega
  have hv_card : Fintype.card (UTauVert n r) = 2 * n + 4 * r - 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hret_eq := (uTauRaw t).reticCount_eq
  change (uTauRaw t).reticCount = #(uTauAdj t).edgeFinset + 1 - Fintype.card (UTauVert n r)
    at hret_eq
  rw [hret_eq]
  omega

/-- Injective map from `URetLabNet hn` into `UnrootedTree (n + 2 * r)` (`prop:u-num-networks` (b),
`main.tex:1073-1083`). -/
noncomputable def uTauMap {n r : ℕ} {hn : 1 ≤ n} :
    URetLabNet (n := n) (r := r) hn → UnrootedTree (n + 2 * r) :=
  Quotient.lift (fun t ↦ UnrootedNetwork.mk (uTauRaw t) (uTauRaw_reticCount t))
    (fun _ _ ⟨iso⟩ ↦ by rw [uRetLabIso_eq iso])

/-- Injectivity of `uTauMap` (`main.tex:1080-1083`). -/
theorem uTauMap_injective {n r : ℕ} (hn : 1 ≤ n) :
    Function.Injective (uTauMap (n := n) (r := r) (hn := hn)) := by
  refine Quotient.ind fun t₁ ↦ Quotient.ind fun t₂ heq ↦ ?_
  change UnrootedNetwork.mk (uTauRaw t₁) _ = UnrootedNetwork.mk (uTauRaw t₂) _ at heq
  obtain ⟨ψ⟩ := (UnrootedNetwork.mk_eq_mk_iff _ _).mp heq
  have hfix_il : ∀ k : Fin r, ψ.toSimpleGraphIso (.inr (.inl k)) = .inr (.inl k) := fun k ↦
    uTauLeafLab_unique_gt (t₂ := t₁) (m := n + 2 * k.1 + 1) (by omega) (ψ.leafLab_map _) rfl
  have hfix_ir : ∀ k : Fin r, ψ.toSimpleGraphIso (.inr (.inr k)) = .inr (.inr k) := fun k ↦
    uTauLeafLab_unique_gt (t₂ := t₁) (m := n + 2 * k.1 + 2) (by omega) (ψ.leafLab_map _) rfl
  have hinl_map : ∀ v : Fin (2 * n + 2 * r - 2),
      ∃ w : Fin (2 * n + 2 * r - 2), ψ.toSimpleGraphIso (.inl v) = .inl w := fun v ↦ by
    rcases hx : ψ.toSimpleGraphIso (.inl v) with w | k | k
    · exact ⟨w, rfl⟩
    · exact absurd (ψ.toSimpleGraphIso.injective (hx.trans (hfix_il k).symm)) (by simp)
    · exact absurd (ψ.toSimpleGraphIso.injective (hx.trans (hfix_ir k).symm)) (by simp)
  let e₀ : Fin (2 * n + 2 * r - 2) ≃ Fin (2 * n + 2 * r - 2) :=
    Equiv.ofBijective (fun v ↦ (hinl_map v).choose) (Finite.injective_iff_bijective.mp fun v₁ v₂ h ↦
      Sum.inl.inj (ψ.toSimpleGraphIso.injective
        ((hinl_map v₁).choose_spec.trans (by rw [h, ← (hinl_map v₂).choose_spec]))))
  have he_eq : ∀ v, ψ.toSimpleGraphIso (.inl v) = .inl (e₀ v) := fun v ↦ (hinl_map v).choose_spec
  have hadj_iff : ∀ x y, (uTauAdj t₁).Adj x y ↔
      (uTauAdj t₂).Adj (ψ.toSimpleGraphIso x) (ψ.toSimpleGraphIso y) :=
    fun x y ↦ (ψ.toSimpleGraphIso.map_rel_iff (a := x) (b := y)).symm
  have htree_map : ∀ u v, (canonTremaux hn t₁.1).1.Adj u v ↔
      (canonTremaux hn t₂.1).1.Adj (e₀ u) (e₀ v) := fun u v ↦ by
    have h := hadj_iff (.inl u) (.inl v); rwa [he_eq, he_eq] at h
  have hlo : ∀ k : Fin r, e₀ (edgeEndpoints t₁ k).1 = (edgeEndpoints t₂ k).1 := fun k ↦ by
    have h := (hadj_iff (.inl (edgeEndpoints t₁ k).1) (.inr (.inl k))).mp rfl
    rwa [he_eq, hfix_il] at h
  have hhi : ∀ k : Fin r, e₀ (edgeEndpoints t₁ k).2 = (edgeEndpoints t₂ k).2 := fun k ↦ by
    have h := (hadj_iff (.inl (edgeEndpoints t₁ k).2) (.inr (.inr k))).mp rfl
    rwa [he_eq, hfix_ir] at h
  have hedge_k : ∀ k : Fin r, Sym2.map e₀ (t₁.2.symm k).1 = (t₂.2.symm k).1 := fun k ↦ by
    rw [← (edgeEndpoints_spec t₁ k).2, ← (edgeEndpoints_spec t₂ k).2, Sym2.map_mk, hlo k, hhi k]
  have hG_adj : ∀ u v, t₁.1.toUnrootedNetwork.rep.1.adj.Adj u v ↔
      t₂.1.toUnrootedNetwork.rep.1.adj.Adj (e₀ u) (e₀ v) := by
    have fwd : ∀ {N₁ N₂ : LeafConnectingNetwork n r}
        (tₐ : URetLabTuple (n := n) (r := r) hn) (t_b : URetLabTuple (n := n) (r := r) hn)
        (g : Fin (2 * n + 2 * r - 2) → Fin (2 * n + 2 * r - 2)),
        tₐ.1 = N₁ → t_b.1 = N₂ →
        (∀ u v, (canonTremaux hn tₐ.1).1.Adj u v → (canonTremaux hn t_b.1).1.Adj (g u) (g v)) →
        (∀ k : Fin r, Sym2.map g (tₐ.2.symm k).1 = (t_b.2.symm k).1) →
        ∀ u v, tₐ.1.toUnrootedNetwork.rep.1.adj.Adj u v →
          t_b.1.toUnrootedNetwork.rep.1.adj.Adj (g u) (g v) := by
      intro _ _ tₐ t_b g _ _ htm hpk u v huv
      by_cases ht : (canonTremaux hn tₐ.1).1.Adj u v
      · exact (canonTremaux hn t_b.1).2.le (htm u v ht)
      · let e : nonTreeEdges tₐ.1.toUnrootedNetwork.rep.1 (canonTremaux hn tₐ.1).1 :=
          ⟨s(u, v), mem_nonTreeEdges.mpr ⟨huv, ht⟩⟩
        have hk := congrArg (Sym2.map g ∘ Subtype.val) (tₐ.2.symm_apply_apply e)
        dsimp [e] at hk; rw [hpk (tₐ.2 e)] at hk
        have hmem := (mem_nonTreeEdges.mp (t_b.2.symm (tₐ.2 e)).2).1
        rw [hk] at hmem; exact hmem
    refine fun u v ↦ ⟨fwd t₁ t₂ e₀ rfl rfl (fun a b ↦ (htree_map a b).mp) hedge_k u v,
      fun huv ↦ ?_⟩
    have hback := fwd t₂ t₁ e₀.symm rfl rfl (fun a b h ↦ by
        rw [htree_map, e₀.apply_symm_apply, e₀.apply_symm_apply]; exact h)
      (fun k ↦ by
        rw [← hedge_k k, Sym2.map_map]
        have hcomp : e₀.symm ∘ e₀ = id := funext e₀.symm_apply_apply
        rw [hcomp, Sym2.map_id]; rfl)
      (e₀ u) (e₀ v) huv
    simpa only [e₀.symm_apply_apply] using hback
  let isoG : t₁.1.toUnrootedNetwork.rep.1.adj ≃g t₂.1.toUnrootedNetwork.rep.1.adj :=
    ⟨e₀, fun {a b} ↦ (hG_adj a b).symm⟩
  refine Quotient.sound ⟨{
    toSimpleGraphIso := isoG
    leafLab_map := fun v ↦ by
      have h := ψ.leafLab_map (.inl v); change uTauLeafLab t₂ _ = uTauLeafLab t₁ (.inl v) at h
      rwa [he_eq] at h
    tree_map := htree_map
    perm_map := fun e ↦ by
      let k := t₁.2 e
      have he_map : Sym2.map isoG e.1 = (t₂.2.symm k).1 := by
        have hsym := congrArg Subtype.val (t₁.2.symm_apply_apply e)
        rw [← hsym]; exact hedge_k k
      exact (congrArg t₂.2 (Subtype.ext he_map :
        (⟨Sym2.map isoG e.1, _⟩ :
          nonTreeEdges t₂.1.toUnrootedNetwork.rep.1 (canonTremaux hn t₂.1).1) =
          t₂.2.symm k)).trans (t₂.2.apply_symm_apply k) }⟩

/-- Counting inequality `|𝒩^u_{n,r}| * r! ≤ (2n + 4r - 5)!!` for `1 ≤ n` (`main.tex:1061-1066`).
-/
theorem card_leafConnectingNetwork_mul_factorial_le {n r : ℕ} (hn : 1 ≤ n) :
    Fintype.card (LeafConnectingNetwork n r) * r ! ≤ (2 * n + 4 * r - 5)‼ := by
  by_cases h10 : n = 1 ∧ r = 0
  · obtain ⟨rfl, rfl⟩ := h10
    have : IsEmpty (LeafConnectingNetwork 1 0) :=
      ⟨fun N ↦ by have := N.rep.1.two_le_n_add_reticCount; rw [N.rep.2] at this; omega⟩
    simp
  · rw [← card_uRetLabNet hn]
    calc Fintype.card (URetLabNet (r := r) hn)
        ≤ Fintype.card (UnrootedTree (n + 2 * r)) :=
          Fintype.card_le_of_injective (uTauMap (hn := hn)) (uTauMap_injective hn)
      _ = (2 * (n + 2 * r) - 5)‼ := card_unrootedTree (by omega)
      _ = (2 * n + 4 * r - 5)‼ := by ring_nf

private lemma doubleFactorial_le_binom_mul_factorial_unrooted {n r : ℕ}
    (hn : 1 ≤ n) (hr : 2 ≤ r) :
    (2 * n + 4 * r - 5)‼ ≤ n ! * (r - 2)! * 2 ^ (2 * n + 6 * r - 6) * r ! := by
  let k := n + 2 * r - 2
  have hdb : (2 * n + 4 * r - 5)‼ * (2 ^ k * k !) = (2 * k)! := by
    rw [show 2 * n + 4 * r - 5 = 2 * k - 1 by omega, Nat.factorial_two_mul, mul_assoc]
  have hb1 := obs_binom_bound k k; rw [← two_mul] at hb1
  have hstep1 : (2 * n + 4 * r - 5)‼ ≤ 2 ^ k * k ! := Nat.le_of_mul_le_mul_right
    (calc (2 * n + 4 * r - 5)‼ * (2 ^ k * k !) = (2 * k)! := hdb
      _ ≤ 2 ^ (2 * k) * k ! * k ! := hb1
      _ = (2 ^ k * k !) * (2 ^ k * k !) := by rw [two_mul, pow_add]; ring) (by positivity)
  have hb2 := obs_binom_bound n (2 * r - 2)
  rw [show n + (2 * r - 2) = k by omega] at hb2
  have hb3 := obs_binom_bound r (r - 2)
  rw [show r + (r - 2) = 2 * r - 2 by omega] at hb3
  have hpow : 2 ^ k * (2 ^ k * 2 ^ (2 * r - 2)) = 2 ^ (2 * n + 6 * r - 6) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (2 * n + 4 * r - 5)‼ ≤ 2 ^ k * k ! := hstep1
    _ ≤ 2 ^ k * (2 ^ k * n ! * (2 * r - 2)!) := by gcongr
    _ ≤ 2 ^ k * (2 ^ k * n ! * (2 ^ (2 * r - 2) * r ! * (r - 2)!)) := by gcongr
    _ = n ! * (r - 2)! * (2 ^ k * (2 ^ k * 2 ^ (2 * r - 2))) * r ! := by ring
    _ = n ! * (r - 2)! * 2 ^ (2 * n + 6 * r - 6) * r ! := by rw [hpow]

private lemma doubleFactorial_le_binom_mul_factorial_unrooted_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1)‼ ≤ n ! * 2 ^ (2 * n) := by
  have hdb : (2 * n - 1)‼ * (2 ^ n * n !) = (2 * n)! := by
    rw [Nat.factorial_two_mul, mul_assoc]
  have hb1 := obs_binom_bound n n; rw [← two_mul] at hb1
  have hstep1 : (2 * n - 1)‼ ≤ 2 ^ n * n ! := Nat.le_of_mul_le_mul_right
    (calc (2 * n - 1)‼ * (2 ^ n * n !) = (2 * n)! := hdb
      _ ≤ 2 ^ (2 * n) * n ! * n ! := hb1
      _ = (2 ^ n * n !) * (2 ^ n * n !) := by rw [two_mul, pow_add]; ring) (by positivity)
  have hpow_le : 2 ^ n ≤ 2 ^ (2 * n) := pow_le_pow_right₀ (by omega) (by omega)
  calc (2 * n - 1)‼ ≤ 2 ^ n * n ! := hstep1
    _ ≤ 2 ^ (2 * n) * n ! := by gcongr
    _ = n ! * 2 ^ (2 * n) := mul_comm _ _

/-- Upper bound `|𝒩^u_{n,r}| ≤ n! * (r - 2)! * 2^(2n + 6r - 6)` in `ℕ` for `n ≥ 1`, `r ≥ 2`
(`main.tex:1026, 1130`). -/
theorem card_leafConnectingNetwork_le {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    Fintype.card (LeafConnectingNetwork n r) ≤ n ! * (r - 2)! * 2 ^ (2 * n + 6 * r - 6) :=
  Nat.le_of_mul_le_mul_right
    ((card_leafConnectingNetwork_mul_factorial_le hn).trans
      (doubleFactorial_le_binom_mul_factorial_unrooted hn hr))
    (Nat.factorial_pos r)

/-- Upper bound `|𝒩^u_{n,1}| ≤ n! * 2^(2n)` in `ℕ` (`r = 1` companion to `prop:u-num-networks`
avoiding `(-1)!`). -/
theorem card_leafConnectingNetwork_one_le {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (LeafConnectingNetwork n 1) ≤ n ! * 2 ^ (2 * n) := by
  have hmul := card_leafConnectingNetwork_mul_factorial_le (n := n) (r := 1) hn
  rw [Nat.factorial_one, mul_one, show 2 * n + 4 * 1 - 5 = 2 * n - 1 by omega] at hmul
  exact hmul.trans (doubleFactorial_le_binom_mul_factorial_unrooted_one hn)

/-- Proposition `prop:u-num-networks` (`main.tex:1021-1027`, sharp `r ≥ 2` repair): for `n ≥ 1`
and `r ≥ 2`, `|𝒩^u_{n,r}| ≤ (2n + 4r - 5)!! / r! ≤ n! * (r - 2)! * 2^(2n + 6r - 6)`. -/
theorem prop_u_num_networks {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    (Fintype.card (LeafConnectingNetwork n r) : ℝ) ≤
        ((2 * n + 4 * r - 5)‼ : ℝ) / (r ! : ℝ) ∧
      ((2 * n + 4 * r - 5)‼ : ℝ) / (r ! : ℝ) ≤
        (n ! : ℝ) * ((r - 2)! : ℝ) * (2 : ℝ) ^ (2 * n + 6 * r - 6) := by
  have hr_pos : (0 : ℝ) < (r ! : ℝ) := by positivity
  refine ⟨(le_div_iff₀ hr_pos).mpr ?_, (div_le_iff₀ hr_pos).mpr ?_⟩
  · exact_mod_cast card_leafConnectingNetwork_mul_factorial_le hn
  · exact_mod_cast doubleFactorial_le_binom_mul_factorial_unrooted hn hr

/-- Companion to `prop:u-num-networks` for `n ≥ 1` and `r = 1` without `(-1)!`:
`|𝒩^u_{n,1}| ≤ (2n - 1)!! ≤ n! * 2^(2n)`. -/
theorem prop_u_num_networks_one {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (LeafConnectingNetwork n 1) : ℝ) ≤ ((2 * n - 1)‼ : ℝ) ∧
      ((2 * n - 1)‼ : ℝ) ≤ (n ! : ℝ) * (2 : ℝ) ^ (2 * n) := by
  have hmul := card_leafConnectingNetwork_mul_factorial_le (n := n) (r := 1) hn
  rw [Nat.factorial_one, mul_one, show 2 * n + 4 * 1 - 5 = 2 * n - 1 by omega] at hmul
  exact ⟨by exact_mod_cast hmul,
    by exact_mod_cast doubleFactorial_le_binom_mul_factorial_unrooted_one hn⟩

end UnrootedTau

end Papers.arxiv_2508_21749

