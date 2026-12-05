module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.ExtremalTrees

/-!
# Leaf-Count Helpers, Distance Lifting, and Ma–Chen Leaf Lower Bound

Leaf-counting and metric helpers on trees, lower bounds on distances between pendant paths in
$H \circ P_k$, lifting $(d - 1)$-dominating sets from $T - L(T)$ to $T$, and the $d = 2$ Ma–Chen
leaf lower bound $|V(T - L(T))| \le 2\gamma_2^1(T)$ for $T - L(T) \in \zeta_1$, used in Section 4
(`thm:trees-upper-bound-leaves-gamma_d^1`, `cor:trees-upper-bound-leaves-gamma_d^0`) of Csilla
Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `two_le_ncard_leafSet_of_isTree`, `ncard_leafSet_pathGraph`,
  `ncard_leafSet_of_isPathCoronaTree`: leaf counts of trees, paths, and $\mathcal{T}_d$-trees.
- `pathCorona_dist_inr_inr_ge`: distance lower bound between pendant paths in $H \circ P_k$.
- `indepDistDomNum_le_induce_compl_leafSet`, `distDomNum_le_induce_compl_leafSet`: lifting a
  $(d - 1)$-dominating set of $T - L(T)$ to a $d$-dominating set of $T$.
- `maChenTree_compl_leafSet_lower_bound`: $|V(T - L(T))| \le 2\gamma_2^1(T)$ whenever
  $T - L(T) \in \zeta_1$.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Leaf Counts, Induced-Subtree Metric, and $P_k$-Corona Distances -/

section LeafHelpers

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

lemma two_le_ncard_leafSet_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) : 2 ≤ T.leafSet.ncard := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, v₀, hne₀⟩ := exists_pair_ne V
  have hdiam_pos : 1 ≤ T.diam := by
    have h1 : 1 ≤ T.dist u₀ v₀ :=
      Nat.pos_of_ne_zero fun h0 ↦ hne₀ (hT.connected.dist_eq_zero_iff.mp h0)
    exact h1.trans (T.dist_le_diam (connected_iff_ediam_ne_top.mp hT.connected))
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
  have hps : p.length = T.diam := hp.trans hxy
  have hne : x ≠ y := fun h ↦ by subst h; simp at hxy; omega
  have hy_deg : T.degree y = 1 := degree_diam_endpoint_eq_one hT rfl hdiam_pos p hp hps
  have hp_rev : p.reverse.length = T.dist y x := by
    rw [Walk.length_reverse, SimpleGraph.dist_comm, hp]
  have hx_deg : T.degree x = 1 :=
    degree_diam_endpoint_eq_one hT rfl hdiam_pos p.reverse hp_rev (by rw [Walk.length_reverse, hps])
  have hx_mem : x ∈ T.leafFinset := mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr hx_deg)
  have hy_mem : y ∈ T.leafFinset := mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr hy_deg)
  have hsub : ({x, y} : Finset V) ⊆ T.leafFinset := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [← T.card_leafFinset_eq_ncard_leafSet]
  exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub

lemma ncard_leafSet_pathGraph {k : ℕ} (hk : 2 ≤ k) : (pathGraph k).leafSet.ncard = 2 := by
  classical
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have ha_deg : (pathGraph k).degree a = 1 := by
    have hle := (pathGraph_degree_le_one_iff hk a).mpr (Or.inl rfl)
    have hge : 1 ≤ (pathGraph k).degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨⟨1, by omega⟩, mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩
    omega
  have hb_deg : (pathGraph k).degree b = 1 := by
    have hle := (pathGraph_degree_le_one_iff hk b).mpr (Or.inr rfl)
    have hge : 1 ≤ (pathGraph k).degree b := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr
        ⟨⟨k - 2, by omega⟩, mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inr (by dsimp [b]; omega)))⟩
    omega
  have hset : (pathGraph k).leafFinset = {a, b} := by
    ext i
    rw [mem_leafFinset, isLeaf_iff_degree_eq_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hdeg
      rcases (pathGraph_degree_le_one_iff hk i).mp hdeg.le with h0 | hl
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext hl)
    · rintro (rfl | rfl) <;> assumption
  rw [← (pathGraph k).card_leafFinset_eq_ncard_leafSet, hset, Finset.card_pair hab]

lemma ncard_leafSet_of_isPathCoronaTree {V : Type*} [Fintype V] {T : SimpleGraph V} {d : ℕ}
    (hT : IsPathCoronaTree T d) :
    (d + 1) * T.leafSet.ncard = Fintype.card V ∧
      ∃ m : ℕ, 2 ≤ m ∧ T.leafSet.ncard = m ∧ T.distDomNum d = m ∧ T.indepDistDomNum d = m := by
  classical
  have ⟨hdom, hind⟩ := pathCoronaTree_domNum_eq hT
  rw [isPathCoronaTree_iff] at hT
  obtain ⟨hd, m, H, hm, hHtree, ⟨e⟩⟩ := hT
  let last : Fin d := ⟨d - 1, by omega⟩
  have hleaf_set : (pathCorona H d).leafFinset =
      Finset.univ.image fun u : Fin m ↦ Sum.inr (u, last) := by
    ext x
    rw [mem_leafFinset, Finset.mem_image]
    constructor
    · intro hx
      rw [isLeaf_iff_degree_eq_one] at hx
      rcases x with u | ⟨u, i⟩
      · have hne_u : ∃ v : Fin m, H.Adj u v := by
          let v₀ : Fin m := if u = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have huv₀ : u ≠ v₀ := by
            dsimp [v₀]; split_ifs with hu0
            · intro h; have := congrArg Fin.val h; rw [hu0] at this; simp at this
            · exact hu0
          obtain ⟨w⟩ := hHtree.connected u v₀
          have hwalk : ∀ a b : Fin m, a ≠ b → H.Walk a b → ∃ c, H.Adj a c := fun a b hne q ↦ by
            cases q with
            | nil => exact absurd rfl hne
            | cons hadj _ => exact ⟨_, hadj⟩
          exact hwalk u v₀ huv₀ w
        obtain ⟨v, huv⟩ := hne_u
        have h2 : 2 ≤ ((pathCorona H d).neighborFinset (.inl u)).card :=
          Finset.one_lt_card.mpr ⟨.inl v, mem_nbrFinset.mpr (pathCorona_adj_inl_inl.mpr huv),
            .inr (u, ⟨0, hd⟩), mem_nbrFinset.mpr (pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩),
            by simp⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
        omega
      · by_cases hi : i.val = d - 1
        · exact ⟨u, Finset.mem_univ u, congrArg Sum.inr (Prod.ext rfl (Fin.ext hi.symm))⟩
        · have hi_lt : i.val + 1 < d := by have := i.isLt; omega
          have h2 : 2 ≤ ((pathCorona H d).neighborFinset (.inr (u, i))).card := by
            by_cases hi0 : i.val = 0
            · exact Finset.one_lt_card.mpr ⟨.inl u,
                mem_nbrFinset.mpr (pathCorona_adj_inr_inl.mpr ⟨rfl, hi0⟩),
                .inr (u, ⟨1, by omega⟩), mem_nbrFinset.mpr (pathCorona_adj_inr_inr.mpr
                  ⟨rfl, pathGraph_adj.mpr (Or.inl (by dsimp; omega))⟩), by simp⟩
            · exact Finset.one_lt_card.mpr ⟨.inr (u, ⟨i.val - 1, by omega⟩),
                mem_nbrFinset.mpr (pathCorona_adj_inr_inr.mpr
                  ⟨rfl, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩),
                .inr (u, ⟨i.val + 1, hi_lt⟩), mem_nbrFinset.mpr (pathCorona_adj_inr_inr.mpr
                  ⟨rfl, pathGraph_adj.mpr (Or.inl rfl)⟩),
                fun h ↦ by
                  have h1 := congrArg (fun z : Fin d ↦ z.val) (Prod.mk.inj (Sum.inr.inj h)).2
                  dsimp at h1; omega⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
          omega
    · rintro ⟨u, _, rfl⟩
      exact isLeaf_pathCorona_last H hd u
  have hnc_pc : (pathCorona H d).leafSet.ncard = m := by
    rw [← (pathCorona H d).card_leafFinset_eq_ncard_leafSet, hleaf_set,
      Finset.card_image_of_injective _ (fun u v h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
      Finset.card_univ, Fintype.card_fin]
  have hnc_T : T.leafSet.ncard = m := by
    rw [← hnc_pc, ← e.image_leafSet, Set.ncard_image_of_injective _ e.injective]
  have hcard : Fintype.card V = (d + 1) * m := by
    calc Fintype.card V = Fintype.card (Fin m ⊕ (Fin m × Fin d)) := Fintype.card_congr e.toEquiv
      _ = (d + 1) * m := by simpa using card_pathCorona (V := Fin m) d
  have hdm : T.distDomNum d = m := by nlinarith
  have him : T.indepDistDomNum d = m := by nlinarith
  exact ⟨by rw [hnc_T, hcard], m, hm, hnc_T, hdm, him⟩

lemma degree_eq_degree_induce_compl_leafSet_add {V : Type*} [Finite V] {T : SimpleGraph V}
    (x : (T.leafSetᶜ : Set V)) [Fintype (T.neighborSet x.1)]
    [Fintype ((T.induce (T.leafSetᶜ : Set V)).neighborSet x)] :
    T.degree x.1 = (T.induce (T.leafSetᶜ : Set V)).degree x + (T.leafNeighbors x.1).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : T.neighborSet x.1 ≃
      (T.induce (T.leafSetᶜ : Set V)).neighborSet x ⊕ T.leafNeighbors x.1 :=
    { toFun := fun w ↦ if hw : w.1 ∈ (T.leafSetᶜ : Set V) then .inl ⟨⟨w.1, hw⟩, w.2⟩
        else .inr ⟨w.1, mem_leafNeighbors_iff.mpr ⟨w.2, not_not.mp hw⟩⟩
      invFun := fun
        | .inl w => ⟨w.1.1, w.2⟩
        | .inr w => ⟨w.1, (mem_leafNeighbors_iff.mp w.2).1⟩
      left_inv := fun w ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun
        | .inl w => by simp [w.1.2]
        | .inr w => by
            have hnl : w.1 ∉ (T.leafSetᶜ : Set V) :=
              not_not.mpr (mem_leafNeighbors_iff.mp w.2).2
            simp [hnl] }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr e, Fintype.card_sum, ← Nat.card_eq_fintype_card (α := T.leafNeighbors x.1),
    Nat.card_coe_set_eq]

lemma exists_isLeaf_adj_of_isLeaf_induce_compl_leafSet {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {x : (T.leafSetᶜ : Set V)}
    (hx : (T.induce (T.leafSetᶜ : Set V)).IsLeaf x) :
    ∃ l : V, T.Adj x.1 l ∧ T.IsLeaf l := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nontrivial V := by
    obtain ⟨y, hy, _⟩ := hx
    exact ⟨⟨x.1, y.1, Subtype.coe_ne_coe.mpr hy.ne⟩⟩
  have hx_nl : T.IsNonLeaf x.1 := (isNonLeaf_iff_not_isLeaf hT.connected).mpr x.2
  have hx_deg : 2 ≤ T.degree x.1 := isNonLeaf_iff_two_le_degree.mp hx_nl
  have hx'_deg : (T.induce (T.leafSetᶜ : Set V)).degree x = 1 := isLeaf_iff_degree_eq_one.mp hx
  have hsum := degree_eq_degree_induce_compl_leafSet_add x
  have hpos : 1 ≤ (T.leafNeighbors x.1).ncard := by omega
  obtain ⟨l, hl⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  exact ⟨l, mem_leafNeighbors_iff.mp hl⟩

lemma card_compl_leafSet_eq {V : Type*} [Fintype V] (T : SimpleGraph V) :
    Nat.card (T.leafSetᶜ : Set V) = Fintype.card V - T.leafSet.ncard := by
  classical
  have hdisj : Disjoint T.leafFinset (Finset.univ \ T.leafFinset) := disjoint_sdiff_self_right
  have hunion : T.leafFinset ∪ (Finset.univ \ T.leafFinset) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hsum : T.leafFinset.card + (Finset.univ \ T.leafFinset).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have heq : (Finset.univ \ T.leafFinset : Finset V).card = Nat.card (T.leafSetᶜ : Set V) := by
    rw [← Set.ncard_coe_finset, Nat.card_coe_set_eq]
    congr 1
    ext x
    simp
  rw [← T.card_leafFinset_eq_ncard_leafSet, ← heq]
  omega

lemma bridgeReachSet_isLeaf {V : Type*} {T : SimpleGraph V} {p l : V} (hpl : T.Adj p l)
    (hl : T.IsLeaf l) : T.bridgeReachSet l p = {l} := by
  ext z
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ T.self_mem_bridgeReachSet l p⟩
  obtain ⟨q, hq⟩ := reachable_deleteEdges_iff_exists_walk.mp (mem_bridgeReachSet.mp hz)
  cases q with
  | nil => rfl
  | @cons _ w _ hadj _ =>
      obtain rfl : w = p := hl.eq_of_adj hadj hpl.symm
      exact False.elim (hq (by simp))

lemma dist_eq_one_add_of_isLeaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {p l z : V} (hpl : T.Adj p l) (hl : T.IsLeaf l) (hzl : z ≠ l) :
    T.dist l z = 1 + T.dist p z := by
  have hz_no : z ∉ T.bridgeReachSet l p := by
    rw [bridgeReachSet_isLeaf hpl hl]
    exact hzl
  have hz_p : z ∈ T.bridgeReachSet p l :=
    (mem_bridgeReachSet_compl_iff hT hpl.symm z).mpr hz_no
  have hbr := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hpl)
    hz_p (T.self_mem_bridgeReachSet l p)
  rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := z) (v := l),
    SimpleGraph.dist_comm (u := z) (v := p), add_comm] at hbr
  exact hbr

private def pcBlock {W : Type*} {d : ℕ} : W ⊕ (W × Fin d) → W
  | .inl w => w
  | .inr (w, _) => w

private def pcDepth {W : Type*} {d : ℕ} : W ⊕ (W × Fin d) → ℕ
  | .inl _ => 0
  | .inr (_, i) => i.val + 1

private lemma pathCorona_walk_depth_diff {W : Type*} (H : SimpleGraph W) (d : ℕ)
    {a b : W ⊕ (W × Fin d)} (w : (pathCorona H d).Walk a b) :
    (pcDepth b : ℤ) - pcDepth a ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x y _ hadj q ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have hstep : (pcDepth y : ℤ) - pcDepth x ≤ 1 := by
        rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
        · simp [pcDepth]
        · obtain ⟨_, hj⟩ := pathCorona_adj_inl_inr.mp hadj
          simp [pcDepth, hj]
        · obtain ⟨_, hi⟩ := pathCorona_adj_inr_inl.mp hadj
          simp [pcDepth, hi]
        · obtain ⟨_, hij⟩ := pathCorona_adj_inr_inr.mp hadj
          rw [pathGraph_adj] at hij
          dsimp [pcDepth]
          omega
      omega

private lemma pathCorona_walk_depth_add_le {W : Type*} (H : SimpleGraph W) (d : ℕ)
    {a b : W ⊕ (W × Fin d)} (w : (pathCorona H d).Walk a b) (hne : pcBlock a ≠ pcBlock b) :
    pcDepth a + pcDepth b + 1 ≤ w.length := by
  induction w with
  | nil => exact absurd rfl hne
  | @cons x y b hadj q ih =>
      rw [Walk.length_cons]
      by_cases hyb : pcBlock y = pcBlock b
      · have hxy_blk : pcBlock x ≠ pcBlock y := fun h ↦ hne (h.trans hyb)
        have hdiff := pathCorona_walk_depth_diff H d q
        rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
        · dsimp [pcDepth] at hdiff ⊢; omega
        · exact absurd (pathCorona_adj_inl_inr.mp hadj).1 hxy_blk
        · exact absurd (pathCorona_adj_inr_inl.mp hadj).1 hxy_blk
        · exact absurd (pathCorona_adj_inr_inr.mp hadj).1 hxy_blk
      · have ih' := ih hyb
        have hstep : pcDepth x ≤ pcDepth y + 1 := by
          rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
          · simp [pcDepth]
          · simp [pcDepth]
          · obtain ⟨_, hi⟩ := pathCorona_adj_inr_inl.mp hadj
            simp [pcDepth, hi]
          · obtain ⟨_, hij⟩ := pathCorona_adj_inr_inr.mp hadj
            rw [pathGraph_adj] at hij
            dsimp [pcDepth]
            omega
        omega

lemma pathCorona_dist_inr_inr_ge {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    {d : ℕ} {u v : W} (huv : u ≠ v) (i j : Fin d) :
    i.val + j.val + 3 ≤ (pathCorona H d).dist (.inr (u, i)) (.inr (v, j)) := by
  have hconn := connected_pathCorona hH d
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist (.inr (u, i)) (.inr (v, j))
  have hle := pathCorona_walk_depth_add_le H d w (by simp [pcBlock, huv])
  dsimp [pcDepth] at hle
  omega

end LeafHelpers

/-! ### 2. Lifting $(d - 1)$-Dominating Sets from $T - L(T)$ to $T$ -/

section LeafDeletionDomination

lemma indepDistDomNum_le_induce_compl_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {d : ℕ} (hd : 2 ≤ d) :
    T.indepDistDomNum d ≤ (T.induce (T.leafSetᶜ : Set V)).indepDistDomNum (d - 1) := by
  classical
  let T' := T.induce (T.leafSetᶜ : Set V)
  have : Fintype (T.leafSetᶜ : Set V) := Fintype.ofFinite _
  have hT' : T'.IsTree := hT.isTree_induce_compl_leafSet (by simpa using hn)
  obtain ⟨D', hD', hcard'⟩ :=
    T'.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos (by omega : 0 < d - 1)
  let D : Finset V := D'.image Subtype.val
  have hind : T.IsIndepSet (D : Set V) := by
    rintro a ha b hb hne hadj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, D] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact hD'.isIndepSet ha' hb' (fun h ↦ hne (congrArg Subtype.val h)) hadj
  have hdom : T.IsDistDominatingSet d (D : Set V) := fun x ↦ by
    by_cases hx : x ∈ (T.leafSetᶜ : Set V)
    · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨x, hx⟩
      refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
      rw [← edist_induce_eq_of_isTree hT hT' ⟨x, hx⟩ w]
      exact hdw.trans (Nat.cast_le.mpr (by omega))
    · have hxl : T.IsLeaf x := not_not.mp hx
      obtain ⟨p, hxp, huniq⟩ := hxl
      have hp_nl : T.IsNonLeaf p :=
        hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using hn) hxp.symm ⟨p, hxp, huniq⟩
      have hp_c : p ∈ (T.leafSetᶜ : Set V) := hp_nl.not_isLeaf
      obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨p, hp_c⟩
      refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
      have hxp_ed : T.edist x p ≤ 1 := (edist_eq_one_iff_adj.mpr hxp).le
      have hpw_ed : T.edist p w.1 ≤ ((d - 1 : ℕ) : ℕ∞) := by
        rwa [← edist_induce_eq_of_isTree hT hT' ⟨p, hp_c⟩ w]
      calc T.edist x w.1 ≤ T.edist x p + T.edist p w.1 := T.edist_triangle
        _ ≤ 1 + ((d - 1 : ℕ) : ℕ∞) := add_le_add hxp_ed hpw_ed
        _ = (d : ℕ∞) := by norm_cast; omega
  exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans
    (Finset.card_image_le.trans_eq hcard')

lemma distDomNum_le_induce_compl_leafSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {d : ℕ} (hd : 2 ≤ d)
    [Fintype (T.leafSetᶜ : Set V)] :
    T.distDomNum d ≤ (T.induce (T.leafSetᶜ : Set V)).distDomNum (d - 1) := by
  classical
  let T' := T.induce (T.leafSetᶜ : Set V)
  have hT' : T'.IsTree := hT.isTree_induce_compl_leafSet (by simpa using hn)
  obtain ⟨D', hD', hcard'⟩ := T'.exists_isDistDominatingSet_card_eq_distDomNum (d - 1)
  let D : Finset V := D'.image Subtype.val
  have hdom : T.IsDistDominatingSet d (D : Set V) := fun x ↦ by
    by_cases hx : x ∈ (T.leafSetᶜ : Set V)
    · obtain ⟨w, hwD, hdw⟩ := hD' ⟨x, hx⟩
      refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
      rw [← edist_induce_eq_of_isTree hT hT' ⟨x, hx⟩ w]
      exact hdw.trans (Nat.cast_le.mpr (by omega))
    · have hxl : T.IsLeaf x := not_not.mp hx
      obtain ⟨p, hxp, huniq⟩ := hxl
      have hp_nl : T.IsNonLeaf p :=
        hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using hn) hxp.symm ⟨p, hxp, huniq⟩
      have hp_c : p ∈ (T.leafSetᶜ : Set V) := hp_nl.not_isLeaf
      obtain ⟨w, hwD, hdw⟩ := hD' ⟨p, hp_c⟩
      refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
      have hxp_ed : T.edist x p ≤ 1 := (edist_eq_one_iff_adj.mpr hxp).le
      have hpw_ed : T.edist p w.1 ≤ ((d - 1 : ℕ) : ℕ∞) := by
        rwa [← edist_induce_eq_of_isTree hT hT' ⟨p, hp_c⟩ w]
      calc T.edist x w.1 ≤ T.edist x p + T.edist p w.1 := T.edist_triangle
        _ ≤ 1 + ((d - 1 : ℕ) : ℕ∞) := add_le_add hxp_ed hpw_ed
        _ = (d : ℕ∞) := by norm_cast; omega
  exact (distDomNum_le_of_isDistDominatingSet hdom).trans (Finset.card_image_le.trans_eq hcard')

end LeafDeletionDomination

/-! ### 3. Ma–Chen Leaf Lower Bound for $d = 2$ -/

section MaChenLeafLowerBound

private lemma isLeaf_min_indepDistDomSet_mem {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {D : Finset W}
    (hD : T.IsIndepDistDominatingSet 2 (D : Set W))
    (hDmin : ∀ D' : Finset W, T.IsIndepDistDominatingSet 2 (D' : Set W) →
      D'.card ≤ D.card → (D ∩ T.leafFinset).card ≤ (D' ∩ T.leafFinset).card)
    {x p : W} (hxp : T.Adj x p) (hx_nl : ¬ T.IsLeaf x)
    (hx_leaf : (T.leafNeighbors x).Nonempty)
    (huniq : ∀ y, T.Adj x y → y ≠ p → T.IsLeaf y) (hp : p ∉ D) : x ∈ D := by
  classical
  by_contra hxD
  let L_x : Finset W := (T.leafNeighbors x).toFinset
  have hLx_ne : (D ∩ L_x).Nonempty := by
    obtain ⟨l₀, hl₀_adj, hl₀_leaf⟩ := hx_leaf
    obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet l₀
    by_cases hzl : z = l₀
    · subst hzl
      exact ⟨z, Finset.mem_inter.mpr ⟨hzD, Set.mem_toFinset.mpr ⟨hl₀_adj, hl₀_leaf⟩⟩⟩
    · have hdist : T.dist l₀ z ≤ 2 := by
        rw [← (hT.connected l₀ z).coe_dist_eq_edist] at hdz
        exact Nat.cast_le.mp hdz
      have h1 := dist_eq_one_add_of_isLeaf hT hl₀_adj hl₀_leaf hzl
      have hxz : T.dist x z ≤ 1 := by omega
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (T.dist x z)) with h0 | h1pos
      · have heq : x = z := hT.connected.dist_eq_zero_iff.mp h0.symm
        exact absurd (heq ▸ hzD) hxD
      · have hdist1 : T.dist x z = 1 := by omega
        have hadj : T.Adj x z := (dist_eq_one_iff_adj (G := T)).mp hdist1
        have hzp : z ≠ p := fun heq ↦ hp (heq ▸ hzD)
        exact ⟨z, Finset.mem_inter.mpr ⟨hzD, Set.mem_toFinset.mpr ⟨hadj, huniq z hadj hzp⟩⟩⟩
  let D' : Finset W := insert x (D \ L_x)
  have hx_not_mem : x ∉ D \ L_x := fun h ↦ hxD (Finset.mem_sdiff.mp h).1
  have hLx_sub_leaf : L_x ⊆ T.leafFinset := fun z hz ↦
    mem_leafFinset.mpr (Set.mem_toFinset.mp hz).2
  have hD'_card : D'.card ≤ D.card := by
    obtain ⟨l₀, hl₀⟩ := hLx_ne
    have hss : D \ L_x ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦
      (Finset.mem_sdiff.mp (heq ▸ (Finset.mem_inter.mp hl₀).1)).2 (Finset.mem_inter.mp hl₀).2⟩
    have hlt : (D \ L_x).card < D.card := Finset.card_lt_card hss
    rw [Finset.card_insert_of_notMem hx_not_mem]
    omega
  have hind' : T.IsIndepSet (D' : Set W) := by
    rintro a ha b hb hne hadj
    simp only [Finset.coe_insert, Finset.coe_sdiff, Set.mem_insert_iff, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_toFinset, mem_leafNeighbors_iff, L_x, D'] at ha hb
    rcases ha with rfl | ⟨haD, haLx⟩ <;> rcases hb with rfl | ⟨hbD, hbLx⟩
    · exact hne rfl
    · have hbp : b ≠ p := fun h ↦ hp (h ▸ hbD)
      exact hbLx ⟨hadj, huniq b hadj hbp⟩
    · have hap : a ≠ p := fun h ↦ hp (h ▸ haD)
      exact haLx ⟨hadj.symm, huniq a hadj.symm hap⟩
    · exact hD.isIndepSet haD hbD hne hadj
  have hdom' : T.IsDistDominatingSet 2 (D' : Set W) := fun z ↦ by
    obtain ⟨w, hwD, hdw⟩ := hD.isDistDominatingSet z
    by_cases hwLx : w ∈ L_x
    · have hwx : T.Adj w x := ((Set.mem_toFinset.mp hwLx).1).symm
      have hw_leaf : T.IsLeaf w := (Set.mem_toFinset.mp hwLx).2
      refine ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
      by_cases hzw : z = w
      · subst hzw
        exact (edist_eq_one_iff_adj.mpr hwx).le.trans (by decide : (1 : ℕ∞) ≤ 2)
      · have hdist : T.dist w z ≤ 2 := by
          rw [← (hT.connected z w).coe_dist_eq_edist, SimpleGraph.dist_comm] at hdw
          exact Nat.cast_le.mp hdw
        have h1 := dist_eq_one_add_of_isLeaf hT hwx.symm hw_leaf hzw
        rw [← (hT.connected z x).coe_dist_eq_edist, SimpleGraph.dist_comm]
        exact Nat.cast_le.mpr (by omega)
    · exact ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨hwD, hwLx⟩)), hdw⟩
  have hleaf_lt : (D' ∩ T.leafFinset).card < (D ∩ T.leafFinset).card := by
    obtain ⟨l₀, hl₀⟩ := hLx_ne
    have hl₀_mem : l₀ ∈ D ∩ T.leafFinset :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hl₀).1, hLx_sub_leaf (Finset.mem_inter.mp hl₀).2⟩
    have hl₀_not : l₀ ∉ D' ∩ T.leafFinset := by
      intro h
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp h).1 with rfl | hsd
      · exact hx_nl (mem_leafFinset.mp (Finset.mem_inter.mp h).2)
      · exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mp hl₀).2
    have hsub : D' ∩ T.leafFinset ⊂ D ∩ T.leafFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp ha).1 with rfl | hsd
        · exact absurd (mem_leafFinset.mp (Finset.mem_inter.mp ha).2) hx_nl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hsd).1, (Finset.mem_inter.mp ha).2⟩,
        fun heq ↦ hl₀_not (heq ▸ hl₀_mem)⟩
    exact Finset.card_lt_card hsub
  have hle := hDmin D' ⟨hind', hdom'⟩ hD'_card
  omega

private lemma leafBlock_hits_dom {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {D : Finset W} (hD : T.IsIndepDistDominatingSet 2 (D : Set W))
    {x p : W} (hx_leaf : (T.leafNeighbors x).Nonempty)
    (huniq : ∀ y, T.Adj x y → y ≠ p → T.IsLeaf y) (hp : p ∉ D) :
    ∃ z ∈ D, z = x ∨ z ∈ T.leafNeighbors x := by
  obtain ⟨l₀, hl₀_adj, hl₀_leaf⟩ := hx_leaf
  obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet l₀
  by_cases hzl : z = l₀
  · exact ⟨z, hzD, Or.inr (hzl ▸ ⟨hl₀_adj, hl₀_leaf⟩)⟩
  · have hdist : T.dist l₀ z ≤ 2 := by
      rw [← (hT.connected l₀ z).coe_dist_eq_edist] at hdz
      exact Nat.cast_le.mp hdz
    have h1 := dist_eq_one_add_of_isLeaf hT hl₀_adj hl₀_leaf hzl
    have hxz : T.dist x z ≤ 1 := by omega
    rcases Nat.eq_or_lt_of_le (Nat.zero_le (T.dist x z)) with h0 | h1pos
    · exact ⟨z, hzD, Or.inl (hT.connected.dist_eq_zero_iff.mp h0.symm).symm⟩
    · have hadj : T.Adj x z := (dist_eq_one_iff_adj (G := T)).mp (by omega)
      have hzp : z ≠ p := fun heq ↦ hp (heq ▸ hzD)
      exact ⟨z, hzD, Or.inr ⟨hadj, huniq z hadj hzp⟩⟩

private lemma exists_min_leaf_indepDistDomSet_two {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) :
    ∃ D : Finset W, T.IsIndepDistDominatingSet 2 (D : Set W) ∧
      D.card = T.indepDistDomNum 2 ∧
      ∀ D' : Finset W, T.IsIndepDistDominatingSet 2 (D' : Set W) →
        D'.card ≤ D.card → (D ∩ T.leafFinset).card ≤ (D' ∩ T.leafFinset).card := by
  classical
  let cands : Finset (Finset W) :=
    Finset.univ.filter fun D ↦ T.IsIndepDistDominatingSet 2 (D : Set W) ∧
      D.card = T.indepDistDomNum 2
  have hcands : cands.Nonempty := by
    obtain ⟨D₀, hD₀, hcard₀⟩ := T.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos
      (by decide : 0 < 2)
    exact ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₀, hcard₀⟩⟩
  obtain ⟨D, hD_mem, hD_min⟩ := cands.exists_min_image (fun D ↦ (D ∩ T.leafFinset).card) hcands
  obtain ⟨hD, hcard⟩ := (Finset.mem_filter.mp hD_mem).2
  refine ⟨D, hD, hcard, fun D' hD' _ ↦ ?_⟩
  have hge : T.indepDistDomNum 2 ≤ D'.card := indepDistDomNum_le_of_isIndepDistDominatingSet hD'
  have hcard' : D'.card = T.indepDistDomNum 2 := by omega
  exact hD_min D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD', hcard'⟩)

private lemma two_le_card_of_isMaChenFin :
    ∀ {n : ℕ} {T₀ : SimpleGraph (Fin n)}, IsMaChenFin T₀ → 2 ≤ n
  | _, _, .base _ => le_rfl
  | _, _, .step hT' _ _ _ _ hiso => by
      have ih := two_le_card_of_isMaChenFin hT'
      have hc := Fintype.card_congr hiso.some.toEquiv
      simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
      omega

private lemma maChenFin_compl_leafSet_lower_bound.{u} :
    ∀ {n : ℕ} {T₀ : SimpleGraph (Fin n)}, IsMaChenFin T₀ →
      ∀ {W : Type u} [Finite W] {T : SimpleGraph W}, T.IsTree →
        Nonempty (T.induce (T.leafSetᶜ : Set W) ≃g T₀) →
        n ≤ 2 * T.indepDistDomNum 2 := by
  intro n T₀ hT₀
  induction hT₀ with
  | base _ =>
      intro W _ T hT _
      have : Nonempty W := hT.connected.nonempty
      have : Fintype W := Fintype.ofFinite W
      have h1 : 1 ≤ T.indepDistDomNum 2 :=
        (T.one_le_distDomNum_of_nonempty 2).trans
          (T.distDomNum_le_indepDistDomNum_of_pos (by decide))
      omega
  | @step n₁ m T₁' T₀' hT₁' v₁ hv₁ t ht hiso ih =>
      intro W _ T hT ⟨e_T⟩
      classical
      have : Fintype W := Fintype.ofFinite W
      let T' := T.induce (T.leafSetᶜ : Set W)
      have : Fintype (T.leafSetᶜ : Set W) := Fintype.ofFinite _
      have hn1_2 : 2 ≤ n₁ := two_le_card_of_isMaChenFin hT₁'
      have hm_eq : m = n₁ + 2 * t := by
        have hc := Fintype.card_congr hiso.some.toEquiv
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
        omega
      let e : T' ≃g maChenStep T₁' v₁ t := e_T.trans hiso.some
      have hm_le_W : m ≤ Fintype.card W := by
        have h1 : Fintype.card (T.leafSetᶜ : Set W) = m := by
          have hc := Fintype.card_congr e.toEquiv
          simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hc
          omega
        have h2 : Fintype.card (T.leafSetᶜ : Set W) ≤ Fintype.card W :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        omega
      have h3_W : 3 ≤ Fintype.card W := by omega
      have hT' : T'.IsTree := hT.isTree_induce_compl_leafSet (by simpa using h3_W)
      have hT₁'tree : T₁'.IsTree := hT₁'.isTree
      let newNL : Set W := {z : W | ∃ hz : z ∈ (T.leafSetᶜ : Set W), (e ⟨z, hz⟩).isRight}
      let newL : Set W := ⋃ z ∈ newNL, T.leafNeighbors z
      let S₁ : Set W := (newNL ∪ newL)ᶜ
      let v_sub : (T.leafSetᶜ : Set W) := e.symm (.inl v₁)
      let u_sub : (T.leafSetᶜ : Set W) := e.symm (.inr (.inr none))
      let a_sub : Fin t → (T.leafSetᶜ : Set W) := fun k ↦ e.symm (.inr (.inr (some k)))
      let b_sub : Fin (t - 1) → (T.leafSetᶜ : Set W) := fun j ↦ e.symm (.inr (.inl j))
      obtain ⟨w₁, hvw₁, hw₁_leaf⟩ := (isSupportVertex_iff).mp hv₁
      let w_sub : (T.leafSetᶜ : Set W) := e.symm (.inl w₁)
      have hv_not_newNL : v_sub.1 ∉ newNL := by
        rintro ⟨hz, hr⟩
        have heq : (⟨v_sub.1, hz⟩ : (T.leafSetᶜ : Set W)) = v_sub := rfl
        rw [heq, e.apply_symm_apply] at hr
        simp at hr
      have hw_not_newNL : w_sub.1 ∉ newNL := by
        rintro ⟨hz, hr⟩
        have heq : (⟨w_sub.1, hz⟩ : (T.leafSetᶜ : Set W)) = w_sub := rfl
        rw [heq, e.apply_symm_apply] at hr
        simp at hr
      have hu_newNL : u_sub.1 ∈ newNL :=
        ⟨u_sub.2, by rw [Subtype.coe_eta, e.apply_symm_apply]; rfl⟩
      have ha_newNL : ∀ k : Fin t, (a_sub k).1 ∈ newNL := fun k ↦
        ⟨(a_sub k).2, by rw [Subtype.coe_eta, e.apply_symm_apply]; rfl⟩
      have hb_newNL : ∀ j : Fin (t - 1), (b_sub j).1 ∈ newNL := fun j ↦
        ⟨(b_sub j).2, by rw [Subtype.coe_eta, e.apply_symm_apply]; rfl⟩
      have hnl_not_newL : ∀ {z : W}, z ∈ (T.leafSetᶜ : Set W) → z ∉ newL := fun hz hmem ↦ by
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨_, _, _, hzl⟩ := hmem
        exact hz hzl
      have hv_S₁ : v_sub.1 ∈ S₁ := fun h ↦ h.elim hv_not_newNL (hnl_not_newL v_sub.2)
      have hw_S₁ : w_sub.1 ∈ S₁ := fun h ↦ h.elim hw_not_newNL (hnl_not_newL w_sub.2)
      have hvu_adj : T.Adj v_sub.1 u_sub.1 := by
        change T'.Adj v_sub u_sub
        rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
        exact maChenStep_adj_inl_center.mpr rfl
      have hvw_adj : T.Adj v_sub.1 w_sub.1 := by
        change T'.Adj v_sub w_sub
        rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
        exact maChenStep_adj_inl_inl.mpr hvw₁
      have hua_adj : ∀ k : Fin t, T.Adj u_sub.1 (a_sub k).1 := fun k ↦ by
        change T'.Adj u_sub (a_sub k)
        rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
        exact maChenStep_adj_center_some k
      have hvb_adj : ∀ j : Fin (t - 1), T.Adj v_sub.1 (b_sub j).1 := fun j ↦ by
        change T'.Adj v_sub (b_sub j)
        rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
        exact maChenStep_adj_inl_inr_inl.mpr rfl
      have hw_T'_leaf : T'.IsLeaf w_sub := by
        refine ⟨v_sub, hvw_adj.symm, fun z hz ↦ ?_⟩
        have hadj : (maChenStep T₁' v₁ t).Adj (.inl w₁) (e z) := by
          rw [← e.symm.map_rel_iff]; simpa [w_sub] using hz
        rcases hez : e z with x₁ | (j | (_ | k))
        · rw [hez, maChenStep_adj_inl_inl] at hadj
          have : x₁ = v₁ := hw₁_leaf.eq_of_adj hadj hvw₁.symm
          apply e.injective; rw [hez, this, e.apply_symm_apply]
        · rw [hez, maChenStep_adj_inl_inr_inl] at hadj
          exact absurd (hadj ▸ hvw₁) (T₁'.loopless.irrefl v₁)
        · rw [hez, maChenStep_adj_inl_center] at hadj
          exact absurd (hadj ▸ hvw₁) (T₁'.loopless.irrefl v₁)
        · rw [hez] at hadj; simp at hadj
      have ha_T'_leaf : ∀ k : Fin t, T'.IsLeaf (a_sub k) := fun k ↦ by
        refine ⟨u_sub, (hua_adj k).symm, fun z hz ↦ ?_⟩
        have hadj : (maChenStep T₁' v₁ t).Adj (.inr (.inr (some k))) (e z) := by
          rw [← e.symm.map_rel_iff]; simpa [a_sub] using hz
        rcases hez : e z with x₁ | (j | (_ | k'))
        · rw [hez] at hadj; simp at hadj
        · rw [hez] at hadj; simp at hadj
        · apply e.injective; rw [hez, e.apply_symm_apply]
        · rw [hez] at hadj; simp at hadj
      have hb_T'_leaf : ∀ j : Fin (t - 1), T'.IsLeaf (b_sub j) := fun j ↦ by
        refine ⟨v_sub, (hvb_adj j).symm, fun z hz ↦ ?_⟩
        have hadj : (maChenStep T₁' v₁ t).Adj (.inr (.inl j)) (e z) := by
          rw [← e.symm.map_rel_iff]; simpa [b_sub] using hz
        rcases hez : e z with x₁ | (j' | (_ | k))
        · rw [hez, maChenStep_adj_inr_inl_inl] at hadj
          apply e.injective; rw [hez, hadj, e.apply_symm_apply]
        · rw [hez] at hadj; simp at hadj
        · rw [hez] at hadj; simp at hadj
        · rw [hez] at hadj; simp at hadj
      have huniq_w : ∀ y : W, T.Adj w_sub.1 y → y ≠ v_sub.1 → T.IsLeaf y := fun y hwy hyv ↦ by
        by_contra hnl
        have hT'_adj : T'.Adj w_sub ⟨y, hnl⟩ := hwy
        exact hyv (congrArg Subtype.val (hw_T'_leaf.eq_of_adj hT'_adj hvw_adj.symm))
      have huniq_a : ∀ k : Fin t, ∀ y : W, T.Adj (a_sub k).1 y → y ≠ u_sub.1 → T.IsLeaf y :=
        fun k y hay hyu ↦ by
          by_contra hnl
          have hT'_adj : T'.Adj (a_sub k) ⟨y, hnl⟩ := hay
          exact hyu (congrArg Subtype.val ((ha_T'_leaf k).eq_of_adj hT'_adj (hua_adj k).symm))
      have huniq_b : ∀ j : Fin (t - 1), ∀ y : W, T.Adj (b_sub j).1 y → y ≠ v_sub.1 → T.IsLeaf y :=
        fun j y hby hyv ↦ by
          by_contra hnl
          have hT'_adj : T'.Adj (b_sub j) ⟨y, hnl⟩ := hby
          exact hyv (congrArg Subtype.val ((hb_T'_leaf j).eq_of_adj hT'_adj (hvb_adj j).symm))
      have hw_nbrs : (T.leafNeighbors w_sub.1).Nonempty := by
        obtain ⟨l, hl⟩ := exists_isLeaf_adj_of_isLeaf_induce_compl_leafSet hT hw_T'_leaf
        exact ⟨l, hl⟩
      have ha_nbrs : ∀ k : Fin t, (T.leafNeighbors (a_sub k).1).Nonempty := fun k ↦ by
        obtain ⟨l, hl⟩ := exists_isLeaf_adj_of_isLeaf_induce_compl_leafSet hT (ha_T'_leaf k)
        exact ⟨l, hl⟩
      have hb_nbrs : ∀ j : Fin (t - 1), (T.leafNeighbors (b_sub j).1).Nonempty := fun j ↦ by
        obtain ⟨l, hl⟩ := exists_isLeaf_adj_of_isLeaf_induce_compl_leafSet hT (hb_T'_leaf j)
        exact ⟨l, hl⟩
      obtain ⟨D, hD, hDcard, hDmin⟩ := exists_min_leaf_indepDistDomSet_two T
      by_cases hn1_eq2 : n₁ = 2
      · rw [hn1_eq2] at hm_eq
        rw [hm_eq, ← hDcard]
        by_cases hvD : v_sub.1 ∈ D
        · have huD : u_sub.1 ∉ D := fun h ↦ hD.isIndepSet hvD h hvu_adj.ne hvu_adj
          have ha_mem : ∀ k : Fin t, (a_sub k).1 ∈ D := fun k ↦
            isLeaf_min_indepDistDomSet_mem hT hD hDmin (hua_adj k).symm (a_sub k).2
              (ha_nbrs k) (huniq_a k) huD
          let A : Finset W := insert v_sub.1 (Finset.univ.image fun k : Fin t ↦ (a_sub k).1)
          have hsub : A ⊆ D := Finset.insert_subset_iff.mpr
            ⟨hvD, Finset.image_subset_iff.mpr fun k _ ↦ ha_mem k⟩
          have hv_not_A : v_sub.1 ∉ Finset.univ.image fun k : Fin t ↦ (a_sub k).1 := by
            intro h
            rw [Finset.mem_image] at h
            obtain ⟨k, _, heq⟩ := h
            have h1 := congrArg (fun z ↦ e z) (Subtype.ext heq : a_sub k = v_sub)
            dsimp [a_sub, v_sub] at h1
            rw [e.apply_symm_apply, e.apply_symm_apply] at h1
            cases h1
          have hinj_a : Function.Injective (fun k : Fin t ↦ (a_sub k).1) := fun k₁ k₂ h ↦ by
            have h1 := congrArg (fun z ↦ e z) (Subtype.ext h : a_sub k₁ = a_sub k₂)
            dsimp [a_sub] at h1
            rw [e.apply_symm_apply, e.apply_symm_apply] at h1
            cases h1; rfl
          have hA : A.card = 1 + t := by
            rw [Finset.card_insert_of_notMem hv_not_A, Finset.card_image_of_injective _ hinj_a,
              Finset.card_univ, Fintype.card_fin, add_comm]
          have hle := hA ▸ Finset.card_le_card hsub
          omega
        · have hwD : w_sub.1 ∈ D :=
            isLeaf_min_indepDistDomSet_mem hT hD hDmin hvw_adj.symm w_sub.2
              hw_nbrs huniq_w hvD
          by_cases huD : u_sub.1 ∈ D
          · have hhit_b : ∀ j : Fin (t - 1), ∃ z ∈ D,
                z = (b_sub j).1 ∨ z ∈ T.leafNeighbors (b_sub j).1 := fun j ↦
              leafBlock_hits_dom hT hD (hb_nbrs j) (huniq_b j) hvD
            let B : Fin (t - 1) → Finset W := fun j ↦
              D.filter fun z ↦ z = (b_sub j).1 ∨ z ∈ T.leafNeighbors (b_sub j).1
            have hB_pos : ∀ j : Fin (t - 1), 1 ≤ (B j).card := fun j ↦ by
              obtain ⟨z, hzD, hz⟩ := hhit_b j
              exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzD, hz⟩⟩
            have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (t - 1))) B := by
              intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro z hz₁ hz₂
              obtain ⟨_, hz₁'⟩ := Finset.mem_filter.mp hz₁
              obtain ⟨_, hz₂'⟩ := Finset.mem_filter.mp hz₂
              have hbj_ne : (b_sub j₁).1 ≠ (b_sub j₂).1 := fun h ↦ hne <| by
                have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : b_sub j₁ = b_sub j₂)
                dsimp [b_sub] at h1
                rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                cases h1; rfl
              rcases hz₁' with h₁ | hz₁l <;> rcases hz₂' with h₂ | hz₂l
              · exact hbj_ne (h₁.symm.trans h₂)
              · rw [h₁] at hz₂l; exact (b_sub j₁).2 hz₂l.2
              · rw [h₂] at hz₁l; exact (b_sub j₂).2 hz₁l.2
              · exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hbj_ne) hz₁l hz₂l
            have hw_ne_u : w_sub.1 ≠ u_sub.1 := fun h ↦ by
              have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : w_sub = u_sub)
              dsimp [w_sub, u_sub] at h1
              rw [e.apply_symm_apply, e.apply_symm_apply] at h1
              cases h1
            have hnot_B : ∀ x ∈ ({w_sub.1, u_sub.1} : Finset W),
                x ∉ Finset.univ.biUnion B := fun x hx hmem ↦ by
              rw [Finset.mem_biUnion] at hmem
              obtain ⟨j, _, hxj⟩ := hmem
              obtain ⟨_, hxj'⟩ := Finset.mem_filter.mp hxj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · rcases hxj' with h | h
                · have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : w_sub = b_sub j)
                  dsimp [w_sub, b_sub] at h1
                  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                  cases h1
                · exact w_sub.2 h.2
              · rcases hxj' with h | h
                · have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : u_sub = b_sub j)
                  dsimp [u_sub, b_sub] at h1
                  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                  cases h1
                · exact u_sub.2 h.2
            have hdisj_wu : Disjoint ({w_sub.1, u_sub.1} : Finset W) (Finset.univ.biUnion B) :=
              Finset.disjoint_left.mpr hnot_B
            have hsub : {w_sub.1, u_sub.1} ∪ Finset.univ.biUnion B ⊆ D := by
              refine Finset.union_subset ?_ (Finset.biUnion_subset.mpr fun _ _ ↦
                Finset.filter_subset _ D)
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hcard_le : 2 + (t - 1) ≤ D.card := by
              calc 2 + (t - 1) = ({w_sub.1, u_sub.1} : Finset W).card +
                    ∑ _j : Fin (t - 1), 1 := by
                    rw [Finset.card_pair hw_ne_u, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ ({w_sub.1, u_sub.1} : Finset W).card +
                    ∑ j : Fin (t - 1), (B j).card :=
                    Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hB_pos j) _
                _ = ({w_sub.1, u_sub.1} ∪ Finset.univ.biUnion B).card := by
                    rw [Finset.card_union_of_disjoint hdisj_wu, Finset.card_biUnion
                      (fun a _ b _ h ↦ hB_disj (Finset.mem_univ a) (Finset.mem_univ b) h)]
                _ ≤ D.card := Finset.card_le_card hsub
            omega
          · have hhit_a : ∀ k : Fin t, ∃ z ∈ D,
                z = (a_sub k).1 ∨ z ∈ T.leafNeighbors (a_sub k).1 := fun k ↦
              leafBlock_hits_dom hT hD (ha_nbrs k) (huniq_a k) huD
            let A : Fin t → Finset W := fun k ↦
              D.filter fun z ↦ z = (a_sub k).1 ∨ z ∈ T.leafNeighbors (a_sub k).1
            have hA_pos : ∀ k : Fin t, 1 ≤ (A k).card := fun k ↦ by
              obtain ⟨z, hzD, hz⟩ := hhit_a k
              exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzD, hz⟩⟩
            have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) A := by
              intro k₁ _ k₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro z hz₁ hz₂
              obtain ⟨_, hz₁'⟩ := Finset.mem_filter.mp hz₁
              obtain ⟨_, hz₂'⟩ := Finset.mem_filter.mp hz₂
              have hak_ne : (a_sub k₁).1 ≠ (a_sub k₂).1 := fun h ↦ hne <| by
                have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : a_sub k₁ = a_sub k₂)
                dsimp [a_sub] at h1
                rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                cases h1; rfl
              rcases hz₁' with h₁ | hz₁l <;> rcases hz₂' with h₂ | hz₂l
              · exact hak_ne (h₁.symm.trans h₂)
              · rw [h₁] at hz₂l; exact (a_sub k₁).2 hz₂l.2
              · rw [h₂] at hz₁l; exact (a_sub k₂).2 hz₁l.2
              · exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hak_ne) hz₁l hz₂l
            have hw_not_A : w_sub.1 ∉ Finset.univ.biUnion A := fun hmem ↦ by
              rw [Finset.mem_biUnion] at hmem
              obtain ⟨k, _, hwk⟩ := hmem
              obtain ⟨_, hwk'⟩ := Finset.mem_filter.mp hwk
              rcases hwk' with h | h
              · have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : w_sub = a_sub k)
                dsimp [w_sub, a_sub] at h1
                rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                cases h1
              · exact w_sub.2 h.2
            have hsub : insert w_sub.1 (Finset.univ.biUnion A) ⊆ D :=
              Finset.insert_subset_iff.mpr ⟨hwD, Finset.biUnion_subset.mpr fun _ _ ↦
                Finset.filter_subset _ D⟩
            have hcard_le : 1 + t ≤ D.card := by
              calc 1 + t = 1 + ∑ _k : Fin t, 1 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ 1 + ∑ k : Fin t, (A k).card :=
                    Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ hA_pos k) 1
                _ = (insert w_sub.1 (Finset.univ.biUnion A)).card := by
                    rw [Finset.card_insert_of_notMem hw_not_A, Finset.card_biUnion
                      (fun a _ b _ h ↦ hA_disj (Finset.mem_univ a) (Finset.mem_univ b) h),
                      add_comm]
                _ ≤ D.card := Finset.card_le_card hsub
            omega
      · have hn1_3 : 3 ≤ n₁ := by omega
        have hS₁_tree_prop :
            ∃ e₁ : (T.induce S₁).induce ((T.induce S₁).leafSetᶜ : Set S₁) ≃g T₁',
              (T.induce S₁).IsTree := by
          let T₁ := T.induce S₁
          have hS₁_of_inl : ∀ z₁ : Fin n₁, (e.symm (.inl z₁)).1 ∈ S₁ := fun z₁ h ↦
            h.elim (fun ⟨hc, hr⟩ ↦ by
              have heq : (⟨(e.symm (.inl z₁)).1, hc⟩ : (T.leafSetᶜ : Set W)) =
                  e.symm (.inl z₁) := rfl
              rw [heq, e.apply_symm_apply] at hr; simp at hr)
              (hnl_not_newL (e.symm (.inl z₁)).2)
          have hT₁_conn : T₁.Connected := by
            have : Nonempty S₁ := ⟨⟨v_sub.1, hv_S₁⟩⟩
            refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v_sub.1, hv_S₁⟩⟩⟩
            suffices ∀ x : S₁, T₁.Reachable x ⟨v_sub.1, hv_S₁⟩ from
              (this a).trans (this b).symm
            intro x
            let f_hom : T₁' →g T₁ :=
              { toFun := fun a ↦ ⟨(e.symm (.inl a)).1, hS₁_of_inl a⟩
                map_rel' := fun {a b} hab ↦ by
                  change T'.Adj (e.symm (.inl a)) (e.symm (.inl b))
                  rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
                  exact maChenStep_adj_inl_inl.mpr hab }
            have hreach_inl : ∀ z₁ : Fin n₁,
                T₁.Reachable ⟨(e.symm (.inl z₁)).1, hS₁_of_inl z₁⟩ ⟨v_sub.1, hv_S₁⟩ := fun z₁ ↦
              (hT₁'tree.connected z₁ v₁).map f_hom
            by_cases hxc : x.1 ∈ (T.leafSetᶜ : Set W)
            · cases he_x : e ⟨x.1, hxc⟩ with
              | inl z₁ =>
                  have hxeq : x = ⟨(e.symm (.inl z₁)).1, hS₁_of_inl z₁⟩ := by
                    apply Subtype.ext
                    exact (congrArg Subtype.val (e.symm_apply_eq.mpr he_x.symm)).symm
                  rw [hxeq]
                  exact hreach_inl z₁
              | inr _ => exact absurd ⟨hxc, by rw [he_x]; rfl⟩ fun h ↦ x.2 (Or.inl h)
            · have hxl : T.IsLeaf x.1 := not_not.mp hxc
              obtain ⟨p, hxp, huniq⟩ := hxl
              have hp_nl : T.IsNonLeaf p :=
                hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using h3_W) hxp.symm
                  ⟨p, hxp, huniq⟩
              have hp_c : p ∈ (T.leafSetᶜ : Set W) := hp_nl.not_isLeaf
              have hp_not_newNL : p ∉ newNL := fun h ↦
                x.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨p, h, hxp.symm, ⟨p, hxp, huniq⟩⟩))
              have hp_S₁ : p ∈ S₁ := fun h ↦ h.elim hp_not_newNL (hnl_not_newL hp_c)
              have hxp₁ : T₁.Adj x ⟨p, hp_S₁⟩ := hxp
              cases he_p : e ⟨p, hp_c⟩ with
              | inl z₁ =>
                  have hpeq : (⟨p, hp_S₁⟩ : S₁) = ⟨(e.symm (.inl z₁)).1, hS₁_of_inl z₁⟩ := by
                    apply Subtype.ext
                    exact (congrArg Subtype.val (e.symm_apply_eq.mpr he_p.symm)).symm
                  exact (Adj.reachable hxp₁).trans (hpeq ▸ hreach_inl z₁)
              | inr _ => exact absurd ⟨hp_c, by rw [he_p]; rfl⟩ hp_not_newNL
          have hT₁_tree : T₁.IsTree := ⟨hT₁_conn, hT.isAcyclic.induce S₁⟩
          have hT₁_leaf_iff : ∀ x : S₁, T₁.IsLeaf x ↔ T.IsLeaf x.1 := fun x ↦ by
            constructor
            · intro hx_T₁
              by_contra hnl
              have he_inl : ∃ x₁ : Fin n₁, e ⟨x.1, hnl⟩ = .inl x₁ := by
                cases he_x : e ⟨x.1, hnl⟩ with
                | inl x₁ => exact ⟨x₁, rfl⟩
                | inr _ => exact absurd ⟨hnl, by rw [he_x]; rfl⟩ fun h ↦ x.2 (Or.inl h)
              obtain ⟨x₁, hx₁⟩ := he_inl
              have hx_eq : ⟨x.1, hnl⟩ = e.symm (.inl x₁) := e.eq_symm_apply.mpr hx₁
              have : Nontrivial (Fin n₁) := Fin.nontrivial_iff_two_le.mpr (by omega)
              by_cases hx₁_leaf : T₁'.IsLeaf x₁
              · have hx₁_ne : x₁ ≠ v₁ := fun h ↦ by
                  subst h
                  have hnl_v :=
                    hv₁.isNonLeaf_of_three_le_card hT₁'tree.connected (by simpa using hn1_3)
                  exact hnl_v.not_isLeaf hx₁_leaf
                rcases hx₁_leaf with ⟨y₁, hy₁_adj, huniq_x1⟩
                have hxT'_leaf : T'.IsLeaf ⟨x.1, hnl⟩ := by
                  rw [hx_eq]
                  refine ⟨e.symm (.inl y₁), ?_, fun z hz ↦ ?_⟩
                  · dsimp only
                    rw [← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
                    exact maChenStep_adj_inl_inl.mpr hy₁_adj
                  · have hadj : (maChenStep T₁' v₁ t).Adj (.inl x₁) (e z) := by
                      rw [← e.symm.map_rel_iff]; simpa using hz
                    rcases hez : e z with z₁ | (j | (_ | k))
                    · rw [hez, maChenStep_adj_inl_inl] at hadj
                      apply e.injective
                      rw [hez, huniq_x1 z₁ hadj, e.apply_symm_apply]
                    · rw [hez, maChenStep_adj_inl_inr_inl] at hadj; exact absurd hadj hx₁_ne
                    · rw [hez, maChenStep_adj_inl_center] at hadj; exact absurd hadj hx₁_ne
                    · rw [hez] at hadj; simp at hadj
                obtain ⟨l, hl_adj, hl_leaf⟩ :=
                  exists_isLeaf_adj_of_isLeaf_induce_compl_leafSet hT hxT'_leaf
                have hl_S₁ : l ∈ S₁ := by
                  rintro (⟨hc, _⟩ | h)
                  · exact hc hl_leaf
                  · rw [Set.mem_iUnion₂] at h
                    obtain ⟨z, hz, hzl⟩ := h
                    have hzx : z = x.1 := hl_leaf.eq_of_adj hzl.1.symm hl_adj.symm
                    exact x.2 (Or.inl (hzx ▸ hz))
                have hy_S₁ : (e.symm (.inl y₁)).1 ∈ S₁ := hS₁_of_inl y₁
                have hadj1 : T₁.Adj x ⟨(e.symm (.inl y₁)).1, hy_S₁⟩ := by
                  change T'.Adj ⟨x.1, hnl⟩ (e.symm (.inl y₁))
                  rw [hx_eq, ← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
                  exact maChenStep_adj_inl_inl.mpr hy₁_adj
                have hadj2 : T₁.Adj x ⟨l, hl_S₁⟩ := hl_adj
                have hne12 : (⟨(e.symm (.inl y₁)).1, hy_S₁⟩ : S₁) ≠ ⟨l, hl_S₁⟩ := fun h ↦
                  (e.symm (.inl y₁)).2 ((congrArg Subtype.val h) ▸ hl_leaf)
                have h2 : 2 ≤ (T₁.neighborFinset x).card :=
                  Finset.one_lt_card.mpr ⟨_, mem_nbrFinset.mpr hadj1, _, mem_nbrFinset.mpr hadj2,
                    hne12⟩
                rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
                rw [isLeaf_iff_degree_eq_one] at hx_T₁
                omega
              · have hx₁_nl : T₁'.IsNonLeaf x₁ :=
                  (isNonLeaf_iff_not_isLeaf hT₁'tree.connected).mpr hx₁_leaf
                obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := hx₁_nl
                have ha_S₁ := hS₁_of_inl a₁
                have hb_S₁ := hS₁_of_inl b₁
                have hadj1 : T₁.Adj x ⟨(e.symm (.inl a₁)).1, ha_S₁⟩ := by
                  change T'.Adj ⟨x.1, hnl⟩ (e.symm (.inl a₁))
                  rw [hx_eq, ← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
                  exact maChenStep_adj_inl_inl.mpr ha₁
                have hadj2 : T₁.Adj x ⟨(e.symm (.inl b₁)).1, hb_S₁⟩ := by
                  change T'.Adj ⟨x.1, hnl⟩ (e.symm (.inl b₁))
                  rw [hx_eq, ← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
                  exact maChenStep_adj_inl_inl.mpr hb₁
                have hne12 : (⟨(e.symm (.inl a₁)).1, ha_S₁⟩ : S₁) ≠
                    ⟨(e.symm (.inl b₁)).1, hb_S₁⟩ := fun h ↦ by
                  have hval : (e.symm (.inl a₁)).1 = (e.symm (.inl b₁)).1 :=
                    congrArg (fun q : S₁ ↦ q.1) h
                  have h1 := congrArg (fun q ↦ e q)
                    (Subtype.ext hval : e.symm (.inl a₁) = e.symm (.inl b₁))
                  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                  exact hab₁ (Sum.inl.inj h1)
                have h2 : 2 ≤ (T₁.neighborFinset x).card :=
                  Finset.one_lt_card.mpr ⟨_, mem_nbrFinset.mpr hadj1, _, mem_nbrFinset.mpr hadj2,
                    hne12⟩
                rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
                rw [isLeaf_iff_degree_eq_one] at hx_T₁
                omega
            · intro hx_T
              obtain ⟨p, hxp, huniq_x⟩ := hx_T
              have hp_nl : T.IsNonLeaf p :=
                hT.connected.isNonLeaf_of_adj_isLeaf (by simpa using h3_W) hxp.symm
                  ⟨p, hxp, huniq_x⟩
              have hp_c : p ∈ (T.leafSetᶜ : Set W) := hp_nl.not_isLeaf
              have hp_not_newNL : p ∉ newNL := fun h ↦
                x.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨p, h, hxp.symm, ⟨p, hxp, huniq_x⟩⟩))
              have hp_S₁ : p ∈ S₁ := fun h ↦ h.elim hp_not_newNL (hnl_not_newL hp_c)
              exact ⟨⟨p, hp_S₁⟩, hxp, fun y hy ↦ Subtype.ext (huniq_x y.1 hy)⟩
          have hS₁_compl_eq : ∀ x : S₁, x ∈ (T₁.leafSetᶜ : Set S₁) ↔
              ∃ hx : x.1 ∈ (T.leafSetᶜ : Set W), (e ⟨x.1, hx⟩).isLeft := fun x ↦ by
            rw [Set.mem_compl_iff, mem_leafSet_iff, hT₁_leaf_iff x]
            refine ⟨fun hx_nl ↦ ⟨hx_nl, ?_⟩, fun ⟨hx_nl, _⟩ ↦ hx_nl⟩
            cases he_x : e ⟨x.1, hx_nl⟩ with
            | inl _ => rfl
            | inr _ => exact absurd ⟨hx_nl, by rw [he_x]; rfl⟩ fun h ↦ x.2 (Or.inl h)
          let φ_to : (T₁.leafSetᶜ : Set S₁) → Fin n₁ := fun x ↦
            match e ⟨x.1.1, ((hS₁_compl_eq x.1).mp x.2).1⟩ with
            | .inl z₁ => z₁
            | .inr _ => ⟨0, by omega⟩
          let φ_inv : Fin n₁ → (T₁.leafSetᶜ : Set S₁) := fun z₁ ↦
            let z := e.symm (.inl z₁)
            have hzS : z.1 ∈ S₁ := hS₁_of_inl z₁
            ⟨⟨z.1, hzS⟩, (hS₁_compl_eq ⟨z.1, hzS⟩).mpr ⟨z.2, by
              rw [Subtype.coe_eta, e.apply_symm_apply]; rfl⟩⟩
          let φ : T₁.induce (T₁.leafSetᶜ : Set S₁) ≃g T₁' :=
            { toFun := φ_to
              invFun := φ_inv
              left_inv := fun x ↦ by
                apply Subtype.ext; apply Subtype.ext
                dsimp only [φ_inv, φ_to]
                have hleft := ((hS₁_compl_eq x.1).mp x.2).2
                cases he_x : e ⟨x.1.1, ((hS₁_compl_eq x.1).mp x.2).1⟩ with
                | inl z₁ => exact congrArg Subtype.val (e.symm_apply_eq.mpr he_x.symm)
                | inr _ => rw [he_x] at hleft; simp at hleft
              right_inv := fun z₁ ↦ by
                dsimp only [φ_to, φ_inv]
                have heq : e ⟨(e.symm (.inl z₁)).1, (e.symm (.inl z₁)).2⟩ = .inl z₁ := by
                  rw [Subtype.coe_eta, e.apply_symm_apply]
                simp [heq]
              map_rel_iff' := fun {x y} ↦ by
                have hx_left := ((hS₁_compl_eq x.1).mp x.2).2
                have hy_left := ((hS₁_compl_eq y.1).mp y.2).2
                change T₁'.Adj (φ_to x) (φ_to y) ↔ T.Adj x.1.1 y.1.1
                dsimp only [φ_to]
                cases hex : e ⟨x.1.1, ((hS₁_compl_eq x.1).mp x.2).1⟩ with
                | inr _ => rw [hex] at hx_left; simp at hx_left
                | inl x₁ =>
                    cases hey : e ⟨y.1.1, ((hS₁_compl_eq y.1).mp y.2).1⟩ with
                    | inr _ => rw [hey] at hy_left; simp at hy_left
                    | inl y₁ =>
                        change T₁'.Adj x₁ y₁ ↔
                          T'.Adj ⟨x.1.1, ((hS₁_compl_eq x.1).mp x.2).1⟩
                            ⟨y.1.1, ((hS₁_compl_eq y.1).mp y.2).1⟩
                        rw [← e.map_rel_iff, hex, hey, maChenStep_adj_inl_inl] }
          exact ⟨φ, hT₁_tree⟩
        obtain ⟨φ₁, hT₁_tree⟩ := hS₁_tree_prop
        have hih := ih hT₁_tree ⟨φ₁⟩
        let T₁ := T.induce S₁
        let D₁_W : Finset W := D.filter (· ∈ S₁)
        let D₁ : Finset S₁ := Finset.univ.filter fun x : S₁ ↦ x.1 ∈ D
        have hD₁_card : D₁.card = D₁_W.card := by
          let f : D₁ → D₁_W := fun ⟨x, hx⟩ ↦ ⟨x.1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).2, x.2⟩⟩
          have hbij : Function.Bijective f :=
            ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : D₁_W ↦ y.1) h)),
             fun ⟨w, hw⟩ ↦ by
               obtain ⟨hwD, hwS⟩ := Finset.mem_filter.mp hw
               exact ⟨⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD⟩⟩, rfl⟩⟩
          change D₁.card = D₁_W.card
          rw [← Fintype.card_coe D₁, ← Fintype.card_coe D₁_W]
          exact Fintype.card_of_bijective hbij
        have hD₁_ind : T₁.IsIndepSet (D₁ : Set S₁) := by
          intro a ha b hb hne hadj
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, D₁] at ha hb
          exact hD.isIndepSet ha hb (fun h ↦ hne (Subtype.ext h)) hadj
        have hsep : ∀ z ∈ newNL ∪ newL, ∀ x ∈ S₁, z ≠ v_sub.1 →
            T.dist x z ≤ 2 → T.dist x v_sub.1 ≤ 1 := by
          intro z hz x hx hzv hdist
          have hadj_x : ∀ y ∈ newNL ∪ newL, ∀ u ∈ S₁, y ≠ v_sub.1 → T.Adj u y → u = v_sub.1 := by
            intro y hy u hu _ huy
            rcases hy with ⟨hyc, hyr⟩ | hyl
            · by_cases huc : u ∈ (T.leafSetᶜ : Set W)
              · have hmc : (maChenStep T₁' v₁ t).Adj (e ⟨u, huc⟩) (e ⟨y, hyc⟩) :=
                  e.map_rel_iff.mpr (huy : T'.Adj ⟨u, huc⟩ ⟨y, hyc⟩)
                have hu_left : (e ⟨u, huc⟩).isLeft := by
                  cases he_u : e ⟨u, huc⟩ with
                  | inl _ => rfl
                  | inr _ => exact absurd ⟨huc, by rw [he_u]; rfl⟩ fun h ↦ hu (Or.inl h)
                rcases heu : e ⟨u, huc⟩ with u₁ | ru <;> rcases hey : e ⟨y, hyc⟩ with y₁ | ry
                · rw [hey] at hyr; simp at hyr
                · rw [heu, hey] at hmc
                  rcases ry with j | (_ | k)
                  · rw [maChenStep_adj_inl_inr_inl] at hmc
                    subst hmc
                    exact congrArg Subtype.val (e.injective (heu.trans (e.apply_symm_apply _).symm))
                  · rw [maChenStep_adj_inl_center] at hmc
                    subst hmc
                    exact congrArg Subtype.val (e.injective (heu.trans (e.apply_symm_apply _).symm))
                  · exact absurd hmc (maChenStep_adj_inl_some u₁ k)
                · rw [heu] at hu_left; simp at hu_left
                · rw [heu] at hu_left; simp at hu_left
              · have hul : T.IsLeaf u := not_not.mp huc
                have hu_newL : u ∈ newL :=
                  Set.mem_iUnion₂.mpr ⟨y, ⟨hyc, hyr⟩, mem_leafNeighbors_iff.mpr ⟨huy.symm, hul⟩⟩
                exact absurd (Or.inr hu_newL) hu
            · rw [Set.mem_iUnion₂] at hyl
              obtain ⟨p, hp_nl, hpy, hy_leaf⟩ := hyl
              have hup_eq : u = p := hy_leaf.eq_of_adj huy.symm hpy.symm
              exact absurd (Or.inl (hup_eq ▸ hp_nl)) hu
          obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist x z
          have hq_le : q.length ≤ 2 := hq.trans_le hdist
          cases q with
          | nil => exact absurd hz hx
          | @cons _ y _ hxy q' =>
              cases q' with
              | nil =>
                  have hyz : x = v_sub.1 := hadj_x z hz x hx hzv hxy
                  subst hyz; simp
              | @cons _ y₂ _ hy2 q'' =>
                  cases q'' with
                  | nil =>
                      by_cases hy_S₁ : y ∈ S₁
                      · have hyv : y = v_sub.1 := hadj_x z hz y hy_S₁ hzv hy2
                        subst hyv
                        exact (T.dist_le (Walk.cons hxy Walk.nil)).trans_eq rfl
                      · have hy_nnl : y ∈ newNL ∪ newL := not_not.mp hy_S₁
                        have hy_ne : y ≠ v_sub.1 := fun h ↦ hy_S₁ (h ▸ hv_S₁)
                        have hyv : x = v_sub.1 := hadj_x y hy_nnl x hx hy_ne hxy
                        subst hyv; simp
                  | cons _ _ => simp at hq_le
        have hD₁_dom : T₁.IsDistDominatingSet 2 (D₁ : Set S₁) := fun x ↦ by
          obtain ⟨z, hzD, hdz⟩ := hD.isDistDominatingSet x.1
          by_cases hzS : z ∈ S₁
          · refine ⟨⟨z, hzS⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzD⟩), ?_⟩
            rwa [edist_induce_eq_of_isTree hT hT₁_tree x ⟨z, hzS⟩]
          · have hz_nnl : z ∈ newNL ∪ newL := not_not.mp hzS
            have hzv : z ≠ v_sub.1 := fun h ↦ hzS (h ▸ hv_S₁)
            have hxz_le : T.dist x.1 z ≤ 2 := by
              rw [← (hT.connected x.1 z).coe_dist_eq_edist] at hdz
              exact Nat.cast_le.mp hdz
            have hxv_le : T.dist x.1 v_sub.1 ≤ 1 := hsep z hz_nnl x.1 x.2 hzv hxz_le
            by_cases hvD : v_sub.1 ∈ D
            · refine ⟨⟨v_sub.1, hv_S₁⟩, Finset.mem_coe.mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩), ?_⟩
              rw [← (hT₁_tree.connected x ⟨v_sub.1, hv_S₁⟩).coe_dist_eq_edist,
                dist_induce_eq_of_isTree hT hT₁_tree x ⟨v_sub.1, hv_S₁⟩]
              exact Nat.cast_le.mpr (hxv_le.trans (by decide))
            · have hwD : w_sub.1 ∈ D :=
                isLeaf_min_indepDistDomSet_mem hT hD hDmin hvw_adj.symm w_sub.2
                  hw_nbrs huniq_w hvD
              refine ⟨⟨w_sub.1, hw_S₁⟩, Finset.mem_coe.mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwD⟩), ?_⟩
              rw [← (hT₁_tree.connected x ⟨w_sub.1, hw_S₁⟩).coe_dist_eq_edist,
                dist_induce_eq_of_isTree hT hT₁_tree x ⟨w_sub.1, hw_S₁⟩]
              have htri := hT.connected.dist_triangle (u := x.1) (v := v_sub.1) (w := w_sub.1)
              rw [dist_eq_one_iff_adj.mpr hvw_adj] at htri
              dsimp only at *
              exact Nat.cast_le.mpr (by omega)
        have hT₁_le : T₁.indepDistDomNum 2 ≤ D₁.card :=
          indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hD₁_ind, hD₁_dom⟩
        have ht_le_diff : t ≤ (D \ D₁_W).card := by
          by_cases hvD : v_sub.1 ∈ D
          · have huD : u_sub.1 ∉ D := fun h ↦ hD.isIndepSet hvD h hvu_adj.ne hvu_adj
            have ha_mem : ∀ k : Fin t, (a_sub k).1 ∈ D \ D₁_W := fun k ↦ by
              refine Finset.mem_sdiff.mpr ⟨isLeaf_min_indepDistDomSet_mem hT hD hDmin
                (hua_adj k).symm (a_sub k).2 (ha_nbrs k) (huniq_a k) huD, fun h ↦ ?_⟩
              exact (Finset.mem_filter.mp h).2 (Or.inl (ha_newNL k))
            have hinj_a : Function.Injective (fun k : Fin t ↦ (a_sub k).1) := fun k₁ k₂ h ↦ by
              have h1 := congrArg (fun z ↦ e z) (Subtype.ext h : a_sub k₁ = a_sub k₂)
              dsimp [a_sub] at h1
              rw [e.apply_symm_apply, e.apply_symm_apply] at h1
              cases h1; rfl
            calc t = (Finset.univ.image fun k : Fin t ↦ (a_sub k).1).card := by
                  rw [Finset.card_image_of_injective _ hinj_a, Finset.card_univ, Fintype.card_fin]
              _ ≤ (D \ D₁_W).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ ↦
                  ha_mem k)
          · by_cases huD : u_sub.1 ∈ D
            · let B : Fin (t - 1) → Finset W := fun j ↦
                (D \ D₁_W).filter fun z ↦ z = (b_sub j).1 ∨ z ∈ T.leafNeighbors (b_sub j).1
              have hB_pos : ∀ j : Fin (t - 1), 1 ≤ (B j).card := fun j ↦ by
                obtain ⟨z, hzD, hz⟩ := leafBlock_hits_dom hT hD (hb_nbrs j) (huniq_b j) hvD
                have hz_not_S₁ : z ∉ D₁_W := fun h ↦ by
                  have hzS := (Finset.mem_filter.mp h).2
                  rcases hz with rfl | hzl
                  · exact hzS (Or.inl (hb_newNL j))
                  · exact hzS (Or.inr (Set.mem_iUnion₂.mpr ⟨_, hb_newNL j, hzl⟩))
                exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hzD, hz_not_S₁⟩, hz⟩⟩
              have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (t - 1))) B := by
                intro j₁ _ j₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro z hz₁ hz₂
                obtain ⟨_, hz₁'⟩ := Finset.mem_filter.mp hz₁
                obtain ⟨_, hz₂'⟩ := Finset.mem_filter.mp hz₂
                have hbj_ne : (b_sub j₁).1 ≠ (b_sub j₂).1 := fun h ↦ hne <| by
                  have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : b_sub j₁ = b_sub j₂)
                  dsimp [b_sub] at h1
                  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                  cases h1; rfl
                rcases hz₁' with h₁ | hz₁l <;> rcases hz₂' with h₂ | hz₂l
                · exact hbj_ne (h₁.symm.trans h₂)
                · rw [h₁] at hz₂l; exact (b_sub j₁).2 hz₂l.2
                · rw [h₂] at hz₁l; exact (b_sub j₂).2 hz₁l.2
                · exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hbj_ne) hz₁l hz₂l
              have hu_not_B : u_sub.1 ∉ Finset.univ.biUnion B := fun hmem ↦ by
                rw [Finset.mem_biUnion] at hmem
                obtain ⟨j, _, huj⟩ := hmem
                obtain ⟨_, huj'⟩ := Finset.mem_filter.mp huj
                rcases huj' with h | h
                · have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : u_sub = b_sub j)
                  dsimp [u_sub, b_sub] at h1
                  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                  cases h1
                · exact u_sub.2 h.2
              have hu_sdiff : u_sub.1 ∈ D \ D₁_W :=
                Finset.mem_sdiff.mpr ⟨huD, fun h ↦ (Finset.mem_filter.mp h).2 (Or.inl hu_newNL)⟩
              have hsub : insert u_sub.1 (Finset.univ.biUnion B) ⊆ D \ D₁_W :=
                Finset.insert_subset_iff.mpr ⟨hu_sdiff, Finset.biUnion_subset.mpr fun _ _ ↦
                  Finset.filter_subset _ _⟩
              have hle : 1 + (t - 1) ≤ (D \ D₁_W).card := by
                calc 1 + (t - 1) = 1 + ∑ _j : Fin (t - 1), 1 := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                        smul_eq_mul, mul_one]
                  _ ≤ 1 + ∑ j : Fin (t - 1), (B j).card :=
                      Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ hB_pos j) 1
                  _ = (insert u_sub.1 (Finset.univ.biUnion B)).card := by
                      rw [Finset.card_insert_of_notMem hu_not_B, Finset.card_biUnion
                        (fun a _ b _ h ↦ hB_disj (Finset.mem_univ a) (Finset.mem_univ b) h),
                        add_comm]
                  _ ≤ (D \ D₁_W).card := Finset.card_le_card hsub
              omega
            · let A : Fin t → Finset W := fun k ↦
                (D \ D₁_W).filter fun z ↦ z = (a_sub k).1 ∨ z ∈ T.leafNeighbors (a_sub k).1
              have hA_pos : ∀ k : Fin t, 1 ≤ (A k).card := fun k ↦ by
                obtain ⟨z, hzD, hz⟩ := leafBlock_hits_dom hT hD (ha_nbrs k) (huniq_a k) huD
                have hz_not_S₁ : z ∉ D₁_W := fun h ↦ by
                  have hzS := (Finset.mem_filter.mp h).2
                  rcases hz with rfl | hzl
                  · exact hzS (Or.inl (ha_newNL k))
                  · exact hzS (Or.inr (Set.mem_iUnion₂.mpr ⟨_, ha_newNL k, hzl⟩))
                exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨hzD, hz_not_S₁⟩, hz⟩⟩
              have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t)) A := by
                intro k₁ _ k₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro z hz₁ hz₂
                obtain ⟨_, hz₁'⟩ := Finset.mem_filter.mp hz₁
                obtain ⟨_, hz₂'⟩ := Finset.mem_filter.mp hz₂
                have hak_ne : (a_sub k₁).1 ≠ (a_sub k₂).1 := fun h ↦ hne <| by
                  have h1 := congrArg (fun q ↦ e q) (Subtype.ext h : a_sub k₁ = a_sub k₂)
                  dsimp [a_sub] at h1
                  rw [e.apply_symm_apply, e.apply_symm_apply] at h1
                  cases h1; rfl
                rcases hz₁' with h₁ | hz₁l <;> rcases hz₂' with h₂ | hz₂l
                · exact hak_ne (h₁.symm.trans h₂)
                · rw [h₁] at hz₂l; exact (a_sub k₁).2 hz₂l.2
                · rw [h₂] at hz₁l; exact (a_sub k₂).2 hz₁l.2
                · exact Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hak_ne) hz₁l hz₂l
              calc t = ∑ _k : Fin t, 1 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ ∑ k : Fin t, (A k).card := Finset.sum_le_sum fun k _ ↦ hA_pos k
                _ = (Finset.univ.biUnion A).card :=
                    (Finset.card_biUnion
                      (fun a _ b _ h ↦ hA_disj (Finset.mem_univ a) (Finset.mem_univ b) h)).symm
                _ ≤ (D \ D₁_W).card := Finset.card_le_card
                    (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
        have hD_split : (D \ D₁_W).card + D₁_W.card = D.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ D)
        change n₁ ≤ 2 * T₁.indepDistDomNum 2 at hih
        omega

theorem maChenTree_compl_leafSet_lower_bound.{u} {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hmc : IsMaChenTree (T.induce (T.leafSetᶜ : Set V))) :
    Nat.card (T.leafSetᶜ : Set V) ≤ 2 * T.indepDistDomNum 2 := by
  rw [isMaChenTree_iff] at hmc
  obtain ⟨n, T₀, hT₀, ⟨e⟩⟩ := hmc
  have hc : Nat.card (T.leafSetᶜ : Set V) = n := by
    simpa using Nat.card_congr e.toEquiv
  rw [hc]
  exact maChenFin_compl_leafSet_lower_bound hT₀ hT ⟨e⟩

end MaChenLeafLowerBound

end Papers.arxiv_2508_12804
