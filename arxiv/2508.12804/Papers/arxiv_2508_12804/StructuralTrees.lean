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

public import Papers.arxiv_2508_12804.AttachedPaths

/-!
# Structural Lemma for Extremal Trees (`lemma:structural`)

Formalizes Lemma 3.4 (`lemma:structural`, items `(i)`–`(v)`) from Csilla Bujtás, Vesna Iršič
Chenoweth, Sandi Klavžar, and Gang Zhang, *"Revisiting $d$-distance (independent) domination in
trees and in bipartite graphs"* (`arXiv:2508.12804`).

## Main declarations

- `structural_tree_lemma`: for a finite tree $T$ of diameter $s = \mathrm{diam}(T) \ge 2d + 1$
  ($d \ge 2$) without $P_{d+1}$-support vertices or $(P_i, P_j)$-support vertices
  ($1 \le i \le d - 1$, $1 \le j \le d$), establishes all five properties `(i)`–`(v)` along a
  diametrical path $P = v_1 v_2 \dots v_{s+1}$ rooted at $v_{s+1}$ (indexed 0-based as
  `p.getVert k` for `0 ≤ k ≤ s`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Diametrical Path Endpoints and Branch Distance Bounds -/

section DiametricalPathHelpers

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

private lemma adj_of_walk_getVert {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) {k : ℕ} (hk : k + 1 ≤ p.length) :
    G.Adj (p.getVert k) (p.getVert (k + 1)) :=
  p.adj_getVert_succ hk

lemma diam_path_isChild_succ {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} {s : ℕ} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = s)
    {k : ℕ} (hk : k < s) :
    hT.IsChild y (p.getVert (k + 1)) (p.getVert k) := by
  have hadj : T.Adj (p.getVert (k + 1)) (p.getVert k) := (p.adj_getVert_succ (by omega)).symm
  obtain ⟨_, hdk⟩ := walk_getVert_dist_split hT.connected p hp (k := k) (by omega)
  obtain ⟨_, hdk1⟩ := walk_getVert_dist_split hT.connected p hp (k := k + 1) (by omega)
  rw [hT.isChild_iff_adj_and_dist_eq]
  refine ⟨hadj, ?_⟩
  rw [SimpleGraph.dist_comm (u := y), SimpleGraph.dist_comm (u := y), hdk, hdk1, hps]
  omega

lemma diam_path_bridgeReachSet_dist_le {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} {s : ℕ} (hs : T.diam = s) (p : T.Walk x y)
    (hp : p.length = T.dist x y) (hps : p.length = s) {k : ℕ} (hk : k < s) :
    x ∈ T.bridgeReachSet (p.getVert k) (p.getVert (k + 1)) ∧
      y ∈ T.bridgeReachSet (p.getVert (k + 1)) (p.getVert k) ∧
      ∀ z ∈ T.bridgeReachSet (p.getVert k) (p.getVert (k + 1)), T.dist (p.getVert k) z ≤ k := by
  have : Nonempty V := hT.connected.nonempty
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  let v := p.getVert k
  let u := p.getVert (k + 1)
  have hvu : T.Adj v u := p.adj_getVert_succ (by omega)
  obtain ⟨hdxv, hdv_y⟩ := walk_getVert_dist_split hT.connected p hp (k := k) (by omega)
  obtain ⟨hdxu, hdu_y⟩ := walk_getVert_dist_split hT.connected p hp (k := k + 1) (by omega)
  have hx_mem : x ∈ T.bridgeReachSet v u := by
    by_contra hno
    have hx_u := (mem_bridgeReachSet_compl_iff hT hvu x).mpr hno
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu)
      (T.self_mem_bridgeReachSet v u) hx_u
    rw [SimpleGraph.dist_self, zero_add, SimpleGraph.dist_comm (u := v) (v := x),
      SimpleGraph.dist_comm (u := u) (v := x)] at hd
    change T.dist x v = k at hdxv
    change T.dist x u = k + 1 at hdxu
    omega
  have hy_mem : y ∈ T.bridgeReachSet u v := by
    by_contra hno
    have hy_v := (mem_bridgeReachSet_compl_iff hT hvu.symm y).mpr hno
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu)
      hy_v (T.self_mem_bridgeReachSet u v)
    rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := y) (v := v),
      SimpleGraph.dist_comm (u := y) (v := u)] at hd
    change T.dist v y = p.length - k at hdv_y
    change T.dist u y = p.length - (k + 1) at hdu_y
    omega
  refine ⟨hx_mem, hy_mem, fun z hz ↦ ?_⟩
  have hd := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu) hz hy_mem
  have hle : T.dist z y ≤ s := hs ▸ T.dist_le_diam hne_top
  change T.dist u y = p.length - (k + 1) at hdu_y
  rw [SimpleGraph.dist_comm (u := v) (v := z)]
  omega

lemma degree_diam_endpoint_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {x y : V} {s : ℕ} (hs : T.diam = s) (hpos : 1 ≤ s)
    (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = s) :
    T.degree y = 1 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  let u := p.getVert (s - 1)
  have hy_eq : p.getVert s = y := by rw [← hps]; exact p.getVert_length
  have huy : T.Adj u y := by
    have ha := p.adj_getVert_succ (i := s - 1) (by omega)
    simpa [u, show s - 1 + 1 = s by omega, hy_eq] using ha
  have hbr := diam_path_bridgeReachSet_dist_le hT hs p hp hps (k := s - 1) (by omega)
  have hx_mem : x ∈ T.bridgeReachSet u y := by
    simpa [u, show s - 1 + 1 = s by omega, hy_eq] using hbr.1
  obtain ⟨hdxu, _⟩ := walk_getVert_dist_split hT.connected p hp (k := s - 1) (by omega)
  have hsub : T.neighborFinset y = {u} := by
    ext w
    rw [mem_nbrFinset, Finset.mem_singleton]
    refine ⟨fun hyw ↦ ?_, fun hwu ↦ hwu ▸ huy.symm⟩
    by_contra hwu
    have hdist := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor huy.symm hyw (Ne.symm hwu)
      hx_mem (T.self_mem_bridgeReachSet w y)
    have hle : T.dist x w ≤ s := hs ▸ T.dist_le_diam hne_top
    rw [SimpleGraph.dist_self, add_zero] at hdist
    change T.dist x u = s - 1 at hdxu
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

private lemma attachedPath_of_bridge_dist_le {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {d m : ℕ} (hd : 2 ≤ d) (hm_pos : 1 ≤ m) (hm_le : m ≤ d)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {v a : V} (hva : T.Adj v a) (hdist_le : ∀ z ∈ T.bridgeReachSet a v, T.dist v z ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ IsAttachedPath T v a k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hdeg_le : ∀ z ∈ T.bridgeReachSet a v, T.degree z ≤ 2 := fun z hz ↦ by
    by_contra hgt
    by_cases hm1 : m = 1
    · have ha_eq : z = a := by
        have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hva.symm)
          hz (T.self_mem_bridgeReachSet v a)
        rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := z) (v := v)] at hdist
        have hz1 : T.dist z a = 0 := by have := hdist_le z hz; omega
        exact hT.connected.dist_eq_zero_iff.mp hz1
      subst ha_eq
      have hsub : T.neighborFinset z ⊆ {v} := fun w hw ↦ by
        rw [mem_nbrFinset] at hw
        rw [Finset.mem_singleton]
        by_contra hwv
        have hcut := (hT.isBridge_of_adj hva.symm).isBridgeCut_bridgeReachSet hva.symm
        have hw_mem : w ∈ T.bridgeReachSet z v := by
          by_contra hno
          obtain ⟨_, hwv'⟩ := hcut.2.2.2 hw (T.self_mem_bridgeReachSet z v) hno
          exact hwv hwv'
        have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hva.symm)
          hw_mem (T.self_mem_bridgeReachSet v z)
        rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := w) (v := z),
          dist_eq_one_iff_adj.mpr hw, SimpleGraph.dist_comm (u := w) (v := v)] at hdist
        have := hdist_le w hw_mem
        omega
      have hc : T.degree z ≤ 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
      omega
    · obtain ⟨z_star, a', b', ha1, ha', hb1, hb', hdbl⟩ :=
        exists_isDoublePathSupportVertex_of_branch_dist_le hT hva (by omega : 2 ≤ m)
          hdist_le ⟨z, hz, by omega⟩
      exact hno_dbl z_star a' b' ha1 (by omega) hb1 (by omega) hdbl
  have hp := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hva hdeg_le
  obtain ⟨hk1, _, e, he0⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  let k := Nat.card (T.bridgeReachSet a v)
  have hk_le : k ≤ m := by
    let last : T.bridgeReachSet a v := e.symm ⟨k - 1, by omega⟩
    have hdz := dist_of_isAttachedPath hT hva e he0 last.2
    have hev : e last = ⟨k - 1, by omega⟩ := e.apply_symm_apply _
    rw [hev] at hdz
    dsimp at hdz
    have := hdist_le last.1 last.2
    omega
  exact ⟨k, hk1, hk_le, hp⟩

private lemma diam_path_degree_eq_two_of_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {d s : ℕ} (hd : 2 ≤ d) (hs : T.diam = s)
    (hs_ge : 2 * d + 1 ≤ s)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1) :
    T.degree (p.getVert k) = 2 := by
  classical
  let v := p.getVert k
  let w := p.getVert (k - 1)
  let u := p.getVert (k + 1)
  have hvw : T.Adj v w := by
    have ha := p.adj_getVert_succ (i := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at ha
    exact ha.symm
  have hvu : T.Adj v u := p.adj_getVert_succ (by omega)
  obtain ⟨hdw, _⟩ := walk_getVert_dist_split hT.connected p hp (k := k - 1) (by omega)
  obtain ⟨hdu, _⟩ := walk_getVert_dist_split hT.connected p hp (k := k + 1) (by omega)
  have hwu : w ≠ u := fun h ↦ by
    change T.dist x w = k - 1 at hdw
    change T.dist x u = k + 1 at hdu
    rw [h] at hdw
    omega
  have hsub2 : ({w, u} : Finset V) ⊆ T.neighborFinset v := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_nbrFinset] at hz ⊢
    rcases hz with rfl | rfl <;> assumption
  have hdeg_ge2 : 2 ≤ T.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hwu]
    exact Finset.card_le_card hsub2
  by_contra hne2
  change T.degree v ≠ 2 at hne2
  have hdeg_ge3 : 3 ≤ T.degree v := by omega
  have hdiff_ne : (T.neighborFinset v \ {w, u}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub2, Finset.card_pair hwu,
      SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc⟩ := hdiff_ne
  rw [Finset.mem_sdiff, mem_nbrFinset, Finset.mem_insert, Finset.mem_singleton] at hc
  obtain ⟨hvc, hc_ne⟩ := hc
  push Not at hc_ne
  obtain ⟨hcw, hcu⟩ := hc_ne
  have hbr := diam_path_bridgeReachSet_dist_le hT hs p hp hps (k := k) (by omega)
  have hdist_sub : ∀ {a : V}, T.Adj v a → a ≠ u →
      ∀ z ∈ T.bridgeReachSet a v, T.dist v z ≤ k := fun {a} hva hau z hz ↦ by
    have hsplit := Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvu) z
    have hz_vu : z ∈ T.bridgeReachSet v u :=
      hsplit.mpr (Or.inr (Set.mem_biUnion ⟨hva, hau⟩ hz))
    exact hbr.2.2 z hz_vu
  obtain ⟨k₁, hk1_pos, hk1_le, hp₁⟩ :=
    attachedPath_of_bridge_dist_le hT hd hk1 (by omega : k ≤ d) hno_dbl hvw (hdist_sub hvw hwu)
  obtain ⟨k₂, hk2_pos, hk2_le, hp₂⟩ :=
    attachedPath_of_bridge_dist_le hT hd hk1 (by omega : k ≤ d) hno_dbl hvc (hdist_sub hvc hcu)
  exact hno_dbl v k₁ k₂ hk1_pos (hk1_le.trans hkd) hk2_pos (hk2_le.trans (by omega))
    ((isDoublePathSupportVertex_iff _ _ _ _).mpr ⟨w, c, hcw.symm, hp₁, hp₂⟩)

private lemma diam_path_degree_d_ge_three {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {d s : ℕ} (hd : 2 ≤ d) (hs : T.diam = s)
    (hs_ge : 2 * d + 1 ≤ s) (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = s) :
    3 ≤ T.degree (p.getVert d) := by
  classical
  let v := p.getVert d
  let w := p.getVert (d - 1)
  let u := p.getVert (d + 1)
  have hvw : T.Adj v w := by
    have ha := p.adj_getVert_succ (i := d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega] at ha
    exact ha.symm
  have hvu : T.Adj v u := p.adj_getVert_succ (by omega)
  obtain ⟨hdw, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d - 1) (by omega)
  obtain ⟨hdu, _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 1) (by omega)
  have hwu : w ≠ u := fun h ↦ by
    change T.dist x w = d - 1 at hdw
    change T.dist x u = d + 1 at hdu
    rw [h] at hdw
    omega
  have hsub2 : ({w, u} : Finset V) ⊆ T.neighborFinset v := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_nbrFinset] at hz ⊢
    rcases hz with rfl | rfl <;> assumption
  have hdeg_ge2 : 2 ≤ T.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hwu]
    exact Finset.card_le_card hsub2
  by_contra hlt3
  change ¬ 3 ≤ T.degree v at hlt3
  have hdeg2 : T.degree v = 2 := by omega
  have hnbr_eq : T.neighborFinset v = {w, u} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by
      rw [Finset.card_pair hwu, SimpleGraph.card_neighborFinset_eq_degree, hdeg2])).symm
  have hbr := diam_path_bridgeReachSet_dist_le hT hs p hp hps (k := d) (by omega)
  have hdeg_vu : ∀ z ∈ T.bridgeReachSet v u, T.degree z ≤ 2 := fun z hz ↦ by
    have hsplit := Set.ext_iff.mp (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvu) z
    rcases hsplit.mp hz with rfl | hmem
    · exact hdeg2.le
    · obtain ⟨a, ⟨hva, hau⟩, hza⟩ := Set.mem_iUnion₂.mp hmem
      have ha_eq : a = w := by
        have ha_mem : a ∈ T.neighborFinset v := mem_nbrFinset.mpr hva
        rw [hnbr_eq, Finset.mem_insert, Finset.mem_singleton] at ha_mem
        exact ha_mem.resolve_right hau
      subst ha_eq
      have hdist_w : ∀ z' ∈ T.bridgeReachSet w v, T.dist v z' ≤ d := fun z' hz' ↦
        hbr.2.2 z' ((Set.ext_iff.mp
          (hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hvu) z').mpr
            (Or.inr (Set.mem_biUnion ⟨hvw, hwu⟩ hz')))
      by_contra hgt2
      obtain ⟨z_star, a', b', ha1, ha', hb1, hb', hdbl⟩ :=
        exists_isDoublePathSupportVertex_of_branch_dist_le hT hvw hd hdist_w
          ⟨z, hza, by omega⟩
      exact hno_dbl z_star a' b' ha1 ha' hb1 (by omega) hdbl
  have hp_uv := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hvu.symm hdeg_vu
  obtain ⟨hk_pos, _, e, he0⟩ := (isAttachedPath_iff _ _ _ _).mp hp_uv
  let k := Nat.card (T.bridgeReachSet v u)
  have hdx := dist_of_isAttachedPath hT hvu.symm e he0 hbr.1
  obtain ⟨hdxu', _⟩ := walk_getVert_dist_split hT.connected p hp (k := d + 1) (by omega)
  have hdux : T.dist u x = d + 1 := by rw [SimpleGraph.dist_comm]; exact hdxu'
  have hk_ge : d + 1 ≤ k := by have := (e ⟨x, hbr.1⟩).isLt; omega
  have hk_le : k ≤ d + 1 := by
    let last : T.bridgeReachSet v u := e.symm ⟨k - 1, by omega⟩
    have hdz := dist_of_isAttachedPath hT hvu.symm e he0 last.2
    have hev : e last = ⟨k - 1, by omega⟩ := e.apply_symm_apply _
    rw [hev] at hdz
    dsimp at hdz
    have hlast_dist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu)
      last.2 (T.self_mem_bridgeReachSet u v)
    rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := last.1) (v := u),
      SimpleGraph.dist_comm (u := last.1) (v := v)] at hlast_dist
    have hlast_le : T.dist v last.1 ≤ d := hbr.2.2 last.1 last.2
    omega
  have hk_eq : k = d + 1 := by omega
  exact hno_pd1 u ((isPathSupportVertex_iff _ _ _).mpr ⟨v, hk_eq ▸ hp_uv⟩)

end DiametricalPathHelpers

/-! ### 2. Main Structural Lemma (`lemma:structural`, (i)–(v)) -/

section StructuralMain

lemma structural_sector_uniformSubdividedStar {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {r v : V} (hr_leaf : T.degree r = 1) (hdeg_v : 3 ≤ T.degree v)
    (huniq : ∀ u ∈ hT.sector r v, u ≠ v → T.degree u ≤ 2) :
    ∃ t : ℕ, 2 ≤ t ∧
      ∃ e : T.induce (hT.sector r v) ≃g uniformSubdividedStar t d,
        e ⟨v, hT.self_mem_sector r v⟩ = none := by
  classical
  have hvr : v ≠ r := fun h ↦ by subst h; omega
  have hch_v := hT.isChild_treeParent hvr
  let ch := hT.childrenFinset r v
  have hch_eq : ch = T.neighborFinset v \ {hT.treeParent r v} := by
    ext c
    rw [hT.mem_childrenFinset_iff, Finset.mem_sdiff, mem_nbrFinset, Finset.mem_singleton]
    refine ⟨fun hc ↦ ⟨hc.adj, fun h ↦ ?_⟩, fun ⟨hvc, hne⟩ ↦ ?_⟩
    · have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
      have h2 := (hT.isChild_iff_adj_and_dist_eq.mp hch_v).2
      rw [h] at h1
      omega
    · rcases hT.adj_iff_isChild_or_isChild (o := r).mp hvc with hc | hc
      · exact hc
      · exact absurd (hc.unique_parent hch_v) hne
  have hp_mem : hT.treeParent r v ∈ T.neighborFinset v := mem_nbrFinset.mpr hch_v.adj.symm
  have hch_card : 2 ≤ ch.card := by
    rw [hch_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp_mem),
      Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  have hc_attach : ∀ c ∈ ch, IsAttachedPath T v c d := fun c hc ↦ by
    have hc_ch : hT.IsChild r v c := hT.mem_childrenFinset_iff.mp hc
    have hc_deg : ∀ z ∈ T.bridgeReachSet c v, T.degree z ≤ 2 := fun z hz ↦ by
      rw [← sector_eq_bridgeReachSet_of_isChild hT hc_ch] at hz
      have hz_sec : z ∈ hT.sector r v := hT.isAncestor_trans hc_ch.isAncestor hz
      have hzv : z ≠ v := fun h ↦ not_mem_bridgeReachSet_right hT hc_ch.adj.symm
        (sector_eq_bridgeReachSet_of_isChild hT hc_ch ▸ (h ▸ hz))
      exact huniq z hz_sec hzv
    have hp := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hc_ch.adj hc_deg
    let k := Nat.card (T.bridgeReachSet c v)
    obtain ⟨hk_pos, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp
    have hk_le : k ≤ d := by
      by_contra hgt
      obtain ⟨w, hw⟩ := exists_isPathSupportVertex_of_le_isAttachedPath hT (by omega : 1 ≤ d + 1)
        (by omega : d + 1 ≤ k) hp
      exact hno_pd1 w hw
    have hk_ge : d ≤ k := by
      by_contra hlt
      obtain ⟨c', hc', hcc'⟩ : ∃ c' ∈ ch, c' ≠ c :=
        Finset.exists_mem_ne (by omega : 1 < ch.card) c
      have hc'_ch : hT.IsChild r v c' := hT.mem_childrenFinset_iff.mp hc'
      have hc'_deg : ∀ z ∈ T.bridgeReachSet c' v, T.degree z ≤ 2 := fun z hz ↦ by
        rw [← sector_eq_bridgeReachSet_of_isChild hT hc'_ch] at hz
        have hz_sec : z ∈ hT.sector r v := hT.isAncestor_trans hc'_ch.isAncestor hz
        have hzv : z ≠ v := fun h ↦ not_mem_bridgeReachSet_right hT hc'_ch.adj.symm
          (sector_eq_bridgeReachSet_of_isChild hT hc'_ch ▸ (h ▸ hz))
        exact huniq z hz_sec hzv
      have hp' := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hc'_ch.adj hc'_deg
      let k' := Nat.card (T.bridgeReachSet c' v)
      obtain ⟨hk'_pos, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp'
      have hk'_le : k' ≤ d := by
        by_contra hgt'
        obtain ⟨w, hw⟩ := exists_isPathSupportVertex_of_le_isAttachedPath hT (by omega : 1 ≤ d + 1)
          (by omega : d + 1 ≤ k') hp'
        exact hno_pd1 w hw
      exact hno_dbl v k k' hk_pos (by omega) hk'_pos hk'_le
        ((isDoublePathSupportVertex_iff _ _ _ _).mpr ⟨c, c', hcc'.symm, hp, hp'⟩)
    have hk_eq : k = d := by omega
    exact hk_eq ▸ hp
  obtain ⟨e, he0⟩ := iso_uniformSubdividedStar_of_attachedPaths hT v ch hc_attach
  have hsec_eq : hT.sector r v = insert v (⋃ c ∈ (ch : Set V), T.bridgeReachSet c v) := by
    rw [hT.sector_eq_insert_biUnion_children r v]
    congr 1
    ext z
    simp only [Set.mem_iUnion, Finset.mem_coe, hT.mem_childrenFinset_iff, ch]
    constructor
    · rintro ⟨c, hc, hzc⟩
      exact ⟨c, hc, (sector_eq_bridgeReachSet_of_isChild hT hc).symm ▸ hzc⟩
    · rintro ⟨c, hc, hzc⟩
      exact ⟨c, hc, (sector_eq_bridgeReachSet_of_isChild hT hc).symm ▸ hzc⟩
  let e_tr : T.induce (hT.sector r v) ≃g
      T.induce (insert v (⋃ c ∈ (ch : Set V), T.bridgeReachSet c v)) :=
    { toFun := fun z ↦ ⟨z.1, hsec_eq ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, hsec_eq.symm ▸ z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨ch.card, hch_card, e_tr.trans e, ?_⟩
  exact he0

lemma structural_diam_sector_star {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {d s : ℕ} (hd : 2 ≤ d) (hs : T.diam = s)
    (hs_ge : 2 * d + 1 ≤ s) (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = s) :
    ∃ t : ℕ, 2 ≤ t ∧
      ∃ e : T.induce (hT.sector y (p.getVert d)) ≃g uniformSubdividedStar t d,
        e ⟨p.getVert d, hT.self_mem_sector y (p.getVert d)⟩ = none := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hy_leaf := degree_diam_endpoint_eq_one hT hs (by omega) p hp hps
  have hdeg_d := diam_path_degree_d_ge_three hT hd hs hs_ge hno_pd1 hno_dbl p hp hps
  let v := p.getVert d
  have huniq : ∀ u ∈ hT.sector y v, u ≠ v → T.degree u ≤ 2 := fun u hu huv ↦ by
    by_contra hgt2
    rw [hT.sector_eq_insert_biUnion_children y v] at hu
    rcases hu with rfl | hmem
    · exact huv rfl
    · obtain ⟨c, hc, huc⟩ := Set.mem_iUnion₂.mp hmem
      have hcv : T.Adj v c := hc.adj
      rw [sector_eq_bridgeReachSet_of_isChild hT hc] at huc
      have hdist_le : ∀ z ∈ T.bridgeReachSet c v, T.dist v z ≤ d := fun z hz ↦ by
        rw [← sector_eq_bridgeReachSet_of_isChild hT hc] at hz
        have hz_v : z ∈ hT.sector y v := hT.isAncestor_trans hc.isAncestor hz
        have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hz_v
        obtain ⟨_, hdvy⟩ := walk_getVert_dist_split hT.connected p hp (k := d) (by omega)
        change T.dist v y = p.length - d at hdvy
        have hdyv : T.dist y v = s - d := by rw [SimpleGraph.dist_comm, hdvy, hps]
        have hdyz : T.dist y z ≤ s := hs ▸ T.dist_le_diam hne_top
        omega
      obtain ⟨z_star, a', b', ha1, ha', hb1, hb', hdbl⟩ :=
        exists_isDoublePathSupportVertex_of_branch_dist_le hT hcv hd hdist_le
          ⟨u, huc, by omega⟩
      exact hno_dbl z_star a' b' ha1 ha' hb1 (by omega) hdbl
  exact structural_sector_uniformSubdividedStar hT hd hno_pd1 hno_dbl hy_leaf hdeg_d huniq

/-- **Lemma 3.4 (`lemma:structural`)**:
Let $d \ge 2$ and let $T$ be a finite tree of diameter $s = \mathrm{diam}(T) \ge 2d + 1$. Suppose
$P = v_1 \dots v_{s+1}$ is a diametrical walk `p : T.Walk x y` of length `s` (`T.dist x y = s`)
and $T$ is rooted at $y = v_{s+1}$. If $T$ contains neither a $P_{d+1}$-support vertex nor a
$(P_i, P_j)$-support vertex with $1 \le i \le d - 1$ and $1 \le j \le d$, then:
- `(i)` `T.degree (p.getVert k) = 2` for `1 ≤ k ≤ d - 1` or `s - d + 1 ≤ k ≤ s - 1`;
- `(ii)` `3 ≤ T.degree (p.getVert d)` and `3 ≤ T.degree (p.getVert (s - d))`;
- `(iii)` every `v` that is the unique vertex of degree `≥ 3` in `hT.sector y v` induces a copy of
  `uniformSubdividedStar t d` (`t ≥ 2`);
- `(iv)` `T.induce (hT.sector y (p.getVert d))` is isomorphic to `uniformSubdividedStar t d`
  (`t ≥ 2`);
- `(v)` if `s = 2d + 1`, then `T` is isomorphic to `subdividedDoubleStar t₁ t₂ d` with
  `t₁ ≥ 2` and `t₂ ≥ 2`. -/
theorem structural_tree_lemma {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {d s : ℕ} (hd : 2 ≤ d) (hs : T.diam = s) (hs_ge : 2 * d + 1 ≤ s)
    {x y : V} (p : T.Walk x y) (hp : p.length = T.dist x y) (hps : p.length = s)
    (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z) :
    (∀ k, (1 ≤ k ∧ k ≤ d - 1) ∨ (s - d + 1 ≤ k ∧ k ≤ s - 1) → T.degree (p.getVert k) = 2) ∧
      (3 ≤ T.degree (p.getVert d) ∧ 3 ≤ T.degree (p.getVert (s - d))) ∧
      (∀ v : V, 3 ≤ T.degree v → (∀ u ∈ hT.sector y v, u ≠ v → T.degree u ≤ 2) →
        ∃ t : ℕ, 2 ≤ t ∧ Nonempty (T.induce (hT.sector y v) ≃g uniformSubdividedStar t d)) ∧
      (∃ t : ℕ, 2 ≤ t ∧
        Nonempty (T.induce (hT.sector y (p.getVert d)) ≃g uniformSubdividedStar t d)) ∧
      (s = 2 * d + 1 → ∃ t₁ t₂ : ℕ, 2 ≤ t₁ ∧ 2 ≤ t₂ ∧
        Nonempty (T ≃g subdividedDoubleStar t₁ t₂ d)) := by
  have hp_rev : p.reverse.length = T.dist y x := by
    rw [Walk.length_reverse, SimpleGraph.dist_comm, hp]
  have hps_rev : p.reverse.length = s := by rw [Walk.length_reverse, hps]
  have hy_leaf := degree_diam_endpoint_eq_one hT hs (by omega) p hp hps
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases hk with ⟨hk1, hkd⟩ | ⟨hk1, hk2⟩
    · exact diam_path_degree_eq_two_of_lt hT hd hs hs_ge hno_dbl p hp hps hk1 hkd
    · have hk' : p.reverse.getVert (s - k) = p.getVert k := by
        rw [Walk.getVert_reverse, hps, show s - (s - k) = k by omega]
      rw [← hk']
      exact diam_path_degree_eq_two_of_lt hT hd hs hs_ge hno_dbl p.reverse hp_rev hps_rev
        (by omega) (by omega)
  · refine ⟨diam_path_degree_d_ge_three hT hd hs hs_ge hno_pd1 hno_dbl p hp hps, ?_⟩
    have hk' : p.reverse.getVert d = p.getVert (s - d) := by
      rw [Walk.getVert_reverse, hps]
    rw [← hk']
    exact diam_path_degree_d_ge_three hT hd hs hs_ge hno_pd1 hno_dbl p.reverse hp_rev hps_rev
  · intro v hv huniq
    obtain ⟨t, ht, ⟨e, _⟩⟩ :=
      structural_sector_uniformSubdividedStar hT hd hno_pd1 hno_dbl hy_leaf hv huniq
    exact ⟨t, ht, ⟨e⟩⟩
  · obtain ⟨t, ht, ⟨e, _⟩⟩ :=
      structural_diam_sector_star hT hd hs hs_ge hno_pd1 hno_dbl p hp hps
    exact ⟨t, ht, ⟨e⟩⟩
  · intro hs2d1
    let u₁ := p.getVert d
    let u₂ := p.getVert (d + 1)
    have hu : T.Adj u₁ u₂ := p.adj_getVert_succ (by omega)
    have hch₁ : hT.IsChild y u₂ u₁ := diam_path_isChild_succ hT p hp hps (k := d) (by omega)
    have hsec₁ : hT.sector y u₁ = T.bridgeReachSet u₁ u₂ :=
      sector_eq_bridgeReachSet_of_isChild hT hch₁
    obtain ⟨t₁, ht₁, ⟨e₁, he₁⟩⟩ :=
      structural_diam_sector_star hT hd hs hs_ge hno_pd1 hno_dbl p hp hps
    let tr₁ : T.induce (T.bridgeReachSet u₁ u₂) ≃g T.induce (hT.sector y (p.getVert d)) :=
      { toFun := fun z ↦ ⟨z.1, hsec₁.symm ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, hsec₁ ▸ z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let e₁' := tr₁.trans e₁
    have he₁' : e₁' ⟨u₁, T.self_mem_bridgeReachSet u₁ u₂⟩ = none := by
      change e₁ ⟨u₁, _⟩ = none
      exact he₁
    have hrev_d : p.reverse.getVert d = u₂ := by
      rw [Walk.getVert_reverse, hps, hs2d1, show 2 * d + 1 - d = d + 1 by omega]
    have hrev_d1 : p.reverse.getVert (d + 1) = u₁ := by
      rw [Walk.getVert_reverse, hps, hs2d1, show 2 * d + 1 - (d + 1) = d by omega]
    have hch₂ : hT.IsChild x u₁ u₂ := by
      have h0 := diam_path_isChild_succ hT p.reverse hp_rev hps_rev (k := d) (by omega)
      simpa [hrev_d, hrev_d1] using h0
    have hsec₂ : hT.sector x (p.reverse.getVert d) = T.bridgeReachSet u₂ u₁ := by
      rw [hrev_d]
      exact sector_eq_bridgeReachSet_of_isChild hT hch₂
    obtain ⟨t₂, ht₂, ⟨e₂, he₂⟩⟩ :=
      structural_diam_sector_star hT hd hs hs_ge hno_pd1 hno_dbl p.reverse hp_rev hps_rev
    let tr₂ : T.induce (T.bridgeReachSet u₂ u₁) ≃g T.induce (hT.sector x (p.reverse.getVert d)) :=
      { toFun := fun z ↦ ⟨z.1, hsec₂.symm ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, hsec₂ ▸ z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let e₂' := tr₂.trans e₂
    have he₂' : e₂' ⟨u₂, T.self_mem_bridgeReachSet u₂ u₁⟩ = none := by
      change e₂ ⟨u₂, hsec₂.symm ▸ T.self_mem_bridgeReachSet u₂ u₁⟩ = none
      have hsub : (⟨u₂, hsec₂.symm ▸ T.self_mem_bridgeReachSet u₂ u₁⟩ :
          hT.sector x (p.reverse.getVert d)) =
          ⟨p.reverse.getVert d, hT.self_mem_sector x (p.reverse.getVert d)⟩ :=
        Subtype.ext hrev_d.symm
      rw [hsub, he₂]
    exact ⟨t₁, t₂, ht₁, ht₂,
      iso_subdividedDoubleStar_of_bridge hT hu e₁' he₁' e₂' he₂'⟩

end StructuralMain

end Papers.arxiv_2508_12804
