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

public import Papers.arxiv_2508_12804.StructuralTrees

/-!
# Metric Helpers and Double-Path Support Claim (`claim:path-support-vertex`)

Tree induced-metric helpers, small-diameter $d$-distance independent domination bound, and Claim
`claim:path-support-vertex` from Section 3 of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar,
and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `dist_induce_eq_of_isTree`, `edist_induce_eq_of_isTree`: induced subtrees of trees are isometric.
- `indepDistDomNum_eq_one_of_diam_le_two_mul`: trees of diameter at most `2 * d` have
  $\gamma_d^1(T) = 1$.
- `indepDistDomNum_le_delete_attachedPath_of_le`, `not_isDoublePathSupportVertex_of_extremal`:
  Claim `claim:path-support-vertex` — an extremal tree of order $n \ge 2(d + 1)$ ($d \ge 2$)
  satisfying $(d + 1)\gamma_d^1(T) = n$ has no $(P_i, P_j)$-support vertex ($1 \le i \le d - 1$,
  $1 \le j \le d$).
- `indepDistDomNum_le_delete_attachedPath_succ_add_one`: deleting an attached $P_{d+1}$ drops
  $\gamma_d^1$ by at most `1`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Induced Subtree Metric, `pathGraph`, and `pathCorona` Helpers -/

section SubtreeMetricHelpers

lemma dist_induce_eq_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hS : (T.induce S).IsTree) (a b : S) :
    (T.induce S).dist a b = T.dist a.1 b.1 := by
  classical
  have hle : T.dist a.1 b.1 ≤ (T.induce S).dist a b := by
    obtain ⟨q, hq⟩ := hS.connected.exists_walk_length_eq_dist a b
    have hlen : (q.map (Embedding.induce (G := T) S).toHom).length = (T.induce S).dist a b := by
      rw [Walk.length_map, hq]
    exact hlen ▸ T.dist_le (q.map (Embedding.induce (G := T) S).toHom)
  have hge : (T.induce S).dist a b ≤ T.dist a.1 b.1 := by
    obtain ⟨q, hq⟩ := hS.connected.exists_walk_length_eq_dist a b
    set qp := q.bypass
    have hqp : qp.IsPath := q.bypass_isPath
    have hqp_len : qp.length = (T.induce S).dist a b := by
      have h1 : qp.length ≤ q.length := q.length_bypass_le_length
      have h2 := (T.induce S).dist_le qp
      omega
    let f : T.induce S →g T := (Embedding.induce (G := T) S).toHom
    let qT : T.Walk a.1 b.1 := qp.map f
    have hnd : qT.support.Nodup := by
      change (qp.map f).support.Nodup
      rw [Walk.support_map]
      exact hqp.support_nodup.map Subtype.val_injective
    have hqT_path : qT.IsPath := ⟨⟨Walk.edges_nodup_of_support_nodup hnd⟩, hnd⟩
    have hu : qT = hT.uniquePath a.1 b.1 := hT.uniquePath_eq_of_isPath hqT_path
    obtain ⟨pT, hpT⟩ := hT.connected.exists_walk_length_eq_dist a.1 b.1
    let pTp := pT.bypass
    have hu2 : pTp = hT.uniquePath a.1 b.1 := hT.uniquePath_eq_of_isPath pT.bypass_isPath
    have hlen1 : qT.length = (T.induce S).dist a b := by
      change (qp.map f).length = (T.induce S).dist a b
      rw [Walk.length_map, hqp_len]
    have hlen2 : pTp.length ≤ pT.length := pT.length_bypass_le_length
    rw [← hlen1, hu, ← hu2]
    exact hlen2.trans hpT.le
  exact le_antisymm hge hle

lemma edist_induce_eq_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    (hS : (T.induce S).IsTree) (a b : S) :
    (T.induce S).edist a b = T.edist a.1 b.1 := by
  rw [← (hS.connected a b).coe_dist_eq_edist, ← (hT.connected a.1 b.1).coe_dist_eq_edist,
    dist_induce_eq_of_isTree hT hS a b]

private lemma natAbs_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons _ _ _ hadj _ ih => have hstep := pathGraph_adj.mp hadj; rw [Walk.length_cons]; omega

private lemma exists_walk_length_eq_sub_pathGraph {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val → ∃ w : (pathGraph n).Walk u v, w.length = d
  | 0, u, v, huv => by obtain rfl : u = v := Fin.ext (by omega); exact ⟨.nil, rfl⟩
  | d + 1, u, v, huv => by
      let u' : Fin n := ⟨u.val + 1, by omega⟩
      have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (.inl rfl)
      obtain ⟨w', hw'⟩ := exists_walk_length_eq_sub_pathGraph d u' v (by dsimp [u']; omega)
      exact ⟨.cons hadj w', by simp [hw']⟩

lemma pathGraph_dist {n : ℕ} (u v : Fin n) :
    (pathGraph n).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
  have hex : ∃ w : (pathGraph n).Walk u v,
      w.length = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := by
    rcases le_total u.val v.val with huv | hvu
    · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (v.val - u.val) u v (by omega)
      exact ⟨w, hw.trans (by omega)⟩
    · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (u.val - v.val) v u (by omega)
      exact ⟨w.reverse, by rw [Walk.length_reverse, hw]; omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hex
    exact (dist_le w).trans_eq hw
  · have hconn : (pathGraph n).Connected :=
      (isTree_pathGraph.mpr (by rcases u with ⟨_, hu⟩; omega)).connected
    obtain ⟨w, hw⟩ := (hconn u v).exists_walk_length_eq_dist
    exact (natAbs_le_walk_length_pathGraph w).trans_eq hw

lemma isAttachedPath_dist_le_and_pair {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v u : V} {k : ℕ} (hp : IsAttachedPath T v u k)
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k)
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0) :
    (∀ z (hz : z ∈ T.bridgeReachSet u v),
      T.dist v z = (e ⟨z, hz⟩).val + 1 ∧ T.dist v z ≤ k ∧
      T.dist z (e.symm ⟨k - 1, by
        have := (e ⟨u, T.self_mem_bridgeReachSet u v⟩).isLt; omega⟩).1 ≤ k - 1) ∧
      ∀ a b : T.bridgeReachSet u v, T.dist a.1 b.1 ≤ k - 1 := by
  obtain ⟨_, hvu, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp
  have hS : (T.induce (T.bridgeReachSet u v)).IsTree := hT.isTree_induce_bridgeReachSet u v
  refine ⟨fun z hz ↦ ?_, fun a b ↦ ?_⟩
  · have hd := dist_of_isAttachedPath hT hvu e he0 hz
    have hzl : (e ⟨z, hz⟩).val < k := (e ⟨z, hz⟩).isLt
    let tip : T.bridgeReachSet u v := e.symm ⟨k - 1, by omega⟩
    have hdist_tip : T.dist z tip.1 = k - 1 - (e ⟨z, hz⟩).val := by
      rw [← dist_induce_eq_of_isTree hT hS ⟨z, hz⟩ tip, ← e.dist_eq, pathGraph_dist]
      simp only [tip, RelIso.apply_symm_apply]
      omega
    have htip_le : T.dist z tip.1 ≤ k - 1 := by rw [hdist_tip]; omega
    exact ⟨hd, by omega, htip_le⟩
  · rw [← dist_induce_eq_of_isTree hT hS a b, ← e.dist_eq, pathGraph_dist]
    have ha := (e a).isLt
    have hb := (e b).isLt
    omega

lemma card_bridgeReachSet_compl_eq {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) :
    Nat.card (T.bridgeReachSet v u) + (T.bridgeReachSet u v).ncard = Fintype.card V := by
  have hc := hT.ncard_bridgeReachSet_add_swap huv
  rw [Nat.card_coe_set_eq, add_comm]
  exact hc

lemma pathGraph_of_dist_ge_card_sub_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hcard : Fintype.card V = d + 1) {v₀ z₀ : V}
    (hdist : d ≤ T.dist v₀ z₀) :
    ∃ e : T ≃g pathGraph (d + 1), e v₀ = ⟨0, Nat.succ_pos d⟩ := by
  classical
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v₀ z₀
  set q := p.bypass
  have hqp : q.IsPath := p.bypass_isPath
  have hq_len : q.length = T.dist v₀ z₀ := by
    have h1 : q.length ≤ p.length := p.length_bypass_le_length
    have h2 := T.dist_le q
    omega
  have hnd : q.support.Nodup := hqp.support_nodup
  have hlen_card : q.support.length ≤ Fintype.card V := hnd.length_le_card
  have hsup_len : q.support.length = q.length + 1 := Walk.length_support _
  have hd_eq : T.dist v₀ z₀ = d := by omega
  have hplen : q.length = d := hq_len.trans hd_eq
  let f : Fin (d + 1) → V := fun i ↦ q.getVert i.val
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext <|
    hqp.getVert_injOn (by simp; omega) (by simp; omega) hij
  let eqv := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)
  refine ⟨{ toEquiv := eqv.symm, map_rel_iff' := fun {a b} ↦ ?_ },
    eqv.symm_apply_eq.mpr (by simp [eqv, f])⟩
  suffices h : ∀ i j : Fin (d + 1), (pathGraph (d + 1)).Adj i j ↔ T.Adj (f i) (f j) by
    have hab := h (eqv.symm a) (eqv.symm b)
    change (pathGraph (d + 1)).Adj (eqv.symm a) (eqv.symm b) ↔ T.Adj a b
    have ha : f (eqv.symm a) = a := eqv.apply_symm_apply a
    have hb : f (eqv.symm b) = b := eqv.apply_symm_apply b
    rwa [ha, hb] at hab
  intro i j
  rw [pathGraph_adj]
  constructor
  · rintro (hij | hij)
    · simpa [f, hij] using q.adj_getVert_succ (i := i.val) (by omega)
    · simpa [f, hij] using (q.adj_getVert_succ (i := j.val) (by omega)).symm
  · intro hadj
    obtain ⟨hdi, _⟩ := walk_getVert_dist_split hT.connected q hq_len (k := i.val) (by omega)
    obtain ⟨hdj, _⟩ := walk_getVert_dist_split hT.connected q hq_len (k := j.val) (by omega)
    have htri1 : T.dist v₀ (f j) ≤ T.dist v₀ (f i) + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj] using
        hT.connected.dist_triangle (u := v₀) (v := f i) (w := f j)
    have htri2 : T.dist v₀ (f i) ≤ T.dist v₀ (f j) + 1 := by
      simpa [dist_eq_one_iff_adj.mpr hadj.symm] using
        hT.connected.dist_triangle (u := v₀) (v := f j) (w := f i)
    have hne : i.val ≠ j.val := fun heq ↦ hadj.ne (by simp [f, Fin.ext heq])
    change T.dist v₀ (f i) = i.val at hdi
    change T.dist v₀ (f j) = j.val at hdj
    omega

lemma pathCorona_edist_inr_inr {V : Type*} (H : SimpleGraph V) {d : ℕ} (z : V) (a b : Fin d) :
    (pathCorona H d).edist (.inr (z, a)) (.inr (z, b)) ≤ (d - 1 : ℕ) := by
  let f : pathGraph d →g pathCorona H d :=
    { toFun := fun i ↦ .inr (z, i)
      map_rel' := fun h ↦ pathCorona_adj_inr_inr.mpr ⟨rfl, h⟩ }
  have h1 : (pathCorona H d).edist (.inr (z, a)) (.inr (z, b)) ≤ (pathGraph d).edist a b :=
    f.edist_le a b
  have hconn : (pathGraph d).Connected :=
    (isTree_pathGraph.mpr (by rcases a with ⟨_, ha⟩; omega)).connected
  have h2 : (pathGraph d).dist a b ≤ d - 1 := by
    rw [pathGraph_dist]
    have ha := a.isLt; have hb := b.isLt; omega
  rw [← (hconn a b).coe_dist_eq_edist] at h1
  exact h1.trans (Nat.cast_le.mpr h2)

lemma pathCorona_edist_inl_inr {V : Type*} (H : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d)
    (z : V) (b : Fin d) :
    (pathCorona H d).edist (.inl z) (.inr (z, b)) ≤ d := by
  let z₀ : Fin d := ⟨0, by omega⟩
  have hstep : (pathCorona H d).edist (.inl z) (.inr (z, z₀)) ≤ 1 :=
    (edist_eq_one_iff_adj.mpr (pathCorona_adj_inl_inr.mpr ⟨rfl, rfl⟩)).le
  have hbranch := pathCorona_edist_inr_inr H z z₀ b
  calc (pathCorona H d).edist (.inl z) (.inr (z, b))
      ≤ (pathCorona H d).edist (.inl z) (.inr (z, z₀)) +
          (pathCorona H d).edist (.inr (z, z₀)) (.inr (z, b)) := (pathCorona H d).edist_triangle
    _ ≤ (1 : ℕ∞) + ((d - 1 : ℕ) : ℕ∞) := add_le_add hstep hbranch
    _ = (d : ℕ∞) := by norm_cast; omega

/-- Every finite tree `T` of diameter at most `2 * d` has $\gamma_d^1(T) = 1$. -/
theorem indepDistDomNum_eq_one_of_diam_le_two_mul {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) (hdiam : T.diam ≤ 2 * d) :
    T.indepDistDomNum d = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := hT.connected.nonempty
  have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
  let s := T.diam
  let k := s / 2
  have hk_le_s : k ≤ s := Nat.div_le_self s 2
  have hk_le_d : k ≤ d := by omega
  have hsk_le_d : s - k ≤ d := by omega
  set q := hT.uniquePath x y
  have hqp : q.IsPath := hT.uniquePath_isPath x y
  have hq_len : q.length = T.dist x y := by
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
    have h1 : p.bypass.length ≤ p.length := p.length_bypass_le_length
    have h2 : T.dist x y ≤ p.bypass.length := T.dist_le p.bypass
    have hu : hT.uniquePath x y = p.bypass := (hT.uniquePath_eq_of_isPath p.bypass_isPath).symm
    change (hT.uniquePath x y).length = T.dist x y
    rw [hu]
    omega
  have hq_len_s : q.length = s := hq_len.trans hxy
  let c := q.getVert k
  have hc_mem : c ∈ q.support := q.getVert_mem_support k
  have hdom_c : ∀ z : V, T.dist c z ≤ d := fun z ↦ by
    have hmem_or : c ∈ (hT.uniquePath x z).support ∨ c ∈ (hT.uniquePath y z).support := by
      by_contra hnor
      push Not at hnor
      let w := (hT.uniquePath x z).append (hT.uniquePath y z).reverse
      have hc_w : c ∉ w.support := by
        intro hc
        rw [Walk.support_append_eq_support_dropLast_append] at hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hnor.1 (List.dropLast_subset _ h1)
        · rw [Walk.support_reverse, List.mem_reverse] at h2
          exact hnor.2 h2
      have hu : hT.uniquePath x y = w.bypass := (hT.uniquePath_eq_of_isPath w.bypass_isPath).symm
      exact hc_w (w.support_bypass_subset_support (hu ▸ hc_mem))
    obtain ⟨hxc, hcy⟩ := walk_getVert_dist_split hT.connected q hq_len (k := k) (by omega)
    change T.dist x c = k at hxc
    change T.dist c y = q.length - k at hcy
    rcases hmem_or with hcx | hcy_mem
    · have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp ((hT.isAncestor_def x c z).mpr hcx)
      have hxz : T.dist x z ≤ s := T.dist_le_diam hne_top
      omega
    · have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp ((hT.isAncestor_def y c z).mpr hcy_mem)
      have hyz : T.dist y z ≤ s := T.dist_le_diam hne_top
      rw [SimpleGraph.dist_comm (u := y) (v := c)] at hadd
      omega
  refine le_antisymm ?_ ?_
  · let S : Finset V := {c}
    have hind : T.IsIndepSet (S : Set V) := fun a ha b hb hne _ ↦ hne (by simp_all [S])
    have hdom : T.IsDistDominatingSet d (S : Set V) := fun z ↦
      ⟨c, by simp [S], by
        rw [← (hT.connected z c).coe_dist_eq_edist, SimpleGraph.dist_comm]
        exact Nat.cast_le.mpr (hdom_c z)⟩
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
      (Finset.card_singleton c)
  · exact (T.one_le_distDomNum_of_nonempty d).trans (T.distDomNum_le_indepDistDomNum_of_pos hd)

end SubtreeMetricHelpers

/-! ### 2. Claim A (`claim:path-support-vertex`) and $P_{d+1}$-Deletion Bound -/

section ClaimPathSupport

/-- Deleting the shorter pendant path $P_i$ from a $(P_i, P_j)$-support vertex ($1 \le i \le j$,
$i \le d - 1$, $j \le d$) yields a subtree $T'$ with $\gamma_d^1(T) \le \gamma_d^1(T')$. -/
lemma indepDistDomNum_le_delete_attachedPath_of_le {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {d i j : ℕ} (hd : 2 ≤ d)
    (_hi1 : 1 ≤ i) (hid : i ≤ d - 1) (_hj1 : 1 ≤ j) (hjd : j ≤ d) (hij : i ≤ j)
    {v u₁ u₂ : V} (hne : u₁ ≠ u₂)
    (hp₁ : IsAttachedPath T v u₁ i) (hp₂ : IsAttachedPath T v u₂ j) :
    T.indepDistDomNum d ≤ (T.induce (T.bridgeReachSet v u₁)).indepDistDomNum d := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S' := T.bridgeReachSet v u₁
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u₁
  obtain ⟨_, hvu₁, ⟨e₁, he₁0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hp₁
  obtain ⟨_, hvu₂, ⟨e₂, he₂0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hp₂
  have hd₁ := isAttachedPath_dist_le_and_pair hT hp₁ e₁ he₁0
  have hd₂ := isAttachedPath_dist_le_and_pair hT hp₂ e₂ he₂0
  have hdisj := disjoint_bridgeReachSet_of_ne hT hvu₁ hvu₂ hne
  have hP2_sub : T.bridgeReachSet u₂ v ⊆ S' := fun z hz ↦
    (mem_bridgeReachSet_compl_iff hT hvu₁.symm z).mpr (Set.disjoint_right.mp hdisj hz)
  obtain ⟨D', hD', hcard'⟩ := T'.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos
    (by omega : 0 < d)
  rw [← hcard']
  by_cases hvD : (⟨v, T.self_mem_bridgeReachSet v u₁⟩ : S') ∈ D'
  · let D : Finset V := D'.image Subtype.val
    have hind : T.IsIndepSet (D : Set V) := by
      rintro a ha b hb hne_ab hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, D] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
      exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
    have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
      by_cases hz : z ∈ S'
      · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hz⟩
        refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
        rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hz⟩ w]
      · have hz1 : z ∈ T.bridgeReachSet u₁ v := (mem_bridgeReachSet_compl_iff hT hvu₁ z).mpr hz
        refine ⟨v, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvD), ?_⟩
        rw [← (hT.connected z v).coe_dist_eq_edist, SimpleGraph.dist_comm]
        exact Nat.cast_le.mpr ((hd₁.1 z hz1).2.1.trans (by omega))
    exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans Finset.card_image_le
  · by_cases hP2_hit : ∃ x ∈ D', x.1 ∈ T.bridgeReachSet u₂ v
    · let D₀ : Finset S' := D'.filter fun x ↦ x.1 ∉ T.bridgeReachSet u₂ v
      let D : Finset V := insert u₂ (D₀.image Subtype.val)
      have hcard_D : D.card ≤ D'.card := by
        obtain ⟨x₀, hx₀D, hx₀P⟩ := hP2_hit
        have hss : D₀ ⊂ D' := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
          fun heq ↦ by have h : x₀ ∈ D₀ := by rw [heq]; exact hx₀D
                       exact (Finset.mem_filter.mp h).2 hx₀P⟩
        calc D.card ≤ (D₀.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ D₀.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ D'.card := Finset.card_lt_card hss
      have hind : T.IsIndepSet (D : Set V) := by
        rintro a ha b hb hne_ab hadj
        simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Set.mem_insert_iff,
          Set.mem_image, Set.mem_ofPred_eq, D, D₀] at ha hb
        have hcut := (hT.isBridge_of_adj hvu₂.symm).isBridgeCut_bridgeReachSet hvu₂.symm
        rcases ha with ha_eq | ⟨a', ⟨ha', ha'_no⟩, ha_eq⟩ <;>
          rcases hb with hb_eq | ⟨b', ⟨hb', hb'_no⟩, hb_eq⟩
        · exact hne_ab (ha_eq.trans hb_eq.symm)
        · rw [ha_eq, ← hb_eq] at hadj
          by_cases hbv : b'.1 = v
          · exact hvD ((Subtype.ext hbv : b' = ⟨v, T.self_mem_bridgeReachSet v u₁⟩) ▸ hb')
          · exact hbv (hcut.2.2.2 hadj (T.self_mem_bridgeReachSet u₂ v) hb'_no).2
        · rw [← ha_eq, hb_eq] at hadj
          by_cases hav : a'.1 = v
          · exact hvD ((Subtype.ext hav : a' = ⟨v, T.self_mem_bridgeReachSet v u₁⟩) ▸ ha')
          · exact hav (hcut.2.2.2 hadj.symm (T.self_mem_bridgeReachSet u₂ v) ha'_no).2
        · rw [← ha_eq, ← hb_eq] at hadj hne_ab
          exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
      have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
        by_cases hz1 : z ∈ T.bridgeReachSet u₁ v
        · refine ⟨u₂, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
          rw [← (hT.connected z u₂).coe_dist_eq_edist]
          have hdist := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hvu₁ hvu₂ hne hz1
            (T.self_mem_bridgeReachSet u₂ v)
          rw [SimpleGraph.dist_self, add_zero] at hdist
          have hbr_zv := hT.connected.dist_eq_add_one_add_of_isBridge
            (hT.isBridge_of_adj hvu₁.symm) hz1 (T.self_mem_bridgeReachSet v u₁)
          rw [SimpleGraph.dist_self, add_zero, SimpleGraph.dist_comm (u := z) (v := v)] at hbr_zv
          have hz_le := (hd₁.1 z hz1).2.1
          exact Nat.cast_le.mpr (by omega)
        · by_cases hz2 : z ∈ T.bridgeReachSet u₂ v
          · refine ⟨u₂, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rw [← (hT.connected z u₂).coe_dist_eq_edist]
            exact Nat.cast_le.mpr ((hd₂.2 ⟨z, hz2⟩ ⟨u₂, T.self_mem_bridgeReachSet u₂ v⟩).trans
              (by omega))
          · have hzS : z ∈ S' := (mem_bridgeReachSet_compl_iff hT hvu₁.symm z).mpr hz1
            obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hzS⟩
            by_cases hw2 : w.1 ∈ T.bridgeReachSet u₂ v
            · refine ⟨u₂, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
              have hzw : T.dist z w.1 ≤ d := by
                rw [← dist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w,
                  ← (hT'.connected ⟨z, hzS⟩ w).coe_dist_eq_edist] at *
                exact Nat.cast_le.mp hdw
              have hz_v := (mem_bridgeReachSet_compl_iff hT hvu₂.symm z).mpr hz2
              have hdw2 := hT.connected.dist_eq_add_one_add_of_isBridge
                (hT.isBridge_of_adj hvu₂) hz_v hw2
              have htri := hT.connected.dist_triangle (u := z) (v := v) (w := u₂)
              rw [dist_eq_one_iff_adj.mpr hvu₂] at htri
              rw [← (hT.connected z u₂).coe_dist_eq_edist]
              exact Nat.cast_le.mpr (by omega)
            · refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hwD, hw2⟩))), ?_⟩
              rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ w]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hcard_D
    · let D : Finset V := D'.image Subtype.val
      have hind : T.IsIndepSet (D : Set V) := by
        rintro a ha b hb hne_ab hadj
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, D] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
        exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
      let tip₂ : S' := ⟨(e₂.symm ⟨j - 1, by omega⟩).1, hP2_sub (e₂.symm ⟨j - 1, by omega⟩).2⟩
      obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet tip₂
      have hw_no : w.1 ∉ T.bridgeReachSet u₂ v := fun h ↦ hP2_hit ⟨w, hwD, h⟩
      have hw_v : w.1 ∈ T.bridgeReachSet v u₂ :=
        (mem_bridgeReachSet_compl_iff hT hvu₂.symm w.1).mpr hw_no
      have htip_dist : T.dist w.1 tip₂.1 ≤ d := by
        rw [← (hT'.connected tip₂ w).coe_dist_eq_edist, SimpleGraph.dist_comm] at hdw
        rw [← dist_induce_eq_of_isTree hT hT' w tip₂]
        exact Nat.cast_le.mp hdw
      have hbr_w := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu₂)
        hw_v (e₂.symm ⟨j - 1, by omega⟩).2
      have hdtip_u2 : T.dist u₂ tip₂.1 = j - 1 := by
        rw [← dist_induce_eq_of_isTree hT (hT.isTree_induce_bridgeReachSet u₂ v)
          ⟨u₂, T.self_mem_bridgeReachSet u₂ v⟩ (e₂.symm ⟨j - 1, by omega⟩),
          ← e₂.dist_eq, pathGraph_dist, he₂0]
        simp only [RelIso.apply_symm_apply]; omega
      dsimp only [tip₂] at htip_dist hdtip_u2
      have hdwv : T.dist w.1 v + j ≤ d := by omega
      have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
        by_cases hz1 : z ∈ T.bridgeReachSet u₁ v
        · refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hwD), ?_⟩
          have hbr_z := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu₁.symm)
            hz1 w.2
          have hz_le := (hd₁.1 z hz1).2.1
          have hbr_zv := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hvu₁.symm)
            hz1 (T.self_mem_bridgeReachSet v u₁)
          rw [SimpleGraph.dist_self, add_zero] at hbr_zv
          rw [SimpleGraph.dist_comm (u := z) (v := v)] at hbr_zv
          rw [SimpleGraph.dist_comm (u := w.1) (v := v)] at hdwv
          rw [← (hT.connected z w.1).coe_dist_eq_edist]
          exact Nat.cast_le.mpr (by omega)
        · have hzS : z ∈ S' := (mem_bridgeReachSet_compl_iff hT hvu₁.symm z).mpr hz1
          obtain ⟨u, huD, hdu⟩ := hD'.isDistDominatingSet ⟨z, hzS⟩
          refine ⟨u.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huD), ?_⟩
          rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hzS⟩ u]
      exact (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans Finset.card_image_le

theorem indepDistDomNum_lt_of_isDoublePathSupportVertex {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d i j : ℕ} (hd : 2 ≤ d)
    (hi1 : 1 ≤ i) (hid : i ≤ d - 1) (hj1 : 1 ≤ j) (hjd : j ≤ d)
    (hn : d + 1 + min i j ≤ Fintype.card V)
    {v : V} (hdbl : IsDoublePathSupportVertex T i j v) :
    (d + 1) * T.indepDistDomNum d < Fintype.card V := by
  classical
  obtain ⟨u₁, u₂, hne, hp₁, hp₂⟩ := (isDoublePathSupportVertex_iff _ _ _ _).mp hdbl
  by_cases hij : i ≤ j
  · have hle := indepDistDomNum_le_delete_attachedPath_of_le hT hd hi1 hid hj1 hjd hij hne hp₁ hp₂
    obtain ⟨_, hvu₁, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp₁
    have hc1 := card_bridgeReachSet_of_isAttachedPath hp₁
    have hsum := card_bridgeReachSet_compl_eq hT hvu₁.symm
    have hT' := hT.isTree_induce_bridgeReachSet v u₁
    have : Fintype (T.bridgeReachSet v u₁) := Fintype.ofFinite _
    have hcard_eq : Nat.card (T.bridgeReachSet v u₁) = Fintype.card (T.bridgeReachSet v u₁) :=
      Nat.card_eq_fintype_card
    have hnc : (T.bridgeReachSet u₁ v).ncard = i := by
      rw [← Nat.card_coe_set_eq]; exact hc1
    have hbip := indepDistDomNum_le_of_connected_isBipartite (by omega : 1 ≤ d)
      hT'.connected hT'.isBipartite (by omega)
    nlinarith
  · have hle := indepDistDomNum_le_delete_attachedPath_of_le hT hd hj1 (by omega) hi1 (by omega)
      (by omega) hne.symm hp₂ hp₁
    obtain ⟨_, hvu₂, _⟩ := (isAttachedPath_iff _ _ _ _).mp hp₂
    have hc2 := card_bridgeReachSet_of_isAttachedPath hp₂
    have hsum := card_bridgeReachSet_compl_eq hT hvu₂.symm
    have hT' := hT.isTree_induce_bridgeReachSet v u₂
    have : Fintype (T.bridgeReachSet v u₂) := Fintype.ofFinite _
    have hcard_eq : Nat.card (T.bridgeReachSet v u₂) = Fintype.card (T.bridgeReachSet v u₂) :=
      Nat.card_eq_fintype_card
    have hnc : (T.bridgeReachSet u₂ v).ncard = j := by
      rw [← Nat.card_coe_set_eq]; exact hc2
    have hbip := indepDistDomNum_le_of_connected_isBipartite (by omega : 1 ≤ d)
      hT'.connected hT'.isBipartite (by omega)
    nlinarith

/-- **Claim (`claim:path-support-vertex`)**: A finite tree $T$ of order $n \ge 2(d + 1)$ ($d \ge 2$)
satisfying $(d + 1)\gamma_d^1(T) = n$ has no $(P_i, P_j)$-support vertex for $1 \le i \le d - 1$
and $1 \le j \le d$. -/
theorem not_isDoublePathSupportVertex_of_extremal {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : 2 * (d + 1) ≤ Fintype.card V) (hext : (d + 1) * T.indepDistDomNum d = Fintype.card V)
    {v : V} {i j : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d - 1) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    ¬ IsDoublePathSupportVertex T i j v := fun hdbl ↦ by
  have hlt := indepDistDomNum_lt_of_isDoublePathSupportVertex hT hd hi1 hid hj1 hjd (by omega) hdbl
  omega

/-- Deleting a pendant $P_{d+1}$ from a $P_{d+1}$-support vertex `v` drops $\gamma_d^1$ by at most
`1`. -/
lemma indepDistDomNum_le_delete_attachedPath_succ_add_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 1 ≤ d) {v u : V}
    (hpu : IsAttachedPath T v u (d + 1)) :
    T.indepDistDomNum d ≤ (T.induce (T.bridgeReachSet v u)).indepDistDomNum d + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨_, hvu, ⟨e, he0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hpu
  let S' := T.bridgeReachSet v u
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u
  obtain ⟨D', hD', hcard'⟩ := T'.exists_isIndepDistDominatingSet_card_eq_indepDistDomNum_of_pos hd
  let tip : T.bridgeReachSet u v := e.symm ⟨d, Nat.lt_succ_self d⟩
  let D : Finset V := insert tip.1 (D'.image Subtype.val)
  have hind : T.IsIndepSet (D : Set V) := by
    rintro a ha b hb hne_ab hadj
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe, D] at ha hb
    have hcut := (hT.isBridge_of_adj hvu.symm).isBridgeCut_bridgeReachSet hvu.symm
    rcases ha with ha_eq | ⟨a', ha', ha_eq⟩ <;> rcases hb with hb_eq | ⟨b', hb', hb_eq⟩
    · exact hne_ab (ha_eq.trans hb_eq.symm)
    · rw [ha_eq, ← hb_eq] at hadj
      have htip_u := (hcut.2.2.2 hadj tip.2
        ((mem_bridgeReachSet_compl_iff hT hvu.symm b'.1).mp b'.2)).1
      have heq : tip = ⟨u, T.self_mem_bridgeReachSet u v⟩ := Subtype.ext htip_u
      have hval := congrArg (fun z ↦ (e z).val) heq
      dsimp only [tip] at hval
      rw [RelIso.apply_symm_apply, he0] at hval
      simp at hval
      omega
    · rw [← ha_eq, hb_eq] at hadj
      have htip_u := (hcut.2.2.2 hadj.symm tip.2
        ((mem_bridgeReachSet_compl_iff hT hvu.symm a'.1).mp a'.2)).1
      have heq : tip = ⟨u, T.self_mem_bridgeReachSet u v⟩ := Subtype.ext htip_u
      have hval := congrArg (fun z ↦ (e z).val) heq
      dsimp only [tip] at hval
      rw [RelIso.apply_symm_apply, he0] at hval
      simp at hval
      omega
    · rw [← ha_eq, ← hb_eq] at hadj hne_ab
      exact hD'.isIndepSet ha' hb' (fun h ↦ hne_ab (congrArg Subtype.val h)) hadj
  have hdom : T.IsDistDominatingSet d (D : Set V) := fun z ↦ by
    by_cases hz : z ∈ S'
    · obtain ⟨w, hwD, hdw⟩ := hD'.isDistDominatingSet ⟨z, hz⟩
      refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hwD)), ?_⟩
      rwa [← edist_induce_eq_of_isTree hT hT' ⟨z, hz⟩ w]
    · have hzu := (mem_bridgeReachSet_compl_iff hT hvu z).mpr hz
      refine ⟨tip.1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
      rw [← (hT.connected z tip.1).coe_dist_eq_edist]
      exact Nat.cast_le.mpr
        (((isAttachedPath_dist_le_and_pair hT hpu e he0).2 ⟨z, hzu⟩ tip).trans (by omega))
  calc T.indepDistDomNum d ≤ D.card := indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩
    _ ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
    _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = T'.indepDistDomNum d + 1 := by rw [hcard']

end ClaimPathSupport

end Papers.arxiv_2508_12804
