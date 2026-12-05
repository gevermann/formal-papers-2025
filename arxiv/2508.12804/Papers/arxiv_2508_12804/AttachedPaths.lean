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

public import Papers.arxiv_2508_12804.MaChenSplit

/-!
# Attached Pendant Paths, Rooted Sectors, and Subdivided Stars

Bridge-branch, rooted-sector, degree, distance, and isomorphism API for attached pendant paths
`IsAttachedPath` and uniform subdivided stars `uniformSubdividedStar` / `subdividedDoubleStar`
used throughout Sections 3–4 of Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang
Zhang, *"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Rooted Sectors vs Bridge Reach Sets and Induced Degrees -/

section SectorsAndDegrees

private lemma mem_nbrFinset {V : Type*} {G : SimpleGraph V} {v w : V}
    [Fintype (G.neighborSet v)] : w ∈ G.neighborFinset v ↔ G.Adj v w := by
  simp

private lemma reachable_deleteEdges_of_notMem_support {V : Type*} {G : SimpleGraph V}
    {p v a b : V} (w : G.Walk a b) (hv : v ∉ w.support) :
    (G.deleteEdges {s(p, v)}).Reachable a b := by
  induction w with
  | nil => exact .refl _
  | @cons x y _ hxy q ih =>
      have hx : x ≠ v := fun h ↦ hv (h ▸ Walk.start_mem_support _)
      have hy : y ≠ v := fun h ↦ hv (h ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hne : s(x, y) ∉ ({s(p, v)} : Set (Sym2 V)) := fun heq ↦ by
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hy h2
        · exact hx h1
      have hsub : ∀ z ∈ q.support, z ≠ v := fun z hz heq ↦
        hv (List.mem_cons_of_mem _ (heq ▸ hz))
      exact (Adj.reachable (deleteEdges_adj.mpr ⟨hxy, hne⟩)).trans
        (ih fun h ↦ hsub v h rfl)

lemma sector_eq_bridgeReachSet_of_isChild {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o p v : V} (h : hT.IsChild o p v) :
    hT.sector o v = T.bridgeReachSet v p := by
  classical
  have hpv : T.Adj p v := h.adj
  have hdist_pv : T.dist o v = T.dist o p + 1 := (hT.isChild_iff_adj_and_dist_eq.mp h).2
  have ho_mem : o ∈ T.bridgeReachSet p v := by
    by_contra hno
    have ho_vp := (mem_bridgeReachSet_compl_iff hT hpv o).mpr hno
    have hdist := hT.connected.dist_eq_add_one_add_of_isBridge (hT.isBridge_of_adj hpv)
      (T.self_mem_bridgeReachSet p v) ho_vp
    rw [SimpleGraph.dist_self, zero_add, SimpleGraph.dist_comm (u := p) (v := o),
      SimpleGraph.dist_comm (u := v) (v := o)] at hdist
    omega
  ext z
  constructor
  · intro hz
    by_contra hno
    have hz_mem := (mem_bridgeReachSet_compl_iff hT hpv.symm z).mpr hno
    have hTp : (T.induce (T.bridgeReachSet p v)).IsTree := hT.isTree_induce_bridgeReachSet p v
    obtain ⟨q⟩ := hTp.connected ⟨o, ho_mem⟩ ⟨z, hz_mem⟩
    let qT : T.Walk o z := q.map (Embedding.induce (T.bridgeReachSet p v)).toHom
    let qp := qT.toPath
    have hup : (qp : T.Walk o z) = hT.uniquePath o z := hT.uniquePath_eq_of_isPath qp.2
    have hv_sup : v ∈ (hT.uniquePath o z).support := (hT.isAncestor_def o v z).mp hz
    rw [← hup] at hv_sup
    have hv_qT : v ∈ (q.map (Embedding.induce (T.bridgeReachSet p v)).toHom).support :=
      Walk.support_toPath_subset_support qT hv_sup
    rw [Walk.support_map] at hv_qT
    obtain ⟨w, _, hwv⟩ := List.mem_map.mp hv_qT
    have hw2 := w.2
    change w.1 = v at hwv
    rw [hwv] at hw2
    exact not_mem_bridgeReachSet_right hT hpv hw2
  · intro hz
    by_contra hno
    have hv_not : v ∉ (hT.uniquePath o z).support := fun hm ↦
      hno ((hT.isAncestor_def o v z).mpr hm)
    have hoz : (T.deleteEdges {s(p, v)}).Reachable o z :=
      reachable_deleteEdges_of_notMem_support (hT.uniquePath o z) hv_not
    have hpo : (T.deleteEdges {s(p, v)}).Reachable p o := mem_bridgeReachSet.mp ho_mem
    have hpz : z ∈ T.bridgeReachSet p v := mem_bridgeReachSet.mpr (hpo.trans hoz)
    exact (mem_bridgeReachSet_compl_iff hT hpv z).mp hz hpz

lemma degree_induce_bridgeReachSet_le {V : Type*} {T : SimpleGraph V} {u v : V}
    (z : T.bridgeReachSet u v)
    [Fintype ((T.induce (T.bridgeReachSet u v)).neighborSet z)]
    [Fintype (T.neighborSet z.1)] :
    (T.induce (T.bridgeReachSet u v)).degree z ≤ T.degree z.1 := by
  let f : (T.induce (T.bridgeReachSet u v)).neighborSet z → T.neighborSet z.1 :=
    fun w ↦ ⟨w.1.1, w.2⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : T.neighborSet z.1 ↦ x.1) h))
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective f hinj

lemma degree_induce_bridgeReachSet_eq_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hvu : T.Adj v u) {z : T.bridgeReachSet u v} (hzu : z.1 ≠ u)
    [Fintype ((T.induce (T.bridgeReachSet u v)).neighborSet z)]
    [Fintype (T.neighborSet z.1)] :
    (T.induce (T.bridgeReachSet u v)).degree z = T.degree z.1 := by
  have hcut := (hT.isBridge_of_adj hvu.symm).isBridgeCut_bridgeReachSet hvu.symm
  let f : T.neighborSet z.1 ≃ (T.induce (T.bridgeReachSet u v)).neighborSet z :=
    { toFun := fun w ↦ ⟨⟨w.1, by
        by_contra hno
        obtain ⟨heq, _⟩ := hcut.2.2.2 w.2 z.2 hno
        exact hzu heq⟩, w.2⟩
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr f).symm

lemma degree_induce_bridgeReachSet_root_add_one {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hvu : T.Adj v u)
    [Fintype ((T.induce (T.bridgeReachSet u v)).neighborSet ⟨u, T.self_mem_bridgeReachSet u v⟩)]
    [Fintype (T.neighborSet u)] :
    (T.induce (T.bridgeReachSet u v)).degree ⟨u, T.self_mem_bridgeReachSet u v⟩ + 1 =
      T.degree u := by
  classical
  let B := T.bridgeReachSet u v
  let u₀ : B := ⟨u, T.self_mem_bridgeReachSet u v⟩
  let f : (T.induce B).neighborSet u₀ ⊕ Unit ≃ T.neighborSet u :=
    { toFun := fun
        | .inl w => ⟨w.1.1, w.2⟩
        | .inr () => ⟨v, hvu.symm⟩
      invFun := fun w ↦ if h : w.1 = v then .inr () else
        .inl ⟨⟨w.1, by
          by_contra hno
          have hcut := (hT.isBridge_of_adj hvu.symm).isBridgeCut_bridgeReachSet hvu.symm
          obtain ⟨_, hwv⟩ := hcut.2.2.2 w.2 u₀.2 hno
          exact h hwv⟩, w.2⟩
      left_inv := fun
        | .inl w => by
            have hne : w.1.1 ≠ v := fun hv ↦ by
              have hw2 : w.1.1 ∈ B := w.1.2
              rw [hv] at hw2
              exact not_mem_bridgeReachSet_right hT hvu.symm hw2
            simp [hne]
        | .inr () => by simp
      right_inv := fun w ↦ by
        by_cases h : w.1 = v
        · obtain rfl : w = ⟨v, hvu.symm⟩ := Subtype.ext h; simp
        · simp [h] }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  simpa using Fintype.card_congr f

lemma mem_sector_degree_induce_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o v u : V} (hu : u ∈ hT.sector o v) (huv : u ≠ v)
    [Fintype ((T.induce (hT.sector o v)).neighborSet ⟨u, hu⟩)]
    [Fintype (T.neighborSet u)] :
    (T.induce (hT.sector o v)).degree ⟨u, hu⟩ = T.degree u := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  by_cases hvo : v = o
  · subst hvo
    have hsec : hT.sector v v = Set.univ := hT.sector_root v
    let f : T.neighborSet u ≃ (T.induce (hT.sector v v)).neighborSet ⟨u, hu⟩ :=
      { toFun := fun w ↦ ⟨⟨w.1, by rw [hsec]; trivial⟩, w.2⟩
        invFun := fun w ↦ ⟨w.1.1, w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr f).symm
  · have hch := hT.isChild_treeParent hvo
    have hsec := sector_eq_bridgeReachSet_of_isChild hT hch
    have hcut := (hT.isBridge_of_adj hch.adj.symm).isBridgeCut_bridgeReachSet hch.adj.symm
    let f : T.neighborSet u ≃ (T.induce (hT.sector o v)).neighborSet ⟨u, hu⟩ :=
      { toFun := fun w ↦ ⟨⟨w.1, by
          rw [hsec]
          by_contra hno
          obtain ⟨heq, _⟩ := hcut.2.2.2 w.2 (hsec ▸ hu) hno
          exact huv heq⟩, w.2⟩
        invFun := fun w ↦ ⟨w.1.1, w.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_congr f).symm

end SectorsAndDegrees

/-! ### 2. Path-Graph Distance, Degree, and Pendant-Path Extraction -/

section AttachedPathAPI

private lemma pathGraph_dist_zero {k : ℕ} (j : Fin k) :
    (pathGraph k).dist ⟨0, Nat.zero_lt_of_lt j.isLt⟩ j = j.val := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m =>
      refine le_antisymm ?_ ?_
      · have hwalk : ∀ (t : ℕ) (ht : t < m + 1),
            ∃ w : (pathGraph (m + 1)).Walk 0 ⟨t, ht⟩, w.length = t := by
          intro t
          induction t with
          | zero => intro _; exact ⟨Walk.nil, rfl⟩
          | succ t' ih =>
              intro ht
              obtain ⟨w', hw'⟩ := ih (Nat.lt_of_succ_lt ht)
              exact ⟨w'.concat (pathGraph_adj.mpr (Or.inl rfl)),
                by rw [Walk.length_concat, hw']⟩
        obtain ⟨w, hw⟩ := hwalk j.val j.isLt
        exact ((pathGraph (m + 1)).dist_le w).trans_eq hw
      · have hlen : ∀ {a b : Fin (m + 1)} (w : (pathGraph (m + 1)).Walk a b),
            (b.val : ℤ) - a.val ≤ w.length := by
          intro a b w
          induction w with
          | nil => simp
          | @cons x y _ hxy _ ih =>
              rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
              rw [pathGraph_adj] at hxy
              omega
        obtain ⟨w, hw⟩ := (connected_pathGraph_add_one m 0 j).exists_walk_length_eq_dist
        have hl := hlen w
        rw [hw] at hl
        simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hl
        exact_mod_cast hl

lemma pathGraph_degree_le_one_iff {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (pathGraph k).degree i ≤ 1 ↔ i.val = 0 ∨ i.val = k - 1 := by
  classical
  constructor
  · intro hdeg
    by_contra hno
    push Not at hno
    have hp : (⟨i.val - 1, by omega⟩ : Fin k) ∈ (pathGraph k).neighborFinset i :=
      mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
    have hs : (⟨i.val + 1, by omega⟩ : Fin k) ∈ (pathGraph k).neighborFinset i :=
      mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inl rfl))
    have hne : (⟨i.val - 1, by omega⟩ : Fin k) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : 2 ≤ ((pathGraph k).neighborFinset i).card := by
      have hsub : ({⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} : Finset (Fin k)) ⊆
          (pathGraph k).neighborFinset i := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h2
    omega
  · intro hi
    have hsub : (pathGraph k).neighborFinset i ⊆
        if i.val = 0 then {⟨1, by omega⟩} else {⟨k - 2, by omega⟩} := by
      intro j hj
      have hadj := pathGraph_adj.mp (mem_nbrFinset.mp hj)
      split_ifs with h0
      · simp only [Finset.mem_singleton]; apply Fin.ext; dsimp; omega
      · have hk1 : i.val = k - 1 := hi.resolve_left h0
        simp only [Finset.mem_singleton]; apply Fin.ext; dsimp; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hc := Finset.card_le_card hsub
    split_ifs at hc <;> simpa using hc

lemma isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v u : V} (hvu : T.Adj v u)
    (hdeg : ∀ z ∈ T.bridgeReachSet u v, T.degree z ≤ 2) :
    IsAttachedPath T v u (Nat.card (T.bridgeReachSet u v)) := by
  classical
  let B := T.bridgeReachSet u v
  have : Fintype B := Fintype.ofFinite B
  have hk_eq : Nat.card B = Fintype.card B := Nat.card_eq_fintype_card
  have hk_pos : 1 ≤ Fintype.card B :=
    Fintype.card_pos_iff.mpr ⟨⟨u, T.self_mem_bridgeReachSet u v⟩⟩
  let T_B := T.induce B
  have hT_B : T_B.IsTree := hT.isTree_induce_bridgeReachSet u v
  have hdeg_B : ∀ x : B, T_B.degree x ≤ 2 := fun x ↦
    (degree_induce_bridgeReachSet_le x).trans (hdeg x.1 x.2)
  obtain ⟨e⟩ := hT_B.nonempty_iso_pathGraph_of_degree_le_two hdeg_B
  let u₀ : B := ⟨u, T.self_mem_bridgeReachSet u v⟩
  have hdu0 : T_B.degree u₀ ≤ 1 := by
    have hadd : T_B.degree u₀ + 1 = T.degree u := by
      simpa [T_B, u₀] using degree_induce_bridgeReachSet_root_add_one hT hvu
    have hdu := hdeg u u₀.2
    omega
  rw [← e.degree_eq u₀] at hdu0
  have hiso : ∃ e₀ : T_B ≃g pathGraph (Fintype.card B), (e₀ u₀).val = 0 := by
    rcases Nat.eq_or_lt_of_le hk_pos with hk1 | hk2
    · exact ⟨e, by have := (e u₀).isLt; omega⟩
    · rcases (pathGraph_degree_le_one_iff hk2 (e u₀)).mp hdu0 with h0 | hlast
      · exact ⟨e, h0⟩
      · refine ⟨e.trans (TauCeti.pathGraphRevIso (Fintype.card B)), ?_⟩
        change ((TauCeti.pathGraphRevIso (Fintype.card B)) (e u₀)).val = 0
        rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev, hlast]
        omega
  obtain ⟨e₀, he0⟩ := hiso
  let e_cast : pathGraph (Fintype.card B) ≃g pathGraph (Nat.card B) :=
    { toEquiv := finCongr hk_eq.symm
      map_rel_iff' := fun {a b} ↦ by simp only [pathGraph_adj]; rfl }
  rw [isAttachedPath_iff]
  exact ⟨hk_eq ▸ hk_pos, hvu, e₀.trans e_cast, he0⟩

lemma card_bridgeReachSet_of_isAttachedPath {V : Type*} {T : SimpleGraph V}
    {v u : V} {k : ℕ} (h : IsAttachedPath T v u k) :
    Nat.card (T.bridgeReachSet u v) = k := by
  obtain ⟨_, _, e, _⟩ := (isAttachedPath_iff T v u k).mp h
  simpa using Nat.card_congr e.toEquiv

lemma dist_of_isAttachedPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {v u : V} {k : ℕ}
    (hvu : T.Adj v u) (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k)
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0)
    {z : V} (hz : z ∈ T.bridgeReachSet u v) :
    T.dist v z = (e ⟨z, hz⟩).val + 1 := by
  have hbr := hT.isBridge_of_adj hvu.symm
  have hdist_vz := hT.connected.dist_eq_add_one_add_of_isBridge hbr hz
    (T.self_mem_bridgeReachSet v u)
  rw [SimpleGraph.dist_self, add_zero] at hdist_vz
  have hind := hbr.dist_induce_bridgeReachSet ⟨u, T.self_mem_bridgeReachSet u v⟩ ⟨z, hz⟩
  have he_dist : (T.induce (T.bridgeReachSet u v)).dist ⟨u, T.self_mem_bridgeReachSet u v⟩
      ⟨z, hz⟩ = (pathGraph k).dist (e ⟨u, T.self_mem_bridgeReachSet u v⟩) (e ⟨z, hz⟩) :=
    (e.dist_eq _ _).symm
  have hu0 : e ⟨u, T.self_mem_bridgeReachSet u v⟩ = ⟨0, (e ⟨z, hz⟩).pos⟩ := Fin.ext he0
  rw [hu0, pathGraph_dist_zero] at he_dist
  rw [SimpleGraph.dist_comm (u := v) (v := z), hdist_vz,
    SimpleGraph.dist_comm (u := z) (v := u), ← hind, he_dist, add_comm]

lemma degree_of_isAttachedPath_lt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {v u : V} {k : ℕ} (hvu : T.Adj v u)
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k)
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0)
    {j : Fin k} (hj : j.val + 1 < k) :
    T.degree (e.symm j).1 = 2 := by
  classical
  have hj_lt : 2 ≤ k := by omega
  by_cases hj0 : j.val = 0
  · have hjeq : (e.symm j).1 = u := by
      have hj' : j = e ⟨u, T.self_mem_bridgeReachSet u v⟩ := Fin.ext (hj0.trans he0.symm)
      rw [hj', e.symm_apply_apply]
    have hB_deg : (T.induce (T.bridgeReachSet u v)).degree (e.symm j) = 1 := by
      rw [← e.degree_eq, e.apply_symm_apply]
      have hle : (pathGraph k).degree j ≤ 1 :=
        (pathGraph_degree_le_one_iff hj_lt j).mpr (Or.inl hj0)
      have h1 : ⟨1, by omega⟩ ∈ (pathGraph k).neighborFinset j :=
        mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
      have hge : 1 ≤ (pathGraph k).degree j := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, h1⟩
      omega
    have hadd := degree_induce_bridgeReachSet_root_add_one hT hvu
    have heq_sub : (⟨u, T.self_mem_bridgeReachSet u v⟩ : T.bridgeReachSet u v) = e.symm j :=
      Subtype.ext hjeq.symm
    rw [heq_sub, hB_deg] at hadd
    rw [hjeq, ← hadd]
  · have hj_ne : (e.symm j).1 ≠ u := fun h ↦ by
      have heq : e.symm j = ⟨u, T.self_mem_bridgeReachSet u v⟩ := Subtype.ext h
      have := congrArg (fun x ↦ (e x).val) heq
      rw [e.apply_symm_apply, he0] at this
      exact hj0 this
    rw [← degree_induce_bridgeReachSet_eq_of_ne hT hvu hj_ne, ← e.degree_eq, e.apply_symm_apply]
    have hnot : ¬ (pathGraph k).degree j ≤ 1 := by
      rw [pathGraph_degree_le_one_iff hj_lt j]
      push Not
      exact ⟨hj0, by omega⟩
    have hsub : (pathGraph k).neighborFinset j ⊆
        {⟨j.val - 1, by omega⟩, ⟨j.val + 1, by omega⟩} := by
      intro z hz
      have hadj := pathGraph_adj.mp (mem_nbrFinset.mp hz)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with h1 | h2
      · right; apply Fin.ext; dsimp; omega
      · left; apply Fin.ext; dsimp; omega
    have hle2 : (pathGraph k).degree j ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

lemma isLeaf_of_isAttachedPath_last {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {v u : V} {k : ℕ} (hk : 1 ≤ k) (hvu : T.Adj v u)
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph k)
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0) :
    T.IsLeaf (e.symm ⟨k - 1, by omega⟩).1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isLeaf_iff_degree_eq_one]
  let last : Fin k := ⟨k - 1, by omega⟩
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hjeq : (e.symm last).1 = u := by
      have : last = e ⟨u, T.self_mem_bridgeReachSet u v⟩ := Subsingleton.elim _ _
      rw [this, e.symm_apply_apply]
    have hB_deg : (T.induce (T.bridgeReachSet u v)).degree (e.symm last) = 0 := by
      rw [← e.degree_eq, e.apply_symm_apply, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hadj := pathGraph_adj.mp (mem_nbrFinset.mp hz)
      omega
    have hadd := degree_induce_bridgeReachSet_root_add_one hT hvu
    have heq_sub : (⟨u, T.self_mem_bridgeReachSet u v⟩ : T.bridgeReachSet u v) = e.symm last :=
      Subtype.ext hjeq.symm
    rw [heq_sub, hB_deg] at hadd
    rw [hjeq, ← hadd]
  · have hne : (e.symm last).1 ≠ u := fun h ↦ by
      have heq : e.symm last = ⟨u, T.self_mem_bridgeReachSet u v⟩ := Subtype.ext h
      have := congrArg (fun x ↦ (e x).val) heq
      rw [e.apply_symm_apply, he0] at this
      dsimp [last] at this
      omega
    rw [← degree_induce_bridgeReachSet_eq_of_ne hT hvu hne, ← e.degree_eq, e.apply_symm_apply]
    have hle1 : (pathGraph k).degree last ≤ 1 :=
      (pathGraph_degree_le_one_iff hk2 last).mpr (Or.inr rfl)
    have hge1 : 1 ≤ (pathGraph k).degree last := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨⟨k - 2, by omega⟩,
        mem_nbrFinset.mpr (pathGraph_adj.mpr (Or.inr (by dsimp [last]; omega)))⟩
    omega

lemma exists_isPathSupportVertex_of_le_isAttachedPath {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {v u : V} {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (h : IsAttachedPath T v u k) :
    ∃ w : V, IsPathSupportVertex T m w := by
  obtain ⟨_, hvu, e, he0⟩ := (isAttachedPath_iff T v u k).mp h
  rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
  · exact ⟨v, (isPathSupportVertex_iff _ _ _).mpr
      ⟨u, (isAttachedPath_iff _ _ _ _).mpr ⟨hm, hvu, e, he0⟩⟩⟩
  · let t : ℕ := k - m
    have ht_pos : 1 ≤ t := by omega
    let w_sub := e.symm ⟨t - 1, by omega⟩
    let u'_sub := e.symm ⟨t, by omega⟩
    have hwu' : T.Adj w_sub.1 u'_sub.1 := by
      change (T.induce (T.bridgeReachSet u v)).Adj w_sub u'_sub
      rw [← e.map_rel_iff]
      simp only [w_sub, u'_sub, e.apply_symm_apply, pathGraph_adj]
      left; omega
    have hbr_eq : T.bridgeReachSet u'_sub.1 w_sub.1 =
        {z : V | ∃ hz : z ∈ T.bridgeReachSet u v, t ≤ (e ⟨z, hz⟩).val} := by
      let S : Set V := {z : V | ∃ hz : z ∈ T.bridgeReachSet u v, t ≤ (e ⟨z, hz⟩).val}
      have hcut : T.IsBridgeCut S u'_sub.1 w_sub.1 := by
        refine ⟨hwu'.symm, ⟨u'_sub.2, by simp [u'_sub]⟩, fun h ↦ by
            obtain ⟨_, hge⟩ := h
            simp only [w_sub, e.apply_symm_apply] at hge
            omega,
          fun a b hab ha hb ↦ ?_⟩
        obtain ⟨haB, hat⟩ := ha
        have hbB : b ∈ T.bridgeReachSet u v := by
          by_contra hno
          have hcut0 := (hT.isBridge_of_adj hvu.symm).isBridgeCut_bridgeReachSet hvu.symm
          obtain ⟨hau, _⟩ := hcut0.2.2.2 hab haB hno
          have hsub : (⟨a, haB⟩ : T.bridgeReachSet u v) = ⟨u, T.self_mem_bridgeReachSet u v⟩ :=
            Subtype.ext hau
          have := congrArg (fun x : T.bridgeReachSet u v ↦ (e x).val) hsub
          rw [he0] at this
          omega
        have hadj_B : (pathGraph k).Adj (e ⟨a, haB⟩) (e ⟨b, hbB⟩) := e.map_rel_iff.mpr hab
        rw [pathGraph_adj] at hadj_B
        have hbt : (e ⟨b, hbB⟩).val < t := by
          by_contra hge
          exact hb ⟨hbB, Nat.le_of_not_lt hge⟩
        have hea : (e ⟨a, haB⟩).val = t := by omega
        have heb : (e ⟨b, hbB⟩).val = t - 1 := by omega
        have ha_eq : a = u'_sub.1 := by
          have hea' : e ⟨a, haB⟩ = ⟨t, by omega⟩ := Fin.ext hea
          have h1 := congrArg (fun x ↦ (e.symm x).1) hea'
          rw [e.symm_apply_apply] at h1
          exact h1
        have hb_eq : b = w_sub.1 := by
          have heb' : e ⟨b, hbB⟩ = ⟨t - 1, by omega⟩ := Fin.ext heb
          have h1 := congrArg (fun x ↦ (e.symm x).1) heb'
          rw [e.symm_apply_apply] at h1
          exact h1
        exact ⟨ha_eq, hb_eq⟩
      exact hcut.bridgeReachSet_eq hT.connected
    have hmem_S : ∀ {z : V}, z ∈ T.bridgeReachSet u'_sub.1 w_sub.1 ↔
        ∃ hz : z ∈ T.bridgeReachSet u v, t ≤ (e ⟨z, hz⟩).val := fun {z} ↦
      Set.ext_iff.mp hbr_eq z
    let φ : T.induce (T.bridgeReachSet u'_sub.1 w_sub.1) ≃g pathGraph m :=
      { toFun := fun z ↦
          ⟨(e ⟨z.1, (hmem_S.mp z.2).1⟩).val - t, by
            have := (e ⟨z.1, (hmem_S.mp z.2).1⟩).isLt; omega⟩
        invFun := fun i ↦
          ⟨(e.symm ⟨t + i.val, by omega⟩).1,
            hmem_S.mpr ⟨(e.symm ⟨t + i.val, by omega⟩).2, by simp⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ by
          apply Subtype.ext
          have hz' := hmem_S.mp hz
          have heq : (⟨t + ((e ⟨z, hz'.1⟩).val - t), by omega⟩ : Fin k) = e ⟨z, hz'.1⟩ :=
            Fin.ext (Nat.add_sub_of_le hz'.2)
          simp [heq]
        right_inv := fun i ↦ by
          apply Fin.ext; dsimp; rw [Subtype.coe_eta]; simp only [e.apply_symm_apply]; omega
        map_rel_iff' := fun {a b} ↦ by
          change (pathGraph m).Adj _ _ ↔ T.Adj a.1 b.1
          have ha := hmem_S.mp a.2
          have hb := hmem_S.mp b.2
          have hadj_B : T.Adj a.1 b.1 ↔
              (pathGraph k).Adj (e ⟨a.1, ha.1⟩) (e ⟨b.1, hb.1⟩) :=
            (e.map_rel_iff (a := ⟨a.1, ha.1⟩) (b := ⟨b.1, hb.1⟩)).symm
          rw [hadj_B, pathGraph_adj, pathGraph_adj]
          dsimp
          have ha2 := ha.2
          have hb2 := hb.2
          omega }
    refine ⟨w_sub.1, (isPathSupportVertex_iff _ _ _).mpr
      ⟨u'_sub.1, (isAttachedPath_iff _ _ _ _).mpr ⟨hm, hwu', φ, ?_⟩⟩⟩
    dsimp [φ]; rw [Subtype.coe_eta]; simp [u'_sub]

end AttachedPathAPI

/-! ### 3. Branching Vertices and Subdivided Star Isomorphisms -/

section BranchingAndStars

lemma exists_isDoublePathSupportVertex_of_branch_dist_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {v u : V} (hvu : T.Adj v u)
    {d : ℕ} (hd : 2 ≤ d) (hdist_le : ∀ z ∈ T.bridgeReachSet u v, T.dist v z ≤ d)
    (hex : ∃ z ∈ T.bridgeReachSet u v, 3 ≤ T.degree z) :
    ∃ z_star : V, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ d - 1 ∧ 1 ≤ b ∧ b ≤ d - 1 ∧
      IsDoublePathSupportVertex T a b z_star := by
  classical
  let B := T.bridgeReachSet u v
  let B_hi : Finset V := Finset.univ.filter fun z ↦ z ∈ B ∧ 3 ≤ T.degree z
  have hB_hi_ne : B_hi.Nonempty := by
    obtain ⟨z, hzB, hzd⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB, hzd⟩⟩
  obtain ⟨z, hz_mem, hz_max⟩ := B_hi.exists_max_image (fun w ↦ T.dist v w) hB_hi_ne
  obtain ⟨hzB, hz_deg⟩ := (Finset.mem_filter.mp hz_mem).2
  change z ∈ T.bridgeReachSet u v at hzB
  have hzv : z ≠ v := fun h ↦ not_mem_bridgeReachSet_right hT hvu.symm (h ▸ hzB)
  have hch_z := hT.isChild_treeParent hzv
  have hsec_sub : hT.sector v z ⊆ B := fun w hw ↦ by
    have hu_child : hT.IsChild v v u := hT.isChild_iff_adj_and_dist_eq.mpr
      ⟨hvu, by rw [dist_eq_one_iff_adj.mpr hvu, SimpleGraph.dist_self]⟩
    have hB_eq : hT.sector v u = B := sector_eq_bridgeReachSet_of_isChild hT hu_child
    rw [← hB_eq]
    have hanc : hT.IsAncestor v u z := (hT.mem_sector_iff).mp (hB_eq.symm ▸ hzB)
    exact hT.isAncestor_trans hanc hw
  have hw_deg_le : ∀ w ∈ hT.sector v z, w ≠ z → T.degree w ≤ 2 := fun w hw hwz ↦ by
    by_contra hgt
    have hle : T.dist v w ≤ T.dist v z :=
      hz_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsec_sub hw, by omega⟩)
    have hlt := hT.vertexLength_lt_of_isAncestor_ne hw hwz.symm
    change T.dist v z < T.dist v w at hlt
    omega
  let ch := hT.childrenFinset v z
  have hch_eq : ch = T.neighborFinset z \ {hT.treeParent v z} := by
    ext c
    rw [hT.mem_childrenFinset_iff, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hc
      refine ⟨hc.adj, fun heq ↦ ?_⟩
      have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
      have h2 := (hT.isChild_iff_adj_and_dist_eq.mp hch_z).2
      rw [heq] at h1
      omega
    · rintro ⟨hzc, hcp⟩
      rcases hT.adj_iff_isChild_or_isChild (o := v).mp hzc with hc | hc
      · exact hc
      · exact absurd (hc.unique_parent hch_z) hcp
  have hp_mem : hT.treeParent v z ∈ T.neighborFinset z :=
    mem_nbrFinset.mpr hch_z.adj.symm
  have hch_card : 2 ≤ ch.card := by
    rw [hch_eq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp_mem),
      Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < ch.card)
  have hc₁_ch : hT.IsChild v z c₁ := hT.mem_childrenFinset_iff.mp hc₁
  have hc₂_ch : hT.IsChild v z c₂ := hT.mem_childrenFinset_iff.mp hc₂
  have hc_deg1 : ∀ w ∈ T.bridgeReachSet c₁ z, T.degree w ≤ 2 := fun w hw ↦ by
    rw [← sector_eq_bridgeReachSet_of_isChild hT hc₁_ch] at hw
    have hw_z : w ∈ hT.sector v z := hT.isAncestor_trans hc₁_ch.isAncestor hw
    have hw_ne : w ≠ z := fun h ↦ not_mem_bridgeReachSet_right hT hc₁_ch.adj.symm
      (sector_eq_bridgeReachSet_of_isChild hT hc₁_ch ▸ (h ▸ hw))
    exact hw_deg_le w hw_z hw_ne
  have hc_deg2 : ∀ w ∈ T.bridgeReachSet c₂ z, T.degree w ≤ 2 := fun w hw ↦ by
    rw [← sector_eq_bridgeReachSet_of_isChild hT hc₂_ch] at hw
    have hw_z : w ∈ hT.sector v z := hT.isAncestor_trans hc₂_ch.isAncestor hw
    have hw_ne : w ≠ z := fun h ↦ not_mem_bridgeReachSet_right hT hc₂_ch.adj.symm
      (sector_eq_bridgeReachSet_of_isChild hT hc₂_ch ▸ (h ▸ hw))
    exact hw_deg_le w hw_z hw_ne
  have hp₁ := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hc₁_ch.adj hc_deg1
  have hp₂ := isAttachedPath_of_forall_mem_bridgeReachSet_degree_le_two hT hc₂_ch.adj hc_deg2
  obtain ⟨ha1, _, e₁, he₁0⟩ := (isAttachedPath_iff _ _ _ _).mp hp₁
  obtain ⟨hb1, _, e₂, he₂0⟩ := (isAttachedPath_iff _ _ _ _).mp hp₂
  let k₁ := Nat.card (T.bridgeReachSet c₁ z)
  let k₂ := Nat.card (T.bridgeReachSet c₂ z)
  have hk₁_le : k₁ ≤ d - 1 := by
    let last₁ : (T.bridgeReachSet c₁ z) := e₁.symm ⟨k₁ - 1, by omega⟩
    have hanc_last : last₁.1 ∈ hT.sector v z := hT.isAncestor_trans hc₁_ch.isAncestor
      ((Set.ext_iff.mp (sector_eq_bridgeReachSet_of_isChild hT hc₁_ch) last₁.1).mpr last₁.2)
    have hdist_vz : 1 ≤ T.dist v z :=
      Nat.pos_of_ne_zero fun h0 ↦ hzv (hT.connected.dist_eq_zero_iff.mp h0).symm
    have hadd : T.dist v z + T.dist z last₁.1 = T.dist v last₁.1 :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hanc_last
    have hdz : T.dist z last₁.1 = k₁ := by
      have h1 := dist_of_isAttachedPath hT hc₁_ch.adj e₁ he₁0 last₁.2
      have h2 : e₁ last₁ = ⟨k₁ - 1, by omega⟩ := e₁.apply_symm_apply _
      rw [h2] at h1
      dsimp at h1
      omega
    have hdv : T.dist v last₁.1 ≤ d := hdist_le last₁.1 (hsec_sub hanc_last)
    omega
  have hk₂_le : k₂ ≤ d - 1 := by
    let last₂ : (T.bridgeReachSet c₂ z) := e₂.symm ⟨k₂ - 1, by omega⟩
    have hanc_last : last₂.1 ∈ hT.sector v z := hT.isAncestor_trans hc₂_ch.isAncestor
      ((Set.ext_iff.mp (sector_eq_bridgeReachSet_of_isChild hT hc₂_ch) last₂.1).mpr last₂.2)
    have hdist_vz : 1 ≤ T.dist v z :=
      Nat.pos_of_ne_zero fun h0 ↦ hzv (hT.connected.dist_eq_zero_iff.mp h0).symm
    have hadd : T.dist v z + T.dist z last₂.1 = T.dist v last₂.1 :=
      hT.isAncestor_iff_dist_add_dist_eq.mp hanc_last
    have hdz : T.dist z last₂.1 = k₂ := by
      have h1 := dist_of_isAttachedPath hT hc₂_ch.adj e₂ he₂0 last₂.2
      have h2 : e₂ last₂ = ⟨k₂ - 1, by omega⟩ := e₂.apply_symm_apply _
      rw [h2] at h1
      dsimp at h1
      omega
    have hdv : T.dist v last₂.1 ≤ d := hdist_le last₂.1 (hsec_sub hanc_last)
    omega
  refine ⟨z, k₁, k₂, ha1, hk₁_le, hb1, hk₂_le,
    (isDoublePathSupportVertex_iff _ _ _ _).mpr ⟨c₁, c₂, hc₁₂, hp₁, hp₂⟩⟩

lemma iso_uniformSubdividedStar_of_attachedPaths {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) (S : Finset V) {d : ℕ}
    (hS : ∀ c ∈ S, IsAttachedPath T v c d) :
    ∃ e : T.induce (insert v (⋃ c ∈ (S : Set V), T.bridgeReachSet c v)) ≃g
      uniformSubdividedStar S.card d, e ⟨v, Set.mem_insert _ _⟩ = none := by
  classical
  let eS : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  have hS_un : ∀ c : S, T.Adj v c.1 ∧
      ∃ e : T.induce (T.bridgeReachSet c.1 v) ≃g pathGraph d,
        (e ⟨c.1, T.self_mem_bridgeReachSet c.1 v⟩).val = 0 := fun c ↦
    let h := (isAttachedPath_iff T v c.1 d).mp (hS c.1 c.2)
    ⟨h.2.1, h.2.2⟩
  let eBranch : ∀ c : S, T.induce (T.bridgeReachSet c.1 v) ≃g pathGraph d :=
    fun c ↦ (hS_un c).2.choose
  have heBranch0 : ∀ c : S, (eBranch c ⟨c.1, T.self_mem_bridgeReachSet c.1 v⟩).val = 0 :=
    fun c ↦ (hS_un c).2.choose_spec
  let U := insert v (⋃ c ∈ (S : Set V), T.bridgeReachSet c v)
  have hdisj : ∀ c₁ c₂ : S, c₁ ≠ c₂ →
      Disjoint (T.bridgeReachSet c₁.1 v) (T.bridgeReachSet c₂.1 v) := fun c₁ c₂ hne ↦
    disjoint_bridgeReachSet_of_ne hT (hS_un c₁).1 (hS_un c₂).1 (fun h ↦ hne (Subtype.ext h))
  let invFun : Option (Σ _ : Fin S.card, Fin d) → U
    | none => ⟨v, Set.mem_insert _ _⟩
    | some ⟨i, j⟩ =>
        let c := eS.symm i
        ⟨((eBranch c).symm j).1, Set.mem_insert_of_mem _
          (Set.mem_iUnion₂.mpr ⟨c.1, c.2, ((eBranch c).symm j).2⟩)⟩
  have hinv_inj : Function.Injective invFun := by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) heq
    · rfl
    · have hval := congrArg Subtype.val heq
      let c₂ := eS.symm i₂
      change v = ((eBranch c₂).symm j₂).1 at hval
      have hw2 := ((eBranch c₂).symm j₂).2
      rw [← hval] at hw2
      exact absurd hw2 (not_mem_bridgeReachSet_right hT (hS_un c₂).1.symm)
    · have hval := congrArg Subtype.val heq
      let c₁ := eS.symm i₁
      change ((eBranch c₁).symm j₁).1 = v at hval
      have hw2 := ((eBranch c₁).symm j₁).2
      rw [hval] at hw2
      exact absurd hw2 (not_mem_bridgeReachSet_right hT (hS_un c₁).1.symm)
    · have hval := congrArg Subtype.val heq
      let c₁ := eS.symm i₁
      let c₂ := eS.symm i₂
      change ((eBranch c₁).symm j₁).1 = ((eBranch c₂).symm j₂).1 at hval
      have hc : c₁ = c₂ := by
        by_contra hne
        have hw2 := ((eBranch c₂).symm j₂).2
        rw [← hval] at hw2
        exact Set.disjoint_left.mp (hdisj c₁ c₂ hne) ((eBranch c₁).symm j₁).2 hw2
      obtain rfl : i₁ = i₂ := eS.symm.injective hc
      have hsub : (eBranch c₁).symm j₁ = (eBranch c₁).symm j₂ := Subtype.ext hval
      obtain rfl : j₁ = j₂ := (eBranch c₁).symm.injective hsub
      rfl
  have hinv_surj : Function.Surjective invFun := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | hmem
    · exact ⟨none, rfl⟩
    · simp only [Set.mem_iUnion, Finset.mem_coe] at hmem
      obtain ⟨c, hc, hxc⟩ := hmem
      let c' : S := ⟨c, hc⟩
      let j : Fin d := eBranch c' ⟨x, hxc⟩
      refine ⟨some ⟨eS c', j⟩, Subtype.ext ?_⟩
      change ((eBranch (eS.symm (eS c'))).symm j).1 = x
      rw [eS.symm_apply_apply c']
      simp [j]
  let eqv := Equiv.ofBijective invFun ⟨hinv_inj, hinv_surj⟩
  refine ⟨{
    toEquiv := eqv.symm
    map_rel_iff' := fun {a b} ↦ ?_ }, eqv.symm_apply_apply none⟩
  suffices h : ∀ x y : Option (Σ _ : Fin S.card, Fin d),
      (uniformSubdividedStar S.card d).Adj x y ↔ (T.induce U).Adj (invFun x) (invFun y) by
    have ha := h (eqv.symm a) (eqv.symm b)
    change (uniformSubdividedStar S.card d).Adj (eqv.symm a) (eqv.symm b) ↔ (T.induce U).Adj a b
    rw [ha]
    have ha' : invFun (eqv.symm a) = a := eqv.apply_symm_apply a
    have hb' : invFun (eqv.symm b) = b := eqv.apply_symm_apply b
    rw [ha', hb']
  intro x y
  rcases x with _ | ⟨i₁, j₁⟩ <;> rcases y with _ | ⟨i₂, j₂⟩
  · simp [invFun]
  · let c₂ := eS.symm i₂
    have hc₂_adj : T.Adj v c₂.1 := (hS_un c₂).1
    rw [subdividedStar_adj_none_some]
    change j₂.val = 0 ↔ T.Adj v ((eBranch c₂).symm j₂).1
    constructor
    · intro hj0
      have hj_eq : j₂ = eBranch c₂ ⟨c₂.1, T.self_mem_bridgeReachSet c₂.1 v⟩ :=
        Fin.ext (hj0.trans (heBranch0 c₂).symm)
      rw [hj_eq, (eBranch c₂).symm_apply_apply]
      exact hc₂_adj
    · intro hadj
      have hcut := (hT.isBridge_of_adj hc₂_adj.symm).isBridgeCut_bridgeReachSet hc₂_adj.symm
      by_contra hne0
      have hneq : (eBranch c₂).symm j₂ ≠ ⟨c₂.1, T.self_mem_bridgeReachSet c₂.1 v⟩ := fun h ↦ by
        have h1 := congrArg (fun z ↦ (eBranch c₂ z).val) h
        rw [RelIso.apply_symm_apply, heBranch0 c₂] at h1
        exact hne0 h1
      have hval_ne : ((eBranch c₂).symm j₂).1 ≠ c₂.1 := fun h ↦ hneq (Subtype.ext h)
      obtain ⟨heq, _⟩ := hcut.2.2.2 hadj.symm ((eBranch c₂).symm j₂).2
        (not_mem_bridgeReachSet_right hT hc₂_adj.symm)
      exact hval_ne heq
  · let c₁ := eS.symm i₁
    have hc₁_adj : T.Adj v c₁.1 := (hS_un c₁).1
    rw [subdividedStar_adj_some_none]
    change j₁.val = 0 ↔ T.Adj ((eBranch c₁).symm j₁).1 v
    constructor
    · intro hj0
      have hj_eq : j₁ = eBranch c₁ ⟨c₁.1, T.self_mem_bridgeReachSet c₁.1 v⟩ :=
        Fin.ext (hj0.trans (heBranch0 c₁).symm)
      rw [hj_eq, (eBranch c₁).symm_apply_apply]
      exact hc₁_adj.symm
    · intro hadj
      have hcut := (hT.isBridge_of_adj hc₁_adj.symm).isBridgeCut_bridgeReachSet hc₁_adj.symm
      by_contra hne0
      have hneq : (eBranch c₁).symm j₁ ≠ ⟨c₁.1, T.self_mem_bridgeReachSet c₁.1 v⟩ := fun h ↦ by
        have h1 := congrArg (fun z ↦ (eBranch c₁ z).val) h
        rw [RelIso.apply_symm_apply, heBranch0 c₁] at h1
        exact hne0 h1
      have hval_ne : ((eBranch c₁).symm j₁).1 ≠ c₁.1 := fun h ↦ hneq (Subtype.ext h)
      obtain ⟨heq, _⟩ := hcut.2.2.2 hadj ((eBranch c₁).symm j₁).2
        (not_mem_bridgeReachSet_right hT hc₁_adj.symm)
      exact hval_ne heq
  · let c₁ := eS.symm i₁
    let c₂ := eS.symm i₂
    rw [subdividedStar_adj_some_some]
    change (i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)) ↔
      T.Adj ((eBranch c₁).symm j₁).1 ((eBranch c₂).symm j₂).1
    constructor
    · rintro ⟨rfl, hjj⟩
      exact ((eBranch c₁).symm.map_rel_iff).mpr (pathGraph_adj.mpr hjj)
    · intro hadj
      have hc : i₁ = i₂ := by
        by_contra hne
        have hcne : c₁ ≠ c₂ := fun h ↦ hne (eS.symm.injective h)
        have hcut := (hT.isBridge_of_adj (hS_un c₁).1.symm).isBridgeCut_bridgeReachSet
          (hS_un c₁).1.symm
        have hnot2 : ((eBranch c₂).symm j₂).1 ∉ T.bridgeReachSet c₁.1 v :=
          Set.disjoint_right.mp (hdisj c₁ c₂ hcne) ((eBranch c₂).symm j₂).2
        obtain ⟨_, hv⟩ := hcut.2.2.2 hadj ((eBranch c₁).symm j₁).2 hnot2
        have hw2 := ((eBranch c₂).symm j₂).2
        rw [hv] at hw2
        exact not_mem_bridgeReachSet_right hT (hS_un c₂).1.symm hw2
      obtain rfl := hc
      exact ⟨rfl, pathGraph_adj.mp (((eBranch c₁).symm.map_rel_iff).mp hadj)⟩

lemma iso_subdividedDoubleStar_of_bridge {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u₁ u₂ : V} (hu : T.Adj u₁ u₂) {t₁ t₂ d : ℕ}
    (e₁ : T.induce (T.bridgeReachSet u₁ u₂) ≃g uniformSubdividedStar t₁ d)
    (he₁ : e₁ ⟨u₁, T.self_mem_bridgeReachSet u₁ u₂⟩ = none)
    (e₂ : T.induce (T.bridgeReachSet u₂ u₁) ≃g uniformSubdividedStar t₂ d)
    (he₂ : e₂ ⟨u₂, T.self_mem_bridgeReachSet u₂ u₁⟩ = none) :
    Nonempty (T ≃g subdividedDoubleStar t₁ t₂ d) := by
  classical
  let invFun : Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d) → V
    | .inl a => (e₁.symm a).1
    | .inr b => (e₂.symm b).1
  have hinv_inj : Function.Injective invFun := by
    rintro (a₁ | b₁) (a₂ | b₂) heq
    · exact congrArg Sum.inl (e₁.symm.injective (Subtype.ext heq))
    · change (e₁.symm a₁).1 = (e₂.symm b₂).1 at heq
      exact False.elim ((mem_bridgeReachSet_compl_iff hT hu (e₁.symm a₁).1).mp
        (by rw [heq]; exact (e₂.symm b₂).2) (e₁.symm a₁).2)
    · change (e₂.symm b₁).1 = (e₁.symm a₂).1 at heq
      exact False.elim ((mem_bridgeReachSet_compl_iff hT hu (e₁.symm a₂).1).mp
        (by rw [← heq]; exact (e₂.symm b₁).2) (e₁.symm a₂).2)
    · exact congrArg Sum.inr (e₂.symm.injective (Subtype.ext heq))
  have hinv_surj : Function.Surjective invFun := fun z ↦ by
    by_cases hz : z ∈ T.bridgeReachSet u₁ u₂
    · exact ⟨.inl (e₁ ⟨z, hz⟩), by simp [invFun]⟩
    · have hz2 := (mem_bridgeReachSet_compl_iff hT hu z).mpr hz
      exact ⟨.inr (e₂ ⟨z, hz2⟩), by simp [invFun]⟩
  let eqv := Equiv.ofBijective invFun ⟨hinv_inj, hinv_surj⟩
  refine ⟨{
    toEquiv := eqv.symm
    map_rel_iff' := fun {x y} ↦ ?_ }⟩
  suffices h : ∀ p q : Option (Σ _ : Fin t₁, Fin d) ⊕ Option (Σ _ : Fin t₂, Fin d),
      (subdividedDoubleStar t₁ t₂ d).Adj p q ↔ T.Adj (invFun p) (invFun q) by
    have hxy := h (eqv.symm x) (eqv.symm y)
    change (subdividedDoubleStar t₁ t₂ d).Adj (eqv.symm x) (eqv.symm y) ↔ T.Adj x y
    change _ ↔ T.Adj (eqv (eqv.symm x)) (eqv (eqv.symm y)) at hxy
    rw [eqv.apply_symm_apply x, eqv.apply_symm_apply y] at hxy
    exact hxy
  intro p q
  have hcut := (hT.isBridge_of_adj hu).isBridgeCut_bridgeReachSet hu
  rcases p with a₁ | b₁ <;> rcases q with a₂ | b₂
  · simpa [invFun] using (e₁.symm.map_rel_iff (a := a₁) (b := a₂)).symm
  · simp only [subdividedDoubleStar_adj_inl_inr, invFun]
    constructor
    · rintro ⟨rfl, rfl⟩
      have ha : e₁.symm none = ⟨u₁, T.self_mem_bridgeReachSet u₁ u₂⟩ := by
        rw [← he₁, e₁.symm_apply_apply]
      have hb : e₂.symm none = ⟨u₂, T.self_mem_bridgeReachSet u₂ u₁⟩ := by
        rw [← he₂, e₂.symm_apply_apply]
      rw [ha, hb]; exact hu
    · intro hadj
      have hnot : (e₂.symm b₂).1 ∉ T.bridgeReachSet u₁ u₂ :=
        (mem_bridgeReachSet_compl_iff hT hu _).mp (e₂.symm b₂).2
      obtain ⟨hu1, hu2⟩ := hcut.2.2.2 hadj (e₁.symm a₁).2 hnot
      have ha : a₁ = none := by
        have : e₁.symm a₁ = ⟨u₁, T.self_mem_bridgeReachSet u₁ u₂⟩ := Subtype.ext hu1
        rw [← he₁]; exact congrArg e₁ this |>.symm ▸ (e₁.apply_symm_apply a₁).symm
      have hb : b₂ = none := by
        have : e₂.symm b₂ = ⟨u₂, T.self_mem_bridgeReachSet u₂ u₁⟩ := Subtype.ext hu2
        rw [← he₂]; exact congrArg e₂ this |>.symm ▸ (e₂.apply_symm_apply b₂).symm
      exact ⟨ha, hb⟩
  · simp only [subdividedDoubleStar_adj_inr_inl, invFun]
    constructor
    · rintro ⟨rfl, rfl⟩
      have ha : e₂.symm none = ⟨u₂, T.self_mem_bridgeReachSet u₂ u₁⟩ := by
        rw [← he₂, e₂.symm_apply_apply]
      have hb : e₁.symm none = ⟨u₁, T.self_mem_bridgeReachSet u₁ u₂⟩ := by
        rw [← he₁, e₁.symm_apply_apply]
      rw [ha, hb]; exact hu.symm
    · intro hadj
      have hnot : (e₂.symm b₁).1 ∉ T.bridgeReachSet u₁ u₂ :=
        (mem_bridgeReachSet_compl_iff hT hu _).mp (e₂.symm b₁).2
      obtain ⟨hu1, hu2⟩ := hcut.2.2.2 hadj.symm (e₁.symm a₂).2 hnot
      have ha : b₁ = none := by
        have : e₂.symm b₁ = ⟨u₂, T.self_mem_bridgeReachSet u₂ u₁⟩ := Subtype.ext hu2
        rw [← he₂]; exact congrArg e₂ this |>.symm ▸ (e₂.apply_symm_apply b₁).symm
      have hb : a₂ = none := by
        have : e₁.symm a₂ = ⟨u₁, T.self_mem_bridgeReachSet u₁ u₂⟩ := Subtype.ext hu1
        rw [← he₁]; exact congrArg e₁ this |>.symm ▸ (e₁.apply_symm_apply a₂).symm
      exact ⟨ha, hb⟩
  · simpa [invFun] using (e₂.symm.map_rel_iff (a := b₁) (b := b₂)).symm

end BranchingAndStars

end Papers.arxiv_2508_12804
