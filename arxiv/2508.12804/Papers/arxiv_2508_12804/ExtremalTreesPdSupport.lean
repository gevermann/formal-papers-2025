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

public import Papers.arxiv_2508_12804.ExtremalTreesClaims

/-!
# $P_{d+1}$-Support Claim (`claim:P_d-support-vertex`)

Formalization of Claim `claim:P_d-support-vertex` from Section 3 of Csilla Bujtás, Vesna Iršič
Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `isPathCoronaTree_of_isPathSupportVertex_succ_of_ih`: inductive step for
  `claim:P_d-support-vertex` — a finite tree $T$ of order $n \ge 2(d + 1)$ ($d \ge 2$) satisfying
  $(d + 1)\gamma_d^1(T) = n$ and having a $P_{d+1}$-support vertex belongs to $\mathcal{T}_d$
  (assuming the characterization on strictly smaller trees).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Inductive Step for Claim B (`claim:P_d-support-vertex`) -/

section ClaimPdSupport

private lemma isBridge_of_mem_cut' {V : Type*} {G : SimpleGraph V} {u v : V} (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S)
    (hcross : ∀ a ∈ S, ∀ b ∉ S, G.Adj a b → a = u ∧ b = v) :
    G.IsBridge s(u, v) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  suffices ∀ {x y : V}, (G.deleteEdges {s(u, v)}).Walk x y → (x ∈ S ↔ y ∈ S) from
    hv ((this w).mp hu)
  intro x y q
  induction q with
  | nil => exact Iff.rfl
  | @cons a b _ hstep _ ih =>
      obtain ⟨hab, hne⟩ := deleteEdges_adj.mp hstep
      have hiff : a ∈ S ↔ b ∈ S := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · simp [ha, hb]
        · obtain ⟨rfl, rfl⟩ := hcross a ha b hb hab
          exact absurd rfl hne
        · obtain ⟨rfl, rfl⟩ := hcross b hb a ha hab.symm
          exact absurd Sym2.eq_swap hne
        · simp [ha, hb]
      exact hiff.trans ih

private lemma isPathCoronaTree_of_isPathSupportVertex_succ_small {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hext : (d + 1) * T.indepDistDomNum d = Fintype.card V)
    {v u : V} (hvu : T.Adj v u) (hpu : IsAttachedPath T v u (d + 1))
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph (d + 1))
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0)
    (hcard_S' : Nat.card (T.bridgeReachSet v u) + (d + 1) = Fintype.card V)
    (hsmall : Nat.card (T.bridgeReachSet v u) = d + 1) :
    IsPathCoronaTree T d := by
  classical
  let S' := T.bridgeReachSet v u
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u
  have hsmall_fin : Fintype.card S' = d + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hsmall
  have hdist_ge : ∃ z₀ : S', d ≤ T'.dist ⟨v, T.self_mem_bridgeReachSet v u⟩ z₀ := by
    by_contra hno
    push Not at hno
    let S : Finset V := {u}
    have hind : T.IsIndepSet (S : Set V) := fun a ha b hb hne _ ↦ hne (by simp_all [S])
    have hdom : T.IsDistDominatingSet d (S : Set V) := fun z ↦ by
      refine ⟨u, Finset.mem_coe.mpr (Finset.mem_singleton_self u), ?_⟩
      rw [← (hT.connected z u).coe_dist_eq_edist, SimpleGraph.dist_comm]
      by_cases hz : z ∈ S'
      · have hlt : (T.induce S').dist ⟨v, T.self_mem_bridgeReachSet v u⟩ ⟨z, hz⟩ < d := hno ⟨z, hz⟩
        have htri := hT.connected.dist_triangle (u := u) (v := v) (w := z)
        rw [dist_eq_one_iff_adj.mpr hvu.symm, ← dist_induce_eq_of_isTree hT hT'
          ⟨v, T.self_mem_bridgeReachSet v u⟩ ⟨z, hz⟩] at htri
        exact Nat.cast_le.mpr (by omega)
      · have hzu := (mem_bridgeReachSet_compl_iff hT hvu z).mpr hz
        have hd_pair := (isAttachedPath_dist_le_and_pair hT hpu e he0).2
          ⟨u, T.self_mem_bridgeReachSet u v⟩ ⟨z, hzu⟩
        exact Nat.cast_le.mpr (hd_pair.trans (by omega))
    have h1 : T.indepDistDomNum d ≤ 1 :=
      (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans_eq
        (Finset.card_singleton u)
    nlinarith
  obtain ⟨z₀, hz₀⟩ := hdist_ge
  obtain ⟨ep, hep0⟩ := pathGraph_of_dist_ge_card_sub_one hT' hsmall_fin hz₀
  let invFun : Fin 2 ⊕ (Fin 2 × Fin d) → V
    | .inl 0 => (ep.symm ⟨0, Nat.succ_pos d⟩).1
    | .inl 1 => u
    | .inr (0, j) => (ep.symm ⟨j.val + 1, by omega⟩).1
    | .inr (1, j) => (e.symm ⟨j.val + 1, by omega⟩).1
  have hinv_inj : Function.Injective invFun := by
    have hside : ∀ (x : S') (y : T.bridgeReachSet u v), x.1 ≠ y.1 := fun x y heq ↦
      (mem_bridgeReachSet_compl_iff hT hvu y.1).mp y.2 (heq ▸ x.2)
    rintro (a | ⟨a, j⟩) (b | ⟨b, k⟩) heq
    · fin_cases a <;> fin_cases b
      · rfl
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨0, Nat.succ_pos d⟩)
          ⟨u, T.self_mem_bridgeReachSet u v⟩ heq)
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨0, Nat.succ_pos d⟩)
          ⟨u, T.self_mem_bridgeReachSet u v⟩ heq.symm)
      · rfl
    · fin_cases a <;> fin_cases b
      · dsimp only [invFun] at heq
        have h1 : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = ⟨k.val + 1, by omega⟩ := by
          simpa using congrArg ep (Subtype.ext heq)
        have hv := congrArg Fin.val h1; dsimp at hv; omega
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨0, Nat.succ_pos d⟩)
          (e.symm ⟨k.val + 1, by omega⟩) heq)
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨k.val + 1, by omega⟩)
          ⟨u, T.self_mem_bridgeReachSet u v⟩ heq.symm)
      · dsimp only [invFun] at heq
        have hsub : (⟨u, T.self_mem_bridgeReachSet u v⟩ : T.bridgeReachSet u v) =
            e.symm ⟨k.val + 1, by omega⟩ := Subtype.ext heq
        have h1 : e ⟨u, T.self_mem_bridgeReachSet u v⟩ = ⟨k.val + 1, by omega⟩ := by
          simpa using congrArg e hsub
        have hv := he0.symm.trans (congrArg Fin.val h1); dsimp at hv; omega
    · fin_cases a <;> fin_cases b
      · dsimp only [invFun] at heq
        have h1 : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.succ_pos d⟩ := by
          simpa using congrArg ep (Subtype.ext heq)
        have hv := congrArg Fin.val h1; dsimp at hv; omega
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨j.val + 1, by omega⟩)
          ⟨u, T.self_mem_bridgeReachSet u v⟩ heq)
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨0, Nat.succ_pos d⟩)
          (e.symm ⟨j.val + 1, by omega⟩) heq.symm)
      · dsimp only [invFun] at heq
        have hsub : e.symm ⟨j.val + 1, by omega⟩ =
            (⟨u, T.self_mem_bridgeReachSet u v⟩ : T.bridgeReachSet u v) := Subtype.ext heq
        have h1 : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) =
            e ⟨u, T.self_mem_bridgeReachSet u v⟩ := by
          simpa using congrArg e hsub
        have hv := (congrArg Fin.val h1).trans he0; dsimp at hv; omega
    · fin_cases a <;> fin_cases b
      · dsimp only [invFun] at heq
        have h1 : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = ⟨k.val + 1, by omega⟩ := by
          simpa using congrArg ep (Subtype.ext heq)
        have hv := congrArg Fin.val h1
        have hj := j.isLt; have hk := k.isLt; dsimp at hv
        exact congrArg (fun t ↦ Sum.inr ((0 : Fin 2), t)) (Fin.ext (by omega))
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨j.val + 1, by omega⟩)
          (e.symm ⟨k.val + 1, by omega⟩) heq)
      · dsimp only [invFun] at heq
        exact False.elim (hside (ep.symm ⟨k.val + 1, by omega⟩)
          (e.symm ⟨j.val + 1, by omega⟩) heq.symm)
      · dsimp only [invFun] at heq
        have h1 : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = ⟨k.val + 1, by omega⟩ := by
          simpa using congrArg e (Subtype.ext heq)
        have hv := congrArg Fin.val h1
        have hj := j.isLt; have hk := k.isLt; dsimp at hv
        exact congrArg (fun t ↦ Sum.inr ((1 : Fin 2), t)) (Fin.ext (by omega))
  let eqv := Equiv.ofBijective invFun ((Fintype.bijective_iff_injective_and_card invFun).mpr
    ⟨hinv_inj, by
      rw [card_pathCorona, Fintype.card_fin]
      rw [← hcard_S', hsmall]
      ring⟩)
  rw [isPathCoronaTree_iff]
  refine ⟨by omega, 2, pathGraph 2, le_rfl, isTree_pathGraph.mpr (by decide), ⟨{
    toEquiv := eqv.symm, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
  suffices h : ∀ p q : Fin 2 ⊕ (Fin 2 × Fin d),
      (pathCorona (pathGraph 2) d).Adj p q ↔ T.Adj (invFun p) (invFun q) by
    have hab := h (eqv.symm a) (eqv.symm b)
    change (pathCorona (pathGraph 2) d).Adj (eqv.symm a) (eqv.symm b) ↔ T.Adj a b
    have ha : invFun (eqv.symm a) = a := eqv.apply_symm_apply a
    have hb : invFun (eqv.symm b) = b := eqv.apply_symm_apply b
    rwa [ha, hb] at hab
  intro p q
  have hcut := (hT.isBridge_of_adj hvu).isBridgeCut_bridgeReachSet hvu
  have hcross : ∀ (x : S') (y : T.bridgeReachSet u v), T.Adj x.1 y.1 ↔ x.1 = v ∧ y.1 = u :=
    fun x y ↦ ⟨fun hxy ↦ hcut.2.2.2 hxy x.2 ((mem_bridgeReachSet_compl_iff hT hvu y.1).mp y.2),
      fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; exact hvu⟩
  have he_u : e.symm ⟨0, Nat.succ_pos d⟩ = ⟨u, T.self_mem_bridgeReachSet u v⟩ := by
    apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext he0.symm
  have hep_v : ep.symm ⟨0, Nat.succ_pos d⟩ = ⟨v, T.self_mem_bridgeReachSet v u⟩ := by
    apply ep.injective; rw [ep.apply_symm_apply]; exact hep0.symm
  have hne_v : ∀ j : Fin d, (ep.symm ⟨j.val + 1, by omega⟩).1 ≠ v := fun j h ↦ by
    have h1 : ep.symm ⟨j.val + 1, by omega⟩ = ep.symm ⟨0, Nat.succ_pos d⟩ := by
      rw [hep_v]; exact Subtype.ext h
    have hv := congrArg Fin.val (ep.symm.injective h1); dsimp at hv; omega
  have hne_u : ∀ k : Fin d, (e.symm ⟨k.val + 1, by omega⟩).1 ≠ u := fun k h ↦ by
    have h1 : e.symm ⟨k.val + 1, by omega⟩ = e.symm ⟨0, Nat.succ_pos d⟩ := by
      rw [he_u]; exact Subtype.ext h
    have hu := congrArg Fin.val (e.symm.injective h1); dsimp at hu; omega
  rcases p with a | ⟨a, j⟩ <;> rcases q with b | ⟨b, k⟩
  · fin_cases a <;> fin_cases b
    · simp [invFun]
    · dsimp only [invFun]
      rw [congrArg Subtype.val hep_v]
      exact iff_of_true (by simp [pathGraph_adj]) hvu
    · dsimp only [invFun]
      rw [congrArg Subtype.val hep_v]
      exact iff_of_true (by simp [pathGraph_adj]) hvu.symm
    · simp [invFun]
  · fin_cases a <;> fin_cases b
    · dsimp only [invFun]
      rw [pathCorona_adj_inl_inr]
      change (0 : Fin 2) = 0 ∧ k.val = 0 ↔
        T'.Adj (ep.symm ⟨0, Nat.succ_pos d⟩) (ep.symm ⟨k.val + 1, by omega⟩)
      rw [ep.symm.map_rel_iff, pathGraph_adj]
      simp only [true_and, zero_add]
      have hk := k.isLt; omega
    · dsimp only [invFun]
      rw [pathCorona_adj_inl_inr, hcross (ep.symm ⟨0, Nat.succ_pos d⟩) (e.symm ⟨k.val + 1, _⟩)]
      exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u k)⟩
    · dsimp only [invFun]
      rw [pathCorona_adj_inl_inr, T.adj_comm,
        hcross (ep.symm ⟨k.val + 1, _⟩) ⟨u, T.self_mem_bridgeReachSet u v⟩]
      exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨hv, _⟩ ↦ absurd hv (hne_v k)⟩
    · dsimp only [invFun]
      rw [pathCorona_adj_inl_inr]
      change (1 : Fin 2) = 1 ∧ k.val = 0 ↔ (T.induce (T.bridgeReachSet u v)).Adj
        ⟨u, T.self_mem_bridgeReachSet u v⟩ (e.symm ⟨k.val + 1, by omega⟩)
      rw [← he_u, e.symm.map_rel_iff, pathGraph_adj]
      simp only [true_and, zero_add]
      have hk := k.isLt; omega
  · fin_cases a <;> fin_cases b
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inl]
      change (0 : Fin 2) = 0 ∧ j.val = 0 ↔
        T'.Adj (ep.symm ⟨j.val + 1, by omega⟩) (ep.symm ⟨0, Nat.succ_pos d⟩)
      rw [ep.symm.map_rel_iff, pathGraph_adj]
      simp only [true_and, zero_add]
      have hj := j.isLt; omega
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inl,
        hcross (ep.symm ⟨j.val + 1, _⟩) ⟨u, T.self_mem_bridgeReachSet u v⟩]
      exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨hv, _⟩ ↦ absurd hv (hne_v j)⟩
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inl, T.adj_comm,
        hcross (ep.symm ⟨0, Nat.succ_pos d⟩) (e.symm ⟨j.val + 1, _⟩)]
      exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u j)⟩
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inl]
      change (1 : Fin 2) = 1 ∧ j.val = 0 ↔ (T.induce (T.bridgeReachSet u v)).Adj
        (e.symm ⟨j.val + 1, by omega⟩) ⟨u, T.self_mem_bridgeReachSet u v⟩
      rw [← he_u, e.symm.map_rel_iff, pathGraph_adj]
      simp only [true_and, zero_add]
      have hj := j.isLt; omega
  · fin_cases a <;> fin_cases b
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inr]
      change (0 : Fin 2) = 0 ∧ (pathGraph d).Adj j k ↔
        T'.Adj (ep.symm ⟨j.val + 1, by omega⟩) (ep.symm ⟨k.val + 1, by omega⟩)
      rw [ep.symm.map_rel_iff, pathGraph_adj, pathGraph_adj]
      simp only [true_and]
      have hj := j.isLt; have hk := k.isLt; omega
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inr, hcross (ep.symm ⟨j.val + 1, _⟩) (e.symm ⟨k.val + 1, _⟩)]
      exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u k)⟩
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inr, T.adj_comm,
        hcross (ep.symm ⟨k.val + 1, _⟩) (e.symm ⟨j.val + 1, _⟩)]
      exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u j)⟩
    · dsimp only [invFun]
      rw [pathCorona_adj_inr_inr]
      change (1 : Fin 2) = 1 ∧ (pathGraph d).Adj j k ↔ (T.induce (T.bridgeReachSet u v)).Adj
        (e.symm ⟨j.val + 1, by omega⟩) (e.symm ⟨k.val + 1, by omega⟩)
      rw [e.symm.map_rel_iff, pathGraph_adj, pathGraph_adj]
      simp only [true_and]
      have hj := j.isLt; have hk := k.isLt; omega

private lemma isPathCoronaTree_of_isPathSupportVertex_succ_inl {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d m : ℕ} (hd_pos : 1 ≤ d) (hm : 2 ≤ m)
    {H : SimpleGraph (Fin m)} (hHtree : H.IsTree)
    {v u : V} (hvu : T.Adj v u)
    (e : T.induce (T.bridgeReachSet u v) ≃g pathGraph (d + 1))
    (he0 : (e ⟨u, T.self_mem_bridgeReachSet u v⟩).val = 0)
    (e' : T.induce (T.bridgeReachSet v u) ≃g pathCorona H d)
    (hcard_S' : Nat.card (T.bridgeReachSet v u) + (d + 1) = Fintype.card V)
    {w : Fin m} (h_ev : e' ⟨v, T.self_mem_bridgeReachSet v u⟩ = .inl w) :
    IsPathCoronaTree T d := by
  classical
  let S' := T.bridgeReachSet v u
  have : Fintype S' := Fintype.ofFinite S'
  let H' : SimpleGraph (Option (Fin m)) :=
    { Adj := fun x y ↦ match x, y with
        | none, none => False
        | none, some b => b = w
        | some a, none => a = w
        | some a, some b => H.Adj a b
      symm.symm := fun x y h ↦ by
        rcases x with _ | a <;> rcases y with _ | b <;> simp_all [adj_comm]
      loopless.irrefl := fun x h ↦ by rcases x with _ | a <;> simp_all }
  have hH'_tree : H'.IsTree := by
    have hreach : ∀ x : Option (Fin m), H'.Reachable x (some w) := by
      rintro (_ | a)
      · exact Adj.reachable rfl
      · exact (hHtree.connected a w).map ⟨some, fun h ↦ h⟩
    refine ⟨(connected_iff _).mpr ⟨fun x y ↦ (hreach x).trans (hreach y).symm, ⟨none⟩⟩, ?_⟩
    rw [isAcyclic_iff_forall_adj_isBridge]
    rintro (_ | a) (_ | b) hadj
    · exact False.elim hadj
    · have hbw : b = w := hadj
      exact isBridge_of_mem_cut' {none} rfl (by simp) fun x hx y hy hxy ↦ by
        rcases x with _ | a' <;> rcases y with _ | b'
        · exact absurd rfl hy
        · change b' = w at hxy; exact ⟨rfl, congrArg some (hxy.trans hbw.symm)⟩
        · cases hx
        · cases hx
    · have haw : a = w := hadj
      rw [Sym2.eq_swap]
      exact isBridge_of_mem_cut' {none} rfl (by simp) fun x hx y hy hxy ↦ by
        rcases x with _ | a' <;> rcases y with _ | b'
        · exact absurd rfl hy
        · change b' = w at hxy; exact ⟨rfl, congrArg some (hxy.trans haw.symm)⟩
        · cases hx
        · cases hx
    · have hbr := isAcyclic_iff_forall_adj_isBridge.mp hHtree.isAcyclic hadj
      rw [isBridge_iff]; rintro ⟨q⟩; apply (isBridge_iff.mp hbr)
      suffices ∀ {x y : Option (Fin m)} (r : (H'.deleteEdges {s(some a, some b)}).Walk x y),
          (H.deleteEdges {s(a, b)}).Reachable (Option.elim x w id) (Option.elim y w id) from this q
      intro x y r
      induction r with
      | nil => exact .refl _
      | @cons p₁ p₂ _ hstep _ ih =>
          obtain ⟨hadj', hne'⟩ := deleteEdges_adj.mp hstep
          rcases p₁ with _ | a₁ <;> rcases p₂ with _ | a₂
          · exact False.elim hadj'
          · obtain rfl : a₂ = w := hadj'; exact ih
          · obtain rfl : a₁ = w := hadj'; exact ih
          · have hne'' : s(a₁, a₂) ∉ ({s(a, b)} : Set (Sym2 (Fin m))) := fun heq ↦ hne' <| by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            have hstep' : (H.deleteEdges {s(a, b)}).Adj a₁ a₂ :=
              deleteEdges_adj.mpr ⟨hadj', hne''⟩
            exact (Adj.reachable hstep').trans ih
  let φ : Option (Fin m) ≃ Fin (m + 1) :=
    (Fintype.equivFin (Option (Fin m))).trans (finCongr (by simp))
  let H_fin : SimpleGraph (Fin (m + 1)) := H'.comap φ.symm
  have hφ : H' ≃g H_fin := { toEquiv := φ, map_rel_iff' := fun {a b} ↦ by simp [H_fin] }
  let invFun : Option (Fin m) ⊕ (Option (Fin m) × Fin d) → V
    | .inl none => u
    | .inl (some a) => (e'.symm (.inl a)).1
    | .inr (none, j) => (e.symm ⟨j.val + 1, by omega⟩).1
    | .inr (some a, j) => (e'.symm (.inr (a, j))).1
  have hinv_inj : Function.Injective invFun := by
    have hside : ∀ (x : S') (y : T.bridgeReachSet u v), x.1 ≠ y.1 := fun x y heq ↦
      (mem_bridgeReachSet_compl_iff hT hvu y.1).mp y.2 (heq ▸ x.2)
    rintro ((_ | a) | ⟨(_ | a), j⟩) ((_ | b) | ⟨(_ | b), k⟩) heq
    · rfl
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inl b)) ⟨u, T.self_mem_bridgeReachSet u v⟩ heq.symm)
    · dsimp only [invFun] at heq
      have hsub : (⟨u, T.self_mem_bridgeReachSet u v⟩ : T.bridgeReachSet u v) =
          e.symm ⟨k.val + 1, by omega⟩ := Subtype.ext heq
      have h1 : e ⟨u, T.self_mem_bridgeReachSet u v⟩ = ⟨k.val + 1, by omega⟩ := by
        simpa using congrArg e hsub
      have hv := he0.symm.trans (congrArg Fin.val h1); dsimp at hv; omega
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inr (b, k))) ⟨u, T.self_mem_bridgeReachSet u v⟩ heq.symm)
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inl a)) ⟨u, T.self_mem_bridgeReachSet u v⟩ heq)
    · dsimp only [invFun] at heq
      cases e'.symm.injective (Subtype.ext heq); rfl
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inl a)) (e.symm ⟨k.val + 1, by omega⟩) heq)
    · dsimp only [invFun] at heq
      cases e'.symm.injective (Subtype.ext heq)
    · dsimp only [invFun] at heq
      have hsub : e.symm ⟨j.val + 1, by omega⟩ =
          (⟨u, T.self_mem_bridgeReachSet u v⟩ : T.bridgeReachSet u v) := Subtype.ext heq
      have h1 : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) =
          e ⟨u, T.self_mem_bridgeReachSet u v⟩ := by
        simpa using congrArg e hsub
      have hv := (congrArg Fin.val h1).trans he0; dsimp at hv; omega
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inl b)) (e.symm ⟨j.val + 1, by omega⟩) heq.symm)
    · dsimp only [invFun] at heq
      have h1 : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = ⟨k.val + 1, by omega⟩ := by
        simpa using congrArg e (Subtype.ext heq)
      have hv := congrArg Fin.val h1
      have hj := j.isLt; have hk := k.isLt; dsimp at hv
      exact congrArg (fun t ↦ Sum.inr (none, t)) (Fin.ext (by omega))
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inr (b, k))) (e.symm ⟨j.val + 1, by omega⟩) heq.symm)
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inr (a, j))) ⟨u, T.self_mem_bridgeReachSet u v⟩ heq)
    · dsimp only [invFun] at heq
      cases e'.symm.injective (Subtype.ext heq)
    · dsimp only [invFun] at heq
      exact False.elim (hside (e'.symm (.inr (a, j))) (e.symm ⟨k.val + 1, by omega⟩) heq)
    · dsimp only [invFun] at heq
      cases e'.symm.injective (Subtype.ext heq); rfl
  let eqv := Equiv.ofBijective invFun ((Fintype.bijective_iff_injective_and_card invFun).mpr
    ⟨hinv_inj, by
      have hc_S' : Fintype.card S' = m * (d + 1) := by
        have h := Fintype.card_congr e'.toEquiv
        rw [card_pathCorona, Fintype.card_fin] at h; linarith
      rw [Nat.card_eq_fintype_card] at hcard_S'
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      nlinarith⟩)
  let iso_H : T ≃g pathCorona H' d :=
    { toEquiv := eqv.symm
      map_rel_iff' := fun {x y} ↦ by
        suffices h : ∀ p q : Option (Fin m) ⊕ (Option (Fin m) × Fin d),
            (pathCorona H' d).Adj p q ↔ T.Adj (invFun p) (invFun q) by
          have hxy := h (eqv.symm x) (eqv.symm y)
          change (pathCorona H' d).Adj (eqv.symm x) (eqv.symm y) ↔ T.Adj x y
          have hx : invFun (eqv.symm x) = x := eqv.apply_symm_apply x
          have hy : invFun (eqv.symm y) = y := eqv.apply_symm_apply y
          rwa [hx, hy] at hxy
        intro p q
        have hcut := (hT.isBridge_of_adj hvu).isBridgeCut_bridgeReachSet hvu
        have hcross : ∀ (a : S') (b : T.bridgeReachSet u v),
            T.Adj a.1 b.1 ↔ a.1 = v ∧ b.1 = u := fun a b ↦
          ⟨fun h ↦ hcut.2.2.2 h a.2 ((mem_bridgeReachSet_compl_iff hT hvu b.1).mp b.2),
            fun ⟨ha, hb⟩ ↦ by rw [ha, hb]; exact hvu⟩
        have he_u : e.symm ⟨0, Nat.succ_pos d⟩ = ⟨u, T.self_mem_bridgeReachSet u v⟩ := by
          apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext he0.symm
        have hv_eq : e'.symm (.inl w) = ⟨v, T.self_mem_bridgeReachSet v u⟩ := by
          apply e'.injective; rw [e'.apply_symm_apply, h_ev]
        have hne_u : ∀ j : Fin d, (e.symm ⟨j.val + 1, by omega⟩).1 ≠ u := fun j h ↦ by
          have h1 : e.symm ⟨j.val + 1, by omega⟩ = e.symm ⟨0, Nat.succ_pos d⟩ := by
            rw [he_u]; exact Subtype.ext h
          have hjv := congrArg Fin.val (e.symm.injective h1); dsimp at hjv; omega
        have hne_v : ∀ a k, (e'.symm (.inr (a, k))).1 ≠ v := fun a k h ↦ by
          have h1 : e'.symm (.inr (a, k)) = e'.symm (.inl w) := by
            rw [hv_eq]; exact Subtype.ext h
          cases e'.symm.injective h1
        rcases p with (_ | a) | ⟨(_ | a), j⟩ <;> rcases q with (_ | b) | ⟨(_ | b), k⟩
        · simp [invFun]
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inl, T.adj_comm,
            hcross (e'.symm (.inl b)) ⟨u, T.self_mem_bridgeReachSet u v⟩]
          change b = w ↔ (e'.symm (.inl b)).1 = v ∧ u = u
          refine ⟨fun hwb ↦ ⟨by subst hwb; exact congrArg Subtype.val hv_eq, rfl⟩,
            fun ⟨hvb, _⟩ ↦ ?_⟩
          have h1 : e'.symm (.inl b) = e'.symm (.inl w) := by
            rw [hv_eq]; exact Subtype.ext hvb
          cases e'.symm.injective h1; rfl
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inr]
          change _ ↔ (T.induce (T.bridgeReachSet u v)).Adj
            ⟨u, T.self_mem_bridgeReachSet u v⟩ (e.symm ⟨k.val + 1, _⟩)
          rw [← he_u, e.symm.map_rel_iff, pathGraph_adj]
          simp only [true_and, zero_add]
          have hk := k.isLt; omega
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inr, T.adj_comm,
            hcross (e'.symm (.inr (b, k))) ⟨u, T.self_mem_bridgeReachSet u v⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨hv, _⟩ ↦ absurd hv (hne_v b k)⟩
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inl,
            hcross (e'.symm (.inl a)) ⟨u, T.self_mem_bridgeReachSet u v⟩]
          change a = w ↔ (e'.symm (.inl a)).1 = v ∧ u = u
          refine ⟨fun haw ↦ ⟨by subst haw; exact congrArg Subtype.val hv_eq, rfl⟩,
            fun ⟨hva, _⟩ ↦ ?_⟩
          have h1 : e'.symm (.inl a) = e'.symm (.inl w) := by
            rw [hv_eq]; exact Subtype.ext hva
          cases e'.symm.injective h1; rfl
        · dsimp only [invFun]
          change (pathCorona H' d).Adj (.inl (some a)) (.inl (some b)) ↔
            (T.induce S').Adj (e'.symm (.inl a)) (e'.symm (.inl b))
          rw [e'.symm.map_rel_iff, pathCorona_adj_inl_inl, pathCorona_adj_inl_inl]
        · dsimp only [invFun]
          rw [pathCorona_adj_inl_inr,
            hcross (e'.symm (.inl a)) (e.symm ⟨k.val + 1, _⟩)]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u k)⟩
        · dsimp only [invFun]
          change (pathCorona H' d).Adj (.inl (some a)) (.inr (some b, k)) ↔
            (T.induce S').Adj (e'.symm (.inl a)) (e'.symm (.inr (b, k)))
          rw [e'.symm.map_rel_iff]; simp
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inl]
          change _ ↔ (T.induce (T.bridgeReachSet u v)).Adj
            (e.symm ⟨j.val + 1, _⟩) ⟨u, T.self_mem_bridgeReachSet u v⟩
          rw [← he_u, e.symm.map_rel_iff, pathGraph_adj]
          simp only [true_and, zero_add]
          have hj := j.isLt; omega
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inl, T.adj_comm,
            hcross (e'.symm (.inl b)) (e.symm ⟨j.val + 1, _⟩)]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u j)⟩
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inr]
          change _ ↔ (T.induce (T.bridgeReachSet u v)).Adj
            (e.symm ⟨j.val + 1, _⟩) (e.symm ⟨k.val + 1, _⟩)
          rw [e.symm.map_rel_iff, pathGraph_adj, pathGraph_adj]
          simp only [true_and]; have hj := j.isLt; have hk := k.isLt; omega
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inr, T.adj_comm,
            hcross (e'.symm (.inr (b, k))) (e.symm ⟨j.val + 1, _⟩)]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u j)⟩
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inl,
            hcross (e'.symm (.inr (a, j))) ⟨u, T.self_mem_bridgeReachSet u v⟩]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨hv, _⟩ ↦ absurd hv (hne_v a j)⟩
        · dsimp only [invFun]
          change (pathCorona H' d).Adj (.inr (some a, j)) (.inl (some b)) ↔
            (T.induce S').Adj (e'.symm (.inr (a, j))) (e'.symm (.inl b))
          rw [e'.symm.map_rel_iff]; simp
        · dsimp only [invFun]
          rw [pathCorona_adj_inr_inr,
            hcross (e'.symm (.inr (a, j))) (e.symm ⟨k.val + 1, _⟩)]
          exact ⟨fun ⟨h, _⟩ ↦ (by cases h), fun ⟨_, hu⟩ ↦ absurd hu (hne_u k)⟩
        · dsimp only [invFun]
          change (pathCorona H' d).Adj (.inr (some a, j)) (.inr (some b, k)) ↔
            (T.induce S').Adj (e'.symm (.inr (a, j))) (e'.symm (.inr (b, k)))
          rw [e'.symm.map_rel_iff]; simp }
  rw [isPathCoronaTree_iff]
  exact ⟨hd_pos, m + 1, H_fin, by omega, hφ.isTree_iff.mp hH'_tree,
    ⟨iso_H.trans (pathCoronaCongr hφ d)⟩⟩

/-- **Inductive step for Claim B (`claim:P_d-support-vertex`)**: if $d \ge 2$, $T$ is a finite
tree of order $n \ge 2(d + 1)$ with $(d + 1)\gamma_d^1(T) = n$, $T$ has a $P_{d+1}$-support vertex,
and every strictly smaller extremal tree has order $d + 1$ or lies in $\mathcal{T}_d$, then
$T \in \mathcal{T}_d$. -/
theorem isPathCoronaTree_of_isPathSupportVertex_succ_of_ih.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hn : 2 * (d + 1) ≤ Fintype.card V) (hext : (d + 1) * T.indepDistDomNum d = Fintype.card V)
    (ih : ∀ {W : Type u} [Fintype W] {T' : SimpleGraph W},
      T'.IsTree → Fintype.card W < Fintype.card V →
      (d + 1) * T'.indepDistDomNum d = Fintype.card W →
      Fintype.card W = d + 1 ∨ IsPathCoronaTree T' d)
    {v : V} (hp : IsPathSupportVertex T (d + 1) v) :
    IsPathCoronaTree T d := by
  classical
  obtain ⟨u, hpu⟩ := (isPathSupportVertex_iff _ _ _).mp hp
  obtain ⟨_, hvu, ⟨e, he0⟩⟩ := (isAttachedPath_iff _ _ _ _).mp hpu
  let S' := T.bridgeReachSet v u
  have : Fintype S' := Fintype.ofFinite S'
  let T' := T.induce S'
  have hT' : T'.IsTree := hT.isTree_induce_bridgeReachSet v u
  have hc_u := card_bridgeReachSet_of_isAttachedPath hpu
  have hsum := card_bridgeReachSet_compl_eq hT hvu.symm
  have hnc_u : (T.bridgeReachSet u v).ncard = d + 1 := by rw [← Nat.card_coe_set_eq]; exact hc_u
  have hcard_nat : Nat.card (T.bridgeReachSet v u) + (d + 1) = Fintype.card V := by
    rw [hnc_u] at hsum; exact hsum
  have hcard_eq : Nat.card (T.bridgeReachSet v u) = Fintype.card S' := Nat.card_eq_fintype_card
  have hcard_S' : Fintype.card S' + (d + 1) = Fintype.card V := by omega
  have hle_T := indepDistDomNum_le_delete_attachedPath_succ_add_one hT (by omega) hpu
  have hS'_ge : d + 1 ≤ Fintype.card S' := by omega
  have hS'_lt : Fintype.card S' < Fintype.card V := by omega
  have hbip := indepDistDomNum_le_of_connected_isBipartite (by omega : 1 ≤ d)
    hT'.connected hT'.isBipartite hS'_ge
  have hext' : (d + 1) * T'.indepDistDomNum d = Fintype.card S' := by nlinarith
  have hih := ih hT' hS'_lt hext'
  rw [isPathCoronaTree_iff] at hih
  rcases hih with hsmall | ⟨_, m, H, hm, hHtree, ⟨e'⟩⟩
  · exact isPathCoronaTree_of_isPathSupportVertex_succ_small hT hd hext hvu hpu e he0 hcard_nat
      (hcard_eq.trans hsmall)
  · cases h_ev : e' ⟨v, T.self_mem_bridgeReachSet v u⟩ with
    | inl w =>
        exact isPathCoronaTree_of_isPathSupportVertex_succ_inl hT (by omega) hm hHtree hvu e he0
          e' hcard_nat h_ev
    | inr wj =>
        rcases wj with ⟨w, j⟩
        let w₀ : Fin m := if w = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hw₀_ne : w ≠ w₀ := by
          dsimp [w₀]; split_ifs with hw0
          · intro h; have := congrArg Fin.val h; rw [hw0] at this; simp at this
          · exact hw0
        obtain ⟨q_H⟩ := hHtree.connected w w₀
        obtain ⟨x, hwx⟩ : ∃ x : Fin m, H.Adj w x := by
          have hwalk : ∀ a b : Fin m, a ≠ b → H.Walk a b → ∃ c, H.Adj a c := by
            intro a b hne q
            cases q with
            | nil => exact absurd rfl hne
            | cons hadj _ => exact ⟨_, hadj⟩
          exact hwalk w w₀ hw₀_ne q_H
        have hwx_ne : w ≠ x := hwx.ne
        let last_d : Fin d := ⟨d - 1, by omega⟩
        let rest : Finset (Fin m) := (Finset.univ.erase w).erase x
        let D : Finset V := insert u (insert (e'.symm (.inl x)).1
          (rest.image fun z ↦ (e'.symm (.inr (z, last_d))).1))
        have hcut := (hT.isBridge_of_adj hvu).isBridgeCut_bridgeReachSet hvu
        have hv_eq : e'.symm (.inr (w, j)) = ⟨v, T.self_mem_bridgeReachSet v u⟩ := by
          apply e'.injective; rw [e'.apply_symm_apply, h_ev]
        have hind : T.IsIndepSet (D : Set V) := by
          rintro a ha b hb hne_ab hadj
          simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
            Finset.mem_coe, D] at ha hb
          have hu_no_x : ¬ T.Adj u (e'.symm (.inl x)).1 := fun h ↦ by
            obtain ⟨hxv, _⟩ := hcut.2.2.2 h.symm (e'.symm (.inl x)).2
              (not_mem_bridgeReachSet_right hT hvu)
            have h1 : e'.symm (.inl x) = e'.symm (.inr (w, j)) := by
              rw [hv_eq]; exact Subtype.ext hxv
            cases e'.symm.injective h1
          have hu_no_z : ∀ z ∈ rest, ¬ T.Adj u (e'.symm (.inr (z, last_d))).1 := fun z hz h ↦ by
            obtain ⟨hzv, _⟩ := hcut.2.2.2 h.symm (e'.symm (.inr (z, last_d))).2
              (not_mem_bridgeReachSet_right hT hvu)
            have h1 : e'.symm (.inr (z, last_d)) = e'.symm (.inr (w, j)) := by
              rw [hv_eq]; exact Subtype.ext hzv
            have hzw : z = w := (Prod.ext_iff.mp (Sum.inr.inj (e'.symm.injective h1))).1
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 hzw
          have hx_no_z : ∀ z ∈ rest,
              ¬ T.Adj (e'.symm (.inl x)).1 (e'.symm (.inr (z, last_d))).1 := fun z hz h ↦ by
            have h1 : (pathCorona H d).Adj (.inl x) (.inr (z, last_d)) :=
              (e'.symm.map_rel_iff).mp h
            rw [pathCorona_adj_inl_inr] at h1
            have : d - 1 = 0 := h1.2
            omega
          have hz_no_z : ∀ z₁ ∈ rest, ∀ z₂ ∈ rest, z₁ ≠ z₂ →
              ¬ T.Adj (e'.symm (.inr (z₁, last_d))).1 (e'.symm (.inr (z₂, last_d))).1 :=
            fun z₁ _ z₂ _ hne_z h ↦ by
              have h1 : (pathCorona H d).Adj (.inr (z₁, last_d)) (.inr (z₂, last_d)) :=
                (e'.symm.map_rel_iff).mp h
              rw [pathCorona_adj_inr_inr] at h1
              exact hne_z h1.1
          rcases ha with rfl | rfl | ⟨z₁, hz₁, rfl⟩ <;> rcases hb with rfl | rfl | ⟨z₂, hz₂, rfl⟩
          · exact hne_ab rfl
          · exact hu_no_x hadj
          · exact hu_no_z z₂ hz₂ hadj
          · exact hu_no_x hadj.symm
          · exact hne_ab rfl
          · exact hx_no_z z₂ hz₂ hadj
          · exact hu_no_z z₁ hz₁ hadj.symm
          · exact hx_no_z z₁ hz₁ hadj.symm
          · exact hz_no_z z₁ hz₁ z₂ hz₂ (fun h ↦ hne_ab (by subst h; rfl)) hadj
        have hdom : T.IsDistDominatingSet d (D : Set V) := fun y ↦ by
          by_cases hy : y ∈ S'
          · cases h_ey : e' ⟨y, hy⟩ with
            | inl z =>
                by_cases hzw : z = w
                · subst hzw
                  refine ⟨(e'.symm (.inl x)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                    (Finset.mem_insert_self _ _)), ?_⟩
                  have hadj_yx : T.Adj y (e'.symm (.inl x)).1 := by
                    have h1 : (pathCorona H d).Adj (e' ⟨y, hy⟩) (e' (e'.symm (.inl x))) := by
                      rw [h_ey, e'.apply_symm_apply]; exact pathCorona_adj_inl_inl.mpr hwx
                    exact (e'.map_rel_iff).mp h1
                  exact (edist_eq_one_iff_adj.mpr hadj_yx).le.trans (Nat.cast_le.mpr (by omega))
                · by_cases hzx : z = x
                  · subst hzx
                    refine ⟨(e'.symm (.inl z)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                      (Finset.mem_insert_self _ _)), ?_⟩
                    have h1 : (e'.symm (.inl z)).1 = y :=
                      congrArg Subtype.val (e'.symm_apply_eq.mpr h_ey.symm)
                    rw [h1]; simp
                  · have hz_rest : z ∈ rest :=
                      Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩⟩
                    refine ⟨(e'.symm (.inr (z, last_d))).1, Finset.mem_coe.mpr
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_image_of_mem _ hz_rest))), ?_⟩
                    rw [← edist_induce_eq_of_isTree hT hT' ⟨y, hy⟩ (e'.symm (.inr (z, last_d))),
                      ← e'.edist_eq, h_ey, RelIso.apply_symm_apply]
                    exact pathCorona_edist_inl_inr H (by omega) z last_d
            | inr zk =>
                rcases zk with ⟨z, k⟩
                by_cases hzw : z = w
                · subst hzw
                  refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
                  have htr : T.edist y v ≤ ((d - 1 : ℕ) : ℕ∞) := by
                    rw [← edist_induce_eq_of_isTree hT hT' ⟨y, hy⟩
                        ⟨v, T.self_mem_bridgeReachSet v u⟩,
                      ← e'.edist_eq, h_ey, h_ev]
                    exact pathCorona_edist_inr_inr H z k j
                  have hstep : T.edist v u ≤ 1 := (edist_eq_one_iff_adj.mpr hvu).le
                  calc T.edist y u ≤ T.edist y v + T.edist v u := T.edist_triangle
                    _ ≤ ((d - 1 : ℕ) : ℕ∞) + 1 := add_le_add htr hstep
                    _ = (d : ℕ∞) := by norm_cast; omega
                · by_cases hzx : z = x
                  · subst hzx
                    refine ⟨(e'.symm (.inl z)).1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                      (Finset.mem_insert_self _ _)), ?_⟩
                    rw [← edist_induce_eq_of_isTree hT hT' ⟨y, hy⟩ (e'.symm (.inl z)),
                      ← e'.edist_eq, h_ey, RelIso.apply_symm_apply, SimpleGraph.edist_comm]
                    exact pathCorona_edist_inl_inr H (by omega) z k
                  · have hz_rest : z ∈ rest :=
                      Finset.mem_erase.mpr ⟨hzx, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩⟩
                    refine ⟨(e'.symm (.inr (z, last_d))).1, Finset.mem_coe.mpr
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_image_of_mem _ hz_rest))), ?_⟩
                    rw [← edist_induce_eq_of_isTree hT hT' ⟨y, hy⟩ (e'.symm (.inr (z, last_d))),
                      ← e'.edist_eq, h_ey, RelIso.apply_symm_apply]
                    exact (pathCorona_edist_inr_inr H z k last_d).trans (Nat.cast_le.mpr (by omega))
          · have hyu := (mem_bridgeReachSet_compl_iff hT hvu y).mpr hy
            refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rw [← (hT.connected y u).coe_dist_eq_edist]
            exact Nat.cast_le.mpr ((isAttachedPath_dist_le_and_pair hT hpu e he0).2
              ⟨y, hyu⟩ ⟨u, T.self_mem_bridgeReachSet u v⟩ |>.trans (by omega))
        have hD_card : D.card ≤ m := by
          have hr_card : rest.card = m - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwx_ne.symm, Finset.mem_univ x⟩),
              Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
            omega
          calc D.card ≤ (insert (e'.symm (.inl x)).1
                (rest.image fun z ↦ (e'.symm (.inr (z, last_d))).1)).card + 1 :=
                  Finset.card_insert_le _ _
            _ ≤ ((rest.image fun z ↦ (e'.symm (.inr (z, last_d))).1).card + 1) + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ rest.card + 2 :=
                  Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le 1) 1
            _ = m := by omega
        have hcard_S'_m : Fintype.card S' = m * (d + 1) := by
          have h := Fintype.card_congr e'.toEquiv
          rw [card_pathCorona, Fintype.card_fin] at h; linarith
        have hle_D : T.indepDistDomNum d ≤ m :=
          (indepDistDomNum_le_of_isIndepDistDominatingSet ⟨hind, hdom⟩).trans hD_card
        nlinarith

end ClaimPdSupport

end Papers.arxiv_2508_12804
