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
public import Papers.arxiv_2508_21749.RootedDefs
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Papers.arxiv_2508_21749.RootedAugment
import Papers.arxiv_2508_21749.RootedTreeEquiv
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Unrooted-Rooted Tree Bijection and Trivial Unrooted Network

Establishes two structural results on unrooted binary phylogenetic networks and trees:
1. **Unrooted-to-rooted bijection & enumeration** (`unrootedTreeEquivRootedTree`,
   `card_unrootedTree`): deleting leaf `m` and rooting at its neighbor gives
   `UnrootedTree m ≃ RootedTree (m - 1)` for `m ≥ 2`, hence `|UnrootedTree m| = (2 * m - 5)‼`.
2. **Trivial unrooted network** (`trivialUnrootedNetwork_exists`): for `n ≥ 3`, `t ≥ 1`, any `≤ t`
   unrooted trees on `n` leaves are displayed by an unrooted network with `(t - 1) * n`
   reticulations.

Main declarations: `toRootedTreeOfUnrooted`, `ofRootedTreeToUnrooted`, `unrootedToRootedTree`,
`rootedToUnrootedTree`, `unrootedTreeEquivRootedTree`, `card_unrootedTree`,
`displays_ofRootedTreeToUnrooted`, `trivialUnrootedNetwork_exists`.

Source: `main.tex` (`arXiv:2508.21749v3`), Section 1 (`230-239`)
and Section 4 (`969-982`).
-/

public section

open Finset Function Relation SimpleGraph

namespace Papers.arxiv_2508_21749

/-! ### 1. General Walk, Digraph, and Graph Helpers -/

section Helpers

private lemma simpleGraphIso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) : H.dist (φ u) (φ v) = G.dist u v := by
  rw [SimpleGraph.dist, SimpleGraph.dist, φ.edist_eq]

private lemma card_filter_option {W : Type*} [Fintype W] (P : Option W → Prop) [DecidablePred P] :
    #{x : Option W | P x} = (if P none then 1 else 0) + #{w : W | P (some w)} := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let e : {x : Option W // P x} ≃ ({u : Unit // P none} ⊕ {w : W // P (some w)}) :=
    ⟨fun ⟨x, hx⟩ ↦ match x with | none => .inl ⟨(), hx⟩ | some w => .inr ⟨w, hx⟩,
     fun | .inl ⟨_, h⟩ => ⟨none, h⟩ | .inr ⟨w, h⟩ => ⟨some w, h⟩,
     fun ⟨x, _⟩ ↦ by cases x <;> rfl, fun | .inl ⟨⟨⟩, _⟩ => rfl | .inr ⟨_, _⟩ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_subtype]; congr 1
  by_cases hp : P none <;> simp [hp]

private lemma reachable_from_root {m : ℕ} {W : Type*} [Fintype W] (R : RawRootedNetwork m W)
    (v : W) : ReflTransGen R.adj.Adj R.root v := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp R.acyclic
  refine (Nat.strong_induction_on (motive := fun k ↦ ∀ w, (σ w).1 = k →
      ReflTransGen R.adj.Adj R.root w) (σ v).1 fun _ ih w _ ↦ ?_) v rfl
  by_cases hwr : w = R.root; · exact hwr ▸ .refl
  · obtain ⟨u, hu⟩ := Digraph.inDegree_pos_iff.mp <| Nat.pos_of_ne_zero
      (mt R.isSource_iff_inDegree_zero.mpr fun hs ↦ hwr (R.isSource_iff_eq_root.mp hs))
    exact (ih (σ u).1 (by have := hσ hu; omega) u rfl).tail hu

private lemma transGen_of_mem_tail_isChain {V : Type*} {D : Digraph V} :
    ∀ {a : V} {t : List V}, (a :: t).IsChain D.Adj → ∀ x ∈ t, TransGen D.Adj a x
  | _, [], _, _, hx => (List.not_mem_nil hx).elim
  | _, _ :: _, h, x, hx => by
    rw [List.isChain_cons_cons] at h; rcases List.mem_cons.mp hx with rfl | hx'
    exacts [.single h.1, .head h.1 (transGen_of_mem_tail_isChain h.2 x hx')]

private lemma isChain_nodup_of_isAcyclic {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) :
    ∀ {l : List V}, l.IsChain D.Adj → l.Nodup
  | [], _ => List.nodup_nil
  | a :: _, h => List.nodup_cons.mpr ⟨fun ha ↦ hD a (transGen_of_mem_tail_isChain h a ha),
      isChain_nodup_of_isAcyclic hD h.of_cons⟩

private lemma exists_chain_of_transGen {V : Type*} {D : Digraph V} {u v : V}
    (h : TransGen D.Adj u v) : ∃ mid : List V, (u :: mid ++ [v]).IsChain D.Adj := by
  induction h with
  | single huv => exact ⟨[], by simp [huv]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨mid, hmid⟩ := ih; refine ⟨mid ++ [b], ?_⟩
    rw [← List.cons_append, List.isChain_append]
    refine ⟨hmid, List.isChain_singleton c, fun x hx y hy ↦ ?_⟩
    rw [show u :: mid ++ [b] = (u :: mid) ++ [b] from rfl, List.getLast?_concat] at hx
    simp only [List.head?_cons, Option.mem_some] at hx hy; subst hx hy; exact hbc

private lemma transGen_of_isChain_append {V : Type*} {D : Digraph V} {u v : V} :
    ∀ {mid : List V}, (u :: mid ++ [v]).IsChain D.Adj → ∀ z ∈ mid,
      TransGen D.Adj u z ∧ TransGen D.Adj z v
  | [], _, _, hz => (List.not_mem_nil hz).elim
  | _ :: _, h, z, hz => by
    simp only [List.cons_append, List.isChain_cons_cons] at h
    have htail := transGen_of_mem_tail_isChain (by simpa only [List.cons_append] using h.2)
    rcases List.mem_cons.mp hz with rfl | hz'
    exacts [⟨.single h.1, htail v (by simp)⟩,
      let ⟨h1, h2⟩ := transGen_of_isChain_append h.2 z hz'; ⟨.head h.1 h1, h2⟩]

private lemma isChain_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {f : α → β}
    (hf : ∀ ⦃a b⦄, r a b → s (f a) (f b)) : ∀ {l : List α}, l.IsChain r → (l.map f).IsChain s
  | [], _ | [_], _ => by simp
  | _ :: _ :: _, h => by
    rw [List.isChain_cons_cons] at h
    exact List.isChain_cons_cons.mpr ⟨hf h.1, isChain_map hf h.2⟩

private lemma isChain_reverse_symm {α : Type*} {r : α → α → Prop}
    (hsymm : ∀ ⦃a b⦄, r a b → r b a) {l : List α} (hl : l.IsChain r) : l.reverse.IsChain r :=
  List.isChain_reverse.mpr (hl.imp fun _ _ h ↦ hsymm h)

private lemma mem_of_two_degree_one_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r ℓ : V} (_ : G.Adj r ℓ)
    (hr : ∀ w, G.Adj r w → w = ℓ) (hℓ : ∀ w, G.Adj ℓ w → w = r) (x : V) : x = r ∨ x = ℓ := by
  by_cases hxr : x = r; · exact .inl hxr
  · obtain ⟨p, hp⟩ := (hconn r x).exists_isPath
    obtain ⟨w, hrw, q, hp_eq⟩ := Walk.exists_eq_cons_of_ne (Ne.symm hxr) p
    obtain rfl : w = ℓ := hr w hrw; cases q with
    | nil => exact .inr rfl
    | @cons _ z _ hℓz _ =>
      obtain rfl : z = r := hℓ z hℓz
      rw [hp_eq, Walk.cons_isPath_iff] at hp; exact absurd (by simp [Walk.support_cons]) hp.2

end Helpers

/-! ### 2. Unrooted-to-Rooted and Rooted-to-Unrooted Constructions (`m ≥ 2`) -/

section UnrootedRootedBijection

private noncomputable def maxLeaf {m : ℕ} {V : Type*} [Fintype V] (U : RawUnrootedNetwork m V)
    (hm : 2 ≤ m) : {ℓ : V // U.leafLab ℓ = m ∧ ∀ w : V, U.leafLab w = m → w = ℓ} :=
  let h := U.existsUnique_leafLab m (by omega) le_rfl
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

private lemma leafLab_ne_iff_ne_maxLeaf {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hm : 2 ≤ m) (v : V) : U.leafLab v ≠ m ↔ v ≠ (maxLeaf U hm).1 :=
  ⟨fun h heq ↦ h (heq ▸ (maxLeaf U hm).2.1), fun h heq ↦ h ((maxLeaf U hm).2.2 v heq)⟩

private noncomputable def maxLeafNeighbor {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hm : 2 ≤ m) :
    {r : V // U.adj.Adj (maxLeaf U hm).1 r ∧ ∀ w : V, U.adj.Adj (maxLeaf U hm).1 w → w = r} := by
  classical
  have hℓ : U.leafLab (maxLeaf U hm).1 = m := (maxLeaf U hm).2.1
  have huniq := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
    ((U.leafLab_ne_zero_iff_degree_eq_one (maxLeaf U hm).1).mp (by omega))
  exact ⟨Classical.choose huniq, (Classical.choose_spec huniq).1, (Classical.choose_spec huniq).2⟩

private lemma maxLeafNeighbor_leafLab_ne {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hm : 2 ≤ m) : U.leafLab (maxLeafNeighbor U hm).1 ≠ m :=
  (leafLab_ne_iff_ne_maxLeaf U hm _).mpr (maxLeafNeighbor U hm).2.1.ne.symm

private lemma treeParent_ne_maxLeaf {m : ℕ} {V : Type*} [Fintype V] (U : RawUnrootedNetwork m V)
    (hr : U.reticCount = 0) (hm : 2 ≤ m) {v : V} (hv : v ≠ (maxLeafNeighbor U hm).1) :
    (U.reticCount_eq_zero_iff_isTree.mp hr).treeParent (maxLeafNeighbor U hm).1 v ≠
      (maxLeaf U hm).1 := fun heq ↦
  hv ((maxLeafNeighbor U hm).2.2 v <|
    heq ▸ (U.reticCount_eq_zero_iff_isTree.mp hr).adj_treeParent hv)

private lemma toRooted_outDegree_eq {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hr : U.reticCount = 0) (hm : 2 ≤ m) [DecidableRel U.adj.Adj]
    (D : Digraph {v : V // U.leafLab v ≠ m})
    (hD : ∀ u v, D.Adj u v ↔
      (U.reticCount_eq_zero_iff_isTree.mp hr).IsChild (maxLeafNeighbor U hm).1 u.1 v.1)
    (v : {v : V // U.leafLab v ≠ m}) : D.outDegree v = U.adj.degree v.1 - 1 := by
  classical
  set hT := U.reticCount_eq_zero_iff_isTree.mp hr
  set r := (maxLeafNeighbor U hm).1; set ℓ := (maxLeaf U hm).1
  let excl : V := if v.1 = r then ℓ else hT.treeParent r v.1
  have hexcl_mem : excl ∈ U.adj.neighborFinset v.1 := by
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hvr : v.1 = r <;> simp only [excl, hvr, ↓reduceIte]
    exacts [(maxLeafNeighbor U hm).2.1.symm, (hT.adj_treeParent hvr).symm]
  rw [Digraph.outDegree_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_erase_add_one hexcl_mem]
  have hbij : #{w : {x : V // U.leafLab x ≠ m} | D.Adj v w} =
      ((U.adj.neighborFinset v.1).erase excl).card := by
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun w hw ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD] at hw
      refine Finset.mem_erase.mpr ⟨?_, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.adj⟩
      by_cases hvr : v.1 = r <;> simp only [excl, hvr, ↓reduceIte]
      · exact (leafLab_ne_iff_ne_maxLeaf U hm w.1).mp w.2
      · intro heq; have h1 := hw.vertexLength_eq
        have h2 := (hT.isChild_treeParent hvr).vertexLength_eq; rw [heq] at h1; omega
    · obtain ⟨hne, hadj_w⟩ := Finset.mem_erase.mp hw; rw [SimpleGraph.mem_neighborFinset] at hadj_w
      have hw_ne_ℓ : w ≠ ℓ := by
        by_cases hvr : v.1 = r; · simpa [excl, hvr] using hne
        · rintro rfl; exact hvr ((maxLeafNeighbor U hm).2.2 v.1 hadj_w.symm)
      refine ⟨⟨w, (leafLab_ne_iff_ne_maxLeaf U hm w).mpr hw_ne_ℓ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hD _ _).mpr ?_⟩, rfl⟩
      by_cases hvr : v.1 = r
      · rw [hvr] at hadj_w ⊢; exact ⟨hadj_w, hT.isAncestor_root r w⟩
      · rcases hT.adj_iff_isChild_or_isChild.mp hadj_w with hc | hp; · exact hc
        · simp only [excl, hvr, ↓reduceIte] at hne
          exact absurd ((hT.treeParent_eq_iff hvr).mpr hp).symm hne
  omega

private lemma toRooted_inDegree_eq {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hr : U.reticCount = 0) (hm : 2 ≤ m)
    (D : Digraph {v : V // U.leafLab v ≠ m})
    (hD : ∀ u v, D.Adj u v ↔
      (U.reticCount_eq_zero_iff_isTree.mp hr).IsChild (maxLeafNeighbor U hm).1 u.1 v.1)
    (v : {v : V // U.leafLab v ≠ m}) : D.inDegree v = (by
      classical exact if v = ⟨(maxLeafNeighbor U hm).1, maxLeafNeighbor_leafLab_ne U hm⟩
        then 0 else 1) := by
  classical
  set hT := U.reticCount_eq_zero_iff_isTree.mp hr; set r := (maxLeafNeighbor U hm).1
  by_cases hvr : v = ⟨r, maxLeafNeighbor_leafLab_ne U hm⟩
  · subst hvr; rw [ite_eq_left rfl, Digraph.inDegree_eq_zero_iff]
    exact fun u hu ↦ ((hD u _).mp hu).ne_root rfl
  · have hvr1 : v.1 ≠ r := fun h ↦ hvr (Subtype.ext h)
    rw [ite_eq_right hvr, Digraph.inDegree_eq_ncard, show D.inNeighborSet v = {⟨hT.treeParent r v.1,
        (leafLab_ne_iff_ne_maxLeaf U hm _).mpr (treeParent_ne_maxLeaf U hr hm hvr1)⟩} from by
      ext u; simp only [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff, hD, Subtype.ext_iff]
      exact (hT.treeParent_eq_iff hvr1).symm.trans eq_comm, Set.ncard_singleton]

/-- Delete leaf `m` and root `U` at its unique neighbor to obtain a concrete rooted tree on
`m - 1` leaves (`m ≥ 2`, `U.reticCount = 0`). -/
noncomputable def toRootedTreeOfUnrooted {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hr : U.reticCount = 0) (hm : 2 ≤ m) :
    RawRootedNetwork (m - 1) {v : V // U.leafLab v ≠ m} :=
  let hT := U.reticCount_eq_zero_iff_isTree.mp hr; let ℓ := (maxLeaf U hm).1
  let r := (maxLeafNeighbor U hm).1; let V' := {v : V // U.leafLab v ≠ m}
  let r' : V' := ⟨r, maxLeafNeighbor_leafLab_ne U hm⟩
  let D : Digraph V' := ⟨fun u v ↦ hT.IsChild r u.1 v.1⟩
  have hout_eq : ∀ [DecidableRel U.adj.Adj] (v : V'), D.outDegree v = U.adj.degree v.1 - 1 :=
    fun v ↦ toRooted_outDegree_eq U hr hm D (fun _ _ ↦ Iff.rfl) v
  have hin_eq : ∀ v : V', D.inDegree v = (by classical exact if v = r' then 0 else 1) :=
    fun v ↦ toRooted_inDegree_eq U hr hm D (fun _ _ ↦ Iff.rfl) v
  have hsrc_iff : ∀ v : V', D.IsSource v ↔ v = r' := fun v ↦ by
    classical
    rw [Digraph.isSource_iff_inDegree_eq_zero, hin_eq]; split_ifs <;> simp [*]
  have hlt_deg1 : 1 < Fintype.card V' → (by classical exact U.adj.degree r ≠ 1) := by
    classical
    intro hcard hdeg1
    have hsub := mem_of_two_degree_one_connected U.connected (maxLeafNeighbor U hm).2.1.symm
      (fun w hw ↦ (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (by convert hdeg1)).unique
        hw (maxLeafNeighbor U hm).2.1.symm) (maxLeafNeighbor U hm).2.2
    have hle2 : Fintype.card V ≤ 2 := (Finset.card_le_card (s := Finset.univ)
      (t := ({r, ℓ} : Finset V)) fun x _ ↦ by rcases hsub x with rfl | rfl <;> simp [r, ℓ]).trans
      Finset.card_le_two
    have hlt : Fintype.card V' < Fintype.card V := by
      convert Fintype.card_lt_of_injective_of_notMem (Subtype.val : V' → V) Subtype.coe_injective
        (b := ℓ) fun ⟨⟨_, hne⟩, hx⟩ ↦ hne (by dsimp at hx; rw [hx]; exact (maxLeaf U hm).2.1)
    omega
  { adj := D, leafLab := fun v ↦ U.leafLab v.1
    acyclic := fun v hv ↦ lt_irrefl _ <| (show ∀ ⦃x y : V'⦄, TransGen D.Adj x y →
        U.adj.vertexLength r x.1 < U.adj.vertexLength r y.1 from fun x y hxy ↦ by
      induction hxy with
      | single h => have := h.vertexLength_eq; omega
      | tail _ h ih => have := h.vertexLength_eq; omega) hv
    existsUnique_source := ⟨r', (hsrc_iff r').mpr rfl, fun v hv ↦ (hsrc_iff v).mp hv⟩
    source_outDegree := fun ρ hρ hcard ↦ by
      classical
      obtain rfl := (hsrc_iff ρ).mp hρ; rw [hout_eq r']
      have hne1 : U.adj.degree r ≠ 1 := by convert hlt_deg1 (by convert hcard)
      have := (U.degree_eq_one_or_three r).resolve_left hne1; dsimp only [r']; omega
    leaf_iff_outDegree_zero := fun v ↦ by
      classical
      rw [hout_eq v, U.leafLab_ne_zero_iff_degree_eq_one v.1]
      have := U.degree_eq_one_or_three v.1; omega
    leaf_inDegree := fun v ho hcard ↦ by
      classical
      rw [hout_eq v] at ho
      have hv_ne : v ≠ r' := by
        rintro rfl; have := U.degree_eq_one_or_three r
        have hne1 : U.adj.degree r ≠ 1 := by convert hlt_deg1 (by convert hcard)
        dsimp only [r'] at ho; omega
      rw [hin_eq]; simp [hv_ne]
    leafLab_le := fun v ↦ by have := U.leafLab_le v.1; have := v.2; omega
    existsUnique_leafLab := fun k hk1 hkm ↦ by
      obtain ⟨w, hw, huniq⟩ := U.existsUnique_leafLab k hk1 (by omega)
      exact ⟨⟨w, by omega⟩, hw, fun x hx ↦ Subtype.ext (huniq x.1 hx)⟩
    internal_deg := fun v hns ho ↦ by
      classical
      have hne := mt (hsrc_iff v).mpr hns; rw [hout_eq v] at ho ⊢
      have := U.degree_eq_one_or_three v.1; exact .inl ⟨by rw [hin_eq]; simp [hne], by omega⟩
    binary_in := fun v ↦ by
      classical
      rw [hin_eq]; split_ifs <;> omega
    binary_out := fun v ↦ by
      classical
      rw [hout_eq v]; have := U.binary_degree v.1; omega }

theorem toRootedTreeOfUnrooted_reticCount {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hr : U.reticCount = 0) (hm : 2 ≤ m) :
    (toRootedTreeOfUnrooted U hr hm).reticCount = 0 := by
  classical
  rw [RawRootedNetwork.reticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hv; change (toRootedTreeOfUnrooted U hr hm).adj.inDegree v = 2 at hv
  rw [toRooted_inDegree_eq U hr hm _ (fun _ _ ↦ Iff.rfl) v] at hv; split_ifs at hv; omega

theorem toRootedTreeOfUnrooted_root_adj {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hr : U.reticCount = 0) (hm : 2 ≤ m) {w : V}
    (hw : U.leafLab w = m) : U.adj.Adj w ((toRootedTreeOfUnrooted U hr hm).root : V) := by
  have hroot : (toRootedTreeOfUnrooted U hr hm).root =
      ⟨(maxLeafNeighbor U hm).1, maxLeafNeighbor_leafLab_ne U hm⟩ :=
    ((toRootedTreeOfUnrooted U hr hm).isSource_iff_eq_root.mp fun _ hu ↦ hu.ne_root rfl).symm
  rw [hroot, (maxLeaf U hm).2.2 w hw]; exact (maxLeafNeighbor U hm).2.1

/-- Isomorphism invariance of `toRootedTreeOfUnrooted`. -/
def toRootedTreeOfUnrootedIso {m : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {U₁ : RawUnrootedNetwork m V} {U₂ : RawUnrootedNetwork m W}
    (hr₁ : U₁.reticCount = 0) (hr₂ : U₂.reticCount = 0) (hm : 2 ≤ m)
    (φ : RawUnrootedNetwork.Iso U₁ U₂) :
    RawRootedNetwork.Iso (toRootedTreeOfUnrooted U₁ hr₁ hm) (toRootedTreeOfUnrooted U₂ hr₂ hm) :=
  have hℓ : φ.toSimpleGraphIso (maxLeaf U₁ hm).1 = (maxLeaf U₂ hm).1 :=
    (maxLeaf U₂ hm).2.2 _ (by rw [φ.leafLab_map, (maxLeaf U₁ hm).2.1])
  have hnr : φ.toSimpleGraphIso (maxLeafNeighbor U₁ hm).1 = (maxLeafNeighbor U₂ hm).1 :=
    (maxLeafNeighbor U₂ hm).2.2 _
      (by rw [← hℓ, φ.toSimpleGraphIso.map_rel_iff]; exact (maxLeafNeighbor U₁ hm).2.1)
  { toDigraphIso :=
      { toEquiv :=
          { toFun := fun v ↦ ⟨φ.toSimpleGraphIso v.1, by rw [φ.leafLab_map]; exact v.2⟩
            invFun := fun w ↦ ⟨φ.toSimpleGraphIso.symm w.1, fun heq ↦ w.2 <| by
              have h2 := φ.leafLab_map (φ.toSimpleGraphIso.symm w.1)
              rw [φ.toSimpleGraphIso.apply_symm_apply] at h2; exact h2.trans heq⟩
            left_inv := fun v ↦ Subtype.ext (φ.toSimpleGraphIso.symm_apply_apply v.1)
            right_inv := fun w ↦ Subtype.ext (φ.toSimpleGraphIso.apply_symm_apply w.1) }
        map_rel_iff' := fun {u v} ↦ by
          change (U₂.reticCount_eq_zero_iff_isTree.mp hr₂).IsChild (maxLeafNeighbor U₂ hm).1
              (φ.toSimpleGraphIso u.1) (φ.toSimpleGraphIso v.1) ↔
            (U₁.reticCount_eq_zero_iff_isTree.mp hr₁).IsChild (maxLeafNeighbor U₁ hm).1 u.1 v.1
          rw [SimpleGraph.IsTree.isChild_iff_adj_and_dist_eq,
            SimpleGraph.IsTree.isChild_iff_adj_and_dist_eq, ← hnr,
            φ.toSimpleGraphIso.map_rel_iff, simpleGraphIso_dist_eq φ.toSimpleGraphIso,
            simpleGraphIso_dist_eq φ.toSimpleGraphIso] }
    leafLab_map := fun v ↦ φ.leafLab_map v.1 }

/-- Lift `toRootedTreeOfUnrooted` to isomorphism classes `UnrootedTree m → RootedTree (m - 1)`. -/
noncomputable def unrootedToRootedTree {m : ℕ} (hm : 2 ≤ m) (T : UnrootedTree m) :
    RootedTree (m - 1) :=
  RootedNetwork.mk (toRootedTreeOfUnrooted T.rep.1 T.rep.2 hm)
    (toRootedTreeOfUnrooted_reticCount T.rep.1 T.rep.2 hm)

@[simp]
theorem unrootedToRootedTree_mk {m : ℕ} {V : Type*} [Fintype V] (U : RawUnrootedNetwork m V)
    (hr : U.reticCount = 0) (hm : 2 ≤ m) :
    unrootedToRootedTree hm (UnrootedNetwork.mk U hr) = RootedNetwork.mk
      (toRootedTreeOfUnrooted U hr hm) (toRootedTreeOfUnrooted_reticCount U hr hm) := by
  obtain ⟨φ⟩ := UnrootedNetwork.mk_rep_out hr; rw [unrootedToRootedTree, RootedNetwork.mk_eq_mk_iff]
  exact ⟨toRootedTreeOfUnrootedIso (UnrootedNetwork.mk U hr).rep.2 hr hm φ.symm⟩

private def attachAdj {m : ℕ} {W : Type*} [Fintype W] (R : RawRootedNetwork (m - 1) W) :
    SimpleGraph (Option W) where
  Adj | none, some w => w = R.root | some u, none => u = R.root
      | some u, some v => R.adj.Adj u v ∨ R.adj.Adj v u | none, none => False
  symm := ⟨by rintro (_ | u) (_ | v) h; exacts [h, h, h, h.symm]⟩
  loopless := ⟨by
    rintro (_ | u) h
    exacts [h, h.elim (R.acyclic.isLoopless.not_adj_self u)
      (R.acyclic.isLoopless.not_adj_self u)]⟩

private def attachLeafLab {m : ℕ} {W : Type*} [Fintype W] (R : RawRootedNetwork (m - 1) W) :
    Option W → ℕ
  | none => m | some w => R.leafLab w

private lemma attachAdj_degree_none {m : ℕ} {W : Type*} [Fintype W]
    (R : RawRootedNetwork (m - 1) W) [Fintype ((attachAdj R).neighborSet none)] :
    (attachAdj R).degree none = 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (attachAdj R).neighborFinset none =
    {some R.root} from by
    ext (_ | x) <;> rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    · exact ⟨False.elim, fun h ↦ by cases h⟩
    · rw [Option.some.injEq]; exact Iff.rfl, Finset.card_singleton]

private lemma attachAdj_degree_some {m : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (R : RawRootedNetwork (m - 1) W) (w : W) [Fintype ((attachAdj R).neighborSet (some w))] :
    (attachAdj R).degree (some w) =
      (if w = R.root then 1 else 0) + R.adj.inDegree w + R.adj.outDegree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (attachAdj R).neighborFinset (some w) =
    Finset.univ.filter (fun x : Option W ↦ (attachAdj R).Adj (some w) x) from by ext x; simp,
    card_filter_option]
  have h1 : (if (attachAdj R).Adj (some w) none then 1 else 0) = if w = R.root then 1 else 0 := by
    simp only [show (attachAdj R).Adj (some w) none ↔ w = R.root from Iff.rfl]
  have hflt : Finset.univ.filter (fun u : W ↦ (attachAdj R).Adj (some w) (some u)) =
      Finset.univ.filter (fun u : W ↦ R.adj.Adj u w) ∪
        Finset.univ.filter (fun u : W ↦ R.adj.Adj w u) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact or_comm
  have hdisj : Disjoint (Finset.univ.filter fun u : W ↦ R.adj.Adj u w)
      (Finset.univ.filter fun u : W ↦ R.adj.Adj w u) :=
    Finset.disjoint_left.mpr fun u h1' h2' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
      exact R.acyclic.isOriented h1' h2'
  rw [h1, hflt, Finset.card_union_of_disjoint hdisj,
    Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter, add_assoc]

/-- Attach leaf `m` (`none : Option W`) to `R.root` to obtain a concrete unrooted network on
`Option W` with `m` leaves (`m ≥ 2`) and the same reticulation count as `R`. -/
noncomputable def ofRootedTreeToUnrooted {m : ℕ} {W : Type*} [Fintype W]
    (R : RawRootedNetwork (m - 1) W) (hm : 2 ≤ m) : RawUnrootedNetwork m (Option W) :=
  have hdeg_none : (by classical exact (attachAdj R).degree none) = 1 := by
    classical
    convert attachAdj_degree_none R
  have hdeg_some : ∀ w : W, (by classical exact (attachAdj R).degree (some w)) =
      (by classical exact if w = R.root then 1 else 0) + R.adj.inDegree w + R.adj.outDegree w :=
    fun w ↦ by
      classical
      convert attachAdj_degree_some R w
  { adj := attachAdj R, leafLab := attachLeafLab R
    connected := by
      have hreach : ∀ w : W, (attachAdj R).Reachable (some R.root) (some w) := fun w ↦ by
        induction reachable_from_root R w with
        | refl => exact .rfl | tail _ h ih => exact ih.trans (Adj.reachable (.inl h))
      have hnone : (attachAdj R).Reachable none (some R.root) := Adj.reachable rfl
      refine SimpleGraph.Connected.mk (nonempty := ⟨none⟩) fun x y ↦ ?_
      rcases x with _ | u <;> rcases y with _ | v
      exacts [.rfl, hnone.trans (hreach v), (hreach u).symm.trans hnone.symm,
        (hreach u).symm.trans (hreach v)]
    leaf_iff_degree_one := by
      classical
      rintro (_ | w); · simp [attachLeafLab, hdeg_none]; omega
      · dsimp only [attachLeafLab]; rw [hdeg_some w]
        by_cases hcard : 1 < Fintype.card W
        · by_cases hwr : w = R.root
          · subst hwr; have hnot : R.leafLab R.root = 0 := by_contra fun hne ↦ by
              have := (R.leaf_iff_outDegree_zero R.root).mp hne
              have := R.source_outDegree R.root R.root_isSource hcard; omega
            simp [hnot, R.inDegree_root, R.source_outDegree R.root R.root_isSource hcard]
          · by_cases hlw : R.leafLab w = 0
            · have ho : R.adj.outDegree w ≠ 0 := fun h ↦ ((R.leaf_iff_outDegree_zero w).mpr h) hlw
              rcases R.degree_dichotomy_internal (fun hs ↦ hwr (R.isSource_iff_eq_root.mp hs)) ho
                with ⟨hi, h2⟩ | ⟨hi, h2⟩ <;> simp [hlw, hwr, hi, h2]
            · have ho := (R.leaf_iff_outDegree_zero w).mp hlw
              simp [hlw, hwr, R.leaf_inDegree w ho hcard, ho]
        · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          obtain rfl : w = R.root := Subsingleton.elim w R.root
          have ho : R.adj.outDegree R.root = 0 := Digraph.outDegree_eq_zero_iff.mpr fun u hu ↦
            R.acyclic.isLoopless.ne_of_adj hu (Subsingleton.elim R.root u)
          simp [(R.leaf_iff_outDegree_zero R.root).mpr ho, R.inDegree_root, ho]
    internal_three_le_degree := by
      classical
      rintro (_ | w) hx; · simp [attachLeafLab] at hx; omega
      · dsimp only [attachLeafLab] at hx; rw [hdeg_some w]
        have ho : R.adj.outDegree w ≠ 0 := fun h ↦ ((R.leaf_iff_outDegree_zero w).mpr h) hx
        obtain ⟨u, hu⟩ := Digraph.outDegree_pos_iff.mp (Nat.pos_of_ne_zero ho)
        have hcard : 1 < Fintype.card W :=
          Fintype.one_lt_card_iff.mpr ⟨w, u, R.acyclic.isLoopless.ne_of_adj hu⟩
        by_cases hwr : w = R.root
        · subst hwr; rw [R.inDegree_root, R.source_outDegree R.root R.root_isSource hcard]; simp
        · rcases R.degree_dichotomy_internal (fun hs ↦ hwr (R.isSource_iff_eq_root.mp hs)) ho
            with ⟨hi, h2⟩ | ⟨hi, h2⟩ <;> simp [hwr, hi, h2]
    binary_degree := by
      classical
      rintro (_ | w); · omega
      · rw [hdeg_some w]; by_cases hwr : w = R.root
        · subst hwr; rw [R.inDegree_root]; have := R.binary_out R.root; simp; omega
        · by_cases ho : R.adj.outDegree w = 0
          · have := R.binary_in w; simp [hwr, ho]; omega
          · rcases R.degree_dichotomy_internal (fun hs ↦ hwr (R.isSource_iff_eq_root.mp hs)) ho
              with ⟨hi, h2⟩ | ⟨hi, h2⟩ <;> simp [hwr, hi, h2]
    leafLab_le := fun | none => le_rfl | some w => (R.leafLab_le w).trans (Nat.sub_le m 1)
    existsUnique_leafLab := fun k hk1 hkm ↦ by
      by_cases hkm' : k = m
      · subst hkm'; refine ⟨none, rfl, fun | none, _ => rfl | some w, hx => ?_⟩
        have := R.leafLab_le w; simp only [attachLeafLab] at hx; omega
      · obtain ⟨w, hw, huniq⟩ := R.existsUnique_leafLab k hk1 (by omega)
        refine ⟨some w, hw, fun | none, hx => ?_ | some u, hx => congrArg some (huniq u hx)⟩
        simp [attachLeafLab] at hx; omega }

theorem ofRootedTreeToUnrooted_reticCount {m : ℕ} {W : Type*} [Fintype W]
    (R : RawRootedNetwork (m - 1) W) (hm : 2 ≤ m) :
    (ofRootedTreeToUnrooted R hm).reticCount = R.reticCount := by
  have hv₁ := (ofRootedTreeToUnrooted R hm).card_vertices_eq; have hv₂ := R.card_vertices_eq
  have hcard : Fintype.card (Option W) = Fintype.card W + 1 := Fintype.card_option; omega

/-- Isomorphism invariance of `ofRootedTreeToUnrooted`. -/
def ofRootedTreeToUnrootedIso {m : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {R₁ : RawRootedNetwork (m - 1) W₁} {R₂ : RawRootedNetwork (m - 1) W₂} (hm : 2 ≤ m)
    (ψ : RawRootedNetwork.Iso R₁ R₂) :
    RawUnrootedNetwork.Iso (ofRootedTreeToUnrooted R₁ hm) (ofRootedTreeToUnrooted R₂ hm) :=
  have hroot : ψ.toDigraphIso R₁.root = R₂.root :=
    R₂.isSource_iff_eq_root.mp (ψ.toDigraphIso.isSource_iff.mpr R₁.root_isSource)
  { toSimpleGraphIso :=
      { toEquiv := Equiv.optionCongr ψ.toDigraphIso.toEquiv
        map_rel_iff' := by
          rintro (_ | u) (_ | v)
          · exact Iff.rfl
          · change ψ.toDigraphIso v = R₂.root ↔ v = R₁.root
            rw [← hroot, ψ.toDigraphIso.injective.eq_iff]
          · change ψ.toDigraphIso u = R₂.root ↔ u = R₁.root
            rw [← hroot, ψ.toDigraphIso.injective.eq_iff]
          · change (R₂.adj.Adj (ψ.toDigraphIso u) (ψ.toDigraphIso v) ∨
                R₂.adj.Adj (ψ.toDigraphIso v) (ψ.toDigraphIso u)) ↔
              (R₁.adj.Adj u v ∨ R₁.adj.Adj v u)
            rw [ψ.toDigraphIso.map_rel_iff, ψ.toDigraphIso.map_rel_iff] }
    leafLab_map := fun | none => rfl | some w => ψ.leafLab_map w }

/-- Lift `ofRootedTreeToUnrooted` to isomorphism classes `RootedTree (m - 1) → UnrootedTree m`. -/
noncomputable def rootedToUnrootedTree {m : ℕ} (hm : 2 ≤ m) (T : RootedTree (m - 1)) :
    UnrootedTree m :=
  UnrootedNetwork.mk (ofRootedTreeToUnrooted T.rep.1 hm)
    ((ofRootedTreeToUnrooted_reticCount T.rep.1 hm).trans T.rep.2)

@[simp]
theorem rootedToUnrootedTree_mk {m : ℕ} {W : Type*} [Fintype W] (R : RawRootedNetwork (m - 1) W)
    (hr : R.reticCount = 0) (hm : 2 ≤ m) :
    rootedToUnrootedTree hm (RootedNetwork.mk R hr) = UnrootedNetwork.mk
      (ofRootedTreeToUnrooted R hm) ((ofRootedTreeToUnrooted_reticCount R hm).trans hr) := by
  obtain ⟨ψ⟩ := RootedNetwork.mk_rep_out hr; rw [rootedToUnrootedTree, UnrootedNetwork.mk_eq_mk_iff]
  exact ⟨ofRootedTreeToUnrootedIso hm ψ.symm⟩

private noncomputable def leftInvIso {m : ℕ} {V : Type*} [Fintype V]
    (U : RawUnrootedNetwork m V) (hr : U.reticCount = 0) (hm : 2 ≤ m) :
    RawUnrootedNetwork.Iso (ofRootedTreeToUnrooted (toRootedTreeOfUnrooted U hr hm) hm) U := by
  set ℓ := (maxLeaf U hm).1; set r := (maxLeafNeighbor U hm).1
  set hT := U.reticCount_eq_zero_iff_isTree.mp hr
  have hroot_eq : ((toRootedTreeOfUnrooted U hr hm).root : V) = r :=
    (maxLeafNeighbor U hm).2.2 _ (toRootedTreeOfUnrooted_root_adj U hr hm (maxLeaf U hm).2.1)
  let e : Option {v : V // U.leafLab v ≠ m} ≃ V :=
    { toFun := fun | none => ℓ | some v => v.1
      invFun := fun v ↦ if hv : U.leafLab v = m then none else some ⟨v, hv⟩
      left_inv := fun | none => by simp [ℓ, (maxLeaf U hm).2.1] | some v => by simp [v.2]
      right_inv := fun v ↦ by
        dsimp only; split_ifs with hv; exacts [((maxLeaf U hm).2.2 v hv).symm, rfl] }
  refine ⟨⟨e, ?_⟩, fun | none => (maxLeaf U hm).2.1 | some _ => rfl⟩
  rintro (_ | u) (_ | v)
  · exact ⟨fun h ↦ (U.adj.ne_of_adj h rfl).elim, False.elim⟩
  · change U.adj.Adj ℓ v.1 ↔ v = (toRootedTreeOfUnrooted U hr hm).root
    rw [Subtype.ext_iff, hroot_eq]
    exact ⟨(maxLeafNeighbor U hm).2.2 v.1, fun h ↦ h ▸ (maxLeafNeighbor U hm).2.1⟩
  · change U.adj.Adj u.1 ℓ ↔ u = (toRootedTreeOfUnrooted U hr hm).root
    rw [Subtype.ext_iff, hroot_eq]
    exact ⟨fun h ↦ (maxLeafNeighbor U hm).2.2 u.1 h.symm,
      fun h ↦ h ▸ (maxLeafNeighbor U hm).2.1.symm⟩
  · exact hT.adj_iff_isChild_or_isChild

private lemma walk_of_reflTransGen_root {m : ℕ} {W : Type*} [Fintype W]
    (R : RawRootedNetwork (m - 1) W) (hm : 2 ≤ m) {u : W} :
    ∀ {a : W}, ReflTransGen R.adj.Adj a u →
      ∃ p : (ofRootedTreeToUnrooted R hm).adj.Walk (some a) (some u),
        p.IsPath ∧ ∀ z : W, some z ∈ p.support → ReflTransGen R.adj.Adj z u := by
  intro a h; induction h with
  | refl => exact ⟨.nil, .nil, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton, Option.some.injEq] at hz; exact hz ▸ .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp, hsupp⟩ := ih
    have hadj : (ofRootedTreeToUnrooted R hm).adj.Adj (some b) (some c) := .inl hbc
    have hc_not : some c ∉ p.support := fun hc ↦ R.acyclic c (TransGen.tail' (hsupp c hc) hbc)
    refine ⟨p.concat hadj, hp.concat hc_not hadj, fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz' | hzc; exacts [(hsupp z hz').tail hbc, (Option.some.inj hzc) ▸ .refl]

private noncomputable def rightInvIso {m : ℕ} {W : Type*} [Fintype W]
    (R : RawRootedNetwork (m - 1) W) (hr : R.reticCount = 0) (hm : 2 ≤ m) :
    RawRootedNetwork.Iso (toRootedTreeOfUnrooted (ofRootedTreeToUnrooted R hm)
      ((ofRootedTreeToUnrooted_reticCount R hm).trans hr) hm) R := by
  let U := ofRootedTreeToUnrooted R hm
  set hT := U.reticCount_eq_zero_iff_isTree.mp ((ofRootedTreeToUnrooted_reticCount R hm).trans hr)
  have hℓ : (maxLeaf U hm).1 = none := ((maxLeaf U hm).2.2 none rfl).symm
  have hnr : (maxLeafNeighbor U hm).1 = some R.root :=
    ((maxLeafNeighbor U hm).2.2 (some R.root) (by rw [hℓ]; rfl)).symm
  have h_fwd : ∀ u v : W, R.adj.Adj u v → hT.IsChild (some R.root) (some u) (some v) := by
    intro u v huv
    obtain ⟨p, hp, hsupp⟩ := walk_of_reflTransGen_root R hm (reachable_from_root R u)
    have hadj : U.adj.Adj (some u) (some v) := .inl huv
    have hv_not : some v ∉ p.support := fun hv ↦ R.acyclic v (TransGen.tail' (hsupp v hv) huv)
    refine ⟨hadj, ?_⟩
    rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath (hp.concat hv_not hadj),
      Walk.support_concat, List.mem_append]; exact .inl p.end_mem_support
  let e : {v : Option W // U.leafLab v ≠ m} ≃ W :=
    { toFun := fun | ⟨none, h⟩ => absurd rfl h | ⟨some w, _⟩ => w
      invFun := fun w ↦ ⟨some w, by have := R.leafLab_le w; change R.leafLab w ≠ m; omega⟩
      left_inv := fun | ⟨none, hw⟩ => absurd rfl hw | ⟨some _, _⟩ => rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨⟨e, ?_⟩, fun | ⟨none, hw⟩ => absurd rfl hw | ⟨some _, _⟩ => rfl⟩
  rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
  exacts [absurd rfl hu, absurd rfl hu, absurd rfl hv, by
    change R.adj.Adj u v ↔ hT.IsChild (maxLeafNeighbor U hm).1 (some u) (some v)
    rw [hnr]; refine ⟨h_fwd u v, fun hc ↦ hc.adj.elim id fun hvu ↦ ?_⟩
    have h1 := hc.vertexLength_eq; have h2 := (h_fwd v u hvu).vertexLength_eq; omega]

/-- Canonical equivalence `UnrootedTree m ≃ RootedTree (m - 1)` for `m ≥ 2`. -/
noncomputable def unrootedTreeEquivRootedTree (m : ℕ) (hm : 2 ≤ m) :
    UnrootedTree m ≃ RootedTree (m - 1) where
  toFun := unrootedToRootedTree hm; invFun := rootedToUnrootedTree hm
  left_inv T := by
    conv_rhs => rw [← UnrootedNetwork.mk_rep T]
    conv_lhs => rw [← UnrootedNetwork.mk_rep T]
    rw [unrootedToRootedTree_mk, rootedToUnrootedTree_mk, UnrootedNetwork.mk_eq_mk_iff]
    exact ⟨leftInvIso T.rep.1 T.rep.2 hm⟩
  right_inv T := by
    conv_rhs => rw [← RootedNetwork.mk_rep T]
    conv_lhs => rw [← RootedNetwork.mk_rep T]
    rw [rootedToUnrootedTree_mk, unrootedToRootedTree_mk, RootedNetwork.mk_eq_mk_iff]
    exact ⟨rightInvIso T.rep.1 T.rep.2 hm⟩

@[simp] theorem unrootedTreeEquivRootedTree_apply (m : ℕ) (hm : 2 ≤ m) (T : UnrootedTree m) :
    unrootedTreeEquivRootedTree m hm T = unrootedToRootedTree hm T := by
  dsimp [unrootedTreeEquivRootedTree]

@[simp] theorem unrootedTreeEquivRootedTree_symm_apply (m : ℕ) (hm : 2 ≤ m)
    (T : RootedTree (m - 1)) :
    (unrootedTreeEquivRootedTree m hm).symm T = rootedToUnrootedTree hm T := by
  dsimp [unrootedTreeEquivRootedTree]

open scoped Nat in
/-- Exact enumeration of unrooted binary trees on `m ≥ 2` leaves: `(2 * m - 5)‼`. -/
theorem card_unrootedTree {m : ℕ} (hm : 2 ≤ m) : Fintype.card (UnrootedTree m) = (2 * m - 5)‼ := by
  rw [Fintype.card_congr (unrootedTreeEquivRootedTree m hm), card_rootedTree (by omega)]
  congr 1; omega

end UnrootedRootedBijection

/-! ### 3. Trivial Unrooted Network (`3 ≤ n`, `1 ≤ t`) -/

section TrivialUnrootedNetwork

/-- Attaching leaf `m` to the root preserves the tree-display relation (`m ≥ 2`). -/
theorem displays_ofRootedTreeToUnrooted {m : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (R : RawRootedNetwork (m - 1) V) {T : RawRootedNetwork (m - 1) W}
    (hm : 2 ≤ m) (hdisp : R.Displays T) :
    (ofRootedTreeToUnrooted R hm).Displays (ofRootedTreeToUnrooted T hm) := by
  classical
  rcases (RawRootedNetwork.displays_def R T).mp hdisp with ⟨ι, mid, hinj, hlab, hch, hmid, hdisj⟩
  rw [RawUnrootedNetwork.displays_def]
  have hreach_T : ∀ {a b : W}, ReflTransGen T.adj.Adj a b → ReflTransGen R.adj.Adj (ι a) (ι b) :=
    fun hab ↦ by
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih =>
        exact ih.trans (transGen_of_mem_tail_isChain (hch hbc) (ι _) (by simp)).to_reflTransGen
  have hlab0 : ∀ {x : V}, TransGen R.adj.Adj x (ι T.root) → R.leafLab x = 0 := fun hx ↦ by
    obtain ⟨y, hy, _⟩ := TransGen.head'_iff.mp hx
    exact by_contra fun h ↦
      ne_of_gt (Digraph.outDegree_pos_iff.mpr ⟨y, hy⟩) ((R.leaf_iff_outDegree_zero _).mp h)
  have hcap : ∃ cap : List (Option V), (none :: cap ++ [some (ι T.root)]).IsChain
      (attachAdj R).Adj ∧ (none :: cap ++ [some (ι T.root)]).Nodup ∧
      (∀ z ∈ cap, ∃ v : V, z = some v ∧ R.leafLab v = 0 ∧ TransGen R.adj.Adj v (ι T.root)) := by
    by_cases hrt : R.root = ι T.root
    · exact ⟨[], by simp [attachAdj, hrt], by simp, fun _ h ↦ (List.not_mem_nil h).elim⟩
    · have htg : TransGen R.adj.Adj R.root (ι T.root) := (reflTransGen_iff_eq_or_transGen.mp
        (reachable_from_root R (ι T.root))).resolve_left (Ne.symm hrt)
      obtain ⟨p, hp⟩ := exists_chain_of_transGen htg
      refine ⟨some R.root :: p.map some, ?_, ?_, ?_⟩
      · have hp' := isChain_map (s := (attachAdj R).Adj) (f := some)
          (fun _ _ h ↦ (Or.inl h : (attachAdj R).Adj (some _) (some _))) hp
        simp only [List.map_cons, List.map_append, List.map_nil] at hp'
        rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
        rw [List.cons_append] at hp'; exact ⟨rfl, hp'⟩
      · simpa [List.map_append, List.map_cons] using
          (isChain_nodup_of_isAcyclic R.acyclic hp).map (Option.some_injective V)
      · rintro z hz; rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨R.root, rfl, hlab0 htg, htg⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz'
          have hvt := (transGen_of_isChain_append hp v hv).2; exact ⟨v, rfl, hlab0 hvt, hvt⟩
  obtain ⟨cap, hcap_ch, hcap_nd, hcap_mem⟩ := hcap
  let mid' : ∀ ⦃x y : Option W⦄, (attachAdj T).Adj x y → List (Option V) := fun x y h ↦
    match x, y with
    | none, none => False.elim h | none, some _ => cap | some _, none => cap.reverse
    | some u, some v => if huv : T.adj.Adj u v then (mid huv).map some
      else ((mid (h.resolve_left huv)).map some).reverse
  have hmid'_mem : ∀ {u v : W} (h : (attachAdj T).Adj (some u) (some v)) (z : Option V),
      z ∈ mid' h → ∃ (a b : W) (hab : T.adj.Adj a b) (z₀ : V),
        z = some z₀ ∧ z₀ ∈ mid hab ∧ s(a, b) = s(u, v) := by
    intro u v h z hz; dsimp only [mid'] at hz; split_ifs at hz with huv
    · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz; exact ⟨u, v, huv, z₀, rfl, hz₀, rfl⟩
    · rw [List.mem_reverse, List.mem_map] at hz; obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact ⟨v, u, h.resolve_left huv, z₀, rfl, hz₀, Sym2.eq_swap⟩
  have hcap_rng : ∀ z ∈ cap,
      (ofRootedTreeToUnrooted R hm).leafLab z = 0 ∧ z ∉ Set.range (Option.map ι) := fun z hz ↦ by
    obtain ⟨v₀, rfl, hv0, hvt⟩ := hcap_mem z hz
    exact ⟨hv0, fun ⟨x, hx⟩ ↦ match x, hx with
      | none, hx => by simp at hx
      | some w, hx => R.acyclic (ι T.root) (TransGen.trans_right
          (hreach_T (reachable_from_root T w)) ((Option.some.inj hx).symm ▸ hvt))⟩
  have hcap_vs : ∀ {u v : W} (h : (attachAdj T).Adj (some u) (some v)), cap.Disjoint (mid' h) :=
    fun h ↦ List.disjoint_left.mpr fun z hzc hzm ↦ by
      obtain ⟨v₀, rfl, _, hvt⟩ := hcap_mem z hzc
      obtain ⟨a, b, hab, z₀, heq, hz₀, _⟩ := hmid'_mem h (some v₀) hzm
      obtain rfl := Option.some.inj heq
      exact R.acyclic (ι T.root) ((TransGen.trans_right (hreach_T (reachable_from_root T a))
        (transGen_of_isChain_append (hch hab) v₀ hz₀).1).trans hvt)
  have hm_ch : ∀ {u v : W} (h : T.adj.Adj u v),
      (some (ι u) :: (mid h).map some ++ [some (ι v)]).IsChain (attachAdj R).Adj := fun h ↦ by
    simpa [List.map_append, List.map_cons] using isChain_map (s := (attachAdj R).Adj) (f := some)
      (fun _ _ hadj ↦ (Or.inl hadj : (attachAdj R).Adj (some _) (some _))) (hch h)
  have hm_nd : ∀ {u v : W} (h : T.adj.Adj u v),
      (some (ι u) :: (mid h).map some ++ [some (ι v)]).Nodup := fun h ↦ by
    simpa [List.map_append, List.map_cons] using
      (isChain_nodup_of_isAcyclic R.acyclic (hch h)).map (Option.some_injective V)
  refine ⟨Option.map ι, mid', Option.map_injective hinj, fun | none => rfl | some w => hlab w,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | u) (_ | v) h
    · exact False.elim h
    · exact (h : v = T.root) ▸ hcap_ch
    · exact (h : u = T.root) ▸ by
        simpa [ofRootedTreeToUnrooted, List.reverse_append, List.reverse_cons, List.cons_append,
          List.append_assoc] using isChain_reverse_symm (fun _ _ hadj ↦ hadj.symm) hcap_ch
    · dsimp only [ofRootedTreeToUnrooted, mid']; split_ifs with huv
      · exact hm_ch huv
      · simpa [List.reverse_append, List.reverse_cons, List.cons_append, List.append_assoc] using
          isChain_reverse_symm (fun _ _ hadj ↦ hadj.symm) (hm_ch (h.resolve_left huv))
  · rintro (_ | u) (_ | v) h
    · exact False.elim h
    · exact (h : v = T.root) ▸ hcap_nd
    · exact (h : u = T.root) ▸ by
        simpa [mid', List.reverse_append, List.reverse_cons, List.cons_append,
          List.append_assoc] using List.nodup_reverse.mpr hcap_nd
    · dsimp only [mid']; split_ifs with huv
      · exact hm_nd huv
      · simpa [List.reverse_append, List.reverse_cons, List.cons_append, List.append_assoc] using
          List.nodup_reverse.mpr (hm_nd (h.resolve_left huv))
  · rintro (_ | u) (_ | v) h; exacts [False.elim h, rfl, (List.reverse_reverse cap).symm, by
      dsimp only [mid']; by_cases h1 : T.adj.Adj v u <;> by_cases h2 : T.adj.Adj u v
      exacts [(T.acyclic.isOriented h1 h2).elim, by simp [h1, h2], by simp [h1, h2],
        absurd (h.resolve_left h2) h1]]
  · rintro (_ | u) (_ | v) h z hz
    exacts [False.elim h, hcap_rng z hz,
      hcap_rng z ((List.mem_reverse).mp (show z ∈ cap.reverse from hz)), by
      obtain ⟨_, _, hab, z₀, rfl, hz₀, _⟩ := hmid'_mem h z hz; obtain ⟨hl0, hnr⟩ := hmid hab z₀ hz₀
      exact ⟨hl0, fun ⟨x, hx⟩ ↦ match x, hx with
        | none, hx => by simp at hx | some w, hx => hnr ⟨w, Option.some.inj hx⟩⟩]
  · rintro (_ | u₁) (_ | v₁) (_ | u₂) (_ | v₂) h₁ h₂ hne
    all_goals try exact False.elim h₁
    all_goals try exact False.elim h₂
    · exact absurd ((h₁ : v₁ = T.root) ▸ (h₂ : v₂ = T.root) ▸ rfl) hne
    · exact absurd ((h₁ : v₁ = T.root) ▸ (h₂ : u₂ = T.root) ▸ Sym2.eq_swap) hne
    · exact hcap_vs h₂
    · exact absurd ((h₁ : u₁ = T.root) ▸ (h₂ : v₂ = T.root) ▸ Sym2.eq_swap) hne
    · exact absurd ((h₁ : u₁ = T.root) ▸ (h₂ : u₂ = T.root) ▸ rfl) hne
    · exact List.disjoint_left.mpr fun z hz₁ hz₂ ↦
        List.disjoint_left.mp (hcap_vs h₂) (by simpa [mid'] using hz₁) hz₂
    · exact (hcap_vs h₁).symm
    · exact List.disjoint_left.mpr fun z hz₁ hz₂ ↦
        List.disjoint_left.mp (hcap_vs h₁) (by simpa [mid'] using hz₂) hz₁
    · refine List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      obtain ⟨a₁, b₁, hab₁, z₁, rfl, hz₁', he₁⟩ := hmid'_mem h₁ z hz₁
      obtain ⟨a₂, b₂, hab₂, z₂, heq, hz₂', he₂⟩ := hmid'_mem h₂ (some z₁) hz₂
      obtain rfl := Option.some.inj heq
      have hne_pair : (a₁, b₁) ≠ (a₂, b₂) := fun hp ↦ hne <| by
        have hsym : Sym2.map Option.some (s(a₁, b₁) : Sym2 W) =
            Sym2.map Option.some s(a₂, b₂) := by cases hp; rfl
        simpa only [Sym2.map_mk, he₁, he₂] using hsym
      exact List.disjoint_left.mp (hdisj hab₁ hab₂ hne_pair) hz₁' hz₂'

/-- Every finite set of at most `t ≥ 1` unrooted binary phylogenetic trees on `n ≥ 3` leaves
is displayed by an unrooted binary network with `(t - 1) * n` reticulations (`main.tex:230-239`,
`969-972`). -/
theorem trivialUnrootedNetwork_exists {n t : ℕ} (hn : 3 ≤ n) (ht : 1 ≤ t)
    (S : Finset (UnrootedTree n)) (hcard : S.card ≤ t) :
    ∃ N : UnrootedNetwork n ((t - 1) * n), ∀ T ∈ S, N.Displays T := by
  classical
  let eqv := unrootedTreeEquivRootedTree n (by omega)
  obtain ⟨R, hR⟩ := trivialRootedNetwork_exists (n := n - 1) (t := t) (by omega) ht (S.image eqv)
    (Finset.card_image_le.trans hcard)
  let N₀ := ofRootedTreeToUnrooted R.rep.1 (by omega)
  have hret₀ : N₀.reticCount = (t - 1) * (n - 1) :=
    (ofRootedTreeToUnrooted_reticCount R.rep.1 (by omega)).trans R.rep.2
  have hdisp₀ : ∀ T ∈ S, (UnrootedNetwork.mk N₀ hret₀).Displays T := fun T hT ↦ by
    have hdispR := (RootedNetwork.displays_rep_iff R (eqv T)).mp
      (hR (eqv T) (Finset.mem_image_of_mem eqv hT))
    have hmk :
        (UnrootedNetwork.mk N₀ hret₀).Displays (rootedToUnrootedTree (by omega) (eqv T)) := by
      conv_rhs => rw [← RootedNetwork.mk_rep (eqv T)]
      rw [rootedToUnrootedTree_mk, UnrootedNetwork.displays_mk_iff]
      exact displays_ofRootedTreeToUnrooted R.rep.1 (by omega) hdispR
    rwa [← unrootedTreeEquivRootedTree_symm_apply, eqv.symm_apply_apply T] at hmk
  obtain ⟨N', hN'⟩ := UnrootedNetwork.exists_le_retic_displays hn
    (Nat.mul_le_mul_left (t - 1) (Nat.sub_le n 1)) (UnrootedNetwork.mk N₀ hret₀)
  exact ⟨N', fun T hT ↦ hN' T (hdisp₀ T hT)⟩

end TrivialUnrootedNetwork

end Papers.arxiv_2508_21749
