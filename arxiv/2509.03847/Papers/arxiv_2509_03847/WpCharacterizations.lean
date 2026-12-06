module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Trong Hoang, Vadim E. Levit, Eugen
   Mandrescu, "Structural properties and characterizations of $\mathbf{W}_{p}$ class",
   arXiv:2509.03847, https://arxiv.org/abs/2509.03847. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WellCoveredLocalization
public import PaperLib.Combinatorics.SimpleGraph.WpClass
public import PaperLib.Combinatorics.SimpleGraph.WpOperations

/-!
# Characterizations of $\mathbf{W}_p$ Graphs

This module formalizes the characterizations of the $\mathbf{W}_p$ graph hierarchy on canonical
Mathlib `SimpleGraph` carriers:

1. **Componentwise decomposition (`lemma_disconnected`)**:
   A nonempty finite graph belongs to $\mathbf{W}_p$ ($p \ge 1$) if and only if each of its
   connected components belongs to $\mathbf{W}_p$.
2. **Localization characterization (`theorem_mth1`)**:
   For a finite graph $G$ with $\alpha(G) \ge 2$ and $p \ge 1$, $G \in \mathbf{W}_p$ if and only
   if $G_x \in \mathbf{W}_p$ and $\alpha(G_x) = \alpha(G) - 1$ for every vertex $x \in V(G)$.
3. **Vertex-deletion characterization (`theorem_mainthm`)**:
   For $G \in \mathbf{W}_p$ ($p \ge 1$) and a non-isolated vertex $v \in V(G)$, the following are
   equivalent:
   - $G - v \in \mathbf{W}_p$;
   - $|N_G(v) \setminus N_G(S)| \ge p$ for every independent set $S$ of $G_v$;
   - there is no independent set $S$ of $G_v$ with $|N_{G_S}(v)| \le p - 1$.

## Main declarations

* `lemma_disconnected`: componentwise decomposition of $\mathbf{W}_p$ for nonempty finite graphs.
* `theorem_mth1`: single-vertex localization characterization of $\mathbf{W}_p$ when
  $\alpha(G) \ge 2$.
* `mem_compl_closedNeighborSet_image_of_localizeVertex`, `theorem_mainthm`: vertex-deletion
  characterization of $\mathbf{W}_p$ at a non-isolated vertex $v$.

## Source correspondence

Formalizes Section 3 (`WpGraphs_Sep_03.tex:304-515`, `arXiv:2509.03847v1`):
- Lemma 3.1 (`WpGraphs_Sep_03.tex:308-312`): `Papers.arxiv_2509_03847.lemma_disconnected`
- Theorem 3.2 (`WpGraphs_Sep_03.tex:314-318`): `Papers.arxiv_2509_03847.theorem_mth1`
- Theorem 3.3 (`WpGraphs_Sep_03.tex:412-426`): `Papers.arxiv_2509_03847.theorem_mainthm`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03847

open SimpleGraph Finset Function

/-! ### 1. Componentwise Decomposition -/

/-- A nonempty finite graph belongs to $\mathbf{W}_p$ ($p \ge 1$) if and only if each of its
connected components belongs to $\mathbf{W}_p$. -/
theorem lemma_disconnected {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {p : ℕ} (hp : 1 ≤ p) :
    G.IsWpGraph p ↔ ∀ c : G.ConnectedComponent, (G.induce c.supp).IsWpGraph p :=
  SimpleGraph.isWpGraph_iff_forall_connectedComponent G hp

/-! ### 2. Localization Characterization (`theorem_mth1`) -/

section LocalizationChar

private lemma isWellCovered_of_forall_localizeVertex_isWp {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p) (hα : 2 ≤ G.indepNum)
    (hloc : ∀ x : V, (G.localizeVertex x).IsWpGraph p ∧
      (G.localizeVertex x).indepNum = G.indepNum - 1) :
    G.IsWellCovered := by
  refine (isWellCovered_iff_forall_localizeVertex (by omega : 1 < G.indepNum)).mpr fun x ↦ ?_
  have hne : Nonempty {y : V // y ∈ (G.closedNeighborSet x)ᶜ} := (hloc x).1.nonempty
  refine ⟨(isWpGraph_one_iff_isWellCovered (G.localizeVertex x)).mp
    ((hloc x).1.anti le_rfl hp), (hloc x).2⟩

private lemma not_isIsolated_of_forall_localizeVertex_isWp {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : ℕ} (hp : 2 ≤ p) (hα : 2 ≤ G.indepNum)
    (hloc : ∀ x : V, (G.localizeVertex x).IsWpGraph p ∧
      (G.localizeVertex x).indepNum = G.indepNum - 1)
    (v : V) : ¬ G.IsIsolated v := by
  classical
  intro hiso
  obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
  have hvM : v ∈ M := by
    by_contra hvM
    have hins : G.IsIndepSet ((insert v M : Finset V) : Set V) := by
      intro a ha b hb hab
      rw [Finset.coe_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · exact fun h ↦ hiso b h
      · exact fun h ↦ hiso a h.symm
      · exact hM.isIndepSet ha hb hab
    have hle := hins.card_le_indepNum
    rw [Finset.card_insert_of_notMem hvM, maximumIndepSet_card_eq_indepNum M hM] at hle
    omega
  have hMcard : M.card = G.indepNum := maximumIndepSet_card_eq_indepNum M hM
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hvM, hMcard]
    omega : 0 < (M.erase v).card)
  rcases Finset.mem_erase.mp hx with ⟨hxv, _⟩
  have hv_loc : v ∈ (G.closedNeighborSet x)ᶜ := by
    simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
    exact ⟨hxv.symm, fun hadj ↦ hiso x hadj.symm⟩
  apply (hloc x).1.not_isIsolated hp ⟨v, hv_loc⟩
  intro y hadj
  exact hiso y.1 hadj

private lemma isShedding_of_forall_localizeVertex_w2 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hnoiso : ∀ v : V, ¬ G.IsIsolated v)
    (hloc : ∀ x : V, (G.localizeVertex x).IsWpGraph 2 ∧
      (G.localizeVertex x).indepNum = G.indepNum - 1)
    (v : V) : G.IsShedding v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro S hS_sub hS_ind
  by_contra hno
  push Not at hno
  let S_fin : Finset V := Finset.univ.filter (· ∈ S)
  have hmem_S_fin : ∀ {z : V}, z ∈ S_fin ↔ z ∈ S := by
    intro z
    simp [S_fin]
  have hv_not_S : v ∉ S := fun hvS ↦ hS_sub hvS (Or.inl rfl)
  have hno_adj_v : ∀ w ∈ S, ¬ G.Adj v w := fun w hwS hvw ↦ hS_sub hwS (Or.inr hvw)
  have hins_v_ind : G.IsIndepSet ((insert v S_fin : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hno_adj_v b (hmem_S_fin.mp hb)
    · exact fun h ↦ hno_adj_v a (hmem_S_fin.mp ha) h.symm
    · exact hS_ind (hmem_S_fin.mp ha) (hmem_S_fin.mp hb) hab
  have hScard_lt : S_fin.card < G.indepNum := by
    have hle := hins_v_ind.card_le_indepNum
    have hv_not_fin : v ∉ S_fin := fun h ↦ hv_not_S (hmem_S_fin.mp h)
    rw [Finset.card_insert_of_notMem hv_not_fin] at hle
    omega
  have hnbr_hit : ∀ u : V, G.Adj v u → ∃ w ∈ S, G.Adj u w := by
    intro u hvu
    have hnot_ind := hno u hvu
    simp only [IsIndepSet, Set.Pairwise, not_forall, Classical.not_not] at hnot_ind
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := hnot_ind
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact ⟨b, hb, hadj⟩
    · exact ⟨a, ha, hadj.symm⟩
    · exact (hS_ind ha hb hab hadj).elim
  by_cases hSemp : S_fin = ∅
  · apply hnoiso v
    intro u hvu
    obtain ⟨w, hwS, _⟩ := hnbr_hit u hvu
    have hw_fin : w ∈ S_fin := hmem_S_fin.mpr hwS
    rw [hSemp] at hw_fin
    exact Finset.notMem_empty w hw_fin
  · obtain ⟨x, hx_fin⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
    have hxS : x ∈ S := hmem_S_fin.mp hx_fin
    let Gx := G.localizeVertex x
    let S' : Finset {z : V // z ∈ (G.closedNeighborSet x)ᶜ} :=
      (S_fin.erase x).subtype (fun z ↦ z ∈ (G.closedNeighborSet x)ᶜ)
    have hS'_ind : Gx.IsIndepSet (S' : Set {z : V // z ∈ (G.closedNeighborSet x)ᶜ}) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at ha hb
      exact hS_ind (hmem_S_fin.mp ha.2) (hmem_S_fin.mp hb.2) (fun h ↦ hab (Subtype.ext h))
    have hS'_card_lt : S'.card < Gx.indepNum := by
      have hsub_le : S'.card ≤ (S_fin.erase x).card := by
        rw [Finset.card_subtype]
        exact Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem hx_fin] at hsub_le
      have hx_pos : 1 ≤ S_fin.card := Finset.card_pos.mpr ⟨x, hx_fin⟩
      have hαx : Gx.indepNum = G.indepNum - 1 := (hloc x).2
      omega
    obtain ⟨hGxS'_wp, _⟩ := (hloc x).1.localize hS'_ind hS'_card_lt
    have hv_loc_x : v ∈ (G.closedNeighborSet x)ᶜ := by
      simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
      exact ⟨fun h ↦ hv_not_S (h ▸ hxS), fun hxv ↦ hno_adj_v x hxS hxv.symm⟩
    let v_x : {z : V // z ∈ (G.closedNeighborSet x)ᶜ} := ⟨v, hv_loc_x⟩
    have hv_not_S' : v_x ∈ (Gx.setClosedNeighborSet (S' : Set _))ᶜ := by
      simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Finset.mem_coe, not_or,
        not_exists, not_and, v_x]
      refine ⟨fun hv_mem ↦ ?_, fun u hu_mem hux ↦ ?_⟩
      · rw [Finset.mem_subtype, Finset.mem_erase] at hv_mem
        exact hv_not_S (hmem_S_fin.mp hv_mem.2)
      · rw [Finset.mem_subtype, Finset.mem_erase] at hu_mem
        exact hno_adj_v u.1 (hmem_S_fin.mp hu_mem.2) hux.symm
    apply hGxS'_wp.not_isIsolated le_rfl ⟨v_x, hv_not_S'⟩
    intro y hadj
    obtain ⟨w, hwS, hyw⟩ := hnbr_hit y.1.1 hadj
    by_cases hwx : w = x
    · subst hwx
      exact y.1.2 ((G.mem_closedNeighborSet _ _).mpr (Or.inr hyw.symm))
    · have hw_loc_x : w ∈ (G.closedNeighborSet x)ᶜ := by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
        exact ⟨hwx, fun hxw ↦ hS_ind hxS hwS (Ne.symm hwx) hxw⟩
      have hwS' : (⟨w, hw_loc_x⟩ : {z : V // z ∈ (G.closedNeighborSet x)ᶜ}) ∈ S' :=
        Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hwx, hmem_S_fin.mpr hwS⟩)
      exact y.2 ((Gx.mem_setClosedNeighborSet _ _).mpr (Or.inr ⟨⟨w, hw_loc_x⟩, hwS', hyw.symm⟩))

private lemma theorem_mth1_backward_aux :
    ∀ (m : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) {p : ℕ},
      Nat.card V + p = m → 2 ≤ p → 2 ≤ G.indepNum →
      (∀ x : V, (G.localizeVertex x).IsWpGraph p ∧
        (G.localizeVertex x).indepNum = G.indepNum - 1) →
      G.IsWpGraph p := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G p hm hp hα hloc
    have hneV : Nonempty V :=
      (Nat.card_pos_iff.mp (by
        have := G.indepNum_le_homogNum.trans G.homogNum_le_natCard; omega)).1
    have hwc : G.IsWellCovered :=
      isWellCovered_of_forall_localizeVertex_isWp (by omega : 1 ≤ p) hα hloc
    have hnoiso : ∀ v : V, ¬ G.IsIsolated v :=
      not_isIsolated_of_forall_localizeVertex_isWp hp hα hloc
    have hα_del : ∀ v : V, (G.deleteVertex v).indepNum = G.indepNum :=
      fun v ↦ hwc.indepNum_deleteVertex_eq (hnoiso v)
    rw [isWpGraph_iff_forall_deleteVertex G hp]
    intro v
    refine ⟨?_, hα_del v⟩
    have hne_del : Nonempty {y : V // y ≠ v} := by
      have hpos : 0 < (G.deleteVertex v).indepNum := by rw [hα_del v]; omega
      exact (Nat.card_pos_iff.mp (by
        have := (G.deleteVertex v).indepNum_le_homogNum.trans
          (G.deleteVertex v).homogNum_le_natCard
        omega)).1
    by_cases hp2 : p = 2
    · subst hp2
      rw [isWpGraph_one_iff_isWellCovered, isWellCovered_deleteVertex_iff hwc (hnoiso v)]
      exact isShedding_of_forall_localizeVertex_w2 hnoiso hloc v
    · have hp3 : 3 ≤ p := by omega
      have hcard_lt : Nat.card {y : V // y ≠ v} + (p - 1) < m := by
        have hle : Nat.card {y : V // y ≠ v} ≤ Nat.card V :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        omega
      refine ih _ hcard_lt (G.deleteVertex v) rfl (by omega : 2 ≤ p - 1)
        (by rw [hα_del v]; exact hα) fun x ↦ ?_
      by_cases hadj : G.Adj v x.1
      · let e : (G.deleteVertex v).localizeVertex x ≃g G.localizeVertex x.1 :=
          localizeDeleteVertexIsoOfAdj hadj
        refine ⟨(e.isWpGraph_iff (p - 1)).mpr ((hloc x.1).1.anti (by omega) (by omega)), ?_⟩
        rw [indepNum_congr e, (hloc x.1).2, hα_del v]
      · have hvx : v ∉ G.closedNeighborSet x.1 := by
          simp only [mem_closedNeighborSet, not_or]
          exact ⟨fun h ↦ x.2 h.symm, fun h ↦ hadj h.symm⟩
        let e : (G.deleteVertex v).localizeVertex x ≃g
            (G.localizeVertex x.1).deleteVertex ⟨v, hvx⟩ :=
          localizeDeleteVertexIsoOfNotAdj hvx
        obtain ⟨hdel_wp, hdel_α⟩ := (hloc x.1).1.deleteVertex (by omega : 2 ≤ p) ⟨v, hvx⟩
        refine ⟨(e.isWpGraph_iff (p - 1)).mpr hdel_wp, ?_⟩
        rw [indepNum_congr e, hdel_α, (hloc x.1).2, hα_del v]

/-- For a finite graph $G$ with $\alpha(G) \ge 2$ and $p \ge 1$, $G \in \mathbf{W}_p$ if and
only if $G_x \in \mathbf{W}_p$ and $\alpha(G_x) = \alpha(G) - 1$ for every $x \in V(G)$. -/
theorem theorem_mth1 {V : Type*} [Finite V] (G : SimpleGraph V) {p : ℕ} (hp : 1 ≤ p)
    (hα : 2 ≤ G.indepNum) :
    G.IsWpGraph p ↔
      ∀ x : V, (G.localizeVertex x).IsWpGraph p ∧
        (G.localizeVertex x).indepNum = G.indepNum - 1 := by
  have hneV : Nonempty V :=
    (Nat.card_pos_iff.mp (by
      have := G.indepNum_le_homogNum.trans G.homogNum_le_natCard; omega)).1
  constructor
  · intro hG x
    have hwc : G.IsWellCovered :=
      (isWpGraph_one_iff_isWellCovered G).mp (hG.anti le_rfl hp)
    exact ⟨hG.localizeVertex (by omega : 1 < G.indepNum) x,
      ((isWellCovered_iff_forall_localizeVertex (by omega : 1 < G.indepNum)).mp hwc x).2⟩
  · intro hloc
    by_cases hp1 : p = 1
    · subst hp1
      have hwc : G.IsWellCovered := isWellCovered_of_forall_localizeVertex_isWp le_rfl hα hloc
      exact (isWpGraph_one_iff_isWellCovered G).mpr hwc
    · exact theorem_mth1_backward_aux (Nat.card V + p) G rfl (by omega : 2 ≤ p) hα hloc

end LocalizationChar

/-! ### 3. Vertex-Deletion Characterization (`theorem_mainthm`) -/

section VertexDeletionChar

/-- A vertex `v` is not in the closed neighborhood of the image of any vertex subset of `G_v`. -/
lemma mem_compl_closedNeighborSet_image_of_localizeVertex {V : Type*}
    {G : SimpleGraph V} {v : V}
    (S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) :
    v ∈ (G.setClosedNeighborSet (Subtype.val ''
      (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ})))ᶜ := by
  simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_image, Finset.mem_coe,
    not_or, not_exists, not_and]
  refine ⟨fun u _ huv ↦ u.2 (Or.inl huv), ?_⟩
  rintro _ ⟨u, _, rfl⟩ huv
  exact u.2 (Or.inr huv.symm)

private lemma mem_openNeighborFinset_singleton_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (v w : V) :
    w ∈ G.openNeighborFinset {v} ↔ G.Adj v w := by
  rw [mem_openNeighborFinset_iff]
  simp only [Finset.mem_singleton, exists_eq_left]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩

private lemma card_sdiff_openNeighborFinset_eq_localize_openNeighborFinset {V : Type*}
    [Finite V] [DecidableEq V] (G : SimpleGraph V) (v : V)
    (S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) :
    ((G.openNeighborFinset {v}) \
      G.openNeighborFinset (S.map ⟨Subtype.val, Subtype.val_injective⟩)).card =
      ((G.localize (Subtype.val ''
        (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).openNeighborFinset
          {⟨v, mem_compl_closedNeighborSet_image_of_localizeVertex S⟩}).card := by
  classical
  let emb : {x : V // x ∈ (G.closedNeighborSet v)ᶜ} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.card_bij
    (fun w hw ↦ ⟨w, by
      rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNotOpen⟩
      have hvw : G.Adj v w := (mem_openNeighborFinset_singleton_iff G v w).mp hwN
      simp only [Set.mem_compl_iff, mem_setClosedNeighborSet, Set.mem_image, Finset.mem_coe,
        not_or, not_exists, not_and]
      have hw_not_map : w ∉ S.map emb := by
        simp only [Finset.mem_map, not_exists, not_and, emb]
        intro u _ huw
        have huw' : u.1 = w := huw
        exact u.2 (huw' ▸ Or.inr hvw)
      refine ⟨fun u hu huw ↦ hw_not_map (Finset.mem_map.mpr ⟨u, hu, huw⟩), ?_⟩
      rintro _ ⟨u, hu, rfl⟩ huw
      apply hwNotOpen
      rw [mem_openNeighborFinset_iff]
      refine ⟨hw_not_map, u.1, Finset.mem_map.mpr ⟨u, hu, rfl⟩, huw⟩⟩)
    (fun w hw ↦ by
      rw [mem_openNeighborFinset_singleton_iff]
      exact (mem_openNeighborFinset_singleton_iff G v w).mp (Finset.mem_sdiff.mp hw).1)
    (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun y hy ↦ by
      rw [mem_openNeighborFinset_singleton_iff] at hy
      refine ⟨y.1, Finset.mem_sdiff.mpr
        ⟨(mem_openNeighborFinset_singleton_iff G v y.1).mpr hy, fun hopen ↦ ?_⟩, rfl⟩
      rcases (mem_openNeighborFinset_iff.mp hopen).2 with ⟨u, huMap, huy⟩
      rcases Finset.mem_map.mp huMap with ⟨u', hu', rfl⟩
      exact y.2 ((G.mem_setClosedNeighborSet _ _).mpr
        (Or.inr ⟨u'.1, ⟨u', Finset.mem_coe.mpr hu', rfl⟩, huy⟩)))

private lemma theorem_mainthm_a_imp_b {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {p : ℕ}
    (hp : 1 ≤ p) (hG : G.IsWpGraph p) {v : V} (hv : ¬ G.IsIsolated v)
    (hGv : (G.deleteVertex v).IsWpGraph p) :
    ∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
      (G.localizeVertex v).IsIndepSet (S : Set _) →
      p ≤ ((G.openNeighborFinset {v}) \
        G.openNeighborFinset (S.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hneV : Nonempty V := hG.nonempty
  have hwc : G.IsWellCovered :=
    (isWpGraph_one_iff_isWellCovered G).mp (hG.anti le_rfl hp)
  have hα_del : (G.deleteVertex v).indepNum = G.indepNum :=
    hwc.indepNum_deleteVertex_eq hv
  intro S hS
  by_contra hlt
  let emb : {x : V // x ∈ (G.closedNeighborSet v)ᶜ} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let D : Finset V := (G.openNeighborFinset {v}) \ G.openNeighborFinset (S.map emb)
  let t : ℕ := D.card
  have ht_lt : t < p := by simpa [D, t, emb] using hlt
  let eD : Fin t ≃ D := Fintype.equivOfCardEq (by simp [t])
  let embDel : {x : V // x ∈ (G.closedNeighborSet v)ᶜ} ↪
      {y : V // y ≠ v} :=
    ⟨fun x ↦ ⟨x.1, fun h ↦ x.2 (Or.inl h)⟩,
      fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let A : Fin (t + 1) → Finset {y : V // y ≠ v} := fun i ↦
    if h : i.1 < t then
      {⟨(eD ⟨i.1, h⟩).1, by
        have hvw : G.Adj v (eD ⟨i.1, h⟩).1 :=
          (mem_openNeighborFinset_singleton_iff G v _).mp
            (Finset.mem_sdiff.mp (eD ⟨i.1, h⟩).2).1
        exact (G.ne_of_adj hvw).symm⟩}
    else
      S.map embDel
  have hAind : ∀ i, (G.deleteVertex v).IsIndepSet (A i : Set {y : V // y ≠ v}) := by
    intro i
    dsimp only [A]
    split_ifs with h
    · simp
    · intro a ha b hb hab
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, embDel] at ha hb
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨w, hw, rfl⟩
      exact hS hu hw (fun h' ↦ hab (congrArg embDel h'))
  have hAdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    dsimp only [Function.onFun, A]
    split_ifs with hi hj1 hj2
    · rw [Finset.disjoint_singleton]
      intro hsub
      have heq : eD ⟨i.1, hi⟩ = eD ⟨j.1, hj1⟩ :=
        Subtype.ext (Subtype.mk.inj hsub)
      exact hij (Fin.ext (Fin.mk.inj (eD.injective heq)))
    · rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_map, not_exists, not_and, embDel]
      intro u _ hval
      have hvw : G.Adj v (eD ⟨i.1, hi⟩).1 :=
        (mem_openNeighborFinset_singleton_iff G v _).mp
          (Finset.mem_sdiff.mp (eD ⟨i.1, hi⟩).2).1
      have hvu : G.Adj v u.1 := by
        have hval' : u.1 = (eD ⟨i.1, hi⟩).1 := Subtype.mk.inj hval
        exact hval' ▸ hvw
      exact u.2 (Or.inr hvu)
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_map, not_exists, not_and, embDel]
      intro u _ hval
      have hvw : G.Adj v (eD ⟨j.1, hj2⟩).1 :=
        (mem_openNeighborFinset_singleton_iff G v _).mp
          (Finset.mem_sdiff.mp (eD ⟨j.1, hj2⟩).2).1
      have hvu : G.Adj v u.1 := by
        have hval' : u.1 = (eD ⟨j.1, hj2⟩).1 := Subtype.mk.inj hval
        exact hval' ▸ hvw
      exact u.2 (Or.inr hvu)
    · exfalso
      apply hij
      apply Fin.ext
      omega
  have hGv_t1 : (G.deleteVertex v).IsWpGraph (t + 1) :=
    hGv.anti (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ p)
  obtain ⟨_, _, hExtend⟩ := (isWpGraph_iff (G.deleteVertex v) (t + 1)).mp hGv_t1
  obtain ⟨M, hMmax, hMdisj, hMsub⟩ := hExtend A hAind hAdisj
  let lastIdx : Fin (t + 1) := ⟨t, by omega⟩
  let M_last : Finset V := (M lastIdx).map ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not_M : v ∉ M_last := by
    simp only [M_last, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ huv
    exact u.2 huv
  have hins_ind : G.IsIndepSet ((insert v M_last : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [Finset.coe_insert] at ha hb
    rcases ha with hav | ha <;> rcases hb with hbv | hb
    · exact (hab (hav.trans hbv.symm)).elim
    · intro hab_adj
      have hvb : G.Adj v b := hav ▸ hab_adj
      rcases Finset.mem_map.mp hb with ⟨w_del, hwM, rfl⟩
      by_cases hopen : w_del.1 ∈ G.openNeighborFinset (S.map emb)
      · rcases (mem_openNeighborFinset_iff.mp hopen).2 with ⟨u, huS, huw⟩
        rcases Finset.mem_map.mp huS with ⟨u', hu', rfl⟩
        have hu'_mem : embDel u' ∈ M lastIdx := hMsub lastIdx (by
          dsimp only [A, lastIdx]
          rw [dite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim)]
          exact Finset.mem_map.mpr ⟨u', hu', rfl⟩)
        exact (hMmax lastIdx).1 hu'_mem hwM
          (fun h ↦ (G.ne_of_adj huw) (Subtype.mk.inj h)) huw
      · have hwD : w_del.1 ∈ D :=
          Finset.mem_sdiff.mpr ⟨(mem_openNeighborFinset_singleton_iff G v _).mpr hvb, hopen⟩
        let k : Fin t := eD.symm ⟨w_del.1, hwD⟩
        have hwk : (eD k).1 = w_del.1 := by simp [k]
        have hsubk := hMsub ⟨k.1, by omega⟩
        dsimp only [A] at hsubk
        split_ifs at hsubk with h_if
        · have hmem_k : w_del ∈ M ⟨k.1, by omega⟩ := by
            have h1 := Finset.singleton_subset_iff.mp hsubk
            convert h1 using 1
            exact Subtype.ext hwk.symm
          have hne_idx : (⟨k.1, by omega⟩ : Fin (t + 1)) ≠ lastIdx := by
            intro h
            have := congrArg Fin.val h
            dsimp only [lastIdx] at this
            omega
          exact Finset.disjoint_left.mp (hMdisj hne_idx) hmem_k hwM
        · exact (h_if k.2).elim
    · intro hab_adj
      have hva : G.Adj v a := (hbv ▸ hab_adj).symm
      rcases Finset.mem_map.mp ha with ⟨w_del, hwM, rfl⟩
      by_cases hopen : w_del.1 ∈ G.openNeighborFinset (S.map emb)
      · rcases (mem_openNeighborFinset_iff.mp hopen).2 with ⟨u, huS, huw⟩
        rcases Finset.mem_map.mp huS with ⟨u', hu', rfl⟩
        have hu'_mem : embDel u' ∈ M lastIdx := hMsub lastIdx (by
          dsimp only [A, lastIdx]
          rw [dite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim)]
          exact Finset.mem_map.mpr ⟨u', hu', rfl⟩)
        exact (hMmax lastIdx).1 hu'_mem hwM
          (fun h ↦ (G.ne_of_adj huw) (Subtype.mk.inj h)) huw
      · have hwD : w_del.1 ∈ D :=
          Finset.mem_sdiff.mpr ⟨(mem_openNeighborFinset_singleton_iff G v _).mpr hva, hopen⟩
        let k : Fin t := eD.symm ⟨w_del.1, hwD⟩
        have hwk : (eD k).1 = w_del.1 := by simp [k]
        have hsubk := hMsub ⟨k.1, by omega⟩
        dsimp only [A] at hsubk
        split_ifs at hsubk with h_if
        · have hmem_k : w_del ∈ M ⟨k.1, by omega⟩ := by
            have h1 := Finset.singleton_subset_iff.mp hsubk
            convert h1 using 1
            exact Subtype.ext hwk.symm
          have hne_idx : (⟨k.1, by omega⟩ : Fin (t + 1)) ≠ lastIdx := by
            intro h
            have := congrArg Fin.val h
            dsimp only [lastIdx] at this
            omega
          exact Finset.disjoint_left.mp (hMdisj hne_idx) hmem_k hwM
        · exact (h_if k.2).elim
    · rcases Finset.mem_map.mp ha with ⟨a', haM, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hbM, rfl⟩
      exact (hMmax lastIdx).1 haM hbM (fun h ↦ hab (congrArg Subtype.val h))
  have hle := hins_ind.card_le_indepNum
  rw [Finset.card_insert_of_notMem hv_not_M, Finset.card_map, (hMmax lastIdx).2, hα_del] at hle
  omega

private lemma theorem_mainthm_b_imp_a :
    ∀ (k : ℕ) {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ},
      G.indepNum = k → 1 ≤ p → G.IsWpGraph p →
      ∀ {v : V}, ¬ G.IsIsolated v →
      (∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet (S : Set _) →
        p ≤ ((G.openNeighborFinset {v}) \
          G.openNeighborFinset (S.map ⟨Subtype.val, Subtype.val_injective⟩)).card) →
      (G.deleteVertex v).IsWpGraph p := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ _ G p hk hp hG v hv hb
    let hFin : Fintype V := Fintype.ofFinite V
    have hneV : Nonempty V := hG.nonempty
    have hwc : G.IsWellCovered :=
      (isWpGraph_one_iff_isWellCovered G).mp (hG.anti le_rfl hp)
    have hα_del : (G.deleteVertex v).indepNum = G.indepNum :=
      hwc.indepNum_deleteVertex_eq hv
    have hα_pos : 1 ≤ G.indepNum := by
      obtain ⟨x⟩ := hneV
      have hle := (by simp : G.IsIndepSet (({x} : Finset V) : Set V)).card_le_indepNum
      simp at hle
      omega
    have hne_del : Nonempty {y : V // y ≠ v} := by
      have hpos : 0 < (G.deleteVertex v).indepNum := by rw [hα_del]; omega
      exact (Nat.card_pos_iff.mp (by
        have := (G.deleteVertex v).indepNum_le_homogNum.trans
          (G.deleteVertex v).homogNum_le_natCard
        omega)).1
    by_cases hp1 : p = 1
    · subst hp1
      rw [isWpGraph_one_iff_isWellCovered, isWellCovered_deleteVertex_iff hwc hv]
      intro S hS_sub hS_ind
      let S_loc : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ} :=
        ({x : {x : V // x ∈ (G.closedNeighborSet v)ᶜ} | x.1 ∈ S} : Set _).toFinset
      have hS_loc_ind : (G.localizeVertex v).IsIndepSet (S_loc : Set _) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Set.mem_toFinset] at ha hb
        exact hS_ind ha hb (fun h ↦ hab (Subtype.ext h))
      have hcard_pos : 0 < ((G.openNeighborFinset {v}) \
          G.openNeighborFinset (S_loc.map ⟨Subtype.val, Subtype.val_injective⟩)).card := by
        have := hb S_loc hS_loc_ind
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
      rcases Finset.mem_sdiff.mp hu with ⟨huN, huNotOpen⟩
      have hvu : G.Adj v u := (mem_openNeighborFinset_singleton_iff G v u).mp huN
      refine ⟨u, hvu, fun a ha b hb hab ↦ ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · intro hub
        apply huNotOpen
        rw [mem_openNeighborFinset_iff]
        refine ⟨?_, b, ?_, hub.symm⟩
        · simp only [Finset.mem_map, not_exists, not_and]
          intro z _ hzu
          have hzu' : z.1 = a := hzu
          exact z.2 (hzu' ▸ Or.inr hvu)
        · exact Finset.mem_map.mpr
            ⟨⟨b, hS_sub hb⟩, Set.mem_toFinset.mpr hb, rfl⟩
      · intro hau
        apply huNotOpen
        rw [mem_openNeighborFinset_iff]
        refine ⟨?_, a, ?_, hau⟩
        · simp only [Finset.mem_map, not_exists, not_and]
          intro z _ hzu
          have hzu' : z.1 = b := hzu
          exact z.2 (hzu' ▸ Or.inr hvu)
        · exact Finset.mem_map.mpr
            ⟨⟨a, hS_sub ha⟩, Set.mem_toFinset.mpr ha, rfl⟩
      · exact hS_ind ha hb hab
    · have hp2 : 2 ≤ p := by omega
      have hcard_del : p ≤ Nat.card {y : V // y ≠ v} := by
        have hb0 := hb (∅ : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}) (by simp)
        have hopen0 : G.openNeighborFinset
            ((∅ : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ}).map
              ⟨Subtype.val, Subtype.val_injective⟩) = ∅ := by
          ext x
          simp
        rw [hopen0, Finset.sdiff_empty] at hb0
        have hsub : G.openNeighborFinset {v} ⊆ (@Finset.univ V hFin).erase v := fun u hu ↦
          Finset.mem_erase.mpr
            ⟨(G.ne_of_adj ((mem_openNeighborFinset_singleton_iff G v u).mp hu)).symm,
              @Finset.mem_univ V hFin u⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (@Finset.mem_univ V hFin v), @Finset.card_univ V hFin,
          ← @Nat.card_eq_fintype_card V hFin] at hle
        have hdel_c : Nat.card {y : V // y ≠ v} = Nat.card V - 1 := by
          let hFinDel : Fintype {y : V // y ≠ v} :=
            @Subtype.fintype V _ (Classical.decPred _) hFin
          rw [@Nat.card_eq_fintype_card _ hFinDel, @Nat.card_eq_fintype_card V hFin,
            @Fintype.card_subtype V hFin (fun y : V ↦ y ≠ v) hFinDel
              (Classical.decPred _), ← @Finset.card_univ V hFin]
          convert Finset.card_erase_of_mem (@Finset.mem_univ V hFin v) using 2
          ext y
          simp
        omega
      by_cases hα1 : G.indepNum = 1
      · have htop : G.deleteVertex v = ⊤ := by
          ext a b
          simp only [deleteVertex_adj, top_adj]
          refine ⟨fun hab ↦ fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), fun hab ↦ ?_⟩
          by_contra hnot
          have hind2 : G.IsIndepSet (({a.1, b.1} : Finset V) : Set V) := by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hxy rfl).elim
            · exact hnot
            · exact fun h ↦ hnot h.symm
            · exact (hxy rfl).elim
          have hle2 := hind2.card_le_indepNum
          rw [Finset.card_pair (fun h ↦ hab (Subtype.ext h)), hα1] at hle2
          omega
        rw [htop]
        exact isWpGraph_completeGraph hp hcard_del
      · have hα2 : 2 ≤ G.indepNum := by omega
        rw [theorem_mth1 (G.deleteVertex v) hp (by rw [hα_del]; exact hα2)]
        intro x
        by_cases hadj : G.Adj v x.1
        · let e : (G.deleteVertex v).localizeVertex x ≃g G.localizeVertex x.1 :=
            localizeDeleteVertexIsoOfAdj hadj
          obtain ⟨hGx_wp, hGx_α⟩ := (theorem_mth1 G hp hα2).mp hG x.1
          refine ⟨(e.isWpGraph_iff p).mpr hGx_wp, ?_⟩
          rw [indepNum_congr e, hGx_α, hα_del]
        · have hvx : v ∉ G.closedNeighborSet x.1 := by
            simp only [mem_closedNeighborSet, not_or]
            exact ⟨fun h ↦ x.2 h.symm, fun h ↦ hadj h.symm⟩
          have hxv : x.1 ∈ (G.closedNeighborSet v)ᶜ := by
            simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
            exact ⟨x.2, hadj⟩
          let Gx := G.localizeVertex x.1
          let v' : {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ} := ⟨v, hvx⟩
          obtain ⟨hGx_wp, hGx_α⟩ := (theorem_mth1 G hp hα2).mp hG x.1
          have hv'_not_iso : ¬ Gx.IsIsolated v' := hGx_wp.not_isIsolated hp2 v'
          have hGx_del_wp : (Gx.deleteVertex v').IsWpGraph p := by
            refine ih Gx.indepNum (by rw [hGx_α, ← hk]; omega) rfl hp hGx_wp hv'_not_iso
              fun S' hS' ↦ ?_
            let emb' : {z : {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ} //
                z ∈ (Gx.closedNeighborSet v')ᶜ} ↪
                {y : V // y ∈ (G.closedNeighborSet v)ᶜ} :=
              ⟨fun z ↦ ⟨z.1.1, by
                have hz := z.2
                simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or, Gx, v'] at hz ⊢
                exact ⟨fun h ↦ hz.1 (Subtype.ext h), hz.2⟩⟩,
                fun z₁ z₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
            let S : Finset {y : V // y ∈ (G.closedNeighborSet v)ᶜ} :=
              insert ⟨x.1, hxv⟩ (S'.map emb')
            have hS_ind : (G.localizeVertex v).IsIndepSet (S : Set _) := by
              intro a ha b hb hab
              rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_map] at ha hb
              rcases ha with rfl | ⟨z₁, hz₁, rfl⟩ <;> rcases hb with rfl | ⟨z₂, hz₂, rfl⟩
              · exact (hab rfl).elim
              · intro hxz
                exact z₂.1.2 (Or.inr hxz)
              · intro hzx
                exact z₁.1.2 (Or.inr hzx.symm)
              · exact hS' hz₁ hz₂ (fun h ↦ hab (congrArg emb' h))
            have hbS := hb S hS_ind
            have hw_loc_of_mem :
                ∀ w ∈ (G.openNeighborFinset {v}) \
                  G.openNeighborFinset (S.map ⟨Subtype.val, Subtype.val_injective⟩),
                  w ∈ (G.closedNeighborSet x.1)ᶜ := by
              intro w hw
              rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNotOpen⟩
              have hvw : G.Adj v w := (mem_openNeighborFinset_singleton_iff G v w).mp hwN
              simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or]
              refine ⟨fun h ↦ hadj (h ▸ hvw), fun hxw ↦ hwNotOpen ?_⟩
              rw [mem_openNeighborFinset_iff]
              refine ⟨?_, x.1, Finset.mem_map.mpr
                ⟨⟨x.1, hxv⟩, Finset.mem_insert_self _ _, rfl⟩, hxw⟩
              simp only [Finset.mem_map, not_exists, not_and]
              intro u _ huw
              have huw' : u.1 = w := huw
              exact u.2 (huw' ▸ Or.inr hvw)
            have hle_inj := Finset.card_le_card_of_injOn
              (t := Gx.openNeighborFinset {v'} \
                Gx.openNeighborFinset (S'.map ⟨Subtype.val, Subtype.val_injective⟩))
              (fun w ↦ if hw : w ∈ (G.closedNeighborSet x.1)ᶜ then
                (⟨w, hw⟩ : {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ}) else v')
              (fun w hw ↦ by
                dsimp only
                have hw_loc := hw_loc_of_mem w hw
                split_ifs
                rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNotOpen⟩
                have hvw : G.Adj v w := (mem_openNeighborFinset_singleton_iff G v w).mp hwN
                refine Finset.mem_sdiff.mpr
                  ⟨(mem_openNeighborFinset_singleton_iff Gx v' _).mpr hvw, fun hopen' ↦ ?_⟩
                rcases (mem_openNeighborFinset_iff.mp hopen').2 with ⟨u', hu'Map, hu'w⟩
                rcases Finset.mem_map.mp hu'Map with ⟨z, hzS', rfl⟩
                apply hwNotOpen
                rw [mem_openNeighborFinset_iff]
                refine ⟨?_, z.1.1, Finset.mem_map.mpr ⟨emb' z,
                  Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨z, hzS', rfl⟩), rfl⟩, hu'w⟩
                simp only [Finset.mem_map, not_exists, not_and]
                intro u _ huw
                have huw' : u.1 = w := huw
                exact u.2 (huw' ▸ Or.inr hvw))
              (fun w₁ hw₁ w₂ hw₂ h ↦ by
                dsimp only at h
                have hw₁_loc := hw_loc_of_mem w₁ hw₁
                have hw₂_loc := hw_loc_of_mem w₂ hw₂
                split_ifs at h
                exact Subtype.mk.inj h)
            refine hbS.trans ?_
            convert hle_inj
          let e : (G.deleteVertex v).localizeVertex x ≃g Gx.deleteVertex v' :=
            localizeDeleteVertexIsoOfNotAdj hvx
          have hne_Gx : Nonempty {y : V // y ∈ (G.closedNeighborSet x.1)ᶜ} :=
            hGx_wp.nonempty
          have hwc_Gx : Gx.IsWellCovered :=
            (isWpGraph_one_iff_isWellCovered Gx).mp (hGx_wp.anti le_rfl hp)
          refine ⟨(e.isWpGraph_iff p).mpr hGx_del_wp, ?_⟩
          rw [indepNum_congr e, hwc_Gx.indepNum_deleteVertex_eq hv'_not_iso, hGx_α, hα_del]

/-- Let $p \ge 1$, $G \in \mathbf{W}_p$, and $v \in V(G)$ be a non-isolated vertex. Then the
following conditions are equivalent:
(a) $G - v \in \mathbf{W}_p$;
(b) $|N_G(v) \setminus N_G(S)| \ge p$ for every independent set $S$ of $G_v$;
(c) there is no independent set $S$ of $G_v$ such that $|N_{G_S}(v)| \le p - 1$. -/
theorem theorem_mainthm {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {p : ℕ}
    (hp : 1 ≤ p) (hG : G.IsWpGraph p) {v : V} (hv : ¬ G.IsIsolated v) :
    ((G.deleteVertex v).IsWpGraph p ↔
      ∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet (S : Set _) →
        p ≤ ((G.openNeighborFinset {v}) \
          G.openNeighborFinset (S.map ⟨Subtype.val, Subtype.val_injective⟩)).card) ∧
    ((∀ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet (S : Set _) →
        p ≤ ((G.openNeighborFinset {v}) \
          G.openNeighborFinset (S.map ⟨Subtype.val, Subtype.val_injective⟩)).card) ↔
      ¬ ∃ S : Finset {x : V // x ∈ (G.closedNeighborSet v)ᶜ},
        (G.localizeVertex v).IsIndepSet (S : Set _) ∧
        ((G.localize (Subtype.val ''
          (S : Set {x : V // x ∈ (G.closedNeighborSet v)ᶜ}))).openNeighborFinset
            {⟨v, mem_compl_closedNeighborSet_image_of_localizeVertex S⟩}).card ≤ p - 1) := by
  refine ⟨⟨theorem_mainthm_a_imp_b hp hG hv,
    theorem_mainthm_b_imp_a G.indepNum rfl hp hG hv⟩, ?_⟩
  constructor
  · intro hb ⟨S, hS, hdeg⟩
    have hge := hb S hS
    rw [card_sdiff_openNeighborFinset_eq_localize_openNeighborFinset G v S] at hge
    omega
  · intro hnot S hS
    by_contra hlt
    apply hnot
    refine ⟨S, hS, ?_⟩
    rw [← card_sdiff_openNeighborFinset_eq_localize_openNeighborFinset G v S]
    omega

end VertexDeletionChar

end Papers.arxiv_2509_03847
