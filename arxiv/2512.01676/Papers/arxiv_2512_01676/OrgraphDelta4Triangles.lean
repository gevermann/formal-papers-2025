module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup
public import Papers.arxiv_2512_01676.OrgraphDelta4Cuts
public import Papers.arxiv_2512_01676.OrgraphDelta4Regular
public import Papers.arxiv_2512_01676.OrgraphDelta4Reducible

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Triangle Structure and Neighborhood Matching (Claims H–M)

This module proves Claims H, I, J, K, L, and M of `arXiv:2512.01676v1` for a 2-regular minimal
counterexample `D` to Theorem `main4`: forbidding transitive triangles (Claim H), induced `H₂` or
`H₃` subdigraphs (Claim I), the 4-vertex digraph `Q` (Claim J), `(3, 3)` reducible pairs with at
most 8 internal arcs (Claim K), showing every arc lies in a unique directed 3-cycle (Claim L), and
showing every vertex neighborhood in `UG(D)` induces a 1-regular matching of size 2 (Claim M).

## Main declarations

- `claimH_no_transitive_triangle`
- `claimI_no_induced_H2_H3`
- `claimJ_no_subgraph_Q`
- `claimK_no_reducible_3_3`
- `claimL_unique_three_cycle_of_adj`
- `claimM_neighborSet_ncard`, `claimM_degree_four`, `claimM_unique_three_cycle_undirected`,
  `claimM_nbr_induced_matching`, `claimM_nbr_matching_equiv`

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  Claims H, I, J, K, L, and M (lines 1152–1399).

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

/-! ### Section 1: Claims H, I, J, and K -/

section ClaimsHIJK

private lemma forall_inNeighbor_pair {V : Type u} [Fintype V] {D : Digraph V} {v a b : V}
    (hin : D.inDegree v = 2) (hab : a ≠ b) (ha : D.Adj a v) (hb : D.Adj b v) :
    ∀ z : V, D.Adj z v → z = a ∨ z = b := by
  have heq : ({a, b} : Set V) = D.inNeighborSet v := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro z (rfl | rfl); exacts [ha, hb]
    · rw [← Digraph.inDegree_eq_ncard, hin, Set.ncard_pair hab]
  intro z hz
  change z ∈ D.inNeighborSet v at hz
  rwa [← heq] at hz

private lemma forall_outNeighbor_pair {V : Type u} [Fintype V] {D : Digraph V} {v a b : V}
    (hout : D.outDegree v = 2) (hab : a ≠ b) (ha : D.Adj v a) (hb : D.Adj v b) :
    ∀ z : V, D.Adj v z → z = a ∨ z = b := by
  have heq : ({a, b} : Set V) = D.outNeighborSet v := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro z (rfl | rfl); exacts [ha, hb]
    · rw [← Digraph.outDegree_eq_ncard, hout, Set.ncard_pair hab]
  intro z hz
  change z ∈ D.outNeighborSet v at hz
  rwa [← heq] at hz

private lemma exists_other_inNeighbor_of_two {V : Type u} [Fintype V] {D : Digraph V} {v a : V}
    (hin : D.inDegree v = 2) (ha : D.Adj a v) :
    ∃ b : V, b ≠ a ∧ D.Adj b v ∧ ∀ z : V, D.Adj z v → z = a ∨ z = b := by
  have hnc : (D.inNeighborSet v \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.toFinite _),
      Set.ncard_singleton, ← Digraph.inDegree_eq_ncard, hin]
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hnc
  have hb_mem : b ∈ D.inNeighborSet v \ {a} := hb_eq.symm ▸ Set.mem_singleton b
  have hba : b ≠ a := hb_mem.2
  exact ⟨b, hba, hb_mem.1, forall_inNeighbor_pair hin hba.symm ha hb_mem.1⟩

private lemma exists_other_outNeighbor_of_two {V : Type u} [Fintype V] {D : Digraph V} {v a : V}
    (hout : D.outDegree v = 2) (ha : D.Adj v a) :
    ∃ b : V, b ≠ a ∧ D.Adj v b ∧ ∀ z : V, D.Adj v z → z = a ∨ z = b := by
  have hnc : (D.outNeighborSet v \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.toFinite _),
      Set.ncard_singleton, ← Digraph.outDegree_eq_ncard, hout]
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hnc
  have hb_mem : b ∈ D.outNeighborSet v \ {a} := hb_eq.symm ▸ Set.mem_singleton b
  have hba : b ≠ a := hb_mem.2
  exact ⟨b, hba, hb_mem.1, forall_outNeighbor_pair hout hba.symm ha hb_mem.1⟩

private lemma exists_pair_inNeighbor_of_two {V : Type u} [Fintype V] {D : Digraph V} {v : V}
    (hin : D.inDegree v = 2) :
    ∃ a b : V, a ≠ b ∧ D.Adj a v ∧ D.Adj b v ∧ ∀ z : V, D.Adj z v → z = a ∨ z = b := by
  have hnc : (D.inNeighborSet v).ncard = 2 := by rwa [← Digraph.inDegree_eq_ncard]
  obtain ⟨a, b, hab, heq⟩ := Set.ncard_eq_two.mp hnc
  have ha : D.Adj a v := by change a ∈ D.inNeighborSet v; rw [heq]; simp
  have hb : D.Adj b v := by change b ∈ D.inNeighborSet v; rw [heq]; simp
  exact ⟨a, b, hab, ha, hb, forall_inNeighbor_pair hin hab ha hb⟩

/-- **Claim H**: `D` contains no transitive triangle (no acyclic orientation of a `3`-cycle). -/
theorem claimH_no_transitive_triangle {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) :
    ¬ ∃ x u v : V, D.Adj x u ∧ D.Adj u v ∧ D.Adj x v := by
  classical
  rintro ⟨x, u, v, hxu, huv, hxv⟩
  have hreg := claimF_two_regular hmin
  obtain ⟨y, hyx, hyu, hu_in⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq u) hxu
  have hne_xu : x ≠ u := hmin.isLoopless.ne_of_adj hxu
  have hne_xv : x ≠ v := hmin.isLoopless.ne_of_adj hxv
  have hne_uv : u ≠ v := hmin.isLoopless.ne_of_adj huv
  have hne_yu : y ≠ u := hmin.isLoopless.ne_of_adj hyu
  have hne_yv : y ≠ v := fun h ↦ hmin.isOriented.not_adj_symm huv (h ▸ hyu)
  have hv_in := forall_inNeighbor_pair (hreg.inDegree_eq v) hne_xu hxv huv
  let X : Set V := {x, y}
  let Y : Set V := {u, v}
  have hdisj : Disjoint X Y := by
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with rfl | rfl <;> rcases hzY with rfl | rfl
    · exact hne_xu rfl
    · exact hne_xv rfl
    · exact hne_yu rfl
    · exact hne_yv rfl
  let rk : V → ℕ := fun z ↦ if z = u then 0 else 1
  have hred : IsReduciblePair D X Y := by
    refine isReduciblePair_of_in_rank hdisj rk fun z hz w hwz ↦ ?_
    rcases hz with hzu | hzv
    · rw [hzu] at hwz; exact .inl (hu_in w hwz)
    · rw [hzv] at hwz
      rcases hv_in w hwz with rfl | rfl
      · exact .inl (.inl rfl)
      · have hzv' : z = v := hzv
        exact .inr ⟨.inl rfl, by rw [hzv']; simp [rk, hne_uv.symm]⟩
  exact claimG_b hmin ⟨X, Y, hred, Set.ncard_pair hyx.symm, Set.ncard_pair hne_uv⟩

/-- **Claim I**: `D` contains no induced subdigraph isomorphic to `H₂` or `H₃`. -/
theorem claimI_no_induced_H2_H3 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (S : Set V) :
    IsEmpty ((D.induce S).Iso H2) ∧ IsEmpty ((D.induce S).Iso H3) := by
  refine ⟨⟨fun φ ↦ ?_⟩, ⟨fun φ ↦ ?_⟩⟩
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := H2_has_transitive_triangle
    exact claimH_no_transitive_triangle hmin
      ⟨(φ.symm a).1, (φ.symm b).1, (φ.symm c).1,
        Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hab),
        Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hbc),
        Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hac)⟩
  · obtain ⟨a, b, c, hab, hbc, hac⟩ := H3_has_transitive_triangle
    exact claimH_no_transitive_triangle hmin
      ⟨(φ.symm a).1, (φ.symm b).1, (φ.symm c).1,
        Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hab),
        Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hbc),
        Digraph.induce_adj.mp (φ.symm.map_rel_iff.mpr hac)⟩

/-- **Claim J**: `D` contains no subdigraph isomorphic to `Q`
(`V(Q) = {x, y, u, v}`, `A(Q) = {xu, uy, xv, vy}`). -/
theorem claimJ_no_subgraph_Q {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) :
    ¬ ∃ x y u v : V, u ≠ v ∧ D.Adj x u ∧ D.Adj u y ∧ D.Adj x v ∧ D.Adj v y := by
  rintro ⟨x, y, u, v, huv, hxu, huy, hxv, hvy⟩
  have hreg := claimF_two_regular hmin
  have hx_out := forall_outNeighbor_pair (hreg.outDegree_eq x) huv hxu hxv
  have hy_in := forall_inNeighbor_pair (hreg.inDegree_eq y) huv huy hvy
  have hne_xu : x ≠ u := hmin.isLoopless.ne_of_adj hxu
  have hne_xv : x ≠ v := hmin.isLoopless.ne_of_adj hxv
  have hne_uy : u ≠ y := hmin.isLoopless.ne_of_adj huy
  have hne_vy : v ≠ y := hmin.isLoopless.ne_of_adj hvy
  have hne_xy : x ≠ y := fun h ↦ hmin.isOriented.not_adj_symm hxu (h ▸ huy)
  let X : Set V := {u, v}
  let Y : Set V := {x, y}
  have hdisj : Disjoint X Y := by
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with rfl | rfl <;> rcases hzY with rfl | rfl
    · exact hne_xu rfl
    · exact hne_uy rfl
    · exact hne_xv rfl
    · exact hne_vy rfl
  have hred : IsReduciblePair D X Y := by
    refine isReduciblePair_of_rank_split hdisj (Set.union_comm {x} {y})
      (fun _ ↦ 0) (fun _ ↦ 0) ?_ ?_
    · intro z w hwz
      have hzy : z.1 = y := z.2
      exact .inl (hy_in w (hzy ▸ hwz))
    · intro z w hzw
      have hzx : z.1 = x := z.2
      exact .inl (hx_out w (hzx ▸ hzw))
  exact claimG_b hmin ⟨X, Y, hred, Set.ncard_pair huv, Set.ncard_pair hne_xy⟩

private lemma six_mul_hCount_induce_compl_le_arcCountBetween {V : Type u} [Fintype V]
    [DecidableEq V] {D : Digraph V} (hmin : IsMinCounterexample D) (S : Finset V) :
    6 * hCount (D.induce (S : Set V)ᶜ) ≤
      D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  have hreg := claimF_two_regular hmin
  let D' := D.induce (S : Set V)ᶜ
  have : Fintype D'.WCC := Fintype.ofFinite _
  let HW : Finset D'.WCC := Finset.univ.filter fun W : D'.WCC ↦ InClassH (D'.induce W.carrier)
  have hW_deg : ∀ (W : D'.WCC) (w : W.carrier),
      (D'.induce W.carrier).totalDegree w = D'.totalDegree w.1 := by
    intro W w
    have hout : (D'.induce W.carrier).outDegree w = D'.outDegree w.1 := by
      rw [Digraph.outDegree_eq_ncard, Digraph.outDegree_eq_ncard,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext u
      refine ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ Digraph.induce_adj.mp hv, fun hwu ↦
        ⟨⟨u, Digraph.WCC.mem_carrier_of_adj_left w.2 hwu⟩, Digraph.induce_adj.mpr hwu, rfl⟩⟩
    have hin : (D'.induce W.carrier).inDegree w = D'.inDegree w.1 := by
      rw [Digraph.inDegree_eq_ncard, Digraph.inDegree_eq_ncard,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext u
      refine ⟨fun ⟨v, hv, hvu⟩ ↦ hvu ▸ Digraph.induce_adj.mp hv, fun huw ↦
        ⟨⟨u, Digraph.WCC.mem_carrier_of_adj_right w.2 huw⟩, Digraph.induce_adj.mpr huw, rfl⟩⟩
    rw [Digraph.totalDegree_def, Digraph.totalDegree_def, hout, hin]
  have hW_sum : ∀ W ∈ HW, 6 ≤ ∑ w ∈ W.finset, (4 - D'.totalDegree w) := by
    intro W hW
    have hWH : InClassH (D'.induce W.carrier) := (Finset.mem_filter.mp hW).2
    have hdegW : (D'.induce W.carrier).maxTotalDegree ≤ 4 :=
      ((Digraph.maxTotalDegree_induce_le D' W.carrier).trans
        (Digraph.maxTotalDegree_induce_le D _)).trans
        (Digraph.maxTotalDegree_le_iff.mpr fun x ↦ by
          rw [Digraph.totalDegree_def, hreg.outDegree_eq x, hreg.inDegree_eq x])
    let ψ := isoInduceSubtypeImage D (S : Set V)ᶜ W.carrier
    have hI := claimI_no_induced_H2_H3 hmin (Subtype.val '' W.carrier)
    have h6 := Hlemma_c_sum hWH hdegW
      ⟨fun φ ↦ hI.1.false (ψ.symm.trans φ)⟩ ⟨fun φ ↦ hI.2.false (ψ.symm.trans φ)⟩
    have hcoe : ∑ w : W.carrier, (4 - (D'.induce W.carrier).totalDegree w) =
        ∑ w ∈ W.finset, (4 - D'.totalDegree w) :=
      Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ Digraph.WCC.mem_finset.mpr w.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, Digraph.WCC.mem_finset.mp hu⟩, Finset.mem_univ _, rfl⟩)
        (fun w _ ↦ by rw [hW_deg W w])
    exact h6.trans_eq hcoe
  have hbi : 6 * HW.card ≤ ∑ w : ((S : Set V)ᶜ : Set V), (4 - D'.totalDegree w) := by
    calc
      6 * HW.card = ∑ _W ∈ HW, 6 := by simp [mul_comm]
      _ ≤ ∑ W ∈ HW, ∑ w ∈ W.finset, (4 - D'.totalDegree w) := Finset.sum_le_sum hW_sum
      _ = ∑ w ∈ HW.biUnion Digraph.WCC.finset, (4 - D'.totalDegree w) :=
        (Finset.sum_biUnion fun W₁ _ W₂ _ hne ↦ Digraph.WCC.disjoint_finset_of_ne hne).symm
      _ ≤ ∑ w : ((S : Set V)ᶜ : Set V), (4 - D'.totalDegree w) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  let φ : D'.Iso (D.induce ((Sᶜ : Finset V) : Set V)) :=
    isoInduceOfEq D (Finset.coe_compl S).symm
  have hsum_compl : ∑ w : ((S : Set V)ᶜ : Set V), (4 - D'.totalDegree w) =
      ∑ w : ((Sᶜ : Finset V) : Set V),
        (4 - (D.induce ((Sᶜ : Finset V) : Set V)).totalDegree w) := by
    rw [← φ.toEquiv.sum_comp (fun w ↦ 4 - (D.induce ((Sᶜ : Finset V) : Set V)).totalDegree w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change 4 - D'.totalDegree w = 4 - (D.induce ((Sᶜ : Finset V) : Set V)).totalDegree (φ w)
    rw [φ.totalDegree_eq w]
  have hbd := two_regular_arcCountBetween_eq_sum hreg Sᶜ
  rw [compl_compl] at hbd
  rw [hCount_eq_card_filter, show 6 * (Finset.univ.filter
      fun W : D'.WCC ↦ InClassH (D'.induce W.carrier)).card = 6 * HW.card from rfl]
  omega

/-- **Claim K**: `D` has no reducible pair `(X, Y)` with `|X| = 3`, `|Y| = 3`, and
`|A(D[X ∪ Y])| ≤ 8`. -/
theorem claimK_no_reducible_3_3 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) :
    ¬ ∃ X Y : Set V, IsReduciblePair D X Y ∧ X.ncard = 3 ∧ Y.ncard = 3 ∧
      (D.induce (X ∪ Y)).arcSet.ncard ≤ 8 := by
  classical
  rintro ⟨X, Y, hred, hX, hY, harcT⟩
  have hreg := claimF_two_regular hmin
  let S : Finset V := (X ∪ Y).toFinset
  have hS_set : (S : Set V) = X ∪ Y := Set.coe_toFinset _
  have hS_card : S.card = 6 := by
    rw [← Set.ncard_coe_finset, hS_set,
      Set.ncard_union_eq ((isReduciblePair_iff D X Y).mp hred).1
        (Set.toFinite _) (Set.toFinite _), hX, hY]
  have hT_iso : (D.induce (S : Set V)).Iso (D.induce (X ∪ Y)) := isoInduceOfEq D hS_set
  have hT_arc : (D.induce (S : Set V)).arcCount ≤ 8 := by
    rw [← hT_iso.arcCount_eq, Digraph.arcCount_def]; exact harcT
  have hbd_eq := two_regular_two_mul_arcCount_induce_add_boundary hreg S
  let q := D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S
  obtain ⟨r, hr⟩ := two_regular_arcCountBetween_even hreg S
  have hq_2r : q = 2 * r := by change q = r + r at hr; omega
  have hr_ge : 4 ≤ r := by
    change 2 * (D.induce (S : Set V)).arcCount + q = 4 * S.card at hbd_eq; omega
  have hcard_split : Fintype.card ((S : Set V)ᶜ : Set V) + S.card = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_compl, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    omega
  have hD'_lt : Fintype.card ((S : Set V)ᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have harc_D := two_regular_arcCount_compl hreg S
  have hh_le := six_mul_hCount_induce_compl_le_arcCountBetween hmin S
  have hD'_iso : (D.induce (X ∪ Y)ᶜ).Iso (D.induce (S : Set V)ᶜ) :=
    isoInduceOfEq D (by rw [hS_set])
  have hfvs_le := hred.fvs_le
  rw [← hD'_iso.feedbackVertexNumber_eq] at hfvs_le
  have hlt := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  change 6 * hCount (D.induce (S : Set V)ᶜ) ≤ q at hh_le
  change D.arcCount = (D.induce (S : Set V)ᶜ).arcCount + 2 * S.card + q / 2 at harc_D
  omega

end ClaimsHIJK

/-! ### Section 2: Claim L -/

section ClaimL

private lemma H1_adj_dichotomy {i j : Fin 3} (hne : i ≠ j) : H1.Adj i j ∨ H1.Adj j i := by
  fin_cases i <;> fin_cases j <;> simp_all [H1_adj]

private lemma H1_two_step_of_ne {i j : Fin 3} (hne : i ≠ j) :
    H1.Adj i j ∨ ∃ k : Fin 3, H1.Adj i k ∧ H1.Adj k j := by
  fin_cases i <;> fin_cases j <;> simp_all [H1_adj]

private lemma H1_outDegree_eq_one (i : Fin 3) : H1.outDegree i = 1 := by
  let : DecidableRel H1.Adj := fun a b ↦ decidable_of_iff' _ (H1_adj a b)
  rw [Digraph.outDegree_eq_card_filter]; fin_cases i <;> decide

private lemma H1_inDegree_eq_one (i : Fin 3) : H1.inDegree i = 1 := by
  let : DecidableRel H1.Adj := fun a b ↦ decidable_of_iff' _ (H1_adj a b)
  rw [Digraph.inDegree_eq_card_filter]; fin_cases i <;> decide

private lemma H1_unique_out {a b c : Fin 3} (h1 : H1.Adj a b) (h2 : H1.Adj a c) : b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [H1_adj]

private lemma H1_unique_in {a b c : Fin 3} (h1 : H1.Adj b a) (h2 : H1.Adj c a) : b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [H1_adj]

private lemma claimL_uniqueness {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y u w : V} (hxy : D.Adj x y)
    (hyu : D.Adj y u) (hux : D.Adj u x) (hyw : D.Adj y w) (hwx : D.Adj w x) : u = w := by
  by_contra huw
  have hreg := claimF_two_regular hmin
  have hx_in := forall_inNeighbor_pair (hreg.inDegree_eq x) huw hux hwx
  have hy_out := forall_outNeighbor_pair (hreg.outDegree_eq y) huw hyu hyw
  have hne_ux : u ≠ x := hmin.isLoopless.ne_of_adj hux
  have hne_wx : w ≠ x := hmin.isLoopless.ne_of_adj hwx
  have hne_uy : u ≠ y := (hmin.isLoopless.ne_of_adj hyu).symm
  have hne_wy : w ≠ y := (hmin.isLoopless.ne_of_adj hyw).symm
  have hne_xy : x ≠ y := hmin.isLoopless.ne_of_adj hxy
  let X : Set V := {u, w}
  let Y : Set V := {x, y}
  have hdisj : Disjoint X Y := by
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with rfl | rfl <;> rcases hzY with rfl | rfl
    · exact hne_ux rfl
    · exact hne_uy rfl
    · exact hne_wx rfl
    · exact hne_wy rfl
  have hred : IsReduciblePair D X Y := by
    refine isReduciblePair_of_rank_split hdisj (Set.singleton_union.symm)
      (fun _ ↦ 0) (fun _ ↦ 0) ?_ ?_
    · intro z a haz
      have hzx : z.1 = x := z.2
      exact .inl (hx_in a (hzx ▸ haz))
    · intro z b hzb
      have hzy : z.1 = y := z.2
      exact .inl (hy_out b (hzy ▸ hzb))
  exact claimG_b hmin ⟨X, Y, hred, Set.ncard_pair huw, Set.ncard_pair hne_xy⟩

private lemma claimL_no_u3_u2 {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y u₁ u₂ u₃ : V}
    (hxy : D.Adj x y) (hu1x : D.Adj u₁ x) (hu2x : D.Adj u₂ x) (hu3y : D.Adj u₃ y)
    (hx_in : ∀ z : V, D.Adj z x → z = u₁ ∨ z = u₂)
    (hy_in : ∀ z : V, D.Adj z y → z = x ∨ z = u₃)
    (hno3 : ∀ u : V, ¬ (D.Adj y u ∧ D.Adj u x))
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hx1 : x ≠ u₁) (hx2 : x ≠ u₂) (hx3 : x ≠ u₃)
    (hy1 : y ≠ u₁) (hy2 : y ≠ u₂) (hy3 : y ≠ u₃) (hxy_ne : x ≠ y)
    (hn12 : ¬ D.Adj u₁ u₂) (hn21 : ¬ D.Adj u₂ u₁) (hn13 : ¬ D.Adj u₁ u₃)
    (hn23 : ¬ D.Adj u₂ u₃) (hn_x3 : ¬ D.Adj x u₃)
    (hn_y1 : ¬ D.Adj y u₁) (hn_y2 : ¬ D.Adj y u₂) :
    ¬ D.Adj u₃ u₂ := by
  classical
  intro hu3u2
  have hreg := claimF_two_regular hmin
  obtain ⟨w, hwu3, hwu2, hu2_in⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq u₂) hu3u2
  have hw_u2 : w ≠ u₂ := hmin.isLoopless.ne_of_adj hwu2
  have hw_x : w ≠ x := fun h ↦ hmin.isOriented.not_adj_symm hu2x (h ▸ hwu2)
  have hw_y : w ≠ y := fun h ↦ hno3 u₂ ⟨h ▸ hwu2, hu2x⟩
  have hw_u1 : w ≠ u₁ := fun h ↦ hn12 (h ▸ hwu2)
  have hn31 : ¬ D.Adj u₃ u₁ := fun h ↦
    claimJ_no_subgraph_Q hmin ⟨u₃, x, u₁, u₂, h12, h, hu1x, hu3u2, hu2x⟩
  have hn_wu3 : ¬ D.Adj w u₃ := fun h ↦
    claimH_no_transitive_triangle hmin ⟨w, u₃, u₂, h, hu3u2, hwu2⟩
  have hn_u3w : ¬ D.Adj u₃ w := fun h ↦
    claimH_no_transitive_triangle hmin ⟨u₃, w, u₂, h, hwu2, hu3u2⟩
  have hn_xyw : ¬ (D.Adj x w ∧ D.Adj y w) := fun ⟨hxw, hyw⟩ ↦
    claimH_no_transitive_triangle hmin ⟨x, y, w, hxy, hyw, hxw⟩
  let X : Set V := {w, u₁, u₃}
  let Y : Set V := {x, y, u₂}
  have hdisj : Disjoint X Y := by
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with rfl | rfl | rfl <;> rcases hzY with rfl | rfl | rfl
    · exact hw_x rfl
    · exact hw_y rfl
    · exact hw_u2 rfl
    · exact hx1.symm rfl
    · exact hy1.symm rfl
    · exact h12 rfl
    · exact hx3.symm rfl
    · exact hy3.symm rfl
    · exact h23.symm rfl
  let rk : V → ℕ := fun z ↦ if z = u₂ then 0 else if z = x then 1 else 2
  have hrk_u2 : rk u₂ = 0 := by simp [rk]
  have hrk_x : rk x = 1 := by simp [rk, hx2]
  have hrk_y : rk y = 2 := by simp [rk, hy2, hxy_ne.symm]
  have hred : IsReduciblePair D X Y := by
    refine isReduciblePair_of_in_rank hdisj rk fun z hz a haz ↦ ?_
    rcases hz with hzx | hzy | hzu2
    · rw [hzx] at haz
      rcases hx_in a haz with ha | ha
      · rw [ha]; exact .inl (.inr (.inl rfl))
      · have hzx' : z = x := hzx
        rw [ha, hzx', hrk_u2, hrk_x]; exact .inr ⟨.inr (.inr rfl), by omega⟩
    · rw [hzy] at haz
      rcases hy_in a haz with ha | ha
      · have hzy' : z = y := hzy
        rw [ha, hzy', hrk_x, hrk_y]; exact .inr ⟨.inl rfl, by omega⟩
      · rw [ha]; exact .inl (.inr (.inr rfl))
    · rw [hzu2] at haz
      rcases hu2_in a haz with ha | ha
      · rw [ha]; exact .inl (.inr (.inr rfl))
      · rw [ha]; exact .inl (.inl rfl)
  have hX_card : X.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hw_u1, hwu3]), Set.ncard_pair h13]
  have hY_card : Y.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy_ne, hx2]), Set.ncard_pair hy2]
  let c1 : V × V := if D.Adj w u₁ then (w, u₁) else (u₁, w)
  let c2 : V × V := if D.Adj x w then (x, w) else (y, w)
  let E8 : Finset (V × V) :=
    {(u₁, x), (u₂, x), (x, y), (u₃, y), (u₃, u₂), (w, u₂), c1, c2}
  let T5 : Set V := {u₁, u₂, u₃, x, y}
  have hT_sub : ∀ {p q : V}, p ∈ T5 → q ∈ T5 → D.Adj p q → (p, q) ∈ E8 := by
    intro p q hp hq hpq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hmin.isLoopless _ hpq).elim
      · exact (hn21 hpq).elim
      · exact (hn31 hpq).elim
      · exact (hmin.isOriented.not_adj_symm hu1x hpq).elim
      · exact (hn_y1 hpq).elim
    · rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hn12 hpq).elim
      · exact (hmin.isLoopless _ hpq).elim
      · simp [E8]
      · exact (hmin.isOriented.not_adj_symm hu2x hpq).elim
      · exact (hn_y2 hpq).elim
    · rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact (hn13 hpq).elim
      · exact (hn23 hpq).elim
      · exact (hmin.isLoopless _ hpq).elim
      · exact (hn_x3 hpq).elim
      · exact (hmin.isOriented.not_adj_symm hu3y hpq).elim
    · rcases hx_in p hpq with rfl | rfl <;> simp [E8]
    · rcases hy_in p hpq with rfl | rfl <;> simp [E8]
  have harc_sub : ∀ p : (D.induce (X ∪ Y)).arcSet, (p.1.1.1, p.1.2.1) ∈ E8 := by
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩
    dsimp only
    have hab' : D.Adj a b := Digraph.induce_adj.mp hab
    have ha_or : a ∈ T5 ∨ a = w := by
      rcases ha with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [T5]
    have hb_or : b ∈ T5 ∨ b = w := by
      rcases hb with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [T5]
    rcases ha_or with haT | haw <;> rcases hb_or with hbT | hbw
    · exact hT_sub haT hbT hab'
    · rw [hbw] at hab' ⊢
      rcases haT with rfl | rfl | rfl | rfl | rfl
      · simp only [E8, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        right; right; right; right; right; right; left
        simp [c1, hmin.isOriented.not_adj_symm hab']
      · exact (hmin.isOriented.not_adj_symm hwu2 hab').elim
      · exact (hn_u3w hab').elim
      · simp only [E8, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        right; right; right; right; right; right; right; simp [c2, hab']
      · simp only [E8, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        right; right; right; right; right; right; right
        have hnxw : ¬ D.Adj x w := fun h ↦ hn_xyw ⟨h, hab'⟩
        simp [c2, hnxw]
    · rw [haw] at hab' ⊢
      rcases hbT with rfl | rfl | rfl | rfl | rfl
      · simp only [E8, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        right; right; right; right; right; right; left; simp [c1, hab']
      · simp [E8]
      · exact (hn_wu3 hab').elim
      · exact (hx_in w hab').elim (fun h ↦ (hw_u1 h).elim) (fun h ↦ (hw_u2 h).elim)
      · exact (hy_in w hab').elim (fun h ↦ (hw_x h).elim) (fun h ↦ (hwu3 h).elim)
    · rw [haw, hbw] at hab'; exact (hmin.isLoopless _ hab').elim
  have hncard_arc : (D.induce (X ∪ Y)).arcSet.ncard ≤ 8 := by
    let g : (D.induce (X ∪ Y)).arcSet → (E8 : Set (V × V)) :=
      fun p ↦ ⟨(p.1.1.1, p.1.2.1), harc_sub p⟩
    have hg_inj : Injective g := fun p₁ p₂ h ↦ by
      have h' := Prod.mk.inj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2))
    have hle : (D.induce (X ∪ Y)).arcSet.ncard ≤ E8.card := by
      rw [← Nat.card_coe_set_eq, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective g hg_inj
    have h8 : E8.card ≤ 8 := by
      dsimp only [E8]
      iterate 7 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    exact hle.trans h8
  exact claimK_no_reducible_3_3 hmin ⟨X, Y, hred, hX_card, hY_card, hncard_arc⟩

private lemma wcc_compl_adj_mem_S {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (R : (D.induce (S : Set V)ᶜ).WCC) :
    let T_R : Finset V := R.finset.image Subtype.val
    Disjoint T_R S ∧ (∀ v ∈ T_R, ∀ w ∉ T_R, (D.Adj v w ∨ D.Adj w v) → w ∈ S) ∧
      boundaryFinset D T_R ⊆ boundaryFinset D S := by
  classical
  intro T_R
  have hTR_sub : T_R ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  refine ⟨Finset.disjoint_left.mpr fun x hxR hxS ↦ (Finset.mem_compl.mp (hTR_sub hxR)) hxS,
    fun v hv w hw hvw ↦ ?_, fun p hp ↦ ?_⟩
  · by_contra hwS
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have hwR : (⟨w, hwS⟩ : ((S : Set V)ᶜ : Set V)) ∈ R.finset := by
      rcases hvw with h | h
      · exact Digraph.WCC.mem_finset_of_adj_left hv' (Digraph.induce_adj.mpr h)
      · exact Digraph.WCC.mem_finset_of_adj_right hv' (Digraph.induce_adj.mpr h)
    exact hw (Finset.mem_image.mpr ⟨⟨w, hwS⟩, hwR, rfl⟩)
  · rw [mem_boundaryFinset] at hp ⊢
    rcases hp with ⟨hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · by_cases hp2S : p.2 ∈ S
      · exact ⟨hab, .inr ⟨Finset.mem_compl.mp (hTR_sub h1), hp2S⟩⟩
      · obtain ⟨y₁, hy₁, hy₁eq⟩ := Finset.mem_image.mp h1
        have hy₂ : (⟨p.2, hp2S⟩ : ((S : Set V)ᶜ : Set V)) ∈ R.finset :=
          Digraph.WCC.mem_finset_of_adj_left hy₁ (Digraph.induce_adj.mpr (hy₁eq.symm ▸ hab))
        exact (h2 (Finset.mem_image.mpr ⟨⟨p.2, hp2S⟩, hy₂, rfl⟩)).elim
    · by_cases hp1S : p.1 ∈ S
      · exact ⟨hab, .inl ⟨hp1S, Finset.mem_compl.mp (hTR_sub h2)⟩⟩
      · obtain ⟨y₂, hy₂, hy₂eq⟩ := Finset.mem_image.mp h2
        have hy₁ : (⟨p.1, hp1S⟩ : ((S : Set V)ᶜ : Set V)) ∈ R.finset :=
          Digraph.WCC.mem_finset_of_adj_right hy₂ (Digraph.induce_adj.mpr (hy₂eq.symm ▸ hab))
        exact (h1 (Finset.mem_image.mpr ⟨⟨p.1, hp1S⟩, hy₁, rfl⟩)).elim

private lemma claimL_k_two_elim {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y u₁ u₂ u₃ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hx1 : x ≠ u₁) (hx2 : x ≠ u₂) (hx3 : x ≠ u₃)
    (hy1 : y ≠ u₁) (hy2 : y ≠ u₂) (hy3 : y ≠ u₃) (hxy_ne : x ≠ y)
    (hx_in : ∀ z : V, D.Adj z x → z = u₁ ∨ z = u₂)
    (hy_in : ∀ z : V, D.Adj z y → z = x ∨ z = u₃)
    {S : Finset V} (hS_def : S = {u₁, u₂, u₃, x, y})
    (hbd_S : (boundaryFinset D S).card = 12)
    (hno_in_u : ∀ w ∈ ({u₁, u₂, u₃} : Set V), ∀ z ∈ S, ¬ D.Adj z w)
    {T_R : Finset V} (hdisj_TR : Disjoint T_R S)
    (hbd_mem : ∀ v ∈ T_R, ∀ w ∉ T_R, (D.Adj v w ∨ D.Adj w v) → w ∈ S)
    (hbd_sub : boundaryFinset D T_R ⊆ boundaryFinset D S)
    (hTR_card : T_R.card = 6) (hbd_TR : (boundaryFinset D T_R).card = 10)
    (hH1 : ∀ C : (D.induce (T_R : Set V)).SCC,
      Nonempty (((D.induce (T_R : Set V)).induce C.carrier).Iso H1))
    (hk2 : Nat.card (D.induce (T_R : Set V)).SCC = 2) : False := by
  classical
  have hreg := claimF_two_regular hmin
  let D_R := D.induce (T_R : Set V)
  have hdiff_card : (boundaryFinset D S \ boundaryFinset D T_R).card = 2 := by
    have hu := Finset.card_sdiff_add_card_eq_card hbd_sub
    omega
  have hex_ur : ∃ u_r ∈ ({u₁, u₂, u₃} : Finset V), ∀ z : V, D.Adj z u_r → z ∈ T_R := by
    by_contra hno
    have hno' : ∀ u : ({u₁, u₂, u₃} : Finset V), ∃ z : V, D.Adj z u.1 ∧ z ∉ T_R := by
      intro u; push Not at hno; exact hno u.1 u.2
    choose f hf_adj hf_not using hno'
    let U3 : Finset V := {u₁, u₂, u₃}
    have hU3_card : Fintype.card U3 = 3 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have h3 : (Finset.univ : Finset U3).card ≤
        (boundaryFinset D S \ boundaryFinset D T_R).card := by
      refine Finset.card_le_card_of_injOn (fun u ↦ (f u, u.1)) (fun u _ ↦ ?_)
        (fun u₁ _ u₂ _ heq ↦ Subtype.ext (Prod.mk.inj heq).2)
      have hu_c : u.1 = u₁ ∨ u.1 = u₂ ∨ u.1 = u₃ := by
        simpa only [U3, Finset.mem_insert, Finset.mem_singleton] using u.2
      have hu_set : u.1 ∈ ({u₁, u₂, u₃} : Set V) := by rcases hu_c with h | h | h <;> simp [h]
      have hu_S : u.1 ∈ S := by rcases hu_c with h | h | h <;> simp [hS_def, h]
      have hfu_not_S : f u ∉ S := fun hS ↦ hno_in_u u.1 hu_set (f u) hS (hf_adj u)
      have hu_not_TR : u.1 ∉ T_R := Finset.disjoint_right.mp hdisj_TR hu_S
      refine Finset.mem_sdiff.mpr ⟨mem_boundaryFinset.mpr ⟨hf_adj u, .inr ⟨hfu_not_S, hu_S⟩⟩,
        fun hmem ↦ ?_⟩
      rcases (mem_boundaryFinset.mp hmem).2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hf_not u h1
      · exact hu_not_TR h2
    rw [Finset.card_univ] at h3; omega
  obtain ⟨u_r, hu_r_mem, hu_r_in⟩ := hex_ur
  obtain ⟨a, b, hab, hau, hbu, ha_in⟩ := exists_pair_inNeighbor_of_two (hreg.inDegree_eq u_r)
  have ha_TR : a ∈ T_R := hu_r_in a hau
  have hb_TR : b ∈ T_R := hu_r_in b hbu
  let aR : (T_R : Set V) := ⟨a, ha_TR⟩
  let bR : (T_R : Set V) := ⟨b, hb_TR⟩
  have hne_scc : D_R.toSCC aR ≠ D_R.toSCC bR := by
    intro heq
    let C := D_R.toSCC aR
    obtain ⟨φ⟩ := hH1 C
    have haC : aR ∈ C.carrier := rfl
    have hbC : bR ∈ C.carrier := heq.symm
    have habC : (⟨aR, haC⟩ : C.carrier) ≠ ⟨bR, hbC⟩ := fun h ↦
      hab (congrArg (fun q : C.carrier ↦ q.1.1) h)
    have hphi_ne : φ ⟨aR, haC⟩ ≠ φ ⟨bR, hbC⟩ := fun h ↦ habC (φ.injective h)
    rcases H1_adj_dichotomy hphi_ne with h1 | h2
    · have hab_D : D.Adj a b :=
        Digraph.induce_adj.mp (Digraph.induce_adj.mp (φ.map_rel_iff.mp h1))
      exact claimH_no_transitive_triangle hmin ⟨a, b, u_r, hab_D, hbu, hau⟩
    · have hba_D : D.Adj b a :=
        Digraph.induce_adj.mp (Digraph.induce_adj.mp (φ.map_rel_iff.mp h2))
      exact claimH_no_transitive_triangle hmin ⟨b, a, u_r, hba_D, hau, hbu⟩
  have : Fintype D_R.SCC := Fintype.ofFinite D_R.SCC
  change Nat.card D_R.SCC = 2 at hk2
  have hscc_cov : ∀ C : D_R.SCC, C = D_R.toSCC aR ∨ C = D_R.toSCC bR := fun C ↦ by
    by_contra h; push Not at h
    have h3 : 3 ≤ ({C, D_R.toSCC aR, D_R.toSCC bR} : Finset D_R.SCC).card := by
      rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_pair hne_scc]
    have hle : ({C, D_R.toSCC aR, D_R.toSCC bR} : Finset D_R.SCC).card ≤ Nat.card D_R.SCC := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
    omega
  have hfvs_ab : D_R.IsFeedbackVertexSet ({aR, bR} : Set (T_R : Set V)) := by
    rw [Digraph.isFeedbackVertexSet_iff_forall_scc]
    intro C
    have hfvs_pt : ∀ (p : (T_R : Set V)) (hpC : p ∈ C.carrier) (hpab : p ∈ ({aR, bR} : Set _)),
        (D_R.induce C.carrier).IsFeedbackVertexSet (Subtype.val ⁻¹' {aR, bR}) := by
      intro p hpC hpab
      obtain ⟨φ⟩ := hH1 C
      obtain ⟨F0, hF0, hF0_card, hv0⟩ := H1_exists_fvs_mem (φ ⟨p, hpC⟩)
      have hF0_sub : F0 ⊆ {φ ⟨p, hpC⟩} := fun z hz ↦ by
        obtain ⟨q, hq⟩ := (Set.ncard_eq_one (s := F0)).mp hF0_card
        rw [hq] at hz hv0
        exact hz.trans hv0.symm
      have hpre := φ.isFeedbackVertexSet_preimage_iff.mpr (hF0.subset hF0_sub)
      refine hpre.subset fun q hq ↦ ?_
      have hq' : q = ⟨p, hpC⟩ := φ.injective (Set.mem_singleton_iff.mp hq)
      exact hq' ▸ hpab
    rcases hscc_cov C with rfl | rfl
    · exact hfvs_pt aR rfl (.inl rfl)
    · exact hfvs_pt bR rfl (.inr rfl)
  let R_rem : Set V := (T_R : Set V) \ {a, b}
  have hiso_rem : (D.induce R_rem).Iso
      (D_R.induce (({aR, bR} : Set (T_R : Set V))ᶜ : Set (T_R : Set V))) :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun h ↦ h.elim
        (fun h1 ↦ z.2.2 (.inl (congrArg Subtype.val h1)))
        (fun h2 ↦ z.2.2 (.inr (congrArg Subtype.val h2)))⟩
      invFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ h.elim
        (fun h1 ↦ z.2 (.inl (Subtype.ext h1)))
        (fun h2 ↦ z.2 (.inr (Subtype.ext h2)))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; simp [D_R, Digraph.induce_adj] }
  have hacyc_rem : (D.induce R_rem).IsAcyclic :=
    hiso_rem.isAcyclic_iff.mpr (Digraph.isFeedbackVertexSet_iff.mp hfvs_ab)
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc_rem
  let U3 : Set V := {u₁, u₂, u₃}
  let X' : Set V := (U3 \ {u_r}) ∪ {a, b}
  let Y' : Set V := {u_r, x, y} ∪ R_rem
  have hu_r_c : u_r = u₁ ∨ u_r = u₂ ∨ u_r = u₃ := by simpa using hu_r_mem
  have hu_r_S : u_r ∈ S := by rcases hu_r_c with h | h | h <;> simp [hS_def, h]
  have hU3_sub_S : ∀ z ∈ U3, z ∈ S := fun z hz ↦ by
    have hzc : z = u₁ ∨ z = u₂ ∨ z = u₃ := by simpa [U3] using hz
    rcases hzc with h | h | h <;> simp [hS_def, h]
  have hS_disj_TR : ∀ p ∈ S, p ∉ T_R := fun p hp hpTR ↦
    Finset.disjoint_left.mp hdisj_TR hpTR hp
  have hur_ne_x : u_r ≠ x := by
    rcases hu_r_c with h | h | h
    · exact h ▸ hx1.symm
    · exact h ▸ hx2.symm
    · exact h ▸ hx3.symm
  have hur_ne_y : u_r ≠ y := by
    rcases hu_r_c with h | h | h
    · exact h ▸ hy1.symm
    · exact h ▸ hy2.symm
    · exact h ▸ hy3.symm
  have hdisj' : Disjoint X' Y' := by
    refine Set.disjoint_left.mpr fun z hzX hzY ↦ ?_
    rcases hzX with ⟨hzU, hzur⟩ | hzab
    · have hzc : z = u₁ ∨ z = u₂ ∨ z = u₃ := by simpa [U3] using hzU
      have hU_ne_x : z ≠ x := by
        rcases hzc with rfl | rfl | rfl
        exacts [hx1.symm, hx2.symm, hx3.symm]
      have hU_ne_y : z ≠ y := by
        rcases hzc with rfl | rfl | rfl
        exacts [hy1.symm, hy2.symm, hy3.symm]
      rcases hzY with hz3 | hzR
      · rcases (by simpa using hz3 : z = u_r ∨ z = x ∨ z = y) with h | h | h
        exacts [hzur h, hU_ne_x h, hU_ne_y h]
      · exact hS_disj_TR z (hU3_sub_S z hzU) hzR.1
    · rcases hzY with hz3 | hzR
      · have hzTR : z ∈ T_R := by
          rcases (by simpa using hzab : z = a ∨ z = b) with rfl | rfl <;> assumption
        have hzS : z ∈ S := by
          rcases (by simpa using hz3 : z = u_r ∨ z = x ∨ z = y) with rfl | rfl | rfl
          · exact hu_r_S
          · simp [hS_def]
          · simp [hS_def]
        exact hS_disj_TR z hzS hzTR
      · exact hzR.2 hzab
  let rk : V → ℕ := fun z ↦
    if z = u_r then 0 else if z = x then 1 else if z = y then 2
    else if hz : z ∈ R_rem then 3 + (σ ⟨z, hz⟩).1 else 0
  have hrk_ur : rk u_r = 0 := by simp [rk]
  have hrk_x : rk x = 1 := by simp [rk, hur_ne_x.symm]
  have hrk_y : rk y = 2 := by simp [rk, hur_ne_y.symm, hxy_ne.symm]
  have hrk_R : ∀ {q : V} (hq : q ∈ R_rem), rk q = 3 + (σ ⟨q, hq⟩).1 := fun {q} hq ↦ by
    have h1 : q ≠ u_r := fun h ↦ hS_disj_TR u_r hu_r_S (h ▸ hq.1)
    have h2 : q ≠ x := fun h ↦ hS_disj_TR x (by simp [hS_def]) (h ▸ hq.1)
    have h3 : q ≠ y := fun h ↦ hS_disj_TR y (by simp [hS_def]) (h ▸ hq.1)
    simp [rk, h1, h2, h3, hq]
  have hred' : IsReduciblePair D X' Y' := by
    refine isReduciblePair_of_in_rank hdisj' rk fun z hz p hpz ↦ ?_
    rcases hz with (hz_ur | hz_x | hz_y) | hzR
    · rw [hz_ur] at hpz
      rcases ha_in p hpz with hp | hp
      · exact .inl (.inr (.inl hp))
      · exact .inl (.inr (.inr hp))
    · have hzx : z = x := hz_x
      rw [hzx] at hpz ⊢
      rcases hx_in p hpz with hp | hp <;> rw [hp]
      · by_cases hu : u₁ = u_r
        · exact .inr ⟨.inl (.inl hu), by rw [hu, hrk_ur, hrk_x]; omega⟩
        · exact .inl (.inl ⟨.inl rfl, hu⟩)
      · by_cases hu : u₂ = u_r
        · exact .inr ⟨.inl (.inl hu), by rw [hu, hrk_ur, hrk_x]; omega⟩
        · exact .inl (.inl ⟨.inr (.inl rfl), hu⟩)
    · have hzy : z = y := hz_y
      rw [hzy] at hpz ⊢
      rcases hy_in p hpz with hp | hp <;> rw [hp]
      · exact .inr ⟨.inl (.inr (.inl rfl)), by rw [hrk_x, hrk_y]; omega⟩
      · by_cases hu : u₃ = u_r
        · exact .inr ⟨.inl (.inl hu), by rw [hu, hrk_ur, hrk_y]; omega⟩
        · exact .inl (.inl ⟨.inr (.inr rfl), hu⟩)
    · rw [hrk_R hzR]
      by_cases hpTR : p ∈ T_R
      · by_cases hpa : p = a
        · exact .inl (.inr (.inl hpa))
        · by_cases hpb : p = b
          · exact .inl (.inr (.inr hpb))
          · have hpR : p ∈ R_rem := ⟨hpTR, fun h ↦ h.elim hpa hpb⟩
            have hlt : σ ⟨p, hpR⟩ < σ ⟨z, hzR⟩ := hσ (Digraph.induce_adj.mpr hpz)
            exact .inr ⟨.inr hpR, by rw [hrk_R hpR]; omega⟩
      · have hpS := hbd_mem z hzR.1 p hpTR (.inr hpz)
        have hpc : p = u₁ ∨ p = u₂ ∨ p = u₃ ∨ p = x ∨ p = y := by simpa [hS_def] using hpS
        rcases hpc with hp | hp | hp | hp | hp <;> rw [hp]
        · by_cases hu : u₁ = u_r
          · exact .inr ⟨.inl (.inl hu), by rw [hu, hrk_ur]; omega⟩
          · exact .inl (.inl ⟨.inl rfl, hu⟩)
        · by_cases hu : u₂ = u_r
          · exact .inr ⟨.inl (.inl hu), by rw [hu, hrk_ur]; omega⟩
          · exact .inl (.inl ⟨.inr (.inl rfl), hu⟩)
        · by_cases hu : u₃ = u_r
          · exact .inr ⟨.inl (.inl hu), by rw [hu, hrk_ur]; omega⟩
          · exact .inl (.inl ⟨.inr (.inr rfl), hu⟩)
        · exact .inr ⟨.inl (.inr (.inl rfl)), by rw [hrk_x]; omega⟩
        · exact .inr ⟨.inl (.inr (.inr rfl)), by rw [hrk_y]; omega⟩
  have hX'_card : X'.ncard = 4 := by
    have hdisj_ab : Disjoint (U3 \ {u_r}) {a, b} := Set.disjoint_left.mpr fun z hz1 hz2 ↦
      hS_disj_TR z (hU3_sub_S z hz1.1) (hz2.elim (· ▸ ha_TR) (· ▸ hb_TR))
    have hU3_card : U3.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
    have hur_U3 : u_r ∈ U3 := by simpa [U3] using hu_r_mem
    rw [Set.ncard_union_eq hdisj_ab (Set.toFinite _) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hur_U3, hU3_card, Set.ncard_pair hab]
  have hY'_card : 6 ≤ Y'.ncard := by
    have hdisj_ry : Disjoint ({u_r, x, y} : Set V) R_rem := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      rcases hz1 with h | h | h
      · exact hS_disj_TR u_r hu_r_S (h ▸ hz2.1)
      · exact hS_disj_TR x (by simp [hS_def]) (h ▸ hz2.1)
      · exact hS_disj_TR y (by simp [hS_def]) (h ▸ hz2.1)
    have h3 : ({u_r, x, y} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hur_ne_x, hur_ne_y]), Set.ncard_pair hxy_ne]
    have h4 : R_rem.ncard = 4 := by
      have hsub : ({a, b} : Set V) ⊆ (T_R : Set V) := by
        rintro z (rfl | rfl); exacts [ha_TR, hb_TR]
      rw [Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_coe_finset, hTR_card, Set.ncard_pair hab]
    rw [Set.ncard_union_eq hdisj_ry (Set.toFinite _) (Set.toFinite _), h3, h4]
    omega
  exact claimG_d hmin ⟨X', Y', hred', hX'_card, hY'_card⟩

private lemma claimL_k_one_elim {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y u₁ u₂ u₃ : V} (hxy : D.Adj x y)
    (hx_in : ∀ z : V, D.Adj z x → z = u₁ ∨ z = u₂)
    (hy_in : ∀ z : V, D.Adj z y → z = x ∨ z = u₃)
    {S : Finset V} (hS_def : S = {u₁, u₂, u₃, x, y})
    {T_R : Finset V} (hdisj_TR : Disjoint T_R S)
    (hbd_mem : ∀ v ∈ T_R, ∀ w ∉ T_R, (D.Adj v w ∨ D.Adj w v) → w ∈ S)
    (hH1 : ∀ C : (D.induce (T_R : Set V)).SCC,
      Nonempty (((D.induce (T_R : Set V)).induce C.carrier).Iso H1))
    (hk1 : Nat.card (D.induce (T_R : Set V)).SCC = 1) (hne_TR : (T_R : Set V).Nonempty) :
    False := by
  classical
  have hreg := claimF_two_regular hmin
  let D_R := D.induce (T_R : Set V)
  have : Fintype D_R.SCC := Fintype.ofFinite _
  have hsub_scc : Subsingleton D_R.SCC :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card, hk1])
  obtain ⟨v₀, hv₀⟩ := hne_TR
  let C₀ := D_R.toSCC ⟨v₀, hv₀⟩
  have hC₀_univ : C₀.carrier = Set.univ := by
    ext q; simp [Digraph.SCC.mem_carrier, Subsingleton.elim (D_R.toSCC q) C₀]
  obtain ⟨φ₀⟩ := hH1 C₀
  let φ : D_R.Iso H1 := ((isoInduceOfEq D_R hC₀_univ).trans (isoInduceUniv D_R)).symm.trans φ₀
  have hS_disj_TR : ∀ p ∈ S, p ∉ T_R := fun p hp hpTR ↦
    Finset.disjoint_left.mp hdisj_TR hpTR hp
  have hr_out : ∀ r : (T_R : Set V), ∃ u : V, u ∈ ({u₁, u₂, u₃} : Set V) ∧ D.Adj r.1 u := by
    intro r
    have hdeg_r : D_R.outDegree r = 1 := by rw [← φ.outDegree_eq, H1_outDegree_eq_one]
    obtain ⟨r', hrr'⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < D_R.outDegree r)
    have hdr' : D.Adj r.1 r'.1 := Digraph.induce_adj.mp hrr'
    obtain ⟨w, hwr', hrw, _⟩ := exists_other_outNeighbor_of_two (hreg.outDegree_eq r.1) hdr'
    have hw_not_TR : w ∉ T_R := fun hwTR ↦ by
      have hHrw : H1.Adj (φ r) (φ ⟨w, hwTR⟩) := φ.map_rel_iff.mpr (Digraph.induce_adj.mpr hrw)
      have heq := H1_unique_out hHrw (φ.map_rel_iff.mpr hrr')
      exact hwr' (congrArg Subtype.val (φ.injective heq))
    have hwS : w ∈ S := hbd_mem r.1 r.2 w hw_not_TR (.inl hrw)
    have hwc : w = u₁ ∨ w = u₂ ∨ w = u₃ ∨ w = x ∨ w = y := by simpa [hS_def] using hwS
    rcases hwc with rfl | rfl | rfl | rfl | rfl
    · exact ⟨w, .inl rfl, hrw⟩
    · exact ⟨w, .inr (.inl rfl), hrw⟩
    · exact ⟨w, .inr (.inr rfl), hrw⟩
    · rcases hx_in r.1 hrw with h | h
      · exact (hS_disj_TR u₁ (by simp [hS_def]) (h ▸ r.2)).elim
      · exact (hS_disj_TR u₂ (by simp [hS_def]) (h ▸ r.2)).elim
    · rcases hy_in r.1 hrw with h | h
      · exact (hS_disj_TR x (by simp [hS_def]) (h ▸ r.2)).elim
      · exact (hS_disj_TR u₃ (by simp [hS_def]) (h ▸ r.2)).elim
  have hr_in : ∀ r : (T_R : Set V), ∃ s : V, s ∈ S ∧ D.Adj s r.1 := by
    intro r
    have hdeg_r : D_R.inDegree r = 1 := by rw [← φ.inDegree_eq, H1_inDegree_eq_one]
    obtain ⟨r', hr'r⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < D_R.inDegree r)
    have hdr' : D.Adj r'.1 r.1 := Digraph.induce_adj.mp hr'r
    obtain ⟨w, hwr', hwr, _⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq r.1) hdr'
    have hw_not_TR : w ∉ T_R := fun hwTR ↦ by
      have hHwr : H1.Adj (φ ⟨w, hwTR⟩) (φ r) := φ.map_rel_iff.mpr (Digraph.induce_adj.mpr hwr)
      have heq := H1_unique_in hHwr (φ.map_rel_iff.mpr hr'r)
      exact hwr' (congrArg Subtype.val (φ.injective heq))
    exact ⟨w, hbd_mem r.1 r.2 w hw_not_TR (.inr hwr), hwr⟩
  choose out_u hout_mem hout_adj using hr_out
  have hout_inj : Injective out_u := fun r₁ r₂ heq ↦ by
    by_contra hne
    rcases H1_adj_dichotomy (fun h ↦ hne (φ.injective h)) with h12 | h21
    · exact claimH_no_transitive_triangle hmin ⟨r₁.1, r₂.1, out_u r₁,
        Digraph.induce_adj.mp (φ.map_rel_iff.mp h12), heq ▸ hout_adj r₂, hout_adj r₁⟩
    · exact claimH_no_transitive_triangle hmin ⟨r₂.1, r₁.1, out_u r₂,
        Digraph.induce_adj.mp (φ.map_rel_iff.mp h21), heq.symm ▸ hout_adj r₁, hout_adj r₂⟩
  have hu_from_TR : ∀ u ∈ ({u₁, u₂, u₃} : Set V), ∃ r : (T_R : Set V), D.Adj r.1 u := by
    let U3 : Finset V := {u₁, u₂, u₃}
    have hcard_eq : Fintype.card (T_R : Set V) = U3.card := by
      rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
      have : U3.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      have h3 : (Finset.univ.image out_u).card ≤ U3.card := by
        refine Finset.card_le_card fun z hz ↦ ?_
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
        simpa [U3] using hout_mem r
      rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ,
        Fintype.card_congr φ.toEquiv, Fintype.card_fin] at h3
      omega
    have himg : Finset.univ.image out_u = U3 := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; simpa [U3] using hout_mem r
      · rw [Finset.card_image_of_injective _ hout_inj, Finset.card_univ, hcard_eq]
    intro u hu
    have hu_img : u ∈ Finset.univ.image out_u := himg.symm ▸ (by simpa [U3] using hu)
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu_img
    exact ⟨r, hout_adj r⟩
  have hex_u_to_TR : ∃ u ∈ ({u₁, u₂, u₃} : Set V), ∃ rb : (T_R : Set V), D.Adj u rb.1 := by
    by_contra hno; push Not at hno
    have hxy_cov : ∀ r : (T_R : Set V), D.Adj x r.1 ∨ D.Adj y r.1 := fun r ↦ by
      obtain ⟨s, hsS, hsr⟩ := hr_in r
      have hsc : s = u₁ ∨ s = u₂ ∨ s = u₃ ∨ s = x ∨ s = y := by simpa [hS_def] using hsS
      rcases hsc with hs | hs | hs | hs | hs <;> rw [hs] at hsr
      · exact (hno u₁ (.inl rfl) r hsr).elim
      · exact (hno u₂ (.inr (.inl rfl)) r hsr).elim
      · exact (hno u₃ (.inr (.inr rfl)) r hsr).elim
      · exact .inl hsr
      · exact .inr hsr
    have hx_one : ∀ r₁ r₂ : (T_R : Set V), D.Adj x r₁.1 → D.Adj x r₂.1 → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂
      by_contra hne
      have hy_r1 : y ≠ r₁.1 := fun h ↦ hS_disj_TR y (by simp [hS_def]) (h ▸ r₁.2)
      have hy_r2 : y ≠ r₂.1 := fun h ↦ hS_disj_TR y (by simp [hS_def]) (h ▸ r₂.2)
      have h3 : 3 ≤ ({y, r₁.1, r₂.1} : Finset V).card := by
        rw [Finset.card_insert_of_notMem (by simp [hy_r1, hy_r2]),
          Finset.card_pair (fun h ↦ hne (Subtype.ext h))]
      have hle : ({y, r₁.1, r₂.1} : Finset V).card ≤ D.outDegree x := by
        rw [Digraph.outDegree_eq_card_filter]
        refine Finset.card_le_card fun z hz ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hz with hyz | hr1 | hr2
        · rw [hyz]; exact hxy
        · rw [hr1]; exact hr₁
        · rw [hr2]; exact hr₂
      have hxout := hreg.outDegree_eq x
      omega
    have hy_one : ∀ r₁ r₂ : (T_R : Set V), D.Adj y r₁.1 → D.Adj y r₂.1 → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂
      by_contra hne
      rcases H1_adj_dichotomy (fun h ↦ hne (φ.injective h)) with h12 | h21
      · exact claimH_no_transitive_triangle hmin ⟨y, r₁.1, r₂.1,
          hr₁, Digraph.induce_adj.mp (φ.map_rel_iff.mp h12), hr₂⟩
      · exact claimH_no_transitive_triangle hmin ⟨y, r₂.1, r₁.1,
          hr₂, Digraph.induce_adj.mp (φ.map_rel_iff.mp h21), hr₁⟩
    let r0 := φ.symm 0; let r1 := φ.symm 1; let r2 := φ.symm 2
    have h01 : r0 ≠ r1 := fun h ↦ by have := congrArg φ h; simp [r0, r1] at this
    have h02 : r0 ≠ r2 := fun h ↦ by have := congrArg φ h; simp [r0, r2] at this
    have h12 : r1 ≠ r2 := fun h ↦ by have := congrArg φ h; simp [r1, r2] at this
    rcases hxy_cov r0 with h0 | h0 <;> rcases hxy_cov r1 with h1 | h1 <;>
      rcases hxy_cov r2 with h2 | h2
    · exact h01 (hx_one r0 r1 h0 h1)
    · exact h01 (hx_one r0 r1 h0 h1)
    · exact h02 (hx_one r0 r2 h0 h2)
    · exact h12 (hy_one r1 r2 h1 h2)
    · exact h12 (hx_one r1 r2 h1 h2)
    · exact h02 (hy_one r0 r2 h0 h2)
    · exact h01 (hy_one r0 r1 h0 h1)
    · exact h01 (hy_one r0 r1 h0 h1)
  obtain ⟨u, hu_mem, rb, hurb⟩ := hex_u_to_TR
  obtain ⟨ra, hrau⟩ := hu_from_TR u hu_mem
  have hab_ne : ra ≠ rb := fun h ↦ hmin.isOriented.not_adj_symm hrau (h ▸ hurb)
  rcases H1_two_step_of_ne (fun h ↦ hab_ne (φ.injective h)) with hab | ⟨kc, hac, hcb⟩
  · exact claimH_no_transitive_triangle hmin
      ⟨ra.1, u, rb.1, hrau, hurb, Digraph.induce_adj.mp (φ.map_rel_iff.mp hab)⟩
  · let rc := φ.symm kc
    have huc : u = u₁ ∨ u = u₂ ∨ u = u₃ := by simpa using hu_mem
    have huS : u ∈ S := by rcases huc with hu_eq | hu_eq | hu_eq <;> simp [hS_def, hu_eq]
    have hurc : u ≠ rc.1 := fun h ↦ hS_disj_TR u huS (h ▸ rc.2)
    have harc : D_R.Adj ra rc :=
      φ.map_rel_iff.mp (show H1.Adj (φ ra) (φ rc) by rw [φ.apply_symm_apply]; exact hac)
    have hcrb : D_R.Adj rc rb :=
      φ.map_rel_iff.mp (show H1.Adj (φ rc) (φ rb) by rw [φ.apply_symm_apply]; exact hcb)
    exact claimJ_no_subgraph_Q hmin ⟨ra.1, rb.1, u, rc.1, hurc, hrau, hurb,
      Digraph.induce_adj.mp harc, Digraph.induce_adj.mp hcrb⟩

/-- **Claim L**: every arc `x → y` in `D` belongs to a unique directed `3`-cycle `x → y → u → x`.
-/
theorem claimL_unique_three_cycle_of_adj {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {x y : V} (hxy : D.Adj x y) :
    ∃! u : V, D.Adj y u ∧ D.Adj u x := by
  classical
  suffices hex : ∃ u : V, D.Adj y u ∧ D.Adj u x by
    obtain ⟨u, hyu, hux⟩ := hex
    exact ⟨u, ⟨hyu, hux⟩, fun w ⟨hyw, hwx⟩ ↦ claimL_uniqueness hmin hxy hyw hwx hyu hux⟩
  by_contra hno3; push Not at hno3
  have hno3' : ∀ u : V, ¬ (D.Adj y u ∧ D.Adj u x) := fun u ⟨h1, h2⟩ ↦ hno3 u h1 h2
  have hreg := claimF_two_regular hmin
  obtain ⟨u₁, u₂, h12, hu1x, hu2x, hx_in⟩ := exists_pair_inNeighbor_of_two (hreg.inDegree_eq x)
  obtain ⟨u₃, h3x, hu3y, hy_in⟩ := exists_other_inNeighbor_of_two (hreg.inDegree_eq y) hxy
  have hxy_ne : x ≠ y := hmin.isLoopless.ne_of_adj hxy
  have hx1 : x ≠ u₁ := (hmin.isLoopless.ne_of_adj hu1x).symm
  have hx2 : x ≠ u₂ := (hmin.isLoopless.ne_of_adj hu2x).symm
  have hx3 : x ≠ u₃ := h3x.symm
  have hy1 : y ≠ u₁ := fun h ↦ hmin.isOriented.not_adj_symm hxy (h ▸ hu1x)
  have hy2 : y ≠ u₂ := fun h ↦ hmin.isOriented.not_adj_symm hxy (h ▸ hu2x)
  have hy3 : y ≠ u₃ := (hmin.isLoopless.ne_of_adj hu3y).symm
  have h13 : u₁ ≠ u₃ := fun h ↦
    claimH_no_transitive_triangle hmin ⟨u₁, x, y, hu1x, hxy, h ▸ hu3y⟩
  have h23 : u₂ ≠ u₃ := fun h ↦
    claimH_no_transitive_triangle hmin ⟨u₂, x, y, hu2x, hxy, h ▸ hu3y⟩
  have hn_y1 : ¬ D.Adj y u₁ := fun h ↦ hno3 u₁ h hu1x
  have hn_y2 : ¬ D.Adj y u₂ := fun h ↦ hno3 u₂ h hu2x
  have hn_x3 : ¬ D.Adj x u₃ := fun h ↦ claimH_no_transitive_triangle hmin ⟨x, u₃, y, h, hu3y, hxy⟩
  have hn_12 : ¬ D.Adj u₁ u₂ := fun h ↦
    claimH_no_transitive_triangle hmin ⟨u₁, u₂, x, h, hu2x, hu1x⟩
  have hn_21 : ¬ D.Adj u₂ u₁ := fun h ↦
    claimH_no_transitive_triangle hmin ⟨u₂, u₁, x, h, hu1x, hu2x⟩
  have hn_13 : ¬ D.Adj u₁ u₃ := fun h ↦
    claimJ_no_subgraph_Q hmin ⟨u₁, y, x, u₃, hx3, hu1x, hxy, h, hu3y⟩
  have hn_23 : ¬ D.Adj u₂ u₃ := fun h ↦
    claimJ_no_subgraph_Q hmin ⟨u₂, y, x, u₃, hx3, hu2x, hxy, h, hu3y⟩
  have hn32 : ¬ D.Adj u₃ u₂ := claimL_no_u3_u2 hmin hxy hu1x hu2x hu3y hx_in hy_in hno3'
    h12 h13 h23 hx1 hx2 hx3 hy1 hy2 hy3 hxy_ne hn_12 hn_21 hn_13 hn_23 hn_x3 hn_y1 hn_y2
  have hn31 : ¬ D.Adj u₃ u₁ := claimL_no_u3_u2 hmin hxy hu2x hu1x hu3y
    (fun z hzx ↦ (hx_in z hzx).symm) hy_in hno3'
    h12.symm h23 h13 hx2 hx1 hx3 hy2 hy1 hy3 hxy_ne hn_21 hn_12 hn_23 hn_13 hn_x3 hn_y2 hn_y1
  let S : Finset V := {u₁, u₂, u₃, x, y}
  have hS_card : S.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, hx1.symm, hy1.symm]),
      Finset.card_insert_of_notMem (by simp [h23, hx2.symm, hy2.symm]),
      Finset.card_insert_of_notMem (by simp [hx3.symm, hy3.symm]), Finset.card_pair hxy_ne]
  have hno_in_u : ∀ w ∈ ({u₁, u₂, u₃} : Set V), ∀ z ∈ S, ¬ D.Adj z w := by
    intro w hw z hz hzw
    have hzc : z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z = x ∨ z = y := by simpa [S] using hz
    rcases hw with rfl | rfl | rfl
    · rcases hzc with rfl | rfl | rfl | rfl | rfl
      · exact hmin.isLoopless _ hzw
      · exact hn_21 hzw
      · exact hn31 hzw
      · exact hmin.isOriented.not_adj_symm hu1x hzw
      · exact hn_y1 hzw
    · rcases hzc with rfl | rfl | rfl | rfl | rfl
      · exact hn_12 hzw
      · exact hmin.isLoopless _ hzw
      · exact hn32 hzw
      · exact hmin.isOriented.not_adj_symm hu2x hzw
      · exact hn_y2 hzw
    · rcases hzc with rfl | rfl | rfl | rfl | rfl
      · exact hn_13 hzw
      · exact hn_23 hzw
      · exact hmin.isLoopless _ hzw
      · exact hn_x3 hzw
      · exact hmin.isOriented.not_adj_symm hu3y hzw
  have hS_arc : (D.induce (S : Set V)).arcCount = 4 := by
    rw [Digraph.arcCount_eq_card_filter]
    let su1 : ↥(S : Set V) := ⟨u₁, by simp [S]⟩
    let su2 : ↥(S : Set V) := ⟨u₂, by simp [S]⟩
    let su3 : ↥(S : Set V) := ⟨u₃, by simp [S]⟩
    let sx : ↥(S : Set V) := ⟨x, by simp [S]⟩
    let sy : ↥(S : Set V) := ⟨y, by simp [S]⟩
    let A4 : Finset (↥(S : Set V) × ↥(S : Set V)) := {(su1, sx), (su2, sx), (sx, sy), (su3, sy)}
    have hfilt : (Finset.univ.filter fun p : ↥(S : Set V) × ↥(S : Set V) ↦
        (D.induce (S : Set V)).Adj p.1 p.2) = A4 := by
      ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.induce_adj,
        A4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Subtype.ext_iff]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · have hbc : b = u₁ ∨ b = u₂ ∨ b = u₃ ∨ b = x ∨ b = y := by simpa [S] using hb
        rcases hbc with rfl | rfl | rfl | rfl | rfl
        · exact (hno_in_u _ (.inl rfl) a ha hab).elim
        · exact (hno_in_u _ (.inr (.inl rfl)) a ha hab).elim
        · exact (hno_in_u _ (.inr (.inr rfl)) a ha hab).elim
        · rcases hx_in a hab with rfl | rfl
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨rfl, rfl⟩)
        · rcases hy_in a hab with rfl | rfl
          · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
          · exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hu1x, hu2x, hxy, hu3y]
    have hnm1 : (su1, sx) ∉ ({(su2, sx), (sx, sy), (su3, sy)} :
        Finset (↥(S : Set V) × ↥(S : Set V))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Subtype.ext_iff,
        su1, su2, su3, sx, sy]
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      exacts [h12 h, hx1.symm h, h13 h]
    have hnm2 : (su2, sx) ∉ ({(sx, sy), (su3, sy)} :
        Finset (↥(S : Set V) × ↥(S : Set V))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Subtype.ext_iff,
        su2, su3, sx, sy]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      exacts [hx2.symm h, h23 h]
    have hnm3 : (sx, sy) ∉ ({(su3, sy)} : Finset (↥(S : Set V) × ↥(S : Set V))) := by
      simp only [Finset.mem_singleton, Prod.mk.injEq, Subtype.ext_iff, su3, sx, sy]
      rintro ⟨h, _⟩
      exact hx3 h
    rw [hfilt, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
      Finset.card_insert_of_notMem hnm3, Finset.card_singleton]
  have hbd_eq := two_regular_two_mul_arcCount_induce_add_boundary hreg S
  rw [hS_arc, hS_card] at hbd_eq
  have hbd_S : (boundaryFinset D S).card = 12 := by rw [boundaryFinset_card]; omega
  let D' := D.induce (S : Set V)ᶜ
  have harc_D := two_regular_arcCount_compl hreg S
  rw [hS_card] at harc_D
  have hcard_split : Fintype.card ((S : Set V)ᶜ : Set V) + 5 = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Set.ncard_compl, Set.ncard_coe_finset, hS_card, Nat.card_eq_fintype_card]
    have h5 : 5 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
    omega
  have hD'_lt : Fintype.card ((S : Set V)ᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  let X₀ : Set V := {u₁, u₂, u₃}
  let Y₀ : Set V := {x, y}
  have hdisj₀ : Disjoint X₀ Y₀ := Set.disjoint_left.mpr fun z hzX hzY ↦ by
    rcases hzX with rfl | rfl | rfl <;> rcases hzY with rfl | rfl
    · exact hx1.symm rfl
    · exact hy1.symm rfl
    · exact hx2.symm rfl
    · exact hy2.symm rfl
    · exact hx3.symm rfl
    · exact hy3.symm rfl
  let rk₀ : V → ℕ := fun z ↦ if z = x then 0 else 1
  have hred₀ : IsReduciblePair D X₀ Y₀ := by
    refine isReduciblePair_of_in_rank hdisj₀ rk₀ fun z hz a haz ↦ ?_
    rcases hz with hzx | hzy
    · rw [hzx] at haz
      rcases hx_in a haz with ha | ha
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl ha))
    · have hzy' : z = y := hzy
      rw [hzy'] at haz ⊢
      rcases hy_in a haz with ha | ha
      · exact .inr ⟨.inl ha, by simp [rk₀, ha, hxy_ne.symm]⟩
      · exact .inl (.inr (.inr ha))
  have hX₀_card : X₀.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
  have hXY₀ : (X₀ ∪ Y₀)ᶜ = (S : Set V)ᶜ := by
    congr 1; ext z
    simp only [Set.mem_union, X₀, Y₀, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hD'_iso₀ : (D.induce (X₀ ∪ Y₀)ᶜ).Iso D' := isoInduceOfEq D hXY₀
  have hfvs_le := hred₀.fvs_le
  rw [← hD'_iso₀.feedbackVertexNumber_eq, hX₀_card] at hfvs_le
  have hhD'_pos : 1 ≤ hCount D' := by
    by_contra h0
    have hlt := hmin.lt_seven_mul_fvs
    have hhD := claimA_hCount_eq_zero hmin
    dsimp only [D'] at hD'_bound hfvs_le h0
    omega
  have : Fintype D'.WCC := Fintype.ofFinite _
  obtain ⟨R, hR⟩ : ∃ R : D'.WCC, InClassH (D'.induce R.carrier) := by
    by_contra hno; push Not at hno
    have h0 : hCount D' = 0 := by
      rw [hCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro W _; exact hno W
    omega
  let T_R : Finset V := R.finset.image Subtype.val
  have hTR_set : (T_R : Set V) = Subtype.val '' R.carrier := by
    ext v; simp [T_R, Digraph.WCC.coe_finset]
  have hDR_inH : InClassH (D.induce (T_R : Set V)) :=
    hR.iso ((isoInduceSubtypeImage D (S : Set V)ᶜ R.carrier).trans (isoInduceOfEq D hTR_set.symm))
  have hH1 : ∀ C : (D.induce (T_R : Set V)).SCC,
      Nonempty (((D.induce (T_R : Set V)).induce C.carrier).Iso H1) :=
    hDR_inH.forall_scc_iso_H1_of_no_transitive_triangle fun a b c hab hbc hac ↦
      claimH_no_transitive_triangle hmin ⟨a.1, b.1, c.1,
        Digraph.induce_adj.mp hab, Digraph.induce_adj.mp hbc, Digraph.induce_adj.mp hac⟩
  have hcard_TR : T_R.card = 3 * Nat.card (D.induce (T_R : Set V)).SCC := by
    have h := InClassH.card_eq_three_mul_scc_of_all_H1 hH1
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  have harc_TR : (D.induce (T_R : Set V)).arcCount + 1 =
      4 * Nat.card (D.induce (T_R : Set V)).SCC :=
    hDR_inH.arcCount_eq_of_all_H1 hH1
  have hbd_TR_eq := two_regular_two_mul_arcCount_induce_add_boundary hreg T_R
  obtain ⟨hdisj_TR, hbd_mem, hbd_sub⟩ := wcc_compl_adj_mem_S R
  have hbd_TR_le : (boundaryFinset D T_R).card ≤ 12 :=
    (Finset.card_le_card hbd_sub).trans hbd_S.le
  rw [← boundaryFinset_card] at hbd_TR_eq
  have : Finite (D.induce (T_R : Set V)).SCC := inferInstance
  obtain ⟨vR⟩ := hDR_inH.nonempty
  have : Nonempty (D.induce (T_R : Set V)).SCC := ⟨(D.induce (T_R : Set V)).toSCC vR⟩
  have hk_pos : 1 ≤ Nat.card (D.induce (T_R : Set V)).SCC := Nat.card_pos
  have hk_le : Nat.card (D.induce (T_R : Set V)).SCC ≤ 2 := by omega
  rcases (by omega : Nat.card (D.induce (T_R : Set V)).SCC = 1 ∨
      Nat.card (D.induce (T_R : Set V)).SCC = 2) with hk1 | hk2
  · exact claimL_k_one_elim hmin hxy hx_in hy_in rfl hdisj_TR hbd_mem hH1 hk1 ⟨vR.1, vR.2⟩
  · have hTR_card : T_R.card = 6 := by omega
    have hbd_TR : (boundaryFinset D T_R).card = 10 := by omega
    exact claimL_k_two_elim hmin h12 h13 h23 hx1 hx2 hx3 hy1 hy2 hy3 hxy_ne hx_in hy_in rfl
      hbd_S hno_in_u hdisj_TR hbd_mem hbd_sub hTR_card hbd_TR hH1 hk2

end ClaimL

/-! ### Section 3: Claim M -/

section ClaimM

/-- Every vertex of a minimal counterexample `D` has exactly `4` neighbors in `UG(D)`. -/
theorem claimM_neighborSet_ncard {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V) :
    (D.toSimpleGraphInclusive.neighborSet v).ncard = 4 := by
  classical
  have hor : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨hmin.isOriented, rfl⟩
  have hdeg := hor.outDegree_add_inDegree v
  have hreg := claimF_two_regular hmin
  rw [hreg.outDegree_eq v, hreg.inDegree_eq v] at hdeg
  rw [SimpleGraph.ncard_neighborSet, ← hdeg]

/-- Every vertex of a minimal counterexample `D` has degree `4` in `UG(D)`. -/
theorem claimM_degree_four {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    [Fintype (D.toSimpleGraphInclusive.neighborSet v)] :
    D.toSimpleGraphInclusive.degree v = 4 := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact claimM_neighborSet_ncard hmin v

/-- Every edge `{u, v}` of `UG(D)` has a unique common neighbor `w` in `UG(D)`. -/
theorem claimM_unique_three_cycle_undirected {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {u v : V} (huv : D.toSimpleGraphInclusive.Adj u v) :
    ∃! w : V, D.toSimpleGraphInclusive.Adj u w ∧ D.toSimpleGraphInclusive.Adj v w := by
  have hcyc : ∀ {a b : V}, D.Adj a b →
      ∃! w : V, D.toSimpleGraphInclusive.Adj a w ∧ D.toSimpleGraphInclusive.Adj b w := by
    intro a b hab
    obtain ⟨w, ⟨hbw, hwa⟩, huniq⟩ := claimL_unique_three_cycle_of_adj hmin hab
    refine ⟨w, ⟨⟨(hmin.isLoopless.ne_of_adj hwa).symm, .inr hwa⟩,
        ⟨hmin.isLoopless.ne_of_adj hbw, .inl hbw⟩⟩, fun w' ⟨haw', hbw'⟩ ↦ ?_⟩
    rcases haw'.2 with h1 | h1 <;> rcases hbw'.2 with h2 | h2
    · exact (claimH_no_transitive_triangle hmin ⟨a, b, w', hab, h2, h1⟩).elim
    · exact (claimH_no_transitive_triangle hmin ⟨a, w', b, h1, h2, hab⟩).elim
    · exact huniq w' ⟨h2, h1⟩
    · exact (claimH_no_transitive_triangle hmin ⟨w', a, b, h1, hab, h2⟩).elim
  rcases huv.2 with hab | hba
  · exact hcyc hab
  · obtain ⟨w, ⟨hvw, huw⟩, huniq⟩ := hcyc hba
    exact ⟨w, ⟨huw, hvw⟩, fun w' ⟨huw', hvw'⟩ ↦ huniq w' ⟨hvw', huw'⟩⟩

/-- **Claim M**: for every vertex `v`, the neighborhood `N(v)` in `UG(D)` induces a `1`-regular
matching of size `2` (`G_D[N(v)]` has every vertex of degree `1`). -/
theorem claimM_nbr_induced_matching {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V) :
    ∀ u ∈ D.toSimpleGraphInclusive.neighborSet v,
      ∃! w ∈ D.toSimpleGraphInclusive.neighborSet v, D.toSimpleGraphInclusive.Adj u w := by
  intro u hu
  obtain ⟨w, ⟨hvw, huw⟩, huniq⟩ := claimM_unique_three_cycle_undirected hmin hu
  exact ⟨w, ⟨hvw, huw⟩, fun w' ⟨hvw', huw'⟩ ↦ huniq w' ⟨hvw', huw'⟩⟩

private lemma nbrMatchFun_exists {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V) (u : D.toSimpleGraphInclusive.neighborSet v) :
    ∃ w : D.toSimpleGraphInclusive.neighborSet v, D.toSimpleGraphInclusive.Adj u.1 w.1 := by
  obtain ⟨w, ⟨hvw, huw⟩, _⟩ := claimM_nbr_induced_matching hmin v u.1 u.2
  exact ⟨⟨w, hvw⟩, huw⟩

private noncomputable def nbrMatchFun {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    (u : D.toSimpleGraphInclusive.neighborSet v) :
    D.toSimpleGraphInclusive.neighborSet v :=
  Classical.choose (nbrMatchFun_exists hmin v u)

private lemma nbrMatchFun_adj {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    (u : D.toSimpleGraphInclusive.neighborSet v) :
    D.toSimpleGraphInclusive.Adj u.1 (nbrMatchFun hmin v u).1 :=
  Classical.choose_spec (nbrMatchFun_exists hmin v u)

private lemma nbrMatchFun_uniq {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    {u w : D.toSimpleGraphInclusive.neighborSet v} (huw : D.toSimpleGraphInclusive.Adj u.1 w.1) :
    w = nbrMatchFun hmin v u := by
  obtain ⟨_, _, huniq⟩ := claimM_nbr_induced_matching hmin v u.1 u.2
  exact Subtype.ext ((huniq w.1 ⟨w.2, huw⟩).trans
    (huniq (nbrMatchFun hmin v u).1 ⟨(nbrMatchFun hmin v u).2, nbrMatchFun_adj hmin v u⟩).symm)

/-- The fixed-point-free involution on `N(v)` induced by the matching in `UG(D)[N(v)]`. -/
noncomputable def claimM_nbr_matching_equiv {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V) :
    Equiv.Perm (D.toSimpleGraphInclusive.neighborSet v) where
  toFun := nbrMatchFun hmin v
  invFun := nbrMatchFun hmin v
  left_inv u := (nbrMatchFun_uniq hmin v (nbrMatchFun_adj hmin v u).symm).symm
  right_inv u := (nbrMatchFun_uniq hmin v (nbrMatchFun_adj hmin v u).symm).symm

/-- Two neighbors of `v` in `UG(D)` are adjacent iff they are paired by
`claimM_nbr_matching_equiv`. -/
theorem claimM_nbr_matching_equiv_adj_iff {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    (u w : D.toSimpleGraphInclusive.neighborSet v) :
    D.toSimpleGraphInclusive.Adj u.1 w.1 ↔ w = claimM_nbr_matching_equiv hmin v u :=
  ⟨fun h ↦ nbrMatchFun_uniq hmin v h, fun h ↦ h ▸ nbrMatchFun_adj hmin v u⟩

/-- `claimM_nbr_matching_equiv` is an involution. -/
theorem claimM_nbr_matching_equiv_involutive {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    (u : D.toSimpleGraphInclusive.neighborSet v) :
    claimM_nbr_matching_equiv hmin v (claimM_nbr_matching_equiv hmin v u) = u :=
  (claimM_nbr_matching_equiv hmin v).left_inv u

/-- `claimM_nbr_matching_equiv` has no fixed points. -/
theorem claimM_nbr_matching_equiv_ne {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (v : V)
    (u : D.toSimpleGraphInclusive.neighborSet v) :
    claimM_nbr_matching_equiv hmin v u ≠ u := by
  intro heq
  have hadj := (claimM_nbr_matching_equiv_adj_iff hmin v u u).mpr heq.symm
  exact D.toSimpleGraphInclusive.loopless.irrefl u.1 hadj

end ClaimM

end Papers.arxiv_2512_01676
