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
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Papers.arxiv_2512_01676.ClassH
public import Papers.arxiv_2512_01676.ClassHLemma
public import Papers.arxiv_2512_01676.ClassHTree
public import Papers.arxiv_2512_01676.OrgraphDelta4Setup

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Claims C and D for Oriented Graphs with `Δ ≤ 4`

This module proves Claims C and D of `arXiv:2512.01676v1` for a minimal counterexample `D`:
every induced subdigraph in `InClassH` has at least `3` boundary arcs, deleting any vertex subset
`S` creates at most `(boundary_arcs S) / 3` components in `InClassH`, and every vertex has positive
out-degree and in-degree.

## Main declarations

- `claimC_three_le_boundary_arcs`
- `three_mul_hCount_induce_compl_le_arcCountBetween`
- `hCount_induce_compl_le_of_boundary_le`
- `claimD_one_le_outDegree`, `claimD_one_le_inDegree`, `claimD_two_le_totalDegree`

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  Claims C and D.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u

section ClaimCD

private lemma boundaryFinset_subset_of_wcc {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} (W : (D.induce (S : Set V)ᶜ).WCC) :
    let T : Finset V := W.finset.image Subtype.val
    boundaryFinset D T ⊆ boundaryFinset D S := by
  classical
  intro T p hp
  have hT_sub : T ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  rw [mem_boundaryFinset] at hp ⊢
  rcases hp with ⟨hab, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have h1Sc : p.1 ∈ Sᶜ := hT_sub h1
    by_cases hp2S : p.2 ∈ S
    · exact ⟨hab, .inr ⟨Finset.mem_compl.mp h1Sc, hp2S⟩⟩
    · obtain ⟨y₁, hy₁, hy₁eq⟩ := Finset.mem_image.mp h1
      have hy₂ : (⟨p.2, hp2S⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.finset :=
        Digraph.WCC.mem_finset_of_adj_left hy₁ (Digraph.induce_adj.mpr (hy₁eq.symm ▸ hab))
      exact (h2 (Finset.mem_image.mpr ⟨⟨p.2, hp2S⟩, hy₂, rfl⟩)).elim
  · have h2Sc : p.2 ∈ Sᶜ := hT_sub h2
    by_cases hp1S : p.1 ∈ S
    · exact ⟨hab, .inl ⟨hp1S, Finset.mem_compl.mp h2Sc⟩⟩
    · obtain ⟨y₂, hy₂, hy₂eq⟩ := Finset.mem_image.mp h2
      have hy₁ : (⟨p.1, hp1S⟩ : ((S : Set V)ᶜ : Set V)) ∈ W.finset :=
        Digraph.WCC.mem_finset_of_adj_right hy₂ (Digraph.induce_adj.mpr (hy₂eq.symm ▸ hab))
      exact (h1 (Finset.mem_image.mpr ⟨⟨p.1, hp1S⟩, hy₁, rfl⟩)).elim

private lemma boundaryFinset_wcc_disjoint {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V} {W₁ W₂ : (D.induce (S : Set V)ᶜ).WCC} (hne : W₁ ≠ W₂) :
    Disjoint (boundaryFinset D (W₁.finset.image Subtype.val))
      (boundaryFinset D (W₂.finset.image Subtype.val)) := by
  classical
  let T₁ : Finset V := W₁.finset.image Subtype.val
  let T₂ : Finset V := W₂.finset.image Subtype.val
  have hT₁_sub : T₁ ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  have hT₂_sub : T₂ ⊆ Sᶜ := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
  have hdisj : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp hx₂
    exact Finset.disjoint_left.mp (Digraph.WCC.disjoint_finset_of_ne hne)
      hy₁ ((Subtype.ext heq.symm : y₁ = y₂) ▸ hy₂)
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have hpS := mem_boundaryFinset.mp (boundaryFinset_subset_of_wcc W₁ hp₁)
  rw [mem_boundaryFinset] at hp₁ hp₂
  rcases hpS.2 with ⟨hp1S, _⟩ | ⟨_, hp2S⟩
  · have hp2_T₁ : p.2 ∈ T₁ := hp₁.2.elim
      (fun h ↦ ((Finset.mem_compl.mp (hT₁_sub h.1)) hp1S).elim) (fun h ↦ h.2)
    have hp2_T₂ : p.2 ∈ T₂ := hp₂.2.elim
      (fun h ↦ ((Finset.mem_compl.mp (hT₂_sub h.1)) hp1S).elim) (fun h ↦ h.2)
    exact Finset.disjoint_left.mp hdisj hp2_T₁ hp2_T₂
  · have hp1_T₁ : p.1 ∈ T₁ := hp₁.2.elim
      (fun h ↦ h.1) (fun h ↦ ((Finset.mem_compl.mp (hT₁_sub h.2)) hp2S).elim)
    have hp1_T₂ : p.1 ∈ T₂ := hp₂.2.elim
      (fun h ↦ h.1) (fun h ↦ ((Finset.mem_compl.mp (hT₂_sub h.2)) hp2S).elim)
    exact Finset.disjoint_left.mp hdisj hp1_T₁ hp1_T₂

/-- **Claim C**: every induced subdigraph of `D` belonging to `InClassH` has at least `3` arcs
between its vertex set and the rest of `D`. -/
theorem claimC_three_le_boundary_arcs {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hmin : IsMinCounterexample D) {S : Finset V} (hH : InClassH (D.induce (S : Set V))) :
    3 ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  have hSne : S.Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hH.nonempty; exact ⟨v, hv⟩
  have hSnu : S ≠ Finset.univ := fun huniv ↦ by
    have hcar : (S : Set V) = Set.univ := by rw [huniv]; simp
    exact claimA_not_inClassH hmin (hH.iso ((isoInduceOfEq D hcar).trans (isoInduceUniv D)))
  by_contra hlt
  have hge2 := claimA_two_le_boundary_arcs hmin hSne hSnu
  have hq2 : D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S = 2 := by omega
  let D' := D.induce (S : Set V)ᶜ
  have hSc_ne : (Sᶜ : Finset V).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro h; apply hSnu; rw [← Finset.compl_empty, ← h, compl_compl])
  have hD'_conn : D'.toSimpleGraphInclusive.Connected := by
    have : Nonempty ((S : Set V)ᶜ : Set V) :=
      ⟨⟨hSc_ne.choose, Finset.mem_compl.mp hSc_ne.choose_spec⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    rw [← Digraph.toWCC_eq_iff_reachable]
    by_contra hne
    let W₁ := D'.toWCC a
    let W₂ := D'.toWCC b
    let T₁ : Finset V := W₁.finset.image Subtype.val
    let T₂ : Finset V := W₂.finset.image Subtype.val
    have hT₁_sub : T₁ ⊆ Sᶜ := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
    have hT₂_sub : T₂ ⊆ Sᶜ := fun x hx ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_compl.mpr y.2
    have hT₁_ne : T₁.Nonempty := by
      obtain ⟨x, hx⟩ := W₁.finset_nonempty; exact ⟨x.1, Finset.mem_image_of_mem _ hx⟩
    have hT₂_ne : T₂.Nonempty := by
      obtain ⟨x, hx⟩ := W₂.finset_nonempty; exact ⟨x.1, Finset.mem_image_of_mem _ hx⟩
    have hT₁_nu : T₁ ≠ Finset.univ := fun huniv ↦ by
      obtain ⟨s, hs⟩ := hSne
      exact (Finset.mem_compl.mp (hT₁_sub (huniv ▸ Finset.mem_univ s))) hs
    have hT₂_nu : T₂ ≠ Finset.univ := fun huniv ↦ by
      obtain ⟨s, hs⟩ := hSne
      exact (Finset.mem_compl.mp (hT₂_sub (huniv ▸ Finset.mem_univ s))) hs
    have h2_1 := claimA_two_le_boundary_arcs hmin hT₁_ne hT₁_nu
    have h2_2 := claimA_two_le_boundary_arcs hmin hT₂_ne hT₂_nu
    have hsum_le := Finset.card_le_card (Finset.union_subset
      (boundaryFinset_subset_of_wcc W₁) (boundaryFinset_subset_of_wcc W₂))
    rw [Finset.card_union_of_disjoint (boundaryFinset_wcc_disjoint hne),
      boundaryFinset_card, boundaryFinset_card, boundaryFinset_card] at hsum_le
    dsimp only [T₁, T₂, W₁, W₂] at h2_1 h2_2
    omega
  have hhD'_le : hCount D' ≤ 1 := hCount_le_one_of_connected hD'_conn
  have hS_lt : Fintype.card (S : Set V) < Fintype.card V := by
    have hcard : Fintype.card (S : Set V) = S.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hlt_card : S.card < (Finset.univ : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSnu⟩)
    rw [Finset.card_univ] at hlt_card; omega
  have hD'_lt : Fintype.card ((S : Set V)ᶜ : Set V) < Fintype.card V := by
    have hsplit : Fintype.card (S : Set V) + Fintype.card ((S : Set V)ᶜ : Set V) =
        Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        ← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
        Set.union_compl_self, Set.ncard_univ]
    have hSpos : 0 < Fintype.card (S : Set V) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact hSne.card_pos
    omega
  have hB_card : (boundaryFinset D S).card = 2 := by rw [boundaryFinset_card, hq2]
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (boundaryFinset D S).card)
  have hB_eq : boundaryFinset D S = {p, q} :=
    (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      (by rw [hB_card, Finset.card_pair hpq])).symm
  obtain ⟨x, hx_end⟩ : ∃ x : (S : Set V), x.1 = p.1 ∨ x.1 = p.2 := by
    rw [mem_boundaryFinset] at hp
    rcases hp.2 with ⟨hp1, _⟩ | ⟨_, hp2⟩
    · exact ⟨⟨p.1, hp1⟩, .inl rfl⟩
    · exact ⟨⟨p.2, hp2⟩, .inr rfl⟩
  have hsingleton : ∀ C : (D.induce (S : Set V)).SCC,
      (C.carrier ∩ ({x} : Set (S : Set V))).ncard ≤ 1 := fun C ↦
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans (Set.ncard_singleton x).le
  obtain ⟨F_H, hF_H, hF_H_card, hxF_H⟩ := (Hlemma_b hH).2 {x} hsingleton
  have hx_mem_FH : x ∈ F_H := hxF_H (Set.mem_singleton x)
  obtain ⟨F', hF', hF'_card⟩ := D'.exists_isFeedbackVertexSet_ncard_eq
  have hfvs_D := fvs_le_add_of_at_most_one_cross_arc hF_H hF' ⟨q.1, q.2, fun a b haF hbF hs hab ↦ by
    have habB : (a, b) ∈ boundaryFinset D S := mem_boundaryFinset.mpr ⟨hab, hs⟩
    rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at habB
    rcases habB with rfl | hqeq
    · rcases hx_end with hxa | hxb
      · exact (haF (.inl ⟨x, hx_mem_FH, hxa⟩)).elim
      · exact (hbF (.inl ⟨x, hx_mem_FH, hxb⟩)).elim
    · exact Prod.mk.inj hqeq⟩
  have hH_fvs := Hlemma_a hH
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have harc_split := arcCount_eq_induce_add_boundary D S
  have hcard_split : Fintype.card (S : Set V) + Fintype.card ((S : Set V)ᶜ : Set V) =
      Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hlt_D := hmin.lt_seven_mul_fvs
  have hhD := claimA_hCount_eq_zero hmin
  dsimp only [D'] at hhD'_le hF'_card hD'_bound
  omega

/-- Consequence of Claim C: deleting a vertex subset `S` produces at most
`(boundary_arcs S) / 3` components in `InClassH`. -/
theorem three_mul_hCount_induce_compl_le_arcCountBetween {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinCounterexample D) (S : Finset V) :
    3 * hCount (D.induce (S : Set V)ᶜ) ≤ D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S := by
  classical
  let D' := D.induce (S : Set V)ᶜ
  have : Fintype D'.WCC := Fintype.ofFinite _
  let BW : D'.WCC → Finset (V × V) := fun W ↦ boundaryFinset D (W.finset.image Subtype.val)
  have hBW_ge : ∀ W : D'.WCC, InClassH (D'.induce W.carrier) → 3 ≤ (BW W).card := by
    intro W hWH
    let T : Finset V := W.finset.image Subtype.val
    have hT_set : (T : Set V) = Subtype.val '' W.carrier := by
      ext x; simp only [T, Finset.coe_image, Digraph.WCC.coe_finset]
    have hTH : InClassH (D.induce (T : Set V)) :=
      hWH.iso ((isoInduceSubtypeImage D (S : Set V)ᶜ W.carrier).trans (isoInduceOfEq D hT_set.symm))
    rw [show BW W = boundaryFinset D T from rfl, boundaryFinset_card]
    exact claimC_three_le_boundary_arcs hmin hTH
  let HW : Finset D'.WCC := Finset.univ.filter fun W : D'.WCC ↦ InClassH (D'.induce W.carrier)
  have hcard_le : 3 * HW.card ≤ (boundaryFinset D S).card := by
    calc 3 * HW.card = ∑ _W ∈ HW, 3 := by simp [mul_comm]
      _ ≤ ∑ W ∈ HW, (BW W).card := Finset.sum_le_sum fun W hW ↦ hBW_ge W (Finset.mem_filter.mp hW).2
      _ = (HW.biUnion BW).card :=
        (Finset.card_biUnion fun W₁ _ W₂ _ hne ↦ boundaryFinset_wcc_disjoint hne).symm
      _ ≤ (boundaryFinset D S).card := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun W _ ↦ boundaryFinset_subset_of_wcc W)
  rw [hCount_eq_card_filter, ← boundaryFinset_card]; exact hcard_le

/-- Helper: convenient integer bound `h(D - S) ≤ 1` when `boundary_arcs S ≤ 5` (e.g. `≤ 4`). -/
theorem hCount_induce_compl_le_one_of_boundary_le_five {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinCounterexample D) {S : Finset V}
    (hb : D.arcCountBetween S Sᶜ + D.arcCountBetween Sᶜ S ≤ 5) :
    hCount (D.induce (S : Set V)ᶜ) ≤ 1 := by
  have h3 := three_mul_hCount_induce_compl_le_arcCountBetween hmin S
  omega

private lemma boundary_singleton_eq_totalDegree {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hloop : D.IsLoopless) (x : V) :
    D.arcCountBetween {x} {x}ᶜ + D.arcCountBetween {x}ᶜ {x} = D.totalDegree x := by
  classical
  have h1 : D.arcCountBetween {x} {x}ᶜ = D.outDegree x := by
    rw [Digraph.arcCountBetween_eq_card_filter, Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun w hw ↦ ⟨(x, w), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_compl] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.1.1 ▸ hp.2
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) heq
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl]
      exact ⟨⟨trivial, fun hwx ↦ hloop x (hwx ▸ hw)⟩, hw⟩
  have h2 : D.arcCountBetween {x}ᶜ {x} = D.inDegree x := by
    rw [Digraph.arcCountBetween_eq_card_filter, Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun u hu ↦ ⟨(u, x), ?_, rfl⟩)
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_compl] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp.1.2 ▸ hp.2
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact Prod.ext heq (hp₁.1.2.trans hp₂.1.2.symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl]
      exact ⟨⟨fun hux ↦ hloop x (hux ▸ hu), trivial⟩, hu⟩
  rw [h1, h2, Digraph.totalDegree_def]

/-- **Claim D (out-degree)**: every vertex of `D` has out-degree at least `1`. -/
theorem claimD_one_le_outDegree {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (x : V) : 1 ≤ D.outDegree x := by
  classical
  by_contra hlt
  have hout0 : D.outDegree x = 0 := by omega
  have hB := claimB_four_le_card hmin
  have hne_univ : ({x} : Finset V) ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h; simp at this; omega
  have hconn := claimA_two_le_boundary_arcs hmin (Finset.singleton_nonempty x) hne_univ
  have hbd := boundary_singleton_eq_totalDegree hmin.isLoopless x
  have hdeg_pos : 1 ≤ D.totalDegree x := by omega
  let D' := D.induce (({x} : Finset V) : Set V)ᶜ
  have hfvs_le : D.feedbackVertexNumber ≤ D'.feedbackVertexNumber := by
    obtain ⟨F', hF', hF'card⟩ := D'.exists_isFeedbackVertexSet_ncard_eq
    have hF : D.IsFeedbackVertexSet (Subtype.val '' F') := by
      rw [Digraph.isFeedbackVertexSet_iff] at hF' ⊢
      intro v hvv
      have hne_x : ∀ {a b : ((Subtype.val '' F')ᶜ : Set V)},
          TransGen (D.induce (Subtype.val '' F')ᶜ).Adj a b → a.1 ≠ x := by
        intro a b hab
        cases hab using TransGen.head_induction_on with
        | single h =>
          intro hax
          have h' : D.Adj a.1 b.1 := Digraph.induce_adj.mp h
          rw [hax] at h'
          exact (Digraph.outDegree_eq_zero_iff.mp hout0) b.1 h'
        | head h _ =>
          intro hax
          have h' : D.Adj a.1 _ := Digraph.induce_adj.mp h
          rw [hax] at h'
          exact (Digraph.outDegree_eq_zero_iff.mp hout0) _ h'
      have hlift : ∀ {a b : ((Subtype.val '' F')ᶜ : Set V)},
          (hab : TransGen (D.induce (Subtype.val '' F')ᶜ).Adj a b) →
          (hb : b.1 ≠ x) →
          TransGen (D'.induce F'ᶜ).Adj
            ⟨⟨a.1, fun ha ↦ hne_x hab (Finset.mem_singleton.mp ha)⟩,
              fun ha ↦ a.2 ⟨_, ha, rfl⟩⟩
            ⟨⟨b.1, fun hb' ↦ hb (Finset.mem_singleton.mp hb')⟩,
              fun hb' ↦ b.2 ⟨_, hb', rfl⟩⟩ := by
        intro a b hab; induction hab with
        | @single y h =>
          intro hy
          have h' : D.Adj a.1 y.1 := Digraph.induce_adj.mp h
          have ha_ne : a.1 ≠ x := hne_x (TransGen.single h)
          have h'' : D'.Adj ⟨a.1, fun ha ↦ ha_ne (Finset.mem_singleton.mp ha)⟩
              ⟨y.1, fun hy' ↦ hy (Finset.mem_singleton.mp hy')⟩ :=
            Digraph.induce_adj.mpr h'
          exact .single (Digraph.induce_adj.mpr h'')
        | @tail y z hy hyz ih =>
          intro hz
          have h' : D.Adj y.1 z.1 := Digraph.induce_adj.mp hyz
          have hy_ne : y.1 ≠ x := fun hyx ↦ by
            rw [hyx] at h'
            exact (Digraph.outDegree_eq_zero_iff.mp hout0) z.1 h'
          have h'' : D'.Adj ⟨y.1, fun hy' ↦ hy_ne (Finset.mem_singleton.mp hy')⟩
              ⟨z.1, fun hz' ↦ hz (Finset.mem_singleton.mp hz')⟩ :=
            Digraph.induce_adj.mpr h'
          exact (ih hy_ne).tail (Digraph.induce_adj.mpr h'')
      exact hF' _ (hlift hvv (hne_x hvv))
    rw [← hF'card, ← Set.ncard_image_of_injective F' Subtype.val_injective]
    exact Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet hF
  have hh_le : hCount D' ≤ 1 := hCount_induce_compl_le_one_of_boundary_le_five hmin
    (by rw [hbd]; exact (hmin.totalDegree_le x).trans (by decide))
  have hcard_D' : Fintype.card ((({x} : Finset V) : Set V)ᶜ : Set V) + 1 = Fintype.card V := by
    have hc : Fintype.card ((({x} : Finset V) : Set V)ᶜ : Set V) =
        (({x} : Finset V)ᶜ : Finset V).card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      congr 1; simp
    have hcompl : (({x} : Finset V)ᶜ : Finset V).card = Fintype.card V - 1 := by
      rw [Finset.card_compl, Finset.card_singleton]
    omega
  have hD'_lt : Fintype.card ((({x} : Finset V) : Set V)ᶜ : Set V) < Fintype.card V := by omega
  have hD'_bound := hmin.bound_of_lt hD'_lt (hmin.isOriented.induce _)
    ((Digraph.maxTotalDegree_induce_le D _).trans hmin.maxTotalDegree_le)
  have harc_split := arcCount_eq_induce_add_boundary D ({x} : Finset V)
  have harc_sing : (D.induce (({x} : Finset V) : Set V)).arcCount = 0 := by
    rw [Digraph.arcCount_eq_zero_iff]; ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Digraph.induce_adj, Digraph.bot_adj, iff_false]
    intro hab
    exact hmin.isLoopless.ne_of_adj hab
      ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
  have hlt_D := hmin.lt_seven_mul_fvs
  dsimp only [D'] at hfvs_le hh_le hD'_bound
  omega

/-- **Claim D (in-degree)**: every vertex of `D` has in-degree at least `1`. -/
theorem claimD_one_le_inDegree {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (x : V) : 1 ≤ D.inDegree x := by
  simpa using claimD_one_le_outDegree hmin.reverse x

/-- **Claim D (total degree)**: every vertex of `D` has total degree at least `2`. -/
theorem claimD_two_le_totalDegree {V : Type u} [Fintype V] {D : Digraph V}
    (hmin : IsMinCounterexample D) (x : V) : 2 ≤ D.totalDegree x := by
  rw [Digraph.totalDegree_def]
  have := claimD_one_le_outDegree hmin x
  have := claimD_one_le_inDegree hmin x
  omega

end ClaimCD

end Papers.arxiv_2512_01676
