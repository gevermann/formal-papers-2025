module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Liu, Tian Xie, Qin Zhao, "Planar
   Turán number of quasi-double stars", arXiv:2507.11860, https://arxiv.org/abs/2507.11860v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11860.Defs

import Mathlib.Tactic.Linarith
import Papers.arxiv_2507_11860.Preliminaries

/-!
# Planar Turán Upper Bounds for $h + k \in \{5, 6\}$

Proves the structural isolation claims around $(h+k)$-$(h+k)$ edges and $(h+k)$-$l$-$(h+k)$
paths, together with the inductive edge-count upper bounds $\frac{15}{7}n$ when $h + k = 5$ and
$\frac{5}{2}n$ when $h + k = 6$ for `arXiv:2507.11860v1` under standard Lean axioms.

## Main declarations

* `closed_edgeNeighUnion_of_isPQEdge`: $S[xy]$ is closed under adjacency around an
  $(h+k)$-$(h+k)$ edge.
* `neighborFinset_eq_and_closed_of_isPQLPath`: for a non-adjacent $(h+k)$-$l$-$(h+k)$ path
  $xyz$, $N(x) = N(z)$ and $N[x] \cup \{z\}$ is closed under adjacency.
* `ncard_edgeSet_le_of_sum_eq_five_of_pqEdge`,
  `ncard_edgeSet_le_of_sum_eq_five_of_pqlPath`,
  `ncard_edgeSet_le_of_sum_eq_five_of_pqStar`,
  `ncard_edgeSet_le_of_sum_eq_five`: the $h + k = 5$ inductive step ($e(G) \le \frac{15}{7}n$).
* `ncard_edgeSet_le_of_sum_eq_six_of_pqEdge`,
  `ncard_edgeSet_le_of_sum_eq_six_of_pqlPath`,
  `ncard_edgeSet_le_of_sum_eq_six_of_pqStar`,
  `ncard_edgeSet_le_of_sum_eq_six`: the $h + k = 6$ inductive step ($e(G) \le \frac{5}{2}n$).

## Source correspondence

* `quasi-DS-submit.tex` (`arXiv:2507.11860v1`) Section 3:
  Claims `S-com` and `S-3path`, Subsection 3.1 (`lem-s14`, `lem-5k5`, `lem-54star`, and the
  $h + k = 5$ degree-layer wrap-up), and Subsection 3.2 (`lem-s15`, `lem-6k6path`, `lem-65star`,
  and the $h + k = 6$ degree-layer wrap-up).

## Formalization Notes

* Claims `S-com` (`closed_edgeNeighUnion_of_isPQEdge`) and `S-3path`
  (`neighborFinset_eq_and_closed_of_isPQLPath`) state the standing Section 3 assumptions
  $1 \le h$, $\delta(G) \ge h + 1$, and $\delta(G) \ge 3$ explicitly, and `S-3path` omits the
  unused middle-degree bounds $3 \le l \le h + k - 1$.
-/

public section

namespace Papers.arxiv_2507_11860

open SimpleGraph Finset

universe u

section SharedHelpers

private lemma false_of_three_common_adj {V : Type u}
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {a₁ a₂ a₃ : V} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    {B : Finset V} (hB : 3 ≤ B.card)
    (hadj : ∀ b ∈ B, G.Adj a₁ b ∧ G.Adj a₂ b ∧ G.Adj a₃ b) : False := by
  classical
  let A : Finset V := {a₁, a₂, a₃}
  have hA_card : 3 ≤ A.card := by
    have h1 : a₁ ∉ ({a₂, a₃} : Finset V) := by simp [h12, h13]
    have h2 : a₂ ∉ ({a₃} : Finset V) := by simp [h23]
    dsimp [A]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨h_1, h_2, h_3⟩ := hadj a hb
    rcases Finset.mem_insert.mp ha with ha1 | ha'
    · rw [ha1] at h_1; exact G.loopless.irrefl a₁ h_1
    · rcases Finset.mem_insert.mp ha' with ha2 | ha3
      · rw [ha2] at h_2; exact G.loopless.irrefl a₂ h_2
      · rw [Finset.mem_singleton.mp ha3] at h_3; exact G.loopless.irrefl a₃ h_3
  refine completeBipartiteGraph_fin3_free_of_disjoint G hpl hdisj hA_card hB ?_
  intro a ha b hb
  obtain ⟨h_1, h_2, h_3⟩ := hadj b hb
  rcases Finset.mem_insert.mp ha with ha1 | ha'
  · rw [ha1]; exact h_1
  · rcases Finset.mem_insert.mp ha' with ha2 | ha3
    · rw [ha2]; exact h_2
    · rw [Finset.mem_singleton.mp ha3]; exact h_3

private lemma induce_compl_edgeSet_le_of_nonempty {V : Type u} [Fintype V]
    {G : SimpleGraph V} {h k : ℕ} {τ : ℝ}
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ τ * (Fintype.card W : ℝ))
    {S : Finset V} (hS : S.Nonempty) :
    ((G.induce ((S : Set V)ᶜ)).edgeSet.ncard : ℝ) ≤
      τ * ((Fintype.card V - S.card : ℕ) : ℝ) := by
  classical
  have hcard_eq : Fintype.card ↥((S : Set V)ᶜ) = Fintype.card V - S.card := by
    rw [← Nat.card_eq_fintype_card, natCard_compl_finset]
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hlt : Fintype.card ↥((S : Set V)ᶜ) < Fintype.card V := by omega
  have h := hIH (G.induce ((S : Set V)ᶜ)) hlt (hpl.induce _) (free_induce G hfree _)
  rwa [hcard_eq] at h

private lemma ncard_edgeSet_le_of_closed_and_induce_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} {h k : ℕ} {τ : ℝ}
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ τ * (Fintype.card W : ℝ))
    {S : Finset V} (hS : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S)
    (hS_bd : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤ τ * (S.card : ℝ)) :
    (G.edgeSet.ncard : ℝ) ≤ τ * (Fintype.card V : ℝ) := by
  have hsplit : (G.edgeSet.ncard : ℝ) =
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) +
        ((G.induce ((S : Set V)ᶜ)).edgeSet.ncard : ℝ) := by
    exact_mod_cast ncard_edgeSet_eq_induce_add_compl_of_closed G hclosed
  have hrest := induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hS
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rw [Nat.cast_sub hS_le] at hrest
  linarith

private lemma two_mul_ncard_induce_eq_sum_degree_of_closed {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) :
    2 * (G.induce (C : Set V)).edgeSet.ncard = ∑ u ∈ C, G.degree u := by
  classical
  have hcross_empty : betweenEdgeFinset G C Cᶜ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    rw [mem_edgeFinset, mem_edgeSet] at heG
    exact (Finset.mem_compl.mp hv) (hclosed u hu v heG)
  have h2 := two_mul_card_betweenEdgeFinset_self_add_compl G C
  rw [hcross_empty, Finset.card_empty, add_zero, ← ncard_induce_edgeSet_eq] at h2
  exact h2

private lemma card_neighbor_inter_leftPrivateNeigh_le {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hfree : (quasiDoubleStar h k).Free G) {x y : V} (hxy : G.Adj x y)
    (hy_deg : k + 1 ≤ G.degree y) {u : V} (hu : u ∈ leftPrivateNeigh G x y) :
    (G.neighborFinset u ∩ leftPrivateNeigh G x y).card ≤ h - 1 := by
  by_contra hlt
  obtain ⟨hxu, huy, hnyu⟩ := (mem_leftPrivateNeigh G).mp hu
  have hL_card : h ≤ (G.neighborFinset u ∩ leftPrivateNeigh G x y).card := by omega
  have hR_card : k ≤ ((G.neighborFinset y).erase x).card := by
    have hx_mem : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hxy.symm
    rw [Finset.card_erase_of_mem hx_mem, card_neighborFinset_eq_degree]
    omega
  have hxL : x ∉ G.neighborFinset u ∩ leftPrivateNeigh G x y := fun hm ↦
    G.loopless.irrefl x ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hm).2).1
  have hyL : y ∉ G.neighborFinset u ∩ leftPrivateNeigh G x y := fun hm ↦
    ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hm).2).2.1 rfl
  have huR : u ∉ (G.neighborFinset y).erase x := fun hm ↦
    hnyu ((mem_neighborFinset G y u).mp (Finset.erase_subset x _ hm))
  have hxR : x ∉ (G.neighborFinset y).erase x := Finset.notMem_erase x _
  have hLR : Disjoint (G.neighborFinset u ∩ leftPrivateNeigh G x y)
      ((G.neighborFinset y).erase x) := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    have hnyw := ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hwL).2).2.2
    exact hnyw ((mem_neighborFinset G y w).mp (Finset.erase_subset x _ hwR))
  exact (quasiDoubleStar_not_free_of_parts hxu.symm hxy huy Finset.inter_subset_left
    (Finset.erase_subset x _) hL_card hR_card hxL hyL huR hxR hLR) hfree

private lemma two_mul_card_betweenEdgeFinset_self_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    2 * (betweenEdgeFinset G A A).card ≤ ∑ u ∈ A, (G.neighborFinset u ∩ A).card := by
  let P : Finset (V × V) :=
    A.biUnion fun u ↦ (G.neighborFinset u ∩ A).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hP_card : P.card ≤ ∑ u ∈ A, (G.neighborFinset u ∩ A).card := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [Finset.card_map]
  let fib : Sym2 V → Finset (V × V) := fun e ↦ P.filter fun p ↦ s(p.1, p.2) = e
  have hfib_two : ∀ e ∈ betweenEdgeFinset G A A, 2 ≤ (fib e).card := by
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    rw [mem_edgeFinset, mem_edgeSet] at heG
    have hne : (u, v) ≠ (v, u) := fun h ↦ heG.ne (Prod.mk.inj h).1
    have huvP : (u, v) ∈ fib s(u, v) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩, rfl⟩
      exact Finset.mem_map.mpr ⟨v, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u v).mpr heG, hv⟩,
        rfl⟩
    have hvuP : (v, u) ∈ fib s(u, v) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩, Sym2.eq_swap⟩
      exact Finset.mem_map.mpr ⟨u,
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v u).mpr heG.symm, hu⟩, rfl⟩
    have hsub : ({(u, v), (v, u)} : Finset (V × V)) ⊆ fib s(u, v) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with hp1 | hp2
      · rw [hp1]; exact huvP
      · rw [Finset.mem_singleton.mp hp2]; exact hvuP
    rw [← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  have hdisj : (betweenEdgeFinset G A A : Set (Sym2 V)).PairwiseDisjoint fib := by
    intro e₁ _ e₂ _ hne
    change Disjoint (fib e₁) (fib e₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hbiU_sub : (betweenEdgeFinset G A A).biUnion fib ⊆ P := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
    exact (Finset.mem_filter.mp hp').1
  calc
    2 * (betweenEdgeFinset G A A).card
        = ∑ _e ∈ betweenEdgeFinset G A A, 2 := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ e ∈ betweenEdgeFinset G A A, (fib e).card := Finset.sum_le_sum hfib_two
    _ = ((betweenEdgeFinset G A A).biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ P.card := Finset.card_le_card hbiU_sub
    _ ≤ ∑ u ∈ A, (G.neighborFinset u ∩ A).card := hP_card

private lemma card_filter_secondNeigh_deg_pred_le_one {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k q : ℕ} (hh1 : 1 ≤ h) (hq4 : 4 ≤ q)
    (hsum : h + k = q + 1) (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin : ∀ v, h + 1 ≤ G.degree v) {x : V} (hdx : G.degree x = q + 1) :
    ((secondNeighFinset G x).filter fun y ↦ G.degree y = q).card ≤ 1 := by
  classical
  by_contra hgt1
  have hlt1 : 1 < ((secondNeighFinset G x).filter fun y ↦ G.degree y = q).card := by omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp hlt1
  have hy₁N2 : y₁ ∈ secondNeighFinset G x := (Finset.mem_filter.mp hy₁).1
  have hy₂N2 : y₂ ∈ secondNeighFinset G x := (Finset.mem_filter.mp hy₂).1
  have hdy₁ : G.degree y₁ = q := (Finset.mem_filter.mp hy₁).2
  have hdy₂ : G.degree y₂ = q := (Finset.mem_filter.mp hy₂).2
  have hsub₁ := neighborFinset_subset_of_mem_secondNeigh hh1 hfree hmin (by omega) hy₁N2
  have hsub₂ := neighborFinset_subset_of_mem_secondNeigh hh1 hfree hmin (by omega) hy₂N2
  have hunion_le : (G.neighborFinset y₁ ∪ G.neighborFinset y₂).card ≤ q + 1 := by
    have hc := Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
    rwa [card_neighborFinset_eq_degree, hdx] at hc
  have hinter_ge3 : 3 ≤ (G.neighborFinset y₁ ∩ G.neighborFinset y₂).card := by
    have hci := Finset.card_union_add_card_inter (G.neighborFinset y₁) (G.neighborFinset y₂)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdy₁, hdy₂] at hci
    omega
  have hy₁x : y₁ ≠ x := ((mem_secondNeighFinset_iff G).mp hy₁N2).1
  have hy₂x : y₂ ≠ x := ((mem_secondNeighFinset_iff G).mp hy₂N2).1
  refine false_of_three_common_adj hpl hy₁x.symm hy₂x.symm hy_ne hinter_ge3 fun b hb ↦ ?_
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb
  exact ⟨(mem_neighborFinset G x b).mp (hsub₁ hb₁),
    (mem_neighborFinset G y₁ b).mp hb₁, (mem_neighborFinset G y₂ b).mp hb₂⟩

end SharedHelpers

section Claims

/-- If `xy` is an `(h + k)`-`(h + k)` edge in a planar $W_{h,k}$-free graph `G` with `1 ≤ h`,
`δ(G) ≥ h + 1`, and `δ(G) ≥ 3`, then `S[xy] = N[x] ∪ N(y)` is closed under adjacency. -/
theorem closed_edgeNeighUnion_of_isPQEdge {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ} (hh : 1 ≤ h)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin : ∀ v, h + 1 ≤ G.degree v) (hmin3 : ∀ v, 3 ≤ G.degree v)
    {x y : V} (hxy : IsPQEdge G x y (h + k) (h + k)) :
    ∀ u ∈ edgeNeighUnion G x y, ∀ v, G.Adj u v → v ∈ edgeNeighUnion G x y := by
  have hxy_adj : G.Adj x y := ((isPQEdge_iff G).mp hxy).1
  have hdx : G.degree x = h + k := by
    rcases ((isPQEdge_iff G).mp hxy).2 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
  have hdy : G.degree y = h + k := by
    rcases ((isPQEdge_iff G).mp hxy).2 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> exact hy
  intro u hu v huv
  rw [edgeNeighUnion_eq_parts G hxy_adj] at hu
  rcases Finset.mem_union.mp hu with hxy_mem | hrest
  · rcases Finset.mem_insert.mp hxy_mem with hux | hy_eq
    · rw [hux] at huv
      exact (mem_edgeNeighUnion G).mpr (Or.inr (Or.inl huv))
    · rw [Finset.mem_singleton.mp hy_eq] at huv
      exact (mem_edgeNeighUnion G).mpr (Or.inr (Or.inr huv))
  · rcases Finset.mem_union.mp hrest with hcl | hr
    · rcases Finset.mem_union.mp hcl with hcomm | hl
      · by_contra hv_not
        have hv_mem := (mem_edgeNeighUnion G).not.mp hv_not
        push Not at hv_mem
        obtain ⟨hvx, hnxv, hnyv⟩ := hv_mem
        have hvy : v ≠ y := fun hEq ↦ hnxv (hEq ▸ hxy_adj)
        obtain ⟨hxu, hyu⟩ := (mem_commonNeigh G).mp hcomm
        have hv2x : v ∈ secondNeighFinset G x :=
          (mem_secondNeighFinset_iff G).mpr ⟨hvx, hnxv, u, hxu, huv⟩
        have hv2y : v ∈ secondNeighFinset G y :=
          (mem_secondNeighFinset_iff G).mpr ⟨hvy, hnyv, u, hyu, huv⟩
        have hsub_x := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdx.ge hv2x
        have hsub_y := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdy.ge hv2y
        have hB_card : 3 ≤ (G.neighborFinset v).card := by
          rw [card_neighborFinset_eq_degree]; exact hmin3 v
        exact false_of_three_common_adj hpl hxy_adj.ne hvx.symm hvy.symm hB_card fun b hb ↦
          ⟨(mem_neighborFinset G x b).mp (hsub_x hb),
           (mem_neighborFinset G y b).mp (hsub_y hb),
           (mem_neighborFinset G v b).mp hb⟩
      · obtain ⟨hxu, huy, hnyu⟩ := (mem_leftPrivateNeigh G).mp hl
        have hu2y : u ∈ secondNeighFinset G y :=
          (mem_secondNeighFinset_iff G).mpr ⟨huy, hnyu, x, hxy_adj.symm, hxu⟩
        have hsub_y := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdy.ge hu2y
        have hyv := (mem_neighborFinset G y v).mp (hsub_y ((mem_neighborFinset G u v).mpr huv))
        exact (mem_edgeNeighUnion G).mpr (Or.inr (Or.inr hyv))
    · obtain ⟨hyu, hux, hnxu⟩ := (mem_rightPrivateNeigh G).mp hr
      have hu2x : u ∈ secondNeighFinset G x :=
        (mem_secondNeighFinset_iff G).mpr ⟨hux, hnxu, y, hxy_adj, hyu⟩
      have hsub_x := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdx.ge hu2x
      have hxv := (mem_neighborFinset G x v).mp (hsub_x ((mem_neighborFinset G u v).mpr huv))
      exact (mem_edgeNeighUnion G).mpr (Or.inr (Or.inl hxv))

/-- If `xyz` is an `(h + k)`-`l`-`(h + k)` path with `xz ∉ E(G)` in a planar $W_{h,k}$-free
graph `G` with `1 ≤ h`, `δ(G) ≥ h + 1`, and `δ(G) ≥ 3`, then `N(x) = N(z)` and
`N[x] ∪ {z}` is closed under adjacency. -/
theorem neighborFinset_eq_and_closed_of_isPQLPath {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k l : ℕ} (hh : 1 ≤ h)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin : ∀ v, h + 1 ≤ G.degree v) (hmin3 : ∀ v, 3 ≤ G.degree v)
    {x y z : V} (hp : IsPQLPath G x y z (h + k) l (h + k)) (hxz : ¬ G.Adj x z) :
    G.neighborFinset x = G.neighborFinset z ∧
      ∀ u ∈ insert z (closedNeighFinset G x),
        ∀ v, G.Adj u v → v ∈ insert z (closedNeighFinset G x) := by
  obtain ⟨hxy, hyz, hne_xz, hdx, _, hdz⟩ := (isPQLPath_iff G).mp hp
  have hz2x : z ∈ secondNeighFinset G x :=
    (mem_secondNeighFinset_iff G).mpr ⟨hne_xz.symm, hxz, y, hxy, hyz⟩
  have hx2z : x ∈ secondNeighFinset G z :=
    (mem_secondNeighFinset_iff G).mpr ⟨hne_xz, fun hzx ↦ hxz hzx.symm, y, hyz.symm, hxy.symm⟩
  have hsub_zx := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdx.ge hz2x
  have hsub_xz := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdz.ge hx2z
  have hN_eq : G.neighborFinset x = G.neighborFinset z := Finset.Subset.antisymm hsub_xz hsub_zx
  refine ⟨hN_eq, fun u hu v huv ↦ ?_⟩
  rcases Finset.mem_insert.mp hu with huz | hux_cl
  · rw [huz] at huv
    have hvx : G.Adj x v := by
      have hvN : v ∈ G.neighborFinset z := (mem_neighborFinset G z v).mpr huv
      rw [← hN_eq] at hvN
      exact (mem_neighborFinset G x v).mp hvN
    exact Finset.mem_insert_of_mem ((mem_closedNeighFinset G).mpr (Or.inr hvx))
  · rcases (mem_closedNeighFinset G).mp hux_cl with hux | hxu
    · rw [hux] at huv
      exact Finset.mem_insert_of_mem ((mem_closedNeighFinset G).mpr (Or.inr huv))
    · by_contra hv_not
      have hv_not_z : v ≠ z := fun hEq ↦ hv_not (by rw [hEq]; exact Finset.mem_insert_self z _)
      have hv_not_cl : v ∉ closedNeighFinset G x :=
        fun hm ↦ hv_not (Finset.mem_insert_of_mem hm)
      rw [mem_closedNeighFinset] at hv_not_cl
      push Not at hv_not_cl
      obtain ⟨hvx, hnxv⟩ := hv_not_cl
      have hnzv : ¬ G.Adj z v := by
        intro hzv
        have hvN : v ∈ G.neighborFinset z := (mem_neighborFinset G z v).mpr hzv
        rw [← hN_eq] at hvN
        exact hnxv ((mem_neighborFinset G x v).mp hvN)
      have hzu : G.Adj z u := by
        have huN : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr hxu
        rw [hN_eq] at huN
        exact (mem_neighborFinset G z u).mp huN
      have hv2x : v ∈ secondNeighFinset G x :=
        (mem_secondNeighFinset_iff G).mpr ⟨hvx, hnxv, u, hxu, huv⟩
      have hv2z : v ∈ secondNeighFinset G z :=
        (mem_secondNeighFinset_iff G).mpr ⟨hv_not_z, hnzv, u, hzu, huv⟩
      have hsub_vx := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdx.ge hv2x
      have hsub_vz := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hdz.ge hv2z
      have hB_card : 3 ≤ (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree]; exact hmin3 v
      exact false_of_three_common_adj hpl hne_xz hvx.symm hv_not_z.symm hB_card fun b hb ↦
        ⟨(mem_neighborFinset G x b).mp (hsub_vx hb),
         (mem_neighborFinset G z b).mp (hsub_vz hb),
         (mem_neighborFinset G v b).mp hb⟩

end Claims

section SumEqFive

private lemma induce_edgeNeighUnion_le_twenty_of_common_empty {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    {x y : V} (hxy_adj : G.Adj x y) (hdx : G.degree x = 5) (hdy : G.degree y = 5)
    (hs0 : (commonNeigh G x y).card = 0) :
    (G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard ≤ 20 := by
  have hSxy_empty : commonNeigh G x y = ∅ := Finset.card_eq_zero.mp hs0
  have hcard_Sx : (leftPrivateNeigh G x y).card = 4 := by
    have hc := leftPrivateNeigh_card_eq G hxy_adj; omega
  have hcard_Sy : (rightPrivateNeigh G x y).card = 4 := by
    have hc := rightPrivateNeigh_card_eq G hxy_adj; omega
  have hSxSy_disj : Disjoint (leftPrivateNeigh G x y) (rightPrivateNeigh G x y) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact ((mem_rightPrivateNeigh G).mp hw2).2.2 ((mem_leftPrivateNeigh G).mp hw1).1
  have hSx_self : (betweenEdgeFinset G (leftPrivateNeigh G x y) (leftPrivateNeigh G x y)).card ≤
      2 := by
    have h2 := two_mul_card_betweenEdgeFinset_self_le G (leftPrivateNeigh G x y)
    have hsum_le : ∑ u ∈ leftPrivateNeigh G x y,
        (G.neighborFinset u ∩ leftPrivateNeigh G x y).card ≤
          ∑ _u ∈ leftPrivateNeigh G x y, 1 := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hbd := card_neighbor_inter_leftPrivateNeigh_le hfree hxy_adj (by omega) hu
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  have hSy_self : (betweenEdgeFinset G (rightPrivateNeigh G x y) (rightPrivateNeigh G x y)).card ≤
      2 := by
    have h2 := two_mul_card_betweenEdgeFinset_self_le G (rightPrivateNeigh G x y)
    have hsum_le : ∑ u ∈ rightPrivateNeigh G x y,
        (G.neighborFinset u ∩ rightPrivateNeigh G x y).card ≤
          ∑ _u ∈ rightPrivateNeigh G x y, 1 := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [rightPrivateNeigh_eq_leftPrivateNeigh] at hu ⊢
      have hbd := card_neighbor_inter_leftPrivateNeigh_le hfree hxy_adj.symm (by omega) hu
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum_le
    omega
  have hy_not_Sx : y ∉ leftPrivateNeigh G x y := fun hm ↦
    ((mem_leftPrivateNeigh G).mp hm).2.1 rfl
  have hx_not_Sy : x ∉ rightPrivateNeigh G x y := fun hm ↦
    ((mem_rightPrivateNeigh G).mp hm).2.1 rfl
  have hAB_disj : Disjoint (insert y (leftPrivateNeigh G x y))
      (insert x (rightPrivateNeigh G x y)) := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    rcases Finset.mem_insert.mp hwA with hwy | hwSx
    · rcases Finset.mem_insert.mp hwB with hwx | hwSy
      · exact hxy_adj.ne (hwx.symm.trans hwy)
      · rw [hwy] at hwSy
        exact G.loopless.irrefl y ((mem_rightPrivateNeigh G).mp hwSy).1
    · rcases Finset.mem_insert.mp hwB with hwx | hwSy
      · rw [hwx] at hwSx
        exact G.loopless.irrefl x ((mem_leftPrivateNeigh G).mp hwSx).1
      · exact Finset.disjoint_left.mp hSxSy_disj hwSx hwSy
  have hA_card : (insert y (leftPrivateNeigh G x y)).card = 5 := by
    rw [Finset.card_insert_of_notMem hy_not_Sx, hcard_Sx]
  have hB_card : (insert x (rightPrivateNeigh G x y)).card = 5 := by
    rw [Finset.card_insert_of_notMem hx_not_Sy, hcard_Sy]
  have hAB_edges : (betweenEdgeFinset G (insert y (leftPrivateNeigh G x y))
      (insert x (rightPrivateNeigh G x y))).card ≤ 16 := by
    have hb := card_betweenEdgeFinset_le_two_mul_sub_four hpl hAB_disj (by omega)
    omega
  have hS_union : edgeNeighUnion G x y =
      insert y (leftPrivateNeigh G x y) ∪ insert x (rightPrivateNeigh G x y) := by
    rw [edgeNeighUnion_eq_parts G hxy_adj, hSxy_empty, Finset.empty_union]
    ext w
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hS_sub : betweenEdgeFinset G (edgeNeighUnion G x y) (edgeNeighUnion G x y) ⊆
      betweenEdgeFinset G (leftPrivateNeigh G x y) (leftPrivateNeigh G x y) ∪
        betweenEdgeFinset G (rightPrivateNeigh G x y) (rightPrivateNeigh G x y) ∪
        betweenEdgeFinset G (insert y (leftPrivateNeigh G x y))
          (insert x (rightPrivateNeigh G x y)) := by
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    have hadj : G.Adj u v := (G.mem_edgeFinset).mp heG
    rw [hS_union] at hu hv
    rcases Finset.mem_union.mp hu with huA | huB <;>
      rcases Finset.mem_union.mp hv with hvA | hvB
    · rcases Finset.mem_insert.mp huA with huy | huSx
      · rcases Finset.mem_insert.mp hvA with hvy | hvSx
        · rw [huy, hvy] at hadj; exact False.elim (G.loopless.irrefl y hadj)
        · rw [huy] at hadj; exact False.elim (((mem_leftPrivateNeigh G).mp hvSx).2.2 hadj)
      · rcases Finset.mem_insert.mp hvA with hvy | hvSx
        · rw [hvy] at hadj; exact False.elim (((mem_leftPrivateNeigh G).mp huSx).2.2 hadj.symm)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((mem_betweenEdgeFinset G).mpr ⟨heG, u, huSx, v, hvSx, rfl⟩))
    · exact Finset.mem_union_right _
        ((mem_betweenEdgeFinset G).mpr ⟨heG, u, huA, v, hvB, rfl⟩)
    · exact Finset.mem_union_right _
        ((mem_betweenEdgeFinset G).mpr ⟨heG, v, hvA, u, huB, Sym2.eq_swap⟩)
    · rcases Finset.mem_insert.mp huB with hux | huSy
      · rcases Finset.mem_insert.mp hvB with hvx | hvSy
        · rw [hux, hvx] at hadj; exact False.elim (G.loopless.irrefl x hadj)
        · rw [hux] at hadj; exact False.elim (((mem_rightPrivateNeigh G).mp hvSy).2.2 hadj)
      · rcases Finset.mem_insert.mp hvB with hvx | hvSy
        · rw [hvx] at hadj; exact False.elim (((mem_rightPrivateNeigh G).mp huSy).2.2 hadj.symm)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_betweenEdgeFinset G).mpr ⟨heG, u, huSy, v, hvSy, rfl⟩))
  rw [ncard_induce_edgeSet_eq]
  have c1 := Finset.card_le_card hS_sub
  have c2 := Finset.card_union_le
    (betweenEdgeFinset G (leftPrivateNeigh G x y) (leftPrivateNeigh G x y) ∪
      betweenEdgeFinset G (rightPrivateNeigh G x y) (rightPrivateNeigh G x y))
    (betweenEdgeFinset G (insert y (leftPrivateNeigh G x y))
      (insert x (rightPrivateNeigh G x y)))
  have c3 := Finset.card_union_le
    (betweenEdgeFinset G (leftPrivateNeigh G x y) (leftPrivateNeigh G x y))
    (betweenEdgeFinset G (rightPrivateNeigh G x y) (rightPrivateNeigh G x y))
  omega

private lemma induce_edgeNeighUnion_le_of_common_one_or_two {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmax5 : ∀ v, G.degree v ≤ 5)
    {x y : V} (hxy_adj : G.Adj x y) (hdx : G.degree x = 5) (hdy : G.degree y = 5)
    (hmax_pq : ∀ x' y', IsPQEdge G x' y' 5 5 →
      (commonNeigh G x' y').card ≤ (commonNeigh G x y).card)
    (hs_lo : 1 ≤ (commonNeigh G x y).card) (hs_hi : (commonNeigh G x y).card ≤ 2) :
    (G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard ≤
      21 - 2 * (commonNeigh G x y).card := by
  have hh_eq1 : h = 1 := by
    by_contra hh_ne1
    have hSxy_ne : (commonNeigh G x y).Nonempty := Finset.card_pos.mp (by omega)
    have hge := commonNeigh_card_ge_of_adj hfree hxy_adj (by omega) hSxy_ne
    omega
  have hk_eq4 : k = 4 := by omega
  have hcard_Sx : (leftPrivateNeigh G x y).card + (commonNeigh G x y).card + 1 = 5 := by
    have hc := leftPrivateNeigh_card_eq G hxy_adj; omega
  have hcard_Sy : (rightPrivateNeigh G x y).card + (commonNeigh G x y).card + 1 = 5 := by
    have hc := rightPrivateNeigh_card_eq G hxy_adj; omega
  have hSxSy_disj : Disjoint (leftPrivateNeigh G x y) (rightPrivateNeigh G x y) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact ((mem_rightPrivateNeigh G).mp hw2).2.2 ((mem_leftPrivateNeigh G).mp hw1).1
  have hSx_empty : betweenEdgeFinset G (leftPrivateNeigh G x y) (leftPrivateNeigh G x y) = ∅ := by
    rw [← Finset.card_eq_zero]
    have hle := card_betweenEdgeFinset_le_sum_card_inter G
      (leftPrivateNeigh G x y) (leftPrivateNeigh G x y)
    have h0 : ∑ u ∈ leftPrivateNeigh G x y,
        (G.neighborFinset u ∩ leftPrivateNeigh G x y).card = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hbd := card_neighbor_inter_leftPrivateNeigh_le hfree hxy_adj (by omega) hu
      omega
    omega
  have hSy_empty :
      betweenEdgeFinset G (rightPrivateNeigh G x y) (rightPrivateNeigh G x y) = ∅ := by
    rw [← Finset.card_eq_zero]
    have hle := card_betweenEdgeFinset_le_sum_card_inter G
      (rightPrivateNeigh G x y) (rightPrivateNeigh G x y)
    have h0 : ∑ u ∈ rightPrivateNeigh G x y,
        (G.neighborFinset u ∩ rightPrivateNeigh G x y).card = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [rightPrivateNeigh_eq_leftPrivateNeigh] at hu ⊢
      have hbd := card_neighbor_inter_leftPrivateNeigh_le hfree hxy_adj.symm (by omega) hu
      omega
    omega
  have hSxSy_bd : (betweenEdgeFinset G (leftPrivateNeigh G x y) (rightPrivateNeigh G x y)).card ≤
      13 - 5 * (commonNeigh G x y).card := by
    rcases (by omega : (commonNeigh G x y).card = 1 ∨ (commonNeigh G x y).card = 2) with hs1 | hs2
    · have hb := card_betweenEdgeFinset_le_two_mul_sub_four hpl hSxSy_disj (by omega)
      omega
    · by_contra hgt
      have hSx2 : (leftPrivateNeigh G x y).card = 2 := by omega
      have hSy2 : (rightPrivateNeigh G x y).card = 2 := by omega
      have hadj_all : ∀ a ∈ leftPrivateNeigh G x y, ∀ b ∈ rightPrivateNeigh G x y, G.Adj a b := by
        intro a ha b hb
        by_contra hnab
        have hlt_b :
            (G.neighborFinset a ∩ rightPrivateNeigh G x y).card <
              (rightPrivateNeigh G x y).card := by
          refine Finset.card_lt_card ⟨Finset.inter_subset_right, fun hsub ↦ ?_⟩
          exact hnab ((mem_neighborFinset G a b).mp (Finset.mem_inter.mp (hsub hb)).1)
        have hle_all : ∀ u ∈ leftPrivateNeigh G x y,
            (G.neighborFinset u ∩ rightPrivateNeigh G x y).card ≤
              (rightPrivateNeigh G x y).card := fun _ _ ↦
          Finset.card_le_card Finset.inter_subset_right
        have hsum_lt := Finset.sum_lt_sum hle_all ⟨a, ha, hlt_b⟩
        rw [Finset.sum_const, smul_eq_mul, hSx2, hSy2] at hsum_lt
        have hle_sum := card_betweenEdgeFinset_le_sum_card_inter G
          (leftPrivateNeigh G x y) (rightPrivateNeigh G x y)
        omega
      obtain ⟨u₁, u₂, hu12, hu_eq⟩ := Finset.card_eq_two.mp hSx2
      have hu₁Sx : u₁ ∈ leftPrivateNeigh G x y := by
        rw [hu_eq]; exact Finset.mem_insert_self u₁ _
      have hu₂Sx : u₂ ∈ leftPrivateNeigh G x y := by
        rw [hu_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hyu₁ : y ≠ u₁ := (((mem_leftPrivateNeigh G).mp hu₁Sx).2.1).symm
      have hyu₂ : y ≠ u₂ := (((mem_leftPrivateNeigh G).mp hu₂Sx).2.1).symm
      have hx_not_Sy : x ∉ rightPrivateNeigh G x y := fun hm ↦
        ((mem_rightPrivateNeigh G).mp hm).2.1 rfl
      have hB3 : 3 ≤ (insert x (rightPrivateNeigh G x y)).card := by
        rw [Finset.card_insert_of_notMem hx_not_Sy, hSy2]
      refine false_of_three_common_adj hpl hyu₁ hyu₂ hu12 hB3 fun b hb ↦ ?_
      rcases Finset.mem_insert.mp hb with hbx | hbSy
      · rw [hbx]
        exact ⟨hxy_adj.symm, ((mem_leftPrivateNeigh G).mp hu₁Sx).1.symm,
          ((mem_leftPrivateNeigh G).mp hu₂Sx).1.symm⟩
      · exact ⟨((mem_rightPrivateNeigh G).mp hbSy).1,
          hadj_all u₁ hu₁Sx b hbSy, hadj_all u₂ hu₂Sx b hbSy⟩
  have hSxy_cross : (betweenEdgeFinset G (commonNeigh G x y)
      (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y)).card ≤
        2 * (commonNeigh G x y).card := by
    by_contra hgt
    have hlt_sum : ∑ _z ∈ commonNeigh G x y, 2 <
        ∑ z ∈ commonNeigh G x y,
          (G.neighborFinset z ∩ (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y)).card := by
      rw [Finset.sum_const, smul_eq_mul]
      have hle := card_betweenEdgeFinset_le_sum_card_inter G (commonNeigh G x y)
        (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y)
      omega
    obtain ⟨z, hzSxy, hz3⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    obtain ⟨hxz, hyz⟩ := (mem_commonNeigh G).mp hzSxy
    have hxy_not_u : Disjoint ({x, y} : Finset V)
        (G.neighborFinset z ∩ (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hwu := (Finset.mem_inter.mp hw2).2
      rcases Finset.mem_insert.mp hw1 with hwx | hwy
      · rw [hwx] at hwu
        rcases Finset.mem_union.mp hwu with hxSx | hxSy
        · exact G.loopless.irrefl x ((mem_leftPrivateNeigh G).mp hxSx).1
        · exact ((mem_rightPrivateNeigh G).mp hxSy).2.1 rfl
      · rw [Finset.mem_singleton.mp hwy] at hwu
        rcases Finset.mem_union.mp hwu with hySx | hySy
        · exact ((mem_leftPrivateNeigh G).mp hySx).2.1 rfl
        · exact G.loopless.irrefl y ((mem_rightPrivateNeigh G).mp hySy).1
    have hxy_sub_z : ({x, y} : Finset V) ∪
        (G.neighborFinset z ∩ (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y)) ⊆
          G.neighborFinset z := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · rcases Finset.mem_insert.mp hw1 with hwx | hwy
        · rw [hwx]; exact (mem_neighborFinset G z x).mpr hxz.symm
        · rw [Finset.mem_singleton.mp hwy]; exact (mem_neighborFinset G z y).mpr hyz.symm
      · exact (Finset.mem_inter.mp hw2).1
    have hdz5 : G.degree z = 5 := by
      have hle_z := Finset.card_le_card hxy_sub_z
      rw [Finset.card_union_of_disjoint hxy_not_u, Finset.card_pair hxy_adj.ne,
        card_neighborFinset_eq_degree] at hle_z
      have hmax_z := hmax5 z
      omega
    have hcard_z : 3 ≤ (G.neighborFinset z ∩ leftPrivateNeigh G x y).card +
        (G.neighborFinset z ∩ rightPrivateNeigh G x y).card := by
      have hle_u := Finset.card_union_le
        (G.neighborFinset z ∩ leftPrivateNeigh G x y)
        (G.neighborFinset z ∩ rightPrivateNeigh G x y)
      rw [← Finset.inter_union_distrib_left] at hle_u
      omega
    rcases (by omega : 2 ≤ (G.neighborFinset z ∩ leftPrivateNeigh G x y).card ∨
        2 ≤ (G.neighborFinset z ∩ rightPrivateNeigh G x y).card) with hzx2 | hzy2
    · have hxz_pq : IsPQEdge G x z 5 5 := (isPQEdge_iff G).mpr ⟨hxz, Or.inl ⟨hdx, hdz5⟩⟩
      have hsub_comm : insert y (G.neighborFinset z ∩ leftPrivateNeigh G x y) ⊆
          commonNeigh G x z := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwy | hw'
        · rw [hwy]; exact (mem_commonNeigh G).mpr ⟨hxy_adj, hyz.symm⟩
        · obtain ⟨hwz, hwSx⟩ := Finset.mem_inter.mp hw'
          exact (mem_commonNeigh G).mpr
            ⟨((mem_leftPrivateNeigh G).mp hwSx).1, (mem_neighborFinset G z w).mp hwz⟩
      have hy_not : y ∉ G.neighborFinset z ∩ leftPrivateNeigh G x y := fun hm ↦
        ((mem_leftPrivateNeigh G).mp (Finset.mem_inter.mp hm).2).2.1 rfl
      have hc := Finset.card_le_card hsub_comm
      rw [Finset.card_insert_of_notMem hy_not] at hc
      have hle_s := hmax_pq x z hxz_pq
      omega
    · have hzy_pq : IsPQEdge G z y 5 5 := (isPQEdge_iff G).mpr ⟨hyz.symm, Or.inl ⟨hdz5, hdy⟩⟩
      have hsub_comm : insert x (G.neighborFinset z ∩ rightPrivateNeigh G x y) ⊆
          commonNeigh G z y := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwx | hw'
        · rw [hwx]; exact (mem_commonNeigh G).mpr ⟨hxz.symm, hxy_adj.symm⟩
        · obtain ⟨hwz, hwSy⟩ := Finset.mem_inter.mp hw'
          exact (mem_commonNeigh G).mpr
            ⟨(mem_neighborFinset G z w).mp hwz, ((mem_rightPrivateNeigh G).mp hwSy).1⟩
      have hx_not : x ∉ G.neighborFinset z ∩ rightPrivateNeigh G x y := fun hm ↦
        ((mem_rightPrivateNeigh G).mp (Finset.mem_inter.mp hm).2).2.1 rfl
      have hc := Finset.card_le_card hsub_comm
      rw [Finset.card_insert_of_notMem hx_not] at hc
      have hle_s := hmax_pq z y hzy_pq
      omega
  have hSxy_self : (betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y)).card ≤
      (commonNeigh G x y).card - 1 := by
    rcases (by omega : (commonNeigh G x y).card = 1 ∨ (commonNeigh G x y).card = 2) with hs1 | hs2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hs1
      have hem : betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y) = ∅ := by
        rw [ha_eq, Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at heG
        exact G.loopless.irrefl a ((G.mem_edgeFinset).mp heG)
      rw [hem, Finset.card_empty, hs1]
    · obtain ⟨a, b, _, hab_eq⟩ := Finset.card_eq_two.mp hs2
      have hsub1 : betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y) ⊆ {s(a, b)} := by
        intro e he
        obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
        have hadj : G.Adj u v := (G.mem_edgeFinset).mp heG
        rw [hab_eq] at hu hv
        rcases Finset.mem_insert.mp hu with hua | hu' <;>
          rcases Finset.mem_insert.mp hv with hvb | hv'
        · rw [hua, hvb] at hadj; exact False.elim (G.loopless.irrefl a hadj)
        · rw [hua, Finset.mem_singleton.mp hv']; exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp hu', hvb]; exact Finset.mem_singleton.mpr Sym2.eq_swap
        · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hadj
          exact False.elim (G.loopless.irrefl b hadj)
      rw [hs2]
      exact (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le
  have hxy_edges : (betweenEdgeFinset G ({x, y} : Finset V) (edgeNeighUnion G x y)).card ≤ 9 := by
    let Ex : Finset (Sym2 V) := (G.neighborFinset x).map ⟨fun v ↦ s(x, v), fun a b hab ↦ by
      rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
    let Ey : Finset (Sym2 V) := (G.neighborFinset y).map ⟨fun v ↦ s(y, v), fun a b hab ↦ by
      rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
    have hyx_Ey : s(y, x) ∈ Ey := Finset.mem_map.mpr
      ⟨x, (mem_neighborFinset G y x).mpr hxy_adj.symm, rfl⟩
    have hxy_Ex : s(x, y) ∈ Ex := Finset.mem_map.mpr
      ⟨y, (mem_neighborFinset G x y).mpr hxy_adj, rfl⟩
    have hsub_xy : betweenEdgeFinset G ({x, y} : Finset V) (edgeNeighUnion G x y) ⊆
        Ex ∪ Ey.erase s(y, x) := by
      intro e he
      obtain ⟨heG, u, hu, v, _, rfl⟩ := (mem_betweenEdgeFinset G).mp he
      have hadj : G.Adj u v := (G.mem_edgeFinset).mp heG
      rcases Finset.mem_insert.mp hu with hux | huy
      · rw [hux] at hadj ⊢
        exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨v, (mem_neighborFinset G x v).mpr hadj, rfl⟩)
      · rw [Finset.mem_singleton.mp huy] at hadj ⊢
        by_cases heq : s(y, v) = s(y, x)
        · rw [heq, Sym2.eq_swap]; exact Finset.mem_union_left _ hxy_Ex
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq,
            Finset.mem_map.mpr ⟨v, (mem_neighborFinset G y v).mpr hadj, rfl⟩⟩)
    have hEx_card : Ex.card = 5 := by
      dsimp [Ex]; rw [Finset.card_map, card_neighborFinset_eq_degree, hdx]
    have hEy_card : (Ey.erase s(y, x)).card = 4 := by
      rw [Finset.card_erase_of_mem hyx_Ey]; dsimp [Ey]
      rw [Finset.card_map, card_neighborFinset_eq_degree, hdy]
    have hle := (Finset.card_le_card hsub_xy).trans (Finset.card_union_le Ex _)
    omega
  have hSS_sub : betweenEdgeFinset G (edgeNeighUnion G x y) (edgeNeighUnion G x y) ⊆
      betweenEdgeFinset G ({x, y} : Finset V) (edgeNeighUnion G x y) ∪
        betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y) ∪
        betweenEdgeFinset G (commonNeigh G x y)
          (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y) ∪
        betweenEdgeFinset G (leftPrivateNeigh G x y) (rightPrivateNeigh G x y) := by
    intro e he
    obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
    have hu' := hu; rw [edgeNeighUnion_eq_parts G hxy_adj] at hu'
    have hv' := hv; rw [edgeNeighUnion_eq_parts G hxy_adj] at hv'
    rcases Finset.mem_union.mp hu' with huxy | hurest
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((mem_betweenEdgeFinset G).mpr ⟨heG, u, huxy, v, hv, rfl⟩)))
    · rcases Finset.mem_union.mp hv' with hvxy | hvrest
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          ((mem_betweenEdgeFinset G).mpr ⟨heG, v, hvxy, u, hu, Sym2.eq_swap⟩)))
      · rcases Finset.mem_union.mp hurest with hu1 | huSy
        · rcases Finset.mem_union.mp hu1 with huSxy | huSx
          · rcases Finset.mem_union.mp hvrest with hv1 | hvSy
            · rcases Finset.mem_union.mp hv1 with hvSxy | hvSx
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  ((mem_betweenEdgeFinset G).mpr ⟨heG, u, huSxy, v, hvSxy, rfl⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  ((mem_betweenEdgeFinset G).mpr
                    ⟨heG, u, huSxy, v, Finset.mem_union_left _ hvSx, rfl⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                ((mem_betweenEdgeFinset G).mpr
                  ⟨heG, u, huSxy, v, Finset.mem_union_right _ hvSy, rfl⟩))
          · rcases Finset.mem_union.mp hvrest with hv1 | hvSy
            · rcases Finset.mem_union.mp hv1 with hvSxy | hvSx
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  ((mem_betweenEdgeFinset G).mpr
                    ⟨heG, v, hvSxy, u, Finset.mem_union_left _ huSx, Sym2.eq_swap⟩))
              · have hm : s(u, v) ∈
                    betweenEdgeFinset G (leftPrivateNeigh G x y) (leftPrivateNeigh G x y) :=
                  (mem_betweenEdgeFinset G).mpr ⟨heG, u, huSx, v, hvSx, rfl⟩
                rw [hSx_empty] at hm
                exact False.elim (Finset.notMem_empty _ hm)
            · exact Finset.mem_union_right _
                ((mem_betweenEdgeFinset G).mpr ⟨heG, u, huSx, v, hvSy, rfl⟩)
        · rcases Finset.mem_union.mp hvrest with hv1 | hvSy
          · rcases Finset.mem_union.mp hv1 with hvSxy | hvSx
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                ((mem_betweenEdgeFinset G).mpr
                  ⟨heG, v, hvSxy, u, Finset.mem_union_right _ huSy, Sym2.eq_swap⟩))
            · exact Finset.mem_union_right _
                ((mem_betweenEdgeFinset G).mpr ⟨heG, v, hvSx, u, huSy, Sym2.eq_swap⟩)
          · have hm : s(u, v) ∈
                betweenEdgeFinset G (rightPrivateNeigh G x y) (rightPrivateNeigh G x y) :=
              (mem_betweenEdgeFinset G).mpr ⟨heG, u, huSy, v, hvSy, rfl⟩
            rw [hSy_empty] at hm
            exact False.elim (Finset.notMem_empty _ hm)
  rw [ncard_induce_edgeSet_eq]
  have c1 := Finset.card_le_card hSS_sub
  have c2 := Finset.card_union_le
    (betweenEdgeFinset G ({x, y} : Finset V) (edgeNeighUnion G x y) ∪
      betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y) ∪
      betweenEdgeFinset G (commonNeigh G x y) (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y))
    (betweenEdgeFinset G (leftPrivateNeigh G x y) (rightPrivateNeigh G x y))
  have c3 := Finset.card_union_le
    (betweenEdgeFinset G ({x, y} : Finset V) (edgeNeighUnion G x y) ∪
      betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y))
    (betweenEdgeFinset G (commonNeigh G x y) (leftPrivateNeigh G x y ∪ rightPrivateNeigh G x y))
  have c4 := Finset.card_union_le
    (betweenEdgeFinset G ({x, y} : Finset V) (edgeNeighUnion G x y))
    (betweenEdgeFinset G (commonNeigh G x y) (commonNeigh G x y))
  omega

/-- If `1 ≤ h ≤ 2`, `h + k = 5`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)` and `Δ(G) ≤ 5`,
the edge bound `(15 / 7) |W|` holds on strictly smaller planar $W_{h,k}$-free graphs, and `G`
contains a `5`-`5` edge, then `e(G) ≤ (15 / 7) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_five_of_pqEdge {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax5 : ∀ v, G.degree v ≤ 5)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card W : ℝ))
    (hex : ∃ x y, IsPQEdge G x y 5 5) :
    (G.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  let pairs : Finset (V × V) := Finset.univ.filter fun p ↦ IsPQEdge G p.1 p.2 5 5
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨x₀, y₀, hxy₀⟩ := hex
    exact ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hmax_comm⟩ :=
    Finset.exists_max_image pairs (fun p ↦ (commonNeigh G p.1 p.2).card) hpairs_ne
  have hxy5 : IsPQEdge G x y 5 5 := (Finset.mem_filter.mp hxy_mem).2
  have hmax_pq : ∀ x' y', IsPQEdge G x' y' 5 5 →
      (commonNeigh G x' y').card ≤ (commonNeigh G x y).card := fun x' y' hpq ↦
    hmax_comm (x', y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)
  have hxy_adj : G.Adj x y := ((isPQEdge_iff G).mp hxy5).1
  have hdx : G.degree x = 5 := by
    rcases ((isPQEdge_iff G).mp hxy5).2 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
  have hdy : G.degree y = 5 := by
    rcases ((isPQEdge_iff G).mp hxy5).2 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> exact hy
  have hmin : ∀ v, h + 1 ≤ G.degree v := fun v ↦ by have := hmin3 v; omega
  have hxy_hk : IsPQEdge G x y (h + k) (h + k) := by rwa [hsum]
  have hS_closed := closed_edgeNeighUnion_of_isPQEdge hh1 hpl hfree hmin hmin3 hxy_hk
  have hS_ne : (edgeNeighUnion G x y).Nonempty := ⟨x, (mem_edgeNeighUnion G).mpr (Or.inl rfl)⟩
  have hcard_S : (edgeNeighUnion G x y).card + (commonNeigh G x y).card = 10 := by
    have hc := card_edgeNeighUnion_eq G hxy_adj; omega
  have hcard_Sx : (leftPrivateNeigh G x y).card + (commonNeigh G x y).card + 1 = 5 := by
    have hc := leftPrivateNeigh_card_eq G hxy_adj; omega
  by_cases hs3 : 3 ≤ (commonNeigh G x y).card
  · have hSbd : ((edgeNeighUnion G x y).card : ℝ) ≤ 6 / (3 - (15 / 7 : ℝ)) := by
      have hS7 : ((edgeNeighUnion G x y).card : ℝ) ≤ 7 := by
        exact_mod_cast (by omega : (edgeNeighUnion G x y).card ≤ 7)
      linarith
    exact ncard_edgeSet_le_of_closed_component hpl hS_closed (by omega) (by norm_num)
      (induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hS_ne) hSbd
  · by_cases hs0 : (commonNeigh G x y).card = 0
    · have hSS_le := induce_edgeNeighUnion_le_twenty_of_common_empty
        hh1 hh2 hsum hpl hfree hxy_adj hdx hdy hs0
      have hS_bd_r : ((G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard : ℝ) ≤
          (15 / 7 : ℝ) * ((edgeNeighUnion G x y).card : ℝ) := by
        have h20 : ((G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard : ℝ) ≤ 20 := by
          exact_mod_cast hSS_le
        have h10 : ((edgeNeighUnion G x y).card : ℝ) = 10 := by
          exact_mod_cast (by omega : (edgeNeighUnion G x y).card = 10)
        linarith
      exact ncard_edgeSet_le_of_closed_and_induce_le hpl hfree hIH hS_ne hS_closed hS_bd_r
    · have hSS_le := induce_edgeNeighUnion_le_of_common_one_or_two
        hh1 hh2 hsum hpl hfree hmax5 hxy_adj hdx hdy hmax_pq (by omega) (by omega)
      have hS_bd_r : ((G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard : ℝ) ≤
          (15 / 7 : ℝ) * ((edgeNeighUnion G x y).card : ℝ) := by
        rcases (by omega : (commonNeigh G x y).card = 1 ∨ (commonNeigh G x y).card = 2) with
          hs1 | hs2
        · have he : ((G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard : ℝ) ≤ 19 := by
            exact_mod_cast (by omega :
              (G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard ≤ 19)
          have hc : ((edgeNeighUnion G x y).card : ℝ) = 9 := by
            exact_mod_cast (by omega : (edgeNeighUnion G x y).card = 9)
          linarith
        · have he : ((G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard : ℝ) ≤ 17 := by
            exact_mod_cast (by omega :
              (G.induce (edgeNeighUnion G x y : Set V)).edgeSet.ncard ≤ 17)
          have hc : ((edgeNeighUnion G x y).card : ℝ) = 8 := by
            exact_mod_cast (by omega : (edgeNeighUnion G x y).card = 8)
          linarith
      exact ncard_edgeSet_le_of_closed_and_induce_le hpl hfree hIH hS_ne hS_closed hS_bd_r

/-- If `1 ≤ h ≤ 2`, `h + k = 5`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)` and `Δ(G) ≤ 5`,
the edge bound `(15 / 7) |W|` holds on strictly smaller planar $W_{h,k}$-free graphs, and `G`
contains a `5`-`l`-`5` path for some `3 ≤ l ≤ 4`, then `e(G) ≤ (15 / 7) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_five_of_pqlPath {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax5 : ∀ v, G.degree v ≤ 5)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card W : ℝ))
    (hex : ∃ x y z l, 3 ≤ l ∧ l ≤ 4 ∧ IsPQLPath G x y z 5 l 5) :
    (G.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, y, z, l, _, _, hp⟩ := hex
  obtain ⟨hxy, hyz, hxz_ne, hdx, hdy, hdz⟩ := (isPQLPath_iff G).mp hp
  by_cases hxz : G.Adj x z
  · exact ncard_edgeSet_le_of_sum_eq_five_of_pqEdge hh1 hh2 hsum hpl hfree hmin3 hmax5 hIH
      ⟨x, z, (isPQEdge_iff G).mpr ⟨hxz, Or.inl ⟨hdx, hdz⟩⟩⟩
  · have hmin : ∀ v, h + 1 ≤ G.degree v := fun v ↦ by have := hmin3 v; omega
    have hp_hk : IsPQLPath G x y z (h + k) l (h + k) :=
      (isPQLPath_iff G).mpr ⟨hxy, hyz, hxz_ne, by omega, hdy, by omega⟩
    have hcl := (neighborFinset_eq_and_closed_of_isPQLPath hh1 hpl hfree hmin hmin3 hp_hk hxz).2
    have hz_not : z ∉ closedNeighFinset G x := by
      rw [mem_closedNeighFinset]
      rintro (rfl | hadj)
      · exact hxz_ne rfl
      · exact hxz hadj
    have hC_card : (insert z (closedNeighFinset G x)).card = 7 := by
      rw [Finset.card_insert_of_notMem hz_not, card_closedNeighFinset, hdx]
    have hC_ne : (insert z (closedNeighFinset G x)).Nonempty := ⟨z, Finset.mem_insert_self z _⟩
    have hC_bd : ((insert z (closedNeighFinset G x)).card : ℝ) ≤ 6 / (3 - (15 / 7 : ℝ)) := by
      rw [hC_card]; norm_num
    exact ncard_edgeSet_le_of_closed_component hpl hcl (by omega) (by norm_num)
      (induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hC_ne) hC_bd

/-- If `1 ≤ h ≤ 2`, `h + k = 5`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)` and `Δ(G) ≤ 5`,
the edge bound `(15 / 7) |W|` holds on strictly smaller planar $W_{h,k}$-free graphs, and `G`
contains a `5`-`4` star, then `e(G) ≤ (15 / 7) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_five_of_pqStar {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax5 : ∀ v, G.degree v ≤ 5)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card W : ℝ))
    (hex : ∃ x, IsPQStar G x 5 4) :
    (G.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, hstar⟩ := hex
  obtain ⟨hdx, hneigh⟩ := (isPQStar_iff G).mp hstar
  have hstar_hk : IsPQStar G x (h + k) (h + k - 1) := by
    rw [isPQStar_iff]
    exact ⟨by omega, fun u hu ↦ by have := hneigh u hu; omega⟩
  have hN2_ne : (secondNeighFinset G x).Nonempty :=
    secondNeigh_nonempty_of_isPQStar (by omega) hpl hstar_hk
  by_cases hex5 : ∃ y ∈ secondNeighFinset G x, G.degree y = 5
  · obtain ⟨y, hyN2, hdy5⟩ := hex5
    obtain ⟨hyx, _, w, hxw, hwy⟩ := (mem_secondNeighFinset_iff G).mp hyN2
    have hdw4 : G.degree w = 4 := hneigh w ((mem_neighborFinset G x w).mpr hxw)
    exact ncard_edgeSet_le_of_sum_eq_five_of_pqlPath hh1 hh2 hsum hpl hfree hmin3 hmax5 hIH
      ⟨x, w, y, 4, by omega, by omega,
        (isPQLPath_iff G).mpr ⟨hxw, hwy, hyx.symm, hdx, hdw4, hdy5⟩⟩
  · push Not at hex5
    have hmin : ∀ v, h + 1 ≤ G.degree v := fun v ↦ by have := hmin3 v; omega
    have hC_closed := closed_closedNeigh_union_secondNeigh hh1 hfree hmin (x := x) (by omega)
    have hC_ne : (closedNeighFinset G x ∪ secondNeighFinset G x).Nonempty :=
      ⟨x, Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inl rfl))⟩
    have hY_le1 :=
      card_filter_secondNeigh_deg_pred_le_one hh1 (by omega) hsum hpl hfree hmin hdx
    have hN2_sum :
        ∑ y ∈ secondNeighFinset G x, G.degree y ≤ 3 * (secondNeighFinset G x).card + 1 := by
      have hpt : ∀ y ∈ secondNeighFinset G x,
          G.degree y ≤ 3 + if G.degree y = 4 then 1 else 0 := by
        intro y hy
        have h1 := hmax5 y
        have h2 := hex5 y hy
        split_ifs <;> omega
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter] at hs
      omega
    have hcl_sum : ∑ u ∈ closedNeighFinset G x, G.degree u = 25 := by
      rw [closedNeighFinset_def, Finset.sum_insert (by simp [mem_neighborFinset]), hdx,
        Finset.sum_congr rfl (fun u hu ↦ hneigh u hu), Finset.sum_const,
        card_neighborFinset_eq_degree, hdx, smul_eq_mul]
    have hdisj_CN := disjoint_closedNeighFinset_secondNeighFinset G x
    have hC_card : (closedNeighFinset G x ∪ secondNeighFinset G x).card =
        6 + (secondNeighFinset G x).card := by
      rw [Finset.card_union_of_disjoint hdisj_CN, card_closedNeighFinset, hdx]
    have h2e : 2 * (G.induce
        ((closedNeighFinset G x ∪ secondNeighFinset G x : Finset V) : Set V)).edgeSet.ncard ≤
          26 + 3 * (secondNeighFinset G x).card := by
      rw [two_mul_ncard_induce_eq_sum_degree_of_closed hC_closed,
        Finset.sum_union hdisj_CN, hcl_sum]
      omega
    have hC_bd_r :
        ((G.induce
          ((closedNeighFinset G x ∪ secondNeighFinset G x : Finset V) : Set V)).edgeSet.ncard : ℝ)
            ≤ (15 / 7 : ℝ) * ((closedNeighFinset G x ∪ secondNeighFinset G x).card : ℝ) := by
      have h2er : 2 *
          ((G.induce
            ((closedNeighFinset G x ∪ secondNeighFinset G x : Finset V) : Set V)).edgeSet.ncard :
              ℝ) ≤ 26 + 3 * ((secondNeighFinset G x).card : ℝ) := by exact_mod_cast h2e
      have hCr : ((closedNeighFinset G x ∪ secondNeighFinset G x).card : ℝ) =
          6 + ((secondNeighFinset G x).card : ℝ) := by exact_mod_cast hC_card
      have ht1 : (1 : ℝ) ≤ ((secondNeighFinset G x).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr hN2_ne)
      linarith
    exact ncard_edgeSet_le_of_closed_and_induce_le hpl hfree hIH hC_ne hC_closed hC_bd_r

/-- If `1 ≤ h ≤ 2`, `h + k = 5`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)` and `Δ(G) ≤ 5`,
and `(15 / 7) |W|` bounds smaller planar $W_{h,k}$-free graphs, then `e(G) ≤ (15 / 7) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_five {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax5 : ∀ v, G.degree v ≤ 5)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card W : ℝ)) :
    (G.edgeSet.ncard : ℝ) ≤ (15 / 7 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  by_cases hpq : ∃ x y, IsPQEdge G x y 5 5
  · exact ncard_edgeSet_le_of_sum_eq_five_of_pqEdge hh1 hh2 hsum hpl hfree hmin3 hmax5 hIH hpq
  · by_cases hpath : ∃ x y z l, 3 ≤ l ∧ l ≤ 4 ∧ IsPQLPath G x y z 5 l 5
    · exact ncard_edgeSet_le_of_sum_eq_five_of_pqlPath hh1 hh2 hsum hpl hfree hmin3 hmax5 hIH
        hpath
    · by_cases hstar : ∃ x, IsPQStar G x 5 4
      · exact ncard_edgeSet_le_of_sum_eq_five_of_pqStar hh1 hh2 hsum hpl hfree hmin3 hmax5 hIH
          hstar
      · have hex_v3 : ∀ x ∈ degreeLayer G 5, ∃ w ∈ degreeLayer G 3, G.Adj x w := by
          intro x hx5
          have hdx5 : G.degree x = 5 := (mem_degreeLayer G).mp hx5
          have hnot_star : ¬ IsPQStar G x 5 4 := fun hs ↦ hstar ⟨x, hs⟩
          rw [isPQStar_iff, not_and_or] at hnot_star
          rcases hnot_star with hne5 | hnot_all4
          · exact False.elim (hne5 hdx5)
          · push Not at hnot_all4
            obtain ⟨w, hwN, hdw_ne4⟩ := hnot_all4
            have hxw : G.Adj x w := (mem_neighborFinset G x w).mp hwN
            have hdw_ne5 : G.degree w ≠ 5 := fun hdw5 ↦
              hpq ⟨x, w, (isPQEdge_iff G).mpr ⟨hxw, Or.inl ⟨hdx5, hdw5⟩⟩⟩
            have h3 := hmin3 w
            have h5 := hmax5 w
            exact ⟨w, (mem_degreeLayer G).mpr (by omega), hxw⟩
        let f : V → V := fun x ↦
          if hx : ∃ w ∈ degreeLayer G 3, G.Adj x w then Classical.choose hx else x
        have hf_maps : ∀ x ∈ degreeLayer G 5, f x ∈ degreeLayer G 3 ∧ G.Adj x (f x) := by
          intro x hx5
          dsimp [f]
          split_ifs with hx
          · exact Classical.choose_spec hx
          · exact False.elim (hx (hex_v3 x hx5))
        have hf_inj : Set.InjOn f (degreeLayer G 5) := by
          intro x₁ hx₁ x₂ hx₂ hfeq
          by_contra hne
          have hx₁_coe : x₁ ∈ degreeLayer G 5 := hx₁
          have hx₂_coe : x₂ ∈ degreeLayer G 5 := hx₂
          obtain ⟨hw3, hadj₁⟩ := hf_maps x₁ hx₁_coe
          obtain ⟨_, hadj₂⟩ := hf_maps x₂ hx₂_coe
          rw [← hfeq] at hadj₂
          exact hpath ⟨x₁, f x₁, x₂, 3, le_rfl, by omega,
            (isPQLPath_iff G).mpr ⟨hadj₁, hadj₂.symm, hne,
              (mem_degreeLayer G).mp hx₁_coe, (mem_degreeLayer G).mp hw3,
              (mem_degreeLayer G).mp hx₂_coe⟩⟩
        have hn5_le_n3 : (degreeLayer G 5).card ≤ (degreeLayer G 3).card :=
          Finset.card_le_card_of_injOn f
            (fun x hx ↦ Finset.mem_coe.mpr (hf_maps x (Finset.mem_coe.mp hx)).1) hf_inj
        have hpt : ∀ v : V,
            G.degree v + (if G.degree v = 3 then 1 else 0) =
              4 + (if G.degree v = 5 then 1 else 0) := by
          intro v
          have h3 := hmin3 v
          have h5 := hmax5 v
          split_ifs <;> omega
        have hsum_eq : (∑ v : V, G.degree v) + (degreeLayer G 3).card =
            4 * Fintype.card V + (degreeLayer G 5).card := by
          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ hpt v)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, Nat.mul_comm _ 4, ← Finset.card_filter, ← Finset.card_filter,
            ← degreeLayer_def, ← degreeLayer_def] at hs
          exact hs
        have h2e : 2 * G.edgeSet.ncard ≤ 4 * Fintype.card V := by
          rw [ncard_edgeSet_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
          omega
        have h2er : 2 * (G.edgeSet.ncard : ℝ) ≤ 4 * (Fintype.card V : ℝ) := by exact_mod_cast h2e
        have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
        linarith

end SumEqFive

section SumEqSix

/-- If `1 ≤ h ≤ 2`, `h + k = 6`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)`, the edge bound
`(5 / 2) |W|` holds on strictly smaller planar $W_{h,k}$-free graphs, and `G` contains a `6`-`6`
edge, then `e(G) ≤ (5 / 2) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_six_of_pqEdge {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 6)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card W : ℝ))
    (hex : ∃ x y, IsPQEdge G x y 6 6) :
    (G.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, y, hxy6⟩ := hex
  have hxy_adj : G.Adj x y := ((isPQEdge_iff G).mp hxy6).1
  have hdx : G.degree x = 6 := by
    rcases ((isPQEdge_iff G).mp hxy6).2 with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
  have hdy : G.degree y = 6 := by
    rcases ((isPQEdge_iff G).mp hxy6).2 with ⟨_, hy⟩ | ⟨_, hy⟩ <;> exact hy
  have hmin : ∀ v, h + 1 ≤ G.degree v := fun v ↦ by have := hmin3 v; omega
  have hxy_hk : IsPQEdge G x y (h + k) (h + k) := by rwa [hsum]
  have hS_closed := closed_edgeNeighUnion_of_isPQEdge hh1 hpl hfree hmin hmin3 hxy_hk
  have hS_ne : (edgeNeighUnion G x y).Nonempty := ⟨x, (mem_edgeNeighUnion G).mpr (Or.inl rfl)⟩
  have hcl_sub : closedNeighFinset G x ⊆ edgeNeighUnion G x y := by
    rw [edgeNeighUnion_def]; exact Finset.subset_union_left
  have hS_ge7 : 7 ≤ (edgeNeighUnion G x y).card := by
    have hc := Finset.card_le_card hcl_sub
    rw [card_closedNeighFinset, hdx] at hc
    exact hc
  have hS_le12 : (edgeNeighUnion G x y).card ≤ 12 := by
    have hc := card_edgeNeighUnion_eq G hxy_adj; omega
  have hS_bd : ((edgeNeighUnion G x y).card : ℝ) ≤ 6 / (3 - (5 / 2 : ℝ)) := by
    have h12 : ((edgeNeighUnion G x y).card : ℝ) ≤ 12 := by exact_mod_cast hS_le12
    linarith
  exact ncard_edgeSet_le_of_closed_component hpl hS_closed (by omega) (by norm_num)
    (induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hS_ne) hS_bd

/-- If `1 ≤ h ≤ 2`, `h + k = 6`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)`, the edge bound
`(5 / 2) |W|` holds on strictly smaller planar $W_{h,k}$-free graphs, and `G` contains a
`6`-`l`-`6` path for some `3 ≤ l ≤ 5`, then `e(G) ≤ (5 / 2) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_six_of_pqlPath {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 6)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card W : ℝ))
    (hex : ∃ x y z l, 3 ≤ l ∧ l ≤ 5 ∧ IsPQLPath G x y z 6 l 6) :
    (G.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, y, z, l, _, _, hp⟩ := hex
  obtain ⟨hxy, hyz, hxz_ne, hdx, hdy, hdz⟩ := (isPQLPath_iff G).mp hp
  by_cases hxz : G.Adj x z
  · exact ncard_edgeSet_le_of_sum_eq_six_of_pqEdge hh1 hh2 hsum hpl hfree hmin3 hIH
      ⟨x, z, (isPQEdge_iff G).mpr ⟨hxz, Or.inl ⟨hdx, hdz⟩⟩⟩
  · have hmin : ∀ v, h + 1 ≤ G.degree v := fun v ↦ by have := hmin3 v; omega
    have hp_hk : IsPQLPath G x y z (h + k) l (h + k) :=
      (isPQLPath_iff G).mpr ⟨hxy, hyz, hxz_ne, by omega, hdy, by omega⟩
    have hcl := (neighborFinset_eq_and_closed_of_isPQLPath hh1 hpl hfree hmin hmin3 hp_hk hxz).2
    have hz_not : z ∉ closedNeighFinset G x := by
      rw [mem_closedNeighFinset]
      rintro (rfl | hadj)
      · exact hxz_ne rfl
      · exact hxz hadj
    have hC_card : (insert z (closedNeighFinset G x)).card = 8 := by
      rw [Finset.card_insert_of_notMem hz_not, card_closedNeighFinset, hdx]
    have hC_ne : (insert z (closedNeighFinset G x)).Nonempty := ⟨z, Finset.mem_insert_self z _⟩
    have hC_bd : ((insert z (closedNeighFinset G x)).card : ℝ) ≤ 6 / (3 - (5 / 2 : ℝ)) := by
      rw [hC_card]; norm_num
    exact ncard_edgeSet_le_of_closed_component hpl hcl (by omega) (by norm_num)
      (induce_compl_edgeSet_le_of_nonempty hpl hfree hIH hC_ne) hC_bd

/-- If `1 ≤ h ≤ 2`, `h + k = 6`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)` and `Δ(G) ≤ 6`,
the edge bound `(5 / 2) |W|` holds on strictly smaller planar $W_{h,k}$-free graphs, and `G`
contains a `6`-`5` star, then `e(G) ≤ (5 / 2) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_six_of_pqStar {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 6)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax6 : ∀ v, G.degree v ≤ 6)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card W : ℝ))
    (hex : ∃ x, IsPQStar G x 6 5) :
    (G.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨x, hstar⟩ := hex
  obtain ⟨hdx, hneigh⟩ := (isPQStar_iff G).mp hstar
  have hstar_hk : IsPQStar G x (h + k) (h + k - 1) := by
    rw [isPQStar_iff]
    exact ⟨by omega, fun u hu ↦ by have := hneigh u hu; omega⟩
  have hN2_ne : (secondNeighFinset G x).Nonempty :=
    secondNeigh_nonempty_of_isPQStar (by omega) hpl hstar_hk
  by_cases hex6 : ∃ z ∈ secondNeighFinset G x, G.degree z = 6
  · obtain ⟨z, hzN2, hdz6⟩ := hex6
    obtain ⟨hzx, _, w, hxw, hwz⟩ := (mem_secondNeighFinset_iff G).mp hzN2
    have hdw5 : G.degree w = 5 := hneigh w ((mem_neighborFinset G x w).mpr hxw)
    exact ncard_edgeSet_le_of_sum_eq_six_of_pqlPath hh1 hh2 hsum hpl hfree hmin3 hIH
      ⟨x, w, z, 5, by omega, by omega,
        (isPQLPath_iff G).mpr ⟨hxw, hwz, hzx.symm, hdx, hdw5, hdz6⟩⟩
  · push Not at hex6
    have hmin : ∀ v, h + 1 ≤ G.degree v := fun v ↦ by have := hmin3 v; omega
    have hC_closed := closed_closedNeigh_union_secondNeigh hh1 hfree hmin (x := x) (by omega)
    have hC_ne : (closedNeighFinset G x ∪ secondNeighFinset G x).Nonempty :=
      ⟨x, Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inl rfl))⟩
    have hZ_le1 :=
      card_filter_secondNeigh_deg_pred_le_one hh1 (by omega) hsum hpl hfree hmin hdx
    have hZ_s : ((secondNeighFinset G x).filter fun z ↦ G.degree z = 5).card = 1 →
        2 ≤ (secondNeighFinset G x).card := by
      intro hZ1
      by_contra hs_lt2
      have hs1 : (secondNeighFinset G x).card = 1 := by
        have hs_pos := Finset.card_pos.mpr hN2_ne; omega
      obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hZ1
      have hz₁Z : z₁ ∈ (secondNeighFinset G x).filter fun z ↦ G.degree z = 5 := by
        rw [hz₁_eq]; exact Finset.mem_singleton_self z₁
      have hz₁N2 : z₁ ∈ secondNeighFinset G x := (Finset.mem_filter.mp hz₁Z).1
      have hdz₁ : G.degree z₁ = 5 := (Finset.mem_filter.mp hz₁Z).2
      have hN2_eq : secondNeighFinset G x = {z₁} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz₁N2)
          (by rw [Finset.card_singleton]; omega)).symm
      have hsub_z₁ := neighborFinset_subset_of_mem_secondNeigh hh1 hfree hmin (by omega) hz₁N2
      have hsdiff_card : (G.neighborFinset x \ G.neighborFinset z₁).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub_z₁, card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree, hdx, hdz₁]
      obtain ⟨x₆, hx₆_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
      have hx₆_mem : x₆ ∈ G.neighborFinset x \ G.neighborFinset z₁ := by
        rw [hx₆_sdiff]; exact Finset.mem_singleton_self x₆
      obtain ⟨hx₆_Nx, hx₆_not_Nz₁⟩ := Finset.mem_sdiff.mp hx₆_mem
      have hxx₆ : G.Adj x x₆ := (mem_neighborFinset G x x₆).mp hx₆_Nx
      have hdx₆ : G.degree x₆ = 5 := hneigh x₆ hx₆_Nx
      have hB_card : 3 ≤ ((G.neighborFinset x₆).erase x).card := by
        have hx_in : x ∈ G.neighborFinset x₆ := (mem_neighborFinset G x₆ x).mpr hxx₆.symm
        rw [Finset.card_erase_of_mem hx_in, card_neighborFinset_eq_degree, hdx₆]
        omega
      have hz₁x : z₁ ≠ x := ((mem_secondNeighFinset_iff G).mp hz₁N2).1
      have hnz₁x : ¬ G.Adj x z₁ := ((mem_secondNeighFinset_iff G).mp hz₁N2).2.1
      have hx₆z₁ : x₆ ≠ z₁ := fun hEq ↦ hnz₁x (hEq ▸ hxx₆)
      refine false_of_three_common_adj hpl hxx₆.ne hz₁x.symm hx₆z₁ hB_card fun b hb ↦ ?_
      obtain ⟨hbx, hb_Nx₆⟩ := Finset.mem_erase.mp hb
      have hx₆b : G.Adj x₆ b := (mem_neighborFinset G x₆ b).mp hb_Nx₆
      have hbC := hC_closed x₆
        (Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inr hxx₆))) b hx₆b
      have hb_Nx : b ∈ G.neighborFinset x := by
        rcases Finset.mem_union.mp hbC with hb_cl | hb_N2
        · rcases (mem_closedNeighFinset G).mp hb_cl with hbx' | hxb
          · exact False.elim (hbx hbx')
          · exact (mem_neighborFinset G x b).mpr hxb
        · rw [hN2_eq, Finset.mem_singleton] at hb_N2
          rw [hb_N2] at hx₆b
          exact False.elim (hx₆_not_Nz₁ ((mem_neighborFinset G z₁ x₆).mpr hx₆b.symm))
      have hb_Nz₁ : b ∈ G.neighborFinset z₁ := by
        by_contra hb_not
        have hb_in : b ∈ G.neighborFinset x \ G.neighborFinset z₁ :=
          Finset.mem_sdiff.mpr ⟨hb_Nx, hb_not⟩
        rw [hx₆_sdiff, Finset.mem_singleton] at hb_in
        rw [hb_in] at hx₆b
        exact G.loopless.irrefl x₆ hx₆b
      exact ⟨(mem_neighborFinset G x b).mp hb_Nx, hx₆b, (mem_neighborFinset G z₁ b).mp hb_Nz₁⟩
    have hN2_sum : ∑ z ∈ secondNeighFinset G x, G.degree z ≤
        4 * (secondNeighFinset G x).card +
          ((secondNeighFinset G x).filter fun z ↦ G.degree z = 5).card := by
      have hpt : ∀ z ∈ secondNeighFinset G x,
          G.degree z ≤ 4 + if G.degree z = 5 then 1 else 0 := by
        intro z hz
        have h1 := hmax6 z
        have h2 := hex6 z hz
        split_ifs <;> omega
      have hs := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter] at hs
      omega
    have hcl_sum : ∑ u ∈ closedNeighFinset G x, G.degree u = 36 := by
      rw [closedNeighFinset_def, Finset.sum_insert (by simp [mem_neighborFinset]), hdx,
        Finset.sum_congr rfl (fun u hu ↦ hneigh u hu), Finset.sum_const,
        card_neighborFinset_eq_degree, hdx, smul_eq_mul]
    have hdisj_CN := disjoint_closedNeighFinset_secondNeighFinset G x
    have hC_card : (closedNeighFinset G x ∪ secondNeighFinset G x).card =
        7 + (secondNeighFinset G x).card := by
      rw [Finset.card_union_of_disjoint hdisj_CN, card_closedNeighFinset, hdx]
    have h2e : 2 * (G.induce
        ((closedNeighFinset G x ∪ secondNeighFinset G x : Finset V) : Set V)).edgeSet.ncard ≤
          5 * (closedNeighFinset G x ∪ secondNeighFinset G x).card := by
      rw [two_mul_ncard_induce_eq_sum_degree_of_closed hC_closed, hC_card,
        Finset.sum_union hdisj_CN, hcl_sum]
      have hs_pos : 1 ≤ (secondNeighFinset G x).card := Finset.card_pos.mpr hN2_ne
      rcases (by omega :
          ((secondNeighFinset G x).filter fun z ↦ G.degree z = 5).card = 0 ∨
          ((secondNeighFinset G x).filter fun z ↦ G.degree z = 5).card = 1) with hZ0 | hZ1
      · omega
      · have hs2 := hZ_s hZ1; omega
    have hC_bd_r :
        ((G.induce
          ((closedNeighFinset G x ∪ secondNeighFinset G x : Finset V) : Set V)).edgeSet.ncard : ℝ)
            ≤ (5 / 2 : ℝ) * ((closedNeighFinset G x ∪ secondNeighFinset G x).card : ℝ) := by
      have h2er : 2 *
          ((G.induce
            ((closedNeighFinset G x ∪ secondNeighFinset G x : Finset V) : Set V)).edgeSet.ncard :
              ℝ) ≤ 5 * ((closedNeighFinset G x ∪ secondNeighFinset G x).card : ℝ) := by
        exact_mod_cast h2e
      linarith
    exact ncard_edgeSet_le_of_closed_and_induce_le hpl hfree hIH hC_ne hC_closed hC_bd_r

/-- If `1 ≤ h ≤ 2`, `h + k = 6`, `G` is planar and $W_{h,k}$-free with `3 ≤ δ(G)` and `Δ(G) ≤ 6`,
and `(5 / 2) |W|` bounds smaller planar $W_{h,k}$-free graphs, then `e(G) ≤ (5 / 2) |V|`. -/
theorem ncard_edgeSet_le_of_sum_eq_six {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hsum : h + k = 6)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin3 : ∀ v, 3 ≤ G.degree v) (hmax6 : ∀ v, G.degree v ≤ 6)
    (hIH : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.IsTopologicallyPlanar →
      (quasiDoubleStar h k).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card W : ℝ)) :
    (G.edgeSet.ncard : ℝ) ≤ (5 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  classical
  by_cases hpq : ∃ x y, IsPQEdge G x y 6 6
  · exact ncard_edgeSet_le_of_sum_eq_six_of_pqEdge hh1 hh2 hsum hpl hfree hmin3 hIH hpq
  · by_cases hpath : ∃ x y z l, 3 ≤ l ∧ l ≤ 5 ∧ IsPQLPath G x y z 6 l 6
    · exact ncard_edgeSet_le_of_sum_eq_six_of_pqlPath hh1 hh2 hsum hpl hfree hmin3 hIH hpath
    · by_cases hstar : ∃ x, IsPQStar G x 6 5
      · exact ncard_edgeSet_le_of_sum_eq_six_of_pqStar hh1 hh2 hsum hpl hfree hmin3 hmax6 hIH
          hstar
      · let Vlow : Finset V := degreeLayer G 3 ∪ degreeLayer G 4
        have hex_low : ∀ x ∈ degreeLayer G 6, ∃ w ∈ Vlow, G.Adj x w := by
          intro x hx6
          have hdx6 : G.degree x = 6 := (mem_degreeLayer G).mp hx6
          have hnot_star : ¬ IsPQStar G x 6 5 := fun hs ↦ hstar ⟨x, hs⟩
          rw [isPQStar_iff, not_and_or] at hnot_star
          rcases hnot_star with hne6 | hnot_all5
          · exact False.elim (hne6 hdx6)
          · push Not at hnot_all5
            obtain ⟨w, hwN, hdw_ne5⟩ := hnot_all5
            have hxw : G.Adj x w := (mem_neighborFinset G x w).mp hwN
            have hdw_ne6 : G.degree w ≠ 6 := fun hdw6 ↦
              hpq ⟨x, w, (isPQEdge_iff G).mpr ⟨hxw, Or.inl ⟨hdx6, hdw6⟩⟩⟩
            have h3 := hmin3 w
            have h6 := hmax6 w
            have hw_low : w ∈ Vlow := by
              rcases (by omega : G.degree w = 3 ∨ G.degree w = 4) with hdw3 | hdw4
              · exact Finset.mem_union_left _ ((mem_degreeLayer G).mpr hdw3)
              · exact Finset.mem_union_right _ ((mem_degreeLayer G).mpr hdw4)
            exact ⟨w, hw_low, hxw⟩
        let f : V → V := fun x ↦
          if hx : ∃ w ∈ Vlow, G.Adj x w then Classical.choose hx else x
        have hf_maps : ∀ x ∈ degreeLayer G 6, f x ∈ Vlow ∧ G.Adj x (f x) := by
          intro x hx6
          dsimp [f]
          split_ifs with hx
          · exact Classical.choose_spec hx
          · exact False.elim (hx (hex_low x hx6))
        have hf_inj : Set.InjOn f (degreeLayer G 6) := by
          intro x₁ hx₁ x₂ hx₂ hfeq
          by_contra hne
          have hx₁_coe : x₁ ∈ degreeLayer G 6 := hx₁
          have hx₂_coe : x₂ ∈ degreeLayer G 6 := hx₂
          obtain ⟨hw_low, hadj₁⟩ := hf_maps x₁ hx₁_coe
          obtain ⟨_, hadj₂⟩ := hf_maps x₂ hx₂_coe
          rw [← hfeq] at hadj₂
          have hdw_bd : 3 ≤ G.degree (f x₁) ∧ G.degree (f x₁) ≤ 5 := by
            rcases Finset.mem_union.mp hw_low with hw3 | hw4
            · have hd := (mem_degreeLayer G).mp hw3; omega
            · have hd := (mem_degreeLayer G).mp hw4; omega
          exact hpath ⟨x₁, f x₁, x₂, G.degree (f x₁), hdw_bd.1, hdw_bd.2,
            (isPQLPath_iff G).mpr ⟨hadj₁, hadj₂.symm, hne,
              (mem_degreeLayer G).mp hx₁_coe, rfl, (mem_degreeLayer G).mp hx₂_coe⟩⟩
        have hn6_le_low : (degreeLayer G 6).card ≤ Vlow.card :=
          Finset.card_le_card_of_injOn f
            (fun x hx ↦ Finset.mem_coe.mpr (hf_maps x (Finset.mem_coe.mp hx)).1) hf_inj
        have hlow_card : Vlow.card = (degreeLayer G 3).card + (degreeLayer G 4).card := by
          dsimp [Vlow]
          refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv3 hv4 ↦ ?_)
          have hd3 := (mem_degreeLayer G).mp hv3
          have hd4 := (mem_degreeLayer G).mp hv4
          omega
        have hpt : ∀ v : V,
            G.degree v + 2 * (if G.degree v = 3 then 1 else 0) +
                (if G.degree v = 4 then 1 else 0) =
              5 + (if G.degree v = 6 then 1 else 0) := by
          intro v
          have h3 := hmin3 v
          have h6 := hmax6 v
          split_ifs <;> omega
        have hsum_eq :
            (∑ v : V, G.degree v) + 2 * (degreeLayer G 3).card + (degreeLayer G 4).card =
              5 * Fintype.card V + (degreeLayer G 6).card := by
          have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ hpt v)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.mul_comm _ 5, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
            ← degreeLayer_def, ← degreeLayer_def, ← degreeLayer_def] at hs
          exact hs
        have h2e : 2 * G.edgeSet.ncard ≤ 5 * Fintype.card V := by
          rw [ncard_edgeSet_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
          omega
        have h2er : 2 * (G.edgeSet.ncard : ℝ) ≤ 5 * (Fintype.card V : ℝ) := by exact_mod_cast h2e
        linarith

end SumEqSix

end Papers.arxiv_2507_11860
