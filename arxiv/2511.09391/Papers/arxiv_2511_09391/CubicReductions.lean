module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Elvin, Hajrudin Fejzić, and
   Youngsu Kim, "On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three",
   arXiv:2511.09391v1 (wegner2025.tex), https://arxiv.org/abs/2511.09391.
   Original paper copyright (c) 2025 Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_09391.Basic

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import TauCeti.Topology.ConnectedComponents

/-!
# Connectedness, Subcubic, and Triangle Reductions and Planar Cubic Short Cycles

Formalizes the reductions from general finite subcubic planar graphs to connected triangle-free
cubic planar graphs (`\label{red_to_cubic}`) and the Euler-formula derivation of a cycle of length
`4` or `5` from Section 1.1 of Elvin, Fejzić, and Kim (`arXiv:2511.09391v1`, `wegner2025.tex`).

## Main declarations

* `Papers.arxiv_2511_09391.colorable_graphPower_two_of_not_connected`: disconnected reduction to
  proper induced subgraphs.
* `Papers.arxiv_2511_09391.colorable_graphPower_two_of_ncard_neighborSet_le_one`,
  `Papers.arxiv_2511_09391.exists_planar_subcubic_colorable_of_ncard_neighborSet_eq_two`,
  `Papers.arxiv_2511_09391.exists_planar_subcubic_colorable_of_triangle`: vertex reductions for
  degree at most `1` (`G - v`), degree `2` (`(G - v) + uw`), and `3`-cycles (`(G - v) + aw`).
* `Papers.arxiv_2511_09391.ncard_edgeSet_mul_two_eq_three_mul_natCard_of_cubic`,
  `Papers.arxiv_2511_09391.exists_isCycle_length_le_five_of_cubic`,
  `Papers.arxiv_2511_09391.exists_min_isCycle_four_or_five_of_cubic_of_cliqueFree`: handshaking
  identity `2 |E| = 3 |V|` and Euler-formula existence of a shortest cycle of length `4` or `5` in
  every nonempty finite triangle-free planar cubic graph.

## Source correspondence

Corresponds to `wegner2025.tex` (`arXiv:2511.09391v1`, Section 1.1):
* `\label{red_to_cubic}` (lines 104–163): `colorable_graphPower_two_of_not_connected`,
  `colorable_graphPower_two_of_ncard_neighborSet_le_one`,
  `exists_planar_subcubic_colorable_of_ncard_neighborSet_eq_two`,
  `exists_planar_subcubic_colorable_of_triangle`.
* Lines 164–177 (Euler short cycles):
  `ncard_edgeSet_mul_two_eq_three_mul_natCard_of_cubic`,
  `exists_isCycle_length_le_five_of_cubic`,
  `exists_min_isCycle_four_or_five_of_cubic_of_cliqueFree`.
-/

public section

namespace Papers.arxiv_2511_09391

open Complex Function Set SimpleGraph Topology

/-! ### 1. Connectedness, Low-Degree, and Triangle Reductions -/

section Reductions

private lemma compl_reachable_nonempty_of_not_connected {W : Type*} {H : SimpleGraph W}
    (hnc : ¬ H.Connected) (v₀ : W) : ({w : W | H.Reachable v₀ w}ᶜ : Set W).Nonempty := by
  by_contra hsc
  rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hsc
  refine hnc (@SimpleGraph.Connected.mk _ H (fun a b ↦ ?_) ⟨v₀⟩)
  exact (show a ∈ {w | H.Reachable v₀ w} by rw [hsc]; trivial).symm.trans
    (show b ∈ {w | H.Reachable v₀ w} by rw [hsc]; trivial)

/-- If a finite graph `G` is not connected and the square of every proper induced subgraph is
`m`-colorable, then `G.graphPower 2` is `m`-colorable. -/
theorem colorable_graphPower_two_of_not_connected {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ} (hnc : ¬ G.Connected)
    (hproper : ∀ S : Set V, Nat.card S < Nat.card V → ((G.induce S).graphPower 2).Colorable m) :
    (G.graphPower 2).Colorable m := by
  classical
  by_cases hempty : IsEmpty V
  · exact @Colorable.of_isEmpty V (G.graphPower 2) hempty m
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hempty
    let S : Set V := {w : V | G.Reachable v₀ w}
    have hS_closed : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S ↔ b ∈ S) := fun _ _ hab ↦
      ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
    have hsum : Nat.card S + Nat.card (Sᶜ : Set V) = Nat.card V := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]; exact Set.ncard_add_ncard_compl S
    have hS_pos : 0 < Nat.card S := Nat.card_coe_set_eq _ ▸
      (Set.ncard_pos (Set.toFinite S)).mpr ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
    have hSc_pos : 0 < Nat.card (Sᶜ : Set V) := Nat.card_coe_set_eq _ ▸
      (Set.ncard_pos (Set.toFinite Sᶜ)).mpr (compl_reachable_nonempty_of_not_connected hnc v₀)
    obtain ⟨c₁⟩ := hproper S (by omega)
    obtain ⟨c₂⟩ := hproper Sᶜ (by omega)
    refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ S then c₁ ⟨x, hx⟩ else c₂ ⟨x, hx⟩) ?_⟩
    intro x y hadj
    rw [← distTwoAdj_iff_graphPower_two_adj, distTwoAdj_iff, adjSecondOrder_iff] at hadj
    by_cases hx : x ∈ S
    · have hy : y ∈ S := hadj.elim (fun h1 ↦ (hS_closed h1).mp hx)
        fun ⟨_, _, hxu, huy⟩ ↦ (hS_closed huy).mp ((hS_closed hxu).mp hx)
      simp only [hx, hy, ↓reduceDIte]
      refine c₁.valid (distTwoAdj_iff_graphPower_two_adj.mp ?_)
      rw [distTwoAdj_iff, adjSecondOrder_iff]
      exact hadj.elim Or.inl fun ⟨hne, u, hxu, huy⟩ ↦
        Or.inr ⟨Subtype.coe_ne_coe.mp hne, ⟨u, (hS_closed hxu).mp hx⟩, hxu, huy⟩
    · have hy : y ∉ S := hadj.elim (fun h1 hyS ↦ hx ((hS_closed h1).mpr hyS))
        fun ⟨_, _, hxu, huy⟩ hyS ↦ hx ((hS_closed hxu).mpr ((hS_closed huy).mpr hyS))
      simp only [hx, hy, ↓reduceDIte]
      refine c₂.valid (distTwoAdj_iff_graphPower_two_adj.mp ?_)
      rw [distTwoAdj_iff, adjSecondOrder_iff]
      exact hadj.elim Or.inl fun ⟨hne, u, hxu, huy⟩ ↦
        Or.inr ⟨Subtype.coe_ne_coe.mp hne, ⟨u, fun huS ↦ hx ((hS_closed hxu).mpr huS)⟩, hxu, huy⟩

private lemma colorable_graphPower_two_extend_compl_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} {v : V} {G' : SimpleGraph ({v}ᶜ : Set V)} {m : ℕ}
    (hpres : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, DistTwoAdj G x.1 y.1 → DistTwoAdj G' x y)
    (hcnt : ((G.graphPower 2).neighborSet v).ncard < m)
    (hcol : (G'.graphPower 2).Colorable m) :
    (G.graphPower 2).Colorable m := by
  classical
  obtain ⟨c'⟩ := hcol
  let D : Set ({v}ᶜ : Set V) := {x | DistTwoAdj G v x.1}
  have hD_le : D.ncard ≤ ((G.graphPower 2).neighborSet v).ncard := by
    rw [← Set.ncard_image_of_injective D Subtype.val_injective]
    exact Set.ncard_le_ncard (fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ distTwoAdj_iff_graphPower_two_adj.mp hx)
      (Set.toFinite _)
  have himg_lt : (c' '' D).ncard < (Set.univ : Set (Fin m)).ncard := by
    have h1 : (c' '' D).ncard ≤ D.ncard := Set.ncard_image_le (Set.toFinite D)
    have h2 : (Set.univ : Set (Fin m)).ncard = m := by simp
    omega
  obtain ⟨k, -, hk⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard himg_lt
  let c : V → Fin m := fun x ↦ if hx : x = v then k else c' ⟨x, hx⟩
  refine ⟨Coloring.mk c fun {x y} hadj ↦ ?_⟩
  rw [← distTwoAdj_iff_graphPower_two_adj] at hadj
  by_cases hxv : x = v
  · have hyv : y ≠ v := fun hy ↦ not_distTwoAdj_self G x ((hxv.trans hy.symm) ▸ hadj)
    simp only [c, hxv, hyv, ↓reduceDIte]
    exact fun heq ↦ hk ⟨⟨y, hyv⟩, by simpa [D, hxv] using hadj, heq.symm⟩
  · by_cases hyv : y = v
    · simp only [c, hxv, hyv, ↓reduceDIte]
      exact fun heq ↦ hk ⟨⟨x, hxv⟩, by simpa [D, hyv] using hadj.symm, heq⟩
    · simp only [c, hxv, hyv, ↓reduceDIte]
      exact c'.valid (distTwoAdj_iff_graphPower_two_adj.mp (hpres hadj))

/-- If `v` has at most `1` neighbor in a finite subcubic graph `G`, `4 ≤ m`, and
`(G.induce {v}ᶜ).graphPower 2` is `m`-colorable, then `G.graphPower 2` is `m`-colorable. -/
theorem colorable_graphPower_two_of_ncard_neighborSet_le_one {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) {v : V}
    (hv : (G.neighborSet v).ncard ≤ 1) {m : ℕ} (hm : 4 ≤ m)
    (hred : ((G.induce ({v}ᶜ : Set V)).graphPower 2).Colorable m) :
    (G.graphPower 2).Colorable m := by
  refine colorable_graphPower_two_extend_compl_singleton (fun x y hxy ↦ ?_) ?_ hred
  · rw [distTwoAdj_iff, adjSecondOrder_iff] at hxy ⊢
    rcases hxy with h1 | ⟨hne, z, hxz, hzy⟩
    · exact Or.inl h1
    · by_cases hzv : z = v
      · subst hzv
        have hpair : ({x.1, y.1} : Set V) ⊆ G.neighborSet z := fun t ht ↦
          ht.elim (fun h ↦ h ▸ hxz.symm) (fun h ↦ h ▸ hzy)
        have hcard2 := Set.ncard_pair hne
        have hle := Set.ncard_le_ncard hpair (Set.toFinite _); omega
      · exact Or.inr ⟨Subtype.coe_ne_coe.mp hne, ⟨z, hzv⟩, hxz, hzy⟩
  · have h3 := ncard_neighborSet_graphPower_two_le_three_mul hdeg v; omega

private lemma isTopologicallyPlanar_induce_compl_sup_edge {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {v : V} {a b : ({v}ᶜ : Set V)}
    (hva : G.Adj v a.1) (hvb : G.Adj v b.1) :
    (G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).IsTopologicallyPlanar := by
  classical
  let G' := G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have hfst : ∀ {x y : ({v}ᶜ : Set V)}, s(x, y) = s(a, b) → G.Adj x.1 v := fun hs ↦
    (Sym2.eq_iff.mp hs).elim (fun ⟨h, _⟩ ↦ h ▸ hva.symm) (fun ⟨h, _⟩ ↦ h ▸ hvb.symm)
  have hsnd : ∀ {x y : ({v}ᶜ : Set V)}, s(x, y) = s(a, b) → G.Adj v y.1 := fun hs ↦
    (Sym2.eq_iff.mp hs).elim (fun ⟨_, h⟩ ↦ h ▸ hvb) (fun ⟨_, h⟩ ↦ h ▸ hva)
  have heq_ab : ∀ {x y : ({v}ᶜ : Set V)}, G'.Adj x y → ¬ G.Adj x.1 y.1 → s(x, y) = s(a, b) := by
    intro x y hxy hGxy
    simp only [G', sup_adj, induce_adj, fromEdgeSet_adj, mem_singleton_iff] at hxy
    exact (hxy.resolve_left hGxy).1
  let P : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, G'.Adj x y → G.Walk x.1 y.1 := fun x y hxy ↦
    if hGxy : G.Adj x.1 y.1 then .cons hGxy .nil
    else .cons (hfst (heq_ab hxy hGxy)) (.cons (hsnd (heq_ab hxy hGxy)) .nil)
  refine (IsTopologicalMinorModel.of_unsymmetrized (H := G') Subtype.val_injective P
    ?_ ?_ ?_).isTopologicallyPlanar hG
  · intro x y hxy; dsimp only [P]; split_ifs with hGxy
    · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hGxy.ne])
    · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      exact ⟨⟨Walk.IsPath.nil, by simp [(hsnd (heq_ab hxy hGxy)).ne]⟩,
        by simp [(hfst (heq_ab hxy hGxy)).ne, Subtype.coe_ne_coe.mpr hxy.ne]⟩
  · intro x y hxy w hw; dsimp only [P] at hw; split_ifs at hw with hGxy
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false, Subtype.coe_inj] at hw; exact hw
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      exact hw.elim (fun h1 ↦ Or.inl (Subtype.ext h1))
        fun h2 ↦ h2.elim (fun hv ↦ (w.2 hv).elim) (fun h3 ↦ Or.inr (Subtype.ext h3))
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne z hz₁ hz₂
    have hsupp : ∀ {x y : ({v}ᶜ : Set V)} (h : G'.Adj x y), z ∈ (P h).support →
        z = x.1 ∨ z = y.1 ∨ (z = v ∧ s(x, y) = s(a, b)) := fun h hz ↦ by
      dsimp only [P] at hz; split_ifs at hz with hGxy
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        exact hz.elim Or.inl (Or.inr ∘ Or.inl)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        exact hz.elim Or.inl fun h2 ↦
          h2.elim (fun hv ↦ Or.inr (Or.inr ⟨hv, heq_ab h hGxy⟩)) (Or.inr ∘ Or.inl)
    rcases hsupp h₁ hz₁ with rfl | rfl | ⟨rfl, hs₁⟩
    · exact (hsupp h₂ hz₂).elim (fun h ↦ ⟨Or.inl rfl, Or.inl h⟩) fun h ↦
        h.elim (fun h ↦ ⟨Or.inl rfl, Or.inr h⟩) fun ⟨hv, _⟩ ↦ (x₁.2 hv).elim
    · exact (hsupp h₂ hz₂).elim (fun h ↦ ⟨Or.inr rfl, Or.inl h⟩) fun h ↦
        h.elim (fun h ↦ ⟨Or.inr rfl, Or.inr h⟩) fun ⟨hv, _⟩ ↦ (y₁.2 hv).elim
    · exact (hsupp h₂ hz₂).elim (fun hv ↦ (x₂.2 hv.symm).elim) fun h2 ↦
        h2.elim (fun hv ↦ (y₂.2 hv.symm).elim) fun ⟨_, hs₂⟩ ↦ (hne (hs₁.trans hs₂.symm)).elim

private lemma ncard_neighborSet_induce_compl_sup_edge_le_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 3) {v : V}
    {a b : ({v}ᶜ : Set V)} (hva : G.Adj v a.1) (hvb : G.Adj v b.1) (x : ({v}ᶜ : Set V)) :
    (((G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).neighborSet x)).ncard ≤ 3 := by
  let G' := G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  rw [← Set.ncard_image_of_injective (G'.neighborSet x) Subtype.val_injective]
  have hbound : ∀ {p q : ({v}ᶜ : Set V)}, G.Adj v p.1 → s(p, q) = s(a, b) →
      (Subtype.val '' G'.neighborSet p).ncard ≤ 3 := fun {p q} hvp hpq ↦ by
    have hsub : Subtype.val '' G'.neighborSet p ⊆ (G.neighborSet p.1 \ {v}) ∪ {q.1} := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [G', mem_neighborSet, sup_adj, induce_adj, fromEdgeSet_adj,
        mem_singleton_iff] at hy
      exact hy.elim (fun hyG ↦ Or.inl ⟨hyG, y.2⟩) fun ⟨hs, hne⟩ ↦
        (Sym2.eq_iff.mp (hs.trans hpq.symm)).elim
          (fun ⟨_, hyq⟩ ↦ Or.inr (congrArg Subtype.val hyq))
          (fun ⟨_, hyp⟩ ↦ (hne hyp.symm).elim)
    have hle1 := Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.finite_singleton q.1))
    have hle2 := Set.ncard_union_le (G.neighborSet p.1 \ {v}) {q.1}
    have hp2 := ncard_neighborSet_sdiff_singleton_le_two hdeg hvp.symm
    rw [Set.ncard_singleton] at hle2; omega
  by_cases hxa : x = a
  · exact hxa ▸ hbound hva rfl
  · by_cases hxb : x = b
    · exact hxb ▸ hbound hvb Sym2.eq_swap
    · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hdeg x.1)
      rintro _ ⟨y, hy, rfl⟩
      simp only [G', mem_neighborSet, sup_adj, induce_adj, fromEdgeSet_adj,
        mem_singleton_iff] at hy
      exact hy.elim id fun ⟨hs, _⟩ ↦
        (Sym2.eq_iff.mp hs).elim (fun h ↦ (hxa h.1).elim) (fun h ↦ (hxb h.1).elim)

/-- **Degree-two vertex reduction**: if `v` has exactly `2` neighbors `u, w` in a finite subcubic
topologically planar graph `G` and `7 ≤ m`, then `G' = (G - v) + uw` on `{v}ᶜ` is topologically
planar, subcubic, and any `m`-coloring of `G'.graphPower 2` lifts to `G.graphPower 2`. -/
theorem exists_planar_subcubic_colorable_of_ncard_neighborSet_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hdeg : ∀ u : V, (G.neighborSet u).ncard ≤ 3) {v : V}
    (hv : (G.neighborSet v).ncard = 2) {m : ℕ} (hm : 7 ≤ m) :
    ∃ G' : SimpleGraph ({v}ᶜ : Set V),
      G'.IsTopologicallyPlanar ∧
      (∀ u : ({v}ᶜ : Set V), (G'.neighborSet u).ncard ≤ 3) ∧
      ((G'.graphPower 2).Colorable m → (G.graphPower 2).Colorable m) := by
  obtain ⟨u, w, _, hv_eq⟩ := Set.ncard_eq_two.mp hv
  have hvu : G.Adj v u := by change u ∈ G.neighborSet v; rw [hv_eq]; exact mem_insert u {w}
  have hvw : G.Adj v w := by change w ∈ G.neighborSet v; rw [hv_eq]; exact mem_insert_of_mem u rfl
  let u' : ({v}ᶜ : Set V) := ⟨u, hvu.ne.symm⟩
  let w' : ({v}ᶜ : Set V) := ⟨w, hvw.ne.symm⟩
  let G' : SimpleGraph ({v}ᶜ : Set V) :=
    G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.fromEdgeSet {s(u', w')}
  refine ⟨G', isTopologicallyPlanar_induce_compl_sup_edge hG hvu hvw,
    ncard_neighborSet_induce_compl_sup_edge_le_three hdeg hvu hvw,
    colorable_graphPower_two_extend_compl_singleton ?_ ?_⟩
  · intro x y hxy
    rw [distTwoAdj_iff, adjSecondOrder_iff] at hxy ⊢
    have hle : G.induce ({v}ᶜ : Set V) ≤ G' := le_sup_left
    rcases hxy with h1 | ⟨hne, z, hxz, hzy⟩
    · exact Or.inl (hle h1)
    · by_cases hzv : z = v
      · subst hzv
        have hx_mem : x.1 ∈ ({u, w} : Set V) := hv_eq ▸ hxz.symm
        have hy_mem : y.1 ∈ ({u, w} : Set V) := hv_eq ▸ hzy
        simp only [mem_insert_iff, mem_singleton_iff] at hx_mem hy_mem
        refine Or.inl (Or.inr ⟨?_, Subtype.coe_ne_coe.mp hne⟩)
        rcases hx_mem with hx1 | hx1 <;> rcases hy_mem with hy1 | hy1
        · exact (hne (hx1.trans hy1.symm)).elim
        · rw [show x = u' from Subtype.ext hx1, show y = w' from Subtype.ext hy1]; rfl
        · rw [show x = w' from Subtype.ext hx1, show y = u' from Subtype.ext hy1]
          exact Sym2.eq_swap
        · exact (hne (hx1.trans hy1.symm)).elim
      · exact Or.inr ⟨Subtype.coe_ne_coe.mp hne, ⟨z, hzv⟩, hle hxz, hle hzy⟩
  · have h6 := ncard_neighborSet_graphPower_two_le_three_mul hdeg v; omega

private lemma ncard_neighborSet_sdiff_pair_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 3) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z) :
    (G.neighborSet x \ {y, z}).ncard ≤ 1 := by
  have hsub : ({y, z} : Set V) ⊆ G.neighborSet x := fun t ht ↦
    ht.elim (fun h ↦ h ▸ hxy) (fun h ↦ h ▸ hxz)
  have h1 := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  have h2 := Set.ncard_pair hyz
  have h3 := hdeg x; omega

/-- **Triangle vertex reduction**: if `v, u, w` form a triangle in a finite subcubic topologically
planar graph `G` and `8 ≤ m`, then there exists a topologically planar subcubic graph `G'` on
`{v}ᶜ` such that any `m`-coloring of `G'.graphPower 2` lifts to `G.graphPower 2`. -/
theorem exists_planar_subcubic_colorable_of_triangle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hdeg : ∀ x : V, (G.neighborSet x).ncard ≤ 3)
    {v u w : V} (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w) {m : ℕ} (hm : 8 ≤ m) :
    ∃ G' : SimpleGraph ({v}ᶜ : Set V),
      G'.IsTopologicallyPlanar ∧
      (∀ x : ({v}ᶜ : Set V), (G'.neighborSet x).ncard ≤ 3) ∧
      ((G'.graphPower 2).Colorable m → (G.graphPower 2).Colorable m) := by
  have hpair_sub : ({u, w} : Set V) ⊆ G.neighborSet v := fun x hx ↦
    hx.elim (fun h ↦ h ▸ hvu) (fun h ↦ h ▸ hvw)
  have hpair_card : ({u, w} : Set V).ncard = 2 := Set.ncard_pair huw.ne
  have hv_ge : 2 ≤ (G.neighborSet v).ncard :=
    hpair_card ▸ Set.ncard_le_ncard hpair_sub (Set.toFinite _)
  have hv_le := hdeg v
  by_cases hv2 : (G.neighborSet v).ncard = 2
  · exact exists_planar_subcubic_colorable_of_ncard_neighborSet_eq_two hG hdeg hv2 (by omega)
  · have hv3 : (G.neighborSet v).ncard = 3 := by omega
    have hsdiff_card : (G.neighborSet v \ {u, w}).ncard = 1 := by
      have h1 := Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite _); omega
    obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp hsdiff_card
    have ha_mem : a ∈ G.neighborSet v \ {u, w} := ha_eq ▸ mem_singleton a
    have hva : G.Adj v a := ha_mem.1; have haw_ne : a ≠ w := fun h ↦ ha_mem.2 (Or.inr h)
    have hv_eq : G.neighborSet v = {u, w, a} := by
      classical
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption⟩
      exact if hxu : x = u then Or.inl hxu else if hxw : x = w then Or.inr (Or.inl hxw)
        else Or.inr (Or.inr (mem_singleton_iff.mp
          (ha_eq ▸ (⟨hx, fun h ↦ h.elim hxu hxw⟩ : x ∈ G.neighborSet v \ {u, w}))))
    let u' : ({v}ᶜ : Set V) := ⟨u, hvu.ne.symm⟩; let w' : ({v}ᶜ : Set V) := ⟨w, hvw.ne.symm⟩
    let a' : ({v}ᶜ : Set V) := ⟨a, hva.ne.symm⟩
    let G' := G.induce ({v}ᶜ : Set V) ⊔ SimpleGraph.fromEdgeSet {s(a', w')}
    have hle : G.induce ({v}ᶜ : Set V) ≤ G' := le_sup_left; have hadj_uw' : G'.Adj u' w' := hle huw
    have hadj_aw' : G'.Adj a' w' := Or.inr ⟨rfl, fun h ↦ haw_ne (congrArg Subtype.val h)⟩
    refine ⟨G', isTopologicallyPlanar_induce_compl_sup_edge hG hva hvw,
      ncard_neighborSet_induce_compl_sup_edge_le_three hdeg hva hvw,
      colorable_graphPower_two_extend_compl_singleton (fun x y hxy ↦ ?_) ?_⟩
    · rw [distTwoAdj_iff, adjSecondOrder_iff] at hxy ⊢
      rcases hxy with h1 | ⟨hne, z, hxz, hzy⟩
      · exact Or.inl (hle h1)
      · by_cases hzv : z = v
        · rw [hzv] at hxz hzy
          have hxy_ne : x ≠ y := Subtype.coe_ne_coe.mp hne
          have hmem3 : ∀ {q : ({v}ᶜ : Set V)}, q.1 ∈ G.neighborSet v → q = u' ∨ q = w' ∨ q = a' :=
            fun hq ↦ by
              rw [hv_eq] at hq; rcases hq with h | h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (Or.inl (Subtype.ext h))
              · exact Or.inr (Or.inr (Subtype.ext h))
          rcases hmem3 hxz.symm with rfl | rfl | rfl <;> rcases hmem3 hzy with rfl | rfl | rfl <;>
            first | exact (hxy_ne rfl).elim | exact Or.inl hadj_uw' | exact Or.inl hadj_uw'.symm |
              exact Or.inl hadj_aw' | exact Or.inl hadj_aw'.symm |
              exact Or.inr ⟨hxy_ne, w', hadj_uw', hadj_aw'.symm⟩ |
              exact Or.inr ⟨hxy_ne, w', hadj_aw', hadj_uw'.symm⟩
        · exact Or.inr ⟨Subtype.coe_ne_coe.mp hne, ⟨z, hzv⟩, hle hxz, hle hzy⟩
    · classical
      have hu_le1 := ncard_neighborSet_sdiff_pair_le_one hdeg hvu.symm huw hvw.ne
      have hw_le1 := ncard_neighborSet_sdiff_pair_le_one hdeg hvw.symm huw.symm hvu.ne
      have ha_le2 := ncard_neighborSet_sdiff_singleton_le_two hdeg hva.symm
      have hsub : (G.graphPower 2).neighborSet v ⊆ G.neighborSet v ∪
          (G.neighborSet u \ {v, w}) ∪ (G.neighborSet w \ {v, u}) ∪ (G.neighborSet a \ {v}) := by
        intro y hy
        rw [mem_neighborSet, ← distTwoAdj_iff_graphPower_two_adj, distTwoAdj_iff,
          adjSecondOrder_iff] at hy
        rcases hy with h1 | ⟨hne, z, hvz, hzy⟩
        · exact Or.inl (Or.inl (Or.inl h1))
        · rcases (hv_eq ▸ hvz : z ∈ ({u, w, a} : Set V)) with rfl | rfl | rfl
          · exact if hyw : y = w then Or.inl (Or.inl (Or.inl (hyw ▸ hvw)))
              else Or.inl (Or.inl (Or.inr ⟨hzy, fun h ↦ h.elim (hne ∘ Eq.symm) hyw⟩))
          · exact if hyu : y = u then Or.inl (Or.inl (Or.inl (hyu ▸ hvu)))
              else Or.inl (Or.inr ⟨hzy, fun h ↦ h.elim (hne ∘ Eq.symm) hyu⟩)
          · exact Or.inr ⟨hzy, hne ∘ Eq.symm⟩
      have hle1 := Set.ncard_le_ncard hsub
        ((((Set.toFinite _).union (Set.toFinite _)).union (Set.toFinite _)).union (Set.toFinite _))
      have hle2 := Set.ncard_union_le
        (G.neighborSet v ∪ (G.neighborSet u \ {v, w}) ∪ (G.neighborSet w \ {v, u}))
        (G.neighborSet a \ {v})
      have hle3 := Set.ncard_union_le
        (G.neighborSet v ∪ (G.neighborSet u \ {v, w})) (G.neighborSet w \ {v, u})
      have hle4 := Set.ncard_union_le (G.neighborSet v) (G.neighborSet u \ {v, w}); omega

end Reductions

/-! ### 2. Euler's Formula Short-Cycle Existence in Cubic Planar Graphs -/

section CubicShortCycle

/-- **Handshaking identity for cubic graphs**: in any finite simple graph `G` in which every vertex
has degree `3`, `2 |E(G)| = 3 |V(G)|`. -/
theorem ncard_edgeSet_mul_two_eq_three_mul_natCard_of_cubic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcub : ∀ v : V, (G.neighborSet v).ncard = 3) :
    2 * G.edgeSet.ncard = 3 * Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg3 : ∀ v : V, G.degree v = 3 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]; exact hcub v
  have hed : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  simp only [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, hed] at hsum; omega

private lemma bridgeless_girth_six_edge_bound {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hconn : G.Connected) (hnot_acyc : ¬ G.IsAcyclic)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle → 6 ≤ c.length) :
    2 * G.edgeSet.ncard + 6 ≤ 3 * Nat.card V := by
  classical
  obtain ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hG
  let D := planarDrawingSet G ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hF_fin : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
  have hEuler : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) = G.edgeSet.ncard + 2 := by
    have h1 : Nat.card V + Nat.card (ConnectedComponents ↥Dᶜ) =
        G.edgeSet.ncard + 1 + Nat.card G.ConnectedComponent := hD.euler_formula
    have hc := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn; omega
  have hV_le_E : Nat.card V ≤ G.edgeSet.ncard := by
    have h1 := Nat.card_coe_set_eq G.edgeSet ▸ hconn.card_vert_le_card_edgeSet_add_one
    by_contra hlt
    exact hnot_acyc ((SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hconn, by rw [Nat.card_coe_set_eq]; omega⟩).isAcyclic)
  have hF_ge_two : 2 ≤ Nat.card (ConnectedComponents ↥Dᶜ) := by omega
  let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let Inc : ConnectedComponents ↥Dᶜ → G.edgeSet → Prop :=
    fun f e ↦ (edgeInterior γ e.1 ∩ frontier (faceSet D f)).Nonempty
  have hedge_deg : ∀ e : G.edgeSet, (Finset.univ.filter fun f ↦ Inc f e).card = 2 := by
    intro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    obtain ⟨f₁, f₂, hne, _, hinc⟩ := hD.cycle_edge_faces he (hbr s(u, v) he)
    rw [show (Finset.univ.filter fun f ↦ Inc f ⟨s(u, v), he⟩) = {f₁, f₂} by
      ext f; simpa [Inc] using hinc f, Finset.card_pair hne]
  have hface_six : ∀ f : ConnectedComponents ↥Dᶜ,
      6 ≤ (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card := by
    intro f
    let Ef : Set (Sym2 V) := {e | ∃ he : e ∈ G.edgeSet, Inc f ⟨e, he⟩}
    let H : SimpleGraph V := G.deleteEdges (G.edgeSet \ Ef)
    have hH_le : H ≤ G := deleteEdges_le _
    have hH_edges : H.edgeSet = Ef :=
      (edgeSet_deleteEdges _).trans (sdiff_sdiff_eq_self fun _ ⟨he, _⟩ ↦ he)
    let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (hH_le h')
    have hDH : H.IsPlanarDrawing ν γH := hD.mono hH_le
    have hfr_sub : frontier (faceSet D f) ⊆ planarDrawingSet H ν γH := fun z hz ↦ by
      rcases mem_planarDrawingSet_iff.mp (frontier_faceSet_subset hD_closed f hz) with
        hv | ⟨a, b, hab, t, rfl⟩
      · exact mem_planarDrawingSet_iff.mpr (Or.inl hv)
      · by_cases hza : γ hab t = ν a
        · exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨a, hza.symm⟩)
        · by_cases hzb : γ hab t = ν b
          · exact mem_planarDrawingSet_iff.mpr (Or.inl ⟨b, hzb.symm⟩)
          · have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h0 ↦
              hza ((congrArg (γ hab) (Subtype.ext h0.symm : t = 0)).trans (γ hab).source)
            have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h1 ↦
              hzb ((congrArg (γ hab) (Subtype.ext h1 : t = 1)).trans (γ hab).target)
            have hH_adj : H.Adj a b := H.mem_edgeSet.mp (hH_edges.symm ▸
              (⟨hab, γ hab t, (hD.edgeInterior_mk hab).symm ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩, hz⟩ :
                s(a, b) ∈ Ef))
            exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hH_adj, ⟨t, rfl⟩⟩)
    have hH_not_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
      have hH_euler := hDH.euler_formula
      have hH_forest := hacyc.ncard_edgeSet_add_card_connectedComponent
      have hFH_sub : Subsingleton (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) :=
        (Nat.card_eq_one_iff_unique.mp (by omega :
          Nat.card (ConnectedComponents ↥(planarDrawingSet H ν γH)ᶜ) = 1)).1
      have hnt : Nontrivial (ConnectedComponents ↥Dᶜ) := by
        rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; omega
      obtain ⟨f', hf'⟩ := exists_ne f
      obtain ⟨x, hx⟩ := nonempty_faceSet f; obtain ⟨y, hy⟩ := nonempty_faceSet f'
      have hxH : x ∈ (planarDrawingSet H ν γH)ᶜ :=
        compl_subset_compl.mpr (planarDrawingSet_mono hH_le) (faceSet_subset_compl f hx)
      have hyH : y ∈ (planarDrawingSet H ν γH)ᶜ :=
        compl_subset_compl.mpr (planarDrawingSet_mono hH_le) (faceSet_subset_compl f' hy)
      have hcomp_eq := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxH hyH).mp
        (Subsingleton.elim _ _)
      have hy_in_f : y ∈ faceSet D f :=
        isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (isOpen_faceSet hD_closed f) ⟨x, mem_connectedComponentIn hxH, hx⟩
          (fun z ⟨hzcl, hzcomp⟩ ↦ (closure_eq_self_union_frontier (faceSet D f) ▸ hzcl).elim id
            fun hzfr ↦ (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim)
          (hcomp_eq ▸ mem_connectedComponentIn hyH)
      obtain ⟨_, _, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
      obtain ⟨_, _, rfl, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn f'
      rw [hfeq] at hy_in_f; rw [hf'eq] at hy
      exact hf' (faceSet_injective (by
        rw [hfeq, hf'eq]
        exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy_in_f).symm))
    obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH_not_acyc
    have h6 : 6 ≤ c.length := by simpa using hcyc v (c.mapLe hH_le) (hc.mapLe hH_le)
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    have hsub_fin : c.edges.toFinset ⊆
        (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).image Subtype.val := fun e he ↦
      let ⟨heG, hinc⟩ : e ∈ Ef := hH_edges ▸ c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      Finset.mem_image.mpr ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, rfl⟩
    exact h6.trans (hcard_c ▸ (Finset.card_le_card hsub_fin).trans Finset.card_image_le)
  have hdouble :
      ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
        2 * G.edgeSet.ncard := by
    rw [show ∑ f : ConnectedComponents ↥Dᶜ, (Finset.univ.filter fun e : G.edgeSet ↦ Inc f e).card =
      ∑ e : G.edgeSet, (Finset.univ.filter fun f : ConnectedComponents ↥Dᶜ ↦ Inc f e).card by
      simp only [Finset.card_filter]; exact Finset.sum_comm]
    simp only [hedge_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum := Finset.sum_le_sum fun f (_ : f ∈ (Finset.univ : Finset (ConnectedComponents ↥Dᶜ))) ↦
    hface_six f
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    hdouble] at hsum; omega

/-- Every nonempty finite topologically planar cubic graph contains a cycle of length at most
`5`. -/
theorem exists_isCycle_length_le_five_of_cubic {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (hcub : ∀ v : V, (G.neighborSet v).ncard = 3) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length ≤ 5 := by
  classical
  by_contra hno; push Not at hno
  have hcyc6 : ∀ (u : V) (c : G.Walk u u), c.IsCycle → 6 ≤ c.length := fun u c hc ↦ by
    have := hno u c hc; omega
  let Cut : Set V → Prop := fun S ↦ S.Nonempty ∧
    ∀ ⦃x₁ y₁ x₂ y₂ : V⦄, x₁ ∈ S → y₁ ∉ S → x₂ ∈ S → y₂ ∉ S →
      G.Adj x₁ y₁ → G.Adj x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂
  have hex_cut : ∃ k : ℕ, ∃ S : Set V, Cut S ∧ Nat.card S = k :=
    ⟨Nat.card (Set.univ : Set V), Set.univ,
      ⟨Set.univ_nonempty, fun _ _ _ _ _ hy₁ ↦ (hy₁ trivial).elim⟩, rfl⟩
  obtain ⟨S, ⟨hSne, hScut⟩, hScard⟩ := Nat.find_spec hex_cut
  have hSmin : ∀ T : Set V, Cut T → Nat.card S ≤ Nat.card T := fun T hT ↦
    hScard ▸ Nat.find_min' hex_cut ⟨T, hT, rfl⟩
  let H : SimpleGraph S := G.induce S
  let _ : Nonempty S := hSne.to_subtype; let _ : Fintype S := Fintype.ofFinite S
  have hS_pos : 0 < Nat.card S := Nat.card_pos
  have h3S : 3 * Nat.card S ≤ 2 * H.edgeSet.ncard + 1 := by
    have hdeg_eq : ∀ x : S, H.degree x = (G.neighborSet x.1 ∩ S).ncard := fun x ↦ by
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext z; simp only [mem_image, mem_neighborSet, mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨w, hwS, hxz, hwz⟩ ↦ ⟨hwz ▸ hxz, hwz ▸ hwS⟩, fun ⟨hxz, hzS⟩ ↦ ⟨z, hzS, hxz, rfl⟩⟩
    have hsum_deg := H.sum_degrees_eq_twice_card_edges
    have hed : H.edgeFinset.card = H.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
    by_cases hbd : ∃ (x₀ : S) (y₀ : V), y₀ ∉ S ∧ G.Adj x₀.1 y₀
    · obtain ⟨x₀, y₀, hy₀, hx₀y₀⟩ := hbd
      have hx₀_deg : H.degree x₀ = 2 := by
        rw [hdeg_eq x₀]
        have hdiff : G.neighborSet x₀.1 \ (G.neighborSet x₀.1 ∩ S) = {y₀} := by
          ext z; simp only [mem_sdiff, mem_neighborSet, mem_inter_iff, not_and, mem_singleton_iff]
          exact ⟨fun ⟨hxz, hz⟩ ↦ (hScut x₀.2 hy₀ x₀.2 (hz hxz) hx₀y₀ hxz).2.symm,
            fun hzy ↦ hzy ▸ ⟨hx₀y₀, fun _ ↦ hy₀⟩⟩
        have h1 := Set.ncard_sdiff_add_ncard_of_subset (s := G.neighborSet x₀.1 ∩ S)
          (t := G.neighborSet x₀.1) inter_subset_left (Set.toFinite _)
        rw [hdiff, Set.ncard_singleton, hcub x₀.1] at h1; omega
      have hother_deg : ∀ x ∈ Finset.univ.erase x₀, H.degree x = 3 := fun x hx ↦ by
        rw [hdeg_eq x, inter_eq_self_of_subset_left (fun z hxz ↦ by_contra fun hzS ↦
          (Finset.mem_erase.mp hx).1 (Subtype.ext (hScut x.2 hzS x₀.2 hy₀ hxz hx₀y₀).1)), hcub x.1]
      have herase := Finset.add_sum_erase Finset.univ (fun x : S ↦ H.degree x) (Finset.mem_univ x₀)
      rw [Finset.sum_congr rfl hother_deg, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ x₀), Finset.card_univ, smul_eq_mul, hx₀_deg,
        ← Nat.card_eq_fintype_card] at herase
      rw [hed] at hsum_deg; omega
    · push Not at hbd
      have hall3 : ∀ x : S, H.degree x = 3 := fun x ↦ by
        rw [hdeg_eq x, inter_eq_self_of_subset_left
          (fun z hxz ↦ by_contra fun hzS ↦ hbd x z hzS hxz), hcub x.1]
      simp only [hall3, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, hed] at hsum_deg; omega
  have hno_subcut : ∀ (C : Set S), C.Nonempty → Cᶜ.Nonempty →
      (∀ ⦃a₁ b₁ a₂ b₂ : S⦄, a₁ ∈ C → b₁ ∉ C → a₂ ∈ C → b₂ ∉ C →
        H.Adj a₁ b₁ → H.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) → False := by
    intro C hCne hCcne hCcut
    have hchoose : ∃ D : Set S, D.Nonempty ∧ Dᶜ.Nonempty ∧ (∀ z ∈ D, ∀ y ∉ S, ¬ G.Adj z.1 y) ∧
        ∀ ⦃a₁ b₁ a₂ b₂ : S⦄, a₁ ∈ D → b₁ ∉ D → a₂ ∈ D → b₂ ∉ D →
          H.Adj a₁ b₁ → H.Adj a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
      by_cases hbd : ∃ (x₀ : S) (y₀ : V), y₀ ∉ S ∧ G.Adj x₀.1 y₀
      · obtain ⟨x₀, y₀, hy₀, hx₀y₀⟩ := hbd
        by_cases hx₀C : x₀ ∈ C
        · refine ⟨Cᶜ, hCcne, by simpa using hCne, fun z hzC y hyS hzy ↦
            hzC ((Subtype.ext (hScut z.2 hyS x₀.2 hy₀ hzy hx₀y₀).1) ▸ hx₀C),
            fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h₁ h₂ ↦
              And.symm (hCcut (not_not.mp hb₁) ha₁ (not_not.mp hb₂) ha₂ h₁.symm h₂.symm)⟩
        · exact ⟨C, hCne, hCcne, fun z hzC y hyS hzy ↦
            hx₀C ((Subtype.ext (hScut x₀.2 hy₀ z.2 hyS hx₀y₀ hzy).1) ▸ hzC), hCcut⟩
      · push Not at hbd; exact ⟨C, hCne, hCcne, fun z _ y hyS hzy ↦ hbd z y hyS hzy, hCcut⟩
    obtain ⟨D, hDne, ⟨w₀, hw₀D⟩, hD_no_ext, hDcut⟩ := hchoose
    have hT_ssub : Subtype.val '' D ⊂ S := ⟨by rintro _ ⟨z, _, rfl⟩; exact z.2,
      fun hST ↦ let ⟨z, hzD, hzw⟩ := hST w₀.2; hw₀D (Subtype.val_injective hzw ▸ hzD)⟩
    have hT_lt : Nat.card (Subtype.val '' D : Set V) < Nat.card S := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard hT_ssub (Set.toFinite S)
    refine hT_lt.not_ge (hSmin (Subtype.val '' D) ⟨hDne.image Subtype.val, ?_⟩)
    rintro _ q₁ _ q₂ ⟨z₁, hz₁D, rfl⟩ hq₁T ⟨z₂, hz₂D, rfl⟩ hq₂T h₁ h₂
    have hq₁S : q₁ ∈ S := by_contra fun hq₁S ↦ hD_no_ext z₁ hz₁D q₁ hq₁S h₁
    have hq₂S : q₂ ∈ S := by_contra fun hq₂S ↦ hD_no_ext z₂ hz₂D q₂ hq₂S h₂
    obtain ⟨heq₁, heq₂⟩ := hDcut hz₁D (fun hD ↦ hq₁T ⟨⟨q₁, hq₁S⟩, hD, rfl⟩)
      hz₂D (fun hD ↦ hq₂T ⟨⟨q₂, hq₂S⟩, hD, rfl⟩) h₁ h₂
    exact ⟨congrArg Subtype.val heq₁, congrArg Subtype.val heq₂⟩
  have hH_conn : H.Connected := by_contra fun hnc ↦
    let ⟨v₀⟩ := ‹Nonempty S›
    hno_subcut {w : S | H.Reachable v₀ w} ⟨v₀, SimpleGraph.Reachable.refl v₀⟩
      (compl_reachable_nonempty_of_not_connected hnc v₀)
      fun _ _ _ _ ha₁ hb₁ _ _ hadj₁ _ ↦ (hb₁ (ha₁.trans hadj₁.reachable)).elim
  have hH_br : ∀ e ∈ H.edgeSet, ¬ H.IsBridge e := by
    intro e _ hbe; induction e using Sym2.ind with | _ u v =>
    let H' := H.deleteEdges {s(u, v)}
    have hnot_reach : ¬ H'.Reachable u v := (isBridge_iff (G := H)).mp hbe
    refine hno_subcut {w : S | H'.Reachable u w} ⟨u, SimpleGraph.Reachable.refl u⟩
      ⟨v, hnot_reach⟩ fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hadj₁ hadj₂ ↦ ?_
    have he₁ : s(a₁, b₁) = s(u, v) := by_contra fun hne₁ ↦
      hb₁ (ha₁.trans (deleteEdges_adj.mpr ⟨hadj₁, hne₁⟩).reachable)
    have he₂ : s(a₂, b₂) = s(u, v) := by_contra fun hne₂ ↦
      hb₂ (ha₂.trans (deleteEdges_adj.mpr ⟨hadj₂, hne₂⟩).reachable)
    rcases Sym2.eq_iff.mp he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Sym2.eq_iff.mp he₂).elim (fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩)
        (fun ⟨ha₂v, _⟩ ↦ (hnot_reach (ha₂v ▸ ha₂)).elim)
    · exact (hnot_reach ha₁).elim
  have hH_not_acyc : ¬ H.IsAcyclic := fun hacyc ↦ by
    have := hacyc.ncard_edgeSet_add_one_le_card; omega
  have hH_cyc6 : ∀ (v : S) (c : H.Walk v v), c.IsCycle → 6 ≤ c.length := fun v c hc ↦
    c.length_map (Embedding.induce S).toHom ▸ hcyc6 v.1 _ (hc.map Subtype.val_injective)
  have hbnd : 2 * H.edgeSet.ncard + 6 ≤ 3 * Nat.card S :=
    bridgeless_girth_six_edge_bound (hG.induce S) hH_conn hH_not_acyc hH_br hH_cyc6
  omega

private lemma four_le_length_of_isCycle_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {u : V} {c : G.Walk u u} (hc : c.IsCycle) : 4 ≤ c.length := by
  classical
  have h3 := hc.three_le_length
  by_contra hlt
  have hlen : c.length = 3 := by omega
  match c with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp at hlen
  | .cons (v := a) h1 (.cons (v := b) h2 (.cons h3' .nil)) =>
    refine hcf ({u, a, b} : Finset V) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm |
          exact h3' | exact h3'.symm
    · rw [Finset.card_insert_of_notMem (by simp [h1.ne, h3'.ne.symm]),
        Finset.card_insert_of_notMem (by simp [h2.ne]), Finset.card_singleton]

/-- Every nonempty finite triangle-free topologically planar cubic graph admits a shortest cycle,
and its length is `4` or `5`. -/
theorem exists_min_isCycle_four_or_five_of_cubic_of_cliqueFree
    {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) (hcub : ∀ v : V, (G.neighborSet v).ncard = 3)
    (hcf : G.CliqueFree 3) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (c.length = 4 ∨ c.length = 5) ∧
      ∀ (w : V) (d : G.Walk w w), d.IsCycle → c.length ≤ d.length := by
  classical
  obtain ⟨u₀, c₀, hc₀, hle5⟩ := exists_isCycle_length_le_five_of_cubic hG hcub
  have hex : ∃ k : ℕ, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = k :=
    ⟨c₀.length, u₀, c₀, hc₀, rfl⟩
  obtain ⟨u, c, hc, hlen_eq⟩ := Nat.find_spec hex
  have hmin : ∀ (w : V) (d : G.Walk w w), d.IsCycle → c.length ≤ d.length := fun w d hd ↦
    hlen_eq ▸ Nat.find_min' hex ⟨w, d, hd, rfl⟩
  have hc_le5 : c.length ≤ 5 := (hmin u₀ c₀ hc₀).trans hle5
  have hc_ge4 : 4 ≤ c.length := four_le_length_of_isCycle_of_cliqueFree_three hcf hc
  exact ⟨u, c, hc, by omega, hmin⟩

end CubicShortCycle

end Papers.arxiv_2511_09391

end
