module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.AsdimGenus
public import Papers.arxiv_2507_04960.LocalToGlobal
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Constant-Round Uniform MDS Approximation on Planar Graphs (`prop:uniform_planar`)

This module formalizes the `5`-round uniform constant-factor `LOCAL` approximation algorithm for
minimum dominating set on planar graphs (`prop_uniform_planar`, `main.tex:383-385`) together with
the resulting `906`-approximation for Euler genus-`g` graphs (`cor_genus_906`, `main.tex:387`).

We also provide reusable planar neighborhood-domination lemmas (`isPhase1Dom`,
`card_phase1Dom_sdiff_le`, `planar_heavy_common_neighbors_mem_dom`, `planar_isPhase1Dom_ball_iff`)
shared with the `(11 + ε)` planar approximation in `PlanarEleven.lean`.
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph Cslib.Distributed.LocalGraph

public section

/-! ### 1. Reusable Planar Phase-1 Domination and Heavy-Partner Bounds -/

/-- A vertex `v` belongs to the Phase-1 dominating set at threshold `c` if its open neighborhood
`N(v)` cannot be dominated by `≤ c` vertices in `V \ {v}`. -/
@[expose] def isPhase1Dom {V : Type*} (G : SimpleGraph V) (c : ℕ) (v : V) : Prop :=
  ¬ ∃ Y : Finset V, v ∉ Y ∧ Y.card ≤ c ∧
    ∀ u : V, G.Adj v u → u ∈ Y ∨ ∃ y ∈ Y, G.Adj y u

/-- Characterization of `isPhase1Dom`. -/
theorem isPhase1Dom_iff {V : Type*} (G : SimpleGraph V) (c : ℕ) (v : V) :
    isPhase1Dom G c v ↔ ¬ ∃ Y : Finset V, v ∉ Y ∧ Y.card ≤ c ∧
      ∀ u : V, G.Adj v u → u ∈ Y ∨ ∃ y ∈ Y, G.Adj y u := by
  rfl

/-- Bipartite planar minor bound for an independent set `I` disjoint from `D*`: contracting
`N(I) \ (I ∪ D*)` onto `D*` produces a planar bipartite graph `B` on `I ⊕ D*`. -/
theorem planar_bipartite_contraction_edge_bound {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : HasEulerGenusLe G 0)
    (I Dstar : Finset V) (hdisj : Disjoint I Dstar)
    (p : V → V)
    (hp_adj : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → G.Adj u (p u))
    (B : SimpleGraph (I ⊕ Dstar))
    (hB_bip : ∀ x y, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
    (hB_sub : ∀ (a : I) (d : Dstar), B.Adj (Sum.inl a) (Sum.inr d) →
      G.Adj a.1 d.1 ∨ ∃ u : V, u ∉ I ∧ u ∉ Dstar ∧ G.Adj a.1 u ∧ p u = d.1) :
    ∀ [DecidableRel B.Adj], B.edgeFinset.card ≤ 2 * (I.card + Dstar.card) := by
  classical
  have := Fintype.ofFinite V
  intro _
  let U : Finset V := Finset.univ.filter fun u => u ∉ I ∧ u ∉ Dstar ∧ ∃ a ∈ I, G.Adj a u
  let branch : (I ⊕ Dstar) → Finset V
    | Sum.inl a => {a.1}
    | Sum.inr d => insert d.1 (U.filter fun u => p u = d.1)
  have hminor : IsMinorOf B G := by
    refine isMinorOf_iff.mpr ⟨branch, ?_, ?_, ?_⟩
    · rintro (a | d)
      · refine ⟨⟨a.1, Finset.mem_singleton_self a.1⟩,
          @Connected.mk _ _ (fun x y => ?_) ⟨⟨a.1, Finset.mem_singleton_self a.1⟩⟩⟩
        have hx : x.1 = a.1 := Finset.mem_singleton.mp x.2
        have hy : y.1 = a.1 := Finset.mem_singleton.mp y.2
        exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
      · have hd_mem : d.1 ∈ branch (Sum.inr d) := Finset.mem_insert_self _ _
        refine ⟨⟨d.1, hd_mem⟩, @Connected.mk _ _ (fun x y => ?_) ⟨⟨d.1, hd_mem⟩⟩⟩
        have hto : ∀ z : (branch (Sum.inr d) : Set V),
            (G.induce (branch (Sum.inr d) : Set V)).Reachable z ⟨d.1, hd_mem⟩ := by
          intro z
          rcases Finset.mem_insert.mp z.2 with hz | hz
          · have hz' : z = ⟨d.1, hd_mem⟩ := Subtype.ext hz
            exact hz' ▸ Reachable.refl _
          · obtain ⟨hzU, hzp⟩ := Finset.mem_filter.mp hz
            obtain ⟨hzI, hzD, hzex⟩ := (Finset.mem_filter.mp hzU).2
            have hadj : G.Adj z.1 d.1 := hzp ▸ hp_adj z.1 hzI hzD hzex
            exact Adj.reachable hadj
        exact (hto x).trans (hto y).symm
    · intro x y hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases x with a₁ | d₁ <;> rcases y with a₂ | d₂
      · have h1 : z = a₁.1 := Finset.mem_singleton.mp hz1
        have h2 : z = a₂.1 := Finset.mem_singleton.mp hz2
        exact hne (congrArg Sum.inl (Subtype.ext (h1.symm.trans h2)))
      · have h1 : z = a₁.1 := Finset.mem_singleton.mp hz1
        subst h1
        rcases Finset.mem_insert.mp hz2 with h2 | h2
        · exact Finset.disjoint_left.mp hdisj a₁.2 (h2 ▸ d₂.2)
        · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1) a₁.2
      · have h2 : z = a₂.1 := Finset.mem_singleton.mp hz2
        subst h2
        rcases Finset.mem_insert.mp hz1 with h1 | h1
        · exact Finset.disjoint_left.mp hdisj a₂.2 (h1 ▸ d₁.2)
        · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1) a₂.2
      · rcases Finset.mem_insert.mp hz1 with rfl | h1
        · rcases Finset.mem_insert.mp hz2 with h2 | h2
          · exact hne (congrArg Sum.inr (Subtype.ext h2))
          · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.1) d₁.2
        · rcases Finset.mem_insert.mp hz2 with rfl | h2
          · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.1) d₂.2
          · have hp1 : p z = d₁.1 := (Finset.mem_filter.mp h1).2
            have hp2 : p z = d₂.1 := (Finset.mem_filter.mp h2).2
            exact hne (congrArg Sum.inr (Subtype.ext (hp1.symm.trans hp2)))
    · intro x y hxy
      rcases hB_bip x y hxy with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
      · cases x with
        | inr _ => simp at hxL
        | inl a =>
          cases y with
          | inl _ => simp at hyR
          | inr d =>
            rcases hB_sub a d hxy with hadj | ⟨u, huI, huD, hau, hpu⟩
            · exact ⟨a.1, Finset.mem_singleton_self _, d.1, Finset.mem_insert_self _ _, hadj⟩
            · have huU : u ∈ U := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, huI, huD, a.1, a.2, hau⟩
              exact ⟨a.1, Finset.mem_singleton_self _, u,
                Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huU, hpu⟩), hau⟩
      · cases x with
        | inl _ => simp at hxR
        | inr d =>
          cases y with
          | inr _ => simp at hyL
          | inl a =>
            rcases hB_sub a d hxy.symm with hadj | ⟨u, huI, huD, hau, hpu⟩
            · exact ⟨d.1, Finset.mem_insert_self _ _, a.1, Finset.mem_singleton_self _, hadj.symm⟩
            · have huU : u ∈ U := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, huI, huD, a.1, a.2, hau⟩
              exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huU, hpu⟩),
                a.1, Finset.mem_singleton_self _, hau.symm⟩
  have hBplanar : HasEulerGenusLe B 0 := hG.of_minor hminor
  have hBtf : B.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.2
    have h1 := hB_bip x y (hs.1 (by simp) (by simp) hxy)
    have h2 := hB_bip x z (hs.1 (by simp) (by simp) hxz)
    have h3 := hB_bip y z (hs.1 (by simp) (by simp) hyz)
    cases x <;> cases y <;> cases z <;> simp at h1 h2 h3
  have hbound := hasEulerGenusLe_triangleFree_edge_bound_le hBtf hBplanar
  have hcard : Fintype.card (I ⊕ Dstar) = I.card + Dstar.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

/-- Helper: in any bipartite graph `B` on `α ⊕ β`, the number of edges equals the sum of degrees
over the left part `α`. -/
theorem bipartite_edgeFinset_card_eq_sum_left {α β : Type*} [Fintype α] [Fintype β]
    (B : SimpleGraph (α ⊕ β)) [DecidableRel B.Adj]
    (hbip : ∀ x y, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) :
    B.edgeFinset.card = ∑ a : α, B.degree (Sum.inl a) := by
  classical
  have h2 := B.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h2
  have hleft : ∑ a : α, B.degree (Sum.inl a) = ∑ b : β, B.degree (Sum.inr b) := by
    have hL : ∀ a : α, B.degree (Sum.inl a) =
        ∑ b : β, if B.Adj (Sum.inl a) (Sum.inr b) then 1 else 0 := by
      intro a
      rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have hsub : (B.neighborFinset (Sum.inl a)) =
          (Finset.univ.filter fun b : β => B.Adj (Sum.inl a) (Sum.inr b)).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          rcases hbip (Sum.inl a) x hx with ⟨_, hxR⟩ | ⟨hxR, _⟩
          · cases x with
            | inl _ => simp at hxR
            | inr b => exact ⟨b, hx, rfl⟩
          · simp at hxR
        · rintro ⟨b, hb, rfl⟩; exact hb
      rw [hsub, Finset.sum_map, Finset.sum_filter]
    have hR : ∀ b : β, B.degree (Sum.inr b) =
        ∑ a : α, if B.Adj (Sum.inl a) (Sum.inr b) then 1 else 0 := by
      intro b
      rw [← B.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      have hsub : (B.neighborFinset (Sum.inr b)) =
          (Finset.univ.filter fun a : α => B.Adj (Sum.inl a) (Sum.inr b)).map
            ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · intro hx
          rcases hbip (Sum.inr b) x hx with ⟨hxL, _⟩ | ⟨_, hxL⟩
          · simp at hxL
          · cases x with
            | inl a => exact ⟨a, hx.symm, rfl⟩
            | inr _ => simp at hxL
        · rintro ⟨a, ha, rfl⟩; exact ha.symm
      rw [hsub, Finset.sum_map, Finset.sum_filter]
    simp_rw [hL, hR]
    exact Finset.sum_comm
  omega

/-- **Planar Phase-1 domination cardinality bound**: on any planar graph `G`, for any threshold
`c ≥ 2`, vertex subset `W`, and dominating set `Dstar` of `N[W]`,
`(c - 1) * |{v ∈ W \ Dstar | isPhase1Dom G c v}| ≤ 12 * |Dstar|`. -/
theorem card_phase1Dom_sdiff_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : HasEulerGenusLe G 0) {c : ℕ} (hc : 2 ≤ c)
    (W : Set V) (Dstar : Finset V) (hDdom : Dominates G (Dstar : Set V) (closedNbhdSet G W)) :
    (c - 1) * (let _ := Classical.propDecidable
      (Finset.univ.filter fun v : V => isPhase1Dom G c v ∧ v ∈ W ∧ v ∉ Dstar).card) ≤
      12 * Dstar.card := by
  classical
  let A : Finset V := Finset.univ.filter fun v => isPhase1Dom G c v ∧ v ∈ W ∧ v ∉ Dstar
  obtain ⟨col⟩ := planar_colorable_six hG
  let Ai (i : Fin 6) : Finset V := A.filter fun v => col v = i
  have hA_eq : A.card = ∑ i : Fin 6, (Ai i).card := by
    have hbi : A = Finset.univ.biUnion Ai := by
      ext v; simp [Ai]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) Ai := by
      intro i _ j _ hij; simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
  have hpart : ∀ i : Fin 6, (c - 1) * (Ai i).card ≤ 2 * Dstar.card := by
    intro i
    set I := Ai i
    have hdisj : Disjoint I Dstar := by
      rw [Finset.disjoint_left]
      intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.2
    have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb hab =>
      col.valid hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hp_ex : ∀ u : V, (∃ a ∈ I, G.Adj a u) → u ∉ Dstar → ∃ d ∈ Dstar, G.Adj u d := by
      intro u ⟨a, ha, hau⟩ huD
      have haW : a ∈ W := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.1
      have huNW : u ∈ closedNbhdSet G W := mem_closedNbhdSet_iff.mpr (Or.inr ⟨a, haW, hau⟩)
      rcases mem_closedNbhdSet_iff.mp ((dominates_iff G).mp hDdom huNW) with huIn | ⟨d, hd, hdu⟩
      · exact absurd huIn huD
      · exact ⟨d, hd, hdu.symm⟩
    let p : V → V := fun u =>
      if h : (∃ a ∈ I, G.Adj a u) ∧ u ∉ Dstar then Classical.choose (hp_ex u h.1 h.2) else u
    have hp_mem : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → p u ∈ Dstar := by
      intro u _ huD hex
      simp only [p, hex, huD]
      exact (Classical.choose_spec (hp_ex u hex huD)).1
    have hp_adj : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → G.Adj u (p u) := by
      intro u _ huD hex
      simp only [p, hex, huD]
      exact (Classical.choose_spec (hp_ex u hex huD)).2
    let rel (a : I) (d : Dstar) : Prop :=
      G.Adj a.1 d.1 ∨ ∃ u : V, u ∉ I ∧ u ∉ Dstar ∧ G.Adj a.1 u ∧ p u = d.1
    let B : SimpleGraph (I ⊕ Dstar) :=
      { Adj x y :=
          match x, y with
          | Sum.inl a, Sum.inr d => rel a d
          | Sum.inr d, Sum.inl a => rel a d
          | _, _ => False
        symm := ⟨by rintro (a | d) (a' | d') h <;> exact h⟩
        loopless := ⟨by rintro (a | d) h <;> exact h⟩ }
    have hB_bip : ∀ x y, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
      rintro (a | d) (a' | d') h
      · exact h.elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact h.elim
    have hB_edge := planar_bipartite_contraction_edge_bound hG I Dstar hdisj p hp_adj
      B hB_bip (fun a d h => h)
    have hB_eq := bipartite_edgeFinset_card_eq_sum_left B hB_bip
    have hdeg_ge : ∀ a : I, c + 1 ≤ B.degree (Sum.inl a) := by
      intro a
      let Ya : Finset V := (Finset.univ.filter fun d : Dstar => rel a d).image Subtype.val
      have hYa_card : Ya.card = B.degree (Sum.inl a) := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          ← B.card_neighborFinset_eq_degree]
        have hmap : B.neighborFinset (Sum.inl a) =
            (Finset.univ.filter fun d : Dstar => rel a d).map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext x
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          cases x with
          | inl _ => simp [B]
          | inr d => simp [B]
        rw [hmap, Finset.card_map]
      have ha_not_Ya : a.1 ∉ Ya := by
        intro hmem
        obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hmem
        exact Finset.disjoint_left.mp hdisj a.2 (hd ▸ d.2)
      have hYa_dom : ∀ u : V, G.Adj a.1 u → u ∈ Ya ∨ ∃ y ∈ Ya, G.Adj y u := by
        intro u hau
        by_cases huD : u ∈ Dstar
        · left
          exact Finset.mem_image.mpr ⟨⟨u, huD⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl hau⟩, rfl⟩
        · have huI : u ∉ I := fun huI => hind a.1 a.2 u huI hau
          have hex : ∃ a' ∈ I, G.Adj a' u := ⟨a.1, a.2, hau⟩
          have hpD : p u ∈ Dstar := hp_mem u huI huD hex
          have hpadj : G.Adj u (p u) := hp_adj u huI huD hex
          right
          refine ⟨p u, Finset.mem_image.mpr ⟨⟨p u, hpD⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr ⟨u, huI, huD, hau, rfl⟩⟩, rfl⟩, hpadj.symm⟩
      have ha_p1 : isPhase1Dom G c a.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2.1
      by_contra hlt
      exact ha_p1 ⟨Ya, ha_not_Ya, by omega, hYa_dom⟩
    have hsum_ge : (c + 1) * I.card ≤ B.edgeFinset.card := by
      rw [hB_eq]
      calc
        (c + 1) * I.card = ∑ _a : I, (c + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
        _ ≤ ∑ a : I, B.degree (Sum.inl a) := Finset.sum_le_sum fun a _ => hdeg_ge a
    have hmul_sub : (c - 1) * I.card + 2 * I.card = (c + 1) * I.card := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hgoal : (c - 1) * A.card ≤ 12 * Dstar.card := by
    rw [hA_eq, Finset.mul_sum]
    calc
      ∑ i : Fin 6, (c - 1) * (Ai i).card ≤ ∑ _i : Fin 6, (2 * Dstar.card) :=
        Finset.sum_le_sum fun i _ => hpart i
      _ = 12 * Dstar.card := by simp; omega
  convert hgoal

/-- **Planar heavy-partner lemma**: if `d ∉ D₁(c)` in a planar graph `G`, then there is a set `Y_d`
of size at most `c` (not containing `d`) such that every vertex `v ≠ d` sharing at least
`3 * c + 1` common neighbors with `d` belongs to `Y_d`. -/
theorem planar_heavy_common_neighbors_mem_dom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerGenusLe G 0)
    {c : ℕ} {d : V} (hd : ¬ isPhase1Dom G c d) :
    ∃ Y : Finset V, d ∉ Y ∧ Y.card ≤ c ∧
      (∀ u : V, G.Adj d u → u ∈ Y ∨ ∃ y ∈ Y, G.Adj y u) ∧
      ∀ v : V, v ≠ d → 3 * c + 1 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card → v ∈ Y := by
  classical
  unfold isPhase1Dom at hd
  push Not at hd
  obtain ⟨Y, hdY, hYcard, hYdom⟩ := hd
  refine ⟨Y, hdY, hYcard, hYdom, fun v hvd hcard => ?_⟩
  by_contra hvY
  have hsub : G.neighborFinset v ∩ G.neighborFinset d ⊆
      Y ∪ Y.biUnion (fun y => G.neighborFinset v ∩ G.neighborFinset d ∩ G.neighborFinset y) := by
    intro u hu
    obtain ⟨hvu, hdu⟩ := Finset.mem_inter.mp hu
    rw [SimpleGraph.mem_neighborFinset] at hvu hdu
    rcases hYdom u hdu with huY | ⟨y, hyY, hyu⟩
    · exact Finset.mem_union_left _ huY
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyY, ?_⟩)
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨⟨hvu, hdu⟩, hyu⟩
  have hle : (G.neighborFinset v ∩ G.neighborFinset d).card ≤ 3 * c := by
    calc
      (G.neighborFinset v ∩ G.neighborFinset d).card
          ≤ (Y ∪ Y.biUnion (fun y =>
              G.neighborFinset v ∩ G.neighborFinset d ∩ G.neighborFinset y)).card :=
        Finset.card_le_card hsub
      _ ≤ Y.card + (Y.biUnion (fun y =>
              G.neighborFinset v ∩ G.neighborFinset d ∩ G.neighborFinset y)).card :=
        Finset.card_union_le _ _
      _ ≤ Y.card + ∑ y ∈ Y, (G.neighborFinset v ∩ G.neighborFinset d ∩ G.neighborFinset y).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ Y.card + ∑ _y ∈ Y, 2 := by
        refine Nat.add_le_add_left (Finset.sum_le_sum fun y hy => ?_) _
        have hvy : v ≠ y := fun h => hvY (h ▸ hy)
        have hdy : d ≠ y := fun h => hdY (h ▸ hy)
        exact planar_common_neighbors_three_le_two hG hvd hvy hdy
      _ = 3 * Y.card := by simp; omega
      _ ≤ 3 * c := by omega
  omega

/-- Corollary: in a planar graph `G`, every vertex `d ∉ D₁(c)` has at most `c` partners `v ≠ d`
with at least `3 * c + 1` common neighbors. -/
theorem planar_card_heavy_partners_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : HasEulerGenusLe G 0)
    {c : ℕ} {d : V} (hd : ¬ isPhase1Dom G c d) :
    (Finset.univ.filter fun v : V =>
      v ≠ d ∧ 3 * c + 1 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card).card ≤ c := by
  obtain ⟨Y, _, hYcard, _, hYheavy⟩ := planar_heavy_common_neighbors_mem_dom hG hd
  exact (Finset.card_le_card fun v hv => by
    obtain ⟨hvd, hcard⟩ := (Finset.mem_filter.mp hv).2
    exact hYheavy v hvd hcard).trans hYcard

/-! ### 2. Local Ball Computation of `isPhase1Dom` -/

/-- Local ball predicate matching `isPhase1Dom G c x` on gathered ball `b`. -/
def isPhase1DomBall (b : LabeledBall Unit) (c : ℕ) (i : ℕ) : Prop :=
  ¬ ∃ Y : Finset ℕ, Y ⊆ b.verts ∧ i ∉ Y ∧ Y.card ≤ c ∧
    ∀ u ∈ b.verts, b.toGraph.Adj i u → u ∈ Y ∨ ∃ y ∈ Y, b.toGraph.Adj y u

/-- On `b = ballGatherProtocol.run G id (T + 1) v`, `isPhase1DomBall b c (id x)` coincides with
`isPhase1Dom G c x` for every `x ∈ closedBall G r v` whenever `r + 1 ≤ T`. -/
theorem planar_isPhase1Dom_ball_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {id : V → ℕ} (hid : Function.Injective id)
    {T r : ℕ} (hrT : r + 1 ≤ T) (v x : V) (hx : x ∈ closedBall G r v) (c : ℕ) :
    isPhase1DomBall (ballGatherProtocol.run G id (T + 1) v) c (id x) ↔ isPhase1Dom G c x := by
  classical
  cases nonempty_fintype V
  set b := ballGatherProtocol.run G id (T + 1) v
  have hb_eq : b = (labeledBallGatherProtocol Unit).run G (fun w => (id w, ())) (T + 1) v :=
    ballGatherProtocol_run G id (T + 1) v
  have hxT : x ∈ closedBall G T v := closedBall_mono (by omega) v hx
  have hadj_x : ∀ w : V, G.Adj x w → w ∈ closedBall G T v := fun w hxw => by
    rw [mem_closedBall_iff]
    calc
      G.edist v w ≤ G.edist v x + G.edist x w := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add (mem_closedBall_iff.mp hx)
          (by rw [edist_eq_one_iff_adj.mpr hxw])
      _ = ((r + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
      _ ≤ (T : ℕ∞) := Nat.cast_le.mpr hrT
  have hmem_v : ∀ i : ℕ, i ∈ b.verts ↔ ∃ w ∈ closedBall G (T + 1) v, id w = i := fun i => by
    rw [hb_eq, labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
  have hadj_iff : ∀ a d : V, b.toGraph.Adj (id a) (id d) ↔
      G.Adj a d ∧ (a ∈ closedBall G T v ∨ d ∈ closedBall G T v) := fun a d => by
    rw [hb_eq]
    exact labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) T v a d
  unfold isPhase1DomBall isPhase1Dom
  apply not_congr
  constructor
  · rintro ⟨Y, hYsub, hxY, hYcard, hYdom⟩
    let Yv : Finset V := Finset.univ.filter fun z => id z ∈ Y
    have hYv_img : Yv.image id = Y := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Yv]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hi
        obtain ⟨z, _, rfl⟩ := (hmem_v i).mp (hYsub hi)
        exact ⟨z, hi, rfl⟩
    refine ⟨Yv, fun h => hxY (Finset.mem_filter.mp h).2,
      by rw [← Finset.card_image_of_injective _ hid, hYv_img]; exact hYcard, ?_⟩
    intro u hxu
    have huT : u ∈ closedBall G T v := hadj_x u hxu
    have hu_b : id u ∈ b.verts :=
      (hmem_v (id u)).mpr ⟨u, closedBall_mono (Nat.le_succ T) v huT, rfl⟩
    have hadj_b : b.toGraph.Adj (id x) (id u) := (hadj_iff x u).mpr ⟨hxu, Or.inl hxT⟩
    rcases hYdom (id u) hu_b hadj_b with huY | ⟨y, hyY, hyu⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huY⟩)
    · obtain ⟨z, _, rfl⟩ := (hmem_v y).mp (hYsub hyY)
      exact Or.inr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyY⟩, ((hadj_iff z u).mp hyu).1⟩
  · rintro ⟨Y, hxY, hYcard, hYdom⟩
    let Y' : Finset V := Y.filter fun z => z ∈ closedBall G (T + 1) v
    refine ⟨Y'.image id, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      exact (hmem_v (id z)).mpr ⟨z, (Finset.mem_filter.mp hz).2, rfl⟩
    · intro hi
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hi
      exact hxY ((hid hzx) ▸ (Finset.mem_filter.mp hz).1)
    · calc
        (Y'.image id).card ≤ Y'.card := Finset.card_image_le
        _ ≤ Y.card := Finset.card_filter_le _ _
        _ ≤ c := hYcard
    · intro i hi hxi
      obtain ⟨u, _, rfl⟩ := (hmem_v i).mp hi
      have hxu : G.Adj x u := ((hadj_iff x u).mp hxi).1
      have huT : u ∈ closedBall G T v := hadj_x u hxu
      rcases hYdom u hxu with huY | ⟨z, hzY, hzu⟩
      · left
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨huY, closedBall_mono (Nat.le_succ T) v huT⟩, rfl⟩
      · right
        have hz_ball : z ∈ closedBall G (T + 1) v := by
          rw [mem_closedBall_iff]
          calc
            G.edist v z ≤ G.edist v u + G.edist u z := G.edist_triangle
            _ ≤ (T : ℕ∞) + 1 := add_le_add (mem_closedBall_iff.mp huT)
                (by rw [edist_eq_one_iff_adj.mpr hzu.symm])
            _ = ((T + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one]
        exact ⟨id z, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzY, hz_ball⟩, rfl⟩,
          (hadj_iff z u).mpr ⟨hzu, Or.inr huT⟩⟩

/-! ### 3. `5`-Round `1`-Uniform `49`-Approximation on Planar Graphs (`prop:uniform_planar`) -/

/-- Phase-1 uncovered set: vertices not in `N[D₁(c)]`. -/
@[expose] def isUncov1 {V : Type*} (G : SimpleGraph V) (c : ℕ) (u : V) : Prop :=
  ¬ isPhase1Dom G c u ∧ ∀ w : V, G.Adj u w → ¬ isPhase1Dom G c w

/-- Characterization of `isUncov1`. -/
theorem isUncov1_iff {V : Type*} (G : SimpleGraph V) (c : ℕ) (u : V) :
    isUncov1 G c u ↔ ¬ isPhase1Dom G c u ∧ ∀ w : V, G.Adj u w → ¬ isPhase1Dom G c w := by
  rfl

/-- Phase-2 dominating set: vertices outside `D₁(c)` dominating at least `K` vertices of `U₁(c)`. -/
def isPhase2Dom {V : Type*} [Fintype V] (G : SimpleGraph V) (c K : ℕ) (v : V) : Prop :=
  let _ := Classical.propDecidable
  ¬ isPhase1Dom G c v ∧
    K ≤ (Finset.univ.filter fun u => (u = v ∨ G.Adj v u) ∧ isUncov1 G c u).card

/-- Phase-3 residual uncovered set: vertices not in `N[D₁(c) ∪ D₂(c, K)]`. -/
def isUncov2 {V : Type*} [Fintype V] (G : SimpleGraph V) (c K : ℕ) (u : V) : Prop :=
  ¬ isPhase1Dom G c u ∧ ¬ isPhase2Dom G c K u ∧
    ∀ w : V, G.Adj u w → ¬ isPhase1Dom G c w ∧ ¬ isPhase2Dom G c K w

/-- Local ball predicate matching `isUncov1 G c x`. -/
private def isUncov1Ball (b : LabeledBall Unit) (c : ℕ) (i : ℕ) : Prop :=
  i ∈ b.verts ∧ ¬ isPhase1DomBall b c i ∧
    ∀ w ∈ b.verts, b.toGraph.Adj i w → ¬ isPhase1DomBall b c w

/-- Local ball predicate matching `isPhase2Dom G c K x`. -/
private def isPhase2DomBall (b : LabeledBall Unit) (c K : ℕ) (i : ℕ) : Prop :=
  let _ := Classical.propDecidable
  i ∈ b.verts ∧ ¬ isPhase1DomBall b c i ∧
    K ≤ (b.verts.filter fun u => (u = i ∨ b.toGraph.Adj i u) ∧ isUncov1Ball b c u).card

/-- Local decision predicate for `planarSimpleAlg` on a `5`-round gathered ball `b`. -/
private def planarSimpleDecide (b : LabeledBall Unit) : Prop :=
  isPhase1DomBall b 3 b.center ∨ isPhase2DomBall b 3 34 b.center ∨
    ∀ w ∈ b.verts, b.toGraph.Adj b.center w →
      ¬ isPhase1DomBall b 3 w ∧ ¬ isPhase2DomBall b 3 34 w

/-- The `5`-round deterministic `LOCAL` algorithm for planar MDS (`prop:uniform_planar`). -/
noncomputable def planarSimpleAlg : LocalMDSAlg where
  State := LabeledBall Unit
  Msg := LabeledBall Unit
  protocol :=
    ballGatherProtocol.mapOutput fun b =>
      let _ := Classical.dec (planarSimpleDecide b)
      decide (planarSimpleDecide b)
  rounds := 5

/-- `planarSimpleAlg` runs in exactly `5` rounds. -/
theorem planarSimpleAlg_rounds : planarSimpleAlg.rounds = 5 := by rfl

/-- Exact output characterization of `planarSimpleAlg`: `v ∈ planarSimpleAlg.outputSet G id` iff
`v ∈ D₁(3) ∪ D₂(3, 34) ∪ U'(3, 34)`. -/
theorem planarSimpleAlg_mem_outputSet_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (v : V) :
    v ∈ planarSimpleAlg.outputSet G id ↔
      isPhase1Dom G 3 v ∨ isPhase2Dom G 3 34 v ∨ isUncov2 G 3 34 v := by
  classical
  rw [planarSimpleAlg.mem_outputSet_iff]
  change (ballGatherProtocol.mapOutput fun b =>
    let _ := Classical.dec (planarSimpleDecide b); decide (planarSimpleDecide b)).run G id 5 v =
      true ↔ _
  rw [BroadcastProtocol.mapOutput_run, decide_eq_true_iff]
  set b := ballGatherProtocol.run G id 5 v
  have hcenter : b.center = id v := by
    rw [show b = (labeledBallGatherProtocol Unit).run G (fun w => (id w, ())) 5 v from
      ballGatherProtocol_run G id 5 v, labeledBallGather_run_eq_state, labeledBallGather_center]
  have hb_eq : b = (labeledBallGatherProtocol Unit).run G (fun w => (id w, ())) 5 v :=
    ballGatherProtocol_run G id 5 v
  have hmem_v : ∀ i : ℕ, i ∈ b.verts ↔ ∃ w ∈ closedBall G 5 v, id w = i := fun i => by
    rw [hb_eq, labeledBallGather_run_eq_state, labeledBallGather_mem_verts_iff]
  have hadj_iff : ∀ a d : V, b.toGraph.Adj (id a) (id d) ↔
      G.Adj a d ∧ (a ∈ closedBall G 4 v ∨ d ∈ closedBall G 4 v) := fun a d => by
    rw [hb_eq]
    exact labeledBallGather_toGraph_adj_iff G hid (fun _ => ()) 4 v a d
  have hp1 : ∀ x : V, x ∈ closedBall G 3 v → (isPhase1DomBall b 3 (id x) ↔ isPhase1Dom G 3 x) :=
    fun x hx => planar_isPhase1Dom_ball_iff G hid (T := 4) (r := 3) le_rfl v x hx 3
  have hu1 : ∀ u : V, u ∈ closedBall G 2 v → (isUncov1Ball b 3 (id u) ↔ isUncov1 G 3 u) := by
    intro u hu
    have hu3 : u ∈ closedBall G 3 v := closedBall_mono (by omega) v hu
    have hu4 : u ∈ closedBall G 4 v := closedBall_mono (by omega) v hu
    have hu_b : id u ∈ b.verts := (hmem_v (id u)).mpr ⟨u, closedBall_mono (by omega) v hu, rfl⟩
    unfold isUncov1Ball isUncov1
    rw [hp1 u hu3]
    constructor
    · rintro ⟨_, hnp, hall⟩
      refine ⟨hnp, fun w huw => ?_⟩
      have hw3 : w ∈ closedBall G 3 v := by
        rw [mem_closedBall_iff]
        calc
          G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
          _ ≤ 2 + 1 := add_le_add (mem_closedBall_iff.mp hu) (by rw [edist_eq_one_iff_adj.mpr huw])
          _ = (3 : ℕ∞) := by norm_num
      have hw_b : id w ∈ b.verts := (hmem_v (id w)).mpr ⟨w, closedBall_mono (by omega) v hw3, rfl⟩
      exact (hp1 w hw3).mpr.mt (hall (id w) hw_b ((hadj_iff u w).mpr ⟨huw, Or.inl hu4⟩))
    · rintro ⟨hnp, hall⟩
      refine ⟨hu_b, hnp, fun i hi hui => ?_⟩
      obtain ⟨w, _, rfl⟩ := (hmem_v i).mp hi
      have huw : G.Adj u w := ((hadj_iff u w).mp hui).1
      have hw3 : w ∈ closedBall G 3 v := by
        rw [mem_closedBall_iff]
        calc
          G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
          _ ≤ 2 + 1 := add_le_add (mem_closedBall_iff.mp hu) (by rw [edist_eq_one_iff_adj.mpr huw])
          _ = (3 : ℕ∞) := by norm_num
      rw [hp1 w hw3]
      exact hall w huw
  have hp2 : ∀ w : V, w ∈ closedBall G 1 v →
    (isPhase2DomBall b 3 34 (id w) ↔ isPhase2Dom G 3 34 w) := by
    intro w hw
    have hw3 : w ∈ closedBall G 3 v := closedBall_mono (by omega) v hw
    have hw4 : w ∈ closedBall G 4 v := closedBall_mono (by omega) v hw
    have hw_b : id w ∈ b.verts := (hmem_v (id w)).mpr ⟨w, closedBall_mono (by omega) v hw, rfl⟩
    unfold isPhase2DomBall isPhase2Dom
    rw [hp1 w hw3]
    have hcard_eq : (b.verts.filter fun i =>
          (i = id w ∨ b.toGraph.Adj (id w) i) ∧ isUncov1Ball b 3 i).card =
        (Finset.univ.filter fun u : V => (u = w ∨ G.Adj w u) ∧ isUncov1 G 3 u).card := by
      have himg : (Finset.univ.filter fun u : V => (u = w ∨ G.Adj w u) ∧ isUncov1 G 3 u).image id =
          b.verts.filter fun i => (i = id w ∨ b.toGraph.Adj (id w) i) ∧ isUncov1Ball b 3 i := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, ⟨huw, hu1G⟩, rfl⟩
          have hu2 : u ∈ closedBall G 2 v := by
            rcases huw with rfl | hwu
            · exact closedBall_mono (by omega) v hw
            · rw [mem_closedBall_iff]
              calc
                G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
                _ ≤ 1 + 1 := add_le_add (mem_closedBall_iff.mp hw)
                    (by rw [edist_eq_one_iff_adj.mpr hwu])
                _ = (2 : ℕ∞) := by norm_num
          refine ⟨(hmem_v (id u)).mpr ⟨u, closedBall_mono (by omega) v hu2, rfl⟩, ?_,
            (hu1 u hu2).mpr hu1G⟩
          rcases huw with rfl | hwu
          · exact Or.inl rfl
          · exact Or.inr ((hadj_iff w u).mpr ⟨hwu, Or.inl hw4⟩)
        · rintro ⟨hi, hwi, hu1b⟩
          obtain ⟨u, _, rfl⟩ := (hmem_v i).mp hi
          have huw : u = w ∨ G.Adj w u := by
            rcases hwi with heq | hadj
            · exact Or.inl (hid heq)
            · exact Or.inr ((hadj_iff w u).mp hadj).1
          have hu2 : u ∈ closedBall G 2 v := by
            rcases huw with rfl | hwu
            · exact closedBall_mono (by omega) v hw
            · rw [mem_closedBall_iff]
              calc
                G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
                _ ≤ 1 + 1 := add_le_add (mem_closedBall_iff.mp hw)
                    (by rw [edist_eq_one_iff_adj.mpr hwu])
                _ = (2 : ℕ∞) := by norm_num
          exact ⟨u, ⟨huw, (hu1 u hu2).mp hu1b⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hid]
    dsimp only
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, by
        have h2' : 34 ≤ (b.verts.filter fun i => (i = id w ∨ b.toGraph.Adj (id w) i) ∧
            isUncov1Ball b 3 i).card := by convert h2
        rw [hcard_eq] at h2'; convert h2'⟩,
      fun ⟨h1, h2⟩ => ⟨hw_b, h1, by
        have h2' : 34 ≤ (Finset.univ.filter fun u => (u = w ∨ G.Adj w u) ∧
            isUncov1 G 3 u).card := by convert h2
        rw [← hcard_eq] at h2'; convert h2'⟩⟩
  have hv1 : v ∈ closedBall G 1 v := self_mem_closedBall G 1 v
  have hv3 : v ∈ closedBall G 3 v := self_mem_closedBall G 3 v
  have hv4 : v ∈ closedBall G 4 v := self_mem_closedBall G 4 v
  unfold planarSimpleDecide isUncov2
  rw [hcenter, hp1 v hv3, hp2 v hv1]
  have hall_iff : (∀ i ∈ b.verts, b.toGraph.Adj (id v) i →
        ¬ isPhase1DomBall b 3 i ∧ ¬ isPhase2DomBall b 3 34 i) ↔
      ∀ w : V, G.Adj v w → ¬ isPhase1Dom G 3 w ∧ ¬ isPhase2Dom G 3 34 w := by
    constructor
    · intro h w hvw
      have hw1 : w ∈ closedBall G 1 v := mem_closedBall_iff.mpr
        (by rw [edist_eq_one_iff_adj.mpr hvw, Nat.cast_one])
      have hw3 : w ∈ closedBall G 3 v := closedBall_mono (by omega) v hw1
      have hw_b : id w ∈ b.verts := (hmem_v (id w)).mpr ⟨w, closedBall_mono (by omega) v hw1, rfl⟩
      have hres := h (id w) hw_b ((hadj_iff v w).mpr ⟨hvw, Or.inl hv4⟩)
      rwa [hp1 w hw3, hp2 w hw1] at hres
    · intro h i hi hvi
      obtain ⟨w, _, rfl⟩ := (hmem_v i).mp hi
      have hvw : G.Adj v w := ((hadj_iff v w).mp hvi).1
      have hw1 : w ∈ closedBall G 1 v := mem_closedBall_iff.mpr
        (by rw [edist_eq_one_iff_adj.mpr hvw, Nat.cast_one])
      have hw3 : w ∈ closedBall G 3 v := closedBall_mono (by omega) v hw1
      rw [hp1 w hw3, hp2 w hw1]
      exact h w hvw
  rw [hall_iff]
  tauto

/-- **Main bound for `planarSimpleAlg`**: `planarSimpleAlg` is a `1`-uniform `49`-approximation on
planar graphs. -/
theorem planarSimpleAlg_isUniformApprox :
    IsUniformApprox planarSimpleAlg planarClass 1 49 := by
  classical
  rw [isUniformApprox_iff]
  intro n G hG id hid
  have hGp : HasEulerGenusLe G 0 :=
    (planarClass_contains_iff G).mp ((planarClass.contains_fin_iff G).mpr hG)
  constructor
  · rw [dominates_iff]
    intro v _
    by_cases h1 : isPhase1Dom G 3 v
    · exact mem_closedNbhdSet_iff.mpr (Or.inl ((planarSimpleAlg_mem_outputSet_iff G hid v).mpr
        (Or.inl h1)))
    · by_cases h2 : isPhase2Dom G 3 34 v
      · exact mem_closedNbhdSet_iff.mpr (Or.inl ((planarSimpleAlg_mem_outputSet_iff G hid v).mpr
          (Or.inr (Or.inl h2))))
      · by_cases hnbr : ∃ w : Fin n, G.Adj v w ∧ (isPhase1Dom G 3 w ∨ isPhase2Dom G 3 34 w)
        · obtain ⟨w, hvw, hw⟩ := hnbr
          refine mem_closedNbhdSet_iff.mpr (Or.inr ⟨w, ?_, hvw.symm⟩)
          exact (planarSimpleAlg_mem_outputSet_iff G hid w).mpr
            (hw.elim Or.inl (fun h => Or.inr (Or.inl h)))
        · push Not at hnbr
          exact mem_closedNbhdSet_iff.mpr (Or.inl ((planarSimpleAlg_mem_outputSet_iff G hid v).mpr
            (Or.inr (Or.inr ⟨h1, h2, fun w hvw => hnbr w hvw⟩))))
  · intro W
    obtain ⟨Dstar, hDdom_b, hDcard⟩ := exists_dominates_card_eq_mds G (closedBallSet G 1 W)
    have hDdom : Dominates G (Dstar : Set (Fin n)) (closedNbhdSet G W) := by
      rwa [closedNbhdSet_eq]
    -- Partition `output ∩ W` into `Dstar`, `D₁ \ Dstar`, `D₂ \ Dstar`, and `U'`.
    let outW : Finset (Fin n) :=
      Finset.univ.filter fun v => v ∈ planarSimpleAlg.outputSet G id ∧ v ∈ W
    let A1 : Finset (Fin n) := Finset.univ.filter fun v => isPhase1Dom G 3 v ∧ v ∈ W ∧ v ∉ Dstar
    let A2 : Finset (Fin n) := Finset.univ.filter fun v => isPhase2Dom G 3 34 v ∧ v ∈ W ∧ v ∉ Dstar
    let U2 : Finset (Fin n) := Finset.univ.filter fun v => isUncov2 G 3 34 v ∧ v ∈ W
    have hout_sub : outW ⊆ Dstar ∪ A1 ∪ A2 ∪ U2 := by
      intro v hv
      obtain ⟨hvOut, hvW⟩ := (Finset.mem_filter.mp hv).2
      rcases (planarSimpleAlg_mem_outputSet_iff G hid v).mp hvOut with h1 | h2 | h3
      · by_cases hvD : v ∈ Dstar
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvD))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hvW, hvD⟩)))
      · by_cases hvD : v ∈ Dstar
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvD))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hvW, hvD⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, hvW⟩)
    -- Bound 1: `|A1| ≤ 6 * |Dstar|`.
    have hA1 : A1.card ≤ 6 * Dstar.card := by
      have h := card_phase1Dom_sdiff_le hGp (c := 3) (by omega) W Dstar hDdom
      have h' : 2 * A1.card ≤ 12 * Dstar.card := by convert h
      omega
    -- Bound 2: `|A2| ≤ 9 * |Dstar|`.
    have hA2 : A2.card ≤ 9 * Dstar.card := by
      let A2_heavy : Finset (Fin n) := A2.filter fun v =>
        ∃ d ∈ Dstar, ¬ isPhase1Dom G 3 d ∧ 10 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card
      let A2_light : Finset (Fin n) := A2.filter fun v =>
        ¬ ∃ d ∈ Dstar, ¬ isPhase1Dom G 3 d ∧ 10 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card
      have hA2_split : A2.card = A2_heavy.card + A2_light.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hheavy_le : A2_heavy.card ≤ 3 * Dstar.card := by
        have hsub : A2_heavy ⊆ (Dstar.filter fun d => ¬ isPhase1Dom G 3 d).biUnion fun d =>
            Finset.univ.filter fun v =>
              v ≠ d ∧ 10 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card := by
          intro v hv
          obtain ⟨hvA2, d, hdD, hdp1, hcard⟩ := Finset.mem_filter.mp hv
          have hvD : v ∉ Dstar := (Finset.mem_filter.mp hvA2).2.2.2
          have hvd : v ≠ d := fun h => hvD (h ▸ hdD)
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hdD, hdp1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvd, hcard⟩⟩
        calc
          A2_heavy.card ≤ ((Dstar.filter fun d => ¬ isPhase1Dom G 3 d).biUnion fun d =>
              Finset.univ.filter fun v =>
                v ≠ d ∧ 10 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ d ∈ Dstar.filter (fun d => ¬ isPhase1Dom G 3 d),
              (Finset.univ.filter fun v =>
                v ≠ d ∧ 10 ≤ (G.neighborFinset v ∩ G.neighborFinset d).card).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ Dstar.filter (fun d => ¬ isPhase1Dom G 3 d), 3 :=
            Finset.sum_le_sum fun d hd =>
              planar_card_heavy_partners_le hGp (c := 3) (Finset.mem_filter.mp hd).2
          _ = (Dstar.filter fun d => ¬ isPhase1Dom G 3 d).card * 3 := by simp
          _ ≤ Dstar.card * 3 := Nat.mul_le_mul_right 3 (Finset.card_filter_le _ _)
          _ = 3 * Dstar.card := mul_comm _ _
      have hlight_le : A2_light.card ≤ 6 * Dstar.card := by
        obtain ⟨col⟩ := planar_colorable_six hGp
        let Bi (i : Fin 6) : Finset (Fin n) := A2_light.filter fun v => col v = i
        have hBi_eq : A2_light.card = ∑ i : Fin 6, (Bi i).card := by
          have hbi : A2_light = Finset.univ.biUnion Bi := by ext v; simp [Bi]
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) Bi := by
            intro i _ j _ hij; simp only [Function.onFun]; rw [Finset.disjoint_left]
            intro v h1 h2
            exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
        have hpart : ∀ i : Fin 6, (Bi i).card ≤ Dstar.card := by
          intro i
          set I := Bi i
          have hdisj : Disjoint I Dstar := by
            rw [Finset.disjoint_left]; intro v hv
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).2.2.2
          have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb hab =>
            col.valid hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have hp_ex : ∀ u : Fin n, (∃ a ∈ I, G.Adj a u) → u ∉ Dstar →
              ∃ d ∈ Dstar, G.Adj u d := by
            intro u ⟨a, ha, hau⟩ huD
            have haW : a ∈ W :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2.2.1
            have huNW : u ∈ closedNbhdSet G W :=
              mem_closedNbhdSet_iff.mpr (Or.inr ⟨a, haW, hau⟩)
            rcases mem_closedNbhdSet_iff.mp ((dominates_iff G).mp hDdom huNW) with huIn | ⟨d, hd,
              hdu⟩
            · exact absurd huIn huD
            · exact ⟨d, hd, hdu.symm⟩
          let p : Fin n → Fin n := fun u =>
            if h : (∃ a ∈ I, G.Adj a u) ∧ u ∉ Dstar then Classical.choose (hp_ex u h.1 h.2) else u
          have hp_mem : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → p u ∈ Dstar := by
            intro u _ huD hex; simp only [p, hex, huD]
            exact (Classical.choose_spec (hp_ex u hex huD)).1
          have hp_adj : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → G.Adj u (p u) := by
            intro u _ huD hex; simp only [p, hex, huD]
            exact (Classical.choose_spec (hp_ex u hex huD)).2
          let rel (a : I) (d : Dstar) : Prop :=
            G.Adj a.1 d.1 ∨ ∃ u : Fin n, u ∉ I ∧ u ∉ Dstar ∧ G.Adj a.1 u ∧ p u = d.1
          let B : SimpleGraph (I ⊕ Dstar) :=
            { Adj x y :=
                match x, y with
                | Sum.inl a, Sum.inr d => rel a d
                | Sum.inr d, Sum.inl a => rel a d
                | _, _ => False
              symm := ⟨by rintro (a | d) (a' | d') h <;> exact h⟩
              loopless := ⟨by rintro (a | d) h <;> exact h⟩ }
          have hB_bip : ∀ x y, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
            rintro (a | d) (a' | d') h
            · exact h.elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact h.elim
          have hB_edge := planar_bipartite_contraction_edge_bound hGp I Dstar hdisj p
            hp_adj B hB_bip (fun a d h => h)
          have hB_eq := bipartite_edgeFinset_card_eq_sum_left B hB_bip
          have hdeg_ge : ∀ a : I, 4 ≤ B.degree (Sum.inl a) := by
            intro a
            have haA2 : a.1 ∈ A2 := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).1
            have haLight := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
            have haP2 : isPhase2Dom G 3 34 a.1 := (Finset.mem_filter.mp haA2).2.1
            let Sa : Finset (Fin n) := Finset.univ.filter fun u =>
              G.Adj a.1 u ∧ isUncov1 G 3 u
            have hSa_card : 33 ≤ Sa.card := by
              have hcl : 34 ≤ (Finset.univ.filter fun u =>
                  (u = a.1 ∨ G.Adj a.1 u) ∧ isUncov1 G 3 u).card := by convert haP2.2
              have hsub : (Finset.univ.filter fun u => (u = a.1 ∨ G.Adj a.1 u) ∧ isUncov1 G 3 u) ⊆
                  insert a.1 Sa := by
                intro u hu
                obtain ⟨heq | hadj, hu1⟩ := (Finset.mem_filter.mp hu).2
                · exact Finset.mem_insert.mpr (Or.inl heq)
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj,
                  hu1⟩)
              have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le a.1 Sa)
              omega
            let Nd : Finset Dstar := Finset.univ.filter fun d => rel a d
            have hNd_card : Nd.card = B.degree (Sum.inl a) := by
              rw [← B.card_neighborFinset_eq_degree]
              have hmap : B.neighborFinset (Sum.inl a) = Nd.map ⟨Sum.inr, Sum.inr_injective⟩ := by
                ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Nd]
                cases x <;> simp [B]
              rw [hmap, Finset.card_map]
            have hSa_le : Sa.card ≤ 10 * Nd.card := by
              -- Restrict each `d ∈ Nd` to `{u ∈ Sa | u = d.1 ∨ p u = d.1}`!
              have hSa_sub' : Sa ⊆ Nd.biUnion fun d =>
                  (Finset.univ.filter fun u => u = d.1 ∧ G.Adj a.1 u) ∪
                  (G.neighborFinset a.1 ∩ G.neighborFinset d.1).filter (fun u => isUncov1 G 3 u)
                    := by
                intro u hu
                obtain ⟨hau, hu1⟩ := (Finset.mem_filter.mp hu).2
                by_cases huD : u ∈ Dstar
                · exact Finset.mem_biUnion.mpr ⟨⟨u, huD⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hau⟩,
                    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hau⟩)⟩
                · have huI : u ∉ I := fun huI => hind a.1 a.2 u huI hau
                  have hex : ∃ a' ∈ I, G.Adj a' u := ⟨a.1, a.2, hau⟩
                  have hpD : p u ∈ Dstar := hp_mem u huI huD hex
                  have hpadj : G.Adj u (p u) := hp_adj u huI huD hex
                  refine Finset.mem_biUnion.mpr ⟨⟨p u, hpD⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, huI, huD, hau, rfl⟩⟩,
                    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
                      ⟨(G.mem_neighborFinset _ _).mpr hau,
                        (G.mem_neighborFinset _ _).mpr hpadj.symm⟩, hu1⟩)⟩
              calc
                Sa.card ≤ (Nd.biUnion fun d =>
                    (Finset.univ.filter fun u => u = d.1 ∧ G.Adj a.1 u) ∪
                    (G.neighborFinset a.1 ∩ G.neighborFinset d.1).filter
                      (fun u => isUncov1 G 3 u)).card := Finset.card_le_card hSa_sub'
                _ ≤ ∑ d ∈ Nd, ((Finset.univ.filter fun u => u = d.1 ∧ G.Adj a.1 u) ∪
                    (G.neighborFinset a.1 ∩ G.neighborFinset d.1).filter
                      (fun u => isUncov1 G 3 u)).card := Finset.card_biUnion_le
                _ ≤ ∑ _d ∈ Nd, 10 := by
                  refine Finset.sum_le_sum fun d _ => ?_
                  have h1 : (Finset.univ.filter fun u => u = d.1 ∧ G.Adj a.1 u).card ≤ 1 := by
                    calc
                      (Finset.univ.filter fun u => u = d.1 ∧ G.Adj a.1 u).card
                          ≤ ({d.1} : Finset (Fin n)).card := Finset.card_le_card fun u hu => by
                            exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hu).2.1
                      _ = 1 := Finset.card_singleton _
                  have h2 : ((G.neighborFinset a.1 ∩ G.neighborFinset d.1).filter
                      (fun u => isUncov1 G 3 u)).card ≤ 9 := by
                    by_cases hdp1 : isPhase1Dom G 3 d.1
                    · have hemp : (G.neighborFinset a.1 ∩ G.neighborFinset d.1).filter
                          (fun u => isUncov1 G 3 u) = ∅ := by
                        ext u; simp only [Finset.mem_filter, Finset.mem_inter,
                          SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
                        intro ⟨_, hdu⟩ hu1
                        exact hu1.2 d.1 hdu.symm hdp1
                      rw [hemp]; simp
                    · have hlt10 : ¬ 10 ≤ (G.neighborFinset a.1 ∩ G.neighborFinset d.1).card :=
                        fun h => haLight ⟨d.1, d.2, hdp1, h⟩
                      have hle_all := Finset.card_filter_le
                        (G.neighborFinset a.1 ∩ G.neighborFinset d.1) (fun u => isUncov1 G 3 u)
                      omega
                  exact (Finset.card_union_le _ _).trans (by omega)
                _ = 10 * Nd.card := by simp [mul_comm]
            rw [← hNd_card]; omega
          have hsum_ge : 4 * I.card ≤ B.edgeFinset.card := by
            rw [hB_eq]
            calc
              4 * I.card = ∑ _a : I, 4 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
              _ ≤ ∑ a : I, B.degree (Sum.inl a) := Finset.sum_le_sum fun a _ => hdeg_ge a
          omega
        rw [hBi_eq]
        calc
          ∑ i : Fin 6, (Bi i).card ≤ ∑ _i : Fin 6, Dstar.card :=
            Finset.sum_le_sum fun i _ => hpart i
          _ = 6 * Dstar.card := by simp
      omega
    -- Bound 3: `|U2| ≤ 33 * |Dstar|`.
    have hU2 : U2.card ≤ 33 * Dstar.card := by
      have hsub : U2 ⊆ (Dstar.filter fun d => ¬ isPhase1Dom G 3 d ∧ ¬ isPhase2Dom G 3 34 d).biUnion
          fun d => Finset.univ.filter fun u => (u = d ∨ G.Adj d u) ∧ isUncov1 G 3 u := by
        intro u hu
        obtain ⟨hu2, huW⟩ := (Finset.mem_filter.mp hu).2
        have hu1 : isUncov1 G 3 u := ⟨hu2.1, fun w huw => (hu2.2.2 w huw).1⟩
        have huNW : u ∈ closedNbhdSet G W := mem_closedNbhdSet_iff.mpr (Or.inl huW)
        rcases mem_closedNbhdSet_iff.mp ((dominates_iff G).mp hDdom huNW) with huD | ⟨d, hdD, hdu⟩
        · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huD, hu2.1, hu2.2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hu1⟩⟩
        · have ⟨hdp1, hdp2⟩ := hu2.2.2 d hdu.symm
          exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨hdD, hdp1, hdp2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hdu, hu1⟩⟩
      calc
        U2.card ≤ ((Dstar.filter fun d => ¬ isPhase1Dom G 3 d ∧ ¬ isPhase2Dom G 3 34 d).biUnion
            fun d => Finset.univ.filter fun u => (u = d ∨ G.Adj d u) ∧ isUncov1 G 3 u).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ d ∈ Dstar.filter (fun d => ¬ isPhase1Dom G 3 d ∧ ¬ isPhase2Dom G 3 34 d),
            (Finset.univ.filter fun u => (u = d ∨ G.Adj d u) ∧ isUncov1 G 3 u).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ Dstar.filter (fun d => ¬ isPhase1Dom G 3 d ∧ ¬ isPhase2Dom G 3 34 d), 33 := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨_, hdp1, hdp2⟩ := Finset.mem_filter.mp hd
          unfold isPhase2Dom at hdp2
          have hlt : ¬ 34 ≤ (Finset.univ.filter fun u => (u = d ∨ G.Adj d u) ∧
            isUncov1 G 3 u).card :=
            fun h => hdp2 ⟨hdp1, by convert h⟩
          omega
        _ = (Dstar.filter fun d => ¬ isPhase1Dom G 3 d ∧ ¬ isPhase2Dom G 3 34 d).card * 33 := by
          simp
        _ ≤ Dstar.card * 33 := Nat.mul_le_mul_right 33 (Finset.card_filter_le _ _)
        _ = 33 * Dstar.card := mul_comm _ _
    have hout_card : (planarSimpleAlg.outputSet G id ∩ W).ncard ≤
      49 * mds G (closedBallSet G 1 W) := by
      have hcoe : (outW : Set (Fin n)) = planarSimpleAlg.outputSet G id ∩ W := by
        ext v; simp [outW]
      rw [← hcoe, Set.ncard_coe_finset, ← hDcard]
      calc
        outW.card ≤ (Dstar ∪ A1 ∪ A2 ∪ U2).card := Finset.card_le_card hout_sub
        _ ≤ (Dstar ∪ A1 ∪ A2).card + U2.card := Finset.card_union_le _ _
        _ ≤ (Dstar ∪ A1).card + A2.card + U2.card := by
          have := Finset.card_union_le (Dstar ∪ A1) A2; omega
        _ ≤ Dstar.card + A1.card + A2.card + U2.card := by
          have := Finset.card_union_le Dstar A1; omega
        _ ≤ 49 * Dstar.card := by omega
    exact_mod_cast hout_card

/-- **Proposition `prop:uniform_planar`** (`main.tex:383-385`): there is a `4`-uniform
`302`-approximation `LOCAL` algorithm for minimum dominating set in planar graphs with round
complexity `5`. -/
theorem prop_uniform_planar :
    ∃ A : LocalMDSAlg, A.rounds = 5 ∧ IsUniformApprox A planarClass 4 302 :=
  ⟨planarSimpleAlg, planarSimpleAlg_rounds,
    (planarSimpleAlg_isUniformApprox.mono_k (by omega) (by norm_num)).mono_alpha (by norm_num)⟩

/-- **Euler genus-`g` `906`-approximation corollary** (`main.tex:387`): combining
`prop_uniform_planar` (`planarSimpleAlg`), `prop_local_approx_w_errors`, `claim_genus_additivity`,
and `isControlFunction_eulerGenusClass g` yields a constant-round `4`-uniform `906`-approximation
(hence global `906`-approximation) `LOCAL` algorithm for minimum dominating set in Euler genus-`g`
graphs. -/
theorem cor_genus_906 (g : ℕ) :
    ∃ B : LocalMDSAlg, IsUniformApprox B (eulerGenusClass g) 4 906 := by
  by_cases hg : g = 0
  · subst hg
    have h906 : IsUniformApprox planarSimpleAlg planarClass 4 906 :=
      (planarSimpleAlg_isUniformApprox.mono_k (by omega) (by norm_num)).mono_alpha (by norm_num)
    refine ⟨planarSimpleAlg, isUniformApprox_iff.mpr fun G hG id hid => ?_⟩
    have hGp : planarClass.mem _ G :=
      (planarClass.contains_fin_iff G).mp ((planarClass_contains_iff G).mpr
        ((eulerGenusClass_contains_iff G 0).mp (((eulerGenusClass 0).contains_fin_iff G).mpr hG)))
    exact isUniformApprox_iff.mp h906 G hGp id hid
  · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg
    let T := eulerGenusControlFn g (2 * 4 + 2) + max (4 + 1) planarSimpleAlg.rounds
    obtain ⟨B, _, hB, _⟩ := prop_local_approx_w_errors planarSimpleAlg
      isHereditary_planarClass (k := 4) (d := 2) (δ := g * (2 * T + 5) - 1) (α := 49)
      (by omega) (by norm_num)
      (planarSimpleAlg_isUniformApprox.mono_k (by omega) (by norm_num))
      (isControlFunction_eulerGenusClass g)
      (fun G hG c => claim_genus_additivity (T := T) hg1
        ((eulerGenusClass_contains_iff G g).mp (((eulerGenusClass g).contains_fin_iff G).mpr hG)) c)
    exact ⟨B, hB.mono_alpha (by norm_num)⟩

end

end Papers.arxiv_2507_04960
