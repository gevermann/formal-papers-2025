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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula

/-!
# Section 2 Preliminary Lemmas and Inductive Reductions

Formalizes Lemmas 2.1–2.8 (`thm-edge`, `obs-s1k`, `obs-xyz`, `obs-star`, `obs-xy`, `C-edge`,
`obs-k+2`, `delta`) and the Section 3 base-case, minimum-degree, maximum-degree, and `h + k ≤ 4`
inductive reductions from `arxiv:2507.11860`.

## Main declarations

* `planar_ncard_edgeSet_le`, `planar_card_edgeFinset_add_six_le`,
  `card_betweenEdgeFinset_le_two_mul_sub_four` (`thm-edge`).
* `closed_closedNeigh_of_deg_ge`, `connected_induce_closedNeigh`,
  `neigh_degree_le_of_deg_ge`, `induce_neighborSet_star_free_of_deg_ge` (`obs-s1k`).
* `neighborFinset_subset_of_mem_secondNeigh`, `closed_closedNeigh_union_secondNeigh` (`obs-xyz`).
* `secondNeigh_nonempty_of_isPQStar` (`obs-star`).
* `commonNeigh_card_ge_of_adj` (`obs-xy`).
* `ncard_edgeSet_le_of_closed_component` (`C-edge`).
* `ncard_edgeSet_le_of_deg_ge_add_one` (`obs-k+2`).
* `ncard_edgeSet_le_of_vertex_deg_le` (`delta`).
* `ncard_edgeSet_le_targetEdgeBound_of_card_le`,
  `ncard_edgeSet_le_targetEdgeBound_of_low_deg`,
  `ncard_edgeSet_le_targetEdgeBound_of_high_deg`,
  `ncard_edgeSet_le_targetEdgeBound_of_sum_le_four`.
* `natCard_compl_finset`, `ncard_edgeSet_eq_card_edgeFinset`, `le_degree_of_copy`.

## Source correspondence

* `quasi-DS-submit.tex` Section 2 (Lemmas `thm-edge`, `obs-s1k`,
  `obs-xyz`, `obs-star`, `obs-xy`, `C-edge`, `obs-k+2`, `delta`) and Section 3 lines 295, 374–378.

## Formalization Notes

* `C-edge` (`ncard_edgeSet_le_of_closed_component`): requires `3 ≤ C.card` for `thm-edge`.
* `obs-xyz` (`neighborFinset_subset_of_mem_secondNeigh`): requires `1 ≤ h` (standing paper range).
* `obs-xy` (`commonNeigh_card_ge_of_adj`): repairs source typo `q ≥ d(y)` to `d(y) = q`.
* `obs-k+2` (`ncard_edgeSet_le_of_deg_ge_add_one`): keeps sharp `(h + 2) / 2 * d(x)` from (1).
-/

public section

namespace Papers.arxiv_2507_11860

open SimpleGraph Finset

section Auxiliary

lemma natCard_compl_finset {V : Type*} [Fintype V] (S : Finset V) :
    Nat.card ↥((S : Set V)ᶜ) = Fintype.card V - S.card := by
  classical
  have hcoe : ((Sᶜ : Finset V) : Set V) = (S : Set V)ᶜ := by ext x; simp
  rw [Nat.card_coe_set_eq, ← hcoe, Set.ncard_coe_finset, Finset.card_compl]

lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

lemma le_degree_of_copy {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (f : Copy H G) (w : W) :
    H.degree w ≤ G.degree (f w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
  rw [Finset.mem_coe, mem_neighborFinset] at hu ⊢
  exact f.toHom.map_adj hu

end Auxiliary

section PlanarEdgeBounds

private lemma cliqueFree_three_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hb : G.IsBipartite) : G.CliqueFree 3 := by
  classical
  obtain ⟨c, hc⟩ := hb
  intro s hs
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : (c a : ℕ) ≠ (c b : ℕ) := Fin.val_ne_of_ne (hc (hs.1 (by simp) (by simp) hab))
  have h2 : (c a : ℕ) ≠ (c d : ℕ) := Fin.val_ne_of_ne (hc (hs.1 (by simp) (by simp) had))
  have h3 : (c b : ℕ) ≠ (c d : ℕ) := Fin.val_ne_of_ne (hc (hs.1 (by simp) (by simp) hbd))
  have ha : (c a : ℕ) < 2 := (c a).isLt
  have hb' : (c b : ℕ) < 2 := (c b).isLt
  have hd : (c d : ℕ) < 2 := (c d).isLt
  omega

/-- **Lemma 2.1 (`thm-edge`)**: a finite topologically planar simple graph on `n ≥ 3` vertices
satisfies `e(G) ≤ 3n - 6`, and if it is bipartite, `e(G) ≤ 2n - 4`. -/
theorem planar_ncard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) (hn : 3 ≤ Nat.card V) :
    G.edgeSet.ncard + 6 ≤ 3 * Nat.card V ∧
      (G.IsBipartite → G.edgeSet.ncard + 4 ≤ 2 * Nat.card V) := by
  have hb := hpl.euler_edge_bounds
  exact ⟨hb.1 hn, fun hbip ↦ hb.2 hn (cliqueFree_three_of_isBipartite hbip)⟩

/-- `Finset`-card form of Euler's `3n - 6` planar edge bound (`thm-edge`). -/
theorem planar_card_edgeFinset_add_six_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hn : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  rw [← ncard_edgeSet_eq_card_edgeFinset, ← Nat.card_eq_fintype_card]
  exact (planar_ncard_edgeSet_le hpl (by simpa only [Nat.card_eq_fintype_card] using hn)).1

/-- Bipartite Euler bound (`thm-edge`) applied to cross-edges between disjoint `A, B : Finset V`
with `|A| + |B| ≥ 3`. -/
theorem card_betweenEdgeFinset_le_two_mul_sub_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {A B : Finset V} (hdisj : Disjoint A B) (hcard : 3 ≤ A.card + B.card) :
    (betweenEdgeFinset G A B).card + 4 ≤ 2 * (A.card + B.card) := by
  classical
  let H : SimpleGraph V := G.between (A : Set V) (B : Set V)
  let U : Set V := ((A ∪ B : Finset V) : Set V)
  let HU : SimpleGraph U := H.induce U
  have hH_pl : HU.IsTopologicallyPlanar :=
    (hpl.mono between_le).induce U
  have hH_bip : HU.IsBipartite := by
    have hb0 : H.IsBipartite := between_isBipartite (Finset.disjoint_coe.mpr hdisj)
    obtain ⟨c, hc⟩ := hb0
    exact ⟨fun u ↦ c u.1, fun {u v} huv ↦ hc huv⟩
  have hU_card : Nat.card U = A.card + B.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
  have hHU_bd : HU.edgeSet.ncard + 4 ≤ 2 * (A.card + B.card) := by
    have hb := (planar_ncard_edgeSet_le hH_pl (by rw [hU_card]; exact hcard)).2 hH_bip
    rwa [hU_card] at hb
  have h_edge_eq : HU.edgeSet.ncard = (betweenEdgeFinset G A B).card := by
    let f : HU.edgeSet → Sym2 V := fun e ↦ e.1.map Subtype.val
    have hf_inj : Function.Injective f := fun e₁ e₂ h ↦ by
      ext1
      exact Sym2.map.injective Subtype.val_injective h
    have hrange : Set.range f = (betweenEdgeFinset G A B : Set (Sym2 V)) := by
      ext e
      simp only [Set.mem_range, Finset.mem_coe, mem_betweenEdgeFinset, mem_edgeFinset]
      constructor
      · rintro ⟨⟨e', he'⟩, rfl⟩
        induction e' using Sym2.ind with | _ a b =>
        obtain ⟨hadj, ⟨haA, hbB⟩ | ⟨haB, hbA⟩⟩ := (between_adj).mp he'
        · exact ⟨hadj, a.1, haA, b.1, hbB, rfl⟩
        · exact ⟨hadj, b.1, hbA, a.1, haB, Sym2.eq_swap⟩
      · rintro ⟨hadj, a, haA, b, hbB, rfl⟩
        have haU : a ∈ U := Finset.mem_coe.mpr (Finset.mem_union_left B haA)
        have hbU : b ∈ U := Finset.mem_coe.mpr (Finset.mem_union_right A hbB)
        refine ⟨⟨s(⟨a, haU⟩, ⟨b, hbU⟩), ?_⟩, rfl⟩
        exact (between_adj).mpr ⟨hadj, Or.inl ⟨haA, hbB⟩⟩
    calc
      HU.edgeSet.ncard = Nat.card HU.edgeSet := (Nat.card_coe_set_eq _).symm
      _ = Nat.card (Set.range f) := (Nat.card_range_of_injective hf_inj).symm
      _ = (Set.range f).ncard := Nat.card_coe_set_eq _
      _ = (betweenEdgeFinset G A B).card := by rw [hrange, Set.ncard_coe_finset]
  rwa [← h_edge_eq]

end PlanarEdgeBounds

section LocalStructure

/-- **Lemma 2.2 (`obs-s1k`, part 1)**: if `G` is $W_{h,k}$-free with `δ(G) ≥ h + 1` and
`d(x) ≥ h + k + 1`, then `N[x]` is closed under adjacency (so `G[N[x]]` is a component of `G`). -/
theorem closed_closedNeigh_of_deg_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hfree : (quasiDoubleStar h k).Free G) (hmin : ∀ v, h + 1 ≤ G.degree v)
    {x : V} (hx : h + k + 1 ≤ G.degree x) :
    ∀ u ∈ closedNeighFinset G x, ∀ v, G.Adj u v → v ∈ closedNeighFinset G x := by
  intro u hu v huv
  by_contra hv_not
  rw [mem_closedNeighFinset] at hu hv_not
  rcases hu with rfl | hxu
  · exact hv_not (Or.inr huv)
  · have hvx : v ≠ x := fun hEq ↦ hv_not (Or.inl hEq)
    have hnxv : ¬ G.Adj x v := fun hadj ↦ hv_not (Or.inr hadj)
    let Ycand : Finset V := G.neighborFinset v \ {u}
    have hY_card : h ≤ Ycand.card := by
      have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_mem),
        Finset.card_singleton, card_neighborFinset_eq_degree]
      have := hmin v
      omega
    obtain ⟨Y, hYsub, hYeq⟩ := Finset.exists_subset_card_eq hY_card
    let R : Finset V := (G.neighborFinset x \ Y) \ {u}
    have hR_card : k ≤ R.card := by
      have h1 : G.degree x ≤ (G.neighborFinset x \ Y).card + Y.card := by
        rw [← card_neighborFinset_eq_degree,
          ← Finset.card_sdiff_add_card_inter (G.neighborFinset x) Y]
        have hle := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset x ∩ Y ⊆ Y)
        omega
      have h2 : (G.neighborFinset x \ Y).card ≤ R.card + 1 := by
        dsimp [R]
        rw [← Finset.card_sdiff_add_card_inter (G.neighborFinset x \ Y) {u}]
        have hle := Finset.card_le_card
          (Finset.inter_subset_right : (G.neighborFinset x \ Y) ∩ {u} ⊆ {u})
        rw [Finset.card_singleton] at hle
        omega
      omega
    have hY_sub_v : Y ⊆ G.neighborFinset v := hYsub.trans Finset.sdiff_subset
    have hR_sub_x : R ⊆ G.neighborFinset x :=
      Finset.sdiff_subset.trans Finset.sdiff_subset
    have huY : u ∉ Y := fun hm ↦ (Finset.mem_sdiff.mp (hYsub hm)).2 (Finset.mem_singleton_self u)
    have hxY : x ∉ Y := fun hm ↦ by
      have hvx' := (mem_neighborFinset G v x).mp (hY_sub_v hm)
      exact hnxv hvx'.symm
    have hvR : v ∉ R := fun hm ↦ hnxv ((mem_neighborFinset G x v).mp (hR_sub_x hm))
    have huR : u ∉ R := fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self u)
    have hYR : Disjoint Y R := by
      rw [Finset.disjoint_left]
      intro w hwY hwR
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwR).1).2 hwY
    exact (quasiDoubleStar_not_free_of_parts huv.symm hxu.symm hvx hY_sub_v hR_sub_x
      hYeq.ge hR_card huY hxY hvR huR hYR) hfree

/-- The closed neighborhood `G[N[x]]` is always connected. -/
theorem connected_induce_closedNeigh {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (G.induce (closedNeighFinset G x : Set V)).Connected := by
  have hx_mem : x ∈ (closedNeighFinset G x : Set V) :=
    Finset.mem_coe.mpr ((mem_closedNeighFinset G).mpr (Or.inl rfl))
  refine @Connected.mk _ (G.induce (closedNeighFinset G x : Set V)) (fun u v ↦ ?_) ⟨⟨x, hx_mem⟩⟩
  have hreach : ∀ w : ↥(closedNeighFinset G x : Set V),
      (G.induce (closedNeighFinset G x : Set V)).Reachable w ⟨x, hx_mem⟩ := by
    rintro ⟨a, ha⟩
    have ha' := (mem_closedNeighFinset G).mp (Finset.mem_coe.mp ha)
    rcases ha' with rfl | hxa
    · exact Reachable.refl _
    · exact Adj.reachable hxa.symm
  exact (hreach u).trans (hreach v).symm

/-- **Lemma 2.2 (`obs-s1k`, part 2, degree bound)**: if `G` is $W_{h,k}$-free and
`d(x) ≥ h + k + 2`, then every `u ∈ N(x)` has at most `h` neighbors inside `N(x)`. -/
theorem neigh_degree_le_of_deg_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hfree : (quasiDoubleStar h k).Free G) {x : V} (hx : h + k + 2 ≤ G.degree x) :
    ∀ u ∈ G.neighborFinset x, (G.neighborFinset u ∩ G.neighborFinset x).card ≤ h := by
  intro u hu
  by_contra hlt
  have hcard : h + 1 ≤ (G.neighborFinset u ∩ G.neighborFinset x).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hvS⟩ := hS_ne
  let L : Finset V := S.erase v
  have hL_card : L.card = h := by
    rw [Finset.card_erase_of_mem hvS, hScard]
    omega
  have hL_sub_u : L ⊆ G.neighborFinset u := fun w hw ↦
    (Finset.mem_inter.mp (hSsub (Finset.erase_subset v S hw))).1
  let R : Finset V := (G.neighborFinset x \ insert u S)
  have hR_card : k ≤ R.card := by
    have h_card_ins : (insert u S).card ≤ h + 2 := by
      have : (insert u S).card ≤ S.card + 1 := Finset.card_insert_le u S
      omega
    have hle : G.degree x ≤ R.card + (insert u S).card := by
      dsimp [R]
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_sdiff_add_card_inter (G.neighborFinset x) (insert u S)]
      have hinter := Finset.card_le_card
        (Finset.inter_subset_right : G.neighborFinset x ∩ insert u S ⊆ insert u S)
      omega
    omega
  have huv : G.Adj u v := (mem_neighborFinset G u v).mp (Finset.mem_inter.mp (hSsub hvS)).1
  have hvx : G.Adj v x := ((mem_neighborFinset G x v).mp (Finset.mem_inter.mp (hSsub hvS)).2).symm
  have hxu : G.Adj x u := (mem_neighborFinset G x u).mp hu
  have hux : u ≠ x := hxu.ne.symm
  have hR_sub_x : R ⊆ G.neighborFinset x := Finset.sdiff_subset
  have hvL : v ∉ L := Finset.notMem_erase v S
  have hxL : x ∉ L := fun hm ↦ by
    have hmem : x ∈ G.neighborFinset x :=
      (Finset.mem_inter.mp (hSsub (Finset.erase_subset v S hm))).2
    exact G.loopless.irrefl x ((mem_neighborFinset G x x).mp hmem)
  have huR : u ∉ R := fun hm ↦
    (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self u S)
  have hvR : v ∉ R := fun hm ↦
    (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_of_mem hvS)
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_insert_of_mem (Finset.erase_subset v S hwL))
  exact (quasiDoubleStar_not_free_of_parts huv hvx hux hL_sub_u hR_sub_x hL_card.ge hR_card
    hvL hxL huR hvR hLR) hfree

/-- **Lemma 2.2 (`obs-s1k`, part 2, `K_{1, h+1}`-freeness)**: if `G` is $W_{h,k}$-free and
`d(x) ≥ h + k + 2`, then `G[N(x)]` contains no copy of $K_{1, h+1}$. -/
theorem induce_neighborSet_star_free_of_deg_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hfree : (quasiDoubleStar h k).Free G) {x : V} (hx : h + k + 2 ≤ G.degree x) :
    (completeBipartiteGraph Unit (Fin (h + 1))).Free (G.induce (G.neighborSet x)) := by
  classical
  intro ⟨f⟩
  let u : V := (f (Sum.inl ())).1
  have hu : u ∈ G.neighborFinset x := (mem_neighborFinset G x u).mpr (f (Sum.inl ())).2
  let img : Finset V := Finset.univ.map ⟨fun i : Fin (h + 1) ↦ (f (Sum.inr i)).1, fun i j hij ↦ by
    have heq := f.injective (Subtype.ext hij)
    exact Sum.inr.inj heq⟩
  have himg_sub : img ⊆ G.neighborFinset u ∩ G.neighborFinset x := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩
    refine Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G u _).mpr ?_, (mem_neighborFinset G x _).mpr ?_⟩
    · exact f.toHom.map_adj (by simp)
    · exact (f (Sum.inr i)).2
  have himg_card : img.card = h + 1 := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hle := (Finset.card_le_card himg_sub).trans (neigh_degree_le_of_deg_ge hfree hx u hu)
  omega

/-- **Lemma 2.3 (`obs-xyz`, part 1)**: if `1 ≤ h`, `G` is $W_{h,k}$-free with `δ(G) ≥ h + 1`,
`d(x) ≥ h + k`, and `y ∈ N₂(x)`, then `N(y) ⊆ N(x)`. -/
theorem neighborFinset_subset_of_mem_secondNeigh {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ} (hh : 1 ≤ h)
    (hfree : (quasiDoubleStar h k).Free G) (hmin : ∀ v, h + 1 ≤ G.degree v)
    {x : V} (hx : h + k ≤ G.degree x) {y : V} (hy : y ∈ secondNeighFinset G x) :
    G.neighborFinset y ⊆ G.neighborFinset x := by
  classical
  intro y₁ hy₁
  by_contra hy₁_not
  have hy_mem := (mem_secondNeighFinset_iff G).mp hy
  obtain ⟨hyx, hnxy, x₁, hxx₁, hx₁y⟩ := hy_mem
  have hy₁_ne_x₁ : y₁ ≠ x₁ := by
    rintro rfl
    exact hy₁_not ((mem_neighborFinset G x y₁).mpr hxx₁)
  let Yrest : Finset V := G.neighborFinset y \ {x₁, y₁}
  have hYrest_card : h - 1 ≤ Yrest.card := by
    have h_sub : {x₁, y₁} ⊆ G.neighborFinset y := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hw_eq | hw_mem
      · rw [hw_eq]
        exact (mem_neighborFinset G y x₁).mpr hx₁y.symm
      · rw [Finset.mem_singleton.mp hw_mem]
        exact hy₁
    rw [Finset.card_sdiff_of_subset h_sub, Finset.card_pair hy₁_ne_x₁.symm,
      card_neighborFinset_eq_degree]
    have := hmin y
    omega
  obtain ⟨Y₀, hY₀sub, hY₀card⟩ := Finset.exists_subset_card_eq hYrest_card
  let L : Finset V := insert y₁ Y₀
  have hy₁_not_Y₀ : y₁ ∉ Y₀ := fun hm ↦
    (Finset.mem_sdiff.mp (hY₀sub hm)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁))
  have hL_card : L.card = h := by
    rw [Finset.card_insert_of_notMem hy₁_not_Y₀, hY₀card]
    omega
  have hL_sub_y : L ⊆ G.neighborFinset y := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hy₁
    · exact (Finset.mem_sdiff.mp (hY₀sub hw)).1
  let R : Finset V := (G.neighborFinset x \ L) \ {x₁}
  have hR_card : k ≤ R.card := by
    have h_inter_le : (G.neighborFinset x ∩ L).card ≤ h - 1 := by
      have h_sub : G.neighborFinset x ∩ L ⊆ Y₀ := by
        intro w hw
        rw [Finset.mem_inter] at hw
        rcases Finset.mem_insert.mp hw.2 with rfl | hw₀
        · exact absurd hw.1 hy₁_not
        · exact hw₀
      exact (Finset.card_le_card h_sub).trans hY₀card.le
    have h1 : (G.neighborFinset x \ L).card + (G.neighborFinset x ∩ L).card =
        (G.neighborFinset x).card := Finset.card_sdiff_add_card_inter _ _
    have hx₁_mem : x₁ ∈ G.neighborFinset x \ L := by
      refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G x x₁).mpr hxx₁, fun hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with heq | hm₀
      · exact hy₁_ne_x₁ heq.symm
      · exact (Finset.mem_sdiff.mp (hY₀sub hm₀)).2 (Finset.mem_insert_self x₁ {y₁})
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx₁_mem),
      Finset.card_singleton]
    rw [card_neighborFinset_eq_degree] at h1
    omega
  have hR_sub_x : R ⊆ G.neighborFinset x :=
    Finset.sdiff_subset.trans Finset.sdiff_subset
  have hx₁L : x₁ ∉ L := fun hm ↦ by
    rcases Finset.mem_insert.mp hm with heq | hm₀
    · exact hy₁_ne_x₁ heq.symm
    · exact (Finset.mem_sdiff.mp (hY₀sub hm₀)).2 (Finset.mem_insert_self x₁ {y₁})
  have hxL : x ∉ L := fun hm ↦ by
    have hadj := (mem_neighborFinset G y x).mp (hL_sub_y hm)
    exact hnxy hadj.symm
  have hyR : y ∉ R := fun hm ↦ hnxy ((mem_neighborFinset G x y).mp (hR_sub_x hm))
  have hx₁R : x₁ ∉ R := fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self x₁)
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwR).1).2 hwL
  exact (quasiDoubleStar_not_free_of_parts hx₁y.symm hxx₁.symm hyx hL_sub_y hR_sub_x hL_card.ge
    hR_card hx₁L hxL hyR hx₁R hLR) hfree

/-- **Lemma 2.3 (`obs-xyz`, part 2)**: under the same hypotheses, `N[x] ∪ N₂(x)` is closed under
adjacency (so `G[N[x] ∪ N₂(x)]` is a component of `G`). -/
theorem closed_closedNeigh_union_secondNeigh {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ} (hh : 1 ≤ h)
    (hfree : (quasiDoubleStar h k).Free G) (hmin : ∀ v, h + 1 ≤ G.degree v)
    {x : V} (hx : h + k ≤ G.degree x) :
    ∀ u ∈ closedNeighFinset G x ∪ secondNeighFinset G x,
      ∀ v, G.Adj u v → v ∈ closedNeighFinset G x ∪ secondNeighFinset G x := by
  intro u hu v huv
  rcases Finset.mem_union.mp hu with hu1 | hu2
  · rw [mem_closedNeighFinset] at hu1
    rcases hu1 with rfl | hxu
    · exact Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inr huv))
    · by_cases hvx : v = x
      · exact Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inl hvx))
      · by_cases hxv : G.Adj x v
        · exact Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr (Or.inr hxv))
        · exact Finset.mem_union_right _
            ((mem_secondNeighFinset_iff G).mpr ⟨hvx, hxv, u, hxu, huv⟩)
  · have hsub := neighborFinset_subset_of_mem_secondNeigh hh hfree hmin hx hu2
    exact Finset.mem_union_left _ ((mem_closedNeighFinset G).mpr
      (Or.inr ((mem_neighborFinset G x v).mp (hsub ((mem_neighborFinset G u v).mpr huv)))))

/-- **Lemma 2.4 (`obs-star`)**: for `h + k ≥ 5`, if a planar graph `G` contains an
`(h + k)`-`(h + k - 1)` star with center `x`, then `N₂(x)` is nonempty. -/
theorem secondNeigh_nonempty_of_isPQStar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ} (hhk : 5 ≤ h + k)
    (hpl : G.IsTopologicallyPlanar) {x : V}
    (hstar : IsPQStar G x (h + k) (h + k - 1)) :
    (secondNeighFinset G x).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hS_closed : ∀ u ∈ closedNeighFinset G x, ∀ v, G.Adj u v → v ∈ closedNeighFinset G x := by
    intro u hu v huv
    rw [mem_closedNeighFinset] at hu
    rcases hu with rfl | hxu
    · exact (mem_closedNeighFinset G).mpr (Or.inr huv)
    · by_contra hv_not
      rw [mem_closedNeighFinset] at hv_not
      push Not at hv_not
      have hv2 : v ∈ secondNeighFinset G x :=
        (mem_secondNeighFinset_iff G).mpr ⟨hv_not.1, hv_not.2, u, hxu, huv⟩
      rw [hempty] at hv2
      exact Finset.notMem_empty v hv2
  let C : Finset V := closedNeighFinset G x
  have hC_card : C.card = h + k + 1 := by
    dsimp [C]
    rw [card_closedNeighFinset, hstar.1]
  have hsum : ∑ u ∈ C, G.degree u = (h + k) * (h + k) := by
    have hsplit : ∑ u ∈ C, G.degree u =
        G.degree x + ∑ u ∈ G.neighborFinset x, G.degree u := by
      dsimp [C]
      rw [closedNeighFinset_def, Finset.sum_insert (by simp [mem_neighborFinset])]
    have hneigh_sum : ∑ u ∈ G.neighborFinset x, G.degree u = (h + k) * (h + k - 1) := by
      rw [Finset.sum_congr rfl (fun u hu ↦ hstar.2 u hu), Finset.sum_const,
        card_neighborFinset_eq_degree, hstar.1, smul_eq_mul]
    rw [hsplit, hstar.1, hneigh_sum]
    have hk1 : 1 ≤ h + k := by omega
    calc h + k + (h + k) * (h + k - 1)
        = (h + k) * 1 + (h + k) * (h + k - 1) := by ring
      _ = (h + k) * (1 + (h + k - 1)) := by rw [Nat.mul_add]
      _ = (h + k) * (h + k) := by rw [Nat.add_sub_cancel' hk1]
  have he : 2 * (betweenEdgeFinset G C C).card = (h + k) * (h + k) := by
    have hpart := two_mul_card_betweenEdgeFinset_self_add_compl G C
    have hcross_empty : betweenEdgeFinset G C Cᶜ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
      rw [mem_edgeFinset, mem_edgeSet] at heG
      exact (Finset.mem_compl.mp hv) (hS_closed u hu v heG)
    rw [hcross_empty, Finset.card_empty, add_zero, hsum] at hpart
    exact hpart
  have heven : Even (h + k) := by
    have h2 : 2 ∣ (h + k) * (h + k) := ⟨(betweenEdgeFinset G C C).card, by omega⟩
    exact Nat.even_iff.mpr (by
      have := Nat.Prime.dvd_mul Nat.prime_two |>.mp h2
      rcases this with hd | hd <;> exact Nat.dvd_iff_mod_eq_zero.mp hd)
  have hge6 : 6 ≤ h + k := by
    obtain ⟨m, hm⟩ := heven
    omega
  have hHC_pl : (G.induce (C : Set V)).IsTopologicallyPlanar := hpl.induce (C : Set V)
  have hHC_card : Nat.card (C : Set V) = h + k + 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hC_card]
  have hEuler := (planar_ncard_edgeSet_le hHC_pl (by omega)).1
  rw [hHC_card, ncard_induce_edgeSet_eq] at hEuler
  nlinarith

/-- **Lemma 2.5 (`obs-xy`)**: if `G` is $W_{h,k}$-free, `xy ∈ E(G)` with `d(x) ≥ k + 2`, and
`N(x) ∩ N(y) ≠ ∅`, then `|N(x) ∩ N(y)| ≥ d(y) - h`. -/
theorem commonNeigh_card_ge_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hfree : (quasiDoubleStar h k).Free G) {x y : V} (hxy : G.Adj x y)
    (hx : k + 2 ≤ G.degree x) (hcomm : (commonNeigh G x y).Nonempty) :
    G.degree y - h ≤ (commonNeigh G x y).card := by
  by_contra hlt
  have hL_card : h ≤ (rightPrivateNeigh G x y).card := by
    have hr := rightPrivateNeigh_card_eq G hxy
    omega
  obtain ⟨x₁, hx₁⟩ := hcomm
  rw [mem_commonNeigh] at hx₁
  have hx₁y : x₁ ≠ y := hx₁.2.symm.ne
  let R : Finset V := (G.neighborFinset x).erase y |>.erase x₁
  have hR_card : k ≤ R.card := by
    have hy_mem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    have hx₁_mem : x₁ ∈ (G.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨hx₁y, (mem_neighborFinset G x x₁).mpr hx₁.1⟩
    rw [Finset.card_erase_of_mem hx₁_mem, Finset.card_erase_of_mem hy_mem,
      card_neighborFinset_eq_degree]
    omega
  have hL_sub_y : rightPrivateNeigh G x y ⊆ G.neighborFinset y := by
    intro v hv
    exact (mem_neighborFinset G y v).mpr ((mem_rightPrivateNeigh G).mp hv).1
  have hR_sub_x : R ⊆ G.neighborFinset x :=
    (Finset.erase_subset x₁ _).trans (Finset.erase_subset y _)
  have hx₁L : x₁ ∉ rightPrivateNeigh G x y := fun hm ↦
    ((mem_rightPrivateNeigh G).mp hm).2.2 hx₁.1
  have hxL : x ∉ rightPrivateNeigh G x y := fun hm ↦
    ((mem_rightPrivateNeigh G).mp hm).2.1 rfl
  have hyR : y ∉ R := fun hm ↦
    Finset.notMem_erase y (G.neighborFinset x) (Finset.erase_subset x₁ _ hm)
  have hx₁R : x₁ ∉ R := Finset.notMem_erase x₁ _
  have hLR : Disjoint (rightPrivateNeigh G x y) R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    have hvx := (mem_neighborFinset G x v).mp (hR_sub_x hvR)
    exact ((mem_rightPrivateNeigh G).mp hvL).2.2 hvx
  exact (quasiDoubleStar_not_free_of_parts hx₁.2 hx₁.1.symm hxy.ne.symm hL_sub_y hR_sub_x
    hL_card hR_card hx₁L hxL hyR hx₁R hLR) hfree

end LocalStructure

section EdgeCountingReductions

/-- **Lemma 2.6 (`C-edge`, repaired with `3 ≤ C.card`)**: if `C` is closed under adjacency in a
planar graph `G` with `3 ≤ |C| ≤ 6 / (3 - τ)` (`τ < 3`) and `e(G - C) ≤ τ(n - |C|)`, then
`e(G) ≤ τ n`. -/
theorem ncard_edgeSet_le_of_closed_component {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) {C : Finset V}
    (hclosed : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C) (hC3 : 3 ≤ C.card) {τ : ℝ} (hτ : τ < 3)
    (hrest : ((G.induce ((C : Set V)ᶜ)).edgeSet.ncard : ℝ) ≤
      τ * ((Fintype.card V - C.card : ℕ) : ℝ))
    (hCbd : (C.card : ℝ) ≤ 6 / (3 - τ)) :
    (G.edgeSet.ncard : ℝ) ≤ τ * (Fintype.card V : ℝ) := by
  have hsplit := ncard_edgeSet_eq_induce_add_compl_of_closed G hclosed
  have hC_pl : (G.induce (C : Set V)).IsTopologicallyPlanar := hpl.induce (C : Set V)
  have hC_card : Nat.card (C : Set V) = C.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hEuler := (planar_ncard_edgeSet_le hC_pl (by omega)).1
  rw [hC_card] at hEuler
  have hEuler_r : ((G.induce (C : Set V)).edgeSet.ncard : ℝ) + 6 ≤ 3 * (C.card : ℝ) := by
    exact_mod_cast hEuler
  have hC_real : ((G.induce (C : Set V)).edgeSet.ncard : ℝ) ≤ 3 * (C.card : ℝ) - 6 := by
    linarith
  have hCV : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have hsub_cast : ((Fintype.card V - C.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (C.card : ℝ) := by
    rw [Nat.cast_sub hCV]
  have hτ_pos : 0 < 3 - τ := by linarith
  have hC_mul : (3 - τ) * (C.card : ℝ) ≤ 6 := by
    rwa [le_div_iff₀' hτ_pos] at hCbd
  have hsplit_r : (G.edgeSet.ncard : ℝ) =
      ((G.induce (C : Set V)).edgeSet.ncard : ℝ) +
        ((G.induce ((C : Set V)ᶜ)).edgeSet.ncard : ℝ) := by
    exact_mod_cast hsplit
  rw [hsub_cast] at hrest
  linarith

/-- **Lemma 2.7 (`obs-k+2`)**: if `1 ≤ h ≤ 2 ≤ k`, `G` is planar $W_{h,k}$-free with
`δ(G) ≥ h + 1`, `d(x) ≥ h + k + 1`, and `e(G - N[x]) ≤ 3(h+k)/(h+k+2) * (n - d(x) - 1)`, then
`e(G) ≤ 3(h+k)/(h+k+2) * n`. -/
theorem ncard_edgeSet_le_of_deg_ge_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin : ∀ v, h + 1 ≤ G.degree v) {x : V} (hx : h + k + 1 ≤ G.degree x)
    (hrest : ((G.induce ((closedNeighFinset G x : Finset V) : Set V)ᶜ).edgeSet.ncard : ℝ) ≤
      (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) *
        ((Fintype.card V - (G.degree x + 1) : ℕ) : ℝ)) :
    (G.edgeSet.ncard : ℝ) ≤
      (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (Fintype.card V : ℝ) := by
  let S : Finset V := closedNeighFinset G x
  have hS_closed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S :=
    closed_closedNeigh_of_deg_ge hfree hmin hx
  have hS_card : S.card = G.degree x + 1 := card_closedNeighFinset G x
  set τ : ℝ := 3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)
  have hdenom : (0 : ℝ) < ((h + k + 2 : ℕ) : ℝ) := by positivity
  have hτ_lt : τ < 3 := by
    dsimp [τ]
    rw [div_lt_iff₀ hdenom]
    have hlt_nat : 3 * (h + k) < 3 * (h + k + 2) := by omega
    exact_mod_cast hlt_nat
  by_cases hx_eq : G.degree x = h + k + 1
  · have hC3 : 3 ≤ S.card := by omega
    have hCbd : (S.card : ℝ) ≤ 6 / (3 - τ) := by
      have hS_eq : S.card = h + k + 2 := by omega
      rw [hS_eq]
      dsimp [τ]
      have h3m : 3 - 3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ) =
          6 / ((h + k + 2 : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      rw [h3m, div_div_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
      linarith
    rw [← hS_card] at hrest
    exact ncard_edgeSet_le_of_closed_component hpl hS_closed hC3 hτ_lt hrest hCbd
  · have hx_ge : h + k + 2 ≤ G.degree x := by omega
    have hneigh_bd := neigh_degree_le_of_deg_ge hfree hx_ge
    have hdeg_sum : ∑ u ∈ S, G.degree u ≤ (h + 2) * G.degree x := by
      have hx_not : x ∉ G.neighborFinset x := by simp [mem_neighborFinset]
      have hsplit : ∑ u ∈ S, G.degree u = G.degree x + ∑ u ∈ G.neighborFinset x, G.degree u := by
        dsimp [S]
        rw [closedNeighFinset_def, Finset.sum_insert hx_not]
      have h_each : ∀ u ∈ G.neighborFinset x, G.degree u ≤ h + 1 := by
        intro u hu
        have hpart : G.degree u =
            (G.neighborFinset u ∩ G.neighborFinset x).card +
              (G.neighborFinset u ∩ (G.neighborFinset x)ᶜ).card := by
          rw [← card_neighborFinset_eq_degree]
          have hdisj : Disjoint (G.neighborFinset u ∩ G.neighborFinset x)
              (G.neighborFinset u ∩ (G.neighborFinset x)ᶜ) :=
            Finset.disjoint_left.mpr fun v hv1 hv2 ↦
              (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext v
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          tauto
        have hcompl_sub : G.neighborFinset u ∩ (G.neighborFinset x)ᶜ ⊆ {x} := by
          intro v hv
          rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl, mem_neighborFinset] at hv
          have hvS : v ∈ S := hS_closed u (Finset.mem_insert_of_mem hu) v hv.1
          rw [mem_closedNeighFinset] at hvS
          rcases hvS with rfl | hxv
          · exact Finset.mem_singleton_self v
          · exact False.elim (hv.2 hxv)
        have h1 := hneigh_bd u hu
        have h2 : (G.neighborFinset u ∩ (G.neighborFinset x)ᶜ).card ≤ 1 :=
          (Finset.card_le_card hcompl_sub).trans (Finset.card_singleton x).le
        omega
      have hsum_le : ∑ u ∈ G.neighborFinset x, G.degree u ≤
          ∑ _u ∈ G.neighborFinset x, (h + 1) := Finset.sum_le_sum h_each
      rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at hsum_le
      nlinarith
    have hS_edges_2 : 2 * (G.induce (S : Set V)).edgeSet.ncard ≤ (h + 2) * G.degree x := by
      have hcross_empty : betweenEdgeFinset G S Sᶜ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
        rw [mem_edgeFinset, mem_edgeSet] at heG
        exact (Finset.mem_compl.mp hv) (hS_closed u hu v heG)
      have h2 := two_mul_card_betweenEdgeFinset_self_add_compl G S
      rw [hcross_empty, Finset.card_empty, add_zero, ← ncard_induce_edgeSet_eq] at h2
      omega
    have hS_edges_r : ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
        ((h + 2 : ℕ) : ℝ) / 2 * (G.degree x : ℝ) := by
      have h2r : 2 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
          ((h + 2 : ℕ) : ℝ) * (G.degree x : ℝ) := by exact_mod_cast hS_edges_2
      linarith
    have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have h_sub_cast : ((Fintype.card V - (G.degree x + 1) : ℕ) : ℝ) =
        (Fintype.card V : ℝ) - ((G.degree x : ℝ) + 1) := by
      rw [← hS_card, Nat.cast_sub hS_le_V, hS_card]
      push_cast
      ring
    have hsplit : (G.edgeSet.ncard : ℝ) =
        ((G.induce (S : Set V)).edgeSet.ncard : ℝ) +
          ((G.induce ((S : Set V)ᶜ)).edgeSet.ncard : ℝ) := by
      exact_mod_cast ncard_edgeSet_eq_induce_add_compl_of_closed G hS_closed
    have h_diff : ((h + 2 : ℕ) : ℝ) / 2 * (G.degree x : ℝ) ≤ τ * ((G.degree x : ℝ) + 1) := by
      have h_nat : (h + 2) * G.degree x * (h + k + 2) ≤
          2 * (3 * (h + k) * (G.degree x + 1)) := by
        rcases (by omega : h = 1 ∨ h = 2) with rfl | rfl <;> nlinarith
      have h_real : (((h + 2 : ℕ) : ℝ) * (G.degree x : ℝ)) * ((h + k + 2 : ℕ) : ℝ) ≤
          2 * ((3 * ((h + k : ℕ) : ℝ)) * ((G.degree x : ℝ) + 1)) := by
        exact_mod_cast h_nat
      dsimp [τ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hdenom]
      linarith
    rw [h_sub_cast] at hrest
    linarith

/-- **Lemma 2.8 (`delta`)**: if `d(x) ≤ σ` and `e(G - x) ≤ σ (n - 1)`, then `e(G) ≤ σ n`. -/
theorem ncard_edgeSet_le_of_vertex_deg_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V} {σ : ℝ} (hx : (G.degree x : ℝ) ≤ σ)
    (hrest : ((G.induce ({x}ᶜ : Set V)).edgeSet.ncard : ℝ) ≤
      σ * ((Fintype.card V - 1 : ℕ) : ℝ)) :
    (G.edgeSet.ncard : ℝ) ≤ σ * (Fintype.card V : ℝ) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hsplit : (G.edgeSet.ncard : ℝ) =
      ((G.induce ({x}ᶜ : Set V)).edgeSet.ncard : ℝ) + (G.degree x : ℝ) := by
    exact_mod_cast (ncard_induce_erase_edgeSet_add_degree G x).symm
  rw [hsub] at hrest
  linarith

end EdgeCountingReductions

section InductionReductions

/-- Multiplicative linearity of `targetEdgeBound` in `n`. -/
lemma targetEdgeBound_eq_mul (h k n : ℕ) :
    targetEdgeBound h k n = targetEdgeBound h k 1 * (n : ℝ) := by
  rw [targetEdgeBound_def, targetEdgeBound_def]
  split_ifs <;> simp

/-- Base case `n ≤ h + k + 2`: every planar graph satisfies `e(G) ≤ f(n)`. -/
theorem ncard_edgeSet_le_targetEdgeBound_of_card_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (hpl : G.IsTopologicallyPlanar) (hcard : Fintype.card V ≤ h + k + 2) :
    (G.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k (Fintype.card V) := by
  classical
  set n := Fintype.card V
  have h_ratio_le := ratio_le_targetEdgeBound (n := n) hh2 hk5
  by_cases hn3 : 3 ≤ n
  · have hn3' : 3 ≤ Nat.card V := by simpa only [Nat.card_eq_fintype_card] using hn3
    have hEuler := (planar_ncard_edgeSet_le hpl hn3').1
    rw [Nat.card_eq_fintype_card] at hEuler
    have hEuler_r : (G.edgeSet.ncard : ℝ) + 6 ≤ 3 * (n : ℝ) := by exact_mod_cast hEuler
    have hE_r : (G.edgeSet.ncard : ℝ) ≤ 3 * (n : ℝ) - 6 := by linarith
    have hdenom : (0 : ℝ) < ((h + k + 2 : ℕ) : ℝ) := by positivity
    have hstep : 3 * (n : ℝ) - 6 ≤
        (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
      have hn_r : (n : ℝ) ≤ ((h + k + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at hn_r ⊢
      linarith
    exact hE_r.trans (hstep.trans h_ratio_le)
  · have hn2 : n ≤ 2 := by omega
    have hE2 : G.edgeSet.ncard ≤ n * (n - 1) / 2 := by
      rw [ncard_edgeSet_eq_card_edgeFinset]
      have h2e := G.sum_degrees_eq_twice_card_edges
      have hdeg_le : ∀ v : V, G.degree v ≤ n - 1 := fun v ↦
        Nat.le_pred_of_lt (by simpa [n] using G.degree_lt_card_verts v)
      have hsum : ∑ v : V, G.degree v ≤ n * (n - 1) := by
        calc ∑ v : V, G.degree v ≤ ∑ _v : V, (n - 1) := Finset.sum_le_sum (fun v _ ↦ hdeg_le v)
          _ = n * (n - 1) := by simp [n]
      omega
    have hhk3 : 3 ≤ h + k := by omega
    have hdenom : (0 : ℝ) < ((h + k + 2 : ℕ) : ℝ) := by positivity
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with h0 | h1 | h2
    · have hE0 : G.edgeSet.ncard = 0 := by rw [h0] at hE2; omega
      simp [hE0, h0, targetEdgeBound_def]
    · have hE0 : G.edgeSet.ncard = 0 := by rw [h1] at hE2; omega
      have h_nn : (0 : ℝ) ≤ (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) :=
        mul_nonneg (div_nonneg (by positivity) hdenom.le) (Nat.cast_nonneg n)
      rw [hE0, Nat.cast_zero]
      exact h_nn.trans h_ratio_le
    · have hE1 : G.edgeSet.ncard ≤ 1 := by rw [h2] at hE2; omega
      have hEr : (G.edgeSet.ncard : ℝ) ≤ 1 := by exact_mod_cast hE1
      have hbd : (1 : ℝ) ≤ (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) * (n : ℝ) := by
        rw [h2, Nat.cast_ofNat, div_mul_eq_mul_div, le_div_iff₀ hdenom]
        have : (3 : ℝ) ≤ ((h + k : ℕ) : ℝ) := by exact_mod_cast hhk3
        push_cast at this ⊢
        linarith
      exact hEr.trans (hbd.trans h_ratio_le)

/-- Minimum-degree reduction: if `d(x) ≤ (if h + k = 3 then 1 else 2)` and the induction
hypothesis holds on `G - x`, then `e(G) ≤ f(n)`. -/
theorem ncard_edgeSet_le_targetEdgeBound_of_low_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hk2 : 2 ≤ k) {x : V}
    (hx : G.degree x ≤ if h + k = 3 then 1 else 2)
    (hIH : ((G.induce ({x}ᶜ : Set V)).edgeSet.ncard : ℝ) ≤
      targetEdgeBound h k (Fintype.card V - 1)) :
    (G.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k (Fintype.card V) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hdeg : (G.degree x : ℝ) ≤ targetEdgeBound h k 1 := by
    rw [targetEdgeBound_def]
    split_ifs with h5 h6
    · rw [Nat.cast_one, mul_one, le_div_iff₀ (by positivity : (0 : ℝ) < ((h + k + 2 : ℕ) : ℝ))]
      by_cases h3 : h + k = 3
      · have hx1 : (G.degree x : ℝ) ≤ 1 := by
          exact_mod_cast (by simpa [h3] using hx : G.degree x ≤ 1)
        have hs : ((h + k : ℕ) : ℝ) = 3 := by exact_mod_cast h3
        push_cast at hs ⊢
        nlinarith
      · have h4 : 4 ≤ h + k := by omega
        have hx2 : (G.degree x : ℝ) ≤ 2 := by
          exact_mod_cast (by simpa [h3] using hx : G.degree x ≤ 2)
        have hs : (4 : ℝ) ≤ ((h + k : ℕ) : ℝ) := by exact_mod_cast h4
        push_cast at hs ⊢
        nlinarith
    · have h3 : h + k ≠ 3 := by omega
      have hx2 : (G.degree x : ℝ) ≤ 2 := by
        exact_mod_cast (by simpa [h3] using hx : G.degree x ≤ 2)
      linarith
    · have h3 : h + k ≠ 3 := by omega
      have hx2 : (G.degree x : ℝ) ≤ 2 := by
        exact_mod_cast (by simpa [h3] using hx : G.degree x ≤ 2)
      linarith
  have hsplit : (G.edgeSet.ncard : ℝ) =
      ((G.induce ({x}ᶜ : Set V)).edgeSet.ncard : ℝ) + (G.degree x : ℝ) := by
    exact_mod_cast (ncard_induce_erase_edgeSet_add_degree G x).symm
  have h_sum := add_le_add hIH hdeg
  rw [← hsplit, targetEdgeBound_add, Nat.sub_add_cancel h1] at h_sum
  exact h_sum

/-- Maximum-degree reduction: if `1 ≤ h ≤ 2 ≤ k ≤ 5`, `G` is planar $W_{h,k}$-free with
`δ(G) ≥ h + 1`, `d(x) ≥ h + k + 1`, and `e(G - N[x]) ≤ f(n - d(x) - 1)`, then `e(G) ≤ f(n)`. -/
theorem ncard_edgeSet_le_targetEdgeBound_of_high_deg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    (hpl : G.IsTopologicallyPlanar) (hfree : (quasiDoubleStar h k).Free G)
    (hmin : ∀ v, h + 1 ≤ G.degree v) {x : V} (hx : h + k + 1 ≤ G.degree x)
    (hIH : ((G.induce ((closedNeighFinset G x : Finset V) : Set V)ᶜ).edgeSet.ncard : ℝ) ≤
      targetEdgeBound h k (Fintype.card V - (G.degree x + 1))) :
    (G.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k (Fintype.card V) := by
  have h_closed := closed_closedNeigh_of_deg_ge hfree hmin hx
  have hS_card : (closedNeighFinset G x).card = G.degree x + 1 := card_closedNeighFinset G x
  by_cases h5 : h + k ≤ 5
  · have h_bd : targetEdgeBound h k (Fintype.card V - (G.degree x + 1)) =
        (3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ)) *
          ((Fintype.card V - (G.degree x + 1) : ℕ) : ℝ) := by
      rw [targetEdgeBound_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h5 hn)]
    rw [h_bd] at hIH
    have hres := ncard_edgeSet_le_of_deg_ge_add_one hh1 hh2 hk2 hpl hfree hmin hx hIH
    rwa [targetEdgeBound_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h5 hn)]
  · have hS_le_V : (closedNeighFinset G x).card ≤ Fintype.card V :=
      Finset.card_le_univ (closedNeighFinset G x)
    have hsplit : (G.edgeSet.ncard : ℝ) =
        ((G.induce (closedNeighFinset G x : Set V)).edgeSet.ncard : ℝ) +
          ((G.induce ((closedNeighFinset G x : Set V)ᶜ)).edgeSet.ncard : ℝ) := by
      exact_mod_cast ncard_edgeSet_eq_induce_add_compl_of_closed G h_closed
    have hS_bd : ((G.induce (closedNeighFinset G x : Set V)).edgeSet.ncard : ℝ) ≤
        targetEdgeBound h k (closedNeighFinset G x).card := by
      by_cases hx_eq : G.degree x = h + k + 1
      · have hC3 : 3 ≤ (closedNeighFinset G x).card := by omega
        have hS_pl : (G.induce (closedNeighFinset G x : Set V)).IsTopologicallyPlanar :=
          hpl.induce (closedNeighFinset G x : Set V)
        have hS_nat : Nat.card (closedNeighFinset G x : Set V) = (closedNeighFinset G x).card := by
          rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
        have hEuler := (planar_ncard_edgeSet_le hS_pl (by omega)).1
        rw [hS_nat] at hEuler
        have hEuler_r : ((G.induce (closedNeighFinset G x : Set V)).edgeSet.ncard : ℝ) + 6 ≤
            3 * ((closedNeighFinset G x).card : ℝ) := by exact_mod_cast hEuler
        rw [targetEdgeBound_def, ite_eq_right_iff.mpr (fun h_le ↦ absurd h_le h5)]
        split_ifs with h6
        · have hS_val : ((closedNeighFinset G x).card : ℝ) = 8 := by
            exact_mod_cast (by omega : (closedNeighFinset G x).card = 8)
          linarith
        · have hS_val : ((closedNeighFinset G x).card : ℝ) = 9 := by
            exact_mod_cast (by omega : (closedNeighFinset G x).card = 9)
          linarith
      · have hx_ge : h + k + 2 ≤ G.degree x := by omega
        have hneigh_bd := neigh_degree_le_of_deg_ge hfree hx_ge
        have hdeg_sum : ∑ u ∈ closedNeighFinset G x, G.degree u ≤ (h + 2) * G.degree x := by
          have hx_not : x ∉ G.neighborFinset x := by simp [mem_neighborFinset]
          have hsplit_s : ∑ u ∈ closedNeighFinset G x, G.degree u =
              G.degree x + ∑ u ∈ G.neighborFinset x, G.degree u := by
            rw [closedNeighFinset_def, Finset.sum_insert hx_not]
          have h_each : ∀ u ∈ G.neighborFinset x, G.degree u ≤ h + 1 := by
            intro u hu
            have hpart : G.degree u =
                (G.neighborFinset u ∩ G.neighborFinset x).card +
                  (G.neighborFinset u ∩ (G.neighborFinset x)ᶜ).card := by
              rw [← card_neighborFinset_eq_degree]
              have hdisj : Disjoint (G.neighborFinset u ∩ G.neighborFinset x)
                  (G.neighborFinset u ∩ (G.neighborFinset x)ᶜ) :=
                Finset.disjoint_left.mpr fun v hv1 hv2 ↦
                  (Finset.mem_compl.mp (Finset.mem_inter.mp hv2).2) (Finset.mem_inter.mp hv1).2
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1
              ext v
              simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
              tauto
            have hcompl_sub : G.neighborFinset u ∩ (G.neighborFinset x)ᶜ ⊆ {x} := by
              intro v hv
              rw [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl, mem_neighborFinset] at hv
              have hvS : v ∈ closedNeighFinset G x :=
                h_closed u (Finset.mem_insert_of_mem hu) v hv.1
              rw [mem_closedNeighFinset] at hvS
              rcases hvS with rfl | hxv
              · exact Finset.mem_singleton_self v
              · exact False.elim (hv.2 hxv)
            have h1 := hneigh_bd u hu
            have h2 : (G.neighborFinset u ∩ (G.neighborFinset x)ᶜ).card ≤ 1 :=
              (Finset.card_le_card hcompl_sub).trans (Finset.card_singleton x).le
            omega
          have hsum_le : ∑ u ∈ G.neighborFinset x, G.degree u ≤
              ∑ _u ∈ G.neighborFinset x, (h + 1) := Finset.sum_le_sum h_each
          rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul] at hsum_le
          nlinarith
        have hS_edges_2 :
            2 * (G.induce (closedNeighFinset G x : Set V)).edgeSet.ncard ≤
              (h + 2) * G.degree x := by
          have hcross_empty :
              betweenEdgeFinset G (closedNeighFinset G x) (closedNeighFinset G x)ᶜ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            obtain ⟨heG, u, hu, v, hv, rfl⟩ := (mem_betweenEdgeFinset G).mp he
            rw [mem_edgeFinset, mem_edgeSet] at heG
            exact (Finset.mem_compl.mp hv) (h_closed u hu v heG)
          have h2 := two_mul_card_betweenEdgeFinset_self_add_compl G (closedNeighFinset G x)
          rw [hcross_empty, Finset.card_empty, add_zero, ← ncard_induce_edgeSet_eq] at h2
          omega
        have hdx_nn : (0 : ℝ) ≤ (G.degree x : ℝ) := Nat.cast_nonneg _
        have hS_edges_r :
            ((G.induce (closedNeighFinset G x : Set V)).edgeSet.ncard : ℝ) ≤
              2 * (G.degree x : ℝ) := by
          have h2r :
              2 * ((G.induce (closedNeighFinset G x : Set V)).edgeSet.ncard : ℝ) ≤
                ((h + 2 : ℕ) : ℝ) * (G.degree x : ℝ) := by exact_mod_cast hS_edges_2
          have hh2r : ((h + 2 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : h + 2 ≤ 4)
          nlinarith
        rw [targetEdgeBound_def, ite_eq_right_iff.mpr (fun h_le ↦ absurd h_le h5), hS_card]
        have h_card_cast : ((G.degree x + 1 : ℕ) : ℝ) = (G.degree x : ℝ) + 1 := by push_cast; ring
        rw [h_card_cast]
        split_ifs
        · linarith
        · linarith
    rw [← hS_card] at hIH
    have h_sum := add_le_add hS_bd hIH
    rw [← hsplit, targetEdgeBound_add, Nat.add_sub_of_le hS_le_V] at h_sum
    exact h_sum

/-- Reduction for `h + k ≤ 4` when `Δ(G) ≤ h + k`. -/
theorem ncard_edgeSet_le_targetEdgeBound_of_sum_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h k : ℕ}
    (hh2 : h ≤ 2) (hk5 : k ≤ 5) (hsum : h + k ≤ 4)
    (hmax : ∀ v : V, G.degree v ≤ h + k) :
    (G.edgeSet.ncard : ℝ) ≤ targetEdgeBound h k (Fintype.card V) := by
  have h2e : 2 * G.edgeSet.ncard ≤ Fintype.card V * (h + k) := by
    rw [ncard_edgeSet_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v ≤ ∑ _v : V, (h + k) := Finset.sum_le_sum (fun v _ ↦ hmax v)
      _ = Fintype.card V * (h + k) := by simp
  have h2er : (G.edgeSet.ncard : ℝ) ≤
      (((h + k : ℕ) : ℝ) / 2) * (Fintype.card V : ℝ) := by
    have h2 : 2 * (G.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) * ((h + k : ℕ) : ℝ) := by
      exact_mod_cast h2e
    linarith
  have hdenom : (0 : ℝ) < ((h + k + 2 : ℕ) : ℝ) := by positivity
  have h_half_le : ((h + k : ℕ) : ℝ) / 2 ≤
      3 * ((h + k : ℕ) : ℝ) / ((h + k + 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hdenom]
    have hs : ((h + k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hsum
    have hs_nn : (0 : ℝ) ≤ ((h + k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcast2 : ((h + k + 2 : ℕ) : ℝ) = ((h + k : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hcast2]
    nlinarith
  have h_n_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  exact h2er.trans ((mul_le_mul_of_nonneg_right h_half_le h_n_nn).trans
    (ratio_le_targetEdgeBound hh2 hk5))

end InductionReductions

end Papers.arxiv_2507_11860
