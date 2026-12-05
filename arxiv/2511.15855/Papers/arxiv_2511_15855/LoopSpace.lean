module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.LoopSpaceBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Oriented Loop Space $L(\Gamma)$: Coarse Geometry on Cactus Graphs for `arXiv:2511.15855`

Complete formalization of Section 7, Remark 2 of V. Manuilov, *Paths in graphs: bounded geometry
and property A* (`arXiv:2511.15855`) on arbitrary loopless cactus graphs (with no vertex-degree
bound), proved under standard Lean axioms:

1. **Splicing, cycle toggling, and bilipschitz Hamming-cube embeddings**:
   * `exists_loop_union_cycle`: splicing an edge-disjoint cycle touching a loop $S$ at a vertex.
   * `exists_hammingCube_embedding_orientedLoopSpace_of_touching_cycles`: toggling $m$ distinct
     cycles of length $\le n$ touching $S$ yields a $(2, 2n)$-bilipschitz embedding
     $(\mathbb{Z}/2\mathbb{Z})^m \to L(\Gamma)$.
   * `cactus_loop_toggle_cycle`: single-cycle toggle (reversing if inside $S$, splicing if
     disjoint from $S$).
2. **Theorem 10 for $L(\Gamma)$ on cactus graphs**:
   * `orientedLoopSpace_hasBoundedGeometry_iff_of_cactus`: $L(\Gamma)$ has bounded geometry if and
     only if for every $n \in \mathbb{N}$ there is a uniform bound $m$ on the number of cycles of
     length $\le n$ touching any loop $S \in L(\Gamma)$ at a vertex.
3. **Theorem 11 for $L(\Gamma)$ on cactus graphs**:
   * `orientedLoopSpace_hasWeightFreePropertyA_of_hasBoundedGeometry_of_cactus` and
     `orientedLoopSpace_hasPropertyA_of_hasBoundedGeometry_of_cactus`: bounded geometry implies
     weight-free property $\mathrm{A}$ and Yu's property $\mathrm{A}$.
   * `orientedLoopSpace_hasBoundedGeometry_of_satisfiesHigsonRoe_of_cactus`: the Higson–Roe
     condition implies bounded geometry via $(2, 2n)$-bilipschitz Hamming-cube obstructions.
   * `orientedLoopSpace_thmain_tfae_of_cactus`,
     `orientedLoopSpace_hasBoundedGeometry_iff_hasPropertyA_of_cactus`, and
     `orientedLoopSpace_hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus`: equivalence of
     bounded geometry, property $\mathrm{A}$, and the Higson–Roe condition for $L(\Gamma)$.
4. **Theorem 12 for $L(\Gamma)$ on cactus graphs**:
   * `orientedLoopSpace_exists_boundedGeometry_not_hasPropertyA_of_cactus`: if $L(\Gamma)$ fails
     bounded geometry, then $L(\Gamma)$ contains a subset $W$ of bounded geometry without
     property $\mathrm{A}$.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-! ## Section 1: Cycle Splicing, Toggling, and Bilipschitz Hamming Cubes -/

section CycleToggling

private lemma loop_filter_cycle_nonempty {G : Graph V E} [G.Loopless] {v₀ : V}
    (L : OrientedLoopSpace G v₀) {C : Finset E} (hC : IsCycleEdgeFinset G C)
    (hsub : C ⊆ loopUndirectedEdges L) : (L.1.filter (fun d ↦ d.1.1 ∈ C)).Nonempty := by
  have hpos : 0 < C.card := lt_of_lt_of_le (by omega) (two_le_card_of_isCycleEdgeFinset hC)
  obtain ⟨e, heC⟩ := Finset.card_pos.mp hpos
  obtain ⟨d, hdL, hde⟩ := (mem_loopUndirectedEdges_iff L e).mp (hsub heC)
  exact ⟨d, Finset.mem_filter.mpr ⟨hdL, hde.symm ▸ heC⟩⟩

/-- Adding an oriented cycle `c` (edge-disjoint from `S` and touching `S` at a vertex) yields a
valid point of `OrientedLoopSpace G v₀`. -/
theorem exists_loop_union_cycle {G : Graph V E} [G.Loopless] {v₀ : V}
    (S : OrientedLoopSpace G v₀) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hdisj : Disjoint (walkEdgeFinset c) (loopUndirectedEdges S))
    (htouch : loopTouchesCycle G v₀ S (walkEdgeFinset c)) :
    ∃ S' : OrientedLoopSpace G v₀, S'.1 = S.1 ∪ walkOrientedEdgeFinset c := by
  let F : Finset (OrientedEdge G) := S.1 ∪ walkOrientedEdgeFinset c
  have hdisj_o : Disjoint S.1 (walkOrientedEdgeFinset c) :=
    Finset.disjoint_left.mpr fun d hdS hdc ↦
      Finset.disjoint_left.mp hdisj
        (by rw [← walkOrientedEdgeFinset_image_fst]; exact Finset.mem_image_of_mem _ hdc)
        ((mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, hdS, rfl⟩)
  have hinj : Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) F := by
    intro d₁ h₁ d₂ h₂ hEq
    rw [Finset.mem_coe, Finset.mem_union] at h₁ h₂
    rcases h₁ with h1S | h1c <;> rcases h₂ with h2S | h2c
    · exact loop_fst_injOn S h1S h2S hEq
    · exfalso
      exact Finset.disjoint_left.mp hdisj
        (by rw [← walkOrientedEdgeFinset_image_fst]; exact Finset.mem_image.mpr ⟨d₂, h2c, hEq.symm⟩)
        ((mem_loopUndirectedEdges_iff S d₁.1.1).mpr ⟨d₁, h1S, rfl⟩)
    · exfalso
      exact Finset.disjoint_left.mp hdisj
        (by rw [← walkOrientedEdgeFinset_image_fst]; exact Finset.mem_image.mpr ⟨d₁, h1c, rfl⟩)
        ((mem_loopUndirectedEdges_iff S d₁.1.1).mpr ⟨d₂, h2S, hEq.symm⟩)
    · have hcard : ((walkOrientedEdgeFinset c).image (fun d : OrientedEdge G ↦ d.1.1)).card =
          (walkOrientedEdgeFinset c).card := by
        rw [walkOrientedEdgeFinset_image_fst, card_walkOrientedEdgeFinset_of_isTrail hc.isTrail]
      exact Finset.injOn_of_card_image_eq hcard h1c h2c hEq
  have hbal : ∀ v : V, (F.filter (fun d ↦ d.1.2.1 = v)).card =
      (F.filter (fun d ↦ d.1.2.2 = v)).card := fun v ↦ by
    obtain ⟨w, hw, hSw⟩ := S.2
    have hsplit : ∀ (q : OrientedEdge G → Prop) [DecidablePred q],
        (F.filter q).card = (S.1.filter q).card + ((walkOrientedEdgeFinset c).filter q).card := by
      intro q _
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj_o.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [hsplit, hsplit, ← hSw, walkOrientedEdgeFinset_out_eq_in hw v,
      walkOrientedEdgeFinset_out_eq_in hc.isTrail v]
  have hF_img : F.image (fun d : OrientedEdge G ↦ d.1.1) =
      loopUndirectedEdges S ∪ walkEdgeFinset c := by
    rw [Finset.image_union, walkOrientedEdgeFinset_image_fst, loopUndirectedEdges_def]
  have hconn : ∀ d ∈ F, ∃ p : G.Walk v₀ d.1.2.1,
      ∀ e ∈ p.edges, e ∈ F.image (fun d ↦ d.1.1) := fun d hd ↦ by
    rw [hF_img]
    rcases Finset.mem_union.mp hd with hdS | hdc
    · obtain ⟨p, hp⟩ := exists_walk_in_loop_of_touched S (Or.inr ⟨d, hdS, d.2.inc_left⟩)
      exact ⟨p, fun e he ↦ Finset.mem_union_left _ (hp e he)⟩
    · obtain ⟨v, _, ⟨ec, hecC, hinc_c⟩, hvS⟩ := loopTouchesCycle_iff.mp htouch
      obtain ⟨p₁, hp₁⟩ := exists_walk_in_loop_of_touched S hvS
      have hv_supp : v ∈ c.support :=
        c.mem_support_of_isLink_of_mem_edges hinc_c.isLink_other (mem_walkEdgeFinset_iff.mp hecC)
      have hd_supp : d.1.2.1 ∈ c.support :=
        c.mem_support_of_isLink_of_mem_edges d.2
          (mem_walkEdgeFinset_iff.mp (by
            rw [← walkOrientedEdgeFinset_image_fst]; exact Finset.mem_image_of_mem _ hdc))
      obtain ⟨p₂, hp₂⟩ := exists_walk_in_cycle hc hv_supp hd_supp
      refine ⟨p₁.append p₂, fun e he ↦ ?_⟩
      rw [Graph.Walk.edges_append, List.mem_append] at he
      exact he.elim (fun h1 ↦ Finset.mem_union_left _ (hp₁ e h1))
        (fun h2 ↦ Finset.mem_union_right _ (hp₂ e h2))
  obtain ⟨w', hw', hF⟩ := exists_closed_trail_of_balanced_connected F hinj hbal hconn
  exact ⟨⟨F, w', hw', hF⟩, rfl⟩

/-- Core family toggle construction: given a loop `S` and `m` distinct cycles `C i` of length `≤ n`
touching `S` in a loopless cactus graph, toggling each `C i` independently produces a map
`f : HammingCube m → OrientedLoopSpace G v₀` with `f 0 = S`, exact undirected-edge symmetric
difference image, and `(2, 2n)`-bilipschitz distance bounds. -/
private lemma cactus_loop_toggle_family
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (S : OrientedLoopSpace G v₀) {m n : ℕ}
    (C : Fin m → Finset E) (hC_inj : Function.Injective C)
    (hC_cyc : ∀ i, IsCycleEdgeFinset G (C i))
    (hC_len : ∀ i, (C i).card ≤ n)
    (hC_touch : ∀ i, loopTouchesCycle G v₀ S (C i)) :
    ∃ f : HammingCube m → OrientedLoopSpace G v₀,
      f (Hamming.toHamming fun _ ↦ (0 : ZMod 2)) = S ∧
      (∀ x : HammingCube m,
        (S.1 ∆ (f x).1).image (fun d : OrientedEdge G ↦ d.1.1) =
          (Finset.univ.filter (fun i : Fin m ↦ Hamming.ofHamming x i ≠ 0)).biUnion C) ∧
      (∀ x y : HammingCube m,
        2 * dist x y ≤ @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f x) (f y) ∧
        @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f x) (f y) ≤
          (2 * n : ℝ) * dist x y) := by
  classical
  have hwalk_ex : ∀ i : Fin m, ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ walkEdgeFinset c = C i :=
    fun i ↦ by
      obtain ⟨u, _, c, hc, hEq⟩ := isCycleEdgeFinset_iff.mp (hC_cyc i)
      exact ⟨u, c, hc, hEq⟩
  let u₀ : Fin m → V := fun i ↦ Classical.choose (hwalk_ex i)
  let c₀ : ∀ i : Fin m, G.Walk (u₀ i) (u₀ i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hwalk_ex i))
  have hc₀_cyc : ∀ i, (c₀ i).IsCycle :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hwalk_ex i))).1
  have hc₀_edges : ∀ i, walkEdgeFinset (c₀ i) = C i :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hwalk_ex i))).2
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun i j hij ↦
    hG.disjoint_edges_of_ne_cycles (hC_cyc i) (hC_cyc j) (fun h ↦ hij (hC_inj h))
  obtain ⟨𝒞_S, _, _, _, h𝒞_iff⟩ := cactus_loop_cycle_decomp hG S
  have hC_dichot : ∀ i, C i ⊆ loopUndirectedEdges S ∨ Disjoint (C i) (loopUndirectedEdges S) :=
    fun i ↦ by
      by_cases hsub : C i ⊆ loopUndirectedEdges S
      · exact Or.inl hsub
      · right
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact hsub ((h𝒞_iff _ (hC_cyc i)).1.mp ((h𝒞_iff _ (hC_cyc i)).2.mpr hne))
  let U_all : Finset E := Finset.univ.biUnion C
  let S_base : Finset (OrientedEdge G) := S.1.filter (fun d ↦ d.1.1 ∉ U_all)
  let S_res (i : Fin m) : Finset (OrientedEdge G) := S.1.filter (fun d ↦ d.1.1 ∈ C i)
  let blk (i : Fin m) (a : ZMod 2) : Finset (OrientedEdge G) :=
    if C i ⊆ loopUndirectedEdges S then
      if a = 0 then S_res i else (S_res i).image OrientedEdge.reverse
    else
      if a = 0 then ∅ else walkOrientedEdgeFinset (c₀ i)
  let target (x : HammingCube m) : Finset (OrientedEdge G) :=
    S_base ∪ Finset.univ.biUnion (fun i ↦ blk i (Hamming.ofHamming x i))
  have hblk_edges_sub : ∀ (i : Fin m) (a : ZMod 2) (d : OrientedEdge G),
      d ∈ blk i a → d.1.1 ∈ C i := fun i a d hd ↦ by
    dsimp only [blk] at hd
    split_ifs at hd
    · exact (Finset.mem_filter.mp hd).2
    · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
      rw [OrientedEdge.reverse_val]
      exact (Finset.mem_filter.mp hd').2
    · simp at hd
    · rw [← hc₀_edges i, ← walkOrientedEdgeFinset_image_fst]
      exact Finset.mem_image_of_mem _ hd
  have hS_res_ori : ∀ i, C i ⊆ loopUndirectedEdges S →
      S_res i = walkOrientedEdgeFinset (c₀ i) ∨
      S_res i = walkOrientedEdgeFinset (c₀ i).reverse := fun i hsub ↦ by
    have hori := cactus_loop_cycle_orientation hG S (hc₀_cyc i)
    rw [hc₀_edges i] at hori
    exact hori.resolve_left (loop_filter_cycle_nonempty S (hC_cyc i) hsub).ne_empty
  have hS_res_empty : ∀ i, Disjoint (C i) (loopUndirectedEdges S) → S_res i = ∅ := fun i hdisj ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hd).2
        ((mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, (Finset.mem_filter.mp hd).1, rfl⟩)
  have hblk_zero : ∀ i, blk i 0 = S_res i := fun i ↦ by
    dsimp only [blk]
    by_cases hsub : C i ⊆ loopUndirectedEdges S
    · simp only [hsub, ite_true]
    · simp only [hsub, ite_false, ite_true]
      exact (hS_res_empty i ((hC_dichot i).resolve_left hsub)).symm
  have hblk_bal : ∀ (i : Fin m) (a : ZMod 2) (v : V),
      ((blk i a).filter (fun d ↦ d.1.2.1 = v)).card =
      ((blk i a).filter (fun d ↦ d.1.2.2 = v)).card := fun i a v ↦ by
    dsimp only [blk]
    split_ifs with hsub ha ha
    · rcases hS_res_ori i hsub with h | h <;> rw [h]
      · exact walkOrientedEdgeFinset_out_eq_in (hc₀_cyc i).isTrail v
      · exact walkOrientedEdgeFinset_out_eq_in
          ((Graph.Walk.isTrail_reverse _).mpr (hc₀_cyc i).isTrail) v
    · rcases hS_res_ori i hsub with h | h <;> rw [h]
      · rw [← walkOrientedEdgeFinset_reverse]
        exact walkOrientedEdgeFinset_out_eq_in
          ((Graph.Walk.isTrail_reverse _).mpr (hc₀_cyc i).isTrail) v
      · rw [← walkOrientedEdgeFinset_reverse, Graph.Walk.reverse_reverse]
        exact walkOrientedEdgeFinset_out_eq_in (hc₀_cyc i).isTrail v
    · simp
    · exact walkOrientedEdgeFinset_out_eq_in (hc₀_cyc i).isTrail v
  have hinj_trail : ∀ {u : V} {p : G.Walk u u}, p.IsTrail →
      Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) (walkOrientedEdgeFinset p) := fun hp ↦
    Finset.injOn_of_card_image_eq (by
      rw [walkOrientedEdgeFinset_image_fst, card_walkOrientedEdgeFinset_of_isTrail hp])
  have hblk_inj : ∀ (i : Fin m) (a : ZMod 2),
      Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) (blk i a) := fun i a ↦ by
    dsimp only [blk]
    split_ifs with hsub ha ha
    · exact (loop_fst_injOn S).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    · rcases hS_res_ori i hsub with h | h <;> rw [h]
      · rw [← walkOrientedEdgeFinset_reverse]
        exact hinj_trail ((Graph.Walk.isTrail_reverse _).mpr (hc₀_cyc i).isTrail)
      · rw [← walkOrientedEdgeFinset_reverse, Graph.Walk.reverse_reverse]
        exact hinj_trail (hc₀_cyc i).isTrail
    · simp
    · exact hinj_trail (hc₀_cyc i).isTrail
  have hdisj_base_blk : ∀ (i : Fin m) (a : ZMod 2), Disjoint S_base (blk i a) := fun i a ↦
    Finset.disjoint_left.mpr fun d hdb hdi ↦
      (Finset.mem_filter.mp hdb).2
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hblk_edges_sub i a d hdi⟩)
  have hdisj_blk_pair : ∀ {i j : Fin m}, i ≠ j → ∀ a b : ZMod 2,
      Disjoint (blk i a) (blk j b) := fun hij a b ↦
    Finset.disjoint_left.mpr fun d hdi hdj ↦
      Finset.disjoint_left.mp (hC_disj hij) (hblk_edges_sub _ a d hdi) (hblk_edges_sub _ b d hdj)
  have hS_decomp : S.1 = S_base ∪ Finset.univ.biUnion S_res := by
    ext d; simp only [S_base, S_res, U_all, Finset.mem_union, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    by_cases h : ∃ i : Fin m, d.1.1 ∈ C i <;> tauto
  have hS_base_bal : ∀ v : V, (S_base.filter (fun d ↦ d.1.2.1 = v)).card =
      (S_base.filter (fun d ↦ d.1.2.2 = v)).card := fun v ↦ by
    obtain ⟨w, hw, hSw⟩ := S.2
    have hdisj_b : Disjoint S_base (Finset.univ.biUnion S_res) :=
      Finset.disjoint_left.mpr fun d hdb hdu ↦ by
        obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.mp hdu
        exact (Finset.mem_filter.mp hdb).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hdi).2⟩)
    have hpw_res : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint S_res :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun d h1 h2 ↦
        Finset.disjoint_left.mp (hC_disj hij)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsum_bal : ∀ (q : OrientedEdge G → Prop) [DecidablePred q],
        (S.1.filter q).card =
          (S_base.filter q).card + ∑ i : Fin m, ((S_res i).filter q).card := by
      intro q _
      have h1 : S.1.filter q =
          S_base.filter q ∪ (Finset.univ.biUnion (fun i ↦ (S_res i).filter q)) := by
        rw [hS_decomp, Finset.filter_union, Finset.filter_biUnion]
      rw [h1, Finset.card_union_of_disjoint
        (by
          rw [← Finset.filter_biUnion]
          exact hdisj_b.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.card_biUnion
          (fun i hi j hj hij ↦ (hpw_res hi hj hij).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hres_bal : ∀ i : Fin m,
        ((S_res i).filter (fun d ↦ d.1.2.1 = v)).card =
        ((S_res i).filter (fun d ↦ d.1.2.2 = v)).card := fun i ↦ by
      rw [← hblk_zero i]; exact hblk_bal i 0 v
    have hS1 := hsum_bal (fun d ↦ d.1.2.1 = v)
    have hS2 := hsum_bal (fun d ↦ d.1.2.2 = v)
    have hSeq : (S.1.filter (fun d ↦ d.1.2.1 = v)).card =
        (S.1.filter (fun d ↦ d.1.2.2 = v)).card := by
      rw [← hSw]; exact walkOrientedEdgeFinset_out_eq_in hw v
    have hsum_eq : ∑ i : Fin m, ((S_res i).filter (fun d ↦ d.1.2.1 = v)).card =
        ∑ i : Fin m, ((S_res i).filter (fun d ↦ d.1.2.2 = v)).card :=
      Finset.sum_congr rfl fun i _ ↦ hres_bal i
    omega
  have hmem_space : ∀ x : HammingCube m,
      ∃ w : G.Walk v₀ v₀, w.IsTrail ∧ walkOrientedEdgeFinset w = target x := fun x ↦ by
    have hinj_x : Set.InjOn (fun d : OrientedEdge G ↦ d.1.1) (target x) := by
      intro d₁ h₁ d₂ h₂ hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_union] at h₁ h₂
      rcases h₁ with h1b | h1u <;> rcases h₂ with h2b | h2u
      · exact (loop_fst_injOn S).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) h1b h2b hEq
      · obtain ⟨i, _, h2i⟩ := Finset.mem_biUnion.mp h2u
        exfalso
        exact (Finset.mem_filter.mp h1b).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hEq ▸ hblk_edges_sub i _ d₂ h2i⟩)
      · obtain ⟨i, _, h1i⟩ := Finset.mem_biUnion.mp h1u
        exfalso
        exact (Finset.mem_filter.mp h2b).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hEq.symm ▸ hblk_edges_sub i _ d₁ h1i⟩)
      · obtain ⟨i, _, h1i⟩ := Finset.mem_biUnion.mp h1u
        obtain ⟨j, _, h2j⟩ := Finset.mem_biUnion.mp h2u
        have hij : i = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hC_disj hne)
            (hblk_edges_sub i _ d₁ h1i) (hEq ▸ hblk_edges_sub j _ d₂ h2j)
        subst hij
        exact hblk_inj i _ h1i h2j hEq
    have hbal_x : ∀ v : V, ((target x).filter (fun d ↦ d.1.2.1 = v)).card =
        ((target x).filter (fun d ↦ d.1.2.2 = v)).card := fun v ↦ by
      have hdisj_bx : Disjoint S_base (Finset.univ.biUnion
          (fun i ↦ blk i (Hamming.ofHamming x i))) :=
        Finset.disjoint_left.mpr fun d hdb hdu ↦ by
          obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.mp hdu
          exact Finset.disjoint_left.mp (hdisj_base_blk i _) hdb hdi
      have hpw_x : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          (fun i ↦ blk i (Hamming.ofHamming x i)) :=
        fun _ _ _ _ hij ↦ hdisj_blk_pair hij _ _
      have hsum_x : ∀ (q : OrientedEdge G → Prop) [DecidablePred q],
          ((target x).filter q).card =
            (S_base.filter q).card +
            ∑ i : Fin m, ((blk i (Hamming.ofHamming x i)).filter q).card := by
        intro q _
        have h1 : (target x).filter q =
            S_base.filter q ∪
              Finset.univ.biUnion (fun i ↦ (blk i (Hamming.ofHamming x i)).filter q) := by
          rw [Finset.filter_union, Finset.filter_biUnion]
        rw [h1, Finset.card_union_of_disjoint
          (by
            rw [← Finset.filter_biUnion]
            exact hdisj_bx.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          Finset.card_biUnion
            (fun i hi j hj hij ↦ (hpw_x hi hj hij).mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [hsum_x, hsum_x, hS_base_bal v]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hblk_bal i _ v
    have hU_sub : loopUndirectedEdges S ⊆ (target x).image (fun d : OrientedEdge G ↦ d.1.1) := by
      intro e he
      obtain ⟨d, hdS, rfl⟩ := (mem_loopUndirectedEdges_iff S e).mp he
      by_cases hU : d.1.1 ∈ U_all
      · obtain ⟨i, _, hiC⟩ := Finset.mem_biUnion.mp hU
        have hCsub : C i ⊆ loopUndirectedEdges S :=
          (hC_dichot i).resolve_right (fun hdisj ↦ Finset.disjoint_left.mp hdisj hiC he)
        have hdres : d ∈ S_res i := Finset.mem_filter.mpr ⟨hdS, hiC⟩
        by_cases ha : Hamming.ofHamming x i = 0
        · refine Finset.mem_image.mpr ⟨d, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩), rfl⟩
          simp [blk, hCsub, ha, hdres]
        · refine Finset.mem_image.mpr ⟨d.reverse, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩), by simp⟩
          simp only [blk, hCsub, ite_true, ha, ite_false]
          exact Finset.mem_image_of_mem _ hdres
      · exact Finset.mem_image.mpr
          ⟨d, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdS, hU⟩), rfl⟩
    have hconn_x : ∀ d ∈ target x, ∃ p : G.Walk v₀ d.1.2.1,
        ∀ e ∈ p.edges, e ∈ (target x).image (fun d ↦ d.1.1) := fun d hd ↦ by
      rcases Finset.mem_union.mp hd with hdb | hdu
      · obtain ⟨p, hp⟩ :=
          exists_walk_in_loop_of_touched S (Or.inr ⟨d, (Finset.mem_filter.mp hdb).1, d.2.inc_left⟩)
        exact ⟨p, fun e he ↦ hU_sub (hp e he)⟩
      · obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.mp hdu
        have hC_sub_img : C i ⊆ (target x).image (fun d ↦ d.1.1) := by
          intro e heC
          by_cases hsub : C i ⊆ loopUndirectedEdges S
          · exact hU_sub (hsub heC)
          · have ha_ne : Hamming.ofHamming x i ≠ 0 := by
              intro ha; simp [blk, hsub, ha] at hdi
            rw [← hc₀_edges i, ← walkOrientedEdgeFinset_image_fst] at heC
            obtain ⟨d', hd'c, rfl⟩ := Finset.mem_image.mp heC
            refine Finset.mem_image.mpr ⟨d', Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩), rfl⟩
            simp [blk, hsub, ha_ne, hd'c]
        obtain ⟨v, _, ⟨ec, hecC, hinc_c⟩, hvS⟩ := loopTouchesCycle_iff.mp (hC_touch i)
        obtain ⟨p₁, hp₁⟩ := exists_walk_in_loop_of_touched S hvS
        have hv_supp : v ∈ (c₀ i).support :=
          (c₀ i).mem_support_of_isLink_of_mem_edges hinc_c.isLink_other
            (mem_walkEdgeFinset_iff.mp (hc₀_edges i ▸ hecC))
        have hd_supp : d.1.2.1 ∈ (c₀ i).support :=
          (c₀ i).mem_support_of_isLink_of_mem_edges d.2
            (mem_walkEdgeFinset_iff.mp (hc₀_edges i ▸ hblk_edges_sub i _ d hdi))
        obtain ⟨p₂, hp₂⟩ := exists_walk_in_cycle (hc₀_cyc i) hv_supp hd_supp
        refine ⟨p₁.append p₂, fun e he ↦ ?_⟩
        rw [Graph.Walk.edges_append, List.mem_append] at he
        exact he.elim (fun h1 ↦ hU_sub (hp₁ e h1))
          (fun h2 ↦ hC_sub_img (hc₀_edges i ▸ hp₂ e h2))
    exact exists_closed_trail_of_balanced_connected (target x) hinj_x hbal_x hconn_x
  let f : HammingCube m → OrientedLoopSpace G v₀ := fun x ↦ ⟨target x, hmem_space x⟩
  have hf_zero : f (Hamming.toHamming fun _ ↦ (0 : ZMod 2)) = S := by
    apply Subtype.ext
    change target (Hamming.toHamming fun _ ↦ (0 : ZMod 2)) = S.1
    rw [hS_decomp]
    dsimp only [target]
    congr 1
    refine Finset.biUnion_congr rfl fun i _ ↦ ?_
    simpa [Hamming.ofHamming_toHamming] using hblk_zero i
  have hsd_eq : ∀ x y : HammingCube m,
      target x ∆ target y =
        (Finset.univ.filter (fun i ↦ Hamming.ofHamming x i ≠ Hamming.ofHamming y i)).biUnion
          (fun i ↦ blk i (Hamming.ofHamming x i) ∆ blk i (Hamming.ofHamming y i)) := fun x y ↦ by
    ext d; simp only [target, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro (⟨hb | ⟨i, hi⟩, hnot⟩ | ⟨hb | ⟨i, hi⟩, hnot⟩)
      · exact absurd (Or.inl hb) hnot
      · exact ⟨i, fun hEq ↦ hnot (Or.inr ⟨i, hEq ▸ hi⟩),
          Or.inl ⟨hi, fun hj ↦ hnot (Or.inr ⟨i, hj⟩)⟩⟩
      · exact absurd (Or.inl hb) hnot
      · exact ⟨i, fun hEq ↦ hnot (Or.inr ⟨i, hEq.symm ▸ hi⟩),
          Or.inr ⟨hi, fun hj ↦ hnot (Or.inr ⟨i, hj⟩)⟩⟩
    · rintro ⟨i, _, ⟨hi, hnoti⟩ | ⟨hi, hnoti⟩⟩
      · refine Or.inl ⟨Or.inr ⟨i, hi⟩, fun h ↦ ?_⟩
        rcases h with hb | ⟨j, hj⟩
        · exact Finset.disjoint_left.mp (hdisj_base_blk i _) hb hi
        · by_cases hij : i = j
          · subst hij; exact hnoti hj
          · exact Finset.disjoint_left.mp (hdisj_blk_pair hij _ _) hi hj
      · refine Or.inr ⟨Or.inr ⟨i, hi⟩, fun h ↦ ?_⟩
        rcases h with hb | ⟨j, hj⟩
        · exact Finset.disjoint_left.mp (hdisj_base_blk i _) hb hi
        · by_cases hij : i = j
          · subst hij; exact hnoti hj
          · exact Finset.disjoint_left.mp (hdisj_blk_pair hij _ _) hi hj
  have hS_res_disj_rev : ∀ i, C i ⊆ loopUndirectedEdges S →
      Disjoint (S_res i) ((S_res i).image OrientedEdge.reverse) := fun i hsub ↦ by
    rcases hS_res_ori i hsub with h | h <;> rw [h]
    · rw [← walkOrientedEdgeFinset_reverse]
      exact disjoint_walkOrientedEdgeFinset_reverse_of_isTrail (hc₀_cyc i).isTrail
    · rw [← walkOrientedEdgeFinset_reverse, Graph.Walk.reverse_reverse]
      exact (disjoint_walkOrientedEdgeFinset_reverse_of_isTrail (hc₀_cyc i).isTrail).symm
  have hblk_sd_img : ∀ (i : Fin m) {a : ZMod 2}, a ≠ 0 →
      (blk i 0 ∆ blk i a).image (fun d : OrientedEdge G ↦ d.1.1) = C i := fun i a ha ↦ by
    dsimp only [blk]
    by_cases hsub : C i ⊆ loopUndirectedEdges S
    · simp only [hsub, ite_true, ha, ite_false]
      have hdisj := hS_res_disj_rev i hsub
      rw [symmDiff_def, Finset.sdiff_eq_self_of_disjoint hdisj,
        Finset.sdiff_eq_self_of_disjoint hdisj.symm, Finset.image_union]
      have h1 : (S_res i).image (fun d : OrientedEdge G ↦ d.1.1) = C i := by
        rcases hS_res_ori i hsub with h | h <;> rw [h, walkOrientedEdgeFinset_image_fst]
        · exact hc₀_edges i
        · rw [walkEdgeFinset_reverse]; exact hc₀_edges i
      have h2 : ((S_res i).image OrientedEdge.reverse).image (fun d : OrientedEdge G ↦ d.1.1) =
          C i := by
        rw [Finset.image_image]; convert h1 using 2; funext d; simp
      rw [h1, h2, Finset.union_idempotent]
    · simp only [hsub, ite_false, ite_true, ha]
      rw [← Finset.bot_eq_empty, bot_symmDiff, walkOrientedEdgeFinset_image_fst, hc₀_edges i]
  have hblk_sd_card : ∀ (i : Fin m) {a b : ZMod 2}, a ≠ b →
      2 ≤ (blk i a ∆ blk i b).card ∧ (blk i a ∆ blk i b).card ≤ 2 * n := fun i a b hab ↦ by
    have h2le : 2 ≤ (C i).card := two_le_card_of_isCycleEdgeFinset (hC_cyc i)
    have hlen : (C i).card ≤ n := hC_len i
    have hcard_c : (walkOrientedEdgeFinset (c₀ i)).card = (C i).card := by
      rw [card_walkOrientedEdgeFinset_of_isTrail (hc₀_cyc i).isTrail, hc₀_edges i]
    have hsym : ∀ b' : ZMod 2, b' ≠ 0 →
        2 ≤ (blk i 0 ∆ blk i b').card ∧ (blk i 0 ∆ blk i b').card ≤ 2 * n := fun b' hb' ↦ by
      dsimp only [blk]
      by_cases hsub : C i ⊆ loopUndirectedEdges S
      · simp only [hsub, ite_true, hb', ite_false]
        have hdisj := hS_res_disj_rev i hsub
        have hcard_res : (S_res i).card = (C i).card := by
          rcases hS_res_ori i hsub with h | h <;> rw [h]
          · exact hcard_c
          · rw [walkOrientedEdgeFinset_reverse,
              Finset.card_image_of_injective _ OrientedEdge.reverse_injective, hcard_c]
        rw [symmDiff_def, Finset.sdiff_eq_self_of_disjoint hdisj,
          Finset.sdiff_eq_self_of_disjoint hdisj.symm, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ OrientedEdge.reverse_injective, hcard_res]
        omega
      · simp only [hsub, ite_false, ite_true, hb']
        rw [← Finset.bot_eq_empty, bot_symmDiff, hcard_c]
        omega
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hsym 1 one_ne_zero
    · rw [symmDiff_comm]; exact hsym 1 one_ne_zero
    · exact absurd rfl hab
  refine ⟨f, hf_zero, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hx0 : S.1 ∆ (f x).1 = target (Hamming.toHamming fun _ ↦ 0) ∆ target x := by
      rw [← congrArg Subtype.val hf_zero]
    rw [hx0, hsd_eq]
    ext e
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Hamming.ofHamming_toHamming]
    constructor
    · rintro ⟨d, ⟨i, hi, hd⟩, rfl⟩
      have hne : Hamming.ofHamming x i ≠ 0 := Ne.symm (Finset.mem_filter.mp hi).2
      refine ⟨i, hne, ?_⟩
      rw [← hblk_sd_img i hne]
      exact Finset.mem_image_of_mem _ hd
    · rintro ⟨i, hne, he⟩
      rw [← hblk_sd_img i hne] at he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact ⟨d, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩, hd⟩, rfl⟩
  · let D : Finset (Fin m) :=
      Finset.univ.filter (fun i ↦ Hamming.ofHamming x i ≠ Hamming.ofHamming y i)
    have hpw : (D : Set (Fin m)).PairwiseDisjoint
        (fun i ↦ blk i (Hamming.ofHamming x i) ∆ blk i (Hamming.ofHamming y i)) :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun d hdi hdj ↦ by
        have h1 : d.1.1 ∈ C i := by
          rcases Finset.mem_symmDiff.mp hdi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hblk_edges_sub i _ d h
        have h2 : d.1.1 ∈ C j := by
          rcases Finset.mem_symmDiff.mp hdj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact hblk_edges_sub j _ d h
        exact Finset.disjoint_left.mp (hC_disj hij) h1 h2
    have hcard : (target x ∆ target y).card =
        ∑ i ∈ D, (blk i (Hamming.ofHamming x i) ∆ blk i (Hamming.ofHamming y i)).card := by
      rw [hsd_eq x y, Finset.card_biUnion hpw]
    have hlow_nat : 2 * D.card ≤ (target x ∆ target y).card := by
      rw [hcard]
      calc 2 * D.card = ∑ _i ∈ D, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ D, (blk i (Hamming.ofHamming x i) ∆ blk i (Hamming.ofHamming y i)).card :=
            Finset.sum_le_sum fun i hi ↦ (hblk_sd_card i (Finset.mem_filter.mp hi).2).1
    have hup_nat : (target x ∆ target y).card ≤ 2 * n * D.card := by
      rw [hcard]
      calc ∑ i ∈ D, (blk i (Hamming.ofHamming x i) ∆ blk i (Hamming.ofHamming y i)).card
          ≤ ∑ _i ∈ D, (2 * n) :=
            Finset.sum_le_sum fun i hi ↦ (hblk_sd_card i (Finset.mem_filter.mp hi).2).2
        _ = 2 * n * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [OrientedLoopSpace.dist_eq]
    change 2 * dist x y ≤ ((target x ∆ target y).card : ℝ) ∧
      ((target x ∆ target y).card : ℝ) ≤ (2 * n : ℝ) * dist x y
    rw [Hamming.dist_eq_hammingDist]
    exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hup_nat⟩

/-- **Simultaneous Cycle-Toggling Hamming-Cube Embedding** (Section 7, Remark 2): in a loopless
cactus graph, given any oriented loop `S : OrientedLoopSpace G v₀` and `m` distinct cycles
`C_0, ..., C_{m-1}` of length `≤ n` all touching `S` at vertices, toggling each `C_i` yields a
`(2, 2n)`-bilipschitz embedding `HammingCube m → OrientedLoopSpace G v₀`. -/
theorem exists_hammingCube_embedding_orientedLoopSpace_of_touching_cycles
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (S : OrientedLoopSpace G v₀) {m n : ℕ}
    (C : Fin m → Finset E) (hC_inj : Function.Injective C)
    (hC_cyc : ∀ i, IsCycleEdgeFinset G (C i))
    (hC_len : ∀ i, (C i).card ≤ n)
    (hC_touch : ∀ i, loopTouchesCycle G v₀ S (C i)) :
    ∃ f : HammingCube m → OrientedLoopSpace G v₀, ∀ x y : HammingCube m,
      2 * dist x y ≤ @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f x) (f y) ∧
      @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f x) (f y) ≤
        (2 * n : ℝ) * dist x y := by
  obtain ⟨f, _, _, hdist⟩ := cactus_loop_toggle_family hG S C hC_inj hC_cyc hC_len hC_touch
  exact ⟨f, hdist⟩

/-- Single-cycle toggle in a loopless cactus graph: given any oriented loop `S` and any cycle `C`
touching `S`, toggling `C` produces `S' : OrientedLoopSpace G v₀` with
`(S.1 ∆ S'.1).image (·.1.1) = C` and `(S.1 ∆ S'.1).card ≤ 2 * C.card`. -/
theorem cactus_loop_toggle_cycle {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (S : OrientedLoopSpace G v₀) {C : Finset E} (hC : IsCycleEdgeFinset G C)
    (htouch : loopTouchesCycle G v₀ S C) :
    ∃ S' : OrientedLoopSpace G v₀,
      (S.1 ∆ S'.1).image (fun d : OrientedEdge G ↦ d.1.1) = C ∧
      (S.1 ∆ S'.1).card ≤ 2 * C.card := by
  obtain ⟨f, hf0, himg, hdist⟩ := cactus_loop_toggle_family hG S (m := 1) (n := C.card)
    (fun _ ↦ C) (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ hC) (fun _ ↦ le_rfl) (fun _ ↦ htouch)
  let x₀ : HammingCube 1 := Hamming.toHamming fun _ ↦ (0 : ZMod 2)
  let x₁ : HammingCube 1 := Hamming.toHamming fun _ ↦ (1 : ZMod 2)
  refine ⟨f x₁, ?_, ?_⟩
  · have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ Hamming.ofHamming x₁ i ≠ 0) = Finset.univ := by
      ext i; simp [x₁, Hamming.ofHamming_toHamming]
    rw [himg x₁, hfilt]
    simp
  · have hup := (hdist x₀ x₁).2
    rw [hf0, OrientedLoopSpace.dist_eq, Hamming.dist_eq_hammingDist] at hup
    have hhd : hammingDist (Hamming.ofHamming x₀) (Hamming.ofHamming x₁) = 1 := by
      rw [hammingDist]
      have hfilt : Finset.univ.filter
          (fun i : Fin 1 ↦ Hamming.ofHamming x₀ i ≠ Hamming.ofHamming x₁ i) = Finset.univ := by
        ext i; simp [x₀, x₁, Hamming.ofHamming_toHamming]
      rw [hfilt]; simp
    rw [hhd, Nat.cast_one, mul_one] at hup
    exact_mod_cast hup

end CycleToggling

/-! ## Section 2: Theorem 10 — Bounded Geometry of $L(\Gamma)$ on Cactus Graphs -/

section BoundedGeometryLoopSpace

omit [DecidableEq V] [DecidableEq E] in
private lemma exists_crossing_edge_loop {G : Graph V E} {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ (e : E) (x y : V), e ∈ p.edges ∧ G.IsLink e x y ∧ x ∈ S ∧ y ∉ S := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c e h p' ih =>
    by_cases hb : b ∈ S
    · obtain ⟨e', x, y, he', h', hx, hy⟩ := ih hb hv
      exact ⟨e', x, y, by simp [he'], h', hx, hy⟩
    · exact ⟨e, a, b, by simp, h, hu, hb⟩

/-- **Theorem 10 for $L(\Gamma)$ on cactus graphs** (Section 7, Remark 2): for any loopless cactus
graph $\Gamma$ (with no vertex-degree bound) and basepoint $v_0$, the oriented loop space
$L(\Gamma)$ has bounded geometry if and only if for every $n \in \mathbb{N}$ there is a uniform
bound $m \in \mathbb{N}$ on the number of cycles of length $\le n$ touching any loop
$S \in L(\Gamma)$ at a vertex. -/
theorem orientedLoopSpace_hasBoundedGeometry_iff_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} :
    @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace ↔
      ∀ n : ℕ, ∃ m : ℕ, ∀ S : OrientedLoopSpace G v₀,
        {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧
          loopTouchesCycle G v₀ S C}.Finite ∧
        {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧
          loopTouchesCycle G v₀ S C}.ncard ≤ m := by
  classical
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  constructor
  · -- `(→)` Bounded geometry implies uniform bound on touching cycles of length `≤ n`.
    intro hBG n
    obtain ⟨m, hm⟩ := hasBoundedGeometry_iff.mp hBG ((2 * n : ℝ) + 1) (by positivity)
    refine ⟨m, fun S ↦ ?_⟩
    let CycS : Set (Finset E) :=
      {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ loopTouchesCycle G v₀ S C}
    let g : Finset E → OrientedLoopSpace G v₀ := fun C ↦
      if h : IsCycleEdgeFinset G C ∧ loopTouchesCycle G v₀ S C then
        Classical.choose (cactus_loop_toggle_cycle hG S h.1 h.2)
      else S
    have hg_eq : ∀ {C : Finset E} (h1 : IsCycleEdgeFinset G C)
        (h2 : loopTouchesCycle G v₀ S C),
        g C = Classical.choose (cactus_loop_toggle_cycle hG S h1 h2) := fun h1 h2 ↦ by
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact absurd ⟨h1, h2⟩ h
    have hg_inj : Set.InjOn g CycS := by
      intro C₁ hC₁ C₂ hC₂ hEq
      have h1 := Classical.choose_spec (cactus_loop_toggle_cycle hG S hC₁.1 hC₁.2.2)
      have h2 := Classical.choose_spec (cactus_loop_toggle_cycle hG S hC₂.1 hC₂.2.2)
      rw [← h1.1, ← h2.1, ← hg_eq hC₁.1 hC₁.2.2, ← hg_eq hC₂.1 hC₂.2.2, hEq]
    have hg_sub : g '' CycS ⊆ openBall ((2 * n : ℝ) + 1) S := by
      rintro _ ⟨C, hC, rfl⟩
      rw [mem_openBall_iff, OrientedLoopSpace.dist_eq, hg_eq hC.1 hC.2.2]
      have hspec := Classical.choose_spec (cactus_loop_toggle_cycle hG S hC.1 hC.2.2)
      have hle : (S.1 ∆ (Classical.choose (cactus_loop_toggle_cycle hG S hC.1 hC.2.2)).1).card ≤
          2 * n := le_trans hspec.2 (Nat.mul_le_mul_left 2 hC.2.1)
      have hleR : ((S.1 ∆ (Classical.choose
          (cactus_loop_toggle_cycle hG S hC.1 hC.2.2)).1).card : ℝ) ≤ (2 * n : ℝ) := by
        exact_mod_cast hle
      linarith
    obtain ⟨hball_fin, hball_card⟩ := hm S
    have hfin : CycS.Finite := (hball_fin.subset hg_sub).of_finite_image hg_inj
    have hcard : CycS.ncard ≤ m := by
      have himg_eq : (g '' CycS).ncard = CycS.ncard := by
        rw [← hfin.coe_toFinset, ← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
        exact Finset.card_image_of_injOn (fun x hx y hy h ↦
          hg_inj (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy) h)
      calc CycS.ncard = (g '' CycS).ncard := himg_eq.symm
        _ ≤ (openBall ((2 * n : ℝ) + 1) S).ncard := Set.ncard_le_ncard hg_sub hball_fin
        _ ≤ m := hball_card
    exact ⟨hfin, hcard⟩
  · -- `(←)` Uniform bound on touching cycles implies bounded geometry.
    intro hbd
    rw [hasBoundedGeometry_iff]
    intro r hr
    let N : ℕ := Nat.ceil r
    have hrN : r ≤ (N : ℝ) := Nat.le_ceil r
    obtain ⟨m, hm⟩ := hbd N
    -- Choose a canonical oriented cycle walk for every cycle `C` in `G`.
    let fwd (C : Finset E) : Finset (OrientedEdge G) :=
      if h : IsCycleEdgeFinset G C then
        walkOrientedEdgeFinset
          (Classical.choose (Classical.choose_spec (isCycleEdgeFinset_iff.mp h)).2)
      else ∅
    let bwd (C : Finset E) : Finset (OrientedEdge G) := (fwd C).image OrientedEdge.reverse
    have hcanon_ori : ∀ (T : OrientedLoopSpace G v₀) {C : Finset E} (hC : IsCycleEdgeFinset G C),
        T.1.filter (fun d ↦ d.1.1 ∈ C) = ∅ ∨
        T.1.filter (fun d ↦ d.1.1 ∈ C) = fwd C ∨
        T.1.filter (fun d ↦ d.1.1 ∈ C) = bwd C := fun T C hC ↦ by
      have hspec := Classical.choose_spec (Classical.choose_spec (isCycleEdgeFinset_iff.mp hC)).2
      have hori := cactus_loop_cycle_orientation hG T hspec.1
      rw [hspec.2] at hori
      simpa only [fwd, bwd, hC, dite_true, walkOrientedEdgeFinset_reverse] using hori
    let touchSet (L : OrientedLoopSpace G v₀) : Set (Finset E) :=
      {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ N ∧ loopTouchesCycle G v₀ L C}
    let succSet (L : OrientedLoopSpace G v₀) : Set (OrientedLoopSpace G v₀) :=
      {L} ∪ {L' : OrientedLoopSpace G v₀ |
        ∃ C ∈ touchSet L, L'.1 = L.1 ∪ fwd C ∨ L'.1 = L.1 ∪ bwd C}
    have hsucc_bound : ∀ L : OrientedLoopSpace G v₀,
        (succSet L).Finite ∧ (succSet L).ncard ≤ 2 * m + 1 := fun L ↦ by
      obtain ⟨hLfin, hLcard⟩ := hm L
      let f₁ : Finset E → Finset (OrientedEdge G) := fun C ↦ L.1 ∪ fwd C
      let f₂ : Finset E → Finset (OrientedEdge G) := fun C ↦ L.1 ∪ bwd C
      let U : Set (Finset (OrientedEdge G)) := {L.1} ∪ (f₁ '' touchSet L) ∪ (f₂ '' touchSet L)
      have hsub : Subtype.val '' succSet L ⊆ U := by
        rintro _ ⟨L', hL', rfl⟩
        rcases hL' with rfl | ⟨C, hC, h1 | h2⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨C, hC, h1.symm⟩)
        · exact Or.inr ⟨C, hC, h2.symm⟩
      have hU_fin : U.Finite :=
        ((Set.finite_singleton L.1).union (hLfin.image f₁)).union (hLfin.image f₂)
      have hU_card : U.ncard ≤ 2 * m + 1 := by
        have h1 : ({L.1} ∪ f₁ '' touchSet L).ncard ≤ 1 + m :=
          (Set.ncard_union_le _ _).trans (by
            rw [Set.ncard_singleton]
            exact Nat.add_le_add_left ((Set.ncard_image_le hLfin).trans hLcard) 1)
        have h2 : U.ncard ≤ ({L.1} ∪ f₁ '' touchSet L).ncard + (f₂ '' touchSet L).ncard :=
          Set.ncard_union_le _ _
        have h3 : (f₂ '' touchSet L).ncard ≤ m := (Set.ncard_image_le hLfin).trans hLcard
        omega
      refine ⟨(hU_fin.subset hsub).of_finite_image Subtype.val_injective.injOn, ?_⟩
      calc (succSet L).ncard = (Subtype.val '' succSet L).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        _ ≤ U.ncard := Set.ncard_le_ncard hsub hU_fin
        _ ≤ 2 * m + 1 := hU_card
    refine ⟨(2 * m + 1) ^ N * 3 ^ m, fun S ↦ ?_⟩
    -- Build `stepSet k` iteratively from `S`.
    let stepSet : ℕ → Set (OrientedLoopSpace G v₀) :=
      Nat.rec {S} (fun _ prev ↦ ⋃ L ∈ prev, succSet L)
    have hstep_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → stepSet k₁ ⊆ stepSet k₂ := by
      intro k₁ k₂ hk
      induction hk with
      | refl => exact Set.Subset.rfl
      | @step k _ ih =>
        intro L hL
        exact Set.mem_biUnion (ih hL) (Or.inl rfl)
    have hstep_bound : ∀ k : ℕ, (stepSet k).Finite ∧ (stepSet k).ncard ≤ (2 * m + 1) ^ k := by
      intro k
      induction k with
      | zero => exact ⟨Set.finite_singleton S, by simp [stepSet]⟩
      | succ k ih =>
        obtain ⟨hfin_k, hcard_k⟩ := ih
        have hfin_s : (stepSet (k + 1)).Finite :=
          hfin_k.biUnion fun L _ ↦ (hsucc_bound L).1
        have hcard_s : (stepSet (k + 1)).ncard ≤ (2 * m + 1) ^ (k + 1) := by
          let fk : Finset (OrientedLoopSpace G v₀) := hfin_k.toFinset
          have heq : stepSet (k + 1) =
              ((fk.biUnion (fun L ↦ (hsucc_bound L).1.toFinset) : Finset _) : Set _) := by
            ext L'
            simp only [stepSet, Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion,
              Set.Finite.mem_toFinset, fk]
            exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
          rw [heq, Set.ncard_coe_finset]
          calc (fk.biUnion (fun L ↦ (hsucc_bound L).1.toFinset)).card
              ≤ ∑ L ∈ fk, ((hsucc_bound L).1.toFinset).card := Finset.card_biUnion_le
            _ ≤ ∑ _L ∈ fk, (2 * m + 1) := Finset.sum_le_sum fun L _ ↦ by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact (hsucc_bound L).2
            _ = fk.card * (2 * m + 1) := by simp
            _ = (stepSet k).ncard * (2 * m + 1) := by
                rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            _ ≤ (2 * m + 1) ^ k * (2 * m + 1) := Nat.mul_le_mul_right _ hcard_k
            _ = (2 * m + 1) ^ (k + 1) := by ring
        exact ⟨hfin_s, hcard_s⟩
    -- Every `T ∈ openBall r S` determines a reachable `L_T ∈ stepSet N`.
    obtain ⟨𝒞_S, h𝒞_S_cyc, _, h𝒞_S_uni, h𝒞_S_iff⟩ := cactus_loop_cycle_decomp hG S
    have hex_reach : ∀ T ∈ openBall r S, ∃ L ∈ stepSet N,
        L.1 = S.1 ∪ T.1.filter (fun d ↦ d.1.1 ∉ loopUndirectedEdges S) := by
      intro T hT
      rw [mem_openBall_iff, OrientedLoopSpace.dist_eq] at hT
      have hsd_le : (S.1 ∆ T.1).card ≤ N := by
        have hlt : ((S.1 ∆ T.1).card : ℝ) < (N : ℝ) := lt_of_lt_of_le hT hrN
        exact_mod_cast le_of_lt hlt
      obtain ⟨𝒞_T, h𝒞_T_cyc, h𝒞_T_pw, h𝒞_T_uni, h𝒞_T_iff⟩ := cactus_loop_cycle_decomp hG T
      let 𝒜 : Finset (Finset E) := 𝒞_T \ 𝒞_S
      have h𝒜_len : ∀ C ∈ 𝒜, C.card ≤ N := fun C hC ↦ by
        obtain ⟨hCT, hnotCS⟩ := Finset.mem_sdiff.mp hC
        have hCcyc := h𝒞_T_cyc C hCT
        have hne : S.1.filter (fun d ↦ d.1.1 ∈ C) ≠ T.1.filter (fun d ↦ d.1.1 ∈ C) := by
          intro hEq
          have hS_emp : S.1.filter (fun d ↦ d.1.1 ∈ C) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦ by
              obtain ⟨hdS, hdC⟩ := Finset.mem_filter.mp hd
              exact hnotCS ((h𝒞_S_iff C hCcyc).2.mpr ⟨d.1.1, Finset.mem_inter.mpr
                ⟨hdC, (mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, hdS, rfl⟩⟩⟩)
          have hne_T := (loop_filter_cycle_nonempty T hCcyc ((h𝒞_T_iff C hCcyc).1.mp hCT)).ne_empty
          exact hne_T (hEq.symm.trans hS_emp)
        exact (cactus_loop_symmDiff_ge_of_disagree_cycle hG S T hCcyc hne).trans hsd_le
      have h𝒜_card : 𝒜.card ≤ N := by
        have hsub_sd : 𝒜.biUnion (fun C ↦ T.1.filter (fun d ↦ d.1.1 ∈ C)) ⊆ S.1 ∆ T.1 := by
          intro d hd
          obtain ⟨C, hCA, hdC⟩ := Finset.mem_biUnion.mp hd
          obtain ⟨hdT, hdeC⟩ := Finset.mem_filter.mp hdC
          obtain ⟨hCT, hnotCS⟩ := Finset.mem_sdiff.mp hCA
          refine Finset.mem_symmDiff.mpr (Or.inr ⟨hdT, fun hdS ↦ hnotCS ?_⟩)
          exact (h𝒞_S_iff C (h𝒞_T_cyc C hCT)).2.mpr ⟨d.1.1, Finset.mem_inter.mpr
            ⟨hdeC, (mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, hdS, rfl⟩⟩⟩
        have hpw_A : (𝒜 : Set (Finset E)).PairwiseDisjoint
            (fun C ↦ T.1.filter (fun d ↦ d.1.1 ∈ C)) := fun C₁ h₁ C₂ h₂ hne ↦
          Finset.disjoint_left.mpr fun d hd₁ hd₂ ↦
            Finset.disjoint_left.mp
              (h𝒞_T_pw (Finset.mem_sdiff.mp h₁).1 (Finset.mem_sdiff.mp h₂).1 hne)
              (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2
        have h2le : ∀ C ∈ 𝒜, 1 ≤ (T.1.filter (fun d ↦ d.1.1 ∈ C)).card := fun C hCA ↦ by
          have hCT := (Finset.mem_sdiff.mp hCA).1
          have hCcyc := h𝒞_T_cyc C hCT
          exact Finset.card_pos.mpr
            (loop_filter_cycle_nonempty T hCcyc ((h𝒞_T_iff C hCcyc).1.mp hCT))
        calc 𝒜.card = ∑ _C ∈ 𝒜, 1 := by simp
          _ ≤ ∑ C ∈ 𝒜, (T.1.filter (fun d ↦ d.1.1 ∈ C)).card := Finset.sum_le_sum h2le
          _ = (𝒜.biUnion (fun C ↦ T.1.filter (fun d ↦ d.1.1 ∈ C))).card :=
              (Finset.card_biUnion hpw_A).symm
          _ ≤ (S.1 ∆ T.1).card := Finset.card_le_card hsub_sd
          _ ≤ N := hsd_le
      have hbuild : ∀ k ≤ 𝒜.card, ∃ 𝒜_k : Finset (Finset E), 𝒜_k ⊆ 𝒜 ∧ 𝒜_k.card = k ∧
          ∃ L ∈ stepSet k, L.1 = S.1 ∪ T.1.filter (fun d ↦ ∃ C ∈ 𝒜_k, d.1.1 ∈ C) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨∅, Finset.empty_subset _, rfl, S, Set.mem_singleton S, ?_⟩
          simp
        | succ k ih =>
          intro hk
          obtain ⟨𝒜_k, hsub_k, hcard_k, L, hL_step, hL_eq⟩ := ih (Nat.le_of_succ_le hk)
          have hdiff_ne : (𝒜 \ 𝒜_k).Nonempty := Finset.sdiff_nonempty.mpr fun hsub_rev ↦ by
            have := Finset.card_le_card hsub_rev; omega
          obtain ⟨C_star, hC_star⟩ := hdiff_ne
          obtain ⟨hC_star_A, _⟩ := Finset.mem_sdiff.mp hC_star
          have hC_star_T := (Finset.mem_sdiff.mp hC_star_A).1
          obtain ⟨d_star, hd_star⟩ :=
            loop_filter_cycle_nonempty T (h𝒞_T_cyc C_star hC_star_T)
              ((h𝒞_T_iff C_star (h𝒞_T_cyc C_star hC_star_T)).1.mp hC_star_T)
          obtain ⟨hd_star_T, he_star⟩ := Finset.mem_filter.mp hd_star
          let W_L : Set V := {v | v = v₀ ∨ ∃ d ∈ L.1, G.Inc d.1.1 v}
          have hU_L : loopUndirectedEdges L = loopUndirectedEdges S ∪ 𝒜_k.biUnion id := by
            ext e
            simp only [mem_loopUndirectedEdges_iff, hL_eq, Finset.mem_union, Finset.mem_filter,
              Finset.mem_biUnion, id_eq]
            constructor
            · rintro ⟨d, hdS | ⟨_, C, hCk, hdC⟩, rfl⟩
              · exact Or.inl ⟨d, hdS, rfl⟩
              · exact Or.inr ⟨C, hCk, hdC⟩
            · rintro (⟨d, hdS, rfl⟩ | ⟨C, hCk, heC⟩)
              · exact ⟨d, Or.inl hdS, rfl⟩
              · have hCT := (Finset.mem_sdiff.mp (hsub_k hCk)).1
                obtain ⟨d, hdT, hde⟩ :=
                  (mem_loopUndirectedEdges_iff T e).mp ((h𝒞_T_iff C (h𝒞_T_cyc C hCT)).1.mp hCT heC)
                exact ⟨d, Or.inr ⟨hdT, C, hCk, hde.symm ▸ heC⟩, hde⟩
          have hex_next : ∃ C ∈ 𝒜 \ 𝒜_k, loopTouchesCycle G v₀ L C := by
            by_cases hmem : d_star.1.2.1 ∈ W_L
            · exact ⟨C_star, hC_star, loopTouchesCycle_iff.mpr ⟨d_star.1.2.1, d_star.2.left_mem,
                ⟨d_star.1.1, he_star, d_star.2.inc_left⟩, hmem⟩⟩
            · obtain ⟨p, hp⟩ :=
                exists_walk_in_loop_of_touched T (Or.inr ⟨d_star, hd_star_T, d_star.2.inc_left⟩)
              obtain ⟨e, x, y, hep, hlink, hx, hy⟩ :=
                exists_crossing_edge_loop (S := W_L) p (Or.inl rfl) hmem
              have heT : e ∈ loopUndirectedEdges T := hp e hep
              rw [← h𝒞_T_uni, Finset.mem_biUnion] at heT
              obtain ⟨C, hCT, heC⟩ := heT
              have he_not_L : e ∉ loopUndirectedEdges L := fun heL ↦ by
                obtain ⟨d, hdL, hde⟩ := (mem_loopUndirectedEdges_iff L e).mp heL
                exact hy (Or.inr ⟨d, hdL, hde.symm ▸ hlink.inc_right⟩)
              have hC_not_S : C ∉ 𝒞_S := fun hCS ↦ he_not_L
                (hU_L ▸ Finset.mem_union_left _ ((h𝒞_S_iff C (h𝒞_S_cyc C hCS)).1.mp hCS heC))
              have hC_not_k : C ∉ 𝒜_k := fun hCk ↦ he_not_L
                (hU_L ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCk, heC⟩))
              exact ⟨C, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hCT, hC_not_S⟩, hC_not_k⟩,
                loopTouchesCycle_iff.mpr ⟨x, hlink.left_mem, ⟨e, heC, hlink.inc_left⟩, hx⟩⟩
          obtain ⟨C, hC_diff, hC_touch⟩ := hex_next
          obtain ⟨hCA, hC_not_k⟩ := Finset.mem_sdiff.mp hC_diff
          obtain ⟨hCT, hC_not_S⟩ := Finset.mem_sdiff.mp hCA
          have hC_cyc : IsCycleEdgeFinset G C := h𝒞_T_cyc C hCT
          have hC_disj_L : Disjoint C (loopUndirectedEdges L) := by
            rw [hU_L, Finset.disjoint_union_right]
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
              intro hne; exact hC_not_S ((h𝒞_S_iff C hC_cyc).2.mpr hne)
            · rw [Finset.disjoint_left]
              intro e heC heU
              obtain ⟨C', hC'k, heC'⟩ := Finset.mem_biUnion.mp heU
              have hne : C ≠ C' := fun hEq ↦ hC_not_k (hEq ▸ hC'k)
              exact Finset.disjoint_left.mp
                (hG.disjoint_edges_of_ne_cycles hC_cyc
                  (h𝒞_T_cyc C' (Finset.mem_sdiff.mp (hsub_k hC'k)).1) hne) heC heC'
          have hspec :=
            Classical.choose_spec (Classical.choose_spec (isCycleEdgeFinset_iff.mp hC_cyc)).2
          let c_C := Classical.choose (Classical.choose_spec (isCycleEdgeFinset_iff.mp hC_cyc)).2
          have hT_res : T.1.filter (fun d ↦ d.1.1 ∈ C) = fwd C ∨
              T.1.filter (fun d ↦ d.1.1 ∈ C) = bwd C :=
            (hcanon_ori T hC_cyc).resolve_left
              (loop_filter_cycle_nonempty T hC_cyc ((h𝒞_T_iff C hC_cyc).1.mp hCT)).ne_empty
          have hL'_ex : ∃ L' : OrientedLoopSpace G v₀,
              L'.1 = L.1 ∪ T.1.filter (fun d ↦ d.1.1 ∈ C) ∧ L' ∈ succSet L := by
            rcases hT_res with hfwd | hbwd
            · have hfwd_eq : fwd C = walkOrientedEdgeFinset c_C := by
                dsimp only [fwd, c_C]; split_ifs; rfl
              obtain ⟨L', hL'⟩ := exists_loop_union_cycle L hspec.1
                (hspec.2.symm ▸ hC_disj_L) (hspec.2.symm ▸ hC_touch)
              refine ⟨L', by rw [hL', hfwd, hfwd_eq], Or.inr ⟨C, ⟨hC_cyc, h𝒜_len C hCA, hC_touch⟩,
                Or.inl (by rw [hL', hfwd_eq])⟩⟩
            · have hbwd_eq : bwd C = walkOrientedEdgeFinset c_C.reverse := by
                dsimp only [bwd, fwd, c_C]
                split_ifs
                exact (walkOrientedEdgeFinset_reverse c_C).symm
              have hcrev : c_C.reverse.IsCycle := (Graph.Walk.isCycle_reverse c_C).mpr hspec.1
              have hcrev_e : walkEdgeFinset c_C.reverse = C := by
                rw [walkEdgeFinset_reverse, hspec.2]
              obtain ⟨L', hL'⟩ := exists_loop_union_cycle L hcrev
                (hcrev_e.symm ▸ hC_disj_L) (hcrev_e.symm ▸ hC_touch)
              refine ⟨L', by rw [hL', hbwd, hbwd_eq], Or.inr ⟨C, ⟨hC_cyc, h𝒜_len C hCA, hC_touch⟩,
                Or.inr (by rw [hL', hbwd_eq])⟩⟩
          obtain ⟨L', hL'_eq, hL'_succ⟩ := hL'_ex
          refine ⟨insert C 𝒜_k, Finset.insert_subset hCA hsub_k,
            by rw [Finset.card_insert_of_notMem hC_not_k, hcard_k], L',
            Set.mem_biUnion hL_step hL'_succ, ?_⟩
          rw [hL'_eq, hL_eq]
          ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ((hdS | ⟨hdT, C', hC'k, hdC'⟩) | ⟨hdT, hdC⟩)
            · exact Or.inl hdS
            · exact Or.inr ⟨hdT, C', Or.inr hC'k, hdC'⟩
            · exact Or.inr ⟨hdT, C, Or.inl rfl, hdC⟩
          · rintro (hdS | ⟨hdT, C', rfl | hC'k, hdC'⟩)
            · exact Or.inl (Or.inl hdS)
            · exact Or.inr ⟨hdT, hdC'⟩
            · exact Or.inl (Or.inr ⟨hdT, C', hC'k, hdC'⟩)
      obtain ⟨𝒜_all, hsub_all, hcard_all, L, hL_step, hL_eq⟩ := hbuild 𝒜.card le_rfl
      have h𝒜_eq : 𝒜_all = 𝒜 := Finset.eq_of_subset_of_card_le hsub_all (by omega)
      refine ⟨L, hstep_mono h𝒜_card hL_step, ?_⟩
      rw [hL_eq, h𝒜_eq]
      ext d; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (hdS | ⟨hdT, C, hCA, hdC⟩)
        · exact Or.inl hdS
        · obtain ⟨hCT, hnotCS⟩ := Finset.mem_sdiff.mp hCA
          refine Or.inr ⟨hdT, fun heS ↦ hnotCS ?_⟩
          exact (h𝒞_S_iff C (h𝒞_T_cyc C hCT)).2.mpr ⟨d.1.1, Finset.mem_inter.mpr ⟨hdC, heS⟩⟩
      · rintro (hdS | ⟨hdT, hnotS⟩)
        · exact Or.inl hdS
        · have heT : d.1.1 ∈ loopUndirectedEdges T := (mem_loopUndirectedEdges_iff T d.1.1).mpr
            ⟨d, hdT, rfl⟩
          rw [← h𝒞_T_uni, Finset.mem_biUnion] at heT
          obtain ⟨C, hCT, hdC⟩ := heT
          have hnotCS : C ∉ 𝒞_S := fun hCS ↦
            hnotS ((h𝒞_S_iff C (h𝒞_S_cyc C hCS)).1.mp hCS hdC)
          exact Or.inr ⟨hdT, C, Finset.mem_sdiff.mpr ⟨hCT, hnotCS⟩, hdC⟩
    -- Inject `openBall r S` into `stepSet N × (touchSet S → Fin 3)`.
    obtain ⟨hS_touch_fin, hS_touch_card⟩ := hm S
    let L_of : OrientedLoopSpace G v₀ → OrientedLoopSpace G v₀ := fun T ↦
      if h : T ∈ openBall r S then Classical.choose (hex_reach T h) else S
    let σ_of : OrientedLoopSpace G v₀ → (touchSet S → Fin 3) := fun T C ↦
      if T.1.filter (fun d ↦ d.1.1 ∈ C.1) = S.1.filter (fun d ↦ d.1.1 ∈ C.1) then 0
      else if T.1.filter (fun d ↦ d.1.1 ∈ C.1) =
          (S.1.filter (fun d ↦ d.1.1 ∈ C.1)).image OrientedEdge.reverse then 1
      else 2
    let enc : OrientedLoopSpace G v₀ → OrientedLoopSpace G v₀ × (touchSet S → Fin 3) :=
      fun T ↦ (L_of T, σ_of T)
    have henc_inj : Set.InjOn enc (openBall r S) := by
      intro T₁ hT₁ T₂ hT₂ hEq
      have hL_eq : L_of T₁ = L_of T₂ := congrArg Prod.fst hEq
      have hσ_eq : σ_of T₁ = σ_of T₂ := congrArg Prod.snd hEq
      have hL₁ := (Classical.choose_spec (hex_reach T₁ hT₁)).2
      have hL₂ := (Classical.choose_spec (hex_reach T₂ hT₂)).2
      have hL12 : S.1 ∪ T₁.1.filter (fun d ↦ d.1.1 ∉ loopUndirectedEdges S) =
          S.1 ∪ T₂.1.filter (fun d ↦ d.1.1 ∉ loopUndirectedEdges S) := by
        have h1 : L_of T₁ = Classical.choose (hex_reach T₁ hT₁) := by
          dsimp only [L_of]; split_ifs; rfl
        have h2 : L_of T₂ = Classical.choose (hex_reach T₂ hT₂) := by
          dsimp only [L_of]; split_ifs; rfl
        rw [← hL₁, ← hL₂, ← h1, ← h2, hL_eq]
      have hsd1 : (S.1 ∆ T₁.1).card ≤ N := by
        rw [mem_openBall_iff, OrientedLoopSpace.dist_eq] at hT₁
        exact_mod_cast le_of_lt (lt_of_lt_of_le hT₁ hrN)
      have hsd2 : (S.1 ∆ T₂.1).card ≤ N := by
        rw [mem_openBall_iff, OrientedLoopSpace.dist_eq] at hT₂
        exact_mod_cast le_of_lt (lt_of_lt_of_le hT₂ hrN)
      apply Subtype.ext
      ext d
      by_cases hU : d.1.1 ∈ loopUndirectedEdges S
      · rw [← h𝒞_S_uni, Finset.mem_biUnion] at hU
        obtain ⟨C, hCS, hdC⟩ := hU
        dsimp only [id_eq] at hdC
        have hCcyc : IsCycleEdgeFinset G C := h𝒞_S_cyc C hCS
        have hres_eq : T₁.1.filter (fun a ↦ a.1.1 ∈ C) = T₂.1.filter (fun a ↦ a.1.1 ∈ C) := by
          by_cases hle : C.card ≤ N
          · have hCtouch : C ∈ touchSet S :=
              ⟨hCcyc, hle, loopTouchesCycle_of_subset hCcyc ((h𝒞_S_iff C hCcyc).1.mp hCS)⟩
            have hσC := congrFun hσ_eq ⟨C, hCtouch⟩
            dsimp only [σ_of] at hσC
            have hS_ne_emp : S.1.filter (fun a ↦ a.1.1 ∈ C) ≠ ∅ :=
              (loop_filter_cycle_nonempty S hCcyc ((h𝒞_S_iff C hCcyc).1.mp hCS)).ne_empty
            have hS_tri : ∀ T : OrientedLoopSpace G v₀,
                T.1.filter (fun a ↦ a.1.1 ∈ C) = S.1.filter (fun a ↦ a.1.1 ∈ C) ∨
                T.1.filter (fun a ↦ a.1.1 ∈ C) =
                  (S.1.filter (fun a ↦ a.1.1 ∈ C)).image OrientedEdge.reverse ∨
                T.1.filter (fun a ↦ a.1.1 ∈ C) = ∅ := fun T ↦ by
              have hSori := (hcanon_ori S hCcyc).resolve_left hS_ne_emp
              rcases hSori with hS | hS <;> rcases hcanon_ori T hCcyc with hT | hT | hT
              · exact Or.inr (Or.inr hT)
              · exact Or.inl (hT.trans hS.symm)
              · exact Or.inr (Or.inl (by rw [hT, hS]))
              · exact Or.inr (Or.inr hT)
              · refine Or.inr (Or.inl ?_)
                rw [hT, hS]
                dsimp only [bwd]
                rw [Finset.image_image]
                convert (Finset.image_id (s := fwd C)).symm
                funext x; exact OrientedEdge.reverse_reverse x
              · exact Or.inl (hT.trans hS.symm)
            have hS_ne_rev : S.1.filter (fun a ↦ a.1.1 ∈ C) ≠
                (S.1.filter (fun a ↦ a.1.1 ∈ C)).image OrientedEdge.reverse := by
              intro hEq'
              obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS_ne_emp
              have harev : a ∈ (S.1.filter (fun a ↦ a.1.1 ∈ C)).image OrientedEdge.reverse :=
                hEq' ▸ ha
              obtain ⟨a', ha', ha'eq⟩ := Finset.mem_image.mp harev
              have haeq : a' = a := loop_fst_injOn S (Finset.mem_filter.mp ha').1
                (Finset.mem_filter.mp ha).1
                (by simpa using congrArg (fun z : OrientedEdge G ↦ z.1.1) ha'eq)
              exact OrientedEdge.reverse_ne_self a (haeq ▸ ha'eq)
            have hrev_ne_emp : (S.1.filter (fun a ↦ a.1.1 ∈ C)).image OrientedEdge.reverse ≠ ∅ :=
              fun hEq' ↦ hS_ne_emp (Finset.image_eq_empty.mp hEq')
            rcases hS_tri T₁ with h1 | h1 | h1 <;> rcases hS_tri T₂ with h2 | h2 | h2
            · exact h1.trans h2.symm
            · simp [h1, h2, hS_ne_rev.symm] at hσC
            · simp [h1, h2, hS_ne_emp.symm, hrev_ne_emp.symm] at hσC
            · simp [h1, h2, hS_ne_rev.symm] at hσC
            · exact h1.trans h2.symm
            · simp [h1, h2, hS_ne_rev.symm, hS_ne_emp.symm, hrev_ne_emp.symm] at hσC
            · simp [h1, h2, hS_ne_emp.symm, hrev_ne_emp.symm] at hσC
            · simp [h1, h2, hS_ne_rev.symm, hS_ne_emp.symm, hrev_ne_emp.symm] at hσC
            · exact h1.trans h2.symm
          · have hbig : ∀ T : OrientedLoopSpace G v₀, (S.1 ∆ T.1).card ≤ N →
                S.1.filter (fun a ↦ a.1.1 ∈ C) = T.1.filter (fun a ↦ a.1.1 ∈ C) := fun T hsd ↦ by
              by_contra hne
              have := cactus_loop_symmDiff_ge_of_disagree_cycle hG S T hCcyc hne; omega
            exact (hbig T₁ hsd1).symm.trans (hbig T₂ hsd2)
        simpa [hdC] using congrArg (d ∈ ·) hres_eq
      · have hd_not_S : d ∉ S.1 := fun hdS ↦
          hU ((mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, hdS, rfl⟩)
        have hiff := Finset.ext_iff.mp hL12 d
        simp only [Finset.mem_union, Finset.mem_filter, hd_not_S, false_or, hU, not_false_eq_true,
          and_true] at hiff
        exact hiff
    have henc_sub : enc '' openBall r S ⊆ (stepSet N) ×ˢ (Set.univ : Set (touchSet S → Fin 3)) := by
      rintro _ ⟨T, hT, rfl⟩
      refine ⟨?_, Set.mem_univ _⟩
      simp only [enc, L_of, hT, dite_true]
      exact (Classical.choose_spec (hex_reach T hT)).1
    let _ : Fintype (touchSet S) := hS_touch_fin.fintype
    have hfun_fin : (Set.univ : Set (touchSet S → Fin 3)).Finite := Set.finite_univ
    have hprod_fin : ((stepSet N) ×ˢ (Set.univ : Set (touchSet S → Fin 3))).Finite :=
      (hstep_bound N).1.prod hfun_fin
    have hfun_card : (Set.univ : Set (touchSet S → Fin 3)).ncard ≤ 3 ^ m := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      have htc' : Fintype.card (touchSet S) ≤ m := by
        have h1 : Fintype.card (touchSet S) = hS_touch_fin.toFinset.card := by
          rw [Set.Finite.card_toFinset]
        rw [h1, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact hS_touch_card
      exact Nat.pow_le_pow_right (by omega) htc'
    have hball_fin : (openBall r S).Finite := (hprod_fin.subset henc_sub).of_finite_image henc_inj
    have himg_eq : (enc '' openBall r S).ncard = (openBall r S).ncard := by
      rw [← hball_fin.coe_toFinset, ← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact Finset.card_image_of_injOn (fun x hx y hy h ↦
        henc_inj (hball_fin.mem_toFinset.mp hx) (hball_fin.mem_toFinset.mp hy) h)
    refine ⟨hball_fin, ?_⟩
    calc (openBall r S).ncard = (enc '' openBall r S).ncard := himg_eq.symm
      _ ≤ ((stepSet N) ×ˢ (Set.univ : Set (touchSet S → Fin 3))).ncard :=
          Set.ncard_le_ncard henc_sub hprod_fin
      _ = (stepSet N).ncard * (Set.univ : Set (touchSet S → Fin 3)).ncard := Set.ncard_prod
      _ ≤ (2 * m + 1) ^ N * 3 ^ m := Nat.mul_le_mul (hstep_bound N).2 hfun_card

end BoundedGeometryLoopSpace

/-! ## Section 3: Theorem 11 & Theorem 12 for $L(\Gamma)$ on Cactus Graphs -/

section PropertyAAndObstructions

/-- Level-$n$ cycle equivalence on `OrientedLoopSpace G v₀`: `S ∼_n T` iff `S` and `T` agree on
the restriction to every cycle of length `> n`. -/
def loopEquivAtLevel (G : Graph V E) (v₀ : V) (n : ℕ) (S T : OrientedLoopSpace G v₀) : Prop :=
  ∀ C : Finset E, IsCycleEdgeFinset G C → n < C.card →
    S.1.filter (fun d ↦ d.1.1 ∈ C) = T.1.filter (fun d ↦ d.1.1 ∈ C)

theorem loopEquivAtLevel_def (G : Graph V E) (v₀ : V) (n : ℕ) (S T : OrientedLoopSpace G v₀) :
    loopEquivAtLevel G v₀ n S T =
      (∀ C : Finset E, IsCycleEdgeFinset G C → n < C.card →
        S.1.filter (fun d ↦ d.1.1 ∈ C) = T.1.filter (fun d ↦ d.1.1 ∈ C)) := by rfl

@[simp] theorem loopEquivAtLevel_iff {G : Graph V E} {v₀ : V} {n : ℕ}
    {S T : OrientedLoopSpace G v₀} :
    loopEquivAtLevel G v₀ n S T ↔
      ∀ C : Finset E, IsCycleEdgeFinset G C → n < C.card →
        S.1.filter (fun d ↦ d.1.1 ∈ C) = T.1.filter (fun d ↦ d.1.1 ∈ C) := by rfl

/-- **Theorem 11 (forward direction)** for $L(\Gamma)$ on cactus graphs (Section 7, Remark 2):
bounded geometry implies weight-free property $\mathrm{A}$. -/
theorem orientedLoopSpace_hasWeightFreePropertyA_of_hasBoundedGeometry_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (hBG : @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace) :
    @HasWeightFreePropertyA (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace _ := by
  classical
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  rw [hasWeightFreePropertyA_iff]
  intro R hR ε hε
  let n : ℕ := Nat.ceil R
  have hRn : R ≤ (n : ℝ) := Nat.le_ceil R
  obtain ⟨m, hm⟩ := (orientedLoopSpace_hasBoundedGeometry_iff_of_cactus hG).mp hBG n
  let rad : ℝ := (4 * m * n : ℕ) + 1
  have hrad_pos : 0 < rad := by positivity
  -- Any two `∼_n`-equivalent loops have distance at most `4 * m * n`.
  have hdiam : ∀ S T : OrientedLoopSpace G v₀,
      loopEquivAtLevel G v₀ n S T → (S.1 ∆ T.1).card ≤ 4 * m * n := by
    intro S T heq
    obtain ⟨𝒞_S, h𝒞_S_cyc, _, h𝒞_S_uni, h𝒞_S_iff⟩ := cactus_loop_cycle_decomp hG S
    obtain ⟨𝒞_T, h𝒞_T_cyc, _, h𝒞_T_uni, h𝒞_T_iff⟩ := cactus_loop_cycle_decomp hG T
    let 𝒟 : Finset (Finset E) :=
      (𝒞_S ∪ 𝒞_T).filter (fun C ↦ S.1.filter (fun d ↦ d.1.1 ∈ C) ≠ T.1.filter (fun d ↦ d.1.1 ∈ C))
    have h𝒟_sub_S_or_T : ∀ C ∈ 𝒟,
        IsCycleEdgeFinset G C ∧ C.card ≤ n ∧
          (loopTouchesCycle G v₀ S C ∨ loopTouchesCycle G v₀ T C) := fun C hC ↦ by
      obtain ⟨hCu, hne⟩ := Finset.mem_filter.mp hC
      have hCcyc : IsCycleEdgeFinset G C :=
        (Finset.mem_union.mp hCu).elim (h𝒞_S_cyc C) (h𝒞_T_cyc C)
      have hCle : C.card ≤ n := by
        by_contra hgt; exact hne ((loopEquivAtLevel_iff.mp heq) C hCcyc (lt_of_not_ge hgt))
      have htouch : loopTouchesCycle G v₀ S C ∨ loopTouchesCycle G v₀ T C :=
        (Finset.mem_union.mp hCu).elim
          (fun hCS ↦ Or.inl (loopTouchesCycle_of_subset hCcyc ((h𝒞_S_iff C hCcyc).1.mp hCS)))
          (fun hCT ↦ Or.inr (loopTouchesCycle_of_subset hCcyc ((h𝒞_T_iff C hCcyc).1.mp hCT)))
      exact ⟨hCcyc, hCle, htouch⟩
    have h𝒟_card : 𝒟.card ≤ 2 * m := by
      let touchS : Set (Finset E) :=
        {C | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ loopTouchesCycle G v₀ S C}
      let touchT : Set (Finset E) :=
        {C | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ loopTouchesCycle G v₀ T C}
      have hsub : (𝒟 : Set (Finset E)) ⊆ touchS ∪ touchT := by
        intro C hC
        obtain ⟨hcyc, hle, hS | hT⟩ := h𝒟_sub_S_or_T C (Finset.mem_coe.mp hC)
        · exact Or.inl ⟨hcyc, hle, hS⟩
        · exact Or.inr ⟨hcyc, hle, hT⟩
      have hfinU : (touchS ∪ touchT).Finite := (hm S).1.union (hm T).1
      calc 𝒟.card = (𝒟 : Set (Finset E)).ncard := (Set.ncard_coe_finset 𝒟).symm
        _ ≤ (touchS ∪ touchT).ncard := Set.ncard_le_ncard hsub hfinU
        _ ≤ touchS.ncard + touchT.ncard := Set.ncard_union_le touchS touchT
        _ ≤ m + m := Nat.add_le_add (hm S).2 (hm T).2
        _ = 2 * m := by omega
    have hsd_sub : S.1 ∆ T.1 ⊆
        𝒟.biUnion (fun C ↦ S.1.filter (fun d ↦ d.1.1 ∈ C) ∆ T.1.filter (fun d ↦ d.1.1 ∈ C)) := by
      intro d hd
      have hd_union : d.1.1 ∈ loopUndirectedEdges S ∪ loopUndirectedEdges T := by
        rcases Finset.mem_symmDiff.mp hd with ⟨hdS, _⟩ | ⟨hdT, _⟩
        · exact Finset.mem_union_left _ ((mem_loopUndirectedEdges_iff S d.1.1).mpr ⟨d, hdS, rfl⟩)
        · exact Finset.mem_union_right _ ((mem_loopUndirectedEdges_iff T d.1.1).mpr ⟨d, hdT, rfl⟩)
      have hexC : ∃ C ∈ 𝒞_S ∪ 𝒞_T, d.1.1 ∈ C := by
        rcases Finset.mem_union.mp hd_union with hS | hT
        · rw [← h𝒞_S_uni, Finset.mem_biUnion] at hS
          obtain ⟨C, hCS, hdC⟩ := hS
          exact ⟨C, Finset.mem_union_left _ hCS, hdC⟩
        · rw [← h𝒞_T_uni, Finset.mem_biUnion] at hT
          obtain ⟨C, hCT, hdC⟩ := hT
          exact ⟨C, Finset.mem_union_right _ hCT, hdC⟩
      obtain ⟨C, hCu, hdC⟩ := hexC
      have hd_sdC : d ∈ S.1.filter (fun a ↦ a.1.1 ∈ C) ∆ T.1.filter (fun a ↦ a.1.1 ∈ C) := by
        rw [Finset.mem_symmDiff] at hd ⊢
        rcases hd with ⟨hdS, hnotT⟩ | ⟨hdT, hnotS⟩
        · exact Or.inl ⟨Finset.mem_filter.mpr ⟨hdS, hdC⟩, fun h ↦ hnotT (Finset.mem_filter.mp h).1⟩
        · exact Or.inr ⟨Finset.mem_filter.mpr ⟨hdT, hdC⟩, fun h ↦ hnotS (Finset.mem_filter.mp h).1⟩
      have hneC : S.1.filter (fun a ↦ a.1.1 ∈ C) ≠ T.1.filter (fun a ↦ a.1.1 ∈ C) := by
        intro hEq; rw [hEq, symmDiff_self] at hd_sdC; exact Finset.notMem_empty d hd_sdC
      exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hCu, hneC⟩, hd_sdC⟩
    have hblk_card : ∀ C ∈ 𝒟,
        (S.1.filter (fun d ↦ d.1.1 ∈ C) ∆ T.1.filter (fun d ↦ d.1.1 ∈ C)).card ≤ 2 * n := by
      intro C hC
      have hle : C.card ≤ n := (h𝒟_sub_S_or_T C hC).2.1
      have hfilt_le : ∀ L : OrientedLoopSpace G v₀,
          (L.1.filter (fun d ↦ d.1.1 ∈ C)).card ≤ C.card := fun L ↦ by
        have himg : (L.1.filter (fun d ↦ d.1.1 ∈ C)).image
            (fun d : OrientedEdge G ↦ d.1.1) ⊆ C := fun _ he ↦ by
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          exact (Finset.mem_filter.mp hd).2
        calc (L.1.filter (fun d ↦ d.1.1 ∈ C)).card
            = ((L.1.filter (fun d ↦ d.1.1 ∈ C)).image
                (fun d : OrientedEdge G ↦ d.1.1)).card :=
              (Finset.card_image_of_injOn
                ((loop_fst_injOn L).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
          _ ≤ C.card := Finset.card_le_card himg
      have hS_card := hfilt_le S
      have hT_card := hfilt_le T
      calc (S.1.filter (fun d ↦ d.1.1 ∈ C) ∆ T.1.filter (fun d ↦ d.1.1 ∈ C)).card
          ≤ (S.1.filter (fun d ↦ d.1.1 ∈ C) ∪ T.1.filter (fun d ↦ d.1.1 ∈ C)).card :=
            Finset.card_le_card Finset.symmDiff_subset_union
        _ ≤ (S.1.filter (fun d ↦ d.1.1 ∈ C)).card + (T.1.filter (fun d ↦ d.1.1 ∈ C)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 * n := by omega
    calc (S.1 ∆ T.1).card
        ≤ (𝒟.biUnion (fun C ↦ S.1.filter (fun d ↦ d.1.1 ∈ C) ∆
            T.1.filter (fun d ↦ d.1.1 ∈ C))).card := Finset.card_le_card hsd_sub
      _ ≤ ∑ C ∈ 𝒟, (S.1.filter (fun d ↦ d.1.1 ∈ C) ∆ T.1.filter (fun d ↦ d.1.1 ∈ C)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ 𝒟, (2 * n) := Finset.sum_le_sum hblk_card
      _ = 𝒟.card * (2 * n) := by simp
      _ ≤ (2 * m) * (2 * n) := Nat.mul_le_mul_right _ h𝒟_card
      _ = 4 * m * n := by ring
  -- Finiteness of each `∼_n` equivalence class.
  obtain ⟨_, hball_fin⟩ := hasBoundedGeometry_iff.mp hBG rad hrad_pos
  have hclass_sub : ∀ S : OrientedLoopSpace G v₀,
      {T : OrientedLoopSpace G v₀ | loopEquivAtLevel G v₀ n S T} ⊆ openBall rad S := fun S T hT ↦ by
    rw [mem_openBall_iff, OrientedLoopSpace.dist_eq]
    have hle : ((S.1 ∆ T.1).card : ℝ) ≤ ((4 * m * n : ℕ) : ℝ) := by exact_mod_cast hdiam S T hT
    dsimp only [rad]; linarith
  have hclass_fin : ∀ S : OrientedLoopSpace G v₀,
      {T : OrientedLoopSpace G v₀ | loopEquivAtLevel G v₀ n S T}.Finite := fun S ↦
    (hball_fin S).1.subset (hclass_sub S)
  let A : OrientedLoopSpace G v₀ → Finset (OrientedLoopSpace G v₀) :=
    fun S ↦ (hclass_fin S).toFinset
  refine ⟨rad, hrad_pos, A, ?_, ?_, ?_⟩
  · intro S
    exact ⟨S, (Set.Finite.mem_toFinset _).mpr fun _ _ _ ↦ rfl⟩
  · intro S T hdist
    have heq : loopEquivAtLevel G v₀ n S T := by
      rw [loopEquivAtLevel_iff]
      intro C hC hgt
      by_contra hne
      have h1 := cactus_loop_symmDiff_ge_of_disagree_cycle hG S T hC hne
      rw [OrientedLoopSpace.dist_eq] at hdist
      have h2 : (C.card : ℝ) ≤ (n : ℝ) := le_trans (by exact_mod_cast h1) (hdist.trans hRn)
      have h3 : C.card ≤ n := by exact_mod_cast h2
      omega
    have hAeq : A S = A T := by
      ext U
      simp only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, loopEquivAtLevel_iff]
      exact ⟨fun hSU C hC hgt ↦ (heq C hC hgt).symm.trans (hSU C hC hgt),
        fun hTU C hC hgt ↦ (heq C hC hgt).trans (hTU C hC hgt)⟩
    rw [hAeq, Finset.inter_self, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty,
      Nat.cast_zero, zero_div]
    exact ⟨⟨T, (Set.Finite.mem_toFinset _).mpr fun _ _ _ ↦ rfl⟩, hε⟩
  · intro S T hT
    exact hclass_sub S ((Set.Finite.mem_toFinset _).mp hT)

/-- **Theorem 11 (forward direction)** for $L(\Gamma)$ on cactus graphs: bounded geometry implies
Yu's property $\mathrm{A}$. -/
theorem orientedLoopSpace_hasPropertyA_of_hasBoundedGeometry_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (hBG : @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace) :
    @HasPropertyA (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace _ := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  exact (orientedLoopSpace_hasWeightFreePropertyA_of_hasBoundedGeometry_of_cactus
    hG hBG).hasPropertyA

/-- Failure of bounded geometry for $L(\Gamma)$ on a loopless cactus graph produces uniform
`(2, 2n)`-bilipschitz embeddings of Hamming cubes `HammingCube m` for all `m ∈ ℕ`. -/
theorem exists_hammingCube_embeddings_orientedLoopSpace_of_not_hasBoundedGeometry_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (hnotBG : ¬ @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (f : ∀ m : ℕ, HammingCube m → OrientedLoopSpace G v₀),
      (∀ (m : ℕ) (x y : HammingCube m),
        2 * dist x y ≤ @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f m x) (f m y)) ∧
      (∀ (m : ℕ) (x y : HammingCube m),
        @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f m x) (f m y) ≤
          (2 * n : ℝ) * dist x y) := by
  classical
  have hunb : ∃ n : ℕ, ∀ m : ℕ, ∃ S : OrientedLoopSpace G v₀,
      ¬ ({C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧
            loopTouchesCycle G v₀ S C}.Finite ∧
         {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧
            loopTouchesCycle G v₀ S C}.ncard ≤ m) := by
    by_contra hall
    push Not at hall
    exact hnotBG ((orientedLoopSpace_hasBoundedGeometry_iff_of_cactus hG).mpr hall)
  obtain ⟨n, hn_unb⟩ := hunb
  have hex_finset : ∀ m : ℕ, ∃ (S : OrientedLoopSpace G v₀) (ℱ : Finset (Finset E)),
      ℱ.card = m ∧ ∀ C ∈ ℱ, IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ loopTouchesCycle G v₀ S C := by
    intro m
    obtain ⟨S, hS⟩ := hn_unb m
    let CycS : Set (Finset E) :=
      {C : Finset E | IsCycleEdgeFinset G C ∧ C.card ≤ n ∧ loopTouchesCycle G v₀ S C}
    by_cases hfin : CycS.Finite
    · have hgt : m < CycS.ncard := by
        by_contra hle; push Not at hle; exact hS ⟨hfin, hle⟩
      have hcard_toFinset : m ≤ hfin.toFinset.card := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; omega
      obtain ⟨ℱ, hℱsub, hℱcard⟩ := Finset.exists_subset_card_eq hcard_toFinset
      exact ⟨S, ℱ, hℱcard, fun C hC ↦ (Set.Finite.mem_toFinset hfin).mp (hℱsub hC)⟩
    · obtain ⟨ℱ, hℱsub, hℱcard⟩ := Set.Infinite.exists_subset_card_eq hfin m
      exact ⟨S, ℱ, hℱcard, fun C hC ↦ hℱsub (Finset.mem_coe.mpr hC)⟩
  have hn2 : 2 ≤ n := by
    obtain ⟨S, ℱ, hcard1, hmem⟩ := hex_finset 1
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < ℱ.card)
    have h1 := two_le_card_of_isCycleEdgeFinset (hmem C hC).1
    have h2 := (hmem C hC).2.1
    omega
  have hex_f : ∀ m : ℕ, ∃ f : HammingCube m → OrientedLoopSpace G v₀, ∀ x y : HammingCube m,
      2 * dist x y ≤ @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f x) (f y) ∧
      @dist _ (OrientedLoopSpace.metricSpace G v₀).toDist (f x) (f y) ≤ (2 * n : ℝ) * dist x y := by
    intro m
    obtain ⟨S, ℱ, hℱcard, hℱmem⟩ := hex_finset m
    let e : Fin m ≃ ℱ := (Fintype.equivFinOfCardEq (by simp [hℱcard])).symm
    let C : Fin m → Finset E := fun i ↦ (e i).1
    have hC_inj : Function.Injective C := fun i j hEq ↦ e.injective (Subtype.ext hEq)
    exact exists_hammingCube_embedding_orientedLoopSpace_of_touching_cycles hG S C hC_inj
      (fun i ↦ (hℱmem _ (e i).2).1) (fun i ↦ (hℱmem _ (e i).2).2.1)
      (fun i ↦ (hℱmem _ (e i).2).2.2)
  refine ⟨n, hn2, fun m ↦ Classical.choose (hex_f m),
    fun m x y ↦ (Classical.choose_spec (hex_f m) x y).1,
    fun m x y ↦ (Classical.choose_spec (hex_f m) x y).2⟩

/-- **Theorem 11 (converse direction)** for $L(\Gamma)$ on cactus graphs (Section 7, Remark 2):
for any loopless cactus graph $\Gamma$ (with no vertex-degree bound), the Higson–Roe condition
for $L(\Gamma)$ implies bounded geometry. -/
theorem orientedLoopSpace_hasBoundedGeometry_of_satisfiesHigsonRoe_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (hHR : @SatisfiesHigsonRoe (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace) :
    @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  by_contra hnotBG
  obtain ⟨n, hn, f, hf_low, hf_up⟩ :=
    exists_hammingCube_embeddings_orientedLoopSpace_of_not_hasBoundedGeometry_of_cactus hG hnotBG
  have h2le : (2 : ℝ) ≤ (2 * n : ℝ) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact not_satisfiesHigsonRoe_of_hammingCube_embeddings_of_pos
    (c := 2) (R := (2 * n : ℝ)) (by norm_num) h2le f hf_low hf_up hHR

/-- **Theorem 11 for $L(\Gamma)$ on cactus graphs** (Section 7, Remark 2): for any loopless cactus
graph $\Gamma$ (with no vertex-degree bound), bounded geometry, Yu's property $\mathrm{A}$, and
the Higson–Roe condition are equivalent for the oriented loop space $L(\Gamma)$. -/
theorem orientedLoopSpace_thmain_tfae_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} :
    List.TFAE [
      @HasBoundedGeometry (OrientedLoopSpace G v₀)
        (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace,
      @HasPropertyA (OrientedLoopSpace G v₀)
        (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace _,
      @SatisfiesHigsonRoe (OrientedLoopSpace G v₀)
        (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace] := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  tfae_have 1 → 2 := orientedLoopSpace_hasPropertyA_of_hasBoundedGeometry_of_cactus hG
  tfae_have 2 → 3 := fun hA ↦ hA.satisfiesHigsonRoe
  tfae_have 3 → 1 := orientedLoopSpace_hasBoundedGeometry_of_satisfiesHigsonRoe_of_cactus hG
  tfae_finish

/-- Equivalence of bounded geometry and property $\mathrm{A}$ for $L(\Gamma)$ on any loopless
cactus graph $\Gamma$ (Section 7, Remark 2). -/
theorem orientedLoopSpace_hasBoundedGeometry_iff_hasPropertyA_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} :
    @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace ↔
      @HasPropertyA (OrientedLoopSpace G v₀)
        (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace _ :=
  (orientedLoopSpace_thmain_tfae_of_cactus hG).out 1 2

/-- Equivalence of bounded geometry and the Higson–Roe condition for $L(\Gamma)$ on any loopless
cactus graph $\Gamma$ (Section 7, Remark 2). -/
theorem orientedLoopSpace_hasBoundedGeometry_iff_satisfiesHigsonRoe_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V} :
    @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace ↔
      @SatisfiesHigsonRoe (OrientedLoopSpace G v₀)
        (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace :=
  (orientedLoopSpace_thmain_tfae_of_cactus hG).out 1 3

/-- **Theorem 12 for $L(\Gamma)$ on cactus graphs** (Section 7, Remarks 1–2): for any loopless
cactus graph $\Gamma$ (with no vertex-degree bound), if $L(\Gamma)$ does not have bounded geometry,
then $L(\Gamma)$ contains a subset $W \subseteq L(\Gamma)$ of bounded geometry without Yu's
property $\mathrm{A}$. -/
theorem orientedLoopSpace_exists_boundedGeometry_not_hasPropertyA_of_cactus
    {G : Graph V E} [G.Loopless] (hG : IsCactusGraph G) {v₀ : V}
    (hnotBG : ¬ @HasBoundedGeometry (OrientedLoopSpace G v₀)
      (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace) :
    ∃ W : Set (OrientedLoopSpace G v₀),
      @HasBoundedGeometry W
        (@Subtype.pseudoMetricSpace (OrientedLoopSpace G v₀)
          (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace (· ∈ W)) ∧
      ¬ @HasPropertyA W
        (@Subtype.pseudoMetricSpace (OrientedLoopSpace G v₀)
          (OrientedLoopSpace.metricSpace G v₀).toPseudoMetricSpace (· ∈ W))
        (@Subtype.instDecidableEq (OrientedLoopSpace G v₀) (· ∈ W) inferInstance) := by
  let _ : MetricSpace (OrientedLoopSpace G v₀) := OrientedLoopSpace.metricSpace G v₀
  obtain ⟨n, hn, f, hf_low, hf_up⟩ :=
    exists_hammingCube_embeddings_orientedLoopSpace_of_not_hasBoundedGeometry_of_cactus hG hnotBG
  have h2le : (2 : ℝ) ≤ (2 * n : ℝ) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact exists_boundedGeometry_not_hasPropertyA_of_hammingCube_embeddings_of_pos
    (c := 2) (R := (2 * n : ℝ)) (by norm_num) h2le f hf_low hf_up

end PropertyAAndObstructions

end Papers.arxiv_2511_15855
