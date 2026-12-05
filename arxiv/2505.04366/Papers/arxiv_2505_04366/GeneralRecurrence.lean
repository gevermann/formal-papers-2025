module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.TreeSupremum

/-!
# General Zero-Free Disks for the Forest Polynomial of Bounded-Degree Graphs

Formalization of Section 4 (`\label{sec:general}`, Theorem 4.2 `\label{thm:main general}`, and
Proposition 4.3 `\label{prop:bound general}`) of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

Re-exports:
- `Papers.arxiv_2505_04366.BCFContraction` (`IsBCFRootedTreeAt`,
  `forestPolynomial_eq_finsum_bcfRootedTree`)
- `Papers.arxiv_2505_04366.TreeSupremum` (`maxLargeRootedTreeGenFun`, Eq. `(4.2)`,
  and `forestPolynomial_aeval_ne_zero_of_maxDegree_le_two`).

## Main declarations

- **General zero-free disks**:
  `forestPolynomial_aeval_ne_zero_of_girth`,
  `forestPolynomial_aeval_ne_zero_of_prod_le`,
  `forestPolynomial_aeval_ne_zero_of_prod_le_Ioc`,
  `completeGraph_fin_four_forestPolynomial_ne_zero_witness`.

## Source correspondence

- `\label{lem:expand G/e}`: re-exported from `Papers.arxiv_2505_04366.BCFContraction`.
- Eq. `(4.2)` ($t_{\Delta, g, i}(b)$): re-exported from `Papers.arxiv_2505_04366.TreeSupremum`.
- `\label{thm:main general}`: `forestPolynomial_aeval_ne_zero_of_girth`.
- `\label{prop:bound general}`: `forestPolynomial_aeval_ne_zero_of_prod_le`,
  `forestPolynomial_aeval_ne_zero_of_prod_le_Ioc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

section MainGeneral

private lemma degree_induce_le' {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x ≤ G.degree x.1 := by
  let emb : (G.induce S).neighborSet x ↪ G.neighborSet x.1 :=
    ⟨fun w ↦ ⟨w.1.1, w.2⟩, fun a b h ↦
      Subtype.ext (Subtype.ext (congrArg (fun y : G.neighborSet x.1 ↦ (y : V)) h))⟩
  have h := Fintype.card_le_of_injective emb emb.injective
  rwa [card_neighborSet_eq_degree, card_neighborSet_eq_degree] at h

private lemma maxDegree_induce_le' {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun x ↦
    (degree_induce_le' G S x).trans (G.degree_le_maxDegree x.1)

private lemma maxDegree_le_of_le' {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hle : G₁ ≤ G₂) :
    G₁.maxDegree ≤ G₂.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card fun w hw ↦
      (G₂.mem_neighborFinset v w).mpr (hle ((G₁.mem_neighborFinset v w).mp hw))).trans
      (G₂.degree_le_maxDegree v)

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  let emb : (G.induce S).edgeSet ↪ G.edgeSet :=
    ⟨fun e ↦ ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e₀, he₀⟩; induction e₀ using Sym2.ind with | _ a b =>
        exact G.mem_edgeSet.mpr ((G.induce S).mem_edgeSet.mp he₀)⟩,
      fun a b h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective
        (congrArg Subtype.val h))⟩
  have h := Fintype.card_le_of_injective emb emb.injective
  rwa [Fintype.card_of_subtype (G.induce S).edgeFinset (fun _ ↦ (G.induce S).mem_edgeFinset),
    Fintype.card_of_subtype G.edgeFinset (fun _ ↦ G.mem_edgeFinset)] at h

private lemma isLargeRootedTreeAt_of_inter_neighborSet {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {g : ℕ} (hegirth : (g : ℕ∞) ≤ G.egirth) {T : Set (Sym2 V)}
    (hT : IsRootedTreeAt (G.deleteEdges {s(u, v)}) u T)
    (hinter : (rootedTreeVerts u T ∩ (G.deleteEdges {s(u, v)}).neighborSet v).Nonempty) :
    IsLargeRootedTreeAt (G.deleteEdges {s(u, v)}) u (g - 2) T := by
  classical
  have hleG : SimpleGraph.fromEdgeSet T ≤ G :=
    hT.fromEdgeSet_le.trans (G.deleteEdges_le _)
  have hnot_uv : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet T).Walk a b),
      s(v, u) ∉ (q.mapLe hleG).edges := by
    intro a b q hm
    rw [Walk.edges_mapLe_eq_edges] at hm
    have hed := q.edges_subset_edgeSet hm
    rw [SimpleGraph.edgeSet_fromEdgeSet] at hed
    have hed' := hT.subset_edgeSet hed.1
    rw [edgeSet_deleteEdges] at hed'
    exact hed'.2 (Set.mem_singleton_iff.mpr Sym2.eq_swap)
  obtain ⟨w, hwS, hwN⟩ := hinter
  obtain ⟨hadjG_vw, hne_vw⟩ := deleteEdges_adj.mp hwN
  obtain ⟨p, hp, hlen⟩ := (mem_rootedTreeVerts_iff.mp hwS).exists_path_of_dist
  let pG : G.Walk u w := p.mapLe hleG
  have hpG : pG.IsPath := hp.mapLe hleG
  by_cases hvs : v ∈ pG.support
  · rw [Walk.support_mapLe_eq_support] at hvs
    have hrv : (SimpleGraph.fromEdgeSet T).Reachable u v := by
      have hwalk : ∀ {a b : V} (r : (SimpleGraph.fromEdgeSet T).Walk a b),
          v ∈ r.support → (SimpleGraph.fromEdgeSet T).Reachable a v := by
        intro a b r hv'; induction r with
        | nil =>
          simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv'
          subst hv'; rfl
        | cons hadj_r s ih =>
          exact (List.mem_cons.mp hv').elim (fun h ↦ h ▸ Reachable.refl _)
            fun h ↦ hadj_r.reachable.trans (ih h)
      exact hwalk p hvs
    obtain ⟨q, hq, hqlen⟩ := hrv.exists_path_of_dist
    let qG : G.Walk u v := q.mapLe hleG
    have hc : (Walk.cons hadj.symm qG).IsCycle :=
      (Walk.cons_isCycle_iff qG hadj.symm).mpr ⟨hq.mapLe hleG, hnot_uv q⟩
    have hgle : (g : ℕ∞) ≤ ((Walk.cons hadj.symm qG).length : ℕ) :=
      hegirth.trans hc.egirth_le_length
    have hnat : g ≤ (SimpleGraph.fromEdgeSet T).dist u v + 1 := by
      have hlen_c : (Walk.cons hadj.symm qG).length = (SimpleGraph.fromEdgeSet T).dist u v + 1 := by
        simp [qG, hqlen, add_comm]
      rw [hlen_c] at hgle; exact_mod_cast hgle
    exact isLargeRootedTreeAt_iff.mpr ⟨hT, v, hrv, by omega⟩
  · let qG : G.Walk u v := pG.concat hadjG_vw.symm
    have hqG : qG.IsPath := Walk.IsPath.concat hpG hvs hadjG_vw.symm
    have hnot_qG : s(v, u) ∉ qG.edges := by
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (hm | heq)
      · exact hnot_uv p hm
      · exact hne_vw (Set.mem_singleton_iff.mpr
          ((Sym2.eq_swap.trans heq.symm).trans Sym2.eq_swap))
    have hc : (Walk.cons hadj.symm qG).IsCycle :=
      (Walk.cons_isCycle_iff qG hadj.symm).mpr ⟨hqG, hnot_qG⟩
    have hgle : (g : ℕ∞) ≤ ((Walk.cons hadj.symm qG).length : ℕ) :=
      hegirth.trans hc.egirth_le_length
    have hnat : g ≤ (SimpleGraph.fromEdgeSet T).dist u w + 2 := by
      have hlen_c : (Walk.cons hadj.symm qG).length = (SimpleGraph.fromEdgeSet T).dist u w + 2 := by
        simp [qG, pG, hlen, add_assoc]
      rw [hlen_c] at hgle; exact_mod_cast hgle
    exact isLargeRootedTreeAt_iff.mpr ⟨hT, w, mem_rootedTreeVerts_iff.mp hwS, by omega⟩

private lemma exists_boundary_vertex_in_tree {V : Type*} {G₀ : SimpleGraph V} {u : V}
    {T : Set (Sym2 V)} (hT : IsRootedTreeAt G₀ u T) {W : Set V}
    (hne : (W ∩ rootedTreeVerts u T).Nonempty) (hu_not : u ∉ W) :
    ∃ b ∈ W ∩ rootedTreeVerts u T, ∃ a ∉ W, G₀.Adj b a := by
  obtain ⟨z, hzW, hzS⟩ := hne
  obtain ⟨p⟩ := mem_rootedTreeVerts_iff.mp hzS
  have hstep : ∀ {x y : V} (q : (SimpleGraph.fromEdgeSet T).Walk x y),
      (SimpleGraph.fromEdgeSet T).Reachable u x → x ∉ W → y ∈ W →
      ∃ b ∈ W ∩ rootedTreeVerts u T, ∃ a ∉ W, G₀.Adj b a := by
    intro x y q hrx hxW hyW; induction q with
    | nil => exact False.elim (hxW hyW)
    | @cons c d _ hadj_cd r ih =>
      have hrd : (SimpleGraph.fromEdgeSet T).Reachable u d := hrx.trans hadj_cd.reachable
      by_cases hdW : d ∈ W
      · exact ⟨d, ⟨hdW, mem_rootedTreeVerts_iff.mpr hrd⟩, c, hxW, (hT.fromEdgeSet_le hadj_cd).symm⟩
      · exact ih hrd hdW hyW
  exact hstep p (Reachable.refl u) hu_not hzW

private def induceInduceNeIso {V : Type*} (G₀ : SimpleGraph V) {W : Set V} {w : V}
    (hw : w ∈ W) :
    (G₀.induce W).induce {x : W | x ≠ ⟨w, hw⟩} ≃g G₀.induce (W \ {w}) :=
  { toEquiv :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val h))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    map_rel_iff' := Iff.rfl }

private lemma ratio_induce_compl_tree_le {V : Type*} [Fintype V] (G₀ : SimpleGraph V)
    [DecidableRel G₀.Adj] {Δ : ℕ} (hmax₀ : G₀.maxDegree ≤ Δ) {u : V} (hu_deg : G₀.degree u ≤ Δ - 1)
    {T : Set (Sym2 V)} (hT : IsRootedTreeAt G₀ u T) {z : ℂ} {a : ℝ} (ha1 : a < 1)
    (h_nz : ∀ (W : Set V) [Fintype W] [DecidableRel (G₀.induce W).Adj],
      Polynomial.aeval z (G₀.induce W).forestPolynomial ≠ 0)
    (h_vtx : ∀ (W : Set V) [Fintype W] [DecidableRel (G₀.induce W).Adj] (x : W),
      (G₀.induce W).degree x ≤ Δ - 1 →
      ‖Polynomial.aeval z ((G₀.induce W).induce {y : W | y ≠ x}).forestPolynomial /
        Polynomial.aeval z (G₀.induce W).forestPolynomial‖ ≤ 1 / (1 - a)) :
    ‖Polynomial.aeval z (G₀.induce (rootedTreeVerts u T)ᶜ).forestPolynomial /
      Polynomial.aeval z G₀.forestPolynomial‖ ≤ (1 / (1 - a)) ^ (T.ncard + 1) := by
  classical
  let S := rootedTreeVerts u T
  have h1a_pos : 0 < 1 / (1 - a) := div_pos one_pos (by linarith)
  have hpeel : ∀ (k : ℕ) (W : Set V), Sᶜ ⊆ W → (W ∩ S).ncard = k →
      ∀ [Fintype W] [DecidableRel (G₀.induce W).Adj]
        [Fintype (Sᶜ : Set V)] [DecidableRel (G₀.induce Sᶜ).Adj],
      ‖Polynomial.aeval z (G₀.induce Sᶜ).forestPolynomial /
        Polynomial.aeval z (G₀.induce W).forestPolynomial‖ ≤ (1 / (1 - a)) ^ k := by
    intro k; induction k with
    | zero =>
      intro W hScW hnc _ _ _ _
      have hemp : W ∩ S = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hnc
      have hW_eq : W = Sᶜ := Set.Subset.antisymm
        (fun x hxW hxS ↦ Set.notMem_empty x (hemp ▸ ⟨hxW, hxS⟩)) hScW
      have hpoly_eq : (G₀.induce W).forestPolynomial = (G₀.induce Sᶜ).forestPolynomial := by
        subst hW_eq; rfl
      rw [hpoly_eq, div_self (h_nz Sᶜ), norm_one, pow_zero]
    | succ k ih =>
      intro W hScW hnc _ _ _ _
      have hne : (W ∩ S).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨w, ⟨hwW, hwS⟩, hw_deg⟩ :
          ∃ w ∈ W ∩ S, ∀ (hwW : w ∈ W), (G₀.induce W).degree ⟨w, hwW⟩ ≤ Δ - 1 := by
        by_cases huW : u ∈ W
        · exact ⟨u, ⟨huW, self_mem_rootedTreeVerts u T⟩, fun huW' ↦
            (degree_induce_le' G₀ W ⟨u, huW'⟩).trans hu_deg⟩
        · obtain ⟨b, hbWS, c, hcW, hadj_bc⟩ := exists_boundary_vertex_in_tree hT hne huW
          refine ⟨b, hbWS, fun hbW' ↦ ?_⟩
          let emb : (G₀.induce W).neighborSet ⟨b, hbW'⟩ ↪
              {y : V // y ∈ (G₀.neighborFinset b).erase c} :=
            ⟨fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr
                ⟨fun hyc ↦ hcW (hyc ▸ y.1.2), (G₀.mem_neighborFinset b y.1.1).mpr y.2⟩⟩,
              fun x₁ x₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : {y : V //
                y ∈ (G₀.neighborFinset b).erase c} ↦ (z : V)) h))⟩
          have hc_mem : c ∈ G₀.neighborFinset b := (G₀.mem_neighborFinset b c).mpr hadj_bc
          have hcard := Fintype.card_le_of_injective emb emb.injective
          rw [card_neighborSet_eq_degree, Fintype.card_coe, Finset.card_erase_of_mem hc_mem,
            G₀.card_neighborFinset_eq_degree] at hcard
          have hb_max := (G₀.degree_le_maxDegree b).trans hmax₀
          omega
      let W' : Set V := W \ {w}
      let _ : Fintype W' := Fintype.ofFinite W'
      let _ : DecidableRel (G₀.induce W').Adj := Classical.decRel _
      have hScW' : Sᶜ ⊆ W' := fun x hxSc ↦
        ⟨hScW hxSc, fun hxw ↦ hxSc (Set.mem_singleton_iff.mp hxw ▸ hwS)⟩
      have hnc' : (W' ∩ S).ncard = k := by
        have hdiff_eq : W' ∩ S = (W ∩ S) \ {w} := by ext x; simp [W', and_assoc, and_comm]
        have hw_mem : w ∈ W ∩ S := ⟨hwW, hwS⟩
        have h1 := Set.ncard_sdiff_singleton_of_mem hw_mem
        rw [hdiff_eq, h1, hnc]; omega
      have hF_iso : ((G₀.induce W).induce {y : W | y ≠ ⟨w, hwW⟩}).forestPolynomial =
          (G₀.induce W').forestPolynomial :=
        (induceInduceNeIso G₀ hwW).forestPolynomial_eq
      have hstep1 : ‖Polynomial.aeval z (G₀.induce W').forestPolynomial /
            Polynomial.aeval z (G₀.induce W).forestPolynomial‖ ≤ 1 / (1 - a) := by
        rw [← hF_iso]; exact h_vtx W ⟨w, hwW⟩ (hw_deg hwW)
      have hstep2 := ih W' hScW' hnc'
      have hmul : Polynomial.aeval z (G₀.induce Sᶜ).forestPolynomial /
            Polynomial.aeval z (G₀.induce W).forestPolynomial =
          (Polynomial.aeval z (G₀.induce Sᶜ).forestPolynomial /
            Polynomial.aeval z (G₀.induce W').forestPolynomial) *
          (Polynomial.aeval z (G₀.induce W').forestPolynomial /
            Polynomial.aeval z (G₀.induce W).forestPolynomial) := by
        rw [div_mul_div_cancel₀ (h_nz W')]
      rw [hmul, norm_mul, pow_succ]
      exact mul_le_mul hstep2 hstep1 (norm_nonneg _) (pow_nonneg h1a_pos.le k)
  let _ : Fintype (Set.univ : Set V) := Fintype.ofFinite _
  let _ : DecidableRel (G₀.induce Set.univ).Adj := Classical.decRel _
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  let _ : DecidableRel (G₀.induce Sᶜ).Adj := Classical.decRel _
  have huniv_iso : G₀.induce (Set.univ : Set V) ≃g G₀ :=
    { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  have hnc_S : ((Set.univ : Set V) ∩ S).ncard = T.ncard + 1 := by
    rw [Set.univ_inter]; exact hT.ncard_rootedTreeVerts
  have hres := hpeel (T.ncard + 1) Set.univ (Set.subset_univ _) hnc_S
  rw [huniv_iso.forestPolynomial_eq] at hres
  exact hres

/-- **Zero-free disk for bounded-degree graphs of given extended girth**: if `2 ≤ Δ`, `3 ≤ g`,
`a ∈ (0, 1)`, and `b > 0` satisfy the product inequality involving `maxLargeRootedTreeGenFun`, then
`Polynomial.aeval z G.forestPolynomial ≠ 0` for every finite graph `G` with `G.maxDegree ≤ Δ` and
`(g : ℕ∞) ≤ G.egirth` and every `z : ℂ` in the corresponding disk. -/
theorem forestPolynomial_aeval_ne_zero_of_girth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ g : ℕ} (hΔ : 2 ≤ Δ) (hg : 3 ≤ g)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hprod : 1 - a ≤ ∏ i ∈ Finset.range (Δ - 1),
      (1 - b * (1 - a + maxLargeRootedTreeGenFun Δ g i b) /
        ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))))
    {z : ℂ} (hz : ‖z‖ ≤ b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)))
    (hmax : G.maxDegree ≤ Δ) (hegirth : (g : ℕ∞) ≤ G.egirth) :
    Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ3
  · have hprod2 : 1 - a ≤ 1 - b * (1 - a) / (1 + b) := by
      have h0 := hprod
      rw [show 2 - 1 = 1 by rfl, Finset.range_one, Finset.prod_singleton,
        maxLargeRootedTreeGenFun_zero_right 2 hg b] at h0
      norm_num at h0; linarith
    have hz2 : ‖z‖ ≤ b * (1 - a) / (1 + b) := by
      have h0 := hz; norm_num at h0; exact h0
    have hR_lt : b * (1 - a) / (1 + b) < 1 - a := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact forestPolynomial_aeval_ne_zero_of_maxDegree_le_two G hmax (by linarith)
  · obtain ⟨b', ⟨hb'0, hb'max⟩, harg_eq⟩ := exists_Ioc_treeGenArg_eq hΔ3 hb
    let x : ℝ := treeGenArg Δ b'
    have hx_eq_b' : x = b' / ((Δ - 1 : ℝ) * (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1)) :=
      treeGenArg_eq_div_pow hΔ hb'0.le
    have hx_eq_b : x = b / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)) := by
      dsimp [x]; rw [harg_eq, treeGenArg_eq_div_pow hΔ hb.le]
    have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ3
      linarith
    have hd2_ge1 : (1 : ℝ) ≤ (Δ - 2 : ℝ) := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ3
      linarith
    have hb'_le_d : b' ≤ (Δ - 1 : ℝ) :=
      hb'max.trans (div_le_self hd_pos.le hd2_ge1)
    have hx_pos : 0 < x := by rw [hx_eq_b']; positivity
    let α (i : ℕ) : ℝ := x * (1 - a + maxLargeRootedTreeGenFun Δ g i b')
    have hα_pos : ∀ i : ℕ, 0 < α i := fun i ↦ by
      have ht0 := maxLargeRootedTreeGenFun_nonneg hΔ hg i hb'0.le
      exact mul_pos hx_pos (by linarith)
    have hα_lt_one : ∀ {i : ℕ}, i ≤ Δ - 1 → α i < 1 := fun {i} hi ↦ by
      have hf1 : 1 ≤ 1 + b' / (Δ - 1 : ℝ) := le_add_of_nonneg_right (div_nonneg hb'0.le hd_pos.le)
      have ht_le : maxLargeRootedTreeGenFun Δ g i b' ≤
          (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1) - 1 :=
        (maxLargeRootedTreeGenFun_le_pow_sub_one hΔ hg i hb'0.le).trans
          (sub_le_sub_right (pow_le_pow_right₀ hf1 hi) 1)
      have hsum_lt : 1 - a + maxLargeRootedTreeGenFun Δ g i b' <
          (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1) := by linarith
      calc α i < x * (1 + b' / (Δ - 1 : ℝ)) ^ (Δ - 1) :=
            mul_lt_mul_of_pos_left hsum_lt hx_pos
        _ = b' / (Δ - 1 : ℝ) := by rw [hx_eq_b']; field_simp
        _ ≤ 1 := (div_le_one hd_pos).mpr hb'_le_d
    have hprod_b' : 1 - a ≤ ∏ i ∈ Finset.range (Δ - 1), (1 - α i) := by
      refine hprod.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
      have ht_congr := maxLargeRootedTreeGenFun_congr_treeGenArg (g := g) (i := i) harg_eq
      dsimp only [α]; rw [ht_congr, hx_eq_b]; ring
    have hz_x : ‖z‖ ≤ x * (1 - a) := by
      refine hz.trans_eq ?_; rw [hx_eq_b]; ring
    have hprod_inv_le : ∀ {d : ℕ}, d ≤ Δ - 1 →
        (∏ i ∈ Finset.range d, (1 / (1 - α i))) ≤ 1 / (1 - a) := fun {d} hd ↦ by
      have hsub : Finset.range d ⊆ Finset.range (Δ - 1) := Finset.range_mono hd
      have hle_prod : 1 - a ≤ ∏ i ∈ Finset.range d, (1 - α i) :=
        hprod_b'.trans <| Finset.prod_le_prod_of_subset_of_le_one₀ hsub
          (fun i hi ↦ by
            have hmem := Finset.mem_range.mp hi
            have := hα_lt_one (by omega : i ≤ Δ - 1); linarith)
          (fun i hi _ ↦ by have := hα_pos i; linarith)
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) hle_prod
    have hmain : ∀ (m : ℕ) {W : Type _} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        H.edgeFinset.card ≤ m → H.maxDegree ≤ Δ → (g : ℕ∞) ≤ H.egirth →
        (∀ {u v : W}, H.Adj u v →
          ‖Polynomial.aeval z H.forestPolynomial /
            Polynomial.aeval z (H.deleteEdges {s(u, v)}).forestPolynomial - 1‖ ≤
              α (H.degree u - 1)) ∧
        Polynomial.aeval z H.forestPolynomial ≠ 0 ∧
        (∀ u : W, H.degree u ≤ Δ - 1 →
          ‖Polynomial.aeval z (H.induce {y : W | y ≠ u}).forestPolynomial /
            Polynomial.aeval z H.forestPolynomial‖ ≤ 1 / (1 - a)) := by
      intro m; induction m with
      | zero =>
        intro W _ H _ hcard0 _ _
        have hbot : H = ⊥ := by
          ext x y; refine ⟨fun hxy ↦ ?_, False.elim⟩
          have hmem : s(x, y) ∈ H.edgeFinset := H.mem_edgeFinset.mpr hxy
          have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(x, y), hmem⟩
          omega
        refine ⟨fun {u v} hadj ↦ False.elim (by rw [hbot] at hadj; exact hadj),
          by rw [hbot, forestPolynomial_bot, map_one]; exact one_ne_zero,
          fun u _ ↦ ?_⟩
        have hiso : ∀ w, ¬ H.Adj u w := by rw [hbot]; simp
        rw [forestPolynomial_induce_ne_of_forall_not_adj hiso,
          div_self (by rw [hbot, forestPolynomial_bot, map_one]; exact one_ne_zero), norm_one]
        exact le_div_self zero_le_one (by linarith) (by linarith)
      | succ m ih =>
        intro W _ H _ hcardH hmaxH hegH
        classical
        have hi_H : ∀ {u v : W}, H.Adj u v →
            ‖Polynomial.aeval z H.forestPolynomial /
              Polynomial.aeval z (H.deleteEdges {s(u, v)}).forestPolynomial - 1‖ ≤
                α (H.degree u - 1) := by
          intro u v hadj
          let H₀ := H.deleteEdges {s(u, v)}
          let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
          have hcardH₀ : H₀.edgeFinset.card ≤ m := by
            have hsub : H₀.edgeFinset = H.edgeFinset.erase s(u, v) := by
              ext e; simp [H₀, mem_edgeFinset, edgeSet_deleteEdges, and_comm]
            rw [hsub, Finset.card_erase_of_mem (H.mem_edgeFinset.mpr hadj)]
            have hpos : 1 ≤ H.edgeFinset.card :=
              Finset.card_pos.mpr ⟨s(u, v), H.mem_edgeFinset.mpr hadj⟩
            omega
          have hmaxH₀ : H₀.maxDegree ≤ Δ := (maxDegree_le_of_le' (H.deleteEdges_le _)).trans hmaxH
          have hegH₀ : (g : ℕ∞) ≤ H₀.egirth := hegH.trans (egirth_anti (H.deleteEdges_le _))
          have hdeg_u_H₀ : H₀.degree u ≤ H.degree u - 1 := by
            have hsub : H₀.neighborFinset u ⊆ (H.neighborFinset u).erase v := fun y hy ↦ by
              obtain ⟨hyH, hne⟩ := deleteEdges_adj.mp ((H₀.mem_neighborFinset u y).mp hy)
              exact Finset.mem_erase.mpr
                ⟨fun hyv ↦ hne (Set.mem_singleton_iff.mpr (hyv ▸ rfl)),
                  (H.mem_neighborFinset u y).mpr hyH⟩
            have hv_mem : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr hadj
            simpa [Finset.card_erase_of_mem hv_mem] using Finset.card_le_card hsub
          have hu_le_d1 : H₀.degree u ≤ Δ - 1 := by
            have := (H.degree_le_maxDegree u).trans hmaxH; omega
          have hF₀_nz : Polynomial.aeval z H₀.forestPolynomial ≠ 0 :=
            (ih H₀ hcardH₀ hmaxH₀ hegH₀).2.1
          have hind_props : ∀ (U : Set W) [Fintype U] [DecidableRel (H₀.induce U).Adj],
              (H₀.induce U).edgeFinset.card ≤ m ∧ (H₀.induce U).maxDegree ≤ Δ ∧
                (g : ℕ∞) ≤ (H₀.induce U).egirth := fun U _ _ ↦ by
            have hcont : H₀.induce U ⊑ H₀ :=
              ⟨{ toHom := (Embedding.induce U).toHom
                 injective' := Subtype.val_injective }⟩
            exact ⟨(card_edgeFinset_induce_le H₀ U).trans hcardH₀,
              (maxDegree_induce_le' H₀ U).trans hmaxH₀, hegH₀.trans hcont.egirth_le⟩
          obtain ⟨ord, hmin, hmax_ord⟩ := exists_linearOrder_min_max_incident u v
          let InterTree := {T : Set (Sym2 W) // IsBCFRootedTreeAt H₀ ord u T ∧
            (rootedTreeVerts u T ∩ H₀.neighborSet v).Nonempty}
          let LargeTree := {T : Set (Sym2 W) // IsLargeRootedTreeAt H₀ u (g - 2) T}
          let _ : Fintype InterTree := Fintype.ofFinite _
          let _ : Fintype LargeTree := Fintype.ofFinite _
          have hdel_con : Polynomial.aeval z H.forestPolynomial /
                Polynomial.aeval z H₀.forestPolynomial - 1 =
              z - z * ((Polynomial.aeval z H₀.forestPolynomial -
                Polynomial.aeval z (H.contractEdge s(u, v)).forestPolynomial) /
                  Polynomial.aeval z H₀.forestPolynomial) := by
            have hdc := congrArg (Polynomial.aeval z)
              hadj.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge
            simp only [map_add, map_mul, Polynomial.aeval_X] at hdc
            change Polynomial.aeval z H.forestPolynomial =
              Polynomial.aeval z H₀.forestPolynomial +
                z * Polynomial.aeval z (H.contractEdge s(u, v)).forestPolynomial at hdc
            rw [hdc]; field_simp [hF₀_nz]; ring
          have hdiff_div : (Polynomial.aeval z H₀.forestPolynomial -
                Polynomial.aeval z (H.contractEdge s(u, v)).forestPolynomial) /
                  Polynomial.aeval z H₀.forestPolynomial =
              ∑ T : InterTree, z ^ T.1.ncard *
                (Polynomial.aeval z (H₀.induce (rootedTreeVerts u T.1)ᶜ).forestPolynomial /
                  Polynomial.aeval z H₀.forestPolynomial) := by
            have hdiff :=
              aeval_forestPolynomial_deleteEdges_sub_contractEdge_eq_finsum_bcfRootedTree H ord
                hadj (fun f _ ↦ hmin f) (fun f f' _ hne hvf _ hvf' ↦ hmax_ord hne hvf hvf') z
            change Polynomial.aeval z H₀.forestPolynomial -
              Polynomial.aeval z (H.contractEdge s(u, v)).forestPolynomial = _ at hdiff
            rw [hdiff, finsum_eq_sum_of_fintype]
            simp_rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [induce_deleteEdges_singleton_compl_of_mem (self_mem_rootedTreeVerts u T.1),
              mul_assoc]
          have htri : ‖Polynomial.aeval z H.forestPolynomial /
                Polynomial.aeval z H₀.forestPolynomial - 1‖ ≤
              ‖z‖ + ‖z‖ * ∑ T : InterTree, ‖z‖ ^ T.1.ncard *
                ‖Polynomial.aeval z (H₀.induce (rootedTreeVerts u T.1)ᶜ).forestPolynomial /
                  Polynomial.aeval z H₀.forestPolynomial‖ := by
            rw [hdel_con, hdiff_div]
            refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
            rw [norm_mul]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg z)
            exact Finset.sum_le_sum fun T _ ↦ by rw [norm_mul, norm_pow]
          have hterm_le : ∀ T : InterTree,
              ‖z‖ ^ T.1.ncard *
                ‖Polynomial.aeval z (H₀.induce (rootedTreeVerts u T.1)ᶜ).forestPolynomial /
                  Polynomial.aeval z H₀.forestPolynomial‖ ≤
                (1 / (1 - a)) * x ^ T.1.ncard := by
            intro T
            have hratio := ratio_induce_compl_tree_le H₀ hmaxH₀ hu_le_d1 T.2.1.isRootedTreeAt ha1
              (fun U _ _ ↦ (ih (H₀.induce U) (hind_props U).1 (hind_props U).2.1
                (hind_props U).2.2).2.1)
              (fun U _ _ y hy ↦ (ih (H₀.induce U) (hind_props U).1 (hind_props U).2.1
                (hind_props U).2.2).2.2 y hy)
            have hz_div : ‖z‖ * (1 / (1 - a)) ≤ x := by
              rw [mul_one_div, div_le_iff₀ (by linarith)]; exact hz_x
            calc ‖z‖ ^ T.1.ncard *
                  ‖Polynomial.aeval z (H₀.induce (rootedTreeVerts u T.1)ᶜ).forestPolynomial /
                    Polynomial.aeval z H₀.forestPolynomial‖
                ≤ ‖z‖ ^ T.1.ncard * (1 / (1 - a)) ^ (T.1.ncard + 1) :=
                  mul_le_mul_of_nonneg_left hratio (pow_nonneg (norm_nonneg z) _)
              _ = (1 / (1 - a)) * (‖z‖ * (1 / (1 - a))) ^ T.1.ncard := by
                  rw [pow_succ, mul_pow]; ring
              _ ≤ (1 / (1 - a)) * x ^ T.1.ncard :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) hz_div _) (by positivity)
          let embLarge : InterTree ↪ LargeTree :=
            ⟨fun T ↦ ⟨T.1, isLargeRootedTreeAt_of_inter_neighborSet hadj hegH
                T.2.1.isRootedTreeAt T.2.2⟩,
              fun a b h ↦ Subtype.ext (congrArg (fun T : LargeTree ↦ (T : Set (Sym2 W))) h)⟩
          have hsum_large : (∑ T : InterTree, x ^ T.1.ncard) ≤
              largeRootedTreeGenFun H₀ u (g - 2) x := by
            rw [largeRootedTreeGenFun_def, finsum_eq_sum_of_fintype]
            let gFn : LargeTree → ℝ := fun T ↦ x ^ (T : Set (Sym2 W)).ncard
            calc ∑ T : InterTree, x ^ T.1.ncard
                = ∑ T : InterTree, gFn (embLarge T) := rfl
              _ = ∑ T ∈ Finset.univ.map embLarge, gFn T :=
                  (Finset.sum_map Finset.univ embLarge gFn).symm
              _ ≤ ∑ T : LargeTree, gFn T :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ pow_nonneg hx_pos.le _
          have hsup_le : largeRootedTreeGenFun H₀ u (g - 2) x ≤
              maxLargeRootedTreeGenFun Δ g (H.degree u - 1) b' :=
            le_maxLargeRootedTreeGenFun H₀ hΔ hb'0.le hmaxH₀ hegH₀ hu_le_d1 hdeg_u_H₀
          have hz_1a : ‖z‖ * (1 / (1 - a)) ≤ x := by
            rw [mul_one_div, div_le_iff₀ (by linarith)]; exact hz_x
          have ht_nonneg := maxLargeRootedTreeGenFun_nonneg hΔ hg (H.degree u - 1) hb'0.le
          calc ‖Polynomial.aeval z H.forestPolynomial /
                  Polynomial.aeval z H₀.forestPolynomial - 1‖
              ≤ ‖z‖ + ‖z‖ * ∑ T : InterTree, (1 / (1 - a)) * x ^ T.1.ncard :=
                htri.trans (add_le_add_right (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun T _ ↦ hterm_le T) (norm_nonneg z)) _)
            _ = ‖z‖ + (‖z‖ * (1 / (1 - a))) * ∑ T : InterTree, x ^ T.1.ncard := by
                rw [← Finset.mul_sum]; ring
            _ ≤ ‖z‖ + (‖z‖ * (1 / (1 - a))) * maxLargeRootedTreeGenFun Δ g (H.degree u - 1) b' :=
                add_le_add_right (mul_le_mul_of_nonneg_left (hsum_large.trans hsup_le)
                  (by positivity)) _
            _ ≤ x * (1 - a) + x * maxLargeRootedTreeGenFun Δ g (H.degree u - 1) b' :=
                add_le_add hz_x (mul_le_mul_of_nonneg_right hz_1a ht_nonneg)
            _ = α (H.degree u - 1) := by dsimp [α]; ring
        have hii_H : Polynomial.aeval z H.forestPolynomial ≠ 0 := by
          by_cases hne_edge : H.edgeFinset.Nonempty
          · obtain ⟨e, he⟩ := hne_edge
            induction e using Sym2.ind with | _ u v =>
            have hadj : H.Adj u v := H.mem_edgeFinset.mp he
            let H₀ := H.deleteEdges {s(u, v)}
            let _ : DecidableRel H₀.Adj := Classical.decRel H₀.Adj
            have hcardH₀ : H₀.edgeFinset.card ≤ m := by
              have hsub : H₀.edgeFinset = H.edgeFinset.erase s(u, v) := by
                ext f; simp [H₀, mem_edgeFinset, edgeSet_deleteEdges, and_comm]
              rw [hsub, Finset.card_erase_of_mem he]
              have hpos : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), he⟩
              omega
            have hF₀_nz : Polynomial.aeval z H₀.forestPolynomial ≠ 0 :=
              (ih H₀ hcardH₀ ((maxDegree_le_of_le' (H.deleteEdges_le _)).trans hmaxH)
                (hegH.trans (egirth_anti (H.deleteEdges_le _)))).2.1
            have hbound := hi_H hadj
            have hlt1 : α (H.degree u - 1) < 1 :=
              hα_lt_one (by have := (H.degree_le_maxDegree u).trans hmaxH; omega)
            intro hzero
            rw [hzero, zero_div, zero_sub, norm_neg, norm_one] at hbound
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_edge
            have hbot : H = ⊥ := by
              ext x y; refine ⟨fun hxy ↦ ?_, False.elim⟩
              have hmem : s(x, y) ∈ H.edgeFinset := H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hxy)
              rw [hne_edge] at hmem; exact Finset.notMem_empty _ hmem
            rw [hbot, forestPolynomial_bot, map_one]; exact one_ne_zero
        have hsub_i_ii : ∀ (H' : SimpleGraph W) (d' : DecidableRel H'.Adj), H' ≤ H →
            (∀ {x y : W}, H'.Adj x y →
              ‖Polynomial.aeval z H'.forestPolynomial /
                Polynomial.aeval z (H'.deleteEdges {s(x, y)}).forestPolynomial - 1‖ ≤
                  α (@degree W H' x (@Subtype.fintype _ _ (d' x) _) - 1)) ∧
            Polynomial.aeval z H'.forestPolynomial ≠ 0 := by
          intro H' d' hle
          let _ : DecidableRel H'.Adj := d'
          have hne_edge : H.edgeFinset.Nonempty → ∃ e, e ∈ H.edgeFinset := fun h ↦ h
          by_cases heq_sub : H'.edgeFinset = H.edgeFinset
          · have hHH : H' = H := by
              ext x y
              have h1 := H'.mem_edgeFinset (e := s(x, y))
              have h2 := H.mem_edgeFinset (e := s(x, y))
              rw [← H'.mem_edgeSet, ← H.mem_edgeSet, ← h1, ← h2, heq_sub]
            subst hHH
            have hd_eq : d' = ‹DecidableRel H'.Adj› := Subsingleton.elim _ _
            subst hd_eq; exact ⟨fun hadj ↦ hi_H hadj, hii_H⟩
          · have hssub : H'.edgeFinset ⊂ H.edgeFinset := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ ?_, heq_sub⟩
              rw [H.mem_edgeFinset]; exact edgeSet_mono hle (H'.mem_edgeFinset.mp he)
            have hlt_card := Finset.card_lt_card hssub
            have hres := ih H' (by omega) ((maxDegree_le_of_le' hle).trans hmaxH)
              (hegH.trans (egirth_anti hle))
            exact ⟨fun hadj ↦ hres.1 hadj, hres.2.1⟩
        have hiii_H : ∀ u : W, H.degree u ≤ Δ - 1 →
            ‖Polynomial.aeval z (H.induce {y : W | y ≠ u}).forestPolynomial /
              Polynomial.aeval z H.forestPolynomial‖ ≤ 1 / (1 - a) := by
          intro u hu_deg
          have hdeg_ind : ∀ (d : ℕ) (H' : SimpleGraph W) (d' : DecidableRel H'.Adj),
              H' ≤ H → @degree W H' u (@Subtype.fintype _ _ (d' u) _) = d → d ≤ Δ - 1 →
              ‖Polynomial.aeval z (H'.induce {y : W | y ≠ u}).forestPolynomial /
                Polynomial.aeval z H'.forestPolynomial‖ ≤
                ∏ i ∈ Finset.range d, (1 / (1 - α i)) := by
            intro d; induction d with
            | zero =>
              intro H' d' hle hd0 _
              let _ : DecidableRel H'.Adj := d'
              have hd0' : H'.degree u = 0 := hd0
              have hiso : ∀ w, ¬ H'.Adj u w := by
                intro w hw
                have hmem : w ∈ H'.neighborFinset u := (H'.mem_neighborFinset u w).mpr hw
                have hpos : 0 < (H'.neighborFinset u).card := Finset.card_pos.mpr ⟨w, hmem⟩
                rw [H'.card_neighborFinset_eq_degree, hd0'] at hpos; omega
              rw [forestPolynomial_induce_ne_of_forall_not_adj hiso,
                div_self (hsub_i_ii H' d' hle).2, norm_one, Finset.range_zero, Finset.prod_empty]
            | succ d ih_d =>
              intro H' d' hle hd_succ hd_le
              let _ : DecidableRel H'.Adj := d'
              have hd_succ' : H'.degree u = d + 1 := hd_succ
              have hne_nb : (H'.neighborFinset u).Nonempty := by
                rw [← Finset.card_pos, H'.card_neighborFinset_eq_degree, hd_succ']; omega
              obtain ⟨w, hw_nb⟩ := hne_nb
              have hadj_uw : H'.Adj u w := (H'.mem_neighborFinset u w).mp hw_nb
              let H'' := H'.deleteEdges {s(u, w)}
              let d'' : DecidableRel H''.Adj := Classical.decRel H''.Adj
              let _ : DecidableRel H''.Adj := d''
              have hle'' : H'' ≤ H := (H'.deleteEdges_le _).trans hle
              have hd'' : H''.degree u = d := by
                have hnb_eq : H''.neighborFinset u = (H'.neighborFinset u).erase w := by
                  ext y; simp only [mem_neighborFinset, H'', deleteEdges_adj, Set.mem_singleton_iff,
                    Finset.mem_erase]
                  exact ⟨fun ⟨hy, hne⟩ ↦ ⟨fun hyw ↦ hne (hyw ▸ rfl), hy⟩,
                    fun ⟨hyw, hy⟩ ↦ ⟨hy, fun heq ↦
                      (Sym2.eq_iff.mp heq).elim (fun h ↦ hyw h.2) (fun h ↦ hy.ne h.2.symm)⟩⟩
                rw [← H''.card_neighborFinset_eq_degree, hnb_eq, Finset.card_erase_of_mem hw_nb,
                  H'.card_neighborFinset_eq_degree, hd_succ', Nat.add_sub_cancel]
              have hind_eq : H''.induce {y : W | y ≠ u} = H'.induce {y : W | y ≠ u} := by
                have hset : ({y : W | y ≠ u} : Set W) = ({u}ᶜ : Set W) := rfl
                rw [hset]
                exact induce_deleteEdges_singleton_compl_of_mem (Set.mem_singleton u)
              have hi_step := (hsub_i_ii H' d' hle).1 hadj_uw
              change ‖Polynomial.aeval z H'.forestPolynomial /
                  Polynomial.aeval z H''.forestPolynomial - 1‖ ≤ α (H'.degree u - 1) at hi_step
              rw [hd_succ', Nat.add_sub_cancel] at hi_step
              have hF''_nz := (hsub_i_ii H'' d'' hle'').2
              have hα_d_lt : α d < 1 := hα_lt_one (by omega)
              have hrev : 1 - α d ≤ ‖Polynomial.aeval z H'.forestPolynomial /
                  Polynomial.aeval z H''.forestPolynomial‖ := by
                have htri := norm_sub_norm_le (1 : ℂ)
                  (1 - Polynomial.aeval z H'.forestPolynomial /
                    Polynomial.aeval z H''.forestPolynomial)
                rw [norm_one, sub_sub_cancel, norm_sub_rev] at htri
                linarith
              have hinv_step : ‖Polynomial.aeval z H''.forestPolynomial /
                    Polynomial.aeval z H'.forestPolynomial‖ ≤ 1 / (1 - α d) := by
                have hinv_eq : Polynomial.aeval z H''.forestPolynomial /
                    Polynomial.aeval z H'.forestPolynomial =
                  (Polynomial.aeval z H'.forestPolynomial /
                    Polynomial.aeval z H''.forestPolynomial)⁻¹ := (inv_div _ _).symm
                rw [hinv_eq, norm_inv, inv_eq_one_div]
                exact div_le_div_of_nonneg_left zero_le_one (by linarith) hrev
              have hprev := ih_d H'' d'' hle'' hd'' (by omega)
              rw [hind_eq] at hprev
              have hmul : Polynomial.aeval z (H'.induce {y : W | y ≠ u}).forestPolynomial /
                    Polynomial.aeval z H'.forestPolynomial =
                  (Polynomial.aeval z (H'.induce {y : W | y ≠ u}).forestPolynomial /
                    Polynomial.aeval z H''.forestPolynomial) *
                  (Polynomial.aeval z H''.forestPolynomial /
                    Polynomial.aeval z H'.forestPolynomial) := by
                rw [div_mul_div_cancel₀ hF''_nz]
              rw [hmul, norm_mul, Finset.prod_range_succ]
              exact mul_le_mul hprev hinv_step (norm_nonneg _)
                (Finset.prod_nonneg fun i hi ↦ by
                  have hlt := hα_lt_one (by have := Finset.mem_range.mp hi; omega : i ≤ Δ - 1)
                  exact div_nonneg zero_le_one (by linarith))
          exact (hdeg_ind (H.degree u) H ‹DecidableRel H.Adj› le_rfl rfl hu_deg).trans
            (hprod_inv_le hu_deg)
        exact ⟨hi_H, hii_H, hiii_H⟩
    exact (hmain G.edgeFinset.card G le_rfl hmax hegirth).2.1

/-- **Girth-free polynomial zero-free disk**: for `2 ≤ Δ`,
`a ∈ (0, 1)`, and any `b ≥ 0` satisfying the explicit degree-product inequality, every finite
graph `G` with `G.maxDegree ≤ Δ` satisfies `Polynomial.aeval z G.forestPolynomial ≠ 0` on the
disk `‖z‖ ≤ b * (1 - a) / ((Δ - 1) * (1 + b / (Δ - 1)) ^ (Δ - 1))`. -/
theorem forestPolynomial_aeval_ne_zero_of_prod_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hprod : 1 - a ≤ ∏ i ∈ Finset.range (Δ - 1),
      (1 - b * ((1 + b / (Δ - 1 : ℝ)) ^ i - a) /
        ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))))
    {z : ℂ} (hz : ‖z‖ ≤ b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)))
    (hmax : G.maxDegree ≤ Δ) :
    Polynomial.aeval z G.forestPolynomial ≠ 0 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_mul, zero_div, norm_le_zero_iff] at hz
    rw [hz, G.aeval_zero_forestPolynomial]
    exact one_ne_zero
  · have hd_pos : (0 : ℝ) < (Δ - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    let f : ℝ := 1 + b / (Δ - 1 : ℝ)
    have hf1 : 1 ≤ f := le_add_of_nonneg_right (div_nonneg hb_pos.le hd_pos.le)
    have hf_pos : 0 < f := lt_of_lt_of_le zero_lt_one hf1
    refine forestPolynomial_aeval_ne_zero_of_girth G hΔ (g := 3) le_rfl ha0 ha1 hb_pos
      (hprod.trans ?_) hz hmax G.three_le_egirth
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i hi
      have hi_le : i + 1 ≤ Δ - 1 := Finset.mem_range.mp hi
      have hpow_le : f ^ i ≤ f ^ (Δ - 2) := pow_le_pow_right₀ hf1 (by omega)
      have hnum_lt : b * (f ^ i - a) < b * f ^ (Δ - 2) :=
        mul_lt_mul_of_pos_left (by linarith) hb_pos
      have hden_eq : (Δ - 1 : ℝ) * f ^ (Δ - 1) = ((Δ - 1 : ℝ) * f) * f ^ (Δ - 2) := by
        rw [show Δ - 1 = (Δ - 2) + 1 by omega, pow_succ]; ring
      have hbf : b < (Δ - 1 : ℝ) * f := by dsimp [f]; field_simp; linarith
      have hlt1 : b * (f ^ i - a) / ((Δ - 1 : ℝ) * f ^ (Δ - 1)) < 1 := by
        rw [div_lt_one (by positivity), hden_eq]
        exact hnum_lt.trans (mul_lt_mul_of_pos_right hbf (pow_pos hf_pos _))
      dsimp [f] at hlt1; linarith
    · intro i _
      have ht := maxLargeRootedTreeGenFun_le_pow_sub_one hΔ (g := 3) le_rfl i hb_pos.le
      have hnum : b * (1 - a + maxLargeRootedTreeGenFun Δ 3 i b) ≤ b * (f ^ i - a) :=
        mul_le_mul_of_nonneg_left (by dsimp [f]; linarith) hb_pos.le
      have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hd_pos (pow_pos hf_pos (Δ - 1))).le
      dsimp [f] at hdiv; linarith

/-- Specialization of `forestPolynomial_aeval_ne_zero_of_prod_le` to `3 ≤ Δ` and
`b ∈ Set.Ioc 0 ((Δ - 1) / (Δ - 2))`. -/
theorem forestPolynomial_aeval_ne_zero_of_prod_le_Ioc {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : b ∈ Set.Ioc 0 ((Δ - 1 : ℝ) / (Δ - 2 : ℝ)))
    (hprod : 1 - a ≤ ∏ i ∈ Finset.range (Δ - 1),
      (1 - b * ((1 + b / (Δ - 1 : ℝ)) ^ i - a) /
        ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1))))
    {z : ℂ} (hz : ‖z‖ ≤ b * (1 - a) / ((Δ - 1 : ℝ) * (1 + b / (Δ - 1 : ℝ)) ^ (Δ - 1)))
    (hmax : G.maxDegree ≤ Δ) :
    Polynomial.aeval z G.forestPolynomial ≠ 0 :=
  forestPolynomial_aeval_ne_zero_of_prod_le G (by omega) ha0 ha1 hb.1.le hprod hz hmax

/-! ### 4. Concrete Non-Vacuity Witness on `completeGraph (Fin 4)` -/

/-- Non-vacuity witness on $K_4$ (`Δ = 3`, `a = 388 / 1000`, `b = 1207 / 1000`): all hypotheses of
both `forestPolynomial_aeval_ne_zero_of_prod_le_Ioc` and
`forestPolynomial_aeval_ne_zero_of_girth` (at `g = 3`) hold jointly on
`completeGraph (Fin 4)`, certifying zero-freeness of `(completeGraph (Fin 4)).forestPolynomial` on
`‖z‖ ≤ 164152 / 1142761` (and hence zero-freeness of `(completeGraph (Fin 4)).chromaticPolynomial`
for `2.321 * 3 ≤ ‖q‖`). -/
theorem completeGraph_fin_four_forestPolynomial_ne_zero_witness :
    let a : ℝ := 388 / 1000
    let b : ℝ := 1207 / 1000
    (completeGraph (Fin 4)).maxDegree = 3 ∧
      (completeGraph (Fin 4)).egirth = 3 ∧
      b ∈ Set.Ioc 0 ((3 - 1 : ℝ) / (3 - 2 : ℝ)) ∧
      1 - a ≤ ∏ i ∈ Finset.range (3 - 1),
        (1 - b * ((1 + b / (3 - 1 : ℝ)) ^ i - a) /
          ((3 - 1 : ℝ) * (1 + b / (3 - 1 : ℝ)) ^ (3 - 1))) ∧
      1 - a ≤ ∏ i ∈ Finset.range (3 - 1),
        (1 - b * (1 - a + maxLargeRootedTreeGenFun 3 3 i b) /
          ((3 - 1 : ℝ) * (1 + b / (3 - 1 : ℝ)) ^ (3 - 1))) ∧
      (∀ z : ℂ, ‖z‖ ≤ 164152 / 1142761 →
        Polynomial.aeval z (completeGraph (Fin 4)).forestPolynomial ≠ 0) ∧
      (∀ q : ℂ, (2321 / 1000 : ℝ) * 3 ≤ ‖q‖ →
        Polynomial.aeval q (completeGraph (Fin 4)).chromaticPolynomial ≠ 0) := by
  intro a b
  have hdeg : ∀ v : Fin 4, (completeGraph (Fin 4)).degree v = 3 := fun v ↦ by
    rw [← (completeGraph (Fin 4)).ncard_neighborSet]
    have hnb : (completeGraph (Fin 4)).neighborSet v = ({v}ᶜ : Set (Fin 4)) := by
      ext w; simp [completeGraph]
    rw [hnb, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  have hmax : (completeGraph (Fin 4)).maxDegree = 3 :=
    le_antisymm (maxDegree_le_of_forall_degree_le _ 3 fun v ↦ (hdeg v).le)
      (hdeg 0 ▸ (completeGraph (Fin 4)).degree_le_maxDegree 0)
  have heg : (completeGraph (Fin 4)).egirth = 3 := by
    rw [show completeGraph (Fin 4) = ⊤ from rfl]
    exact egirth_top (by rw [ENat.card_eq_coe_natCard, Nat.card_fin]; norm_num)
  have hb_mem : b ∈ Set.Ioc 0 ((3 - 1 : ℝ) / (3 - 2 : ℝ)) := by
    dsimp [b]; constructor <;> norm_num
  have hprod_poly : 1 - a ≤ ∏ i ∈ Finset.range (3 - 1),
      (1 - b * ((1 + b / (3 - 1 : ℝ)) ^ i - a) /
        ((3 - 1 : ℝ) * (1 + b / (3 - 1 : ℝ)) ^ (3 - 1))) := by
    dsimp [a, b]
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
      one_mul, pow_zero, pow_one]
    norm_num
  have hprod_t : 1 - a ≤ ∏ i ∈ Finset.range (3 - 1),
      (1 - b * (1 - a + maxLargeRootedTreeGenFun 3 3 i b) /
        ((3 - 1 : ℝ) * (1 + b / (3 - 1 : ℝ)) ^ (3 - 1))) := by
    refine hprod_poly.trans (Finset.prod_le_prod₀ ?_ ?_)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl <;> dsimp [a, b] <;> norm_num
    · intro i _
      have ht := maxLargeRootedTreeGenFun_le_pow_sub_one (Δ := 3) (g := 3) (by decide) le_rfl i
        (by norm_num : (0 : ℝ) ≤ 1207 / 1000)
      have hnum : b * (1 - a + maxLargeRootedTreeGenFun 3 3 i b) ≤
          b * ((1 + b / (3 - 1 : ℝ)) ^ i - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by dsimp [b]; norm_num)
      have hdiv := div_le_div_of_nonneg_right hnum
        (by dsimp [b]; positivity : (0 : ℝ) ≤ (3 - 1 : ℝ) * (1 + b / (3 - 1 : ℝ)) ^ (3 - 1))
      linarith
  have hrad_eq : b * (1 - a) / ((3 - 1 : ℝ) * (1 + b / (3 - 1 : ℝ)) ^ (3 - 1)) =
      164152 / 1142761 := by
    dsimp [a, b]; norm_num
  have hforest : ∀ z : ℂ, ‖z‖ ≤ 164152 / 1142761 →
      Polynomial.aeval z (completeGraph (Fin 4)).forestPolynomial ≠ 0 := fun z hz ↦
    forestPolynomial_aeval_ne_zero_of_prod_le_Ioc (completeGraph (Fin 4)) le_rfl
      (by dsimp [a]; norm_num) (by dsimp [a]; norm_num) hb_mem hprod_poly
      (hrad_eq.symm ▸ hz) hmax.le
  have hchrom : ∀ q : ℂ, (2321 / 1000 : ℝ) * 3 ≤ ‖q‖ →
      Polynomial.aeval q (completeGraph (Fin 4)).chromaticPolynomial ≠ 0 := by
    intro q hq hzero
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) hq
    have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
    have hf_zero := ((completeGraph (Fin 4)).aeval_chromaticPolynomial_eq_zero_iff hq_ne).mp hzero
    have hnorm_inv : ‖(-1 / q : ℂ)‖ ≤ 164152 / 1142761 := by
      rw [norm_div, norm_neg, norm_one, div_le_iff₀ hq_pos]
      have h1 : (1 : ℝ) ≤ (164152 / 1142761 : ℝ) * ((2321 / 1000 : ℝ) * 3) := by norm_num
      nlinarith
    exact hforest (-1 / q) hnorm_inv hf_zero
  exact ⟨hmax, heg, hb_mem, hprod_poly, hprod_t, hforest, hchrom⟩

end MainGeneral

end Papers.arxiv_2505_04366
