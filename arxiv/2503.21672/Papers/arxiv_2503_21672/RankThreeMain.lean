module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.RankThreeOutcomes

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Even Rank-3 Case, Full Outcome-`\mathcal{A}` Classification, and Conclusion Results

Complete characterization of Avoider winning as last player on linear hypergraphs of rank `3`
(`arXiv:2503.21672v1`), together with the conclusion results on minimum degree and cut vertices:

- Proposition `\ref{prop:3unif_A_even}`: even connected reduced rank-`3` case with a `2`-edge.
- Corollary `\ref{coro:3unif_A_even}`: even connected reduced `3`-uniform case (cycle/prism).
- Theorem `\ref{theo:3unif_A}`: component decomposition (`outcome_eq_avoider_iff_components`) and
  full characterization of `AvoiderWinsLast` on finite reduced linear hypergraphs of rank `3`.
- Conclusion: `theo_minDegree_four_cutVertex`, Figure `\ref{fig:counterexampledegree3}`
  (`counterexampleMinDegreeThree`), and unassumed `RankThreeMinDegreeConjecture`.

## Main declarations

- `prop_3unif_A_even`, `prop_3unif_A_even_outcome`, `coro_3unif_A_even`,
  `coro_3unif_A_even_outcome`, `outcome_eq_avoider_iff_components`, `theo_3unif_A`,
  `theo_3unif_A_outcome`, `theo_3unif_A_of_not_empty_mem`, `theo_3unif_A_of_nonempty`,
  `theo_minDegree_four_cutVertex`, `counterexampleMinDegreeThree`,
  `RankThreeMinDegreeConjecture`, `not_rankThreeMinDegree_three`.

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 711–723, 841–965):
  `theo:3unif_A`, `prop:3unif_A_even`, `coro:3unif_A_even`, `fig:counterexampledegree3`,
  minimum-degree conjecture, and `d = 4` cut-vertex result.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section EvenCaseRankThree

variable {V : Type*}

private lemma outcome_eq_enforcer_of_empty_mem' {H : Hypergraph V} (hV : V(H).Finite)
    (hemp : ∅ ∈ E(H)) : outcome H = .enforcer :=
  (outcome_eq_enforcer_iff_first_and_second hV).mpr
    ⟨enforcerWins_of_empty_mem hV hemp true, enforcerWins_of_empty_mem hV hemp false⟩

private lemma not_empty_mem_of_avoiderWinsLast {H : Hypergraph V} (hA : AvoiderWinsLast H) :
    ∅ ∉ E(H) := fun hemp ↦ by
  have h1 : outcome H = .avoider := outcome_eq_avoider_iff.mpr hA
  have h2 : outcome H = .enforcer := outcome_eq_enforcer_of_empty_mem' hA.finite hemp
  rw [h1] at h2; exact Outcome.noConfusion h2

private lemma enforcerWins_of_forall_exists_subset' {b : Bool} {G₁ G₂ : Hypergraph V}
    (hV : V(G₁) = V(G₂)) (hsub : ∀ e₂ ∈ E(G₂), ∃ e₁ ∈ E(G₁), e₁ ⊆ e₂)
    (hwin : EnforcerWins b G₂) : EnforcerWins b G₁ := by
  induction hwin generalizing G₁ with
  | base b' hV0 hemp =>
    obtain ⟨e₁, he₁, he₁0⟩ := hsub ∅ hemp
    exact .base b' (hV.trans hV0) (Set.eq_empty_of_subset he₁0 rfl ▸ he₁)
  | enfStep y hy _ ih =>
    refine .enfStep y (hV.symm ▸ hy) (ih (by simp [hV]) fun e₂ he₂ ↦ ?_)
    obtain ⟨he₂G, hy₂⟩ := mem_deleteVertex_edgeSet_iff.mp he₂
    obtain ⟨e₁, he₁, h₁₂⟩ := hsub e₂ he₂G
    exact ⟨e₁, mem_deleteVertex_edgeSet_iff.mpr ⟨he₁, fun hy₁ ↦ hy₂ (h₁₂ hy₁)⟩, h₁₂⟩
  | avoStep hne _ ih =>
    refine .avoStep (hV.symm ▸ hne) fun x hx ↦ ih x (hV ▸ hx) (by simp [hV]) fun f₂ hf₂ ↦ ?_
    obtain ⟨e₂, he₂, rfl⟩ := mem_contractVertex_edgeSet_iff.mp hf₂
    obtain ⟨e₁, he₁, h₁₂⟩ := hsub e₂ he₂
    exact ⟨e₁ \ {x}, mem_contractVertex_edgeSet_iff.mpr ⟨e₁, he₁, rfl⟩,
      Set.sdiff_subset_sdiff_left h₁₂⟩

private lemma walk_getVert_props'' {H : Hypergraph V} {u v : V} (w : H.Walk u v) :
    w.getVert w.length = v ∧
      (∀ k (hk : k < w.length),
        w.getVert k ∈ w.edges[k]'(w.length_edges.symm ▸ hk) ∧
          w.getVert (k + 1) ∈ w.edges[k]'(w.length_edges.symm ▸ hk)) ∧
      (∀ k, k ≤ w.length →
        H.dist u (w.getVert k) ≤ k ∧ H.dist (w.getVert k) v ≤ w.length - k) := by
  induction w with
  | nil hu => simp [Hypergraph.dist_self]
  | @cons u x v e he hux hxe _ p ih =>
    refine ⟨by simpa using ih.1, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · cases k with
      | zero => simp [hux, hxe]
      | succ k => simpa using ih.2.1 k (by simpa using hk)
    · cases k with
      | zero => exact ⟨by simp [Hypergraph.dist_self], Hypergraph.dist_le_walk_length _⟩
      | succ k =>
        have hk' : k ≤ p.length := by simpa using hk
        obtain ⟨hd1, hd2⟩ := ih.2.2 k hk'
        have hr_ux : H.VertReachable u x := Hypergraph.VertReachable.of_mem_edgeSet he hux hxe
        have hd_ux : H.dist u x ≤ 1 :=
          (Hypergraph.dist_le_walk_length (Hypergraph.Walk.single e he hux hxe ‹_›)).trans_eq
            (Hypergraph.Walk.length_single e he hux hxe ‹_›)
        have hr_xk := (p.take k hk').vertReachable
        have htri := (Hypergraph.dist_triangle_of_vertReachable hr_ux hr_xk).trans
          (Nat.add_le_add hd_ux hd1)
        refine ⟨?_, by simpa using hd2⟩
        simpa [Nat.add_comm] using htri

private lemma dist_le_one_of_mem_edge'' {H : Hypergraph V} {e : Set V} (he : e ∈ E(H))
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : H.dist u v ≤ 1 := by
  by_cases huv : u = v; · subst huv; simp [Hypergraph.dist_self]
  · exact (Hypergraph.dist_eq_one_iff.mpr ⟨huv, e, he, hu, hv⟩).le

private lemma formsLinearSimpleWalk_singleton {f : Set V} (hfin : f.Finite) (hne : f.Nonempty) :
    FormsLinearSimpleWalk (walkHypergraph [f]) [f] :=
  formsLinearSimpleWalk_mk (by simp) (by simp)
    (fun g hg ↦ List.mem_singleton.mp hg ▸ ⟨hfin, hne⟩)
    (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
    (fun _ hi ↦ by simp at hi) (fun _ _ _ hj _ ↦ by simp at hj; omega)

private lemma walkHypergraph_isSubhypergraph {H : Hypergraph V} {es : List (Set V)}
    (h : ∀ e ∈ es, e ∈ E(H)) : (walkHypergraph es).IsSubhypergraph H :=
  ⟨fun _ hw ↦ by
    obtain ⟨g, hg, hwg⟩ := Set.mem_sUnion.mp (walkHypergraph_vertexSet es ▸ hw)
    have hge : g ∈ es := by simpa [walkHypergraph_edgeSet] using hg
    exact H.mem_vertexSet_of_mem_edgeSet (h g hge) hwg,
   fun g hg ↦ h g (by simpa [walkHypergraph_edgeSet] using hg)⟩

private lemma unique_two_edge_of_avoiderWinsLast {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) (hlin : H.IsLinear) (hb : H.IsBounded 3)
    (hA : AvoiderWinsLast H) (hcard23 : ∀ f ∈ E(H), f.ncard = 2 ∨ f.ncard = 3) :
    ∀ f₁ ∈ E(H), ∀ f₂ ∈ E(H), f₁.ncard = 2 → f₂.ncard = 2 → f₁ = f₂ := by
  classical
  by_contra hnot; push Not at hnot
  obtain ⟨g₁, hg₁, g₂, hg₂, hc1, hc2, hne_g⟩ := hnot
  let P2 : Set (V × V) := {q : V × V | q.1 ∈ V(H) ∧ q.2 ∈ V(H) ∧
    ∃ e₁ ∈ E(H), ∃ e₂ ∈ E(H), e₁ ≠ e₂ ∧ e₁.ncard = 2 ∧ e₂.ncard = 2 ∧
      q.1 ∈ e₁ ∧ q.2 ∈ e₂}
  have hP2_fin : P2.Finite := (hV.prod hV).subset fun _ hq ↦ ⟨hq.1, hq.2.1⟩
  have hP2_ne : P2.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := (Set.ncard_pos (hb.finite_of_mem hg₁)).mp (by omega)
    obtain ⟨v₀, hv₀⟩ := (Set.ncard_pos (hb.finite_of_mem hg₂)).mp (by omega)
    exact ⟨(u₀, v₀), H.mem_vertexSet_of_mem_edgeSet hg₁ hu₀,
      H.mem_vertexSet_of_mem_edgeSet hg₂ hv₀, g₁, hg₁, g₂, hg₂, hne_g, hc1, hc2, hu₀, hv₀⟩
  obtain ⟨q₀, hq₀_fin, hq₀_min⟩ := hP2_fin.toFinset.exists_min_image
    (fun q : V × V ↦ H.dist q.1 q.2)
    ⟨hP2_ne.choose, hP2_fin.mem_toFinset.mpr hP2_ne.choose_spec⟩
  rcases q₀ with ⟨u, v⟩
  obtain ⟨huV, hvV, f₁, hf₁, f₂, hf₂, hfne, hf₁2, hf₂2, huf₁, hvf₂⟩ :=
    hP2_fin.mem_toFinset.mp hq₀_fin
  dsimp only at huV hvV huf₁ hvf₂ hq₀_min
  have hmin : ∀ {e₁ e₂ : Set V} {a b : V}, e₁ ∈ E(H) → e₂ ∈ E(H) → e₁ ≠ e₂ →
      e₁.ncard = 2 → e₂.ncard = 2 → a ∈ e₁ → b ∈ e₂ → H.dist u v ≤ H.dist a b :=
    fun {e₁ e₂ a b} he₁ he₂ hne hc1' hc2' ha hb' ↦
      hq₀_min (a, b) (hP2_fin.mem_toFinset.mpr ⟨H.mem_vertexSet_of_mem_edgeSet he₁ ha,
        H.mem_vertexSet_of_mem_edgeSet he₂ hb', e₁, he₁, e₂, he₂, hne, hc1', hc2', ha, hb'⟩)
  have hinter1 : ∀ {a b : Set V} {w : V}, a ∈ E(H) → b ∈ E(H) → a ≠ b → w ∈ a → w ∈ b →
      (a ∩ b).ncard = 1 := fun {a b w} ha hb hne hwa hwb ↦ by
    have heq : a ∩ b = {w} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hwa, hwb⟩, fun z hz ↦ hlin.inter_subsingleton ha hb hne hz ⟨hwa, hwb⟩⟩
    rw [heq, Set.ncard_singleton]
  have hex_nun : ∃ N : Hypergraph V, N.IsSubhypergraph H ∧ IsNunchaku N := by
    by_cases huv : u = v
    · subst huv
      let es := [f₁, f₂]; let N := walkHypergraph es
      have hwalk : FormsLinearSimpleWalk N es := by
        refine formsLinearSimpleWalk_mk (by simp [es]) (by simp [es, hfne]) (fun g hg ↦ ?_)
          (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _) (fun i hi ↦ ?_)
          (fun i j hi hj hij ↦ by simp [es] at hj; omega)
        · rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨hb.finite_of_mem hf₁, (Set.ncard_pos (hb.finite_of_mem hf₁)).mp (by omega)⟩
          · rw [List.mem_singleton.mp hg']
            exact ⟨hb.finite_of_mem hf₂, (Set.ncard_pos (hb.finite_of_mem hf₂)).mp (by omega)⟩
        · obtain rfl : i = 0 := by simp [es] at hi; omega
          exact hinter1 hf₁ hf₂ hfne huf₁ hvf₂
      exact ⟨N, walkHypergraph_isSubhypergraph fun g hg ↦ by
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact hf₁
          · exact List.mem_singleton.mp hg' ▸ hf₂,
        (isNunchaku_def N).mpr ⟨es, by simp [es], hwalk, hf₁2, hf₂2,
          fun i hi h0 hl ↦ by simp [es] at hl; omega⟩⟩
    · obtain ⟨p, hp, hlen⟩ := hc.exists_isPath_length_eq_dist huV hvV
      obtain ⟨hend, hmem, hdist⟩ := walk_getVert_props'' p
      let es := p.edges
      have hes_len : es.length = p.length := p.length_edges
      have hpos : 0 < es.length := hes_len ▸ p.length_pos_of_ne huv
      have heH : ∀ g ∈ es, g ∈ E(H) := fun g hg ↦ p.mem_edgeSet_of_mem_edges hg
      have he3 : ∀ g ∈ es, g.ncard = 3 := fun g hg ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
        have heE := heH _ (List.getElem_mem hk)
        refine (hcard23 _ heE).resolve_left fun hc2' ↦ ?_
        by_cases hkf₂ : es[k] = f₂
        · have := (hdist k (by omega)).1
          have := hmin hf₁ heE (hkf₂ ▸ hfne) hf₁2 hc2' huf₁ (hmem k (hes_len ▸ hk)).1; omega
        · have := (hdist (k + 1) (by omega)).2
          have := hmin heE hf₂ hkf₂ hc2' hf₂2 (hmem k (hes_len ▸ hk)).2 hvf₂; omega
      have hwalk_es : FormsLinearSimpleWalk (walkHypergraph es) es := by
        refine formsLinearSimpleWalk_mk (List.length_pos_iff.mp hpos) hp.2
          (fun g hg ↦ ⟨hb.finite_of_mem (heH g hg),
            (Set.ncard_pos (hb.finite_of_mem (heH g hg))).mp (by rw [he3 g hg]; decide)⟩)
          (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _)
          (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
        · have hne_e : es[i] ≠ es[i + 1] := fun h ↦
            (by omega : i ≠ i + 1) ((List.Nodup.getElem_inj_iff hp.2).mp h)
          exact hinter1 (heH _ (List.getElem_mem (by omega))) (heH _ (List.getElem_mem hi))
            hne_e (hmem i (by omega)).2 (hmem (i + 1) (hes_len ▸ hi)).1
        · rw [Set.disjoint_left]; intro w hwi hwj
          have := dist_le_one_of_mem_edge'' (heH _ (List.getElem_mem hi))
            (hmem i (hes_len ▸ hi)).1 hwi
          have := dist_le_one_of_mem_edge'' (heH _ (List.getElem_mem hj)) hwj
            (hmem j (hes_len ▸ hj)).2
          have hwV := H.mem_vertexSet_of_mem_edgeSet (heH _ (List.getElem_mem hi)) hwi
          have := hc.dist_triangle huV (p.getVert_mem_vertexSet i) hwV
          have := hc.dist_triangle huV hwV (p.getVert_mem_vertexSet (j + 1))
          have := hc.dist_triangle huV (p.getVert_mem_vertexSet (j + 1)) hvV
          have := (hdist i (by omega)).1; have := (hdist (j + 1) (by omega)).2; omega
      have hf₁_walk := formsLinearSimpleWalk_singleton (hb.finite_of_mem hf₁)
        ((Set.ncard_pos (hb.finite_of_mem hf₁)).mp (by omega))
      have hf₂_walk := formsLinearSimpleWalk_singleton (hb.finite_of_mem hf₂)
        ((Set.ncard_pos (hb.finite_of_mem hf₂)).mp (by omega))
      have hne_f₁ : ∀ k (hk : k < es.length), f₁ ≠ es[k] := fun k hk h ↦ by
        have := he3 _ (List.getElem_mem hk); rw [← h, hf₁2] at this; omega
      have hne_f₂ : ∀ k (hk : k < es.length), es[k] ≠ f₂ := fun k hk h ↦ by
        have := he3 _ (List.getElem_mem hk); rw [h, hf₂2] at this; omega
      have hadj₁ : (f₁ ∩ es[0]).ncard = 1 := hinter1 hf₁ (heH _ (List.getElem_mem hpos))
        (hne_f₁ 0 hpos) huf₁ (by simpa using (hmem 0 (hes_len ▸ hpos)).1)
      have hvl : v ∈ es[es.length - 1] := by
        have hv_in := (hmem (p.length - 1) (by omega)).2
        rw [Nat.sub_add_cancel (hes_len ▸ hpos), hend] at hv_in
        have heq : p.edges[p.length - 1]'(p.length_edges ▸ Nat.sub_lt (hes_len ▸ hpos)
            Nat.one_pos) = es[es.length - 1] := by congr 1; simp [es, hes_len]
        exact heq ▸ hv_in
      have hadj₂ : (es[es.length - 1] ∩ f₂).ncard = 1 :=
        hinter1 (heH _ (List.getElem_mem (Nat.sub_lt hpos Nat.one_pos))) hf₂
          (hne_f₂ (es.length - 1) (by omega)) hvl hvf₂
      have hdisj₁ : ∀ k (hk : k < es.length), 0 < k → Disjoint f₁ es[k] := fun k hk _ ↦ by
        rw [Set.disjoint_left]; intro w hwf hwk
        have := dist_le_one_of_mem_edge'' (heH _ (List.getElem_mem hk))
          hwk (hmem k (hes_len ▸ hk)).2
        have := hc.dist_triangle (H.mem_vertexSet_of_mem_edgeSet hf₁ hwf)
          (p.getVert_mem_vertexSet (k + 1)) hvV
        have := (hdist (k + 1) (by omega)).2
        have := hmin hf₁ hf₂ hfne hf₁2 hf₂2 hwf hvf₂; omega
      have hdisj₂ : ∀ k (hk : k < es.length), k < es.length - 1 → Disjoint es[k] f₂ :=
        fun k hk _ ↦ by
          rw [Set.disjoint_left]; intro w hwk hwf
          have := dist_le_one_of_mem_edge'' (heH _ (List.getElem_mem hk))
            (hmem k (hes_len ▸ hk)).1 hwk
          have := hc.dist_triangle huV (p.getVert_mem_vertexSet k)
            (H.mem_vertexSet_of_mem_edgeSet hf₂ hwf)
          have := (hdist k (by omega)).1
          have := hmin hf₁ hf₂ hfne hf₁2 hf₂2 huf₁ hwf; omega
      have hdisj₁₂ : Disjoint f₁ f₂ := by
        rw [Set.disjoint_left]; intro w hw1 hw2
        have := hmin hf₁ hf₂ hfne hf₁2 hf₂2 hw1 hw2
        rw [H.dist_self w] at this
        have : 0 < H.dist u v := by rw [← hlen]; exact p.length_pos_of_ne huv
        omega
      let es₁ := [f₁] ++ es; let N₁ := walkHypergraph es₁
      have hes₁_len : es₁.length = es.length + 1 := by simp [es₁]
      have hes₁_last : es₁[es₁.length - 1]'(by omega) = es[es.length - 1] := by
        rw [← List.getLast_eq_getElem (by simp [es₁]),
          ← List.getLast_eq_getElem (List.ne_nil_of_length_pos hpos)]
        simp only [es₁, List.singleton_append, List.getLast_cons (List.ne_nil_of_length_pos hpos)]
      have hwalk₁ : FormsLinearSimpleWalk N₁ es₁ := by
        refine formsLinearSimpleWalk_append hf₁_walk hwalk_es
          (walkHypergraph_vertexSet es₁) (walkHypergraph_edgeSet es₁)
          (by simpa using hne_f₁ 0 hpos) (by simpa using hadj₁) fun i j hi hj hij ↦ ?_
        simp only [List.length_singleton] at hi hij
        obtain rfl : i = 0 := by omega
        exact hdisj₁ j hj (by omega)
      let es' := es₁ ++ [f₂]; let N := walkHypergraph es'
      have hwalk' : FormsLinearSimpleWalk N es' := by
        refine formsLinearSimpleWalk_append hwalk₁ hf₂_walk
          (walkHypergraph_vertexSet es') (walkHypergraph_edgeSet es')
          (by rw [hes₁_last, List.getElem_singleton]; exact hne_f₂ (es.length - 1) (by omega))
          (by rw [hes₁_last, List.getElem_singleton]; exact hadj₂)
          fun i j hi hj hij ↦ ?_
        simp only [List.length_singleton] at hj
        obtain rfl : j = 0 := by omega
        simp only [List.getElem_singleton]
        rw [hes₁_len] at hi hij
        rcases i with _ | i
        · exact hdisj₁₂
        · simp only [es₁, List.singleton_append, List.getElem_cons_succ]
          exact hdisj₂ i (by omega) (by omega)
      have hes'_len : es'.length = es.length + 2 := by simp [es', es₁]
      have hes'_last : es'[es'.length - 1]'(by omega) = f₂ := by
        rw [← List.getLast_eq_getElem (by simp [es'])]; simp [es']
      have hN_nun : IsNunchaku N := by
        refine (isNunchaku_def N).mpr ⟨es', by omega, hwalk', ?_, ?_, fun i hi hi0 hil ↦ ?_⟩
        · simp [es', es₁, hf₁2]
        · rw [hes'_last, hf₂2]
        · rw [List.getElem_append_left (by omega : i < es₁.length)]
          rcases i with _ | k
          · omega
          · simp only [es₁, List.singleton_append, List.getElem_cons_succ]
            exact he3 _ (List.getElem_mem (by omega))
      have hNsub : N.IsSubhypergraph H := walkHypergraph_isSubhypergraph fun g hg ↦ by
        rcases List.mem_append.mp hg with hg₁ | hg₂
        · exact (List.mem_cons.mp hg₁).elim (fun h ↦ h ▸ hf₁) (heH g)
        · exact List.mem_singleton.mp hg₂ ▸ hf₂
      exact ⟨N, hNsub, hN_nun⟩
  obtain ⟨N, hNsub, hN_nun⟩ := hex_nun
  have hN_win : EnforcerWinsSecondLast N :=
    ((outcome_eq_secondLast_iff hN_nun.isOdd.finite).mp (outcome_isNunchaku hN_nun)).2
  exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast hV).mp hA
    (prop_monotonicity_enforcerWinsSecondLast hNsub hV hN_win)

/-- Proposition `\ref{prop:3unif_A_even}`: on an even connected reduced linear hypergraph of rank
`3` containing a `2`-edge, Avoider wins as last player if and only if `H` is an isolated
`2`-edge. -/
theorem prop_3unif_A_even {H : Hypergraph V} (he : IsEven H) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hb : H.IsBounded 3)
    (h2 : ∃ e ∈ E(H), e.ncard = 2) :
    AvoiderWinsLast H ↔ IsIsolatedTwoEdge H := by
  classical
  refine ⟨fun hA ↦ ?_, fun hiso ↦ ?_⟩
  · have hV := he.finite
    have h0 : ∅ ∉ E(H) := not_empty_mem_of_avoiderWinsLast hA
    have h1 : ∀ z : V, {z} ∉ E(H) := fun z hz ↦ prop_one_edge_not_avoiderWinsLast hz hA
    have hcard23 : ∀ f ∈ E(H), f.ncard = 2 ∨ f.ncard = 3 := fun f hf ↦ by
      have hfin := hb.finite_of_mem hf
      have hle := hb.ncard_le hf
      have hne0 : f.ncard ≠ 0 := fun hc0 ↦ h0 (((Set.ncard_eq_zero hfin).mp hc0) ▸ hf)
      have hne1 : f.ncard ≠ 1 := fun hc1 ↦ by
        obtain ⟨z, rfl⟩ := Set.ncard_eq_one.mp hc1; exact h1 z hf
      omega
    obtain ⟨e, heE, he2⟩ := h2
    have he_uniq := unique_two_edge_of_avoiderWinsLast hV hc hlin hb hA hcard23
    let H' : Hypergraph (Option V) := H.image Option.some
    have his : H.Iso H' := iso_of_image_injOn (Function.Injective.injOn (Option.some_injective V))
    have hVH' : V(H').Finite := hV.image Option.some
    let H₀ : Hypergraph (Option V) := hypergraphUnion H' (Hypergraph.trivialOn {none})
    have hdisj : Disjoint V(H') {(none : Option V)} :=
      Set.disjoint_singleton_right.mpr (by simp [H'])
    have hoH₀ : outcome H₀ = .avoider :=
      (coro_isolated_add hVH' (Set.finite_singleton none) hdisj).trans
        ((iso_outcome_eq his).symm.trans (outcome_eq_avoider_iff.mpr hA))
    have hVH₀ : V(H₀).Finite := finite_vertexSet_hypergraphUnion hVH' (Set.finite_singleton none)
    have ho_odd : IsOdd H₀ := (isOdd_def H₀).mpr ⟨hVH₀, by
      rw [order_hypergraphUnion_of_disjoint hVH' (Set.finite_singleton none) hdisj,
        ← his.order_eq, Hypergraph.trivialOn_order, Set.ncard_singleton]
      rcases he.even with ⟨k, hk⟩; exact ⟨k, by omega⟩⟩
    let e₁ : Set (Option V) := insert none (Option.some '' e)
    let H₁ : Hypergraph (Option V) :=
      { vertexSet := V(H₀)
        edgeSet := insert e₁ (E(H₀) \ {Option.some '' e})
        subset_vertexSet_of_mem_edgeSet' := fun g hg ↦ by
          rcases hg with rfl | hg'
          · rw [hypergraphUnion_vertexSet, Hypergraph.trivialOn_vertexSet,
              Hypergraph.image_vertexSet]
            exact Set.insert_subset (Or.inr rfl) ((Set.image_mono
              (H.subset_vertexSet_of_mem_edgeSet heE)).trans Set.subset_union_left)
          · exact H₀.subset_vertexSet_of_mem_edgeSet hg'.1 }
    have hVH₁ : V(H₁).Finite := hVH₀
    have hVH₁_eq : V(H₁) = V(H') ∪ {none} := by
      change V(H₀) = V(H') ∪ {none}
      rw [hypergraphUnion_vertexSet, Hypergraph.trivialOn_vertexSet]
    have hEH₀_eq : E(H₀) = E(H') := by
      rw [hypergraphUnion_edgeSet, Hypergraph.trivialOn_edgeSet, Set.union_empty]
    have hH₁_odd : IsOdd H₁ := (isOdd_def H₁).mpr ⟨hVH₀, ho_odd.odd⟩
    have hnE_false₀ : ¬ EnforcerWins false H₀ := (avoiderWins_iff_not_enforcerWins hVH₀ true).mp
      ((outcome_eq_avoider_iff_first_and_second hVH₀).mp hoH₀).1
    have hA_H₁ : AvoiderWinsLast H₁ := by
      refine (avoiderWinsLast_def H₁).mpr
        (Or.inr ⟨hH₁_odd, (avoiderWins_iff_not_enforcerWins hVH₁ true).mpr fun hE₁ ↦ ?_⟩)
      refine hnE_false₀ (enforcerWins_of_forall_exists_subset' (G₁ := H₀) (G₂ := H₁) rfl
        (fun g hg ↦ ?_) hE₁)
      change g ∈ insert e₁ (E(H₀) \ {Option.some '' e}) at hg
      rcases hg with rfl | hg'
      · exact ⟨Option.some '' e, hEH₀_eq ▸ Hypergraph.image_mem_edgeSet_image heE,
          Set.subset_insert none _⟩
      · exact ⟨g, hg'.1, Subset.rfl⟩
    have hH₁_conn : H₁.IsConnected := by
      have hc' : H'.IsConnected := his.isConnected_iff.mp hc
      have hE'_adj : ∀ {x y : Option V}, H'.Adj x y → H₁.Adj x y := fun ⟨g, hg, hxg, hyg⟩ ↦ by
        by_cases hge : g = Option.some '' e
        · refine ⟨e₁, Or.inl rfl, Set.mem_insert_of_mem none (hge ▸ hxg),
            Set.mem_insert_of_mem none (hge ▸ hyg)⟩
        · exact ⟨g, Or.inr ⟨hEH₀_eq ▸ hg, hge⟩, hxg, hyg⟩
      have hreach_lift : ∀ {a b : Option V}, H'.VertReachable a b → H₁.VertReachable a b := by
        rintro a b ⟨ha, hb, hrel⟩
        refine ⟨hVH₁_eq ▸ Or.inl ha, hVH₁_eq ▸ Or.inl hb, ?_⟩
        clear ha hb
        induction hrel with | refl => exact .refl | tail _ hadj ih => exact ih.tail (hE'_adj hadj)
      obtain ⟨a₀, ha₀⟩ := (Set.ncard_pos (hb.finite_of_mem heE)).mp (by omega)
      have hnone_a₀ : H₁.Adj none (Option.some a₀) :=
        ⟨e₁, Or.inl rfl, Set.mem_insert none _, Set.mem_insert_of_mem none ⟨a₀, ha₀, rfl⟩⟩
      have hto : ∀ u ∈ V(H₁), H₁.VertReachable u (Option.some a₀) := fun u hu ↦ by
        rcases (hVH₁_eq ▸ hu) with hu' | rfl
        · exact hreach_lift (hc'.2 hu' ⟨a₀, H.mem_vertexSet_of_mem_edgeSet heE ha₀, rfl⟩)
        · exact Hypergraph.VertReachable.of_adj hnone_a₀
      exact (Hypergraph.isConnected_def H₁).mpr
        ⟨⟨none, hVH₁_eq ▸ Or.inr rfl⟩, fun u hu v hv ↦ (hto u hu).trans (hto v hv).symm⟩
    have hH₁_lin : H₁.IsLinear := by
      have hlin' : H'.IsLinear := his.isLinear_iff.mp hlin
      have hno_none : ∀ g ∈ E(H₀), none ∉ g := fun g hg hnone ↦ by
        obtain ⟨f, _, rfl⟩ := Hypergraph.mem_edgeSet_image.mp (hEH₀_eq ▸ hg)
        rcases hnone with ⟨_, _, hx⟩; cases hx
      have hint_e₁ : ∀ g ∈ E(H₀), e₁ ∩ g = (Option.some '' e) ∩ g := fun g hg ↦ by
        ext w; simp only [e₁, Set.mem_inter_iff, Set.mem_insert_iff]
        exact ⟨fun ⟨hw, hwg⟩ ↦ ⟨hw.elim (fun h ↦ (hno_none g hg (h ▸ hwg)).elim) id, hwg⟩,
          fun ⟨hw, hwg⟩ ↦ ⟨Or.inr hw, hwg⟩⟩
      rw [Hypergraph.isLinear_def]; intro g₁ hg₁ g₂ hg₂ hne
      rcases hg₁ with rfl | ⟨hg₁₀, hne₁⟩ <;> rcases hg₂ with rfl | ⟨hg₂₀, hne₂⟩
      · exact False.elim (hne rfl)
      · rw [hint_e₁ g₂ hg₂₀]; exact hlin'.inter_subsingleton
          (Hypergraph.image_mem_edgeSet_image heE) (hEH₀_eq ▸ hg₂₀) (Ne.symm hne₂)
      · rw [Set.inter_comm, hint_e₁ g₁ hg₁₀]; exact hlin'.inter_subsingleton
          (Hypergraph.image_mem_edgeSet_image heE) (hEH₀_eq ▸ hg₁₀) (Ne.symm hne₁)
      · exact hlin'.inter_subsingleton (hEH₀_eq ▸ hg₁₀) (hEH₀_eq ▸ hg₂₀) hne
    have hH₁_unif : H₁.IsUniform 3 := by
      rw [Hypergraph.isUniform_def]; intro g hg
      rcases hg with rfl | ⟨hg₀, hne_e⟩
      · have hfin_img := (hb.finite_of_mem heE).image Option.some
        have hnone : none ∉ Option.some '' e := fun ⟨_, _, h⟩ ↦ by cases h
        refine ⟨hfin_img.insert none, ?_⟩
        rw [Set.ncard_insert_of_notMem hnone hfin_img,
          Set.ncard_image_of_injective e (Option.some_injective V), he2]
      · obtain ⟨f, hf, rfl⟩ := Hypergraph.mem_edgeSet_image.mp (hEH₀_eq ▸ hg₀)
        have hf3 := (hcard23 f hf).resolve_left fun h2' ↦
          hne_e (congrArg (Set.image Option.some) (he_uniq f hf e heE h2' he2))
        refine ⟨(hb.finite_of_mem hf).image Option.some, ?_⟩
        rw [Set.ncard_image_of_injective f (Option.some_injective V), hf3]
    have hH₁_tree : IsLinearTree H₁ :=
      (coro_3unif_A_odd hH₁_odd hH₁_conn hH₁_lin hH₁_unif).mp hA_H₁
    have hE_eq : ∀ f ∈ E(H), f = e := fun f hf ↦ by
      by_contra hfe
      have hsf_mem : Option.some '' f ∈ E(H₁) :=
        Or.inr ⟨hEH₀_eq ▸ Hypergraph.image_mem_edgeSet_image hf,
          fun h ↦ hfe ((Set.image_eq_image (Option.some_injective V)).mp h)⟩
      have hne_none_img : ∀ s t : Set V,
          insert (none : Option V) (Option.some '' s) ≠ Option.some '' t := fun s t h ↦ by
        rcases (h ▸ Set.mem_insert none _ : (none : Option V) ∈ Option.some '' t) with
          ⟨_, _, h'⟩; cases h'
      have hsize : 2 ≤ H₁.size := by
        have hle := Set.ncard_le_ncard (Set.insert_subset (Or.inl rfl : e₁ ∈ E(H₁))
          (Set.singleton_subset_iff.mpr hsf_mem)) (H₁.finite_edgeSet_of_finite_vertexSet hVH₀)
        rw [Set.ncard_pair (hne_none_img e f), ← Hypergraph.size_def] at hle; exact hle
      have hex_leaf : ∃ g, IsLeafEdge H₁ g ∧ g ≠ e₁ := by
        by_contra hnone; push Not at hnone
        by_cases he₁L : IsLeafEdge H₁ e₁
        · have hs1 := prop_leafedge_one hH₁_tree
            (Set.eq_singleton_iff_unique_mem.mpr ⟨he₁L, hnone⟩); omega
        · obtain ⟨_, _, hE0⟩ := (isIsolatedVertex_def H₁).mp
            (prop_leafedge_zero hH₁_tree fun g hg ↦ he₁L (hnone g hg ▸ hg))
          exact Set.notMem_empty e₁ (hE0 ▸ (Or.inl rfl : e₁ ∈ E(H₁)))
      obtain ⟨g, hgL, hge₁⟩ := hex_leaf
      rcases hgL.mem with rfl | ⟨hg₀, hge⟩
      · exact hge₁ rfl
      · obtain ⟨f₀, hf₀, rfl⟩ := Hypergraph.mem_edgeSet_image.mp (hEH₀_eq ▸ hg₀)
        have hf₀3 := (hcard23 f₀ hf₀).resolve_left fun h2' ↦
          hge (congrArg (Set.image Option.some) (he_uniq f₀ hf₀ e heE h2' he2))
        have hdeg_eq : ∀ x ∈ V(H), H₁.degree (Option.some x) = H.degree x := fun x _ ↦ by
          symm; rw [Hypergraph.degree_def, Hypergraph.degree_def]
          let φ : Set V → Set (Option V) := fun e₀ ↦ if e₀ = e then e₁ else Option.some '' e₀
          refine Set.ncard_congr (fun e₀ _ ↦ φ e₀) (fun e₀ he₀ ↦ ?_) (fun a b _ _ hab ↦ ?_)
            (fun g₁ hg₁ ↦ ?_)
          · obtain ⟨he₀E, hxe₀⟩ := Hypergraph.mem_incEdges_iff.mp he₀
            rw [Hypergraph.mem_incEdges_iff]
            dsimp only [φ]; split_ifs with heq
            · exact ⟨Or.inl rfl, Set.mem_insert_of_mem none ⟨x, heq ▸ hxe₀, rfl⟩⟩
            · exact ⟨Or.inr ⟨hEH₀_eq ▸ Hypergraph.image_mem_edgeSet_image he₀E,
                fun h ↦ heq ((Set.image_eq_image (Option.some_injective V)).mp h)⟩,
                ⟨x, hxe₀, rfl⟩⟩
          · dsimp only [φ] at hab; split_ifs at hab with ha hb hb
            · exact ha.trans hb.symm
            · exact (hne_none_img e b hab).elim
            · exact (hne_none_img e a hab.symm).elim
            · exact (Set.image_eq_image (Option.some_injective V)).mp hab
          · obtain ⟨hg₁E, hxg₁⟩ := Hypergraph.mem_incEdges_iff.mp hg₁
            rcases hg₁E with rfl | ⟨hg₁₀, hne_e₁⟩
            · rcases hxg₁ with h | ⟨x', hx', hxx'⟩
              · cases h
              · exact ⟨e, Hypergraph.mem_incEdges_iff.mpr
                  ⟨heE, Option.some.inj hxx' ▸ hx'⟩, by simp [φ]⟩
            · obtain ⟨f₁, hf₁E, rfl⟩ := Hypergraph.mem_edgeSet_image.mp (hEH₀_eq ▸ hg₁₀)
              rcases hxg₁ with ⟨x', hx', hxx'⟩
              have hf₁e : f₁ ≠ e := fun h ↦ hne_e₁ (congrArg (Set.image Option.some) h)
              exact ⟨f₁, Hypergraph.mem_incEdges_iff.mpr ⟨hf₁E, Option.some.inj hxx' ▸ hx'⟩,
                by simp [φ, hf₁e]⟩
        have hf₀_leaf : IsLeafEdge H f₀ := (isLeafEdge_def H f₀).mpr
          ⟨hf₀, fun u hu v hv ↦ Option.some.inj (hgL.sub
            ⟨⟨u, hu.1, rfl⟩,
              by rw [hdeg_eq u (H.mem_vertexSet_of_mem_edgeSet hf₀ hu.1)]; exact hu.2⟩
            ⟨⟨v, hv.1, rfl⟩,
              by rw [hdeg_eq v (H.mem_vertexSet_of_mem_edgeSet hf₀ hv.1)]; exact hv.2⟩)⟩
        exact isReduced_iff.mp hred f₀ hf₀_leaf hf₀3
    have hV_eq : V(H) = e := by
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (H.subset_vertexSet_of_mem_edgeSet heE)
      obtain ⟨a₀, ha₀⟩ := (Set.ncard_pos (hb.finite_of_mem heE)).mp (by omega)
      induction (hc.2 (H.mem_vertexSet_of_mem_edgeSet heE ha₀) hx).2.2 with
      | refl => exact ha₀
      | tail _ hadj _ => obtain ⟨f, hf, _, hzf⟩ := hadj; exact (hE_eq f hf) ▸ hzf
    have hE_eq' : E(H) = {e} := Set.eq_singleton_iff_unique_mem.mpr ⟨heE, hE_eq⟩
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp he2
    exact (isIsolatedTwoEdge_def H).mpr ⟨a, b, hab, hV_eq, hE_eq'⟩
  · obtain ⟨a, b, hab, hVH, hEH⟩ := (isIsolatedTwoEdge_def H).mp hiso
    have hV : V(H).Finite := hVH ▸ (Set.finite_singleton b).insert a
    have hP : IsPairing H {V(H)} := (isPairing_def H {V(H)}).mpr
      ⟨fun _ hπ ↦ by rw [Set.mem_singleton_iff.mp hπ]; exact ⟨Subset.rfl, by
          rw [hVH, Set.ncard_pair hab]⟩,
        Set.pairwiseDisjoint_singleton _ _, fun f hf ↦
          ⟨V(H), Set.mem_singleton _, hVH ▸ (Set.mem_singleton_iff.mp (hEH ▸ hf)) ▸ Subset.rfl⟩⟩
    exact outcome_eq_avoider_iff.mp (prop_pairing hV hP)

/-- Outcome form of Proposition `\ref{prop:3unif_A_even}`: on an even connected reduced linear
hypergraph of rank `3` containing a `2`-edge, `outcome H = .avoider` iff `H` is an isolated
`2`-edge. -/
theorem prop_3unif_A_even_outcome {H : Hypergraph V} (he : IsEven H) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hb : H.IsBounded 3)
    (h2 : ∃ e ∈ E(H), e.ncard = 2) :
    outcome H = .avoider ↔ IsIsolatedTwoEdge H :=
  outcome_eq_avoider_iff.trans (prop_3unif_A_even he hc hred hlin hb h2)

private lemma exists_odd_ncard_of_pairwiseDisjoint_sUnion {F : Set (Set V)}
    (hF : F.Finite) (hdisj : F.PairwiseDisjoint id) (hfin : ∀ C ∈ F, C.Finite)
    (hodd : Odd (⋃₀ F).ncard) : ∃ C ∈ F, Odd C.ncard := by
  revert hdisj hfin hodd
  refine Set.Finite.induction_on (motive := fun F _ ↦ F.PairwiseDisjoint id →
      (∀ C ∈ F, C.Finite) → Odd (⋃₀ F).ncard → ∃ C ∈ F, Odd C.ncard)
    F hF (fun _ _ hodd ↦ by
      rw [Set.sUnion_empty, Set.ncard_empty] at hodd; exact absurd hodd (by decide))
    (fun {C S} hCS hS ih hdisj hfin hodd ↦ ?_)
  have hCF : Disjoint C (⋃₀ S) := Set.disjoint_sUnion_right.mpr fun D hDS ↦
    hdisj (Set.mem_insert C _) (Set.mem_insert_of_mem C hDS) (fun h ↦ hCS (h ▸ hDS))
  have hC_fin := hfin C (Set.mem_insert C _)
  have hS_fin : (⋃₀ S).Finite := hS.sUnion fun D hD ↦ hfin D (Set.mem_insert_of_mem C hD)
  rw [Set.sUnion_insert, Set.ncard_union_eq hCF hC_fin hS_fin] at hodd
  rcases Nat.even_or_odd C.ncard with hevC | hoddC
  · have hoddU : Odd (⋃₀ S).ncard := (Nat.even_or_odd _).resolve_left fun hevS ↦
      Nat.not_odd_iff_even.mpr (hevC.add hevS) hodd
    obtain ⟨D, hDS, hDodd⟩ := ih (hdisj.subset (Set.subset_insert C _))
      (fun D hD ↦ hfin D (Set.mem_insert_of_mem C hD)) hoddU
    exact ⟨D, Set.mem_insert_of_mem C hDS, hDodd⟩
  · exact ⟨C, Set.mem_insert C _, hoddC⟩

/-- Corollary `\ref{coro:3unif_A_even}`: on an even connected reduced linear `3`-uniform
hypergraph `H`, Avoider wins as last player if and only if `H` is a cycle or a prism. -/
theorem coro_3unif_A_even {H : Hypergraph V} (he : IsEven H) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3) :
    AvoiderWinsLast H ↔ IsHypergraphCycle H ∨ IsPrism H := by
  refine ⟨fun hA ↦ ?_, fun h ↦ h.elim
    (fun hC ↦ outcome_eq_avoider_iff.mp (outcome_isHypergraphCycle hC))
    fun hP ↦ outcome_eq_avoider_iff.mp (outcome_isPrism hP)⟩
  by_contra hnone; push Not at hnone
  obtain ⟨hnc, hnp⟩ := hnone
  have hni : ¬ IsIsolatedVertex H := fun hiso ↦ not_isEven_and_isOdd ⟨he, hiso.isOdd⟩
  obtain ⟨y, hy, hnot_tree⟩ := lem_cycleprism he.finite hc hred hlin hu hni hnc hnp
  let H' := deleteVertex H y
  have ho' : IsOdd H' := (isOdd_deleteVertex_iff he.finite hy).mpr he
  have hV' : V(H').Finite := ho'.finite
  have hodd_V : Odd (⋃₀ H'.components).ncard := by
    rw [H'.sUnion_components, ← Hypergraph.order_def]; exact ho'.odd
  obtain ⟨C, hC, hC_odd⟩ := exists_odd_ncard_of_pairwiseDisjoint_sUnion
    (H'.finite_components hV') H'.pairwiseDisjoint_components
    (fun D hD ↦ hV'.subset (H'.subset_vertexSet_of_mem_components hD)) hodd_V
  let K := H'.induce C
  have hVK : V(K).Finite := by
    rw [induce_vertexSet_of_mem_components hC]
    exact hV'.subset (H'.subset_vertexSet_of_mem_components hC)
  have hoK : IsOdd K := (isOdd_def K).mpr ⟨hVK, by
    rw [Hypergraph.order_def, induce_vertexSet_of_mem_components hC]; exact hC_odd⟩
  have hK_not_A : ¬ AvoiderWinsLast K := fun hAK ↦ hnot_tree C hC
    ((coro_3unif_A_odd hoK (isConnected_induce_of_mem_components hC)
      (isLinear_induce (deleteVertex_isLinear hlin y) C)
      (isUniform_induce (deleteVertex_isUniform hu y) C)).mp hAK)
  have hK_es : EnforcerWinsSecondLast K :=
    (avoiderWinsLast_iff_not_enforcerWinsSecondLast hVK).not_left.mp hK_not_A
  have hH'_es : EnforcerWinsSecondLast H' :=
    prop_monotonicity_enforcerWinsSecondLast (H'.isSubhypergraph_induce C) hV' hK_es
  have hH'_false : EnforcerWins false H' :=
    (enforcerWinsSecondLast_def H').mp hH'_es |>.elim
      (fun ⟨he', _⟩ ↦ (not_isEven_and_isOdd ⟨he', ho'⟩).elim) And.right
  have hH_es : EnforcerWinsSecondLast H :=
    (enforcerWinsSecondLast_def H).mpr (Or.inl ⟨he, .enfStep y hy hH'_false⟩)
  exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast he.finite).mp hA hH_es

/-- Outcome form of Corollary `\ref{coro:3unif_A_even}`: on an even connected reduced linear
`3`-uniform hypergraph `H`, `outcome H = .avoider` iff `H` is a cycle or a prism. -/
theorem coro_3unif_A_even_outcome {H : Hypergraph V} (he : IsEven H) (hc : H.IsConnected)
    (hred : IsReduced H) (hlin : H.IsLinear) (hu : H.IsUniform 3) :
    outcome H = .avoider ↔ IsHypergraphCycle H ∨ IsPrism H :=
  outcome_eq_avoider_iff.trans (coro_3unif_A_even he hc hred hlin hu)

end EvenCaseRankThree

section ComponentCharacterization

variable {V : Type*}

private lemma induce_sUnion_insert_eq_hypergraphUnion {H : Hypergraph V} (h0 : ∅ ∉ E(H))
    {C : Set V} (hC : C ∈ H.components) {F : Set (Set V)} (hF : F ⊆ H.components) :
    H.induce (C ∪ ⋃₀ F) = hypergraphUnion (H.induce C) (H.induce (⋃₀ F)) := by
  ext v
  · simp [Set.inter_union_distrib_left]
  · simp only [Hypergraph.mem_induce_edgeSet_iff, hypergraphUnion_edgeSet, Set.mem_union]
    refine ⟨fun ⟨he, hsub⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨he, hc⟩ ↦ ⟨he, hc.trans Set.subset_union_left⟩)
        fun ⟨he, hf⟩ ↦ ⟨he, hf.trans Set.subset_union_right⟩⟩
    obtain ⟨x, hxe⟩ := Set.nonempty_iff_ne_empty.mpr fun h ↦ h0 (h ▸ he)
    rcases hsub hxe with hxC | hxF
    · refine Or.inl ⟨he, ?_⟩
      rw [← H.componentOf_eq_of_mem_components hC hxC]
      exact H.subset_componentOf_of_mem_edgeSet he hxe
    · obtain ⟨D, hDF, hxD⟩ := Set.mem_sUnion.mp hxF
      refine Or.inr ⟨he, (H.subset_componentOf_of_mem_edgeSet he hxe).trans ?_⟩
      rw [H.componentOf_eq_of_mem_components (hF hDF) hxD]
      exact Set.subset_sUnion_of_mem hDF

private lemma induce_sUnion_outcome_eq_avoider {H : Hypergraph V} (hV : V(H).Finite)
    (h0 : ∅ ∉ E(H)) {F : Set (Set V)} (hF : F.Finite) (hFsub : F ⊆ H.components) :
    outcome (H.induce (⋃₀ F)) = .avoider ↔ ∀ C ∈ F, outcome (H.induce C) = .avoider := by
  revert hFsub
  refine Set.Finite.induction_on (motive := fun F _ ↦ F ⊆ H.components →
    (outcome (H.induce (⋃₀ F)) = .avoider ↔ ∀ C ∈ F, outcome (H.induce C) = .avoider))
    F hF (fun _ ↦ ?_) (fun {C S} hCS _ ih hsub ↦ ?_)
  · have hbot : H.induce (⋃₀ (∅ : Set (Set V))) = Hypergraph.trivialOn ∅ := by
      ext x
      · simp
      · simp only [Set.sUnion_empty, Hypergraph.mem_induce_edgeSet_iff, Set.subset_empty_iff,
          Hypergraph.trivialOn_edgeSet, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun he hemp ↦ h0 (hemp ▸ he)
    rw [hbot, outcome_trivialOn Set.finite_empty]; simp
  · have hC : C ∈ H.components := hsub (Set.mem_insert C _)
    have hSsub : S ⊆ H.components := fun D hD ↦ hsub (Set.mem_insert_of_mem C hD)
    have hdisj_V : Disjoint V(H.induce C) V(H.induce (⋃₀ S)) := by
      rw [Hypergraph.induce_vertexSet, Hypergraph.induce_vertexSet]
      exact (Set.disjoint_sUnion_right.mpr fun D hDS ↦
        H.pairwiseDisjoint_components hC (hSsub hDS) (fun h ↦ hCS (h ▸ hDS))).mono
        Set.inter_subset_right Set.inter_subset_right
    rw [Set.sUnion_insert, induce_sUnion_insert_eq_hypergraphUnion h0 hC hSsub,
      theo_union (hV.inter_of_left _) (hV.inter_of_left _) hdisj_V]
    have hunion : ∀ o₁ o₂ : Outcome, unionOutcome o₁ o₂ = .avoider ↔
        o₁ = .avoider ∧ o₂ = .avoider := by rintro (_ | _ | _) (_ | _ | _) <;> simp
    rw [hunion, ih hSsub, Set.forall_mem_insert]

/-- Component decomposition for outcome `.avoider`: on a finite hypergraph `H`,
`outcome H = .avoider` iff `∅ ∉ E(H)` and every connected component `H.induce C` has outcome
`.avoider`. -/
theorem outcome_eq_avoider_iff_components {H : Hypergraph V} (hV : V(H).Finite) :
    outcome H = .avoider ↔ ∅ ∉ E(H) ∧ ∀ C ∈ H.components, outcome (H.induce C) = .avoider := by
  by_cases h0 : ∅ ∈ E(H)
  · refine ⟨fun h ↦ ?_, fun ⟨hn0, _⟩ ↦ (hn0 h0).elim⟩
    rw [outcome_eq_enforcer_of_empty_mem' hV h0] at h; exact Outcome.noConfusion h
  · have hS := induce_sUnion_outcome_eq_avoider hV h0 (H.finite_components hV) Subset.rfl
    have hVeq : H.induce (⋃₀ H.components) = H := by
      ext v
      · simp [H.sUnion_components]
      · simp only [Hypergraph.mem_induce_edgeSet_iff, H.sUnion_components, and_iff_left_iff_imp]
        exact H.subset_vertexSet_of_mem_edgeSet
    rw [hVeq] at hS
    simpa [h0] using hS

private lemma not_four_shapes_of_empty_mem {K : Hypergraph V} (h0 : ∅ ∈ E(K)) :
    ¬ (IsHypergraphCycle K ∨ IsPrism K ∨ IsIsolatedTwoEdge K ∨ IsIsolatedVertex K) := by
  rintro (hC | hP | h2 | h1)
  · exact (hC.isUniform_three.hasNonemptyEdges (by decide) ∅ h0).ne_empty rfl
  · exact (hP.isUniform_three.hasNonemptyEdges (by decide) ∅ h0).ne_empty rfl
  · obtain ⟨a, b, _, _, hE⟩ := (isIsolatedTwoEdge_def K).mp h2
    exact Set.insert_nonempty a {b} |>.ne_empty (Set.mem_singleton_iff.mp (hE ▸ h0)).symm
  · obtain ⟨_, _, hE⟩ := (isIsolatedVertex_def K).mp h1
    exact Set.notMem_empty ∅ (hE ▸ h0)

private lemma rank3_connected_reduced_avoider_iff {K : Hypergraph V} (hVK : V(K).Finite)
    (hcK : K.IsConnected) (hredK : IsReduced K) (hlinK : K.IsLinear) (hbK : K.IsBounded 3)
    (h0K : ∅ ∉ E(K)) :
    AvoiderWinsLast K ↔
      IsHypergraphCycle K ∨ IsPrism K ∨ IsIsolatedTwoEdge K ∨ IsIsolatedVertex K := by
  refine ⟨fun hAK ↦ ?_, ?_⟩
  · have h1K : ∀ z : V, {z} ∉ E(K) := fun z hz ↦ prop_one_edge_not_avoiderWinsLast hz hAK
    have hcard23 : ∀ f ∈ E(K), f.ncard = 2 ∨ f.ncard = 3 := fun f hf ↦ by
      have hfin := hbK.finite_of_mem hf
      have hle := hbK.ncard_le hf
      have hne0 : f.ncard ≠ 0 := fun hc0 ↦ h0K (((Set.ncard_eq_zero hfin).mp hc0) ▸ hf)
      have hne1 : f.ncard ≠ 1 := fun hc1 ↦ by
        obtain ⟨z, rfl⟩ := Set.ncard_eq_one.mp hc1; exact h1K z hf
      omega
    rcases isEven_or_isOdd hVK with heK | hoK
    · by_cases h2 : ∃ e ∈ E(K), e.ncard = 2
      · exact Or.inr (Or.inr (Or.inl ((prop_3unif_A_even heK hcK hredK hlinK hbK h2).mp hAK)))
      · push Not at h2
        have huK : K.IsUniform 3 := fun f hf ↦ ⟨hbK.finite_of_mem hf,
          (hcard23 f hf).resolve_left (h2 f hf)⟩
        rcases (coro_3unif_A_even heK hcK hredK hlinK huK).mp hAK with hC | hP
        · exact Or.inl hC
        · exact Or.inr (Or.inl hP)
    · by_cases h2 : ∃ e ∈ E(K), e.ncard = 2
      · exact (prop_3unif_A_odd_not_avoiderWinsLast hoK hcK hlinK hbK h2 hAK).elim
      · push Not at h2
        have huK : K.IsUniform 3 := fun f hf ↦ ⟨hbK.finite_of_mem hf,
          (hcard23 f hf).resolve_left (h2 f hf)⟩
        exact Or.inr (Or.inr (Or.inr
          ((coro_3unif_A_odd_reduced hoK hcK hredK hlinK huK).mp hAK)))
  · rintro (hC | hP | h2 | h1)
    · exact outcome_eq_avoider_iff.mp (outcome_isHypergraphCycle hC)
    · exact outcome_eq_avoider_iff.mp (outcome_isPrism hP)
    · obtain ⟨a, b, hab, _, hEK⟩ := (isIsolatedTwoEdge_def K).mp h2
      have he2 : ({a, b} : Set V).ncard = 2 := Set.ncard_pair hab
      exact (prop_3unif_A_even h2.isEven hcK hredK hlinK hbK
        ⟨{a, b}, hEK ▸ Set.mem_singleton _, he2⟩).mpr h2
    · obtain ⟨v, rfl⟩ := h1.eq_trivialOn
      exact outcome_eq_avoider_iff.mp (outcome_trivialOn (Set.finite_singleton v))

/-- Theorem `\ref{theo:3unif_A}`: a finite reduced linear hypergraph `H` of rank `3` has
`AvoiderWinsLast H` iff `∅ ∉ E(H)` and every connected component `H.induce C` is a hypergraph
cycle, a prism, an isolated `2`-edge, or an isolated vertex. -/
theorem theo_3unif_A {H : Hypergraph V} (hV : V(H).Finite) (hred : IsReduced H)
    (hlin : H.IsLinear) (hb : H.IsBounded 3) :
    AvoiderWinsLast H ↔
      ∅ ∉ E(H) ∧ ∀ C ∈ H.components,
        IsHypergraphCycle (H.induce C) ∨ IsPrism (H.induce C) ∨
          IsIsolatedTwoEdge (H.induce C) ∨ IsIsolatedVertex (H.induce C) := by
  rw [← outcome_eq_avoider_iff, outcome_eq_avoider_iff_components hV]
  refine and_congr_right fun h0 ↦ forall₂_congr fun C hC ↦ ?_
  have hVK : V(H.induce C).Finite := by
    rw [induce_vertexSet_of_mem_components hC]
    exact hV.subset (H.subset_vertexSet_of_mem_components hC)
  have h0K : ∅ ∉ E(H.induce C) := fun hemp ↦ h0 (Hypergraph.mem_induce_edgeSet_iff.mp hemp).1
  rw [outcome_eq_avoider_iff]
  exact rank3_connected_reduced_avoider_iff hVK (isConnected_induce_of_mem_components hC)
    (isReduced_induce_of_mem_components hred hC) (isLinear_induce hlin C) (hb.induce C) h0K

/-- Outcome form of Theorem `\ref{theo:3unif_A}`. -/
theorem theo_3unif_A_outcome {H : Hypergraph V} (hV : V(H).Finite) (hred : IsReduced H)
    (hlin : H.IsLinear) (hb : H.IsBounded 3) :
    outcome H = .avoider ↔
      ∅ ∉ E(H) ∧ ∀ C ∈ H.components,
        IsHypergraphCycle (H.induce C) ∨ IsPrism (H.induce C) ∨
          IsIsolatedTwoEdge (H.induce C) ∨ IsIsolatedVertex (H.induce C) :=
  outcome_eq_avoider_iff.trans (theo_3unif_A hV hred hlin hb)

/-- Theorem `\ref{theo:3unif_A}` when `∅ ∉ E(H)`. -/
theorem theo_3unif_A_of_not_empty_mem {H : Hypergraph V} (hV : V(H).Finite) (hred : IsReduced H)
    (hlin : H.IsLinear) (hb : H.IsBounded 3) (h0 : ∅ ∉ E(H)) :
    AvoiderWinsLast H ↔ ∀ C ∈ H.components,
      IsHypergraphCycle (H.induce C) ∨ IsPrism (H.induce C) ∨
        IsIsolatedTwoEdge (H.induce C) ∨ IsIsolatedVertex (H.induce C) :=
  (theo_3unif_A hV hred hlin hb).trans ⟨And.right, fun h ↦ ⟨h0, h⟩⟩

/-- Theorem `\ref{theo:3unif_A}` when `V(H).Nonempty`: nonempty vertex set ensures any `0`-edge
belongs to every induced component, eliminating the separate `∅ ∉ E(H)` conjunct. -/
theorem theo_3unif_A_of_nonempty {H : Hypergraph V} (hV : V(H).Finite) (hne : V(H).Nonempty)
    (hred : IsReduced H) (hlin : H.IsLinear) (hb : H.IsBounded 3) :
    AvoiderWinsLast H ↔ ∀ C ∈ H.components,
      IsHypergraphCycle (H.induce C) ∨ IsPrism (H.induce C) ∨
        IsIsolatedTwoEdge (H.induce C) ∨ IsIsolatedVertex (H.induce C) := by
  refine (theo_3unif_A hV hred hlin hb).trans ⟨And.right, fun h ↦ ⟨fun h0 ↦ ?_, h⟩⟩
  obtain ⟨v, hv⟩ := hne
  have hC := H.componentOf_mem_components hv
  exact not_four_shapes_of_empty_mem
    (Hypergraph.mem_induce_edgeSet_iff.mpr ⟨h0, Set.empty_subset _⟩) (h _ hC)

end ComponentCharacterization

section ConclusionResults

variable {V : Type*}

private lemma degree_ge_three_not_reduced_or_shapes {K : Hypergraph V}
    (hc : K.IsConnected) (hdeg : ∀ v ∈ V(K), 3 ≤ K.degree v) :
    IsReduced K ∧
      ¬ (IsHypergraphCycle K ∨ IsPrism K ∨ IsIsolatedTwoEdge K ∨ IsIsolatedVertex K) := by
  refine ⟨?_, ?_⟩
  · rw [isReduced_iff]; intro e hleaf he3
    have heV := K.subset_vertexSet_of_mem_edgeSet hleaf.mem
    have hsub_eq : {v ∈ e | 1 < K.degree v} = e := by
      ext v; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hve; have := hdeg v (heV hve); omega
    have hsub : e.Subsingleton := hsub_eq ▸ hleaf.sub
    rcases hsub.eq_empty_or_singleton with h0 | ⟨_, hx⟩
    · simp [h0] at he3
    · simp [hx] at he3
  · rintro (hC | hP | h2 | h1)
    · obtain ⟨P, a, b, c, _, _, _, hcP, hVK, hEK⟩ := (isHypergraphCycle_def K).mp hC
      have hinc : K.incEdges c = {{a, b, c}} := by
        ext f; simp only [Hypergraph.mem_incEdges_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hfK, hcf⟩ ↦ ?_, fun h ↦ ⟨h ▸ hEK ▸ Set.mem_insert _ _, h ▸ by simp⟩⟩
        exact (hEK ▸ hfK).elim id fun hfP ↦ (hcP (P.mem_vertexSet_of_mem_edgeSet hfP hcf)).elim
      have := hdeg c (hVK ▸ Set.mem_insert c V(P))
      rw [Hypergraph.degree_def, hinc, Set.ncard_singleton] at this; omega
    · obtain ⟨v, hv⟩ := hc.1; have := hP.degree_eq_two v hv; have := hdeg v hv; omega
    · obtain ⟨a, b, _, hVK, hEK⟩ := (isIsolatedTwoEdge_def K).mp h2
      have hinc : K.incEdges a = {{a, b}} := by
        ext f; simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_singleton_iff]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ Set.mem_insert a _⟩⟩
      have := hdeg a (hVK ▸ Set.mem_insert a _)
      rw [Hypergraph.degree_def, hinc, Set.ncard_singleton] at this; omega
    · obtain ⟨v, hVK, hEK⟩ := (isIsolatedVertex_def K).mp h1
      have hinc : K.incEdges v = ∅ := by simp [Hypergraph.incEdges_def, hEK]
      have := hdeg v (hVK ▸ Set.mem_singleton v)
      rw [Hypergraph.degree_def, hinc, Set.ncard_empty] at this; omega

/-- Minimum-degree `d = 4` case with a cut vertex (`main.tex`, Conclusion): if `H` is a finite
linear hypergraph of rank `3` with `4 ≤ H.minDegree` and a cut vertex `x`, then Enforcer wins as
last player on `H`. -/
theorem theo_minDegree_four_cutVertex {H : Hypergraph V} (hV : V(H).Finite) (hlin : H.IsLinear)
    (hb : H.IsBounded 3) (hmin : 4 ≤ H.minDegree) {x : V} (hx : IsCutVertex H x) :
    EnforcerWinsLast H := by
  by_cases h0 : ∅ ∈ E(H)
  · exact outcome_eq_enforcer_iff.mp (outcome_eq_enforcer_of_empty_mem' hV h0)
  obtain ⟨_, hxV, hdisc⟩ := (isCutVertex_def H x).mp hx
  let H' := deleteVertex H x
  have hV' : V(H').Finite := finite_vertexSet_deleteVertex hV x
  have hdx : 4 ≤ H.degree x := hmin.trans (H.minDegree_le_degree hxV)
  have hne' : V(H').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, deleteVertex_vertexSet, Set.sdiff_eq_empty] at hemp
    have hsub : H.incEdges x ⊆ {{x}} := fun e he ↦ by
      obtain ⟨heE, hxe⟩ := Hypergraph.mem_incEdges_iff.mp he
      exact Set.mem_singleton_iff.mpr (Set.eq_singleton_iff_unique_mem.mpr
        ⟨hxe, fun w hw ↦ hemp (H.mem_vertexSet_of_mem_edgeSet heE hw)⟩)
    have hle := (Set.ncard_le_ncard hsub (Set.finite_singleton {x})).trans_eq
      (Set.ncard_singleton {x})
    rw [← Hypergraph.degree_def] at hle; omega
  have hc_ne1 : H'.componentCount ≠ 1 := by
    rwa [Ne, ← Hypergraph.isConnected_iff_componentCount_eq_one]
  have hcomp_gt1 : 1 < H'.components.ncard := by
    obtain ⟨w₀, hw₀⟩ := hne'
    have hc_pos := (Set.ncard_pos (H'.finite_components hV')).mpr
      ⟨H'.componentOf w₀, H'.componentOf_mem_components hw₀⟩
    rw [Hypergraph.componentCount_def] at hc_ne1; omega
  obtain ⟨C₁, hC₁, C₂, hC₂, hne_C⟩ :=
    (Set.one_lt_ncard (hs := H'.finite_components hV')).mp hcomp_gt1
  have hVK_fin : ∀ {C}, C ∈ H'.components → V(H'.induce C).Finite := fun {C} hC ↦
    (induce_vertexSet_of_mem_components hC).symm ▸
      hV'.subset (H'.subset_vertexSet_of_mem_components hC)
  have hcomp_ne_avo : ∀ C ∈ H'.components, outcome (H'.induce C) ≠ .avoider := fun C hC ↦ by
    let K := H'.induce C
    have hdeg3 : ∀ v ∈ V(K), 3 ≤ K.degree v := fun v hv ↦ by
      have hvC : v ∈ C := induce_vertexSet_of_mem_components hC ▸ hv
      have hvH : v ∈ V(H) :=
        (deleteVertex_vertexSet H x ▸ H'.subset_vertexSet_of_mem_components hC hvC).1
      have h4 : 4 ≤ H.degree v := hmin.trans (H.minDegree_le_degree hvH)
      have hbnd : H.degree v ≤ (H'.induce C).degree v + 1 :=
        (degree_induce_component_deleteVertex hV hlin x hC hvC).1.2
      have hdegK : K.degree v = (H'.induce C).degree v := rfl
      omega
    obtain ⟨hredK, hnot_shapes⟩ :=
      degree_ge_three_not_reduced_or_shapes (isConnected_induce_of_mem_components hC) hdeg3
    have h0K : ∅ ∉ E(K) := fun hemp ↦
      h0 ((deleteVertex_isSubhypergraph H x).2 ((H'.isSubhypergraph_induce C).2 hemp))
    rw [Ne, outcome_eq_avoider_iff]
    exact fun hAK ↦ hnot_shapes ((rank3_connected_reduced_avoider_iff (hVK_fin hC)
      (isConnected_induce_of_mem_components hC) hredK
      (isLinear_induce (deleteVertex_isLinear hlin x) C)
      ((deleteVertex_isBounded hb x).induce C) h0K).mp hAK)
  let K₁ := H'.induce C₁
  let K₂ := H'.induce C₂
  have hdisj : Disjoint V(K₁) V(K₂) := by
    rw [induce_vertexSet_of_mem_components hC₁, induce_vertexSet_of_mem_components hC₂]
    exact H'.pairwiseDisjoint_components hC₁ hC₂ hne_C
  have ho₁ : outcome K₁ ≠ .avoider := hcomp_ne_avo C₁ hC₁
  have ho₂ : outcome K₂ ≠ .avoider := hcomp_ne_avo C₂ hC₂
  have hoU : outcome (hypergraphUnion K₁ K₂) = .enforcer := by
    rw [theo_union (hVK_fin hC₁) (hVK_fin hC₂) hdisj]
    cases h₁ : outcome K₁ <;> cases h₂ : outcome K₂ <;> simp_all
  have hU_sub : (hypergraphUnion K₁ K₂).IsSubhypergraph H := by
    have h1 : K₁.IsSubhypergraph H := (H'.isSubhypergraph_induce C₁).trans
      (deleteVertex_isSubhypergraph H x)
    have h2 : K₂.IsSubhypergraph H := (H'.isSubhypergraph_induce C₂).trans
      (deleteVertex_isSubhypergraph H x)
    refine ⟨?_, ?_⟩
    · rw [hypergraphUnion_vertexSet]; exact Set.union_subset h1.1 h2.1
    · rw [hypergraphUnion_edgeSet]; exact Set.union_subset h1.2 h2.2
  exact prop_monotonicity_enforcerWinsLast hU_sub hV (outcome_eq_enforcer_iff.mp hoU)

private abbrev tripleSet {α : Type*} (t : α × α × α) : Set α := {t.1, t.2.1, t.2.2}

private def ceTriples : List (Fin 13 × Fin 13 × Fin 13) :=
  [(3, 4, 5), (1, 2, 5), (0, 2, 4), (0, 1, 3),
   (9, 10, 11), (7, 8, 11), (6, 8, 10), (6, 7, 9),
   (0, 6, 12), (1, 7, 12), (2, 8, 12), (3, 9, 12), (4, 10, 12), (5, 11, 12)]

private def tMem (v : Fin 13) (t : Fin 13 × Fin 13 × Fin 13) : Bool :=
  v == t.1 || v == t.2.1 || v == t.2.2

private lemma tMem_eq_true_iff (v : Fin 13) (t : Fin 13 × Fin 13 × Fin 13) :
    tMem v t = true ↔ v ∈ tripleSet t := by
  simp only [tMem, tripleSet, Bool.or_eq_true, beq_iff_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- Counterexample hypergraph from Figure `\ref{fig:counterexampledegree3}` (`main.tex` lines
893–955): two vertex-disjoint prisms on `0..5` and `6..11` connected by six `3`-edges
`{i, i + 6, 12}` through the cut vertex `12`. -/
def counterexampleMinDegreeThree : Hypergraph (Fin 13) where
  vertexSet := Set.univ
  edgeSet :=
    {({3, 4, 5} : Set (Fin 13)), {1, 2, 5}, {0, 2, 4}, {0, 1, 3},
     {9, 10, 11}, {7, 8, 11}, {6, 8, 10}, {6, 7, 9},
     {0, 6, 12}, {1, 7, 12}, {2, 8, 12}, {3, 9, 12}, {4, 10, 12}, {5, 11, 12}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `counterexampleMinDegreeThree`. -/
lemma counterexampleMinDegreeThree_def :
    counterexampleMinDegreeThree =
      { vertexSet := Set.univ
        edgeSet :=
          {({3, 4, 5} : Set (Fin 13)), {1, 2, 5}, {0, 2, 4}, {0, 1, 3},
           {9, 10, 11}, {7, 8, 11}, {6, 8, 10}, {6, 7, 9},
           {0, 6, 12}, {1, 7, 12}, {2, 8, 12}, {3, 9, 12}, {4, 10, 12}, {5, 11, 12}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

/-- Vertex set of `counterexampleMinDegreeThree`. -/
@[simp] theorem counterexampleMinDegreeThree_vertexSet :
    V(counterexampleMinDegreeThree) = Set.univ := by rfl

/-- Edge set of `counterexampleMinDegreeThree`. -/
@[simp] theorem counterexampleMinDegreeThree_edgeSet :
    E(counterexampleMinDegreeThree) =
      {({3, 4, 5} : Set (Fin 13)), {1, 2, 5}, {0, 2, 4}, {0, 1, 3},
       {9, 10, 11}, {7, 8, 11}, {6, 8, 10}, {6, 7, 9},
       {0, 6, 12}, {1, 7, 12}, {2, 8, 12}, {3, 9, 12}, {4, 10, 12}, {5, 11, 12}} := by rfl

private lemma mem_ce_edgeSet_iff {e : Set (Fin 13)} :
    e ∈ E(counterexampleMinDegreeThree) ↔ ∃ t ∈ ceTriples, tripleSet t = e := by
  simp only [counterexampleMinDegreeThree_edgeSet, ceTriples, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff,
    tripleSet, eq_comm]

/-- `counterexampleMinDegreeThree` is `3`-uniform. -/
theorem counterexampleMinDegreeThree_isUniform_three :
    counterexampleMinDegreeThree.IsUniform 3 := by
  have hdist_b : (ceTriples.all fun t ↦
      t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 != t.2.2) = true := by decide
  rw [Hypergraph.isUniform_def]
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_ce_edgeSet_iff.mp he
  have hd := List.all_eq_true.mp hdist_b t ht
  simp only [Bool.and_eq_true, bne_iff_ne] at hd
  obtain ⟨⟨h12, h13⟩, h23⟩ := hd
  refine ⟨(Set.finite_singleton t.2.2).insert t.2.1 |>.insert t.1, ?_⟩
  rw [tripleSet, Set.ncard_insert_of_notMem (by simp [h12, h13])
    ((Set.finite_singleton t.2.2).insert t.2.1), Set.ncard_pair h23]

/-- `counterexampleMinDegreeThree` is linear. -/
theorem counterexampleMinDegreeThree_isLinear : counterexampleMinDegreeThree.IsLinear := by
  have hinter_b : (ceTriples.all fun t₁ ↦ ceTriples.all fun t₂ ↦
      (t₁ == t₂) || Nat.ble ([t₁.1, t₁.2.1, t₁.2.2].countP (fun z ↦ tMem z t₂)) 1) = true := by
    decide
  rw [Hypergraph.isLinear_def]
  rintro e₁ he₁ e₂ he₂ hne x hx y hy
  obtain ⟨t₁, ht₁, rfl⟩ := mem_ce_edgeSet_iff.mp he₁
  obtain ⟨t₂, ht₂, rfl⟩ := mem_ce_edgeSet_iff.mp he₂
  have htne : t₁ ≠ t₂ := fun h ↦ hne (congrArg tripleSet h)
  by_contra hxy
  let L := [t₁.1, t₁.2.1, t₁.2.2].filter (fun z ↦ tMem z t₂)
  have hmemL : ∀ z : Fin 13, z ∈ tripleSet t₁ → z ∈ tripleSet t₂ → z ∈ L := fun z hz1 hz2 ↦
    List.mem_filter.mpr ⟨by simpa [tripleSet] using hz1, (tMem_eq_true_iff z t₂).mpr hz2⟩
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ L.toFinset := fun z hz ↦ List.mem_toFinset.mpr
    ((Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hmemL x hx.1 hx.2) fun h ↦
      Finset.mem_singleton.mp h ▸ hmemL y hy.1 hy.2)
  have hle1 := List.all_eq_true.mp (List.all_eq_true.mp hinter_b t₁ ht₁) t₂ ht₂
  simp only [Bool.or_eq_true, beq_iff_eq, htne, false_or, Nat.ble_eq,
    List.countP_eq_length_filter] at hle1
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le L)
  rw [Finset.card_pair hxy] at this; change L.length ≤ 1 at hle1; omega

/-- `counterexampleMinDegreeThree` is connected. -/
theorem counterexampleMinDegreeThree_isConnected : counterexampleMinDegreeThree.IsConnected := by
  have hex_b : ((List.finRange 13).all fun v ↦
      ceTriples.any fun t ↦ tMem 12 t && tMem v t) = true := by decide
  refine (Hypergraph.isConnected_def _).mpr ⟨⟨12, Set.mem_univ 12⟩, fun u _ v _ ↦ ?_⟩
  have h12 : ∀ z : Fin 13, counterexampleMinDegreeThree.VertReachable 12 z := fun z ↦ by
    obtain ⟨t, ht, htv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hex_b z (List.mem_finRange z))
    rw [Bool.and_eq_true, tMem_eq_true_iff, tMem_eq_true_iff] at htv
    exact Hypergraph.VertReachable.of_mem_edgeSet
      (mem_ce_edgeSet_iff.mpr ⟨t, ht, rfl⟩) htv.1 htv.2
  exact (h12 u).symm.trans (h12 v)

private lemma ce_degree_eq (v : Fin 13) :
    counterexampleMinDegreeThree.degree v =
      (ceTriples.filter (fun t ↦ tMem v t)).length := by
  have hnd : ceTriples.Nodup := by decide
  have hinj_b : (ceTriples.all fun t₁ ↦ ceTriples.all fun t₂ ↦
      (t₁ == t₂) || !(tMem t₁.1 t₂ && tMem t₁.2.1 t₂ && tMem t₁.2.2 t₂)) = true := by decide
  classical
  let L := ceTriples.filter (fun t ↦ tMem v t)
  have hinc : counterexampleMinDegreeThree.incEdges v = tripleSet '' {t | t ∈ L} := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_ce_edgeSet_iff, Set.mem_image, Set.mem_ofPred_eq,
      L, List.mem_filter, tMem_eq_true_iff]
    exact ⟨fun ⟨⟨t, ht, h⟩, hv⟩ ↦ ⟨t, ⟨ht, h ▸ hv⟩, h⟩,
      fun ⟨t, ⟨ht, hv⟩, h⟩ ↦ ⟨⟨t, ht, h⟩, h ▸ hv⟩⟩
  have hinj : Set.InjOn tripleSet {t | t ∈ L} := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    by_contra hne
    have h := List.all_eq_true.mp (List.all_eq_true.mp hinj_b t₁ (List.mem_filter.mp ht₁).1)
      t₂ (List.mem_filter.mp ht₂).1
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.not_eq_true'] at h
    have hm1 : tMem t₁.1 t₂ = true := (tMem_eq_true_iff _ _).mpr (heq ▸ Set.mem_insert _ _)
    have hm2 : tMem t₁.2.1 t₂ = true :=
      (tMem_eq_true_iff _ _).mpr (heq ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hm3 : tMem t₁.2.2 t₂ = true := (tMem_eq_true_iff _ _).mpr
      (heq ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simp [hm1, hm2, hm3] at h
  have hset : {t | t ∈ L} = (L.toFinset : Set (Fin 13 × Fin 13 × Fin 13)) := by ext; simp
  rw [Hypergraph.degree_def, hinc, hinj.ncard_image, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hnd.filter _)]

/-- `counterexampleMinDegreeThree` has minimum degree `3`. -/
theorem counterexampleMinDegreeThree_minDegree : counterexampleMinDegreeThree.minDegree = 3 := by
  have hge : ∀ v : Fin 13, 3 ≤ (ceTriples.filter (fun t ↦ tMem v t)).length := by decide
  have h0 : (ceTriples.filter (fun t ↦ tMem 0 t)).length = 3 := by decide
  refine le_antisymm ?_ ?_
  · rw [← h0, ← ce_degree_eq 0]
    exact counterexampleMinDegreeThree.minDegree_le_degree (Set.mem_univ 0)
  · rw [Hypergraph.minDegree_def]
    refine le_csInf ⟨counterexampleMinDegreeThree.degree 0, 0, Set.mem_univ 0, rfl⟩ ?_
    rintro _ ⟨v, _, rfl⟩; rw [ce_degree_eq v]; exact hge v

/-- Vertex `12` (`x`) is a cut vertex of `counterexampleMinDegreeThree`. -/
theorem counterexampleMinDegreeThree_isCutVertex :
    IsCutVertex counterexampleMinDegreeThree 12 := by
  have hsplit_b : (ceTriples.all fun t ↦ tMem 12 t ||
      ((Nat.ble (t.1.1 + 1) 6 && Nat.ble (t.2.1.1 + 1) 6 && Nat.ble (t.2.2.1 + 1) 6) ||
        (Nat.ble 6 t.1.1 && Nat.ble 6 t.2.1.1 && Nat.ble 6 t.2.2.1))) = true := by decide
  refine (isCutVertex_def _ _).mpr
    ⟨counterexampleMinDegreeThree_isConnected, Set.mem_univ 12, fun hc ↦ ?_⟩
  have h0V : (0 : Fin 13) ∈ V(deleteVertex counterexampleMinDegreeThree 12) :=
    deleteVertex_vertexSet _ _ ▸ ⟨Set.mem_univ (0 : Fin 13), by decide⟩
  have h6V : (6 : Fin 13) ∈ V(deleteVertex counterexampleMinDegreeThree 12) :=
    deleteVertex_vertexSet _ _ ▸ ⟨Set.mem_univ (6 : Fin 13), by decide⟩
  obtain ⟨_, _, hrel⟩ := hc.2 h0V h6V
  have key : ∀ {a b : Fin 13},
      Relation.ReflTransGen (deleteVertex counterexampleMinDegreeThree 12).Adj a b →
        a.1 < 6 → b.1 < 6 := by
    intro a b hr ha
    induction hr with
    | refl => exact ha
    | tail _ hadj ih =>
      obtain ⟨e, he, hxe, hye⟩ := hadj
      obtain ⟨heE, h12e⟩ := mem_deleteVertex_edgeSet_iff.mp he
      obtain ⟨t, ht, rfl⟩ := mem_ce_edgeSet_iff.mp heE
      have hsp := List.all_eq_true.mp hsplit_b t ht
      have hnt : tMem 12 t = false :=
        Bool.eq_false_iff.mpr fun h ↦ h12e ((tMem_eq_true_iff 12 t).mp h)
      rw [hnt, Bool.false_or, Bool.or_eq_true] at hsp
      simp only [tripleSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hxe hye
      rcases hsp with hlt | hge
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hlt
        rcases hye with rfl | rfl | rfl <;> omega
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hge
        have hxa := ih; rcases hxe with rfl | rfl | rfl <;> omega
  exact absurd (key hrel (by decide)) (by decide)

private def prismSix : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {({3, 4, 5} : Set (Fin 6)), {1, 2, 5}, {0, 2, 4}, {0, 1, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma isPrism_prismSix : IsPrism prismSix := by
  let e₁ : Set (Fin 6) := {0, 1, 3}
  let e₂ : Set (Fin 6) := {0, 2, 4}
  let f₁ : Set (Fin 6) := {1, 2, 5}
  let P₀ := walkHypergraph [e₁, e₂]
  have hf₁e₁ : f₁ ≠ e₁ := fun h ↦ by simpa [f₁, e₁] using Set.ext_iff.mp h 5
  have hf₁e₂ : f₁ ≠ e₂ := fun h ↦ by simpa [f₁, e₂] using Set.ext_iff.mp h 5
  have he₁e₂ : e₁ ≠ e₂ := fun h ↦ by simpa [e₁, e₂] using Set.ext_iff.mp h 1
  have hwalk : FormsLinearSimpleWalk P₀ [e₁, e₂] := by
    refine formsLinearSimpleWalk_mk (by simp) (by simp [he₁e₂]) (fun e he ↦ ?_)
      (walkHypergraph_vertexSet _) (walkHypergraph_edgeSet _) (fun i hi ↦ ?_)
      (fun i j hi hj hij ↦ by simp at hj; omega)
    · rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨Set.toFinite _, ⟨0, by simp [e₁]⟩⟩
      · rw [List.mem_singleton.mp he']; exact ⟨Set.toFinite _, ⟨0, by simp [e₂]⟩⟩
    · obtain rfl : i = 0 := by simp at hi; omega
      have hint : e₁ ∩ e₂ = {0} := by ext v; fin_cases v <;> simp [e₁, e₂]
      simp [hint]
  have hrep : RepresentsABChain P₀ 1 2 [e₁, e₂] := by
    refine (representsABChain_def P₀ 1 2 [e₁, e₂]).mpr
      ⟨by simp, by decide, hwalk, fun e he ↦ ?_, by simp [e₁], fun i hi h1 ↦ ?_,
        by simp [e₂], fun i hi h2 ↦ ?_⟩
    · rcases List.mem_cons.mp he with rfl | he'
      · rw [show e₁ = ({0, 1, 3} : Set (Fin 6)) from rfl,
          Set.ncard_insert_of_notMem (by decide) ((Set.finite_singleton (3 : Fin 6)).insert 1),
          Set.ncard_pair (by decide)]
      · rw [List.mem_singleton.mp he', show e₂ = ({0, 2, 4} : Set (Fin 6)) from rfl,
          Set.ncard_insert_of_notMem (by decide) ((Set.finite_singleton (4 : Fin 6)).insert 2),
          Set.ncard_pair (by decide)]
    · rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp_all [e₂]
    · rcases (by simp at hi; omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp_all [e₁]
  let C : Hypergraph (Fin 6) :=
    { vertexSet := Set.univ
      edgeSet := {f₁, e₁, e₂}
      subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _ }
  have hcP : (5 : Fin 6) ∉ V(P₀) := by
    rw [walkHypergraph_vertexSet, Set.mem_sUnion]
    rintro ⟨e, he, h5⟩
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [e₁, e₂] at h5
  have hC_cyc : IsHypergraphCycle C := (isHypergraphCycle_def C).mpr
    ⟨P₀, 1, 2, 5, [e₁, e₂], by simp, hrep, hcP,
      by ext v; fin_cases v <;> simp [C, P₀, walkHypergraph_vertexSet, e₁, e₂],
      by ext g; simp [C, P₀, walkHypergraph_edgeSet, f₁]⟩
  have hC_size : C.size = 3 := by
    change ({f₁, e₁, e₂} : Set (Set (Fin 6))).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [hf₁e₁, hf₁e₂])
      ((Set.finite_singleton e₂).insert e₁), Set.ncard_pair he₁e₂]
  have hinc_mem : ∀ v : Fin 6, ∀ g, g ∈ C.incEdges v ↔
      (g = f₁ ∧ v ∈ f₁) ∨ (g = e₁ ∧ v ∈ e₁) ∨ (g = e₂ ∧ v ∈ e₂) := fun v g ↦ by
    simp only [Hypergraph.mem_incEdges_iff, C, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hv⟩ ↦ by rcases h with rfl | rfl | rfl <;> tauto,
      fun h ↦ by rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> tauto⟩
  have hdeg_val : ∀ v : Fin 6, C.degree v = if v.1 < 3 then 2 else 1 := fun v ↦ by
    have hd2 : ∀ (x : Fin 6) {a b : Set (Fin 6)}, a ≠ b →
        (∀ g, g ∈ C.incEdges x ↔ g ∈ ({a, b} : Set (Set (Fin 6)))) → C.degree x = 2 :=
      fun x _ _ hab h ↦ by rw [Hypergraph.degree_def, Set.ext h, Set.ncard_pair hab]
    have hd1 : ∀ (x : Fin 6) (e : Set (Fin 6)),
        (∀ g, g ∈ C.incEdges x ↔ g = e) → C.degree x = 1 :=
      fun x e h ↦ by
        rw [Hypergraph.degree_def, show C.incEdges x = {e} from Set.ext h, Set.ncard_singleton]
    fin_cases v
    · exact hd2 0 he₁e₂ (fun g ↦ by rw [hinc_mem]; simp [f₁, e₁, e₂])
    · exact hd2 1 hf₁e₁ (fun g ↦ by rw [hinc_mem]; simp [f₁, e₁, e₂])
    · exact hd2 2 hf₁e₂ (fun g ↦ by rw [hinc_mem]; simp [f₁, e₁, e₂])
    · exact hd1 3 e₁ (fun g ↦ by rw [hinc_mem]; simp [f₁, e₁, e₂])
    · exact hd1 4 e₂ (fun g ↦ by rw [hinc_mem]; simp [f₁, e₁, e₂])
    · exact hd1 5 f₁ (fun g ↦ by rw [hinc_mem]; simp [f₁, e₁, e₂])
  have hdeg1_set : {v ∈ V(C) | C.degree v = 1} = {3, 4, 5} := by
    ext v; fin_cases v <;> simp [hdeg_val, C]
  refine (isPrism_def prismSix).mpr ⟨C, hC_cyc, hC_size, rfl, ?_⟩
  rw [hdeg1_set]; ext g; simp [prismSix, C, f₁, e₁, e₂]; tauto

private lemma mem_sdiff_of_mem_deleteVertex {W : Type*} {H : Hypergraph W} {y v : W}
    (hv : v ∈ V(deleteVertex H y)) : v ∈ V(H) ∧ v ≠ y := by
  simpa [deleteVertex_vertexSet] using hv

private def ceEquiv :
    V(deleteVertex counterexampleMinDegreeThree 12) ≃ V(hypergraphSum prismSix prismSix) where
  toFun v :=
    ⟨if h : v.1.1 < 6 then Sum.inl ⟨v.1.1, h⟩
      else Sum.inr ⟨v.1.1 - 6, by
        have hv := (mem_sdiff_of_mem_deleteVertex v.2).2
        have : v.1.1 ≠ 12 := fun h' ↦ hv (Fin.ext h')
        have := v.1.isLt; omega⟩,
      by rw [hypergraphSum_vertexSet]; split_ifs <;> simp [prismSix]⟩
  invFun w :=
    ⟨match w.1 with | Sum.inl a => ⟨a.1, by omega⟩ | Sum.inr b => ⟨b.1 + 6, by omega⟩, by
      rw [deleteVertex_vertexSet, counterexampleMinDegreeThree_vertexSet, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine ⟨Set.mem_univ _, ?_⟩
      rcases w.1 with a | b <;> intro h <;> have hval := congrArg Fin.val h <;> dsimp at hval <;>
        omega⟩
  left_inv v := by
    apply Subtype.ext; apply Fin.ext
    have hv := (mem_sdiff_of_mem_deleteVertex v.2).2
    have : v.1.1 ≠ 12 := fun h' ↦ hv (Fin.ext h')
    have := v.1.isLt; dsimp only; split_ifs
    · simp
    · simp; omega
  right_inv w := by apply Subtype.ext; rcases w with ⟨a | b, _⟩ <;> simp

private lemma mapSet_triple_aux {A B : Type*} {G : Hypergraph A} {H : Hypergraph B}
    (f : V(G) ≃ V(H)) {a b c : A} (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hc : c ∈ V(G)) :
    Hypergraph.mapSet f {a, b, c} = {(f ⟨a, ha⟩ : B), (f ⟨b, hb⟩ : B), (f ⟨c, hc⟩ : B)} := by
  ext w; rw [Hypergraph.mem_mapSet_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.exists]
  constructor
  · rintro ⟨x, hx, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, ha, Or.inl rfl, rfl⟩
    · exact ⟨b, hb, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, hc, Or.inr (Or.inr rfl), rfl⟩

private def ce_delete_iso_sum :
    (deleteVertex counterexampleMinDegreeThree 12).Iso (hypergraphSum prismSix prismSix) := by
  refine Hypergraph.Iso.ofBijectiveEdges ceEquiv (fun e he ↦ ?_) (fun f hf ↦ ?_)
  · obtain ⟨heE, h12⟩ := mem_deleteVertex_edgeSet_iff.mp he
    have hv_del : ∀ a : Fin 13, a ≠ 12 → a ∈ V(deleteVertex counterexampleMinDegreeThree 12) :=
      fun a ha ↦ deleteVertex_vertexSet _ _ ▸ ⟨Set.mem_univ a, ha⟩
    have left_img : ∀ {a b c : Fin 13} (ha6 : a.1 < 6) (hb6 : b.1 < 6) (hc6 : c.1 < 6),
        Hypergraph.mapSet ceEquiv {a, b, c} =
          Sum.inl '' ({⟨a.1, ha6⟩, ⟨b.1, hb6⟩, ⟨c.1, hc6⟩} : Set (Fin 6)) := by
      intro a b c ha6 hb6 hc6
      rw [mapSet_triple_aux ceEquiv (hv_del a (fun h ↦ by subst h; simp at ha6))
        (hv_del b (fun h ↦ by subst h; simp at hb6))
        (hv_del c (fun h ↦ by subst h; simp at hc6))]
      simp [ceEquiv, ha6, hb6, hc6, Set.image_insert_eq, Set.image_singleton]
    have right_img : ∀ {a b c : Fin 13} (ha6 : ¬ a.1 < 6) (hb6 : ¬ b.1 < 6) (hc6 : ¬ c.1 < 6)
        (ha12 : a.1 < 12) (hb12 : b.1 < 12) (hc12 : c.1 < 12),
        Hypergraph.mapSet ceEquiv {a, b, c} = Sum.inr ''
          ({⟨a.1 - 6, by omega⟩, ⟨b.1 - 6, by omega⟩, ⟨c.1 - 6, by omega⟩} : Set (Fin 6)) := by
      intro a b c ha6 hb6 hc6 ha12 hb12 hc12
      rw [mapSet_triple_aux ceEquiv (hv_del a (fun h ↦ by subst h; simp at ha12))
        (hv_del b (fun h ↦ by subst h; simp at hb12))
        (hv_del c (fun h ↦ by subst h; simp at hc12))]
      simp only [ceEquiv, ha6, hb6, hc6, ↓reduceDIte, Equiv.coe_fn_mk]
      ext w; simp [Set.image_insert_eq, Set.image_singleton]
    rw [counterexampleMinDegreeThree_edgeSet] at heE; rw [hypergraphSum_edgeSet]
    rcases heE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · rw [left_img (by decide) (by decide) (by decide)]; exact Or.inl ⟨_, Or.inl rfl, rfl⟩
    · rw [left_img (by decide) (by decide) (by decide)]
      exact Or.inl ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · rw [left_img (by decide) (by decide) (by decide)]
      exact Or.inl ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · rw [left_img (by decide) (by decide) (by decide)]
      exact Or.inl ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rw [right_img (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact Or.inr ⟨_, Or.inl rfl, rfl⟩
    · rw [right_img (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact Or.inr ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · rw [right_img (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · rw [right_img (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact Or.inr ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    all_goals exact False.elim (h12 (by simp))
  · have hv_sum : ∀ w : Fin 6 ⊕ Fin 6, w ∈ V(hypergraphSum prismSix prismSix) :=
      fun w ↦ by rcases w with a | b <;> simp [prismSix]
    have sym_inl : ∀ {a b c : Fin 6} {x y z : Fin 13}, x.1 = a.1 → y.1 = b.1 → z.1 = c.1 →
        Hypergraph.mapSet ceEquiv.symm ((Sum.inl : Fin 6 → Fin 6 ⊕ Fin 6) '' {a, b, c}) =
          {x, y, z} := fun {a b c x y z} hx hy hz ↦ by
      have himg : (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 6) '' {a, b, c} =
          {Sum.inl a, Sum.inl b, Sum.inl c} := by
        ext w; simp [Set.image_insert_eq, Set.image_singleton]
      rw [himg, mapSet_triple_aux ceEquiv.symm (hv_sum _) (hv_sum _) (hv_sum _)]
      simp [ceEquiv, (Fin.ext hx.symm : (⟨a.1, by omega⟩ : Fin 13) = x),
        (Fin.ext hy.symm : (⟨b.1, by omega⟩ : Fin 13) = y),
        (Fin.ext hz.symm : (⟨c.1, by omega⟩ : Fin 13) = z)]
    have sym_inr : ∀ {a b c : Fin 6} {x y z : Fin 13},
        x.1 = a.1 + 6 → y.1 = b.1 + 6 → z.1 = c.1 + 6 →
        Hypergraph.mapSet ceEquiv.symm ((Sum.inr : Fin 6 → Fin 6 ⊕ Fin 6) '' {a, b, c}) =
          {x, y, z} := fun {a b c x y z} hx hy hz ↦ by
      have himg : (Sum.inr : Fin 6 → Fin 6 ⊕ Fin 6) '' {a, b, c} =
          {Sum.inr a, Sum.inr b, Sum.inr c} := by
        ext w; simp [Set.image_insert_eq, Set.image_singleton]
      rw [himg, mapSet_triple_aux ceEquiv.symm (hv_sum _) (hv_sum _) (hv_sum _)]
      simp [ceEquiv, (Fin.ext hx.symm : (⟨a.1 + 6, by omega⟩ : Fin 13) = x),
        (Fin.ext hy.symm : (⟨b.1 + 6, by omega⟩ : Fin 13) = y),
        (Fin.ext hz.symm : (⟨c.1 + 6, by omega⟩ : Fin 13) = z)]
    have mem_del : ∀ {e : Set (Fin 13)}, e ∈ E(counterexampleMinDegreeThree) →
        (12 : Fin 13) ∉ e → e ∈ E(deleteVertex counterexampleMinDegreeThree 12) :=
      fun h1 h2 ↦ mem_deleteVertex_edgeSet_iff.mpr ⟨h1, h2⟩
    rw [hypergraphSum_edgeSet] at hf
    rcases hf with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
      simp only [prismSix, Set.mem_insert_iff, Set.mem_singleton_iff] at he <;>
      rcases he with rfl | rfl | rfl | rfl
    · rw [sym_inl (x := 3) (y := 4) (z := 5) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inl (x := 1) (y := 2) (z := 5) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inl (x := 0) (y := 2) (z := 4) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inl (x := 0) (y := 1) (z := 3) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inr (x := 9) (y := 10) (z := 11) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inr (x := 7) (y := 8) (z := 11) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inr (x := 6) (y := 8) (z := 10) rfl rfl rfl]; exact mem_del (by simp) (by decide)
    · rw [sym_inr (x := 6) (y := 7) (z := 9) rfl rfl rfl]; exact mem_del (by simp) (by decide)

/-- Avoider wins as second-to-last player on `counterexampleMinDegreeThree`. -/
theorem counterexampleMinDegreeThree_avoiderWinsSecondLast :
    AvoiderWinsSecondLast counterexampleMinDegreeThree := by
  have hP_out : outcome prismSix = .avoider := outcome_isPrism isPrism_prismSix
  have hsum_out : outcome (hypergraphSum prismSix prismSix) = .avoider := by
    rw [theo_union_sum (Set.toFinite _) (Set.toFinite _), hP_out, unionOutcome_avoider_left]
  have hdel_out : outcome (deleteVertex counterexampleMinDegreeThree 12) = .avoider :=
    (iso_outcome_eq ce_delete_iso_sum).trans hsum_out
  exact prop_lastmove_avoider ⟨12, Set.mem_univ 12, outcome_eq_avoider_iff.mp hdel_out⟩

/-- Enforcer does not win as last player on `counterexampleMinDegreeThree`. -/
theorem counterexampleMinDegreeThree_not_enforcerWinsLast :
    ¬ EnforcerWinsLast counterexampleMinDegreeThree := by
  rw [enforcerWinsLast_iff_not_avoiderWinsSecondLast (Set.toFinite _), not_not]
  exact counterexampleMinDegreeThree_avoiderWinsSecondLast

/-- The game outcome on `counterexampleMinDegreeThree` is not `.enforcer`. -/
theorem counterexampleMinDegreeThree_outcome_ne_enforcer :
    outcome counterexampleMinDegreeThree ≠ .enforcer := by
  rw [Ne, outcome_eq_enforcer_iff]; exact counterexampleMinDegreeThree_not_enforcerWinsLast

section MinDegreeConjecture

universe u

/-- Open conjecture from the Conclusion of `arXiv:2503.21672v1` (`main.tex`, lines 958–960):
there exists a constant `d` such that Enforcer wins as last player on every finite linear
hypergraph `H` of rank `3` with `d ≤ H.minDegree`. -/
def RankThreeMinDegreeConjecture : Prop :=
  ∃ d : ℕ, ∀ {V : Type u} (H : Hypergraph V),
    V(H).Finite → H.IsLinear → H.IsBounded 3 → d ≤ H.minDegree → EnforcerWinsLast H

/-- Definitional unfolding of `RankThreeMinDegreeConjecture`. -/
lemma rankThreeMinDegreeConjecture_def :
    RankThreeMinDegreeConjecture.{u} ↔
      ∃ d : ℕ, ∀ {V : Type u} (H : Hypergraph V),
        V(H).Finite → H.IsLinear → H.IsBounded 3 → d ≤ H.minDegree → EnforcerWinsLast H := by
  exact Iff.rfl

/-- `RankThreeMinDegreeConjecture` is equivalent to restricting to nonempty finite hypergraphs,
since `Hypergraph.minDegree ⊥ = 0` and `⊥` is won by Avoider so any valid `d` satisfies
`1 ≤ d`. -/
theorem rankThreeMinDegreeConjecture_iff_nonempty :
    RankThreeMinDegreeConjecture.{u} ↔
      ∃ d : ℕ, ∀ {V : Type u} (H : Hypergraph V),
        V(H).Finite → V(H).Nonempty → H.IsLinear → H.IsBounded 3 → d ≤ H.minDegree →
          EnforcerWinsLast H := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨d, fun H hV _ hlin hb hmin ↦ hd H hV hlin hb hmin⟩,
    fun ⟨d, hd⟩ ↦ ⟨max d 1, fun H hV hlin hb hmin ↦ ?_⟩⟩
  have hne : V(H).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : H.minDegree = 0 := by simp [Hypergraph.minDegree_def, hemp]
    have h1 : 1 ≤ H.minDegree := le_trans (le_max_right d 1) hmin
    omega
  exact hd H hV hne hlin hb ((le_max_left d 1).trans hmin)

/-- The threshold `d = 3` does not suffice in `RankThreeMinDegreeConjecture`, as witnessed by
`counterexampleMinDegreeThree`. -/
theorem not_rankThreeMinDegree_three :
    ¬ ∀ {V : Type u} (H : Hypergraph V),
      V(H).Finite → H.IsLinear → H.IsBounded 3 → 3 ≤ H.minDegree → EnforcerWinsLast H := by
  intro hall
  let H := counterexampleMinDegreeThree.image (ULift.up : Fin 13 → ULift.{u} (Fin 13))
  have hinj : Function.Injective (ULift.up : Fin 13 → ULift.{u} (Fin 13)) := ULift.up_injective
  have hiso : counterexampleMinDegreeThree.Iso H :=
    iso_of_image_injOn (Function.Injective.injOn hinj)
  have hV : V(H).Finite := (iso_finite_vertexSet_iff hiso).mp (Set.toFinite _)
  have hlin : H.IsLinear := hiso.isLinear_iff.mp counterexampleMinDegreeThree_isLinear
  have hb : H.IsBounded 3 :=
    (hiso.isUniform_iff.mp counterexampleMinDegreeThree_isUniform_three).isBounded
  have hmin : 3 ≤ H.minDegree := by
    rw [Hypergraph.minDegree_def]
    refine le_csInf ⟨H.degree (ULift.up 0), ⟨ULift.up 0, ⟨0, Set.mem_univ _, rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    rw [degree_image_of_injOn (Function.Injective.injOn hinj) hv,
      ← counterexampleMinDegreeThree_minDegree]
    exact counterexampleMinDegreeThree.minDegree_le_degree hv
  exact counterexampleMinDegreeThree_not_enforcerWinsLast
    ((iso_enforcerWinsLast_iff hiso).mpr (hall H hV hlin hb hmin))

end MinDegreeConjecture

end ConclusionResults

end Papers.arxiv_2503_21672
