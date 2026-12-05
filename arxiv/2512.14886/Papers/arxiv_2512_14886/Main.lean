module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden
public import Papers.arxiv_2512_14886.Tadpoles

import Papers.arxiv_2512_14886.ForbiddenProps
import Papers.arxiv_2512_14886.MainAssembly
import Papers.arxiv_2512_14886.NonSeparable
import Papers.arxiv_2512_14886.Separators
import Papers.arxiv_2512_14886.TadpoleBridge

/-!
# Forbidden Subgraph Characterization of Chordal Signed Bigraphs

Formalizes Section 5 of Huang and Ye (`arXiv:2512.14886`, lines 2456–2677):
- `isChordalSignedBigraph_iff_isCalFFree`: a finite signed bigraph is chordal if
  and only if it is `ℱ`-free;
- `not_isChordalSignedBigraph_iff_exists_induce_no_simplicial` and
  `isChordalSignedBigraph_iff_forall_induce_exists_simplicial`;
- `separable_chordal_witness` and `separable_nonChordal_witness`: non-degenerate separable
  intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

universe u

section MainTheorems

private lemma three_le_ncard_of_no_simplicial {V : Type*} [Finite V] {G : SignedSimpleGraph V}
    {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y) (hsep : MinimallySeparates G S H₁ H₂)
    (hS_bic : G.IsPositiveBiclique X Y S) (hnosim : ∀ e : Sym2 V, ¬ G.IsSignedSimplicialEdge e) :
    3 ≤ H₂.ncard := by
  by_contra hlt
  obtain ⟨e, he⟩ := hsep.nontrivial_right
  induction e using Sym2.ind with | _ a b =>
    have hab_ne : a.1 ≠ b.1 := he.ne
    have hH₂_sub : H₂ ⊆ {a.1, b.1} := by
      by_contra hnsub; obtain ⟨c, hcH₂, hc_ne⟩ := Set.not_subset.mp hnsub
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc_ne
      have hc3 : ({a.1, b.1, c} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab_ne, Ne.symm hc_ne.1]),
          Set.ncard_insert_of_notMem (by simp [Ne.symm hc_ne.2]), Set.ncard_singleton]
      have hsub3 : ({a.1, b.1, c} : Set V) ⊆ H₂ := by
        rintro z (rfl | rfl | rfl); exacts [a.2, b.2, hcH₂]
      have := Set.ncard_le_ncard hsub3 (Set.toFinite H₂); omega
    have hmem_S : ∀ {u v : V}, u ∈ H₂ → v ∈ H₂ → {u, v} = ({a.1, b.1} : Set V) →
        ∀ z ∈ G.neighborSet u \ {v}, z ∈ S := by
      intro u v hu _ huv z ⟨huz, hzv⟩
      by_contra hzS
      have hzH₂ : z ∉ H₂ := fun hz2 ↦ by
        have hzu : z ∈ ({u, v} : Set V) := huv ▸ hH₂_sub hz2
        rcases hzu with rfl | rfl
        · exact huz.ne rfl
        · exact hzv rfl
      exact hsep.closed_right hu ⟨hzS, hzH₂⟩ huz
    refine hnosim s(a.1, b.1) (isSignedSimplicialEdge_mk.mpr ⟨he, fun x hx y hy ↦ ?_⟩)
    have hxS : x ∈ S := hmem_S b.2 a.2 (Set.pair_comm _ _) x hx
    have hyS : y ∈ S := hmem_S a.2 b.2 rfl y hy
    rcases hXY.mem_of_adj he with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
    · exact hS_bic ⟨hxS, hXY.mem_of_mem_adj' hbY hx.1.symm⟩ ⟨hyS, hXY.mem_of_mem_adj haX hy.1⟩
    · exact (hS_bic ⟨hyS, hXY.mem_of_mem_adj' haY hy.1.symm⟩
        ⟨hxS, hXY.mem_of_mem_adj hbX hx.1⟩).symm

private lemma exists_tadpole_in_side {V : Type u} [Finite V] {G : SignedSimpleGraph V}
    (hF : IsCalFFree G) {X Y S H₁ H₂ : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (huniv : X ∪ Y = Set.univ) (hsep : MinimallySeparates G S H₁ H₂)
    (hG_ind : ∀ A : Set V, A.ncard < (Set.univ : Set V).ncard →
      (G.induce A).IsChordalSignedBigraph)
    (hH₁_card : 3 ≤ H₁.ncard) (hnosim : ∀ e : Sym2 V, ¬ G.IsSignedSimplicialEdge e) :
    ∃ (s : TadpoleShape) (φ : TadpoleVert s → V),
      G.MatchesTemplate (tadpoleTemplate s) φ ∧
      (∀ u, u ≠ tadpoleEnd s → φ u ∈ H₂) ∧ φ (tadpoleEnd s) ∈ S := by
  have hAt : ∃ s : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s)
      (Subtype.val ⁻¹' S) {tadpoleEnd s} := by
    by_cases hsep2 : (G.induce (H₂ ∪ S)).IsSeparableBigraph
    · exact exists_tadpole_at_separator hXY huniv hsep hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
        hG_ind hH₁_card hsep2 fun a _ b _ ↦ hnosim s(a, b)
    · obtain ⟨u₀⟩ := hsep.connected_left.nonempty
      have hlt : (H₂ ∪ S).ncard < (Set.univ : Set V).ncard :=
        Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h ↦
          (h (Set.mem_univ u₀.1)).elim (Set.disjoint_left.mp hsep.disjoint u₀.2)
            (hsep.notMem_S_of_mem_H1 u₀.2)⟩ (Set.toFinite _)
      exact exists_tadpole_at_separator_of_nonSeparable hXY huniv hsep hF.2.2.2.2.1
        hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1 (hG_ind (H₂ ∪ S) hlt) hsep2
        fun a _ b _ ↦ hnosim s(a, b)
  obtain ⟨s, φ₀, hT₀, hS₀⟩ := hAt
  refine ⟨s, Subtype.val ∘ φ₀, ⟨Subtype.val_injective.comp hT₀.1, hT₀.2.1, hT₀.2.2.1, hT₀.2.2.2⟩,
    fun u hu ↦ (φ₀ u).2.resolve_right fun hmem ↦ hu ((hS₀ u).mp hmem), (hS₀ (tadpoleEnd s)).mpr rfl⟩

/-- **Theorem `\label{main}`** (`arXiv:2512.14886`, lines 2467–2470): a finite signed bigraph is
chordal if and only if it is `ℱ`-free. -/
theorem isChordalSignedBigraph_iff_isCalFFree {V : Type u} [Finite V] {G : SignedSimpleGraph V}
    (hG : G.IsSignedBigraph) : G.IsChordalSignedBigraph ↔ IsCalFFree G := by
  refine ⟨IsChordalSignedBigraph.isCalFFree, fun hF ↦ ?_⟩
  suffices hmain : ∀ (n : ℕ) {W : Type u} [Finite W] (H : SignedSimpleGraph W),
      (Set.univ : Set W).ncard = n → H.IsSignedBigraph → IsCalFFree H →
      H.IsChordalSignedBigraph from
    hmain (Set.univ : Set V).ncard G rfl hG hF
  intro n; induction n using Nat.strong_induction_on with
  | ind n ihV =>
    intro W _ H hn hH hHF
    suffices hE : ∀ (m : ℕ) (K : SignedSimpleGraph W), K.edgeSet.ncard = m → K.IsSignedBigraph →
        IsCalFFree K → K.IsChordalSignedBigraph from
      hE H.edgeSet.ncard H rfl hH hHF
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihE =>
      intro K hm hK hKF
      by_cases hex : ∃ e, K.IsSignedSimplicialEdge e
      · obtain ⟨e, he⟩ := hex
        have hdel_lt : (K.deleteEdges {e}).edgeSet.ncard < m := by
          rw [← hm, SignedSimpleGraph.deleteEdges_edgeSet]
          exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub he.mem_edgeSet).2 rfl⟩
            (Set.toFinite _)
        have hdel_bip : (K.deleteEdges {e}).IsSignedBigraph := by
          obtain ⟨c⟩ := hK
          exact ⟨SimpleGraph.Coloring.mk c fun hadj ↦ c.valid hadj.1⟩
        exact IsChordalSignedBigraph.of_deleteEdges_singleton he
          (ihE _ hdel_lt _ rfl hdel_bip (hKF.deleteEdges_singleton_of_isSignedSimplicialEdge he))
      · push Not at hex
        by_cases hsepK : K.IsSeparableBigraph
        · obtain ⟨X, Y, hXY, huniv⟩ := hK.exists_bipartition
          obtain ⟨S, H₁, H₂, hsep⟩ := exists_minimallySeparates_of_isSeparableBigraph hsepK
          have hS_bic := (minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep
            hKF.2.2.2.2.2.2.1 hKF.2.2.2.2.2.2.2.1).1
          have hH₁_card := three_le_ncard_of_no_simplicial hXY hsep.symm hS_bic hex
          have hH₂_card := three_le_ncard_of_no_simplicial hXY hsep hS_bic hex
          have hK_ind : ∀ A : Set W, A.ncard < (Set.univ : Set W).ncard →
              (K.induce A).IsChordalSignedBigraph := by
            intro A hAlt
            have hunivA : (Set.univ : Set A).ncard = A.ncard := by
              rw [← Set.ncard_image_of_injective Set.univ Subtype.val_injective,
                Subtype.coe_image_univ]
            have hAbip : (K.induce A).IsSignedBigraph := by
              obtain ⟨c⟩ := hK
              exact ⟨SimpleGraph.Coloring.mk (c ∘ Subtype.val) fun hadj ↦ c.valid hadj⟩
            exact ihV A.ncard (hn ▸ hAlt) (K.induce A) hunivA hAbip (hKF.induce A)
          obtain ⟨s₁, φ₁, hT₁, hφ₁_H₁, hx₁S⟩ :=
            exists_tadpole_in_side hKF hXY huniv hsep.symm hK_ind hH₂_card hex
          obtain ⟨s₂, φ₂, hT₂, hφ₂_H₂, hx₂S⟩ :=
            exists_tadpole_in_side hKF hXY huniv hsep hK_ind hH₁_card hex
          exact False.elim (contradiction_of_tadpoles_across_separator hKF hXY huniv hsep
            hT₁ hT₂ hφ₁_H₁ hφ₂_H₂ hx₁S hx₂S)
        · exact (isChordalSignedBigraph_iff_of_isNonSeparableBigraph
            ⟨hK, ⟨fun f ↦ hsepK ⟨hK, ⟨f⟩⟩⟩⟩).mpr
            ⟨hKF.1, hKF.2.1, hKF.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.1⟩

private lemma exists_induce_no_simplicial_of_containsTemplate {V W : Type*}
    {G : SignedSimpleGraph V}
    {T : Template W} (hc : G.ContainsTemplate T) (hnt : T.toSimpleGraph.edgeSet.Nonempty)
    (hno : ∀ a b : W, T.toSimpleGraph.Adj a b → ¬ IsPositiveBicliquePair T a b) :
    ∃ A : Set V, (G.induce A).IsNontrivial ∧
      ∀ e : Sym2 A, ¬ (G.induce A).IsSignedSimplicialEdge e := by
  obtain ⟨S, hST, ⟨emb⟩⟩ := hc
  refine ⟨Set.range emb, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hnt
    induction e using Sym2.ind with | _ a b =>
      exact ⟨s(⟨emb a, a, rfl⟩, ⟨emb b, b, rfl⟩),
        (emb.map_adj_iff.mpr (by rw [SignedSimpleGraph.adj_def, hST.1]; exact he))⟩
  · intro e he
    induction e using Sym2.ind with | _ u v =>
      obtain ⟨a, ha⟩ := u.2; obtain ⟨b, hb⟩ := v.2
      have hsimA := isSignedSimplicialEdge_mk.mp he
      have hsimS : S.IsSignedSimplicialAdj a b := by
        refine ⟨emb.map_adj_iff.mp (by rw [ha, hb]; exact hsimA.adj), fun x hx y hy ↦ ?_⟩
        have hx' : (⟨emb x, x, rfl⟩ : Set.range emb) ∈
            (G.induce (Set.range emb)).neighborSet v \ {u} :=
          ⟨by rw [SignedSimpleGraph.mem_neighborSet, SignedSimpleGraph.induce_adj, ← hb]
              exact emb.map_adj_iff.mpr hx.1,
           fun h ↦ hx.2 (emb.injective ((congrArg Subtype.val h).trans ha.symm))⟩
        have hy' : (⟨emb y, y, rfl⟩ : Set.range emb) ∈
            (G.induce (Set.range emb)).neighborSet u \ {v} :=
          ⟨by rw [SignedSimpleGraph.mem_neighborSet, SignedSimpleGraph.induce_adj, ← ha]
              exact emb.map_adj_iff.mpr hy.1,
           fun h ↦ hy.2 (emb.injective ((congrArg Subtype.val h).trans hb.symm))⟩
        exact emb.map_posAdj_iff.mp (hsimA.2 hx' hy')
      exact hno a b (hST.1 ▸ hsimS.adj)
        (isPositiveBicliquePair_of_realizes_isSignedSimplicialAdj hST hsimS)

/-- **Corollary `\label{maincor}`** (`arXiv:2512.14886`, lines 2665–2668): a finite signed bigraph
is not chordal if and only if it contains a nontrivial induced subgraph with no signed simplicial
edge. -/
theorem not_isChordalSignedBigraph_iff_exists_induce_no_simplicial {V : Type u} [Finite V]
    {G : SignedSimpleGraph V} (hG : G.IsSignedBigraph) :
    ¬ G.IsChordalSignedBigraph ↔
      ∃ A : Set V, (G.induce A).IsNontrivial ∧
        ∀ e : Sym2 A, ¬ (G.induce A).IsSignedSimplicialEdge e := by
  constructor
  · intro hnc
    have hnotF : ¬ IsCalFFree G := mt (isChordalSignedBigraph_iff_isCalFFree hG).mpr hnc
    simp only [isCalFFree_iff, not_and_or, not_not, not_forall] at hnotF
    rcases hnotF with h1 | h2 | h3 | h4 | h5 | h6 | ⟨k, hk, hC⟩ | hD | ⟨s₁, s₂, hS⟩ |
      ⟨s₁, s₂, xxAdj, hJ⟩
    · exact exists_induce_no_simplicial_of_containsTemplate h1
        ⟨s(0, 2), (F1_adj_iff 0 2).mpr (by rw [edgesF1_def]; decide)⟩
        fun a b h ↦ F1_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate h2
        ⟨s(0, 2), (F2_adj_iff 0 2).mpr (by rw [edgesF2_def]; decide)⟩
        fun a b h ↦ F2_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate h3
        ⟨s(0, 2), (F3_adj_iff 0 2).mpr (by rw [edgesF3_def]; decide)⟩
        fun a b h ↦ F3_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate h4
        ⟨s(0, 3), (F4_adj_iff 0 3).mpr (by rw [edgesF4_def]; decide)⟩
        fun a b h ↦ F4_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate h5
        ⟨s(0, 3), (F5_adj_iff 0 3).mpr (by rw [edgesF5_def]; decide)⟩
        fun a b h ↦ F5_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate h6
        ⟨s(0, 4), (F6_adj_iff 0 4).mpr (by rw [edgesF6_def]; decide)⟩
        fun a b h ↦ F6_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate hC
        ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by
          rw [C2k_toSimpleGraph, SimpleGraph.mem_edgeSet, cycleGraph_adj_iff_nat (by omega)]
          left; rfl⟩
        fun a b h ↦ C2k_not_isPositiveBicliquePair hk a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate hD
        ⟨s(0, 3), (D_adj_iff 0 3).mpr (by rw [edgesD_def]; decide)⟩
        fun a b h ↦ D_not_isPositiveBicliquePair a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate hS
        ⟨s(.inl (tadpoleW s₁), .inl (tadpoleY s₁)), .inl ⟨_, _, rfl, rfl, tadpole_adj_w_y s₁⟩⟩
        fun a b h ↦ sumTemplate_not_isPositiveBicliquePair s₁ s₂ a b h.ne
    · exact exists_induce_no_simplicial_of_containsTemplate hJ
        ⟨s(.inl (tadpoleW s₁), .inl (tadpoleY s₁)), tadpole_adj_w_y s₁⟩
        fun a b h ↦ joinTemplate_not_isPositiveBicliquePair s₁ s₂ xxAdj a b h.ne
  · rintro ⟨A, hnt, hnosim⟩ hchord
    obtain ⟨e, he⟩ := (hchord.induce A).exists_isSignedSimplicialEdge hnt
    exact hnosim e he

/-- Positive contrapositive form of Corollary `\label{maincor}`: a finite signed bigraph is chordal
if and only if every nontrivial induced subgraph has a signed simplicial edge. -/
theorem isChordalSignedBigraph_iff_forall_induce_exists_simplicial {V : Type u} [Finite V]
    {G : SignedSimpleGraph V} (hG : G.IsSignedBigraph) :
    G.IsChordalSignedBigraph ↔
      ∀ A : Set V, (G.induce A).IsNontrivial →
        ∃ e : Sym2 A, (G.induce A).IsSignedSimplicialEdge e := by
  rw [← not_iff_not, not_isChordalSignedBigraph_iff_exists_induce_no_simplicial hG]
  push Not
  rfl

end MainTheorems

section NonDegenerateWitnesses

/-- Non-degenerate separable chordal witness: the 8-vertex connected separable signed bigraph `s2Ex`
has both positive and negative edges, is chordal, and is `ℱ`-free. -/
theorem separable_chordal_witness :
    ∃ (G : SignedSimpleGraph (Fin 8)),
      G.toSimpleGraph.Connected ∧ G.IsSeparableBigraph ∧
      (∃ u v, G.PosAdj u v) ∧ (∃ u v, G.NegAdj u v) ∧
      G.IsChordalSignedBigraph ∧ IsCalFFree G := by
  have h := s2_counterexample
  refine ⟨s2Ex, h.1, h.2.2.1, ⟨0, 1, (s2Ex_posAdj_iff 0 1).mpr (by decide)⟩,
    ⟨2, 6, negAdj_iff.mpr ⟨(s2Ex_adj_iff 2 6).mpr (by decide),
      fun hp ↦ by rw [s2Ex_posAdj_iff] at hp; revert hp; decide⟩⟩,
    h.2.1, IsChordalSignedBigraph.isCalFFree h.2.1⟩

/-- Concrete 6-vertex separable non-chordal signed bigraph realizing template `D` (bipartite with
bipartition `({0, 1, 2}, {3, 4, 5})`, one negative edge `(1, 4)` and six positive edges). -/
@[expose] def witnessD : SignedSimpleGraph (Fin 6) where
  toSimpleGraph := graphOfList edgesD (by decide)
  posGraph := graphOfList [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)] (by decide)
  posGraph_le := by
    intro u v h
    change pairSym [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)] u v = true at h
    change pairSym edgesD u v = true
    rw [edgesD_def]; revert u v h; decide

/-- Non-degenerate separable non-chordal witness: `witnessD` is a connected separable signed
bigraph with both positive and negative edges that is neither `ℱ`-free nor chordal, and is itself
a nontrivial induced subgraph with no signed simplicial edge. -/
theorem separable_nonChordal_witness :
    ∃ (G : SignedSimpleGraph (Fin 6)),
      G.toSimpleGraph.Connected ∧ G.IsSeparableBigraph ∧
      (∃ u v, G.PosAdj u v) ∧ (∃ u v, G.NegAdj u v) ∧
      ¬ IsCalFFree G ∧ ¬ G.IsChordalSignedBigraph ∧
      ∃ A : Set (Fin 6), (G.induce A).IsNontrivial ∧
        ∀ e : Sym2 A, ¬ (G.induce A).IsSignedSimplicialEdge e := by
  have hadj : ∀ u v : Fin 6, witnessD.Adj u v ↔ pairSym edgesD u v = true := fun _ _ ↦ Iff.rfl
  have hpos : ∀ u v : Fin 6, witnessD.PosAdj u v ↔
      pairSym [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)] u v = true := fun _ _ ↦ Iff.rfl
  have hbip : witnessD.IsSignedBigraph := by
    refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 6 ↦ if v.val < 3 then 0 else 1) fun {u v} h ↦ ?_⟩
    change witnessD.Adj u v at h; rw [hadj, edgesD_def] at h
    revert u v h; decide
  have hconn : witnessD.toSimpleGraph.Connected := by
    have h0 : ∀ v : Fin 6, witnessD.toSimpleGraph.Reachable 0 v := fun v ↦ by
      have a03 : witnessD.Adj 0 3 := by rw [hadj, edgesD_def]; decide
      have a04 : witnessD.Adj 0 4 := by rw [hadj, edgesD_def]; decide
      have a13 : witnessD.Adj 1 3 := by rw [hadj, edgesD_def]; decide
      have a24 : witnessD.Adj 2 4 := by rw [hadj, edgesD_def]; decide
      have a25 : witnessD.Adj 2 5 := by rw [hadj, edgesD_def]; decide
      fin_cases v
      · exact .refl 0
      · exact a03.reachable.trans a13.symm.reachable
      · exact a04.reachable.trans a24.symm.reachable
      · exact a03.reachable
      · exact a04.reachable
      · exact (a04.reachable.trans a24.symm.reachable).trans a25.reachable
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  let f2k2 : Fin 2 ⊕ Fin 2 → Fin 6
    | .inl 0 => 0 | .inl 1 => 3 | .inr 0 => 2 | .inr 1 => 5
  have hsep : witnessD.IsSeparableBigraph := ⟨hbip, ⟨⟨⟨f2k2, by decide⟩, fun {x y} ↦ by
    change pairSym edgesD (f2k2 x) (f2k2 y) = true ↔ _
    rw [edgesD_def]; cases x with | inl a | inr a => cases y with | inl b | inr b =>
      fin_cases a <;> fin_cases b <;> decide⟩⟩⟩
  have hD : witnessD.ContainsTemplate D := by
    refine ⟨witnessD, ⟨?_, ?_, ?_⟩, ⟨SignedSimpleGraph.Embedding.refl⟩⟩
    · ext u v; exact (hadj u v).trans (D_adj_iff u v).symm
    · intro u v h; exact False.elim (D_reqPos_adj u v h)
    · intro u v h; rw [D_reqNeg_adj] at h
      exact negAdj_iff.mpr ⟨(hadj u v).mpr (by rw [edgesD_def]; revert u v h; decide),
        fun hp ↦ by rw [hpos] at hp; revert u v h hp; decide⟩
  have hnotF : ¬ IsCalFFree witnessD := fun hF ↦ hF.2.2.2.2.2.2.2.1 hD
  have hnc : ¬ witnessD.IsChordalSignedBigraph :=
    mt (isChordalSignedBigraph_iff_isCalFFree hbip).mp hnotF
  refine ⟨witnessD, hconn, hsep, ⟨0, 3, (hpos 0 3).mpr (by decide)⟩,
    ⟨1, 4, negAdj_iff.mpr ⟨(hadj 1 4).mpr (by rw [edgesD_def]; decide),
      fun hp ↦ by rw [hpos] at hp; revert hp; decide⟩⟩,
    hnotF, hnc, (not_isChordalSignedBigraph_iff_exists_induce_no_simplicial hbip).mp hnc⟩

end NonDegenerateWitnesses

end Papers.arxiv_2512_14886
