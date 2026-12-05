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

import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Mathlib.Tactic.FinCases

/-!
# Chordal Signed Complete Bigraphs and Minimal Forbidden Induced Subgraphs

Formalizes Section 2 of Jing Huang and Ying Ying Ye, "Chordal signed graphs and signed bigraphs"
(`arXiv:2512.14886v3`):
- Existence of a signed simplicial edge suffices for chordality of a finite signed complete
  bigraph (`comp_lem`).
- Forbidden-template characterization `isChordalSignedBigraph_iff_of_isCompleteBetween` via
  `F1, F2, F3, F4`, and its specialization to `completeBipartiteGraph`.
- Non-chordality and vertex-deletion minimality of the five concrete minimal forbidden signed
  complete bigraphs `Fstar1, Fstar2, Fstar3, Fstar4, FstarStar4`.
- Realization containment for `F1..F4` and minimal forbidden induced subgraph characterization
  `isChordalSignedBigraph_iff_minForb_of_isCompleteBetween`.

## Main declarations

- `comp_lem`
- `isChordalSignedBigraph_iff_of_isCompleteBetween`
- `isChordalSignedBigraph_iff_of_toSimpleGraph_eq_completeBipartiteGraph`
- `FstarStar4_realizes_F4`
- `not_isChordalSignedBigraph_Fstar1`, `not_isChordalSignedBigraph_Fstar2`,
  `not_isChordalSignedBigraph_Fstar3`, `not_isChordalSignedBigraph_Fstar4`,
  `not_isChordalSignedBigraph_FstarStar4`
- `isChordalSignedBigraph_induce_compl_Fstar1`, `isChordalSignedBigraph_induce_compl_Fstar2`,
  `isChordalSignedBigraph_induce_compl_Fstar3`, `isChordalSignedBigraph_induce_compl_Fstar4`,
  `isChordalSignedBigraph_induce_compl_FstarStar4`
- `isInducedSubgraph_Fstar1_of_realizes`, `isInducedSubgraph_of_realizes_F2`,
  `isInducedSubgraph_of_realizes_F3`, `isInducedSubgraph_of_realizes_F4`
- `isInducedSubgraph_Fstar1_of_containsTemplate`, `isInducedSubgraph_of_containsTemplate_F2`,
  `isInducedSubgraph_of_containsTemplate_F3`, `isInducedSubgraph_of_containsTemplate_F4`
- `isChordalSignedBigraph_iff_minForb_of_isCompleteBetween`
- `isChordalSignedBigraph_iff_minForb_of_toSimpleGraph_eq_completeBipartiteGraph`

## Source correspondence

Section 2 of `signed_jan2026.tex` (`arXiv:2512.14886v3`):
- Lemma 1: `comp_lem`.
- Theorem 1: `isChordalSignedBigraph_iff_of_isCompleteBetween`,
  `isChordalSignedBigraph_iff_of_toSimpleGraph_eq_completeBipartiteGraph`.
- Figure 2 & discussion: non-chordality, vertex-deletion minimality,
  and realization containment for `Fstar1..FstarStar4`.
- Theorem 2: `isChordalSignedBigraph_iff_minForb_of_isCompleteBetween`,
  `isChordalSignedBigraph_iff_minForb_of_toSimpleGraph_eq_completeBipartiteGraph` (the informal
  statement writes "signed complete graph" for "signed complete bigraph", cf. the preceding
  sentence and caption of Figure 2; the theorems below formalize the intended complete-bigraph
  statement).
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

section CompleteBigraphCharacterization

/-- Every finite signed complete bigraph having a signed simplicial edge is a chordal signed
bigraph. -/
theorem comp_lem {V : Type*} [Finite V] {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hcomp : G.toSimpleGraph.IsCompleteBetween X Y) (hex : ∃ e, G.IsSignedSimplicialEdge e) :
    G.IsChordalSignedBigraph :=
  G.isChordalSignedBigraph_of_isCompleteBetween_of_exists_isSignedSimplicialEdge
    hXY huniv hcomp hex

private lemma exists_negAdj_of_not_isSignedSimplicial {V : Type*} {G : SignedSimpleGraph V}
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (hcomp : G.toSimpleGraph.IsCompleteBetween X Y)
    (hno : ∀ u v : V, ¬ G.IsSignedSimplicialAdj u v) {x y : V} (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ a ∈ X, ∃ b ∈ Y, a ≠ x ∧ b ≠ y ∧ G.NegAdj a b := by
  have hns := hno x y
  rw [isSignedSimplicialAdj_iff] at hns
  push Not at hns
  obtain ⟨a, ha, b, hb, hnpos⟩ := hns (hcomp hx hy)
  have haX : a ∈ X := hXY.mem_of_mem_adj' hy ha.1.symm
  have hbY : b ∈ Y := hXY.mem_of_mem_adj hx hb.1
  exact ⟨a, haX, b, hbY, ha.2, hb.2, negAdj_iff.mpr ⟨hcomp haX hbY, hnpos⟩⟩

private lemma no_neg_p4_of_completeBetween {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hcomp : G.toSimpleGraph.IsCompleteBetween X Y)
    (hno : ∀ u v : V, ¬ G.IsSignedSimplicialAdj u v)
    (hF1 : ¬ G.ContainsTemplate F1) (hF2 : ¬ G.ContainsTemplate F2)
    (hF4 : ¬ G.ContainsTemplate F4) {x₁ x₂ y₁ y₂ : V}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y)
    (hxne : x₁ ≠ x₂) (hyne : y₁ ≠ y₂)
    (h11 : G.NegAdj x₁ y₁) (h21 : G.NegAdj x₂ y₁) (h22 : G.NegAdj x₂ y₂) : False := by
  obtain ⟨xs, hxs, yt, hyt, hxs2, hyt1, hst⟩ :=
    exists_negAdj_of_not_isSignedSimplicial hXY hcomp hno hx₂ hy₁
  by_cases hs1 : xs = x₁ <;> by_cases ht2 : yt = y₂
  · subst hs1 ht2
    exact hF1 (containsTemplate_F1_of hXY hx₁ hx₂ hy₁ hy₂ hxne hyne h11 hst h21 h22)
  · subst hs1
    exact hF2 (containsTemplate_F2_of hXY hx₁ hx₂ hyt hy₁ hy₂ hxne hyt1 ht2 hyne
      hst h11 h21 h22 (hcomp hx₁ hy₂) (hcomp hx₂ hyt))
  · subst ht2
    exact hF2 (containsTemplate_F2_of hXY.symm hy₁ hy₂ hx₁ hx₂ hxs hyne hxne (Ne.symm hs1) hxs2.symm
      h11.symm h21.symm h22.symm hst.symm (hcomp hxs hy₁).symm (hcomp hx₁ hy₂).symm)
  · exact hF4 (containsTemplate_F4_of hXY hx₁ hx₂ hxs hy₁ hy₂ hyt hxne (Ne.symm hs1) hxs2.symm
      hyne hyt1.symm (Ne.symm ht2) h11 h22 hst (hcomp hx₁ hy₂) (hcomp hx₁ hyt)
      (hcomp hx₂ hy₁) (hcomp hx₂ hyt) (hcomp hxs hy₁) (hcomp hxs hy₂))

private lemma comp_contra_step {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (hcomp : G.toSimpleGraph.IsCompleteBetween X Y)
    (hno : ∀ u v : V, ¬ G.IsSignedSimplicialAdj u v)
    (hF1 : ¬ G.ContainsTemplate F1) (hF2 : ¬ G.ContainsTemplate F2)
    (hF3 : ¬ G.ContainsTemplate F3) (hF4 : ¬ G.ContainsTemplate F4)
    {x₁ x₂ y₁ y₂ yt : V} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hyt : yt ∈ Y)
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (hyt1 : yt ≠ y₁) (hyt2 : yt ≠ y₂)
    (h11 : G.NegAdj x₁ y₁) (h22 : G.NegAdj x₂ y₂) (h2t : G.NegAdj x₂ yt) : False := by
  obtain ⟨xp, hxp, yq, hyq, hxp2, hyq1, hpq⟩ :=
    exists_negAdj_of_not_isSignedSimplicial hXY hcomp hno hx₂ hy₁
  have hq2 : yq ≠ y₂ := fun heq ↦
    no_neg_p4_of_completeBetween hXY hcomp hno hF1 hF2 hF4 hxp hx₂ hy₂ hyt hxp2 hyt2.symm
      (heq ▸ hpq) h22 h2t
  have hqt : yq ≠ yt := fun heq ↦
    no_neg_p4_of_completeBetween hXY hcomp hno hF1 hF2 hF4 hxp hx₂ hyt hy₂ hxp2 hyt2
      (heq ▸ hpq) h2t h22
  by_cases hp1 : xp = x₁
  · subst hp1
    exact hF3 (containsTemplate_F3_of hXY hx₁ hx₂ hy₁ hyq hy₂ hyt hx12 hyq1.symm hy12 hyt1.symm
      hq2 hqt hyt2.symm h11 hpq h22 h2t (hcomp hx₁ hy₂) (hcomp hx₁ hyt)
      (hcomp hx₂ hy₁) (hcomp hx₂ hyq))
  · exact hF4 (containsTemplate_F4_of hXY hx₁ hx₂ hxp hy₁ hy₂ hyq hx12 (Ne.symm hp1) hxp2.symm
      hy12 hyq1.symm hq2.symm h11 h22 hpq (hcomp hx₁ hy₂) (hcomp hx₁ hyq)
      (hcomp hx₂ hy₁) (hcomp hx₂ hyq) (hcomp hxp hy₁) (hcomp hxp hy₂))

/-- A finite signed complete bigraph is a chordal signed bigraph iff it contains none of the
templates `F1`, `F2`, `F3`, `F4`. -/
theorem isChordalSignedBigraph_iff_of_isCompleteBetween {V : Type*} [Finite V]
    {G : SignedSimpleGraph V}
    {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hcomp : G.toSimpleGraph.IsCompleteBetween X Y) :
    G.IsChordalSignedBigraph ↔
      ¬ G.ContainsTemplate F1 ∧ ¬ G.ContainsTemplate F2 ∧
      ¬ G.ContainsTemplate F3 ∧ ¬ G.ContainsTemplate F4 := by
  refine ⟨fun hG ↦ let hF := IsChordalSignedBigraph.isCalFFree hG
    ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1⟩, ?_⟩
  rintro ⟨hF1, hF2, hF3, hF4⟩
  by_contra hnc
  have hnt : G.IsNontrivial := by
    by_contra hnt
    have hbot : G.toSimpleGraph = ⊥ :=
      not_ne_iff.mp (mt isNontrivial_iff_toSimpleGraph_ne_bot.mpr hnt)
    have hpos : G.posGraph = ⊥ := le_bot_iff.mp (hbot ▸ G.posGraph_le)
    exact hnc ((SignedSimpleGraph.ext hbot hpos : G = SignedSimpleGraph.bot) ▸
      isChordalSignedBigraph_bot)
  obtain ⟨u, v, huv⟩ := isNontrivial_iff.mp hnt
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ : X.Nonempty ∧ Y.Nonempty := by
    rcases hXY.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    exacts [⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨⟨v, hv⟩, ⟨u, hu⟩⟩]
  have hno : ∀ a b : V, ¬ G.IsSignedSimplicialAdj a b := fun a b hsim ↦
    hnc (comp_lem hXY huniv hcomp ⟨s(a, b), isSignedSimplicialEdge_mk.mpr hsim⟩)
  obtain ⟨x₁, hx₁, y₁, hy₁, _, _, h11⟩ :=
    exists_negAdj_of_not_isSignedSimplicial hXY hcomp hno hx₀ hy₀
  obtain ⟨x₂, hx₂, y₂, hy₂, hx21, hy21, h22⟩ :=
    exists_negAdj_of_not_isSignedSimplicial hXY hcomp hno hx₁ hy₁
  obtain ⟨xs, hxs, yt, hyt, hxs1, hyt2, hst⟩ :=
    exists_negAdj_of_not_isSignedSimplicial hXY hcomp hno hx₁ hy₂
  by_cases hs2 : xs = x₂ <;> by_cases ht1 : yt = y₁
  · subst hs2 ht1
    exact no_neg_p4_of_completeBetween hXY hcomp hno hF1 hF2 hF4 hx₁ hx₂ hy₁ hy₂
      hx21.symm hy21.symm h11 hst h22
  · subst hs2
    exact comp_contra_step hXY hcomp hno hF1 hF2 hF3 hF4 hx₁ hx₂ hy₁ hy₂ hyt
      hx21.symm hy21.symm ht1 hyt2 h11 h22 hst
  · subst ht1
    exact comp_contra_step hXY.symm hcomp.symm hno hF1 hF2 hF3 hF4 hy₂ hy₁ hx₂ hx₁ hxs
      hy21 hx21 hs2 hxs1 h22.symm h11.symm hst.symm
  · exact hF4 (containsTemplate_F4_of hXY hx₁ hx₂ hxs hy₁ hy₂ hyt
      hx21.symm hxs1.symm (Ne.symm hs2) hy21.symm (Ne.symm ht1) hyt2.symm
      h11 h22 hst (hcomp hx₁ hy₂) (hcomp hx₁ hyt) (hcomp hx₂ hy₁) (hcomp hx₂ hyt)
      (hcomp hxs hy₁) (hcomp hxs hy₂))

/-- Specialization of `isChordalSignedBigraph_iff_of_isCompleteBetween` to signed graphs whose
underlying simple graph is `completeBipartiteGraph α β`. -/
theorem isChordalSignedBigraph_iff_of_toSimpleGraph_eq_completeBipartiteGraph
    {α β : Type*} [Finite α] [Finite β] {G : SignedSimpleGraph (α ⊕ β)}
    (hG : G.toSimpleGraph = completeBipartiteGraph α β) :
    G.IsChordalSignedBigraph ↔
      ¬ G.ContainsTemplate F1 ∧ ¬ G.ContainsTemplate F2 ∧
      ¬ G.ContainsTemplate F3 ∧ ¬ G.ContainsTemplate F4 :=
  isChordalSignedBigraph_iff_of_isCompleteBetween
    (by rw [isSignedBigraphWith_iff, hG]
        exact SimpleGraph.IsBipartiteWith.completeBipartiteGraph α β)
    (by ext z; cases z <;> simp)
    (by rw [hG]; exact SimpleGraph.IsCompleteBetween.completeBipartiteGraph α β)

end CompleteBigraphCharacterization

section MinimalCompleteForbidden

private lemma fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact .inl rfl
  · exact .inr rfl

private lemma containsTemplate_of_realizes {W : Type*} {G : SignedSimpleGraph W} {T : Template W}
    (h : G.Realizes T) : G.ContainsTemplate T :=
  ⟨G, h, ⟨Embedding.refl⟩⟩

/-- `FstarStar4` realizes the forbidden complete-bigraph template `F4`. -/
theorem FstarStar4_realizes_F4 : FstarStar4.Realizes F4 := by
  refine ⟨rfl, bot_le, ?_⟩
  suffices h : ∀ u v : Fin 6, F4.reqNeg.Adj u v → FstarStar4.Adj u v ∧ ¬ FstarStar4.PosAdj u v from
    fun u v huv ↦ negAdj_iff.mpr (h u v huv)
  simp only [F4_reqNeg_adj, FstarStar4_adj_iff, FstarStar4_posAdj_iff, edgesF4_def, negF4_def,
    posFstarStar4_def]
  decide

/-- `Fstar1` is not a chordal signed bigraph. -/
theorem not_isChordalSignedBigraph_Fstar1 : ¬ Fstar1.IsChordalSignedBigraph :=
  fun h ↦ (IsChordalSignedBigraph.isCalFFree h).1 (containsTemplate_of_realizes F1.minPos_realizes)

/-- `Fstar2` is not a chordal signed bigraph. -/
theorem not_isChordalSignedBigraph_Fstar2 : ¬ Fstar2.IsChordalSignedBigraph :=
  fun h ↦ (IsChordalSignedBigraph.isCalFFree h).2.1
    (containsTemplate_of_realizes F2.maxPos_realizes)

/-- `Fstar3` is not a chordal signed bigraph. -/
theorem not_isChordalSignedBigraph_Fstar3 : ¬ Fstar3.IsChordalSignedBigraph :=
  fun h ↦ (IsChordalSignedBigraph.isCalFFree h).2.2.1
    (containsTemplate_of_realizes F3.maxPos_realizes)

/-- `Fstar4` is not a chordal signed bigraph. -/
theorem not_isChordalSignedBigraph_Fstar4 : ¬ Fstar4.IsChordalSignedBigraph :=
  fun h ↦ (IsChordalSignedBigraph.isCalFFree h).2.2.2.1
    (containsTemplate_of_realizes F4.maxPos_realizes)

/-- `FstarStar4` is not a chordal signed bigraph. -/
theorem not_isChordalSignedBigraph_FstarStar4 : ¬ FstarStar4.IsChordalSignedBigraph :=
  fun h ↦ (IsChordalSignedBigraph.isCalFFree h).2.2.2.1
    (containsTemplate_of_realizes FstarStar4_realizes_F4)

private lemma isChordalSignedBigraph_induce_compl_of_bool {n : ℕ} {G : SignedSimpleGraph (Fin n)}
    (edges : List (Fin n × Fin n)) (posBool : Fin n → Fin n → Bool)
    (hadj : ∀ u v : Fin n, G.Adj u v ↔ pairSym edges u v = true)
    (hpos : ∀ u v : Fin n, G.PosAdj u v ↔ posBool u v = true)
    (part : Fin n → Fin 2)
    (hbip : (List.finRange n).all (fun u ↦ (List.finRange n).all fun v ↦
      pairSym edges u v == (part u != part v)) = true)
    (witness : Fin n → Fin n × Fin n)
    (hsim : (List.finRange n).all (fun v ↦
      let ab := witness v
      (ab.1 != v) && (ab.2 != v) && pairSym edges ab.1 ab.2 &&
      (List.finRange n).all (fun x ↦
        !(x != v && pairSym edges ab.2 x && x != ab.1) ||
        (List.finRange n).all fun y ↦
          !(y != v && pairSym edges ab.1 y && y != ab.2) || posBool x y)) = true)
    (v : Fin n) : (G.induce {v}ᶜ).IsChordalSignedBigraph := by
  let S : Set (Fin n) := {v}ᶜ
  let X : Set S := {x | part x.1 = 0}
  let Y : Set S := {x | part x.1 = 1}
  have hpart_adj : ∀ u w : Fin n, pairSym edges u w = true ↔ part u ≠ part w := fun u w ↦ by
    have h1 := List.all_eq_true.mp hbip u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 w (List.mem_finRange w)
    simp only [beq_iff_eq] at h2
    rw [h2, bne_iff_ne]
  have hXY : (G.induce S).IsSignedBigraphWith X Y := by
    refine ⟨Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · exact absurd ((hx0 : part x.1 = 0).symm.trans (hx1 : part x.1 = 1)) (by decide)
    · have hne : part x.1 ≠ part y.1 := (hpart_adj x.1 y.1).mp ((hadj x.1 y.1).mp hxy)
      rcases fin_two_cases (part x.1) with hx | hx <;>
        rcases fin_two_cases (part y.1) with hy | hy
      exacts [absurd (hx.trans hy.symm) hne, .inl ⟨hx, hy⟩, .inr ⟨hx, hy⟩,
        absurd (hx.trans hy.symm) hne]
  have huniv : X ∪ Y = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    (fin_two_cases (part x.1)).elim .inl .inr
  have hcomp : (G.induce S).toSimpleGraph.IsCompleteBetween X Y := fun x hx y hy ↦ by
    have hne : part x.1 ≠ part y.1 := fun heq ↦
      absurd ((hx : part x.1 = 0).symm.trans (heq.trans (hy : part y.1 = 1))) (by decide)
    exact (hadj x.1 y.1).mpr ((hpart_adj x.1 y.1).mpr hne)
  have hv := List.all_eq_true.mp hsim v (List.mem_finRange v)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hv
  rcases hv with ⟨⟨⟨haS, hbS⟩, hab⟩, hxy⟩
  refine comp_lem hXY huniv hcomp ⟨s(⟨(witness v).1, haS⟩, ⟨(witness v).2, hbS⟩), ?_⟩
  rw [isSignedSimplicialEdge_mk]
  refine ⟨(hadj _ _).mpr hab, fun x hx y hy ↦ ?_⟩
  rcases hxy x.1 (List.mem_finRange x.1) with hxf | hy_all
  · have hx_t : (x.1 != v && pairSym edges (witness v).2 x.1 && x.1 != (witness v).1) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨x.2, (hadj _ _).mp hx.1⟩, fun h ↦ hx.2 (Subtype.ext h)⟩
    exact absurd (hxf.symm.trans hx_t) Bool.false_ne_true
  · rcases hy_all y.1 (List.mem_finRange y.1) with hyf | hpos_b
    · have hy_t : (y.1 != v && pairSym edges (witness v).1 y.1 &&
          y.1 != (witness v).2) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨y.2, (hadj _ _).mp hy.1⟩, fun h ↦ hy.2 (Subtype.ext h)⟩
      exact absurd (hyf.symm.trans hy_t) Bool.false_ne_true
    · exact (hpos x.1 y.1).mpr hpos_b

/-- Deleting any vertex from `Fstar1` yields a chordal signed bigraph. -/
theorem isChordalSignedBigraph_induce_compl_Fstar1 (v : Fin 4) :
    (Fstar1.induce {v}ᶜ).IsChordalSignedBigraph :=
  isChordalSignedBigraph_induce_compl_of_bool edgesF1 (fun _ _ ↦ false) Fstar1_adj_iff
    (fun u v ↦ ⟨fun h ↦ absurd h (Fstar1_posAdj_iff u v), fun h ↦ Bool.noConfusion h⟩)
    (fun | 0 | 1 => 0 | 2 | 3 => 1) (by rw [edgesF1_def]; decide)
    (fun | 0 => (1, 2) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 2))
    (by rw [edgesF1_def]; decide) v

/-- Deleting any vertex from `Fstar2` yields a chordal signed bigraph. -/
theorem isChordalSignedBigraph_induce_compl_Fstar2 (v : Fin 5) :
    (Fstar2.induce {v}ᶜ).IsChordalSignedBigraph :=
  isChordalSignedBigraph_induce_compl_of_bool edgesF2
    (fun u v ↦ pairSym edgesF2 u v && !pairSym negF2 u v)
    Fstar2_adj_iff (fun u v ↦ by simp [Fstar2_posAdj_iff])
    (fun | 0 | 1 => 0 | 2 | 3 | 4 => 1) (by rw [edgesF2_def]; decide)
    (fun | 0 => (1, 2) | 1 => (0, 2) | 2 => (1, 3) | 3 => (0, 4) | 4 => (0, 3))
    (by rw [edgesF2_def, negF2_def]; decide) v

/-- Deleting any vertex from `Fstar3` yields a chordal signed bigraph. -/
theorem isChordalSignedBigraph_induce_compl_Fstar3 (v : Fin 6) :
    (Fstar3.induce {v}ᶜ).IsChordalSignedBigraph :=
  isChordalSignedBigraph_induce_compl_of_bool edgesF3
    (fun u v ↦ pairSym edgesF3 u v && !pairSym negF3 u v)
    Fstar3_adj_iff (fun u v ↦ by simp [Fstar3_posAdj_iff])
    (fun | 0 | 1 => 0 | 2 | 3 | 4 | 5 => 1) (by rw [edgesF3_def]; decide)
    (fun | 0 => (1, 2) | 1 => (0, 2) | 2 => (1, 3) | 3 => (1, 2) | 4 => (0, 5) | 5 => (0, 4))
    (by rw [edgesF3_def, negF3_def]; decide) v

/-- Deleting any vertex from `Fstar4` yields a chordal signed bigraph. -/
theorem isChordalSignedBigraph_induce_compl_Fstar4 (v : Fin 6) :
    (Fstar4.induce {v}ᶜ).IsChordalSignedBigraph :=
  isChordalSignedBigraph_induce_compl_of_bool edgesF4
    (fun u v ↦ pairSym edgesF4 u v && !pairSym negF4 u v)
    Fstar4_adj_iff (fun u v ↦ by simp [Fstar4_posAdj_iff])
    (fun | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1) (by rw [edgesF4_def]; decide)
    (fun | 0 => (1, 5) | 1 => (0, 5) | 2 => (0, 4) | 3 => (1, 5) | 4 => (0, 5) | 5 => (0, 4))
    (by rw [edgesF4_def, negF4_def]; decide) v

/-- Deleting any vertex from `FstarStar4` yields a chordal signed bigraph. -/
theorem isChordalSignedBigraph_induce_compl_FstarStar4 (v : Fin 6) :
    (FstarStar4.induce {v}ᶜ).IsChordalSignedBigraph :=
  isChordalSignedBigraph_induce_compl_of_bool edgesF4
    (fun u v ↦ pairSym posFstarStar4 u v) FstarStar4_adj_iff FstarStar4_posAdj_iff
    (fun | 0 | 1 | 2 => 0 | 3 | 4 | 5 => 1) (by rw [edgesF4_def]; decide)
    (fun | 0 => (2, 4) | 1 => (0, 5) | 2 => (0, 4) | 3 => (2, 4) | 4 => (0, 5) | 5 => (0, 4))
    (by rw [edgesF4_def, posFstarStar4_def]; decide) v

private lemma eq_maxPos_of_realizes {n : ℕ} {T : Template (Fin n)} {S : SignedSimpleGraph (Fin n)}
    (hS : S.Realizes T) (edges negEdges posEdges : List (Fin n × Fin n))
    (hadjT : ∀ u v, T.toSimpleGraph.Adj u v ↔ pairSym edges u v = true)
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (hchk : (List.finRange n).all (fun u ↦ (List.finRange n).all fun v ↦
      !(pairSym edges u v && !pairSym negEdges u v) || pairSym posEdges u v) = true)
    (hpos : ∀ p ∈ posEdges, S.PosAdj p.1 p.2) : S = T.maxPos := by
  refine SignedSimpleGraph.ext hS.1 (le_antisymm (realizes_iff_signLE.mp hS).2.2 fun u v hp ↦ ?_)
  rw [Template.maxPos_posGraph, SimpleGraph.sdiff_adj, hadjT, hnegT] at hp
  have h1 := List.all_eq_true.mp hchk u (List.mem_finRange u)
  have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
  have hmem : pairSym posEdges u v = true := by simpa [hp.1, hp.2] using h2
  rw [pairSym_def] at hmem
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
  rcases hmem with ⟨p, hp_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [hpos p hp_mem, (hpos p hp_mem).symm]

private def embedCheckBool {m n : ℕ} (srcEdges : List (Fin m × Fin m))
    (tgtEdges : List (Fin n × Fin n)) (φ : Fin m → Fin n) : Bool :=
  (List.finRange m).all fun u ↦ (List.finRange m).all fun v ↦
    ((u == v) || (φ u != φ v)) && (pairSym srcEdges u v == pairSym tgtEdges (φ u) (φ v))

private lemma embedCheckBool_spec {m n : ℕ} {srcEdges : List (Fin m × Fin m)}
    {tgtEdges : List (Fin n × Fin n)} {φ : Fin m → Fin n}
    (h : embedCheckBool srcEdges tgtEdges φ = true) :
    Function.Injective φ ∧
      ∀ u v : Fin m, pairSym srcEdges u v = true ↔ pairSym tgtEdges (φ u) (φ v) = true := by
  refine ⟨fun u v heq ↦ ?_, fun u v ↦ ?_⟩
  · have h1 := List.all_eq_true.mp h u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    exact h2.1.resolve_right (not_not.mpr heq)
  · have h1 := List.all_eq_true.mp h u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rw [h2.2]

private lemma isInducedSubgraph_Fstar1_of_not_pos4 {n : ℕ} {T : Template (Fin n)}
    {S : SignedSimpleGraph (Fin n)} (hS : S.Realizes T) (tgtEdges : List (Fin n × Fin n))
    (hT : ∀ u v : Fin n, T.toSimpleGraph.Adj u v ↔ pairSym tgtEdges u v = true)
    (x0 x1 y0 y1 : Fin n) (hchk : embedCheckBool edgesF1 tgtEdges ![x0, x1, y0, y1] = true)
    (h00 : ¬ S.PosAdj x0 y0) (h01 : ¬ S.PosAdj x0 y1)
    (h10 : ¬ S.PosAdj x1 y0) (h11 : ¬ S.PosAdj x1 y1) :
    Fstar1.IsInducedSubgraph S := by
  let φ : Fin 4 → Fin n := ![x0, x1, y0, y1]
  obtain ⟨hinj, hadj⟩ := embedCheckBool_spec hchk
  have hneg : ∀ p ∈ edgesF1, ¬ S.PosAdj (φ p.1) (φ p.2) := fun p hp ↦ by
    simp only [edgesF1_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [h00, h01, h10, h11]
  refine ⟨⟨⟨⟨φ, hinj⟩, fun {u v} ↦ by
    change S.toSimpleGraph.Adj (φ u) (φ v) ↔ Fstar1.toSimpleGraph.Adj u v
    rw [hS.1, hT, ← Fstar1.adj_def, Fstar1_adj_iff, hadj u v]⟩, fun {u v} ↦ ?_⟩⟩
  refine ⟨fun hp ↦ False.elim ?_, fun hp ↦ absurd hp (Fstar1_posAdj_iff u v)⟩
  have hFu : Fstar1.Adj u v := (Fstar1_adj_iff u v).mpr
    ((hadj u v).mpr ((hT (φ u) (φ v)).mp (by rw [← hS.1]; exact hp.adj)))
  rw [Fstar1_adj_iff, pairSym_def] at hFu
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hFu
  rcases hFu with ⟨p, hp_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [hneg p hp_mem hp, hneg p hp_mem hp.symm]

private lemma isInducedSubgraph_Fstar2_of_edges {n : ℕ} {T : Template (Fin n)}
    {S : SignedSimpleGraph (Fin n)} (hS : S.Realizes T) (tgtEdges : List (Fin n × Fin n))
    (hT : ∀ u v : Fin n, T.toSimpleGraph.Adj u v ↔ pairSym tgtEdges u v = true)
    (x0 x1 y0 y1 y2 : Fin n) (hchk : embedCheckBool edgesF2 tgtEdges ![x0, x1, y0, y1, y2] = true)
    (h00 : ¬ S.PosAdj x0 y0) (h01 : ¬ S.PosAdj x0 y1)
    (h11 : ¬ S.PosAdj x1 y1) (h12 : ¬ S.PosAdj x1 y2)
    (h02 : S.PosAdj x0 y2) (h10 : S.PosAdj x1 y0) :
    Fstar2.IsInducedSubgraph S := by
  let φ : Fin 5 → Fin n := ![x0, x1, y0, y1, y2]
  obtain ⟨hinj, hadj⟩ := embedCheckBool_spec hchk
  have hneg : ∀ p ∈ negF2, ¬ S.PosAdj (φ p.1) (φ p.2) := fun p hp ↦ by
    simp only [negF2_def, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [h00, h01, h11, h12]
  have hpos : ∀ p ∈ ([(0, 4), (1, 2)] : List (Fin 5 × Fin 5)), S.PosAdj (φ p.1) (φ p.2) :=
    fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      exacts [h02, h10]
  refine ⟨⟨⟨⟨φ, hinj⟩, fun {u v} ↦ by
    change S.toSimpleGraph.Adj (φ u) (φ v) ↔ Fstar2.toSimpleGraph.Adj u v
    rw [hS.1, hT, ← Fstar2.adj_def, Fstar2_adj_iff, hadj u v]⟩, fun {u v} ↦ ?_⟩⟩
  constructor
  · intro hp
    have hFu : pairSym edgesF2 u v = true :=
      (hadj u v).mpr ((hT (φ u) (φ v)).mp (by rw [← hS.1]; exact hp.adj))
    rw [Fstar2_posAdj_iff]
    refine ⟨hFu, fun hn ↦ ?_⟩
    rw [pairSym_def] at hn
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hn
    rcases hn with ⟨p, hp_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hneg p hp_mem hp, hneg p hp_mem hp.symm]
  · intro hp
    rw [Fstar2_posAdj_iff] at hp
    have hchk2 : ∀ a b : Fin 5, pairSym edgesF2 a b = true →
        ¬ pairSym negF2 a b = true → pairSym [(0, 4), (1, 2)] a b = true := by
      rw [edgesF2_def, negF2_def]; decide
    have hmem := hchk2 u v hp.1 hp.2
    rw [pairSym_def] at hmem
    simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
    rcases hmem with ⟨p, hp_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [hpos p hp_mem, (hpos p hp_mem).symm]

private lemma not_posAdj_of_reqNeg {n : ℕ} {T : Template (Fin n)} {S : SignedSimpleGraph (Fin n)}
    (hS : S.Realizes T) (negEdges : List (Fin n × Fin n))
    (hnegT : ∀ u v, T.reqNeg.Adj u v ↔ pairSym negEdges u v = true)
    (p : Fin n × Fin n) (hp : p ∈ negEdges) : ¬ S.PosAdj p.1 p.2 :=
  (hS.2.2 ((hnegT p.1 p.2).mpr
    (by rw [pairSym_def]; exact List.any_eq_true.mpr ⟨p, hp, by simp⟩))).2

/-- Every realization of `F1` contains `Fstar1` as an induced signed subgraph. -/
theorem isInducedSubgraph_Fstar1_of_realizes {S : SignedSimpleGraph (Fin 4)} (hS : S.Realizes F1) :
    Fstar1.IsInducedSubgraph S := by
  have heq : S = Fstar1 := by
    refine SignedSimpleGraph.ext hS.1 (le_antisymm (fun u v hp ↦ False.elim ?_) bot_le)
    have hreq : F1.reqNeg.Adj u v := (F1_reqNeg_adj u v).mpr
      ((F1_adj_iff u v).mp (by rw [← hS.1]; exact S.posGraph_le hp))
    exact (hS.2.2 hreq).2 hp
  exact heq ▸ IsInducedSubgraph.refl Fstar1

/-- Every realization of `F2` contains `Fstar1` or `Fstar2` as an induced signed subgraph. -/
theorem isInducedSubgraph_of_realizes_F2 {S : SignedSimpleGraph (Fin 5)} (hS : S.Realizes F2) :
    Fstar1.IsInducedSubgraph S ∨ Fstar2.IsInducedSubgraph S := by
  classical
  have nr := not_posAdj_of_reqNeg hS negF2 F2_reqNeg_adj
  have r02 := nr (0, 2) (by rw [negF2_def]; decide)
  have r03 := nr (0, 3) (by rw [negF2_def]; decide)
  have r13 := nr (1, 3) (by rw [negF2_def]; decide)
  have r14 := nr (1, 4) (by rw [negF2_def]; decide)
  by_cases h04 : S.PosAdj 0 4
  · by_cases h12 : S.PosAdj 1 2
    · right
      have heq : S = Fstar2 := by
        refine eq_maxPos_of_realizes hS edgesF2 negF2 [(0, 4), (1, 2)] F2_adj_iff F2_reqNeg_adj
          (by rw [edgesF2_def, negF2_def]; decide) fun p hp ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl; exacts [h04, h12]
      exact heq ▸ IsInducedSubgraph.refl Fstar2
    · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF2 F2_adj_iff 0 1 2 3
        (by rw [edgesF1_def, edgesF2_def]; decide) r02 r03 h12 r13)
  · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF2 F2_adj_iff 0 1 3 4
      (by rw [edgesF1_def, edgesF2_def]; decide) r03 h04 r13 r14)

/-- Every realization of `F3` contains `Fstar1`, `Fstar2`, or `Fstar3` as an induced signed
subgraph. -/
theorem isInducedSubgraph_of_realizes_F3 {S : SignedSimpleGraph (Fin 6)} (hS : S.Realizes F3) :
    Fstar1.IsInducedSubgraph S ∨ Fstar2.IsInducedSubgraph S ∨ Fstar3.IsInducedSubgraph S := by
  classical
  have nr := not_posAdj_of_reqNeg hS negF3 F3_reqNeg_adj
  have r02 := nr (0, 2) (by rw [negF3_def]; decide)
  have r03 := nr (0, 3) (by rw [negF3_def]; decide)
  have r14 := nr (1, 4) (by rw [negF3_def]; decide)
  have r15 := nr (1, 5) (by rw [negF3_def]; decide)
  by_cases h04 : S.PosAdj 0 4 <;> by_cases h05 : S.PosAdj 0 5
  · by_cases h12 : S.PosAdj 1 2 <;> by_cases h13 : S.PosAdj 1 3
    · right; right
      have heq : S = Fstar3 := by
        refine eq_maxPos_of_realizes hS edgesF3 negF3 [(0, 4), (0, 5), (1, 2), (1, 3)]
          F3_adj_iff F3_reqNeg_adj (by rw [edgesF3_def, negF3_def]; decide) fun p hp ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl; exacts [h04, h05, h12, h13]
      exact heq ▸ IsInducedSubgraph.refl Fstar3
    · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF3 F3_adj_iff 1 0 4 3 2
        (by rw [edgesF2_def, edgesF3_def]; decide) r14 h13 r03 r02 h12 h04))
    · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF3 F3_adj_iff 1 0 4 2 3
        (by rw [edgesF2_def, edgesF3_def]; decide) r14 h12 r02 r03 h13 h04))
    · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF3 F3_adj_iff 0 1 2 3
        (by rw [edgesF1_def, edgesF3_def]; decide) r02 r03 h12 h13)
  · by_cases h12 : S.PosAdj 1 2
    · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF3 F3_adj_iff 0 1 2 5 4
        (by rw [edgesF2_def, edgesF3_def]; decide) r02 h05 r15 r14 h04 h12))
    · by_cases h13 : S.PosAdj 1 3
      · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF3 F3_adj_iff 0 1 3 5 4
          (by rw [edgesF2_def, edgesF3_def]; decide) r03 h05 r15 r14 h04 h13))
      · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF3 F3_adj_iff 0 1 2 3
          (by rw [edgesF1_def, edgesF3_def]; decide) r02 r03 h12 h13)
  · by_cases h12 : S.PosAdj 1 2
    · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF3 F3_adj_iff 0 1 2 4 5
        (by rw [edgesF2_def, edgesF3_def]; decide) r02 h04 r14 r15 h05 h12))
    · by_cases h13 : S.PosAdj 1 3
      · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF3 F3_adj_iff 0 1 3 4 5
          (by rw [edgesF2_def, edgesF3_def]; decide) r03 h04 r14 r15 h05 h13))
      · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF3 F3_adj_iff 0 1 2 3
          (by rw [edgesF1_def, edgesF3_def]; decide) r02 r03 h12 h13)
  · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF3 F3_adj_iff 0 1 4 5
      (by rw [edgesF1_def, edgesF3_def]; decide) h04 h05 r14 r15)

private lemma F4_realizes_of_not_pos_zero_four {S : SignedSimpleGraph (Fin 6)} (hS : S.Realizes F4)
    (n04 : ¬ S.PosAdj 0 4) :
    Fstar1.IsInducedSubgraph S ∨ Fstar2.IsInducedSubgraph S ∨ FstarStar4.IsInducedSubgraph S := by
  classical
  have nr := not_posAdj_of_reqNeg hS negF4 F4_reqNeg_adj
  have r03 := nr (0, 3) (by rw [negF4_def]; decide)
  have r14 := nr (1, 4) (by rw [negF4_def]; decide)
  have r25 := nr (2, 5) (by rw [negF4_def]; decide)
  by_cases h13 : S.PosAdj 1 3
  · by_cases h05 : S.PosAdj 0 5
    · by_cases h15 : S.PosAdj 1 5
      · by_cases h23 : S.PosAdj 2 3
        · by_cases h24 : S.PosAdj 2 4
          · right; right
            have heq : S = FstarStar4 := by
              refine SignedSimpleGraph.ext hS.1 (le_antisymm ?_ ?_)
              · intro u v hp
                change S.PosAdj u v at hp
                rw [← FstarStar4.posAdj_def, FstarStar4_posAdj_iff]
                have hadj : F4.toSimpleGraph.Adj u v := by rw [← hS.1]; exact hp.adj
                by_contra hnp
                have hchk : ∀ a b : Fin 6, F4.toSimpleGraph.Adj a b →
                    ¬ pairSym posFstarStar4 a b = true →
                      (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨ F4.reqNeg.Adj a b := by
                  simp only [F4_adj_iff, F4_reqNeg_adj, edgesF4_def, negF4_def, posFstarStar4_def]
                  decide
                rcases hchk u v hadj hnp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hreq_uv
                · exact n04 hp
                · exact n04 hp.symm
                · exact (hS.2.2 hreq_uv).2 hp
              · intro u v hp
                rw [← FstarStar4.posAdj_def, FstarStar4_posAdj_iff, posFstarStar4_def,
                  pairSym_def] at hp
                simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
                rcases hp with ⟨p, hp_mem, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem <;>
                  rcases hp_mem with rfl | rfl | rfl | rfl | rfl
                exacts [h05, h13, h15, h23, h24,
                  h05.symm, h13.symm, h15.symm, h23.symm, h24.symm]
            exact heq ▸ IsInducedSubgraph.refl FstarStar4
          · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF4 F4_adj_iff 0 2 3 4 5
              (by rw [edgesF2_def, edgesF4_def]; decide) r03 n04 h24 r25 h05 h23))
        · by_cases h24 : S.PosAdj 2 4
          · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF4 F4_adj_iff 3 4 2 0 1
              (by rw [edgesF2_def, edgesF4_def]; decide)
              (mt PosAdj.symm h23) (mt PosAdj.symm r03) (mt PosAdj.symm n04)
              (mt PosAdj.symm r14) h13.symm h24.symm))
          · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF4 F4_adj_iff 0 2 3 4
              (by rw [edgesF1_def, edgesF4_def]; decide) r03 n04 h23 h24)
      · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF4 F4_adj_iff 0 1 3 4 5
          (by rw [edgesF2_def, edgesF4_def]; decide) r03 n04 r14 h15 h05 h13))
    · by_cases h15 : S.PosAdj 1 5
      · by_cases h24 : S.PosAdj 2 4
        · by_cases h23 : S.PosAdj 2 3
          · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF4 F4_adj_iff 4 5 1 0 2
              (by rw [edgesF2_def, edgesF4_def]; decide)
              (mt PosAdj.symm r14) (mt PosAdj.symm n04) (mt PosAdj.symm h05)
              (mt PosAdj.symm r25) h24.symm h15.symm))
          · exact .inr (.inl (isInducedSubgraph_Fstar2_of_edges hS edgesF4 F4_adj_iff 3 4 2 0 1
              (by rw [edgesF2_def, edgesF4_def]; decide)
              (mt PosAdj.symm h23) (mt PosAdj.symm r03) (mt PosAdj.symm n04)
              (mt PosAdj.symm r14) h13.symm h24.symm))
        · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF4 F4_adj_iff 0 2 4 5
            (by rw [edgesF1_def, edgesF4_def]; decide) n04 h05 h24 r25)
      · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF4 F4_adj_iff 0 1 4 5
          (by rw [edgesF1_def, edgesF4_def]; decide) n04 h05 r14 h15)
  · exact .inl (isInducedSubgraph_Fstar1_of_not_pos4 hS edgesF4 F4_adj_iff 0 1 3 4
      (by rw [edgesF1_def, edgesF4_def]; decide) r03 n04 h13 r14)

private lemma F4_realizes_of_not_pos_perm {S : SignedSimpleGraph (Fin 6)} (hS : S.Realizes F4)
    (σ : Fin 6 → Fin 6) (hchk : embedCheckBool edgesF4 edgesF4 σ = true)
    (hneg : (List.finRange 6).all (fun u ↦ (List.finRange 6).all fun v ↦
      !pairSym negF4 u v || pairSym negF4 (σ u) (σ v)) = true)
    (h04 : ¬ S.PosAdj (σ 0) (σ 4)) :
    Fstar1.IsInducedSubgraph S ∨ Fstar2.IsInducedSubgraph S ∨
    Fstar4.IsInducedSubgraph S ∨ FstarStar4.IsInducedSubgraph S := by
  obtain ⟨hinj, hadj⟩ := embedCheckBool_spec hchk
  have hF4adj : ∀ u v : Fin 6, F4.toSimpleGraph.Adj (σ u) (σ v) ↔ F4.toSimpleGraph.Adj u v :=
    fun u v ↦ by simp only [F4_adj_iff]; exact (hadj u v).symm
  let S' : SignedSimpleGraph (Fin 6) :=
    { toSimpleGraph := F4.toSimpleGraph
      posGraph := S.posGraph.comap σ
      posGraph_le := fun u v hp ↦ (hF4adj u v).mp (by rw [← hS.1]; exact S.posGraph_le hp) }
  have hS' : S'.Realizes F4 := ⟨rfl, bot_le, fun u v hn ↦ by
    have h1 := List.all_eq_true.mp hneg u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
    have hns : pairSym negF4 (σ u) (σ v) = true := h2.resolve_left
      fun hf ↦ Bool.false_ne_true (hf.symm.trans ((F4_reqNeg_adj u v).mp hn))
    exact ⟨F4.reqNeg_le hn, (hS.2.2 ((F4_reqNeg_adj _ _).mpr hns)).2⟩⟩
  have emb : S' ↪sg S := ⟨⟨⟨σ, hinj⟩, fun {u v} ↦ by
    change S.toSimpleGraph.Adj (σ u) (σ v) ↔ _
    rw [hS.1]; exact hF4adj u v⟩, Iff.rfl⟩
  rcases F4_realizes_of_not_pos_zero_four hS' h04 with h1 | h2 | h4s
  · exact .inl (h1.trans ⟨emb⟩)
  · exact .inr (.inl (h2.trans ⟨emb⟩))
  · exact .inr (.inr (.inr (h4s.trans ⟨emb⟩)))

/-- Every realization of `F4` contains `Fstar1`, `Fstar2`, `Fstar4`, or `FstarStar4` as an induced
signed subgraph. -/
theorem isInducedSubgraph_of_realizes_F4 {S : SignedSimpleGraph (Fin 6)} (hS : S.Realizes F4) :
    Fstar1.IsInducedSubgraph S ∨ Fstar2.IsInducedSubgraph S ∨
    Fstar4.IsInducedSubgraph S ∨ FstarStar4.IsInducedSubgraph S := by
  classical
  by_cases h04 : S.PosAdj 0 4; swap
  · exact F4_realizes_of_not_pos_perm hS ![0, 1, 2, 3, 4, 5]
      (by rw [edgesF4_def]; decide) (by rw [negF4_def]; decide) h04
  by_cases h05 : S.PosAdj 0 5; swap
  · exact F4_realizes_of_not_pos_perm hS ![0, 2, 1, 3, 5, 4]
      (by rw [edgesF4_def]; decide) (by rw [negF4_def]; decide) h05
  by_cases h13 : S.PosAdj 1 3; swap
  · exact F4_realizes_of_not_pos_perm hS ![1, 0, 2, 4, 3, 5]
      (by rw [edgesF4_def]; decide) (by rw [negF4_def]; decide) h13
  by_cases h15 : S.PosAdj 1 5; swap
  · exact F4_realizes_of_not_pos_perm hS ![1, 2, 0, 4, 5, 3]
      (by rw [edgesF4_def]; decide) (by rw [negF4_def]; decide) h15
  by_cases h23 : S.PosAdj 2 3; swap
  · exact F4_realizes_of_not_pos_perm hS ![2, 0, 1, 5, 3, 4]
      (by rw [edgesF4_def]; decide) (by rw [negF4_def]; decide) h23
  by_cases h24 : S.PosAdj 2 4; swap
  · exact F4_realizes_of_not_pos_perm hS ![2, 1, 0, 5, 4, 3]
      (by rw [edgesF4_def]; decide) (by rw [negF4_def]; decide) h24
  right; right; left
  have heq : S = Fstar4 := by
    refine eq_maxPos_of_realizes hS edgesF4 negF4
      [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)]
      F4_adj_iff F4_reqNeg_adj (by rw [edgesF4_def, negF4_def]; decide) fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h04, h05, h13, h15, h23, h24]
  exact heq ▸ IsInducedSubgraph.refl Fstar4

/-- Any signed graph containing template `F1` contains `Fstar1` as an induced signed subgraph. -/
theorem isInducedSubgraph_Fstar1_of_containsTemplate {V : Type*} {G : SignedSimpleGraph V}
    (h : G.ContainsTemplate F1) : Fstar1.IsInducedSubgraph G := by
  obtain ⟨_, hS, ⟨e⟩⟩ := h
  exact (isInducedSubgraph_Fstar1_of_realizes hS).trans ⟨e⟩

/-- Any signed graph containing template `F2` contains `Fstar1` or `Fstar2` as an induced signed
subgraph. -/
theorem isInducedSubgraph_of_containsTemplate_F2 {V : Type*} {G : SignedSimpleGraph V}
    (h : G.ContainsTemplate F2) :
    Fstar1.IsInducedSubgraph G ∨ Fstar2.IsInducedSubgraph G := by
  obtain ⟨_, hS, ⟨e⟩⟩ := h
  rcases isInducedSubgraph_of_realizes_F2 hS with h1 | h2
  exacts [.inl (h1.trans ⟨e⟩), .inr (h2.trans ⟨e⟩)]

/-- Any signed graph containing template `F3` contains `Fstar1`, `Fstar2`, or `Fstar3` as an induced
signed subgraph. -/
theorem isInducedSubgraph_of_containsTemplate_F3 {V : Type*} {G : SignedSimpleGraph V}
    (h : G.ContainsTemplate F3) :
    Fstar1.IsInducedSubgraph G ∨ Fstar2.IsInducedSubgraph G ∨ Fstar3.IsInducedSubgraph G := by
  obtain ⟨_, hS, ⟨e⟩⟩ := h
  rcases isInducedSubgraph_of_realizes_F3 hS with h1 | h2 | h3
  exacts [.inl (h1.trans ⟨e⟩), .inr (.inl (h2.trans ⟨e⟩)), .inr (.inr (h3.trans ⟨e⟩))]

/-- Any signed graph containing template `F4` contains `Fstar1`, `Fstar2`, `Fstar4`, or
`FstarStar4` as an induced signed subgraph. -/
theorem isInducedSubgraph_of_containsTemplate_F4 {V : Type*} {G : SignedSimpleGraph V}
    (h : G.ContainsTemplate F4) :
    Fstar1.IsInducedSubgraph G ∨ Fstar2.IsInducedSubgraph G ∨
    Fstar4.IsInducedSubgraph G ∨ FstarStar4.IsInducedSubgraph G := by
  obtain ⟨_, hS, ⟨e⟩⟩ := h
  rcases isInducedSubgraph_of_realizes_F4 hS with h1 | h2 | h4 | h4s
  exacts [.inl (h1.trans ⟨e⟩), .inr (.inl (h2.trans ⟨e⟩)),
    .inr (.inr (.inl (h4.trans ⟨e⟩))), .inr (.inr (.inr (h4s.trans ⟨e⟩)))]

/-- A finite signed complete bigraph is a chordal signed bigraph iff it contains none of the five
minimal forbidden signed complete bigraphs `Fstar1`, `Fstar2`, `Fstar3`, `Fstar4`, `FstarStar4` as
an induced signed subgraph. -/
theorem isChordalSignedBigraph_iff_minForb_of_isCompleteBetween {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y : Set V} (hXY : G.IsSignedBigraphWith X Y)
    (huniv : X ∪ Y = Set.univ) (hcomp : G.toSimpleGraph.IsCompleteBetween X Y) :
    G.IsChordalSignedBigraph ↔
      ¬ Fstar1.IsInducedSubgraph G ∧ ¬ Fstar2.IsInducedSubgraph G ∧
      ¬ Fstar3.IsInducedSubgraph G ∧ ¬ Fstar4.IsInducedSubgraph G ∧
      ¬ FstarStar4.IsInducedSubgraph G := by
  constructor
  · intro hG
    exact ⟨fun ⟨e⟩ ↦ not_isChordalSignedBigraph_Fstar1 (e.isChordalSignedBigraph hG),
      fun ⟨e⟩ ↦ not_isChordalSignedBigraph_Fstar2 (e.isChordalSignedBigraph hG),
      fun ⟨e⟩ ↦ not_isChordalSignedBigraph_Fstar3 (e.isChordalSignedBigraph hG),
      fun ⟨e⟩ ↦ not_isChordalSignedBigraph_Fstar4 (e.isChordalSignedBigraph hG),
      fun ⟨e⟩ ↦ not_isChordalSignedBigraph_FstarStar4 (e.isChordalSignedBigraph hG)⟩
  · rintro ⟨hf1, hf2, hf3, hf4, hf4s⟩
    refine (isChordalSignedBigraph_iff_of_isCompleteBetween hXY huniv hcomp).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact fun h ↦ hf1 (isInducedSubgraph_Fstar1_of_containsTemplate h)
    · exact fun h ↦ (isInducedSubgraph_of_containsTemplate_F2 h).elim hf1 hf2
    · exact fun h ↦ (isInducedSubgraph_of_containsTemplate_F3 h).elim hf1 (fun h' ↦ h'.elim hf2 hf3)
    · exact fun h ↦ (isInducedSubgraph_of_containsTemplate_F4 h).elim hf1
        (fun h' ↦ h'.elim hf2 (fun h'' ↦ h''.elim hf4 hf4s))

/-- Specialization of `isChordalSignedBigraph_iff_minForb_of_isCompleteBetween` to signed graphs
whose underlying simple graph is `completeBipartiteGraph α β`. -/
theorem isChordalSignedBigraph_iff_minForb_of_toSimpleGraph_eq_completeBipartiteGraph
    {α β : Type*} [Finite α] [Finite β] {G : SignedSimpleGraph (α ⊕ β)}
    (hG : G.toSimpleGraph = completeBipartiteGraph α β) :
    G.IsChordalSignedBigraph ↔
      ¬ Fstar1.IsInducedSubgraph G ∧ ¬ Fstar2.IsInducedSubgraph G ∧
      ¬ Fstar3.IsInducedSubgraph G ∧ ¬ Fstar4.IsInducedSubgraph G ∧
      ¬ FstarStar4.IsInducedSubgraph G :=
  isChordalSignedBigraph_iff_minForb_of_isCompleteBetween
    (by rw [isSignedBigraphWith_iff, hG]
        exact SimpleGraph.IsBipartiteWith.completeBipartiteGraph α β)
    (by ext z; cases z <;> simp)
    (by rw [hG]; exact SimpleGraph.IsCompleteBetween.completeBipartiteGraph α β)

end MinimalCompleteForbidden

end Papers.arxiv_2512_14886
