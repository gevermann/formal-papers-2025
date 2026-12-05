module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran, "Generalized
   Zykov's Theorem", arXiv:2512.02958 (v3), https://arxiv.org/abs/2512.02958v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02958.MaclaurinMultipartite
public import Papers.arxiv_2512_02958.TransferMethod

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Weighted Extremal Characterization Engine on the Standard Simplex

This module develops the general inductive extremal graph characterization for `weightedPhi` on
`Convexity.StdSimplex`, showing that under local uniformity and maximality of clique-support
minimizers, the support of any global minimizer induces a complete multipartite subgraph with
uniform total part weights, and hence barycenter optimality forces `G` to be regular complete
multipartite.

## Main declarations

- `minimalSupport_of_isMinOn_weightedPhi_of_isClique`
- `isCompleteMultipartite_induce_support_of_isMinOn_weightedPhi`
- `isRegularCompleteMultipartite_of_barycenter_isMinOn_weightedPhi`

## Source correspondence

- `main.tex:293-347` (`auxlemma`, `mainlemma2`): abstracted and unified engine underlying the
  extremal-support induction for `phi`, Kirsch–Nir's `weightedPhi`, and Bradač's edge-localized
  equality characterizations (with `U : Set V` tracking the support domain `t ≤ c(v)`).
-/

public section

namespace Papers.arxiv_2512_02958

open Finset

/-! ### 1. General Extremal Engine for `weightedPhi` -/

section WeightedExtremalEngine

variable {V : Type*}

private abbrev nonAdjPart (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    Finset V := S.filter (fun v ↦ ¬ G.Adj u v)

private abbrev nonAdjParts [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Finset V) := S.image (nonAdjPart G S)

private lemma isCompleteMultipartite_induce_iff (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).IsCompleteMultipartite ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w :=
  ⟨fun h u hu v hv w hw ↦ h.trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩,
    fun h ↦ ⟨fun u v w ↦ h u.1 u.2 v.1 v.2 w.1 w.2⟩⟩

private lemma mem_nonAdjPart {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    {u : V} (hu : u ∈ S) : u ∈ nonAdjPart G S u :=
  Finset.mem_filter.mpr ⟨hu, G.loopless.irrefl u⟩

private lemma nonAdjPart_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hmp : (G.induce (S : Set V)).IsCompleteMultipartite) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    nonAdjPart G S u = nonAdjPart G S v ↔ ¬ G.Adj u v := by
  have htr := (isCompleteMultipartite_induce_iff G S).mp hmp
  refine ⟨fun heq ↦ ?_, fun huv ↦ ?_⟩
  · have hv_mem : v ∈ nonAdjPart G S u := by rw [heq]; exact mem_nonAdjPart hv
    exact (Finset.mem_filter.mp hv_mem).2
  · ext w; simp only [nonAdjPart, Finset.mem_filter, and_congr_right_iff]
    exact fun hw ↦ ⟨fun huw ↦ htr v hv u hu w hw (fun h ↦ huv h.symm) huw,
      fun hvw ↦ htr u hu v hv w hw huv hvw⟩

private lemma disjoint_nonAdjParts {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hmp : (G.induce (S : Set V)).IsCompleteMultipartite) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hne : nonAdjPart G S u ≠ nonAdjPart G S v) :
    Disjoint (nonAdjPart G S u) (nonAdjPart G S v) := by
  rw [Finset.disjoint_left]; intro w hwu hwv; obtain ⟨hw, huw⟩ := Finset.mem_filter.mp hwu
  exact hne ((nonAdjPart_eq_iff hmp hu hv).mpr ((isCompleteMultipartite_induce_iff G S).mp hmp
    u hu w hw v hv huw fun h ↦ (Finset.mem_filter.mp hwv).2 h.symm))

private lemma isIndepSet_nonAdjPart {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hmp : (G.induce (S : Set V)).IsCompleteMultipartite) {u : V} (hu : u ∈ S) :
    G.IsIndepSet (nonAdjPart G S u : Set V) := fun x hx y hy _ ↦ by
  obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp hx; obtain ⟨hyS, huy⟩ := Finset.mem_filter.mp hy
  exact (isCompleteMultipartite_induce_iff G S).mp hmp x hxS u hu y hyS (fun h ↦ hux h.symm) huy

private lemma biUnion_nonAdjParts [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : (nonAdjParts G S).biUnion id = S := by
  ext v; simp only [nonAdjParts, nonAdjPart, Finset.mem_biUnion, Finset.mem_image, id_eq]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hv⟩ ↦ (Finset.mem_filter.mp hv).1,
    fun hv ↦ ⟨_, ⟨v, hv, rfl⟩, mem_nonAdjPart hv⟩⟩

private lemma sum_nonAdjParts [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hmp : (G.induce (S : Set V)).IsCompleteMultipartite) (f : V → ℝ) :
    ∑ P ∈ nonAdjParts G S, ∑ v ∈ P, f v = ∑ v ∈ S, f v := by
  have hdisj : (nonAdjParts G S : Set (Finset V)).PairwiseDisjoint id := fun _ hP₁ _ hP₂ hne ↦ by
    rcases Finset.mem_image.mp hP₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hP₂ with ⟨u₂, hu₂, rfl⟩
    exact disjoint_nonAdjParts hmp hu₁ hu₂ hne
  conv_rhs => rw [← biUnion_nonAdjParts G S]
  rw [Finset.sum_biUnion hdisj]; rfl

private lemma isClique_image_transversal [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hmp : (G.induce (S : Set V)).IsCompleteMultipartite) (g : Finset V → V)
    (hg : ∀ P ∈ nonAdjParts G S, g P ∈ P) :
    (nonAdjParts G S).image g ⊆ S ∧ ((nonAdjParts G S).image g).card = (nonAdjParts G S).card ∧
      G.IsClique (((nonAdjParts G S).image g : Finset V) : Set V) := by
  have hsub : (nonAdjParts G S).image g ⊆ S := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.mp hP with ⟨_, _, rfl⟩
    exact (Finset.mem_filter.mp (hg _ hP)).1
  have hinj : Set.InjOn g (nonAdjParts G S : Set (Finset V)) := fun P₁ hP₁ P₂ hP₂ heq ↦
    by_contra fun hne ↦ by
      rcases Finset.mem_image.mp hP₁ with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hP₂ with ⟨u₂, hu₂, rfl⟩
      exact Finset.disjoint_left.mp (disjoint_nonAdjParts hmp hu₁ hu₂ hne) (hg _ hP₁)
        (heq ▸ hg _ hP₂)
  refine ⟨hsub, Finset.card_image_of_injOn hinj, fun x hx y hy hxy ↦ ?_⟩
  rcases Finset.mem_image.mp hx with ⟨P₁, hP₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨P₂, hP₂, rfl⟩
  have hPne : P₁ ≠ P₂ := fun h ↦ hxy (congrArg g h)
  rcases Finset.mem_image.mp hP₁ with ⟨u₁, hu₁, rfl⟩
  rcases Finset.mem_image.mp hP₂ with ⟨u₂, hu₂, rfl⟩
  obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp (hg _ hP₁)
  obtain ⟨hyS, huy⟩ := Finset.mem_filter.mp (hg _ hP₂)
  have hPx := (nonAdjPart_eq_iff hmp hxS hu₁).mpr fun h ↦ hux h.symm
  have hPy := (nonAdjPart_eq_iff hmp hyS hu₂).mpr fun h ↦ huy h.symm
  exact by_contra fun hna ↦
    hPne (hPx.symm.trans (((nonAdjPart_eq_iff hmp hxS hyS).mpr hna).trans hPy))

private lemma card_nonAdjParts_eq_cliqueNum [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hmp : (G.induce (S : Set V)).IsCompleteMultipartite) :
    (nonAdjParts G S).card = (G.induce (S : Set V)).cliqueNum := by
  apply le_antisymm
  · rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, _⟩
    · simp only [nonAdjParts, Finset.image_empty, Finset.card_empty]; exact Nat.zero_le _
    · classical
      let g : Finset V → V := fun P ↦ if h : P.Nonempty then h.choose else u₀
      have hg : ∀ P ∈ nonAdjParts G S, g P ∈ P := fun P hP ↦ by
        rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
        have hne : (nonAdjPart G S u).Nonempty := ⟨u, mem_nonAdjPart hu⟩
        simpa [g, hne] using hne.choose_spec
      obtain ⟨hsub, hcard, hcl⟩ := isClique_image_transversal hmp g hg
      let T : Finset (S : Set V) := ((nonAdjParts G S).image g).subtype (· ∈ (S : Set V))
      have hmap : T.map (Function.Embedding.subtype _) = (nonAdjParts G S).image g := by
        ext v; simp only [T, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
        exact ⟨by rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ha, fun hv ↦ ⟨⟨v, hsub hv⟩, hv, rfl⟩⟩
      have hTn : (G.induce (S : Set V)).IsNClique (nonAdjParts G S).card T :=
        (SimpleGraph.isNClique_induce_iff (S : Set V) T _).mpr (by rw [hmap]; exact ⟨hcl, hcard⟩)
      exact hTn.card_eq ▸ hTn.isClique.card_le_cliqueNum
  · obtain ⟨K', hK'⟩ := (G.induce (S : Set V)).exists_isNClique_cliqueNum
    have hK := (SimpleGraph.isNClique_induce_iff (S : Set V) K' _).mp hK'
    let K := K'.map (Function.Embedding.subtype _)
    have hKS : K ⊆ S := fun v hv ↦ by
      rcases Finset.mem_map.mp hv with ⟨⟨a, ha⟩, _, rfl⟩; exact ha
    have hinj : Set.InjOn (nonAdjPart G S) (K : Set V) := fun x hx y hy heq ↦
      by_contra fun hne ↦ ((nonAdjPart_eq_iff hmp (hKS hx) (hKS hy)).mp heq) (hK.isClique hx hy hne)
    calc (G.induce (S : Set V)).cliqueNum = K.card := hK.card_eq.symm
      _ = (K.image (nonAdjPart G S)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (nonAdjParts G S).card := Finset.card_le_card (Finset.image_subset_image hKS)

private lemma collapseIndepSet_support_eq [DecidableEq V] (x : Convexity.StdSimplex ℝ V)
    {P : Finset V} (hP : P ⊆ x.weights.support) {i : V} (hi : i ∈ P) :
    (collapseIndepSet x P i hi).weights.support = insert i (x.weights.support \ P) := by
  ext v; simp only [Finsupp.mem_support_iff, ne_eq, collapseIndepSet_weights_apply,
    Finset.mem_insert, Finset.mem_sdiff]
  by_cases hvi : v = i
  · subst hvi; simp [(lt_of_lt_of_le ((mem_support_iff_pos x v).mp (hP hi))
      (Finset.single_le_sum (fun u _ ↦ x.weights_nonneg u) hi)).ne']
  · by_cases hvP : v ∈ P <;> simp [hvi, hvP]

private lemma exists_collapse_nonAdjParts_isMinOn_weightedPhi [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (a : V → ℝ) (b : Finset V → ℝ) {y : Convexity.StdSimplex ℝ V}
    (hy : IsMinOn (weightedPhi G t a b) Set.univ y)
    (hmp : (G.induce (y.weights.support : Set V)).IsCompleteMultipartite)
    (g : Finset V → V) (hg : ∀ P ∈ nonAdjParts G y.weights.support, g P ∈ P) :
    ∃ yStar : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ yStar ∧
      yStar.weights.support = (nonAdjParts G y.weights.support).image g ∧
      G.IsClique (yStar.weights.support : Set V) := by
  let Sy := y.weights.support
  have hstep : ∀ ℱ : Finset (Finset V), ℱ ⊆ nonAdjParts G Sy →
      ∃ w : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ w ∧
        w.weights.support = (Sy \ ℱ.biUnion id) ∪ ℱ.image g := by
    intro ℱ; induction ℱ using Finset.induction_on with
    | empty => intro _; exact ⟨y, hy, by simp [Sy]⟩
    | @insert P ℱ hPnot ih =>
      intro hℱsub
      have hP_mem := hℱsub (Finset.mem_insert_self P ℱ)
      have hℱ_sub' := (Finset.subset_insert P ℱ).trans hℱsub
      obtain ⟨w, hw_min, hw_supp⟩ := ih hℱ_sub'
      have hP_sub_Sy : P ⊆ Sy := by
        rcases Finset.mem_image.mp hP_mem with ⟨_, _, rfl⟩; exact Finset.filter_subset _ _
      have hP_disj : ∀ Q ∈ ℱ, Disjoint P Q := fun Q hQ ↦ by
        rcases Finset.mem_image.mp hP_mem with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp (hℱ_sub' hQ) with ⟨u₂, hu₂, rfl⟩
        exact disjoint_nonAdjParts hmp hu₁ hu₂ (fun h ↦ hPnot (h ▸ hQ))
      have hP_supp : P ⊆ w.weights.support := fun v hv ↦ by
        rw [hw_supp]; apply Finset.mem_union_left; rw [Finset.mem_sdiff, Finset.mem_biUnion]
        exact ⟨hP_sub_Sy hv, fun ⟨Q, hQ, hvQ⟩ ↦ Finset.disjoint_left.mp (hP_disj Q hQ) hv hvQ⟩
      have hP_ind : G.IsIndepSet (P : Set V) := by
        rcases Finset.mem_image.mp hP_mem with ⟨u, hu, rfl⟩; exact isIndepSet_nonAdjPart hmp hu
      refine ⟨collapseIndepSet w P (g P) (hg P hP_mem),
        isMinOn_weightedPhi_collapseIndepSet G ht a b hw_min hP_supp hP_ind (hg P hP_mem), ?_⟩
      rw [collapseIndepSet_support_eq w hP_supp (hg P hP_mem), hw_supp]; ext v
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, id_eq]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨(⟨hvSy, hnotℱ⟩ | ⟨Q, hQ, rfl⟩), hvP⟩)
        · exact Or.inr ⟨P, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨hvSy, fun ⟨Q, hQ, hvQ⟩ ↦
            hQ.elim (fun h ↦ hvP (h ▸ hvQ)) (fun h ↦ hnotℱ ⟨Q, h, hvQ⟩)⟩
        · exact Or.inr ⟨Q, Or.inr hQ, rfl⟩
      · rintro (⟨hvSy, hnot⟩ | ⟨Q, rfl | hQ, rfl⟩)
        · exact Or.inr ⟨Or.inl ⟨hvSy, fun ⟨Q, hQ, hvQ⟩ ↦ hnot ⟨Q, Or.inr hQ, hvQ⟩⟩,
            fun hvP ↦ hnot ⟨P, Or.inl rfl, hvP⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inr ⟨Q, hQ, rfl⟩,
            fun hvP ↦ Finset.disjoint_left.mp (hP_disj Q hQ) hvP (hg Q (hℱ_sub' hQ))⟩
  obtain ⟨yStar, hyStar_min, hyStar_supp⟩ := hstep (nonAdjParts G Sy) Finset.Subset.rfl
  rw [biUnion_nonAdjParts G Sy, Finset.sdiff_self, Finset.empty_union] at hyStar_supp
  exact ⟨yStar, hyStar_min, hyStar_supp, hyStar_supp ▸ (isClique_image_transversal hmp g hg).2.2⟩

/-- Any minimizer of `weightedPhi` whose support lies in `U` and induces a clique has
inclusion-minimal support among all global minimizers, whenever every clique-support minimizer in
`U` cannot be extended to a larger clique by an outside vertex. -/
theorem minimalSupport_of_isMinOn_weightedPhi_of_isClique [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (U : Set V)
    (hmax : ∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      (y.weights.support : Set V) ⊆ U → G.IsClique (y.weights.support : Set V) →
      ∀ w : V, w ∉ y.weights.support → ¬ ∀ v ∈ y.weights.support, G.Adj w v)
    {z : Convexity.StdSimplex ℝ V} (hzU : (z.weights.support : Set V) ⊆ U)
    (hcl : G.IsClique (z.weights.support : Set V))
    {z' : Convexity.StdSimplex ℝ V} (hz' : IsMinOn (weightedPhi G t a b) Set.univ z')
    (hsub : z'.weights.support ⊆ z.weights.support) :
    z'.weights.support = z.weights.support := by
  by_contra hne
  obtain ⟨w, hwz, hwz'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  exact hmax z' hz' ((Finset.coe_subset.mpr hsub).trans hzU)
    (hcl.subset (Finset.coe_subset.mpr hsub)) w hwz' fun v hv ↦
    hcl hwz (hsub hv) (fun h ↦ hwz' (h ▸ hv))

/-- For any global minimizer `z` of `weightedPhi` with support in `U`, the subgraph induced on
`z.weights.support` is complete multipartite with equal weight `(ω_z)⁻¹` on every part, provided
clique-support minimizers in `U` are uniform of size at least `2` and locally maximal. -/
theorem isCompleteMultipartite_induce_support_of_isMinOn_weightedPhi [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (a : V → ℝ) (b : Finset V → ℝ) (U : Set V)
    (hunif : ∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      (y.weights.support : Set V) ⊆ U → G.IsClique (y.weights.support : Set V) →
      2 ≤ y.weights.support.card ∧
        ∀ v ∈ y.weights.support, y.weights v = (y.weights.support.card : ℝ)⁻¹)
    (hmax : ∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      (y.weights.support : Set V) ⊆ U → G.IsClique (y.weights.support : Set V) →
      ∀ w : V, w ∉ y.weights.support → ¬ ∀ v ∈ y.weights.support, G.Adj w v)
    {z : Convexity.StdSimplex ℝ V} (hz : IsMinOn (weightedPhi G t a b) Set.univ z)
    (hzU : (z.weights.support : Set V) ⊆ U) :
    (G.induce (z.weights.support : Set V)).IsCompleteMultipartite ∧
      (z.weights.support.image (fun u ↦ z.weights.support.filter (fun v ↦ ¬ G.Adj u v))).card =
        (G.induce (z.weights.support : Set V)).cliqueNum ∧
      ∀ u ∈ z.weights.support,
        ∑ v ∈ z.weights.support.filter (fun v ↦ ¬ G.Adj u v), z.weights v =
          ((G.induce (z.weights.support : Set V)).cliqueNum : ℝ)⁻¹ := by
  suffices hmain : ∀ n : ℕ, ∀ z : Convexity.StdSimplex ℝ V, z.weights.support.card = n →
      IsMinOn (weightedPhi G t a b) Set.univ z → (z.weights.support : Set V) ⊆ U →
      (G.induce (z.weights.support : Set V)).IsCompleteMultipartite ∧
        ∀ u ∈ z.weights.support, ∑ v ∈ nonAdjPart G z.weights.support u, z.weights v =
          ((G.induce (z.weights.support : Set V)).cliqueNum : ℝ)⁻¹ by
    obtain ⟨hmp, hsum⟩ := hmain z.weights.support.card z rfl hz hzU
    exact ⟨hmp, card_nonAdjParts_eq_cliqueNum hmp, hsum⟩
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hcard hz hzU
    let S := z.weights.support
    by_cases hcl : G.IsClique (S : Set V)
    · obtain ⟨_, hzu⟩ := hunif z hz hzU hcl
      have hmp : (G.induce (S : Set V)).IsCompleteMultipartite := by
        rw [isCompleteMultipartite_induce_iff]; intro u hu v hv w hw huv hvw
        obtain rfl : u = v := by_contra fun hne ↦ huv (hcl hu hv hne)
        obtain rfl : u = w := by_contra fun hne ↦ hvw (hcl hu hw hne)
        exact G.loopless.irrefl u
      have hpart_s : ∀ u ∈ S, nonAdjPart G S u = {u} := fun u hu ↦ by
        ext v; simp only [nonAdjPart, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hv, huv⟩ ↦ by_contra fun hne ↦ huv (hcl hu hv (Ne.symm hne)), ?_⟩
        rintro rfl; exact ⟨hu, G.loopless.irrefl v⟩
      have hω : (G.induce (S : Set V)).cliqueNum = S.card := by
        rw [← card_nonAdjParts_eq_cliqueNum hmp,
          show nonAdjParts G S = S.image singleton from Finset.image_congr hpart_s,
          Finset.card_image_of_injective _ Finset.singleton_injective]
      exact ⟨hmp, fun u hu ↦ by rw [hpart_s u hu, Finset.sum_singleton, hzu u hu, hω]⟩
    · have ⟨i, hi, j, hj, hij, hadj⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ G.Adj i j := by
        by_contra! hall; exact hcl fun i hi j hj hij ↦ hall i hi j hj hij
      let y := transfer z i j (z.weights j) (z.weights_nonneg j) le_rfl
      let y' := transfer z j i (z.weights i) (z.weights_nonneg i) le_rfl
      let Sy := S.erase j
      let Sy' := S.erase i
      have hy_min := isMinOn_weightedPhi_transfer_left G ht a b hz hi hj hadj
      have hy'_min := isMinOn_weightedPhi_transfer_right G ht a b hz hi hj hadj
      have hy_supp : y.weights.support = Sy := transfer_support_eq_erase hij hi
      have hy'_supp : y'.weights.support = Sy' := transfer_support_eq_erase hij.symm hj
      have hy_U : (Sy : Set V) ⊆ U := (Finset.coe_subset.mpr (Finset.erase_subset j S)).trans hzU
      have hy'_U : (Sy' : Set V) ⊆ U := (Finset.coe_subset.mpr (Finset.erase_subset i S)).trans hzU
      have hy_ih := ih Sy.card (hcard ▸ Finset.card_erase_lt_of_mem hj) y
        (congrArg Finset.card hy_supp) hy_min (hy_supp ▸ hy_U)
      rw [hy_supp] at hy_ih; obtain ⟨hmp_y, hsum_y⟩ := hy_ih
      have hy'_ih := ih Sy'.card (hcard ▸ Finset.card_erase_lt_of_mem hi) y'
        (congrArg Finset.card hy'_supp) hy'_min (hy'_supp ▸ hy'_U)
      rw [hy'_supp] at hy'_ih; obtain ⟨hmp_y', hsum_y'⟩ := hy'_ih
      let P₁ := nonAdjPart G Sy i
      have hi_Sy : i ∈ Sy := Finset.mem_erase.mpr ⟨hij, hi⟩
      have hj_Sy' : j ∈ Sy' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      -- Claim 1: Some part of Sy has no neighbors of j.
      have hclaim1 : ∃ P ∈ nonAdjParts G Sy, ∀ v ∈ P, ¬ G.Adj j v := by
        by_contra! hall
        let g : Finset V → V := fun P ↦ if h : ∃ v ∈ P, G.Adj j v then h.choose else j
        have hg_mem : ∀ P ∈ nonAdjParts G Sy, g P ∈ P := fun P hP ↦ by
          simpa [g, hall P hP] using (hall P hP).choose_spec.1
        have hg_adj : ∀ P ∈ nonAdjParts G Sy, G.Adj j (g P) := fun P hP ↦ by
          simpa [g, hall P hP] using (hall P hP).choose_spec.2
        obtain ⟨yStar, hyStar_min, hyStar_supp, hyStar_cl⟩ :=
          exists_collapse_nonAdjParts_isMinOn_weightedPhi G ht a b hy_min (hy_supp ▸ hmp_y) g
            (hy_supp ▸ hg_mem)
        rw [hy_supp] at hyStar_supp
        have hyStar_sub : yStar.weights.support ⊆ Sy :=
          hyStar_supp ▸ (isClique_image_transversal hmp_y g hg_mem).1
        refine hmax yStar hyStar_min ((Finset.coe_subset.mpr hyStar_sub).trans hy_U) hyStar_cl j
          (fun hjS ↦ Finset.notMem_erase j S (hyStar_sub hjS)) fun v hv ↦ ?_
        rcases Finset.mem_image.mp (hyStar_supp ▸ hv) with ⟨P, hP, rfl⟩; exact hg_adj P hP
      -- Claim 2: Every part P ≠ P₁ of Sy contains a neighbor of j.
      have hclaim2 : ∀ P ∈ nonAdjParts G Sy, P ≠ P₁ → ∃ v ∈ P, G.Adj j v := by
        intro Pk hPk hPk_ne; by_contra! hPk_noAdj
        rcases Finset.mem_image.mp hPk with ⟨uk, huk, rfl⟩
        have hi_not_Pk : i ∉ nonAdjPart G Sy uk := Finset.disjoint_left.mp
          (disjoint_nonAdjParts hmp_y hi_Sy huk hPk_ne.symm) (mem_nonAdjPart hi_Sy)
        have hj_not_Pk : j ∉ nonAdjPart G Sy uk :=
          fun h ↦ Finset.notMem_erase j S (Finset.mem_filter.mp h).1
        have hPk_sub : insert j (nonAdjPart G Sy uk) ⊆ nonAdjPart G Sy' j := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hvPk
          · exact mem_nonAdjPart hj_Sy'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hi_not_Pk (h ▸ hvPk),
              Finset.erase_subset j S (Finset.mem_filter.mp hvPk).1⟩, hPk_noAdj v hvPk⟩
        have hy'_eq_y : ∀ v ∈ nonAdjPart G Sy uk, y'.weights v = y.weights v := fun v hvPk ↦ by
          have hvi : v ≠ i := fun h ↦ hi_not_Pk (h ▸ hvPk)
          have hvj : v ≠ j := fun h ↦ hj_not_Pk (h ▸ hvPk)
          dsimp only [y, y']
          rw [transfer_weights_apply, transfer_weights_apply, ite_eq_right hvj.symm,
            ite_eq_right hvi.symm, ite_eq_right hvi.symm, ite_eq_right hvj.symm]
        have hy'j_pos : 0 < y'.weights j := by
          have hzi := (mem_support_iff_pos z i).mp hi; have hzj := (mem_support_iff_pos z j).mp hj
          dsimp only [y']; rw [transfer_weights_apply, ite_eq_left rfl, ite_eq_right hij]; linarith
        have hpartj_gt : ((G.induce (Sy : Set V)).cliqueNum : ℝ)⁻¹ <
            ((G.induce (Sy' : Set V)).cliqueNum : ℝ)⁻¹ := by
          rw [← hsum_y uk huk, ← hsum_y' j hj_Sy']
          have hle :=
            Finset.sum_le_sum_of_subset_of_nonneg hPk_sub (fun v _ _ ↦ y'.weights_nonneg v)
          rw [Finset.sum_insert hj_not_Pk, Finset.sum_congr rfl hy'_eq_y] at hle; linarith
        by_cases h1part : nonAdjPart G Sy' j = Sy'
        · have hSy'_ind : G.IsIndepSet (Sy' : Set V) := h1part ▸ isIndepSet_nonAdjPart hmp_y' hj_Sy'
          let w := collapseIndepSet y' Sy' j hj_Sy'
          have hw_min := isMinOn_weightedPhi_collapseIndepSet G ht a b hy'_min
            (hy'_supp ▸ Finset.Subset.rfl) hSy'_ind hj_Sy'
          have hw_supp : w.weights.support = {j} := by
            rw [collapseIndepSet_support_eq y' (hy'_supp ▸ Finset.Subset.rfl) hj_Sy', hy'_supp,
              Finset.sdiff_self]; rfl
          have hw_card := (hunif w hw_min (by simp [hw_supp, hzU hj]) (by simp [hw_supp])).1
          rw [hw_supp, Finset.card_singleton] at hw_card; omega
        · obtain ⟨ut, hut_Sy', hut_not⟩ := Finset.not_subset.mp fun hsub ↦
            h1part (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub)
          have hj_adj_ut : G.Adj j ut :=
            by_contra fun hna ↦ hut_not (Finset.mem_filter.mpr ⟨hut_Sy', hna⟩)
          have hut_Sy : ut ∈ Sy := Finset.mem_erase.mpr
            ⟨(G.ne_of_adj hj_adj_ut).symm, Finset.erase_subset i S hut_Sy'⟩
          have hsub_ut : nonAdjPart G Sy' ut ⊆ nonAdjPart G Sy ut := fun v hv ↦ by
            obtain ⟨hv_Sy', hna⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨fun h ↦ hna (h ▸ hj_adj_ut.symm), Finset.erase_subset i S hv_Sy'⟩, hna⟩
          have heq_ut : ∀ v ∈ nonAdjPart G Sy' ut, y'.weights v = y.weights v := fun v hv ↦ by
            obtain ⟨hv_Sy', hna⟩ := Finset.mem_filter.mp hv
            have hvi : v ≠ i := (Finset.mem_erase.mp hv_Sy').1
            have hvj : v ≠ j := fun h ↦ hna (h ▸ hj_adj_ut.symm)
            dsimp only [y, y']
            rw [transfer_weights_apply, transfer_weights_apply, ite_eq_right hvj.symm,
              ite_eq_right hvi.symm, ite_eq_right hvi.symm, ite_eq_right hvj.symm]
          have hle_ut : ((G.induce (Sy' : Set V)).cliqueNum : ℝ)⁻¹ ≤
              ((G.induce (Sy : Set V)).cliqueNum : ℝ)⁻¹ := by
            rw [← hsum_y' ut hut_Sy', ← hsum_y ut hut_Sy, Finset.sum_congr rfl heq_ut]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ut (fun v _ _ ↦ y.weights_nonneg v)
          linarith
      -- Deduce N(j) ∩ P₁ = ∅ and Claim 3: N(j) ∩ P = P for all P ≠ P₁.
      have hj_noAdj_P₁ : ∀ v ∈ P₁, ¬ G.Adj j v := by
        obtain ⟨P, hP, hno⟩ := hclaim1
        obtain rfl : P = P₁ := by_contra fun hne ↦ by
          obtain ⟨v, hvP, hadjv⟩ := hclaim2 P hP hne; exact hno v hvP hadjv
        exact hno
      have hclaim3 : ∀ P ∈ nonAdjParts G Sy, P ≠ P₁ → ∀ v ∈ P, G.Adj j v := by
        intro P hP hP_ne vk hvk; by_contra hna_vk
        obtain ⟨uk, huk, hadj_uk⟩ := hclaim2 P hP hP_ne
        rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
        have hi_not_P : i ∉ nonAdjPart G Sy u := Finset.disjoint_left.mp
          (disjoint_nonAdjParts hmp_y hi_Sy hu hP_ne.symm) (mem_nonAdjPart hi_Sy)
        have hmem_Sy' : ∀ w ∈ nonAdjPart G Sy u, w ∈ Sy' := fun w hw ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hi_not_P (h ▸ hw), Finset.erase_subset j S (Finset.mem_filter.mp hw).1⟩
        have hna_vk_uk : ¬ G.Adj vk uk := by
          rcases eq_or_ne vk uk with rfl | hne
          · exact G.loopless.irrefl vk
          · exact isIndepSet_nonAdjPart hmp_y hu hvk huk hne
        exact ((isCompleteMultipartite_induce_iff G Sy').mp hmp_y'
          j hj_Sy' vk (hmem_Sy' vk hvk) uk (hmem_Sy' uk huk) hna_vk hna_vk_uk) hadj_uk
      have hj_iff_i : ∀ v ∈ Sy, ¬ G.Adj j v ↔ ¬ G.Adj i v := fun v hv ↦ by
        by_cases hvi : ¬ G.Adj i v
        · exact ⟨fun _ ↦ hvi, fun _ ↦ hj_noAdj_P₁ v (Finset.mem_filter.mpr ⟨hv, hvi⟩)⟩
        · have hP_ne : nonAdjPart G Sy v ≠ P₁ := fun heq ↦
            hvi fun hadj_iv ↦ ((nonAdjPart_eq_iff hmp_y hv hi_Sy).mp heq) hadj_iv.symm
          have hadjv := hclaim3 _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩) hP_ne v (mem_nonAdjPart hv)
          exact ⟨fun h ↦ (h hadjv).elim, fun h ↦ (hvi h).elim⟩
      let rep : V → V := fun u ↦ if u = j then i else u
      have hrep_mem : ∀ u ∈ S, rep u ∈ Sy := fun u hu ↦ by
        dsimp only [rep]; split_ifs with huj
        · exact hi_Sy
        · exact Finset.mem_erase.mpr ⟨huj, hu⟩
      have hrep_adj : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v ↔ ¬ G.Adj (rep u) (rep v) := fun u hu v hv ↦ by
        dsimp only [rep]; by_cases huj : u = j <;> by_cases hvj : v = j
        · rw [huj, hvj]; simp
        · rw [huj]; simp only [↓reduceIte, hvj]
          exact hj_iff_i v (Finset.mem_erase.mpr ⟨hvj, hv⟩)
        · rw [hvj]; simp only [huj, ↓reduceIte, G.adj_comm _ j, G.adj_comm _ i]
          exact hj_iff_i u (Finset.mem_erase.mpr ⟨huj, hu⟩)
        · simp [huj, hvj]
      have hmp_S : (G.induce (S : Set V)).IsCompleteMultipartite := by
        rw [isCompleteMultipartite_induce_iff]; intro u hu v hv w hw huv hvw
        rw [hrep_adj u hu w hw]
        exact (isCompleteMultipartite_induce_iff G Sy).mp hmp_y
          (rep u) (hrep_mem u hu) (rep v) (hrep_mem v hv) (rep w) (hrep_mem w hw)
          ((hrep_adj u hu v hv).mp huv) ((hrep_adj v hv w hw).mp hvw)
      have hpart_sum_eq : ∀ u ∈ S, ∑ v ∈ nonAdjPart G S u, z.weights v =
          ((G.induce (Sy : Set V)).cliqueNum : ℝ)⁻¹ := fun u hu ↦ by
        by_cases hiu : ¬ G.Adj i u
        · have hpart_eq_i := (nonAdjPart_eq_iff hmp_S hu hi).mpr (fun h ↦ hiu h.symm)
          have hpart_i_eq : nonAdjPart G S i = insert j P₁ := by
            ext v; simp only [P₁, Sy, nonAdjPart, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_erase]
            refine ⟨fun ⟨hvS, hiv⟩ ↦ (eq_or_ne v j).imp id fun hvj ↦ ⟨⟨hvj, hvS⟩, hiv⟩, ?_⟩
            rintro (rfl | ⟨⟨_, hvS⟩, hiv⟩)
            · exact ⟨hj, hadj⟩
            · exact ⟨hvS, hiv⟩
          have hj_not_P₁ : j ∉ P₁ := fun h ↦ Finset.notMem_erase j S (Finset.mem_filter.mp h).1
          have hi_P₁ : i ∈ P₁ := mem_nonAdjPart hi_Sy
          rw [hpart_eq_i, hpart_i_eq, Finset.sum_insert hj_not_P₁,
            ← Finset.add_sum_erase P₁ z.weights hi_P₁, ← hsum_y i hi_Sy,
            ← Finset.add_sum_erase P₁ y.weights hi_P₁]
          have hyi_eq : y.weights i = z.weights i + z.weights j := by
            dsimp only [y]
            rw [transfer_weights_apply, ite_eq_left rfl, ite_eq_right hij.symm, sub_zero]
          have hrest : ∑ v ∈ P₁.erase i, z.weights v = ∑ v ∈ P₁.erase i, y.weights v :=
            Finset.sum_congr rfl fun v hv ↦ by
              have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
              have hvj : v ≠ j := fun h ↦ hj_not_P₁ (h ▸ (Finset.mem_erase.mp hv).2)
              dsimp only [y]
              rw [transfer_weights_apply, ite_eq_right hvi.symm, ite_eq_right hvj.symm,
                add_zero, sub_zero]
          rw [hyi_eq, hrest]; ring
        · have hu_Sy : u ∈ Sy := Finset.mem_erase.mpr ⟨fun h ↦ hiu (h ▸ hadj), hu⟩
          have hadj_uj : G.Adj u j :=
            by_contra fun hna ↦ hiu ((hj_iff_i u hu_Sy).mp fun h ↦ hna h.symm)
          have hpart_eq : nonAdjPart G S u = nonAdjPart G Sy u := by
            ext v; simp only [Sy, nonAdjPart, Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hvS, huv⟩ ↦ ⟨⟨fun h ↦ huv (h ▸ hadj_uj), hvS⟩, huv⟩,
              fun ⟨⟨_, hvS⟩, huv⟩ ↦ ⟨hvS, huv⟩⟩
          rw [hpart_eq, ← hsum_y u hu_Sy]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          obtain ⟨hvSy, huv⟩ := Finset.mem_filter.mp hv
          have hvj : v ≠ j := (Finset.mem_erase.mp hvSy).1
          have hvi : v ≠ i := fun h ↦ hiu (by subst h; exact fun hadj_iu ↦ huv hadj_iu.symm)
          dsimp only [y]
          rw [transfer_weights_apply, ite_eq_right hvi.symm, ite_eq_right hvj.symm,
            add_zero, sub_zero]
      have hω_eq : ((G.induce (Sy : Set V)).cliqueNum : ℝ)⁻¹ =
          ((G.induce (S : Set V)).cliqueNum : ℝ)⁻¹ := by
        have htot : ∑ P ∈ nonAdjParts G S, ∑ v ∈ P, z.weights v = 1 := by
          rw [sum_nonAdjParts hmp_S, show ∑ v ∈ S, z.weights v = 1 from z.total]
        have hconst : ∀ P ∈ nonAdjParts G S,
            ∑ v ∈ P, z.weights v = ((G.induce (Sy : Set V)).cliqueNum : ℝ)⁻¹ := fun P hP ↦ by
          rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩; exact hpart_sum_eq u hu
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          card_nonAdjParts_eq_cliqueNum hmp_S] at htot
        exact eq_inv_of_mul_eq_one_right htot
      exact ⟨hmp_S, fun u hu ↦ (hpart_sum_eq u hu).trans hω_eq⟩

/-- If the barycenter minimizes `weightedPhi` and every clique-support minimizer is uniform of
size at least `2` and locally maximal, then `G` is regular complete multipartite. -/
theorem isRegularCompleteMultipartite_of_barycenter_isMinOn_weightedPhi [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (a : V → ℝ) (b : Finset V → ℝ)
    (hunif : ∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      G.IsClique (y.weights.support : Set V) →
      2 ≤ y.weights.support.card ∧
        ∀ v ∈ y.weights.support, y.weights v = (y.weights.support.card : ℝ)⁻¹)
    (hmax : ∀ y : Convexity.StdSimplex ℝ V, IsMinOn (weightedPhi G t a b) Set.univ y →
      G.IsClique (y.weights.support : Set V) →
      ∀ w : V, w ∉ y.weights.support → ¬ ∀ v ∈ y.weights.support, G.Adj w v)
    (hbary : IsMinOn (weightedPhi G t a b) Set.univ Convexity.StdSimplex.barycenter) :
    IsRegularCompleteMultipartite G := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hy_supp : (Convexity.StdSimplex.barycenter (K := ℝ) (M := V)).weights.support =
      Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true, mem_support_iff_pos,
      Convexity.StdSimplex.weights_barycenter_apply]; exact inv_pos.mpr hn_pos
  obtain ⟨hmp_ind, _, hsum⟩ := isCompleteMultipartite_induce_support_of_isMinOn_weightedPhi
    G ht a b Set.univ (fun z hz _ hcl ↦ hunif z hz hcl) (fun z hz _ hcl ↦ hmax z hz hcl)
    hbary (Set.subset_univ _)
  have htr := hy_supp ▸ (isCompleteMultipartite_induce_iff G _).mp hmp_ind
  have hmp : G.IsCompleteMultipartite :=
    ⟨fun u v w ↦ htr u (Finset.mem_univ u) v (Finset.mem_univ v) w (Finset.mem_univ w)⟩
  have hpart_eval : ∀ u : V,
      ((Finset.univ.filter (fun v ↦ ¬ G.Adj u v)).card : ℝ) * (Fintype.card V : ℝ)⁻¹ =
        ((G.induce ((Finset.univ : Finset V) : Set V)).cliqueNum : ℝ)⁻¹ := fun u ↦ by
    have hu := hsum u (hy_supp.symm ▸ Finset.mem_univ u)
    rw [hy_supp] at hu
    simpa [Convexity.StdSimplex.weights_barycenter_apply] using hu
  obtain ⟨u₀⟩ := ‹Nonempty V›
  rw [isRegularCompleteMultipartite_iff]
  refine ⟨hmp, G.degree u₀, fun u ↦ ?_⟩
  have hcard_eq : (Finset.univ.filter (fun v ↦ ¬ G.Adj u v)).card =
      (Finset.univ.filter (fun v ↦ ¬ G.Adj u₀ v)).card :=
    Nat.cast_injective (mul_right_cancel₀ (inv_ne_zero hn_pos.ne')
      ((hpart_eval u).trans (hpart_eval u₀).symm))
  have hdeg : ∀ w : V, G.degree w = Fintype.card V -
      (Finset.univ.filter (fun v ↦ ¬ G.Adj w v)).card := fun w ↦ by
    have hc : (G.neighborFinset w)ᶜ = Finset.univ.filter (fun v ↦ ¬ G.Adj w v) := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    have hle := Finset.card_le_univ (G.neighborFinset w)
    have hcc := Finset.card_compl (G.neighborFinset w)
    rw [hc, SimpleGraph.card_neighborFinset_eq_degree] at hcc
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  rw [hdeg u, hdeg u₀, hcard_eq]

end WeightedExtremalEngine

end Papers.arxiv_2512_02958
