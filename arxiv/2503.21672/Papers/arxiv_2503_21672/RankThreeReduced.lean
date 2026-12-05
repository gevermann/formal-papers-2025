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

public import Papers.arxiv_2503_21672.RankThreeTrees

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Leaf-Edge Reduction of Rank-3 Hypergraphs

Reduced hypergraphs (`IsReduced`), single leaf-edge contraction/deletion steps (`ReduceStep`),
iterated reduction (`reducedHypergraph`), and Observation `\ref{obs:hypreduced}` for Section 4 of
`arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.IsReduced`, `Papers.arxiv_2503_21672.iso_isReduced_iff`
- `Papers.arxiv_2503_21672.ReduceStep`,
  `Papers.arxiv_2503_21672.areIndistinguishable_of_degree_one`,
  `Papers.arxiv_2503_21672.reduceStep_vertexSet_and_edgeSet`
- `Papers.arxiv_2503_21672.reducedHypergraph`,
  `Papers.arxiv_2503_21672.reducedHypergraph_reflTransGen_reduceStep`,
  `Papers.arxiv_2503_21672.reducedHypergraph_isReduced`,
  `Papers.arxiv_2503_21672.obs_hypreduced`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 624–640): Definition of
  reduced hypergraph / reduced hypergraph construction and Observation `\ref{obs:hypreduced}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section ReducedHypergraphs

variable {V W : Type*}

/-- A hypergraph `H` is *reduced* if it has no leaf-edge of size `3`. -/
def IsReduced (H : Hypergraph V) : Prop := ∀ e, IsLeafEdge H e → e.ncard ≠ 3

lemma isReduced_def (H : Hypergraph V) :
    IsReduced H ↔ ∀ e, IsLeafEdge H e → e.ncard ≠ 3 := by exact Iff.rfl

theorem isReduced_iff {H : Hypergraph V} :
    IsReduced H ↔ ∀ e, IsLeafEdge H e → e.ncard ≠ 3 := by exact Iff.rfl

private lemma iso_isReduced {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H)
    (hG : IsReduced G) : IsReduced H := by
  by_cases hne : V(G).Nonempty
  · obtain ⟨f, hf, rfl⟩ := exists_eq_image_of_iso φ hne
    intro g hg hc3; obtain ⟨e, he, rfl⟩ := Hypergraph.mem_edgeSet_image.mp hg.mem
    have heV := G.subset_vertexSet_of_mem_edgeSet he
    refine hG e ((isLeafEdge_def G e).mpr ⟨he, fun x hx y hy ↦ hf (heV hx.1) (heV hy.1)
      (hg.sub ?_ ?_)⟩) ((hf.mono heV).ncard_image ▸ hc3)
    · exact ⟨Set.mem_image_of_mem f hx.1, (degree_image_of_injOn hf (heV hx.1)).symm ▸ hx.2⟩
    · exact ⟨Set.mem_image_of_mem f hy.1, (degree_image_of_injOn hf (heV hy.1)).symm ▸ hy.2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    intro g hg
    have hgV : g ⊆ ∅ := fun w hw ↦ by
      have hm : (φ.toEquiv.symm ⟨w, H.mem_vertexSet_of_mem_edgeSet hg.mem hw⟩).1 ∈ (∅ : Set V) :=
        hne ▸ (φ.toEquiv.symm ⟨w, H.mem_vertexSet_of_mem_edgeSet hg.mem hw⟩).2
      exact False.elim (Set.notMem_empty _ hm)
    rw [Set.subset_empty_iff.mp hgV]; simp

theorem iso_isReduced_iff {G : Hypergraph V} {H : Hypergraph W} (φ : G.Iso H) :
    IsReduced G ↔ IsReduced H := ⟨iso_isReduced φ, iso_isReduced φ.symm⟩

/-- Single leaf-edge reduction step removing a `3`-element leaf-edge `e` and two of its degree-`1`
vertices `b ≠ c` via $H^{+b-c}$. -/
def ReduceStep (H H' : Hypergraph V) : Prop :=
  ∃ e b c, IsLeafEdge H e ∧ e.Finite ∧ e.ncard = 3 ∧
    b ∈ e ∧ c ∈ e ∧ b ≠ c ∧ H.degree b = 1 ∧ H.degree c = 1 ∧
    H' = deleteVertex (contractVertex H b) c

lemma reduceStep_def (H H' : Hypergraph V) :
    ReduceStep H H' ↔ ∃ e b c, IsLeafEdge H e ∧ e.Finite ∧ e.ncard = 3 ∧
      b ∈ e ∧ c ∈ e ∧ b ≠ c ∧ H.degree b = 1 ∧ H.degree c = 1 ∧
      H' = deleteVertex (contractVertex H b) c := by exact Iff.rfl

private lemma incEdges_eq_of_deg_one {H : Hypergraph V} {e : Set V} {v : V} (he : e ∈ E(H))
    (hv : v ∈ e) (hd : H.degree v = 1) : H.incEdges v = {e} := by
  obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp hd
  exact (Set.mem_singleton_iff.mp (hf ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he, hv⟩)) ▸ hf

theorem areIndistinguishable_of_degree_one {H : Hypergraph V} {e : Set V} {b c : V}
    (he : e ∈ E(H)) (hb : b ∈ e) (hc : c ∈ e) (hbc : b ≠ c)
    (hdb : H.degree b = 1) (hdc : H.degree c = 1) : AreIndistinguishable H b c := by
  have hinc_b := incEdges_eq_of_deg_one he hb hdb; have hinc_c := incEdges_eq_of_deg_one he hc hdc
  rw [areIndistinguishable_def]
  exact ⟨H.mem_vertexSet_of_mem_edgeSet he hb, H.mem_vertexSet_of_mem_edgeSet he hc, hbc,
    fun f hf hbf hcf ↦ False.elim (hcf ((Set.mem_singleton_iff.mp
      (hinc_b ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf, hbf⟩)) ▸ hc)),
    fun f hf hcf hbf ↦ False.elim (hbf ((Set.mem_singleton_iff.mp
      (hinc_c ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf, hcf⟩)) ▸ hb))⟩

theorem reduceStep_vertexSet_and_edgeSet {H : Hypergraph V} {e : Set V} {b c : V}
    (he : e ∈ E(H)) (hb : b ∈ e) (hc : c ∈ e) (hbc : b ≠ c)
    (hdb : H.degree b = 1) (hdc : H.degree c = 1) :
    V(deleteVertex (contractVertex H b) c) = V(H) \ {b, c} ∧
      E(deleteVertex (contractVertex H b) c) = E(H) \ {e} := by
  have hinc_b := incEdges_eq_of_deg_one he hb hdb; have hinc_c := incEdges_eq_of_deg_one he hc hdc
  refine ⟨by ext v; simp [Set.mem_sdiff, not_or, and_assoc], ?_⟩
  ext f; simp only [mem_deleteVertex_edgeSet_iff, mem_contractVertex_edgeSet_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨e₀, he₀, hfe₀⟩, hcf⟩ ↦ ?_, fun ⟨hfE, hfe⟩ ↦ ?_⟩
  · subst hfe₀
    have hne : e₀ ≠ e := fun h ↦ hcf ⟨h ▸ hc, hbc.symm⟩
    have hbe₀ : b ∉ e₀ := fun h ↦ hne (Set.mem_singleton_iff.mp
      (hinc_b ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he₀, h⟩))
    have hdiff : e₀ \ {b} = e₀ := Set.sdiff_singleton_eq_self hbe₀
    rw [hdiff]
    exact ⟨he₀, hne⟩
  · have hbf : b ∉ f := fun h ↦ hfe (Set.mem_singleton_iff.mp
      (hinc_b ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hfE, h⟩))
    have hcf : c ∉ f := fun h ↦ hfe (Set.mem_singleton_iff.mp
      (hinc_c ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hfE, h⟩))
    exact ⟨⟨f, hfE, Set.sdiff_singleton_eq_self hbf⟩, hcf⟩

private lemma reduceStep_props {H H' : Hypergraph V} (hs : ReduceStep H H') :
    ∃ e b c, IsLeafEdge H e ∧ e.Finite ∧ e.ncard = 3 ∧ b ∈ e ∧ c ∈ e ∧ b ≠ c ∧
      H.incEdges b = {e} ∧ H.incEdges c = {e} ∧ V(H') = V(H) \ {b, c} ∧ E(H') = E(H) \ {e} ∧
      H = addTreeEdge H' e ∧ e ∉ E(H') ∧ (e ∩ V(H')).ncard = 1 := by
  rcases hs with ⟨e, b, c, hleaf, hef, he3, hb, hc, hbc, hdb, hdc, rfl⟩
  have he := hleaf.mem; have hsets := reduceStep_vertexSet_and_edgeSet he hb hc hbc hdb hdc
  have heV := H.subset_vertexSet_of_mem_edgeSet he
  have hbc_sub : ({b, c} : Set V) ⊆ e := Set.insert_subset hb (Set.singleton_subset_iff.mpr hc)
  have hinter : e ∩ (V(H) \ {b, c}) = e \ {b, c} := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, heV h1, h2⟩⟩
  refine ⟨e, b, c, hleaf, hef, he3, hb, hc, hbc, incEdges_eq_of_deg_one he hb hdb,
    incEdges_eq_of_deg_one he hc hdc, hsets.1, hsets.2, ?_, fun h ↦ (hsets.2 ▸ h).2 rfl, ?_⟩
  · refine Hypergraph.ext ?_ ?_
    · ext z; simp only [addTreeEdge_vertexSet, hsets.1, Set.mem_union, Set.mem_sdiff]
      refine ⟨fun hz ↦ ?_, fun h ↦ h.elim (fun hz ↦ hz.1) fun hze ↦ heV hze⟩
      by_cases hzb : z ∈ ({b, c} : Set V)
      · exact Or.inr (hbc_sub hzb)
      · exact Or.inl ⟨hz, hzb⟩
    · ext f; simp only [addTreeEdge_edgeSet, hsets.2, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      exact ⟨fun hf ↦ if hfe : f = e then Or.inl hfe else Or.inr ⟨hf, hfe⟩,
        fun h ↦ h.elim (fun hf ↦ hf ▸ he) And.left⟩
  · rw [hsets.1, hinter, Set.ncard_sdiff hbc_sub, he3, Set.ncard_pair hbc]

private noncomputable def reduceOnce (H : Hypergraph V) : Hypergraph V :=
  @dite _ (∃ H', ReduceStep H H') (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ H)

private lemma reduceOnce_eq_choose {H : Hypergraph V} (h : ∃ H', ReduceStep H H') :
    reduceOnce H = h.choose := by
  classical
  dsimp only [reduceOnce]
  split_ifs; rfl

private lemma reduceOnce_eq_self {H : Hypergraph V} (h : ¬ ∃ H', ReduceStep H H') :
    reduceOnce H = H := by
  classical
  dsimp only [reduceOnce]
  split_ifs; rfl

/-- Iterated leaf-edge reduction of a hypergraph `H`. -/
noncomputable def reducedHypergraph (H : Hypergraph V) : Hypergraph V :=
  reduceOnce^[H.size] H

private lemma exists_reduceStep_of_not_isReduced {H : Hypergraph V} (hV : V(H).Finite)
    (hnr : ¬ IsReduced H) : ∃ H', ReduceStep H H' := by
  rw [isReduced_def] at hnr; push Not at hnr; obtain ⟨e, hleaf, he3⟩ := hnr
  have he := hleaf.mem; have hef := H.finite_of_mem_edgeSet hV he
  let S := {v ∈ e | 1 < H.degree v}
  have hS_fin : S.Finite := hef.subset fun _ h ↦ h.1
  have hS_le : S.ncard ≤ 1 := by
    have hsub : S.Subsingleton := hleaf.sub
    rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · simp [h0]
    · simp [hx]
  have hdiff : 1 < (e \ S).ncard := by
    rw [Set.ncard_sdiff (fun _ (h : _ ∈ S) ↦ h.1) (hs := hS_fin), he3]; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := (Set.one_lt_ncard (hs := hef.sdiff)).mp hdiff
  have hdeg1 : ∀ v ∈ e \ S, H.degree v = 1 := fun v ⟨hve, hvS⟩ ↦ by
    have hpos : 1 ≤ H.degree v := (Set.ncard_pos (H.finite_incEdges hV v)).mpr
      ⟨e, Hypergraph.mem_incEdges_iff.mpr ⟨he, hve⟩⟩
    have hle : ¬ 1 < H.degree v := fun hgt ↦ hvS ⟨hve, hgt⟩
    omega
  exact ⟨_, e, b, c, hleaf, hef, he3, hb.1, hc.1, hbc, hdeg1 b hb, hdeg1 c hc, rfl⟩

private lemma reduceOnce_iterate {H : Hypergraph V} (hV : V(H).Finite) :
    ∀ n, Relation.ReflTransGen ReduceStep H (reduceOnce^[n] H) ∧
      V(reduceOnce^[n] H).Finite ∧ (H.size ≤ n → IsReduced (reduceOnce^[n] H)) := by
  intro n; induction n generalizing H with
  | zero =>
    refine ⟨.refl, hV, fun h0 ↦ ?_⟩
    by_contra hnr; obtain ⟨H', hs⟩ := exists_reduceStep_of_not_isReduced hV hnr
    obtain ⟨e, _, _, hleaf, _⟩ := reduceStep_props hs
    have hpos := (Set.ncard_pos (H.finite_edgeSet_of_finite_vertexSet hV)).mpr ⟨e, hleaf.mem⟩
    rw [← Hypergraph.size_def] at hpos; omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hex : ∃ H', ReduceStep H H'
    · have hs : ReduceStep H (reduceOnce H) := by
        rw [reduceOnce_eq_choose hex]; exact hex.choose_spec
      obtain ⟨e, b, c, hleaf, _, _, _, _, _, _, _, hVH', hEH', _⟩ := reduceStep_props hs
      have hV' : V(reduceOnce H).Finite := hVH' ▸ hV.sdiff
      have hsize : (reduceOnce H).size + 1 = H.size := by
        have hfinE := H.finite_edgeSet_of_finite_vertexSet hV
        have hpos : 0 < E(H).ncard := (Set.ncard_pos hfinE).mpr ⟨e, hleaf.mem⟩
        rw [Hypergraph.size_def, hEH', Set.ncard_sdiff_singleton_of_mem hleaf.mem,
          Hypergraph.size_def]; omega
      obtain ⟨hrt, hVn, hred⟩ := ih hV'
      exact ⟨Relation.ReflTransGen.head hs hrt, hVn, fun hle ↦ hred (by omega)⟩
    · have hfix : reduceOnce H = H := reduceOnce_eq_self hex
      have hred : IsReduced H := by
        by_contra hnr; exact hex (exists_reduceStep_of_not_isReduced hV hnr)
      have hfix_n : ∀ k, reduceOnce^[k] H = H := fun k ↦ by
        induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk, hfix]
      rw [hfix, hfix_n n]; exact ⟨.refl, hV, fun _ ↦ hred⟩

theorem reducedHypergraph_reflTransGen_reduceStep {H : Hypergraph V} (hV : V(H).Finite) :
    Relation.ReflTransGen ReduceStep H (reducedHypergraph H) :=
  (reduceOnce_iterate hV H.size).1

theorem reducedHypergraph_isReduced {H : Hypergraph V} (hV : V(H).Finite) :
    IsReduced (reducedHypergraph H) :=
  (reduceOnce_iterate hV H.size).2.2 le_rfl

private lemma isLinearTree_isolated_or_deg_pos {T : Hypergraph V} (hT : IsLinearTree T) :
    IsIsolatedVertex T ∨ ∀ v ∈ V(T), 1 ≤ T.degree v := by
  induction hT with
  | isolated v => exact Or.inl (isIsolatedVertex_trivialOn_singleton v)
  | @addEdge T₀ f hT₀ hff hfE hnc ih =>
    refine Or.inr fun u hu ↦ ?_
    have hdeg := addTreeEdge_degree hT₀.finite_vertexSet hfE
    by_cases huf : u ∈ f; · rw [hdeg.1 u huf]; omega
    · rw [addTreeEdge_vertexSet, Set.mem_union] at hu
      have huT : u ∈ V(T₀) := hu.resolve_right huf
      rcases ih with hiso | hpos
      · obtain ⟨v, hVT₀, -⟩ := (isIsolatedVertex_def _).mp hiso
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
        have hx_mem : x ∈ f ∧ x ∈ V(T₀) := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
        have huv : u = v := Set.mem_singleton_iff.mp (hVT₀ ▸ huT)
        have hxv : x = v := Set.mem_singleton_iff.mp (hVT₀ ▸ hx_mem.2)
        exact False.elim (huf (huv ▸ hxv ▸ hx_mem.1))
      · rw [hdeg.2 u huf]; exact hpos u huT

private lemma reduceStep_isLinearTree {A B : Hypergraph V} (hA : IsLinearTree A)
    (hu : A.IsUniform 3) (hs : ReduceStep A B) : IsLinearTree B := by
  induction hA generalizing B with
  | isolated v =>
    obtain ⟨e, _, _, hleaf, _⟩ := reduceStep_props hs; exact False.elim hleaf.mem
  | @addEdge T₀ f hT₀ hff hfE hnc ih =>
    obtain ⟨e, b, c, hleaf, hef, he3, hb, hc, hbc, hinc_b, hinc_c, hVB, hEB, _⟩ :=
      reduceStep_props hs
    have hdeg := addTreeEdge_degree hT₀.finite_vertexSet hfE
    have hleaf_mem := hleaf.mem
    rw [addTreeEdge_edgeSet, Set.mem_insert_iff] at hleaf_mem
    rcases hleaf_mem with rfl | heT₀
    · rcases isLinearTree_isolated_or_deg_pos hT₀ with hiso | hpos
      · obtain ⟨v, hVT₀, hET₀⟩ := (isIsolatedVertex_def _).mp hiso
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
        have hx_mem : x ∈ e ∧ x ∈ V(T₀) := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
        obtain rfl : x = v := Set.mem_singleton_iff.mp (hVT₀ ▸ hx_mem.2)
        have hVA : V(addTreeEdge T₀ e) = e := by
          rw [addTreeEdge_vertexSet, hVT₀, Set.singleton_union, Set.insert_eq_of_mem hx_mem.1]
        have hbc_e : ({b, c} : Set V) ⊆ e := Set.insert_subset hb (Set.singleton_subset_iff.mpr hc)
        have h1 : V(B).ncard = 1 := by
          rw [hVB, hVA, Set.ncard_sdiff hbc_e, he3, Set.ncard_pair hbc]
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
        have hEB_emp : E(B) = ∅ := by simp [hEB, hET₀]
        obtain ⟨w, rfl⟩ := IsIsolatedVertex.eq_trivialOn (H := B) ((isIsolatedVertex_def B).mpr
          ⟨a, ha, hEB_emp⟩)
        exact IsLinearTree.isolated w
      · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hnc
        have hx_mem : x ∈ e ∧ x ∈ V(T₀) := (Set.mem_inter_iff _ _ _).mp (hx ▸ Set.mem_singleton x)
        have hdx : 2 ≤ (addTreeEdge T₀ e).degree x := by
          rw [hdeg.1 x hx_mem.1]; have := hpos x hx_mem.2; omega
        have hdb1 : (addTreeEdge T₀ e).degree b = 1 := by
          rw [Hypergraph.degree_def, hinc_b, Set.ncard_singleton]
        have hdc1 : (addTreeEdge T₀ e).degree c = 1 := by
          rw [Hypergraph.degree_def, hinc_c, Set.ncard_singleton]
        have hbT₀ : b ∉ V(T₀) := fun hbT ↦ by
          have : b = x := Set.mem_singleton_iff.mp (hx ▸ ⟨hb, hbT⟩); subst this; omega
        have hcT₀ : c ∉ V(T₀) := fun hcT ↦ by
          have : c = x := Set.mem_singleton_iff.mp (hx ▸ ⟨hc, hcT⟩); subst this; omega
        have hbc_e : ({b, c} : Set V) ⊆ e := Set.insert_subset hb (Set.singleton_subset_iff.mpr hc)
        have he_sub : e \ {b, c} ⊆ V(T₀) := by
          have h1 : (e \ {b, c}).ncard = 1 := by
            rw [Set.ncard_sdiff hbc_e, he3, Set.ncard_pair hbc]
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp h1
          have hx_in : x ∈ e \ {b, c} := ⟨hx_mem.1, fun h ↦ h.elim
            (fun hxb ↦ hbT₀ (hxb ▸ hx_mem.2))
            (fun hxc ↦ hcT₀ (Set.mem_singleton_iff.mp hxc ▸ hx_mem.2))⟩
          obtain rfl : x = z := Set.mem_singleton_iff.mp (hz ▸ hx_in)
          exact hz ▸ Set.singleton_subset_iff.mpr hx_mem.2
        have hBT₀ : B = T₀ := by
          ext z
          · rw [hVB, addTreeEdge_vertexSet, Set.union_sdiff_distrib]
            simp only [Set.mem_union, Set.mem_sdiff]
            exact ⟨fun h ↦ h.elim And.left fun hz ↦ he_sub hz,
              fun hz ↦ Or.inl ⟨hz, fun h ↦ h.elim (fun hzb ↦ hbT₀ (hzb ▸ hz))
                (fun hzc ↦ hcT₀ (Set.mem_singleton_iff.mp hzc ▸ hz))⟩⟩
          · rw [hEB, addTreeEdge_edgeSet, Set.insert_sdiff_self_of_notMem hfE]
        exact hBT₀ ▸ hT₀
    · have hne_ef : e ≠ f := fun h ↦ hfE (h ▸ heT₀)
      have hf_in : f ∈ E(addTreeEdge T₀ f) := addTreeEdge_edgeSet T₀ f ▸ Set.mem_insert f E(T₀)
      have hbf : b ∉ f := fun h ↦ hne_ef.symm (Set.mem_singleton_iff.mp
        (hinc_b ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf_in, h⟩))
      have hcf : c ∉ f := fun h ↦ hne_ef.symm (Set.mem_singleton_iff.mp
        (hinc_c ▸ Hypergraph.mem_incEdges_iff.mpr ⟨hf_in, h⟩))
      have hdb₀ : T₀.degree b = 1 := by
        rw [← hdeg.2 b hbf, Hypergraph.degree_def, hinc_b, Set.ncard_singleton]
      have hdc₀ : T₀.degree c = 1 := by
        rw [← hdeg.2 c hcf, Hypergraph.degree_def, hinc_c, Set.ncard_singleton]
      have hleaf₀ : IsLeafEdge T₀ e := (isLeafEdge_def T₀ e).mpr ⟨heT₀, hleaf.sub.anti
        fun v hv ↦ ⟨hv.1, by by_cases hvf : v ∈ f; · have := hdeg.1 v hvf; have := hv.2; omega
                             · rw [hdeg.2 v hvf]; exact hv.2⟩⟩
      let B₀ := deleteVertex (contractVertex T₀ b) c
      have hs₀ : ReduceStep T₀ B₀ :=
        ⟨e, b, c, hleaf₀, hef, he3, hb, hc, hbc, hdb₀, hdc₀, rfl⟩
      have hTB₀ :=
        ih (fun g hg ↦ hu g (addTreeEdge_edgeSet T₀ f ▸ Set.mem_insert_of_mem f hg)) hs₀
      have hsets₀ := reduceStep_vertexSet_and_edgeSet heT₀ hb hc hbc hdb₀ hdc₀
      have hfB₀ : f ∉ E(B₀) := fun h ↦ hfE (hsets₀.2 ▸ h).1
      have hncB₀ : (f ∩ V(B₀)).ncard = 1 := by
        have heq : f ∩ V(B₀) = f ∩ V(T₀) := by
          ext z; simp only [Set.mem_inter_iff]
          rw [hsets₀.1, Set.mem_sdiff]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun h ↦
            h.elim (fun hzb ↦ hbf (hzb ▸ h1)) (fun hzc ↦ hcf (Set.mem_singleton_iff.mp hzc ▸ h1))⟩⟩
        rwa [heq]
      have hB_eq : B = addTreeEdge B₀ f := by
        ext z
        · simp only [hVB, addTreeEdge_vertexSet, Set.mem_sdiff, Set.mem_union]
          rw [hsets₀.1, Set.mem_sdiff]
          exact ⟨fun ⟨h, hnbc⟩ ↦ h.elim (fun hT ↦ Or.inl ⟨hT, hnbc⟩) Or.inr,
            fun h ↦ h.elim (fun ⟨hT, hnbc⟩ ↦ ⟨Or.inl hT, hnbc⟩) fun hzf ↦
              ⟨Or.inr hzf, fun hc' ↦ hc'.elim (fun hzb ↦ hbf (hzb ▸ hzf))
                (fun hzc ↦ hcf (Set.mem_singleton_iff.mp hzc ▸ hzf))⟩⟩
        · simp only [hEB, addTreeEdge_edgeSet, Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          rw [hsets₀.2, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.elim Or.inl fun hT ↦ Or.inr ⟨hT, hne⟩,
            fun h ↦ h.elim (fun hz ↦ ⟨Or.inl hz, hz ▸ hne_ef.symm⟩)
              fun ⟨hT, hne⟩ ↦ ⟨Or.inr hT, hne⟩⟩
      exact hB_eq ▸ IsLinearTree.addEdge f hTB₀ hff hfB₀ hncB₀

/-- Observation `\ref{obs:hypreduced}`: for a finite `3`-uniform hypergraph `H`, its reduced
hypergraph is an isolated vertex if and only if `H` is a linear tree. -/
theorem obs_hypreduced {H : Hypergraph V} (hV : V(H).Finite) (hu : H.IsUniform 3) :
    IsIsolatedVertex (reducedHypergraph H) ↔ IsLinearTree H := by
  have hrt := reducedHypergraph_reflTransGen_reduceStep hV
  have hred := reducedHypergraph_isReduced hV
  have hinv : ∀ {A B : Hypergraph V}, Relation.ReflTransGen ReduceStep A B → A.IsUniform 3 →
      B.IsUniform 3 ∧ (IsLinearTree A ↔ IsLinearTree B) := by
    intro A B hrel huA; induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨huA, Iff.rfl⟩
    | @head A A₁ hs _ ih =>
      obtain ⟨e, _, _, _, hef, _, _, _, _, _, _, _, hEA₁, hA_eq, heA₁, hnc⟩ := reduceStep_props hs
      have huA₁ : A₁.IsUniform 3 := fun f hf ↦ huA f (hEA₁ ▸ hf).1
      obtain ⟨huB, hiff⟩ := ih huA₁
      exact ⟨huB, ⟨fun hTA ↦ hiff.mp (reduceStep_isLinearTree hTA huA hs),
        fun hTB ↦ hA_eq ▸ IsLinearTree.addEdge e (hiff.mpr hTB) hef heA₁ hnc⟩⟩
  obtain ⟨huR, hiff⟩ := hinv hrt hu
  refine ⟨fun hiso ↦ hiff.mpr ?_,
    fun hTH ↦ prop_leafedge_zero (hiff.mp hTH) fun e hleaf ↦ hred e hleaf (huR.ncard_eq hleaf.mem)⟩
  obtain ⟨v, hv⟩ := hiso.eq_trivialOn; rw [hv]; exact .isolated v

end ReducedHypergraphs

end Papers.arxiv_2503_21672
