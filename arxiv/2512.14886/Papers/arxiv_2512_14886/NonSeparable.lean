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
import Papers.arxiv_2512_14886.NonSeparableZ

/-!
# Forbidden Subgraph Characterization of Chordal Signed Non-Separable Bigraphs

Formalizes the main theorem of Section 3 of Huang and Ye (`arXiv:2512.14886`): a finite signed
non-separable bigraph is chordal if and only if it avoids `F₁, F₂, F₃, F₄, F₅, F₆` as induced
signed subgraphs.

## Main declarations

- `isChordalSignedBigraph_iff_of_isNonSeparableBigraph`: forbidden induced-subgraph
  characterization of chordality for finite signed non-separable bigraphs.
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

private lemma coe_ne {V : Type*} {S : Set V} {n : ℕ} {e : Fin n ≃ S}
    {i j : Fin n} (h : i ≠ j) : (e i).1 ≠ (e j).1 :=
  Subtype.coe_ne_coe.mpr (e.injective.ne h)

private lemma isSimplicialAdj_of_forall_adj {V : Type*} {G : SignedSimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y}
    (hord : G.toSimpleGraph.IsCanonicalOrdering x y) {u : Fin α} {r : Fin β}
    (hadj : G.Adj (x u).1 (y r).1)
    (huniv : ∀ (a : Fin α) (b : Fin β), G.Adj (x a).1 (y r).1 → G.Adj (x a).1 (y b).1) :
    G.toSimpleGraph.IsSimplicialAdj (x u).1 (y r).1 := by
  refine ⟨hadj, fun p hp q hq ↦ ?_⟩
  let i : Fin α := x.symm ⟨p, hord.1.mem_of_mem_adj' (y r).2 hp.1.symm⟩
  let j : Fin β := y.symm ⟨q, hord.1.mem_of_mem_adj (x u).2 hq.1⟩
  have hpi : (x i).1 = p := by simp [i]
  have hqj : (y j).1 = q := by simp [j]
  exact hpi ▸ hqj ▸ huniv i j (hpi.symm ▸ hp.1.symm)

private lemma case1_forbidden {V : Type*} {Gs : SignedSimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hns : Gs.IsNonSeparableBigraph)
    (hord : Gs.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ Gs.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hno_sim : ∀ u v, Gs.Adj u v → ¬ Gs.IsSignedSimplicialAdj u v)
    (hfree : ¬ Gs.ContainsTemplate F1 ∧ ¬ Gs.ContainsTemplate F2 ∧
      ¬ Gs.ContainsTemplate F3 ∧ ¬ Gs.ContainsTemplate F4 ∧
      ¬ Gs.ContainsTemplate F5 ∧ ¬ Gs.ContainsTemplate F6)
    {a c : Fin α} {d b : Fin β} (hca : c ≠ a) (hdb : d < b)
    (ha_all : ∀ q : Fin β, Gs.Adj (x a).1 (y q).1)
    (hc_all : ∀ q : Fin β, Gs.Adj (x c).1 (y q).1)
    (ha0 : Gs.Adj (x a).1 (y ⟨0, hβ⟩).1) (hc0 : Gs.Adj (x c).1 (y ⟨0, hβ⟩).1)
    (hcd : Gs.NegAdj (x c).1 (y d).1) (hab : Gs.NegAdj (x a).1 (y b).1) : False := by
  have hd_univ : ∀ (k : Fin α) (l : Fin β),
      Gs.Adj (x k).1 (y d).1 → Gs.Adj (x k).1 (y l).1 := by
    intro k l hkd
    by_contra hnkl
    have hkb : Gs.Adj (x k).1 (y b).1 := (hord.2.2.2 hdb.le hkd.symm).symm
    have hkc : k ≠ c := fun h ↦ hnkl (h ▸ hc_all l)
    have hka : k ≠ a := fun h ↦ hnkl (h ▸ ha_all l)
    have hld : l ≠ d := fun h ↦ hnkl (h ▸ hkd)
    have hlb : l ≠ b := fun h ↦ hnkl (h ▸ hkb)
    exact hfree.2.2.2.2.1 (containsTemplate_F5_of hord.1 (x k).2 (x c).2 (x a).2
      (y d).2 (y b).2 (y l).2
      (coe_ne hkc) (coe_ne hka) (coe_ne hca)
      (coe_ne hdb.ne) (coe_ne (Ne.symm hld)) (coe_ne (Ne.symm hlb))
      hnkl hcd hab hkd hkb (hc_all b) (hc_all l) (ha_all d) (ha_all l))
  have hsim_ad : Gs.toSimpleGraph.IsSimplicialAdj (x a).1 (y d).1 :=
    isSimplicialAdj_of_forall_adj hord (ha_all d) hd_univ
  obtain ⟨e, f, hea, hfd, hed, haf, hef⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_ad
      (hno_sim _ _ (ha_all d))
  have he_all : ∀ q : Fin β, Gs.Adj (x e).1 (y q).1 := fun q ↦ hd_univ e q hed
  have he0 : Gs.Adj (x e).1 (y ⟨0, hβ⟩).1 := he_all ⟨0, hβ⟩
  by_cases hec : e = c
  · have hb_univ : ∀ (k : Fin α) (l : Fin β),
        Gs.Adj (x k).1 (y b).1 → Gs.Adj (x k).1 (y l).1 := by
      intro k l hkb
      by_contra hnkl
      have hnkd : ¬ Gs.Adj (x k).1 (y d).1 := fun h ↦ hnkl (hd_univ k l h)
      have hkc : k ≠ c := fun h ↦ hnkd (h ▸ hc_all d)
      have hka : k ≠ a := fun h ↦ hnkd (h ▸ ha_all d)
      by_cases hfb : f = b
      · have hm := matchesTemplate_Z1_of hord.1 (y d).2 (y b).2 (x c).2 (x a).2 (x k).2
          (coe_ne hdb.ne) (coe_ne hca) (coe_ne (Ne.symm hkc)) (coe_ne (Ne.symm hka))
          hnkd (hec ▸ hfb ▸ hef).symm hab.symm (hc_all d).symm (ha_all d).symm hkb.symm
        rcases nonseparableZ1 hns hord hiso hβ hno_sim hc0 ha0 hm with h | h | h | h
        exacts [hfree.2.1 h, hfree.2.2.1 h, hfree.2.2.2.1 h, hfree.2.2.2.2.1 h]
      · by_cases hkf : Gs.Adj (x k).1 (y f).1
        · exact hfree.2.2.2.2.1 (containsTemplate_F5_of hord.1 (x k).2 (x c).2 (x a).2
            (y f).2 (y b).2 (y d).2
            (coe_ne hkc) (coe_ne hka) (coe_ne hca)
            (coe_ne hfb) (coe_ne hfd) (coe_ne hdb.ne')
            hnkd (hec ▸ hef) hab hkf hkb (hc_all b) (hc_all d) haf (ha_all d))
        · have hm := matchesTemplate_Z2_of hord.1 (y f).2 (y d).2 (y b).2
            (x c).2 (x a).2 (x k).2
            (coe_ne hfd) (coe_ne hfb) (coe_ne hdb.ne)
            (coe_ne hca) (coe_ne (Ne.symm hkc)) (coe_ne (Ne.symm hka))
            hkf hnkd (hec ▸ hef).symm hcd.symm hab.symm (ha_all f).symm (ha_all d).symm
            (hc_all b).symm hkb.symm
          rcases nonseparableZ2 hns hord hiso hβ hno_sim hc0 ha0 hm with h | h | h | h
          exacts [hfree.2.2.1 h, hfree.2.2.2.1 h, hfree.2.2.2.2.1 h, hfree.2.2.2.2.2 h]
    have hsim_cb : Gs.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1 :=
      isSimplicialAdj_of_forall_adj hord (hc_all b) hb_univ
    obtain ⟨g, h, hgc, hhb, hgb, hch, hgh⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_cb
        (hno_sim _ _ (hc_all b))
    have hg_all : ∀ q : Fin β, Gs.Adj (x g).1 (y q).1 := fun q ↦ hb_univ g q hgb
    by_cases hga : g = a <;> by_cases hhd : h = d
    · by_cases hfb : f = b
      · exact hfree.1 (containsTemplate_F1_of hord.1 (x c).2 (x a).2 (y d).2 (y b).2
          (coe_ne hca) (coe_ne hdb.ne) hcd (hec ▸ hfb ▸ hef) (hga ▸ hhd ▸ hgh) hab)
      · exact hfree.2.1 (containsTemplate_F2_of hord.1 (x c).2 (x a).2 (y f).2 (y d).2 (y b).2
          (coe_ne hca) (coe_ne hfd) (coe_ne hfb) (coe_ne hdb.ne)
          (hec ▸ hef) hcd (hga ▸ hhd ▸ hgh) hab (hc_all b) haf)
    · by_cases hfb : f = b
      · exact hfree.2.1 (containsTemplate_F2_of hord.1 (x c).2 (x a).2 (y d).2 (y b).2 (y h).2
          (coe_ne hca) (coe_ne hdb.ne) (coe_ne (Ne.symm hhd)) (coe_ne (Ne.symm hhb))
          hcd (hec ▸ hfb ▸ hef) hab (hga ▸ hgh) hch (ha_all d))
      · by_cases hhf : h = f
        · exact hfree.2.1 (containsTemplate_F2_of hord.1 (x c).2 (x a).2 (y d).2 (y f).2 (y b).2
            (coe_ne hca) (coe_ne (Ne.symm hfd)) (coe_ne hdb.ne) (coe_ne hfb)
            hcd (hec ▸ hef) (hga ▸ hhf ▸ hgh) hab (hc_all b) (ha_all d))
        · exact hfree.2.2.1 (containsTemplate_F3_of hord.1 (x c).2 (x a).2
            (y d).2 (y f).2 (y b).2 (y h).2
            (coe_ne hca) (coe_ne (Ne.symm hfd)) (coe_ne hdb.ne) (coe_ne (Ne.symm hhd))
            (coe_ne hfb) (coe_ne (Ne.symm hhf)) (coe_ne (Ne.symm hhb))
            hcd (hec ▸ hef) hab (hga ▸ hgh) (hc_all b) hch (ha_all d) haf)
    · by_cases hfb : f = b
      · exact hfree.2.1 (containsTemplate_F2_of hord.1.symm (y d).2 (y b).2
          (x g).2 (x c).2 (x a).2
          (coe_ne hdb.ne) (coe_ne hgc) (coe_ne hga) (coe_ne hca)
          (hhd ▸ hgh).symm hcd.symm (hec ▸ hfb ▸ hef).symm hab.symm (ha_all d).symm (hg_all b).symm)
      · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x c).2 (x a).2 (x g).2
          (y f).2 (y b).2 (y h).2
          (coe_ne hca) (coe_ne (Ne.symm hgc)) (coe_ne (Ne.symm hga))
          (coe_ne hfb) (coe_ne (hhd ▸ hfd)) (coe_ne (hhd ▸ hdb.ne'))
          (hec ▸ hef) hab hgh (hc_all b) hch haf (ha_all h) (hg_all f) hgb)
    · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x c).2 (x a).2 (x g).2
        (y d).2 (y b).2 (y h).2
        (coe_ne hca) (coe_ne (Ne.symm hgc)) (coe_ne (Ne.symm hga))
        (coe_ne hdb.ne) (coe_ne (Ne.symm hhd)) (coe_ne (Ne.symm hhb))
        hcd hab hgh (hc_all b) hch (ha_all d) (ha_all h) (hg_all d) hgb)
  · by_cases hfb : f = b
    · have hb_univ : ∀ (k : Fin α) (l : Fin β),
          Gs.Adj (x k).1 (y b).1 → Gs.Adj (x k).1 (y l).1 := by
        intro k l hkb
        by_contra hnkl
        have hnkd : ¬ Gs.Adj (x k).1 (y d).1 := fun h ↦ hnkl (hd_univ k l h)
        have hka : k ≠ a := fun h ↦ hnkd (h ▸ ha_all d)
        have hke : k ≠ e := fun h ↦ hnkd (h ▸ he_all d)
        have hm := matchesTemplate_Z1_of hord.1 (y d).2 (y b).2 (x a).2 (x e).2 (x k).2
          (coe_ne hdb.ne) (coe_ne (Ne.symm hea)) (coe_ne (Ne.symm hka)) (coe_ne (Ne.symm hke))
          hnkd hab.symm (hfb ▸ hef).symm (ha_all d).symm (he_all d).symm hkb.symm
        rcases nonseparableZ1 hns hord hiso hβ hno_sim ha0 he0 hm with h | h | h | h
        exacts [hfree.2.1 h, hfree.2.2.1 h, hfree.2.2.2.1 h, hfree.2.2.2.2.1 h]
      have hsim_cb : Gs.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1 :=
        isSimplicialAdj_of_forall_adj hord (hc_all b) hb_univ
      obtain ⟨i', j', hi'c, hj'b, hi'b, hcj', hi'j'⟩ :=
        exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_cb
          (hno_sim _ _ (hc_all b))
      have hi'_all : ∀ q : Fin β, Gs.Adj (x i').1 (y q).1 := fun q ↦ hb_univ i' q hi'b
      by_cases hj'd : j' = d
      · by_cases hi'e : i' = e
        · exact hfree.2.1 (containsTemplate_F2_of hord.1.symm (y d).2 (y b).2
            (x c).2 (x e).2 (x a).2
            (coe_ne hdb.ne) (coe_ne (Ne.symm hec)) (coe_ne hca) (coe_ne hea)
            hcd.symm (hi'e ▸ hj'd ▸ hi'j').symm (hfb ▸ hef).symm hab.symm
            (ha_all d).symm (hc_all b).symm)
        · by_cases hi'a : i' = a
          · exact hfree.2.1 (containsTemplate_F2_of hord.1.symm (y d).2 (y b).2
              (x c).2 (x a).2 (x e).2
              (coe_ne hdb.ne) (coe_ne hca) (coe_ne (Ne.symm hec)) (coe_ne (Ne.symm hea))
              hcd.symm (hi'a ▸ hj'd ▸ hi'j').symm hab.symm (hfb ▸ hef).symm
              (he_all d).symm (hc_all b).symm)
          · exact hfree.2.2.1 (containsTemplate_F3_of hord.1.symm (y d).2 (y b).2
              (x c).2 (x i').2 (x e).2 (x a).2
              (coe_ne hdb.ne) (coe_ne (Ne.symm hi'c)) (coe_ne (Ne.symm hec)) (coe_ne hca)
              (coe_ne hi'e) (coe_ne hi'a) (coe_ne hea)
              hcd.symm (hj'd ▸ hi'j').symm (hfb ▸ hef).symm hab.symm
              (he_all d).symm (ha_all d).symm (hc_all b).symm (hi'_all b).symm)
      · by_cases hi'e : i' = e
        · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x c).2 (x e).2 (x a).2
            (y d).2 (y j').2 (y b).2
            (coe_ne (Ne.symm hec)) (coe_ne hca) (coe_ne hea)
            (coe_ne (Ne.symm hj'd)) (coe_ne hdb.ne) (coe_ne hj'b)
            hcd (hi'e ▸ hi'j') hab hcj' (hc_all b) (he_all d) (hfb ▸ hef.adj)
            (ha_all d) (ha_all j'))
        · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x c).2 (x e).2 (x i').2
            (y d).2 (y b).2 (y j').2
            (coe_ne (Ne.symm hec)) (coe_ne (Ne.symm hi'c)) (coe_ne (Ne.symm hi'e))
            (coe_ne hdb.ne) (coe_ne (Ne.symm hj'd)) (coe_ne (Ne.symm hj'b))
            hcd (hfb ▸ hef) hi'j' (hc_all b) hcj' (he_all d) (he_all j') (hi'_all d) hi'b)
    · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x e).2 (x c).2 (x a).2
        (y f).2 (y d).2 (y b).2
        (coe_ne hec) (coe_ne hea) (coe_ne hca)
        (coe_ne hfd) (coe_ne hfb) (coe_ne hdb.ne)
        hef hcd hab (he_all d) (he_all b) (hc_all f) (hc_all b) haf (ha_all d))

private lemma case2_forbidden {V : Type*} {Gs : SignedSimpleGraph V} {X Y : Set V}
    {α β : ℕ} {x : Fin α ≃ X} {y : Fin β ≃ Y} (hns : Gs.IsNonSeparableBigraph)
    (hord : Gs.toSimpleGraph.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ Gs.toSimpleGraph.IsIsolated v) (hβ : 0 < β)
    (hno_sim : ∀ u v, Gs.Adj u v → ¬ Gs.IsSignedSimplicialAdj u v)
    (hfree : ¬ Gs.ContainsTemplate F1 ∧ ¬ Gs.ContainsTemplate F2 ∧
      ¬ Gs.ContainsTemplate F3 ∧ ¬ Gs.ContainsTemplate F4 ∧
      ¬ Gs.ContainsTemplate F5 ∧ ¬ Gs.ContainsTemplate F6)
    {a c : Fin α} {b : Fin β} (hca : c ≠ a)
    (ha_all : ∀ q : Fin β, Gs.Adj (x a).1 (y q).1)
    (hc_all : ∀ q : Fin β, Gs.Adj (x c).1 (y q).1)
    (ha0 : Gs.Adj (x a).1 (y ⟨0, hβ⟩).1) (hc0 : Gs.Adj (x c).1 (y ⟨0, hβ⟩).1)
    (hcb : Gs.NegAdj (x c).1 (y b).1) (hab : Gs.NegAdj (x a).1 (y b).1) : False := by
  have hb_univ : ∀ (k : Fin α) (l : Fin β),
      Gs.Adj (x k).1 (y b).1 → Gs.Adj (x k).1 (y l).1 := by
    intro k l hkb
    by_contra hnkl
    have hlb : l ≠ b := fun h ↦ hnkl (h ▸ hkb)
    have hkc : k ≠ c := fun h ↦ hnkl (h ▸ hc_all l)
    have hka : k ≠ a := fun h ↦ hnkl (h ▸ ha_all l)
    have hm := matchesTemplate_Z1_of hord.1 (y l).2 (y b).2 (x c).2 (x a).2 (x k).2
      (coe_ne hlb) (coe_ne hca) (coe_ne (Ne.symm hkc)) (coe_ne (Ne.symm hka))
      hnkl hcb.symm hab.symm (hc_all l).symm (ha_all l).symm hkb.symm
    rcases nonseparableZ1 hns hord hiso hβ hno_sim hc0 ha0 hm with h | h | h | h
    exacts [hfree.2.1 h, hfree.2.2.1 h, hfree.2.2.2.1 h, hfree.2.2.2.2.1 h]
  have hsim_ab : Gs.toSimpleGraph.IsSimplicialAdj (x a).1 (y b).1 :=
    isSimplicialAdj_of_forall_adj hord (ha_all b) hb_univ
  obtain ⟨e, f, hea, hfb, heb, haf, hef⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_ab
      (hno_sim _ _ (ha_all b))
  have he_all : ∀ q : Fin β, Gs.Adj (x e).1 (y q).1 := fun q ↦ hb_univ e q heb
  by_cases hec : e = c
  · have hsim_cb : Gs.toSimpleGraph.IsSimplicialAdj (x c).1 (y b).1 :=
      isSimplicialAdj_of_forall_adj hord (hc_all b) hb_univ
    obtain ⟨g, h, hgc, hhb, hgb, hch, hgh⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_cb
        (hno_sim _ _ (hc_all b))
    have hg_all : ∀ q : Fin β, Gs.Adj (x g).1 (y q).1 := fun q ↦ hb_univ g q hgb
    by_cases hga : g = a <;> by_cases hhf : h = f
    · exact hfree.1 (containsTemplate_F1_of hord.1 (x c).2 (x a).2 (y f).2 (y b).2
        (coe_ne hca) (coe_ne hfb) (hec ▸ hef) hcb (hga ▸ hhf ▸ hgh) hab)
    · exact hfree.2.1 (containsTemplate_F2_of hord.1 (x c).2 (x a).2 (y f).2 (y b).2 (y h).2
        (coe_ne hca) (coe_ne hfb) (coe_ne (Ne.symm hhf)) (coe_ne (Ne.symm hhb))
        (hec ▸ hef) hcb hab (hga ▸ hgh) hch haf)
    · exact hfree.2.1 (containsTemplate_F2_of hord.1.symm (y f).2 (y b).2
        (x g).2 (x c).2 (x a).2
        (coe_ne hfb) (coe_ne hgc) (coe_ne hga) (coe_ne hca)
        (hhf ▸ hgh).symm (hec ▸ hef).symm hcb.symm hab.symm haf.symm (hg_all b).symm)
    · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x c).2 (x a).2 (x g).2
        (y f).2 (y b).2 (y h).2
        (coe_ne hca) (coe_ne (Ne.symm hgc)) (coe_ne (Ne.symm hga))
        (coe_ne hfb) (coe_ne (Ne.symm hhf)) (coe_ne (Ne.symm hhb))
        (hec ▸ hef) hab hgh (hc_all b) hch haf (ha_all h) (hg_all f) hgb)
  · have hsim_eb : Gs.toSimpleGraph.IsSimplicialAdj (x e).1 (y b).1 :=
      isSimplicialAdj_of_forall_adj hord (he_all b) hb_univ
    obtain ⟨g, h, hge, hhb, hgb, heh, hgh⟩ :=
      exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_eb
        (hno_sim _ _ (he_all b))
    have hg_all : ∀ q : Fin β, Gs.Adj (x g).1 (y q).1 := fun q ↦ hb_univ g q hgb
    by_cases hhf : h = f
    · by_cases hgc : g = c
      · exact hfree.2.1 (containsTemplate_F2_of hord.1.symm (y f).2 (y b).2
          (x e).2 (x c).2 (x a).2
          (coe_ne hfb) (coe_ne hec) (coe_ne hea) (coe_ne hca)
          hef.symm (hgc ▸ hhf ▸ hgh).symm hcb.symm hab.symm haf.symm (he_all b).symm)
      · by_cases hga : g = a
        · exact hfree.2.1 (containsTemplate_F2_of hord.1.symm (y f).2 (y b).2
            (x e).2 (x a).2 (x c).2
            (coe_ne hfb) (coe_ne hea) (coe_ne hec) (coe_ne (Ne.symm hca))
            hef.symm (hga ▸ hhf ▸ hgh).symm hab.symm hcb.symm (hc_all f).symm (he_all b).symm)
        · exact hfree.2.2.1 (containsTemplate_F3_of hord.1.symm (y f).2 (y b).2
            (x e).2 (x g).2 (x c).2 (x a).2
            (coe_ne hfb) (coe_ne (Ne.symm hge)) (coe_ne hec) (coe_ne hea)
            (coe_ne hgc) (coe_ne hga) (coe_ne hca)
            hef.symm (hhf ▸ hgh).symm hcb.symm hab.symm
            (hc_all f).symm haf.symm (he_all b).symm (hg_all b).symm)
    · by_cases hga : g = a
      · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x e).2 (x a).2 (x c).2
          (y f).2 (y h).2 (y b).2
          (coe_ne hea) (coe_ne hec) (coe_ne (Ne.symm hca))
          (coe_ne (Ne.symm hhf)) (coe_ne hfb) (coe_ne hhb)
          hef (hga ▸ hgh) hcb heh (he_all b) haf (ha_all b) (hc_all f) (hc_all h))
      · exact hfree.2.2.2.1 (containsTemplate_F4_of hord.1 (x e).2 (x g).2 (x a).2
          (y f).2 (y h).2 (y b).2
          (coe_ne (Ne.symm hge)) (coe_ne hea) (coe_ne hga)
          (coe_ne (Ne.symm hhf)) (coe_ne hfb) (coe_ne hhb)
          hef hgh hab heh (he_all b) (hg_all f) hgb haf (ha_all h))

private lemma not_isChordal_core_contradiction {V : Type*} [Finite V] {H : SignedSimpleGraph V}
    (hns : H.IsNonSeparableBigraph) (hemp : H.edgeSet ≠ ∅)
    (hno_edge : ∀ e, ¬ H.IsSignedSimplicialEdge e)
    (hfree : ¬ H.ContainsTemplate F1 ∧ ¬ H.ContainsTemplate F2 ∧
      ¬ H.ContainsTemplate F3 ∧ ¬ H.ContainsTemplate F4 ∧
      ¬ H.ContainsTemplate F5 ∧ ¬ H.ContainsTemplate F6) : False := by
  classical
  let supp := H.toSimpleGraph.support
  let Hs : SignedSimpleGraph supp := H.induce supp
  have hns_s : Hs.IsNonSeparableBigraph := hns.induce supp
  have hiso : ∀ v : supp, ¬ Hs.toSimpleGraph.IsIsolated v := not_isIsolated_induce_support
  have hfree_s : ¬ Hs.ContainsTemplate F1 ∧ ¬ Hs.ContainsTemplate F2 ∧
      ¬ Hs.ContainsTemplate F3 ∧ ¬ Hs.ContainsTemplate F4 ∧
      ¬ Hs.ContainsTemplate F5 ∧ ¬ Hs.ContainsTemplate F6 :=
    ⟨fun h ↦ hfree.1 h.of_induce, fun h ↦ hfree.2.1 h.of_induce,
     fun h ↦ hfree.2.2.1 h.of_induce, fun h ↦ hfree.2.2.2.1 h.of_induce,
     fun h ↦ hfree.2.2.2.2.1 h.of_induce, fun h ↦ hfree.2.2.2.2.2 h.of_induce⟩
  have hno_sim : ∀ u v : supp, Hs.Adj u v → ¬ Hs.IsSignedSimplicialAdj u v := by
    intro u v _ hsim
    refine hno_edge s(u.1, v.1) (isSignedSimplicialEdge_mk.mpr ⟨hsim.adj, fun p hp q hq ↦ ?_⟩)
    exact hsim.2 (x := ⟨p, hp.1.right_mem_support⟩) ⟨hp.1, fun h ↦ hp.2 (congrArg Subtype.val h)⟩
      (y := ⟨q, hq.1.right_mem_support⟩) ⟨hq.1, fun h ↦ hq.2 (congrArg Subtype.val h)⟩
  obtain ⟨X, Y, α, β, x, y, hord⟩ := hns_s.exists_isCanonicalOrdering
  obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  have hαβ : 0 < α ∧ 0 < β := by
    induction e₀ using Sym2.ind with | _ u v =>
      have hu : u ∈ supp := ⟨v, he₀⟩
      have hv : v ∈ supp := ⟨u, he₀.symm⟩
      rcases hord.1.mem_of_adj (show Hs.Adj ⟨u, hu⟩ ⟨v, hv⟩ from he₀) with
          ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      exacts [⟨Fin.pos_iff_nonempty.mpr ⟨x.symm ⟨_, huX⟩⟩,
          Fin.pos_iff_nonempty.mpr ⟨y.symm ⟨_, hvY⟩⟩⟩,
        ⟨Fin.pos_iff_nonempty.mpr ⟨x.symm ⟨_, hvX⟩⟩,
          Fin.pos_iff_nonempty.mpr ⟨y.symm ⟨_, huY⟩⟩⟩]
  obtain ⟨hα, hβ⟩ := hαβ
  have hbasic := basic_non_sep hns_s hord hiso hα hβ
  have hsim0 := hbasic.2.2.1.2
  obtain ⟨a₀, b₀, _, hb₀, ha₀0, _, ha₀b₀⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim0
      (hno_sim _ _ hsim0.adj)
  have hb₀_pos : 0 < b₀.val := Nat.pos_of_ne_zero fun h ↦ hb₀ (Fin.ext h)
  let P : Fin α × Fin β → Prop := fun p ↦
    Hs.Adj (x p.1).1 (y ⟨0, hβ⟩).1 ∧ 0 < p.2.val ∧ Hs.NegAdj (x p.1).1 (y p.2).1
  let S : Finset (Fin α × Fin β) := Finset.univ.filter P
  have hSne : S.Nonempty :=
    ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀0, hb₀_pos, ha₀b₀⟩⟩
  obtain ⟨⟨a, b⟩, habS, hmax⟩ := Finset.exists_max_image S (fun p ↦ p.2.val) hSne
  obtain ⟨ha0, _, hab⟩ := (Finset.mem_filter.mp habS).2
  have hb_max : ∀ a' b', P (a', b') → b'.val ≤ b.val := fun a' b' hp ↦
    hmax (a', b') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have hsim_a0 : Hs.toSimpleGraph.IsSimplicialAdj (x a).1 (y ⟨0, hβ⟩).1 :=
    hbasic.2.2.1.1 a ha0
  obtain ⟨c, d, hca, hd0, hc0, had, hcd⟩ :=
    exists_negAdj_of_isSimplicialAdj_not_isSignedSimplicialAdj hord hsim_a0
      (hno_sim _ _ ha0)
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h ↦ hd0 (Fin.ext h)
  have hdb_le : d ≤ b := Fin.le_def.mpr (hb_max c d ⟨hc0, hd_pos, hcd⟩)
  have ha_all : ∀ q : Fin β, Hs.Adj (x a).1 (y q).1 := fun q ↦
    (hbasic.2.1 a ha0).symm.subset (y q).2
  have hc_all : ∀ q : Fin β, Hs.Adj (x c).1 (y q).1 := fun q ↦
    (hbasic.2.1 c hc0).symm.subset (y q).2
  rcases lt_or_eq_of_le hdb_le with hdb | rfl
  · exact case1_forbidden hns_s hord hiso hβ hno_sim hfree_s hca hdb ha_all hc_all ha0 hc0 hcd hab
  · exact case2_forbidden hns_s hord hiso hβ hno_sim hfree_s hca ha_all hc_all ha0 hc0 hcd hab

/-- A finite signed non-separable bigraph is chordal if and only if it avoids `F₁, F₂, F₃, F₄,
F₅, F₆` as induced signed subgraphs. -/
theorem isChordalSignedBigraph_iff_of_isNonSeparableBigraph {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} (hns : G.IsNonSeparableBigraph) :
    G.IsChordalSignedBigraph ↔
      ¬ G.ContainsTemplate F1 ∧ ¬ G.ContainsTemplate F2 ∧
      ¬ G.ContainsTemplate F3 ∧ ¬ G.ContainsTemplate F4 ∧
      ¬ G.ContainsTemplate F5 ∧ ¬ G.ContainsTemplate F6 := by
  refine ⟨fun hG ↦ ?_, fun hfree ↦ ?_⟩
  · have hf := IsChordalSignedBigraph.isCalFFree hG
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1⟩
  · suffices h : ∀ (n : ℕ) (H : SignedSimpleGraph V), H.edgeSet.ncard = n →
        H.IsNonSeparableBigraph →
        (¬ H.ContainsTemplate F1 ∧ ¬ H.ContainsTemplate F2 ∧
         ¬ H.ContainsTemplate F3 ∧ ¬ H.ContainsTemplate F4 ∧
         ¬ H.ContainsTemplate F5 ∧ ¬ H.ContainsTemplate F6) →
        H.IsChordalSignedBigraph from
      h G.edgeSet.ncard G rfl hns hfree
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hcard hHns hHfree
      by_cases hemp : H.edgeSet = ∅
      · have : IsEmpty ↑H.edgeSet := ⟨fun ⟨e, he⟩ ↦ by rw [hemp] at he; exact he⟩
        exact ⟨hHns.isBipartite, 0, Equiv.equivOfIsEmpty _ _, fun i ↦ Fin.elim0 i⟩
      · by_cases hex : ∃ e, H.IsSignedSimplicialEdge e
        · obtain ⟨e, he⟩ := hex
          have hdel_card : (H.deleteEdges {e}).edgeSet.ncard < n := by
            rw [← hcard, SignedSimpleGraph.deleteEdges_edgeSet]
            exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub he.mem_edgeSet).2 rfl⟩
              (Set.toFinite _)
          have hdel_ns : (H.deleteEdges {e}).IsNonSeparableBigraph :=
            hHns.deleteEdges_singleton_of_isSimplicialEdge he.isSimplicialEdge
          have hdel_free : ¬ (H.deleteEdges {e}).ContainsTemplate F1 ∧
              ¬ (H.deleteEdges {e}).ContainsTemplate F2 ∧
              ¬ (H.deleteEdges {e}).ContainsTemplate F3 ∧
              ¬ (H.deleteEdges {e}).ContainsTemplate F4 ∧
              ¬ (H.deleteEdges {e}).ContainsTemplate F5 ∧
              ¬ (H.deleteEdges {e}).ContainsTemplate F6 := by
            induction e using Sym2.ind with | _ u v =>
              have hsim : H.IsSignedSimplicialAdj u v := isSignedSimplicialEdge_mk.mp he
              exact ⟨not_containsTemplate_deleteEdges_of_forall_not_pair hsim hHfree.1
                  F1_not_isPositiveBicliquePair,
                not_containsTemplate_deleteEdges_of_forall_not_pair hsim hHfree.2.1
                  F2_not_isPositiveBicliquePair,
                not_containsTemplate_deleteEdges_of_forall_not_pair hsim hHfree.2.2.1
                  F3_not_isPositiveBicliquePair,
                not_containsTemplate_deleteEdges_of_forall_not_pair hsim hHfree.2.2.2.1
                  F4_not_isPositiveBicliquePair,
                not_containsTemplate_deleteEdges_of_forall_not_pair hsim hHfree.2.2.2.2.1
                  F5_not_isPositiveBicliquePair,
                not_containsTemplate_deleteEdges_of_forall_not_pair hsim hHfree.2.2.2.2.2
                  F6_not_isPositiveBicliquePair⟩
          exact IsChordalSignedBigraph.of_deleteEdges_singleton he
            (ih _ hdel_card _ rfl hdel_ns hdel_free)
        · push Not at hex
          exact False.elim (not_isChordal_core_contradiction hHns hemp hex hHfree)

end Papers.arxiv_2512_14886
