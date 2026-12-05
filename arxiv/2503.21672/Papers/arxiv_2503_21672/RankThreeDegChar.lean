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

public import Papers.arxiv_2503_21672.RankThreeMain

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card.Arithmetic
import PaperLib.Combinatorics.Hypergraph.Component
import PaperLib.Combinatorics.Hypergraph.Metric

/-!
# Degree Characterizations of Rank-3 Cycles, Prisms, and Simple Components

Degree-based structural characterizations of hypergraph cycles (`IsHypergraphCycle`), prisms
(`IsPrism`), isolated vertices (`IsIsolatedVertex`), isolated `2`-edges (`IsIsolatedTwoEdge`),
and reduced hypergraphs (`IsReduced`) supporting algorithmic recognition in Corollary
`\ref{coro:3unif_A}` of `arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.IsHypergraphCycle.three_le_size`,
  `Papers.arxiv_2503_21672.IsHypergraphCycle.degree_eq_one_or_two`,
  `Papers.arxiv_2503_21672.IsHypergraphCycle.ncard_degree_one_eq_one`,
  `Papers.arxiv_2503_21672.isHypergraphCycle_iff_deg`: degree characterization of
  `IsHypergraphCycle` on finite connected linear hypergraphs.
- `Papers.arxiv_2503_21672.isPrism_iff_deg`: degree characterization of `IsPrism` on finite
  connected linear hypergraphs.
- `Papers.arxiv_2503_21672.isIsolatedVertex_iff_order_eq_one`,
  `Papers.arxiv_2503_21672.isIsolatedTwoEdge_iff_size_one`,
  `Papers.arxiv_2503_21672.isIsolatedTwoEdge_iff_of_isConnected`,
  `Papers.arxiv_2503_21672.isReduced_iff_no_leafEdge`: invariant and degree characterizations of
  isolated vertices, isolated `2`-edges, and reducedness.

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 643–675 and 881):
  structural characterizations of hypergraph cycles, prisms, isolated vertices, isolated
  `2`-edges, and reduced hypergraphs underlying polynomial-time recognition in Corollary
  `\ref{coro:3unif_A}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section CycleDegreeCharacterization

variable {V : Type*}

private lemma subsingleton_iff_ncard_le_one {α : Type*} {s : Set α} (hs : s.Finite) :
    s.Subsingleton ↔ s.ncard ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · rcases h.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
  · by_contra hns
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hns
    have h2 := (Set.ncard_pair hab).symm.trans_le
      (Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) hs)
    omega

private lemma cycle_repr_props {K P : Hypergraph V} {a b c : V} {es : List (Set V)}
    (h2 : 2 ≤ es.length) (hrep : RepresentsABChain P a b es) (hcP : c ∉ V(P))
    (hVK : V(K) = insert c V(P)) (hEK : E(K) = insert {a, b, c} E(P)) :
    K.size = es.length + 1 ∧ ({a, b, c} : Set V) ∉ E(P) ∧
      (∀ v ∈ V(K), K.degree v = 1 ∨ K.degree v = 2) ∧
      (∀ e ∈ E(K), {v ∈ e | K.degree v = 1}.ncard = 1) := by
  classical
  rcases (representsABChain_def P a b es).mp hrep with
    ⟨hpos, _, hw, h3, ha0, ha_only, hbl, hb_only⟩
  have hVP_fin : V(P).Finite := hw.finite_vertexSet
  have hEP_fin : E(P).Finite := P.finite_edgeSet_of_finite_vertexSet hVP_fin
  have hVK_fin : V(K).Finite := hVK ▸ hVP_fin.insert c
  have habc_not : ({a, b, c} : Set V) ∉ E(P) := fun h ↦
    hcP (P.mem_vertexSet_of_mem_edgeSet h (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)))
  have hsize : K.size = es.length + 1 := by
    rw [Hypergraph.size_def, hEK, Set.ncard_insert_of_notMem habc_not hEP_fin,
      ← Hypergraph.size_def, hw.size_eq_length]
  have heK_of_idx : ∀ i (hi : i < es.length), es[i] ∈ E(K) := fun i hi ↦
    hEK ▸ Set.mem_insert_of_mem _ (hw.edgeSet_eq ▸ List.getElem_mem hi)
  have hinc_c : K.incEdges c = {{a, b, c}} := by
    ext f; simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hf, hcf⟩ ↦ hf.elim id fun hfP ↦
        (hcP (P.mem_vertexSet_of_mem_edgeSet hfP hcf)).elim,
      fun h ↦ ⟨Or.inl h, h ▸ by simp⟩⟩
  have hdc : K.degree c = 1 := by rw [Hypergraph.degree_def, hinc_c, Set.ncard_singleton]
  have hinc_a : K.incEdges a = {{a, b, c}, es[0]} := by
    ext f; simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hf, haf⟩ ↦ hf.elim Or.inl fun hfP ↦ ?_,
      fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ by simp⟩)
        fun h1 ↦ ⟨Or.inr (h1 ▸ hw.edgeSet_eq ▸ List.getElem_mem hpos), h1 ▸ ha0⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hw.edgeSet_eq ▸ hfP)
    exact Or.inr (by have h0 := ha_only i hi haf; subst h0; rfl)
  have hda : K.degree a = 2 := by
    have hne : ({a, b, c} : Set V) ≠ es[0] := fun h ↦
      habc_not (h ▸ hw.edgeSet_eq ▸ List.getElem_mem hpos)
    rw [Hypergraph.degree_def, hinc_a, Set.ncard_pair hne]
  have hinc_b : K.incEdges b = {{a, b, c}, es[es.length - 1]} := by
    ext f; simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hf, hbf⟩ ↦ hf.elim Or.inl fun hfP ↦ ?_,
      fun h ↦ h.elim (fun h1 ↦ ⟨Or.inl h1, h1 ▸ by simp⟩)
        fun h1 ↦ ⟨Or.inr (h1 ▸ hw.edgeSet_eq ▸ List.getElem_mem (by omega)), h1 ▸ hbl⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hw.edgeSet_eq ▸ hfP)
    exact Or.inr (by have hl := hb_only i hi hbf; subst hl; rfl)
  have hdb : K.degree b = 2 := by
    have hne : ({a, b, c} : Set V) ≠ es[es.length - 1] := fun h ↦
      habc_not (h ▸ hw.edgeSet_eq ▸ List.getElem_mem (by omega))
    rw [Hypergraph.degree_def, hinc_b, Set.ncard_pair hne]
  have hdeg_vert : ∀ v ∈ V(K), K.degree v = 1 ∨ K.degree v = 2 := fun v hv ↦ by
    rw [hVK, Set.mem_insert_iff] at hv
    rcases hv with rfl | hvP
    · exact Or.inl hdc
    · by_cases hva : v = a
      · exact Or.inr (hva ▸ hda)
      · by_cases hvb : v = b
        · exact Or.inr (hvb ▸ hdb)
        · have hv_not_abc : v ∉ ({a, b, c} : Set V) := fun h ↦ by
            rcases h with rfl | rfl | hvc
            · exact hva rfl
            · exact hvb rfl
            · exact hcP (Set.mem_singleton_iff.mp hvc ▸ hvP)
          have hex : ∃ i, ∃ _ : i < es.length, v ∈ es[i] := by
            obtain ⟨e, he, hve⟩ := Set.mem_sUnion.mp (hw.vertexSet_eq ▸ hvP)
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from he)
            exact ⟨i, hi, hve⟩
          let i := Nat.find hex
          have hi : i < es.length := (Nat.find_spec hex).1
          have hvi : v ∈ es[i] := (Nat.find_spec hex).2
          have hmin_i : ∀ k (hk : k < i), v ∉ es[k] := fun k hk hvk ↦
            absurd (Nat.find_min' hex ⟨by omega, hvk⟩) (by omega)
          have hall_j : ∀ j (hj : j < es.length), v ∈ es[j] → j = i ∨ j = i + 1 := by
            intro j hj hvj
            by_contra hnot
            rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
            · exact hmin_i j hlt hvj
            · exact hnot (Or.inl rfl)
            · exact Set.disjoint_left.mp (hw.disjoint_of_add_two_le i j hi hj (by omega)) hvi hvj
          by_cases hi1 : ∃ h1 : i + 1 < es.length, v ∈ es[i + 1]
          · obtain ⟨h1, hvi1⟩ := hi1
            have hinc_v : K.incEdges v = {es[i], es[i + 1]} := by
              ext f
              simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              refine ⟨fun ⟨hf, hvf⟩ ↦ hf.elim (fun h ↦ (hv_not_abc (h ▸ hvf)).elim) fun hfP ↦ ?_,
                fun h ↦ h.elim (fun hf ↦ ⟨Or.inr (hf ▸ hw.edgeSet_eq ▸ List.getElem_mem hi),
                  hf ▸ hvi⟩) fun hf ↦ ⟨Or.inr (hf ▸ hw.edgeSet_eq ▸ List.getElem_mem h1),
                  hf ▸ hvi1⟩⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hw.edgeSet_eq ▸ hfP)
              rcases hall_j j hj hvf with rfl | rfl <;> simp
            have hne : es[i] ≠ es[i + 1] := fun h ↦
              (by omega : i ≠ i + 1) ((List.Nodup.getElem_inj_iff hw.nodup).mp h)
            exact Or.inr (by rw [Hypergraph.degree_def, hinc_v, Set.ncard_pair hne])
          · have hinc_v : K.incEdges v = {es[i]} := by
              ext f
              simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_insert_iff,
                Set.mem_singleton_iff]
              refine ⟨fun ⟨hf, hvf⟩ ↦ hf.elim (fun h ↦ (hv_not_abc (h ▸ hvf)).elim) fun hfP ↦ ?_,
                fun hf ↦ ⟨Or.inr (hf ▸ hw.edgeSet_eq ▸ List.getElem_mem hi), hf ▸ hvi⟩⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hw.edgeSet_eq ▸ hfP)
              rcases hall_j j hj hvf with rfl | rfl
              · rfl
              · exact (hi1 ⟨hj, hvf⟩).elim
            exact Or.inl (by rw [Hypergraph.degree_def, hinc_v, Set.ncard_singleton])
  have hdeg2_pair : ∀ {e₁ e₂ : Set V} {v : V}, e₁ ∈ E(K) → e₂ ∈ E(K) → e₁ ≠ e₂ →
      v ∈ e₁ → v ∈ e₂ → K.degree v = 2 := fun {e₁ e₂ v} he₁ he₂ hne hv₁ hv₂ ↦ by
    have hvV : v ∈ V(K) := K.mem_vertexSet_of_mem_edgeSet he₁ hv₁
    refine (hdeg_vert v hvV).resolve_left fun h1 ↦ ?_
    have hsub : ({e₁, e₂} : Set (Set V)) ⊆ K.incEdges v := Set.insert_subset
      (Hypergraph.mem_incEdges_iff.mpr ⟨he₁, hv₁⟩)
      (Set.singleton_subset_iff.mpr (Hypergraph.mem_incEdges_iff.mpr ⟨he₂, hv₂⟩))
    have hle := Set.ncard_le_ncard hsub (K.finite_incEdges hVK_fin v)
    rw [Set.ncard_pair hne, ← Hypergraph.degree_def, h1] at hle; omega
  have hedge_deg1 : ∀ e ∈ E(K), {v ∈ e | K.degree v = 1}.ncard = 1 := fun e he ↦ by
    rw [hEK, Set.mem_insert_iff] at he
    rcases he with rfl | heP
    · have heq : {v ∈ ({a, b, c} : Set V) | K.degree v = 1} = {c} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hv, hd⟩ ↦ ?_, fun h ↦ ⟨Or.inr (Or.inr h), h ▸ hdc⟩⟩
        rcases hv with rfl | rfl | rfl <;> first | omega | rfl
      rw [heq, Set.ncard_singleton]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hw.edgeSet_eq ▸ heP)
      have hleft : ∃ p ∈ es[i], K.degree p = 2 ∧
          (i = 0 → p = a) ∧ (0 < i → p ∈ es[i - 1]'(by omega)) := by
        by_cases hi0 : i = 0
        · subst hi0; exact ⟨a, ha0, hda, fun _ ↦ rfl, by omega⟩
        · obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one (i - 1) (by omega))
          have hpm : p ∈ es[i - 1] ∧ p ∈ es[i - 1 + 1] :=
            (Set.mem_inter_iff _ _ _).mp (hp ▸ Set.mem_singleton p)
          have hpi : p ∈ es[i] := (by congr 1; omega : es[i - 1 + 1] = es[i]) ▸ hpm.2
          have hne_e : es[i - 1] ≠ es[i] := fun h ↦
            (by omega : i - 1 ≠ i) ((List.Nodup.getElem_inj_iff hw.nodup).mp h)
          exact ⟨p, hpi, hdeg2_pair (heK_of_idx (i - 1) (by omega)) (heK_of_idx i hi) hne_e
            hpm.1 hpi, fun h ↦ (hi0 h).elim, fun _ ↦ hpm.1⟩
      have hright : ∃ q ∈ es[i], K.degree q = 2 ∧
          (∀ h1 : i + 1 < es.length, q ∈ es[i + 1]'h1) ∧ (i = es.length - 1 → q = b) := by
        by_cases hil : i + 1 < es.length
        · obtain ⟨q, hq⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one i hil)
          have hqm : q ∈ es[i] ∧ q ∈ es[i + 1] :=
            (Set.mem_inter_iff _ _ _).mp (hq ▸ Set.mem_singleton q)
          have hne_e : es[i] ≠ es[i + 1] := fun h ↦
            (by omega : i ≠ i + 1) ((List.Nodup.getElem_inj_iff hw.nodup).mp h)
          exact ⟨q, hqm.1, hdeg2_pair (heK_of_idx i hi) (heK_of_idx (i + 1) hil) hne_e
            hqm.1 hqm.2, fun _ ↦ hqm.2, by omega⟩
        · have hil' : i = es.length - 1 := by omega
          exact ⟨b, hil' ▸ hbl, hdb, by omega, fun _ ↦ rfl⟩
      obtain ⟨p, hpi, hdp, hpa, hpprev⟩ := hleft
      obtain ⟨q, hqi, hdq, hqnext, hqb⟩ := hright
      have hpq : p ≠ q := by
        rintro rfl
        by_cases hi0 : i = 0
        · rw [hpa hi0] at hqnext
          exact absurd (ha_only (i + 1) (by omega) (hqnext (by omega))) (by omega)
        · by_cases hil : i + 1 < es.length
          · exact Set.disjoint_left.mp
              (hw.disjoint_of_add_two_le (i - 1) (i + 1) (by omega) hil (by omega))
              (hpprev (by omega)) (hqnext hil)
          · rw [hqb (by omega)] at hpprev
            exact absurd (hb_only (i - 1) (by omega) (hpprev (by omega))) (by omega)
      have hsub_pq : ({p, q} : Set V) ⊆ es[i] :=
        Set.insert_subset hpi (Set.singleton_subset_iff.mpr hqi)
      have hdiff1 : (es[i] \ {p, q}).ncard = 1 := by
        rw [Set.ncard_sdiff hsub_pq ((Set.finite_singleton q).insert p),
          h3 es[i] (List.getElem_mem hi), Set.ncard_pair hpq]
      obtain ⟨w, hw_eq⟩ := Set.ncard_eq_one.mp hdiff1
      have hwm : w ∈ es[i] ∧ w ≠ p ∧ w ≠ q := by
        have hm : w ∈ es[i] \ {p, q} := hw_eq ▸ Set.mem_singleton w
        exact ⟨hm.1, fun h ↦ hm.2 (Or.inl h), fun h ↦ hm.2 (Or.inr h)⟩
      have hw_not_abc : w ∉ ({a, b, c} : Set V) := by
        rintro (rfl | rfl | hwc)
        · exact hwm.2.1 (hpa (ha_only i hi hwm.1)).symm
        · exact hwm.2.2 (hqb (hb_only i hi hwm.1)).symm
        · exact hcP (P.mem_vertexSet_of_mem_edgeSet heP
            ((Set.mem_singleton_iff.mp hwc) ▸ hwm.1))
      have hw_only : ∀ j (hj : j < es.length), w ∈ es[j] → j = i := by
        intro j hj hwj
        rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
        · by_cases hj1 : j + 1 = i
          · subst hj1
            obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one j hi)
            have hpx : p = x := Set.mem_singleton_iff.mp
              (hx ▸ (⟨hpprev (Nat.succ_pos j), hpi⟩ : p ∈ es[j] ∩ es[j + 1]))
            have hwx : w = x := Set.mem_singleton_iff.mp
              (hx ▸ (⟨hwj, hwm.1⟩ : w ∈ es[j] ∩ es[j + 1]))
            exact (hwm.2.1 (hwx.trans hpx.symm)).elim
          · exact (Set.disjoint_left.mp
              (hw.disjoint_of_add_two_le j i hj hi (by omega)) hwj hwm.1).elim
        · rfl
        · by_cases hj1 : i + 1 = j
          · subst hj1
            obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (hw.inter_ncard_eq_one i hj)
            have hqx : q = x := Set.mem_singleton_iff.mp
              (hx ▸ (⟨hqi, hqnext hj⟩ : q ∈ es[i] ∩ es[i + 1]))
            have hwx : w = x := Set.mem_singleton_iff.mp
              (hx ▸ (⟨hwm.1, hwj⟩ : w ∈ es[i] ∩ es[i + 1]))
            exact (hwm.2.2 (hwx.trans hqx.symm)).elim
          · exact (Set.disjoint_left.mp
              (hw.disjoint_of_add_two_le i j hi hj (by omega)) hwm.1 hwj).elim
      have hdw : K.degree w = 1 := by
        have hinc_w : K.incEdges w = {es[i]} := by
          ext f; simp only [Hypergraph.mem_incEdges_iff, hEK, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          refine ⟨fun ⟨hf, hwf⟩ ↦ hf.elim (fun h ↦ (hw_not_abc (h ▸ hwf)).elim) fun hfP ↦ ?_,
            fun hf ↦ ⟨Or.inr (hf ▸ heP), hf ▸ hwm.1⟩⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hw.edgeSet_eq ▸ hfP)
          have hji := hw_only j hj hwf; subst hji; rfl
        rw [Hypergraph.degree_def, hinc_w, Set.ncard_singleton]
      have hset_eq : {v ∈ es[i] | K.degree v = 1} = {w} := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hve, hdv⟩ ↦ Set.mem_singleton_iff.mp (hw_eq ▸ ⟨hve, fun h ↦ ?_⟩),
          fun h ↦ h ▸ ⟨hwm.1, hdw⟩⟩
        rcases h with rfl | hvq
        · omega
        · rw [Set.mem_singleton_iff.mp hvq] at hdv; omega
      rw [hset_eq, Set.ncard_singleton]
  exact ⟨hsize, habc_not, hdeg_vert, hedge_deg1⟩

/-- Every hypergraph cycle has at least `3` edges. -/
theorem IsHypergraphCycle.three_le_size {K : Hypergraph V} (h : IsHypergraphCycle K) :
    3 ≤ K.size := by
  obtain ⟨P, a, b, c, es, h2, hrep, hcP, hVK, hEK⟩ := (isHypergraphCycle_def K).mp h
  obtain ⟨hsize, -⟩ := cycle_repr_props h2 hrep hcP hVK hEK
  omega

/-- Every vertex of a hypergraph cycle has degree `1` or `2`. -/
theorem IsHypergraphCycle.degree_eq_one_or_two {K : Hypergraph V} (h : IsHypergraphCycle K)
    {v : V} (hv : v ∈ V(K)) : K.degree v = 1 ∨ K.degree v = 2 := by
  obtain ⟨P, a, b, c, es, h2, hrep, hcP, hVK, hEK⟩ := (isHypergraphCycle_def K).mp h
  exact (cycle_repr_props h2 hrep hcP hVK hEK).2.2.1 v hv

/-- Every edge of a hypergraph cycle contains exactly one vertex of degree `1`. -/
theorem IsHypergraphCycle.ncard_degree_one_eq_one {K : Hypergraph V} (h : IsHypergraphCycle K)
    {e : Set V} (he : e ∈ E(K)) : {v ∈ e | K.degree v = 1}.ncard = 1 := by
  obtain ⟨P, a, b, c, es, h2, hrep, hcP, hVK, hEK⟩ := (isHypergraphCycle_def K).mp h
  exact (cycle_repr_props h2 hrep hcP hVK hEK).2.2.2 e he

private lemma exists_hamiltonian_cycle_of_two_regular {α : Type*} [Finite α] [Nonempty α]
    (G : SimpleGraph α) (hc : G.Connected) (hdeg : ∀ x : α, (G.neighborSet x).ncard = 2) :
    ∃ L : List α, 3 ≤ L.length ∧ L.Nodup ∧ (∀ x : α, x ∈ L) ∧
      (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) ∧
      ∀ (hpos : 0 < L.length), G.Adj L[L.length - 1] L[0] := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let IsWalkList : List α → Prop := fun L ↦
    2 ≤ L.length ∧ L.Nodup ∧ ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]
  have hS_ne : ∃ L : List α, IsWalkList L := by
    let v₀ : α := Classical.arbitrary α
    obtain ⟨v₁, hv₁⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet v₀))).mp
      (by rw [hdeg v₀]; decide)
    have hadj : G.Adj v₀ v₁ := (G.mem_neighborSet _ _).mp hv₁
    refine ⟨[v₀, v₁], by simp,
      List.nodup_cons.mpr ⟨by simp [G.ne_of_adj hadj], List.nodup_singleton _⟩, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by simp at hi; omega
    exact hadj
  let S : Set ℕ := {k | ∃ L : List α, IsWalkList L ∧ L.length = k}
  have hS_bdd : ∀ k ∈ S, k ≤ Fintype.card α := by
    rintro k ⟨L, ⟨_, hnd, _⟩, rfl⟩
    exact hnd.length_le_card
  have hS_fin : S.Finite := (Set.finite_le_nat (Fintype.card α)).subset hS_bdd
  obtain ⟨L₀, hL₀⟩ := hS_ne
  obtain ⟨m, hm_fin, hm_max⟩ := hS_fin.toFinset.exists_max_image id
    ⟨L₀.length, hS_fin.mem_toFinset.mpr ⟨L₀, hL₀, rfl⟩⟩
  obtain ⟨L, ⟨hL2, hLnd, hLadj⟩, hLlen⟩ := hS_fin.mem_toFinset.mp hm_fin
  have hmax : ∀ L' : List α, IsWalkList L' → L'.length ≤ L.length := fun L' hL' ↦ by
    simpa [hLlen] using hm_max L'.length (hS_fin.mem_toFinset.mpr ⟨L', hL', rfl⟩)
  let u := L[L.length - 1]'(by omega)
  let u' := L[L.length - 2]'(by omega)
  have hu'u : G.Adj u' u := by
    have h := hLadj (L.length - 2) (by omega)
    simpa [u, u', show L.length - 2 + 1 = L.length - 1 by omega] using h
  have hu'_mem : u' ∈ G.neighborSet u := (G.mem_neighborSet _ _).mpr hu'u.symm
  have hdiff_pos : 0 < (G.neighborSet u \ {u'}).ncard := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu'_mem) (Set.finite_singleton _),
      hdeg u, Set.ncard_singleton]
    decide
  obtain ⟨w, hwu, hwu'⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet u \ {u'}))).mp hdiff_pos
  have huw : G.Adj u w := (G.mem_neighborSet _ _).mp hwu
  have hw_mem : w ∈ L := by
    by_contra hw_not
    have hnd' : (L ++ [w]).Nodup := List.nodup_append.mpr
      ⟨hLnd, List.nodup_singleton w, fun a ha b hb heq ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact hw_not (heq ▸ ha)⟩
    have hadj' : ∀ i (hi : i + 1 < (L ++ [w]).length),
        G.Adj (L ++ [w])[i] (L ++ [w])[i + 1] := fun i hi ↦ by
      rw [List.length_append, List.length_singleton] at hi
      by_cases hiL : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hiL]
        exact hLadj i hiL
      · have hieq : i = L.length - 1 := by omega
        subst hieq
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simpa [u, show L.length - 1 + 1 - L.length = 0 by omega] using huw
    have hle := hmax (L ++ [w]) ⟨by simp; omega, hnd', hadj'⟩
    simp at hle
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw_mem
  have hj_ne_last : j ≠ L.length - 1 := fun h ↦ by
    have heq : L[j] = u := by congr 1
    exact G.ne_of_adj huw heq.symm
  have hj_ne_prev : j ≠ L.length - 2 := fun h ↦
    hwu' (by simp only [Set.mem_singleton_iff, u']; congr 1)
  have hj0 : j = 0 := by
    by_contra hj_pos
    have hj_lt : j + 1 < L.length - 1 := by omega
    have hsub : ({L[j - 1], L[j + 1], u} : Set α) ⊆ G.neighborSet L[j] := by
      rintro z (rfl | rfl | hzu)
      · rw [G.mem_neighborSet]; have h := hLadj (j - 1) (by omega)
        simpa [show j - 1 + 1 = j by omega] using h.symm
      · rw [G.mem_neighborSet]; exact hLadj j (by omega)
      · rw [Set.mem_singleton_iff.mp hzu, G.mem_neighborSet]; exact huw.symm
    have h12 : L[j - 1] ≠ L[j + 1] := fun h ↦
      (by omega : j - 1 ≠ j + 1) ((List.Nodup.getElem_inj_iff hLnd).mp h)
    have h1u : L[j - 1] ≠ u := fun h ↦
      (by omega : j - 1 ≠ L.length - 1) ((List.Nodup.getElem_inj_iff hLnd).mp h)
    have h2u : L[j + 1] ≠ u := fun h ↦
      (by omega : j + 1 ≠ L.length - 1) ((List.Nodup.getElem_inj_iff hLnd).mp h)
    have h3 : ({L[j - 1], L[j + 1], u} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h1u]) ((Set.finite_singleton u).insert _),
        Set.ncard_pair h2u]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite (G.neighborSet L[j]))
    rw [h3, hdeg L[j]] at hle
    omega
  subst hj0
  have hlen3 : 3 ≤ L.length := by
    by_contra hlt; have : L.length - 2 = 0 := by omega
    exact hj_ne_prev this.symm
  have hall_L : ∀ x : α, x ∈ L := by
    have hclosed : ∀ x ∈ L, ∀ y : α, G.Adj x y → y ∈ L := by
      intro x hx y hxy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hex_pair : ∃ a b : α, a ∈ L ∧ b ∈ L ∧ a ≠ b ∧
          a ∈ G.neighborSet L[k] ∧ b ∈ G.neighborSet L[k] := by
        by_cases hk0 : k = 0
        · subst hk0
          refine ⟨L[1], L[L.length - 1], List.getElem_mem (by omega),
            List.getElem_mem (by omega), fun h ↦ (by omega : 1 ≠ L.length - 1)
              ((List.Nodup.getElem_inj_iff hLnd).mp h),
            (G.mem_neighborSet _ _).mpr (hLadj 0 (by omega)),
            (G.mem_neighborSet _ _).mpr huw.symm⟩
        · by_cases hkl : k + 1 < L.length
          · refine ⟨L[k - 1], L[k + 1], List.getElem_mem (by omega),
              List.getElem_mem hkl, fun h ↦ (by omega : k - 1 ≠ k + 1)
                ((List.Nodup.getElem_inj_iff hLnd).mp h),
              (G.mem_neighborSet _ _).mpr (by
                have h := hLadj (k - 1) (by omega)
                simpa [show k - 1 + 1 = k by omega] using h.symm),
              (G.mem_neighborSet _ _).mpr (hLadj k hkl)⟩
          · have hkeq : k = L.length - 1 := by omega
            subst hkeq
            refine ⟨L[L.length - 2], L[0], List.getElem_mem (by omega),
              List.getElem_mem (by omega), fun h ↦ (by omega : L.length - 2 ≠ 0)
                ((List.Nodup.getElem_inj_iff hLnd).mp h),
              (G.mem_neighborSet _ _).mpr hu'u.symm,
              (G.mem_neighborSet _ _).mpr huw⟩
      obtain ⟨a, b, haL, hbL, hab, haN, hbN⟩ := hex_pair
      have hN_eq : ({a, b} : Set α) = G.neighborSet L[k] := Set.eq_of_subset_of_ncard_le
        (Set.insert_subset haN (Set.singleton_subset_iff.mpr hbN))
        (by rw [Set.ncard_pair hab, hdeg L[k]]) (Set.toFinite _)
      have hyN : y ∈ ({a, b} : Set α) := hN_eq.symm ▸ (G.mem_neighborSet _ _).mpr hxy
      exact hyN.elim (fun h ↦ h ▸ haL) fun h ↦ Set.mem_singleton_iff.mp h ▸ hbL
    intro x
    have hrel := (SimpleGraph.reachable_iff_reflTransGen L[0] x).mp (hc.preconnected L[0] x)
    induction hrel with
    | refl => exact List.getElem_mem (by omega)
    | tail _ hadj ih => exact hclosed _ ih _ hadj
  exact ⟨L, hlen3, hLnd, hall_L, hLadj, fun _ ↦ huw⟩

private lemma cycle_of_deg_conditions {K : Hypergraph V} (hV : V(K).Finite)
    (hc : K.IsConnected) (hlin : K.IsLinear) (hsize : 3 ≤ K.size) (hu : K.IsUniform 3)
    (hdeg12 : ∀ v ∈ V(K), K.degree v = 1 ∨ K.degree v = 2)
    (huniq1 : ∀ e ∈ E(K), {v ∈ e | K.degree v = 1}.ncard = 1) : IsHypergraphCycle K := by
  classical
  let V₂ : Set V := {v ∈ V(K) | K.degree v = 2}
  have hV₂_fin : V₂.Finite := hV.subset fun _ h ↦ h.1
  have hedge_V₂ : ∀ {e : Set V}, e ∈ E(K) → (e ∩ V₂).ncard = 2 := fun {e} he ↦ by
    have hef := hu.finite_of_mem he
    have he1 : {v ∈ e | K.degree v = 1} ∪ (e ∩ V₂) = e := by
      ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, V₂]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hve ↦ ?_⟩
      have hvV := K.mem_vertexSet_of_mem_edgeSet he hve
      rcases hdeg12 v hvV with hd1 | hd2
      · exact Or.inl ⟨hve, hd1⟩
      · exact Or.inr ⟨hve, hvV, hd2⟩
    have hdisj : Disjoint {v ∈ e | K.degree v = 1} (e ∩ V₂) := by
      rw [Set.disjoint_left]; intro v h1 h2; have := h1.2; have := h2.2.2; omega
    have hadd := Set.ncard_union_eq hdisj (hef.subset fun _ h ↦ h.1) (hef.inter_of_left V₂)
    rw [he1, hu.ncard_eq he, huniq1 e he] at hadd
    omega
  have hV₂_ne : V₂.Nonempty := by
    have hE_ne : E(K).Nonempty := (Set.ncard_pos (K.finite_edgeSet_of_finite_vertexSet hV)).mp
      (by rw [← Hypergraph.size_def]; omega)
    obtain ⟨e, he⟩ := hE_ne
    obtain ⟨w, hw⟩ := (Set.ncard_pos ((hu.finite_of_mem he).inter_of_left V₂)).mp
      (by rw [hedge_V₂ he]; decide)
    exact ⟨w, hw.2⟩
  let _ : Finite V₂ := hV₂_fin.to_subtype
  let _ : Nonempty V₂ := ⟨⟨hV₂_ne.choose, hV₂_ne.choose_spec⟩⟩
  let G : SimpleGraph V₂ :=
    { Adj := fun x y ↦ x ≠ y ∧ ∃ e ∈ E(K), x.1 ∈ e ∧ y.1 ∈ e
      symm := ⟨fun _ _ ⟨hne, e, he, hx, hy⟩ ↦ ⟨hne.symm, e, he, hy, hx⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hG_deg : ∀ x : V₂, (G.neighborSet x).ncard = 2 := fun x ↦ by
    obtain ⟨e₁, e₂, he12, hinc⟩ := Set.ncard_eq_two.mp (Hypergraph.degree_def K x.1 ▸ x.2.2)
    have hex_y : ∀ e ∈ K.incEdges x.1, ∃ y : V₂, y ≠ x ∧ y.1 ∈ e ∧
        ∀ z : V₂, z ≠ x → z.1 ∈ e → z = y := fun e he ↦ by
      obtain ⟨heE, hxe⟩ := Hypergraph.mem_incEdges_iff.mp he
      have hdiff1 : ((e ∩ V₂) \ {x.1}).ncard = 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem (⟨hxe, x.2⟩ : x.1 ∈ e ∩ V₂), hedge_V₂ heE]
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdiff1
      have hwm : w ∈ (e ∩ V₂) \ {x.1} := by rw [hw]; exact Set.mem_singleton w
      refine ⟨⟨w, hwm.1.2⟩, fun h ↦ hwm.2 (congrArg Subtype.val h), hwm.1.1,
        fun z hzx hze ↦ Subtype.ext (Set.mem_singleton_iff.mp
          (hw ▸ (⟨⟨hze, z.2⟩, fun h ↦ hzx (Subtype.ext h)⟩ : z.1 ∈ (e ∩ V₂) \ {x.1})))⟩
    obtain ⟨y₁, hy₁x, hy₁e, hy₁_uniq⟩ := hex_y e₁ (hinc ▸ Set.mem_insert e₁ {e₂})
    obtain ⟨y₂, hy₂x, hy₂e, hy₂_uniq⟩ := hex_y e₂ (hinc ▸ Set.mem_insert_of_mem e₁ rfl)
    have ⟨he₁E, hxe₁⟩ := Hypergraph.mem_incEdges_iff.mp (hinc ▸ Set.mem_insert e₁ {e₂})
    have ⟨he₂E, hxe₂⟩ := Hypergraph.mem_incEdges_iff.mp (hinc ▸ Set.mem_insert_of_mem e₁ rfl)
    have hy12 : y₁ ≠ y₂ := fun heq ↦ hy₁x (Subtype.ext (hlin.inter_subsingleton he₁E he₂E he12
      ⟨hy₁e, heq ▸ hy₂e⟩ ⟨hxe₁, hxe₂⟩))
    have hN_eq : G.neighborSet x = {y₁, y₂} := by
      ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxz, e, heE, hxe, hze⟩ ↦ ?_, fun h ↦ ?_⟩
      · have he_mem : e ∈ ({e₁, e₂} : Set (Set V)) :=
          hinc ▸ Hypergraph.mem_incEdges_iff.mpr ⟨heE, hxe⟩
        rcases he_mem with rfl | h_e₂
        · exact Or.inl (hy₁_uniq z hxz.symm hze)
        · rw [Set.mem_singleton_iff.mp h_e₂] at hze
          exact Or.inr (hy₂_uniq z hxz.symm hze)
      · rcases h with rfl | rfl
        · exact ⟨hy₁x.symm, e₁, he₁E, hxe₁, hy₁e⟩
        · exact ⟨hy₂x.symm, e₂, he₂E, hxe₂, hy₂e⟩
    rw [hN_eq, Set.ncard_pair hy12]
  have hG_conn : G.Connected := by
    have hwalk_reach : ∀ n : ℕ, ∀ {u v : V} (hu : u ∈ V₂) (hv : v ∈ V₂) (w : K.Walk u v),
        w.length ≤ n → Relation.ReflTransGen G.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro u v hu hv w hlen
        cases w with
        | nil _ => exact .refl
        | @cons _ z _ e he hux hzx huz p =>
          by_cases hz : z ∈ V₂
          · have hadj : G.Adj ⟨u, hu⟩ ⟨z, hz⟩ :=
              ⟨fun h ↦ huz (congrArg Subtype.val h), e, he, hux, hzx⟩
            have htail := ih p.length (by simp at hlen; omega) hz hv p le_rfl
            exact Relation.ReflTransGen.head hadj htail
          · have hdz : K.degree z = 1 :=
              (hdeg12 z (K.mem_vertexSet_of_mem_edgeSet he hzx)).resolve_right fun h2 ↦
                hz ⟨K.mem_vertexSet_of_mem_edgeSet he hzx, h2⟩
            have hzv : z ≠ v := fun h ↦ hz (h ▸ hv)
            cases p with
            | nil _ => exact (hzv rfl).elim
            | @cons _ w' _ e' he' hze' hwx' hzw' p' =>
              obtain ⟨f, hf⟩ := Set.ncard_eq_one.mp (Hypergraph.degree_def K z ▸ hdz)
              have hee' : e = e' :=
                (Set.mem_singleton_iff.mp (hf ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he, hzx⟩)).trans
                  (Set.mem_singleton_iff.mp
                    (hf ▸ Hypergraph.mem_incEdges_iff.mpr ⟨he', hze'⟩)).symm
              have hwe : w' ∈ e := hee' ▸ hwx'
              by_cases huw : u = w'
              · subst huw
                exact ih p'.length (by simp at hlen; omega) hu hv p' le_rfl
              · let q : K.Walk u v := .cons e he hux hwe huw p'
                exact ih q.length (by simp [q] at hlen ⊢; omega) hu hv q le_rfl
    refine ⟨fun x y ↦ (SimpleGraph.reachable_iff_reflTransGen x y).mpr ?_⟩
    obtain ⟨w⟩ := (Hypergraph.isConnected_iff_exists_walk.mp hc).2 x.2.1 y.2.1
    exact hwalk_reach w.length x.2 y.2 w le_rfl
  obtain ⟨L, hL3, hLnd, hLall, hLadj, hLclose⟩ :=
    exists_hamiltonian_cycle_of_two_regular G hG_conn hG_deg
  set k := L.length
  have hk3 : 3 ≤ k := hL3
  let vtx : Fin k → V₂ := fun i ↦ L[i.1]
  have hvtx_inj : Function.Injective vtx := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hij)
  have hvtx_val_inj : ∀ {i j : Fin k}, (vtx i).1 = (vtx j).1 → i = j := fun hij ↦
    hvtx_inj (Subtype.ext hij)
  let nextIdx : Fin k → Fin k := fun i ↦ if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
  let prevIdx : Fin k → Fin k := fun i ↦
    if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨k - 1, by omega⟩
  have hnext_val : ∀ i : Fin k, (nextIdx i).1 = if i.1 + 1 < k then i.1 + 1 else 0 := fun i ↦ by
    dsimp only [nextIdx]; split_ifs <;> rfl
  have hprev_val : ∀ i : Fin k, (prevIdx i).1 = if 0 < i.1 then i.1 - 1 else k - 1 := fun i ↦ by
    dsimp only [prevIdx]; split_ifs <;> rfl
  have hnext_prev : ∀ i : Fin k, nextIdx (prevIdx i) = i := fun i ↦ by
    apply Fin.ext; rw [hnext_val, hprev_val]; split_ifs <;> omega
  have hprev_next_ne : ∀ i : Fin k, prevIdx i ≠ nextIdx i := fun i h ↦ by
    have hval := congrArg Fin.val h
    rw [hprev_val, hnext_val] at hval; split_ifs at hval <;> omega
  have hi_ne_next : ∀ i : Fin k, i ≠ nextIdx i := fun i h ↦ by
    have hval := congrArg Fin.val h
    rw [hnext_val] at hval; split_ifs at hval <;> omega
  have hG_next : ∀ i : Fin k, G.Adj (vtx i) (vtx (nextIdx i)) := fun i ↦ by
    dsimp only [vtx, nextIdx]; split_ifs with h
    · exact hLadj i.1 h
    · have h1 : i.1 = k - 1 := by omega
      have hL_eq : L[i.1] = L[k - 1] := by congr 1
      rw [hL_eq]; exact hLclose (by omega)
  let edgeAtIdx : Fin k → Set V := fun i ↦ (hG_next i).2.choose
  have hedge_spec : ∀ i : Fin k, edgeAtIdx i ∈ E(K) ∧
      (vtx i).1 ∈ edgeAtIdx i ∧ (vtx (nextIdx i)).1 ∈ edgeAtIdx i := fun i ↦
    (hG_next i).2.choose_spec
  have hedge_inter : ∀ i : Fin k,
      edgeAtIdx i ∩ V₂ = {(vtx i).1, (vtx (nextIdx i)).1} := fun i ↦ by
    have hne : (vtx i).1 ≠ (vtx (nextIdx i)).1 := fun h ↦
      hi_ne_next i (hvtx_val_inj h)
    have hsub : ({(vtx i).1, (vtx (nextIdx i)).1} : Set V) ⊆ edgeAtIdx i ∩ V₂ :=
      Set.insert_subset ⟨(hedge_spec i).2.1, (vtx i).2⟩
        (Set.singleton_subset_iff.mpr ⟨(hedge_spec i).2.2, (vtx (nextIdx i)).2⟩)
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair hne, hedge_V₂ (hedge_spec i).1])
      ((hu.finite_of_mem (hedge_spec i).1).inter_of_left V₂)).symm
  have hedge_inj : Function.Injective edgeAtIdx := fun i j hij ↦ by
    by_contra hne
    have hpair : ({vtx i, vtx (nextIdx i)} : Set V₂) = {vtx j, vtx (nextIdx j)} := by
      ext z; have := Set.ext_iff.mp (congrArg (· ∩ V₂) hij) z.1
      simp only [hedge_inter, Set.mem_insert_iff, Set.mem_singleton_iff,
        Subtype.ext_iff] at this ⊢
      exact this
    have hi_in : vtx i ∈ ({vtx j, vtx (nextIdx j)} : Set V₂) := hpair ▸ Set.mem_insert _ _
    have hin_in : vtx (nextIdx i) ∈ ({vtx j, vtx (nextIdx j)} : Set V₂) :=
      hpair ▸ Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_in hin_in
    rcases hi_in with h1 | h1 <;> rcases hin_in with h2 | h2
    · exact hi_ne_next i ((hvtx_inj h1).trans (hvtx_inj h2).symm)
    · exact hne (hvtx_inj h1)
    · have h1v := congrArg Fin.val (hvtx_inj h1)
      have h2v := congrArg Fin.val (hvtx_inj h2)
      rw [hnext_val] at h1v h2v; split_ifs at h1v h2v <;> omega
    · exact hi_ne_next i ((hvtx_inj h1).trans (hvtx_inj h2).symm)
  have hedge_surj : ∀ e ∈ E(K), ∃ i : Fin k, edgeAtIdx i = e := fun e he ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      (Set.one_lt_ncard (hs := (hu.finite_of_mem he).inter_of_left V₂)).mp
        (by rw [hedge_V₂ he]; decide)
    let x' : V₂ := ⟨x, hx.2⟩; let y' : V₂ := ⟨y, hy.2⟩
    have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
    obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp (hLall x')
    let i' : Fin k := ⟨i, hi⟩
    have hvtx_eq : vtx i' = x' := hLi
    have hvx : (vtx i').1 = x := congrArg Subtype.val hvtx_eq
    have hyN : y' ∈ G.neighborSet (vtx i') := (G.mem_neighborSet _ _).mpr
      ⟨hvtx_eq.symm ▸ hx'y', e, he, hvx.symm ▸ hx.1, hy.1⟩
    have hprevN : vtx (prevIdx i') ∈ G.neighborSet (vtx i') := (G.mem_neighborSet _ _).mpr
      (by have := hG_next (prevIdx i'); rw [hnext_prev] at this; exact this.symm)
    have hnextN : vtx (nextIdx i') ∈ G.neighborSet (vtx i') :=
      (G.mem_neighborSet _ _).mpr (hG_next i')
    have hpair_ne : vtx (prevIdx i') ≠ vtx (nextIdx i') := fun h ↦
      hprev_next_ne i' (hvtx_inj h)
    have hN_eq : G.neighborSet (vtx i') = {vtx (prevIdx i'), vtx (nextIdx i')} :=
      (Set.eq_of_subset_of_ncard_le
        (Set.insert_subset hprevN (Set.singleton_subset_iff.mpr hnextN))
        (by rw [Set.ncard_pair hpair_ne, hG_deg (vtx i')]) (Set.toFinite _)).symm
    have hy_mem : y' ∈ ({vtx (prevIdx i'), vtx (nextIdx i')} : Set V₂) := hN_eq ▸ hyN
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_mem
    rcases hy_mem with hyp | hyn
    · refine ⟨prevIdx i', ?_⟩
      by_contra hne
      have hvy : y = (vtx (prevIdx i')).1 := congrArg Subtype.val hyp
      have hx_mem : x ∈ edgeAtIdx (prevIdx i') := by
        rw [← hvx]; have h := (hedge_spec (prevIdx i')).2.2; rwa [hnext_prev] at h
      have hy_mem' : y ∈ edgeAtIdx (prevIdx i') := by
        rw [hvy]; exact (hedge_spec (prevIdx i')).2.1
      exact hxy (hlin.inter_subsingleton (hedge_spec (prevIdx i')).1 he hne
        ⟨hx_mem, hx.1⟩ ⟨hy_mem', hy.1⟩)
    · refine ⟨i', ?_⟩
      by_contra hne
      have hvy : y = (vtx (nextIdx i')).1 := congrArg Subtype.val hyn
      have hx_mem : x ∈ edgeAtIdx i' := by rw [← hvx]; exact (hedge_spec i').2.1
      have hy_mem' : y ∈ edgeAtIdx i' := by rw [hvy]; exact (hedge_spec i').2.2
      exact hxy (hlin.inter_subsingleton (hedge_spec i').1 he hne ⟨hx_mem, hx.1⟩ ⟨hy_mem', hy.1⟩)
  let es : List (Set V) := List.ofFn fun j : Fin (k - 1) ↦ edgeAtIdx ⟨j.1, by omega⟩
  have hes_len : es.length = k - 1 := List.length_ofFn
  have hes_get : ∀ i (hi : i < es.length), es[i] = edgeAtIdx ⟨i, by omega⟩ := fun i hi ↦ by
    simp only [es, List.getElem_ofFn]
  let P := walkHypergraph es
  have hes_nd : es.Nodup := List.nodup_ofFn.mpr fun i j hij ↦
    Fin.ext (congrArg (Fin.val : Fin k → ℕ) (hedge_inj hij))
  have hwalk : FormsLinearSimpleWalk P es := by
    refine formsLinearSimpleWalk_mk (List.length_pos_iff.mp (by omega)) hes_nd
      (fun e he ↦ ?_) (walkHypergraph_vertexSet es) (walkHypergraph_edgeSet es)
      (fun i hi ↦ ?_) (fun i j hi hj hij ↦ ?_)
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
      rw [hes_get r hr]
      have heE := (hedge_spec ⟨r, by omega⟩).1
      exact ⟨hu.finite_of_mem heE, (Set.ncard_pos (hu.finite_of_mem heE)).mp
        (by rw [hu.ncard_eq heE]; decide)⟩
    · rw [hes_get i (by omega), hes_get (i + 1) hi]
      let i' : Fin k := ⟨i, by omega⟩
      let i1' : Fin k := ⟨i + 1, by omega⟩
      have hne_e : edgeAtIdx i' ≠ edgeAtIdx i1' := fun h ↦ by
        have hval : i = i + 1 := congrArg Fin.val (hedge_inj h)
        omega
      have hnext_eq : nextIdx i' = i1' := by
        apply Fin.ext; change (nextIdx i').1 = i + 1
        rw [hnext_val]; dsimp only [i']; split_ifs <;> omega
      have hxm : (vtx i1').1 ∈ edgeAtIdx i' ∩ edgeAtIdx i1' :=
        ⟨hnext_eq ▸ (hedge_spec i').2.2, (hedge_spec i1').2.1⟩
      have heq : edgeAtIdx i' ∩ edgeAtIdx i1' = {(vtx i1').1} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hxm, fun z hz ↦
          hlin.inter_subsingleton (hedge_spec i').1 (hedge_spec i1').1 hne_e hz hxm⟩
      rw [heq, Set.ncard_singleton]
    · rw [hes_get i hi, hes_get j hj, Set.disjoint_left]
      intro z hzi hzj
      let i' : Fin k := ⟨i, by omega⟩; let j' : Fin k := ⟨j, by omega⟩
      have hne_e : edgeAtIdx i' ≠ edgeAtIdx j' := fun h ↦ by
        have hval : i = j := congrArg Fin.val (hedge_inj h)
        omega
      have hdz2 : K.degree z = 2 := by
        refine (hdeg12 z (K.mem_vertexSet_of_mem_edgeSet (hedge_spec i').1 hzi)).resolve_left
          fun h1 ↦ ?_
        have hsub : ({edgeAtIdx i', edgeAtIdx j'} : Set (Set V)) ⊆ K.incEdges z :=
          Set.insert_subset (Hypergraph.mem_incEdges_iff.mpr ⟨(hedge_spec i').1, hzi⟩)
            (Set.singleton_subset_iff.mpr
              (Hypergraph.mem_incEdges_iff.mpr ⟨(hedge_spec j').1, hzj⟩))
        have hle := Set.ncard_le_ncard hsub (K.finite_incEdges hV z)
        rw [Set.ncard_pair hne_e, ← Hypergraph.degree_def, h1] at hle; omega
      have hzV₂ : z ∈ V₂ := ⟨K.mem_vertexSet_of_mem_edgeSet (hedge_spec i').1 hzi, hdz2⟩
      have hz_i : z ∈ ({(vtx i').1, (vtx (nextIdx i')).1} : Set V) :=
        hedge_inter i' ▸ ⟨hzi, hzV₂⟩
      have hz_j : z ∈ ({(vtx j').1, (vtx (nextIdx j')).1} : Set V) :=
        hedge_inter j' ▸ ⟨hzj, hzV₂⟩
      have hni : (nextIdx i').1 = i + 1 := by
        rw [hnext_val]; dsimp only [i']; split_ifs <;> omega
      have hnj : (nextIdx j').1 = j + 1 := by
        rw [hnext_val]; dsimp only [j']; split_ifs <;> omega
      rcases hz_i with h1 | h1 <;> rcases hz_j with h2 | h2
      · have hval : i = j := congrArg Fin.val (hvtx_val_inj (h1.symm.trans h2)); omega
      · have hval : i = (nextIdx j').1 :=
          congrArg Fin.val (hvtx_val_inj (h1.symm.trans (Set.mem_singleton_iff.mp h2)))
        omega
      · have hval : (nextIdx i').1 = j :=
          congrArg Fin.val (hvtx_val_inj ((Set.mem_singleton_iff.mp h1).symm.trans h2))
        omega
      · have hval : (nextIdx i').1 = (nextIdx j').1 := congrArg Fin.val
          (hvtx_val_inj ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)))
        omega
  let i₀ : Fin k := ⟨0, by omega⟩
  let i_last : Fin k := ⟨k - 1, by omega⟩
  let a := (vtx i₀).1
  let b := (vtx i_last).1
  have hab : a ≠ b := fun h ↦ by
    have hval : 0 = k - 1 := congrArg Fin.val (hvtx_val_inj h)
    omega
  let e_last := edgeAtIdx i_last
  have he_lastE : e_last ∈ E(K) := (hedge_spec i_last).1
  have hnext_last : nextIdx i_last = i₀ := by
    apply Fin.ext; change (nextIdx i_last).1 = 0
    rw [hnext_val]; dsimp only [i_last]; split_ifs <;> omega
  have ha_last : a ∈ e_last :=
    show (vtx i₀).1 ∈ edgeAtIdx i_last from hnext_last ▸ (hedge_spec i_last).2.2
  have hb_last : b ∈ e_last := (hedge_spec i_last).2.1
  obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp (huniq1 e_last he_lastE)
  have hc_mem : c ∈ {v ∈ e_last | K.degree v = 1} := by rw [hc_eq]; exact Set.mem_singleton c
  have hcm : c ∈ e_last ∧ K.degree c = 1 := hc_mem
  have hca : c ≠ a := fun h ↦ by
    have ha2 : K.degree a = 2 := (vtx i₀).2.2
    rw [← h, hcm.2] at ha2; omega
  have hcb : c ≠ b := fun h ↦ by
    have hb2 : K.degree b = 2 := (vtx i_last).2.2
    rw [← h, hcm.2] at hb2; omega
  have he_last_eq : e_last = {a, b, c} := by
    have hsub : ({a, b, c} : Set V) ⊆ e_last :=
      Set.insert_subset ha_last (Set.insert_subset hb_last (Set.singleton_subset_iff.mpr hcm.1))
    have h3 : ({a, b, c} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hca.symm])
        ((Set.finite_singleton c).insert b), Set.ncard_pair hcb.symm]
    exact (Set.eq_of_subset_of_ncard_le hsub (h3 ▸ (hu.ncard_eq he_lastE).le)
      (hu.finite_of_mem he_lastE)).symm
  have hc_not_es : ∀ i (hi : i < es.length), c ∉ es[i] := fun i hi hci ↦ by
    rw [hes_get i hi] at hci
    have hne : edgeAtIdx ⟨i, by omega⟩ ≠ e_last := fun h ↦ by
      have hval : i = k - 1 := congrArg Fin.val (hedge_inj h)
      omega
    have hsub : ({edgeAtIdx ⟨i, by omega⟩, e_last} : Set (Set V)) ⊆ K.incEdges c :=
      Set.insert_subset (Hypergraph.mem_incEdges_iff.mpr ⟨(hedge_spec ⟨i, by omega⟩).1, hci⟩)
        (Set.singleton_subset_iff.mpr (Hypergraph.mem_incEdges_iff.mpr ⟨he_lastE, hcm.1⟩))
    have hle := Set.ncard_le_ncard hsub (K.finite_incEdges hV c)
    rw [Set.ncard_pair hne, ← Hypergraph.degree_def, hcm.2] at hle; omega
  have hcP : c ∉ V(P) := by
    rw [walkHypergraph_vertexSet, Set.mem_sUnion]; rintro ⟨e, he, hce⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from he)
    exact hc_not_es i hi hce
  have ha0 : a ∈ es[0]'(by omega) := by rw [hes_get 0 (by omega)]; exact (hedge_spec i₀).2.1
  have hbl : b ∈ es[es.length - 1]'(by omega) := by
    rw [hes_get (es.length - 1) (by omega)]
    have heq : nextIdx ⟨es.length - 1, by omega⟩ = i_last := by
      apply Fin.ext; change (nextIdx ⟨es.length - 1, by omega⟩).1 = k - 1
      simp only [hnext_val]; split_ifs <;> omega
    exact show (vtx i_last).1 ∈ edgeAtIdx ⟨es.length - 1, by omega⟩ from
      heq ▸ (hedge_spec ⟨es.length - 1, by omega⟩).2.2
  have hrep : RepresentsABChain P a b es := by
    rw [representsABChain_def]
    refine ⟨by omega, hab, hwalk, fun e he ↦ ?_, ha0, fun i hi hai ↦ ?_, hbl, fun i hi hbi ↦ ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
      rw [hes_get r hr]; exact hu.ncard_eq (hedge_spec ⟨r, by omega⟩).1
    · rw [hes_get i hi] at hai
      have hm : (vtx i₀).1 ∈ edgeAtIdx ⟨i, by omega⟩ ∩ V₂ := ⟨hai, (vtx i₀).2⟩
      rw [hedge_inter ⟨i, by omega⟩] at hm
      have hni : (nextIdx ⟨i, by omega⟩).1 = i + 1 := by
        simp only [hnext_val]; split_ifs <;> omega
      rcases hm with h | h
      · exact congrArg Fin.val (hvtx_val_inj h.symm)
      · have hval : (nextIdx ⟨i, by omega⟩).1 = 0 :=
          congrArg Fin.val (hvtx_val_inj (Set.mem_singleton_iff.mp h).symm)
        rw [hni] at hval; omega
    · rw [hes_get i hi] at hbi
      have hm : (vtx i_last).1 ∈ edgeAtIdx ⟨i, by omega⟩ ∩ V₂ := ⟨hbi, (vtx i_last).2⟩
      rw [hedge_inter ⟨i, by omega⟩] at hm
      have hni : (nextIdx ⟨i, by omega⟩).1 = i + 1 := by
        simp only [hnext_val]; split_ifs <;> omega
      rcases hm with h | h
      · have hval : i = k - 1 := congrArg Fin.val (hvtx_val_inj h.symm)
        omega
      · have hval : (nextIdx ⟨i, by omega⟩).1 = k - 1 :=
          congrArg Fin.val (hvtx_val_inj (Set.mem_singleton_iff.mp h).symm)
        rw [hni] at hval; omega
  have haP : a ∈ V(P) := by
    rw [walkHypergraph_vertexSet]; exact Set.mem_sUnion_of_mem ha0 (List.getElem_mem _)
  have hbP : b ∈ V(P) := by
    rw [walkHypergraph_vertexSet]; exact Set.mem_sUnion_of_mem hbl (List.getElem_mem _)
  have hVK_eq : V(K) = insert c V(P) := by
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hpos_deg : 1 ≤ K.degree v := by rcases hdeg12 v hv with h | h <;> omega
      obtain ⟨e, he⟩ := (Set.ncard_pos (K.finite_incEdges hV v)).mp
        (Hypergraph.degree_def K v ▸ hpos_deg)
      obtain ⟨heE, hve⟩ := Hypergraph.mem_incEdges_iff.mp he
      obtain ⟨i, rfl⟩ := hedge_surj e heE
      by_cases hi : i.1 < k - 1
      · refine Or.inr ?_; rw [walkHypergraph_vertexSet]
        refine Set.mem_sUnion_of_mem hve ?_
        exact List.mem_iff_getElem.mpr ⟨i.1, by omega, hes_get i.1 (by omega)⟩
      · have hieq : i = i_last := Fin.ext (show i.1 = k - 1 by omega)
        rw [hieq] at hve; change v ∈ e_last at hve; rw [he_last_eq] at hve
        rcases hve with rfl | rfl | hvc
        · exact Or.inr haP
        · exact Or.inr hbP
        · exact Or.inl (Set.mem_singleton_iff.mp hvc)
    · rcases hv with rfl | hvP
      · exact K.mem_vertexSet_of_mem_edgeSet he_lastE hcm.1
      · rw [walkHypergraph_vertexSet] at hvP
        obtain ⟨e, he, hve⟩ := Set.mem_sUnion.mp hvP
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from he)
        rw [hes_get i hi] at hve
        exact K.mem_vertexSet_of_mem_edgeSet (hedge_spec ⟨i, by omega⟩).1 hve
  have hEK_eq : E(K) = insert {a, b, c} E(P) := by
    ext e; rw [Set.mem_insert_iff, walkHypergraph_edgeSet]
    refine ⟨fun he ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ he_last_eq ▸ he_lastE) fun h1 ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := hedge_surj e he
      by_cases hi : i.1 < k - 1
      · exact Or.inr (List.mem_iff_getElem.mpr ⟨i.1, by omega, hes_get i.1 (by omega)⟩)
      · have hieq : i = i_last := Fin.ext (show i.1 = k - 1 by omega)
        exact Or.inl (hieq ▸ he_last_eq)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from h1)
      rw [hes_get i hi]; exact (hedge_spec ⟨i, by omega⟩).1
  exact (isHypergraphCycle_def K).mpr ⟨P, a, b, c, es, by omega, hrep, hcP, hVK_eq, hEK_eq⟩

/-- Degree characterization of hypergraph cycles on finite connected linear hypergraphs. -/
theorem isHypergraphCycle_iff_deg {K : Hypergraph V} (hV : V(K).Finite)
    (hc : K.IsConnected) (hlin : K.IsLinear) :
    IsHypergraphCycle K ↔
      3 ≤ K.size ∧ K.IsUniform 3 ∧ (∀ v ∈ V(K), K.degree v = 1 ∨ K.degree v = 2) ∧
        ∀ e ∈ E(K), {v ∈ e | K.degree v = 1}.ncard = 1 :=
  ⟨fun hC ↦ ⟨hC.three_le_size, hC.isUniform_three, fun _ hv ↦ hC.degree_eq_one_or_two hv,
      fun _ he ↦ hC.ncard_degree_one_eq_one he⟩,
    fun ⟨hs3, hu, hdeg12, huniq1⟩ ↦ cycle_of_deg_conditions hV hc hlin hs3 hu hdeg12 huniq1⟩

end CycleDegreeCharacterization

section PrismDegreeCharacterization

variable {V : Type*}

/-- Degree characterization of prisms on finite linear hypergraphs. -/
theorem isPrism_iff_deg {K : Hypergraph V} (hV : V(K).Finite) (hlin : K.IsLinear) :
    IsPrism K ↔
      K.order = 6 ∧ K.size = 4 ∧ K.IsUniform 3 ∧ ∀ v ∈ V(K), K.degree v = 2 := by
  classical
  refine ⟨fun hP ↦ ⟨hP.order_eq_six, hP.size_eq_four, hP.isUniform_three, hP.degree_eq_two⟩,
    fun ⟨hord, hsize, hu, hdeg⟩ ↦ ?_⟩
  have hEK_fin : E(K).Finite := K.finite_edgeSet_of_finite_vertexSet hV
  obtain ⟨e₄, he₄⟩ := (Set.ncard_pos hEK_fin).mp (by rw [← Hypergraph.size_def, hsize]; decide)
  let C : Hypergraph V := K.deleteEdge e₄
  have hVC : V(C) = V(K) := K.deleteEdge_vertexSet e₄
  have hEC : E(C) = E(K) \ {e₄} := K.deleteEdge_edgeSet e₄
  have hVC_fin : V(C).Finite := hVC ▸ hV
  have hEC_fin : E(C).Finite := hEK_fin.sdiff
  have hC_size : C.size = 3 := by
    rw [Hypergraph.size_def, hEC, Set.ncard_sdiff_singleton_of_mem he₄, ← Hypergraph.size_def,
      hsize]
  have hC_unif : C.IsUniform 3 := hu.deleteEdges {e₄}
  have hC_lin : C.IsLinear := hlin.deleteEdges {e₄}
  have hC_deg : ∀ v ∈ V(C), C.degree v = if v ∈ e₄ then 1 else 2 := fun v hv ↦ by
    have hvK : v ∈ V(K) := hVC ▸ hv
    have hincC : C.incEdges v = K.incEdges v \ {e₄} := by
      ext e; simp only [Hypergraph.mem_incEdges_iff, hEC, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    split_ifs with hve
    · have he₄_inc : e₄ ∈ K.incEdges v := Hypergraph.mem_incEdges_iff.mpr ⟨he₄, hve⟩
      rw [Hypergraph.degree_def, hincC, Set.ncard_sdiff_singleton_of_mem he₄_inc,
        ← Hypergraph.degree_def, hdeg v hvK]
    · have he₄_not : e₄ ∉ K.incEdges v := fun h ↦ hve (Hypergraph.mem_incEdges_iff.mp h).2
      have hinc_eq : C.incEdges v = K.incEdges v := by
        rw [hincC]; ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨And.left, fun h ↦ ⟨h, fun h' ↦ he₄_not (h' ▸ h)⟩⟩
      rw [Hypergraph.degree_def, hinc_eq, ← Hypergraph.degree_def, hdeg v hvK]
  have hC_deg12 : ∀ v ∈ V(C), C.degree v = 1 ∨ C.degree v = 2 := fun v hv ↦ by
    rw [hC_deg v hv]; split_ifs <;> simp
  have hC_d1_eq : {v ∈ V(C) | C.degree v = 1} = e₄ := by
    ext v; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hv, hd1⟩ ↦ ?_, fun hve ↦
      ⟨hVC ▸ K.mem_vertexSet_of_mem_edgeSet he₄ hve, by
        rw [hC_deg v (hVC ▸ K.mem_vertexSet_of_mem_edgeSet he₄ hve),
          ite_eq_left_iff.mpr fun h ↦ absurd hve h]⟩⟩
    rw [hC_deg v hv] at hd1; split_ifs at hd1 with hve
    · exact hve
    · omega
  let U : Set V := V(K) \ e₄
  have hU_fin : U.Finite := hV.sdiff
  have hU_card : U.ncard = 3 := by
    rw [Set.ncard_sdiff (K.subset_vertexSet_of_mem_edgeSet he₄) (hu.finite_of_mem he₄),
      ← Hypergraph.order_def, hord, hu.ncard_eq he₄]
  have he_U_ge2 : ∀ e ∈ E(C), 2 ≤ (e ∩ U).ncard := fun e he ↦ by
    have heK : e ∈ E(K) := (hEC ▸ he).1
    have hne : e ≠ e₄ := (hEC ▸ he).2
    have hsub1 := (subsingleton_iff_ncard_le_one ((hu.finite_of_mem heK).inter_of_left e₄)).mp
      (hlin.inter_subsingleton heK he₄ hne)
    have hsplit : (e ∩ e₄) ∪ (e ∩ U) = e := by
      ext v; simp only [Set.mem_union, Set.mem_inter_iff, U, Set.mem_sdiff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hve ↦ ?_⟩
      by_cases hve₄ : v ∈ e₄
      · exact Or.inl ⟨hve, hve₄⟩
      · exact Or.inr ⟨hve, K.mem_vertexSet_of_mem_edgeSet heK hve, hve₄⟩
    have hdisj : Disjoint (e ∩ e₄) (e ∩ U) := by
      rw [Set.disjoint_left]; intro v h1 h2; exact h2.2.2 h1.2
    have hadd := Set.ncard_union_eq hdisj ((hu.finite_of_mem heK).inter_of_left e₄)
      ((hu.finite_of_mem heK).inter_of_left U)
    rw [hsplit, hu.ncard_eq heK] at hadd; omega
  have he_U_eq2 : ∀ e ∈ E(C), (e ∩ U).ncard = 2 := by
    let U₀ := hU_fin.toFinset
    let E₀ := hEC_fin.toFinset
    have hdeg_sum : ∑ v ∈ U₀, C.degree v = ∑ e ∈ E₀, (e ∩ U).ncard := by
      have h1 : ∀ v ∈ U₀, C.degree v = ∑ e ∈ E₀, if v ∈ e then 1 else 0 := fun v _ ↦ by
        rw [Hypergraph.degree_def, Set.ncard_eq_toFinset_card _ (C.finite_incEdges hVC_fin v),
          ← Finset.card_filter]
        congr 1; ext e; simp [E₀]
      have h2 : ∀ e ∈ E₀, (e ∩ U).ncard = ∑ v ∈ U₀, if v ∈ e then 1 else 0 := fun e he ↦ by
        have heC : e ∈ E(C) := hEC_fin.mem_toFinset.mp he
        rw [Set.ncard_eq_toFinset_card _ ((hC_unif.finite_of_mem heC).inter_of_left U),
          ← Finset.card_filter]
        congr 1; ext v; simp [U₀, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    have hsum_val : ∑ e ∈ E₀, (e ∩ U).ncard = 6 := by
      have hU2 : ∀ v ∈ U₀, C.degree v = 2 := fun v hv ↦ by
        have hvU : v ∈ U := hU_fin.mem_toFinset.mp hv
        rw [hC_deg v (hVC ▸ hvU.1), ite_eq_right_iff.mpr fun h ↦ absurd h hvU.2]
      rw [← hdeg_sum, Finset.sum_congr rfl hU2, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_coe_finset, hU_fin.coe_toFinset, hU_card]
    intro e he
    have he₀ : e ∈ E₀ := hEC_fin.mem_toFinset.mpr he
    have hsum_er := Finset.add_sum_erase E₀ (fun f ↦ (f ∩ U).ncard) he₀
    have hge_er : 4 ≤ ∑ f ∈ E₀.erase e, (f ∩ U).ncard := by
      have hcard_er : (E₀.erase e).card = 2 := by
        rw [Finset.card_erase_of_mem he₀, ← Set.ncard_coe_finset, hEC_fin.coe_toFinset,
          ← Hypergraph.size_def, hC_size]
      have h2 := Finset.sum_le_sum (s := E₀.erase e)
        fun f hf ↦ he_U_ge2 f (hEC_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hf))
      simpa [Finset.sum_const, smul_eq_mul, hcard_er] using h2
    have hle := he_U_ge2 e he
    omega
  have hedge_deg1 : ∀ e ∈ E(C), {v ∈ e | C.degree v = 1}.ncard = 1 := fun e he ↦ by
    have heK : e ∈ E(K) := (hEC ▸ he).1
    have hsplit : (e ∩ e₄) ∪ (e ∩ U) = e := by
      ext v; simp only [Set.mem_union, Set.mem_inter_iff, U, Set.mem_sdiff]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hve ↦ ?_⟩
      by_cases hve₄ : v ∈ e₄
      · exact Or.inl ⟨hve, hve₄⟩
      · exact Or.inr ⟨hve, K.mem_vertexSet_of_mem_edgeSet heK hve, hve₄⟩
    have hdisj : Disjoint (e ∩ e₄) (e ∩ U) := by
      rw [Set.disjoint_left]; intro v h1 h2; exact h2.2.2 h1.2
    have hadd := Set.ncard_union_eq hdisj ((hu.finite_of_mem heK).inter_of_left e₄)
      ((hu.finite_of_mem heK).inter_of_left U)
    rw [hsplit, hu.ncard_eq heK, he_U_eq2 e he] at hadd
    have heq : {v ∈ e | C.degree v = 1} = e ∩ e₄ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun ⟨hve, hd⟩ ↦ ⟨hve, ?_⟩, fun ⟨hve, hve₄⟩ ↦ ⟨hve, ?_⟩⟩
      · rw [hC_deg v (C.mem_vertexSet_of_mem_edgeSet he hve)] at hd
        split_ifs at hd with h
        · exact h
        · omega
      · rw [hC_deg v (C.mem_vertexSet_of_mem_edgeSet he hve),
          ite_eq_left_iff.mpr fun h ↦ absurd hve₄ h]
    rw [heq]; omega
  obtain ⟨u₀, hu₀⟩ := (Set.ncard_pos hU_fin).mp (by rw [hU_card]; decide)
  have hC_conn : C.IsConnected := by
    have hmiss : ∀ e : Set V, e ∈ E(C) → ∃ u ∈ U, u ∉ e := fun e he ↦ by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_right : e ∩ U ⊆ U) hU_fin
      rw [he_U_eq2 e he, hU_card] at hadd
      obtain ⟨u, hu⟩ := (Set.ncard_pos hU_fin.sdiff).mp (by omega : 0 < (U \ (e ∩ U)).ncard)
      exact ⟨u, hu.1, fun hue ↦ hu.2 ⟨hue, hu.1⟩⟩
    let miss : Set V → V := fun e ↦ if he : e ∈ E(C) then (hmiss e he).choose else u₀
    have hmiss_spec : ∀ e ∈ E(C), miss e ∈ U ∧ miss e ∉ e := fun e he ↦ by
      dsimp only [miss]; split_ifs; exact (hmiss e he).choose_spec
    have hex_of_miss_pair : ∀ {e : Set V} (_ : e ∈ E(C)) {v : V},
        v ∈ U → v ≠ miss e → v ∈ e := by
      intro e he v hvU hvm
      by_contra hvn
      have hm := hmiss_spec e he
      have hpair : ({miss e, v} : Set V) ⊆ U \ (e ∩ U) :=
        Set.insert_subset ⟨hm.1, fun h ↦ hm.2 h.1⟩
          (Set.singleton_subset_iff.mpr ⟨hvU, fun h ↦ hvn h.1⟩)
      have hadd := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_right : e ∩ U ⊆ U) hU_fin
      rw [he_U_eq2 e he, hU_card] at hadd
      have hle := Set.ncard_le_ncard hpair hU_fin.sdiff
      rw [Set.ncard_pair hvm.symm] at hle; omega
    have hmiss_inj : Set.InjOn miss E(C) := fun e₁ he₁ e₂ he₂ heq ↦ by
      by_contra hne
      have hm₁ := hmiss_spec e₁ he₁
      have hU_sub : U \ {miss e₁} ⊆ e₁ ∩ e₂ := fun v ⟨hvU, hvm⟩ ↦
        ⟨hex_of_miss_pair he₁ hvU hvm, hex_of_miss_pair he₂ hvU (heq ▸ hvm)⟩
      have hcard_diff : (U \ {miss e₁}).ncard = 2 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hm₁.1) (Set.finite_singleton _),
          hU_card, Set.ncard_singleton]
      have hle := (Set.ncard_le_ncard hU_sub ((hC_unif.finite_of_mem he₁).inter_of_left e₂)).trans
        (subsingleton_iff_ncard_le_one ((hC_unif.finite_of_mem he₁).inter_of_left e₂) |>.mp
          (hC_lin.inter_subsingleton he₁ he₂ hne))
      omega
    have hmiss_surj : miss '' E(C) = U := Set.eq_of_subset_of_ncard_le
      (by rintro _ ⟨e, he, rfl⟩; exact (hmiss_spec e he).1)
      (by rw [hmiss_inj.ncard_image, ← Hypergraph.size_def, hC_size, hU_card]) hU_fin
    have hU_reach : ∀ x ∈ U, ∀ y ∈ U, C.VertReachable x y := fun x hx y hy ↦ by
      by_cases hxy : x = y
      · exact hxy ▸ Hypergraph.VertReachable.refl (hVC ▸ hx.1)
      · have hdiff1 : (U \ {x, y}).ncard = 1 := by
          rw [Set.ncard_sdiff (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
            ((Set.finite_singleton y).insert x), hU_card, Set.ncard_pair hxy]
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdiff1
        have hzm : z ∈ U \ {x, y} := by rw [hz]; exact Set.mem_singleton z
        obtain ⟨e, he, hze⟩ := hmiss_surj.symm ▸ hzm.1
        have hxz : x ≠ miss e := fun h ↦ hzm.2 (Or.inl (h.trans hze).symm)
        have hyz : y ≠ miss e := fun h ↦ hzm.2 (Or.inr (h.trans hze).symm)
        exact Hypergraph.VertReachable.of_mem_edgeSet he
          (hex_of_miss_pair he hx hxz) (hex_of_miss_pair he hy hyz)
    have hto_u₀ : ∀ v ∈ V(C), C.VertReachable v u₀ := fun v hv ↦ by
      by_cases hve : v ∈ e₄
      · have hdv : C.degree v = 1 := by
          rw [hC_deg v hv, ite_eq_left_iff.mpr fun h ↦ absurd hve h]
        obtain ⟨e, he⟩ := (Set.ncard_pos (C.finite_incEdges hVC_fin v)).mp
          (by rw [← Hypergraph.degree_def, hdv]; decide)
        obtain ⟨heC, hveC⟩ := Hypergraph.mem_incEdges_iff.mp he
        obtain ⟨w, hw⟩ := (Set.ncard_pos ((hC_unif.finite_of_mem heC).inter_of_left U)).mp
          (by rw [he_U_eq2 e heC]; decide)
        exact (Hypergraph.VertReachable.of_mem_edgeSet heC hveC hw.1).trans
          (hU_reach w hw.2 u₀ hu₀)
      · exact hU_reach v ⟨hVC ▸ hv, hve⟩ u₀ hu₀
    exact (Hypergraph.isConnected_def C).mpr ⟨⟨u₀, hVC ▸ hu₀.1⟩,
      fun u hu v hv ↦ (hto_u₀ u hu).trans (hto_u₀ v hv).symm⟩
  have hC_cyc : IsHypergraphCycle C := (isHypergraphCycle_iff_deg hVC_fin hC_conn hC_lin).mpr
    ⟨by omega, hC_unif, hC_deg12, hedge_deg1⟩
  have hEK_eq : E(K) = insert {v ∈ V(C) | C.degree v = 1} E(C) := by
    rw [hC_d1_eq, hEC, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he₄]
  exact (isPrism_def K).mpr ⟨C, hC_cyc, hC_size, hVC.symm, hEK_eq⟩

end PrismDegreeCharacterization

section ComponentAndReductionHelpers

variable {V : Type*}

/-- An isolated vertex is characterized by `H.order = 1 ∧ H.size = 0`. -/
theorem isIsolatedVertex_iff_order_eq_one {H : Hypergraph V} :
    IsIsolatedVertex H ↔ H.order = 1 ∧ H.size = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ho, hs⟩ ↦ ?_⟩
  · obtain ⟨v, hV, hE⟩ := (isIsolatedVertex_def H).mp h
    exact ⟨by rw [Hypergraph.order_def, hV, Set.ncard_singleton],
      by rw [Hypergraph.size_def, hE, Set.ncard_empty]⟩
  · obtain ⟨v, hV⟩ := Set.ncard_eq_one.mp (Hypergraph.order_def H ▸ ho)
    have hVfin : V(H).Finite := hV ▸ Set.finite_singleton v
    have hE : E(H) = ∅ :=
      (Set.ncard_eq_zero (H.finite_edgeSet_of_finite_vertexSet hVfin)).mp
        (Hypergraph.size_def H ▸ hs)
    exact (isIsolatedVertex_def H).mpr ⟨v, hV, hE⟩

/-- An isolated `2`-edge is characterized by `H.order = 2`, `H.size = 1`,
and having a `2`-edge. -/
theorem isIsolatedTwoEdge_iff_size_one {H : Hypergraph V} :
    IsIsolatedTwoEdge H ↔ H.order = 2 ∧ H.size = 1 ∧ ∃ e ∈ E(H), e.ncard = 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨ho, hs, e, he, he2⟩ ↦ ?_⟩
  · obtain ⟨a, b, hab, hV, hE⟩ := (isIsolatedTwoEdge_def H).mp h
    exact ⟨by rw [Hypergraph.order_def, hV, Set.ncard_pair hab],
      by rw [Hypergraph.size_def, hE, Set.ncard_singleton],
      {a, b}, hE ▸ Set.mem_singleton _, Set.ncard_pair hab⟩
  · obtain ⟨a, b, hab, hV⟩ := Set.ncard_eq_two.mp (Hypergraph.order_def H ▸ ho)
    obtain ⟨f, hE⟩ := Set.ncard_eq_one.mp (Hypergraph.size_def H ▸ hs)
    have hfe : f = e := (Set.mem_singleton_iff.mp (hE ▸ he)).symm
    have he_eq : e = {a, b} := Set.eq_of_subset_of_ncard_le
      (hV ▸ H.subset_vertexSet_of_mem_edgeSet he) (by rw [Set.ncard_pair hab, he2])
      ((Set.finite_singleton b).insert a)
    exact (isIsolatedTwoEdge_def H).mpr ⟨a, b, hab, hV, he_eq ▸ hfe ▸ hE⟩

/-- On a connected hypergraph `H`, `H` is an isolated `2`-edge iff `H.order = 2 ∧ H.size = 1`. -/
theorem isIsolatedTwoEdge_iff_of_isConnected {H : Hypergraph V} (hc : H.IsConnected) :
    IsIsolatedTwoEdge H ↔ H.order = 2 ∧ H.size = 1 := by
  refine ⟨fun h ↦ ⟨(isIsolatedTwoEdge_iff_size_one.mp h).1,
      (isIsolatedTwoEdge_iff_size_one.mp h).2.1⟩, fun ⟨ho, hs⟩ ↦ ?_⟩
  obtain ⟨a, b, hab, hV⟩ := Set.ncard_eq_two.mp (Hypergraph.order_def H ▸ ho)
  obtain ⟨e, hE⟩ := Set.ncard_eq_one.mp (Hypergraph.size_def H ▸ hs)
  have hr := hc.2 (hV ▸ Set.mem_insert a _) (hV ▸ Set.mem_insert_of_mem a rfl)
  have hstep : ∀ {x y : V}, Relation.ReflTransGen H.Adj x y → x ≠ y →
      ∃ u v, u ≠ v ∧ H.Adj u v := by
    intro x y hrel hxy
    induction hrel using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hxy rfl).elim
    | @head x z hxz _ ih =>
      by_cases hxz_ne : x = z
      · exact ih (hxz_ne ▸ hxy)
      · exact ⟨x, z, hxz_ne, hxz⟩
  obtain ⟨u, v, huv, f, hf, huf, hvf⟩ := hstep hr.2.2 hab
  have hfe : f = e := Set.mem_singleton_iff.mp (hE ▸ hf)
  have huV : u ∈ ({a, b} : Set V) := hV ▸ H.mem_vertexSet_of_mem_edgeSet hf huf
  have hvV : v ∈ ({a, b} : Set V) := hV ▸ H.mem_vertexSet_of_mem_edgeSet hf hvf
  have hab_sub : ({a, b} : Set V) ⊆ e := by
    rcases huV with rfl | hu_b <;> rcases hvV with rfl | hv_b
    · exact (huv rfl).elim
    · exact Set.insert_subset (hfe ▸ huf) (Set.singleton_subset_iff.mpr
        (Set.mem_singleton_iff.mp hv_b ▸ hfe ▸ hvf))
    · exact Set.insert_subset (hfe ▸ hvf) (Set.singleton_subset_iff.mpr
        (Set.mem_singleton_iff.mp hu_b ▸ hfe ▸ huf))
    · exact (huv ((Set.mem_singleton_iff.mp hu_b).trans
        (Set.mem_singleton_iff.mp hv_b).symm)).elim
  have he_eq : e = {a, b} := Set.Subset.antisymm
    (hV ▸ H.subset_vertexSet_of_mem_edgeSet (hE ▸ Set.mem_singleton e)) hab_sub
  exact (isIsolatedTwoEdge_def H).mpr ⟨a, b, hab, hV, he_eq ▸ hE⟩

/-- A finite hypergraph `H` is reduced iff no `3`-edge of `H` contains at least two vertices of
degree `1`. -/
theorem isReduced_iff_no_leafEdge {H : Hypergraph V} (hV : V(H).Finite) :
    IsReduced H ↔ ∀ e ∈ E(H), ¬ (e.ncard = 3 ∧ 2 ≤ {v ∈ e | H.degree v = 1}.ncard) := by
  have he_iff : ∀ e ∈ E(H), e.ncard = 3 →
      (IsLeafEdge H e ↔ 2 ≤ {v ∈ e | H.degree v = 1}.ncard) := fun e he he3 ↦ by
    have he_fin := H.finite_of_mem_edgeSet hV he
    let D₁ : Set V := {v ∈ e | H.degree v = 1}
    let D₂ : Set V := {v ∈ e | 1 < H.degree v}
    have hsplit : D₁ ∪ D₂ = e := by
      ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, D₁, D₂]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hve ↦ ?_⟩
      have hpos : 1 ≤ H.degree v := (Set.ncard_pos (H.finite_incEdges hV v)).mpr
        ⟨e, Hypergraph.mem_incEdges_iff.mpr ⟨he, hve⟩⟩
      rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
      · exact Or.inl ⟨hve, h1.symm⟩
      · exact Or.inr ⟨hve, hgt⟩
    have hdisj : Disjoint D₁ D₂ := by
      rw [Set.disjoint_left]; intro v h1 h2; have := h1.2; have := h2.2; omega
    have hD₁_fin : D₁.Finite := he_fin.subset fun _ h ↦ h.1
    have hD₂_fin : D₂.Finite := he_fin.subset fun _ h ↦ h.1
    have hadd := Set.ncard_union_eq hdisj hD₁_fin hD₂_fin
    rw [hsplit, he3] at hadd
    rw [isLeafEdge_def, and_iff_right he, subsingleton_iff_ncard_le_one hD₂_fin]
    change D₂.ncard ≤ 1 ↔ 2 ≤ D₁.ncard
    omega
  rw [isReduced_def]
  refine ⟨fun hred e he ⟨he3, h2⟩ ↦ hred e ((he_iff e he he3).mpr h2) he3,
    fun hno e hleaf he3 ↦ hno e hleaf.mem ⟨he3, (he_iff e hleaf.mem he3).mp hleaf⟩⟩

end ComponentAndReductionHelpers

end Papers.arxiv_2503_21672
