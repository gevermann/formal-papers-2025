module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Balázs Patkós, Zsolt Tuza,
   "Bipartite Turán number of trees", arXiv:2502.09052, https://arxiv.org/abs/2502.09052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09052.Defs
public import Papers.arxiv_2502_09052.Constructions
public import Papers.arxiv_2502_09052.GeneralBounds
public import Papers.arxiv_2502_09052.ContainmentHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Turán Numbers for Spiders with Short and Long Legs

This module formalizes Theorem 8 of Caro, Patkós, and Tuza
(`arXiv:2502.09052`), proved under standard Lean axioms:

1. $\mathrm{ex}_{\mathrm{b}}(a, b, S_{2, d*1}) = \max\{da, d(a - 1) + (b - a + 1)\}$ for
   $d \ge 2$ and $d + 1 \le a \le b$.
2. $\lfloor n / (d + 1) \rfloor (d + 1)^2 + (n \bmod (d + 1))^2 \le
   \mathrm{ex}_{\mathrm{b}}(n, S_{3, d*1}) \le (d + 1) n$ for $d \ge 1$, with equality on the
   right iff $(d + 1) \mid n$.
3. $\mathrm{ex}_{\mathrm{b,c}}(n, S_{3, d*1}) = d n$ for $d \ge 2$ and $n \ge d + 2$.

## Main declarations

- `Papers.arxiv_2502_09052.bipartiteExtremalNumber_spiderStarLeaf`: Theorem 8 (1).
- `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderLongStarLeaf_ge`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderLongStarLeaf_le`,
  `Papers.arxiv_2502_09052.bipartiteExtremalNumberSymm_spiderLongStarLeaf_eq_iff`: Theorem 8 (2).
- `Papers.arxiv_2502_09052.bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf`:
  Theorem 8 (3).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.09052`), Section 1.3 &
Section 2, Theorem 8.

## Formalization Notes

None for Theorem 8.
-/

public section

open Finset Fintype SimpleGraph

namespace Papers.arxiv_2502_09052

/-! ### 2. Spiders with Short and Long Legs (Theorem 8) -/

section Theorem8

/-- **Theorem 8 (1)**: For `2 ≤ d`, `d + 1 ≤ a`, and `a ≤ b`,
`ex_b(a, b, S_{2, d*1}) = max (d * a) (d * (a - 1) + (b - a + 1))`. -/
theorem bipartiteExtremalNumber_spiderStarLeaf {d a b : ℕ}
    (hd : 2 ≤ d) (ha : d + 1 ≤ a) (hab : a ≤ b) :
    bipartiteExtremalNumber a b (spiderStarLeaf d) =
      max (d * a) (d * (a - 1) + (b - a + 1)) := by
  classical
  apply le_antisymm
  · rw [← Fintype.card_fin a, ← Fintype.card_fin b, bipartiteExtremalNumber_le_iff]
    intro G _ h_le h_free
    have h_deg1_side : ∀ {p q : ℕ} {H : SimpleGraph (Fin p ⊕ Fin q)} [DecidableRel H.Adj],
        H ≤ completeBipartiteGraph (Fin p) (Fin q) → (spiderStarLeaf d).Free H →
        ∀ {i : Fin p} {j : Fin q}, d + 1 ≤ H.degree (.inl i) → H.Adj (.inl i) (.inr j) →
        H.degree (.inr j) = 1 := by
      intro p q H _ hH_le hH_free i j hdeg_i hadj
      have hpos : 1 ≤ H.degree (.inr j) := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨.inl i, (mem_neighborFinset _ _ _).mpr hadj.symm⟩
      by_contra hne1
      have hsub : 1 ≤ #(H.neighborFinset (.inr j) \ {.inl i}) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
          (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr hadj.symm)),
          Finset.card_singleton, card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hsub
      obtain ⟨hw_adj, hw_ne⟩ := Finset.mem_sdiff.mp hw_mem
      rw [mem_neighborFinset] at hw_adj; rw [Finset.mem_singleton] at hw_ne
      have hrem : d + #{(.inr j : Fin p ⊕ Fin q)} ≤ #(H.neighborFinset (.inl i)) := by
        rw [Finset.card_singleton, card_neighborFinset_eq_degree]; omega
      obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hrem
      exact hH_free (spiderStarLeaf_isContained hH_le hadj hw_adj (Ne.symm hw_ne) hys_inj
        (fun k ↦ (mem_neighborFinset _ _ _).mp (hys_mem k).1)
        (fun k hk ↦ (hys_mem k).2 (Finset.mem_singleton.mpr hk)))
    let SA : Finset (Fin a) := univ.filter fun i ↦ d + 1 ≤ G.degree (.inl i)
    let SB : Finset (Fin b) := univ.filter fun j ↦ d + 1 ≤ G.degree (.inr j)
    let NA : Finset (Fin a) := univ.filter fun i ↦ ∃ j ∈ SB, G.Adj (.inl i) (.inr j)
    let NB : Finset (Fin b) := univ.filter fun j ↦ ∃ i ∈ SA, G.Adj (.inl i) (.inr j)
    have h_nb_deg1 : ∀ j ∈ NB, G.degree (.inr j) = 1 := fun j hj ↦
      let ⟨i, hiSA, hadj⟩ := (mem_filter.mp hj).2
      h_deg1_side h_le h_free (mem_filter.mp hiSA).2 hadj
    have h_na_deg1 : ∀ i ∈ NA, G.degree (.inl i) = 1 := fun i hi ↦ by
      obtain ⟨j, hjSB, hadj⟩ := (mem_filter.mp hi).2
      rw [← degree_swapSides_inr G]
      exact h_deg1_side (swapSides_le h_le) ((swapSides_free_iff G _).mpr h_free)
        (by rw [degree_swapSides_inl]; exact (mem_filter.mp hjSB).2)
        ((swapSides_adj_inl_inr G j i).mpr hadj.symm)
    have h_disjA : Disjoint SA NA := Finset.disjoint_left.mpr fun i hiS hiN ↦ by
      have := (mem_filter.mp hiS).2; have := h_na_deg1 i hiN; omega
    have h_disjB : Disjoint SB NB := Finset.disjoint_left.mpr fun j hjS hjN ↦ by
      have := (mem_filter.mp hjS).2; have := h_nb_deg1 j hjN; omega
    have h_sum_side : ∀ {p q : ℕ} {H : SimpleGraph (Fin p ⊕ Fin q)} [DecidableRel H.Adj],
        H ≤ completeBipartiteGraph (Fin p) (Fin q) →
        ∀ (S : Finset (Fin p)) (N : Finset (Fin q)),
        (∀ j, j ∈ N ↔ ∃ i ∈ S, H.Adj (.inl i) (.inr j)) →
        (∀ j ∈ N, H.degree (.inr j) = 1) → ∑ i ∈ S, H.degree (.inl i) = #N := by
      intro p q H _ hH_le S N hN_iff hN_deg1
      have h_eq : N = S.biUnion fun i ↦ univ.filter fun j : Fin q ↦ H.Adj (.inl i) (.inr j) := by
        ext j; simp [hN_iff]
      rw [h_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← card_neighborFinset_eq_degree]; symm
        let s_i := univ.filter fun j : Fin q ↦ H.Adj (.inl i) (.inr j)
        change #s_i = #(H.neighborFinset (.inl i))
        refine Finset.card_bij (fun (j : Fin q) (_ : j ∈ s_i) ↦ (.inr j : Fin p ⊕ Fin q))
          (fun j hj ↦ (mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun x hx ↦ ?_)
        rw [mem_neighborFinset] at hx; have hcb := hH_le hx
        rcases x with _ | j; · simp at hcb
        · exact ⟨j, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      · intro i₁ hi₁ i₂ hi₂ hne
        refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
        have ha1 := (mem_filter.mp hj₁).2; have ha2 := (mem_filter.mp hj₂).2
        have hd1 := hN_deg1 j ((hN_iff j).mpr ⟨i₁, hi₁, ha1⟩)
        rw [← card_neighborFinset_eq_degree] at hd1
        have hsub : ({.inl i₁, .inl i₂} : Finset (Fin p ⊕ Fin q)) ⊆ H.neighborFinset (.inr j) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [ha1.symm, ha2.symm]
        have hcard := Finset.card_le_card hsub
        by_contra hne'; rw [Finset.card_pair (fun h ↦ hne' (Sum.inl.inj h)), hd1] at hcard; omega
    have h_sumSA : ∑ i ∈ SA, G.degree (.inl i) = #NB :=
      h_sum_side h_le SA NB (fun j ↦ mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩)
        h_nb_deg1
    have h_sumSB : ∑ j ∈ SB, G.degree (.inr j) = #NA := by
      have h := h_sum_side (swapSides_le h_le) SB NA
        (fun i ↦ mem_filter.trans
          ⟨fun h ↦ let ⟨j, hj, ha⟩ := h.2; ⟨j, hj, (swapSides_adj_inl_inr G j i).mpr ha.symm⟩,
           fun ⟨j, hj, ha⟩ ↦ ⟨mem_univ _, j, hj, ((swapSides_adj_inl_inr G j i).mp ha).symm⟩⟩)
        (fun i hi ↦ by rw [degree_swapSides_inr]; exact h_na_deg1 i hi)
      exact (Finset.sum_congr rfl fun j _ ↦ (degree_swapSides_inl G j).symm).trans h
    let A' : Finset (Fin a) := univ \ (SA ∪ NA)
    let B' : Finset (Fin b) := univ \ (SB ∪ NB)
    have hA'_card : #A' + #SA + #NA = a := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (SA ∪ NA))
      rw [Finset.card_union_of_disjoint h_disjA] at h1
      simp only [card_univ, Fintype.card_fin] at h1; dsimp only [A']; omega
    have hB'_card : #B' + #SB + #NB = b := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (SB ∪ NB))
      rw [Finset.card_union_of_disjoint h_disjB] at h1
      simp only [card_univ, Fintype.card_fin] at h1; dsimp only [B']; omega
    have h_edge_side : ∀ {p q : ℕ} {H : SimpleGraph (Fin p ⊕ Fin q)} [DecidableRel H.Adj],
        H ≤ completeBipartiteGraph (Fin p) (Fin q) →
        ∀ (S N : Finset (Fin p)) (R : Finset (Fin q)),
        Disjoint S N → ∑ i ∈ S, H.degree (.inl i) = #R →
        (∀ i ∈ N, H.degree (.inl i) = 1) →
        (∀ i ∈ univ \ (S ∪ N), H.degree (.inl i) ≤ d) →
        #H.edgeFinset ≤ #R + #N + d * #(univ \ (S ∪ N)) := by
      intro p q H _ hH_le S N R hdisj hsumS hdegN hdegR
      rw [← sum_degree_inl_eq_card_edgeFinset hH_le]
      have hpart : (univ : Finset (Fin p)) = S ∪ N ∪ (univ \ (S ∪ N)) := by ext i; simp
      conv_lhs => rw [hpart]
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun i hi hA' ↦ (mem_sdiff.mp hA').2 (Finset.mem_union_left _ hi),
         Finset.disjoint_left.mpr fun i hi hA' ↦
           (mem_sdiff.mp hA').2 (Finset.mem_union_right _ hi)⟩),
        Finset.sum_union hdisj, hsumS, Finset.sum_congr rfl hdegN, Finset.sum_const, smul_eq_mul,
        mul_one]
      have hR_sum : ∑ i ∈ univ \ (S ∪ N), H.degree (.inl i) ≤ d * #(univ \ (S ∪ N)) :=
        (Finset.sum_le_sum hdegR).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      linarith
    have h_edgeA : #G.edgeFinset ≤ #NB + #NA + d * #A' :=
      h_edge_side h_le SA NA NB h_disjA h_sumSA h_na_deg1 fun i hi ↦ by
        have hnot : i ∉ SA := fun h ↦ (mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
        simp only [SA, mem_filter, mem_univ, true_and, not_le] at hnot; omega
    have h_edgeB : #G.edgeFinset ≤ #NB + #NA + d * #B' := by
      have h := h_edge_side (swapSides_le h_le) SB NB NA h_disjB
        ((Finset.sum_congr rfl fun j _ ↦ degree_swapSides_inl G j).trans h_sumSB)
        (fun j hj ↦ by rw [degree_swapSides_inl]; exact h_nb_deg1 j hj)
        (fun j hj ↦ by
          rw [degree_swapSides_inl]
          have hnot : j ∉ SB := fun h ↦ (mem_sdiff.mp hj).2 (Finset.mem_union_left _ h)
          simp only [SB, mem_filter, mem_univ, true_and, not_le] at hnot; omega)
      rw [card_edgeFinset_swapSides] at h; linarith
    by_cases hS0 : #SA + #SB = 0
    · have hSA0 : #SA = 0 := by omega
      have hSB0 : #SB = 0 := by omega
      have hNA0 : #NA = 0 := by
        have := h_sumSB; rw [Finset.card_eq_zero.mp hSB0, Finset.sum_empty] at this; omega
      have hNB0 : #NB = 0 := by
        have := h_sumSA; rw [Finset.card_eq_zero.mp hSA0, Finset.sum_empty] at this; omega
      have hA_eq : #A' = a := by omega
      rw [hA_eq, hNA0, hNB0] at h_edgeA; simp only [Fintype.card_fin]
      exact le_trans (by omega) (le_max_left _ _)
    · have hNA_ge : (d + 1) * #SB ≤ #NA := by
        rw [← h_sumSB]
        exact (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : (d + 1) * #SB = _).trans_le
          (Finset.sum_le_sum fun j hj ↦ (mem_filter.mp hj).2)
      have hA'_lt : #A' ≤ a - 1 := by
        by_cases hSA_pos : 1 ≤ #SA
        · omega
        · have : 1 ≤ #SB := by omega
          have h2 : d + 1 ≤ #NA := by nlinarith
          omega
      simp only [Fintype.card_fin]; refine le_trans ?_ (le_max_right _ _)
      have h_split_d : ∀ m : ℕ, d * m = 2 * m + (d - 2) * m := fun m ↦ by
        have : d = 2 + (d - 2) := by omega
        calc d * m = (2 + (d - 2)) * m := by rw [← this]
          _ = 2 * m + (d - 2) * m := by ring
      have h4 := h_split_d (a - 1)
      have h_min_bound : ∀ (m : ℕ), #G.edgeFinset ≤ #NB + #NA + d * m → m ≤ #A' → m ≤ #B' →
          #G.edgeFinset ≤ d * (a - 1) + (b - a + 1) := by
        intro m hm hmA hmB
        have h2 : (d - 2) * m ≤ (d - 2) * (a - 1) := Nat.mul_le_mul_left (d - 2) (by omega)
        have hdm := h_split_d m
        by_cases hSA_pos : 1 ≤ #SA
        · omega
        · have : 1 ≤ #SB := by omega
          have : d + 1 ≤ #NA := by nlinarith
          omega
      by_cases hAB : #B' ≤ #A'
      · exact h_min_bound #B' h_edgeB hAB le_rfl
      · exact h_min_bound #A' h_edgeA le_rfl (by omega)
  · apply max_le
    · have hdeg_none : (spiderStarLeaf d).degree none = d + 1 :=
        spiderGraph_degree_none fun i ↦ by rcases i with ⟨_ | r, hr⟩ <;> simp
      have hge := bipartiteExtremalNumberSymm_ge_of_maxDegree
        (F := spiderStarLeaf d) (w₀ := none) (by omega) (n := a) (by omega)
      rw [hdeg_none, Nat.add_sub_cancel] at hge
      refine hge.trans (bipartiteExtremalNumber_mono_right hab fun w ↦ ?_)
      rcases w with _ | ⟨i, k⟩
      · exact ⟨.some ⟨0, ⟨0, by simp⟩⟩, by simp⟩
      · rcases k with ⟨_ | k, hk⟩
        · exact ⟨none, by simp⟩
        · exact ⟨.some ⟨i, ⟨k, by omega⟩⟩, by simp⟩
    · let a' := a - 1
      let G₂ : SimpleGraph (Fin a ⊕ Fin b) :=
        { Adj := fun u v ↦ match u, v with
            | .inl i, .inr j | .inr j, .inl i =>
              (i.1 < a' ∧ j.1 < a' ∧ (j.1 + a' - i.1) % a' < d) ∨ (i.1 = a' ∧ a' ≤ j.1)
            | .inl _, .inl _ | .inr _, .inr _ => False
          symm := ⟨fun u v h ↦ by rcases u with u | u <;> rcases v with v | v <;> exact h⟩
          loopless := ⟨fun u h ↦ by rcases u with u | u <;> exact h⟩ }
      have hG₂_le : G₂ ≤ completeBipartiteGraph (Fin a) (Fin b) := fun u v hadj ↦ by
        dsimp only [G₂] at hadj; rcases u with u | u <;> rcases v with v | v <;> simp at hadj ⊢
      let embC : Fin a' ⊕ Fin a' → Fin a ⊕ Fin b :=
        Sum.map (Fin.castLE (by omega)) (Fin.castLE (by omega))
      have hembC_inj : Function.Injective embC := fun x y h ↦ by
        rcases x with i | j <;> rcases y with i' | j' <;>
          simp only [embC, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, Fin.ext_iff, Fin.val_castLE] at h ⊢
        · exact h
        · exact h
      have hdeg_lt : ∀ i : Fin a, (hi : i.1 < a') → G₂.degree (.inl i) = d := by
        intro i hi; rw [← card_neighborFinset_eq_degree]
        have hset : G₂.neighborFinset (.inl i) =
            ((circulantBipartiteGraph a' d).neighborFinset (.inl ⟨i.1, hi⟩)).map
              ⟨embC, hembC_inj⟩ := by
          ext x; rcases x with i₂ | j
          · simp [mem_neighborFinset, embC, G₂]
          · simp only [mem_neighborFinset, Finset.mem_map]
            refine ⟨fun h ↦ ?_, ?_⟩
            · dsimp only [G₂] at h
              rcases h with ⟨_, hj, hmod⟩ | ⟨heq, _⟩
              · exact ⟨.inr ⟨j.1, hj⟩,
                  by simpa [circulantBipartiteGraph_adj_inl_inr] using hmod, rfl⟩
              · omega
            · rintro ⟨i' | j', hmod, hEq⟩
              · dsimp only [embC] at hEq; nomatch hEq
              · have hj' : j = Fin.castLE (by omega) j' := by
                  simpa [embC] using hEq.symm
                subst hj'; dsimp only [G₂]
                exact Or.inl ⟨hi, j'.isLt,
                  by simpa [circulantBipartiteGraph_adj_inl_inr] using hmod⟩
        rw [hset, Finset.card_map, card_neighborFinset_eq_degree]
        exact degree_circulantBipartiteGraph_inl (by omega) ⟨i.1, hi⟩
      have hdeg_eq : ∀ i : Fin a, i.1 = a' → G₂.degree (.inl i) = b - a + 1 := by
        intro i heq; rw [← card_neighborFinset_eq_degree]
        have hset : G₂.neighborFinset (.inl i) =
            (univ.filter fun j : Fin b ↦ a' ≤ j.1).map Function.Embedding.inr := by
          ext x; rcases x with _ | j
          · simp [G₂]
          · simp only [mem_neighborFinset, G₂, Finset.mem_map, mem_filter, mem_univ,
              true_and, Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right]
            exact ⟨fun h ↦ h.elim (fun ⟨hi, _⟩ ↦ absurd hi (by omega)) (fun ⟨_, hge⟩ ↦ hge),
              fun hge ↦ Or.inr ⟨heq, hge⟩⟩
        rw [hset, Finset.card_map]
        have hsum := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
          (fun j : Fin b ↦ a' ≤ j.1)
        let e : Fin a' ↪ Fin b := ⟨fun r ↦ ⟨r.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
        have hf : univ.filter (fun j : Fin b ↦ ¬ a' ≤ j.1) = univ.map e := by
          ext j; simp only [mem_filter, mem_univ, true_and, not_le, Finset.mem_map, e, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨⟨j.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
        rw [hf, Finset.card_map, Finset.card_fin] at hsum
        simp only [card_univ, Fintype.card_fin] at hsum; omega
      have hfree₂ : (spiderStarLeaf d).Free G₂ := by
        rintro ⟨f⟩
        have hdeg_none : d + 1 ≤ G₂.degree (f none) := by
          rw [← card_neighborFinset_eq_degree]
          let emb : Fin (d + 1) ↪ Fin a ⊕ Fin b :=
            ⟨fun i ↦ f (.some ⟨i, ⟨0, by rcases i with ⟨_ | r, hr⟩ <;> simp⟩⟩),
             fun i₁ i₂ h ↦ by
               have h' := f.injective h; injection h' with h''
               exact (Sigma.mk.inj_iff.mp h'').1⟩
          have hsub : univ.map emb ⊆ G₂.neighborFinset (f none) := fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
            rw [mem_neighborFinset]; exact f.toHom.map_adj (by simp)
          exact (by rw [Finset.card_map, Finset.card_fin] : d + 1 = #(univ.map emb)).trans_le
            (Finset.card_le_card hsub)
        rcases hfn : f none with i | j
        · rw [hfn] at hdeg_none
          by_cases hi : i.1 < a'
          · rw [hdeg_lt i hi] at hdeg_none; omega
          · let V := Option (Σ r : Fin (d + 1), Fin (Fin.cases 2 (fun _ : Fin d ↦ 1) r))
            let v0 : V := .some ⟨0, ⟨0, by simp⟩⟩
            let w0 : V := .some ⟨0, ⟨1, by simp⟩⟩
            have hadj1 : G₂.Adj (f none) (f v0) := f.toHom.map_adj (by simp [v0])
            have hadj2 : G₂.Adj (f v0) (f w0) := f.toHom.map_adj (by simp [v0, w0])
            rw [hfn] at hadj1
            rcases hfv : f v0 with _ | jv
            · rw [hfv] at hadj1; exact False.elim hadj1
            · rw [hfv] at hadj1 hadj2; dsimp only [G₂] at hadj1
              rcases hadj1 with ⟨hi', _, _⟩ | ⟨_, hge⟩; · omega
              · rcases hfw : f w0 with iw | _
                · rw [hfw] at hadj2; dsimp only [G₂] at hadj2
                  rcases hadj2 with ⟨_, hj', _⟩ | ⟨hiw, _⟩; · omega
                  · have := f.injective
                      (by rw [hfw, hfn, Fin.ext (by omega : iw.1 = i.1)] : f w0 = f none)
                    simp [w0] at this
                · rw [hfw] at hadj2; exact False.elim hadj2
        · rw [hfn, ← card_neighborFinset_eq_degree] at hdeg_none
          by_cases hj : j.1 < a'
          · have hsub : G₂.neighborFinset (.inr j) ⊆
                ((circulantBipartiteGraph a' d).neighborFinset (.inr ⟨j.1, hj⟩)).map
                  ⟨embC, hembC_inj⟩ := by
              intro x hx; rw [mem_neighborFinset] at hx
              rcases x with i | _
              · dsimp only [G₂] at hx; rcases hx with ⟨hi, _, hmod⟩ | ⟨_, hge⟩
                · exact Finset.mem_map.mpr ⟨.inl ⟨i.1, hi⟩,
                    (mem_neighborFinset _ _ _).mpr
                      (by simpa [circulantBipartiteGraph_adj_inr_inl] using hmod), rfl⟩
                · omega
              · exact False.elim hx
            have hle_d := (Finset.card_le_card hsub).trans_eq
              (by rw [Finset.card_map, card_neighborFinset_eq_degree,
                degree_circulantBipartiteGraph_inr (by omega)])
            omega
          · have hsub : G₂.neighborFinset (.inr j) ⊆ {.inl ⟨a', by omega⟩} := by
              intro x hx; rw [mem_neighborFinset] at hx
              rcases x with i | _
              · dsimp only [G₂] at hx; rcases hx with ⟨_, hj', _⟩ | ⟨heq, _⟩
                · omega
                · exact Finset.mem_singleton.mpr (congrArg Sum.inl (Fin.ext heq))
              · exact False.elim hx
            have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
            omega
      have hcard₂ : #G₂.edgeFinset = d * (a - 1) + (b - a + 1) := by
        rw [← sum_degree_inl_eq_card_edgeFinset hG₂_le]
        let i_last : Fin a := ⟨a', by omega⟩
        rw [← Finset.add_sum_erase _ _ (mem_univ i_last), hdeg_eq i_last rfl]
        have hcongr : ∀ i ∈ univ.erase i_last, G₂.degree (.inl i) = d := fun i hi ↦
          hdeg_lt i (by
            have := (Finset.mem_erase.mp hi).1; have : i.1 ≠ a' := fun h ↦ this (Fin.ext h); omega)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        have : d * (a - 1) = (a - 1) * d := Nat.mul_comm _ _
        omega
      have hle := card_edgeFinset_le_bipartiteExtremalNumber hG₂_le hfree₂
      rw [Fintype.card_fin, Fintype.card_fin, hcard₂] at hle; exact hle

/-- **Theorem 8 (2), lower bound**: For `1 ≤ d`,
`(n / (d + 1)) * (d + 1) ^ 2 + (n % (d + 1)) ^ 2 ≤ ex_b(n, S_{3, d*1})`. -/
theorem bipartiteExtremalNumberSymm_spiderLongStarLeaf_ge {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (n / (d + 1)) * (d + 1) ^ 2 + (n % (d + 1)) ^ 2 ≤
      bipartiteExtremalNumberSymm n (spiderLongStarLeaf d) := by
  have hfree : (spiderLongStarLeaf d).Free (blockCompleteBipartiteGraph n (d + 1)) := by
    have h_no_left : ∀ f : spiderLongStarLeaf d →g blockCompleteBipartiteGraph n (d + 1),
        Function.Injective f → ∀ i0 : Fin n, f none ≠ .inl i0 := by
      intro f hinj i0 hfn
      let blk : Fin n ⊕ Fin n → ℕ | .inl i => i.1 / (d + 1) | .inr j => j.1 / (d + 1)
      have hadj_blk : ∀ {u v}, (spiderLongStarLeaf d).Adj u v → blk (f u) = blk (f v) := by
        intro u v hadj
        have hG := f.map_adj hadj
        rcases hfu : f _ with iu | ju <;> rcases hfv : f _ with iv | jv <;>
          simp [hfu, hfv, blk] at hG ⊢ <;> omega
      let V := Option (Σ i : Fin (d + 1), Fin (Fin.cases 3 (fun _ : Fin d ↦ 1) i))
      let v_i : Fin (d + 1) → V := fun i ↦ .some ⟨i, ⟨0, by rcases i with ⟨_ | r, hr⟩ <;> simp⟩⟩
      let w1 : V := .some ⟨0, ⟨1, by simp⟩⟩
      let w2 : V := .some ⟨0, ⟨2, by simp⟩⟩
      let c := blk (f none)
      have h_inr_vi : ∀ i, ∃ j : Fin n, f (v_i i) = .inr j ∧ j.1 / (d + 1) = c := fun i ↦ by
        have hG := f.map_adj (by simp [v_i] : (spiderLongStarLeaf d).Adj none (v_i i))
        rw [hfn] at hG
        rcases hfv : f (v_i i) with _ | jv <;> simp [hfv] at hG
        exact ⟨jv, rfl, by simpa [hfv, blk] using
          (hadj_blk (by simp [v_i] : (spiderLongStarLeaf d).Adj none (v_i i))).symm⟩
      obtain ⟨j0', hj0', _⟩ := h_inr_vi 0
      have hG1 := f.map_adj (by simp [v_i, w1] : (spiderLongStarLeaf d).Adj (v_i 0) w1)
      rw [hj0'] at hG1
      obtain ⟨iw1, hfw1⟩ : ∃ iw1, f w1 = .inl iw1 := by
        rcases h : f w1 with iw1 | jw1
        · exact ⟨iw1, rfl⟩
        · rw [h] at hG1; simp at hG1
      have hG2 := f.map_adj (by simp [w1, w2] : (spiderLongStarLeaf d).Adj w1 w2)
      rw [hfw1] at hG2
      obtain ⟨jw2, hfw2⟩ : ∃ jw2, f w2 = .inr jw2 := by
        rcases h : f w2 with iw2 | jw2
        · rw [h] at hG2; simp at hG2
        · exact ⟨jw2, rfl⟩
      have hcw2 : jw2.1 / (d + 1) = c := by
        have h1 := (hadj_blk (by simp [w1, w2] : (spiderLongStarLeaf d).Adj w1 w2)).symm
        have h2 := (hadj_blk (by simp [v_i, w1] : (spiderLongStarLeaf d).Adj (v_i 0) w1)).symm
        have h3 := (hadj_blk (by simp [v_i] : (spiderLongStarLeaf d).Adj none (v_i 0))).symm
        simpa [hfw2, blk] using h1.trans (h2.trans h3)
      let mods : Finset ℕ := insert (jw2.1 % (d + 1))
        ((univ : Finset (Fin (d + 1))).image fun i ↦ (h_inr_vi i).choose.1 % (d + 1))
      have hsub : mods ⊆ Finset.range (d + 1) := fun r hr ↦ by
        simp only [mods, Finset.mem_insert, Finset.mem_image, mem_univ, true_and] at hr
        rcases hr with rfl | ⟨i, rfl⟩ <;> exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      have hnot_mem : jw2.1 % (d + 1) ∉
          (univ : Finset (Fin (d + 1))).image fun i ↦ (h_inr_vi i).choose.1 % (d + 1) := by
        simp only [Finset.mem_image, mem_univ, true_and, not_exists]
        intro i hmod
        have hval : jw2.1 = (h_inr_vi i).choose.1 := by
          set b := (h_inr_vi i).choose.1
          have hdiv : jw2.1 / (d + 1) = b / (d + 1) := hcw2.trans (h_inr_vi i).choose_spec.2.symm
          have hmul : (d + 1) * (jw2.1 / (d + 1)) = (d + 1) * (b / (d + 1)) :=
            congrArg ((d + 1) * ·) hdiv
          have h1 := Nat.div_add_mod jw2.1 (d + 1); have h2 := Nat.div_add_mod b (d + 1); omega
        have heq_f : f w2 = f (v_i i) := by
          rw [hfw2, (h_inr_vi i).choose_spec.1, Fin.ext hval]
        have hne_w2 : w2 ≠ v_i i := fun h ↦ by
          have : (2 : ℕ) = 0 := congrArg (fun x ↦ match x with | none => 99 | some s => s.2.1) h
          omega
        exact hne_w2 (hinj heq_f)
      have hinj_mod : Set.InjOn (fun i : Fin (d + 1) ↦ (h_inr_vi i).choose.1 % (d + 1))
          (univ : Finset (Fin (d + 1))) := fun i _ j _ hmod ↦ by
        dsimp only at hmod
        have hval : (h_inr_vi i).choose.1 = (h_inr_vi j).choose.1 := by
          set a := (h_inr_vi i).choose.1; set b := (h_inr_vi j).choose.1
          have hdiv : a / (d + 1) = b / (d + 1) :=
            (h_inr_vi i).choose_spec.2.trans (h_inr_vi j).choose_spec.2.symm
          have hmul : (d + 1) * (a / (d + 1)) = (d + 1) * (b / (d + 1)) :=
            congrArg ((d + 1) * ·) hdiv
          have h1 := Nat.div_add_mod a (d + 1); have h2 := Nat.div_add_mod b (d + 1); omega
        have heq_f : f (v_i i) = f (v_i j) := by
          rw [(h_inr_vi i).choose_spec.1, (h_inr_vi j).choose_spec.1, Fin.ext hval]
        exact congrArg Sigma.fst (Option.some.inj (hinj heq_f))
      have hcard_le := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injOn hinj_mod,
        Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    rintro ⟨f⟩
    rcases hfn : f none with i0 | j0
    · exact h_no_left f.toHom f.injective i0 hfn
    · let swap : blockCompleteBipartiteGraph n (d + 1) →g blockCompleteBipartiteGraph n (d + 1) :=
        ⟨Equiv.sumComm (Fin n) (Fin n), by
          intro u v hadj
          rcases u with u | u <;> rcases v with v | v <;>
            simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
              blockCompleteBipartiteGraph_adj_inl_inl, blockCompleteBipartiteGraph_adj_inl_inr,
              blockCompleteBipartiteGraph_adj_inr_inl,
              blockCompleteBipartiteGraph_adj_inr_inr] at hadj ⊢ <;>
            exact hadj.symm⟩
      exact h_no_left (swap.comp f.toHom)
        ((Equiv.sumComm (Fin n) (Fin n)).injective.comp f.injective) j0 (by simp [swap, hfn])
  have hle := card_edgeFinset_le_bipartiteExtremalNumber
    (blockCompleteBipartiteGraph_le n (d + 1)) hfree
  rw [Fintype.card_fin, card_edgeFinset_blockCompleteBipartiteGraph (by omega)] at hle
  exact hle

private lemma card_lt_of_spiderLongStarLeaf_free_of_exists_degree_ge {d n : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    (h_le : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (h_free : (spiderLongStarLeaf d).Free G) (hex : ∃ v₀, d + 2 ≤ G.degree v₀) :
    #G.edgeFinset < (d + 1) * n := by
  classical
  obtain ⟨v₀, hv₀⟩ := hex
  have h_dist2_deg1 : ∀ {v u z : Fin n ⊕ Fin n},
      d + 2 ≤ G.degree v → G.Adj v u → G.Adj u z → z ≠ v → G.degree z = 1 := by
    intro v u z hv hvu huz hzv
    have hpos : 1 ≤ G.degree z := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr huz.symm⟩
    by_contra hne1
    have hsub : 1 ≤ #(G.neighborFinset z \ {u}) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
        (Finset.singleton_subset_iff.mpr ((mem_neighborFinset _ _ _).mpr huz.symm)),
        Finset.card_singleton, card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hsub
    obtain ⟨hw_adj, hw_ne⟩ := Finset.mem_sdiff.mp hw_mem
    rw [mem_neighborFinset] at hw_adj; rw [Finset.mem_singleton] at hw_ne
    have hrem : d + #{u, w} ≤ #(G.neighborFinset v) := by
      have hle2 : #{u, w} ≤ 2 := Finset.card_le_two
      rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hrem
    exact h_free (spiderLongStarLeaf_isContained h_le hvu huz hw_adj
      hzv.symm (Ne.symm hw_ne) hys_inj
      (fun k ↦ (mem_neighborFinset _ _ _).mp (hys_mem k).1)
      (fun k hk ↦ (hys_mem k).2 (by simp [hk]))
      (fun k hk ↦ (hys_mem k).2 (by simp [hk])))
  let Centers : Finset (Fin n ⊕ Fin n) := univ.filter fun v ↦ d + 2 ≤ G.degree v
  let C : (Fin n ⊕ Fin n) → Finset (Fin n ⊕ Fin n) := fun v ↦ univ.filter fun x ↦
    x = v ∨ G.Adj v x ∨ ∃ u, G.Adj v u ∧ G.Adj u x
  have hC_closed : ∀ v ∈ Centers, ∀ {x y : Fin n ⊕ Fin n}, x ∈ C v → G.Adj x y → y ∈ C v := by
    intro v hv x y hx hxy
    have hv_deg : d + 2 ≤ G.degree v := (mem_filter.mp hv).2
    rcases (mem_filter.mp hx).2 with rfl | hadj1 | ⟨u, hvu, hux⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl hxy)⟩
    · exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨x, hadj1, hxy⟩)⟩
    · by_cases hyv : y = v
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl hyv⟩
      · by_cases hxv : x = v
        · exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl (hxv ▸ hxy))⟩
        · by_cases hyu : y = u
          · exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl (hyu ▸ hvu))⟩
          · have hx1 := h_dist2_deg1 hv_deg hvu hux hxv
            rw [← card_neighborFinset_eq_degree] at hx1
            have hsub : ({u, y} : Finset (Fin n ⊕ Fin n)) ⊆ G.neighborFinset x := fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp [hux.symm, hxy]
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hyu), hx1] at hcard; omega
  have hEC_le : ∀ v ∈ Centers,
      #(G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ C v) ≤ #(C v) - 1 := by
    intro v hv
    have hv_deg : d + 2 ≤ G.degree v := (mem_filter.mp hv).2
    let EC := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ C v
    let rk := Fintype.equivFin (Fin n ⊕ Fin n)
    let orient : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin n ⊕ Fin n := fun x y ↦
      if x = v then y else if y = v then x
      else if G.Adj v x ∧ ¬ G.Adj v y then y
      else if G.Adj v y ∧ ¬ G.Adj v x then x
      else if rk x ≤ rk y then x else y
    have horient_symm : ∀ x y, orient x y = orient y x := by
      intro x y; by_cases hxy : x = y
      · subst hxy; rfl
      · have hrk_ne : (rk x).1 ≠ (rk y).1 := fun h ↦ hxy (rk.injective (Fin.ext h))
        dsimp only [orient]
        by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp only [hxv, hyv, ↓reduceIte]
        by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y <;>
          simp only [h1, h2, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false]
        all_goals (split_ifs <;> first | rfl | omega)
    let f : Sym2 (Fin n ⊕ Fin n) → Fin n ⊕ Fin n := Sym2.lift ⟨orient, horient_symm⟩
    have hf_prop : ∀ e ∈ EC, f e ∈ C v \ {v} ∧ f e ∈ e ∧
        (G.Adj v (f e) ∧ e = s(v, f e) ∨ ¬ G.Adj v (f e) ∧ #(G.neighborFinset (f e)) = 1) := by
      intro e he; obtain ⟨heG, heC⟩ := mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset] at heG
        have hxC : x ∈ C v := heC x (Sym2.mem_mk_left _ _)
        have hyC : y ∈ C v := heC y (Sym2.mem_mk_right _ _)
        suffices h : ∀ w, f s(x, y) = w → w ∈ C v \ {v} ∧ w ∈ s(x, y) ∧
            (G.Adj v w ∧ s(x, y) = s(v, w) ∨ ¬ G.Adj v w ∧ #(G.neighborFinset w) = 1) from
          h (f s(x, y)) rfl
        intro w hw; simp only [f, Sym2.lift_mk] at hw
        by_cases hxv : x = v
        · have hor : orient x y = y := ite_eq_left_iff.mpr fun h ↦ absurd hxv h
          have hyv : y ≠ v := fun h ↦ G.loopless.irrefl v (by rwa [hxv, h] at heG)
          have hwy : w = y := hw.symm.trans hor; subst hwy
          exact ⟨mem_sdiff.mpr ⟨hyC, Finset.mem_singleton.not.mpr hyv⟩,
            Sym2.mem_mk_right _ _, Or.inl ⟨hxv ▸ heG, hxv ▸ rfl⟩⟩
        · by_cases hyv : y = v
          · have hor : orient x y = x := by
              dsimp only [orient]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxv),
                ite_eq_left_iff.mpr (fun h ↦ absurd hyv h)]
            have hwx : w = x := hw.symm.trans hor; subst hwx
            exact ⟨mem_sdiff.mpr ⟨hxC, Finset.mem_singleton.not.mpr hxv⟩,
              Sym2.mem_mk_left _ _, Or.inl ⟨(hyv ▸ heG).symm, hyv ▸ Sym2.eq_swap⟩⟩
          · by_cases hax : G.Adj v x
            · have hnay : ¬ G.Adj v y := fun hay ↦ by
                have h1 := side_ne_of_le_completeBipartiteGraph h_le heG
                have h2 := side_ne_of_le_completeBipartiteGraph h_le hax
                have h3 := side_ne_of_le_completeBipartiteGraph h_le hay
                cases a : v.isLeft <;> cases b : x.isLeft <;> cases c : y.isLeft <;> simp_all
              have hor : orient x y = y := by
                dsimp only [orient]
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxv),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hyv),
                  ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hax, hnay⟩ h)]
              have hwy : w = y := hw.symm.trans hor; subst hwy
              refine ⟨mem_sdiff.mpr ⟨hyC, Finset.mem_singleton.not.mpr hyv⟩,
                Sym2.mem_mk_right _ _, Or.inr ⟨hnay, ?_⟩⟩
              rcases (mem_filter.mp hyC).2 with rfl | hadj | ⟨u, hvu, huy⟩
              · exact absurd rfl hyv
              · exact absurd hadj hnay
              · rw [card_neighborFinset_eq_degree]; exact h_dist2_deg1 hv_deg hvu huy hyv
            · rcases (mem_filter.mp hxC).2 with rfl | hadj | ⟨u, hvu, hux⟩
              · exact absurd rfl hxv
              · exact absurd hadj hax
              · have hx1 := h_dist2_deg1 hv_deg hvu hux hxv
                rw [← card_neighborFinset_eq_degree] at hx1
                have hadj_xy : G.Adj x y := G.mem_edgeSet.mp heG
                have hsub : ({u, y} : Finset (Fin n ⊕ Fin n)) ⊆ G.neighborFinset x := fun z hz ↦ by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> simp [hux.symm, hadj_xy]
                have hcard := Finset.card_le_card hsub
                have hyu : y = u := by
                  by_contra hne; rw [Finset.card_pair (Ne.symm hne), hx1] at hcard; omega
                have hor : orient x y = x := by
                  dsimp only [orient]
                  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxv),
                    ite_eq_right_iff.mpr (fun h ↦ absurd h hyv),
                    ite_eq_right_iff.mpr (fun h : G.Adj v x ∧ ¬ G.Adj v y ↦ absurd h.1 hax),
                    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hyu ▸ hvu, hax⟩ h)]
                have hwx : w = x := hw.symm.trans hor; subst hwx
                exact ⟨mem_sdiff.mpr ⟨hxC, Finset.mem_singleton.not.mpr hxv⟩,
                  Sym2.mem_mk_left _ _, Or.inr ⟨hax, hx1⟩⟩
    have hvC : v ∈ C v := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
    have hcard_sdiff : #(C v \ {v}) = #(C v) - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvC),
        Finset.card_singleton]
    rw [← hcard_sdiff]
    refine Finset.card_le_card_of_injOn f (fun e he ↦ (hf_prop e he).1)
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    have hp1 := hf_prop e₁ he₁; have hp2 := hf_prop e₂ he₂
    set z := f e₂; have hz1 : f e₁ = z := heq; rw [hz1] at hp1
    rcases hp1.2.2 with ⟨hadj1, he1⟩ | ⟨hnadj1, hdeg1⟩ <;>
      rcases hp2.2.2 with ⟨hadj2, he2⟩ | ⟨hnadj2, _⟩
    · rw [he1, he2]
    · exact absurd hadj1 hnadj2
    · exact absurd hadj2 hnadj1
    · obtain ⟨he1G, _⟩ := mem_filter.mp he₁; obtain ⟨he2G, _⟩ := mem_filter.mp he₂
      have hmem1 := hp1.2.1; have hmem2 := hp2.2.1
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          rw [mem_edgeFinset] at he1G he2G
          obtain ⟨w₁, hw1_eq, hw1_adj⟩ : ∃ w₁, s(a₁, b₁) = s(z, w₁) ∧ G.Adj z w₁ := by
            rcases Sym2.mem_iff.mp hmem1 with hz_eq | hz_eq <;> rw [hz_eq]
            · exact ⟨b₁, rfl, he1G⟩
            · exact ⟨a₁, Sym2.eq_swap, he1G.symm⟩
          obtain ⟨w₂, hw2_eq, hw2_adj⟩ : ∃ w₂, s(a₂, b₂) = s(z, w₂) ∧ G.Adj z w₂ := by
            rcases Sym2.mem_iff.mp hmem2 with hz_eq | hz_eq <;> rw [hz_eq]
            · exact ⟨b₂, rfl, he2G⟩
            · exact ⟨a₂, Sym2.eq_swap, he2G.symm⟩
          have hsub : ({w₁, w₂} : Finset (Fin n ⊕ Fin n)) ⊆ G.neighborFinset z := fun w hw ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> simp [hw1_adj, hw2_adj]
          have hcard := Finset.card_le_card hsub
          have hw12 : w₁ = w₂ := by
            by_contra hne; rw [Finset.card_pair hne, hdeg1] at hcard; omega
          rw [hw1_eq, hw2_eq, hw12]
  let H : Finset (Fin n ⊕ Fin n) := Centers.biUnion C
  have hH_closed : ∀ {x y : Fin n ⊕ Fin n}, x ∈ H → G.Adj x y → y ∈ H := fun hx hxy ↦ by
    obtain ⟨v, hv, hxC⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨v, hv, hC_closed v hv hxC hxy⟩
  let ℐ : Finset (Finset (Fin n ⊕ Fin n)) := Centers.image C
  have hC_sub : ∀ (v₁ v₂ : Fin n ⊕ Fin n), v₂ ∈ Centers → v₁ ∈ C v₂ → C v₁ ⊆ C v₂ :=
    fun v₁ v₂ hv₂ hv1 y hy ↦ by
      rcases (mem_filter.mp hy).2 with rfl | hadj1 | ⟨u, hvu, hux⟩
      · exact hv1
      · exact hC_closed v₂ hv₂ hv1 hadj1
      · exact hC_closed v₂ hv₂ (hC_closed v₂ hv₂ hv1 hvu) hux
  have hℐ_disj : (ℐ : Set (Finset (Fin n ⊕ Fin n))).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨v₁, hv₁, hK₁_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK₁)
    obtain ⟨v₂, hv₂, hK₂_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK₂)
    rw [← hK₁_eq, ← hK₂_eq] at hne ⊢
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    have hv1_in_C2 : v₁ ∈ C v₂ := by
      rcases (mem_filter.mp hx1).2 with rfl | hadj1 | ⟨u, hvu, hux⟩
      · exact hx2
      · exact hC_closed v₂ hv₂ hx2 hadj1.symm
      · exact hC_closed v₂ hv₂ (hC_closed v₂ hv₂ hx2 hux.symm) hvu.symm
    have hv2_in_C1 : v₂ ∈ C v₁ := by
      rcases (mem_filter.mp hx2).2 with rfl | hadj2 | ⟨u, hvu, hux⟩
      · exact hx1
      · exact hC_closed v₁ hv₁ hx1 hadj2.symm
      · exact hC_closed v₁ hv₁ (hC_closed v₁ hv₁ hx1 hux.symm) hvu.symm
    exact Finset.Subset.antisymm (hC_sub v₁ v₂ hv₂ hv1_in_C2) (hC_sub v₂ v₁ hv₁ hv2_in_C1)
  have hH_eq_biUnion : H = ℐ.biUnion id := by
    ext x; simp only [H, ℐ, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨v, hv, hx⟩ ↦ ⟨C v, ⟨v, hv, rfl⟩, hx⟩, fun ⟨_, ⟨v, hv, rfl⟩, hx⟩ ↦ ⟨v, hv, hx⟩⟩
  have hH_card : #H = ∑ K ∈ ℐ, #K := by rw [hH_eq_biUnion, Finset.card_biUnion hℐ_disj]; rfl
  have hv₀_cent : v₀ ∈ Centers := mem_filter.mpr ⟨mem_univ _, hv₀⟩
  have hℐ_pos : 1 ≤ #ℐ := Finset.card_pos.mpr ⟨C v₀, Finset.mem_image.mpr ⟨v₀, hv₀_cent, rfl⟩⟩
  let EH := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ H
  have hEH_le : #EH ≤ #H - 1 := by
    have hsub : EH ⊆ ℐ.biUnion fun K ↦ G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K := by
      intro e he; obtain ⟨heG, heH⟩ := mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset] at heG
        obtain ⟨v, hv, hxC⟩ := Finset.mem_biUnion.mp (heH x (Sym2.mem_mk_left _ _))
        refine Finset.mem_biUnion.mpr ⟨C v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
          mem_filter.mpr ⟨mem_edgeFinset.mpr heG, fun z hz ↦ ?_⟩⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hxC
        · exact hC_closed v hv hxC heG
    have hsum_le : ∑ K ∈ ℐ, #(G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K) + #ℐ ≤ ∑ K ∈ ℐ, #K := by
      calc ∑ K ∈ ℐ, #(G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K) + #ℐ
          = ∑ K ∈ ℐ, (#(G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ K) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K ∈ ℐ, #K := Finset.sum_le_sum fun K hK ↦ by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hK
            have h1 := hEC_le v hv
            have hpos : 1 ≤ #(C v) :=
              Finset.card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
            omega
    exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans (by omega)
  let SA : Finset (Fin n) := univ.filter fun i ↦ (.inl i : Fin n ⊕ Fin n) ∈ H
  let SB : Finset (Fin n) := univ.filter fun j ↦ (.inr j : Fin n ⊕ Fin n) ∈ H
  have hH_ab : #H = #SA + #SB := by
    have heq : H = SA.map Function.Embedding.inl ∪ SB.map Function.Embedding.inr := by
      ext x; rcases x with i | j <;> simp [SA, SB]
    rw [heq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
    nomatch h
  let s := max #SA #SB
  have hs_ge : d + 2 ≤ s := by
    have hCv₀_sub : C v₀ ⊆ H := Finset.subset_biUnion_of_mem C hv₀_cent
    rcases hv₀_side : v₀ with i0 | j0
    · have hsub : G.neighborFinset (.inl i0) ⊆ SB.map Function.Embedding.inr := fun x hx ↦ by
        rw [mem_neighborFinset] at hx
        have hxC : x ∈ C v₀ := mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl (hv₀_side ▸ hx))⟩
        rcases x with _ | j'; · have := h_le hx; simp at this
        · exact Finset.mem_map.mpr ⟨j', mem_filter.mpr ⟨mem_univ _, hCv₀_sub hxC⟩, rfl⟩
      have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
      rw [card_neighborFinset_eq_degree, ← hv₀_side] at hcard
      exact le_trans hv₀ (le_trans hcard (le_max_right _ _))
    · have hsub : G.neighborFinset (.inr j0) ⊆ SA.map Function.Embedding.inl := fun x hx ↦ by
        rw [mem_neighborFinset] at hx
        have hxC : x ∈ C v₀ := mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl (hv₀_side ▸ hx))⟩
        rcases x with i' | _
        · exact Finset.mem_map.mpr ⟨i', mem_filter.mpr ⟨mem_univ _, hCv₀_sub hxC⟩, rfl⟩
        · have := h_le hx; simp at this
      have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
      rw [card_neighborFinset_eq_degree, ← hv₀_side] at hcard
      exact le_trans hv₀ (le_trans hcard (le_max_left _ _))
  have hs_le_n : s ≤ n := max_le
    ((Finset.card_le_univ SA).trans_eq (Fintype.card_fin n))
    ((Finset.card_le_univ SB).trans_eq (Fintype.card_fin n))
  have h_out_deg : ∀ x ∉ H, G.degree x ≤ d + 1 := fun x hx ↦ by
    by_contra hgt
    exact hx (Finset.mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, by omega⟩,
      mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩)
  have h_rem_side : ∀ {G' : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G'.Adj],
      G' ≤ completeBipartiteGraph (Fin n) (Fin n) →
      ∀ (S' : Finset (Fin n)), (∀ i ∉ S', G'.degree (.inl i) ≤ d + 1) →
      #(G'.edgeFinset.filter fun e ↦ ∃ i ∉ S', (.inl i : Fin n ⊕ Fin n) ∈ e) ≤
        (d + 1) * (n - #S') := by
    intro G' _ hG'_le S' hdeg'
    have hsub : (G'.edgeFinset.filter fun e ↦ ∃ i ∉ S', (.inl i : Fin n ⊕ Fin n) ∈ e) ⊆
        (univ \ S').biUnion fun i ↦ (G'.neighborFinset (.inl i)).image fun y ↦ s(.inl i, y) := by
      intro e he; obtain ⟨heG, i, hiS, hmem⟩ := mem_filter.mp he
      rw [mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hiS⟩,
            Finset.mem_image.mpr ⟨y, (mem_neighborFinset _ _ _).mpr heG, rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hiS⟩,
            Finset.mem_image.mpr ⟨x, (mem_neighborFinset _ _ _).mpr heG.symm, Sym2.eq_swap⟩⟩
    calc #(G'.edgeFinset.filter fun e ↦ ∃ i ∉ S', (.inl i : Fin n ⊕ Fin n) ∈ e)
        ≤ ∑ i ∈ univ \ S', #((G'.neighborFinset (.inl i)).image fun y ↦ s(.inl i, y)) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ univ \ S', (d + 1) := Finset.sum_le_sum fun i hi ↦
          (Finset.card_image_le.trans (by rw [card_neighborFinset_eq_degree])).trans
            (hdeg' i (mem_sdiff.mp hi).2)
      _ = (d + 1) * (n - #S') := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.subset_univ _), card_univ, Fintype.card_fin, mul_comm]
  have h_rem_edges : #(G.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, x ∈ H) ≤ (d + 1) * (n - s) := by
    by_cases hAB : #SB ≤ #SA
    · dsimp only [s]; rw [max_eq_left hAB]
      have hsub : (G.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, x ∈ H) ⊆
          G.edgeFinset.filter fun e ↦ ∃ i ∉ SA, (.inl i : Fin n ⊕ Fin n) ∈ e := by
        intro e he; obtain ⟨heG, heNot⟩ := mem_filter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset] at heG
          have hxNot : x ∉ H := fun hxH ↦ heNot fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact hxH
            · exact hH_closed hxH heG
          have hcb := h_le heG
          rcases x with i | j <;> rcases y with i' | j' <;> simp at hcb
          · exact mem_filter.mpr ⟨mem_edgeFinset.mpr heG, i,
              fun hiS ↦ hxNot (mem_filter.mp hiS).2, Sym2.mem_mk_left _ _⟩
          · exact mem_filter.mpr ⟨mem_edgeFinset.mpr heG, i',
              fun hiS ↦ hxNot (hH_closed (mem_filter.mp hiS).2 heG.symm), Sym2.mem_mk_right _ _⟩
      exact (Finset.card_le_card hsub).trans (h_rem_side h_le SA fun i hi ↦
        h_out_deg (.inl i) fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    · dsimp only [s]; rw [max_eq_right (by omega)]
      have hsub : (G.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, x ∈ H) ⊆
          ((swapSides G).edgeFinset.filter fun e ↦ ∃ j ∉ SB, (.inl j : Fin n ⊕ Fin n) ∈ e).map
            ⟨Sym2.map (Equiv.sumComm _ _), Sym2.map.injective (Equiv.sumComm _ _).injective⟩ := by
        intro e he; obtain ⟨heG, heNot⟩ := mem_filter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeFinset] at heG
          have hxNot : x ∉ H := fun hxH ↦ heNot fun z hz ↦ by
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact hxH
            · exact hH_closed hxH heG
          have hcb := h_le heG
          rcases x with i | j <;> rcases y with i' | j' <;> simp at hcb
          · refine Finset.mem_map.mpr ⟨s(.inl j', .inr i),
              mem_filter.mpr ⟨mem_edgeFinset.mpr ((swapSides_adj_inl_inr G j' i).mpr heG.symm), j',
                fun hjS ↦ hxNot (hH_closed (mem_filter.mp hjS).2 heG.symm),
                Sym2.mem_mk_left _ _⟩, ?_⟩
            simp [Sym2.eq_swap]
          · refine Finset.mem_map.mpr ⟨s(.inl j, .inr i'),
              mem_filter.mpr ⟨mem_edgeFinset.mpr ((swapSides_adj_inl_inr G j i').mpr heG), j,
                fun hjS ↦ hxNot (mem_filter.mp hjS).2, Sym2.mem_mk_left _ _⟩, ?_⟩
            simp
      calc #(G.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, x ∈ H)
          ≤ #((swapSides G).edgeFinset.filter fun e ↦ ∃ j ∉ SB, (.inl j : Fin n ⊕ Fin n) ∈ e) :=
            (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
        _ ≤ (d + 1) * (n - #SB) := h_rem_side (swapSides_le h_le) SB fun j hj ↦ by
            rw [degree_swapSides_inl]
            exact h_out_deg (.inr j) fun h ↦ hj (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hsplit : #G.edgeFinset = #EH + #(G.edgeFinset.filter fun e ↦ ¬ ∀ x ∈ e, x ∈ H) :=
    (Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e ↦ ∀ x ∈ e, x ∈ H)).symm
  have hmul : (d + 1) * s + (d + 1) * (n - s) = (d + 1) * n := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hs_le_n]
  have h2s : 2 * s ≤ (d + 1) * s := Nat.mul_le_mul_right s (by omega)
  omega

/-- **Theorem 8 (2), upper bound**: For `1 ≤ d`,
`ex_b(n, S_{3, d*1}) ≤ (d + 1) * n`. -/
theorem bipartiteExtremalNumberSymm_spiderLongStarLeaf_le {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    bipartiteExtremalNumberSymm n (spiderLongStarLeaf d) ≤ (d + 1) * n := by
  classical
  rw [bipartiteExtremalNumberSymm_def, ← Fintype.card_fin n, bipartiteExtremalNumber_le_iff]
  intro G _ h_le h_free
  by_cases hmax : ∀ v : Fin n ⊕ Fin n, G.degree v ≤ d + 1
  · rw [Fintype.card_fin]
    exact (card_edgeFinset_le_card_mul_of_degree_inl_le h_le (fun i ↦ hmax (.inl i))).trans_eq
      (by simp [Nat.mul_comm])
  · push Not at hmax; obtain ⟨v₀, hv₀⟩ := hmax; rw [Fintype.card_fin]
    exact Nat.le_of_lt
      (card_lt_of_spiderLongStarLeaf_free_of_exists_degree_ge hd h_le h_free ⟨v₀, by omega⟩)

/-- **Theorem 8 (2), equality characterization**: For `1 ≤ d`,
`ex_b(n, S_{3, d*1}) = (d + 1) * n` if and only if `(d + 1) ∣ n`. -/
theorem bipartiteExtremalNumberSymm_spiderLongStarLeaf_eq_iff {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    bipartiteExtremalNumberSymm n (spiderLongStarLeaf d) = (d + 1) * n ↔ (d + 1) ∣ n := by
  classical
  refine ⟨fun heq ↦ ?_, fun hdvd ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact dvd_zero _
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hpos : 0 < (d + 1) * n := Nat.mul_pos (by omega) hn
      have hlt := lt_bipartiteExtremalNumber_iff (V₁ := Fin n) (V₂ := Fin n)
        (spiderLongStarLeaf d) ((d + 1) * n - 1)
      rw [Fintype.card_fin] at hlt
      simp only [bipartiteExtremalNumberSymm_def] at heq; rw [heq] at hlt
      obtain ⟨G, _, h_le, h_free, hcard_gt⟩ := hlt.mp (by omega)
      have hcard_le : #G.edgeFinset ≤ (d + 1) * n := by
        have := bipartiteExtremalNumberSymm_spiderLongStarLeaf_le hd n
        rw [bipartiteExtremalNumberSymm_def, ← Fintype.card_fin n,
          bipartiteExtremalNumber_le_iff] at this
        simpa only [Fintype.card_fin] using this h_le h_free
      have hcard : #G.edgeFinset = (d + 1) * n := by omega
      have hmax : ∀ v : Fin n ⊕ Fin n, G.degree v ≤ d + 1 := fun v ↦ by
        by_contra hgt
        have := card_lt_of_spiderLongStarLeaf_free_of_exists_degree_ge hd h_le h_free ⟨v, by omega⟩
        omega
      have hdeg_side : ∀ {H : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel H.Adj],
          H ≤ completeBipartiteGraph (Fin n) (Fin n) → #H.edgeFinset = (d + 1) * n →
          (∀ v, H.degree v ≤ d + 1) → ∀ i : Fin n, H.degree (.inl i) = d + 1 := by
        intro H _ hH_le hH_card hH_max i; by_contra hne
        have hlt_i : H.degree (.inl i) < d + 1 := by have := hH_max (.inl i); omega
        have hsum : ∑ i' : Fin n, H.degree (.inl i') < (d + 1) * n := by
          rw [← Finset.add_sum_erase _ _ (mem_univ i)]
          have hrest : ∑ i' ∈ univ.erase i, H.degree (.inl i') ≤ (d + 1) * (n - 1) :=
            (Finset.sum_le_sum fun i' _ ↦ hH_max (.inl i')).trans_eq
              (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (mem_univ _),
                card_univ, Fintype.card_fin, mul_comm])
          have hmul : d + 1 + (d + 1) * (n - 1) = (d + 1) * n := by
            calc d + 1 + (d + 1) * (n - 1) = (d + 1) * (1 + (n - 1)) := by ring
              _ = (d + 1) * n := by rw [Nat.add_sub_of_le hn]
          omega
        rw [sum_degree_inl_eq_card_edgeFinset hH_le] at hsum; omega
      have hdeg_inl : ∀ i : Fin n, G.degree (.inl i) = d + 1 := hdeg_side h_le hcard hmax
      have hdeg_inr : ∀ j : Fin n, G.degree (.inr j) = d + 1 := fun j ↦ by
        rw [← degree_swapSides_inl G]
        exact hdeg_side (swapSides_le h_le) ((card_edgeFinset_swapSides G).trans hcard)
          (fun v ↦ by
            rcases v with j' | i' <;> simp [degree_swapSides_inl, degree_swapSides_inr, hmax]) j
      let N : Fin n → Finset (Fin n ⊕ Fin n) := fun i ↦ G.neighborFinset (.inl i)
      have hN_eq : ∀ {i₁ i₂ : Fin n} {y₀ : Fin n ⊕ Fin n},
          y₀ ∈ N i₁ → y₀ ∈ N i₂ → N i₁ = N i₂ := by
        intro i₁ i₂ y₀ hy1 hy2
        by_cases hi12 : i₁ = i₂; · subst hi12; rfl
        · rw [mem_neighborFinset] at hy1 hy2; have hcb := h_le hy1
          rcases y₀ with _ | j₀; · simp at hcb
          · apply Finset.eq_of_subset_of_card_le
            · intro x hx; rw [mem_neighborFinset] at hx ⊢; have hcbx := h_le hx
              rcases x with _ | j; · simp at hcbx
              · by_cases hjj0 : j = j₀; · subst hjj0; exact hy2
                · by_contra hnot
                  have hrem : d + #{(.inl i₁ : Fin n ⊕ Fin n)} ≤ #(G.neighborFinset (.inr j)) := by
                    rw [Finset.card_singleton, card_neighborFinset_eq_degree, hdeg_inr j]
                  obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hrem
                  exact h_free (spiderLongStarLeaf_isContained h_le hx.symm hy1 hy2.symm
                    (fun h ↦ hnot (h ▸ hy2)) (fun h ↦ hi12 (Sum.inl.inj h)) hys_inj
                    (fun k ↦ (mem_neighborFinset _ _ _).mp (hys_mem k).1)
                    (fun k hk ↦ (hys_mem k).2 (Finset.mem_singleton.mpr hk))
                    (fun k hk ↦ hnot (hk ▸ ((mem_neighborFinset _ _ _).mp (hys_mem k).1).symm)))
            · simp only [N, card_neighborFinset_eq_degree, hdeg_inl]; exact le_rfl
      have hfiber : ∀ S ∈ (univ : Finset (Fin n)).image N,
          #(univ.filter fun i : Fin n ↦ N i = S) = d + 1 := by
        intro S hS; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp
          (by simp [N, card_neighborFinset_eq_degree, hdeg_inl] : 0 < #(N i₀))
        have heq_f : univ.filter (fun i : Fin n ↦ N i = N i₀) =
            univ.filter (fun i : Fin n ↦ (.inl i : Fin n ⊕ Fin n) ∈ G.neighborFinset y₀) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
          refine ⟨fun h ↦ ?_, fun h ↦ hN_eq (by rw [mem_neighborFinset]; exact h.symm) hy₀⟩
          have hyi : y₀ ∈ N i := h ▸ hy₀; rw [mem_neighborFinset] at hyi; exact hyi.symm
        rcases hy0 : y₀ with _ | j₀
        · have := h_le ((mem_neighborFinset _ _ _).mp hy₀); simp [hy0] at this
        · rw [heq_f, hy0, ← hdeg_inr j₀, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun i _ ↦ (.inl i : Fin n ⊕ Fin n))
            (fun _ hi ↦ (mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Sum.inl.inj h) (fun x hx ↦ ?_)
          rw [mem_neighborFinset] at hx; have hcb := h_le hx
          rcases x with i | _
          · exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_neighborFinset _ _ _).mpr hx⟩, rfl⟩
          · simp at hcb
      have hpart := Finset.card_eq_sum_card_fiberwise (f := N) (s := (univ : Finset (Fin n)))
        (t := univ.image N) (fun i _ ↦ Finset.mem_image_of_mem N (mem_univ i))
      rw [card_univ, Fintype.card_fin, Finset.sum_congr rfl hfiber, Finset.sum_const,
        smul_eq_mul] at hpart
      exact ⟨#(univ.image N), by linarith⟩
  · obtain ⟨q, rfl⟩ := hdvd
    apply le_antisymm (bipartiteExtremalNumberSymm_spiderLongStarLeaf_le hd ((d + 1) * q))
    have hge := bipartiteExtremalNumberSymm_spiderLongStarLeaf_ge hd ((d + 1) * q)
    rw [Nat.mul_div_cancel_left q (by omega), Nat.mul_mod_right] at hge
    calc (d + 1) * ((d + 1) * q) = q * (d + 1) ^ 2 + 0 ^ 2 := by ring
      _ ≤ bipartiteExtremalNumberSymm ((d + 1) * q) (spiderLongStarLeaf d) := hge

/-- **Theorem 8 (3)**: For `2 ≤ d` and `d + 2 ≤ n`,
`ex_{b,c}(n, S_{3, d*1}) = d * n`. -/
theorem bipartiteConnectedExtremalNumberSymm_spiderLongStarLeaf {d n : ℕ}
    (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    bipartiteConnectedExtremalNumberSymm n (spiderLongStarLeaf d) = d * n := by
  classical
  apply le_antisymm
  · rw [bipartiteConnectedExtremalNumberSymm_def, ← Fintype.card_fin n,
      bipartiteConnectedExtremalNumber_le_iff]
    intro G _ h_le h_conn h_free
    simp only [Fintype.card_fin]; by_contra hgt
    have hedge : d * n + 1 ≤ #G.edgeFinset := by omega
    have hex_i : ∃ i₀ : Fin n, d + 1 ≤ G.degree (.inl i₀) := by
      by_contra hall; push Not at hall
      have hsum : ∑ i : Fin n, G.degree (.inl i) ≤ d * n :=
        (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hall i)).trans_eq
          (by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
      rw [sum_degree_inl_eq_card_edgeFinset h_le] at hsum; omega
    have hex_j : ∃ j₀ : Fin n, d + 1 ≤ G.degree (.inr j₀) := by
      by_contra hall; push Not at hall
      have hsum : ∑ j : Fin n, G.degree (.inr j) ≤ d * n :=
        (Finset.sum_le_sum fun j _ ↦ Nat.lt_succ_iff.mp (hall j)).trans_eq
          (by rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
      rw [sum_degree_inr_eq_card_edgeFinset h_le] at hsum; omega
    obtain ⟨i₀, hi₀⟩ := hex_i; obtain ⟨j₀, hj₀⟩ := hex_j
    have hall_adj : ∀ {G' : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G'.Adj],
        G' ≤ completeBipartiteGraph (Fin n) (Fin n) → G'.Connected →
        (spiderLongStarLeaf d).Free G' → ∀ {i : Fin n}, d + 1 ≤ G'.degree (.inl i) →
        ∀ j : Fin n, G'.Adj (.inl i) (.inr j) := by
      intro G' _ hG'_le hG'_conn hG'_free i hi j₁; by_contra hnot
      let U := G'.neighborFinset (.inl i)
      obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image U (fun u ↦ G'.dist (.inr j₁) u)
        (Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega))
      have hd_pos : 0 < G'.dist (.inr j₁) u₀ := by
        rw [Nat.pos_iff_ne_zero, ne_eq, dist_eq_zero_iff_eq_or_not_reachable]
        push Not
        refine ⟨fun h ↦ hnot (h ▸ (mem_neighborFinset _ _ _).mp hu₀), hG'_conn.preconnected _ _⟩
      have hd_ge2 : 2 ≤ G'.dist (.inr j₁) u₀ := by
        by_contra hlt2
        obtain ⟨p, hp⟩ := (hG'_conn.preconnected (.inr j₁) u₀).exists_walk_length_eq_dist
        have hd1 : G'.dist (.inr j₁) u₀ = 1 := by omega
        rw [hd1] at hp
        rcases p with _ | ⟨hadj1, p'⟩; · simp at hp
        · cases p' with
          | nil =>
            have hcb := hG'_le hadj1; have hcbu := hG'_le ((mem_neighborFinset _ _ _).mp hu₀)
            rcases u₀ with _ | _
            · simp at hcbu
            · simp at hcb
          | cons _ _ => simp at hp
      obtain ⟨p, hp⟩ := (hG'_conn.preconnected u₀ (.inr j₁)).exists_walk_length_eq_dist
      rw [SimpleGraph.dist_comm] at hp
      rcases p with _ | ⟨hadj1, p₁⟩; · simp only [Walk.length_nil] at hp; omega
      rcases p₁ with _ | ⟨hadj2, p₂⟩; · simp only [Walk.length_cons, Walk.length_nil] at hp; omega
      rename_i x₁ x₂
      have hx2_not_U : x₂ ∉ U := fun hx2U ↦ by
        have := hmin x₂ hx2U
        have hd_x2 : G'.dist (.inr j₁) x₂ ≤ p₂.length := by
          rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le p₂
        simp only [Walk.length_cons] at hp; omega
      have hnot_u' : ¬ G'.Adj (.inl i) x₂ := fun h ↦ hx2_not_U ((mem_neighborFinset _ _ _).mpr h)
      have hU_card : d + 1 ≤ #U := by dsimp only [U]; rw [card_neighborFinset_eq_degree]; exact hi
      have hrem : d + #{u₀} ≤ #U := by rw [Finset.card_singleton]; omega
      obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hrem
      exact hG'_free (spiderLongStarLeaf_isContained hG'_le ((mem_neighborFinset _ _ _).mp hu₀)
        hadj1 hadj2 (fun h ↦ hnot_u' (h ▸ hadj2))
        (fun h ↦ hnot_u' (h ▸ (mem_neighborFinset _ _ _).mp hu₀)) hys_inj
        (fun k ↦ (mem_neighborFinset _ _ _).mp (hys_mem k).1)
        (fun k hk ↦ (hys_mem k).2 (by simp [hk]))
        (fun k hk ↦ hx2_not_U (hk ▸ (hys_mem k).1)))
    have hall_adj_i₀ : ∀ j : Fin n, G.Adj (.inl i₀) (.inr j) := hall_adj h_le h_conn h_free hi₀
    have hall_adj_j₀ : ∀ i : Fin n, G.Adj (.inl i) (.inr j₀) := fun i ↦ by
      have h1 : (swapSides G).Adj (.inl j₀) (.inr i) :=
        hall_adj (swapSides_le h_le) ((swapSides_connected_iff G).mpr h_conn)
          ((swapSides_free_iff G _).mpr h_free) (by rwa [degree_swapSides_inl]) i
      exact ((swapSides_adj_inl_inr G j₀ i).mp h1).symm
    have hex_extra :
        ∃ (i₁ : Fin n) (j₁ : Fin n), i₁ ≠ i₀ ∧ j₁ ≠ j₀ ∧ G.Adj (.inl i₁) (.inr j₁) := by
      by_contra hall_no; push Not at hall_no
      rw [← sum_degree_inl_eq_card_edgeFinset h_le,
        ← Finset.add_sum_erase _ _ (mem_univ i₀)] at hedge
      have hi₀_le : G.degree (.inl i₀) ≤ n := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset (.inl i₀) ⊆ univ.map Function.Embedding.inr := by
          intro x hx; rw [mem_neighborFinset] at hx
          rcases x with _ | j; · have := h_le hx; simp at this
          · exact Finset.mem_map.mpr ⟨j, mem_univ _, rfl⟩
        exact (Finset.card_le_card hsub).trans_eq (by simp)
      have hrest_le : ∑ i ∈ univ.erase i₀, G.degree (.inl i) ≤ n - 1 := by
        have h1 : ∑ i ∈ univ.erase i₀, G.degree (.inl i) ≤ ∑ _i ∈ univ.erase i₀, 1 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simp only [Finset.mem_erase] at hi; rw [← card_neighborFinset_eq_degree]
          have hsub : G.neighborFinset (.inl i) ⊆ {.inr j₀} := by
            intro x hx; rw [mem_neighborFinset] at hx
            rcases x with _ | j; · have := h_le hx; simp at this
            · simp only [Finset.mem_singleton, Sum.inr.injEq]
              by_contra hne; exact hall_no i j hi.1 hne hx
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin] at h1
        exact h1
      have : 1 ≤ n := by omega
      have h2n : 2 * n ≤ d * n := Nat.mul_le_mul_right n hd
      omega
    obtain ⟨i₁, j₁, hi10, hj10, hadj11⟩ := hex_extra
    let S_bad : Finset (Fin n ⊕ Fin n) := {.inr j₀, .inr j₁}
    have hdeg_i0 : n ≤ #(G.neighborFinset (.inl i₀)) := by
      have hsub : (univ : Finset (Fin n)).map Function.Embedding.inr ⊆
          G.neighborFinset (.inl i₀) := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        exact (mem_neighborFinset _ _ _).mpr (hall_adj_i₀ j)
      exact (by simp : n = #((univ : Finset (Fin n)).map Function.Embedding.inr)).trans_le
        (Finset.card_le_card hsub)
    have hle2 : #S_bad ≤ 2 := Finset.card_le_two
    have hrem : d + #S_bad ≤ #(G.neighborFinset (.inl i₀)) := by omega
    obtain ⟨ys, hys_inj, hys_mem⟩ := exists_inj_mem_sdiff hrem
    exact h_free (spiderLongStarLeaf_isContained h_le (hall_adj_i₀ j₀)
      (hall_adj_j₀ i₁).symm hadj11 (fun h ↦ hi10 (Sum.inl.inj h.symm))
      (fun h ↦ hj10 (Sum.inr.inj h.symm)) hys_inj
      (fun k ↦ (mem_neighborFinset _ _ _).mp (hys_mem k).1)
      (fun k hk ↦ (hys_mem k).2 (by simp [S_bad, hk]))
      (fun k hk ↦ (hys_mem k).2 (by simp [S_bad, hk])))
  · have hdeg_none : (spiderLongStarLeaf d).degree none = d + 1 :=
      spiderGraph_degree_none fun i ↦ by rcases i with ⟨_ | r, hr⟩ <;> simp
    have hge := bipartiteConnectedExtremalNumberSymm_ge_of_maxDegree
      (F := spiderLongStarLeaf d) (w₀ := none) (by omega) (n := n) (by omega)
    rw [hdeg_none, Nat.add_sub_cancel] at hge
    exact hge

end Theorem8

end Papers.arxiv_2502_09052
