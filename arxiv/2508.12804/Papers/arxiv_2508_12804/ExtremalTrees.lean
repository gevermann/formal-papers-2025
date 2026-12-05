module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Vesna Iršič Chenoweth, Sandi
   Klavžar, Gang Zhang, "Revisiting d-distance (independent) domination in trees and in
   bipartite graphs", arXiv:2508.12804, https://arxiv.org/abs/2508.12804, DOI:
   https://doi.org/10.1016/j.disc.2025.114972. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12804.Case22Reduction

/-!
# Extremal Trees for $d$-Distance Independent Domination (`thm:extremal-trees-gamma_d^1`)

Formalization of Theorem `thm:extremal-trees-gamma_d^1` (`extremal_trees_indepDistDom`) and Claim
`claim:P_d-support-vertex` (`isPathCoronaTree_of_isPathSupportVertex_succ`) from Section 3 of
Csilla Bujtás, Vesna Iršič Chenoweth, Sandi Klavžar, and Gang Zhang,
*"Revisiting $d$-distance (independent) domination in trees and in bipartite graphs"*
(`arXiv:2508.12804`).

## Main declarations

- `extremal_trees_indepDistDom`: Theorem `thm:extremal-trees-gamma_d^1` — for $d \ge 2$ and a
  finite tree $T$ of order $n$, $(d + 1)\gamma_d^1(T) = n$ iff $n = d + 1$ or
  $T \in \mathcal{T}_d$.
- `isPathCoronaTree_of_isPathSupportVertex_succ`: Claim `claim:P_d-support-vertex` — a finite
  tree $T$ of order $n \ge 2(d + 1)$ ($d \ge 2$) with $(d + 1)\gamma_d^1(T) = n$ and a
  $P_{d+1}$-support vertex belongs to $\mathcal{T}_d$.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_12804

open SimpleGraph

/-! ### 1. Subdivided Double Star Upper Bound ($s = 2d + 1$) -/

section DoubleStarBound

private lemma subdividedDoubleStar_indepDistDomNum_lt {t₁ t₂ d : ℕ}
    (hd : 2 ≤ d) (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂) :
    (d + 1) * (subdividedDoubleStar t₁ t₂ d).indepDistDomNum d <
      d * (t₁ + t₂) + 2 := by
  classical
  have hlt_aux : ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
      ∃ S : Finset (Option (Σ _ : Fin a, Fin d) ⊕ Option (Σ _ : Fin b, Fin d)),
        S.card ≤ a + 1 ∧
        (subdividedDoubleStar a b d).IsIndepDistDominatingSet d (S : Set _) := by
    intro a b ha hab
    let S : Finset (Option (Σ _ : Fin a, Fin d) ⊕ Option (Σ _ : Fin b, Fin d)) :=
      insert (.inr none) (Finset.univ.image fun i : Fin a ↦ .inl (some ⟨i, ⟨0, by omega⟩⟩))
    have hcard : S.card ≤ a + 1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1)
    have hind : (subdividedDoubleStar a b d).IsIndepSet (S : Set _) := by
      rintro x hx y hy hne hadj
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, Finset.mem_univ, true_and, S] at hx hy
      rcases hx with rfl | ⟨i₁, rfl⟩ <;> rcases hy with rfl | ⟨i₂, rfl⟩
      · exact hne rfl
      · exact (subdividedDoubleStar_adj_inr_inl.mp hadj).2 |> fun h ↦ by cases h
      · exact (subdividedDoubleStar_adj_inl_inr.mp hadj).1 |> fun h ↦ by cases h
      · simp only [subdividedDoubleStar_adj_inl_inl, subdividedStar_adj_some_some] at hadj
        rcases hadj with ⟨rfl, h0 | h0⟩ <;> omega
    have hdom : (subdividedDoubleStar a b d).IsDistDominatingSet d (S : Set _) := fun x ↦ by
      rcases x with (_ | ⟨i, j⟩) | (_ | ⟨i, j⟩)
      · exact ⟨.inr none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          (edist_eq_one_iff_adj.mpr (subdividedDoubleStar_adj_inl_inr.mpr ⟨rfl, rfl⟩)).le.trans
            (Nat.cast_le.mpr (by omega))⟩
      · refine ⟨.inl (some ⟨i, ⟨0, by omega⟩⟩), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
        let f : pathGraph d →g subdividedDoubleStar a b d :=
          ⟨fun k ↦ .inl (some ⟨i, k⟩), fun {k₁ k₂} h ↦
            subdividedDoubleStar_adj_inl_inl.mpr ((subdividedStar_adj_some_some _ _ _ _).mpr
              ⟨rfl, pathGraph_adj.mp h⟩)⟩
        have h1 : (subdividedDoubleStar a b d).edist (.inl (some ⟨i, j⟩))
            (.inl (some ⟨i, ⟨0, by omega⟩⟩)) ≤ (pathGraph d).edist j ⟨0, by omega⟩ :=
          f.edist_le j ⟨0, by omega⟩
        have hconn := (isTree_pathGraph.mpr (by omega : d ≠ 0)).connected
        have h2 : (pathGraph d).dist j ⟨0, by omega⟩ ≤ d := by
          rw [pathGraph_dist]; have := j.isLt; omega
        rw [← (hconn j ⟨0, by omega⟩).coe_dist_eq_edist] at h1
        exact h1.trans (Nat.cast_le.mpr h2)
      · exact ⟨.inr none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), by simp⟩
      · refine ⟨.inr none, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
        have hadj_walk : ∀ m (hm : m < d), ∃ w : (subdividedDoubleStar a b d).Walk
            (.inr (some ⟨i, ⟨m, hm⟩⟩)) (.inr none), w.length = m + 1 := by
          intro m hm
          induction m with
          | zero => exact ⟨Walk.cons (subdividedDoubleStar_adj_inr_inr.mpr
              ((subdividedStar_adj_some_none _ _ _).mpr rfl)) Walk.nil, rfl⟩
          | succ m' ih =>
              obtain ⟨w', hw'⟩ := ih (by omega)
              have hadj : (subdividedDoubleStar a b d).Adj (.inr (some ⟨i, ⟨m' + 1, hm⟩⟩))
                  (.inr (some ⟨i, ⟨m', by omega⟩⟩)) :=
                subdividedDoubleStar_adj_inr_inr.mpr ((subdividedStar_adj_some_some _ _ _ _).mpr
                  ⟨rfl, .inr rfl⟩)
              exact ⟨Walk.cons hadj w', by simp [hw']⟩
        obtain ⟨w, hw⟩ := hadj_walk j.val j.isLt
        have hle := (subdividedDoubleStar a b d).edist_le w
        rw [hw] at hle
        exact hle.trans (Nat.cast_le.mpr j.isLt)
    exact ⟨S, hcard, hind, hdom⟩
  by_cases h12 : t₁ ≤ t₂
  · obtain ⟨S, hScard, hS⟩ := hlt_aux t₁ t₂ ht₁ h12
    have hle := (indepDistDomNum_le_of_isIndepDistDominatingSet hS).trans hScard
    nlinarith
  · have h21 : t₂ ≤ t₁ := by omega
    obtain ⟨S, hScard, hS⟩ := hlt_aux t₂ t₁ ht₂ h21
    let iso : subdividedDoubleStar t₁ t₂ d ≃g subdividedDoubleStar t₂ t₁ d :=
      { toEquiv := Equiv.sumComm _ _
        map_rel_iff' := fun {x y} ↦ by
          rcases x with a | a <;> rcases y with b | b <;>
            simp [subdividedDoubleStar_adj_inl_inr, subdividedDoubleStar_adj_inr_inl, and_comm] }
    rw [iso.indepDistDomNum_eq d]
    have hle := (indepDistDomNum_le_of_isIndepDistDominatingSet hS).trans hScard
    nlinarith

end DoubleStarBound

/-! ### 2. Main Theorem (`thm:extremal-trees-gamma_d^1`) and Claim B -/

section MainTheorem

private lemma indepDistDomNum_lt_of_no_support_and_structural {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (h2n : 2 * (d + 1) ≤ Fintype.card V)
    (hno_pd1 : ∀ w, ¬ IsPathSupportVertex T (d + 1) w)
    (hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d → ¬ IsDoublePathSupportVertex T a b z) :
    (d + 1) * T.indepDistDomNum d < Fintype.card V := by
  classical
  by_cases hdiam : T.diam ≤ 2 * d
  · have h1 := indepDistDomNum_eq_one_of_diam_le_two_mul hT (by omega) hdiam
    rw [h1, mul_one]
    omega
  · have hs_ge : 2 * d + 1 ≤ T.diam := by omega
    have : Nonempty V := hT.connected.nonempty
    obtain ⟨x, y, hxy⟩ := T.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
    have hps : p.length = T.diam := hp.trans hxy
    have hstr := structural_tree_lemma hT hd rfl hs_ge p hp hps hno_pd1 hno_dbl
    by_cases hs2d1 : T.diam = 2 * d + 1
    · obtain ⟨t₁, t₂, ht₁, ht₂, ⟨e⟩⟩ := hstr.2.2.2.2 hs2d1
      have hcard := Fintype.card_congr e.toEquiv
      rw [card_subdividedDoubleStar] at hcard
      rw [e.indepDistDomNum_eq d, hcard]
      exact subdividedDoubleStar_indepDistDomNum_lt hd ht₁ ht₂
    · have hs_ge2 : 2 * d + 2 ≤ T.diam := by omega
      let vd2 := p.getVert (d + 1)
      let vd3 := p.getVert (d + 2)
      by_cases hcase1 : ∀ v, T.Adj vd2 v → v ≠ vd3 → 3 ≤ T.degree v
      · obtain ⟨hT', hS'_ge, hS'_upper, hdom_le, _, hdeg_ge2⟩ :=
          case1_diam_reduction hT hd p hp hps hs_ge2 hno_pd1 hno_dbl hcase1
        let S' := T.bridgeReachSet (p.getVert (d + 2)) (p.getVert (d + 1))
        have : Fintype S' := Fintype.ofFinite S'
        have hcard_eq : Nat.card S' = Fintype.card S' := Nat.card_eq_fintype_card
        rw [hcard_eq] at hS'_ge hS'_upper
        have hbip := indepDistDomNum_le_of_connected_isBipartite (by omega : 1 ≤ d)
          hT'.connected hT'.isBipartite (by omega : d + 1 ≤ Fintype.card S')
        have h1_le : 1 ≤ T.degree (p.getVert (d + 1)) - 1 := by omega
        nlinarith
      · push Not at hcase1
        obtain ⟨v_ch, hv_adj, hv_ne, hv_deg⟩ := hcase1
        have hv_deg_le : T.degree v_ch ≤ 2 := by omega
        by_cases hleaf : ∃ z_leaf, T.Adj vd2 z_leaf ∧ T.degree z_leaf = 1
        · obtain ⟨z_leaf, hz_adj, hz_deg⟩ := hleaf
          obtain ⟨hT', hcard_sum, hS'_ge, hdom_le, _⟩ :=
            case21_diam_reduction hT hd p hp hps hs_ge2 hno_pd1 hno_dbl hz_adj hz_deg
          let S' := T.bridgeReachSet (p.getVert (d + 1)) z_leaf
          have : Fintype S' := Fintype.ofFinite S'
          have hcard_eq : Nat.card S' = Fintype.card S' := Nat.card_eq_fintype_card
          rw [hcard_eq] at hcard_sum hS'_ge
          have hbip := indepDistDomNum_le_of_connected_isBipartite (by omega : 1 ≤ d)
            hT'.connected hT'.isBipartite (by omega : d + 1 ≤ Fintype.card S')
          nlinarith
        · push Not at hleaf
          obtain ⟨S', i, hi2, hid, hT', hS'_ge, hcard_sum, hdom_le, _⟩ :=
            case22_diam_reduction hT hd p hp hps hs_ge2 hno_pd1 hno_dbl hv_adj hv_ne hv_deg_le
              hleaf
          have : Fintype S' := Fintype.ofFinite S'
          have hcard_eq : Nat.card S' = Fintype.card S' := Nat.card_eq_fintype_card
          rw [hcard_eq] at hS'_ge hcard_sum
          have hbip := indepDistDomNum_le_of_connected_isBipartite (by omega : 1 ≤ d)
            hT'.connected hT'.isBipartite (by omega : d + 1 ≤ Fintype.card S')
          nlinarith

private lemma extremal_trees_indepDistDom_of_card.{u} :
    ∀ (n d : ℕ), 2 ≤ d → ∀ {V : Type u} [Fintype V] {T : SimpleGraph V},
      T.IsTree → Fintype.card V = n →
      ((d + 1) * T.indepDistDomNum d = n ↔ n = d + 1 ∨ IsPathCoronaTree T d) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih d hd V _ T hT hcard
  constructor
  · intro hext
    have : Nonempty V := hT.connected.nonempty
    have h1_le : 1 ≤ T.indepDistDomNum d :=
      (T.one_le_distDomNum_of_nonempty d).trans (T.distDomNum_le_indepDistDomNum_of_pos (by omega))
    rcases Nat.eq_or_lt_of_le h1_le with h1 | h2
    · left; rw [← hext, ← h1, mul_one]
    · right
      have h2n : 2 * (d + 1) ≤ Fintype.card V := by nlinarith
      by_cases hpd1 : ∃ v : V, IsPathSupportVertex T (d + 1) v
      · obtain ⟨v, hv⟩ := hpd1
        exact isPathCoronaTree_of_isPathSupportVertex_succ_of_ih hT hd h2n (hext.trans hcard.symm)
          (fun hT' hlt hext' ↦ (ih _ (hcard ▸ hlt) d hd hT' rfl).mp hext') hv
      · push Not at hpd1
        have hno_dbl : ∀ z a b, 1 ≤ a → a ≤ d - 1 → 1 ≤ b → b ≤ d →
            ¬ IsDoublePathSupportVertex T a b z := fun z a b ha1 had hb1 hbd ↦
          not_isDoublePathSupportVertex_of_extremal hT hd h2n (hext.trans hcard.symm)
            ha1 had hb1 hbd
        have hlt := indepDistDomNum_lt_of_no_support_and_structural hT hd h2n hpd1 hno_dbl
        omega
  · rintro (rfl | hT_td)
    · classical
      have : Nonempty V := hT.connected.nonempty
      have hne_top : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
      have hdiam_le : T.diam ≤ d := by
        obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
        obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
        set qp := q.bypass
        have hqp : qp.IsPath := q.bypass_isPath
        have hlen : qp.length = T.diam := by
          have h1 : qp.length ≤ q.length := q.length_bypass_le_length
          have h2 := T.dist_le qp
          exact le_antisymm (h1.trans (hq.trans huv).le) (huv ▸ h2)
        have hsup := qp.length_support
        have hcard_le := hqp.support_nodup.length_le_card
        omega
      rw [indepDistDomNum_eq_one_of_diam_le_two_mul hT (by omega) (by omega), mul_one]
    · have hval := extremal_bipartite_graphs_value_indepDistDomNum (hT_td.isBipartitePathCorona hd)
      omega

/-- **Theorem 3.5 (`thm:extremal-trees-gamma_d^1`)**: For $d \ge 2$ and a finite tree $T$ of order
$n$, $(d + 1)\gamma_d^1(T) = n$ if and only if $n = d + 1$ or $T \in \mathcal{T}_d$. -/
theorem extremal_trees_indepDistDom.{u} {V : Type u} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) :
    (d + 1) * T.indepDistDomNum d = Fintype.card V ↔
      Fintype.card V = d + 1 ∨ IsPathCoronaTree T d :=
  extremal_trees_indepDistDom_of_card (Fintype.card V) d hd hT rfl

/-- **Claim B (`claim:P_d-support-vertex`)**: For $d \ge 2$, any finite tree $T$ of order
$n \ge 2(d + 1)$ satisfying $(d + 1)\gamma_d^1(T) = n$ and having a $P_{d+1}$-support vertex
belongs to $\mathcal{T}_d$. -/
theorem isPathCoronaTree_of_isPathSupportVertex_succ.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hn : 2 * (d + 1) ≤ Fintype.card V)
    (hext : (d + 1) * T.indepDistDomNum d = Fintype.card V)
    {v : V} (hp : IsPathSupportVertex T (d + 1) v) :
    IsPathCoronaTree T d :=
  isPathCoronaTree_of_isPathSupportVertex_succ_of_ih hT hd hn hext
    (fun hT' _ hext' ↦ (extremal_trees_indepDistDom hT' hd).mp hext') hp

end MainTheorem

end Papers.arxiv_2508_12804
