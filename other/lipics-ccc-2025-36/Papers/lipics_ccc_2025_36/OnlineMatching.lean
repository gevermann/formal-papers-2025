/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_36.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Papers.lipics_ccc_2025_36.Lifting

/-!
# Lifting with Colourful Sunflowers — Online Matchings and `cPHP` Width Bounds

Formalizes Lemma 27 (online matchings from bipartite vertex expansion) and Theorem 28 (upper and
lower bounds on the subcube-DAG width of the colouring pigeonhole principle `cPHP(G)`) from
*Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc Vinyals (LIPIcs CCC 2025,
`doi:10.4230/LIPIcs.CCC.2025.36`), strictly under standard Lean axioms.

## Main results

* `Papers.lipics_ccc_2025_36.lemma_27_expander_online_matching`: Lemma 27 — every
  `(m, n, d, r, e)`-bipartite expander admits an `((e - 1) * r / 2)`-online matching.
* `Papers.lipics_ccc_2025_36.cphp_subcubeDAG_width_ge`: adversary lower bound on every
  `SubcubeDAG` solving `cPHPSearch G`.
* `Papers.lipics_ccc_2025_36.theorem_28_cphp_width_bounds`: Theorem 28 —
  `(e - 1) * r / 2 ≤ relWidth (cPHPSearch G) ≤ n + 1`.
-/

public section

namespace Papers.lipics_ccc_2025_36

/-! ### 1. Lemma 27: Online Matching from Vertex Expansion -/

private lemma card_leftDom_eq {m n d : ℕ} {G : BipartiteAdjGraph m n d}
    {M : Finset (Fin m × Fin n)} (hM : G.IsMatching M) :
    (M.image Prod.fst).card = M.card :=
  Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq ↦ hM.2.1 e₁ h1 e₂ h2 hEq

private lemma card_rightDom_eq {m n d : ℕ} {G : BipartiteAdjGraph m n d}
    {M : Finset (Fin m × Fin n)} (hM : G.IsMatching M) :
    (M.image Prod.snd).card = M.card :=
  Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq ↦ hM.2.2 e₁ h1 e₂ h2 hEq

private lemma neighborhood_union {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (S₁ S₂ : Finset (Fin m)) :
    G.neighborhood (S₁ ∪ S₂) = G.neighborhood S₁ ∪ G.neighborhood S₂ := by
  ext h
  simp only [BipartiteAdjGraph.mem_neighborhood, Finset.mem_union]
  constructor
  · rintro ⟨p, h1 | h2, i, rfl⟩
    · exact Or.inl ⟨p, h1, i, rfl⟩
    · exact Or.inr ⟨p, h2, i, rfl⟩
  · rintro (⟨p, h1, i, rfl⟩ | ⟨p, h2, i, rfl⟩)
    · exact ⟨p, Or.inl h1, i, rfl⟩
    · exact ⟨p, Or.inr h2, i, rfl⟩

private lemma neighborhood_inter_subset {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (S₁ S₂ : Finset (Fin m)) :
    G.neighborhood (S₁ ∩ S₂) ⊆ G.neighborhood S₁ ∩ G.neighborhood S₂ := by
  intro h hh
  rw [BipartiteAdjGraph.mem_neighborhood] at hh
  obtain ⟨p, hp, i, rfl⟩ := hh
  rw [Finset.mem_inter] at hp ⊢
  exact ⟨(BipartiteAdjGraph.mem_neighborhood G).mpr ⟨p, hp.1, i, rfl⟩,
    (BipartiteAdjGraph.mem_neighborhood G).mpr ⟨p, hp.2, i, rfl⟩⟩

private lemma neighborhood_sdiff_submod {m n d : ℕ} (G : BipartiteAdjGraph m n d)
    (B : Finset (Fin n)) (S₁ S₂ : Finset (Fin m)) :
    (G.neighborhood (S₁ ∪ S₂) \ B).card + (G.neighborhood (S₁ ∩ S₂) \ B).card ≤
      (G.neighborhood S₁ \ B).card + (G.neighborhood S₂ \ B).card := by
  have hunion : G.neighborhood (S₁ ∪ S₂) \ B =
      (G.neighborhood S₁ \ B) ∪ (G.neighborhood S₂ \ B) := by
    rw [neighborhood_union, Finset.union_sdiff_distrib]
  have hinter : G.neighborhood (S₁ ∩ S₂) \ B ⊆
      (G.neighborhood S₁ \ B) ∩ (G.neighborhood S₂ \ B) := by
    intro h hh
    rw [Finset.mem_sdiff] at hh
    have hi := neighborhood_inter_subset G S₁ S₂ hh.1
    rw [Finset.mem_inter] at hi ⊢
    exact ⟨Finset.mem_sdiff.mpr ⟨hi.1, hh.2⟩, Finset.mem_sdiff.mpr ⟨hi.2, hh.2⟩⟩
  have hEq := Finset.card_union_add_card_inter (G.neighborhood S₁ \ B) (G.neighborhood S₂ \ B)
  have hle := Finset.card_le_card hinter
  rw [hunion]
  omega

/-- The canonical residual-expansion matching family witnessing Lemma 27. -/
private def onlineMatchingFamily {m n d : ℕ} (G : BipartiteAdjGraph m n d) (r : ℕ) :
    Set (Finset (Fin m × Fin n)) :=
  {M | G.IsMatching M ∧
    ∀ S : Finset (Fin m), S.card ≤ r → Disjoint S (M.image Prod.fst) →
      S.card ≤ (G.neighborhood S \ M.image Prod.snd).card}

private lemma isOnlineMatching_onlineMatchingFamily {m n d r : ℕ} {e : ℝ}
    (G : BipartiteAdjGraph m n d) (he1 : 1 < e) (hr1 : 1 ≤ r) (hExp : G.IsExpander r e) :
    G.IsOnlineMatching ((e - 1) * (r : ℝ) / 2) (onlineMatchingFamily G r) := by
  classical
  refine ⟨fun _ h ↦ h.1, ?_, ?_, ?_⟩
  · -- `∅ ∈ onlineMatchingFamily G r`.
    refine ⟨⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, fun S hSr _ ↦ ?_⟩
    simp only [Finset.image_empty, Finset.sdiff_empty]
    have h1 := hExp S hSr
    have h2 : (S.card : ℝ) ≤ e * (S.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    exact_mod_cast h2.trans h1
  · -- Downward closure.
    rintro M ⟨hM, hres⟩ M' hsub
    have hM' : G.IsMatching M' :=
      ⟨fun e he ↦ hM.1 e (hsub he),
       fun e₁ h1 e₂ h2 ↦ hM.2.1 e₁ (hsub h1) e₂ (hsub h2),
       fun e₁ h1 e₂ h2 ↦ hM.2.2 e₁ (hsub h1) e₂ (hsub h2)⟩
    refine ⟨hM', fun S hSr hdisj ↦ ?_⟩
    let S₀ := S \ M.image Prod.fst
    let S₁ := S ∩ M.image Prod.fst
    have hS0_card : S₀.card ≤ (G.neighborhood S \ M.image Prod.snd).card := by
      have h1 := hres S₀ ((Finset.card_le_card Finset.sdiff_subset).trans hSr)
        Finset.sdiff_disjoint
      refine h1.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff ?_ Finset.Subset.rfl))
      intro h hh
      rw [BipartiteAdjGraph.mem_neighborhood] at hh ⊢
      obtain ⟨p, hp, i, rfl⟩ := hh
      exact ⟨p, (Finset.mem_sdiff.mp hp).1, i, rfl⟩
    let D := M.filter fun e' ↦ e'.1 ∈ S₁
    have hD_card : D.card = S₁.card := by
      refine Finset.card_bij (fun e' _ ↦ e'.1) ?_ ?_ ?_
      · intro e' he'; exact (Finset.mem_filter.mp he').2
      · intro e₁ h1 e₂ h2 hEq
        exact hM.2.1 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hEq
      · intro p hp
        obtain ⟨e', he'M, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hp).2
        exact ⟨e', Finset.mem_filter.mpr ⟨he'M, hp⟩, rfl⟩
    have hD_snd_card : (D.image Prod.snd).card = D.card :=
      Finset.card_image_of_injOn fun e₁ h1 e₂ h2 hEq ↦
        hM.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hEq
    have hD_sub : D.image Prod.snd ⊆ G.neighborhood S \ M'.image Prod.snd := by
      intro h hh
      obtain ⟨e', he'D, rfl⟩ := Finset.mem_image.mp hh
      have he'M : e' ∈ M := (Finset.mem_filter.mp he'D).1
      have hpS : e'.1 ∈ S := (Finset.mem_inter.mp (Finset.mem_filter.mp he'D).2).1
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · obtain ⟨i, hi⟩ := hM.1 e' he'M
        exact (BipartiteAdjGraph.mem_neighborhood G).mpr ⟨e'.1, hpS, i, hi⟩
      · intro hmem
        obtain ⟨e'', he''M', hEq⟩ := Finset.mem_image.mp hmem
        have heq_e : e'' = e' := hM.2.2 e'' (hsub he''M') e' he'M hEq
        subst heq_e
        exact Finset.disjoint_left.mp hdisj hpS (Finset.mem_image_of_mem Prod.fst he''M')
    have hD_disj : Disjoint (G.neighborhood S \ M.image Prod.snd) (D.image Prod.snd) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      obtain ⟨e', he'D, rfl⟩ := Finset.mem_image.mp h2
      exact (Finset.mem_sdiff.mp h1).2
        (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mp he'D).1)
    have hN_sub : G.neighborhood S \ M.image Prod.snd ⊆ G.neighborhood S \ M'.image Prod.snd :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.image_subset_image hsub)
    have hunion_sub : (G.neighborhood S \ M.image Prod.snd) ∪ (D.image Prod.snd) ⊆
        G.neighborhood S \ M'.image Prod.snd := Finset.union_subset hN_sub hD_sub
    have hScard_split : S.card = S₀.card + S₁.card := by
      rw [← Finset.card_sdiff_add_card_inter S (M.image Prod.fst)]
    calc S.card = S₀.card + S₁.card := hScard_split
      _ ≤ (G.neighborhood S \ M.image Prod.snd).card + (D.image Prod.snd).card := by
          rw [hD_snd_card, hD_card]; omega
      _ = ((G.neighborhood S \ M.image Prod.snd) ∪ (D.image Prod.snd)).card :=
          (Finset.card_union_of_disjoint hD_disj).symm
      _ ≤ (G.neighborhood S \ M'.image Prod.snd).card := Finset.card_le_card hunion_sub
  · -- Online extension when `|M| < (e - 1) * r / 2`.
    rintro M ⟨hM, hres⟩ hM_small u hu_free
    have hu_not_left : u ∉ M.image Prod.fst := by
      intro hmem
      obtain ⟨⟨p, h⟩, hphM, hpEq⟩ := Finset.mem_image.mp hmem
      dsimp only at hpEq
      subst hpEq
      exact hu_free h hphM
    have htight_small : ∀ S : Finset (Fin m), S.card ≤ r →
        (G.neighborhood S \ M.image Prod.snd).card ≤ S.card →
        2 * S.card < r := by
      intro S hSr htight
      have hExpS := hExp S hSr
      have hN_le : (G.neighborhood S).card ≤
          (G.neighborhood S \ M.image Prod.snd).card + (M.image Prod.snd).card := by
        have h1 : G.neighborhood S ⊆ (G.neighborhood S \ M.image Prod.snd) ∪ M.image Prod.snd :=
          fun h hh ↦ by
            by_cases hm : h ∈ M.image Prod.snd
            · exact Finset.mem_union_right _ hm
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh, hm⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have hreal : e * (S.card : ℝ) ≤ (S.card : ℝ) + (M.card : ℝ) := by
        have hcast : ((G.neighborhood S).card : ℝ) ≤ (S.card : ℝ) + (M.card : ℝ) := by
          rw [card_rightDom_eq hM] at hN_le
          have : (G.neighborhood S).card ≤ S.card + M.card := by omega
          exact_mod_cast this
        exact hExpS.trans hcast
      have hmul : (e - 1) * (2 * (S.card : ℝ)) < (e - 1) * (r : ℝ) := by linarith
      have hlt_r : 2 * (S.card : ℝ) < (r : ℝ) := lt_of_mul_lt_mul_left hmul (by linarith)
      exact_mod_cast hlt_r
    by_contra hnone
    push Not at hnone
    let Tight : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun S ↦ S.card ≤ r ∧
        Disjoint S (insert u (M.image Prod.fst)) ∧
        (G.neighborhood S \ M.image Prod.snd).card = S.card
    have h0_tight : ∅ ∈ Tight := by
      simp [Tight]
    obtain ⟨S_star, hS_star_mem, hS_star_max⟩ :=
      Finset.exists_max_image Tight Finset.card ⟨∅, h0_tight⟩
    have hS_star := (Finset.mem_filter.mp hS_star_mem).2
    have hS_star_small : 2 * S_star.card < r :=
      htight_small S_star hS_star.1 hS_star.2.2.le
    have hNu_sub : G.neighborhood {u} \ M.image Prod.snd ⊆
        G.neighborhood S_star \ M.image Prod.snd := by
      intro v hv
      have hv_nbr : v ∈ G.neighborhood {u} := (Finset.mem_sdiff.mp hv).1
      have hv_free : v ∉ M.image Prod.snd := (Finset.mem_sdiff.mp hv).2
      have hM'_match : G.IsMatching (insert (u, v) M) := by
        refine ⟨?_, ?_, ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'M
          · obtain ⟨p, hp, i, hi⟩ := (BipartiteAdjGraph.mem_neighborhood G).mp hv_nbr
            rw [Finset.mem_singleton.mp hp] at hi
            exact ⟨i, hi⟩
          · exact hM.1 e' he'M
        · intro e₁ h1 e₂ h2 hEq
          rcases Finset.mem_insert.mp h1 with rfl | h1M <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2M
          · rfl
          · dsimp only at hEq
            exact absurd (by rw [hEq]; exact Finset.mem_image_of_mem Prod.fst h2M) hu_not_left
          · dsimp only at hEq
            exact absurd (by rw [← hEq]; exact Finset.mem_image_of_mem Prod.fst h1M) hu_not_left
          · exact hM.2.1 e₁ h1M e₂ h2M hEq
        · intro e₁ h1 e₂ h2 hEq
          rcases Finset.mem_insert.mp h1 with rfl | h1M <;>
          rcases Finset.mem_insert.mp h2 with rfl | h2M
          · rfl
          · dsimp only at hEq
            exact absurd (by rw [hEq]; exact Finset.mem_image_of_mem Prod.snd h2M) hv_free
          · dsimp only at hEq
            exact absurd (by rw [← hEq]; exact Finset.mem_image_of_mem Prod.snd h1M) hv_free
          · exact hM.2.2 e₁ h1M e₂ h2M hEq
      have hnot_mem := hnone v
      simp only [onlineMatchingFamily, Set.mem_ofPred_eq, hM'_match, true_and, not_forall,
        not_le] at hnot_mem
      obtain ⟨Sv, hSv_r, hSv_disj, hSv_lt⟩ := hnot_mem
      rw [Finset.image_insert] at hSv_disj hSv_lt
      dsimp only at hSv_disj hSv_lt
      have hSv_disj_M : Disjoint Sv (M.image Prod.fst) :=
        hSv_disj.mono_right (Finset.subset_insert _ _)
      have hSv_ge : Sv.card ≤ (G.neighborhood Sv \ M.image Prod.snd).card :=
        hres Sv hSv_r hSv_disj_M
      have hdrop : (G.neighborhood Sv \ M.image Prod.snd).card ≤
          (G.neighborhood Sv \ insert v (M.image Prod.snd)).card + 1 := by
        have h1 : G.neighborhood Sv \ M.image Prod.snd ⊆
            insert v (G.neighborhood Sv \ insert v (M.image Prod.snd)) := by
          intro x hx
          by_cases hxv : x = v
          · exact Finset.mem_insert.mpr (Or.inl hxv)
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hx).1, fun hm ↦
                (Finset.mem_insert.mp hm).elim hxv (Finset.mem_sdiff.mp hx).2⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
      have hSv_tight : (G.neighborhood Sv \ M.image Prod.snd).card = Sv.card := by omega
      have hv_in_Sv : v ∈ G.neighborhood Sv := by
        by_contra hnv
        have heq : G.neighborhood Sv \ insert v (M.image Prod.snd) =
            G.neighborhood Sv \ M.image Prod.snd := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ hnv (h ▸ h1), h2⟩⟩
        rw [heq] at hSv_lt; omega
      have hSv_small : 2 * Sv.card < r := htight_small Sv hSv_r hSv_tight.le
      have hunion_r : (S_star ∪ Sv).card ≤ r := by
        have := Finset.card_union_le S_star Sv; omega
      have hunion_disj : Disjoint (S_star ∪ Sv) (insert u (M.image Prod.fst)) :=
        Finset.disjoint_union_left.mpr ⟨hS_star.2.1, hSv_disj⟩
      have hunion_ge : (S_star ∪ Sv).card ≤
          (G.neighborhood (S_star ∪ Sv) \ M.image Prod.snd).card :=
        hres (S_star ∪ Sv) hunion_r (hunion_disj.mono_right (Finset.subset_insert _ _))
      have hinter_ge : (S_star ∩ Sv).card ≤
          (G.neighborhood (S_star ∩ Sv) \ M.image Prod.snd).card :=
        hres (S_star ∩ Sv) ((Finset.card_le_card Finset.inter_subset_left).trans hS_star.1)
          ((hS_star.2.1.mono_left Finset.inter_subset_left).mono_right (Finset.subset_insert _ _))
      have hsubm := neighborhood_sdiff_submod G (M.image Prod.snd) S_star Sv
      have hcard_ui := Finset.card_union_add_card_inter S_star Sv
      have hunion_tight : (G.neighborhood (S_star ∪ Sv) \ M.image Prod.snd).card =
          (S_star ∪ Sv).card := by omega
      have hunion_mem : S_star ∪ Sv ∈ Tight :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunion_r, hunion_disj, hunion_tight⟩
      have hmax_le : (S_star ∪ Sv).card ≤ S_star.card := hS_star_max (S_star ∪ Sv) hunion_mem
      have hSv_sub : Sv ⊆ S_star := by
        have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_left hmax_le
        rw [heq]; exact Finset.subset_union_right
      refine Finset.mem_sdiff.mpr ⟨?_, hv_free⟩
      obtain ⟨p, hp, i, hi⟩ := (BipartiteAdjGraph.mem_neighborhood G).mp hv_in_Sv
      exact (BipartiteAdjGraph.mem_neighborhood G).mpr ⟨p, hSv_sub hp, i, hi⟩
    have hu_not_S : u ∉ S_star :=
      fun h ↦ Finset.disjoint_left.mp hS_star.2.1 h (Finset.mem_insert_self _ _)
    have hins_card : (insert u S_star).card = S_star.card + 1 :=
      Finset.card_insert_of_notMem hu_not_S
    have hins_r : (insert u S_star).card ≤ r := by omega
    have hins_disj : Disjoint (insert u S_star) (M.image Prod.fst) :=
      Finset.disjoint_insert_left.mpr
        ⟨hu_not_left, hS_star.2.1.mono_right (Finset.subset_insert _ _)⟩
    have hins_N_eq : G.neighborhood (insert u S_star) \ M.image Prod.snd =
        G.neighborhood S_star \ M.image Prod.snd := by
      have hu_union : insert u S_star = {u} ∪ S_star := Finset.insert_eq u S_star
      rw [hu_union, neighborhood_union, Finset.union_sdiff_distrib]
      exact Finset.union_eq_right.mpr hNu_sub
    have hcontra := hres (insert u S_star) hins_r hins_disj
    rw [hins_N_eq, hS_star.2.2, hins_card] at hcontra
    omega

/-- **Lemma 27** ([21]): Every `(m, n, d, r, e)`-bipartite expander admits an
`((e - 1) * r / 2)`-online matching. -/
theorem lemma_27_expander_online_matching {m n d r : ℕ} {e : ℝ}
    (G : BipartiteAdjGraph m n d) (hExp : G.IsExpander r e) :
    ∃ ℳ : Set (Finset (Fin m × Fin n)), G.IsOnlineMatching ((e - 1) * (r : ℝ) / 2) ℳ := by
  by_cases htriv : e ≤ 1 ∨ r = 0
  · refine ⟨{∅}, ?_, Set.mem_singleton _, ?_, ?_⟩
    · rintro M rfl; exact ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · rintro M rfl M' hsub
      exact Set.mem_singleton_iff.mpr (Finset.subset_empty.mp hsub)
    · rintro M rfl hlt
      exfalso
      simp only [Finset.card_empty, Nat.cast_zero] at hlt
      rcases htriv with he | rfl
      · have : (e - 1) * (r : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
        linarith
      · simp at hlt
  push Not at htriv
  exact ⟨onlineMatchingFamily G r,
    isOnlineMatching_onlineMatchingFamily G htriv.1 (Nat.one_le_iff_ne_zero.mpr htriv.2) hExp⟩

/-! ### 2. Subcube Covering Dichotomy and Theorem 28 (`cPHP` Width Bounds) -/

private lemma card_partialAssign_subcube {n : ℕ} {Λ : Type*} [Fintype Λ]
    (ρ : PartialAssign n Λ) [DecidablePred fun z : Fin n → Λ ↦ z ∈ ρ.subcube] :
    (Finset.univ.filter fun z : Fin n → Λ ↦ z ∈ ρ.subcube).card =
      Fintype.card Λ ^ (n - ρ.width) := by
  let Target := (i : {i : Fin n // i ∉ ρ.support}) → Λ
  let e : {z : Fin n → Λ // z ∈ ρ.subcube} ≃ Target :=
    { toFun := fun ⟨z, _⟩ ⟨i, _⟩ ↦ z i
      invFun := fun f ↦ ⟨fun i ↦ match h : ρ i with
        | some a => a
        | none => f ⟨i, PartialAssign.notMem_support_iff.mpr h⟩,
        fun i a ha ↦ by dsimp only; split <;> simp_all⟩
      left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        split
        · rename_i a h; exact (hz i a h).symm
        · rfl)
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
        dsimp only
        split
        · rename_i a ha
          exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩)
        · rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi,
    PartialAssign.width_eq_card_support]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

private lemma subcube_subset_imp_extends {n : ℕ} {Λ : Type*} [Fintype Λ]
    (hΛ2 : 2 ≤ Fintype.card Λ) {ρ σ : PartialAssign n Λ} (hsub : ρ.subcube ⊆ σ.subcube) :
    ∀ (i : Fin n) (a : Λ), σ i = some a → ρ i = some a := by
  classical
  intro i a ha
  obtain ⟨b, hba⟩ : ∃ b : Λ, b ≠ a := by
    have : (Finset.univ.erase a).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega)
    obtain ⟨b, hb⟩ := this
    exact ⟨b, (Finset.mem_erase.mp hb).1⟩
  let z : Fin n → Λ := fun j ↦
    if j = i then match ρ j with | some c => c | none => b
    else match ρ j with | some c => c | none => a
  have hzρ : z ∈ ρ.subcube := fun j c hc ↦ by
    dsimp only [z]
    rw [hc]
    split_ifs <;> rfl
  have hza : z i = a := hsub hzρ i a ha
  cases hρi : ρ i with
  | none =>
    simp only [z, ite_true, hρi] at hza
    exact absurd hza hba
  | some c =>
    simp only [z, ite_true, hρi] at hza
    exact congrArg some hza

/-- Subcube covering dichotomy: if `ρ.subcube` is covered by at most `|Λ|` subcubes `σ ∈ C`,
then either some `σ ∈ C` already contains `ρ.subcube` (forget step), or there is a single unfixed
coordinate `i₀` such that every extension `Function.update ρ i₀ (some a)` is contained in some
`σ ∈ C` (query step). -/
private lemma subcube_cover_dichotomy {n : ℕ} {Λ : Type*} [Fintype Λ]
    (hΛ : Nonempty Λ) (ρ : PartialAssign n Λ) (C : Finset (PartialAssign n Λ))
    (hCcard : C.card ≤ Fintype.card Λ)
    (hcov : ρ.subcube ⊆ ⋃ σ ∈ C, σ.subcube) :
    (∃ σ ∈ C, ρ.subcube ⊆ σ.subcube) ∨
    (∃ i₀ : Fin n, ρ i₀ = none ∧
      ∀ a : Λ, ∃ σ ∈ C, PartialAssign.subcube (Function.update ρ i₀ (some a)) ⊆ σ.subcube) := by
  classical
  by_cases hforget : ∃ σ ∈ C, ρ.subcube ⊆ σ.subcube
  · exact Or.inl hforget
  right
  push Not at hforget
  let subSet : PartialAssign n Λ → Finset (Fin n → Λ) := fun τ ↦
    Finset.univ.filter fun z ↦ z ∈ τ.subcube
  let piece : PartialAssign n Λ → Finset (Fin n → Λ) := fun σ ↦ subSet ρ ∩ subSet σ
  have hρ_sub_biUnion : subSet ρ ⊆ C.biUnion piece := by
    intro z hz
    have hz' : z ∈ ⋃ σ ∈ C, σ.subcube := hcov (Finset.mem_filter.mp hz).2
    simp only [Set.mem_iUnion, exists_prop] at hz'
    obtain ⟨σ, hσC, hzσ⟩ := hz'
    exact Finset.mem_biUnion.mpr ⟨σ, hσC, Finset.mem_inter.mpr ⟨hz,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzσ⟩⟩⟩
  have hpiece_eq : ∀ σ ∈ C,
      (piece σ = ∅) ∨
      ∃ (τ : PartialAssign n Λ), (∀ i a, ρ i = some a → τ i = some a) ∧
        (∀ i a, σ i = some a → τ i = some a) ∧
        (∀ i, τ i = match ρ i with | some a => some a | none => σ i) ∧
        ρ.width + 1 ≤ τ.width ∧ piece σ = subSet τ := by
    intro σ hσC
    by_cases hcompat : ∀ i a b, ρ i = some a → σ i = some b → a = b
    · right
      let τ : PartialAssign n Λ := fun i ↦ match ρ i with | some a => some a | none => σ i
      have hτ_ρ : ∀ i a, ρ i = some a → τ i = some a := fun i a ha ↦ by simp [τ, ha]
      have hτ_σ : ∀ i a, σ i = some a → τ i = some a := fun i a ha ↦ by
        cases hρ : ρ i with
        | none => simp [τ, hρ, ha]
        | some b => simp [τ, hρ, hcompat i b a hρ ha]
      have hpiece_τ : piece σ = subSet τ := by
        ext z
        simp only [piece, subSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩ i a ha
          dsimp only [τ] at ha
          cases hρ : ρ i with
          | some b => rw [hρ] at ha; injection ha with hba; rw [← hba]; exact h1 i b hρ
          | none => rw [hρ] at ha; exact h2 i a ha
        · intro h
          exact ⟨fun i a ha ↦ h i a (hτ_ρ i a ha), fun i a ha ↦ h i a (hτ_σ i a ha)⟩
      have hstrict : ∃ i₀ : Fin n, ρ i₀ = none ∧ (σ i₀).isSome := by
        by_contra hno
        push Not at hno
        apply hforget σ hσC
        intro z hz i a ha
        cases hρ : ρ i with
        | some b =>
          have := hcompat i b a hρ ha
          rw [← this]; exact hz i b hρ
        | none =>
          have := hno i hρ
          simp [ha] at this
      obtain ⟨i₀, hi₀_none, hi₀_some⟩ := hstrict
      have hsup_sub : insert i₀ ρ.support ⊆ τ.support := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiρ
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ, hi₀_none, hi₀_some]⟩
        · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hiρ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ, ha]⟩
      have hi₀_not : i₀ ∉ ρ.support := PartialAssign.notMem_support_iff.mpr hi₀_none
      have hτw : ρ.width + 1 ≤ τ.width := by
        have h1 := Finset.card_le_card hsup_sub
        rw [Finset.card_insert_of_notMem hi₀_not] at h1
        exact h1
      exact ⟨τ, hτ_ρ, hτ_σ, fun _ ↦ rfl, hτw, hpiece_τ⟩
    · left
      push Not at hcompat
      obtain ⟨i, a, b, hρa, hσb, hab⟩ := hcompat
      ext z
      simp only [piece, subSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      exact hab ((h1 i a hρa).symm.trans (h2 i b hσb))
  have hΛpos : 1 ≤ Fintype.card Λ := Fintype.card_pos_iff.mpr hΛ
  have hρw_lt : ρ.width < n := by
    by_contra hge
    have hρ_full : ρ.support = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        have hle : ρ.support.card ≤ n :=
          (Finset.card_le_univ ρ.support).trans_eq (Fintype.card_fin n)
        rw [Fintype.card_fin]
        rw [PartialAssign.width_eq_card_support] at hge
        omega)
    let z₀ : Fin n → Λ := fun i ↦ (ρ i).get (by
      have : i ∈ ρ.support := hρ_full ▸ Finset.mem_univ i
      exact (Finset.mem_filter.mp this).2)
    have hz₀_mem : z₀ ∈ ρ.subcube := fun i a ha ↦ by simp [z₀, ha]
    have hz₀_cov := hcov hz₀_mem
    simp only [Set.mem_iUnion, exists_prop] at hz₀_cov
    obtain ⟨σ, hσC, hz₀σ⟩ := hz₀_cov
    apply hforget σ hσC
    intro z hz
    have hzz : z = z₀ := funext fun i ↦ by
      have hi : i ∈ ρ.support := hρ_full ▸ Finset.mem_univ i
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
      rw [hz i a ha, hz₀_mem i a ha]
    rwa [hzz]
  have hpiece_le : ∀ σ ∈ C, (piece σ).card ≤ Fintype.card Λ ^ (n - ρ.width - 1) := by
    intro σ hσC
    rcases hpiece_eq σ hσC with hemp | ⟨τ, _, _, _, hτw, hEq⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · rw [hEq, card_partialAssign_subcube]
      exact Nat.pow_le_pow_right hΛpos (by omega)
  have htot_eq : (subSet ρ).card = Fintype.card Λ * Fintype.card Λ ^ (n - ρ.width - 1) := by
    rw [card_partialAssign_subcube, ← pow_succ']
    congr 1; omega
  have hsum_ge : Fintype.card Λ * Fintype.card Λ ^ (n - ρ.width - 1) ≤
      ∑ σ ∈ C, (piece σ).card := by
    calc Fintype.card Λ * Fintype.card Λ ^ (n - ρ.width - 1)
        = (subSet ρ).card := htot_eq.symm
      _ ≤ (C.biUnion piece).card := Finset.card_le_card hρ_sub_biUnion
      _ ≤ ∑ σ ∈ C, (piece σ).card := Finset.card_biUnion_le
  have hsum_le : ∑ σ ∈ C, (piece σ).card ≤
      Fintype.card Λ * Fintype.card Λ ^ (n - ρ.width - 1) := by
    calc ∑ σ ∈ C, (piece σ).card
        ≤ ∑ _σ ∈ C, Fintype.card Λ ^ (n - ρ.width - 1) := Finset.sum_le_sum hpiece_le
      _ = C.card * Fintype.card Λ ^ (n - ρ.width - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Fintype.card Λ * Fintype.card Λ ^ (n - ρ.width - 1) := Nat.mul_le_mul_right _ hCcard
  have hpow_pos : 0 < Fintype.card Λ ^ (n - ρ.width - 1) := pow_pos hΛpos _
  have hC_eq : C.card = Fintype.card Λ := by
    have h1 : Fintype.card Λ * Fintype.card Λ ^ (n - ρ.width - 1) ≤
        C.card * Fintype.card Λ ^ (n - ρ.width - 1) := by
      have := hsum_ge.trans (Finset.sum_le_sum hpiece_le)
      rwa [Finset.sum_const, smul_eq_mul] at this
    exact le_antisymm hCcard (Nat.le_of_mul_le_mul_right h1 hpow_pos)
  have heach_eq : ∀ σ ∈ C, (piece σ).card = Fintype.card Λ ^ (n - ρ.width - 1) := by
    intro σ hσC
    by_contra hne
    have hlt : (piece σ).card < Fintype.card Λ ^ (n - ρ.width - 1) :=
      lt_of_le_of_ne (hpiece_le σ hσC) hne
    have hstrict := Finset.sum_lt_sum hpiece_le ⟨σ, hσC, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, hC_eq] at hstrict
    omega
  have hdisj : Set.PairwiseDisjoint (C : Set (PartialAssign n Λ)) piece := by
    intro σ₁ h1 σ₂ h2 hne
    exact Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hC_eq_ins : C = insert σ₁ (C.erase σ₁) := (Finset.insert_erase h1).symm
      have hbi_eq : C.biUnion piece = piece σ₁ ∪ (C.erase σ₁).biUnion piece := by
        conv_lhs => rw [hC_eq_ins]
        exact Finset.biUnion_insert
      have hz_rest : z ∈ (C.erase σ₁).biUnion piece :=
        Finset.mem_biUnion.mpr ⟨σ₂, Finset.mem_erase.mpr ⟨hne.symm, h2⟩, hz2⟩
      have hinter_pos : 1 ≤ (piece σ₁ ∩ (C.erase σ₁).biUnion piece).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz_rest⟩⟩
      have hcard_u := Finset.card_union_add_card_inter (piece σ₁) ((C.erase σ₁).biUnion piece)
      have hrest_le : ((C.erase σ₁).biUnion piece).card ≤ ∑ σ ∈ C.erase σ₁, (piece σ).card :=
        Finset.card_biUnion_le
      have hsum_split : (piece σ₁).card + ∑ σ ∈ C.erase σ₁, (piece σ).card =
          ∑ σ ∈ C, (piece σ).card := Finset.add_sum_erase C (fun σ ↦ (piece σ).card) h1
      have h1' : (subSet ρ).card ≤ (C.biUnion piece).card := Finset.card_le_card hρ_sub_biUnion
      rw [hbi_eq] at h1'
      omega
  have hcoord : ∀ σ ∈ C, ∃ (i : Fin n) (a : Λ),
      ρ i = none ∧ piece σ = subSet (Function.update ρ i (some a)) := by
    intro σ hσC
    rcases hpiece_eq σ hσC with hemp | ⟨τ, hτρ, _, _, _, hEq⟩
    · have := heach_eq σ hσC; rw [hemp, Finset.card_empty] at this; omega
    · have hτcard : τ.width = ρ.width + 1 := by
        have h1 := heach_eq σ hσC
        rw [hEq, card_partialAssign_subcube] at h1
        have hτle : τ.width ≤ n :=
          (Finset.card_le_univ τ.support).trans_eq (Fintype.card_fin n)
        by_cases hΛ1 : Fintype.card Λ = 1
        · exfalso
          have : Subsingleton Λ := Fintype.card_le_one_iff_subsingleton.mp hΛ1.le
          apply hforget σ hσC
          intro z _ i a _
          exact Subsingleton.elim _ _
        · have hΛ2 : 1 < Fintype.card Λ := by omega
          have hexp_eq := Nat.pow_right_injective hΛ2 h1
          omega
      have hρsub : ρ.support ⊆ τ.support := by
        intro i hi
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτρ i a ha]⟩
      have hsdiff_card : (τ.support \ ρ.support).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hρsub]
        change τ.width - ρ.width = 1
        omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hi_mem : i ∈ τ.support \ ρ.support := hi_eq ▸ Finset.mem_singleton_self i
      have hi_none : ρ i = none := by
        cases h : ρ i with
        | none => rfl
        | some a =>
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
            (Finset.mem_sdiff.mp hi_mem).2
      obtain ⟨a, ha⟩ :=
        Option.isSome_iff_exists.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi_mem).1).2
      have hτ_eq : τ = Function.update ρ i (some a) := by
        funext j
        by_cases hj : j = i
        · subst hj; simpa using ha
        · rw [Function.update_of_ne hj]
          cases hρj : ρ j with
          | some b => exact hτρ j b hρj
          | none =>
            by_contra hne
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
            have hj_mem : j ∈ τ.support \ ρ.support :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb]⟩,
                PartialAssign.notMem_support_iff.mpr hρj⟩
            rw [hi_eq, Finset.mem_singleton] at hj_mem
            exact hj hj_mem
      exact ⟨i, a, hi_none, by rwa [hτ_eq] at hEq⟩
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨σ₀, hσ₀C⟩ := hCne
  obtain ⟨i₀, a₀, hi₀_none, hpiece₀⟩ := hcoord σ₀ hσ₀C
  have hall_same : ∀ σ ∈ C, ∃ a : Λ, piece σ = subSet (Function.update ρ i₀ (some a)) := by
    intro σ hσC
    obtain ⟨i, a, hi_none, hpiece⟩ := hcoord σ hσC
    by_cases hEq : i = i₀
    · subst hEq; exact ⟨a, hpiece⟩
    · exfalso
      have hσ_ne : σ ≠ σ₀ := by
        intro hsame; subst hsame
        have hΛ2 : 2 ≤ Fintype.card Λ := by
          by_contra h1
          have : Subsingleton Λ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact hforget σ hσC fun z _ j c _ ↦ Subsingleton.elim _ _
        obtain ⟨b, hb⟩ : ∃ b : Λ, b ≠ a := by
          have : (Finset.univ.erase a).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]; omega)
          obtain ⟨b, hb⟩ := this
          exact ⟨b, (Finset.mem_erase.mp hb).1⟩
        let z : Fin n → Λ := fun j ↦
          if j = i₀ then a₀ else if j = i then b else match ρ j with | some c => c | none => a
        have hz0 : z ∈ subSet (Function.update ρ i₀ (some a₀)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j c hc ↦ ?_⟩
          by_cases hj : j = i₀
          · subst hj; simp only [Function.update_self, Option.some.injEq] at hc; simp [z, hc]
          · rw [Function.update_of_ne hj] at hc
            have hji : j ≠ i := fun h ↦ by rw [h, hi_none] at hc; cases hc
            simp [z, hj, hji, hc]
        have hz1 : z ∈ subSet (Function.update ρ i (some a)) := by
          rw [← hpiece, hpiece₀]; exact hz0
        have hza : z i = a := (Finset.mem_filter.mp hz1).2 i a (by simp)
        have hzb : z i = b := by simp [z, hEq]
        exact hb (hzb.symm.trans hza)
      let z : Fin n → Λ := fun j ↦
        if j = i₀ then a₀ else if j = i then a else match ρ j with | some c => c | none => a
      have hz0 : z ∈ piece σ₀ := by
        rw [hpiece₀]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j c hc ↦ ?_⟩
        by_cases hj : j = i₀
        · subst hj; simp only [Function.update_self, Option.some.injEq] at hc; simp [z, hc]
        · rw [Function.update_of_ne hj] at hc
          have hji : j ≠ i := fun h ↦ by rw [h, hi_none] at hc; cases hc
          simp [z, hj, hji, hc]
      have hz1 : z ∈ piece σ := by
        rw [hpiece]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j c hc ↦ ?_⟩
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self, Option.some.injEq] at hc; simp [z, hEq, hc]
        · rw [Function.update_of_ne hj] at hc
          have hj0 : j ≠ i₀ := fun h ↦ by rw [h, hi₀_none] at hc; cases hc
          simp [z, hj0, hj, hc]
      exact Finset.disjoint_left.mp (hdisj hσC hσ₀C hσ_ne) hz1 hz0
  refine ⟨i₀, hi₀_none, fun a ↦ ?_⟩
  let z : Fin n → Λ := fun j ↦
    if j = i₀ then a else match ρ j with | some c => c | none => a
  have hzρ : z ∈ ρ.subcube := fun j c hc ↦ by
    have hj0 : j ≠ i₀ := fun h ↦ by rw [h, hi₀_none] at hc; cases hc
    simp [z, hj0, hc]
  have hz_cov := hcov hzρ
  simp only [Set.mem_iUnion, exists_prop] at hz_cov
  obtain ⟨σ, hσC, hzσ⟩ := hz_cov
  obtain ⟨a', hpiece_eq'⟩ := hall_same σ hσC
  have hz_piece : z ∈ piece σ := Finset.mem_inter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzρ⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzσ⟩⟩
  rw [hpiece_eq'] at hz_piece
  have hza' : z i₀ = a' := (Finset.mem_filter.mp hz_piece).2 i₀ a' (by simp)
  have hza : z i₀ = a := by simp [z]
  have ha_eq : a' = a := hza'.symm.trans hza
  refine ⟨σ, hσC, fun w hw ↦ ?_⟩
  have hw_sub : w ∈ piece σ := by
    rw [hpiece_eq', ha_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  exact (Finset.mem_filter.mp (Finset.mem_inter.mp hw_sub).2).2

/-- Lower bound half of Theorem 28: every `SubcubeDAG` solving `cPHPSearch G` has width at least
`(e - 1) * r / 2`. -/
theorem cphp_subcubeDAG_width_ge {m n d r : ℕ} {e : ℝ}
    (G : BipartiteAdjGraph m n d) (hd : 1 ≤ d) (hExp : G.IsExpander r e)
    (D : SubcubeDAG m (Fin d) (Fin m × Fin m)) (hD : D.Solves (cPHPSearch G)) :
    (e - 1) * (r : ℝ) / 2 ≤ (D.width : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hpos_rhs : (0 : ℝ) < (e - 1) * (r : ℝ) / 2 :=
    lt_of_le_of_lt (Nat.cast_nonneg D.width) hlt
  have he1 : 1 < e := by
    by_contra hle; push Not at hle
    have : (e - 1) * (r : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hr1 : 1 ≤ r := by
    by_contra hr0; have : r = 0 := by omega
    subst this; simp at hpos_rhs
  have hd_ne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  -- First deduce `1 ≤ m` by walking from `D.root` to any leaf along `fun _ ↦ ⟨0, hd⟩`.
  have hleaf_any : ∀ (k : ℕ) (hk : k < D.size) (z : Fin m → Fin d),
      z ∈ (D.assign ⟨k, hk⟩).subcube →
      ∃ v : Fin D.size, D.isLeaf v = true ∧ z ∈ (D.assign v).subcube := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk z hz
      let v : Fin D.size := ⟨k, hk⟩
      by_cases hl : D.isLeaf v = true
      · exact ⟨v, hl, hz⟩
      · have hlf : D.isLeaf v = false := Bool.eq_false_iff.mpr hl
        have hcov := D.internal_cover v hlf hz
        simp only [Set.mem_iUnion, exists_prop] at hcov
        obtain ⟨u, _, hzu⟩ := hcov
        exact ih u.val u.isLt (lt_trans u.isLt hk) z hzu
  have hm1 : 1 ≤ m := by
    have hroot : (fun _ : Fin m ↦ (⟨0, hd⟩ : Fin d)) ∈
        (D.assign ⟨D.size - 1, Nat.sub_lt D.size_pos Nat.one_pos⟩).subcube := by
      rw [D.root_empty, PartialAssign.subcube_none]; exact Set.mem_univ _
    obtain ⟨v, hv, hz⟩ := hleaf_any (D.size - 1) (Nat.sub_lt D.size_pos Nat.one_pos) _ hroot
    have hsol := hD v hv _ hz
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (D.label v).1.isLt
  -- From `G.IsExpander r e` with `1 < e`, `1 ≤ r`, `1 ≤ m`, we must have `2 ≤ d`.
  have hd2 : 2 ≤ d := by
    let p₀ : Fin m := ⟨0, hm1⟩
    have h1 := hExp {p₀} (by simpa using hr1)
    have hcard_le : (G.neighborhood {p₀}).card ≤ d := by
      have hsub : G.neighborhood {p₀} ⊆ Finset.univ.image (G.nbr p₀) := by
        intro h hh
        obtain ⟨p, hp, i, rfl⟩ := (BipartiteAdjGraph.mem_neighborhood G).mp hh
        rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hgt1 : (1 : ℝ) < (d : ℝ) := by
      have : ((G.neighborhood {p₀}).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hcard_le
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at h1
      linarith
    have hgt1_nat : 1 < d := by exact_mod_cast hgt1
    omega
  have hM_fam := isOnlineMatching_onlineMatchingFamily G he1 hr1 hExp
  -- Adversary invariant at node `v` with matching `M ∈ onlineMatchingFamily G r`.
  let Inv : Fin D.size → Finset (Fin m × Fin n) → Prop := fun v M ↦
    M ∈ onlineMatchingFamily G r ∧
    M.image Prod.fst = (D.assign v).support ∧
    ∀ (p : Fin m) (i : Fin d), D.assign v p = some i → (p, G.nbr p i) ∈ M
  -- Helper: restricting a matching aligned with `ρ` down to `σ` when `ρ.subcube ⊆ σ.subcube`.
  have hrestrict : ∀ (ρ σ : PartialAssign m (Fin d)) (M : Finset (Fin m × Fin n)),
      M ∈ onlineMatchingFamily G r →
      M.image Prod.fst = ρ.support →
      (∀ p i, ρ p = some i → (p, G.nbr p i) ∈ M) →
      ρ.subcube ⊆ σ.subcube →
      ∃ M' : Finset (Fin m × Fin n),
        M' ∈ onlineMatchingFamily G r ∧
        M'.image Prod.fst = σ.support ∧
        ∀ p i, σ p = some i → (p, G.nbr p i) ∈ M' := by
    intro ρ σ M hM_mem hM_dom hM_align hsub
    have hext := subcube_subset_imp_extends (by simpa using hd2) hsub
    let M' := M.filter fun e' ↦ e'.1 ∈ σ.support
    refine ⟨M', hM_fam.2.2.1 M hM_mem M' (Finset.filter_subset _ _), ?_, ?_⟩
    · ext p
      simp only [M', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e', ⟨_, hp⟩, rfl⟩; exact hp
      · intro hp
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2
        exact ⟨(p, G.nbr p i), ⟨hM_align p i (hext p i hi), hp⟩, rfl⟩
    · intro p i hi
      refine Finset.mem_filter.mpr ⟨hM_align p i (hext p i hi), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩
  -- Strong induction on topological index `k < D.size`: no node satisfies `Inv`.
  have hno : ∀ (k : ℕ) (hk : k < D.size) (M : Finset (Fin m × Fin n)),
      Inv ⟨k, hk⟩ M → False := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk M ⟨hM_mem, hM_dom, hM_align⟩
      let v : Fin D.size := ⟨k, hk⟩
      have hM_card : M.card = (D.assign v).width := by
        rw [← card_leftDom_eq hM_mem.1, hM_dom]; rfl
      have hM_small : (M.card : ℝ) < (e - 1) * (r : ℝ) / 2 := by
        have hle : (M.card : ℝ) ≤ (D.width : ℝ) := by
          rw [hM_card]; exact_mod_cast D.width_assign_le v
        exact lt_of_le_of_lt hle hlt
      by_cases hleaf : D.isLeaf v = true
      · -- Leaf case: construct `z ∈ (D.assign v).subcube` falsifying `cPHPSearch G z (D.label v)`.
        let p₁ := (D.label v).1
        let p₂ := (D.label v).2
        by_cases hp_eq : p₁ = p₂
        · let z : Fin m → Fin d := fun p ↦
            match D.assign v p with | some i => i | none => ⟨0, hd⟩
          have hz : z ∈ (D.assign v).subcube := fun p i hi ↦ by simp [z, hi]
          exact (hD v hleaf z hz).1 hp_eq
        · -- Build consistent `(i₁, i₂)` with `G.nbr p₁ i₁ ≠ G.nbr p₂ i₂`.
          have hex_pair : ∃ (i₁ i₂ : Fin d),
              (∀ i, D.assign v p₁ = some i → i₁ = i) ∧
              (∀ i, D.assign v p₂ = some i → i₂ = i) ∧
              G.nbr p₁ i₁ ≠ G.nbr p₂ i₂ := by
            cases h1 : D.assign v p₁ with
            | some i₁ =>
              cases h2 : D.assign v p₂ with
              | some i₂ =>
                refine ⟨i₁, i₂, (fun i hi ↦ Option.some.inj hi),
                  (fun i hi ↦ Option.some.inj hi), fun hEq ↦ ?_⟩
                have hm1' := hM_align p₁ i₁ h1
                have hm2' := hM_align p₂ i₂ h2
                have hpair := hM_mem.1.2.2 _ hm1' _ hm2' hEq
                exact hp_eq (congrArg Prod.fst hpair)
              | none =>
                have hp₂_not : p₂ ∉ M.image Prod.fst := by
                  rw [hM_dom]; exact PartialAssign.notMem_support_iff.mpr h2
                have hres2 := hM_mem.2 {p₂} (by simpa using hr1)
                  (Finset.disjoint_singleton_left.mpr hp₂_not)
                have hne2 : (G.neighborhood {p₂} \ M.image Prod.snd).Nonempty :=
                  Finset.card_pos.mp (by simpa using hres2)
                obtain ⟨h₂, hh₂⟩ := hne2
                obtain ⟨p, hp, i₂, hi₂⟩ :=
                  (BipartiteAdjGraph.mem_neighborhood G).mp (Finset.mem_sdiff.mp hh₂).1
                rw [Finset.mem_singleton.mp hp] at hi₂
                refine ⟨i₁, i₂, (fun i hi ↦ Option.some.inj hi),
                  (fun _ hi ↦ nomatch hi), fun hEq ↦ ?_⟩
                have hmem1 : G.nbr p₁ i₁ ∈ M.image Prod.snd :=
                  Finset.mem_image.mpr ⟨(p₁, G.nbr p₁ i₁), hM_align p₁ i₁ h1, rfl⟩
                rw [hEq, hi₂] at hmem1
                exact (Finset.mem_sdiff.mp hh₂).2 hmem1
            | none =>
              cases h2 : D.assign v p₂ with
              | some i₂ =>
                have hp₁_not : p₁ ∉ M.image Prod.fst := by
                  rw [hM_dom]; exact PartialAssign.notMem_support_iff.mpr h1
                have hres1 := hM_mem.2 {p₁} (by simpa using hr1)
                  (Finset.disjoint_singleton_left.mpr hp₁_not)
                have hne1 : (G.neighborhood {p₁} \ M.image Prod.snd).Nonempty :=
                  Finset.card_pos.mp (by simpa using hres1)
                obtain ⟨h₁, hh₁⟩ := hne1
                obtain ⟨p, hp, i₁, hi₁⟩ :=
                  (BipartiteAdjGraph.mem_neighborhood G).mp (Finset.mem_sdiff.mp hh₁).1
                rw [Finset.mem_singleton.mp hp] at hi₁
                refine ⟨i₁, i₂, (fun _ hi ↦ nomatch hi),
                  (fun i hi ↦ Option.some.inj hi), fun hEq ↦ ?_⟩
                have hmem2 : G.nbr p₂ i₂ ∈ M.image Prod.snd :=
                  Finset.mem_image.mpr ⟨(p₂, G.nbr p₂ i₂), hM_align p₂ i₂ h2, rfl⟩
                rw [← hEq, hi₁] at hmem2
                exact (Finset.mem_sdiff.mp hh₁).2 hmem2
              | none =>
                have hp₁_not : p₁ ∉ M.image Prod.fst := by
                  rw [hM_dom]; exact PartialAssign.notMem_support_iff.mpr h1
                have hp₂_not : p₂ ∉ M.image Prod.fst := by
                  rw [hM_dom]; exact PartialAssign.notMem_support_iff.mpr h2
                have hp₁_free : ∀ h : Fin n, (p₁, h) ∉ M := fun h hm ↦
                  hp₁_not (Finset.mem_image.mpr ⟨(p₁, h), hm, rfl⟩)
                obtain ⟨h₁, hM₁_mem⟩ := hM_fam.2.2.2 M hM_mem hM_small p₁ hp₁_free
                obtain ⟨i₁, hi₁⟩ := hM₁_mem.1.1 (p₁, h₁) (Finset.mem_insert_self _ _)
                dsimp only at hi₁
                have hp₂_not1 : p₂ ∉ (insert (p₁, h₁) M).image Prod.fst := by
                  rw [Finset.image_insert, Finset.mem_insert]
                  rintro (hEq | hmem)
                  · exact hp_eq hEq.symm
                  · exact hp₂_not hmem
                have hres2 := hM₁_mem.2 {p₂} (by simpa using hr1)
                  (Finset.disjoint_singleton_left.mpr hp₂_not1)
                have hne2 :
                    (G.neighborhood {p₂} \ (insert (p₁, h₁) M).image Prod.snd).Nonempty :=
                  Finset.card_pos.mp (by simpa using hres2)
                obtain ⟨h₂, hh₂⟩ := hne2
                obtain ⟨p, hp, i₂, hi₂⟩ :=
                  (BipartiteAdjGraph.mem_neighborhood G).mp (Finset.mem_sdiff.mp hh₂).1
                rw [Finset.mem_singleton.mp hp] at hi₂
                refine ⟨i₁, i₂, (fun _ hi ↦ nomatch hi), (fun _ hi ↦ nomatch hi), fun hEq ↦ ?_⟩
                have hmem1 : h₁ ∈ (insert (p₁, h₁) M).image Prod.snd :=
                  Finset.mem_image.mpr ⟨(p₁, h₁), Finset.mem_insert_self _ _, rfl⟩
                have h12 : h₁ = h₂ := hi₁.symm.trans (hEq.trans hi₂)
                exact (Finset.mem_sdiff.mp hh₂).2 (h12 ▸ hmem1)
          obtain ⟨i₁, i₂, hi₁, hi₂, hneq⟩ := hex_pair
          let z : Fin m → Fin d := fun p ↦
            if p = p₁ then i₁
            else if p = p₂ then i₂
            else match D.assign v p with | some i => i | none => ⟨0, hd⟩
          have hz : z ∈ (D.assign v).subcube := by
            intro p i hp
            by_cases h1 : p = p₁
            · subst h1; simp [z, hi₁ i hp]
            · by_cases h2 : p = p₂
              · subst h2; simp [z, h1, hi₂ i hp]
              · simp [z, h1, h2, hp]
          have hsol := hD v hleaf z hz
          have hz1 : z p₁ = i₁ := by simp [z]
          have hz2 : z p₂ = i₂ := by simp [z, Ne.symm hp_eq]
          exact hneq (by simpa [p₁, p₂, hz1, hz2] using (cPHPSearch_iff.mp hsol).2)
      · -- Internal node case: apply `subcube_cover_dichotomy`.
        have hlf : D.isLeaf v = false := Bool.eq_false_iff.mpr hleaf
        let C : Finset (PartialAssign m (Fin d)) :=
          (D.children v).image fun u ↦ D.assign ⟨u.val, lt_trans u.isLt v.isLt⟩
        have hCcard : C.card ≤ Fintype.card (Fin d) :=
          Finset.card_image_le.trans (D.fanout_le v hlf)
        have hcov : (D.assign v).subcube ⊆ ⋃ σ ∈ C, σ.subcube := by
          intro z hz
          have hc := D.internal_cover v hlf hz
          simp only [Set.mem_iUnion, exists_prop] at hc ⊢
          obtain ⟨u, hu, hzu⟩ := hc
          exact ⟨D.assign ⟨u.val, lt_trans u.isLt v.isLt⟩,
            Finset.mem_image_of_mem _ hu, hzu⟩
        rcases subcube_cover_dichotomy hd_ne (D.assign v) C hCcard hcov with
          ⟨σ, hσC, hsub⟩ | ⟨p₀, hp₀_none, hquery⟩
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hσC
          obtain ⟨M', hM'⟩ := hrestrict (D.assign v) (D.assign ⟨u.val, lt_trans u.isLt v.isLt⟩)
            M hM_mem hM_dom hM_align hsub
          exact ih u.val u.isLt (lt_trans u.isLt hk) M' hM'
        · have hp₀_not : p₀ ∉ M.image Prod.fst := by
            rw [hM_dom]; exact PartialAssign.notMem_support_iff.mpr hp₀_none
          have hp₀_free : ∀ h : Fin n, (p₀, h) ∉ M := fun h hm ↦
            hp₀_not (Finset.mem_image.mpr ⟨(p₀, h), hm, rfl⟩)
          obtain ⟨h₀, hM₁_mem⟩ := hM_fam.2.2.2 M hM_mem hM_small p₀ hp₀_free
          obtain ⟨i₀, hi₀⟩ := hM₁_mem.1.1 (p₀, h₀) (Finset.mem_insert_self _ _)
          obtain ⟨σ, hσC, hsub⟩ := hquery i₀
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hσC
          let ρ₁ : PartialAssign m (Fin d) := Function.update (D.assign v) p₀ (some i₀)
          have hM₁_dom : (insert (p₀, h₀) M).image Prod.fst = ρ₁.support := by
            rw [Finset.image_insert, hM_dom]
            ext p
            simp only [Finset.mem_insert, PartialAssign.mem_support_iff]
            by_cases hp : p = p₀
            · subst hp; simp [ρ₁]
            · simp [ρ₁, hp, v]
          have hM₁_align : ∀ (p : Fin m) (i : Fin d), ρ₁ p = some i →
              (p, G.nbr p i) ∈ insert (p₀, h₀) M := by
            intro p i hi
            by_cases hp : p = p₀
            · subst hp
              simp only [ρ₁, Function.update_self, Option.some.injEq] at hi
              rw [← hi, hi₀]
              exact Finset.mem_insert_self _ _
            · simp only [ρ₁, Function.update_of_ne hp] at hi
              exact Finset.mem_insert_of_mem (hM_align p i hi)
          obtain ⟨M', hM'⟩ := hrestrict ρ₁ (D.assign ⟨u.val, lt_trans u.isLt v.isLt⟩)
            (insert (p₀, h₀) M) hM₁_mem hM₁_dom hM₁_align hsub
          exact ih u.val u.isLt (lt_trans u.isLt hk) M' hM'
  -- Apply `hno` at the root with `M = ∅`.
  refine hno (D.size - 1) (Nat.sub_lt D.size_pos Nat.one_pos) ∅ ⟨hM_fam.2.1, ?_, ?_⟩
  · rw [D.root_empty]
    simp
  · intro p i hi
    rw [D.root_empty] at hi
    cases hi

/-- **Theorem 28**: If `G` is an `(m, n, d, r, e)`-bipartite expander with `1 ≤ d` and `n < m`,
then `(e - 1) * r / 2 ≤ relWidth (cPHPSearch G) ≤ n + 1`. -/
theorem theorem_28_cphp_width_bounds {m n d r : ℕ} {e : ℝ}
    (G : BipartiteAdjGraph m n d) (hd : 1 ≤ d) (hnm : n < m) (hExp : G.IsExpander r e) :
    (e - 1) * (r : ℝ) / 2 ≤ (relWidth (cPHPSearch G) : ℝ) ∧
    relWidth (cPHPSearch G) ≤ n + 1 := by
  have hd_ne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  -- Upper bound witness: query the first `n + 1` pigeons and apply pigeonhole.
  let I : Finset (Fin m) := Finset.univ.filter fun p : Fin m ↦ p.val ≤ n
  have hI_card : I.card = n + 1 := by
    have hbij : I.card = (Finset.univ : Finset (Fin (n + 1))).card := by
      refine Finset.card_bij (fun p hp ↦ ⟨p.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ _ p₂ _ hEq; exact Fin.ext (Fin.mk.inj hEq)
      · intro j _
        have hj := j.isLt
        exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext rfl⟩
    simpa using hbij
  have hex_ub : ∃ D : SubcubeDAG m (Fin d) (Fin m × Fin m),
      D.Solves (cPHPSearch G) ∧ D.width ≤ n + 1 := by
    have hfrom : HasSubcubeDAGFrom (n + 1) (cPHPSearch G) (fun _ ↦ none) := by
      refine hasSubcubeDAGFrom_transition hd_ne (by simp) I (by rw [hI_card]) fun β _ ↦ ?_
      let f : I → Fin n := fun p ↦ G.nbr p.val (β p)
      have hcard_lt : Fintype.card (Fin n) < Fintype.card I := by
        rw [Fintype.card_fin, Fintype.card_coe, hI_card]; omega
      obtain ⟨q₁, q₂, hq_ne, hq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
      refine hasSubcubeDAGFrom_leaf
        (by rw [PartialAssign.width_eq_card_support, support_partialOf, hI_card])
        (q₁.val, q₂.val) ?_
      intro x hx
      refine ⟨fun h ↦ hq_ne (Subtype.ext h), ?_⟩
      have hx1 : x q₁.val = β q₁ := mem_subcube_partialOf.mp hx q₁
      have hx2 : x q₂.val = β q₂ := mem_subcube_partialOf.mp hx q₂
      simpa [hx1, hx2] using hq_eq
    exact hasSubcubeDAG_of_from_none hfrom
  constructor
  · have hne : {w : ℕ | ∃ D : SubcubeDAG m (Fin d) (Fin m × Fin m),
        D.Solves (cPHPSearch G) ∧ D.width ≤ w}.Nonempty := ⟨n + 1, hex_ub⟩
    have hmem := Nat.sInf_mem hne
    obtain ⟨D, hD, hDw⟩ := hmem
    exact (cphp_subcubeDAG_width_ge G hd hExp D hD).trans (by exact_mod_cast hDw)
  · exact Nat.sInf_le hex_ub

end Papers.lipics_ccc_2025_36
