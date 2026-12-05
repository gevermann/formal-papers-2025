module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_05861.Elementary
import Papers.arxiv_2504_05861.FatObjects
import Papers.arxiv_2504_05861.HalfspaceSpanners
import Papers.arxiv_2504_05861.HalfspaceVC
import Papers.arxiv_2504_05861.ShallowCutting

/-!
# Sections 3.1 & 3.2: 2-Hop Spanners for Halfspaces, Fat Halfspace Objects & Balls

This module proves Theorems 3.4, 3.8 and Corollary 3.9 of Bhore–Chan–Huang–Smorodinsky–Toth
(`arXiv:2504.05861`):

* `thm_2hop_halfspace` (`thm:2hop:halfspace`, `main.tex:632`): 2-hop spanners of size
  `O^*(n^{(3⌊D/2⌋ - 2) / (2⌊D/2⌋ - 1)})` when the point side forms a clique.
* `thm_2hop_fat_halfspace` (`thm:2hop:fat:halfspace`, `main.tex:725`): 2-hop spanners of the same
  size for intersection graphs of `n` fat objects in `ℝ^d` realized by points and halfspaces in
  `ℝ^D`.
* `cor_2hop_ball` (`cor:2hop:ball`, `main.tex:736`), `cor_2hop_ball_d3`, `cor_2hop_ball_d45`:
  2-hop spanners of size `O^*(n^{(3⌊d/2⌋ + 1) / (2⌊d/2⌋ + 1)})` for intersection graphs of `n`
  balls in `ℝ^d` (`O^*(n^{4/3})` for `d = 3`, `O^*(n^{7/5})` for `d ∈ {4, 5}`).

## Main results

* `thm_2hop_halfspace`, `thm_2hop_fat_halfspace`, `cor_2hop_ball`, `cor_2hop_ball_d3`,
  `cor_2hop_ball_d45`.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-! ### 5. Theorem 3.4: 2-Hop Spanners for Points (Clique) and Halfspaces (`main.tex:632`) -/

/-- Star 2-hop piece on `Fin m` covering all clique edges `(inl i, inl i')` in `≤ 2` hops with
at most `m` edges. -/
private lemma exists_star_twoHop_piece {D m n : ℕ} (hm1 : 1 ≤ m)
    (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D) :
    ∃ H_star : SimpleGraph (Fin m ⊕ Fin n),
      H_star ≤ (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet) ∧
      (H_star.edgeSet.ncard : ℝ) ≤ (m : ℝ) ∧
      ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
        ∃ p : H_star.Walk (Sum.inl i₁) (Sum.inl i₂), p.length ≤ 2 := by
  classical
  let i₀ : Fin m := ⟨0, hm1⟩
  let E_star : Finset (Sym2 (Fin m ⊕ Fin n)) :=
    (Finset.univ.erase i₀).image fun i ↦ s(Sum.inl i₀, Sum.inl i)
  let H_star : SimpleGraph (Fin m ⊕ Fin n) :=
    SimpleGraph.fromEdgeSet (E_star : Set (Sym2 (Fin m ⊕ Fin n)))
  refine ⟨H_star, fun x y hxy ↦ ?_, ?_, fun i₁ i₂ hne ↦ ?_⟩
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxy.1)
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.symm
    · exact hne
  · have hsub : H_star.edgeSet ⊆ (E_star : Set (Sym2 (Fin m ⊕ Fin n))) := fun e he ↦ by
      induction e using Sym2.ind with | _ x y => exact he.1
    have hnc : H_star.edgeSet.ncard ≤ m :=
      (Set.ncard_le_ncard hsub (Finset.finite_toSet E_star)).trans
        (by rw [Set.ncard_coe_finset]
            exact Finset.card_image_le.trans (Finset.card_erase_le.trans (by simp)))
    exact_mod_cast hnc
  · by_cases h1 : i₁ = i₀
    · subst h1
      have hadj : H_star.Adj (Sum.inl i₀) (Sum.inl i₂) :=
        ⟨Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩,
          by simp [hne]⟩
      exact ⟨hadj.toWalk, by simp⟩
    · by_cases h2 : i₂ = i₀
      · subst h2
        have hadj : H_star.Adj (Sum.inl i₁) (Sum.inl i₀) :=
          ⟨by
            change s(Sum.inl i₁, Sum.inl i₀) ∈ (E_star : Set (Sym2 (Fin m ⊕ Fin n)))
            rw [Sym2.eq_swap]
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨i₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, rfl⟩),
            by simp [h1]⟩
        exact ⟨hadj.toWalk, by simp⟩
      · have ha1 : H_star.Adj (Sum.inl i₁) (Sum.inl i₀) :=
          ⟨by
            change s(Sum.inl i₁, Sum.inl i₀) ∈ (E_star : Set (Sym2 (Fin m ⊕ Fin n)))
            rw [Sym2.eq_swap]
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨i₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, rfl⟩),
            by simp [h1]⟩
        have ha2 : H_star.Adj (Sum.inl i₀) (Sum.inl i₂) :=
          ⟨Finset.mem_image.mpr ⟨i₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, rfl⟩,
            by simp [Ne.symm h2]⟩
        exact ⟨Walk.cons ha1 (Walk.cons ha2 .nil), by simp⟩

/-- Deep-halfspace 2-hop piece built from a `(1 / tnet)`-net on `P` (`≤ n + m * NnetBound` edges),
covering every incidence `(i, j)` with `j` deep in `≤ 2` hops via the left-side clique. -/
private lemma exists_deep_twoHop_piece {D m n : ℕ} (hm1 : 1 ≤ m)
    (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D)
    {tnet : ℝ} (htnet_ge1 : 1 ≤ tnet) :
    ∃ H1 : SimpleGraph (Fin m ⊕ Fin n),
      H1 ≤ (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet) ∧
      (H1.edgeSet.ncard : ℝ) ≤ (n : ℝ) + (m : ℝ) *
        (8 * tnet * ((D + 1 : ℝ) * Real.log (48 * tnet) + Real.log 8) + 2) ∧
      ∀ (i : Fin m) (j : Fin n),
        (m : ℝ) / tnet ≤ (({a : Fin m | P a ∈ (S j).toSet}).ncard : ℝ) →
        P i ∈ (S j).toSet →
        (∃ p : H1.Walk (Sum.inl i) (Sum.inr j), p.length ≤ 2) ∧
        (∃ p : H1.Walk (Sum.inr j) (Sum.inl i), p.length ≤ 2) := by
  classical
  obtain ⟨Nnet, hNnet_card, hNnet_hit⟩ := exists_halfspace_epsNet hm1 P htnet_ge1
  let isDeep : Fin n → Prop := fun j ↦
    (m : ℝ) / tnet ≤ (({i : Fin m | P i ∈ (S j).toSet}).ncard : ℝ)
  let deepFin : Finset (Fin n) := Finset.univ.filter isDeep
  have hdeep_hit : ∀ j ∈ deepFin, ∃ i ∈ Nnet, P i ∈ (S j).toSet := fun j hj ↦
    hNnet_hit (S j) (Finset.mem_filter.mp hj).2
  let eDeep : Finset (Sym2 (Fin m ⊕ Fin n)) :=
    deepFin.attach.image fun ⟨j, hj⟩ ↦ s(Sum.inl (Classical.choose (hdeep_hit j hj)), Sum.inr j)
  let eNet : Finset (Sym2 (Fin m ⊕ Fin n)) :=
    (((Finset.univ : Finset (Fin m)) ×ˢ Nnet).filter fun q ↦ q.1 ≠ q.2).image
      fun q ↦ s(Sum.inl q.1, Sum.inl q.2)
  let E1 : Finset (Sym2 (Fin m ⊕ Fin n)) := eDeep ∪ eNet
  let H1 : SimpleGraph (Fin m ⊕ Fin n) :=
    SimpleGraph.fromEdgeSet (E1 : Set (Sym2 (Fin m ⊕ Fin n)))
  refine ⟨H1, fun x y hxy ↦ ?_, ?_, fun i j hj_deep _ ↦ ?_⟩
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hxy.1) with h | h
    · obtain ⟨⟨j, hj⟩, _, heq⟩ := Finset.mem_image.mp h
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Classical.choose_spec (hdeep_hit j hj)).2
      · exact (Classical.choose_spec (hdeep_hit j hj)).2
    · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h
      have hne := (Finset.mem_filter.mp hq).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
  · have hsub : H1.edgeSet ⊆ (E1 : Set (Sym2 (Fin m ⊕ Fin n))) := fun e he ↦ by
      induction e using Sym2.ind with | _ x y => exact he.1
    have hnc : H1.edgeSet.ncard ≤ n + m * Nnet.card := by
      calc H1.edgeSet.ncard ≤ E1.card := (Set.ncard_le_ncard hsub
            (Finset.finite_toSet E1)).trans_eq (Set.ncard_coe_finset E1)
        _ ≤ eDeep.card + eNet.card := Finset.card_union_le _ _
        _ ≤ deepFin.card + (((Finset.univ : Finset (Fin m)) ×ˢ Nnet).filter
              fun q ↦ q.1 ≠ q.2).card :=
            add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_image_le
        _ ≤ n + m * Nnet.card := by
            have hd : deepFin.card ≤ n := by simpa using Finset.card_le_univ deepFin
            have hp : (((Finset.univ : Finset (Fin m)) ×ˢ Nnet).filter
                fun q ↦ q.1 ≠ q.2).card ≤ m * Nnet.card :=
              (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
            omega
    have hncR : (H1.edgeSet.ncard : ℝ) ≤ (n : ℝ) + (m : ℝ) * (Nnet.card : ℝ) := by
      exact_mod_cast hnc
    have hNle : (Nnet.card : ℝ) ≤
        8 * tnet * ((D + 1 : ℝ) * Real.log (48 * tnet) + Real.log 8) + 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hNle (Nat.cast_nonneg (α := ℝ) m)
    linarith
  · have hjmem : j ∈ deepFin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_deep⟩
    let p0 := Classical.choose (hdeep_hit j hjmem)
    have hp0N : p0 ∈ Nnet := (Classical.choose_spec (hdeep_hit j hjmem)).1
    have hstep2 : H1.Adj (Sum.inl p0) (Sum.inr j) :=
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨j, hjmem⟩, Finset.mem_attach _ _, rfl⟩),
        by simp⟩
    by_cases hip0 : i = p0
    · subst hip0; exact ⟨⟨hstep2.toWalk, by simp⟩, ⟨hstep2.symm.toWalk, by simp⟩⟩
    · have hstep1 : H1.Adj (Sum.inl i) (Sum.inl p0) :=
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i, p0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, hp0N⟩,
            hip0⟩, rfl⟩), by simp [hip0]⟩
      let w : H1.Walk (Sum.inl i) (Sum.inr j) := Walk.cons hstep1 (Walk.cons hstep2 .nil)
      exact ⟨⟨w, by simp [w]⟩, ⟨w.reverse, by simp [w]⟩⟩

/-- Lift a 2-hop spanner on an induced subset pair `(A, B)` from `Fin A.card ⊕ Fin B.card` back
to `Fin m ⊕ Fin n`. -/
private lemma lift_twoHop_subproblem {D m n : ℕ}
    (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D)
    (A : Finset (Fin m)) (B : Finset (Fin n))
    {H0 : SimpleGraph (Fin A.card ⊕ Fin B.card)} {B0 : ℝ}
    (h0span : IsHopSpanner (bipartiteWithClique fun (i : Fin A.card) (j : Fin B.card) ↦
      P (A.equivFin.symm i).1 ∈ (S (B.equivFin.symm j).1).toSet) 2 H0)
    (h0card : (H0.edgeSet.ncard : ℝ) ≤ B0) :
    ∃ H : SimpleGraph (Fin m ⊕ Fin n),
      H ≤ (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet) ∧
      (H.edgeSet.ncard : ℝ) ≤ B0 ∧
      ∀ a ∈ A, ∀ b ∈ B, P a ∈ (S b).toSet →
        (∃ p : H.Walk (Sum.inl a) (Sum.inr b), p.length ≤ 2) ∧
        (∃ p : H.Walk (Sum.inr b) (Sum.inl a), p.length ≤ 2) := by
  classical
  let eA : Fin A.card ≃ A := A.equivFin.symm
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let isoE : (Fin A.card ⊕ Fin B.card) ≃ (A ⊕ B) := Equiv.sumCongr eA eB
  let Hsub : SimpleGraph (A ⊕ B) := H0.map isoE
  have hHsub_le : ∀ x y : A ⊕ B, Hsub.Adj x y →
      (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet).Adj
        (Sum.map Subtype.val Subtype.val x) (Sum.map Subtype.val Subtype.val y) := by
    intro x y hxy
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := hxy
    have hg := h0span.1 huv
    rcases u with i | j <;> rcases v with i' | j'
    · exact fun heq ↦ hg (eA.injective (Subtype.ext heq))
    · exact hg
    · exact hg
    · exact hg.elim
  obtain ⟨H, hHG, hHcard, hHwalk⟩ := lift_bipartite_spanner (k := 2) hHsub_le
  have hHsub_card : Hsub.edgeSet.ncard ≤ H0.edgeSet.ncard := by
    have hs : Hsub.edgeSet ⊆ Sym2.map isoE '' H0.edgeSet := by
      intro e he; induction e using Sym2.ind with
      | _ x y => obtain ⟨_, u, v, huv, rfl, rfl⟩ := he; exact ⟨s(u, v), huv, rfl⟩
    exact (Set.ncard_le_ncard hs ((Set.toFinite _).image _)).trans
      (Set.ncard_image_le (Set.toFinite _))
  refine ⟨H, hHG, (Nat.cast_le.mpr (hHcard.trans hHsub_card)).trans h0card,
    fun a ha b hb hab ↦ ?_⟩
  rw [isHopSpanner_iff_walk] at h0span
  have hadj : (bipartiteWithClique fun (i : Fin A.card) (j : Fin B.card) ↦
      P (eA i).1 ∈ (S (eB j).1).toSet).Adj
      (Sum.inl (eA.symm ⟨a, ha⟩)) (Sum.inr (eB.symm ⟨b, hb⟩)) := by
    simpa [eA, eB] using hab
  obtain ⟨p1, hp1⟩ := h0span.2 _ _ hadj
  obtain ⟨p2, hp2⟩ := h0span.2 _ _ hadj.symm
  let hom0 : H0 →g Hsub :=
    { toFun := isoE
      map_rel' := fun {u v} huv ↦ ⟨isoE.injective.ne huv.ne, u, v, huv, rfl, rfl⟩ }
  have hw1 := hHwalk (Sum.inl ⟨a, ha⟩) (Sum.inr ⟨b, hb⟩)
    ⟨(p1.map hom0).copy (by change isoE _ = _; simp [isoE])
      (by change isoE _ = _; simp [isoE]), by simpa using hp1⟩
  have hw2 := hHwalk (Sum.inr ⟨b, hb⟩) (Sum.inl ⟨a, ha⟩)
    ⟨(p2.map hom0).copy (by change isoE _ = _; simp [isoE])
      (by change isoE _ = _; simp [isoE]), by simpa using hp2⟩
  exact ⟨hw1, hw2⟩

/-- Pure-real algebraic closing bound combining the star, deep-net, recursive, and biclique
edge budgets into `C * M ^ α * N ^ β`. -/
private lemma halfspace_2hop_combine_budget
    {M N α β C Ar NnetBound subCost recCost bicCost starCost deepCost totCost : ℝ}
    {m n BM Smax : ℕ}
    (hM_pos : 0 < M) (hN_pos : 0 < N) (hAr_pos : 0 < Ar) (hNnet_pos : 0 < NnetBound)
    (hmM : (m : ℝ) ≤ M) (hnN : (n : ℝ) ≤ N) (hBM_le_M : (BM : ℝ) ≤ M)
    (hAr_M : 1 + NnetBound + (Smax : ℝ) ≤ Ar) (hAr_N : 1 + (Smax : ℝ) ≤ Ar)
    (hC_ge_2Ar : 2 * Ar ≤ C / 2)
    (hM_pow : M ≤ M ^ α * N ^ β) (hN_pow : N ≤ M ^ α * N ^ β)
    (hstar : starCost ≤ (m : ℝ))
    (hdeep : deepCost ≤ (n : ℝ) + (m : ℝ) * NnetBound)
    (hrec : recCost ≤ (Smax : ℝ) * subCost)
    (hrec_main : (Smax : ℝ) * subCost ≤ (C / 2) * (M ^ α * N ^ β))
    (hbic : bicCost ≤ (Smax : ℝ) * ((BM : ℝ) + (n : ℝ)))
    (htot : totCost ≤ starCost + deepCost + recCost + bicCost) :
    totCost ≤ C * M ^ α * N ^ β := by
  have hSBM : (Smax : ℝ) * (BM : ℝ) ≤ (Smax : ℝ) * M :=
    mul_le_mul_of_nonneg_left hBM_le_M (Nat.cast_nonneg _)
  have hSn : (Smax : ℝ) * (n : ℝ) ≤ (Smax : ℝ) * N :=
    mul_le_mul_of_nonneg_left hnN (Nat.cast_nonneg _)
  have hmN : (m : ℝ) * NnetBound ≤ M * NnetBound :=
    mul_le_mul_of_nonneg_right hmM hNnet_pos.le
  have h1 : starCost + deepCost + bicCost ≤
      M + (N + NnetBound * M) + ((Smax : ℝ) * M + (Smax : ℝ) * N) := by linarith
  have hAM := mul_le_mul_of_nonneg_right hAr_M hM_pos.le
  have hAN := mul_le_mul_of_nonneg_right hAr_N hN_pos.le
  have h2 : M + (N + NnetBound * M) + ((Smax : ℝ) * M + (Smax : ℝ) * N) ≤ Ar * (M + N) := by
    linarith
  have h3 : M + N ≤ 2 * (M ^ α * N ^ β) := by linarith
  have hpow_nn : 0 ≤ M ^ α * N ^ β := by linarith
  have hadd_main : starCost + deepCost + bicCost ≤ (C / 2) * (M ^ α * N ^ β) :=
    calc starCost + deepCost + bicCost
        ≤ Ar * (M + N) := h1.trans h2
      _ ≤ Ar * (2 * (M ^ α * N ^ β)) := mul_le_mul_of_nonneg_left h3 hAr_pos.le
      _ = (2 * Ar) * (M ^ α * N ^ β) := by ring
      _ ≤ (C / 2) * (M ^ α * N ^ β) := mul_le_mul_of_nonneg_right hC_ge_2Ar hpow_nn
  have hrec_tot : recCost ≤ (C / 2) * (M ^ α * N ^ β) := hrec.trans hrec_main
  linarith

/-- Asymmetric 2-hop spanner theorem for `bipartiteWithClique (fun i j ↦ P i ∈ (S j).toSet)` in
`ℝ^D` (`D ≥ 2`) under parameter upper bounds `1 ≤ M`, `1 ≤ N`, `N ≤ M^2`, `M ≤ N^{⌊D/2⌋}`. -/
private theorem exists_twoHopSpanner_halfspace_asym (D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ) (M N : ℝ),
        1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → M ≤ N ^ (D / 2) →
        (m : ℝ) ≤ M → (n : ℝ) ≤ N →
        ∀ (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D),
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            IsHopSpanner (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet) 2 H ∧
            (H.edgeSet.ncard : ℝ) ≤
              C * M ^ ((2 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε / 2) *
                  N ^ (((D / 2 : ℕ) : ℝ) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε / 2) := by
  classical
  let k : ℕ := D / 2
  have hk : 1 ≤ k := by dsimp only [k]; omega
  let α : ℝ := (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) + ε / 2
  let β : ℝ := (k : ℝ) / (2 * (k : ℝ) - 1) + ε / 2
  obtain ⟨hα_pos, hβ_pos, _, hN_le_pow, hM_le_pow, hr_pow_id⟩ :=
    halfspace_exponent_identities hk hε
  obtain ⟨Ccut, hCcut_pos, hcut⟩ := exists_shallow_cutting D (by omega)
  let K0 : ℕ := Ccut + 6
  obtain ⟨r, hr2, hr_contract⟩ := exists_contraction_r D K0 hD hε
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let Lr : ℕ := Nat.log 2 r + 1
  let Smax : ℕ := K0 * r ^ k * Lr ^ D
  let tnet : ℝ := (r : ℝ) ^ (k + 1)
  have htnet_ge1 : 1 ≤ tnet := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  let NnetBound : ℝ := 8 * tnet * ((D + 1 : ℝ) * Real.log (48 * tnet) + Real.log 8) + 2
  have hNnet_pos : 0 < NnetBound := by
    have h1 : 0 ≤ Real.log (48 * tnet) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    dsimp only [NnetBound]; positivity
  let Ar : ℝ := 2 * NnetBound + (Smax : ℝ) + 6
  have hAr_pos : 0 < Ar := by dsimp only [Ar]; positivity
  let C : ℝ := 8 * Ar + 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
    4 * (4 * (r : ℝ)) ^ (2 * k + 1) + 16
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_ge_1 : 1 ≤ C := by
    have h1 : 0 ≤ 8 * Ar + 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
        4 * (4 * (r : ℝ)) ^ (2 * k + 1) := by positivity
    dsimp only [C]; linarith
  have hC_ge_2Ar : 2 * Ar ≤ C / 2 := by
    have h1 : 0 ≤ 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
        4 * (4 * (r : ℝ)) ^ (2 * k + 1) := by positivity
    dsimp only [C]; linarith
  have hC_ge_2S : 2 * (Smax : ℝ) ≤ C / 2 := by
    have h1 : 0 ≤ 8 * Ar + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) +
        4 * (4 * (r : ℝ)) ^ (2 * k + 1) := by positivity
    dsimp only [C]; linarith
  have hC_ge_base1 : (4 * (r : ℝ) ^ k) ^ 2 + 1 ≤ C := by
    have h1 : 0 ≤ 8 * Ar + 16 * (Smax : ℝ) + 4 * (4 * (r : ℝ)) ^ (2 * k + 1) := by positivity
    have h2 : 0 ≤ (4 * (r : ℝ) ^ k) ^ 2 := by positivity
    dsimp only [C]; linarith
  have hC_ge_base2 : (4 * (r : ℝ)) ^ (2 * k + 1) ≤ C := by
    have h1 : 0 ≤ 8 * Ar + 16 * (Smax : ℝ) + 4 * ((4 * (r : ℝ) ^ k) ^ 2 + 1) := by positivity
    have h2 : 0 ≤ (4 * (r : ℝ)) ^ (2 * k + 1) := by positivity
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, ?_⟩
  have hind : ∀ (BN : ℕ) (m n : ℕ) (M N : ℝ),
      Nat.floor N = BN →
      1 ≤ M → 1 ≤ N → N ≤ M ^ 2 → M ≤ N ^ k →
      (m : ℝ) ≤ M → (n : ℝ) ≤ N →
      ∀ (P : Fin m → (Fin D → ℝ)) (S : Fin n → Halfspace D),
        ∃ H : SimpleGraph (Fin m ⊕ Fin n),
          IsHopSpanner (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet) 2 H ∧
          (H.edgeSet.ncard : ℝ) ≤ C * M ^ α * N ^ β := by
    intro BN
    induction BN using Nat.strong_induction_on with
    | ind BN ih =>
      intro m n M N hBN hM1 hN1 hNM2 hMNk hmM hnN P S
      let G := bipartiteWithClique fun i : Fin m ↦ fun j : Fin n ↦ P i ∈ (S j).toSet
      have hM_pos : 0 < M := by linarith
      have hN_pos : 0 < N := by linarith
      have hpow_ge1 : 1 ≤ M ^ α * N ^ β :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hM1 hα_pos.le)
          (Real.one_le_rpow hN1 hβ_pos.le)
      -- Base case `n = 0`: a star on `Fin m` (`≤ m ≤ M` edges) is a 2-hop spanner of `G`!
      by_cases hn0 : n = 0
      · subst hn0
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · refine ⟨⊥, ?_, by
            simp only [edgeSet_bot, Set.ncard_empty, CharP.cast_eq_zero]
            positivity⟩
          rw [isHopSpanner_iff_walk]
          refine ⟨bot_le, fun x _ _ ↦ ?_⟩
          rcases x with i | j
          · exact Fin.elim0 i
          · exact Fin.elim0 j
        · obtain ⟨Hs, hHs_le, hHs_card, hHs_cov⟩ := exists_star_twoHop_piece hmpos P S
          refine ⟨Hs, ?_, ?_⟩
          · rw [isHopSpanner_iff_walk]
            refine ⟨hHs_le, fun x y hxy ↦ ?_⟩
            rcases x with i | j <;> rcases y with i' | j'
            · exact hHs_cov i i' hxy
            · exact Fin.elim0 j'
            · exact Fin.elim0 j
            · exact Fin.elim0 j
          · have hncR : (Hs.edgeSet.ncard : ℝ) ≤ M := hHs_card.trans hmM
            calc (Hs.edgeSet.ncard : ℝ) ≤ M := hncR
              _ ≤ M ^ α * N ^ β := hM_le_pow M N hM1 hN1 hMNk
              _ ≤ C * (M ^ α * N ^ β) := le_mul_of_one_le_left (by positivity) hC_ge_1
              _ = C * M ^ α * N ^ β := by ring
      -- Base cases: `m = 0`, `M ≤ 4 * r^k`, or `N ≤ 4 * r`.
      by_cases hbase : m = 0 ∨ M ≤ 4 * (r : ℝ) ^ k ∨ N ≤ 4 * (r : ℝ)
      · obtain ⟨H, hHspan, hHcard⟩ :=
        lem_easy_2hop (fun i : Fin m ↦ fun j : Fin n ↦ P i ∈ (S j).toSet)
        refine ⟨H, hHspan, ?_⟩
        have hHcardR : (H.edgeSet.ncard : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) := by
          have h1 : H.edgeSet.ncard ≤ m ^ 2 + n := by simpa using hHcard
          exact_mod_cast h1
        rcases hbase with rfl | hMsmall | hNsmall
        · have : (H.edgeSet.ncard : ℝ) ≤ N := by
            simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              zero_add] at hHcardR
            exact hHcardR.trans hnN
          calc (H.edgeSet.ncard : ℝ) ≤ N := this
            _ ≤ M ^ α * N ^ β := hN_le_pow M N hM1 hN1 hNM2
            _ ≤ C * (M ^ α * N ^ β) := le_mul_of_one_le_left (by positivity) hC_ge_1
            _ = C * M ^ α * N ^ β := by ring
        · have hm2 : (m : ℝ) ^ 2 ≤ (4 * (r : ℝ) ^ k) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hmM.trans hMsmall) 2
          have hbound : (m : ℝ) ^ 2 + (n : ℝ) ≤ C * N := by
            calc (m : ℝ) ^ 2 + (n : ℝ)
                ≤ (4 * (r : ℝ) ^ k) ^ 2 + N := by linarith
              _ ≤ (4 * (r : ℝ) ^ k) ^ 2 * N + N := by
                  have := le_mul_of_one_le_right (by positivity : 0 ≤ (4 * (r : ℝ) ^ k) ^ 2) hN1
                  linarith
              _ = ((4 * (r : ℝ) ^ k) ^ 2 + 1) * N := by ring
              _ ≤ C * N := mul_le_mul_of_nonneg_right hC_ge_base1 hN_pos.le
          calc (H.edgeSet.ncard : ℝ) ≤ C * N := hHcardR.trans hbound
            _ ≤ C * (M ^ α * N ^ β) := mul_le_mul_of_nonneg_left (hN_le_pow M N hM1 hN1 hNM2)
                hC_pos.le
            _ = C * M ^ α * N ^ β := by ring
        · have hM_le : M ≤ (4 * (r : ℝ)) ^ k := hMNk.trans (pow_le_pow_left₀ hN_pos.le hNsmall k)
          have hm2 : (m : ℝ) ^ 2 ≤ (4 * (r : ℝ)) ^ (2 * k) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmM.trans hM_le) 2
            simpa [pow_mul', mul_comm] using this
          have hbound : (m : ℝ) ^ 2 + (n : ℝ) ≤ (4 * (r : ℝ)) ^ (2 * k + 1) := by
            have h4r : (4 : ℝ) ≤ 4 * (r : ℝ) := by
              have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
              linarith
            have h1 : (n : ℝ) ≤ (4 * (r : ℝ)) ^ (2 * k) :=
              (hnN.trans hNsmall).trans (by
                calc 4 * (r : ℝ) = (4 * (r : ℝ)) ^ 1 := (pow_one _).symm
                  _ ≤ (4 * (r : ℝ)) ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega))
            have hmul := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 4 * (r : ℝ) by linarith)
              (pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * (r : ℝ)) (2 * k))
            rw [pow_succ (4 * (r : ℝ)) (2 * k)]; linarith
          calc (H.edgeSet.ncard : ℝ) ≤ (4 * (r : ℝ)) ^ (2 * k + 1) := hHcardR.trans hbound
            _ ≤ C := hC_ge_base2
            _ ≤ C * (M ^ α * N ^ β) := le_mul_of_one_le_right hC_pos.le hpow_ge1
            _ = C * M ^ α * N ^ β := by ring
      -- Recursive case: `1 ≤ m`, `1 ≤ n`, `4 * r^k < M`, `4 * r < N`!
      push Not at hbase
      obtain ⟨hm0, hMbig, hNbig⟩ := hbase
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      -- Piece 0: star on `Fin m` (`≤ m` edges) covering ALL clique edges `(inl i, inl i')` in `≤ 2`
      -- hops!
      obtain ⟨H_star, hHstar_le, hHstar_card, hHstar_cov⟩ := exists_star_twoHop_piece hm1 P S
      -- Step 1: `(1 / tnet)`-net piece `H1` for deep halfspaces!
      let isDeep : Fin n → Prop := fun j ↦
        (m : ℝ) / tnet ≤ (({i : Fin m | P i ∈ (S j).toSet}).ncard : ℝ)
      obtain ⟨H1, hH1_le, hH1_card, hH1_cov⟩ := exists_deep_twoHop_piece hm1 P S htnet_ge1
      -- Step 2: shallow halfspaces `Sshal`.
      let Sshal : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ isDeep j
      by_cases hSshal_empty : Sshal = ∅
      · obtain ⟨Htot, hHtot_span, hHtot_card⟩ := isHopSpanner_list_sup (G := G) (k := 2)
          [H_star, H1] (fun H hH ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
            rcases hH with rfl | rfl <;> assumption)
          (fun u v huv ↦ by
            rcases u with i | j <;> rcases v with i' | j'
            · exact ⟨H_star, List.mem_cons_self, hHstar_cov i i' huv⟩
            · have hd : isDeep j' := by
                by_contra hnot
                have : j' ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hnot⟩
                rw [hSshal_empty] at this; exact Finset.notMem_empty _ this
              exact ⟨H1, by simp, (hH1_cov i j' hd huv).1⟩
            · have hd : isDeep j := by
                by_contra hnot
                have : j ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
                rw [hSshal_empty] at this; exact Finset.notMem_empty _ this
              exact ⟨H1, by simp, (hH1_cov i' j hd huv).2⟩
            · simp [G] at huv)
        refine ⟨Htot, hHtot_span, ?_⟩
        have h1 : (Htot.edgeSet.ncard : ℝ) ≤ (m : ℝ) + ((n : ℝ) + (m : ℝ) * NnetBound) := by
          have hnat : Htot.edgeSet.ncard ≤ H_star.edgeSet.ncard + H1.edgeSet.ncard := by
            simpa using hHtot_card
          have hR : (Htot.edgeSet.ncard : ℝ) ≤
            (H_star.edgeSet.ncard : ℝ) + (H1.edgeSet.ncard : ℝ) := by
            exact_mod_cast hnat
          linarith
        have h2 : (m : ℝ) + ((n : ℝ) + (m : ℝ) * NnetBound) ≤ Ar * (M + N) := by
          have hmN : (m : ℝ) * NnetBound ≤ M * NnetBound :=
            mul_le_mul_of_nonneg_right hmM hNnet_pos.le
          have hAr_M : 1 + NnetBound ≤ Ar := by
            have : 0 ≤ NnetBound + (Smax : ℝ) := by positivity
            dsimp only [Ar]; linarith
          have hAr_N : 1 ≤ Ar := by
            have : 0 ≤ 2 * NnetBound + (Smax : ℝ) := by positivity
            dsimp only [Ar]; linarith
          have hAM := mul_le_mul_of_nonneg_right hAr_M hM_pos.le
          have hAN := le_mul_of_one_le_left hN_pos.le hAr_N
          linarith
        have h3 : M + N ≤ 2 * (M ^ α * N ^ β) := by
          linarith [hM_le_pow M N hM1 hN1 hMNk, hN_le_pow M N hM1 hN1 hNM2]
        calc (Htot.edgeSet.ncard : ℝ) ≤ Ar * (M + N) := h1.trans h2
          _ ≤ Ar * (2 * (M ^ α * N ^ β)) := mul_le_mul_of_nonneg_left h3 hAr_pos.le
          _ = (2 * Ar) * (M ^ α * N ^ β) := by ring
          _ ≤ C * (M ^ α * N ^ β) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = C * M ^ α * N ^ β := by ring
      let ns : ℕ := Sshal.card
      have hns_pos : 1 ≤ ns := Nat.pos_of_ne_zero (Finset.card_ne_zero.mpr
        (Finset.nonempty_iff_ne_empty.mpr hSshal_empty))
      have hns_le : ns ≤ n := by simpa [ns] using Finset.card_le_univ Sshal
      let eS : Fin ns ≃ Sshal := Sshal.equivFin.symm
      let S' : Fin ns → Halfspace D := fun j ↦ S (eS j).1
      -- Step 3: Shallow Cutting Lemma on `(P, S')`!
      obtain ⟨tcut, vSimp, Kconf, htcut_le, hcut_cov, hcut_conf, hcut_nonconf⟩ :=
        hcut hns_pos hr2 P S'
      let Plow : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
        (({j : Fin ns | P i ∈ (S' j).toSet}).ncard : ℝ) ≤ (ns : ℝ) / (r : ℝ)
      let cellOf : (i : Fin m) → i ∈ Plow → Fin tcut := fun i hi ↦
        Classical.choose (hcut_cov i (Finset.mem_filter.mp hi).2)
      let Pcell : Fin tcut → Finset (Fin m) := fun ℓ ↦
        Finset.univ.filter fun i ↦ ∃ hi : i ∈ Plow, cellOf i hi = ℓ
      have hPcell_hull : ∀ (ℓ : Fin tcut) (i : Fin m), i ∈ Pcell ℓ →
          P i ∈ convexHull ℝ (Set.range (vSimp ℓ)) := by
        intro ℓ i hi
        obtain ⟨hiP, rfl⟩ := (Finset.mem_filter.mp hi).2
        exact Classical.choose_spec (hcut_cov i (Finset.mem_filter.mp hiP).2)
      have hPcell_disj : (Set.univ : Set (Fin tcut)).PairwiseDisjoint Pcell := by
        intro ℓ₁ _ ℓ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i h1 h2
        obtain ⟨_, heq1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨_, heq2⟩ := (Finset.mem_filter.mp h2).2
        exact hne (heq1.symm.trans heq2)
      have hPcell_sum : ∑ ℓ : Fin tcut, (Pcell ℓ).card ≤ m := by
        rw [← Finset.card_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦ hPcell_disj (Set.mem_univ _)
          (Set.mem_univ _) hne)]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      -- Step 4: bound `Q := Finset.univ \ Plow` (`|Q| ≤ M / r^k`).
      let Q : Finset (Fin m) := Finset.univ \ Plow
      have hQ_card : (Q.card : ℝ) ≤ M / (r : ℝ) ^ k :=
        deep_points_card_le_of_shallow_halfspaces hns_pos hr_pos hmM P S' fun j ↦
          not_le.mp (Finset.mem_filter.mp (eS j).2).2
      -- Step 5: child bounds & recursive solver (`2`-hop!).
      let M' : ℝ := M / (r : ℝ) ^ k
      let N' : ℝ := N / (r : ℝ)
      have hM'4 : 4 < M' := by dsimp only [M']; rw [lt_div_iff₀ (by positivity)]; linarith
      have hN'4 : 4 < N' := by dsimp only [N']; rw [lt_div_iff₀ hr_pos]; linarith
      have hM'1 : 1 ≤ M' := by linarith
      have hN'1 : 1 ≤ N' := by linarith
      have hM'N'k : M' ≤ N' ^ k := by
        dsimp only [M', N']; rw [div_pow]; exact div_le_div_of_nonneg_right hMNk (by positivity)
      have hBN_lt : Nat.floor N' < BN := by
        have h1 : (Nat.floor N' : ℝ) ≤ N' := Nat.floor_le (by linarith)
        have h2 : N' + 1 < N := by
          dsimp only [N']
          have hr_ge2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          rw [div_add_one hr_pos.ne', div_lt_iff₀ hr_pos]
          have hNr : N ≤ N * ((r : ℝ) - 1) := le_mul_of_one_le_right hN_pos.le (by linarith)
          linarith
        have h4 : Nat.floor N' + 1 ≤ Nat.floor N :=
          Nat.le_floor (by push_cast; linarith : ((Nat.floor N' + 1 : ℕ) : ℝ) ≤ N)
        omega
      let subCost : ℝ := if N' ≤ M' ^ 2 then C * M' ^ α * N' ^ β else 2 * N'
      have hsubCost_nn : 0 ≤ subCost := by dsimp only [subCost]; split_ifs <;> positivity
      have hsolve_sub : ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
          (A.card : ℝ) ≤ M' → (B.card : ℝ) ≤ N' →
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            H ≤ G ∧
            (H.edgeSet.ncard : ℝ) ≤ subCost ∧
            ∀ a ∈ A, ∀ b ∈ B, P a ∈ (S b).toSet →
              (∃ p : H.Walk (Sum.inl a) (Sum.inr b), p.length ≤ 2) ∧
              (∃ p : H.Walk (Sum.inr b) (Sum.inl a), p.length ≤ 2) := by
        intro A B hAM' hBN'
        let eA : Fin A.card ≃ A := A.equivFin.symm
        let eB : Fin B.card ≃ B := B.equivFin.symm
        let PA : Fin A.card → (Fin D → ℝ) := fun i ↦ P (eA i).1
        let SB : Fin B.card → Halfspace D := fun j ↦ S (eB j).1
        have hsub_fin : ∃ H0 : SimpleGraph (Fin A.card ⊕ Fin B.card),
            IsHopSpanner (bipartiteWithClique fun i j ↦ PA i ∈ (SB j).toSet) 2 H0 ∧
            (H0.edgeSet.ncard : ℝ) ≤ subCost := by
          dsimp only [subCost]
          by_cases hcond : N' ≤ M' ^ 2
          · simp only [hcond, ↓reduceIte]
            exact ih (Nat.floor N') hBN_lt A.card B.card M' N' rfl hM'1 hN'1 hcond hM'N'k
              hAM' hBN' PA SB
          · simp only [hcond, ↓reduceIte]
            push Not at hcond
            obtain ⟨H0, h0s, h0c⟩ := lem_easy_2hop (fun i : Fin A.card ↦ fun j : Fin B.card ↦
              PA i ∈ (SB j).toSet)
            refine ⟨H0, h0s, ?_⟩
            have h0cR : (H0.edgeSet.ncard : ℝ) ≤ (A.card : ℝ) ^ 2 + (B.card : ℝ) := by
              have h1 : H0.edgeSet.ncard ≤ A.card ^ 2 + B.card := by simpa using h0c
              exact_mod_cast h1
            have hA2 : (A.card : ℝ) ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hAM' 2
            linarith
        obtain ⟨H0, h0span, h0card⟩ := hsub_fin
        exact lift_twoHop_subproblem P S A B h0span h0card
      -- Step 6: subdivide cells into chunks of size `≤ ⌊M'⌋` & solve each cell.
      let BM : ℕ := Nat.floor M'
      have hBM_pos : 1 ≤ BM := Nat.le_floor (by simpa using hM'1)
      have hBM_ge_half : M' / 2 ≤ (BM : ℝ) := by
        have hlt := Nat.lt_floor_add_one M'; linarith
      have hBM_le : (BM : ℝ) ≤ M' := Nat.floor_le (by linarith)
      have hchunks_cell : ∀ ℓ : Fin tcut,
          ∃ chunks : List (Finset (Fin m)),
            (∀ c ∈ chunks, c ⊆ Pcell ℓ ∧ c.card ≤ BM) ∧
            (∀ i ∈ Pcell ℓ, ∃ c ∈ chunks, i ∈ c) ∧
            chunks.length ≤ (Pcell ℓ).card / BM + 1 :=
        fun ℓ ↦ exists_finset_chunks (Pcell ℓ) hBM_pos
      choose cellChunks hch_sub hch_cov hch_len using hchunks_cell
      let cellConfS : Fin tcut → Finset (Fin n) := fun ℓ ↦ (Kconf ℓ).image fun j ↦ (eS j).1
      have hcellConf_le : ∀ ℓ : Fin tcut, ((cellConfS ℓ).card : ℝ) ≤ N' := fun ℓ ↦ by
        have h1 : ((cellConfS ℓ).card : ℝ) ≤ ((Kconf ℓ).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        have h2 : ((Kconf ℓ).card : ℝ) < (ns : ℝ) / (r : ℝ) := hcut_conf ℓ
        have h3 : (ns : ℝ) / (r : ℝ) ≤ N / (r : ℝ) :=
          div_le_div_of_nonneg_right ((by exact_mod_cast hns_le : (ns : ℝ) ≤ (n : ℝ)).trans hnN)
            hr_pos.le
        exact h1.trans (h2.le.trans h3)
      let cellContainS : Fin tcut → Finset (Fin n) := fun ℓ ↦
        (Finset.univ.filter fun j : Fin ns ↦ j ∉ Kconf ℓ ∧
          ∀ i : Fin m, P i ∈ convexHull ℝ (Set.range (vSimp ℓ)) → P i ∈ (S' j).toSet).image
          fun j ↦ (eS j).1
      have hcell_rec_ex : ∀ ℓ : Fin tcut,
          ∃ (Hrec Hbic : List (SimpleGraph (Fin m ⊕ Fin n))),
            Hrec.length = (cellChunks ℓ).length ∧
            Hbic.length = (cellChunks ℓ).length ∧
            (∀ H ∈ Hrec, H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ subCost) ∧
            (∀ H ∈ Hbic, H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ (BM : ℝ) + (n : ℝ)) ∧
            ∀ i ∈ Pcell ℓ, ∀ j : Fin ns, P i ∈ (S' j).toSet →
              (∃ H ∈ Hrec ++ Hbic,
                (∃ p : H.Walk (Sum.inl i) (Sum.inr (eS j).1), p.length ≤ 2) ∧
                (∃ p : H.Walk (Sum.inr (eS j).1) (Sum.inl i), p.length ≤ 2)) := by
        intro ℓ
        have hpair : ∀ c ∈ cellChunks ℓ,
            ∃ H1 H2 : SimpleGraph (Fin m ⊕ Fin n),
              (H1 ≤ G ∧ (H1.edgeSet.ncard : ℝ) ≤ subCost) ∧
              (H2 ≤ G ∧ (H2.edgeSet.ncard : ℝ) ≤ (BM : ℝ) + (n : ℝ)) ∧
              (∀ i ∈ c, ∀ j : Fin ns, P i ∈ (S' j).toSet →
                (j ∈ Kconf ℓ →
                  (∃ p : H1.Walk (Sum.inl i) (Sum.inr (eS j).1), p.length ≤ 2) ∧
                  (∃ p : H1.Walk (Sum.inr (eS j).1) (Sum.inl i), p.length ≤ 2)) ∧
                (j ∉ Kconf ℓ →
                  (∃ p : H2.Walk (Sum.inl i) (Sum.inr (eS j).1), p.length ≤ 2) ∧
                  (∃ p : H2.Walk (Sum.inr (eS j).1) (Sum.inl i), p.length ≤ 2))) := by
          intro c hc
          have hcM' : (c.card : ℝ) ≤ M' :=
            ((by exact_mod_cast (hch_sub ℓ c hc).2 : (c.card : ℝ) ≤ (BM : ℝ))).trans hBM_le
          obtain ⟨Hr, hHrG, hHrcard, hHrcov⟩ := hsolve_sub c (cellConfS ℓ) hcM' (hcellConf_le ℓ)
          obtain ⟨Hb, hHbG, hHbcard, hHbcov⟩ := exists_biclique_twoHop_piece (G := G) c
            (cellContainS ℓ) (fun _ _ _ _ hne ↦ hne) (fun i hi b hb ↦ by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
              exact (Finset.mem_filter.mp hj).2.2 i (hPcell_hull ℓ i ((hch_sub ℓ c hc).1 hi)))
          refine ⟨Hr, Hb, ⟨hHrG, hHrcard⟩, ⟨hHbG, ?_⟩, fun i hi j hij ↦ ⟨fun hjK ↦ ?_,
            fun hjK ↦ ?_⟩⟩
          · have h1 : (Hb.edgeSet.ncard : ℝ) ≤ (c.card : ℝ) + ((cellContainS ℓ).card : ℝ) := by
              exact_mod_cast hHbcard
            have h2 : (c.card : ℝ) ≤ (BM : ℝ) := by exact_mod_cast (hch_sub ℓ c hc).2
            have h3 : ((cellContainS ℓ).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (by simpa using Finset.card_le_univ (cellContainS ℓ))
            linarith
          · exact hHrcov i hi (eS j).1 (Finset.mem_image_of_mem _ hjK) hij
          · have hmem_cont : (eS j).1 ∈ cellContainS ℓ := by
              refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjK, ?_⟩,
                rfl⟩
              rcases hcut_nonconf ℓ j hjK with hall | hnone
              · exact hall
              · exact (hnone i (hPcell_hull ℓ i ((hch_sub ℓ c hc).1 hi)) hij).elim
            exact hHbcov i hi (eS j).1 hmem_cont
        let Hrec : List (SimpleGraph (Fin m ⊕ Fin n)) :=
          (cellChunks ℓ).attach.map fun ⟨c, hc⟩ ↦ Classical.choose (hpair c hc)
        let Hbic : List (SimpleGraph (Fin m ⊕ Fin n)) :=
          (cellChunks ℓ).attach.map fun ⟨c,
            hc⟩ ↦ Classical.choose (Classical.choose_spec (hpair c hc))
        refine ⟨Hrec, Hbic, (List.length_map _).trans List.length_attach,
          (List.length_map _).trans List.length_attach, ?_, ?_, ?_⟩
        · intro H hH
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hH
          exact (Classical.choose_spec (Classical.choose_spec (hpair c hc))).1
        · intro H hH
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hH
          exact (Classical.choose_spec (Classical.choose_spec (hpair c hc))).2.1
        · intro i hi j hij
          obtain ⟨c, hc, hic⟩ := hch_cov ℓ i hi
          have hsp := (Classical.choose_spec (Classical.choose_spec (hpair c hc))).2.2 i hic j hij
          by_cases hjK : j ∈ Kconf ℓ
          · exact ⟨Classical.choose (hpair c hc), List.mem_append_left _ (List.mem_map.mpr
              ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩), hsp.1 hjK⟩
          · exact ⟨Classical.choose (Classical.choose_spec (hpair c hc)),
              List.mem_append_right _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩),
              hsp.2 hjK⟩
      choose cellHrec cellHbic hcellHrec_len hcellHbic_len hcellHrec_bd hcellHbic_bd hcell_cov
        using hcell_rec_ex
      let BN' : ℕ := Nat.floor N'
      have hBN'_pos : 1 ≤ BN' := Nat.le_floor (by simpa using hN'1)
      have hBN'_le : (BN' : ℝ) ≤ N' := Nat.floor_le (by linarith)
      have hBN'_ge_half : N' / 2 ≤ (BN' : ℝ) := by
        have hlt := Nat.lt_floor_add_one N'; linarith
      obtain ⟨Qchunks, hQch_sub, hQch_cov, hQch_len⟩ := exists_finset_chunks Sshal hBN'_pos
      have hQrec_each : ∀ B ∈ Qchunks,
          ∃ H : SimpleGraph (Fin m ⊕ Fin n),
            H ≤ G ∧ (H.edgeSet.ncard : ℝ) ≤ subCost ∧
            ∀ i ∈ Q, ∀ b ∈ B, P i ∈ (S b).toSet →
              (∃ p : H.Walk (Sum.inl i) (Sum.inr b), p.length ≤ 2) ∧
              (∃ p : H.Walk (Sum.inr b) (Sum.inl i), p.length ≤ 2) := fun B hB ↦
        hsolve_sub Q B hQ_card
          (((by exact_mod_cast (hQch_sub B hB).2 : (B.card : ℝ) ≤ (BN' : ℝ))).trans hBN'_le)
      let HQ : List (SimpleGraph (Fin m ⊕ Fin n)) :=
        Qchunks.attach.map fun ⟨B, hB⟩ ↦ Classical.choose (hQrec_each B hB)
      let allRec : List (SimpleGraph (Fin m ⊕ Fin n)) :=
        ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec) ++ HQ
      let allBic : List (SimpleGraph (Fin m ⊕ Fin n)) :=
        (Finset.univ : Finset (Fin tcut)).toList.flatMap cellHbic
      let Hall : List (SimpleGraph (Fin m ⊕ Fin n)) := H_star :: H1 :: (allRec ++ allBic)
      have hNchunks_le : ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length ≤
          tcut + 2 * r ^ k := by
        have hlen_eq : ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length =
            ∑ ℓ : Fin tcut, (cellChunks ℓ).length := by
          rw [List.length_flatMap]
          have hmap : ((Finset.univ : Finset (Fin tcut)).toList.map fun ℓ ↦ (cellHrec ℓ).length) =
              ((Finset.univ : Finset (Fin tcut)).toList.map fun ℓ ↦ (cellChunks ℓ).length) :=
            List.map_congr_left fun ℓ _ ↦ hcellHrec_len ℓ
          rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [hlen_eq]
        have hsum_div : ∑ ℓ : Fin tcut, (Pcell ℓ).card / BM ≤ 2 * r ^ k := by
          have h1 : (∑ ℓ : Fin tcut, (Pcell ℓ).card / BM) * BM ≤ m := by
            rw [Finset.sum_mul]
            exact (Finset.sum_le_sum fun ℓ _ ↦
              Nat.div_mul_le_self (Pcell ℓ).card BM).trans hPcell_sum
          have h1R : ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (M' / 2) ≤ M := by
            calc ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (M' / 2)
                ≤ ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (BM : ℝ) :=
                  mul_le_mul_of_nonneg_left hBM_ge_half (Nat.cast_nonneg _)
              _ ≤ (m : ℝ) := by exact_mod_cast h1
              _ ≤ M := hmM
          have h2R : ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) ≤ 2 * (r : ℝ) ^ k := by
            refine le_of_mul_le_mul_right ?_ (show 0 < M' / 2 by linarith)
            calc ((∑ ℓ : Fin tcut, (Pcell ℓ).card / BM : ℕ) : ℝ) * (M' / 2) ≤ M := h1R
              _ = (2 * (r : ℝ) ^ k) * (M' / 2) := by
                  dsimp only [M']
                  calc M = M * ((r : ℝ) ^ k / (r : ℝ) ^ k) := by
                          rw [div_self (pow_pos hr_pos k).ne', mul_one]
                    _ = (2 * (r : ℝ) ^ k) * (M / (r : ℝ) ^ k / 2) := by ring
          exact_mod_cast h2R
        calc ∑ ℓ : Fin tcut, (cellChunks ℓ).length
            ≤ ∑ ℓ : Fin tcut, ((Pcell ℓ).card / BM + 1) := Finset.sum_le_sum fun ℓ _ ↦ hch_len ℓ
          _ = (∑ ℓ : Fin tcut, (Pcell ℓ).card / BM) + tcut := by simp [Finset.sum_add_distrib]
          _ ≤ tcut + 2 * r ^ k := by omega
      have hHQ_len : HQ.length ≤ 2 * r + 1 := by
        have h1 : Sshal.card / BN' ≤ 2 * r := by
          have hmul : (Sshal.card / BN') * BN' ≤ n := (Nat.div_mul_le_self _ _).trans hns_le
          have h1R : ((Sshal.card / BN' : ℕ) : ℝ) * (N' / 2) ≤ N := by
            calc ((Sshal.card / BN' : ℕ) : ℝ) * (N' / 2)
                ≤ ((Sshal.card / BN' : ℕ) : ℝ) * (BN' : ℝ) :=
                  mul_le_mul_of_nonneg_left hBN'_ge_half (Nat.cast_nonneg _)
              _ ≤ (n : ℝ) := by exact_mod_cast hmul
              _ ≤ N := hnN
          have h2R : ((Sshal.card / BN' : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
            refine le_of_mul_le_mul_right ?_ (show 0 < N' / 2 by linarith)
            calc ((Sshal.card / BN' : ℕ) : ℝ) * (N' / 2) ≤ N := h1R
              _ = (2 * (r : ℝ)) * (N' / 2) := by
                  dsimp only [N']
                  calc N = N * ((r : ℝ) / (r : ℝ)) := by rw [div_self hr_pos.ne', mul_one]
                    _ = (2 * (r : ℝ)) * (N / (r : ℝ) / 2) := by ring
          exact_mod_cast h2R
        have : HQ.length = Qchunks.length := (List.length_map _).trans List.length_attach
        omega
      have hallRec_len : allRec.length ≤ Smax := by
        have hr_le_rk : r ≤ r ^ k := by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk
        have hLrD : 1 ≤ Lr ^ D := Nat.one_le_pow D Lr (by dsimp only [Lr]; omega)
        have h1 : allRec.length ≤ tcut + 2 * r ^ k + (2 * r + 1) := by
          simp only [allRec, List.length_append]; omega
        have h2 : 2 * r ^ k + (2 * r + 1) ≤ 6 * r ^ k := by
          have : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
          omega
        have h3 : tcut + 6 * r ^ k ≤ Smax := by
          have h6 : 6 * r ^ k ≤ 6 * r ^ k * Lr ^ D := Nat.le_mul_of_pos_right _ hLrD
          have htcut_le' : tcut ≤ Ccut * r ^ k * Lr ^ D := htcut_le
          calc tcut + 6 * r ^ k
              ≤ Ccut * r ^ k * Lr ^ D + 6 * r ^ k * Lr ^ D := Nat.add_le_add htcut_le' h6
            _ = (Ccut + 6) * r ^ k * Lr ^ D := by ring
            _ = Smax := rfl
        exact h1.trans (by rw [add_assoc]; exact (Nat.add_le_add_left h2 tcut).trans h3)
      have hallBic_len : allBic.length ≤ Smax := by
        have heq : allBic.length =
          ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length := by
          simp only [allBic, List.length_flatMap]
          congr 1
          exact List.map_congr_left fun ℓ _ ↦ (hcellHbic_len ℓ).trans (hcellHrec_len ℓ).symm
        rw [heq]
        have : allRec.length = ((Finset.univ : Finset (Fin tcut)).toList.flatMap cellHrec).length +
            HQ.length := List.length_append
        omega
      obtain ⟨Htot, hHtot_span, hHtot_card⟩ := isHopSpanner_list_sup (G := G) (k := 2) Hall
        (fun H hH ↦ by
          rcases List.mem_cons.mp hH with rfl | hH
          · exact hHstar_le
          · rcases List.mem_cons.mp hH with rfl | hH
            · exact hH1_le
            · rcases List.mem_append.mp hH with hr | hb
              · rcases List.mem_append.mp hr with hc | hq
                · obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hc
                  exact (hcellHrec_bd ℓ H hHℓ).1
                · obtain ⟨⟨B, hB⟩, _, rfl⟩ := List.mem_map.mp hq
                  exact (Classical.choose_spec (hQrec_each B hB)).1
              · obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hb
                exact (hcellHbic_bd ℓ H hHℓ).1)
        (fun u v huv ↦ by
          rcases u with i | j <;> rcases v with i' | j'
          · exact ⟨H_star, List.mem_cons_self, hHstar_cov i i' huv⟩
          · by_cases hdj : isDeep j'
            · exact ⟨H1, List.mem_cons_of_mem _ List.mem_cons_self, (hH1_cov i j' hdj huv).1⟩
            · have hj'S : j' ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hdj⟩
              by_cases hiP : i ∈ Plow
              · let ℓ := cellOf i hiP
                have hiℓ : i ∈ Pcell ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP, rfl⟩
                obtain ⟨H, hH, hpath, _⟩ := hcell_cov ℓ i hiℓ (eS.symm ⟨j', hj'S⟩)
                  (by simpa [S'] using (show P i ∈ (S j').toSet from huv))
                have hj'eq : (eS (eS.symm ⟨j', hj'S⟩)).1 = j' := by simp
                rw [hj'eq] at hpath
                refine ⟨H, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_), hpath⟩
                rcases List.mem_append.mp hH with hr | hb
                · exact List.mem_append_left _ (List.mem_append_left _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hr⟩))
                · exact List.mem_append_right _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hb⟩)
              · have hiQ : i ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiP⟩
                obtain ⟨B, hB, hj'B⟩ := hQch_cov j' hj'S
                exact ⟨Classical.choose (hQrec_each B hB),
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_map.mpr
                      ⟨⟨B, hB⟩, List.mem_attach _ _, rfl⟩)))),
                  ((Classical.choose_spec (hQrec_each B hB)).2.2 i hiQ j' hj'B huv).1⟩
          · by_cases hdj : isDeep j
            · exact ⟨H1, List.mem_cons_of_mem _ List.mem_cons_self, (hH1_cov i' j hdj huv).2⟩
            · have hjS : j ∈ Sshal := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdj⟩
              by_cases hiP : i' ∈ Plow
              · let ℓ := cellOf i' hiP
                have hiℓ : i' ∈ Pcell ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hiP, rfl⟩
                obtain ⟨H, hH, _, hpath⟩ := hcell_cov ℓ i' hiℓ (eS.symm ⟨j, hjS⟩)
                  (by simpa [S'] using (show P i' ∈ (S j).toSet from huv))
                have hjeq : (eS (eS.symm ⟨j, hjS⟩)).1 = j := by simp
                rw [hjeq] at hpath
                refine ⟨H, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_), hpath⟩
                rcases List.mem_append.mp hH with hr | hb
                · exact List.mem_append_left _ (List.mem_append_left _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hr⟩))
                · exact List.mem_append_right _
                    (List.mem_flatMap.mpr ⟨ℓ, Finset.mem_toList.mpr (Finset.mem_univ ℓ), hb⟩)
              · have hiQ : i' ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i', hiP⟩
                obtain ⟨B, hB, hjB⟩ := hQch_cov j hjS
                exact ⟨Classical.choose (hQrec_each B hB),
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_map.mpr
                      ⟨⟨B, hB⟩, List.mem_attach _ _, rfl⟩)))),
                  ((Classical.choose_spec (hQrec_each B hB)).2.2 i' hiQ j hjB huv).2⟩
          · simp [G] at huv)
      refine ⟨Htot, hHtot_span, ?_⟩
      have hlist_bound : ∀ (L : List (SimpleGraph (Fin m ⊕ Fin n))) (B : ℝ),
          (∀ H ∈ L, (H.edgeSet.ncard : ℝ) ≤ B) →
          ((L.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤ (L.length : ℝ) * B := by
        intro L B hLB
        induction L with
        | nil => simp
        | cons A rest ihL =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
          have hA := hLB A List.mem_cons_self
          have hr := ihL fun H hH ↦ hLB H (List.mem_cons_of_mem A hH)
          linarith
      have hrec_sum : ((allRec.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤ (Smax : ℝ) * subCost := by
        have h1 := hlist_bound allRec subCost fun H hH ↦ by
          rcases List.mem_append.mp hH with hc | hq
          · obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hc; exact (hcellHrec_bd ℓ H hHℓ).2
          · obtain ⟨⟨B, hB⟩, _, rfl⟩ := List.mem_map.mp hq
            exact (Classical.choose_spec (hQrec_each B hB)).2.1
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hallRec_len) hsubCost_nn)
      have hbic_sum : ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ) ≤
          (Smax : ℝ) * ((BM : ℝ) + (n : ℝ)) := by
        have h1 := hlist_bound allBic ((BM : ℝ) + (n : ℝ)) fun H hH ↦ by
          obtain ⟨ℓ, _, hHℓ⟩ := List.mem_flatMap.mp hH; exact (hcellHbic_bd ℓ H hHℓ).2
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hallBic_len) (by positivity))
      have hrec_main : (Smax : ℝ) * subCost ≤ (C / 2) * (M ^ α * N ^ β) := by
        dsimp only [subCost]
        split_ifs with hcond
        · have hpow_ratio : M' ^ α * N' ^ β =
              ((r : ℝ) ^ k) ^ (-α) * (r : ℝ) ^ (-β) * (M ^ α * N ^ β) := by
            dsimp only [M', N']
            rw [Real.div_rpow hM_pos.le (by positivity), Real.div_rpow hN_pos.le hr_pos.le,
              Real.rpow_neg (by positivity), Real.rpow_neg hr_pos.le]
            ring
          have hfactor : (Smax : ℝ) * (((r : ℝ) ^ k) ^ (-α) * (r : ℝ) ^ (-β)) ≤ 1 / 2 := by
            rw [hr_pow_id (r : ℝ) hr_pos]
            have hSmaxR : (Smax : ℝ) = ((K0 : ℝ) * (Lr : ℝ) ^ D) * (r : ℝ) ^ (k : ℝ) := by
              dsimp only [Smax]; rw [Real.rpow_natCast]; push_cast; ring
            rw [hSmaxR, mul_assoc, ← Real.rpow_add hr_pos]
            have hexp : (k : ℝ) + (-((k : ℝ) + 1) * ε / 2 - (k : ℝ)) =
                -((((D / 2 : ℕ) : ℝ) + 1) * ε / 2) := by dsimp only [k]; ring
            rw [hexp]
            exact hr_contract
          calc (Smax : ℝ) * (C * M' ^ α * N' ^ β)
              = C * ((Smax : ℝ) * (((r : ℝ) ^ k) ^ (-α) * (r : ℝ) ^ (-β))) * (M ^ α * N ^ β) := by
                rw [mul_assoc C, hpow_ratio]; ring
            _ ≤ C * (1 / 2) * (M ^ α * N ^ β) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hC_pos.le)
                  (by positivity)
            _ = (C / 2) * (M ^ α * N ^ β) := by ring
        · have hN'le : N' ≤ N := div_le_self hN_pos.le (by exact_mod_cast (by omega : 1 ≤ r))
          have hC2_nn : (0 : ℝ) ≤ C / 2 := by linarith
          calc (Smax : ℝ) * (2 * N') = (2 * (Smax : ℝ)) * N' := by ring
            _ ≤ (2 * (Smax : ℝ)) * N := mul_le_mul_of_nonneg_left hN'le (by positivity)
            _ ≤ (C / 2) * (M ^ α * N ^ β) :=
                mul_le_mul hC_ge_2S (hN_le_pow M N hM1 hN1 hNM2) hN_pos.le hC2_nn
      have htot_sum : (Htot.edgeSet.ncard : ℝ) ≤
          (H_star.edgeSet.ncard : ℝ) + (H1.edgeSet.ncard : ℝ) +
          ((allRec.map fun H ↦ H.edgeSet.ncard).sum : ℝ) +
          ((allBic.map fun H ↦ H.edgeSet.ncard).sum : ℝ) := by
        have hnat : Htot.edgeSet.ncard ≤ H_star.edgeSet.ncard + H1.edgeSet.ncard +
            (allRec.map fun H ↦ H.edgeSet.ncard).sum +
            (allBic.map fun H ↦ H.edgeSet.ncard).sum := by
          dsimp only [Hall] at hHtot_card
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_append, List.sum_append] at hHtot_card
          omega
        have hR : (Htot.edgeSet.ncard : ℝ) ≤
            ((H_star.edgeSet.ncard + H1.edgeSet.ncard +
              (allRec.map fun H ↦ H.edgeSet.ncard).sum +
              (allBic.map fun H ↦ H.edgeSet.ncard).sum : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa only [Nat.cast_add, Nat.cast_list_sum, List.map_map, Function.comp_def] using hR
      have hBM_le_M : (BM : ℝ) ≤ M := hBM_le.trans <| div_le_self hM_pos.le
        (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r)))
      have hAr_M : 1 + NnetBound + (Smax : ℝ) ≤ Ar := by
        have : 0 ≤ NnetBound := hNnet_pos.le
        dsimp only [Ar]; linarith
      have hAr_N : 1 + (Smax : ℝ) ≤ Ar := by
        have : 0 ≤ 2 * NnetBound := by positivity
        dsimp only [Ar]; linarith
      exact halfspace_2hop_combine_budget hM_pos hN_pos hAr_pos hNnet_pos hmM hnN hBM_le_M
        hAr_M hAr_N hC_ge_2Ar (hM_le_pow M N hM1 hN1 hMNk) (hN_le_pow M N hM1 hN1 hNM2)
        hHstar_card hH1_card hrec_sum hrec_main hbic_sum htot_sum
  exact fun m n M N hM1 hN1 hNM2 hMNk hmM hnN P S ↦
    hind (Nat.floor N) m n M N rfl hM1 hN1 hNM2 hMNk hmM hnN P S

/-- **Theorem 3.4** (`thm:2hop:halfspace`, `main.tex:632-636`): for every dimension `D ≥ 2` and
every `ε > 0`, there exists `C > 0` such that the graph
`G = (P ∪ S, {(p, s) : p ∈ s} ∪ (P × P))` of `n` points `P` and `n` halfspaces `S` in `ℝ^D`
admits a 2-hop spanner with at most
`C * n ^ ((3 * ⌊D/2⌋ - 2) / (2 * ⌊D/2⌋ - 1) + ε)` edges. -/
theorem thm_2hop_halfspace (D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (P : Fin n → (Fin D → ℝ)) (S : Fin n → Halfspace D),
      ∃ H : SimpleGraph (Fin n ⊕ Fin n),
        IsHopSpanner (bipartiteWithClique fun i j ↦ P i ∈ (S j).toSet) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((3 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε) := by
  obtain ⟨C, hC, hasym⟩ := exists_twoHopSpanner_halfspace_asym D hD hε
  refine ⟨C, hC, fun n P S ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⊥, ?_, ?_⟩
    · rw [isHopSpanner_iff_walk]
      refine ⟨bot_le, fun x _ _ ↦ ?_⟩
      rcases x with i | j
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    · simp only [edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
      positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hnk : (n : ℝ) ≤ (n : ℝ) ^ (D / 2) := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ (D / 2) := pow_le_pow_right₀ hn1 (by omega)
    obtain ⟨H, hHspan, hHcard⟩ := hasym n n (n : ℝ) (n : ℝ) hn1 hn1 hn2 hnk le_rfl le_rfl P S
    refine ⟨H, hHspan, ?_⟩
    have hadd := (halfspace_exponent_identities (k := D / 2) (by omega) hε).2.2.1
    rw [mul_assoc, ← Real.rpow_add (by positivity), hadd] at hHcard
    exact hHcard

/-! ### 4. Paraboloid Lifting for Euclidean Balls & Corollary 2.7 (`main.tex:564`) -/

/-- Lifting a Euclidean ball `B = (x, r)` in `ℝ^d` to a point `(x_0, ..., x_{d-1}, r, ‖x‖^2 - r^2)`
in `ℝ^{d + 2}`. -/
@[expose] noncomputable def ballLiftPoint {d : ℕ} (B : EuclideanBall d) : Fin (d + 2) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ)
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin d ↦ B.center i) B.radius)
    ((∑ i : Fin d, B.center i ^ 2) - B.radius ^ 2)

/-- Lifting a Euclidean ball `B = (a, b)` in `ℝ^d` to a halfspace in `ℝ^{d + 2}` with normal
`(-2 a_0, ..., -2 a_{d-1}, -2 b, 1)` and offset `b^2 - ‖a‖^2`. -/
@[expose] noncomputable def ballLiftHalfspace {d : ℕ} (B : EuclideanBall d) : Halfspace (d +
  2) where
  normal := Fin.snoc (α := fun _ ↦ ℝ)
    (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin d ↦ -2 * B.center i) (-2 * B.radius)) 1
  offset := B.radius ^ 2 - ∑ i : Fin d, B.center i ^ 2
  normal_ne_zero := fun h0 ↦ by
    have h1 := congrFun h0 (Fin.last (d + 1))
    simp only [Fin.snoc_last, Pi.zero_apply, one_ne_zero] at h1

/-- Two Euclidean balls in `ℝ^d` intersect iff the lifted point lies in the lifted halfspace. -/
lemma ballLiftPoint_mem_ballLiftHalfspace_iff {d : ℕ} (B₁ B₂ : EuclideanBall d) :
    ballLiftPoint B₁ ∈ (ballLiftHalfspace B₂).toSet ↔ (B₁.toSet ∩ B₂.toSet).Nonempty := by
  have hdot : ∑ k : Fin (d + 2), (ballLiftHalfspace B₂).normal k * ballLiftPoint B₁ k =
      (∑ i : Fin d, (B₁.center i - B₂.center i) ^ 2) - (B₁.radius + B₂.radius) ^ 2 +
        (B₂.radius ^ 2 - ∑ i : Fin d, B₂.center i ^ 2) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [ballLiftHalfspace, ballLiftPoint, Fin.snoc_castSucc, Fin.snoc_last]
    have hsum : ∑ i : Fin d, (-2 * B₂.center i) * B₁.center i + ∑ i : Fin d, B₁.center i ^ 2 +
        ∑ i : Fin d, B₂.center i ^ 2 = ∑ i : Fin d, (B₁.center i - B₂.center i) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hdist_sq : dist B₁.center B₂.center ^ 2 = ∑ i : Fin d, (B₁.center i - B₂.center i) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.dist_eq, sq_abs]
  have hmem_iff : ballLiftPoint B₁ ∈ (ballLiftHalfspace B₂).toSet ↔
      dist B₁.center B₂.center ≤ B₁.radius + B₂.radius := by
    change ∑ k : Fin (d + 2), (ballLiftHalfspace B₂).normal k * ballLiftPoint B₁ k ≤
        (ballLiftHalfspace B₂).offset ↔ _
    rw [hdot]
    simp only [ballLiftHalfspace]
    have hsum_nn : 0 ≤ B₁.radius + B₂.radius := add_nonneg B₁.radius_nonneg B₂.radius_nonneg
    constructor
    · intro h
      have hsq : dist B₁.center B₂.center ^ 2 ≤ (B₁.radius + B₂.radius) ^ 2 := by linarith
      nlinarith [dist_nonneg (x := B₁.center) (y := B₂.center)]
    · intro h
      have hsq : dist B₁.center B₂.center ^ 2 ≤ (B₁.radius + B₂.radius) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg h 2
      linarith
  rw [hmem_iff]
  constructor
  · intro hle
    by_cases hsum0 : B₁.radius + B₂.radius = 0
    · have hr1 : B₁.radius = 0 := by linarith [B₁.radius_nonneg, B₂.radius_nonneg]
      have hr2 : B₂.radius = 0 := by linarith [B₁.radius_nonneg, B₂.radius_nonneg]
      have hdist0 : dist B₁.center B₂.center = 0 := le_antisymm (by linarith) dist_nonneg
      have hceq : B₁.center = B₂.center := dist_eq_zero.mp hdist0
      exact ⟨B₁.center, by simp [EuclideanBall.mem_toSet, hr1], by simp [EuclideanBall.mem_toSet,
        hceq, hr2]⟩
    · have hsum_pos : 0 < B₁.radius + B₂.radius :=
        lt_of_le_of_ne (add_nonneg B₁.radius_nonneg B₂.radius_nonneg) (Ne.symm hsum0)
      let θ : ℝ := B₁.radius / (B₁.radius + B₂.radius)
      have hθ0 : 0 ≤ θ := div_nonneg B₁.radius_nonneg hsum_pos.le
      have h1mθ : 1 - θ = B₂.radius / (B₁.radius + B₂.radius) := by
        dsimp only [θ]; field_simp [hsum_pos.ne']; ring
      let z : EuclideanSpace ℝ (Fin d) := (1 - θ) • B₁.center + θ • B₂.center
      refine ⟨z, ?_, ?_⟩
      · simp only [EuclideanBall.mem_toSet]
        have hsub : z - B₁.center = θ • (B₂.center - B₁.center) := by
          dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hθ0, ← dist_eq_norm,
          _root_.dist_comm]
        calc θ * dist B₁.center B₂.center
            ≤ θ * (B₁.radius + B₂.radius) := mul_le_mul_of_nonneg_left hle hθ0
          _ = B₁.radius := div_mul_cancel₀ _ hsum_pos.ne'
      · simp only [EuclideanBall.mem_toSet]
        have hsub : z - B₂.center = (1 - θ) • (B₁.center - B₂.center) := by
          dsimp only [z]
          rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
          abel
        have h1mθ_nn : 0 ≤ 1 - θ := by rw [h1mθ]; exact div_nonneg B₂.radius_nonneg hsum_pos.le
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg h1mθ_nn, ← dist_eq_norm]
        calc (1 - θ) * dist B₁.center B₂.center
            ≤ (1 - θ) * (B₁.radius + B₂.radius) := mul_le_mul_of_nonneg_left hle h1mθ_nn
          _ = B₂.radius := by rw [h1mθ]; exact div_mul_cancel₀ _ hsum_pos.ne'
  · rintro ⟨z, hz1, hz2⟩
    have h1 : dist z B₁.center ≤ B₁.radius := Metric.mem_closedBall.mp hz1
    have h2 : dist z B₂.center ≤ B₂.radius := Metric.mem_closedBall.mp hz2
    calc dist B₁.center B₂.center ≤ dist B₁.center z + dist z B₂.center := dist_triangle _ _ _
      _ = dist z B₁.center + dist z B₂.center := by rw [_root_.dist_comm]
      _ ≤ B₁.radius + B₂.radius := add_le_add h1 h2

/-- **Corollary 2.7** (`cor:3hop:ball`, `main.tex:564-568`): every bipartite intersection graph
between `n` red balls and `n` blue balls in `ℝ^d` admits a 3-hop spanner with
`O^*(n^{(3⌊d/2⌋ + 1) / (2⌊d/2⌋ + 1)})` edges. -/
theorem cor_3hop_ball (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R B : Fin n → EuclideanBall d),
      ∃ H : SimpleGraph (Fin n ⊕ Fin n),
        IsHopSpanner (bipartiteIntersectionGraph (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet))
          3 H ∧
        (H.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((3 * ((d / 2 : ℕ) : ℝ) + 1) / (2 * ((d / 2 : ℕ) : ℝ) + 1) + ε) := by
  obtain ⟨C, hC, hthm⟩ := thm_3hop_halfspace (d + 2) (by omega) hε
  refine ⟨C, hC, fun n R B ↦ ?_⟩
  obtain ⟨H, hHspan, hHcard⟩ :=
    hthm n (fun i ↦ ballLiftPoint (R i)) (fun j ↦ ballLiftHalfspace (B j))
  have hGeq : (bipartiteGraph fun i j ↦ ballLiftPoint (R i) ∈ (ballLiftHalfspace (B j)).toSet) =
      bipartiteIntersectionGraph (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet) := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j'
    · rfl
    · exact ballLiftPoint_mem_ballLiftHalfspace_iff (R i) (B j')
    · exact ballLiftPoint_mem_ballLiftHalfspace_iff (R i') (B j)
    · rfl
  rw [hGeq] at hHspan
  have hdiv : ((d + 2) / 2 : ℕ) = d / 2 + 1 := by omega
  have hexp : (3 * (((d + 2) / 2 : ℕ) : ℝ) - 2) / (2 * (((d + 2) / 2 : ℕ) : ℝ) - 1) + ε =
      (3 * ((d / 2 : ℕ) : ℝ) + 1) / (2 * ((d / 2 : ℕ) : ℝ) + 1) + ε := by
    rw [hdiv]; push_cast; ring
  rw [hexp] at hHcard
  exact ⟨H, hHspan, hHcard⟩

/-- Explicit specialization of `cor_3hop_ball` to `d = 3` (`O^*(n^{4/3})`) and `d ∈ {4, 5}`
(`O^*(n^{7/5})`), matching `main.tex:567`. -/
theorem cor_3hop_ball_d3 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R B : Fin n → EuclideanBall 3),
      ∃ H : SimpleGraph (Fin n ⊕ Fin n),
        IsHopSpanner (bipartiteIntersectionGraph (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet))
          3 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3 + ε) := by
  have heq : (3 * ((3 / 2 : ℕ) : ℝ) + 1) / (2 * ((3 / 2 : ℕ) : ℝ) + 1) + ε = (4 : ℝ) / 3 + ε := by
    norm_num
  rw [← heq]
  exact cor_3hop_ball 3 hε

theorem cor_3hop_ball_d45 {d : ℕ} (hd : d = 4 ∨ d = 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (R B : Fin n → EuclideanBall d),
      ∃ H : SimpleGraph (Fin n ⊕ Fin n),
        IsHopSpanner (bipartiteIntersectionGraph (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet))
          3 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((7 : ℝ) / 5 + ε) := by
  rcases hd with rfl | rfl
  · have heq : (3 * ((4 / 2 : ℕ) : ℝ) + 1) / (2 * ((4 / 2 : ℕ) : ℝ) + 1) + ε =
        (7 : ℝ) / 5 + ε := by norm_num
    rw [← heq]
    exact cor_3hop_ball 4 hε
  · have heq : (3 * ((5 / 2 : ℕ) : ℝ) + 1) / (2 * ((5 / 2 : ℕ) : ℝ) + 1) + ε =
        (7 : ℝ) / 5 + ε := by norm_num
    rw [← heq]
    exact cor_3hop_ball 5 hε


/-! ### 6. Theorem 3.8 & Corollary 3.9: Fat Halfspace Objects & Balls (`main.tex:725-743`) -/

/-- **Theorem 3.8** (`thm:2hop:fat:halfspace`, `main.tex:725-730`): for every `d`, fatness
constant `c`, lifting dimension `D ≥ 2`, and `ε > 0`, there exists `C > 0` such that any `c`-fat
family `V` of `n` objects in `ℝ^d` whose intersection relation is realized by points `p(v) ∈ ℝ^D`
and halfspaces `S(v) ⊆ ℝ^D` admits a 2-hop spanner with at most
`C * n ^ ((3 * ⌊D/2⌋ - 2) / (2 * ⌊D/2⌋ - 1) + ε)` edges. -/
theorem thm_2hop_fat_halfspace (d c D : ℕ) (hD : 2 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (V : Fin n → Set (EuclideanSpace ℝ (Fin d)))
      (p : Fin n → (Fin D → ℝ)) (S : Fin n → Halfspace D),
      IsFatFamily c (Set.range V) →
      (∀ u v : Fin n, (V u ∩ V v).Nonempty ↔ p u ∈ (S v).toSet) →
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph V) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((3 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε) := by
  classical
  let β : ℝ := (3 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) + ε
  have hβ_gt1 : 1 < β := by
    have hk1 : (1 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ D / 2 by omega)
    have hden : 0 < 2 * ((D / 2 : ℕ) : ℝ) - 1 := by linarith
    have hge1 : 1 ≤ (3 * ((D / 2 : ℕ) : ℝ) - 2) / (2 * ((D / 2 : ℕ) : ℝ) - 1) := by
      rw [one_le_div hden]; linarith
    dsimp only [β]; linarith
  obtain ⟨A, hA, hasym⟩ := exists_twoHopSpanner_halfspace_asym D hD hε
  obtain ⟨C, hC, hfat_red⟩ := fat_objects_twoHopSpanner_of_superlinear d c hβ_gt1 hA
  refine ⟨C, hC, fun n V p S hfat hreal ↦ hfat_red n V hfat fun U W _ ↦ ?_⟩
  let N : ℕ := U.card + W.card
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨⊥, ?_, by
      simp only [edgeSet_bot, Set.ncard_empty, CharP.cast_eq_zero, Nat.cast_add]
      positivity⟩
    rw [isHopSpanner_iff_walk]
    refine ⟨bot_le, fun x _ _ ↦ ?_⟩
    rcases x with ⟨u, hu⟩ | ⟨w, hw⟩
    · exact (hU0 ▸ hu |> Finset.notMem_empty _).elim
    · exact (hW0 ▸ hw |> Finset.notMem_empty _).elim
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hNk : (N : ℝ) ≤ (N : ℝ) ^ (D / 2) := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ (D / 2) := pow_le_pow_right₀ hN1 (by omega)
    let eU : Fin U.card ≃ U := U.equivFin.symm
    let eW : Fin W.card ≃ W := W.equivFin.symm
    obtain ⟨H0, h0span, h0card⟩ := hasym U.card W.card (N : ℝ) (N : ℝ) hN1 hN1 hN2 hNk
      (by exact_mod_cast (show U.card ≤ N by omega))
      (by exact_mod_cast (show W.card ≤ N by omega))
      (fun i ↦ p (eU i).1) (fun j ↦ S (eW j).1)
    let iso : (bipartiteWithClique fun i : Fin U.card ↦ fun j : Fin W.card ↦
          p (eU i).1 ∈ (S (eW j).1).toSet) ≃g
        (bipartiteWithClique fun (u : U) (w : W) ↦ (V u.1 ∩ V w.1).Nonempty) :=
      { toEquiv := Equiv.sumCongr eU eW
        map_rel_iff' := by
          intro x y
          rcases x with i | j <;> rcases y with i' | j'
          · simp
          · simpa using hreal (eU i).1 (eW j').1
          · simpa using hreal (eU i').1 (eW j).1
          · simp }
    obtain ⟨H, hHspan, hHcard⟩ := isHopSpanner_map_iso iso h0span
    refine ⟨H, hHspan, ?_⟩
    rw [hHcard]
    have hadd := (halfspace_exponent_identities (k := D / 2) (by omega) hε).2.2.1
    rw [mul_assoc, ← Real.rpow_add (by positivity), hadd] at h0card
    exact h0card

/-- **Corollary 3.9** (`cor:2hop:ball`, `main.tex:736-740`): for every dimension `d` and every
`ε > 0`, there exists `C > 0` such that the intersection graph of any `n` Euclidean balls in
`ℝ^d` admits a 2-hop spanner with at most
`C * n ^ ((3 * ⌊d/2⌋ + 1) / (2 * ⌊d/2⌋ + 1) + ε)` edges. -/
theorem cor_2hop_ball (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : Fin n → EuclideanBall d),
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph fun i ↦ (B i).toSet) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤
          C * (n : ℝ) ^ ((3 * ((d / 2 : ℕ) : ℝ) + 1) / (2 * ((d / 2 : ℕ) : ℝ) + 1) + ε) := by
  obtain ⟨c, hfat_all⟩ := isFatFamily_euclideanBalls d
  obtain ⟨C, hC, hthm⟩ := thm_2hop_fat_halfspace d c (d + 2) (by omega) hε
  refine ⟨C, hC, fun n B ↦ ?_⟩
  have hfat_B : IsFatFamily c (Set.range fun i : Fin n ↦ (B i).toSet) :=
    ⟨fun s ⟨i, hi⟩ ↦ hfat_all.1 s ⟨B i, hi⟩, fun a ℓ hℓ ↦ by
      obtain ⟨Q, hQcard, hQhit⟩ := hfat_all.2 a ℓ hℓ
      exact ⟨Q, hQcard, fun s ⟨i, hi⟩ ↦ hQhit s ⟨B i, hi⟩⟩⟩
  obtain ⟨H, hHspan, hHcard⟩ := hthm n (fun i ↦ (B i).toSet)
    (fun i ↦ ballLiftPoint (B i)) (fun j ↦ ballLiftHalfspace (B j))
    hfat_B (fun u v ↦ (ballLiftPoint_mem_ballLiftHalfspace_iff (B u) (B v)).symm)
  have hdiv : ((d + 2) / 2 : ℕ) = d / 2 + 1 := by omega
  have hexp : (3 * (((d + 2) / 2 : ℕ) : ℝ) - 2) / (2 * (((d + 2) / 2 : ℕ) : ℝ) - 1) + ε =
      (3 * ((d / 2 : ℕ) : ℝ) + 1) / (2 * ((d / 2 : ℕ) : ℝ) + 1) + ε := by
    rw [hdiv]; push_cast; ring
  rw [hexp] at hHcard
  exact ⟨H, hHspan, hHcard⟩

/-- Explicit specializations of `cor_2hop_ball` to `d = 3` (`O^*(n^{4/3})`) and `d ∈ {4, 5}`
(`O^*(n^{7/5})`), matching `main.tex:739`. -/
theorem cor_2hop_ball_d3 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : Fin n → EuclideanBall 3),
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph fun i ↦ (B i).toSet) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 3 + ε) := by
  have heq : (3 * ((3 / 2 : ℕ) : ℝ) + 1) / (2 * ((3 / 2 : ℕ) : ℝ) + 1) + ε = (4 : ℝ) / 3 + ε := by
    norm_num
  rw [← heq]
  exact cor_2hop_ball 3 hε

theorem cor_2hop_ball_d45 {d : ℕ} (hd : d = 4 ∨ d = 5) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (B : Fin n → EuclideanBall d),
      ∃ H : SimpleGraph (Fin n),
        IsHopSpanner (intersectionGraph fun i ↦ (B i).toSet) 2 H ∧
        (H.edgeSet.ncard : ℝ) ≤ C * (n : ℝ) ^ ((7 : ℝ) / 5 + ε) := by
  rcases hd with rfl | rfl
  · have heq : (3 * ((4 / 2 : ℕ) : ℝ) + 1) / (2 * ((4 / 2 : ℕ) : ℝ) + 1) + ε =
        (7 : ℝ) / 5 + ε := by norm_num
    rw [← heq]
    exact cor_2hop_ball 4 hε
  · have heq : (3 * ((5 / 2 : ℕ) : ℝ) + 1) / (2 * ((5 / 2 : ℕ) : ℝ) + 1) + ε =
        (7 : ℝ) / 5 + ε := by norm_num
    rw [← heq]
    exact cor_2hop_ball 5 hε

end Papers.arxiv_2504_05861
