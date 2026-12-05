module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Luan Nguyen, Hoa T. Vu, "Fast and
   Simple Densest Subgraph with Predictions", arXiv:2505.12600,
   https://arxiv.org/abs/2505.12600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12600.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undirected Densest Subgraph with Predictions (`arXiv:2505.12600`, Section 2.1 & Figure 1)

This module formalizes Section 2.1 and the bipartite pitfall example (Section 1, Figure 1) of
Thai Bui, Luan Nguyen, and Hoa T. Vu, *"Fast and Simple Densest Subgraph with Predictions"*
(`arXiv:2505.12600`):

* **Proposition 1** (`prop:size-of-S-bar`, `main.tex:315-325`): `prop_size_of_s_bar`.
* **Algorithm 1 & Theorem 1** (`alg:1`, `theorem:greedy-alg-for-simple-variant-of-dsp`,
  `main.tex:201-208,250-259,330-359`): `algorithm1_edge_count_lower`,
  `algorithm1_density_lower_sharp`, `algorithm1_density_lower`, and
  `theorem_undirected_densest_subgraph`.
* **Complete Bipartite Pitfall & Figure 1** (`fig:1`, `main.tex:164-192`):
  `completeBipartiteGraph`, `completeBipartite_right_density_zero`,
  `completeBipartite_univ_isDensest`, `figure1_pitfall_K25`, and a strictly nontrivial
  joint non-vacuity witness `theorem1_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset

section Section21

variable {V : Type*}

/-- **Proposition 1** (`prop:size-of-S-bar`, `main.tex:315-325`): letting `H*₁ = H* \ S`,
`|E(H*₁)| ≤ ε |E(H*)|`. -/
theorem prop_size_of_s_bar [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H_opt S : Finset V} {ε : ℝ}
    (hopt : IsDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ)) :
    (inducedEdgeCount G (H_opt \ S) : ℝ) ≤ ε * (inducedEdgeCount G H_opt : ℝ) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have hmiss : (#(H_opt \ S) : ℝ) ≤ ε * (#H_opt : ℝ) := card_sdiff_le_of_recall hrecall
  rcases (H_opt \ S).eq_empty_or_nonempty with hEmpty | hne
  · rw [hEmpty, inducedEdgeCount_empty, Nat.cast_zero]
    positivity
  · have hdens := hopt.le_of_nonempty (H_opt \ S) hne
    have hH_pos : (0 : ℝ) < (#H_opt : ℝ) := Nat.cast_pos.mpr hopt.nonempty.card_pos
    have h1_pos : (0 : ℝ) < (#(H_opt \ S) : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hmul : (inducedEdgeCount G (H_opt \ S) : ℝ) ≤
        ((inducedEdgeCount G H_opt : ℝ) / (#H_opt : ℝ)) * (#(H_opt \ S) : ℝ) := by
      rw [subgraphDensity_eq_div, subgraphDensity_eq_div, div_le_iff₀ h1_pos] at hdens
      exact hdens
    calc
      (inducedEdgeCount G (H_opt \ S) : ℝ)
          ≤ ((inducedEdgeCount G H_opt : ℝ) / (#H_opt : ℝ)) * (#(H_opt \ S) : ℝ) := hmul
      _ ≤ ((inducedEdgeCount G H_opt : ℝ) / (#H_opt : ℝ)) * (ε * (#H_opt : ℝ)) :=
        mul_le_mul_of_nonneg_left hmiss (div_nonneg (Nat.cast_nonneg _) hH_pos.le)
      _ = ε * (inducedEdgeCount G H_opt : ℝ) := by field_simp [hH_pos.ne']

/-- **Edge-count lower bound of Algorithm 1** (`main.tex:338-344`): if `U` is a top-`k` subset of
`V \ S` under `undirectedScore G S` with `k = ⌊(ε / (1 - ε)) * |S|⌋₊`, then
`|E(S ∪ U)| ≥ (1 - ε) |E(H*)|`. -/
theorem algorithm1_edge_count_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
      (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U) :
    (1 - ε) * (inducedEdgeCount G H_opt : ℝ) ≤ (inducedEdgeCount G (S ∪ U) : ℝ) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have hprop := prop_size_of_s_bar G hopt hrecall
  -- Step 1: Decompose E(H*) across H* ∩ S and H* \ S.
  have hdisjH : Disjoint (H_opt ∩ S) (H_opt \ S) := (disjoint_sdiff_inter H_opt S).symm
  have hunionH : (H_opt ∩ S) ∪ (H_opt \ S) = H_opt := by
    rw [union_comm]
    exact sdiff_union_inter H_opt S
  have hdecompH : inducedEdgeCount G H_opt =
      inducedEdgeCount G (H_opt ∩ S) + inducedEdgeCount G (H_opt \ S) +
        ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) := by
    conv_lhs => rw [← hunionH]
    exact inducedEdgeCount_union_disjoint G hdisjH
  -- Step 2: Bound |E(H* ∩ S)| ≤ |E(S)| and cross-edges by greedy top-k choice U.
  have hE_mono : inducedEdgeCount G (H_opt ∩ S) ≤ inducedEdgeCount G S :=
    inducedEdgeCount_mono G inter_subset_right
  have hcross_le_score :
      ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) ≤
        ∑ v ∈ H_opt \ S, undirectedScore G S v := by
    refine sum_le_sum fun v hv ↦ ?_
    rw [undirectedScore_of_not_mem G (mem_sdiff.mp hv).2]
    exact card_le_card (filter_subset_filter _ inter_subset_right)
  have hmiss_sub : H_opt \ S ⊆ Finset.univ \ S :=
    sdiff_subset_sdiff (subset_univ _) subset_rfl
  have hmiss_card : #(H_opt \ S) ≤ Nat.floor (ε / (1 - ε) * (#S : ℝ)) :=
    card_sdiff_le_floor_budget hε0 hε1 hrecall
  have hgreedy :
      ∑ v ∈ H_opt \ S, undirectedScore G S v ≤ ∑ v ∈ U, undirectedScore G S v :=
    sum_le_of_isTopKSubset hU hmiss_sub hmiss_card
  have hU_disj : Disjoint S U :=
    disjoint_sdiff.mono_right hU.subset
  have hU_score_eq :
      ∑ v ∈ U, undirectedScore G S v = ∑ v ∈ U, #(S.filter (G.Adj v)) := by
    refine sum_congr rfl fun v hv ↦ ?_
    exact undirectedScore_of_not_mem G (mem_sdiff.mp (hU.subset hv)).2
  have hdecompSU : inducedEdgeCount G (S ∪ U) =
      inducedEdgeCount G S + inducedEdgeCount G U + ∑ v ∈ U, #(S.filter (G.Adj v)) :=
    inducedEdgeCount_union_disjoint G hU_disj
  -- Step 3: Combine the inequalities.
  have hnat : inducedEdgeCount G (H_opt ∩ S) +
      ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) ≤ inducedEdgeCount G (S ∪ U) := by
    omega
  have hdecompR : (inducedEdgeCount G H_opt : ℝ) =
      (inducedEdgeCount G (H_opt ∩ S) : ℝ) + (inducedEdgeCount G (H_opt \ S) : ℝ) +
        ((∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) : ℕ) : ℝ) := by
    exact_mod_cast hdecompH
  have hnatR : (inducedEdgeCount G (H_opt ∩ S) : ℝ) +
      ((∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) : ℕ) : ℝ) ≤
      (inducedEdgeCount G (S ∪ U) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Sharp density approximation guarantee of Algorithm 1** (`main.tex:347-356`): for `ε < 1`,
`d(S ∪ U) ≥ ((1 - ε)^2 / (1 + ε)) · d(H*)`. -/
theorem algorithm1_density_lower_sharp [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hfp : (#(S \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
      (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U) :
    ((1 - ε) ^ 2 / (1 + ε)) * subgraphDensity G H_opt ≤ subgraphDensity G (S ∪ U) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hSne : S.Nonempty := predicted_nonempty_of_recall hopt.nonempty hε1 hrecall
  have hSUne : (S ∪ U).Nonempty := hSne.mono subset_union_left
  have hSU_pos : (0 : ℝ) < (#(S ∪ U) : ℝ) := Nat.cast_pos.mpr hSUne.card_pos
  have hH_pos : (0 : ℝ) < (#H_opt : ℝ) := Nat.cast_pos.mpr hopt.nonempty.card_pos
  have hedge := algorithm1_edge_count_lower G hε1 hopt hrecall hU
  have hUcard : #U ≤ Nat.floor (ε / (1 - ε) * (#S : ℝ)) := by
    rw [hU.card_eq]
    exact Nat.min_le_left _ _
  have hcard := card_union_le_augmented hε0 hε1 hfp hUcard
  rw [subgraphDensity_eq_div, subgraphDensity_eq_div, le_div_iff₀ hSU_pos]
  have hcoeff_nn : 0 ≤ (1 - ε) ^ 2 / (1 + ε) * ((inducedEdgeCount G H_opt : ℝ) / (#H_opt : ℝ)) :=
    mul_nonneg (div_nonneg (sq_nonneg _) h1p.le) (div_nonneg (Nat.cast_nonneg _) hH_pos.le)
  calc
    (1 - ε) ^ 2 / (1 + ε) * ((inducedEdgeCount G H_opt : ℝ) / (#H_opt : ℝ)) * (#(S ∪ U) : ℝ)
        ≤ (1 - ε) ^ 2 / (1 + ε) * ((inducedEdgeCount G H_opt : ℝ) / (#H_opt : ℝ)) *
          ((1 + ε) / (1 - ε) * (#H_opt : ℝ)) :=
      mul_le_mul_of_nonneg_left hcard hcoeff_nn
    _ = (1 - ε) * (inducedEdgeCount G H_opt : ℝ) := by
      field_simp [h1m.ne', h1p.ne', hH_pos.ne']
    _ ≤ (inducedEdgeCount G (S ∪ U) : ℝ) := hedge

/-- **Algorithm 1 `(1 - 3ε)` density guarantee** (`alg:1`, `main.tex:207,356`): for `ε < 1`,
any top-`⌊(ε / (1 - ε)) |S|⌋₊` augmentation `S ∪ U` is nonempty and achieves
`d(S ∪ U) ≥ (1 - 3ε) · d(H*)`. -/
theorem algorithm1_density_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hfp : (#(S \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
      (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U) :
    (S ∪ U).Nonempty ∧
      (1 - 3 * ε) * subgraphDensity G H_opt ≤ subgraphDensity G (S ∪ U) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have hSne : S.Nonempty := predicted_nonempty_of_recall hopt.nonempty hε1 hrecall
  refine ⟨hSne.mono subset_union_left, ?_⟩
  calc
    (1 - 3 * ε) * subgraphDensity G H_opt
        ≤ ((1 - ε) ^ 2 / (1 + ε)) * subgraphDensity G H_opt :=
      mul_le_mul_of_nonneg_right (one_sub_three_mul_le_sq_div hε0) (subgraphDensity_nonneg G H_opt)
    _ ≤ subgraphDensity G (S ∪ U) :=
      algorithm1_density_lower_sharp G hε1 hopt hrecall hfp hU

/-- **Theorem 1 (Main Result 1)** (`theorem:greedy-alg-for-simple-variant-of-dsp`,
`main.tex:201-208`): given `ε < 1` and a `(1 - ε)`-partial solution `S` to a densest subgraph
`H*`, Algorithm 1 returns a top-`⌊(ε / (1 - ε)) |S|⌋₊` augmentation `S ∪ U` that is nonempty and
satisfies `d(S ∪ U) ≥ (1 - 3ε) d(H*)`. The linear-time Word-RAM implementation of Algorithm 1 is
verified in `WordRAMUndirected.lean`. -/
theorem theorem_undirected_densest_subgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H_opt S : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hfp : (#(S \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ)) :
    ∃ U : Finset V,
      IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
        (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U ∧
      (S ∪ U).Nonempty ∧
      (1 - 3 * ε) * subgraphDensity G H_opt ≤ subgraphDensity G (S ∪ U) := by
  obtain ⟨U, hU⟩ := exists_isTopKSubset (undirectedScore G S) (Finset.univ \ S)
    (Nat.floor (ε / (1 - ε) * (#S : ℝ)))
  exact ⟨U, hU, algorithm1_density_lower G hε1 hopt hrecall hfp hU⟩

end Section21

section Figure1Pitfall

/-- Complete bipartite graph `K_{a, b}` on `Fin a ⊕ Fin b`, modeling the pitfall example in
Section 1 (`main.tex:164-192`, Figure 1). -/
def completeBipartiteGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj u v := (u.isLeft = true ∧ v.isRight = true) ∨ (u.isRight = true ∧ v.isLeft = true)
  symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

instance instDecidableRelCompleteBipartite (a b : ℕ) :
    DecidableRel (completeBipartiteGraph a b).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable
      ((u.isLeft = true ∧ v.isRight = true) ∨ (u.isRight = true ∧ v.isLeft = true)))

/-- Induced edge count of any vertex subset `H` in `K_{a, b}` equals `|H ∩ X| · |H ∩ Y|`. -/
theorem completeBipartite_inducedEdgeCount (a b : ℕ) (H : Finset (Fin a ⊕ Fin b)) :
    inducedEdgeCount (completeBipartiteGraph a b) H =
      #(H.filter (fun v ↦ v.isLeft = true)) * #(H.filter (fun v ↦ v.isRight = true)) := by
  have htwice := two_mul_inducedEdgeCount (completeBipartiteGraph a b) H
  have hsplit : H = H.filter (fun v ↦ v.isLeft = true) ∪ H.filter (fun v ↦ v.isRight = true) := by
    ext v
    cases v <;> simp
  have hdisj : Disjoint (H.filter (fun v ↦ v.isLeft = true))
      (H.filter (fun v ↦ v.isRight = true)) := by
    rw [disjoint_filter]
    intro v _ hl hr
    cases v <;> simp at hl hr
  have hsum : ∑ v ∈ H, #(H.filter ((completeBipartiteGraph a b).Adj v)) =
      2 * (#(H.filter (fun v ↦ v.isLeft = true)) * #(H.filter (fun v ↦ v.isRight = true))) := by
    have hsum_split : ∑ v ∈ H, #(H.filter ((completeBipartiteGraph a b).Adj v)) =
        ∑ v ∈ H.filter (fun v ↦ v.isLeft = true), #(H.filter ((completeBipartiteGraph a b).Adj v)) +
        ∑ v ∈ H.filter (fun v ↦ v.isRight = true),
          #(H.filter ((completeBipartiteGraph a b).Adj v)) := by
      rw [← sum_union hdisj, ← hsplit]
    rw [hsum_split]
    have hL : ∀ v ∈ H.filter (fun v ↦ v.isLeft = true),
        #(H.filter ((completeBipartiteGraph a b).Adj v)) =
          #(H.filter (fun v ↦ v.isRight = true)) := by
      intro v hv
      have hvl : v.isLeft = true := (mem_filter.mp hv).2
      congr 1
      ext w
      cases v <;> cases w <;> simp [completeBipartiteGraph] at hvl ⊢
    have hR : ∀ v ∈ H.filter (fun v ↦ v.isRight = true),
        #(H.filter ((completeBipartiteGraph a b).Adj v)) =
          #(H.filter (fun v ↦ v.isLeft = true)) := by
      intro v hv
      have hvr : v.isRight = true := (mem_filter.mp hv).2
      congr 1
      ext w
      cases v <;> cases w <;> simp [completeBipartiteGraph] at hvr ⊢
    rw [sum_congr rfl hL, sum_congr rfl hR, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    ring
  omega

/-- Returning the independent side `Y = Sum.inr '' Fin b` of `K_{a, b}` yields density `0`,
even when `b / (a + b)` is arbitrarily close to `1` (`main.tex:164-192`). -/
theorem completeBipartite_right_density_zero (a b : ℕ) :
    subgraphDensity (completeBipartiteGraph a b) (Finset.univ.image Sum.inr) = 0 := by
  rw [subgraphDensity_eq_div, completeBipartite_inducedEdgeCount]
  have hempty :
      (Finset.univ.image (Sum.inr : Fin b → Fin a ⊕ Fin b)).filter
        (fun v ↦ v.isLeft = true) = ∅ := by
    ext v
    cases v <;> simp
  rw [hempty, card_empty, zero_mul, Nat.cast_zero, zero_div]

/-- For `a > 0` and `b > 0`, the full vertex set is a densest subgraph of `K_{a, b}` with
density `a b / (a + b)`. -/
theorem completeBipartite_univ_isDensest {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsDensestSubgraph (completeBipartiteGraph a b) Finset.univ ∧
      subgraphDensity (completeBipartiteGraph a b) Finset.univ =
        ((a * b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) := by
  have hL : #(Finset.univ.filter (fun v : Fin a ⊕ Fin b ↦ v.isLeft = true)) = a := by
    have heq : Finset.univ.filter (fun v : Fin a ⊕ Fin b ↦ v.isLeft = true) =
        Finset.univ.image Sum.inl := by
      ext v; cases v <;> simp
    rw [heq, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hR : #(Finset.univ.filter (fun v : Fin a ⊕ Fin b ↦ v.isRight = true)) = b := by
    have heq : Finset.univ.filter (fun v : Fin a ⊕ Fin b ↦ v.isRight = true) =
        Finset.univ.image Sum.inr := by
      ext v; cases v <;> simp
    rw [heq, card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hcard_univ : #(Finset.univ : Finset (Fin a ⊕ Fin b)) = a + b := by
    simp
  have hdens_univ : subgraphDensity (completeBipartiteGraph a b) Finset.univ =
      ((a * b : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) := by
    rw [subgraphDensity_eq_div, completeBipartite_inducedEdgeCount, hL, hR, hcard_univ]
  refine ⟨⟨Finset.univ_nonempty_iff.mpr ⟨Sum.inl ⟨0, ha⟩⟩, fun H hH ↦ ?_⟩, hdens_univ⟩
  rw [hdens_univ, subgraphDensity_eq_div, completeBipartite_inducedEdgeCount]
  set x : ℕ := #(H.filter (fun v ↦ v.isLeft = true))
  set y : ℕ := #(H.filter (fun v ↦ v.isRight = true))
  have hx : x ≤ a := by
    calc x ≤ #(Finset.univ.filter (fun v : Fin a ⊕ Fin b ↦ v.isLeft = true)) :=
          card_le_card (filter_subset_filter _ (subset_univ _))
      _ = a := hL
  have hy : y ≤ b := by
    calc y ≤ #(Finset.univ.filter (fun v : Fin a ⊕ Fin b ↦ v.isRight = true)) :=
          card_le_card (filter_subset_filter _ (subset_univ _))
      _ = b := hR
  have hHcard : #H = x + y := by
    have hsplit : H = H.filter (fun v ↦ v.isLeft = true) ∪ H.filter (fun v ↦ v.isRight = true) := by
      ext v; cases v <;> simp
    have hdisj : Disjoint (H.filter (fun v ↦ v.isLeft = true))
        (H.filter (fun v ↦ v.isRight = true)) := by
      rw [disjoint_filter]; intro v _ hl hr; cases v <;> simp at hl hr
    conv_lhs => rw [hsplit]
    exact card_union_of_disjoint hdisj
  have hHpos : (0 : ℝ) < (#H : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have habpos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hHpos habpos, hHcard]
  have hxR : (x : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hx
  have hyR : (y : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hy
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  push_cast
  have hterm1 : (0 : ℝ) ≤ (x : ℝ) * (a : ℝ) * ((b : ℝ) - (y : ℝ)) :=
    mul_nonneg (mul_nonneg hx0 ha0) (sub_nonneg.mpr hyR)
  have hterm2 : (0 : ℝ) ≤ (y : ℝ) * (b : ℝ) * ((a : ℝ) - (x : ℝ)) :=
    mul_nonneg (mul_nonneg hy0 hb0) (sub_nonneg.mpr hxR)
  linarith

/-- **Figure 1 example (`K_{2, 5}`)** (`fig:1`, `main.tex:167-192`): the full graph `K_{2, 5}` is
the densest subgraph with density `10 / 7`; the predictor output `Y = {y₁, …, y₅}` recalls `5 / 7`
of `H*` with `0` false positives yet has density `0`, while Algorithm 1 (`ε = 2 / 7`) recovers
`K_{2, 5}` with optimal density `10 / 7`. -/
theorem figure1_pitfall_K25 :
    let G := completeBipartiteGraph 2 5
    let H_opt : Finset (Fin 2 ⊕ Fin 5) := Finset.univ
    let S : Finset (Fin 2 ⊕ Fin 5) := Finset.univ.image Sum.inr
    let U : Finset (Fin 2 ⊕ Fin 5) := Finset.univ.image Sum.inl
    IsDensestSubgraph G H_opt ∧
      subgraphDensity G H_opt = 10 / 7 ∧
      subgraphDensity G S = 0 ∧
      (1 - (2 / 7 : ℝ)) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ) ∧
      (#(S \ H_opt) : ℝ) ≤ (2 / 7 : ℝ) * (#H_opt : ℝ) ∧
      IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
        (Nat.floor ((2 / 7 : ℝ) / (1 - (2 / 7 : ℝ)) * (#S : ℝ))) U ∧
      subgraphDensity G (S ∪ U) = 10 / 7 := by
  intro G H_opt S U
  obtain ⟨hopt, hdens⟩ := completeBipartite_univ_isDensest (a := 2) (b := 5) (by omega) (by omega)
  have hScard : #S = 5 := by
    simp [S, card_image_of_injective _ Sum.inr_injective]
  have hUcard : #U = 2 := by
    simp [U, card_image_of_injective _ Sum.inl_injective]
  have hHcard : #H_opt = 7 := by simp [H_opt]
  have hpool : Finset.univ \ S = U := by
    ext v
    cases v <;> simp [S, U]
  have hSU : S ∪ U = H_opt := by
    ext v
    cases v <;> simp [S, U, H_opt]
  have hbudget : Nat.floor ((2 / 7 : ℝ) / (1 - (2 / 7 : ℝ)) * (#S : ℝ)) = 2 := by
    rw [hScard]
    push_cast
    have hval : (2 / 7 : ℝ) / (1 - (2 / 7 : ℝ)) * (5 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hval, Nat.floor_natCast]
  have hdens_val : subgraphDensity G H_opt = 10 / 7 := by
    dsimp only [G, H_opt]
    rw [hdens]
    norm_num
  refine ⟨hopt, hdens_val, completeBipartite_right_density_zero 2 5, ?_, ?_, ?_, ?_⟩
  · have hinter : S ∩ H_opt = S := inter_univ S
    rw [hinter, hScard, hHcard]
    norm_num
  · have hsdiff : S \ H_opt = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_univ S)
    rw [hsdiff, card_empty, hHcard]
    norm_num
  · rw [hpool, hbudget]
    exact ⟨subset_rfl, by simp [hUcard], fun _ _ _ hv ↦ absurd hv (by simp)⟩
  · rw [hSU]
    exact hdens_val

/-- Joint non-vacuity witness for Theorem 1 (`theorem_undirected_densest_subgraph`) with strictly
positive missed vertices (`H* \ S ≠ ∅`), strictly positive false positives (`S \ H* ≠ ∅`), and
strictly positive `ε = 1 / 4 < 1 / 3` on a graph `K_4 ⊔ K_1`. -/
theorem theorem1_nonvacuous_witness :
    let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun u v ↦ u.val < 4 ∧ v.val < 4)
    let H_opt : Finset (Fin 5) := Finset.univ.filter (fun v : Fin 5 ↦ v.val < 4)
    let S : Finset (Fin 5) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩}
    IsDensestSubgraph G H_opt ∧
      (H_opt \ S).Nonempty ∧
      (S \ H_opt).Nonempty ∧
      (1 - (1 / 4 : ℝ)) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ) ∧
      (#(S \ H_opt) : ℝ) ≤ (1 / 4 : ℝ) * (#H_opt : ℝ) := by
  intro G H_opt S
  have hHcard : #H_opt = 4 := by decide
  have hScapH : #(S ∩ H_opt) = 3 := by decide
  have hSdiffH : #(S \ H_opt) = 1 := by decide
  have hH_edges : inducedEdgeCount G H_opt = 6 := by
    have h2 := two_mul_inducedEdgeCount G H_opt
    have hsum : ∑ v ∈ H_opt, #(H_opt.filter (G.Adj v)) = 12 := by decide
    omega
  have hH_dens : subgraphDensity G H_opt = 3 / 2 := by
    rw [subgraphDensity_eq_div, hH_edges, hHcard]
    norm_num
  have hopt : IsDensestSubgraph G H_opt := by
    refine ⟨⟨⟨0, by decide⟩, by decide⟩, fun K hK ↦ ?_⟩
    rw [hH_dens, subgraphDensity_eq_div]
    have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hK.card_pos
    rw [div_le_iff₀ hKpos]
    have h2 := two_mul_inducedEdgeCount G K
    have hdeg_le : ∀ v ∈ K, #(K.filter (G.Adj v)) ≤ 3 := by
      intro v _
      by_cases hv : v ∈ H_opt
      · have hsub : K.filter (G.Adj v) ⊆ H_opt.erase v := by
          intro w hw
          have hw' := (mem_filter.mp hw).2
          simp only [G, SimpleGraph.fromRel_adj] at hw'
          refine mem_erase.mpr ⟨hw'.1.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          rcases hw'.2 with ⟨_, h4⟩ | ⟨h4, _⟩ <;> exact h4
        calc #(K.filter (G.Adj v)) ≤ #(H_opt.erase v) := card_le_card hsub
          _ = 3 := by rw [card_erase_of_mem hv, hHcard]
      · have hv4 : v.val = 4 := by
          simp only [H_opt, mem_filter, mem_univ, true_and, not_lt] at hv
          omega
        have hempty : K.filter (G.Adj v) = ∅ := by
          ext w
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro _ hadj
          simp only [G, SimpleGraph.fromRel_adj] at hadj
          rcases hadj.2 with ⟨h4, _⟩ | ⟨_, h4⟩ <;> omega
        rw [hempty, card_empty]
        omega
    have hsum_le : ∑ v ∈ K, #(K.filter (G.Adj v)) ≤ 3 * #K := by
      calc ∑ v ∈ K, #(K.filter (G.Adj v)) ≤ ∑ _v ∈ K, 3 := sum_le_sum hdeg_le
        _ = #K * 3 := by rw [sum_const, smul_eq_mul]
        _ = 3 * #K := Nat.mul_comm _ _
    have hnat : 2 * inducedEdgeCount G K ≤ 3 * #K := by omega
    have hR : 2 * (inducedEdgeCount G K : ℝ) ≤ 3 * (#K : ℝ) := by exact_mod_cast hnat
    linarith
  refine ⟨hopt, ⟨⟨3, by decide⟩, by decide⟩, ⟨⟨4, by decide⟩, by decide⟩, ?_, ?_⟩
  · rw [hHcard, hScapH]; norm_num
  · rw [hHcard, hSdiffH]; norm_num

end Figure1Pitfall

end Papers.arxiv_2505_12600
