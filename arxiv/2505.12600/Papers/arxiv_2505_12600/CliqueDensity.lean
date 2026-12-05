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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Notion Densest Subgraph with Predictions (`arXiv:2505.12600`, Section 2.3)

This module formalizes Section 2.3 of Thai Bui, Luan Nguyen, and Hoa T. Vu,
*"Fast and Simple Densest Subgraph with Predictions"* (`arXiv:2505.12600`), concerning the
quadratic density objective `g(S) = |E(S)|^2 / |S|`:

* `prop_clique_density_s_bar`: missed-edge bound `|E(H* \ S)| ≤ √ε · |E(H*)|` (`main.tex:462`).
* `clique_density_subset_case`: the `S ⊆ H*` case achieving
  `g(S ∪ Ũ) ≥ ((1 - 2 √ε) / (1 + ε)) · g(H*)` (`main.tex:453-485`).
* `algorithm1_clique_density_lower_sharp`, `algorithm1_clique_density_lower`: general `S`
  guarantees for Algorithm 1 (`main.tex:487-499`).
* **Theorem 3** (labeled "Main result 2" in `main.tex:232-239`,
  `\label{theorem:greedy-alg-for-simple-variant-of-dsp-different-density}`):
  `theorem_clique_densest_subgraph`.
* **Joint non-vacuity witness**: `theorem3_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset

section Section23

variable {V : Type*}

/-- **Missed-edge bound for the clique-notion density** (`main.tex:462`): if `H*` maximizes
`g(H) = |E(H)|^2 / |H|` and `|S ∩ H*| ≥ (1 - ε) |H*|`, then
`|E(H* \ S)| ≤ √ε · |E(H*)|`. -/
theorem prop_clique_density_s_bar [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H_opt S : Finset V} {ε : ℝ}
    (hopt : IsCliqueDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ)) :
    (inducedEdgeCount G (H_opt \ S) : ℝ) ≤ Real.sqrt ε * (inducedEdgeCount G H_opt : ℝ) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have hmiss : (#(H_opt \ S) : ℝ) ≤ ε * (#H_opt : ℝ) := card_sdiff_le_of_recall hrecall
  rcases (H_opt \ S).eq_empty_or_nonempty with hEmpty | hne
  · rw [hEmpty, inducedEdgeCount_empty, Nat.cast_zero]
    positivity
  · have hdens := hopt.le_of_nonempty (H_opt \ S) hne
    have hH_pos : (0 : ℝ) < (#H_opt : ℝ) := Nat.cast_pos.mpr hopt.nonempty.card_pos
    have h1_pos : (0 : ℝ) < (#(H_opt \ S) : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hsq_le : (inducedEdgeCount G (H_opt \ S) : ℝ) ^ 2 ≤
        (Real.sqrt ε * (inducedEdgeCount G H_opt : ℝ)) ^ 2 := by
      have hmul : (inducedEdgeCount G (H_opt \ S) : ℝ) ^ 2 ≤
          ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * (#(H_opt \ S) : ℝ) := by
        rw [cliqueDensity_eq_div, cliqueDensity_eq_div, div_le_iff₀ h1_pos] at hdens
        exact hdens
      calc
        (inducedEdgeCount G (H_opt \ S) : ℝ) ^ 2
            ≤ ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * (#(H_opt \ S) : ℝ) := hmul
        _ ≤ ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * (ε * (#H_opt : ℝ)) :=
          mul_le_mul_of_nonneg_left hmiss (div_nonneg (sq_nonneg _) hH_pos.le)
        _ = ε * (inducedEdgeCount G H_opt : ℝ) ^ 2 := by field_simp [hH_pos.ne']
        _ = (Real.sqrt ε * (inducedEdgeCount G H_opt : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hε0]
    have hle := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Nat.cast_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))] at hle

/-- **Squared edge-count lower bound** (`main.tex:465-489`): for any budget `k ≥ |H* \ S|` and
top-`k` subset `U` of `V \ S` under `undirectedScore G S`,
`|E(S ∪ U)|^2 ≥ (1 - 2 √ε) |E(H*)|^2`. -/
theorem clique_edge_sq_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ} {k : ℕ}
    (hopt : IsCliqueDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hk : #(H_opt \ S) ≤ k)
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S) k U) :
    (1 - 2 * Real.sqrt ε) * (inducedEdgeCount G H_opt : ℝ) ^ 2 ≤
      (inducedEdgeCount G (S ∪ U) : ℝ) ^ 2 := by
  have hB_bound := prop_clique_density_s_bar G hopt hrecall
  -- Decompose E(H*) = A + B + C as in lines 454-461.
  have hdisjH : Disjoint (H_opt ∩ S) (H_opt \ S) := (disjoint_sdiff_inter H_opt S).symm
  have hunionH : (H_opt ∩ S) ∪ (H_opt \ S) = H_opt := by
    rw [union_comm]
    exact sdiff_union_inter H_opt S
  have hdecompH : inducedEdgeCount G H_opt =
      inducedEdgeCount G (H_opt ∩ S) + inducedEdgeCount G (H_opt \ S) +
        ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) := by
    conv_lhs => rw [← hunionH]
    exact inducedEdgeCount_union_disjoint G hdisjH
  -- Bound |E(S ∪ U)| ≥ A + C by greedy top-k selection.
  have hE_mono : inducedEdgeCount G (H_opt ∩ S) ≤ inducedEdgeCount G S :=
    inducedEdgeCount_mono G inter_subset_right
  have hcross_le :
      ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) ≤ ∑ v ∈ U, #(S.filter (G.Adj v)) := by
    calc
      ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v))
          ≤ ∑ v ∈ H_opt \ S, undirectedScore G S v := by
        refine sum_le_sum fun v hv ↦ ?_
        rw [undirectedScore_of_not_mem G (mem_sdiff.mp hv).2]
        exact card_le_card (filter_subset_filter _ inter_subset_right)
      _ ≤ ∑ v ∈ U, undirectedScore G S v :=
        sum_le_of_isTopKSubset hU (sdiff_subset_sdiff (subset_univ _) subset_rfl) hk
      _ = ∑ v ∈ U, #(S.filter (G.Adj v)) :=
        sum_congr rfl fun v hv ↦ undirectedScore_of_not_mem G (mem_sdiff.mp (hU.subset hv)).2
  have hdecompSU : inducedEdgeCount G (S ∪ U) =
      inducedEdgeCount G S + inducedEdgeCount G U + ∑ v ∈ U, #(S.filter (G.Adj v)) :=
    inducedEdgeCount_union_disjoint G (disjoint_sdiff.mono_right hU.subset)
  set A : ℝ := (inducedEdgeCount G (H_opt ∩ S) : ℝ)
  set B : ℝ := (inducedEdgeCount G (H_opt \ S) : ℝ)
  set C : ℝ := ((∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) : ℕ) : ℝ)
  set E_opt : ℝ := (inducedEdgeCount G H_opt : ℝ)
  set E_sol : ℝ := (inducedEdgeCount G (S ∪ U) : ℝ)
  have hnat : inducedEdgeCount G (H_opt ∩ S) +
      ∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) ≤ inducedEdgeCount G (S ∪ U) := by
    omega
  have hABC : A + B + C = E_opt := by
    have hR : (inducedEdgeCount G H_opt : ℝ) =
        (inducedEdgeCount G (H_opt ∩ S) : ℝ) + (inducedEdgeCount G (H_opt \ S) : ℝ) +
          ((∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) : ℕ) : ℝ) := by
      exact_mod_cast hdecompH
    linarith
  have hAC_le : A + C ≤ E_sol := by
    have hR : (inducedEdgeCount G (H_opt ∩ S) : ℝ) +
        ((∑ v ∈ H_opt \ S, #((H_opt ∩ S).filter (G.Adj v)) : ℕ) : ℝ) ≤
        (inducedEdgeCount G (S ∪ U) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hE0 : 0 ≤ E_opt := Nat.cast_nonneg _
  -- Follow lines 476-481 verbatim: (A + C)^2 = E_opt^2 - B(B + 2A + 2C) ≥ E_opt^2 - 2 B E_opt.
  have hAC_sq : (1 - 2 * Real.sqrt ε) * E_opt ^ 2 ≤ (A + C) ^ 2 := by
    calc
      (1 - 2 * Real.sqrt ε) * E_opt ^ 2
          = E_opt ^ 2 - 2 * (Real.sqrt ε * E_opt) * E_opt := by ring
      _ ≤ E_opt ^ 2 - 2 * B * E_opt := by nlinarith
      _ ≤ E_opt ^ 2 - B * (B + 2 * A + 2 * C) := by nlinarith
      _ = (A + C) ^ 2 := by rw [← hABC]; ring
  nlinarith

/-- **Subset case `S ⊆ H*` of Theorem 3** (`main.tex:453-485`): when `S ⊆ H*`, augmenting `S`
with a top-`⌊ε |H*|⌋₊` set `Ũ ⊆ V \ S` satisfies
`g(S ∪ Ũ) ≥ ((1 - 2 √ε) / (1 + ε)) · g(H*)`. -/
theorem clique_density_subset_case [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsCliqueDensestSubgraph G H_opt)
    (hsub : S ⊆ H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
      (Nat.floor (ε * (#H_opt : ℝ))) U) :
    ((1 - 2 * Real.sqrt ε) / (1 + ε)) * cliqueDensity G H_opt ≤ cliqueDensity G (S ∪ U) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have h1p : 0 < 1 + ε := by linarith
  have hSne : S.Nonempty := predicted_nonempty_of_recall hopt.nonempty hε1 hrecall
  have hSUne : (S ∪ U).Nonempty := hSne.mono subset_union_left
  have hSU_pos : (0 : ℝ) < (#(S ∪ U) : ℝ) := Nat.cast_pos.mpr hSUne.card_pos
  have hH_pos : (0 : ℝ) < (#H_opt : ℝ) := Nat.cast_pos.mpr hopt.nonempty.card_pos
  have hk : #(H_opt \ S) ≤ Nat.floor (ε * (#H_opt : ℝ)) :=
    Nat.le_floor (card_sdiff_le_of_recall hrecall)
  have hsq := clique_edge_sq_lower G hopt hrecall hk hU
  have hU_le : (#U : ℝ) ≤ ε * (#H_opt : ℝ) := by
    have hUcard : #U ≤ Nat.floor (ε * (#H_opt : ℝ)) := by
      rw [hU.card_eq]; exact Nat.min_le_left _ _
    exact (Nat.cast_le.mpr hUcard).trans
      (Nat.floor_le (mul_nonneg hε0 (Nat.cast_nonneg _)))
  have hcard : (#(S ∪ U) : ℝ) ≤ (1 + ε) * (#H_opt : ℝ) := by
    have hSc : (#S : ℝ) ≤ (#H_opt : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    have hu : (#(S ∪ U) : ℝ) ≤ (#S : ℝ) + (#U : ℝ) := by exact_mod_cast card_union_le S U
    linarith
  rw [cliqueDensity_eq_div, cliqueDensity_eq_div, le_div_iff₀ hSU_pos]
  by_cases hpos_num : 0 ≤ 1 - 2 * Real.sqrt ε
  · have hcoeff_nn : 0 ≤ (1 - 2 * Real.sqrt ε) / (1 + ε) *
        ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) :=
      mul_nonneg (div_nonneg hpos_num h1p.le) (div_nonneg (sq_nonneg _) hH_pos.le)
    calc
      (1 - 2 * Real.sqrt ε) / (1 + ε) * ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) *
          (#(S ∪ U) : ℝ)
          ≤ (1 - 2 * Real.sqrt ε) / (1 + ε) *
            ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * ((1 + ε) * (#H_opt : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard hcoeff_nn
      _ = (1 - 2 * Real.sqrt ε) * (inducedEdgeCount G H_opt : ℝ) ^ 2 := by
        field_simp [h1p.ne', hH_pos.ne']
      _ ≤ (inducedEdgeCount G (S ∪ U) : ℝ) ^ 2 := hsq
  · have hneg : (1 - 2 * Real.sqrt ε) / (1 + ε) *
        ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * (#(S ∪ U) : ℝ) ≤ 0 := by
      have h1 : (1 - 2 * Real.sqrt ε) / (1 + ε) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) h1p.le
      have h2 : 0 ≤ (inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ) * (#(S ∪ U) : ℝ) := by
        positivity
      nlinarith
    exact hneg.trans (sq_nonneg _)

/-- **Sharp clique-density guarantee of Algorithm 1** (`main.tex:487-498`): for any `ε < 1`,
Algorithm 1 returns a nonempty set `S ∪ U` with
`g(S ∪ U) ≥ ((1 - 2 √ε) (1 - ε) / (1 + ε)) · g(H*)`. -/
theorem algorithm1_clique_density_lower_sharp [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsCliqueDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hfp : (#(S \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
      (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U) :
    ((1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε)) * cliqueDensity G H_opt ≤
      cliqueDensity G (S ∪ U) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hSne : S.Nonempty := predicted_nonempty_of_recall hopt.nonempty hε1 hrecall
  have hSUne : (S ∪ U).Nonempty := hSne.mono subset_union_left
  have hSU_pos : (0 : ℝ) < (#(S ∪ U) : ℝ) := Nat.cast_pos.mpr hSUne.card_pos
  have hH_pos : (0 : ℝ) < (#H_opt : ℝ) := Nat.cast_pos.mpr hopt.nonempty.card_pos
  have hk : #(H_opt \ S) ≤ Nat.floor (ε / (1 - ε) * (#S : ℝ)) :=
    card_sdiff_le_floor_budget hε0 hε1 hrecall
  have hsq := clique_edge_sq_lower G hopt hrecall hk hU
  have hUcard : #U ≤ Nat.floor (ε / (1 - ε) * (#S : ℝ)) := by
    rw [hU.card_eq]; exact Nat.min_le_left _ _
  have hcard := card_union_le_augmented hε0 hε1 hfp hUcard
  rw [cliqueDensity_eq_div, cliqueDensity_eq_div, le_div_iff₀ hSU_pos]
  by_cases hpos_num : 0 ≤ 1 - 2 * Real.sqrt ε
  · have hcoeff_nn : 0 ≤ (1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε) *
        ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) :=
      mul_nonneg (div_nonneg (mul_nonneg hpos_num h1m.le) h1p.le)
        (div_nonneg (sq_nonneg _) hH_pos.le)
    calc
      (1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε) *
          ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * (#(S ∪ U) : ℝ)
          ≤ (1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε) *
            ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) *
            ((1 + ε) / (1 - ε) * (#H_opt : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard hcoeff_nn
      _ = (1 - 2 * Real.sqrt ε) * (inducedEdgeCount G H_opt : ℝ) ^ 2 := by
        field_simp [h1m.ne', h1p.ne', hH_pos.ne']
      _ ≤ (inducedEdgeCount G (S ∪ U) : ℝ) ^ 2 := hsq
  · have hneg : (1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε) *
        ((inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ)) * (#(S ∪ U) : ℝ) ≤ 0 := by
      have h1 : (1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1m.le) h1p.le
      have h2 : 0 ≤ (inducedEdgeCount G H_opt : ℝ) ^ 2 / (#H_opt : ℝ) * (#(S ∪ U) : ℝ) := by
        positivity
      nlinarith
    exact hneg.trans (sq_nonneg _)

/-- **Algorithm 1 `(1 - 3 √ε)` clique-density guarantee** (`main.tex:238,497`): for any `ε < 1`,
Algorithm 1 returns a nonempty set `S ∪ U` achieving
`g(S ∪ U) ≥ (1 - 3 √ε) · g(H*)`. -/
theorem algorithm1_clique_density_lower [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H_opt S U : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsCliqueDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hfp : (#(S \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ))
    (hU : IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
      (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U) :
    (S ∪ U).Nonempty ∧
      (1 - 3 * Real.sqrt ε) * cliqueDensity G H_opt ≤ cliqueDensity G (S ∪ U) := by
  have hε0 : 0 ≤ ε := eps_nonneg_of_recall hopt.nonempty hrecall
  have hSne : S.Nonempty := predicted_nonempty_of_recall hopt.nonempty hε1 hrecall
  refine ⟨hSne.mono subset_union_left, ?_⟩
  calc
    (1 - 3 * Real.sqrt ε) * cliqueDensity G H_opt
        ≤ ((1 - 2 * Real.sqrt ε) * (1 - ε) / (1 + ε)) * cliqueDensity G H_opt :=
      mul_le_mul_of_nonneg_right (one_sub_three_sqrt_le hε0) (cliqueDensity_nonneg G H_opt)
    _ ≤ cliqueDensity G (S ∪ U) :=
      algorithm1_clique_density_lower_sharp G hε1 hopt hrecall hfp hU

/-- **Theorem 3 (Main Result 2 — Clique-Notion Density)**
(`theorem:greedy-alg-for-simple-variant-of-dsp-different-density`, `main.tex:232-239`):
given `ε < 1` and a `(1 - ε)`-partial solution `S` to a maximizer `H*` of `g(H) = |E(H)|^2 / |H|`,
Algorithm 1 returns a top-`⌊(ε / (1 - ε)) |S|⌋₊` augmentation `S ∪ U` that is nonempty and
satisfies `g(S ∪ U) ≥ (1 - 3 √ε) · g(H*)` (generalizing the paper's `0 < ε ≤ 1 / 2` hypothesis to
all `ε < 1`, whose linear-time Word-RAM implementation is verified in `WordRAMUndirected.lean`). -/
theorem theorem_clique_densest_subgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H_opt S : Finset V} {ε : ℝ}
    (hε1 : ε < 1)
    (hopt : IsCliqueDensestSubgraph G H_opt)
    (hrecall : (1 - ε) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ))
    (hfp : (#(S \ H_opt) : ℝ) ≤ ε * (#H_opt : ℝ)) :
    ∃ U : Finset V,
      IsTopKSubset (undirectedScore G S) (Finset.univ \ S)
        (Nat.floor (ε / (1 - ε) * (#S : ℝ))) U ∧
      (S ∪ U).Nonempty ∧
      (1 - 3 * Real.sqrt ε) * cliqueDensity G H_opt ≤ cliqueDensity G (S ∪ U) := by
  obtain ⟨U, hU⟩ := exists_isTopKSubset (undirectedScore G S) (Finset.univ \ S)
    (Nat.floor (ε / (1 - ε) * (#S : ℝ)))
  exact ⟨U, hU, algorithm1_clique_density_lower G hε1 hopt hrecall hfp hU⟩

/-- Joint non-vacuity witness for Theorem 3 (`theorem_clique_densest_subgraph`) on `K_10 ⊔ K_1`
with `ε = 1 / 10`, where `0 < ε ≤ 1 / 2`, `0 < 1 - 3 √ε`, `H* \ S ≠ ∅`, and `S \ H* ≠ ∅` all
hold strictly. -/
theorem theorem3_nonvacuous_witness :
    let G : SimpleGraph (Fin 11) := SimpleGraph.fromRel (fun u v ↦ u.val < 10 ∧ v.val < 10)
    let H_opt : Finset (Fin 11) := Finset.univ.filter (fun v : Fin 11 ↦ v.val < 10)
    let S : Finset (Fin 11) := (H_opt.erase ⟨9, by decide⟩) ∪ {⟨10, by decide⟩}
    IsCliqueDensestSubgraph G H_opt ∧
      (H_opt \ S).Nonempty ∧
      (S \ H_opt).Nonempty ∧
      (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 2 ∧
      (0 : ℝ) < 1 - 3 * Real.sqrt (1 / 10) ∧
      (1 - (1 / 10 : ℝ)) * (#H_opt : ℝ) ≤ (#(S ∩ H_opt) : ℝ) ∧
      (#(S \ H_opt) : ℝ) ≤ (1 / 10 : ℝ) * (#H_opt : ℝ) := by
  intro G H_opt S
  have hHcard : #H_opt = 10 := by decide
  have hScapH : #(S ∩ H_opt) = 9 := by decide
  have hSdiffH : #(S \ H_opt) = 1 := by decide
  have hH_edges : inducedEdgeCount G H_opt = 45 := by
    have h2 := two_mul_inducedEdgeCount G H_opt
    have hsum : ∑ v ∈ H_opt, #(H_opt.filter (G.Adj v)) = 90 := by decide
    omega
  have hH_dens : cliqueDensity G H_opt = 405 / 2 := by
    rw [cliqueDensity_eq_div, hH_edges, hHcard]
    norm_num
  have hopt : IsCliqueDensestSubgraph G H_opt := by
    refine ⟨⟨⟨0, by decide⟩, by decide⟩, fun K hK ↦ ?_⟩
    rw [hH_dens, cliqueDensity_eq_div]
    have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hK.card_pos
    rw [div_le_iff₀ hKpos]
    set m : ℕ := #(K ∩ H_opt)
    have hm_le_K : m ≤ #K := card_le_card inter_subset_left
    have hm_le_10 : m ≤ 10 := (card_le_card inter_subset_right).trans_eq hHcard
    have h2 := two_mul_inducedEdgeCount G K
    have hsum_le : ∑ v ∈ K, #(K.filter (G.Adj v)) ≤ m * (m - 1) := by
      have hzero : ∀ v ∈ K \ H_opt, #(K.filter (G.Adj v)) = 0 := by
        intro v hv
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w _ hadj
        simp only [G, SimpleGraph.fromRel_adj] at hadj
        have hv10 : 10 ≤ v.val := by
          have := (mem_sdiff.mp hv).2
          simp only [H_opt, mem_filter, mem_univ, true_and, not_lt] at this
          exact this
        rcases hadj.2 with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> omega
      have hsplitK : ∑ v ∈ K, #(K.filter (G.Adj v)) =
          ∑ v ∈ K \ H_opt, #(K.filter (G.Adj v)) + ∑ v ∈ K ∩ H_opt, #(K.filter (G.Adj v)) := by
        rw [← sum_union (disjoint_sdiff_inter K H_opt), sdiff_union_inter]
      rw [hsplitK, sum_eq_zero hzero, zero_add]
      have hdeg : ∀ v ∈ K ∩ H_opt, #(K.filter (G.Adj v)) ≤ m - 1 := by
        intro v hv
        have hsub : K.filter (G.Adj v) ⊆ (K ∩ H_opt).erase v := by
          intro w hw
          have hw' := mem_filter.mp hw
          have hadj := hw'.2
          simp only [G, SimpleGraph.fromRel_adj] at hadj
          refine mem_erase.mpr ⟨hadj.1.symm, mem_inter.mpr ⟨hw'.1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
          rcases hadj.2 with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> exact hlt
        calc #(K.filter (G.Adj v)) ≤ #((K ∩ H_opt).erase v) := card_le_card hsub
          _ = m - 1 := card_erase_of_mem hv
      calc ∑ v ∈ K ∩ H_opt, #(K.filter (G.Adj v))
            ≤ ∑ _v ∈ K ∩ H_opt, (m - 1) := sum_le_sum hdeg
        _ = m * (m - 1) := by rw [sum_const, smul_eq_mul]
    have hE_le : 2 * inducedEdgeCount G K ≤ m * (m - 1) := by omega
    have hE_nat : inducedEdgeCount G K ≤ 45 := by
      have : m * (m - 1) ≤ 10 * 9 := Nat.mul_le_mul hm_le_10 (by omega)
      omega
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hE0 : inducedEdgeCount G K = 0 := by rw [hm0] at hE_le; omega
      rw [hE0]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hE_sq_nat : 4 * (inducedEdgeCount G K) ^ 2 ≤ 810 * m := by
        have h1 : 4 * (inducedEdgeCount G K) ^ 2 ≤ (m * (m - 1)) ^ 2 := by
          have := Nat.mul_le_mul hE_le hE_le
          linarith
        have h2 : (m * (m - 1)) ^ 2 ≤ 810 * m := by
          have : m * (m - 1) ^ 2 ≤ 10 * 9 ^ 2 :=
            Nat.mul_le_mul hm_le_10 (Nat.pow_le_pow_left (by omega) 2)
          have hmul := Nat.mul_le_mul_left m this
          have hring : (m * (m - 1)) ^ 2 = m * (m * (m - 1) ^ 2) := by ring
          omega
        omega
      have hE_sq_K : 4 * (inducedEdgeCount G K) ^ 2 ≤ 810 * #K :=
        hE_sq_nat.trans (Nat.mul_le_mul_left 810 hm_le_K)
      have hR : 4 * (inducedEdgeCount G K : ℝ) ^ 2 ≤ 810 * (#K : ℝ) := by
        exact_mod_cast hE_sq_K
      linarith
  have hsqrt_pos : (0 : ℝ) < 1 - 3 * Real.sqrt (1 / 10) := by
    have hlt : 3 * Real.sqrt (1 / 10) < 1 := by
      have h1 : (3 * Real.sqrt (1 / 10)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (1 / 10 : ℝ)]
    linarith
  refine ⟨hopt, ⟨⟨9, by decide⟩, by decide⟩, ⟨⟨10, by decide⟩, by decide⟩,
    by norm_num, by norm_num, hsqrt_pos, ?_, ?_⟩
  · rw [hHcard, hScapH]; norm_num
  · rw [hHcard, hSdiffH]; norm_num

end Section23

end Papers.arxiv_2505_12600
