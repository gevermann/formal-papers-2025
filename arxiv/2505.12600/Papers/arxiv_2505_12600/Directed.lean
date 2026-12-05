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
# Directed Densest Subgraph with Predictions (`arXiv:2505.12600`, Section 2.2)

This module formalizes Section 2.2 of Thai Bui, Luan Nguyen, and Hoa T. Vu,
*"Fast and Simple Densest Subgraph with Predictions"* (`arXiv:2505.12600`):

* **Proposition 2** (`prop:bound-on-the-number-of-inbetween-edges`, `main.tex:370-381`):
  `prop_bound_inbetween_edges`.
* **Algorithm 2 & Theorem 2** (`alg:dds`, `theorem:greedy-alg-for-directed-variant-of-dsp`,
  `main.tex:216-224,383-446`): `algorithm2_edge_count_lower`, `algorithm2_density_lower_sharp`,
  `algorithm2_density_lower`, and `theorem_directed_densest_subgraph` (with explicit constant
  `1 - 3 · max ε₁ ε₂`, strengthening the paper's `1 - O(ε)`).
* **Joint non-vacuity witness**: `theorem2_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2505_12600

open Finset

section Section22

variable {V : Type*}

/-- **Proposition 2** (`prop:bound-on-the-number-of-inbetween-edges`, `main.tex:370-381`):
letting `S'ᵢ = S*ᵢ \ Sᵢ` for `i = 1, 2`, we have
`|E(S'₁, S'₂)| ≤ √(ε₁ ε₂) · |E(S*₁, S*₂)|`. -/
theorem prop_bound_inbetween_edges [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {S₁_opt S₂_opt S₁ S₂ : Finset V} {ε₁ ε₂ : ℝ}
    (hopt : IsDirectedDensestSubgraph D S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(S₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(S₂ ∩ S₂_opt) : ℝ)) :
    (#(directedEdges D (S₁_opt \ S₁) (S₂_opt \ S₂)) : ℝ) ≤
      Real.sqrt (ε₁ * ε₂) * (#(directedEdges D S₁_opt S₂_opt) : ℝ) := by
  have hε₁0 : 0 ≤ ε₁ := eps_nonneg_of_recall hopt.nonempty_left hrecall₁
  have hε₂0 : 0 ≤ ε₂ := eps_nonneg_of_recall hopt.nonempty_right hrecall₂
  have hmiss₁ : (#(S₁_opt \ S₁) : ℝ) ≤ ε₁ * (#S₁_opt : ℝ) := card_sdiff_le_of_recall hrecall₁
  have hmiss₂ : (#(S₂_opt \ S₂) : ℝ) ≤ ε₂ * (#S₂_opt : ℝ) := card_sdiff_le_of_recall hrecall₂
  rcases (S₁_opt \ S₁).eq_empty_or_nonempty with hE₁ | hne₁
  · rw [hE₁, directedEdges_empty_left, card_empty, Nat.cast_zero]
    positivity
  · rcases (S₂_opt \ S₂).eq_empty_or_nonempty with hE₂ | hne₂
    · rw [hE₂, directedEdges_empty_right, card_empty, Nat.cast_zero]
      positivity
    · have hdens := hopt.le_of_nonempty (S₁_opt \ S₁) (S₂_opt \ S₂) hne₁ hne₂
      have hopt_prod_pos : (0 : ℝ) < (#S₁_opt : ℝ) * (#S₂_opt : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hopt.nonempty_left.card_pos)
          (Nat.cast_pos.mpr hopt.nonempty_right.card_pos)
      have hmiss_prod_pos : (0 : ℝ) < (#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hne₁.card_pos) (Nat.cast_pos.mpr hne₂.card_pos)
      have hsqrt_opt_pos : 0 < Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) :=
        Real.sqrt_pos.mpr hopt_prod_pos
      have hsqrt_miss_pos : 0 < Real.sqrt ((#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ)) :=
        Real.sqrt_pos.mpr hmiss_prod_pos
      have hmul : (#(directedEdges D (S₁_opt \ S₁) (S₂_opt \ S₂)) : ℝ) ≤
          ((#(directedEdges D S₁_opt S₂_opt) : ℝ) /
            Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ))) *
            Real.sqrt ((#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ)) := by
        rw [directedDensity_eq_div, directedDensity_eq_div, div_le_iff₀ hsqrt_miss_pos] at hdens
        exact hdens
      have hprod_le : (#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ) ≤
          (ε₁ * ε₂) * ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) := by
        calc
          (#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ)
              ≤ (ε₁ * (#S₁_opt : ℝ)) * (ε₂ * (#S₂_opt : ℝ)) :=
            mul_le_mul hmiss₁ hmiss₂ (Nat.cast_nonneg _)
              (mul_nonneg hε₁0 (Nat.cast_nonneg _))
          _ = (ε₁ * ε₂) * ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) := by ring
      have hsqrt_le : Real.sqrt ((#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ)) ≤
          Real.sqrt (ε₁ * ε₂) * Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) := by
        rw [← Real.sqrt_mul (mul_nonneg hε₁0 hε₂0)]
        exact Real.sqrt_le_sqrt hprod_le
      calc
        (#(directedEdges D (S₁_opt \ S₁) (S₂_opt \ S₂)) : ℝ)
            ≤ ((#(directedEdges D S₁_opt S₂_opt) : ℝ) /
                Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ))) *
                Real.sqrt ((#(S₁_opt \ S₁) : ℝ) * (#(S₂_opt \ S₂) : ℝ)) := hmul
        _ ≤ ((#(directedEdges D S₁_opt S₂_opt) : ℝ) /
                Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ))) *
                (Real.sqrt (ε₁ * ε₂) * Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le
            (div_nonneg (Nat.cast_nonneg _) hsqrt_opt_pos.le)
        _ = Real.sqrt (ε₁ * ε₂) * (#(directedEdges D S₁_opt S₂_opt) : ℝ) := by
          field_simp [hsqrt_opt_pos.ne']

/-- **Directed edge-count lower bound of Algorithm 2** (`main.tex:415-435`):
`|E(S₁ ∪ U₁, S₂ ∪ U₂)| ≥ (1 - √(ε₁ ε₂)) |E(S*₁, S*₂)|`. -/
theorem algorithm2_edge_count_lower [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] {S₁_opt S₂_opt S₁ S₂ U₁ U₂ : Finset V} {ε₁ ε₂ : ℝ}
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    (hopt : IsDirectedDensestSubgraph D S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(S₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(S₂ ∩ S₂_opt) : ℝ))
    (hU₁ : IsTopKSubset (directedOutScore D S₁ S₂) (Finset.univ \ S₁)
      (Nat.floor (ε₁ / (1 - ε₁) * (#S₁ : ℝ))) U₁)
    (hU₂ : IsTopKSubset (directedInScore D S₁ S₂) (Finset.univ \ S₂)
      (Nat.floor (ε₂ / (1 - ε₂) * (#S₂ : ℝ))) U₂) :
    (1 - Real.sqrt (ε₁ * ε₂)) * (#(directedEdges D S₁_opt S₂_opt) : ℝ) ≤
      (#(directedEdges D (S₁ ∪ U₁) (S₂ ∪ U₂)) : ℝ) := by
  have hε₁0 : 0 ≤ ε₁ := eps_nonneg_of_recall hopt.nonempty_left hrecall₁
  have hε₂0 : 0 ≤ ε₂ := eps_nonneg_of_recall hopt.nonempty_right hrecall₂
  have hprop := prop_bound_inbetween_edges D hopt hrecall₁ hrecall₂
  -- Step 1: Decompose E(S*₁, S*₂) across S̄ᵢ = Sᵢ ∩ S*ᵢ and S'ᵢ = S*ᵢ \ Sᵢ.
  have hdisj₁ : Disjoint (S₁ ∩ S₁_opt) (S₁_opt \ S₁) := by
    rw [inter_comm]
    exact (disjoint_sdiff_inter S₁_opt S₁).symm
  have hdisj₂ : Disjoint (S₂ ∩ S₂_opt) (S₂_opt \ S₂) := by
    rw [inter_comm]
    exact (disjoint_sdiff_inter S₂_opt S₂).symm
  have hunion₁ : (S₁ ∩ S₁_opt) ∪ (S₁_opt \ S₁) = S₁_opt := by
    rw [union_comm, inter_comm]
    exact sdiff_union_inter S₁_opt S₁
  have hunion₂ : (S₂ ∩ S₂_opt) ∪ (S₂_opt \ S₂) = S₂_opt := by
    rw [union_comm, inter_comm]
    exact sdiff_union_inter S₂_opt S₂
  have hdecompOpt : #(directedEdges D S₁_opt S₂_opt) =
      #(directedEdges D (S₁ ∩ S₁_opt) (S₂ ∩ S₂_opt)) +
        #(directedEdges D (S₁ ∩ S₁_opt) (S₂_opt \ S₂)) +
        #(directedEdges D (S₁_opt \ S₁) (S₂ ∩ S₂_opt)) +
        #(directedEdges D (S₁_opt \ S₁) (S₂_opt \ S₂)) := by
    conv_lhs => rw [← hunion₁, ← hunion₂]
    exact card_directedEdges_union_disjoint D hdisj₁ hdisj₂
  -- Step 2: Bound each of the first three pieces by the corresponding part of E(S₁ ∪ U₁, S₂ ∪ U₂).
  have h11 : #(directedEdges D (S₁ ∩ S₁_opt) (S₂ ∩ S₂_opt)) ≤ #(directedEdges D S₁ S₂) :=
    card_le_card (directedEdges_mono D inter_subset_left inter_subset_left)
  have h12 : #(directedEdges D (S₁ ∩ S₁_opt) (S₂_opt \ S₂)) ≤ #(directedEdges D S₁ U₂) := by
    rw [card_directedEdges_eq_sum_in, card_directedEdges_eq_sum_in]
    calc
      ∑ v ∈ S₂_opt \ S₂, #((S₁ ∩ S₁_opt).filter (fun u ↦ D.Adj u v))
          ≤ ∑ v ∈ S₂_opt \ S₂, directedInScore D S₁ S₂ v := by
        refine sum_le_sum fun v hv ↦ ?_
        rw [directedInScore_of_not_mem D (mem_sdiff.mp hv).2]
        exact card_le_card (filter_subset_filter _ inter_subset_left)
      _ ≤ ∑ v ∈ U₂, directedInScore D S₁ S₂ v :=
        sum_le_of_isTopKSubset hU₂ (sdiff_subset_sdiff (subset_univ _) subset_rfl)
          (card_sdiff_le_floor_budget hε₂0 hε₂1 hrecall₂)
      _ = ∑ v ∈ U₂, #(S₁.filter (fun u ↦ D.Adj u v)) :=
        sum_congr rfl fun v hv ↦ directedInScore_of_not_mem D (mem_sdiff.mp (hU₂.subset hv)).2
  have h21 : #(directedEdges D (S₁_opt \ S₁) (S₂ ∩ S₂_opt)) ≤ #(directedEdges D U₁ S₂) := by
    rw [card_directedEdges_eq_sum_out, card_directedEdges_eq_sum_out]
    calc
      ∑ u ∈ S₁_opt \ S₁, #((S₂ ∩ S₂_opt).filter (D.Adj u))
          ≤ ∑ u ∈ S₁_opt \ S₁, directedOutScore D S₁ S₂ u := by
        refine sum_le_sum fun u hu ↦ ?_
        rw [directedOutScore_of_not_mem D (mem_sdiff.mp hu).2]
        exact card_le_card (filter_subset_filter _ inter_subset_left)
      _ ≤ ∑ u ∈ U₁, directedOutScore D S₁ S₂ u :=
        sum_le_of_isTopKSubset hU₁ (sdiff_subset_sdiff (subset_univ _) subset_rfl)
          (card_sdiff_le_floor_budget hε₁0 hε₁1 hrecall₁)
      _ = ∑ u ∈ U₁, #(S₂.filter (D.Adj u)) :=
        sum_congr rfl fun u hu ↦ directedOutScore_of_not_mem D (mem_sdiff.mp (hU₁.subset hu)).2
  -- Step 3: Decompose E(S₁ ∪ U₁, S₂ ∪ U₂) and assemble.
  have hdecompSol : #(directedEdges D (S₁ ∪ U₁) (S₂ ∪ U₂)) =
      #(directedEdges D S₁ S₂) + #(directedEdges D S₁ U₂) +
        #(directedEdges D U₁ S₂) + #(directedEdges D U₁ U₂) :=
    card_directedEdges_union_disjoint D (disjoint_sdiff.mono_right hU₁.subset)
      (disjoint_sdiff.mono_right hU₂.subset)
  have hnat : #(directedEdges D (S₁ ∩ S₁_opt) (S₂ ∩ S₂_opt)) +
      #(directedEdges D (S₁ ∩ S₁_opt) (S₂_opt \ S₂)) +
      #(directedEdges D (S₁_opt \ S₁) (S₂ ∩ S₂_opt)) ≤
      #(directedEdges D (S₁ ∪ U₁) (S₂ ∪ U₂)) := by
    omega
  have hdecompR : (#(directedEdges D S₁_opt S₂_opt) : ℝ) =
      (#(directedEdges D (S₁ ∩ S₁_opt) (S₂ ∩ S₂_opt)) : ℝ) +
        (#(directedEdges D (S₁ ∩ S₁_opt) (S₂_opt \ S₂)) : ℝ) +
        (#(directedEdges D (S₁_opt \ S₁) (S₂ ∩ S₂_opt)) : ℝ) +
        (#(directedEdges D (S₁_opt \ S₁) (S₂_opt \ S₂)) : ℝ) := by
    exact_mod_cast hdecompOpt
  have hnatR : (#(directedEdges D (S₁ ∩ S₁_opt) (S₂ ∩ S₂_opt)) : ℝ) +
      (#(directedEdges D (S₁ ∩ S₁_opt) (S₂_opt \ S₂)) : ℝ) +
      (#(directedEdges D (S₁_opt \ S₁) (S₂ ∩ S₂_opt)) : ℝ) ≤
      (#(directedEdges D (S₁ ∪ U₁) (S₂ ∪ U₂)) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Sharp density approximation guarantee of Algorithm 2** (`main.tex:437-444`): for
`ε₁, ε₂ < 1`,
`d(S₁ ∪ U₁, S₂ ∪ U₂) ≥ ((1 - √(ε₁ ε₂)) / √(((1 + ε₁)/(1 - ε₁)) ((1 + ε₂)/(1 - ε₂)))) · d(S*₁, S*₂)`.
-/
theorem algorithm2_density_lower_sharp [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] {S₁_opt S₂_opt S₁ S₂ U₁ U₂ : Finset V} {ε₁ ε₂ : ℝ}
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    (hopt : IsDirectedDensestSubgraph D S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(S₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(S₂ ∩ S₂_opt) : ℝ))
    (hfp₁ : (#(S₁ \ S₁_opt) : ℝ) ≤ ε₁ * (#S₁_opt : ℝ))
    (hfp₂ : (#(S₂ \ S₂_opt) : ℝ) ≤ ε₂ * (#S₂_opt : ℝ))
    (hU₁ : IsTopKSubset (directedOutScore D S₁ S₂) (Finset.univ \ S₁)
      (Nat.floor (ε₁ / (1 - ε₁) * (#S₁ : ℝ))) U₁)
    (hU₂ : IsTopKSubset (directedInScore D S₁ S₂) (Finset.univ \ S₂)
      (Nat.floor (ε₂ / (1 - ε₂) * (#S₂ : ℝ))) U₂) :
    ((1 - Real.sqrt (ε₁ * ε₂)) /
        Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂)))) *
        directedDensity D S₁_opt S₂_opt ≤
      directedDensity D (S₁ ∪ U₁) (S₂ ∪ U₂) := by
  have hε₁0 : 0 ≤ ε₁ := eps_nonneg_of_recall hopt.nonempty_left hrecall₁
  have hε₂0 : 0 ≤ ε₂ := eps_nonneg_of_recall hopt.nonempty_right hrecall₂
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  have h1p₁ : 0 < 1 + ε₁ := by linarith
  have h1p₂ : 0 < 1 + ε₂ := by linarith
  have hSU₁ne : (S₁ ∪ U₁).Nonempty :=
    (predicted_nonempty_of_recall hopt.nonempty_left hε₁1 hrecall₁).mono subset_union_left
  have hSU₂ne : (S₂ ∪ U₂).Nonempty :=
    (predicted_nonempty_of_recall hopt.nonempty_right hε₂1 hrecall₂).mono subset_union_left
  have hSU_prod_pos : (0 : ℝ) < (#(S₁ ∪ U₁) : ℝ) * (#(S₂ ∪ U₂) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hSU₁ne.card_pos) (Nat.cast_pos.mpr hSU₂ne.card_pos)
  have hopt_prod_pos : (0 : ℝ) < (#S₁_opt : ℝ) * (#S₂_opt : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hopt.nonempty_left.card_pos)
      (Nat.cast_pos.mpr hopt.nonempty_right.card_pos)
  have hsqrt_SU_pos : 0 < Real.sqrt ((#(S₁ ∪ U₁) : ℝ) * (#(S₂ ∪ U₂) : ℝ)) :=
    Real.sqrt_pos.mpr hSU_prod_pos
  have hsqrt_opt_pos : 0 < Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) :=
    Real.sqrt_pos.mpr hopt_prod_pos
  have hratio_pos : 0 < ((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂)) :=
    mul_pos (div_pos h1p₁ h1m₁) (div_pos h1p₂ h1m₂)
  have hsqrt_ratio_pos : 0 < Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) :=
    Real.sqrt_pos.mpr hratio_pos
  have hedge := algorithm2_edge_count_lower D hε₁1 hε₂1 hopt hrecall₁ hrecall₂ hU₁ hU₂
  have hU₁card : #U₁ ≤ Nat.floor (ε₁ / (1 - ε₁) * (#S₁ : ℝ)) := by
    rw [hU₁.card_eq]; exact Nat.min_le_left _ _
  have hU₂card : #U₂ ≤ Nat.floor (ε₂ / (1 - ε₂) * (#S₂ : ℝ)) := by
    rw [hU₂.card_eq]; exact Nat.min_le_left _ _
  have hcard₁ := card_union_le_augmented hε₁0 hε₁1 hfp₁ hU₁card
  have hcard₂ := card_union_le_augmented hε₂0 hε₂1 hfp₂ hU₂card
  have hprod_le : (#(S₁ ∪ U₁) : ℝ) * (#(S₂ ∪ U₂) : ℝ) ≤
      (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) * ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) := by
    calc
      (#(S₁ ∪ U₁) : ℝ) * (#(S₂ ∪ U₂) : ℝ)
          ≤ ((1 + ε₁) / (1 - ε₁) * (#S₁_opt : ℝ)) * ((1 + ε₂) / (1 - ε₂) * (#S₂_opt : ℝ)) :=
        mul_le_mul hcard₁ hcard₂ (Nat.cast_nonneg _)
          (mul_nonneg (div_nonneg h1p₁.le h1m₁.le) (Nat.cast_nonneg _))
      _ = (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) * ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) := by
        ring
  have hsqrt_le : Real.sqrt ((#(S₁ ∪ U₁) : ℝ) * (#(S₂ ∪ U₂) : ℝ)) ≤
      Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) *
        Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ)) := by
    rw [← Real.sqrt_mul hratio_pos.le]
    exact Real.sqrt_le_sqrt hprod_le
  have hnum_nn : 0 ≤ 1 - Real.sqrt (ε₁ * ε₂) := by
    have hlt1 : ε₁ * ε₂ < 1 := by nlinarith
    have hsq1 : Real.sqrt (ε₁ * ε₂) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hlt1.le
    linarith
  have hcoeff_nn : 0 ≤ (1 - Real.sqrt (ε₁ * ε₂)) /
      Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) *
      directedDensity D S₁_opt S₂_opt :=
    mul_nonneg (div_nonneg hnum_nn hsqrt_ratio_pos.le) (directedDensity_nonneg D S₁_opt S₂_opt)
  rw [directedDensity_eq_div D (S₁ ∪ U₁), le_div_iff₀ hsqrt_SU_pos]
  calc
    (1 - Real.sqrt (ε₁ * ε₂)) / Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) *
        directedDensity D S₁_opt S₂_opt * Real.sqrt ((#(S₁ ∪ U₁) : ℝ) * (#(S₂ ∪ U₂) : ℝ))
        ≤ (1 - Real.sqrt (ε₁ * ε₂)) / Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) *
          directedDensity D S₁_opt S₂_opt *
          (Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) *
            Real.sqrt ((#S₁_opt : ℝ) * (#S₂_opt : ℝ))) :=
      mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nn
    _ = (1 - Real.sqrt (ε₁ * ε₂)) * (#(directedEdges D S₁_opt S₂_opt) : ℝ) := by
      rw [directedDensity_eq_div]
      field_simp [hsqrt_ratio_pos.ne', hsqrt_opt_pos.ne']
    _ ≤ (#(directedEdges D (S₁ ∪ U₁) (S₂ ∪ U₂)) : ℝ) := hedge

/-- **Algorithm 2 `(1 - 3ε)` density guarantee** (`alg:dds`, `main.tex:222,443`): with
`ε = max ε₁ ε₂` and `ε < 1`, Algorithm 2 returns nonempty `(S₁ ∪ U₁, S₂ ∪ U₂)` achieving
`d(S₁ ∪ U₁, S₂ ∪ U₂) ≥ (1 - 3ε) · d(S*₁, S*₂)`. -/
theorem algorithm2_density_lower [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] {S₁_opt S₂_opt S₁ S₂ U₁ U₂ : Finset V} {ε₁ ε₂ : ℝ}
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    (hopt : IsDirectedDensestSubgraph D S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(S₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(S₂ ∩ S₂_opt) : ℝ))
    (hfp₁ : (#(S₁ \ S₁_opt) : ℝ) ≤ ε₁ * (#S₁_opt : ℝ))
    (hfp₂ : (#(S₂ \ S₂_opt) : ℝ) ≤ ε₂ * (#S₂_opt : ℝ))
    (hU₁ : IsTopKSubset (directedOutScore D S₁ S₂) (Finset.univ \ S₁)
      (Nat.floor (ε₁ / (1 - ε₁) * (#S₁ : ℝ))) U₁)
    (hU₂ : IsTopKSubset (directedInScore D S₁ S₂) (Finset.univ \ S₂)
      (Nat.floor (ε₂ / (1 - ε₂) * (#S₂ : ℝ))) U₂) :
    (S₁ ∪ U₁).Nonempty ∧ (S₂ ∪ U₂).Nonempty ∧
      (1 - 3 * max ε₁ ε₂) * directedDensity D S₁_opt S₂_opt ≤
        directedDensity D (S₁ ∪ U₁) (S₂ ∪ U₂) := by
  have hε₁0 : 0 ≤ ε₁ := eps_nonneg_of_recall hopt.nonempty_left hrecall₁
  have hε₂0 : 0 ≤ ε₂ := eps_nonneg_of_recall hopt.nonempty_right hrecall₂
  set ε : ℝ := max ε₁ ε₂
  have hε0 : 0 ≤ ε := le_max_of_le_left hε₁0
  have hε1 : ε < 1 := max_lt hε₁1 hε₂1
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have h1m₁ : 0 < 1 - ε₁ := by linarith
  have h1m₂ : 0 < 1 - ε₂ := by linarith
  have h1p₁ : 0 < 1 + ε₁ := by linarith
  have h1p₂ : 0 < 1 + ε₂ := by linarith
  have hle₁ : ε₁ ≤ ε := le_max_left _ _
  have hle₂ : ε₂ ≤ ε := le_max_right _ _
  have hsqrt_le : Real.sqrt (ε₁ * ε₂) ≤ ε := by
    calc Real.sqrt (ε₁ * ε₂) ≤ Real.sqrt (ε * ε) :=
          Real.sqrt_le_sqrt (mul_le_mul hle₁ hle₂ hε₂0 hε0)
      _ = ε := Real.sqrt_mul_self hε0
  have hmono₁ : (1 + ε₁) / (1 - ε₁) ≤ (1 + ε) / (1 - ε) := by
    rw [div_le_div_iff₀ h1m₁ h1m]
    nlinarith
  have hmono₂ : (1 + ε₂) / (1 - ε₂) ≤ (1 + ε) / (1 - ε) := by
    rw [div_le_div_iff₀ h1m₂ h1m]
    nlinarith
  have hdenom_le : Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) ≤
      (1 + ε) / (1 - ε) := by
    calc
      Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂)))
          ≤ Real.sqrt (((1 + ε) / (1 - ε)) * ((1 + ε) / (1 - ε))) :=
        Real.sqrt_le_sqrt
          (mul_le_mul hmono₁ hmono₂ (div_nonneg h1p₂.le h1m₂.le) (div_nonneg h1p.le h1m.le))
      _ = (1 + ε) / (1 - ε) := Real.sqrt_mul_self (div_nonneg h1p.le h1m.le)
  have hdenom_pos : 0 < Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) :=
    Real.sqrt_pos.mpr (mul_pos (div_pos h1p₁ h1m₁) (div_pos h1p₂ h1m₂))
  have hfactor : (1 - ε) ^ 2 / (1 + ε) ≤
      (1 - Real.sqrt (ε₁ * ε₂)) /
        Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂))) := by
    have hstep1 : (1 - ε) / ((1 + ε) / (1 - ε)) = (1 - ε) ^ 2 / (1 + ε) := by
      field_simp [h1m.ne', h1p.ne']
    rw [← hstep1]
    exact div_le_div₀ (by linarith) (by linarith) hdenom_pos hdenom_le
  refine ⟨(predicted_nonempty_of_recall hopt.nonempty_left hε₁1 hrecall₁).mono subset_union_left,
    (predicted_nonempty_of_recall hopt.nonempty_right hε₂1 hrecall₂).mono subset_union_left, ?_⟩
  calc
    (1 - 3 * ε) * directedDensity D S₁_opt S₂_opt
        ≤ ((1 - ε) ^ 2 / (1 + ε)) * directedDensity D S₁_opt S₂_opt :=
      mul_le_mul_of_nonneg_right (one_sub_three_mul_le_sq_div hε0)
        (directedDensity_nonneg D S₁_opt S₂_opt)
    _ ≤ ((1 - Real.sqrt (ε₁ * ε₂)) /
          Real.sqrt (((1 + ε₁) / (1 - ε₁)) * ((1 + ε₂) / (1 - ε₂)))) *
          directedDensity D S₁_opt S₂_opt :=
      mul_le_mul_of_nonneg_right hfactor (directedDensity_nonneg D S₁_opt S₂_opt)
    _ ≤ directedDensity D (S₁ ∪ U₁) (S₂ ∪ U₂) :=
      algorithm2_density_lower_sharp D hε₁1 hε₂1 hopt hrecall₁ hrecall₂ hfp₁ hfp₂ hU₁ hU₂

/-- **Theorem 2 (Main Result 2 — Directed Densest Subgraph)**
(`theorem:greedy-alg-for-directed-variant-of-dsp`, `main.tex:216-224`): given `ε₁, ε₂ < 1` and
`(1 - εᵢ)`-partial solutions `(S₁, S₂)` to a directed densest subgraph `(S*₁, S*₂)`, with
`ε = max ε₁ ε₂`, Algorithm 2 returns top-`kᵢ` augmentations `(S₁ ∪ U₁, S₂ ∪ U₂)` that are
nonempty and satisfy `d(S₁ ∪ U₁, S₂ ∪ U₂) ≥ (1 - 3ε) d(S*₁, S*₂)` (explicitly witnessing
`1 - O(ε)` with constant `3`). The linear-time Word-RAM implementation of Algorithm 2 is verified
in `WordRAMDirected.lean`. -/
theorem theorem_directed_densest_subgraph [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {S₁_opt S₂_opt S₁ S₂ : Finset V} {ε₁ ε₂ : ℝ}
    (hε₁1 : ε₁ < 1) (hε₂1 : ε₂ < 1)
    (hopt : IsDirectedDensestSubgraph D S₁_opt S₂_opt)
    (hrecall₁ : (1 - ε₁) * (#S₁_opt : ℝ) ≤ (#(S₁ ∩ S₁_opt) : ℝ))
    (hrecall₂ : (1 - ε₂) * (#S₂_opt : ℝ) ≤ (#(S₂ ∩ S₂_opt) : ℝ))
    (hfp₁ : (#(S₁ \ S₁_opt) : ℝ) ≤ ε₁ * (#S₁_opt : ℝ))
    (hfp₂ : (#(S₂ \ S₂_opt) : ℝ) ≤ ε₂ * (#S₂_opt : ℝ)) :
    ∃ U₁ U₂ : Finset V,
      IsTopKSubset (directedOutScore D S₁ S₂) (Finset.univ \ S₁)
        (Nat.floor (ε₁ / (1 - ε₁) * (#S₁ : ℝ))) U₁ ∧
      IsTopKSubset (directedInScore D S₁ S₂) (Finset.univ \ S₂)
        (Nat.floor (ε₂ / (1 - ε₂) * (#S₂ : ℝ))) U₂ ∧
      (S₁ ∪ U₁).Nonempty ∧ (S₂ ∪ U₂).Nonempty ∧
      (1 - 3 * max ε₁ ε₂) * directedDensity D S₁_opt S₂_opt ≤
        directedDensity D (S₁ ∪ U₁) (S₂ ∪ U₂) := by
  obtain ⟨U₁, hU₁⟩ := exists_isTopKSubset (directedOutScore D S₁ S₂) (Finset.univ \ S₁)
    (Nat.floor (ε₁ / (1 - ε₁) * (#S₁ : ℝ)))
  obtain ⟨U₂, hU₂⟩ := exists_isTopKSubset (directedInScore D S₁ S₂) (Finset.univ \ S₂)
    (Nat.floor (ε₂ / (1 - ε₂) * (#S₂ : ℝ)))
  exact ⟨U₁, U₂, hU₁, hU₂,
    algorithm2_density_lower D hε₁1 hε₂1 hopt hrecall₁ hrecall₂ hfp₁ hfp₂ hU₁ hU₂⟩

/-- Joint non-vacuity witness for Theorem 2 (`theorem_directed_densest_subgraph`) on a directed
complete bipartite graph `D` from `{0, 1, 2, 3}` to `{4, 5, 6, 7}` on `Fin 8` with
`ε₁ = ε₂ = 1 / 4`, strictly nonempty missed sets, and strictly nonempty false-positive sets. -/
theorem theorem2_nonvacuous_witness :
    let D : Digraph (Fin 8) := ⟨fun u v ↦ u.val < 4 ∧ 4 ≤ v.val⟩
    let S₁_opt : Finset (Fin 8) := Finset.univ.filter (fun u : Fin 8 ↦ u.val < 4)
    let S₂_opt : Finset (Fin 8) := Finset.univ.filter (fun v : Fin 8 ↦ 4 ≤ v.val)
    let S₁ : Finset (Fin 8) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩}
    let S₂ : Finset (Fin 8) := {⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩}
    IsDirectedDensestSubgraph D S₁_opt S₂_opt ∧
      (S₁_opt \ S₁).Nonempty ∧ (S₁ \ S₁_opt).Nonempty ∧
      (S₂_opt \ S₂).Nonempty ∧ (S₂ \ S₂_opt).Nonempty ∧
      (1 - (1 / 4 : ℝ)) * (#S₁_opt : ℝ) ≤ (#(S₁ ∩ S₁_opt) : ℝ) ∧
      (#(S₁ \ S₁_opt) : ℝ) ≤ (1 / 4 : ℝ) * (#S₁_opt : ℝ) ∧
      (1 - (1 / 4 : ℝ)) * (#S₂_opt : ℝ) ≤ (#(S₂ ∩ S₂_opt) : ℝ) ∧
      (#(S₂ \ S₂_opt) : ℝ) ≤ (1 / 4 : ℝ) * (#S₂_opt : ℝ) := by
  intro D S₁_opt S₂_opt S₁ S₂
  have h1c : #S₁_opt = 4 := by decide
  have h2c : #S₂_opt = 4 := by decide
  have hEopt : #(directedEdges D S₁_opt S₂_opt) = 16 := by
    rw [card_directedEdges_eq_sum_out]
    decide
  have hopt_dens : directedDensity D S₁_opt S₂_opt = 4 := by
    rw [directedDensity_eq_div, hEopt, h1c, h2c]
    have hsq : Real.sqrt ((4 : ℝ) * 4) = 4 := Real.sqrt_mul_self (by norm_num)
    push_cast
    rw [hsq]
    norm_num
  have hopt : IsDirectedDensestSubgraph D S₁_opt S₂_opt := by
    refine ⟨⟨⟨0, by decide⟩, by decide⟩, ⟨⟨4, by decide⟩, by decide⟩, fun A B hA hB ↦ ?_⟩
    rw [hopt_dens, directedDensity_eq_div]
    have hprod_pos : (0 : ℝ) < (#A : ℝ) * (#B : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
    have hsqrt_pos : 0 < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := Real.sqrt_pos.mpr hprod_pos
    rw [div_le_iff₀ hsqrt_pos]
    have hsub : directedEdges D A B ⊆ (A ∩ S₁_opt) ×ˢ (B ∩ S₂_opt) := by
      intro e he
      rw [mem_directedEdges] at he
      exact mem_product.mpr ⟨mem_inter.mpr ⟨he.1, mem_filter.mpr ⟨mem_univ _, he.2.2.1⟩⟩,
        mem_inter.mpr ⟨he.2.1, mem_filter.mpr ⟨mem_univ _, he.2.2.2⟩⟩⟩
    have hcard_e : #(directedEdges D A B) ≤ #(A ∩ S₁_opt) * #(B ∩ S₂_opt) :=
      (card_le_card hsub).trans_eq (card_product _ _)
    have hA1 : #(A ∩ S₁_opt) ≤ #A := card_le_card inter_subset_left
    have hA2 : #(A ∩ S₁_opt) ≤ 4 := (card_le_card inter_subset_right).trans_eq h1c
    have hB1 : #(B ∩ S₂_opt) ≤ #B := card_le_card inter_subset_left
    have hB2 : #(B ∩ S₂_opt) ≤ 4 := (card_le_card inter_subset_right).trans_eq h2c
    have hsq : (#(directedEdges D A B) : ℝ) ^ 2 ≤ 16 * ((#A : ℝ) * (#B : ℝ)) := by
      have h1 : (#(directedEdges D A B) : ℝ) ≤ (#(A ∩ S₁_opt) : ℝ) * (#(B ∩ S₂_opt) : ℝ) := by
        exact_mod_cast hcard_e
      have h2 : (#(A ∩ S₁_opt) : ℝ) * (#(B ∩ S₂_opt) : ℝ) ≤ 4 * (#A : ℝ) := by
        have hA1R : (#(A ∩ S₁_opt) : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr hA1
        have hB2R : (#(B ∩ S₂_opt) : ℝ) ≤ 4 := by exact_mod_cast hB2
        nlinarith [(Nat.cast_nonneg (#(A ∩ S₁_opt)) : (0 : ℝ) ≤ (#(A ∩ S₁_opt) : ℝ))]
      have h3 : (#(A ∩ S₁_opt) : ℝ) * (#(B ∩ S₂_opt) : ℝ) ≤ 4 * (#B : ℝ) := by
        have hB1R : (#(B ∩ S₂_opt) : ℝ) ≤ (#B : ℝ) := Nat.cast_le.mpr hB1
        have hA2R : (#(A ∩ S₁_opt) : ℝ) ≤ 4 := by exact_mod_cast hA2
        nlinarith [(Nat.cast_nonneg (#(B ∩ S₂_opt)) : (0 : ℝ) ≤ (#(B ∩ S₂_opt) : ℝ))]
      have hnn : (0 : ℝ) ≤ (#(directedEdges D A B) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (#(A ∩ S₁_opt) : ℝ) * (#(B ∩ S₂_opt) : ℝ) := by positivity
      nlinarith
    have hle : (#(directedEdges D A B) : ℝ) ≤ Real.sqrt (16 * ((#A : ℝ) * (#B : ℝ))) :=
      Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)] at hle
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 * 4 by norm_num, Real.sqrt_mul_self (by norm_num)]
    rw [h16] at hle
    exact hle
  have h1i : #(S₁ ∩ S₁_opt) = 3 := by decide
  have h1d : #(S₁ \ S₁_opt) = 1 := by decide
  have h2i : #(S₂ ∩ S₂_opt) = 3 := by decide
  have h2d : #(S₂ \ S₂_opt) = 1 := by decide
  refine ⟨hopt, ⟨⟨3, by decide⟩, by decide⟩, ⟨⟨4, by decide⟩, by decide⟩,
    ⟨⟨7, by decide⟩, by decide⟩, ⟨⟨0, by decide⟩, by decide⟩, ?_, ?_, ?_, ?_⟩
  · rw [h1c, h1i]; norm_num
  · rw [h1c, h1d]; norm_num
  · rw [h2c, h2i]; norm_num
  · rw [h2c, h2d]; norm_num

end Section22

end Papers.arxiv_2505_12600
