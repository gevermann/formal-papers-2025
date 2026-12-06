module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs

import PaperLib.Combinatorics.Digraph.RobustCriteria
import PaperLib.Combinatorics.Digraph.RobustHamilton
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.NicePartition
import Papers.arxiv_2511_11302.NonExpanderExtend
import Papers.arxiv_2511_11302.PathAssembly
import Papers.arxiv_2511_11302.Prep
import Papers.arxiv_2511_11302.ProperPaths

/-!
# Main Ore-Type Antidirected Hamiltonicity Theorem and Non-Expander Case

Completes the formalization of Theorem 4.1 and Theorem 1.3
(`hasAntiDirectedHamiltonCycle_of_oreSum`) of
*Ore-type condition for antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`) under
standard Lean axioms:

1. **Degree bounds into `C₁` and `C₂`**: transfers `IsGoodVertex` lower bounds through the
   degree-preserving partition `C₀ \ V(P) = C₁ ∪ C₂` (`exists_degreePreserving_subset`).
2. **Non-expander extension (`exists_antidirectedHamiltonCycle_from_absorbingPath`)**:
   extends the absorbing path `P` from `exists_antidirected_absorbing_path_at_delta` through `C₁`
   to absorb `(B₀ ∪ D₀) \ V(P)` with distinct endpoints `x, y ∈ C₁`, verifies
   `δ^0(D[C₀']) ≥ 4/9 |C₀'|` on `C₀' = C₂ ∪ (C₁ \ V(P')) ∪ {x, y}`, and applies
   `Digraph.IsOriented.isRobustOutExpander_of_minSemidegree` and
   `Digraph.exists_hamilton_orientedPath_between_of_isRobustOutExpander` before closing the cycle
   with `glue_altPath_orientedPath_to_antidirectedCycle`.
3. **Non-expander theorem (`non_expander_hasAntiDirectedHamiltonCycle`)**: handles nice
   partitions of `D` or `D.reverse` via
   converse-reversal duality (`hasAntiDirectedHamiltonCycle_reverse_iff`).
4. **Main theorem (`hasAntiDirectedHamiltonCycle_of_oreSum`)**:
   combines the expander case (`hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander` at
   `γ = 1 / 6`) and `non_expander_hasAntiDirectedHamiltonCycle`.

## Main declarations

- `Papers.arxiv_2511_11302.not_hasAntiDirectedHamiltonCycle_of_odd`
- `Papers.arxiv_2511_11302.non_expander_hasAntiDirectedHamiltonCycle`
- `Papers.arxiv_2511_11302.hasAntiDirectedHamiltonCycle_of_oreSum`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 1: `hasAntiDirectedHamiltonCycle_of_oreSum`.
  - Section 2 (line 226): `not_hasAntiDirectedHamiltonCycle_of_odd`.
  - Section 4 (Theorem 4.1, lines 327–329 and 837–867):
    `non_expander_hasAntiDirectedHamiltonCycle`.

## Formalization Notes

- Theorem 4.1 (lines 327–329) assumes `Even (Fintype.card V)`
  implicitly from Theorem 1.3 and Section 2 (line 226, where the paper
  notes that every antidirected cycle has even order); `not_hasAntiDirectedHamiltonCycle_of_odd`
  verifies that no odd-order digraph admits an antidirected Hamilton cycle.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section DegreeBoundsIntoC1C2

private lemma outDegreeIn_C1_of_subset_lb {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {C₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hK_out : ∀ v : V,
      |(outDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (outDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {v : V} (h1 : (#C₀ : ℝ) - δ * (Fintype.card V : ℝ) ≤ (outDegreeIn D v C₀ : ℝ))
    (hC_rem_pos : 0 < #(C₀ \ U)) :
    (#C₁ : ℝ) - (δ + ε_rand) * (Fintype.card V : ℝ) ≤ (outDegreeIn D v C₁ : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hsplit_C : #(C₀ \ U) + #(C₀ ∩ U) = #C₀ := card_sdiff_add_card_inter C₀ U
  have hdeg_sdiff : outDegreeIn D v C₀ ≤ outDegreeIn D v (C₀ \ U) + #(C₀ ∩ U) := by
    have hsub : outNeighborsIn D v C₀ ⊆ outNeighborsIn D v (C₀ \ U) ∪ (C₀ ∩ U) := by
      intro w hw
      rw [mem_outNeighborsIn_iff] at hw
      by_cases hwU : w ∈ U
      · exact mem_union_right _ (mem_inter.mpr ⟨hw.1, hwU⟩)
      · exact mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨mem_sdiff.mpr ⟨hw.1, hwU⟩, hw.2⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hC_rem_deg : (#(C₀ \ U) : ℝ) - δ * n ≤ (outDegreeIn D v (C₀ \ U) : ℝ) := by
    have hsr : (#(C₀ \ U) : ℝ) + (#(C₀ ∩ U) : ℝ) = (#C₀ : ℝ) := by exact_mod_cast hsplit_C
    have hdr : (outDegreeIn D v C₀ : ℝ) ≤
        (outDegreeIn D v (C₀ \ U) : ℝ) + (#(C₀ ∩ U) : ℝ) := by exact_mod_cast hdeg_sdiff
    dsimp only [n] at h1 ⊢
    linarith
  let K_r : ℝ := (#C₁ : ℝ) / (#(C₀ \ U) : ℝ)
  have hCr_pos : (0 : ℝ) < (#(C₀ \ U) : ℝ) := Nat.cast_pos.mpr hC_rem_pos
  have hK0 : 0 ≤ K_r := div_nonneg (Nat.cast_nonneg _) hCr_pos.le
  have hK1 : K_r ≤ 1 := (div_le_one hCr_pos).mpr (Nat.cast_le.mpr (card_le_card hUC))
  have hK_mul : K_r * (#(C₀ \ U) : ℝ) = (#C₁ : ℝ) := div_mul_cancel₀ _ hCr_pos.ne'
  have hrand := (abs_le.mp (hK_out v)).1
  have hmul := mul_le_mul_of_nonneg_left hC_rem_deg hK0
  rw [mul_sub, hK_mul] at hmul
  have hn_nonneg : 0 ≤ δ * n := by
    have hle : (outDegreeIn D v C₀ : ℝ) ≤ (#C₀ : ℝ) :=
      Nat.cast_le.mpr (outDegreeIn_le_card D v C₀)
    dsimp only [n] at h1 ⊢
    linarith
  have hK_δ : K_r * (δ * n) ≤ δ * n := by nlinarith
  dsimp only [n] at hrand hmul hK_δ ⊢
  linarith

private lemma outDegreeIn_C1_of_good_B {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {A₀ B₀ C₀ D₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hK_out : ∀ v : V,
      |(outDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (outDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {b : V} (hbB : b ∈ B₀) (hbg : IsGoodVertex D δ A₀ B₀ C₀ D₀ b)
    (hC_rem_pos : 0 < #(C₀ \ U)) :
    (#C₁ : ℝ) - (δ + ε_rand) * (Fintype.card V : ℝ) ≤ (outDegreeIn D b C₁ : ℝ) :=
  outDegreeIn_C1_of_subset_lb hUC hK_out (hbg.2.1 hbB).1 hC_rem_pos

private lemma inDegreeIn_C1_of_good_D {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {A₀ B₀ C₀ D₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hK_in : ∀ v : V,
      |(inDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (inDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {d : V} (hdD : d ∈ D₀) (hdg : IsGoodVertex D δ A₀ B₀ C₀ D₀ d)
    (hC_rem_pos : 0 < #(C₀ \ U)) :
    (#C₁ : ℝ) - (δ + ε_rand) * (Fintype.card V : ℝ) ≤ (inDegreeIn D d C₁ : ℝ) := by
  have hswap := outDegreeIn_C1_of_subset_lb (D := D.reverse) hUC
    (fun v ↦ by simpa using hK_in v) (by simpa using (hdg.2.2.2 hdD).2.2.2) hC_rem_pos
  simpa using hswap

private lemma outDegreeIn_C1_of_good_C {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {A₀ B₀ C₀ D₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hC_inter : (#(C₀ ∩ U) : ℝ) ≤ 6 * δ * (Fintype.card V : ℝ))
    (hK_out : ∀ v : V,
      |(outDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (outDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {c : V} (hcC : c ∈ C₀) (hcg : IsGoodVertex D δ A₀ B₀ C₀ D₀ c)
    (hC_rem_pos : 0 < #(C₀ \ U)) (hδ0 : 0 ≤ δ) :
    (#C₁ : ℝ) / 2 - (7 * δ + ε_rand) * (Fintype.card V : ℝ) ≤ (outDegreeIn D c C₁ : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have h1 : (#C₀ : ℝ) / 2 - δ * n ≤ (outDegreeIn D c C₀ : ℝ) := (hcg.2.2.1 hcC).1
  have hsplit_C : #(C₀ \ U) + #(C₀ ∩ U) = #C₀ := card_sdiff_add_card_inter C₀ U
  have hsr : (#(C₀ \ U) : ℝ) + (#(C₀ ∩ U) : ℝ) = (#C₀ : ℝ) := by exact_mod_cast hsplit_C
  have hdeg_sdiff : outDegreeIn D c C₀ ≤ outDegreeIn D c (C₀ \ U) + #(C₀ ∩ U) := by
    have hsub : outNeighborsIn D c C₀ ⊆ outNeighborsIn D c (C₀ \ U) ∪ (C₀ ∩ U) := by
      intro w hw
      rw [mem_outNeighborsIn_iff] at hw
      by_cases hwU : w ∈ U
      · exact mem_union_right _ (mem_inter.mpr ⟨hw.1, hwU⟩)
      · exact mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨mem_sdiff.mpr ⟨hw.1, hwU⟩, hw.2⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hdr : (outDegreeIn D c C₀ : ℝ) ≤
      (outDegreeIn D c (C₀ \ U) : ℝ) + (#(C₀ ∩ U) : ℝ) := by exact_mod_cast hdeg_sdiff
  have hC_rem_le : (#(C₀ \ U) : ℝ) ≤ (#C₀ : ℝ) := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hC_rem_deg : (#(C₀ \ U) : ℝ) / 2 - 7 * δ * n ≤ (outDegreeIn D c (C₀ \ U) : ℝ) := by
    dsimp only [n] at hC_inter h1 ⊢
    linarith
  let K_r : ℝ := (#C₁ : ℝ) / (#(C₀ \ U) : ℝ)
  have hCr_pos : (0 : ℝ) < (#(C₀ \ U) : ℝ) := Nat.cast_pos.mpr hC_rem_pos
  have hK0 : 0 ≤ K_r := div_nonneg (Nat.cast_nonneg _) hCr_pos.le
  have hK1 : K_r ≤ 1 := (div_le_one hCr_pos).mpr (Nat.cast_le.mpr (card_le_card hUC))
  have hK_mul : K_r * (#(C₀ \ U) : ℝ) = (#C₁ : ℝ) := div_mul_cancel₀ _ hCr_pos.ne'
  have hrand := (abs_le.mp (hK_out c)).1
  have hmul := mul_le_mul_of_nonneg_left hC_rem_deg hK0
  have h_half : K_r * ((#(C₀ \ U) : ℝ) / 2) = (#C₁ : ℝ) / 2 := by
    calc K_r * ((#(C₀ \ U) : ℝ) / 2) = (K_r * (#(C₀ \ U) : ℝ)) / 2 := by ring
      _ = (#C₁ : ℝ) / 2 := by rw [hK_mul]
  have hδn_nn : 0 ≤ δ * n := mul_nonneg hδ0 (Nat.cast_nonneg _)
  have h_err : K_r * (7 * δ * n) ≤ 7 * δ * n := by nlinarith
  dsimp only [n] at hrand hmul h_err ⊢
  linarith

private lemma outDegreeIn_C2_of_subset_lb {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {C₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hC_inter : (#(C₀ ∩ U) : ℝ) ≤ 6 * δ * (Fintype.card V : ℝ))
    (hK_out2 : ∀ v : V,
      |(outDegreeIn D v ((C₀ \ U) \ C₁) : ℝ) -
        (1 - (#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (outDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {v : V} (h1 : (#C₀ : ℝ) / 2 - δ * (Fintype.card V : ℝ) ≤ (outDegreeIn D v C₀ : ℝ))
    (hC_rem_pos : 0 < #(C₀ \ U)) (hδ0 : 0 ≤ δ) :
    (#((C₀ \ U) \ C₁) : ℝ) / 2 - (7 * δ + ε_rand) * (Fintype.card V : ℝ) ≤
      (outDegreeIn D v ((C₀ \ U) \ C₁) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hsplit_C : #(C₀ \ U) + #(C₀ ∩ U) = #C₀ := card_sdiff_add_card_inter C₀ U
  have hsr : (#(C₀ \ U) : ℝ) + (#(C₀ ∩ U) : ℝ) = (#C₀ : ℝ) := by exact_mod_cast hsplit_C
  have hdeg_sdiff : outDegreeIn D v C₀ ≤ outDegreeIn D v (C₀ \ U) + #(C₀ ∩ U) := by
    have hsub : outNeighborsIn D v C₀ ⊆ outNeighborsIn D v (C₀ \ U) ∪ (C₀ ∩ U) := by
      intro w hw
      rw [mem_outNeighborsIn_iff] at hw
      by_cases hwU : w ∈ U
      · exact mem_union_right _ (mem_inter.mpr ⟨hw.1, hwU⟩)
      · exact mem_union_left _ (mem_outNeighborsIn_iff.mpr ⟨mem_sdiff.mpr ⟨hw.1, hwU⟩, hw.2⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hdr : (outDegreeIn D v C₀ : ℝ) ≤
      (outDegreeIn D v (C₀ \ U) : ℝ) + (#(C₀ ∩ U) : ℝ) := by exact_mod_cast hdeg_sdiff
  have hC_rem_le : (#(C₀ \ U) : ℝ) ≤ (#C₀ : ℝ) := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hC_rem_deg : (#(C₀ \ U) : ℝ) / 2 - 7 * δ * n ≤ (outDegreeIn D v (C₀ \ U) : ℝ) := by
    dsimp only [n] at hC_inter h1 ⊢
    linarith
  let K_r : ℝ := (#C₁ : ℝ) / (#(C₀ \ U) : ℝ)
  have hCr_pos : (0 : ℝ) < (#(C₀ \ U) : ℝ) := Nat.cast_pos.mpr hC_rem_pos
  have hK0 : 0 ≤ K_r := div_nonneg (Nat.cast_nonneg _) hCr_pos.le
  have hK1 : K_r ≤ 1 := (div_le_one hCr_pos).mpr (Nat.cast_le.mpr (card_le_card hUC))
  have h1K0 : 0 ≤ 1 - K_r := sub_nonneg.mpr hK1
  have h1K1 : 1 - K_r ≤ 1 := by linarith
  have hK_mul : K_r * (#(C₀ \ U) : ℝ) = (#C₁ : ℝ) := div_mul_cancel₀ _ hCr_pos.ne'
  have hC2_card : #((C₀ \ U) \ C₁) + #C₁ = #(C₀ \ U) := card_sdiff_add_card_eq_card hUC
  have h1K_mul : (1 - K_r) * (#(C₀ \ U) : ℝ) = (#((C₀ \ U) \ C₁) : ℝ) := by
    have hcr : (#((C₀ \ U) \ C₁) : ℝ) + (#C₁ : ℝ) = (#(C₀ \ U) : ℝ) := by exact_mod_cast hC2_card
    have hlin : (1 - K_r) * (#(C₀ \ U) : ℝ) = (#(C₀ \ U) : ℝ) - K_r * (#(C₀ \ U) : ℝ) := by ring
    linarith
  have hrand := (abs_le.mp (hK_out2 v)).1
  have hmul := mul_le_mul_of_nonneg_left hC_rem_deg h1K0
  have h_half : (1 - K_r) * ((#(C₀ \ U) : ℝ) / 2) = (#((C₀ \ U) \ C₁) : ℝ) / 2 := by
    calc (1 - K_r) * ((#(C₀ \ U) : ℝ) / 2) = ((1 - K_r) * (#(C₀ \ U) : ℝ)) / 2 := by ring
      _ = (#((C₀ \ U) \ C₁) : ℝ) / 2 := by rw [h1K_mul]
  have hδn_nn : 0 ≤ δ * n := mul_nonneg hδ0 (Nat.cast_nonneg _)
  have h_err : (1 - K_r) * (7 * δ * n) ≤ 7 * δ * n := by nlinarith
  dsimp only [n] at hrand hmul h_err ⊢
  linarith

private lemma outDegreeIn_C2_of_good_C {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {A₀ B₀ C₀ D₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hC_inter : (#(C₀ ∩ U) : ℝ) ≤ 6 * δ * (Fintype.card V : ℝ))
    (hK_out2 : ∀ v : V,
      |(outDegreeIn D v ((C₀ \ U) \ C₁) : ℝ) -
        (1 - (#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (outDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {c : V} (hcC : c ∈ C₀) (hcg : IsGoodVertex D δ A₀ B₀ C₀ D₀ c)
    (hC_rem_pos : 0 < #(C₀ \ U)) (hδ0 : 0 ≤ δ) :
    (#((C₀ \ U) \ C₁) : ℝ) / 2 - (7 * δ + ε_rand) * (Fintype.card V : ℝ) ≤
      (outDegreeIn D c ((C₀ \ U) \ C₁) : ℝ) :=
  outDegreeIn_C2_of_subset_lb hUC hC_inter hK_out2 (hcg.2.2.1 hcC).1 hC_rem_pos hδ0

private lemma inDegreeIn_C2_of_good_C {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {δ ε_rand : ℝ} {A₀ B₀ C₀ D₀ C₁ U : Finset V}
    (hUC : C₁ ⊆ C₀ \ U)
    (hC_inter : (#(C₀ ∩ U) : ℝ) ≤ 6 * δ * (Fintype.card V : ℝ))
    (hK_in2 : ∀ v : V,
      |(inDegreeIn D v ((C₀ \ U) \ C₁) : ℝ) -
        (1 - (#C₁ : ℝ) / (#(C₀ \ U) : ℝ)) * (inDegreeIn D v (C₀ \ U) : ℝ)| ≤
          ε_rand * (Fintype.card V : ℝ))
    {c : V} (hcC : c ∈ C₀) (hcg : IsGoodVertex D δ A₀ B₀ C₀ D₀ c)
    (hC_rem_pos : 0 < #(C₀ \ U)) (hδ0 : 0 ≤ δ) :
    (#((C₀ \ U) \ C₁) : ℝ) / 2 - (7 * δ + ε_rand) * (Fintype.card V : ℝ) ≤
      (inDegreeIn D c ((C₀ \ U) \ C₁) : ℝ) := by
  have hswap := outDegreeIn_C2_of_subset_lb (D := D.reverse) hUC hC_inter
    (fun v ↦ by simpa using hK_in2 v)
    (by simpa using (hcg.2.2.1 hcC).2.1) hC_rem_pos hδ0
  simpa using hswap

end DegreeBoundsIntoC1C2

section NonExpanderMain

private lemma extend_absorbingPath_to_C1_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {A₀ B₀ C₀ D₀ C₁ : Finset V}
    {k : ℕ} {P : Fin (k + 1) → V}
    (hpart : IsPartition4 A₀ B₀ C₀ D₀)
    (hn_big : 300000 ≤ Fintype.card V)
    (hP_ev : Even k) (hP : IsAltPath D.reverse k P)
    (hA_cov : A₀ ⊆ univ.image P)
    (hBad_cov : ∀ v : V, IsBadVertex D (1 / 100000000) A₀ B₀ C₀ D₀ v → v ∈ univ.image P)
    (hP0_D : P 0 ∈ D₀) (hP0_g : IsGoodVertex D (1 / 100000000) A₀ B₀ C₀ D₀ (P 0))
    (hPlast_D : P (Fin.last k) ∈ D₀)
    (hPlast_g : IsGoodVertex D (1 / 100000000) A₀ B₀ C₀ D₀ (P (Fin.last k)))
    (hC₁_sub : C₁ ⊆ C₀ \ univ.image P)
    (hC₁_lb_Rn : (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) +
      (Fintype.card V : ℝ) / 5000 ≤ (#C₁ : ℝ))
    (hK_deg : ∀ v : V,
      |(outDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ univ.image P) : ℝ)) * (outDegreeIn D v (C₀ \ univ.image P) : ℝ)| ≤
          (1 / 100000000 : ℝ) * (Fintype.card V : ℝ) ∧
      |(inDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ univ.image P) : ℝ)) * (inDegreeIn D v (C₀ \ univ.image P) : ℝ)| ≤
          (1 / 100000000 : ℝ) * (Fintype.card V : ℝ))
    (hC_inter : (#(C₀ ∩ univ.image P) : ℝ) ≤ 6 * (1 / 100000000 : ℝ) * (Fintype.card V : ℝ))
    (hC_rem_pos : 0 < #(C₀ \ univ.image P)) :
    ∃ (L : ℕ) (P' : Fin (L + 1) → V),
      2 ≤ L ∧ IsAltPath D L P' ∧ P' 0 ∈ C₁ ∧ P' (Fin.last L) ∈ C₁ ∧
      P' 0 ≠ P' (Fin.last L) ∧
      A₀ ∪ B₀ ∪ D₀ ∪ univ.image P ⊆ univ.image P' ∧
      univ.image P' ⊆ univ.image P ∪ (D₀ \ univ.image P) ∪ (B₀ \ univ.image P) ∪ C₁ ∧
      #(B₀ \ univ.image P) + #(D₀ \ univ.image P) ≤ #(univ.image P' ∩ C₁) := by
  let δ : ℝ := 1 / 100000000
  let ε_rand : ℝ := 1 / 100000000
  let n : ℝ := (Fintype.card V : ℝ)
  let R_B : Finset V := B₀ \ univ.image P
  let R_D : Finset V := D₀ \ univ.image P
  have hn_r : (300000 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_big
  have hC₁_lb_n : n / 5000 ≤ (#C₁ : ℝ) := by
    have hnn1 : (0 : ℝ) ≤ (#(B₀ \ univ.image P) : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (#(D₀ \ univ.image P) : ℝ) := Nat.cast_nonneg _
    dsimp only [n]
    linarith [hC₁_lb_Rn]
  have hC₁_sub_C₀ : C₁ ⊆ C₀ := hC₁_sub.trans sdiff_subset
  have hC₁_disj_P : Disjoint C₁ (univ.image P) :=
    disjoint_of_subset_left hC₁_sub disjoint_sdiff_self_left
  have hC₁_disj_B₀ : Disjoint C₁ B₀ := disjoint_of_subset_left hC₁_sub_C₀ hpart.disj_BC.symm
  have hC₁_disj_D₀ : Disjoint C₁ D₀ := disjoint_of_subset_left hC₁_sub_C₀ hpart.disj_CD
  have hD_in : ∀ d ∈ D₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ d →
      #R_B + #R_D + 10 ≤ inDegreeIn D d C₁ := by
    intro d hd hdg
    have h1 := inDegreeIn_C1_of_good_D hC₁_sub (fun v ↦ (hK_deg v).2) hd hdg hC_rem_pos
    have hnat : (#R_B : ℝ) + (#R_D : ℝ) + 10 ≤ (inDegreeIn D d C₁ : ℝ) := by
      dsimp only [δ, ε_rand, n, R_B, R_D] at h1 hn_r ⊢
      linarith [h1, hC₁_lb_Rn, hn_r]
    exact_mod_cast hnat
  have hB_out : ∀ b ∈ B₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ b →
      #R_B + #R_D + 10 ≤ outDegreeIn D b C₁ := by
    intro b hb hbg
    have h1 := outDegreeIn_C1_of_good_B hC₁_sub (fun v ↦ (hK_deg v).1) hb hbg hC_rem_pos
    have hnat : (#R_B : ℝ) + (#R_D : ℝ) + 10 ≤ (outDegreeIn D b C₁ : ℝ) := by
      dsimp only [δ, ε_rand, n, R_B, R_D] at h1 hn_r ⊢
      linarith [h1, hC₁_lb_Rn, hn_r]
    exact_mod_cast hnat
  have hD_pair : ∀ d₁ ∈ D₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ d₁ →
      ∀ d₂ ∈ D₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ d₂ →
      #R_B + #R_D + 10 ≤ #(inNeighborsIn D d₁ C₁ ∩ inNeighborsIn D d₂ C₁) := by
    intro d₁ hd₁ hg₁ d₂ hd₂ hg₂
    have h1 := inDegreeIn_C1_of_good_D hC₁_sub (fun v ↦ (hK_deg v).2) hd₁ hg₁ hC_rem_pos
    have h2 := inDegreeIn_C1_of_good_D hC₁_sub (fun v ↦ (hK_deg v).2) hd₂ hg₂ hC_rem_pos
    have hi : inDegreeIn D d₁ C₁ + inDegreeIn D d₂ C₁ ≤
        #(inNeighborsIn D d₁ C₁ ∩ inNeighborsIn D d₂ C₁) + #C₁ :=
      card_commonInNeighbors_ge D C₁ d₁ d₂
    have hir : (inDegreeIn D d₁ C₁ : ℝ) + (inDegreeIn D d₂ C₁ : ℝ) ≤
        (#(inNeighborsIn D d₁ C₁ ∩ inNeighborsIn D d₂ C₁) : ℝ) + (#C₁ : ℝ) := by exact_mod_cast hi
    have hnat : (#R_B : ℝ) + (#R_D : ℝ) + 10 ≤
        (#(inNeighborsIn D d₁ C₁ ∩ inNeighborsIn D d₂ C₁) : ℝ) := by
      dsimp only [δ, ε_rand, n, R_B, R_D] at h1 h2 hn_r ⊢
      linarith [h1, h2, hir, hC₁_lb_Rn, hn_r]
    exact_mod_cast hnat
  have hB_pair : ∀ b₁ ∈ B₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ b₁ →
      ∀ b₂ ∈ B₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ b₂ →
      #R_B + #R_D + 10 ≤ #(outNeighborsIn D b₁ C₁ ∩ outNeighborsIn D b₂ C₁) := by
    intro b₁ hb₁ hg₁ b₂ hb₂ hg₂
    have h1 := outDegreeIn_C1_of_good_B hC₁_sub (fun v ↦ (hK_deg v).1) hb₁ hg₁ hC_rem_pos
    have h2 := outDegreeIn_C1_of_good_B hC₁_sub (fun v ↦ (hK_deg v).1) hb₂ hg₂ hC_rem_pos
    have hi : outDegreeIn D b₁ C₁ + outDegreeIn D b₂ C₁ ≤
        #(outNeighborsIn D b₁ C₁ ∩ outNeighborsIn D b₂ C₁) + #C₁ :=
      card_commonOutNeighbors_ge D C₁ b₁ b₂
    have hir : (outDegreeIn D b₁ C₁ : ℝ) + (outDegreeIn D b₂ C₁ : ℝ) ≤
        (#(outNeighborsIn D b₁ C₁ ∩ outNeighborsIn D b₂ C₁) : ℝ) + (#C₁ : ℝ) := by
      exact_mod_cast hi
    have hnat : (#R_B : ℝ) + (#R_D : ℝ) + 10 ≤
        (#(outNeighborsIn D b₁ C₁ ∩ outNeighborsIn D b₂ C₁) : ℝ) := by
      dsimp only [δ, ε_rand, n, R_B, R_D] at h1 h2 hn_r ⊢
      linarith [h1, h2, hir, hC₁_lb_Rn, hn_r]
    exact_mod_cast hnat
  have hCB_pair : ∀ c₁ ∈ C₁, ∀ b₁ ∈ B₀, IsGoodVertex D δ A₀ B₀ C₀ D₀ b₁ →
      10 ≤ #(outNeighborsIn D c₁ C₁ ∩ outNeighborsIn D b₁ C₁) := by
    intro c₁ hc₁ b₁ hb₁ hbg
    have hc₁_good : IsGoodVertex D δ A₀ B₀ C₀ D₀ c₁ := by
      by_contra hbad
      exact disjoint_left.mp hC₁_disj_P hc₁ (hBad_cov c₁ hbad)
    have h1 := outDegreeIn_C1_of_good_C hC₁_sub hC_inter (fun v ↦ (hK_deg v).1)
      (hC₁_sub_C₀ hc₁) hc₁_good hC_rem_pos (by norm_num)
    have h2 := outDegreeIn_C1_of_good_B hC₁_sub (fun v ↦ (hK_deg v).1) hb₁ hbg hC_rem_pos
    have hi : outDegreeIn D c₁ C₁ + outDegreeIn D b₁ C₁ ≤
        #(outNeighborsIn D c₁ C₁ ∩ outNeighborsIn D b₁ C₁) + #C₁ :=
      card_commonOutNeighbors_ge D C₁ c₁ b₁
    have hir : (outDegreeIn D c₁ C₁ : ℝ) + (outDegreeIn D b₁ C₁ : ℝ) ≤
        (#(outNeighborsIn D c₁ C₁ ∩ outNeighborsIn D b₁ C₁) : ℝ) + (#C₁ : ℝ) := by
      exact_mod_cast hi
    have hnat : (10 : ℝ) ≤ (#(outNeighborsIn D c₁ C₁ ∩ outNeighborsIn D b₁ C₁) : ℝ) := by
      dsimp only [δ, ε_rand, n] at h1 h2 hC₁_lb_n hn_r ⊢
      linarith
    exact_mod_cast hnat
  have hx_ne : (inNeighborsIn D (P 0) C₁).Nonempty := by
    rw [← card_pos]
    have h1 := hD_in (P 0) hP0_D hP0_g
    rw [inDegreeIn_def] at h1
    omega
  obtain ⟨x, hx⟩ := hx_ne
  rw [mem_inNeighborsIn_iff] at hx
  obtain ⟨hxC₁, hx_adj⟩ := hx
  have hx_not_P : x ∉ univ.image P := disjoint_left.mp hC₁_disj_P hxC₁
  let P_x : Fin (k + 2) → V := prependVertex x P
  have hx_not_idx : ∀ j : Fin (k + 1), P j ≠ x := fun j h ↦
    hx_not_P (h ▸ mem_image_of_mem P (mem_univ j))
  have hPx_alt : IsAltPath D (k + 1) P_x := by
    simpa using hP.prepend_out hx_not_idx (by simpa [Digraph.reverse_adj] using hx_adj)
  have hPx_odd : Odd (k + 1) := hP_ev.add_one
  have hPx_0 : P_x 0 = x := rfl
  have hPx_last : P_x (Fin.last (k + 1)) = P (Fin.last k) := prependVertex_last x P
  have hPx_img : univ.image P_x = insert x (univ.image P) := image_prependVertex x P
  have hPx_inter_C₁ : univ.image P_x ∩ C₁ = {x} := by
    rw [hPx_img]
    ext z
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | hzP, hzC⟩
      · rfl
      · exact False.elim (disjoint_left.mp hC₁_disj_P hzC hzP)
    · rintro rfl
      exact ⟨Or.inl rfl, hxC₁⟩
  have hPx_inter_card : #(univ.image P_x ∩ C₁) = 1 := by rw [hPx_inter_C₁, card_singleton]
  have hRD_good : ∀ d ∈ R_D ∪ {P (Fin.last k)}, d ∈ D₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ d := by
    intro d hd
    rcases mem_union.mp hd with hdR | hdL
    · have hds := mem_sdiff.mp hdR
      refine ⟨hds.1, ?_⟩
      by_contra hbad
      exact hds.2 (hBad_cov d hbad)
    · rw [mem_singleton.mp hdL]
      exact ⟨hPlast_D, hPlast_g⟩
  have hRB_good : ∀ b ∈ R_B, b ∈ B₀ ∧ IsGoodVertex D δ A₀ B₀ C₀ D₀ b := by
    intro b hb
    have hbs := mem_sdiff.mp hb
    refine ⟨hbs.1, ?_⟩
    by_contra hbad
    exact hbs.2 (hBad_cov b hbad)
  by_cases hRB_empty : R_B = ∅
  · have hRD_disj_Px : Disjoint R_D (univ.image P_x) := by
      rw [hPx_img, disjoint_insert_right]
      exact ⟨fun h ↦ disjoint_left.mp hC₁_disj_D₀ hxC₁ (mem_sdiff.mp h).1,
        disjoint_sdiff_self_left⟩
    obtain ⟨k₁, P₁, hk₁_odd, hP₁, hP₁_0, hP₁_lastD, hP₁_end_mem, hP₁_cov, hP₁_sub, _, hP₁_C₁⟩ :=
      extend_odd_altPath_covering_D_subset hC₁_disj_D₀ sdiff_subset (empty_subset C₁)
        hPx_alt hPx_odd (by simpa [hPx_last] using hPlast_D) hRD_disj_Px (disjoint_empty_left _)
        (fun d₁ hd₁ d₂ hd₂ ↦ by
          rw [hPx_last] at hd₁ hd₂
          obtain ⟨hd₁D, hd₁g⟩ := hRD_good d₁ hd₁
          obtain ⟨hd₂D, hd₂g⟩ := hRD_good d₂ hd₂
          have hp := hD_pair d₁ hd₁D hd₁g d₂ hd₂D hd₂g
          dsimp only [R_B, R_D] at hp
          rw [hPx_inter_card, card_empty]
          omega)
    have hP₁_last_good : IsGoodVertex D δ A₀ B₀ C₀ D₀ (P₁ (Fin.last k₁)) := by
      rw [hPx_last] at hP₁_end_mem
      exact (hRD_good _ hP₁_end_mem).2
    have hy_ne : (inNeighborsIn D (P₁ (Fin.last k₁)) C₁ \ (univ.image P₁ ∩ C₁)).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := inNeighborsIn D (P₁ (Fin.last k₁)) C₁) (t := univ.image P₁ ∩ C₁)
      have h2 := hD_in (P₁ (Fin.last k₁)) hP₁_lastD hP₁_last_good
      rw [inDegreeIn_def] at h2
      rw [hP₁_C₁, hPx_inter_card] at h1
      dsimp only [R_B, R_D] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_inNeighborsIn_iff] at hy
    obtain ⟨⟨hyC₁, hy_adj⟩, hy_not_P₁C⟩ := hy
    have hy_not_P₁ : y ∉ univ.image P₁ := fun hm ↦ hy_not_P₁C ⟨hm, hyC₁⟩
    let P' := appendVertex P₁ y
    have hP' : IsAltPath D (k₁ + 1) P' :=
      hP₁.append_in_of_odd hk₁_odd (fun j h ↦ hy_not_P₁ (h ▸ mem_image_of_mem P₁ (mem_univ j)))
        hy_adj
    have hP'_img : univ.image P' = insert y (univ.image P₁) := image_appendVertex P₁ y
    have hxy : P' 0 ≠ P' (Fin.last (k₁ + 1)) := by
      simp only [P', appendVertex_zero, appendVertex_last, hP₁_0]
      intro heq
      apply hy_not_P₁
      rw [← heq]
      exact hP₁_cov (mem_union_left _ (mem_image_of_mem P_x (mem_univ 0)))
    refine ⟨k₁ + 1, P', by have := hk₁_odd.pos; omega, hP', ?_, ?_, hxy, ?_, ?_, ?_⟩
    · dsimp only [P']; rw [appendVertex_zero, hP₁_0, hPx_0]; exact hxC₁
    · simp [P', hyC₁]
    · intro v hv
      rw [hP'_img]
      apply mem_insert_of_mem
      apply hP₁_cov
      simp only [mem_union] at hv
      rcases hv with ((hvA | hvB) | hvD) | hvP
      · exact mem_union_left _ (hPx_img ▸ mem_insert_of_mem (hA_cov hvA))
      · by_cases hvP' : v ∈ univ.image P
        · exact mem_union_left _ (hPx_img ▸ mem_insert_of_mem hvP')
        · exact absurd (mem_sdiff.mpr ⟨hvB, hvP'⟩) (by change _ ∉ R_B; rw [hRB_empty]; simp)
      · by_cases hvP' : v ∈ univ.image P
        · exact mem_union_left _ (hPx_img ▸ mem_insert_of_mem hvP')
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hvD, hvP'⟩)
      · exact mem_union_left _ (hPx_img ▸ mem_insert_of_mem hvP)
    · intro v hv
      rw [hP'_img, mem_insert] at hv
      rcases hv with rfl | hv₁
      · exact mem_union_right _ hyC₁
      · rcases mem_union.mp (hP₁_sub hv₁) with hPR | hC
        · rcases mem_union.mp hPR with hPx | hRD
          · rw [hPx_img, mem_insert] at hPx
            rcases hPx with rfl | hP'
            · exact mem_union_right _ hxC₁
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hP'))
          · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hRD))
        · exact mem_union_right _ hC
    · have hsub : univ.image P₁ ∩ C₁ ⊆ univ.image P' ∩ C₁ := by
        intro z hz
        exact mem_inter.mpr ⟨hP'_img ▸ mem_insert_of_mem (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      have hy_in : y ∈ univ.image P' ∩ C₁ :=
        mem_inter.mpr ⟨hP'_img ▸ mem_insert_self y _, hyC₁⟩
      have hssub : univ.image P₁ ∩ C₁ ⊂ univ.image P' ∩ C₁ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hy_not_P₁C (mem_inter.mp (h ▸ hy_in))⟩
      have hc := card_lt_card hssub
      change #R_B + #(D₀ \ univ.image P) ≤ #(univ.image P' ∩ C₁)
      rw [hRB_empty, card_empty, zero_add]
      omega
  · obtain ⟨b₁, hb₁_RB⟩ := nonempty_iff_ne_empty.mpr hRB_empty
    obtain ⟨hb₁_B₀, hb₁_g⟩ := hRB_good b₁ hb₁_RB
    let R_B' : Finset V := R_B.erase b₁
    let d_end : V := if h : R_D.Nonempty then h.choose else P (Fin.last k)
    let R_D' : Finset V := if R_D.Nonempty then R_D.erase d_end else ∅
    have hd_end_mem : d_end ∈ R_D ∪ {P (Fin.last k)} := by
      by_cases h : R_D.Nonempty
      · simp only [d_end, h, ↓reduceDIte]
        exact mem_union_left _ h.choose_spec
      · simp only [d_end, h, ↓reduceDIte]
        exact mem_union_right _ (mem_singleton_self _)
    obtain ⟨hd_end_D₀, hd_end_g⟩ := hRD_good d_end hd_end_mem
    have hc₁_ne : (inNeighborsIn D d_end C₁ \ {x}).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card (s := inNeighborsIn D d_end C₁) (t := {x})
      have h2 := hD_in d_end hd_end_D₀ hd_end_g
      rw [card_singleton] at h1
      rw [inDegreeIn_def] at h2
      omega
    obtain ⟨c₁, hc₁⟩ := hc₁_ne
    rw [mem_sdiff, mem_singleton, mem_inNeighborsIn_iff] at hc₁
    obtain ⟨⟨hc₁_C₁, hc₁_dend⟩, hc₁_ne_x⟩ := hc₁
    have hc_ne : ((outNeighborsIn D c₁ C₁ ∩ outNeighborsIn D b₁ C₁) \ {x, c₁}).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := outNeighborsIn D c₁ C₁ ∩ outNeighborsIn D b₁ C₁) (t := {x, c₁})
      have h2 := hCB_pair c₁ hc₁_C₁ b₁ hb₁_B₀ hb₁_g
      have hc2 : #({x, c₁} : Finset V) ≤ 2 := card_le_two
      omega
    obtain ⟨c, hc⟩ := hc_ne
    rw [mem_sdiff, mem_insert, mem_singleton, not_or, mem_inter,
      mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hc
    obtain ⟨⟨⟨hc_C₁, hc₁_c⟩, ⟨_, hb₁_c⟩⟩, hc_ne_x, hc_ne_c₁⟩ := hc
    have hRD'_sub : R_D' ⊆ R_D := by
      by_cases h : R_D.Nonempty <;> simp [R_D', h, erase_subset]
    have hRD'_disj_Px : Disjoint R_D' (univ.image P_x) := by
      rw [hPx_img, disjoint_insert_right]
      exact ⟨fun h ↦ disjoint_left.mp hC₁_disj_D₀ hxC₁ (mem_sdiff.mp (hRD'_sub h)).1,
        disjoint_of_subset_left hRD'_sub disjoint_sdiff_self_left⟩
    have hForb_sub : ({c₁, c} : Finset V) ⊆ C₁ := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hForb_disj_Px : Disjoint ({c₁, c} : Finset V) (univ.image P_x) := by
      rw [hPx_img, disjoint_insert_right]
      refine ⟨fun h ↦ ?_, disjoint_of_subset_left hForb_sub hC₁_disj_P⟩
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h <;> [exact hc₁_ne_x h.symm; exact hc_ne_x h.symm]
    obtain ⟨k₁, P₁, hk₁_odd, hP₁, hP₁_0, hP₁_lastD, hP₁_end_mem, hP₁_cov, hP₁_sub,
        hP₁_disj_F, hP₁_C₁⟩ :=
      extend_odd_altPath_covering_D_subset hC₁_disj_D₀ (hRD'_sub.trans sdiff_subset) hForb_sub
        hPx_alt hPx_odd (by simpa [hPx_last] using hPlast_D) hRD'_disj_Px hForb_disj_Px
        (fun d₁ hd₁ d₂ hd₂ ↦ by
          rw [hPx_last] at hd₁ hd₂
          have hd₁' : d₁ ∈ R_D ∪ {P (Fin.last k)} := by
            rcases mem_union.mp hd₁ with h | h
            · exact mem_union_left _ (hRD'_sub h)
            · exact mem_union_right _ h
          have hd₂' : d₂ ∈ R_D ∪ {P (Fin.last k)} := by
            rcases mem_union.mp hd₂ with h | h
            · exact mem_union_left _ (hRD'_sub h)
            · exact mem_union_right _ h
          obtain ⟨hd₁D, hd₁g⟩ := hRD_good d₁ hd₁'
          obtain ⟨hd₂D, hd₂g⟩ := hRD_good d₂ hd₂'
          have hp := hD_pair d₁ hd₁D hd₁g d₂ hd₂D hd₂g
          have hrc : #R_D' ≤ #R_D := card_le_card hRD'_sub
          have hfc : #({c₁, c} : Finset V) ≤ 2 := card_le_two
          rw [hPx_inter_card]
          omega)
    have hPtoD : ∃ (k_D : ℕ) (P_D : Fin (k_D + 1) → V),
        Odd k_D ∧ IsAltPath D k_D P_D ∧ P_D 0 = x ∧ P_D (Fin.last k_D) = d_end ∧
        univ.image P ∪ R_D ⊆ univ.image P_D ∧
        univ.image P_D ⊆ univ.image P ∪ R_D ∪ C₁ ∧
        Disjoint ({c₁, c} : Finset V) (univ.image P_D) ∧
        #(univ.image P_D ∩ C₁) = #R_D + 1 := by
      by_cases hRD_ne : R_D.Nonempty
      · have hd_end_RD : d_end ∈ R_D := by
          simp only [d_end, hRD_ne, ↓reduceDIte]; exact hRD_ne.choose_spec
        have hRD'_eq : R_D' = R_D.erase d_end := by simp [R_D', hRD_ne]
        have hd_end_not_RD' : d_end ∉ R_D' := by rw [hRD'_eq]; exact notMem_erase d_end R_D
        have hd_end_not_P : d_end ∉ univ.image P := (mem_sdiff.mp hd_end_RD).2
        have hd_end_not_Px : d_end ∉ univ.image P_x := by
          rw [hPx_img, mem_insert, not_or]
          exact ⟨fun h ↦ disjoint_left.mp hC₁_disj_D₀ hxC₁ (h ▸ hd_end_D₀), hd_end_not_P⟩
        have hd_end_not_P₁ : d_end ∉ univ.image P₁ := fun hm ↦ by
          rcases mem_union.mp (hP₁_sub hm) with hPR | hC
          · rcases mem_union.mp hPR with hPx | hRD'
            · exact hd_end_not_Px hPx
            · exact hd_end_not_RD' hRD'
          · exact disjoint_left.mp hC₁_disj_D₀ hC hd_end_D₀
        have hP₁_last_good : IsGoodVertex D δ A₀ B₀ C₀ D₀ (P₁ (Fin.last k₁)) := by
          rw [hPx_last] at hP₁_end_mem
          rcases mem_union.mp hP₁_end_mem with h | h
          · exact (hRD_good _ (mem_union_left _ (hRD'_sub h))).2
          · exact (hRD_good _ (mem_union_right _ h)).2
        let U_D := (univ.image P₁ ∩ C₁) ∪ {c₁, c}
        have hc₀_ne : ((inNeighborsIn D (P₁ (Fin.last k₁)) C₁ ∩
            inNeighborsIn D d_end C₁) \ U_D).Nonempty := by
          rw [← card_pos]
          have h1 := card_le_card_sdiff_add_card
            (s := inNeighborsIn D (P₁ (Fin.last k₁)) C₁ ∩ inNeighborsIn D d_end C₁) (t := U_D)
          dsimp only [U_D] at h1 ⊢
          have h2 := hD_pair (P₁ (Fin.last k₁)) hP₁_lastD hP₁_last_good d_end hd_end_D₀ hd_end_g
          have hu := card_union_le (univ.image P₁ ∩ C₁) {c₁, c}
          have hfc : #({c₁, c} : Finset V) ≤ 2 := card_le_two
          have hrc : #R_D' = #R_D - 1 := by rw [hRD'_eq, card_erase_of_mem hd_end_RD]
          omega
        obtain ⟨c₀, hc₀⟩ := hc₀_ne
        rw [mem_sdiff, mem_inter, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff] at hc₀
        obtain ⟨⟨⟨hc₀_C₁, hc₀_last⟩, ⟨_, hc₀_dend⟩⟩, hc₀_not_U⟩ := hc₀
        have hc₀_not_P₁ : c₀ ∉ univ.image P₁ := fun hm ↦
          hc₀_not_U (mem_union_left _ (mem_inter.mpr ⟨hm, hc₀_C₁⟩))
        have hc₀_not_F : c₀ ∉ ({c₁, c} : Finset V) := fun hm ↦
          hc₀_not_U (mem_union_right _ hm)
        have hc₀_ne_dend : c₀ ≠ d_end := fun h ↦ disjoint_left.mp hC₁_disj_D₀ hc₀_C₁ (h ▸ hd_end_D₀)
        have hPa : IsAltPath D (k₁ + 1) (appendVertex P₁ c₀) :=
          hP₁.append_in_of_odd hk₁_odd
            (fun j h ↦ hc₀_not_P₁ (h ▸ mem_image_of_mem P₁ (mem_univ j))) hc₀_last
        have hPb : IsAltPath D (k₁ + 2) (appendVertex (appendVertex P₁ c₀) d_end) :=
          hPa.append_out_of_even hk₁_odd.add_one
            (fun j h ↦ by
              have hm : appendVertex P₁ c₀ j ∈ univ.image (appendVertex P₁ c₀) :=
                mem_image_of_mem _ (mem_univ j)
              rw [image_appendVertex, mem_insert] at hm
              rcases hm with h_eq | hm'
              · exact hc₀_ne_dend (h_eq.symm.trans h)
              · exact hd_end_not_P₁ (h ▸ hm'))
            (by simpa using hc₀_dend)
        have himg : univ.image (appendVertex (appendVertex P₁ c₀) d_end) =
            insert d_end (insert c₀ (univ.image P₁)) := by
          rw [image_appendVertex, image_appendVertex]
        have hC₁_eq : univ.image (appendVertex (appendVertex P₁ c₀) d_end) ∩ C₁ =
            insert c₀ (univ.image P₁ ∩ C₁) := by
          rw [himg]
          ext z
          simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hz, hzC⟩
            · exact False.elim (disjoint_left.mp hC₁_disj_D₀ hzC hd_end_D₀)
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hzC⟩
          · rintro (rfl | ⟨hz, hzC⟩)
            · exact ⟨Or.inr (Or.inl rfl), hc₀_C₁⟩
            · exact ⟨Or.inr (Or.inr hz), hzC⟩
        have hcard_D : #R_D' + 1 = #R_D := by
          rw [hRD'_eq, card_erase_of_mem hd_end_RD]
          have hpos : 0 < #R_D := hRD_ne.card_pos
          omega
        refine ⟨k₁ + 2, appendVertex (appendVertex P₁ c₀) d_end, hk₁_odd.add_one.add_one, hPb,
          by simp [hP₁_0, hPx_0], by simp, ?_, ?_, ?_, ?_⟩
        · rw [himg]
          intro z hz
          rcases mem_union.mp hz with hzP | hzR
          · exact mem_insert_of_mem (mem_insert_of_mem
              (hP₁_cov (mem_union_left _ (hPx_img ▸ mem_insert_of_mem hzP))))
          · by_cases hzeq : z = d_end
            · subst hzeq; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem
                (hP₁_cov (mem_union_right _ (hRD'_eq ▸ mem_erase.mpr ⟨hzeq, hzR⟩))))
        · rw [himg]
          intro z hz
          simp only [mem_insert] at hz
          rcases hz with rfl | rfl | hz₁
          · exact mem_union_left _ (mem_union_right _ hd_end_RD)
          · exact mem_union_right _ hc₀_C₁
          · rcases mem_union.mp (hP₁_sub hz₁) with hPR | hC
            · rcases mem_union.mp hPR with hPx | hRD'
              · rw [hPx_img, mem_insert] at hPx
                rcases hPx with rfl | hzP
                · exact mem_union_right _ hxC₁
                · exact mem_union_left _ (mem_union_left _ hzP)
              · exact mem_union_left _ (mem_union_right _ (hRD'_sub hRD'))
            · exact mem_union_right _ hC
        · rw [himg, disjoint_insert_right, disjoint_insert_right]
          exact ⟨fun h ↦ disjoint_left.mp hC₁_disj_D₀ (hForb_sub h) hd_end_D₀,
            hc₀_not_F, hP₁_disj_F⟩
        · rw [hC₁_eq, card_insert_of_notMem (fun h ↦ hc₀_not_P₁ (mem_inter.mp h).1), hP₁_C₁,
            hPx_inter_card]
          omega
      · have hRD_emp : R_D = ∅ := not_nonempty_iff_eq_empty.mp hRD_ne
        have hRD'_emp : R_D' = ∅ := by simp [R_D', hRD_ne]
        have hd_end_eq : d_end = P (Fin.last k) := by simp [d_end, hRD_ne]
        have hP₁_last_eq : P₁ (Fin.last k₁) = d_end := by
          rw [hRD'_emp, hPx_last, empty_union, mem_singleton] at hP₁_end_mem
          rw [hd_end_eq, hP₁_end_mem]
        refine ⟨k₁, P₁, hk₁_odd, hP₁, by rw [hP₁_0, hPx_0], hP₁_last_eq, ?_, ?_, hP₁_disj_F, ?_⟩
        · intro z hz
          rw [hRD_emp, union_empty] at hz
          exact hP₁_cov (mem_union_left _ (hPx_img ▸ mem_insert_of_mem hz))
        · intro z hz
          rcases mem_union.mp (hP₁_sub hz) with hPR | hC
          · rcases mem_union.mp hPR with hPx | hRD'
            · rw [hPx_img, mem_insert] at hPx
              rcases hPx with rfl | hzP
              · exact mem_union_right _ hxC₁
              · exact mem_union_left _ (mem_union_left _ hzP)
            · rw [hRD'_emp] at hRD'; exact False.elim (notMem_empty _ hRD')
          · exact mem_union_right _ hC
        · rw [hP₁_C₁, hPx_inter_card, hRD'_emp, hRD_emp, card_empty]
    obtain ⟨k_D, P_D, hk_D_odd, hP_D, hPD_0, hPD_last, hPD_cov, hPD_sub, hPD_disj_F, hPD_C₁⟩ :=
      hPtoD
    have hc₁_not_PD : c₁ ∉ univ.image P_D :=
      disjoint_left.mp hPD_disj_F (mem_insert_self _ _)
    have hc_not_PD : c ∉ univ.image P_D :=
      disjoint_left.mp hPD_disj_F (mem_insert_of_mem (mem_singleton_self _))
    have hb₁_not_PD : b₁ ∉ univ.image P_D := by
      intro hm
      have hb₁_not_P : b₁ ∉ univ.image P := (mem_sdiff.mp hb₁_RB).2
      rcases mem_union.mp (hPD_sub hm) with hPR | hC
      · rcases mem_union.mp hPR with hP | hRD
        · exact hb₁_not_P hP
        · exact disjoint_left.mp hpart.disj_BD hb₁_B₀ (mem_sdiff.mp hRD).1
      · exact disjoint_left.mp hC₁_disj_B₀ hC hb₁_B₀
    have hP_c₁ : IsAltPath D (k_D + 1) (appendVertex P_D c₁) :=
      hP_D.append_in_of_odd hk_D_odd
        (fun j h ↦ hc₁_not_PD (h ▸ mem_image_of_mem P_D (mem_univ j)))
        (by simpa [hPD_last] using hc₁_dend)
    have hP_c : IsAltPath D (k_D + 2) (appendVertex (appendVertex P_D c₁) c) :=
      hP_c₁.append_out_of_even hk_D_odd.add_one
        (fun j h ↦ by
          have hm : appendVertex P_D c₁ j ∈ univ.image (appendVertex P_D c₁) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with h_eq | hm'
          · exact hc_ne_c₁ (h.symm.trans h_eq)
          · exact hc_not_PD (h ▸ hm'))
        (by simpa using hc₁_c)
    have hP_b₁ : IsAltPath D (k_D + 3) (appendVertex (appendVertex (appendVertex P_D c₁) c) b₁) :=
      hP_c.append_in_of_odd hk_D_odd.add_one.add_one
        (fun j h ↦ by
          have hm : appendVertex (appendVertex P_D c₁) c j ∈
              univ.image (appendVertex (appendVertex P_D c₁) c) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, image_appendVertex, mem_insert, mem_insert] at hm
          rcases hm with h_eq | h_eq | hm'
          · exact disjoint_left.mp hC₁_disj_B₀ hc_C₁ ((h.symm.trans h_eq) ▸ hb₁_B₀)
          · exact disjoint_left.mp hC₁_disj_B₀ hc₁_C₁ ((h.symm.trans h_eq) ▸ hb₁_B₀)
          · exact hb₁_not_PD (h ▸ hm'))
        (by simpa using hb₁_c)
    let P_b₁ := appendVertex (appendVertex (appendVertex P_D c₁) c) b₁
    have hPb₁_last : P_b₁ (Fin.last (k_D + 3)) = b₁ := by
      change appendVertex (appendVertex (appendVertex P_D c₁) c) b₁
        (Fin.last ((k_D + 2) + 1)) = b₁
      exact appendVertex_last _ b₁
    have hPb₁_ev : Even (k_D + 3) := by
      obtain ⟨a, ha⟩ := hk_D_odd
      exact ⟨a + 2, by omega⟩
    have hPb₁_img : univ.image P_b₁ = insert b₁ (insert c (insert c₁ (univ.image P_D))) := by
      simp only [P_b₁, image_appendVertex]
    have hPb₁_C₁ : univ.image P_b₁ ∩ C₁ = insert c (insert c₁ (univ.image P_D ∩ C₁)) := by
      rw [hPb₁_img]
      ext z
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | rfl | rfl | hz, hzC⟩
        · exact False.elim (disjoint_left.mp hC₁_disj_B₀ hzC hb₁_B₀)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hz, hzC⟩)
      · rintro (rfl | rfl | ⟨hz, hzC⟩)
        · exact ⟨Or.inr (Or.inl rfl), hc_C₁⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hc₁_C₁⟩
        · exact ⟨Or.inr (Or.inr (Or.inr hz)), hzC⟩
    have hPb₁_C₁_card : #(univ.image P_b₁ ∩ C₁) = #R_D + 3 := by
      have hc₁_not_inter : c₁ ∉ univ.image P_D ∩ C₁ := fun h ↦ hc₁_not_PD (mem_inter.mp h).1
      have hc_not_inter : c ∉ insert c₁ (univ.image P_D ∩ C₁) := by
        simp only [mem_insert, mem_inter, not_or, not_and]
        exact ⟨hc_ne_c₁, fun h _ ↦ hc_not_PD h⟩
      rw [hPb₁_C₁, card_insert_of_notMem hc_not_inter, card_insert_of_notMem hc₁_not_inter, hPD_C₁]
    have hRB'_disj_Pb₁ : Disjoint R_B' (univ.image P_b₁) := by
      rw [hPb₁_img, disjoint_insert_right, disjoint_insert_right, disjoint_insert_right]
      refine ⟨notMem_erase b₁ R_B,
        fun h ↦ disjoint_left.mp hC₁_disj_B₀ hc_C₁ (mem_sdiff.mp (erase_subset _ _ h)).1,
        fun h ↦ disjoint_left.mp hC₁_disj_B₀ hc₁_C₁ (mem_sdiff.mp (erase_subset _ _ h)).1, ?_⟩
      rw [disjoint_left]
      intro z hzR hzD
      have hzR' := erase_subset b₁ R_B hzR
      rcases mem_union.mp (hPD_sub hzD) with hPR | hC
      · rcases mem_union.mp hPR with hP' | hRD
        · exact (mem_sdiff.mp hzR').2 hP'
        · exact disjoint_left.mp hpart.disj_BD (mem_sdiff.mp hzR').1 (mem_sdiff.mp hRD).1
      · exact disjoint_left.mp hC₁_disj_B₀ hC (mem_sdiff.mp hzR').1
    obtain ⟨k₂, P₂, hk₂_ev, hP₂, hP₂_0, hP₂_lastB, hP₂_end_mem, hP₂_cov, hP₂_sub, hP₂_C₁⟩ :=
      extend_even_altPath_covering_B_subset (R_sub := R_B') (P_init := P_b₁)
        hC₁_disj_B₀ ((erase_subset _ _).trans sdiff_subset)
        hP_b₁ hPb₁_ev (by rw [hPb₁_last]; exact hb₁_B₀) hRB'_disj_Pb₁
        (fun b_a hba b_b hbb ↦ by
          have hba' : b_a ∈ R_B := by
            rcases mem_union.mp hba with h | h
            · exact erase_subset _ _ h
            · rw [mem_singleton.mp h, hPb₁_last]; exact hb₁_RB
          have hbb' : b_b ∈ R_B := by
            rcases mem_union.mp hbb with h | h
            · exact erase_subset _ _ h
            · rw [mem_singleton.mp h, hPb₁_last]; exact hb₁_RB
          obtain ⟨hbaB, hbag⟩ := hRB_good b_a hba'
          obtain ⟨hbbB, hbbg⟩ := hRB_good b_b hbb'
          have hp := hB_pair b_a hbaB hbag b_b hbbB hbbg
          have hrb : #R_B' = #R_B - 1 := card_erase_of_mem hb₁_RB
          omega)
    have hP₂_last_good : IsGoodVertex D δ A₀ B₀ C₀ D₀ (P₂ (Fin.last k₂)) := by
      rcases mem_union.mp hP₂_end_mem with h | h
      · exact (hRB_good _ (erase_subset _ _ h)).2
      · rw [mem_singleton.mp h, hPb₁_last]; exact hb₁_g
    have hy_ne : (outNeighborsIn D (P₂ (Fin.last k₂)) C₁ \ (univ.image P₂ ∩ C₁)).Nonempty := by
      rw [← card_pos]
      have h1 := card_le_card_sdiff_add_card
        (s := outNeighborsIn D (P₂ (Fin.last k₂)) C₁) (t := univ.image P₂ ∩ C₁)
      have h2 := hB_out (P₂ (Fin.last k₂)) hP₂_lastB hP₂_last_good
      have hrb : #R_B' = #R_B - 1 := card_erase_of_mem hb₁_RB
      rw [outDegreeIn_def] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff] at hy
    obtain ⟨⟨hy_C₁, hy_adj⟩, hy_not_P₂C⟩ := hy
    have hy_not_P₂ : y ∉ univ.image P₂ := fun hm ↦ hy_not_P₂C ⟨hm, hy_C₁⟩
    let P' := appendVertex P₂ y
    have hP' : IsAltPath D (k₂ + 1) P' :=
      hP₂.append_out_of_even hk₂_ev (fun j h ↦ hy_not_P₂ (h ▸ mem_image_of_mem P₂ (mem_univ j)))
        hy_adj
    have hP'_img : univ.image P' = insert y (univ.image P₂) := image_appendVertex P₂ y
    have hP₂_0_eq : P₂ 0 = x := by rw [hP₂_0]; simp only [P_b₁, appendVertex_zero, hPD_0]
    have hxy : P' 0 ≠ P' (Fin.last (k₂ + 1)) := by
      simp only [P', appendVertex_zero, appendVertex_last, hP₂_0_eq]
      intro heq
      apply hy_not_P₂
      rw [← heq]
      exact hP₂_cov (mem_union_left _ (hPb₁_img ▸ mem_insert_of_mem (mem_insert_of_mem
        (mem_insert_of_mem (hPD_0 ▸ mem_image_of_mem P_D (mem_univ 0))))))
    refine ⟨k₂ + 1, P', by have := hP₂.one_le_k; omega, hP', ?_, ?_, hxy, ?_, ?_, ?_⟩
    · simp [P', hP₂_0_eq, hxC₁]
    · simp [P', hy_C₁]
    · intro v hv
      rw [hP'_img]
      apply mem_insert_of_mem
      apply hP₂_cov
      simp only [mem_union] at hv
      rcases hv with ((hvA | hvB) | hvD) | hvP
      · exact mem_union_left _ (hPb₁_img ▸ mem_insert_of_mem (mem_insert_of_mem
          (mem_insert_of_mem (hPD_cov (mem_union_left _ (hA_cov hvA))))))
      · by_cases hvP' : v ∈ univ.image P
        · exact mem_union_left _ (hPb₁_img ▸ mem_insert_of_mem (mem_insert_of_mem
            (mem_insert_of_mem (hPD_cov (mem_union_left _ hvP')))))
        · by_cases hvb : v = b₁
          · subst hvb; exact mem_union_left _ (hPb₁_img ▸ mem_insert_self _ _)
          · exact mem_union_right _ (mem_erase.mpr ⟨hvb, mem_sdiff.mpr ⟨hvB, hvP'⟩⟩)
      · by_cases hvP' : v ∈ univ.image P
        · exact mem_union_left _ (hPb₁_img ▸ mem_insert_of_mem (mem_insert_of_mem
            (mem_insert_of_mem (hPD_cov (mem_union_left _ hvP')))))
        · exact mem_union_left _ (hPb₁_img ▸ mem_insert_of_mem (mem_insert_of_mem
            (mem_insert_of_mem (hPD_cov (mem_union_right _ (mem_sdiff.mpr ⟨hvD, hvP'⟩))))))
      · exact mem_union_left _ (hPb₁_img ▸ mem_insert_of_mem (mem_insert_of_mem
          (mem_insert_of_mem (hPD_cov (mem_union_left _ hvP)))))
    · intro v hv
      rw [hP'_img, mem_insert] at hv
      rcases hv with rfl | hv₂
      · exact mem_union_right _ hy_C₁
      · rcases mem_union.mp (hP₂_sub hv₂) with hPb₁R | hC
        · rcases mem_union.mp hPb₁R with hPb₁_m | hRB'
          · rw [hPb₁_img, mem_insert, mem_insert, mem_insert] at hPb₁_m
            rcases hPb₁_m with rfl | rfl | rfl | hzD
            · exact mem_union_left _ (mem_union_right _ hb₁_RB)
            · exact mem_union_right _ hc_C₁
            · exact mem_union_right _ hc₁_C₁
            · rcases mem_union.mp (hPD_sub hzD) with hPR | hC
              · rcases mem_union.mp hPR with hP' | hRD
                · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hP'))
                · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hRD))
              · exact mem_union_right _ hC
          · exact mem_union_left _ (mem_union_right _ (erase_subset _ _ hRB'))
        · exact mem_union_right _ hC
    · have hsub : univ.image P₂ ∩ C₁ ⊆ univ.image P' ∩ C₁ := by
        intro z hz
        exact mem_inter.mpr ⟨hP'_img ▸ mem_insert_of_mem (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      have hy_in : y ∈ univ.image P' ∩ C₁ :=
        mem_inter.mpr ⟨hP'_img ▸ mem_insert_self y _, hy_C₁⟩
      have hssub : univ.image P₂ ∩ C₁ ⊂ univ.image P' ∩ C₁ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hy_not_P₂C (mem_inter.mp (h ▸ hy_in))⟩
      have hc := card_lt_card hssub
      have hrb : #R_B' = #R_B - 1 := card_erase_of_mem hb₁_RB
      have hpos : 0 < #R_B := card_pos.mpr ⟨b₁, hb₁_RB⟩
      change #R_B + #R_D ≤ #(univ.image P' ∩ C₁)
      omega

private theorem exists_antidirectedHamiltonCycle_from_absorbingPath.{u} :
    ∃ n_ext : ℕ, 300000 ≤ n_ext ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V),
        D.IsOriented → n_ext ≤ Fintype.card V → Even (Fintype.card V) →
        ∀ {ε : ℝ} {A₀ B₀ C₀ D₀ : Finset V},
          IsNicePartition D ε 12 A₀ B₀ C₀ D₀ →
          ∀ {k : ℕ} {P : Fin (k + 1) → V},
            Even k → IsAltPath D.reverse k P →
            A₀ ⊆ univ.image P →
            (∀ v : V, IsBadVertex D (1 / 100000000) A₀ B₀ C₀ D₀ v → v ∈ univ.image P) →
            P 0 ∈ D₀ → IsGoodVertex D (1 / 100000000) A₀ B₀ C₀ D₀ (P 0) →
            P (Fin.last k) ∈ D₀ →
            IsGoodVertex D (1 / 100000000) A₀ B₀ C₀ D₀ (P (Fin.last k)) →
            (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) +
              (Fintype.card V : ℝ) / 300 < (#(C₀ \ univ.image P) : ℝ) →
            (#(C₀ ∩ univ.image P) : ℝ) ≤
              6 * (1 / 100000000 : ℝ) * (Fintype.card V : ℝ) →
            HasAntiDirectedHamiltonCycle D := by
  obtain ⟨n_rand, _, hrand_fn⟩ := exists_degreePreserving_subset.{u} (ε := 1 / 100000000)
    (by norm_num)
  obtain ⟨τ_ham, hτ_ham, hham_fn⟩ :=
    Digraph.exists_hamilton_orientedPath_between_of_isRobustOutExpander.{u} (η := 4 / 9)
      (by norm_num)
  let τ_c : ℝ := min τ_ham (5 / 36)
  have hτ_c_pos : 0 < τ_c := lt_min hτ_ham (by norm_num)
  obtain ⟨ν_ham, hν_ham, hham_fn2⟩ := hham_fn hτ_c_pos (min_le_left _ _)
  let ν_c : ℝ := min ν_ham (τ_c ^ 2 / 8)
  have hν_c_pos : 0 < ν_c := lt_min hν_ham (by positivity)
  obtain ⟨n_ham, _, hham_prop⟩ := hham_fn2 hν_c_pos (min_le_left _ _)
  refine ⟨max 300000 (max n_rand (400 * n_ham)), le_max_left _ _,
    fun {V} _ _ D hD hn_ext heven {ε A₀ B₀ C₀ D₀} hN {k P} hk_ev hP hA_cov hBad_cov
      hP0_D hP0_g hPlast_D hPlast_g hL3 hL4 ↦ ?_⟩
  have hn_300k : 300000 ≤ Fintype.card V := (le_max_left _ _).trans hn_ext
  have hn_rand : n_rand ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn_ext
  have hn_ham400 : 400 * n_ham ≤ Fintype.card V :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn_ext
  let δ : ℝ := 1 / 100000000
  let ε_rand : ℝ := 1 / 100000000
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_r : (300000 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_300k
  let R_B : Finset V := B₀ \ univ.image P
  let R_D : Finset V := D₀ \ univ.image P
  let C_rem : Finset V := C₀ \ univ.image P
  let m : ℕ := #R_B + #R_D + Nat.ceil (n / 5000)
  have hm_le : m ≤ #C_rem := by
    have hceil_lt : (Nat.ceil (n / 5000) : ℝ) < n / 5000 + 1 :=
      Nat.ceil_lt_add_one (by dsimp only [n]; positivity)
    have hmr : (m : ℝ) = (#R_B : ℝ) + (#R_D : ℝ) + (Nat.ceil (n / 5000) : ℝ) := by
      dsimp only [m]; push_cast; rfl
    have hlt : (m : ℝ) < (#C_rem : ℝ) := by
      dsimp only [n, R_B, R_D, C_rem] at hmr hceil_lt hn_r hL3 ⊢
      linarith
    exact_mod_cast hlt.le
  have hceil_60 : 60 ≤ Nat.ceil (n / 5000) := by
    have h60r : (60 : ℝ) ≤ (Nat.ceil (n / 5000) : ℝ) := by
      have h1 : n / 5000 ≤ (Nat.ceil (n / 5000) : ℝ) := Nat.le_ceil _
      dsimp only [n] at hn_r ⊢
      linarith
    exact_mod_cast h60r
  have hC_rem_pos : 0 < #C_rem := by omega
  obtain ⟨C₁, hC₁_sub, hC₁_card, hK_deg⟩ := hrand_fn D hn_rand C_rem m hm_le
  have hK_deg' : ∀ v : V,
      |(outDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ univ.image P) : ℝ)) * (outDegreeIn D v (C₀ \ univ.image P) : ℝ)| ≤
          (1 / 100000000 : ℝ) * (Fintype.card V : ℝ) ∧
      |(inDegreeIn D v C₁ : ℝ) -
        ((#C₁ : ℝ) / (#(C₀ \ univ.image P) : ℝ)) * (inDegreeIn D v (C₀ \ univ.image P) : ℝ)| ≤
          (1 / 100000000 : ℝ) * (Fintype.card V : ℝ) ∧
      |(outDegreeIn D v ((C₀ \ univ.image P) \ C₁) : ℝ) -
        (1 - (#C₁ : ℝ) / (#(C₀ \ univ.image P) : ℝ)) *
          (outDegreeIn D v (C₀ \ univ.image P) : ℝ)| ≤
          (1 / 100000000 : ℝ) * (Fintype.card V : ℝ) ∧
      |(inDegreeIn D v ((C₀ \ univ.image P) \ C₁) : ℝ) -
        (1 - (#C₁ : ℝ) / (#(C₀ \ univ.image P) : ℝ)) *
          (inDegreeIn D v (C₀ \ univ.image P) : ℝ)| ≤
          (1 / 100000000 : ℝ) * (Fintype.card V : ℝ) := by
    intro v
    have hv := hK_deg v
    dsimp only [C_rem] at hv
    rwa [← hC₁_card] at hv
  let C₂ : Finset V := C_rem \ C₁
  have hC₁_lb_Rn : (#(B₀ \ univ.image P) : ℝ) + (#(D₀ \ univ.image P) : ℝ) +
      (Fintype.card V : ℝ) / 5000 ≤ (#C₁ : ℝ) := by
    have h1 : (Fintype.card V : ℝ) / 5000 ≤ (Nat.ceil (n / 5000) : ℝ) := Nat.le_ceil _
    have h2 : (#C₁ : ℝ) = (#R_B : ℝ) + (#R_D : ℝ) + (Nat.ceil (n / 5000) : ℝ) := by
      rw [hC₁_card]; dsimp only [m]; push_cast; rfl
    dsimp only [R_B, R_D] at h2
    linarith
  obtain ⟨L, P', hL2, hP', hP'0, hP'last, hP'ne, hP'_cov, hP'_sub, hP'_C₁⟩ :=
    extend_absorbingPath_to_C1_endpoints hN.part hn_300k hk_ev hP hA_cov hBad_cov
      hP0_D hP0_g hPlast_D hPlast_g hC₁_sub hC₁_lb_Rn
      (fun v ↦ ⟨(hK_deg' v).1, (hK_deg' v).2.1⟩) hL4 hC_rem_pos
  let x := P' 0
  let y := P' (Fin.last L)
  let C₀_set : Finset V := C₂ ∪ (C₁ \ univ.image P') ∪ {x, y}
  have hC₂_sub : C₂ ⊆ C₀_set := subset_union_left.trans subset_union_left
  have hx_mem : x ∈ C₀_set := mem_union_right _ (mem_insert_self _ _)
  have hy_mem : y ∈ C₀_set := mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  have hC₀_cov : univ.image P' ∪ C₀_set = univ := by
    ext v
    simp only [mem_univ, iff_true, mem_union]
    by_cases hvP' : v ∈ univ.image P'
    · exact Or.inl hvP'
    · right
      rcases hN.part.mem_cases v with hvA | hvB | hvC | hvD
      · exact (hvP' (hP'_cov (mem_union_left _ (mem_union_left _ (mem_union_left _ hvA))))).elim
      · exact (hvP' (hP'_cov (mem_union_left _ (mem_union_left _ (mem_union_right _ hvB))))).elim
      · by_cases hvP : v ∈ univ.image P
        · exact (hvP' (hP'_cov (mem_union_right _ hvP))).elim
        · have hv_rem : v ∈ C_rem := mem_sdiff.mpr ⟨hvC, hvP⟩
          by_cases hv₁ : v ∈ C₁
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hv₁, hvP'⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hv_rem, hv₁⟩))
      · exact (hvP' (hP'_cov (mem_union_left _ (mem_union_right _ hvD)))).elim
  have hC₀_inter : univ.image P' ∩ C₀_set = {x, y} := by
    ext v
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hvP', hvC₀⟩
      simp only [C₀_set, mem_union, mem_sdiff, mem_insert, mem_singleton] at hvC₀
      rcases hvC₀ with ((hvC₂ | ⟨_, hvNP'⟩) | (rfl | rfl))
      · exfalso
        have hv_rem : v ∈ C_rem := (mem_sdiff.mp hvC₂).1
        have hv_not_C₁ : v ∉ C₁ := (mem_sdiff.mp hvC₂).2
        have hvC : v ∈ C₀ := (mem_sdiff.mp hv_rem).1
        have hvNP : v ∉ univ.image P := (mem_sdiff.mp hv_rem).2
        rcases mem_union.mp (hP'_sub hvP') with hPRD | hvC₁
        · rcases mem_union.mp hPRD with hPR | hRB
          · rcases mem_union.mp hPR with hP | hRD'
            · exact hvNP hP
            · exact disjoint_left.mp hN.part.disj_CD hvC (mem_sdiff.mp hRD').1
          · exact disjoint_left.mp hN.part.disj_BC (mem_sdiff.mp hRB).1 hvC
        · exact hv_not_C₁ hvC₁
      · exact (hvNP' hvP').elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem P' (mem_univ 0), hx_mem⟩
      · exact ⟨mem_image_of_mem P' (mem_univ (Fin.last L)), hy_mem⟩
  have hC₂_card_eq : #C₂ + #C₁ = #C_rem := card_sdiff_add_card_eq_card hC₁_sub
  have hC₂_lb : (47 / 15000 : ℝ) * n - 1 < (#C₂ : ℝ) := by
    have hceil_lt : (Nat.ceil (n / 5000) : ℝ) < n / 5000 + 1 :=
      Nat.ceil_lt_add_one (by dsimp only [n]; positivity)
    have h2 : (#C₂ : ℝ) + (#C₁ : ℝ) = (#C_rem : ℝ) := by exact_mod_cast hC₂_card_eq
    have h1 : (#C₁ : ℝ) = (#R_B : ℝ) + (#R_D : ℝ) + (Nat.ceil (n / 5000) : ℝ) := by
      rw [hC₁_card]; dsimp only [m]; push_cast; rfl
    dsimp only [n, R_B, R_D, C_rem] at h1 h2 hceil_lt hL3 ⊢
    linarith
  have hC₂_n400 : n / 400 ≤ (#C₂ : ℝ) := by dsimp only [n] at hn_r ⊢; linarith
  have hC₀_ub : (#C₀_set : ℝ) ≤ (#C₂ : ℝ) + n / 5000 + 3 := by
    have hu1 : #C₀_set ≤ #(C₂ ∪ (C₁ \ univ.image P')) + #({x, y} : Finset V) := card_union_le _ _
    have hu2 : #(C₂ ∪ (C₁ \ univ.image P')) ≤ #C₂ + #(C₁ \ univ.image P') := card_union_le _ _
    have hc_xy : #({x, y} : Finset V) ≤ 2 := card_le_two
    have hc_diff : #(C₁ \ univ.image P') + #(univ.image P' ∩ C₁) = #C₁ := by
      rw [inter_comm]; exact card_sdiff_add_card_inter C₁ (univ.image P')
    have hc_rem : #(C₁ \ univ.image P') ≤ Nat.ceil (n / 5000) := by
      rw [hC₁_card] at hc_diff; dsimp only [m, R_B, R_D] at hc_diff; omega
    have hceil_lt : (Nat.ceil (n / 5000) : ℝ) < n / 5000 + 1 :=
      Nat.ceil_lt_add_one (by dsimp only [n]; positivity)
    have hcr : (#C₀_set : ℝ) ≤ (#C₂ : ℝ) + (Nat.ceil (n / 5000) : ℝ) + 2 := by
      exact_mod_cast (by omega : #C₀_set ≤ #C₂ + Nat.ceil (n / 5000) + 2)
    linarith
  let D_C := D.induce (C₀_set : Set V)
  have hDC_oriented : D_C.IsOriented := hD.induce (C₀_set : Set V)
  have hC₀_card : Fintype.card C₀_set = #C₀_set := Fintype.card_coe C₀_set
  have hC₀_ge_ham : n_ham ≤ Fintype.card C₀_set := by
    rw [hC₀_card]
    have hle : (n_ham : ℝ) ≤ (#C₂ : ℝ) := by
      have h400 : (400 * n_ham : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn_ham400
      linarith [hC₂_n400]
    have hnat : n_ham ≤ #C₂ := by exact_mod_cast hle
    exact hnat.trans (card_le_card hC₂_sub)
  have : Nonempty C₀_set := ⟨⟨x, hx_mem⟩⟩
  have hDC_min : (3 / 8 + 5 / 72 : ℝ) * (Fintype.card C₀_set : ℝ) ≤ (D_C.minSemidegree : ℝ) := by
    rw [Digraph.real_le_minSemidegree_iff, hC₀_card]
    intro v
    have hv_C₀ : v.1 ∈ C₀ := by
      have hC₁_sub_C₀ : C₁ ⊆ C₀ := hC₁_sub.trans sdiff_subset
      have hv_mem := v.2
      simp only [Finset.mem_coe, C₀_set, C₂, C_rem, mem_union, mem_sdiff, mem_insert,
        mem_singleton] at hv_mem
      rcases hv_mem with ((⟨⟨hvC, _⟩, _⟩ | ⟨hv₁, _⟩) | (hvx | hvy))
      · exact hvC
      · exact hC₁_sub_C₀ hv₁
      · rw [hvx]; exact hC₁_sub_C₀ hP'0
      · rw [hvy]; exact hC₁_sub_C₀ hP'last
    have hv_not_P : v.1 ∉ univ.image P := by
      have hv_mem := v.2
      simp only [Finset.mem_coe, C₀_set, C₂, C_rem, mem_union, mem_sdiff, mem_insert,
        mem_singleton] at hv_mem
      rcases hv_mem with ((⟨⟨_, hvNP⟩, _⟩ | ⟨hv₁, _⟩) | (hvx | hvy))
      · exact hvNP
      · exact (mem_sdiff.mp (hC₁_sub hv₁)).2
      · rw [hvx]; exact (mem_sdiff.mp (hC₁_sub hP'0)).2
      · rw [hvy]; exact (mem_sdiff.mp (hC₁_sub hP'last)).2
    have hv_good : IsGoodVertex D δ A₀ B₀ C₀ D₀ v.1 := by
      by_contra hbad; exact hv_not_P (hBad_cov v.1 hbad)
    have hout := outDegreeIn_C2_of_good_C hC₁_sub hL4 (fun w ↦ (hK_deg' w).2.2.1)
      hv_C₀ hv_good hC_rem_pos (by norm_num)
    have hin := inDegreeIn_C2_of_good_C hC₁_sub hL4 (fun w ↦ (hK_deg' w).2.2.2)
      hv_C₀ hv_good hC_rem_pos (by norm_num)
    have hout_le : (outDegreeIn D v.1 C₂ : ℝ) ≤ (D_C.outDegree v : ℝ) := by
      rw [induce_outDegree_eq_outDegreeIn]
      exact_mod_cast outDegreeIn_mono v.1 hC₂_sub
    have hin_le : (inDegreeIn D v.1 C₂ : ℝ) ≤ (D_C.inDegree v : ℝ) := by
      rw [induce_inDegree_eq_inDegreeIn]
      exact_mod_cast inDegreeIn_mono v.1 hC₂_sub
    dsimp only [δ, ε_rand, n] at hout hin hn_r hC₀_ub hC₂_lb ⊢
    exact ⟨by linarith, by linarith⟩
  have hDC_exp : D_C.IsRobustOutExpander ν_c τ_c :=
    hDC_oriented.isRobustOutExpander_of_minSemidegree hτ_c_pos (min_le_right _ _)
      (by linarith [min_le_right τ_ham (5 / 36 : ℝ)]) hDC_min
  have hDC_min' : (4 / 9 : ℝ) * (Fintype.card C₀_set : ℝ) ≤ (D_C.minSemidegree : ℝ) := by
    linarith [hDC_min]
  have hxy_sub : (⟨y, hy_mem⟩ : C₀_set) ≠ ⟨x, hx_mem⟩ := fun h ↦
    hP'ne (congrArg Subtype.val h).symm
  have hpath_all : ∀ (dirs : Fin (#C₀_set - 1) → Bool),
      D_C.ContainsOrientedPathFromTo dirs ⟨y, hy_mem⟩ ⟨x, hx_mem⟩ := by
    rw [← hC₀_card]
    exact hham_prop D_C hC₀_ge_ham hDC_exp hDC_min' hxy_sub
  have hpath := hpath_all (fun j : Fin (#C₀_set - 1) ↦ decide (Even (L + j.val)))
  exact glue_altPath_orientedPath_to_antidirectedCycle heven (by omega) hP' hx_mem hy_mem hP'ne
    hC₀_cov hC₀_inter hpath

/-- No digraph on an odd number of vertices contains an antidirected Hamilton cycle
(Section 2, line 226). -/
theorem not_hasAntiDirectedHamiltonCycle_of_odd {V : Type*} [Fintype V] (D : Digraph V)
    (hodd : Odd (Fintype.card V)) : ¬ HasAntiDirectedHamiltonCycle D := by
  rintro ⟨dirs, hanti, _⟩
  have : NeZero (Fintype.card V) := ⟨hodd.pos.ne'⟩
  obtain ⟨i, hout, hin⟩ := Digraph.exists_nonSwitch_orientedCycle_of_odd hodd dirs
  have hout_pos : 0 < (Digraph.orientedCycle (Fintype.card V) dirs).outDegree i := by
    rw [hout]; exact Nat.zero_lt_one
  have hin_pos : 0 < (Digraph.orientedCycle (Fintype.card V) dirs).inDegree i := by
    rw [hin]; exact Nat.zero_lt_one
  rw [Digraph.outDegree_eq_card_filter, Finset.card_pos] at hout_pos
  rw [Digraph.inDegree_eq_card_filter, Finset.card_pos] at hin_pos
  obtain ⟨w, hw⟩ := hout_pos
  obtain ⟨u, hu⟩ := hin_pos
  exact hanti u i w ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hw).2⟩

private theorem non_expander_hasAntiDirectedHamiltonCycle_small_nu.{u} :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∃ ν₀ > 0, ∀ {ν : ℝ}, 0 < ν → ν ≤ ν₀ →
        ∃ n₀ : ℕ, 4 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V → Even (Fintype.card V) →
            ¬ D.IsRobustOutExpander ν τ →
            (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) →
            HasAntiDirectedHamiltonCycle D := by
  classical
  obtain ⟨ε_abs, hε_abs, habs_fn⟩ :=
    exists_antidirected_absorbing_path_at_delta.{u} (c₀ := 0) (K := 12) (δ := 1 / 100000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε_prop, hε_prop, hprop_fn⟩ :=
    exists_two_disjoint_dProperPaths_le.{u} (K := 12) (δ_max := 1 / 100000000)
      (by norm_num) (by norm_num)
  obtain ⟨ε_np, hε_np, τ₀, hτ₀, hnp_fn⟩ :=
    exists_nicePartition_of_not_isRobustOutExpander.{u} (c₀ := 0) (by norm_num)
  obtain ⟨n_ext, hn_ext300, hext_prop⟩ :=
    exists_antidirectedHamiltonCycle_from_absorbingPath.{u}
  let ε : ℝ := min ε_abs (min ε_prop ε_np)
  have hε0 : 0 < ε := lt_min hε_abs (lt_min hε_prop hε_np)
  obtain ⟨δ₁, _, hδ₁_le, n_prop, _, hprop_main⟩ :=
    hprop_fn hε0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨n_abs, _, habs_main⟩ := habs_fn hε0 (min_le_left _ _)
  refine ⟨τ₀, hτ₀, fun {τ} hτ0 hττ₀ ↦ ?_⟩
  obtain ⟨ν₀, hν₀, hnp_fn3⟩ :=
    hnp_fn hε0 ((min_le_right _ _).trans (min_le_right _ _)) hτ0 hττ₀
  refine ⟨ν₀, hν₀, fun {ν} hν0 hνν₀ ↦ ?_⟩
  obtain ⟨n_np, _, hnp_main⟩ := hnp_fn3 hν0 hνν₀
  refine ⟨max 4 (max n_np (max n_prop (max n_abs n_ext))), le_max_left _ _,
    fun {V} _ D hD hn₀ heven hnot_exp hore ↦ ?_⟩
  have hn_np : n_np ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn₀
  have hn_prop : n_prop ≤ Fintype.card V :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn₀
  have hn_abs : n_abs ≤ Fintype.card V :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hn₀
  have hn_ext : n_ext ≤ Fintype.card V :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hn₀
  have hore0 : (3 / 4 - 0 * ε) * (Fintype.card V : ℝ) ≤ (oreSum D : ℝ) := by linarith only [hore]
  obtain ⟨A₀, B₀, C₀, D₀, hnice⟩ := hnp_main D hD hn_np hnot_exp hore0
  have h_solve : ∀ {E : Digraph V}, E.IsOriented →
      (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum E : ℝ) →
      ∀ {A B C D_p : Finset V}, IsNicePartition E ε 12 A B C D_p →
      HasAntiDirectedHamiltonCycle E := by
    intro E hE hEore A B C D_p hEN
    obtain ⟨k₁, k₂, P₁, P₂, hP₁, hP₂, hdisj⟩ := hprop_main E hE hn_prop hEore hEN
    have hEore0 : (3 / 4 - 0 * ε) * (Fintype.card V : ℝ) ≤ (oreSum E : ℝ) := by
      linarith only [hEore]
    obtain ⟨k, P, hk_ev, _, hP, hPA_cov, hP_Bad, hP0_D, hP0_g, hPlast_D, hPlast_g,
        _, _, hL3, hL4⟩ :=
      habs_main E hE hn_abs hEore0 hEN (hP₁.mono hδ₁_le) (hP₂.mono hδ₁_le) hdisj
    have hA_sub : A ⊆ univ.image P :=
      subset_trans (subset_union_left.trans subset_union_left) hPA_cov
    exact hext_prop E hE hn_ext heven hEN hk_ev hP hA_sub hP_Bad hP0_D hP0_g
      hPlast_D hPlast_g hL3 hL4
  rcases hnice with hN_D | hN_rev
  · rw [show (2 : ℝ) * 0 + 12 = 12 by norm_num] at hN_D
    exact h_solve hD hore hN_D
  · rw [show (2 : ℝ) * 0 + 12 = 12 by norm_num] at hN_rev
    have hD_rev : D.reverse.IsOriented := fun _ _ huv hvu ↦ hD hvu huv
    have hrev_ore : (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D.reverse : ℝ) := by
      simpa using hore
    exact (hasAntiDirectedHamiltonCycle_reverse_iff D).mp (h_solve hD_rev hrev_ore hN_rev)

/-- **Non-expander case (Theorem 4.1)**:
for `0 < 1 / n ≪ ν ≤ τ ≪ 1`, every `n`-vertex oriented graph `D` of even order `n` with
`σ_{+-}(D) ≥ (3n + 2) / 4` that is not a robust `(ν, τ)`-out-expander contains an antidirected
Hamilton cycle. -/
theorem non_expander_hasAntiDirectedHamiltonCycle.{u} :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ τ₀ →
      ∀ {ν : ℝ}, 0 < ν → ν ≤ τ →
        ∃ n₀ : ℕ, 4 ≤ n₀ ∧
          ∀ {V : Type u} [Fintype V] (D : Digraph V),
            D.IsOriented → n₀ ≤ Fintype.card V → Even (Fintype.card V) →
            ¬ D.IsRobustOutExpander ν τ →
            (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) →
            HasAntiDirectedHamiltonCycle D := by
  obtain ⟨τ_e, hτ_e, h_exp⟩ :=
    hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander.{u} (γ := 1 / 6) (by norm_num)
  obtain ⟨τ_ne, hτ_ne, h_non⟩ := non_expander_hasAntiDirectedHamiltonCycle_small_nu.{u}
  refine ⟨min τ_e τ_ne, lt_min hτ_e hτ_ne, fun {τ} hτ0 hττ₀ {ν} hν0 hντ ↦ ?_⟩
  obtain ⟨ν_ne, hν_ne, h_non2⟩ := h_non hτ0 (hττ₀.trans (min_le_right _ _))
  let ν' : ℝ := min ν ν_ne
  have hν'0 : 0 < ν' := lt_min hν0 hν_ne
  obtain ⟨n_e, _, h_exp3⟩ :=
    h_exp hτ0 (hττ₀.trans (min_le_left _ _)) hν'0 ((min_le_left _ _).trans hντ)
  obtain ⟨n_ne, hn_ne4, h_non3⟩ := h_non2 hν'0 (min_le_right _ _)
  refine ⟨max n_e n_ne, hn_ne4.trans (le_max_right _ _),
    fun {V} _ D hD hn₀ heven _ hore ↦ ?_⟩
  by_cases hexp : D.IsRobustOutExpander ν' τ
  · exact h_exp3 D hD ((le_max_left _ _).trans hn₀) heven hexp (by linarith only [hore])
  · exact h_non3 D hD ((le_max_right _ _).trans hn₀) heven hexp hore

/-- **Main Ore-type antidirected Hamilton cycle theorem (Theorem 1.3)**:
there exists `n₀ ≥ 4` such that every oriented graph `D` on an even number `n ≥ n₀` of vertices
with `σ_{+-}(D) ≥ (3n + 2) / 4` contains an antidirected Hamilton cycle. -/
theorem hasAntiDirectedHamiltonCycle_of_oreSum.{u} :
    ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsOriented → n₀ ≤ Fintype.card V → Even (Fintype.card V) →
        (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ) →
        HasAntiDirectedHamiltonCycle D := by
  obtain ⟨τ_e, hτ_e, h_exp⟩ :=
    hasAntiDirectedHamiltonCycle_of_oreSum_of_isRobustOutExpander.{u} (γ := 1 / 6) (by norm_num)
  obtain ⟨τ_ne, hτ_ne, h_non⟩ := non_expander_hasAntiDirectedHamiltonCycle.{u}
  let τ : ℝ := min τ_e τ_ne
  have hτ0 : 0 < τ := lt_min hτ_e hτ_ne
  obtain ⟨n_e, _, h_exp3⟩ := h_exp hτ0 (min_le_left _ _) hτ0 le_rfl
  obtain ⟨n_ne, hn_ne4, h_non3⟩ := h_non hτ0 (min_le_right _ _) hτ0 le_rfl
  refine ⟨max n_e n_ne, hn_ne4.trans (le_max_right _ _),
    fun {V} _ D hD hn₀ heven hore ↦ ?_⟩
  by_cases hexp : D.IsRobustOutExpander τ τ
  · exact h_exp3 D hD ((le_max_left _ _).trans hn₀) heven hexp (by linarith only [hore])
  · exact h_non3 D hD ((le_max_right _ _).trans hn₀) heven hexp hore

end NonExpanderMain

end Papers.arxiv_2511_11302
