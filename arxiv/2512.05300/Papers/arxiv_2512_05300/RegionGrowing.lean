module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_05300.FlowCut

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Leighton–Rao Region Growing and Product Multicommodity Flow-Cut Gap

Proves the directed product multicommodity flow-cut gap via discrete region growing on top of the
Farkas-lemma LP duality in `Papers.arxiv_2512_05300.FlowCut`.

## Main results

* `productDemand_canRoute_of_cutExpanding`: on any strongly connected `ψ`-cut-expanding weighted
  digraph on `n` vertices, the `d`-weighted product demand can be routed with congestion
  `(18 · ln(1 + n) + 8) / ψ`.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow

private theorem sum_fin_sub_lt (g : ℕ → ℝ) (m k : ℕ) (hk : k ≤ m) :
    (∑ i : Fin m, if i.1 < k then g (i.1 + 1) - g i.1 else 0) = g k - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ i : Fin m,
        (if i.1 < k + 1 then g (i.1 + 1) - g i.1 else 0) =
        (if i.1 < k then g (i.1 + 1) - g i.1 else 0) +
        (if i = ⟨k, by omega⟩ then g (i.1 + 1) - g i.1 else 0) := by
      intro i
      by_cases hlt : i.1 < k
      · have hne : i ≠ ⟨k, by omega⟩ := fun h ↦ by have := Fin.mk.inj h; omega
        simp [hlt, show i.1 < k + 1 by omega, hne]
      · by_cases heq : i.1 = k
        · have hi : i = ⟨k, by omega⟩ := Fin.ext heq
          simp [hi]
        · have hne : i ≠ ⟨k, by omega⟩ := fun h ↦ heq (Fin.mk.inj h)
          simp [hlt, show ¬ i.1 < k + 1 by omega, hne]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [ih (by omega)]
    ring

/-- Discrete telescoping integral bound for Case 1 of directed region growing:
if `f : U → ℝ` satisfies `f y ≤ f x + ℓ x y` on every edge `(x, y)` of `H`, then for any
threshold `r₀ ≥ 0`,
`∑_{t} (s_{t+1} - s_t) · δ_H({x | f x ≤ s_t}) ≤ ∑_{e ∈ E(H)} c(e) ℓ(e)` and
`∑_{t} (s_{t+1} - s_t) · d({y | f y > s_t}) = ∑_y d(y) · max(0, f y - r₀)`. -/
private theorem layer_sum_bound {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) {ℓ : U → U → ℝ} (hℓ : ∀ u v, 0 ≤ ℓ u v)
    {d : U → ℝ} {f : U → ℝ} (hgrad : ∀ u v, H.digraph.Adj u v → f v ≤ f u + ℓ u v)
    {r₀ c_exp : ℝ}
    (hcut : ∀ r ≥ r₀, c_exp * (∑ y ∈ Finset.univ.filter (fun y ↦ r < f y), d y) ≤
      (H.outCutSize (Finset.univ.filter fun x ↦ f x ≤ r) : ℝ)) :
    c_exp * (∑ y : U, d y * max 0 (f y - r₀)) ≤
      ∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 := by
  classical
  let pts : Finset ℝ := insert r₀ ((Finset.univ.image f).filter fun x ↦ r₀ < x)
  generalize hs_def : pts.sort (· ≤ ·) = s
  have hs_sorted : s.Pairwise (· ≤ ·) := hs_def ▸ Finset.pairwise_sort pts (· ≤ ·)
  have hs_nodup : s.Nodup := hs_def ▸ Finset.sort_nodup pts (· ≤ ·)
  have hs_mem : ∀ x, x ∈ s ↔ x ∈ pts := fun x ↦ hs_def ▸ Finset.mem_sort (· ≤ ·)
  clear hs_def
  have hs_ne : s ≠ [] := by
    intro h
    have : r₀ ∈ s := (hs_mem r₀).mpr (Finset.mem_insert_self r₀ _)
    simp [h] at this
  have hs_head : s[0]'(List.length_pos_of_ne_nil hs_ne) = r₀ := by
    have h0mem : s[0]'(List.length_pos_of_ne_nil hs_ne) ∈ pts := (hs_mem _).mp (List.getElem_mem _)
    have hr0_mem : r₀ ∈ s := (hs_mem r₀).mpr (Finset.mem_insert_self r₀ _)
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hr0_mem
    have hle1 : s[0]'(List.length_pos_of_ne_nil hs_ne) ≤ r₀ := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_of_eq hjeq
      · exact hjeq ▸ List.pairwise_iff_getElem.mp hs_sorted 0 j _ hj hjpos
    have hle2 : r₀ ≤ s[0]'(List.length_pos_of_ne_nil hs_ne) := by
      rcases Finset.mem_insert.mp h0mem with h | h
      · exact le_of_eq h.symm
      · exact le_of_lt (Finset.mem_filter.mp h).2
    exact le_antisymm hle1 hle2
  have hs_lt : ∀ (i : ℕ) (hi : i + 1 < s.length), s[i] < s[i + 1] := by
    intro i hi
    have hle := List.pairwise_iff_getElem.mp hs_sorted i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    have hne : s[i] ≠ s[i + 1] := fun h ↦ by
      have hinj := (List.nodup_iff_injective_getElem.mp hs_nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h
      have : i = i + 1 := Fin.mk.inj hinj
      omega
    exact lt_of_le_of_ne hle hne
  have hs_ge_r0 : ∀ (i : ℕ) (hi : i < s.length), r₀ ≤ s[i] := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hs_head]
    · rw [← hs_head]
      exact List.pairwise_iff_getElem.mp hs_sorted 0 i _ hi hipos
  let m := s.length - 1
  -- Step 1: telescoping sum of (s[i+1] - s[i]) over intervals below a threshold `a ∈ s`
  have htelesc : ∀ (j : ℕ) (hj : j < s.length),
      (∑ i : Fin m, if i.1 < j then s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) =
        s[j] - r₀ := by
    intro j hj
    let g : ℕ → ℝ := fun k ↦ if hk : k < s.length then s[k] else 0
    have h := sum_fin_sub_lt g m j (by omega)
    have hEq : (∑ i : Fin m, if i.1 < j then s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) =
        ∑ i : Fin m, if i.1 < j then g (i.1 + 1) - g i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.1 + 1 < s.length := by omega
      have hi0 : i.1 < s.length := by omega
      simp only [g, hi1, hi0, ↓reduceDIte]
    rw [hEq, h]
    have h0 : 0 < s.length := List.length_pos_of_ne_nil hs_ne
    simp only [g, hj, h0, ↓reduceDIte, hs_head]
  -- Step 2: LHS = c_exp * ∑_i (s[i+1] - s[i]) * ∑_{f y > s[i]} d y
  have hLHS : (∑ y : U, d y * max 0 (f y - r₀)) =
      ∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
        (∑ y ∈ Finset.univ.filter (fun y ↦ s[i.1]'(by omega) < f y), d y) := by
    have hy_eq : ∀ y : U, max 0 (f y - r₀) =
        ∑ i : Fin m, if s[i.1]'(by omega) < f y then
          s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0 := by
      intro y
      by_cases hgt : r₀ < f y
      · have hmem : f y ∈ s := (hs_mem (f y)).mpr (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ y), hgt⟩))
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
        rw [max_eq_right (by linarith : 0 ≤ f y - r₀), ← hjeq, ← htelesc j hj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiff : i.1 < j ↔ s[i.1]'(by omega) < s[j] := by
          constructor
          · intro hlt
            have hle := List.pairwise_iff_getElem.mp hs_sorted i.1 j (by omega) hj hlt
            have hne : s[i.1]'(by omega) ≠ s[j] := fun h ↦ by
              have := (List.nodup_iff_injective_getElem.mp hs_nodup)
                (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j, hj⟩) h
              have := Fin.mk.inj this; omega
            exact lt_of_le_of_ne hle hne
          · intro hlt
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt'
            · exact lt_irrefl _ hlt
            · have := List.pairwise_iff_getElem.mp hs_sorted j i.1 hj (by omega) hgt'
              linarith
        simp [hiff]
      · rw [max_eq_left (by linarith : f y - r₀ ≤ 0)]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hge := hs_ge_r0 i.1 (by omega)
        simp [show ¬ s[i.1]'(by omega) < f y by linarith]
    simp_rw [hy_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  -- Step 3: RHS upper bound ∑_i (s[i+1] - s[i]) * δ_H(B_i) ≤ ∑_e c(e) ℓ(e)
  have hRHS : (∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
      (H.outCutSize (Finset.univ.filter fun x ↦ f x ≤ s[i.1]'(by omega)) : ℝ)) ≤
      ∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 := by
    have hrewrite : ∀ i : Fin m,
        (H.outCutSize (Finset.univ.filter fun x ↦ f x ≤ s[i.1]'(by omega)) : ℝ) =
        ∑ e ∈ H.edgeFinset,
          if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then
            (H.cap e.1 e.2 : ℝ) else 0 := by
      intro i
      rw [H.outCutSize_eq, H.edgeWeight_eq_sum]
      rw [Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp
    simp_rw [hrewrite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hadj : H.digraph.Adj e.1 e.2 := (H.mem_edgeFinset e).mp he
    have hsub : (∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
        if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then (H.cap e.1 e.2 : ℝ) else 0) =
        (H.cap e.1 e.2 : ℝ) * ∑ i : Fin m,
          if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then
            s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsub]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    -- Show ∑_{i : f e.1 ≤ s[i] < f e.2} (s[i+1] - s[i]) ≤ ℓ e.1 e.2
    by_cases hlt12 : f e.1 < f e.2
    · by_cases hgt2 : r₀ < f e.2
      · have hmem2 : f e.2 ∈ s := (hs_mem (f e.2)).mpr (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ e.2), hgt2⟩))
        obtain ⟨j₂, hj₂, hj₂eq⟩ := List.mem_iff_getElem.mp hmem2
        by_cases hgt1 : r₀ < f e.1
        · have hmem1 : f e.1 ∈ s := (hs_mem (f e.1)).mpr (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ e.1), hgt1⟩))
          obtain ⟨j₁, hj₁, hj₁eq⟩ := List.mem_iff_getElem.mp hmem1
          have hj12 : j₁ < j₂ := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hgt'
            · linarith
            · have := List.pairwise_iff_getElem.mp hs_sorted j₂ j₁ hj₂ hj₁ hgt'
              linarith
          have hbound : (∑ i : Fin m,
              if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then
                s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) ≤
              (∑ i : Fin m, if i.1 < j₂ then s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) -
              (∑ i : Fin m, if i.1 < j₁ then s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpos : 0 ≤ s[i.1 + 1]'(by omega) - s[i.1]'(by omega) :=
              sub_nonneg.mpr (le_of_lt (hs_lt i.1 (by omega)))
            have hi2 : s[i.1]'(by omega) < f e.2 → i.1 < j₂ := by
              intro hlt
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt'
              · linarith
              · have := List.pairwise_iff_getElem.mp hs_sorted j₂ i.1 hj₂ (by omega) hgt'
                linarith
            have hi1 : f e.1 ≤ s[i.1]'(by omega) → ¬ i.1 < j₁ := by
              intro hle hlt
              have hlt' : s[i.1]'(by omega) < s[j₁] := by
                have hle' := List.pairwise_iff_getElem.mp hs_sorted i.1 j₁ (by omega) hj₁ hlt
                have hne : s[i.1]'(by omega) ≠ s[j₁] := fun h ↦ by
                  have := (List.nodup_iff_injective_getElem.mp hs_nodup)
                    (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j₁, hj₁⟩) h
                  have := Fin.mk.inj this; omega
                exact lt_of_le_of_ne hle' hne
              linarith
            by_cases hcond : f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2
            · simp [hcond, hi2 hcond.2, hi1 hcond.1]
            · simp only [hcond, ↓reduceIte]
              by_cases h1 : i.1 < j₁
              · have h2 : i.1 < j₂ := lt_trans h1 hj12
                simp [h1, h2]
              · by_cases h2 : i.1 < j₂ <;> simp [h1, h2, hpos]
          rw [htelesc j₂ hj₂, htelesc j₁ hj₁, hj₂eq, hj₁eq] at hbound
          linarith [hgrad e.1 e.2 hadj]
        · have hbound : (∑ i : Fin m,
              if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then
                s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) ≤
              ∑ i : Fin m, if i.1 < j₂ then s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hpos : 0 ≤ s[i.1 + 1]'(by omega) - s[i.1]'(by omega) :=
              sub_nonneg.mpr (le_of_lt (hs_lt i.1 (by omega)))
            by_cases hcond : f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2
            · have hi2 : i.1 < j₂ := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with rfl | hgt'
                · linarith
                · have := List.pairwise_iff_getElem.mp hs_sorted j₂ i.1 hj₂ (by omega) hgt'
                  linarith
              simp [hcond, hi2]
            · simp only [hcond, ↓reduceIte]
              split_ifs <;> [exact hpos; exact le_rfl]
          rw [htelesc j₂ hj₂, hj₂eq] at hbound
          linarith [hgrad e.1 e.2 hadj]
      · have h0 : (∑ i : Fin m,
            if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then
              s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hge := hs_ge_r0 i.1 (by omega)
          simp [show ¬ s[i.1]'(by omega) < f e.2 by linarith]
        rw [h0]
        exact hℓ e.1 e.2
    · have h0 : (∑ i : Fin m,
          if f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2 then
            s[i.1 + 1]'(by omega) - s[i.1]'(by omega) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [show ¬ (f e.1 ≤ s[i.1]'(by omega) ∧ s[i.1]'(by omega) < f e.2) by intro h; linarith]
      rw [h0]
      exact hℓ e.1 e.2
  rw [hLHS, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hRHS
  have hdt : 0 ≤ s[i.1 + 1]'(by omega) - s[i.1]'(by omega) :=
    sub_nonneg.mpr (le_of_lt (hs_lt i.1 (by omega)))
  calc c_exp * ((s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
          ∑ y ∈ Finset.univ.filter (fun y ↦ s[i.1]'(by omega) < f y), d y)
      = (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
          (c_exp * ∑ y ∈ Finset.univ.filter (fun y ↦ s[i.1]'(by omega) < f y), d y) := by ring
    _ ≤ (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
          (H.outCutSize (Finset.univ.filter fun x ↦ f x ≤ s[i.1]'(by omega)) : ℝ) :=
        mul_le_mul_of_nonneg_left (hcut _ (hs_ge_r0 i.1 (by omega))) hdt

/-- Discrete region-growing ball lemma inside a remaining vertex subset `R`:
given a center `u ∈ R`, edge lengths `ℓ ≥ 0`, radius `r₀ > 0`, and seed `ε > 0` with `V_tot > 0`,
there exists a ball `B ⊆ R` containing `u` (and contained in the `G[R]`-out-ball of radius `r₀`)
whose outgoing cut inside `G[R]` satisfies
`δ_{G[R]}(B) ≤ (ln(1 + 1/ε) / r₀) · (∑_{e ∈ E(G[R]), e.1 ∈ B} c(e) ℓ(e) + ε · V_tot)`. -/
private theorem exists_low_expansion_ball {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (R : Finset U) (u : U) (hu : u ∈ R)
    {ℓ : U → U → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y)
    {r₀ ε V_tot : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε)
    (hVtot : ∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ R ∧ e.2 ∈ R),
        (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 ≤ V_tot)
    (hVpos : 0 < V_tot) :
    ∃ B : Finset U, B ⊆ R ∧ u ∈ B ∧
      (∀ x ∈ B, ∃ p : SimplePath H.digraph, p.start = u ∧ p.finish = x ∧
        (∀ z ∈ p.vertices, z ∈ R) ∧ pathLength ℓ p.vertices ≤ r₀) ∧
      (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B), (H.cap e.1 e.2 : ℝ)) ≤
        (Real.log (1 + 1 / ε) / r₀) *
          ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R),
              (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) + ε * V_tot) := by
  classical
  -- Shortest-path distance inside G[R] from u (only for vertices reachable from u inside R)
  let adjR : U → U → Prop := fun x y ↦ x ∈ R ∧ y ∈ R ∧ H.digraph.Adj x y
  let reachR : Finset U := R.filter fun x ↦ Relation.ReflTransGen adjR u x
  have hu_reach : u ∈ reachR := Finset.mem_filter.mpr ⟨hu, .refl⟩
  have : Fintype (SimplePath H.digraph) := Fintype.ofFinite _
  let pathsR (x : U) : Finset (SimplePath H.digraph) :=
    Finset.univ.filter fun p ↦ p.start = u ∧ p.finish = x ∧ ∀ z ∈ p.vertices, z ∈ R
  have hpathsR_ne : ∀ x ∈ reachR, (pathsR x).Nonempty := by
    intro x hx
    have hrt := (Finset.mem_filter.mp hx).2
    obtain ⟨l, hnodup, hhead, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hrt
    have hlne : l ≠ [] := by intro h; simp [h] at hhead
    let p : SimplePath H.digraph := ⟨l, hnodup, hlne, fun e he ↦ (harcs e he).2.2⟩
    have hps : p.start = u := Option.some.inj (p.head?_eq_some_start.symm.trans hhead)
    have hpf : p.finish = x := Option.some.inj (p.getLast?_eq_some_finish.symm.trans hlast)
    have hzR : ∀ z ∈ l, z ∈ R := by
      intro z hz
      by_cases hzh : l.head? = some z
      · have hzu : z = u := Option.some.inj (hzh.symm.trans hhead)
        exact hzu ▸ hu
      · obtain ⟨w, hw⟩ := exists_mem_pathArcs_snd_eq hz hzh
        exact (harcs (w, z) hw).2.1
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hps, hpf, hzR⟩⟩
  let distR (x : U) : ℝ :=
    if hx : x ∈ reachR then (pathsR x).inf' (hpathsR_ne x hx) fun p ↦ pathLength ℓ p.vertices
    else r₀ + 1
  have hdistR_u : distR u = 0 := by
    simp only [distR, hu_reach, ↓reduceDIte]
    apply le_antisymm
    · have htriv : SimplePath.trivial H.digraph u ∈ pathsR u := by
        simp [pathsR, hu]
      have hle := Finset.inf'_le (fun p : SimplePath H.digraph ↦ pathLength ℓ p.vertices) htriv
      rw [SimplePath.trivial_vertices, pathLength_singleton] at hle; exact hle
    · obtain ⟨p, _, hEq⟩ := Finset.exists_mem_eq_inf' (hpathsR_ne u hu_reach)
        (fun p : SimplePath H.digraph ↦ pathLength ℓ p.vertices)
      rw [hEq]
      exact pathLength_nonneg hℓ p.vertices
  have hdistR_nonneg : ∀ x ∈ reachR, 0 ≤ distR x := by
    intro x hx
    simp only [distR, hx, ↓reduceDIte]
    obtain ⟨p, _, hEq⟩ := Finset.exists_mem_eq_inf' (hpathsR_ne x hx)
      (fun p : SimplePath H.digraph ↦ pathLength ℓ p.vertices)
    rw [hEq]
    exact pathLength_nonneg hℓ p.vertices
  have hdistR_edge : ∀ x ∈ reachR, ∀ y ∈ R, H.digraph.Adj x y →
      y ∈ reachR ∧ distR y ≤ distR x + ℓ x y := by
    intro x hx y hy hadj
    have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
    have hy_reach : y ∈ reachR := Finset.mem_filter.mpr
      ⟨hy, (Finset.mem_filter.mp hx).2.tail ⟨hxR, hy, hadj⟩⟩
    refine ⟨hy_reach, ?_⟩
    simp only [distR, hx, hy_reach, ↓reduceDIte]
    obtain ⟨p, hp, hEq⟩ := Finset.exists_mem_eq_inf' (hpathsR_ne x hx)
      (fun p : SimplePath H.digraph ↦ pathLength ℓ p.vertices)
    obtain ⟨_, hps, hpf, hpR⟩ := Finset.mem_filter.mp hp
    let q_raw := p.vertices ++ [y]
    let q_list := loopErase q_raw
    have hq_ne : q_list ≠ [] := by
      intro hnil
      have hh : q_list.head? = q_raw.head? := head?_loopErase q_raw
      rw [hnil, List.head?_nil] at hh
      cases hpv : p.vertices with
      | nil => exact p.nonempty hpv
      | cons a as => simp [q_raw, hpv] at hh
    have hq_arcs : ∀ e ∈ pathArcs q_list, H.digraph.Adj e.1 e.2 := by
      intro e he
      have hmem := mem_pathArcs_loopErase he
      rw [Cslib.Algorithms.Lean.MaxFlow.pathArcs_append_singleton p.nonempty
        (hpf ▸ p.getLast?_eq_some_finish), List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact p.adj e h1
      · exact hadj
    let q : SimplePath H.digraph := ⟨q_list, nodup_loopErase _, hq_ne, hq_arcs⟩
    have hqs : q.start = u := by
      have hh := head?_loopErase q_raw
      have hhead_raw : q_raw.head? = some u := by
        cases hpv : p.vertices with
        | nil => exact absurd hpv p.nonempty
        | cons a as =>
          have ha : a = u := by
            have := p.head?_eq_some_start
            rw [hpv, hps] at this; simpa using this
          simp [q_raw, hpv, ha]
      exact Option.some.inj (q.head?_eq_some_start.symm.trans (hh.trans hhead_raw))
    have hqf : q.finish = y := by
      have hl := getLast?_loopErase q_raw
      have hlast_raw : q_raw.getLast? = some y := by simp [q_raw]
      exact Option.some.inj (q.getLast?_eq_some_finish.symm.trans (hl.trans hlast_raw))
    have hqR : ∀ z ∈ q.vertices, z ∈ R := by
      intro z hz
      by_cases hzh : q.vertices.head? = some z
      · have hzu : z = u := Option.some.inj (hzh.symm.trans (hqs ▸ q.head?_eq_some_start))
        exact hzu ▸ hu
      · obtain ⟨w, hw⟩ := exists_mem_pathArcs_snd_eq hz hzh
        have hmem := mem_pathArcs_loopErase hw
        rw [Cslib.Algorithms.Lean.MaxFlow.pathArcs_append_singleton p.nonempty
          (hpf ▸ p.getLast?_eq_some_finish), List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hpR z (snd_mem_of_mem_pathArcs h1)
        · have : z = y := congrArg Prod.snd h2
          exact this ▸ hy
    have hq_mem : q ∈ pathsR y := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqs, hqf, hqR⟩
    calc (pathsR y).inf' (hpathsR_ne y hy_reach) (fun p ↦ pathLength ℓ p.vertices)
        ≤ pathLength ℓ q.vertices := Finset.inf'_le _ hq_mem
      _ ≤ pathLength ℓ q_raw := pathLength_le_of_subset hℓ q.nodup (fun e he ↦
          mem_pathArcs_loopErase he)
      _ = pathLength ℓ p.vertices + ℓ x y :=
          pathLength_append_singleton ℓ p.nonempty (hpf ▸ p.getLast?_eq_some_finish)
      _ = (pathsR x).inf' (hpathsR_ne x hx) (fun p ↦ pathLength ℓ p.vertices) + ℓ x y := by
          rw [hEq]
  -- Define pipe volume V(r) = ∑_{e ∈ E(G[R]), x ∈ B(r)} c(e) * min(ℓ(e), r - distR x)
  let ER : Finset (U × U) := H.edgeFinset.filter fun e ↦ e.1 ∈ R ∧ e.2 ∈ R
  let ball (r : ℝ) : Finset U := reachR.filter fun x ↦ distR x ≤ r
  let pipeVol (r : ℝ) : ℝ :=
    ∑ e ∈ ER, if e.1 ∈ reachR ∧ distR e.1 ≤ r then
      (H.cap e.1 e.2 : ℝ) * min (ℓ e.1 e.2) (r - distR e.1) else 0
  let F (r : ℝ) : ℝ := pipeVol r + ε * V_tot
  -- Breakpoints in [0, r₀]: {0, r₀} ∪ {distR x} ∪ {distR x + ℓ e} filtered to [0, r₀]
  let pts_raw : Finset ℝ :=
    {0, r₀} ∪ (reachR.image distR) ∪ (ER.image fun e ↦ distR e.1 + ℓ e.1 e.2)
  let pts : Finset ℝ := pts_raw.filter fun t ↦ 0 ≤ t ∧ t ≤ r₀
  let s : List ℝ := pts.sort (· ≤ ·)
  have hs_sorted : s.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have hs_nodup : s.Nodup := Finset.sort_nodup pts (· ≤ ·)
  have hs_mem : ∀ x, x ∈ s ↔ x ∈ pts := fun x ↦ Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ s := (hs_mem 0).mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_rfl, le_of_lt hr₀⟩)
  have hr0_mem : r₀ ∈ s := (hs_mem r₀).mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), le_of_lt hr₀, le_rfl⟩)
  have hs_len : 2 ≤ s.length := by
    have hsub : ({0, r₀} : Finset ℝ) ⊆ pts := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (hs_mem 0).mp h0_mem
      · rw [Finset.mem_singleton.mp hx']; exact (hs_mem r₀).mp hr0_mem
    have hcard : 2 ≤ pts.card := by
      have : ({0, r₀} : Finset ℝ).card = 2 := Finset.card_pair (ne_of_lt hr₀)
      exact this ▸ Finset.card_le_card hsub
    have hlen_eq : s.length = pts.card := Finset.length_sort (· ≤ ·)
    omega
  have hs_lt : ∀ (i : ℕ) (hi : i + 1 < s.length), s[i] < s[i + 1] := by
    intro i hi
    have hle := List.pairwise_iff_getElem.mp hs_sorted i (i + 1) (by omega) hi (Nat.lt_succ_self i)
    have hne : s[i] ≠ s[i + 1] := fun h ↦ by
      have hinj := (List.nodup_iff_injective_getElem.mp hs_nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) h
      have : i = i + 1 := Fin.mk.inj hinj
      omega
    exact lt_of_le_of_ne hle hne
  have hs_head : s[0]'(by omega) = 0 := by
    have h0' : (0 : ℝ) ≤ s[0]'(by omega) :=
      (Finset.mem_filter.mp ((hs_mem _).mp (List.getElem_mem _))).2.1
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h0_mem
    have hle : s[0]'(by omega) ≤ 0 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_of_eq hjeq
      · exact hjeq ▸ List.pairwise_iff_getElem.mp hs_sorted 0 j _ hj hjpos
    exact le_antisymm hle h0'
  have hs_last : s[s.length - 1]'(by omega) = r₀ := by
    have hr' : s[s.length - 1]'(by omega) ≤ r₀ :=
      (Finset.mem_filter.mp ((hs_mem _).mp (List.getElem_mem _))).2.2
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hr0_mem
    have hge : r₀ ≤ s[s.length - 1]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with hje | hjlt
      · have h_eq : s[j] = s[s.length - 1]'(by omega) := by congr 1
        linarith
      · have hle := List.pairwise_iff_getElem.mp hs_sorted j (s.length - 1) hj (by omega) hjlt
        linarith
    exact le_antisymm hr' hge
  let m := s.length - 1
  have hm_pos : 0 < m := by omega
  -- Key properties of F on each subinterval [s[i], s[i+1]]:
  -- (a) pipeVol 0 = 0
  have hpipe0 : pipeVol 0 = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    split_ifs with h
    · have hd0 : distR e.1 = 0 := le_antisymm h.2 (hdistR_nonneg e.1 h.1)
      have hmin : min (ℓ e.1 e.2) (0 - distR e.1) = 0 := by
        rw [hd0, sub_zero, min_eq_right (hℓ e.1 e.2)]
      rw [hmin, mul_zero]
    · rfl
  -- (b) pipeVol (s[i+1]) ≤ ∑_{e ∈ ER, e.1 ∈ ball (s[i])} c(e) ℓ(e)
  have hpipe_le_ball : ∀ i : Fin m,
      pipeVol (s[i.1 + 1]'(by omega)) ≤
        ∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧ e.2 ∈ R),
          (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 := by
    intro i
    have hER_sub : (H.edgeFinset.filter fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧ e.2 ∈ R) ⊆ ER := by
      intro e he
      simp only [Finset.mem_filter] at he
      exact Finset.mem_filter.mpr ⟨he.1, (Finset.mem_filter.mp (Finset.mem_filter.mp he.2.1).1).1,
        he.2.2⟩
    have hrewrite : (∑ e ∈ H.edgeFinset.filter
          (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧ e.2 ∈ R), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) =
        ∑ e ∈ ER, if e.1 ∈ ball (s[i.1]'(by omega)) then
          (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [ER, ball, reachR, Finset.mem_filter]
      tauto
    rw [hrewrite]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs with h1 h2
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    · -- e.1 ∈ reachR, distR e.1 ≤ s[i+1], yet e.1 ∉ ball (s[i]) means s[i] < distR e.1 ≤ s[i+1].
      -- Since distR e.1 is a breakpoint in [0, r₀], distR e.1 = s[i+1], so s[i+1] - distR e.1 = 0!
      have hgt : s[i.1]'(by omega) < distR e.1 := by
        by_contra hle; push Not at hle
        exact h2 (Finset.mem_filter.mpr ⟨h1.1, hle⟩)
      have hmem_d : distR e.1 ∈ s := (hs_mem _).mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1.1)),
          hdistR_nonneg e.1 h1.1,
          h1.2.trans (Finset.mem_filter.mp ((hs_mem _).mp (List.getElem_mem _))).2.2⟩)
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem_d
      have hji : i.1 < j := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := List.pairwise_iff_getElem.mp hs_sorted j i.1 hj (by omega) hlt; linarith
      have hj_le : j ≤ i.1 + 1 := by
        by_contra hgt'; push Not at hgt'
        have hle' := List.pairwise_iff_getElem.mp hs_sorted (i.1 + 1) j (by omega) hj hgt'
        have hne : s[i.1 + 1]'(by omega) ≠ s[j] := fun h ↦ by
          have := (List.nodup_iff_injective_getElem.mp hs_nodup)
            (a₁ := ⟨i.1 + 1, by omega⟩) (a₂ := ⟨j, hj⟩) h
          have := Fin.mk.inj this; omega
        linarith [lt_of_le_of_ne hle' hne]
      have hjeq' : j = i.1 + 1 := by omega
      have hdeq : distR e.1 = s[i.1 + 1]'(by omega) := hjeq.symm.trans (by subst hjeq'; rfl)
      have hmin : min (ℓ e.1 e.2) (s[i.1 + 1]'(by omega) - distR e.1) = 0 := by
        rw [hdeq, sub_self, min_eq_right (hℓ e.1 e.2)]
      simp [hmin]
    · exact mul_nonneg (Nat.cast_nonneg _) (hℓ e.1 e.2)
    · exact le_rfl
  -- (c) pipeVol r ≤ V_tot for all r
  have hpipe_le_Vtot : ∀ r, pipeVol r ≤ V_tot := fun r ↦ by
    refine (Finset.sum_le_sum fun e _ ↦ ?_).trans hVtot
    split_ifs
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    · exact mul_nonneg (Nat.cast_nonneg _) (hℓ e.1 e.2)
  -- (d) pipeVol is nondecreasing and grows by at least (s[i+1] - s[i]) * cut_R(ball (s[i]))
  have hstep_grow : ∀ i : Fin m,
      (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
        (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧
            e.2 ∈ R \ ball (s[i.1]'(by omega))), (H.cap e.1 e.2 : ℝ)) ≤
      pipeVol (s[i.1 + 1]'(by omega)) - pipeVol (s[i.1]'(by omega)) := by
    intro i
    have hsi_lt : s[i.1]'(by omega) < s[i.1 + 1]'(by omega) := hs_lt i.1 (by omega)
    have hcut_eq : (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧
            e.2 ∈ R \ ball (s[i.1]'(by omega))), (H.cap e.1 e.2 : ℝ)) =
        ∑ e ∈ ER, if e.1 ∈ ball (s[i.1]'(by omega)) ∧ e.2 ∉ ball (s[i.1]'(by omega)) then
          (H.cap e.1 e.2 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [ER, ball, reachR, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hcut_eq, Finset.mul_sum]
    unfold pipeVol
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e heER ↦ ?_
    have heH : H.digraph.Adj e.1 e.2 := (H.mem_edgeFinset e).mp (Finset.mem_filter.mp heER).1
    have he2R : e.2 ∈ R := (Finset.mem_filter.mp heER).2.2
    by_cases hcross : e.1 ∈ ball (s[i.1]'(by omega)) ∧ e.2 ∉ ball (s[i.1]'(by omega))
    · obtain ⟨he1r, hd1le⟩ := Finset.mem_filter.mp hcross.1
      have ⟨he2r, htri⟩ := hdistR_edge e.1 he1r e.2 he2R heH
      have hd2gt : s[i.1]'(by omega) < distR e.2 := by
        by_contra hle; push Not at hle
        exact hcross.2 (Finset.mem_filter.mpr ⟨he2r, hle⟩)
      -- Since distR e.2 > s[i] and distR e.2 is a breakpoint (or > r₀), distR e.2 ≥ s[i+1]!
      have hd2_ge : s[i.1 + 1]'(by omega) ≤ distR e.2 := by
        by_cases hle_r0 : distR e.2 ≤ r₀
        · have hmem2 : distR e.2 ∈ s := (hs_mem _).mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he2r)),
              hdistR_nonneg e.2 he2r, hle_r0⟩)
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem2
          have hji : i.1 < j := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · linarith
            · have := List.pairwise_iff_getElem.mp hs_sorted j i.1 hj (by omega) hlt; linarith
          rcases eq_or_lt_of_le (show i.1 + 1 ≤ j by omega) with heq | hlt
          · exact le_of_eq (by subst heq; exact hjeq)
          · exact hjeq ▸ List.pairwise_iff_getElem.mp hs_sorted (i.1 + 1) j (by omega) hj hlt
        · have hsi1_le : s[i.1 + 1]'(by omega) ≤ r₀ :=
            (Finset.mem_filter.mp ((hs_mem _).mp (List.getElem_mem _))).2.2
          linarith
      -- Therefore s[i+1] - distR e.1 ≤ distR e.2 - distR e.1 ≤ ℓ e.1 e.2!
      have hmin1 : min (ℓ e.1 e.2) (s[i.1 + 1]'(by omega) - distR e.1) =
          s[i.1 + 1]'(by omega) - distR e.1 := min_eq_right (by linarith)
      have hmin0 : min (ℓ e.1 e.2) (s[i.1]'(by omega) - distR e.1) =
          s[i.1]'(by omega) - distR e.1 := min_eq_right (by linarith)
      have hd1le' : distR e.1 ≤ s[i.1 + 1]'(by omega) := le_trans hd1le (le_of_lt hsi_lt)
      simp only [hcross.1, hcross.2, not_false_eq_true, and_self, ↓reduceIte, he1r, hd1le,
        hd1le', hmin1, hmin0]
      ring_nf; exact le_rfl
    · simp only [hcross, ↓reduceIte, mul_zero]
      split_ifs with h1 h2 h2
      · refine sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact min_le_min_left _ (by linarith)
      · rw [sub_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (le_min (hℓ e.1 e.2) (by linarith [h1.2]))
      · exfalso
        exact h1 ⟨h2.1, le_trans h2.2 (le_of_lt hsi_lt)⟩
      · linarith
  -- (e) Positivity of F(r) and monotonicity F(s[i]) ≤ F(s[i+1])
  have hF_pos : ∀ r, 0 < F r := fun r ↦ by
    have hpipe0' : 0 ≤ pipeVol r := Finset.sum_nonneg fun e _ ↦ by
      split_ifs with h
      · exact mul_nonneg (Nat.cast_nonneg _) (le_min (hℓ e.1 e.2) (by linarith [h.2]))
      · exact le_rfl
    have : 0 < ε * V_tot := mul_pos hε hVpos
    linarith
  have hF_mono : ∀ i : Fin m, F (s[i.1]'(by omega)) ≤ F (s[i.1 + 1]'(by omega)) := fun i ↦ by
    have h := hstep_grow i
    have hnonneg : 0 ≤ (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
        (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧
            e.2 ∈ R \ ball (s[i.1]'(by omega))), (H.cap e.1 e.2 : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt (hs_lt i.1 (by omega))))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    change pipeVol (s[i.1]'(by omega)) + ε * V_tot ≤
      pipeVol (s[i.1 + 1]'(by omega)) + ε * V_tot
    linarith
  -- (f) Discrete log-telescoping: ∑_i (F(s[i+1]) - F(s[i])) / F(s[i+1]) ≤ ln(1 + 1/ε)
  have hlog_step : ∀ i : Fin m,
      (F (s[i.1 + 1]'(by omega)) - F (s[i.1]'(by omega))) / F (s[i.1 + 1]'(by omega)) ≤
        Real.log (F (s[i.1 + 1]'(by omega))) - Real.log (F (s[i.1]'(by omega))) := by
    intro i
    have ha : 0 < F (s[i.1]'(by omega)) := hF_pos _
    have hb : 0 < F (s[i.1 + 1]'(by omega)) := hF_pos _
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hlog
    have hdiv : (F (s[i.1 + 1]'(by omega)) - F (s[i.1]'(by omega))) / F (s[i.1 + 1]'(by omega)) =
        1 - F (s[i.1]'(by omega)) / F (s[i.1 + 1]'(by omega)) := by
      field_simp
    linarith
  have htelesc_log :
      (∑ i : Fin m, (Real.log (F (s[i.1 + 1]'(by omega))) - Real.log (F (s[i.1]'(by omega))))) =
        Real.log (F r₀) - Real.log (F 0) := by
    let g : ℕ → ℝ := fun k ↦ if hk : k < s.length then Real.log (F s[k]) else 0
    have h := sum_fin_sub_lt g m m le_rfl
    have hEq : (∑ i : Fin m,
          (Real.log (F (s[i.1 + 1]'(by omega))) - Real.log (F (s[i.1]'(by omega))))) =
        ∑ i : Fin m, if i.1 < m then g (i.1 + 1) - g i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.1 + 1 < s.length := by omega
      have hi0 : i.1 < s.length := by omega
      simp only [i.2, ↓reduceIte, g, hi1, hi0, ↓reduceDIte]
    rw [hEq, h]
    have hm1 : m < s.length := by omega
    have h0 : 0 < s.length := by omega
    simp only [g, hm1, h0, ↓reduceDIte, hs_head, show s[m]'hm1 = r₀ from hs_last]
  have hlog_bound : Real.log (F r₀) - Real.log (F 0) ≤ Real.log (1 + 1 / ε) := by
    rw [← Real.log_div (ne_of_gt (hF_pos r₀)) (ne_of_gt (hF_pos 0))]
    refine Real.log_le_log (div_pos (hF_pos r₀) (hF_pos 0)) ?_
    have hF0 : F 0 = ε * V_tot := by simp [F, hpipe0]
    have hFr0 : F r₀ ≤ (1 + ε) * V_tot := by
      have := hpipe_le_Vtot r₀
      change pipeVol r₀ + ε * V_tot ≤ (1 + ε) * V_tot
      linarith
    rw [hF0]
    have hratio : (1 + ε) * V_tot / (ε * V_tot) = 1 + 1 / ε := by
      field_simp [ne_of_gt hε, ne_of_gt hVpos]
      ring
    rw [← hratio]
    exact div_le_div_of_nonneg_right hFr0 (le_of_lt (mul_pos hε hVpos))
  -- (g) Sum length of intervals = r₀
  have hsum_dt : (∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega))) = r₀ := by
    let g : ℕ → ℝ := fun k ↦ if hk : k < s.length then s[k] else 0
    have h := sum_fin_sub_lt g m m le_rfl
    have hEq : (∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega))) =
        ∑ i : Fin m, if i.1 < m then g (i.1 + 1) - g i.1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.1 + 1 < s.length := by omega
      have hi0 : i.1 < s.length := by omega
      simp only [i.2, ↓reduceIte, g, hi1, hi0, ↓reduceDIte]
    rw [hEq, h]
    have hm1 : m < s.length := by omega
    have h0 : 0 < s.length := by omega
    simp only [g, hm1, h0, ↓reduceDIte, hs_head, show s[m]'hm1 = r₀ from hs_last, sub_zero]
  -- (h) Averaging: ∃ i : Fin m such that cut(ball s[i]) / F(s[i+1]) ≤ ln(1 + 1/ε) / r₀
  have havg : ∃ i : Fin m,
      (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧
          e.2 ∈ R \ ball (s[i.1]'(by omega))), (H.cap e.1 e.2 : ℝ)) ≤
        (Real.log (1 + 1 / ε) / r₀) * F (s[i.1 + 1]'(by omega)) := by
    by_contra hall
    push Not at hall
    have hstrict : Real.log (1 + 1 / ε) <
        ∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
          (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧
              e.2 ∈ R \ ball (s[i.1]'(by omega))), (H.cap e.1 e.2 : ℝ)) /
            F (s[i.1 + 1]'(by omega)) := by
      have h1 : Real.log (1 + 1 / ε) =
          ∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
            (Real.log (1 + 1 / ε) / r₀) := by
        rw [← Finset.sum_mul, hsum_dt, mul_div_cancel₀ _ (ne_of_gt hr₀)]
      rw [h1]
      refine Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
        ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
      have hdt : 0 < s[i.1 + 1]'(by omega) - s[i.1]'(by omega) :=
        sub_pos.mpr (hs_lt i.1 (by omega))
      have hFb : 0 < F (s[i.1 + 1]'(by omega)) := hF_pos _
      have hi := hall i
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left ((lt_div_iff₀ hFb).mpr hi) hdt
    have hupper : (∑ i : Fin m, (s[i.1 + 1]'(by omega) - s[i.1]'(by omega)) *
          (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧
              e.2 ∈ R \ ball (s[i.1]'(by omega))), (H.cap e.1 e.2 : ℝ)) /
            F (s[i.1 + 1]'(by omega))) ≤ Real.log (1 + 1 / ε) := by
      calc _ ≤ ∑ i : Fin m, (F (s[i.1 + 1]'(by omega)) - F (s[i.1]'(by omega))) /
                F (s[i.1 + 1]'(by omega)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hFdiff : F (s[i.1 + 1]'(by omega)) - F (s[i.1]'(by omega)) =
                  pipeVol (s[i.1 + 1]'(by omega)) - pipeVol (s[i.1]'(by omega)) := by
                dsimp only [F]; ring
              rw [hFdiff]
              exact div_le_div_of_nonneg_right (hstep_grow i) (le_of_lt (hF_pos _))
        _ ≤ ∑ i : Fin m, (Real.log (F (s[i.1 + 1]'(by omega))) -
              Real.log (F (s[i.1]'(by omega)))) := Finset.sum_le_sum fun i _ ↦ hlog_step i
        _ = Real.log (F r₀) - Real.log (F 0) := htelesc_log
        _ ≤ Real.log (1 + 1 / ε) := hlog_bound
    linarith
  obtain ⟨i, hi⟩ := havg
  refine ⟨ball (s[i.1]'(by omega)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · refine Finset.mem_filter.mpr ⟨hu_reach, ?_⟩
    rw [hdistR_u]
    exact (Finset.mem_filter.mp ((hs_mem _).mp (List.getElem_mem _))).2.1
  · intro x hx
    obtain ⟨hxr, hdx⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hp, hEq⟩ := Finset.exists_mem_eq_inf' (hpathsR_ne x hxr)
      (fun p : SimplePath H.digraph ↦ pathLength ℓ p.vertices)
    obtain ⟨_, hps, hpf, hpR⟩ := Finset.mem_filter.mp hp
    have hsi_le : s[i.1]'(by omega) ≤ r₀ :=
      (Finset.mem_filter.mp ((hs_mem _).mp (List.getElem_mem _))).2.2
    have hdx' : pathLength ℓ p.vertices ≤ s[i.1]'(by omega) := by
      have : distR x = pathLength ℓ p.vertices := by
        simp only [distR, hxr, ↓reduceDIte, hEq]
      linarith
    exact ⟨p, hps, hpf, hpR, le_trans hdx' hsi_le⟩
  · have hlog_nonneg : 0 ≤ Real.log (1 + 1 / ε) / r₀ :=
      div_nonneg (Real.log_nonneg (by linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) hε]))
        (le_of_lt hr₀)
    calc _ ≤ (Real.log (1 + 1 / ε) / r₀) * F (s[i.1 + 1]'(by omega)) := hi
      _ ≤ (Real.log (1 + 1 / ε) / r₀) *
            ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ ball (s[i.1]'(by omega)) ∧ e.2 ∈ R),
                (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) + ε * V_tot) :=
          mul_le_mul_of_nonneg_left (by
            change pipeVol (s[i.1 + 1]'(by omega)) + ε * V_tot ≤ _
            linarith [hpipe_le_ball i]) hlog_nonneg

/-- Case 2 helper: carving disjoint balls out of a heavy set `U⁺` of small-ball centers produces a
balanced cut violating `ψ`-cut-expansion if `r₀ > 8 ln(1 + |U|) · V_tot / (ψ · d(U))`. -/
private theorem not_heavy_small_outballs {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    {d : U → ℝ} {ψ : ℝ} (hcut : IsCutExpanding H d ψ)
    {ℓ : U → U → ℝ} (hℓ : ∀ x y, 0 ≤ ℓ x y)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hVpos : 0 < ∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2)
    (hdpos : 0 < ∑ u : U, d u)
    (hheavy : (∑ u : U, d u) / 2 ≤
      ∑ u ∈ Finset.univ.filter (fun u ↦
        (∑ v ∈ Finset.univ.filter (fun v ↦ shortestDist H hsc ℓ u v ≤ r₀), d v) ≤
          (∑ w : U, d w) / 4), d u) :
    r₀ ≤ 8 * Real.log (1 + (Fintype.card U : ℝ)) *
      (∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) / (ψ * ∑ u : U, d u) := by
  classical
  let V_tot := ∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2
  let dTot := ∑ u : U, d u
  let n : ℕ := Fintype.card U
  have hn_pos : 0 < n := by
    by_contra h0
    have h0' : n = 0 := by omega
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0'
    have : dTot = 0 := by simp [dTot]
    linarith
  let ε : ℝ := 1 / (n : ℝ)
  have hε : 0 < ε := by positivity
  have hlog_eq : Real.log (1 + 1 / ε) = Real.log (1 + (n : ℝ)) := by
    congr 1; simp [ε]
  let Uplus : Finset U := Finset.univ.filter fun u ↦
    (∑ v ∈ Finset.univ.filter (fun v ↦ shortestDist H hsc ℓ u v ≤ r₀), d v) ≤ dTot / 4
  -- Inductive ball carving: starting from A ⊆ univ, find A_final ⊇ A with
  -- dTot/4 ≤ d(A_final) ≤ dTot/2 and δ(A_final) ≤ ...
  suffices hcarve : ∀ (k : ℕ) (A : Finset U), (Finset.univ \ A).card ≤ k →
      (∑ v ∈ A, d v) ≤ dTot / 2 →
      (∑ e ∈ H.outEdges A, (H.cap e.1 e.2 : ℝ)) ≤
        (Real.log (1 + (n : ℝ)) / r₀) *
          ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
            (A.card : ℝ) * ε * V_tot) →
      ∃ A' : Finset U, dTot / 4 ≤ (∑ v ∈ A', d v) ∧ (∑ v ∈ A', d v) ≤ dTot / 2 ∧
        (∑ e ∈ H.outEdges A', (H.cap e.1 e.2 : ℝ)) ≤
          (Real.log (1 + (n : ℝ)) / r₀) *
            ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A'), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
              (A'.card : ℝ) * ε * V_tot) by
    have h0_out : H.outEdges ∅ = ∅ := by ext e; simp
    obtain ⟨A', hA'lo, hA'hi, hA'cut⟩ := hcarve n ∅ (by simp [n])
      (by simp; linarith) (by rw [h0_out]; simp)
    have hexp : ψ * (dTot / 4) ≤ (H.outCutSize A' : ℝ) := by
      have h1 := (hcut.cut_ge A' hA'hi).trans (min_le_left _ _)
      have h2 : ψ * (dTot / 4) ≤ ψ * (∑ v ∈ A', d v) :=
        mul_le_mul_of_nonneg_left hA'lo (le_of_lt hcut.psi_pos)
      linarith
    have hout_eq : (H.outCutSize A' : ℝ) = ∑ e ∈ H.outEdges A', (H.cap e.1 e.2 : ℝ) := by
      rw [H.outCutSize_eq, H.edgeWeight_eq_sum]
      rw [Nat.cast_sum]
    have hvol_le : (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A'),
        (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) ≤ V_tot :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hℓ e.1 e.2)
    have hcard_le : (A'.card : ℝ) * ε ≤ 1 := by
      have hle : (A'.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_univ A'
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      calc (A'.card : ℝ) * (1 / (n : ℝ)) = (A'.card : ℝ) / (n : ℝ) := by ring
        _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hle (le_of_lt hn')
        _ = 1 := div_self (ne_of_gt hn')
    have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ)) / r₀ :=
      div_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]))
        (le_of_lt hr₀)
    have hcut_upper : (H.outCutSize A' : ℝ) ≤ (2 * Real.log (1 + (n : ℝ)) / r₀) * V_tot := by
      rw [hout_eq]
      calc _ ≤ (Real.log (1 + (n : ℝ)) / r₀) * (V_tot + 1 * V_tot) :=
              hA'cut.trans (mul_le_mul_of_nonneg_left
                (add_le_add hvol_le (mul_le_mul_of_nonneg_right hcard_le (le_of_lt hVpos)))
                hlog_nn)
        _ = (2 * Real.log (1 + (n : ℝ)) / r₀) * V_tot := by ring
    have hcomb : ψ * (dTot / 4) ≤ (2 * Real.log (1 + (n : ℝ)) / r₀) * V_tot :=
      hexp.trans hcut_upper
    rw [le_div_iff₀ (mul_pos hcut.psi_pos hdpos)]
    have := mul_le_mul_of_nonneg_right hcomb (le_of_lt hr₀)
    have hr0_ne : r₀ ≠ 0 := ne_of_gt hr₀
    field_simp [hr0_ne] at this
    linarith
  intro k
  induction k with
  | zero =>
    intro A hrem _ _
    have hAuniv : A = Finset.univ := by
      have h0 : (Finset.univ \ A).card = 0 := Nat.le_zero.mp hrem
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact Finset.Subset.antisymm (Finset.subset_univ A) h0
    subst hAuniv
    linarith
  | succ k ih =>
    intro A hrem hAle hAcut
    by_cases hdone : dTot / 4 ≤ ∑ v ∈ A, d v
    · exact ⟨A, hdone, hAle, hAcut⟩
    · push Not at hdone
      let R : Finset U := Finset.univ \ A
      have hUplus_inter : (Uplus ∩ R).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsub : Uplus ⊆ A := fun x hx ↦ by
          by_contra hxA
          have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
          have : x ∈ Uplus ∩ R := Finset.mem_inter.mpr ⟨hx, hxR⟩
          rw [hempty] at this; exact Finset.notMem_empty x this
        have hsum_le : ∑ v ∈ Uplus, d v ≤ ∑ v ∈ A, d v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hcut.weight_nonneg v
        linarith
      obtain ⟨u, hu⟩ := hUplus_inter
      have huU : u ∈ Uplus := (Finset.mem_inter.mp hu).1
      have huR : u ∈ R := (Finset.mem_inter.mp hu).2
      have hER_le : ∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ R ∧ e.2 ∈ R),
          (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 ≤ V_tot :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (hℓ e.1 e.2)
      obtain ⟨B, hBR, huB, hBdist, hBcut⟩ :=
        exists_low_expansion_ball H R u huR hℓ hr₀ hε hER_le hVpos
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        (Finset.mem_sdiff.mp (hBR hxB)).2 hxA
      have hBd_le : ∑ v ∈ B, d v ≤ dTot / 4 := by
        have hBsub : B ⊆ Finset.univ.filter fun v ↦ shortestDist H hsc ℓ u v ≤ r₀ := by
          intro v hv
          obtain ⟨p, hps, hpf, _, hplen⟩ := hBdist v hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          have hle := shortestDist_le H hsc ℓ p
          rw [hps, hpf] at hle
          exact le_trans hle hplen
        have h1 : ∑ v ∈ B, d v ≤ ∑ v ∈ Finset.univ.filter
            (fun v ↦ shortestDist H hsc ℓ u v ≤ r₀), d v :=
          Finset.sum_le_sum_of_subset_of_nonneg hBsub fun v _ _ ↦ hcut.weight_nonneg v
        exact h1.trans (Finset.mem_filter.mp huU).2
      let A' := A ∪ B
      have hA'rem : (Finset.univ \ A').card ≤ k := by
        have hssub : Finset.univ \ A' ⊂ Finset.univ \ A := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left, ?_⟩
          intro heq
          have hu1 : u ∈ Finset.univ \ A := huR
          rw [← heq] at hu1
          exact (Finset.mem_sdiff.mp hu1).2 (Finset.mem_union_right A huB)
        have hlt := Finset.card_lt_card hssub
        omega
      have hA'd : ∑ v ∈ A', d v ≤ dTot / 2 := by
        rw [Finset.sum_union hdisj]
        linarith
      have hA'cut : (∑ e ∈ H.outEdges A', (H.cap e.1 e.2 : ℝ)) ≤
          (Real.log (1 + (n : ℝ)) / r₀) *
            ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A'), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
              (A'.card : ℝ) * ε * V_tot) := by
        -- Every edge leaving A ∪ B either leaves A or goes from B into R \ B
        have hout_sub : H.outEdges A' ⊆
            H.outEdges A ∪ H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B) := by
          intro e he
          obtain ⟨hadj, h1, h2⟩ := (H.mem_outEdges A' e).mp he
          rw [Finset.mem_union] at h1 h2 ⊢
          rcases h1 with h1A | h1B
          · exact Or.inl ((H.mem_outEdges A e).mpr ⟨hadj, h1A, fun h ↦ h2 (Or.inl h)⟩)
          · refine Or.inr (Finset.mem_filter.mpr ⟨(H.mem_edgeFinset e).mpr hadj, h1B, ?_⟩)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ e.2, fun h ↦ h2 (Or.inl h)⟩, fun h ↦ h2 (Or.inr h)⟩
        have hcut_split : (∑ e ∈ H.outEdges A', (H.cap e.1 e.2 : ℝ)) ≤
            (∑ e ∈ H.outEdges A, (H.cap e.1 e.2 : ℝ)) +
            (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B), (H.cap e.1 e.2 : ℝ)) := by
          calc _ ≤ ∑ e ∈ H.outEdges A ∪
                H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B), (H.cap e.1 e.2 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hout_sub fun _ _ _ ↦ Nat.cast_nonneg _
            _ ≤ _ := by
                have := Finset.sum_union_inter
                  (s₁ := H.outEdges A)
                  (s₂ := H.edgeFinset.filter fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B)
                  (f := fun e : U × U ↦ (H.cap e.1 e.2 : ℝ))
                have hnn : 0 ≤ ∑ e ∈ H.outEdges A ∩
                    H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B), (H.cap e.1 e.2 : ℝ) :=
                  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
                linarith
        have hvol_B : (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R),
            (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) ≤
            ∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
            simp only [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.1⟩)
            fun e _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hℓ e.1 e.2)
        have hvol_union : (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A),
              (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
            (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) =
            ∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A'), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 := by
          rw [← Finset.sum_union]
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e; simp [A', and_or_left]
          · exact Finset.disjoint_left.mpr fun e heA heB ↦
              Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp heA).2
                (Finset.mem_filter.mp heB).2
        have hBcard : (1 : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ⟨u, huB⟩
        have hA'card : (A.card : ℝ) + 1 ≤ (A'.card : ℝ) := by
          have : A'.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
          have : (A'.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast this
          linarith
        have hlog_nn : 0 ≤ Real.log (1 + (n : ℝ)) / r₀ :=
          div_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]))
            (le_of_lt hr₀)
        rw [hlog_eq] at hBcut
        have hBcut' : (∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B ∧ e.2 ∈ R \ B),
            (H.cap e.1 e.2 : ℝ)) ≤
            (Real.log (1 + (n : ℝ)) / r₀) *
              ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
                ε * V_tot) :=
          hBcut.trans (mul_le_mul_of_nonneg_left (add_le_add hvol_B le_rfl) hlog_nn)
        calc (∑ e ∈ H.outEdges A', (H.cap e.1 e.2 : ℝ))
            ≤ (Real.log (1 + (n : ℝ)) / r₀) *
                ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
                  (A.card : ℝ) * ε * V_tot) +
              (Real.log (1 + (n : ℝ)) / r₀) *
                ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ B), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
                  ε * V_tot) := hcut_split.trans (add_le_add hAcut hBcut')
          _ = (Real.log (1 + (n : ℝ)) / r₀) *
                ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A'), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
                  ((A.card : ℝ) + 1) * ε * V_tot) := by
                rw [← hvol_union]; ring
          _ ≤ (Real.log (1 + (n : ℝ)) / r₀) *
                ((∑ e ∈ H.edgeFinset.filter (fun e ↦ e.1 ∈ A'), (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) +
                  (A'.card : ℝ) * ε * V_tot) := by
                refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hlog_nn
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hA'card (le_of_lt hε)) (le_of_lt hVpos)
      exact ih A' hA'rem hA'd hA'cut

/-- **Directed Leighton–Rao Product Flow-Cut Theorem**: on any strongly connected `ψ`-cut-expanding
weighted digraph `H` on `n` vertices, the `d`-weighted product demand can be routed inside `H`
with congestion `(18 · ln(1 + n) + 8) / ψ`. -/
theorem productDemand_canRoute_of_cutExpanding {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    {d : U → ℝ} {ψ : ℝ} (hcut : IsCutExpanding H d ψ) :
    CanRoute H (productDemand d hcut.weight_nonneg)
      ((18 * Real.log (1 + (Fintype.card U : ℝ)) + 8) / ψ) := by
  classical
  let dTot := ∑ u : U, d u
  let γ₀ := (18 * Real.log (1 + (Fintype.card U : ℝ)) + 8) / ψ
  by_cases hd0 : ¬ 0 < dTot
  · -- Zero demand: route by zero routing
    rw [canRoute_iff]
    refine ⟨⟨fun _ ↦ 0, fun _ ↦ le_rfl⟩, ?_, ?_⟩
    · rw [Routing.routes_iff]
      intro u v
      rw [productDemand_val]
      have hd0' : ¬ 0 < ∑ w : U, d w := hd0
      simp [hd0']
    · rw [Routing.hasCongestion_iff]
      intro u v _
      have hγ : 0 ≤ γ₀ := div_nonneg
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + (Fintype.card U : ℝ) by
          linarith [show (0 : ℝ) ≤ (Fintype.card U : ℝ) from Nat.cast_nonneg _])])
        (le_of_lt hcut.psi_pos)
      simp only [ite_self, finsum_zero]
      exact mul_nonneg hγ (Nat.cast_nonneg _)
  · push Not at hd0
    by_contra hnot
    obtain ⟨ℓ, hℓ0, hstrict⟩ :=
      exists_metric_of_not_canRoute H hsc (productDemand d hcut.weight_nonneg) γ₀ hnot
    let V_tot := ∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2
    have hVnn : 0 ≤ V_tot := Finset.sum_nonneg fun e _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hℓ0 e.1 e.2)
    have hVpos : 0 < V_tot := by
      by_contra hVle
      have hV0 : V_tot = 0 := le_antisymm (not_lt.mp hVle) hVnn
      have hℓzero : ∀ e ∈ H.edgeFinset, ℓ e.1 e.2 = 0 := by
        intro e he
        have hterm0 : (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
            mul_nonneg (Nat.cast_nonneg _) (hℓ0 a.1 a.2))).mp hV0 e he
        have hcap : (0 : ℝ) < (H.cap e.1 e.2 : ℝ) :=
          Nat.cast_pos.mpr ((H.cap_pos_iff e.1 e.2).mpr ((H.mem_edgeFinset e).mp he))
        exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hcap)
      have hdist0 : ∀ u v, shortestDist H hsc ℓ u v = 0 := by
        intro u v
        obtain ⟨p, hps, hpf, hplen⟩ := exists_shortestDist_path H hsc ℓ u v
        rw [← hplen]
        rw [pathLength_eq_sum]
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact hℓzero e ((H.mem_edgeFinset e).mpr (p.adj e he))
      have hV0' : ∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2 = 0 := hV0
      simp only [hV0', mul_zero, hdist0, Finset.sum_const_zero] at hstrict
      exact lt_irrefl 0 hstrict
    let r₀ : ℝ := 9 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot)
    have hcard_pos : 0 < Fintype.card U := by
      by_contra h0
      have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
      have : dTot = 0 := by simp [dTot]
      linarith
    have hlog_pos : 0 < Real.log (1 + (Fintype.card U : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast hcard_pos
      exact Real.log_pos (by linarith)
    have hr₀_pos : 0 < r₀ :=
      div_pos (mul_pos (mul_pos (by norm_num) hlog_pos) hVpos) (mul_pos hcut.psi_pos hd0)
    -- Case split: exists a center w with large in-ball AND large out-ball at radius r₀
    by_cases hcenter : ∃ w : U,
        dTot / 4 < ∑ y ∈ Finset.univ.filter (fun y ↦ shortestDist H hsc ℓ w y ≤ r₀), d y ∧
        dTot / 4 < ∑ x ∈ Finset.univ.filter (fun x ↦ shortestDist H hsc ℓ x w ≤ r₀), d x
    · -- Case 1: layer_sum_bound on out-balls and in-balls around w + triangle inequality
      obtain ⟨w, hw_out, hw_in⟩ := hcenter
      have hout_bound :
          (ψ / 4) * (∑ y : U, d y * max 0 (shortestDist H hsc ℓ w y - r₀)) ≤ V_tot := by
        refine layer_sum_bound H hℓ0 (f := fun y ↦ shortestDist H hsc ℓ w y)
          (fun a b hab ↦ (shortestDist_triangle H hsc hℓ0 w a b).trans
            (add_le_add le_rfl (shortestDist_le_edge H hsc hab ℓ))) ?_
        intro r hr
        let B := Finset.univ.filter fun x ↦ shortestDist H hsc ℓ w x ≤ r
        let Bc := Finset.univ.filter fun y ↦ r < shortestDist H hsc ℓ w y
        have hBc_eq : Bc = Bᶜ := by ext y; simp [B, Bc]
        have hsum_split : (∑ x ∈ B, d x) + (∑ y ∈ Bc, d y) = dTot := by
          rw [hBc_eq, Finset.sum_add_sum_compl]
        have hB_ge : dTot / 4 ≤ ∑ x ∈ B, d x := by
          have hsub : Finset.univ.filter (fun y ↦ shortestDist H hsc ℓ w y ≤ r₀) ⊆ B :=
            fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y,
              le_trans (Finset.mem_filter.mp hy).2 hr⟩
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hcut.weight_nonneg y
          linarith
        by_cases hhalf : ∑ y ∈ Bc, d y ≤ dTot / 2
        · have h1 := (hcut.cut_ge Bc hhalf).trans (min_le_right _ _)
          rw [hBc_eq, ← H.outCutSize_eq_inCutSize_compl, ← hBc_eq] at h1
          have hnn : 0 ≤ ∑ y ∈ Bc, d y := Finset.sum_nonneg fun y _ ↦ hcut.weight_nonneg y
          nlinarith [hcut.psi_pos]
        · have hBhalf : ∑ x ∈ B, d x ≤ dTot / 2 := by linarith
          have h1 := (hcut.cut_ge B hBhalf).trans (min_le_left _ _)
          have hBc_le : ∑ y ∈ Bc, d y ≤ dTot := by
            have hnn : 0 ≤ ∑ x ∈ B, d x := Finset.sum_nonneg fun x _ ↦ hcut.weight_nonneg x
            linarith
          nlinarith [hcut.psi_pos]
      -- In-ball bound via H.reverse!
      have hsc_rev : ∀ u v : U, Relation.ReflTransGen H.reverse.digraph.Adj u v := fun u v ↦ by
        rw [WeightedDigraph.reverse_digraph]
        exact Relation.reflTransGen_swap.mpr (hsc v u)
      have hcut_rev : IsCutExpanding H.reverse d ψ := by
        refine ⟨hcut.psi_pos, hcut.weight_nonneg, fun S hS ↦ ?_⟩
        have h1 := hcut.cut_ge S hS
        have hr1 : H.reverse.inCutSize S = H.outCutSize S := H.inCutSize_reverse S
        have hr2 : H.reverse.outCutSize S = H.inCutSize S := by
          have := H.reverse.inCutSize_reverse S
          rw [H.reverse_reverse] at this; exact this.symm
        rw [hr1, hr2, min_comm]
        exact h1
      have hin_bound :
          (ψ / 4) * (∑ x : U, d x * max 0 (shortestDist H hsc ℓ x w - r₀)) ≤ V_tot := by
        have hVrev : (∑ e ∈ H.reverse.edgeFinset, (H.reverse.cap e.1 e.2 : ℝ) * ℓ e.2 e.1) =
            V_tot := by
          refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_ ?_
          · intro e he
            simp only [WeightedDigraph.mem_edgeFinset, WeightedDigraph.reverse_digraph,
              Digraph.reverse_adj] at he ⊢
            exact he
          · intro e₁ _ e₂ _ h
            ext
            · exact congrArg Prod.snd h
            · exact congrArg Prod.fst h
          · intro e he
            refine ⟨(e.2, e.1), ?_, rfl⟩
            simp only [WeightedDigraph.mem_edgeFinset, WeightedDigraph.reverse_digraph,
              Digraph.reverse_adj] at he ⊢
            exact he
          · intro e _
            simp [WeightedDigraph.reverse_cap]
        rw [← hVrev]
        refine layer_sum_bound H.reverse (fun x y ↦ hℓ0 y x)
          (f := fun x ↦ shortestDist H hsc ℓ x w)
          (fun a b hab ↦ by
            have hab' : H.digraph.Adj b a := by
              rw [WeightedDigraph.reverse_digraph, Digraph.reverse_adj] at hab; exact hab
            exact (shortestDist_triangle H hsc hℓ0 b a w).trans
              (by linarith [shortestDist_le_edge H hsc hab' ℓ])) ?_
        intro r hr
        let B := Finset.univ.filter fun x ↦ shortestDist H hsc ℓ x w ≤ r
        let Bc := Finset.univ.filter fun y ↦ r < shortestDist H hsc ℓ y w
        have hBc_eq : Bc = Bᶜ := by ext y; simp [B, Bc]
        have hsum_split : (∑ x ∈ B, d x) + (∑ y ∈ Bc, d y) = dTot := by
          rw [hBc_eq, Finset.sum_add_sum_compl]
        have hB_ge : dTot / 4 ≤ ∑ x ∈ B, d x := by
          have hsub : Finset.univ.filter (fun x ↦ shortestDist H hsc ℓ x w ≤ r₀) ⊆ B :=
            fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              le_trans (Finset.mem_filter.mp hx).2 hr⟩
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hcut.weight_nonneg x
          linarith
        by_cases hhalf : ∑ y ∈ Bc, d y ≤ dTot / 2
        · have h1 := (hcut_rev.cut_ge Bc hhalf).trans (min_le_right _ _)
          rw [hBc_eq, ← H.reverse.outCutSize_eq_inCutSize_compl, ← hBc_eq] at h1
          have hnn : 0 ≤ ∑ y ∈ Bc, d y := Finset.sum_nonneg fun y _ ↦ hcut.weight_nonneg y
          nlinarith [hcut.psi_pos]
        · have hBhalf : ∑ x ∈ B, d x ≤ dTot / 2 := by linarith
          have h1 := (hcut_rev.cut_ge B hBhalf).trans (min_le_left _ _)
          have hBc_le : ∑ y ∈ Bc, d y ≤ dTot := by
            have hnn : 0 ≤ ∑ x ∈ B, d x := Finset.sum_nonneg fun x _ ↦ hcut.weight_nonneg x
            linarith
          nlinarith [hcut.psi_pos]
      -- Combine via triangle inequality:
      have hout_dist : ∑ y : U, d y * shortestDist H hsc ℓ w y ≤ r₀ * dTot + 4 * V_tot / ψ := by
        have hmax : ∑ y : U, d y * shortestDist H hsc ℓ w y ≤
            (∑ y : U, d y * max 0 (shortestDist H hsc ℓ w y - r₀)) + r₀ * dTot := by
          have h1 : r₀ * dTot = ∑ y : U, d y * r₀ := by
            rw [mul_comm, Finset.sum_mul]
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hle : shortestDist H hsc ℓ w y ≤ max 0 (shortestDist H hsc ℓ w y - r₀) + r₀ := by
            linarith [le_max_right (0 : ℝ) (shortestDist H hsc ℓ w y - r₀)]
          nlinarith [hcut.weight_nonneg y]
        have hdiv : ∑ y : U, d y * max 0 (shortestDist H hsc ℓ w y - r₀) ≤ 4 * V_tot / ψ := by
          rw [le_div_iff₀ hcut.psi_pos]; linarith
        linarith
      have hin_dist : ∑ x : U, d x * shortestDist H hsc ℓ x w ≤ r₀ * dTot + 4 * V_tot / ψ := by
        have hmax : ∑ x : U, d x * shortestDist H hsc ℓ x w ≤
            (∑ x : U, d x * max 0 (shortestDist H hsc ℓ x w - r₀)) + r₀ * dTot := by
          have h1 : r₀ * dTot = ∑ x : U, d x * r₀ := by
            rw [mul_comm, Finset.sum_mul]
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hle : shortestDist H hsc ℓ x w ≤ max 0 (shortestDist H hsc ℓ x w - r₀) + r₀ := by
            linarith [le_max_right (0 : ℝ) (shortestDist H hsc ℓ x w - r₀)]
          nlinarith [hcut.weight_nonneg x]
        have hdiv : ∑ x : U, d x * max 0 (shortestDist H hsc ℓ x w - r₀) ≤ 4 * V_tot / ψ := by
          rw [le_div_iff₀ hcut.psi_pos]; linarith
        linarith
      have htotal : (∑ x : U, ∑ y : U,
            (productDemand d hcut.weight_nonneg).val x y * shortestDist H hsc ℓ x y) ≤
          2 * r₀ * dTot + 8 * V_tot / ψ := by
        calc ∑ x : U, ∑ y : U,
              (productDemand d hcut.weight_nonneg).val x y * shortestDist H hsc ℓ x y
            ≤ ∑ x : U, ∑ y : U, (d x * d y / dTot) *
                (shortestDist H hsc ℓ x w + shortestDist H hsc ℓ w y) := by
              refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
              rw [productDemand_val]
              have hd0' : 0 < ∑ w : U, d w := hd0
              simp only [hd0', ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (shortestDist_triangle H hsc hℓ0 x w y)
                (div_nonneg (mul_nonneg (hcut.weight_nonneg x) (hcut.weight_nonneg y))
                  (le_of_lt hd0))
          _ = (∑ x : U, d x * shortestDist H hsc ℓ x w) +
              (∑ y : U, d y * shortestDist H hsc ℓ w y) := by
              have hsplit : ∀ x y : U, (d x * d y / dTot) *
                  (shortestDist H hsc ℓ x w + shortestDist H hsc ℓ w y) =
                  (d x * shortestDist H hsc ℓ x w) * (d y / dTot) +
                  (d x / dTot) * (d y * shortestDist H hsc ℓ w y) := fun x y ↦ by ring
              simp_rw [hsplit, Finset.sum_add_distrib]
              have hsum1 : (∑ x : U, ∑ y : U, (d x * shortestDist H hsc ℓ x w) * (d y / dTot)) =
                  ∑ x : U, d x * shortestDist H hsc ℓ x w := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt hd0), mul_one]
              have hsum2 : (∑ x : U, ∑ y : U, (d x / dTot) * (d y * shortestDist H hsc ℓ w y)) =
                  ∑ y : U, d y * shortestDist H hsc ℓ w y := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [← Finset.sum_mul, ← Finset.sum_div, div_self (ne_of_gt hd0), one_mul]
              rw [hsum1, hsum2]
          _ ≤ 2 * r₀ * dTot + 8 * V_tot / ψ := by
              have hadd : r₀ * dTot + 4 * V_tot / ψ + (r₀ * dTot + 4 * V_tot / ψ) =
                  2 * r₀ * dTot + 8 * V_tot / ψ := by ring
              linarith
      have hEq : 2 * r₀ * dTot + 8 * V_tot / ψ = γ₀ * V_tot := by
        dsimp only [r₀, γ₀]
        field_simp [ne_of_gt hcut.psi_pos, ne_of_gt hd0]
        ring
      linarith
    · -- Case 2: every vertex has either small out-ball OR small in-ball at radius r₀
      push Not at hcenter
      let Uplus := Finset.univ.filter fun u ↦
        (∑ y ∈ Finset.univ.filter (fun y ↦ shortestDist H hsc ℓ u y ≤ r₀), d y) ≤ dTot / 4
      let Uminus := Finset.univ.filter fun u ↦
        (∑ x ∈ Finset.univ.filter (fun x ↦ shortestDist H hsc ℓ x u ≤ r₀), d x) ≤ dTot / 4
      have hcov : Uplus ∪ Uminus = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Uplus, Uminus]
        by_cases h1 : (∑ y ∈ Finset.univ.filter (fun y ↦ shortestDist H hsc ℓ u y ≤ r₀), d y) ≤
            dTot / 4
        · exact Or.inl h1
        · exact Or.inr (hcenter u (not_le.mp h1))
      have hsum_cov : dTot ≤ (∑ u ∈ Uplus, d u) + (∑ u ∈ Uminus, d u) := by
        have h1 : dTot = ∑ u ∈ Uplus ∪ Uminus, d u := by rw [hcov]
        rw [h1]
        have h2 := Finset.sum_union_inter (s₁ := Uplus) (s₂ := Uminus) (f := d)
        have hnn : 0 ≤ ∑ u ∈ Uplus ∩ Uminus, d u := Finset.sum_nonneg fun u _ ↦ hcut.weight_nonneg u
        linarith
      by_cases hplus : dTot / 2 ≤ ∑ u ∈ Uplus, d u
      · have hcontra := not_heavy_small_outballs H hsc hcut hℓ0 hr₀_pos hVpos hd0 hplus
        have hlt : 8 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) < r₀ := by
          dsimp only [r₀]
          have hpos' : 0 < Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) :=
            div_pos (mul_pos hlog_pos hVpos) (mul_pos hcut.psi_pos hd0)
          linarith [show 8 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) =
            8 * (Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot)) by ring,
            show 9 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) =
            9 * (Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot)) by ring]
        linarith
      · -- Symmetric case on H.reverse with transposed lengths ℓ^R(u, v) = ℓ(v, u)
        have hminus : dTot / 2 ≤ ∑ u ∈ Uminus, d u := by linarith
        have hsc_rev : ∀ u v : U, Relation.ReflTransGen H.reverse.digraph.Adj u v := fun u v ↦ by
          rw [WeightedDigraph.reverse_digraph]
          exact Relation.reflTransGen_swap.mpr (hsc v u)
        have hcut_rev : IsCutExpanding H.reverse d ψ := by
          refine ⟨hcut.psi_pos, hcut.weight_nonneg, fun S hS ↦ ?_⟩
          have h1 := hcut.cut_ge S hS
          have hr1 : H.reverse.inCutSize S = H.outCutSize S := H.inCutSize_reverse S
          have hr2 : H.reverse.outCutSize S = H.inCutSize S := by
            have := H.reverse.inCutSize_reverse S
            rw [H.reverse_reverse] at this; exact this.symm
          rw [hr1, hr2, min_comm]
          exact h1
        let ℓrev : U → U → ℝ := fun u v ↦ ℓ v u
        have hdist_rev : ∀ u v : U, shortestDist H.reverse hsc_rev ℓrev u v =
            shortestDist H hsc ℓ v u := by
          intro u v
          have hrev_len : ∀ l : List U, pathLength ℓrev l.reverse = pathLength ℓ l := by
            intro l
            rw [pathLength_eq_sum]
            have harcs_rev : ∀ xs : List U,
                pathArcs xs.reverse = (pathArcs xs).reverse.map Prod.swap := by
              intro xs
              induction xs with
              | nil => rfl
              | cons a rest ih =>
                cases rest with
                | nil => rfl
                | cons b rest' =>
                  have hne : (b :: rest').reverse ≠ [] := by simp
                  have hlast : (b :: rest').reverse.getLast? = some b := by simp
                  rw [List.reverse_cons (a := a),
                    Cslib.Algorithms.Lean.MaxFlow.pathArcs_append_singleton hne hlast, ih]
                  simp [pathArcs_cons_cons]
            rw [harcs_rev, List.map_map, List.map_reverse, List.sum_reverse, pathLength_eq_sum]
            rfl
          apply le_antisymm
          · obtain ⟨p, hps, hpf, hplen⟩ := exists_shortestDist_path H hsc ℓ v u
            let q : SimplePath H.reverse.digraph :=
              { vertices := p.vertices.reverse
                nodup := List.nodup_reverse.mpr p.nodup
                nonempty := by simpa using p.nonempty
                adj := fun e he ↦ by
                  have harcs_rev : ∀ xs : List U,
                      pathArcs xs.reverse = (pathArcs xs).reverse.map Prod.swap := by
                    intro xs
                    induction xs with
                    | nil => rfl
                    | cons a rest ih =>
                      cases rest with
                      | nil => rfl
                      | cons b rest' =>
                        have hne : (b :: rest').reverse ≠ [] := by simp
                        have hlast : (b :: rest').reverse.getLast? = some b := by simp
                        rw [List.reverse_cons (a := a),
                          Cslib.Algorithms.Lean.MaxFlow.pathArcs_append_singleton hne hlast, ih]
                        simp [pathArcs_cons_cons]
                  rw [harcs_rev, List.mem_map] at he
                  obtain ⟨a, ha, rfl⟩ := he
                  have hadj := p.adj a (List.mem_reverse.mp ha)
                  simpa [WeightedDigraph.reverse_digraph] using hadj }
            have hqs : q.start = u := by
              have h1 := q.head?_eq_some_start
              have h2 : p.vertices.reverse.head? = p.vertices.getLast? := List.head?_reverse
              rw [p.getLast?_eq_some_finish, hpf] at h2
              exact Option.some.inj (h1.symm.trans h2)
            have hqf : q.finish = v := by
              have h1 := q.getLast?_eq_some_finish
              have h2 : p.vertices.reverse.getLast? = p.vertices.head? := List.getLast?_reverse
              rw [p.head?_eq_some_start, hps] at h2
              exact Option.some.inj (h1.symm.trans h2)
            have hle := shortestDist_le H.reverse hsc_rev ℓrev q
            rw [hqs, hqf, hrev_len, hplen] at hle
            exact hle
          · obtain ⟨p, hps, hpf, hplen⟩ := exists_shortestDist_path H.reverse hsc_rev ℓrev u v
            let q : SimplePath H.digraph :=
              { vertices := p.vertices.reverse
                nodup := List.nodup_reverse.mpr p.nodup
                nonempty := by simpa using p.nonempty
                adj := fun e he ↦ by
                  have harcs_rev : ∀ xs : List U,
                      pathArcs xs.reverse = (pathArcs xs).reverse.map Prod.swap := by
                    intro xs
                    induction xs with
                    | nil => rfl
                    | cons a rest ih =>
                      cases rest with
                      | nil => rfl
                      | cons b rest' =>
                        have hne : (b :: rest').reverse ≠ [] := by simp
                        have hlast : (b :: rest').reverse.getLast? = some b := by simp
                        rw [List.reverse_cons (a := a),
                          Cslib.Algorithms.Lean.MaxFlow.pathArcs_append_singleton hne hlast, ih]
                        simp [pathArcs_cons_cons]
                  rw [harcs_rev, List.mem_map] at he
                  obtain ⟨a, ha, rfl⟩ := he
                  have hadj := p.adj a (List.mem_reverse.mp ha)
                  simpa [WeightedDigraph.reverse_digraph] using hadj }
            have hqs : q.start = v := by
              have h1 := q.head?_eq_some_start
              have h2 : p.vertices.reverse.head? = p.vertices.getLast? := List.head?_reverse
              rw [p.getLast?_eq_some_finish, hpf] at h2
              exact Option.some.inj (h1.symm.trans h2)
            have hqf : q.finish = u := by
              have h1 := q.getLast?_eq_some_finish
              have h2 : p.vertices.reverse.getLast? = p.vertices.head? := List.getLast?_reverse
              rw [p.head?_eq_some_start, hps] at h2
              exact Option.some.inj (h1.symm.trans h2)
            have hle := shortestDist_le H hsc ℓ q
            have hlen_eq : pathLength ℓ q.vertices = pathLength ℓrev p.vertices := by
              have := hrev_len q.vertices
              simpa [q] using this.symm
            rw [hqs, hqf, hlen_eq, hplen] at hle
            exact hle
        have hVrev : (∑ e ∈ H.reverse.edgeFinset, (H.reverse.cap e.1 e.2 : ℝ) * ℓrev e.1 e.2) =
            V_tot := by
          refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_ ?_
          · intro e he
            simp only [WeightedDigraph.mem_edgeFinset, WeightedDigraph.reverse_digraph,
              Digraph.reverse_adj] at he ⊢
            exact he
          · intro e₁ _ e₂ _ h
            ext
            · exact congrArg Prod.snd h
            · exact congrArg Prod.fst h
          · intro e he
            refine ⟨(e.2, e.1), ?_, rfl⟩
            simp only [WeightedDigraph.mem_edgeFinset, WeightedDigraph.reverse_digraph,
              Digraph.reverse_adj] at he ⊢
            exact he
          · intro e _
            simp [WeightedDigraph.reverse_cap, ℓrev]
        have hheavy_rev : dTot / 2 ≤ ∑ u ∈ Finset.univ.filter (fun u ↦
            (∑ v ∈ Finset.univ.filter (fun v ↦ shortestDist H.reverse hsc_rev ℓrev u v ≤ r₀),
              d v) ≤ dTot / 4), d u := by
          simpa [hdist_rev, Uminus] using hminus
        have hcontra := not_heavy_small_outballs H.reverse hsc_rev hcut_rev (fun x y ↦ hℓ0 y x)
          hr₀_pos (hVrev ▸ hVpos) hd0 hheavy_rev
        rw [hVrev] at hcontra
        have hlt : 8 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) < r₀ := by
          dsimp only [r₀]
          have hpos' : 0 < Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) :=
            div_pos (mul_pos hlog_pos hVpos) (mul_pos hcut.psi_pos hd0)
          linarith [show 8 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) =
            8 * (Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot)) by ring,
            show 9 * Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot) =
            9 * (Real.log (1 + (Fintype.card U : ℝ)) * V_tot / (ψ * dTot)) by ring]
        linarith

end Papers.arxiv_2512_05300
