module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huitao Yang, "Greedy Selection under
   Independent Increments: A Toy Model Analysis", arXiv:2506.17941,
   https://arxiv.org/abs/2506.17941. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2506_17941.MeasurePreserving

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-!
# Counterexamples for Source Discrepancies

This module records machine-checked counterexamples on genuine canonical objects satisfying all
standing and local assumptions of Huitao Yang's *Greedy Selection under Independent Increments:
A Toy Model Analysis* (`arXiv:2506.17941`), documenting the four mathematical discrepancies
cataloged in `README.md#formalization-notes`.

## Main counterexamples

1. `Papers.arxiv_2506_17941.errata_temporalIndex_collision`: Section 3's Temporal Index System
   re-indexes `W_{j-1}` to `{1, ..., n_{j-1}}` while keeping rejected indices `L_{j-1}` fixed,
   producing index collisions whenever a low-ranked process is dropped at stage `1`.
2. `Papers.arxiv_2506_17941.errata_alignment_stageIndex_nonunique_and_mismatch`: Section 3's
   Definition specifies stage-`i` index matching on `(t_{i-1}, t_i]`, which
   is neither uniquely determined by the condition nor agrees with Appendix A.2's stage-`(i-1)`
   pairing (`alignMap`).
3. `Papers.arxiv_2506_17941.errata_appendix_stronger_prop_false_rejected`: Appendix A.2's
   stronger proposition (`Y_m(t_j) ≥ X_n(t_j)` for all paired indices) fails on rejected ranks
   `r ≥ s.sizes j`.
4. `Papers.arxiv_2506_17941.errata_measurable_alg_non_differentiable_ae` &
   `Papers.arxiv_2506_17941.errata_jacobian_det_neg_one`: Proposition
   `prop:measure-preservation` and Appendix A.1 claim that `ϕ` is a.e. differentiable for every
   iterative selection algorithm and has Jacobian determinant `+1`; (a) a Borel-measurable
   algorithm branching on `X_0(t_1) ∈ ℚ` produces an `alignCoordMap` that is nowhere continuous
   (hence nowhere differentiable) on a positive-Lebesgue-measure open set, and (b) on a nonempty
   open neighborhood for a deterministic algorithm, the local Fréchet derivative is a single odd
   transposition with determinant `-1`.

## Source correspondence

- Section 3, Temporal Index System: `errata_temporalIndex_collision`.
- Section 3, Alignment Map:
  `errata_alignment_stageIndex_nonunique_and_mismatch`.
- Appendix A.2, stronger proposition: `errata_appendix_stronger_prop_false_rejected`.
- Proposition `prop:measure-preservation` and Appendix A.1:
  `errata_measurable_alg_non_differentiable_ae`, `errata_jacobian_det_neg_one`.
-/

@[expose] public section

namespace Papers.arxiv_2506_17941

open MeasureTheory

/-! ### 0. Shared 3-process 2-stage schedule and helpers -/

/-- Minimal non-degenerate schedule with `N = 3, T = 2, k = 2`, times `(1, 2)`, sizes `(2, 1)`. -/
def errataSchedule : SelectionSchedule 3 2 2 where
  times := ![1, 2]
  sizes := ![2, 1]
  k_pos := by omega
  times_pos j := by fin_cases j <;> simp
  times_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  times_last := rfl
  sizes_zero_lt := by decide
  sizes_strictAnti := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  sizes_last := rfl

private lemma errataSchedule_t0 : errataSchedule.timeFin ⟨0, by decide⟩ = 1 := rfl
private lemma errataSchedule_t1 : errataSchedule.timeFin ⟨1, by decide⟩ = 2 := rfl

private lemma fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

private lemma rankOrderPerm_fin3_eq_of_strictDesc (v : Fin 3 → ℝ)
    (h01 : v 1 < v 0) (h12 : v 2 < v 1) :
    rankOrderPerm v Finset.univ = 1 := by
  set σ := rankOrderPerm v Finset.univ
  have ha01 : v (σ 1) ≤ v (σ 0) :=
    rankOrderPerm_antitone v Finset.univ (by decide) (by decide)
  have ha12 : v (σ 2) ≤ v (σ 1) :=
    rankOrderPerm_antitone v Finset.univ (by decide) (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hvals : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 := by
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
      simp_all <;> linarith
  ext r
  fin_cases r <;> simp [σ, hvals]

private lemma rankOrderPerm_oneTwo_eq (v : Fin 3 → ℝ) (h12 : v 2 < v 1) :
    rankOrderPerm v ({1, 2} : Finset (Fin 3)) = Equiv.swap 0 1 * Equiv.swap 1 2 := by
  set σ := rankOrderPerm v ({1, 2} : Finset (Fin 3))
  have hm0 : σ 0 ∈ ({1, 2} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {1, 2} 0).mpr (by decide)
  have hm1 : σ 1 ∈ ({1, 2} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {1, 2} 1).mpr (by decide)
  have hm2 : σ 2 ∉ ({1, 2} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hanti : v (σ 1) ≤ v (σ 0) :=
    rankOrderPerm_antitone v {1, 2} (by decide) (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h0_val : σ 0 = 1 := by
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all; linarith
  have h1_val : σ 1 = 2 := by
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all
  have h2_val : σ 2 = 0 := by
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  have hrhs0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 = 1 := by
    have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_left]
  have hrhs1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1 = 2 := by
    have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hrhs2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2 = 0 := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine Equiv.ext fun r ↦ ?_
  fin_cases r
  · exact h0_val.trans hrhs0.symm
  · exact h1_val.trans hrhs1.symm
  · exact h2_val.trans hrhs2.symm

private lemma rankOrderPerm_oneTwo_210 (v : Fin 3 → ℝ) (h21 : v 1 < v 2) :
    rankOrderPerm v ({1, 2} : Finset (Fin 3)) = Equiv.swap 0 2 := by
  set σ := rankOrderPerm v ({1, 2} : Finset (Fin 3))
  have hm0 : σ 0 ∈ ({1, 2} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {1, 2} 0).mpr (by decide)
  have hm1 : σ 1 ∈ ({1, 2} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {1, 2} 1).mpr (by decide)
  have hm2 : σ 2 ∉ ({1, 2} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hanti : v (σ 1) ≤ v (σ 0) :=
    rankOrderPerm_antitone v {1, 2} (by decide) (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h0_val : σ 0 = 2 := by
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all; linarith
  have h1_val : σ 1 = 1 := by
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all
  have h2_val : σ 2 = 0 := by
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  have hrhs0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hrhs1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hrhs2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  refine Equiv.ext fun r ↦ ?_
  fin_cases r
  · exact h0_val.trans hrhs0.symm
  · exact h1_val.trans hrhs1.symm
  · exact h2_val.trans hrhs2.symm

private lemma rankOrderPerm_zeroOne_012 (v : Fin 3 → ℝ) (h10 : v 1 < v 0) :
    rankOrderPerm v ({0, 1} : Finset (Fin 3)) = 1 := by
  set σ := rankOrderPerm v ({0, 1} : Finset (Fin 3))
  have hm0 : σ 0 ∈ ({0, 1} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {0, 1} 0).mpr (by decide)
  have hm1 : σ 1 ∈ ({0, 1} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {0, 1} 1).mpr (by decide)
  have hm2 : σ 2 ∉ ({0, 1} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hanti : v (σ 1) ≤ v (σ 0) :=
    rankOrderPerm_antitone v {0, 1} (by decide) (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h0_val : σ 0 = 0 := by
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all; linarith
  have h1_val : σ 1 = 1 := by
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all
  have h2_val : σ 2 = 2 := by
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  refine Equiv.ext fun r ↦ ?_
  fin_cases r <;> simp [σ, h0_val, h1_val, h2_val]

private lemma rankOrderPerm_zeroTwo_021 (v : Fin 3 → ℝ) (h20 : v 2 < v 0) :
    rankOrderPerm v ({0, 2} : Finset (Fin 3)) = Equiv.swap 1 2 := by
  set σ := rankOrderPerm v ({0, 2} : Finset (Fin 3))
  have hm0 : σ 0 ∈ ({0, 2} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {0, 2} 0).mpr (by decide)
  have hm1 : σ 1 ∈ ({0, 2} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {0, 2} 1).mpr (by decide)
  have hm2 : σ 2 ∉ ({0, 2} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hanti : v (σ 1) ≤ v (σ 0) :=
    rankOrderPerm_antitone v {0, 2} (by decide) (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h0_val : σ 0 = 0 := by
    rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
      rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all; linarith
  have h1_val : σ 1 = 2 := by
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;> simp_all
  have h2_val : σ 2 = 1 := by
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  have hrhs0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hrhs1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have hrhs2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  refine Equiv.ext fun r ↦ ?_
  fin_cases r
  · exact h0_val.trans hrhs0.symm
  · exact h1_val.trans hrhs1.symm
  · exact h2_val.trans hrhs2.symm

private lemma rankOrderPerm_singleton_one (v : Fin 3 → ℝ) :
    rankOrderPerm v ({1} : Finset (Fin 3)) = Equiv.swap 0 1 := by
  set σ := rankOrderPerm v ({1} : Finset (Fin 3))
  have hm0 : σ 0 ∈ ({1} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {1} 0).mpr (by decide)
  have hσ0 : σ 0 = 1 := Finset.mem_singleton.mp hm0
  have hm1 : σ 1 ∉ ({1} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hm2 : σ 2 ∉ ({1} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hlt12 : σ 1 < σ 2 :=
    rankOrderPerm_rejected_mono v ({1} : Finset (Fin 3)) (by decide) (by decide)
  have hσ1 : σ 1 = 0 := by
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  have hσ2 : σ 2 = 2 := by
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  have hrhs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hrhs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hrhs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  refine Equiv.ext fun r ↦ ?_
  fin_cases r
  · exact hσ0.trans hrhs0.symm
  · exact hσ1.trans hrhs1.symm
  · exact hσ2.trans hrhs2.symm

private lemma rankOrderPerm_singleton_zero (v : Fin 3 → ℝ) :
    rankOrderPerm v ({0} : Finset (Fin 3)) = 1 := by
  set σ := rankOrderPerm v ({0} : Finset (Fin 3))
  have hm0 : σ 0 ∈ ({0} : Finset (Fin 3)) :=
    (rankOrderPerm_mem_iff v {0} 0).mpr (by decide)
  have hσ0 : σ 0 = 0 := Finset.mem_singleton.mp hm0
  have hm1 : σ 1 ∉ ({0} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hm2 : σ 2 ∉ ({0} : Finset (Fin 3)) := by
    rw [rankOrderPerm_mem_iff]
    decide
  have hlt12 : σ 1 < σ 2 :=
    rankOrderPerm_rejected_mono v ({0} : Finset (Fin 3)) (by decide) (by decide)
  have hσ1 : σ 1 = 1 := by
    rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
      rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  have hσ2 : σ 2 = 2 := by
    rcases fin3_cases (σ 2) with h2 | h2 | h2 <;> simp_all
  refine Equiv.ext fun r ↦ ?_
  fin_cases r <;> simp [σ, hσ0, hσ1, hσ2]

private lemma topByValue_oneTwo_const :
    topByValue (fun _ : Fin 3 ↦ (0 : ℝ)) ({1, 2} : Finset (Fin 3)) 1 = {1} := by
  ext a
  rw [mem_topByValue_iff_card_lt]
  fin_cases a
  · simp
  · simp
  · simp

private lemma topByValue_univ_two_01 (v : Fin 3 → ℝ) (h02 : v 2 < v 0) (h12 : v 2 < v 1) :
    topByValue v Finset.univ 2 = {0, 1} := by
  have hnot2 : (2 : Fin 3) ∉ topByValue v Finset.univ 2 := by
    rw [mem_topByValue_iff_card_lt]
    rintro ⟨-, hcard⟩
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter
        fun b ↦ (v 2 < v b ∨ (v b = v 2 ∧ b ≤ 2)) ∧ b ≠ 2 := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb1
      · simp [h02]
      · rw [Finset.mem_singleton.mp hb1]
        simp [h12]
    have hle : 2 ≤ (Finset.univ.filter
        fun b ↦ (v 2 < v b ∨ (v b = v 2 ∧ b ≤ 2)) ∧ b ≠ 2).card := by
      have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      exact h2.symm.trans_le (Finset.card_le_card hsub)
    omega
  have hsub : topByValue v Finset.univ 2 ⊆ {0, 1} := by
    intro a ha
    have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := fin3_cases a
    rcases ha3 with rfl | rfl | rfl
    · simp
    · simp
    · exact False.elim (hnot2 ha)
  have hcard : (topByValue v Finset.univ 2).card = ({0, 1} : Finset (Fin 3)).card := by
    rw [topByValue_card v (by decide)]
    decide
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

private lemma topByValue_pair_one_of_gt {a b : Fin 3} (hab : a ≠ b) (v : Fin 3 → ℝ)
    (hlt : v b < v a) :
    topByValue v ({a, b} : Finset (Fin 3)) 1 = {a} := by
  have hnotb : b ∉ topByValue v ({a, b} : Finset (Fin 3)) 1 := by
    rw [mem_topByValue_iff_card_lt]
    rintro ⟨-, hcard⟩
    have ha_mem : a ∈ ({a, b} : Finset (Fin 3)).filter
        fun c ↦ (v b < v c ∨ (v c = v b ∧ c ≤ b)) ∧ c ≠ b := by
      simp [hlt, hab]
    have hle : 1 ≤ (({a, b} : Finset (Fin 3)).filter
        fun c ↦ (v b < v c ∨ (v c = v b ∧ c ≤ b)) ∧ c ≠ b).card :=
      Finset.card_pos.mpr ⟨a, ha_mem⟩
    omega
  have hsub : topByValue v ({a, b} : Finset (Fin 3)) 1 ⊆ {a} := by
    intro c hc
    have hc_ab := topByValue_subset v {a, b} 1 hc
    rcases Finset.mem_insert.mp hc_ab with rfl | hc1
    · simp
    · rw [Finset.mem_singleton.mp hc1] at hc
      exact False.elim (hnotb hc)
  have hcard : (topByValue v ({a, b} : Finset (Fin 3)) 1).card = ({a} : Finset (Fin 3)).card := by
    rw [topByValue_card v (by rw [Finset.card_pair hab]; omega), Finset.card_singleton]
  exact Finset.eq_of_subset_of_card_le hsub hcard.ge

/-- Deterministic algorithm dropping process `0` at stage `0` (retaining `{1, 2}`), and keeping
process `1` (the smaller-indexed survivor in `S` when `S = {1, 2}`) at stage `1`. -/
noncomputable def dropZeroAlg : IterativeSelectionAlg errataSchedule where
  step j S _ :=
    if j.1 = 0 then {1, 2} ∩ S
    else topByValue (fun _ ↦ 0) S (errataSchedule.sizes j)
  measurable_step j S := by
    by_cases hj : j.1 = 0 <;> simp [hj, measurable_const]
  step_subset j S _ _ := by
    by_cases hj : j.1 = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact topByValue_subset _ _ _
  step_card j S _ hS := by
    fin_cases j
    · have hcard : S.card = 3 := by
        simpa [errataSchedule, SelectionSchedule.prevSize_def] using hS
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      subst hS_univ
      have hpair : ({1, 2} : Finset (Fin 3)) ∩ Finset.univ = {1, 2} := by decide
      rw [ite_eq_left rfl, hpair]
      decide
    · have hle : errataSchedule.sizes ⟨1, by decide⟩ ≤ S.card := by
        rw [hS, SelectionSchedule.prevSize_succ _ (by decide)]
        decide
      rw [ite_eq_right (by decide)]
      exact topByValue_card _ hle

private lemma dropZeroAlg_selected_zero (x : PathSpace 3 2) :
    dropZeroAlg.selected x ⟨0, by decide⟩ = {1, 2} := by
  rw [IterativeSelectionAlg.selected_eq_step]
  change ({1, 2} : Finset (Fin 3)) ∩ Finset.univ = {1, 2}
  decide

private lemma dropZeroAlg_selected_one (x : PathSpace 3 2) :
    dropZeroAlg.selected x ⟨1, by decide⟩ = {1} := by
  rw [IterativeSelectionAlg.selected_eq_step]
  change topByValue (fun _ ↦ (0 : ℝ)) (dropZeroAlg.selected x ⟨0, by decide⟩) 1 = {1}
  rw [dropZeroAlg_selected_zero]
  exact topByValue_oneTwo_const

/-! ### 1. Section 3 Temporal Index System index collision -/

/-- Literal formalization of Section 3's Temporal Index System update rule (0-indexed):
at stage `0`, assigns ranks `(rankOrderPerm (v · t_1) univ).symm`; at stage `1`, re-indexes
`W_0 = Σ_0` to `{0, ..., n_1 - 1}` while leaving `L_0 = univ \ W_0` at their stage-`0` indices.
-/
noncomputable def literalSourceTemporalIndex {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) : Fin k → Fin N → ℕ
  | ⟨0, _⟩, n => ((rankOrderPerm (fun i ↦ x i (s.timeFin ⟨0, s.k_pos⟩)) Finset.univ).symm n).1
  | ⟨m + 1, hm⟩, n =>
    let WPrev := alg.selected x ⟨m, by omega⟩
    let jCur : Fin k := ⟨m + 1, hm⟩
    if n ∈ WPrev then
      ((rankOrderPerm (fun i ↦ x i (s.timeFin jCur)) WPrev).symm n).1
    else
      literalSourceTemporalIndex s alg x ⟨m, by omega⟩ n

/-- Concrete 3-process, 2-stage sample path with `(3, 2, 1)` at `t_1` and `(3, 4, 6)` at `t_2`. -/
def errataPath : PathSpace 3 2 :=
  prependZero (fun i t ↦
    match i, t with
    | 0, 0 => 3
    | 1, 0 => 2
    | 2, 0 => 1
    | 0, 1 => 3
    | 1, 1 => 4
    | 2, 1 => 6)

private lemma errataPath_t0 :
    (fun i : Fin 3 ↦ errataPath i (errataSchedule.timeFin ⟨0, by decide⟩)) = ![(3 : ℝ), 2, 1] := by
  ext i; fin_cases i <;> rfl

private lemma errataPath_t1 :
    (fun i : Fin 3 ↦ errataPath i (errataSchedule.timeFin ⟨1, by decide⟩)) = ![(3 : ℝ), 4, 6] := by
  ext i; fin_cases i <;> rfl

private lemma errataPath_val_01 : errataPath 0 1 = 3 := rfl
private lemma errataPath_val_11 : errataPath 1 1 = 2 := rfl
private lemma errataPath_val_21 : errataPath 2 1 = 1 := rfl
private lemma errataPath_val_02 : errataPath 0 2 = 3 := rfl
private lemma errataPath_val_12 : errataPath 1 2 = 4 := rfl
private lemma errataPath_val_22 : errataPath 2 2 = 6 := rfl

/-- Counterexample 1 (Section 3, Temporal Index System): when process `0` has rank `0` at `t_1`
yet is rejected by `dropZeroAlg` (`L_0 = {0}`, `W_0 = {1, 2}`), at stage `t_2` process `0` retains
index `0` while surviving process `2` (highest in `W_0` at `t_2`) is re-indexed to `0`. -/
theorem errata_temporalIndex_collision :
    literalSourceTemporalIndex errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ 0 =
      literalSourceTemporalIndex errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ 2 ∧
    (0 : Fin 3) ≠ 2 := by
  refine ⟨?_, by decide⟩
  have hsel0 := dropZeroAlg_selected_zero errataPath
  simp only [literalSourceTemporalIndex]
  rw [hsel0]
  have hn0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have hn2 : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  simp only [hn0, ↓reduceIte, hn2]
  have hr0 : rankOrderPerm (fun i : Fin 3 ↦ errataPath i (errataSchedule.timeFin ⟨0, by decide⟩))
      Finset.univ = 1 := by
    rw [errataPath_t0]
    exact rankOrderPerm_fin3_eq_of_strictDesc ![(3 : ℝ), 2, 1] (by norm_num) (by norm_num)
  have hr1 :
      rankOrderPerm (fun i : Fin 3 ↦ errataPath i (errataSchedule.timeFin ⟨1, by decide⟩)) {1, 2} =
        Equiv.swap 0 2 := by
    refine rankOrderPerm_oneTwo_210 _ ?_
    change errataPath 1 2 < errataPath 2 2
    rw [errataPath_val_12, errataPath_val_22]
    norm_num
  rw [hr0, hr1]
  simp [Equiv.Perm.one_def]

/-! ### 2. Section 3 Alignment Map stage-index ambiguity and mismatch -/

/-- Literal stage-`i` rank-matching predicate at `(t_0, t_1]` from Section 3:
`y m t = x m t` for `t ≤ t_1`, `y m 2 = y m 1 + (x (π m) 2 - x (π m) 1)`, and process `m` of `y`
having the same stage-`1` greedy rank as process `π m` of `x` under `alg`, i.e.,
`π (greedyPerm s y ⟨1, _⟩ r) = stagePerm s alg x ⟨1, _⟩ r` for every rank `r`. -/
def satisfiesLiteralStageOneMatching (x y : PathSpace 3 2) (π : Equiv.Perm (Fin 3)) : Prop :=
  (∀ m (t : Fin 3), t.1 ≤ 1 → y m t = x m t) ∧
  (∀ m, y m 2 = y m 1 + (x (π m) 2 - x (π m) 1)) ∧
  (∀ r, π (greedyPerm errataSchedule y ⟨1, by decide⟩ r) =
    stagePerm errataSchedule dropZeroAlg x ⟨1, by decide⟩ r)

/-- Stage-1 increment-swapped modification of `errataPath` by permutation `π`. -/
def swapPath (π : Equiv.Perm (Fin 3)) : PathSpace 3 2 :=
  fun m t ↦
    if t.1 ≤ 1 then errataPath m t
    else errataPath m 1 + (errataPath (π m) 2 - errataPath (π m) 1)

private lemma greedyPerm_swapPath_id :
    greedyPerm errataSchedule (swapPath 1) ⟨1, by decide⟩ = Equiv.swap 0 1 := by
  have hsel0 : (greedyAlg errataSchedule).selected (swapPath 1) ⟨0, by decide⟩ = {0, 1} := by
    rw [greedyAlg_selected_zero]
    refine topByValue_univ_two_01 _ ?_ ?_
    · change swapPath 1 2 1 < swapPath 1 0 1
      simp only [swapPath, show (1 : Fin 3).1 ≤ 1 from le_rfl, ↓reduceIte]
      rw [errataPath_val_21, errataPath_val_01]
      norm_num
    · change swapPath 1 2 1 < swapPath 1 1 1
      simp only [swapPath, show (1 : Fin 3).1 ≤ 1 from le_rfl, ↓reduceIte]
      rw [errataPath_val_21, errataPath_val_11]
      norm_num
  have hsel1 : (greedyAlg errataSchedule).selected (swapPath 1) ⟨1, by decide⟩ = {1} := by
    rw [greedyAlg_selected_succ, hsel0]
    change topByValue (fun i ↦ swapPath 1 i (errataSchedule.timeFin ⟨1, by decide⟩))
      ({0, 1} : Finset (Fin 3)) 1 = {1}
    rw [Finset.pair_comm]
    refine topByValue_pair_one_of_gt (by decide : (1 : Fin 3) ≠ 0) _ ?_
    change swapPath 1 0 2 < swapPath 1 1 2
    simp only [swapPath, show ¬ (2 : Fin 3).1 ≤ 1 from by decide, ↓reduceIte,
      Equiv.Perm.one_apply]
    rw [errataPath_val_01, errataPath_val_02, errataPath_val_11, errataPath_val_12]
    norm_num
  rw [greedyPerm_def, stagePerm_def, hsel1]
  exact rankOrderPerm_singleton_one _

private lemma greedyPerm_swapPath_01 :
    greedyPerm errataSchedule (swapPath (Equiv.swap 0 1)) ⟨1, by decide⟩ = 1 := by
  have hsel0 : (greedyAlg errataSchedule).selected (swapPath (Equiv.swap 0 1)) ⟨0, by decide⟩ =
      {0, 1} := by
    rw [greedyAlg_selected_zero]
    refine topByValue_univ_two_01 _ ?_ ?_
    · change swapPath (Equiv.swap 0 1) 2 1 < swapPath (Equiv.swap 0 1) 0 1
      simp only [swapPath, show (1 : Fin 3).1 ≤ 1 from le_rfl, ↓reduceIte]
      rw [errataPath_val_21, errataPath_val_01]
      norm_num
    · change swapPath (Equiv.swap 0 1) 2 1 < swapPath (Equiv.swap 0 1) 1 1
      simp only [swapPath, show (1 : Fin 3).1 ≤ 1 from le_rfl, ↓reduceIte]
      rw [errataPath_val_21, errataPath_val_11]
      norm_num
  have hsel1 : (greedyAlg errataSchedule).selected (swapPath (Equiv.swap 0 1)) ⟨1, by decide⟩ =
      {0} := by
    rw [greedyAlg_selected_succ, hsel0]
    refine topByValue_pair_one_of_gt (by decide : (0 : Fin 3) ≠ 1) _ ?_
    change swapPath (Equiv.swap 0 1) 1 2 < swapPath (Equiv.swap 0 1) 0 2
    simp only [swapPath, show ¬ (2 : Fin 3).1 ≤ 1 from by decide, ↓reduceIte,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [errataPath_val_11, errataPath_val_02, errataPath_val_01, errataPath_val_12]
    norm_num
  rw [greedyPerm_def, stagePerm_def, hsel1]
  exact rankOrderPerm_singleton_zero _

private lemma errataPath_greedy_stage0_01 :
    let y := alignMap errataSchedule dropZeroAlg errataPath
    (greedyAlg errataSchedule).selected y ⟨0, by decide⟩ = {0, 1} ∧
      greedyPerm errataSchedule y ⟨0, by decide⟩ = 1 := by
  let y := alignMap errataSchedule dropZeroAlg errataPath
  have hy_le1 : ∀ i (t : Fin 3), t.1 ≤ 1 → y i t = errataPath i t := fun i t ht ↦
    alignMap_eq_of_le_first errataSchedule dropZeroAlg errataPath i ht
  have hsel_y0 : (greedyAlg errataSchedule).selected y ⟨0, by decide⟩ = {0, 1} := by
    rw [greedyAlg_selected_zero]
    refine topByValue_univ_two_01 _ ?_ ?_
    · change y 2 1 < y 0 1
      rw [hy_le1 2 1 (by decide), hy_le1 0 1 (by decide), errataPath_val_21, errataPath_val_01]
      norm_num
    · change y 2 1 < y 1 1
      rw [hy_le1 2 1 (by decide), hy_le1 1 1 (by decide), errataPath_val_21, errataPath_val_11]
      norm_num
  have hstage0_y : greedyPerm errataSchedule y ⟨0, by decide⟩ = 1 := by
    rw [greedyPerm_def, stagePerm_def, hsel_y0]
    refine rankOrderPerm_zeroOne_012 _ ?_
    change y 1 1 < y 0 1
    rw [hy_le1 1 1 (by decide), hy_le1 0 1 (by decide), errataPath_val_11, errataPath_val_01]
    norm_num
  exact ⟨hsel_y0, hstage0_y⟩

private lemma errataPath_alignMap_stage0 :
    stagePerm errataSchedule dropZeroAlg errataPath ⟨0, by decide⟩ =
        Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      greedyPerm errataSchedule (alignMap errataSchedule dropZeroAlg errataPath) ⟨0, by decide⟩ =
        1 := by
  have hstage0_x : stagePerm errataSchedule dropZeroAlg errataPath ⟨0, by decide⟩ =
      Equiv.swap 0 1 * Equiv.swap 1 2 := by
    rw [stagePerm_def, dropZeroAlg_selected_zero]
    refine rankOrderPerm_oneTwo_eq _ ?_
    change errataPath 2 1 < errataPath 1 1
    rw [errataPath_val_21, errataPath_val_11]
    norm_num
  exact ⟨hstage0_x, errataPath_greedy_stage0_01.2⟩

private lemma errataPath_alignMap_vals :
    let y := alignMap errataSchedule dropZeroAlg errataPath
    y 0 1 = 3 ∧ y 1 1 = 2 ∧ y 2 1 = 1 ∧ y 0 2 = 5 ∧ y 1 2 = 7 ∧ y 2 2 = 1 := by
  let y := alignMap errataSchedule dropZeroAlg errataPath
  have hy_le1 : ∀ i (t : Fin 3), t.1 ≤ 1 → y i t = errataPath i t := fun i t ht ↦
    alignMap_eq_of_le_first errataSchedule dropZeroAlg errataPath i ht
  obtain ⟨hstage0_x, hstage0_y⟩ := errataPath_alignMap_stage0
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hy_inc : ∀ m : Fin 3,
      y m 2 - y m 1 = errataPath (σ m) 2 - errataPath (σ m) 1 := by
    intro m
    have hdiff := alignMap_increment_eq errataSchedule dropZeroAlg errataPath (r := 0) (by decide) m
      (t := 2) (by simp [errataSchedule]) (by simp [errataSchedule])
    change y m 2 - y m 1 =
      errataPath (stagePerm errataSchedule dropZeroAlg errataPath ⟨0, by decide⟩
          ((greedyPerm errataSchedule y ⟨0, by decide⟩)⁻¹ m)) 2 -
        errataPath (stagePerm errataSchedule dropZeroAlg errataPath ⟨0, by decide⟩
            ((greedyPerm errataSchedule y ⟨0, by decide⟩)⁻¹ m))
          (errataSchedule.timeFin ⟨0, by decide⟩) at hdiff
    rw [hstage0_y, inv_one, hstage0_x, Equiv.Perm.one_apply, errataSchedule_t0] at hdiff
    exact hdiff
  have hy0_1 : y 0 1 = 3 := by rw [hy_le1 0 1 (by decide)]; rfl
  have hy1_1 : y 1 1 = 2 := by rw [hy_le1 1 1 (by decide)]; rfl
  have hy2_1 : y 2 1 = 1 := by rw [hy_le1 2 1 (by decide)]; rfl
  have hy0_2 : y 0 2 = 5 := by
    have h1 := hy_inc 0
    have hperm : σ 0 = 1 := by simp only [σ, Equiv.Perm.mul_apply]; decide
    rw [hperm, hy0_1, errataPath_val_12, errataPath_val_11] at h1
    linarith
  have hy1_2 : y 1 2 = 7 := by
    have h1 := hy_inc 1
    have hperm : σ 1 = 2 := by simp only [σ, Equiv.Perm.mul_apply]; decide
    rw [hperm, hy1_1, errataPath_val_22, errataPath_val_21] at h1
    linarith
  have hy2_2 : y 2 2 = 1 := by
    have h1 := hy_inc 2
    have hperm : σ 2 = 0 := by simp only [σ, Equiv.Perm.mul_apply]; decide
    rw [hperm, hy2_1, errataPath_val_02, errataPath_val_01] at h1
    linarith
  exact ⟨hy0_1, hy1_1, hy2_1, hy0_2, hy1_2, hy2_2⟩

/-- Counterexample 2 (Section 3, Alignment Map): on `errataPath` under `dropZeroAlg`, the literal
stage-`2` endpoint matching condition is satisfied by two distinct permutations `π₁ = 1` and
`π₂ = Equiv.swap 0 1` on `(t_1, t_2]`, and the predictable stagewise path `alignMap` (which uses
stage-`1` pairing) fails the literal stage-`2` endpoint condition for every permutation `π`. -/
theorem errata_alignment_stageIndex_nonunique_and_mismatch :
    ∃ π₁ π₂ : Equiv.Perm (Fin 3), π₁ ≠ π₂ ∧
      satisfiesLiteralStageOneMatching errataPath (swapPath π₁) π₁ ∧
      satisfiesLiteralStageOneMatching errataPath (swapPath π₂) π₂ ∧
      (∀ π : Equiv.Perm (Fin 3),
        (∀ r, π (greedyPerm errataSchedule (alignMap errataSchedule dropZeroAlg errataPath)
            ⟨1, by decide⟩ r) =
          stagePerm errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ r) →
        ∃ m : Fin 3,
          alignMap errataSchedule dropZeroAlg errataPath m 2 -
              alignMap errataSchedule dropZeroAlg errataPath m 1 ≠
            errataPath (π m) 2 - errataPath (π m) 1) := by
  let π₁ : Equiv.Perm (Fin 3) := 1
  let π₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hne : π₁ ≠ π₂ := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    simp [π₁, π₂] at h0
  have hsel_x1 : dropZeroAlg.selected errataPath ⟨1, by decide⟩ = {1} :=
    dropZeroAlg_selected_one errataPath
  have hstage1_x :
      stagePerm errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ = Equiv.swap 0 1 := by
    rw [stagePerm_def, hsel_x1]
    exact rankOrderPerm_singleton_one _
  have hsat1 : satisfiesLiteralStageOneMatching errataPath (swapPath π₁) π₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro m t ht
      simp [swapPath, ht]
    · intro m
      simp [swapPath]
    · intro r
      rw [greedyPerm_swapPath_id, hstage1_x]
      simp [π₁]
  have hsat2 : satisfiesLiteralStageOneMatching errataPath (swapPath π₂) π₂ := by
    refine ⟨?_, ?_, ?_⟩
    · intro m t ht
      simp [swapPath, ht]
    · intro m
      simp [swapPath]
    · intro r
      rw [greedyPerm_swapPath_01, hstage1_x]
      simp [π₂]
  refine ⟨π₁, π₂, hne, hsat1, hsat2, ?_⟩
  let y := alignMap errataSchedule dropZeroAlg errataPath
  have hsel_y0 : (greedyAlg errataSchedule).selected y ⟨0, by decide⟩ = {0, 1} :=
    errataPath_greedy_stage0_01.1
  obtain ⟨hy0_1, hy1_1, _, hy0_2, hy1_2, _⟩ := errataPath_alignMap_vals
  have hsel_y1 : (greedyAlg errataSchedule).selected y ⟨1, by decide⟩ = {1} := by
    rw [greedyAlg_selected_succ, hsel_y0]
    change topByValue (fun i ↦ y i (errataSchedule.timeFin ⟨1, by decide⟩))
      ({0, 1} : Finset (Fin 3)) 1 = {1}
    rw [Finset.pair_comm]
    refine topByValue_pair_one_of_gt (by decide : (1 : Fin 3) ≠ 0) _ ?_
    change y 0 2 < y 1 2
    linarith
  have hstage1_y : greedyPerm errataSchedule y ⟨1, by decide⟩ = Equiv.swap 0 1 := by
    rw [greedyPerm_def, stagePerm_def, hsel_y1]
    exact rankOrderPerm_singleton_one _
  intro π hmatch
  have h1_eq : π (greedyPerm errataSchedule y ⟨1, by decide⟩ 1) =
      stagePerm errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ 1 := hmatch 1
  rw [hstage1_y, hstage1_x, Equiv.swap_apply_right] at h1_eq
  refine ⟨0, ?_⟩
  change y 0 2 - y 0 1 ≠ errataPath (π 0) 2 - errataPath (π 0) 1
  dsimp only [y] at hy0_1 hy0_2 ⊢
  rw [h1_eq, hy0_2, hy0_1, errataPath_val_02, errataPath_val_01]
  norm_num

/-! ### 3. Appendix A.2 stronger proposition fails on rejected ranks -/

/-- Counterexample 3 (Appendix A.2): the stronger claim `Y_m(t_j) ≥ X_n(t_j)` for all paired
indices fails at rejected ranks `r ≥ s.sizes j`: on `errataPath` under `dropZeroAlg` at stage
`j = 1`, rejected rank `r = 2` pairs `y 2 2 = 1` with `errataPath 2 2 = 6`. -/
theorem errata_appendix_stronger_prop_false_rejected :
    let j : Fin 2 := ⟨1, by decide⟩
    let r : Fin 3 := ⟨2, by decide⟩
    let y := alignMap errataSchedule dropZeroAlg errataPath
    errataSchedule.sizes j ≤ r.1 ∧
      y (greedyPerm errataSchedule y j r) (errataSchedule.timeFin j) <
        errataPath (stagePerm errataSchedule dropZeroAlg errataPath j r)
          (errataSchedule.timeFin j) := by
  dsimp only
  refine ⟨by decide, ?_⟩
  let y := alignMap errataSchedule dropZeroAlg errataPath
  have hsel_y0 : (greedyAlg errataSchedule).selected y ⟨0, by decide⟩ = {0, 1} :=
    errataPath_greedy_stage0_01.1
  obtain ⟨_, _, _, hy0_2, hy1_2, hy2_2⟩ := errataPath_alignMap_vals
  have hsel_y1 : (greedyAlg errataSchedule).selected y ⟨1, by decide⟩ = {1} := by
    rw [greedyAlg_selected_succ, hsel_y0]
    change topByValue (fun i ↦ y i (errataSchedule.timeFin ⟨1, by decide⟩))
      ({0, 1} : Finset (Fin 3)) 1 = {1}
    rw [Finset.pair_comm]
    refine topByValue_pair_one_of_gt (by decide : (1 : Fin 3) ≠ 0) _ ?_
    change y 0 2 < y 1 2
    linarith
  have hstage1_y : greedyPerm errataSchedule y ⟨1, by decide⟩ = Equiv.swap 0 1 := by
    rw [greedyPerm_def, stagePerm_def, hsel_y1]
    exact rankOrderPerm_singleton_one _
  have hstage1_x :
      stagePerm errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ = Equiv.swap 0 1 := by
    rw [stagePerm_def, dropZeroAlg_selected_one]
    exact rankOrderPerm_singleton_one _
  change y (greedyPerm errataSchedule y ⟨1, by decide⟩ 2) 2 <
    errataPath (stagePerm errataSchedule dropZeroAlg errataPath ⟨1, by decide⟩ 2) 2
  rw [hstage1_y, hstage1_x]
  have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  dsimp only [y] at hy2_2 ⊢
  rw [hsw2, hy2_2, errataPath_val_22]
  norm_num

/-! ### 4a. Non-a.e.-differentiability of `alignCoordMap` for general measurable algorithms -/

/-- Borel-measurable iterative selection algorithm branching at stage `0` on `X_0(1) ∈ ℚ`:
retains `{1, 2}` when `X_0(1) ∈ ℚ` and `{0, 2}` when `X_0(1) ∉ ℚ`. -/
noncomputable def ratBranchAlg : IterativeSelectionAlg errataSchedule where
  step j S h :=
    if j.1 = 0 then
      let _ : DecidablePred (fun r : ℝ ↦ r ∈ Set.range ((↑) : ℚ → ℝ)) := Classical.decPred _
      if h 0 1 ∈ Set.range ((↑) : ℚ → ℝ) then ({1, 2} ∩ S) else ({0, 2} ∩ S)
    else topByValue (fun _ ↦ 0) S (errataSchedule.sizes j)
  measurable_step j S := by
    classical
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      have hset : MeasurableSet
          {h : PathSpace 3 2 | h 0 1 ∈ Set.range ((↑) : ℚ → ℝ)} := by
        have hpre : {h : PathSpace 3 2 | h 0 1 ∈ Set.range ((↑) : ℚ → ℝ)} =
            (fun h : PathSpace 3 2 ↦ h 0 1) ⁻¹' Set.range ((↑) : ℚ → ℝ) := rfl
        rw [hpre]
        exact (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.preimage
          ((measurable_pi_apply 1).comp (measurable_pi_apply 0))
      have heq : (fun h : PathSpace 3 2 ↦
          let _ : DecidablePred (fun r : ℝ ↦ r ∈ Set.range ((↑) : ℚ → ℝ)) := Classical.decPred _
          if h 0 1 ∈ Set.range ((↑) : ℚ → ℝ) then ({1, 2} ∩ S) else ({0, 2} ∩ S)) =
          fun h ↦ if h 0 1 ∈ Set.range ((↑) : ℚ → ℝ) then ({1, 2} ∩ S) else ({0, 2} ∩ S) := rfl
      rw [heq]
      exact Measurable.ite hset measurable_const measurable_const
    · simp [hj, measurable_const]
  step_subset j S _ _ := by
    classical
    by_cases hj : j.1 = 0
    · simp only [hj, ↓reduceIte]
      split_ifs <;> simp
    · simp only [hj, ↓reduceIte]
      exact topByValue_subset _ _ _
  step_card j S _ hS := by
    classical
    fin_cases j
    · have hcard : S.card = 3 := by
        simpa [errataSchedule, SelectionSchedule.prevSize_def] using hS
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      subst hS_univ
      simp only [↓reduceIte]
      split_ifs <;> decide
    · have hle : errataSchedule.sizes ⟨1, by decide⟩ ≤ S.card := by
        rw [hS, SelectionSchedule.prevSize_succ _ (by decide)]
        decide
      rw [ite_eq_right (by decide)]
      exact topByValue_card _ hle

private lemma ratBranchAlg_alignCoord_eval {z : CoordPathSpace 3 2}
    (hz21 : z 2 0 < z 1 0) (hz10 : z 1 0 < z 0 0) :
    (z 0 0 ∈ Set.range ((↑) : ℚ → ℝ) →
        alignCoordMap errataSchedule ratBranchAlg z 2 1 = z 2 0 + (z 0 1 - z 0 0)) ∧
      (z 0 0 ∉ Set.range ((↑) : ℚ → ℝ) →
        alignCoordMap errataSchedule ratBranchAlg z 2 1 = z 2 0 + (z 1 1 - z 1 0)) := by
  let x := prependZero z
  let y := alignMap errataSchedule ratBranchAlg x
  have hy_le1 : ∀ i (t : Fin 3), t.1 ≤ 1 → y i t = x i t := fun i t ht ↦
    alignMap_eq_of_le_first errataSchedule ratBranchAlg x i ht
  have hsel_y0 : (greedyAlg errataSchedule).selected y ⟨0, by decide⟩ = {0, 1} := by
    rw [greedyAlg_selected_zero]
    refine topByValue_univ_two_01 _ ?_ ?_
    · rw [errataSchedule_t0, hy_le1 _ 1 (by decide), hy_le1 _ 1 (by decide)]
      exact hz21.trans hz10
    · rw [errataSchedule_t0, hy_le1 _ 1 (by decide), hy_le1 _ 1 (by decide)]
      exact hz21
  have hstage0_y : greedyPerm errataSchedule y ⟨0, by decide⟩ = 1 := by
    rw [greedyPerm_def, stagePerm_def, hsel_y0]
    refine rankOrderPerm_zeroOne_012 _ ?_
    rw [errataSchedule_t0, hy_le1 0 1 (by decide), hy_le1 1 1 (by decide)]
    exact hz10
  have hy2_eq : y 2 2 = z 2 0 + (z (stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ 2) 1 -
      z (stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ 2) 0) := by
    have hdiff := alignMap_increment_eq errataSchedule ratBranchAlg x (r := 0) (by decide) 2
      (t := 2) (by simp [errataSchedule]) (by simp [errataSchedule])
    change y 2 2 - y 2 1 = _ at hdiff
    rw [hstage0_y, inv_one] at hdiff
    have h1 : y 2 1 = z 2 0 := hy_le1 2 1 (by decide)
    simp only [Equiv.Perm.one_apply] at hdiff
    change y 2 2 - y 2 1 = z (stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ 2) 1 -
      z (stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ 2) 0 at hdiff
    linarith [hdiff, h1]
  have hhist : ratBranchAlg.history x ⟨0, by decide⟩ 0 1 = z 0 0 := by
    change updateHistory errataSchedule ⟨0, by decide⟩ Finset.univ (initHistory x) x 0 1 = z 0 0
    rw [updateHistory_apply, ite_eq_left]
    · rfl
    · refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [SelectionSchedule.prevTime_zero]; exact Nat.zero_lt_one
      · change 1 ≤ errataSchedule.times 0; decide
  constructor
  · intro hrat
    have hsel_x0 : ratBranchAlg.selected x ⟨0, by decide⟩ = {1, 2} := by
      rw [IterativeSelectionAlg.selected_eq_step]
      change (let _ : DecidablePred (fun r : ℝ ↦ r ∈ Set.range ((↑) : ℚ → ℝ)) :=
          Classical.decPred _;
        if ratBranchAlg.history x ⟨0, by decide⟩ 0 1 ∈ Set.range ((↑) : ℚ → ℝ) then
          {1, 2} ∩ Finset.univ else {0, 2} ∩ Finset.univ) = {1, 2}
      rw [hhist, ite_eq_left hrat]
      decide
    have hstage0_x : stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ =
        Equiv.swap 0 1 * Equiv.swap 1 2 := by
      rw [stagePerm_def, hsel_x0]
      exact rankOrderPerm_oneTwo_eq _ (by rw [errataSchedule_t0]; exact hz21)
    have hst2 : stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ 2 = 0 := by
      rw [hstage0_x, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    change y 2 2 = z 2 0 + (z 0 1 - z 0 0)
    rw [hy2_eq, hst2]
  · intro hirr
    have hsel_x0 : ratBranchAlg.selected x ⟨0, by decide⟩ = {0, 2} := by
      rw [IterativeSelectionAlg.selected_eq_step]
      change (let _ : DecidablePred (fun r : ℝ ↦ r ∈ Set.range ((↑) : ℚ → ℝ)) :=
          Classical.decPred _;
        if ratBranchAlg.history x ⟨0, by decide⟩ 0 1 ∈ Set.range ((↑) : ℚ → ℝ) then
          {1, 2} ∩ Finset.univ else {0, 2} ∩ Finset.univ) = {0, 2}
      rw [hhist, ite_eq_right hirr]
      decide
    have hstage0_x : stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ = Equiv.swap 1 2 := by
      rw [stagePerm_def, hsel_x0]
      exact rankOrderPerm_zeroTwo_021 _ (by rw [errataSchedule_t0]; exact hz21.trans hz10)
    have hst2 : stagePerm errataSchedule ratBranchAlg x ⟨0, by decide⟩ 2 = 1 := by
      rw [hstage0_x]
      exact Equiv.swap_apply_right (1 : Fin 3) 2
    change y 2 2 = z 2 0 + (z 1 1 - z 1 0)
    rw [hy2_eq, hst2]

/-- Counterexample 4a (Proposition `prop:measure-preservation`): `ratBranchAlg` is a legitimate
Borel-measurable iterative selection algorithm, yet on the positive-Lebesgue-measure open set
`U = {z : CoordPathSpace 3 2 | z 2 0 < z 1 0 ∧ z 1 0 < z 0 0 ∧ z 0 1 - z 0 0 ≠ z 1 1 - z 1 0}`,
`alignCoordMap errataSchedule ratBranchAlg` is discontinuous, hence nowhere differentiable. -/
theorem errata_measurable_alg_non_differentiable_ae :
    let D : Set (CoordPathSpace 3 2) :=
      {z | ¬ DifferentiableAt ℝ (alignCoordMap errataSchedule ratBranchAlg) z}
    volume D ≠ 0 := by
  dsimp only
  let U : Set (CoordPathSpace 3 2) :=
    {z | z 2 0 < z 1 0 ∧ z 1 0 < z 0 0 ∧ z 0 1 - z 0 0 ≠ z 1 1 - z 1 0}
  have hU_open : IsOpen U := by
    have hf0 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 0 0) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 3))
    have hf1 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 1 0) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 3))
    have hf2 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 2 0) :=
      (continuous_apply (0 : Fin 2)).comp (continuous_apply (2 : Fin 3))
    have hg0 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 0 1 - z 0 0) :=
      Continuous.sub ((continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 3))) hf0
    have hg1 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 1 1 - z 1 0) :=
      Continuous.sub ((continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 3))) hf1
    exact (isOpen_lt hf2 hf1).inter ((isOpen_lt hf1 hf0).inter (isOpen_ne_fun hg0 hg1))
  let z₀ : CoordPathSpace 3 2 := fun i t ↦
    match i, t with
    | 0, 0 => 3
    | 1, 0 => 2
    | 2, 0 => 1
    | 0, 1 => 6
    | 1, 1 => 2
    | 2, 1 => 5
  have hz₀_mem : z₀ ∈ U := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [z₀]
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨z₀, hz₀_mem⟩
  have hsub : U ⊆ {z : CoordPathSpace 3 2 |
      ¬ DifferentiableAt ℝ (alignCoordMap errataSchedule ratBranchAlg) z} := by
    intro z hz hdiff
    have hcont : ContinuousAt (fun w ↦ alignCoordMap errataSchedule ratBranchAlg w 2 1) z :=
      ((continuousAt_pi.mp ((continuousAt_pi.mp hdiff.continuousAt) 2)) 1)
    obtain ⟨hz21, hz10, hinc_ne⟩ := hz
    set δ : ℝ := |((z 0 1 - z 0 0) - (z 1 1 - z 1 0))| / 4
    have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hinc_ne)) (by norm_num)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨ε, hε, hball⟩ := hcont δ hδ
    set η : ℝ := min ε (min (z 0 0 - z 1 0) (|((z 0 1 - z 0 0) - (z 1 1 - z 1 0))| / 4))
    have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hz10) hδ)
    have hrat_mem : ∃ q : ℚ, (q : ℝ) ∈ Metric.ball (z 0 0) η := by
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt (z 0 0) hη
      exact ⟨q, by simpa [Metric.mem_ball, dist_comm] using hq⟩
    have hirr_mem : ∃ r : ℝ, Irrational r ∧ r ∈ Metric.ball (z 0 0) η := by
      obtain ⟨r, hr, hdist⟩ := dense_irrational.exists_dist_lt (z 0 0) hη
      exact ⟨r, hr, by simpa [Metric.mem_ball, dist_comm] using hdist⟩
    obtain ⟨q, hq_ball⟩ := hrat_mem
    obtain ⟨r, hr_irr, hr_ball⟩ := hirr_mem
    let wQ : CoordPathSpace 3 2 := fun i t ↦ if i = 0 ∧ t = 0 then (q : ℝ) else z i t
    let wI : CoordPathSpace 3 2 := fun i t ↦ if i = 0 ∧ t = 0 then r else z i t
    have hwQ_dist : dist wQ z < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      rw [dist_pi_lt_iff hε]
      intro t
      by_cases hit : i = 0 ∧ t = 0
      · rcases hit with ⟨rfl, rfl⟩
        simpa [wQ, dist_comm] using lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_left _ _)
      · simp [wQ, hit, hε]
    have hwI_dist : dist wI z < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      rw [dist_pi_lt_iff hε]
      intro t
      by_cases hit : i = 0 ∧ t = 0
      · rcases hit with ⟨rfl, rfl⟩
        simpa [wI, dist_comm] using lt_of_lt_of_le (Metric.mem_ball.mp hr_ball) (min_le_left _ _)
      · simp [wI, hit, hε]
    have hq_sub : |((q : ℝ) - z 0 0)| < η := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp hq_ball
    have hr_sub : |r - z 0 0| < η := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp hr_ball
    have hwQ_10 : wQ 1 0 < wQ 0 0 := by
      have h1 : |((q : ℝ) - z 0 0)| < z 0 0 - z 1 0 :=
        lt_of_lt_of_le hq_sub ((min_le_right _ _).trans (min_le_left _ _))
      have hq0 : wQ 0 0 = (q : ℝ) := rfl
      have hq1 : wQ 1 0 = z 1 0 := rfl
      rw [hq0, hq1]
      linarith [(abs_lt.mp h1).1]
    have hwI_10 : wI 1 0 < wI 0 0 := by
      have h1 : |r - z 0 0| < z 0 0 - z 1 0 :=
        lt_of_lt_of_le hr_sub ((min_le_right _ _).trans (min_le_left _ _))
      have hr0 : wI 0 0 = r := rfl
      have hr1 : wI 1 0 = z 1 0 := rfl
      rw [hr0, hr1]
      linarith [(abs_lt.mp h1).1]
    have hwQ_eval : alignCoordMap errataSchedule ratBranchAlg wQ 2 1 = z 2 0 + (z 0 1 - q) := by
      have h := (ratBranchAlg_alignCoord_eval (z := wQ) (by simpa [wQ] using hz21) hwQ_10).1
        (by simp [wQ])
      simpa [wQ] using h
    have hwI_eval : alignCoordMap errataSchedule ratBranchAlg wI 2 1 =
        z 2 0 + (z 1 1 - z 1 0) := by
      have h := (ratBranchAlg_alignCoord_eval (z := wI) (by simpa [wI] using hz21) hwI_10).2
        (by
          intro ⟨q', hq'⟩
          exact absurd hq'.symm (hr_irr.ne_rat q'))
      simpa [wI] using h
    have hball_Q : dist (alignCoordMap errataSchedule ratBranchAlg wQ 2 1)
        (alignCoordMap errataSchedule ratBranchAlg z 2 1) < δ := hball hwQ_dist
    have hball_I : dist (alignCoordMap errataSchedule ratBranchAlg wI 2 1)
        (alignCoordMap errataSchedule ratBranchAlg z 2 1) < δ := hball hwI_dist
    have htri : dist (alignCoordMap errataSchedule ratBranchAlg wQ 2 1)
        (alignCoordMap errataSchedule ratBranchAlg wI 2 1) < 2 * δ := by
      linarith [dist_triangle_right
        (alignCoordMap errataSchedule ratBranchAlg wQ 2 1)
        (alignCoordMap errataSchedule ratBranchAlg wI 2 1)
        (alignCoordMap errataSchedule ratBranchAlg z 2 1)]
    rw [hwQ_eval, hwI_eval, Real.dist_eq] at htri
    have hq_bound : |((q : ℝ) - z 0 0)| < δ :=
      lt_of_lt_of_le hq_sub ((min_le_right _ _).trans (min_le_right _ _))
    have hmain : |((z 0 1 - z 0 0) - (z 1 1 - z 1 0))| ≤
        |((z 2 0 + (z 0 1 - (q : ℝ))) - (z 2 0 + (z 1 1 - z 1 0)))| + |((q : ℝ) - z 0 0)| := by
      have hid : (z 0 1 - z 0 0) - (z 1 1 - z 1 0) =
          ((z 2 0 + (z 0 1 - (q : ℝ))) - (z 2 0 + (z 1 1 - z 1 0))) + ((q : ℝ) - z 0 0) := by
        ring
      calc |((z 0 1 - z 0 0) - (z 1 1 - z 1 0))|
          = |((z 2 0 + (z 0 1 - (q : ℝ))) - (z 2 0 + (z 1 1 - z 1 0))) +
              ((q : ℝ) - z 0 0)| := by rw [hid]
        _ ≤ |((z 2 0 + (z 0 1 - (q : ℝ))) - (z 2 0 + (z 1 1 - z 1 0)))| +
              |((q : ℝ) - z 0 0)| := abs_add_le _ _
    have h4 : 4 * δ = |((z 0 1 - z 0 0) - (z 1 1 - z 1 0))| := by
      dsimp [δ]; ring
    linarith
  intro hzero
  have hle : volume U ≤ 0 := by
    calc volume U ≤ volume {z : CoordPathSpace 3 2 |
          ¬ DifferentiableAt ℝ (alignCoordMap errataSchedule ratBranchAlg) z} := measure_mono hsub
      _ = 0 := hzero
  exact hU_pos.ne' (le_antisymm hle bot_le)

/-! ### 4b. Signed Jacobian determinant can be `-1` (so `|det| = 1`, not `det = 1`) -/

/-- Deterministic algorithm retaining `{0, 2}` at stage `0` and `{0}` at stage `1`, inducing a
single odd transposition `Equiv.swap 1 2` on slice `t = 1` when `z 0 0 > z 1 0 > z 2 0`. -/
noncomputable def oddSwapAlg : IterativeSelectionAlg errataSchedule where
  step j S _ :=
    if j.1 = 0 then {0, 2} ∩ S
    else topByValue (fun _ ↦ 0) S (errataSchedule.sizes j)
  measurable_step j S := by
    by_cases hj : j.1 = 0 <;> simp [hj, measurable_const]
  step_subset j S _ _ := by
    by_cases hj : j.1 = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact topByValue_subset _ _ _
  step_card j S _ hS := by
    fin_cases j
    · have hcard : S.card = 3 := by
        simpa [errataSchedule, SelectionSchedule.prevSize_def] using hS
      have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
      subst hS_univ
      have hpair : ({0, 2} : Finset (Fin 3)) ∩ Finset.univ = {0, 2} := by decide
      rw [ite_eq_left rfl, hpair]
      decide
    · have hle : errataSchedule.sizes ⟨1, by decide⟩ ≤ S.card := by
        rw [hS, SelectionSchedule.prevSize_succ _ (by decide)]
        decide
      rw [ite_eq_right (by decide)]
      exact topByValue_card _ hle

private lemma oddSwapAlg_selected_zero (x : PathSpace 3 2) :
    oddSwapAlg.selected x ⟨0, by decide⟩ = {0, 2} := by
  rw [IterativeSelectionAlg.selected_eq_step]
  change ({0, 2} : Finset (Fin 3)) ∩ Finset.univ = {0, 2}
  decide

/-- Counterexample 4b (Proposition `prop:measure-preservation` and Appendix A.1): on the open
neighborhood `{z : CoordPathSpace 3 2 | z 2 0 < z 1 0 ∧ z 1 0 < z 0 0}` of `z₁`, under
`oddSwapAlg` the alignment map `alignCoordMap` is locally equal to a linear operator permuting
increments at slice `t = 1` by the single transposition `Equiv.swap 1 2`, so its Fréchet
derivative has determinant `-1` (rather than `+1`). -/
theorem errata_jacobian_det_neg_one :
    ∃ (alg : IterativeSelectionAlg errataSchedule)
      (z₁ : CoordPathSpace 3 2) (L : CoordPathSpace 3 2 →L[ℝ] CoordPathSpace 3 2),
      HasFDerivAt (alignCoordMap errataSchedule alg) L z₁ ∧
        LinearMap.det (L : CoordPathSpace 3 2 →ₗ[ℝ] CoordPathSpace 3 2) = -1 := by
  let z₁ : CoordPathSpace 3 2 := fun i t ↦
    match i, t with
    | 0, 0 => 3
    | 1, 0 => 2
    | 2, 0 => 1
    | 0, 1 => 6
    | 1, 1 => 2
    | 2, 1 => 5
  let π : Fin 2 → Equiv.Perm (Fin 3) := fun t ↦ if t = 0 then 1 else Equiv.swap 1 2
  let L : CoordPathSpace 3 2 →L[ℝ] CoordPathSpace 3 2 :=
    (cumSumCLM 3 2).comp ((permSlicesCLM π).comp (diffCLM 3 2))
  refine ⟨oddSwapAlg, z₁, L, ?_, ?_⟩
  · let U : Set (CoordPathSpace 3 2) := {z | z 2 0 < z 1 0 ∧ z 1 0 < z 0 0}
    have hU_open : IsOpen U := by
      have hf0 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 0 0) :=
        (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 3))
      have hf1 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 1 0) :=
        (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 3))
      have hf2 : Continuous (fun z : CoordPathSpace 3 2 ↦ z 2 0) :=
        (continuous_apply (0 : Fin 2)).comp (continuous_apply (2 : Fin 3))
      exact (isOpen_lt hf2 hf1).inter (isOpen_lt hf1 hf0)
    have hz₁_mem : z₁ ∈ U := by refine ⟨?_, ?_⟩ <;> norm_num [z₁]
    refine (ContinuousLinearMap.hasFDerivAt L).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hz₁_mem] with z hz
    rcases hz with ⟨hz21, hz10⟩
    have hstage0_x : stagePerm errataSchedule oddSwapAlg (prependZero z) ⟨0, by decide⟩ =
        Equiv.swap 1 2 := by
      rw [stagePerm_def, oddSwapAlg_selected_zero]
      exact rankOrderPerm_zeroTwo_021 _ (by rw [errataSchedule_t0]; exact hz21.trans hz10)
    have hy_le1 : ∀ i (t : Fin 3), t.1 ≤ 1 →
        alignMap errataSchedule oddSwapAlg (prependZero z) i t = prependZero z i t :=
      fun i t ht ↦ alignMap_eq_of_le_first errataSchedule oddSwapAlg (prependZero z) i ht
    have hsel_y0 : (greedyAlg errataSchedule).selected
        (alignMap errataSchedule oddSwapAlg (prependZero z)) ⟨0, by decide⟩ = {0, 1} := by
      rw [greedyAlg_selected_zero]
      refine topByValue_univ_two_01 _ ?_ ?_
      · rw [errataSchedule_t0, hy_le1 _ 1 (by decide), hy_le1 _ 1 (by decide)]
        exact hz21.trans hz10
      · rw [errataSchedule_t0, hy_le1 _ 1 (by decide), hy_le1 _ 1 (by decide)]
        exact hz21
    have hstage0_y : greedyPerm errataSchedule
        (alignMap errataSchedule oddSwapAlg (prependZero z)) ⟨0, by decide⟩ = 1 := by
      rw [greedyPerm_def, stagePerm_def, hsel_y0]
      refine rankOrderPerm_zeroOne_012 _ ?_
      rw [errataSchedule_t0, hy_le1 0 1 (by decide), hy_le1 1 1 (by decide)]
      exact hz10
    have hdiff_eq : diffCoord (alignCoordMap errataSchedule oddSwapAlg z) =
        permSlicesCLM π (diffCoord z) := by
      ext t m
      rw [diffCoord_alignCoordMap_apply errataSchedule oddSwapAlg z t m, permSlicesCLM_apply]
      have hsp_eq : slicePerm errataSchedule oddSwapAlg
          (diffCoord (alignCoordMap errataSchedule oddSwapAlg z)) t = π t := by
        fin_cases t
        · have hst0 : errataSchedule.stageOfTime ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
            (errataSchedule.stageOfTime_eq_iff ⟨0, by decide⟩ ⟨0, by decide⟩).mpr
              (by simp [errataSchedule, SelectionSchedule.prevTime_def])
          have hst0' : (errataSchedule.stageOfTime ⟨0, by decide⟩).1 = 0 := by
            rw [hst0]
          rw [slicePerm_eq_one_of_stageOfTime_zero _ _ _ hst0']
          simp [π]
        · have hst1 : errataSchedule.stageOfTime ⟨1, by decide⟩ = ⟨1, by decide⟩ :=
            (errataSchedule.stageOfTime_eq_iff ⟨1, by decide⟩ ⟨1, by decide⟩).mpr
              (by simp [errataSchedule, SelectionSchedule.prevTime_def])
          have hy_eq :
              prependZero (cumSumCoord (diffCoord (alignCoordMap errataSchedule oddSwapAlg z))) =
                alignMap errataSchedule oddSwapAlg (prependZero z) := by
            rw [cumSumCoord_diffCoord, alignCoordMap_def]
            exact prependZero_extractPositive
              (alignMap_prependZero_zero errataSchedule oddSwapAlg z)
          have hx_eq : alignMapInv errataSchedule oddSwapAlg (prependZero
              (cumSumCoord (diffCoord
                (alignCoordMap errataSchedule oddSwapAlg z)))) = prependZero z := by
            rw [hy_eq, alignMapInv_alignMap]
          have hst1_ne : (errataSchedule.stageOfTime ⟨1, by decide⟩).1 ≠ 0 := by
            rw [hst1]
            decide
          rw [slicePerm_eq_of_stageOfTime_ne_zero _ _ _ hst1_ne]
          have hst1_val : (errataSchedule.stageOfTime ⟨1, by decide⟩).1 = 1 := by rw [hst1]
          have hidx_eq : ∀ (h : (errataSchedule.stageOfTime ⟨1, by decide⟩).1 - 1 < 2),
              (⟨(errataSchedule.stageOfTime ⟨1, by decide⟩).1 - 1, h⟩ : Fin 2) = ⟨0, by decide⟩ :=
            fun _ ↦ Fin.ext (show (errataSchedule.stageOfTime ⟨1, by decide⟩).1 - 1 = 0 by
              rw [hst1_val])
          rw [hidx_eq _]
          dsimp only
          rw [hx_eq, hy_eq, hstage0_x, hstage0_y, inv_one, mul_one]
          simp [π]
      rw [hsp_eq]
    calc alignCoordMap errataSchedule oddSwapAlg z
        = cumSumCoord (diffCoord (alignCoordMap errataSchedule oddSwapAlg z)) :=
            (cumSumCoord_diffCoord _).symm
      _ = cumSumCoord (permSlicesCLM π (diffCoord z)) := by rw [hdiff_eq]
      _ = L z := by simp [L, diffCLM_apply, cumSumCLM_apply]
  · rw [det_conj_permSlicesCLM π]
    have hsp_eq :
        sliceProdPerm π = Equiv.swap ((1 : Fin 2), (1 : Fin 3)) ((1 : Fin 2), (2 : Fin 3)) := by
      ext ⟨t, m⟩
      · fin_cases t <;> fin_cases m <;> rfl
      · fin_cases t <;> fin_cases m <;> rfl
    rw [hsp_eq, Equiv.Perm.sign_swap (by decide)]
    norm_num

end Papers.arxiv_2506_17941
