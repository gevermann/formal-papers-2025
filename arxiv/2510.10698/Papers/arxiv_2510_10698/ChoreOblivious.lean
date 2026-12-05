module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10698.TwoAgentBound
public import Papers.arxiv_2510_10698.FourAgentFFD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chore-Oblivious Reductions and 3- and 4-Agent `WMMS` Bounds (`arXiv:2510.10698`, Section 5)

This module formalizes Section 5 of Masoud Seddighin and Saeed Seddighin, *Improved Weighted
Maximin Share Guarantees for Indivisible Chores* (`arXiv:2510.10698`): the two chore-oblivious
reduction lemmas (`red1` and `red2`), the exact 3-agent guarantee (`thm:3agent`, `≈ 2.1122`-`WMMS`),
and the 4-agent guarantee (`thm:4agents`, `≈ 2.5404`-`WMMS`), together with unconditional
non-degenerate joint-hypothesis witnesses for the headline theorems.

## Main definitions

* `Papers.arxiv_2510_10698.representativeEntitlements`: normalized representative entitlement
  vector `⟨β w_{1*}, …, β w_{n'*}⟩` with `β = (∑_i w_{i*})⁻¹` (Lemma `red1`).
* `Papers.arxiv_2510_10698.threeAgentConst`: the exact algebraic constant
  `(13 + 13√3 + √(2236 + 1898√3)) / 52 ≈ 2.11224` (Theorem `thm:3agent`).
* `Papers.arxiv_2510_10698.fourAgentFn` and `Papers.arxiv_2510_10698.fourAgentConst`: the
  defining rational-radical equation and its unique real solution `c ≈ 2.5404` (Theorem
  `thm:4agents`).

## Main results

* `Papers.arxiv_2510_10698.lemma_group_reduction`: Lemma `red1` (grouping / representative
  reduction, Equation `eq:group`).
* `Papers.arxiv_2510_10698.lemma_symmetric_reduction`: Lemma `red2` (asymmetric-to-symmetric
  ratio bound).
* `Papers.arxiv_2510_10698.theorem_three_agents` and `bestApprox_three_le`: Theorem `thm:3agent`.
* `Papers.arxiv_2510_10698.existsUnique_fourAgentConst`, `theorem_four_agents`, and
  `bestApprox_four_le`: Theorem `thm:4agents`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Helper: sorting an arbitrary entitlement vector -/

private theorem exists_perm_isSorted {n : ℕ} (w : Entitlements n) :
    ∃ σ : Equiv.Perm (Fin n), (w.relabel σ).IsSorted := by
  obtain ⟨σ, hmono⟩ := exists_perm_monotone w.val
  refine ⟨σ, Entitlements.isSorted_iff.2 fun a b hab ↦ ?_⟩
  simpa [Entitlements.relabel_val] using hmono hab

/-! ### Lemma `red1`: Grouping / Representative Reduction -/

/-- Normalized representative entitlement vector `⟨β w_{rep 0}, …, β w_{rep (n'-1)}⟩`, where
`β = (∑ i, w_{rep i})⁻¹` (Lemma `red1` of `arXiv:2510.10698`). -/
noncomputable def representativeEntitlements {n n' : ℕ} (w : Entitlements n) (hn' : 0 < n')
    (rep : Fin n' → Fin n) : Entitlements n' where
  val i := (∑ k : Fin n', w.val (rep k))⁻¹ * w.val (rep i)
  pos i := by
    have hsum_pos : 0 < ∑ k : Fin n', w.val (rep k) :=
      Finset.sum_pos (fun k _ ↦ w.pos (rep k)) ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
    exact mul_pos (inv_pos.2 hsum_pos) (w.pos (rep i))
  sum_eq_one := by
    have hsum_pos : 0 < ∑ k : Fin n', w.val (rep k) :=
      Finset.sum_pos (fun k _ ↦ w.pos (rep k)) ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']

theorem representativeEntitlements_val {n n' : ℕ} (w : Entitlements n) (hn' : 0 < n')
    (rep : Fin n' → Fin n) (i : Fin n') :
    (representativeEntitlements w hn' rep).val i =
      (∑ k : Fin n', w.val (rep k))⁻¹ * w.val (rep i) := by
  rfl

theorem representativeEntitlements_div {n n' : ℕ} (w : Entitlements n) (hn' : 0 < n')
    (rep : Fin n' → Fin n) (i k : Fin n') :
    (representativeEntitlements w hn' rep).val i /
      (representativeEntitlements w hn' rep).val k = w.val (rep i) / w.val (rep k) := by
  have hsum_pos : 0 < ∑ r : Fin n', w.val (rep r) :=
    Finset.sum_pos (fun r _ ↦ w.pos (rep r)) ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
  have hβ_ne : (∑ r : Fin n', w.val (rep r))⁻¹ ≠ 0 := inv_ne_zero hsum_pos.ne'
  rw [representativeEntitlements_val, representativeEntitlements_val,
    mul_div_mul_left _ _ hβ_ne]

/-- **Lemma `red1`** (`arXiv:2510.10698`, Equation `eq:group`): if the `n` agents are partitioned
into `n'` disjoint groups with injective representatives `rep : Fin n' → Fin n` such that
`∑ j ∈ group i, w_j ≤ α * w_{rep i}` for every `i`, then
`bestApprox w ≤ α * bestApprox (representativeEntitlements w hn' rep)`. -/
theorem lemma_group_reduction {n n' : ℕ} (w : Entitlements n) (hn' : 0 < n')
    (group : Fin n' → Finset (Fin n))
    (hdisj : ∀ a b : Fin n', a ≠ b → Disjoint (group a) (group b))
    (hcover : Finset.univ.biUnion group = Finset.univ)
    (rep : Fin n' → Fin n) (hrep_inj : Function.Injective rep)
    {α : ℝ} (hgroup : ∀ i : Fin n', ∑ j ∈ group i, w.val j ≤ α * w.val (rep i)) :
    bestApprox w ≤ α * bestApprox (representativeEntitlements w hn' rep) := by
  classical
  let w' : Entitlements n' := representativeEntitlements w hn' rep
  let γ : ℝ := bestApprox w'
  have hα_nonneg : 0 ≤ α := by
    let i₀ : Fin n' := ⟨0, hn'⟩
    have h0 : 0 ≤ ∑ j ∈ group i₀, w.val j := Finset.sum_nonneg fun j _ ↦ w.nonneg j
    have h1 := hgroup i₀
    have hpos := w.pos (rep i₀)
    nlinarith
  have hγ_nonneg : 0 ≤ γ := (zero_le_one.trans (one_le_bestApprox_uncond w'))
  refine bestApprox_le (mem_achievableFactors_iff.2 fun m V ↦ ?_)
  -- Construct the reduced `n'`-agent instance with super-agent cost `V_{rep i}`.
  let V' : AdditiveValuation n' m ℝ :=
    { weight := fun i g ↦ V.weight (rep i) g
      weight_nonneg := fun i g ↦ V.weight_nonneg (rep i) g }
  -- Step 1: `wmms w' V' i ≤ α * wmms w V (rep i)` for every super-agent `i`.
  have hwmms_le : ∀ i : Fin n', wmms w' V' i ≤ α * wmms w V (rep i) := by
    intro i
    obtain ⟨B, hBcomp, hBb⟩ := exists_isComplete_bundleVal_le_wmms w V (rep i)
    let A' : BundleAllocation n' m :=
      { bundle := fun k ↦ (group k).biUnion B.bundle
        pairwiseDisjoint := fun a b hab ↦ by
          refine Finset.disjoint_left.2 fun g hga hgb ↦ ?_
          obtain ⟨ja, hja, hga'⟩ := Finset.mem_biUnion.1 hga
          obtain ⟨jb, hjb, hgb'⟩ := Finset.mem_biUnion.1 hgb
          have hjne : ja ≠ jb := fun heq ↦
            Finset.disjoint_left.1 (hdisj a b hab) hja (heq ▸ hjb)
          exact Finset.disjoint_left.1 (B.pairwiseDisjoint hjne) hga' hgb' }
    have hA'_comp : A'.IsComplete := fun g ↦ by
      obtain ⟨j, hj⟩ := hBcomp g
      have hj_mem : j ∈ Finset.univ.biUnion group := by rw [hcover]; exact Finset.mem_univ j
      obtain ⟨k, _, hjk⟩ := Finset.mem_biUnion.1 hj_mem
      exact ⟨k, Finset.mem_biUnion.2 ⟨j, hjk, hj⟩⟩
    have hmax_le : maxWeightedBundleCost w' V' i A' ≤ α * wmms w V (rep i) := by
      refine (maxWeightedBundleCost_le_iff w' V' i A').2 fun k ↦ ?_
      have hcost_eq : V'.bundleVal i (A'.bundle k) =
          ∑ j ∈ group k, V.bundleVal (rep i) (B.bundle j) := by
        have h1 : V'.bundleVal i (A'.bundle k) = V.bundleVal (rep i) ((group k).biUnion B.bundle) :=
          rfl
        rw [h1]
        exact bundleVal_biUnion V (rep i) (group k) B.bundle
          (fun a _ b _ hab ↦ B.pairwiseDisjoint hab)
      have hcost_le : V'.bundleVal i (A'.bundle k) ≤
          α * (w.val (rep k) / w.val (rep i)) * wmms w V (rep i) := by
        have hwi_pos : 0 < w.val (rep i) := w.pos (rep i)
        have hwmms_nn : 0 ≤ wmms w V (rep i) := wmms_nonneg w V (rep i)
        calc
          V'.bundleVal i (A'.bundle k)
              = ∑ j ∈ group k, V.bundleVal (rep i) (B.bundle j) := hcost_eq
          _ ≤ ∑ j ∈ group k, wmms w V (rep i) * (w.val j / w.val (rep i)) :=
              Finset.sum_le_sum fun j _ ↦ hBb j
          _ = (wmms w V (rep i) / w.val (rep i)) * ∑ j ∈ group k, w.val j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
          _ ≤ (wmms w V (rep i) / w.val (rep i)) * (α * w.val (rep k)) :=
              mul_le_mul_of_nonneg_left (hgroup k) (div_nonneg hwmms_nn hwi_pos.le)
          _ = α * (w.val (rep k) / w.val (rep i)) * wmms w V (rep i) := by ring
      have hratio : w'.val i / w'.val k = w.val (rep i) / w.val (rep k) :=
        representativeEntitlements_div w hn' rep i k
      have hratio_nn : 0 ≤ w.val (rep i) / w.val (rep k) :=
        div_nonneg (w.nonneg (rep i)) (w.nonneg (rep k))
      rw [hratio]
      have hmul := mul_le_mul_of_nonneg_right hcost_le hratio_nn
      have hwi_ne : w.val (rep i) ≠ 0 := w.ne_zero (rep i)
      have hwk_ne : w.val (rep k) ≠ 0 := w.ne_zero (rep k)
      have hsimp : α * (w.val (rep k) / w.val (rep i)) * wmms w V (rep i) *
          (w.val (rep i) / w.val (rep k)) = α * wmms w V (rep i) := by
        field_simp
      linarith
    exact (wmms_le_of_isComplete w' V' i hA'_comp).trans hmax_le
  -- Step 2: Take a `γ`-WMMS allocation `D` in the reduced instance and assign `D_i` to `rep i`.
  obtain ⟨D, hD⟩ := exists_bestApprox_wmms w' V'
  let A : BundleAllocation n m :=
    { bundle := fun j ↦
        if h : ∃ i : Fin n', rep i = j then D.bundle (Classical.choose h) else ∅
      pairwiseDisjoint := fun a b hab ↦ by
        by_cases ha : ∃ i : Fin n', rep i = a
        · by_cases hb : ∃ i : Fin n', rep i = b
          · simp only [dite_eq_left ha, dite_eq_left hb]
            have hne : Classical.choose ha ≠ Classical.choose hb := fun heq ↦ by
              have h1 := Classical.choose_spec ha
              have h2 := Classical.choose_spec hb
              rw [heq] at h1
              exact hab (h1.symm.trans h2)
            exact D.pairwiseDisjoint hne
          · simp [dite_eq_right hb]
        · simp [dite_eq_right ha] }
  have hA_comp : A.IsComplete := fun g ↦ by
    obtain ⟨i, hi⟩ := hD.isComplete g
    refine ⟨rep i, ?_⟩
    have hex : ∃ i' : Fin n', rep i' = rep i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := hrep_inj (Classical.choose_spec hex)
    simp only [A, dite_eq_left hex, hch]
    exact hi
  refine ⟨A, isAlphaWMMS_iff.2 ⟨hA_comp, fun j ↦ ?_⟩⟩
  by_cases hj : ∃ i : Fin n', rep i = j
  · let i := Classical.choose hj
    have hij : rep i = j := Classical.choose_spec hj
    have hAj : A.bundle j = D.bundle i := by simp only [A, dite_eq_left hj, i]
    rw [hAj]
    have h1 : V.bundleVal j (D.bundle i) = V'.bundleVal i (D.bundle i) := by
      rw [← hij]; rfl
    rw [h1, ← hij]
    calc
      V'.bundleVal i (D.bundle i) ≤ γ * wmms w' V' i := hD.cost_le i
      _ ≤ γ * (α * wmms w V (rep i)) := mul_le_mul_of_nonneg_left (hwmms_le i) hγ_nonneg
      _ = α * γ * wmms w V (rep i) := by ring
  · have hAj : A.bundle j = ∅ := by simp only [A, dite_eq_right hj]
    rw [hAj, V.bundleVal_empty]
    exact mul_nonneg (mul_nonneg hα_nonneg hγ_nonneg) (wmms_nonneg w V j)

/-! ### Lemma `red2`: Asymmetric-to-Symmetric Ratio Reduction -/

/-- **Lemma `red2`** (`arXiv:2510.10698`): for any entitlement vector `w : Entitlements n`,
`bestApprox w ≤ (w.maxVal / w.minVal) * bestApprox (Entitlements.uniform n w.n_pos)`. -/
theorem lemma_symmetric_reduction {n : ℕ} (w : Entitlements n) :
    bestApprox w ≤ (w.maxVal / w.minVal) * bestApprox (Entitlements.uniform n w.n_pos) := by
  let u : Entitlements n := Entitlements.uniform n w.n_pos
  let γ : ℝ := bestApprox u
  have hγ_nonneg : 0 ≤ γ := zero_le_one.trans (one_le_bestApprox_uncond u)
  refine bestApprox_le (mem_achievableFactors_iff.2 fun m V ↦ ?_)
  obtain ⟨A, hA⟩ := exists_bestApprox_wmms u V
  refine ⟨A, isAlphaWMMS_iff.2 ⟨hA.isComplete, fun i ↦ ?_⟩⟩
  -- Relate `mms w.n_pos V i` and `wmms w V i` (Equation `eq:wmms-lb`).
  have hmms_le : mms w.n_pos V i ≤ wmms w V i * (w.maxVal / w.minVal) := by
    obtain ⟨B, hBcomp, hBb⟩ := exists_isComplete_bundleVal_le_wmms w V i
    have hmax_le : maxBundleCost w.n_pos V i B ≤ wmms w V i * (w.maxVal / w.minVal) := by
      refine (maxBundleCost_le_iff w.n_pos V i B).2 fun j ↦ ?_
      have hratio : w.val j / w.val i ≤ w.maxVal / w.minVal :=
        div_le_div₀ (w.maxVal_pos.le) (w.le_maxVal j) w.minVal_pos (w.minVal_le i)
      exact (hBb j).trans (mul_le_mul_of_nonneg_left hratio (wmms_nonneg w V i))
    exact (mms_le_of_isComplete w.n_pos V i hBcomp).trans hmax_le
  have hAi : V.bundleVal i (A.bundle i) ≤ γ * mms w.n_pos V i := by
    have h := hA.cost_le i
    rwa [wmms_uniform_eq_mms w.n_pos V i] at h
  calc
    V.bundleVal i (A.bundle i) ≤ γ * mms w.n_pos V i := hAi
    _ ≤ γ * (wmms w V i * (w.maxVal / w.minVal)) :=
        mul_le_mul_of_nonneg_left hmms_le hγ_nonneg
    _ = w.maxVal / w.minVal * γ * wmms w V i := by ring

/-! ### Theorem `thm:3agent`: Exact `2.1122`-`WMMS` Guarantee for 3 Agents -/

/-- The exact 3-agent approximation constant from Theorem `thm:3agent` of `arXiv:2510.10698`:
`c₃ = (13 + 13√3 + √(2236 + 1898√3)) / 52 ≈ 2.11224`. -/
noncomputable def threeAgentConst : ℝ :=
  (13 + 13 * Real.sqrt 3 + Real.sqrt (2236 + 1898 * Real.sqrt 3)) / 52

/-- `threeAgentConst` satisfies the quadratic equation `13 c² - 13 k c - 15 k = 0` where
`k = (√3 + 1) / 2`. -/
theorem threeAgentConst_eq :
    13 * threeAgentConst ^ 2 - 13 * ((Real.sqrt 3 + 1) / 2) * threeAgentConst -
      15 * ((Real.sqrt 3 + 1) / 2) = 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos_rad : 0 ≤ 2236 + 1898 * Real.sqrt 3 := by positivity
  have hsqR : Real.sqrt (2236 + 1898 * Real.sqrt 3) ^ 2 = 2236 + 1898 * Real.sqrt 3 :=
    Real.sq_sqrt hpos_rad
  unfold threeAgentConst
  have hexp :
      13 * ((13 + 13 * Real.sqrt 3 + Real.sqrt (2236 + 1898 * Real.sqrt 3)) / 52) ^ 2 -
        13 * ((Real.sqrt 3 + 1) / 2) *
          ((13 + 13 * Real.sqrt 3 + Real.sqrt (2236 + 1898 * Real.sqrt 3)) / 52) -
        15 * ((Real.sqrt 3 + 1) / 2) =
      (Real.sqrt (2236 + 1898 * Real.sqrt 3) ^ 2 - (2236 + 1898 * Real.sqrt 3) -
        169 * (Real.sqrt 3 ^ 2 - 3)) / 208 := by
    ring
  rw [hexp, hsqR, hsq3]
  ring

/-- Numerical bounds `2.1122 < threeAgentConst < 2.1123` (matching `≈ 2.1122` in Theorem
`thm:3agent`). -/
theorem threeAgentConst_bounds : 2.1122 < threeAgentConst ∧ threeAgentConst < 2.1123 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    have : (1.73205 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (1.73206 : ℝ) ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hR_pos : 0 < Real.sqrt (2236 + 1898 * Real.sqrt 3) := Real.sqrt_pos.2 (by positivity)
  have hsqR : Real.sqrt (2236 + 1898 * Real.sqrt 3) ^ 2 = 2236 + 1898 * Real.sqrt 3 :=
    Real.sq_sqrt (by positivity)
  have hR_lo : (74.3197 : ℝ) < Real.sqrt (2236 + 1898 * Real.sqrt 3) := by
    have : (74.3197 : ℝ) ^ 2 < Real.sqrt (2236 + 1898 * Real.sqrt 3) ^ 2 := by
      rw [hsqR]; linarith
    nlinarith
  have hR_hi : Real.sqrt (2236 + 1898 * Real.sqrt 3) < (74.3201 : ℝ) := by
    have : Real.sqrt (2236 + 1898 * Real.sqrt 3) ^ 2 < (74.3201 : ℝ) ^ 2 := by
      rw [hsqR]; linarith
    nlinarith
  unfold threeAgentConst
  constructor <;> linarith

/-- **Theorem `thm:3agent` (`bestApprox` form)**: for every 3-agent entitlement vector `w`,
`bestApprox w ≤ threeAgentConst`. -/
theorem bestApprox_three_le (w : Entitlements 3) : bestApprox w ≤ threeAgentConst := by
  -- WLOG assume `w` is sorted (`w_0 ≤ w_1 ≤ w_2`).
  obtain ⟨σ, hsort⟩ := exists_perm_isSorted w
  rw [← bestApprox_relabel w σ]
  set w' : Entitlements 3 := w.relabel σ
  have hw01 : w'.val 0 ≤ w'.val 1 := Entitlements.isSorted_iff.1 hsort (by decide)
  have hw12 : w'.val 1 ≤ w'.val 2 := Entitlements.isSorted_iff.1 hsort (by decide)
  have hw0_pos : 0 < w'.val 0 := w'.pos 0
  have hw1_pos : 0 < w'.val 1 := w'.pos 1
  have hw2_pos : 0 < w'.val 2 := w'.pos 2
  set k : ℝ := (Real.sqrt 3 + 1) / 2
  set c : ℝ := threeAgentConst
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hc_pos : 0 < c := by linarith [threeAgentConst_bounds.1]
  -- Bound 1: Lemma `red1` on partition `{1}, {0, 2}` with representatives `1, 2` + `n = 2` bound.
  have hbound1 : bestApprox w' ≤ (w'.val 0 + w'.val 2) / w'.val 2 * k := by
    let grp : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {1} else {0, 2}
    let rep : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 1 else 2
    have hdisj : ∀ a b : Fin 2, a ≠ b → Disjoint (grp a) (grp b) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · decide
      · decide
      · exact (hab rfl).elim
    have hcover : Finset.univ.biUnion grp = Finset.univ := by decide
    have hrep_inj : Function.Injective rep := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (simp [rep] at hab)
    have hgrp : ∀ i : Fin 2, ∑ j ∈ grp i, w'.val j ≤
        ((w'.val 0 + w'.val 2) / w'.val 2) * w'.val (rep i) := by
      intro i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [grp, rep, ↓reduceIte, Finset.sum_singleton]
        have hge1 : 1 ≤ (w'.val 0 + w'.val 2) / w'.val 2 :=
          (one_le_div hw2_pos).2 (by linarith)
        nlinarith
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [grp, rep, h10, ↓reduceIte]
        rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), div_mul_cancel₀ _ hw2_pos.ne']
    have hred := lemma_group_reduction w' (by decide) grp hdisj hcover rep hrep_inj hgrp
    have htwo := bestApprox_two_weighted_le (representativeEntitlements w' (by decide) rep)
    have hα_nn : 0 ≤ (w'.val 0 + w'.val 2) / w'.val 2 := by positivity
    exact hred.trans (mul_le_mul_of_nonneg_left htwo hα_nn)
  -- Bound 2: Lemma `red2` + 3-agent symmetric `15 / 13` bound.
  have hbound2 : bestApprox w' ≤ w'.val 2 / w'.val 0 * (15 / 13) := by
    have hred := lemma_symmetric_reduction w'
    have hmax : w'.maxVal = w'.val 2 := w'.maxVal_eq_last_of_sorted hsort
    have hmin : w'.minVal = w'.val 0 := w'.minVal_eq_zero_of_sorted hsort
    rw [hmax, hmin] at hred
    have hratio_nn : 0 ≤ w'.val 2 / w'.val 0 := by positivity
    exact hred.trans (mul_le_mul_of_nonneg_left bestApprox_three_uniform_le hratio_nn)
  -- Combine the two bounds against the quadratic `13 c² - 13 k c - 15 k = 0`.
  by_contra hgt
  push Not at hgt
  have hineq1 : c < (w'.val 0 + w'.val 2) / w'.val 2 * k := lt_of_lt_of_le hgt hbound1
  have hineq2 : c < w'.val 2 / w'.val 0 * (15 / 13) := lt_of_lt_of_le hgt hbound2
  have h1 : c * w'.val 2 < (w'.val 0 + w'.val 2) * k := by
    have := mul_lt_mul_of_pos_right hineq1 hw2_pos
    have hsimp : (w'.val 0 + w'.val 2) / w'.val 2 * k * w'.val 2 = (w'.val 0 + w'.val 2) * k := by
      field_simp
    linarith
  have h2 : 13 * c * w'.val 0 < 15 * w'.val 2 := by
    have := mul_lt_mul_of_pos_right hineq2 hw0_pos
    have hsimp : w'.val 2 / w'.val 0 * (15 / 13) * w'.val 0 = (15 / 13) * w'.val 2 := by
      field_simp
    linarith
  have h3 : 13 * c * (c * w'.val 2 - k * w'.val 2) < 13 * c * (k * w'.val 0) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have h4 : k * (13 * c * w'.val 0) < k * (15 * w'.val 2) :=
    mul_lt_mul_of_pos_left h2 hk_pos
  have h5 : (13 * c ^ 2 - 13 * k * c - 15 * k) * w'.val 2 < 0 := by linarith
  have heq : 13 * c ^ 2 - 13 * k * c - 15 * k = 0 := threeAgentConst_eq
  rw [heq, zero_mul] at h5
  exact lt_irrefl 0 h5

/-- **Theorem `thm:3agent`** (`arXiv:2510.10698`): for `3` agents with any entitlements `w`, every
asymmetric chore division instance admits a `threeAgentConst`-`WMMS` (`≈ 2.1122`-`WMMS`)
assignment. -/
theorem theorem_three_agents {m : ℕ} (w : Entitlements 3) (V : AdditiveValuation 3 m ℝ) :
    ∃ A : BundleAllocation 3 m, IsAlphaWMMS w V threeAgentConst A := by
  obtain ⟨A, hA⟩ := exists_bestApprox_wmms w V
  exact ⟨A, isAlphaWMMS_iff.2 ⟨hA.isComplete, fun i ↦ (hA.cost_le i).trans
    (mul_le_mul_of_nonneg_right (bestApprox_three_le w) (wmms_nonneg w V i))⟩⟩

/-! ### Theorem `thm:4agents`: `2.5404`-`WMMS` Guarantee for 4 Agents -/

/-- The left-hand side of the defining equation in Theorem `thm:4agents` of `arXiv:2510.10698`:
`f(x) = 1/x + 20/(17x²) + 40/(17x²(2x/(√3 + 1) - 1))`. -/
noncomputable def fourAgentFn (x : ℝ) : ℝ :=
  1 / x + 20 / (17 * x ^ 2) + 40 / (17 * x ^ 2 * (2 * x / (Real.sqrt 3 + 1) - 1))

/-- For `x > (√3 + 1) / 2`, `fourAgentFn` is strictly decreasing. -/
theorem fourAgentFn_strictAntiOn :
    StrictAntiOn fourAgentFn (Set.Ioi ((Real.sqrt 3 + 1) / 2)) := by
  have hs3_pos : 0 < Real.sqrt 3 + 1 := by positivity
  intro a ha b hb hab
  have ha_gt : (Real.sqrt 3 + 1) / 2 < a := ha
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hda_pos : 0 < 2 * a / (Real.sqrt 3 + 1) - 1 := by
    have h1 : Real.sqrt 3 + 1 < 2 * a := by linarith
    have h2 : 1 < 2 * a / (Real.sqrt 3 + 1) := (one_lt_div hs3_pos).2 h1
    linarith
  have hdb_gt : 2 * a / (Real.sqrt 3 + 1) - 1 < 2 * b / (Real.sqrt 3 + 1) - 1 := by
    have : 2 * a / (Real.sqrt 3 + 1) < 2 * b / (Real.sqrt 3 + 1) :=
      div_lt_div_of_pos_right (by linarith) hs3_pos
    linarith
  have hdb_pos : 0 < 2 * b / (Real.sqrt 3 + 1) - 1 := lt_trans hda_pos hdb_gt
  have h1 : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha_pos hab
  have ha2_lt_b2 : 17 * a ^ 2 < 17 * b ^ 2 := by nlinarith
  have h2 : 20 / (17 * b ^ 2) < 20 / (17 * a ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) ha2_lt_b2
  have hden_lt : 17 * a ^ 2 * (2 * a / (Real.sqrt 3 + 1) - 1) <
      17 * b ^ 2 * (2 * b / (Real.sqrt 3 + 1) - 1) :=
    mul_lt_mul'' ha2_lt_b2 hdb_gt (by positivity) hda_pos.le
  have h3 : 40 / (17 * b ^ 2 * (2 * b / (Real.sqrt 3 + 1) - 1)) <
      40 / (17 * a ^ 2 * (2 * a / (Real.sqrt 3 + 1) - 1)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lt
  unfold fourAgentFn
  linarith

/-- For every nonzero `x < (√3 + 1) / 2`, `fourAgentFn x < 0` (as observed in the proof of
Theorem `thm:4agents`). -/
theorem fourAgentFn_neg_of_lt {x : ℝ} (hx0 : x ≠ 0) (hxlt : x < (Real.sqrt 3 + 1) / 2) :
    fourAgentFn x < 0 := by
  have hs3_pos : 0 < Real.sqrt 3 + 1 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.7 : ℝ) < Real.sqrt 3 := by
    have : (1.7 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < (1.8 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (1.8 : ℝ) ^ 2 := by rw [hsq3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hd_neg : 2 * x / (Real.sqrt 3 + 1) - 1 < 0 := by
    have h1 : 2 * x < Real.sqrt 3 + 1 := by linarith
    have h2 : 2 * x / (Real.sqrt 3 + 1) < 1 := (div_lt_one hs3_pos).2 h1
    linarith
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  have hden_neg : 17 * x ^ 2 * (2 * x / (Real.sqrt 3 + 1) - 1) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hd_neg
  have hrew : fourAgentFn x =
      ((17 * x + 20) * (2 * x / (Real.sqrt 3 + 1) - 1) + 40) /
        (17 * x ^ 2 * (2 * x / (Real.sqrt 3 + 1) - 1)) := by
    unfold fourAgentFn
    set d : ℝ := 2 * x / (Real.sqrt 3 + 1) - 1
    have hd_ne : d ≠ 0 := hd_neg.ne
    field_simp
  rw [hrew]
  refine div_neg_of_pos_of_neg ?_ hden_neg
  -- Show numerator `(17x + 20)(2x/(√3+1) - 1) + 40 > 0` for all `x ∈ ℝ`!
  have hnum_eq : ((17 * x + 20) * (2 * x / (Real.sqrt 3 + 1) - 1) + 40) * (Real.sqrt 3 + 1) =
      34 * x ^ 2 + (23 - 17 * Real.sqrt 3) * x + 20 * (Real.sqrt 3 + 1) := by
    field_simp
    ring
  have hquad_pos : 0 < 34 * x ^ 2 + (23 - 17 * Real.sqrt 3) * x + 20 * (Real.sqrt 3 + 1) := by
    have hdisc : (23 - 17 * Real.sqrt 3) ^ 2 < 4 * 34 * (20 * (Real.sqrt 3 + 1)) := by
      nlinarith [hsq3, hs3_lo, hs3_hi]
    have hcomp : 4 * 34 * (34 * x ^ 2 + (23 - 17 * Real.sqrt 3) * x + 20 * (Real.sqrt 3 + 1)) =
        (68 * x + (23 - 17 * Real.sqrt 3)) ^ 2 +
          (4 * 34 * (20 * (Real.sqrt 3 + 1)) - (23 - 17 * Real.sqrt 3) ^ 2) := by
      ring
    have hsq_nn : 0 ≤ (68 * x + (23 - 17 * Real.sqrt 3)) ^ 2 := sq_nonneg _
    nlinarith
  nlinarith

/-- Helper: concrete numerical bracket `fourAgentFn 2.5404 > 1 > fourAgentFn 2.5405`. -/
private theorem fourAgentFn_eval_bounds :
    1 < fourAgentFn 2.5404 ∧ fourAgentFn 2.5405 < 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    have : (1.73205 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (1.73206 : ℝ) ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  constructor
  · -- Lower bound `fourAgentFn 2.5404 > 1` using `1.73205 < √3 < 1.73206`.
    have hden_le : 2 * (2.5404 : ℝ) / (Real.sqrt 3 + 1) - 1 >
        2 * (2.5404 : ℝ) / (1.73206 + 1) - 1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2 * 2.5404)
        (by positivity : 0 < Real.sqrt 3 + 1) (by linarith : Real.sqrt 3 + 1 < 1.73206 + 1)
      linarith
    have hden_pos : 0 < 2 * (2.5404 : ℝ) / (Real.sqrt 3 + 1) - 1 := by
      have : (0 : ℝ) < 2 * (2.5404 : ℝ) / (1.73206 + 1) - 1 := by norm_num
      linarith
    have hden_ub : 2 * (2.5404 : ℝ) / (Real.sqrt 3 + 1) - 1 <
        2 * (2.5404 : ℝ) / (1.73205 + 1) - 1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2 * 2.5404)
        (by norm_num : (0 : ℝ) < 1.73205 + 1) (by linarith : 1.73205 + 1 < Real.sqrt 3 + 1)
      linarith
    have hterm3 : 40 / (17 * (2.5404 : ℝ) ^ 2 * (2 * (2.5404 : ℝ) / (1.73205 + 1) - 1)) <
        40 / (17 * (2.5404 : ℝ) ^ 2 * (2 * (2.5404 : ℝ) / (Real.sqrt 3 + 1) - 1)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity)
        (mul_lt_mul_of_pos_left hden_ub (by positivity))
    have hnum : (1 : ℝ) < 1 / 2.5404 + 20 / (17 * 2.5404 ^ 2) +
        40 / (17 * 2.5404 ^ 2 * (2 * 2.5404 / (1.73205 + 1) - 1)) := by norm_num
    unfold fourAgentFn
    linarith
  · -- Upper bound `fourAgentFn 2.5405 < 1` using `√3 < 1.73206`.
    have hden_lb : 2 * (2.5405 : ℝ) / (1.73206 + 1) - 1 <
        2 * (2.5405 : ℝ) / (Real.sqrt 3 + 1) - 1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2 * 2.5405)
        (by positivity : 0 < Real.sqrt 3 + 1) (by linarith : Real.sqrt 3 + 1 < 1.73206 + 1)
      linarith
    have hterm3 : 40 / (17 * (2.5405 : ℝ) ^ 2 * (2 * (2.5405 : ℝ) / (Real.sqrt 3 + 1) - 1)) <
        40 / (17 * (2.5405 : ℝ) ^ 2 * (2 * (2.5405 : ℝ) / (1.73206 + 1) - 1)) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num)
        (mul_lt_mul_of_pos_left hden_lb (by positivity))
    have hnum : 1 / (2.5405 : ℝ) + 20 / (17 * 2.5405 ^ 2) +
        40 / (17 * 2.5405 ^ 2 * (2 * 2.5405 / (1.73206 + 1) - 1)) < 1 := by norm_num
    unfold fourAgentFn
    linarith

/-- There exists a **unique** real solution `c : ℝ` to `fourAgentFn c = 1` (Theorem `thm:4agents`),
and it lies in `(2.5404, 2.5405)`. -/
theorem existsUnique_fourAgentConst : ∃! c : ℝ, fourAgentFn c = 1 := by
  have hs3_pos : 0 < Real.sqrt 3 + 1 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lo : (1.73 : ℝ) < Real.sqrt 3 := by
    have : (1.73 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsq3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < (1.74 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (1.74 : ℝ) ^ 2 := by rw [hsq3]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  -- Step 1: Existence in `[2.5404, 2.5405]` by the Intermediate Value Theorem.
  have hcont : ContinuousOn fourAgentFn (Set.Icc 2.5404 2.5405) := by
    unfold fourAgentFn
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_const.div continuousOn_id fun x hx ↦ by linarith [hx.1]
    · exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun x hx ↦ by positivity [show (0 : ℝ) < x by linarith [hx.1]]
    · refine continuousOn_const.div
        ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
          (((continuousOn_const.mul continuousOn_id).div continuousOn_const
            fun _ _ ↦ hs3_pos.ne').sub continuousOn_const)) fun x hx ↦ ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      have hden_pos : 0 < 2 * x / (Real.sqrt 3 + 1) - 1 := by
        have h1 : Real.sqrt 3 + 1 < 2 * x := by linarith [hx.1]
        have h2 : 1 < 2 * x / (Real.sqrt 3 + 1) := (one_lt_div hs3_pos).2 h1
        linarith
      positivity
  have hmem : (1 : ℝ) ∈ Set.Icc (fourAgentFn 2.5405) (fourAgentFn 2.5404) :=
    ⟨fourAgentFn_eval_bounds.2.le, fourAgentFn_eval_bounds.1.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (2.5404 : ℝ) ≤ 2.5405) hcont hmem
  refine ⟨c, hc_eq, fun y hy ↦ ?_⟩
  -- Step 2: Uniqueness over ALL `y : ℝ`!
  by_cases hy_gt : (Real.sqrt 3 + 1) / 2 < y
  · have hc_gt : (Real.sqrt 3 + 1) / 2 < c := by linarith [hc_mem.1]
    exact fourAgentFn_strictAntiOn.injOn hy_gt hc_gt (hy.trans hc_eq.symm)
  · by_cases hy_eq : y = (Real.sqrt 3 + 1) / 2
    · -- At `y = (√3 + 1) / 2`, `2y / (√3 + 1) - 1 = 0`, so `fourAgentFn y > 1` (cannot equal 1).
      subst hy_eq
      have h0 : 2 * ((Real.sqrt 3 + 1) / 2) / (Real.sqrt 3 + 1) - 1 = 0 := by
        field_simp
        ring
      have hval : fourAgentFn ((Real.sqrt 3 + 1) / 2) =
          1 / ((Real.sqrt 3 + 1) / 2) + 20 / (17 * ((Real.sqrt 3 + 1) / 2) ^ 2) := by
        unfold fourAgentFn
        rw [h0, mul_zero, div_zero, add_zero]
      have hk_pos : 0 < (Real.sqrt 3 + 1) / 2 := by linarith
      have h1 : (0.72 : ℝ) < 1 / ((Real.sqrt 3 + 1) / 2) := by
        rw [lt_div_iff₀ hk_pos]; linarith
      have h2 : (0.6 : ℝ) < 20 / (17 * ((Real.sqrt 3 + 1) / 2) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [hsq3, hs3_hi]
      linarith
    · by_cases hy0 : y = 0
      · subst hy0
        simp [fourAgentFn] at hy
      · have hneg := fourAgentFn_neg_of_lt hy0 (lt_of_le_of_ne (le_of_not_gt hy_gt) hy_eq)
        linarith

/-- The unique real solution `c ≈ 2.5404` of `fourAgentFn c = 1` (Theorem `thm:4agents` of
`arXiv:2510.10698`). -/
noncomputable def fourAgentConst : ℝ :=
  Classical.choose existsUnique_fourAgentConst

theorem fourAgentConst_spec : fourAgentFn fourAgentConst = 1 :=
  (Classical.choose_spec existsUnique_fourAgentConst).1

theorem eq_fourAgentConst_of_eq_one {x : ℝ} (hx : fourAgentFn x = 1) : x = fourAgentConst :=
  (Classical.choose_spec existsUnique_fourAgentConst).2 x hx

/-- Numerical bounds `2.5404 < fourAgentConst < 2.5405` (matching `c ≈ 2.5404` in Theorem
`thm:4agents`). -/
theorem fourAgentConst_bounds : 2.5404 < fourAgentConst ∧ fourAgentConst < 2.5405 := by
  have hs3_hi : Real.sqrt 3 < (1.8 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (1.8 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hk_lt : (Real.sqrt 3 + 1) / 2 < 2.5404 := by linarith
  have hc_gt_k : (Real.sqrt 3 + 1) / 2 < fourAgentConst := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : 2 * ((Real.sqrt 3 + 1) / 2) / (Real.sqrt 3 + 1) - 1 = 0 := by
        have hs3_pos : 0 < Real.sqrt 3 + 1 := by positivity
        field_simp; ring
      have hval : fourAgentFn ((Real.sqrt 3 + 1) / 2) =
          1 / ((Real.sqrt 3 + 1) / 2) + 20 / (17 * ((Real.sqrt 3 + 1) / 2) ^ 2) := by
        unfold fourAgentFn; rw [h0, mul_zero, div_zero, add_zero]
      have hk_pos : 0 < (Real.sqrt 3 + 1) / 2 := by positivity
      have h1 : (0.7 : ℝ) < 1 / ((Real.sqrt 3 + 1) / 2) := by
        rw [lt_div_iff₀ hk_pos]; linarith
      have h2 : (0.5 : ℝ) < 20 / (17 * ((Real.sqrt 3 + 1) / 2) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), hs3_hi]
      have := fourAgentConst_spec
      rw [heq] at this
      linarith
    · by_cases hc0 : fourAgentConst = 0
      · have := fourAgentConst_spec; rw [hc0] at this; simp [fourAgentFn] at this
      · linarith [fourAgentFn_neg_of_lt hc0 hlt, fourAgentConst_spec]
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith [fourAgentFn_eval_bounds.1, heq ▸ fourAgentConst_spec]
    · have hanti := fourAgentFn_strictAntiOn hc_gt_k hk_lt hlt
      linarith [fourAgentFn_eval_bounds.1, fourAgentConst_spec]
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · linarith [fourAgentFn_eval_bounds.2, heq.symm ▸ fourAgentConst_spec]
    · have hanti := fourAgentFn_strictAntiOn (by linarith : (Real.sqrt 3 + 1) / 2 < 2.5405)
        hc_gt_k hlt
      linarith [fourAgentFn_eval_bounds.2, fourAgentConst_spec]

/-- **Theorem `thm:4agents` (`bestApprox` form)**: for every 4-agent entitlement vector `w`,
`bestApprox w ≤ fourAgentConst`. -/
theorem bestApprox_four_le (w : Entitlements 4) : bestApprox w ≤ fourAgentConst := by
  obtain ⟨σ, hsort⟩ := exists_perm_isSorted w
  rw [← bestApprox_relabel w σ]
  set w' : Entitlements 4 := w.relabel σ
  have hw01 : w'.val 0 ≤ w'.val 1 := Entitlements.isSorted_iff.1 hsort (by decide)
  have hw12 : w'.val 1 ≤ w'.val 2 := Entitlements.isSorted_iff.1 hsort (by decide)
  have hw23 : w'.val 2 ≤ w'.val 3 := Entitlements.isSorted_iff.1 hsort (by decide)
  have hw0_pos : 0 < w'.val 0 := w'.pos 0
  have hw1_pos : 0 < w'.val 1 := w'.pos 1
  have hw2_pos : 0 < w'.val 2 := w'.pos 2
  have hw3_pos : 0 < w'.val 3 := w'.pos 3
  have hwsum : w'.val 0 + w'.val 1 + w'.val 2 + w'.val 3 = 1 := by
    have := w'.sum_eq_one
    rw [Fin.sum_univ_four] at this
    linarith
  set k : ℝ := (Real.sqrt 3 + 1) / 2
  set c : ℝ := fourAgentConst
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.7321 : ℝ) := by
    have : Real.sqrt 3 ^ 2 < (1.7321 : ℝ) ^ 2 := by rw [hsq3]; norm_num
    nlinarith
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hc_lo : (2.5404 : ℝ) < c := fourAgentConst_bounds.1
  have hc_pos : 0 < c := by linarith
  -- Bound 1 (Eq. `eq:assum1`): `bestApprox w' ≤ 1 / w_3`.
  have hbound1 : bestApprox w' ≤ 1 / w'.val 3 := by
    let grp : Fin 1 → Finset (Fin 4) := fun _ ↦ Finset.univ
    let rep : Fin 1 → Fin 4 := fun _ ↦ 3
    have hdisj : ∀ a b : Fin 1, a ≠ b → Disjoint (grp a) (grp b) := fun a b hab ↦
      (hab (Subsingleton.elim a b)).elim
    have hcover : Finset.univ.biUnion grp = Finset.univ := by decide
    have hrep_inj : Function.Injective rep := fun a b _ ↦ Subsingleton.elim a b
    have hgrp : ∀ i : Fin 1, ∑ j ∈ grp i, w'.val j ≤ (1 / w'.val 3) * w'.val (rep i) := by
      intro i
      simp only [grp, rep, w'.sum_eq_one]
      rw [one_div_mul_cancel hw3_pos.ne']
    have hred := lemma_group_reduction w' (by decide) grp hdisj hcover rep hrep_inj hgrp
    rw [bestApprox_one, mul_one] at hred
    exact hred
  -- Bound 2 (Eq. `eq:assum2`): partition `{0, 2}, {1, 3}` with reps `2, 3`.
  set M : ℝ := max ((w'.val 0 + w'.val 2) / w'.val 2) ((w'.val 1 + w'.val 3) / w'.val 3)
  have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hbound2_core :
      let rep : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 2 else 3
      bestApprox w' ≤ M * bestApprox (representativeEntitlements w' (by decide) rep) := by
    intro rep
    let grp : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 2} else {1, 3}
    have hdisj : ∀ a b : Fin 2, a ≠ b → Disjoint (grp a) (grp b) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · decide
      · decide
      · exact (hab rfl).elim
    have hcover : Finset.univ.biUnion grp = Finset.univ := by decide
    have hrep_inj : Function.Injective rep := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | rfl | (simp [rep] at hab)
    have hgrp : ∀ i : Fin 2, ∑ j ∈ grp i, w'.val j ≤ M * w'.val (rep i) := by
      intro i
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [grp, rep, ↓reduceIte]
        rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
        have h1 : (w'.val 0 + w'.val 2) / w'.val 2 ≤ M := le_max_left _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hw2_pos.le
        rwa [div_mul_cancel₀ _ hw2_pos.ne'] at h2
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [grp, rep, h10, ↓reduceIte]
        rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
        have h1 : (w'.val 1 + w'.val 3) / w'.val 3 ≤ M := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 hw3_pos.le
        rwa [div_mul_cancel₀ _ hw3_pos.ne'] at h2
    exact lemma_group_reduction w' (by decide) grp hdisj hcover rep hrep_inj hgrp
  have hbound2_k : bestApprox w' ≤ M * k := by
    let rep : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 2 else 3
    have h1 : bestApprox w' ≤ M * bestApprox (representativeEntitlements w' (by decide) rep) :=
      hbound2_core
    exact h1.trans (mul_le_mul_of_nonneg_left (bestApprox_two_weighted_le _) hM_nn)
  have hbound2_sym : bestApprox w' ≤ M * (w'.val 3 / w'.val 2) := by
    let rep : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 2 else 3
    let w₂ : Entitlements 2 := representativeEntitlements w' (by decide) rep
    have h1 : bestApprox w' ≤ M * bestApprox w₂ := hbound2_core
    have hw₂_sort : w₂.IsSorted := Entitlements.isSorted_iff.2 fun a b hab ↦ by
      rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
        rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · exact le_rfl
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [w₂, representativeEntitlements_val, rep, ↓reduceIte, h10]
        exact mul_le_mul_of_nonneg_left hw23
          (inv_nonneg.2 (Finset.sum_nonneg fun j _ ↦ (w'.pos (rep j)).le))
      · exact absurd hab (by decide)
      · exact le_rfl
    have h2 : bestApprox w₂ ≤ w'.val 3 / w'.val 2 := by
      have hs := lemma_symmetric_reduction w₂
      rw [bestApprox_two_uniform, mul_one,
        w₂.maxVal_eq_last_of_sorted hw₂_sort, w₂.minVal_eq_zero_of_sorted hw₂_sort] at hs
      have hdiv : w₂.val 1 / w₂.val 0 = w'.val 3 / w'.val 2 := by
        simpa [w₂, rep] using representativeEntitlements_div w' (by decide) rep 1 0
      simpa [hdiv] using hs
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_nn)
  -- Bound 3 (Eq. `eq:assum3`): `bestApprox w' ≤ (w_3 / w_0) * (20 / 17)`.
  have hbound3 : bestApprox w' ≤ w'.val 3 / w'.val 0 * (20 / 17) := by
    have hred := lemma_symmetric_reduction w'
    have hmax : w'.maxVal = w'.val 3 := w'.maxVal_eq_last_of_sorted hsort
    have hmin : w'.minVal = w'.val 0 := w'.minVal_eq_zero_of_sorted hsort
    rw [hmax, hmin] at hred
    exact hred.trans (mul_le_mul_of_nonneg_left bestApprox_four_uniform_le (by positivity))
  -- Split on `w_0 / w_2 ≥ w_1 / w_3` (Case 1) vs `w_0 / w_2 < w_1 / w_3` (Case 2)!
  by_cases hcase1 : w'.val 1 / w'.val 3 ≤ w'.val 0 / w'.val 2
  · -- **Case 1**: `M = (w_0 + w_2) / w_2`.
    have hMeq : M = (w'.val 0 + w'.val 2) / w'.val 2 := by
      refine max_eq_left ?_
      have h1 : (w'.val 1 + w'.val 3) / w'.val 3 = w'.val 1 / w'.val 3 + 1 := by
        field_simp
      have h2 : (w'.val 0 + w'.val 2) / w'.val 2 = w'.val 0 / w'.val 2 + 1 := by
        field_simp
      linarith
    by_contra hgt
    push Not at hgt
    -- (1) `w_3 < 1 / c` (Eq. `case1eq1`).
    have hw3_lt : w'.val 3 < 1 / c := by
      have h1 : c < 1 / w'.val 3 := lt_of_lt_of_le hgt hbound1
      rw [lt_div_iff₀ hc_pos]
      rw [lt_div_iff₀ hw3_pos] at h1
      linarith
    -- (2) `w_0 < 20 / (17 * c²)` (Eq. `case1eq2`).
    have hw0_lt : w'.val 0 < 20 / (17 * c ^ 2) := by
      have h1 : c < w'.val 3 / w'.val 0 * (20 / 17) := lt_of_lt_of_le hgt hbound3
      have h2 : c * w'.val 0 < (20 / 17) * w'.val 3 := by
        have := mul_lt_mul_of_pos_right h1 hw0_pos
        have hsimp : w'.val 3 / w'.val 0 * (20 / 17) * w'.val 0 = (20 / 17) * w'.val 3 := by
          field_simp
        linarith
      have h3 : c * w'.val 0 < (20 / 17) * (1 / c) := by linarith
      rw [lt_div_iff₀ (by positivity)]
      have h4 : 17 * c * (c * w'.val 0) < 17 * c * ((20 / 17) * (1 / c)) :=
        mul_lt_mul_of_pos_left h3 (by positivity)
      have h5 : 17 * c * ((20 / 17) * (1 / c)) = 20 := by field_simp
      linarith
    -- (3) `w_2 < 20 / (17 * c² * (2 * c / (√3 + 1) - 1))` (Eq. `case1eq3`).
    have hden_pos : 0 < 2 * c / (Real.sqrt 3 + 1) - 1 := by
      have h1 : Real.sqrt 3 + 1 < 2 * c := by linarith
      have h2 : 1 < 2 * c / (Real.sqrt 3 + 1) := (one_lt_div (by positivity)).2 h1
      linarith
    have hw2_lt : w'.val 2 < 20 / (17 * c ^ 2 * (2 * c / (Real.sqrt 3 + 1) - 1)) := by
      have h1 : c < (w'.val 0 + w'.val 2) / w'.val 2 * k := by
        rw [hMeq] at hbound2_k
        exact lt_of_lt_of_le hgt hbound2_k
      have h2 : c / k - 1 < w'.val 0 / w'.val 2 := by
        have ha : c / k < (w'.val 0 + w'.val 2) / w'.val 2 := (div_lt_iff₀ hk_pos).2 h1
        have hb : (w'.val 0 + w'.val 2) / w'.val 2 = w'.val 0 / w'.val 2 + 1 := by field_simp
        linarith
      have hck : c / k = 2 * c / (Real.sqrt 3 + 1) := by dsimp [k]; field_simp
      rw [hck] at h2
      have h3 : w'.val 2 * (2 * c / (Real.sqrt 3 + 1) - 1) < w'.val 0 := by
        have := mul_lt_mul_of_pos_left h2 hw2_pos
        have hsimp : w'.val 2 * (w'.val 0 / w'.val 2) = w'.val 0 := mul_div_cancel₀ _ hw2_pos.ne'
        linarith
      have h4 : w'.val 2 * (2 * c / (Real.sqrt 3 + 1) - 1) < 20 / (17 * c ^ 2) :=
        lt_trans h3 hw0_lt
      rw [lt_div_iff₀ (by positivity)]
      have h5 := mul_lt_mul_of_pos_left h4 (show (0 : ℝ) < 17 * c ^ 2 by positivity)
      have h6 : 17 * c ^ 2 * (20 / (17 * c ^ 2)) = 20 := by field_simp
      linarith
    -- Sum `1 = w_0 + w_1 + w_2 + w_3 ≤ w_0 + 2 * w_2 + w_3 < fourAgentFn c = 1`!
    have hfn_gt : 1 < fourAgentFn c := by
      unfold fourAgentFn
      have h2w2 : 2 * w'.val 2 < 40 / (17 * c ^ 2 * (2 * c / (Real.sqrt 3 + 1) - 1)) := by
        have : (40 : ℝ) / (17 * c ^ 2 * (2 * c / (Real.sqrt 3 + 1) - 1)) =
            2 * (20 / (17 * c ^ 2 * (2 * c / (Real.sqrt 3 + 1) - 1))) := by ring
        linarith
      linarith
    have heq : fourAgentFn c = 1 := fourAgentConst_spec
    linarith
  · -- **Case 2**: `w_0 / w_2 < w_1 / w_3` → `M = (w_1 + w_3) / w_3`, and `bestApprox w' ≤ 2.5 < c`!
    push Not at hcase1
    have hMeq : M = (w'.val 1 + w'.val 3) / w'.val 3 := by
      refine max_eq_right ?_
      have h1 : (w'.val 0 + w'.val 2) / w'.val 2 = w'.val 0 / w'.val 2 + 1 := by field_simp
      have h2 : (w'.val 1 + w'.val 3) / w'.val 3 = w'.val 1 / w'.val 3 + 1 := by field_simp
      linarith
    have hle25 : bestApprox w' ≤ 2.5 := by
      by_contra hgt25
      push Not at hgt25
      -- From Eq. `eq:assum22.2`: `w_1 / w_3 > 2.5 / k - 1 > 0.83`.
      have h1 : (2.5 : ℝ) < (w'.val 1 + w'.val 3) / w'.val 3 * k := by
        rw [hMeq] at hbound2_k
        exact lt_of_lt_of_le hgt25 hbound2_k
      have hratio_gt : (0.83 : ℝ) < w'.val 1 / w'.val 3 := by
        have hk_lt : k < 1.36605 := by dsimp [k]; linarith
        have ha : (1.83 : ℝ) * k < 2.5 := by nlinarith
        have hb : (1.83 : ℝ) * k < (w'.val 1 / w'.val 3 + 1) * k := by
          have hc : (w'.val 1 + w'.val 3) / w'.val 3 = w'.val 1 / w'.val 3 + 1 := by field_simp
          rw [hc] at h1
          linarith
        have hc : (1.83 : ℝ) < w'.val 1 / w'.val 3 + 1 := lt_of_mul_lt_mul_right hb hk_pos.le
        linarith
      -- From Eq. `eq:assum22.1`: `bestApprox w' ≤ (w_1 + w_3) / w_2 ≤ 1 + w_3 / w_1 < 2.3 < 2.5`!
      have h2 : bestApprox w' ≤ (w'.val 1 + w'.val 3) / w'.val 1 := by
        rw [hMeq] at hbound2_sym
        have hsimp : (w'.val 1 + w'.val 3) / w'.val 3 * (w'.val 3 / w'.val 2) =
            (w'.val 1 + w'.val 3) / w'.val 2 := by field_simp
        rw [hsimp] at hbound2_sym
        exact hbound2_sym.trans (div_le_div_of_nonneg_left (by positivity) hw1_pos hw12)
      have h3 : (w'.val 1 + w'.val 3) / w'.val 1 < 2.5 := by
        rw [div_lt_iff₀ hw1_pos]
        have h4 : (0.83 : ℝ) * w'.val 3 < w'.val 1 := (lt_div_iff₀ hw3_pos).1 hratio_gt
        linarith
      linarith
    linarith

/-- **Theorem `thm:4agents`** (`arXiv:2510.10698`): for `4` agents with any entitlements `w`, every
asymmetric chore division instance admits a `fourAgentConst`-`WMMS` (`≈ 2.5404`-`WMMS`)
assignment. -/
theorem theorem_four_agents {m : ℕ} (w : Entitlements 4) (V : AdditiveValuation 4 m ℝ) :
    ∃ A : BundleAllocation 4 m, IsAlphaWMMS w V fourAgentConst A := by
  obtain ⟨A, hA⟩ := exists_bestApprox_wmms w V
  exact ⟨A, isAlphaWMMS_iff.2 ⟨hA.isComplete, fun i ↦ (hA.cost_le i).trans
    (mul_le_mul_of_nonneg_right (bestApprox_four_le w) (wmms_nonneg w V i))⟩⟩

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-uniform 3-agent entitlement vector `(1/6, 1/3, 1/2)` witnessing all 3-agent theorems and
reduction lemmas on non-degenerate asymmetric inputs. -/
noncomputable def sampleEntitlements3 : Entitlements 3 where
  val := ![1 / 6, 1 / 3, 1 / 2]
  pos i := by fin_cases i <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_three]; norm_num

/-- Non-uniform 4-agent entitlement vector `(1/10, 1/5, 3/10, 2/5)` witnessing all 4-agent
theorems on non-degenerate asymmetric inputs. -/
noncomputable def sampleEntitlements4 : Entitlements 4 where
  val := ![1 / 10, 1 / 5, 3 / 10, 2 / 5]
  pos i := by fin_cases i <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_four]; norm_num

/-- Non-constant heterogeneous 4-agent, 5-chore additive cost profile. -/
def sampleValuation4 : AdditiveValuation 4 5 ℝ where
  weight i g := (i.val + 1 : ℝ) * (g.val + 1 : ℝ)
  weight_nonneg i g := by positivity

/-- Joint non-vacuity witness confirming `theorem_main`, `theorem_three_agents`,
`theorem_four_agents`, `lemma_group_reduction`, and `lemma_symmetric_reduction` apply to concrete
non-uniform asymmetric chore division instances. -/
theorem nonvacuity_main_results :
    (∃ A : BundleAllocation 4 5, IsAlphaWMMS sampleEntitlements4 sampleValuation4 20 A) ∧
    (∃ A : BundleAllocation 4 5,
      IsAlphaWMMS sampleEntitlements4 sampleValuation4 fourAgentConst A) ∧
    bestApprox sampleEntitlements3 ≤ threeAgentConst ∧
    bestApprox sampleEntitlements4 ≤ fourAgentConst :=
  ⟨theorem_main sampleEntitlements4 sampleValuation4,
    theorem_four_agents sampleEntitlements4 sampleValuation4,
    bestApprox_three_le sampleEntitlements3,
    bestApprox_four_le sampleEntitlements4⟩

end Papers.arxiv_2510_10698
