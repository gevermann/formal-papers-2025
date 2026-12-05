module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kasper Green Larsen,
   Sudarshan Shyam, "A new lower bound for multi-color discrepancy with applications to fair
   division", arXiv:2502.10516, https://arxiv.org/abs/2502.10516. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10516.Defs
public import Papers.arxiv_2502_10516.EnvyFree
public import Papers.arxiv_2502_10516.ReverseChernoff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Group Proportionality (`PROPd`)

This module formalizes Sections 4.2 and 4.3 (`Proof of Theorem thm:prop` and
`Proof of Theorem thm:propnew`, `main.tex:445-451, 541-748`) of
Caragiannis–Larsen–Shyam (`arXiv:2502.10516`).

## Main definitions

- `Papers.arxiv_2502_10516.IsPROPBalancedAlloc`, `propAgentEvent`: balanced allocation class
  `𝒜` (`|A_h| ≥ m / k - d`) and proportionality event `ℰ_i(A)` (`main.tex:544-553, 639-644`).
- `Papers.arxiv_2502_10516.propNumItems`, `propThreshold`: parameters for Theorem 4
  (`main.tex:542`).
- `Papers.arxiv_2502_10516.groupMin`, `propnewNumItems`, `propnewThreshold`, `propnewZeta`:
  minimum group size `min(n₁, ..., nₖ)`, parameters, and excess coordinates `ζ_h` for Theorem 5
  (`main.tex:637-654`).

## Main results

- `Papers.arxiv_2502_10516.prop_reverseChernoff_params`: Claim (`main.tex:583-589`).
- `Papers.arxiv_2502_10516.prop_event_prob_le`, `prop_event_prob_lt`: Lemma 5
  (`lem:prop-bound`, `main.tex:555-628`).
- `Papers.arxiv_2502_10516.thm_prop`, `prop_lower_bound`: Theorem 4 (`thm:prop`,
  `main.tex:445-447`).
- `Papers.arxiv_2502_10516.propnew_reverseChernoff_params`: Claim (`main.tex:681-697`).
- `Papers.arxiv_2502_10516.propnew_event_prob_lt`: Lemma 6 (`lem:propnew-bound`,
  `main.tex:657-726`).
- `Papers.arxiv_2502_10516.convexOn_exp_neg_mul_three_add_sq`: convexity of
  `z ↦ exp (-c (3 + z)²)` on `[0, ∞)` for `c ≥ 1 / 18` (`main.tex:738-741`).
- `Papers.arxiv_2502_10516.thm_propnew`, `propnew_lower_bound`: Theorem 5 (`thm:propnew`,
  `main.tex:449-451`).
-/

public section

namespace Papers.arxiv_2502_10516

open Cslib.GameTheory.FairDivision.Indivisible
open scoped ENNReal

/-! ### Shared proportionality definitions and helpers -/

/-- Class `𝒜` of complete `k`-allocations satisfying `|A_h| ≥ m / k - d` for every `h : Fin k`
(`main.tex:544-547, 639`). -/
def IsPROPBalancedAlloc {m k : ℕ} (d : ℝ) (A : BundleAllocation k m) : Prop :=
  A.IsComplete ∧ ∀ h : Fin k, (m : ℝ) / (k : ℝ) - d ≤ ((A.bundle h).card : ℝ)

/-- Any `PROP d` allocation for `groupRandomVal hsurj ω` belongs to `𝒜` (`main.tex:548`). -/
theorem isPROPBalancedAlloc_of_isPROP {n m k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) (ω : (i : followers hsurj) → Fin m → Bool)
    {d : ℝ} {A : BundleAllocation k m} (hP : IsPROP d g (groupRandomVal hsurj ω) A) :
    IsPROPBalancedAlloc d A := by
  refine ⟨hP.isComplete, fun h ↦ ?_⟩
  obtain ⟨B, -, hBcard, hBval⟩ := hP.exists_add (pickLeader hsurj h)
  rw [group_pickLeader hsurj, groupRandomVal_leader_bundleVal, groupRandomVal_leader_bundleVal,
    groupRandomVal_leader_bundleVal, Finset.card_univ, Fintype.card_fin] at hBval
  have : (1 / (k : ℝ)) * (m : ℝ) = (m : ℝ) / (k : ℝ) := by ring
  linarith

/-- Upper bound `|A_h| ≤ m / k + (k - 1) d` for any `A ∈ 𝒜` (`main.tex:565`). -/
theorem IsPROPBalancedAlloc.card_le_upper {m k : ℕ} (hk : 0 < k) {d : ℝ}
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc d A) (h : Fin k) :
    ((A.bundle h).card : ℝ) ≤ (m : ℝ) / (k : ℝ) + ((k : ℝ) - 1) * d := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum : ∑ c : Fin k, ((A.bundle c).card : ℝ) = (m : ℝ) := by
    rw [← Nat.cast_sum, sum_card_bundle_of_isComplete hbal.1]
  have herase : ((A.bundle h).card : ℝ) + ∑ c ∈ Finset.univ.erase h, ((A.bundle c).card : ℝ) =
      (m : ℝ) := by
    rw [Finset.add_sum_erase Finset.univ (fun c : Fin k ↦ ((A.bundle c).card : ℝ))
      (Finset.mem_univ h), hsum]
  have hlo : ∑ c ∈ Finset.univ.erase h, ((m : ℝ) / (k : ℝ) - d) ≤
      ∑ c ∈ Finset.univ.erase h, ((A.bundle c).card : ℝ) :=
    Finset.sum_le_sum fun c _ ↦ hbal.2 c
  have hcard_erase : ((Finset.univ.erase h).card : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ, Fintype.card_fin]
    simpa using Nat.cast_sub (R := ℝ) hk
  rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hlo
  have hprod : ((k : ℝ) - 1) * ((m : ℝ) / (k : ℝ)) = (m : ℝ) - (m : ℝ) / (k : ℝ) := by
    field_simp
  nlinarith

/-- Single-agent proportionality event `ℰ_i(A)` (`main.tex:552, 643`):
`v_i(A_{g(i)}) ≥ (1 / k) * ∑_{h ∈ [k]} v_i(A_h) - d`. -/
def propAgentEvent {m k : ℕ} (d : ℝ) (A : BundleAllocation k m) (gi : Fin k) :
    Set (Fin m → Bool) :=
  {row | (1 / (k : ℝ)) * (∑ h : Fin k, (countTrue (A.bundle h) row : ℝ)) - d ≤
    (countTrue (A.bundle gi) row : ℝ)}

private lemma sum_countTrue_eq_add_compl {m k : ℕ} {A : BundleAllocation k m} (hA : A.IsComplete)
    (gi : Fin k) (row : Fin m → Bool) :
    ∑ h : Fin k, (countTrue (A.bundle h) row : ℝ) =
      (countTrue (A.bundle gi) row : ℝ) +
        (countTrue (Finset.univ \ A.bundle gi) row : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) A.bundle :=
    fun a _ b _ hab ↦ A.pairwiseDisjoint hab
  have huniv : Finset.univ.biUnion A.bundle = (Finset.univ : Finset (Fin m)) :=
    (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ).mp hA
  have htot : ∑ h : Fin k, countTrue (A.bundle h) row = countTrue Finset.univ row := by
    rw [← countTrue_biUnion Finset.univ A.bundle hdisj row, huniv]
  have hsplit : countTrue Finset.univ row =
      countTrue (A.bundle gi) row + countTrue (Finset.univ \ A.bundle gi) row := by
    have hdisj2 : Disjoint (A.bundle gi) (Finset.univ \ A.bundle gi) :=
      Finset.disjoint_sdiff
    have hun : A.bundle gi ∪ (Finset.univ \ A.bundle gi) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    calc countTrue Finset.univ row
        = countTrue (A.bundle gi ∪ (Finset.univ \ A.bundle gi)) row := by rw [hun]
      _ = (Finset.filter (fun j ↦ row j = true) (A.bundle gi) ∪
            Finset.filter (fun j ↦ row j = true) (Finset.univ \ A.bundle gi)).card := by
          rw [countTrue_eq_card_filter, Finset.filter_union]
      _ = countTrue (A.bundle gi) row + countTrue (Finset.univ \ A.bundle gi) row := by
          rw [countTrue_eq_card_filter, countTrue_eq_card_filter]
          exact Finset.card_union_of_disjoint
            (hdisj2.mono (Finset.filter_subset (fun j ↦ row j = true) _)
              (Finset.filter_subset (fun j ↦ row j = true) _))
  rw [← Nat.cast_sum, htot, hsplit, Nat.cast_add]

private lemma card_sdiff_bundle {m k : ℕ} (A : BundleAllocation k m) (gi : Fin k) :
    ((Finset.univ \ A.bundle gi).card : ℝ) = (m : ℝ) - ((A.bundle gi).card : ℝ) := by
  have hle : (A.bundle gi).card ≤ m := by
    calc (A.bundle gi).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hle]

private lemma prop_implies_follower_event {n m k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) (ω : (i : followers hsurj) → Fin m → Bool)
    {d : ℝ} {A : BundleAllocation k m} (hP : IsPROP d g (groupRandomVal hsurj ω) A)
    (i : followers hsurj) :
    ω i ∈ propAgentEvent d A (g i.1) := by
  simp only [propAgentEvent, Set.mem_ofPred_eq]
  obtain ⟨B, -, hBcard, hBval⟩ := hP.exists_add i.1
  have hB_le : (groupRandomVal hsurj ω).bundleVal i.1 B ≤ (B.card : ℝ) :=
    bundleVal_le_card_of_le_one (groupRandomVal_weight_le_one hsurj ω) i.1 B
  rw [groupRandomVal_follower_bundleVal hsurj ω i Finset.univ,
    groupRandomVal_follower_bundleVal hsurj ω i (A.bundle (g i.1))] at hBval
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) A.bundle :=
    fun a _ b _ hab ↦ A.pairwiseDisjoint hab
  have huniv : Finset.univ.biUnion A.bundle = (Finset.univ : Finset (Fin m)) :=
    (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ).mp hP.isComplete
  have htot : ∑ h : Fin k, (countTrue (A.bundle h) (ω i) : ℝ) =
      (countTrue Finset.univ (ω i) : ℝ) := by
    rw [← Nat.cast_sum, ← countTrue_biUnion Finset.univ A.bundle hdisj (ω i), huniv]
  rw [htot]
  linarith

private lemma card_filter_sub_eq_countTrue {m : ℕ} (S : Finset (Fin m)) (row : Fin m → Bool) :
    (Finset.univ.filter fun j : S ↦ row j.1 = true).card = countTrue S row := by
  rw [countTrue_eq_card_filter]
  refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
  · intro j hj; exact Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
  · intro j hj
    exact ⟨⟨j, (Finset.mem_filter.mp hj).1⟩, by simp [(Finset.mem_filter.mp hj).2], rfl⟩

private lemma log_ge_half_of_two_le {k : ℕ} (hk2 : 2 ≤ k) : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hle : Real.exp (1 / 2) ≤ (2 : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  rw [Real.le_log_iff_exp_le hkpos]
  linarith

/-! ### Section 4.2: Proof of Theorem 4 (`thm:prop`, `main.tex:541-634`) -/

/-- Number of items `m = ⌊(n - k) / (2 e^77 ln k)⌋` in the proof of Theorem 4 (`main.tex:542`). -/
noncomputable def propNumItems (n k : ℕ) : ℕ :=
  Nat.floor ((((n - k : ℕ) : ℝ)) / (2 * Real.exp 77 * Real.log (k : ℝ)))

/-- Target threshold `d = √(m / k³)` in the proof of Theorem 4 (`main.tex:542`). -/
noncomputable def propThreshold (m k : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) / ((k : ℝ) ^ 3))

/-- Claim (`main.tex:583-589`): for `k ≥ 2`, `m ≥ 81 k`, `A ∈ 𝒜`, and `d = √(m / k³)`,
setting `t = |A_{g(i)}|` and `ε = 4 k d / t` satisfies `0 < ε`, `ε ≤ 1 / 2`, and
`6 ≤ ε² t`. -/
theorem prop_reverseChernoff_params {m k : ℕ} (hk2 : 2 ≤ k) (hm81 : 81 * k ≤ m)
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc (propThreshold m k) A) (gi : Fin k) :
    let d := propThreshold m k
    let t := (A.bundle gi).card
    let ε := 4 * (k : ℝ) * d / (t : ℝ)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 6 ≤ ε ^ 2 * (t : ℝ) := by
  intro d t ε
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hm81_r : 81 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm81
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hdsq : d ^ 2 = (m : ℝ) / ((k : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
  have hm_ge_9k2d : 9 * (k : ℝ) ^ 2 * d ≤ (m : ℝ) := by
    have hsq : (9 * (k : ℝ) ^ 2 * d) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have h1 : (9 * (k : ℝ) ^ 2 * d) ^ 2 = 81 * (k : ℝ) ^ 4 * d ^ 2 := by ring
      rw [h1, hdsq]
      have h2 : 81 * (k : ℝ) ^ 4 * ((m : ℝ) / (k : ℝ) ^ 3) = 81 * (k : ℝ) * (m : ℝ) := by
        field_simp
      rw [h2]; nlinarith
    nlinarith
  have hmk_ge : 9 * (k : ℝ) * d ≤ (m : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hkpos]; nlinarith
  have ht_lo : (m : ℝ) / (k : ℝ) - d ≤ (t : ℝ) := hbal.2 gi
  have ht_ge_8kd : 8 * (k : ℝ) * d ≤ (t : ℝ) := by nlinarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by nlinarith
  have hε0 : 0 < ε := div_pos (by positivity) ht_pos
  have hε1 : ε ≤ 1 / 2 := by
    change 4 * (k : ℝ) * d / (t : ℝ) ≤ 1 / 2
    rw [div_le_iff₀ ht_pos]; linarith
  have ht_hi : (t : ℝ) ≤ (m : ℝ) / (k : ℝ) + ((k : ℝ) - 1) * d := hbal.card_le_upper hk_pos gi
  have ht_le_10 : (t : ℝ) ≤ 10 * (m : ℝ) / (9 * (k : ℝ)) := by
    have hkd : (k : ℝ) * d ≤ (m : ℝ) / (9 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : (m : ℝ) / (k : ℝ) + (m : ℝ) / (9 * (k : ℝ)) = 10 * (m : ℝ) / (9 * (k : ℝ)) := by
      field_simp; ring
    linarith
  have hεt : 6 ≤ ε ^ 2 * (t : ℝ) := by
    have hsimp : ε ^ 2 * (t : ℝ) = 16 * (m : ℝ) / ((k : ℝ) * (t : ℝ)) := by
      have h1 : ε ^ 2 * (t : ℝ) = 16 * (k : ℝ) ^ 2 * d ^ 2 / (t : ℝ) := by
        simp only [ε]; field_simp; ring
      rw [h1, hdsq]; field_simp
    rw [hsimp, le_div_iff₀ (by positivity)]
    have hkt : (k : ℝ) * (t : ℝ) ≤ 10 * (m : ℝ) / 9 := by
      have := mul_le_mul_of_nonneg_left ht_le_10 hkpos.le
      have hcancel : (k : ℝ) * (10 * (m : ℝ) / (9 * (k : ℝ))) = 10 * (m : ℝ) / 9 := by field_simp
      linarith
    linarith
  exact ⟨hε0, hε1, hεt⟩

/-- Strict form of Lemma 5 (`lem:prop-bound`, `main.tex:555-628`):
for `k ≥ 2`, `m ≥ 81 k`, `A ∈ 𝒜`, `d = √(m / k³)`, and any group `gi : Fin k`,
`Pr[ℰ_i(A)] < exp (-(1 / 2) * exp (-77))`. -/
theorem prop_event_prob_lt {m k : ℕ} (hk2 : 2 ≤ k) (hm81 : 81 * k ≤ m)
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc (propThreshold m k) A) (gi : Fin k) :
    uniformProb (propAgentEvent (propThreshold m k) A gi) <
      Real.exp (-(1 / 2) * Real.exp (-77)) := by
  set d := propThreshold m k
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hm81_r : 81 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm81
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hdsq : d ^ 2 = (m : ℝ) / ((k : ℝ) ^ 3) := Real.sq_sqrt (by positivity)
  have hm_ge_9k2d : 9 * (k : ℝ) ^ 2 * d ≤ (m : ℝ) := by
    have hsq : (9 * (k : ℝ) ^ 2 * d) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have h1 : (9 * (k : ℝ) ^ 2 * d) ^ 2 = 81 * (k : ℝ) ^ 4 * d ^ 2 := by ring
      rw [h1, hdsq]
      have h2 : 81 * (k : ℝ) ^ 4 * ((m : ℝ) / (k : ℝ) ^ 3) = 81 * (k : ℝ) * (m : ℝ) := by
        field_simp
      rw [h2]; nlinarith
    nlinarith
  set S₁ : Finset (Fin m) := A.bundle gi
  set S₂ : Finset (Fin m) := Finset.univ \ A.bundle gi
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  let E₁ : Set ((j : S₁) → Bool) :=
    {f | ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤
      (S₁.card : ℝ) / 2 - 2 * (k : ℝ) * d}
  let E₂ : Set ((j : S₂) → Bool) :=
    {f | (S₂.card : ℝ) / 2 ≤ ((Finset.univ.filter fun j : S₂ ↦ f j = true).card : ℝ)}
  -- Step 1: Lower bound `uniformProb E₁ > exp (-77)` via Reverse Chernoff
  have hE1_gt : Real.exp (-77) < uniformProb E₁ := by
    set t := S₁.card
    set ε := 4 * (k : ℝ) * d / (t : ℝ)
    obtain ⟨hε0, hε1, hεt⟩ := prop_reverseChernoff_params hk2 hm81 hbal gi
    have ht_lo : (m : ℝ) / (k : ℝ) - d ≤ (t : ℝ) := hbal.2 gi
    have ht_ge_17 : 17 * (m : ℝ) / (18 * (k : ℝ)) ≤ (t : ℝ) := by
      have hd_le : d ≤ (m : ℝ) / (18 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 18 * (k : ℝ) ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
        nlinarith
      have : (m : ℝ) / (k : ℝ) - (m : ℝ) / (18 * (k : ℝ)) = 17 * (m : ℝ) / (18 * (k : ℝ)) := by
        field_simp; ring
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : (0 : ℝ) < 17 * (m : ℝ) / (18 * (k : ℝ)) := by positivity
      linarith
    have hE1_eq : E₁ = {f : (j : S₁) → Bool |
        ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} := by
      ext f
      simp only [E₁, Set.mem_ofPred_eq]
      have h1 : (t : ℝ) / 2 * (1 - ε) = (t : ℝ) / 2 - 2 * (k : ℝ) * d := by
        simp only [ε]; field_simp; ring
      rw [h1]
    have hrc : Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤ uniformProb E₁ := by
      have hprob := uniformProb_sub_countTrue_eq_binomial S₁
        {c : ℕ | (c : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)}
      simp only [Set.mem_ofPred_eq] at hprob
      rw [hE1_eq, hprob]
      exact reverseChernoff_le hε0 hε1 hεt
    have hexp_lt : 9 * ε ^ 2 * (t : ℝ) / 2 < 77 := by
      have hsimp : 9 * ε ^ 2 * (t : ℝ) / 2 = 72 * (m : ℝ) / ((k : ℝ) * (t : ℝ)) := by
        have h1 : 9 * ε ^ 2 * (t : ℝ) / 2 = 72 * (k : ℝ) ^ 2 * d ^ 2 / (t : ℝ) := by
          simp only [ε]; field_simp; ring
        rw [h1, hdsq]; field_simp
      rw [hsimp, div_lt_iff₀ (by positivity)]
      have hkt : 17 * (m : ℝ) / 18 ≤ (k : ℝ) * (t : ℝ) := by
        have := mul_le_mul_of_nonneg_left ht_ge_17 hkpos.le
        have hcancel : (k : ℝ) * (17 * (m : ℝ) / (18 * (k : ℝ))) = 17 * (m : ℝ) / 18 := by
          field_simp
        linarith
      nlinarith
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_le hrc
  -- Step 2: Lower bound `uniformProb E₂ ≥ 1 / 2`
  have hE2_ge : (1 / 2 : ℝ) ≤ uniformProb E₂ := by
    rw [show uniformProb E₂ =
        (ProbabilityTheory.binomial S₂.card halfUnit).real {c : ℕ | (S₂.card : ℝ) / 2 ≤ (c : ℝ)}
        from uniformProb_sub_countTrue_eq_binomial S₂ {c : ℕ | (S₂.card : ℝ) / 2 ≤ (c : ℝ)}]
    exact binomial_half_ge_half S₂.card
  -- Step 3: `E₁ ∧ E₂` contradicts `propAgentEvent` (`main.tex:609-626`)
  let badBoth : Set (Fin m → Bool) :=
    {row | (fun j : S₁ ↦ row j.1) ∈ E₁ ∧ (fun j : S₂ ↦ row j.1) ∈ E₂}
  have hsub_compl : propAgentEvent d A gi ⊆ badBothᶜ := by
    intro row hrow hbad
    simp only [propAgentEvent, Set.mem_ofPred_eq] at hrow
    simp only [badBoth, E₁, E₂, Set.mem_ofPred_eq] at hbad
    rw [card_filter_sub_eq_countTrue S₁ row, card_filter_sub_eq_countTrue S₂ row] at hbad
    rw [sum_countTrue_eq_add_compl hbal.1 gi row] at hrow
    have hS2_card : (S₂.card : ℝ) = (m : ℝ) - (S₁.card : ℝ) := card_sdiff_bundle A gi
    rw [hS2_card] at hbad
    have ht_hi : (S₁.card : ℝ) ≤ (m : ℝ) / (k : ℝ) + ((k : ℝ) - 1) * d :=
      hbal.card_le_upper hk_pos gi
    have hdiff : (k : ℝ) * d <
        (countTrue S₂ row : ℝ) - ((k : ℝ) - 1) * (countTrue S₁ row : ℝ) := by
      have h1 : (m : ℝ) / 2 - (k : ℝ) * (S₁.card : ℝ) / 2 + 2 * (k : ℝ) * ((k : ℝ) - 1) * d ≤
          (countTrue S₂ row : ℝ) - ((k : ℝ) - 1) * (countTrue S₁ row : ℝ) := by
        nlinarith [hbad.1, hbad.2]
      have h2 : (k : ℝ) * (S₁.card : ℝ) ≤ (m : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * d := by
        have := mul_le_mul_of_nonneg_left ht_hi hkpos.le
        have hcancel : (k : ℝ) * ((m : ℝ) / (k : ℝ)) = (m : ℝ) := by field_simp
        linarith
      have h3 : (k : ℝ) * d < (3 / 2 : ℝ) * (k : ℝ) * ((k : ℝ) - 1) * d := by
        have hk_sub : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have hkd_pos : 0 < (k : ℝ) * d := mul_pos hkpos hd_pos
        nlinarith
      linarith
    have hrow_mul : (countTrue S₁ row : ℝ) + (countTrue S₂ row : ℝ) - (k : ℝ) * d ≤
        (k : ℝ) * (countTrue S₁ row : ℝ) := by
      have := mul_le_mul_of_nonneg_left hrow hkpos.le
      have hcancel : (k : ℝ) * ((1 / (k : ℝ)) *
          ((countTrue S₁ row : ℝ) + (countTrue S₂ row : ℝ))) =
          (countTrue S₁ row : ℝ) + (countTrue S₂ row : ℝ) := by field_simp
      linarith
    linarith
  have hboth_gt : (1 / 2 : ℝ) * Real.exp (-77) < uniformProb badBoth := by
    rw [uniformProb_disjoint_pair_inter S₁ S₂ hdisj E₁ E₂]
    have hexp_pos : (0 : ℝ) < Real.exp (-77) := Real.exp_pos _
    nlinarith
  calc uniformProb (propAgentEvent d A gi)
      ≤ uniformProb badBothᶜ := uniformProb_mono hsub_compl
    _ = 1 - uniformProb badBoth := uniformProb_compl badBoth
    _ < 1 - (1 / 2 : ℝ) * Real.exp (-77) := by linarith
    _ ≤ Real.exp (-(1 / 2) * Real.exp (-77)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.exp (-77))]

/-- Lemma 5 (`lem:prop-bound`, `main.tex:555-560`): for `k ≥ 2`, `m ≥ 81 k`, `A ∈ 𝒜`, and
`d = √(m / k³)`, `Pr[ℰ_i(A)] ≤ exp (-(1 / 2) * exp (-77))`. -/
theorem prop_event_prob_le {m k : ℕ} (hk2 : 2 ≤ k) (hm81 : 81 * k ≤ m)
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc (propThreshold m k) A) (gi : Fin k) :
    uniformProb (propAgentEvent (propThreshold m k) A gi) ≤
      Real.exp (-(1 / 2) * Real.exp (-77)) :=
  (prop_event_prob_lt hk2 hm81 hbal gi).le

/-- Exact probabilistic lower bound in Theorem 4 (`main.tex:445-447, 541-634`). -/
theorem exists_val_no_prop {k n : ℕ} (hk2 : 2 ≤ k)
    (hn : (k : ℝ) + 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ))
    (g : Fin n → Fin k) (hsurj : Function.Surjective g) :
    ∃ W : AdditiveValuation n (propNumItems n k) ℝ,
      ∀ A : BundleAllocation k (propNumItems n k),
        ¬ IsPROP (propThreshold (propNumItems n k) k) g W A := by
  classical
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hkn : k < n := by
    have hpos3 : 0 < 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hnk_pos : 0 < n - k := by omega
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  set m := propNumItems n k
  set d := propThreshold m k
  have hm81 : 81 * k ≤ m := by
    refine Nat.le_floor ?_
    have hden : (0 : ℝ) < 2 * Real.exp 77 * Real.log (k : ℝ) := by positivity
    rw [le_div_iff₀ hden, hnk_cast]
    push_cast
    nlinarith
  have hm_le : (m : ℝ) ≤ ((n - k : ℕ) : ℝ) / (2 * Real.exp 77 * Real.log (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have halloc_bound : ∀ A : BundleAllocation k m, A.IsComplete →
      uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
        IsPROP d g (groupRandomVal hsurj ω) A} < ((k : ℝ) ^ m)⁻¹ := by
    intro A _
    by_cases hbal : IsPROPBalancedAlloc d A
    · have hsub : {ω : (i : followers hsurj) → Fin m → Bool |
          IsPROP d g (groupRandomVal hsurj ω) A} ⊆
          {ω : (i : followers hsurj) → Fin m → Bool |
            ∀ i : followers hsurj, ω i ∈ propAgentEvent d A (g i.1)} :=
        fun ω hω ↦ prop_implies_follower_event hsurj ω (Set.mem_ofPred_eq.mp hω)
      have hpi : uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
            ∀ i : followers hsurj, ω i ∈ propAgentEvent d A (g i.1)} =
          ∏ i : followers hsurj, uniformProb (propAgentEvent d A (g i.1)) :=
        uniformProb_pi_iInter (fun i : followers hsurj ↦ propAgentEvent d A (g i.1))
      have hneF : (Finset.univ : Finset (followers hsurj)).Nonempty := by
        have hcard : 0 < Fintype.card (followers hsurj) := by
          rw [Fintype.card_coe, card_followers]; exact hnk_pos
        exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hcard)
      have hprod_lt : ∏ i : followers hsurj, uniformProb (propAgentEvent d A (g i.1)) <
          ∏ _i : followers hsurj, Real.exp (-(1 / 2) * Real.exp (-77)) :=
        prod_lt_prod_of_nonneg_of_lt hneF (fun i _ ↦ uniformProb_nonneg _)
          (fun i _ ↦ prop_event_prob_lt hk2 hm81 hbal (g i.1))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_followers,
        ← Real.exp_nat_mul] at hprod_lt
      have hle_km : Real.exp (((n - k : ℕ) : ℝ) * (-(1 / 2) * Real.exp (-77))) ≤
          ((k : ℝ) ^ m)⁻¹ := by
        have hkm : ((k : ℝ) ^ m)⁻¹ = Real.exp (-((m : ℝ) * Real.log (k : ℝ))) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hkpos]
        rw [hkm]
        refine Real.exp_le_exp.mpr ?_
        have hden : (0 : ℝ) < 2 * Real.exp 77 * Real.log (k : ℝ) := by positivity
        have hm_mul : (m : ℝ) * (2 * Real.exp 77 * Real.log (k : ℝ)) ≤ ((n - k : ℕ) : ℝ) :=
          (le_div_iff₀ hden).mp hm_le
        have hexp_inv : Real.exp 77 * Real.exp (-77) = 1 := by
          rw [← Real.exp_add]; simp
        have hprod := mul_le_mul_of_nonneg_right hm_mul (Real.exp_pos (-77)).le
        have hsimp : (m : ℝ) * (2 * Real.exp 77 * Real.log (k : ℝ)) * Real.exp (-77) =
            2 * ((m : ℝ) * Real.log (k : ℝ)) := by
          calc (m : ℝ) * (2 * Real.exp 77 * Real.log (k : ℝ)) * Real.exp (-77)
              = 2 * (m : ℝ) * Real.log (k : ℝ) * (Real.exp 77 * Real.exp (-77)) := by ring
            _ = 2 * ((m : ℝ) * Real.log (k : ℝ)) := by rw [hexp_inv]; ring
        rw [hsimp] at hprod
        linarith
      exact (uniformProb_mono hsub).trans_lt (by rw [hpi]; exact hprod_lt.trans_le hle_km)
    · have hempty : {ω : (i : followers hsurj) → Fin m → Bool |
          IsPROP d g (groupRandomVal hsurj ω) A} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hP
        exact hbal (isPROPBalancedAlloc_of_isPROP hsurj ω hP)
      rw [hempty, uniformProb_eq_card_div]
      simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      positivity
  have hsum_lt : ∑ A ∈ BundleAllocation.completeAllocations k m,
      uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
        IsPROP d g (groupRandomVal hsurj ω) A} < 1 := by
    have hne : (BundleAllocation.completeAllocations k m).Nonempty := by
      refine ⟨BundleAllocation.ofAssignment (fun _ ↦ ⟨0, hk_pos⟩), ?_⟩
      rw [BundleAllocation.mem_completeAllocations_iff]
      exact BundleAllocation.isComplete_ofAssignment _
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun A hA ↦
      halloc_bound A (BundleAllocation.mem_completeAllocations_iff.mp hA)
    rw [Finset.sum_const, card_completeAllocations, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ (by positivity)] at hlt
    exact hlt
  obtain ⟨ω, hω⟩ := exists_not_mem_of_prob_union_lt_one (BundleAllocation.completeAllocations k m)
    (fun A ↦ {ω : (i : followers hsurj) → Fin m → Bool |
      IsPROP d g (groupRandomVal hsurj ω) A}) hsum_lt
  refine ⟨groupRandomVal hsurj ω, fun A hP ↦ ?_⟩
  have hmem : A ∈ BundleAllocation.completeAllocations k m :=
    BundleAllocation.mem_completeAllocations_iff.mpr hP.isComplete
  exact hω A hmem hP

/-- Asymptotic constant bound for `propThreshold (propNumItems n k) k`:
`(1 / √(8 e^77)) * √(n / (k³ ln k)) ≤ propThreshold (propNumItems n k) k`. -/
theorem propThreshold_ge_const {k n : ℕ} (hk2 : 2 ≤ k)
    (hn : (k : ℝ) + 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ)) :
    (1 / Real.sqrt (8 * Real.exp 77)) * Real.sqrt ((n : ℝ) / ((k : ℝ) ^ 3 * Real.log (k : ℝ))) ≤
      propThreshold (propNumItems n k) k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := log_ge_half_of_two_le hk2
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hkn : k ≤ n := by
    have hpos3 : 0 < 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    have : (k : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hn_half : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
    rw [hnk_cast]
    have hexp : (1 : ℝ) ≤ Real.exp 77 := Real.one_le_exp (by norm_num)
    have h1 : (1 : ℝ) ≤ 162 * Real.exp 77 * Real.log (k : ℝ) := by nlinarith
    have hmul : (k : ℝ) ≤ 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) := by nlinarith
    linarith
  set X : ℝ := ((n - k : ℕ) : ℝ) / (2 * Real.exp 77 * Real.log (k : ℝ))
  have hden : 0 < 2 * Real.exp 77 * Real.log (k : ℝ) := by positivity
  have hX_ge2 : (2 : ℝ) ≤ X := by
    change 2 ≤ ((n - k : ℕ) : ℝ) / (2 * Real.exp 77 * Real.log (k : ℝ))
    rw [le_div_iff₀ hden, hnk_cast]
    nlinarith
  have hm_ge_half : X / 2 ≤ (propNumItems n k : ℝ) := by
    have hlt := Nat.sub_one_lt_floor X
    change X / 2 ≤ (Nat.floor X : ℝ)
    linarith
  have hdiv_ge : (n : ℝ) / (8 * Real.exp 77 * (k : ℝ) ^ 3 * Real.log (k : ℝ)) ≤
      (propNumItems n k : ℝ) / ((k : ℝ) ^ 3) := by
    have hX_div : X / (2 * (k : ℝ) ^ 3) =
        ((n - k : ℕ) : ℝ) / (4 * Real.exp 77 * (k : ℝ) ^ 3 * Real.log (k : ℝ)) := by
      simp only [X]; field_simp; ring
    calc (n : ℝ) / (8 * Real.exp 77 * (k : ℝ) ^ 3 * Real.log (k : ℝ))
        = ((n : ℝ) / 2) / (4 * Real.exp 77 * (k : ℝ) ^ 3 * Real.log (k : ℝ)) := by ring
      _ ≤ ((n - k : ℕ) : ℝ) / (4 * Real.exp 77 * (k : ℝ) ^ 3 * Real.log (k : ℝ)) := by gcongr
      _ = X / (2 * (k : ℝ) ^ 3) := hX_div.symm
      _ = (X / 2) / ((k : ℝ) ^ 3) := by ring
      _ ≤ (propNumItems n k : ℝ) / ((k : ℝ) ^ 3) := by gcongr
  have hsq : (1 / Real.sqrt (8 * Real.exp 77)) *
        Real.sqrt ((n : ℝ) / ((k : ℝ) ^ 3 * Real.log (k : ℝ))) =
      Real.sqrt ((n : ℝ) / (8 * Real.exp 77 * (k : ℝ) ^ 3 * Real.log (k : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [hsq, propThreshold]
  exact Real.sqrt_le_sqrt hdiv_ge

/-- Theorem 4 (`thm:prop`, `main.tex:445-447`): there exists an absolute constant `c > 0` such
that for every integer `k ≥ 2`, `n ≥ k + 162 e^77 k ln k`, and every partition `g : Fin n → Fin k`
of `n` agents into `k` non-empty groups, there exists an additive valuation profile over `m` items
admitting no `PROP d` allocation for `d = c * √(n / (k³ ln k))`. -/
theorem thm_prop :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 2 ≤ k →
      (k : ℝ) + 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
      ∀ g : Fin n → Fin k, Function.Surjective g →
        ∃ (m : ℕ) (W : AdditiveValuation n m ℝ),
          ∀ A : BundleAllocation k m,
            ¬ IsPROP (c * Real.sqrt ((n : ℝ) / ((k : ℝ) ^ 3 * Real.log (k : ℝ)))) g W A := by
  refine ⟨1 / Real.sqrt (8 * Real.exp 77), by positivity, fun k n hk2 hn g hsurj ↦ ?_⟩
  obtain ⟨W, hW⟩ := exists_val_no_prop hk2 hn g hsurj
  exact ⟨propNumItems n k, W, fun A hA ↦ hW A (hA.mono (propThreshold_ge_const hk2 hn))⟩

/-- Corollary of Theorem 4 in terms of `prop groupSize` (`PROP(n₁, ..., nₖ)`). -/
theorem prop_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (groupSize : Fin k → ℕ), 2 ≤ k →
      (∀ h : Fin k, 1 ≤ groupSize h) →
      (k : ℝ) + 162 * Real.exp 77 * (k : ℝ) * Real.log (k : ℝ) ≤
        ((∑ h : Fin k, groupSize h : ℕ) : ℝ) →
      ENNReal.ofReal
        (c * Real.sqrt
          (((∑ h : Fin k, groupSize h : ℕ) : ℝ) / ((k : ℝ) ^ 3 * Real.log (k : ℝ)))) ≤
        prop groupSize := by
  obtain ⟨c, hc, hthm⟩ := thm_prop
  refine ⟨c, hc, fun k groupSize hk2 hpos hsum ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_groupAssignment_of_sizes groupSize
  have hsurj : Function.Surjective g := surjective_of_hasGroupSizes_pos hg hpos
  obtain ⟨_, W, hW⟩ := hthm k (∑ h : Fin k, groupSize h) hk2 hsum g hsurj
  exact le_prop_of_no_alloc hg W hW

/-! ### Section 4.3: Proof of Theorem 5 (`thm:propnew`, `main.tex:636-748`) -/

/-- Minimum group size `min(n₁, ..., nₖ)` for `k > 0` groups. -/
def groupMin {k : ℕ} (groupSize : Fin k → ℕ) (hk : 0 < k) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) groupSize

/-- `groupMin groupSize hk ≤ groupSize h` for every group `h : Fin k`. -/
theorem groupMin_le {k : ℕ} (groupSize : Fin k → ℕ) (hk : 0 < k) (h : Fin k) :
    groupMin groupSize hk ≤ groupSize h :=
  Finset.inf'_le groupSize (Finset.mem_univ h)

/-- Number of items `m = ⌊((min_h n_h - 1) k) / (2 e^96 ln k)⌋` in Theorem 5 (`main.tex:637`). -/
noncomputable def propnewNumItems (nmin k : ℕ) : ℕ :=
  Nat.floor ((((nmin - 1 : ℕ) : ℝ) * (k : ℝ)) / (2 * Real.exp 96 * Real.log (k : ℝ)))

/-- Target threshold `d = √(m / k)` in Theorem 5 (`main.tex:637`). -/
noncomputable def propnewThreshold (m k : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) / (k : ℝ))

/-- Excess coordinate `ζ_h` defined by `|A_h| = m / k + (ζ_h - 1) d` (`main.tex:646-649`). -/
noncomputable def propnewZeta {m k : ℕ} (d : ℝ) (A : BundleAllocation k m) (h : Fin k) : ℝ :=
  (((A.bundle h).card : ℝ) - ((m : ℝ) / (k : ℝ) - d)) / d

/-- Properties of `propnewZeta`: `0 ≤ ζ_h`, `|A_h| = m / k + (ζ_h - 1) d`, `∑ ζ_h = k`,
and `ζ_h ≤ k` (`main.tex:646-654`). -/
theorem propnewZeta_props {m k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 0 < d)
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc d A) :
    (∀ h : Fin k, 0 ≤ propnewZeta d A h) ∧
    (∀ h : Fin k, ((A.bundle h).card : ℝ) = (m : ℝ) / (k : ℝ) + (propnewZeta d A h - 1) * d) ∧
    (∑ h : Fin k, propnewZeta d A h = (k : ℝ)) ∧
    (∀ h : Fin k, propnewZeta d A h ≤ (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnonneg : ∀ h : Fin k, 0 ≤ propnewZeta d A h := fun h ↦
    div_nonneg (sub_nonneg.mpr (hbal.2 h)) hd.le
  have hcard_eq : ∀ h : Fin k,
      ((A.bundle h).card : ℝ) = (m : ℝ) / (k : ℝ) + (propnewZeta d A h - 1) * d := by
    intro h
    simp only [propnewZeta]
    field_simp
    ring
  have hsum : ∑ h : Fin k, propnewZeta d A h = (k : ℝ) := by
    have hsum_card : ∑ h : Fin k, ((A.bundle h).card : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_sum, sum_card_bundle_of_isComplete hbal.1]
    have hsum_eq : ∑ h : Fin k, ((A.bundle h).card : ℝ) =
        (m : ℝ) + ((∑ h : Fin k, propnewZeta d A h) - (k : ℝ)) * d := by
      calc ∑ h : Fin k, ((A.bundle h).card : ℝ)
          = ∑ h : Fin k, ((m : ℝ) / (k : ℝ) + (propnewZeta d A h - 1) * d) :=
            Finset.sum_congr rfl fun h _ ↦ hcard_eq h
        _ = (k : ℝ) * ((m : ℝ) / (k : ℝ)) +
            ((∑ h : Fin k, propnewZeta d A h) - (k : ℝ)) * d := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_one]
        _ = (m : ℝ) + ((∑ h : Fin k, propnewZeta d A h) - (k : ℝ)) * d := by
            have : (k : ℝ) * ((m : ℝ) / (k : ℝ)) = (m : ℝ) := by field_simp
            rw [this]
    nlinarith
  have hle_k : ∀ h : Fin k, propnewZeta d A h ≤ (k : ℝ) := by
    intro h
    rw [← hsum]
    exact Finset.single_le_sum (fun c _ ↦ hnonneg c) (Finset.mem_univ h)
  exact ⟨hnonneg, hcard_eq, hsum, hle_k⟩

/-- Claim (`main.tex:681-697`): for `k ≥ 4`, `m ≥ 16 k³`, `A ∈ 𝒜`, and `d = √(m / k)`,
setting `z = propnewZeta d A gi`, `t = |A_{g(i)}|`, and `ε = (3 + z) d / t` satisfies
`0 < ε`, `ε ≤ 1 / 2`, and `6 ≤ ε² t`. -/
theorem propnew_reverseChernoff_params {m k : ℕ} (hk4 : 4 ≤ k) (hm16 : 16 * k ^ 3 ≤ m)
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc (propnewThreshold m k) A)
    (gi : Fin k) :
    let d := propnewThreshold m k
    let z := propnewZeta d A gi
    let t := (A.bundle gi).card
    let ε := (3 + z) * d / (t : ℝ)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 6 ≤ ε ^ 2 * (t : ℝ) := by
  intro d z t ε
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hm16_r : 16 * (k : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm16_r
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hd_ge_4k : 4 * (k : ℝ) ≤ d := by
    have h1 : (4 * (k : ℝ)) ^ 2 ≤ (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]; nlinarith
    calc 4 * (k : ℝ) = Real.sqrt ((4 * (k : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((m : ℝ) / (k : ℝ)) := Real.sqrt_le_sqrt h1
  have hd_pos : 0 < d := by linarith
  have h4kd_le : 4 * (k : ℝ) * d ≤ (m : ℝ) / (k : ℝ) := by
    have : 4 * (k : ℝ) * d ≤ d ^ 2 := by nlinarith
    linarith
  obtain ⟨hz0, hcard_eq, _, hzk⟩ := propnewZeta_props hk_pos hd_pos hbal
  have hz_ge0 : 0 ≤ z := hz0 gi
  have hz_le_k : z ≤ (k : ℝ) := hzk gi
  have ht_eq : (t : ℝ) = (m : ℝ) / (k : ℝ) + (z - 1) * d := hcard_eq gi
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (m : ℝ) / (k : ℝ) - d ≤ (t : ℝ) := hbal.2 gi
    nlinarith
  have hε0 : 0 < ε := div_pos (by nlinarith) ht_pos
  have hε1 : ε ≤ 1 / 2 := by
    change (3 + z) * d / (t : ℝ) ≤ 1 / 2
    rw [div_le_iff₀ ht_pos, ht_eq]
    have hkp7 : (k : ℝ) + 7 ≤ 4 * (k : ℝ) := by linarith
    have h1 : ((k : ℝ) + 7) * d ≤ 4 * (k : ℝ) * d := by nlinarith
    nlinarith
  have hεt : 6 ≤ ε ^ 2 * (t : ℝ) := by
    have hsimp : ε ^ 2 * (t : ℝ) = (3 + z) ^ 2 * d ^ 2 / (t : ℝ) := by
      simp only [ε]; field_simp
    rw [hsimp, le_div_iff₀ ht_pos, ht_eq, ← hdsq]
    have hd1 : (1 : ℝ) ≤ d := by linarith
    have hdsq_ge_d : d ≤ d ^ 2 := by nlinarith
    have hcoeff : 3 + 6 * z + z ^ 2 ≥ 0 := by nlinarith
    have h1 : (3 + 6 * z + z ^ 2) * d ≤ (3 + 6 * z + z ^ 2) * d ^ 2 := by nlinarith
    nlinarith [sq_nonneg z]
  exact ⟨hε0, hε1, hεt⟩

/-- Lemma 6 (`lem:propnew-bound`, `main.tex:657-726`): for `k ≥ 4`, `m ≥ 16 k³`, `A ∈ 𝒜`,
`d = √(m / k)`, and any group `gi : Fin k`,
`Pr[ℰ_i(A)] < exp (-(1 / 2) * exp (-6 (3 + ζ_{g(i)})² d² k / m))`. -/
theorem propnew_event_prob_lt {m k : ℕ} (hk4 : 4 ≤ k) (hm16 : 16 * k ^ 3 ≤ m)
    {A : BundleAllocation k m} (hbal : IsPROPBalancedAlloc (propnewThreshold m k) A)
    (gi : Fin k) :
    let d := propnewThreshold m k
    uniformProb (propAgentEvent d A gi) <
      Real.exp (-(1 / 2) * Real.exp
        (-(6 * (3 + propnewZeta d A gi) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ)))) := by
  intro d
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hm16_r : 16 * (k : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm16_r
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hd_ge_4k : 4 * (k : ℝ) ≤ d := by
    have h1 : (4 * (k : ℝ)) ^ 2 ≤ (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]; nlinarith
    calc 4 * (k : ℝ) = Real.sqrt ((4 * (k : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((m : ℝ) / (k : ℝ)) := Real.sqrt_le_sqrt h1
  have hd_pos : 0 < d := by linarith
  have hd_le_m4k : d ≤ (m : ℝ) / (4 * (k : ℝ)) := by
    have h4 : 4 * d ≤ d ^ 2 := by nlinarith
    rw [hdsq] at h4
    have : (m : ℝ) / (4 * (k : ℝ)) = (m : ℝ) / (k : ℝ) / 4 := by ring
    rw [this]; linarith
  set z := propnewZeta d A gi
  obtain ⟨hz0, hcard_eq, _, hzk⟩ := propnewZeta_props hk_pos hd_pos hbal
  have hz_ge0 : 0 ≤ z := hz0 gi
  have hz_le_k : z ≤ (k : ℝ) := hzk gi
  set S₁ : Finset (Fin m) := A.bundle gi
  set S₂ : Finset (Fin m) := Finset.univ \ A.bundle gi
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  let E₁ : Set ((j : S₁) → Bool) :=
    {f | ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤
      (m : ℝ) / (2 * (k : ℝ)) - 2 * d}
  let E₂ : Set ((j : S₂) → Bool) :=
    {f | (m : ℝ) * ((k : ℝ) - 1) / (2 * (k : ℝ)) - ((k : ℝ) - 1) * d / 2 ≤
      ((Finset.univ.filter fun j : S₂ ↦ f j = true).card : ℝ)}
  -- Step 1: Lower bound `uniformProb E₁` via Reverse Chernoff (`main.tex:674-703`)
  have hE1_ge : Real.exp (-(6 * (3 + z) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ))) ≤ uniformProb E₁ := by
    set t := S₁.card
    set ε := (3 + z) * d / (t : ℝ)
    obtain ⟨hε0, hε1, hεt⟩ := propnew_reverseChernoff_params hk4 hm16 hbal gi
    have ht_eq : (t : ℝ) = (m : ℝ) / (k : ℝ) + (z - 1) * d := hcard_eq gi
    have ht_ge_34 : 3 * (m : ℝ) / (4 * (k : ℝ)) ≤ (t : ℝ) := by
      have : (m : ℝ) / (k : ℝ) - d ≤ (t : ℝ) := hbal.2 gi
      have hsub : (m : ℝ) / (k : ℝ) - (m : ℝ) / (4 * (k : ℝ)) = 3 * (m : ℝ) / (4 * (k : ℝ)) := by
        field_simp; ring
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : (0 : ℝ) < 3 * (m : ℝ) / (4 * (k : ℝ)) := by positivity
      linarith
    have hE1_eq : E₁ = {f : (j : S₁) → Bool |
        ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} := by
      ext f
      simp only [E₁, Set.mem_ofPred_eq]
      have h1 : (t : ℝ) / 2 * (1 - ε) = (m : ℝ) / (2 * (k : ℝ)) - 2 * d := by
        have h2 : (t : ℝ) / 2 * (1 - ε) = (t : ℝ) / 2 - (3 + z) * d / 2 := by
          simp only [ε]; field_simp
        rw [h2, ht_eq]
        field_simp
        ring
      rw [h1]
    have hrc : Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤ uniformProb E₁ := by
      have hprob := uniformProb_sub_countTrue_eq_binomial S₁
        {c : ℕ | (c : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)}
      simp only [Set.mem_ofPred_eq] at hprob
      rw [hE1_eq, hprob]
      exact reverseChernoff_le hε0 hε1 hεt
    have hexp_le : 9 * ε ^ 2 * (t : ℝ) / 2 ≤ 6 * (3 + z) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ) := by
      have h1 : 9 * ε ^ 2 * (t : ℝ) / 2 = 9 * (3 + z) ^ 2 * d ^ 2 / (2 * (t : ℝ)) := by
        simp only [ε]; field_simp
      rw [h1, div_le_div_iff₀ (by positivity) hm_pos]
      have h2 : 3 * (m : ℝ) / 2 ≤ 2 * (t : ℝ) * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_right ht_ge_34 hkpos.le
        have hcancel : 3 * (m : ℝ) / (4 * (k : ℝ)) * (k : ℝ) = 3 * (m : ℝ) / 4 := by field_simp
        linarith
      have hnonneg : 0 ≤ (3 + z) ^ 2 * d ^ 2 := by positivity
      nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans hrc
  -- Step 2: Lower bound `uniformProb E₂ ≥ 1 / 2` (`main.tex:705-710`)
  have hE2_ge : (1 / 2 : ℝ) ≤ uniformProb E₂ := by
    have hS2_card : (S₂.card : ℝ) = (m : ℝ) - (S₁.card : ℝ) := card_sdiff_bundle A gi
    have hthresh : (m : ℝ) * ((k : ℝ) - 1) / (2 * (k : ℝ)) - ((k : ℝ) - 1) * d / 2 ≤
        (S₂.card : ℝ) / 2 := by
      rw [hS2_card, hcard_eq gi]
      have h1 : ((m : ℝ) - ((m : ℝ) / (k : ℝ) + (z - 1) * d)) / 2 =
          (m : ℝ) * ((k : ℝ) - 1) / (2 * (k : ℝ)) - (z - 1) * d / 2 := by
        field_simp; ring
      rw [h1]
      nlinarith
    have hsub : {f : (j : S₂) → Bool |
        (S₂.card : ℝ) / 2 ≤ ((Finset.univ.filter fun j : S₂ ↦ f j = true).card : ℝ)} ⊆ E₂ := by
      intro f hf
      simp only [E₂, Set.mem_ofPred_eq] at hf ⊢
      linarith
    calc (1 / 2 : ℝ)
        ≤ (ProbabilityTheory.binomial S₂.card halfUnit).real
            {c : ℕ | (S₂.card : ℝ) / 2 ≤ (c : ℝ)} := binomial_half_ge_half S₂.card
      _ = uniformProb {f : (j : S₂) → Bool |
            (S₂.card : ℝ) / 2 ≤ ((Finset.univ.filter fun j : S₂ ↦ f j = true).card : ℝ)} := by
          symm
          exact uniformProb_sub_countTrue_eq_binomial S₂ {c : ℕ | (S₂.card : ℝ) / 2 ≤ (c : ℝ)}
      _ ≤ uniformProb E₂ := uniformProb_mono hsub
  -- Step 3: `E₁ ∧ E₂` contradicts `propAgentEvent` (`main.tex:712-718`)
  let badBoth : Set (Fin m → Bool) :=
    {row | (fun j : S₁ ↦ row j.1) ∈ E₁ ∧ (fun j : S₂ ↦ row j.1) ∈ E₂}
  have hsub_compl : propAgentEvent d A gi ⊆ badBothᶜ := by
    intro row hrow hbad
    simp only [propAgentEvent, Set.mem_ofPred_eq] at hrow
    simp only [badBoth, E₁, E₂, Set.mem_ofPred_eq] at hbad
    rw [card_filter_sub_eq_countTrue S₁ row, card_filter_sub_eq_countTrue S₂ row] at hbad
    rw [sum_countTrue_eq_add_compl hbal.1 gi row] at hrow
    have hmul_k :
        (countTrue S₂ row : ℝ) - ((k : ℝ) - 1) * (countTrue S₁ row : ℝ) > (k : ℝ) * d := by
      have h1 : ((k : ℝ) - 1) * (countTrue S₁ row : ℝ) ≤
          ((k : ℝ) - 1) * ((m : ℝ) / (2 * (k : ℝ)) - 2 * d) :=
        mul_le_mul_of_nonneg_left hbad.1 (by linarith)
      have h2 : (m : ℝ) * ((k : ℝ) - 1) / (2 * (k : ℝ)) =
          ((k : ℝ) - 1) * ((m : ℝ) / (2 * (k : ℝ))) := by ring
      have h3 : 3 * ((k : ℝ) - 1) * d / 2 > (k : ℝ) * d := by nlinarith
      linarith
    have hrow_mul : (countTrue S₁ row : ℝ) + (countTrue S₂ row : ℝ) - (k : ℝ) * d ≤
        (k : ℝ) * (countTrue S₁ row : ℝ) := by
      have := mul_le_mul_of_nonneg_left hrow hkpos.le
      have hcancel : (k : ℝ) * ((1 / (k : ℝ)) *
          ((countTrue S₁ row : ℝ) + (countTrue S₂ row : ℝ))) =
          (countTrue S₁ row : ℝ) + (countTrue S₂ row : ℝ) := by field_simp
      linarith
    linarith
  -- Step 4: Strict inequality via `1 - p < exp (-p)` for `p > 0` (`main.tex:720-725`)
  have hboth_ge : (1 / 2 : ℝ) * Real.exp (-(6 * (3 + z) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ))) ≤
      uniformProb badBoth := by
    rw [uniformProb_disjoint_pair_inter S₁ S₂ hdisj E₁ E₂]
    have hpos : (0 : ℝ) < Real.exp (-(6 * (3 + z) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ))) :=
      Real.exp_pos _
    nlinarith
  have hboth_pos : 0 < uniformProb badBoth :=
    lt_of_lt_of_le (by positivity) hboth_ge
  have hstrict : 1 - uniformProb badBoth < Real.exp (-uniformProb badBoth) := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr hboth_pos.ne')
    linarith
  calc uniformProb (propAgentEvent d A gi)
      ≤ uniformProb badBothᶜ := uniformProb_mono hsub_compl
    _ = 1 - uniformProb badBoth := uniformProb_compl badBoth
    _ < Real.exp (-uniformProb badBoth) := hstrict
    _ ≤ Real.exp (-(1 / 2) * Real.exp (-(6 * (3 + z) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)

/-- Convexity of `z ↦ exp (-c * (3 + z)²)` on `[0, ∞)` for `c ≥ 1 / 18` (`main.tex:738`). -/
theorem convexOn_exp_neg_mul_three_add_sq {c : ℝ} (hc : 1 / 18 ≤ c) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z ↦ Real.exp (-c * (3 + z) ^ 2)) := by
  let f : ℝ → ℝ := fun z ↦ Real.exp (-c * (3 + z) ^ 2)
  let f' : ℝ → ℝ := fun z ↦ -2 * c * (3 + z) * Real.exp (-c * (3 + z) ^ 2)
  let f'' : ℝ → ℝ := fun z ↦ 2 * c * (2 * c * (3 + z) ^ 2 - 1) * Real.exp (-c * (3 + z) ^ 2)
  have hderiv1 : ∀ z : ℝ, HasDerivAt f (f' z) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 + x) 1 z := (hasDerivAt_id z).const_add 3
    have h2 : HasDerivAt (fun x : ℝ ↦ (3 + x) ^ 2) (2 * (3 + z) ^ 1 * 1) z := h1.pow 2
    have h3 : HasDerivAt (fun x : ℝ ↦ -c * (3 + x) ^ 2) (-c * (2 * (3 + z) ^ 1 * 1)) z :=
      h2.const_mul (-c)
    have h4 := h3.exp
    convert h4 using 1
    simp only [f']
    ring
  have hderiv_eq : deriv f = f' := funext fun z ↦ (hderiv1 z).deriv
  have hderiv2 : ∀ z : ℝ, HasDerivAt f' (f'' z) z := by
    intro z
    have hlin : HasDerivAt (fun x : ℝ ↦ -2 * c * (3 + x)) (-2 * c * 1) z :=
      ((hasDerivAt_id z).const_add 3).const_mul (-2 * c)
    have hprod := hlin.mul (hderiv1 z)
    convert hprod using 1
    simp only [f, f', f'']
    ring
  refine convexOn_of_deriv2_nonneg' (convex_Ici 0)
    (fun z _ ↦ (hderiv1 z).differentiableAt.differentiableWithinAt)
    (by rw [hderiv_eq]; exact fun z _ ↦ (hderiv2 z).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  have hz0 : 0 ≤ z := Set.mem_Ici.mp hz
  change 0 ≤ deriv (deriv f) z
  rw [hderiv_eq, (hderiv2 z).deriv]
  simp only [f'']
  have h1 : 0 ≤ 2 * c * (3 + z) ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ 2 * c := by linarith
  have h3 : 0 ≤ Real.exp (-c * (3 + z) ^ 2) := (Real.exp_pos _).le
  positivity

/-- Jensen lower bound for `∑ h, exp (-c * (3 + ζ_h)²)` (`main.tex:738-741`). -/
theorem sum_exp_propnewZeta_ge {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 1 / 18 ≤ c)
    {ζ : Fin k → ℝ} (hnonneg : ∀ h : Fin k, 0 ≤ ζ h) (hsum : ∑ h : Fin k, ζ h = (k : ℝ)) :
    (k : ℝ) * Real.exp (-16 * c) ≤ ∑ h : Fin k, Real.exp (-c * (3 + ζ h) ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hconv := convexOn_exp_neg_mul_three_add_sq hc
  have hj := hconv.map_sum_le (t := Finset.univ) (w := fun _ : Fin k ↦ (1 : ℝ) / (k : ℝ))
    (p := ζ)
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hkpos.ne'])
    (fun h _ ↦ Set.mem_Ici.mpr (hnonneg h))
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum] at hj
  have havg : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
  rw [havg] at hj
  have h16 : -c * (3 + 1 : ℝ) ^ 2 = -16 * c := by ring
  rw [h16] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hkpos.le
  have hcancel : (k : ℝ) * (1 / (k : ℝ) * ∑ h : Fin k, Real.exp (-c * (3 + ζ h) ^ 2)) =
      ∑ h : Fin k, Real.exp (-c * (3 + ζ h) ^ 2) := by field_simp
  linarith

/-- Exact probabilistic lower bound in Theorem 5 (`main.tex:449-451, 636-748`). -/
theorem exists_val_no_propnew {k n : ℕ} (hk4 : 4 ≤ k)
    (groupSize : Fin k → ℕ)
    (hmin : ∀ h : Fin k, 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤
      (groupSize h : ℝ))
    (g : Fin n → Fin k) (hg : HasGroupSizes groupSize g) :
    let nmin := groupMin groupSize (by omega)
    ∃ W : AdditiveValuation n (propnewNumItems nmin k) ℝ,
      ∀ A : BundleAllocation k (propnewNumItems nmin k),
        ¬ IsPROP (propnewThreshold (propnewNumItems nmin k) k) g W A := by
  classical
  intro nmin
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := log_ge_half_of_two_le (by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hmin_nmin : 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (nmin : ℝ) := by
    obtain ⟨h₀, -, hh₀⟩ :=
      Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) groupSize
    have : nmin = groupSize h₀ := hh₀
    rw [this]
    exact hmin h₀
  have hnmin_ge2 : 2 ≤ nmin := by
    have hexp : (1 : ℝ) ≤ Real.exp 96 := Real.one_le_exp (by norm_num)
    have hksq : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hpos3 : (1 : ℝ) ≤ 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ 32 * Real.exp 96 * Real.log (k : ℝ) := by nlinarith
      nlinarith
    have : (2 : ℝ) ≤ (nmin : ℝ) := by linarith
    exact_mod_cast this
  have hpos_group : ∀ h : Fin k, 1 ≤ groupSize h := fun h ↦
    (by omega : 1 ≤ nmin).trans (groupMin_le groupSize hk_pos h)
  have hsurj : Function.Surjective g := surjective_of_hasGroupSizes_pos hg hpos_group
  set ℓ : ℕ := nmin - 1
  have hℓ_pos : 0 < ℓ := by omega
  have hℓ_cast : (ℓ : ℝ) = (nmin : ℝ) - 1 := by
    simpa [ℓ] using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ nmin)
  set m := propnewNumItems nmin k
  set d := propnewThreshold m k
  have hm16 : 16 * k ^ 3 ≤ m := by
    refine Nat.le_floor ?_
    have hden : (0 : ℝ) < 2 * Real.exp 96 * Real.log (k : ℝ) := by positivity
    rw [le_div_iff₀ hden]
    have h1 : 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ ((nmin - 1 : ℕ) : ℝ) := by
      change 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (ℓ : ℝ)
      linarith
    push_cast
    nlinarith
  have hm_le : (m : ℝ) ≤ (ℓ : ℝ) * (k : ℝ) / (2 * Real.exp 96 * Real.log (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h16 : (16 * (k : ℝ) ^ 3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
    exact lt_of_lt_of_le (by positivity) h16
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  -- Pick `ℓ` followers `F_h` from each group `h` (`main.tex:729`)
  have hex_Fh : ∀ h : Fin k, ∃ Fh : Finset (Fin n),
      Fh ⊆ (followers hsurj).filter (fun i ↦ g i = h) ∧ Fh.card = ℓ := by
    intro h
    refine Finset.exists_subset_card_eq ?_
    have hgrp_eq : (followers hsurj).filter (fun i ↦ g i = h) =
        (Finset.univ.filter fun i : Fin n ↦ g i = h).erase (pickLeader hsurj h) := by
      ext i
      simp only [Finset.mem_filter, mem_followers_iff hsurj, Finset.mem_erase, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hnotL, hgi⟩
        exact ⟨hnotL h, hgi⟩
      · rintro ⟨hne, hgi⟩
        refine ⟨fun h' heq ↦ ?_, hgi⟩
        have hh'eq : h' = h := by
          have := congrArg g heq
          rw [group_pickLeader hsurj, hgi] at this
          exact this.symm
        exact hne (hh'eq ▸ heq)
    have hlead_mem : pickLeader hsurj h ∈ Finset.univ.filter (fun i : Fin n ↦ g i = h) := by
      simp [group_pickLeader hsurj]
    rw [hgrp_eq, Finset.card_erase_of_mem hlead_mem, hg.card_eq h]
    have := groupMin_le groupSize hk_pos h
    omega
  choose Fh hFh_sub hFh_card using hex_Fh
  let Ftilde : Finset (Fin n) := Finset.univ.biUnion Fh
  have hFh_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) Fh := by
    intro h₁ _ h₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
    have hg1 : g i = h₁ := (Finset.mem_filter.mp (hFh_sub h₁ hi₁)).2
    have hg2 : g i = h₂ := (Finset.mem_filter.mp (hFh_sub h₂ hi₂)).2
    exact hg1.symm.trans hg2
  have hFtilde_sub : Ftilde ⊆ followers hsurj := by
    intro i hi
    obtain ⟨h, -, hih⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hFh_sub h hih)).1
  -- For each complete allocation A, Pr[IsPROP d g (groupRandomVal hsurj ω) A] < k^{-m}
  have halloc_bound : ∀ A : BundleAllocation k m, A.IsComplete →
      uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
        IsPROP d g (groupRandomVal hsurj ω) A} < ((k : ℝ) ^ m)⁻¹ := by
    intro A _
    by_cases hbal : IsPROPBalancedAlloc d A
    · let E' : (i : followers hsurj) → Set (Fin m → Bool) := fun i ↦
        if i.1 ∈ Ftilde then propAgentEvent d A (g i.1) else Set.univ
      have hsub : {ω : (i : followers hsurj) → Fin m → Bool |
          IsPROP d g (groupRandomVal hsurj ω) A} ⊆
          {ω : (i : followers hsurj) → Fin m → Bool | ∀ i : followers hsurj, ω i ∈ E' i} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        intro i
        simp only [E']
        split_ifs
        · exact prop_implies_follower_event hsurj ω hω i
        · exact Set.mem_univ _
      have hpi : uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
            ∀ i : followers hsurj, ω i ∈ E' i} =
          ∏ i : followers hsurj, uniformProb (E' i) :=
        uniformProb_pi_iInter E'
      -- Restrict product to `Ftilde`
      have hprod_eq : ∏ i : followers hsurj, uniformProb (E' i) =
          ∏ i ∈ Ftilde, uniformProb (propAgentEvent d A (g i)) := by
        have h1 : ∏ i : followers hsurj, uniformProb (E' i) =
            ∏ i ∈ Finset.univ.filter (fun i : followers hsurj ↦ i.1 ∈ Ftilde),
              uniformProb (propAgentEvent d A (g i.1)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : followers hsurj ↦ i.1 ∈ Ftilde)]
          have hones : ∏ i ∈ Finset.univ.filter (fun i : followers hsurj ↦ ¬ i.1 ∈ Ftilde),
              uniformProb (E' i) = 1 := by
            refine Finset.prod_eq_one fun i hi ↦ ?_
            have hnot : i.1 ∉ Ftilde := (Finset.mem_filter.mp hi).2
            simp [E', hnot, uniformProb_univ]
          rw [hones, mul_one]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hmem : i.1 ∈ Ftilde := (Finset.mem_filter.mp hi).2
          simp [E', hmem]
        rw [h1]
        refine Finset.prod_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
        · intro i hi; exact ⟨⟨i, hFtilde_sub hi⟩, by simp [hi], rfl⟩
        · intro _ _; rfl
      -- Apply Lemma 6 on each `i ∈ Ftilde` (`main.tex:733-736`)
      have hne_Ftilde : Ftilde.Nonempty := by
        have hne0 : (Fh ⟨0, hk_pos⟩).Nonempty := Finset.card_pos.mp (by rw [hFh_card]; exact hℓ_pos)
        obtain ⟨i, hi⟩ := hne0
        exact ⟨i, Finset.mem_biUnion.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, hi⟩⟩
      have hprod_lt : ∏ i ∈ Ftilde, uniformProb (propAgentEvent d A (g i)) <
          ∏ i ∈ Ftilde, Real.exp (-(1 / 2) * Real.exp
            (-(6 * (3 + propnewZeta d A (g i)) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ)))) :=
        prod_lt_prod_of_nonneg_of_lt hne_Ftilde (fun _ _ ↦ uniformProb_nonneg _)
          (fun i _ ↦ propnew_event_prob_lt hk4 hm16 hbal (g i))
      -- Group by `h : Fin k` and apply Jensen (`main.tex:734-746`)
      have hgroup :
          ∏ i ∈ Ftilde, Real.exp (-(1 / 2) * Real.exp
            (-(6 * (3 + propnewZeta d A (g i)) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ)))) =
          Real.exp (-(ℓ : ℝ) / 2 *
            ∑ h : Fin k, Real.exp (-6 * (3 + propnewZeta d A h) ^ 2)) := by
        rw [Finset.prod_biUnion hFh_disj]
        have hinner : ∀ h : Fin k,
            ∏ i ∈ Fh h, Real.exp (-(1 / 2) * Real.exp
              (-(6 * (3 + propnewZeta d A (g i)) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ)))) =
            Real.exp (-(ℓ : ℝ) / 2 * Real.exp (-6 * (3 + propnewZeta d A h) ^ 2)) := by
          intro h
          have hcongr : ∀ i ∈ Fh h,
              Real.exp (-(1 / 2) * Real.exp
                (-(6 * (3 + propnewZeta d A (g i)) ^ 2 * d ^ 2 * (k : ℝ) / (m : ℝ)))) =
              Real.exp (-(1 / 2) * Real.exp (-6 * (3 + propnewZeta d A h) ^ 2)) := by
            intro i hi
            have hgi : g i = h := (Finset.mem_filter.mp (hFh_sub h hi)).2
            rw [hgi, hdsq]
            congr 2
            congr 2
            field_simp
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hFh_card h, ← Real.exp_nat_mul]
          congr 1; ring
        rw [Finset.prod_congr rfl fun h _ ↦ hinner h, ← Real.exp_sum, ← Finset.mul_sum]
      obtain ⟨hz0, -, hzsum, -⟩ := propnewZeta_props hk_pos hd_pos hbal
      have hjensen : (k : ℝ) * Real.exp (-96) ≤
          ∑ h : Fin k, Real.exp (-6 * (3 + propnewZeta d A h) ^ 2) := by
        simpa [show (-16 : ℝ) * 6 = -96 by norm_num] using
          sum_exp_propnewZeta_ge hk_pos (by norm_num : (1 / 18 : ℝ) ≤ 6) hz0 hzsum
      have hle_km : Real.exp (-(ℓ : ℝ) / 2 *
            ∑ h : Fin k, Real.exp (-6 * (3 + propnewZeta d A h) ^ 2)) ≤ ((k : ℝ) ^ m)⁻¹ := by
        have hkm : ((k : ℝ) ^ m)⁻¹ = Real.exp (-((m : ℝ) * Real.log (k : ℝ))) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hkpos]
        rw [hkm]
        refine Real.exp_le_exp.mpr ?_
        have hden : (0 : ℝ) < 2 * Real.exp 96 * Real.log (k : ℝ) := by positivity
        have hm_mul : (m : ℝ) * (2 * Real.exp 96 * Real.log (k : ℝ)) ≤ (ℓ : ℝ) * (k : ℝ) :=
          (le_div_iff₀ hden).mp hm_le
        have hexp_inv : Real.exp 96 * Real.exp (-96) = 1 := by
          rw [← Real.exp_add]; simp
        have hprod := mul_le_mul_of_nonneg_right hm_mul (Real.exp_pos (-96)).le
        have hsimp : (m : ℝ) * (2 * Real.exp 96 * Real.log (k : ℝ)) * Real.exp (-96) =
            2 * ((m : ℝ) * Real.log (k : ℝ)) := by
          calc (m : ℝ) * (2 * Real.exp 96 * Real.log (k : ℝ)) * Real.exp (-96)
              = 2 * (m : ℝ) * Real.log (k : ℝ) * (Real.exp 96 * Real.exp (-96)) := by ring
            _ = 2 * ((m : ℝ) * Real.log (k : ℝ)) := by rw [hexp_inv]; ring
        rw [hsimp] at hprod
        have h1 : (m : ℝ) * Real.log (k : ℝ) ≤ (ℓ : ℝ) * (k : ℝ) / 2 * Real.exp (-96) := by
          linarith
        have h2 : (ℓ : ℝ) * (k : ℝ) / 2 * Real.exp (-96) ≤
            (ℓ : ℝ) / 2 * ∑ h : Fin k, Real.exp (-6 * (3 + propnewZeta d A h) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hjensen (by positivity : 0 ≤ (ℓ : ℝ) / 2)
          linarith
        linarith
      calc uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
              IsPROP d g (groupRandomVal hsurj ω) A}
          ≤ uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
              ∀ i : followers hsurj, ω i ∈ E' i} := uniformProb_mono hsub
        _ = ∏ i ∈ Ftilde, uniformProb (propAgentEvent d A (g i)) := by rw [hpi, hprod_eq]
        _ < Real.exp (-(ℓ : ℝ) / 2 *
              ∑ h : Fin k, Real.exp (-6 * (3 + propnewZeta d A h) ^ 2)) := by
            rw [← hgroup]; exact hprod_lt
        _ ≤ ((k : ℝ) ^ m)⁻¹ := hle_km
    · have hempty : {ω : (i : followers hsurj) → Fin m → Bool |
          IsPROP d g (groupRandomVal hsurj ω) A} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hP
        exact hbal (isPROPBalancedAlloc_of_isPROP hsurj ω hP)
      rw [hempty, uniformProb_eq_card_div]
      simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      positivity
  have hsum_lt : ∑ A ∈ BundleAllocation.completeAllocations k m,
      uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
        IsPROP d g (groupRandomVal hsurj ω) A} < 1 := by
    have hne : (BundleAllocation.completeAllocations k m).Nonempty := by
      refine ⟨BundleAllocation.ofAssignment (fun _ ↦ ⟨0, hk_pos⟩), ?_⟩
      rw [BundleAllocation.mem_completeAllocations_iff]
      exact BundleAllocation.isComplete_ofAssignment _
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun A hA ↦
      halloc_bound A (BundleAllocation.mem_completeAllocations_iff.mp hA)
    rw [Finset.sum_const, card_completeAllocations, nsmul_eq_mul, Nat.cast_pow,
      mul_inv_cancel₀ (by positivity)] at hlt
    exact hlt
  obtain ⟨ω, hω⟩ := exists_not_mem_of_prob_union_lt_one (BundleAllocation.completeAllocations k m)
    (fun A ↦ {ω : (i : followers hsurj) → Fin m → Bool |
      IsPROP d g (groupRandomVal hsurj ω) A}) hsum_lt
  refine ⟨groupRandomVal hsurj ω, fun A hP ↦ ?_⟩
  have hmem : A ∈ BundleAllocation.completeAllocations k m :=
    BundleAllocation.mem_completeAllocations_iff.mpr hP.isComplete
  exact hω A hmem hP

/-- Asymptotic constant bound for `propnewThreshold (propnewNumItems nmin k) k`:
`(1 / √(8 e^96)) * √(nmin / ln k) ≤ propnewThreshold (propnewNumItems nmin k) k`. -/
theorem propnewThreshold_ge_const {k nmin : ℕ} (hk4 : 4 ≤ k)
    (hnmin : 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (nmin : ℝ)) :
    (1 / Real.sqrt (8 * Real.exp 96)) * Real.sqrt ((nmin : ℝ) / Real.log (k : ℝ)) ≤
      propnewThreshold (propnewNumItems nmin k) k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := log_ge_half_of_two_le (by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hnmin_ge2 : (2 : ℝ) ≤ (nmin : ℝ) := by
    have hexp : (1 : ℝ) ≤ Real.exp 96 := Real.one_le_exp (by norm_num)
    have hksq : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ 32 * Real.exp 96 * Real.log (k : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by nlinarith
    linarith
  have hnmin_ge1_nat : 1 ≤ nmin := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (nmin : ℝ))
  have hnmin1_cast : ((nmin - 1 : ℕ) : ℝ) = (nmin : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hnmin_ge1_nat
  set X : ℝ := ((nmin - 1 : ℕ) : ℝ) * (k : ℝ) / (2 * Real.exp 96 * Real.log (k : ℝ))
  have hden : 0 < 2 * Real.exp 96 * Real.log (k : ℝ) := by positivity
  have hX_ge2 : (2 : ℝ) ≤ X := by
    change 2 ≤ ((nmin - 1 : ℕ) : ℝ) * (k : ℝ) / (2 * Real.exp 96 * Real.log (k : ℝ))
    rw [le_div_iff₀ hden, hnmin1_cast]
    have h1 : 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤ (nmin : ℝ) - 1 := by linarith
    have hksq : (16 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hel_pos : 0 < Real.exp 96 * Real.log (k : ℝ) := by positivity
    have h2 : 4 * Real.exp 96 * Real.log (k : ℝ) ≤ (nmin : ℝ) - 1 := by nlinarith
    nlinarith
  have hm_ge_half : X / 2 ≤ (propnewNumItems nmin k : ℝ) := by
    have hlt := Nat.sub_one_lt_floor X
    change X / 2 ≤ (Nat.floor X : ℝ)
    linarith
  have hdiv_ge : (nmin : ℝ) / (8 * Real.exp 96 * Real.log (k : ℝ)) ≤
      (propnewNumItems nmin k : ℝ) / (k : ℝ) := by
    have hX_div : X / (2 * (k : ℝ)) =
        ((nmin - 1 : ℕ) : ℝ) / (4 * Real.exp 96 * Real.log (k : ℝ)) := by
      simp only [X]; field_simp; ring
    have hn_half : (nmin : ℝ) / 2 ≤ ((nmin - 1 : ℕ) : ℝ) := by rw [hnmin1_cast]; linarith
    calc (nmin : ℝ) / (8 * Real.exp 96 * Real.log (k : ℝ))
        = ((nmin : ℝ) / 2) / (4 * Real.exp 96 * Real.log (k : ℝ)) := by ring
      _ ≤ ((nmin - 1 : ℕ) : ℝ) / (4 * Real.exp 96 * Real.log (k : ℝ)) := by gcongr
      _ = X / (2 * (k : ℝ)) := hX_div.symm
      _ = (X / 2) / (k : ℝ) := by ring
      _ ≤ (propnewNumItems nmin k : ℝ) / (k : ℝ) := by gcongr
  have hsq : (1 / Real.sqrt (8 * Real.exp 96)) * Real.sqrt ((nmin : ℝ) / Real.log (k : ℝ)) =
      Real.sqrt ((nmin : ℝ) / (8 * Real.exp 96 * Real.log (k : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [hsq, propnewThreshold]
  exact Real.sqrt_le_sqrt hdiv_ge

/-- Theorem 5 (`thm:propnew`, `main.tex:449-451`): there exists an absolute constant `c > 0` such
that for every set of `n` agents partitioned into `k ≥ 4` groups with group sizes
`n_h ≥ 1 + 32 e^96 k² ln k`, there exists an additive valuation profile over `m` items admitting
no `PROP d` allocation for `d = c * √(min(n₁, ..., nₖ) / ln k)`. -/
theorem thm_propnew :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) (hk4 : 4 ≤ k) (groupSize : Fin k → ℕ),
      (∀ h : Fin k, 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤
        (groupSize h : ℝ)) →
      ∀ g : Fin n → Fin k, HasGroupSizes groupSize g →
        ∃ (m : ℕ) (W : AdditiveValuation n m ℝ),
          ∀ A : BundleAllocation k m,
            ¬ IsPROP
              (c * Real.sqrt ((groupMin groupSize (by omega) : ℝ) / Real.log (k : ℝ))) g W A := by
  refine ⟨1 / Real.sqrt (8 * Real.exp 96), by positivity, fun k n hk4 groupSize hmin g hg ↦ ?_⟩
  have hk_pos : 0 < k := by omega
  have hmin_nmin : 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤
      (groupMin groupSize hk_pos : ℝ) := by
    obtain ⟨h₀, -, hh₀⟩ :=
      Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) groupSize
    have : groupMin groupSize hk_pos = groupSize h₀ := hh₀
    rw [this]
    exact hmin h₀
  obtain ⟨W, hW⟩ := exists_val_no_propnew hk4 groupSize hmin g hg
  exact ⟨propnewNumItems (groupMin groupSize hk_pos) k, W,
    fun A hA ↦ hW A (hA.mono (propnewThreshold_ge_const hk4 hmin_nmin))⟩

/-- Corollary of Theorem 5 in terms of `prop groupSize` (`PROP(n₁, ..., nₖ)`). -/
theorem propnew_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (hk4 : 4 ≤ k) (groupSize : Fin k → ℕ),
      (∀ h : Fin k, 1 + 32 * Real.exp 96 * (k : ℝ) ^ 2 * Real.log (k : ℝ) ≤
        (groupSize h : ℝ)) →
      ENNReal.ofReal
        (c * Real.sqrt ((groupMin groupSize (by omega) : ℝ) / Real.log (k : ℝ))) ≤
        prop groupSize := by
  obtain ⟨c, hc, hthm⟩ := thm_propnew
  refine ⟨c, hc, fun k hk4 groupSize hmin ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_groupAssignment_of_sizes groupSize
  obtain ⟨_, W, hW⟩ := hthm k (∑ h : Fin k, groupSize h) hk4 groupSize hmin g hg
  exact le_prop_of_no_alloc hg W hW

end Papers.arxiv_2502_10516
