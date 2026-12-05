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
public import Papers.arxiv_2502_10516.ReverseChernoff

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group Leader-Follower Construction and Envy-Freeness Lower Bound

This module formalizes the shared leader-follower random valuation construction
(`main.tex:460`) and Section 4.1 (`Proof of Theorem thm:ef`, `main.tex:441-443, 464-539`) of
Caragiannis–Larsen–Shyam (`arXiv:2502.10516`).

## Main definitions

- `Papers.arxiv_2502_10516.pickLeader`, `leaders`, `followers`, `groupRandomVal`: the
  leader-follower decomposition of agents partitioned into `k` non-empty groups and the random
  binary valuation profile where group leaders value every item at `1` and non-leaders draw
  independent fair-coin `{0, 1}` valuations (`main.tex:460`).
- `Papers.arxiv_2502_10516.efNumItems`, `efThreshold`, `IsEFBalancedAlloc`, `efEvent`:
  parameters, balanced allocation class `𝒜`, and follower events `ℰ_i(A)` (`main.tex:465-477`).

## Main results

- `Papers.arxiv_2502_10516.ef_reverseChernoff_params`: Claim (`claim:use-reverse-Chernoff`,
  `main.tex:504-510`).
- `Papers.arxiv_2502_10516.ef_event_prob_lt`: Lemma 4 (`lem:ef-bound`, `main.tex:479-532`).
- `Papers.arxiv_2502_10516.thm_ef`, `ef_lower_bound`: Theorem 3 (`thm:ef`,
  `main.tex:441-443`).
-/

public section

namespace Papers.arxiv_2502_10516

open Cslib.GameTheory.FairDivision.Indivisible
open scoped ENNReal

/-! ### Shared leader-follower construction (`main.tex:460`) -/

/-- Canonical group leader selected for group `h : Fin k` when `g : Fin n → Fin k` is
surjective (every group is non-empty; `main.tex:460`). -/
noncomputable def pickLeader {n k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) (h : Fin k) : Fin n :=
  (hsurj h).choose

/-- The selected leader of group `h` belongs to group `h`. -/
theorem group_pickLeader {n k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) (h : Fin k) :
    g (pickLeader hsurj h) = h :=
  (hsurj h).choose_spec

/-- `pickLeader hsurj` is injective because leaders belong to distinct groups. -/
theorem pickLeader_injective {n k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) :
    Function.Injective (pickLeader hsurj) := by
  intro h₁ h₂ heq
  have := congrArg g heq
  rwa [group_pickLeader hsurj, group_pickLeader hsurj] at this

/-- Set `L` of the `k` group leaders (`main.tex:460`). -/
noncomputable def leaders {n k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) : Finset (Fin n) :=
  Finset.univ.image (pickLeader hsurj)

/-- Set `F = [n] \ L` of non-leader agents (`main.tex:460`). -/
noncomputable def followers {n k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) : Finset (Fin n) :=
  Finset.univ \ leaders hsurj

/-- There are exactly `k` group leaders. -/
theorem card_leaders {n k : ℕ} {g : Fin n → Fin k} (hsurj : Function.Surjective g) :
    (leaders hsurj).card = k := by
  classical
  rw [leaders, Finset.card_image_of_injective _ (pickLeader_injective hsurj),
    Finset.card_univ, Fintype.card_fin]

/-- There are exactly `n - k` non-leader agents. -/
theorem card_followers {n k : ℕ} {g : Fin n → Fin k} (hsurj : Function.Surjective g) :
    (followers hsurj).card = n - k := by
  classical
  rw [followers, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_leaders]

/-- Membership characterization of `followers`: an agent belongs to `followers hsurj` iff it is
not the selected leader of any group. -/
theorem mem_followers_iff {n k : ℕ} {g : Fin n → Fin k} (hsurj : Function.Surjective g)
    {i : Fin n} :
    i ∈ followers hsurj ↔ ∀ h : Fin k, i ≠ pickLeader hsurj h := by
  simp only [followers, leaders, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and,
    not_exists]
  constructor
  · intro h c heq; exact h c heq.symm
  · intro h c heq; exact h c heq.symm

/-- Random binary valuation profile induced by coin tosses `ω : followers hsurj → Fin m → Bool`:
group leaders value every item at `1`, while non-leader `i ∈ F` values item `j` at `1` iff
`ω i j = true` (`main.tex:460`). -/
noncomputable def groupRandomVal {n m k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g)
    (ω : (i : followers hsurj) → Fin m → Bool) : AdditiveValuation n m ℝ where
  weight i j :=
    if hi : i ∈ followers hsurj then
      if ω ⟨i, hi⟩ j = true then 1 else 0
    else
      1
  weight_nonneg i j := by
    split_ifs <;> norm_num

/-- Every item weight in `groupRandomVal` is at most `1`. -/
theorem groupRandomVal_weight_le_one {n m k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g)
    (ω : (i : followers hsurj) → Fin m → Bool) (i : Fin n) (j : Fin m) :
    (groupRandomVal hsurj ω).weight i j ≤ 1 := by
  simp only [groupRandomVal]
  split_ifs <;> norm_num

/-- Each group leader values any bundle `T` at its cardinality `|T|`. -/
theorem groupRandomVal_leader_bundleVal {n m k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g)
    (ω : (i : followers hsurj) → Fin m → Bool) (h : Fin k) (T : Finset (Fin m)) :
    (groupRandomVal hsurj ω).bundleVal (pickLeader hsurj h) T = (T.card : ℝ) := by
  have hnotF : pickLeader hsurj h ∉ followers hsurj := by
    simp only [followers, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, leaders]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ h)
  simp only [AdditiveValuation.bundleVal, groupRandomVal, hnotF, ↓reduceDIte, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- Each follower `i : followers hsurj` values any bundle `T` at `countTrue T (ω i)`. -/
theorem groupRandomVal_follower_bundleVal {n m k : ℕ} {g : Fin n → Fin k}
    (hsurj : Function.Surjective g)
    (ω : (i : followers hsurj) → Fin m → Bool) (i : followers hsurj) (T : Finset (Fin m)) :
    (groupRandomVal hsurj ω).bundleVal i.1 T = (countTrue T (ω i) : ℝ) := by
  classical
  simp only [AdditiveValuation.bundleVal, groupRandomVal, i.2, ↓reduceDIte,
    countTrue_eq_card_filter]
  rw [Finset.sum_boole]

/-- Surjectivity of `g : Fin n → Fin k` follows from positive group sizes. -/
theorem surjective_of_hasGroupSizes_pos {n k : ℕ} {groupSize : Fin k → ℕ} {g : Fin n → Fin k}
    (hg : HasGroupSizes groupSize g) (hpos : ∀ h : Fin k, 1 ≤ groupSize h) :
    Function.Surjective g := by
  intro h
  have hcard : 0 < (Finset.univ.filter fun i ↦ g i = h).card := by
    rw [hg.card_eq h]; exact hpos h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Total number of agents equals the sum of group sizes. -/
theorem card_eq_sum_groupSizes {n k : ℕ} {groupSize : Fin k → ℕ} {g : Fin n → Fin k}
    (hg : HasGroupSizes groupSize g) :
    n = ∑ h : Fin k, groupSize h := by
  have h1 : (Finset.univ : Finset (Fin n)).card =
      ∑ h : Fin k, (Finset.univ.filter fun i : Fin n ↦ g i = h).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun h _ ↦ hg.card_eq h

/-- Canonical group assignment `g : Fin (∑ h, groupSize h) → Fin k` realizing any prescribed
group sizes `groupSize : Fin k → ℕ`. -/
theorem exists_groupAssignment_of_sizes {k : ℕ} (groupSize : Fin k → ℕ) :
    ∃ g : Fin (∑ h : Fin k, groupSize h) → Fin k, HasGroupSizes groupSize g := by
  set n := ∑ h : Fin k, groupSize h
  have hcard : Fintype.card ((h : Fin k) × Fin (groupSize h)) = n := by
    rw [Fintype.card_sigma]
    simp [n]
  let e : Fin n ≃ (h : Fin k) × Fin (groupSize h) :=
    (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, hasGroupSizes_iff.mpr fun h ↦ ?_⟩
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (e i).1 = h).card =
      (Finset.univ : Finset (Fin (groupSize h))).card := by
    refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
    · exact cast (congrArg (fun x ↦ Fin (groupSize x)) (Finset.mem_filter.mp hi).2) (e i).2
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (e i₁).1 = h := (Finset.mem_filter.mp hi₁).2
      have h2 : (e i₂).1 = h := (Finset.mem_filter.mp hi₂).2
      apply e.injective
      refine Sigma.ext (h1.trans h2.symm) ?_
      have heq' :
          HEq (cast (congrArg (fun x ↦ Fin (groupSize x)) h1) (e i₁).2)
              (cast (congrArg (fun x ↦ Fin (groupSize x)) h2) (e i₂).2) :=
        heq_of_eq heq
      exact (cast_heq _ _).symm.trans (heq'.trans (cast_heq _ _))
    · intro r _
      refine ⟨e.symm ⟨h, r⟩, ?_, ?_⟩
      · simp
      · have he : e (e.symm ⟨h, r⟩) = ⟨h, r⟩ := e.apply_symm_apply _
        have hfst : (e (e.symm ⟨h, r⟩)).1 = h := by rw [he]
        have : HEq (cast (congrArg (fun x ↦ Fin (groupSize x)) hfst) (e (e.symm ⟨h, r⟩)).2) r :=
          (cast_heq _ _).trans (by rw [he])
        exact eq_of_heq this
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-! ### Section 4.1: Proof of Theorem 3 (`thm:ef`, `main.tex:464-539`) -/

/-- Number of items `m = ⌊(n - k) / (2 e^124 ln k)⌋` in the proof of Theorem 3 (`main.tex:465`). -/
noncomputable def efNumItems (n k : ℕ) : ℕ :=
  Nat.floor ((((n - k : ℕ) : ℝ)) / (2 * Real.exp 124 * Real.log (k : ℝ)))

/-- Target threshold `d = √(m / k)` in the proof of Theorem 3 (`main.tex:465`). -/
noncomputable def efThreshold (m k : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) / (k : ℝ))

/-- Class `𝒜` of complete `k`-allocations whose bundle sizes all lie in `[m / k - d, m / k + d]`
(`main.tex:467-470`). -/
def IsEFBalancedAlloc {m k : ℕ} (d : ℝ) (A : BundleAllocation k m) : Prop :=
  A.IsComplete ∧ ∀ h : Fin k,
    (m : ℝ) / (k : ℝ) - d ≤ ((A.bundle h).card : ℝ) ∧
    ((A.bundle h).card : ℝ) ≤ (m : ℝ) / (k : ℝ) + d

/-- Any `EF d` allocation for `groupRandomVal hsurj ω` belongs to `𝒜` (`main.tex:471`). -/
theorem isEFBalancedAlloc_of_isEF {n m k : ℕ} (hk : 0 < k) {g : Fin n → Fin k}
    (hsurj : Function.Surjective g) (ω : (i : followers hsurj) → Fin m → Bool)
    {d : ℝ} {A : BundleAllocation k m} (hEF : IsEF d g (groupRandomVal hsurj ω) A) :
    IsEFBalancedAlloc d A := by
  refine ⟨hEF.isComplete, fun h ↦ ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h01 := groupRandomVal_weight_le_one hsurj ω
  have hpair : ∀ c₁ c₂ : Fin k, ((A.bundle c₂).card : ℝ) - d ≤ ((A.bundle c₁).card : ℝ) := by
    intro c₁ c₂
    obtain ⟨B, hBcard, hBval⟩ := hEF.exists_remove (pickLeader hsurj c₁) c₂
    rw [group_pickLeader hsurj] at hBval
    have hsub := bundleVal_sdiff_ge_sub_card h01 (pickLeader hsurj c₁) (A.bundle c₂) B
    rw [groupRandomVal_leader_bundleVal, groupRandomVal_leader_bundleVal] at hBval hsub
    linarith
  have hsum : ∑ c : Fin k, ((A.bundle c).card : ℝ) = (m : ℝ) := by
    rw [← Nat.cast_sum, sum_card_bundle_of_isComplete hEF.isComplete]
  constructor
  · have hlo := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hpair h c
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum] at hlo
    have hdiv : (m : ℝ) / (k : ℝ) ≤ ((A.bundle h).card : ℝ) + d :=
      (div_le_iff₀ hkpos).mpr (by nlinarith)
    linarith
  · have hhi := Finset.sum_le_sum (s := Finset.univ) fun c _ ↦ hpair c h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hhi
    have hdiv : ((A.bundle h).card : ℝ) - d ≤ (m : ℝ) / (k : ℝ) :=
      (le_div_iff₀ hkpos).mpr (by nlinarith)
    linarith

/-- Single-agent event `ℰ_i(A)` (`main.tex:473-477`): for a follower in group `g_i`,
`v(A_{g_i}) ≥ v(A_h) - d` for every `h : Fin k`. -/
def efAgentEvent {m k : ℕ} (d : ℝ) (A : BundleAllocation k m) (gi : Fin k) :
    Set (Fin m → Bool) :=
  {row | ∀ h : Fin k, (countTrue (A.bundle h) row : ℝ) - d ≤ (countTrue (A.bundle gi) row : ℝ)}

/-- Claim (`claim:use-reverse-Chernoff`, `main.tex:504-510`): for `A ∈ 𝒜` with
`d = √(m / k) ≥ 11`, setting `ε = 5 d / |A_{g(i)}|` satisfies `0 < ε`, `ε ≤ 1 / 2`, and
`6 ≤ ε² |A_{g(i)}|`. -/
theorem ef_reverseChernoff_params {m k : ℕ} (hk : 0 < k) {A : BundleAllocation k m}
    (hd11 : 11 ≤ efThreshold m k) (hbal : IsEFBalancedAlloc (efThreshold m k) A) (gi : Fin k) :
    let d := efThreshold m k
    let t := (A.bundle gi).card
    let ε := 5 * d / (t : ℝ)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 6 ≤ ε ^ 2 * (t : ℝ) := by
  intro d t ε
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_pos : 0 < d := by linarith
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hm_ge : 11 * d ≤ (m : ℝ) / (k : ℝ) := by nlinarith
  obtain ⟨ht_lo, ht_hi⟩ := hbal.2 gi
  have ht_ge10d : 10 * d ≤ (t : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hε0 : 0 < ε := div_pos (by linarith) ht_pos
  have hε1 : ε ≤ 1 / 2 := by
    change 5 * d / (t : ℝ) ≤ 1 / 2
    rw [div_le_iff₀ ht_pos]; linarith
  have ht_le : (t : ℝ) ≤ 12 / 11 * ((m : ℝ) / (k : ℝ)) := by linarith
  have hεt : 6 ≤ ε ^ 2 * (t : ℝ) := by
    have hsimp : ε ^ 2 * (t : ℝ) = 25 * ((m : ℝ) / (k : ℝ)) / (t : ℝ) := by
      simp only [ε]; rw [← hdsq]; field_simp; ring
    rw [hsimp, le_div_iff₀ ht_pos]
    linarith
  exact ⟨hε0, hε1, hεt⟩

/-- Lemma 4 (`lem:ef-bound`, `main.tex:479-532`): for `k ≥ 2`, `A ∈ 𝒜`, `d = √(m / k) ≥ 11`,
and any group `gi : Fin k`, `Pr[ℰ_i(A)] < exp (-(1 / 2) * exp (-124))`. -/
theorem ef_event_prob_lt {m k : ℕ} (hk2 : 2 ≤ k) {A : BundleAllocation k m}
    (hd11 : 11 ≤ efThreshold m k) (hbal : IsEFBalancedAlloc (efThreshold m k) A) (gi : Fin k) :
    uniformProb (efAgentEvent (efThreshold m k) A gi) < Real.exp (-(1 / 2) * Real.exp (-124)) := by
  set d := efThreshold m k
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hd_pos : 0 < d := by linarith
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  -- Pick another group `hstar ≠ gi` (exists since `k ≥ 2`)
  have hex : ∃ hstar : Fin k, hstar ≠ gi := by
    by_cases h0 : gi.val = 0
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      have h1 := congrArg Fin.val heq
      simp only [h0] at h1
      omega
    · exact ⟨⟨0, hk_pos⟩, fun heq ↦ h0 (congrArg Fin.val heq).symm⟩
  obtain ⟨hstar, hne⟩ := hex
  set S₁ : Finset (Fin m) := A.bundle gi
  set S₂ : Finset (Fin m) := A.bundle hstar
  have hdisj : Disjoint S₁ S₂ := A.pairwiseDisjoint hne.symm
  let E₁ : Set ((j : S₁) → Bool) :=
    {f | ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤
      (S₂.card : ℝ) / 2 - 3 * d / 2}
  let E₂ : Set ((j : S₂) → Bool) :=
    {f | (S₂.card : ℝ) / 2 ≤ ((Finset.univ.filter fun j : S₂ ↦ f j = true).card : ℝ)}
  -- Step 1: Lower bound `uniformProb E₁ > exp (-124)` via Reverse Chernoff
  have hE1_gt : Real.exp (-124) < uniformProb E₁ := by
    set t := S₁.card
    set ε := 5 * d / (t : ℝ)
    obtain ⟨hε0, hε1, hεt⟩ := ef_reverseChernoff_params hk_pos hd11 hbal gi
    obtain ⟨ht1_lo, ht1_hi⟩ := hbal.2 gi
    obtain ⟨ht2_lo, _⟩ := hbal.2 hstar
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : 11 * d ≤ (m : ℝ) / (k : ℝ) := by nlinarith
      linarith
    have hsub : {f : (j : S₁) → Bool |
        ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} ⊆ E₁ := by
      intro f hf
      simp only [E₁, Set.mem_ofPred_eq] at hf ⊢
      have h1 : (t : ℝ) / 2 * (1 - ε) = (t : ℝ) / 2 - 5 * d / 2 := by
        simp only [ε]; field_simp
      rw [h1] at hf
      linarith
    have hrc : Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) ≤ uniformProb E₁ := by
      calc Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2))
          ≤ (ProbabilityTheory.binomial t halfUnit).real
              {c : ℕ | (c : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)} := reverseChernoff_le hε0 hε1 hεt
        _ = uniformProb {f : (j : S₁) → Bool |
              ((Finset.univ.filter fun j : S₁ ↦ f j = true).card : ℝ) ≤
                (t : ℝ) / 2 * (1 - ε)} := by
            symm
            exact uniformProb_sub_countTrue_eq_binomial S₁
              {c : ℕ | (c : ℝ) ≤ (t : ℝ) / 2 * (1 - ε)}
        _ ≤ uniformProb E₁ := uniformProb_mono hsub
    have hexp_lt : 9 * ε ^ 2 * (t : ℝ) / 2 < 124 := by
      have hsimp : 9 * ε ^ 2 * (t : ℝ) / 2 = 225 * d ^ 2 / (2 * (t : ℝ)) := by
        simp only [ε]; field_simp; ring
      rw [hsimp, div_lt_iff₀ (by positivity)]
      have ht_lb : (10 / 11 : ℝ) * d ^ 2 ≤ (t : ℝ) := by nlinarith
      nlinarith
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_le hrc
  -- Step 2: Lower bound `uniformProb E₂ ≥ 1 / 2`
  have hE2_ge : (1 / 2 : ℝ) ≤ uniformProb E₂ := by
    rw [show uniformProb E₂ =
        (ProbabilityTheory.binomial S₂.card halfUnit).real {c : ℕ | (S₂.card : ℝ) / 2 ≤ (c : ℝ)}
        from uniformProb_sub_countTrue_eq_binomial S₂ {c : ℕ | (S₂.card : ℝ) / 2 ≤ (c : ℝ)}]
    exact binomial_half_ge_half S₂.card
  -- Step 3: Disjointness implies `E₁ ∧ E₂` contradicts `efAgentEvent`
  let badBoth : Set (Fin m → Bool) :=
    {row | (fun j : S₁ ↦ row j.1) ∈ E₁ ∧ (fun j : S₂ ↦ row j.1) ∈ E₂}
  have hsub_compl : efAgentEvent d A gi ⊆ badBothᶜ := by
    intro row hrow hbad
    simp only [efAgentEvent, Set.mem_ofPred_eq] at hrow
    simp only [badBoth, E₁, E₂, Set.mem_ofPred_eq] at hbad
    have hcnt : ∀ (S : Finset (Fin m)),
        (Finset.univ.filter fun j : S ↦ row j.1 = true).card = countTrue S row := by
      intro S
      rw [countTrue_eq_card_filter]
      refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
      · intro j hj
        exact ⟨⟨j, (Finset.mem_filter.mp hj).1⟩, by simp [(Finset.mem_filter.mp hj).2], rfl⟩
    rw [hcnt S₁] at hbad
    rw [hcnt S₂] at hbad
    have hEF_h := hrow hstar
    linarith
  have hboth_gt : (1 / 2 : ℝ) * Real.exp (-124) < uniformProb badBoth := by
    rw [uniformProb_disjoint_pair_inter S₁ S₂ hdisj E₁ E₂]
    have hexp_pos : (0 : ℝ) < Real.exp (-124) := Real.exp_pos _
    nlinarith
  calc uniformProb (efAgentEvent d A gi)
      ≤ uniformProb badBothᶜ := uniformProb_mono hsub_compl
    _ = 1 - uniformProb badBoth := uniformProb_compl badBoth
    _ < 1 - (1 / 2 : ℝ) * Real.exp (-124) := by linarith
    _ ≤ Real.exp (-(1 / 2) * Real.exp (-124)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.exp (-124))]

/-- Exact probabilistic lower bound in Theorem 3 (`main.tex:441-443, 464-539`):
for `k ≥ 2`, `n ≥ k + 242 e^124 k ln k`, and any surjective group partition `g : Fin n → Fin k`,
with `m = efNumItems n k` and `d = efThreshold m k`, there exists an additive valuation profile
admitting no `EF d` allocation. -/
theorem exists_val_no_ef {k n : ℕ} (hk2 : 2 ≤ k)
    (hn : (k : ℝ) + 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ))
    (g : Fin n → Fin k) (hsurj : Function.Surjective g) :
    ∃ W : AdditiveValuation n (efNumItems n k) ℝ,
      ∀ A : BundleAllocation k (efNumItems n k),
        ¬ IsEF (efThreshold (efNumItems n k) k) g W A := by
  classical
  have hk_pos : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hkn : k < n := by
    have hpos3 : 0 < 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hnk_pos : 0 < n - k := by omega
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  set m := efNumItems n k
  set d := efThreshold m k
  have hm_ge : (121 * k : ℕ) ≤ m := by
    refine Nat.le_floor ?_
    have hden : (0 : ℝ) < 2 * Real.exp 124 * Real.log (k : ℝ) := by positivity
    rw [le_div_iff₀ hden, hnk_cast]
    push_cast
    nlinarith
  have hm_le : (m : ℝ) ≤ ((n - k : ℕ) : ℝ) / (2 * Real.exp 124 * Real.log (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hd11 : 11 ≤ d := by
    have h1 : (121 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      have hge : ((121 * k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      push_cast at hge
      exact hge
    calc (11 : ℝ) = Real.sqrt (11 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((m : ℝ) / (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  -- For each complete allocation A, Pr[IsEF d g (groupRandomVal hsurj ω) A] < k^{-m}
  have halloc_bound : ∀ A : BundleAllocation k m, A.IsComplete →
      uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
        IsEF d g (groupRandomVal hsurj ω) A} < ((k : ℝ) ^ m)⁻¹ := by
    intro A _
    by_cases hbal : IsEFBalancedAlloc d A
    · have hsub : {ω : (i : followers hsurj) → Fin m → Bool |
          IsEF d g (groupRandomVal hsurj ω) A} ⊆
          {ω : (i : followers hsurj) → Fin m → Bool |
            ∀ i : followers hsurj, ω i ∈ efAgentEvent d A (g i.1)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        intro i h
        obtain ⟨B, hBcard, hBval⟩ := hω.exists_remove i.1 h
        have hsub' := bundleVal_sdiff_ge_sub_card (groupRandomVal_weight_le_one hsurj ω)
          i.1 (A.bundle h) B
        rw [groupRandomVal_follower_bundleVal, groupRandomVal_follower_bundleVal] at hBval hsub'
        linarith
      have hpi : uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
            ∀ i : followers hsurj, ω i ∈ efAgentEvent d A (g i.1)} =
          ∏ i : followers hsurj, uniformProb (efAgentEvent d A (g i.1)) :=
        uniformProb_pi_iInter (fun i : followers hsurj ↦ efAgentEvent d A (g i.1))
      have hneF : (Finset.univ : Finset (followers hsurj)).Nonempty := by
        have hcard : 0 < Fintype.card (followers hsurj) := by
          rw [Fintype.card_coe, card_followers]; exact hnk_pos
        exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hcard)
      have hprod_lt : ∏ i : followers hsurj, uniformProb (efAgentEvent d A (g i.1)) <
          ∏ _i : followers hsurj, Real.exp (-(1 / 2) * Real.exp (-124)) :=
        prod_lt_prod_of_nonneg_of_lt hneF (fun i _ ↦ uniformProb_nonneg _)
          (fun i _ ↦ ef_event_prob_lt hk2 hd11 hbal (g i.1))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_followers,
        ← Real.exp_nat_mul] at hprod_lt
      have hle_km : Real.exp (((n - k : ℕ) : ℝ) * (-(1 / 2) * Real.exp (-124))) ≤
          ((k : ℝ) ^ m)⁻¹ := by
        have hkm : ((k : ℝ) ^ m)⁻¹ = Real.exp (-((m : ℝ) * Real.log (k : ℝ))) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hkpos]
        rw [hkm]
        refine Real.exp_le_exp.mpr ?_
        have hden : (0 : ℝ) < 2 * Real.exp 124 * Real.log (k : ℝ) := by positivity
        have hm_mul : (m : ℝ) * (2 * Real.exp 124 * Real.log (k : ℝ)) ≤ ((n - k : ℕ) : ℝ) :=
          (le_div_iff₀ hden).mp hm_le
        have hexp_inv : Real.exp 124 * Real.exp (-124) = 1 := by
          rw [← Real.exp_add]; simp
        have hprod := mul_le_mul_of_nonneg_right hm_mul (Real.exp_pos (-124)).le
        have hsimp : (m : ℝ) * (2 * Real.exp 124 * Real.log (k : ℝ)) * Real.exp (-124) =
            2 * ((m : ℝ) * Real.log (k : ℝ)) := by
          calc (m : ℝ) * (2 * Real.exp 124 * Real.log (k : ℝ)) * Real.exp (-124)
              = 2 * (m : ℝ) * Real.log (k : ℝ) * (Real.exp 124 * Real.exp (-124)) := by ring
            _ = 2 * ((m : ℝ) * Real.log (k : ℝ)) := by rw [hexp_inv]; ring
        rw [hsimp] at hprod
        linarith
      exact (uniformProb_mono hsub).trans_lt (by rw [hpi]; exact hprod_lt.trans_le hle_km)
    · have hempty : {ω : (i : followers hsurj) → Fin m → Bool |
          IsEF d g (groupRandomVal hsurj ω) A} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hEF
        exact hbal (isEFBalancedAlloc_of_isEF hk_pos hsurj ω hEF)
      rw [hempty, uniformProb_eq_card_div]
      simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      positivity
  -- Union bound over all k^m complete allocations
  have hsum_lt : ∑ A ∈ BundleAllocation.completeAllocations k m,
      uniformProb {ω : (i : followers hsurj) → Fin m → Bool |
        IsEF d g (groupRandomVal hsurj ω) A} < 1 := by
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
      IsEF d g (groupRandomVal hsurj ω) A}) hsum_lt
  refine ⟨groupRandomVal hsurj ω, fun A hEF ↦ ?_⟩
  have hmem : A ∈ BundleAllocation.completeAllocations k m :=
    BundleAllocation.mem_completeAllocations_iff.mpr hEF.isComplete
  exact hω A hmem hEF

/-- Asymptotic constant bound for `efThreshold (efNumItems n k) k`:
`(1 / √(8 e^124)) * √(n / (k ln k)) ≤ efThreshold (efNumItems n k) k`. -/
theorem efThreshold_ge_const {k n : ℕ} (hk2 : 2 ≤ k)
    (hn : (k : ℝ) + 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ)) :
    (1 / Real.sqrt (8 * Real.exp 124)) * Real.sqrt ((n : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) ≤
      efThreshold (efNumItems n k) k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := by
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
  have hkn : k ≤ n := by
    have hpos3 : 0 < 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) := by positivity
    have : (k : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hn_half : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
    rw [hnk_cast]
    have hexp : (1 : ℝ) ≤ Real.exp 124 := Real.one_le_exp (by norm_num)
    have hmul : (k : ℝ) ≤ 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ 242 * Real.exp 124 * Real.log (k : ℝ) := by nlinarith
      nlinarith
    linarith
  set X : ℝ := ((n - k : ℕ) : ℝ) / (2 * Real.exp 124 * Real.log (k : ℝ))
  have hden : 0 < 2 * Real.exp 124 * Real.log (k : ℝ) := by positivity
  have hX_ge2 : (2 : ℝ) ≤ X := by
    change 2 ≤ ((n - k : ℕ) : ℝ) / (2 * Real.exp 124 * Real.log (k : ℝ))
    rw [le_div_iff₀ hden, hnk_cast]
    nlinarith
  have hm_ge_half : X / 2 ≤ (efNumItems n k : ℝ) := by
    have hlt := Nat.sub_one_lt_floor X
    change X / 2 ≤ (Nat.floor X : ℝ)
    linarith
  have hdiv_ge : (n : ℝ) / (8 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ)) ≤
      (efNumItems n k : ℝ) / (k : ℝ) := by
    have hX_div : X / (2 * (k : ℝ)) =
        ((n - k : ℕ) : ℝ) / (4 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ)) := by
      simp only [X]; field_simp; ring
    calc (n : ℝ) / (8 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ))
        = ((n : ℝ) / 2) / (4 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ)) := by ring
      _ ≤ ((n - k : ℕ) : ℝ) / (4 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ)) := by gcongr
      _ = X / (2 * (k : ℝ)) := hX_div.symm
      _ = (X / 2) / (k : ℝ) := by ring
      _ ≤ (efNumItems n k : ℝ) / (k : ℝ) := by gcongr
  have hsq : (1 / Real.sqrt (8 * Real.exp 124)) *
        Real.sqrt ((n : ℝ) / ((k : ℝ) * Real.log (k : ℝ))) =
      Real.sqrt ((n : ℝ) / (8 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [hsq, efThreshold]
  exact Real.sqrt_le_sqrt hdiv_ge

/-- Theorem 3 (`thm:ef`, `main.tex:441-443`): there exists an absolute constant `c > 0` such
that for every integer `k ≥ 2`, `n ≥ k + 242 e^124 k ln k`, and every partition `g : Fin n → Fin k`
of `n` agents into `k` non-empty groups, there exists an additive valuation profile over `m` items
admitting no `EF d` allocation for `d = c * √(n / (k ln k))`. -/
theorem thm_ef :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 2 ≤ k →
      (k : ℝ) + 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
      ∀ g : Fin n → Fin k, Function.Surjective g →
        ∃ (m : ℕ) (W : AdditiveValuation n m ℝ),
          ∀ A : BundleAllocation k m,
            ¬ IsEF (c * Real.sqrt ((n : ℝ) / ((k : ℝ) * Real.log (k : ℝ)))) g W A := by
  refine ⟨1 / Real.sqrt (8 * Real.exp 124), by positivity, fun k n hk2 hn g hsurj ↦ ?_⟩
  obtain ⟨W, hW⟩ := exists_val_no_ef hk2 hn g hsurj
  exact ⟨efNumItems n k, W, fun A hA ↦ hW A (hA.mono (efThreshold_ge_const hk2 hn))⟩

/-- Corollary of Theorem 3 in terms of `ef groupSize` (`EF(n₁, ..., nₖ)`). -/
theorem ef_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (groupSize : Fin k → ℕ), 2 ≤ k →
      (∀ h : Fin k, 1 ≤ groupSize h) →
      (k : ℝ) + 242 * Real.exp 124 * (k : ℝ) * Real.log (k : ℝ) ≤
        ((∑ h : Fin k, groupSize h : ℕ) : ℝ) →
      ENNReal.ofReal
        (c * Real.sqrt (((∑ h : Fin k, groupSize h : ℕ) : ℝ) / ((k : ℝ) * Real.log (k : ℝ)))) ≤
        ef groupSize := by
  obtain ⟨c, hc, hthm⟩ := thm_ef
  refine ⟨c, hc, fun k groupSize hk2 hpos hsum ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_groupAssignment_of_sizes groupSize
  have hsurj : Function.Surjective g := surjective_of_hasGroupSizes_pos hg hpos
  obtain ⟨_, W, hW⟩ := hthm k (∑ h : Fin k, groupSize h) hk2 hsum g hsurj
  exact le_ef_of_no_alloc hg W hW

end Papers.arxiv_2502_10516
