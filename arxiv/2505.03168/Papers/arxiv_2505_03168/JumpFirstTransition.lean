module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03168.FirstTransitionLimits
public import Papers.arxiv_2505_03168.JumpProcesses

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.MarkovChain.Visits

/-!
# Continuous-Time First Transition Convergence and Countable `ℕ` Jump Benchmark

Formalizes Proposition 5 from Section 5 of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov
Chain Expectations and the Key Role of Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 724–750) and applies Propositions 4
and 5 to a countably infinite `ℕ` Markov jump truncation benchmark (`truncNatResetStepQ →
natResetStepQ`), under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

private lemma ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, f j = f 0 + ∑' i : ℕ, f (i + 1) := by
  simpa using (CompleteLattice.summable (f := fun n ↦ f (n + 1))).sum_add_tsum_nat_add'.symm

private lemma measurableSet_lt_hittingAfter {S : Type*} [MeasurableSpace S] {A : Set S}
    (hA : MeasurableSet A) (m k : ℕ) :
    MeasurableSet {ξ : ℕ → S | (k : WithTop ℕ) < hittingAfter (fun n w ↦ w n) A m ξ} :=
  (measurableSet_Ioi (a := (k : WithTop ℕ))).preimage (measurable_hittingAfter_coord hA m)

private lemma jumpTransitionKernel_dirac_of_rate_zero {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    {z : S} (hz : jumpHoldingRate Q z = 0) {t : ℝ} (ht : 0 ≤ t) :
    jumpTransitionKernel Q t z = Measure.dirac z := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact jumpTransitionKernel_apply_of_nonpos Q le_rfl z
  · rw [jumpTransitionKernel_apply_of_pos Q ht_pos z, Measure.map_congr
      ((ae_jumpSampleLaw_coord_zero Q z).mono fun ω hω0 ↦ (jumpProcessState_eq_of_mem_Ico Q z ω ht
        (by simp) (by simp [jumpSampleEpoch_succ, jumpHoldingTime_def, hω0, hz])).trans hω0),
      Measure.map_const, measure_univ, one_smul]

/-! ### 1. Continuous-Time Excursion Decomposition via the Embedded Chain -/

section ExcursionDecomposition

section Pathwise

variable {S : Type*}

private def stepTerm (Q : S → S → ℝ) (α r : S → ℝ) (ξ : ℕ → S) (k : ℕ) : ℝ≥0∞ :=
  (∏ i ∈ Finset.range k, stepDiscount Q α (ξ i)) * stepReward Q α r (ξ k)

private def ctmcPathReward (Q : S → S → ℝ) (C : Set S) (α r : S → ℝ) (ξ : ℕ → S) : ℝ≥0∞ :=
  ∑' k : ℕ, {ξ | (k : WithTop ℕ) < firstExitTime C ξ}.indicator (stepTerm Q α r · k) ξ

private def truncCtmcPathReward (N : ℕ) (Q : S → S → ℝ) (C : Set S) (α r : S → ℝ)
    (ξ : ℕ → S) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N, {ξ | (k : WithTop ℕ) < firstExitTime C ξ}.indicator (stepTerm Q α r · k) ξ

private def ctmcExcursionPathReward (Q : S → S → ℝ) (C : Set S) (α r : S → ℝ) (x : S)
    (ξ : ℕ → S) : ℝ≥0∞ :=
  ∑' k : ℕ, {ξ | (k : WithTop ℕ) < firstExitTime C ξ ∧
    (k : WithTop ℕ) < firstReturnTime x ξ}.indicator (stepTerm Q α r · k) ξ

private def ctmcExcursionPathDiscount (Q : S → S → ℝ) (C : Set S) (α : S → ℝ) (x : S)
    (ξ : ℕ → S) : ℝ≥0∞ :=
  if firstReturnTime x ξ < firstExitTime C ξ then
    ∏ i ∈ Finset.range (firstReturnTime x ξ).untopA, stepDiscount Q α (ξ i) else 0

private def cylCtmcExcursionDisc (Q : S → S → ℝ) (C : Set S) (α : S → ℝ) (x : S) (m : ℕ)
    (v : Fin (m + 1) → S) : ℝ≥0∞ := by
  classical exact if (1 ≤ m ∧ v (Fin.last m) = x ∧ (∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x) ∧
      ∀ i : Fin (m + 1), v i ∈ C) then ∏ i : Fin m, stepDiscount Q α (v i.castSucc) else 0

private lemma coe_lt_firstExitTime_iff {C : Set S} {ξ : ℕ → S} {m : ℕ} :
    (m : WithTop ℕ) < firstExitTime C ξ ↔ ∀ k ≤ m, ξ k ∈ C := by
  rw [firstExitTime_apply, Nat.cast_withTop, ← not_le, hittingAfter_le_iff]; push Not; simp

private lemma coe_lt_firstExitTime_fin_iff {C : Set S} {ξ : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < firstExitTime C ξ ↔ ∀ i : Fin (j + 1), ξ i.1 ∈ C :=
  coe_lt_firstExitTime_iff.trans ⟨fun h i ↦ h i.1 (by omega), fun h k hk ↦ h ⟨k, by omega⟩⟩

private lemma coe_lt_firstReturnTime_fin_iff {x : S} {ξ : ℕ → S} {j : ℕ} :
    (j : WithTop ℕ) < firstReturnTime x ξ ↔ ∀ i : Fin (j + 1), 1 ≤ i.1 → ξ i.1 ≠ x :=
  coe_lt_firstReturnTime_iff.trans
    ⟨fun h i hi ↦ h i.1 hi (by omega), fun h k hk _ ↦ h ⟨k, by omega⟩ hk⟩

private lemma firstReturnTime_eq_some_fin_iff {x : S} {ξ : ℕ → S} {m : ℕ} :
    firstReturnTime x ξ = WithTop.some m ↔ 1 ≤ m ∧ ξ m = x ∧ ∀ i : Fin m, 1 ≤ i.1 → ξ i.1 ≠ x :=
  firstReturnTime_eq_some_iff.trans ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ h3 i.1 hi i.2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hk1 hkm ↦ h3 ⟨k, hkm⟩ hk1⟩⟩

private lemma cylCtmcExcursionDisc_prefix_iff {C : Set S} {x : S} {m : ℕ} {ξ : ℕ → S} :
    (1 ≤ m ∧ ξ m = x ∧ (∀ i : Fin m, 1 ≤ i.1 → ξ i.1 ≠ x) ∧ ∀ i : Fin (m + 1), ξ i.1 ∈ C) ↔
      firstReturnTime x ξ = WithTop.some m ∧ WithTop.some m < firstExitTime C ξ := by
  rw [firstReturnTime_eq_some_fin_iff, ← Nat.cast_withTop m, coe_lt_firstExitTime_fin_iff]; tauto

private lemma cylCtmcExcursionDisc_ne_zero_iff {Q : S → S → ℝ} {C : Set S} {α : S → ℝ} {x : S}
    {m : ℕ} {v : Fin (m + 1) → S} :
    cylCtmcExcursionDisc Q C α x m v ≠ 0 → 1 ≤ m ∧ v (Fin.last m) = x ∧
      (∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x) ∧ ∀ i : Fin (m + 1), v i ∈ C := by
  dsimp only [cylCtmcExcursionDisc]; split_ifs with h <;> simp_all

private lemma cylCtmcExcursionDisc_le_ret_ite (Q : S → S → ℝ) (C : Set S) {α : S → ℝ}
    (hα : ∀ y, 0 ≤ α y) (x : S) (m : ℕ) (v : Fin (m + 1) → S)
    [Decidable (1 ≤ m ∧ v (Fin.last m) = x ∧ ∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x)] :
    cylCtmcExcursionDisc Q C α x m v ≤
      if 1 ≤ m ∧ v (Fin.last m) = x ∧ ∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x then 1 else 0 := by
  dsimp only [cylCtmcExcursionDisc]; split_ifs with h₁ h₂; exacts
    [Finset.prod_le_one fun _ _ ↦ stepDiscount_le_one (hα _), absurd ⟨h₁.1, h₁.2.1, h₁.2.2.1⟩ h₂,
      bot_le, bot_le]

private lemma ctmcExcursionPathDiscount_eq_tsum_cyl (Q : S → S → ℝ) (C : Set S) (α : S → ℝ)
    (x : S) (ξ : ℕ → S) : ctmcExcursionPathDiscount Q C α x ξ =
      ∑' m : ℕ, cylCtmcExcursionDisc Q C α x m (prefixProj m ξ) := by
  classical simp_rw [cylCtmcExcursionDisc, prefixProj_apply, Fin.last, Fin.val_castSucc,
    Fin.prod_univ_eq_prod_range (fun k ↦ stepDiscount Q α (ξ k)), cylCtmcExcursionDisc_prefix_iff,
    ctmcExcursionPathDiscount]
  split_ifs with hlt
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [tsum_eq_single m fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hm.trans h.1)
        (WithTop.coe_injective.ne hn.symm),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm.symm, hm ▸ hlt⟩ h, ← hm]; rfl
  · exact (tsum_eq_zero_iff.mpr fun _ ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (h.1.symm ▸ h.2) hlt).symm

private lemma exit_indicator_stepTerm_add {m : ℕ} {Q : S → S → ℝ} {C : Set S} {α r : S → ℝ}
    {ξ : ℕ → S} (hm : ∀ k < m, ξ k ∈ C) (j : ℕ) :
    {ξ | ((m + j : ℕ) : WithTop ℕ) < firstExitTime C ξ}.indicator (stepTerm Q α r · (m + j)) ξ =
      (∏ i ∈ Finset.range m, stepDiscount Q α (ξ i)) *
        ({w | (j : WithTop ℕ) < firstExitTime C w}.indicator (stepTerm Q α r · j)
          ((shift S)^[m] ξ)) := by
  have hiff : ((m + j : ℕ) : WithTop ℕ) < firstExitTime C ξ ↔
      (j : WithTop ℕ) < firstExitTime C ((shift S)^[m] ξ) := by
    simp only [coe_lt_firstExitTime_iff, shift_iterate_apply]
    exact ⟨fun h k hk ↦ by simpa [Nat.add_comm] using h (m + k) (by omega), fun h k hk ↦
      if hkm : k < m then hm k hkm
      else by simpa [Nat.add_sub_of_le (not_lt.mp hkm), Nat.add_comm] using h (k - m) (by omega)⟩
  by_cases hj : (j : WithTop ℕ) < firstExitTime C ((shift S)^[m] ξ)
  · rw [Set.indicator_of_mem (hiff.mpr hj), Set.indicator_of_mem hj, stepTerm, stepTerm,
      Finset.prod_range_add, mul_assoc]; simp [shift_iterate_apply, Nat.add_comm]
  · rw [Set.indicator_of_notMem (mt hiff.mp hj), Set.indicator_of_notMem hj, mul_zero]

private lemma truncCtmcPathReward_add_of_forall_mem {m N : ℕ} {Q : S → S → ℝ} {C : Set S}
    {α r : S → ℝ} {ξ : ℕ → S} (hm : ∀ k < m, ξ k ∈ C) :
    truncCtmcPathReward (m + N) Q C α r ξ = (∑ j ∈ Finset.range m, stepTerm Q α r ξ j) +
      (∏ i ∈ Finset.range m, stepDiscount Q α (ξ i)) *
        truncCtmcPathReward N Q C α r ((shift S)^[m] ξ) := by
  dsimp only [truncCtmcPathReward]; rw [Finset.sum_range_add, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem
    (coe_lt_firstExitTime_iff.mpr fun k hk ↦ hm k (lt_of_le_of_lt hk (Finset.mem_range.mp hj))) _)
    (Finset.sum_congr rfl fun j _ ↦ exit_indicator_stepTerm_add hm j)

private lemma ctmcPathReward_eq_sum_add_shift {m : ℕ} {Q : S → S → ℝ} {C : Set S} {α r : S → ℝ}
    {ξ : ℕ → S} (hm : ∀ k < m, ξ k ∈ C) :
    ctmcPathReward Q C α r ξ = (∑ j ∈ Finset.range m, stepTerm Q α r ξ j) +
      (∏ i ∈ Finset.range m, stepDiscount Q α (ξ i)) *
        ctmcPathReward Q C α r ((shift S)^[m] ξ) := by
  dsimp only [ctmcPathReward]
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := m), ← ENNReal.tsum_mul_left]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem
    (coe_lt_firstExitTime_iff.mpr fun k hk ↦ hm k (lt_of_le_of_lt hk (Finset.mem_range.mp hj))) _)
    (tsum_congr fun j ↦ by simpa [Nat.add_comm] using exit_indicator_stepTerm_add hm j)

private lemma ctmcExcursionPathReward_eq_sum_of_lt {Q : S → S → ℝ} {C : Set S} {α r : S → ℝ}
    {x : S} {ξ : ℕ → S} {m : ℕ} (hm : WithTop.some m = firstReturnTime x ξ)
    (hlt : WithTop.some m < firstExitTime C ξ) :
    ctmcExcursionPathReward Q C α r x ξ = ∑ j ∈ Finset.range m, stepTerm Q α r ξ j := by
  rw [ctmcExcursionPathReward, tsum_eq_sum (s := Finset.range m) fun j hj ↦
    Set.indicator_of_notMem (fun (h : _ ∧ (j : WithTop ℕ) < firstReturnTime x ξ) ↦
      (WithTop.coe_lt_coe.mp (Nat.cast_withTop j ▸ hm ▸ h.2)).not_ge
        (not_lt.mp (Finset.mem_range.not.mp hj))) _]
  exact Finset.sum_congr rfl fun j hj ↦ Set.indicator_of_mem (Set.mem_ofPred_eq.mpr
    ⟨(Nat.cast_withTop j ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)).trans hlt,
      hm ▸ Nat.cast_withTop j ▸ WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hj)⟩) _

private lemma ctmcPathReward_eq_excursion_add {Q : S → S → ℝ} {C : Set S} {α r : S → ℝ} {x : S}
    (ξ : ℕ → S) :
    ctmcPathReward Q C α r ξ = ctmcExcursionPathReward Q C α r x ξ +
      ctmcExcursionPathDiscount Q C α x ξ *
        ctmcPathReward Q C α r (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ξ) := by
  by_cases hlt : firstReturnTime x ξ < firstExitTime C ξ
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [ctmcPathReward_eq_sum_add_shift fun k hk ↦ (coe_lt_firstExitTime_iff.mp
        (Nat.cast_withTop m ▸ hm ▸ hlt)) k hk.le,
      ctmcExcursionPathReward_eq_sum_of_lt hm (hm ▸ hlt), stoppedValue_of_eq hm.symm,
      ctmcExcursionPathDiscount, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ← hm]; rfl
  · rw [ctmcExcursionPathDiscount, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul, add_zero]
    refine tsum_congr fun j ↦ ?_; by_cases hj : (j : WithTop ℕ) < firstExitTime C ξ
    · rw [Set.indicator_of_mem hj,
        Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨hj, hj.trans_le (not_lt.mp hlt)⟩)]
    · rw [Set.indicator_of_notMem hj,
        Set.indicator_of_notMem fun h ↦ hj (Set.mem_ofPred_eq.mp h).1]

private lemma truncCtmcPathReward_le_excursion_add {N : ℕ} {Q : S → S → ℝ} {C : Set S}
    {α r : S → ℝ} {x : S} (ξ : ℕ → S) :
    truncCtmcPathReward (N + 1) Q C α r ξ ≤ ctmcExcursionPathReward Q C α r x ξ +
      ctmcExcursionPathDiscount Q C α x ξ * truncCtmcPathReward N Q C α r
        (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ξ) := by
  by_cases hlt : firstReturnTime x ξ < firstExitTime C ξ
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    have hm1 := (firstReturnTime_eq_some_iff.mp hm.symm).1
    refine (Finset.sum_le_sum_of_subset (Finset.range_mono (b := m + N) (by omega))).trans ?_
    change truncCtmcPathReward (m + N) Q C α r ξ ≤ _
    rw [truncCtmcPathReward_add_of_forall_mem fun k hk ↦ (coe_lt_firstExitTime_iff.mp
        (Nat.cast_withTop m ▸ hm ▸ hlt)) k hk.le,
      ctmcExcursionPathReward_eq_sum_of_lt hm (hm ▸ hlt), stoppedValue_of_eq hm.symm,
      ctmcExcursionPathDiscount, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ← hm]; rfl
  · have h := ctmcPathReward_eq_excursion_add (Q := Q) (C := C) (α := α) (r := r) (x := x) ξ
    rw [ctmcExcursionPathDiscount, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul,
      add_zero] at h
    exact (CompleteLattice.summable.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦
      zero_le).trans (h.le.trans le_self_add)

end Pathwise

section MeasurableExcursion

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Embedded expected discounted reward accrued during the first excursion from `x` before exiting
`C` or returning to `x`. -/
def ctmcExcursionReward (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S) (α r : S → ℝ)
    (x : S) : ℝ≥0∞ :=
  ∫⁻ ξ, ctmcExcursionPathReward Q C α r x ξ
    ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)

theorem ctmcExcursionReward_def (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S)
    (α r : S → ℝ) :
    ctmcExcursionReward Q C α r = fun x ↦
      ∫⁻ ξ, (∑' k : ℕ, {ξ | (k : WithTop ℕ) < firstExitTime C ξ ∧
          (k : WithTop ℕ) < firstReturnTime x ξ}.indicator
        (fun ξ ↦ (∏ i ∈ Finset.range k, stepDiscount Q α (ξ i)) * stepReward Q α r (ξ k)) ξ)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by rfl

@[simp, grind =]
theorem ctmcExcursionReward_apply (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S)
    (α r : S → ℝ) (x : S) :
    ctmcExcursionReward Q C α r x =
      ∫⁻ ξ, (∑' k : ℕ, {ξ | (k : WithTop ℕ) < firstExitTime C ξ ∧
          (k : WithTop ℕ) < firstReturnTime x ξ}.indicator
        (fun ξ ↦ (∏ i ∈ Finset.range k, stepDiscount Q α (ξ i)) * stepReward Q α r (ξ k)) ξ)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by rfl

/-- Embedded expected excursion discount factor
`E_x[∏_{i < τ(x)} stepDiscount Q α (ξ i) ; τ(x) < T]` along the embedded jump chain. -/
def ctmcExcursionDiscount (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S) (α : S → ℝ)
    (x : S) : ℝ≥0∞ :=
  ∫⁻ ξ, ctmcExcursionPathDiscount Q C α x ξ
    ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)

theorem ctmcExcursionDiscount_def (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S)
    (α : S → ℝ) :
    ctmcExcursionDiscount Q C α = fun x ↦
      ∫⁻ ξ, (if firstReturnTime x ξ < firstExitTime C ξ then
          ∏ i ∈ Finset.range (firstReturnTime x ξ).untopA, stepDiscount Q α (ξ i) else 0)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by rfl

@[simp, grind =]
theorem ctmcExcursionDiscount_apply (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S)
    (α : S → ℝ) (x : S) :
    ctmcExcursionDiscount Q C α x =
      ∫⁻ ξ, (if firstReturnTime x ξ < firstExitTime C ξ then
          ∏ i ∈ Finset.range (firstReturnTime x ξ).untopA, stepDiscount Q α (ξ i) else 0)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by rfl

/-- For nonnegative discount rates `0 ≤ α`, `ctmcExcursionDiscount` is at most `1`. -/
theorem ctmcExcursionDiscount_le_one (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (C : Set S)
    {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (x : S) : ctmcExcursionDiscount Q C α x ≤ 1 := by
  rw [ctmcExcursionDiscount_apply]
  refine (lintegral_mono (g := fun _ ↦ 1) fun ξ ↦ ?_).trans (by simp)
  split_ifs; exacts [Finset.prod_le_one fun i _ ↦ stepDiscount_le_one (hα (ξ i)), bot_le]

/-- Outside `C`, `ctmcFirstTransitionExpectation Q C α r x` equals `0` because the exit time is
`0` almost surely under `jumpSampleLaw Q x`. -/
theorem ctmcFirstTransitionExpectation_of_notMem (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    {C : Set S} (α r : S → ℝ) {x : S} (hx : x ∉ C) :
    ctmcFirstTransitionExpectation Q C α r x = 0 := by
  rw [ctmcFirstTransitionExpectation_def,
    lintegral_congr_ae (μ := jumpSampleLaw Q x) (g := fun _ ↦ 0) ?_, lintegral_zero]
  filter_upwards [ae_jumpSampleLaw_coord_zero Q x, ae_jumpSampleLaw_clock_pos Q x] with ω hω0 hpos
  have hexit : ctmcExitTime Q C x ω = 0 := by
    rw [ctmcExitTime_def, ← le_zero_iff]; refine sInf_le ⟨0, ⟨le_rfl, ?_⟩, ENNReal.ofReal_zero⟩
    rwa [(jumpProcessState_eq_of_mem_Ico Q x ω le_rfl (by simp) (by
      rw [jumpSampleEpoch_succ, jumpSampleEpoch_zero, zero_add, ENNReal.ofReal_zero,
        jumpHoldingTime_def]
      split_ifs with hq; exacts [ENNReal.zero_lt_top,
        ENNReal.ofReal_pos.mpr (div_pos (hpos 0) (not_le.mp hq))])).trans hω0]
  simp [hexit]

private lemma measurable_stepTerm (Q : S → S → ℝ) (α r : S → ℝ) (j : ℕ) :
    Measurable fun ξ : ℕ → S ↦ stepTerm Q α r ξ j :=
  (Finset.measurable_prod _ fun i _ ↦ (measurable_of_countable _).comp
    (measurable_pi_apply i)).mul ((measurable_of_countable _).comp (measurable_pi_apply j))

private lemma measurableSet_lt_firstExitTime {C : Set S} (k : ℕ) :
    MeasurableSet {ξ : ℕ → S | (k : WithTop ℕ) < firstExitTime C ξ} :=
  firstExitTime_def C ▸ measurableSet_lt_hittingAfter MeasurableSet.of_discrete 0 k

private lemma measurable_ctmcExcursionPathReward (Q : S → S → ℝ) (C : Set S) (α r : S → ℝ)
    (x : S) : Measurable (ctmcExcursionPathReward Q C α r x) :=
  Measurable.tsum fun k ↦ (measurable_stepTerm Q α r k).indicator
    ((measurableSet_lt_firstExitTime k).inter (firstReturnTime_def x ▸
      measurableSet_lt_hittingAfter (measurableSet_singleton x) 1 k))

private lemma lintegral_ctmcExcursionPathDiscount_mul_stoppedShift (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (C : Set S) (α : S → ℝ) (x : S) {f : (ℕ → S) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ξ, ctmcExcursionPathDiscount Q C α x ξ *
        f (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ξ)
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) =
      ctmcExcursionDiscount Q C α x *
        ∫⁻ w, f w ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) := by
  classical let κ := embeddedJumpKernel Q; let P_x := markovChainLaw (Measure.dirac x) κ
  let c := cylCtmcExcursionDisc Q C α x; let E (m) (v : Fin (m + 1) → S) := prefixProj m ⁻¹' {v}
  have hmain {g : (ℕ → S) → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ ξ, ctmcExcursionPathDiscount Q C α x ξ *
          g (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ξ) ∂P_x =
        (∑' m, ∑' v : Fin (m + 1) → S, c m v * P_x (E m v)) * ∫⁻ w, g w ∂P_x := by
    have hm_ind (m v) : Measurable ((E m v).indicator fun w ↦ c m v * g ((shift S)^[m] w)) :=
      ((hg.comp (measurable_shift_iterate m)).const_mul _).indicator
        ((measurableSet_singleton v).preimage (measurable_prefixProj m))
    have hpw (ξ : ℕ → S) : ctmcExcursionPathDiscount Q C α x ξ *
          g (stoppedValue (fun n ↦ (shift S)^[n]) (firstReturnTime x) ξ) =
        ∑' m, ∑' v, (E m v).indicator (fun w ↦ c m v * g ((shift S)^[m] w)) ξ := by
      rw [ctmcExcursionPathDiscount_eq_tsum_cyl, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      rw [tsum_eq_single (prefixProj m ξ) fun v hv ↦ by simp [E, hv.symm],
        Set.indicator_of_mem (mem_preimage.mpr (mem_singleton _))]
      by_cases hc : cylCtmcExcursionDisc Q C α x m (prefixProj m ξ) = 0; · simp [c, hc]
      rw [stoppedValue_of_eq (cylCtmcExcursionDisc_prefix_iff.mp (by simpa [prefixProj_apply,
        Fin.last, Fin.val_castSucc] using cylCtmcExcursionDisc_ne_zero_iff hc)).1]
    rw [lintegral_congr hpw, lintegral_tsum fun m ↦ (Measurable.tsum (hm_ind m)).aemeasurable,
      ← ENNReal.tsum_mul_right]; refine tsum_congr fun m ↦ ?_
    rw [lintegral_tsum fun v ↦ (hm_ind m v).aemeasurable, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun v ↦ ?_
    rw [lintegral_indicator ((measurableSet_singleton v).preimage (measurable_prefixProj m))]
    by_cases hc : c m v = 0; · simp [hc]
    have hconst : ∀ᵐ w ∂P_x.restrict (E m v), w m = x :=
      (ae_restrict_mem ((measurableSet_singleton v).preimage (measurable_prefixProj m))).mono
        fun w hw ↦ ((prefixProj_apply m w (Fin.last m)).symm.trans
          (congrFun hw (Fin.last m))).trans (cylCtmcExcursionDisc_ne_zero_iff hc).2.1
    have hmap : Measure.map (shift S)^[m] (P_x.restrict (E m v)) =
        markovChainLaw (Measure.map (fun w ↦ w m) (P_x.restrict (E m v))) κ := by
      simpa only [E, prefixProj_def] using Measure.markovChainLaw_restrict_map_shift_iterate
        (Measure.dirac x) κ m (measurableSet_singleton v)
    rw [lintegral_const_mul _ (show Measurable fun a ↦ g ((shift S)^[m] a) from
        hg.comp (measurable_shift_iterate m)), ← lintegral_map hg (measurable_shift_iterate m),
      hmap, Measure.map_congr hconst, Measure.map_const, Measure.restrict_apply_univ,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_smul _ _ κ.markovChainKernel.measurable.aemeasurable,
      ← Measure.markovChainLaw_eq_comp, lintegral_smul_measure, smul_eq_mul, mul_assoc]
  dsimp only [ctmcExcursionDiscount]
  exact (hmain hf).trans (congrArg (· * _) (by simpa only [mul_one, lintegral_one,
    measure_univ] using (hmain measurable_const (g := fun _ ↦ 1)).symm))

private lemma lintegral_ctmcPathReward_eq_expectation (Q : S → S → ℝ) [IsConservativeRateMatrix Q]
    (hnonexp : IsNonExplosive Q) (C : Set S) {α r : S → ℝ} (hα : ∀ z, 0 ≤ α z)
    (hr : ∀ z, 0 ≤ r z) (x : S) :
    ∫⁻ ξ, ctmcPathReward Q C α r ξ ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q) =
      ctmcFirstTransitionExpectation Q C α r x := by
  rw [ctmcFirstTransitionExpectation_eq_embedded Q hnonexp C hα hr x]
  congr 1; ext ξ; dsimp only [ctmcPathReward, stepTerm]; simp_rw [firstExitTime_apply]

/-- Strong Markov excursion equation for `ctmcFirstTransitionExpectation` at states `x ∈ C`. -/
theorem ctmcFirstTransitionExpectation_eq_excursion_add (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {C : Set S} {α r : S → ℝ}
    (hα : ∀ z, 0 ≤ α z) (hr : ∀ z, 0 ≤ r z) {x : S} (_hx : x ∈ C) :
    ctmcFirstTransitionExpectation Q C α r x = ctmcExcursionReward Q C α r x +
      ctmcExcursionDiscount Q C α x * ctmcFirstTransitionExpectation Q C α r x := by
  nth_rw 1 [← lintegral_ctmcPathReward_eq_expectation Q hnonexp C hα hr x]
  rw [lintegral_congr fun ξ ↦ ctmcPathReward_eq_excursion_add ξ,
    lintegral_add_left (measurable_ctmcExcursionPathReward Q C α r x),
    lintegral_ctmcExcursionPathDiscount_mul_stoppedShift Q C α x (show Measurable
      (ctmcPathReward Q C α r) from Measurable.tsum fun k ↦
        (measurable_stepTerm Q α r k).indicator (measurableSet_lt_firstExitTime k)),
    lintegral_ctmcPathReward_eq_expectation Q hnonexp C hα hr x]; rfl

/-- Geometric excursion renewal series for `ctmcFirstTransitionExpectation` at states `x ∈ C`. -/
theorem ctmcFirstTransitionExpectation_eq_tsum_excursion (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {C : Set S} {α r : S → ℝ}
    (hα : ∀ z, 0 ≤ α z) (hr : ∀ z, 0 ≤ r z) {x : S} (hx : x ∈ C) :
    ctmcFirstTransitionExpectation Q C α r x =
      ∑' m : ℕ, (ctmcExcursionDiscount Q C α x) ^ m * ctmcExcursionReward Q C α r x := by
  let A := ctmcExcursionReward Q C α r x; let B := ctmcExcursionDiscount Q C α x
  let u := ctmcFirstTransitionExpectation Q C α r x
  have hrec : u = A + B * u := ctmcFirstTransitionExpectation_eq_excursion_add Q hnonexp hα hr hx
  have hm (N : ℕ) : Measurable (truncCtmcPathReward N Q C α r) := Finset.measurable_sum _
    fun k _ ↦ (measurable_stepTerm Q α r k).indicator (measurableSet_lt_firstExitTime k)
  refine le_antisymm ?_ ?_
  · have hS_eq : A + B * (∑' m : ℕ, B ^ m * A) = ∑' m : ℕ, B ^ m * A := by
      rw [← ENNReal.tsum_mul_left]; nth_rw 2 [ennreal_tsum_zero_add]; simp [pow_succ', mul_assoc]
    have hind (N : ℕ) : (∫⁻ ξ, truncCtmcPathReward N Q C α r ξ
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q)) ≤ ∑' m : ℕ, B ^ m * A := by
      induction N with | zero => simp [truncCtmcPathReward] | succ N ih =>
        refine (lintegral_mono (truncCtmcPathReward_le_excursion_add (x := x))).trans ?_
        rw [lintegral_add_left (measurable_ctmcExcursionPathReward Q C α r x),
          lintegral_ctmcExcursionPathDiscount_mul_stoppedShift Q C α x (hm N)]
        exact (add_le_add_right (mul_le_mul_right ih B) A).trans_eq hS_eq
    rw [← lintegral_ctmcPathReward_eq_expectation Q hnonexp C hα hr x,
      ← show (fun ξ ↦ ⨆ N : ℕ, truncCtmcPathReward N Q C α r ξ) = ctmcPathReward Q C α r from
        funext fun _ ↦ ENNReal.tsum_eq_iSup_nat.symm, lintegral_iSup hm
      (fun _ _ hMN _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hMN))]; exact iSup_le hind
  · have hiter (K : ℕ) : (∑ m ∈ Finset.range K, B ^ m * A) + B ^ K * u = u := by
      induction K with | zero => simp | succ K ih =>
        rw [Finset.sum_range_succ, pow_succ, mul_assoc, add_assoc, ← mul_add, ← hrec, ih]
    exact ENNReal.tsum_eq_iSup_nat ▸ iSup_le fun K ↦ le_self_add.trans_eq (hiter K)

/-- Closed-form geometric ratio `(1 - ctmcExcursionDiscount)⁻¹ * ctmcExcursionReward` for
`x ∈ C`. -/
theorem ctmcFirstTransitionExpectation_eq_inv_one_sub_mul (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {C : Set S} {α r : S → ℝ}
    (hα : ∀ z, 0 ≤ α z) (hr : ∀ z, 0 ≤ r z) {x : S} (hx : x ∈ C) :
    ctmcFirstTransitionExpectation Q C α r x =
      (1 - ctmcExcursionDiscount Q C α x)⁻¹ * ctmcExcursionReward Q C α r x := by
  rw [ctmcFirstTransitionExpectation_eq_tsum_excursion Q hnonexp hα hr hx, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric]

/-- Real-valued ratio formula for `ctmcFirstTransitionExpectation` at `x ∈ C`. -/
theorem ctmcFirstTransitionExpectation_toReal_eq_div (Q : S → S → ℝ)
    [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q) {C : Set S} {α r : S → ℝ}
    (hα : ∀ z, 0 ≤ α z) (hr : ∀ z, 0 ≤ r z) {x : S} (hx : x ∈ C) :
    (ctmcFirstTransitionExpectation Q C α r x).toReal =
      (ctmcExcursionReward Q C α r x).toReal / (1 - (ctmcExcursionDiscount Q C α x).toReal) := by
  rw [ctmcFirstTransitionExpectation_eq_inv_one_sub_mul Q hnonexp hα hr hx, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_sub_of_le (ctmcExcursionDiscount_le_one Q C hα x)
      ENNReal.one_ne_top, ENNReal.toReal_one, div_eq_inv_mul]

end MeasurableExcursion

end ExcursionDecomposition

/-! ### 2. Eventual Holding-Rate Positivity and Dominated Excursion Convergence -/

section EventualPositivityAndExcursionLimits

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma tendsto_pi_singleton_pos (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf]
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)] {π : ℕ → Measure S}
    [∀ n, IsProbabilityMeasure (π n)] {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y}))) (x : S) :
    0 < π_inf {x} ∧ Tendsto (fun n ↦ π n {x}) atTop (𝓝 (π_inf {x})) :=
  have := isIrreducible_jumpTransitionKernel_of_embedded Q_inf zero_lt_one
  ⟨(hπ_inf 1 zero_le_one).apply_singleton_pos_of_isIrreducible x, by
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.tendsto_ofReal (hπ_conv x)⟩

/-- On `[Nontrivial S]`, stationary uniqueness for `Q n`, pointwise convergence `π n → π_inf`, and
irreducibility of `embeddedJumpKernel Q_inf` force every holding rate `jumpHoldingRate (Q n) z` to
be eventually strictly positive (uniformly in `z : S`). -/
theorem eventually_jumpHoldingRate_pos_of_unique [Nontrivial S]
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf]
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y}))) :
    ∀ᶠ n in atTop, ∀ z : S, 0 < jumpHoldingRate (Q n) z := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let hpt (y : S) := tendsto_pi_singleton_pos Q_inf hπ_inf hπ_conv y
  filter_upwards [(hpt a).2.eventually (lt_mem_nhds (hpt a).1),
    (hpt b).2.eventually (lt_mem_nhds (hpt b).1)] with n hna hnb z
  refine lt_of_le_of_ne (jumpHoldingRate_nonneg (Q n) z) fun hzero ↦ ?_
  have hπ_eq : Measure.dirac z = π n := huniq n _ inferInstance fun t ht ↦ by
    rw [Kernel.Invariant, Measure.dirac_bind (Kernel.measurable _)]
    exact jumpTransitionKernel_dirac_of_rate_zero (Q n) hzero.symm ht
  exact hab ((by_contra fun h ↦ by simp [← hπ_eq, h] at hna : z = a).symm.trans
    (by_contra fun h ↦ by simp [← hπ_eq, h] at hnb))

private lemma tendsto_embeddedJumpKernel_real [Nontrivial S]
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf]
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y))) (z y : S) :
    Tendsto (fun n ↦ (embeddedJumpKernel (Q n) z).real {y})
      atTop (𝓝 ((embeddedJumpKernel Q_inf z).real {y})) := by
  simp_rw [Measure.real, embeddedJumpKernel_apply_singleton,
    ENNReal.toReal_ofReal ((isStochasticMatrix_embeddedJumpMatrix _).nonneg z y)]
  exact tendsto_embeddedJumpMatrix hconv (jumpHoldingRate_pos_of_isIrreducible Q_inf z) y

private lemma tendsto_stepDiscount [Nontrivial S] (Q : ℕ → S → S → ℝ) (Q_inf : S → S → ℝ)
    [IsConservativeRateMatrix Q_inf]
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (z : S) :
    Tendsto (fun n ↦ stepDiscount (Q n) α z) atTop (𝓝 (stepDiscount Q_inf α z)) := by
  have hpos := jumpHoldingRate_pos_of_isIrreducible Q_inf z
  have hrate := tendsto_jumpHoldingRate hconv z
  rw [stepDiscount_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.not_ge]
  exact (ENNReal.tendsto_ofReal (hrate.div (hrate.add tendsto_const_nhds)
    (by linarith [hα z]))).congr' ((hrate.eventually (lt_mem_nhds hpos)).mono fun n hn ↦ by
      simp [stepDiscount_def, hn.not_ge])

private lemma tendsto_stepReward [Nontrivial S] (Q : ℕ → S → S → ℝ) (Q_inf : S → S → ℝ)
    [IsConservativeRateMatrix Q_inf]
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (r : S → ℝ) (z : S) :
    stepReward Q_inf α r z ≠ ⊤ ∧
      Tendsto (fun n ↦ stepReward (Q n) α r z) atTop (𝓝 (stepReward Q_inf α r z)) := by
  rcases le_total (r z) 0 with hr0 | hr0
  · simp [stepReward_def, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hr0)]
  · have hpos := jumpHoldingRate_pos_of_isIrreducible Q_inf z
    have hrate := tendsto_jumpHoldingRate hconv z; rw [stepReward_of_pos hpos (hα z) hr0]
    exact ⟨ENNReal.ofReal_ne_top, (ENNReal.tendsto_ofReal (tendsto_const_nhds.div (hrate.add
      tendsto_const_nhds) (by linarith [hα z]))).congr' ((hrate.eventually
        (lt_mem_nhds hpos)).mono fun n hn ↦ (stepReward_of_pos hn (hα z) hr0).symm)⟩

private lemma tendsto_finsetProd_ennreal {ι : Type*} (s : Finset ι) {f : ℕ → ι → ℝ≥0∞}
    {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i)))
    (hg : ∀ i ∈ s, g i ≠ ⊤) : Tendsto (fun n ↦ ∏ i ∈ s, f n i) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using ENNReal.Tendsto.mul (hf a (by simp))
      (Or.inr (ENNReal.prod_ne_top fun i hi ↦ hg i (by simp [hi])))
      (ih (fun i hi ↦ hf i (by simp [hi])) fun i hi ↦ hg i (by simp [hi]))
      (Or.inr (hg a (by simp)))

private lemma lintegral_weighted_div_holdingRate (Q' : S → S → ℝ)
    (hq_pos : ∀ z, 0 < jumpHoldingRate Q' z) (μ : Measure S) [IsFiniteMeasure μ] {w : S → ℝ}
    (hw_nn : ∀ y, 0 ≤ w y) (hw_sum : Summable (fun y ↦ μ.real {y} * w y)) :
    ∫⁻ y, ENNReal.ofReal (w y) / ENNReal.ofReal (jumpHoldingRate Q' y)
      ∂(μ.withDensity fun z ↦ ENNReal.ofReal (jumpHoldingRate Q' z)) =
      ENNReal.ofReal (∑' y, μ.real {y} * w y) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _), ← lintegral_ofReal_eq_ofReal_tsum μ hw_nn hw_sum]
  exact lintegral_congr fun y ↦ by rw [Pi.mul_apply, div_eq_mul_inv, mul_comm (ENNReal.ofReal _),
    mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hq_pos y)).ne'
      ENNReal.ofReal_ne_top, mul_one]

/-- Convergence of finite expected continuous-time excursion rewards on `[Nontrivial S]` under
rate, stationary, and `w`-moment convergence. -/
theorem tendsto_ctmcExcursionReward_of_weighted [Nontrivial S]
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (hnonexp : ∀ n, IsNonExplosive (Q n))
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_sum : ∀ n, Summable (fun y ↦ (π n).real {y} * w y))
    (hw_sum_inf : Summable (fun y ↦ π_inf.real {y} * w y))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, (π n).real {y} * w y)
      atTop (𝓝 (∑' y : S, π_inf.real {y} * w y)))
    {C : Set S} {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr : r ∈ weightedBoundedSet w) (x : S) :
    ctmcExcursionReward Q_inf C α r x ≠ ⊤ ∧
      Tendsto (fun n ↦ ctmcExcursionReward (Q n) C α r x) atTop
        (𝓝 (ctmcExcursionReward Q_inf C α r x)) := by
  classical
  have hw_nn (y) : 0 ≤ w y := (abs_nonneg (r y)).trans ((mem_weightedBoundedSet_iff.mp hr).2 y)
  have hrw (y) : r y ≤ w y := (le_abs_self (r y)).trans ((mem_weightedBoundedSet_iff.mp hr).2 y)
  have h1 := tendsto_embeddedJumpKernel_real Q Q_inf hconv
  let bR (Q' : S → S → ℝ) (j : ℕ) (v : Fin (j + 1) → S) : ℝ≥0∞ :=
    if (∀ i : Fin (j + 1), v i ∈ C) ∧ (∀ i : Fin (j + 1), 1 ≤ i.1 → v i ≠ x) then
      (∏ i : Fin j, stepDiscount Q' α (v i.castSucc)) * stepReward Q' α r (v (Fin.last j)) else 0
  let bW (Q' : S → S → ℝ) (j : ℕ) (v : Fin (j + 1) → S) : ℝ≥0∞ :=
    if ∀ i : Fin (j + 1), 1 ≤ i.1 → v i ≠ x then
      ENNReal.ofReal (w (v (Fin.last j))) / ENNReal.ofReal (jumpHoldingRate Q' (v (Fin.last j)))
    else 0
  let W (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'] : ℝ≥0∞ := ∫⁻ ξ, (∑' j : ℕ,
    bW Q' j (prefixProj j ξ)) ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q')
  have hR_eq (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'] : ctmcExcursionReward Q' C α r x =
      ∫⁻ ξ, (∑' j : ℕ, bR Q' j (prefixProj j ξ))
        ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q') :=
    ctmcExcursionReward_apply Q' C α r x ▸ lintegral_congr fun ξ ↦ tsum_congr fun j ↦ by
      simp only [Set.indicator_apply, bR, prefixProj_apply, Fin.last, Fin.val_castSucc,
        Set.mem_ofPred_eq, coe_lt_firstExitTime_fin_iff, coe_lt_firstReturnTime_fin_iff,
        Fin.prod_univ_eq_prod_range (fun k ↦ stepDiscount Q' α (ξ k)) j]
  have hle_of_pos (Q' : S → S → ℝ) (hpos : ∀ z, 0 < jumpHoldingRate Q' z) (j v) :
      bR Q' j v ≤ bW Q' j v := by
    dsimp only [bR, bW]; split_ifs with h₁ h₂
    · exact (mul_le_mul' (Finset.prod_le_one fun _ _ ↦ stepDiscount_le_one (hα _))
        (stepReward_le_zero_of_le (hα _) (hrw _))).trans_eq (by rw [one_mul,
          stepReward_of_pos (hpos _) le_rfl (hw_nn _), Pi.zero_apply, add_zero,
          ENNReal.ofReal_div_of_pos (hpos _)])
    exacts [absurd h₁.2 h₂, bot_le, bot_le]
  have hW_eq (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'] : W Q' =
      ∫⁻ y, ENNReal.ofReal (w y) / ENNReal.ofReal (jumpHoldingRate Q' y)
        ∂(embeddedJumpKernel Q').excursionMeasure x := by
    rw [Kernel.lintegral_excursionMeasure (embeddedJumpKernel Q') x (measurable_of_countable _)]
    exact lintegral_congr fun ξ ↦ tsum_congr fun j ↦ by simp only [bW, prefixProj_apply, Fin.last,
      Set.indicator_apply, Set.mem_ofPred_eq, ← firstReturnTime_apply,
      coe_lt_firstReturnTime_fin_iff]
  obtain ⟨hπx_pos, hπ_enn⟩ := tendsto_pi_singleton_pos Q_inf hπ_inf hπ_conv x
  have hrate_inf_pos := jumpHoldingRate_pos_of_isIrreducible Q_inf
  have hden_pos : 0 < π_inf {x} * ENNReal.ofReal (jumpHoldingRate Q_inf x) :=
    ENNReal.mul_pos hπx_pos.ne' (ENNReal.ofReal_pos.mpr (hrate_inf_pos x)).ne'
  have hW_inf_eq : ∫⁻ y, ENNReal.ofReal (w y) / ENNReal.ofReal (jumpHoldingRate Q_inf y)
        ∂(embeddedJumpKernel Q_inf).excursionMeasure x = (π_inf {x} * ENNReal.ofReal
        (jumpHoldingRate Q_inf x))⁻¹ * ENNReal.ofReal (∑' y, π_inf.real {y} * w y) := by
    rw [← lintegral_weighted_div_holdingRate Q_inf hrate_inf_pos π_inf hw_nn hw_sum_inf,
      withDensity_jumpHoldingRate_eq_smul_excursionMeasure Q_inf hnonexp_inf hπ_inf x,
      lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hden_pos.ne'
        (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top), one_mul]
  have hW_fin : W Q_inf ≠ ⊤ := hW_eq Q_inf ▸ hW_inf_eq ▸
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hden_pos.ne') ENNReal.ofReal_ne_top
  have hbW_tend (j v) : Tendsto (fun n ↦ bW (Q n) j v) atTop (𝓝 (bW Q_inf j v)) := by
    dsimp only [bW]; split_ifs; swap; · exact tendsto_const_nhds
    exact ENNReal.Tendsto.div tendsto_const_nhds (Or.inr (ENNReal.ofReal_pos.mpr
      (hrate_inf_pos _)).ne') (ENNReal.tendsto_ofReal (tendsto_jumpHoldingRate hconv _))
      (Or.inl ENNReal.ofReal_ne_top)
  have hbW_fin (j v) : bW Q_inf j v ≠ ⊤ := by
    dsimp only [bW]; split_ifs; exacts [ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr (hrate_inf_pos _)).ne', ENNReal.zero_ne_top]
  have hbR_tend (j v) : Tendsto (fun n ↦ bR (Q n) j v) atTop (𝓝 (bR Q_inf j v)) := by
    dsimp only [bR]; split_ifs; swap; · exact tendsto_const_nhds
    have hd (i : Fin j) : stepDiscount Q_inf α (v i.castSucc) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (stepDiscount_le_one (hα _))
    obtain ⟨hrew_fin, hrew_tend⟩ := tendsto_stepReward Q Q_inf hconv hα r (v (Fin.last j))
    exact ENNReal.Tendsto.mul (tendsto_finsetProd_ennreal Finset.univ
        (fun i _ ↦ tendsto_stepDiscount Q Q_inf hconv hα (v i.castSucc)) fun i _ ↦ hd i)
      (Or.inr hrew_fin) hrew_tend (Or.inr (ENNReal.prod_ne_top fun i _ ↦ hd i))
  have hev_rate := eventually_jumpHoldingRate_pos_of_unique Q Q_inf huniq hπ_inf hπ_conv
  have hW_tend : Tendsto (fun n ↦ W (Q n)) atTop (𝓝 (W Q_inf)) := by
    refine tendsto_of_le_liminf_of_limsup_le (lintegral_tsum_le_liminf_of_prefix_seq _ _ h1
      x hbW_tend hbW_fin) ?_
    simp_rw [hW_eq]; rw [hW_inf_eq, ← (ENNReal.Tendsto.mul (tendsto_inv_iff.mpr
      (ENNReal.Tendsto.mul hπ_enn (Or.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal
        (tendsto_jumpHoldingRate hconv x)) (Or.inr (measure_ne_top _ _))))
      (Or.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal hw_conv)
      (Or.inr (ENNReal.inv_ne_top.mpr hden_pos.ne'))).limsup_eq]; refine limsup_le_limsup ?_
    filter_upwards [hπ_enn.eventually (Ioi_mem_nhds hπx_pos), hev_rate] with n hn_π hn_rate
    have hsmul := lintegral_mono' (Kernel.smul_excursionMeasure_le_of_invariant
      (invariant_embeddedJumpKernel_withDensity_jumpHoldingRate (Q n) (hnonexp n) (hπ n)) x)
      le_rfl (f := fun y ↦ ENNReal.ofReal (w y) / ENNReal.ofReal (jumpHoldingRate (Q n) y))
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_weighted_div_holdingRate (Q n) hn_rate
      (π n) hw_nn (hw_sum n), withDensity_apply _ (measurableSet_singleton x),
      lintegral_singleton, mul_comm (ENNReal.ofReal _)] at hsmul
    exact (ENNReal.mul_le_iff_le_inv (ENNReal.mul_pos hn_π.ne' (ENNReal.ofReal_pos.mpr
      (hn_rate x)).ne').ne' (ENNReal.mul_ne_top (measure_ne_top _ _)
        ENNReal.ofReal_ne_top)).mp hsmul
  refine ⟨ne_top_of_le_ne_top hW_fin (hR_eq Q_inf ▸ lintegral_mono fun ξ ↦
    tsum_le_tsum fun j ↦ hle_of_pos Q_inf hrate_inf_pos j _), ?_⟩
  simp_rw [hR_eq]; exact tendsto_of_dominated_prefix_tsum_seq _ _ h1 x hbR_tend hbW_tend
    (hev_rate.mono fun n hn ↦ hle_of_pos (Q n) hn) (hle_of_pos Q_inf hrate_inf_pos) hbW_fin
    hW_fin hW_tend

/-- Convergence of expected continuous-time excursion discounts on `[Nontrivial S]` under rate
and stationary convergence. -/
theorem tendsto_ctmcExcursionDiscount [Nontrivial S]
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (hnonexp : ∀ n, IsNonExplosive (Q n))
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    (C : Set S) {α : S → ℝ} (hα : ∀ y, 0 ≤ α y) (x : S) :
    Tendsto (fun n ↦ ctmcExcursionDiscount (Q n) C α x) atTop
      (𝓝 (ctmcExcursionDiscount Q_inf C α x)) := by
  classical
  let bRet (m : ℕ) (v : Fin (m + 1) → S) : ℝ≥0∞ :=
    if 1 ≤ m ∧ v (Fin.last m) = x ∧ ∀ i : Fin m, 1 ≤ i.1 → v i.castSucc ≠ x then 1 else 0
  have hret_eq (Q' : Kernel S S) [IsMarkovKernel Q'] :
      (∫⁻ ξ, (∑' m : ℕ, bRet m (prefixProj m ξ)) ∂markovChainLaw (Measure.dirac x) Q') =
        markovChainLaw (Measure.dirac x) Q' {w | firstReturnTime x w ≠ ⊤} := by
    rw [← lintegral_indicator_one (firstReturnTime_def x ▸
      measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x) 1)]
    refine lintegral_congr fun ξ ↦ ?_; simp only [bRet, prefixProj_apply, Fin.last,
      Fin.val_castSucc, ← firstReturnTime_eq_some_fin_iff, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply]
    cases firstReturnTime x ξ with | top => simp | coe m =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd WithTop.coe_ne_top h, tsum_eq_single m fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (WithTop.coe_injective h.symm) hn,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  obtain ⟨hπx_pos, hπ_enn⟩ := tendsto_pi_singleton_pos Q_inf hπ_inf hπ_conv x
  have hprob_inf : markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q_inf)
      {w | firstReturnTime x w ≠ ⊤} = 1 := firstReturnTime_def x ▸ Kernel.isRecurrent_iff.mp
    (isRecurrent_embeddedJumpKernel_of_invariant Q_inf hnonexp_inf hπ_inf hπx_pos
      (jumpHoldingRate_pos_of_isIrreducible Q_inf x))
  have hev_prob : ∀ᶠ n in atTop, markovChainLaw (Measure.dirac x) (embeddedJumpKernel (Q n))
      {w | firstReturnTime x w ≠ ⊤} = 1 := by
    filter_upwards [hπ_enn.eventually (Ioi_mem_nhds hπx_pos),
      eventually_jumpHoldingRate_pos_of_unique Q Q_inf huniq hπ_inf hπ_conv] with n hn_π hn_rate
    exact firstReturnTime_def x ▸ Kernel.isRecurrent_iff.mp
      (isRecurrent_embeddedJumpKernel_of_invariant (Q n) (hnonexp n) (hπ n) hn_π (hn_rate x))
  have hcyl_tend (m v) : Tendsto (fun n ↦ cylCtmcExcursionDisc (Q n) C α x m v)
      atTop (𝓝 (cylCtmcExcursionDisc Q_inf C α x m v)) := by
    dsimp only [cylCtmcExcursionDisc]; split_ifs; swap; · exact tendsto_const_nhds
    exact tendsto_finsetProd_ennreal Finset.univ
      (fun i _ ↦ tendsto_stepDiscount Q Q_inf hconv hα (v i.castSucc))
      fun i _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (stepDiscount_le_one (Q := Q_inf) (hα _))
  have hdisc_tsum (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'] :
      ctmcExcursionDiscount Q' C α x = ∫⁻ ξ, (∑' m : ℕ, cylCtmcExcursionDisc Q' C α x m
        (prefixProj m ξ)) ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q') :=
    ctmcExcursionDiscount_apply Q' C α x ▸
      lintegral_congr (ctmcExcursionPathDiscount_eq_tsum_cyl Q' C α x)
  rw [hdisc_tsum Q_inf]; simp_rw [fun n ↦ hdisc_tsum (Q n)]
  refine tendsto_of_dominated_prefix_tsum_seq _ _ (tendsto_embeddedJumpKernel_real Q Q_inf hconv)
    x hcyl_tend (bB := fun _ ↦ bRet) (bB₀ := bRet) (fun _ _ ↦ tendsto_const_nhds)
    (Filter.Eventually.of_forall fun n m v ↦ cylCtmcExcursionDisc_le_ret_ite (Q n) C hα x m v)
    (fun m v ↦ cylCtmcExcursionDisc_le_ret_ite Q_inf C hα x m v)
    (fun _ _ ↦ by dsimp only [bRet]; split_ifs <;> simp)
    (by rw [hret_eq (embeddedJumpKernel Q_inf), hprob_inf]; exact ENNReal.one_ne_top)
    (by simp_rw [hret_eq, hprob_inf]
        exact tendsto_const_nhds.congr' (hev_prob.mono fun _ hn ↦ hn.symm))

end EventualPositivityAndExcursionLimits

/-! ### 3. Proposition 5: Continuous-Time First Transition Expectation Convergence -/

section Proposition5

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Proposition 5** (`arXiv:2505.03168`, Section 5, lines 735–748): convergence of extended
continuous-time first transition expectations `E_{n,x}[∫_0^T exp(-∫_0^s α(X(u)) du) r(X(s)) ds]`
under rate-matrix convergence, stationary uniqueness for each `Q n`, pointwise stationary
convergence, and `w`-moment convergence for `0 ≤ α`, `0 ≤ r`, and `r ∈ weightedBoundedSet w`. -/
theorem tendsto_ctmcFirstTransitionExpectation_of_weighted
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (hnonexp : ∀ n, IsNonExplosive (Q n))
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_sum : ∀ n, Summable (fun y ↦ (π n).real {y} * w y))
    (hw_sum_inf : Summable (fun y ↦ π_inf.real {y} * w y))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, (π n).real {y} * w y)
      atTop (𝓝 (∑' y : S, π_inf.real {y} * w y)))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ weightedBoundedSet w) (x : S) :
    Tendsto (fun n ↦ ctmcFirstTransitionExpectation (Q n) C α r x)
      atTop (𝓝 (ctmcFirstTransitionExpectation Q_inf C α r x)) := by
  classical
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · have hQ0 (Q' : S → S → ℝ) [IsConservativeRateMatrix Q'] (z y : S) : Q' z y = 0 := by
      simpa [Subsingleton.elim y z, tsum_eq_single z fun b hb ↦ absurd (Subsingleton.elim b z) hb]
        using IsConservativeRateMatrix.tsum_row (Q := Q') z
    simp_rw [show ∀ n, Q n = Q_inf from fun n ↦ funext₂ fun z y ↦
      (hQ0 (Q n) z y).trans (hQ0 Q_inf z y).symm]; exact tendsto_const_nhds
  · by_cases hx : x ∈ C
    · obtain ⟨hA_fin, hA_tend⟩ := tendsto_ctmcExcursionReward_of_weighted Q hnonexp Q_inf
        hnonexp_inf hπ huniq hπ_inf hconv hπ_conv hw_sum hw_sum_inf hw_conv hα hr x
      have hinv_tend : Tendsto (fun n ↦ (1 - ctmcExcursionDiscount (Q n) C α x)⁻¹) atTop
          (𝓝 (1 - ctmcExcursionDiscount Q_inf C α x)⁻¹) := tendsto_inv_iff.mpr
        (ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_ctmcExcursionDiscount Q hnonexp Q_inf
          hnonexp_inf hπ huniq hπ_inf hconv hπ_conv C hα x) (Or.inl ENNReal.one_ne_top))
      rcases lt_or_eq_of_le (ctmcExcursionDiscount_le_one Q_inf C hα x) with hB_lt | hB_eq
      · rw [ctmcFirstTransitionExpectation_eq_inv_one_sub_mul Q_inf hnonexp_inf hα hr_nn hx]
        simp_rw [fun n ↦ ctmcFirstTransitionExpectation_eq_inv_one_sub_mul (Q n) (hnonexp n) hα
          hr_nn hx]; exact ENNReal.Tendsto.mul hinv_tend (Or.inr hA_fin) hA_tend
          (Or.inr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hB_lt).ne'))
      · by_cases hA_zero : ctmcExcursionReward Q_inf C α r x = 0
        · have hr_zero : ∀ y : S, r y = 0 := by
            have hae_disc : ∀ᵐ ξ ∂markovChainLaw (Measure.dirac x) (embeddedJumpKernel Q_inf),
                firstReturnTime x ξ < firstExitTime C ξ :=
              (ae_eq_of_ae_le_of_lintegral_le (f := ctmcExcursionPathDiscount Q_inf C α x)
                (g := fun _ ↦ 1) (Filter.Eventually.of_forall fun _ ↦ by
                  dsimp only [ctmcExcursionPathDiscount]; split_ifs
                  exacts [Finset.prod_le_one fun _ _ ↦ stepDiscount_le_one (hα _), bot_le])
                (show ctmcExcursionDiscount Q_inf C α x ≠ ∞ from hB_eq ▸ ENNReal.one_ne_top)
                aemeasurable_const (by rw [lintegral_one, measure_univ]; exact hB_eq.ge)).mono
                  fun ξ hξ ↦ by_contra fun hnot ↦
                    zero_ne_one ((ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm.trans hξ)
            have hsd (z : S) : stepDiscount Q_inf α z ≠ 0 := by
              have hq := jumpHoldingRate_pos_of_isIrreducible Q_inf z
              simpa [stepDiscount_def, hq.not_ge] using div_pos hq (by linarith [hα z])
            have hexc_r : ∫⁻ y, ENNReal.ofReal (r y)
                ∂(embeddedJumpKernel Q_inf).excursionMeasure x = 0 := by
              rw [Kernel.lintegral_excursionMeasure _ x (measurable_of_countable _),
                lintegral_eq_zero_iff (Measurable.tsum fun n ↦ (show Measurable fun ξ : ℕ → S ↦
                  ENNReal.ofReal (r (ξ n)) from ENNReal.measurable_ofReal.comp
                  ((measurable_of_countable r).comp (measurable_pi_apply n))).indicator
                  (measurableSet_lt_hittingAfter (measurableSet_singleton x) 1 n))]
              filter_upwards [hae_disc, (lintegral_eq_zero_iff
                (measurable_ctmcExcursionPathReward Q_inf C α r x)).mp hA_zero] with ξ hlt hrew
              simp only [Pi.zero_apply, ctmcExcursionPathReward, tsum_eq_zero_iff,
                Set.indicator_apply, Set.mem_ofPred_eq, ← firstReturnTime_apply] at hrew ⊢
              intro j; split_ifs with hj; swap; · rfl
              have hrew0 : stepReward Q_inf α r (ξ j) = 0 := by
                have h1 := hrew j
                simp only [hj, hj.trans hlt, true_and, ↓reduceIte, stepTerm, mul_eq_zero] at h1
                exact h1.resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hsd (ξ i))
              have hq_pos := jumpHoldingRate_pos_of_isIrreducible Q_inf (ξ j)
              rw [stepReward_of_pos hq_pos (hα _) (hr_nn _), ENNReal.ofReal_eq_zero,
                div_le_iff₀ (add_pos_of_pos_of_nonneg hq_pos (hα _)), zero_mul] at hrew0
              exact ENNReal.ofReal_eq_zero.mpr hrew0
            rw [lintegral_countable', tsum_eq_zero_iff] at hexc_r; intro y
            exact le_antisymm (ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp
              (hexc_r y)).resolve_right ((Kernel.excursionMeasure_singleton_pos_iff_reaches
              (κ := embeddedJumpKernel Q_inf) x y).mpr
              (Kernel.isIrreducible_count_iff_forall_reaches.mp inferInstance x y)).ne'))
              (hr_nn y)
          simp [ctmcFirstTransitionExpectation_def, hr_zero]
        · rw [ctmcFirstTransitionExpectation_eq_inv_one_sub_mul Q_inf hnonexp_inf hα hr_nn hx]
          simp_rw [fun n ↦ ctmcFirstTransitionExpectation_eq_inv_one_sub_mul (Q n) (hnonexp n) hα
            hr_nn hx]; rw [hB_eq, tsub_self, ENNReal.inv_zero] at hinv_tend ⊢
          exact ENNReal.Tendsto.mul hinv_tend (Or.inl ENNReal.top_ne_zero) hA_tend
            (Or.inl hA_zero)
    · simp_rw [ctmcFirstTransitionExpectation_of_notMem _ α r hx]; exact tendsto_const_nhds

/-- Real-valued convergence corollary of Proposition 5 when the limiting expectation
`ctmcFirstTransitionExpectation Q_inf C α r x` is finite. -/
theorem tendsto_ctmcFirstTransitionExpectation_toReal_of_weighted
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (hnonexp : ∀ n, IsNonExplosive (Q n))
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    {w : S → ℝ} (hw_sum : ∀ n, Summable (fun y ↦ (π n).real {y} * w y))
    (hw_sum_inf : Summable (fun y ↦ π_inf.real {y} * w y))
    (hw_conv : Tendsto (fun n ↦ ∑' y : S, (π n).real {y} * w y)
      atTop (𝓝 (∑' y : S, π_inf.real {y} * w y)))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ weightedBoundedSet w) {x : S}
    (hfin : ctmcFirstTransitionExpectation Q_inf C α r x ≠ ⊤) :
    Tendsto (fun n ↦ (ctmcFirstTransitionExpectation (Q n) C α r x).toReal)
      atTop (𝓝 (ctmcFirstTransitionExpectation Q_inf C α r x).toReal) :=
  (ENNReal.tendsto_toReal hfin).comp (tendsto_ctmcFirstTransitionExpectation_of_weighted Q hnonexp
    Q_inf hnonexp_inf hπ huniq hπ_inf hconv hπ_conv hw_sum hw_sum_inf hw_conv C hα hr_nn hr x)

/-- Universal convergence of extended continuous-time first transition expectations for uniformly
bounded nonnegative rewards `r ∈ unitBoundedSet`. -/
theorem tendsto_ctmcFirstTransitionExpectation_of_unitBounded
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (hnonexp : ∀ n, IsNonExplosive (Q n))
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ unitBoundedSet) (x : S) :
    Tendsto (fun n ↦ ctmcFirstTransitionExpectation (Q n) C α r x)
      atTop (𝓝 (ctmcFirstTransitionExpectation Q_inf C α r x)) := by
  have htsum_one (μ : Measure S) [IsProbabilityMeasure μ] :
      Summable (fun y : S ↦ μ.real {y} * 1) ∧ (∑' y : S, μ.real {y} * 1) = 1 := by
    have h1 : (∑' y : S, μ {y}) = 1 := by simpa using μ.tsum_indicator_apply_singleton univ .univ
    simpa [Measure.real, ← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), h1] using
      ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  exact tendsto_ctmcFirstTransitionExpectation_of_weighted Q hnonexp Q_inf hnonexp_inf hπ huniq
    hπ_inf hconv hπ_conv (fun n ↦ (htsum_one (π n)).1) (htsum_one π_inf).1
    (by simp_rw [(htsum_one _).2]; exact tendsto_const_nhds) C hα hr_nn
    (unitBoundedSet_def (S := S) ▸ hr) x

/-- Real-valued convergence corollary of Proposition 5 for `r ∈ unitBoundedSet` when
`ctmcFirstTransitionExpectation Q_inf C α r x` is finite. -/
theorem tendsto_ctmcFirstTransitionExpectation_toReal_of_unitBounded
    (Q : ℕ → S → S → ℝ) [∀ n, IsConservativeRateMatrix (Q n)]
    (hnonexp : ∀ n, IsNonExplosive (Q n))
    (Q_inf : S → S → ℝ) [IsConservativeRateMatrix Q_inf] (hnonexp_inf : IsNonExplosive Q_inf)
    [Kernel.IsIrreducible Measure.count (embeddedJumpKernel Q_inf)]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant (π n))
    (huniq : ∀ n (μ : Measure S), IsProbabilityMeasure μ →
      (∀ t, 0 ≤ t → (jumpTransitionKernel (Q n) t).Invariant μ) → μ = π n)
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hπ_inf : ∀ t, 0 ≤ t → (jumpTransitionKernel Q_inf t).Invariant π_inf)
    (hconv : ∀ x y : S, Tendsto (fun n ↦ Q n x y) atTop (𝓝 (Q_inf x y)))
    (hπ_conv : ∀ y : S, Tendsto (fun n ↦ (π n).real {y}) atTop (𝓝 (π_inf.real {y})))
    (C : Set S) {α r : S → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ unitBoundedSet) {x : S}
    (hfin : ctmcFirstTransitionExpectation Q_inf C α r x ≠ ⊤) :
    Tendsto (fun n ↦ (ctmcFirstTransitionExpectation (Q n) C α r x).toReal)
      atTop (𝓝 (ctmcFirstTransitionExpectation Q_inf C α r x).toReal) :=
  (ENNReal.tendsto_toReal hfin).comp (tendsto_ctmcFirstTransitionExpectation_of_unitBounded
    Q hnonexp Q_inf hnonexp_inf hπ huniq hπ_inf hconv hπ_conv C hα hr_nn hr x)

end Proposition5

/-! ### 4. Countable `ℕ` Markov Jump Truncation Benchmark -/

section NatResetJumpBenchmark

/-- `n`-truncated conservative rate matrix on `ℕ`: for `x < n`, uses `natResetStepQ x y`; for
`x ≥ n`, state `0` is absorbing (`0`) and any `x > 0` resets to `0` at rate `1`. -/
def truncNatResetStepQ (n x y : ℕ) : ℝ :=
  if x < n then natResetStepQ x y
  else if x = 0 then 0 else if y = x then -1 else if y = 0 then 1 else 0

theorem truncNatResetStepQ_def (n : ℕ) :
    truncNatResetStepQ n = fun x y : ℕ ↦
      if x < n then natResetStepQ x y
      else if x = 0 then 0 else if y = x then -1 else if y = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem truncNatResetStepQ_apply (n x y : ℕ) :
    truncNatResetStepQ n x y =
      if x < n then natResetStepQ x y
      else if x = 0 then 0 else if y = x then -1 else if y = 0 then 1 else 0 := by rfl

private def succEquivNeZero : ℕ ≃ {z : ℕ // z ≠ 0} :=
  ⟨fun j ↦ ⟨j + 1, j.succ_ne_zero⟩, fun z ↦ z.1 - 1, fun _ ↦ Nat.add_sub_cancel _ 1,
    fun z ↦ Subtype.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero z.2))⟩

private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num

private lemma truncNatReset_offDiag_sum_succ (f : ℕ → ℝ≥0∞) (m k : ℕ) :
    (∑' z : {z // z ≠ k + 1}, f z.1 * ENNReal.ofReal (truncNatResetStepQ (m + 1) z.1 (k + 1))) =
      if m < k then 0 else if k = 0 then f 0 else f k * (1 / 2 : ℝ≥0∞) := by
  rw [tsum_eq_single (⟨k, by omega⟩ : {z // z ≠ k + 1}) fun z hz ↦ by
    have hne : z.1 ≠ k := fun h ↦ hz (Subtype.ext h); have hzk := z.2
    rw [show truncNatResetStepQ (m + 1) z.1 (k + 1) = 0 from by
      simp only [truncNatResetStepQ_apply, natResetStepQ_apply]
      split_ifs <;> (first | rfl | contradiction | omega), ENNReal.ofReal_zero, mul_zero]]
  split_ifs with hmk hk0
  · simp [show ¬ k < m + 1 by omega, show k ≠ 0 by omega]
  · subst hk0; simp [natResetStepQ_apply]
  · simp [show k < m + 1 by omega, natResetStepQ_apply, hk0]

/-- Each `truncNatResetStepQ n` is a conservative rate matrix on `ℕ`. -/
instance isConservativeRateMatrix_truncNatResetStepQ (n : ℕ) :
    IsConservativeRateMatrix (truncNatResetStepQ n) where
  offDiag_nonneg x y hxy := by
    rw [truncNatResetStepQ_apply]; split_ifs with _ _ hyx; exacts
      [IsConservativeRateMatrix.offDiag_nonneg x y hxy, le_rfl, absurd hyx.symm hxy, one_pos.le,
        le_rfl]
  summable_row x := if hxn : x < n then (IsConservativeRateMatrix.summable_row
      (Q := natResetStepQ) x).congr fun _ ↦ by simp [hxn]
    else summable_of_ne_finset_zero (s := ({0, x} : Finset ℕ)) fun _ _ ↦ by simp_all
  tsum_row x := by
    by_cases hxn : x < n
    · simpa [hxn] using IsConservativeRateMatrix.tsum_row (Q := natResetStepQ) x
    · rcases eq_or_ne x 0 with rfl | hx0; · simp [hxn]
      rw [tsum_eq_sum (s := ({0, x} : Finset ℕ)) fun _ _ ↦ by simp_all,
        Finset.sum_pair hx0.symm]; simp [hxn, hx0, hx0.symm]

/-- Every `truncNatResetStepQ n` has holding rate bounded by `1` and is hence non-explosive. -/
theorem isNonExplosive_truncNatResetStepQ (n : ℕ) : IsNonExplosive (truncNatResetStepQ n) :=
  isNonExplosive_of_bdd ⟨1, zero_le_one, fun x ↦ by
    by_cases hxn : x < n <;> simp [jumpHoldingRate_def, hxn, natResetStepQ_apply] <;>
      split_ifs <;> norm_num⟩

private lemma jumpHoldingRate_truncNatResetStepQ_succ (m x : ℕ) :
    jumpHoldingRate (truncNatResetStepQ (m + 1)) x = 1 := by
  rw [jumpHoldingRate_def, truncNatResetStepQ_apply]; by_cases hx : x < m + 1
  · simp [hx, natResetStepQ_apply]; split_ifs <;> norm_num
  · simp [hx, show x ≠ 0 by omega]

private lemma jumpHoldingRate_natResetStepQ (x : ℕ) : jumpHoldingRate natResetStepQ x = 1 := by
  by_cases hx : x = 0 <;> simp [jumpHoldingRate_def, natResetStepQ_apply, hx]

private lemma half_pow_sum_eq_one (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 / 2 : ℝ≥0∞) ^ (j + 1)) + (1 / 2 : ℝ≥0∞) ^ m = 1 := by
  induction m with | zero => simp | succ m ih =>
    rwa [Finset.sum_range_succ, add_assoc, pow_succ, ← mul_add, ENNReal.add_halves, mul_one]

private lemma sum_half_pow_ennreal (m : ℕ) :
    (1 : ℝ≥0∞) + ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ≥0∞) ^ k = (3 : ℝ≥0∞) - (1 / 2) ^ m :=
  (ENNReal.sub_eq_of_eq_add (by finiteness) (by
    rw [Finset.sum_range_succ', pow_zero, add_comm _ (1 : ℝ≥0∞), ← add_assoc 1 1,
      add_assoc ((1 : ℝ≥0∞) + 1), half_pow_sum_eq_one m]; norm_num)).symm

private lemma three_sub_half_pow_pos (m : ℕ) : 0 < (3 : ℝ≥0∞) - (1 / 2 : ℝ≥0∞) ^ m :=
  tsub_pos_of_lt ((pow_le_one₀ (by positivity) (by norm_num)).trans_lt (by norm_num))

private lemma truncNatResetStatPMF_hasSum (m : ℕ) : HasSum (fun y : ℕ ↦
    if y = 0 then (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹
    else if y ≤ m + 1 then (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹ * (1 / 2 : ℝ≥0∞) ^ (y - 1) else 0) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, tsum_eq_sum (s := Finset.range (m + 2)) fun y hy ↦ by
      simp only [Finset.mem_range, not_lt] at hy; split_ifs <;> first | rfl | omega,
    Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]
  rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ by
      simp only [Finset.mem_range] at hk; omega, ← Finset.mul_sum, add_comm, ← mul_one_add,
    sum_half_pow_ennreal]
  exact ENNReal.inv_mul_cancel (three_sub_half_pow_pos m).ne' (by finiteness)

/-- Exact stationary PMF for `truncNatResetStepQ n`: `PMF.pure 0` for `n = 0`, and for `n = m + 1`
normalized weights `(1, 1, 1/2, ..., (1/2)^m)` on `{0, ..., m + 1}` with total denominator
`3 - (1 / 2)^m`. -/
def truncNatResetStatPMF : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | m + 1 => ⟨_, truncNatResetStatPMF_hasSum m⟩

theorem truncNatResetStatPMF_def (n : ℕ) :
    (truncNatResetStatPMF n : ℕ → ℝ≥0∞) = fun y ↦ match n with
      | 0 => if y = 0 then 1 else 0
      | m + 1 => if y = 0 then (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹
        else if y ≤ m + 1 then (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹ * (1 / 2 : ℝ≥0∞) ^ (y - 1) else 0 := by
  ext y; cases n with | zero => simp [truncNatResetStatPMF, PMF.pure_apply] | succ m => rfl

@[simp, grind =]
theorem truncNatResetStatPMF_zero : truncNatResetStatPMF 0 = PMF.pure 0 := by rfl

@[simp, grind =]
theorem truncNatResetStatPMF_succ (m y : ℕ) :
    truncNatResetStatPMF (m + 1) y =
      if y = 0 then (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹
      else if y ≤ m + 1 then
        (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹ * (1 / 2 : ℝ≥0∞) ^ (y - 1) else 0 := by rfl

private lemma truncNatResetStatPMF_succ_of_le {m y : ℕ} (hy0 : y ≠ 0) (hym : y ≤ m + 1) :
    truncNatResetStatPMF (m + 1) y = (3 - (1 / 2 : ℝ≥0∞) ^ m)⁻¹ * (1 / 2 : ℝ≥0∞) ^ (y - 1) := by
  simp [hy0, hym]

private lemma truncNatResetStatPMF_succ_of_gt {m y : ℕ} (hy : m + 1 < y) :
    truncNatResetStatPMF (m + 1) y = 0 := by simp [show y ≠ 0 by omega, hy]

private lemma natResetStatPMF_hasSum : HasSum (fun y : ℕ ↦
    if y = 0 then (1 / 3 : ℝ≥0∞) else (1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (y - 1)) 1 := by
  rw [CompleteLattice.summable.hasSum_iff, ennreal_tsum_zero_add]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
    ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (by finiteness)
      (ENNReal.add_halves 1).symm, show (1 / 2 : ℝ≥0∞)⁻¹ = 2 by rw [one_div, inv_inv],
    ← mul_one_add]
  rw [show (1 + 2 : ℝ≥0∞) = 3 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

/-- Exact stationary PMF on `ℕ` for `natResetStepQ`: `π_∞(0) = 1/3` and
`π_∞(y) = (1/3) * (1/2)^(y-1)` for `y ≥ 1`. -/
def natResetStatPMF : PMF ℕ := ⟨_, natResetStatPMF_hasSum⟩

theorem natResetStatPMF_def :
    (natResetStatPMF : ℕ → ℝ≥0∞) = fun y ↦
      if y = 0 then (1 / 3 : ℝ≥0∞) else (1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (y - 1) := by rfl

@[simp, grind =]
theorem natResetStatPMF_apply (y : ℕ) :
    natResetStatPMF y =
      if y = 0 then (1 / 3 : ℝ≥0∞) else (1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (y - 1) := by rfl

/-- Any conservative non-explosive rate matrix with unit holding rate `jumpHoldingRate Q z = 1`
everywhere leaves a measure `π` invariant at all `t ≥ 0` whenever `π` satisfies the generator
balance equation `∑' z ≠ y, π {z} * ofReal (Q z y) = π {y}` at every state `y`. -/
theorem invariant_jumpTransitionKernel_of_rate_one_of_balance {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q : S → S → ℝ) [IsConservativeRateMatrix Q] (hnonexp : IsNonExplosive Q)
    (hrate : ∀ z : S, jumpHoldingRate Q z = 1) (π : Measure S)
    (hbal : ∀ y : S, (∑' z : {z // z ≠ y}, π {z.1} * ENNReal.ofReal (Q z.1 y)) = π {y}) :
    ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel Q t).Invariant π := by
  classical
  have hstep (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : S) :
      (∑' x : S, π {x} * jumpStepProbENNReal Q k t x y) =
        π {y} * ENNReal.ofReal (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) := by
    induction k generalizing t y with
    | zero => simp_rw [jumpStepProbENNReal_zero Q ht _ y, hrate]
              rw [tsum_eq_single y fun x hx ↦ by simp [hx.symm]]; simp
    | succ k ih =>
      let F (x : S) (s : ℝ) : ℝ≥0∞ := (∑' z : {z // z ≠ y}, jumpStepProbENNReal Q k s x z.1 *
          ENNReal.ofReal (Q z.1 y)) * ENNReal.ofReal (Real.exp (-(t - s)))
      have hm (x : S) : Measurable (F x) := (Measurable.tsum fun z : {z // z ≠ y} ↦
        (measurable_jumpStepProbENNReal Q k x z.1).mul measurable_const).mul
        (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).neg).exp)
      have hbal_s (s : ℝ) (hs : 0 ≤ s) : (∑' x : S, π {x} * F x s) =
          (π {y} * ENNReal.ofReal (Real.exp (-t) / k.factorial)) * ENNReal.ofReal (s ^ k) := by
        simp_rw [F, ← mul_assoc, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right, tsum_comm]
        simp_rw [← mul_assoc, ENNReal.tsum_mul_right, ih s hs, mul_right_comm (π {_}),
          ENNReal.tsum_mul_right, hbal y, mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hs k)]
        congr 2; rw [div_mul_eq_mul_div, mul_right_comm (Real.exp (-s)), ← Real.exp_add]; ring_nf
      simp_rw [show ∀ x, π {x} * jumpStepProbENNReal Q (k + 1) t x y =
          ∫⁻ s in Set.Ioc 0 t, π {x} * F x s from fun x ↦ by
        rw [jumpStepProbENNReal_succ_eq_forward Q k ht x y, lintegral_const_mul _
          (by simpa only [F, hrate y, neg_one_mul] using hm x)]; simp [F, hrate y]]
      rw [← lintegral_tsum (f := fun x s ↦ π {x} * F x s) fun x ↦
          (measurable_const.mul (hm x)).aemeasurable,
        setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hbal_s s hs.1.le,
        lintegral_const_mul _ (f := fun s : ℝ ↦ ENNReal.ofReal (s ^ k))
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)),
        ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          ht).mp ((continuous_pow k).intervalIntegrable 0 t)) (ae_restrict_of_forall_mem
          measurableSet_Ioc fun _ hs ↦ pow_nonneg hs.1.le k),
        ← intervalIntegral.integral_of_le ht, integral_pow, zero_pow k.succ_ne_zero, sub_zero,
        mul_assoc (π {y}), ← ENNReal.ofReal_mul (by positivity)]
      congr 2; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
  intro t ht; refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.measurable _).aemeasurable,
    lintegral_countable']; simp_rw [mul_comm (jumpTransitionKernel Q t _ {y}),
    jumpTransitionKernel_singleton_eq_tsum_jumpStepProb Q hnonexp ht _ y, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]; simp_rw [hstep _ t ht y, ENNReal.tsum_mul_left]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (((Real.summable_pow_div_factorial
      t).mul_left (Real.exp (-t))).congr fun _ ↦ by ring), show (∑' k : ℕ, Real.exp (-t) *
      t ^ k / k.factorial) = 1 from by simp_rw [mul_div_assoc, tsum_mul_left, ← congrFun
      (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) t, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero], ENNReal.ofReal_one, mul_one]

/-- Stationarity of `(truncNatResetStatPMF n).toMeasure` under
`jumpTransitionKernel (truncNatResetStepQ n) t` for every `n : ℕ` and `t ≥ 0`. -/
theorem invariant_jumpTransitionKernel_truncNatResetStepQ (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t →
      (jumpTransitionKernel (truncNatResetStepQ n) t).Invariant
        (truncNatResetStatPMF n).toMeasure := by
  rcases n with _ | m
  · intro t ht; rw [truncNatResetStatPMF_zero, PMF.toMeasure_pure, Kernel.Invariant,
      Measure.dirac_bind (Kernel.measurable _)]
    exact jumpTransitionKernel_dirac_of_rate_zero _ (by simp [jumpHoldingRate_def]) ht
  · refine invariant_jumpTransitionKernel_of_rate_one_of_balance _
      (isNonExplosive_truncNatResetStepQ _) (jumpHoldingRate_truncNatResetStepQ_succ m) _
      fun y ↦ ?_
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rcases y with _ | k
    · rw [← succEquivNeZero.tsum_eq]; simp only [succEquivNeZero, Equiv.coe_fn_mk]
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ by
          rw [truncNatResetStatPMF_succ_of_gt (by simp at hj; omega), zero_mul],
        Finset.sum_range_succ, Finset.sum_congr rfl fun j hj ↦ by
          have hjm := Nat.succ_lt_succ (Finset.mem_range.mp hj)
          rw [show truncNatResetStepQ (m + 1) (j + 1) 0 = 1 / 2 by
              simp [hjm, natResetStepQ_apply],
            ofReal_half, truncNatResetStatPMF_succ_of_le j.add_one_ne_zero hjm.le,
            Nat.add_sub_cancel, mul_assoc, ← pow_succ], ← Finset.mul_sum,
        show truncNatResetStepQ (m + 1) (m + 1) 0 = 1 by simp, ENNReal.ofReal_one, mul_one,
        truncNatResetStatPMF_succ_of_le m.add_one_ne_zero le_rfl, Nat.add_sub_cancel, ← mul_add,
        half_pow_sum_eq_one m, mul_one]; rfl
    · rw [truncNatReset_offDiag_sum_succ]; split_ifs with hmk hk0
      · exact (truncNatResetStatPMF_succ_of_gt (by omega)).symm
      · subst hk0; simp
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simp [show j + 1 ≤ m + 1 by omega, show j + 2 ≤ m + 1 by omega, pow_succ, mul_assoc]

/-- Uniqueness of the stationary probability measure of `truncNatResetStepQ n`: every invariant
probability measure on `ℕ` equals `(truncNatResetStatPMF n).toMeasure`. -/
theorem eq_truncNatResetStatPMF_of_invariant (n : ℕ) {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, 0 ≤ t → (jumpTransitionKernel (truncNatResetStepQ n) t).Invariant μ) :
    μ = (truncNatResetStatPMF n).toMeasure := by
  have huniv : ∑' y : ℕ, μ {y} = 1 := by simpa using μ.tsum_indicator_apply_singleton univ .univ
  have hbal := tsum_offDiag_invariant_eq_mul_jumpHoldingRate _
    (isNonExplosive_truncNatResetStepQ n) hμ
  rcases n with _ | m
  · have hgt (y : ℕ) (hy : y ≠ 0) : μ {y} = 0 := by
      simpa [jumpHoldingRate_def, hy] using (hbal y).symm.trans (tsum_eq_zero_iff.mpr fun z ↦ by
        simp [truncNatResetStepQ_apply, hy, z.2.symm])
    have h0 : μ {0} = 1 := (tsum_eq_single 0 hgt).symm.trans huniv
    exact Measure.ext_iff_singleton.mpr fun y ↦ by
      rcases eq_or_ne y 0 with rfl | hy <;> simp [PMF.toMeasure_apply_singleton, *]
  · have hbal1 (y : ℕ) : (∑' z : {z // z ≠ y},
        μ {z.1} * ENNReal.ofReal (truncNatResetStepQ (m + 1) z.1 y)) = μ {y} := by
      simpa [jumpHoldingRate_truncNatResetStepQ_succ m y] using hbal y
    have hgt (y : ℕ) (hy : m + 1 < y) : μ {y} = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
      simpa [show m < k by omega] using (hbal1 (k + 1)).symm.trans
        (truncNatReset_offDiag_sum_succ (fun z ↦ μ {z}) m k)
    have hrec (k : ℕ) (hk : k ≤ m) : μ {k + 1} = μ {0} * (1 / 2 : ℝ≥0∞) ^ k := by
      induction k with
      | zero => rw [← hbal1 1, truncNatReset_offDiag_sum_succ (fun z ↦ μ {z})]; simp
      | succ k ih =>
        rw [← hbal1 (k + 2), truncNatReset_offDiag_sum_succ (fun z ↦ μ {z})]
        simp [show ¬ m < k + 1 by omega, ih (by omega), pow_succ, mul_assoc]
    have hmass : μ {0} * (3 - (1 / 2 : ℝ≥0∞) ^ m) = 1 := by
      rw [← sum_half_pow_ennreal, mul_one_add, Finset.mul_sum, add_comm,
        Finset.sum_congr rfl (fun k hk ↦ (hrec k (by simp at hk; omega)).symm),
        ← Finset.sum_range_succ' (fun y ↦ μ {y}) (m + 1), ← huniv,
        tsum_eq_sum (s := Finset.range (m + 2)) fun y hy ↦ hgt y (by simp at hy; omega)]
    have hμ0 := ENNReal.eq_inv_of_mul_eq_one_left hmass
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
    rcases y with _ | k; · exact hμ0
    · exact (le_or_gt (k + 1) (m + 1)).elim (fun hk ↦ by simp [hk, hrec k (by omega), hμ0])
        (fun hk ↦ by simp [hk.not_ge, hgt (k + 1) hk])

/-- Stationarity of `natResetStatPMF.toMeasure` under `jumpTransitionKernel natResetStepQ t` for
all `t ≥ 0`. -/
theorem invariant_jumpTransitionKernel_natResetStepQ :
    ∀ t : ℝ, 0 ≤ t →
      (jumpTransitionKernel natResetStepQ t).Invariant natResetStatPMF.toMeasure := by
  refine invariant_jumpTransitionKernel_of_rate_one_of_balance _
    isNonExplosive_natResetStepQ jumpHoldingRate_natResetStepQ _ fun y ↦ ?_
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rcases y with _ | k
  · rw [← succEquivNeZero.tsum_eq]; simp only [succEquivNeZero, Equiv.coe_fn_mk]
    rw [tsum_congr fun j ↦ by
        rw [show natResetStepQ (j + 1) 0 = 1 / 2 by simp [natResetStepQ_apply], ofReal_half,
          natResetStatPMF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h j.add_one_ne_zero,
          Nat.add_sub_cancel, mul_assoc, mul_comm ((1 / 2 : ℝ≥0∞) ^ j) (1 / 2), ← mul_assoc],
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (by finiteness)
        (ENNReal.add_halves 1).symm, mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
        (by finiteness), mul_one]; rfl
  · rw [tsum_eq_single ⟨k, by omega⟩ fun z hz ↦ by
      have hne : z.1 ≠ k := fun h ↦ hz (Subtype.ext h); have hzk := z.2
      suffices h0 : natResetStepQ z.1 (k + 1) = 0 by rw [h0, ENNReal.ofReal_zero, mul_zero]
      simp only [natResetStepQ_apply]
      split_ifs <;> (first | rfl | contradiction | omega)]
    rcases eq_or_ne k 0 with rfl | hk0; · simp [natResetStepQ_apply]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp [natResetStepQ_apply, pow_succ, mul_assoc]

private lemma tendsto_truncNatResetStepQ (x y : ℕ) :
    Tendsto (fun n ↦ truncNatResetStepQ n x y) atTop (𝓝 (natResetStepQ x y)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop x).mono fun _ hn ↦ by simp [hn])

private lemma truncNatResetStat_real_of_le {m y : ℕ} (hy : y ≤ m + 1) :
    (truncNatResetStatPMF (m + 1)).toMeasure.real {y} =
      (if y = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (y - 1)) / (3 - (1 / 2 : ℝ) ^ m) := by
  have hsub : (3 - (1 / 2 : ℝ≥0∞) ^ m).toReal = 3 - (1 / 2 : ℝ) ^ m := by
    rw [ENNReal.toReal_sub_of_le ((pow_le_one₀ (by positivity) (by norm_num)).trans
      (by norm_num)) (by norm_num), ENNReal.toReal_pow]; norm_num
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    truncNatResetStatPMF_succ]
  rcases eq_or_ne y 0 with rfl | hy0 <;> simp only [*, ↓reduceIte, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] <;> ring

private lemma tendsto_truncNatResetStat_real (y : ℕ) :
    Tendsto (fun n ↦ (truncNatResetStatPMF n).toMeasure.real {y})
      atTop (𝓝 (natResetStatPMF.toMeasure.real {y})) := by
  rw [show natResetStatPMF.toMeasure.real {y} = (if y = 0 then (1 : ℝ) else
      (1 / 2 : ℝ) ^ (y - 1)) / 3 from by rcases eq_or_ne y 0 with rfl | hy0 <;>
    simp [Measure.real, PMF.toMeasure_apply_singleton, *, div_eq_inv_mul]]
  exact (tendsto_add_atTop_iff_nat 1).mp ((tendsto_const_nhds.div (by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    (by norm_num)).congr' ((eventually_ge_atTop y).mono fun m hm ↦
      (truncNatResetStat_real_of_le (by omega)).symm))

/-- Continuous-time total-variation strong interchange (Proposition 4) for the countably infinite
`ℕ` Markov jump truncation sequence `truncNatResetStepQ n → natResetStepQ`. -/
theorem tendsto_iSup_tvDist_truncNatResetStepQ (x : ℕ) :
    Tendsto (fun n ↦ ⨆ t : {t : ℝ // 0 ≤ t},
        tvDist (jumpTransitionKernel (truncNatResetStepQ n) t.1 x)
          (jumpTransitionKernel natResetStepQ t.1 x))
      atTop (𝓝 0) :=
  have := isIrreducible_embeddedJumpKernel_natResetStepQ
  tendsto_iSup_tvDist_jumpTransitionKernel_of_interchange truncNatResetStepQ
    isNonExplosive_truncNatResetStepQ natResetStepQ isNonExplosive_natResetStepQ
    invariant_jumpTransitionKernel_truncNatResetStepQ invariant_jumpTransitionKernel_natResetStepQ
    tendsto_truncNatResetStepQ tendsto_truncNatResetStat_real x

/-- Bounded-reward continuous-time first transition convergence (Proposition 5) for
`truncNatResetStepQ n → natResetStepQ` on `ℕ`. -/
theorem tendsto_ctmcFirstTransitionExpectation_truncNatResetStepQ_of_unitBounded
    (C : Set ℕ) {α r : ℕ → ℝ} (hα : ∀ y, 0 ≤ α y) (hr_nn : ∀ y, 0 ≤ r y)
    (hr : r ∈ unitBoundedSet) (x : ℕ) :
    Tendsto (fun n ↦ ctmcFirstTransitionExpectation (truncNatResetStepQ n) C α r x)
      atTop (𝓝 (ctmcFirstTransitionExpectation natResetStepQ C α r x)) :=
  have := isIrreducible_embeddedJumpKernel_natResetStepQ
  tendsto_ctmcFirstTransitionExpectation_of_unitBounded truncNatResetStepQ
    isNonExplosive_truncNatResetStepQ natResetStepQ isNonExplosive_natResetStepQ
    invariant_jumpTransitionKernel_truncNatResetStepQ
    (fun n _ _ hμ ↦ eq_truncNatResetStatPMF_of_invariant n hμ)
    invariant_jumpTransitionKernel_natResetStepQ tendsto_truncNatResetStepQ
    tendsto_truncNatResetStat_real C hα hr_nn hr x

private lemma linear_mem_weightedBoundedSet :
    (fun y : ℕ ↦ (y : ℝ) + 1) ∈ weightedBoundedSet (fun y : ℕ ↦ (y : ℝ) + 1) :=
  mem_weightedBoundedSet_iff.mpr ⟨measurable_of_countable _,
    fun _ ↦ by rw [abs_of_nonneg (by positivity)]⟩

private lemma summable_and_tendsto_truncNatResetStat_linear :
    (∀ n : ℕ, Summable fun y : ℕ ↦ (truncNatResetStatPMF n).toMeasure.real {y} * ((y : ℝ) + 1)) ∧
      Summable (fun y : ℕ ↦ natResetStatPMF.toMeasure.real {y} * ((y : ℝ) + 1)) ∧
      Tendsto (fun n ↦ ∑' y : ℕ, (truncNatResetStatPMF n).toMeasure.real {y} * ((y : ℝ) + 1))
        atTop (𝓝 (∑' y : ℕ, natResetStatPMF.toMeasure.real {y} * ((y : ℝ) + 1))) := by
  have hgt {m y : ℕ} (hy : m + 1 < y) : (truncNatResetStatPMF (m + 1)).toMeasure.real {y} = 0 :=
    by simp [Measure.real, PMF.toMeasure_apply_singleton, truncNatResetStatPMF_succ_of_gt hy]
  have hs_inf : Summable fun y : ℕ ↦ natResetStatPMF.toMeasure.real {y} * ((y : ℝ) + 1) :=
    (summable_nat_add_iff 1).mp ((((summable_choose_mul_geometric_of_norm_lt_one
      (r := (1 / 2 : ℝ)) 1 (by norm_num)).congr fun k ↦ by rw [Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one]).add (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))).mul_left (1 / 3 : ℝ) |>.congr fun k ↦ by
      simp [Measure.real, PMF.toMeasure_apply_singleton]; ring)
  refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun y hy ↦ by
      rcases n with _ | m; · simp_all [Measure.real, PMF.toMeasure_apply_singleton]
      · rw [hgt (by simp at hy; omega), zero_mul], hs_inf, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simp_rw [show ∀ m : ℕ, (∑' y : ℕ, (truncNatResetStatPMF (m + 1)).toMeasure.real {y} *
      ((y : ℝ) + 1)) = (∑ y ∈ Finset.range (m + 2), natResetStatPMF.toMeasure.real {y} *
        ((y : ℝ) + 1)) * (3 / (3 - (1 / 2 : ℝ) ^ m)) from fun m ↦ by
    rw [tsum_eq_sum (s := Finset.range (m + 2)) fun y hy ↦ by
        rw [hgt (by simp at hy; omega), zero_mul], Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ by
      rw [truncNatResetStat_real_of_le (by simp at hy; omega)]
      rcases eq_or_ne y 0 with rfl | hy0 <;> simp [Measure.real, PMF.toMeasure_apply_singleton,
        *] <;> ring]
  simpa [div_self (by norm_num : (3 : ℝ) ≠ 0)] using (hs_inf.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).mul ((tendsto_const_nhds (x := (3 : ℝ))).div
      ((tendsto_const_nhds (x := (3 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))) (by norm_num))

/-- Unbounded linear-reward (`r y = y + 1`) continuous-time first transition convergence
(Proposition 5) for `truncNatResetStepQ n → natResetStepQ` on `ℕ`. -/
theorem tendsto_ctmcFirstTransitionExpectation_truncNatResetStepQ_linear
    (C : Set ℕ) {α : ℕ → ℝ} (hα : ∀ y, 0 ≤ α y) (x : ℕ) :
    Tendsto (fun n ↦ ctmcFirstTransitionExpectation (truncNatResetStepQ n) C α
        (fun y : ℕ ↦ (y : ℝ) + 1) x)
      atTop (𝓝 (ctmcFirstTransitionExpectation natResetStepQ C α (fun y : ℕ ↦ (y : ℝ) + 1) x)) :=
  have := isIrreducible_embeddedJumpKernel_natResetStepQ
  let ⟨hs_n, hs_inf, hconv⟩ := summable_and_tendsto_truncNatResetStat_linear
  tendsto_ctmcFirstTransitionExpectation_of_weighted truncNatResetStepQ
    isNonExplosive_truncNatResetStepQ natResetStepQ isNonExplosive_natResetStepQ
    invariant_jumpTransitionKernel_truncNatResetStepQ
    (fun n _ _ hμ ↦ eq_truncNatResetStatPMF_of_invariant n hμ)
    invariant_jumpTransitionKernel_natResetStepQ tendsto_truncNatResetStepQ
    tendsto_truncNatResetStat_real hs_n hs_inf hconv C hα (fun _ ↦ by positivity)
    linear_mem_weightedBoundedSet x

/-- Finite real-valued infinite-horizon discounted linear-reward convergence for
`truncNatResetStepQ n → natResetStepQ` on `ℕ` at constant positive discount rate `0 < α₀`. -/
theorem tendsto_ctmcFirstTransitionExpectation_toReal_truncNatResetStepQ_linear_univ
    {α₀ : ℝ} (hα₀ : 0 < α₀) (x : ℕ) :
    ctmcFirstTransitionExpectation natResetStepQ Set.univ (fun _ ↦ α₀)
        (fun y : ℕ ↦ (y : ℝ) + 1) x ≠ ⊤ ∧
      Tendsto (fun n ↦ (ctmcFirstTransitionExpectation (truncNatResetStepQ n) Set.univ
          (fun _ ↦ α₀) (fun y : ℕ ↦ (y : ℝ) + 1) x).toReal)
        atTop (𝓝 (ctmcFirstTransitionExpectation natResetStepQ Set.univ (fun _ ↦ α₀)
          (fun y : ℕ ↦ (y : ℝ) + 1) x).toReal) := by
  have := isIrreducible_embeddedJumpKernel_natResetStepQ
  obtain ⟨hs_n, hs_inf, hconv⟩ := summable_and_tendsto_truncNatResetStat_linear
  have hA_fin := (tendsto_ctmcExcursionReward_of_weighted truncNatResetStepQ
    isNonExplosive_truncNatResetStepQ natResetStepQ isNonExplosive_natResetStepQ
    invariant_jumpTransitionKernel_truncNatResetStepQ (fun _ _ _ ↦
      eq_truncNatResetStatPMF_of_invariant _) invariant_jumpTransitionKernel_natResetStepQ
    tendsto_truncNatResetStepQ tendsto_truncNatResetStat_real hs_n hs_inf hconv (C := Set.univ)
    (r := fun y : ℕ ↦ (y : ℝ) + 1) (fun _ ↦ hα₀.le) linear_mem_weightedBoundedSet x).1
  have hB_lt : ctmcExcursionDiscount natResetStepQ Set.univ (fun _ ↦ α₀) x < 1 := by
    rw [ctmcExcursionDiscount_apply]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (1 / (1 + α₀))) fun ξ ↦ ?_).trans_lt
      (by rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_lt_one]
          exact (div_lt_one (by linarith)).mpr (by linarith))
    split_ifs with hlt; swap; · exact bot_le
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    simp_rw [← hm, show (WithTop.some m).untopA = m from rfl, stepDiscount_def,
      jumpHoldingRate_natResetStepQ, ite_eq_right_iff.mpr fun h ↦ absurd h one_pos.not_ge,
      Finset.prod_const, Finset.card_range]
    exact pow_le_of_le_one zero_le (ENNReal.ofReal_le_one.mpr (div_le_one_of_le₀ (by linarith)
      (by positivity))) (by have := (firstReturnTime_eq_some_iff.mp hm.symm).1; omega)
  have hfin : ctmcFirstTransitionExpectation natResetStepQ Set.univ (fun _ ↦ α₀)
      (fun y : ℕ ↦ (y : ℝ) + 1) x ≠ ⊤ :=
    (ctmcFirstTransitionExpectation_eq_inv_one_sub_mul natResetStepQ isNonExplosive_natResetStepQ
      (fun _ ↦ hα₀.le) (r := fun y : ℕ ↦ (y : ℝ) + 1) (fun _ ↦ by positivity)
      (mem_univ x)).symm ▸ ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
      (tsub_pos_of_lt hB_lt).ne') hA_fin
  exact ⟨hfin, (ENNReal.tendsto_toReal hfin).comp
    (tendsto_ctmcFirstTransitionExpectation_truncNatResetStepQ_linear Set.univ
      (fun _ ↦ hα₀.le) x)⟩

end NatResetJumpBenchmark

end Papers.arxiv_2505_03168
