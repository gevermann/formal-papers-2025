module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Otero, "A Probability Puzzle",
   arXiv:2501.03238 (v1), https://arxiv.org/abs/2501.03238v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Probability Space and Conditional Events for the Urn Puzzle

This module formalizes the finite probability space for Daniel Litt's urn puzzle as analyzed by
Daniel Otero (`arXiv:2501.03238v1`, Section 2): an urn contains `100` balls, of which `R` are red
and `100 - R` are green, where `R` is uniformly distributed on `{0, 1, …, 100}`, and two balls are
drawn sequentially without replacement.

## Main declarations

* `UrnOutcome`: sample space `Fin 101 × Fin 100 × Fin 100` encoding the red-ball count
  `r ∈ {0, …, 100}` and two sequentially drawn balls `(b₁, b₂)` from `{0, …, 99}`.
* `urnWeight`, `urnPMF`, `urnMeasure`: joint probability mass function and probability measure
  supported uniformly on draws without replacement (`b₁ ≠ b₂`).
* `eventReq`, `eventR1`, `eventR2`, `eventG2`: the events `R = r`, first draw red (`r₁`),
  second draw red (`r₂`), and second draw green (`g₂`).
* `urnMeasure_eventReq`, `cond_eventR1_given_eventReq`, `cond_eventR1_inter_eventR2_given_eventReq`:
  exact prior and conditional probabilities given `R = r`.
* `urnMeasure_eventR1_inter_eventR2_total`, `urnMeasure_eventR1_total`: law of total probability
  decompositions summing over `r ∈ {2, …, 100}` and `r ∈ {1, …, 100}`.

## Source correspondence

* `main.tex`, Section 2 (`\label{prob}`, lines 65–96).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03238

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Joint outcome space for the urn puzzle: the red-ball count `r ∈ {0, …, 100}` together with
two ball indices `(b₁, b₂)` drawn from `{0, …, 99}`. -/
abbrev UrnOutcome := Fin 101 × Fin 100 × Fin 100

/-- Non-negative weight `(101 * 100 * 99)⁻¹` assigned to each valid outcome without replacement. -/
noncomputable def atomWeight : ℝ≥0 :=
  ((101 : ℝ≥0) * 100 * 99)⁻¹

/-- Probability mass in `ℝ≥0` assigned to an outcome `ω : UrnOutcome`, equal to `atomWeight` when
`b₁ ≠ b₂` and `0` otherwise. -/
noncomputable def urnWeight (ω : UrnOutcome) : ℝ≥0 :=
  if ω.2.1 ≠ ω.2.2 then atomWeight else 0

private lemma atomWeight_mul_total :
    (101 : ℝ≥0) * ((100 : ℝ≥0) * ((99 : ℝ≥0) * atomWeight)) = 1 := by
  dsimp [atomWeight]
  ring_nf

private lemma sum_fin100_lt (r : Fin 101) (c : ℝ≥0) :
    (∑ i : Fin 100, if i.val < r.val then c else 0) = (r.val : ℝ≥0) * c := by
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  have hbij : (Finset.univ.filter fun i : Fin 100 ↦ i.val < r.val).card =
      Fintype.card (Fin r.val) := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin r.val → ℕ) h)
    · intro j _
      have hj100 : j.val < 100 := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ r.isLt)
      refine ⟨⟨j.val, hj100⟩, ?_, Fin.ext rfl⟩
      simp [j.isLt]
  rw [hbij, Fintype.card_fin]

private lemma sum_fin100_ne (i : Fin 100) (c : ℝ≥0) :
    (∑ j : Fin 100, if i ≠ j then c else 0) = 99 * c := by
  have hsum : (∑ j : Fin 100, if i ≠ j then c else 0) + c = ∑ _j : Fin 100, c := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin 100 ↦ if i ≠ j then c else 0)
      (Finset.mem_univ i)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at h1
    have h2 := Finset.add_sum_erase Finset.univ (fun _ : Fin 100 ↦ c) (Finset.mem_univ i)
    rw [← h1, ← h2, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hij]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    nsmul_eq_mul] at hsum
  have h100 : (100 : ℝ≥0) * c = 99 * c + c := by ring
  rw [h100] at hsum
  exact add_right_cancel hsum

private lemma sum_fin100_ne_lt (r : Fin 101) (i : Fin 100) (c : ℝ≥0) :
    (∑ j : Fin 100, if i ≠ j ∧ j.val < r.val then c else 0) =
      if i.val < r.val then ((r.val - 1 : ℕ) : ℝ≥0) * c else (r.val : ℝ≥0) * c := by
  by_cases hi : i.val < r.val
  · simp only [hi, ↓reduceIte]
    have hsplit : (∑ j : Fin 100, if i ≠ j ∧ j.val < r.val then c else 0) + c =
        ∑ j : Fin 100, if j.val < r.val then c else 0 := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin 100 ↦ if i ≠ j ∧ j.val < r.val then c else 0) (Finset.mem_univ i)
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add] at h1
      have h2 := Finset.add_sum_erase Finset.univ
        (fun j : Fin 100 ↦ if j.val < r.val then c else 0) (Finset.mem_univ i)
      simp only [hi, ↓reduceIte] at h2
      rw [← h1, ← h2, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hij]
    rw [sum_fin100_lt] at hsplit
    have hr1 : 1 ≤ r.val := Nat.one_le_of_lt hi
    have hcast : (r.val : ℝ≥0) = ((r.val - 1 : ℕ) : ℝ≥0) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hr1).symm
    rw [hcast, add_mul, one_mul] at hsplit
    exact add_right_cancel hsplit
  · simp only [hi, ↓reduceIte]
    rw [← sum_fin100_lt r c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < r.val
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hij, hj]
    · simp [hj]

private lemma sum_urnWeight : ∑ ω : UrnOutcome, urnWeight ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, urnWeight, sum_fin100_ne, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, nsmul_eq_mul]
  exact atomWeight_mul_total

/-- Joint probability mass function on `UrnOutcome`, assigning uniform probability
`(101 * 100 * 99)⁻¹` to each choice of red-ball count `r ∈ {0, …, 100}` and ordered pair of
distinct balls `(b₁, b₂)` drawn without replacement (`b₁ ≠ b₂`), and `0` when `b₁ = b₂`. -/
noncomputable def urnPMF : PMF UrnOutcome :=
  PMF.ofFintype (fun ω ↦ (urnWeight ω : ℝ≥0∞)) (by
    exact_mod_cast sum_urnWeight)

/-- Probability measure on `UrnOutcome` induced by `urnPMF`. -/
noncomputable def urnMeasure : Measure UrnOutcome :=
  urnPMF.toMeasure

instance isProbabilityMeasure_urnMeasure : IsProbabilityMeasure urnMeasure :=
  PMF.toMeasure.isProbabilityMeasure urnPMF

/-- Evaluation of `urnMeasure` on any event as a finite sum in `ℝ≥0`. -/
theorem urnMeasure_apply (s : Set UrnOutcome) [DecidablePred (· ∈ s)] :
    urnMeasure s = ((∑ ω : UrnOutcome, if ω ∈ s then urnWeight ω else 0 : ℝ≥0) : ℝ≥0∞) := by
  rw [urnMeasure, PMF.toMeasure_apply_fintype]
  push_cast
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω, urnPMF, PMF.ofFintype_apply]

/-- The event `R = r` that the urn contains exactly `r` red balls. -/
def eventReq (r : Fin 101) : Set UrnOutcome :=
  { ω | ω.1 = r }

/-- The event `r₁` that the first ball drawn from the urn is red. -/
def eventR1 : Set UrnOutcome :=
  { ω | ω.2.1.val < ω.1.val }

/-- The event `r₂` that the second ball drawn from the urn is red. -/
def eventR2 : Set UrnOutcome :=
  { ω | ω.2.2.val < ω.1.val }

/-- The event `g₂` that the second ball drawn from the urn is green. -/
def eventG2 : Set UrnOutcome :=
  eventR2ᶜ

/-- Definitional characterization of `eventG2` as the complement of `eventR2`. -/
theorem eventG2_eq_compl : eventG2 = eventR2ᶜ := by
  ext ω
  rfl

lemma measurableSet_eventReq (r : Fin 101) : MeasurableSet (eventReq r) :=
  MeasurableSet.of_discrete

lemma measurableSet_eventR1 : MeasurableSet eventR1 :=
  MeasurableSet.of_discrete

lemma measurableSet_eventR2 : MeasurableSet eventR2 :=
  MeasurableSet.of_discrete

private lemma sum_urnOutcome_eq_single_r (r : Fin 101) (f : UrnOutcome → ℝ≥0)
    (hf : ∀ r' ≠ r, ∀ i j, f (r', i, j) = 0) :
    ∑ ω : UrnOutcome, f ω = ∑ i : Fin 100, ∑ j : Fin 100, f (r, i, j) := by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type]
  · intro r' _ hr'
    rw [Fintype.sum_prod_type]
    simp [hf r' hr']
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- Under `urnMeasure`, the red-ball count `R` is uniformly distributed on `{0, …, 100}`, so
`P(R = r) = 1 / 101` for every `r : Fin 101`. -/
theorem urnMeasure_eventReq (r : Fin 101) :
    urnMeasure (eventReq r) = (((101 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [urnMeasure_apply]
  refine ENNReal.coe_inj.mpr ?_
  rw [sum_urnOutcome_eq_single_r r _ (fun r' hr' _ _ ↦ by simp [eventReq, hr'])]
  have hinner :
      (∑ i : Fin 100, ∑ j : Fin 100,
        if (r, i, j) ∈ eventReq r then urnWeight (r, i, j) else 0) =
      ∑ _i : Fin 100, (99 * atomWeight) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eventReq, Set.mem_ofPred_eq, ↓reduceIte, urnWeight]
    exact sum_fin100_ne i atomWeight
  rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, nsmul_eq_mul]
  dsimp [atomWeight]
  ring_nf

/-- Given `R = r`, the conditional probability of drawing a red ball first is `r / 100`. -/
theorem cond_eventR1_given_eventReq (r : Fin 101) :
    urnMeasure[eventR1 | eventReq r] = (((r.val : ℝ≥0) / 100 : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [ProbabilityTheory.cond_apply (measurableSet_eventReq r),
    urnMeasure_eventReq, urnMeasure_apply]
  rw [← ENNReal.coe_inv (by norm_num : (101 : ℝ≥0)⁻¹ ≠ 0), ← ENNReal.coe_mul]
  refine ENNReal.coe_inj.mpr ?_
  rw [sum_urnOutcome_eq_single_r r _ (fun r' hr' _ _ ↦ by simp [eventReq, hr'])]
  have hinner :
      (∑ i : Fin 100, ∑ j : Fin 100,
        if (r, i, j) ∈ eventReq r ∩ eventR1 then urnWeight (r, i, j) else 0) =
      ∑ i : Fin 100, if i.val < r.val then (99 * atomWeight) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < r.val
    · simp only [Set.mem_inter_iff, eventReq, eventR1, Set.mem_ofPred_eq, true_and, hi,
        ↓reduceIte, urnWeight]
      exact sum_fin100_ne i atomWeight
    · simp [eventReq, eventR1, hi]
  rw [hinner, sum_fin100_lt, inv_inv]
  dsimp [atomWeight]
  ring_nf

/-- When `R = 0`, the conditional probability of drawing a red ball first is `0`. -/
theorem cond_eventR1_given_zero :
    urnMeasure[eventR1 | eventReq 0] = 0 := by
  rw [cond_eventR1_given_eventReq]
  simp

/-- Given `R = r`, the conditional probability of drawing two red balls is
`(r / 100) * ((r - 1) / 99)`. -/
theorem cond_eventR1_inter_eventR2_given_eventReq (r : Fin 101) :
    urnMeasure[eventR1 ∩ eventR2 | eventReq r] =
      ((((r.val : ℝ≥0) / 100) * (((r.val - 1 : ℕ) : ℝ≥0) / 99) : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [ProbabilityTheory.cond_apply (measurableSet_eventReq r),
    urnMeasure_eventReq, urnMeasure_apply]
  rw [← ENNReal.coe_inv (by norm_num : (101 : ℝ≥0)⁻¹ ≠ 0), ← ENNReal.coe_mul]
  refine ENNReal.coe_inj.mpr ?_
  rw [sum_urnOutcome_eq_single_r r _ (fun r' hr' _ _ ↦ by simp [eventReq, hr'])]
  have hinner :
      (∑ i : Fin 100, ∑ j : Fin 100,
        if (r, i, j) ∈ eventReq r ∩ (eventR1 ∩ eventR2) then urnWeight (r, i, j) else 0) =
      ∑ i : Fin 100, if i.val < r.val then
        (((r.val - 1 : ℕ) : ℝ≥0) * atomWeight) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < r.val
    · have hj :
          (∑ j : Fin 100,
            if (r, i, j) ∈ eventReq r ∩ (eventR1 ∩ eventR2) then urnWeight (r, i, j) else 0) =
          ∑ j : Fin 100, if i ≠ j ∧ j.val < r.val then atomWeight else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj' : j.val < r.val <;> by_cases hij : i ≠ j <;>
          simp [eventReq, eventR1, eventR2, hi, hj', hij, urnWeight]
      rw [hj, sum_fin100_ne_lt]
      simp [hi]
    · simp [eventReq, eventR1, hi]
  rw [hinner, sum_fin100_lt, inv_inv]
  dsimp [atomWeight]
  ring_nf

/-- When `R = 0` or `R = 1`, the conditional probability of drawing two red balls is `0`. -/
theorem cond_eventR1_inter_eventR2_given_le_one {r : Fin 101} (hr : r.val ≤ 1) :
    urnMeasure[eventR1 ∩ eventR2 | eventReq r] = 0 := by
  rw [cond_eventR1_inter_eventR2_given_eventReq]
  have hsub : r.val - 1 = 0 := Nat.sub_eq_zero_of_le hr
  simp [hsub]

private theorem urnMeasure_total_prob (s : Set UrnOutcome) :
    urnMeasure s = ∑ r : Fin 101, urnMeasure[s | eventReq r] * urnMeasure (eventReq r) := by
  have hsum_apply :
      ∀ (t : Finset (Fin 101)) (f : Fin 101 → Measure UrnOutcome),
        (∑ r ∈ t, f r) s = ∑ r ∈ t, f r s := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  have hpart := ProbabilityTheory.sum_meas_smul_cond_fiber
    (X := Prod.fst) (μ := urnMeasure) measurable_fst
  have happly := congrArg (fun μ : Measure UrnOutcome ↦ μ s) hpart
  rw [hsum_apply] at happly
  refine happly.symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  simp only [smul_apply, smul_eq_mul]
  rw [mul_comm]
  rfl

/-- Law of total probability for `r₁ ∩ r₂`, reducing to the summation range `r ∈ {2, …, 100}`
because the `r = 0` and `r = 1` terms vanish. -/
theorem urnMeasure_eventR1_inter_eventR2_total :
    urnMeasure (eventR1 ∩ eventR2) =
      ∑ r ∈ Finset.Icc 2 100,
        urnMeasure[eventR1 ∩ eventR2 | eventReq (Fin.ofNat 101 r)] *
          urnMeasure (eventReq (Fin.ofNat 101 r)) := by
  rw [urnMeasure_total_prob]
  have hbij :
      (∑ r : Fin 101,
        urnMeasure[eventR1 ∩ eventR2 | eventReq r] * urnMeasure (eventReq r)) =
      ∑ r ∈ Finset.Icc 0 100,
        urnMeasure[eventR1 ∩ eventR2 | eventReq (Fin.ofNat 101 r)] *
          urnMeasure (eventReq (Fin.ofNat 101 r)) := by
    refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_Icc, zero_le, true_and]
      exact Nat.le_of_lt_succ r.isLt
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨⟨k, Nat.lt_succ_of_le hk.2⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      have hfin : Fin.ofNat 101 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rw [hfin]
  rw [hbij]
  have hsplit : Finset.Icc 0 100 = insert 0 (insert 1 (Finset.Icc 2 100)) := by decide
  rw [hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  rw [cond_eventR1_inter_eventR2_given_le_one (by decide),
    cond_eventR1_inter_eventR2_given_le_one (by decide)]
  simp

/-- Law of total probability for `r₁`, reducing to the summation range `r ∈ {1, …, 100}`
because the `r = 0` term vanishes. -/
theorem urnMeasure_eventR1_total :
    urnMeasure eventR1 =
      ∑ r ∈ Finset.Icc 1 100,
        urnMeasure[eventR1 | eventReq (Fin.ofNat 101 r)] *
          urnMeasure (eventReq (Fin.ofNat 101 r)) := by
  rw [urnMeasure_total_prob]
  have hbij :
      (∑ r : Fin 101, urnMeasure[eventR1 | eventReq r] * urnMeasure (eventReq r)) =
      ∑ r ∈ Finset.Icc 0 100,
        urnMeasure[eventR1 | eventReq (Fin.ofNat 101 r)] *
          urnMeasure (eventReq (Fin.ofNat 101 r)) := by
    refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_Icc, zero_le, true_and]
      exact Nat.le_of_lt_succ r.isLt
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨⟨k, Nat.lt_succ_of_le hk.2⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      have hfin : Fin.ofNat 101 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rw [hfin]
  rw [hbij]
  have hsplit : Finset.Icc 0 100 = insert 0 (Finset.Icc 1 100) := by decide
  rw [hsplit, Finset.sum_insert (by decide)]
  have h0 : Fin.ofNat 101 0 = (0 : Fin 101) := rfl
  rw [h0, cond_eventR1_given_zero]
  simp

end Papers.arxiv_2501_03238

end
