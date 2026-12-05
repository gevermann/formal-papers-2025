module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2510_03940.EvilReals

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Base-`b` Evilness Probabilities and Digit Polynomials

This module defines the base-`b` evilness probabilities `a_b(n)` (`evilProb`) and first-hit
probabilities `A_b(n, k)` (`evilHitProb`) under `evilDigitMeasure`, bridges them to Lebesgue
measure on `[1, b)` and `[0, 1)`, establishes the total probability identity
`∑' k, A_b(n, k) = a_b(n)`, and proves the finite-prefix polynomial factorization
`[X^n] (leadPoly b * tailPoly b ^ m * hitTailPoly b) = A_b(n, m + 2)` from
`hodes.tex` (`arXiv:2510.03940`).

## Main declarations

* `Papers.«arxiv-2510.03940».evilProb`, `Papers.«arxiv-2510.03940».evilHitProb`: base-`b`
  probabilities `a_b(n)` and `A_b(n, k)` under `evilDigitMeasure`, bridged to Lebesgue measure on
  `[1, b)` and `[0, 1)`.
* `Papers.«arxiv-2510.03940».hasSum_evilHitProb`, `Papers.«arxiv-2510.03940».summable_evilHitProb`,
  `Papers.«arxiv-2510.03940».tsum_evilHitProb`: countable additivity `∑' k, A_b(n, k) = a_b(n)`.
* `Papers.«arxiv-2510.03940».leadPoly`, `Papers.«arxiv-2510.03940».tailPoly`,
  `Papers.«arxiv-2510.03940».hitTailPoly`, `Papers.«arxiv-2510.03940».slicePoly`: polynomial
  probability generating functions of the initial, interior, and hitting digits.
* `Papers.«arxiv-2510.03940».one_sub_X_mul_sum_range`,
  `Papers.«arxiv-2510.03940».one_sub_X_mul_sum_Ico`,
  `Papers.«arxiv-2510.03940».leadPoly_mul_identity`,
  `Papers.«arxiv-2510.03940».tailPoly_mul_identity`,
  `Papers.«arxiv-2510.03940».hitTailPoly_mul_identity`: cleared-denominator polynomial identities.
* `Papers.«arxiv-2510.03940».coeff_slicePoly_eq_evilHitProb`: exact coefficient identification
  `(slicePoly b k).coeff n = A_b(n, k)`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940`):
  - Probability definitions `a_b(n)` (lines 92-93) and `A_b(n, k)` (lines 103-104):
    `evilProb`, `evilHitProb`, `tsum_evilHitProb`.
  - Probability generating functions of single digits (lines 111-130): `leadPoly`, `tailPoly`,
    `hitTailPoly`, `slicePoly`, `leadPoly_mul_identity`, `tailPoly_mul_identity`,
    `hitTailPoly_mul_identity`, `coeff_slicePoly_eq_evilHitProb`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal

/-! ### Base-`b` evilness and hitting-time probabilities -/

section Probabilities

/-- Probability `a_b(n)` that a random significant base-`b` digit sequence under
`evilDigitMeasure b hb` has some partial sum equal to `n`. -/
noncomputable def evilProb (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) : ℝ :=
  (evilDigitMeasure b hb {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}).toReal

/-- Definitional expansion of `evilProb`. -/
theorem evilProb_def (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    evilProb b hb n =
      (evilDigitMeasure b hb {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}).toReal :=
  (rfl)

/-- Probability `A_b(n, k)` that a random significant base-`b` digit sequence under
`evilDigitMeasure b hb` has its `k`-th partial sum equal to `n` for the first time. -/
noncomputable def evilHitProb (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) : ℝ :=
  (evilDigitMeasure b hb {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k}).toReal

/-- Definitional expansion of `evilHitProb`. -/
theorem evilHitProb_def (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) :
    evilHitProb b hb n k =
      (evilDigitMeasure b hb {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k}).toReal :=
  (rfl)

/-- Every probability `evilProb b hb n` is nonnegative. -/
theorem evilProb_nonneg (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) : 0 ≤ evilProb b hb n :=
  ENNReal.toReal_nonneg

/-- Every probability `evilProb b hb n` is at most `1`. -/
theorem evilProb_le_one (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) : evilProb b hb n ≤ 1 := by
  rw [evilProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    simpa only [ENNReal.ofReal_one] using prob_le_one)

/-- Every hitting-time probability `evilHitProb b hb n k` is nonnegative. -/
theorem evilHitProb_nonneg (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) :
    0 ≤ evilHitProb b hb n k :=
  ENNReal.toReal_nonneg

/-- Every hitting-time probability `evilHitProb b hb n k` is at most `1`. -/
theorem evilHitProb_le_one (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) :
    evilHitProb b hb n k ≤ 1 := by
  rw [evilHitProb_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    simpa only [ENNReal.ofReal_one] using prob_le_one)

/-- At `n = 0`, `evilProb b hb 0 = 1`. -/
@[simp]
theorem evilProb_zero (b : ℕ) [NeZero b] (hb : 1 < b) : evilProb b hb 0 = 1 := by
  have hset : {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ hasPartialSum_zero _
  rw [evilProb_def, hset, measure_univ, ENNReal.toReal_one]

/-- At `n = 0`, all mass hits at `k = 0`. -/
@[simp]
theorem evilHitProb_zero_right (b : ℕ) [NeZero b] (hb : 1 < b) (k : ℕ) :
    evilHitProb b hb 0 k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) 0 0} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ (isFirstHitAt_zero_iff _ 0).mpr rfl
    rw [evilHitProb_def, hset, measure_univ, ENNReal.toReal_one, ite_eq_left_iff.mpr (by tauto)]
  · have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) 0 k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦ hk ((isFirstHitAt_zero_iff _ k).mp h)
    rw [evilHitProb_def, hset, measure_empty, ENNReal.toReal_zero, ite_eq_right_iff.mpr (by tauto)]

/-- At `n + 1`, hitting at `k = 0` has probability `0`. -/
@[simp]
theorem evilHitProb_succ_zero (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    evilHitProb b hb (n + 1) 0 = 0 := by
  have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) (n + 1) 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω ↦ not_isFirstHitAt_zero_right _ (Nat.succ_pos n)
  rw [evilHitProb_def, hset, measure_empty, ENNReal.toReal_zero]

/-- Under normalized Lebesgue measure on `[1, b)`, the probability of `IsEvilAt b n` equals
`evilProb b hb n`. -/
theorem normLebIco1_isEvilAt_toReal {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    (normLebIco1 b {x : ℝ | IsEvilAt b n x}).toReal = evilProb b hb n := by
  rw [normLebIco1_isEvilAt hb n, evilProb_def]

/-- Under Lebesgue measure on `[0, 1)`, the measure of `{x ∈ [0, 1) | IsEvilAt b n x}` equals
`evilProb b hb n`. -/
theorem volume_Ico_isEvilAt_toReal {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    (volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAt b n x}).toReal = evilProb b hb n := by
  rw [volume_Ico_isEvilAt hb n, evilProb_def]

/-- Under normalized Lebesgue measure on `[1, b)`, the probability of `IsEvilAtLoc b n · k`
equals `evilHitProb b hb n k`. -/
theorem normLebIco1_isEvilAtLoc_toReal {b : ℕ} [NeZero b] (hb : 1 < b) (n k : ℕ) :
    (normLebIco1 b {x : ℝ | IsEvilAtLoc b n x k}).toReal = evilHitProb b hb n k := by
  rw [normLebIco1_isEvilAtLoc hb n k, evilHitProb_def]

/-- Under Lebesgue measure on `[0, 1)`, the measure of `{x ∈ [0, 1) | IsEvilAtLoc b n x k}`
equals `evilHitProb b hb n k`. -/
theorem volume_Ico_isEvilAtLoc_toReal {b : ℕ} [NeZero b] (hb : 1 < b) (n k : ℕ) :
    (volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAtLoc b n x k}).toReal = evilHitProb b hb n k := by
  rw [volume_Ico_isEvilAtLoc hb n k, evilHitProb_def]

private lemma isFirstHitAt_pairwiseDisjoint (b n : ℕ) :
    Pairwise fun k₁ k₂ : ℕ ↦
      Disjoint {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k₁}
        {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k₂} := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  exact hne (isFirstHitAt_unique h1 h2)

/-- The hitting-time probabilities `k ↦ evilHitProb b hb n k` are summable and sum to
`evilProb b hb n`. -/
theorem hasSum_evilHitProb (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    HasSum (fun k ↦ evilHitProb b hb n k) (evilProb b hb n) := by
  let S : ℕ → Set (ℕ → Fin b) := fun k ↦ {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k}
  have hunion : {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} = ⋃ k : ℕ, S k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    exact hasPartialSum_iff_exists_isFirstHitAt (fun i ↦ (ω i : ℕ)) n
  have hmeas_union : evilDigitMeasure b hb (⋃ k : ℕ, S k) =
      ∑' k : ℕ, evilDigitMeasure b hb (S k) :=
    measure_iUnion (isFirstHitAt_pairwiseDisjoint b n) (measurableSet_isFirstHitAt b n)
  have hne_top : (∑' k : ℕ, evilDigitMeasure b hb (S k)) ≠ ∞ := by
    rw [← hmeas_union]
    exact measure_ne_top _ _
  have hsum_toReal := ENNReal.tendsto_toReal hne_top
  have hsum_fin : ∀ s : Finset ℕ,
      (∑ k ∈ s, evilDigitMeasure b hb (S k)).toReal = ∑ k ∈ s, evilHitProb b hb n k := fun s ↦ by
    rw [ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _)]
    rfl
  rw [hasSum_iff_tendsto_nat_of_nonneg (evilHitProb_nonneg b hb n)]
  have htsum_tend :=
    (CompleteLattice.summable (f := fun k ↦ evilDigitMeasure b hb (S k))).hasSum.tendsto_sum_nat
  have hcomp := hsum_toReal.comp htsum_tend
  rw [← hmeas_union, ← hunion] at hcomp
  refine hcomp.congr fun N ↦ hsum_fin (Finset.range N)

/-- Summability of `k ↦ evilHitProb b hb n k`. -/
theorem summable_evilHitProb (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    Summable (fun k ↦ evilHitProb b hb n k) :=
  (hasSum_evilHitProb b hb n).summable

/-- Total probability identity `∑' k, A_b(n, k) = a_b(n)`. -/
theorem tsum_evilHitProb (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    (∑' k : ℕ, evilHitProb b hb n k) = evilProb b hb n :=
  (hasSum_evilHitProb b hb n).tsum_eq

private lemma evilDigitMeasure_prefixCylinder (b : ℕ) [NeZero b] (hb : 1 < b) {m : ℕ}
    (w : Fin (m + 1) → Fin b) :
    evilDigitMeasure b hb {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i} =
      (digitPMF b hb 0).toMeasure {w 0} *
        ∏ j : Fin m, (digitPMF b hb ((j : ℕ) + 1)).toMeasure {w j.succ} := by
  classical
  have hset_pi : {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i} =
      Set.pi ((Finset.range (m + 1) : Finset ℕ) : Set ℕ)
        (fun j ↦ if hj : j < m + 1 then {w ⟨j, hj⟩} else Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    refine ⟨fun h j hj ↦ ?_, fun h i ↦ ?_⟩
    · simp [hj, h ⟨j, hj⟩]
    · have h' := h (i : ℕ) i.isLt
      simpa [i.isLt] using h'
  rw [evilDigitMeasure_def, hset_pi, Measure.infinitePi_pi _ (fun _ _ ↦ by
    split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ)]
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (digitPMF b hb j).toMeasure
    (if hj : j < m + 1 then {w ⟨j, hj⟩} else Set.univ))]
  have hcongr : ∏ i : Fin (m + 1), (digitPMF b hb (i : ℕ)).toMeasure
        (if hj : (i : ℕ) < m + 1 then {w ⟨(i : ℕ), hj⟩} else Set.univ) =
      ∏ i : Fin (m + 1), (digitPMF b hb (i : ℕ)).toMeasure {w i} := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  rw [hcongr, Fin.prod_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ]

private lemma evilDigitMeasure_prefixCylinder_toReal (b : ℕ) [NeZero b] (hb : 1 < b) {m : ℕ}
    (w : Fin (m + 1) → Fin b) :
    (evilDigitMeasure b hb {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i}).toReal =
      (if (w 0 : ℕ) = 0 then (0 : ℝ) else ((b - 1 : ℕ) : ℝ)⁻¹) *
        ∏ _j : Fin m, ((b : ℝ)⁻¹) := by
  rw [evilDigitMeasure_prefixCylinder b hb w, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  · simp only [digitPMF_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      leadingDigitPMF_apply]
    split_ifs with h0
    · simp
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [digitPMF_succ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      tailDigitPMF_apply]

/-- Explicit value of `evilHitProb b hb (n + 1) 1` for `n ≥ 0`. -/
theorem evilHitProb_succ_one (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    evilHitProb b hb (n + 1) 1 = if n + 1 < b then ((b - 1 : ℕ) : ℝ)⁻¹ else 0 := by
  by_cases hlt : n + 1 < b
  · let d : Fin b := ⟨n + 1, hlt⟩
    have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) (n + 1) 1} =
        {ω : ℕ → Fin b | ∀ i : Fin 1, ω i = d} := by
      ext ω
      simp only [Set.mem_ofPred_eq, isFirstHitAt_fin_succ_iff, zero_add, Finset.sum_range_one,
        Fin.forall_fin_one, Fin.val_zero]
      constructor
      · rintro ⟨h0, _⟩
        exact Fin.ext h0
      · intro h0
        have hv : (ω 0 : ℕ) = n + 1 := congrArg Fin.val h0
        exact ⟨hv, by omega⟩
    rw [evilHitProb_def, hset, evilDigitMeasure_prefixCylinder_toReal b hb (m := 0) (fun _ ↦ d)]
    have hd0 : (d : ℕ) ≠ 0 := by simp [d]
    simp [hd0, hlt]
  · have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) (n + 1) 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        isFirstHitAt_fin_succ_iff, zero_add, Finset.sum_range_one]
      rintro ⟨h0, _⟩
      have hlt' : (ω 0 : ℕ) < b := (ω 0).isLt
      omega
    rw [evilHitProb_def, hset, measure_empty, ENNReal.toReal_zero, ite_eq_right_iff.mpr (by tauto)]

private lemma evilHitProb_add_two_eq_sum (b : ℕ) [NeZero b] (hb : 1 < b) (n m : ℕ) :
    evilHitProb b hb n (m + 2) =
      ∑ w : Fin (m + 2) → Fin b,
        if (∑ i : Fin (m + 2), (w i : ℕ)) = n ∧ 0 < (w (Fin.last (m + 1)) : ℕ) then
          (if (w 0 : ℕ) = 0 then (0 : ℝ) else ((b - 1 : ℕ) : ℝ)⁻¹) * ((b : ℝ)⁻¹) ^ (m + 1)
        else 0 := by
  classical
  let P : (Fin (m + 2) → Fin b) → Prop := fun w ↦
    (∑ i : Fin (m + 2), (w i : ℕ)) = n ∧ 0 < (w (Fin.last (m + 1)) : ℕ)
  let W : Finset (Fin (m + 2) → Fin b) := Finset.univ.filter P
  have hm_cyl : ∀ w : Fin (m + 2) → Fin b,
      MeasurableSet {ω : ℕ → Fin b | ∀ i : Fin (m + 2), ω i = w i} := fun w ↦ by
    rw [show {ω : ℕ → Fin b | ∀ i : Fin (m + 2), ω i = w i} =
        ⋂ i : Fin (m + 2), {ω : ℕ → Fin b | ω i = w i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)
  have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n (m + 2)} =
      ⋃ w ∈ W, {ω : ℕ → Fin b | ∀ i : Fin (m + 2), ω i = w i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isFirstHitAt_fin_succ_iff, Set.mem_iUnion,
      W, Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · rintro ⟨hsum, hpos⟩
      refine ⟨fun i ↦ ω (i : ℕ), ⟨?_, hpos⟩, fun _ ↦ rfl⟩
      rwa [Fin.sum_univ_eq_sum_range (fun i ↦ (ω i : ℕ))]
    · rintro ⟨w, ⟨hwsum, hwpos⟩, hω⟩
      have heq_sum : (∑ i ∈ Finset.range (m + 2), (ω i : ℕ)) =
          ∑ i : Fin (m + 2), (w i : ℕ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (ω i : ℕ))]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg Fin.val (hω i)
      have heq_last : ω (m + 1) = w (Fin.last (m + 1)) := by
        simpa using hω (Fin.last (m + 1))
      exact ⟨heq_sum.trans hwsum, heq_last ▸ hwpos⟩
  have hdisj : (W : Set (Fin (m + 2) → Fin b)).PairwiseDisjoint
      (fun w ↦ {ω : ℕ → Fin b | ∀ i : Fin (m + 2), ω i = w i}) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun i ↦ (h1 i).symm.trans (h2 i))
  rw [evilHitProb_def, hset, measure_biUnion_finset hdisj (fun w _ ↦ hm_cyl w),
    ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _)]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [evilDigitMeasure_prefixCylinder_toReal b hb (m := m + 1) w, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end Probabilities

/-! ### Polynomial digit generating functions and finite-prefix factorization -/

section DigitPolynomials

/-- Probability generating polynomial of the first (nonzero) base-`b` digit:
`(x + x^2 + ... + x^(b - 1)) / (b - 1)`. -/
noncomputable def leadPoly (b : ℕ) : Polynomial ℝ :=
  ∑ d ∈ Finset.Ico 1 b, Polynomial.C (((b - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ d

/-- Definitional expansion of `leadPoly`. -/
theorem leadPoly_def (b : ℕ) :
    leadPoly b = ∑ d ∈ Finset.Ico 1 b, Polynomial.C (((b - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ d :=
  (rfl)

/-- Probability generating polynomial of an unconstrained base-`b` digit:
`(1 + x + ... + x^(b - 1)) / b`. -/
noncomputable def tailPoly (b : ℕ) : Polynomial ℝ :=
  ∑ d ∈ Finset.range b, Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d

/-- Definitional expansion of `tailPoly`. -/
theorem tailPoly_def (b : ℕ) :
    tailPoly b = ∑ d ∈ Finset.range b, Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d :=
  (rfl)

/-- Generating polynomial of the final hitting digit (nonzero out of `b` uniform choices):
`(x + x^2 + ... + x^(b - 1)) / b`. -/
noncomputable def hitTailPoly (b : ℕ) : Polynomial ℝ :=
  ∑ d ∈ Finset.Ico 1 b, Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d

/-- Definitional expansion of `hitTailPoly`. -/
theorem hitTailPoly_def (b : ℕ) :
    hitTailPoly b = ∑ d ∈ Finset.Ico 1 b, Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d :=
  (rfl)

/-- Polynomial generating function `∑ n, A_b(n, k) X^n` for hitting time `k`. -/
noncomputable def slicePoly (b k : ℕ) : Polynomial ℝ :=
  match k with
  | 0 => 1
  | 1 => leadPoly b
  | m + 2 => leadPoly b * tailPoly b ^ m * hitTailPoly b

/-- Definitional expansion of `slicePoly` at `0`. -/
@[simp]
theorem slicePoly_zero (b : ℕ) : slicePoly b 0 = 1 :=
  (rfl)

/-- Definitional expansion of `slicePoly` at `1`. -/
@[simp]
theorem slicePoly_one (b : ℕ) : slicePoly b 1 = leadPoly b :=
  (rfl)

/-- Definitional expansion of `slicePoly` at `m + 2`. -/
@[simp]
theorem slicePoly_add_two (b m : ℕ) :
    slicePoly b (m + 2) = leadPoly b * tailPoly b ^ m * hitTailPoly b :=
  (rfl)

/-- Geometric sum identity `(1 - X) * ∑_{d=0}^{n-1} X^d = 1 - X^n` in `R[X]`. -/
theorem one_sub_X_mul_sum_range {R : Type*} [CommRing R] (n : ℕ) :
    (1 - Polynomial.X : Polynomial R) * ∑ d ∈ Finset.range n, Polynomial.X ^ d =
      1 - Polynomial.X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ, sub_mul, one_mul]
    ring

/-- Geometric sum identity `(1 - X) * ∑_{d=1}^{b-1} X^d = X * (1 - X^(b - 1))` for `1 ≤ b`. -/
theorem one_sub_X_mul_sum_Ico {R : Type*} [CommRing R] {b : ℕ} (hb : 1 ≤ b) :
    (1 - Polynomial.X : Polynomial R) * ∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d =
      Polynomial.X * (1 - Polynomial.X ^ (b - 1)) := by
  have h1 : (∑ d ∈ Finset.range b, Polynomial.X ^ d : Polynomial R) =
      1 + ∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb, zero_add, pow_zero]
  have h2 := one_sub_X_mul_sum_range (R := R) b
  rw [h1, mul_add, mul_one] at h2
  have hpow : (Polynomial.X : Polynomial R) ^ b = Polynomial.X * Polynomial.X ^ (b - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [hpow] at h2
  linear_combination h2

/-- Cleared-denominator identity for `leadPoly b` (`1 < b`):
`(b - 1)(1 - X) * leadPoly b = X * (1 - X ^ (b - 1))`. -/
theorem leadPoly_mul_identity {b : ℕ} (hb : 1 < b) :
    Polynomial.C ((b - 1 : ℕ) : ℝ) * (1 - Polynomial.X) * leadPoly b =
      Polynomial.X * (1 - Polynomial.X ^ (b - 1)) := by
  rw [leadPoly_def, ← Finset.mul_sum, mul_assoc, mul_left_comm (1 - Polynomial.X), ← mul_assoc,
    ← Polynomial.C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Polynomial.C_1,
    one_mul, one_sub_X_mul_sum_Ico hb.le]

/-- Cleared-denominator identity for `tailPoly b` (`0 < b`):
`b * (1 - X) * tailPoly b = 1 - X ^ b`. -/
theorem tailPoly_mul_identity {b : ℕ} [NeZero b] :
    Polynomial.C (b : ℝ) * (1 - Polynomial.X) * tailPoly b = 1 - Polynomial.X ^ b := by
  rw [tailPoly_def, ← Finset.mul_sum, mul_assoc, mul_left_comm (1 - Polynomial.X), ← mul_assoc,
    ← Polynomial.C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)), Polynomial.C_1,
    one_mul, one_sub_X_mul_sum_range]

/-- Cleared-denominator identity for `hitTailPoly b` (`1 < b`):
`b * (1 - X) * hitTailPoly b = X * (1 - X ^ (b - 1))`. -/
theorem hitTailPoly_mul_identity {b : ℕ} (hb : 1 < b) :
    Polynomial.C (b : ℝ) * (1 - Polynomial.X) * hitTailPoly b =
      Polynomial.X * (1 - Polynomial.X ^ (b - 1)) := by
  rw [hitTailPoly_def, ← Finset.mul_sum, mul_assoc, mul_left_comm (1 - Polynomial.X), ← mul_assoc,
    ← Polynomial.C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Polynomial.C_1,
    one_mul, one_sub_X_mul_sum_Ico hb.le]

private lemma leadPoly_eq_sum_fin (b : ℕ) [NeZero b] :
    leadPoly b = ∑ d : Fin b,
      Polynomial.C (if (d : ℕ) = 0 then (0 : ℝ) else ((b - 1 : ℕ) : ℝ)⁻¹) *
        Polynomial.X ^ (d : ℕ) := by
  rw [leadPoly_def]
  conv_rhs =>
    rw [Fin.sum_univ_eq_sum_range (fun d : ℕ ↦
      Polynomial.C (if d = 0 then (0 : ℝ) else ((b - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ d),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos b), zero_add]
  simp only [↓reduceIte, pow_zero, mul_one, map_zero, zero_add]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by
    have := (Finset.mem_Ico.mp hd).1
    omega
  simp [hd0]

private lemma tailPoly_eq_sum_fin (b : ℕ) :
    tailPoly b = ∑ d : Fin b, Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ (d : ℕ) := by
  rw [tailPoly_def,
    ← Fin.sum_univ_eq_sum_range (fun d : ℕ ↦ Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d)]

private lemma hitTailPoly_eq_sum_fin (b : ℕ) [NeZero b] :
    hitTailPoly b = ∑ d : Fin b,
      Polynomial.C (if 0 < (d : ℕ) then (b : ℝ)⁻¹ else (0 : ℝ)) * Polynomial.X ^ (d : ℕ) := by
  rw [hitTailPoly_def]
  conv_rhs =>
    rw [Fin.sum_univ_eq_sum_range (fun d : ℕ ↦
      Polynomial.C (if 0 < d then (b : ℝ)⁻¹ else (0 : ℝ)) * Polynomial.X ^ d),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos b), zero_add]
  simp only [lt_self_iff_false, ↓reduceIte, pow_zero, mul_one, map_zero, zero_add]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := (Finset.mem_Ico.mp hd).1
  simp [hd_pos]

private lemma prod_fin_sum_coeff_monomial (b : ℕ) (m : ℕ)
    (c : Fin (m + 2) → Fin b → ℝ) (n : ℕ) :
    (∏ i : Fin (m + 2), ∑ d : Fin b, Polynomial.C (c i d) * Polynomial.X ^ (d : ℕ)).coeff n =
      ∑ w : Fin (m + 2) → Fin b,
        if (∑ i : Fin (m + 2), (w i : ℕ)) = n then ∏ i : Fin (m + 2), c i (w i) else 0 := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hprod : (∏ i : Fin (m + 2), Polynomial.C (c i (w i)) * Polynomial.X ^ (w i : ℕ)) =
      Polynomial.C (∏ i : Fin (m + 2), c i (w i)) *
        Polynomial.X ^ (∑ i : Fin (m + 2), (w i : ℕ)) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm (a := n)]

/-- Exact coefficient identity: `(slicePoly b k).coeff n = evilHitProb b hb n k` for every `k`
and `n` (`1 < b`). -/
theorem coeff_slicePoly_eq_evilHitProb (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) :
    (slicePoly b k).coeff n = evilHitProb b hb n k := by
  rcases k with _ | _ | m
  · simp only [slicePoly_zero, Polynomial.coeff_one]
    cases n with
    | zero => simp
    | succ n => simp
  · rw [slicePoly_one, leadPoly_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    cases n with
    | zero =>
      rw [evilHitProb_zero_right, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd0 : (0 : ℕ) ≠ d := by
        have := (Finset.mem_Ico.mp hd).1
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hd0 h).elim)]
    | succ n =>
      rw [evilHitProb_succ_one b hb n, Finset.sum_ite_eq]
      simp
  · rw [slicePoly_add_two, evilHitProb_add_two_eq_sum b hb n m]
    let c : Fin (m + 2) → Fin b → ℝ := fun i d ↦
      if (i : ℕ) = 0 then (if (d : ℕ) = 0 then 0 else ((b - 1 : ℕ) : ℝ)⁻¹)
      else if (i : ℕ) = m + 1 then (if 0 < (d : ℕ) then (b : ℝ)⁻¹ else 0)
      else (b : ℝ)⁻¹
    have hprod_poly :
        leadPoly b * tailPoly b ^ m * hitTailPoly b =
          ∏ i : Fin (m + 2), ∑ d : Fin b, Polynomial.C (c i d) * Polynomial.X ^ (d : ℕ) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have h0 : ∑ d : Fin b, Polynomial.C (c 0 d) * Polynomial.X ^ (d : ℕ) = leadPoly b := by
        rw [leadPoly_eq_sum_fin]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [c]
      have hlast : ∑ d : Fin b,
          Polynomial.C (c (Fin.last m).succ d) * Polynomial.X ^ (d : ℕ) = hitTailPoly b := by
        rw [hitTailPoly_eq_sum_fin]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [c]
      have hmid : ∏ i : Fin m,
          ∑ d : Fin b, Polynomial.C (c i.castSucc.succ d) * Polynomial.X ^ (d : ℕ) =
          tailPoly b ^ m := by
        have hterm : ∀ i : Fin m,
            ∑ d : Fin b, Polynomial.C (c i.castSucc.succ d) * Polynomial.X ^ (d : ℕ) =
              tailPoly b := fun i ↦ by
          rw [tailPoly_eq_sum_fin]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hne0 : (i.castSucc.succ : ℕ) ≠ 0 := by simp
          have hnem : (i.castSucc.succ : ℕ) ≠ m + 1 := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          have hc : c i.castSucc.succ d = (b : ℝ)⁻¹ := by
            dsimp only [c]
            rw [ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hnem h).elim)]
          rw [hc]
        rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [h0, hlast, hmid, mul_assoc]
    rw [hprod_poly, prod_fin_sum_coeff_monomial]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hprod_c : ∏ i : Fin (m + 2), c i (w i) =
        (if (w 0 : ℕ) = 0 then (0 : ℝ) else ((b - 1 : ℕ) : ℝ)⁻¹) *
          (if 0 < (w (Fin.last (m + 1)) : ℕ) then ((b : ℝ)⁻¹) ^ (m + 1) else 0) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have h0 : c 0 (w 0) = if (w 0 : ℕ) = 0 then (0 : ℝ) else ((b - 1 : ℕ) : ℝ)⁻¹ := by simp [c]
      have hlast : c (Fin.last m).succ (w (Fin.last m).succ) =
          if 0 < (w (Fin.last (m + 1)) : ℕ) then (b : ℝ)⁻¹ else 0 := by
        have hw : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp [c, hw]
      have hmid : ∏ i : Fin m, c i.castSucc.succ (w i.castSucc.succ) = ((b : ℝ)⁻¹) ^ m := by
        have hterm : ∀ i : Fin m, c i.castSucc.succ (w i.castSucc.succ) = (b : ℝ)⁻¹ := fun i ↦ by
          have hne0 : (i.castSucc.succ : ℕ) ≠ 0 := by simp
          have hnem : (i.castSucc.succ : ℕ) ≠ m + 1 := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          dsimp only [c]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne0 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnem h).elim)]
        rw [Finset.prod_congr rfl (fun i _ ↦ hterm i), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [h0, hlast, hmid]
      congr 1
      split_ifs <;> simp [pow_succ']
      ring
    rw [hprod_c]
    by_cases hsum : (∑ i : Fin (m + 2), (w i : ℕ)) = n <;>
      by_cases hpos : 0 < (w (Fin.last (m + 1)) : ℕ) <;>
      simp [hsum, hpos]

end DigitPolynomials

end Papers.arxiv_2510_03940
