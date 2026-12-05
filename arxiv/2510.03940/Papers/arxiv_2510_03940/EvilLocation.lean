module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2510_03940.BivariateGenerating

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The Conditional `evilLocation` Random Variable, Moments, and Euler Operator

This module formalizes the random variable `evil-location` on the conditional probability space of
`n`-evil numbers in base `b > 1` (`hodes.tex`, lines 160-168),
proves uniform exponential decay `A_b(n, m + 2) ≤ 2^n (3/4)^m`, establishes `MemLp` and exact
moment/central-moment identities across the digit-sequence and normalized Lebesgue conditional
spaces `[1, b)` and `[0, 1)`, and identifies the raw moment generating function with the iterated
Euler operator `(t d/dt)^i H_b(x, t)|_{t=1}`.

## Main declarations

* `Papers.«arxiv-2510.03940».seqEvilLoc`, `Papers.«arxiv-2510.03940».seqEvilLocReal`,
  `Papers.«arxiv-2510.03940».evilLocation`, `Papers.«arxiv-2510.03940».evilLocReal`:
  first hitting-time random variable on base-`b` digit sequences and real numbers.
* `Papers.«arxiv-2510.03940».condEvilDigitMeasure`, `Papers.«arxiv-2510.03940».condEvilLebIco1`,
  `Papers.«arxiv-2510.03940».condEvilLebIco01`: canonical conditional probability spaces on `n`-evil
  sequences and reals, with pushforward equivalences `map_significantDigits_condEvilLebIco1` and
  `map_significantDigits_condEvilLebIco01`.
* `Papers.«arxiv-2510.03940».evilHitProb_le_two_pow_mul_three_fourths_pow`,
  `Papers.«arxiv-2510.03940».summable_pow_mul_evilHitProb`,
  `Papers.«arxiv-2510.03940».rawMomentSum`, `Papers.«arxiv-2510.03940».rawMomentSeries`:
  exponential tail decay in `k`, moment summability, raw moment sums `∑' k, k^i A_b(n, k)`, and
  their formal power series.
* `Papers.«arxiv-2510.03940».memLp_evilLocReal_ico1`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ico1`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ico01`,
  `Papers.«arxiv-2510.03940».centralMoment_evilLocReal_eq_digit`: exact formulas for
  `ProbabilityTheory.moment` and `ProbabilityTheory.centralMoment` on `[1, b)` and `[0, 1)`.
* `Papers.«arxiv-2510.03940».eulerOp`,
  `Papers.«arxiv-2510.03940».iterate_eulerOp_bivarSum_eq`,
  `Papers.«arxiv-2510.03940».iterate_eulerOp_theorem2_rhs_eq`: termwise and closed-form
  evaluation of `(t d/dt)^i H_b(x, t)|_{t=1}` on `‖x‖ < 1`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940`):
  - Conditional random variable `evil-location` on `n`-evil numbers (lines 160-161):
    `evilLocation`, `evilLocReal`, `condEvilLebIco1`, `condEvilLebIco01`, `moment_evilLocReal_ico1`.
  - Moment generating operator `(t d/dt)^i H_b(x, t)|_{t=1}` (line 163):
    `eulerOp`, `iterate_eulerOp_bivarSum_eq`, `iterate_eulerOp_theorem2_rhs_eq`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal PowerSeries ProbabilityTheory Topology

/-! ### Conditional `evilLocation` random variable and probability spaces -/

section ConditionalSpaces

/-- First index `k` at which `digitPartialSum (fun i ↦ (ω i : ℕ)) k = n`, or `0` if `n` is
never attained. -/
noncomputable def seqEvilLoc (b n : ℕ) (ω : ℕ → Fin b) : ℕ :=
  @dite ℕ (HasPartialSum (fun i ↦ ((ω i : Fin b) : ℕ)) n) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional expansion of `seqEvilLoc`. -/
theorem seqEvilLoc_def (b n : ℕ) (ω : ℕ → Fin b) :
    seqEvilLoc b n ω =
      @dite ℕ (HasPartialSum (fun i ↦ (ω i : ℕ)) n) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) :=
  (rfl)

/-- Real-valued version of `seqEvilLoc` for `ProbabilityTheory.moment` and `centralMoment`. -/
noncomputable def seqEvilLocReal (b n : ℕ) (ω : ℕ → Fin b) : ℝ :=
  (seqEvilLoc b n ω : ℝ)

/-- Definitional expansion of `seqEvilLocReal`. -/
theorem seqEvilLocReal_def (b n : ℕ) (ω : ℕ → Fin b) :
    seqEvilLocReal b n ω = (seqEvilLoc b n ω : ℝ) :=
  (rfl)

/-- Evil-location random variable `evilLocation b n x` of a real number `x : ℝ` in base `b`. -/
noncomputable def evilLocation (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) : ℕ :=
  seqEvilLoc b n (significantDigits b x)

/-- Definitional expansion of `evilLocation`. -/
theorem evilLocation_def (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) :
    evilLocation b n x = seqEvilLoc b n (significantDigits b x) :=
  (rfl)

/-- Real-valued evil-location random variable `evilLocReal b n x := (evilLocation b n x : ℝ)`. -/
noncomputable def evilLocReal (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) : ℝ :=
  (evilLocation b n x : ℝ)

/-- Definitional expansion of `evilLocReal`. -/
theorem evilLocReal_def (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) :
    evilLocReal b n x = (evilLocation b n x : ℝ) :=
  (rfl)

/-- Characterization of `seqEvilLoc b n ω = k` when `ω` has partial sum `n`. -/
theorem seqEvilLoc_eq_iff_of_hasPartialSum {b n : ℕ} {ω : ℕ → Fin b}
    (h : HasPartialSum (fun i ↦ (ω i : ℕ)) n) (k : ℕ) :
    seqEvilLoc b n ω = k ↔ IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k := by
  have hspec : IsFirstHitAt (fun i ↦ (ω i : ℕ)) n (@Nat.find _ (Classical.decPred _) h) :=
    ⟨@Nat.find_spec _ (Classical.decPred _) h,
      fun j hj ↦ @Nat.find_min _ (Classical.decPred _) h j hj⟩
  have hval : seqEvilLoc b n ω = @Nat.find _ (Classical.decPred _) h := by
    rw [seqEvilLoc_def]
    split_ifs
    rfl
  constructor
  · rintro rfl
    exact hval ▸ hspec
  · intro hk
    exact hval.trans (isFirstHitAt_unique hspec hk)

/-- Preimage of `{k}` under `seqEvilLoc b n` intersected with `{ω | HasPartialSum ... n}` equals
`{ω | IsFirstHitAt ... n k}`. -/
theorem hasPartialSum_inter_seqEvilLoc_eq (b n k : ℕ) :
    {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} ∩
        {ω : ℕ → Fin b | seqEvilLoc b n ω = k} =
      {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hloc⟩
    exact (seqEvilLoc_eq_iff_of_hasPartialSum h k).mp hloc
  · intro hk
    have h : HasPartialSum (fun i ↦ (ω i : ℕ)) n := ⟨k, hk.1⟩
    exact ⟨h, (seqEvilLoc_eq_iff_of_hasPartialSum h k).mpr hk⟩

/-- `seqEvilLoc b n` is measurable on `ℕ → Fin b`. -/
theorem measurable_seqEvilLoc (b n : ℕ) : Measurable (seqEvilLoc b n) := by
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hpre : seqEvilLoc b n ⁻¹' {0} =
        ({ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}ᶜ) ∪
          {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      by_cases h : HasPartialSum (fun i ↦ (ω i : ℕ)) n
      · rw [seqEvilLoc_eq_iff_of_hasPartialSum h 0]
        tauto
      · have heq0 : seqEvilLoc b n ω = 0 := by
          rw [seqEvilLoc_def]
          split_ifs
          rfl
        have hnot : ¬ IsFirstHitAt (fun i ↦ (ω i : ℕ)) n 0 := fun hhit ↦ h ⟨0, hhit.1⟩
        tauto
    rw [hpre]
    exact (measurableSet_hasPartialSum b n).compl.union (measurableSet_isFirstHitAt b n 0)
  · have hpre : seqEvilLoc b n ⁻¹' {k} =
        {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      by_cases h : HasPartialSum (fun i ↦ (ω i : ℕ)) n
      · exact seqEvilLoc_eq_iff_of_hasPartialSum h k
      · have heq0 : seqEvilLoc b n ω = 0 := by
          rw [seqEvilLoc_def]
          split_ifs
          rfl
        have hnot : ¬ IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k := fun hhit ↦ h ⟨k, hhit.1⟩
        constructor
        · intro heq
          exact absurd (heq.symm.trans heq0) hk
        · intro hhit
          exact absurd hhit hnot
    rw [hpre]
    exact measurableSet_isFirstHitAt b n k

/-- `seqEvilLocReal b n` is measurable on `ℕ → Fin b`. -/
theorem measurable_seqEvilLocReal (b n : ℕ) : Measurable (seqEvilLocReal b n) :=
  measurable_from_top.comp (measurable_seqEvilLoc b n)

/-- `evilLocation b n` is Borel measurable on `ℝ` (`1 < b`). -/
theorem measurable_evilLocation {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    Measurable (evilLocation b n) :=
  (measurable_seqEvilLoc b n).comp (measurable_significantDigits hb)

/-- `evilLocReal b n` is Borel measurable on `ℝ` (`1 < b`). -/
theorem measurable_evilLocReal {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    Measurable (evilLocReal b n) :=
  measurable_from_top.comp (measurable_evilLocation hb n)

/-- Conditional probability measure on digit sequences having partial sum `n`. -/
noncomputable def condEvilDigitMeasure (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    Measure (ℕ → Fin b) :=
  (evilDigitMeasure b hb)[|{ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}]

/-- Definitional expansion of `condEvilDigitMeasure`. -/
theorem condEvilDigitMeasure_def (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    condEvilDigitMeasure b hb n =
      (evilDigitMeasure b hb)[|{ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}] :=
  (rfl)

/-- Conditional probability measure on `[1, b)` given `IsEvilAt b n`. -/
noncomputable def condEvilLebIco1 (b : ℕ) [NeZero b] (n : ℕ) : Measure ℝ :=
  (normLebIco1 b)[|{x : ℝ | IsEvilAt b n x}]

/-- Definitional expansion of `condEvilLebIco1`. -/
theorem condEvilLebIco1_def (b : ℕ) [NeZero b] (n : ℕ) :
    condEvilLebIco1 b n = (normLebIco1 b)[|{x : ℝ | IsEvilAt b n x}] :=
  (rfl)

/-- Conditional probability measure on `[0, 1)` given `IsEvilAt b n`. -/
noncomputable def condEvilLebIco01 (b : ℕ) [NeZero b] (n : ℕ) : Measure ℝ :=
  normLebIco01[|{x : ℝ | IsEvilAt b n x}]

/-- Definitional expansion of `condEvilLebIco01`. -/
theorem condEvilLebIco01_def (b : ℕ) [NeZero b] (n : ℕ) :
    condEvilLebIco01 b n = normLebIco01[|{x : ℝ | IsEvilAt b n x}] :=
  (rfl)

/-- For `1 < b` and any `n`, `condEvilDigitMeasure b hb n` is a probability measure. -/
theorem isProbabilityMeasure_condEvilDigitMeasure (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    IsProbabilityMeasure (condEvilDigitMeasure b hb n) := by
  have hne : evilDigitMeasure b hb {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} ≠ 0 := by
    intro h0
    have hpos := evilProb_pos b hb n
    rw [evilProb_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact cond_isProbabilityMeasure hne

/-- For `1 < b` and any `n`, `condEvilLebIco1 b n` is a probability measure. -/
theorem isProbabilityMeasure_condEvilLebIco1 {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    IsProbabilityMeasure (condEvilLebIco1 b n) := by
  have : IsProbabilityMeasure (normLebIco1 b) := isProbabilityMeasure_normLebIco1 hb
  have hne : normLebIco1 b {x : ℝ | IsEvilAt b n x} ≠ 0 := by
    rw [normLebIco1_isEvilAt hb n]
    intro h0
    have hpos := evilProb_pos b hb n
    rw [evilProb_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact cond_isProbabilityMeasure hne

/-- For `1 < b` and any `n`, `condEvilLebIco01 b n` is a probability measure. -/
theorem isProbabilityMeasure_condEvilLebIco01 {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    IsProbabilityMeasure (condEvilLebIco01 b n) := by
  have hne : normLebIco01 {x : ℝ | IsEvilAt b n x} ≠ 0 := by
    have h1 : normLebIco01 {x : ℝ | IsEvilAt b n x} =
        volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAt b n x} := by
      rw [normLebIco01_def, Measure.restrict_apply (measurableSet_isEvilAt hb n)]
      congr 1; ext x; simp [and_comm]
    rw [h1, volume_Ico_isEvilAt hb n]
    intro h0
    have hpos := evilProb_pos b hb n
    rw [evilProb_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact cond_isProbabilityMeasure hne

/-- Pushforward of `condEvilLebIco1 b n` by `significantDigits b` equals
`condEvilDigitMeasure b hb n`. -/
theorem map_significantDigits_condEvilLebIco1 {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    (condEvilLebIco1 b n).map (significantDigits b) = condEvilDigitMeasure b hb n := by
  ext A hA
  let E : Set (ℕ → Fin b) := {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}
  have hE : MeasurableSet E := measurableSet_hasPartialSum b n
  have hpreE : significantDigits b ⁻¹' E = {x : ℝ | IsEvilAt b n x} := rfl
  have hmap := map_significantDigits_normLebIco1 hb
  rw [Measure.map_apply (measurable_significantDigits hb) hA, condEvilLebIco1_def,
    condEvilDigitMeasure_def, cond_apply (measurableSet_isEvilAt hb n), cond_apply hE, ← hpreE,
    ← Set.preimage_inter, ← Measure.map_apply (measurable_significantDigits hb) hE,
    ← Measure.map_apply (measurable_significantDigits hb) (hE.inter hA), hmap]

/-- Pushforward of `condEvilLebIco01 b n` by `significantDigits b` equals
`condEvilDigitMeasure b hb n`. -/
theorem map_significantDigits_condEvilLebIco01 {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    (condEvilLebIco01 b n).map (significantDigits b) = condEvilDigitMeasure b hb n := by
  ext A hA
  let E : Set (ℕ → Fin b) := {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}
  have hE : MeasurableSet E := measurableSet_hasPartialSum b n
  have hpreE : significantDigits b ⁻¹' E = {x : ℝ | IsEvilAt b n x} := rfl
  have hmap := map_significantDigits_volume_Ico hb
  rw [Measure.map_apply (measurable_significantDigits hb) hA, condEvilLebIco01_def,
    condEvilDigitMeasure_def, cond_apply (measurableSet_isEvilAt hb n), cond_apply hE, ← hpreE,
    ← Set.preimage_inter, ← Measure.map_apply (measurable_significantDigits hb) hE,
    ← Measure.map_apply (measurable_significantDigits hb) (hE.inter hA), hmap]

/-- Law of `seqEvilLoc b n` on singletons `{k}` under `condEvilDigitMeasure b hb n`. -/
theorem map_seqEvilLoc_condEvilDigitMeasure_singleton (b : ℕ) [NeZero b] (hb : 1 < b) (n k : ℕ) :
    ((condEvilDigitMeasure b hb n).map (seqEvilLoc b n)) {k} =
      ENNReal.ofReal (evilHitProb b hb n k / evilProb b hb n) := by
  rw [Measure.map_apply (measurable_seqEvilLoc b n) (measurableSet_singleton k),
    condEvilDigitMeasure_def, cond_apply (measurableSet_hasPartialSum b n),
    show {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} ∩ (seqEvilLoc b n ⁻¹' {k}) =
      {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} from
        hasPartialSum_inter_seqEvilLoc_eq b n k]
  have ha : evilDigitMeasure b hb {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} =
      ENNReal.ofReal (evilProb b hb n) := by
    rw [evilProb_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hA : evilDigitMeasure b hb {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} =
      ENNReal.ofReal (evilHitProb b hb n k) := by
    rw [evilHitProb_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ha, hA, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (evilProb_nonneg b hb n)),
    ENNReal.ofReal_inv_of_pos (evilProb_pos b hb n)]

/-- `IdentDistrib` between `evilLocReal b n` on `condEvilLebIco1 b n` and `seqEvilLocReal b n` on
`condEvilDigitMeasure b hb n`. -/
theorem identDistrib_evilLocReal_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    IdentDistrib (evilLocReal b n) (seqEvilLocReal b n)
      (condEvilLebIco1 b n) (condEvilDigitMeasure b hb n) := by
  refine ⟨(measurable_evilLocReal hb n).aemeasurable,
    (measurable_seqEvilLocReal b n).aemeasurable, ?_⟩
  rw [show evilLocReal b n = seqEvilLocReal b n ∘ significantDigits b from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_seqEvilLocReal b n).aemeasurable
      (measurable_significantDigits hb).aemeasurable,
    map_significantDigits_condEvilLebIco1 hb n]

/-- `IdentDistrib` between `evilLocReal b n` on `condEvilLebIco01 b n` and `seqEvilLocReal b n` on
`condEvilDigitMeasure b hb n`. -/
theorem identDistrib_evilLocReal_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    IdentDistrib (evilLocReal b n) (seqEvilLocReal b n)
      (condEvilLebIco01 b n) (condEvilDigitMeasure b hb n) := by
  refine ⟨(measurable_evilLocReal hb n).aemeasurable,
    (measurable_seqEvilLocReal b n).aemeasurable, ?_⟩
  rw [show evilLocReal b n = seqEvilLocReal b n ∘ significantDigits b from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_seqEvilLocReal b n).aemeasurable
      (measurable_significantDigits hb).aemeasurable,
    map_significantDigits_condEvilLebIco01 hb n]

end ConditionalSpaces

/-! ### Exponential decay of `A_b(n, k)` in `k` and moment summability -/

section TailBounds

private lemma coeff_nonneg_leadPoly (b k : ℕ) : 0 ≤ (leadPoly b).coeff k := by
  rw [leadPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> positivity

private lemma coeff_nonneg_tailPoly (b k : ℕ) : 0 ≤ (tailPoly b).coeff k := by
  rw [tailPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> positivity

private lemma coeff_nonneg_hitTailPoly (b k : ℕ) : 0 ≤ (hitTailPoly b).coeff k := by
  rw [hitTailPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun d _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> positivity

private lemma coeff_nonneg_mul {p q : Polynomial ℝ} (hp : ∀ k, 0 ≤ p.coeff k)
    (hq : ∀ k, 0 ≤ q.coeff k) (n : ℕ) : 0 ≤ (p * q).coeff n := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)

private lemma coeff_nonneg_pow {p : Polynomial ℝ} (hp : ∀ k, 0 ≤ p.coeff k) (m n : ℕ) :
    0 ≤ (p ^ m).coeff n := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    exact coeff_nonneg_mul ih hp n

private lemma coeff_mul_pow_le_eval {p : Polynomial ℝ} (hp : ∀ k, 0 ≤ p.coeff k)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : p.coeff n * x ^ n ≤ p.eval x := by
  rw [Polynomial.eval_eq_sum]
  by_cases hn : n ∈ p.support
  · refine Finset.single_le_sum (fun k _ ↦ mul_nonneg (hp k) (pow_nonneg hx k)) hn
  · have hc0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [hc0, zero_mul]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (pow_nonneg hx k)

/-- At `x = 1 / 2`, `tailPoly b` evaluates to at most `3 / 4` for every `b > 1`. -/
theorem tailPoly_eval_half_le {b : ℕ} (hb : 1 < b) :
    (tailPoly b).eval (1 / 2 : ℝ) ≤ 3 / 4 := by
  rw [tailPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hsum : (∑ d ∈ Finset.range b,
      (Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d).eval (1 / 2 : ℝ)) =
      (b : ℝ)⁻¹ * ∑ d ∈ Finset.range b, ((1 / 2 : ℝ) ^ d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  rw [hsum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < b), zero_add,
    pow_zero]
  have hIco : ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d ≤ ∑ _d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hle : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
    simpa using hle
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hIco
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hmul : (b : ℝ)⁻¹ * (1 + ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d) ≤
      (b : ℝ)⁻¹ * (1 + ((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by gcongr
  refine hmul.trans ?_
  rw [inv_mul_le_iff₀ hb_pos, Nat.cast_sub hb.le, Nat.cast_one]
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  linarith

private lemma leadPoly_eval_half_le {b : ℕ} (hb : 1 < b) :
    (leadPoly b).eval (1 / 2 : ℝ) ≤ 1 / 2 := by
  rw [leadPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hsum : (∑ d ∈ Finset.Ico 1 b,
      (Polynomial.C (((b - 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ^ d).eval (1 / 2 : ℝ)) =
      ((b - 1 : ℕ) : ℝ)⁻¹ * ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  rw [hsum]
  have hle : ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d ≤ ∑ _d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hpow : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Ico.mp hd).1
    simpa using hpow
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
  have hbm1 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  calc
    ((b - 1 : ℕ) : ℝ)⁻¹ * ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d
      ≤ ((b - 1 : ℕ) : ℝ)⁻¹ * (((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by gcongr
    _ = 1 / 2 := inv_mul_cancel_left₀ hbm1.ne' (1 / 2 : ℝ)

private lemma hitTailPoly_eval_half_le {b : ℕ} (hb : 1 < b) :
    (hitTailPoly b).eval (1 / 2 : ℝ) ≤ 1 / 2 := by
  rw [hitTailPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hsum : (∑ d ∈ Finset.Ico 1 b,
      (Polynomial.C ((b : ℝ)⁻¹) * Polynomial.X ^ d).eval (1 / 2 : ℝ)) =
      (b : ℝ)⁻¹ * ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  rw [hsum]
  have hle : ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d ≤ ∑ _d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) := by
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hpow : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Ico.mp hd).1
    simpa using hpow
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hle
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  calc
    (b : ℝ)⁻¹ * ∑ d ∈ Finset.Ico 1 b, (1 / 2 : ℝ) ^ d
      ≤ (b : ℝ)⁻¹ * (((b - 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by gcongr
    _ ≤ (b : ℝ)⁻¹ * ((b : ℝ) * (1 / 2 : ℝ)) := by
        gcongr
        exact_mod_cast Nat.sub_le b 1
    _ = 1 / 2 := inv_mul_cancel_left₀ hb_pos.ne' (1 / 2 : ℝ)

/-- Uniform exponential tail bound in `k = m + 2`: `A_b(n, m + 2) ≤ 2^n * (3 / 4)^m`. -/
theorem evilHitProb_le_two_pow_mul_three_fourths_pow (b : ℕ) [NeZero b] (hb : 1 < b) (n m : ℕ) :
    evilHitProb b hb n (m + 2) ≤ (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ m := by
  rw [← coeff_slicePoly_eq_evilHitProb b hb n (m + 2), slicePoly_add_two]
  have hnn : ∀ k, 0 ≤ (leadPoly b * tailPoly b ^ m * hitTailPoly b).coeff k := fun k ↦
    coeff_nonneg_mul
      (coeff_nonneg_mul (coeff_nonneg_leadPoly b) (coeff_nonneg_pow (coeff_nonneg_tailPoly b) m))
      (coeff_nonneg_hitTailPoly b) k
  have heval_le := coeff_mul_pow_le_eval (hnn) (by norm_num : (0 : ℝ) ≤ 1 / 2) n
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hle_eval : (leadPoly b * tailPoly b ^ m * hitTailPoly b).coeff n ≤
      (2 : ℝ) ^ n * (leadPoly b * tailPoly b ^ m * hitTailPoly b).eval (1 / 2 : ℝ) := by
    have h2 : (2 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n)⁻¹ := by
      rw [one_div, inv_pow, inv_inv]
    rw [h2, inv_mul_eq_div, le_div_iff₀ hpow_pos]
    exact heval_le
  refine hle_eval.trans ?_
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow]
  have hL := leadPoly_eval_half_le hb
  have hT := tailPoly_eval_half_le hb
  have hH := hitTailPoly_eval_half_le hb
  have hL0 : 0 ≤ (leadPoly b).eval (1 / 2 : ℝ) := by
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (coeff_nonneg_leadPoly b k) (by positivity)
  have hT0 : 0 ≤ (tailPoly b).eval (1 / 2 : ℝ) := by
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (coeff_nonneg_tailPoly b k) (by positivity)
  have hH0 : 0 ≤ (hitTailPoly b).eval (1 / 2 : ℝ) := by
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (coeff_nonneg_hitTailPoly b k) (by positivity)
  have hprod : (leadPoly b).eval (1 / 2 : ℝ) * (tailPoly b).eval (1 / 2 : ℝ) ^ m *
      (hitTailPoly b).eval (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ m := by
    calc
      (leadPoly b).eval (1 / 2 : ℝ) * (tailPoly b).eval (1 / 2 : ℝ) ^ m *
          (hitTailPoly b).eval (1 / 2 : ℝ)
        ≤ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ m * (1 / 2 : ℝ) := by
          gcongr
      _ ≤ 1 * (3 / 4 : ℝ) ^ m * 1 := by
          gcongr <;> norm_num
      _ = (3 / 4 : ℝ) ^ m := by ring
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

/-- For every `r : ℕ` and `n : ℕ`, `k ↦ (k : ℝ)^r * evilHitProb b hb n k` is summable. -/
theorem summable_pow_mul_evilHitProb (b : ℕ) [NeZero b] (hb : 1 < b) (n r : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ r * evilHitProb b hb n k := by
  rw [← summable_nat_add_iff 2]
  have hbase : Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ r * (3 / 4 : ℝ) ^ m := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one r
      (by norm_num : ‖(3 / 4 : ℝ)‖ < 1)
    have hs2 := (summable_nat_add_iff (k := 2) (f := fun k ↦ (k : ℝ) ^ r * (3 / 4 : ℝ) ^ k)).mpr
      hs
    have heq : (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ r * (3 / 4 : ℝ) ^ m) =
        fun m : ℕ ↦ ((3 / 4 : ℝ) ^ 2)⁻¹ * (((m + 2 : ℕ) : ℝ) ^ r * (3 / 4 : ℝ) ^ (m + 2)) := by
      ext m
      rw [pow_add]
      ring
    rw [heq]
    exact hs2.mul_left _
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity)
    (evilHitProb_nonneg b hb n (m + 2))) (fun m ↦ ?_) (hbase.mul_left ((2 : ℝ) ^ n))
  calc
    ((m + 2 : ℕ) : ℝ) ^ r * evilHitProb b hb n (m + 2)
      ≤ ((m + 2 : ℕ) : ℝ) ^ r * ((2 : ℝ) ^ n * (3 / 4 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (evilHitProb_le_two_pow_mul_three_fourths_pow b hb n m)
          (by positivity)
    _ = (2 : ℝ) ^ n * (((m + 2 : ℕ) : ℝ) ^ r * (3 / 4 : ℝ) ^ m) := by ring

/-- Unnormalized `i`-th raw moment sum `∑' k, k^i * A_b(n, k)` for `n`-evil sequences in
base `b`. -/
noncomputable def rawMomentSum (b : ℕ) [NeZero b] (hb : 1 < b) (i n : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ i * evilHitProb b hb n k

/-- Definitional expansion of `rawMomentSum`. -/
theorem rawMomentSum_def (b : ℕ) [NeZero b] (hb : 1 < b) (i n : ℕ) :
    rawMomentSum b hb i n = ∑' k : ℕ, (k : ℝ) ^ i * evilHitProb b hb n k :=
  (rfl)

/-- The `0`-th raw moment sum equals `evilProb b hb n`. -/
@[simp]
theorem rawMomentSum_zero (b : ℕ) [NeZero b] (hb : 1 < b) (n : ℕ) :
    rawMomentSum b hb 0 n = evilProb b hb n := by
  simp [rawMomentSum_def, tsum_evilHitProb]

/-- Formal power series `∑_{n=0}^∞ rawMomentSum b hb i n X^n` of the `i`-th unnormalized raw
moment sums in base `b > 1`. -/
noncomputable def rawMomentSeries (b : ℕ) [NeZero b] (hb : 1 < b) (i : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk (rawMomentSum b hb i)

/-- Definitional expansion of `rawMomentSeries`. -/
theorem rawMomentSeries_def (b : ℕ) [NeZero b] (hb : 1 < b) (i : ℕ) :
    rawMomentSeries b hb i = PowerSeries.mk (rawMomentSum b hb i) :=
  (rfl)

/-- Coefficient extraction for `rawMomentSeries`. -/
@[simp, grind =]
theorem coeff_rawMomentSeries (b : ℕ) [NeZero b] (hb : 1 < b) (i n : ℕ) :
    PowerSeries.coeff n (rawMomentSeries b hb i) = rawMomentSum b hb i n := by
  rw [rawMomentSeries_def, PowerSeries.coeff_mk]

/-- At order `i = 0`, `rawMomentSeries b hb 0` coincides with `evilSeries b hb`. -/
@[simp]
theorem rawMomentSeries_zero (b : ℕ) [NeZero b] (hb : 1 < b) :
    rawMomentSeries b hb 0 = evilSeries b hb := by
  ext n
  rw [coeff_rawMomentSeries, coeff_evilSeries, rawMomentSum_zero]

end TailBounds

/-! ### Moment and central-moment identities on the conditional spaces -/

section ConditionalMoments

/-- For every `p : ℕ` and `n : ℕ`, `seqEvilLocReal b n` belongs to `Lp p` under
`condEvilDigitMeasure b hb n`. -/
theorem memLp_seqEvilLocReal (b : ℕ) [NeZero b] (hb : 1 < b) (n p : ℕ) :
    MemLp (seqEvilLocReal b n) p (condEvilDigitMeasure b hb n) := by
  have hm : AEStronglyMeasurable (seqEvilLocReal b n) (condEvilDigitMeasure b hb n) :=
    (measurable_seqEvilLocReal b n).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [Nat.cast_zero]
    exact memLp_zero_iff_aestronglyMeasurable.mpr hm
  · have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    change eLpNorm (seqEvilLocReal b n) (p : ℝ≥0∞) (condEvilDigitMeasure b hb n) < ∞
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 (ENNReal.natCast_ne_top p) hm]
    simp only [ENNReal.toReal_natCast]
    have hmap : ∫⁻ ω, ‖seqEvilLocReal b n ω‖ₑ ^ (p : ℝ) ∂(condEvilDigitMeasure b hb n) =
        ∫⁻ k : ℕ, (k : ℝ≥0∞) ^ p ∂((condEvilDigitMeasure b hb n).map (seqEvilLoc b n)) := by
      rw [lintegral_map (by fun_prop) (measurable_seqEvilLoc b n)]
      refine lintegral_congr fun ω ↦ ?_
      simp [seqEvilLocReal_def, Real.eNorm_natCast, ENNReal.rpow_natCast]
    rw [hmap, lintegral_countable']
    have htsum_eq : ∑' k : ℕ, (k : ℝ≥0∞) ^ p *
        ((condEvilDigitMeasure b hb n).map (seqEvilLoc b n)) {k} =
        ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) ^ p * evilHitProb b hb n k) / evilProb b hb n) := by
      refine tsum_congr fun k ↦ ?_
      rw [map_seqEvilLoc_condEvilDigitMeasure_singleton b hb n k]
      have hkp : (k : ℝ≥0∞) ^ p = ENNReal.ofReal ((k : ℝ) ^ p) := by
        rw [ENNReal.ofReal_pow (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
      rw [hkp, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [htsum_eq]
    have hs : Summable fun k : ℕ ↦ ((k : ℝ) ^ p * evilHitProb b hb n k) / evilProb b hb n :=
      (summable_pow_mul_evilHitProb b hb n p).div_const _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
      exact div_nonneg (mul_nonneg (by positivity) (evilHitProb_nonneg b hb n k))
        (evilProb_nonneg b hb n)) hs]
    exact ENNReal.ofReal_lt_top

/-- For every `p : ℕ` and `n : ℕ`, `evilLocReal b n` belongs to `Lp p` under
`condEvilLebIco1 b n`. -/
theorem memLp_evilLocReal_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) (n p : ℕ) :
    MemLp (evilLocReal b n) p (condEvilLebIco1 b n) :=
  (identDistrib_evilLocReal_ico1 hb n).symm.memLp_snd (memLp_seqEvilLocReal b hb n p)

/-- For every `p : ℕ` and `n : ℕ`, `evilLocReal b n` belongs to `Lp p` under
`condEvilLebIco01 b n`. -/
theorem memLp_evilLocReal_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) (n p : ℕ) :
    MemLp (evilLocReal b n) p (condEvilLebIco01 b n) :=
  (identDistrib_evilLocReal_ico01 hb n).symm.memLp_snd (memLp_seqEvilLocReal b hb n p)

private lemma identDistrib_moment_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (h : IdentDistrib X Y μ ν) (i : ℕ) :
    moment X i μ = moment Y i ν := by
  simp only [moment_def, Pi.pow_apply]
  exact (h.comp (measurable_id.pow_const i)).integral_eq

private lemma identDistrib_centralMoment_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (h : IdentDistrib X Y μ ν) (i : ℕ) :
    centralMoment X i μ = centralMoment Y i ν := by
  have hint : ∫ x, X x ∂μ = ∫ y, Y y ∂ν := h.integral_eq
  simp only [centralMoment, Pi.pow_apply, Pi.sub_apply, hint]
  exact (h.comp ((measurable_id.sub_const _).pow_const i)).integral_eq

/-- Exact formula for the `i`-th raw moment of `seqEvilLocReal b n` under
`condEvilDigitMeasure b hb n`. -/
theorem moment_seqEvilLocReal (b : ℕ) [NeZero b] (hb : 1 < b) (n i : ℕ) :
    moment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n) =
      rawMomentSum b hb i n / evilProb b hb n := by
  have := isProbabilityMeasure_condEvilDigitMeasure b hb n
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) ^ i)
      ((condEvilDigitMeasure b hb n).map (seqEvilLoc b n)) := by
    have hint_pow : Integrable (fun ω ↦ (seqEvilLocReal b n ω) ^ i)
        (condEvilDigitMeasure b hb n) :=
      (integrable_pow_of_memLp_max (memLp_seqEvilLocReal b hb n (max i 1))).2 i le_rfl
    rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      (measurable_seqEvilLoc b n).aemeasurable]
    exact hint_pow
  rw [moment_def]
  simp only [Pi.pow_apply]
  have him := integral_map (μ := condEvilDigitMeasure b hb n) (f := fun k : ℕ ↦ (k : ℝ) ^ i)
    (measurable_seqEvilLoc b n).aemeasurable Measurable.of_discrete.aestronglyMeasurable
  change (∫ ω, (fun k : ℕ ↦ (k : ℝ) ^ i) (seqEvilLoc b n ω) ∂(condEvilDigitMeasure b hb n)) =
    rawMomentSum b hb i n / evilProb b hb n
  rw [← him, integral_countable hint, rawMomentSum_def, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.real_def, map_seqEvilLoc_condEvilDigitMeasure_singleton b hb n k,
    ENNReal.toReal_ofReal (div_nonneg (evilHitProb_nonneg b hb n k) (evilProb_nonneg b hb n)),
    smul_eq_mul]
  ring

/-- Exact formula for the `i`-th raw moment of `evilLocReal b n` under `condEvilLebIco1 b n`. -/
theorem moment_evilLocReal_ico1 {b : ℕ} [NeZero b] (hb : 1 < b) (n i : ℕ) :
    moment (evilLocReal b n) i (condEvilLebIco1 b n) =
      rawMomentSum b hb i n / evilProb b hb n := by
  rw [identDistrib_moment_eq (identDistrib_evilLocReal_ico1 hb n) i, moment_seqEvilLocReal]

/-- Exact formula for the `i`-th raw moment of `evilLocReal b n` under `condEvilLebIco01 b n`. -/
theorem moment_evilLocReal_ico01 {b : ℕ} [NeZero b] (hb : 1 < b) (n i : ℕ) :
    moment (evilLocReal b n) i (condEvilLebIco01 b n) =
      rawMomentSum b hb i n / evilProb b hb n := by
  rw [identDistrib_moment_eq (identDistrib_evilLocReal_ico01 hb n) i, moment_seqEvilLocReal]

/-- Equality of central moments across `condEvilLebIco1`, `condEvilLebIco01`, and
`condEvilDigitMeasure`. -/
theorem centralMoment_evilLocReal_eq_digit {b : ℕ} [NeZero b] (hb : 1 < b) (n i : ℕ) :
    centralMoment (evilLocReal b n) i (condEvilLebIco1 b n) =
      centralMoment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n) ∧
    centralMoment (evilLocReal b n) i (condEvilLebIco01 b n) =
      centralMoment (seqEvilLocReal b n) i (condEvilDigitMeasure b hb n) :=
  ⟨identDistrib_centralMoment_eq (identDistrib_evilLocReal_ico1 hb n) i,
   identDistrib_centralMoment_eq (identDistrib_evilLocReal_ico01 hb n) i⟩

/-- Variance equals the second central moment on both Lebesgue conditional spaces. -/
theorem variance_evilLocReal_eq_centralMoment_two {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    variance (evilLocReal b n) (condEvilLebIco1 b n) =
      centralMoment (evilLocReal b n) 2 (condEvilLebIco1 b n) ∧
    variance (evilLocReal b n) (condEvilLebIco01 b n) =
      centralMoment (evilLocReal b n) 2 (condEvilLebIco01 b n) :=
  ⟨(centralMoment_two_eq_variance (measurable_evilLocReal hb n).aemeasurable).symm,
   (centralMoment_two_eq_variance (measurable_evilLocReal hb n).aemeasurable).symm⟩

end ConditionalMoments

/-! ### Iterated Euler operator `(t d/dt)^i H_b(x, t)|_{t=1}` -/

section EulerOperator

/-- The Euler differential operator `f ↦ (t ↦ t * deriv f t)` on `ℂ → ℂ`. -/
noncomputable def eulerOp (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  t * deriv f t

/-- Definitional expansion of `eulerOp`. -/
theorem eulerOp_def (f : ℂ → ℂ) (t : ℂ) : eulerOp f t = t * deriv f t :=
  (rfl)

private lemma norm_aeval_tailPoly_lt_one {b : ℕ} (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖Polynomial.aeval x (tailPoly b)‖ < 1 := by
  have hT_eq : Polynomial.aeval x (tailPoly b) = (b : ℂ)⁻¹ * ∑ d ∈ Finset.range b, x ^ d := by
    simp [tailPoly_def, Finset.mul_sum]
  rw [hT_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsum_lt : ‖∑ d ∈ Finset.range b, x ^ d‖ < (b : ℝ) := by
    have hle : ‖∑ d ∈ Finset.range b, x ^ d‖ ≤ ∑ d ∈ Finset.range b, ‖x‖ ^ d := by
      calc
        ‖∑ d ∈ Finset.range b, x ^ d‖ ≤ ∑ d ∈ Finset.range b, ‖x ^ d‖ := norm_sum_le _ _
        _ = ∑ d ∈ Finset.range b, ‖x‖ ^ d := by simp [norm_pow]
    have hlt : ∑ d ∈ Finset.range b, ‖x‖ ^ d < ∑ _d ∈ Finset.range b, (1 : ℝ) := by
      refine Finset.sum_lt_sum (fun d _ ↦ pow_le_one₀ (norm_nonneg x) hx.le) ?_
      exact ⟨1, Finset.mem_range.mpr hb, by simpa using hx⟩
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hlt
    exact hle.trans_lt hlt
  calc
    (b : ℝ)⁻¹ * ‖∑ d ∈ Finset.range b, x ^ d‖ < (b : ℝ)⁻¹ * (b : ℝ) :=
      mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hb_pos)
    _ = 1 := inv_mul_cancel₀ hb_pos.ne'

private lemma summable_bivar_of_norm_lt {b : ℕ} {x : ℂ}
    {R : ℝ} (hR : 1 < R) (hRT : R * ‖Polynomial.aeval x (tailPoly b)‖ < 1)
    (j : ℕ) {t : ℂ} (ht : ‖t‖ < R) :
    Summable fun k : ℕ ↦ (k : ℂ) ^ j * Polynomial.aeval x (slicePoly b k) * t ^ k := by
  let T := Polynomial.aeval x (tailPoly b)
  let L := Polynomial.aeval x (leadPoly b)
  let H := Polynomial.aeval x (hitTailPoly b)
  rw [← summable_nat_add_iff 2]
  have hbound : Summable fun m : ℕ ↦
      (‖L‖ * ‖H‖ * R ^ 2) * (((m + 2 : ℕ) : ℝ) ^ j * (R * ‖T‖) ^ m) := by
    have hRT' : ‖R * ‖T‖‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg (zero_lt_one.trans hR).le (norm_nonneg T))]
      exact hRT
    have hs := summable_pow_mul_geometric_of_norm_lt_one j hRT'
    have hs2 := (summable_nat_add_iff (k := 2)
      (f := fun k ↦ (k : ℝ) ^ j * (R * ‖T‖) ^ k)).mpr hs
    have hsplit : ∀ m : ℕ, ((m + 2 : ℕ) : ℝ) ^ j * (R * ‖T‖) ^ (m + 2) =
        (R * ‖T‖) ^ 2 * (((m + 2 : ℕ) : ℝ) ^ j * (R * ‖T‖) ^ m) := fun m ↦ by
      rw [pow_add]; ring
    rcases eq_or_ne (R * ‖T‖) 0 with h0 | hne0
    · simp only [h0]
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by simpa using hm
      simp [hm0]
    · have hs3 : Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ j * (R * ‖T‖) ^ m := by
        refine (hs2.mul_left ((R * ‖T‖) ^ 2)⁻¹).congr fun m ↦ ?_
        rw [hsplit m, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hne0), one_mul]
      exact hs3.mul_left _
  refine Summable.of_norm_bounded hbound fun m ↦ ?_
  have hslice : Polynomial.aeval x (slicePoly b (m + 2)) = L * H * T ^ m := by
    simp only [slicePoly_add_two, map_mul, map_pow, L, H, T]; ring
  rw [hslice, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    Complex.norm_natCast]
  have htn : ‖t‖ ^ (m + 2) ≤ R ^ (m + 2) := pow_le_pow_left₀ (norm_nonneg t) ht.le (m + 2)
  have h1 : ((m + 2 : ℕ) : ℝ) ^ j * (‖L‖ * ‖H‖ * ‖T‖ ^ m) * ‖t‖ ^ (m + 2) ≤
      ((m + 2 : ℕ) : ℝ) ^ j * (‖L‖ * ‖H‖ * ‖T‖ ^ m) * R ^ (m + 2) := by
    gcongr
  refine h1.trans_eq ?_
  rw [pow_add R m 2, mul_pow]
  ring

private lemma iterate_eulerOp_eq_on_ball {b : ℕ} {x : ℂ}
    {R : ℝ} (hR : 1 < R) (hRT : R * ‖Polynomial.aeval x (tailPoly b)‖ < 1) (i : ℕ) :
    Set.EqOn
      (eulerOp^[i] fun t ↦ ∑' k : ℕ, Polynomial.aeval x (slicePoly b k) * t ^ k)
      (fun t ↦ ∑' k : ℕ, (k : ℂ) ^ i * Polynomial.aeval x (slicePoly b k) * t ^ k)
      (Metric.ball (0 : ℂ) R) := by
  induction i with
  | zero =>
    intro t _
    simp
  | succ i ih =>
    intro t ht
    rw [Function.iterate_succ_apply', eulerOp_def]
    have hcongr : (eulerOp^[i] fun s ↦ ∑' k : ℕ, Polynomial.aeval x (slicePoly b k) * s ^ k) =ᶠ[𝓝 t]
        fun s ↦ ∑' k : ℕ, (k : ℂ) ^ i * Polynomial.aeval x (slicePoly b k) * s ^ k :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball (0 : ℂ) R, Metric.isOpen_ball.mem_nhds ht, ih⟩
    rw [hcongr.deriv_eq]
    have hlt_ball : ‖t‖ < R := by simpa [Metric.mem_ball] using ht
    obtain ⟨r, htr, hrR⟩ := exists_between hlt_ball
    have hr_gt1_or : max 1 r < R := max_lt hR hrR
    let r₁ : ℝ := max 1 r
    have hr₁_gt0 : 0 < r₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
    have hr₁_norm : ‖(r₁ : ℂ)‖ < R := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr₁_gt0.le]
      exact hr_gt1_or
    let c : ℕ → ℂ := fun k ↦ (k : ℂ) ^ i * Polynomial.aeval x (slicePoly b k)
    let u : ℕ → ℝ := fun k ↦ ‖c k‖ * (k : ℝ) * r₁ ^ (k - 1)
    have hu : Summable u := by
      have hterm : Summable fun k : ℕ ↦ ‖(k : ℂ) ^ (i + 1) * Polynomial.aeval x (slicePoly b k) *
          (r₁ : ℂ) ^ k‖ :=
        (summable_bivar_of_norm_lt hR hRT (i + 1) hr₁_norm).norm
      have hu_le : ∀ k : ℕ, u k ≤ r₁⁻¹ * ‖(k : ℂ) ^ (i + 1) * Polynomial.aeval x (slicePoly b k) *
          (r₁ : ℂ) ^ k‖ := fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [u]
        · have hpow : r₁ ^ k = r₁ * r₁ ^ (k - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
          simp only [u, c, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg hr₁_gt0.le, pow_succ]
          rw [hpow]
          have hmul : r₁⁻¹ * (((k : ℝ) ^ i * (k : ℝ) * ‖Polynomial.aeval x (slicePoly b k)‖) *
              (r₁ * r₁ ^ (k - 1))) =
              ((k : ℝ) ^ i * ‖Polynomial.aeval x (slicePoly b k)‖) * (k : ℝ) * r₁ ^ (k - 1) := by
            field_simp [hr₁_gt0.ne']
          exact hmul.symm.le
      exact Summable.of_nonneg_of_le (fun k ↦ by positivity) hu_le (hterm.mul_left _)
    have htr₁ : ‖t‖ < r₁ := htr.trans_le (le_max_right 1 r)
    have hderiv : HasDerivAt (fun s : ℂ ↦ ∑' k : ℕ, c k * s ^ k)
        (∑' k : ℕ, c k * ((k : ℂ) * t ^ (k - 1))) t := by
      refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
        (convex_ball (0 : ℂ) r₁).isPreconnected
        (fun k s _ ↦ (hasDerivAt_pow k s).const_mul (c k))
        (fun k s hs ↦ ?_) (Metric.mem_ball_self hr₁_gt0) ?_
        (Metric.mem_ball.mpr (by simpa [dist_zero_right] using htr₁))
      · rw [norm_mul (c k), norm_mul (k : ℂ), Complex.norm_natCast, norm_pow]
        have hs_lt : ‖s‖ ≤ r₁ := by simpa [dist_zero_right] using (Metric.mem_ball.mp hs).le
        calc
          ‖c k‖ * ((k : ℝ) * ‖s‖ ^ (k - 1))
            ≤ ‖c k‖ * ((k : ℝ) * r₁ ^ (k - 1)) := by gcongr
          _ = u k := by simp only [u]; ring
      · exact summable_bivar_of_norm_lt hR hRT i (by simpa using hR.trans' zero_lt_one)
    rw [hderiv.deriv, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rcases k with _ | k
    · simp
    · simp only [c, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
      ring

private lemma summable_slicePoly_eval_norm {b : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (j : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (hRT : R * (tailPoly b).eval r < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ j * (slicePoly b k).eval r * R ^ k := by
  let T : ℝ := (tailPoly b).eval r
  let L : ℝ := (leadPoly b).eval r
  let H : ℝ := (hitTailPoly b).eval r
  have hT_nn : 0 ≤ T := by
    dsimp only [T]
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (coeff_nonneg_tailPoly b k) (pow_nonneg hr0 k)
  rw [← summable_nat_add_iff 2]
  have hs0 : Summable fun k : ℕ ↦ (k : ℝ) ^ j * (R * T) ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one j
      (by rwa [Real.norm_of_nonneg (mul_nonneg hR hT_nn)])
  have hs2 := (summable_nat_add_iff (k := 2) (f := fun k ↦ (k : ℝ) ^ j * (R * T) ^ k)).mpr hs0
  have hs_shift : Summable fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ j * T ^ m * R ^ (m + 2) := by
    rcases eq_or_ne (R * T) 0 with h0 | hne0
    · rcases mul_eq_zero.mp h0 with rfl | hT0
      · simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, summable_zero]
      · simp only [hT0]
        refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
        have hm0 : m ≠ 0 := by simpa using hm
        simp [zero_pow hm0]
    · have hsplit : ∀ m : ℕ, ((m + 2 : ℕ) : ℝ) ^ j * T ^ m * R ^ (m + 2) =
          T⁻¹ ^ 2 * (((m + 2 : ℕ) : ℝ) ^ j * (R * T) ^ (m + 2)) := fun m ↦ by
        have hT_ne : T ≠ 0 := right_ne_zero_of_mul hne0
        rw [mul_pow, pow_add T m 2]
        field_simp [hT_ne]
      simp_rw [hsplit]
      exact hs2.mul_left _
  have heq : (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ j * (slicePoly b (m + 2)).eval r * R ^ (m + 2)) =
      fun m : ℕ ↦ (L * H) * (((m + 2 : ℕ) : ℝ) ^ j * T ^ m * R ^ (m + 2)) := by
    ext m
    simp only [slicePoly_add_two, Polynomial.eval_mul, Polynomial.eval_pow, L, H, T]
    ring
  rw [heq]
  exact hs_shift.mul_left _

private lemma summable_evilHitProb_pow_mul_complex {b : ℕ} [NeZero b] (hb : 1 < b)
    (x : ℂ) (j : ℕ) {t : ℂ} {R : ℝ} (htR : ‖t‖ ≤ R)
    (hRT : R * (tailPoly b).eval ‖x‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      (p.2 : ℂ) ^ j * (evilHitProb b hb p.1 p.2 : ℂ) * x ^ p.1 * t ^ p.2 := by
  have hR0 : 0 ≤ R := (norm_nonneg t).trans htR
  have hs_k := summable_slicePoly_eval_norm ‖x‖ (norm_nonneg x) j hR0 hRT
  let g : ℕ × ℕ → ℝ := fun p ↦ (p.2 : ℝ) ^ j * evilHitProb b hb p.1 p.2 * ‖x‖ ^ p.1 * R ^ p.2
  have hg_nn : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦ by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (evilHitProb_nonneg b hb p.1 p.2))
      (pow_nonneg (norm_nonneg x) p.1)) (pow_nonneg hR0 p.2)
  have hg_sum : Summable g := by
    refine summable_of_sum_le hg_nn (c := ∑' k : ℕ, (k : ℝ) ^ j * (slicePoly b k).eval ‖x‖ * R ^ k)
      fun u ↦ ?_
    let N : ℕ := (u.image Prod.fst).sup id + 1
    let K : ℕ := (u.image Prod.snd).sup id + 1
    have hu_sub : u ⊆ Finset.range N ×ˢ Finset.range K := by
      intro ⟨n, k⟩ hnk
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hnk))),
         Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hnk)))⟩
    calc
      ∑ p ∈ u, g p
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range K, g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun p _ _ ↦ hg_nn p
      _ = ∑ k ∈ Finset.range K,
            (k : ℝ) ^ j * (∑ n ∈ Finset.range N, evilHitProb b hb n k * ‖x‖ ^ n) * R ^ k := by
          rw [Finset.sum_product_right]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [g, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range K, (k : ℝ) ^ j * (slicePoly b k).eval ‖x‖ * R ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hslice_le : ∑ n ∈ Finset.range N, evilHitProb b hb n k * ‖x‖ ^ n ≤
              (slicePoly b k).eval ‖x‖ := by
            let M : ℕ := max N ((slicePoly b k).natDegree + 1)
            have h1 : ∑ n ∈ Finset.range N, evilHitProb b hb n k * ‖x‖ ^ n ≤
                ∑ n ∈ Finset.range M, (slicePoly b k).coeff n * ‖x‖ ^ n := by
              have hsub : Finset.range N ⊆ Finset.range M :=
                Finset.range_mono (le_max_left _ _)
              calc
                ∑ n ∈ Finset.range N, evilHitProb b hb n k * ‖x‖ ^ n
                  = ∑ n ∈ Finset.range N, (slicePoly b k).coeff n * ‖x‖ ^ n := by
                      refine Finset.sum_congr rfl fun n _ ↦ ?_
                      rw [coeff_slicePoly_eq_evilHitProb b hb n k]
                _ ≤ ∑ n ∈ Finset.range M, (slicePoly b k).coeff n * ‖x‖ ^ n :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by
                        rw [coeff_slicePoly_eq_evilHitProb b hb]
                        exact mul_nonneg (evilHitProb_nonneg b hb n k)
                          (pow_nonneg (norm_nonneg x) n)
            refine h1.trans_eq ?_
            have hlt_M : (slicePoly b k).natDegree < M :=
              lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
            rw [Polynomial.eval_eq_sum_range' hlt_M]
          have hmul_nn : 0 ≤ (k : ℝ) ^ j * R ^ k := by positivity
          calc
            (k : ℝ) ^ j * (∑ n ∈ Finset.range N, evilHitProb b hb n k * ‖x‖ ^ n) * R ^ k
              = ((k : ℝ) ^ j * R ^ k) * ∑ n ∈ Finset.range N, evilHitProb b hb n k * ‖x‖ ^ n := by
                ring
            _ ≤ ((k : ℝ) ^ j * R ^ k) * (slicePoly b k).eval ‖x‖ :=
                mul_le_mul_of_nonneg_left hslice_le hmul_nn
            _ = (k : ℝ) ^ j * (slicePoly b k).eval ‖x‖ * R ^ k := by ring
      _ ≤ ∑' k : ℕ, (k : ℝ) ^ j * (slicePoly b k).eval ‖x‖ * R ^ k :=
          hs_k.sum_le_tsum (Finset.range K) fun k _ ↦ by
            have hc : 0 ≤ (slicePoly b k).eval ‖x‖ := by
              rw [Polynomial.eval_eq_sum]
              refine Finset.sum_nonneg fun n _ ↦ ?_
              rw [coeff_slicePoly_eq_evilHitProb b hb n k]
              exact mul_nonneg (evilHitProb_nonneg b hb n k) (pow_nonneg (norm_nonneg x) n)
            exact mul_nonneg (mul_nonneg (by positivity) hc) (pow_nonneg hR0 k)
  refine Summable.of_norm_bounded hg_sum fun p ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_of_nonneg (evilHitProb_nonneg b hb p.1 p.2)]
  have htpow : ‖t‖ ^ p.2 ≤ R ^ p.2 := pow_le_pow_left₀ (norm_nonneg t) htR p.2
  have hpre_nn : 0 ≤ (p.2 : ℝ) ^ j * evilHitProb b hb p.1 p.2 * ‖x‖ ^ p.1 :=
    mul_nonneg (mul_nonneg (by positivity) (evilHitProb_nonneg b hb p.1 p.2))
      (pow_nonneg (norm_nonneg x) p.1)
  exact mul_le_mul_of_nonneg_left htpow hpre_nn

private lemma iterate_eulerOp_congr_of_eqOn {f g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hfg : Set.EqOn f g s) (i : ℕ) : Set.EqOn (eulerOp^[i] f) (eulerOp^[i] g) s := by
  induction i with
  | zero => exact hfg
  | succ i ih =>
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eulerOp_def, eulerOp_def]
    have hev : (eulerOp^[i] f) =ᶠ[𝓝 t] (eulerOp^[i] g) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds ht, ih⟩
    rw [hev.deriv_eq]

private lemma exists_ball_radius_tailPoly {b : ℕ} (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ R : ℝ, 1 < R ∧ R * (tailPoly b).eval ‖x‖ < 1 ∧
      R * ‖Polynomial.aeval x (tailPoly b)‖ < 1 := by
  let Tr : ℝ := (tailPoly b).eval ‖x‖
  have hTr_nn : 0 ≤ Tr := by
    dsimp only [Tr]
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (coeff_nonneg_tailPoly b k) (pow_nonneg (norm_nonneg x) k)
  have hTr_lt : Tr < 1 := by
    have hx_r : ‖(‖x‖ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
    have hnorm := norm_aeval_tailPoly_lt_one hb hx_r
    have haeval : Polynomial.aeval (‖x‖ : ℂ) (tailPoly b) = (Tr : ℂ) := by
      simp only [Tr, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval_eq_sum_range]
      push_cast
      rfl
    rwa [haeval, Complex.norm_of_nonneg hTr_nn] at hnorm
  have hT_le_Tr : ‖Polynomial.aeval x (tailPoly b)‖ ≤ Tr := by
    dsimp only [Tr]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    have hc : algebraMap ℝ ℂ ((tailPoly b).coeff d) = (((tailPoly b).coeff d : ℝ) : ℂ) := rfl
    rw [norm_mul, norm_pow, hc, Complex.norm_of_nonneg (coeff_nonneg_tailPoly b d)]
  obtain ⟨R, h1R, hRTr⟩ : ∃ R : ℝ, 1 < R ∧ R * Tr < 1 := by
    by_cases h0 : Tr = 0
    · exact ⟨2, by norm_num, by simp [h0]⟩
    · have hpos : 0 < Tr := lt_of_le_of_ne hTr_nn (Ne.symm h0)
      refine ⟨(1 + Tr⁻¹) / 2, ?_, ?_⟩
      · have hinv : 1 < Tr⁻¹ := (one_lt_inv₀ hpos).mpr hTr_lt
        linarith
      · have heq : (1 + Tr⁻¹) / 2 * Tr = (Tr + 1) / 2 := by field_simp [hpos.ne']
        rw [heq]
        linarith
  exact ⟨R, h1R, hRTr, (mul_le_mul_of_nonneg_left hT_le_Tr (by positivity)).trans_lt hRTr⟩

private lemma tsum_slicePoly_eq_theorem2_rhs {b : ℕ} [NeZero b] (hb : 1 < b) {x t : ℂ}
    (hx : ‖x‖ < 1)
    (htT : ‖Polynomial.aeval x (tailPoly b) * t‖ < 1) :
    (∑' k : ℕ, Polynomial.aeval x (slicePoly b k) * t ^ k) =
      1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) * t +
        (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
          ((t * x ^ b - (b : ℂ) * x + (b : ℂ) - t) * ((b - 1 : ℕ) : ℂ) * (1 - x)) := by
  let L : ℂ := Polynomial.aeval x (leadPoly b)
  let T : ℂ := Polynomial.aeval x (tailPoly b)
  let H : ℂ := Polynomial.aeval x (hitTailPoly b)
  have htT' : ‖T * t‖ < 1 := htT
  have htail_term : ∀ m : ℕ,
      Polynomial.aeval x (slicePoly b (m + 2)) * t ^ (m + 2) =
        (L * H * t ^ 2) * (T * t) ^ m := fun m ↦ by
    simp only [slicePoly_add_two, map_mul, map_pow, L, T, H]
    rw [pow_add, mul_pow]
    ring
  have hsum_tail : Summable fun m : ℕ ↦ (L * H * t ^ 2) * (T * t) ^ m :=
    (summable_geometric_of_norm_lt_one htT').mul_left _
  have hsum_k : Summable fun k : ℕ ↦ Polynomial.aeval x (slicePoly b k) * t ^ k := by
    rw [← summable_nat_add_iff 2]
    exact hsum_tail.congr fun m ↦ (htail_term m).symm
  have h0 : Polynomial.aeval x (slicePoly b 0) * t ^ 0 = 1 := by simp
  have h1 : Polynomial.aeval x (slicePoly b 1) * t ^ 1 = L * t := by simp [L]
  rw [hsum_k.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_k).tsum_eq_zero_add]
  simp only [h0, h1, zero_add]
  have htail_conv :
      (∑' m : ℕ, Polynomial.aeval x (slicePoly b (m + 1 + 1)) * t ^ (m + 1 + 1)) =
        ∑' m : ℕ, (L * H * t ^ 2) * (T * t) ^ m :=
    tsum_congr htail_term
  rw [htail_conv, tsum_mul_left, tsum_geometric_of_norm_lt_one htT', ← add_assoc]
  have hL_id : L * (((b - 1 : ℕ) : ℂ) * (1 - x)) = x * (1 - x ^ (b - 1)) := by
    have h := congrArg (Polynomial.aeval x) (leadPoly_mul_identity hb)
    simpa [L, mul_comm, mul_left_comm, mul_assoc] using h
  have hH_id : H * ((b : ℂ) * (1 - x)) = x * (1 - x ^ (b - 1)) := by
    have h := congrArg (Polynomial.aeval x) (hitTailPoly_mul_identity hb)
    simpa [H, mul_comm, mul_left_comm, mul_assoc] using h
  have hT_id : T * ((b : ℂ) * (1 - x)) = 1 - x ^ b := by
    have h := congrArg (Polynomial.aeval x) (tailPoly_mul_identity (b := b))
    simpa [T, mul_comm, mul_left_comm, mul_assoc] using h
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hx)
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbm1C : ((b - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1sub_ne : 1 - T * t ≠ 0 := by
    intro h0'
    have heq : (1 : ℂ) = T * t := sub_eq_zero.mp h0'
    have hn : ‖(1 : ℂ)‖ = ‖T * t‖ := congrArg norm heq
    rw [norm_one] at hn
    linarith
  have hbivar : t * x ^ b - (b : ℂ) * x + (b : ℂ) - t ≠ 0 := by
    intro h0'
    have hprod : (1 - T * t) * ((b : ℂ) * (1 - x)) = 0 := by
      calc
        (1 - T * t) * ((b : ℂ) * (1 - x))
          = (b : ℂ) * (1 - x) - (T * ((b : ℂ) * (1 - x))) * t := by ring
        _ = (b : ℂ) * (1 - x) - (1 - x ^ b) * t := by rw [hT_id]
        _ = t * x ^ b - (b : ℂ) * x + (b : ℂ) - t := by ring
        _ = 0 := h0'
    exact mul_ne_zero h1sub_ne (mul_ne_zero hbC hx1) hprod
  have hL : L = x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) :=
    (eq_div_iff (mul_ne_zero hbm1C hx1)).mpr hL_id
  have hH : H = x * (1 - x ^ (b - 1)) / ((b : ℂ) * (1 - x)) :=
    (eq_div_iff (mul_ne_zero hbC hx1)).mpr hH_id
  have hT : T = (1 - x ^ b) / ((b : ℂ) * (1 - x)) :=
    (eq_div_iff (mul_ne_zero hbC hx1)).mpr hT_id
  rw [hL, hH, hT]
  field_simp
  ring

private lemma tsum_pow_mul_aeval_slicePoly_eq_rawMomentSum (b : ℕ) [NeZero b] (hb : 1 < b)
    {x : ℂ} (hx : ‖x‖ < 1) (i : ℕ) :
    (∑' k : ℕ, (k : ℂ) ^ i * Polynomial.aeval x (slicePoly b k) * (1 : ℂ) ^ k) =
      ∑' n : ℕ, (rawMomentSum b hb i n : ℂ) * x ^ n := by
  have hTr_lt : (tailPoly b).eval ‖x‖ < 1 := by
    obtain ⟨R, h1R, hRTr, _⟩ := exists_ball_radius_tailPoly hb hx
    have hnn : 0 ≤ (tailPoly b).eval ‖x‖ := by
      rw [Polynomial.eval_eq_sum]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (coeff_nonneg_tailPoly b k) (pow_nonneg (norm_nonneg x) k)
    calc
      (tailPoly b).eval ‖x‖ = 1 * (tailPoly b).eval ‖x‖ := (one_mul _).symm
      _ ≤ R * (tailPoly b).eval ‖x‖ := mul_le_mul_of_nonneg_right h1R.le hnn
      _ < 1 := hRTr
  have hsum_i := summable_evilHitProb_pow_mul_complex hb x i (t := (1 : ℂ)) (R := 1)
    (by simp) (by simpa using hTr_lt)
  have hswap := Summable.tsum_comm
    (f := fun n k : ℕ ↦ (k : ℂ) ^ i * (evilHitProb b hb n k : ℂ) * x ^ n * (1 : ℂ) ^ k) hsum_i
  simp only [one_pow, mul_one] at hswap ⊢
  calc
    ∑' k : ℕ, (k : ℂ) ^ i * Polynomial.aeval x (slicePoly b k)
      = ∑' k : ℕ, ∑' n : ℕ, (k : ℂ) ^ i * (evilHitProb b hb n k : ℂ) * x ^ n := by
          refine tsum_congr fun k ↦ ?_
          rw [← PowerSeries.evalAt_coe (slicePoly b k) x, PowerSeries.evalAt_def, ← tsum_mul_left]
          refine tsum_congr fun n ↦ ?_
          have halg : algebraMap ℝ ℂ (evilHitProb b hb n k) = (evilHitProb b hb n k : ℂ) := rfl
          rw [Polynomial.coeff_coe, coeff_slicePoly_eq_evilHitProb b hb n k, Algebra.smul_def,
            halg]
          ring
    _ = ∑' n : ℕ, ∑' k : ℕ, (k : ℂ) ^ i * (evilHitProb b hb n k : ℂ) * x ^ n := hswap
    _ = ∑' n : ℕ, (rawMomentSum b hb i n : ℂ) * x ^ n := by
          refine tsum_congr fun n ↦ ?_
          rw [rawMomentSum_def, Complex.ofReal_tsum]
          simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
            ← tsum_mul_right]

/-- Applying `(t * d/dt)^i` to the bivariate generating sum `H_b(x, t)` and evaluating at
`t = 1` recovers the `i`-th raw moment generating series `∑' n, rawMomentSum b hb i n * x^n`
on `‖x‖ < 1`. -/
theorem iterate_eulerOp_bivarSum_eq (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1)
    (i : ℕ) :
    (eulerOp^[i] fun t : ℂ ↦
        ∑' n : ℕ, ∑' k : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) 1 =
      ∑' n : ℕ, (rawMomentSum b hb i n : ℂ) * x ^ n := by
  obtain ⟨R, h1R, hRTr, hRT⟩ := exists_ball_radius_tailPoly hb hx
  have hEqOn : Set.EqOn
      (fun t : ℂ ↦ ∑' n : ℕ, ∑' k : ℕ, (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k)
      (fun t : ℂ ↦ ∑' k : ℕ, Polynomial.aeval x (slicePoly b k) * t ^ k)
      (Metric.ball (0 : ℂ) R) := by
    intro t ht
    dsimp only
    have ht_le : ‖t‖ ≤ R := by simpa [dist_zero_right] using (Metric.mem_ball.mp ht).le
    have hsum := summable_evilHitProb_pow_mul_complex hb x 0 ht_le hRTr
    simp only [pow_zero, one_mul] at hsum
    rw [← Summable.tsum_comm (f := fun n k : ℕ ↦ (evilHitProb b hb n k : ℂ) * x ^ n * t ^ k) hsum]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_mul_right, ← PowerSeries.evalAt_coe (slicePoly b k) x, PowerSeries.evalAt_def]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [Polynomial.coeff_coe, coeff_slicePoly_eq_evilHitProb b hb n k, Algebra.smul_def]
    rfl
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using h1R
  rw [iterate_eulerOp_congr_of_eqOn Metric.isOpen_ball hEqOn i h1_ball,
    iterate_eulerOp_eq_on_ball h1R hRT i h1_ball]
  exact tsum_pow_mul_aeval_slicePoly_eq_rawMomentSum b hb hx i

/-- Applying `(t * d/dt)^i` to the closed-form Theorem 2 rational expression for `H_b(x, t)`
and evaluating at `t = 1` recovers `∑' n, rawMomentSum b hb i n * x^n` on `‖x‖ < 1`
(`hodes.tex`, line 163). -/
theorem iterate_eulerOp_theorem2_rhs_eq (b : ℕ) [NeZero b] (hb : 1 < b) {x : ℂ} (hx : ‖x‖ < 1)
    (i : ℕ) :
    (eulerOp^[i] fun t : ℂ ↦
        1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) * t +
          (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
            ((t * x ^ b - (b : ℂ) * x + (b : ℂ) - t) * ((b - 1 : ℕ) : ℂ) * (1 - x))) 1 =
      ∑' n : ℕ, (rawMomentSum b hb i n : ℂ) * x ^ n := by
  obtain ⟨R, h1R, _, hRT⟩ := exists_ball_radius_tailPoly hb hx
  have hEqOn : Set.EqOn
      (fun t : ℂ ↦
        1 + x * (1 - x ^ (b - 1)) / (((b - 1 : ℕ) : ℂ) * (1 - x)) * t +
          (1 - x ^ (b - 1)) ^ 2 * x ^ 2 * t ^ 2 /
            ((t * x ^ b - (b : ℂ) * x + (b : ℂ) - t) * ((b - 1 : ℕ) : ℂ) * (1 - x)))
      (fun t : ℂ ↦ ∑' k : ℕ, Polynomial.aeval x (slicePoly b k) * t ^ k)
      (Metric.ball (0 : ℂ) R) := by
    intro t ht
    dsimp only
    have hlt_ball : ‖t‖ < R := by simpa [dist_zero_right] using Metric.mem_ball.mp ht
    have htT : ‖Polynomial.aeval x (tailPoly b) * t‖ < 1 := by
      rw [norm_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right hlt_ball.le (norm_nonneg _)).trans_lt hRT
    exact (tsum_slicePoly_eq_theorem2_rhs hb hx htT).symm
  have h1_ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using h1R
  rw [iterate_eulerOp_congr_of_eqOn Metric.isOpen_ball hEqOn i h1_ball,
    iterate_eulerOp_eq_on_ball h1R hRT i h1_ball]
  exact tsum_pow_mul_aeval_slicePoly_eq_rawMomentSum b hb hx i

end EulerOperator

end Papers.arxiv_2510_03940
