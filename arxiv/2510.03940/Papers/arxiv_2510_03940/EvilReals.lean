module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.RadixDiagonal
public import PaperLib.NumberTheory.NormalNumber.Cylinders
public import Mathlib.Data.Int.Log
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.Floor

/-!
# Evil Real Numbers, Significant Radix Digits, and Measure Equivalence

This module formalizes the foundational definitions of Hodes' original fractional-digit
`666`-evil predicate and Zeilberger's base-`b` significant-digit `n`-evil predicate from
`hodes.tex`, establishes the exact pushforward identity linking
Lebesgue measure on `[1, b)` and `[0, 1)` to the canonical infinite-product probability measure on
significant base-`b` digit sequences, and proves all golden-ratio claims in the paper.

## Main declarations

* `Papers.«arxiv-2510.03940».digitPartialSum`, `Papers.«arxiv-2510.03940».HasPartialSum`,
  `Papers.«arxiv-2510.03940».IsFirstHitAt`: partial sums of digit sequences and first hitting times.
* `Papers.«arxiv-2510.03940».fracDigits`, `Papers.«arxiv-2510.03940».significantDigits`:
  fractional base-`b` digits and base-point-invariant significant digits.
* `Papers.«arxiv-2510.03940».IsHodesEvilAt`, `Papers.«arxiv-2510.03940».IsHodesEvil`,
  `Papers.«arxiv-2510.03940».IsHodesEvilAtLoc`,
  `Papers.«arxiv-2510.03940».IsEvilAt`, `Papers.«arxiv-2510.03940».IsEvil`,
  `Papers.«arxiv-2510.03940».IsEvilAtLoc`:
  Hodes' original decimal evilness and Zeilberger's base-`b` `n`-evilness predicates.
* `Papers.«arxiv-2510.03940».leadingDigitPMF`, `Papers.«arxiv-2510.03940».tailDigitPMF`,
  `Papers.«arxiv-2510.03940».digitPMF`, `Papers.«arxiv-2510.03940».evilDigitMeasure`,
  `Papers.«arxiv-2510.03940».normLebIco1`, `Papers.«arxiv-2510.03940».normLebIco01`,
  `Papers.«arxiv-2510.03940».map_significantDigits_normLebIco1`,
  `Papers.«arxiv-2510.03940».map_significantDigits_volume_Ico`:
  exact equality between the significant-digit law under Lebesgue measure on `[1, b)` and `[0, 1)`
  and the product measure with nonzero uniform leading digit and i.i.d. uniform subsequent digits.
* `Papers.«arxiv-2510.03940».isHodesEvilAtLoc_goldenRatio`,
  `Papers.«arxiv-2510.03940».isHodesEvil_goldenRatio`,
  `Papers.«arxiv-2510.03940».not_isEvil_goldenRatio`,
  `Papers.«arxiv-2510.03940».isEvilAtLoc_goldenRatio_sub_one`,
  `Papers.«arxiv-2510.03940».isEvil_goldenRatio_sub_one`:
  certified decimal digit proofs for `Real.goldenRatio` and `Real.goldenRatio - 1`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940`):
  - Original Definition (lines 60-61): `IsHodesEvilAt`, `IsHodesEvil`, `IsHodesEvilAtLoc`.
  - Golden Ratio under Original Definition (lines 63-64): `isHodesEvilAtLoc_goldenRatio`,
    `isHodesEvil_goldenRatio`.
  - My Definition of Evil Real Number (lines 72-73): `significantDigits`, `IsEvilAt`, `IsEvil`,
    `IsEvilAtLoc`, `isEvilAt_zpow_mul`, `isEvilAtLoc_zpow_mul`.
  - Golden Ratio under Zeilberger's Definition (line 75): `not_isEvil_goldenRatio`,
    `isEvilAtLoc_goldenRatio_sub_one`, `isEvil_goldenRatio_sub_one`.
  - Random real number model on digit sequences and Lebesgue intervals: `evilDigitMeasure`,
    `map_significantDigits_normLebIco1`, `map_significantDigits_volume_Ico`.

## Formalization notes

None in the sections formalized in this module.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory Filter
open scoped ENNReal NNReal Pointwise

/-! ### Partial sums and first hitting times -/

section PartialSums

/-- Partial sum of the first `k` terms of a natural-number sequence `d : ℕ → ℕ`. -/
@[expose] def digitPartialSum (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, d i

/-- Definitional expansion of `digitPartialSum`. -/
theorem digitPartialSum_def (d : ℕ → ℕ) (k : ℕ) :
    digitPartialSum d k = ∑ i ∈ Finset.range k, d i :=
  rfl

/-- At `k = 0`, the partial sum is `0`. -/
@[simp, grind =]
theorem digitPartialSum_zero (d : ℕ → ℕ) : digitPartialSum d 0 = 0 := by
  simp [digitPartialSum_def]

/-- Step recurrence for `digitPartialSum`. -/
@[simp, grind =]
theorem digitPartialSum_succ (d : ℕ → ℕ) (k : ℕ) :
    digitPartialSum d (k + 1) = digitPartialSum d k + d k := by
  simp [digitPartialSum_def, Finset.sum_range_succ]

/-- Partial sums of a `ℕ`-valued digit sequence are monotone nondecreasing. -/
theorem digitPartialSum_mono (d : ℕ → ℕ) : Monotone (digitPartialSum d) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [digitPartialSum_succ]
  omega

/-- Strict increase of `digitPartialSum d` across a step with positive digit `0 < d k`. -/
theorem digitPartialSum_lt_of_lt_of_pos {d : ℕ → ℕ} {j k : ℕ} (hjk : j ≤ k) (hpos : 0 < d k) :
    digitPartialSum d j < digitPartialSum d (k + 1) := by
  have h1 : digitPartialSum d j ≤ digitPartialSum d k := digitPartialSum_mono d hjk
  rw [digitPartialSum_succ]
  omega

/-- Predicate asserting that `n` appears as some partial sum of `d : ℕ → ℕ`. -/
@[expose] def HasPartialSum (d : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, digitPartialSum d k = n

/-- Definitional expansion of `HasPartialSum`. -/
theorem hasPartialSum_def (d : ℕ → ℕ) (n : ℕ) :
    HasPartialSum d n = ∃ k : ℕ, digitPartialSum d k = n :=
  rfl

/-- Characterization of `HasPartialSum`. -/
@[simp, grind =]
theorem hasPartialSum_iff {d : ℕ → ℕ} {n : ℕ} :
    HasPartialSum d n ↔ ∃ k : ℕ, digitPartialSum d k = n :=
  Iff.rfl

/-- Every sequence has partial sum `0` (at index `k = 0`). -/
theorem hasPartialSum_zero (d : ℕ → ℕ) : HasPartialSum d 0 :=
  ⟨0, digitPartialSum_zero d⟩

/-- Predicate asserting that `k` is the first index where `digitPartialSum d k = n`. -/
@[expose] def IsFirstHitAt (d : ℕ → ℕ) (n k : ℕ) : Prop :=
  digitPartialSum d k = n ∧ ∀ j < k, digitPartialSum d j ≠ n

/-- Definitional expansion of `IsFirstHitAt`. -/
theorem isFirstHitAt_def (d : ℕ → ℕ) (n k : ℕ) :
    IsFirstHitAt d n k = (digitPartialSum d k = n ∧ ∀ j < k, digitPartialSum d j ≠ n) :=
  rfl

/-- Characterization of `IsFirstHitAt`. -/
@[simp, grind =]
theorem isFirstHitAt_iff {d : ℕ → ℕ} {n k : ℕ} :
    IsFirstHitAt d n k ↔ digitPartialSum d k = n ∧ ∀ j < k, digitPartialSum d j ≠ n :=
  Iff.rfl

/-- At `n = 0`, the unique first hit is `k = 0`. -/
theorem isFirstHitAt_zero_iff (d : ℕ → ℕ) (k : ℕ) : IsFirstHitAt d 0 k ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hk0
    exact h.2 0 (Nat.pos_of_ne_zero hk0) (digitPartialSum_zero d)
  · rintro rfl
    exact ⟨digitPartialSum_zero d, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩

/-- For `n ≥ 1`, step `0` is never a hit. -/
theorem not_isFirstHitAt_zero_right (d : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    ¬ IsFirstHitAt d n 0 := by
  intro h
  have h0 := h.1
  rw [digitPartialSum_zero] at h0
  omega

/-- For `k ≥ 1`, `IsFirstHitAt d n k` holds if and only if `digitPartialSum d k = n`
and the final digit `d (k - 1)` is positive. -/
theorem isFirstHitAt_succ_iff (d : ℕ → ℕ) (n k : ℕ) :
    IsFirstHitAt d n (k + 1) ↔ digitPartialSum d (k + 1) = n ∧ 0 < d k := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hsum, hpos⟩ ↦ ⟨hsum, fun j hj ↦ ?_⟩⟩
  · have hlt := h.2 k (Nat.lt_succ_self k)
    have hsum := h.1
    rw [digitPartialSum_succ] at hsum
    omega
  · have hlt := digitPartialSum_lt_of_lt_of_pos (Nat.lt_succ_iff.mp hj) hpos
    omega

/-- First hitting indices are unique. -/
theorem isFirstHitAt_unique {d : ℕ → ℕ} {n k₁ k₂ : ℕ}
    (h₁ : IsFirstHitAt d n k₁) (h₂ : IsFirstHitAt d n k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd h₁.1 (h₂.2 k₁ hlt)
  · rfl
  · exact absurd h₂.1 (h₁.2 k₂ hgt)

/-- `HasPartialSum d n` holds if and only if there exists a first hitting time. -/
theorem hasPartialSum_iff_exists_isFirstHitAt (d : ℕ → ℕ) (n : ℕ) :
    HasPartialSum d n ↔ ∃ k : ℕ, IsFirstHitAt d n k := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, hk.1⟩⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩

/-- `HasPartialSum` and `IsFirstHitAt` for `Fin b`-valued sequences via natural coercion. -/
theorem isFirstHitAt_fin_succ_iff {b : ℕ} (ω : ℕ → Fin b) (n k : ℕ) :
    IsFirstHitAt (fun i ↦ (ω i : ℕ)) n (k + 1) ↔
      (∑ i ∈ Finset.range (k + 1), (ω i : ℕ)) = n ∧ 0 < (ω k : ℕ) :=
  isFirstHitAt_succ_iff (fun i ↦ (ω i : ℕ)) n k

end PartialSums

/-! ### Fractional digits, significant digits, and evilness predicates -/

section EvilPredicates

/-- Post-radix base-`b` digits of `|x|`: `Real.digits (Int.fract |x|) b`. For `x ≥ 0` this is
the greedy base-`b` digit sequence to the right of the radix point. -/
@[expose] noncomputable def fracDigits (b : ℕ) [NeZero b] (x : ℝ) (i : ℕ) : Fin b :=
  Real.digits (Int.fract |x|) b i

/-- Definitional expansion of `fracDigits`. -/
theorem fracDigits_def (b : ℕ) [NeZero b] (x : ℝ) (i : ℕ) :
    fracDigits b x i = Real.digits (Int.fract |x|) b i :=
  rfl

/-- For `x ≥ 0`, `fracDigits b x` agrees with `Real.digits (Int.fract x) b`. -/
theorem fracDigits_of_nonneg (b : ℕ) [NeZero b] {x : ℝ} (hx : 0 ≤ x) :
    fracDigits b x = Real.digits (Int.fract x) b := by
  ext i
  simp [fracDigits_def, abs_of_nonneg hx]

/-- `fracDigits` is invariant under negation. -/
@[simp]
theorem fracDigits_neg (b : ℕ) [NeZero b] (x : ℝ) : fracDigits b (-x) = fracDigits b x := by
  ext i
  simp [fracDigits_def]

/-- Significant base-`b` digit sequence of a real number `x` obtained by removing the base-`b`
radix point and stripping any leading zeros; `0` maps to the all-zero digit sequence. -/
@[expose] noncomputable def significantDigits (b : ℕ) [NeZero b] (x : ℝ) (i : ℕ) : Fin b :=
  if x = 0 then 0 else Real.digits (|x| * (b : ℝ) ^ (-(Int.log b |x| + 1))) b i

/-- Definitional expansion of `significantDigits`. -/
theorem significantDigits_def (b : ℕ) [NeZero b] (x : ℝ) (i : ℕ) :
    significantDigits b x i =
      if x = 0 then 0 else Real.digits (|x| * (b : ℝ) ^ (-(Int.log b |x| + 1))) b i :=
  rfl

/-- All significant digits of `0` are `0`. -/
@[simp]
theorem significantDigits_zero (b : ℕ) [NeZero b] (i : ℕ) :
    significantDigits b 0 i = 0 := by
  simp [significantDigits_def]

/-- `significantDigits` is invariant under negation. -/
@[simp]
theorem significantDigits_neg (b : ℕ) [NeZero b] (x : ℝ) :
    significantDigits b (-x) = significantDigits b x := by
  ext i
  simp [significantDigits_def]

/-- Rescaling a real number by any integer power `b ^ k` (`b > 1`) preserves `significantDigits b`
verbatim (removing the base-`b` radix point). -/
theorem significantDigits_zpow_mul {b : ℕ} [NeZero b] (hb : 1 < b) (k : ℤ) (x : ℝ) :
    significantDigits b ((b : ℝ) ^ k * x) = significantDigits b x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
    have hpow_pos : (0 : ℝ) < (b : ℝ) ^ k := zpow_pos hb_pos k
    have hmul_ne : (b : ℝ) ^ k * x ≠ 0 := mul_ne_zero hpow_pos.ne' hx
    have hx_abs : 0 < |x| := abs_pos.mpr hx
    have habs : |(b : ℝ) ^ k * x| = (b : ℝ) ^ k * |x| := by
      rw [abs_mul, abs_of_pos hpow_pos]
    have hlog : Int.log b |(b : ℝ) ^ k * x| = k + Int.log b |x| := by
      rw [habs]
      apply le_antisymm
      · apply Int.lt_add_one_iff.mp
        rw [← Int.lt_zpow_iff_log_lt hb (mul_pos hpow_pos hx_abs)]
        calc
          (b : ℝ) ^ k * |x| < (b : ℝ) ^ k * (b : ℝ) ^ (Int.log b |x| + 1) :=
            mul_lt_mul_of_pos_left (Int.lt_zpow_succ_log_self hb |x|) hpow_pos
          _ = (b : ℝ) ^ (k + Int.log b |x| + 1) := by
            rw [← zpow_add₀ hb_pos.ne', add_assoc]
      · rw [← Int.zpow_le_iff_le_log hb (mul_pos hpow_pos hx_abs)]
        calc
          (b : ℝ) ^ (k + Int.log b |x|) = (b : ℝ) ^ k * (b : ℝ) ^ (Int.log b |x|) :=
            zpow_add₀ hb_pos.ne' k _
          _ ≤ (b : ℝ) ^ k * |x| :=
            mul_le_mul_of_nonneg_left (Int.zpow_log_le_self hb hx_abs) hpow_pos.le
    ext i
    simp only [significantDigits_def, hmul_ne, hx, ↓reduceIte]
    rw [hlog, habs]
    congr 2
    have hexp : -(k + Int.log b |x| + 1) = -k + -(Int.log b |x| + 1) := by ring
    rw [hexp, zpow_add₀ hb_pos.ne', zpow_neg, mul_assoc, mul_left_comm |x| ((b : ℝ) ^ k)⁻¹,
      ← mul_assoc ((b : ℝ) ^ k), mul_inv_cancel₀ hpow_pos.ne', one_mul]

/-- The normalized argument `|x| * b ^ (-(Int.log b |x| + 1))` for `x ≠ 0` lies in `[b⁻¹, 1)`. -/
theorem normArg_mem_Ico {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : x ≠ 0) :
    |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) ∈ Set.Ico ((b : ℝ)⁻¹) 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have h1 : (b : ℝ) ^ Int.log b |x| ≤ |x| := Int.zpow_log_le_self hb hx_abs
  have h2 : |x| < (b : ℝ) ^ (Int.log b |x| + 1) := Int.lt_zpow_succ_log_self hb |x|
  have hp_pos : (0 : ℝ) < (b : ℝ) ^ (-(Int.log b |x| + 1)) := zpow_pos hb_pos _
  constructor
  · calc
      (b : ℝ)⁻¹ = (b : ℝ) ^ Int.log b |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) := by
        rw [← zpow_add₀ hb_pos.ne', show Int.log b |x| + -(Int.log b |x| + 1) = (-1 : ℤ) by ring,
          zpow_neg_one]
      _ ≤ |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) := mul_le_mul_of_nonneg_right h1 hp_pos.le
  · calc
      |x| * (b : ℝ) ^ (-(Int.log b |x| + 1))
        < (b : ℝ) ^ (Int.log b |x| + 1) * (b : ℝ) ^ (-(Int.log b |x| + 1)) :=
        mul_lt_mul_of_pos_right h2 hp_pos
      _ = 1 := by
        rw [← zpow_add₀ hb_pos.ne', add_neg_cancel, zpow_zero]

/-- For every nonzero `x : ℝ` and base `b > 1`, the leading significant digit is nonzero. -/
theorem significantDigits_zero_pos {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ} (hx : x ≠ 0) :
    0 < (significantDigits b x 0 : ℕ) := by
  have hmem := normArg_mem_Ico hb hx
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
  have hmul_ge : (1 : ℝ) ≤ |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) * (b : ℝ) ^ 1 := by
    rw [pow_one]
    calc
      1 = (b : ℝ)⁻¹ * (b : ℝ) := (inv_mul_cancel₀ hb_pos.ne').symm
      _ ≤ |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right hmem.1 hb_pos.le
  have hmul_lt : |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) * (b : ℝ) ^ 1 < (b : ℝ) := by
    rw [pow_one]
    calc
      |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) * (b : ℝ) < 1 * (b : ℝ) :=
        mul_lt_mul_of_pos_right hmem.2 hb_pos
      _ = (b : ℝ) := one_mul _
  have hfl_ge : 1 ≤ ⌊|x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) * (b : ℝ) ^ (0 + 1)⌋₊ :=
    Nat.le_floor (by simpa using hmul_ge)
  have hfl_lt : ⌊|x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) * (b : ℝ) ^ (0 + 1)⌋₊ < b := by
    rw [Nat.floor_lt (by positivity)]
    simpa using hmul_lt
  simp only [significantDigits_def, hx, ↓reduceIte, Real.digits, Fin.val_ofNat,
    Nat.mod_eq_of_lt hfl_lt]
  exact hfl_ge

/-- On `[1, b)` (`b > 1`), the leading significant digit is `⌊x⌋₊` and subsequent digits are
`Real.digits (Int.fract x) b`. -/
theorem significantDigits_Ico_one {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Set.Ico (1 : ℝ) b) :
    (significantDigits b x 0 : ℕ) = ⌊x⌋₊ ∧
      ∀ i : ℕ, significantDigits b x (i + 1) = Real.digits (Int.fract x) b i := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have habs : |x| = x := abs_of_pos (by linarith [hx.1])
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
  have hlog : Int.log b |x| = 0 := by
    rw [habs]
    apply le_antisymm
    · have hlt : x < (b : ℝ) ^ (0 + 1 : ℤ) := by simpa using hx.2
      exact Int.lt_add_one_iff.mp ((Int.lt_zpow_iff_log_lt hb (by linarith [hx.1])).mp hlt)
    · exact (Int.zpow_le_iff_le_log hb (by linarith [hx.1])).mp (by simpa using hx.1)
  have harg : |x| * (b : ℝ) ^ (-(Int.log b |x| + 1)) = x * (b : ℝ)⁻¹ := by
    rw [hlog, habs, zero_add, zpow_neg_one]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hfl_lt : ⌊x⌋₊ < b := (Nat.floor_lt (by linarith [hx.1])).mpr hx.2
    simp only [significantDigits_def, hx0, ↓reduceIte, harg, Real.digits, zero_add, pow_one,
      mul_assoc, inv_mul_cancel₀ hb_pos.ne', mul_one, Fin.val_ofNat, Nat.mod_eq_of_lt hfl_lt]
  · have hx_split : x = (⌊x⌋₊ : ℝ) + Int.fract x := by
      have hfl := Int.floor_add_fract x
      have hnn : 0 ≤ x := by linarith [hx.1]
      have hcoe : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
        rw [← Int.natCast_floor_eq_floor hnn, Int.cast_natCast]
      linarith
    have hmul : x * (b : ℝ)⁻¹ * (b : ℝ) ^ (i + 1 + 1) =
        ((⌊x⌋₊ * b ^ (i + 1) : ℕ) : ℝ) + Int.fract x * (b : ℝ) ^ (i + 1) := by
      have hpow : (b : ℝ)⁻¹ * (b : ℝ) ^ (i + 1 + 1) = (b : ℝ) ^ (i + 1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hb_pos.ne', one_mul]
      rw [mul_assoc, hpow]
      nth_rw 1 [hx_split]
      rw [add_mul]
      push_cast
      ring
    have hfract_nn : 0 ≤ Int.fract x * (b : ℝ) ^ (i + 1) :=
      mul_nonneg (Int.fract_nonneg x) (by positivity)
    simp only [significantDigits_def, hx0, ↓reduceIte, harg, Real.digits, hmul,
      add_comm ((⌊x⌋₊ * b ^ (i + 1) : ℕ) : ℝ), Nat.floor_add_natCast hfract_nn]
    apply Fin.ext
    simp only [Fin.val_ofNat]
    have hdvd : b ∣ ⌊x⌋₊ * b ^ (i + 1) := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_right b _) _
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod]

/-- On `[b⁻¹, 1)` (`b > 1`), the significant digits of `x` equal its greedy fractional digits
`Real.digits x b`. -/
theorem significantDigits_of_mem_Ico_inv {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : x ∈ Set.Ico ((b : ℝ)⁻¹) 1) :
    significantDigits b x = Real.digits x b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr hb_pos) hx.1
  have hx_Ico : (b : ℝ) ^ (1 : ℤ) * x ∈ Set.Ico (1 : ℝ) b := by
    rw [zpow_one]
    exact ⟨by calc 1 = (b : ℝ) * (b : ℝ)⁻¹ := (mul_inv_cancel₀ hb_pos.ne').symm
      _ ≤ (b : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 hb_pos.le,
      by calc (b : ℝ) * x < (b : ℝ) * 1 := mul_lt_mul_of_pos_left hx.2 hb_pos
      _ = b := mul_one _⟩
  have hshift := significantDigits_zpow_mul hb 1 x
  have hico := significantDigits_Ico_one hb hx_Ico
  ext i
  cases i with
  | zero =>
    have hdig0 : (Real.digits x b 0 : ℕ) = ⌊x * (b : ℝ)⌋₊ % b := by simp [Real.digits]
    have hlt_b : ⌊x * (b : ℝ)⌋₊ < b := by
      rw [mul_comm]
      exact (Nat.floor_lt (by positivity)).mpr (by simpa using hx_Ico.2)
    rw [← hshift, hico.1, hdig0, zpow_one, mul_comm (b : ℝ) x, Nat.mod_eq_of_lt hlt_b]
  | succ i =>
    rw [← hshift, hico.2 i]
    have h01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_pos.le, hx.2⟩
    have hadd := Real.digits_add hb h01 i 1
    rw [zpow_one, ← pow_one (b : ℝ), hadd]

/-- Every coordinate `y ↦ Real.digits y b i` is Borel measurable. -/
theorem measurable_digits_apply (b : ℕ) [NeZero b] (i : ℕ) :
    Measurable (fun y : ℝ ↦ Real.digits y b i) := by
  have hfl : Measurable (fun y : ℝ ↦ ⌊y * (b : ℝ) ^ (i + 1)⌋₊) :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  exact (measurable_from_top (f := fun n : ℕ ↦ (Fin.ofNat b n))).comp hfl

/-- The fractional digit map `fracDigits b` is Borel measurable. -/
theorem measurable_fracDigits (b : ℕ) [NeZero b] : Measurable (fracDigits b) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hfr : Measurable (fun x : ℝ ↦ Int.fract |x|) :=
    measurable_fract.comp continuous_abs.measurable
  exact (measurable_digits_apply b i).comp hfr

/-- The significant-digit map `significantDigits b` is Borel measurable (`1 < b`). -/
theorem measurable_significantDigits {b : ℕ} [NeZero b] (hb : 1 < b) :
    Measurable (significantDigits b) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h_eq : (fun x : ℝ ↦ significantDigits b x i) =
      fun x ↦ if x = 0 then (0 : Fin b) else
        Real.digits (|x| * (b : ℝ) ^ (-(Int.log b |x| + 1))) b i := rfl
  rw [h_eq]
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  have hlog : Measurable (fun x : ℝ ↦ Int.log b |x|) := by
    refine measurable_to_countable' fun k ↦ ?_
    by_cases hk : k = 0
    · have hset : (fun x : ℝ ↦ Int.log b |x|) ⁻¹' {k} =
          {0} ∪ {x : ℝ | (b : ℝ) ^ (0 : ℤ) ≤ |x| ∧ |x| < (b : ℝ) ^ (1 : ℤ)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq, hk]
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · have hxabs : 0 < |x| := abs_pos.mpr hx0
          simp only [hx0, false_or, zpow_zero, zpow_one]
          constructor
          · intro hl
            have h1 := Int.zpow_log_le_self hb hxabs
            have h2 := Int.lt_zpow_succ_log_self hb |x|
            rw [hl] at h1 h2
            simpa using And.intro h1 h2
          · rintro ⟨h1, h2⟩
            apply le_antisymm
            · exact Int.lt_add_one_iff.mp ((Int.lt_zpow_iff_log_lt hb hxabs).mp (by simpa using h2))
            · exact (Int.zpow_le_iff_le_log hb hxabs).mp (by simpa using h1)
      rw [hset]
      exact (measurableSet_singleton 0).union
        ((measurableSet_le measurable_const continuous_abs.measurable).inter
          (measurableSet_lt continuous_abs.measurable measurable_const))
    · have hset : (fun x : ℝ ↦ Int.log b |x|) ⁻¹' {k} =
          {x : ℝ | x ≠ 0 ∧ (b : ℝ) ^ k ≤ |x| ∧ |x| < (b : ℝ) ^ (k + 1)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        rcases eq_or_ne x 0 with rfl | hx0
        · simp [Ne.symm hk]
        · have hxabs : 0 < |x| := abs_pos.mpr hx0
          refine ⟨fun hl ↦ ⟨hx0, ?_, ?_⟩, fun ⟨_, h1, h2⟩ ↦ ?_⟩
          · simpa [hl] using Int.zpow_log_le_self hb hxabs
          · simpa [hl] using Int.lt_zpow_succ_log_self hb |x|
          · apply le_antisymm
            · exact Int.lt_add_one_iff.mp ((Int.lt_zpow_iff_log_lt hb hxabs).mp h2)
            · exact (Int.zpow_le_iff_le_log hb hxabs).mp h1
      rw [hset]
      exact (measurableSet_singleton 0).compl.inter
        ((measurableSet_le measurable_const continuous_abs.measurable).inter
          (measurableSet_lt continuous_abs.measurable measurable_const))
  have harg : Measurable (fun x : ℝ ↦ |x| * (b : ℝ) ^ (-(Int.log b |x| + 1))) :=
    continuous_abs.measurable.mul ((measurable_from_top.comp (hlog.add_const 1).neg))
  exact (measurable_digits_apply b i).comp harg

/-- Hodes' original definition (parameterized by target sum `n`): `x : ℝ` is `n`-Hodes-evil if
some partial sum of the fractional decimal digits `fracDigits 10 x` equals `n`. -/
@[expose] def IsHodesEvilAt (n : ℕ) (x : ℝ) : Prop :=
  HasPartialSum (fun i ↦ (fracDigits 10 x i : ℕ)) n

/-- Definitional expansion of `IsHodesEvilAt`. -/
theorem isHodesEvilAt_def (n : ℕ) (x : ℝ) :
    IsHodesEvilAt n x = HasPartialSum (fun i ↦ (fracDigits 10 x i : ℕ)) n :=
  rfl

/-- Characterization of `IsHodesEvilAt`. -/
@[simp, grind =]
theorem isHodesEvilAt_iff {n : ℕ} {x : ℝ} :
    IsHodesEvilAt n x ↔ HasPartialSum (fun i ↦ (fracDigits 10 x i : ℕ)) n :=
  Iff.rfl

/-- Hodes' original definition of being evil (`n = 666`). -/
@[expose] def IsHodesEvil (x : ℝ) : Prop :=
  IsHodesEvilAt 666 x

/-- Definitional expansion of `IsHodesEvil`. -/
theorem isHodesEvil_def (x : ℝ) : IsHodesEvil x = IsHodesEvilAt 666 x :=
  rfl

/-- Characterization of `IsHodesEvil`. -/
@[simp, grind =]
theorem isHodesEvil_iff {x : ℝ} : IsHodesEvil x ↔ IsHodesEvilAt 666 x :=
  Iff.rfl

/-- Hodes-evil location predicate: `k` is the first index where the partial sum of fractional
decimal digits of `x` reaches `n`. -/
@[expose] def IsHodesEvilAtLoc (n : ℕ) (x : ℝ) (k : ℕ) : Prop :=
  IsFirstHitAt (fun i ↦ (fracDigits 10 x i : ℕ)) n k

/-- Definitional expansion of `IsHodesEvilAtLoc`. -/
theorem isHodesEvilAtLoc_def (n : ℕ) (x : ℝ) (k : ℕ) :
    IsHodesEvilAtLoc n x k = IsFirstHitAt (fun i ↦ (fracDigits 10 x i : ℕ)) n k :=
  rfl

/-- Characterization of `IsHodesEvilAtLoc`. -/
@[simp, grind =]
theorem isHodesEvilAtLoc_iff {n : ℕ} {x : ℝ} {k : ℕ} :
    IsHodesEvilAtLoc n x k ↔ IsFirstHitAt (fun i ↦ (fracDigits 10 x i : ℕ)) n k :=
  Iff.rfl

/-- `IsHodesEvilAt` is invariant under negation. -/
theorem isHodesEvilAt_neg (n : ℕ) (x : ℝ) : IsHodesEvilAt n (-x) ↔ IsHodesEvilAt n x := by
  simp only [isHodesEvilAt_def, fracDigits_neg]

/-- Zeilberger's base-`b` definition of an `n`-evil real number: removing the base-`b` radix point,
some partial sum of the significant base-`b` digit sequence equals `n`. -/
@[expose] def IsEvilAt (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) : Prop :=
  HasPartialSum (fun i ↦ (significantDigits b x i : ℕ)) n

/-- Definitional expansion of `IsEvilAt`. -/
theorem isEvilAt_def (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) :
    IsEvilAt b n x = HasPartialSum (fun i ↦ (significantDigits b x i : ℕ)) n :=
  rfl

/-- Characterization of `IsEvilAt`. -/
@[simp, grind =]
theorem isEvilAt_iff {b : ℕ} [NeZero b] {n : ℕ} {x : ℝ} :
    IsEvilAt b n x ↔ HasPartialSum (fun i ↦ (significantDigits b x i : ℕ)) n :=
  Iff.rfl

/-- Base-`b` `666`-evil real numbers under Zeilberger's definition. -/
@[expose] def IsEvil (b : ℕ) [NeZero b] (x : ℝ) : Prop :=
  IsEvilAt b 666 x

/-- Definitional expansion of `IsEvil`. -/
theorem isEvil_def (b : ℕ) [NeZero b] (x : ℝ) : IsEvil b x = IsEvilAt b 666 x :=
  rfl

/-- Characterization of `IsEvil`. -/
@[simp, grind =]
theorem isEvil_iff {b : ℕ} [NeZero b] {x : ℝ} : IsEvil b x ↔ IsEvilAt b 666 x :=
  Iff.rfl

/-- Evil-location predicate in base `b`: `k` is the first index where the partial sum of
significant base-`b` digits of `x` reaches `n`. -/
@[expose] def IsEvilAtLoc (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) (k : ℕ) : Prop :=
  IsFirstHitAt (fun i ↦ (significantDigits b x i : ℕ)) n k

/-- Definitional expansion of `IsEvilAtLoc`. -/
theorem isEvilAtLoc_def (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) (k : ℕ) :
    IsEvilAtLoc b n x k = IsFirstHitAt (fun i ↦ (significantDigits b x i : ℕ)) n k :=
  rfl

/-- Characterization of `IsEvilAtLoc`. -/
@[simp, grind =]
theorem isEvilAtLoc_iff {b : ℕ} [NeZero b] {n : ℕ} {x : ℝ} {k : ℕ} :
    IsEvilAtLoc b n x k ↔ IsFirstHitAt (fun i ↦ (significantDigits b x i : ℕ)) n k :=
  Iff.rfl

/-- `IsEvilAt` is invariant under negation. -/
theorem isEvilAt_neg (b : ℕ) [NeZero b] (n : ℕ) (x : ℝ) :
    IsEvilAt b n (-x) ↔ IsEvilAt b n x := by
  simp only [isEvilAt_def, significantDigits_neg]

/-- Base-`b` `n`-evilness is invariant under multiplying `x` by any integer power `b ^ k` (`b > 1`),
reflecting base-point independence. -/
theorem isEvilAt_zpow_mul {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) (k : ℤ) (x : ℝ) :
    IsEvilAt b n ((b : ℝ) ^ k * x) ↔ IsEvilAt b n x := by
  simp only [isEvilAt_def, significantDigits_zpow_mul hb k x]

/-- The evil-location predicate is invariant under multiplying `x` by any integer power `b ^ k`
(`b > 1`). -/
theorem isEvilAtLoc_zpow_mul {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) (k : ℤ) (x : ℝ) (loc : ℕ) :
    IsEvilAtLoc b n ((b : ℝ) ^ k * x) loc ↔ IsEvilAtLoc b n x loc := by
  simp only [isEvilAtLoc_def, significantDigits_zpow_mul hb k x]

/-- Every real number is `0`-Hodes-evil (at partial-sum index `0`). -/
theorem isHodesEvilAt_zero_target (x : ℝ) : IsHodesEvilAt 0 x :=
  hasPartialSum_zero (fun i ↦ (fracDigits 10 x i : ℕ))

/-- Every real number is `0`-evil in any base `b` (at partial-sum index `0`). -/
theorem isEvilAt_zero_target (b : ℕ) [NeZero b] (x : ℝ) : IsEvilAt b 0 x :=
  hasPartialSum_zero (fun i ↦ (significantDigits b x i : ℕ))

/-- In base `b`, `0` is `n`-evil if and only if `n = 0`. -/
theorem isEvilAt_zero_iff (b : ℕ) [NeZero b] (n : ℕ) : IsEvilAt b n 0 ↔ n = 0 := by
  simp only [isEvilAt_iff, hasPartialSum_iff, digitPartialSum_def, significantDigits_zero,
    Fin.val_zero, Finset.sum_const_zero]
  exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun h ↦ ⟨0, h.symm⟩⟩

/-- The event `{ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n}` is measurable in the
product `σ`-algebra. -/
theorem measurableSet_hasPartialSum (b n : ℕ) :
    MeasurableSet {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} := by
  have hset : {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} =
      ⋃ k : ℕ, {ω : ℕ → Fin b | (∑ i ∈ Finset.range k, (ω i : ℕ)) = n} := by
    ext ω
    simp [hasPartialSum_iff, digitPartialSum_def]
  rw [hset]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hm : Measurable (fun ω : ℕ → Fin b ↦ ∑ i ∈ Finset.range k, (ω i : ℕ)) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_from_top.comp (measurable_pi_apply i)
  exact hm (measurableSet_singleton n)

/-- The event `{ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k}` is measurable in the
product `σ`-algebra. -/
theorem measurableSet_isFirstHitAt (b n k : ℕ) :
    MeasurableSet {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} := by
  have hset : {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} =
      {ω : ℕ → Fin b | (∑ i ∈ Finset.range k, (ω i : ℕ)) = n} ∩
        ⋂ j : Fin k, {ω : ℕ → Fin b | (∑ i ∈ Finset.range (j : ℕ), (ω i : ℕ)) ≠ n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isFirstHitAt_iff, digitPartialSum_def, Set.mem_inter_iff,
      Set.mem_iInter]
    exact and_congr_right fun _ ↦
      ⟨fun h j ↦ h j j.isLt, fun h j hj ↦ h ⟨j, hj⟩⟩
  rw [hset]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j ↦ ?_)
  · exact (Finset.measurable_sum _ fun i _ ↦
      measurable_from_top.comp (measurable_pi_apply i)) (measurableSet_singleton n)
  · exact ((Finset.measurable_sum _ fun i _ ↦
      measurable_from_top.comp (measurable_pi_apply i)) (measurableSet_singleton n)).compl

/-- For `1 < b`, `{x : ℝ | IsEvilAt b n x}` is Borel measurable. -/
theorem measurableSet_isEvilAt {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    MeasurableSet {x : ℝ | IsEvilAt b n x} :=
  (measurableSet_hasPartialSum b n).preimage (measurable_significantDigits hb)

/-- For `1 < b`, `{x : ℝ | IsEvilAtLoc b n x k}` is Borel measurable. -/
theorem measurableSet_isEvilAtLoc {b : ℕ} [NeZero b] (hb : 1 < b) (n k : ℕ) :
    MeasurableSet {x : ℝ | IsEvilAtLoc b n x k} :=
  (measurableSet_isFirstHitAt b n k).preimage (measurable_significantDigits hb)

end EvilPredicates

/-! ### Canonical digit-sequence probability measure and Lebesgue equivalence -/

section MeasureEquivalence

private lemma card_nonzero_fin (b : ℕ) [NeZero b] :
    (Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0)).card = b - 1 := by
  have heq : Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0) =
      Finset.univ.erase (0 : Fin b) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.ext_iff,
      Fin.val_zero, ne_eq, and_true]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Uniform probability mass function on nonzero base-`b` digits `{1, ..., b - 1}` (`b > 1`). -/
noncomputable def leadingDigitPMF (b : ℕ) (hb : 1 < b) : PMF (Fin b) :=
  PMF.ofFinset
    (fun d : Fin b ↦ if (d : ℕ) = 0 then 0 else ((b - 1 : ℕ) : ℝ≥0∞)⁻¹)
    (Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0))
    (by
      have : NeZero b := ⟨by omega⟩
      have hne : (b - 1 : ℕ) ≠ 0 := by omega
      calc
        ∑ d ∈ Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0),
            (if (d : ℕ) = 0 then (0 : ℝ≥0∞) else ((b - 1 : ℕ) : ℝ≥0∞)⁻¹)
          = ∑ _d ∈ Finset.univ.filter (fun d : Fin b ↦ (d : ℕ) ≠ 0),
              ((b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            simp [(Finset.mem_filter.mp hd).2]
        _ = (b - 1 : ℕ) • ((b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, card_nonzero_fin b]
        _ = 1 := by
            rw [nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne)
              (ENNReal.natCast_ne_top _)])
    (fun d hd ↦ by
      have hd0 : (d : ℕ) = 0 := by
        simpa [Finset.mem_filter] using hd
      simp [hd0])

/-- Definitional expansion of `leadingDigitPMF`. -/
theorem leadingDigitPMF_apply (b : ℕ) (hb : 1 < b) (d : Fin b) :
    leadingDigitPMF b hb d = if (d : ℕ) = 0 then 0 else ((b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold leadingDigitPMF
  rfl

/-- Uniform probability mass function on all base-`b` digits `{0, ..., b - 1}` (`[NeZero b]`). -/
noncomputable def tailDigitPMF (b : ℕ) [NeZero b] : PMF (Fin b) :=
  PMF.ofFintype (fun _ : Fin b ↦ (b : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne b)) (ENNReal.natCast_ne_top b)])

/-- Evaluation of `tailDigitPMF`. -/
@[simp, grind =]
theorem tailDigitPMF_apply (b : ℕ) [NeZero b] (d : Fin b) :
    tailDigitPMF b d = (b : ℝ≥0∞)⁻¹ := by
  unfold tailDigitPMF
  rfl

/-- Coordinatewise digit distribution on `ℕ → Fin b`: uniform nonzero on index `0` and uniform on
all `b` digits for `i ≥ 1`. -/
noncomputable def digitPMF (b : ℕ) [NeZero b] (hb : 1 < b) : ℕ → PMF (Fin b)
  | 0 => leadingDigitPMF b hb
  | _ + 1 => tailDigitPMF b

/-- Evaluation of `digitPMF` at index `0`. -/
@[simp]
theorem digitPMF_zero (b : ℕ) [NeZero b] (hb : 1 < b) :
    digitPMF b hb 0 = leadingDigitPMF b hb := by
  unfold digitPMF
  rfl

/-- Evaluation of `digitPMF` at positive indices. -/
@[simp]
theorem digitPMF_succ (b : ℕ) [NeZero b] (hb : 1 < b) (i : ℕ) :
    digitPMF b hb (i + 1) = tailDigitPMF b := by
  unfold digitPMF
  rfl

/-- Canonical infinite-product probability measure on significant base-`b` digit sequences
`ℕ → Fin b`. -/
noncomputable def evilDigitMeasure (b : ℕ) [NeZero b] (hb : 1 < b) : Measure (ℕ → Fin b) :=
  Measure.infinitePi (fun i ↦ (digitPMF b hb i).toMeasure)

/-- Definitional expansion of `evilDigitMeasure`. -/
theorem evilDigitMeasure_def (b : ℕ) [NeZero b] (hb : 1 < b) :
    evilDigitMeasure b hb = Measure.infinitePi (fun i ↦ (digitPMF b hb i).toMeasure) := by
  unfold evilDigitMeasure
  rfl

instance instIsProbabilityMeasureEvilDigitMeasure (b : ℕ) [NeZero b] (hb : 1 < b) :
    IsProbabilityMeasure (evilDigitMeasure b hb) := by
  rw [evilDigitMeasure_def]
  infer_instance

/-- Normalized Lebesgue probability measure on the half-open interval `[1, b)`. -/
noncomputable def normLebIco1 (b : ℕ) : Measure ℝ :=
  (((b - 1 : ℕ) : ℝ≥0∞)⁻¹) • volume.restrict (Set.Ico (1 : ℝ) b)

/-- Definitional expansion of `normLebIco1`. -/
theorem normLebIco1_def (b : ℕ) :
    normLebIco1 b = (((b - 1 : ℕ) : ℝ≥0∞)⁻¹) • volume.restrict (Set.Ico (1 : ℝ) b) := by
  unfold normLebIco1
  rfl

/-- For `1 < b`, `normLebIco1 b` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_normLebIco1 {b : ℕ} (hb : 1 < b) :
    IsProbabilityMeasure (normLebIco1 b) := by
  constructor
  rw [normLebIco1_def, smul_apply, smul_eq_mul, Measure.restrict_apply .univ,
    Set.univ_inter, Real.volume_Ico]
  have hcast : ((b : ℝ) - 1) = ((b - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb.le, Nat.cast_one]
  rw [hcast, ENNReal.ofReal_natCast,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)]

instance instIsProbabilityMeasureNormLebIco1 (b : ℕ) [Fact (1 < b)] :
    IsProbabilityMeasure (normLebIco1 b) :=
  isProbabilityMeasure_normLebIco1 Fact.out

/-- Lebesgue measure restricted to the half-open unit interval `[0, 1)`. -/
noncomputable def normLebIco01 : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional expansion of `normLebIco01`. -/
theorem normLebIco01_def : normLebIco01 = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  unfold normLebIco01
  rfl

instance instIsProbabilityMeasureNormLebIco01 : IsProbabilityMeasure normLebIco01 := by
  constructor
  rw [normLebIco01_def, Measure.restrict_apply .univ, Set.univ_inter, Real.volume_Ico]
  norm_num

private lemma normLebIco1_prefixCylinder {b : ℕ} [NeZero b] (hb : 1 < b) {m : ℕ}
    (w : Fin (m + 1) → Fin b) :
    (normLebIco1 b).map (significantDigits b)
        {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i} =
      ∏ i : Fin (m + 1), (digitPMF b hb (i : ℕ)).toMeasure {w i} := by
  have hm_set : MeasurableSet {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i} := by
    rw [show {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i} =
        ⋂ i : Fin (m + 1), {ω : ℕ → Fin b | ω i = w i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)
  rw [Measure.map_apply (measurable_significantDigits hb) hm_set, normLebIco1_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply
      (hm_set.preimage (measurable_significantDigits hb))]
  have hprod : ∏ i : Fin (m + 1), (digitPMF b hb (i : ℕ)).toMeasure {w i} =
      (digitPMF b hb 0).toMeasure {w 0} *
        ∏ j : Fin m, (digitPMF b hb ((j : ℕ) + 1)).toMeasure {w j.succ} :=
    Fin.prod_univ_succ fun i ↦ (digitPMF b hb (i : ℕ)).toMeasure {w i}
  have htail_prod :
      ∏ j : Fin m, (digitPMF b hb ((j : ℕ) + 1)).toMeasure {w j.succ} =
        ((b : ℝ≥0∞) ^ m)⁻¹ := by
    simp only [digitPMF_succ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      tailDigitPMF_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.inv_pow]
  rcases eq_or_ne (w 0 : ℕ) 0 with hw0 | hw0
  · have hempty : (significantDigits b ⁻¹'
        {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i}) ∩ Set.Ico (1 : ℝ) b = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hsig hx
      have h0 := (significantDigits_Ico_one hb hx).1
      have hw := congrArg Fin.val (hsig 0)
      simp only [Fin.val_zero] at hw
      have h1le : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.1)
      omega
    have hw0_fin : w 0 = 0 := Fin.ext hw0
    have hlead0 : (digitPMF b hb 0).toMeasure {w 0} = 0 := by
      simp [digitPMF_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        leadingDigitPMF_apply, hw0]
    rw [hempty, measure_empty, mul_zero, hprod, hlead0, zero_mul]
  · let w' : Fin m → Fin b := fun j ↦ w j.succ
    let a : ℝ := ((w 0 : ℕ) : ℝ) +
      (Fin.radixBlockToNat w' : ℝ) / (b : ℝ) ^ m
    let c : ℝ := ((w 0 : ℕ) : ℝ) +
      ((Fin.radixBlockToNat w' : ℝ) + 1) / (b : ℝ) ^ m
    have hpre_eq : (significantDigits b ⁻¹'
        {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i}) ∩ Set.Ico (1 : ℝ) b =
        Set.Ico a c := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
      have hP_pos : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb_pos m
      have hcyl := Real.radixCylinder_eq_Ico b w'
      have hm_lt : Fin.radixBlockToNat w' < b ^ m := Fin.radixBlockToNat_lt w'
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨hsig, hx⟩
        have hico := significantDigits_Ico_one hb hx
        have hx0 : ⌊x⌋₊ = (w 0 : ℕ) := by
          rw [← hico.1]; exact congrArg Fin.val (hsig 0)
        have hfract_cyl : Int.fract x ∈ Real.radixCylinder b w' := by
          refine ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, fun j ↦ ?_⟩
          rw [← hico.2 (j : ℕ)]
          exact hsig j.succ
        rw [hcyl, Set.mem_Ico] at hfract_cyl
        have hx_eq : x = ((w 0 : ℕ) : ℝ) + Int.fract x := by
          have hfl := Int.floor_add_fract x
          have hx0' : (⌊x⌋₊ : ℝ) = ((w 0 : ℕ) : ℝ) := congrArg Nat.cast hx0
          have hcoe : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
            rw [← Int.natCast_floor_eq_floor (by linarith [hx.1]), Int.cast_natCast]
          linarith
        dsimp [a, c]
        constructor <;> linarith [hfract_cyl.1, hfract_cyl.2]
      · rintro ⟨hax, hxc⟩
        have h0le_frac : (0 : ℝ) ≤ (Fin.radixBlockToNat w' : ℝ) / (b : ℝ) ^ m := by positivity
        have hle1_frac : ((Fin.radixBlockToNat w' : ℝ) + 1) / (b : ℝ) ^ m ≤ 1 := by
          rw [div_le_one hP_pos]
          exact_mod_cast (show Fin.radixBlockToNat w' + 1 ≤ b ^ m by omega)
        have hx_ge_w0 : ((w 0 : ℕ) : ℝ) ≤ x := by linarith [hax, h0le_frac]
        have hx_lt_succ : x < ((w 0 : ℕ) : ℝ) + 1 := by linarith [hxc, hle1_frac]
        have hx_Ico : x ∈ Set.Ico (1 : ℝ) b := by
          refine ⟨?_, ?_⟩
          · have hw1 : (1 : ℝ) ≤ ((w 0 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw0
            exact hw1.trans hx_ge_w0
          · have hwb : ((w 0 : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (w 0).isLt
            exact hx_lt_succ.trans_le hwb
        have hfl : ⌊x⌋₊ = (w 0 : ℕ) :=
          (Nat.floor_eq_iff (by linarith [hx_Ico.1])).mpr ⟨hx_ge_w0, hx_lt_succ⟩
        have hfr_eq : Int.fract x = x - ((w 0 : ℕ) : ℝ) := by
          have hcoe : (⌊x⌋ : ℝ) = ((w 0 : ℕ) : ℝ) := by
            rw [← Int.natCast_floor_eq_floor (by linarith [hx_Ico.1]), Int.cast_natCast, hfl]
          rw [Int.fract, hcoe]
        have hfr_mem : Int.fract x ∈ Set.Ico ((Fin.radixBlockToNat w' : ℝ) / (b : ℝ) ^ m)
            (((Fin.radixBlockToNat w' : ℝ) + 1) / (b : ℝ) ^ m) := by
          rw [hfr_eq]
          dsimp [a, c] at hax hxc
          exact ⟨by linarith, by linarith⟩
        rw [← hcyl, Real.mem_radixCylinder_iff] at hfr_mem
        have hico := significantDigits_Ico_one hb hx_Ico
        refine ⟨fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i, hx_Ico⟩
        · exact Fin.ext (by simp only [Fin.val_zero, hico.1, hfl])
        · simp only [Fin.val_succ, hico.2 (j : ℕ)]
          exact hfr_mem.2 j
    have hvol : volume (Set.Ico a c) = ((b : ℝ≥0∞) ^ m)⁻¹ := by
      have hlen : c - a = 1 / (b : ℝ) ^ m := by
        dsimp [a, c]
        ring
      rw [Real.volume_Ico, hlen, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      norm_cast
    have hlead : (digitPMF b hb 0).toMeasure {w 0} = ((b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      simp [digitPMF_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        leadingDigitPMF_apply, hw0]
    rw [hpre_eq, hvol, hprod, hlead, htail_prod]

private lemma pi_singleton_eq_sum_prefixCylinders {b : ℕ} (n : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < n) (t : ℕ → Set (Fin b))
    [DecidablePred (fun w : Fin n → Fin b ↦ ∀ i : Fin n, (i : ℕ) ∈ s → w i ∈ t i)] :
    Set.pi (s : Set ℕ) t =
      ⋃ w ∈ Finset.univ.filter
          (fun w : Fin n → Fin b ↦ ∀ i : Fin n, (i : ℕ) ∈ s → w i ∈ t i),
        {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} := by
  ext ω
  simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i ↦ ω i, fun i hi ↦ h i hi, fun _ ↦ rfl⟩
  · rintro ⟨w, hw, hω⟩ i hi
    have hi_n : i < n := hs i hi
    have hwi : ω i = w ⟨i, hi_n⟩ := by simpa using hω ⟨i, hi_n⟩
    rw [hwi]
    exact hw ⟨i, hi_n⟩ hi

/-- Pushforward of normalized Lebesgue measure on `[1, b)` by `significantDigits b` equals
`evilDigitMeasure b hb`. -/
theorem map_significantDigits_normLebIco1 {b : ℕ} [NeZero b] (hb : 1 < b) :
    (normLebIco1 b).map (significantDigits b) = evilDigitMeasure b hb := by
  classical
  have : IsProbabilityMeasure (normLebIco1 b) := isProbabilityMeasure_normLebIco1 hb
  rw [evilDigitMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  let m : ℕ := s.sup id
  let n : ℕ := m + 1
  have hs_lt : ∀ i ∈ s, i < n := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hpi_eq := pi_singleton_eq_sum_prefixCylinders n s hs_lt t
  let W : Finset (Fin n → Fin b) :=
    Finset.univ.filter (fun w : Fin n → Fin b ↦ ∀ i : Fin n, (i : ℕ) ∈ s → w i ∈ t i)
  have hm_cyl : ∀ w : Fin n → Fin b,
      MeasurableSet {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} := fun w ↦ by
    rw [show {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} =
        ⋂ i : Fin n, {ω : ℕ → Fin b | ω i = w i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)
  have hdisj : (W : Set (Fin n → Fin b)).PairwiseDisjoint
      (fun w ↦ {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i}) := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun i ↦ (h1 i).symm.trans (h2 i))
  have hmeas_map : ∀ w ∈ W,
      ((normLebIco1 b).map (significantDigits b)) {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} =
        (evilDigitMeasure b hb) {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} := fun w _ ↦ by
    rw [normLebIco1_prefixCylinder hb (m := m) w, evilDigitMeasure_def]
    have hset_pi : {ω : ℕ → Fin b | ∀ i : Fin (m + 1), ω i = w i} =
        Set.pi ((Finset.range (m + 1) : Finset ℕ) : Set ℕ)
          (fun j ↦ if hj : j < m + 1 then {w ⟨j, hj⟩} else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
      refine ⟨fun h j hj ↦ ?_, fun h i ↦ ?_⟩
      · simp [hj, h ⟨j, hj⟩]
      · have h' := h (i : ℕ) i.isLt
        simpa [i.isLt] using h'
    rw [hset_pi, Measure.infinitePi_pi _ (fun _ _ ↦ by
      split_ifs
      · exact measurableSet_singleton _
      · exact MeasurableSet.univ)]
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (digitPMF b hb j).toMeasure
      (if hj : j < m + 1 then {w ⟨j, hj⟩} else Set.univ))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  rw [hpi_eq, measure_biUnion_finset hdisj (fun w _ ↦ hm_cyl w)]
  have heq_sum :
      ∑ w ∈ W, ((normLebIco1 b).map (significantDigits b))
          {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} =
        ∑ w ∈ W, (evilDigitMeasure b hb) {ω : ℕ → Fin b | ∀ i : Fin n, ω i = w i} :=
    Finset.sum_congr rfl hmeas_map
  rw [heq_sum, ← measure_biUnion_finset hdisj (fun w _ ↦ hm_cyl w), ← hpi_eq,
    evilDigitMeasure_def, Measure.infinitePi_pi _ (fun i _ ↦ ht i)]

/-- Pushforward of Lebesgue measure on `[0, 1)` by `significantDigits b` also equals
`evilDigitMeasure b hb`, via the countable scale decomposition `[b^{-(m+1)}, b^{-m})`. -/
theorem map_significantDigits_volume_Ico {b : ℕ} [NeZero b] (hb : 1 < b) :
    normLebIco01.map (significantDigits b) = evilDigitMeasure b hb := by
  rw [← map_significantDigits_normLebIco1 hb]
  ext A hA
  have hpre_meas : MeasurableSet (significantDigits b ⁻¹' A) :=
    hA.preimage (measurable_significantDigits hb)
  rw [Measure.map_apply (measurable_significantDigits hb) hA,
    Measure.map_apply (measurable_significantDigits hb) hA,
    normLebIco01_def, Measure.restrict_apply hpre_meas,
    normLebIco1_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hpre_meas]
  set E : Set ℝ := significantDigits b ⁻¹' A
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_trans zero_lt_one hb
  let shell : ℕ → Set ℝ := fun m ↦ Set.Ico ((b : ℝ) ^ (-(m + 1 : ℤ))) ((b : ℝ) ^ (-(m : ℤ)))
  have hIco_part : (E ∩ Set.Ico (0 : ℝ) 1) =
      (E ∩ {0}) ∪ (⋃ m : ℕ, E ∩ shell m) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_iUnion, shell]
    constructor
    · rintro ⟨hxE, hx0, hx1⟩
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · exact Or.inl ⟨hxE, rfl⟩
      · right
        have hlog_neg : Int.log b x < 0 :=
          (Int.lt_zpow_iff_log_lt hb hx_pos).mp (by simpa using hx1)
        let m : ℕ := (-(Int.log b x + 1)).toNat
        have hm_eq : (-(m + 1 : ℤ)) = Int.log b x := by
          dsimp [m]; omega
        have hm_eq' : (-(m : ℤ)) = Int.log b x + 1 := by
          dsimp [m]; omega
        exact ⟨m, hxE, hm_eq ▸ Int.zpow_log_le_self hb hx_pos,
          hm_eq' ▸ Int.lt_zpow_succ_log_self hb x⟩
    · rintro (⟨hxE, rfl⟩ | ⟨m, hxE, hm1, hm2⟩)
      · exact ⟨hxE, le_rfl, zero_lt_one⟩
      · refine ⟨hxE, le_trans (zpow_pos hb_pos _).le hm1, hm2.trans_le ?_⟩
        exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hb.le) (by omega)
  have hdisj_0 : Disjoint (E ∩ {0}) (⋃ m : ℕ, E ∩ shell m) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, rfl⟩ := hx1
    obtain ⟨m, _, hm1, _⟩ := Set.mem_iUnion.mp hx2
    exact (zpow_pos hb_pos _).not_ge hm1
  have hdisj_shells : Pairwise fun m₁ m₂ : ℕ ↦ Disjoint (E ∩ shell m₁) (E ∩ shell m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hpow_le : ∀ {i j : ℕ}, i < j → (b : ℝ) ^ (-(j : ℤ)) ≤ (b : ℝ) ^ (-(i + 1 : ℤ)) :=
      fun hij ↦ zpow_le_zpow_right₀ (by exact_mod_cast hb.le) (by omega)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hx1.2.1, hx2.2.2, hpow_le hlt]
    · linarith [hx2.2.1, hx1.2.2, hpow_le hgt]
  have hm_shell : ∀ m : ℕ, MeasurableSet (E ∩ shell m) := fun m ↦
    hpre_meas.inter measurableSet_Ico
  rw [hIco_part, measure_union hdisj_0 (MeasurableSet.iUnion hm_shell),
    measure_mono_null Set.inter_subset_right Real.volume_singleton, zero_add,
    measure_iUnion hdisj_shells hm_shell]
  have hterm : ∀ m : ℕ, volume (E ∩ shell m) =
      ((b : ℝ≥0∞) ^ (m + 1))⁻¹ * volume (E ∩ Set.Ico (1 : ℝ) b) := fun m ↦ by
    have hpow_ne : (b : ℝ) ^ (m + 1 : ℤ) ≠ 0 := (zpow_pos hb_pos _).ne'
    have hpre_scale : E ∩ shell m =
        ((fun x : ℝ ↦ (b : ℝ) ^ (m + 1 : ℤ) * x) ⁻¹' (E ∩ Set.Ico (1 : ℝ) b)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, shell, Set.mem_Ico]
      constructor
      · rintro ⟨hxE, hm1, hm2⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [E, Set.mem_preimage, significantDigits_zpow_mul hb (m + 1 : ℤ) x] using hxE
        · calc
            (1 : ℝ) = (b : ℝ) ^ (m + 1 : ℤ) * (b : ℝ) ^ (-(m + 1 : ℤ)) := by
              rw [← zpow_add₀ hb_pos.ne', add_neg_cancel, zpow_zero]
            _ ≤ (b : ℝ) ^ (m + 1 : ℤ) * x :=
              mul_le_mul_of_nonneg_left hm1 (zpow_pos hb_pos _).le
        · calc
            (b : ℝ) ^ (m + 1 : ℤ) * x
              < (b : ℝ) ^ (m + 1 : ℤ) * (b : ℝ) ^ (-(m : ℤ)) :=
                mul_lt_mul_of_pos_left hm2 (zpow_pos hb_pos _)
            _ = b := by
              rw [← zpow_add₀ hb_pos.ne', show (m + 1 : ℤ) + -(m : ℤ) = 1 by ring, zpow_one]
      · rintro ⟨hxE, h1, h2⟩
        have hpos_mul : 0 < (b : ℝ) ^ (m + 1 : ℤ) := zpow_pos hb_pos _
        have hsig_eq : significantDigits b x = significantDigits b ((b : ℝ) ^ (m + 1 : ℤ) * x) :=
          (significantDigits_zpow_mul hb (m + 1 : ℤ) x).symm
        refine ⟨by simpa [E, Set.mem_preimage, hsig_eq] using hxE, ?_, ?_⟩
        · calc
            (b : ℝ) ^ (-(m + 1 : ℤ)) = ((b : ℝ) ^ (m + 1 : ℤ))⁻¹ * 1 := by
              rw [zpow_neg, mul_one]
            _ ≤ ((b : ℝ) ^ (m + 1 : ℤ))⁻¹ * ((b : ℝ) ^ (m + 1 : ℤ) * x) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos_mul.le)
            _ = x := by rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
        · calc
            x = ((b : ℝ) ^ (m + 1 : ℤ))⁻¹ * ((b : ℝ) ^ (m + 1 : ℤ) * x) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
            _ < ((b : ℝ) ^ (m + 1 : ℤ))⁻¹ * (b : ℝ) :=
              mul_lt_mul_of_pos_left h2 (inv_pos.mpr hpos_mul)
            _ = (b : ℝ) ^ (-(m : ℤ)) := by
              rw [zpow_neg, zpow_add₀ hb_pos.ne', zpow_one, mul_inv, mul_assoc,
                inv_mul_cancel₀ hb_pos.ne', mul_one]
    rw [hpre_scale, Real.volume_preimage_mul_left hpow_ne]
    congr 1
    rw [abs_inv, abs_of_pos (zpow_pos hb_pos _),
      show (m + 1 : ℤ) = ((m + 1 : ℕ) : ℤ) from rfl, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    norm_cast
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
  have hs1 : HasSum (fun m : ℕ ↦ ((b : ℝ)⁻¹) ^ (m + 1)) ((b : ℝ)⁻¹ * (1 - (b : ℝ)⁻¹)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_lt_one (by positivity) hinv_lt).mul_left _
  have hgeom_real : ∑' m : ℕ, ((b : ℝ)⁻¹) ^ (m + 1) = ((b - 1 : ℕ) : ℝ)⁻¹ := by
    rw [hs1.tsum_eq]
    have hsub : (1 - (b : ℝ)⁻¹) = ((b - 1 : ℕ) : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub hb.le, Nat.cast_one]
      field_simp [hb_pos.ne']
    rw [hsub, inv_div]
    field_simp [hb_pos.ne']
  have htsum_eq : ∑' m : ℕ, ((b : ℝ≥0∞) ^ (m + 1))⁻¹ = ((b - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hcast : ∀ m : ℕ, ((b : ℝ≥0∞) ^ (m + 1))⁻¹ = ENNReal.ofReal (((b : ℝ)⁻¹) ^ (m + 1)) :=
      fun m ↦ by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hb_pos,
          ENNReal.inv_pow, ENNReal.ofReal_natCast]
    simp_rw [hcast]
    have hsum_r : Summable (fun m : ℕ ↦ ((b : ℝ)⁻¹) ^ (m + 1)) := hs1.summable
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r, hgeom_real,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.sub_pos_of_lt hb), ENNReal.ofReal_natCast]
  exact htsum_eq

/-- Under normalized Lebesgue measure on `[1, b)`, the probability of `IsEvilAt b n` equals
the canonical digit-sequence measure `evilDigitMeasure b hb {ω | HasPartialSum (fun i ↦ ω i) n}`. -/
theorem normLebIco1_isEvilAt {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    normLebIco1 b {x : ℝ | IsEvilAt b n x} =
      evilDigitMeasure b hb {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} := by
  rw [← map_significantDigits_normLebIco1 hb,
    Measure.map_apply (measurable_significantDigits hb) (measurableSet_hasPartialSum b n)]
  rfl

/-- Under Lebesgue measure on `[0, 1)`, the measure of `{x ∈ [0, 1) | IsEvilAt b n x}` equals
`evilDigitMeasure b hb {ω | HasPartialSum (fun i ↦ ω i) n}`. -/
theorem volume_Ico_isEvilAt {b : ℕ} [NeZero b] (hb : 1 < b) (n : ℕ) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAt b n x} =
      evilDigitMeasure b hb {ω : ℕ → Fin b | HasPartialSum (fun i ↦ (ω i : ℕ)) n} := by
  have h1 : volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAt b n x} =
      normLebIco01 {x : ℝ | IsEvilAt b n x} := by
    rw [normLebIco01_def, Measure.restrict_apply (measurableSet_isEvilAt hb n)]
    congr 1; ext x; simp [and_comm]
  rw [h1, ← map_significantDigits_volume_Ico hb,
    Measure.map_apply (measurable_significantDigits hb) (measurableSet_hasPartialSum b n)]
  rfl

/-- Under normalized Lebesgue measure on `[1, b)`, the probability of first hitting `n` at index
`k` equals `evilDigitMeasure b hb {ω | IsFirstHitAt (fun i ↦ ω i) n k}`. -/
theorem normLebIco1_isEvilAtLoc {b : ℕ} [NeZero b] (hb : 1 < b) (n k : ℕ) :
    normLebIco1 b {x : ℝ | IsEvilAtLoc b n x k} =
      evilDigitMeasure b hb {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} := by
  rw [← map_significantDigits_normLebIco1 hb,
    Measure.map_apply (measurable_significantDigits hb) (measurableSet_isFirstHitAt b n k)]
  rfl

/-- Under Lebesgue measure on `[0, 1)`, the measure of `{x ∈ [0, 1) | IsEvilAtLoc b n x k}`
equals `evilDigitMeasure b hb {ω | IsFirstHitAt (fun i ↦ ω i) n k}`. -/
theorem volume_Ico_isEvilAtLoc {b : ℕ} [NeZero b] (hb : 1 < b) (n k : ℕ) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAtLoc b n x k} =
      evilDigitMeasure b hb {ω : ℕ → Fin b | IsFirstHitAt (fun i ↦ (ω i : ℕ)) n k} := by
  have h1 : volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvilAtLoc b n x k} =
      normLebIco01 {x : ℝ | IsEvilAtLoc b n x k} := by
    rw [normLebIco01_def, Measure.restrict_apply (measurableSet_isEvilAtLoc hb n k)]
    congr 1; ext x; simp [and_comm]
  rw [h1, ← map_significantDigits_volume_Ico hb,
    Measure.map_apply (measurable_significantDigits hb) (measurableSet_isFirstHitAt b n k)]
  rfl

end MeasureEquivalence

/-! ### Golden Ratio Theorems -/

section GoldenRatio

private def phiPrefixK : ℕ :=
  6180339887498948482045868343656381177203091798 * 10 ^ 100 +
    5762862135448622705260462818902449707207204189391 * 10 ^ 50 +
    13748475408807538689175212663386222353693179318006

private lemma phiPrefixK_lt : phiPrefixK < 10 ^ 146 := by
  norm_num [phiPrefixK]

private lemma phiPrefixK_sq_lower :
    (2 * phiPrefixK + 10 ^ 146) ^ 2 ≤ 5 * (10 ^ 146) ^ 2 := by
  norm_num [phiPrefixK]

private lemma phiPrefixK_sq_upper :
    5 * (10 ^ 146) ^ 2 < (2 * (phiPrefixK + 1) + 10 ^ 146) ^ 2 := by
  norm_num [phiPrefixK]

private def digitSumAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => m % 10 + digitSumAux n (m / 10)

private lemma digitSumAux_add (n k a b : ℕ) (hb : b < 10 ^ k) :
    digitSumAux (n + k) (a * 10 ^ k + b) = digitSumAux n a + digitSumAux k b := by
  induction k generalizing b with
  | zero =>
    simp at hb
    simp [hb, digitSumAux]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, digitSumAux, digitSumAux]
    have hpow : 10 ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
    have hmod : (a * 10 ^ (k + 1) + b) % 10 = b % 10 := by
      rw [hpow, ← mul_assoc, mul_comm (a * 10 ^ k) 10, Nat.mul_add_mod]
    have hdiv : (a * 10 ^ (k + 1) + b) / 10 = a * 10 ^ k + b / 10 := by
      rw [hpow, ← mul_assoc, mul_comm (a * 10 ^ k) 10, Nat.mul_add_div (by norm_num)]
    have hlt : b / 10 < 10 ^ k :=
      (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by rw [← hpow]; exact hb)
    rw [hmod, hdiv, ih (b / 10) hlt]
    omega

private lemma digitSumAux_eq_sum (n m : ℕ) :
    digitSumAux n m = ∑ k ∈ Finset.range n, (m / 10 ^ (n - 1 - k)) % 10 := by
  induction n generalizing m with
  | zero => simp [digitSumAux]
  | succ n ih =>
    rw [digitSumAux, ih (m / 10), Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, Nat.div_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ, mul_comm (10 ^ (n - 1 - k)) 10,
      Nat.div_div_eq_div_mul]

private lemma phiPrefixK_digit_sum :
    (∑ k ∈ Finset.range 146, (phiPrefixK / 10 ^ (145 - k)) % 10) = 666 := by
  rw [← digitSumAux_eq_sum]
  have h1 : phiPrefixK =
      6180339887498948482045868343656381177203091798 * 10 ^ 100 +
        (5762862135448622705260462818902449707207204189391 * 10 ^ 50 +
          13748475408807538689175212663386222353693179318006) := by
    simp [phiPrefixK]
  rw [h1, show (146 : ℕ) = 46 + 100 from rfl, digitSumAux_add 46 100 _ _ (by norm_num),
    show (100 : ℕ) = 50 + 50 from rfl, digitSumAux_add 50 50 _ _ (by norm_num)]
  have s1 : digitSumAux 46 6180339887498948482045868343656381177203091798 = 233 := by decide
  have s2 : digitSumAux 50 5762862135448622705260462818902449707207204189391 = 208 := by decide
  have s3 : digitSumAux 50 13748475408807538689175212663386222353693179318006 = 225 := by decide
  rw [s1, s2, s3]

private lemma phiPrefixK_last_digit_pos : 0 < (phiPrefixK / 10 ^ (145 - 145)) % 10 := by
  norm_num [phiPrefixK]

private lemma goldenRatio_sub_one_mem_Ico :
    Real.goldenRatio - 1 ∈ Set.Ico ((10 : ℝ)⁻¹) 1 := by
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  constructor <;> linarith [show (10 : ℝ)⁻¹ ≤ Real.goldenRatio - 1 by
    have hgr : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    rw [hgr]
    have hsq : (6 / 5 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith]

private lemma goldenRatio_mem_Ico : Real.goldenRatio ∈ Set.Ico (1 : ℝ) 10 := by
  have h1 := Real.one_lt_goldenRatio
  have h2 := Real.goldenRatio_lt_two
  constructor <;> linarith

private lemma goldenRatio_sub_one_bounds :
    ((0 : ℤ) : ℝ) + (phiPrefixK : ℝ) / (10 : ℝ) ^ (145 + 1) ≤ Real.goldenRatio - 1 ∧
      Real.goldenRatio - 1 < ((0 : ℤ) : ℝ) + ((phiPrefixK + 1 : ℕ) : ℝ) / (10 : ℝ) ^ (145 + 1) := by
  have hgr : Real.goldenRatio - 1 = (Real.sqrt 5 - 1) / 2 := by
    have h : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
    linarith
  rw [hgr]
  have hloN : ((2 * phiPrefixK + 10 ^ 146 : ℕ) : ℝ) ≤ Real.sqrt 5 * (10 : ℝ) ^ 146 := by
    have hle : ((2 * phiPrefixK + 10 ^ 146 : ℕ) : ℝ) ^ 2 ≤ (5 : ℝ) * ((10 : ℝ) ^ 146) ^ 2 := by
      exact_mod_cast phiPrefixK_sq_lower
    have hsq : ((2 * phiPrefixK + 10 ^ 146 : ℕ) : ℝ) ≤ Real.sqrt ((5 : ℝ) * ((10 : ℝ) ^ 146) ^ 2) :=
      Real.le_sqrt_of_sq_le hle
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at hsq
    exact hsq
  have hhiN : Real.sqrt 5 * (10 : ℝ) ^ 146 < ((2 * (phiPrefixK + 1) + 10 ^ 146 : ℕ) : ℝ) := by
    have hlt : (5 : ℝ) * ((10 : ℝ) ^ 146) ^ 2 <
        ((2 * (phiPrefixK + 1) + 10 ^ 146 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast phiPrefixK_sq_upper
    have hsq : Real.sqrt ((5 : ℝ) * ((10 : ℝ) ^ 146) ^ 2) <
        ((2 * (phiPrefixK + 1) + 10 ^ 146 : ℕ) : ℝ) :=
      Real.sqrt_lt' (by positivity) |>.mpr hlt
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at hsq
    exact hsq
  push_cast at hloN hhiN
  have hP : (0 : ℝ) < (10 : ℝ) ^ 146 := by positivity
  constructor
  · rw [Int.cast_zero, zero_add, show (145 + 1 : ℕ) = 146 from rfl, div_le_iff₀ hP]
    linarith
  · rw [Int.cast_zero, zero_add, show (145 + 1 : ℕ) = 146 from rfl, lt_div_iff₀ hP]
    push_cast
    linarith

private lemma goldenRatio_bounds :
    ((1 : ℤ) : ℝ) + (phiPrefixK : ℝ) / (10 : ℝ) ^ (145 + 1) ≤ Real.goldenRatio ∧
      Real.goldenRatio < ((1 : ℤ) : ℝ) + ((phiPrefixK + 1 : ℕ) : ℝ) / (10 : ℝ) ^ (145 + 1) := by
  have hb := goldenRatio_sub_one_bounds
  push_cast at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

private lemma digits_fract_goldenRatio_le {k : ℕ} (hk : k ≤ 145) :
    (Real.digits (Int.fract Real.goldenRatio) 10 k : ℕ) = (phiPrefixK / 10 ^ (145 - k)) % 10 := by
  have h := Real.digits_fract_eq_of_bounds_le (b := 10) hk phiPrefixK_lt
    goldenRatio_bounds.1 goldenRatio_bounds.2
  rw [h, Fin.val_ofNat]

private lemma digits_fract_goldenRatio_sub_one_le {k : ℕ} (hk : k ≤ 145) :
    (Real.digits (Int.fract (Real.goldenRatio - 1)) 10 k : ℕ) =
      (phiPrefixK / 10 ^ (145 - k)) % 10 := by
  have h := Real.digits_fract_eq_of_bounds_le (b := 10) hk phiPrefixK_lt
    goldenRatio_sub_one_bounds.1 goldenRatio_sub_one_bounds.2
  rw [h, Fin.val_ofNat]

/-- Under Hodes' original definition, the golden ratio `(1 + √5) / 2` has evil location `146`
(the sum of its first `146` fractional decimal digits equals `666`, for the first time). -/
theorem isHodesEvilAtLoc_goldenRatio : IsHodesEvilAtLoc 666 Real.goldenRatio 146 := by
  rw [isHodesEvilAtLoc_iff, show (146 : ℕ) = 145 + 1 from rfl,
    isFirstHitAt_succ_iff]
  have hpos : 0 < Real.goldenRatio := lt_trans zero_lt_one Real.one_lt_goldenRatio
  have hsum : (∑ k ∈ Finset.range 146, (fracDigits 10 Real.goldenRatio k : ℕ)) = 666 := by
    calc
      ∑ k ∈ Finset.range 146, (fracDigits 10 Real.goldenRatio k : ℕ)
        = ∑ k ∈ Finset.range 146, (Real.digits (Int.fract Real.goldenRatio) 10 k : ℕ) := by
          simp_rw [fracDigits_of_nonneg 10 hpos.le]
      _ = ∑ k ∈ Finset.range 146, (phiPrefixK / 10 ^ (145 - k)) % 10 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact digits_fract_goldenRatio_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = 666 := phiPrefixK_digit_sum
  refine ⟨by rw [digitPartialSum_def]; exact hsum, ?_⟩
  rw [fracDigits_of_nonneg 10 hpos.le, digits_fract_goldenRatio_le le_rfl]
  exact phiPrefixK_last_digit_pos

/-- Under Hodes' original definition, the golden ratio `(1 + √5) / 2` is evil. -/
theorem isHodesEvil_goldenRatio : IsHodesEvil Real.goldenRatio := by
  rw [isHodesEvil_iff, isHodesEvilAt_iff, hasPartialSum_iff_exists_isFirstHitAt]
  exact ⟨146, isHodesEvilAtLoc_goldenRatio⟩

/-- Under Zeilberger's base-`10` definition (stripping the decimal point), the golden ratio
`φ = (1 + √5) / 2` is **not** `666`-evil: its significant partial sums skip from `661` (at `146`
digits) to `667` (at `147` digits). -/
theorem not_isEvil_goldenRatio : ¬ IsEvil 10 Real.goldenRatio := by
  rw [isEvil_iff, isEvilAt_iff, hasPartialSum_iff]
  rintro ⟨k, hk⟩
  have hico := significantDigits_Ico_one (b := 10) (by decide) goldenRatio_mem_Ico
  have hfl : ⌊Real.goldenRatio⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith [Real.one_lt_goldenRatio])]
    refine ⟨by norm_num; exact Real.one_lt_goldenRatio.le, ?_⟩
    norm_num
    exact Real.goldenRatio_lt_two
  have hsig0 : (significantDigits 10 Real.goldenRatio 0 : ℕ) = 1 := by
    rw [hico.1, hfl]
  have hsig_succ : ∀ i ≤ 145,
      (significantDigits 10 Real.goldenRatio (i + 1) : ℕ) =
        (phiPrefixK / 10 ^ (145 - i)) % 10 := fun i hi ↦ by
    rw [hico.2 i, ← digits_fract_goldenRatio_le hi]
  have hsum146 : digitPartialSum (fun i ↦ (significantDigits 10 Real.goldenRatio i : ℕ)) 146 =
      661 := by
    have hrange145 : (∑ i ∈ Finset.range 145,
        (significantDigits 10 Real.goldenRatio (i + 1) : ℕ)) = 660 := by
      have htot := phiPrefixK_digit_sum
      rw [Finset.sum_range_succ] at htot
      have hlast : (phiPrefixK / 10 ^ (145 - 145)) % 10 = 6 := by norm_num [phiPrefixK]
      have heq : (∑ i ∈ Finset.range 145, (significantDigits 10 Real.goldenRatio (i + 1) : ℕ)) =
          ∑ i ∈ Finset.range 145, (phiPrefixK / 10 ^ (145 - i)) % 10 :=
        Finset.sum_congr rfl fun i hi ↦ hsig_succ i (by
          have := Finset.mem_range.mp hi; omega)
      rw [heq]
      omega
    rw [digitPartialSum_def, Finset.sum_range_succ', hsig0, hrange145]
  have hsum147 : digitPartialSum (fun i ↦ (significantDigits 10 Real.goldenRatio i : ℕ)) 147 =
      667 := by
    rw [show (147 : ℕ) = 146 + 1 from rfl, digitPartialSum_succ, hsum146, hsig_succ 145 le_rfl]
    have hlast : (phiPrefixK / 10 ^ (145 - 145)) % 10 = 6 := by norm_num [phiPrefixK]
    omega
  rcases le_or_gt k 146 with hle | hgt
  · have hmono := digitPartialSum_mono
      (fun i ↦ (significantDigits 10 Real.goldenRatio i : ℕ)) hle
    omega
  · have h147 : 147 ≤ k := hgt
    have hmono := digitPartialSum_mono
      (fun i ↦ (significantDigits 10 Real.goldenRatio i : ℕ)) h147
    omega

/-- Under Zeilberger's base-`10` definition, `φ - 1 = (√5 - 1) / 2` has evil location `146`. -/
theorem isEvilAtLoc_goldenRatio_sub_one : IsEvilAtLoc 10 666 (Real.goldenRatio - 1) 146 := by
  rw [isEvilAtLoc_iff, show (146 : ℕ) = 145 + 1 from rfl,
    isFirstHitAt_succ_iff]
  have hmem := goldenRatio_sub_one_mem_Ico
  have h01 : Real.goldenRatio - 1 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by linarith [Real.one_lt_goldenRatio], hmem.2⟩
  have hsig_eq : significantDigits 10 (Real.goldenRatio - 1) =
      Real.digits (Int.fract (Real.goldenRatio - 1)) 10 := by
    rw [significantDigits_of_mem_Ico_inv (by decide) hmem, Int.fract_eq_self.mpr h01]
  have hsum : (∑ k ∈ Finset.range 146,
      (significantDigits 10 (Real.goldenRatio - 1) k : ℕ)) = 666 := by
    rw [hsig_eq]
    calc
      ∑ k ∈ Finset.range 146, (Real.digits (Int.fract (Real.goldenRatio - 1)) 10 k : ℕ)
        = ∑ k ∈ Finset.range 146, (phiPrefixK / 10 ^ (145 - k)) % 10 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact digits_fract_goldenRatio_sub_one_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = 666 := phiPrefixK_digit_sum
  refine ⟨by rw [digitPartialSum_def]; exact hsum, ?_⟩
  rw [hsig_eq, digits_fract_goldenRatio_sub_one_le le_rfl]
  exact phiPrefixK_last_digit_pos

/-- Under Zeilberger's base-`10` definition, `φ - 1 = (√5 - 1) / 2` is `666`-evil. -/
theorem isEvil_goldenRatio_sub_one : IsEvil 10 (Real.goldenRatio - 1) := by
  rw [isEvil_iff, isEvilAt_iff, hasPartialSum_iff_exists_isFirstHitAt]
  exact ⟨146, isEvilAtLoc_goldenRatio_sub_one⟩

end GoldenRatio

end Papers.arxiv_2510_03940

