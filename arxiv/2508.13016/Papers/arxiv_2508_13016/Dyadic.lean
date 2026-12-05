module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.General

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic Geometric Sequences and Single-Term Extensions

This module formalizes the first part of Section 4 of Jacek Marchwicki and Błażej Żmija's
*Bounded ranges of cardinal functions* (`arXiv:2508.13016`, lines 392–452), inside
`namespace Papers.arxiv_2508_13016`:

1. **The dyadic geometric sequence**: `dyadicSeq` (`n ↦ 1 / 2 ^ (n + 1)`), its positivity,
   monotonicity, summability, total sum `1`, tail sums `1 / 2 ^ (n + 1)`, achievement set
   `[0, 1]`, and interval-filling property (`isIntervalFilling_dyadicSeq`).
2. **Cardinal function of `dyadicSeq` (Lemma `lematdodwojkowych`)**: exact multiplicity `2` on
   dyadic rationals in `(0, 1)` and `1` at `{0, 1}` and non-dyadic points in `(0, 1)`, giving
   `cardinalRange dyadicSeq = {1, 2}` and `{1, 2} ∈ I1Class`.
3. **Prepending one dyadic term (Theorem `dwojkowowymierna`)**: piecewise evaluation of
   `cardinalFun (consSeq a dyadicSeq)` for `a ∈ (0, 1)` dyadic, proving
   `cardinalRange (consSeq a dyadicSeq) = {1, 2, 3, 4}` and `{1, 2, 3, 4} ∈ I1Class`.
4. **Prepending one non-dyadic term (Theorem `niedwojkowowymierna`)**: piecewise evaluation of
   `cardinalFun (consSeq a dyadicSeq)` for `a ∈ (0, 1)` non-dyadic, proving
   `cardinalRange (consSeq a dyadicSeq) = {1, 2, 3}` and `{1, 2, 3} ∈ I1Class`.

## Main declarations

- `Papers.arxiv_2508_13016.dyadicSeq`
- `Papers.arxiv_2508_13016.isIntervalFilling_dyadicSeq`
- `Papers.arxiv_2508_13016.achievementSet_dyadicSeq`
- `Papers.arxiv_2508_13016.cardinalFun_dyadicSeq_of_dyadic`
- `Papers.arxiv_2508_13016.cardinalFun_dyadicSeq_of_not_dyadic`
- `Papers.arxiv_2508_13016.cardinalFun_dyadicSeq_eq_two_iff`
- `Papers.arxiv_2508_13016.cardinalFun_dyadicSeq_eq_one_iff`
- `Papers.arxiv_2508_13016.cardinalRange_dyadicSeq`
- `Papers.arxiv_2508_13016.one_two_mem_I1Class`
- `Papers.arxiv_2508_13016.isSingleInterval_consSeq_dyadicSeq`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_dyadicSeq_of_dyadic`
- `Papers.arxiv_2508_13016.one_two_three_four_mem_I1Class`
- `Papers.arxiv_2508_13016.cardinalRange_consSeq_dyadicSeq_of_not_dyadic`
- `Papers.arxiv_2508_13016.one_two_three_mem_I1Class`

## Source correspondence

- `arXiv:2508.13016`, Section 4 (`lematdodwojkowych`, `dwojkowowymierna`,
  `niedwojkowowymierna`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Auxiliary arithmetic for dyadic rationals -/

/-- Dividing a dyadic real number by `2` preserves dyadicity. -/
theorem isDyadicReal_div_two {a : ℝ} (ha : isDyadicReal a) : isDyadicReal (a / 2) := by
  rw [isDyadicReal_def] at ha ⊢
  obtain ⟨k, m, rfl⟩ := ha
  refine ⟨k + 1, m, ?_⟩
  rw [pow_succ]
  ring

/-- Multiplying a dyadic real number by `2` preserves dyadicity. -/
theorem isDyadicReal_mul_two {a : ℝ} (ha : isDyadicReal a) : isDyadicReal (2 * a) := by
  have h := isDyadicReal_add ha ha
  rwa [← two_mul] at h

@[simp]
theorem isDyadicReal_div_two_iff {a : ℝ} : isDyadicReal (a / 2) ↔ isDyadicReal a :=
  ⟨fun h ↦ by
    have h2 := isDyadicReal_mul_two h
    rwa [mul_div_cancel₀ a two_ne_zero] at h2,
   isDyadicReal_div_two⟩

@[simp]
theorem isDyadicReal_mul_two_iff {a : ℝ} : isDyadicReal (2 * a) ↔ isDyadicReal a :=
  ⟨fun h ↦ by
    have h2 := isDyadicReal_div_two h
    rwa [mul_div_cancel_left₀ a two_ne_zero] at h2,
   isDyadicReal_mul_two⟩

/-- `1 / 3` is not a dyadic real number. -/
theorem not_isDyadicReal_one_third : ¬ isDyadicReal (1 / 3) := by
  have hmod : ∀ k : ℕ, (2 : ℤ) ^ k % 3 = 1 ∨ (2 : ℤ) ^ k % 3 = 2 := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h1 | h2 <;> omega
  rw [isDyadicReal_def]
  rintro ⟨k, m, h⟩
  have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hreal : (2 : ℝ) ^ k = 3 * (m : ℝ) := by
    field_simp at h
    linarith
  have hint : (2 : ℤ) ^ k = 3 * m := by exact_mod_cast hreal
  rcases hmod k with h1 | h2 <;> omega

/-! ### The dyadic geometric sequence `(1 / 2 ^ (n + 1))_{n : ℕ}` -/

/-- The standard dyadic geometric sequence `n ↦ 1 / 2 ^ (n + 1)`. -/
noncomputable def dyadicSeq : ℕ → ℝ :=
  fun n ↦ 1 / (2 : ℝ) ^ (n + 1)

/-- Unapplied definitional equality for `dyadicSeq`. -/
theorem dyadicSeq_def : dyadicSeq = fun n ↦ 1 / (2 : ℝ) ^ (n + 1) := by
  rfl

@[simp]
theorem dyadicSeq_apply (n : ℕ) : dyadicSeq n = 1 / (2 : ℝ) ^ (n + 1) := by
  rfl

/-- Every term of `dyadicSeq` is strictly positive. -/
theorem dyadicSeq_pos (n : ℕ) : 0 < dyadicSeq n := by
  rw [dyadicSeq_apply]
  positivity

/-- Every term of `dyadicSeq` is nonnegative. -/
theorem dyadicSeq_nonneg (n : ℕ) : 0 ≤ dyadicSeq n :=
  (dyadicSeq_pos n).le

/-- Every term of `dyadicSeq` is nonzero. -/
theorem dyadicSeq_ne_zero (n : ℕ) : dyadicSeq n ≠ 0 :=
  (dyadicSeq_pos n).ne'

/-- `dyadicSeq` is nonincreasing. -/
theorem dyadicSeq_antitone : Antitone dyadicSeq := by
  intro m n hmn
  simp only [dyadicSeq_apply]
  gcongr
  norm_num

/-- `dyadicSeq` is summable. -/
theorem summable_dyadicSeq : Summable dyadicSeq := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine (hs.mul_left (1 / 2)).congr fun n ↦ ?_
  rw [dyadicSeq_apply, one_div_pow, pow_succ']
  ring

/-- `dyadicSeq` satisfies the standing positivity, monotonicity, and summability convention. -/
theorem isPositiveAntitone_dyadicSeq : IsPositiveAntitone dyadicSeq :=
  isPositiveAntitone_iff.mpr ⟨dyadicSeq_pos, dyadicSeq_antitone, summable_dyadicSeq⟩

/-- The sum of `dyadicSeq` is `1`. -/
theorem tsum_dyadicSeq : ∑' n, dyadicSeq n = 1 := by
  have heq : dyadicSeq = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n
    rw [dyadicSeq_apply, one_div_pow, pow_succ']
    ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Each remainder `tailSum dyadicSeq n` equals `1 / 2 ^ (n + 1)` (`= dyadicSeq n`). -/
theorem tailSum_dyadicSeq (n : ℕ) : tailSum dyadicSeq n = 1 / (2 : ℝ) ^ (n + 1) := by
  rw [tailSum_def]
  have heq : (fun k ↦ dyadicSeq (n + k + 1)) =
      fun k ↦ (1 / (2 : ℝ) ^ (n + 1)) * dyadicSeq k := by
    ext k
    simp only [dyadicSeq_apply]
    rw [show n + k + 1 + 1 = (n + 1) + (k + 1) by omega, pow_add]
    ring
  rw [heq, tsum_mul_left, tsum_dyadicSeq, mul_one]

private lemma sum_range_dyadicSeq (k : ℕ) :
    ∑ i ∈ Finset.range k, dyadicSeq i = 1 - 1 / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dyadicSeq_apply, pow_succ]
    ring

/-! ### Binary series expansion helpers on `ℕ → Bool` -/

private noncomputable def binSum (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if b n then dyadicSeq n else 0

private lemma summable_binSum_terms (b : ℕ → Bool) :
    Summable (fun n : ℕ ↦ if b n then dyadicSeq n else 0) :=
  summable_dyadicSeq.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> [exact dyadicSeq_nonneg n; exact le_rfl])
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact dyadicSeq_nonneg n])

private def dyadicIdxEquiv : {n : ℕ // dyadicSeq n ≠ 0} ≃ ℕ :=
  ⟨Subtype.val, fun n ↦ ⟨n, dyadicSeq_ne_zero n⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩

private def dyadicBoolEquiv : ({n : ℕ // dyadicSeq n ≠ 0} → Bool) ≃ (ℕ → Bool) :=
  ⟨fun ε n ↦ ε ⟨n, dyadicSeq_ne_zero n⟩, fun b i ↦ b i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma subsum_dyadicSeq_eq_binSum (ε : {n : ℕ // dyadicSeq n ≠ 0} → Bool) :
    subsum dyadicSeq ε = binSum (dyadicBoolEquiv ε) := by
  rw [subsum_def, ← dyadicIdxEquiv.symm.tsum_eq]
  rfl

private lemma mem_achievementSet_dyadicSeq_iff_binSum {t : ℝ} :
    t ∈ achievementSet dyadicSeq ↔ ∃ b : ℕ → Bool, binSum b = t := by
  rw [mem_achievementSet_iff]
  constructor
  · rintro ⟨ε, rfl⟩
    exact ⟨dyadicBoolEquiv ε, (subsum_dyadicSeq_eq_binSum ε).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨dyadicBoolEquiv.symm b, ?_⟩
    rw [subsum_dyadicSeq_eq_binSum, Equiv.apply_symm_apply]

private lemma cardinalFun_dyadicSeq_eq_mk_binSum (t : ℝ) :
    cardinalFun dyadicSeq t = Cardinal.mk {b : ℕ → Bool // binSum b = t} := by
  rw [cardinalFun_def]
  refine Cardinal.mk_congr
    { toFun := fun ⟨ε, hε⟩ ↦ ⟨dyadicBoolEquiv ε, by rwa [← subsum_dyadicSeq_eq_binSum]⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨dyadicBoolEquiv.symm b, by
        rw [subsum_dyadicSeq_eq_binSum, Equiv.apply_symm_apply, hb]⟩
      left_inv := fun ⟨ε, _⟩ ↦ by ext1; exact dyadicBoolEquiv.symm_apply_apply ε
      right_inv := fun ⟨b, _⟩ ↦ by ext1; exact dyadicBoolEquiv.apply_symm_apply b }

private lemma binSum_false : binSum (fun _ ↦ false) = 0 := by
  simp [binSum]

private lemma binSum_true : binSum (fun _ ↦ true) = 1 := by
  rw [binSum]
  simp only [↓reduceIte]
  exact tsum_dyadicSeq

private lemma binSum_nonneg (b : ℕ → Bool) : 0 ≤ binSum b :=
  tsum_nonneg fun n ↦ by split_ifs <;> [exact dyadicSeq_nonneg n; exact le_rfl]

private lemma binSum_le_one (b : ℕ → Bool) : binSum b ≤ 1 := by
  rw [← tsum_dyadicSeq]
  exact (summable_binSum_terms b).tsum_le_tsum
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact dyadicSeq_nonneg n]) summable_dyadicSeq

private lemma binSum_add_neg (b : ℕ → Bool) :
    binSum b + binSum (fun n ↦ !(b n)) = 1 := by
  rw [binSum, binSum, ← (summable_binSum_terms b).tsum_add (summable_binSum_terms _)]
  have hfun : (fun n : ℕ ↦ (if b n then dyadicSeq n else 0) +
      (if !(b n) then dyadicSeq n else 0)) = dyadicSeq := by
    ext n
    cases b n <;> simp
  rw [hfun, tsum_dyadicSeq]

private lemma binSum_eq_zero_iff {b : ℕ → Bool} :
    binSum b = 0 ↔ b = fun _ ↦ false := by
  constructor
  · intro h0
    ext n
    by_contra hn
    have hbn : b n = true := by cases h : b n <;> simp_all
    have hle := (summable_binSum_terms b).le_tsum n fun k _ ↦ by
      split_ifs <;> [exact dyadicSeq_nonneg k; exact le_rfl]
    simp only [hbn, ↓reduceIte] at hle
    rw [binSum] at h0
    linarith [dyadicSeq_pos n]
  · rintro rfl
    exact binSum_false

private lemma binSum_eq_one_iff {b : ℕ → Bool} :
    binSum b = 1 ↔ b = fun _ ↦ true := by
  constructor
  · intro h1
    have hneg : binSum (fun n ↦ !(b n)) = 0 := by linarith [binSum_add_neg b]
    have hfn := congrFun (binSum_eq_zero_iff.mp hneg)
    ext n
    have hn := hfn n
    cases h : b n <;> simp_all
  · rintro rfl
    exact binSum_true

private lemma binSum_split (b : ℕ → Bool) (k : ℕ) :
    binSum b = (∑ i ∈ Finset.range k, if b i then dyadicSeq i else 0) +
      (1 / (2 : ℝ) ^ k) * binSum (fun n ↦ b (n + k)) := by
  rw [binSum, ← (summable_binSum_terms b).sum_add_tsum_nat_add k]
  congr 1
  rw [binSum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases h : b (n + k)
  · simp only [h, ↓reduceIte, dyadicSeq_apply]
    rw [show n + k + 1 = k + (n + 1) by omega, pow_add]
    ring
  · simp [h]

private def consBool (head : Bool) (tail : ℕ → Bool) : ℕ → Bool
  | 0 => head
  | n + 1 => tail n

private lemma consBool_injective_right (head : Bool) :
    Function.Injective (consBool head) := by
  intro c₁ c₂ h
  ext n
  exact congrFun h (n + 1)

private lemma binSum_consBool (head : Bool) (tail : ℕ → Bool) :
    binSum (consBool head tail) = (if head then (1 / 2 : ℝ) else 0) + (1 / 2) * binSum tail := by
  rw [binSum_split (consBool head tail) 1, Finset.sum_range_one]
  simp only [consBool, dyadicSeq_apply, zero_add, pow_one]

private noncomputable def greedyRem (t : ℝ) : ℕ → ℝ
  | 0 => t
  | n + 1 => if 1 / 2 ≤ greedyRem t n then 2 * greedyRem t n - 1 else 2 * greedyRem t n

private noncomputable def greedyBits (t : ℝ) (n : ℕ) : Bool :=
  decide (1 / 2 ≤ greedyRem t n)

private lemma greedyRem_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : ℕ) :
    greedyRem t k ∈ Set.Icc 0 1 := by
  induction k with
  | zero => exact ht
  | succ n ih =>
    simp only [greedyRem]
    split_ifs with h
    · exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
    · exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma greedyRem_prefix_sum (t : ℝ) (k : ℕ) :
    t = (∑ i ∈ Finset.range k, if greedyBits t i then dyadicSeq i else 0) +
      greedyRem t k / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [greedyRem]
  | succ n ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    simp only [greedyBits, greedyRem, dyadicSeq_apply, pow_succ, decide_eq_true_eq]
    split_ifs with h <;> ring

private lemma binSum_greedyBits {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    binSum (greedyBits t) = t := by
  have hbound : ∀ k : ℕ, |binSum (greedyBits t) - t| ≤ 1 / (2 : ℝ) ^ k := by
    intro k
    have h1 := binSum_split (greedyBits t) k
    have h2 := greedyRem_prefix_sum t k
    have hr := greedyRem_mem_Icc ht k
    have hb0 := binSum_nonneg (fun n ↦ greedyBits t (n + k))
    have hb1 := binSum_le_one (fun n ↦ greedyBits t (n + k))
    have hdiff : binSum (greedyBits t) - t =
        (binSum (fun n ↦ greedyBits t (n + k)) - greedyRem t k) / (2 : ℝ) ^ k := by
      have : (1 / (2 : ℝ) ^ k) * binSum (fun n ↦ greedyBits t (n + k)) -
          greedyRem t k / (2 : ℝ) ^ k =
          (binSum (fun n ↦ greedyBits t (n + k)) - greedyRem t k) / (2 : ℝ) ^ k := by ring
      linarith
    have habs_num : |binSum (fun n ↦ greedyBits t (n + k)) - greedyRem t k| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hr.2, hb0], by linarith [hr.1, hb1]⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [hdiff, abs_div, abs_of_pos h2pos]
    gcongr
  by_contra hne
  have hpos : 0 < |binSum (greedyBits t) - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hk' : 1 / (2 : ℝ) ^ k < |binSum (greedyBits t) - t| := by simpa using hk
  linarith [hbound k]

/-- The achievement set of `dyadicSeq` is `[0, 1]`. -/
theorem achievementSet_dyadicSeq : achievementSet dyadicSeq = Set.Icc 0 1 := by
  refine subset_antisymm ?_ fun t ht ↦
    mem_achievementSet_dyadicSeq_iff_binSum.mpr ⟨greedyBits t, binSum_greedyBits ht⟩
  have hsub := achievementSet_subset_Icc dyadicSeq_nonneg summable_dyadicSeq
  rwa [tsum_dyadicSeq] at hsub

/-- `dyadicSeq` is an interval-filling sequence. -/
theorem isIntervalFilling_dyadicSeq : IsIntervalFilling dyadicSeq := by
  rw [isIntervalFilling_iff, achievementSet_dyadicSeq]
  exact ⟨isPositiveAntitone_dyadicSeq, isSingleInterval_Icc_zero zero_lt_one⟩

/-! ### Multiplicity of binary expansions (Lemma `lematdodwojkowych`) -/

private lemma isDyadicReal_sum_dyadicSeq_prefix (b : ℕ → Bool) (k : ℕ) :
    isDyadicReal (∑ i ∈ Finset.range k, if b i then dyadicSeq i else 0) := by
  induction k with
  | zero => simpa using isDyadicReal_zero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine isDyadicReal_add ih ?_
    by_cases h : b n
    · simp only [h, ↓reduceIte, dyadicSeq_apply]
      exact isDyadicReal_inv_two_pow (n + 1)
    · simp [h, isDyadicReal_zero]

private lemma binSum_eq_disagree {b₁ b₂ : ℕ → Bool} (heq : binSum b₁ = binSum b₂)
    {k : ℕ} (hprev : ∀ i < k, b₁ i = b₂ i) (h1 : b₁ k = true) (h2 : b₂ k = false) :
    (∀ n ≥ k + 1, b₁ n = false) ∧ (∀ n ≥ k + 1, b₂ n = true) ∧
      binSum b₁ ∈ Set.Ioo 0 1 ∧ isDyadicReal (binSum b₁) := by
  let P : ℝ := ∑ i ∈ Finset.range k, if b₁ i then dyadicSeq i else 0
  have hpref1 : (∑ i ∈ Finset.range (k + 1), if b₁ i then dyadicSeq i else 0) =
      P + 1 / (2 : ℝ) ^ (k + 1) := by
    rw [Finset.sum_range_succ, h1, dyadicSeq_apply]
    simp [P]
  have hpref2 : (∑ i ∈ Finset.range (k + 1), if b₂ i then dyadicSeq i else 0) = P := by
    rw [Finset.sum_range_succ, h2]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hprev i (Finset.mem_range.mp hi)]
  have hs1 := binSum_split b₁ (k + 1)
  have hs2 := binSum_split b₂ (k + 1)
  rw [hpref1] at hs1
  rw [hpref2] at hs2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have htail_rel : 1 + binSum (fun n ↦ b₁ (n + (k + 1))) =
      binSum (fun n ↦ b₂ (n + (k + 1))) := by
    have hsub : (1 / (2 : ℝ) ^ (k + 1)) * (1 + binSum (fun n ↦ b₁ (n + (k + 1)))) =
        (1 / (2 : ℝ) ^ (k + 1)) * binSum (fun n ↦ b₂ (n + (k + 1))) := by
      linarith [heq, hs1, hs2]
    exact mul_left_cancel₀ (by positivity) hsub
  have ht1_0 : binSum (fun n ↦ b₁ (n + (k + 1))) = 0 := by
    linarith [binSum_nonneg (fun n ↦ b₁ (n + (k + 1))),
      binSum_le_one (fun n ↦ b₂ (n + (k + 1)))]
  have ht2_1 : binSum (fun n ↦ b₂ (n + (k + 1))) = 1 := by linarith
  have hb1_tail := congrFun (binSum_eq_zero_iff.mp ht1_0)
  have hb2_tail := congrFun (binSum_eq_one_iff.mp ht2_1)
  have hall1 : ∀ n ≥ k + 1, b₁ n = false := fun n hn ↦ by
    simpa [Nat.sub_add_cancel hn] using hb1_tail (n - (k + 1))
  have hall2 : ∀ n ≥ k + 1, b₂ n = true := fun n hn ↦ by
    simpa [Nat.sub_add_cancel hn] using hb2_tail (n - (k + 1))
  have hval : binSum b₁ = P + 1 / (2 : ℝ) ^ (k + 1) := by
    rw [hs1, ht1_0, mul_zero, add_zero]
  have hP_nonneg : 0 ≤ P :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact dyadicSeq_nonneg i; exact le_rfl]
  have hP_le : P ≤ 1 - 1 / (2 : ℝ) ^ k := by
    rw [← sum_range_dyadicSeq k]
    exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact dyadicSeq_nonneg i]
  have hhalf_step : (1 - 1 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ (k + 1) =
      1 - 1 / (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    ring
  have hgt0 : 0 < binSum b₁ := by
    rw [hval]
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hlt1 : binSum b₁ < 1 := by
    rw [hval]
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
    linarith
  refine ⟨hall1, hall2, ⟨hgt0, hlt1⟩, ?_⟩
  rw [hval]
  exact isDyadicReal_add (isDyadicReal_sum_dyadicSeq_prefix b₁ k)
    (isDyadicReal_inv_two_pow (k + 1))

private lemma eventually_tails_of_binSum_eq {u v : ℕ → Bool}
    (heq : binSum u = binSum v) (hne : u ≠ v) :
    (((∃ K, ∀ n ≥ K, u n = false) ∧ (∃ K, ∀ n ≥ K, v n = true)) ∨
      ((∃ K, ∀ n ≥ K, u n = true) ∧ (∃ K, ∀ n ≥ K, v n = false))) ∧
      binSum u ∈ Set.Ioo 0 1 ∧ isDyadicReal (binSum u) := by
  classical
  have hex : ∃ n, u n ≠ v n := Function.ne_iff.mp hne
  let k := Nat.find hex
  have hk_prev : ∀ i < k, u i = v i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hk_ne : u k ≠ v k := Nat.find_spec hex
  cases h1 : u k <;> cases h2 : v k
  · exact False.elim (hk_ne (h1.trans h2.symm))
  · obtain ⟨ht1, ht2, hIoo, hd⟩ :=
      binSum_eq_disagree heq.symm (fun i hi ↦ (hk_prev i hi).symm) h2 h1
    exact ⟨Or.inr ⟨⟨k + 1, ht2⟩, ⟨k + 1, ht1⟩⟩, heq ▸ hIoo, heq ▸ hd⟩
  · obtain ⟨ht1, ht2, hIoo, hd⟩ := binSum_eq_disagree heq hk_prev h1 h2
    exact ⟨Or.inl ⟨⟨k + 1, ht1⟩, ⟨k + 1, ht2⟩⟩, hIoo, hd⟩
  · exact False.elim (hk_ne (h1.trans h2.symm))

private lemma not_eventually_false_and_true (b : ℕ → Bool) :
    ¬ ((∃ K, ∀ n ≥ K, b n = false) ∧ (∃ K, ∀ n ≥ K, b n = true)) := by
  rintro ⟨⟨K₁, h1⟩, ⟨K₂, h2⟩⟩
  have hf := h1 (max K₁ K₂) (le_max_left _ _)
  have ht := h2 (max K₁ K₂) (le_max_right _ _)
  simp [hf] at ht

private lemma binSum_at_most_two {b₁ b₂ b₃ : ℕ → Bool}
    (h12 : binSum b₁ = binSum b₂) (h13 : binSum b₁ = binSum b₃) :
    b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by
  by_contra h
  push Not at h
  rcases h with ⟨hne12, hne13, hne23⟩
  have e12 := (eventually_tails_of_binSum_eq h12 hne12).1
  have e13 := (eventually_tails_of_binSum_eq h13 hne13).1
  have e23 := (eventually_tails_of_binSum_eq (h12.symm.trans h13) hne23).1
  have nb1 := not_eventually_false_and_true b₁
  have nb2 := not_eventually_false_and_true b₂
  have nb3 := not_eventually_false_and_true b₃
  tauto

private lemma exists_two_binSum_of_nat_div (k : ℕ) :
    ∀ n : ℕ, 0 < n → n < 2 ^ k →
      ∃ b₁ b₂ : ℕ → Bool, b₁ ≠ b₂ ∧
        binSum b₁ = (n : ℝ) / (2 : ℝ) ^ k ∧ binSum b₂ = (n : ℝ) / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    intro n hn0 hn1
    omega
  | succ k ih =>
    intro n hn0 hn1
    have hn1' : n < 2 * 2 ^ k := by simpa [pow_succ'] using hn1
    rcases lt_trichotomy n (2 ^ k) with hlt | rfl | hgt
    · obtain ⟨c₁, c₂, hcne, hc1, hc2⟩ := ih n hn0 hlt
      refine ⟨consBool false c₁, consBool false c₂,
        fun h ↦ hcne (consBool_injective_right false h), ?_, ?_⟩
      · rw [binSum_consBool, hc1, pow_succ]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        ring
      · rw [binSum_consBool, hc2, pow_succ]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        ring
    · refine ⟨consBool true (fun _ ↦ false), consBool false (fun _ ↦ true),
        fun h ↦ by simpa [consBool] using congrFun h 0, ?_, ?_⟩
      · rw [binSum_consBool, binSum_false, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        simp only [↓reduceIte, mul_zero, add_zero]
        field_simp
      · rw [binSum_consBool, binSum_true, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_one]
        field_simp
    · let m := n - 2 ^ k
      have hm0 : 0 < m := by omega
      have hm1 : m < 2 ^ k := by omega
      have hmn : (m : ℝ) = (n : ℝ) - (2 : ℝ) ^ k := by
        change ((n - 2 ^ k : ℕ) : ℝ) = (n : ℝ) - (2 : ℝ) ^ k
        rw [Nat.cast_sub hgt.le, Nat.cast_pow, Nat.cast_ofNat]
      obtain ⟨c₁, c₂, hcne, hc1, hc2⟩ := ih m hm0 hm1
      refine ⟨consBool true c₁, consBool true c₂,
        fun h ↦ hcne (consBool_injective_right true h), ?_, ?_⟩
      · rw [binSum_consBool, hc1, hmn, pow_succ]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        simp only [↓reduceIte]
        field_simp
        ring
      · rw [binSum_consBool, hc2, hmn, pow_succ]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        simp only [↓reduceIte]
        field_simp
        ring

/-- `0` has a unique representation as a subsum of `dyadicSeq`. -/
theorem cardinalFun_dyadicSeq_zero : cardinalFun dyadicSeq 0 = 1 :=
  cardinalFun_zero_eq_one dyadicSeq_nonneg summable_dyadicSeq

/-- `1` has a unique representation as a subsum of `dyadicSeq`. -/
theorem cardinalFun_dyadicSeq_one : cardinalFun dyadicSeq 1 = 1 := by
  rw [← tsum_dyadicSeq]
  exact cardinalFun_tsum_eq_one dyadicSeq_nonneg summable_dyadicSeq

/-- Every dyadic rational `t ∈ (0, 1)` has exactly `2` representations as a subsum of
`dyadicSeq`. -/
theorem cardinalFun_dyadicSeq_of_dyadic {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (hd : isDyadicReal t) :
    cardinalFun dyadicSeq t = 2 := by
  rw [isDyadicReal_def] at hd
  obtain ⟨k, m, rfl⟩ := hd
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_pos : 0 < m := by exact_mod_cast (div_pos_iff_of_pos_right hpow_pos).mp ht.1
  have hm_lt : m < (2 : ℤ) ^ k := by exact_mod_cast (div_lt_one hpow_pos).mp ht.2
  let n : ℕ := m.toNat
  have hn_eq : (n : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
  have hn0 : 0 < n := by omega
  have hn1 : n < 2 ^ k := by
    have : (n : ℤ) < (2 : ℤ) ^ k := by rwa [hn_eq]
    exact_mod_cast this
  have hcast : ((n : ℝ) / (2 : ℝ) ^ k) = (m : ℝ) / (2 : ℝ) ^ k := by
    congr 1; exact_mod_cast hn_eq
  rw [← hcast, cardinalFun_dyadicSeq_eq_mk_binSum]
  obtain ⟨b₁, b₂, hbne, hb1, hb2⟩ := exists_two_binSum_of_nat_div k n hn0 hn1
  let f : Bool → {b : ℕ → Bool // binSum b = (n : ℝ) / (2 : ℝ) ^ k} :=
    fun x ↦ if x then ⟨b₁, hb1⟩ else ⟨b₂, hb2⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y
    · rfl
    · exact False.elim (hbne (congrArg Subtype.val hxy).symm)
    · exact False.elim (hbne (congrArg Subtype.val hxy))
    · rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨b, hb⟩
    rcases binSum_at_most_two (hb1.trans hb2.symm) (hb1.trans hb.symm) with hEq | hEq | hEq
    · exact False.elim (hbne hEq)
    · exact ⟨true, Subtype.ext hEq⟩
    · exact ⟨false, Subtype.ext hEq⟩
  rw [Cardinal.mk_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm]
  simp

/-- Every non-dyadic real `t ∈ (0, 1)` has a unique representation as a subsum of `dyadicSeq`. -/
theorem cardinalFun_dyadicSeq_of_not_dyadic {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hd : ¬ isDyadicReal t) : cardinalFun dyadicSeq t = 1 := by
  rw [cardinalFun_dyadicSeq_eq_mk_binSum, Cardinal.eq_one_iff_unique]
  refine ⟨⟨fun ⟨b₁, hb1⟩ ⟨b₂, hb2⟩ ↦ Subtype.ext ?_⟩,
    ⟨⟨greedyBits t, binSum_greedyBits ⟨ht.1.le, ht.2.le⟩⟩⟩⟩
  by_contra hne
  have hd' := (eventually_tails_of_binSum_eq (hb1.trans hb2.symm) hne).2.2
  rw [hb1] at hd'
  exact hd hd'

/-- Characterization of points where `cardinalFun dyadicSeq` equals `2`. -/
theorem cardinalFun_dyadicSeq_eq_two_iff (t : ℝ) :
    cardinalFun dyadicSeq t = 2 ↔ t ∈ Set.Ioo 0 1 ∧ isDyadicReal t := by
  constructor
  · intro h2
    have hmem : t ∈ achievementSet dyadicSeq :=
      cardinalFun_ne_zero_iff.mp (by rw [h2]; norm_num)
    rw [achievementSet_dyadicSeq] at hmem
    rcases eq_or_lt_of_le hmem.1 with rfl | ht0
    · rw [cardinalFun_dyadicSeq_zero] at h2; norm_num at h2
    rcases eq_or_lt_of_le hmem.2 with rfl | ht1
    · rw [cardinalFun_dyadicSeq_one] at h2; norm_num at h2
    refine ⟨⟨ht0, ht1⟩, by_contra fun hd ↦ ?_⟩
    rw [cardinalFun_dyadicSeq_of_not_dyadic ⟨ht0, ht1⟩ hd] at h2
    norm_num at h2
  · rintro ⟨ht, hd⟩
    exact cardinalFun_dyadicSeq_of_dyadic ht hd

/-- Characterization of points where `cardinalFun dyadicSeq` equals `1`. -/
theorem cardinalFun_dyadicSeq_eq_one_iff (t : ℝ) :
    cardinalFun dyadicSeq t = 1 ↔
      t = 0 ∨ t = 1 ∨ (t ∈ Set.Ioo 0 1 ∧ ¬ isDyadicReal t) := by
  constructor
  · intro h1
    have hmem : t ∈ achievementSet dyadicSeq :=
      cardinalFun_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
    rw [achievementSet_dyadicSeq] at hmem
    rcases eq_or_lt_of_le hmem.1 with rfl | ht0
    · exact Or.inl rfl
    rcases eq_or_lt_of_le hmem.2 with rfl | ht1
    · exact Or.inr (Or.inl rfl)
    refine Or.inr (Or.inr ⟨⟨ht0, ht1⟩, fun hd ↦ ?_⟩)
    rw [cardinalFun_dyadicSeq_of_dyadic ⟨ht0, ht1⟩ hd] at h1
    norm_num at h1
  · rintro (rfl | rfl | ⟨ht, hd⟩)
    · exact cardinalFun_dyadicSeq_zero
    · exact cardinalFun_dyadicSeq_one
    · exact cardinalFun_dyadicSeq_of_not_dyadic ht hd

/-- Every value of `cardinalFun dyadicSeq` on `ℝ` belongs to `{0, 1, 2}`. -/
theorem cardinalFun_dyadicSeq_mem_zero_one_two (t : ℝ) :
    cardinalFun dyadicSeq t ∈ ({0, 1, 2} : Set Cardinal) := by
  by_cases ht : t ∈ achievementSet dyadicSeq
  · rw [achievementSet_dyadicSeq] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [cardinalFun_dyadicSeq_zero]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [cardinalFun_dyadicSeq_one]
    by_cases hd : isDyadicReal t
    · simp [cardinalFun_dyadicSeq_of_dyadic ⟨ht0, ht1⟩ hd]
    · simp [cardinalFun_dyadicSeq_of_not_dyadic ⟨ht0, ht1⟩ hd]
  · simp [cardinalFun_eq_zero_of_notMem ht]

/-- The cardinal range of `dyadicSeq` is `{1, 2}`. -/
theorem cardinalRange_dyadicSeq : cardinalRange dyadicSeq = {1, 2} := by
  ext c
  simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hne : cardinalFun dyadicSeq t ≠ 0 := cardinalFun_ne_zero_iff.mpr ht
    rcases cardinalFun_dyadicSeq_mem_zero_one_two t with h0 | h1 | h2
    · exact False.elim (hne h0)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mem_achievementSet dyadicSeq, cardinalFun_dyadicSeq_zero⟩
    · refine ⟨1 / 2, ?_, cardinalFun_dyadicSeq_of_dyadic (by constructor <;> norm_num)
        (by simpa using isDyadicReal_inv_two_pow 1)⟩
      rw [achievementSet_dyadicSeq]
      constructor <;> norm_num

/-- `{1, 2}` belongs to `I1Class`. -/
theorem one_two_mem_I1Class : ({1, 2} : Set Cardinal) ∈ I1Class := by
  rw [mem_I1Class_iff]
  exact ⟨dyadicSeq, dyadicSeq_nonneg, summable_dyadicSeq,
    (isIntervalFilling_iff.mp isIntervalFilling_dyadicSeq).2, cardinalRange_dyadicSeq⟩

/-! ### Prepending a single term `a ∈ [0, 1]` to `dyadicSeq` -/

/-- For `a ∈ [0, 1]`, the achievement set of `consSeq a dyadicSeq` is `[0, 1 + a]`. -/
theorem achievementSet_consSeq_dyadicSeq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    achievementSet (consSeq a dyadicSeq) = Set.Icc 0 (1 + a) := by
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · let e : {n : ℕ // consSeq 0 dyadicSeq n ≠ 0} ≃ {n : ℕ // dyadicSeq n ≠ 0} :=
      { toFun := fun ⟨n, hn⟩ ↦ match n, hn with
          | 0, h0 => False.elim (h0 (consSeq_zero 0 dyadicSeq))
          | k + 1, _ => ⟨k, dyadicSeq_ne_zero k⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k + 1, by rwa [consSeq_succ]⟩
        left_inv := fun ⟨n, hn⟩ ↦ by
          cases n with
          | zero => exact False.elim (hn (consSeq_zero 0 dyadicSeq))
          | succ k => rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [achievementSet_rearrange e fun ⟨n, hn⟩ ↦ by
      cases n with
      | zero => exact False.elim (hn (consSeq_zero 0 dyadicSeq))
      | succ k => exact consSeq_succ 0 dyadicSeq k]
    simp [achievementSet_dyadicSeq]
  · rw [achievementSet_consSeq hapos.ne' summable_dyadicSeq, achievementSet_dyadicSeq]
    ext t
    simp only [Set.mem_union, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨s, ⟨hs0, hs1⟩, rfl⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1a⟩
      rcases le_or_gt t 1 with ht1 | ht1
      · exact Or.inl ⟨h0, ht1⟩
      · exact Or.inr ⟨t - a, ⟨by linarith, by linarith⟩, by ring⟩

/-- For `a ∈ [0, 1]`, `achievementSet (consSeq a dyadicSeq)` is a single closed interval. -/
theorem isSingleInterval_consSeq_dyadicSeq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IsSingleInterval (achievementSet (consSeq a dyadicSeq)) := by
  rw [achievementSet_consSeq_dyadicSeq ha0 ha1]
  exact isSingleInterval_Icc_zero (by linarith)

/-! ### Theorem `dwojkowowymierna`: prepending a dyadic `a ∈ (0, 1)` -/

private lemma cardinalFun_dyadicSeq_eq_zero_of_lt_zero {u : ℝ} (hu : u < 0) :
    cardinalFun dyadicSeq u = 0 :=
  cardinalFun_eq_zero_of_notMem fun h ↦ by rw [achievementSet_dyadicSeq] at h; linarith [h.1]

private lemma cardinalFun_dyadicSeq_eq_zero_of_gt_one {u : ℝ} (hu : 1 < u) :
    cardinalFun dyadicSeq u = 0 :=
  cardinalFun_eq_zero_of_notMem fun h ↦ by rw [achievementSet_dyadicSeq] at h; linarith [h.2]

/-- Explicit 10-case piecewise evaluation of `cardinalFun (consSeq a dyadicSeq)` on `[0, 1 + a]`
when `a ∈ (0, 1)` is dyadic. -/
theorem cardinalFun_consSeq_dyadicSeq_of_dyadic_cases {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (had : isDyadicReal a) :
    cardinalFun (consSeq a dyadicSeq) 0 = 1 ∧
      (∀ t ∈ Set.Ioo 0 a, isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 2) ∧
      (∀ t ∈ Set.Ioo 0 a, ¬ isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 1) ∧
      cardinalFun (consSeq a dyadicSeq) a = 3 ∧
      (∀ t ∈ Set.Ioo a 1, isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 4) ∧
      (∀ t ∈ Set.Ioo a 1, ¬ isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 2) ∧
      cardinalFun (consSeq a dyadicSeq) 1 = 3 ∧
      (∀ t ∈ Set.Ioo 1 (1 + a), isDyadicReal (t - a) →
        cardinalFun (consSeq a dyadicSeq) t = 2) ∧
      (∀ t ∈ Set.Ioo 1 (1 + a), ¬ isDyadicReal (t - a) →
        cardinalFun (consSeq a dyadicSeq) t = 1) ∧
      cardinalFun (consSeq a dyadicSeq) (1 + a) = 1 := by
  have hcf := cardinalFun_consSeq ha0.ne' summable_dyadicSeq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcf, cardinalFun_dyadicSeq_zero,
      cardinalFun_dyadicSeq_eq_zero_of_lt_zero (by linarith), add_zero]
  · intro t ht htd
    rw [hcf, cardinalFun_dyadicSeq_of_dyadic ⟨ht.1, ht.2.trans ha1⟩ htd,
      cardinalFun_dyadicSeq_eq_zero_of_lt_zero (by linarith [ht.2]), add_zero]
  · intro t ht htnd
    rw [hcf, cardinalFun_dyadicSeq_of_not_dyadic ⟨ht.1, ht.2.trans ha1⟩ htnd,
      cardinalFun_dyadicSeq_eq_zero_of_lt_zero (by linarith [ht.2]), add_zero]
  · rw [hcf, sub_self, cardinalFun_dyadicSeq_of_dyadic ⟨ha0, ha1⟩ had,
      cardinalFun_dyadicSeq_zero]; norm_num
  · intro t ht htd
    rw [hcf, cardinalFun_dyadicSeq_of_dyadic ⟨ha0.trans ht.1, ht.2⟩ htd,
      cardinalFun_dyadicSeq_of_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (isDyadicReal_sub htd had)]; norm_num
  · intro t ht htnd
    have hnd_sub : ¬ isDyadicReal (t - a) := by rwa [isDyadicReal_sub_iff_left had]
    rw [hcf, cardinalFun_dyadicSeq_of_not_dyadic ⟨ha0.trans ht.1, ht.2⟩ htnd,
      cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnd_sub]
    norm_num
  · rw [hcf, cardinalFun_dyadicSeq_one,
      cardinalFun_dyadicSeq_of_dyadic ⟨by linarith, by linarith⟩
        (isDyadicReal_sub isDyadicReal_one had)]; norm_num
  · intro t ht htd
    rw [hcf, cardinalFun_dyadicSeq_eq_zero_of_gt_one ht.1, zero_add,
      cardinalFun_dyadicSeq_of_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ htd]
  · intro t ht htnd
    rw [hcf, cardinalFun_dyadicSeq_eq_zero_of_gt_one ht.1, zero_add,
      cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ htnd]
  · rw [hcf, cardinalFun_dyadicSeq_eq_zero_of_gt_one (by linarith), zero_add,
      add_sub_cancel_right, cardinalFun_dyadicSeq_one]

/-- If `a ∈ (0, 1)` is dyadic, then `cardinalRange (consSeq a dyadicSeq) = {1, 2, 3, 4}`. -/
theorem cardinalRange_consSeq_dyadicSeq_of_dyadic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (had : isDyadicReal a) :
    cardinalRange (consSeq a dyadicSeq) = {1, 2, 3, 4} := by
  have hcases := cardinalFun_consSeq_dyadicSeq_of_dyadic_cases ha0 ha1 had
  ext c
  simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hne : cardinalFun (consSeq a dyadicSeq) t ≠ 0 := cardinalFun_ne_zero_iff.mpr ht
    rw [cardinalFun_consSeq ha0.ne' summable_dyadicSeq] at hne ⊢
    rcases cardinalFun_dyadicSeq_mem_zero_one_two t with h1 | h1 | h1 <;>
      rcases cardinalFun_dyadicSeq_mem_zero_one_two (t - a) with h2 | h2 | h2
    · exact False.elim (hne (by simp [h1, h2]))
    · left; rw [h1, h2]; norm_num
    · right; left; rw [h1, h2]; norm_num
    · left; rw [h1, h2]; norm_num
    · right; left; rw [h1, h2]; norm_num
    · right; right; left; rw [h1, h2]; norm_num
    · right; left; rw [h1, h2]; norm_num
    · right; right; left; rw [h1, h2]; norm_num
    · right; right; right; rw [h1, h2]; norm_num
  · have hA := achievementSet_consSeq_dyadicSeq ha0.le ha1.le
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, zero_mem_achievementSet _, hcases.1⟩
    · exact ⟨a / 2, hA ▸ ⟨by linarith, by linarith⟩,
        hcases.2.1 (a / 2) ⟨by linarith, by linarith⟩ (isDyadicReal_div_two had)⟩
    · exact ⟨a, hA ▸ ⟨ha0.le, by linarith⟩, hcases.2.2.2.1⟩
    · exact ⟨(a + 1) / 2, hA ▸ ⟨by linarith, by linarith⟩,
        hcases.2.2.2.2.1 ((a + 1) / 2) ⟨by linarith, by linarith⟩
          (isDyadicReal_div_two (isDyadicReal_add had isDyadicReal_one))⟩

/-- `{1, 2, 3, 4}` belongs to `I1Class` (witnessed by `consSeq (1 / 2) dyadicSeq`). -/
theorem one_two_three_four_mem_I1Class : ({1, 2, 3, 4} : Set Cardinal) ∈ I1Class := by
  rw [mem_I1Class_iff]
  refine ⟨consSeq (1 / 2) dyadicSeq, fun n ↦ ?_, summable_consSeq_iff.mpr summable_dyadicSeq,
    isSingleInterval_consSeq_dyadicSeq (by norm_num) (by norm_num),
    cardinalRange_consSeq_dyadicSeq_of_dyadic (by norm_num) (by norm_num)
      (by simpa using isDyadicReal_inv_two_pow 1)⟩
  cases n with
  | zero => rw [consSeq_zero]; norm_num
  | succ k => rw [consSeq_succ]; exact dyadicSeq_nonneg k

/-! ### Theorem `niedwojkowowymierna`: prepending a non-dyadic `a ∈ (0, 1)` -/

/-- Explicit 11-case piecewise evaluation of `cardinalFun (consSeq a dyadicSeq)` on `[0, 1 + a]`
when `a ∈ (0, 1)` is non-dyadic. -/
theorem cardinalFun_consSeq_dyadicSeq_of_not_dyadic_cases {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (had : ¬ isDyadicReal a) :
    cardinalFun (consSeq a dyadicSeq) 0 = 1 ∧
      (∀ t ∈ Set.Ioo 0 a, isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 2) ∧
      (∀ t ∈ Set.Ioo 0 a, ¬ isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 1) ∧
      cardinalFun (consSeq a dyadicSeq) a = 2 ∧
      (∀ t ∈ Set.Ioo a 1, isDyadicReal t → cardinalFun (consSeq a dyadicSeq) t = 3) ∧
      (∀ t ∈ Set.Ioo a 1, isDyadicReal (t - a) → cardinalFun (consSeq a dyadicSeq) t = 3) ∧
      (∀ t ∈ Set.Ioo a 1, ¬ isDyadicReal t → ¬ isDyadicReal (t - a) →
        cardinalFun (consSeq a dyadicSeq) t = 2) ∧
      cardinalFun (consSeq a dyadicSeq) 1 = 2 ∧
      (∀ t ∈ Set.Ioo 1 (1 + a), isDyadicReal (t - a) →
        cardinalFun (consSeq a dyadicSeq) t = 2) ∧
      (∀ t ∈ Set.Ioo 1 (1 + a), ¬ isDyadicReal (t - a) →
        cardinalFun (consSeq a dyadicSeq) t = 1) ∧
      cardinalFun (consSeq a dyadicSeq) (1 + a) = 1 := by
  have hcf := cardinalFun_consSeq ha0.ne' summable_dyadicSeq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcf, cardinalFun_dyadicSeq_zero,
      cardinalFun_dyadicSeq_eq_zero_of_lt_zero (by linarith), add_zero]
  · intro t ht htd
    rw [hcf, cardinalFun_dyadicSeq_of_dyadic ⟨ht.1, ht.2.trans ha1⟩ htd,
      cardinalFun_dyadicSeq_eq_zero_of_lt_zero (by linarith [ht.2]), add_zero]
  · intro t ht htnd
    rw [hcf, cardinalFun_dyadicSeq_of_not_dyadic ⟨ht.1, ht.2.trans ha1⟩ htnd,
      cardinalFun_dyadicSeq_eq_zero_of_lt_zero (by linarith [ht.2]), add_zero]
  · rw [hcf, sub_self, cardinalFun_dyadicSeq_of_not_dyadic ⟨ha0, ha1⟩ had,
      cardinalFun_dyadicSeq_zero]; norm_num
  · intro t ht htd
    have hnd_sub : ¬ isDyadicReal (t - a) := fun hsub ↦
      had (by simpa using isDyadicReal_sub htd hsub)
    rw [hcf, cardinalFun_dyadicSeq_of_dyadic ⟨ha0.trans ht.1, ht.2⟩ htd,
      cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ hnd_sub]
    norm_num
  · intro t ht hsubd
    have htnd : ¬ isDyadicReal t := fun htd ↦ had (by simpa using isDyadicReal_sub htd hsubd)
    rw [hcf, cardinalFun_dyadicSeq_of_not_dyadic ⟨ha0.trans ht.1, ht.2⟩ htnd,
      cardinalFun_dyadicSeq_of_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ hsubd]; norm_num
  · intro t ht htnd hsubnd
    rw [hcf, cardinalFun_dyadicSeq_of_not_dyadic ⟨ha0.trans ht.1, ht.2⟩ htnd,
      cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ hsubnd]
    norm_num
  · have hnd_one_sub : ¬ isDyadicReal (1 - a) := fun hsub ↦
      had (by simpa using isDyadicReal_sub isDyadicReal_one hsub)
    rw [hcf, cardinalFun_dyadicSeq_one,
      cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith, by linarith⟩ hnd_one_sub]; norm_num
  · intro t ht htd
    rw [hcf, cardinalFun_dyadicSeq_eq_zero_of_gt_one ht.1, zero_add,
      cardinalFun_dyadicSeq_of_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ htd]
  · intro t ht htnd
    rw [hcf, cardinalFun_dyadicSeq_eq_zero_of_gt_one ht.1, zero_add,
      cardinalFun_dyadicSeq_of_not_dyadic ⟨by linarith [ht.1], by linarith [ht.2]⟩ htnd]
  · rw [hcf, cardinalFun_dyadicSeq_eq_zero_of_gt_one (by linarith), zero_add,
      add_sub_cancel_right, cardinalFun_dyadicSeq_one]

/-- If `a ∈ (0, 1)` is non-dyadic, then `cardinalRange (consSeq a dyadicSeq) = {1, 2, 3}`. -/
theorem cardinalRange_consSeq_dyadicSeq_of_not_dyadic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (had : ¬ isDyadicReal a) :
    cardinalRange (consSeq a dyadicSeq) = {1, 2, 3} := by
  have hcases := cardinalFun_consSeq_dyadicSeq_of_not_dyadic_cases ha0 ha1 had
  ext c
  simp only [mem_cardinalRange_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hne : cardinalFun (consSeq a dyadicSeq) t ≠ 0 := cardinalFun_ne_zero_iff.mpr ht
    have hnot_both_two : ¬ (cardinalFun dyadicSeq t = 2 ∧ cardinalFun dyadicSeq (t - a) = 2) := by
      rintro ⟨ht2, hta2⟩
      have htd := ((cardinalFun_dyadicSeq_eq_two_iff t).mp ht2).2
      have htad := ((cardinalFun_dyadicSeq_eq_two_iff (t - a)).mp hta2).2
      exact had (by simpa using isDyadicReal_sub htd htad)
    rw [cardinalFun_consSeq ha0.ne' summable_dyadicSeq] at hne ⊢
    rcases cardinalFun_dyadicSeq_mem_zero_one_two t with h1 | h1 | h1 <;>
      rcases cardinalFun_dyadicSeq_mem_zero_one_two (t - a) with h2 | h2 | h2
    · exact False.elim (hne (by simp [h1, h2]))
    · left; rw [h1, h2]; norm_num
    · right; left; rw [h1, h2]; norm_num
    · left; rw [h1, h2]; norm_num
    · right; left; rw [h1, h2]; norm_num
    · right; right; rw [h1, h2]; norm_num
    · right; left; rw [h1, h2]; norm_num
    · right; right; rw [h1, h2]; norm_num
    · exact False.elim (hnot_both_two ⟨h1, h2⟩)
  · have hA := achievementSet_consSeq_dyadicSeq ha0.le ha1.le
    rintro (rfl | rfl | rfl)
    · exact ⟨0, zero_mem_achievementSet _, hcases.1⟩
    · exact ⟨a, hA ▸ ⟨ha0.le, by linarith⟩, hcases.2.2.2.1⟩
    · obtain ⟨d, hd_Ioo, hdd⟩ := dense_iff_inter_open.mp dense_isDyadicReal (Set.Ioo a 1)
        isOpen_Ioo ⟨(a + 1) / 2, by linarith, by linarith⟩
      exact ⟨d, hA ▸ ⟨by linarith [hd_Ioo.1], by linarith [hd_Ioo.2]⟩,
        hcases.2.2.2.2.1 d hd_Ioo hdd⟩

/-- `{1, 2, 3}` belongs to `I1Class` (witnessed by `consSeq (1 / 3) dyadicSeq`). -/
theorem one_two_three_mem_I1Class : ({1, 2, 3} : Set Cardinal) ∈ I1Class := by
  rw [mem_I1Class_iff]
  refine ⟨consSeq (1 / 3) dyadicSeq, fun n ↦ ?_, summable_consSeq_iff.mpr summable_dyadicSeq,
    isSingleInterval_consSeq_dyadicSeq (by norm_num) (by norm_num),
    cardinalRange_consSeq_dyadicSeq_of_not_dyadic (by norm_num) (by norm_num)
      not_isDyadicReal_one_third⟩
  cases n with
  | zero => rw [consSeq_zero]; norm_num
  | succ k => rw [consSeq_succ]; exact dyadicSeq_nonneg k

end Papers.arxiv_2508_13016
