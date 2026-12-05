module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Irregular Stanley
   sequences plausibly do not have growth $\Theta(n^2/\log n)$", arXiv:2512.11983 (v1),
   https://arxiv.org/abs/2512.11983v1. Original paper copyright (c) 2025 Nat Sothanaphan, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ThreeAP.StanleySequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic

/-!
# 1-Based Indexing, Decreasing-Order Greedy Search, and Prefix Certification

This module formalizes under standard Lean axioms the algorithmic and indexing foundations of
Sothanaphan's numerical study of two-seed Stanley sequences `S(0, n₀)` (`arXiv:2512.11983v1`),
bridging the 1-based sequence convention `(a_1, a_2, ...) = (0, n₀, ...)` used in the paper's
formulas and plots, the 0-based `StanleySequence.twoSeed n₀` carrier, and the decreasing-order
greedy generation algorithm with early negative cutoff from the paper's Python implementation.

1. **1-based paper indexing and asymptotic shift invariance**:
   `stanleyOneBased`, `seqFour` (OEIS A005487), and `seqFourOneBased`, together with general
   invariance of `StanleySequence.IsRegularGrowth`, `StanleySequence.IsIrregularGrowth`,
   `O(k ^ 2 / log k)` upper bounds, `StanleySequence.lowerExponentGapSet`, and
   `StanleySequence.criticalLowerGap` under the index shift `k ↦ k - 1`, yielding
   `sothanaphanFourConjecture_iff_seqFourOneBased`.
2. **Decreasing-order greedy search with early negative cutoff**:
   `isValidLookup`, `isValidDecreasing`, `findNextValidDecreasing`, and `stanleyTwoSeedList`,
   with proofs that skipping `seq[0] = 0` and returning `true` as soon as `2 * b < c`
   (`2 * b - c < 0`) compute the exact `ThreeAPFree` greedy extension predicate
   (`isValidDecreasing_eq_isValidLookup`, `isValidDecreasing_eq_true_iff_isExt`,
   `isValidDecreasing_eq_true_iff_threeAPFree_insert`) and reproduce `StanleySequence.twoSeed n₀`
   at every index (`getElem_stanleyTwoSeedList`).
3. **Consecutive-pair rejection and algorithmic step complexity**:
   `decreasingProbeCount`, `increasingProbeCount`, `totalCandidatesTested`, and
   `totalDecreasingProbes`, proving first-probe rejection `decreasingProbeCount seq (m + 2) = 1`
   whenever `seq` ends in `(m, m + 1)` versus wasted upward probes from `0`, telescoping candidate
   count `totalCandidatesTested n₀ N = twoSeed n₀ (N - 1) - n₀`, two-sided probe bounds between
   `twoSeed n₀ (N - 1) - n₀` and `(N - 1) * (twoSeed n₀ (N - 1) - n₀)`, and the unconditional
   cubic runtime bound `totalDecreasingProbes n₀ N = O(N ^ 3)`.
4. **Certified 22-term prefix of `S(0, 4)` (OEIS A005487)**:
   `seqFourPrefix22` certifying `seqFour 0` through `seqFour 21 = 99` (`seqFourOneBased 1` through
   `seqFourOneBased 22 = 99`, covering the 20-term initial skip of the paper's direct plot) and
   concrete consecutive-pair probe comparisons at `[0, 4, 5]` (`c = 6`) and
   `[0, 4, 5, 7, 11, 12]` (`c = 13`).

## Main declarations

* `Papers.arxiv_2512_11983.stanleyOneBased`, `Papers.arxiv_2512_11983.seqFour`,
  `Papers.arxiv_2512_11983.seqFourOneBased`,
  `Papers.arxiv_2512_11983.isRegularGrowth_sub_one_iff`,
  `Papers.arxiv_2512_11983.isIrregularGrowth_sub_one_iff`,
  `Papers.arxiv_2512_11983.lowerExponentGapSet_sub_one`,
  `Papers.arxiv_2512_11983.criticalLowerGap_sub_one`,
  `Papers.arxiv_2512_11983.sothanaphanFourConjecture_iff_seqFourOneBased`.
* `Papers.arxiv_2512_11983.isValidLookup`, `Papers.arxiv_2512_11983.isValidDecreasing`,
  `Papers.arxiv_2512_11983.findNextValidDecreasing`,
  `Papers.arxiv_2512_11983.stanleyTwoSeedList`,
  `Papers.arxiv_2512_11983.isValidDecreasing_eq_isValidLookup`,
  `Papers.arxiv_2512_11983.isValidDecreasing_eq_true_iff_isExt`,
  `Papers.arxiv_2512_11983.isValidDecreasing_eq_true_iff_threeAPFree_insert`,
  `Papers.arxiv_2512_11983.length_stanleyTwoSeedList`,
  `Papers.arxiv_2512_11983.getElem_stanleyTwoSeedList`.
* `Papers.arxiv_2512_11983.decreasingProbeCount`,
  `Papers.arxiv_2512_11983.increasingProbeCount`,
  `Papers.arxiv_2512_11983.decreasingProbeCount_add_two_of_consecutive_last`,
  `Papers.arxiv_2512_11983.increasingProbeCount_add_two_of_consecutive_last`,
  `Papers.arxiv_2512_11983.totalCandidatesTested`,
  `Papers.arxiv_2512_11983.totalDecreasingProbes`,
  `Papers.arxiv_2512_11983.totalCandidatesTested_eq`,
  `Papers.arxiv_2512_11983.totalDecreasingProbes_bounds`,
  `Papers.arxiv_2512_11983.isBigO_totalDecreasingProbes_cube`.
* `Papers.arxiv_2512_11983.seqFourPrefix22`,
  `Papers.arxiv_2512_11983.seqFour_eq_seqFourPrefix22`,
  `Papers.arxiv_2512_11983.seqFourOneBased_eq_seqFourPrefix22`.

## Source correspondence

* N. Sothanaphan, *Irregular Stanley sequences plausibly do not have growth `Θ(n^2/log n)`*,
  `arXiv:2512.11983v1` (2025): Abstract, Section 1 (Conjecture 1), Section 2 (OEIS A005487),
  Section 3.1 (greedy `2b - c` lookup, decreasing `b` order, and consecutive `(n, n + 1)`
  rejection of `n + 2`), Section 4.1 (initial 20-term skip), Section 4.3 (`O(a_n)` to `O(n a_n)`
  and `O(n^3)` runtime bounds), and Appendix (`stanley_sequence_two_seed`, `is_valid`, and 1-based
  indexing `a_k = seq[k - 1]`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset PaperLib

namespace Papers.arxiv_2512_11983

/-! ### 1-Based Paper Indexing and Asymptotic Shift Invariance -/

section OneBasedIndexing

/-- 1-based indexing of the two-seed Stanley sequence `S(0, n₀)`: `stanleyOneBased n₀ k` equals
`StanleySequence.twoSeed n₀ (k - 1)` for `k ≥ 1` (with `stanleyOneBased n₀ 0 = 0`), so
`(stanleyOneBased n₀ 1, stanleyOneBased n₀ 2, ...) = (0, n₀, ...)`. -/
def stanleyOneBased (n₀ k : ℕ) : ℕ := StanleySequence.twoSeed n₀ (k - 1)

/-- Definitional unfolding of `stanleyOneBased`. -/
theorem stanleyOneBased_def (n₀ k : ℕ) :
    stanleyOneBased n₀ k = StanleySequence.twoSeed n₀ (k - 1) := rfl

/-- At the unused index `0`, `stanleyOneBased n₀ 0 = 0`. -/
@[simp, grind =]
theorem stanleyOneBased_zero (n₀ : ℕ) : stanleyOneBased n₀ 0 = 0 := by simp [stanleyOneBased]

/-- The first 1-based term of `S(0, n₀)` is `stanleyOneBased n₀ 1 = 0`. -/
@[grind =]
theorem stanleyOneBased_one (n₀ : ℕ) : stanleyOneBased n₀ 1 = 0 := by simp [stanleyOneBased]

/-- Shifts between 1-based `stanleyOneBased` and 0-based `StanleySequence.twoSeed`. -/
@[simp, grind =]
theorem stanleyOneBased_succ (n₀ k : ℕ) :
    stanleyOneBased n₀ (k + 1) = StanleySequence.twoSeed n₀ k := by simp [stanleyOneBased]

/-- For `0 < n₀`, the second 1-based term of `S(0, n₀)` is `stanleyOneBased n₀ 2 = n₀`. -/
theorem stanleyOneBased_two {n₀ : ℕ} (hn₀ : 0 < n₀) : stanleyOneBased n₀ 2 = n₀ := by
  simpa using StanleySequence.twoSeed_one hn₀

/-- `stanleyOneBased n₀` is strictly increasing on positive indices `{k | 1 ≤ k}`. -/
theorem strictMonoOn_stanleyOneBased (n₀ : ℕ) :
    StrictMonoOn (stanleyOneBased n₀) (Set.Ici 1) := by
  intro i hi j hj hij
  simp only [Set.mem_Ici] at hi hj
  exact StanleySequence.strictMono_twoSeed n₀ (by omega)

/-- Every 1-based term `stanleyOneBased n₀ k` with `2 ≤ k` is strictly positive. -/
theorem stanleyOneBased_pos {n₀ k : ℕ} (hk : 2 ≤ k) : 0 < stanleyOneBased n₀ k :=
  StanleySequence.twoSeed_pos (by omega)

/-- The range of `stanleyOneBased n₀` coincides with `Set.range (StanleySequence.twoSeed n₀)`. -/
@[simp]
theorem range_stanleyOneBased (n₀ : ℕ) :
    Set.range (stanleyOneBased n₀) = Set.range (StanleySequence.twoSeed n₀) := by
  ext x
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by simpa using hk⟩⟩

/-- The range of `stanleyOneBased n₀` is unconditionally `ThreeAPFree`. -/
theorem threeAPFree_range_stanleyOneBased (n₀ : ℕ) :
    ThreeAPFree (Set.range (stanleyOneBased n₀)) :=
  range_stanleyOneBased n₀ ▸ StanleySequence.threeAPFree_range_twoSeed n₀

/-- The 0-based Stanley sequence `S(0, 4) = StanleySequence.twoSeed 4` (OEIS A005487). -/
def seqFour : ℕ → ℕ := StanleySequence.twoSeed 4

/-- Definitional unfolding of `seqFour`. -/
theorem seqFour_def : seqFour = StanleySequence.twoSeed 4 := rfl

/-- Pointwise unfolding of `seqFour` to `StanleySequence.twoSeed 4`. -/
theorem seqFour_eq_twoSeed (k : ℕ) : seqFour k = StanleySequence.twoSeed 4 k := rfl

/-- `seqFour 0 = 0`. -/
@[simp, grind =]
theorem seqFour_zero : seqFour 0 = 0 := StanleySequence.twoSeed_zero 4

/-- `seqFour 1 = 4`. -/
@[simp, grind =]
theorem seqFour_one : seqFour 1 = 4 := StanleySequence.twoSeed_one (by decide)

/-- `seqFour` is strictly increasing. -/
theorem strictMono_seqFour : StrictMono seqFour := StanleySequence.strictMono_twoSeed 4

/-- For `1 ≤ k`, `0 < seqFour k`. -/
theorem seqFour_pos {k : ℕ} (hk : 1 ≤ k) : 0 < seqFour k := StanleySequence.twoSeed_pos hk

/-- The range of `seqFour` is `ThreeAPFree`. -/
theorem threeAPFree_range_seqFour : ThreeAPFree (Set.range seqFour) :=
  StanleySequence.threeAPFree_range_twoSeed 4

/-- The 1-based Stanley sequence `S(0, 4)` (`seqFourOneBased k = seqFour (k - 1)`), starting with
`(seqFourOneBased 1, seqFourOneBased 2, ...) = (0, 4, 5, 7, 11, 12, ...)`. -/
def seqFourOneBased : ℕ → ℕ := stanleyOneBased 4

/-- Definitional unfolding of `seqFourOneBased`. -/
theorem seqFourOneBased_def : seqFourOneBased = stanleyOneBased 4 := rfl

/-- Pointwise unfolding of `seqFourOneBased` in terms of `seqFour`. -/
theorem seqFourOneBased_eq_seqFour_sub_one (k : ℕ) : seqFourOneBased k = seqFour (k - 1) := rfl

/-- `seqFourOneBased 0 = 0`. -/
@[simp, grind =]
theorem seqFourOneBased_zero : seqFourOneBased 0 = 0 := stanleyOneBased_zero 4

/-- `seqFourOneBased 1 = 0`. -/
@[grind =]
theorem seqFourOneBased_one : seqFourOneBased 1 = 0 := stanleyOneBased_one 4

/-- `seqFourOneBased 2 = 4`. -/
@[grind =]
theorem seqFourOneBased_two : seqFourOneBased 2 = 4 := stanleyOneBased_two (by decide)

/-- `seqFourOneBased (k + 1) = seqFour k` for every `k : ℕ`. -/
@[simp, grind =]
theorem seqFourOneBased_succ (k : ℕ) : seqFourOneBased (k + 1) = seqFour k := rfl

/-- `seqFourOneBased` is strictly increasing on `{k | 1 ≤ k}`. -/
theorem strictMonoOn_seqFourOneBased : StrictMonoOn seqFourOneBased (Set.Ici 1) :=
  strictMonoOn_stanleyOneBased 4

/-- For `2 ≤ k`, `0 < seqFourOneBased k`. -/
theorem seqFourOneBased_pos {k : ℕ} (hk : 2 ≤ k) : 0 < seqFourOneBased k :=
  stanleyOneBased_pos hk

private lemma tendsto_sub_one_atTop : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + 1, fun _ hk ↦ by omega⟩

private lemma tendsto_add_one_atTop : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun _ hk ↦ by omega⟩

private lemma isBigO_sub_one_iff_sub_one {u v : ℕ → ℝ} :
    ((fun k : ℕ ↦ u (k - 1)) =O[atTop] (fun k : ℕ ↦ v (k - 1))) ↔ u =O[atTop] v :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_tendsto tendsto_add_one_atTop,
    fun h ↦ h.comp_tendsto tendsto_sub_one_atTop⟩

private lemma isTheta_sub_one_of_isTheta_add_one {g : ℕ → ℝ}
    (hg : (fun k : ℕ ↦ g (k + 1)) =Θ[atTop] g) :
    (fun k : ℕ ↦ g (k - 1)) =Θ[atTop] g := by
  have hev : (fun k : ℕ ↦ g (k - 1 + 1)) =ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop 1] with k hk using congrArg g (by omega)
  exact ⟨(hg.2.comp_tendsto tendsto_sub_one_atTop).trans_eventuallyEq hev,
    hev.symm.isBigO.trans (hg.1.comp_tendsto tendsto_sub_one_atTop)⟩

private lemma isBigO_sub_one_left_iff_of_isTheta_add_one (u g : ℕ → ℝ)
    (hg : (fun k : ℕ ↦ g (k + 1)) =Θ[atTop] g) :
    ((fun k : ℕ ↦ u (k - 1)) =O[atTop] g) ↔ u =O[atTop] g := by
  have hsub := isTheta_sub_one_of_isTheta_add_one hg
  rw [← isBigO_sub_one_iff_sub_one (u := u) (v := g)]
  exact ⟨fun h ↦ h.trans hsub.2, fun h ↦ h.trans hsub.1⟩

private lemma isBigO_sub_one_right_iff_of_isTheta_add_one (u g : ℕ → ℝ)
    (hg : (fun k : ℕ ↦ g (k + 1)) =Θ[atTop] g) :
    (g =O[atTop] (fun k : ℕ ↦ u (k - 1))) ↔ g =O[atTop] u := by
  have hsub := isTheta_sub_one_of_isTheta_add_one hg
  rw [← isBigO_sub_one_iff_sub_one (u := g) (v := u)]
  exact ⟨fun h ↦ hsub.1.trans h, fun h ↦ hsub.2.trans h⟩

private lemma isTheta_sub_one_left_iff_of_isTheta_add_one (u g : ℕ → ℝ)
    (hg : (fun k : ℕ ↦ g (k + 1)) =Θ[atTop] g) :
    ((fun k : ℕ ↦ u (k - 1)) =Θ[atTop] g) ↔ u =Θ[atTop] g := by
  simp only [IsTheta, isBigO_sub_one_left_iff_of_isTheta_add_one u g hg,
    isBigO_sub_one_right_iff_of_isTheta_add_one u g hg]

private lemma rpow_le_rpow_of_nonpos_exp {x y β : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hβ : β ≤ 0) :
    y ^ β ≤ x ^ β := by
  have hy : 0 < y := hx.trans_le hxy
  have hneg : x ^ (-β) ≤ y ^ (-β) := Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hβ)
  have hmul : x ^ (-β) * (x ^ β * y ^ β) ≤ y ^ (-β) * (x ^ β * y ^ β) :=
    mul_le_mul_of_nonneg_right hneg
      (mul_nonneg (Real.rpow_nonneg hx.le β) (Real.rpow_nonneg hy.le β))
  have hleft : x ^ (-β) * (x ^ β * y ^ β) = y ^ β := by
    rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
  have hright : y ^ (-β) * (x ^ β * y ^ β) = x ^ β := by
    calc y ^ (-β) * (x ^ β * y ^ β) = x ^ β * (y ^ (-β) * y ^ β) := by ring
      _ = x ^ β := by rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero, mul_one]
  linarith

private lemma isTheta_rpow_add_one (β : ℝ) :
    (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ β) =Θ[atTop] (fun k : ℕ ↦ (k : ℝ) ^ β) := by
  rcases le_or_gt 0 β with hβ | hβ
  · refine ⟨IsBigO.of_bound ((2 : ℝ) ^ β) ?_, IsBigO.of_bound 1 ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hub : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        ← Real.mul_rpow (by positivity) hk_pos.le]
      exact Real.rpow_le_rpow (by positivity) hub hβ
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ k) hβ
  · refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound ((2 : ℝ) ^ (-β)) ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
      exact rpow_le_rpow_of_nonpos_exp hk_pos (by exact_mod_cast Nat.le_succ k) hβ.le
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hub : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have hdec := rpow_le_rpow_of_nonpos_exp (by positivity) hub hβ.le
      rw [Real.mul_rpow (by positivity) hk_pos.le] at hdec
      have hmul : (2 : ℝ) ^ (-β) * ((2 : ℝ) ^ β * (k : ℝ) ^ β) ≤
          (2 : ℝ) ^ (-β) * ((k + 1 : ℕ) : ℝ) ^ β :=
        mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg (by norm_num) (-β))
      have h2 : (2 : ℝ) ^ (-β) * ((2 : ℝ) ^ β * (k : ℝ) ^ β) = (k : ℝ) ^ β := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
      linarith

private lemma isTheta_sq_div_log_add_one :
    (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / Real.log ((k + 1 : ℕ) : ℝ)) =Θ[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ)) := by
  refine ⟨IsBigO.of_bound 4 ?_, IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ k)
    have hlog1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos.trans_le hlog_le
    have hsq_le : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      nlinarith
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hlog1_pos.le),
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hlog_pos.le)]
    calc ((k + 1 : ℕ) : ℝ) ^ 2 / Real.log ((k + 1 : ℕ) : ℝ)
        ≤ 4 * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by gcongr
      _ = 4 * ((k : ℝ) ^ 2 / Real.log (k : ℝ)) := by ring
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
    have hlog1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlog_ub : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have hk1_sq : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast (by nlinarith : k + 1 ≤ k ^ 2)
      calc Real.log ((k + 1 : ℕ) : ℝ)
          ≤ Real.log ((k : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hk1_sq
        _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    have hsq_ge : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hlog_pos.le),
      Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hlog1_pos.le), div_le_iff₀ hlog_pos]
    have hstep := div_le_div_of_nonneg_right hsq_ge hlog1_pos.le
    calc (k : ℝ) ^ 2
        = ((k : ℝ) ^ 2 / Real.log ((k + 1 : ℕ) : ℝ)) * Real.log ((k + 1 : ℕ) : ℝ) := by
          field_simp [hlog1_pos.ne']
      _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2 / Real.log ((k + 1 : ℕ) : ℝ)) * (2 * Real.log (k : ℝ)) :=
          mul_le_mul hstep hlog_ub hlog1_pos.le (div_nonneg (sq_nonneg _) hlog1_pos.le)
      _ = 2 * (((k + 1 : ℕ) : ℝ) ^ 2 / Real.log ((k + 1 : ℕ) : ℝ)) * Real.log (k : ℝ) := by
          ring

/-- Shifting any sequence `a : ℕ → ℕ` to 1-based indexing `fun k ↦ a (k - 1)` preserves
`StanleySequence.IsRegularGrowth`. -/
theorem isRegularGrowth_sub_one_iff (a : ℕ → ℕ) :
    StanleySequence.IsRegularGrowth (fun k ↦ a (k - 1)) ↔ StanleySequence.IsRegularGrowth a := by
  simp only [StanleySequence.isRegularGrowth_iff]
  exact isTheta_sub_one_left_iff_of_isTheta_add_one
    (fun k : ℕ ↦ (a k : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ (Real.log 3 / Real.log 2))
    (isTheta_rpow_add_one _)

/-- Shifting any sequence `a : ℕ → ℕ` to 1-based indexing `fun k ↦ a (k - 1)` preserves
`StanleySequence.IsIrregularGrowth`. -/
theorem isIrregularGrowth_sub_one_iff (a : ℕ → ℕ) :
    StanleySequence.IsIrregularGrowth (fun k ↦ a (k - 1)) ↔
      StanleySequence.IsIrregularGrowth a := by
  simp only [StanleySequence.isIrregularGrowth_iff]
  exact isTheta_sub_one_left_iff_of_isTheta_add_one
    (fun k : ℕ ↦ (a k : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))
    isTheta_sq_div_log_add_one

/-- Shifting any sequence `a : ℕ → ℕ` to `fun k ↦ a (k - 1)` preserves the upper bound
`O(k ^ 2 / log k)`. -/
theorem isBigO_sq_div_log_sub_one_iff (a : ℕ → ℕ) :
    ((fun k : ℕ ↦ (a (k - 1) : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))) ↔
      ((fun k : ℕ ↦ (a k : ℝ)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))) :=
  isBigO_sub_one_left_iff_of_isTheta_add_one
    (fun k : ℕ ↦ (a k : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))
    isTheta_sq_div_log_add_one

/-- Shifting any sequence `a : ℕ → ℕ` to `fun k ↦ a (k - 1)` leaves
`StanleySequence.lowerExponentGapSet` invariant. -/
theorem lowerExponentGapSet_sub_one (a : ℕ → ℕ) :
    StanleySequence.lowerExponentGapSet (fun k ↦ a (k - 1)) =
      StanleySequence.lowerExponentGapSet a := by
  ext δ
  simp only [StanleySequence.mem_lowerExponentGapSet_iff]
  exact and_congr_right'
    (isBigO_sub_one_right_iff_of_isTheta_add_one
      (fun k : ℕ ↦ (a k : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ (2 - δ))
      (isTheta_rpow_add_one _))

/-- Shifting any sequence `a : ℕ → ℕ` to `fun k ↦ a (k - 1)` leaves
`StanleySequence.criticalLowerGap` invariant. -/
theorem criticalLowerGap_sub_one (a : ℕ → ℕ) :
    StanleySequence.criticalLowerGap (fun k ↦ a (k - 1)) = StanleySequence.criticalLowerGap a := by
  rw [StanleySequence.criticalLowerGap_def, StanleySequence.criticalLowerGap_def,
    lowerExponentGapSet_sub_one]

/-- Regular growth of `stanleyOneBased n₀` is equivalent to regular growth of `twoSeed n₀`. -/
@[grind =]
theorem isRegularGrowth_stanleyOneBased_iff (n₀ : ℕ) :
    StanleySequence.IsRegularGrowth (stanleyOneBased n₀) ↔
      StanleySequence.IsRegularGrowth (StanleySequence.twoSeed n₀) :=
  isRegularGrowth_sub_one_iff (StanleySequence.twoSeed n₀)

/-- Irregular growth of `stanleyOneBased n₀` is equivalent to irregular growth of `twoSeed n₀`. -/
@[grind =]
theorem isIrregularGrowth_stanleyOneBased_iff (n₀ : ℕ) :
    StanleySequence.IsIrregularGrowth (stanleyOneBased n₀) ↔
      StanleySequence.IsIrregularGrowth (StanleySequence.twoSeed n₀) :=
  isIrregularGrowth_sub_one_iff (StanleySequence.twoSeed n₀)

/-- `StanleySequence.lowerExponentGapSet` agrees on `stanleyOneBased n₀` and `twoSeed n₀`. -/
@[simp, grind =]
theorem lowerExponentGapSet_stanleyOneBased (n₀ : ℕ) :
    StanleySequence.lowerExponentGapSet (stanleyOneBased n₀) =
      StanleySequence.lowerExponentGapSet (StanleySequence.twoSeed n₀) :=
  lowerExponentGapSet_sub_one (StanleySequence.twoSeed n₀)

/-- `StanleySequence.criticalLowerGap` agrees on `stanleyOneBased n₀` and `twoSeed n₀`. -/
@[simp, grind =]
theorem criticalLowerGap_stanleyOneBased (n₀ : ℕ) :
    StanleySequence.criticalLowerGap (stanleyOneBased n₀) =
      StanleySequence.criticalLowerGap (StanleySequence.twoSeed n₀) :=
  criticalLowerGap_sub_one (StanleySequence.twoSeed n₀)

/-- `StanleySequence.OdlyzkoStanleyDichotomyAt n₀` is equivalent to its 1-based formulation on
`stanleyOneBased n₀`. -/
theorem odlyzkoStanleyDichotomyAt_iff_stanleyOneBased (n₀ : ℕ) :
    StanleySequence.OdlyzkoStanleyDichotomyAt n₀ ↔
      StanleySequence.IsRegularGrowth (stanleyOneBased n₀) ∨
        StanleySequence.IsIrregularGrowth (stanleyOneBased n₀) := by
  rw [StanleySequence.odlyzkoStanleyDichotomyAt_iff, isRegularGrowth_stanleyOneBased_iff,
    isIrregularGrowth_stanleyOneBased_iff]

/-- Equivalence between `StanleySequence.SothanaphanFourConjecture` (stated on 0-based
`StanleySequence.twoSeed 4`) and the corresponding four-clause statement on 1-based
`seqFourOneBased`. -/
theorem sothanaphanFourConjecture_iff_seqFourOneBased :
    StanleySequence.SothanaphanFourConjecture ↔
      ¬ StanleySequence.IsIrregularGrowth seqFourOneBased ∧
        ((fun k : ℕ ↦ (seqFourOneBased k : ℝ)) =O[atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ 2 / Real.log (k : ℝ))) ∧
        (StanleySequence.lowerExponentGapSet seqFourOneBased).Nonempty ∧
        0 < StanleySequence.criticalLowerGap seqFourOneBased := by
  rw [StanleySequence.sothanaphanFourConjecture_iff, seqFourOneBased_def,
    isIrregularGrowth_stanleyOneBased_iff, lowerExponentGapSet_stanleyOneBased,
    criticalLowerGap_stanleyOneBased]
  change _ ↔ _ ∧ ((fun k : ℕ ↦ (StanleySequence.twoSeed 4 (k - 1) : ℝ)) =O[atTop] _) ∧ _
  rw [isBigO_sq_div_log_sub_one_iff]

end OneBasedIndexing

/-! ### Decreasing-Order Greedy Search with Early Negative Cutoff -/

section DecreasingGreedy

/-- Full set-lookup validity check testing whether no `b ∈ seq` yields `a = 2 * b - c ∈ seq` with
`c ≤ 2 * b`. -/
def isValidLookup (seq : List ℕ) (c : ℕ) : Bool :=
  decide (∀ b ∈ seq, ¬ (c ≤ 2 * b ∧ 2 * b - c ∈ seq))

/-- Definitional unfolding of `isValidLookup`. -/
theorem isValidLookup_def (seq : List ℕ) (c : ℕ) :
    isValidLookup seq c = decide (∀ b ∈ seq, ¬ (c ≤ 2 * b ∧ 2 * b - c ∈ seq)) := rfl

/-- Logical characterization of `isValidLookup seq c = true`. -/
@[simp, grind =]
theorem isValidLookup_eq_true_iff {seq : List ℕ} {c : ℕ} :
    isValidLookup seq c = true ↔ ∀ b ∈ seq, ¬ (c ≤ 2 * b ∧ 2 * b - c ∈ seq) :=
  decide_eq_true_iff

/-- Logical characterization of `isValidLookup seq c = false`. -/
@[simp, grind =]
theorem isValidLookup_eq_false_iff {seq : List ℕ} {c : ℕ} :
    isValidLookup seq c = false ↔ ∃ b ∈ seq, c ≤ 2 * b ∧ 2 * b - c ∈ seq := by
  rw [Bool.eq_false_iff, Ne, isValidLookup_eq_true_iff]
  push Not
  rfl

/-- On the empty prefix, every candidate `c` passes `isValidLookup`. -/
@[simp]
theorem isValidLookup_nil (c : ℕ) : isValidLookup [] c = true := by simp

/-- Equivalence between natural-number `isValidLookup` and integer membership avoidance
`2 * (b : ℤ) - (c : ℤ) ∉ ((↑) '' {x : ℕ | x ∈ seq} : Set ℤ)`. -/
theorem isValidLookup_eq_true_iff_int_notMem {seq : List ℕ} {c : ℕ} :
    isValidLookup seq c = true ↔
      ∀ b ∈ seq, (2 * (b : ℤ) - (c : ℤ)) ∉ ((↑) '' {x : ℕ | x ∈ seq} : Set ℤ) := by
  rw [isValidLookup_eq_true_iff]
  refine forall₂_congr fun b _ ↦ ⟨fun h ⟨a, ha, ha_eq⟩ ↦ ?_, fun h ⟨hle, hmem⟩ ↦ ?_⟩
  · have hsub : 2 * b - c = a := by omega
    exact h ⟨by omega, hsub ▸ ha⟩
  · exact h ⟨2 * b - c, hmem, by omega⟩

/-- Decreasing-order inner loop over indices `k + 1, ..., 1` (skipping `seq[0]` at `0`), returning
`false` when `c ≤ 2 * b ∧ 2 * b - c ∈ seq`, returning `true` immediately when `2 * b < c`
(`2 * b - c < 0`), and returning `true` after `k = 0`. -/
def isValidDecreasingAux (seq : List ℕ) (c : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    match seq[k + 1]? with
    | none => true
    | some b =>
      if c ≤ 2 * b ∧ 2 * b - c ∈ seq then false
      else if 2 * b < c then true
      else isValidDecreasingAux seq c k

/-- Decreasing-order greedy validity check matching the Python `is_valid(c)` loop over
`i = 0, ..., seq.length - 2` (`b = seq[seq.length - 1 - i]`, intentionally skipping `seq[0]`). -/
def isValidDecreasing (seq : List ℕ) (c : ℕ) : Bool :=
  isValidDecreasingAux seq c (seq.length - 1)

/-- Definitional unfolding of `isValidDecreasing`. -/
theorem isValidDecreasing_def (seq : List ℕ) (c : ℕ) :
    isValidDecreasing seq c = isValidDecreasingAux seq c (seq.length - 1) := rfl

/-- On the empty prefix, `isValidDecreasing` returns `true`. -/
@[simp]
theorem isValidDecreasing_nil (c : ℕ) : isValidDecreasing [] c = true := rfl

/-- On any singleton prefix `[x]`, `isValidDecreasing [x] c = true` because `range(len(seq) - 1)`
is empty. -/
@[simp]
theorem isValidDecreasing_singleton (x c : ℕ) : isValidDecreasing [x] c = true := rfl

private lemma isValidDecreasingAux_eq_true_iff {seq : List ℕ} {c k : ℕ}
    (hmono : seq.Pairwise (· < ·)) (h0 : seq[0]? = some 0) (hc : 0 < c)
    (hk : k < seq.length) :
    isValidDecreasingAux seq c k = true ↔
      ∀ (j : ℕ) (_ : j ≤ k),
        ¬ (c ≤ 2 * (seq[j]'(by omega)) ∧ 2 * (seq[j]'(by omega)) - c ∈ seq) := by
  have hmono_idx := List.pairwise_iff_getElem.mp hmono
  induction k with
  | zero =>
    have hget0 : seq[0]'hk = 0 := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h0)
    simp only [isValidDecreasingAux, true_iff, Nat.le_zero_eq]
    rintro _ rfl
    rw [hget0]; omega
  | succ k ih =>
    simp only [isValidDecreasingAux, List.getElem?_eq_getElem hk]
    split_ifs with hbad hcut
    · simp only [false_iff]
      exact fun hall ↦ hall (k + 1) le_rfl hbad
    · simp only [true_iff]
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hj_lt
      · omega
      · have := hmono_idx j (k + 1) (by omega) hk hj_lt
        omega
    · exact (ih (Nat.lt_of_succ_lt hk)).trans
        ⟨fun h j hj ↦ (eq_or_lt_of_le hj).elim (fun hjk ↦ hjk ▸ hbad)
          (fun hlt ↦ h j (Nat.lt_succ_iff.mp hlt)),
          fun h j hj ↦ h j (Nat.le_succ_of_le hj)⟩

/-- **Exactness of decreasing search with early negative cutoff**: for any strictly increasing
list `seq` starting at `0` (`seq[0]? = some 0`) and any positive candidate `0 < c`,
`isValidDecreasing seq c` equals the full lookup test `isValidLookup seq c`. Both skipping
`seq[0] = 0` (`2 * 0 - (c : ℤ) < 0`) and halting with `true` when `2 * b < c` (`b' < b` implies
`2 * b' < c`) preserve exactness. -/
theorem isValidDecreasing_eq_isValidLookup {seq : List ℕ} {c : ℕ}
    (hmono : seq.Pairwise (· < ·)) (h0 : seq[0]? = some 0) (hc : 0 < c) :
    isValidDecreasing seq c = isValidLookup seq c := by
  have hlen : 1 ≤ seq.length := by rcases seq with _ | ⟨_, _⟩ <;> simp_all
  rw [Bool.eq_iff_iff, isValidDecreasing,
    isValidDecreasingAux_eq_true_iff hmono h0 hc (by omega : seq.length - 1 < seq.length),
    isValidLookup_eq_true_iff]
  refine ⟨fun h b hb ↦ ?_, fun h j _ ↦ h _ (List.getElem_mem _)⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  exact h j (by omega)

/-- Specialization of `isValidDecreasing_eq_isValidLookup` when `c` strictly exceeds all elements
of `seq` (which automatically forces `0 < c` since `0 ∈ seq`). -/
theorem isValidDecreasing_eq_isValidLookup_of_forall_lt {seq : List ℕ} {c : ℕ}
    (hmono : seq.Pairwise (· < ·)) (h0 : seq[0]? = some 0) (hc : ∀ x ∈ seq, x < c) :
    isValidDecreasing seq c = isValidLookup seq c := by
  have hc_pos : 0 < c := by
    rcases seq with _ | ⟨x, xs⟩
    · simp at h0
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0 ▸ hc x List.mem_cons_self
  exact isValidDecreasing_eq_isValidLookup hmono h0 hc_pos

/-- **Bridge from `isValidDecreasing` to `StanleySequence.IsExt`**: for any strictly increasing
prefix `seq` with `seq[0]? = some 0` and candidate `c` exceeding every element of `seq`,
`isValidDecreasing seq c = true` holds if and only if `c` is a valid greedy extension of `seq` at
length `seq.length`. -/
theorem isValidDecreasing_eq_true_iff_isExt {seq : List ℕ} {c : ℕ}
    (hmono : seq.Pairwise (· < ·)) (h0 : seq[0]? = some 0) (hc : ∀ x ∈ seq, x < c) :
    isValidDecreasing seq c = true ↔
      StanleySequence.IsExt (fun i ↦ seq.getD i 0) seq.length c := by
  rw [isValidDecreasing_eq_isValidLookup_of_forall_lt hmono h0 hc, isValidLookup_eq_true_iff,
    StanleySequence.isExt_iff]
  have hmono_idx := List.pairwise_iff_getElem.mp hmono
  have hgetD {k : ℕ} (hk : k < seq.length) : seq.getD k 0 = seq[k] := by
    simp [List.getD, List.getElem?_eq_getElem hk]
  refine ⟨fun h ↦ ⟨fun i hi ↦ hgetD hi ▸ hc seq[i] (List.getElem_mem hi),
      fun i hi j hj _ hprog ↦ ?_⟩,
    fun ⟨_, hnoap⟩ b hb ⟨hle, hmem⟩ ↦ ?_⟩
  · rw [hgetD hi, hgetD hj] at hprog
    exact h seq[j] (List.getElem_mem hj) ⟨by omega, by
      have hsub : 2 * seq[j] - c = seq[i] := by omega
      exact hsub ▸ List.getElem_mem hi⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    have hbj : seq[j] < c := hc seq[j] (List.getElem_mem hj)
    have hij : i < j := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hji
      · omega
      · have := hmono_idx j i hj hi hji; omega
    exact hnoap i hi j hj hij (by rw [hgetD hi, hgetD hj]; omega)

/-- **Bridge from `isValidDecreasing` to `ThreeAPFree` insertion**: if `seq` is strictly
increasing, starts at `0`, has `ThreeAPFree` underlying set, and `c` strictly exceeds all elements
of `seq`, then `isValidDecreasing seq c = true` if and only if `insert c {x | x ∈ seq}` is
`ThreeAPFree`. -/
theorem isValidDecreasing_eq_true_iff_threeAPFree_insert {seq : List ℕ} {c : ℕ}
    (hmono : seq.Pairwise (· < ·)) (h0 : seq[0]? = some 0)
    (hfree : ThreeAPFree {x : ℕ | x ∈ seq}) (hc : ∀ x ∈ seq, x < c) :
    isValidDecreasing seq c = true ↔ ThreeAPFree (insert c {x : ℕ | x ∈ seq}) := by
  rw [isValidDecreasing_eq_isValidLookup_of_forall_lt hmono h0 hc, isValidLookup_eq_true_iff]
  refine ⟨fun h x hx y hy z hz hprog ↦ ?_, fun hins b hb ⟨hle, hsub⟩ ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at hx hy hz
    rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · rfl
    · rfl
    · have := hc y hy; omega
    · have hsub : 2 * y - x = z := by omega
      exact (h y hy ⟨by omega, hsub ▸ hz⟩).elim
    · have := hc x hx; omega
    · have := hc x hx; have := hc z hz; omega
    · have hsub : 2 * y - z = x := by omega
      exact (h y hy ⟨by omega, hsub ▸ hx⟩).elim
    · exact hfree hx hy hz hprog
  · have heq := hins (a := 2 * b - c) (Set.mem_insert_of_mem c hsub)
      (b := b) (Set.mem_insert_of_mem c hb) (c := c) (Set.mem_insert c _) (by omega)
    have := hc b hb
    omega

private lemma le_foldr_max {seq : List ℕ} {x : ℕ} (hx : x ∈ seq) : x ≤ seq.foldr max 0 := by
  induction seq with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
      (fun h ↦ (ih h).trans (le_max_right _ _))

/-- Any candidate `c` strictly exceeding twice the maximum element of `seq` passes
`isValidDecreasing` on the first check (or vacuously when `seq.length ≤ 1`). -/
theorem isValidDecreasing_eq_true_of_gt_two_mul_max {seq : List ℕ} {c : ℕ}
    (hc : 2 * seq.foldr max 0 < c) : isValidDecreasing seq c = true := by
  rw [isValidDecreasing]
  rcases h : seq.length - 1 with _ | k
  · rfl
  · have hlt : k + 1 < seq.length := by omega
    have hmax := le_foldr_max (List.getElem_mem hlt)
    simp only [isValidDecreasingAux, List.getElem?_eq_getElem hlt]
    split_ifs <;> first | rfl | omega

/-- Structural candidate search loop with explicit step fuel `fuel`. -/
def findNextValidAux (seq : List ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | fuel + 1, c =>
    if isValidDecreasing seq c then c else findNextValidAux seq fuel (c + 1)

/-- Inner greedy candidate search loop: starting from `c`, increments `c` by `1` until
`isValidDecreasing seq c = true`. -/
def findNextValidDecreasing (seq : List ℕ) (c : ℕ) : ℕ :=
  findNextValidAux seq (2 * seq.foldr max 0 + 1 - c) c

private lemma findNextValidAux_spec (seq : List ℕ) (fuel c : ℕ)
    (hfuel : 2 * seq.foldr max 0 + 1 - c ≤ fuel) :
    c ≤ findNextValidAux seq fuel c ∧
      isValidDecreasing seq (findNextValidAux seq fuel c) = true ∧
      ∀ d, c ≤ d → d < findNextValidAux seq fuel c → isValidDecreasing seq d = false := by
  induction fuel generalizing c with
  | zero =>
    dsimp only [findNextValidAux]
    exact ⟨le_rfl, isValidDecreasing_eq_true_of_gt_two_mul_max (by omega), fun _ hcd hd ↦ by omega⟩
  | succ fuel ih =>
    simp only [findNextValidAux]
    split_ifs with hval
    · exact ⟨le_rfl, hval, fun _ hcd hd ↦ by omega⟩
    · obtain ⟨hle, hvalid, hmin⟩ := ih (c + 1) (by omega)
      refine ⟨by omega, hvalid, fun d hcd hd ↦ ?_⟩
      rcases eq_or_lt_of_le hcd with rfl | hlt
      · exact Bool.eq_false_iff.mpr hval
      · exact hmin d (by omega) hd

/-- Exact characterization of `findNextValidDecreasing seq c = v`. -/
theorem findNextValidDecreasing_eq_iff {seq : List ℕ} {c v : ℕ} :
    findNextValidDecreasing seq c = v ↔
      c ≤ v ∧ isValidDecreasing seq v = true ∧
        ∀ d, c ≤ d → d < v → isValidDecreasing seq d = false := by
  have hspec := findNextValidAux_spec seq (2 * seq.foldr max 0 + 1 - c) c le_rfl
  refine ⟨fun h ↦ h ▸ hspec, fun ⟨hcv, hval, hmin⟩ ↦ ?_⟩
  rcases lt_trichotomy (findNextValidDecreasing seq c) v with hlt | heq | hgt
  · have hfalse := hmin _ hspec.1 hlt
    simp [hspec.2.1] at hfalse
  · exact heq
  · have hfalse := hspec.2.2 v hcv hgt
    simp [hval] at hfalse

/-- Outer greedy extension loop executing `steps` greedy appends starting from `seq`. -/
def stanleyTwoSeedSteps (seq : List ℕ) : ℕ → List ℕ
  | 0 => seq
  | steps + 1 =>
    stanleyTwoSeedSteps (seq ++ [findNextValidDecreasing seq (seq.getLastD 0 + 1)]) steps

/-- Executable two-seed Stanley prefix generator matching `stanley_sequence_two_seed(n0, max_len)`:
returns `([0, n₀]).take maxLen` when `maxLen < 2`, and runs `maxLen - 2` greedy extension steps
from `[0, n₀]` when `2 ≤ maxLen`. -/
def stanleyTwoSeedList (n₀ maxLen : ℕ) : List ℕ :=
  if maxLen < 2 then ([0, n₀] : List ℕ).take maxLen else stanleyTwoSeedSteps [0, n₀] (maxLen - 2)

/-- Definitional unfolding of `stanleyTwoSeedList`. -/
theorem stanleyTwoSeedList_def (n₀ maxLen : ℕ) :
    stanleyTwoSeedList n₀ maxLen =
      if maxLen < 2 then ([0, n₀] : List ℕ).take maxLen
      else stanleyTwoSeedSteps [0, n₀] (maxLen - 2) := rfl

private lemma length_stanleyTwoSeedSteps (seq : List ℕ) (steps : ℕ) :
    (stanleyTwoSeedSteps seq steps).length = seq.length + steps := by
  induction steps generalizing seq with
  | zero => simp [stanleyTwoSeedSteps]
  | succ steps ih =>
    simp only [stanleyTwoSeedSteps, ih, List.length_append, List.length_singleton]
    omega

private lemma stanleyTwoSeedSteps_succ (seq : List ℕ) (steps : ℕ) :
    stanleyTwoSeedSteps seq (steps + 1) =
      stanleyTwoSeedSteps seq steps ++
        [findNextValidDecreasing (stanleyTwoSeedSteps seq steps)
          ((stanleyTwoSeedSteps seq steps).getLastD 0 + 1)] := by
  induction steps generalizing seq with
  | zero => rfl
  | succ steps ih => exact ih (seq ++ [findNextValidDecreasing seq (seq.getLastD 0 + 1)])

/-- For `2 ≤ m`, extending `stanleyTwoSeedList n₀` from `m` to `m + 1` appends the next valid
decreasing-search candidate. -/
theorem stanleyTwoSeedList_succ_of_two_le {n₀ m : ℕ} (hm : 2 ≤ m) :
    stanleyTwoSeedList n₀ (m + 1) =
      stanleyTwoSeedList n₀ m ++
        [findNextValidDecreasing (stanleyTwoSeedList n₀ m)
          ((stanleyTwoSeedList n₀ m).getLastD 0 + 1)] := by
  rw [stanleyTwoSeedList_def n₀ (m + 1), stanleyTwoSeedList_def n₀ m]
  split_ifs
  · omega
  · omega
  · omega
  · rw [show m + 1 - 2 = (m - 2) + 1 by omega]
    exact stanleyTwoSeedSteps_succ [0, n₀] (m - 2)

/-- `stanleyTwoSeedList n₀ maxLen` has length `maxLen` for all `n₀, maxLen : ℕ`. -/
@[simp, grind =]
theorem length_stanleyTwoSeedList (n₀ maxLen : ℕ) :
    (stanleyTwoSeedList n₀ maxLen).length = maxLen := by
  rw [stanleyTwoSeedList]
  split_ifs with hlt
  · simp; omega
  · rw [length_stanleyTwoSeedSteps]; simp; omega

private lemma list_ofFn_succ {α : Type*} (f : ℕ → α) (m : ℕ) :
    List.ofFn (fun i : Fin (m + 1) ↦ f i) =
      List.ofFn (fun i : Fin m ↦ f i) ++ [f m] := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  simp only [List.getElem_ofFn]
  rcases (by simp at hk1; omega : k < m ∨ k = m) with hlt | rfl
  · rw [List.getElem_append_left (by simpa using hlt)]; simp
  · rw [List.getElem_append_right (by simp)]; simp

private lemma getLastD_ofFn_succ (f : ℕ → ℕ) (m : ℕ) :
    (List.ofFn (fun i : Fin (m + 1) ↦ f i)).getLastD 0 = f m := by
  rw [list_ofFn_succ, List.getLastD_concat]

/-- **Exactness of `stanleyTwoSeedList`**: for `0 < n₀` and every `maxLen : ℕ`,
`stanleyTwoSeedList n₀ maxLen` equals `[twoSeed n₀ 0, ..., twoSeed n₀ (maxLen - 1)]`. -/
theorem stanleyTwoSeedList_eq_ofFn {n₀ : ℕ} (hn₀ : 0 < n₀) (maxLen : ℕ) :
    stanleyTwoSeedList n₀ maxLen =
      List.ofFn (fun i : Fin maxLen ↦ StanleySequence.twoSeed n₀ i) := by
  rcases maxLen with _ | _ | m
  · rfl
  · simp [stanleyTwoSeedList]
  · induction m with
    | zero =>
      refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
      rcases (by simp at hk1; omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp [stanleyTwoSeedList, stanleyTwoSeedSteps]
      · simp [stanleyTwoSeedList, stanleyTwoSeedSteps, StanleySequence.twoSeed_one hn₀]
    | succ m ih =>
      rw [stanleyTwoSeedList_succ_of_two_le (by omega), ih,
        list_ofFn_succ (StanleySequence.twoSeed n₀) (m + 2)]
      congr 1; congr 1
      let l := List.ofFn (fun i : Fin (m + 2) ↦ StanleySequence.twoSeed n₀ i)
      have hl_len : l.length = m + 2 := List.length_ofFn
      have hl_get {i : ℕ} (hi : i < l.length) : l[i] = StanleySequence.twoSeed n₀ i :=
        List.getElem_ofFn hi
      have hl_mono : l.Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
          rw [hl_get hi, hl_get hj]; exact StanleySequence.strictMono_twoSeed n₀ hij
      have hl0 : l[0]? = some 0 := by
        rw [List.getElem?_eq_getElem (by omega), hl_get (by omega), StanleySequence.twoSeed_zero]
      have hlast : l.getLastD 0 = StanleySequence.twoSeed n₀ (m + 1) :=
        getLastD_ofFn_succ (StanleySequence.twoSeed n₀) (m + 1)
      have hlt_of_ge {c : ℕ} (hc : StanleySequence.twoSeed n₀ (m + 1) + 1 ≤ c) :
          ∀ x ∈ l, x < c := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hle_last := (StanleySequence.strictMono_twoSeed n₀).monotone (by omega : i ≤ m + 1)
        rw [hl_get hi]; omega
      have hcongr : ∀ i < m + 2, l.getD i 0 = StanleySequence.twoSeed n₀ i := by
        intro i hi
        have hi' : i < l.length := by omega
        rw [List.getD, List.getElem?_eq_getElem hi', Option.getD_some, hl_get hi']
      change findNextValidDecreasing l (l.getLastD 0 + 1) = StanleySequence.twoSeed n₀ (m + 2)
      rw [hlast, findNextValidDecreasing_eq_iff,
        StanleySequence.twoSeed_of_two_le hn₀ (by omega : 2 ≤ m + 2)]
      have hspec := StanleySequence.next_spec (StanleySequence.twoSeed n₀) (m + 2)
      have hgt_prev := hspec.lt (by omega : m + 1 < m + 2)
      refine ⟨by omega, ?_, fun d hd_ge hd_lt ↦ ?_⟩
      · rw [isValidDecreasing_eq_true_iff_isExt hl_mono hl0 (hlt_of_ge (by omega)),
          hl_len, StanleySequence.isExt_congr hcongr]
        exact hspec
      · rw [Bool.eq_false_iff, Ne,
          isValidDecreasing_eq_true_iff_isExt hl_mono hl0 (hlt_of_ge hd_ge),
          hl_len, StanleySequence.isExt_congr hcongr]
        exact StanleySequence.not_isExt_of_lt_next hd_lt

/-- Pointwise agreement of `stanleyTwoSeedList n₀ maxLen` with `StanleySequence.twoSeed n₀` for
every `0 < n₀` and `k < maxLen` (including `2 ≤ maxLen`). -/
@[simp, grind =]
theorem getElem_stanleyTwoSeedList {n₀ maxLen k : ℕ} (hn₀ : 0 < n₀) (hk : k < maxLen) :
    (stanleyTwoSeedList n₀ maxLen)[k]'(by rw [length_stanleyTwoSeedList]; exact hk) =
      StanleySequence.twoSeed n₀ k := by
  simp [stanleyTwoSeedList_eq_ofFn hn₀ maxLen]

/-- Decidable finite-prefix certification for `StanleySequence.twoSeed n₀` via
`isValidDecreasing` (reducing `StanleySequence.twoSeed_eq_of_prefix_cert` from quadratic `IsExt`
checks to linear decreasing-order checks). -/
theorem twoSeed_eq_of_decreasing_prefix_cert {n₀ : ℕ} (hn₀ : 0 < n₀) (l : List ℕ)
    (hlen : 2 ≤ l.length) (hmono : l.Pairwise (· < ·))
    (h0 : l[0]'(by omega) = 0) (h1 : l[1]'(by omega) = n₀)
    (hstep : ∀ m (hm : m < l.length), 2 ≤ m →
      isValidDecreasing (l.take m) (l[m]'hm) = true ∧
        ∀ c < l[m]'hm, l[m - 1]'(by omega) < c → isValidDecreasing (l.take m) c = false)
    {k : ℕ} (hk : k < l.length) :
    StanleySequence.twoSeed n₀ k = l[k]'hk := by
  refine StanleySequence.twoSeed_eq_of_prefix_cert hn₀ l hlen h0 h1 (fun m hm hm2 ↦ ?_) hk
  have hmono_idx := List.pairwise_iff_getElem.mp hmono
  have htake_len : (l.take m).length = m := List.length_take_of_le hm.le
  have htake_mono : (l.take m).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      rw [List.getElem_take, List.getElem_take]; exact hmono_idx i j (by omega) (by omega) hij
  have htake0 : (l.take m)[0]? = some 0 := by
    rw [List.getElem?_eq_getElem (by omega : 0 < (l.take m).length), List.getElem_take]
    exact congrArg some h0
  have hlt_take {c : ℕ} (hc : l[m - 1]'(by omega) < c) : ∀ x ∈ l.take m, x < c := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    rcases (by omega : i < m - 1 ∨ i = m - 1) with hi_lt | rfl
    · exact (hmono_idx i (m - 1) (by omega) (by omega) hi_lt).trans hc
    · exact hc
  have hcongr : ∀ i < m, (l.take m).getD i 0 = l.getD i 0 := by
    intro i hi
    have hi_take : i < (l.take m).length := by omega
    have hi_l : i < l.length := hi.trans hm
    rw [List.getD, List.getD, List.getElem?_eq_getElem hi_take, List.getElem?_eq_getElem hi_l,
      Option.getD_some, Option.getD_some, List.getElem_take]
  obtain ⟨hval, hmin⟩ := hstep m hm hm2
  refine ⟨?_, fun c hc_lt hc_gt ↦ ?_⟩
  · have hlm_gt : l[m - 1]'(by omega) < l[m]'hm := hmono_idx (m - 1) m (by omega) hm (by omega)
    have hext := (isValidDecreasing_eq_true_iff_isExt htake_mono htake0 (hlt_take hlm_gt)).mp hval
    rw [htake_len, StanleySequence.isExt_congr hcongr] at hext
    exact hext
  · have hnot : ¬ (isValidDecreasing (l.take m) c = true) := by simp [hmin c hc_lt hc_gt]
    rw [isValidDecreasing_eq_true_iff_isExt htake_mono htake0 (hlt_take hc_gt),
      htake_len, StanleySequence.isExt_congr hcongr] at hnot
    exact hnot

end DecreasingGreedy

/-! ### Consecutive-Pair First-Iteration Rejection and Algorithmic Step Complexity -/

section ProbeComplexity

/-- Structural probe counter for `isValidDecreasingAux`. -/
def decreasingProbeCountAux (seq : List ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    match seq[k + 1]? with
    | none => 0
    | some b =>
      if c ≤ 2 * b ∧ 2 * b - c ∈ seq then 1
      else if 2 * b < c then 1
      else 1 + decreasingProbeCountAux seq c k

/-- Exact number of inner-loop iterations `b = seq[seq.length - 1 - i]` inspected by
`isValidDecreasing seq c` before returning `true` or `false`. -/
def decreasingProbeCount (seq : List ℕ) (c : ℕ) : ℕ :=
  decreasingProbeCountAux seq c (seq.length - 1)

/-- Definitional unfolding of `decreasingProbeCount`. -/
theorem decreasingProbeCount_def (seq : List ℕ) (c : ℕ) :
    decreasingProbeCount seq c = decreasingProbeCountAux seq c (seq.length - 1) := rfl

private lemma decreasingProbeCountAux_le (seq : List ℕ) (c k : ℕ) :
    decreasingProbeCountAux seq c k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [decreasingProbeCountAux]
    cases seq[k + 1]? with
    | none => exact Nat.zero_le _
    | some b => dsimp only; split_ifs <;> omega

/-- `decreasingProbeCount seq c` never exceeds `seq.length - 1`. -/
theorem decreasingProbeCount_le_length_sub_one (seq : List ℕ) (c : ℕ) :
    decreasingProbeCount seq c ≤ seq.length - 1 :=
  decreasingProbeCountAux_le seq c (seq.length - 1)

/-- Whenever `2 ≤ seq.length`, `1 ≤ decreasingProbeCount seq c`. -/
theorem decreasingProbeCount_pos {seq : List ℕ} (hlen : 2 ≤ seq.length) (c : ℕ) :
    1 ≤ decreasingProbeCount seq c := by
  have hlt : (seq.length - 2) + 1 < seq.length := by omega
  rw [decreasingProbeCount, show seq.length - 1 = (seq.length - 2) + 1 by omega]
  simp only [decreasingProbeCountAux, List.getElem?_eq_getElem hlt]
  split_ifs <;> omega

/-- Structural upward validity loop scanning `rest` from left to right against `fullSeq`. -/
def isValidIncreasingAux (fullSeq : List ℕ) (c : ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest =>
    if c ≤ 2 * b ∧ 2 * b - c ∈ fullSeq then false
    else isValidIncreasingAux fullSeq c rest

/-- Upward greedy validity check scanning `seq` from index `0`. -/
def isValidIncreasing (seq : List ℕ) (c : ℕ) : Bool := isValidIncreasingAux seq c seq

/-- Definitional unfolding of `isValidIncreasing`. -/
theorem isValidIncreasing_def (seq : List ℕ) (c : ℕ) :
    isValidIncreasing seq c = isValidIncreasingAux seq c seq := rfl

/-- Upward search `isValidIncreasing` agrees unconditionally with `isValidLookup`. -/
theorem isValidIncreasing_eq_isValidLookup (seq : List ℕ) (c : ℕ) :
    isValidIncreasing seq c = isValidLookup seq c := by
  have haux (rest : List ℕ) : isValidIncreasingAux seq c rest = true ↔
      ∀ b ∈ rest, ¬ (c ≤ 2 * b ∧ 2 * b - c ∈ seq) := by
    induction rest with
    | nil => simp [isValidIncreasingAux]
    | cons b rest ih =>
      simp only [isValidIncreasingAux, List.mem_cons, forall_eq_or_imp]
      split_ifs with hbad <;> simp [hbad, ih]
  rw [Bool.eq_iff_iff, isValidIncreasing, haux, isValidLookup_eq_true_iff]

/-- Structural upward probe counter scanning `rest` from left to right against `fullSeq`. -/
def increasingProbeCountAux (fullSeq : List ℕ) (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: rest =>
    if c ≤ 2 * b ∧ 2 * b - c ∈ fullSeq then 1
    else 1 + increasingProbeCountAux fullSeq c rest

/-- Exact number of elements `b = seq[i]` inspected upward from `i = 0` before finding a 3-AP
witness `c ≤ 2 * b ∧ 2 * b - c ∈ seq`, or `seq.length` if `c` is valid. -/
def increasingProbeCount (seq : List ℕ) (c : ℕ) : ℕ := increasingProbeCountAux seq c seq

/-- Definitional unfolding of `increasingProbeCount`. -/
theorem increasingProbeCount_def (seq : List ℕ) (c : ℕ) :
    increasingProbeCount seq c = increasingProbeCountAux seq c seq := rfl

/-- `increasingProbeCount seq c` is bounded above by `seq.length`. -/
theorem increasingProbeCount_le_length (seq : List ℕ) (c : ℕ) :
    increasingProbeCount seq c ≤ seq.length := by
  suffices ∀ rest : List ℕ, increasingProbeCountAux seq c rest ≤ rest.length from this seq
  intro rest
  induction rest with
  | nil => exact le_rfl
  | cons b rest ih =>
    simp only [increasingProbeCountAux, List.length_cons]
    split_ifs <;> omega

/-- When `isValidLookup seq c = true`, upward search inspects all `seq.length` elements. -/
theorem increasingProbeCount_eq_length_of_isValidLookup {seq : List ℕ} {c : ℕ}
    (hval : isValidLookup seq c = true) :
    increasingProbeCount seq c = seq.length := by
  suffices ∀ rest : List ℕ, (∀ b ∈ rest, ¬ (c ≤ 2 * b ∧ 2 * b - c ∈ seq)) →
      increasingProbeCountAux seq c rest = rest.length from
    this seq (isValidLookup_eq_true_iff.mp hval)
  intro rest
  induction rest with
  | nil => exact fun _ ↦ rfl
  | cons b rest ih =>
    intro h
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [increasingProbeCountAux, h.1, ↓reduceIte, ih h.2, List.length_cons]
    omega

/-- Whenever `seq` has length `≥ 2` and ends with consecutive integers `(m, m + 1)`, `m + 2` is
rejected by `isValidDecreasing`. -/
theorem isValidDecreasing_add_two_of_consecutive_last {seq : List ℕ} {m : ℕ}
    (hlen : 2 ≤ seq.length) (hprev : seq[seq.length - 2]'(by omega) = m)
    (hlast : seq[seq.length - 1]'(by omega) = m + 1) :
    isValidDecreasing seq (m + 2) = false := by
  have hmem_m : m ∈ seq := hprev ▸ List.getElem_mem (by omega)
  have hsub : 2 * (m + 1) - (m + 2) = m := by omega
  have hlt_len : (seq.length - 2) + 1 < seq.length := by omega
  have hget : seq[(seq.length - 2) + 1]? = some (m + 1) := by
    rw [List.getElem?_eq_getElem hlt_len]
    exact congrArg some (by simpa [show (seq.length - 2) + 1 = seq.length - 1 by omega] using hlast)
  rw [isValidDecreasing, show seq.length - 1 = (seq.length - 2) + 1 by omega]
  simp only [isValidDecreasingAux, hget]
  split_ifs with hbad
  · rfl
  · exact (hbad ⟨by omega, by rw [hsub]; exact hmem_m⟩).elim
  · exact (hbad ⟨by omega, by rw [hsub]; exact hmem_m⟩).elim

/-- **First-iteration rejection of `m + 2` after consecutive `(m, m + 1)`**: if `seq` has length
`≥ 2` and ends with `(m, m + 1)`, `isValidDecreasing seq (m + 2)` halts after inspecting only `1`
element (`b = m + 1`, where `2 * (m + 1) - (m + 2) = m ∈ seq`). -/
theorem decreasingProbeCount_add_two_of_consecutive_last {seq : List ℕ} {m : ℕ}
    (hlen : 2 ≤ seq.length) (hprev : seq[seq.length - 2]'(by omega) = m)
    (hlast : seq[seq.length - 1]'(by omega) = m + 1) :
    decreasingProbeCount seq (m + 2) = 1 := by
  have hmem_m : m ∈ seq := hprev ▸ List.getElem_mem (by omega)
  have hsub : 2 * (m + 1) - (m + 2) = m := by omega
  have hlt_len : (seq.length - 2) + 1 < seq.length := by omega
  have hget : seq[(seq.length - 2) + 1]? = some (m + 1) := by
    rw [List.getElem?_eq_getElem hlt_len]
    exact congrArg some (by simpa [show (seq.length - 2) + 1 = seq.length - 1 by omega] using hlast)
  rw [decreasingProbeCount, show seq.length - 1 = (seq.length - 2) + 1 by omega]
  simp only [decreasingProbeCountAux, hget]
  split_ifs with hbad
  · rfl
  · exact (hbad ⟨by omega, by rw [hsub]; exact hmem_m⟩).elim
  · exact (hbad ⟨by omega, by rw [hsub]; exact hmem_m⟩).elim

private lemma increasingProbeCountAux_ge_filter_add_one (fullSeq : List ℕ) (c : ℕ) :
    ∀ rest : List ℕ, rest.Pairwise (· < ·) → (∃ x ∈ rest, c ≤ 2 * x) →
      (rest.filter (fun b ↦ decide (2 * b < c))).length + 1 ≤
        increasingProbeCountAux fullSeq c rest := by
  intro rest
  induction rest with
  | nil => rintro _ ⟨_, hx, _⟩; simp at hx
  | cons b tl ih =>
    intro hmono hex
    obtain ⟨hb_lt, htl_mono⟩ := List.pairwise_cons.mp hmono
    by_cases hlt : 2 * b < c
    · have hex_tl : ∃ x ∈ tl, c ≤ 2 * x := by
        rcases hex with ⟨x, hx, hcx⟩
        rcases List.mem_cons.mp hx with rfl | hxtl
        · omega
        · exact ⟨x, hxtl, hcx⟩
      have hrec := ih htl_mono hex_tl
      have hnle : ¬ (c ≤ 2 * b ∧ 2 * b - c ∈ fullSeq) := fun h ↦ by omega
      simp only [List.filter_cons, decide_eq_true hlt, ↓reduceIte, List.length_cons,
        increasingProbeCountAux, hnle]
      omega
    · have hnil : (b :: tl).filter (fun x ↦ decide (2 * x < c)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hy with rfl | hytl
        · omega
        · have := hb_lt y hytl; omega
      rw [hnil]
      simp only [List.length_nil, zero_add, increasingProbeCountAux]
      split_ifs <;> omega

/-- **Upward wasted-probe lower bound for `m + 2` after consecutive `(m, m + 1)`**: for any
strictly increasing prefix `seq` of length `≥ 2` ending in `(m, m + 1)`, `isValidIncreasing`
rejects `m + 2`, while upward search from `0` must inspect every element `b ∈ seq` with
`2 * b < m + 2` (`2 * b - (m + 2) < 0`) plus at least one further element. -/
theorem increasingProbeCount_add_two_of_consecutive_last {seq : List ℕ} {m : ℕ}
    (hmono : seq.Pairwise (· < ·)) (hlen : 2 ≤ seq.length)
    (hprev : seq[seq.length - 2]'(by omega) = m)
    (hlast : seq[seq.length - 1]'(by omega) = m + 1) :
    isValidIncreasing seq (m + 2) = false ∧
      (seq.filter (fun b ↦ decide (2 * b < m + 2))).length + 1 ≤
        increasingProbeCount seq (m + 2) := by
  have hmem_m : m ∈ seq := hprev ▸ List.getElem_mem (by omega)
  have hmem_m1 : m + 1 ∈ seq := hlast ▸ List.getElem_mem (by omega)
  have hsub : 2 * (m + 1) - (m + 2) = m := by omega
  refine ⟨?_, increasingProbeCountAux_ge_filter_add_one seq (m + 2) seq hmono
    ⟨m + 1, hmem_m1, by omega⟩⟩
  rw [isValidIncreasing_eq_isValidLookup, isValidLookup_eq_false_iff]
  exact ⟨m + 1, hmem_m1, by omega, by rw [hsub]; exact hmem_m⟩

/-- Strict separation `decreasingProbeCount seq (m + 2) < increasingProbeCount seq (m + 2)` on
every strictly increasing prefix `seq` starting with `0` and ending with `(m, m + 1)`. -/
theorem decreasingProbeCount_lt_increasingProbeCount_add_two_of_consecutive_last
    {seq : List ℕ} {m : ℕ} (hmono : seq.Pairwise (· < ·)) (h0 : seq[0]? = some 0)
    (hlen : 2 ≤ seq.length) (hprev : seq[seq.length - 2]'(by omega) = m)
    (hlast : seq[seq.length - 1]'(by omega) = m + 1) :
    decreasingProbeCount seq (m + 2) < increasingProbeCount seq (m + 2) := by
  rw [decreasingProbeCount_add_two_of_consecutive_last hlen hprev hlast]
  have hmem0 : 0 ∈ seq := by
    rcases seq with _ | ⟨x, xs⟩
    · simp at h0
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0 ▸ List.mem_cons_self
  have hpos_filt : 1 ≤ (seq.filter (fun b ↦ decide (2 * b < m + 2))).length :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem0, by simp⟩)
  have hge := (increasingProbeCount_add_two_of_consecutive_last hmono hlen hprev hlast).2
  omega

/-- On `[0, m, m + 1]` with `3 ≤ m`, upward search inspects all `3` elements before rejecting
`m + 2`. -/
theorem increasingProbeCount_zero_pair_succ {m : ℕ} (hm : 3 ≤ m) :
    increasingProbeCount [0, m, m + 1] (m + 2) = 3 := by
  simp only [increasingProbeCount, increasingProbeCountAux, List.mem_cons, List.not_mem_nil,
    or_false]
  split_ifs <;> omega

/-- Set of candidate integers `c` tested by the inner `while True` loop of
`stanleyTwoSeedList` when extending from length `m` to `m + 1`. -/
def stepCandidates (n₀ m : ℕ) : Finset ℕ :=
  let pref := stanleyTwoSeedList n₀ m
  let start := pref.getLastD 0 + 1
  Finset.Icc start (findNextValidDecreasing pref start)

/-- Definitional unfolding of `stepCandidates`. -/
theorem stepCandidates_def (n₀ m : ℕ) :
    stepCandidates n₀ m =
      Finset.Icc ((stanleyTwoSeedList n₀ m).getLastD 0 + 1)
        (findNextValidDecreasing (stanleyTwoSeedList n₀ m)
          ((stanleyTwoSeedList n₀ m).getLastD 0 + 1)) := rfl

/-- For `0 < n₀` and `2 ≤ m`, step `m` tests `[twoSeed n₀ (m - 1) + 1, twoSeed n₀ m]`. -/
theorem stepCandidates_eq_Icc {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 2 ≤ m) :
    stepCandidates n₀ m =
      Finset.Icc (StanleySequence.twoSeed n₀ (m - 1) + 1) (StanleySequence.twoSeed n₀ m) := by
  have hlast : (stanleyTwoSeedList n₀ m).getLastD 0 = StanleySequence.twoSeed n₀ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [stanleyTwoSeedList_eq_ofFn hn₀ (k + 1), getLastD_ofFn_succ]
    rfl
  have hnext :
      findNextValidDecreasing (stanleyTwoSeedList n₀ m)
          ((stanleyTwoSeedList n₀ m).getLastD 0 + 1) =
        StanleySequence.twoSeed n₀ m := by
    have hsucc := stanleyTwoSeedList_succ_of_two_le (n₀ := n₀) hm
    have hget := getElem_stanleyTwoSeedList (maxLen := m + 1) (k := m) hn₀ (Nat.lt_succ_self m)
    have happ :
        (stanleyTwoSeedList n₀ (m + 1))[m]'(by simp) =
          findNextValidDecreasing (stanleyTwoSeedList n₀ m)
            ((stanleyTwoSeedList n₀ m).getLastD 0 + 1) := by simp [hsucc]
    exact happ.symm.trans hget
  rw [stepCandidates_def, hnext, hlast]

/-- For `0 < n₀` and `2 ≤ m`, step `m` tests `twoSeed n₀ m - twoSeed n₀ (m - 1)` candidates. -/
theorem card_stepCandidates {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 2 ≤ m) :
    (stepCandidates n₀ m).card =
      StanleySequence.twoSeed n₀ m - StanleySequence.twoSeed n₀ (m - 1) := by
  rw [stepCandidates_eq_Icc hn₀ hm, Nat.card_Icc]
  have := StanleySequence.strictMono_twoSeed n₀ (by omega : m - 1 < m)
  omega

/-- Total number of candidate integers `c` tested by `stanleyTwoSeedList n₀ N` across all greedy
steps `m = 2, ..., N - 1`. -/
def totalCandidatesTested (n₀ N : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico 2 N, (stepCandidates n₀ m).card

/-- Definitional unfolding of `totalCandidatesTested`. -/
theorem totalCandidatesTested_def (n₀ N : ℕ) :
    totalCandidatesTested n₀ N = ∑ m ∈ Finset.Ico 2 N, (stepCandidates n₀ m).card := rfl

/-- Total number of inner-loop probes `b` executed by `isValidDecreasing` across all greedy steps
`m = 2, ..., N - 1` of `stanleyTwoSeedList n₀ N`. -/
def totalDecreasingProbes (n₀ N : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico 2 N,
    ∑ c ∈ stepCandidates n₀ m, decreasingProbeCount (stanleyTwoSeedList n₀ m) c

/-- Definitional unfolding of `totalDecreasingProbes`. -/
theorem totalDecreasingProbes_def (n₀ N : ℕ) :
    totalDecreasingProbes n₀ N =
      ∑ m ∈ Finset.Ico 2 N,
        ∑ c ∈ stepCandidates n₀ m, decreasingProbeCount (stanleyTwoSeedList n₀ m) c := rfl

/-- **Telescoping candidate count**: for `0 < n₀` and `2 ≤ N`, `stanleyTwoSeedList n₀ N` tests
`twoSeed n₀ (N - 1) - n₀` candidates in total across steps `2 ≤ m < N`. -/
theorem totalCandidatesTested_eq {n₀ N : ℕ} (hn₀ : 0 < n₀) (hN : 2 ≤ N) :
    totalCandidatesTested n₀ N = StanleySequence.twoSeed n₀ (N - 1) - n₀ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 2 := ⟨N - 2, by omega⟩
  induction d with
  | zero => simp [totalCandidatesTested, StanleySequence.twoSeed_one hn₀]
  | succ d ih =>
    have hd2 : 2 ≤ d + 2 := by omega
    rw [totalCandidatesTested_def, Finset.sum_Ico_succ_top hd2, ← totalCandidatesTested_def,
      ih hd2, card_stepCandidates hn₀ hd2]
    have h1 : n₀ ≤ StanleySequence.twoSeed n₀ (d + 1) := by
      simpa [StanleySequence.twoSeed_one hn₀] using
        (StanleySequence.strictMono_twoSeed n₀).monotone (by omega : 1 ≤ d + 1)
    have h2 : StanleySequence.twoSeed n₀ (d + 1) ≤ StanleySequence.twoSeed n₀ (d + 2) :=
      (StanleySequence.strictMono_twoSeed n₀).monotone (by omega)
    change StanleySequence.twoSeed n₀ (d + 1) - n₀ +
        (StanleySequence.twoSeed n₀ (d + 2) - StanleySequence.twoSeed n₀ (d + 1)) =
      StanleySequence.twoSeed n₀ (d + 2) - n₀
    omega

/-- **Two-sided decreasing-probe complexity bounds**: for `0 < n₀` and `2 ≤ N`, total inner-loop
probes lie between `twoSeed n₀ (N - 1) - n₀` and `(N - 1) * (twoSeed n₀ (N - 1) - n₀)`. -/
theorem totalDecreasingProbes_bounds {n₀ N : ℕ} (hn₀ : 0 < n₀) (hN : 2 ≤ N) :
    StanleySequence.twoSeed n₀ (N - 1) - n₀ ≤ totalDecreasingProbes n₀ N ∧
      totalDecreasingProbes n₀ N ≤
        (N - 1) * (StanleySequence.twoSeed n₀ (N - 1) - n₀) := by
  rw [← totalCandidatesTested_eq hn₀ hN, totalCandidatesTested_def, totalDecreasingProbes_def]
  refine ⟨Finset.sum_le_sum fun m hm ↦ ?_, ?_⟩
  · have hlen : 2 ≤ (stanleyTwoSeedList n₀ m).length := by simpa using (Finset.mem_Ico.mp hm).1
    calc (stepCandidates n₀ m).card
        = ∑ _c ∈ stepCandidates n₀ m, 1 := by simp
      _ ≤ ∑ c ∈ stepCandidates n₀ m, decreasingProbeCount (stanleyTwoSeedList n₀ m) c :=
          Finset.sum_le_sum fun c _ ↦ decreasingProbeCount_pos hlen c
  · calc ∑ m ∈ Finset.Ico 2 N,
          ∑ c ∈ stepCandidates n₀ m, decreasingProbeCount (stanleyTwoSeedList n₀ m) c
        ≤ ∑ m ∈ Finset.Ico 2 N, ∑ _c ∈ stepCandidates n₀ m, (N - 1) := by
          refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun c _ ↦ ?_
          have hm_lt : m < N := (Finset.mem_Ico.mp hm).2
          have hle := decreasingProbeCount_le_length_sub_one (stanleyTwoSeedList n₀ m) c
          rw [length_stanleyTwoSeedList] at hle; omega
      _ = (N - 1) * ∑ m ∈ Finset.Ico 2 N, (stepCandidates n₀ m).card := by
          rw [Finset.mul_sum]; simp [Nat.mul_comm]

private lemma isValidDecreasing_zero_cons {l : List ℕ} {c : ℕ}
    (hl0 : l[0]? = some 0) (hc : 1 ≤ c) :
    isValidDecreasing (0 :: l) c = isValidDecreasing l c := by
  have hlen : 1 ≤ l.length := by rcases l with _ | ⟨_, _⟩ <;> simp_all
  have hmem0 : 0 ∈ l := by
    rcases l with _ | ⟨x, xs⟩
    · simp at hl0
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hl0
      exact hl0 ▸ List.mem_cons_self
  have haux (k : ℕ) : isValidDecreasingAux (0 :: l) c (k + 1) = isValidDecreasingAux l c k := by
    induction k with
    | zero =>
      simp only [isValidDecreasingAux, List.getElem?_cons_succ, hl0]
      split_ifs <;> first | rfl | omega
    | succ k ih =>
      conv_lhs => rw [isValidDecreasingAux]
      conv_rhs => rw [isValidDecreasingAux]
      rw [List.getElem?_cons_succ]
      cases l[k + 1]? with
      | none => rfl
      | some b =>
        by_cases hle : c ≤ 2 * b <;> by_cases hm : 2 * b - c ∈ l
        · simp [hle, hm]
        · have hne0 : 2 * b - c ≠ 0 := fun heq ↦ hm (heq ▸ hmem0)
          simp [hle, hm, hne0, ih]
        · simp [hle, ih]
        · simp [hle, ih]
  rw [isValidDecreasing, isValidDecreasing, List.length_cons, Nat.add_sub_cancel,
    show l.length = (l.length - 1) + 1 by omega]
  exact haux (l.length - 1)

private lemma findNextValidDecreasing_zero_cons {l : List ℕ} {c : ℕ}
    (hl0 : l[0]? = some 0) (hc : 1 ≤ c) :
    findNextValidDecreasing (0 :: l) c = findNextValidDecreasing l c := by
  have heq (d : ℕ) (hd : c ≤ d) : isValidDecreasing (0 :: l) d = isValidDecreasing l d :=
    isValidDecreasing_zero_cons hl0 (hc.trans hd)
  have hspec := findNextValidAux_spec l (2 * l.foldr max 0 + 1 - c) c le_rfl
  rw [findNextValidDecreasing_eq_iff]
  exact ⟨hspec.1, (heq _ hspec.1).trans hspec.2.1,
    fun d hcd hd ↦ (heq d hcd).trans (hspec.2.2 d hcd hd)⟩

private lemma stanleyTwoSeedList_zero_succ (m : ℕ) (hm : 1 ≤ m) :
    stanleyTwoSeedList 0 (m + 1) = 0 :: stanleyTwoSeedList 1 m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stanleyTwoSeedList_succ_of_two_le (by omega : 2 ≤ k + 2), ih (by omega)]
    have hlast : (0 :: stanleyTwoSeedList 1 (k + 1)).getLastD 0 =
        (stanleyTwoSeedList 1 (k + 1)).getLastD 0 := by
      rcases hcons : stanleyTwoSeedList 1 (k + 1) with _ | ⟨x, xs⟩
      · have := congrArg List.length hcons; simp at this
      · simp [List.getLastD]
    have hl0 : (stanleyTwoSeedList 1 (k + 1))[0]? = some 0 := by
      rw [stanleyTwoSeedList_eq_ofFn Nat.one_pos (k + 1)]; simp
    rw [hlast, findNextValidDecreasing_zero_cons hl0 (by omega)]
    rcases k with _ | k'
    · rfl
    · rw [stanleyTwoSeedList_succ_of_two_le (by omega : 2 ≤ k' + 2)]; rfl

private lemma totalCandidatesTested_zero_eq (k : ℕ) :
    totalCandidatesTested 0 (k + 3) = StanleySequence.twoSeed 1 (k + 1) := by
  induction k with
  | zero =>
    have hstep2 : stepCandidates 0 2 = {1} := rfl
    simp [totalCandidatesTested, hstep2, StanleySequence.twoSeed_one Nat.one_pos]
  | succ k ih =>
    rw [totalCandidatesTested_def, Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 3),
      ← totalCandidatesTested_def, ih]
    have hcand_eq : stepCandidates 0 (k + 3) = stepCandidates 1 (k + 2) := by
      rw [stepCandidates_def, stepCandidates_def, stanleyTwoSeedList_zero_succ (k + 2) (by omega)]
      have hlast : (0 :: stanleyTwoSeedList 1 (k + 2)).getLastD 0 =
          (stanleyTwoSeedList 1 (k + 2)).getLastD 0 := by
        rcases hcons : stanleyTwoSeedList 1 (k + 2) with _ | ⟨x, xs⟩
        · have := congrArg List.length hcons; simp at this
        · simp [List.getLastD]
      have hl0 : (stanleyTwoSeedList 1 (k + 2))[0]? = some 0 := by
        rw [stanleyTwoSeedList_eq_ofFn Nat.one_pos (k + 2)]; simp
      rw [hlast, findNextValidDecreasing_zero_cons hl0 (by omega)]
    rw [hcand_eq, card_stepCandidates Nat.one_pos (by omega), show k + 2 - 1 = k + 1 by omega]
    have := (StanleySequence.strictMono_twoSeed 1).monotone (by omega : k + 1 ≤ k + 2)
    change StanleySequence.twoSeed 1 (k + 1) +
        (StanleySequence.twoSeed 1 (k + 2) - StanleySequence.twoSeed 1 (k + 1)) =
      StanleySequence.twoSeed 1 (k + 2)
    omega

/-- For every `n₀ : ℕ`, `totalCandidatesTested n₀ N = O(N ^ 2)` as `N → ∞`. -/
theorem isBigO_totalCandidatesTested_sq (n₀ : ℕ) :
    (fun N : ℕ ↦ (totalCandidatesTested n₀ N : ℝ)) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  let m₀ := max n₀ 1
  have hm₀ : 0 < m₀ := by positivity
  refine IsBigO.of_bound ((m₀ : ℝ) + 1) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hcand_le : totalCandidatesTested n₀ N ≤ StanleySequence.twoSeed m₀ (N - 1) := by
    rcases Nat.eq_zero_or_pos n₀ with rfl | hn₀
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
      simpa [m₀, totalCandidatesTested_zero_eq k] using
        (StanleySequence.strictMono_twoSeed 1).monotone (by omega : k + 1 ≤ k + 2)
    · rw [show m₀ = n₀ from max_eq_left hn₀, totalCandidatesTested_eq hn₀ (by omega)]
      exact Nat.sub_le _ _
  have hmoy := StanleySequence.twoSeed_le_add_choose hm₀ (by omega : 1 ≤ N - 1)
  have hquad : m₀ + (N - 1) * (N - 1 + 1) / 2 - 1 ≤ (m₀ + 1) * N ^ 2 := by
    have hdiv : (N - 1) * (N - 1 + 1) / 2 ≤ N ^ 2 := by
      have : (N - 1) * (N - 1 + 1) ≤ 2 * N ^ 2 := by
        rw [show N - 1 + 1 = N by omega]
        have : N - 1 ≤ N := Nat.sub_le N 1
        nlinarith
      omega
    have hsub := Nat.sub_le (m₀ + (N - 1) * (N - 1 + 1) / 2) 1
    have hm₀_sq : m₀ ≤ m₀ * N ^ 2 := Nat.le_mul_of_pos_right m₀ (by nlinarith)
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hcand_le.trans (hmoy.trans hquad)

/-- **Unconditional cubic upper bound on decreasing-order greedy probes**: for every `n₀ : ℕ`,
`totalDecreasingProbes n₀ N = O(N ^ 3)` as `N → ∞` via Moy's quadratic upper bound
`StanleySequence.twoSeed_le_add_choose`. -/
theorem isBigO_totalDecreasingProbes_cube (n₀ : ℕ) :
    (fun N : ℕ ↦ (totalDecreasingProbes n₀ N : ℝ)) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
  have hprobe_le_cand (N : ℕ) :
      totalDecreasingProbes n₀ N ≤ (N - 1) * totalCandidatesTested n₀ N := by
    rw [totalDecreasingProbes_def, totalCandidatesTested_def]
    calc ∑ m ∈ Finset.Ico 2 N,
          ∑ c ∈ stepCandidates n₀ m, decreasingProbeCount (stanleyTwoSeedList n₀ m) c
        ≤ ∑ m ∈ Finset.Ico 2 N, ∑ _c ∈ stepCandidates n₀ m, (N - 1) := by
          refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun c _ ↦ ?_
          have hm_lt : m < N := (Finset.mem_Ico.mp hm).2
          have hle := decreasingProbeCount_le_length_sub_one (stanleyTwoSeedList n₀ m) c
          rw [length_stanleyTwoSeedList] at hle; omega
      _ = (N - 1) * ∑ m ∈ Finset.Ico 2 N, (stepCandidates n₀ m).card := by
          rw [Finset.mul_sum]; simp [Nat.mul_comm]
  obtain ⟨C, _, hC_bound⟩ := (isBigO_totalCandidatesTested_sq n₀).exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1, hC_bound.bound] with N _ hbound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hbound
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hcast : (totalDecreasingProbes n₀ N : ℝ) ≤
      ((N - 1 : ℕ) : ℝ) * (totalCandidatesTested n₀ N : ℝ) := by exact_mod_cast hprobe_le_cand N
  have hN_sub : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  calc (totalDecreasingProbes n₀ N : ℝ)
      ≤ ((N - 1 : ℕ) : ℝ) * (totalCandidatesTested n₀ N : ℝ) := hcast
    _ ≤ (N : ℝ) * (C * (N : ℝ) ^ 2) :=
        mul_le_mul hN_sub hbound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = C * (N : ℝ) ^ 3 := by ring

end ProbeComplexity

/-! ### Certified 22-Term Prefix of `seqFour` (OEIS A005487) -/

section PrefixCertification

/-- Certified 22-term initial prefix (`k = 0, ..., 21`) of `seqFour = StanleySequence.twoSeed 4`
(OEIS A005487). -/
def seqFourPrefix22 : List ℕ :=
  [0, 4, 5, 7, 11, 12, 16, 23, 26, 31, 33, 37, 38, 44, 49, 56, 73, 78, 80, 85, 95, 99]

/-- Definitional unfolding of `seqFourPrefix22`. -/
theorem seqFourPrefix22_def :
    seqFourPrefix22 =
      [0, 4, 5, 7, 11, 12, 16, 23, 26, 31, 33, 37, 38, 44, 49, 56, 73, 78, 80, 85, 95, 99] := rfl

/-- `seqFourPrefix22` has length `22`. -/
@[simp, grind =]
theorem length_seqFourPrefix22 : seqFourPrefix22.length = 22 := rfl

/-- **Certified 22-term prefix of `S(0, 4)` (OEIS A005487)**: for every `k < 22`,
`seqFour k = seqFourPrefix22[k]`, certified via `StanleySequence.twoSeed_eq_of_prefix_cert` and
`twoSeed_eq_of_decreasing_prefix_cert`. -/
theorem seqFour_eq_seqFourPrefix22 {k : ℕ} (hk : k < 22) :
    seqFour k = seqFourPrefix22[k]'hk :=
  twoSeed_eq_of_decreasing_prefix_cert (by decide) seqFourPrefix22 (by decide) (by decide)
    rfl rfl (by decide) hk

/-- 1-based prefix evaluation of `seqFourOneBased` on `1 ≤ k ≤ 22`. -/
theorem seqFourOneBased_eq_seqFourPrefix22 {k : ℕ} (hk1 : 1 ≤ k) (hk22 : k ≤ 22) :
    seqFourOneBased k = seqFourPrefix22[k - 1]'(by simp; omega) :=
  seqFour_eq_seqFourPrefix22 (by omega)

/-- The executable decreasing-order generator `stanleyTwoSeedList 4 22` produces
`seqFourPrefix22`. -/
theorem stanleyTwoSeedList_four_twentyTwo : stanleyTwoSeedList 4 22 = seqFourPrefix22 := by
  refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
  have hk : k < 22 := by simpa using hk1
  rw [getElem_stanleyTwoSeedList (by decide) hk, ← seqFour_eq_twoSeed]
  exact seqFour_eq_seqFourPrefix22 hk

/-- `seqFour 2 = 5`. -/
@[simp]
theorem seqFour_two : seqFour 2 = 5 := seqFour_eq_seqFourPrefix22 (by decide)

/-- `seqFour 21 = 99` (the 22nd term, `seqFourOneBased 22 = 99`, first point retained after the
20-term skip of `k = 2, ..., 21`). -/
theorem seqFour_twentyOne : seqFour 21 = 99 := seqFour_eq_seqFourPrefix22 (by decide)

/-- `seqFourOneBased 22 = 99`. -/
theorem seqFourOneBased_twentyTwo : seqFourOneBased 22 = 99 :=
  seqFourOneBased_eq_seqFourPrefix22 (by decide) (by decide)

/-- Generating the 22-term prefix of `S(0, 4)` tests `99 - 4 = 95` candidates in total. -/
theorem totalCandidatesTested_four_twentyTwo : totalCandidatesTested 4 22 = 95 := by
  rw [totalCandidatesTested_eq (by decide) (by decide), ← seqFour_eq_twoSeed]
  norm_num [seqFour_twentyOne]

/-- Concrete consecutive-pair probe comparison on `[0, 4, 5]` (`c = 6`): decreasing search rejects
`6` in `1` probe (`2 * 5 - 6 = 4`), whereas upward search from `0` inspects all `3` elements. -/
theorem probeCount_comparison_zero_four_five_six :
    isValidDecreasing [0, 4, 5] 6 = false ∧
      decreasingProbeCount [0, 4, 5] 6 = 1 ∧
      increasingProbeCount [0, 4, 5] 6 = 3 :=
  ⟨isValidDecreasing_add_two_of_consecutive_last (m := 4) (by decide) rfl rfl,
    decreasingProbeCount_add_two_of_consecutive_last (m := 4) (by decide) rfl rfl,
    increasingProbeCount_zero_pair_succ (by decide)⟩

/-- Concrete consecutive-pair probe comparison on `seqFourPrefix22.take 6 = [0, 4, 5, 7, 11, 12]`
(`c = 13`): decreasing search rejects `13` on its first probe (`2 * 12 - 13 = 11`), whereas upward
search from `0` inspects all `6` elements. -/
theorem probeCount_comparison_seqFourPrefix22_take_six_thirteen :
    isValidDecreasing (seqFourPrefix22.take 6) 13 = false ∧
      decreasingProbeCount (seqFourPrefix22.take 6) 13 = 1 ∧
      increasingProbeCount (seqFourPrefix22.take 6) 13 = 6 :=
  ⟨isValidDecreasing_add_two_of_consecutive_last (m := 11) (by decide) rfl rfl,
    decreasingProbeCount_add_two_of_consecutive_last (m := 11) (by decide) rfl rfl,
    by decide⟩

end PrefixCertification

end Papers.arxiv_2512_11983
