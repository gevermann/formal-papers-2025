module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Henrich Due, Martin Elsman, Troels
   Henriksen, "Towards Efficient Hash Maps in Functional Array Languages", arXiv:2508.11443,
   https://arxiv.org/abs/2508.11443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.Construction
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.HashFamily.Collisions
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Work and Span Analysis (`arXiv:2508.11443`, §§2.3.3 & 2.6)

Formalizes the complexity analysis of the functional, flattened, and sortless two-level hash map
constructions from Sections 2.3.3 (`main.tex:427-442`), 2.6 (`main.tex:655-673`), and Conclusions
(`main.tex:1288-1291`) of Due, Elsman, and Henriksen (*Towards Efficient Hash Maps in Functional
Array Languages*, `arXiv:2508.11443`), building directly on
`Cslib.DataStructure.Dictionary.PerfectHashing` and `Cslib.Probability`.

## Main definitions

* `Papers.arxiv_2508_11443.bucketFin`, `bucketFailProb`, `bucketActiveProb`: per-bucket
  collision and round-`t` survival probabilities under a 2-universal `PerfectHashing.Family`.
* `Papers.arxiv_2508_11443.expectedLevelTwoWork`: expected total work across all buckets and
  synchronous rounds of `segmake'_2` (without Level-1 retries; `main.tex:382-388, 598-604`).
* `Papers.arxiv_2508_11443.uniformHashFamily`: the canonical 2-universal uniform hash family
  `Fin n → Fin (r + 1)`.
* `Papers.arxiv_2508_11443.levelTwoTracePMF`, `activeFlatSize`, `totalSegorSpan`,
  `expectedFlattenedSpan`: exact finite-horizon product-measure execution of synchronous flattened /
  sortless `segmake'_2` and its expected cumulative `segor` span.

## Main results

* `Papers.arxiv_2508_11443.expected_sum_sq_bucket_sizes_le`: `𝔼[∑ b_j²] ≤ 2n - 1`
  (`main.tex:434-435`).
* `Papers.arxiv_2508_11443.bucketFailProb_le_half`,
  `Papers.arxiv_2508_11443.expected_bucket_trials_le_two`: each bucket fails with probability
  `≤ 1/2` per trial and expects at most `2` trials (`main.tex:435-437`).
* `Papers.arxiv_2508_11443.expectedLevelTwoWork_le` and
  `Papers.arxiv_2508_11443.expectedTotalWork_linear`: expected work of the sortless algorithm
  is `O(n)` (`main.tex:439-441, 656-666`).
* `Papers.arxiv_2508_11443.single_round_segor_span_le`,
  `Papers.arxiv_2508_11443.expected_rounds_upper_le`, and
  `Papers.arxiv_2508_11443.expected_span_upper_le`: a single round has `segor` span
  `≤ 2 ⌊log₂ n⌋ + 2 = O(log n)`, expected rounds are `≤ ⌊log₂ n⌋ + 3 = O(log n)`, and total
  expected span is `O((log n)²)` for every 2-universal family.
* `Papers.arxiv_2508_11443.uniformHashFamily_isTwoUniversal`: non-vacuity witness proving
  `uniformHashFamily n` is genuinely 2-universal for all `n, r`.
* `Papers.arxiv_2508_11443.expectedFlattenedSpan_lower_bound` and
  `Papers.arxiv_2508_11443.not_expectedFlattenedSpan_bigO_log`: **refutation of the claimed
  `O(log n)` expected span (`main.tex:668-672, 1290-1291`)**: under the canonical 2-universal
  uniform hash family, the cumulative `segor` span of synchronous `segmake'_2` satisfies
  `𝔼[Span] ≥ (1/16) * ⌊(⌊log₂ n⌋ - 10) / 4⌋ * ⌊⌊log₂ n⌋ / 2⌋ = Ω((log n)²)`, and hence is not
  `O(log n)`.
-/

public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2508_11443

open Cslib.DataStructure.Dictionary Cslib.Probability Finset

/-! ### Part 1: Expected `O(n)` Work & `O((log n)²)` Span Upper Bounds for Any 2-Universal Family -/

section UpperBounds

variable {X : Type} [DecidableEq X]

/-- Keys in `keys` mapped to bucket `j` by Level-1 seed `s₁`. -/
def bucketFin (F : PerfectHashing.Family X) (keys : List X) (s₁ : F.Seed (keys.length - 1))
    (j : Fin (keys.length - 1 + 1)) : Finset X :=
  keys.toFinset.filter fun x ↦ F.hash (keys.length - 1) s₁ x = j

/-- Single-trial collision probability of bucket `j` under Level-2 seed distribution into
`b_j^2` slots. -/
noncomputable def bucketFailProb (F : PerfectHashing.Family X) (keys : List X)
    (s₁ : F.Seed (keys.length - 1)) (j : Fin (keys.length - 1 + 1)) : ℝ≥0∞ :=
  let B := bucketFin F keys s₁ j
  (F.seed (B.card ^ 2 - 1)).toOuterMeasure
    { s₂ | ¬ Set.InjOn (F.hash (B.card ^ 2 - 1) s₂) B }

/-- Probability that bucket `j` is still active at the start of synchronous round `t` of
`segmake'_2` (empty buckets are filtered out before round `0`). -/
noncomputable def bucketActiveProb (F : PerfectHashing.Family X) (keys : List X)
    (s₁ : F.Seed (keys.length - 1)) (j : Fin (keys.length - 1 + 1)) (t : ℕ) : ℝ≥0∞ :=
  if (bucketFin F keys s₁ j).card = 0 then 0 else (bucketFailProb F keys s₁ j) ^ t

/-- Expected Level-2 work summed over all buckets and all rounds `t : ℕ` (counting `b_j^2` flat
cells processed per active bucket `j` in round `t`, averaged over Level-1 seed `s₁` without
Level-1 retries, matching `make_1` at `main.tex:382-388, 598-604`). -/
noncomputable def expectedLevelTwoWork (F : PerfectHashing.Family X) (keys : List X) : ℝ≥0∞ :=
  ∑' s₁, F.seed (keys.length - 1) s₁ *
    ∑ j : Fin (keys.length - 1 + 1),
      (((bucketFin F keys s₁ j).card ^ 2 : ℕ) : ℝ≥0∞) *
        ∑' t : ℕ, bucketActiveProb F keys s₁ j t

/-- **Expected squared bucket sizes (`main.tex:434-435`)**: for any 2-universal family and
duplicate-free key list of length `n`, `𝔼[∑ b_j²] ≤ 2n - 1`. -/
theorem expected_sum_sq_bucket_sizes_le {F : PerfectHashing.Family X}
    (hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r)) {keys : List X} (hnd : keys.Nodup) :
    ∑' s₁, F.seed (keys.length - 1) s₁ *
      ((∑ j : Fin (keys.length - 1 + 1), (bucketFin F keys s₁ j).card ^ 2 : ℕ) : ℝ≥0∞) ≤
      ((2 * keys.length - 1 : ℕ) : ℝ≥0∞) := by
  have hcard : keys.toFinset.card ≤ Fintype.card (Fin (keys.length - 1 + 1)) := by
    rw [Fintype.card_fin, List.toFinset_card_of_nodup hnd]
    omega
  have h := (hF (keys.length - 1)).tsum_sum_card_filter_sq_le keys.toFinset hcard
  rwa [List.toFinset_card_of_nodup hnd] at h

/-- **Per-bucket secondary failure probability (`main.tex:435-437`)**: for any 2-universal family,
each bucket's secondary trial fails with probability at most `1/2`. -/
theorem bucketFailProb_le_half {F : PerfectHashing.Family X}
    (hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r)) (keys : List X)
    (s₁ : F.Seed (keys.length - 1)) (j : Fin (keys.length - 1 + 1)) :
    bucketFailProb F keys s₁ j ≤ 2⁻¹ := by
  unfold bucketFailProb
  set B := bucketFin F keys s₁ j
  have hcard : B.card ^ 2 ≤ Fintype.card (Fin (B.card ^ 2 - 1 + 1)) := by
    rw [Fintype.card_fin]
    omega
  exact (hF (B.card ^ 2 - 1)).toOuterMeasure_not_injOn_le B hcard

/-- **Expected trials per bucket (`main.tex:435-437`)**: each bucket is expected to take at most
`2` trials to find a collision-free secondary hash function. -/
theorem expected_bucket_trials_le_two {F : PerfectHashing.Family X}
    (hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r)) (keys : List X)
    (s₁ : F.Seed (keys.length - 1)) (j : Fin (keys.length - 1 + 1)) :
    ∑' t : ℕ, bucketActiveProb F keys s₁ j t ≤ 2 := by
  unfold bucketActiveProb
  split_ifs with h0
  · simp
  · calc ∑' t : ℕ, (bucketFailProb F keys s₁ j) ^ t
        ≤ ∑' t : ℕ, (2⁻¹ : ℝ≥0∞) ^ t :=
          tsum_le_tsum fun t ↦ pow_le_pow_left' (bucketFailProb_le_half hF keys s₁ j) t
      _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
      _ = 2 := by
          have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
            ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
              ENNReal.inv_two_add_inv_two.symm
          rw [h12, inv_inv]

/-- **Expected Level-2 work (`main.tex:439-441, 659-666`)**: for any 2-universal family and
duplicate-free key list of length `n`, the total expected Level-2 work across all buckets and
all rounds is at most `2 * (2n - 1) ≤ 4n`. -/
theorem expectedLevelTwoWork_le {F : PerfectHashing.Family X}
    (hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r)) {keys : List X} (hnd : keys.Nodup) :
    expectedLevelTwoWork F keys ≤ 2 * ((2 * keys.length - 1 : ℕ) : ℝ≥0∞) := by
  calc expectedLevelTwoWork F keys
      ≤ ∑' s₁, F.seed (keys.length - 1) s₁ *
          ∑ j : Fin (keys.length - 1 + 1),
            (((bucketFin F keys s₁ j).card ^ 2 : ℕ) : ℝ≥0∞) * 2 := by
        refine tsum_le_tsum fun s₁ ↦ ?_
        gcongr with j
        exact expected_bucket_trials_le_two hF keys s₁ j
    _ = 2 * ∑' s₁, F.seed (keys.length - 1) s₁ *
          ((∑ j : Fin (keys.length - 1 + 1), (bucketFin F keys s₁ j).card ^ 2 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun s₁ ↦ ?_
        rw [Nat.cast_sum, ← Finset.sum_mul]
        ring
    _ ≤ 2 * ((2 * keys.length - 1 : ℕ) : ℝ≥0∞) := by
        gcongr
        exact expected_sum_sq_bucket_sizes_le hF hnd

/-- **Linear expected total work (`main.tex:440-441, 665-666`)**: combining `c₁ * n` Level-1 work
with `c₂` work per Level-2 flat cell yields `≤ (c₁ + 4 * c₂) * n = O(n)` expected total work. -/
theorem expectedTotalWork_linear {F : PerfectHashing.Family X}
    (hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r)) {keys : List X} (hnd : keys.Nodup)
    (c₁ c₂ : ℝ≥0∞) :
    c₁ * keys.length + c₂ * expectedLevelTwoWork F keys ≤ (c₁ + 4 * c₂) * keys.length := by
  have h2n : ((2 * keys.length - 1 : ℕ) : ℝ≥0∞) ≤ 2 * (keys.length : ℝ≥0∞) := by
    exact_mod_cast show 2 * keys.length - 1 ≤ 2 * keys.length by omega
  calc c₁ * keys.length + c₂ * expectedLevelTwoWork F keys
      ≤ c₁ * keys.length + c₂ * (2 * ((2 * keys.length - 1 : ℕ) : ℝ≥0∞)) := by
        gcongr
        exact expectedLevelTwoWork_le hF hnd
    _ ≤ c₁ * keys.length + c₂ * (2 * (2 * (keys.length : ℝ≥0∞))) := by gcongr
    _ = (c₁ + 4 * c₂) * keys.length := by ring

/-- Union-bound probability that at least one bucket is still active after `t` rounds: bounded by
`min 1 (n * 2^(-t))`. -/
theorem activeRound_union_bound {F : PerfectHashing.Family X}
    (hF : ∀ r, IsTwoUniversal (F.seed r) (F.hash r)) {keys : List X} (hne : keys ≠ [])
    (s₁ : F.Seed (keys.length - 1)) (t : ℕ) :
    ∑ j : Fin (keys.length - 1 + 1), bucketActiveProb F keys s₁ j t ≤
      (keys.length : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t := by
  have hpos : 0 < keys.length := List.length_pos_iff.mpr hne
  calc ∑ j : Fin (keys.length - 1 + 1), bucketActiveProb F keys s₁ j t
      ≤ ∑ _j : Fin (keys.length - 1 + 1), (2⁻¹ : ℝ≥0∞) ^ t := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        unfold bucketActiveProb
        split_ifs
        · exact bot_le
        · exact pow_le_pow_left' (bucketFailProb_le_half hF keys s₁ j) t
    _ = ((keys.length - 1 + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (keys.length : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t := by
        rw [Nat.sub_add_cancel hpos]

/-- Deterministic bound on the flattened squared array size in any round: `∑ b_j² ≤ n²`. -/
theorem sum_sq_bucket_sizes_le_sq (F : PerfectHashing.Family X) {keys : List X} (hnd : keys.Nodup)
    (s₁ : F.Seed (keys.length - 1)) :
    ∑ j : Fin (keys.length - 1 + 1), (bucketFin F keys s₁ j).card ^ 2 ≤ keys.length ^ 2 := by
  have hsum : ∑ j : Fin (keys.length - 1 + 1), (bucketFin F keys s₁ j).card = keys.length := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (keys.length - 1 + 1)))
        (fun j ↦ bucketFin F keys s₁ j) := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hi hj
      simp only [bucketFin, Finset.mem_filter] at hi hj
      exact hij (hi.2.symm.trans hj.2)
    rw [← Finset.card_biUnion hdisj]
    have hunion : (Finset.univ : Finset (Fin (keys.length - 1 + 1))).biUnion
        (fun j ↦ bucketFin F keys s₁ j) = keys.toFinset := by
      ext x
      simp [bucketFin]
    rw [hunion, List.toFinset_card_of_nodup hnd]
  calc ∑ j : Fin (keys.length - 1 + 1), (bucketFin F keys s₁ j).card ^ 2
      ≤ (∑ j : Fin (keys.length - 1 + 1), (bucketFin F keys s₁ j).card) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_left _
          (Finset.single_le_sum (f := fun j ↦ (bucketFin F keys s₁ j).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    _ = keys.length ^ 2 := by rw [hsum]

/-- **Single-round `segor` span (`main.tex:668-669`)**: deterministically, in every round the
flattened array size `S ≤ n²`, so `Nat.log 2 (S + 1) + 1 ≤ 2 * Nat.log 2 n + 2 = O(log n)`. -/
theorem single_round_segor_span_le {n S : ℕ} (hS : S ≤ n ^ 2) :
    Nat.log 2 (S + 1) + 1 ≤ 2 * Nat.log 2 n + 2 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hstrict : S + 1 < 2 ^ (2 * Nat.log 2 n + 2) := by
    have hle1 : n ≤ 2 ^ (Nat.log 2 n + 1) - 1 := by omega
    have hpow_ge : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    set M := 2 ^ (Nat.log 2 n + 1)
    have hM2 : M ^ 2 = 2 ^ (2 * Nat.log 2 n + 2) := by
      rw [← pow_mul]; congr 1; omega
    have hnsq : n ^ 2 ≤ (M - 1) ^ 2 := Nat.pow_le_pow_left hle1 2
    have hdiff : (M - 1) ^ 2 + 1 < M ^ 2 := by
      have : (M - 1) * (M - 1) + 2 * M = M * M + 1 := by
        zify [show 1 ≤ M by omega]
        ring
      rw [sq, sq]
      omega
    omega
  have hlog_lt := Nat.log_lt_of_lt_pow (by omega) hstrict
  omega

/-- **Expected synchronous rounds upper bound**: summing the union bound `min 1 (n * 2^(-t))`
over all rounds `t : ℕ` yields at most `Nat.log 2 n + 3 = O(log n)` expected rounds. -/
theorem expected_rounds_upper_le (n : ℕ) :
    ∑' t : ℕ, min (1 : ℝ≥0∞) ((n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t) ≤
      ((Nat.log 2 n + 3 : ℕ) : ℝ≥0∞) := by
  set K := Nat.log 2 n + 1
  have hlt_pow : n ≤ 2 ^ K := le_of_lt (Nat.lt_pow_succ_log_self (by decide) n)
  have h1K : (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K ≤ 1 := by
    have hpow : (n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ K := by exact_mod_cast hlt_pow
    calc (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K
        ≤ (2 : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ K := by gcongr
      _ = ((2 : ℝ≥0∞) * 2⁻¹) ^ K := (mul_pow _ _ _).symm
      _ = 1 ^ K := by rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ = 1 := one_pow K
  have hpt : ∀ t : ℕ, min (1 : ℝ≥0∞) ((n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t) ≤
      (if t < K then (1 : ℝ≥0∞) else 0) + (if K ≤ t then (2⁻¹ : ℝ≥0∞) ^ (t - K) else 0) := by
    intro t
    by_cases ht : t < K
    · have hnot : ¬ K ≤ t := not_le.mpr ht
      simp only [ht, hnot, ↓reduceIte, add_zero]
      exact min_le_left _ _
    · have hge : K ≤ t := not_lt.mp ht
      simp only [ht, hge, ↓reduceIte, zero_add]
      refine (min_le_right _ _).trans ?_
      have hdecomp : (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t =
          (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ (t - K) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hge]
      rw [hdecomp]
      calc (n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ K * (2⁻¹ : ℝ≥0∞) ^ (t - K)
          ≤ 1 * (2⁻¹ : ℝ≥0∞) ^ (t - K) := by gcongr
        _ = (2⁻¹ : ℝ≥0∞) ^ (t - K) := one_mul _
  have hhead : ∑' t : ℕ, (if t < K then (1 : ℝ≥0∞) else 0) = (K : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := Finset.range K)]
    · rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun t ht ↦ by
        simp [Finset.mem_range.mp ht]]
      simp
    · intro t ht
      have hnot : ¬ t < K := by simpa [Finset.mem_range] using ht
      simp [hnot]
  have htail : ∑' t : ℕ, (if K ≤ t then (2⁻¹ : ℝ≥0∞) ^ (t - K) else 0) ≤ 2 := by
    have hle_geom : ∑' t : ℕ, (if K ≤ t then (2⁻¹ : ℝ≥0∞) ^ (t - K) else 0) ≤
        ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun t : ℕ ↦ t - K) (s.filter (K ≤ ·)) := by
        intro a ha b hb hab
        have haK : K ≤ a := (Finset.mem_filter.mp ha).2
        have hbK : K ≤ b := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
      calc ∑ t ∈ s.filter (K ≤ ·), (2⁻¹ : ℝ≥0∞) ^ (t - K)
          = ∑ k ∈ (s.filter (K ≤ ·)).image (fun t ↦ t - K), (2⁻¹ : ℝ≥0∞) ^ k :=
            (Finset.sum_image hinj).symm
        _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := sum_le_tsum _
    calc ∑' t : ℕ, (if K ≤ t then (2⁻¹ : ℝ≥0∞) ^ (t - K) else 0)
        ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := hle_geom
      _ = (1 - (2⁻¹ : ℝ≥0∞))⁻¹ := ENNReal.tsum_geometric _
      _ = 2 := by
          have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
            ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
              ENNReal.inv_two_add_inv_two.symm
          rw [h12, inv_inv]
  calc ∑' t : ℕ, min (1 : ℝ≥0∞) ((n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t)
      ≤ ∑' t : ℕ, ((if t < K then (1 : ℝ≥0∞) else 0) +
          (if K ≤ t then (2⁻¹ : ℝ≥0∞) ^ (t - K) else 0)) := tsum_le_tsum hpt
    _ = (∑' t : ℕ, (if t < K then (1 : ℝ≥0∞) else 0)) +
          ∑' t : ℕ, (if K ≤ t then (2⁻¹ : ℝ≥0∞) ^ (t - K) else 0) := tsum_add
    _ ≤ (K : ℝ≥0∞) + 2 := by rw [hhead]; gcongr
    _ = ((Nat.log 2 n + 3 : ℕ) : ℝ≥0∞) := by
        simp only [K, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring

/-- **Expected span upper bound (`O((log n)²)`, repairing `main.tex:668-672`)**: multiplying the
deterministic per-round `segor` span `2 ⌊log₂ n⌋ + 2` by the expected round bound `⌊log₂ n⌋ + 3`
gives expected total span at most `(2 ⌊log₂ n⌋ + 2)(⌊log₂ n⌋ + 3) = O((log n)²)`. -/
theorem expected_span_upper_le (n : ℕ) :
    ((2 * Nat.log 2 n + 2 : ℕ) : ℝ≥0∞) *
        ∑' t : ℕ, min (1 : ℝ≥0∞) ((n : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ t) ≤
      (((2 * Nat.log 2 n + 2) * (Nat.log 2 n + 3) : ℕ) : ℝ≥0∞) := by
  rw [Nat.cast_mul]
  gcongr
  exact expected_rounds_upper_le n

end UpperBounds

/-! ### Part 2: Canonical 2-Universal Uniform Hash Family & `Ω((log n)²)` Span Lower Bound -/

section LowerBound

/-- Canonical uniform hash family on `Fin n`: for each range `r`, draws a uniformly random
function `Fin n → Fin (r + 1)`. -/
noncomputable def uniformHashFamily (n : ℕ) : PerfectHashing.Family (Fin n) where
  Seed r := Fin n → Fin (r + 1)
  seed r := PMF.uniformOfFintype (Fin n → Fin (r + 1))
  hash _ f x := f x

/-- Exact cardinality of `{f : Fin n → Fin m | f x = f y}` for distinct `x ≠ y`: equals
`m ^ (n - 1)` via deleting coordinate `y`. -/
private theorem card_fun_eq_at_pair {n m : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    (Finset.univ.filter fun f : Fin n → Fin m ↦ f x = f y).card = m ^ (n - 1) := by
  let e : {f : Fin n → Fin m // f x = f y} ≃ ({z : Fin n // z ≠ y} → Fin m) :=
    { toFun := fun f z ↦ f.1 z.1
      invFun := fun g ↦
        ⟨fun z ↦ if hz : z = y then g ⟨x, hxy⟩ else g ⟨z, hz⟩, by
          simp [hxy]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext
        funext z
        by_cases hz : z = y
        · subst hz; simp [hf]
        · simp [hz]
      right_inv := fun g ↦ by
        funext ⟨z, hz⟩
        simp [hz] }
  have h1 : (Finset.univ.filter fun f : Fin n → Fin m ↦ f x = f y).card =
      Fintype.card {f : Fin n → Fin m // f x = f y} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hcard_sub : Fintype.card {z : Fin n // z ≠ y} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard_sub]

/-- **Non-vacuity / universality of `uniformHashFamily`**: for every `n` and `r`, the uniform
function family `Fin n → Fin (r + 1)` is genuinely `IsTwoUniversal`. -/
theorem uniformHashFamily_isTwoUniversal (n r : ℕ) :
    IsTwoUniversal ((uniformHashFamily n).seed r) ((uniformHashFamily n).hash r) := by
  intro x y hxy
  have h1 := IsUniversalHash.of_card_le (ι := Fin n → Fin (r + 1)) (Y := Fin (r + 1))
    (hash := fun f z ↦ f z) (c := (r + 1) ^ (n - 1))
    (fun a b hab ↦ le_of_eq (card_fun_eq_at_pair hab))
  have h2 := h1 x y hxy
  refine h2.trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 x)
  have hpow : (r + 1) ^ n = (r + 1) ^ (n - 1) * (r + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by positivity)))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((↑((r + 1) ^ (n - 1)) : ℝ≥0∞)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by positivity)) (ENNReal.natCast_ne_top _),
    mul_one]

/-- Bucket `j` of a Level-1 hash function `f : Fin n → Fin n`. -/
def uniBucket {n : ℕ} (f : Fin n → Fin n) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ f x = j

/-- Number of buckets of size exactly `2` induced by `f : Fin n → Fin n`. -/
def sizeTwoCount {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (uniBucket f j).card = 2).card

/-- Exact number of functions `f : Fin n → Fin n` sending exactly 2 keys to bin `j`:
`n.choose 2 * (n - 1) ^ (n - 2)`. -/
private theorem card_fun_bucket_eq_two {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun f : Fin n → Fin n ↦ (uniBucket f j).card = 2).card =
      n.choose 2 * (n - 1) ^ (n - 2) := by
  classical
  have hbi : (Finset.univ.filter fun f : Fin n → Fin n ↦ (uniBucket f j).card = 2) =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).biUnion fun S ↦
        Finset.univ.filter fun f : Fin n → Fin n ↦ uniBucket f j = S := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨uniBucket f j, h, rfl⟩, fun ⟨S, hS, hfS⟩ ↦ hfS.symm ▸ hS⟩
  rw [hbi, Finset.card_biUnion]
  · have hconst : ∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun f : Fin n → Fin n ↦ uniBucket f j = S).card =
          (n - 1) ^ (n - 2) := by
      intro S hS
      have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      let e : {f : Fin n → Fin n // uniBucket f j = S} ≃
          ({z : Fin n // z ∉ S} → {y : Fin n // y ≠ j}) :=
        { toFun := fun f z ↦ ⟨f.1 z.1, fun hfz ↦ z.2 (by
            have hz' : z.1 ∈ uniBucket f.1 j := by
              simp [uniBucket, hfz]
            exact Eq.mp (congrArg (z.1 ∈ ·) f.2) hz')⟩
          invFun := fun g ↦
            ⟨fun z ↦ if hz : z ∈ S then j else (g ⟨z, hz⟩).1, by
              ext z
              simp only [uniBucket, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hz : z ∈ S
              · simp [hz]
              · simp [hz, (g ⟨z, hz⟩).2]⟩
          left_inv := fun ⟨f, hf⟩ ↦ by
            apply Subtype.ext
            funext z
            by_cases hz : z ∈ S
            · have : z ∈ uniBucket f j := hf.symm ▸ hz
              simp only [uniBucket, Finset.mem_filter] at this
              simp [hz, this.2]
            · simp [hz]
          right_inv := fun g ↦ by
            funext ⟨z, hz⟩
            simp [hz] }
      have h1 : (Finset.univ.filter fun f : Fin n → Fin n ↦ uniBucket f j = S).card =
          Fintype.card {f : Fin n → Fin n // uniBucket f j = S} :=
        (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_fun]
      have hc1 : Fintype.card {y : Fin n // y ≠ j} = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      have hc2 : Fintype.card {z : Fin n // z ∉ S} = n - 2 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hScard]
      rw [hc1, hc2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Elementary exponential lower bound `((n - 1 : ℝ) / n) ^ (n - 2) ≥ 1 / 3` for all `n ≥ 2`. -/
private theorem one_sub_inv_pow_ge_one_third {n : ℕ} (hn : 2 ≤ n) :
    (1 / 3 : ℝ) ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    rw [hcast]
    field_simp
    ring
  have hle_exp : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 2) ≤ 3 := by
    calc ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 2)
        = (1 + 1 / ((n - 1 : ℕ) : ℝ)) ^ (n - 2) := by rw [hratio]
      _ ≤ (Real.exp (1 / ((n - 1 : ℕ) : ℝ))) ^ (n - 2) := by
          gcongr
          linarith [Real.add_one_le_exp (1 / ((n - 1 : ℕ) : ℝ))]
      _ = Real.exp (((n - 2 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hn1_pos]
          exact_mod_cast show n - 2 ≤ n - 1 by omega
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hinv_eq : (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2) =
      (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 2))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv_eq, one_div]
  exact inv_anti₀ (by positivity) hle_exp

/-- Level-1 expectation lower bound: for `n ≥ 4`, the expected number of size-2 buckets is at
least `n / 8`, and hence `Pr[sizeTwoCount f ≥ n / 16] ≥ 1 / 8`. -/
theorem prob_sizeTwoCount_ge {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (1 / 8 : ℝ) ≤
      ((PMF.uniformOfFintype (Fin n → Fin n)).toOuterMeasure
        { f | (n : ℝ) / 16 ≤ (sizeTwoCount f : ℝ) }).toReal := by
  set μ := PMF.uniformOfFintype (Fin n → Fin n)
  have hcard_fun : (Fintype.card (Fin n → Fin n) : ℝ) = (n : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast rfl
  have hpos_card : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  -- Step 1: Compute exact expected value of `sizeTwoCount`.
  have hexp : ∑ f : Fin n → Fin n, (μ f).toReal * (sizeTwoCount f : ℝ) =
      ((n - 1 : ℕ) : ℝ) / 2 * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 2)) := by
    have hmu : ∀ f : Fin n → Fin n, (μ f).toReal = ((n : ℝ) ^ n)⁻¹ := by
      intro f
      simp only [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        hcard_fun]
    simp_rw [hmu, ← Finset.mul_sum]
    have hsum_z : (∑ f : Fin n → Fin n, (sizeTwoCount f : ℝ)) =
        (n : ℝ) * ((n.choose 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 2)) := by
      have hnat : ∑ f : Fin n → Fin n, sizeTwoCount f =
          n * (n.choose 2 * (n - 1) ^ (n - 2)) := by
        simp only [sizeTwoCount, Finset.card_filter]
        rw [Finset.sum_comm]
        have hbin : ∀ j : Fin n,
            (∑ f : Fin n → Fin n, if (uniBucket f j).card = 2 then 1 else 0) =
              n.choose 2 * (n - 1) ^ (n - 2) := by
          intro j
          rw [← Finset.card_filter]
          exact card_fun_bucket_eq_two j
        simp [hbin]
      exact_mod_cast hnat
    rw [hsum_z]
    have hch : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have h2 := Nat.choose_two_right n
      have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      have hmul : 2 * n.choose 2 = n * (n - 1) := by
        rw [h2, Nat.mul_div_cancel' heven]
      exact_mod_cast hmul
    have hpow_n : (n : ℝ) ^ n = (n : ℝ) ^ 2 * (n : ℝ) ^ (n - 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_pow, hpow_n]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hpow_ne : (n : ℝ) ^ (n - 2) ≠ 0 := by positivity
    field_simp
    calc (n.choose 2 : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 2) * 2
        = ((2 : ℝ) * (n.choose 2 : ℝ)) * ((n - 1 : ℕ) : ℝ) ^ (n - 2) := by ring
      _ = ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((n - 1 : ℕ) : ℝ) ^ (n - 2) := by rw [hch]
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - 2) * ((n - 1 : ℕ) : ℝ) := by ring
  have hexp_ge : (n : ℝ) / 8 ≤ ∑ f : Fin n → Fin n, (μ f).toReal * (sizeTwoCount f : ℝ) := by
    rw [hexp]
    have h1 := one_sub_inv_pow_ge_one_third (n := n) (by omega)
    have h2 : (n : ℝ) / 8 ≤ ((n - 1 : ℕ) : ℝ) / 2 * (1 / 3) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) / 2 := by positivity
    nlinarith
  -- Step 2: Deterministic upper bound `2 * sizeTwoCount f ≤ n`.
  have hle_half : ∀ f : Fin n → Fin n, (sizeTwoCount f : ℝ) ≤ (n : ℝ) / 2 := by
    intro f
    have hnat : 2 * sizeTwoCount f ≤ n := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) (uniBucket f) := by
        intro i _ j _ hij
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hi hj
        simp only [uniBucket, Finset.mem_filter] at hi hj
        exact hij (hi.2.symm.trans hj.2)
      have htot : ∑ j : Fin n, (uniBucket f j).card = n := by
        rw [← Finset.card_biUnion hdisj]
        have hun : (Finset.univ : Finset (Fin n)).biUnion (uniBucket f) = Finset.univ := by
          ext x; simp [uniBucket]
        rw [hun, Finset.card_univ, Fintype.card_fin]
      calc 2 * sizeTwoCount f
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ (uniBucket f j).card = 2), 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (uniBucket f j).card = 2),
              (uniBucket f j).card := by
            refine Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2.symm
        _ ≤ ∑ j : Fin n, (uniBucket f j).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = n := htot
    have : (2 : ℝ) * (sizeTwoCount f : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  -- Step 3: Reverse Markov inequality.
  set S : Set (Fin n → Fin n) := { f | (n : ℝ) / 16 ≤ (sizeTwoCount f : ℝ) }
  have hprob_eq : (μ.toOuterMeasure S).toReal =
      ∑ f : Fin n → Fin n, if f ∈ S then (μ f).toReal else 0 := by
    classical
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun f _ ↦ by
        simp only [Set.indicator_apply]
        split_ifs
        · exact PMF.apply_ne_top μ f
        · simp)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  have hpt : ∀ f : Fin n → Fin n,
      (μ f).toReal * (sizeTwoCount f : ℝ) ≤
        (μ f).toReal * ((n : ℝ) / 16) +
          (if f ∈ S then (μ f).toReal else 0) * ((n : ℝ) / 2) := by
    intro f
    have hmu0 : 0 ≤ (μ f).toReal := ENNReal.toReal_nonneg
    by_cases hf : f ∈ S
    · simp only [hf, ↓reduceIte]
      have h1 := hle_half f
      have h2 : 0 ≤ (μ f).toReal * ((n : ℝ) / 16) := by positivity
      nlinarith
    · simp only [hf, ↓reduceIte, zero_mul, add_zero]
      have hlt : (sizeTwoCount f : ℝ) < (n : ℝ) / 16 := not_le.mp hf
      nlinarith
  have hsum_mu : ∑ f : Fin n → Fin n, (μ f).toReal = 1 := by
    have h1 := μ.tsum_coe
    rw [tsum_fintype] at h1
    rw [← ENNReal.toReal_sum (fun f _ ↦ PMF.apply_ne_top μ f), h1, ENNReal.toReal_one]
  have hrev : (n : ℝ) / 8 ≤ (n : ℝ) / 16 + (μ.toOuterMeasure S).toReal * ((n : ℝ) / 2) := by
    calc (n : ℝ) / 8
        ≤ ∑ f : Fin n → Fin n, (μ f).toReal * (sizeTwoCount f : ℝ) := hexp_ge
      _ ≤ ∑ f : Fin n → Fin n, ((μ f).toReal * ((n : ℝ) / 16) +
            (if f ∈ S then (μ f).toReal else 0) * ((n : ℝ) / 2)) :=
          Finset.sum_le_sum fun f _ ↦ hpt f
      _ = (∑ f : Fin n → Fin n, (μ f).toReal) * ((n : ℝ) / 16) +
            (∑ f : Fin n → Fin n, if f ∈ S then (μ f).toReal else 0) * ((n : ℝ) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (n : ℝ) / 16 + (μ.toOuterMeasure S).toReal * ((n : ℝ) / 2) := by
          rw [hsum_mu, one_mul, hprob_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  nlinarith

/-- Level-2 `T`-round seed trace type for bucket `j` of a Level-1 hash `f : Fin n → Fin n`:
in each round `r : Fin T`, draws a fresh function `Fin n → Fin (b_j^2 - 1 + 1)`. -/
abbrev BucketTrace {n : ℕ} (f : Fin n → Fin n) (T : ℕ) (j : Fin n) : Type :=
  Fin T → (Fin n → Fin ((uniBucket f j).card ^ 2 - 1 + 1))

/-- Independent uniform Level-2 trace distribution across all `n` buckets for `T` rounds. -/
noncomputable def levelTwoTracePMF {n : ℕ} (f : Fin n → Fin n) (T : ℕ) :
    PMF (∀ j : Fin n, BucketTrace f T j) :=
  Cslib.Probability.PMF.pi fun j ↦ PMF.uniformOfFintype (BucketTrace f T j)

/-- Whether bucket `j` is still active at the start of round `t : Fin T` (it is non-empty and
every prior round `r < t` suffered a secondary collision on `uniBucket f j`). -/
def bucketActiveAt {n : ℕ} (f : Fin n → Fin n) {T : ℕ} (t : Fin T) (j : Fin n)
    (tr : BucketTrace f T j) : Prop :=
  0 < (uniBucket f j).card ∧
    ∀ r : Fin T, r.val < t.val → ¬ Set.InjOn (tr r) (uniBucket f j)

/-- Flattened array size `S_t = ∑_{j active at t} b_j^2` passed to `segor` in round `t`. -/
noncomputable def activeFlatSize {n : ℕ} (f : Fin n → Fin n) {T : ℕ} (t : Fin T)
    (ω : ∀ j : Fin n, BucketTrace f T j) : ℕ :=
  by
    classical
    exact ∑ j : Fin n, if bucketActiveAt f t j (ω j) then (uniBucket f j).card ^ 2 else 0

/-- Cumulative `segor` span over `T` synchronous rounds of flattened/sortless `segmake'_2`,
charging conservative `Nat.log 2 (S_t)` per round (since `Nat.log 2 S_t ≤ log₂ S_t`). -/
noncomputable def totalSegorSpan {n : ℕ} (f : Fin n → Fin n) (T : ℕ)
    (ω : ∀ j : Fin n, BucketTrace f T j) : ℕ :=
  ∑ t : Fin T, Nat.log 2 (activeFlatSize f t ω)

/-- Exact expected `T`-round `segor` span of synchronous flattened/sortless `segmake'_2` on `n`
keys under the canonical 2-universal `uniformHashFamily n`. -/
noncomputable def expectedFlattenedSpan (n T : ℕ) : ℝ :=
  if h : 0 < n then
    have : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
    ∑ f : Fin n → Fin n, ((PMF.uniformOfFintype (Fin n → Fin n)) f).toReal *
      ∑ ω : (∀ j : Fin n, BucketTrace f T j),
        (levelTwoTracePMF f T ω).toReal * (totalSegorSpan f T ω : ℝ)
  else
    0

/-- For a size-2 bucket `j`, the exact probability under `PMF.uniformOfFintype (BucketTrace f T j)`
that bucket `j` is still active at round `t : Fin T` equals `(1 / 4 : ℝ) ^ t.val`. -/
private theorem prob_bucketActiveAt_size_two {n T : ℕ} (f : Fin n → Fin n) (t : Fin T)
    {j : Fin n} (hj : (uniBucket f j).card = 2) :
    ∑ tr : BucketTrace f T j,
      ((PMF.uniformOfFintype (BucketTrace f T j)) tr).toReal *
        (if @Decidable.decide (bucketActiveAt f t j tr) (Classical.propDecidable _) then (1 : ℝ)
          else 0) =
      (1 / 4 : ℝ) ^ t.val := by
  classical
  have hrange : (uniBucket f j).card ^ 2 - 1 + 1 = 4 := by rw [hj]; decide
  obtain ⟨x, y, hxy, hBxy⟩ := Finset.card_eq_two.mp hj
  set A := Fin n → Fin ((uniBucket f j).card ^ 2 - 1 + 1)
  have hcardA : Fintype.card A = 4 ^ n := by
    simp [A, Fintype.card_fin, hrange]
  set Bad : Finset A := Finset.univ.filter fun g : A ↦ ¬ Set.InjOn g (uniBucket f j)
  have hBad_eq : Bad = Finset.univ.filter fun g : A ↦ g x = g y := by
    ext g
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hBxy, Set.InjOn,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hnot
      by_contra hne
      apply hnot
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl
    · intro heq hinj
      exact hxy (hinj (Or.inl rfl) (Or.inr rfl) heq)
  have hcardBad : Bad.card = 4 ^ (n - 1) := by
    rw [hBad_eq]
    have h4 := card_fun_eq_at_pair (n := n) (m := (uniBucket f j).card ^ 2 - 1 + 1) hxy
    simpa [hrange] using h4
  -- Count traces `tr : Fin T → A` such that `tr r ∈ Bad` for all `r < t.val`.
  have hact_iff : ∀ tr : Fin T → A,
      bucketActiveAt f t j tr ↔ ∀ r : Fin T, r.val < t.val → tr r ∈ Bad := by
    intro tr
    simp only [bucketActiveAt, Bad, Finset.mem_filter, Finset.mem_univ, true_and, hj,
      Nat.zero_lt_succ, true_and]
  have hcard_tr : (Finset.univ.filter fun tr : Fin T → A ↦ bucketActiveAt f t j tr).card =
      Bad.card ^ t.val * (Fintype.card A) ^ (T - t.val) := by
    let P : Fin T → Finset A := fun r ↦ if r.val < t.val then Bad else Finset.univ
    have hset : (Finset.univ.filter fun tr : Fin T → A ↦ bucketActiveAt f t j tr) =
        Fintype.piFinset P := by
      ext tr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hact_iff, P]
      constructor
      · intro h r
        split_ifs with hr
        · exact h r hr
        · exact Finset.mem_univ _
      · intro h r hr
        simpa [hr] using h r
    rw [hset, Fintype.card_piFinset]
    have hsplit : (Finset.univ : Finset (Fin T)) =
        (Finset.univ.filter fun r : Fin T ↦ r.val < t.val) ∪
          (Finset.univ.filter fun r : Fin T ↦ ¬ r.val < t.val) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      exact iff_of_true trivial (em (r.val < t.val))
    have hdisj_r : Disjoint (Finset.univ.filter fun r : Fin T ↦ r.val < t.val)
        (Finset.univ.filter fun r : Fin T ↦ ¬ r.val < t.val) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [hsplit, Finset.prod_union hdisj_r]
    have hp1 : (∏ r ∈ Finset.univ.filter (fun r : Fin T ↦ r.val < t.val), (P r).card) =
        Bad.card ^ t.val := by
      have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin T ↦ r.val < t.val), (P r).card = Bad.card :=
        fun r hr ↦ by
          have hlt : r.val < t.val := (Finset.mem_filter.mp hr).2
          simp only [P, hlt, ↓reduceIte]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
      congr 1
      have hcard_lt : (Finset.univ.filter fun r : Fin T ↦ r.val < t.val).card = t.val := by
        let e : {r : Fin T // r.val < t.val} ≃ Fin t.val :=
          { toFun := fun r ↦ ⟨r.1.val, r.2⟩
            invFun := fun k ↦ ⟨⟨k.val, lt_trans k.isLt t.isLt⟩, k.isLt⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
      exact hcard_lt
    have hp2 : (∏ r ∈ Finset.univ.filter (fun r : Fin T ↦ ¬ r.val < t.val), (P r).card) =
        (Fintype.card A) ^ (T - t.val) := by
      have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin T ↦ ¬ r.val < t.val),
          (P r).card = Fintype.card A :=
        fun r hr ↦ by
          have hnot : ¬ r.val < t.val := (Finset.mem_filter.mp hr).2
          simp only [P, hnot, ↓reduceIte, Finset.card_univ]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
      congr 1
      have hcard_ge : (Finset.univ.filter fun r : Fin T ↦ ¬ r.val < t.val).card = T - t.val := by
        have h1 : (Finset.univ.filter fun r : Fin T ↦ r.val < t.val).card +
            (Finset.univ.filter fun r : Fin T ↦ ¬ r.val < t.val).card = T := by
          rw [← Finset.card_union_of_disjoint hdisj_r, ← hsplit, Finset.card_univ, Fintype.card_fin]
        have hlt_c : (Finset.univ.filter fun r : Fin T ↦ r.val < t.val).card = t.val := by
          let e : {r : Fin T // r.val < t.val} ≃ Fin t.val :=
            { toFun := fun r ↦ ⟨r.1.val, r.2⟩
              invFun := fun k ↦ ⟨⟨k.val, lt_trans k.isLt t.isLt⟩, k.isLt⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
        omega
      exact hcard_ge
    rw [hp1, hp2]
  have hmu : ∀ tr : BucketTrace f T j,
      ((PMF.uniformOfFintype (BucketTrace f T j)) tr).toReal =
        ((Fintype.card (Fin T → A) : ℝ))⁻¹ := by
    intro tr
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rfl
  simp_rw [hmu, ← Finset.mul_sum]
  have hsum_ind : (∑ tr : BucketTrace f T j,
      if @Decidable.decide (bucketActiveAt f t j tr) (Classical.propDecidable _) then (1 : ℝ)
        else 0) =
      ((Finset.univ.filter fun tr : Fin T → A ↦ bucketActiveAt f t j tr).card : ℝ) := by
    have h1 : (∑ tr : Fin T → A,
        if @Decidable.decide (bucketActiveAt f t j tr) (Classical.propDecidable _) then (1 : ℝ)
          else 0) =
        ∑ tr : Fin T → A, if bucketActiveAt f t j tr then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun tr _ ↦ ?_
      by_cases h : bucketActiveAt f t j tr <;> simp [h]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_ind, hcard_tr, Fintype.card_fun, Fintype.card_fin, hcardA, hcardBad]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 x)
  have ht_le : t.val ≤ T := le_of_lt t.isLt
  have h4n : (4 : ℝ) ^ n = (4 : ℝ) ^ (n - 1) * 4 := by
    rw [← pow_succ, Nat.sub_add_cancel hn1]
  have hpowT : ((4 : ℝ) ^ n) ^ T = ((4 : ℝ) ^ n) ^ t.val * ((4 : ℝ) ^ n) ^ (T - t.val) := by
    rw [← pow_add, Nat.add_sub_of_le ht_le]
  push_cast
  rw [hpowT, h4n, mul_pow]
  field_simp
  rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]

/-- Conditional single-round span lower bound: if `f` has at least `n / 16` buckets of size 2
and `4 * t.val + 10 ≤ Nat.log 2 n`, then the expected `segor` span of round `t` is at least
`((Nat.log 2 n / 2 : ℕ) : ℝ) / 2`. -/
private theorem cond_round_span_ge {n T : ℕ} (hn : 4 ≤ n) (f : Fin n → Fin n)
    (hf : (n : ℝ) / 16 ≤ (sizeTwoCount f : ℝ)) (t : Fin T)
    (ht : 4 * t.val + 10 ≤ Nat.log 2 n) :
    ((Nat.log 2 n / 2 : ℕ) : ℝ) / 2 ≤
      ∑ ω : (∀ j : Fin n, BucketTrace f T j),
        (levelTwoTracePMF f T ω).toReal * (Nat.log 2 (activeFlatSize f t ω) : ℝ) := by
  classical
  set L := Nat.log 2 n
  set p := fun j : Fin n ↦ PMF.uniformOfFintype (BucketTrace f T j)
  set score : ∀ j : Fin n, BucketTrace f T j → ℝ := fun j tr ↦
    if (uniBucket f j).card = 2 ∧ bucketActiveAt f t j tr then 1 else 0
  have hscore_icc : ∀ j tr, tr ∈ (p j).support → score j tr ∈ Set.Icc 0 1 := by
    intro j tr _
    dsimp only [score]
    split_ifs <;> simp
  -- Exact mean of `∑ j, score j (ω j)` is `sizeTwoCount f * (1/4)^t`.
  have hmean : (∑ j : Fin n, ∑ tr : BucketTrace f T j, (p j tr).toReal * score j tr) =
      (sizeTwoCount f : ℝ) * (1 / 4 : ℝ) ^ t.val := by
    have hj_term : ∀ j : Fin n,
        (∑ tr : BucketTrace f T j, (p j tr).toReal * score j tr) =
          if (uniBucket f j).card = 2 then (1 / 4 : ℝ) ^ t.val else 0 := by
      intro j
      by_cases hj : (uniBucket f j).card = 2
      · rw [ite_eq_left hj]
        have heq : ∀ tr : BucketTrace f T j,
            score j tr = if @Decidable.decide (bucketActiveAt f t j tr) (Classical.propDecidable _)
              then (1 : ℝ) else 0 := by
          intro tr
          dsimp only [score]
          by_cases hact : bucketActiveAt f t j tr <;> simp [hj, hact]
        simp_rw [heq]
        exact prob_bucketActiveAt_size_two f t hj
      · rw [ite_eq_right hj]
        exact Finset.sum_eq_zero fun tr _ ↦ by simp [score, hj]
    simp_rw [hj_term, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  set μ : ℝ := (sizeTwoCount f : ℝ) * (1 / 4 : ℝ) ^ t.val
  have hμ_nonneg : 0 ≤ μ := by positivity
  -- Apply Hoeffding (`Cslib.Probability.PMF.pi_sum_le_mean_sub`) with `bound = 1, ε = μ / 2`.
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub p score (bound := 1) (ε := μ / 2)
    (by norm_num) hscore_icc (by linarith)
  rw [hmean, Fintype.card_fin] at hhoeff
  -- Show the Hoeffding RHS `exp(-2*(μ/2)^2 / n) ≤ 1/2`.
  have hpow2_le : (2 : ℝ) ^ L ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have h16_bound : (1024 : ℝ) * (16 : ℝ) ^ t.val ≤ (n : ℝ) := by
    have hnat : 1024 * 16 ^ t.val ≤ 2 ^ L := by
      have h1 : 1024 * 16 ^ t.val = 2 ^ (4 * t.val + 10) := by
        have h16 : (16 : ℕ) ^ t.val = 2 ^ (4 * t.val) := by
          rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
        rw [h16, show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
        congr 1; omega
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) ht
    have hcast : (1024 : ℝ) * (16 : ℝ) ^ t.val ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    linarith
  have hexp_le : Real.exp (-2 * (μ / 2) ^ 2 / ((n : ℝ) * 1 ^ 2)) ≤ 1 / 2 := by
    have harg : -2 * (μ / 2) ^ 2 / ((n : ℝ) * 1 ^ 2) ≤ -2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h16_pos : (0 : ℝ) < (16 : ℝ) ^ t.val := by positivity
      have hsq_mu : (n : ℝ) ^ 2 / (256 * (16 : ℝ) ^ t.val) ≤ μ ^ 2 := by
        have h1 : (n : ℝ) / 16 * (1 / 4 : ℝ) ^ t.val ≤ μ :=
          mul_le_mul_of_nonneg_right hf (by positivity)
        have h2 : ((n : ℝ) / 16 * (1 / 4 : ℝ) ^ t.val) ^ 2 ≤ μ ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : ((n : ℝ) / 16 * (1 / 4 : ℝ) ^ t.val) ^ 2 =
            (n : ℝ) ^ 2 / (256 * (16 : ℝ) ^ t.val) := by
          rw [mul_pow, div_pow, ← pow_mul]
          have h42 : (1 / 4 : ℝ) ^ (t.val * 2) = ((16 : ℝ) ^ t.val)⁻¹ := by
            rw [mul_comm, pow_mul, show ((1 / 4 : ℝ) ^ 2) = (16 : ℝ)⁻¹ by norm_num, inv_pow]
          rw [h42]
          ring
        linarith
      simp only [one_pow, mul_one]
      rw [div_le_iff₀ hn_pos]
      have h4 : (2 : ℝ) * (n : ℝ) ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / (256 * (16 : ℝ) ^ t.val)) := by
        rw [show (1 / 2 : ℝ) * ((n : ℝ) ^ 2 / (256 * (16 : ℝ) ^ t.val)) =
            (n : ℝ) ^ 2 / (512 * (16 : ℝ) ^ t.val) by ring,
          le_div_iff₀ (by positivity)]
        nlinarith [h16_bound]
      nlinarith
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    exact le_trans (Real.exp_le_exp.mpr harg) hexp2
  have hbad_le : ((levelTwoTracePMF f T).toOuterMeasure
      { ω | ∑ j, score j (ω j) ≤ μ - μ / 2 }).toReal ≤ 1 / 2 :=
    le_trans hhoeff hexp_le
  -- On the complement event `μ / 2 < ∑ j, score j (ω j)`, prove `L / 2 ≤ Nat.log 2 activeFlatSize`.
  set Good : Set (∀ j : Fin n, BucketTrace f T j) := { ω | μ / 2 < ∑ j, score j (ω j) }
  have hgood_ge : (1 / 2 : ℝ) ≤ ((levelTwoTracePMF f T).toOuterMeasure Good).toReal := by
    have hcompl : Good = ({ ω | ∑ j, score j (ω j) ≤ μ - μ / 2 })ᶜ := by
      ext ω
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      constructor <;> intro h <;> linarith
    have hsum1 : ((levelTwoTracePMF f T).toOuterMeasure Good).toReal +
        ((levelTwoTracePMF f T).toOuterMeasure
          { ω | ∑ j, score j (ω j) ≤ μ - μ / 2 }).toReal = 1 := by
      have h_union : (levelTwoTracePMF f T).toOuterMeasure Good +
          (levelTwoTracePMF f T).toOuterMeasure { ω | ∑ j, score j (ω j) ≤ μ - μ / 2 } = 1 := by
        rw [hcompl, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
        have hpt : ∀ ω, (({ ω | ∑ j, score j (ω j) ≤ μ - μ / 2 })ᶜ).indicator
              (levelTwoTracePMF f T) ω +
            ({ ω | ∑ j, score j (ω j) ≤ μ - μ / 2 }).indicator
              (levelTwoTracePMF f T) ω = levelTwoTracePMF f T ω := by
          intro ω
          simp only [Set.indicator_apply]
          by_cases hω : ω ∈ { ω | ∑ j, score j (ω j) ≤ μ - μ / 2 } <;> simp [hω]
        have hsum1_pmf := (levelTwoTracePMF f T).tsum_coe
        rw [tsum_fintype] at hsum1_pmf
        rw [Finset.sum_congr rfl fun ω _ ↦ hpt ω, hsum1_pmf]
      have hne1 : (levelTwoTracePMF f T).toOuterMeasure Good ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at h_union
        exact ENNReal.top_ne_one h_union
      have hne2 : (levelTwoTracePMF f T).toOuterMeasure
          { ω | ∑ j, score j (ω j) ≤ μ - μ / 2 } ≠ ⊤ := by
        intro htop
        rw [htop, add_top] at h_union
        exact ENNReal.top_ne_one h_union
      rw [← ENNReal.toReal_add hne1 hne2, h_union, ENNReal.toReal_one]
    linarith
  have hlog_on_good : ∀ ω ∈ Good, (L / 2 : ℕ) ≤ Nat.log 2 (activeFlatSize f t ω) := by
    intro ω hω
    have h4_le : 4 * (∑ j : Fin n, score j (ω j)) ≤ (activeFlatSize f t ω : ℝ) := by
      have hsum_le : ∑ j : Fin n, 4 * score j (ω j) ≤
          ∑ j : Fin n,
            (if bucketActiveAt f t j (ω j) then ((uniBucket f j).card ^ 2 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [score]
        by_cases hact : bucketActiveAt f t j (ω j)
        · by_cases h2 : (uniBucket f j).card = 2
          · simp [hact, h2]; norm_num
          · simp [hact, h2]
        · simp [hact]
      rw [← Finset.mul_sum] at hsum_le
      have hcast_eq : (activeFlatSize f t ω : ℝ) =
          ∑ j : Fin n,
            (if bucketActiveAt f t j (ω j) then ((uniBucket f j).card ^ 2 : ℝ) else 0) := by
        unfold activeFlatSize
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      linarith
    have hpow_le : (2 : ℝ) ^ (L / 2) ≤ (activeFlatSize f t ω : ℝ) := by
      have hpow4 : (4 : ℝ) ^ t.val = (2 : ℝ) ^ (2 * t.val) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      have hexp_nat : 2 * t.val + 3 + L / 2 ≤ L := by omega
      have h2_le_n : (8 : ℝ) * (4 : ℝ) ^ t.val * (2 : ℝ) ^ (L / 2) ≤ (n : ℝ) := by
        have hnat : 8 * 4 ^ t.val * 2 ^ (L / 2) ≤ 2 ^ L := by
          have h1 : 8 * 4 ^ t.val * 2 ^ (L / 2) = 2 ^ (2 * t.val + 3 + L / 2) := by
            have h4 : (4 : ℕ) ^ t.val = 2 ^ (2 * t.val) := by
              rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
            rw [h4, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, ← pow_add]
            congr 1; omega
          rw [h1]
          exact Nat.pow_le_pow_right (by decide) hexp_nat
        have hcast : (8 : ℝ) * (4 : ℝ) ^ t.val * (2 : ℝ) ^ (L / 2) ≤ (2 : ℝ) ^ L := by
          exact_mod_cast hnat
        linarith
      have h4μ : (2 : ℝ) ^ (L / 2) ≤ 2 * μ := by
        have h1 : (n : ℝ) / (8 * (4 : ℝ) ^ t.val) ≤ 2 * μ := by
          have h2 : (n : ℝ) / 16 * (1 / 4 : ℝ) ^ t.val ≤ μ :=
            mul_le_mul_of_nonneg_right hf (by positivity)
          have h3 : 2 * ((n : ℝ) / 16 * (1 / 4 : ℝ) ^ t.val) =
              (n : ℝ) / (8 * (4 : ℝ) ^ t.val) := by
            rw [one_div, inv_pow]; ring
          linarith
        have h2 : (2 : ℝ) ^ (L / 2) ≤ (n : ℝ) / (8 * (4 : ℝ) ^ t.val) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [h2_le_n]
        linarith
      have hω' : μ / 2 < ∑ j : Fin n, score j (ω j) := hω
      linarith
    have hnat_pow : 2 ^ (L / 2) ≤ activeFlatSize f t ω := by exact_mod_cast hpow_le
    exact Nat.le_log_of_pow_le (by decide) hnat_pow
  -- Markov lower bound from `Good`.
  have hprob_good_eq : ((levelTwoTracePMF f T).toOuterMeasure Good).toReal =
      ∑ ω, if ω ∈ Good then (levelTwoTracePMF f T ω).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ by
        simp only [Set.indicator_apply]
        split_ifs
        · exact PMF.apply_ne_top _ ω
        · simp)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  calc ((L / 2 : ℕ) : ℝ) / 2
      ≤ ((L / 2 : ℕ) : ℝ) * ((levelTwoTracePMF f T).toOuterMeasure Good).toReal := by
        have hnonneg : (0 : ℝ) ≤ (L / 2 : ℕ) := by positivity
        nlinarith [hgood_ge]
    _ = ∑ ω, (if ω ∈ Good then (levelTwoTracePMF f T ω).toReal else 0) * ((L / 2 : ℕ) : ℝ) := by
        rw [hprob_good_eq, ← Finset.sum_mul, mul_comm]
    _ ≤ ∑ ω, (levelTwoTracePMF f T ω).toReal * (Nat.log 2 (activeFlatSize f t ω) : ℝ) := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases hω : ω ∈ Good
        · simp only [hω, ↓reduceIte]
          have h1 : ((L / 2 : ℕ) : ℝ) ≤ (Nat.log 2 (activeFlatSize f t ω) : ℝ) := by
            exact_mod_cast hlog_on_good ω hω
          exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        · simp only [hω, ↓reduceIte, zero_mul]
          positivity

/-- **Quadratic-logarithmic expected span lower bound (`Ω((log n)²)`)**: for every `n ≥ 4` and
horizon `T ≥ Nat.log 2 n`, the expected cumulative `segor` span of synchronous flattened/sortless
`segmake'_2` under the canonical 2-universal `uniformHashFamily n` satisfies
`expectedFlattenedSpan n T ≥ (1 / 16) * ⌊(⌊log₂ n⌋ - 10) / 4⌋ * ⌊⌊log₂ n⌋ / 2⌋`. -/
theorem expectedFlattenedSpan_lower_bound {n T : ℕ} (hn : 4 ≤ n) (hT : Nat.log 2 n ≤ T) :
    (1 / 16 : ℝ) * (((Nat.log 2 n - 10) / 4 : ℕ) : ℝ) * ((Nat.log 2 n / 2 : ℕ) : ℝ) ≤
      expectedFlattenedSpan n T := by
  classical
  set L := Nat.log 2 n
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  unfold expectedFlattenedSpan
  rw [dite_eq_left hn_pos]
  -- For any `f` with `sizeTwoCount f ≥ n / 16`, bound the inner expected total span.
  set GoodF : Set (Fin n → Fin n) := { f | (n : ℝ) / 16 ≤ (sizeTwoCount f : ℝ) }
  have hinner : ∀ f ∈ GoodF,
      (((L - 10) / 4 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) / 2) ≤
        ∑ ω : (∀ j : Fin n, BucketTrace f T j),
          (levelTwoTracePMF f T ω).toReal * (totalSegorSpan f T ω : ℝ) := by
    intro f hf
    have hswap : (∑ ω : (∀ j : Fin n, BucketTrace f T j),
          (levelTwoTracePMF f T ω).toReal * (totalSegorSpan f T ω : ℝ)) =
        ∑ t : Fin T, ∑ ω : (∀ j : Fin n, BucketTrace f T j),
          (levelTwoTracePMF f T ω).toReal * (Nat.log 2 (activeFlatSize f t ω) : ℝ) := by
      simp only [totalSegorSpan, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    set ActiveT : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ t.val < (L - 10) / 4
    have hcard_T : ActiveT.card = (L - 10) / 4 := by
      have hle_T : (L - 10) / 4 ≤ T := by omega
      let e : {t : Fin T // t.val < (L - 10) / 4} ≃ Fin ((L - 10) / 4) :=
        { toFun := fun t ↦ ⟨t.1.val, t.2⟩
          invFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hle_T⟩, k.isLt⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    calc (((L - 10) / 4 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) / 2)
        = ∑ _t ∈ ActiveT, (((L / 2 : ℕ) : ℝ) / 2) := by
          rw [Finset.sum_const, hcard_T, nsmul_eq_mul]
      _ ≤ ∑ t ∈ ActiveT, ∑ ω : (∀ j : Fin n, BucketTrace f T j),
            (levelTwoTracePMF f T ω).toReal * (Nat.log 2 (activeFlatSize f t ω) : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_lt : t.val < (L - 10) / 4 := (Finset.mem_filter.mp ht).2
          exact cond_round_span_ge hn f hf t (by omega)
      _ ≤ ∑ t : Fin T, ∑ ω : (∀ j : Fin n, BucketTrace f T j),
            (levelTwoTracePMF f T ω).toReal * (Nat.log 2 (activeFlatSize f t ω) : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ by positivity
  have hprobF := prob_sizeTwoCount_ge hn
  have hprobF_eq : ((PMF.uniformOfFintype (Fin n → Fin n)).toOuterMeasure GoodF).toReal =
      ∑ f : Fin n → Fin n,
        if f ∈ GoodF then ((PMF.uniformOfFintype (Fin n → Fin n)) f).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun f _ ↦ by
        simp only [Set.indicator_apply]
        split_ifs
        · exact PMF.apply_ne_top _ f
        · simp)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [Set.indicator_apply]
    split_ifs <;> simp
  calc (1 / 16 : ℝ) * (((L - 10) / 4 : ℕ) : ℝ) * ((L / 2 : ℕ) : ℝ)
      = (1 / 8 : ℝ) * ((((L - 10) / 4 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) / 2)) := by ring
    _ ≤ ((PMF.uniformOfFintype (Fin n → Fin n)).toOuterMeasure GoodF).toReal *
          ((((L - 10) / 4 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hprobF (by positivity)
    _ = ∑ f : Fin n → Fin n,
          (if f ∈ GoodF then ((PMF.uniformOfFintype (Fin n → Fin n)) f).toReal else 0) *
            ((((L - 10) / 4 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) / 2)) := by
        rw [hprobF_eq, ← Finset.sum_mul]
    _ ≤ ∑ f : Fin n → Fin n, ((PMF.uniformOfFintype (Fin n → Fin n)) f).toReal *
          ∑ ω : (∀ j : Fin n, BucketTrace f T j),
            (levelTwoTracePMF f T ω).toReal * (totalSegorSpan f T ω : ℝ) := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        by_cases hf : f ∈ GoodF
        · simp only [hf, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left (hinner f hf) ENNReal.toReal_nonneg
        · simp only [hf, ↓reduceIte, zero_mul]
          exact mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- **Disproof of the claimed `O(log n)` expected span (`main.tex:668-672, 1290-1291`)**:
there is no constant `C : ℝ` such that `expectedFlattenedSpan n n ≤ C * (Real.log n + 1)` for
all `n ≥ 1`, even though `uniformHashFamily n` is genuinely 2-universal for every `n`. -/
theorem not_expectedFlattenedSpan_bigO_log :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → expectedFlattenedSpan n n ≤ C * (Real.log n + 1) := by
  rintro ⟨C, hC⟩
  -- Pick `m` large enough that `2 ^ m ≥ 4` and `(m - 10)/4 * (m/2) / 16 > C * (m + 1)`.
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
  set m : ℕ := 128 * (k + 2) + 14
  set n : ℕ := 2 ^ m
  have hn1 : 1 ≤ n := Nat.one_le_pow m 2 (by decide)
  have hn4 : 4 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [n] using this
  have hlog_n : Nat.log 2 n = m := Nat.log_pow (by decide) m
  have hT : Nat.log 2 n ≤ n := by
    rw [hlog_n]
    exact le_of_lt (Nat.lt_two_pow_self (n := m))
  have hlb := expectedFlattenedSpan_lower_bound hn4 hT
  have hub := hC n hn1
  rw [hlog_n] at hlb
  have hreal_log : Real.log (n : ℝ) ≤ (m : ℝ) := by
    have h1 : (n : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast rfl
    rw [h1, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simpa using mul_le_mul_of_nonneg_left hlog2 hm0
  have hC_bound : C * (Real.log (n : ℝ) + 1) ≤ (k : ℝ) * ((m : ℝ) + 1) := by
    have hlog_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      linarith
    have hC_le_k : C ≤ (k : ℝ) := le_trans (le_max_left C 0) (le_of_lt hk)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc C * (Real.log (n : ℝ) + 1)
        ≤ (k : ℝ) * (Real.log (n : ℝ) + 1) := mul_le_mul_of_nonneg_right hC_le_k hlog_nonneg
      _ ≤ (k : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hk0
  have hdiv1 : ((m - 10) / 4 : ℕ) = 32 * (k + 2) + 1 := by omega
  have hdiv2 : (m / 2 : ℕ) = 64 * (k + 2) + 7 := by omega
  rw [hdiv1, hdiv2] at hlb
  have hstrict : (k : ℝ) * ((m : ℝ) + 1) <
      (1 / 16 : ℝ) * ((32 * (k + 2) + 1 : ℕ) : ℝ) * ((64 * (k + 2) + 7 : ℕ) : ℝ) := by
    have hm_eq : (m : ℝ) = 128 * ((k : ℝ) + 2) + 14 := by exact_mod_cast rfl
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff : (1 / 16 : ℝ) * ((32 * (k + 2) + 1 : ℕ) : ℝ) * ((64 * (k + 2) + 7 : ℕ) : ℝ) -
        (k : ℝ) * ((m : ℝ) + 1) =
        259 * (k : ℝ) + 8775 / 16 := by
      push_cast
      rw [hm_eq]
      ring
    linarith
  linarith

end LowerBound

end Papers.arxiv_2508_11443
