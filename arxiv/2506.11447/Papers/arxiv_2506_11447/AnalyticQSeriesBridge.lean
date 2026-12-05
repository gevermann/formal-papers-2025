module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kaur and M. Rana, "Partitions with unique
   largest part and their generating functions", arXiv:2506.11447 (v1),
   https://arxiv.org/abs/2506.11447v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.SchurPartition.ModSix

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.Analysis.QCalculus.Summation
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Papers.arxiv_2506_11447.FormalQSeriesBridge
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Analytic $q$-Series Bridges for Integer Partitions on $\lVert q \rVert < 1$

Analytic (`TauCeti.qPochhammerInf` on $\lVert q \rVert < 1$) generating-function identities and
geometric subtraction series for restricted and distinct integer partitions (`Nat.Partition`),
formalized under standard Lean axioms in support of `arXiv:2506.11447v1`.

## Main declarations

- Convergence helpers, parity reindexing, and analytic distinct-restricted Euler product:
  `Papers.arxiv_2506_11447.summable_norm_natCast_mul_pow_of_le_card_partition`,
  `Papers.arxiv_2506_11447.summable_natCast_mul_pow_of_le_card_partition`,
  `Papers.arxiv_2506_11447.hasSum_of_odd_eq_zero`,
  `Papers.arxiv_2506_11447.tsum_of_odd_eq_zero`,
  `Papers.arxiv_2506_11447.hasProd_tsum_card_restricted_inter_distincts`.
- Even-power (`q ^ (2 * m)`) analytic `HasSum` and `tsum` identities on $\lVert q \rVert < 1$:
  `Papers.arxiv_2506_11447.hasSum_card_partition_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_card_partition_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_card_distincts_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_card_distincts_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_card_odds_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_card_odds_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_card_oddDistincts_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_card_oddDistincts_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_card_modThreeDistincts_aux_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_card_modThreeDistincts_aux_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_card_modSixOneOrFive_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_card_modSixOneOrFive_pow_two_mul`.
- Geometric subtraction `HasSum` and `tsum` identities on $\lVert q \rVert < 1$:
  `Papers.arxiv_2506_11447.hasSum_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_ite_zero_or_odd_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_ite_zero_or_odd_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_ite_zero_or_not_dvd_three_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_ite_zero_or_not_dvd_three_pow_two_mul`,
  `Papers.arxiv_2506_11447.hasSum_ite_zero_or_modSix_pow_two_mul`,
  `Papers.arxiv_2506_11447.tsum_ite_zero_or_modSix_pow_two_mul`.

## Source correspondence

Supports the analytic generating-function proofs in `JIS.tex`
(Section 1 introduction and Section 2 proofs of `\label{theorem1}`--`\label{theorem5}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Filter Nat.Partition PaperLib.Nat.Partition
open scoped BigOperators Finset Topology

/-! ### Convergence Helpers and Analytic Distinct-Restricted Euler Product on `‖Q‖ < 1` -/

private lemma norm_natCast_le_natCast {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

/-- Absolute summability of `∑ (c n : 𝕜) * q ^ n` for `‖q‖ < 1` whenever `c n ≤ p(n)`. -/
theorem summable_norm_natCast_mul_pow_of_le_card_partition
    {𝕜 : Type*} [NormedField 𝕜] {c : ℕ → ℕ}
    (hc : ∀ n, c n ≤ Fintype.card n.Partition) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(c n : 𝕜) * q ^ n‖) := by
  have hdom : Summable (fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n) := by
    have h := Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one
      (by rwa [abs_of_nonneg (norm_nonneg q)] : |‖q‖| < 1)
    simpa only [Combinatorics.weightedPartitionCount_const_one] using h
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  have hcn : (c n : ℝ) ≤ (Fintype.card n.Partition : ℝ) := by exact_mod_cast hc n
  exact mul_le_mul_of_nonneg_right ((norm_natCast_le_natCast (𝕜 := 𝕜) (c n)).trans hcn)
    (pow_nonneg (norm_nonneg q) n)

/-- Summability of `∑ (c n : 𝕜) * q ^ n` for `‖q‖ < 1` in a complete normed field whenever
`c n ≤ p(n)`. -/
theorem summable_natCast_mul_pow_of_le_card_partition
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {c : ℕ → ℕ}
    (hc : ∀ n, c n ≤ Fintype.card n.Partition) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (c n : 𝕜) * q ^ n) :=
  (summable_norm_natCast_mul_pow_of_le_card_partition hc hq).of_norm

/-- Reindexing helper: if `f (2 * m + 1) = 0` for all `m`, then `HasSum (fun m ↦ f (2 * m)) S`
implies `HasSum f S`. -/
theorem hasSum_of_odd_eq_zero {𝕜 : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜]
    {f : ℕ → 𝕜} {S : 𝕜} (hodd : ∀ m, f (2 * m + 1) = 0)
    (heven : HasSum (fun m ↦ f (2 * m)) S) : HasSum f S := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ 2 * m) → f n = 0 := by
    intro n hn
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact absurd ⟨m, rfl⟩ hn
    · exact hodd m
  exact (hinj.hasSum_iff hsupp).mp heven

/-- Reindexing helper: if `f (2 * m + 1) = 0` for all `m`, then
`∑' n, f n = ∑' m, f (2 * m)`. -/
theorem tsum_of_odd_eq_zero {𝕜 : Type*} [AddCommMonoid 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    {f : ℕ → 𝕜} (hodd : ∀ m, f (2 * m + 1) = 0) :
    (∑' n : ℕ, f n) = ∑' m : ℕ, f (2 * m) := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ 2 * m) → f n = 0 := by
    intro n hn
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact absurd ⟨m, rfl⟩ hn
    · exact hodd m
  by_cases hsum : Summable (fun m : ℕ ↦ f (2 * m))
  · exact (hasSum_of_odd_eq_zero hodd hsum.hasSum).tsum_eq
  · have hsum' : ¬ Summable f := fun hf ↦ hsum ((hinj.summable_iff hsupp).mpr hf)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum']

/-- Analytic infinite-product identity for distinct partitions satisfying `p` on `‖Q‖ < 1`. -/
theorem hasProd_tsum_card_restricted_inter_distincts
    {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (p : ℕ → Prop) [DecidablePred p] {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    HasProd (fun k : ℕ ↦ if p (k + 1) then 1 + Q ^ (k + 1) else 1)
      (∑' m : ℕ, (#(restricted m p ∩ distincts m) : 𝕜) * Q ^ m) := by
  have hmul : Multipliable fun k : ℕ ↦ if p (k + 1) then 1 + Q ^ (k + 1) else 1 := by
    have hsum_norm : Summable fun k : ℕ ↦
        ‖(if p (k + 1) then 1 + Q ^ (k + 1) else 1) - 1‖ := by
      refine (summable_geometric_of_lt_one (norm_nonneg Q) hQ).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      split_ifs
      · rw [add_sub_cancel_left, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg Q) hQ.le (Nat.le_succ k)
      · rw [sub_self, norm_zero]
        exact pow_nonneg (norm_nonneg Q) k
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum_norm
  rw [hmul.hasProd_iff_tendsto_nat]
  let cTrunc : ℕ → ℕ → ℕ :=
    fun N m ↦ #(restricted m (fun x ↦ x ≤ N ∧ p x) ∩ distincts m)
  have hprod_eq : ∀ N : ℕ,
      (∏ k ∈ Finset.range N, if p (k + 1) then 1 + Q ^ (k + 1) else 1) =
        ∑' m : ℕ, (cTrunc N m : 𝕜) * Q ^ m := by
    intro N
    let M : ℕ := ∑ k ∈ Finset.range N, (k + 1)
    let S : Finset (Finset ℕ) :=
      (Finset.range N).powerset.filter fun s ↦ ∀ k ∈ s, p (k + 1)
    have hLHS :
        (∏ k ∈ Finset.range N, if p (k + 1) then 1 + Q ^ (k + 1) else 1) =
          ∑ s ∈ S, Q ^ (∑ k ∈ s, (k + 1)) := by
      have hrew :
          (∏ k ∈ Finset.range N, if p (k + 1) then 1 + Q ^ (k + 1) else 1) =
            ∏ k ∈ Finset.range N, (1 + if p (k + 1) then Q ^ (k + 1) else 0) :=
        Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp
      rw [hrew, Finset.prod_one_add]
      symm
      calc ∑ s ∈ S, Q ^ (∑ k ∈ s, (k + 1))
          = ∑ s ∈ S, ∏ k ∈ s, (if p (k + 1) then Q ^ (k + 1) else 0) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [Finset.mem_filter] at hs
            rw [← Finset.prod_pow_eq_pow_sum]
            exact (Finset.prod_congr rfl fun k hk ↦ by simp [hs.2 k hk]).symm
        _ = ∑ s ∈ (Finset.range N).powerset, ∏ k ∈ s, (if p (k + 1) then Q ^ (k + 1) else 0) := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hns ↦ ?_
            rw [Finset.mem_filter] at hns
            have hnot : ¬ ∀ k ∈ s, p (k + 1) := fun h ↦ hns ⟨hs, h⟩
            push Not at hnot
            obtain ⟨k, hk, hnp⟩ := hnot
            exact Finset.prod_eq_zero hk (by simp [hnp])
    have hcard_fib : ∀ m : ℕ,
        cTrunc N m = #(S.filter fun s ↦ ∑ k ∈ s, (k + 1) = m) := by
      intro m
      dsimp only [cTrunc]
      refine Finset.card_bij (fun q _ ↦ (Finset.range N).filter (fun k ↦ k + 1 ∈ q.parts))
        ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_inter, restricted, distincts, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq
        simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.filter_subset, true_and]
        refine ⟨fun k hk ↦ (hq.1 (k + 1) hk.2).2, ?_⟩
        have hmap : ((Finset.range N).filter (fun k ↦ k + 1 ∈ q.parts)).map
            (addRightEmbedding 1) = q.parts.toFinset := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range,
            addRightEmbedding_apply, Multiset.mem_toFinset]
          constructor
          · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk
          · intro hx
            have hxpos : 0 < x := q.parts_pos hx
            have hxle : x ≤ N := (hq.1 x hx).1
            exact ⟨x - 1, ⟨by omega, by rwa [Nat.sub_add_cancel hxpos]⟩,
              Nat.sub_add_cancel hxpos⟩
        have hsum := congrArg (Finset.sum · id) hmap
        rw [Finset.sum_map] at hsum
        have hpartsum : ∑ x ∈ q.parts.toFinset, x = m := by
          change (q.parts.toFinset.val.map id).sum = m
          rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hq.2, q.parts_sum]
        simpa only [addRightEmbedding_apply, id_eq] using hsum.trans hpartsum
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_inter, restricted, distincts, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq₁ hq₂
        have htf : q₁.parts.toFinset = q₂.parts.toFinset := by
          ext x
          simp only [Multiset.mem_toFinset]
          by_cases hx0 : x = 0
          · subst hx0
            exact ⟨fun h ↦ absurd (q₁.parts_pos h) (by decide),
              fun h ↦ absurd (q₂.parts_pos h) (by decide)⟩
          · have hiff : ∀ q ∈ restricted m (fun y ↦ y ≤ N ∧ p y) ∩ distincts m,
                x ∈ q.parts ↔
                  x - 1 ∈ (Finset.range N).filter (fun k ↦ k + 1 ∈ q.parts) := by
              intro q hq
              simp only [Finset.mem_inter, restricted, Finset.mem_filter, Finset.mem_univ,
                true_and] at hq
              simp only [Finset.mem_filter, Finset.mem_range]
              constructor
              · intro hx
                have hxle : x ≤ N := (hq.1 x hx).1
                exact ⟨by omega, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)]⟩
              · rintro ⟨_, hx⟩
                rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hx0)] at hx
            rw [hiff q₁ (by simpa [restricted, distincts] using hq₁),
              hiff q₂ (by simpa [restricted, distincts] using hq₂), heq]
        apply Nat.Partition.ext
        rw [← Multiset.dedup_eq_self.mpr hq₁.2, ← Multiset.dedup_eq_self.mpr hq₂.2,
          ← Multiset.toFinset_val, ← Multiset.toFinset_val, htf]
      · intro s hs
        simp only [S, Finset.mem_filter, Finset.mem_powerset] at hs
        rcases hs with ⟨⟨hs_sub, hsp⟩, rfl⟩
        let parts : Multiset ℕ := (s.map (addRightEmbedding 1)).val
        have hnodup : parts.Nodup := (s.map (addRightEmbedding 1)).nodup
        have hpos : ∀ {x : ℕ}, x ∈ parts → 0 < x := by
          intro x hx
          rw [Finset.mem_val, Finset.mem_map] at hx
          obtain ⟨k, _, rfl⟩ := hx
          exact Nat.succ_pos k
        have hsum : parts.sum = ∑ k ∈ s, (k + 1) := by
          dsimp only [parts]
          rw [← Multiset.map_id (s.map (addRightEmbedding 1)).val]
          exact Finset.sum_map s (addRightEmbedding 1) id
        refine ⟨⟨parts, hpos, hsum⟩, ?_, ?_⟩
        · simp only [Finset.mem_inter, restricted, distincts, Finset.mem_filter, Finset.mem_univ,
            true_and]
          refine ⟨fun x hx ↦ ?_, hnodup⟩
          rw [Finset.mem_val, Finset.mem_map] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          exact ⟨Finset.mem_range.mp (hs_sub hk), hsp k hk⟩
        · ext k
          simp only [Finset.mem_filter, Finset.mem_range, parts, Finset.mem_val, Finset.mem_map,
            addRightEmbedding_apply]
          constructor
          · rintro ⟨_, k', hk', hkk'⟩
            have : k' = k := by omega
            subst this; exact hk'
          · intro hk
            exact ⟨Finset.mem_range.mp (hs_sub hk), k, hk, rfl⟩
    have hsum_range :
        (∑ s ∈ S, Q ^ (∑ k ∈ s, (k + 1))) =
          ∑ m ∈ Finset.range (M + 1), (cTrunc N m : 𝕜) * Q ^ m := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (M + 1))
        (f := fun s ↦ Q ^ (∑ k ∈ s, (k + 1))) (g := fun s ↦ ∑ k ∈ s, (k + 1))
        (fun s hs ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1))))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      trans ∑ _s ∈ S.filter (fun s ↦ ∑ k ∈ s, (k + 1) = m), Q ^ m
      · exact Finset.sum_congr rfl fun s hs ↦ congrArg (Q ^ ·) (Finset.mem_filter.mp hs).2
      · rw [Finset.sum_const, nsmul_eq_mul, hcard_fib m]
    have hvanish : ∀ m ∉ Finset.range (M + 1), (cTrunc N m : 𝕜) * Q ^ m = 0 := by
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have hc0 : cTrunc N m = 0 := by
        rw [hcard_fib m, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [Finset.mem_filter] at hs
        have hle : ∑ k ∈ s, (k + 1) ≤ M :=
          Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hs.1).1)
        omega
      rw [hc0, Nat.cast_zero, zero_mul]
    rw [hLHS, hsum_range, tsum_eq_sum hvanish]
  have hdom : Summable fun m : ℕ ↦ (Fintype.card m.Partition : ℝ) * ‖Q‖ ^ m := by
    have h := Combinatorics.summable_real_weightedPartitionCount_mul_pow
      Combinatorics.hasPolyWeightGrowth_const_one
      (by rwa [abs_of_nonneg (norm_nonneg Q)] : |‖Q‖| < 1)
    simpa only [Combinatorics.weightedPartitionCount_const_one] using h
  have htend :
      Tendsto (fun N : ℕ ↦ ∑' m : ℕ, (cTrunc N m : 𝕜) * Q ^ m) atTop
        (𝓝 (∑' m : ℕ, (#(restricted m p ∩ distincts m) : 𝕜) * Q ^ m)) := by
    refine tendsto_tsum_of_dominated_convergence hdom (fun m ↦ ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hN
      have hc : cTrunc N m = #(restricted m p ∩ distincts m) := by
        dsimp only [cTrunc]
        congr 2
        ext q
        simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨(le_of_mem_parts hx).trans hN, h x hx⟩⟩
      rw [hc]
    · intro N m
      rw [norm_mul, norm_pow]
      have hle : cTrunc N m ≤ Fintype.card m.Partition := by
        dsimp only [cTrunc]
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hleR : (cTrunc N m : ℝ) ≤ (Fintype.card m.Partition : ℝ) := by exact_mod_cast hle
      exact mul_le_mul_of_nonneg_right
        ((norm_natCast_le_natCast (𝕜 := 𝕜) (cTrunc N m)).trans hleR)
        (pow_nonneg (norm_nonneg Q) m)
  exact htend.congr fun N ↦ (hprod_eq N).symm

/-! ### Even-Power (`q ^ (2 * m)`) Analytic Generating Series on `‖q‖ < 1` -/

private lemma norm_pow_lt_one_pos {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma hasProd_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {r : 𝕜} (hr : ‖r‖ < 1) :
    HasProd (fun j : ℕ ↦ 1 - a * r ^ j) (TauCeti.qPochhammerInf a r) := by
  have hsum : Summable fun j : ℕ ↦ ‖-(a * r ^ j)‖ := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left ‖a‖
  have hm : Multipliable fun j : ℕ ↦ 1 - a * r ^ j := by
    simpa only [← sub_eq_add_neg] using multipliable_one_add_of_summable hsum
  rw [QSeries.qPochhammerInf_eq_tprod a hr]
  exact hm.hasProd

section EvenPowerSeries
variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Analytic Euler generating function for unrestricted partitions at `q ^ 2` (`HasSum` form). -/
theorem hasSum_card_partition_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (Fintype.card m.Partition : 𝕜) * q ^ (2 * m))
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have hq2 := norm_pow_lt_one_pos hq two_ne_zero
  have hp1 := Combinatorics.hasProd_weightedPartitionCount (𝕜 := 𝕜)
    Combinatorics.hasPolyWeightGrowth_const_one hq2
  have hp2 : HasProd (fun k : ℕ ↦ 1 - (q ^ 2) ^ (k + 1))
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
    rw [QSeries.qPochhammerInf_self_eq_tprod hq2]
    simpa only [mul_one] using (TauCeti.multipliable_one_sub_pow_mul hq2 (1 : 𝕜)).hasProd
  have hmul := hp1.mul hp2
  have hone : (fun k : ℕ ↦ ((1 - (q ^ 2) ^ (k + 1)) ^ 1)⁻¹ * (1 - (q ^ 2) ^ (k + 1))) =
      fun _ ↦ 1 := by
    funext k
    have hne : (1 : 𝕜) - (q ^ 2) ^ (k + 1) ≠ 0 := by
      intro h0
      have hlt := norm_pow_lt_one_pos hq2 (Nat.succ_ne_zero k)
      rw [← sub_eq_zero.mp h0, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [pow_one, inv_mul_cancel₀ hne]
  rw [hone] at hmul
  have heq1 : (∑' m : ℕ, (Combinatorics.weightedPartitionCount (fun _ ↦ 1) m : 𝕜) *
        (q ^ 2) ^ m) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) = 1 :=
    hmul.unique hasProd_one
  have heq : (∑' m : ℕ, (Fintype.card m.Partition : 𝕜) * q ^ (2 * m)) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    simp_rw [← Combinatorics.weightedPartitionCount_const_one, pow_mul]
    exact eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2) heq1
  have hsum : Summable (fun m : ℕ ↦ (Fintype.card m.Partition : 𝕜) * q ^ (2 * m)) := by
    simpa only [pow_mul] using
      summable_natCast_mul_pow_of_le_card_partition (𝕜 := 𝕜) (fun _ ↦ le_rfl) hq2
  rw [← heq]
  exact hsum.hasSum

/-- Analytic Euler generating function for unrestricted partitions at `q ^ 2` (`tsum` form). -/
theorem tsum_card_partition_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (Fintype.card m.Partition : 𝕜) * q ^ (2 * m)) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_card_partition_pow_two_mul hq).tsum_eq

/-- Analytic generating function for distinct-part partitions at `q ^ 2` (`HasSum` form). -/
theorem hasSum_card_distincts_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (#(distincts m) : 𝕜) * q ^ (2 * m))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) := by
  have hq2 := norm_pow_lt_one_pos hq two_ne_zero
  have hp1 := hasProd_tsum_card_restricted_inter_distincts (𝕜 := 𝕜) (fun _ ↦ True) hq2
  have hres : ∀ m : ℕ, restricted m (fun _ ↦ True) ∩ distincts m = distincts m := fun m ↦ by
    ext p; simp [restricted]
  simp_rw [hres, ite_true] at hp1
  have hp2 := hasProd_qPochhammerInf (-q ^ 2) hq2
  have hp2' : HasProd (fun k : ℕ ↦ 1 + (q ^ 2) ^ (k + 1))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2)) :=
    hp2.congr_fun fun k ↦ by rw [neg_mul, sub_neg_eq_add]; ring
  have heq : (∑' m : ℕ, (#(distincts m) : 𝕜) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) := by
    simpa only [pow_mul] using hp1.unique hp2'
  have hsum : Summable (fun m : ℕ ↦ (#(distincts m) : 𝕜) * q ^ (2 * m)) := by
    simpa only [pow_mul] using summable_natCast_mul_pow_of_le_card_partition
      (fun m ↦ by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)) hq2
  rw [← heq]
  exact hsum.hasSum

/-- Analytic generating function for distinct-part partitions at `q ^ 2` (`tsum` form). -/
theorem tsum_card_distincts_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (#(distincts m) : 𝕜) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) :=
  (hasSum_card_distincts_pow_two_mul hq).tsum_eq

/-- Analytic generating function for odd-part partitions at `q ^ 2` (`HasSum` form). -/
theorem hasSum_card_odds_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (#(odds m) : 𝕜) * q ^ (2 * m))
      (1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4)) := by
  have hq2 := norm_pow_lt_one_pos hq two_ne_zero
  have heuler := QCalculus.qPochhammerInf_neg_eq_inv_odd hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, ← one_div] at heuler
  rw [← heuler]
  exact (hasSum_card_distincts_pow_two_mul hq).congr_fun fun m ↦ by
    rw [card_odds_eq_card_distincts]

/-- Analytic generating function for odd-part partitions at `q ^ 2` (`tsum` form). -/
theorem tsum_card_odds_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (#(odds m) : 𝕜) * q ^ (2 * m)) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) :=
  (hasSum_card_odds_pow_two_mul hq).tsum_eq

/-- Analytic generating function for odd-distinct partitions at `q ^ 2` (`HasSum` form). -/
theorem hasSum_card_oddDistincts_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (#(oddDistincts m) : 𝕜) * q ^ (2 * m))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4)) := by
  have hq2 := norm_pow_lt_one_pos hq two_ne_zero
  have hq4 := norm_pow_lt_one_pos (k := 4) hq (by decide)
  have hp1 := hasProd_tsum_card_restricted_inter_distincts (𝕜 := 𝕜) (¬ Even ·) hq2
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b h ↦ by dsimp only at h; omega
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ ↦ 2 * j) →
      (if ¬ Even (k + 1) then 1 + (q ^ 2) ^ (k + 1) else 1) = 1 := by
    intro k hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact absurd ⟨j, rfl⟩ hk
    · have hev : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      simp [hev]
  have hp1' : HasProd (fun j : ℕ ↦ 1 + (q ^ 2) ^ (2 * j + 1))
      (∑' m : ℕ, (#(oddDistincts m) : 𝕜) * (q ^ 2) ^ m) := by
    have h := (hinj.hasProd_iff hsupp).mpr hp1
    refine h.congr_fun fun j ↦ ?_
    simp
  have hp2 := hasProd_qPochhammerInf (-q ^ 2) hq4
  have hp2' : HasProd (fun j : ℕ ↦ 1 + (q ^ 2) ^ (2 * j + 1))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4)) :=
    hp2.congr_fun fun j ↦ by rw [neg_mul, sub_neg_eq_add]; ring
  have heq : (∑' m : ℕ, (#(oddDistincts m) : 𝕜) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) := by
    simpa only [pow_mul] using hp1'.unique hp2'
  have hsum : Summable (fun m : ℕ ↦ (#(oddDistincts m) : 𝕜) * q ^ (2 * m)) := by
    simpa only [pow_mul] using summable_natCast_mul_pow_of_le_card_partition
      (fun m ↦ by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)) hq2
  rw [← heq]
  exact hsum.hasSum

/-- Analytic generating function for odd-distinct partitions at `q ^ 2` (`tsum` form). -/
theorem tsum_card_oddDistincts_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (#(oddDistincts m) : 𝕜) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 4) :=
  (hasSum_card_oddDistincts_pow_two_mul hq).tsum_eq

/-- Analytic generating function for distinct partitions into parts `≡ ±1 (mod 3)` at `q ^ 2`
(`HasSum` form). -/
theorem hasSum_card_modThreeDistincts_aux_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun m : ℕ ↦
        (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : 𝕜) * q ^ (2 * m))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6)) := by
  have hq2 := norm_pow_lt_one_pos hq two_ne_zero
  have hq6 := norm_pow_lt_one_pos (k := 6) hq (by decide)
  have hp1 := hasProd_tsum_card_restricted_inter_distincts (𝕜 := 𝕜)
    (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) hq2
  have hp_blk := hp1.prod_fin_mul_add_nat 3
  have hp_blk' : HasProd
      (fun j : ℕ ↦ (1 + (q ^ 2) ^ (3 * j + 1)) * (1 + (q ^ 2) ^ (3 * j + 2)))
      (∑' m : ℕ, (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : 𝕜) *
        (q ^ 2) ^ m) := by
    refine hp_blk.congr_fun fun j ↦ ?_
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, mul_comm j 3]
    have hm0 : (3 * j + 1) % 3 = 1 := by omega
    have hm1 : (3 * j + 1 + 1) % 3 = 2 := by omega
    have hm2 : (3 * j + 2 + 1) % 3 = 0 := by omega
    simp [hm0, hm1, hm2]
  have hp2_1 : HasProd (fun j : ℕ ↦ 1 + (q ^ 2) ^ (3 * j + 1))
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6)) :=
    (hasProd_qPochhammerInf (-q ^ 2) hq6).congr_fun fun j ↦ by
      rw [neg_mul, sub_neg_eq_add]; ring
  have hp2_2 : HasProd (fun j : ℕ ↦ 1 + (q ^ 2) ^ (3 * j + 2))
      (TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6)) :=
    (hasProd_qPochhammerInf (-q ^ 4) hq6).congr_fun fun j ↦ by
      rw [neg_mul, sub_neg_eq_add]; ring
  have heq :
      (∑' m : ℕ, (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : 𝕜) *
          q ^ (2 * m)) =
        TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) := by
    simpa only [pow_mul] using hp_blk'.unique (hp2_1.mul hp2_2)
  have hsum : Summable (fun m : ℕ ↦
      (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : 𝕜) * q ^ (2 * m)) := by
    simpa only [pow_mul] using summable_natCast_mul_pow_of_le_card_partition
      (fun m ↦ by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)) hq2
  rw [← heq]
  exact hsum.hasSum

/-- Analytic generating function for distinct partitions into parts `≡ ±1 (mod 3)` at `q ^ 2`
(`tsum` form). -/
theorem tsum_card_modThreeDistincts_aux_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ,
        (#(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) : 𝕜) * q ^ (2 * m)) =
      TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) :=
  (hasSum_card_modThreeDistincts_aux_pow_two_mul hq).tsum_eq

/-- Analytic generating function for partitions into parts `≡ ±1 (mod 6)` at `q ^ 2`
(`HasSum` form). -/
theorem hasSum_card_modSixOneOrFive_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ (#(modSixOneOrFive m) : 𝕜) * q ^ (2 * m))
      (1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) *
        TauCeti.qPochhammerInf (q ^ 10) (q ^ 12))) := by
  have hq2 := norm_pow_lt_one_pos hq two_ne_zero
  have hq4 := norm_pow_lt_one_pos (k := 4) hq (by decide)
  have hq6 := norm_pow_lt_one_pos (k := 6) hq (by decide)
  have hq10 := norm_pow_lt_one_pos (k := 10) hq (by decide)
  have hq12 := norm_pow_lt_one_pos (k := 12) hq (by decide)
  have hcube1 := QCalculus.qPochhammerInf_eq_mul_cube (-q ^ 2) hq2
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring, show -q ^ 2 * q ^ 2 = -q ^ 4 by ring,
    show -q ^ 2 * (q ^ 2) ^ 2 = -q ^ 6 by ring] at hcube1
  have hcube2 := QCalculus.qPochhammerInf_eq_mul_cube (q ^ 2) hq4
  rw [show (q ^ 4) ^ 3 = q ^ 12 by ring, show q ^ 2 * q ^ 4 = q ^ 6 by ring,
    show q ^ 2 * (q ^ 4) ^ 2 = q ^ 10 by ring] at hcube2
  have he1 := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at he1
  have he3 := QCalculus.qPochhammerInf_neg_mul_odd_eq_one hq6
  rw [show (q ^ 6) ^ 2 = q ^ 12 by ring] at he3
  have hmul :
      (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6)) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) = 1 :=
    calc (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6)) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 12))
        = (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6)) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) *
            (TauCeti.qPochhammerInf (-q ^ 6) (q ^ 6) *
              TauCeti.qPochhammerInf (q ^ 6) (q ^ 12)) := by
          rw [he3, mul_one]
      _ = (TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) *
            TauCeti.qPochhammerInf (-q ^ 6) (q ^ 6)) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) * TauCeti.qPochhammerInf (q ^ 6) (q ^ 12) *
            TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) := by ring
      _ = TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 4) := by
          rw [← hcube1, ← hcube2]
      _ = 1 := he1
  have hden :
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 12) ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq12 hq2)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq12 hq10)
  have heq := eq_div_of_mul_eq hden hmul
  rw [← heq]
  exact (hasSum_card_modThreeDistincts_aux_pow_two_mul hq).congr_fun fun m ↦ by
    rw [card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive]

/-- Analytic generating function for partitions into parts `≡ ±1 (mod 6)` at `q ^ 2`
(`tsum` form). -/
theorem tsum_card_modSixOneOrFive_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (#(modSixOneOrFive m) : 𝕜) * q ^ (2 * m)) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 12) * TauCeti.qPochhammerInf (q ^ 10) (q ^ 12)) :=
  (hasSum_card_modSixOneOrFive_pow_two_mul hq).tsum_eq

end EvenPowerSeries

/-! ### Geometric Subtraction Series on `‖q‖ < 1` -/

private lemma one_sub_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k : ℕ} (hk : k ≠ 0) : (1 : 𝕜) - q ^ k ≠ 0 := by
  intro h
  have hlt := norm_pow_lt_one_pos hq hk
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma hasSum_ite_mod_eq_pow_two_mul {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {d r : ℕ} (hr : r < d) :
    HasSum (fun m : ℕ ↦ if m % d = r then q ^ (2 * m) else 0)
      (q ^ (2 * r) / (1 - q ^ (2 * d))) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hr
  have hqd := norm_pow_lt_one_pos hq (mul_ne_zero two_ne_zero hd.ne')
  have hgeom : HasSum (fun k : ℕ ↦ q ^ (2 * r) * (q ^ (2 * d)) ^ k)
      (q ^ (2 * r) / (1 - q ^ (2 * d))) := by
    have h := (hasSum_geometric_of_norm_lt_one hqd).mul_left (q ^ (2 * r))
    simpa only [Ring.inverse_eq_inv', ← div_eq_mul_inv] using h
  have hinj : Function.Injective (fun k : ℕ ↦ d * k + r) := fun a b h ↦ by
    dsimp only at h
    exact Nat.mul_left_cancel hd (by omega)
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ d * k + r) →
      (if m % d = r then q ^ (2 * m) else 0) = 0 := by
    intro m hm
    split_ifs with hmod
    · exfalso
      apply hm
      refine ⟨m / d, ?_⟩
      dsimp only
      rw [← hmod, Nat.div_add_mod]
    · rfl
  refine (hinj.hasSum_iff hsupp).mp (hgeom.congr_fun fun k ↦ ?_)
  have hmod : (d * k + r) % d = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [Function.comp_apply, hmod, ↓reduceIte]
  rw [← pow_mul, ← pow_add]; congr 1; ring

section GeometricSeries
variable {𝕜 : Type*} [NormedField 𝕜]

/-- Geometric series `∑ q ^ (2 * m) = 1 / (1 - q ^ 2)` for `‖q‖ < 1` (`HasSum` form). -/
theorem hasSum_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ q ^ (2 * m)) (1 / (1 - q ^ 2)) := by
  simpa only [Nat.mod_one, ↓reduceIte, mul_zero, pow_zero, mul_one] using
    hasSum_ite_mod_eq_pow_two_mul hq (d := 1) (r := 0) Nat.zero_lt_one

/-- Geometric series `∑ q ^ (2 * m) = 1 / (1 - q ^ 2)` for `‖q‖ < 1` (`tsum` form). -/
theorem tsum_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, q ^ (2 * m)) = 1 / (1 - q ^ 2) :=
  (hasSum_pow_two_mul hq).tsum_eq

/-- Odd-index plus zero geometric series for `‖q‖ < 1` (`HasSum` form). -/
theorem hasSum_ite_zero_or_odd_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ if m = 0 ∨ Odd m then q ^ (2 * m) else 0)
      (1 + q ^ 2 / (1 - q ^ 4)) := by
  have h0 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : 𝕜) else 0) 1 := hasSum_ite_eq 0 1
  have h1 := hasSum_ite_mod_eq_pow_two_mul hq (d := 2) (r := 1) (by decide)
  rw [mul_one, show 2 * 2 = 4 by norm_num] at h1
  refine (h0.add h1).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [Nat.odd_iff]
    split_ifs <;> simp_all

/-- Odd-index plus zero geometric series for `‖q‖ < 1` (`tsum` form). -/
theorem tsum_ite_zero_or_odd_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, if m = 0 ∨ Odd m then q ^ (2 * m) else 0) = 1 + q ^ 2 / (1 - q ^ 4) :=
  (hasSum_ite_zero_or_odd_pow_two_mul hq).tsum_eq

/-- Non-multiple-of-3 plus zero geometric series for `‖q‖ < 1` (`HasSum` form). -/
theorem hasSum_ite_zero_or_not_dvd_three_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ if m = 0 ∨ ¬ 3 ∣ m then q ^ (2 * m) else 0)
      (1 + q ^ 2 / (1 - q ^ 2) - q ^ 6 / (1 - q ^ 6)) := by
  have h0 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : 𝕜) else 0) 1 := hasSum_ite_eq 0 1
  have h1 := hasSum_ite_mod_eq_pow_two_mul hq (d := 3) (r := 1) (by decide)
  have h2 := hasSum_ite_mod_eq_pow_two_mul hq (d := 3) (r := 2) (by decide)
  have hne2 : (1 : 𝕜) - q ^ 2 ≠ 0 := one_sub_pow_ne_zero hq two_ne_zero
  have hne6 : (1 : 𝕜) - q ^ 6 ≠ 0 := one_sub_pow_ne_zero hq (by decide)
  have hval : 1 + q ^ 2 / (1 - q ^ 6) + q ^ 4 / (1 - q ^ 6) =
      1 + q ^ 2 / (1 - q ^ 2) - q ^ 6 / (1 - q ^ 6) := by
    field_simp [hne2, hne6]
    ring
  rw [← hval]
  refine ((h0.add h1).add h2).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [Nat.dvd_iff_mod_eq_zero]
    have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm3 with h | h | h <;> simp [hm, h]

/-- Non-multiple-of-3 plus zero geometric series for `‖q‖ < 1` (`tsum` form). -/
theorem tsum_ite_zero_or_not_dvd_three_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, if m = 0 ∨ ¬ 3 ∣ m then q ^ (2 * m) else 0) =
      1 + q ^ 2 / (1 - q ^ 2) - q ^ 6 / (1 - q ^ 6) :=
  (hasSum_ite_zero_or_not_dvd_three_pow_two_mul hq).tsum_eq

/-- Mod-6 (`≡ ±1 (mod 6)`) plus zero geometric series for `‖q‖ < 1` (`HasSum` form). -/
theorem hasSum_ite_zero_or_modSix_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ if m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5 then q ^ (2 * m) else 0)
      (1 + (q ^ 2 + q ^ 10) / (1 - q ^ 12)) := by
  have h0 : HasSum (fun m : ℕ ↦ if m = 0 then (1 : 𝕜) else 0) 1 := hasSum_ite_eq 0 1
  have h1 := hasSum_ite_mod_eq_pow_two_mul hq (d := 6) (r := 1) (by decide)
  have h5 := hasSum_ite_mod_eq_pow_two_mul hq (d := 6) (r := 5) (by decide)
  have hval : 1 + (q ^ 2 / (1 - q ^ 12) + q ^ 10 / (1 - q ^ 12)) =
      1 + (q ^ 2 + q ^ 10) / (1 - q ^ 12) := by rw [← add_div]
  rw [← hval]
  refine (h0.add (h1.add h5)).congr_fun fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm6 : m % 6 = 1 ∨ m % 6 = 5 ∨ (m % 6 ≠ 1 ∧ m % 6 ≠ 5) := by omega
    rcases hm6 with h | h | ⟨h', h''⟩
    · simp [hm, h]
    · simp [hm, h]
    · simp [hm, h', h'']

/-- Mod-6 (`≡ ±1 (mod 6)`) plus zero geometric series for `‖q‖ < 1` (`tsum` form). -/
theorem tsum_ite_zero_or_modSix_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, if m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5 then q ^ (2 * m) else 0) =
      1 + (q ^ 2 + q ^ 10) / (1 - q ^ 12) :=
  (hasSum_ite_zero_or_modSix_pow_two_mul hq).tsum_eq

end GeometricSeries

end Papers.arxiv_2506_11447
