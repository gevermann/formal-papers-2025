module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_16580.AnalyticH

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convolution Identity and Asymptotic Disproofs for Block-Separated Overpartitions

Formalizes the remainder of Section 10 (`\label{sec:Asymptotics}`, `main.tex:1463-1516`) of
El-Mehdi Mehiri, "Block-Separated Overpartitions: Fibonacci Structure and Euler Factorization"
(`arXiv:2511.16580v2`).

## Main results

- **Positivity and non-vacuity**: `card_partition_pos`, `blockSeparatedCount_pos`,
  `asymptotics_nonvacuity_witness`.
- **Convolution identity (`main.tex:1463`)**: `blockSeparatedCount_eq_sum_HSeries_mul_partition`,
  `blockSeparatedCount_eq_sum_HSeries_mul_partition_real`.
- **Divergence of `b(n) / p(n)` and disproof of Theorem 4 (first form, `main.tex:1474-1478`)**:
  `not_exists_le_mul_card_partition`, `tendsto_blockSeparatedCount_div_card_partition_atTop`,
  `not_exists_tendsto_blockSeparatedCount_div_card_partition`,
  `not_exists_isEquivalent_mul_card_partition`.
- **Log-generating-function lower bound and disproof of Corollary 2 (`main.tex:1508-1516`) and
  Theorem 4 (second form, `main.tex:1479-1485`)**: `log_blockSeparatedEvalReal_ge`,
  `eventually_lt_mul_log_blockSeparatedEvalReal_exp`,
  `not_eventually_log_blockSeparatedCount_le_mul_sqrt`, `pi_mul_sqrt_two_div_three_lt`,
  `frequently_two_point_six_mul_sqrt_lt_log_blockSeparatedCount`,
  `not_tendsto_log_blockSeparatedCount_div_pi_sqrt`, `not_isEquivalent_log_blockSeparatedCount`,
  `not_exists_isEquivalent_hardyRamanujan`, `not_exists_tendsto_div_hardyRamanujan`.

## Source correspondence

Corresponds to Section 10 of `main.tex`
(`arXiv:2511.16580v2`): establishes the convolution identity `b(n) = \sum_{k=0}^n h(k) p(n - k)`
(`main.tex:1463`) and formally refutes Theorem 4 (`main.tex:1474-1485`) and Corollary 2
(`main.tex:1508-1516`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_16580

open Asymptotics Filter PowerSeries
open scoped Finset PowerSeries Topology

/-! ### 1. Positivity and Non-Vacuity -/

private def allOnesPartition (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := fun hi ↦ by have h := Multiset.eq_of_mem_replicate hi; omega
  parts_sum := by simp

/-- Every natural number `n` has at least one integer partition: `0 < p(n)`. -/
theorem card_partition_pos (n : ℕ) : 0 < Fintype.card (Nat.Partition n) :=
  Fintype.card_pos_iff.mpr ⟨allOnesPartition n⟩

/-- Every natural number `n` has at least one block-separated overpartition: `0 < b(n)`. -/
theorem blockSeparatedCount_pos (n : ℕ) : 0 < blockSeparatedCount n :=
  lt_of_lt_of_le (card_partition_pos n) (card_partition_le_blockSeparatedCount n)

private theorem two_le_blockSeparatedCount {n : ℕ} (hn : 1 ≤ n) : 2 ≤ blockSeparatedCount n := by
  rw [blockSeparatedCount_eq_sum_fib]
  have hle := Finset.single_le_sum (f := fun p : Nat.Partition n ↦
    Nat.fib (p.parts.toFinset.card + 2)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ (allOnesPartition n))
  have hfin : (allOnesPartition n).parts.toFinset = {1} := by
    ext x
    simp only [allOnesPartition, Multiset.mem_toFinset, Multiset.mem_replicate,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hfib : Nat.fib (1 + 2) = 2 := by decide
  rwa [hfin, Finset.card_singleton, hfib] at hle

/-- Joint non-vacuity witness for the asymptotic statements of Section 10: `p(n) > 0` and
`b(n) > 0` for all `n`, and both `log b(n) > 0` and `π √(2n/3) > 0` for all `n ≥ 1`. -/
theorem asymptotics_nonvacuity_witness :
    (∀ n : ℕ, 0 < Fintype.card (Nat.Partition n) ∧ 0 < blockSeparatedCount n) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 < Real.log (blockSeparatedCount n : ℝ) ∧ 0 < Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  refine ⟨fun n ↦ ⟨card_partition_pos n, blockSeparatedCount_pos n⟩, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have h2 : (2 : ℝ) ≤ (blockSeparatedCount n : ℝ) := by
      exact_mod_cast two_le_blockSeparatedCount hn
    exact Real.log_pos (by linarith)
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))

/-! ### 2. Convolution Identity (`main.tex:1463`) -/

/-- **Convolution identity (`main.tex:1463`, over `ℤ`)**:
`b(n) = \sum_{k=0}^n h(k) p(n - k)` where `h(k) = [q^k] H(q)`. -/
theorem blockSeparatedCount_eq_sum_HSeries_mul_partition (n : ℕ) :
    (blockSeparatedCount n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        (HSeries ℤ).coeff k * (Fintype.card (Nat.Partition (n - k)) : ℤ) := by
  have hser : blockSeparatedSeries ℤ = HSeries ℤ * Nat.Partition.partitionSeries ℤ := by
    rw [HSeries_def, mul_comm, blockSeparatedSeries_eq_partitionSeries_mul_normalizedLimit]
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [coeff_blockSeparatedSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k m ↦ (HSeries ℤ).coeff k * (Nat.Partition.partitionSeries ℤ).coeff m)] at hcoeff
  simpa only [Nat.Partition.coeff_partitionSeries] using hcoeff

/-- **Convolution identity (`main.tex:1463`, over `ℝ`)**:
`b(n) = \sum_{k=0}^n h(k) p(n - k)` in `ℝ`. -/
theorem blockSeparatedCount_eq_sum_HSeries_mul_partition_real (n : ℕ) :
    (blockSeparatedCount n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        ((HSeries ℤ).coeff k : ℝ) * (Fintype.card (Nat.Partition (n - k)) : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (blockSeparatedCount_eq_sum_HSeries_mul_partition n)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h

/-! ### 3. Divergence of `b(n) / p(n)` and Disproof of Theorem 4 (First Form) -/

private theorem not_isEquivalent_zero_blockSeparatedCount :
    ¬ (fun n : ℕ ↦ (blockSeparatedCount n : ℝ)) ~[atTop] (fun _ : ℕ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨n, hn⟩ := (h.bound zero_lt_one).exists
  have h0 : blockSeparatedCount n = 0 := by simpa using hn
  exact (blockSeparatedCount_pos n).ne' h0

/-- No real constant `C` satisfies `b(n) ≤ C · p(n)` for all `n`. -/
theorem not_exists_le_mul_card_partition :
    ¬ ∃ C : ℝ, ∀ n : ℕ, (blockSeparatedCount n : ℝ) ≤ C * (Fintype.card (Nat.Partition n) : ℝ) := by
  rintro ⟨C, hC⟩
  have hle : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), HReal q ≤ C := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    have hF : blockSeparatedEvalReal q ≤ C * partitionEvalReal q := by
      rw [blockSeparatedEvalReal_def, partitionEvalReal_def, ← tsum_mul_left]
      refine (summable_blockSeparatedEvalReal hq.1.le hq.2).tsum_le_tsum (fun n ↦ ?_)
        ((summable_partitionEvalReal hq.1.le hq.2).mul_left C)
      have := mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hq.1.le n)
      linarith
    calc HReal q
        = eulerProductReal q * blockSeparatedEvalReal q :=
          HReal_eq_eulerProductReal_mul_blockSeparatedEvalReal hq.1.le hq.2
      _ ≤ eulerProductReal q * (C * partitionEvalReal q) :=
          mul_le_mul_of_nonneg_left hF (eulerProductReal_pos hq.1.le hq.2).le
      _ = C * (eulerProductReal q * partitionEvalReal q) := by ring
      _ = C := by rw [eulerProductReal_mul_partitionEvalReal hq.1.le hq.2, mul_one]
  have hfalse : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), False := by
    filter_upwards [hle, (tendsto_atTop.mp tendsto_HReal_atTop) (C + 1)] with q h1 h2
    linarith
  exact (nhdsWithin_Iio_neBot (le_refl (1 : ℝ))).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)

private theorem count_parts_le {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    p.parts.count d ≤ n := by
  by_cases hd : d ∈ p.parts
  · have hdpos : 1 ≤ d := Nat.succ_le_of_lt (p.parts_pos hd)
    have hrep : Multiset.replicate (p.parts.count d) d ≤ p.parts := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.count_replicate]
      split_ifs with h
      · subst h; exact le_rfl
      · exact Nat.zero_le _
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hrep
    have hsum : (Multiset.replicate (p.parts.count d) d).sum ≤ p.parts.sum := by
      conv_rhs => rw [ht]
      rw [Multiset.sum_add]
      exact Nat.le_add_right _ _
    rw [Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    exact le_trans (Nat.le_mul_of_pos_right _ hdpos) hsum
  · rw [Multiset.count_eq_zero_of_notMem hd]
    exact Nat.zero_le _

private theorem card_fewDistinctParts_le (n K : ℕ) :
    Fintype.card {p : Nat.Partition n // p.parts.toFinset.card < K} ≤ (n + 1) ^ (2 * K) := by
  let enc : {p : Nat.Partition n // p.parts.toFinset.card < K} →
      (Fin K → Fin (n + 1) × Fin (n + 1)) := fun p i ↦
    if hi : i.1 < (distinctPartsList p.1).length then
      let d := (distinctPartsList p.1)[i.1]
      have hd_mem : d ∈ p.1.parts := mem_distinctPartsList.mp (List.getElem_mem hi)
      (⟨d, Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts hd_mem)⟩,
        ⟨p.1.parts.count d, Nat.lt_succ_of_le (count_parts_le p.1 d)⟩)
    else (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩)
  have hlen_le : ∀ p q : {p : Nat.Partition n // p.parts.toFinset.card < K},
      enc p = enc q → (distinctPartsList p.1).length ≤ (distinctPartsList q.1).length := by
    intro p q hpq
    by_contra hgt
    have hlt : (distinctPartsList q.1).length < (distinctPartsList p.1).length := not_le.mp hgt
    have hltK : (distinctPartsList q.1).length < K := by rw [length_distinctPartsList]; exact q.2
    have hval := congrArg (fun f ↦ (f ⟨(distinctPartsList q.1).length, hltK⟩).1.1) hpq
    have hpos : 0 < (distinctPartsList p.1)[(distinctPartsList q.1).length] :=
      p.1.parts_pos (mem_distinctPartsList.mp (List.getElem_mem hlt))
    dsimp only [enc] at hval
    split_ifs at hval
    · omega
    · change (distinctPartsList p.1)[(distinctPartsList q.1).length] = 0 at hval; omega
  have hinj : Function.Injective enc := by
    intro p q hpq
    have hlen : (distinctPartsList p.1).length = (distinctPartsList q.1).length :=
      le_antisymm (hlen_le p q hpq) (hlen_le q p hpq.symm)
    have hlist : distinctPartsList p.1 = distinctPartsList q.1 := by
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      have hiK : i < K := hi₁.trans (by rw [length_distinctPartsList]; exact p.2)
      have hval := congrArg (fun f ↦ (f ⟨i, hiK⟩).1.1) hpq
      dsimp only [enc] at hval
      split_ifs at hval
      exact hval
    have hcount : ∀ d ∈ distinctPartsList p.1, p.1.parts.count d = q.1.parts.count d := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hiK : i < K := hi.trans (by rw [length_distinctPartsList]; exact p.2)
      have hi₂ : i < (distinctPartsList q.1).length := hlen ▸ hi
      have hval := congrArg (fun f ↦ (f ⟨i, hiK⟩).2.1) hpq
      have hget : (distinctPartsList p.1)[i] = (distinctPartsList q.1)[i] := by simp [hlist]
      dsimp only [enc] at hval
      split_ifs at hval
      simpa only [hget] using hval
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [parts_eq_sum_distinctPartsList p.1, parts_eq_sum_distinctPartsList q.1, ← hlist]
    congr 1
    exact List.map_congr_left fun d hd ↦ by rw [hcount d hd]
  calc Fintype.card {p : Nat.Partition n // p.parts.toFinset.card < K}
      ≤ Fintype.card (Fin K → Fin (n + 1) × Fin (n + 1)) := Fintype.card_le_of_injective enc hinj
    _ = ((n + 1) * (n + 1)) ^ K := by simp [Fintype.card_prod]
    _ = (n + 1) ^ (2 * K) := by rw [← sq, ← pow_mul]

private theorem pow_le_card_partition (n D : ℕ) :
    (n / (D * (D + 1)) + 1) ^ D ≤ Fintype.card (Nat.Partition n) := by
  let B : ℕ := n / (D * (D + 1))
  let s : (Fin D → Fin (B + 1)) → ℕ := fun m ↦ ∑ j : Fin D, (j.1 + 2) * (m j).1
  have hs_le : ∀ m : Fin D → Fin (B + 1), s m ≤ n := fun m ↦ by
    calc s m
        ≤ ∑ _j : Fin D, (D + 1) * B :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul (by omega) (Nat.le_of_lt_succ (m j).2)
      _ = D * (D + 1) * (n / (D * (D + 1))) := by simp [B]; ring
      _ ≤ n := Nat.mul_div_le n (D * (D + 1))
  let mkPart : (Fin D → Fin (B + 1)) → Nat.Partition n := fun m ↦
    { parts := Multiset.replicate (n - s m) 1 +
        ∑ j : Fin D, Multiset.replicate (m j).1 (j.1 + 2)
      parts_pos := fun hmem ↦ by
        rcases Multiset.mem_add.mp hmem with h1 | h2
        · have := Multiset.eq_of_mem_replicate h1; omega
        · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp h2
          have := Multiset.eq_of_mem_replicate hj; omega
      parts_sum := by
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_sum]
        have hsum : (∑ j : Fin D, (Multiset.replicate (m j).1 (j.1 + 2)).sum) = s m :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
        rw [hsum]
        exact Nat.sub_add_cancel (hs_le m) }
  have hinj : Function.Injective mkPart := by
    intro m₁ m₂ hm
    funext j₀
    apply Fin.ext
    have hcnt := congrArg (fun p : Nat.Partition n ↦ p.parts.count (j₀.1 + 2)) hm
    have hcount_eq : ∀ m : Fin D → Fin (B + 1),
        (mkPart m).parts.count (j₀.1 + 2) = (m j₀).1 := fun m ↦ by
      change (Multiset.replicate (n - s m) 1 +
        ∑ j : Fin D, Multiset.replicate (m j).1 (j.1 + 2)).count (j₀.1 + 2) = (m j₀).1
      rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right_iff.mpr (by omega),
        zero_add, Multiset.count_sum', Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        rw [Multiset.count_replicate,
          ite_eq_right_iff.mpr fun heq ↦ False.elim (hj (Fin.ext (by omega)))]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rwa [hcount_eq m₁, hcount_eq m₂] at hcnt
  calc (B + 1) ^ D
      = Fintype.card (Fin D → Fin (B + 1)) := by simp
    _ ≤ Fintype.card (Nat.Partition n) := Fintype.card_le_of_injective mkPart hinj

private theorem self_le_fib_add_two (k : ℕ) : k ≤ Nat.fib (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 1) + 2 from rfl, Nat.fib_add_two,
      show k + 1 + 1 = k + 2 from rfl]
    have hpos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
    omega

/-- Divergence `b(n) / p(n) → +∞` as `n → ∞`, showing that block-separated overpartitions grow
strictly faster than any constant multiple of ordinary partitions. -/
theorem tendsto_blockSeparatedCount_div_card_partition_atTop :
    Tendsto (fun n : ℕ ↦ (blockSeparatedCount n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
      atTop atTop := by
  classical
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨K, hKM⟩ := exists_nat_ge (2 * M)
  let D : ℕ := 2 * K + 1
  let C : ℕ := D * (D + 1)
  have hCpos : 0 < C := by positivity
  refine Filter.eventually_atTop.mpr ⟨2 * C ^ (2 * K + 1), fun n hn ↦ ?_⟩
  have hdiv_ge : 2 * C ^ (2 * K) ≤ n / C + 1 := by
    have h1 : 2 * C ^ (2 * K) ≤ n / C := by
      rw [Nat.le_div_iff_mul_le hCpos]
      calc 2 * C ^ (2 * K) * C = 2 * C ^ (2 * K + 1) := by rw [pow_succ]; ring
        _ ≤ n := hn
    omega
  have hn_le : n + 1 ≤ C * (n / C + 1) := by
    have hmod := Nat.mod_lt n hCpos
    have hdiv := Nat.div_add_mod n C
    nlinarith
  have hpow : 2 * (n + 1) ^ (2 * K) ≤ (n / C + 1) ^ D := by
    calc 2 * (n + 1) ^ (2 * K)
        ≤ 2 * (C * (n / C + 1)) ^ (2 * K) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_le _)
      _ = 2 * C ^ (2 * K) * (n / C + 1) ^ (2 * K) := by rw [mul_pow]; ring
      _ ≤ (n / C + 1) * (n / C + 1) ^ (2 * K) := Nat.mul_le_mul_right _ hdiv_ge
      _ = (n / C + 1) ^ D := by rw [pow_succ']
  have hsmall : 2 * Fintype.card {p : Nat.Partition n // p.parts.toFinset.card < K} ≤
      Fintype.card (Nat.Partition n) :=
    (Nat.mul_le_mul_left 2 (card_fewDistinctParts_le n K)).trans
      (hpow.trans (pow_le_card_partition n D))
  let large : Finset (Nat.Partition n) :=
    Finset.univ.filter fun p : Nat.Partition n ↦ K ≤ p.parts.toFinset.card
  let small : Finset (Nat.Partition n) :=
    Finset.univ.filter fun p : Nat.Partition n ↦ p.parts.toFinset.card < K
  have hpart_split : large.card + small.card = Fintype.card (Nat.Partition n) := by
    have hunion : large ∪ small = Finset.univ := by
      ext p
      simp only [large, small, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt K p.parts.toFinset.card
    have hdisj : Disjoint large small :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsmall_eq : small.card =
      Fintype.card {p : Nat.Partition n // p.parts.toFinset.card < K} := by
    rw [Fintype.card_subtype]
  have hlarge : Fintype.card (Nat.Partition n) ≤ 2 * large.card := by omega
  have hb_ge : large.card * K ≤ blockSeparatedCount n := by
    rw [blockSeparatedCount_eq_sum_fib]
    calc large.card * K
        = ∑ _p ∈ large, K := by simp
      _ ≤ ∑ p ∈ large, Nat.fib (p.parts.toFinset.card + 2) :=
          Finset.sum_le_sum fun p hp ↦
            (self_le_fib_add_two K).trans
              (Nat.fib_mono (by have := (Finset.mem_filter.mp hp).2; omega))
      _ ≤ ∑ p : Nat.Partition n, Nat.fib (p.parts.toFinset.card + 2) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have h2b : Fintype.card (Nat.Partition n) * K ≤ 2 * blockSeparatedCount n :=
    (Nat.mul_le_mul_right K hlarge).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hb_ge)
  have hp_pos : (0 : ℝ) < (Fintype.card (Nat.Partition n) : ℝ) := by
    exact_mod_cast card_partition_pos n
  have h2bR : (Fintype.card (Nat.Partition n) : ℝ) * (K : ℝ) ≤
      2 * (blockSeparatedCount n : ℝ) := by exact_mod_cast h2b
  rw [le_div_iff₀ hp_pos]
  nlinarith

/-- **Formal disproof of Theorem 4 (first form, ratio limit, `main.tex:1474-1478`)**:
`b(n) / p(n)` does not converge to any finite real constant `C`. -/
theorem not_exists_tendsto_blockSeparatedCount_div_card_partition :
    ¬ ∃ C : ℝ, Tendsto
      (fun n : ℕ ↦ (blockSeparatedCount n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
      atTop (nhds C) := by
  rintro ⟨C, hC⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    tendsto_blockSeparatedCount_div_card_partition_atTop C hC

/-- **Formal disproof of Theorem 4 (first form, asymptotic equivalence, `main.tex:1474-1478`)**:
there is no real constant `C` such that `b(n) ~ C · p(n)` as `n → ∞`. -/
theorem not_exists_isEquivalent_mul_card_partition :
    ¬ ∃ C : ℝ, (fun n : ℕ ↦ (blockSeparatedCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C * (Fintype.card (Nat.Partition n) : ℝ)) := by
  rintro ⟨C, hC⟩
  by_cases hC0 : C = 0
  · subst hC0
    exact not_isEquivalent_zero_blockSeparatedCount (by simpa using hC)
  · have hne : ∀ᶠ n : ℕ in atTop, C * (Fintype.card (Nat.Partition n) : ℝ) ≠ 0 :=
      Eventually.of_forall fun n ↦
        mul_ne_zero hC0 (by exact_mod_cast (card_partition_pos n).ne')
    have hmul : Tendsto (fun n : ℕ ↦
        C * ((blockSeparatedCount n : ℝ) / (C * (Fintype.card (Nat.Partition n) : ℝ))))
        atTop (nhds (C * 1)) :=
      ((isEquivalent_iff_tendsto_one hne).mp hC).const_mul C
    rw [mul_one] at hmul
    have hcongr : (fun n : ℕ ↦
        C * ((blockSeparatedCount n : ℝ) / (C * (Fintype.card (Nat.Partition n) : ℝ)))) =
        fun n : ℕ ↦ (blockSeparatedCount n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ) := by
      ext n; field_simp [hC0]
    rw [hcongr] at hmul
    exact not_exists_tendsto_blockSeparatedCount_div_card_partition ⟨C, hmul⟩

/-! ### 4. Log-Generating-Function Bound and Disproof of Corollary 2 and Theorem 4 (Second Form) -/

private theorem poly4_le_neg_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 ≤ -Real.log (1 - x) := by
  let f : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - (t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (1 / (1 - t) - (1 + t + t ^ 2 + t ^ 3)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) (1 / (1 - t)) t := by
      convert (hsub.log h1t).neg using 1
      ring
    have hpoly : HasDerivAt (fun u : ℝ ↦ u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4)
        (1 + t + t ^ 2 + t ^ 3) t := by
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
      have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (t ^ 3) t := by
        convert ((hasDerivAt_pow 4 t).div_const 4) using 1; ring
      exact (((hasDerivAt_id t).add h2).add h3).add h4
    exact hlog.sub hpoly
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
    rw [(hderiv t ht_mem).deriv]
    have h1t : 0 < 1 - t := by linarith [ht_mem.2]
    have heq : 1 / (1 - t) - (1 + t + t ^ 2 + t ^ 3) = t ^ 4 / (1 - t) := by
      field_simp [h1t.ne']; ring
    rw [heq]
    positivity
  have h0x : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0x hf0
  linarith

private theorem half_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hexp : 1 / (1 + u) ≤ Real.exp (-u / (1 + u)) := by
    have h := Real.add_one_le_exp (-u / (1 + u))
    have heq : -u / (1 + u) + 1 = 1 / (1 + u) := by field_simp [h1u.ne']; ring
    linarith
  have hlog := Real.log_le_log (by positivity) hexp
  rw [Real.log_exp, Real.log_div one_ne_zero h1u.ne', Real.log_one, zero_sub, neg_div] at hlog
  have hdiv : u / 2 ≤ u / (1 + u) := by rw [div_le_div_iff₀ two_pos h1u]; nlinarith
  linarith

private theorem tendsto_sum_pow_succ_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, r ^ (j + 1)) atTop (nhds (r / (1 - r))) := by
  have hsum : HasSum (fun j : ℕ ↦ r ^ (j + 1)) (r / (1 - r)) := by
    convert (hasSum_geometric_of_lt_one hr0 hr1).mul_left r using 1
    · ext j; rw [pow_succ']
    · rw [div_eq_mul_inv]
  exact hsum.tendsto_sum_nat

/-- Explicit four-term logarithmic lower bound for `log F(q)` on `(0, 1)`. -/
theorem log_blockSeparatedEvalReal_ge {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 + Real.goldenRatio⁻¹ / 2) * (q / (1 - q)) +
      (1 / 2) * (q ^ 2 / (1 - q ^ 2)) +
      (1 / 3) * (q ^ 3 / (1 - q ^ 3)) +
      (1 / 4) * (q ^ 4 / (1 - q ^ 4)) ≤
      Real.log (blockSeparatedEvalReal q) := by
  have hfac_ge : ∀ j : ℕ,
      1 ≤ (1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1)) := fun j ↦ by
    have hden : 0 < 1 - q ^ (j + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))
    rw [one_le_div hden]
    have hnn := mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) (pow_nonneg hq0.le (j + 1))
    linarith [pow_nonneg hq0.le (j + 1)]
  have hprod_le : ∀ N : ℕ,
      ∏ j ∈ Finset.range N,
        ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) ≤
        blockSeparatedEvalReal q := fun N ↦ by
    have hmono : Monotone (fun n ↦
        ∏ j ∈ Finset.range n,
          ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1)))) :=
      monotone_nat_of_le_succ fun n ↦ by
        rw [Finset.prod_range_succ]
        exact le_mul_of_one_le_right
          (Finset.prod_nonneg fun j _ ↦ zero_le_one.trans (hfac_ge j)) (hfac_ge n)
    have htend : Tendsto (fun n ↦
        ∏ j ∈ Finset.range n,
          ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))))
        atTop (nhds (goldenRatioGenProduct q)) := by
      rw [goldenRatioGenProduct_def]
      exact (multipliable_goldenRatioGenProduct hq0.le hq1).hasProd.tendsto_prod_nat
    exact (hmono.ge_of_tendsto htend N).trans
      (goldenRatioGenProduct_le_blockSeparatedEvalReal hq0.le hq1)
  have hterm : ∀ j : ℕ,
      (1 + Real.goldenRatio⁻¹ / 2) * q ^ (j + 1) +
        (1 / 2) * (q ^ 2) ^ (j + 1) +
        (1 / 3) * (q ^ 3) ^ (j + 1) +
        (1 / 4) * (q ^ 4) ^ (j + 1) ≤
        Real.log ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) := fun j ↦ by
    have hqj0 : 0 ≤ q ^ (j + 1) := pow_nonneg hq0.le _
    have hqj1 : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)
    have hu0 : 0 ≤ Real.goldenRatio⁻¹ * q ^ (j + 1) :=
      mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) hqj0
    have hphi_inv : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
    rw [Real.log_div (by linarith) (by linarith)]
    have hb1 := half_le_log_one_add hu0 (by nlinarith)
    have hb2 := poly4_le_neg_log_one_sub hqj0 hqj1
    have hp : ∀ k : ℕ, (q ^ (j + 1)) ^ k = (q ^ k) ^ (j + 1) := fun k ↦ by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hp 2, hp 3, hp 4] at hb2
    linarith
  have hN_le : ∀ N : ℕ,
      (1 + Real.goldenRatio⁻¹ / 2) * (∑ j ∈ Finset.range N, q ^ (j + 1)) +
        (1 / 2) * (∑ j ∈ Finset.range N, (q ^ 2) ^ (j + 1)) +
        (1 / 3) * (∑ j ∈ Finset.range N, (q ^ 3) ^ (j + 1)) +
        (1 / 4) * (∑ j ∈ Finset.range N, (q ^ 4) ^ (j + 1)) ≤
        Real.log (blockSeparatedEvalReal q) := fun N ↦ by
    have hlog_le := Real.log_le_log
      (Finset.prod_pos fun j _ ↦ lt_of_lt_of_le zero_lt_one (hfac_ge j)) (hprod_le N)
    rw [Real.log_prod fun j _ ↦ (lt_of_lt_of_le zero_lt_one (hfac_ge j)).ne'] at hlog_le
    calc (1 + Real.goldenRatio⁻¹ / 2) * (∑ j ∈ Finset.range N, q ^ (j + 1)) +
          (1 / 2) * (∑ j ∈ Finset.range N, (q ^ 2) ^ (j + 1)) +
          (1 / 3) * (∑ j ∈ Finset.range N, (q ^ 3) ^ (j + 1)) +
          (1 / 4) * (∑ j ∈ Finset.range N, (q ^ 4) ^ (j + 1))
        = ∑ j ∈ Finset.range N,
            ((1 + Real.goldenRatio⁻¹ / 2) * q ^ (j + 1) +
              (1 / 2) * (q ^ 2) ^ (j + 1) +
              (1 / 3) * (q ^ 3) ^ (j + 1) +
              (1 / 4) * (q ^ 4) ^ (j + 1)) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ j ∈ Finset.range N,
            Real.log ((1 + Real.goldenRatio⁻¹ * q ^ (j + 1)) / (1 - q ^ (j + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ Real.log (blockSeparatedEvalReal q) := hlog_le
  have ht1 := (tendsto_sum_pow_succ_geom hq0.le hq1).const_mul (1 + Real.goldenRatio⁻¹ / 2)
  have ht2 := (tendsto_sum_pow_succ_geom (pow_nonneg hq0.le 2)
    (pow_lt_one₀ hq0.le hq1 (by norm_num))).const_mul (1 / 2 : ℝ)
  have ht3 := (tendsto_sum_pow_succ_geom (pow_nonneg hq0.le 3)
    (pow_lt_one₀ hq0.le hq1 (by norm_num))).const_mul (1 / 3 : ℝ)
  have ht4 := (tendsto_sum_pow_succ_geom (pow_nonneg hq0.le 4)
    (pow_lt_one₀ hq0.le hq1 (by norm_num))).const_mul (1 / 4 : ℝ)
  exact le_of_tendsto (((ht1.add ht2).add ht3).add ht4) (Eventually.of_forall hN_le)

private theorem tendsto_mul_exp_div_one_sub_exp {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t : ℝ ↦ t * (Real.exp (-(m * t)) / (1 - Real.exp (-(m * t)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / m)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-(m * t))) (-m) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(m * t)) (-m) 0 := by
      have hmul : HasDerivAt (fun t : ℝ ↦ (-m) * t) (-m) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-m)
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
    simpa using h1.exp
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (-(m * t)) - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-m)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsWithin_mono 0 hsub)
    simpa [smul_eq_mul] using h0
  have hden : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(m * t))) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
    have hneg := hslope.neg
    rw [neg_neg] at hneg
    exact hneg.congr fun t ↦ by ring
  have hnum : Tendsto (fun t : ℝ ↦ Real.exp (-(m * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ Real.exp (-(m * t))) 0 :=
      Real.continuous_exp.continuousAt.comp ((continuous_const.mul continuous_id).neg.continuousAt)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (hnum.div hden hm.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hne : 1 - Real.exp (-(m * t)) ≠ 0 := by
    have : Real.exp (-(m * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  dsimp only [Pi.div_apply]
  field_simp [ht.ne', hne]

private theorem goldenRatio_lt_thirteen_div_eight : Real.goldenRatio < 13 / 8 := by
  rw [Real.goldenRatio]
  have hsqrt : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Near `t → 0⁺`, `t · log F(e^{-t}) > 1.72` eventually. -/
theorem eventually_lt_mul_log_blockSeparatedEvalReal_exp :
    ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1.72 : ℝ) < t * Real.log (blockSeparatedEvalReal (Real.exp (-t))) := by
  let g : ℝ → ℝ := fun t ↦
    (1 + Real.goldenRatio⁻¹ / 2) * (t * (Real.exp (-(1 * t)) / (1 - Real.exp (-(1 * t))))) +
      (1 / 2) * (t * (Real.exp (-(2 * t)) / (1 - Real.exp (-(2 * t))))) +
      (1 / 3) * (t * (Real.exp (-(3 * t)) / (1 - Real.exp (-(3 * t))))) +
      (1 / 4) * (t * (Real.exp (-(4 * t)) / (1 - Real.exp (-(4 * t)))))
  let L : ℝ :=
    (1 + Real.goldenRatio⁻¹ / 2) * (1 / 1) +
      (1 / 2) * (1 / 2) + (1 / 3) * (1 / 3) + (1 / 4) * (1 / 4)
  have htend : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    ((((tendsto_mul_exp_div_one_sub_exp (by norm_num : (0 : ℝ) < 1)).const_mul _).add
      ((tendsto_mul_exp_div_one_sub_exp (by norm_num : (0 : ℝ) < 2)).const_mul _)).add
      ((tendsto_mul_exp_div_one_sub_exp (by norm_num : (0 : ℝ) < 3)).const_mul _)).add
      ((tendsto_mul_exp_div_one_sub_exp (by norm_num : (0 : ℝ) < 4)).const_mul _)
  have hinv_gt : (8 / 13 : ℝ) < Real.goldenRatio⁻¹ := by
    rw [show (8 / 13 : ℝ) = (13 / 8 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ Real.goldenRatio_pos goldenRatio_lt_thirteen_div_eight
  have hL : (1.72 : ℝ) < L := by dsimp only [L]; linarith
  filter_upwards [htend.eventually (Ioi_mem_nhds hL), self_mem_nhdsWithin] with t hgt (ht : 0 < t)
  have hlog := mul_le_mul_of_nonneg_left
    (log_blockSeparatedEvalReal_ge (Real.exp_pos (-t))
      (Real.exp_lt_one_iff.mpr (by linarith))) ht.le
  have hexp : ∀ k : ℕ, Real.exp (-((k : ℝ) * t)) = Real.exp (-t) ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeq : g t = t * ((1 + Real.goldenRatio⁻¹ / 2) * (Real.exp (-t) / (1 - Real.exp (-t))) +
      (1 / 2) * (Real.exp (-t) ^ 2 / (1 - Real.exp (-t) ^ 2)) +
      (1 / 3) * (Real.exp (-t) ^ 3 / (1 - Real.exp (-t) ^ 3)) +
      (1 / 4) * (Real.exp (-t) ^ 4 / (1 - Real.exp (-t) ^ 4))) := by
    dsimp only [g]
    have h1 := hexp 1; have h2 := hexp 2; have h3 := hexp 3; have h4 := hexp 4
    norm_num at h1 h2 h3 h4
    rw [show Real.exp (-(1 * t)) = Real.exp (-t) by ring_nf, h2, h3, h4]
    ring
  linarith

private theorem tendsto_mul_log_one_sub_exp {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ t * Real.log (1 - Real.exp (-(δ * t))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hlow_tend : Tendsto (fun t : ℝ ↦ -2 * Real.sqrt (2 / δ) * Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ -2 * Real.sqrt (2 / δ) * Real.sqrt t) 0 :=
      continuousAt_const.mul Real.continuous_sqrt.continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hδ)] with t ht
    have ht0 : 0 < t := ht.1
    have hdt1 : δ * t ≤ 1 := by have := (lt_div_iff₀ hδ).mp ht.2; linarith
    have hexp_le : Real.exp (-(δ * t)) ≤ (1 + δ * t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (δ * t)])
    have hone_sub : δ * t / 2 ≤ 1 - Real.exp (-(δ * t)) := by
      have h1 : δ * t / (1 + δ * t) = 1 - (1 + δ * t)⁻¹ := by
        have hne : 1 + δ * t ≠ 0 := by positivity
        field_simp [hne]; ring
      have h2 : δ * t / 2 ≤ δ * t / (1 + δ * t) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith [mul_pos hδ ht0]
      linarith
    have hlog_ge : -2 / Real.sqrt (δ * t / 2) ≤ Real.log (1 - Real.exp (-(δ * t))) := by
      have hu : 0 < δ * t / 2 := by positivity
      have hsq : Real.log ((δ * t / 2)⁻¹) = 2 * Real.log ((Real.sqrt (δ * t / 2))⁻¹) := by
        rw [← Real.sqrt_inv, Real.log_sqrt (inv_nonneg.mpr hu.le)]; ring
      have hbound : Real.log ((Real.sqrt (δ * t / 2))⁻¹) ≤ (Real.sqrt (δ * t / 2))⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hu))).trans (by linarith)
      have hlog_u : -2 / Real.sqrt (δ * t / 2) ≤ Real.log (δ * t / 2) := by
        rw [Real.log_inv] at hsq
        rw [div_eq_mul_inv]
        linarith
      exact hlog_u.trans (Real.log_le_log hu hone_sub)
    have hmul := mul_le_mul_of_nonneg_left hlog_ge ht0.le
    have hsimp : t * (-2 / Real.sqrt (δ * t / 2)) = -2 * Real.sqrt (2 / δ) * Real.sqrt t := by
      have hs1 : Real.sqrt (δ * t / 2) = Real.sqrt (δ / 2) * Real.sqrt t := by
        rw [show δ * t / 2 = (δ / 2) * t by ring, Real.sqrt_mul (by positivity)]
      have hs2 : Real.sqrt (2 / δ) = (Real.sqrt (δ / 2))⁻¹ := by rw [← Real.sqrt_inv, inv_div]
      have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      rw [hs1, hs2]
      field_simp [hst, (Real.sqrt_pos.mpr (by positivity : 0 < δ / 2)).ne']
      nlinarith
    linarith
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hle1 : 1 - Real.exp (-(δ * t)) ≤ 1 := by linarith [Real.exp_pos (-(δ * t))]
    have hpos : 0 < 1 - Real.exp (-(δ * t)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (Real.log_nonpos hpos.le hle1)

/-- For every `α ≥ 0` with `α ^ 2 / 4 < 1.72`, `log b(n)` cannot remain eventually `≤ α √n`. -/
theorem not_eventually_log_blockSeparatedCount_le_mul_sqrt {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α ^ 2 / 4 < 1.72) :
    ¬ ∀ᶠ n : ℕ in atTop, Real.log (blockSeparatedCount n : ℝ) ≤ α * Real.sqrt (n : ℝ) := by
  intro hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let M : ℝ := 1 + ∑ k ∈ Finset.range N, (blockSeparatedCount k : ℝ)
  have hM1 : 1 ≤ M := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) ↦
      (Nat.cast_nonneg (blockSeparatedCount k) : (0 : ℝ) ≤ _)
    linarith
  have hMpos : 0 < M := by linarith
  have hb_bound : ∀ n : ℕ, (blockSeparatedCount n : ℝ) ≤ M * Real.exp (α * Real.sqrt (n : ℝ)) := by
    intro n
    by_cases hn : N ≤ n
    · have hb_pos : (0 : ℝ) < (blockSeparatedCount n : ℝ) := by
        exact_mod_cast blockSeparatedCount_pos n
      have h1 : (blockSeparatedCount n : ℝ) ≤ Real.exp (α * Real.sqrt (n : ℝ)) := by
        rw [← Real.exp_log hb_pos]; exact Real.exp_le_exp.mpr (hN n hn)
      nlinarith [Real.exp_pos (α * Real.sqrt (n : ℝ))]
    · have hle_sum : (blockSeparatedCount n : ℝ) ≤
          ∑ k ∈ Finset.range N, (blockSeparatedCount k : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (not_le.mp hn))
      have hexp_ge := Real.one_le_exp (mul_nonneg hα0 (Real.sqrt_nonneg (n : ℝ)))
      nlinarith
  let δ : ℝ := (1.72 - α ^ 2 / 4) / (2 * 1.72)
  have hA0 : 0 ≤ α ^ 2 / 4 := by positivity
  have hδ0 : 0 < δ := div_pos (by linarith) (by norm_num)
  have h1δ_pos : 0 < 1 - δ := by
    have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by norm_num)]; linarith
    linarith
  have hlim_lt : α ^ 2 / (4 * (1 - δ)) < 1.72 := by
    rw [div_lt_iff₀ (by linarith)]
    have hmul : 1.72 * (4 * (1 - δ)) = 2 * (1.72 + α ^ 2 / 4) := by dsimp only [δ]; ring
    linarith
  have hupper : ∀ t : ℝ, 0 < t →
      t * Real.log (blockSeparatedEvalReal (Real.exp (-t))) ≤
        t * Real.log M + α ^ 2 / (4 * (1 - δ)) - t * Real.log (1 - Real.exp (-(δ * t))) := by
    intro t ht
    have hq0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hq1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hdt1 : Real.exp (-(δ * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hterm_le : ∀ n : ℕ,
        (blockSeparatedCount n : ℝ) * (Real.exp (-t)) ^ n ≤
          (M * Real.exp (α ^ 2 / (4 * (1 - δ) * t))) * (Real.exp (-(δ * t))) ^ n := fun n ↦ by
      have hsq : α * Real.sqrt (n : ℝ) - (1 - δ) * t * (n : ℝ) ≤
          α ^ 2 / (4 * (1 - δ) * t) := by
        rw [le_div_iff₀ (by positivity)]
        have hsn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have h0 : 0 ≤ (2 * (1 - δ) * t * Real.sqrt (n : ℝ) - α) ^ 2 := sq_nonneg _
        have hexp : (2 * (1 - δ) * t * Real.sqrt (n : ℝ) - α) ^ 2 =
            α ^ 2 - (α * Real.sqrt (n : ℝ) - (1 - δ) * t * (n : ℝ)) * (4 * (1 - δ) * t) := by
          calc (2 * (1 - δ) * t * Real.sqrt (n : ℝ) - α) ^ 2
              = 4 * (1 - δ) ^ 2 * t ^ 2 * Real.sqrt (n : ℝ) ^ 2 -
                  4 * (1 - δ) * t * α * Real.sqrt (n : ℝ) + α ^ 2 := by ring
            _ = α ^ 2 - (α * Real.sqrt (n : ℝ) - (1 - δ) * t * (n : ℝ)) *
                  (4 * (1 - δ) * t) := by rw [hsn]; ring
        linarith
      have hexp_prod : Real.exp (α * Real.sqrt (n : ℝ)) * (Real.exp (-t)) ^ n =
          Real.exp (α * Real.sqrt (n : ℝ) - (1 - δ) * t * (n : ℝ)) *
            (Real.exp (-(δ * t))) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc (blockSeparatedCount n : ℝ) * (Real.exp (-t)) ^ n
          ≤ (M * Real.exp (α * Real.sqrt (n : ℝ))) * (Real.exp (-t)) ^ n :=
            mul_le_mul_of_nonneg_right (hb_bound n) (pow_nonneg hq0.le n)
        _ = M * (Real.exp (α * Real.sqrt (n : ℝ) - (1 - δ) * t * (n : ℝ)) *
              (Real.exp (-(δ * t))) ^ n) := by rw [mul_assoc, hexp_prod]
        _ ≤ M * (Real.exp (α ^ 2 / (4 * (1 - δ) * t)) * (Real.exp (-(δ * t))) ^ n) := by gcongr
        _ = (M * Real.exp (α ^ 2 / (4 * (1 - δ) * t))) * (Real.exp (-(δ * t))) ^ n := by ring
    have hF_le : blockSeparatedEvalReal (Real.exp (-t)) ≤
        M * Real.exp (α ^ 2 / (4 * (1 - δ) * t)) * (1 - Real.exp (-(δ * t)))⁻¹ := by
      rw [blockSeparatedEvalReal_def]
      calc ∑' n : ℕ, (blockSeparatedCount n : ℝ) * (Real.exp (-t)) ^ n
          ≤ ∑' n : ℕ, (M * Real.exp (α ^ 2 / (4 * (1 - δ) * t))) * (Real.exp (-(δ * t))) ^ n :=
            (summable_blockSeparatedEvalReal hq0.le hq1).tsum_le_tsum hterm_le
              ((summable_geometric_of_lt_one (Real.exp_pos _).le hdt1).mul_left _)
        _ = M * Real.exp (α ^ 2 / (4 * (1 - δ) * t)) * (1 - Real.exp (-(δ * t)))⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hdt1]
    have hF_pos : 0 < blockSeparatedEvalReal (Real.exp (-t)) := by
      rw [blockSeparatedEvalReal_def]
      have h0 : (blockSeparatedCount 0 : ℝ) ≤
          ∑' n : ℕ, (blockSeparatedCount n : ℝ) * (Real.exp (-t)) ^ n := by
        simpa using (summable_blockSeparatedEvalReal hq0.le hq1).le_tsum (0 : ℕ)
          fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le k)
      exact lt_of_lt_of_le (by exact_mod_cast blockSeparatedCount_pos 0) h0
    have hlog_le := Real.log_le_log hF_pos hF_le
    rw [Real.log_mul (mul_pos hMpos (Real.exp_pos _)).ne' (inv_pos.mpr (sub_pos.mpr hdt1)).ne',
      Real.log_mul hMpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le ht.le
    have hcancel : t * (α ^ 2 / (4 * (1 - δ) * t)) = α ^ 2 / (4 * (1 - δ)) := by
      field_simp [ht.ne', h1δ_pos.ne']
    linarith
  have hlim : Tendsto (fun t : ℝ ↦
      t * Real.log M + α ^ 2 / (4 * (1 - δ)) - t * Real.log (1 - Real.exp (-(δ * t))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (α ^ 2 / (4 * (1 - δ)))) := by
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.log M) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ t * Real.log M) 0 :=
        continuousAt_id.mul continuousAt_const
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 := h1.add (tendsto_const_nhds (x := α ^ 2 / (4 * (1 - δ))))
    simpa using h2.sub (tendsto_mul_log_one_sub_exp hδ0)
  have hfalse : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), False := by
    filter_upwards [eventually_lt_mul_log_blockSeparatedEvalReal_exp,
      hlim.eventually (Iio_mem_nhds hlim_lt), self_mem_nhdsWithin] with t hgt hlt ht0
    linarith [hupper t ht0]
  exact (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).ne (Filter.eventually_false_iff_eq_bot.mp hfalse)

/-- Numerical comparison `π √(2/3) < 2.6`. -/
theorem pi_mul_sqrt_two_div_three_lt : Real.pi * Real.sqrt (2 / 3 : ℝ) < 2.6 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : Real.sqrt (2 / 3 : ℝ) < 0.82 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [Real.pi_pos, Real.sqrt_nonneg (2 / 3 : ℝ)]

/-- Infinitely many `n` satisfy `2.6 √n < log b(n)`. -/
theorem frequently_two_point_six_mul_sqrt_lt_log_blockSeparatedCount :
    ∃ᶠ n : ℕ in atTop, (2.6 : ℝ) * Real.sqrt (n : ℝ) < Real.log (blockSeparatedCount n : ℝ) := by
  rw [Filter.Frequently]
  intro h
  refine not_eventually_log_blockSeparatedCount_le_mul_sqrt
    (α := 2.6) (by norm_num) (by norm_num) ?_
  filter_upwards [h] with n hn
  exact not_lt.mp hn

/-- **Formal disproof of Corollary 2 (ratio form, `main.tex:1508-1516`)**:
`log b(n) / (π √(2n/3))` does not tend to `1` as `n → ∞`. -/
theorem not_tendsto_log_blockSeparatedCount_div_pi_sqrt :
    ¬ Tendsto
      (fun n : ℕ ↦ Real.log (blockSeparatedCount n : ℝ) / (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)))
      atTop (nhds 1) := by
  intro h
  have hconst_pos : 0 < Real.pi * Real.sqrt (2 / 3 : ℝ) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  let r : ℝ := 2.6 / (Real.pi * Real.sqrt (2 / 3 : ℝ))
  have hr : 1 < r := (one_lt_div hconst_pos).mpr pi_mul_sqrt_two_div_three_lt
  refine not_eventually_log_blockSeparatedCount_le_mul_sqrt
    (α := 2.6) (by norm_num) (by norm_num) ?_
  filter_upwards [h.eventually (Iio_mem_nhds hr), Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hden_pos : 0 < Real.pi * Real.sqrt (2 * (n : ℝ) / 3) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  have hle := (div_lt_iff₀ hden_pos).mp hn
  have hsq : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (2 / 3 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show 2 * (n : ℝ) / 3 = (2 / 3 : ℝ) * (n : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  have heq : r * (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) = (2.6 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [hsq]; dsimp only [r]; field_simp [hconst_pos.ne']
  linarith

/-- **Formal disproof of Corollary 2 (asymptotic equivalence form, `main.tex:1508-1516`)**:
`log b(n)` is not asymptotically equivalent to `π √(2n/3)`. -/
theorem not_isEquivalent_log_blockSeparatedCount :
    ¬ (fun n : ℕ ↦ Real.log (blockSeparatedCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  intro h
  have hne : ∀ᶠ n : ℕ in atTop, Real.pi * Real.sqrt (2 * (n : ℝ) / 3) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
  exact not_tendsto_log_blockSeparatedCount_div_pi_sqrt ((isEquivalent_iff_tendsto_one hne).mp h)

/-- **Formal disproof of Theorem 4 (second form, ratio limit, `main.tex:1479-1485`)**:
for every real constant `C`, `b(n) / ((C / (4 √3 n)) exp(π √(2n/3)))` does not tend to `1`. -/
theorem not_exists_tendsto_div_hardyRamanujan :
    ¬ ∃ C : ℝ, Tendsto
      (fun n : ℕ ↦ (blockSeparatedCount n : ℝ) /
        (C / (4 * Real.sqrt 3 * (n : ℝ)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))))
      atTop (nhds 1) := by
  rintro ⟨C, hC⟩
  have hCpos : 0 < C := by
    obtain ⟨n, hn1, hn2⟩ :=
      ((hC.eventually (Ioi_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop (1 : ℕ))).exists
    have hb_pos : (0 : ℝ) < (blockSeparatedCount n : ℝ) := by
      exact_mod_cast blockSeparatedCount_pos n
    have hden_pos := (div_pos_iff_of_pos_left hb_pos).mp hn1
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hCdiv := pos_of_mul_pos_left hden_pos (Real.exp_pos _).le
    exact (div_pos_iff_of_pos_right (by positivity : 0 < 4 * Real.sqrt 3 * (n : ℝ))).mp hCdiv
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (C / (2 * Real.sqrt 3) + 1)
  refine not_eventually_log_blockSeparatedCount_le_mul_sqrt
    (α := 2.6) (by norm_num) (by norm_num) ?_
  filter_upwards [hC.eventually (Iio_mem_nhds one_lt_two),
    Filter.eventually_ge_atTop (max N₀ 1)] with n hn hge
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hge)
  have h4n : 0 < 4 * Real.sqrt 3 * (n : ℝ) := by positivity
  have hden_pos : 0 < C / (4 * Real.sqrt 3 * (n : ℝ)) *
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) :=
    mul_pos (div_pos hCpos h4n) (Real.exp_pos _)
  have hb_lt := (div_lt_iff₀ hden_pos).mp hn
  have hpref : 2 * (C / (4 * Real.sqrt 3 * (n : ℝ))) ≤ 1 := by
    have h2sq : 0 < 2 * Real.sqrt 3 := by positivity
    have hnR : C / (2 * Real.sqrt 3) + 1 ≤ (n : ℝ) :=
      hN₀.trans (by exact_mod_cast (le_trans (le_max_left _ _) hge))
    have hCn := (div_le_iff₀ h2sq).mp (by linarith : C / (2 * Real.sqrt 3) ≤ (n : ℝ))
    rw [show 2 * (C / (4 * Real.sqrt 3 * (n : ℝ))) = C / (2 * Real.sqrt 3 * (n : ℝ)) by
      field_simp [h4n.ne', h2sq.ne', hn'.ne']; ring]
    exact (div_le_one (mul_pos h2sq hn')).mpr (by linarith)
  have hb_le : (blockSeparatedCount n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
    nlinarith [Real.exp_pos (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))]
  have hlog : Real.log (blockSeparatedCount n : ℝ) ≤ Real.pi * Real.sqrt (2 * (n : ℝ) / 3) := by
    rw [← Real.log_exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))]
    exact Real.log_le_log (by exact_mod_cast blockSeparatedCount_pos n) hb_le
  have hsq : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt (2 / 3 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show 2 * (n : ℝ) / 3 = (2 / 3 : ℝ) * (n : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  rw [hsq] at hlog
  nlinarith [pi_mul_sqrt_two_div_three_lt, Real.sqrt_nonneg (n : ℝ)]

/-- **Formal disproof of Theorem 4 (second form, asymptotic equivalence, `main.tex:1479-1485`)**:
there is no real constant `C` such that `b(n) ~ (C / (4 √3 n)) exp(π √(2n/3))` as `n → ∞`. -/
theorem not_exists_isEquivalent_hardyRamanujan :
    ¬ ∃ C : ℝ, (fun n : ℕ ↦ (blockSeparatedCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ C / (4 * Real.sqrt 3 * (n : ℝ)) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) := by
  rintro ⟨C, hC⟩
  by_cases hC0 : C = 0
  · subst hC0
    exact not_isEquivalent_zero_blockSeparatedCount (by simpa using hC)
  · have hne : ∀ᶠ n : ℕ in atTop,
        C / (4 * Real.sqrt 3 * (n : ℝ)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      exact mul_ne_zero (div_ne_zero hC0 (by positivity)) (Real.exp_pos _).ne'
    exact not_exists_tendsto_div_hardyRamanujan ⟨C, (isEquivalent_iff_tendsto_one hne).mp hC⟩

end Papers.arxiv_2511_16580
