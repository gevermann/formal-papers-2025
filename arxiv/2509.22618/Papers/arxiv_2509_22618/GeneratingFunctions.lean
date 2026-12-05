module

/- Source paper attribution (adapted work):
   Adapted from: A. David Christopher, "The Number of Parts in the (Distinct) Partitions with
   Parts from a Set", arXiv:2509.22618 (v1), https://arxiv.org/abs/2509.22618 (published in
   Integers, Vol. 21 (2021), #A41).
   Copyright (c) 2025 A. David Christopher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv-2509.22618/README.md.
-/

public import Papers.arxiv_2509_22618.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2509_22618.FormalSeries
import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Analytic Generating Functions for Partitions, Divisor Sums, and Carlitz Compositions

This module establishes the real-analytic generating function identities on $|x| < 1$ (and on the
disc of absolute convergence, in particular $|x| < 1 / 2$, for Carlitz compositions) appearing in
Sections 1 and 2 of A. David Christopher's *The Number of Parts in the (Distinct) Partitions with
Parts from a Set* (`arXiv:2509.22618v1`).

All infinite sums and products over a set $A \subseteq \mathbb{N}_+$ are indexed by the subtype
`a : A`, handling arbitrary finite or infinite sets without `[DecidablePred]` assumptions.

## Main declarations

* Partition Euler products on $|x| < 1$:
  `Papers.«arxiv-2509.22618».summable_restrictedCount_mul_pow`,
  `Papers.«arxiv-2509.22618».multipliable_inv_one_sub_pow`,
  `Papers.«arxiv-2509.22618».tsum_restrictedCount_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_distinctCount_mul_pow`,
  `Papers.«arxiv-2509.22618».multipliable_one_add_pow`,
  `Papers.«arxiv-2509.22618».tsum_distinctCount_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_signedRestrictedCount_mul_pow`,
  `Papers.«arxiv-2509.22618».multipliable_inv_one_add_pow`,
  `Papers.«arxiv-2509.22618».tsum_signedRestrictedCount_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_signedDistinctCount_mul_pow`,
  `Papers.«arxiv-2509.22618».multipliable_one_sub_pow`,
  `Papers.«arxiv-2509.22618».tsum_signedDistinctCount_mul_pow`.
* Lambert series on $|x| < 1$:
  `Papers.«arxiv-2509.22618».summable_tauOn_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_pow_div_one_sub_pow`,
  `Papers.«arxiv-2509.22618».tsum_tauOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_tauOn_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_sigmaOn_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_mul_pow_div_one_sub_pow`,
  `Papers.«arxiv-2509.22618».tsum_sigmaOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_sigmaOn_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_pow_div_one_add_pow`,
  `Papers.«arxiv-2509.22618».tsum_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».not_summable_pnat_tauSignedOn_singleton_one`,
  `Papers.«arxiv-2509.22618».summable_sigmaSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_mul_pow_div_one_add_pow`,
  `Papers.«arxiv-2509.22618».tsum_sigmaSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_sigmaSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».not_summable_pnat_sigmaSignedOn_singleton_one`.
* Analytic generating functions for total part counts and derived identities:
  `Papers.«arxiv-2509.22618».summable_numParts_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_numParts_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_pow`,
  `Papers.«arxiv-2509.22618».summable_numPartsDistinct_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_numPartsDistinct_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numPartsDistinct_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_tprod_one_sub`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numPartsDistinct_mul_tprod_inv_one_add`,
  `Papers.«arxiv-2509.22618».tprod_pnat_one_sub_eq_tsum_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».tprod_pnat_inv_one_add_eq_tprod_odd`,
  `Papers.«arxiv-2509.22618».tprod_pnat_inv_one_add_eq_tsum_oddDistincts`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_tprod_pnat_one_sub`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numPartsDistinct_mul_tprod_pnat_inv_one_add`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_one_sub_pow`,
  `Papers.«arxiv-2509.22618».inv_one_add_pow_mul_tsum_pnat_numPartsDistinct`.
* Analytic Carlitz composition generating functions:
  `Papers.«arxiv-2509.22618».carlitzCount_le_two_pow`,
  `Papers.«arxiv-2509.22618».summable_carlitzCount_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_pow_of_summable`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_pow`,
  `Papers.«arxiv-2509.22618».not_summable_carlitzCount_mul_pow_four_fifths`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_distinct_sub_numPartsDistinct_of_summable`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_distinct_sub_numPartsDistinct`.

## Source correspondence

Source file: `manuscript-new.tex`:

* Section 1, Eqs. (1)--(4) (lines 91--109):
  `Papers.«arxiv-2509.22618».tsum_restrictedCount_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_distinctCount_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_signedRestrictedCount_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_signedDistinctCount_mul_pow`.
* Section 1, Eqs. (5)--(8) (lines 111--135):
  `Papers.«arxiv-2509.22618».tsum_tauOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_tauOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_sigmaOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_sigmaOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».not_summable_pnat_tauSignedOn_singleton_one`,
  `Papers.«arxiv-2509.22618».tsum_sigmaSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_sigmaSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».not_summable_pnat_sigmaSignedOn_singleton_one`.
* Section 2.1, Theorem 1(a) and 1(c) (lines 140--203):
  `Papers.«arxiv-2509.22618».tsum_numParts_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_numPartsDistinct_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numPartsDistinct_mul_pow`.
* Section 2.2, Eqs. (20), (21), and (24) (lines 269--280,
  304--314):
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_tprod_one_sub`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numPartsDistinct_mul_tprod_inv_one_add`,
  `Papers.«arxiv-2509.22618».tprod_pnat_one_sub_eq_tsum_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».tprod_pnat_inv_one_add_eq_tprod_odd`,
  `Papers.«arxiv-2509.22618».tprod_pnat_inv_one_add_eq_tsum_oddDistincts`.
* Section 2.3, Eq. (30) (lines 353--368):
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_tprod_pnat_one_sub`,
  `Papers.«arxiv-2509.22618».tsum_pnat_numPartsDistinct_mul_tprod_pnat_inv_one_add`.
* Section 2.5 (lines 453--477):
  `Papers.«arxiv-2509.22618».tsum_pnat_numParts_mul_one_sub_pow`,
  `Papers.«arxiv-2509.22618».inv_one_add_pow_mul_tsum_pnat_numPartsDistinct`.
* Section 2.6, Eq. (42) (lines 494--518):
  `Papers.«arxiv-2509.22618».carlitzCount_le_two_pow`,
  `Papers.«arxiv-2509.22618».summable_carlitzCount_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_pow_of_summable`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_pow`,
  `Papers.«arxiv-2509.22618».not_summable_carlitzCount_mul_pow_four_fifths`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_distinct_sub_numPartsDistinct_of_summable`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_distinct_sub_numPartsDistinct`.

## Formalization Notes

* In Section 1 (lines 129--135 of `manuscript-new.tex`), Eqs. (7) and (8) omit
  the factor $x^n$ on their left-hand sides; without $x^n$, the series diverge on $A = \{1\}$
  (`Papers.«arxiv-2509.22618».not_summable_pnat_tauSignedOn_singleton_one`,
  `Papers.«arxiv-2509.22618».not_summable_pnat_sigmaSignedOn_singleton_one`), while
  `Papers.«arxiv-2509.22618».tsum_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_pnat_tauSignedOn_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_sigmaSignedOn_mul_pow`, and
  `Papers.«arxiv-2509.22618».tsum_pnat_sigmaSignedOn_mul_pow` state and prove the intended
  generating function identities with $x^n$.
* In Section 2.6 (lines 496--518 of `manuscript-new.tex`), Eq. (42) and its derived
  product identity are stated under the article-wide hypothesis $|x| < 1$, whereas
  $\sum_{n=0}^{\infty} cl_A(n) x^n$ can have radius of convergence strictly smaller than $1$ (e.g.,
  it diverges at $x = 4 / 5$ for $A = \{1, 2, 3\}$ by
  `Papers.«arxiv-2509.22618».not_summable_carlitzCount_mul_pow_four_fifths`). We formalize both
  the universal bound $|x| < 1 / 2$ (`Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_pow`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_distinct_sub_numPartsDistinct`) and the
  exact-domain versions assuming absolute summability on $|x| < 1$
  (`Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_pow_of_summable`,
  `Papers.«arxiv-2509.22618».tsum_carlitzCount_mul_distinct_sub_numPartsDistinct_of_summable`).
-/

@[expose] public section

namespace Papers.arxiv_2509_22618

open Filter Nat.Partition Composition
open scoped BigOperators Topology PowerSeries Finset

/-! ### Private analytic, Cauchy-product, and truncation helpers -/

private lemma summable_card_partition_mul_abs_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * |x| ^ n) := by
  have h := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one (q := |x|) (by rwa [abs_abs])
  simpa only [Combinatorics.weightedPartitionCount_const_one] using h

private lemma summable_norm_of_le_card_partition {f : ℕ → ℝ} {x : ℝ} (hx : |x| < 1)
    (hf : ∀ n : ℕ, |f n| ≤ (Fintype.card (Nat.Partition n) : ℝ)) :
    Summable (fun n : ℕ ↦ ‖f n * x ^ n‖) := by
  refine (summable_card_partition_mul_abs_pow hx).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hf n) (pow_nonneg (abs_nonneg x) n)

private lemma summable_norm_of_le_pow {f : ℕ → ℝ} (k : ℕ) {x : ℝ} (hx : |x| < 1)
    (hf : ∀ n : ℕ, |f n| ≤ (n : ℝ) ^ k) :
    Summable (fun n : ℕ ↦ ‖f n * x ^ n‖) := by
  have hdom := summable_pow_mul_geometric_of_norm_lt_one k
    (by rwa [Real.norm_eq_abs, abs_abs] : ‖|x|‖ < 1)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hf n) (pow_nonneg (abs_nonneg x) n)

private lemma abs_sub_le_of_add_eq {a b c : ℕ} (h : a + b = c) :
    |(a : ℝ) - (b : ℝ)| ≤ (c : ℝ) := by
  have h' : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

private lemma cauchy_tsum_mul_pow {f g h : ℤ⟦X⟧} {x : ℝ} (hmul : f * g = h)
    (hf : Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n‖))
    (hg : Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n g : ℤ) : ℝ) * x ^ n‖)) :
    Summable (fun n : ℕ ↦ ((PowerSeries.coeff n h : ℤ) : ℝ) * x ^ n) ∧
      (∑' n : ℕ, ((PowerSeries.coeff n h : ℤ) : ℝ) * x ^ n) =
        (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n) *
          (∑' n : ℕ, ((PowerSeries.coeff n g : ℤ) : ℝ) * x ^ n) := by
  have hterm : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
          (((PowerSeries.coeff kl.1 f : ℤ) : ℝ) * x ^ kl.1) *
            (((PowerSeries.coeff kl.2 g : ℤ) : ℝ) * x ^ kl.2)) =
        ((PowerSeries.coeff n h : ℤ) : ℝ) * x ^ n := fun n ↦ by
    rw [← hmul, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add, mul_mul_mul_comm]
  have hsum :=
    summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hf hg)
  have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  exact ⟨hsum.congr hterm, (heq.trans (tsum_congr hterm)).symm⟩

private lemma tsum_coeff_one_mul_pow (x : ℝ) :
    (∑' n : ℕ, ((PowerSeries.coeff n (1 : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

private lemma tsum_pnat_eq_tsum_of_zero {f : ℕ → ℝ} (hf : Summable f) (hf0 : f 0 = 0) :
    (∑' n : ℕ+, f (n : ℕ)) = ∑' n : ℕ, f n := by
  rw [hf.tsum_eq_zero_add, hf0, zero_add]
  exact tsum_pnat_eq_tsum_succ (f := f)

private lemma one_sub_pow_ne_zero {x : ℝ} (hx : |x| < 1) {a : ℕ} (ha : 0 < a) :
    1 - x ^ a ≠ 0 := by
  have hlt : |x ^ a| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx ha.ne'
  linarith [(abs_lt.mp hlt).2]

private lemma one_add_pow_ne_zero {x : ℝ} (hx : |x| < 1) {a : ℕ} (ha : 0 < a) :
    1 + x ^ a ≠ 0 := by
  have hlt : |x ^ a| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx ha.ne'
  linarith [(abs_lt.mp hlt).1]

private lemma summable_norm_pow_subtype (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun a : A ↦ ‖x ^ (a : ℕ)‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖x ^ n‖) := by
    simpa only [Real.norm_eq_abs, abs_pow] using
      summable_geometric_of_lt_one (abs_nonneg x) hx
  exact hgeom.comp_injective Subtype.val_injective

private lemma summable_norm_restrictedSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (restrictedSeries A) : ℤ) : ℝ) * x ^ n‖) :=
  summable_norm_of_le_card_partition hx fun n ↦ by
    rw [coeff_restrictedSeries, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (restrictedCount_le_card_partition A n)

private lemma summable_norm_distinctSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (distinctSeries A) : ℤ) : ℝ) * x ^ n‖) :=
  summable_norm_of_le_card_partition hx fun n ↦ by
    rw [coeff_distinctSeries, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr
      ((distinctCount_le_restrictedCount A n).trans (restrictedCount_le_card_partition A n))

private lemma summable_norm_signedRestrictedSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦
      ‖((PowerSeries.coeff n (signedRestrictedSeries A) : ℤ) : ℝ) * x ^ n‖) :=
  summable_norm_of_le_card_partition hx fun n ↦ by
    rw [coeff_signedRestrictedSeries, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact (abs_sub_le_of_add_eq (evenRestrictedCount_add_oddRestrictedCount A n)).trans
      (Nat.cast_le.mpr (restrictedCount_le_card_partition A n))

private lemma summable_norm_signedDistinctSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦
      ‖((PowerSeries.coeff n (signedDistinctSeries A) : ℤ) : ℝ) * x ^ n‖) :=
  summable_norm_of_le_card_partition hx fun n ↦ by
    rw [coeff_signedDistinctSeries, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact (abs_sub_le_of_add_eq (evenDistinctCount_add_oddDistinctCount A n)).trans
      (Nat.cast_le.mpr
        ((distinctCount_le_restrictedCount A n).trans (restrictedCount_le_card_partition A n)))

private lemma summable_norm_tauSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (tauSeries A) : ℤ) : ℝ) * x ^ n‖) :=
  summable_norm_of_le_pow 1 hx fun n ↦ by
    rw [coeff_tauSeries, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), pow_one]
    exact Nat.cast_le.mpr (tauOn_le_self A n)

private lemma summable_norm_tauSignedSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (tauSignedSeries A) : ℤ) : ℝ) * x ^ n‖) :=
  summable_norm_of_le_pow 1 hx fun n ↦ by
    rw [coeff_tauSignedSeries, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, pow_one]
    exact Nat.cast_le.mpr ((natAbs_tauSignedOn_le_tauOn A n).trans (tauOn_le_self A n))

private lemma pred_injective_on_pos {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    Function.Injective (fun a : A ↦ (a : ℕ) - 1) := fun a b hab ↦ by
  have ha := hA a.1 a.2
  have hb := hA b.1 b.2
  exact Subtype.ext (by dsimp only at hab; omega)

private lemma tprod_subtype_eq_tprod_nat (A : Set ℕ) (hA : ∀ a ∈ A, 0 < a)
    [DecidablePred (· ∈ A)] (f : ℕ → ℝ) :
    (∏' a : A, f (a : ℕ)) = ∏' k : ℕ, if k + 1 ∈ A then f (k + 1) else 1 := by
  have hi := pred_injective_on_pos hA
  have hsupp : Function.mulSupport (fun k : ℕ ↦ if k + 1 ∈ A then f (k + 1) else 1) ⊆
      Set.range (fun a : A ↦ (a : ℕ) - 1) := fun k hk ↦ by
    rw [Function.mem_mulSupport] at hk
    by_contra hnot
    exact hk (ite_eq_right fun hmem ↦ hnot ⟨⟨k + 1, hmem⟩, Nat.add_sub_cancel k 1⟩)
  rw [← hi.tprod_eq hsupp]
  refine tprod_congr fun a ↦ ?_
  rw [Nat.sub_add_cancel (hA a.1 a.2), ite_eq_left a.2]

private lemma multipliable_subtype_iff_nat (A : Set ℕ) (hA : ∀ a ∈ A, 0 < a)
    [DecidablePred (· ∈ A)] (f : ℕ → ℝ) :
    Multipliable (fun a : A ↦ f (a : ℕ)) ↔
      Multipliable (fun k : ℕ ↦ if k + 1 ∈ A then f (k + 1) else 1) := by
  have hi := pred_injective_on_pos hA
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun a : A ↦ (a : ℕ) - 1) →
      (if k + 1 ∈ A then f (k + 1) else 1) = 1 := fun k hnot ↦
    ite_eq_right fun hmem ↦ hnot ⟨⟨k + 1, hmem⟩, Nat.add_sub_cancel k 1⟩
  have hcomp : (fun a : A ↦ f (a : ℕ)) =
      (fun k : ℕ ↦ if k + 1 ∈ A then f (k + 1) else 1) ∘ (fun a : A ↦ (a : ℕ) - 1) := by
    funext a
    simp only [Function.comp_apply, Nat.sub_add_cancel (hA a.1 a.2), ite_eq_left a.2]
  rw [hcomp]
  exact hi.multipliable_iff hsupp

private lemma prod_filter_Icc_eq_prod_range (A : Set ℕ) [DecidablePred (· ∈ A)]
    (f : ℕ → ℝ) (N : ℕ) :
    (∏ a ∈ (Finset.Icc 1 N).filter (· ∈ A), f a) =
      ∏ k ∈ Finset.range N, if k + 1 ∈ A then f (k + 1) else 1 := by
  rw [Finset.prod_filter]
  refine Finset.prod_bij (fun a _ ↦ a - 1) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_)
    (fun k hk ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at ha₁ ha₂; omega
  · rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel k 1⟩
  · rw [Finset.mem_Icc] at ha; rw [Nat.sub_add_cancel ha.1]

private lemma restrictedFinset_filter_Icc_eq (A : Set ℕ) [DecidablePred (· ∈ A)]
    {n N : ℕ} (hn : n ≤ N) :
    restrictedFinset (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) n =
      restrictedFinset A n := by
  ext p
  simp only [mem_restrictedFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h a ha ↦ (h a ha).2, fun h a ha ↦
    ⟨⟨p.parts_pos ha, (p.le_of_mem_parts ha).trans hn⟩, h a ha⟩⟩

private lemma coe_insert_sdiff_self {s : ℕ} {S : Finset ℕ} (hs : s ∉ S) :
    ((insert s S : Finset ℕ) : Set ℕ) \ {s} = (S : Set ℕ) := by
  ext a
  simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_coe]
  exact ⟨fun h ↦ h.1.elim (fun heq ↦ absurd heq h.2) id,
    fun ha ↦ ⟨Or.inr ha, fun h ↦ hs (h ▸ ha)⟩⟩

private lemma tsum_eq_tprod_of_filter_Icc {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1)
    (c : Set ℕ → ℕ → ℕ) (f : ℕ → ℝ)
    (hbound : ∀ B n, c B n ≤ Fintype.card (Nat.Partition n))
    (hagree : ∀ [DecidablePred (· ∈ A)], ∀ {n N}, n ≤ N →
      c (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) n = c A n)
    (hfin : ∀ S : Finset ℕ, (∀ a ∈ S, 0 < a) →
      (∑' n : ℕ, (c (S : Set ℕ) n : ℝ) * x ^ n) = ∏ a ∈ S, f a)
    (hmult : Multipliable (fun a : A ↦ f (a : ℕ))) :
    (∑' n : ℕ, (c A n : ℝ) * x ^ n) = ∏' a : A, f (a : ℕ) := by
  classical
  have htend_sum : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ,
        (c (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) n : ℝ) * x ^ n)
      atTop (𝓝 (∑' n : ℕ, (c A n : ℝ) * x ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_card_partition_mul_abs_pow hx)
      (fun n ↦ ?_) (Eventually.of_forall fun N n ↦ ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      rw [hagree hN]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbound _ n)) (pow_nonneg (abs_nonneg x) n)
  have hmult_nat := (multipliable_subtype_iff_nat A hA f).mp hmult
  have htend_prod : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, if k + 1 ∈ A then f (k + 1) else 1)
      atTop (𝓝 (∏' a : A, f (a : ℕ))) := by
    rw [tprod_subtype_eq_tprod_nat A hA f]
    exact hmult_nat.hasProd.tendsto_prod_nat
  have heq : (fun N : ℕ ↦ ∑' n : ℕ,
      (c (((Finset.Icc 1 N).filter (· ∈ A) : Finset ℕ) : Set ℕ) n : ℝ) * x ^ n) =
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N, if k + 1 ∈ A then f (k + 1) else 1) := by
    funext N
    rw [hfin _ (fun a ha ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1),
      prod_filter_Icc_eq_prod_range A f N]
  rw [heq] at htend_sum
  exact tendsto_nhds_unique htend_sum htend_prod

/-! ### Partition Euler product generating functions on `|x| < 1` -/

/-- Summability of $\sum_{n=0}^{\infty} p_A(n) x^n$ on $|x| < 1$. -/
theorem summable_restrictedCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (restrictedCount A n : ℝ) * x ^ n) := by
  simpa only [coeff_restrictedSeries, Int.cast_natCast] using
    (summable_norm_restrictedSeries A hx).of_norm

/-- Summability of $\sum_{n=0}^{\infty} q_A(n) x^n$ on $|x| < 1$. -/
theorem summable_distinctCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (distinctCount A n : ℝ) * x ^ n) := by
  simpa only [coeff_distinctSeries, Int.cast_natCast] using
    (summable_norm_distinctSeries A hx).of_norm

/-- Summability of $\sum_{n=0}^{\infty} (p_A^e(n) - p_A^o(n)) x^n$ on $|x| < 1$. -/
theorem summable_signedRestrictedCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦
      ((evenRestrictedCount A n : ℝ) - (oddRestrictedCount A n : ℝ)) * x ^ n) := by
  simpa only [coeff_signedRestrictedSeries, Int.cast_sub, Int.cast_natCast] using
    (summable_norm_signedRestrictedSeries A hx).of_norm

/-- Summability of $\sum_{n=0}^{\infty} (q_A^e(n) - q_A^o(n)) x^n$ on $|x| < 1$. -/
theorem summable_signedDistinctCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦
      ((evenDistinctCount A n : ℝ) - (oddDistinctCount A n : ℝ)) * x ^ n) := by
  simpa only [coeff_signedDistinctSeries, Int.cast_sub, Int.cast_natCast] using
    (summable_norm_signedDistinctSeries A hx).of_norm

/-- Unconditional convergence of $\prod_{a \in A} (1 - x^a)$ on $|x| < 1$. -/
theorem multipliable_one_sub_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Multipliable (fun a : A ↦ 1 - x ^ (a : ℕ)) :=
  multipliable_one_sub_of_summable (summable_norm_pow_subtype A hx)

/-- Unconditional convergence of $\prod_{a \in A} (1 + x^a)$ on $|x| < 1$. -/
theorem multipliable_one_add_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Multipliable (fun a : A ↦ 1 + x ^ (a : ℕ)) :=
  multipliable_one_add_of_summable (summable_norm_pow_subtype A hx)

private lemma tprod_one_sub_pow_ne_zero {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∏' a : A, (1 - x ^ (a : ℕ))) ≠ 0 := by
  have h := tprod_one_add_ne_zero_of_summable (f := fun a : A ↦ -(x ^ (a : ℕ)))
    (fun a ↦ by rw [← sub_eq_add_neg]; exact one_sub_pow_ne_zero hx (hA a.1 a.2))
    (by simpa only [norm_neg] using summable_norm_pow_subtype A hx)
  simpa only [← sub_eq_add_neg] using h

private lemma tprod_one_add_pow_ne_zero {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∏' a : A, (1 + x ^ (a : ℕ))) ≠ 0 :=
  tprod_one_add_ne_zero_of_summable (f := fun a : A ↦ x ^ (a : ℕ))
    (fun a ↦ one_add_pow_ne_zero hx (hA a.1 a.2)) (summable_norm_pow_subtype A hx)

/-- Unconditional convergence of $\prod_{a \in A} (1 - x^a)^{-1}$ on $|x| < 1$. -/
theorem multipliable_inv_one_sub_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    Multipliable (fun a : A ↦ (1 - x ^ (a : ℕ))⁻¹) :=
  ((multipliable_one_sub_pow A hx).hasProd.inv₀ (tprod_one_sub_pow_ne_zero hA hx)).multipliable

/-- Unconditional convergence of $\prod_{a \in A} (1 + x^a)^{-1}$ on $|x| < 1$. -/
theorem multipliable_inv_one_add_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    Multipliable (fun a : A ↦ (1 + x ^ (a : ℕ))⁻¹) :=
  ((multipliable_one_add_pow A hx).hasProd.inv₀ (tprod_one_add_pow_ne_zero hA hx)).multipliable

private lemma tsum_restrictedCount_finset {S : Finset ℕ} (hS : ∀ a ∈ S, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (restrictedCount (S : Set ℕ) n : ℝ) * x ^ n) =
      ∏ a ∈ S, (1 - x ^ a)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Finset.prod_empty, tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  | @insert s S hs ih =>
    have hs0 : 0 < s := hS s (Finset.mem_insert_self s S)
    have hS0 : ∀ a ∈ S, 0 < a := fun a ha ↦ hS a (Finset.mem_insert_of_mem ha)
    have hser := restrictedSeries_mul_one_sub_X_pow (A := (insert s S : Finset ℕ))
      (Finset.mem_coe.mpr (Finset.mem_insert_self s S)) hs0
    rw [coe_insert_sdiff_self hs] at hser
    have hg_norm : Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n (1 - PowerSeries.X ^ s : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n‖) := by
      refine summable_of_ne_finset_zero (s := {0, s}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
        ite_eq_right hn.1, ite_eq_right hn.2, sub_self, Int.cast_zero, zero_mul, norm_zero]
    have hcauchy := (cauchy_tsum_mul_pow hser (summable_norm_restrictedSeries _ hx) hg_norm).2
    have h1sub :
        (∑' n : ℕ, ((PowerSeries.coeff n (1 - PowerSeries.X ^ s : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n) =
          1 - x ^ s := by
      rw [tsum_eq_sum (s := {0, s})]
      · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ s)]; simp [hs0.ne']; ring
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
          ite_eq_right hn.1, ite_eq_right hn.2, sub_self, Int.cast_zero, zero_mul]
    simp only [coeff_restrictedSeries, Int.cast_natCast] at hcauchy
    rw [h1sub, ih hS0] at hcauchy
    rw [Finset.prod_insert hs]
    have hne : 1 - x ^ s ≠ 0 := one_sub_pow_ne_zero hx hs0
    calc (∑' n : ℕ, (restrictedCount ((insert s S : Finset ℕ) : Set ℕ) n : ℝ) * x ^ n)
        = (1 - x ^ s)⁻¹ *
            ((∑' n : ℕ, (restrictedCount ((insert s S : Finset ℕ) : Set ℕ) n : ℝ) * x ^ n) *
              (1 - x ^ s)) := by field_simp [hne]
      _ = (1 - x ^ s)⁻¹ * ∏ a ∈ S, (1 - x ^ a)⁻¹ := by rw [← hcauchy]

private lemma tsum_distinctCount_finset {S : Finset ℕ} (hS : ∀ a ∈ S, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (distinctCount (S : Set ℕ) n : ℝ) * x ^ n) = ∏ a ∈ S, (1 + x ^ a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Finset.prod_empty, tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  | @insert s S hs ih =>
    have hs0 : 0 < s := hS s (Finset.mem_insert_self s S)
    have hS0 : ∀ a ∈ S, 0 < a := fun a ha ↦ hS a (Finset.mem_insert_of_mem ha)
    have hser := (distinctSeries_eq_one_add_X_pow_mul (A := (insert s S : Finset ℕ))
      (Finset.mem_coe.mpr (Finset.mem_insert_self s S)) hs0).symm
    rw [coe_insert_sdiff_self hs] at hser
    have hf_norm : Summable (fun n : ℕ ↦
        ‖((PowerSeries.coeff n (1 + PowerSeries.X ^ s : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n‖) := by
      refine summable_of_ne_finset_zero (s := {0, s}) fun n hn ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
        ite_eq_right hn.1, ite_eq_right hn.2, add_zero, Int.cast_zero, zero_mul, norm_zero]
    have hcauchy := (cauchy_tsum_mul_pow hser hf_norm (summable_norm_distinctSeries _ hx)).2
    have h1add :
        (∑' n : ℕ, ((PowerSeries.coeff n (1 + PowerSeries.X ^ s : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n) =
          1 + x ^ s := by
      rw [tsum_eq_sum (s := {0, s})]
      · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ s)]; simp [hs0.ne']
      · intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
          ite_eq_right hn.1, ite_eq_right hn.2, add_zero, Int.cast_zero, zero_mul]
    simp only [coeff_distinctSeries, Int.cast_natCast] at hcauchy
    rw [hcauchy, h1add, ih hS0, Finset.prod_insert hs]

/-- Analytic Euler product for `A`-restricted partitions on $|x| < 1$:
$\sum_{n=0}^{\infty} p_A(n) x^n = \prod_{a \in A} (1 - x^a)^{-1}$. -/
theorem tsum_restrictedCount_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (restrictedCount A n : ℝ) * x ^ n) = ∏' a : A, (1 - x ^ (a : ℕ))⁻¹ :=
  tsum_eq_tprod_of_filter_Icc hA hx restrictedCount (fun a ↦ (1 - x ^ a)⁻¹)
    restrictedCount_le_card_partition
    (fun hn ↦ by rw [← card_restrictedFinset, ← card_restrictedFinset,
      restrictedFinset_filter_Icc_eq A hn])
    (fun _ hS ↦ tsum_restrictedCount_finset hS hx)
    (multipliable_inv_one_sub_pow hA hx)

/-- Analytic Euler product for `A`-restricted distinct partitions on $|x| < 1$:
$\sum_{n=0}^{\infty} q_A(n) x^n = \prod_{a \in A} (1 + x^a)$. -/
theorem tsum_distinctCount_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (distinctCount A n : ℝ) * x ^ n) = ∏' a : A, (1 + x ^ (a : ℕ)) :=
  tsum_eq_tprod_of_filter_Icc hA hx distinctCount (fun a ↦ 1 + x ^ a)
    (fun B n ↦ (distinctCount_le_restrictedCount B n).trans (restrictedCount_le_card_partition B n))
    (fun hn ↦ by rw [distinctCount_def, distinctCount_def, distinctFinset_def, distinctFinset_def,
      restrictedFinset_filter_Icc_eq A hn])
    (fun _ hS ↦ tsum_distinctCount_finset hS hx)
    (multipliable_one_add_pow A hx)

/-- Analytic Euler product for parity-signed `A`-restricted partitions on $|x| < 1$:
$\sum_{n=0}^{\infty} (p_A^e(n) - p_A^o(n)) x^n = \prod_{a \in A} (1 + x^a)^{-1}$. -/
theorem tsum_signedRestrictedCount_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((evenRestrictedCount A n : ℝ) - (oddRestrictedCount A n : ℝ)) * x ^ n) =
      ∏' a : A, (1 + x ^ (a : ℕ))⁻¹ := by
  have hcauchy := (cauchy_tsum_mul_pow (distinctSeries_mul_signedRestrictedSeries A)
    (summable_norm_distinctSeries A hx) (summable_norm_signedRestrictedSeries A hx)).2
  rw [tsum_coeff_one_mul_pow] at hcauchy
  simp only [coeff_distinctSeries, coeff_signedRestrictedSeries, Int.cast_sub,
    Int.cast_natCast] at hcauchy
  rw [tsum_distinctCount_mul_pow hA hx] at hcauchy
  have hinv : (∏' a : A, (1 + x ^ (a : ℕ)))⁻¹ = ∏' a : A, (1 + x ^ (a : ℕ))⁻¹ :=
    ((multipliable_one_add_pow A hx).hasProd.inv₀ (tprod_one_add_pow_ne_zero hA hx)).tprod_eq.symm
  rw [← hinv]
  exact eq_inv_of_mul_eq_one_right hcauchy.symm

/-- Analytic Euler product for parity-signed `A`-restricted distinct partitions on $|x| < 1$:
$\sum_{n=0}^{\infty} (q_A^e(n) - q_A^o(n)) x^n = \prod_{a \in A} (1 - x^a)$. -/
theorem tsum_signedDistinctCount_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((evenDistinctCount A n : ℝ) - (oddDistinctCount A n : ℝ)) * x ^ n) =
      ∏' a : A, (1 - x ^ (a : ℕ)) := by
  have hcauchy := (cauchy_tsum_mul_pow (restrictedSeries_mul_signedDistinctSeries A)
    (summable_norm_restrictedSeries A hx) (summable_norm_signedDistinctSeries A hx)).2
  rw [tsum_coeff_one_mul_pow] at hcauchy
  simp only [coeff_restrictedSeries, coeff_signedDistinctSeries, Int.cast_sub,
    Int.cast_natCast] at hcauchy
  rw [tsum_restrictedCount_mul_pow hA hx] at hcauchy
  have hinv : (∏' a : A, (1 - x ^ (a : ℕ)))⁻¹ = ∏' a : A, (1 - x ^ (a : ℕ))⁻¹ :=
    ((multipliable_one_sub_pow A hx).hasProd.inv₀ (tprod_one_sub_pow_ne_zero hA hx)).tprod_eq.symm
  rw [← hinv] at hcauchy
  calc (∑' n : ℕ, ((evenDistinctCount A n : ℝ) - (oddDistinctCount A n : ℝ)) * x ^ n)
      = ((∏' a : A, (1 - x ^ (a : ℕ)))⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right hcauchy.symm
    _ = ∏' a : A, (1 - x ^ (a : ℕ)) := inv_inv _

/-! ### Lambert series for restricted divisor functions on `|x| < 1` -/

private lemma hasSum_lambert_row {a : ℕ} (ha0 : 0 < a) {x s : ℝ} (hx : |x| < 1) (hs : |s| = 1)
    (c : ℝ) :
    HasSum (fun k : ℕ ↦ c * s ^ k * x ^ ((k + 1) * a)) (c * x ^ a / (1 - s * x ^ a)) := by
  have hlt : |s * x ^ a| < 1 := by
    rw [abs_mul, hs, one_mul, abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx ha0.ne'
  have hg := (hasSum_geometric_of_abs_lt_one hlt).mul_left (c * x ^ a)
  rw [← div_eq_mul_inv] at hg
  refine hg.congr_fun fun k ↦ ?_
  rw [mul_pow, ← pow_mul, show (k + 1) * a = a + a * k by ring, pow_add]; ring

private lemma summable_lambert_core {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1)
    (w : ℕ → ℝ) (hw : ∀ a ∈ A, |w a| ≤ (a : ℝ)) (s : ℝ) (hs : |s| = 1) :
    Summable (fun a : A ↦ w a * x ^ (a : ℕ) / (1 - s * x ^ (a : ℕ))) ∧
      (∑' n : ℕ,
          (∑ a ∈ n.divisors, @ite ℝ (a ∈ A) (Classical.propDecidable _)
            (w a * s ^ (n / a - 1)) 0) * x ^ n) =
        ∑' a : A, w a * x ^ (a : ℕ) / (1 - s * x ^ (a : ℕ)) := by
  classical
  let F : A × ℕ → ℝ := fun p ↦ w p.1 * s ^ p.2 * x ^ ((p.2 + 1) * (p.1 : ℕ))
  let G : A × ℕ → ℝ := fun p ↦ (p.1 : ℝ) * |x| ^ ((p.2 + 1) * (p.1 : ℕ))
  have hrow_F : ∀ a : A, HasSum (fun k : ℕ ↦ F (a, k))
      (w a * x ^ (a : ℕ) / (1 - s * x ^ (a : ℕ))) := fun a ↦
    hasSum_lambert_row (hA a.1 a.2) hx hs (w a)
  have hrow_G : ∀ a : A, HasSum (fun k : ℕ ↦ G (a, k))
      ((a : ℝ) * |x| ^ (a : ℕ) / (1 - |x| ^ (a : ℕ))) := fun a ↦ by
    simpa only [G, one_pow, mul_one, one_mul] using
      hasSum_lambert_row (hA a.1 a.2) (by rwa [abs_abs]) (by norm_num : |(1 : ℝ)| = 1) (a : ℝ)
  have hdom_nat : Summable (fun n : ℕ ↦ (n : ℝ) * |x| ^ n / (1 - |x|)) := by
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_abs] : ‖|x|‖ < 1)).div_const (1 - |x|)
  have hdom_sub : Summable (fun a : A ↦ (a : ℝ) * |x| ^ (a : ℕ) / (1 - |x|)) :=
    hdom_nat.comp_injective Subtype.val_injective
  have hG_outer : Summable (fun a : A ↦ ∑' k : ℕ, G (a, k)) := by
    refine hdom_sub.of_nonneg_of_le (fun a ↦ tsum_nonneg fun k ↦ by positivity) fun a ↦ ?_
    rw [(hrow_G a).tsum_eq]
    have hle : |x| ^ (a : ℕ) ≤ |x| := pow_le_of_le_one (abs_nonneg x) hx.le (hA a.1 a.2).ne'
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hx) (by linarith)
  have hG_summ : Summable G :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨fun a ↦ (hrow_G a).summable, hG_outer⟩
  have hF_summ : Summable F := by
    refine hG_summ.of_norm_bounded fun p ↦ ?_
    dsimp only [F, G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, hs, one_pow, mul_one, abs_pow]
    exact mul_le_mul_of_nonneg_right (hw p.1 p.1.2) (pow_nonneg (abs_nonneg x) _)
  have houter_F : Summable (fun a : A ↦ w a * x ^ (a : ℕ) / (1 - s * x ^ (a : ℕ))) := by
    refine hdom_sub.of_norm_bounded fun a ↦ ?_
    have hle_pow : |x| ^ (a : ℕ) ≤ |x| := pow_le_of_le_one (abs_nonneg x) hx.le (hA a.1 a.2).ne'
    have hden : 1 - |x| ≤ |1 - s * x ^ (a : ℕ)| := by
      have h1 : |s * x ^ (a : ℕ)| = |x| ^ (a : ℕ) := by rw [abs_mul, hs, one_mul, abs_pow]
      have h2 := abs_sub_abs_le_abs_sub (1 : ℝ) (s * x ^ (a : ℕ))
      rw [abs_one, h1] at h2; linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
    calc |w a| * |x| ^ (a : ℕ) / |1 - s * x ^ (a : ℕ)|
        ≤ (a : ℝ) * |x| ^ (a : ℕ) / |1 - s * x ^ (a : ℕ)| :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hw a.1 a.2) (pow_nonneg (abs_nonneg x) _)) (abs_nonneg _)
      _ ≤ (a : ℝ) * |x| ^ (a : ℕ) / (1 - |x|) :=
          div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hx) hden
  have htsum_a : ∑' p : A × ℕ, F p = ∑' a : A, w a * x ^ (a : ℕ) / (1 - s * x ^ (a : ℕ)) := by
    rw [hF_summ.tsum_prod' fun a ↦ (hrow_F a).summable]
    exact tsum_congr fun a ↦ (hrow_F a).tsum_eq
  let e : (Σ n : ℕ, {a : ℕ // a ∈ n.divisors.filter (· ∈ A)}) ≃ A × ℕ :=
    { toFun := fun q ↦ (⟨q.2.1, (Finset.mem_filter.mp q.2.2).2⟩, q.1 / q.2.1 - 1)
      invFun := fun p ↦
        ⟨(p.2 + 1) * (p.1 : ℕ), ⟨p.1.1, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨⟨p.2 + 1, by ring⟩,
            (Nat.mul_pos (Nat.succ_pos _) (hA p.1.1 p.1.2)).ne'⟩, p.1.2⟩⟩⟩
      left_inv := fun ⟨n, ⟨a, ha⟩⟩ ↦ by
        have hdvd := Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1
        have hpos : 0 < n / a := Nat.div_pos
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hdvd.2) hdvd.1) (hA a (Finset.mem_filter.mp ha).2)
        have hmul : (n / a - 1 + 1) * a = n := by
          rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hdvd.1]
        exact Sigma.ext hmul ((Subtype.heq_iff_coe_eq fun k ↦ by dsimp only; rw [hmul]).mpr rfl)
      right_inv := fun ⟨⟨a, haA⟩, k⟩ ↦ by
        ext
        · rfl
        · dsimp only; rw [Nat.mul_div_cancel _ (hA a haA), Nat.add_sub_cancel] }
  have htsum_sig :
      (∑' p : A × ℕ, F p) =
        ∑' n : ℕ, ∑' a : {a : ℕ // a ∈ n.divisors.filter (· ∈ A)}, F (e ⟨n, a⟩) := by
    rw [← e.tsum_eq F]
    exact (hF_summ.comp_injective e.injective).tsum_sigma' fun n ↦ (hasSum_fintype _).summable
  refine ⟨houter_F, ?_⟩
  rw [← htsum_a, htsum_sig]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  have hrhs : (∑ b : {a : ℕ // a ∈ n.divisors.filter (· ∈ A)}, F (e ⟨n, b⟩)) =
      ∑ a ∈ n.divisors.filter (· ∈ A), w a * s ^ (n / a - 1) * x ^ ((n / a - 1 + 1) * a) := by
    rw [← Finset.sum_coe_sort (n.divisors.filter (· ∈ A))]; rfl
  rw [hrhs]
  have hfilt :
      (∑ a ∈ n.divisors, @ite ℝ (a ∈ A) (Classical.propDecidable _)
        (w a * s ^ (n / a - 1)) 0) =
        ∑ a ∈ n.divisors.filter (· ∈ A), w a * s ^ (n / a - 1) := by
    rw [Finset.sum_filter]
  rw [hfilt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hdvd := Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1
  have hpos : 0 < n / a := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hdvd.2) hdvd.1) (hA a (Finset.mem_filter.mp ha).2)
  rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel hdvd.1]

/-- Summability of $\sum_{n=0}^{\infty} \tau_A(n) x^n$ on $|x| < 1$. -/
theorem summable_tauOn_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (tauOn A n : ℝ) * x ^ n) := by
  simpa only [coeff_tauSeries, Int.cast_natCast] using (summable_norm_tauSeries A hx).of_norm

/-- Summability of $\sum_{a \in A} \frac{x^a}{1 - x^a}$ on $|x| < 1$. -/
theorem summable_pow_div_one_sub_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    Summable (fun a : A ↦ x ^ (a : ℕ) / (1 - x ^ (a : ℕ))) := by
  simpa only [one_mul] using (summable_lambert_core hA hx (fun _ ↦ 1)
    (fun a ha ↦ by rw [abs_one]; exact_mod_cast hA a ha) 1 (by norm_num)).1

/-- Lambert series for $\tau_A$ on $|x| < 1$:
$\sum_{n=0}^{\infty} \tau_A(n) x^n = \sum_{a \in A} \frac{x^a}{1 - x^a}$. -/
theorem tsum_tauOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (tauOn A n : ℝ) * x ^ n) = ∑' a : A, x ^ (a : ℕ) / (1 - x ^ (a : ℕ)) := by
  have h := (summable_lambert_core hA hx (fun _ ↦ 1)
    (fun a ha ↦ by rw [abs_one]; exact_mod_cast hA a ha) 1 (by norm_num)).2
  simp only [one_pow, one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ congrArg (· * x ^ n) ?_
  rw [tauOn_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

/-- Positive-index Lambert series for $\tau_A$ on $|x| < 1$:
$\sum_{n=1}^{\infty} \tau_A(n) x^n = \sum_{a \in A} \frac{x^a}{1 - x^a}$. -/
theorem tsum_pnat_tauOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (tauOn A n : ℝ) * x ^ (n : ℕ)) = ∑' a : A, x ^ (a : ℕ) / (1 - x ^ (a : ℕ)) := by
  rw [tsum_pnat_eq_tsum_of_zero (summable_tauOn_mul_pow A hx) (by simp)]
  exact tsum_tauOn_mul_pow hA hx

/-- Summability of $\sum_{n=0}^{\infty} \sigma_A(n) x^n$ on $|x| < 1$. -/
theorem summable_sigmaOn_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (sigmaOn A n : ℝ) * x ^ n) :=
  (summable_norm_of_le_pow 2 hx fun n ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _), sq]; exact_mod_cast sigmaOn_le_sq A n).of_norm

/-- Summability of $\sum_{a \in A} \frac{a x^a}{1 - x^a}$ on $|x| < 1$. -/
theorem summable_mul_pow_div_one_sub_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun a : A ↦ (a : ℝ) * x ^ (a : ℕ) / (1 - x ^ (a : ℕ))) := by
  simpa only [one_mul] using (summable_lambert_core hA hx (fun a ↦ (a : ℝ))
    (fun a _ ↦ by rw [abs_of_nonneg (Nat.cast_nonneg a)]) 1 (by norm_num)).1

/-- Lambert series for $\sigma_A$ on $|x| < 1$:
$\sum_{n=0}^{\infty} \sigma_A(n) x^n = \sum_{a \in A} \frac{a x^a}{1 - x^a}$. -/
theorem tsum_sigmaOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (sigmaOn A n : ℝ) * x ^ n) =
      ∑' a : A, (a : ℝ) * x ^ (a : ℕ) / (1 - x ^ (a : ℕ)) := by
  have h := (summable_lambert_core hA hx (fun a ↦ (a : ℝ))
    (fun a _ ↦ by rw [abs_of_nonneg (Nat.cast_nonneg a)]) 1 (by norm_num)).2
  simp only [one_pow, mul_one, one_mul] at h
  rw [← h]
  refine tsum_congr fun n ↦ congrArg (· * x ^ n) ?_
  rw [sigmaOn_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

/-- Positive-index Lambert series for $\sigma_A$ on $|x| < 1$:
$\sum_{n=1}^{\infty} \sigma_A(n) x^n = \sum_{a \in A} \frac{a x^a}{1 - x^a}$. -/
theorem tsum_pnat_sigmaOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (sigmaOn A n : ℝ) * x ^ (n : ℕ)) =
      ∑' a : A, (a : ℝ) * x ^ (a : ℕ) / (1 - x ^ (a : ℕ)) := by
  rw [tsum_pnat_eq_tsum_of_zero (summable_sigmaOn_mul_pow A hx) (by simp)]
  exact tsum_sigmaOn_mul_pow hA hx

/-- Summability of $\sum_{n=0}^{\infty} \tau_A^s(n) x^n$ on $|x| < 1$. -/
theorem summable_tauSignedOn_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (tauSignedOn A n : ℝ) * x ^ n) := by
  simpa only [coeff_tauSignedSeries] using (summable_norm_tauSignedSeries A hx).of_norm

/-- Summability of $\sum_{a \in A} \frac{x^a}{1 + x^a}$ on $|x| < 1$. -/
theorem summable_pow_div_one_add_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    Summable (fun a : A ↦ x ^ (a : ℕ) / (1 + x ^ (a : ℕ))) := by
  simpa only [one_mul, neg_one_mul, sub_neg_eq_add] using (summable_lambert_core hA hx (fun _ ↦ 1)
    (fun a ha ↦ by rw [abs_one]; exact_mod_cast hA a ha) (-1) (by norm_num)).1

/-- Alternating Lambert series for $\tau_A^s$ on $|x| < 1$:
$\sum_{n=0}^{\infty} \tau_A^s(n) x^n = \sum_{a \in A} \frac{x^a}{1 + x^a}$. -/
theorem tsum_tauSignedOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (tauSignedOn A n : ℝ) * x ^ n) = ∑' a : A, x ^ (a : ℕ) / (1 + x ^ (a : ℕ)) := by
  have h := (summable_lambert_core hA hx (fun _ ↦ 1)
    (fun a ha ↦ by rw [abs_one]; exact_mod_cast hA a ha) (-1) (by norm_num)).2
  simp only [one_mul, neg_one_mul, sub_neg_eq_add] at h
  rw [← h]
  refine tsum_congr fun n ↦ congrArg (· * x ^ n) ?_
  rw [tauSignedOn_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

/-- Positive-index alternating Lambert series for $\tau_A^s$ on $|x| < 1$:
$\sum_{n=1}^{\infty} \tau_A^s(n) x^n = \sum_{a \in A} \frac{x^a}{1 + x^a}$. -/
theorem tsum_pnat_tauSignedOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (tauSignedOn A n : ℝ) * x ^ (n : ℕ)) =
      ∑' a : A, x ^ (a : ℕ) / (1 + x ^ (a : ℕ)) := by
  rw [tsum_pnat_eq_tsum_of_zero (summable_tauSignedOn_mul_pow A hx) (by simp)]
  exact tsum_tauSignedOn_mul_pow hA hx

/-- Summability of $\sum_{n=0}^{\infty} \sigma_A^s(n) x^n$ on $|x| < 1$. -/
theorem summable_sigmaSignedOn_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (sigmaSignedOn A n : ℝ) * x ^ n) :=
  (summable_norm_of_le_pow 2 hx fun n ↦ by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, sq]
    exact_mod_cast (natAbs_sigmaSignedOn_le_sigmaOn A n).trans (sigmaOn_le_sq A n)).of_norm

/-- Summability of $\sum_{a \in A} \frac{a x^a}{1 + x^a}$ on $|x| < 1$. -/
theorem summable_mul_pow_div_one_add_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun a : A ↦ (a : ℝ) * x ^ (a : ℕ) / (1 + x ^ (a : ℕ))) := by
  simpa only [neg_one_mul, sub_neg_eq_add] using (summable_lambert_core hA hx (fun a ↦ (a : ℝ))
    (fun a _ ↦ by rw [abs_of_nonneg (Nat.cast_nonneg a)]) (-1) (by norm_num)).1

/-- Alternating Lambert series for $\sigma_A^s$ on $|x| < 1$:
$\sum_{n=0}^{\infty} \sigma_A^s(n) x^n = \sum_{a \in A} \frac{a x^a}{1 + x^a}$. -/
theorem tsum_sigmaSignedOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (sigmaSignedOn A n : ℝ) * x ^ n) =
      ∑' a : A, (a : ℝ) * x ^ (a : ℕ) / (1 + x ^ (a : ℕ)) := by
  have h := (summable_lambert_core hA hx (fun a ↦ (a : ℝ))
    (fun a _ ↦ by rw [abs_of_nonneg (Nat.cast_nonneg a)]) (-1) (by norm_num)).2
  simp only [neg_one_mul, sub_neg_eq_add] at h
  rw [← h]
  refine tsum_congr fun n ↦ congrArg (· * x ^ n) ?_
  rw [sigmaSignedOn_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha, mul_comm]

/-- Positive-index alternating Lambert series for $\sigma_A^s$ on $|x| < 1$:
$\sum_{n=1}^{\infty} \sigma_A^s(n) x^n = \sum_{a \in A} \frac{a x^a}{1 + x^a}$. -/
theorem tsum_pnat_sigmaSignedOn_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (sigmaSignedOn A n : ℝ) * x ^ (n : ℕ)) =
      ∑' a : A, (a : ℝ) * x ^ (a : ℕ) / (1 + x ^ (a : ℕ)) := by
  rw [tsum_pnat_eq_tsum_of_zero (summable_sigmaSignedOn_mul_pow A hx) (by simp)]
  exact tsum_sigmaSignedOn_mul_pow hA hx

/-- Divergence witness showing that without the factor $x^n$, the alternating divisor-count series
$\sum_{n=1}^{\infty} \tau_{\{1\}}^s(n)$ is not summable (since $\tau_{\{1\}}^s(n) = (-1)^{n-1}$
for all $n \ge 1$). -/
theorem not_summable_pnat_tauSignedOn_singleton_one :
    ¬ Summable (fun n : ℕ+ ↦ (tauSignedOn ({1} : Set ℕ) n : ℝ)) := by
  intro hs
  have h0 := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at h0
  have hev := h0 1 (by norm_num)
  rw [Filter.eventually_cofinite] at hev
  have hinf : ({n : ℕ+ | ¬ dist (tauSignedOn ({1} : Set ℕ) n : ℝ) 0 < 1}).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
    refine ⟨⟨(m : ℕ) + 1, Nat.succ_pos m⟩, ?_, ?_⟩
    · have hval : tauSignedOn ({1} : Set ℕ) ((m : ℕ) + 1) = (-1 : ℤ) ^ (m : ℕ) := by
        classical
        rw [tauSignedOn_def]
        have h1 : 1 ∈ ((m : ℕ) + 1).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
        rw [← Finset.add_sum_erase _ _ h1]
        have hrest : ∑ a ∈ ((m : ℕ) + 1).divisors.erase 1,
            @ite ℤ (a ∈ ({1} : Set ℕ)) (Classical.propDecidable _)
              ((-1 : ℤ) ^ (((m : ℕ) + 1) / a - 1)) 0 = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne : a ≠ 1 := (Finset.mem_erase.mp ha).1
          simp [hne]
        rw [hrest, add_zero]
        simp [Nat.div_one]
      change ¬ dist ((tauSignedOn ({1} : Set ℕ) ((m : ℕ) + 1) : ℤ) : ℝ) 0 < 1
      rw [hval, Real.dist_eq, sub_zero, Int.cast_pow, Int.cast_neg, Int.cast_one,
        abs_pow, abs_neg, abs_one, one_pow]
      norm_num
    · exact Subtype.coe_lt_coe.mp (Nat.lt_succ_self m)
  exact hinf hev

/-- Divergence witness showing that without the factor $x^n$, the alternating divisor-sum series
$\sum_{n=1}^{\infty} \sigma_{\{1\}}^s(n)$ is not summable (since
$\sigma_{\{1\}}^s(n) = (-1)^{n-1}$ for all $n \ge 1$). -/
theorem not_summable_pnat_sigmaSignedOn_singleton_one :
    ¬ Summable (fun n : ℕ+ ↦ (sigmaSignedOn ({1} : Set ℕ) n : ℝ)) := by
  intro hs
  have h0 := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at h0
  have hev := h0 1 (by norm_num)
  rw [Filter.eventually_cofinite] at hev
  have hinf : ({n : ℕ+ | ¬ dist (sigmaSignedOn ({1} : Set ℕ) n : ℝ) 0 < 1}).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun m ↦ ?_
    refine ⟨⟨(m : ℕ) + 1, Nat.succ_pos m⟩, ?_, ?_⟩
    · have hval : sigmaSignedOn ({1} : Set ℕ) ((m : ℕ) + 1) = (-1 : ℤ) ^ (m : ℕ) := by
        classical
        rw [sigmaSignedOn_def]
        have h1 : 1 ∈ ((m : ℕ) + 1).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
        rw [← Finset.add_sum_erase _ _ h1]
        have hrest : ∑ a ∈ ((m : ℕ) + 1).divisors.erase 1,
            @ite ℤ (a ∈ ({1} : Set ℕ)) (Classical.propDecidable _)
              ((-1 : ℤ) ^ (((m : ℕ) + 1) / a - 1) * (a : ℤ)) 0 = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hne : a ≠ 1 := (Finset.mem_erase.mp ha).1
          simp [hne]
        rw [hrest, add_zero]
        simp [Nat.div_one]
      change ¬ dist ((sigmaSignedOn ({1} : Set ℕ) ((m : ℕ) + 1) : ℤ) : ℝ) 0 < 1
      rw [hval, Real.dist_eq, sub_zero, Int.cast_pow, Int.cast_neg, Int.cast_one,
        abs_pow, abs_neg, abs_one, one_pow]
      norm_num
    · exact Subtype.coe_lt_coe.mp (Nat.lt_succ_self m)
  exact hinf hev

/-! ### Analytic generating functions for `N_A^p` and `N_A^q` on `|x| < 1` -/

/-- Summability of $\sum_{n=0}^{\infty} N_A^p(n) x^n$ on $|x| < 1$. -/
theorem summable_numParts_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (numParts A n : ℝ) * x ^ n) := by
  have h := (cauchy_tsum_mul_pow (numPartsSeries_eq_restrictedSeries_mul_tauSeries A).symm
    (summable_norm_restrictedSeries A hx) (summable_norm_tauSeries A hx)).1
  simpa only [coeff_numPartsSeries, Int.cast_natCast] using h

/-- Analytic generating function for $N_A^p$ on $|x| < 1$:
$\sum_{n=0}^{\infty} N_A^p(n) x^n =
\left(\prod_{a \in A} (1 - x^a)^{-1}\right)\left(\sum_{b \in A} \frac{x^b}{1 - x^b}\right)$. -/
theorem tsum_numParts_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (numParts A n : ℝ) * x ^ n) =
      (∏' a : A, (1 - x ^ (a : ℕ))⁻¹) * (∑' b : A, x ^ (b : ℕ) / (1 - x ^ (b : ℕ))) := by
  have h := (cauchy_tsum_mul_pow (numPartsSeries_eq_restrictedSeries_mul_tauSeries A).symm
    (summable_norm_restrictedSeries A hx) (summable_norm_tauSeries A hx)).2
  simp only [coeff_numPartsSeries, coeff_restrictedSeries, coeff_tauSeries, Int.cast_natCast] at h
  rw [h, tsum_restrictedCount_mul_pow hA hx, tsum_tauOn_mul_pow hA hx]

/-- Positive-index analytic generating function for $N_A^p$ on $|x| < 1$:
$\sum_{n=1}^{\infty} N_A^p(n) x^n =
\left(\prod_{a \in A} (1 - x^a)^{-1}\right)\left(\sum_{b \in A} \frac{x^b}{1 - x^b}\right)$. -/
theorem tsum_pnat_numParts_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numParts A n : ℝ) * x ^ (n : ℕ)) =
      (∏' a : A, (1 - x ^ (a : ℕ))⁻¹) * (∑' b : A, x ^ (b : ℕ) / (1 - x ^ (b : ℕ))) := by
  rw [tsum_pnat_eq_tsum_of_zero (summable_numParts_mul_pow A hx) (by simp)]
  exact tsum_numParts_mul_pow hA hx

/-- Summability of $\sum_{n=0}^{\infty} N_A^q(n) x^n$ on $|x| < 1$. -/
theorem summable_numPartsDistinct_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (numPartsDistinct A n : ℝ) * x ^ n) := by
  have h := (cauchy_tsum_mul_pow
    (numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries A).symm
    (summable_norm_distinctSeries A hx) (summable_norm_tauSignedSeries A hx)).1
  simpa only [coeff_numPartsDistinctSeries, Int.cast_natCast] using h

/-- Analytic generating function for $N_A^q$ on $|x| < 1$:
$\sum_{n=0}^{\infty} N_A^q(n) x^n =
\left(\prod_{a \in A} (1 + x^a)\right)\left(\sum_{b \in A} \frac{x^b}{1 + x^b}\right)$. -/
theorem tsum_numPartsDistinct_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (numPartsDistinct A n : ℝ) * x ^ n) =
      (∏' a : A, (1 + x ^ (a : ℕ))) * (∑' b : A, x ^ (b : ℕ) / (1 + x ^ (b : ℕ))) := by
  have h := (cauchy_tsum_mul_pow
    (numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries A).symm
    (summable_norm_distinctSeries A hx) (summable_norm_tauSignedSeries A hx)).2
  simp only [coeff_numPartsDistinctSeries, coeff_distinctSeries, coeff_tauSignedSeries,
    Int.cast_natCast] at h
  rw [h, tsum_distinctCount_mul_pow hA hx, tsum_tauSignedOn_mul_pow hA hx]

/-- Positive-index analytic generating function for $N_A^q$ on $|x| < 1$:
$\sum_{n=1}^{\infty} N_A^q(n) x^n =
\left(\prod_{a \in A} (1 + x^a)\right)\left(\sum_{b \in A} \frac{x^b}{1 + x^b}\right)$. -/
theorem tsum_pnat_numPartsDistinct_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numPartsDistinct A n : ℝ) * x ^ (n : ℕ)) =
      (∏' a : A, (1 + x ^ (a : ℕ))) * (∑' b : A, x ^ (b : ℕ) / (1 + x ^ (b : ℕ))) := by
  rw [tsum_pnat_eq_tsum_of_zero (summable_numPartsDistinct_mul_pow A hx) (by simp)]
  exact tsum_numPartsDistinct_mul_pow hA hx

/-! ### Derived analytic product and recurrence identities on `|x| < 1` -/

/-- Analytic inversion identity for $N_A^p$ on $|x| < 1$:
$\left(\sum_{n=1}^{\infty} N_A^p(n) x^n\right)\left(\prod_{a \in A} (1 - x^a)\right) =
\sum_{b \in A} \frac{x^b}{1 - x^b}$. -/
theorem tsum_pnat_numParts_mul_tprod_one_sub {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numParts A n : ℝ) * x ^ (n : ℕ)) * (∏' a : A, (1 - x ^ (a : ℕ))) =
      ∑' b : A, x ^ (b : ℕ) / (1 - x ^ (b : ℕ)) := by
  have hne := tprod_one_sub_pow_ne_zero hA hx
  have hinv : (∏' a : A, (1 - x ^ (a : ℕ))⁻¹) = (∏' a : A, (1 - x ^ (a : ℕ)))⁻¹ :=
    ((multipliable_one_sub_pow A hx).hasProd.inv₀ hne).tprod_eq
  rw [tsum_pnat_numParts_mul_pow hA hx, hinv, mul_right_comm, inv_mul_cancel₀ hne, one_mul]

/-- Analytic inversion identity for $N_A^q$ on $|x| < 1$:
$\left(\sum_{n=1}^{\infty} N_A^q(n) x^n\right)\left(\prod_{a \in A} (1 + x^a)^{-1}\right) =
\sum_{b \in A} \frac{x^b}{1 + x^b}$. -/
theorem tsum_pnat_numPartsDistinct_mul_tprod_inv_one_add {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numPartsDistinct A n : ℝ) * x ^ (n : ℕ)) * (∏' a : A, (1 + x ^ (a : ℕ))⁻¹) =
      ∑' b : A, x ^ (b : ℕ) / (1 + x ^ (b : ℕ)) := by
  have hne := tprod_one_add_pow_ne_zero hA hx
  have hinv : (∏' a : A, (1 + x ^ (a : ℕ))⁻¹) = (∏' a : A, (1 + x ^ (a : ℕ)))⁻¹ :=
    ((multipliable_one_add_pow A hx).hasProd.inv₀ hne).tprod_eq
  rw [tsum_pnat_numPartsDistinct_mul_pow hA hx, hinv, mul_right_comm, mul_inv_cancel₀ hne, one_mul]

private lemma tprod_Ioi_zero_eq_tprod_pnat (f : ℕ → ℝ) :
    (∏' a : Set.Ioi (0 : ℕ), f (a : ℕ)) = ∏' n : ℕ+, f (n : ℕ) := by
  let e : Set.Ioi (0 : ℕ) ≃ ℕ+ :=
    { toFun := fun a ↦ ⟨a.1, a.2⟩
      invFun := fun n ↦ ⟨n.1, n.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.tprod_eq (fun n : ℕ+ ↦ f (n : ℕ))).symm

/-- Analytic Euler pentagonal number theorem on $|x| < 1$:
$\prod_{n=1}^{\infty} (1 - x^n) = \sum_{m=0}^{\infty} \omega(m) x^m$. -/
theorem tprod_pnat_one_sub_eq_tsum_pentagonalCoeff {x : ℝ} (hx : |x| < 1) :
    (∏' n : ℕ+, (1 - x ^ (n : ℕ))) = ∑' m : ℕ, (pentagonalCoeff m : ℝ) * x ^ m := by
  rw [← tprod_Ioi_zero_eq_tprod_pnat (fun n ↦ 1 - x ^ n),
    ← tsum_signedDistinctCount_mul_pow (A := Set.Ioi 0) (fun _ ha ↦ ha) hx]
  refine tsum_congr fun m ↦ congrArg (· * x ^ m) ?_
  have h' : (evenDistinctCount (Set.Ioi 0) m : ℝ) - (oddDistinctCount (Set.Ioi 0) m : ℝ) =
      (((evenDistinctCount Set.univ m : ℤ) - (oddDistinctCount Set.univ m : ℤ) : ℤ) : ℝ) := by
    simp
  rw [h', evenDistinctCount_sub_oddDistinctCount_univ]

/-- Signed form of Euler's partition product on $|x| < 1$:
$\prod_{n=1}^{\infty} (1 + x^n)^{-1} = \sum_{m=0}^{\infty} (-1)^m o(m) x^m$. -/
theorem tprod_pnat_inv_one_add_eq_tsum_oddDistincts {x : ℝ} (hx : |x| < 1) :
    (∏' n : ℕ+, (1 + x ^ (n : ℕ))⁻¹) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (#(Nat.Partition.oddDistincts m) : ℝ) * x ^ m := by
  rw [← tprod_Ioi_zero_eq_tprod_pnat (fun n ↦ (1 + x ^ n)⁻¹),
    ← tsum_signedRestrictedCount_mul_pow (A := Set.Ioi 0) (fun _ ha ↦ ha) hx]
  refine tsum_congr fun m ↦ congrArg (· * x ^ m) ?_
  have h' : (evenRestrictedCount (Set.Ioi 0) m : ℝ) - (oddRestrictedCount (Set.Ioi 0) m : ℝ) =
      (((evenRestrictedCount Set.univ m : ℤ) - (oddRestrictedCount Set.univ m : ℤ) : ℤ) : ℝ) := by
    simp
  rw [h', evenRestrictedCount_sub_oddRestrictedCount_univ]; push_cast; rfl

/-- Signed Euler partition infinite product on $|x| < 1$:
$\prod_{n=1}^{\infty} (1 + x^n)^{-1} = \prod_{n=1}^{\infty} (1 - x^{2n - 1})$. -/
theorem tprod_pnat_inv_one_add_eq_tprod_odd {x : ℝ} (hx : |x| < 1) :
    (∏' n : ℕ+, (1 + x ^ (n : ℕ))⁻¹) = ∏' n : ℕ+, (1 - x ^ (2 * (n : ℕ) - 1)) := by
  have hodd : (∏' a : {k : ℕ | Odd k}, (1 - x ^ (a : ℕ))) =
      ∏' n : ℕ+, (1 - x ^ (2 * (n : ℕ) - 1)) := by
    let e : ℕ+ ≃ {k : ℕ | Odd k} :=
      { toFun := fun n ↦ ⟨2 * (n : ℕ) - 1, ⟨(n : ℕ) - 1, by have hn : 0 < (n : ℕ) := n.2; omega⟩⟩
        invFun := fun a ↦ ⟨(a.1 + 1) / 2, by rcases a.2 with ⟨k, hk⟩; omega⟩
        left_inv := fun n ↦ Subtype.ext (by
          change (2 * (n : ℕ) - 1 + 1) / 2 = (n : ℕ)
          have hn : 0 < (n : ℕ) := n.2; omega)
        right_inv := fun a ↦ Subtype.ext (by
          change 2 * ((a.1 + 1) / 2) - 1 = a.1
          rcases a.2 with ⟨k, hk⟩; omega) }
    exact (e.tprod_eq (fun a : {k : ℕ | Odd k} ↦ 1 - x ^ (a : ℕ))).symm
  rw [← hodd, tprod_pnat_inv_one_add_eq_tsum_oddDistincts hx,
    ← tsum_signedDistinctCount_mul_pow (A := {k : ℕ | Odd k}) (fun _ ha ↦ ha.pos) hx]
  refine tsum_congr fun m ↦ congrArg (· * x ^ m) ?_
  have hset : distinctFinset {k : ℕ | Odd k} m = Nat.Partition.oddDistincts m := by
    ext p
    simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.distincts,
      Nat.Partition.restricted, Nat.not_even_iff_odd]
  have hcast : ((evenDistinctCount {k : ℕ | Odd k} m : ℝ) -
      (oddDistinctCount {k : ℕ | Odd k} m : ℝ)) =
      (((evenDistinctCount {k : ℕ | Odd k} m : ℤ) -
        (oddDistinctCount {k : ℕ | Odd k} m : ℤ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, evenDistinctCount_sub_oddDistinctCount_eq_sum, hset]
  have hparity : ∀ p ∈ Nat.Partition.oddDistincts m, (-1 : ℤ) ^ p.parts.card = (-1 : ℤ) ^ m := by
    intro p hp
    have hodd_parts : ∀ a ∈ p.parts, Odd a := fun a ha ↦ by
      have hp_odds : p ∈ Nat.Partition.odds m := (Finset.mem_inter.mp hp).1
      rw [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter] at hp_odds
      exact Nat.not_even_iff_odd.mp (hp_odds.2 a ha)
    have hsum_neg : ∀ s : Multiset ℕ, (∀ a ∈ s, Odd a) →
        (-1 : ℤ) ^ s.card = (-1 : ℤ) ^ s.sum := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        rw [Multiset.card_cons, Multiset.sum_cons, pow_succ, pow_add,
          ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb),
          (hs a (Multiset.mem_cons_self a s)).neg_one_pow, mul_comm]
    simpa [p.parts_sum] using hsum_neg p.parts hodd_parts
  have hsum_eq : (∑ p ∈ Nat.Partition.oddDistincts m, (-1 : ℤ) ^ p.parts.card) =
      (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ) := by
    rw [Finset.sum_congr rfl hparity]; simp [mul_comm]
  rw [hsum_eq]; push_cast; rfl

private lemma tprod_split_Ioi_zero (A : Set ℕ) (hA : ∀ a ∈ A, 0 < a) (f : ℕ → ℝ)
    (hfA : Multipliable (fun a : A ↦ f (a : ℕ)))
    (hfC : Multipliable (fun a : (Set.Ioi 0 \ A : Set ℕ) ↦ f (a : ℕ))) :
    (∏' a : A, f (a : ℕ)) * (∏' a : (Set.Ioi 0 \ A : Set ℕ), f (a : ℕ)) =
      ∏' m : ℕ+, f (m : ℕ) := by
  classical
  have hC : ∀ a ∈ (Set.Ioi 0 \ A : Set ℕ), 0 < a := fun _ ha ↦ ha.1
  have hI : ∀ a ∈ (Set.Ioi (0 : ℕ)), 0 < a := fun _ ha ↦ ha
  have hA' := (multipliable_subtype_iff_nat A hA f).mp hfA
  have hC' := (multipliable_subtype_iff_nat (Set.Ioi 0 \ A) hC f).mp hfC
  rw [tprod_subtype_eq_tprod_nat A hA f, tprod_subtype_eq_tprod_nat (Set.Ioi 0 \ A) hC f,
    ← tprod_Ioi_zero_eq_tprod_pnat f, tprod_subtype_eq_tprod_nat (Set.Ioi 0) hI f]
  have hmul := hA'.hasProd.mul hC'.hasProd
  have hfn : (fun k : ℕ ↦
      (if k + 1 ∈ A then f (k + 1) else 1) *
        (if k + 1 ∈ Set.Ioi 0 \ A then f (k + 1) else 1)) =
      fun k : ℕ ↦ if k + 1 ∈ Set.Ioi 0 then f (k + 1) else 1 := by
    funext k
    have hk0 : k + 1 ∈ Set.Ioi (0 : ℕ) := Nat.succ_pos k
    by_cases hkA : k + 1 ∈ A <;> simp [hk0, hkA]
  rw [hfn] at hmul
  exact hmul.tprod_eq.symm

/-- Analytic product of $\sum_{n=1}^{\infty} N_A^p(n) x^n$ with $\prod_{m=1}^{\infty} (1 - x^m)$
on $|x| < 1$. -/
theorem tsum_pnat_numParts_mul_tprod_pnat_one_sub {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numParts A n : ℝ) * x ^ (n : ℕ)) * (∏' m : ℕ+, (1 - x ^ (m : ℕ))) =
      (∏' a : (Set.Ioi 0 \ A : Set ℕ), (1 - x ^ (a : ℕ))) *
        (∑' b : A, x ^ (b : ℕ) / (1 - x ^ (b : ℕ))) := by
  have hsplit := tprod_split_Ioi_zero A hA (fun a ↦ 1 - x ^ a) (multipliable_one_sub_pow A hx)
    (multipliable_one_sub_pow (Set.Ioi 0 \ A) hx)
  rw [← hsplit, ← mul_assoc, tsum_pnat_numParts_mul_tprod_one_sub hA hx, mul_comm]

/-- Analytic product of $\sum_{n=1}^{\infty} N_A^q(n) x^n$ with
$\prod_{m=1}^{\infty} (1 + x^m)^{-1}$ on $|x| < 1$. -/
theorem tsum_pnat_numPartsDistinct_mul_tprod_pnat_inv_one_add {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numPartsDistinct A n : ℝ) * x ^ (n : ℕ)) *
        (∏' m : ℕ+, (1 + x ^ (m : ℕ))⁻¹) =
      (∏' a : (Set.Ioi 0 \ A : Set ℕ), (1 + x ^ (a : ℕ))⁻¹) *
        (∑' b : A, x ^ (b : ℕ) / (1 + x ^ (b : ℕ))) := by
  have hC : ∀ a ∈ (Set.Ioi 0 \ A : Set ℕ), 0 < a := fun _ ha ↦ ha.1
  have hsplit := tprod_split_Ioi_zero A hA (fun a ↦ (1 + x ^ a)⁻¹)
    (multipliable_inv_one_add_pow hA hx) (multipliable_inv_one_add_pow hC hx)
  rw [← hsplit, ← mul_assoc, tsum_pnat_numPartsDistinct_mul_tprod_inv_one_add hA hx, mul_comm]

private lemma tprod_split_singleton (A : Set ℕ) (hA : ∀ a ∈ A, 0 < a) {s : ℕ} (hs : s ∈ A)
    (f : ℕ → ℝ) (hf : Multipliable (fun a : (A \ {s} : Set ℕ) ↦ f (a : ℕ))) :
    (∏' a : A, f (a : ℕ)) = f s * ∏' a : (A \ {s} : Set ℕ), f (a : ℕ) := by
  classical
  have hs0 : 0 < s := hA s hs
  have hA' : ∀ a ∈ (A \ {s} : Set ℕ), 0 < a := fun a ha ↦ hA a ha.1
  have hsing : HasProd (fun k : ℕ ↦ if k + 1 = s then f (k + 1) else 1) (f s) := by
    refine (hasProd_ite_eq (s - 1) (f s)).congr_fun fun k ↦ ?_
    by_cases hk : k = s - 1
    · subst hk; rw [Nat.sub_add_cancel hs0]; simp
    · have hk' : k + 1 ≠ s := by omega
      simp [hk, hk']
  have hmul := hsing.mul ((multipliable_subtype_iff_nat (A \ {s}) hA' f).mp hf).hasProd
  have hfn : (fun k : ℕ ↦
      (if k + 1 = s then f (k + 1) else 1) * (if k + 1 ∈ A \ {s} then f (k + 1) else 1)) =
      fun k : ℕ ↦ if k + 1 ∈ A then f (k + 1) else 1 := by
    funext k
    by_cases hk : k + 1 = s
    · subst hk; simp [hs]
    · by_cases hkA : k + 1 ∈ A <;> simp [hk, hkA]
  rw [hfn] at hmul
  rw [tprod_subtype_eq_tprod_nat A hA f, tprod_subtype_eq_tprod_nat (A \ {s}) hA' f]
  exact hmul.tprod_eq

private lemma tsum_split_singleton {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (f : ℕ → ℝ)
    (hf : Summable (fun a : A ↦ f (a : ℕ))) :
    (∑' a : A, f (a : ℕ)) = f s + ∑' a : (A \ {s} : Set ℕ), f (a : ℕ) := by
  rw [hf.tsum_eq_add_tsum_ite ⟨s, hs⟩]
  congr 1
  let e : {a : A // a ≠ ⟨s, hs⟩} ≃ (A \ {s} : Set ℕ) :=
    { toFun := fun a ↦ ⟨a.1.1, a.1.2, fun heq ↦ a.2 (Subtype.ext heq)⟩
      invFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, fun heq ↦ a.2.2 (congrArg Subtype.val heq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (∑' a : A, if a = ⟨s, hs⟩ then (0 : ℝ) else f (a : ℕ)) =
      ∑' a : {a : A // a ≠ ⟨s, hs⟩}, f (a.1 : ℕ) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {a : A | a ≠ ⟨s, hs⟩})]
    · exact tsum_congr fun a ↦ ite_eq_right a.2
    · intro a ha
      simp only [Function.mem_support, ne_eq] at ha
      rw [Set.mem_ofPred_eq]; intro hEq; exact ha (by simp [hEq])
  rw [hsub]
  exact e.tsum_eq (fun a : (A \ {s} : Set ℕ) ↦ f (a : ℕ))

/-- Analytic single-element recurrence over $A$ for $N_A^p$ on $|x| < 1$. -/
theorem tsum_pnat_numParts_mul_one_sub_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {s : ℕ} (hs : s ∈ A) {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ+, (numParts A n : ℝ) * x ^ (n : ℕ)) * (1 - x ^ s) =
      x ^ s * (∏' a : A, (1 - x ^ (a : ℕ))⁻¹) +
        (∏' a : (A \ {s} : Set ℕ), (1 - x ^ (a : ℕ))⁻¹) *
          (∑' b : (A \ {s} : Set ℕ), x ^ (b : ℕ) / (1 - x ^ (b : ℕ))) := by
  have hne : 1 - x ^ s ≠ 0 := one_sub_pow_ne_zero hx (hA s hs)
  have hA' : ∀ a ∈ A \ {s}, 0 < a := fun a ha ↦ hA a ha.1
  have hprod := tprod_split_singleton A hA hs (fun a ↦ (1 - x ^ a)⁻¹)
    (multipliable_inv_one_sub_pow hA' hx)
  have hsum := tsum_split_singleton hs (fun a ↦ x ^ a / (1 - x ^ a))
    (summable_pow_div_one_sub_pow hA hx)
  rw [tsum_pnat_numParts_mul_pow hA hx, hprod, hsum]
  field_simp [hne]

/-- Analytic single-element recurrence over $A$ for $N_A^q$ on $|x| < 1$. -/
theorem inv_one_add_pow_mul_tsum_pnat_numPartsDistinct {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {s : ℕ} (hs : s ∈ A) {x : ℝ} (hx : |x| < 1) :
    (1 + x ^ s)⁻¹ * (∑' n : ℕ+, (numPartsDistinct A n : ℝ) * x ^ (n : ℕ)) =
      (∏' a : (A \ {s} : Set ℕ), (1 + x ^ (a : ℕ))) *
          (∑' b : (A \ {s} : Set ℕ), x ^ (b : ℕ) / (1 + x ^ (b : ℕ))) +
        (x ^ s / (1 + x ^ s)) * (∏' a : (A \ {s} : Set ℕ), (1 + x ^ (a : ℕ))) := by
  have hne : 1 + x ^ s ≠ 0 := one_add_pow_ne_zero hx (hA s hs)
  have hprod := tprod_split_singleton A hA hs (fun a ↦ 1 + x ^ a)
    (multipliable_one_add_pow (A \ {s}) hx)
  have hsum := tsum_split_singleton hs (fun a ↦ x ^ a / (1 + x ^ a))
    (summable_pow_div_one_add_pow hA hx)
  rw [tsum_pnat_numPartsDistinct_mul_pow hA hx, hprod, hsum]
  field_simp [hne]; ring

/-! ### Analytic Carlitz composition generating function -/

/-- Upper bound on the number of `A`-restricted Carlitz compositions:
$cl_A(n) \le 2^n$ for every $n \in \mathbb{N}$. -/
theorem carlitzCount_le_two_pow (A : Set ℕ) (n : ℕ) : carlitzCount A n ≤ 2 ^ n := by
  rw [carlitzCount_def]
  calc (carlitzFinset A n).card
      ≤ Fintype.card (Composition n) := Finset.card_le_univ _
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)

private lemma summable_abs_carlitzCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1 / 2) :
    Summable (fun n : ℕ ↦ |(carlitzCount A n : ℝ) * x ^ n|) := by
  have h2x : 2 * |x| < 1 := by linarith
  refine (summable_geometric_of_lt_one (by positivity) h2x).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun n ↦ ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast carlitzCount_le_two_pow A n)
    (pow_nonneg (abs_nonneg x) n)

/-- Summability of $\sum_{n=0}^{\infty} cl_A(n) x^n$ on $|x| < 1 / 2$. -/
theorem summable_carlitzCount_mul_pow (A : Set ℕ) {x : ℝ} (hx : |x| < 1 / 2) :
    Summable (fun n : ℕ ↦ (carlitzCount A n : ℝ) * x ^ n) :=
  (summable_abs_carlitzCount_mul_pow A hx).of_abs

private lemma summable_norm_one_sub_tauSignedSeries (A : Set ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦
      ‖((PowerSeries.coeff n (1 - tauSignedSeries A) : ℤ) : ℝ) * x ^ n‖) := by
  have h1 : Summable (fun n : ℕ ↦ ‖((PowerSeries.coeff n (1 : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n‖) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.mp hn]
  refine (h1.add (summable_norm_tauSignedSeries A hx)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ by rw [map_sub, Int.cast_sub, sub_mul]; exact norm_sub_le _ _

private lemma tsum_one_sub_tauSignedSeries_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((PowerSeries.coeff n (1 - tauSignedSeries A) : ℤ) : ℝ) * x ^ n) =
      1 - ∑' a : A, x ^ (a : ℕ) / (1 + x ^ (a : ℕ)) := by
  have hs1 : Summable (fun n : ℕ ↦ ((PowerSeries.coeff n (1 : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.mp hn]
  have hs2 : Summable (fun n : ℕ ↦
      ((PowerSeries.coeff n (tauSignedSeries A) : ℤ) : ℝ) * x ^ n) := by
    simpa only [coeff_tauSignedSeries] using summable_tauSignedOn_mul_pow A hx
  have hsplit : (fun n : ℕ ↦
      ((PowerSeries.coeff n (1 - tauSignedSeries A) : ℤ) : ℝ) * x ^ n) =
      fun n : ℕ ↦ ((PowerSeries.coeff n (1 : ℤ⟦X⟧) : ℤ) : ℝ) * x ^ n -
        ((PowerSeries.coeff n (tauSignedSeries A) : ℤ) : ℝ) * x ^ n := by
    funext n; rw [map_sub, Int.cast_sub, sub_mul]
  rw [hsplit, hs1.tsum_sub hs2, tsum_coeff_one_mul_pow]
  simp only [coeff_tauSignedSeries]
  rw [tsum_tauSignedOn_mul_pow hA hx]

private lemma tsum_carlitzCount_mul_one_sub_lambert {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) (hs : Summable (fun n : ℕ ↦ |(carlitzCount A n : ℝ) * x ^ n|)) :
    (∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) *
        (1 - ∑' a : A, x ^ (a : ℕ) / (1 + x ^ (a : ℕ))) = 1 := by
  have hf_norm : Summable (fun n : ℕ ↦
      ‖((PowerSeries.coeff n (carlitzSeries A) : ℤ) : ℝ) * x ^ n‖) := by
    simpa only [coeff_carlitzSeries, Int.cast_natCast, Real.norm_eq_abs] using hs
  have hcauchy := (cauchy_tsum_mul_pow
    (carlitzSeries_mul_one_sub_tauSignedSeries A) hf_norm
    (summable_norm_one_sub_tauSignedSeries A hx)).2
  rw [tsum_coeff_one_mul_pow, tsum_one_sub_tauSignedSeries_mul_pow hA hx] at hcauchy
  simpa only [coeff_carlitzSeries, Int.cast_natCast] using hcauchy.symm

/-- Analytic Heubach--Mansour generating function for `A`-restricted Carlitz compositions on the
exact domain of absolute convergence within $|x| < 1$:
$\sum_{n=0}^{\infty} cl_A(n) x^n = \left(1 - \sum_{a \in A} \frac{x^a}{1 + x^a}\right)^{-1}$. -/
theorem tsum_carlitzCount_mul_pow_of_summable {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1) (hs : Summable (fun n : ℕ ↦ |(carlitzCount A n : ℝ) * x ^ n|)) :
    (∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) =
      (1 - ∑' a : A, x ^ (a : ℕ) / (1 + x ^ (a : ℕ)))⁻¹ :=
  eq_inv_of_mul_eq_one_left (tsum_carlitzCount_mul_one_sub_lambert hA hx hs)

/-- Analytic Heubach--Mansour generating function for `A`-restricted Carlitz compositions on
$|x| < 1 / 2$:
$\sum_{n=0}^{\infty} cl_A(n) x^n = \left(1 - \sum_{a \in A} \frac{x^a}{1 + x^a}\right)^{-1}$. -/
theorem tsum_carlitzCount_mul_pow {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1 / 2) :
    (∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) =
      (1 - ∑' a : A, x ^ (a : ℕ) / (1 + x ^ (a : ℕ)))⁻¹ :=
  tsum_carlitzCount_mul_pow_of_summable hA (by linarith) (summable_abs_carlitzCount_mul_pow A hx)

/-- Witness showing that the Carlitz composition generating series can diverge strictly inside
$|x| < 1$: for $A = \{1, 2, 3\}$ at $x = 4 / 5$, the series
$\sum_{n=0}^{\infty} cl_{\{1,2,3\}}(n) (4 / 5)^n$ is not summable. -/
theorem not_summable_carlitzCount_mul_pow_four_fifths :
    ¬ Summable (fun n : ℕ ↦ (carlitzCount ({1, 2, 3} : Set ℕ) n : ℝ) * (4 / 5 : ℝ) ^ n) := by
  intro hs
  have hA : ∀ a ∈ ({1, 2, 3} : Set ℕ), 0 < a := by
    rintro a (rfl | rfl | rfl) <;> decide
  have hx : |(4 / 5 : ℝ)| < 1 := by norm_num
  have hnonneg : ∀ n : ℕ, 0 ≤ (carlitzCount ({1, 2, 3} : Set ℕ) n : ℝ) * (4 / 5 : ℝ) ^ n :=
    fun n ↦ by positivity
  have hsabs :
      Summable (fun n : ℕ ↦ |(carlitzCount ({1, 2, 3} : Set ℕ) n : ℝ) * (4 / 5 : ℝ) ^ n|) :=
    hs.congr fun n ↦ (abs_of_nonneg (hnonneg n)).symm
  have heq := tsum_carlitzCount_mul_pow_of_summable hA hx hsabs
  have hsum_pos :
      (0 : ℝ) < ∑' n : ℕ, (carlitzCount ({1, 2, 3} : Set ℕ) n : ℝ) * (4 / 5 : ℝ) ^ n := by
    have hc0 : (carlitzCount ({1, 2, 3} : Set ℕ) 0 : ℝ) * (4 / 5 : ℝ) ^ 0 = 1 := by simp
    calc (0 : ℝ) < 1 := by norm_num
      _ = (carlitzCount ({1, 2, 3} : Set ℕ) 0 : ℝ) * (4 / 5 : ℝ) ^ 0 := hc0.symm
      _ ≤ ∑' n : ℕ, (carlitzCount ({1, 2, 3} : Set ℕ) n : ℝ) * (4 / 5 : ℝ) ^ n :=
          hs.le_tsum 0 fun n _ ↦ hnonneg n
  have hlam_summ :
      Summable (fun a : ({1, 2, 3} : Set ℕ) ↦
        (4 / 5 : ℝ) ^ (a : ℕ) / (1 + (4 / 5 : ℝ) ^ (a : ℕ))) :=
    summable_pow_div_one_add_pow hA hx
  let a1 : ({1, 2, 3} : Set ℕ) := ⟨1, by simp⟩
  let a2 : ({1, 2, 3} : Set ℕ) := ⟨2, by simp⟩
  let a3 : ({1, 2, 3} : Set ℕ) := ⟨3, by simp⟩
  have h12 : a1 ≠ a2 := by simp [a1, a2]
  have h13 : a1 ≠ a3 := by simp [a1, a3]
  have h23 : a2 ≠ a3 := by simp [a2, a3]
  have hsub : ∑ a ∈ ({a1, a2, a3} : Finset ({1, 2, 3} : Set ℕ)),
      (4 / 5 : ℝ) ^ (a : ℕ) / (1 + (4 / 5 : ℝ) ^ (a : ℕ)) ≤
      ∑' a : ({1, 2, 3} : Set ℕ), (4 / 5 : ℝ) ^ (a : ℕ) / (1 + (4 / 5 : ℝ) ^ (a : ℕ)) :=
    hlam_summ.sum_le_tsum {a1, a2, a3} fun a _ ↦ by positivity
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsub
  have hval : (1 : ℝ) < (4 / 5 : ℝ) ^ (a1 : ℕ) / (1 + (4 / 5 : ℝ) ^ (a1 : ℕ)) +
      ((4 / 5 : ℝ) ^ (a2 : ℕ) / (1 + (4 / 5 : ℝ) ^ (a2 : ℕ)) +
        (4 / 5 : ℝ) ^ (a3 : ℕ) / (1 + (4 / 5 : ℝ) ^ (a3 : ℕ))) := by
    simp only [a1, a2, a3]
    norm_num
  have hneg :
      (1 - ∑' a : ({1, 2, 3} : Set ℕ),
        (4 / 5 : ℝ) ^ (a : ℕ) / (1 + (4 / 5 : ℝ) ^ (a : ℕ)))⁻¹ < 0 :=
    inv_neg''.mpr (by linarith)
  linarith

/-- Analytic interplay between Carlitz compositions and distinct-partition part counts on the
exact domain of absolute convergence within $|x| < 1$:
$\left(\sum_{n=0}^{\infty} cl_A(n) x^n\right)
\left(\sum_{l=0}^{\infty} q_A(l) x^l - \sum_{m=1}^{\infty} N_A^q(m) x^m\right) =
\sum_{k=0}^{\infty} q_A(k) x^k$. -/
theorem tsum_carlitzCount_mul_distinct_sub_numPartsDistinct_of_summable {A : Set ℕ}
    (hA : ∀ a ∈ A, 0 < a) {x : ℝ} (hx : |x| < 1)
    (hs : Summable (fun n : ℕ ↦ |(carlitzCount A n : ℝ) * x ^ n|)) :
    (∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) *
        ((∑' l : ℕ, (distinctCount A l : ℝ) * x ^ l) -
          (∑' m : ℕ+, (numPartsDistinct A m : ℝ) * x ^ (m : ℕ))) =
      ∑' k : ℕ, (distinctCount A k : ℝ) * x ^ k := by
  have hmul1 := tsum_carlitzCount_mul_one_sub_lambert hA hx hs
  rw [tsum_distinctCount_mul_pow hA hx, tsum_pnat_numPartsDistinct_mul_pow hA hx]
  calc (∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) *
          ((∏' a : A, (1 + x ^ (a : ℕ))) -
            (∏' a : A, (1 + x ^ (a : ℕ))) * (∑' b : A, x ^ (b : ℕ) / (1 + x ^ (b : ℕ))))
      = ((∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) *
          (1 - ∑' b : A, x ^ (b : ℕ) / (1 + x ^ (b : ℕ)))) *
            (∏' a : A, (1 + x ^ (a : ℕ))) := by ring
    _ = ∏' a : A, (1 + x ^ (a : ℕ)) := by rw [hmul1, one_mul]

/-- Analytic interplay between Carlitz compositions and distinct-partition part counts on
$|x| < 1 / 2$:
$\left(\sum_{n=0}^{\infty} cl_A(n) x^n\right)
\left(\sum_{l=0}^{\infty} q_A(l) x^l - \sum_{m=1}^{\infty} N_A^q(m) x^m\right) =
\sum_{k=0}^{\infty} q_A(k) x^k$. -/
theorem tsum_carlitzCount_mul_distinct_sub_numPartsDistinct {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {x : ℝ} (hx : |x| < 1 / 2) :
    (∑' n : ℕ, (carlitzCount A n : ℝ) * x ^ n) *
        ((∑' l : ℕ, (distinctCount A l : ℝ) * x ^ l) -
          (∑' m : ℕ+, (numPartsDistinct A m : ℝ) * x ^ (m : ℕ))) =
      ∑' k : ℕ, (distinctCount A k : ℝ) * x ^ k :=
  tsum_carlitzCount_mul_distinct_sub_numPartsDistinct_of_summable hA (by linarith)
    (summable_abs_carlitzCount_mul_pow A hx)

end Papers.arxiv_2509_22618
