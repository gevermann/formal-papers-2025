module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Francesco Pio Monaco,
   Francesco Silvestri, "MOMENTI: Scalable Motif Mining in Multidimensional Time Series",
   arXiv:2502.14446, https://arxiv.org/abs/2502.14446, DOI:
   https://doi.org/10.14778/3748191.3748208. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14446.Defs
public import Papers.arxiv_2502_14446.Algorithm
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
public import CslibFrontier.Foundations.Algebra.DFT
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis of MOMENTI (Sections 5.2–5.3)

This module formalizes Sections 5.2 and 5.3 of Ceccarello, Monaco, and Silvestri,
*MOMENTI: Scalable Motif Mining in Multidimensional Time Series* (`arXiv:2502.14446`):

## Main definitions

* `Papers.arxiv_2502_14446.kthMotif`, `Papers.arxiv_2502_14446.contrast`: the `k`-th motif pair
  and the contrast ratio `contrast_{d, k|n}(T) = dist_d^max(T_{a_n}, T_{b_n}) /
  dist_d^max(T_{a_k}, T_{b_k})` (Definition `sec:contrast`, `main.tex:728-743`).
* `Papers.arxiv_2502_14446.pairProb`, `Papers.arxiv_2502_14446.expectedDistCompsReal`,
  `Papers.arxiv_2502_14446.expectedDistComps`: the per-pair proxy probability
  `p_{ab} = P(dist_d^max(T_a, T_b))^d` and the expected-distance-computations functional `ED(i, j)`
  (`main.tex:765-788`).
* `Papers.arxiv_2502_14446.dedupPairEvaluations`,
  `Papers.arxiv_2502_14446.actualDistCompsUpTo`: exact count of distance computations performed
  up to iteration `(i', j')` under Section 6.2 duplicate skipping (`main.tex:968`).
* `Papers.arxiv_2502_14446.slidingDotProductsFFT`,
  `Papers.arxiv_2502_14446.buildHashIndexDotProducts`: genuine FFT-based cyclic-convolution
  arithmetic-query programs in `Cslib.FreeM (Cslib.Query.ArithQuery ℂ)` reusing
  `Cslib.Query.fftMul` for all `D * K * L` sliding dot products.
* `Papers.arxiv_2502_14446.HashIndex`, `Papers.arxiv_2502_14446.buildHashIndex`: concrete
  `D × L × (n - w + 1) × K` integer hash index storing all composite DRP hashes.

## Main results

* `Papers.arxiv_2502_14446.expectedDistCompsReal_le_of_gt_n` (`eq:bounding_T>n`),
  `Papers.arxiv_2502_14446.expectedDistCompsReal_istar_le` (`eq:istar-distcomps`),
  `Papers.arxiv_2502_14446.theorem_expected_dist_comps_rho`,
  `Papers.arxiv_2502_14446.theorem_expected_dist_comps_contrast`,
  `Papers.arxiv_2502_14446.theorem_expected_dist_comps_dim_one_exists_r`: Theorem 5.5
  (`main.tex:750-879`), bounding `ED(i', j') + ED(i' + 1, L - j')` by
  `L * k + 4 * n^(1 + ρ) * log(1 / δ)` (and `L * k + 4 * n^(1 + 1 / c) * log(1 / δ)` when
  `ρ ≤ 1 / c`, with existence of such `r > 0` for any `c > 1`).
* `Papers.arxiv_2502_14446.dedupPairEvaluations_eq_indicator` and
  `Papers.arxiv_2502_14446.integral_actualDistCompsUpTo_eq_lt`: exact telescoping identity for
  Section 6.2 duplicate skipping and exact Bochner expectation equality for `D = d = 1`.
* `Papers.arxiv_2502_14446.counterexample_pab_lt_true_prob`: concrete `D = d = 2` witness
  showing that `p_{ab} = P(dist_2^max)^2` is strictly smaller than the true collision probability
  `Pr[W_{1,0} ≥ 2] = P(dist_2^max)`.
* `Papers.arxiv_2502_14446.inner_zNormalize_eq_slidingDotProduct`,
  `Papers.arxiv_2502_14446.eval_slidingDotProductsFFT`,
  `Papers.arxiv_2502_14446.eval_buildHashIndexDotProducts`,
  `Papers.arxiv_2502_14446.lemma_line3_hash_construction_time`: Lemma 5.6 (`lemma:line3`,
  `main.tex:884-890`), proving exact correctness and `≤ 84 * D * K * L * n * log₂ n` arithmetic
  queries.
* `Papers.arxiv_2502_14446.HashIndex.entryCount_eq`,
  `Papers.arxiv_2502_14446.theorem_space_complexity`: Theorem 5.7 (`main.tex:893-895`),
  `K * L * D * (n - w + 1) ≤ K * L * D * n`.
-/

public section

namespace Papers.arxiv_2502_14446

open MeasureTheory ProbabilityTheory Cslib Cslib.Query Cslib.Probability Real
open scoped ENNReal RealInnerProductSpace

/-! ### Section 5.2: Contrast and Expected Distance Computations (Definition & Theorem 5.5) -/

/-- The 1-indexed `k`-th `d`-dimensional motif pair in `T`, i.e., the `k`-th smallest valid
subsequence pair under `dist_d` (with canonical tie-breaking `pairLE`). -/
noncomputable def kthMotif {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkc : k ≤ (validPairs n w ε).card) : SubseqPair n w :=
  topKMax (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k
    (Finset.card_pos.mp (by rw [topKSet_card]; omega))

/-- `kthMotif` belongs to the top-`k` set of valid pairs. -/
theorem kthMotif_mem_topKSet {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkc : k ≤ (validPairs n w ε).card) :
    kthMotif T hw d hd ε k hk1 hkc ∈
      topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k :=
  topKMax_mem ..

/-- `kthMotif` is a valid non-trivial subsequence pair. -/
theorem kthMotif_mem_validPairs {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkc : k ≤ (validPairs n w ε).card) :
    kthMotif T hw d hd ε k hk1 hkc ∈ validPairs n w ε :=
  topKSet_subset _ _ _ (kthMotif_mem_topKSet T hw d hd ε k hk1 hkc)

/-- The set `T_{>r}` of valid subsequence pairs ranked strictly after the top `r` motifs
(`main.tex:799-800`). -/
noncomputable def fartherPairsGt {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (d : ℕ) (hd : d ≤ D) (ε : ℝ) (r : ℕ) : Finset (SubseqPair n w) :=
  validPairs n w ε \ topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) r

/-- Every pair in `T_{>r}` has `dist_d` at least that of the `r`-th motif. -/
theorem distD_kthMotif_le_of_mem_fartherPairsGt {n D w : ℕ} (T : MultiTimeSeries n D)
    (hw : w ≤ n) (d : ℕ) (hd : d ≤ D) (ε : ℝ) (r : ℕ)
    (hr1 : 1 ≤ r) (hrc : r ≤ (validPairs n w ε).card)
    {p : SubseqPair n w} (hp : p ∈ fartherPairsGt T hw d hd ε r) :
    distD T w hw d hd (kthMotif T hw d hd ε r hr1 hrc).fst
      (kthMotif T hw d hd ε r hr1 hrc).snd ≤
      distD T w hw d hd p.fst p.snd := by
  have hp' := Finset.mem_sdiff.mp hp
  have hle := pairLE_of_mem_topKSet_of_not_mem (fun q => distD T w hw d hd q.fst q.snd)
    (validPairs n w ε) r (kthMotif_mem_topKSet T hw d hd ε r hr1 hrc) hp'.1 hp'.2
  exact score_le_of_pairLE hle

/-- **Definition `sec:contrast`** (`main.tex:728-743`): the `(d, k | n)` contrast of `T`,
`contrast_{d, k|n}(T) = dist_d^max(T_{a_n}, T_{b_n}) / dist_d^max(T_{a_k}, T_{b_k})`. -/
noncomputable def contrast {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hkn : k ≤ (validPairs n w ε).card) (hnc : n ≤ (validPairs n w ε).card) : ℝ :=
  let pk := kthMotif T hw d hd ε k hk1 hkn
  let pn := kthMotif T hw d hd ε n hn1 hnc
  distDMax T w hw d hd1 hd pn.fst pn.snd / distDMax T w hw d hd1 hd pk.fst pk.snd

/-- The per-pair probability proxy `p_{ab} = P(dist_d^max(T_a, T_b)) ^ d` (`main.tex:767`). -/
noncomputable def pairProb {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (p : SubseqPair n w) : ℝ :=
  drpCollisionProb r (distDMax T w hw d hd1 hd p.fst p.snd) ^ d

/-- `0 ≤ pairProb` for every pair. -/
theorem pairProb_nonneg {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) (r : ℝ)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (p : SubseqPair n w) :
    0 ≤ pairProb T hw r d hd1 hd p :=
  pow_nonneg (p2StableProb_nonneg _ _) d

/-- `0 < pairProb` whenever `0 < r`. -/
theorem pairProb_pos {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) {r : ℝ} (hr : 0 < r)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (p : SubseqPair n w) :
    0 < pairProb T hw r d hd1 hd p :=
  pow_pos (p2StableProb_pos hr (distDMax_nonneg T w hw d hd1 hd p.fst p.snd)) d

/-- `pairProb ≤ 1` whenever `0 < r`. -/
theorem pairProb_le_one {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n) {r : ℝ} (hr : 0 < r)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (p : SubseqPair n w) :
    pairProb T hw r d hd1 hd p ≤ 1 :=
  pow_le_one₀ (p2StableProb_nonneg _ _)
    (p2StableProb_le_one hr (distDMax_nonneg T w hw d hd1 hd p.fst p.snd))

/-- Monotonicity of `pairProb` in `distDMax`. -/
theorem pairProb_le_of_distDMax_le {n D w : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) {p q : SubseqPair n w}
    (hle : distDMax T w hw d hd1 hd p.fst p.snd ≤ distDMax T w hw d hd1 hd q.fst q.snd) :
    pairProb T hw r d hd1 hd q ≤ pairProb T hw r d hd1 hd p :=
  pow_le_pow_left₀ (p2StableProb_nonneg _ _)
    (p2StableProb_anti hr (distDMax_nonneg T w hw d hd1 hd p.fst p.snd) hle) d

/-- Raising both collision probabilities to power `d ≥ 1` leaves `lshRho` unchanged:
`lshRho (p₁ ^ d) (p₂ ^ d) = lshRho p₁ p₂`. -/
theorem lshRho_pow {p₁ p₂ : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    lshRho (p₁ ^ d) (p₂ ^ d) = lshRho p₁ p₂ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [lshRho_eq_div_log, one_div, Real.log_inv, Real.log_pow]
  field_simp

/-- The expected-distance-computations functional `ED(i, j) = j * ∑_{p ∈ P} prob(p) ^ i`
with real prefix length `i` (`main.tex:783-788`, used for `i^* = log n / log(1/p₂)`). -/
noncomputable def expectedDistCompsReal {α : Type*} (P : Finset α) (prob : α → ℝ)
    (i j : ℝ) : ℝ :=
  j * ∑ x ∈ P, prob x ^ i

/-- Natural-prefix expected-distance-computations functional `ED(i, j) = j * ∑_{p ∈ P} prob(p)^i`.
-/
noncomputable def expectedDistComps {α : Type*} (P : Finset α) (prob : α → ℝ)
    (i : ℕ) (j : ℝ) : ℝ :=
  j * ∑ x ∈ P, prob x ^ i

/-- `expectedDistComps` agrees with `expectedDistCompsReal` at natural exponents `i`. -/
theorem expectedDistComps_eq_real {α : Type*} (P : Finset α) (prob : α → ℝ) (i : ℕ) (j : ℝ) :
    expectedDistComps P prob i j = expectedDistCompsReal P prob (i : ℝ) j := by
  simp only [expectedDistComps, expectedDistCompsReal, Real.rpow_natCast]

/-- Real optimal prefix length `i^* = log n / log (1 / p₂)` (`main.tex:824`). -/
noncomputable def optPrefixReal (n : ℕ) (p₂ : ℝ) : ℝ :=
  Real.log n / Real.log (1 / p₂)

/-- `0 ≤ optPrefixReal n p₂` for `1 ≤ n` and `0 < p₂ < 1`. -/
theorem optPrefixReal_nonneg {n : ℕ} (hn : 1 ≤ n) {p₂ : ℝ} (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    0 ≤ optPrefixReal n p₂ := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log (1 / p₂) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hp₂0 hp₂1)
  exact div_nonneg hlogn hlog2.le

/-- Key identity (`main.tex:826`): `p₂ ^ i^* = 1 / n`. -/
theorem rpow_optPrefixReal {n : ℕ} (hn : 1 ≤ n) {p₂ : ℝ} (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    p₂ ^ optPrefixReal n p₂ = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2_neg : Real.log p₂ < 0 := Real.log_neg hp₂0 hp₂1
  rw [Real.rpow_def_of_pos hp₂0, optPrefixReal, one_div, Real.log_inv]
  have hmul : Real.log p₂ * (Real.log (n : ℝ) / -Real.log p₂) = -Real.log (n : ℝ) := by
    field_simp [hlog2_neg.ne]
  rw [hmul, Real.exp_neg, Real.exp_log hn_pos, one_div]

/-- Key inequality (`main.tex:826`): `(n.choose 2 : ℝ) * p₂ ^ i^* ≤ n`. -/
theorem choose_two_mul_rpow_optPrefixReal_le {n : ℕ} (hn : 1 ≤ n)
    {p₂ : ℝ} (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (n.choose 2 : ℝ) * p₂ ^ optPrefixReal n p₂ ≤ n := by
  rw [rpow_optPrefixReal hn hp₂0 hp₂1]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) * n := by
    have hnat : n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    exact_mod_cast hnat
  calc (n.choose 2 : ℝ) * (1 / (n : ℝ))
      ≤ ((n : ℝ) * n) * (1 / (n : ℝ)) := by gcongr
    _ = n := by field_simp [hn_pos.ne']

/-- Key identity (`main.tex:828`): `1 / p₁ ^ i^* = n ^ lshRho p₁ p₂`. -/
theorem one_div_rpow_optPrefixReal_eq {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ : ℝ}
    (hp₁0 : 0 < p₁) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    1 / p₁ ^ optPrefixReal n p₂ = (n : ℝ) ^ lshRho p₁ p₂ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2_neg : Real.log p₂ < 0 := Real.log_neg hp₂0 hp₂1
  rw [Real.rpow_def_of_pos hp₁0, Real.rpow_def_of_pos hn_pos, one_div, ← Real.exp_neg]
  congr 1
  simp only [optPrefixReal, lshRho_eq_div_log, one_div, Real.log_inv]
  field_simp [hlog2_neg.ne]

/-- **Equation `eq:bounding_T>n`** (`main.tex:802-820`): splitting `validPairs` into the top `n`
motifs and `T_{>n}`, the expected distance computations for `log(1/δ) / p₁^i` repetitions satisfy
`ED(i, log(1/δ)/p₁^i) ≤ (log(1/δ)/p₁^i) * (n + (n choose 2) * p₂^i)`. -/
theorem expectedDistCompsReal_le_of_gt_n {n D w : ℕ} (T : MultiTimeSeries n D)
    (hw1 : 1 ≤ w) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {p₁ p₂ i δ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 ≤ p₂) (hi : 0 ≤ i) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hgt : ∀ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ≤ p₂) :
    expectedDistCompsReal (validPairs n w ε) (pairProb T hw r d hd1 hd) i
      (Real.log (1 / δ) / p₁ ^ i) ≤
      (Real.log (1 / δ) / p₁ ^ i) * (n + (n.choose 2 : ℝ) * p₂ ^ i) := by
  have hcoeff : 0 ≤ Real.log (1 / δ) / p₁ ^ i :=
    div_nonneg (Real.log_nonneg ((one_le_div hδ0).mpr hδ1)) (Real.rpow_pos_of_pos hp₁ i).le
  set topN := topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) n
  have hsub_top : topN ⊆ validPairs n w ε := topKSet_subset _ _ _
  have hunion : validPairs n w ε = topN ∪ fartherPairsGt T hw d hd ε n := by
    rw [fartherPairsGt, Finset.union_sdiff_of_subset hsub_top]
  have hdisj : Disjoint topN (fartherPairsGt T hw d hd ε n) :=
    Finset.disjoint_sdiff
  have hsum_top : ∑ p ∈ topN, pairProb T hw r d hd1 hd p ^ i ≤ (n : ℝ) := by
    calc ∑ p ∈ topN, pairProb T hw r d hd1 hd p ^ i
        ≤ ∑ _p ∈ topN, (1 : ℝ) := Finset.sum_le_sum fun p _ =>
          Real.rpow_le_one (pairProb_nonneg T hw r d hd1 hd p)
            (pairProb_le_one T hw hr d hd1 hd p) hi
      _ = (topN.card : ℝ) := by simp
      _ ≤ (n : ℝ) := by
          have : topN.card ≤ n := by rw [topKSet_card]; exact min_le_left _ _
          exact_mod_cast this
  have hsum_gt : ∑ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ^ i ≤
      (n.choose 2 : ℝ) * p₂ ^ i := by
    calc ∑ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ^ i
        ≤ ∑ _p ∈ fartherPairsGt T hw d hd ε n, p₂ ^ i := Finset.sum_le_sum fun p hp =>
          Real.rpow_le_rpow (pairProb_nonneg T hw r d hd1 hd p) (hgt p hp) hi
      _ = ((fartherPairsGt T hw d hd ε n).card : ℝ) * p₂ ^ i := by simp
      _ ≤ (n.choose 2 : ℝ) * p₂ ^ i := by
          have hcard : (fartherPairsGt T hw d hd ε n).card ≤ n.choose 2 :=
            (Finset.card_le_card Finset.sdiff_subset).trans (card_validPairs_le_choose hw1 hw ε)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.rpow_nonneg hp₂ i)
  rw [expectedDistCompsReal, hunion, Finset.sum_union hdisj]
  exact mul_le_mul_of_nonneg_left (add_le_add hsum_top hsum_gt) hcoeff

/-- **Equation `eq:istar-distcomps`** (`main.tex:832-838`): at `i^* = log n / log(1/p₂)`,
`ED(i^*, log(1/δ) / p₁^{i^*}) ≤ 2 * n^(1 + ρ) * log(1 / δ)`. -/
theorem expectedDistCompsReal_istar_le {n D w : ℕ} (T : MultiTimeSeries n D)
    (hw1 : 1 ≤ w) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ)
    {p₁ p₂ δ : ℝ} (hp₁ : 0 < p₁) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hgt : ∀ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ≤ p₂) :
    expectedDistCompsReal (validPairs n w ε) (pairProb T hw r d hd1 hd) (optPrefixReal n p₂)
      (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂) ≤
      2 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
  have hn : 1 ≤ n := hw1.trans hw
  have hi : 0 ≤ optPrefixReal n p₂ := optPrefixReal_nonneg hn hp₂0 hp₂1
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := expectedDistCompsReal_le_of_gt_n T hw1 hw hr d hd1 hd ε hp₁ hp₂0.le hi hδ0 hδ1 hgt
  have h2 := choose_two_mul_rpow_optPrefixReal_le hn hp₂0 hp₂1
  have h3 := one_div_rpow_optPrefixReal_eq hn hp₁ hp₂0 hp₂1
  have hdiv : Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂ =
      Real.log (1 / δ) * (n : ℝ) ^ lshRho p₁ p₂ := by
    rw [div_eq_mul_one_div, h3]
  have hpow : (n : ℝ) ^ (1 + lshRho p₁ p₂) = (n : ℝ) * (n : ℝ) ^ lshRho p₁ p₂ := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  calc expectedDistCompsReal (validPairs n w ε) (pairProb T hw r d hd1 hd) (optPrefixReal n p₂)
        (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂)
      ≤ (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂) *
          (n + (n.choose 2 : ℝ) * p₂ ^ optPrefixReal n p₂) := h1
    _ ≤ (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂) * (n + n) := by
        have hcoeff : 0 ≤ Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂ :=
          div_nonneg hlogδ (Real.rpow_pos_of_pos hp₁ _).le
        exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
    _ = 2 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
        rw [hdiv, hpow]; ring

/-- Elementary stopping-failure implication (`main.tex:842, 878`): if `(1 - q)^L > δ` for
`q ≤ 1` and `δ > 0`, then `L * q < log (1 / δ)`. -/
theorem mul_lt_log_inv_of_pow_gt {L : ℕ} {q δ : ℝ} (hq1 : q ≤ 1)
    (hδ0 : 0 < δ) (hfail : δ < (1 - q) ^ L) :
    (L : ℝ) * q < Real.log (1 / δ) := by
  have h1mq_le : 1 - q ≤ Real.exp (-q) := by
    linarith [Real.add_one_le_exp (-q)]
  have hpow_le : (1 - q) ^ L ≤ Real.exp (-((L : ℝ) * q)) := by
    calc (1 - q) ^ L ≤ (Real.exp (-q)) ^ L := pow_le_pow_left₀ (sub_nonneg.mpr hq1) h1mq_le L
      _ = Real.exp ((L : ℝ) * (-q)) := (Real.exp_nat_mul (-q) L).symm
      _ = Real.exp (-((L : ℝ) * q)) := by ring_nf
  have hexp_gt : δ < Real.exp (-((L : ℝ) * q)) := lt_of_lt_of_le hfail hpow_le
  have hlog : Real.log δ < -((L : ℝ) * q) := by
    have := Real.log_lt_log hδ0 hexp_gt
    rwa [Real.log_exp] at this
  rw [one_div, Real.log_inv]
  linarith

/-- Helper for `main.tex:855-875`: for any `i ≥ i^*` and any `m ≤ log(1/δ) / p₁^i`,
splitting `validPairs` into `topKSet ... k` and `T_{>k}` yields
`ED(i, m) ≤ m * k + 2 * n^(1 + ρ) * log(1 / δ)`. -/
theorem expectedDistCompsReal_level_le {n D w : ℕ} (T : MultiTimeSeries n D)
    (hw1 : 1 ≤ w) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    {p₁ p₂ δ i m : ℝ} (hp₁ : 0 < p₁) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hi : optPrefixReal n p₂ ≤ i)
    (hm0 : 0 ≤ m) (hm_le : m ≤ Real.log (1 / δ) / p₁ ^ i)
    (hgtk : ∀ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ≤ p₁)
    (hgtn : ∀ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ≤ p₂) :
    expectedDistCompsReal (validPairs n w ε) (pairProb T hw r d hd1 hd) i m ≤
      m * k + 2 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
  have hn : 1 ≤ n := hw1.trans hw
  have hiStar_nn : 0 ≤ optPrefixReal n p₂ := optPrefixReal_nonneg hn hp₂0 hp₂1
  have hi_nn : 0 ≤ i := hiStar_nn.trans hi
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  set topK := topKSet (fun p => distD T w hw d hd p.fst p.snd) (validPairs n w ε) k
  have hunion : validPairs n w ε = topK ∪ fartherPairsGt T hw d hd ε k := by
    rw [fartherPairsGt, Finset.union_sdiff_of_subset (topKSet_subset _ _ _)]
  have hdisj : Disjoint topK (fartherPairsGt T hw d hd ε k) := Finset.disjoint_sdiff
  rw [expectedDistCompsReal, hunion, Finset.sum_union hdisj, mul_add]
  have hpart1 : m * ∑ p ∈ topK, pairProb T hw r d hd1 hd p ^ i ≤ m * k := by
    have hsum : ∑ p ∈ topK, pairProb T hw r d hd1 hd p ^ i ≤ (k : ℝ) := by
      calc ∑ p ∈ topK, pairProb T hw r d hd1 hd p ^ i
          ≤ ∑ _p ∈ topK, (1 : ℝ) := Finset.sum_le_sum fun p _ =>
            Real.rpow_le_one (pairProb_nonneg T hw r d hd1 hd p)
              (pairProb_le_one T hw hr d hd1 hd p) hi_nn
        _ = (topK.card : ℝ) := by simp
        _ ≤ (k : ℝ) := by
            have : topK.card ≤ k := by rw [topKSet_card]; exact min_le_left _ _
            exact_mod_cast this
    exact mul_le_mul_of_nonneg_left hsum hm0
  have hpart2 : m * ∑ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ^ i ≤
      2 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
    have hsum_nn : 0 ≤ ∑ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ^ i :=
      Finset.sum_nonneg fun p _ => Real.rpow_nonneg (pairProb_nonneg T hw r d hd1 hd p) i
    have hstep1 : m * ∑ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ^ i ≤
        (Real.log (1 / δ) / p₁ ^ i) *
          ∑ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ^ i :=
      mul_le_mul_of_nonneg_right hm_le hsum_nn
    have hstep2 : (Real.log (1 / δ) / p₁ ^ i) *
        ∑ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ^ i ≤
        (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂) *
          ∑ p ∈ fartherPairsGt T hw d hd ε k,
            pairProb T hw r d hd1 hd p ^ optPrefixReal n p₂ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc,
        Finset.sum_div, Finset.sum_div]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) hlogδ
      rw [← Real.div_rpow (pairProb_nonneg T hw r d hd1 hd p) hp₁.le,
        ← Real.div_rpow (pairProb_nonneg T hw r d hd1 hd p) hp₁.le]
      exact Real.rpow_le_rpow_of_exponent_ge
        (div_pos (pairProb_pos T hw hr d hd1 hd p) hp₁)
        ((div_le_one hp₁).mpr (hgtk p hp)) hi
    have hstep3 : (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂) *
        ∑ p ∈ fartherPairsGt T hw d hd ε k,
          pairProb T hw r d hd1 hd p ^ optPrefixReal n p₂ ≤
        expectedDistCompsReal (validPairs n w ε) (pairProb T hw r d hd1 hd) (optPrefixReal n p₂)
          (Real.log (1 / δ) / p₁ ^ optPrefixReal n p₂) := by
      rw [expectedDistCompsReal]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg hlogδ (Real.rpow_pos_of_pos hp₁ _).le)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ =>
        Real.rpow_nonneg (pairProb_nonneg T hw r d hd1 hd p) _
    exact (hstep1.trans (hstep2.trans hstep3)).trans
      (expectedDistCompsReal_istar_le T hw1 hw hr d hd1 hd ε hp₁ hp₂0 hp₂1 hδ0 hδ1 hgtn)
  exact add_le_add hpart1 hpart2

/-- **Theorem 5.5 (in terms of `ρ`)** (`main.tex:750-879`): at the largest prefix length `i' ≥ i^*`
where the stopping condition holds (so `(1 - p₁ ^ (i' + 1)) ^ L > δ`), the sum of expected distance
computations at levels `i'` and `i' + 1` (Equation `eq:iprime-distcomps`) satisfies
`ED(i', j') + ED(i' + 1, L - j') ≤ L * k + 4 * n^(1 + ρ) * log(1 / δ)`. -/
theorem theorem_expected_dist_comps_rho {n D w L : ℕ} (T : MultiTimeSeries n D)
    (hw1 : 1 ≤ w) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    {p₁ p₂ δ : ℝ} (hp₁0 : 0 < p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {i' : ℕ} (hi' : optPrefixReal n p₂ ≤ (i' : ℝ))
    (hL_ge : Real.log (1 / δ) / p₁ ^ i' ≤ (L : ℝ))
    (hL_fail : δ < (1 - p₁ ^ (i' + 1)) ^ L)
    (hgtk : ∀ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ≤ p₁)
    (hgtn : ∀ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ≤ p₂) :
    expectedDistComps (validPairs n w ε) (pairProb T hw r d hd1 hd) i'
        (Real.log (1 / δ) / p₁ ^ i') +
      expectedDistComps (validPairs n w ε) (pairProb T hw r d hd1 hd) (i' + 1)
        ((L : ℝ) - Real.log (1 / δ) / p₁ ^ i') ≤
      (L : ℝ) * k + 4 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
  set j' : ℝ := Real.log (1 / δ) / p₁ ^ i'
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hj'0 : 0 ≤ j' := div_nonneg hlogδ (pow_pos hp₁0 i').le
  have hLm_nn : 0 ≤ (L : ℝ) - j' := sub_nonneg.mpr hL_ge
  have hL_le_next : (L : ℝ) - j' ≤ Real.log (1 / δ) / p₁ ^ ((i' + 1 : ℕ) : ℝ) := by
    have hq1 : p₁ ^ (i' + 1) ≤ 1 := pow_le_one₀ hp₁0.le hp₁1
    have hmul := mul_lt_log_inv_of_pow_gt hq1 hδ0 hL_fail
    have hL_lt : (L : ℝ) < Real.log (1 / δ) / p₁ ^ (i' + 1) :=
      (lt_div_iff₀ (pow_pos hp₁0 (i' + 1))).mpr hmul
    rw [Real.rpow_natCast]
    linarith
  have h1 : expectedDistComps (validPairs n w ε) (pairProb T hw r d hd1 hd) i' j' ≤
      j' * k + 2 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
    rw [expectedDistComps_eq_real]
    exact expectedDistCompsReal_level_le T hw1 hw hr d hd1 hd ε k hp₁0 hp₂0 hp₂1 hδ0 hδ1 hi' hj'0
      (by rw [Real.rpow_natCast]) hgtk hgtn
  have h2 : expectedDistComps (validPairs n w ε) (pairProb T hw r d hd1 hd) (i' + 1)
      ((L : ℝ) - j') ≤
      ((L : ℝ) - j') * k + 2 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) := by
    rw [expectedDistComps_eq_real]
    have hi'1 : optPrefixReal n p₂ ≤ ((i' + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact expectedDistCompsReal_level_le T hw1 hw hr d hd1 hd ε k hp₁0 hp₂0 hp₂1 hδ0 hδ1 hi'1
      hLm_nn hL_le_next hgtk hgtn
  linarith

/-- **Theorem 5.5 (in terms of `contrast`)** (`main.tex:750-879`): instantiating `p₁, p₂` with
the `k`-th and `n`-th motifs and assuming `ρ ≤ 1 / c` where `c = contrast_{d, k|n}(T)` yields
`ED(i', j') + ED(i' + 1, L - j') ≤ L * k + 4 * n^(1 + 1 / c) * log(1 / δ)`. -/
theorem theorem_expected_dist_comps_contrast {n D w L : ℕ} (T : MultiTimeSeries n D)
    (hw1 : 1 ≤ w) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ D) (ε : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hkn : k ≤ (validPairs n w ε).card) (hnc : n ≤ (validPairs n w ε).card)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hpos_n : 0 < distDMax T w hw d hd1 hd (kthMotif T hw d hd ε n hn1 hnc).fst
      (kthMotif T hw d hd ε n hn1 hnc).snd)
    {i' : ℕ}
    (hi' : optPrefixReal n (pairProb T hw r d hd1 hd (kthMotif T hw d hd ε n hn1 hnc)) ≤
      (i' : ℝ))
    (hL_ge : Real.log (1 / δ) /
      pairProb T hw r d hd1 hd (kthMotif T hw d hd ε k hk1 hkn) ^ i' ≤ (L : ℝ))
    (hL_fail : δ < (1 - pairProb T hw r d hd1 hd (kthMotif T hw d hd ε k hk1 hkn) ^ (i' + 1)) ^ L)
    (hmax_k : ∀ p ∈ fartherPairsGt T hw d hd ε k,
      distDMax T w hw d hd1 hd (kthMotif T hw d hd ε k hk1 hkn).fst
        (kthMotif T hw d hd ε k hk1 hkn).snd ≤ distDMax T w hw d hd1 hd p.fst p.snd)
    (hmax_n : ∀ p ∈ fartherPairsGt T hw d hd ε n,
      distDMax T w hw d hd1 hd (kthMotif T hw d hd ε n hn1 hnc).fst
        (kthMotif T hw d hd ε n hn1 hnc).snd ≤ distDMax T w hw d hd1 hd p.fst p.snd)
    (hrho : lshRho
      (drpCollisionProb r (distDMax T w hw d hd1 hd (kthMotif T hw d hd ε k hk1 hkn).fst
        (kthMotif T hw d hd ε k hk1 hkn).snd))
      (drpCollisionProb r (distDMax T w hw d hd1 hd (kthMotif T hw d hd ε n hn1 hnc).fst
        (kthMotif T hw d hd ε n hn1 hnc).snd)) ≤
      1 / contrast T hw d hd1 hd ε k hk1 hn1 hkn hnc) :
    expectedDistComps (validPairs n w ε) (pairProb T hw r d hd1 hd) i'
        (Real.log (1 / δ) / pairProb T hw r d hd1 hd (kthMotif T hw d hd ε k hk1 hkn) ^ i') +
      expectedDistComps (validPairs n w ε) (pairProb T hw r d hd1 hd) (i' + 1)
        ((L : ℝ) - Real.log (1 / δ) /
          pairProb T hw r d hd1 hd (kthMotif T hw d hd ε k hk1 hkn) ^ i') ≤
      (L : ℝ) * k +
        4 * (n : ℝ) ^ (1 + 1 / contrast T hw d hd1 hd ε k hk1 hn1 hkn hnc) *
          Real.log (1 / δ) := by
  set pk := kthMotif T hw d hd ε k hk1 hkn
  set pn := kthMotif T hw d hd ε n hn1 hnc
  set p₁ := pairProb T hw r d hd1 hd pk
  set p₂ := pairProb T hw r d hd1 hd pn
  have hp₁0 : 0 < p₁ := pairProb_pos T hw hr d hd1 hd pk
  have hp₁1 : p₁ ≤ 1 := pairProb_le_one T hw hr d hd1 hd pk
  have hp₂0 : 0 < p₂ := pairProb_pos T hw hr d hd1 hd pn
  have hp₂1 : p₂ < 1 := by
    have hlt : drpCollisionProb r (distDMax T w hw d hd1 hd pn.fst pn.snd) < 1 := by
      have h := p2StableProb_strictAnti hr le_rfl hpos_n
      rwa [p2StableProb_zero] at h
    exact pow_lt_one₀ (p2StableProb_nonneg _ _) hlt (by omega)
  have hgtk : ∀ p ∈ fartherPairsGt T hw d hd ε k, pairProb T hw r d hd1 hd p ≤ p₁ :=
    fun p hp => pairProb_le_of_distDMax_le T hw hr d hd1 hd (hmax_k p hp)
  have hgtn : ∀ p ∈ fartherPairsGt T hw d hd ε n, pairProb T hw r d hd1 hd p ≤ p₂ :=
    fun p hp => pairProb_le_of_distDMax_le T hw hr d hd1 hd (hmax_n p hp)
  have hmain := theorem_expected_dist_comps_rho T hw1 hw hr d hd1 hd ε k hp₁0 hp₁1 hp₂0 hp₂1
    hδ0 hδ1 hi' hL_ge hL_fail hgtk hgtn
  have hrho_eq : lshRho p₁ p₂ =
      lshRho (drpCollisionProb r (distDMax T w hw d hd1 hd pk.fst pk.snd))
        (drpCollisionProb r (distDMax T w hw d hd1 hd pn.fst pn.snd)) :=
    lshRho_pow hd1
  have hpow_le : (n : ℝ) ^ (1 + lshRho p₁ p₂) ≤
      (n : ℝ) ^ (1 + 1 / contrast T hw d hd1 hd ε k hk1 hn1 hkn hnc) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
    rw [hrho_eq]
    linarith
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hscale : 4 * (n : ℝ) ^ (1 + lshRho p₁ p₂) * Real.log (1 / δ) ≤
      4 * (n : ℝ) ^ (1 + 1 / contrast T hw d hd1 hd ε k hk1 hn1 hkn hnc) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hlogδ
  linarith

/-- **Unconditional `d = 1` specialization with witness `r > 0`**: for `d = 1` (any `D ≥ 1`),
`dist_1^max = dist_1` eliminates the `dist_d^max`-ordering hypotheses automatically, and whenever
`dist_1(p_k) > 0` and `contrast > 1`, `exists_r_lshRho_p2Stable_lt_inv` provides a concrete
quantization width `r > 0` where `ρ < 1 / c` holds unconditionally. -/
theorem theorem_expected_dist_comps_dim_one_exists_r {n D w : ℕ} (T : MultiTimeSeries n D)
    (hw1 : 1 ≤ w) (hw : w ≤ n) (hD : 1 ≤ D) (ε : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (hkn : k ≤ (validPairs n w ε).card) (hnc : n ≤ (validPairs n w ε).card)
    (hpos_k : 0 < distDMax T w hw 1 le_rfl hD (kthMotif T hw 1 hD ε k hk1 hkn).fst
      (kthMotif T hw 1 hD ε k hk1 hkn).snd)
    (hc : 1 < contrast T hw 1 le_rfl hD ε k hk1 hn1 hkn hnc) :
    ∃ r > 0,
      ∀ (L i' : ℕ) {δ : ℝ}, 0 < δ → δ ≤ 1 →
        optPrefixReal n (pairProb T hw r 1 le_rfl hD (kthMotif T hw 1 hD ε n hn1 hnc)) ≤
          (i' : ℝ) →
        Real.log (1 / δ) /
          pairProb T hw r 1 le_rfl hD (kthMotif T hw 1 hD ε k hk1 hkn) ^ i' ≤ (L : ℝ) →
        δ < (1 - pairProb T hw r 1 le_rfl hD
          (kthMotif T hw 1 hD ε k hk1 hkn) ^ (i' + 1)) ^ L →
        expectedDistComps (validPairs n w ε) (pairProb T hw r 1 le_rfl hD) i'
            (Real.log (1 / δ) / pairProb T hw r 1 le_rfl hD
              (kthMotif T hw 1 hD ε k hk1 hkn) ^ i') +
          expectedDistComps (validPairs n w ε) (pairProb T hw r 1 le_rfl hD) (i' + 1)
            ((L : ℝ) - Real.log (1 / δ) / pairProb T hw r 1 le_rfl hD
              (kthMotif T hw 1 hD ε k hk1 hkn) ^ i') ≤
          (L : ℝ) * k +
            4 * (n : ℝ) ^ (1 + 1 / contrast T hw 1 le_rfl hD ε k hk1 hn1 hkn hnc) *
              Real.log (1 / δ) := by
  set pk := kthMotif T hw 1 hD ε k hk1 hkn
  set pn := kthMotif T hw 1 hD ε n hn1 hnc
  set Rk := distDMax T w hw 1 le_rfl hD pk.fst pk.snd
  set Rn := distDMax T w hw 1 le_rfl hD pn.fst pn.snd
  set c := contrast T hw 1 le_rfl hD ε k hk1 hn1 hkn hnc
  have hRn_eq : c * Rk = Rn := div_mul_cancel₀ Rn hpos_k.ne'
  have hRn_pos : 0 < Rn := by rw [← hRn_eq]; exact mul_pos (zero_lt_one.trans hc) hpos_k
  obtain ⟨r, hr, hrho_lt⟩ := exists_r_lshRho_p2Stable_lt_inv hpos_k hc
  have hrho_r : lshRho (drpCollisionProb r Rk) (drpCollisionProb r Rn) < 1 / c := by
    have := hrho_lt r le_rfl
    rwa [hRn_eq] at this
  refine ⟨r, hr, fun L i' δ hδ0 hδ1 hi' hL_ge hL_fail => ?_⟩
  have hmax_k : ∀ p ∈ fartherPairsGt T hw 1 hD ε k,
      distDMax T w hw 1 le_rfl hD pk.fst pk.snd ≤ distDMax T w hw 1 le_rfl hD p.fst p.snd := by
    intro p hp
    rw [distDMax_eq_distD_of_one, distDMax_eq_distD_of_one]
    exact distD_kthMotif_le_of_mem_fartherPairsGt T hw 1 hD ε k hk1 hkn hp
  have hmax_n : ∀ p ∈ fartherPairsGt T hw 1 hD ε n,
      distDMax T w hw 1 le_rfl hD pn.fst pn.snd ≤ distDMax T w hw 1 le_rfl hD p.fst p.snd := by
    intro p hp
    rw [distDMax_eq_distD_of_one, distDMax_eq_distD_of_one]
    exact distD_kthMotif_le_of_mem_fartherPairsGt T hw 1 hD ε n hn1 hnc hp
  exact theorem_expected_dist_comps_contrast T hw1 hw hr 1 le_rfl hD ε k hk1 hn1 hkn hnc hδ0 hδ1
    hRn_pos hi' hL_ge hL_fail hmax_k hmax_n hrho_r.le

/-! ### Exact Expectation Bridge for `D = d = 1` and `D = d = 2` Counterexample -/

/-- Exact number of distance evaluations for a single pair `(a, b)` in repetition `l` across outer
levels `K, K - 1, ..., m` under Section 6.2 duplicate skipping (`main.tex:968`): level `ℓ`
evaluates `(a, b)` iff it collides at prefix length `ℓ` and did not already collide at `ℓ + 1`. -/
noncomputable def dedupPairEvaluations {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (s : HashSeeds w D K L) (l : Fin L) (m : ℕ)
    (a b : Fin (n - w + 1)) : ℕ := by
  classical
  exact ∑ ℓ ∈ Finset.Icc m K,
    if hℓ : ℓ ≤ K then
      if d ≤ collisionWeight T hw r s ℓ hℓ l a b ∧
          (∀ hℓ1 : ℓ + 1 ≤ K, ¬ d ≤ collisionWeight T hw r s (ℓ + 1) hℓ1 l a b) then 1 else 0
    else 0

/-- Telescoping identity for Section 6.2 duplicate skipping (`main.tex:968`): because collision
weights are antitone in prefix length (`collisionWeight_anti_prefix`), a pair is evaluated at most
once across levels `K, ..., m` in repetition `l`, and is evaluated once iff `W_{m,l}(a, b) ≥ d`. -/
theorem dedupPairEvaluations_eq_indicator {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (s : HashSeeds w D K L) (l : Fin L) (m : ℕ) (hm : m ≤ K)
    (a b : Fin (n - w + 1)) :
    dedupPairEvaluations T hw r d s l m a b =
      (by classical exact if d ≤ collisionWeight T hw r s m hm l a b then 1 else 0) := by
  classical
  set P : (ℓ : ℕ) → ℓ ≤ K → Prop := fun ℓ hℓ => d ≤ collisionWeight T hw r s ℓ hℓ l a b
  have hanti : ∀ {ℓ₁ ℓ₂ : ℕ} (h1 : ℓ₁ ≤ ℓ₂) (h2 : ℓ₂ ≤ K),
      P ℓ₂ h2 → P ℓ₁ (h1.trans h2) := fun h1 h2 hp =>
    hp.trans (collisionWeight_anti_prefix T hw r s h1 h2 l a b)
  suffices ∀ t : ℕ, ∀ m' : ℕ, (hm' : m' ≤ K) → K - m' = t →
      dedupPairEvaluations T hw r d s l m' a b = (if P m' hm' then 1 else 0) from
    this (K - m) m hm rfl
  intro t
  induction t with
  | zero =>
    intro m' hm' hsub
    have hmeq : m' = K := by omega
    subst m'
    simp only [dedupPairEvaluations, Finset.Icc_self, Finset.sum_singleton, le_rfl, ↓reduceDIte]
    have hno : ∀ h : K + 1 ≤ K, ¬ d ≤ collisionWeight T hw r s (K + 1) h l a b := fun h => by omega
    simp [P, hno]
  | succ t ih =>
    intro m' hm' hsub
    have hm1 : m' + 1 ≤ K := by omega
    have hsplit : Finset.Icc m' K = insert m' (Finset.Icc (m' + 1) K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m' ∉ Finset.Icc (m' + 1) K := by simp
    unfold dedupPairEvaluations
    rw [hsplit, Finset.sum_insert hnotmem]
    have hrec := ih (m' + 1) hm1 (by omega)
    unfold dedupPairEvaluations at hrec
    rw [hrec]
    simp only [hm', ↓reduceDIte]
    by_cases hPm1 : P (m' + 1) hm1
    · have hPm : P m' hm' := hanti (Nat.le_succ m') hm1 hPm1
      have hlt : m' < K := by omega
      simp [P, hPm, hPm1, hlt]
    · by_cases hPm : P m' hm'
      · simp [P, hPm, hPm1]
      · simp [P, hPm, hPm1]

/-- Exact total number of distance computations carried out across all valid pairs and repetitions
up to iteration `(i', j')` (with Section 6.2 duplicate skipping, `main.tex:845-850, 968`). -/
noncomputable def actualDistCompsUpTo {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (d : ℕ) (ε : ℝ) (i' j' : ℕ) (s : HashSeeds w D K L) : ℕ :=
  if i' < K then
    ∑ p ∈ validPairs n w ε, ∑ l : Fin L,
      if l.1 < j' then dedupPairEvaluations T hw r d s l i' p.fst p.snd
      else dedupPairEvaluations T hw r d s l (i' + 1) p.fst p.snd
  else
    ∑ p ∈ validPairs n w ε, ∑ l : Fin L,
      if l.1 < j' then dedupPairEvaluations T hw r d s l i' p.fst p.snd else 0

/-- **Exact expectation bridge for `D = d = 1`**: under `momentiMeasure w r 1 K L`, the Bochner
expectation of `actualDistCompsUpTo` up to iteration `(i', j')` (`i' < K, j' ≤ L`) equals
`ED(i', j') + ED(i' + 1, L - j')` (`eq:iprime-distcomps`, `main.tex:846-848`). -/
theorem integral_actualDistCompsUpTo_eq_lt {n w K L : ℕ} (T : MultiTimeSeries n 1) (hw : w ≤ n)
    {r : ℝ} (hr : 0 < r) (ε : ℝ) {i' j' : ℕ} (hlt : i' < K) (hj' : j' ≤ L) :
    ∫ s, (actualDistCompsUpTo T hw r 1 ε i' j' s : ℝ) ∂(momentiMeasure w r 1 K L) =
      expectedDistComps (validPairs n w ε) (pairProb T hw r 1 le_rfl le_rfl) i' j' +
        expectedDistComps (validPairs n w ε) (pairProb T hw r 1 le_rfl le_rfl) (i' + 1)
          ((L : ℝ) - j') := by
  classical
  set μ := momentiMeasure w r 1 K L
  have := isProbabilityMeasure_momentiMeasure w hr 1 K L
  have hmeas_ind : ∀ (m : ℕ) (hm : m ≤ K) (l : Fin L) (a b : Fin (n - w + 1)),
      MeasurableSet {s : HashSeeds w 1 K L | 1 ≤ collisionWeight T hw r s m hm l a b} :=
    fun m hm l a b => measurableSet_collisionWeight_ge T hw r m hm l 1 a b
  have hint_ind : ∀ (m : ℕ) (hm : m ≤ K) (l : Fin L) (p : SubseqPair n w),
      Integrable (fun s : HashSeeds w 1 K L =>
        ((if 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd then (1 : ℕ) else 0) : ℝ)) μ := by
    intro m hm l p
    have heq : (fun s : HashSeeds w 1 K L =>
        ((if 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd then (1 : ℕ) else 0) : ℝ)) =
        Set.indicator {s | 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd}
          (1 : HashSeeds w 1 K L → ℝ) := by
      ext s; by_cases h : 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd <;> simp [h]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator (hmeas_ind m hm l p.fst p.snd)
  have hval_ind : ∀ (m : ℕ) (hm : m ≤ K) (l : Fin L) (p : SubseqPair n w),
      ∫ s, ((if 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd then (1 : ℕ) else 0) : ℝ) ∂μ =
        pairProb T hw r 1 le_rfl le_rfl p ^ m := by
    intro m hm l p
    have heq : (fun s : HashSeeds w 1 K L =>
        ((if 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd then (1 : ℕ) else 0) : ℝ)) =
        Set.indicator {s | 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd}
          (1 : HashSeeds w 1 K L → ℝ) := by
      ext s; by_cases h : 1 ≤ collisionWeight T hw r s m hm l p.fst p.snd <;> simp [h]
    rw [heq, integral_indicator_one (hmeas_ind m hm l p.fst p.snd)]
    have hprob := prob_collisionWeight_ge_one_dim_one T hw hr m hm l p.fst p.snd
    simpa [μ, pairProb, pow_one] using hprob
  have hfun : (fun s : HashSeeds w 1 K L =>
      (actualDistCompsUpTo T hw r 1 ε i' j' s : ℝ)) =
      fun s => ∑ p ∈ validPairs n w ε, ∑ l : Fin L,
        if l.1 < j' then
          ((if 1 ≤ collisionWeight T hw r s i' hlt.le l p.fst p.snd then (1 : ℕ) else 0) : ℝ)
        else
          ((if 1 ≤ collisionWeight T hw r s (i' + 1) hlt l p.fst p.snd
            then (1 : ℕ) else 0) : ℝ) := by
    ext s
    simp only [actualDistCompsUpTo, hlt, ↓reduceIte, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l.1 < j'
    · simp only [hl, ↓reduceIte, dedupPairEvaluations_eq_indicator T hw r 1 s l i' hlt.le
        p.fst p.snd]
      split_ifs <;> simp
    · simp only [hl, ↓reduceIte, dedupPairEvaluations_eq_indicator T hw r 1 s l (i' + 1) hlt
        p.fst p.snd]
      split_ifs <;> simp
  rw [hfun]
  have hint_inner : ∀ p ∈ validPairs n w ε, ∀ l ∈ (Finset.univ : Finset (Fin L)),
      Integrable (fun s : HashSeeds w 1 K L =>
        if l.1 < j' then
          ((if 1 ≤ collisionWeight T hw r s i' hlt.le l p.fst p.snd then (1 : ℕ) else 0) : ℝ)
        else
          ((if 1 ≤ collisionWeight T hw r s (i' + 1) hlt l p.fst p.snd then (1 : ℕ) else 0) : ℝ))
        μ := by
    intro p _ l _
    split_ifs
    · exact hint_ind i' hlt.le l p
    · exact hint_ind (i' + 1) hlt l p
  rw [integral_finsetSum _ fun p hp => integrable_finsetSum _ fun l hl => hint_inner p hp l hl]
  have hterm : ∀ p ∈ validPairs n w ε,
      ∫ s, (∑ l : Fin L, if l.1 < j' then
          ((if 1 ≤ collisionWeight T hw r s i' hlt.le l p.fst p.snd then (1 : ℕ) else 0) : ℝ)
        else
          ((if 1 ≤ collisionWeight T hw r s (i' + 1) hlt l p.fst p.snd then (1 : ℕ) else 0) : ℝ))
        ∂μ =
      (j' : ℝ) * pairProb T hw r 1 le_rfl le_rfl p ^ i' +
        ((L : ℝ) - j') * pairProb T hw r 1 le_rfl le_rfl p ^ (i' + 1) := by
    intro p hp
    rw [integral_finsetSum _ fun l hl => hint_inner p hp l hl]
    have hsplit : ∑ l : Fin L,
        ∫ s, (if l.1 < j' then
          ((if 1 ≤ collisionWeight T hw r s i' hlt.le l p.fst p.snd then (1 : ℕ) else 0) : ℝ)
        else
          ((if 1 ≤ collisionWeight T hw r s (i' + 1) hlt l p.fst p.snd then (1 : ℕ) else 0) : ℝ))
        ∂μ =
        ∑ l : Fin L, if l.1 < j' then pairProb T hw r 1 le_rfl le_rfl p ^ i'
          else pairProb T hw r 1 le_rfl le_rfl p ^ (i' + 1) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs
      · exact hval_ind i' hlt.le l p
      · exact hval_ind (i' + 1) hlt l p
    rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_lt : (Finset.univ.filter fun l : Fin L => l.1 < j').card = j' := by
      have hbij : (Finset.univ.filter fun l : Fin L => l.1 < j').card =
          (Finset.univ : Finset (Fin j')).card := by
        refine Finset.card_bij (fun l hl => ⟨l.1, (Finset.mem_filter.mp hl).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (congrArg (Fin.val : Fin j' → ℕ) hab))
          (fun k _ => ⟨⟨k.1, lt_of_lt_of_le k.2 hj'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            k.2⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hcard_ge : (Finset.univ.filter fun l : Fin L => ¬ l.1 < j').card = L - j' := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
        (p := fun l : Fin L => l.1 < j')
      rw [hcard_lt, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [hcard_lt, hcard_ge, Nat.cast_sub hj']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-- Concrete 4-sample 2D time series (`T 0 = [0, 1, 0, 1]`, `T 1 = [0, 1, 1, 0]`) witnessing that
`p_{ab} = P(dist_2^max)^2 < Pr[W_{1,0} ≥ 2] = P(dist_2^max)` for `D = d = 2`. -/
def pabCeTimeSeries : MultiTimeSeries 4 2 := fun f t =>
  match f.1, t.1 with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 0
  | 0, 3 => 1
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => 0
  | _, _ => 0

/-- Canonical pair `(0, 2)` in `pabCeTimeSeries` (`w = 2`). -/
def pabCePair : SubseqPair 4 2 := ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩

/-- **Counterexample to `p_{ab} = Pr[W_{1,0} ≥ d]` for `D = d = 2`**: on `pabCeTimeSeries`
(`n = 4, w = 2, D = 2, d = 2, K = 1, L = 1, r = 4`), pair `pabCePair = (0, 2)` has `0`-th
dimension distance `0` and `1`-st dimension distance `> 0`, so `pairProb = P(4, dist_2^max)^2` is
**strictly smaller** than the true collision probability `Pr[W_{1,0} ≥ 2] = P(4, dist_2^max)`. -/
theorem counterexample_pab_lt_true_prob :
    pairProb pabCeTimeSeries (by decide) 4 2 (by decide) le_rfl pabCePair <
      (momentiMeasure 2 4 2 1 1).real
        {s | 2 ≤ collisionWeight pabCeTimeSeries (by decide) 4 s 1 le_rfl ⟨0, by decide⟩
          pabCePair.fst pabCePair.snd} := by
  have hr : (0 : ℝ) < 4 := by norm_num
  have := isProbabilityMeasure_momentiMeasure 2 hr 2 1 1
  have h0eq : subseq (pabCeTimeSeries 0) 2 (by decide) pabCePair.snd =
      subseq (pabCeTimeSeries 0) 2 (by decide) pabCePair.fst := by
    ext i; fin_cases i <;> rfl
  have haff0 : zNormalize (subseq (pabCeTimeSeries 0) 2 (by decide) pabCePair.snd) =
      zNormalize (subseq (pabCeTimeSeries 0) 2 (by decide) pabCePair.fst) :=
    congrArg zNormalize h0eq
  have hdim0 : subseqDimDist pabCeTimeSeries 2 (by decide) pabCePair.fst pabCePair.snd 0 = 0 := by
    rw [subseqDimDist_eq_norm, haff0, sub_self, norm_zero]
  have hdim1_pos :
      0 < subseqDimDist pabCeTimeSeries 2 (by decide) pabCePair.fst pabCePair.snd 1 := by
    by_contra hle
    push Not at hle
    have hzero : subseqDimDist pabCeTimeSeries 2 (by decide) pabCePair.fst pabCePair.snd 1 = 0 :=
      le_antisymm hle (subseqDimDist_nonneg _ _ _ _ _ _)
    rw [subseqDimDist_eq_norm, norm_eq_zero, sub_eq_zero] at hzero
    have h0 := congrFun (congrArg WithLp.ofLp hzero) ⟨0, by decide⟩
    have hμx : subseqMean (subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.fst) = 1 / 2 := by
      simp [subseqMean_eq, Fin.sum_univ_two, subseq_apply, pabCeTimeSeries, pabCePair]
    have hμy : subseqMean (subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.snd) = 1 / 2 := by
      simp [subseqMean_eq, Fin.sum_univ_two, subseq_apply, pabCeTimeSeries, pabCePair]
    have hσx_pos : 0 < subseqStd (subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.fst) := by
      rw [subseqStd_eq, hμx]
      apply Real.sqrt_pos.mpr
      simp [Fin.sum_univ_two, subseq_apply, pabCeTimeSeries, pabCePair]
      norm_num
    have hσy_pos : 0 < subseqStd (subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.snd) := by
      rw [subseqStd_eq, hμy]
      apply Real.sqrt_pos.mpr
      simp [Fin.sum_univ_two, subseq_apply, pabCeTimeSeries, pabCePair]
      norm_num
    have h0_num : subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.fst ⟨0, by decide⟩ = 0 := rfl
    have h1_num : subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.snd ⟨0, by decide⟩ = 1 := rfl
    rw [zNormalize_apply, zNormalize_apply, hμx, hμy, h0_num, h1_num] at h0
    have hlhs : ((0 : ℝ) - 1 / 2) /
        subseqStd (subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.fst) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hσx_pos
    have hrhs : 0 < ((1 : ℝ) - 1 / 2) /
        subseqStd (subseq (pabCeTimeSeries 1) 2 (by decide) pabCePair.snd) :=
      div_pos (by norm_num) hσy_pos
    linarith
  have hmax : distDMax pabCeTimeSeries 2 (by decide) 2 (by decide) le_rfl
      pabCePair.fst pabCePair.snd =
      subseqDimDist pabCeTimeSeries 2 (by decide) pabCePair.fst pabCePair.snd 1 := by
    have hF : IsMinDimSubset pabCeTimeSeries 2 (by decide) 2 le_rfl pabCePair.fst pabCePair.snd
        Finset.univ := by
      have hcard : dimsD pabCeTimeSeries 2 (by decide) 2 le_rfl pabCePair.fst pabCePair.snd =
          Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [dimsD_card, Fintype.card_fin])
      refine isMinDimSubset_iff.mpr ⟨by simp, ?_⟩
      rw [← sum_dimsD_eq_distD pabCeTimeSeries 2 (by decide) 2 le_rfl pabCePair.fst pabCePair.snd,
        hcard]
    rw [← distDMax_eq_of_isMin pabCeTimeSeries 2 (by decide) 2 (by decide) le_rfl _ _ hF]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv, hdim0, hdim1_pos.le]
  have hmiss := prob_missedUpTo_dim2_of_dim0_eq (L := 1) pabCeTimeSeries (by decide) hr
    pabCePair.fst pabCePair.snd haff0
  have hcompl_eq : {s : HashSeeds 2 2 1 1 |
      missedUpTo pabCeTimeSeries (by decide) 4 2 s 1 1 pabCePair.fst pabCePair.snd} =
      {s : HashSeeds 2 2 1 1 |
        2 ≤ collisionWeight pabCeTimeSeries (by decide) 4 s 1 le_rfl ⟨0, by decide⟩
          pabCePair.fst pabCePair.snd}ᶜ := by
    ext s
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      missedUpTo_iff_box pabCeTimeSeries (by decide) 4 2 s le_rfl le_rfl
        pabCePair.fst pabCePair.snd]
    constructor
    · intro h hge
      have hlt := h.1 ⟨0, by decide⟩ (by decide)
      omega
    · intro hnot
      refine ⟨fun l _ => ?_, fun h => by omega⟩
      have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hl0
      omega
  have hmeas : MeasurableSet {s : HashSeeds 2 2 1 1 |
      2 ≤ collisionWeight pabCeTimeSeries (by decide) 4 s 1 le_rfl ⟨0, by decide⟩
        pabCePair.fst pabCePair.snd} :=
    measurableSet_collisionWeight_ge pabCeTimeSeries (by decide) 4 1 le_rfl ⟨0, by decide⟩ 2
      pabCePair.fst pabCePair.snd
  rw [hcompl_eq, probReal_compl_eq_one_sub hmeas, pow_one] at hmiss
  have htrue : (momentiMeasure 2 4 2 1 1).real
      {s | 2 ≤ collisionWeight pabCeTimeSeries (by decide) 4 s 1 le_rfl ⟨0, by decide⟩
        pabCePair.fst pabCePair.snd} =
      drpCollisionProb 4
        (subseqDimDist pabCeTimeSeries 2 (by decide) pabCePair.fst pabCePair.snd 1) := by
    linarith
  rw [htrue, pairProb, hmax]
  set p := drpCollisionProb 4
    (subseqDimDist pabCeTimeSeries 2 (by decide) pabCePair.fst pabCePair.snd 1)
  have hp0 : 0 < p := p2StableProb_pos hr hdim1_pos.le
  have hp1 : p < 1 := by
    have h := p2StableProb_strictAnti hr le_rfl hdim1_pos
    rwa [p2StableProb_zero] at h
  nlinarith

/-! ### Section 5.3: Hash Index Construction via FFT (Lemma 5.6) and Space Complexity (Theorem 5.7)
-/

/-- Exact sliding dot product `∑ t : Fin w, T(u + t) * a(t)` for window start `u : Fin (n - w + 1)`.
-/
def slidingDotProduct {n w : ℕ} (T : TimeSeries n) (hw : w ≤ n) (a : Fin w → ℝ)
    (u : Fin (n - w + 1)) : ℝ :=
  ∑ t : Fin w, T ⟨u.1 + t.1, by omega⟩ * a t

/-- Connection between z-normalized DRP projections and raw sliding dot products (`main.tex:889`,
MASS-style cyclic convolution):
`⟪zNormalize (subseq T w hw u), a⟫ = (slidingDotProduct T hw a u - μ_u * ∑ a) / σ_u`. -/
theorem inner_zNormalize_eq_slidingDotProduct {n w : ℕ} (T : TimeSeries n) (hw : w ≤ n)
    (a : Fin w → ℝ) (u : Fin (n - w + 1)) :
    ⟪zNormalize (subseq T w hw u), WithLp.toLp 2 a⟫ =
      (slidingDotProduct T hw a u - subseqMean (subseq T w hw u) * ∑ t : Fin w, a t) /
        subseqStd (subseq T w hw u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, zNormalize_apply, slidingDotProduct, subseq_apply]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Exponent `k` for the power-of-two FFT length `2 ^ (k + 1)` covering `2 * n` samples. -/
abbrev fftPowExp (n : ℕ) : ℕ :=
  Nat.log 2 (2 * n - 1)

/-- Power-of-two FFT length `N = 2 ^ (fftPowExp n + 1)`. -/
abbrev fftPadLen (n : ℕ) : ℕ :=
  2 ^ (fftPowExp n + 1)

/-- Zero-padded time series vector of length `fftPadLen n` in `ℂ`. -/
def padTimeSeries {n : ℕ} (T : TimeSeries n) (j : Fin (fftPadLen n)) : ℂ :=
  if h : j.1 < n then (T ⟨j.1, h⟩ : ℂ) else 0

/-- Reversed and zero-padded projection vector `a` of length `fftPadLen n` in `ℂ`. -/
def padRevVector {n w : ℕ} (a : Fin w → ℝ) (j : Fin (fftPadLen n)) : ℂ :=
  if h : j.1 < w then (a ⟨w - 1 - j.1, by omega⟩ : ℂ) else 0

/-- Principal `2 ^ (fftPowExp n + 1)`-th complex root of unity `exp(2 π i / N)`. -/
noncomputable def fftRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / (fftPadLen n : ℂ))

/-- Reciprocal length `N⁻¹` in `ℂ`. -/
noncomputable def fftInvLen (n : ℕ) : ℂ :=
  (fftPadLen n : ℂ)⁻¹

/-- Arithmetic-query program (`FreeM (ArithQuery ℂ)`) computing all `n - w + 1` sliding dot
products of `T` against `a` via one call to `Cslib.Query.fftMul` (`lemma:line3`, `main.tex:889`). -/
noncomputable def slidingDotProductsFFT {n w : ℕ} (T : TimeSeries n) (_hw : w ≤ n)
    (a : Fin w → ℝ) : FreeM (ArithQuery ℂ) (Fin (n - w + 1) → ℂ) := do
  let conv ← Cslib.Query.fftMul (fftPowExp n) (fftRoot n) (fftInvLen n)
    (padTimeSeries T) (padRevVector a)
  return fun u =>
    if h : u.1 + (w - 1) < fftPadLen n then conv ⟨u.1 + (w - 1), h⟩ else 0

/-- Arithmetic-query program computing all `D * L * K` sliding dot products needed for Line 3 of
Algorithm 1 (`lemma:line3`, `main.tex:884-890`). -/
noncomputable def buildHashIndexDotProducts {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (a : Fin D → Fin L → Fin K → Fin w → ℝ) :
    FreeM (ArithQuery ℂ)
      (List.Vector (List.Vector (List.Vector (Fin (n - w + 1) → ℂ) K) L) D) :=
  List.Vector.mOfFn fun f : Fin D =>
    List.Vector.mOfFn fun l : Fin L =>
      List.Vector.mOfFn fun j : Fin K =>
        slidingDotProductsFFT (T f) hw (a f l j)

private theorem two_mul_le_fftPadLen {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ fftPadLen n := by
  have hlt : 2 * n - 1 < 2 ^ (Nat.log 2 (2 * n - 1) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two (2 * n - 1)
  change 2 * n ≤ 2 ^ (Nat.log 2 (2 * n - 1) + 1)
  omega

private theorem fftPadLen_le_four_mul {n : ℕ} (hn : 2 ≤ n) : fftPadLen n ≤ 4 * n := by
  have hle : 2 ^ Nat.log 2 (2 * n - 1) ≤ 2 * n - 1 :=
    Nat.pow_log_le_self 2 (by omega)
  change 2 ^ (Nat.log 2 (2 * n - 1) + 1) ≤ 4 * n
  rw [pow_succ]
  omega

private theorem fftPowExp_succ_le {n : ℕ} (hn : 2 ≤ n) :
    fftPowExp n + 1 ≤ 3 * Nat.log 2 n := by
  have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hmono : Nat.log 2 (2 * n - 1) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
  have hmul : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
    rw [mul_comm, Nat.log_mul_base one_lt_two (by omega)]
  change Nat.log 2 (2 * n - 1) + 1 ≤ 3 * Nat.log 2 n
  omega

private theorem fftRoot_pow_eq_neg_one (n : ℕ) : (fftRoot n) ^ (2 ^ fftPowExp n) = -1 := by
  rw [fftRoot, ← Complex.exp_nat_mul]
  have hN : (fftPadLen n : ℂ) = 2 * ((2 ^ fftPowExp n : ℕ) : ℂ) := by
    change ((2 ^ (fftPowExp n + 1) : ℕ) : ℂ) = 2 * ((2 ^ fftPowExp n : ℕ) : ℂ)
    rw [pow_succ']
    push_cast
    rfl
  have hne : ((2 ^ fftPowExp n : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have harg : ((2 ^ fftPowExp n : ℕ) : ℂ) * (2 * π * Complex.I / (fftPadLen n : ℂ)) =
      π * Complex.I := by
    rw [hN]
    field_simp [hne]
  rw [harg, Complex.exp_pi_mul_I]

private theorem fftInvLen_mul_eq_one (n : ℕ) :
    fftInvLen n * (2 ^ (fftPowExp n + 1) : ℂ) = 1 := by
  have hne : (2 ^ (fftPowExp n + 1) : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [fftInvLen]
  change ((2 ^ (fftPowExp n + 1) : ℕ) : ℂ)⁻¹ * (2 ^ (fftPowExp n + 1) : ℂ) = 1
  push_cast
  exact inv_mul_cancel₀ hne

/-- **Correctness of `slidingDotProductsFFT`**: under the honest arithmetic oracle, for any
`2 ≤ n` and `1 ≤ w ≤ n`, `slidingDotProductsFFT T hw a` returns the exact complex-cast sliding
dot products `∑ t : Fin w, T(u + t) * a(t)` for every `u : Fin (n - w + 1)`. -/
theorem eval_slidingDotProductsFFT {n w : ℕ} (hn : 2 ≤ n) (hw1 : 1 ≤ w) (hw : w ≤ n)
    (T : TimeSeries n) (a : Fin w → ℝ) (u : Fin (n - w + 1)) :
    (slidingDotProductsFFT T hw a).eval ArithQuery.honest u =
      (slidingDotProduct T hw a u : ℂ) := by
  have hN : 2 * n ≤ fftPadLen n := two_mul_le_fftPadLen hn
  have hk_lt : u.1 + (w - 1) < fftPadLen n := by omega
  simp only [slidingDotProductsFFT, FreeM.eval_bind, FreeM.eval_pure, hk_lt, ↓reduceDIte]
  rw [eval_fftMul (fftRoot_pow_eq_neg_one n) (fftInvLen_mul_eq_one n)]
  unfold Cslib.cyclicConv
  rw [slidingDotProduct, Complex.ofReal_sum]
  set k : Fin (fftPadLen n) := ⟨u.1 + (w - 1), hk_lt⟩
  set S : Finset (Fin (fftPadLen n)) :=
    Finset.univ.filter fun i : Fin (fftPadLen n) => u.1 ≤ i.1 ∧ i.1 ≤ u.1 + (w - 1)
  have hzero : ∀ i : Fin (fftPadLen n), i ∉ S →
      padTimeSeries T i * padRevVector a (k - i) = 0 := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hi
    by_cases hin : i.1 < n
    · have hsub_ge : w ≤ ((k - i : Fin (fftPadLen n)) : ℕ) := by
        rw [Fin.val_sub]
        rcases hi with hlt_u | hgt_k
        · have hlt : (fftPadLen n - i.1 + k.1) % fftPadLen n = k.1 - i.1 := by
            have h1 : fftPadLen n - i.1 + k.1 = fftPadLen n + (k.1 - i.1) := by
              change fftPadLen n - i.1 + (u.1 + (w - 1)) =
                fftPadLen n + (u.1 + (w - 1) - i.1)
              omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hlt]
          change w ≤ u.1 + (w - 1) - i.1
          omega
        · have hlt : (fftPadLen n - i.1 + k.1) % fftPadLen n = fftPadLen n - i.1 + k.1 := by
            apply Nat.mod_eq_of_lt
            change fftPadLen n - i.1 + (u.1 + (w - 1)) < fftPadLen n
            omega
          rw [hlt]
          change w ≤ fftPadLen n - i.1 + (u.1 + (w - 1))
          omega
      have hpad0 : padRevVector a (k - i) = 0 := by
        simp only [padRevVector, show ¬ ((k - i : Fin (fftPadLen n)) : ℕ) < w by omega, ↓reduceDIte]
      rw [hpad0, mul_zero]
    · have hpad0 : padTimeSeries T i = 0 := by simp only [padTimeSeries, hin, ↓reduceDIte]
      rw [hpad0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hzero i hi]
  refine (Finset.sum_bij (fun (t : Fin w) _ => (⟨u.1 + t.1, by omega⟩ : Fin (fftPadLen n)))
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
    (fun t₁ _ t₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun i hi => by
      have hi' := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1 - u.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun t _ => ?_)).symm
  have hi_lt : u.1 + t.1 < n := by omega
  have hsub_val : ((k - ⟨u.1 + t.1, by omega⟩ : Fin (fftPadLen n)) : ℕ) = w - 1 - t.1 := by
    rw [Fin.val_sub]
    have h1 : fftPadLen n - (u.1 + t.1) + k.1 = fftPadLen n + (w - 1 - t.1) := by
      change fftPadLen n - (u.1 + t.1) + (u.1 + (w - 1)) = fftPadLen n + (w - 1 - t.1)
      omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsub_lt : ((k - ⟨u.1 + t.1, by omega⟩ : Fin (fftPadLen n)) : ℕ) < w := by omega
  simp only [padTimeSeries, padRevVector, hi_lt, hsub_lt, ↓reduceDIte, Complex.ofReal_mul]
  congr 2
  exact congrArg a (Fin.ext (by dsimp; rw [hsub_val]; omega))

/-- Query-count upper bound for one sliding dot product via FFT: at most `84 * n * Nat.log 2 n`
arithmetic queries under every oracle (`n ≥ 2`). -/
theorem countQueries_slidingDotProductsFFT_le {n w : ℕ} (hn : 2 ≤ n) (T : TimeSeries n)
    (hw : w ≤ n) (a : Fin w → ℝ)
    (oracle : {ι : Type} → ArithQuery ℂ ι → ι) :
    (slidingDotProductsFFT T hw a).countQueries oracle ≤ 84 * n * Nat.log 2 n := by
  simp only [slidingDotProductsFFT, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  have hfft := countQueries_fftMul_le oracle (fftPowExp n) (fftRoot n) (fftInvLen n)
    (padTimeSeries T) (padRevVector a)
  rw [Nat.log_pow one_lt_two] at hfft
  have hN : 2 ^ (fftPowExp n + 1) ≤ 4 * n := fftPadLen_le_four_mul hn
  have hlog : fftPowExp n + 1 ≤ 3 * Nat.log 2 n := fftPowExp_succ_le hn
  calc (fftMul (fftPowExp n) (fftRoot n) (fftInvLen n) (padTimeSeries T)
          (padRevVector a)).countQueries oracle
      ≤ 7 * 2 ^ (fftPowExp n + 1) * (fftPowExp n + 1) := hfft
    _ ≤ 7 * (4 * n) * (3 * Nat.log 2 n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 7 hN) hlog
    _ = 84 * n * Nat.log 2 n := by ring

/-- **Correctness of `buildHashIndexDotProducts`**: for every dimension `f`, repetition `l`,
hash coordinate `j`, and window start `u`, the FFT index builder computes the exact sliding dot
product. -/
theorem eval_buildHashIndexDotProducts {n D w K L : ℕ} (hn : 2 ≤ n) (hw1 : 1 ≤ w) (hw : w ≤ n)
    (T : MultiTimeSeries n D) (a : Fin D → Fin L → Fin K → Fin w → ℝ)
    (f : Fin D) (l : Fin L) (j : Fin K) (u : Fin (n - w + 1)) :
    ((((buildHashIndexDotProducts T hw a).eval ArithQuery.honest).get f).get l).get j u =
      (slidingDotProduct (T f) hw (a f l j) u : ℂ) := by
  simp only [buildHashIndexDotProducts, FreeM.eval_mOfFn, List.Vector.get_ofFn]
  exact eval_slidingDotProductsFFT hn hw1 hw (T f) (a f l j) u

/-- **Lemma 5.6 (`lemma:line3`, `main.tex:884-890`)**: computing all `D * K * L` sliding dot
products for the hash index at Line 3 of Algorithm 1 via FFT cyclic convolution takes at most
`84 * D * K * L * n * Nat.log 2 n` arithmetic queries (`O(D * K * L * n log n)`). -/
theorem lemma_line3_hash_construction_time {n D w K L : ℕ} (hn : 2 ≤ n)
    (T : MultiTimeSeries n D) (hw : w ≤ n) (a : Fin D → Fin L → Fin K → Fin w → ℝ)
    (oracle : {ι : Type} → ArithQuery ℂ ι → ι) :
    (buildHashIndexDotProducts T hw a).countQueries oracle ≤
      84 * D * K * L * n * Nat.log 2 n := by
  simp only [buildHashIndexDotProducts, ArithQuery.countQueries_eq_cost_weight_one,
    FreeM.cost_mOfFn]
  calc ∑ f : Fin D, ∑ l : Fin L, ∑ j : Fin K,
        (slidingDotProductsFFT (T f) hw (a f l j)).cost oracle (ArithQuery.weight 1 1)
      ≤ ∑ _f : Fin D, ∑ _l : Fin L, ∑ _j : Fin K, (84 * n * Nat.log 2 n) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun l _ =>
          Finset.sum_le_sum fun j _ => ?_
        rw [← ArithQuery.countQueries_eq_cost_weight_one]
        exact countQueries_slidingDotProductsFFT_le hn (T f) hw (a f l j) oracle
    _ = 84 * D * K * L * n * Nat.log 2 n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- Concrete MOMENTI hash index storing all `D × L × (n - w + 1) × K` integer DRP hash entries
(`main.tex:892-895`). -/
@[ext]
structure HashIndex (n w D K L : ℕ) where
  /-- Stored integer hash bucket for dimension `f`, repetition `l`, subsequence `u`, and
  composite coordinate `j`. -/
  entries : Fin D → Fin L → Fin (n - w + 1) → Fin K → ℤ

/-- Populate the concrete `HashIndex` from `T` and sampled `HashSeeds`. -/
noncomputable def buildHashIndex {n D w K L : ℕ} (T : MultiTimeSeries n D) (hw : w ≤ n)
    (r : ℝ) (s : HashSeeds w D K L) : HashIndex n w D K L where
  entries f l u j := drpHash w r (s l f j) (zNormalize (subseq (T f) w hw u))

/-- Total number of stored integer hash entries in a `HashIndex`. -/
def HashIndex.entryCount {n w D K L : ℕ} (_ : HashIndex n w D K L) : ℕ :=
  Fintype.card (Fin D × Fin L × Fin (n - w + 1) × Fin K)

/-- Exact entry count of `HashIndex`: `K * L * D * (n - w + 1)`. -/
theorem HashIndex.entryCount_eq {n w D K L : ℕ} (idx : HashIndex n w D K L) :
    idx.entryCount = K * L * D * (n - w + 1) := by
  simp only [HashIndex.entryCount, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Theorem 5.7 (Space Complexity, `main.tex:893-895`)**: for `1 ≤ w ≤ n`, the hash index of
Algorithm 1 stores `K * L * D * (n - w + 1) ≤ K * L * D * n` integer entries
(`O(K * L * D * n)`). -/
theorem theorem_space_complexity {n w D K L : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ n)
    (idx : HashIndex n w D K L) :
    idx.entryCount ≤ K * L * D * n := by
  rw [HashIndex.entryCount_eq]
  exact Nat.mul_le_mul_left (K * L * D) (by omega)

/-! ### Non-Vacuity Witness -/

/-- Unconditional intended-domain non-vacuity witness for Section 5.3: on `pabCeTimeSeries`
(`n = 4, w = 2, D = 2, K = 3, L = 4`), `buildHashIndexDotProducts` achieves the Lemma 5.6 query
bound and `HashIndex` satisfies the Theorem 5.7 space bound with non-trivial dimensions. -/
theorem nonvacuity_complexity_bounds (a : Fin 2 → Fin 4 → Fin 3 → Fin 2 → ℝ)
    (s : HashSeeds 2 2 3 4) :
    (buildHashIndexDotProducts pabCeTimeSeries (by decide) a).countQueries ArithQuery.honest ≤
      84 * 2 * 3 * 4 * 4 * Nat.log 2 4 ∧
    (buildHashIndex pabCeTimeSeries (by decide) 4 s).entryCount = 3 * 4 * 2 * 3 ∧
    (buildHashIndex pabCeTimeSeries (by decide) 4 s).entryCount ≤ 3 * 4 * 2 * 4 :=
  ⟨lemma_line3_hash_construction_time (by decide) pabCeTimeSeries (by decide) a ArithQuery.honest,
    HashIndex.entryCount_eq _,
    theorem_space_complexity (by decide) (by decide) _⟩

end Papers.arxiv_2502_14446
