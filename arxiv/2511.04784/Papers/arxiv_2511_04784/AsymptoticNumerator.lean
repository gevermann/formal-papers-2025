module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Maleki Almani, "Insights into
   Tail-Based and Order Statistics", arXiv:2511.04784, https://arxiv.org/abs/2511.04784.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2511_04784.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2511_04784.StrongConvergence

/-!
# Bahadur Linearization and Asymptotic Normality of Upper Tail Means

Asymptotic $L^2$ Bahadur linearization, central limit theorems, and rescaled asymptotic variance
limits for the upper order-statistic tail mean and empirical indicator tail mean of independent and
identically distributed square-integrable real random variables for Hamidreza Maleki Almani,
*Insights into Tail-Based and Order Statistics* (`arXiv:2511.04784`), proved in Lean with standard
Lean axioms.

We establish:
1. A deterministic finite-sample Bahadur identity and remainder bound valid for arbitrary real
   tuples (with ties allowed), bounding the discrepancy between the threshold-shifted upper
   order-statistic sum and the population excess sum $\sum_{i=1}^n (x_i - q) \mathbf{1}_{\{x_i \ge
   q\}}$ by $|(\mathrm{tailCountLt}\, q\, x : \mathbb{R}) - (\lceil n p \rceil - 1)| \cdot
   |\mathrm{sampleQuantile}\, p\, x - q|$.
2. Quantitative $L^2(P)$ Bahadur linearization of $\sqrt{n} (U_n(p) - a_{q_p})$ toward the centered
   i.i.d. excess sum $n^{-1/2} \sum_{i=1}^n (W_i - \mathbb{E}[W_0])$, where
   $W_i = (X_i - q_p) \mathbf{1}_{\{X_i \ge q_p\}}$, assuming only square integrability
   `MemLp id 2 μ`, continuity of `cdf μ` at $q_p = \mu.\mathrm{quantile}(p)$, and right-uniqueness
   `∀ ε > 0, p < cdf μ (q_p + ε)` (without requiring a Lebesgue density).
3. Asymptotic normality (`TendstoInDistribution`) toward
   $\mathcal{N}(0, \mathrm{centeredTailVariance}\, \mu\, q_p)$ and asymptotic variance convergence
   $n \cdot \mathrm{Var}(U_n(p)) \to \mathrm{centeredTailVariance}\, \mu\, q_p$ for both
   `orderStatTailMean` and `empiricalTailMean`.

## Main declarations

* `Papers.«arxiv-2511.04784».tailCountLt`,
  `Papers.«arxiv-2511.04784».sum_indicator_Ici_eq_sum_orderStatistic`,
  `Papers.«arxiv-2511.04784».abs_orderStatTailSum_sub_indicator_sub_le`: deterministic sorting
  identity and finite-sample Bahadur remainder bound.
* `Papers.«arxiv-2511.04784».tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum`,
  `Papers.«arxiv-2511.04784».tendsto_integral_sq_sqrt_mul_empiricalTailMean_sub_centeredSum`,
  `Papers.«arxiv-2511.04784».tendsto_measureReal_abs_sqrt_mul_orderStatTailMean_sub_centeredSum_ge`:
  $L^2$ and in-probability Bahadur linearization under `MemLp id 2 μ`.
* `Papers.«arxiv-2511.04784».tendstoInDistribution_sqrt_mul_orderStatTailMean_sub`,
  `Papers.«arxiv-2511.04784».tendstoInDistribution_sqrt_mul_empiricalTailMean_sub`,
  `Papers.«arxiv-2511.04784».tendsto_nat_mul_variance_orderStatTailMean`,
  `Papers.«arxiv-2511.04784».tendsto_nat_mul_variance_empiricalTailMean`: central limit theorems and
  rescaled variance convergence to `centeredTailVariance μ (μ.quantile p)`.

## Source correspondence

From `Ptail.tex` (`arXiv:2511.04784`, Section 5
`\label{sect: Asymp.Dist.Num}`, lines 686–820):
* Theorem 5.1 (`\label{thm: asymp.norm}`, `\eqref{eq: UasympN}`): repaired in
  `tendstoInDistribution_sqrt_mul_orderStatTailMean_sub`,
  `tendstoInDistribution_sqrt_mul_empiricalTailMean_sub`,
  `tendsto_nat_mul_variance_orderStatTailMean`, and
  `tendsto_nat_mul_variance_empiricalTailMean` via the $L^2$ Bahadur expansion
  `tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum`.

## Formalization notes

In `arXiv:2511.04784`, Theorem 5.1 (`\label{thm: asymp.norm}`, lines 718–726) exhibits two
statement discrepancies under its stated standing assumptions (`MemLp id 2 μ` and continuity of $F$
at $q_p$), formalized with explicit counterexamples in
`Papers.«arxiv-2511.04784».AsymptoticNumeratorCounterexamples`:
1. Display `(5.2)` `\eqref{eq: UasympN}` writes the asymptotic variance factor as
   $(b^+_{q_p})^2 + (b^-_{q_p})^2 + 2 a^+_{q_p} a^-_{q_p} = \mathrm{Var}(X_1 \mathbf{1}_{\{X_1 \ge
   q_p\}})$, whereas random quantile fluctuations replace $X_1 \mathbf{1}_{\{X_1 \ge q_p\}}$ by
   $(X_1 - q_p) \mathbf{1}_{\{X_1 \ge q_p\}}$, yielding `centeredTailVariance μ q_p`.
2. Continuity of $F$ at $q_p$ alone allows flat quantile plateaus $[q_p, q_p^+]$ on which the
   limiting law is non-Gaussian; adding right-uniqueness `∀ ε > 0, p < cdf μ (μ.quantile p + ε)`
   restores asymptotic normality.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2511_04784

/-! ### 1. Deterministic Bahadur Remainder Identity and Finite-Sample Bound -/

/-- Number of sample coordinates strictly below threshold $q \in \mathbb{R}$. -/
def tailCountLt (q : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i < q).card

/-- Unfolding identity for `tailCountLt`. -/
theorem tailCountLt_def (q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    tailCountLt q x = (Finset.univ.filter fun i : Fin n ↦ x i < q).card := (rfl)

/-- Pointwise evaluation of `tailCountLt`. -/
@[simp, grind =] theorem tailCountLt_apply (q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    tailCountLt q x = (Finset.univ.filter fun i : Fin n ↦ x i < q).card := (rfl)

private lemma tailCountLt_le (q : ℝ) {n : ℕ} (x : Fin n → ℝ) : tailCountLt q x ≤ n := by
  simpa only [tailCountLt_apply, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i < q)

private lemma tailCountLt_cast_eq_sum_indicator (q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (tailCountLt q x : ℝ) = ∑ i : Fin n, (Set.Iio q).indicator (1 : ℝ → ℝ) (x i) := by
  rw [tailCountLt_apply, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i < q <;> simp [hi]

private lemma orderStatistic_monotone {n : ℕ} (x : Fin n → ℝ) :
    Monotone fun k : Fin n ↦ TauCeti.orderStatistic k x := by
  intro _ _ hk
  dsimp only
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hk

private lemma le_orderStatistic_iff_tailCountLt_le (q : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    q ≤ TauCeti.orderStatistic k x ↔ tailCountLt q x ≤ (k : ℕ) := by
  rw [← not_lt, TauCeti.orderStatistic_lt_iff, ← tailCountLt_apply, not_lt]

private lemma card_filter_val_lt {n : ℕ} {a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a).card = a := by
  have hbij := Finset.card_bij
    (s := Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a) (t := Finset.range a)
    (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  exact hbij.trans (Finset.card_range a)

private lemma card_filter_le_val {n : ℕ} {a : ℕ} (ha : a ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ (k : ℕ)).card = n - a := by
  have hcompl : (Finset.univ.filter fun k : Fin n ↦ a ≤ (k : ℕ)) =
      (Finset.univ.filter fun k : Fin n ↦ (k : ℕ) < a)ᶜ := by
    ext k; simp [not_lt]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_val_lt ha]

/-- Deterministic sorting identity: for any tuple $x : \mathrm{Fin}\, n \to \mathbb{R}$ and any
threshold $q \in \mathbb{R}$ (allowing arbitrary ties), the sum of coordinates at or above $q$
equals the sum of ascending order statistics of index at least `tailCountLt q x`. -/
theorem sum_indicator_Ici_eq_sum_orderStatistic (q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, (Set.Ici q).indicator id (x i)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ tailCountLt q x ≤ (k : ℕ)),
        TauCeti.orderStatistic k x := by
  rw [← Equiv.sum_comp (Tuple.sort x) (fun i ↦ (Set.Ici q).indicator id (x i)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← TauCeti.orderStatistic_def k x]
  split_ifs with hk
  · rw [indicator_of_mem (mem_Ici.mpr ((le_orderStatistic_iff_tailCountLt_le q x k).mpr hk)), id_eq]
  · rw [indicator_of_notMem (by
      rw [mem_Ici]; exact fun h ↦ hk ((le_orderStatistic_iff_tailCountLt_le q x k).mp h))]

private lemma sum_indicator_Ici_sub_eq_sum_orderStatistic (q : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, (Set.Ici q).indicator (fun t ↦ t - q) (x i)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ tailCountLt q x ≤ (k : ℕ)),
        (TauCeti.orderStatistic k x - q) := by
  rw [← Equiv.sum_comp (Tuple.sort x) (fun i ↦ (Set.Ici q).indicator (fun t ↦ t - q) (x i)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← TauCeti.orderStatistic_def k x]
  split_ifs with hk
  · rw [indicator_of_mem (mem_Ici.mpr ((le_orderStatistic_iff_tailCountLt_le q x k).mpr hk))]
  · rw [indicator_of_notMem (by
      rw [mem_Ici]; exact fun h ↦ hk ((le_orderStatistic_iff_tailCountLt_le q x k).mp h))]

private lemma orderStatTailSum_sub_mul_eq_sum {n : ℕ} [NeZero n] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (q : ℝ) (x : Fin n → ℝ) :
    orderStatTailSum p x - q * ((n : ℝ) - ((⌈(n : ℝ) * p⌉₊ - 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ - 1 ≤ (k : ℕ)),
        (TauCeti.orderStatistic k x - q) := by
  let m : ℕ := ⌈(n : ℝ) * p⌉₊ - 1
  have h1 : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp.1
  have hm_lt : m < n := ceil_mul_sub_one_lt hp.1 hp.2.le
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1) =
      Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]; omega
  rw [orderStatTailSum_apply, hfilt, Finset.sum_sub_distrib, Finset.sum_const,
    card_filter_le_val hm_lt.le, nsmul_eq_mul, Nat.cast_sub hm_lt.le, mul_comm]

/-- Deterministic finite-sample Bahadur remainder bound: for `[NeZero n]`, $p \in (0, 1)$, any
threshold $q \in \mathbb{R}$, and any sample $x : \mathrm{Fin}\, n \to \mathbb{R}$, subtracting the
excess sum $\sum_{i=1}^n (x_i - q) \mathbf{1}_{\{x_i \ge q\}}$ from the threshold-shifted upper
order-statistic sum leaves an error bounded by
$|(\mathrm{tailCountLt}\, q\, x : \mathbb{R}) - (\lceil n p \rceil - 1)| \cdot
|\mathrm{sampleQuantile}\, p\, x - q|$. -/
theorem abs_orderStatTailSum_sub_indicator_sub_le {n : ℕ} [NeZero n] {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (q : ℝ) (x : Fin n → ℝ) :
    |(orderStatTailSum p x - q * ((n : ℝ) - ((⌈(n : ℝ) * p⌉₊ - 1 : ℕ) : ℝ))) -
        ∑ i : Fin n, (Set.Ici q).indicator (fun t ↦ t - q) (x i)| ≤
      |(tailCountLt q x : ℝ) - ((⌈(n : ℝ) * p⌉₊ - 1 : ℕ) : ℝ)| * |sampleQuantile p x - q| := by
  let m : ℕ := ⌈(n : ℝ) * p⌉₊ - 1
  let K : ℕ := tailCountLt q x
  have hm_lt : m < n := ceil_mul_sub_one_lt hp.1 hp.2.le
  have hK_le : K ≤ n := tailCountLt_le q x
  let k₀ : Fin n := ⟨m, hm_lt⟩
  let S_m := Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ)
  let S_K := Finset.univ.filter fun k : Fin n ↦ K ≤ (k : ℕ)
  rw [orderStatTailSum_sub_mul_eq_sum hp q x, sum_indicator_Ici_sub_eq_sum_orderStatistic q x,
    sampleQuantile_eq_orderStatistic hp.1 hp.2.le x]
  change |(∑ k ∈ S_m, (TauCeti.orderStatistic k x - q)) -
      (∑ k ∈ S_K, (TauCeti.orderStatistic k x - q))| ≤
    |(K : ℝ) - (m : ℝ)| * |TauCeti.orderStatistic k₀ x - q|
  rcases le_or_gt K m with hKm | hmK
  · have hsub : S_m ⊆ S_K := fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, hKm.trans (Finset.mem_filter.mp hk).2⟩
    have hdiff : (∑ k ∈ S_m, (TauCeti.orderStatistic k x - q)) -
        (∑ k ∈ S_K, (TauCeti.orderStatistic k x - q)) =
        -(∑ k ∈ S_K \ S_m, (TauCeti.orderStatistic k x - q)) := by
      linarith [Finset.sum_sdiff hsub (f := fun k ↦ TauCeti.orderStatistic k x - q)]
    have hcard : ((S_K \ S_m).card : ℝ) = |(K : ℝ) - (m : ℝ)| := by
      have hc : (S_K \ S_m).card = m - K := by
        have hsum := Finset.card_sdiff_add_card_eq_card hsub
        rw [card_filter_le_val hm_lt.le, card_filter_le_val hK_le] at hsum
        omega
      rw [hc, Nat.cast_sub hKm, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hKm)), neg_sub]
    rw [hdiff, abs_neg, ← hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hconst : ((S_K \ S_m).card : ℝ) * |TauCeti.orderStatistic k₀ x - q| =
        ∑ _k ∈ S_K \ S_m, |TauCeti.orderStatistic k₀ x - q| := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkK : K ≤ (k : ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    have hkm : (k : ℕ) < m := not_le.mp fun h ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    have hq_le : q ≤ TauCeti.orderStatistic k x :=
      (le_orderStatistic_iff_tailCountLt_le q x k).mpr hkK
    have h_le_q0 : TauCeti.orderStatistic k x ≤ TauCeti.orderStatistic k₀ x :=
      orderStatistic_monotone x (Fin.le_iff_val_le_val.mpr hkm.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hq_le), abs_of_nonneg (sub_nonneg.mpr (hq_le.trans h_le_q0))]
    linarith
  · have hsub : S_K ⊆ S_m := fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, hmK.le.trans (Finset.mem_filter.mp hk).2⟩
    have hdiff : (∑ k ∈ S_m, (TauCeti.orderStatistic k x - q)) -
        (∑ k ∈ S_K, (TauCeti.orderStatistic k x - q)) =
        ∑ k ∈ S_m \ S_K, (TauCeti.orderStatistic k x - q) := by
      linarith [Finset.sum_sdiff hsub (f := fun k ↦ TauCeti.orderStatistic k x - q)]
    have hcard : ((S_m \ S_K).card : ℝ) = |(K : ℝ) - (m : ℝ)| := by
      have hc : (S_m \ S_K).card = K - m := by
        have hsum := Finset.card_sdiff_add_card_eq_card hsub
        rw [card_filter_le_val hK_le, card_filter_le_val hm_lt.le] at hsum
        omega
      rw [hc, Nat.cast_sub hmK.le, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmK.le))]
    rw [hdiff, ← hcard]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hconst : ((S_m \ S_K).card : ℝ) * |TauCeti.orderStatistic k₀ x - q| =
        ∑ _k ∈ S_m \ S_K, |TauCeti.orderStatistic k₀ x - q| := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hmk : m ≤ (k : ℕ) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    have hkK : (k : ℕ) < K := not_le.mp fun h ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    have hq0_le : TauCeti.orderStatistic k₀ x ≤ TauCeti.orderStatistic k x :=
      orderStatistic_monotone x (Fin.le_iff_val_le_val.mpr hmk)
    have h_lt_q : TauCeti.orderStatistic k x < q := (TauCeti.orderStatistic_lt_iff k x q).mpr hkK
    rw [abs_of_nonpos (sub_nonpos.mpr h_lt_q.le),
      abs_of_nonpos (sub_nonpos.mpr (hq0_le.trans h_lt_q.le))]
    linarith

/-! ### 2. Quantitative $L^2$ Bahadur Linearization Under Square Integrability -/

private lemma sq_finset_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hpt (i : ι) : (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      have hsub : (∑ j ∈ s, (f i - f j) ^ 2) =
          ∑ j ∈ s, ((f i ^ 2 - 2 * f i * f j) + f j ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have h1 : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) =
          (2 * ∑ j ∈ s, f j) * ∑ x ∈ s, f x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; ring
    rw [hmid]; ring
  linarith

private lemma cdf_and_tails_of_continuousAt_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p)) :
    ProbabilityTheory.cdf μ (μ.quantile p) = p ∧
      μ.real (Set.Iio (μ.quantile p)) = p ∧
      μ.real (Set.Ici (μ.quantile p)) = 1 - p := by
  have hsing : μ {μ.quantile p} = 0 := (Measure.continuousAt_cdf_iff μ (μ.quantile p)).mp hcont
  have hIio_eq : μ.real (Set.Iio (μ.quantile p)) = ProbabilityTheory.cdf μ (μ.quantile p) := by
    rw [measureReal_congr (Iio_ae_eq_Iic' hsing), ← ProbabilityTheory.cdf_eq_real]
  have hcdf_eq : ProbabilityTheory.cdf μ (μ.quantile p) = p :=
    le_antisymm (hIio_eq ▸ μ.measureReal_Iio_quantile_le hp.1) (μ.le_cdf_quantile hp.2)
  have hIio : μ.real (Set.Iio (μ.quantile p)) = p := hIio_eq.trans hcdf_eq
  have hIci : μ.real (Set.Ici (μ.quantile p)) = 1 - p := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, hIio]
  exact ⟨hcdf_eq, hIio, hIci⟩

private lemma memLp_indicator_sub_two {μ : Measure ℝ} [IsFiniteMeasure μ] (h2 : MemLp id 2 μ)
    (q : ℝ) : MemLp ((Set.Ici q).indicator (fun t ↦ t - q)) 2 μ := by
  have heq : (Set.Ici q).indicator (fun t ↦ t - q) =
      (Set.Ici q).indicator id - (Set.Ici q).indicator (fun _ ↦ q) := by
    ext x; by_cases hx : q ≤ x <;> simp [hx]
  rw [heq]
  exact (MemLp.indicator measurableSet_Ici.nullMeasurableSet h2).sub
    (MemLp.indicator measurableSet_Ici.nullMeasurableSet (memLp_const q))

private lemma integral_indicator_sub_eq_tailMoment {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h1 : Integrable id μ) (q : ℝ) :
    ∫ x, (Set.Ici q).indicator (fun t ↦ t - q) x ∂μ =
      tailMoment μ q - q * μ.real (Set.Ici q) := by
  have hint1 : Integrable ((Set.Ici q).indicator (id : ℝ → ℝ)) μ := h1.indicator measurableSet_Ici
  have hint0 : Integrable (fun x ↦ q * (Set.Ici q).indicator (1 : ℝ → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul q
  have hcongr : (∫ x, (Set.Ici q).indicator (fun t ↦ t - q) x ∂μ) =
      ∫ x, (Set.Ici q).indicator id x - q * (Set.Ici q).indicator (1 : ℝ → ℝ) x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : q ≤ x <;> simp [hx]
  rw [hcongr, integral_sub hint1 hint0, integral_const_mul,
    integral_indicator_one measurableSet_Ici, tailMoment_apply]

private lemma aemeasurable_prefix_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P) (n : ℕ) :
    AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P :=
  AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable

private lemma memLp_orderStatTailSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (h2 : MemLp id 2 μ) {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P)
    (p : ℝ) (n : ℕ) :
    MemLp (fun ω ↦ orderStatTailSum p (fun i : Fin n ↦ X i ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ orderStatTailSum p (fun i : Fin n ↦ X i ω)) P :=
    ((measurable_orderStatTailSum p).comp_aemeasurable
      (aemeasurable_prefix_fin hlaw n)).aestronglyMeasurable
  have hX2 (i : Fin n) : MemLp (X i) 2 P := by
    have hmap : MemLp id 2 (P.map (X i)) := (hlaw i).map_eq.symm ▸ h2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hlaw i).aemeasurable).mp hmap
  have hsum : MemLp (fun ω ↦ ∑ i : Fin n, |X i ω|) 2 P := by
    have hfn : (fun ω ↦ ∑ i : Fin n, |X i ω|) = ∑ i : Fin n, fun ω ↦ ‖X i ω‖ := by
      ext ω; simp [Finset.sum_apply, Real.norm_eq_abs]
    rw [hfn]
    exact memLp_finsetSum' (Finset.univ : Finset (Fin n)) fun i _ ↦ (hX2 i).norm
  refine hsum.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, orderStatTailSum_apply]
  calc |∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
          TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω)|
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ⌈(n : ℝ) * p⌉₊ ≤ (k : ℕ) + 1),
          |TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, |TauCeti.orderStatistic k (fun i : Fin n ↦ X i ω)| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
    _ = ∑ i : Fin n, |X i ω| := by
        simp_rw [TauCeti.orderStatistic_def]
        exact Equiv.sum_comp (Tuple.sort fun i : Fin n ↦ X i ω) (fun i ↦ |X i ω|)

private lemma memLp_orderStatTailMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} (h2 : MemLp id 2 μ) {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P)
    (p : ℝ) (n : ℕ) :
    MemLp (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) 2 P := by
  have heq : (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * orderStatTailSum p (fun i : Fin n ↦ X i ω) := by
    ext ω; rw [orderStatTailMean_apply, div_eq_inv_mul]
  rw [heq]
  exact (memLp_orderStatTailSum h2 hlaw p n).const_mul (n : ℝ)⁻¹

private lemma bahadur_rem_sq_envelope {n : ℕ} [NeZero n] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (q : ℝ) (x : Fin n → ℝ) :
    ((√(n : ℝ))⁻¹ * ((orderStatTailSum p x - q * ((n : ℝ) - ((⌈(n : ℝ) * p⌉₊ - 1 : ℕ) : ℝ))) -
        ∑ i : Fin n, (Set.Ici q).indicator (fun t ↦ t - q) (x i))) ^ 2 ≤
      8 * (∑ i : Fin n, x i ^ 2) + 8 * q ^ 2 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let m : ℕ := ⌈(n : ℝ) * p⌉₊ - 1
  let S_m := Finset.univ.filter fun k : Fin n ↦ m ≤ (k : ℕ)
  let B₁ : ℝ := ∑ k ∈ S_m, (TauCeti.orderStatistic k x - q)
  let B₂ : ℝ := ∑ i : Fin n, (Set.Ici q).indicator (fun t ↦ t - q) (x i)
  have hsum_sq : (∑ i : Fin n, (x i - q) ^ 2) ≤
      2 * (∑ i : Fin n, x i ^ 2) + 2 * q ^ 2 * (n : ℝ) := by
    calc (∑ i : Fin n, (x i - q) ^ 2)
        ≤ ∑ i : Fin n, (2 * x i ^ 2 + 2 * q ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (x i + q)]
      _ = 2 * (∑ i : Fin n, x i ^ 2) + 2 * q ^ 2 * (n : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
  have hB₁ : B₁ ^ 2 ≤ (n : ℝ) * (2 * (∑ i : Fin n, x i ^ 2) + 2 * q ^ 2 * (n : ℝ)) := by
    have hcard : (S_m.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S_m).trans_eq (Fintype.card_fin n)
    calc B₁ ^ 2
        ≤ (S_m.card : ℝ) * ∑ k ∈ S_m, (TauCeti.orderStatistic k x - q) ^ 2 :=
          sq_finset_sum_le_card_mul_sum_sq S_m _
      _ ≤ (n : ℝ) * ∑ k : Fin n, (TauCeti.orderStatistic k x - q) ^ 2 :=
          mul_le_mul hcard (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
      _ = (n : ℝ) * ∑ i : Fin n, (x i - q) ^ 2 := by
          congr 1; simp_rw [TauCeti.orderStatistic_def]
          exact Equiv.sum_comp (Tuple.sort x) (fun i ↦ (x i - q) ^ 2)
      _ ≤ (n : ℝ) * (2 * (∑ i : Fin n, x i ^ 2) + 2 * q ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sq hn_pos.le
  have hB₂ : B₂ ^ 2 ≤ (n : ℝ) * (2 * (∑ i : Fin n, x i ^ 2) + 2 * q ^ 2 * (n : ℝ)) := by
    calc B₂ ^ 2
        ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) *
            ∑ i : Fin n, ((Set.Ici q).indicator (fun t ↦ t - q) (x i)) ^ 2 :=
          sq_finset_sum_le_card_mul_sum_sq Finset.univ _
      _ ≤ (n : ℝ) * ∑ i : Fin n, (x i - q) ^ 2 := by
          rw [Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hn_pos.le
          by_cases hi : q ≤ x i <;> simp [hi, sq_nonneg]
      _ ≤ (n : ℝ) * (2 * (∑ i : Fin n, x i ^ 2) + 2 * q ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_sq hn_pos.le
  rw [orderStatTailSum_sub_mul_eq_sum hp q x]
  change ((√(n : ℝ))⁻¹ * (B₁ - B₂)) ^ 2 ≤ _
  have hinv_sq : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn_pos.le]
  have hdiff : (B₁ - B₂) ^ 2 ≤
      (n : ℝ) * (8 * (∑ i : Fin n, x i ^ 2) + 8 * q ^ 2 * (n : ℝ)) := by
    have h2 : (B₁ - B₂) ^ 2 ≤ 2 * B₁ ^ 2 + 2 * B₂ ^ 2 := by nlinarith [sq_nonneg (B₁ + B₂)]
    nlinarith [hB₁, hB₂]
  calc ((√(n : ℝ))⁻¹ * (B₁ - B₂)) ^ 2
      = (n : ℝ)⁻¹ * (B₁ - B₂) ^ 2 := by rw [mul_pow, hinv_sq]
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (8 * (∑ i : Fin n, x i ^ 2) + 8 * q ^ 2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)
    _ = 8 * (∑ i : Fin n, x i ^ 2) + 8 * q ^ 2 * (n : ℝ) := inv_mul_cancel_left₀ hn_pos.ne' _

private lemma integral_tailCountLt_sub_ceil_sq_div_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {q : ℝ} (hq_prob : μ.real (Set.Iio q) = p) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, ((tailCountLt q (fun i : Fin n ↦ X i ω) : ℝ) -
        ((⌈(n : ℝ) * p⌉₊ - 1 : ℕ) : ℝ)) ^ 2 / (n : ℝ) ∂P ≤ 4 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let _ : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let B : Fin n → Ω → ℝ := fun i ω ↦ (Set.Iio q).indicator (1 : ℝ → ℝ) (X i ω)
  have hB_meas (i : Fin n) : AEMeasurable (B i) P :=
    (measurable_const.indicator measurableSet_Iio).comp_aemeasurable (hlaw i).aemeasurable
  have hB_memLp (i : Fin n) : MemLp (B i) 2 P :=
    MemLp.of_bound (hB_meas i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      by_cases h : X i ω < q <;> simp [B, h])
  have hB_mean (i : Fin n) : ∫ ω, B i ω ∂P = p := by
    have hB_eq : B i = ((Set.Iio q).indicator (fun _ : ℝ ↦ (1 : ℝ))) ∘ X i := rfl
    rw [hB_eq,
      (hlaw i).integral_comp (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable,
      show ((Set.Iio q).indicator (fun _ : ℝ ↦ (1 : ℝ))) = (Set.Iio q).indicator (1 : ℝ → ℝ) from
        rfl,
      integral_indicator_one measurableSet_Iio, hq_prob]
  have hB_var (i : Fin n) : Var[B i; P] ≤ 1 := by
    rw [variance_eq_sub (hB_memLp i), hB_mean i]
    have hsq : B i ^ 2 = B i := by ext ω; by_cases h : X i ω < q <;> simp [B, h]
    rw [hsq, hB_mean i]
    nlinarith [hp.1, hp.2, sq_nonneg p]
  have hindep_B : iIndepFun B P :=
    (hindep.precomp Fin.val_injective).comp (fun _ ↦ (Set.Iio q).indicator (1 : ℝ → ℝ))
      (fun _ ↦ measurable_const.indicator measurableSet_Iio)
  have hK_eq (ω : Ω) : (tailCountLt q (fun i : Fin n ↦ X i ω) : ℝ) = ∑ i : Fin n, B i ω :=
    tailCountLt_cast_eq_sum_indicator q _
  have hsum_memLp : MemLp (fun ω ↦ ∑ i : Fin n, B i ω) 2 P := by
    have hfn : (fun ω ↦ ∑ i : Fin n, B i ω) = ∑ i : Fin n, B i := by
      ext ω; simp [Finset.sum_apply]
    rw [hfn]
    exact memLp_finsetSum' (Finset.univ : Finset (Fin n)) fun i _ ↦ hB_memLp i
  have hsum_mean : ∫ ω, (∑ i : Fin n, B i ω) ∂P = (n : ℝ) * p := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hB_memLp i).integrable one_le_two]
    simp [hB_mean]
  have hsum_var : ∫ ω, ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 ∂P ≤ n := by
    have hv : Var[fun ω ↦ ∑ i : Fin n, B i ω; P] =
        ∫ ω, ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 ∂P := by
      rw [variance_eq_integral hsum_memLp.aemeasurable, hsum_mean]
    rw [← hv, show (fun ω ↦ ∑ i : Fin n, B i ω) = ∑ i : Fin n, B i by ext ω; simp,
      IndepFun.variance_sum (fun i _ ↦ hB_memLp i)
        (fun i _ j _ hij ↦ hindep_B.indepFun hij)]
    calc ∑ i : Fin n, Var[B i; P]
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hB_var i
      _ = (n : ℝ) := by simp
  let m : ℕ := ⌈(n : ℝ) * p⌉₊ - 1
  have hm_bias : |(n : ℝ) * p - (m : ℝ)| ≤ 1 := by
    have h1 : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp.1
    have hlo : (n : ℝ) * p ≤ (⌈(n : ℝ) * p⌉₊ : ℝ) := Nat.le_ceil _
    have hhi : (⌈(n : ℝ) * p⌉₊ : ℝ) < (n : ℝ) * p + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hp.1.le)
    have hm_cast : (m : ℝ) = (⌈(n : ℝ) * p⌉₊ : ℝ) - 1 := by
      dsimp [m]; rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hm_cast, abs_le]; constructor <;> linarith
  have hpt (ω : Ω) : (((tailCountLt q (fun i : Fin n ↦ X i ω) : ℝ) - (m : ℝ)) ^ 2) / (n : ℝ) ≤
      (2 * ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 + 2) / (n : ℝ) := by
    rw [hK_eq ω]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hbias_sq : ((n : ℝ) * p - (m : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hm_bias]
    have hsplit : ((∑ i : Fin n, B i ω) - (m : ℝ)) =
        ((∑ i : Fin n, B i ω) - (n : ℝ) * p) + ((n : ℝ) * p - (m : ℝ)) := by ring
    rw [hsplit]
    nlinarith [sq_nonneg (((∑ i : Fin n, B i ω) - (n : ℝ) * p) - ((n : ℝ) * p - (m : ℝ))),
      hbias_sq]
  have hint_lhs : Integrable (fun ω ↦
      (((tailCountLt q (fun i : Fin n ↦ X i ω) : ℝ) - (m : ℝ)) ^ 2) / (n : ℝ)) P := by
    simp_rw [hK_eq, div_eq_mul_inv]
    exact ((hsum_memLp.sub (memLp_const (m : ℝ))).integrable_sq).mul_const _
  have hint_rhs : Integrable (fun ω ↦
      (2 * ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 + 2) / (n : ℝ)) P := by
    simp_rw [div_eq_mul_inv]
    exact (((((hsum_memLp.sub (memLp_const ((n : ℝ) * p))).integrable_sq).const_mul 2).add
      (integrable_const 2))).mul_const _
  calc ∫ ω, (((tailCountLt q (fun i : Fin n ↦ X i ω) : ℝ) - (m : ℝ)) ^ 2) / (n : ℝ) ∂P
      ≤ ∫ ω, (2 * ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 + 2) / (n : ℝ) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (2 * ∫ ω, ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 ∂P + 2) / (n : ℝ) := by
        have hint1 : Integrable (fun ω ↦ 2 * ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2) P :=
          ((hsum_memLp.sub (memLp_const ((n : ℝ) * p))).integrable_sq).const_mul 2
        rw [integral_div (n : ℝ) (fun ω ↦ 2 * ((∑ i : Fin n, B i ω) - (n : ℝ) * p) ^ 2 + 2),
          integral_add hint1 (integrable_const 2), integral_const_mul, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
    _ ≤ (2 * (n : ℝ) + 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hsum_var]) hn_pos.le
    _ ≤ 4 := by
        have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        rw [div_le_iff₀ hn_pos]; linarith

private def dropCoordEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (p q δ : ℝ) (n : ℕ) (i : Fin n) : Set Ω :=
  {ω | (n : ℝ) * p - 1 ≤
      ∑ j ∈ Finset.univ.erase i, (Set.Iic (q - δ)).indicator (1 : ℝ → ℝ) (X j ω)} ∪
    {ω | ∑ j ∈ Finset.univ.erase i, (Set.Iic (q + δ / 2)).indicator (1 : ℝ → ℝ) (X j ω) ≤
      (n : ℝ) * p}

private lemma nullMeasurableSet_dropCoordEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) μ P)
    (p q δ : ℝ) {n : ℕ} (i : Fin n) :
    NullMeasurableSet (dropCoordEvent X p q δ n i) P := by
  refine NullMeasurableSet.union ?_ ?_
  · exact nullMeasurableSet_le aemeasurable_const
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (measurable_const.indicator measurableSet_Iic).comp_aemeasurable (hlaw j).aemeasurable)
  · exact nullMeasurableSet_le
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (measurable_const.indicator measurableSet_Iic).comp_aemeasurable (hlaw j).aemeasurable)
      aemeasurable_const

private lemma quantile_dev_subset_dropCoordEvent {Ω : Type*} {X : ℕ → Ω → ℝ}
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {q δ : ℝ} (hδ : 0 < δ) {n : ℕ} [NeZero n] (i : Fin n) :
    {ω | δ ≤ |sampleQuantile p (fun j : Fin n ↦ X j ω) - q|} ⊆ dropCoordEvent X p q δ n i := by
  intro ω hω
  simp only [mem_ofPred_eq] at hω
  have h1 : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp.1
  let k₀ : Fin n := ⟨⌈(n : ℝ) * p⌉₊ - 1, ceil_mul_sub_one_lt hp.1 hp.2.le⟩
  rw [sampleQuantile_eq_orderStatistic hp.1 hp.2.le] at hω
  have hcard_sum (t : ℝ) : ((Finset.univ.filter fun j : Fin n ↦ X j ω ≤ t).card : ℝ) =
      ∑ j : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (X j ω) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : X j ω ≤ t <;> simp [hj]
  rcases le_abs.mp hω with hhi | hlo
  · right
    have hnot_le : ¬ TauCeti.orderStatistic k₀ (fun j : Fin n ↦ X j ω) ≤ q + δ / 2 := by
      linarith
    rw [TauCeti.orderStatistic_le_iff] at hnot_le
    have hlt_ceil : (Finset.univ.filter fun j : Fin n ↦ X j ω ≤ q + δ / 2).card <
        ⌈(n : ℝ) * p⌉₊ := by change ¬ (⌈(n : ℝ) * p⌉₊ - 1 < _) at hnot_le; omega
    have hlt_np : ((Finset.univ.filter fun j : Fin n ↦ X j ω ≤ q + δ / 2).card : ℝ) <
        (n : ℝ) * p := not_le.mp fun hge ↦ hlt_ceil.not_ge (Nat.ceil_le.mpr hge)
    rw [hcard_sum] at hlt_np
    have herase : ∑ j ∈ Finset.univ.erase i,
        (Set.Iic (q + δ / 2)).indicator (1 : ℝ → ℝ) (X j ω) ≤
        ∑ j : Fin n, (Set.Iic (q + δ / 2)).indicator (1 : ℝ → ℝ) (X j ω) :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
        by_cases hj : X j ω ≤ q + δ / 2 <;> simp [hj]
    exact mem_ofPred_eq.mpr (herase.trans hlt_np.le)
  · left
    have hle_q : TauCeti.orderStatistic k₀ (fun j : Fin n ↦ X j ω) ≤ q - δ := by linarith
    rw [TauCeti.orderStatistic_le_iff] at hle_q
    have hge_ceil : ⌈(n : ℝ) * p⌉₊ ≤
        (Finset.univ.filter fun j : Fin n ↦ X j ω ≤ q - δ).card := by
      change ⌈(n : ℝ) * p⌉₊ - 1 < _ at hle_q; omega
    have hge_np : (n : ℝ) * p ≤
        ((Finset.univ.filter fun j : Fin n ↦ X j ω ≤ q - δ).card : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hge_ceil)
    rw [hcard_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hge_np
    have hi_le : (Set.Iic (q - δ)).indicator (1 : ℝ → ℝ) (X i ω) ≤ 1 := by
      by_cases hi : X i ω ≤ q - δ <;> simp [hi]
    exact mem_ofPred_eq.mpr (by linarith)

private lemma indepFun_sq_indicator_dropCoordEvent {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) (p q δ : ℝ) {n : ℕ} (i : Fin n) :
    IndepFun (fun ω ↦ X i ω ^ 2) ((dropCoordEvent X p q δ n i).indicator (1 : Ω → ℝ)) P := by
  have hindep_n : iIndepFun (fun j : Fin n ↦ X j) P := hindep.precomp Fin.val_injective
  have hdisj : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
  have hfin := hindep_n.indepFun_finset₀ ({i} : Finset (Fin n)) (Finset.univ.erase i) hdisj
    fun j ↦ (hlaw j).aemeasurable
  let f₁ : (({i} : Finset (Fin n)) → ℝ) → ℝ :=
    fun u ↦ (u ⟨i, Finset.mem_singleton_self i⟩) ^ 2
  let E_tup : Set (((Finset.univ.erase i) : Finset (Fin n)) → ℝ) :=
    {v | (n : ℝ) * p - 1 ≤
        ∑ j : ↥(Finset.univ.erase i), (Set.Iic (q - δ)).indicator (1 : ℝ → ℝ) (v j)} ∪
      {v | ∑ j : ↥(Finset.univ.erase i), (Set.Iic (q + δ / 2)).indicator (1 : ℝ → ℝ) (v j) ≤
        (n : ℝ) * p}
  have hE_meas : MeasurableSet E_tup := by
    refine MeasurableSet.union ?_ ?_
    · exact measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply j))
    · exact measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.indicator measurableSet_Iic).comp (measurable_pi_apply j))
        measurable_const
  let f₂ : (((Finset.univ.erase i) : Finset (Fin n)) → ℝ) → ℝ := E_tup.indicator 1
  have hf₁ : Measurable f₁ := (measurable_pi_apply _).pow_const 2
  have hf₂ : Measurable f₂ := measurable_const.indicator hE_meas
  have hmem : ∀ ω, ω ∈ dropCoordEvent X p q δ n i ↔
      (fun j : ↥(Finset.univ.erase i) ↦ X j.1 ω) ∈ E_tup := by
    intro ω
    simp only [dropCoordEvent, E_tup, mem_union, mem_ofPred_eq]
    rw [← Finset.sum_coe_sort (Finset.univ.erase i),
      ← Finset.sum_coe_sort (Finset.univ.erase i)]
  convert hfin.comp hf₁ hf₂ using 1
  · ext ω; rfl
  · ext ω
    change (dropCoordEvent X p q δ n i).indicator (fun _ ↦ (1 : ℝ)) ω =
      E_tup.indicator (fun _ ↦ (1 : ℝ)) (fun j : ↥(Finset.univ.erase i) ↦ X j.1 ω)
    by_cases h : ω ∈ dropCoordEvent X p q δ n i
    · rw [indicator_of_mem h, indicator_of_mem ((hmem ω).mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hmem ω).mpr h)]

private lemma hasSubgaussianMGF_centered_indicator_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : HasLaw Y μ P) (t : ℝ) :
    HasSubgaussianMGF (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω) -
        ProbabilityTheory.cdf μ t) (1 / 4) P := by
  let Z : Ω → ℝ := fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (Y ω)
  have hZ_meas : AEMeasurable Z P :=
    (measurable_const.indicator measurableSet_Iic).comp_aemeasurable hY.aemeasurable
  have hZ_mean : ∫ ω, Z ω ∂P = ProbabilityTheory.cdf μ t := by
    have hZ_eq : Z = ((Set.Iic t).indicator (fun _ : ℝ ↦ (1 : ℝ))) ∘ Y := rfl
    rw [hZ_eq,
      hY.integral_comp (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable,
      show ((Set.Iic t).indicator (fun _ : ℝ ↦ (1 : ℝ))) = (Set.Iic t).indicator (1 : ℝ → ℝ) from
        rfl,
      integral_indicator_one measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real]
  have hmean0 : ∫ ω, (Z ω - ProbabilityTheory.cdf μ t) ∂P = 0 := by
    rw [integral_sub (Integrable.of_mem_Icc 0 1 hZ_meas (Eventually.of_forall fun ω ↦ by
      by_cases h : Y ω ≤ t <;> simp [Z, h])) (integrable_const _), hZ_mean, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := -ProbabilityTheory.cdf μ t) (b := 1 - ProbabilityTheory.cdf μ t)
    (hZ_meas.sub_const _)
    (Eventually.of_forall fun ω ↦ by
      by_cases h : Y ω ≤ t <;> simp [Z, h])
    hmean0
  have hc : (‖(1 - ProbabilityTheory.cdf μ t) - -ProbabilityTheory.cdf μ t‖₊ / 2) ^ 2 =
      (1 / 4 : ℝ≥0) := by
    apply NNReal.coe_injective
    have hdiff : (1 - ProbabilityTheory.cdf μ t) - -ProbabilityTheory.cdf μ t = 1 := by ring
    rw [hdiff]; norm_num
  rwa [hc] at hsub

private lemma measureReal_dropCoordEvent_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin n,
      P.real (dropCoordEvent X p (μ.quantile p) δ n i) ≤ 2 * Real.exp (-c * (n : ℝ)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let q_p := μ.quantile p
  let a := q_p - δ
  let b := q_p + δ / 2
  have ha_lt : ProbabilityTheory.cdf μ a < p :=
    (μ.lt_quantile_iff hp.1 hp.2).mp (by dsimp [a, q_p]; linarith)
  have hb_gt : p < ProbabilityTheory.cdf μ b := huniq (δ / 2) (half_pos hδ)
  let η₁ := p - ProbabilityTheory.cdf μ a
  let η₂ := ProbabilityTheory.cdf μ b - p
  have hη₁ : 0 < η₁ := sub_pos.mpr ha_lt
  have hη₂ : 0 < η₂ := sub_pos.mpr hb_gt
  let c : ℝ := min (η₁ ^ 2 / 2) (η₂ ^ 2 / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let N : ℕ := max 2 (max (⌈2 / η₁⌉₊ + 1) (⌈2 / η₂⌉₊ + 1))
  refine ⟨c, hc_pos, N, fun n hn i ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hn_sub_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_sub_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hindep_n : iIndepFun (fun j : Fin n ↦ X j) P := hindep.precomp Fin.val_injective
  let Z₁ : Fin n → Ω → ℝ := fun j ω ↦
    (Set.Iic a).indicator (1 : ℝ → ℝ) (X j ω) - ProbabilityTheory.cdf μ a
  have hindep_Z₁ : iIndepFun Z₁ P := hindep_n.comp
    (fun _ y ↦ (Set.Iic a).indicator (1 : ℝ → ℝ) y - ProbabilityTheory.cdf μ a)
    (fun _ ↦ (measurable_const.indicator measurableSet_Iic).sub_const _)
  have hsubG₁ (j : Fin n) : HasSubgaussianMGF (Z₁ j) (1 / 4) P :=
    hasSubgaussianMGF_centered_indicator_Iic (hlaw j) a
  have hN₁ : (⌈2 / η₁⌉₊ + 1 : ℕ) ≤ n :=
    ((le_max_left _ _).trans (le_max_right 2 _)).trans hn
  have ht₁_ge : (n : ℝ) * (η₁ / 2) ≤
      (n : ℝ) * p - 1 - ((n - 1 : ℕ) : ℝ) * ProbabilityTheory.cdf μ a := by
    have hgt : 2 / η₁ < (n : ℝ) :=
      (Nat.le_ceil (2 / η₁)).trans_lt (by exact_mod_cast (show ⌈2 / η₁⌉₊ < n by omega))
    have h2n : 2 ≤ (n : ℝ) * η₁ := ((div_lt_iff₀ hη₁).mp hgt).le
    rw [Nat.cast_sub hn1]
    have hpa0 : 0 ≤ ProbabilityTheory.cdf μ a := ProbabilityTheory.cdf_nonneg μ a
    dsimp [η₁]; linarith
  have hE₁_sub : {ω | (n : ℝ) * p - 1 ≤
      ∑ j ∈ Finset.univ.erase i, (Set.Iic a).indicator (1 : ℝ → ℝ) (X j ω)} ⊆
      {ω | (n : ℝ) * (η₁ / 2) ≤ ∑ j ∈ Finset.univ.erase i, Z₁ j ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, Z₁, Finset.sum_sub_distrib, Finset.sum_const, hcard,
      nsmul_eq_mul] at hω ⊢
    linarith
  have hprob₁ : P.real {ω | (n : ℝ) * p - 1 ≤
      ∑ j ∈ Finset.univ.erase i, (Set.Iic a).indicator (1 : ℝ → ℝ) (X j ω)} ≤
      Real.exp (-c * (n : ℝ)) := by
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_Z₁
      (s := Finset.univ.erase i) (c := fun _ ↦ (1 / 4 : ℝ≥0))
      (fun j _ ↦ hsubG₁ j) (ε := (n : ℝ) * (η₁ / 2)) (by positivity)
    refine (measureReal_mono hE₁_sub).trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
    have hsum_c : ((∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) =
        ((n - 1 : ℕ) : ℝ) / 4 := by
      rw [Finset.sum_const, hcard]; push_cast; ring
    rw [hsum_c]
    have hden_pos : 0 < 2 * (((n - 1 : ℕ) : ℝ) / 4) := by positivity
    have hden_le : 2 * (((n - 1 : ℕ) : ℝ) / 4) ≤ (n : ℝ) / 2 := by linarith
    have hdiv : ((n : ℝ) / 2)⁻¹ ≤ (2 * (((n - 1 : ℕ) : ℝ) / 4))⁻¹ :=
      inv_anti₀ hden_pos hden_le
    have hstep1 : -((n : ℝ) * (η₁ / 2)) ^ 2 / (2 * (((n - 1 : ℕ) : ℝ) / 4)) ≤
        -((n : ℝ) * (η₁ / 2)) ^ 2 / ((n : ℝ) / 2) := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hstep2 : -((n : ℝ) * (η₁ / 2)) ^ 2 / ((n : ℝ) / 2) = -(η₁ ^ 2 / 2) * (n : ℝ) := by
      field_simp [hn_ne]
    have hc_le : c ≤ η₁ ^ 2 / 2 := min_le_left _ _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hstep1, hstep2, mul_le_mul_of_nonneg_right hc_le hn0]
  let Z₂ : Fin n → Ω → ℝ := fun j ω ↦
    ProbabilityTheory.cdf μ b - (Set.Iic b).indicator (1 : ℝ → ℝ) (X j ω)
  have hindep_Z₂ : iIndepFun Z₂ P := hindep_n.comp
    (fun _ y ↦ ProbabilityTheory.cdf μ b - (Set.Iic b).indicator (1 : ℝ → ℝ) y)
    (fun _ ↦ measurable_const.sub (measurable_const.indicator measurableSet_Iic))
  have hsubG₂ (j : Fin n) : HasSubgaussianMGF (Z₂ j) (1 / 4) P := by
    have heq : Z₂ j = -fun ω ↦ (Set.Iic b).indicator (1 : ℝ → ℝ) (X j ω) -
        ProbabilityTheory.cdf μ b := by ext ω; simp [Z₂]
    rw [heq]
    exact (hasSubgaussianMGF_centered_indicator_Iic (hlaw j) b).neg
  have hN₂ : (⌈2 / η₂⌉₊ + 1 : ℕ) ≤ n :=
    ((le_max_right _ _).trans (le_max_right 2 _)).trans hn
  have ht₂_ge : (n : ℝ) * (η₂ / 2) ≤
      ((n - 1 : ℕ) : ℝ) * ProbabilityTheory.cdf μ b - (n : ℝ) * p := by
    have hgt : 2 / η₂ < (n : ℝ) :=
      (Nat.le_ceil (2 / η₂)).trans_lt (by exact_mod_cast (show ⌈2 / η₂⌉₊ < n by omega))
    have h2n : 2 ≤ (n : ℝ) * η₂ := ((div_lt_iff₀ hη₂).mp hgt).le
    rw [Nat.cast_sub hn1]
    have hpb1 : ProbabilityTheory.cdf μ b ≤ 1 := ProbabilityTheory.cdf_le_one μ b
    dsimp [η₂]; linarith
  have hE₂_sub : {ω | ∑ j ∈ Finset.univ.erase i,
      (Set.Iic b).indicator (1 : ℝ → ℝ) (X j ω) ≤ (n : ℝ) * p} ⊆
      {ω | (n : ℝ) * (η₂ / 2) ≤ ∑ j ∈ Finset.univ.erase i, Z₂ j ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, Z₂, Finset.sum_sub_distrib, Finset.sum_const, hcard,
      nsmul_eq_mul] at hω ⊢
    linarith
  have hprob₂ : P.real {ω | ∑ j ∈ Finset.univ.erase i,
      (Set.Iic b).indicator (1 : ℝ → ℝ) (X j ω) ≤ (n : ℝ) * p} ≤
      Real.exp (-c * (n : ℝ)) := by
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_Z₂
      (s := Finset.univ.erase i) (c := fun _ ↦ (1 / 4 : ℝ≥0))
      (fun j _ ↦ hsubG₂ j) (ε := (n : ℝ) * (η₂ / 2)) (by positivity)
    refine (measureReal_mono hE₂_sub).trans (hhoeff.trans (Real.exp_le_exp.mpr ?_))
    have hsum_c : ((∑ _j ∈ Finset.univ.erase i, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ) =
        ((n - 1 : ℕ) : ℝ) / 4 := by
      rw [Finset.sum_const, hcard]; push_cast; ring
    rw [hsum_c]
    have hden_pos : 0 < 2 * (((n - 1 : ℕ) : ℝ) / 4) := by positivity
    have hden_le : 2 * (((n - 1 : ℕ) : ℝ) / 4) ≤ (n : ℝ) / 2 := by linarith
    have hdiv : ((n : ℝ) / 2)⁻¹ ≤ (2 * (((n - 1 : ℕ) : ℝ) / 4))⁻¹ :=
      inv_anti₀ hden_pos hden_le
    have hstep1 : -((n : ℝ) * (η₂ / 2)) ^ 2 / (2 * (((n - 1 : ℕ) : ℝ) / 4)) ≤
        -((n : ℝ) * (η₂ / 2)) ^ 2 / ((n : ℝ) / 2) := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hstep2 : -((n : ℝ) * (η₂ / 2)) ^ 2 / ((n : ℝ) / 2) = -(η₂ ^ 2 / 2) * (n : ℝ) := by
      field_simp [hn_ne]
    have hc_le : c ≤ η₂ ^ 2 / 2 := min_le_right _ _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hstep1, hstep2, mul_le_mul_of_nonneg_right hc_le hn0]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Quantitative $L^2(P)$ Bahadur linearization of `orderStatTailMean`: for any square-integrable
Borel probability measure $\mu$ on $\mathbb{R}$, $p \in (0, 1)$, `ContinuousAt (cdf μ) (μ.quantile
p)`, and right-uniqueness `∀ ε > 0, p < cdf μ (μ.quantile p + ε)`, the mean-squared error between
$\sqrt{n} (\mathrm{orderStatTailMean}\, p\, X - a_{q_p})$ and the centered excess sum
$n^{-1/2} \sum_{i=1}^n (W_i - \mathbb{E}[W_0])$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω,
        (√(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) -
            tailMoment μ (μ.quantile p)) -
          (√(n : ℝ))⁻¹ * ∑ i : Fin n,
            ((Set.Ici (μ.quantile p)).indicator (fun t ↦ t - μ.quantile p) (X i ω) -
              ∫ ω', (Set.Ici (μ.quantile p)).indicator (fun t ↦ t - μ.quantile p) (X 0 ω')
                ∂P)) ^ 2 ∂P)
      Filter.atTop (nhds 0) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let q_p : ℝ := μ.quantile p
  obtain ⟨_, hIio, hIci⟩ := cdf_and_tails_of_continuousAt_quantile hp hcont
  have h1 : Integrable id μ := h2.integrable one_le_two
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_two h2 q_p
  let W : ℕ → Ω → ℝ := fun i ω ↦ w (X i ω)
  have hW_lp (i : ℕ) : MemLp (W i) 2 P := by
    have hmap : MemLp w 2 (P.map (X i)) := by rw [(hlaw i).map_eq]; exact hw_lp
    have hae : AEStronglyMeasurable w (P.map (X i)) := by
      rw [(hlaw i).map_eq]; exact hw_lp.aestronglyMeasurable
    exact (memLp_map_measure_iff hae (hlaw i).aemeasurable).mp hmap
  have hW0_mean : ∫ ω', W 0 ω' ∂P = tailMoment μ q_p - q_p * (1 - p) := by
    rw [show W 0 = w ∘ X 0 from rfl,
      (hlaw 0).integral_comp (hw_lp.integrable one_le_two).aestronglyMeasurable,
      integral_indicator_sub_eq_tailMoment h1 q_p, hIci]
  have hX_sq_int (i : ℕ) : Integrable (fun ω ↦ X i ω ^ 2) P := by
    have hXi : MemLp (X i) 2 P := by
      have hm : MemLp id 2 (P.map (X i)) := (hlaw i).map_eq.symm ▸ h2
      exact (memLp_map_measure_iff aestronglyMeasurable_id (hlaw i).aemeasurable).mp hm
    exact hXi.integrable_sq
  have hX_sq_mean (i : ℕ) : ∫ ω, X i ω ^ 2 ∂P = ∫ x, x ^ 2 ∂μ := by
    have hsq_μ : Integrable (fun x : ℝ ↦ x ^ 2) μ := h2.integrable_sq
    exact (hlaw i).integral_comp hsq_μ.aestronglyMeasurable
  let rem : ℕ → Ω → ℝ := fun n ω ↦
    (√(n : ℝ))⁻¹ * ((orderStatTailSum p (fun i : Fin n ↦ X i ω) -
        q_p * ((n : ℝ) - ((⌈(n : ℝ) * p⌉₊ - 1 : ℕ) : ℝ))) -
      ∑ i : Fin n, W i ω)
  have hrem_lp (n : ℕ) : MemLp (rem n) 2 P := by
    have hsumW : MemLp (fun ω ↦ ∑ i : Fin n, W i ω) 2 P := by
      have hfn : (fun ω ↦ ∑ i : Fin n, W i ω) = ∑ i : Fin n, W i := by
        ext ω; simp [Finset.sum_apply]
      rw [hfn]; exact memLp_finsetSum' Finset.univ fun i _ ↦ hW_lp i
    exact (((memLp_orderStatTailSum h2 hlaw p n).sub (memLp_const _)).sub hsumW).const_mul _
  suffices hrem_lim : Tendsto (fun n : ℕ ↦ ∫ ω, rem n ω ^ 2 ∂P) atTop (nhds 0) by
    have hdom : Tendsto (fun n : ℕ ↦ 2 * (∫ ω, rem n ω ^ 2 ∂P) + 2 * q_p ^ 2 / (n : ℝ))
        atTop (nhds 0) := by
      have hbias : Tendsto (fun n : ℕ ↦ 2 * q_p ^ 2 / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (hrem_lim.const_mul 2).add hbias
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    let _ : NeZero n := ⟨by omega⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let m : ℕ := ⌈(n : ℝ) * p⌉₊ - 1
    have hbias_le : |(n : ℝ) * p - (m : ℝ)| ≤ 1 := by
      have h1_ceil : 1 ≤ ⌈(n : ℝ) * p⌉₊ := one_le_ceil_mul hp.1
      have hlo : (n : ℝ) * p ≤ (⌈(n : ℝ) * p⌉₊ : ℝ) := Nat.le_ceil _
      have hhi : (⌈(n : ℝ) * p⌉₊ : ℝ) < (n : ℝ) * p + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hp.1.le)
      rw [Nat.cast_sub h1_ceil, Nat.cast_one, abs_le]; constructor <;> linarith
    have hbias_sq : ((√(n : ℝ))⁻¹ * (q_p * ((n : ℝ) * p - (m : ℝ)))) ^ 2 ≤
        q_p ^ 2 / (n : ℝ) := by
      have hb2 : ((n : ℝ) * p - (m : ℝ)) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hbias_le]
      calc ((√(n : ℝ))⁻¹ * (q_p * ((n : ℝ) * p - (m : ℝ)))) ^ 2
          = (n : ℝ)⁻¹ * (q_p ^ 2 * ((n : ℝ) * p - (m : ℝ)) ^ 2) := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, mul_pow]
        _ ≤ (n : ℝ)⁻¹ * (q_p ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb2 (sq_nonneg q_p)) (inv_nonneg.mpr hn_pos.le)
        _ = q_p ^ 2 / (n : ℝ) := by ring
    have hdecomp (ω : Ω) :
        √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p) -
          (√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P) =
        rem n ω + (√(n : ℝ))⁻¹ * (q_p * ((n : ℝ) * p - (m : ℝ))) := by
      have hmean_sum : ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P) =
          (∑ i : Fin n, W i ω) - (n : ℝ) * (tailMoment μ q_p - q_p * (1 - p)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hW0_mean]
      have hsqrt_div : √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) -
          tailMoment μ q_p) =
          (√(n : ℝ))⁻¹ * (orderStatTailSum p (fun i : Fin n ↦ X i ω) -
            (n : ℝ) * tailMoment μ q_p) := by
        rw [orderStatTailMean_apply]
        have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsqrt_pos.ne']
        rw [hsq]
      rw [hsqrt_div, hmean_sum]
      dsimp only [rem, m]
      ring
    have hint_D : Integrable (fun ω ↦
        (√(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p) -
          (√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P)) ^ 2) P := by
      simp_rw [hdecomp]
      exact ((hrem_lp n).add (memLp_const _)).integrable_sq
    have hint_bound : Integrable (fun ω ↦ 2 * rem n ω ^ 2 + 2 * q_p ^ 2 / (n : ℝ)) P :=
      (((hrem_lp n).integrable_sq).const_mul 2).add (integrable_const _)
    calc ∫ ω, (√(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p) -
            (√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P)) ^ 2 ∂P
        ≤ ∫ ω, (2 * rem n ω ^ 2 + 2 * q_p ^ 2 / (n : ℝ)) ∂P := by
          refine integral_mono hint_D hint_bound fun ω ↦ ?_
          rw [hdecomp ω]
          let b0 := (√(n : ℝ))⁻¹ * (q_p * ((n : ℝ) * p - (m : ℝ)))
          have h2ab : (rem n ω + b0) ^ 2 ≤ 2 * rem n ω ^ 2 + 2 * b0 ^ 2 := by
            nlinarith [sq_nonneg (rem n ω - b0)]
          have hb0 : b0 ^ 2 ≤ q_p ^ 2 / (n : ℝ) := hbias_sq
          change (rem n ω + b0) ^ 2 ≤ 2 * rem n ω ^ 2 + 2 * q_p ^ 2 / (n : ℝ)
          rw [mul_div_assoc]
          linarith
      _ = 2 * (∫ ω, rem n ω ^ 2 ∂P) + 2 * q_p ^ 2 / (n : ℝ) := by
          rw [integral_add (((hrem_lp n).integrable_sq).const_mul 2) (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := √(ε / 16)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have h4δ2 : 4 * δ ^ 2 = ε / 4 := by
    dsimp [δ]; rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨c_δ, hc_pos, N₀, hdrop⟩ := measureReal_dropCoordEvent_le hp huniq hindep hlaw hδ
  have hexp_lim : Tendsto (fun n : ℕ ↦ (16 * (∫ x, x ^ 2 ∂μ) + 16 * q_p ^ 2) *
      ((n : ℝ) * Real.exp (-c_δ * (n : ℝ)))) atTop (nhds 0) := by
    have hrpow := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c_δ hc_pos).comp
      tendsto_natCast_atTop_atTop
    have hn_exp : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c_δ * (n : ℝ))) atTop (nhds 0) :=
      hrpow.congr fun n ↦ by simp
    simpa using hn_exp.const_mul (16 * (∫ x, x ^ 2 ∂μ) + 16 * q_p ^ 2)
  filter_upwards [eventually_ge_atTop (max 1 N₀),
    hexp_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn_max hn_tail
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn_max
  have hnN : N₀ ≤ n := (le_max_right 1 N₀).trans hn_max
  let _ : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let G : Set Ω := {ω | δ ≤ |sampleQuantile p (fun i : Fin n ↦ X i ω) - q_p|}
  have hG_meas : NullMeasurableSet G P :=
    nullMeasurableSet_le aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable
        (((measurable_sampleQuantile p).comp_aemeasurable
          (aemeasurable_prefix_fin hlaw n)).sub_const q_p))
  have hsplit : ∫ ω, rem n ω ^ 2 ∂P =
      (∫ ω in Gᶜ, rem n ω ^ 2 ∂P) + ∫ ω in G, rem n ω ^ 2 ∂P :=
    (integral_add_compl₀ hG_meas (hrem_lp n).integrable_sq).symm.trans (add_comm _ _)
  have hGc_le : ∫ ω in Gᶜ, rem n ω ^ 2 ∂P ≤ 4 * δ ^ 2 := by
    let m : ℕ := ⌈(n : ℝ) * p⌉₊ - 1
    let K_fn : Ω → ℝ := fun ω ↦
      (((tailCountLt q_p (fun i : Fin n ↦ X i ω) : ℝ) - (m : ℝ)) ^ 2) / (n : ℝ)
    have hK_int : Integrable K_fn P := by
      have hK_meas : AEStronglyMeasurable K_fn P := by
        have heq : K_fn = fun ω ↦
            (((∑ i : Fin n, (Set.Iio q_p).indicator (1 : ℝ → ℝ) (X i ω)) - (m : ℝ)) ^ 2) /
              (n : ℝ) := by
          ext ω; dsimp [K_fn]; rw [tailCountLt_cast_eq_sum_indicator]
        rw [heq]
        exact ((((Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
          (measurable_const.indicator measurableSet_Iio).comp_aemeasurable
            (hlaw (i : ℕ)).aemeasurable
          ).sub_const _).pow_const 2).div_const _).aestronglyMeasurable
      exact Integrable.of_bound hK_meas (((n + m : ℕ) : ℝ) ^ 2 / (n : ℝ))
        (Eventually.of_forall fun ω ↦ by
          dsimp [K_fn]
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hn_pos.le)]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have hKle : (tailCountLt q_p (fun i : Fin n ↦ X i ω) : ℝ) ≤ n :=
            Nat.cast_le.mpr (tailCountLt_le q_p _)
          have h0K : (0 : ℝ) ≤ tailCountLt q_p (fun i : Fin n ↦ X i ω) := Nat.cast_nonneg _
          have h0m : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          push_cast; nlinarith)
    have hpt_Gc : ∀ ω ∈ Gᶜ, rem n ω ^ 2 ≤ δ ^ 2 * K_fn ω := fun ω hω ↦ by
      have hlt : |sampleQuantile p (fun i : Fin n ↦ X i ω) - q_p| < δ := not_le.mp hω
      have hbah := abs_orderStatTailSum_sub_indicator_sub_le hp q_p (fun i : Fin n ↦ X i ω)
      have habs_rem : |rem n ω| ≤
          (√(n : ℝ))⁻¹ * |(tailCountLt q_p (fun i : Fin n ↦ X i ω) : ℝ) - (m : ℝ)| * δ := by
        dsimp only [rem, W, w, m]
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hbah.trans (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))
      have hsq_rem : rem n ω ^ 2 ≤
          ((√(n : ℝ))⁻¹ * |(tailCountLt q_p (fun i : Fin n ↦ X i ω) : ℝ) - (m : ℝ)| * δ) ^ 2 := by
        rw [← sq_abs (rem n ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_rem 2
      refine hsq_rem.trans_eq ?_
      dsimp [K_fn]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, sq_abs]
      ring
    calc ∫ ω in Gᶜ, rem n ω ^ 2 ∂P
        ≤ ∫ ω in Gᶜ, δ ^ 2 * K_fn ω ∂P :=
          setIntegral_mono_on₀ (hrem_lp n).integrable_sq.integrableOn
            (hK_int.const_mul _).integrableOn hG_meas.compl hpt_Gc
      _ ≤ ∫ ω, δ ^ 2 * K_fn ω ∂P :=
          setIntegral_le_integral (hK_int.const_mul _)
            (Eventually.of_forall fun ω ↦ mul_nonneg (sq_nonneg δ)
              (div_nonneg (sq_nonneg _) hn_pos.le))
      _ = δ ^ 2 * ∫ ω, K_fn ω ∂P := integral_const_mul _ _
      _ ≤ δ ^ 2 * 4 := mul_le_mul_of_nonneg_left
          (integral_tailCountLt_sub_ceil_sq_div_le hp hIio hindep hlaw hn1) (sq_nonneg δ)
      _ = 4 * δ ^ 2 := by ring
  have hG_le : ∫ ω in G, rem n ω ^ 2 ∂P ≤
      (16 * (∫ x, x ^ 2 ∂μ) + 16 * q_p ^ 2) * ((n : ℝ) * Real.exp (-c_δ * (n : ℝ))) := by
    have hsum_X2_int : Integrable (fun ω ↦ ∑ i : Fin n, X i ω ^ 2) P :=
      integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hX_sq_int (i : ℕ)
    have henv_int : Integrable (fun ω ↦
        8 * (∑ i : Fin n, X i ω ^ 2) + 8 * q_p ^ 2 * (n : ℝ)) P :=
      (hsum_X2_int.const_mul 8).add (integrable_const _)
    have hcoord (i : Fin n) :
        ∫ ω in G, X i ω ^ 2 ∂P ≤ (∫ x, x ^ 2 ∂μ) * (2 * Real.exp (-c_δ * (n : ℝ))) := by
      let E_i := dropCoordEvent X p q_p δ n i
      have hE_null : NullMeasurableSet E_i P := nullMeasurableSet_dropCoordEvent hlaw p q_p δ i
      have hsub_i : G ⊆ E_i := quantile_dev_subset_dropCoordEvent hp hδ i
      have hind_i := indepFun_sq_indicator_dropCoordEvent hindep hlaw p q_p δ i
      have hE_ind_int : Integrable (E_i.indicator (1 : Ω → ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator₀ hE_null
      have hprod_int : Integrable (fun ω ↦ X i ω ^ 2 * E_i.indicator (1 : Ω → ℝ) ω) P :=
        ProbabilityTheory.IndepFun.integrable_mul hind_i (hX_sq_int i) hE_ind_int
      have hE_int_eq : ∫ ω, E_i.indicator (1 : Ω → ℝ) ω ∂P = P.real E_i := by
        simp [integral_indicator₀ hE_null, Measure.real]
      have hx2_nn : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      calc ∫ ω in G, X i ω ^ 2 ∂P
          ≤ ∫ ω in G, X i ω ^ 2 * E_i.indicator (1 : Ω → ℝ) ω ∂P :=
            setIntegral_mono_on₀ (hX_sq_int i).integrableOn hprod_int.integrableOn hG_meas
              fun ω hω ↦ by rw [indicator_of_mem (hsub_i hω), Pi.one_apply, mul_one]
        _ ≤ ∫ ω, X i ω ^ 2 * E_i.indicator (1 : Ω → ℝ) ω ∂P :=
            setIntegral_le_integral hprod_int (Eventually.of_forall fun ω ↦
              mul_nonneg (sq_nonneg _) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one))
        _ = (∫ ω, X i ω ^ 2 ∂P) * (∫ ω, E_i.indicator (1 : Ω → ℝ) ω ∂P) :=
            ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_i
              (hX_sq_int i).aestronglyMeasurable hE_ind_int.aestronglyMeasurable
        _ = (∫ x, x ^ 2 ∂μ) * P.real E_i := by rw [hX_sq_mean i, hE_int_eq]
        _ ≤ (∫ x, x ^ 2 ∂μ) * (2 * Real.exp (-c_δ * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdrop n hnN i) hx2_nn
    have hG_prob : P.real G ≤ 2 * Real.exp (-c_δ * (n : ℝ)) := by
      let i₀ : Fin n := ⟨0, by omega⟩
      exact (measureReal_mono (quantile_dev_subset_dropCoordEvent hp hδ i₀)).trans
        (hdrop n hnN i₀)
    calc ∫ ω in G, rem n ω ^ 2 ∂P
        ≤ ∫ ω in G, (8 * (∑ i : Fin n, X i ω ^ 2) + 8 * q_p ^ 2 * (n : ℝ)) ∂P :=
          setIntegral_mono (hrem_lp n).integrable_sq.integrableOn henv_int.integrableOn fun ω ↦
            bahadur_rem_sq_envelope hp q_p (fun i : Fin n ↦ X i ω)
      _ = 8 * (∑ i : Fin n, ∫ ω in G, X i ω ^ 2 ∂P) + (8 * q_p ^ 2 * (n : ℝ)) * P.real G := by
          rw [integral_add (hsum_X2_int.const_mul 8).integrableOn integrableOn_const,
            integral_const_mul,
            integral_finsetSum (Finset.univ : Finset (Fin n))
              (fun i _ ↦ (hX_sq_int (i : ℕ)).integrableOn),
            integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
            ← Measure.real_def, mul_comm (P.real G)]
      _ ≤ 8 * (∑ _i : Fin n, (∫ x, x ^ 2 ∂μ) * (2 * Real.exp (-c_δ * (n : ℝ)))) +
            (8 * q_p ^ 2 * (n : ℝ)) * (2 * Real.exp (-c_δ * (n : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord i)
            (by positivity))
            (mul_le_mul_of_nonneg_left hG_prob (by positivity))
      _ = (16 * (∫ x, x ^ 2 ∂μ) + 16 * q_p ^ 2) * ((n : ℝ) * Real.exp (-c_δ * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hnonneg : 0 ≤ ∫ ω, rem n ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hsplit]
  linarith [hGc_le, h4δ2, hG_le, hn_tail]

/-- Quantitative $L^2(P)$ Bahadur linearization of `empiricalTailMean` for atomless square-
integrable Borel probability laws $\mu$ on $\mathbb{R}$ satisfying right-uniqueness at
$\mu.\mathrm{quantile}(p)$. -/
theorem tendsto_integral_sq_sqrt_mul_empiricalTailMean_sub_centeredSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω,
        (√(n : ℝ) * (empiricalTailMean p (fun i : Fin n ↦ X i ω) -
            tailMoment μ (μ.quantile p)) -
          (√(n : ℝ))⁻¹ * ∑ i : Fin n,
            ((Set.Ici (μ.quantile p)).indicator (fun t ↦ t - μ.quantile p) (X i ω) -
              ∫ ω', (Set.Ici (μ.quantile p)).indicator (fun t ↦ t - μ.quantile p) (X 0 ω')
                ∂P)) ^ 2 ∂P)
      Filter.atTop (nhds 0) := by
  have hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p) :=
    (Measure.continuous_cdf_of_noAtoms μ).continuousAt
  refine (tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum hp h2 hcont huniq hindep
    hlaw).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let _ : NeZero n := ⟨by omega⟩
  have hae := orderStatTailMean_ae_eq_empiricalTailMean hp.1 hp.2.le
    (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw i)
  exact integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])

private lemma tendsto_measureReal_ge_of_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℕ → Ω → ℝ}
    (hD : ∀ n, MemLp (D n) 2 P)
    (hlim : Tendsto (fun n ↦ ∫ ω, D n ω ^ 2 ∂P) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ |D n ω|}) atTop (nhds 0) := by
  have hdom : Tendsto (fun n ↦ (ε ^ 2)⁻¹ * ∫ ω, D n ω ^ 2 ∂P) atTop (nhds 0) := by
    simpa using hlim.const_mul (ε ^ 2)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  let S := {ω | ε ≤ |D n ω|}
  have hS : NullMeasurableSet S P :=
    nullMeasurableSet_le aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable (hD n).aemeasurable)
  have hmarkov : ε ^ 2 * P.real S ≤ ∫ ω, D n ω ^ 2 ∂P := by
    calc ε ^ 2 * P.real S
        = ∫ _ω in S, ε ^ 2 ∂P := by
          rw [integral_const, smul_eq_mul, mul_comm]
          simp [Measure.real]
      _ ≤ ∫ ω in S, D n ω ^ 2 ∂P :=
          setIntegral_mono_on₀ integrableOn_const (hD n).integrable_sq.integrableOn hS
            fun ω hω ↦ by
              have hle : ε ≤ |D n ω| := hω
              rw [← sq_abs (D n ω)]
              exact pow_le_pow_left₀ hε.le hle 2
      _ ≤ ∫ ω, D n ω ^ 2 ∂P :=
          setIntegral_le_integral (hD n).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  exact (le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr hmarkov

/-- In-probability Bahadur linearization of `orderStatTailMean`: for every $\varepsilon > 0$,
$P(|\sqrt{n}(\mathrm{orderStatTailMean}\, p\, X - a_{q_p}) - n^{-1/2} \sum_{i=1}^n (W_i -
\mathbb{E}[W_0])| \ge \varepsilon) \to 0$ as $n \to \infty$. -/
theorem tendsto_measureReal_abs_sqrt_mul_orderStatTailMean_sub_centeredSum_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | ε ≤
        |√(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) -
            tailMoment μ (μ.quantile p)) -
          (√(n : ℝ))⁻¹ * ∑ i : Fin n,
            ((Set.Ici (μ.quantile p)).indicator (fun t ↦ t - μ.quantile p) (X i ω) -
              ∫ ω', (Set.Ici (μ.quantile p)).indicator (fun t ↦ t - μ.quantile p) (X 0 ω') ∂P)|})
      Filter.atTop (nhds 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let q_p := μ.quantile p
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_two h2 q_p
  have hW_lp (i : ℕ) : MemLp (fun ω ↦ w (X i ω)) 2 P := by
    have hm : MemLp w 2 (P.map (X i)) := by rw [(hlaw i).map_eq]; exact hw_lp
    have hae : AEStronglyMeasurable w (P.map (X i)) := by
      rw [(hlaw i).map_eq]; exact hw_lp.aestronglyMeasurable
    exact (memLp_map_measure_iff hae (hlaw i).aemeasurable).mp hm
  have hD_lp (n : ℕ) : MemLp (fun ω ↦
      √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p) -
        (√(n : ℝ))⁻¹ * ∑ i : Fin n, (w (X i ω) - ∫ ω', w (X 0 ω') ∂P)) 2 P := by
    have hY : MemLp (fun ω ↦ √(n : ℝ) *
        (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p)) 2 P :=
      ((memLp_orderStatTailMean h2 hlaw p n).sub (memLp_const _)).const_mul _
    have hS : MemLp (fun ω ↦ (√(n : ℝ))⁻¹ *
        ∑ i : Fin n, (w (X i ω) - ∫ ω', w (X 0 ω') ∂P)) 2 P := by
      have hfn : (fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, (w (X i ω) - ∫ ω', w (X 0 ω') ∂P)) =
          fun ω ↦ (√(n : ℝ))⁻¹ *
            ((∑ i : Fin n, ((fun ω ↦ w (X i ω)) - fun _ ↦ ∫ ω', w (X 0 ω') ∂P)) : Ω → ℝ) ω := by
        ext ω; simp [Finset.sum_apply]
      rw [hfn]
      exact (memLp_finsetSum' (Finset.univ : Finset (Fin n))
        fun i _ ↦ (hW_lp (i : ℕ)).sub (memLp_const _)).const_mul _
    exact hY.sub hS
  exact tendsto_measureReal_ge_of_tendsto_integral_sq hD_lp
    (tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum hp h2 hcont huniq hindep hlaw)
    hε

/-! ### 3. Asymptotic Normality and Rescaled Variance Convergence -/

/-- Central limit theorem for `orderStatTailMean`: for any square-integrable Borel probability
measure $\mu$ on $\mathbb{R}$, $p \in (0, 1)$, `ContinuousAt (cdf μ) (μ.quantile p)`, and
right-uniqueness `∀ ε > 0, p < cdf μ (μ.quantile p + ε)`, $\sqrt{n} (\mathrm{orderStatTailMean}\,
p\, X - a_{q_p})$ converges in distribution to $\mathcal{N}(0, \mathrm{centeredTailVariance}\, \mu\,
(\mu.\mathrm{quantile}\, p))$. -/
theorem tendstoInDistribution_sqrt_mul_orderStatTailMean_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let v_nn : ℝ≥0 := ⟨centeredTailVariance μ (μ.quantile p), by
      rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _⟩
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ (μ.quantile p)))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 v_nn) := by
  dsimp only
  let q_p := μ.quantile p
  have hv_nn : 0 ≤ centeredTailVariance μ q_p := by
    rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _
  let v_nn : ℝ≥0 := ⟨centeredTailVariance μ q_p, hv_nn⟩
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v_nn) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v_nn
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_meas : Measurable w := (measurable_id.sub_const q_p).indicator measurableSet_Ici
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_two h2 q_p
  let W : ℕ → Ω → ℝ := fun i ω ↦ w (X i ω)
  have hW0_lp : MemLp (W 0) 2 P := by
    have hm : MemLp w 2 (P.map (X 0)) := by rw [(hlaw 0).map_eq]; exact hw_lp
    have hae : AEStronglyMeasurable w (P.map (X 0)) := by
      rw [(hlaw 0).map_eq]; exact hw_lp.aestronglyMeasurable
    exact (memLp_map_measure_iff hae (hlaw 0).aemeasurable).mp hm
  have hW_indep : iIndepFun W P := hindep.comp (fun _ ↦ w) (fun _ ↦ hw_meas)
  have hW_ident (i : ℕ) : IdentDistrib (W i) (W 0) P P :=
    ((hlaw i).identDistrib (hlaw 0)).comp hw_meas
  have hW_var : Var[W 0; P].toNNReal = v_nn := by
    apply NNReal.coe_injective
    have hv : Var[W 0; P] = centeredTailVariance μ q_p := by
      rw [centeredTailVariance_apply, ← (hlaw 0).map_eq,
        variance_map hw_meas.aemeasurable (hlaw 0).aemeasurable]
      rfl
    rw [hv, Real.coe_toNNReal _ hv_nn]; rfl
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P' := ProbabilityTheory.gaussianReal 0 v_nn)
    (Y := id) (hW_var ▸ HasLaw.id) hW0_lp hW_indep hW_ident
  have hsum_eq (n : ℕ) (ω : Ω) :
      (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, W k ω - (n : ℝ) * ∫ ω', W 0 ω' ∂P) =
        (√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ W k ω) n, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hY_meas (n : ℕ) : AEMeasurable
      (fun ω ↦ √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p)) P :=
    (((measurable_orderStatTailMean p).comp_aemeasurable
      (aemeasurable_prefix_fin hlaw n)).sub_const _).const_mul _
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas fun ε hε ↦ ?_
  refine (tendsto_measureReal_abs_sqrt_mul_orderStatTailMean_sub_centeredSum_ge hp h2 hcont huniq
    hindep hlaw hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, Real.dist_eq, hsum_eq]
  rfl

/-- Central limit theorem for `empiricalTailMean`: for any atomless square-integrable Borel
probability measure $\mu$ on $\mathbb{R}$, $p \in (0, 1)$, and right-uniqueness
`∀ ε > 0, p < cdf μ (μ.quantile p + ε)`, $\sqrt{n} (\mathrm{empiricalTailMean}\, p\, X - a_{q_p})$
converges in distribution to $\mathcal{N}(0, \mathrm{centeredTailVariance}\, \mu\,
(\mu.\mathrm{quantile}\, p))$. -/
theorem tendstoInDistribution_sqrt_mul_empiricalTailMean_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    let v_nn : ℝ≥0 := ⟨centeredTailVariance μ (μ.quantile p), by
      rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _⟩
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (empiricalTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ (μ.quantile p)))
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (ProbabilityTheory.gaussianReal 0 v_nn) := by
  dsimp only
  let v_nn : ℝ≥0 := ⟨centeredTailVariance μ (μ.quantile p), by
    rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _⟩
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v_nn) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v_nn
  have hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p) :=
    (Measure.continuous_cdf_of_noAtoms μ).continuousAt
  have hord := tendstoInDistribution_sqrt_mul_orderStatTailMean_sub hp h2 hcont huniq hindep hlaw
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) *
      (empiricalTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ (μ.quantile p))) P :=
    (((measurable_empiricalTailMean p).comp_aemeasurable
      (aemeasurable_prefix_fin hlaw n)).sub_const _).const_mul _
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hord hmeas fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let _ : NeZero n := ⟨by omega⟩
  have hae := orderStatTailMean_ae_eq_empiricalTailMean hp.1 hp.2.le
    (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw i)
  symm
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  intro heq
  rw [heq, sub_self, abs_zero] at hω
  linarith

/-- Rescaled variance convergence for `orderStatTailMean`: $n \cdot \mathrm{Var}_P(U_n(p))$
converges to `centeredTailVariance μ (μ.quantile p)` as $n \to \infty$. -/
theorem tendsto_nat_mul_variance_orderStatTailMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p))
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.variance (fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)) P)
      Filter.atTop (nhds (centeredTailVariance μ (μ.quantile p))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let q_p := μ.quantile p
  let v := centeredTailVariance μ q_p
  have hv_nn : 0 ≤ v := by
    dsimp [v]; rw [centeredTailVariance_apply]; exact ProbabilityTheory.variance_nonneg _ _
  let w : ℝ → ℝ := (Set.Ici q_p).indicator (fun t ↦ t - q_p)
  have hw_meas : Measurable w := (measurable_id.sub_const q_p).indicator measurableSet_Ici
  have hw_lp : MemLp w 2 μ := memLp_indicator_sub_two h2 q_p
  let W : ℕ → Ω → ℝ := fun i ω ↦ w (X i ω)
  have hW_lp (i : ℕ) : MemLp (W i) 2 P := by
    have hm : MemLp w 2 (P.map (X i)) := by rw [(hlaw i).map_eq]; exact hw_lp
    have hae : AEStronglyMeasurable w (P.map (X i)) := by
      rw [(hlaw i).map_eq]; exact hw_lp.aestronglyMeasurable
    exact (memLp_map_measure_iff hae (hlaw i).aemeasurable).mp hm
  have hW_mean (i : ℕ) : ∫ ω, W i ω ∂P = ∫ ω', W 0 ω' ∂P :=
    (((hlaw i).identDistrib (hlaw 0)).comp hw_meas).integral_eq
  have hW_var (i : ℕ) : Var[W i; P] = v := by
    have hv_def : v = Var[w; μ] := by dsimp [v]; rw [centeredTailVariance_apply]
    rw [hv_def, ← (hlaw i).map_eq, variance_map hw_meas.aemeasurable (hlaw i).aemeasurable]
    rfl
  let Y : ℕ → Ω → ℝ := fun n ω ↦
    √(n : ℝ) * (orderStatTailMean p (fun i : Fin n ↦ X i ω) - tailMoment μ q_p)
  let S : ℕ → Ω → ℝ := fun n ω ↦
    (√(n : ℝ))⁻¹ * ∑ i : Fin n, (W i ω - ∫ ω', W 0 ω' ∂P)
  let Δ : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - S n ω
  have hY_lp (n : ℕ) : MemLp (Y n) 2 P :=
    ((memLp_orderStatTailMean h2 hlaw p n).sub (memLp_const _)).const_mul _
  have hS_lp (n : ℕ) : MemLp (S n) 2 P := by
    have hfn : S n = fun ω ↦ (√(n : ℝ))⁻¹ *
        ((∑ i : Fin n, (W i - fun _ ↦ ∫ ω', W 0 ω' ∂P)) : Ω → ℝ) ω := by
      ext ω; simp [S, Finset.sum_apply]
    rw [hfn]
    exact (memLp_finsetSum' (Finset.univ : Finset (Fin n))
      fun i _ ↦ (hW_lp (i : ℕ)).sub (memLp_const _)).const_mul _
  have hΔ_lp (n : ℕ) : MemLp (Δ n) 2 P := (hY_lp n).sub (hS_lp n)
  have hΔ_lim : Tendsto (fun n ↦ ∫ ω, Δ n ω ^ 2 ∂P) atTop (nhds 0) :=
    tendsto_integral_sq_sqrt_mul_orderStatTailMean_sub_centeredSum hp h2 hcont huniq hindep hlaw
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let r : ℝ := ε / (2 * (v + 1))
  have hr_pos : 0 < r := by positivity
  have hrv : r * v < ε / 2 := by
    dsimp [r]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hrem_lim : Tendsto (fun n ↦ (1 + r⁻¹) * ∫ ω, Δ n ω ^ 2 ∂P) atTop (nhds 0) := by
    simpa using hΔ_lim.const_mul (1 + r⁻¹)
  filter_upwards [eventually_ge_atTop 1,
    hrem_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn1 hn_rem
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hY_var : Var[Y n; P] =
      (n : ℝ) * Var[fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω); P] := by
    let U : Ω → ℝ := fun ω ↦ orderStatTailMean p (fun i : Fin n ↦ X i ω)
    have hU_lp : MemLp U 2 P := memLp_orderStatTailMean h2 hlaw p n
    have hshift : Var[fun ω ↦ U ω - tailMoment μ q_p; P] = Var[U; P] := by
      rw [show (fun ω ↦ U ω - tailMoment μ q_p) = U - fun _ ↦ tailMoment μ q_p from rfl,
        variance_eq_integral ((hU_lp.sub (memLp_const _)).aemeasurable),
        variance_eq_integral hU_lp.aemeasurable]
      simp only [Pi.sub_apply, integral_sub (hU_lp.integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
    change Var[fun ω ↦ √(n : ℝ) * (U ω - tailMoment μ q_p); P] = (n : ℝ) * Var[U; P]
    rw [variance_const_mul, Real.sq_sqrt hn_pos.le, hshift]
  have hS_mean : ∫ ω, S n ω ∂P = 0 := by
    dsimp only [S]
    have hint_i (i : Fin n) : Integrable (fun ω ↦ W (i : ℕ) ω - ∫ ω', W 0 ω' ∂P) P :=
      ((hW_lp (i : ℕ)).sub (memLp_const _)).integrable one_le_two
    rw [integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hint_i i]
    have hz (i : Fin n) : ∫ ω, (W (i : ℕ) ω - ∫ ω', W 0 ω' ∂P) ∂P = 0 := by
      rw [integral_sub ((hW_lp (i : ℕ)).integrable one_le_two) (integrable_const _),
        hW_mean (i : ℕ), integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    simp [hz]
  have hS_sq : ∫ ω, S n ω ^ 2 ∂P = v := by
    have hv_eq : Var[S n; P] = ∫ ω, S n ω ^ 2 ∂P := by
      rw [variance_eq_integral (hS_lp n).aemeasurable, hS_mean]; simp
    rw [← hv_eq]
    dsimp only [S]
    let Z : Fin n → Ω → ℝ := fun i ω ↦ W i ω - ∫ ω', W 0 ω' ∂P
    have hZ_lp (i : Fin n) : MemLp (Z i) 2 P := (hW_lp i).sub (memLp_const _)
    have hZ_indep : iIndepFun Z P :=
      (hindep.precomp Fin.val_injective).comp (fun _ x ↦ w x - ∫ ω', W 0 ω' ∂P)
        (fun _ ↦ hw_meas.sub_const _)
    have hZ_var (i : Fin n) : Var[Z i; P] = v := by
      have hsh : Var[Z i; P] = Var[W i; P] := by
        rw [variance_eq_integral (hZ_lp i).aemeasurable,
          variance_eq_integral (hW_lp i).aemeasurable,
          integral_sub ((hW_lp i).integrable one_le_two) (integrable_const _), hW_mean i,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp [Z]; ring
      exact hsh.trans (hW_var i)
    rw [variance_const_mul, inv_pow, Real.sq_sqrt hn_pos.le,
      show (fun ω ↦ ∑ i : Fin n, Z i ω) = ∑ i : Fin n, Z i by ext ω; simp,
      IndepFun.variance_sum (fun i _ ↦ hZ_lp i) (fun i _ j _ hij ↦ hZ_indep.indepFun hij),
      Finset.sum_congr rfl fun i _ ↦ hZ_var i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
  let δ' : Ω → ℝ := fun ω ↦ Δ n ω - ∫ ω', Δ n ω' ∂P
  have hδ'_lp : MemLp δ' 2 P := (hΔ_lp n).sub (memLp_const _)
  have hδ'_sq_le : ∫ ω, δ' ω ^ 2 ∂P ≤ ∫ ω, Δ n ω ^ 2 ∂P := by
    have hv_δ : Var[Δ n; P] = ∫ ω, δ' ω ^ 2 ∂P := variance_eq_integral (hΔ_lp n).aemeasurable
    rw [← hv_δ, variance_eq_sub (hΔ_lp n)]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ ω, Δ n ω ∂P)]
  have hY_var_eq : Var[Y n; P] = ∫ ω, (S n ω + δ' ω) ^ 2 ∂P := by
    rw [variance_eq_integral (hY_lp n).aemeasurable]
    have hY_mean : ∫ ω', Y n ω' ∂P = ∫ ω', Δ n ω' ∂P := by
      have heq : Y n = fun ω ↦ S n ω + Δ n ω := by ext ω; dsimp [Δ]; ring
      rw [heq, integral_add ((hS_lp n).integrable one_le_two) ((hΔ_lp n).integrable one_le_two),
        hS_mean, zero_add]
    rw [hY_mean]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp [δ', Δ]; ring
  have hdiff_bound : |Var[Y n; P] - v| ≤ r * v + (1 + r⁻¹) * ∫ ω, Δ n ω ^ 2 ∂P := by
    have hSδ_sq : Integrable (fun ω ↦ (S n ω + δ' ω) ^ 2) P :=
      by simpa only [Pi.add_apply, Pi.pow_apply] using ((hS_lp n).add hδ'_lp).integrable_sq
    rw [hY_var_eq, ← hS_sq, ← integral_sub hSδ_sq (hS_lp n).integrable_sq]
    have hpt (ω : Ω) : |(S n ω + δ' ω) ^ 2 - S n ω ^ 2| ≤
        r * S n ω ^ 2 + (1 + r⁻¹) * δ' ω ^ 2 := by
      have hsq_r : 0 ≤ (√r * |S n ω| - |δ' ω| / √r) ^ 2 := sq_nonneg _
      have hexp : (√r * |S n ω| - |δ' ω| / √r) ^ 2 =
          r * S n ω ^ 2 - 2 * |S n ω| * |δ' ω| + r⁻¹ * δ' ω ^ 2 := by
        have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hsr2 : √r ^ 2 = r := Real.sq_sqrt hr_pos.le
        calc (√r * |S n ω| - |δ' ω| / √r) ^ 2
            = √r ^ 2 * |S n ω| ^ 2 - 2 * |S n ω| * |δ' ω| + (|δ' ω| ^ 2) / (√r ^ 2) := by
              field_simp [hsr]; ring
          _ = r * S n ω ^ 2 - 2 * |S n ω| * |δ' ω| + r⁻¹ * δ' ω ^ 2 := by
              rw [hsr2, sq_abs, sq_abs, div_eq_inv_mul]
      have habs : |(S n ω + δ' ω) ^ 2 - S n ω ^ 2| ≤ 2 * |S n ω| * |δ' ω| + δ' ω ^ 2 := by
        have hid : (S n ω + δ' ω) ^ 2 - S n ω ^ 2 = 2 * (S n ω * δ' ω) + δ' ω ^ 2 := by ring
        rw [hid]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos two_pos, abs_mul, abs_sq]
        linarith
      linarith
    have hmul : (1 + r⁻¹) * ∫ ω, δ' ω ^ 2 ∂P ≤ (1 + r⁻¹) * ∫ ω, Δ n ω ^ 2 ∂P :=
      mul_le_mul_of_nonneg_left hδ'_sq_le (by positivity)
    calc |∫ ω, ((S n ω + δ' ω) ^ 2 - S n ω ^ 2) ∂P|
        ≤ ∫ ω, |(S n ω + δ' ω) ^ 2 - S n ω ^ 2| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (r * S n ω ^ 2 + (1 + r⁻¹) * δ' ω ^ 2) ∂P :=
          integral_mono (((hS_lp n).add hδ'_lp).integrable_sq.sub (hS_lp n).integrable_sq).norm
            (((hS_lp n).integrable_sq.const_mul r).add (hδ'_lp.integrable_sq.const_mul (1 + r⁻¹)))
            hpt
      _ = r * v + (1 + r⁻¹) * ∫ ω, δ' ω ^ 2 ∂P := by
          have hint1 : Integrable (fun ω ↦ r * S n ω ^ 2) P :=
            ((hS_lp n).integrable_sq).const_mul r
          have hint2 : Integrable (fun ω ↦ (1 + r⁻¹) * δ' ω ^ 2) P :=
            (hδ'_lp.integrable_sq).const_mul (1 + r⁻¹)
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
          congr 1
          exact congrArg (r * ·) hS_sq
      _ ≤ r * ∫ ω, S n ω ^ 2 ∂P + (1 + r⁻¹) * ∫ ω, Δ n ω ^ 2 ∂P := by
          rw [hS_sq]; linarith [hmul]
  rw [Real.dist_eq, ← hY_var]
  linarith [hdiff_bound, hrv, hn_rem]

/-- Rescaled variance convergence for `empiricalTailMean` under an atomless square-integrable Borel
probability law $\mu$ on $\mathbb{R}$ satisfying right-uniqueness at $\mu.\mathrm{quantile}(p)$. -/
theorem tendsto_nat_mul_variance_empiricalTailMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (h2 : MemLp id 2 μ)
    (huniq : ∀ ε > 0, p < ProbabilityTheory.cdf μ (μ.quantile p + ε))
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) μ P) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        ProbabilityTheory.variance (fun ω ↦ empiricalTailMean p (fun i : Fin n ↦ X i ω)) P)
      Filter.atTop (nhds (centeredTailVariance μ (μ.quantile p))) := by
  have hcont : ContinuousAt (ProbabilityTheory.cdf μ) (μ.quantile p) :=
    (Measure.continuous_cdf_of_noAtoms μ).continuousAt
  refine (tendsto_nat_mul_variance_orderStatTailMean hp h2 hcont huniq hindep hlaw).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let _ : NeZero n := ⟨by omega⟩
  have hae := orderStatTailMean_ae_eq_empiricalTailMean hp.1 hp.2.le
    (hindep.precomp Fin.val_injective) (fun i : Fin n ↦ hlaw i)
  rw [variance_congr hae]

end Papers.arxiv_2511_04784
