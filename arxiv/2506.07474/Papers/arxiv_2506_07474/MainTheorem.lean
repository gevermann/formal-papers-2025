module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir Pujahari, Punya Plaban Satpathy,
   "Erdős-Kac type theorem for the number of scattering geodesics on modular surface",
   arXiv:2506.07474, https://arxiv.org/abs/2506.07474. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07474.Defs
public import Papers.arxiv_2506_07474.ModularScattering
public import Papers.arxiv_2506_07474.NegOneSqSupport

import PaperLib.NumberTheory.ArithmeticFunction.ErdosPomerance
import Papers.arxiv_2506_07474.ExceptionalSet
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Erdős–Kac Theorem for Scattering Geodesics on the Modular Surface

This module completes the formalization of Sudhir Pujahari and Punya Plaban Satpathy,
*"Erdős-Kac type theorem for the number of scattering geodesics on modular surface"*
(`arXiv:2506.07474`), proving Proposition 2.4 and Theorem 1.4 from Sections 2–3:

* the Erdős–Pomerance normal law for $\omega(\varphi(q))$ (`prop_erdoskacphi`);
* the indicator sums $S(x, a)$ and $S_1(x, a)$ comparing $\omega(\varphi(q))$ and $\omega(n_q)$
  (`totientExceedSum`, `scatteringExceedSum`), together with the two-case decomposition
  $T(x, a) = T_1(x, a) + T_2(x, a)$ over $q \in E(x)$ (`Case I`, `exceptionalDiffSum`) and
  $q \notin E(x)$ (`Case II`, `regularDiffSum`, `regularDropSet`, `regularRiseSet`);
* the main Erdős–Kac limit theorem for $\omega(n_q)$ (`theorem_main`), together with
  intended-domain non-vacuity checks (`nonvacuity_scatteringGeodesics_two`,
  `nonvacuity_scatteringGeodesicCount_five`).

## Main declarations

- `Papers.arxiv_2506_07474.prop_erdoskacphi`
- `Papers.arxiv_2506_07474.erdosKacMeanScale`, `Papers.arxiv_2506_07474.erdosKacStdScale`
- `Papers.arxiv_2506_07474.totientExceedIndicator`,
  `Papers.arxiv_2506_07474.scatteringExceedIndicator`,
  `Papers.arxiv_2506_07474.totientExceedSum`,
  `Papers.arxiv_2506_07474.scatteringExceedSum`,
  `Papers.arxiv_2506_07474.diffExceedSum`,
  `Papers.arxiv_2506_07474.exceptionalDiffSum`,
  `Papers.arxiv_2506_07474.regularDiffSum`,
  `Papers.arxiv_2506_07474.regularDropSet`,
  `Papers.arxiv_2506_07474.regularRiseSet`
- `Papers.arxiv_2506_07474.theorem_main`

## Source correspondence

Corresponds to `EKS_arxiv_.tex` (`arXiv:2506.07474`),
Sections 2–3 (lines 319–326 and 443–599):
- Theorem 1.4 (`\label{main}`, lines 319–326): `theorem_main`.
- Proposition 2.4 (`\label{erdoskacphi}`, lines 443–450): `prop_erdoskacphi`.
- Section 3 proof (`Case I` & `Case II`, lines 461–598): `erdosKacMeanScale`, `erdosKacStdScale`,
  `totientExceedIndicator`, `scatteringExceedIndicator`, `totientExceedSum`,
  `scatteringExceedSum`, `diffExceedSum`, `exceptionalDiffSum`, `regularDiffSum`,
  `regularDropSet`, `regularRiseSet`, `tendsto_exceptionalDiffSum_div`,
  `tendsto_regularDiffSum_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_07474

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ArithmeticFunction MatrixGroups

/-! ### Proposition 2.4: Erdős–Pomerance Theorem for $\omega(\varphi(q))$ -/

/-- Proposition 2.4 (`erdoskacphi`): Erdős–Pomerance central limit law for $\omega(\varphi(q))$
with standard normal cumulative distribution function $\Phi(a) = \text{stdNormalCdf } a$. -/
theorem prop_erdoskacphi (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
        (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2))).card : ℝ) / x)
      atTop (𝓝 (stdNormalCdf a)) := by
  rw [stdNormalCdf_eq_cdf_gaussian]
  exact ArithmeticFunction.tendsto_erdosPomerance_totient a

/-! ### Section 3 Comparison Sums and Two-Case Reduction -/

/-- Centering function $f(x) := \frac{1}{2} (\log \log x)^2$. -/
noncomputable def erdosKacMeanScale (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2

/-- Normalization scale $g(x) := \frac{1}{\sqrt{3}} (\log \log x)^{3/2}$. -/
noncomputable def erdosKacStdScale (x : ℝ) : ℝ :=
  (1 / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)

/-- Indicator $I(q, x, a) = 1$ iff $(\omega(\varphi(q)) - f(x)) / g(x) \le a$. -/
noncomputable def totientExceedIndicator (q : ℕ) (x a : ℝ) : ℝ :=
  if ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
      erdosKacStdScale x ≤ a then 1 else 0

/-- Indicator $I_1(q, x, a) = 1$ iff $(\omega(n_q) - f(x)) / g(x) \le a$. -/
noncomputable def scatteringExceedIndicator (q : ℕ) (x a : ℝ) : ℝ :=
  if ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x ≤ a then 1 else 0

/-- Sum $S(x, a) := \sum_{1 \le q \le x} I(q, x, a)$. -/
noncomputable def totientExceedSum (x a : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, totientExceedIndicator q x a

/-- Sum $S_1(x, a) := \sum_{1 \le q \le x} I_1(q, x, a)$. -/
noncomputable def scatteringExceedSum (x a : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊x⌋₊, scatteringExceedIndicator q x a

/-- Discrepancy sum $T(x, a) := S(x, a) - S_1(x, a)$. -/
noncomputable def diffExceedSum (x a : ℝ) : ℝ :=
  totientExceedSum x a - scatteringExceedSum x a

/-- Exceptional-set contribution $T_1(x, a) := \sum_{1 \le q \le x,\ q \in E(x)} (I - I_1)$. -/
noncomputable def exceptionalDiffSum (x a : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ totientDiscrepancySet x),
    (totientExceedIndicator q x a - scatteringExceedIndicator q x a)

/-- Regular-set contribution $T_2(x, a) := \sum_{1 \le q \le x,\ q \notin E(x)} (I - I_1)$. -/
noncomputable def regularDiffSum (x a : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∉ totientDiscrepancySet x),
    (totientExceedIndicator q x a - scatteringExceedIndicator q x a)

/-- Subset $E_1(x, a) := \{1 \le q \le x \mid q \notin E(x),\ I(q, x, a) = 1,\
I_1(q, x, a) = 0\}$. -/
noncomputable def regularDropSet (x a : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
    q ∉ totientDiscrepancySet x ∧
      totientExceedIndicator q x a = 1 ∧ scatteringExceedIndicator q x a = 0)

/-- Subset $E_2(x, a) := \{1 \le q \le x \mid q \notin E(x),\ I(q, x, a) = 0,\
I_1(q, x, a) = 1\}$. -/
noncomputable def regularRiseSet (x a : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
    q ∉ totientDiscrepancySet x ∧
      totientExceedIndicator q x a = 0 ∧ scatteringExceedIndicator q x a = 1)

private lemma tendsto_erdosKacStdScale_atTop :
    Tendsto erdosKacStdScale atTop atTop := by
  have hlog2 : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hrpow : Tendsto (fun y : ℝ ↦ y ^ ((3 : ℝ) / 2)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  exact (hrpow.comp hlog2).const_mul_atTop hpos

private lemma eventually_erdosKacStdScale_pos :
    ∀ᶠ x : ℝ in atTop, 0 < erdosKacStdScale x :=
  tendsto_erdosKacStdScale_atTop.eventually (eventually_gt_atTop (0 : ℝ))

private lemma mul_erdosKacStdScale_eq (b x : ℝ) :
    b * erdosKacStdScale x =
      (b / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2) := by
  dsimp only [erdosKacStdScale]
  ring

private lemma totientExceedSum_eq_card_of_pos {x a : ℝ} (hg : 0 < erdosKacStdScale x) :
    totientExceedSum x a =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
        (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2))).card : ℝ) := by
  rw [totientExceedSum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [totientExceedIndicator]
  have heq :
      (((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
          erdosKacStdScale x ≤ a) ↔
        ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)) := by
    rw [div_le_iff₀ hg, mul_erdosKacStdScale_eq, erdosKacMeanScale]
  by_cases h1 :
      ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
        erdosKacStdScale x ≤ a
  · simp only [h1, heq.mp h1, ↓reduceIte]
  · simp only [h1, mt heq.mpr h1, ↓reduceIte]

private lemma scatteringExceedSum_eq_card_of_pos {x a : ℝ} (hg : 0 < erdosKacStdScale x) :
    scatteringExceedSum x a =
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
        (ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2))).card : ℝ) := by
  rw [scatteringExceedSum, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [scatteringExceedIndicator]
  have heq :
      (((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
            erdosKacMeanScale x) / erdosKacStdScale x ≤ a) ↔
        ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)) := by
    rw [div_le_iff₀ hg, mul_erdosKacStdScale_eq, erdosKacMeanScale]
  by_cases h1 :
      ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
          erdosKacMeanScale x) / erdosKacStdScale x ≤ a
  · simp only [h1, heq.mp h1, ↓reduceIte]
  · simp only [h1, mt heq.mpr h1, ↓reduceIte]

/-- Asymptotic limit $S(x, a) / x \to \Phi(a)$. -/
theorem tendsto_totientExceedSum_div (a : ℝ) :
    Tendsto (fun x : ℝ ↦ totientExceedSum x a / x) atTop (𝓝 (stdNormalCdf a)) := by
  refine (prop_erdoskacphi a).congr' ?_
  filter_upwards [eventually_erdosKacStdScale_pos] with x hx
  rw [totientExceedSum_eq_card_of_pos hx]

/-- Decomposition $T(x, a) = T_1(x, a) + T_2(x, a)$. -/
theorem diffExceedSum_eq_add (x a : ℝ) :
    diffExceedSum x a = exceptionalDiffSum x a + regularDiffSum x a := by
  rw [diffExceedSum, totientExceedSum, scatteringExceedSum, ← Finset.sum_sub_distrib,
    exceptionalDiffSum, regularDiffSum]
  exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊)
    (· ∈ totientDiscrepancySet x) _).symm

/-- Case I bound: $|T_1(x, a)| \le |E(x)|$. -/
theorem abs_exceptionalDiffSum_le (x a : ℝ) :
    |exceptionalDiffSum x a| ≤ ((totientDiscrepancySet x).card : ℝ) := by
  rw [exceptionalDiffSum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ totientDiscrepancySet x),
      |totientExceedIndicator q x a - scatteringExceedIndicator q x a| ≤ (1 : ℝ) := by
    intro q _
    dsimp only [totientExceedIndicator, scatteringExceedIndicator]
    split_ifs <;> norm_num
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub :
      (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ totientDiscrepancySet x) ⊆ totientDiscrepancySet x :=
    fun _ h ↦ (Finset.mem_filter.mp h).2
  exact_mod_cast Finset.card_le_card hsub

/-- Case I: $T_1(x, a) / x \to 0$ as $x \to \infty$. -/
theorem tendsto_exceptionalDiffSum_div (a : ℝ) :
    Tendsto (fun x : ℝ ↦ exceptionalDiffSum x a / x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_card_totientDiscrepancySet_div
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (abs_exceptionalDiffSum_le x a) hx.le

private lemma abs_regularDiffSum_le (x a : ℝ) :
    |regularDiffSum x a| ≤
      ((regularDropSet x a).card : ℝ) + ((regularRiseSet x a).card : ℝ) := by
  rw [regularDiffSum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hsplit : ∀ q ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∉ totientDiscrepancySet x),
      |totientExceedIndicator q x a - scatteringExceedIndicator q x a| ≤
        (if q ∈ regularDropSet x a then (1 : ℝ) else 0) +
          (if q ∈ regularRiseSet x a then (1 : ℝ) else 0) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hnn1 : 0 ≤ if q ∈ regularDropSet x a then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ if q ∈ regularRiseSet x a then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    by_cases h1 : totientExceedIndicator q x a = 1
    · by_cases h2 : scatteringExceedIndicator q x a = 1
      · rw [h1, h2, sub_self, abs_zero]
        linarith
      · have h20 : scatteringExceedIndicator q x a = 0 := by
          dsimp only [scatteringExceedIndicator] at h2 ⊢
          split_ifs at h2 ⊢ <;> simp_all
        have hmem : q ∈ regularDropSet x a :=
          Finset.mem_filter.mpr ⟨hq.1, hq.2, h1, h20⟩
        have hdrop : (if q ∈ regularDropSet x a then (1 : ℝ) else 0) = 1 := by
          simp only [hmem, ↓reduceIte]
        rw [h1, h20, sub_zero, abs_one, hdrop]
        linarith
    · have h10 : totientExceedIndicator q x a = 0 := by
        dsimp only [totientExceedIndicator] at h1 ⊢
        split_ifs at h1 ⊢ <;> simp_all
      by_cases h2 : scatteringExceedIndicator q x a = 1
      · have hmem : q ∈ regularRiseSet x a :=
          Finset.mem_filter.mpr ⟨hq.1, hq.2, h10, h2⟩
        have hrise : (if q ∈ regularRiseSet x a then (1 : ℝ) else 0) = 1 := by
          simp only [hmem, ↓reduceIte]
        rw [h10, h2, zero_sub, abs_neg, abs_one, hrise]
        linarith
      · have h20 : scatteringExceedIndicator q x a = 0 := by
          dsimp only [scatteringExceedIndicator] at h2 ⊢
          split_ifs at h2 ⊢ <;> simp_all
        rw [h10, h20, sub_self, abs_zero]
        linarith
  refine le_trans (Finset.sum_le_sum hsplit) ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter (· ∉ totientDiscrepancySet x)).filter
        (· ∈ regularDropSet x a) ⊆ regularDropSet x a := fun _ h ↦ (Finset.mem_filter.mp h).2
    exact_mod_cast Finset.card_le_card hsub
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter (· ∉ totientDiscrepancySet x)).filter
        (· ∈ regularRiseSet x a) ⊆ regularRiseSet x a := fun _ h ↦ (Finset.mem_filter.mp h).2
    exact_mod_cast Finset.card_le_card hsub

private lemma mem_band_of_mem_regularDropSet {x a : ℝ} (hg : 0 < erdosKacStdScale x)
    {q : ℕ} (hq : q ∈ regularDropSet x a) :
    q ∈ Finset.Icc 1 ⌊x⌋₊ ∧
      a - 1 / erdosKacStdScale x <
        ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
          erdosKacStdScale x ∧
      ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
          erdosKacStdScale x ≤ a := by
  rw [regularDropSet, Finset.mem_filter] at hq
  rcases hq with ⟨hqIcc, hqE, hI, hI1⟩
  have hdiff : |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)| ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rw [Finset.mem_Icc] at hqIcc
    exact hqE (mem_totientDiscrepancySet_iff.mpr ⟨hqIcc.1, hqIcc.2, hgt⟩)
  have hI_le : ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x ≤ a := by
    dsimp only [totientExceedIndicator] at hI
    split_ifs at hI with h
    · exact h
    · norm_num at hI
  have hI1_gt : a < ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x := by
    by_contra hnot
    push Not at hnot
    dsimp only [scatteringExceedIndicator] at hI1
    split_ifs at hI1 with h
    · norm_num at hI1
    · exact h hnot
  have hle_sum : ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x ≤
      ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
        erdosKacStdScale x + 1 / erdosKacStdScale x := by
    rw [← add_div, div_le_div_iff_of_pos_right hg]
    linarith [(abs_le.mp hdiff).2]
  exact ⟨hqIcc, by linarith, hI_le⟩

private lemma mem_band_of_mem_regularRiseSet {x a : ℝ} (hg : 0 < erdosKacStdScale x)
    {q : ℕ} (hq : q ∈ regularRiseSet x a) :
    q ∈ Finset.Icc 1 ⌊x⌋₊ ∧
      a < ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
          erdosKacStdScale x ∧
      ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x) /
          erdosKacStdScale x ≤ a + 1 / erdosKacStdScale x := by
  rw [regularRiseSet, Finset.mem_filter] at hq
  rcases hq with ⟨hqIcc, hqE, hI, hI1⟩
  have hdiff : |(ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ)| ≤ 1 := by
    by_contra hgt
    push Not at hgt
    rw [Finset.mem_Icc] at hqIcc
    exact hqE (mem_totientDiscrepancySet_iff.mpr ⟨hqIcc.1, hqIcc.2, hgt⟩)
  have hI_gt : a < ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x := by
    by_contra hnot
    push Not at hnot
    dsimp only [totientExceedIndicator] at hI
    split_ifs at hI with h
    · norm_num at hI
    · exact h hnot
  have hI1_le : ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x ≤ a := by
    dsimp only [scatteringExceedIndicator] at hI1
    split_ifs at hI1 with h
    · exact h
    · norm_num at hI1
  have hle_sum : ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
      erdosKacMeanScale x) / erdosKacStdScale x - 1 / erdosKacStdScale x ≤
      ((ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
        erdosKacMeanScale x) / erdosKacStdScale x := by
    rw [← sub_div, div_le_div_iff_of_pos_right hg]
    linarith [(abs_le.mp hdiff).1]
  exact ⟨hqIcc, hI_gt, by linarith⟩

private lemma tendsto_totientCard_sub_mean_le_mul_std (b : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
        (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
          b * erdosKacStdScale x)).card : ℝ) / x)
      atTop (𝓝 (stdNormalCdf b)) := by
  refine (prop_erdoskacphi b).congr fun x ↦ ?_
  congr 3
  refine Finset.filter_congr fun q _ ↦ ?_
  rw [mul_erdosKacStdScale_eq, erdosKacMeanScale]

/-- Case II: $T_2(x, a) / x \to 0$ as $x \to \infty$. -/
theorem tendsto_regularDiffSum_div (a : ℝ) :
    Tendsto (fun x : ℝ ↦ regularDiffSum x a / x) atTop (𝓝 0) := by
  have hcont : Continuous stdNormalCdf := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [show stdNormalCdf = cdf (gaussianReal 0 1) from funext stdNormalCdf_eq_cdf_gaussian]
    exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := a)) (ε / 4) hε4
  let b₁ : ℝ := a - δ / 2
  let b₂ : ℝ := a + δ / 2
  have hb_gap : stdNormalCdf b₂ - stdNormalCdf b₁ < ε / 2 := by
    have h1 : |stdNormalCdf b₁ - stdNormalCdf a| < ε / 4 :=
      hδ (by rw [Real.dist_eq]; dsimp [b₁]; rw [show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; linarith)
    have h2 : |stdNormalCdf b₂ - stdNormalCdf a| < ε / 4 :=
      hδ (by rw [Real.dist_eq]; dsimp [b₂]; rw [show a + δ / 2 - a = δ / 2 by ring,
        abs_of_pos (half_pos hδ_pos)]; linarith)
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
  let bandCard : ℝ → ℕ := fun x ↦
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
        b₂ * erdosKacStdScale x)).card -
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
      (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
        b₁ * erdosKacStdScale x)).card
  have hband_lim : Tendsto (fun x : ℝ ↦ (bandCard x : ℝ) / x) atTop
      (𝓝 (stdNormalCdf b₂ - stdNormalCdf b₁)) := by
    have hlim2 := tendsto_totientCard_sub_mean_le_mul_std b₂
    have hlim1 := tendsto_totientCard_sub_mean_le_mul_std b₁
    refine (hlim2.sub hlim1).congr' ?_
    filter_upwards [eventually_erdosKacStdScale_pos] with x hx
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
          (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
            b₁ * erdosKacStdScale x) ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
          (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
            b₂ * erdosKacStdScale x) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, le_trans hq.2 ?_⟩
      exact mul_le_mul_of_nonneg_right (by dsimp [b₁, b₂]; linarith) hx.le
    dsimp only [bandCard]
    rw [Nat.cast_sub (Finset.card_le_card hsub), sub_div]
  have hinv_g : Tendsto (fun x : ℝ ↦ 1 / erdosKacStdScale x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_erdosKacStdScale_atTop
  have hsmall : ∀ᶠ x : ℝ in atTop, 1 / erdosKacStdScale x ≤ δ / 2 :=
    hinv_g.eventually (ge_mem_nhds (half_pos hδ_pos))
  have hgap_bound : ∀ᶠ x : ℝ in atTop, (bandCard x : ℝ) / x < ε / 2 :=
    hband_lim.eventually (gt_mem_nhds hb_gap)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_erdosKacStdScale_pos,
    hsmall, hgap_bound] with x hx0 hg hdg hband_lt
  let S_hi := (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
    (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
      b₂ * erdosKacStdScale x)
  let S_lo := (Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
    (ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) - erdosKacMeanScale x ≤
      b₁ * erdosKacStdScale x)
  have hdrop_sub : regularDropSet x a ⊆ S_hi \ S_lo := by
    intro q hq
    rcases mem_band_of_mem_regularDropSet hg hq with ⟨hqIcc, hlo, hhi⟩
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨hqIcc, ?_⟩, fun ⟨_, hbad⟩ ↦ ?_⟩
    · have h1 : ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
          erdosKacMeanScale x) / erdosKacStdScale x ≤ b₂ := by
        dsimp [b₂]; linarith
      exact (div_le_iff₀ hg).mp h1
    · have h1 : ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
          erdosKacMeanScale x) / erdosKacStdScale x ≤ b₁ := (div_le_iff₀ hg).mpr hbad
      dsimp [b₁] at h1
      linarith
  have hrise_sub : regularRiseSet x a ⊆ S_hi \ S_lo := by
    intro q hq
    rcases mem_band_of_mem_regularRiseSet hg hq with ⟨hqIcc, hlo, hhi⟩
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨hqIcc, ?_⟩, fun ⟨_, hbad⟩ ↦ ?_⟩
    · have h1 : ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
          erdosKacMeanScale x) / erdosKacStdScale x ≤ b₂ := by
        dsimp [b₂]; linarith
      exact (div_le_iff₀ hg).mp h1
    · have h1 : ((ArithmeticFunction.cardDistinctFactors (Nat.totient q) : ℝ) -
          erdosKacMeanScale x) / erdosKacStdScale x ≤ b₁ := (div_le_iff₀ hg).mpr hbad
      dsimp [b₁] at h1
      linarith
  have hlo_sub : S_lo ⊆ S_hi := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, le_trans hq.2 (mul_le_mul_of_nonneg_right (by dsimp [b₁, b₂]; linarith) hg.le)⟩
  have hsdiff_card : (S_hi \ S_lo).card = bandCard x := Finset.card_sdiff_of_subset hlo_sub
  have hle_sum : |regularDiffSum x a| ≤ 2 * (bandCard x : ℝ) := by
    have h1 : (regularDropSet x a).card ≤ bandCard x :=
      hsdiff_card ▸ Finset.card_le_card hdrop_sub
    have h2 : (regularRiseSet x a).card ≤ bandCard x :=
      hsdiff_card ▸ Finset.card_le_card hrise_sub
    have h1r : ((regularDropSet x a).card : ℝ) ≤ (bandCard x : ℝ) := by exact_mod_cast h1
    have h2r : ((regularRiseSet x a).card : ℝ) ≤ (bandCard x : ℝ) := by exact_mod_cast h2
    linarith [abs_regularDiffSum_le x a]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx0]
  have hdiv : |regularDiffSum x a| / x ≤ 2 * ((bandCard x : ℝ) / x) := by
    rw [div_le_iff₀ hx0]
    linarith [show 2 * ((bandCard x : ℝ) / x) * x = 2 * (bandCard x : ℝ) by field_simp [hx0.ne']]
  linarith

/-- Vanishing discrepancy $(S(x, a) - S_1(x, a)) / x \to 0$ as $x \to \infty$. -/
theorem tendsto_diffExceedSum_div (a : ℝ) :
    Tendsto (fun x : ℝ ↦ diffExceedSum x a / x) atTop (𝓝 0) := by
  have hsum := (tendsto_exceptionalDiffSum_div a).add (tendsto_regularDiffSum_div a)
  rw [add_zero] at hsum
  refine hsum.congr fun x ↦ ?_
  rw [diffExceedSum_eq_add, add_div]

/-! ### Main Result: Theorem 1.4 and Intended-Domain Non-Vacuity -/

/-- **Theorem 1.4 (`main`)**: Erdős–Kac type theorem for the number $n_q = (\varphi(q) + s_q) / 2$
of scattering geodesics with common sojourn time $2\log(q T_0)$ on the modular surface:
for every $a \in \mathbb{R}$,
$\lim_{x \to \infty} \frac{1}{x} |\{1 \le q \le x \mid \omega(n_q) - \frac{1}{2}(\log \log x)^2
\le \frac{a}{\sqrt{3}}(\log \log x)^{3/2}\}| = \Phi(a)$. -/
theorem theorem_main (a : ℝ) :
    Tendsto (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun q ↦
        (ArithmeticFunction.cardDistinctFactors (scatteringGeodesicCount q) : ℝ) -
            (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≤
          (a / Real.sqrt 3) * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2))).card : ℝ) / x)
      atTop (𝓝 (stdNormalCdf a)) := by
  have hS1_lim : Tendsto (fun x : ℝ ↦ scatteringExceedSum x a / x) atTop (𝓝 (stdNormalCdf a)) := by
    have hdiff := (tendsto_totientExceedSum_div a).sub (tendsto_diffExceedSum_div a)
    rw [sub_zero] at hdiff
    refine hdiff.congr fun x ↦ ?_
    rw [diffExceedSum, sub_div, sub_sub_cancel]
  refine hS1_lim.congr' ?_
  filter_upwards [eventually_erdosKacStdScale_pos] with x hx
  rw [scatteringExceedSum_eq_card_of_pos hx]

/-- Non-vacuity check on the intended modular-surface threshold $T_0 = 2 > 1$:
`theorem_scat` produces infinitely many nonempty disjoint scattering geodesic packets
$\mathcal{S}_q$ with $|\mathcal{S}_q| = n_q$ and sojourn time $2\log(2q)$. -/
theorem nonvacuity_scatteringGeodesics_two :
    ∃ 𝒮 : ℕ → Finset (Set ModularSurface),
      (∀ q : ℕ, 1 ≤ q → (𝒮 q : Set (Set ModularSurface)) ⊆ ScatteringGeodesicSet 2) ∧
      (∀ q : ℕ, 1 ≤ q → (𝒮 q).card = scatteringGeodesicCount q) ∧
      (∀ q : ℕ, 1 ≤ q → ∀ g : PSL(2, ℝ), modularGeodesicImage g ∈ 𝒮 q →
        sojournTime 2 g = 2 * Real.log ((q : ℝ) * 2)) := by
  obtain ⟨𝒮, h1, h2, h3, -, -⟩ := theorem_scat (T₀ := 2) (by norm_num)
  exact ⟨𝒮, h1, h2, h3⟩

/-- Concrete arithmetic non-vacuity witness at $q = 5$: $5 \in \mathcal{O}$, $s_5 = 2$,
$\varphi(5) = 4$, and $n_5 = 3$. -/
theorem nonvacuity_scatteringGeodesicCount_five :
    5 ∈ primesOneModFourSet ∧ negOneSqCount 5 = 2 ∧ scatteringGeodesicCount 5 = 3 := by
  refine ⟨?_, negOneSqCount_five, ?_⟩
  · exact (prime_mem_primesOneModFourSet_iff (by decide : Nat.Prime 5)).mpr (by decide)
  · decide

end Papers.arxiv_2506_07474
