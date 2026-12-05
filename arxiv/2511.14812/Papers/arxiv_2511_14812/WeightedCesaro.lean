module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/

public import Papers.arxiv_2511_14812.SmallSampleAndBenchmarks
public import TauCeti.Probability.DeFinetti.Theorem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Exchangeability.ConditionallyIID.StrongLaw
import TauCeti.Probability.StrongLaw

/-!
# Weighted Cesàro Asymptotic Equivalence, Cobb-Douglas Losses, and Exchangeability

This module formalizes under standard Lean axioms the uniform power-difference inequalities,
general share-weighted Cesàro convergence, Cobb-Douglas and standard exponentiated difference loss
equivalences, multi-realization ratio and ranking equivalence, exchangeable de Finetti strong-law
convergence, and stochastic benchmark instantiations for Charles D. Coleman, *The Asymptotic
Equivalence of Level-Based and Share-Based Loss Functions* (`arXiv:2511.14812v1`).
Standing-assumption counterexamples appear in
`Papers.arxiv_2511_14812.CesaroCounterexamples`.

## Main declarations

* Uniform power-difference inequalities (`p > 0`):
  `abs_rpow_sub_rpow_le_of_le_one`, `abs_rpow_sub_rpow_le_of_one_lt`,
  `abs_sub_rpow_le_two_rpow_mul_add`, `exists_abs_rpow_sub_rpow_mul_le`.
* Key difference and share-weighted Cesàro convergence:
  `ae_tendsto_cesaro_rpow_diff_zero`, `ae_tendsto_share_xWeighted_cesaro`,
  `ae_tendsto_share_yWeighted_cesaro`,
  `CesaroRegularityAssumptions.ae_tendsto_share_xWeighted_cesaro`,
  `CesaroRegularityAssumptions.ae_tendsto_share_xWeighted_cesaro_of_pos`.
* Cobb-Douglas master theorem, standard loss families, and two-realization ratio equivalence:
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY`,
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasX`,
  `isScaledLossAsymptoticallyEquivalentWith_absDiff`,
  `ae_tendsto_meanAbsDiff_sub_totalShareAbsError`,
  `ae_tendsto_meanAbsDiff_sub_indexOfDissimilarity`,
  `isScaledLossAsymptoticallyEquivalentWith_sqDiff`,
  `isLossAsymptoticallyEquivalentWith_ape`,
  `isLossRatioAsymptoticallyEquivalentWith_ape`,
  `isScaledLossAsymptoticallyEquivalentWith_websterChiSq`,
  `ae_tendsto_meanWebsterChiSq_sub_pearsonChiSqDivergence`,
  `isScaledLossAsymptoticallyEquivalentWith_huntingtonHill`,
  `ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio`,
  `ae_eventually_meanShareLoss_lt_of_levelLoss`.
* Exchangeability via de Finetti and stochastic benchmark instantiations:
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_of_exchangeable`,
  `ae_tendsto_share_xWeighted_cesaro_of_exchangeable`,
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark`,
  `ae_tendsto_meanLevelLoss_ape_benchmark`,
  `isLossRatioAsymptoticallyEquivalentWith_ape_benchmark`,
  `ae_tendsto_shareLoss_ratio_and_ranking_benchmark`,
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_mixtureBenchmark`,
  `ae_tendsto_meanAbsDiff_sub_indexOfDissimilarity_mixtureBenchmark`,
  `isLossAsymptoticallyEquivalentWith_ape_mixtureBenchmark`,
  `isLossRatioAsymptoticallyEquivalentWith_ape_mixtureBenchmark`.

## Source correspondence

* Section `wedlf`, Subsection 3.1 (`thm:cesaro_mean_ratio_full`, `eq:keydiff`,
  `cor:asymptotic_equivalence`, `rem:explicit_contants`, `rem:exchangeability`,
  `arXiv:2511.14812v1`, Section 3): `abs_rpow_sub_rpow_le_of_le_one`,
  `abs_rpow_sub_rpow_le_of_one_lt`, `exists_abs_rpow_sub_rpow_mul_le`,
  `ae_tendsto_cesaro_rpow_diff_zero`, `ae_tendsto_share_xWeighted_cesaro`,
  `ae_tendsto_share_yWeighted_cesaro`,
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY`,
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasX`,
  `isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_of_exchangeable`,
  `ae_tendsto_share_xWeighted_cesaro_of_exchangeable`.
* Section `aeexamples` (`ID` and Cobb-Douglas / Pearson $\chi^2$ examples, `arXiv:2511.14812v1`,
  Section 4) and multi-realization ratio comparisons (Abstract, Section 1, Section 6):
  `ae_tendsto_meanAbsDiff_sub_totalShareAbsError`,
  `ae_tendsto_meanAbsDiff_sub_indexOfDissimilarity`,
  `ae_tendsto_meanWebsterChiSq_sub_pearsonChiSqDivergence`,
  `ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio`,
  `ae_eventually_meanShareLoss_lt_of_levelLoss`,
  `ae_tendsto_shareLoss_ratio_and_ranking_benchmark`.

## Formalization Notes

1. **Scaling factor $n^{p+q}$, weight evaluation, and equal-means requirement in
   `thm:cesaro_mean_ratio_full` and `cor:asymptotic_equivalence`
   (`Asymptotic_Equivalence.tex:219–366`, `arXiv:2511.14812v1`)**:
   * In Step 1 (`Asymptotic_Equivalence.tex:251–263`), rewriting $S_{xn}^{-p}$ as $(S_{xn}/n)^{-p}$
     omits the factor $n^{-p}$ and shifts $w(X_i)$ to $w(x_i)$. Thus general weights require
     scaling by $n^p$ against $\frac{1}{n} \sum_{i=1}^n |X_i - Y_i|^p w(x_i)$
     (`ae_tendsto_share_xWeighted_cesaro`), and homogeneous Cobb-Douglas weights $w(y) = y^q$
     require scaling exponent $r = p + q$ (`isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY`).
   * In Step 3 (`Asymptotic_Equivalence.tex:323`), $|D_n^{(G)}| = O(|c_n - 1|^{\min(p,1)})$
     vanishes only when $\mu_x = \mu_y$; when $\mu_x \ne \mu_y$, `ass:cesaro_conditions` does not
     imply asymptotic equivalence. Counterexamples appear in `CesaroCounterexamples`.
2. **Cobb-Douglas scale exponent in `rem:explicit_contants`(6)
   (`Asymptotic_Equivalence.tex:410–415`, `arXiv:2511.14812v1`)**:
   For $L(X, Y) = |X - Y|^p Y^q$, the sharp scale constant is $K = \mu_y^{p+q}$, which agrees with
   the stated $K = \mu_y$ only when $p + q = 1$ (counterexample at $p = 3, q = -1$ in
   `CesaroCounterexamples`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

/-! ### Uniform Power-Difference Inequalities (`p > 0`) -/

section PowerDifferenceInequalities

private lemma add_rpow_le_rpow_add {p t d : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) (hd : 0 ≤ d) : (t + d) ^ p ≤ t ^ p + d ^ p := by
  by_cases h0 : t + d = 0
  · have ht0 : t = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [ht0, hd0, Real.zero_rpow hp0.ne']
  · have hpos : 0 < t + d := lt_of_le_of_ne (add_nonneg ht hd) (Ne.symm h0)
    have hpos_p : 0 < (t + d) ^ p := Real.rpow_pos_of_pos hpos p
    have hle_rpow : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ p := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hupos
      · exact Real.rpow_nonneg le_rfl p
      · simpa using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hp1
    have hu : t / (t + d) ≤ (t / (t + d)) ^ p :=
      hle_rpow _ (div_nonneg ht hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hv : d / (t + d) ≤ (d / (t + d)) ^ p :=
      hle_rpow _ (div_nonneg hd hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hsum1 : (1 : ℝ) ≤ (t ^ p + d ^ p) / (t + d) ^ p := by
      calc
        (1 : ℝ) = t / (t + d) + d / (t + d) := by field_simp [hpos.ne']
        _ ≤ (t / (t + d)) ^ p + (d / (t + d)) ^ p := add_le_add hu hv
        _ = (t ^ p + d ^ p) / (t + d) ^ p := by
          rw [Real.div_rpow ht hpos.le p, Real.div_rpow hd hpos.le p, add_div]
    exact (one_le_div hpos_p).mp hsum1

/-- Subadditivity / $p$-Hölder power-difference bound for $0 < p \le 1$:
$\big||a|^p - |b|^p\big| \le |a - b|^p$. -/
theorem abs_rpow_sub_rpow_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ |a - b| ^ p := by
  have hone : ∀ u v : ℝ, |u| ^ p - |v| ^ p ≤ |u - v| ^ p := fun u v ↦ by
    have htri : |u| ≤ |v| + |u - v| := by
      simpa [add_sub_cancel] using abs_add_le v (u - v)
    have hmon : |u| ^ p ≤ (|v| + |u - v|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg u) htri hp0.le
    linarith [add_rpow_le_rpow_add hp0 hp1 (abs_nonneg v) (abs_nonneg (u - v))]
  rw [abs_sub_le_iff]
  exact ⟨hone a b, by simpa [abs_sub_comm] using hone b a⟩

private lemma rpow_sub_rpow_le_of_nonneg {p x y : ℝ} (hp1 : 1 < p)
    (hx : 0 ≤ x) (hxy : x ≤ y) : y ^ p - x ^ p ≤ p * y ^ (p - 1) * (y - x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow (by linarith : p ≠ 0), sub_zero, sub_zero]
    rcases eq_or_lt_of_le hxy with rfl | hy_pos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hy_eq : y ^ (p - 1) * y = y ^ p := by
        simpa [sub_add_cancel] using (Real.rpow_add hy_pos (p - 1) 1).symm
      rw [mul_assoc, hy_eq]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hy_pos.le p) hp1.le
  · have hderiv : ∀ t ∈ Set.Icc x y, HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hx_pos ht.1).ne')
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Set.Icc x y) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment (C := p * y ^ (p - 1)) hcont
      (fun t ht ↦ (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le hx_pos ht.1
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos ht_pos _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht_pos.le ht.2.le (by linarith)) (by linarith))
      y ⟨hxy, le_rfl⟩
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hseg)

/-- Mean-value power-difference bound for $1 < p$:
$\big||a|^p - |b|^p\big| \le p (\max(|a|, |b|))^{p - 1} |a - b|$. -/
theorem abs_rpow_sub_rpow_le_of_one_lt {p : ℝ} (hp1 : 1 < p) (a b : ℝ) :
    |(|a| ^ p - |b| ^ p)| ≤ p * (max |a| |b|) ^ (p - 1) * |a - b| := by
  rcases le_total |a| |b| with hab | hba
  · have hrp : |a| ^ p ≤ |b| ^ p := Real.rpow_le_rpow (abs_nonneg a) hab (by linarith)
    rw [abs_sub_comm (|a| ^ p), abs_of_nonneg (sub_nonneg.mpr hrp), max_eq_right hab]
    have hdiff : |b| - |a| ≤ |a - b| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub b a
    exact (rpow_sub_rpow_le_of_nonneg hp1 (abs_nonneg a) hab).trans
      (mul_le_mul_of_nonneg_left hdiff
        (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg b) _)))
  · have hrp : |b| ^ p ≤ |a| ^ p := Real.rpow_le_rpow (abs_nonneg b) hba (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hrp), max_eq_left hba]
    exact (rpow_sub_rpow_le_of_nonneg hp1 (abs_nonneg b) hba).trans
      (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub a b)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg a) _)))

/-- Elementary upper bound $|u - v|^p \le 2^p (|u|^p + |v|^p)$ for every $p > 0$. -/
theorem abs_sub_rpow_le_two_rpow_mul_add {p : ℝ} (hp : 0 < p) (u v : ℝ) :
    |u - v| ^ p ≤ (2 : ℝ) ^ p * (|u| ^ p + |v| ^ p) := by
  let m : ℝ := max |u| |v|
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg u)
  have hsub : |u - v| ≤ 2 * m := by
    have hu : |u| ≤ m := le_max_left _ _
    have hv : |v| ≤ m := le_max_right _ _
    linarith [abs_sub u v]
  have hmp : m ^ p ≤ |u| ^ p + |v| ^ p := by
    rcases max_cases |u| |v| with ⟨heq, _⟩ | ⟨heq, _⟩
    · simp only [m, heq, le_add_iff_nonneg_right, Real.rpow_nonneg (abs_nonneg v)]
    · simp only [m, heq, le_add_iff_nonneg_left, Real.rpow_nonneg (abs_nonneg u)]
  calc
    |u - v| ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow (abs_nonneg _) hsub hp.le
    _ = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow (by positivity) hm0
    _ ≤ (2 : ℝ) ^ p * (|u| ^ p + |v| ^ p) :=
      mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by positivity) p)

/-- Unified power-difference inequality for all $p > 0$: there exists $C_p > 0$ such that
whenever $|c - 1| \le 1$,
$\big||u - v|^p - |u - c v|^p\big| \le C_p |c - 1|^{\min(p, 1)} (|u|^p + |v|^p)$. -/
theorem exists_abs_rpow_sub_rpow_mul_le {p : ℝ} (hp : 0 < p) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {c : ℝ}, |c - 1| ≤ 1 → ∀ u v : ℝ,
      |(|u - v| ^ p - |u - c * v| ^ p)| ≤
        C_p * |c - 1| ^ min p 1 * (|u| ^ p + |v| ^ p) := by
  rcases le_or_gt p 1 with hp1 | hp1
  · refine ⟨1, zero_lt_one, fun {c} _ u v ↦ ?_⟩
    rw [min_eq_left hp1, one_mul]
    calc
      |(|u - v| ^ p - |u - c * v| ^ p)|
        ≤ |(u - v) - (u - c * v)| ^ p := abs_rpow_sub_rpow_le_of_le_one hp hp1 _ _
      _ = |c - 1| ^ p * |v| ^ p := by
        rw [show (u - v) - (u - c * v) = (c - 1) * v by ring, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      _ ≤ |c - 1| ^ p * (|u| ^ p + |v| ^ p) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg u) p))
          (Real.rpow_nonneg (abs_nonneg _) p)
  · refine ⟨p * (3 : ℝ) ^ (p - 1), by positivity, fun {c} hc u v ↦ ?_⟩
    rw [min_eq_right hp1.le, Real.rpow_one]
    let m : ℝ := max |u| |v|
    have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg u)
    have hu_le : |u| ≤ m := le_max_left _ _
    have hv_le : |v| ≤ m := le_max_right _ _
    have hc_le : |c| ≤ 2 := by
      have htri : |c| ≤ |c - 1| + 1 := by simpa using abs_add_le (c - 1) 1
      linarith
    have hmax_le : max |u - v| |u - c * v| ≤ 3 * m := by
      refine max_le ?_ ?_
      · linarith [abs_sub u v]
      · have hcv : |c * v| ≤ 2 * m := by
          rw [abs_mul]
          exact mul_le_mul hc_le hv_le (abs_nonneg v) (by positivity)
        linarith [abs_sub u (c * v)]
    have hrpow_max : (max |u - v| |u - c * v|) ^ (p - 1) ≤ (3 : ℝ) ^ (p - 1) * m ^ (p - 1) :=
      (Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) hmax_le (by linarith)).trans_eq
        (Real.mul_rpow (by positivity) hm0)
    have hm_pow : m ^ (p - 1) * m = m ^ p := by
      rcases eq_or_lt_of_le hm0 with h0 | hm_pos
      · rw [← h0, mul_zero, Real.zero_rpow hp.ne']
      · simpa [sub_add_cancel] using (Real.rpow_add hm_pos (p - 1) 1).symm
    have hmp_le : m ^ p ≤ |u| ^ p + |v| ^ p := by
      rcases max_cases |u| |v| with ⟨heq, _⟩ | ⟨heq, _⟩
      · simp only [m, heq, le_add_iff_nonneg_right, Real.rpow_nonneg (abs_nonneg v)]
      · simp only [m, heq, le_add_iff_nonneg_left, Real.rpow_nonneg (abs_nonneg u)]
    calc
      |(|u - v| ^ p - |u - c * v| ^ p)|
        ≤ p * (max |u - v| |u - c * v|) ^ (p - 1) * |(u - v) - (u - c * v)| :=
          abs_rpow_sub_rpow_le_of_one_lt hp1 _ _
      _ = p * (max |u - v| |u - c * v|) ^ (p - 1) * (|c - 1| * |v|) := by
        rw [show (u - v) - (u - c * v) = (c - 1) * v by ring, abs_mul]
      _ ≤ p * ((3 : ℝ) ^ (p - 1) * m ^ (p - 1)) * (|c - 1| * m) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hrpow_max hp.le)
          (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = p * (3 : ℝ) ^ (p - 1) * |c - 1| * m ^ p := by
        rw [← hm_pow]; ring
      _ ≤ p * (3 : ℝ) ^ (p - 1) * |c - 1| * (|u| ^ p + |v| ^ p) :=
        mul_le_mul_of_nonneg_left hmp_le (by positivity)

end PowerDifferenceInequalities

/-! ### Key Difference and Share-Weighted Cesàro Convergence -/

section ShareWeightedCesaro
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Almost sure vanishing of the general weighted Cesàro power difference
$\frac{1}{n} \sum_{i=0}^{n-1} W_{n,i} (|X_i - Y_i|^p - |X_i - c_n Y_i|^p)$ whenever $c_n \to 1$
and $\frac{1}{n} \sum_{i=0}^{n-1} |W_{n,i}| (|X_i|^p + |Y_i|^p)$ is eventually bounded almost
surely. -/
theorem ae_tendsto_cesaro_rpow_diff_zero {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (W : ℕ → ℕ → Ω → ℝ)
    (hc : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sumRatio X Y n ω) atTop (𝓝 1))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |W n i ω| * (|X i ω| ^ p + |Y i ω| ^ p) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      W n i ω * (|X i ω - Y i ω| ^ p - |X i ω - sumRatio X Y n ω * Y i ω| ^ p))
      atTop (𝓝 0) := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := exists_abs_rpow_sub_rpow_mul_le hp
  have hmin_pos : 0 < min p 1 := lt_min hp zero_lt_one
  filter_upwards [hc, hbdd] with ω hcω ⟨M, _, hMω⟩
  have hc_abs : Tendsto (fun n ↦ |sumRatio X Y n ω - 1|) atTop (𝓝 0) := by
    simpa using (hcω.sub_const 1).abs
  have hc_rpow : Tendsto (fun n ↦ |sumRatio X Y n ω - 1| ^ min p 1) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hmin_pos.ne'] using hc_abs.rpow_const (Or.inr hmin_pos.le)
  have hmaj : Tendsto (fun n ↦ C_p * |sumRatio X Y n ω - 1| ^ min p 1 * M) atTop (𝓝 0) := by
    simpa using (hc_rpow.const_mul C_p).mul_const M
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [((tendsto_order.mp hc_abs).2 1 zero_lt_one).mono fun _ h ↦ h.le, hMω]
    with n hc_le1 hMn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hsum_le : |∑ i ∈ Finset.range n,
      W n i ω * (|X i ω - Y i ω| ^ p - |X i ω - sumRatio X Y n ω * Y i ω| ^ p)| ≤
      C_p * |sumRatio X Y n ω - 1| ^ min p 1 *
        ∑ i ∈ Finset.range n, |W n i ω| * (|X i ω| ^ p + |Y i ω| ^ p) := by
    calc
      |∑ i ∈ Finset.range n,
          W n i ω * (|X i ω - Y i ω| ^ p - |X i ω - sumRatio X Y n ω * Y i ω| ^ p)|
        ≤ ∑ i ∈ Finset.range n,
            |W n i ω| * |(|X i ω - Y i ω| ^ p - |X i ω - sumRatio X Y n ω * Y i ω| ^ p)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ i ∈ Finset.range n,
            |W n i ω| * (C_p * |sumRatio X Y n ω - 1| ^ min p 1 *
              (|X i ω| ^ p + |Y i ω| ^ p)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hCp hc_le1 _ _) (abs_nonneg _)
      _ = C_p * |sumRatio X Y n ω - 1| ^ min p 1 *
            ∑ i ∈ Finset.range n, |W n i ω| * (|X i ω| ^ p + |Y i ω| ^ p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc
    (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
        W n i ω * (|X i ω - Y i ω| ^ p - |X i ω - sumRatio X Y n ω * Y i ω| ^ p)|
      ≤ (n : ℝ)⁻¹ * (C_p * |sumRatio X Y n ω - 1| ^ min p 1 *
          ∑ i ∈ Finset.range n, |W n i ω| * (|X i ω| ^ p + |Y i ω| ^ p)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = C_p * |sumRatio X Y n ω - 1| ^ min p 1 *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |W n i ω| * (|X i ω| ^ p + |Y i ω| ^ p)) := by ring
    _ ≤ C_p * |sumRatio X Y n ω - 1| ^ min p 1 * M :=
      mul_le_mul_of_nonneg_left hMn (by positivity)

private lemma tendsto_sub_const_mul_of_tendsto_sub_seq_mul {A S B : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hS : Tendsto S atTop (𝓝 L))
    (hA_bdd : ∃ C > 0, ∀ᶠ n : ℕ in atTop, |A n| ≤ C)
    (hdiff : Tendsto (fun n ↦ A n - S n * B n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ A n - L * B n) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hAC⟩ := hA_bdd
  have hS_low : ∀ᶠ n : ℕ in atTop, L / 2 ≤ S n :=
    ((tendsto_order.mp hS).1 (L / 2) (half_lt_self hL)).mono fun _ h ↦ h.le
  have hdiff_le1 : ∀ᶠ n : ℕ in atTop, |A n - S n * B n| ≤ 1 :=
    ((tendsto_order.mp (by simpa using hdiff.abs)).2 1 zero_lt_one).mono fun _ h ↦ h.le
  let K_B : ℝ := (C + 1) / (L / 2)
  have hB_bdd : ∀ᶠ n : ℕ in atTop, |B n| ≤ K_B := by
    filter_upwards [hAC, hS_low, hdiff_le1] with n hAn hSn hdn
    have hSn_pos : 0 < S n := lt_of_lt_of_le (half_pos hL) hSn
    have hSB : |S n * B n| ≤ C + 1 := by
      have htri : |S n * B n| ≤ |A n| + |A n - S n * B n| := by
        simpa [sub_sub_cancel] using abs_sub (A n) (A n - S n * B n)
      linarith
    rw [abs_mul, abs_of_pos hSn_pos] at hSB
    exact (le_div_iff₀' hSn_pos).mpr hSB |>.trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos hL) hSn)
  have hrem : Tendsto (fun n ↦ (S n - L) * B n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((hS.sub_const L).abs).mul_const K_B)
    filter_upwards [hB_bdd] with n hBn
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hBn (abs_nonneg _)
  simpa using (hdiff.add hrem).congr fun n ↦ by ring

/-- Repaired $X$-share-weighted Cesàro asymptotic equivalence: when $S_{xn} / n \to \mu_0 > 0$ and
$S_{yn} / n \to \mu_0 > 0$ almost surely and the $X$-share-weighted $p$th moment average is
eventually bounded,
$\frac{1}{n} \sum_{i=0}^{n-1} |X_i - Y_i|^p w(x_i) - \mu_0^p (n^p \bar{\ell}_n) \to 0$ a.s. -/
theorem ae_tendsto_share_xWeighted_cesaro {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p μ₀ : ℝ}
    (hp : 0 < p) (hμ₀ : 0 < μ₀) (w : ℝ → ℝ)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |w (share X n i ω)| * (|X i ω| ^ p + |Y i ω| ^ p) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share X n i ω)) -
        μ₀ ^ p * ((n : ℝ) ^ p * meanShareLoss (xWeightedLoss p w) X Y n ω))
      atTop (𝓝 0) := by
  have hc1 : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sumRatio X Y n ω) atTop (𝓝 1) := by
    filter_upwards [hmeans] with ω ⟨hx, hy⟩
    simpa [div_self hμ₀.ne'] using tendsto_sumRatio_of_tendsto_means hx hy hμ₀.ne'
  have hkey := ae_tendsto_cesaro_rpow_diff_zero hp (fun n i ω ↦ w (share X n i ω)) hc1 hbdd
  filter_upwards [hmeans, hbdd, hkey] with ω ⟨hx, hy⟩ ⟨M, hM_pos, hMω⟩ hkeyω
  let A : ℕ → ℝ := fun n ↦
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share X n i ω)
  let S : ℕ → ℝ := fun n ↦ (partialSum X n ω / (n : ℝ)) ^ p
  let B : ℕ → ℝ := fun n ↦ (n : ℝ) ^ p * meanShareLoss (xWeightedLoss p w) X Y n ω
  refine tendsto_sub_const_mul_of_tendsto_sub_seq_mul (Real.rpow_pos_of_pos hμ₀ p)
    (hx.rpow_const (Or.inl hμ₀.ne')) ⟨(2 : ℝ) ^ p * M, by positivity, ?_⟩ (hkeyω.congr' ?_)
  · filter_upwards [hMω] with n hMn
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share X n i ω)|
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 : ℝ) ^ p * (|X i ω| ^ p + |Y i ω| ^ p) * |w (share X n i ω)| := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact mul_le_mul_of_nonneg_right
            (abs_sub_rpow_le_two_rpow_mul_add hp _ _) (abs_nonneg _)
      _ = (2 : ℝ) ^ p *
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              |w (share X n i ω)| * (|X i ω| ^ p + |Y i ω| ^ p)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 : ℝ) ^ p * M := mul_le_mul_of_nonneg_left hMn (by positivity)
  · filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hx).1 0 hμ₀,
        (tendsto_order.mp hy).1 0 hμ₀] with n hn hx_pos hy_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSX : 0 < partialSum X n ω := (div_pos_iff_of_pos_right hn_pos).mp hx_pos
    have hSY : 0 < partialSum Y n ω := (div_pos_iff_of_pos_right hn_pos).mp hy_pos
    have hSX_p : (partialSum X n ω) ^ p ≠ 0 := (Real.rpow_pos_of_pos hSX p).ne'
    have hn_p : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    have hSB : S n * B n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |X i ω - sumRatio X Y n ω * Y i ω| ^ p * w (share X n i ω) := by
      simp only [S, B, meanShareLoss_def, totalShareLoss_def, xWeightedLoss_def]
      rw [Real.div_rpow hSX.le hn_pos.le p, ← mul_assoc, div_mul_cancel₀ _ hn_p,
        Finset.sum_congr rfl fun i _ ↦ by rw [share_sub_rpow_eq hp hSX hSY],
        ← mul_assoc, mul_comm ((partialSum X n ω) ^ p), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hSX_p]
    rw [hSB, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetric $Y$-share-weighted Cesàro asymptotic equivalence when $S_{xn} / n \to \mu_0 > 0$ and
$S_{yn} / n \to \mu_0 > 0$ almost surely. -/
theorem ae_tendsto_share_yWeighted_cesaro {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p μ₀ : ℝ}
    (hp : 0 < p) (hμ₀ : 0 < μ₀) (w : ℝ → ℝ)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |w (share Y n i ω)| * (|X i ω| ^ p + |Y i ω| ^ p) ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share Y n i ω)) -
        μ₀ ^ p * ((n : ℝ) ^ p * meanShareLoss (yWeightedLoss p w) X Y n ω))
      atTop (𝓝 0) := by
  have hmeans' : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) :=
    hmeans.mono fun _ h ↦ h.symm
  have hbdd' : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |w (share Y n i ω)| * (|Y i ω| ^ p + |X i ω| ^ p) ≤ M := by
    filter_upwards [hbdd] with ω ⟨M, hM, hMω⟩
    exact ⟨M, hM, hMω.mono fun n hn ↦ by simpa [add_comm] using hn⟩
  filter_upwards [ae_tendsto_share_xWeighted_cesaro hp hμ₀ w hmeans' hbdd'] with ω hω
  refine hω.congr fun n ↦ ?_
  simp only [meanShareLoss_def, totalShareLoss_def, xWeightedLoss_def, yWeightedLoss_def]
  simp_rw [abs_sub_comm (Y _ ω) (X _ ω), abs_sub_comm (share Y n _ ω) (share X n _ ω)]

/-- Direct corollary of `CesaroRegularityAssumptions` when $\mu_x = \mu_y = \mu_0$ and $0 \le w(0)$
(matching the standing nonnegativity of $w$ on $[0, 1]$). -/
theorem CesaroRegularityAssumptions.ae_tendsto_share_xWeighted_cesaro
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p : ℝ} {w : ℝ → ℝ} {μ₀ wbarX wbarY : ℝ} {ε : ℕ → ℝ}
    (h : CesaroRegularityAssumptions μ X Y p w μ₀ μ₀ wbarX wbarY ε) (hw0 : 0 ≤ w 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share X n i ω)) -
        μ₀ ^ p * ((n : ℝ) ^ p * meanShareLoss (xWeightedLoss p w) X Y n ω))
      atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hM_ae⟩ := h.cesaro_bdd
  refine Papers.arxiv_2511_14812.ae_tendsto_share_xWeighted_cesaro
    h.pos_p h.pos_means.1 w h.stable_means ?_
  filter_upwards [ae_all_iff.mpr h.nonneg, h.ae_eventually_partialSum_pos, hM_ae]
    with ω hnn hSpos ⟨_, hMn, _⟩
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hSpos, hMn] with n ⟨hSX, _⟩ hMn'
  have hw_nn : ∀ i ∈ Finset.range n, 0 ≤ w (share X n i ω) := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    rcases eq_or_lt_of_le (hnn i).1 with h0 | hpos
    · rw [share_def, ← h0, zero_div]; exact hw0
    · exact (h.weight_pos_Ioc _ (share_mem_Ioc hi' (fun j _ ↦ (hnn j).1) hpos)).le
  refine le_trans ?_ hMn'
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [abs_of_nonneg (hw_nn i hi)]

/-- Direct corollary of `CesaroRegularityAssumptions` when $\mu_x = \mu_y = \mu_0$ and the realized
levels $X_i$ are strictly positive almost everywhere (avoiding evaluation of $w$ at $0$). -/
theorem CesaroRegularityAssumptions.ae_tendsto_share_xWeighted_cesaro_of_pos
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p : ℝ} {w : ℝ → ℝ} {μ₀ wbarX wbarY : ℝ} {ε : ℕ → ℝ}
    (h : CesaroRegularityAssumptions μ X Y p w μ₀ μ₀ wbarX wbarY ε)
    (hXpos : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 < X i ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share X n i ω)) -
        μ₀ ^ p * ((n : ℝ) ^ p * meanShareLoss (xWeightedLoss p w) X Y n ω))
      atTop (𝓝 0) := by
  obtain ⟨M, hM_pos, hM_ae⟩ := h.cesaro_bdd
  refine Papers.arxiv_2511_14812.ae_tendsto_share_xWeighted_cesaro
    h.pos_p h.pos_means.1 w h.stable_means ?_
  filter_upwards [ae_all_iff.mpr hXpos, hM_ae] with ω hpos ⟨_, hMn, _⟩
  refine ⟨M, hM_pos, hMn.mono fun n hMn' ↦ ?_⟩
  refine le_trans ?_ hMn'
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hi' := Finset.mem_range.mp hi
  rw [abs_of_pos (h.weight_pos_Ioc _
    (share_mem_Ioc hi' (fun j _ ↦ (hpos j).le) (hpos i)))]

end ShareWeightedCesaro

/-! ### Cobb-Douglas Master Theorem, Standard Losses, and Multi-Realization Ratio Equivalence -/

section CobbDouglasAndStandardLosses
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Cobb-Douglas Master Asymptotic Equivalence Theorem** ($Y$-weighted): for $p > 0$, any
$q \in \mathbb{R}$, and $\mu_0 > 0$, when $0 \le X_i$ and $0 < Y_i$ almost everywhere,
$S_{xn} / n \to \mu_0$ and $S_{yn} / n \to \mu_0$ almost surely, and
$\frac{1}{n} \sum_{i=0}^{n-1} Y_i^q (|X_i|^p + |Y_i|^p)$ is eventually bounded almost surely,
`cobbDouglasYLoss p q` satisfies scaled asymptotic equivalence with exponent $p + q$ and constant
$K = \mu_0^{p + q}$. -/
theorem isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p q μ₀ : ℝ}
    (hp : 0 < p) (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 < Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω) ^ q * (|X i ω| ^ p + |Y i ω| ^ p) ≤ M) :
    IsScaledLossAsymptoticallyEquivalentWith μ (p + q) (cobbDouglasYLoss p q) X Y
      (μ₀ ^ (p + q)) := by
  rw [isScaledLossAsymptoticallyEquivalentWith_def]
  refine ⟨Real.rpow_pos_of_pos hμ₀ (p + q), ?_⟩
  have hc1 : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sumRatio Y X n ω) atTop (𝓝 1) := by
    filter_upwards [hmeans] with ω ⟨hx, hy⟩
    simpa [div_self hμ₀.ne'] using tendsto_sumRatio_of_tendsto_means hy hx hμ₀.ne'
  have hbdd_abs : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |(Y i ω) ^ q| * (|Y i ω| ^ p + |X i ω| ^ p) ≤ M := by
    filter_upwards [ae_all_iff.mpr hXY, hbdd] with ω hpos ⟨M, hM, hMω⟩
    refine ⟨M, hM, hMω.mono fun n hn ↦ ?_⟩
    refine le_trans ?_ hn
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [abs_of_pos (Real.rpow_pos_of_pos (hpos i).2 q), add_comm]
  have hkey := ae_tendsto_cesaro_rpow_diff_zero hp (fun _ i ω ↦ (Y i ω) ^ q) hc1 hbdd_abs
  filter_upwards [ae_all_iff.mpr hXY, hmeans, hbdd, hkey]
    with ω hpos ⟨hx, hy⟩ ⟨M, hM_pos, hMω⟩ hkeyω
  let A : ℕ → ℝ := fun n ↦ meanLevelLoss (cobbDouglasYLoss p q) X Y n ω
  let S : ℕ → ℝ := fun n ↦ (partialSum Y n ω / (n : ℝ)) ^ (p + q)
  let B : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (p + q) * meanShareLoss (cobbDouglasYLoss p q) X Y n ω
  refine tendsto_sub_const_mul_of_tendsto_sub_seq_mul (Real.rpow_pos_of_pos hμ₀ (p + q))
    (hy.rpow_const (Or.inl hμ₀.ne')) ⟨(2 : ℝ) ^ p * M, by positivity, ?_⟩ (hkeyω.congr' ?_)
  · filter_upwards [hMω] with n hMn
    have hA_nonneg : 0 ≤ A n := meanLevelLoss_nonneg fun i _ ↦ by
      rw [cobbDouglasYLoss_def]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (hpos i).2.le q)
    rw [abs_of_nonneg hA_nonneg]
    simp only [A, meanLevelLoss_def, totalLevelLoss_def, cobbDouglasYLoss_def]
    calc
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * (Y i ω) ^ q
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (2 : ℝ) ^ p * (|X i ω| ^ p + |Y i ω| ^ p) * (Y i ω) ^ q := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
          exact mul_le_mul_of_nonneg_right
            (abs_sub_rpow_le_two_rpow_mul_add hp _ _)
            (Real.rpow_nonneg (hpos i).2.le q)
      _ = (2 : ℝ) ^ p * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (Y i ω) ^ q * (|X i ω| ^ p + |Y i ω| ^ p)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 : ℝ) ^ p * M := mul_le_mul_of_nonneg_left hMn (by positivity)
  · filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hx).1 0 hμ₀,
        (tendsto_order.mp hy).1 0 hμ₀] with n hn hx_pos hy_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSX : 0 < partialSum X n ω := (div_pos_iff_of_pos_right hn_pos).mp hx_pos
    have hSY : 0 < partialSum Y n ω := (div_pos_iff_of_pos_right hn_pos).mp hy_pos
    have hn_pq : (n : ℝ) ^ (p + q) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (p + q)).ne'
    have hSY_pq : (partialSum Y n ω) ^ (p + q) ≠ 0 := (Real.rpow_pos_of_pos hSY (p + q)).ne'
    have hSB : S n * B n = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Y i ω) ^ q * |Y i ω - sumRatio Y X n ω * X i ω| ^ p := by
      simp only [S, B, meanShareLoss_def, totalShareLoss_def, cobbDouglasYLoss_def]
      rw [Real.div_rpow hSY.le hn_pos.le (p + q), ← mul_assoc, div_mul_cancel₀ _ hn_pq]
      have hterm : ∀ i ∈ Finset.range n,
          |share X n i ω - share Y n i ω| ^ p * (share Y n i ω) ^ q =
            ((partialSum Y n ω) ^ (p + q))⁻¹ *
              ((Y i ω) ^ q * |Y i ω - sumRatio Y X n ω * X i ω| ^ p) := fun i _ ↦ by
        rw [share_sub_rpow_eq_y hp hSX hSY, share_def,
          Real.div_rpow (hpos i).2.le hSY.le q, Real.rpow_add hSY p q, abs_sub_comm]
        have hSY_p : (partialSum Y n ω) ^ p ≠ 0 := (Real.rpow_pos_of_pos hSY p).ne'
        have hSY_q : (partialSum Y n ω) ^ q ≠ 0 := (Real.rpow_pos_of_pos hSY q).ne'
        field_simp [hSY_p, hSY_q]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
        mul_comm ((partialSum Y n ω) ^ (p + q)), mul_assoc, mul_inv_cancel_left₀ hSY_pq]
    simp only [meanLevelLoss_def, totalLevelLoss_def, cobbDouglasYLoss_def]
    rw [hSB, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_sub_comm (X i ω) (Y i ω)]
    ring

/-- Symmetric $X$-weighted Cobb-Douglas asymptotic equivalence with scaling exponent $p + q$ and
constant $K = \mu_0^{p + q}$ when $0 < X_i$ and $0 \le Y_i$ almost everywhere. -/
theorem isScaledLossAsymptoticallyEquivalentWith_cobbDouglasX
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {p q μ₀ : ℝ}
    (hp : 0 < p) (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 < X i ω ∧ 0 ≤ Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ q * (|X i ω| ^ p + |Y i ω| ^ p) ≤ M) :
    IsScaledLossAsymptoticallyEquivalentWith μ (p + q) (cobbDouglasXLoss p q) X Y
      (μ₀ ^ (p + q)) := by
  have hYX : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ 0 < X i ω :=
    fun i ↦ (hXY i).mono fun _ h ↦ h.symm
  have hmeans' : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) :=
    hmeans.mono fun _ h ↦ h.symm
  have hbdd' : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ q * (|Y i ω| ^ p + |X i ω| ^ p) ≤ M := by
    filter_upwards [hbdd] with ω ⟨M, hM, hMω⟩
    exact ⟨M, hM, hMω.mono fun n hn ↦ by simpa [add_comm] using hn⟩
  have hcdY := isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY hp hμ₀ hYX hmeans' hbdd'
  rw [isScaledLossAsymptoticallyEquivalentWith_def] at hcdY ⊢
  refine ⟨hcdY.1, ?_⟩
  filter_upwards [hcdY.2] with ω hω
  refine hω.congr fun n ↦ ?_
  simp only [meanLevelLoss_def, totalLevelLoss_def, meanShareLoss_def, totalShareLoss_def,
    cobbDouglasXLoss_def, cobbDouglasYLoss_def]
  simp_rw [abs_sub_comm (Y _ ω) (X _ ω), abs_sub_comm (share Y n _ ω) (share X n _ ω)]

/-- Scaled asymptotic equivalence for `absDiffLoss` ($r = 1$, $K = \mu_0$) requiring only
nonnegativity $0 \le X_i, Y_i$ and matching positive sample-mean limits $\mu_0 > 0$. -/
theorem isScaledLossAsymptoticallyEquivalentWith_absDiff
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 ≤ Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀)) :
    IsScaledLossAsymptoticallyEquivalentWith μ 1 absDiffLoss X Y μ₀ := by
  rw [isScaledLossAsymptoticallyEquivalentWith_def]
  refine ⟨hμ₀, ?_⟩
  have hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |(1 : ℝ)| * (|X i ω| ^ (1 : ℝ) + |Y i ω| ^ (1 : ℝ)) ≤ M := by
    filter_upwards [ae_all_iff.mpr hXY, hmeans] with ω hnn ⟨hx, hy⟩
    refine ⟨2 * μ₀ + 1, by positivity, ?_⟩
    have hsum_lim : Tendsto
        (fun n : ℕ ↦ partialSum X n ω / (n : ℝ) + partialSum Y n ω / (n : ℝ))
        atTop (𝓝 (2 * μ₀)) := by simpa [two_mul] using hx.add hy
    filter_upwards [((tendsto_order.mp hsum_lim).2 (2 * μ₀ + 1) (lt_add_one _)).mono
      fun _ h ↦ h.le] with n hn
    refine le_trans (le_of_eq ?_) hn
    simp only [abs_one, one_mul, Real.rpow_one, Finset.sum_add_distrib, partialSum_def,
      div_eq_inv_mul, mul_add]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnn i).1
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnn i).2
  filter_upwards [ae_tendsto_share_xWeighted_cesaro zero_lt_one hμ₀ (fun _ ↦ 1) hmeans hbdd]
    with ω hω
  refine hω.congr fun n ↦ ?_
  have heq : xWeightedLoss 1 (fun _ ↦ 1) = absDiffLoss := by
    ext u v; exact (absDiffLoss_eq_xWeightedLoss u v).symm
  rw [heq, Real.rpow_one, meanLevelLoss_def, totalLevelLoss_def]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [absDiffLoss_def, Real.rpow_one, mul_one]

/-- Asymptotic equivalence between `meanLevelLoss absDiffLoss` and $\mu_0$ times the Total Absolute
Error of Shares `totalShareAbsError`. -/
theorem ae_tendsto_meanAbsDiff_sub_totalShareAbsError
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 ≤ Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      meanLevelLoss absDiffLoss X Y n ω - μ₀ * totalShareAbsError X Y n ω)
      atTop (𝓝 0) := by
  have h := (isScaledLossAsymptoticallyEquivalentWith_one_iff μ absDiffLoss X Y μ₀).mp
    (isScaledLossAsymptoticallyEquivalentWith_absDiff hμ₀ hXY hmeans)
  filter_upwards [h.2] with ω hω
  exact hω.congr fun n ↦ by rw [totalShareAbsError_def]

/-- Asymptotic equivalence between `meanLevelLoss absDiffLoss` and $2 \mu_0$ times the standard
Index of Dissimilarity `indexOfDissimilarity`. -/
theorem ae_tendsto_meanAbsDiff_sub_indexOfDissimilarity
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 ≤ Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      meanLevelLoss absDiffLoss X Y n ω - (2 * μ₀) * indexOfDissimilarity X Y n ω)
      atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_meanAbsDiff_sub_totalShareAbsError hμ₀ hXY hmeans] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [indexOfDissimilarity_def]
  ring

/-- Scaled asymptotic equivalence for `sqDiffLoss` ($r = 2$, $K = \mu_0^2$) without strict
positivity of individual coordinates. -/
theorem isScaledLossAsymptoticallyEquivalentWith_sqDiff
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((X i ω) ^ 2 + (Y i ω) ^ 2) ≤ M) :
    IsScaledLossAsymptoticallyEquivalentWith μ 2 sqDiffLoss X Y (μ₀ ^ 2) := by
  rw [isScaledLossAsymptoticallyEquivalentWith_def]
  refine ⟨sq_pos_of_pos hμ₀, ?_⟩
  have hbdd' : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |(1 : ℝ)| * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) ≤ M := by
    filter_upwards [hbdd] with ω ⟨M, hM, hMω⟩
    refine ⟨M, hM, hMω.mono fun n hn ↦ ?_⟩
    simpa [Real.rpow_two] using hn
  filter_upwards [ae_tendsto_share_xWeighted_cesaro zero_lt_two hμ₀ (fun _ ↦ 1) hmeans hbdd']
    with ω hω
  refine hω.congr fun n ↦ ?_
  have heq : xWeightedLoss 2 (fun _ ↦ 1) = sqDiffLoss := by
    ext u v; exact (sqDiffLoss_eq_xWeightedLoss u v).symm
  rw [heq, Real.rpow_two, meanLevelLoss_def, totalLevelLoss_def]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sqDiffLoss_def, mul_one]

/-- **Unrescaled** differential asymptotic equivalence ($K = 1$, $r = 0$) for the Absolute
Percentage Error loss `apeLoss` when $0 \le X_i$, $0 < Y_i$, $S_{xn} / n \to \mu_0 > 0$,
$S_{yn} / n \to \mu_0 > 0$, and $\frac{1}{n} \sum_{i=0}^{n-1} X_i / Y_i$ is eventually bounded
almost surely. -/
theorem isLossAsymptoticallyEquivalentWith_ape
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 < Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω / Y i ω ≤ M) :
    IsLossAsymptoticallyEquivalentWith μ apeLoss X Y 1 := by
  rw [← isScaledLossAsymptoticallyEquivalentWith_zero]
  have heq : cobbDouglasYLoss 1 (-1) = apeLoss := by
    ext u v; exact (apeLoss_eq_cobbDouglasYLoss u v).symm
  have hbdd_cd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Y i ω) ^ (-1 : ℝ) * (|X i ω| ^ (1 : ℝ) + |Y i ω| ^ (1 : ℝ)) ≤ M := by
    filter_upwards [ae_all_iff.mpr hXY, hbdd] with ω hnn ⟨M, hM, hMω⟩
    refine ⟨M + 1, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hMω] with n hn hMn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hrewrite : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Y i ω) ^ (-1 : ℝ) * (|X i ω| ^ (1 : ℝ) + |Y i ω| ^ (1 : ℝ)) =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω / Y i ω) + 1 := by
      have hterm : ∀ i ∈ Finset.range n,
          (Y i ω) ^ (-1 : ℝ) * (|X i ω| ^ (1 : ℝ) + |Y i ω| ^ (1 : ℝ)) =
            X i ω / Y i ω + 1 := fun i _ ↦ by
        have hy_ne : Y i ω ≠ 0 := (hnn i).2.ne'
        rw [Real.rpow_neg_one, Real.rpow_one, Real.rpow_one,
          abs_of_nonneg (hnn i).1, abs_of_pos (hnn i).2]
        field_simp [hy_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hn0]
    linarith [hrewrite]
  have hcd := isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY
    zero_lt_one hμ₀ hXY hmeans hbdd_cd
  simpa [heq] using hcd

/-- Ratio asymptotic equivalence ($K = 1$) for `apeLoss` when `meanLevelLoss apeLoss` is almost
surely eventually bounded away from $0$ and $\infty$. -/
theorem isLossRatioAsymptoticallyEquivalentWith_ape
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 < Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω / Y i ω ≤ M)
    (hbddL : ∀ᵐ ω ∂μ,
      (∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ meanLevelLoss apeLoss X Y n ω) ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, |meanLevelLoss apeLoss X Y n ω| ≤ C)) :
    IsLossRatioAsymptoticallyEquivalentWith μ apeLoss X Y 1 := by
  rw [isLossRatioAsymptoticallyEquivalentWith_def, ← inv_one]
  exact (isAsymptoticallyEquivalentWith_iff_ratio_of_eventually_pos_bdd_level
    zero_lt_one hbddL).mp
    ((isLossAsymptoticallyEquivalentWith_def μ apeLoss X Y 1).mp
      (isLossAsymptoticallyEquivalentWith_ape hμ₀ hXY hmeans hbdd))

/-- Scaled asymptotic equivalence ($r = 1$, $K = \mu_0$) for the Webster / Sainte-Laguë $\chi^2$
loss `websterChiSqLoss`. -/
theorem isScaledLossAsymptoticallyEquivalentWith_websterChiSq
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 < Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ 2 / Y i ω ≤ M) :
    IsScaledLossAsymptoticallyEquivalentWith μ 1 websterChiSqLoss X Y μ₀ := by
  have heq : cobbDouglasYLoss 2 (-1) = websterChiSqLoss := by
    ext u v; exact (websterChiSqLoss_eq_cobbDouglasYLoss u v).symm
  have hbdd_cd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Y i ω) ^ (-1 : ℝ) * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) ≤ M := by
    filter_upwards [ae_all_iff.mpr hXY, hmeans, hbdd] with ω hpos ⟨_, hy⟩ ⟨M, hM, hMω⟩
    refine ⟨M + μ₀ + 1, by positivity, ?_⟩
    filter_upwards [((tendsto_order.mp hy).2 (μ₀ + 1) (lt_add_one μ₀)).mono fun _ h ↦ h.le, hMω]
      with n hyn hMn
    have hrewrite : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Y i ω) ^ (-1 : ℝ) * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) =
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (X i ω) ^ 2 / Y i ω) +
          partialSum Y n ω / (n : ℝ) := by
      have hterm : ∀ i ∈ Finset.range n,
          (Y i ω) ^ (-1 : ℝ) * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) =
            (X i ω) ^ 2 / Y i ω + Y i ω := fun i _ ↦ by
        have hy_ne : Y i ω ≠ 0 := (hpos i).2.ne'
        rw [Real.rpow_neg_one, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]
        field_simp [hy_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add, partialSum_def,
        div_eq_inv_mul]
    linarith [hrewrite]
  have hcd := isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY
    zero_lt_two hμ₀ hXY hmeans hbdd_cd
  have hexp : (2 : ℝ) + (-1 : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one, heq] at hcd
  exact hcd

/-- Asymptotic equivalence between `meanLevelLoss websterChiSqLoss` and $\mu_0$ times Pearson's
$\chi^2$ share divergence `pearsonChiSqDivergence`. -/
theorem ae_tendsto_meanWebsterChiSq_sub_pearsonChiSqDivergence
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 < Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω) ^ 2 / Y i ω ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      meanLevelLoss websterChiSqLoss X Y n ω - μ₀ * pearsonChiSqDivergence X Y n ω)
      atTop (𝓝 0) := by
  have h := (isScaledLossAsymptoticallyEquivalentWith_one_iff μ websterChiSqLoss X Y μ₀).mp
    (isScaledLossAsymptoticallyEquivalentWith_websterChiSq hμ₀ hXY hmeans hbdd)
  filter_upwards [h.2] with ω hω
  exact hω.congr fun n ↦ by rw [pearsonChiSqDivergence_def]

/-- Scaled asymptotic equivalence ($r = 1$, $K = \mu_0$) for the Huntington-Hill / Method of Equal
Proportions loss `huntingtonHillLoss`. -/
theorem isScaledLossAsymptoticallyEquivalentWith_huntingtonHill
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀)
    (hXY : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 < X i ω ∧ 0 ≤ Y i ω)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀))
    (hbdd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω) ^ 2 / X i ω ≤ M) :
    IsScaledLossAsymptoticallyEquivalentWith μ 1 huntingtonHillLoss X Y μ₀ := by
  have heq : cobbDouglasXLoss 2 (-1) = huntingtonHillLoss := by
    ext u v; exact (huntingtonHillLoss_eq_cobbDouglasXLoss u v).symm
  have hbdd_cd : ∀ᵐ ω ∂μ, ∃ M > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (X i ω) ^ (-1 : ℝ) * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) ≤ M := by
    filter_upwards [ae_all_iff.mpr hXY, hmeans, hbdd] with ω hpos ⟨hx, _⟩ ⟨M, hM, hMω⟩
    refine ⟨M + μ₀ + 1, by positivity, ?_⟩
    filter_upwards [((tendsto_order.mp hx).2 (μ₀ + 1) (lt_add_one μ₀)).mono fun _ h ↦ h.le, hMω]
      with n hxn hMn
    have hrewrite : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (X i ω) ^ (-1 : ℝ) * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) =
        partialSum X n ω / (n : ℝ) +
          (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (Y i ω) ^ 2 / X i ω) := by
      have hterm : ∀ i ∈ Finset.range n,
          (X i ω) ^ (-1 : ℝ) * (|X i ω| ^ (2 : ℝ) + |Y i ω| ^ (2 : ℝ)) =
            X i ω + (Y i ω) ^ 2 / X i ω := fun i _ ↦ by
        have hx_ne : X i ω ≠ 0 := (hpos i).1.ne'
        rw [Real.rpow_neg_one, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]
        field_simp [hx_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add, partialSum_def,
        div_eq_inv_mul]
    linarith [hrewrite]
  have hcd := isScaledLossAsymptoticallyEquivalentWith_cobbDouglasX
    zero_lt_two hμ₀ hXY hmeans hbdd_cd
  have hexp : (2 : ℝ) + (-1 : ℝ) = 1 := by norm_num
  rw [hexp, Real.rpow_one, heq] at hcd
  exact hcd

/-- **Two-Realization Ratio Asymptotic Equivalence**: if two realization sequences $X_1$ and $X_2$
are scaled-asymptotically equivalent against the same target $Y$ with common scaling exponent $r$
and constant $K > 0$, then both $n^r$ and $K$ cancel in the ratio of share losses, so
$\bar{\ell}_n(X_1, Y) / \bar{\ell}_n(X_2, Y) - \bar{L}_n(X_1, Y) / \bar{L}_n(X_2, Y) \to 0$ a.s.
whenever $\bar{L}_n(X_2, Y)$ is eventually bounded away from zero and $\bar{L}_n(X_1, Y)$ is
eventually bounded above. -/
theorem ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio
    {μ : Measure Ω} {r K : ℝ} {L : ℝ → ℝ → ℝ} {X₁ X₂ Y : ℕ → Ω → ℝ}
    (h₁ : IsScaledLossAsymptoticallyEquivalentWith μ r L X₁ Y K)
    (h₂ : IsScaledLossAsymptoticallyEquivalentWith μ r L X₂ Y K)
    (hL₂_low : ∀ᵐ ω ∂μ, ∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ meanLevelLoss L X₂ Y n ω)
    (hL₁_bdd : ∀ᵐ ω ∂μ, ∃ C > 0, ∀ᶠ n : ℕ in atTop, |meanLevelLoss L X₁ Y n ω| ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      meanShareLoss L X₁ Y n ω / meanShareLoss L X₂ Y n ω -
        meanLevelLoss L X₁ Y n ω / meanLevelLoss L X₂ Y n ω)
      atTop (𝓝 0) := by
  rw [isScaledLossAsymptoticallyEquivalentWith_def] at h₁ h₂
  filter_upwards [h₁.2, h₂.2, hL₂_low, hL₁_bdd]
    with ω he₁ he₂ ⟨c, hc_pos, hc_low⟩ ⟨C, _, hC_bdd⟩
  let A₁ : ℕ → ℝ := fun n ↦ meanLevelLoss L X₁ Y n ω
  let A₂ : ℕ → ℝ := fun n ↦ meanLevelLoss L X₂ Y n ω
  let B₁ : ℕ → ℝ := fun n ↦ K * ((n : ℝ) ^ r * meanShareLoss L X₁ Y n ω)
  let B₂ : ℕ → ℝ := fun n ↦ K * ((n : ℝ) ^ r * meanShareLoss L X₂ Y n ω)
  let e₁ : ℕ → ℝ := fun n ↦ A₁ n - B₁ n
  let e₂ : ℕ → ℝ := fun n ↦ A₂ n - B₂ n
  have he₂_half : ∀ᶠ n : ℕ in atTop, |e₂ n| ≤ c / 2 :=
    ((tendsto_order.mp (by simpa using he₂.abs)).2 (c / 2) (half_pos hc_pos)).mono fun _ h ↦ h.le
  have hmaj : Tendsto (fun n ↦ (C / c) * (|e₂ n| / (c / 2)) + |e₁ n| / (c / 2)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ (C / c) * (|e₂ n| / (c / 2))) atTop (𝓝 0) := by
      simpa using (((by simpa using he₂.abs : Tendsto (fun n ↦ |e₂ n|) atTop (𝓝 0)).div_const
        (c / 2)).const_mul (C / c))
    have ht2 : Tendsto (fun n ↦ |e₁ n| / (c / 2)) atTop (𝓝 0) := by
      simpa using (by simpa using he₁.abs : Tendsto (fun n ↦ |e₁ n|) atTop (𝓝 0)).div_const (c / 2)
    simpa using ht1.add ht2
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_gt_atTop 0, hc_low, hC_bdd, he₂_half] with n hn hA₂n hA₁n he₂n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKnr_ne : K * (n : ℝ) ^ r ≠ 0 :=
    mul_ne_zero h₁.1.ne' (Real.rpow_pos_of_pos hn_pos r).ne'
  have hratio_B : meanShareLoss L X₁ Y n ω / meanShareLoss L X₂ Y n ω = B₁ n / B₂ n := by
    simp only [B₁, B₂]
    rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ hKnr_ne]
  have hA₂_pos : 0 < A₂ n := lt_of_lt_of_le hc_pos hA₂n
  have hB₂_low : c / 2 ≤ B₂ n := by
    have hle := (abs_le.mp he₂n).2
    have hB₂_eq : B₂ n = A₂ n - e₂ n := by simp [e₂]
    linarith
  have hB₂_pos : 0 < B₂ n := lt_of_lt_of_le (half_pos hc_pos) hB₂_low
  have hident : B₁ n / B₂ n - A₁ n / A₂ n =
      (A₁ n / A₂ n) * (e₂ n / B₂ n) - e₁ n / B₂ n := by
    have hB₁_eq : B₁ n = A₁ n - e₁ n := by simp [e₁]
    have hB₂_eq : B₂ n = A₂ n - e₂ n := by simp [e₂]
    rw [hB₁_eq, hB₂_eq]
    have hB₂_ne : A₂ n - e₂ n ≠ 0 := by rw [← hB₂_eq]; exact hB₂_pos.ne'
    field_simp [hA₂_pos.ne', hB₂_ne]
    ring
  rw [Real.norm_eq_abs, hratio_B]
  change |B₁ n / B₂ n - A₁ n / A₂ n| ≤ _
  rw [hident]
  have htri : |(A₁ n / A₂ n) * (e₂ n / B₂ n) - e₁ n / B₂ n| ≤
      |A₁ n / A₂ n| * |e₂ n / B₂ n| + |e₁ n / B₂ n| :=
    (abs_sub _ _).trans (by rw [abs_mul])
  have hqA : |A₁ n / A₂ n| ≤ C / c := by
    rw [abs_div, abs_of_pos hA₂_pos]
    exact (div_le_div_of_nonneg_right hA₁n hA₂_pos.le).trans
      (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hA₁n) hc_pos hA₂n)
  have hqe₂ : |e₂ n / B₂ n| ≤ |e₂ n| / (c / 2) := by
    rw [abs_div, abs_of_pos hB₂_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hc_pos) hB₂_low
  have hqe₁ : |e₁ n / B₂ n| ≤ |e₁ n| / (c / 2) := by
    rw [abs_div, abs_of_pos hB₂_pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hc_pos) hB₂_low
  exact htri.trans (add_le_add
    (mul_le_mul hqA hqe₂ (abs_nonneg _) (div_nonneg (le_trans (abs_nonneg _) hA₁n) hc_pos.le))
    hqe₁)

/-- **Asymptotic Ranking Preservation**: under the hypotheses of
`ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio`, if $\bar{L}_n(X_1, Y) / \bar{L}_n(X_2, Y)$ is
almost surely eventually bounded strictly below $1$ and $\bar{\ell}_n(X_2, Y) > 0$ eventually, then
$\bar{\ell}_n(X_1, Y) < \bar{\ell}_n(X_2, Y)$ eventually almost surely. -/
theorem ae_eventually_meanShareLoss_lt_of_levelLoss
    {μ : Measure Ω} {r K : ℝ} {L : ℝ → ℝ → ℝ} {X₁ X₂ Y : ℕ → Ω → ℝ}
    (h₁ : IsScaledLossAsymptoticallyEquivalentWith μ r L X₁ Y K)
    (h₂ : IsScaledLossAsymptoticallyEquivalentWith μ r L X₂ Y K)
    (hL₂_low : ∀ᵐ ω ∂μ, ∃ c > 0, ∀ᶠ n : ℕ in atTop, c ≤ meanLevelLoss L X₂ Y n ω)
    (hL₁_bdd : ∀ᵐ ω ∂μ, ∃ C > 0, ∀ᶠ n : ℕ in atTop, |meanLevelLoss L X₁ Y n ω| ≤ C)
    (hrank : ∀ᵐ ω ∂μ, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      meanLevelLoss L X₁ Y n ω / meanLevelLoss L X₂ Y n ω ≤ 1 - δ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, meanShareLoss L X₁ Y n ω < meanShareLoss L X₂ Y n ω := by
  have hrat := ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio h₁ h₂ hL₂_low hL₁_bdd
  rw [isScaledLossAsymptoticallyEquivalentWith_def] at h₂
  filter_upwards [hrat, h₂.2, hL₂_low, hrank] with ω hratω he₂ ⟨c, hc_pos, hc_low⟩ ⟨δ, hδ_pos, hδ⟩
  have hrat_lt : ∀ᶠ n : ℕ in atTop,
      meanShareLoss L X₁ Y n ω / meanShareLoss L X₂ Y n ω -
        meanLevelLoss L X₁ Y n ω / meanLevelLoss L X₂ Y n ω < δ / 2 :=
    (tendsto_order.mp hratω).2 (δ / 2) (half_pos hδ_pos)
  have he₂_lt : ∀ᶠ n : ℕ in atTop,
      meanLevelLoss L X₂ Y n ω - K * ((n : ℝ) ^ r * meanShareLoss L X₂ Y n ω) < c / 2 :=
    (tendsto_order.mp he₂).2 (c / 2) (half_pos hc_pos)
  filter_upwards [eventually_gt_atTop 0, hc_low, hδ, hrat_lt, he₂_lt]
    with n hn hcn hδn hratn he₂n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKnr_pos : 0 < K * (n : ℝ) ^ r := mul_pos h₂.1 (Real.rpow_pos_of_pos hn_pos r)
  have hprod_pos : 0 < (K * (n : ℝ) ^ r) * meanShareLoss L X₂ Y n ω := by
    rw [mul_assoc]; linarith
  have hs₂_pos : 0 < meanShareLoss L X₂ Y n ω :=
    (mul_pos_iff_of_pos_left hKnr_pos).mp hprod_pos
  have hdiv_lt1 : meanShareLoss L X₁ Y n ω / meanShareLoss L X₂ Y n ω < 1 := by linarith
  exact (div_lt_one hs₂_pos).mp hdiv_lt1

end CobbDouglasAndStandardLosses

/-! ### Exchangeability via de Finetti and Stochastic Benchmark Instantiations -/

section ExchangeableDeFinettiAndBenchmarks

private lemma rpow_le_max_endpoints {c₀ C₀ q t : ℝ}
    (hc₀ : 0 < c₀) (ht1 : c₀ ≤ t) (ht2 : t ≤ C₀) : t ^ q ≤ max (c₀ ^ q) (C₀ ^ q) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hc₀ ht1
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow ht_pos.le ht2 hq).trans (le_max_right _ _)
  · rw [show t ^ q = (t ^ (-q))⁻¹ by simpa using Real.rpow_neg ht_pos.le (-q),
      show c₀ ^ q = (c₀ ^ (-q))⁻¹ by simpa using Real.rpow_neg hc₀.le (-q)]
    exact (inv_anti₀ (Real.rpow_pos_of_pos hc₀ (-q))
      (Real.rpow_le_rpow hc₀.le ht1 (by linarith))).trans (le_max_left _ _)

/-- **Exchangeable Cobb-Douglas Asymptotic Equivalence via de Finetti**: for any exchangeable
bivariate process $(X_i, Y_i)$ (without assuming independence) with measurable coordinates bounded
in $[c_0, C_0]$ ($c_0 > 0$) and deterministic sample-mean limits $S_{xn} / n \to \mu_0 > 0$ and
$S_{yn} / n \to \mu_0 > 0$ almost surely:
1. `meanLevelLoss (cobbDouglasYLoss p q) X Y` converges almost surely to the random directing
   measure integral $\int |z_1 - z_2|^p z_2^q \, d\nu(\omega)(z)$, and
2. `IsScaledLossAsymptoticallyEquivalentWith μ (p + q) (cobbDouglasYLoss p q) X Y (μ₀ ^ (p + q))`
   holds. -/
theorem isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_of_exchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {p q c₀ C₀ μ₀ : ℝ} (hp : 0 < p) (hc₀ : 0 < c₀) (hμ₀ : 0 < μ₀)
    (hexch : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)))
    (hmeasX : ∀ i : ℕ, Measurable (X i)) (hmeasY : ∀ i : ℕ, Measurable (Y i))
    (hbds : ∀ i : ℕ, ∀ᵐ ω ∂μ, c₀ ≤ X i ω ∧ X i ω ≤ C₀ ∧ c₀ ≤ Y i ω ∧ Y i ω ≤ C₀)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀)) :
    (∃ ν : Ω → ProbabilityMeasure (ℝ × ℝ),
      TauCeti.Probability.ConditionallyIIDWith μ (fun i ω ↦ (X i ω, Y i ω)) ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ meanLevelLoss (cobbDouglasYLoss p q) X Y n ω)
        atTop (𝓝 (∫ z, cobbDouglasYLoss p q z.1 z.2 ∂(ν ω : Measure (ℝ × ℝ))))) ∧
    IsScaledLossAsymptoticallyEquivalentWith μ (p + q) (cobbDouglasYLoss p q) X Y
      (μ₀ ^ (p + q)) := by
  let Z : ℕ → Ω → ℝ × ℝ := fun i ω ↦ (X i ω, Y i ω)
  have hZ_meas : ∀ i : ℕ, AEMeasurable (Z i) μ :=
    fun i ↦ ((hmeasX i).prodMk (hmeasY i)).aemeasurable
  have hbds_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, c₀ ≤ X i ω ∧ X i ω ≤ C₀ ∧ c₀ ≤ Y i ω ∧ Y i ω ≤ C₀ :=
    ae_all_iff.mpr hbds
  obtain ⟨ω₀, hω₀⟩ := hbds_all.exists
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hc₀ ((hω₀ 0).1.trans (hω₀ 0).2.1)
  let B : Set (ℝ × ℝ) := Set.Icc c₀ C₀ ×ˢ Set.Icc c₀ C₀
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  let f : ℝ × ℝ → ℝ := fun z ↦ cobbDouglasYLoss p q z.1 z.2
  have hf_meas : Measurable f := by
    change Measurable fun z : ℝ × ℝ ↦ cobbDouglasYLoss p q z.1 z.2
    simp_rw [cobbDouglasYLoss_def]
    exact ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const p).mul
      (measurable_snd.pow_const q)
  let M_f : ℝ := (2 * C₀) ^ p * max (c₀ ^ q) (C₀ ^ q)
  have hf_on_B : ∀ z ∈ B, 0 ≤ f z ∧ f z ≤ M_f := fun z ⟨hz1, hz2⟩ ↦ by
    have hz1_pos : 0 < z.1 := lt_of_lt_of_le hc₀ hz1.1
    have hz2_pos : 0 < z.2 := lt_of_lt_of_le hc₀ hz2.1
    have hdiff_le : |z.1 - z.2| ≤ 2 * C₀ := by
      have htri := abs_sub z.1 z.2
      rw [abs_of_pos hz1_pos, abs_of_pos hz2_pos] at htri; linarith [hz1.2, hz2.2]
    change 0 ≤ cobbDouglasYLoss p q z.1 z.2 ∧ cobbDouglasYLoss p q z.1 z.2 ≤ M_f
    rw [cobbDouglasYLoss_def]
    exact ⟨mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg hz2_pos.le q),
      mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) hdiff_le hp.le)
        (rpow_le_max_endpoints hc₀ hz2.1 hz2.2) (Real.rpow_nonneg hz2_pos.le q) (by positivity)⟩
  have hM_nonneg : 0 ≤ M_f := by
    have hmem0 : (X 0 ω₀, Y 0 ω₀) ∈ B :=
      ⟨⟨(hω₀ 0).1, (hω₀ 0).2.1⟩, ⟨(hω₀ 0).2.2.1, (hω₀ 0).2.2.2⟩⟩
    exact (hf_on_B _ hmem0).1.trans (hf_on_B _ hmem0).2
  constructor
  · obtain ⟨ν, hν⟩ :=
      (TauCeti.Probability.conditionallyIID_of_exchangeable hexch hZ_meas).exists_directing
    have hind_bdd : ∀ z : ℝ × ℝ, ‖B.indicator f z‖ ≤ M_f := fun z ↦ by
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (hf_on_B z hz).1]
        exact (hf_on_B z hz).2
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact hM_nonneg
    have hcompl_bdd : ∀ z : ℝ × ℝ, ‖Bᶜ.indicator (1 : ℝ × ℝ → ℝ) z‖ ≤ 1 := fun z ↦ by
      by_cases hz : z ∈ Bᶜ <;> simp [hz]
    refine ⟨ν, hν, ?_⟩
    filter_upwards [hbds_all, hν.tendsto_average_ae (hf_meas.indicator hB) hind_bdd,
        hν.tendsto_average_ae (measurable_one.indicator hB.compl) hcompl_bdd]
      with ω hω havg hcompl
    have hZ_B : ∀ i : ℕ, Z i ω ∈ B :=
      fun i ↦ ⟨⟨(hω i).1, (hω i).2.1⟩, ⟨(hω i).2.2.1, (hω i).2.2.2⟩⟩
    have hcompl_zero : ∫ z, Bᶜ.indicator (1 : ℝ × ℝ → ℝ) z ∂(ν ω : Measure (ℝ × ℝ)) = 0 := by
      have hseq0 : (fun n : ℕ ↦
          (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Bᶜ.indicator (1 : ℝ × ℝ → ℝ) (Z i ω)) =
          fun _ ↦ 0 := by ext n; simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hZ_B _))]
      rw [hseq0] at hcompl; exact tendsto_nhds_unique hcompl tendsto_const_nhds
    rw [integral_indicator_one hB.compl, measureReal_def, ENNReal.toReal_eq_zero_iff] at hcompl_zero
    have hnull : (ν ω : Measure (ℝ × ℝ)) Bᶜ = 0 := hcompl_zero.resolve_right (measure_ne_top _ _)
    have hint_eq : ∫ z, B.indicator f z ∂(ν ω : Measure (ℝ × ℝ)) =
        ∫ z, f z ∂(ν ω : Measure (ℝ × ℝ)) :=
      integral_congr_ae ((ae_iff.mpr hnull).mono fun z hz ↦ Set.indicator_of_mem hz f)
    rw [hint_eq] at havg
    refine havg.congr fun n ↦ ?_
    simp only [smul_eq_mul, meanLevelLoss_def, totalLevelLoss_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hZ_B i) f
  · refine isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY hp hμ₀
      (fun i ↦ (hbds i).mono fun _ h ↦ ⟨(hc₀.trans_le h.1).le, hc₀.trans_le h.2.2.1⟩) hmeans ?_
    filter_upwards [hbds_all] with ω hω
    let M₀ : ℝ := max (c₀ ^ q) (C₀ ^ q) * (2 * C₀ ^ p) + 1
    have hmax_pos : 0 < max (c₀ ^ q) (C₀ ^ q) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hc₀ q) (le_max_left _ _)
    refine ⟨M₀, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hterm_le : ∀ i ∈ Finset.range n, (Y i ω) ^ q * (|X i ω| ^ p + |Y i ω| ^ p) ≤
        max (c₀ ^ q) (C₀ ^ q) * (2 * C₀ ^ p) := fun i _ ↦ by
      have hx_pos : 0 < X i ω := lt_of_lt_of_le hc₀ (hω i).1
      have hy_pos : 0 < Y i ω := lt_of_lt_of_le hc₀ (hω i).2.2.1
      have hxp : |X i ω| ^ p ≤ C₀ ^ p := by
        rw [abs_of_pos hx_pos]; exact Real.rpow_le_rpow hx_pos.le (hω i).2.1 hp.le
      have hyp : |Y i ω| ^ p ≤ C₀ ^ p := by
        rw [abs_of_pos hy_pos]; exact Real.rpow_le_rpow hy_pos.le (hω i).2.2.2 hp.le
      exact mul_le_mul (rpow_le_max_endpoints hc₀ (hω i).2.2.1 (hω i).2.2.2)
        (by linarith) (by positivity) hmax_pos.le
    calc
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω) ^ q * (|X i ω| ^ p + |Y i ω| ^ p)
        ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, max (c₀ ^ q) (C₀ ^ q) * (2 * C₀ ^ p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = max (c₀ ^ q) (C₀ ^ q) * (2 * C₀ ^ p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]
      _ ≤ M₀ := le_add_of_nonneg_right zero_le_one

/-- **Unbounded Finite-$p$-th-Moment Exchangeable Share-Weighted Cesàro Equivalence**: for any
exchangeable nonnegative bivariate process $(X_i, Y_i)$ (without uniform boundedness) having
finite $p$-th moments $\mathbb{E}[|X_0|^p] < \infty$ and $\mathbb{E}[|Y_0|^p] < \infty$,
a weight $w$ bounded on $[0, 1]$, and matching almost-sure sample-mean limits
$S_{xn}/n \to \mu_0 > 0$ and $S_{yn}/n \to \mu_0 > 0$:
1. the de Finetti directing measure $\nu$ satisfies the conditional strong law
   $\frac{1}{n} \sum_{i=0}^{n-1} (|X_i|^p + |Y_i|^p) \to \int (|z_1|^p + |z_2|^p)\,d\nu(\omega)(z)$
   almost surely, and
2. share-weighted Cesàro asymptotic equivalence holds almost surely. -/
theorem ae_tendsto_share_xWeighted_cesaro_of_exchangeable
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : ℕ → Ω → ℝ} {p μ₀ : ℝ} {w : ℝ → ℝ} (hp : 0 < p) (hμ₀ : 0 < μ₀)
    (hexch : TauCeti.Probability.Exchangeable μ (fun i ω ↦ (X i ω, Y i ω)))
    (hmeasX : ∀ i : ℕ, Measurable (X i)) (hmeasY : ∀ i : ℕ, Measurable (Y i))
    (hnn : ∀ i : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X i ω ∧ 0 ≤ Y i ω)
    (hmom : Integrable (fun ω ↦ |X 0 ω| ^ p) μ ∧ Integrable (fun ω ↦ |Y 0 ω| ^ p) μ)
    (hw_bdd : ∃ B : ℝ, 0 < B ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, |w u| ≤ B)
    (hmeans : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ partialSum X n ω / (n : ℝ)) atTop (𝓝 μ₀) ∧
      Tendsto (fun n : ℕ ↦ partialSum Y n ω / (n : ℝ)) atTop (𝓝 μ₀)) :
    (∃ ν : Ω → ProbabilityMeasure (ℝ × ℝ),
      TauCeti.Probability.ConditionallyIIDWith μ (fun i ω ↦ (X i ω, Y i ω)) ν ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (|X i ω| ^ p + |Y i ω| ^ p))
        atTop (𝓝 (∫ z, (|z.1| ^ p + |z.2| ^ p) ∂(ν ω : Measure (ℝ × ℝ))))) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, |X i ω - Y i ω| ^ p * w (share X n i ω)) -
        μ₀ ^ p * ((n : ℝ) ^ p * meanShareLoss (xWeightedLoss p w) X Y n ω))
      atTop (𝓝 0) := by
  let Z : ℕ → Ω → ℝ × ℝ := fun i ω ↦ (X i ω, Y i ω)
  have hZ_meas : ∀ i : ℕ, AEMeasurable (Z i) μ :=
    fun i ↦ ((hmeasX i).prodMk (hmeasY i)).aemeasurable
  obtain ⟨ν, hν⟩ :=
    (TauCeti.Probability.conditionallyIID_of_exchangeable hexch hZ_meas).exists_directing
  let g : ℝ × ℝ → ℝ := fun z ↦ |z.1| ^ p + |z.2| ^ p
  have hg_meas : Measurable g :=
    ((continuous_abs.measurable.comp measurable_fst).pow_const p).add
      ((continuous_abs.measurable.comp measurable_snd).pow_const p)
  let ker : ProbabilityMeasure (ℝ × ℝ) →
      Measure (ProbabilityMeasure (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :=
    fun Q ↦ (Measure.dirac Q).prod (Measure.infinitePi fun _ : ℕ ↦ (Q : Measure (ℝ × ℝ)))
  have hker : Measurable ker :=
    TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const
      (id : ProbabilityMeasure (ℝ × ℝ) → ProbabilityMeasure (ℝ × ℝ)) measurable_id
  let F : ProbabilityMeasure (ℝ × ℝ) × (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun q ↦ ‖g (q.2 0)‖ₑ
  have hF : Measurable F :=
    (hg_meas.comp ((measurable_pi_apply 0).comp measurable_snd)).eNorm
  have hmap : AEMeasurable
      (fun ω ↦ (ν ω, fun i ↦ Z i ω) : Ω → ProbabilityMeasure (ℝ × ℝ) × (ℕ → ℝ × ℝ)) μ :=
    hν.measurable_directing.aemeasurable.prodMk (AEMeasurable.of_eval hZ_meas)
  have hfib_int : ∀ Q : ProbabilityMeasure (ℝ × ℝ),
      ∫⁻ q, F q ∂(ker Q) = ∫⁻ z, ‖g z‖ₑ ∂(Q : Measure (ℝ × ℝ)) := fun Q ↦ by
    rw [lintegral_prod _ hF.aemeasurable]; simp only [F]; rw [lintegral_dirac' _ measurable_const]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (Q : Measure (ℝ × ℝ))) 0).lintegral_comp
      hg_meas.eNorm
  have hlt_top : ∫⁻ Q : ProbabilityMeasure (ℝ × ℝ),
      (∫⁻ z, ‖g z‖ₑ ∂(Q : Measure (ℝ × ℝ))) ∂(μ.map ν) ≠ ⊤ := by
    simp_rw [← hfib_int]
    rw [← Measure.lintegral_bind hker.aemeasurable hF.aemeasurable,
      show ker ∘ₘ μ.map ν = TauCeti.Probability.jointPathLaw μ Z ν by
        rw [hν.jointPathLaw_eq_iidMixtureLaw, TauCeti.Probability.iidMixtureLaw_def]; rfl,
      TauCeti.Probability.jointPathLaw_def, lintegral_map' hF.aemeasurable hmap]
    exact (hmom.1.add hmom.2).hasFiniteIntegral.ne
  have hae_int : ∀ᵐ Q : ProbabilityMeasure (ℝ × ℝ) ∂(μ.map ν),
      Integrable g (Q : Measure (ℝ × ℝ)) :=
    (ae_lt_top (by simpa only [Function.comp_def, hfib_int] using
      (Measure.measurable_lintegral hF).comp hker) hlt_top).mono fun Q hQ ↦
        ⟨hg_meas.aestronglyMeasurable, hQ⟩
  let G : Set (ProbabilityMeasure (ℝ × ℝ) × (ℕ → ℝ × ℝ)) :=
    {q | Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (q.2 i)) atTop
      (𝓝 (∫ z, g z ∂(q.1 : Measure (ℝ × ℝ))))}
  have hGmeas := TauCeti.Probability.measurableSet_tendsto_average_integral hg_meas
  have hnull : TauCeti.Probability.jointPathLaw μ Z ν Gᶜ = 0 := by
    rw [hν.jointPathLaw_eq_iidMixtureLaw, TauCeti.Probability.iidMixtureLaw_def]
    simp only [id_eq]; rw [Measure.bind_apply hGmeas.compl hker.aemeasurable]
    exact (lintegral_congr_ae (hae_int.mono fun Q hQ ↦
      TauCeti.Probability.measure_compl_tendsto_average_integral_eq_zero hg_meas Q hQ)).trans
      lintegral_zero
  have havg : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Z i ω))
      atTop (𝓝 (∫ z, g z ∂(ν ω : Measure (ℝ × ℝ)))) := by
    have hjointae : ∀ᵐ q ∂(μ.map fun ω ↦ (ν ω, fun i ↦ Z i ω)), q ∈ G :=
      mem_ae_iff.mpr (by rwa [TauCeti.Probability.jointPathLaw_def] at hnull)
    exact ((ae_map_iff hmap
      (p := fun q : ProbabilityMeasure (ℝ × ℝ) × (ℕ → ℝ × ℝ) ↦ q ∈ G) hGmeas).mp hjointae).mono
      fun _ hω ↦ hω.congr fun _ ↦ by simp [smul_eq_mul]
  refine ⟨⟨ν, hν, havg⟩, ae_tendsto_share_xWeighted_cesaro hp hμ₀ w hmeans ?_⟩
  obtain ⟨B, hB_pos, hB⟩ := hw_bdd
  filter_upwards [ae_all_iff.mpr hnn, hmeans, havg] with ω hnnω ⟨hx, _⟩ havgω
  let L : ℝ := ∫ z, g z ∂(ν ω : Measure (ℝ × ℝ))
  refine ⟨B * (|L| + 1), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hx).1 0 hμ₀,
    ((tendsto_order.mp havgω).2 (|L| + 1) (lt_of_le_of_lt (le_abs_self L) (lt_add_one _))).mono
      fun _ h ↦ h.le] with n hn hx_pos hgn
  have hSX : 0 < partialSum X n ω := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hx_pos
  calc
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |w (share X n i ω)| * (|X i ω| ^ p + |Y i ω| ^ p)
      ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, B * (|X i ω| ^ p + |Y i ω| ^ p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
          (hB _ ⟨share_nonneg (hnnω i).1 hSX.le,
            share_le_one (Finset.mem_range.mp hi) (fun j _ ↦ (hnnω j).1) hSX⟩) (by positivity))
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = B * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (Z i ω)) := by rw [← Finset.mul_sum]; ring
    _ ≤ B * (|L| + 1) := mul_le_mul_of_nonneg_left hgn hB_pos.le

/-- Almost-sure convergence of empirical averages of any coordinate observable on the canonical
i.i.d. stochastic benchmark space `benchmarkMeasure`. -/
theorem ae_tendsto_benchmark_coord_avg (g : Bool × Bool → ℝ) (μ₀ : ℝ)
    (hμ₀ : (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 = μ₀) :
    ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (ω i)) atTop (𝓝 μ₀) := by
  have hsl : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, g (ω i)) atTop
        (𝓝 (∫ p, g p ∂benchmarkCoordPMF.toMeasure)) := by
    rw [benchmarkMeasure_def]
    exact TauCeti.Probability.strong_law_ae_infinitePi benchmarkCoordPMF.toMeasure
      (Integrable.of_finite : Integrable g benchmarkCoordPMF.toMeasure)
  have hint : ∫ p, g p ∂benchmarkCoordPMF.toMeasure = μ₀ := by
    rw [PMF.integral_eq_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, benchmarkCoordPMF_apply, smul_eq_mul]
    rw [show ((4 : ℝ≥0∞)⁻¹).toReal = (1 / 4 : ℝ) by norm_num, ← hμ₀]; ring
  rw [hint] at hsl
  exact hsl.mono fun _ hω ↦ hω.congr fun _ ↦ by simp [smul_eq_mul]

private lemma ae_mixtureBenchmark_of_slices {P : MixtureBenchmarkSpace → Prop}
    (ht : ∀ᵐ x ∂benchmarkMeasure, P (true, x)) (hf : ∀ᵐ x ∂benchmarkMeasure, P (false, x)) :
    ∀ᵐ ω ∂mixtureBenchmarkMeasure, P ω := by
  let U : Set BenchmarkSpace := {x | ¬ P (true, x)} ∪ {x | ¬ P (false, x)}
  have hU0 : benchmarkMeasure U = 0 := measure_union_null (ae_iff.mp ht) (ae_iff.mp hf)
  have hsub : {ω : MixtureBenchmarkSpace | ¬ P ω} ⊆
      Set.univ ×ˢ toMeasurable benchmarkMeasure U := by
    rintro ⟨b, x⟩ hbx; refine ⟨trivial, subset_toMeasurable benchmarkMeasure U ?_⟩
    cases b; · exact Or.inr hbx
    · exact Or.inl hbx
  rw [ae_iff]; refine measure_mono_null hsub ?_
  rw [mixtureBenchmarkMeasure_def, Measure.prod_prod, measure_toMeasurable, hU0, mul_zero]

/-- Cobb-Douglas scaled asymptotic equivalence ($r = p + q$, $K = 2^{p + q}$) on the canonical
i.i.d. stochastic benchmark `(benchmarkMeasure, benchmarkX, benchmarkY)` for all $p > 0$ and
$q \in \mathbb{R}$. -/
theorem isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark {p q : ℝ} (hp : 0 < p) :
    IsScaledLossAsymptoticallyEquivalentWith benchmarkMeasure (p + q) (cobbDouglasYLoss p q)
      benchmarkX benchmarkY ((2 : ℝ) ^ (p + q)) :=
  (isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_of_exchangeable
    hp zero_lt_one zero_lt_two exchangeable_benchmarkXY
    measurable_benchmarkX measurable_benchmarkY
    (fun i ↦ Eventually.of_forall (benchmarkXY_bounds i))
    (ae_tendsto_partialSum_benchmarkX.and ae_tendsto_partialSum_benchmarkY)).2

/-- Under `benchmarkMeasure`, `meanLevelLoss apeLoss benchmarkX benchmarkY` converges almost surely
to $2 / 3 > 0$. -/
theorem ae_tendsto_meanLevelLoss_ape_benchmark :
    ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ meanLevelLoss apeLoss benchmarkX benchmarkY n ω) atTop (𝓝 (2 / 3)) := by
  filter_upwards [ae_tendsto_benchmark_coord_avg
    (fun p ↦ |(if p.1 then (3 : ℝ) else 1) - (if p.2 then 3 else 1)| / (if p.2 then 3 else 1))
    (2 / 3) (by norm_num)] with ω hω
  exact hω.congr fun _ ↦ by
    simp only [meanLevelLoss_def, totalLevelLoss_def, apeLoss_def, benchmarkX_def, benchmarkY_def]

/-- Ratio asymptotic equivalence ($K = 1$) for `apeLoss` on the stochastic benchmark
`(benchmarkMeasure, benchmarkX, benchmarkY)`. -/
theorem isLossRatioAsymptoticallyEquivalentWith_ape_benchmark :
    IsLossRatioAsymptoticallyEquivalentWith benchmarkMeasure apeLoss benchmarkX benchmarkY 1 := by
  rw [isLossRatioAsymptoticallyEquivalentWith_def, ← inv_one]
  refine (isAsymptoticallyEquivalentWith_iff_ratio_of_ae_tendsto_pos_level zero_lt_one ?_).mp ?_
  · exact ae_tendsto_meanLevelLoss_ape_benchmark.mono fun _ hω ↦ ⟨2 / 3, by norm_num, hω⟩
  · rw [← isLossAsymptoticallyEquivalentWith_def, ← isScaledLossAsymptoticallyEquivalentWith_zero]
    have heq : cobbDouglasYLoss 1 (-1) = apeLoss := by
      ext u v; exact (apeLoss_eq_cobbDouglasYLoss u v).symm
    simpa [heq] using
      isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_benchmark (q := -1) zero_lt_one

/-- Cobb-Douglas scaled asymptotic equivalence and directing-measure convergence on the
**non-independent** exchangeable mixture benchmark
`(mixtureBenchmarkMeasure, mixtureBenchmarkX, mixtureBenchmarkY)`. -/
theorem isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_mixtureBenchmark
    {p q : ℝ} (hp : 0 < p) :
    (∃ ν : MixtureBenchmarkSpace → ProbabilityMeasure (ℝ × ℝ),
      TauCeti.Probability.ConditionallyIIDWith mixtureBenchmarkMeasure
        (fun i ω ↦ (mixtureBenchmarkX i ω, mixtureBenchmarkY i ω)) ν ∧
      ∀ᵐ ω ∂mixtureBenchmarkMeasure,
        Tendsto (fun n : ℕ ↦
          meanLevelLoss (cobbDouglasYLoss p q) mixtureBenchmarkX mixtureBenchmarkY n ω)
          atTop (𝓝 (∫ z, cobbDouglasYLoss p q z.1 z.2 ∂(ν ω : Measure (ℝ × ℝ))))) ∧
    IsScaledLossAsymptoticallyEquivalentWith mixtureBenchmarkMeasure (p + q) (cobbDouglasYLoss p q)
      mixtureBenchmarkX mixtureBenchmarkY ((2 : ℝ) ^ (p + q)) :=
  isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_of_exchangeable
    hp zero_lt_one zero_lt_two exchangeable_mixtureBenchmarkXY
    measurable_mixtureBenchmarkX measurable_mixtureBenchmarkY
    (fun i ↦ Eventually.of_forall (mixtureBenchmarkXY_bounds i))
    (ae_tendsto_partialSum_mixtureBenchmarkX.and ae_tendsto_partialSum_mixtureBenchmarkY)

/-- Asymptotic equivalence between `meanLevelLoss absDiffLoss` and $4$ times `indexOfDissimilarity`
on the non-independent exchangeable mixture benchmark. -/
theorem ae_tendsto_meanAbsDiff_sub_indexOfDissimilarity_mixtureBenchmark :
    ∀ᵐ ω ∂mixtureBenchmarkMeasure, Tendsto (fun n : ℕ ↦
      meanLevelLoss absDiffLoss mixtureBenchmarkX mixtureBenchmarkY n ω -
        4 * indexOfDissimilarity mixtureBenchmarkX mixtureBenchmarkY n ω) atTop (𝓝 0) := by
  simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
    ae_tendsto_meanAbsDiff_sub_indexOfDissimilarity zero_lt_two
      (fun i ↦ Eventually.of_forall fun ω ↦
        ⟨by linarith [(mixtureBenchmarkXY_bounds i ω).1],
         by linarith [(mixtureBenchmarkXY_bounds i ω).2.2.1]⟩)
      (ae_tendsto_partialSum_mixtureBenchmarkX.and ae_tendsto_partialSum_mixtureBenchmarkY)

/-- Unrescaled differential asymptotic equivalence ($K = 1$) for `apeLoss` on the non-independent
exchangeable mixture benchmark. -/
theorem isLossAsymptoticallyEquivalentWith_ape_mixtureBenchmark :
    IsLossAsymptoticallyEquivalentWith mixtureBenchmarkMeasure apeLoss
      mixtureBenchmarkX mixtureBenchmarkY 1 := by
  rw [← isScaledLossAsymptoticallyEquivalentWith_zero]
  have heq : cobbDouglasYLoss 1 (-1) = apeLoss := by
    ext u v; exact (apeLoss_eq_cobbDouglasYLoss u v).symm
  simpa [heq] using
    (isScaledLossAsymptoticallyEquivalentWith_cobbDouglasY_mixtureBenchmark (q := -1) zero_lt_one).2

/-- Ratio asymptotic equivalence ($K = 1$) for `apeLoss` on the non-independent exchangeable
mixture benchmark (where `meanLevelLoss apeLoss` converges to $2 / 3$ on regime `true` and $4 / 15$
on regime `false`). -/
theorem isLossRatioAsymptoticallyEquivalentWith_ape_mixtureBenchmark :
    IsLossRatioAsymptoticallyEquivalentWith mixtureBenchmarkMeasure apeLoss
      mixtureBenchmarkX mixtureBenchmarkY 1 := by
  rw [isLossRatioAsymptoticallyEquivalentWith_def, ← inv_one]
  refine (isAsymptoticallyEquivalentWith_iff_ratio_of_ae_tendsto_pos_level zero_lt_one ?_).mp
    ((isLossAsymptoticallyEquivalentWith_def _ _ _ _ _).mp
      isLossAsymptoticallyEquivalentWith_ape_mixtureBenchmark)
  refine ae_mixtureBenchmark_of_slices ?_ ?_
  · filter_upwards [ae_tendsto_benchmark_coord_avg
      (fun p ↦ |(if p.1 then (3 : ℝ) else 1) - (if p.2 then 3 else 1)| / (if p.2 then 3 else 1))
      (2 / 3) (by norm_num)] with x hx
    exact ⟨2 / 3, by norm_num, hx.congr fun _ ↦ by
      simp only [meanLevelLoss_def, totalLevelLoss_def, apeLoss_def,
        mixtureBenchmarkX_def, mixtureBenchmarkY_def, ↓reduceIte]⟩
  · filter_upwards [ae_tendsto_benchmark_coord_avg
      (fun p ↦ |(if p.1 then (5 / 2 : ℝ) else 3 / 2) - (if p.2 then 5 / 2 else 3 / 2)| /
        (if p.2 then 5 / 2 else 3 / 2)) (4 / 15) (by norm_num)] with x hx
    exact ⟨4 / 15, by norm_num, hx.congr fun _ ↦ by
      simp only [meanLevelLoss_def, totalLevelLoss_def, apeLoss_def,
        mixtureBenchmarkX_def, mixtureBenchmarkY_def, Bool.false_eq_true, ↓reduceIte]⟩

/-- Non-degenerate two-realization stochastic benchmark instantiating both
`ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio` and `ae_eventually_meanShareLoss_lt_of_levelLoss`
on `benchmarkMeasure` with `absDiffLoss`, comparing `benchmarkOutlierY` (mean level loss
$\to 0$) against `benchmarkY` (mean level loss $\to 1$) relative to `benchmarkX`. -/
theorem ae_tendsto_shareLoss_ratio_and_ranking_benchmark :
    (∀ᵐ ω ∂benchmarkMeasure, Tendsto (fun n : ℕ ↦
      meanShareLoss absDiffLoss benchmarkOutlierY benchmarkX n ω /
        meanShareLoss absDiffLoss benchmarkY benchmarkX n ω -
      meanLevelLoss absDiffLoss benchmarkOutlierY benchmarkX n ω /
        meanLevelLoss absDiffLoss benchmarkY benchmarkX n ω) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂benchmarkMeasure, ∀ᶠ n : ℕ in atTop,
      meanShareLoss absDiffLoss benchmarkOutlierY benchmarkX n ω <
        meanShareLoss absDiffLoss benchmarkY benchmarkX n ω) := by
  have h₁ := isScaledLossAsymptoticallyEquivalentWith_absDiff zero_lt_two
    (fun i ↦ (cesaroRegularityAssumptions_benchmarkOutlier.nonneg i).mono fun _ h ↦ h.symm)
    (cesaroRegularityAssumptions_benchmarkOutlier.stable_means.mono fun _ h ↦ h.symm)
  have h₂ := isScaledLossAsymptoticallyEquivalentWith_absDiff zero_lt_two
    (fun i ↦ Eventually.of_forall fun ω ↦
      ⟨by linarith [(benchmarkXY_bounds i ω).2.2.1], by linarith [(benchmarkXY_bounds i ω).1]⟩)
    (ae_tendsto_partialSum_benchmarkY.and ae_tendsto_partialSum_benchmarkX)
  have hL₁_eq : ∀ {n : ℕ}, 0 < n → ∀ ω,
      meanLevelLoss absDiffLoss benchmarkOutlierY benchmarkX n ω = (n : ℝ)⁻¹ := fun hn ω ↦ by
    simp only [meanLevelLoss_def, totalLevelLoss_def, absDiffLoss_def]
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [benchmarkOutlierY_of_ne hi])
      (fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0)]
    simp [benchmarkOutlierY_zero]
  have hL₂_lim : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ meanLevelLoss absDiffLoss benchmarkY benchmarkX n ω) atTop (𝓝 1) :=
    (ae_tendsto_benchmark_coord_avg
      (fun p ↦ |(if p.2 then (3 : ℝ) else 1) - (if p.1 then 3 else 1)|) 1 (by norm_num)).mono
      fun _ hω ↦ hω.congr fun _ ↦ by
        simp only [meanLevelLoss_def, totalLevelLoss_def, absDiffLoss_def,
          benchmarkX_def, benchmarkY_def]
  have hL₂_low : ∀ᵐ ω ∂benchmarkMeasure, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ meanLevelLoss absDiffLoss benchmarkY benchmarkX n ω :=
    hL₂_lim.mono fun _ hω ↦ ⟨1 / 2, by norm_num,
      ((tendsto_order.mp hω).1 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le⟩
  have hL₁_bdd : ∀ᵐ ω ∂benchmarkMeasure, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      |meanLevelLoss absDiffLoss benchmarkOutlierY benchmarkX n ω| ≤ C :=
    Eventually.of_forall fun ω ↦ ⟨1, zero_lt_one, (eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [hL₁_eq hn, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  have hrank : ∀ᵐ ω ∂benchmarkMeasure, ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      meanLevelLoss absDiffLoss benchmarkOutlierY benchmarkX n ω /
        meanLevelLoss absDiffLoss benchmarkY benchmarkX n ω ≤ 1 - δ :=
    hL₂_lim.mono fun ω hω ↦ ⟨1 / 2, by norm_num, by
      filter_upwards [eventually_ge_atTop 4, (tendsto_order.mp hω).1 (1 / 2) (by norm_num)]
        with n hn hL₂n
      rw [hL₁_eq (by omega)]
      have hinv : (n : ℝ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hn)
      calc (n : ℝ)⁻¹ / meanLevelLoss absDiffLoss benchmarkY benchmarkX n ω
          ≤ (1 / 4) / (1 / 2) := (div_le_div_of_nonneg_right hinv (by linarith)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL₂n.le)
        _ = 1 - 1 / 2 := by norm_num⟩
  exact ⟨ae_tendsto_shareLoss_ratio_sub_levelLoss_ratio h₁ h₂ hL₂_low hL₁_bdd,
    ae_eventually_meanShareLoss_lt_of_levelLoss h₁ h₂ hL₂_low hL₁_bdd hrank⟩

end ExchangeableDeFinettiAndBenchmarks

end Papers.arxiv_2511_14812

