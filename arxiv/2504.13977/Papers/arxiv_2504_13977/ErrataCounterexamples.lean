module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.PolyApproximation
public import Papers.arxiv_2504_13977.GoodnessOfFit
public import Papers.arxiv_2504_13977.HomogeneitySimpleUpper
public import Papers.arxiv_2504_13977.HomogeneitySimple
public import Papers.arxiv_2504_13977.HomogeneityComposite

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Counterexamples for Source Discrepancies

Concrete, compiling counterexamples on the canonical carriers of Lucas Kania, Larry Wasserman,
and Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`),
witnessing the exact discrepancies documented across the formalization modules.

## Main declarations

* Polynomial and divergence inequalities: `erratum_uniform_approx_by_Bernstein_unnormalized`,
  `erratum_abstract_chi2_bound_missing_zero`, `erratum_tvbound_ext_missing_sqrt`,
  `erratum_bernstein_deviation_middle`.
* Kravchuk variance bounds (`sec:1stKravchuk`, `sec:2ndKravchuk`):
  `erratum_kravchuk1_variance_signed_delta`, `erratum_kravchuk2_variance_binomial_self_factor`,
  `erratum_kravchuk2_variance_quad_coeff`.
* Homogeneity reduction and simple-null rates: `erratum_reduction_ext_missing_half`,
  `erratum_meanTestRaw_negative_d1`, `erratum_random_effects_homogeneity_max_and_t1`.
* Composite minimax rate, discrete quantile exceedance, and auxiliary proof steps:
  `erratum_global_minimax_rates_homogeneity_large_t`, `erratum_gof_proof_steps`,
  `erratum_weak_quantile_test_and_zero_variance`.

## Source correspondence

* `\label{lemma:uniform_approx_by_Bernstein}` (lines 928–940):
  `erratum_uniform_approx_by_Bernstein_unnormalized`.
* `\label{lemma:abstract_chi2_bound}` (lines 722–726): `erratum_abstract_chi2_bound_missing_zero`.
* `\label{lemma:tvbound_ext}` (eq. 696): `erratum_tvbound_ext_missing_sqrt`.
* `\label{prop:bernstein_deviation}` (eq. 751): `erratum_bernstein_deviation_middle`.
* `\label{sec:1stKravchuk}` (eq. 800) and `\label{sec:2ndKravchuk}` (eqs. 825, 834–836):
  `erratum_kravchuk1_variance_signed_delta`, `erratum_kravchuk2_variance_binomial_self_factor`,
  `erratum_kravchuk2_variance_quad_coeff`.
* `\label{lemma:reduction_ext}` (eq. 1303): `erratum_reduction_ext_missing_half`.
* `\label{eq:1stmoment_test}` (line 470): `erratum_meanTestRaw_negative_d1`.
* `\label{lemma:RandomEffectsHomogeneityTesting}` (lines 498–508):
  `erratum_random_effects_homogeneity_max_and_t1`.
* `\label{lemma:global_minimax_rates_homogeneity}` (eqs. 1816, 1833):
  `erratum_global_minimax_rates_homogeneity_large_t`.
* Line 526, eq. 1258, and lines 1473–1479: `erratum_gof_proof_steps`.
* `\label{eq:w1_plugin_test}` (line 295) and `\label{mean_difference_dominates_std}`
  (eqs. 1016, 1020, 1024): `erratum_weak_quantile_test_and_zero_variance`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory InformationTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

/-! ### Polynomial Approximation and Divergence Inequalities -/

/-- Counterexample for `\label{lemma:uniform_approx_by_Bernstein}` (lines 928–940) without a
basepoint normalization such as `f 0 = 0` or `f (1 / 2) = 0`: for `t = 4`, `k = 2`, and the
constant `1`-Lipschitz function `f := fun _ ↦ 3`, every Bernstein expansion with coefficients
bounded by `1` has value at most `1` on `[0, 1]`, leaving uniform error at least
`2 > 1 = 2 / √4`. -/
theorem erratum_uniform_approx_by_Bernstein_unnormalized :
    ∃ (t k : ℕ) (f : unitInterval → ℝ),
      1 ≤ t ∧ k ≤ t ∧ (k : ℝ) = Real.sqrt t ∧ LipschitzWith 1 f ∧
      ¬ ∃ c : Fin (t + 1) → ℝ, (∀ j, |c j| ≤ 1) ∧
        ∀ x : unitInterval,
          |f x - ∑ j : Fin (t + 1), c j * bernsteinBasis t j (x : ℝ)| ≤ 2 / Real.sqrt t := by
  refine ⟨4, 2, fun _ ↦ 3, by omega, by omega, ?_, (LipschitzWith.const 3).weaken (by simp), ?_⟩
  · simp only [Nat.cast_ofNat]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rintro ⟨c, hc, hbound⟩
    have h0 := hbound 0
    have hsum_le : ∑ j : Fin 5, c j * bernsteinBasis 4 j ((0 : unitInterval) : ℝ) ≤ 1 := by
      have hterm (j : Fin 5) :
          c j * bernsteinBasis 4 j ((0 : unitInterval) : ℝ) ≤
            1 * bernsteinBasis 4 j ((0 : unitInterval) : ℝ) :=
        mul_le_mul_of_nonneg_right ((le_abs_self (c j)).trans (hc j))
          (bernsteinBasis_nonneg 4 j (0 : unitInterval).2.1 (0 : unitInterval).2.2)
      refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
      simp_rw [one_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ bernsteinBasis 4 j ((0 : unitInterval) : ℝ)),
        Nat.range_succ_eq_Iic]
      exact sum_bernsteinBasis_Iic 4 ((0 : unitInterval) : ℝ)
    have hsqrt : (2 : ℝ) / Real.sqrt 4 = 1 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hge : (2 : ℝ) ≤ |3 - ∑ j : Fin 5, c j * bernsteinBasis 4 j ((0 : unitInterval) : ℝ)| :=
      (le_abs_self _).trans' (by linarith)
    linarith [h0, hsqrt, hge]

/-- Counterexample for `\label{lemma:abstract_chi2_bound}` (lines 722–726) when `j = 0` is omitted
from the lower bound hypothesis `1 ≤ j ≤ t`: for `t = 1`, `p = 1 / 2`, `C = 2`,
`π₀ = diracMixing 1`, and `π₁ = diracMixing 0`, the bound holds for `1 ≤ j ≤ 1`, yet both
`chiSqDiv (marginalMeasure 1 π₀) (marginalMeasure 1 π₁)` and
`chiSqDiv (marginalMeasure 1 π₁) (marginalMeasure 1 π₀)` equal `⊤`. -/
theorem erratum_abstract_chi2_bound_missing_zero :
    ∃ (t : ℕ) (p C : ℝ) (π₀ π₁ : MixingDist),
      0 < p ∧ p < 1 ∧ 0 < C ∧
      (∀ j ∈ Finset.Icc 1 t, C⁻¹ * bernsteinBasis t j p ≤ expectedFingerprint t π₀ j) ∧
      chiSqDiv (marginalMeasure t π₀) (marginalMeasure t π₁) = ⊤ ∧
      chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) = ⊤ := by
  refine ⟨1, 1 / 2, 2, diracMixing 1, diracMixing 0, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · intro j hj
    have hj1 : j = 1 := by have := Finset.mem_Icc.mp hj; omega
    subst hj1
    rw [expectedFingerprint_dirac, bernsteinBasis_apply, bernsteinBasis_apply]
    norm_num [Nat.choose]
  · refine chiSqDiv_of_not_ac fun hac ↦ ?_
    have h0 : marginalMeasure 1 (diracMixing 0) {1} = 0 := by
      have hr : (marginalMeasure 1 (diracMixing 0)).real {1} = 0 := by
        rw [marginalMeasure_real_singleton, expectedFingerprint_dirac, bernsteinBasis_apply]
        norm_num [Nat.choose]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
      exact hr.resolve_right (measure_ne_top _ _)
    have h1 := hac h0
    have hr1 : (marginalMeasure 1 (diracMixing 1)).real {1} = 0 := by
      rw [measureReal_def, h1, ENNReal.toReal_zero]
    rw [marginalMeasure_real_singleton, expectedFingerprint_dirac, bernsteinBasis_apply] at hr1
    norm_num [Nat.choose] at hr1
  · refine chiSqDiv_of_not_ac fun hac ↦ ?_
    have h0 : marginalMeasure 1 (diracMixing 1) {0} = 0 := by
      have hr : (marginalMeasure 1 (diracMixing 1)).real {0} = 0 := by
        rw [marginalMeasure_real_singleton, expectedFingerprint_dirac, bernsteinBasis_apply]
        norm_num [Nat.choose]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr
      exact hr.resolve_right (measure_ne_top _ _)
    have h1 := hac h0
    have hr1 : (marginalMeasure 1 (diracMixing 0)).real {0} = 0 := by
      rw [measureReal_def, h1, ENNReal.toReal_zero]
    rw [marginalMeasure_real_singleton, expectedFingerprint_dirac, bernsteinBasis_apply] at hr1
    norm_num [Nat.choose] at hr1

/-- Counterexample for `\label{lemma:tvbound_ext}` (eq. 696) missing the square root on
`momentDist`: at `p = 1 / 2`, `t = 2`, `π₁ = diracMixing 1`, and `π₀ = diracMixing 0`, we have
`momentDist 2 (1 / 2) π₁ π₀ = 8`, so the unrooted LHS equals `2 > 1 ≥ probTvDist`. -/
theorem erratum_tvbound_ext_missing_sqrt :
    ∃ (p : ℝ) (t : ℕ) (π₁ π₀ : MixingDist), 0 < p ∧ p < 1 ∧
      probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) <
        Real.sqrt (min (p ^ t) ((1 - p) ^ t)) * momentDist t p π₁ π₀ / 2 := by
  refine ⟨1 / 2, 2, diracMixing 1, diracMixing 0, by norm_num, by norm_num, ?_⟩
  have hmd : momentDist 2 (1 / 2) (diracMixing 1) (diracMixing 0) = 8 := by
    rw [momentDist_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    simp only [centeredMoment_def, diracMixing_coe, integral_dirac, Set.Icc.coe_one,
      Set.Icc.coe_zero, muVal_apply]
    norm_num [Nat.choose]
  have hsqrt : Real.sqrt (min ((1 / 2 : ℝ) ^ 2) ((1 - 1 / 2 : ℝ) ^ 2)) = 1 / 2 := by
    rw [show min ((1 / 2 : ℝ) ^ 2) ((1 - 1 / 2 : ℝ) ^ 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have htv : probTvDist (marginalMeasure 2 (diracMixing 1))
      (marginalMeasure 2 (diracMixing 0)) ≤ 1 := probTvDist_le_one _ _
  rw [hsqrt, hmd]
  linarith

/-- Counterexample for the middle inequality in `\label{prop:bernstein_deviation}` (eq. 751),
witnessed at `t = 3`, `j = 2`, `p = 1 / 9`, `u = 2 / 9` (`19 / 8 < 5 / 2`). -/
theorem erratum_bernstein_deviation_middle :
    ∃ (t j : ℕ) (p u : ℝ), 0 < p ∧ p ≤ 1 / 2 ∧ j ≤ t ∧ 0 ≤ u ∧ u ≤ 1 ∧
      (1 + ((1 - p) / p) ^ ((j : ℝ) / (t : ℝ)) * |u - p| / (1 - p)) ^ t - 1 <
        |bernsteinBasis t j u / bernsteinBasis t j p - 1| :=
  bernstein_deviation_middle_counterexample

/-! ### Kravchuk Variance Errata (`sec:1stKravchuk`, `sec:2ndKravchuk`) -/

/-- Counterexample for eq. (800) (`\label{sec:1stKravchuk}`) omitting absolute values around
`Δ = q - p`: at `t = 1`, `q = 1 / 4`, `p = 3 / 4`, the signed expression evaluates to `-9 / 16`
while `Var_{Bin(1, 1/4)}[K̃_1(X, 3/4, 1)] = 3 / 16`. -/
theorem erratum_kravchuk1_variance_signed_delta :
    ∃ (t : ℕ) (q : unitInterval) (p : ℝ),
      1 ≤ t ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ 0 < p ∧ p < 1 ∧
      muVal p / (t : ℝ) + ((q : ℝ) - p) / (t : ℝ) - ((q : ℝ) - p) ^ 2 / (t : ℝ) <
        variance (fun x ↦ normKrawtchouk 1 x p t) (ProbabilityTheory.binomial t q) := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  refine ⟨1, q, 3 / 4, by omega, by norm_num [q], by norm_num [q], by norm_num, by norm_num, ?_⟩
  rw [(kravchuk1_variance_binomial (by omega) q (3 / 4)).1, muVal_apply, muVal_apply]
  norm_num [q]

/-- Counterexample for eq. (825) (`\label{sec:2ndKravchuk}`) omitting the factor `2` in
`2 * μ_p^2 / ((t - 1) * t)`: at `t = 2` and `p = 1 / 2`, the self-variance equals `1 / 16` rather
than `1 / 32`. -/
theorem erratum_kravchuk2_variance_binomial_self_factor :
    ∃ (t : ℕ) (p : unitInterval), 2 ≤ t ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      variance (fun x ↦ normKrawtchouk 2 x (p : ℝ) t) (ProbabilityTheory.binomial t p) ≠
        muVal (p : ℝ) ^ 2 / (((t : ℝ) - 1) * (t : ℝ)) := by
  refine ⟨2, halfPoint, by omega, by norm_num, by norm_num, ?_⟩
  rw [kravchuk2_variance_binomial_self (by omega) halfPoint, muVal_halfPoint]
  norm_num

/-- Counterexample for eqs. (834)–(836) (`\label{sec:2ndKravchuk}`) with signed `Δ` and factor `2`
in place of `4` on `1 / t^2 + μ_p / t`: at `t = 2`, `q = 1 / 4`, `p = 1 / 2`, the claimed upper
bound evaluates to `-13 / 256` while `Var_{Bin(2, 1/4)}[K̃_2(X, 1/2, 2)] = 15 / 256`. -/
theorem erratum_kravchuk2_variance_quad_coeff :
    ∃ (t : ℕ) (q : unitInterval) (p : ℝ),
      2 ≤ t ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ 0 < p ∧ p < 1 ∧
      4 * muVal p ^ 2 / (t : ℝ) ^ 2 + 8 * muVal p * ((q : ℝ) - p) / (t : ℝ) ^ 2 +
        2 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) * ((q : ℝ) - p) ^ 2 +
        4 * ((q : ℝ) - p) ^ 3 / (t : ℝ) - 2 * ((q : ℝ) - p) ^ 4 / (t : ℝ) <
        variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q) := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  refine ⟨2, q, (halfPoint : ℝ), by omega, by norm_num [q], by norm_num [q],
    by norm_num, by norm_num, ?_⟩
  rw [(kravchuk2_variance_binomial_eq (by omega) q (halfPoint : ℝ)).2, muVal_halfPoint]
  norm_num [q]

/-! ### Reduction Extension and Simple-Null Homogeneity Errata -/

/-- Counterexample for `\label{lemma:reduction_ext}` (eq. 1303) claiming `W_1(π̃, π₀) ≥ ε` rather
than `ε / 2`: at `δ = 1 / 4`, `p₀ = 0`, odd sample size `n = 2 * 192 + 1 = 385`,
`ε = reductionConst (1 / 4) / n = 192 / 385`, and `π = (1 / 2) δ_0 + (1 / 2) δ_{2ε}`,
all hypotheses of `\label{lemma:reduction_ext}` hold, yet by odd-`n` `Bin(n, 1 / 2)` symmetry
the empirical event `{p | ε ≤ W_1(π̃(p), δ_0)}` has probability `1 / 2 < 3 / 4 = 1 - δ`. -/
theorem erratum_reduction_ext_missing_half :
    ∃ (m : ℕ) (δ : ℝ) (p₀ : unitInterval) (π : MixingDist) (ε : ℝ),
      let n := 2 * m + 1
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ bobkovConstant (diracMixing p₀) = 0 ∧
      reductionConst δ * (bobkovConstant (diracMixing p₀) / Real.sqrt n + 1 / (n : ℝ)) ≤ ε ∧
      ε ≤ w1Dist π (diracMixing p₀) ∧
      (Measure.pi fun _ : Fin n ↦ (π : Measure unitInterval)).real
        {p | ε ≤ w1Dist (empiricalMixingMeasure p) (diracMixing p₀)} < 1 - δ := by
  let q : unitInterval := ⟨384 / 385, by norm_num, by norm_num⟩
  let π : MixingDist := twoPointEqualMixing 0 q
  refine ⟨192, 1 / 4, 0, π, 192 / 385, by norm_num, by norm_num, by norm_num,
    bobkovConstant_dirac 0, ?_, ?_, ?_⟩
  · have hC : reductionConst (1 / 4) = 192 := by
      rw [reductionConst_def, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num),
        show 2 * Real.sqrt 3 * (2 + 1 / (1 / 2 : ℝ)) = 8 * Real.sqrt 3 by ring,
        mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [bobkovConstant_dirac, hC]
    norm_num
  · rw [show π = twoPointEqualMixing 0 q from rfl, w1Dist_twoPointEqualMixing_dirac]
    norm_num [q]
  · change (Measure.pi fun _ : Fin 385 ↦ (π : Measure unitInterval)).real
      {p | (192 / 385 : ℝ) ≤ w1Dist (empiricalMixingMeasure p) (diracMixing 0)} < 1 - 1 / 4
    let μn : Measure (Fin 385 → unitInterval) :=
      Measure.pi fun _ : Fin 385 ↦ (π : Measure unitInterval)
    let A : Set (Fin 385 → unitInterval) :=
      {p | (192 / 385 : ℝ) ≤ w1Dist (empiricalMixingMeasure p) (diracMixing 0)}
    have hA_meas : MeasurableSet A :=
      (measurable_w1Dist_empiricalMixingMeasure (diracMixing 0)) measurableSet_Ici
    let φ : unitInterval → unitInterval := fun u ↦ if u = 0 then q else 0
    have hq0 : q ≠ 0 := by
      intro h
      have hc := congrArg Subtype.val h
      norm_num [q] at hc
    have hφ_meas : Measurable φ :=
      Measurable.ite (measurableSet_singleton (0 : unitInterval)) measurable_const measurable_const
    have hπ_map : (π : Measure unitInterval).map φ = (π : Measure unitInterval) := by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply hφ_meas hs]
      change (twoPointEqualMixing 0 q : Measure unitInterval) (φ ⁻¹' s) =
        (twoPointEqualMixing 0 q : Measure unitInterval) s
      rw [twoPointEqualMixing_coe, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ (hφ_meas hs), Measure.dirac_apply' _ (hφ_meas hs),
        Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
      have hφ0s : (0 : unitInterval) ∈ φ ⁻¹' s ↔ q ∈ s := by simp [φ]
      have hφqs : q ∈ φ ⁻¹' s ↔ (0 : unitInterval) ∈ s := by simp [φ, hq0]
      by_cases h0s : (0 : unitInterval) ∈ s <;> by_cases hqs : q ∈ s <;>
        simp [h0s, hqs, hφ0s, hφqs]
    let Φ : (Fin 385 → unitInterval) → (Fin 385 → unitInterval) := fun p i ↦ φ (p i)
    have hΦ_meas : Measurable Φ :=
      measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    have hμn_map : μn.map Φ = μn := by
      dsimp only [μn, Φ]
      rw [Measure.pi_map_pi fun _ ↦ hφ_meas.aemeasurable]
      simp_rw [hπ_map]
    have hae_π : ∀ᵐ u : unitInterval ∂(π : Measure unitInterval), u = 0 ∨ u = q := by
      rw [ae_iff]
      have hnull_set : {u : unitInterval | ¬ (u = 0 ∨ u = q)} = ({0, q} : Set unitInterval)ᶜ := by
        ext u; simp
      have hnull_meas : MeasurableSet ({0, q} : Set unitInterval)ᶜ :=
        ({0, q} : Set unitInterval).toFinite.measurableSet.compl
      rw [hnull_set]
      change (twoPointEqualMixing 0 q : Measure unitInterval) ({0, q} : Set unitInterval)ᶜ = 0
      rw [twoPointEqualMixing_coe, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hnull_meas, Measure.dirac_apply' _ hnull_meas]
      simp
    have hae_supp : ∀ᵐ p : Fin 385 → unitInterval ∂μn, ∀ i : Fin 385, p i = 0 ∨ p i = q :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin 385 ↦ (π : Measure unitInterval)) i).map_eq.symm ▸
          hae_π)
    have hw_emp (p : Fin 385 → unitInterval) :
        w1Dist (empiricalMixingMeasure p) (diracMixing 0) =
          (385 : ℝ)⁻¹ * ∑ i : Fin 385, (p i : ℝ) := by
      rw [w1Dist_dirac_eq, empiricalMixingMeasure_def]
      have hpt : (fun u : unitInterval ↦ |(u : ℝ) - ((0 : unitInterval) : ℝ)|) =
          fun u : unitInterval ↦ (u : ℝ) := funext fun u ↦ by
        rw [Set.Icc.coe_zero, sub_zero, abs_of_nonneg u.2.1]
      rw [hpt, TauCeti.Probability.integral_empiricalMeasureOfFintype
        continuous_subtype_val.stronglyMeasurable, Fintype.card_fin, smul_eq_mul]
      norm_num
    have hae_compl : (Φ ⁻¹' A : Set (Fin 385 → unitInterval)) =ᵐ[μn] Aᶜ := by
      filter_upwards [hae_supp] with p hp
      have hsum_add :
          w1Dist (empiricalMixingMeasure (Φ p)) (diracMixing 0) +
            w1Dist (empiricalMixingMeasure p) (diracMixing 0) = 384 / 385 := by
        rw [hw_emp, hw_emp, ← mul_add, ← Finset.sum_add_distrib]
        have hterm (i : Fin 385) : (Φ p i : ℝ) + (p i : ℝ) = 384 / 385 := by
          rcases hp i with hi0 | hiq
          · simp [Φ, φ, hi0, q]
          · simp [Φ, φ, hiq, hq0, q]
        simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        norm_num
      have hne_half : w1Dist (empiricalMixingMeasure p) (diracMixing 0) ≠ 192 / 385 := by
        rw [hw_emp]
        let k : ℕ := (Finset.univ.filter fun i : Fin 385 ↦ p i = q).card
        have hsum_k : ∑ i : Fin 385, (p i : ℝ) = (k : ℝ) * (384 / 385) := by
          have hpt (i : Fin 385) :
              (p i : ℝ) = if p i = q then (384 / 385 : ℝ) else 0 := by
            rcases hp i with hi0 | hiq
            · rw [hi0]
              simp [hq0.symm]
            · simp [hiq, q]
          simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            nsmul_eq_mul]
          rfl
        rw [hsum_k]
        intro heq
        have h2k : (2 * k : ℝ) = 385 := by linarith
        have h2kN : 2 * k = 385 := by exact_mod_cast h2k
        omega
      simp only [Set.mem_preimage, Set.mem_compl_iff, A, Set.mem_ofPred_eq]
      rcases lt_or_gt_of_ne hne_half with hlt | hgt <;> constructor <;> intro h <;>
        linarith [hsum_add]
    have hpre_eq : μn.real (Φ ⁻¹' A) = μn.real A := by
      rw [measureReal_def, ← Measure.map_apply hΦ_meas hA_meas, hμn_map]; rfl
    have hcompl_eq : μn.real (Φ ⁻¹' A) = 1 - μn.real A := by
      rw [measureReal_def, measure_congr hae_compl, ← measureReal_def,
        probReal_compl_eq_one_sub hA_meas]
    have hhalf : μn.real A = 1 / 2 := by linarith
    change μn.real A < 1 - 1 / 4
    linarith

/-- Counterexample for the one-sided mean test `meanTestRaw` (`\label{eq:1stmoment_test}`,
line 470; `\label{lemma:t1homogeneity}`, line 1386): at `p₀ = 1`, `meanTestRaw n t 1 α` is valid at
level `α` yet attains Type II error `1` at separation `ε = 1` for all `n ≥ 1`, `t ≥ 1`, and
`0 < α < 1`. -/
theorem erratum_meanTestRaw_negative_d1 {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ValidTest n t {diracMixing 1} α (meanTestRaw n t 1 α) ∧
      testRisk n t (meanTestRaw n t 1 α) (diracMixing 1) 1 = 1 :=
  ⟨meanTestRaw_valid 1 hα₀, meanTestRaw_risk_one_at_one hn ht hα₀ hα₁⟩

/-- Counterexamples for `\label{lemma:RandomEffectsHomogeneityTesting}` (lines 498–508):
1. At `t = 1` and `p₀ = halfPoint`, `π₁ = twoPointEqualMixing 0 1` satisfies
   `w1Dist π₁ (diracMixing halfPoint) = 1 / 2` and `marginalMeasure 1 π₁ = marginalMeasure 1
   (diracMixing halfPoint)`, so `1 / 2 ≤ localCriticalSeparation n 1 α β (diracMixing halfPoint)`
   for all `n`, `0 ≤ α`, `0 ≤ β` with `α + β < 1` (ruling out `→ 0` rates at `t = 1`).
2. At `t = 2` and `p₀ = halfPoint`, `localCriticalSeparation n 2 (1 / 4) (1 / 4)
   (diracMixing halfPoint)` drops strictly below `c * muVal (halfPoint : ℝ)` for every `c > 0`
   at large `n`, showing `min` rather than `max` governs eq. (503). -/
theorem erratum_random_effects_homogeneity_max_and_t1 :
    (w1Dist (twoPointEqualMixing 0 1) (diracMixing halfPoint) = 1 / 2 ∧
      marginalMeasure 1 (twoPointEqualMixing 0 1) = marginalMeasure 1 (diracMixing halfPoint) ∧
      ∀ (n : ℕ) {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β < 1 →
        (1 / 2 : ℝ) ≤ localCriticalSeparation n 1 α β (diracMixing halfPoint)) ∧
    (∀ c : ℝ, 0 < c → ∃ n : ℕ, 1 ≤ n ∧
      localCriticalSeparation n 2 (1 / 4) (1 / 4) (diracMixing halfPoint) <
        c * muVal (halfPoint : ℝ)) := by
  have hw : w1Dist (twoPointEqualMixing 0 1) (diracMixing halfPoint) = 1 / 2 := by
    rw [w1Dist_twoPointEqualMixing_dirac]
    norm_num
  have hmarg :
      marginalMeasure 1 (twoPointEqualMixing 0 1) = marginalMeasure 1 (diracMixing halfPoint) := by
    refine Measure.ext_of_singleton fun j ↦ ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure 1 (twoPointEqualMixing 0 1)) {j}),
      ← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure 1 (diracMixing halfPoint)) {j}),
      ← measureReal_def, ← measureReal_def, marginalMeasure_real_singleton,
      marginalMeasure_real_singleton, expectedFingerprint_def, integral_twoPointEqualMixing,
      expectedFingerprint_dirac]
    rcases j with _ | _ | j
    · rw [bernsteinBasis_apply, bernsteinBasis_apply, bernsteinBasis_apply]
      norm_num [Nat.choose]
    · rw [bernsteinBasis_apply, bernsteinBasis_apply, bernsteinBasis_apply]
      norm_num [Nat.choose]
    · rw [bernsteinBasis_of_gt (by omega), bernsteinBasis_of_gt (by omega),
        bernsteinBasis_of_gt (by omega)]
      norm_num
  refine ⟨⟨hw, hmarg, ?_⟩, ?_⟩
  · intro n α β hα hβ hαβ
    have hiid :
        iidMarginalMeasure n 1 (diracMixing halfPoint) =
          iidMarginalMeasure n 1 (twoPointEqualMixing 0 1) := by
      rw [iidMarginalMeasure_def, iidMarginalMeasure_def, hmarg]
    have htv :
        probTvDist (iidMarginalMeasure n 1 (diracMixing halfPoint))
          (iidMarginalMeasure n 1 (twoPointEqualMixing 0 1)) < 1 - (α + β) := by
      rw [hiid, probTvDist_self]
      linarith
    exact hw ▸ lecam_lb_prod hα hβ htv
  · intro c hc
    obtain ⟨_, c₂, _, hc₂, hthm⟩ :=
      random_effects_homogeneity_testing (α := 1 / 4) (β := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let M : ℝ := 4 * c₂ / c
    obtain ⟨n, hn_gt⟩ := exists_nat_gt (max (1 : ℝ) (max M ((2 * c₂ / c) ^ 4)))
    have hn1 : 1 ≤ n := by
      have h1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn_gt
      exact_mod_cast h1.le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hM_lt : M < (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn_gt
    have hpow_lt : (2 * c₂ / c) ^ 4 < (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn_gt
    have hn_quarter : 2 * c₂ / c < (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpos : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
      have hpow4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 hpos.le (hpow4.symm ▸ hpow_lt)
    have h1n_lt : c₂ * (1 / (n : ℝ)) < c * (1 / 4) := by
      rw [mul_one_div, div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ hc).mp hM_lt
      linarith
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrate_lt :
        c₂ * (Real.sqrt (1 / 4) / (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4))) < c * (1 / 4) := by
      have hsqrt_mu : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsqrt_mu]
      have hden_pos : 0 < Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hden_gt : 2 * c₂ / c < Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4) :=
        hn_quarter.trans_le (le_mul_of_one_le_left (Real.rpow_nonneg hn_pos.le _) hsqrt2)
      have h1 : 2 * c₂ < c * (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
        linarith [(div_lt_iff₀ hc).mp hden_gt]
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      linarith
    have hbound := (hthm n hn1 2 (by omega) halfPoint).2.2.1
    rw [muVal_halfPoint] at hbound ⊢
    have hmax_lt :
        c₂ * max (1 / (n : ℝ))
          (min (1 / 4 : ℝ) (Real.sqrt (1 / 4) / (Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4)))) <
          c * (1 / 4) := by
      rw [mul_max_of_nonneg _ _ hc₂.le]
      exact max_lt h1n_lt ((mul_le_mul_of_nonneg_left (min_le_right _ _) hc₂.le).trans_lt hrate_lt)
    exact ⟨n, hn1, hbound.trans_lt hmax_lt⟩

/-! ### Composite Homogeneity Rate and Auxiliary Proof-Step Errata -/

/-- Counterexamples for `\label{lemma:global_minimax_rates_homogeneity}` (eqs. 1816 and 1833):
1. For any `0 < α < 1`, `0 < β` with `α + β < 1`, and any `c > 0`, `rangeTest` separates point
   masses faster than `c * max (1 / √n) (1 / (√t * n^{1/4}))` when `t` grows much faster than `n`.
2. In eq. (1833), the binomial normalization `(1 / 4) * (1 / (1 / 2 - γ)) ^ n + (1 / 4) *
   (1 / (1 / 2 + γ)) ^ n` grows at least as `2 ^ (n - 1)` for all `n ≥ 1` and `γ ∈ (0, 1 / 2)`. -/
theorem erratum_global_minimax_rates_homogeneity_large_t :
    (∀ α β c : ℝ, 0 < α → α < 1 → 0 < β → α + β < 1 → 0 < c →
      ∃ n t : ℕ, 1 ≤ n ∧ 2 ≤ t ∧
        compositeCriticalSeparation n t α β pointMassSet <
          c * max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4)))) ∧
    (∀ (n : ℕ) (γ : ℝ), 1 ≤ n → 0 < γ → γ < 1 / 2 →
      (2 : ℝ) ^ (n - 1) ≤
        (1 / 4 : ℝ) * (1 / (1 / 2 - γ)) ^ n + (1 / 4 : ℝ) * (1 / (1 / 2 + γ)) ^ n) := by
  refine ⟨rangeTest_disproves_n_inv_sqrt_rate, fun n γ hn hγ0 hγ1 ↦ ?_⟩
  have h1m : 0 < 1 - 2 * γ := by linarith
  have h1p : 0 < 1 + 2 * γ := by linarith
  let a : ℝ := (1 / (1 - 2 * γ)) ^ n
  let b : ℝ := (1 / (1 + 2 * γ)) ^ n
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have hab_ge : 1 ≤ a * b := by
    have hprod : (1 - 2 * γ) * (1 + 2 * γ) ≤ 1 := by nlinarith [sq_nonneg γ]
    have hprod_pos : 0 < (1 - 2 * γ) * (1 + 2 * γ) := mul_pos h1m h1p
    have hinv : 1 ≤ 1 / ((1 - 2 * γ) * (1 + 2 * γ)) := (one_le_div hprod_pos).mpr hprod
    calc (1 : ℝ) = (1 : ℝ) ^ n := (one_pow n).symm
      _ ≤ (1 / ((1 - 2 * γ) * (1 + 2 * γ))) ^ n := pow_le_pow_left₀ zero_le_one hinv n
      _ = a * b := by dsimp only [a, b]; rw [← mul_pow]; congr 1; field_simp [h1m.ne', h1p.ne']
  have hab_sum : 2 ≤ a + b := by
    have hsq : (2 : ℝ) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    exact le_of_sq_le_sq hsq (add_nonneg ha_nn hb_nn)
  have hrew :
      (1 / 4 : ℝ) * (1 / (1 / 2 - γ)) ^ n + (1 / 4 : ℝ) * (1 / (1 / 2 + γ)) ^ n =
        (1 / 4 : ℝ) * (2 : ℝ) ^ n * (a + b) := by
    have h1 : 1 / (1 / 2 - γ) = 2 * (1 / (1 - 2 * γ)) := by field_simp [h1m.ne']
    have h2 : 1 / (1 / 2 + γ) = 2 * (1 / (1 + 2 * γ)) := by field_simp [h1p.ne']
    rw [h1, h2, mul_pow, mul_pow]
    dsimp only [a, b]
    ring
  have h2pow : (2 : ℝ) ^ (n - 1) = (1 / 4 : ℝ) * (2 : ℝ) ^ n * 2 := by
    have hn_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    rw [hn_eq]
    ring
  rw [hrew, h2pow]
  exact mul_le_mul_of_nonneg_left hab_sum (by positivity)

/-- Auxiliary proof-step counterexamples:
1. Line 526 writes `W_1(π, S) = sup_{s ∈ S} W_1(π, s)` while using `inf` (`w1DistToSet`): at
   `π = diracMixing 0`, the supremum over `pointMassSet` is `1` while `w1DistToSet` is `0`.
2. Eq. (1258) bounds `binom(t, m)` by `binom(t, L + 1)` for `L + 1 ≤ m ≤ t`, which fails e.g. at
   `t = 6`, `L = 0`, `m = 2` (`6 < 15`).
3. Lines 1473–1479 claim `(1 - (1 - (α + β)) / n) ^ n - α > β` for all `n ≥ 1`, whereas at `n = 1`
   equality `= β` holds identically. -/
theorem erratum_gof_proof_steps :
    (sSup {r : ℝ | ∃ π₀ ∈ pointMassSet, r = w1Dist (diracMixing 0) π₀} = 1 ∧
      w1DistToSet (diracMixing 0) pointMassSet = 0) ∧
    ((Nat.choose 6 1 : ℝ) < (Nat.choose 6 2 : ℝ)) ∧
    (∀ α β : ℝ, (1 - (1 - (α + β)) / (1 : ℝ)) ^ 1 - α = β) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun α β ↦ by ring⟩
  · let S : Set ℝ := {r : ℝ | ∃ π₀ ∈ pointMassSet, r = w1Dist (diracMixing 0) π₀}
    have hne : S.Nonempty := ⟨0, diracMixing 0, mem_pointMassSet_dirac 0, (w1Dist_self _).symm⟩
    have hw01 : w1Dist (diracMixing 0) (diracMixing 1) = 1 := by
      rw [w1Dist_dirac_eq, diracMixing_coe, integral_dirac]
      norm_num
    refine le_antisymm (csSup_le hne fun _ ⟨_, _, hr⟩ ↦ hr ▸ w1Dist_le_one _ _) ?_
    exact le_csSup ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ w1Dist_le_one _ _⟩
      ⟨diracMixing 1, mem_pointMassSet_dirac 1, hw01.symm⟩
  · exact le_antisymm
      ((w1DistToSet_le (diracMixing 0) (mem_pointMassSet_dirac 0)).trans_eq (w1Dist_self _))
      (w1DistToSet_nonneg _ ⟨diracMixing 0, mem_pointMassSet_dirac 0⟩)
  · norm_num [Nat.choose]

/-- Counterexample for weak `≥` quantile exceedance (`\label{eq:w1_plugin_test}`, line 295;
`\label{mean_difference_dominates_std}`, eq. 1016; Appendices J.2 and L tests) and zero-variance
equality in `\label{mean_difference_dominates_std}` (eqs. 1020, 1024):
1. For any `1 ≤ n`, `1 ≤ t`, and `0 < α < 1`, under the null point mass `π₀ = diracMixing 0`
   (`P₀ = iidMarginalMeasure n t (diracMixing 0)`), `pluginStat t (diracMixing 0)` vanishes
   almost surely, so `quantile P₀ (pluginStat t (diracMixing 0)) α = 0` while weak exceedance
   `pluginStat ≥ quantile` rejects with probability `1 > α`.
2. At `P₀ = P₁ = iidMarginalMeasure 1 1 (diracMixing 0)` and `T = pluginStat 1 (diracMixing 0)`,
   both mean and variance vanish, so non-strict separation
   `E_{P₀}[T] + √(Var_{P₀}[T] / α) ≤ E_{P₁}[T] - √(Var_{P₁}[T] / β)` holds with `0 ≤ 0`, yet the
   strict exceedance test `decide (T x > quantile P₀ T α)` has Type II error `1 > β` for every
   `0 < α < 1` and `0 < β < 1`. -/
theorem erratum_weak_quantile_test_and_zero_variance :
    (∀ (n t : ℕ) (α : ℝ), 1 ≤ n → 1 ≤ t → 0 < α → α < 1 →
      let π₀ : MixingDist := diracMixing 0
      let P₀ := iidMarginalMeasure n t π₀
      let T : (Fin n → ℕ) → ℝ := pluginStat (n := n) t π₀
      quantile P₀ T α = 0 ∧ P₀.real {x | T x ≥ quantile P₀ T α} = 1 ∧
        α < P₀.real {x | T x ≥ quantile P₀ T α}) ∧
    (∀ α β : ℝ, 0 < α → α < 1 → 0 < β → β < 1 →
      let π₀ : MixingDist := diracMixing 0
      let P₀ := iidMarginalMeasure 1 1 π₀
      let T : (Fin 1 → ℕ) → ℝ := pluginStat (n := 1) 1 π₀
      ∫ x, T x ∂P₀ + Real.sqrt (variance T P₀ / α) ≤
        ∫ x, T x ∂P₀ - Real.sqrt (variance T P₀ / β) ∧
      P₀.real {x | decide (T x > quantile P₀ T α) = false} = 1 ∧
      β < P₀.real {x | decide (T x > quantile P₀ T α) = false}) := by
  have hprod_dirac (n t : ℕ) :
      iidMarginalMeasure n t (diracMixing 0) = Measure.dirac (fun _ : Fin n ↦ 0) := by
    have hm : marginalMeasure t (diracMixing 0) = Measure.dirac 0 := by
      rw [marginalMeasure_eq_sum_dirac]
      rw [Finset.sum_eq_single 0]
      · rw [expectedFingerprint_dirac, show ((0 : unitInterval) : ℝ) = 0 from rfl,
          bernsteinBasis_apply]
        simp
      · intro b _ hb0
        rw [expectedFingerprint_dirac, show ((0 : unitInterval) : ℝ) = 0 from rfl,
          bernsteinBasis_apply, zero_pow hb0]
        simp
      · intro h0
        exact absurd (Finset.mem_Iic.mpr (Nat.zero_le t)) h0
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hsingleton : ({x} : Set (Fin n → ℕ)) = Set.univ.pi fun i ↦ {x i} := by
      ext y; simp [funext_iff]
    rw [iidMarginalMeasure_def]
    conv_lhs => rw [hsingleton, Measure.pi_pi]
    simp_rw [hm]
    by_cases hx : x = fun _ ↦ 0
    · subst hx; simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i),
        Measure.dirac_apply' _ (MeasurableSet.singleton x)]
      · simp [hx]
      · simp [hi.symm]
  have hT_zero (n t : ℕ) (hn : 1 ≤ n) :
      pluginStat (n := n) t (diracMixing 0) (fun _ : Fin n ↦ 0) = 0 := by
    have _ : NeZero n := ⟨by omega⟩
    rw [pluginStat_eq_w1Dist]
    have hemp : empiricalBinomialMeasure (n := n) t (fun _ : Fin n ↦ 0) = diracMixing 0 := by
      rw [empiricalBinomialMeasure_def, show (fun _ : Fin n ↦
          (⟨min 1 (((0 : ℕ) : ℝ) / t), by positivity, min_le_left _ _⟩ : unitInterval)) =
          fun _ : Fin n ↦ (0 : unitInterval) from funext fun _ ↦ Subtype.ext (by simp)]
      rw [diracMixing_def]
      ext s hs
      simp [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top n)]
    rw [hemp, w1Dist_self]
  have hq_dirac {n : ℕ} (ω₀ : Fin n → ℕ) (T : (Fin n → ℕ) → ℝ) {α : ℝ}
      (hα₀ : 0 < α) (hα₁ : α < 1) :
      quantile (Measure.dirac ω₀) T α = T ω₀ := by
    rw [quantile_def]
    have hset : {u : ℝ | (Measure.dirac ω₀).real {x | T x > u} ≤ α} = Set.Ici (T ω₀) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Ici, Measure.real,
        Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := {x | T x > u}))]
      by_cases hgt : T ω₀ > u
      · simp [hgt, not_le.mpr hα₁, not_le.mpr hgt]
      · simp [hgt, hα₀.le, not_lt.mp hgt]
    rw [hset, csInf_Ici]
  refine ⟨fun n t α hn _ hα₀ hα₁ ↦ ?_, fun α β hα₀ hα₁ _ hβ₁ ↦ ?_⟩
  · dsimp only
    set P₀ := iidMarginalMeasure n t (diracMixing 0)
    set T : (Fin n → ℕ) → ℝ := pluginStat (n := n) t (diracMixing 0)
    have hP₀ : P₀ = Measure.dirac (fun _ : Fin n ↦ 0) := hprod_dirac n t
    have hq0 : quantile P₀ T α = 0 := by
      rw [hP₀, hq_dirac _ _ hα₀ hα₁]
      exact hT_zero n t hn
    have hprob1 : P₀.real {x | T x ≥ quantile P₀ T α} = 1 := by
      rw [hq0]
      have hset : ({x : Fin n → ℕ | T x ≥ 0} : Set (Fin n → ℕ)) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ pluginStat_nonneg t (diracMixing 0) x
      rw [hset, probReal_univ]
    exact ⟨hq0, hprob1, hprob1.symm ▸ hα₁⟩
  · dsimp only
    set P₀ := iidMarginalMeasure 1 1 (diracMixing 0)
    set T : (Fin 1 → ℕ) → ℝ := pluginStat (n := 1) 1 (diracMixing 0)
    have hP₀ : P₀ = Measure.dirac (fun _ : Fin 1 ↦ 0) := hprod_dirac 1 1
    have hT0 : T (fun _ : Fin 1 ↦ 0) = 0 := hT_zero 1 1 le_rfl
    have hint0 : ∫ x, T x ∂P₀ = 0 := by
      rw [hP₀, integral_dirac, hT0]
    have hvar0 : variance T P₀ = 0 := by
      rw [hP₀]
      exact ProbabilityTheory.variance_dirac (X := T) (fun _ : Fin 1 ↦ 0)
    have hq0 : quantile P₀ T α = 0 := by
      rw [hP₀, hq_dirac _ _ hα₀ hα₁, hT0]
    have hfalse1 : P₀.real {x | decide (T x > quantile P₀ T α) = false} = 1 := by
      rw [hq0, hP₀, Measure.real,
        Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := {x | decide (T x > 0) = false}))]
      simp [hT0]
    refine ⟨?_, hfalse1, hfalse1.symm ▸ hβ₁⟩
    rw [hint0, hvar0]
    simp

end Papers.arxiv_2504_13977
