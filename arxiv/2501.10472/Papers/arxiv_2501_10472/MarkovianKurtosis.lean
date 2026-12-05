module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Diego Krapf, "Evaluating Gaussianity of heterogeneous fractional
   Brownian motion", arXiv:2501.10472 (v2), https://arxiv.org/abs/2501.10472, DOI:
   https://doi.org/10.1088/1751-8121/adc9e5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2501_10472.GaussianMixture
public import «Papers».arxiv_2501_10472.GeneralKurtosis
public import «Papers».arxiv_2501_10472.MarkovianProcess
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Kurtosis Series for Markovian Switching Fractional Brownian Motion

Formalization of Equation 26 (`\label{eq:kurtosis}`), Equation 28, and Appendix B
(`\label{sec:AppendixA}`, Equations 36–60) of *Evaluating Gaussianity of heterogeneous
fractional Brownian motion* (`arXiv:2501.10472v2`):

- **Gamma and Pochhammer identities (Section 4.1 & Eq. 50)**:
  `Papers.«arxiv-2501.10472».risingFactorial_eq_gamma_div` and
  `Papers.«arxiv-2501.10472».alternating_choose_div_add_eq_factorial_div_risingFactorial`.
- **Binomial–triangle double integral and series convergence (Eqs. 43–51)**:
  `Papers.«arxiv-2501.10472».doubleIntegral_pow_mul_abs_sub_pow` and
  `Papers.«arxiv-2501.10472».summable_markovSwitchingKurtosisSeries`.
- **Exact fourth moment and kurtosis series (Eqs. 22, 24 & 34–56)**:
  `Papers.«arxiv-2501.10472».doubleIntegral_switchingCovMarkov_eq`,
  `Papers.«arxiv-2501.10472».kurtosis_markovSwitching_eq_series`,
  `Papers.«arxiv-2501.10472».kurtosis_heterogeneousFBM_markovSwitching`,
  `Papers.«arxiv-2501.10472».markovSwitchingKurtosisSeries_eq_three_of_eq`,
  `Papers.«arxiv-2501.10472».markovSwitchingKurtosisSeries_zero_eq_gaussianMixtureKurtosis`, and
  `Papers.«arxiv-2501.10472».markovSwitchingKurtosisSeries_zero_le_max`.
- **Non-vacuity witnesses (`Papers.«arxiv-2501.10472».exists_heterogeneousFBM_kurtosis_witness`
  and `Papers.«arxiv-2501.10472».exists_markovSwitching_sfbm_kurtosis_witness`)**:
  concrete canonical-carrier realizations using `BrownianReal.canonicalLaw` and
  `markovSwitchingPathMeasure` on non-degenerate parameters (`H = 3/10`, `D_+ = 10`, `D_- = 1`,
  `τ_+ = 1/4`, `τ_- = 1/4`, `t = 3/100`).
-/

public section

namespace Papers.arxiv_2501_10472

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

/-! ### Appendix B: Binomial–Pochhammer–Gamma Series and Exact Kurtosis Formula -/

/-- Gamma-function representation `(x)^{(n)} = Γ(x + n) / Γ(x)` of the rising factorial for `x > 0`
(Section 4.1 & Appendix B). -/
theorem risingFactorial_eq_gamma_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    risingFactorial x n = Real.Gamma (x + n) / Real.Gamma x := by
  induction n with
  | zero =>
      rw [risingFactorial_zero, Nat.cast_zero, add_zero,
        div_self (Real.Gamma_pos_of_pos hx).ne']
  | succ n ih =>
      rw [risingFactorial_succ_right, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.Gamma_add_one (by positivity)]
      field_simp [(Real.Gamma_pos_of_pos hx).ne']

/-- Alternating binomial partial-fraction identity
`∑_{j=0}^n \binom{n}{j} (-1)^j / (γ + j) = n! / (γ)^{(n+1)}` for `γ > 0` (Eq. 50). -/
theorem alternating_choose_div_add_eq_factorial_div_risingFactorial {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ j / (γ + j) =
      (n.factorial : ℝ) / risingFactorial γ (n + 1) := by
  induction n generalizing γ with
  | zero =>
      simp [risingFactorial_one]
  | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, add_zero]
      have hsplit : ∀ j ∈ Finset.range (n + 1),
          ((n + 1).choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) / (γ + (j + 1 : ℕ)) =
            -((n.choose j : ℝ) * (-1 : ℝ) ^ j / ((γ + 1) + j)) +
              (n.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) / (γ + (j + 1 : ℕ)) := by
        intro j _
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hsum1 :
          ∑ j ∈ Finset.range (n + 1), -((n.choose j : ℝ) * (-1 : ℝ) ^ j / ((γ + 1) + j)) =
            -((n.factorial : ℝ) / risingFactorial (γ + 1) (n + 1)) := by
        rw [Finset.sum_neg_distrib, ih (by linarith)]
      have hsum2 :
          (∑ j ∈ Finset.range (n + 1),
              (n.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) / (γ + (j + 1 : ℕ))) + 1 / γ =
            (n.factorial : ℝ) / risingFactorial γ (n + 1) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero, zero_mul, zero_div, add_zero]
        have hback :
            (∑ j ∈ Finset.range n,
                (n.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) / (γ + (j + 1 : ℕ))) + 1 / γ =
              ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ j / (γ + j) := by
          rw [Finset.sum_range_succ']
          simp
        rw [hback, ih hγ]
      have hcomb :
          (∑ j ∈ Finset.range (n + 1), -((n.choose j : ℝ) * (-1 : ℝ) ^ j / ((γ + 1) + j))) +
            (∑ j ∈ Finset.range (n + 1),
              (n.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) / (γ + (j + 1 : ℕ))) + 1 / γ =
            (n.factorial : ℝ) / risingFactorial γ (n + 1) -
              (n.factorial : ℝ) / risingFactorial (γ + 1) (n + 1) := by
        linarith [hsum1, hsum2]
      have hrf1 : risingFactorial γ (n + 1) ≠ 0 := (risingFactorial_pos hγ _).ne'
      have hrf2 : risingFactorial (γ + 1) (n + 1) ≠ 0 :=
        (risingFactorial_pos (by linarith) _).ne'
      have hrf_left : risingFactorial γ (n + 2) = γ * risingFactorial (γ + 1) (n + 1) :=
        risingFactorial_succ_left γ (n + 1)
      have hrf_right : risingFactorial γ (n + 2) =
          risingFactorial γ (n + 1) * (γ + (n + 1 : ℕ)) :=
        risingFactorial_succ_right γ (n + 1)
      have hrel : risingFactorial γ (n + 1) * (γ + (n + 1 : ℕ)) =
          γ * risingFactorial (γ + 1) (n + 1) := by
        rw [← hrf_right, hrf_left]
      rw [hcomb, Nat.factorial_succ, Nat.cast_mul, hrf_left]
      calc (n.factorial : ℝ) / risingFactorial γ (n + 1) -
            (n.factorial : ℝ) / risingFactorial (γ + 1) (n + 1)
          = ((n.factorial : ℝ) * (γ * risingFactorial (γ + 1) (n + 1) -
              γ * risingFactorial γ (n + 1))) /
              (γ * risingFactorial γ (n + 1) * risingFactorial (γ + 1) (n + 1)) := by
            field_simp [hγ.ne', hrf1, hrf2]
        _ = ((n.factorial : ℝ) * (risingFactorial γ (n + 1) * ((n + 1 : ℕ) : ℝ))) /
              (γ * risingFactorial γ (n + 1) * risingFactorial (γ + 1) (n + 1)) := by
            have hsub : γ * risingFactorial (γ + 1) (n + 1) - γ * risingFactorial γ (n + 1) =
                risingFactorial γ (n + 1) * ((n + 1 : ℕ) : ℝ) := by
              linarith [hrel]
            rw [hsub]
        _ = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) / (γ * risingFactorial (γ + 1) (n + 1)) := by
            field_simp [hγ.ne', hrf1, hrf2]

private lemma intervalIntegrable_rpow_of_gt_neg_one {β a b : ℝ} (hβ : -1 < β) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ β) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

private lemma integral_triangle_pow_mul_sub_pow {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) (n : ℕ) :
    ∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..x, x ^ β * y ^ β * (x - y) ^ n =
      (n.factorial : ℝ) * T ^ (2 * (β + 1) + n) /
        ((2 * (β + 1) + n) * risingFactorial (β + 1) (n + 1)) := by
  have hinner : ∀ x : ℝ, 0 < x →
      (∫ y in (0 : ℝ)..x, x ^ β * y ^ β * (x - y) ^ n) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) / (β + (n - k : ℕ) + 1)) *
          x ^ (2 * β + n + 1) := by
    intro x hx0
    have hcongr : ∀ᵐ y ∂volume, y ∈ Set.uIoc 0 x →
        x ^ β * y ^ β * (x - y) ^ n =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * x ^ (β + k)) * y ^ (β + (n - k : ℕ)) := by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hx0.le] at hy
      have hy0 : 0 < y := hy.1
      rw [sub_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hxpow : x ^ β * x ^ (k : ℝ) = x ^ (β + k) := by
        rw [← rpow_add hx0]
      have hypow : y ^ β * y ^ ((n - k : ℕ) : ℝ) = y ^ (β + (n - k : ℕ)) := by
        rw [← rpow_add hy0]
      have hneg1 : (-1 : ℝ) ^ (k + n) = (-1 : ℝ) ^ (n - k) := by
        calc (-1 : ℝ) ^ (k + n) = (-1 : ℝ) ^ (2 * k + (n - k)) := by congr 1; omega
          _ = ((-1 : ℝ) ^ 2) ^ k * (-1 : ℝ) ^ (n - k) := by rw [pow_add, pow_mul]
          _ = (-1 : ℝ) ^ (n - k) := by norm_num
      calc x ^ β * y ^ β * ((-1 : ℝ) ^ (k + n) * x ^ k * y ^ (n - k) * (n.choose k : ℝ))
          = (n.choose k : ℝ) * (-1 : ℝ) ^ (k + n) *
              (x ^ β * x ^ (k : ℝ)) * (y ^ β * y ^ ((n - k : ℕ) : ℝ)) := by
            simp only [rpow_natCast]; ring
        _ = ((n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * x ^ (β + k)) *
              y ^ (β + (n - k : ℕ)) := by
            rw [hneg1, hxpow, hypow]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      have hrpow : ∀ k ∈ Finset.range (n + 1),
          ∫ y in (0 : ℝ)..x, y ^ (β + (n - k : ℕ)) =
            x ^ (β + (n - k : ℕ) + 1) / (β + (n - k : ℕ) + 1) := by
        intro k _
        have hcast0 : (0 : ℝ) ≤ (n - k : ℕ) := Nat.cast_nonneg _
        have hexp : -1 < β + (n - k : ℕ) := by linarith
        rw [integral_rpow (Or.inl hexp), zero_rpow (by linarith), sub_zero]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hrpow k hk], Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hxcomb : x ^ (β + k) * x ^ (β + (n - k : ℕ) + 1) = x ^ (2 * β + n + 1) := by
        rw [← rpow_add hx0]
        congr 1
        have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
        linarith
      calc (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * x ^ (β + k) *
            (x ^ (β + (n - k : ℕ) + 1) / (β + (n - k : ℕ) + 1))
          = ((n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) / (β + (n - k : ℕ) + 1)) *
              (x ^ (β + k) * x ^ (β + (n - k : ℕ) + 1)) := by ring
        _ = ((n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) / (β + (n - k : ℕ) + 1)) *
              x ^ (2 * β + n + 1) := by rw [hxcomb]
    · intro k _
      exact (intervalIntegrable_rpow_of_gt_neg_one (by linarith)).const_mul _
  have houter_congr : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 T →
      (∫ y in (0 : ℝ)..x, x ^ β * y ^ β * (x - y) ^ n) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) / (β + (n - k : ℕ) + 1)) *
          x ^ (2 * β + n + 1) := by
    filter_upwards with x hx
    rw [Set.uIoc_of_le hT.le] at hx
    exact hinner x hx.1
  rw [intervalIntegral.integral_congr_ae houter_congr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have hrefl :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) / (β + (n - k : ℕ) + 1)) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ j / ((β + 1) + j) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : n + 1 - 1 - j = n - j := by omega
    rw [hidx, Nat.sub_sub_self hjn, Nat.choose_symm hjn]
    ring
  rw [hrefl, alternating_choose_div_add_eq_factorial_div_risingFactorial (by linarith) n]
  have hexp_eq : 2 * β + n + 1 + 1 = 2 * (β + 1) + n := by ring
  rw [hexp_eq]
  have hpos1 : 2 * (β + 1) + (n : ℝ) ≠ 0 := by linarith
  have hpos2 : risingFactorial (β + 1) (n + 1) ≠ 0 :=
    (risingFactorial_pos (by linarith) _).ne'
  field_simp [hpos1, hpos2]

private lemma integrable_prod_rpow_mul_abs_sub_pow {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) (n : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ β * p.2 ^ β * |p.1 - p.2| ^ n)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ β) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegrable_rpow_of_gt_neg_one hβ)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ β * p.2 ^ β) (μ.prod μ) :=
    hint_rpow.mul_prod hint_rpow
  refine Integrable.mono' (hint_prod.const_mul (T ^ n))
    ((hint_prod.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  rw [show μ.prod μ = (volume.prod volume).restrict (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) from
    Measure.prod_restrict (Set.Ioc 0 T) (Set.Ioc 0 T)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  have hx : 0 ≤ p.1 ^ β := rpow_nonneg hp.1.1.le β
  have hy : 0 ≤ p.2 ^ β := rpow_nonneg hp.2.1.le β
  have habs : |p.1 - p.2| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx hy) (pow_nonneg (abs_nonneg _) n))]
  calc p.1 ^ β * p.2 ^ β * |p.1 - p.2| ^ n
      ≤ p.1 ^ β * p.2 ^ β * T ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs n) (mul_nonneg hx hy)
    _ = T ^ n * (p.1 ^ β * p.2 ^ β) := by ring

/-- Exact closed form for the binomial double integral
`∫_0^T ∫_0^T x^β y^β |x - y|^n dx dy` for `β > -1`, `T ≥ 0`, `n ∈ ℕ` (Eqs. 43–51). -/
theorem doubleIntegral_pow_mul_abs_sub_pow {β T : ℝ} (hβ : -1 < β) (hT : 0 ≤ T) (n : ℕ) :
    ∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, x ^ β * y ^ β * |x - y| ^ n =
      2 * (n.factorial : ℝ) * T ^ (2 * (β + 1) + n) /
        ((2 * (β + 1) + n) * risingFactorial (β + 1) (n + 1)) := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · simp [zero_rpow (by linarith : 2 * (β + 1) + (n : ℝ) ≠ 0)]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hint_full := integrable_prod_rpow_mul_abs_sub_pow hβ hTpos n
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ β * p.2 ^ β * |p.1 - p.2| ^ n
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
  have hlower :
      (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..x, x ^ β * y ^ β * (x - y) ^ n) =
        ∫ p : ℝ × ℝ, S₁.indicator f p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ (hint_full.indicator hS₁)]
    simp_rw [intervalIntegral.integral_of_le hTpos.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1 with y
    by_cases hy0 : y ∈ Set.Ioc 0 T
    · by_cases hyx : y ≤ x
      · have hyx0 : y ∈ Set.Ioc 0 x := ⟨hy0.1, hyx⟩
        have hyS : (x, y) ∈ S₁ := hyx
        simp [Set.indicator_of_mem hyx0, Set.indicator_of_mem hy0, Set.indicator_of_mem hyS,
          abs_of_nonneg (sub_nonneg.mpr hyx)]
      · have hyx0 : y ∉ Set.Ioc 0 x := fun h ↦ hyx h.2
        have hyS : (x, y) ∉ S₁ := hyx
        simp [Set.indicator_of_notMem hyx0, Set.indicator_of_mem hy0, Set.indicator_of_notMem hyS]
    · have hyx0 : y ∉ Set.Ioc 0 x := fun h ↦ hy0 ⟨h.1, h.2.trans hx.2⟩
      simp [Set.indicator_of_notMem hyx0, Set.indicator_of_notMem hy0]
  have hsymm :
      (∫ p : ℝ × ℝ, S₂.indicator f p ∂(μ.prod μ)) =
        ∫ p : ℝ × ℝ, {p : ℝ × ℝ | p.2 < p.1}.indicator f p ∂(μ.prod μ) := by
    let S₁' : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
    have hS₁' : MeasurableSet S₁' := measurableSet_lt measurable_snd measurable_fst
    rw [MeasureTheory.integral_prod _ (hint_full.indicator hS₂),
      MeasureTheory.integral_prod _ (hint_full.indicator hS₁'),
      MeasureTheory.integral_integral_swap (f := fun x y ↦ S₁'.indicator f (x, y))
        (hint_full.indicator hS₁')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hlt : x < y
    · have h1 : (x, y) ∈ S₂ := hlt
      have h2 : (y, x) ∈ S₁' := hlt
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, f, abs_sub_comm]
      ring
    · have h1 : (x, y) ∉ S₂ := hlt
      have h2 : (y, x) ∉ S₁' := hlt
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hdiag :
      (∫ p : ℝ × ℝ, {p : ℝ × ℝ | p.2 < p.1}.indicator f p ∂(μ.prod μ)) =
        ∫ p : ℝ × ℝ, S₁.indicator f p ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    change (μ.prod μ)
      {p : ℝ × ℝ | ¬ ({q : ℝ × ℝ | q.2 < q.1}.indicator f p = S₁.indicator f p)} = 0
    have hsub : {p : ℝ × ℝ | ¬ ({q : ℝ × ℝ | q.2 < q.1}.indicator f p = S₁.indicator f p)} ⊆
        {p : ℝ × ℝ | p.2 = p.1} := by
      intro p hp
      by_contra hne
      apply hp
      rcases lt_trichotomy p.2 p.1 with hlt | heq | hgt
      · have h1 : p ∈ {q : ℝ × ℝ | q.2 < q.1} := hlt
        have h2 : p ∈ S₁ := hlt.le
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · exact absurd heq hne
      · have h1 : p ∉ {q : ℝ × ℝ | q.2 < q.1} := not_lt.mpr hgt.le
        have h2 : p ∉ S₁ := not_le.mpr hgt
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    refine measure_mono_null hsub ?_
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
    have hzero : (fun x : ℝ ↦ μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1})) = fun _ ↦ 0 := by
      ext x
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = p.1} = {x} := by
        ext y; simp
      rw [hpre]
      exact measure_singleton x
    rw [hzero]
    exact lintegral_zero
  have hsplit_prod :
      (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, x ^ β * y ^ β * |x - y| ^ n) =
        ∫ p : ℝ × ℝ, f p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod f hint_full]
    simp_rw [intervalIntegral.integral_of_le hTpos.le]
    rfl
  have hpart : ∀ p : ℝ × ℝ, S₁.indicator f p + S₂.indicator f p = f p := by
    intro p
    by_cases h : p.2 ≤ p.1
    · have h1 : p ∈ S₁ := h
      have h2 : p ∉ S₂ := not_lt.mpr h
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · have h1 : p ∉ S₁ := h
      have h2 : p ∈ S₂ := lt_of_not_ge h
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
  rw [hsplit_prod, ← integral_congr_ae (Eventually.of_forall hpart),
    integral_add (hint_full.indicator hS₁) (hint_full.indicator hS₂),
    hsymm, hdiag, ← two_mul, ← hlower, integral_triangle_pow_mul_sub_pow hβ hTpos n]
  ring

private lemma factorial_le_risingFactorial {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    (n.factorial : ℝ) ≤ risingFactorial x n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, risingFactorial_succ_right, mul_comm]
      have hstep : ((n + 1 : ℕ) : ℝ) ≤ x + n := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact mul_le_mul ih hstep (by positivity) (risingFactorial_pos (by linarith) n).le

/-- Absolute convergence of the Markovian switching kurtosis series for every `H > 0` and `t ∈ ℝ`
(Eq. 22 & Appendix B). -/
theorem summable_markovSwitchingKurtosisSeries {H : ℝ} (hH : 0 < H) (t : ℝ) :
    Summable (fun n : ℕ ↦
      ((-1 : ℝ) ^ (n + 1) /
        ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
        t ^ (n + 1)) := by
  have hdom : Summable (fun n : ℕ ↦ |t| ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial |t|).comp_injective (add_left_injective 1)
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  have hrf : ((n + 1).factorial : ℝ) ≤ risingFactorial (2 * H + 1) (n + 1) :=
    factorial_le_risingFactorial (by linarith) (n + 1)
  have hlin : (1 : ℝ) ≤ 4 * H + (n + 1 : ℕ) := by
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hdenom : ((n + 1).factorial : ℝ) ≤
      (4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1) := by
    calc ((n + 1).factorial : ℝ) = 1 * ((n + 1).factorial : ℝ) := (one_mul _).symm
      _ ≤ (4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1) :=
          mul_le_mul hlin hrf hfac_pos.le (by positivity)
  have hden_pos : (0 : ℝ) < (4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1) :=
    mul_pos (by positivity) (risingFactorial_pos (by linarith) (n + 1))
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
    Real.norm_eq_abs, abs_of_pos hden_pos, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) _) hfac_pos hdenom

private lemma integral_rpow_sub_left {β t : ℝ} (hβ : -1 < β) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ β = t ^ (β + 1) / (β + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ β) t, sub_self, sub_zero,
    integral_rpow (Or.inl hβ), zero_rpow (by linarith), sub_zero]

private lemma one_sub_exp_neg_eq_tsum (z : ℝ) :
    1 - Real.exp (-z) =
      ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * z ^ (n + 1) := by
  have hexp : Real.exp (-z) = ∑' m : ℕ, (-z) ^ m / (m.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (-z)
  have hsum : Summable (fun m : ℕ ↦ (-z) ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (-z)
  rw [hexp, hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [sub_add_cancel_left, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_pow, pow_succ']
  ring

private lemma doubleIntegral_rpow_mul_one_sub_exp_abs {β T : ℝ} (hβ : -1 < β) (hT : 0 < T) :
    (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, x ^ β * y ^ β * (1 - Real.exp (-|x - y|))) =
      ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) *
        ∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, x ^ β * y ^ β * |x - y| ^ (n + 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Set.Ioc 0 T ×ˢ Set.Ioc 0 T) :=
    Measure.prod_restrict (Set.Ioc 0 T) (Set.Ioc 0 T)
  let fn : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * (p.1 ^ β * p.2 ^ β * |p.1 - p.2| ^ (n + 1))
  have hint_fn : ∀ n : ℕ, Integrable (fn n) (μ.prod μ) := fun n ↦
    (integrable_prod_rpow_mul_abs_sub_pow hβ hT (n + 1)).const_mul _
  have hint_base : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ β * p.2 ^ β) (μ.prod μ) := by
    have hr : Integrable (fun x : ℝ ↦ x ^ β) μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
        (intervalIntegrable_rpow_of_gt_neg_one hβ)
    exact hr.mul_prod hr
  have hbound : ∀ n : ℕ, ∀ᵐ p ∂(μ.prod μ), ‖fn n p‖ ≤
      (T ^ (n + 1) / ((n + 1).factorial : ℝ)) * (p.1 ^ β * p.2 ^ β) := by
    intro n
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hx : 0 ≤ p.1 ^ β := rpow_nonneg hp.1.1.le β
    have hy : 0 ≤ p.2 ^ β := rpow_nonneg hp.2.1.le β
    have habs : |p.1 - p.2| ≤ T := by
      rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    dsimp only [fn]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx hy) (pow_nonneg (abs_nonneg _) _))]
    calc (1 / ((n + 1).factorial : ℝ)) * (p.1 ^ β * p.2 ^ β * |p.1 - p.2| ^ (n + 1))
        ≤ (1 / ((n + 1).factorial : ℝ)) * (p.1 ^ β * p.2 ^ β * T ^ (n + 1)) := by
          gcongr
      _ = (T ^ (n + 1) / ((n + 1).factorial : ℝ)) * (p.1 ^ β * p.2 ^ β) := by ring
  have hsum_lintegral :
      (∑' n : ℕ, ∫⁻ p : ℝ × ℝ, ‖fn n p‖ₑ ∂(μ.prod μ)) ≠ ⊤ := by
    have hle : ∀ n : ℕ, ∫⁻ p : ℝ × ℝ, ‖fn n p‖ₑ ∂(μ.prod μ) ≤
        ENNReal.ofReal ((T ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ∫ p : ℝ × ℝ, p.1 ^ β * p.2 ^ β ∂(μ.prod μ)) := by
      intro n
      have hint_dom : Integrable
          (fun p : ℝ × ℝ ↦ (T ^ (n + 1) / ((n + 1).factorial : ℝ)) * (p.1 ^ β * p.2 ^ β))
          (μ.prod μ) := hint_base.const_mul _
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_fn n),
        ← integral_const_mul]
      refine ENNReal.ofReal_le_ofReal (integral_mono_ae (hint_fn n).norm hint_dom (hbound n))
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    have hsum_real : Summable (fun n : ℕ ↦
        (T ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          ∫ p : ℝ × ℝ, p.1 ^ β * p.2 ^ β ∂(μ.prod μ)) :=
      ((Real.summable_pow_div_factorial T).comp_injective (add_left_injective 1)).mul_right _
    have hnonneg : ∀ n : ℕ, 0 ≤ (T ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        ∫ p : ℝ × ℝ, p.1 ^ β * p.2 ^ β ∂(μ.prod μ) := by
      intro n
      refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact mul_nonneg (rpow_nonneg hp.1.1.le β) (rpow_nonneg hp.2.1.le β)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_real]
    exact ENNReal.ofReal_ne_top
  have htsum_eq : ∀ p : ℝ × ℝ,
      (∑' n : ℕ, fn n p) = p.1 ^ β * p.2 ^ β * (1 - Real.exp (-|p.1 - p.2|)) := by
    intro p
    have hterm : ∀ n : ℕ, fn n p =
        (p.1 ^ β * p.2 ^ β) *
          (((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) * |p.1 - p.2| ^ (n + 1)) := by
      intro n
      dsimp only [fn]
      ring
    simp_rw [hterm, tsum_mul_left, ← one_sub_exp_neg_eq_tsum]
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ β * p.2 ^ β * (1 - Real.exp (-|p.1 - p.2|)))
      (μ.prod μ) := by
    refine Integrable.mono' hint_base
      (hint_base.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hx : 0 ≤ p.1 ^ β := rpow_nonneg hp.1.1.le β
    have hy : 0 ≤ p.2 ^ β := rpow_nonneg hp.2.1.le β
    have h1 : 0 ≤ 1 - Real.exp (-|p.1 - p.2|) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (abs_nonneg _)
    have h2 : 1 - Real.exp (-|p.1 - p.2|) ≤ 1 := by
      linarith [Real.exp_pos (-|p.1 - p.2|)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx hy) h1)]
    exact mul_le_of_le_one_right (mul_nonneg hx hy) h2
  have hprod_lhs :
      (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, x ^ β * y ^ β * (1 - Real.exp (-|x - y|))) =
        ∫ p : ℝ × ℝ, p.1 ^ β * p.2 ^ β * (1 - Real.exp (-|p.1 - p.2|)) ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod _ hint_lhs]
    simp_rw [intervalIntegral.integral_of_le hT.le]
    rfl
  rw [hprod_lhs, ← integral_congr_ae (Eventually.of_forall htsum_eq),
    MeasureTheory.integral_tsum (fun n ↦ (hint_fn n).aestronglyMeasurable) hsum_lintegral]
  refine tsum_congr fun n ↦ ?_
  dsimp only [fn]
  rw [integral_const_mul,
    MeasureTheory.integral_prod _ (integrable_prod_rpow_mul_abs_sub_pow hβ hT (n + 1))]
  simp_rw [intervalIntegral.integral_of_le hT.le]

private lemma integral_comp_sub_div {tc t : ℝ} (htc : 0 < tc) (g : ℝ → ℝ) :
    (∫ s in (0 : ℝ)..t, g ((t - s) / tc)) = tc * ∫ x in (0 : ℝ)..(t / tc), g x := by
  have hsub : (∫ s in (0 : ℝ)..t, g ((t - s) / tc)) = ∫ r in (0 : ℝ)..t, g (r / tc) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) (fun r : ℝ ↦ g (r / tc)) t
    simpa only [sub_self, sub_zero] using h
  rw [hsub]
  have hdiv := intervalIntegral.integral_comp_div (a := 0) (b := t) g htc.ne'
  simp only [zero_div, smul_eq_mul] at hdiv
  calc ∫ r in (0 : ℝ)..t, g (r / tc)
      = tc * (tc⁻¹ * ∫ r in (0 : ℝ)..t, g (r / tc)) := by field_simp [htc.ne']
    _ = tc * ∫ x in (0 : ℝ)..(t / tc), g x := by
      rw [hdiv]
      field_simp [htc.ne']

private lemma doubleIntegral_rescale_sub_div {β tc t : ℝ} (htc : 0 < tc) (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
        (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) =
      tc ^ (2 * (β + 1)) *
        ∫ x in (0 : ℝ)..(t / tc), ∫ y in (0 : ℝ)..(t / tc),
          x ^ β * y ^ β * (1 - Real.exp (-|x - y|)) := by
  set T := t / tc
  have hT : 0 < T := div_pos ht htc
  have hinner_eq : ∀ s : ℝ,
      (∫ u in (0 : ℝ)..t, (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) =
        tc * ∫ y in (0 : ℝ)..T,
          (1 - Real.exp (-|(t - s) / tc - y|)) * (t - s) ^ β * (tc * y) ^ β := by
    intro s
    have h1 : (fun u : ℝ ↦ (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) =
        fun u : ℝ ↦ (1 - Real.exp (-|(t - s) / tc - (t - u) / tc|)) *
          (t - s) ^ β * (tc * ((t - u) / tc)) ^ β := by
      ext u
      have hu : tc * ((t - u) / tc) = t - u := mul_div_cancel₀ _ htc.ne'
      have habs : |(t - s) / tc - (t - u) / tc| = |s - u| / tc := by
        rw [← sub_div, abs_div, abs_of_pos htc, sub_sub_sub_cancel_left, abs_sub_comm]
      have hneg : -|s - u| / tc = -(|s - u| / tc) := neg_div tc |s - u|
      rw [hu, habs, hneg]
    rw [h1, integral_comp_sub_div htc
      (fun y : ℝ ↦ (1 - Real.exp (-|(t - s) / tc - y|)) * (t - s) ^ β * (tc * y) ^ β)]
  simp_rw [hinner_eq]
  have houter_eq :
      (fun s : ℝ ↦ tc * ∫ y in (0 : ℝ)..T,
        (1 - Real.exp (-|(t - s) / tc - y|)) * (t - s) ^ β * (tc * y) ^ β) =
      fun s : ℝ ↦ tc * ∫ y in (0 : ℝ)..T,
        (1 - Real.exp (-|(t - s) / tc - y|)) * (tc * ((t - s) / tc)) ^ β * (tc * y) ^ β := by
    ext s
    rw [mul_div_cancel₀ _ htc.ne']
  rw [houter_eq, integral_comp_sub_div htc
    (fun x : ℝ ↦ tc * ∫ y in (0 : ℝ)..T,
      (1 - Real.exp (-|x - y|)) * (tc * x) ^ β * (tc * y) ^ β)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← mul_assoc, ← sq]
  have hpull :
      (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T,
        (1 - Real.exp (-|x - y|)) * (tc * x) ^ β * (tc * y) ^ β) =
      tc ^ (2 * β) * ∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T,
        x ^ β * y ^ β * (1 - Real.exp (-|x - y|)) := by
    have hcongr_x : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 T →
        (∫ y in (0 : ℝ)..T, (1 - Real.exp (-|x - y|)) * (tc * x) ^ β * (tc * y) ^ β) =
          tc ^ (2 * β) * ∫ y in (0 : ℝ)..T, x ^ β * y ^ β * (1 - Real.exp (-|x - y|)) := by
      filter_upwards with x hx
      rw [Set.uIoc_of_le hT.le] at hx
      have hx0 : 0 < x := hx.1
      have hcongr_y : ∀ᵐ y ∂volume, y ∈ Set.uIoc 0 T →
          (1 - Real.exp (-|x - y|)) * (tc * x) ^ β * (tc * y) ^ β =
            tc ^ (2 * β) * (x ^ β * y ^ β * (1 - Real.exp (-|x - y|))) := by
        filter_upwards with y hy
        rw [Set.uIoc_of_le hT.le] at hy
        have hy0 : 0 < y := hy.1
        rw [mul_rpow htc.le hx0.le, mul_rpow htc.le hy0.le]
        have htc2 : tc ^ β * tc ^ β = tc ^ (2 * β) := by
          rw [← rpow_add htc, two_mul]
        calc (1 - Real.exp (-|x - y|)) * (tc ^ β * x ^ β) * (tc ^ β * y ^ β)
            = (tc ^ β * tc ^ β) * (x ^ β * y ^ β * (1 - Real.exp (-|x - y|))) := by ring
          _ = tc ^ (2 * β) * (x ^ β * y ^ β * (1 - Real.exp (-|x - y|))) := by rw [htc2]
      rw [intervalIntegral.integral_congr_ae hcongr_y, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr_ae hcongr_x, intervalIntegral.integral_const_mul]
  rw [hpull, ← mul_assoc]
  congr 1
  have hsq : tc ^ (2 : ℝ) = tc ^ (2 : ℕ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [← hsq, ← rpow_add htc]
  congr 1
  ring

/-- Appendix B exact fourth-moment double integral formula for Markovian switching FBM
(Eqs. 34–55, `\label{sec:AppendixA}`). -/
theorem doubleIntegral_switchingCovMarkov_eq (H DPlus DMinus τPlus τMinus t : ℝ)
    (hH : 0 < H) (hτp : 0 < τPlus) (hτm : 0 < τMinus) (ht : 0 ≤ t) :
    3 * (4 * H) ^ 2 *
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
        switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) *
          (t - s) ^ (2 * H - 1) * (t - u) ^ (2 * H - 1) =
      12 * t ^ (4 * H) *
        ((switchingStationaryProbPlus τPlus τMinus * DPlus ^ 2 +
            switchingStationaryProbMinus τPlus τMinus * DMinus ^ 2) +
          4 * H *
            (switchingStationaryProbPlus τPlus τMinus *
              switchingStationaryProbMinus τPlus τMinus * (DPlus - DMinus) ^ 2) *
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
              ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
              (t / switchingCorrTime τPlus τMinus) ^ (n + 1)) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [zero_rpow (by positivity : 4 * H ≠ 0)]
  set pPlus := switchingStationaryProbPlus τPlus τMinus
  set pMinus := switchingStationaryProbMinus τPlus τMinus
  set tc := switchingCorrTime τPlus τMinus
  have htc : 0 < tc := switchingCorrTime_pos hτp hτm
  set C₁ := pPlus * DPlus ^ 2 + pMinus * DMinus ^ 2
  set C₂ := pPlus * pMinus * (DPlus - DMinus) ^ 2
  set β := 2 * H - 1
  have hβ : -1 < β := by dsimp only [β]; linarith
  have hβ1 : β + 1 = 2 * H := by dsimp only [β]; ring
  set T := t / tc
  have hT : 0 < T := div_pos htpos htc
  have hint_t : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ β) volume 0 t := by
    have h := (intervalIntegrable_rpow_of_gt_neg_one (a := 0) (b := t) hβ).comp_sub_left t
    simpa only [sub_self, sub_zero] using h.symm
  have hinner_split : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      (∫ u in (0 : ℝ)..t,
        switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) * (t - s) ^ β * (t - u) ^ β) =
      C₁ * (t - s) ^ β * (∫ u in (0 : ℝ)..t, (t - u) ^ β) -
        C₂ * ∫ u in (0 : ℝ)..t, (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β := by
    intro s hs
    have hcongr_u : ∀ u : ℝ,
        switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) * (t - s) ^ β * (t - u) ^ β =
          (C₁ * (t - s) ^ β) * (t - u) ^ β -
            C₂ * ((1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) := by
      intro u
      rw [switchingCovMarkov_def]
      dsimp only [C₁, C₂, pPlus, pMinus, tc]
      ring
    have hint_u1 : IntervalIntegrable (fun u : ℝ ↦ (C₁ * (t - s) ^ β) * (t - u) ^ β) volume 0 t :=
      hint_t.const_mul _
    have hint_u2 : IntervalIntegrable
        (fun u : ℝ ↦ C₂ * ((1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β))
        volume 0 t := by
      refine (hint_t.const_mul (|C₂| * (t - s) ^ β)).mono_fun'
        ((Measurable.aestronglyMeasurable (by fun_prop))) ?_
      rw [Set.uIoc_of_le htpos.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ (t - u) ^ β := rpow_nonneg (sub_nonneg.mpr hu.2) β
      have hs0 : 0 ≤ (t - s) ^ β := rpow_nonneg (sub_nonneg.mpr hs.2) β
      have h1 : 0 ≤ 1 - Real.exp (-|s - u| / tc) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) htc.le
      have h2 : 1 - Real.exp (-|s - u| / tc) ≤ 1 := by
        linarith [Real.exp_pos (-|s - u| / tc)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg h1 hs0) hu0)]
      calc |C₂| * ((1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β)
          ≤ |C₂| * (1 * (t - s) ^ β * (t - u) ^ β) := by gcongr
        _ = |C₂| * (t - s) ^ β * (t - u) ^ β := by ring
    simp_rw [hcongr_u]
    rw [intervalIntegral.integral_sub hint_u1 hint_u2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have houter_congr : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      (∫ u in (0 : ℝ)..t,
        switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) * (t - s) ^ β * (t - u) ^ β) =
      (C₁ * (∫ u in (0 : ℝ)..t, (t - u) ^ β)) * (t - s) ^ β -
        C₂ * ∫ u in (0 : ℝ)..t, (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β := by
    filter_upwards with s hs
    rw [Set.uIoc_of_le htpos.le] at hs
    rw [hinner_split s hs]
    ring
  have hint_s1 : IntervalIntegrable
      (fun s : ℝ ↦ (C₁ * (∫ u in (0 : ℝ)..t, (t - u) ^ β)) * (t - s) ^ β) volume 0 t :=
    hint_t.const_mul _
  have hint_s2 : IntervalIntegrable
      (fun s : ℝ ↦ C₂ * ∫ u in (0 : ℝ)..t,
        (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) volume 0 t := by
    have hint_inner_bound : IntervalIntegrable
        (fun s : ℝ ↦ |C₂| * ((t - s) ^ β * (∫ u in (0 : ℝ)..t, (t - u) ^ β))) volume 0 t :=
      (hint_t.mul_const _).const_mul _
    refine hint_inner_bound.mono_fun' ?_ ?_
    · have hmeas2 : Measurable
          (fun p : ℝ × ℝ ↦ (1 - Real.exp (-|p.1 - p.2| / tc)) * (t - p.1) ^ β * (t - p.2) ^ β) := by
        fun_prop
      have hsub_meas : AEStronglyMeasurable
          (fun s : ℝ ↦ ∫ u in Set.Ioc (0 : ℝ) t,
            (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β)
          (volume.restrict (Set.uIoc 0 t)) :=
        (hmeas2.aestronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Set.Ioc 0 t))).mono_measure Measure.restrict_le_self
      have heq_int :
          (fun s : ℝ ↦ C₂ * ∫ u in (0 : ℝ)..t,
            (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) =
          fun s : ℝ ↦ C₂ * ∫ u in Set.Ioc (0 : ℝ) t,
            (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β := by
        ext s
        rw [intervalIntegral.integral_of_le htpos.le]
      rw [heq_int]
      exact hsub_meas.const_mul C₂
    · rw [Set.uIoc_of_le htpos.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 ≤ (t - s) ^ β := rpow_nonneg (sub_nonneg.mpr hs.2) β
      have hnonneg_u : ∀ u ∈ Set.Icc (0 : ℝ) t,
          0 ≤ (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β := by
        intro u hu
        have hu0 : 0 ≤ (t - u) ^ β := rpow_nonneg (sub_nonneg.mpr hu.2) β
        have h1 : 0 ≤ 1 - Real.exp (-|s - u| / tc) := by
          rw [sub_nonneg, Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) htc.le
        positivity
      have hle_u : ∀ u ∈ Set.Icc (0 : ℝ) t,
          (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β ≤
            (t - s) ^ β * (t - u) ^ β := by
        intro u hu
        have hu0 : 0 ≤ (t - u) ^ β := rpow_nonneg (sub_nonneg.mpr hu.2) β
        have h2 : 1 - Real.exp (-|s - u| / tc) ≤ 1 := by
          linarith [Real.exp_pos (-|s - u| / tc)]
        calc (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β
            ≤ 1 * (t - s) ^ β * (t - u) ^ β := by gcongr
          _ = (t - s) ^ β * (t - u) ^ β := by ring
      have hint_u_lhs : IntervalIntegrable
          (fun u : ℝ ↦ (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) volume 0 t := by
        refine (hint_t.const_mul ((t - s) ^ β)).mono_fun'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        rw [Set.uIoc_of_le htpos.le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg_u u ⟨hu.1.le, hu.2⟩)]
        exact hle_u u ⟨hu.1.le, hu.2⟩
      have hint_u_rhs : IntervalIntegrable
          (fun u : ℝ ↦ (t - s) ^ β * (t - u) ^ β) volume 0 t :=
        hint_t.const_mul _
      have hint_nonneg :
          0 ≤ ∫ u in (0 : ℝ)..t, (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β :=
        intervalIntegral.integral_nonneg htpos.le hnonneg_u
      have hint_le :
          (∫ u in (0 : ℝ)..t, (1 - Real.exp (-|s - u| / tc)) * (t - s) ^ β * (t - u) ^ β) ≤
            (t - s) ^ β * ∫ u in (0 : ℝ)..t, (t - u) ^ β := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on htpos.le hint_u_lhs hint_u_rhs hle_u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hint_nonneg]
      exact mul_le_mul_of_nonneg_left hint_le (abs_nonneg C₂)
  rw [intervalIntegral.integral_congr_ae houter_congr,
    intervalIntegral.integral_sub hint_s1 hint_s2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow_sub_left hβ,
    doubleIntegral_rescale_sub_div (β := β) htc htpos,
    doubleIntegral_rpow_mul_one_sub_exp_abs hβ hT]
  simp_rw [doubleIntegral_pow_mul_abs_sub_pow hβ hT.le]
  have hterm :
      (∑' n : ℕ, ((-1 : ℝ) ^ n / ((n + 1).factorial : ℝ)) *
        (2 * ((n + 1).factorial : ℝ) * T ^ (2 * (β + 1) + (n + 1 : ℕ)) /
          ((2 * (β + 1) + (n + 1 : ℕ)) * risingFactorial (β + 1) ((n + 1) + 1)))) =
      -(T ^ (4 * H) / H) *
        ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
          ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
          T ^ (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hrf : risingFactorial (β + 1) ((n + 1) + 1) =
        (2 * H) * risingFactorial (2 * H + 1) (n + 1) := by
      rw [hβ1]
      exact risingFactorial_succ_left (2 * H) (n + 1)
    have hTpow : T ^ (2 * (β + 1) + ((n + 1 : ℕ) : ℝ)) = T ^ (4 * H) * T ^ (n + 1) := by
      have hexp : 2 * (β + 1) + ((n + 1 : ℕ) : ℝ) = 4 * H + ((n + 1 : ℕ) : ℝ) := by linarith
      rw [hexp, rpow_add hT, rpow_natCast]
    have h4H : 2 * (β + 1) + ((n + 1 : ℕ) : ℝ) = 4 * H + (n + 1 : ℕ) := by linarith
    rw [hrf, hTpow, h4H]
    have hneg1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
      rw [pow_succ']
      ring
    rw [hneg1]
    have hlin : 4 * H + ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrf0 : risingFactorial (2 * H + 1) (n + 1) ≠ 0 :=
      (risingFactorial_pos (by linarith) _).ne'
    field_simp [hfac, hH.ne', hlin, hrf0]
  rw [hterm]
  have htc_pow : tc ^ (2 * (β + 1)) * T ^ (4 * H) = t ^ (4 * H) := by
    have hexp : 2 * (β + 1) = 4 * H := by linarith
    rw [hexp]
    dsimp only [T]
    rw [div_rpow htpos.le htc.le, mul_div_cancel₀ _ (rpow_pos_of_pos htc _).ne']
  have hsq_t : (t ^ (β + 1)) ^ 2 = t ^ (4 * H) := by
    rw [hβ1, ← show (t ^ (2 * H)) ^ (2 : ℝ) = (t ^ (2 * H)) ^ (2 : ℕ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast],
      ← rpow_mul htpos.le]
    congr 1
    ring
  calc 3 * (4 * H) ^ 2 *
        (C₁ * (t ^ (β + 1) / (β + 1)) * (t ^ (β + 1) / (β + 1)) -
          C₂ * (tc ^ (2 * (β + 1)) * (-(T ^ (4 * H) / H) *
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
              ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
              T ^ (n + 1))))
      = 3 * (4 * H) ^ 2 * C₁ * ((t ^ (β + 1)) ^ 2 / (β + 1) ^ 2) +
          3 * (4 * H) ^ 2 / H * C₂ * (tc ^ (2 * (β + 1)) * T ^ (4 * H)) *
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
              ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
              T ^ (n + 1) := by ring
    _ = 3 * (4 * H) ^ 2 * C₁ * (t ^ (4 * H) / (2 * H) ^ 2) +
          3 * (4 * H) ^ 2 / H * C₂ * t ^ (4 * H) *
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
              ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
              T ^ (n + 1) := by rw [htc_pow, hsq_t, hβ1]
    _ = 12 * t ^ (4 * H) *
          (C₁ + 4 * H * C₂ *
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
              ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
              T ^ (n + 1)) := by
        field_simp [hH.ne']
        ring

/-- **Main Theorem (Eq. 22 `\label{eq:kurtosis}`)**: the exact kurtosis ratio of dichotomous
Markovian switching FBM equals `markovSwitchingKurtosisSeries H D_+ D_- τ_+ τ_- t` for all
`H > 0`, `τ_+, τ_- > 0`, `D_+, D_- ≥ 0` with `D_+ + D_- > 0`, and `t > 0`. -/
theorem kurtosis_markovSwitching_eq_series (H DPlus DMinus τPlus τMinus t : ℝ)
    (hH : 0 < H) (hτp : 0 < τPlus) (hτm : 0 < τMinus)
    (hDp : 0 ≤ DPlus) (hDm : 0 ≤ DMinus) (hDsum : 0 < DPlus + DMinus) (ht : 0 < t) :
    3 * (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
          switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) *
            (t - s) ^ (2 * H - 1) * (t - u) ^ (2 * H - 1)) /
        (∫ s in (0 : ℝ)..t,
          switchingMeanDiffusivity DPlus DMinus τPlus τMinus * (t - s) ^ (2 * H - 1)) ^ 2 =
      markovSwitchingKurtosisSeries H DPlus DMinus τPlus τMinus t := by
  rw [markovSwitchingKurtosisSeries_def]
  set pPlus := switchingStationaryProbPlus τPlus τMinus
  set pMinus := switchingStationaryProbMinus τPlus τMinus
  have hp : 0 < pPlus := switchingStationaryProbPlus_pos hτp hτm
  have hm : 0 < pMinus := switchingStationaryProbMinus_pos hτp hτm
  set meanDiff := switchingMeanDiffusivity DPlus DMinus τPlus τMinus
  have hmean_eq : meanDiff = DPlus * pPlus + DMinus * pMinus :=
    switchingMeanDiffusivity_def DPlus DMinus τPlus τMinus
  have hmean_pos : 0 < meanDiff := by
    rw [hmean_eq]
    by_cases hDp0 : 0 < DPlus
    · linarith [mul_pos hDp0 hp, mul_nonneg hDm hm.le]
    · have hDm0 : 0 < DMinus := by linarith
      linarith [mul_nonneg hDp hp.le, mul_pos hDm0 hm]
  have hden_int :
      (∫ s in (0 : ℝ)..t, meanDiff * (t - s) ^ (2 * H - 1)) =
        meanDiff * (t ^ (2 * H) / (2 * H)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow_sub_left (by linarith)]
    have hexp : 2 * H - 1 + 1 = 2 * H := by ring
    rw [hexp]
  rw [hden_int]
  have hnum := doubleIntegral_switchingCovMarkov_eq H DPlus DMinus τPlus τMinus t hH hτp hτm ht.le
  have hsq_t : (t ^ (2 * H)) ^ 2 = t ^ (4 * H) := by
    rw [← show (t ^ (2 * H)) ^ (2 : ℝ) = (t ^ (2 * H)) ^ (2 : ℕ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast],
      ← rpow_mul ht.le]
    congr 1
    ring
  have ht4 : t ^ (4 * H) ≠ 0 := (rpow_pos_of_pos ht _).ne'
  have h4H : (4 * H) ^ 2 ≠ 0 := by positivity
  calc 3 * (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
            switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) *
              (t - s) ^ (2 * H - 1) * (t - u) ^ (2 * H - 1)) /
          (meanDiff * (t ^ (2 * H) / (2 * H))) ^ 2
      = (3 * (4 * H) ^ 2 *
          ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
            switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) *
              (t - s) ^ (2 * H - 1) * (t - u) ^ (2 * H - 1)) /
          ((4 * H) ^ 2 * (meanDiff * (t ^ (2 * H) / (2 * H))) ^ 2) := by
        field_simp [h4H]
    _ = (12 * t ^ (4 * H) *
          ((pPlus * DPlus ^ 2 + pMinus * DMinus ^ 2) +
            4 * H * (pPlus * pMinus * (DPlus - DMinus) ^ 2) *
              ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
                ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
                (t / switchingCorrTime τPlus τMinus) ^ (n + 1))) /
          (4 * meanDiff ^ 2 * t ^ (4 * H)) := by
        rw [hnum]
        congr 1
        calc (4 * H) ^ 2 * (meanDiff * (t ^ (2 * H) / (2 * H))) ^ 2
            = 4 * meanDiff ^ 2 * (t ^ (2 * H)) ^ 2 := by field_simp [hH.ne']; ring
          _ = 4 * meanDiff ^ 2 * t ^ (4 * H) := by rw [hsq_t]
    _ = 3 * ((DPlus ^ 2 * pPlus + DMinus ^ 2 * pMinus) / (DPlus * pPlus + DMinus * pMinus) ^ 2 +
          (4 * (DPlus - DMinus) ^ 2 * pPlus * pMinus * H / (DPlus * pPlus + DMinus * pMinus) ^ 2) *
            ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) /
              ((4 * H + (n + 1 : ℕ)) * risingFactorial (2 * H + 1) (n + 1))) *
              (t / switchingCorrTime τPlus τMinus) ^ (n + 1)) := by
        rw [hmean_eq]
        have hden0 : DPlus * pPlus + DMinus * pMinus ≠ 0 := hmean_eq ▸ hmean_pos.ne'
        field_simp [ht4, hden0]
        ring

/-- **End-to-end Markovian SFBM Kurtosis Theorem (Eqs. 3, 13, 22)**: for heterogeneous FBM `X`
driven by the stationary dichotomous Markov switching process `markovSwitchingProcess` on
`markovSwitchingPathMeasure hτp hτm`, the kurtosis `kurtosis X (P_D.prod P_W)` at any `t > 0`
equals `markovSwitchingKurtosisSeries H D_+ D_- τ_+ τ_- t`. -/
theorem kurtosis_heterogeneousFBM_markovSwitching {Ω_W : Type*} [MeasurableSpace Ω_W]
    {P_W : Measure Ω_W} [IsProbabilityMeasure P_W] {H DPlus DMinus τPlus τMinus : ℝ}
    (hH : 0 < H) (hτp : 0 < τPlus) (hτm : 0 < τMinus)
    (hDp : 0 ≤ DPlus) (hDm : 0 ≤ DMinus) (hDsum : 0 < DPlus + DMinus) {t : ℝ≥0} (ht : 0 < t)
    {X : ((ℕ → ℝ) × (ℕ → Fin 2)) × Ω_W → ℝ} (hX_meas : Measurable X)
    (hX_law : ∀ ω_D : (ℕ → ℝ) × (ℕ → Fin 2), HasLaw (fun ω_W ↦ X (ω_D, ω_W))
      (gaussianReal 0
        ((4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
          markovSwitchingProcess DPlus DMinus (Real.toNNReal s) ω_D *
            ((t : ℝ) - s) ^ (2 * H - 1)).toNNReal)) P_W) :
    kurtosis X ((markovSwitchingPathMeasure hτp hτm).prod P_W) =
      markovSwitchingKurtosisSeries H DPlus DMinus τPlus τMinus t := by
  have hD_meas : Measurable (Function.uncurry (markovSwitchingProcess DPlus DMinus)) :=
    measurable_uncurry_markovSwitchingProcess DPlus DMinus
  have hD_nonneg : ∀ s ω_D, 0 ≤ markovSwitchingProcess DPlus DMinus s ω_D := by
    intro s ω_D
    rw [markovSwitchingProcess_def]
    split_ifs <;> assumption
  have hD_bdd : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, ∀ ω_D,
      markovSwitchingProcess DPlus DMinus s ω_D ≤ max DPlus DMinus := by
    intro s _ ω_D
    rw [markovSwitchingProcess_def]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hmean_s : ∀ s : ℝ,
      (∫ ω_D, markovSwitchingProcess DPlus DMinus (Real.toNNReal s) ω_D
        ∂markovSwitchingPathMeasure hτp hτm) =
      switchingMeanDiffusivity DPlus DMinus τPlus τMinus :=
    fun s ↦ integral_markovSwitchingProcess DPlus DMinus hτp hτm (Real.toNNReal s)
  have hcov_su : ∀ s u : ℝ,
      (∫ ω_D, markovSwitchingProcess DPlus DMinus (Real.toNNReal s) ω_D *
        markovSwitchingProcess DPlus DMinus (Real.toNNReal u) ω_D
        ∂markovSwitchingPathMeasure hτp hτm) =
      switchingCovMarkov DPlus DMinus τPlus τMinus
        ((Real.toNNReal s : ℝ) - (Real.toNNReal u : ℝ)) :=
    fun s u ↦ integral_mul_markovSwitchingProcess DPlus DMinus hτp hτm
      (Real.toNNReal s) (Real.toNNReal u)
  have hp : 0 < switchingStationaryProbPlus τPlus τMinus :=
    switchingStationaryProbPlus_pos hτp hτm
  have hm : 0 < switchingStationaryProbMinus τPlus τMinus :=
    switchingStationaryProbMinus_pos hτp hτm
  have hmean_pos : 0 < switchingMeanDiffusivity DPlus DMinus τPlus τMinus := by
    rw [switchingMeanDiffusivity_def]
    by_cases hDp0 : 0 < DPlus
    · linarith [mul_pos hDp0 hp, mul_nonneg hDm hm.le]
    · have hDm0 : 0 < DMinus := by linarith
      linarith [mul_nonneg hDp hp.le, mul_pos hDm0 hm]
  have hpos : 0 < ∫ s in (0 : ℝ)..(t : ℝ),
      (∫ ω_D, markovSwitchingProcess DPlus DMinus (Real.toNNReal s) ω_D
        ∂markovSwitchingPathMeasure hτp hτm) * ((t : ℝ) - s) ^ (2 * H - 1) := by
    simp_rw [hmean_s]
    rw [intervalIntegral.integral_const_mul, integral_rpow_sub_left (by linarith)]
    exact mul_pos hmean_pos (div_pos (rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _) (by linarith))
  rw [kurtosis_heterogeneousFBM hH hD_meas hD_nonneg t hD_bdd hX_meas hX_law hpos]
  simp_rw [hmean_s, hcov_su]
  have hcongr_num :
      (∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        switchingCovMarkov DPlus DMinus τPlus τMinus
          ((Real.toNNReal s : ℝ) - (Real.toNNReal u : ℝ)) *
          ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1)) =
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        switchingCovMarkov DPlus DMinus τPlus τMinus (s - u) *
          ((t : ℝ) - s) ^ (2 * H - 1) * ((t : ℝ) - u) ^ (2 * H - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hs
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u hu
    rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hu
    rw [Real.coe_toNNReal s hs.1.le, Real.coe_toNNReal u hu.1.le]
  rw [hcongr_num]
  exact kurtosis_markovSwitching_eq_series H DPlus DMinus τPlus τMinus (t : ℝ)
    hH hτp hτm hDp hDm hDsum (NNReal.coe_pos.mpr ht)

/-- Homogeneous limit (`D_+ = D_- = D ≠ 0`): the Markovian switching kurtosis series collapses to
the Gaussian kurtosis `K = 3` for all `t` (Section 4.1). -/
theorem markovSwitchingKurtosisSeries_eq_three_of_eq (H D τPlus τMinus t : ℝ)
    (hτp : 0 < τPlus) (hτm : 0 < τMinus) (hD : D ≠ 0) :
    markovSwitchingKurtosisSeries H D D τPlus τMinus t = 3 := by
  rw [markovSwitchingKurtosisSeries_def]
  have hsum := switchingStationaryProb_add_eq_one hτp hτm
  set pPlus := switchingStationaryProbPlus τPlus τMinus
  set pMinus := switchingStationaryProbMinus τPlus τMinus
  have hden : D * pPlus + D * pMinus = D := by
    calc D * pPlus + D * pMinus = D * (pPlus + pMinus) := by ring
      _ = D * 1 := by rw [hsum]
      _ = D := mul_one D
  have hnum : D ^ 2 * pPlus + D ^ 2 * pMinus = D ^ 2 := by
    calc D ^ 2 * pPlus + D ^ 2 * pMinus = D ^ 2 * (pPlus + pMinus) := by ring
      _ = D ^ 2 * 1 := by rw [hsum]
      _ = D ^ 2 := mul_one (D ^ 2)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, zero_div, add_zero, hden, hnum]
  field_simp [hD]

/-- Short-time limit (`t = 0`): the Markovian switching kurtosis series equals the two-component
Gaussian mixture kurtosis `gaussianMixtureKurtosis p_+ D_+ D_-` (Section 5, Eq. 24). -/
theorem markovSwitchingKurtosisSeries_zero_eq_gaussianMixtureKurtosis
    (H DPlus DMinus τPlus τMinus : ℝ) (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    markovSwitchingKurtosisSeries H DPlus DMinus τPlus τMinus 0 =
      gaussianMixtureKurtosis (switchingStationaryProbPlus τPlus τMinus) DPlus DMinus := by
  rw [markovSwitchingKurtosisSeries_def, gaussianMixtureKurtosis_def]
  have hsum := switchingStationaryProb_add_eq_one hτp hτm
  have hpminus :
      switchingStationaryProbMinus τPlus τMinus =
        1 - switchingStationaryProbPlus τPlus τMinus := by
    linarith
  simp only [zero_div, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, mul_zero, tsum_zero, add_zero, hpminus]
  ring

/-- Extremal bound at `t = 0` (`3 ≤ K(0) ≤ K_max(D_+ / D_-)`): for `D_+, D_- > 0` and
`τ_+, τ_- > 0`, the short-time Markovian SFBM kurtosis lies in `[3, 3 (c + 1)^2 / (4 c)]` where
`c = D_+ / D_-` (Section 5, Eq. 24). -/
theorem markovSwitchingKurtosisSeries_zero_le_max (H : ℝ) {DPlus DMinus τPlus τMinus : ℝ}
    (hDp : 0 < DPlus) (hDm : 0 < DMinus) (hτp : 0 < τPlus) (hτm : 0 < τMinus) :
    3 ≤ markovSwitchingKurtosisSeries H DPlus DMinus τPlus τMinus 0 ∧
      markovSwitchingKurtosisSeries H DPlus DMinus τPlus τMinus 0 ≤
        gaussianMixtureKurtosisMax (DPlus / DMinus) := by
  rw [markovSwitchingKurtosisSeries_zero_eq_gaussianMixtureKurtosis H DPlus DMinus τPlus τMinus
    hτp hτm, gaussianMixtureKurtosis_eq_ratio _ _ hDm]
  have hp0 : 0 ≤ switchingStationaryProbPlus τPlus τMinus :=
    (switchingStationaryProbPlus_pos hτp hτm).le
  have hp1 : switchingStationaryProbPlus τPlus τMinus ≤ 1 := by
    linarith [switchingStationaryProb_add_eq_one hτp hτm, switchingStationaryProbMinus_pos hτp hτm]
  exact ⟨three_le_gaussianMixtureKurtosisRatio hp0 hp1 (div_pos hDp hDm),
    gaussianMixtureKurtosisRatio_le_max hp0 hp1 (div_pos hDp hDm)⟩

/-! ### Non-Vacuity Witnesses on Canonical Domain Realizations -/

/-- Joint non-vacuity witness for `kurtosis_heterogeneousFBM` on canonical Wiener/Gaussian
carriers: instantiates `(D, X, P_D, P_W)` with `H = 3/10`, `D_+ = 10`, `D_- = 1`, `τ_+ = 1/4`,
`τ_- = 1/4`, `t = 3/100`, proving joint satisfiability of every hypothesis and matching the
Wiener-integral representation `heterogeneousFBMPath` via `BrownianReal.canonicalLaw`. -/
theorem exists_heterogeneousFBM_kurtosis_witness :
    ∃ (Ω_D Ω_W : Type) (_ : MeasurableSpace Ω_D) (_ : MeasurableSpace Ω_W)
      (P_D : Measure Ω_D) (P_W : Measure Ω_W)
      (_ : IsProbabilityMeasure P_D) (_ : IsProbabilityMeasure P_W)
      (D : ℝ≥0 → Ω_D → ℝ) (X : Ω_D × Ω_W → ℝ),
      Measurable (Function.uncurry D) ∧ (∀ s ω_D, 0 ≤ D s ω_D) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ≥0) (3 / 100 : ℝ≥0), ∀ ω_D, D s ω_D ≤ 10) ∧
      Measurable X ∧
      (∀ ω_D, HasLaw (fun ω_W ↦ X (ω_D, ω_W))
        (gaussianReal 0
          ((4 * (3 / 10 : ℝ) * ∫ s in (0 : ℝ)..((3 / 100 : ℝ≥0) : ℝ),
            D (Real.toNNReal s) ω_D *
              (((3 / 100 : ℝ≥0) : ℝ) - s) ^ (2 * (3 / 10 : ℝ) - 1)).toNNReal))
        P_W) ∧
      (∀ (ω_D : Ω_D) (hD_meas : Measurable (fun s ↦ D s ω_D)) (hD_nn : ∀ s, 0 ≤ D s ω_D)
        (hD_bdd : ∀ s ∈ Set.Ioc (0 : ℝ≥0) (3 / 100 : ℝ≥0), D s ω_D ≤ 10),
        HasLaw (fun ω_W ↦ X (ω_D, ω_W))
          (Measure.map (heterogeneousFBMPath BrownianReal.isPreBrownianReal_eval
            (by norm_num : (0 : ℝ) < 3 / 10) hD_meas hD_nn (3 / 100 : ℝ≥0) hD_bdd)
            BrownianReal.canonicalLaw) P_W) ∧
      (0 < ∫ s in (0 : ℝ)..((3 / 100 : ℝ≥0) : ℝ),
        (∫ ω_D, D (Real.toNNReal s) ω_D ∂P_D) *
          (((3 / 100 : ℝ≥0) : ℝ) - s) ^ (2 * (3 / 10 : ℝ) - 1)) ∧
      kurtosis X (P_D.prod P_W) =
        markovSwitchingKurtosisSeries (3 / 10) 10 1 (1 / 4) (1 / 4) (3 / 100) := by
  let H : ℝ := 3 / 10
  let DPlus : ℝ := 10
  let DMinus : ℝ := 1
  let τPlus : ℝ := 1 / 4
  let τMinus : ℝ := 1 / 4
  let t : ℝ≥0 := 3 / 100
  have hH : 0 < H := by norm_num [H]
  have hτp : 0 < τPlus := by norm_num [τPlus]
  have hτm : 0 < τMinus := by norm_num [τMinus]
  have hDp : 0 ≤ DPlus := by norm_num [DPlus]
  have hDm : 0 ≤ DMinus := by norm_num [DMinus]
  have hDsum : 0 < DPlus + DMinus := by norm_num [DPlus, DMinus]
  have ht : 0 < t := by norm_num [t]
  let D : ℝ≥0 → ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ := markovSwitchingProcess DPlus DMinus
  have hD_meas : Measurable (Function.uncurry D) :=
    measurable_uncurry_markovSwitchingProcess DPlus DMinus
  have hD_nonneg : ∀ s ω_D, 0 ≤ D s ω_D := fun s ω_D ↦ by
    dsimp only [D]
    rw [markovSwitchingProcess_def]
    split_ifs <;> norm_num [DPlus, DMinus]
  have hD_bdd : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, ∀ ω_D, D s ω_D ≤ 10 := fun s _ ω_D ↦ by
    dsimp only [D]
    rw [markovSwitchingProcess_def]
    split_ifs <;> norm_num [DPlus, DMinus]
  let v : ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ := fun ω_D ↦
    4 * H * ∫ s in (0 : ℝ)..(t : ℝ), D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)
  have hv_nonneg : ∀ ω_D, 0 ≤ v ω_D := fun ω_D ↦ by
    dsimp only [v]
    refine mul_nonneg (mul_nonneg (by norm_num) hH.le) ?_
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (hD_nonneg _ _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hv_meas : Measurable v := by
    have heq : v = fun ω_D ↦ 4 * H *
        ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1) := by
      ext ω_D
      dsimp only [v]
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    rw [heq]
    have hK_meas : Measurable (Function.uncurry fun ω_D s ↦
        D (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) :=
      (hD_meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        measurable_fst)).mul (by fun_prop)
    exact measurable_const.mul hK_meas.stronglyMeasurable.integral_prod_right.measurable
  let X : ((ℕ → ℝ) × (ℕ → Fin 2)) × ℝ → ℝ := fun p ↦ Real.sqrt (v p.1) * p.2
  have hX_meas : Measurable X := (hv_meas.comp measurable_fst).sqrt.mul measurable_snd
  have hX_law : ∀ ω_D, HasLaw (fun ω_W : ℝ ↦ X (ω_D, ω_W))
      (gaussianReal 0 ((v ω_D).toNNReal)) (gaussianReal 0 1) := fun ω_D ↦ by
    refine ⟨(by fun_prop : Measurable (fun z : ℝ ↦ Real.sqrt (v ω_D) * z)).aemeasurable, ?_⟩
    rw [show (fun ω_W : ℝ ↦ X (ω_D, ω_W)) = (fun z : ℝ ↦ Real.sqrt (v ω_D) * z) from rfl,
      gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    push_cast
    rw [Real.sq_sqrt (hv_nonneg ω_D), Real.coe_toNNReal _ (hv_nonneg ω_D)]
  have hpos : 0 < ∫ s in (0 : ℝ)..(t : ℝ),
      (∫ ω_D, D (Real.toNNReal s) ω_D ∂markovSwitchingPathMeasure hτp hτm) *
        ((t : ℝ) - s) ^ (2 * H - 1) := by
    have hmean_s : ∀ s : ℝ,
        (∫ ω_D, D (Real.toNNReal s) ω_D ∂markovSwitchingPathMeasure hτp hτm) =
          switchingMeanDiffusivity DPlus DMinus τPlus τMinus :=
      fun s ↦ integral_markovSwitchingProcess DPlus DMinus hτp hτm (Real.toNNReal s)
    simp_rw [hmean_s]
    rw [intervalIntegral.integral_const_mul, integral_rpow_sub_left (by linarith)]
    have hmean_pos : 0 < switchingMeanDiffusivity DPlus DMinus τPlus τMinus := by
      rw [switchingMeanDiffusivity_def, switchingStationaryProbPlus_def,
        switchingStationaryProbMinus_def]
      norm_num [DPlus, DMinus, τPlus, τMinus]
    exact mul_pos hmean_pos (div_pos (rpow_pos_of_pos (NNReal.coe_pos.mpr ht) _) (by linarith))
  refine ⟨(ℕ → ℝ) × (ℕ → Fin 2), ℝ, inferInstance, inferInstance,
    markovSwitchingPathMeasure hτp hτm, gaussianReal 0 1, inferInstance, inferInstance,
    D, X, hD_meas, hD_nonneg, hD_bdd, hX_meas, hX_law, ?_, hpos, ?_⟩
  · intro ω_D hD_meas_ω hD_nn_ω hD_bdd_ω
    have hfbm := hasLaw_heterogeneousFBMPath BrownianReal.isPreBrownianReal_eval hH
      hD_meas_ω hD_nn_ω t hD_bdd_ω
    refine ⟨(by fun_prop : Measurable (fun z : ℝ ↦ Real.sqrt (v ω_D) * z)).aemeasurable, ?_⟩
    rw [(hX_law ω_D).map_eq, hfbm.map_eq]
  · exact kurtosis_heterogeneousFBM_markovSwitching hH hτp hτm hDp hDm hDsum ht hX_meas hX_law

/-- Direct joint non-vacuity witness for `kurtosis_heterogeneousFBM_markovSwitching` on
non-degenerate parameters (`H = 3/10`, `D_+ = 10`, `D_- = 1`, `τ_+ = 1/4`, `τ_- = 1/4`,
`t = 3/100`), verifying that `kurtosis` strictly exceeds the Gaussian baseline `3`
at `t = 0`. -/
theorem exists_markovSwitching_sfbm_kurtosis_witness :
    ∃ (Ω_W : Type) (_ : MeasurableSpace Ω_W) (P_W : Measure Ω_W) (_ : IsProbabilityMeasure P_W)
      (X : ((ℕ → ℝ) × (ℕ → Fin 2)) × Ω_W → ℝ),
      Measurable X ∧
      (∀ ω_D : (ℕ → ℝ) × (ℕ → Fin 2), HasLaw (fun ω_W ↦ X (ω_D, ω_W))
        (gaussianReal 0
          ((4 * (3 / 10 : ℝ) * ∫ s in (0 : ℝ)..((3 / 100 : ℝ≥0) : ℝ),
            markovSwitchingProcess 10 1 (Real.toNNReal s) ω_D *
              (((3 / 100 : ℝ≥0) : ℝ) - s) ^ (2 * (3 / 10 : ℝ) - 1)).toNNReal)) P_W) ∧
      kurtosis X ((markovSwitchingPathMeasure (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 4)).prod P_W) =
        markovSwitchingKurtosisSeries (3 / 10) 10 1 (1 / 4) (1 / 4) (3 / 100) ∧
      3 < markovSwitchingKurtosisSeries (3 / 10) 10 1 (1 / 4) (1 / 4) 0 := by
  let H : ℝ := 3 / 10
  let τPlus : ℝ := 1 / 4
  let τMinus : ℝ := 1 / 4
  let t : ℝ≥0 := 3 / 100
  have hH : 0 < H := by norm_num [H]
  have hτp : 0 < τPlus := by norm_num [τPlus]
  have hτm : 0 < τMinus := by norm_num [τMinus]
  have hD_meas : Measurable (Function.uncurry (markovSwitchingProcess 10 1)) :=
    measurable_uncurry_markovSwitchingProcess 10 1
  have hD_nonneg : ∀ s ω_D, 0 ≤ markovSwitchingProcess 10 1 s ω_D := fun s ω_D ↦ by
    rw [markovSwitchingProcess_def]
    split_ifs <;> norm_num
  let v : ((ℕ → ℝ) × (ℕ → Fin 2)) → ℝ := fun ω_D ↦
    4 * H * ∫ s in (0 : ℝ)..(t : ℝ),
      markovSwitchingProcess 10 1 (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)
  have hv_nonneg : ∀ ω_D, 0 ≤ v ω_D := fun ω_D ↦ by
    dsimp only [v]
    refine mul_nonneg (mul_nonneg (by norm_num) hH.le) ?_
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (hD_nonneg _ _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hv_meas : Measurable v := by
    have heq : v = fun ω_D ↦ 4 * H *
        ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
          markovSwitchingProcess 10 1 (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1) := by
      ext ω_D
      dsimp only [v]
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    rw [heq]
    have hK_meas : Measurable (Function.uncurry fun ω_D s ↦
        markovSwitchingProcess 10 1 (Real.toNNReal s) ω_D * ((t : ℝ) - s) ^ (2 * H - 1)) :=
      (hD_meas.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        measurable_fst)).mul (by fun_prop)
    exact measurable_const.mul hK_meas.stronglyMeasurable.integral_prod_right.measurable
  let X : ((ℕ → ℝ) × (ℕ → Fin 2)) × ℝ → ℝ := fun p ↦ Real.sqrt (v p.1) * p.2
  have hX_meas : Measurable X := (hv_meas.comp measurable_fst).sqrt.mul measurable_snd
  have hX_law : ∀ ω_D, HasLaw (fun ω_W : ℝ ↦ X (ω_D, ω_W))
      (gaussianReal 0 ((v ω_D).toNNReal)) (gaussianReal 0 1) := fun ω_D ↦ by
    refine ⟨(by fun_prop : Measurable (fun z : ℝ ↦ Real.sqrt (v ω_D) * z)).aemeasurable, ?_⟩
    rw [show (fun ω_W : ℝ ↦ X (ω_D, ω_W)) = (fun z : ℝ ↦ Real.sqrt (v ω_D) * z) from rfl,
      gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    push_cast
    rw [Real.sq_sqrt (hv_nonneg ω_D), Real.coe_toNNReal _ (hv_nonneg ω_D)]
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, X, hX_meas, hX_law, ?_, ?_⟩
  · exact kurtosis_heterogeneousFBM_markovSwitching hH hτp hτm (by norm_num) (by norm_num)
      (by norm_num) (by norm_num : (0 : ℝ≥0) < 3 / 100) hX_meas hX_law
  · rw [markovSwitchingKurtosisSeries_zero_eq_gaussianMixtureKurtosis _ 10 1 (1 / 4) (1 / 4)
      hτp hτm, gaussianMixtureKurtosis_def, switchingStationaryProbPlus_def]
    norm_num

end Papers.arxiv_2501_10472
