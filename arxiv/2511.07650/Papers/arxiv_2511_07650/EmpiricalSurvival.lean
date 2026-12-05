module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Moments.SubGaussian

/-!
# Poisson Fourth Moments, Borel–Cantelli Convergence, and Empirical Survival

Develops the Poisson moment bounds, `L^4 → a.s.` Borel–Cantelli convergence, and uniform empirical
survival convergence for `arXiv:2511.07650v2`:

- Exact third/fourth raw moments and fourth central moment of a Poisson count
  (`integral_cube_map_cast_poissonMeasure`, `integral_pow_four_map_cast_poissonMeasure`,
  `integral_sub_mean_pow_four_poissonMeasure`).
- Borel–Cantelli `L^4 → a.s.` convergence (`tendsto_zero_ae_of_integral_pow_four_le`).
- Uniform almost-sure empirical survival convergence for random sample size `K n` with
  `K n / n → ρ` (`tendsto_sup_empiricalSurvival_ae`), proved via Hoeffding's inequality and
  quantile bracketing (replacing the DKW step in Proposition 3.4 / Proposition 4.4).

## Main declarations

- `Papers.«arxiv-2511.07650».integral_cube_map_cast_poissonMeasure`
- `Papers.«arxiv-2511.07650».integral_pow_four_map_cast_poissonMeasure`
- `Papers.«arxiv-2511.07650».integral_sub_mean_pow_four_poissonMeasure`
- `Papers.«arxiv-2511.07650».tendsto_zero_ae_of_integral_pow_four_le`
- `Papers.«arxiv-2511.07650».tendsto_sup_empiricalSurvival_ae`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

/-! ### Poisson fourth central moment and `L^4 → a.s.` Borel–Cantelli -/

section PoissonMomentsAndBC

private lemma descFactorial_eq_poly (k : ℕ) :
    ((k.descFactorial 4 : ℝ) + 6 * (k.descFactorial 3 : ℝ) +
        7 * (k.descFactorial 2 : ℝ) + (k.descFactorial 1 : ℝ)) = (k : ℝ) ^ 4 ∧
      ((k.descFactorial 3 : ℝ) + 3 * (k.descFactorial 2 : ℝ) +
        (k.descFactorial 1 : ℝ)) = (k : ℝ) ^ 3 := by
  have hd1 : (k.descFactorial 1 : ℝ) = (k : ℝ) := by simp
  have hd2 : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rcases k with _ | k
    · simp
    · simp [Nat.descFactorial_succ]; ring
  have hd3 : (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rcases k with _ | _ | k
    · simp
    · simp [Nat.descFactorial_succ]
    · simp [Nat.descFactorial_succ]; ring
  have hd4 : (k.descFactorial 4 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    rcases k with _ | _ | _ | k
    · simp
    · simp [Nat.descFactorial_succ]
    · simp [Nat.descFactorial_succ]
    · simp [Nat.descFactorial_succ]; ring
  rw [hd1, hd2, hd3, hd4]
  constructor <;> ring

/-- Exact third raw moment of a Poisson distribution: `E[K^3] = r^3 + 3 r^2 + r`. -/
theorem integral_cube_map_cast_poissonMeasure (r : ℝ≥0) :
    ∫ x, x ^ 3 ∂Po(ℝ, r) = (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + r := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  have h2 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2
  have h3 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 3
  have hcomb := (h3.add (h2.mul_left 3)).add h1
  have htsum : (∫ k : ℕ, (k : ℝ) ^ 3 ∂poissonMeasure r) =
      (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + (r : ℝ) := by
    rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    convert hcomb.tsum_eq using 1
    · refine tsum_congr fun k ↦ ?_
      rw [← (descFactorial_eq_poly k).2]
      ring
    · ring
  simpa only [Function.comp_def] using htsum

/-- Exact fourth raw moment of a Poisson distribution: `E[K^4] = r^4 + 6 r^3 + 7 r^2 + r`. -/
theorem integral_pow_four_map_cast_poissonMeasure (r : ℝ≥0) :
    ∫ x, x ^ 4 ∂Po(ℝ, r) = (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + r := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  have h2 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2
  have h3 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 3
  have h4 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 4
  have hcomb := ((h4.add (h3.mul_left 6)).add (h2.mul_left 7)).add h1
  have htsum : (∫ k : ℕ, (k : ℝ) ^ 4 ∂poissonMeasure r) =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) := by
    rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    convert hcomb.tsum_eq using 1
    · refine tsum_congr fun k ↦ ?_
      rw [← (descFactorial_eq_poly k).1]
      ring
    · ring
  simpa only [Function.comp_def] using htsum

/-- Exact fourth central moment of a Poisson distribution: `E[(K - r)^4] = 3 r^2 + r`. -/
theorem integral_sub_mean_pow_four_poissonMeasure (r : ℝ≥0) :
    ∫ x : ℝ, (x - r) ^ 4 ∂Po(ℝ, r) = 3 * (r : ℝ) ^ 2 + r := by
  have hint (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) Po(ℝ, r) := by
    have h_nat : Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (poissonMeasure r) := by
      simpa [Real.rpow_natCast] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r (by positivity : (0 : ℝ) ≤ k)
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr h_nat
  have hexp : (fun x : ℝ ↦ (x - r) ^ 4) =
      (fun x ↦ (x ^ 4 - 4 * (r : ℝ) * x ^ 3) + 6 * (r : ℝ) ^ 2 * x ^ 2 -
        4 * (r : ℝ) ^ 3 * x ^ 1 + (r : ℝ) ^ 4) := by
    ext x
    ring
  have h12 : Integrable (fun x : ℝ ↦ x ^ 4 - 4 * (r : ℝ) * x ^ 3) Po(ℝ, r) :=
    (hint 4).sub ((hint 3).const_mul _)
  have h123 : Integrable (fun x : ℝ ↦ (x ^ 4 - 4 * (r : ℝ) * x ^ 3) +
      6 * (r : ℝ) ^ 2 * x ^ 2) Po(ℝ, r) :=
    h12.add ((hint 2).const_mul _)
  have h1234 : Integrable (fun x : ℝ ↦ ((x ^ 4 - 4 * (r : ℝ) * x ^ 3) +
      6 * (r : ℝ) ^ 2 * x ^ 2) - 4 * (r : ℝ) ^ 3 * x ^ 1) Po(ℝ, r) :=
    h123.sub ((hint 1).const_mul _)
  rw [hexp, integral_add h1234 (integrable_const _), integral_sub h123 ((hint 1).const_mul _),
    integral_add h12 ((hint 2).const_mul _), integral_sub (hint 4) ((hint 3).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    show (∫ x : ℝ, x ^ (1 : ℕ) ∂Po(ℝ, r)) = ∫ x : ℝ, x ∂Po(ℝ, r) by simp,
    TauCeti.Probability.integral_id_map_cast_poissonMeasure,
    TauCeti.Probability.integral_sq_map_cast_poissonMeasure,
    integral_cube_map_cast_poissonMeasure, integral_pow_four_map_cast_poissonMeasure]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Borel–Cantelli `L^4 → a.s.` convergence criterion: if `E[(X n)^4] ≤ C / (n : ℝ) ^ 2` for
all `n ≥ 1`, then `X n → 0` almost surely. -/
theorem tendsto_zero_ae_of_integral_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n)) {C : ℝ}
    (hbd : ∀ n : ℕ, 1 ≤ n → Integrable (fun ω ↦ |X n ω| ^ (4 : ℕ)) P ∧
      ∫ ω, |X n ω| ^ (4 : ℕ) ∂P ≤ C / (n : ℝ) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  have heps (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω| < ε := by
    let E : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |X n ω|}
    have hE_meas (n : ℕ) : MeasurableSet (E n) :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hX_meas n))
    have hprob (n : ℕ) (hn : 1 ≤ n) : P.real (E n) ≤ (C / ε ^ 4) / (n : ℝ) ^ 2 := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun ω ↦ pow_nonneg (abs_nonneg (X n ω)) 4) (hbd n hn).1 (ε ^ 4)
      have hset : {ω | ε ^ 4 ≤ |X n ω| ^ (4 : ℕ)} = E n := by
        ext ω
        simp only [mem_ofPred_eq, E]
        exact pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) (by decide)
      rw [hset] at hmarkov
      have hmarkov' : ε ^ 4 * P.real (E n) ≤ C / (n : ℝ) ^ 2 := by
        have hm1 : P.real (E n) = (P (E n)).toReal := rfl
        rw [hm1]
        exact hmarkov.trans (hbd n hn).2
      rw [← le_div_iff₀' (by positivity : 0 < ε ^ 4)] at hmarkov'
      exact hmarkov'.trans_eq (by ring)
    have hsum : Summable (fun n ↦ P.real (E n)) := by
      have hs : Summable (fun n : ℕ ↦ (C / ε ^ 4) * ((n : ℝ) ^ 2)⁻¹) :=
        ((Real.summable_nat_pow_inv (p := 2)).mpr one_lt_two).mul_left (C / ε ^ 4)
      have hs_tail : Summable fun n : ℕ ↦
          if n = 0 then P.real (E 0) else (C / ε ^ 4) * ((n : ℝ) ^ 2)⁻¹ := by
        rw [← summable_nat_add_iff 1]
        simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte] using hs.comp_injective Nat.succ_injective
      refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hs_tail
      cases n with
      | zero => simp
      | succ k => simpa [div_eq_mul_inv] using hprob (k + 1) (Nat.le_add_left 1 k)
    have hzero : P {ω | ∃ᶠ n in atTop, ω ∈ E n} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_eq_zero_of_summable_measureReal hsum)
      simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
      exact fun m ↦ let ⟨n, hn, hmem⟩ := frequently_atTop.mp hω m; ⟨n, hn, hmem⟩
    have hnot : ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, ω ∈ E n := by
      rw [ae_iff]
      simpa only [mem_ofPred_eq, Classical.not_not] using hzero
    filter_upwards [hnot] with ω hω
    rw [Filter.not_frequently] at hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop, |X n ω| < 1 / ((m : ℝ) + 1) := by
    rw [ae_all_iff]
    exact fun m ↦ heps (1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN n hn).trans hm

end PoissonMomentsAndBC

/-! ### Uniform empirical survival convergence via Hoeffding & quantile bracketing -/

section UniformEmpiricalSurvival

private lemma hoeffding_indicator_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} (hV_meas : ∀ i, Measurable (V i))
    (hV_indep : iIndepFun V P) {F : Measure ℝ}
    (hV_law : ∀ i, HasLaw (V i) F P) {S : Set ℝ} (hS : MeasurableSet S)
    {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, S.indicator (fun _ ↦ (1 : ℝ)) (V i ω) -
        F.real S|} ≤
      2 * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
  let p : ℝ := F.real S
  let Y : ℕ → Ω → ℝ := fun i ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (V i ω) - p
  have hY_meas (i : ℕ) : Measurable (Y i) :=
    ((measurable_const.indicator hS).comp (hV_meas i)).sub_const p
  have hY_indep : iIndepFun Y P :=
    hV_indep.comp (fun _ x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x - p)
      (fun _ ↦ (measurable_const.indicator hS).sub_const p)
  have hY_mean (i : ℕ) : ∫ ω, Y i ω ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (V i ω)) P :=
      Integrable.of_bound (((measurable_const.indicator hS).comp (hV_meas i)).aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ by by_cases h : V i ω ∈ S <;> simp [h])
    have hint : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (V i ω) ∂P =
        ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂F := by
      rw [← (hV_law i).map_eq, integral_map (hV_meas i).aemeasurable
        ((measurable_const.indicator hS).aestronglyMeasurable)]
    rw [integral_sub h1 (integrable_const p), hint, integral_indicator hS, setIntegral_const,
      smul_eq_mul, mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hY_subG (i : ℕ) : HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0) ^ 2) P := by
    have hmem : ∀ᵐ ω ∂P, Y i ω ∈ Icc (-p) (1 - p) := ae_of_all _ fun ω ↦ by
      dsimp only [Y]; by_cases h : V i ω ∈ S <;> simp [h]
    have hc : ‖(1 - p) - (-p)‖₊ / 2 = (1 / 2 : ℝ≥0) := by
      ext; simp [show (1 - p) - (-p) = (1 : ℝ) by ring]
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas i).aemeasurable hmem (hY_mean i)
  have hnegY_subG (i : ℕ) : HasSubgaussianMGF (-Y i) ((1 / 2 : ℝ≥0) ^ 2) P := by
    have hmem : ∀ᵐ ω ∂P, -Y i ω ∈ Icc (-(1 - p)) p := ae_of_all _ fun ω ↦ by
      dsimp only [Y]; by_cases h : V i ω ∈ S <;> simp [h]
    have hc : ‖p - (-(1 - p))‖₊ / 2 = (1 / 2 : ℝ≥0) := by ext; simp
    rw [← hc]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas i).neg.aemeasurable hmem
      (by simp [integral_neg, hY_mean i])
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hce : Real.exp (-((k : ℝ) * δ) ^ 2 /
        (2 * ((∑ _i ∈ Finset.range k, ((1 / 2 : ℝ≥0) ^ 2) : ℝ≥0) : ℝ))) =
      Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
    congr 1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp
  have htail_pos : P.real {ω | (k : ℝ) * δ ≤ ∑ i ∈ Finset.range k, Y i ω} ≤
      Real.exp (-2 * (k : ℝ) * δ ^ 2) :=
    (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2)
      (s := Finset.range k) (fun i _ ↦ hY_subG i) (mul_nonneg hk0.le hδ)).trans_eq hce
  have htail_neg : P.real {ω | (k : ℝ) * δ ≤ ∑ i ∈ Finset.range k, (-Y i) ω} ≤
      Real.exp (-2 * (k : ℝ) * δ ^ 2) :=
    (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (hY_indep.comp (fun _ x ↦ -x)
      (fun _ ↦ measurable_neg)) (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2) (s := Finset.range k)
      (fun i _ ↦ hnegY_subG i) (mul_nonneg hk0.le hδ)).trans_eq hce
  have hsub : {ω | δ ≤ |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        S.indicator (fun _ ↦ (1 : ℝ)) (V i ω) - p|} ⊆
      {ω | (k : ℝ) * δ ≤ ∑ i ∈ Finset.range k, Y i ω} ∪
        {ω | (k : ℝ) * δ ≤ ∑ i ∈ Finset.range k, (-Y i) ω} := by
    intro ω hω
    have hsum_eq : ∑ i ∈ Finset.range k, Y i ω =
        (∑ i ∈ Finset.range k, S.indicator (fun _ ↦ (1 : ℝ)) (V i ω)) - (k : ℝ) * p := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hneg_eq : ∑ i ∈ Finset.range k, (-Y i) ω =
        (k : ℝ) * p - ∑ i ∈ Finset.range k, S.indicator (fun _ ↦ (1 : ℝ)) (V i ω) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum_eq]; ring
    have hmul : (k : ℝ) * δ ≤ |(∑ i ∈ Finset.range k,
        S.indicator (fun _ ↦ (1 : ℝ)) (V i ω)) - (k : ℝ) * p| := by
      have h1 := mul_le_mul_of_nonneg_left hω hk0.le
      nth_rw 2 [← abs_of_pos hk0] at h1
      rw [← abs_mul, mul_sub, ← mul_assoc, one_div, mul_inv_cancel₀ hk0.ne', one_mul] at h1
      exact h1
    rcases le_abs.mp hmul with h1 | h2
    · exact Or.inl (by simp only [mem_ofPred_eq, hsum_eq]; exact h1)
    · exact Or.inr (by simp only [mem_ofPred_eq, hneg_eq]; linarith)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma cdf_uniform_bound_Iio {F₁ F₂ : Measure ℝ}
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] {ε : ℝ}
    (h : ∀ t : ℝ, |cdf F₁ t - cdf F₂ t| ≤ ε) (x : ℝ) :
    |F₁.real (Iio x) - F₂.real (Iio x)| ≤ ε := by
  rw [← Measure.leftLim_cdf F₁ x, ← Measure.leftLim_cdf F₂ x]
  have hlt : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝[<] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ by
      simp only [one_div, mem_Iio, sub_lt_self_iff, inv_pos]; positivity⟩
    simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := ((cdf F₁).mono.tendsto_leftLim x).comp hlt
  have h2 := ((cdf F₂).mono.tendsto_leftLim x).comp hlt
  exact le_of_tendsto (h1.sub h2).abs (Eventually.of_forall fun n ↦ h (x - 1 / ((n : ℝ) + 1)))

private lemma quantile_bracket_sup_bound {M : ℕ} (hM : 2 ≤ M)
    {F_n F_lim : Measure ℝ} [IsProbabilityMeasure F_n] [IsProbabilityMeasure F_lim]
    {ε : ℝ} (hε : ∀ t : ℝ, |cdf F_n t - cdf F_lim t| ≤ ε)
    {S_gt S_ge : ℝ → ℝ} (hS_mono : ∀ ⦃x y⦄, x < y → S_ge y ≤ S_gt x ∧ S_gt y ≤ S_gt x)
    (hS_range : ∀ x, 0 ≤ S_gt x ∧ S_gt x ≤ 1)
    {B : ℝ} (hB_gt : ∀ j : ℕ, 1 ≤ j → j < M →
      |S_gt (F_lim.quantile ((j : ℝ) / M)) - (1 - cdf F_n (F_lim.quantile ((j : ℝ) / M)))| ≤ B)
    (hB_ge : ∀ j : ℕ, 1 ≤ j → j < M →
      |S_ge (F_lim.quantile ((j : ℝ) / M)) -
        (1 - F_n.real (Iio (F_lim.quantile ((j : ℝ) / M))))| ≤ B)
    (t : ℝ) :
    |S_gt t - (1 - cdf F_lim t)| ≤ 1 / (M : ℝ) + ε + B := by
  let q : ℕ → ℝ := fun j ↦ F_lim.quantile ((j : ℝ) / M)
  have hM0 : (0 : ℝ) < M := by positivity
  have hIio (x : ℝ) : |F_n.real (Iio x) - F_lim.real (Iio x)| ≤ ε :=
    cdf_uniform_bound_Iio hε x
  have hcase_lt1 (ht : t < q 1) : |S_gt t - (1 - cdf F_lim t)| ≤ 1 / (M : ℝ) + ε + B := by
    have h1_lt : (1 : ℕ) < M := hM
    have hcdf : cdf F_lim t < 1 / (M : ℝ) :=
      (Measure.lt_quantile_iff F_lim (by positivity) ((div_lt_one hM0).mpr
        (by exact_mod_cast h1_lt))).mp (by simpa [q] using ht)
    have hup : S_gt t - (1 - cdf F_lim t) ≤ 1 / (M : ℝ) := by linarith [(hS_range t).2]
    have hS_ge_le : S_ge (q 1) ≤ S_gt t := (hS_mono ht).1
    have hIio_q1 : F_lim.real (Iio (q 1)) ≤ 1 / (M : ℝ) := by
      simpa [q] using Measure.measureReal_Iio_quantile_le F_lim (t := 1 / (M : ℝ)) (by positivity)
    have hB1 := abs_le.mp (hB_ge 1 le_rfl h1_lt)
    have hI1 := abs_le.mp (hIio (q 1))
    change -B ≤ S_ge (q 1) - (1 - F_n.real (Iio (q 1))) ∧ _ at hB1
    have hlo : (1 - cdf F_lim t) - S_gt t ≤ 1 / (M : ℝ) + ε + B := by
      have h0 : 0 ≤ cdf F_lim t := cdf_nonneg F_lim t
      linarith [hB1.1, hI1.2]
    rw [abs_le]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB_gt 1 le_rfl h1_lt)
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
    exact ⟨by linarith, by linarith⟩
  have hcase_geLast (ht : q (M - 1) ≤ t) :
      |S_gt t - (1 - cdf F_lim t)| ≤ 1 / (M : ℝ) + ε + B := by
    have hm1_pos : 1 ≤ M - 1 := Nat.le_sub_of_add_le (by omega)
    have hm1_lt : M - 1 < M := Nat.sub_lt (by omega) one_pos
    have hcdf : ((M - 1 : ℕ) : ℝ) / M ≤ cdf F_lim t :=
      (Measure.quantile_le_iff F_lim (by positivity)
        ((div_lt_one hM0).mpr (by exact_mod_cast hm1_lt))).mp ht
    have hcdf' : 1 - 1 / (M : ℝ) ≤ cdf F_lim t := by
      refine hcdf.trans_eq' ?_
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      field_simp
    have hSt_le : S_gt t ≤ S_gt (q (M - 1)) := by
      rcases eq_or_lt_of_le ht with heq | hlt
      · rw [heq]
      · exact (hS_mono hlt).2
    have hBm1 := abs_le.mp (hB_gt (M - 1) hm1_pos hm1_lt)
    have hIm1 := abs_le.mp (hε (q (M - 1)))
    have hcdf_q : 1 - 1 / (M : ℝ) ≤ cdf F_lim (q (M - 1)) := by
      have hqle := Measure.le_cdf_quantile F_lim
        ((div_lt_one hM0).mpr (by exact_mod_cast hm1_lt) : ((M - 1 : ℕ) : ℝ) / M < 1)
      refine hqle.trans_eq' ?_
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      field_simp
    have hup : S_gt t - (1 - cdf F_lim t) ≤ 1 / (M : ℝ) + ε + B := by
      have h1 : cdf F_lim t ≤ 1 := cdf_le_one F_lim t
      linarith [hBm1.2, hIm1.1]
    have hlo : (1 - cdf F_lim t) - S_gt t ≤ 1 / (M : ℝ) := by linarith [(hS_range t).1]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB_gt (M - 1) hm1_pos hm1_lt)
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  by_cases hlt1 : t < q 1
  · exact hcase_lt1 hlt1
  · push Not at hlt1
    by_cases hgeLast : q (M - 1) ≤ t
    · exact hcase_geLast hgeLast
    · push Not at hgeLast
      have hm1_pos : 1 ≤ M - 1 := Nat.le_sub_of_add_le hM
      let Sset : Finset ℕ := (Finset.Icc 1 (M - 1)).filter fun j ↦ q j ≤ t
      have h1_mem : 1 ∈ Sset := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm1_pos⟩, hlt1⟩
      let j := Sset.max' ⟨1, h1_mem⟩
      have hj_mem := Finset.max'_mem Sset ⟨1, h1_mem⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hj_mem
      have hj1 : 1 ≤ j := hj_mem.1.1
      have hj_ub : j ≤ M - 1 := hj_mem.1.2
      have hjt : q j ≤ t := hj_mem.2
      have hj_lt_last : j < M - 1 := by
        refine lt_of_le_of_ne hj_ub ?_
        intro heq
        rw [heq] at hjt
        exact hgeLast.not_ge hjt
      have hj1_le_last : j + 1 ≤ M - 1 := Nat.succ_le_of_lt hj_lt_last
      have htj1 : t < q (j + 1) := by
        by_contra hle
        push Not at hle
        have hj1_mem : j + 1 ∈ Sset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj1_le_last⟩, hle⟩
        have := Finset.le_max' Sset (j + 1) hj1_mem
        omega
      have hj_ltM : j < M := Nat.lt_of_le_of_lt hj_ub (Nat.sub_lt (by omega) one_pos)
      have hj1_ltM : j + 1 < M := Nat.lt_of_le_of_lt hj1_le_last (Nat.sub_lt (by omega) one_pos)
      have hcdf_lo : (j : ℝ) / M ≤ cdf F_lim t :=
        (Measure.quantile_le_iff F_lim (by positivity)
          ((div_lt_one hM0).mpr (by exact_mod_cast hj_ltM))).mp hjt
      have hcdf_hi : cdf F_lim t < ((j + 1 : ℕ) : ℝ) / M :=
        (Measure.lt_quantile_iff F_lim (by positivity)
          ((div_lt_one hM0).mpr (by exact_mod_cast hj1_ltM))).mp htj1
      have hS_up : S_gt t ≤ S_gt (q j) := by
        rcases eq_or_lt_of_le hjt with heq | hlt
        · rw [heq]
        · exact (hS_mono hlt).2
      have hS_lo : S_ge (q (j + 1)) ≤ S_gt t := (hS_mono htj1).1
      have hBj := abs_le.mp (hB_gt j hj1 hj_ltM)
      have hBj1 := abs_le.mp (hB_ge (j + 1) (Nat.le_add_left 1 j) hj1_ltM)
      have hEj := abs_le.mp (hε (q j))
      have hIj1 := abs_le.mp (hIio (q (j + 1)))
      have hcdf_qj : (j : ℝ) / M ≤ cdf F_lim (q j) :=
        Measure.le_cdf_quantile F_lim ((div_lt_one hM0).mpr (by exact_mod_cast hj_ltM))
      have hIio_qj1 : F_lim.real (Iio (q (j + 1))) ≤ ((j + 1 : ℕ) : ℝ) / M := by
        simpa [q] using Measure.measureReal_Iio_quantile_le F_lim
          (t := ((j + 1 : ℕ) : ℝ) / M) (by positivity)
      have hgap : ((j + 1 : ℕ) : ℝ) / M - (j : ℝ) / M = 1 / (M : ℝ) := by
        push_cast
        ring
      have hup : S_gt t - (1 - cdf F_lim t) ≤ 1 / (M : ℝ) + ε + B := by
        linarith [hS_up, hBj.2, hEj.1, hcdf_qj, hcdf_hi, hgap]
      have hlo : (1 - cdf F_lim t) - S_gt t ≤ 1 / (M : ℝ) + ε + B := by
        linarith [hS_lo, hBj1.1, hIj1.2, hIio_qj1, hcdf_lo, hgap]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

private def empSurvErr {Ω : Type*} (q : ℕ → ℝ) (F : Measure ℝ) (V : ℕ → Ω → ℝ)
    (M k : ℕ) (hM1 : 1 ≤ M - 1) (ω : Ω) : ℝ :=
  Finset.sup' (Finset.Icc 1 (M - 1)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ fun j ↦
    max (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (if q j < V i ω then (1 : ℝ) else 0) - (1 - cdf F (q j))|)
        (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (if q j ≤ V i ω then (1 : ℝ) else 0) - (1 - F.real (Iio (q j)))|)

private lemma measurable_empSurvErr {Ω : Type*} [MeasurableSpace Ω] (q : ℕ → ℝ) (F : Measure ℝ)
    {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i)) (M k : ℕ) (hM1 : 1 ≤ M - 1) :
    Measurable (empSurvErr q F V M k hM1) := by
  let g : ℕ → Ω → ℝ := fun j ω ↦
    max (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (if q j < V i ω then (1 : ℝ) else 0) - (1 - cdf F (q j))|)
        (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (if q j ≤ V i ω then (1 : ℝ) else 0) - (1 - F.real (Iio (q j)))|)
  have hg (j : ℕ) : Measurable (g j) := by
    have m1 : Measurable fun ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        (if q j < V i ω then (1 : ℝ) else 0) - (1 - cdf F (q j)) :=
      ((Finset.measurable_sum (Finset.range k) fun i _ ↦ Measurable.ite
        (measurableSet_lt measurable_const (hV i)) measurable_const measurable_const).const_mul
        (1 / (k : ℝ))).sub_const (1 - cdf F (q j))
    have m2 : Measurable fun ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
        (if q j ≤ V i ω then (1 : ℝ) else 0) - (1 - F.real (Iio (q j))) :=
      ((Finset.measurable_sum (Finset.range k) fun i _ ↦ Measurable.ite
        (measurableSet_le measurable_const (hV i)) measurable_const measurable_const).const_mul
        (1 / (k : ℝ))).sub_const (1 - F.real (Iio (q j)))
    exact (continuous_abs.measurable.comp m1).max (continuous_abs.measurable.comp m2)
  have heq : empSurvErr q F V M k hM1 =
      (Finset.Icc 1 (M - 1)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ g := by
    ext ω
    exact (Finset.sup'_apply ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ g ω).symm
  rw [heq]
  exact Finset.measurable_sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩ fun j _ ↦ hg j

private lemma empSurvErr_gt_le {Ω : Type*} (q : ℕ → ℝ) (F : Measure ℝ) (V : ℕ → Ω → ℝ)
    {M k : ℕ} (hM1 : 1 ≤ M - 1) {j : ℕ} (hj1 : 1 ≤ j) (hj_le : j ≤ M - 1) (ω : Ω) :
    |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (if q j < V i ω then (1 : ℝ) else 0) -
        (1 - cdf F (q j))| ≤ empSurvErr q F V M k hM1 ω := by
  dsimp only [empSurvErr]
  exact (le_max_left _ _).trans (Finset.le_sup' (f := fun j' ↦ max
    (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (if q j' < V i ω then (1 : ℝ) else 0) -
      (1 - cdf F (q j'))|)
    (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (if q j' ≤ V i ω then (1 : ℝ) else 0) -
      (1 - F.real (Iio (q j')))|)) (Finset.mem_Icc.mpr ⟨hj1, hj_le⟩))

private lemma empSurvErr_ge_le {Ω : Type*} (q : ℕ → ℝ) (F : Measure ℝ) (V : ℕ → Ω → ℝ)
    {M k : ℕ} (hM1 : 1 ≤ M - 1) {j : ℕ} (hj1 : 1 ≤ j) (hj_le : j ≤ M - 1) (ω : Ω) :
    |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (if q j ≤ V i ω then (1 : ℝ) else 0) -
        (1 - F.real (Iio (q j)))| ≤ empSurvErr q F V M k hM1 ω := by
  dsimp only [empSurvErr]
  exact (le_max_right _ _).trans (Finset.le_sup' (f := fun j' ↦ max
    (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (if q j' < V i ω then (1 : ℝ) else 0) -
      (1 - cdf F (q j'))|)
    (|(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (if q j' ≤ V i ω then (1 : ℝ) else 0) -
      (1 - F.real (Iio (q j')))|)) (Finset.mem_Icc.mpr ⟨hj1, hj_le⟩))

/-- Uniform almost-sure convergence of empirical survival functions for random sample size `K n`
satisfying `K n / n → ρ` almost surely, when service times are i.i.d. with law `F_meas n`
converging uniformly in CDF to `F_lim` and independent of `K n`. -/
theorem tendsto_sup_empiricalSurvival_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ → Ω → ℕ} (hK_meas : ∀ n, Measurable (K n))
    {V : ℕ → ℕ → Ω → ℝ} (hV_meas : ∀ n i, Measurable (V n i))
    (hV_indep : ∀ n, iIndepFun (V n) P)
    (hKV_indep : ∀ n, IndepFun (K n) (fun ω i ↦ V n i ω) P)
    {F_meas : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (F_meas n)]
    (hV_law : ∀ n i, HasLaw (V n i) (F_meas n) P)
    {F_lim : Measure ℝ} [IsProbabilityMeasure F_lim]
    (hF_unif : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |cdf (F_meas n) t - cdf F_lim t| ≤ ε)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hK_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (K n ω : ℝ) / (n : ℝ)) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω), (if t < V n i ω then (1 : ℝ) else 0) -
        ρ * (1 - cdf F_lim t)| ≤ ε := by
  rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
  · filter_upwards [hK_lim] with ω hω ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω) ε hε
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn t
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hKn := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hKn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnn : 0 ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω),
        (if t < V n i ω then (1 : ℝ) else 0) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs <;> norm_num
    have hle : (1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω),
        (if t < V n i ω then (1 : ℝ) else 0) ≤ (K n ω : ℝ) / (n : ℝ) := by
      calc (1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω),
            (if t < V n i ω then (1 : ℝ) else 0)
          ≤ (1 / (n : ℝ)) * ∑ _i ∈ Finset.range (K n ω), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            split_ifs <;> norm_num
        _ = (K n ω : ℝ) / (n : ℝ) := by simp [div_eq_mul_inv, mul_comm]
    rw [zero_mul, sub_zero, abs_of_nonneg hnn]
    exact hle.trans hKn.le
  · have hm_ae (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ∀ t : ℝ, |(1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω),
          (if t < V n i ω then (1 : ℝ) else 0) - ρ * (1 - cdf F_lim t)| ≤
            ((4 : ℝ) + 3 * ρ) / ((m : ℝ) + 2) := by
      let M : ℕ := m + 2
      have hM : 2 ≤ M := Nat.le_add_left 2 m
      have hM1 : 1 ≤ M - 1 := Nat.le_sub_of_add_le hM
      let δ : ℝ := 1 / (M : ℝ)
      have hδ : 0 < δ := by positivity
      let q : ℕ → ℝ := fun j ↦ F_lim.quantile ((j : ℝ) / M)
      let H_ev (n : ℕ) : Set Ω := {ω | ρ * (n : ℝ) / 2 < (K n ω : ℝ)}
      let E_ev (n : ℕ) : Set Ω := H_ev n ∩ {ω | δ ≤ empSurvErr q (F_meas n) (V n) M (K n ω) hM1 ω}
      have hH_meas (n : ℕ) : MeasurableSet (H_ev n) :=
        measurableSet_lt measurable_const (Measurable.of_discrete.comp (hK_meas n))
      have hE_meas (n : ℕ) : MeasurableSet (E_ev n) := by
        refine (hH_meas n).inter ?_
        have heq : {ω | δ ≤ empSurvErr q (F_meas n) (V n) M (K n ω) hM1 ω} =
            ⋃ k : ℕ, {ω | K n ω = k} ∩ {ω | δ ≤ empSurvErr q (F_meas n) (V n) M k hM1 ω} := by
          ext ω; simp
        rw [heq]
        exact MeasurableSet.iUnion fun k ↦
          (measurableSet_eq_fun (hK_meas n) measurable_const).inter
            (measurableSet_le measurable_const
              (measurable_empSurvErr q (F_meas n) (hV_meas n) M k hM1))
      have hB_prob (n k : ℕ) (hk : 1 ≤ k) :
          P.real {ω | δ ≤ empSurvErr q (F_meas n) (V n) M k hM1 ω} ≤
            (4 * (M : ℝ)) * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
        let E_gt (j : ℕ) : Set Ω := {ω | δ ≤ |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (if q j < V n i ω then (1 : ℝ) else 0) - (1 - cdf (F_meas n) (q j))|}
        let E_ge (j : ℕ) : Set Ω := {ω | δ ≤ |(1 / (k : ℝ)) * ∑ i ∈ Finset.range k,
          (if q j ≤ V n i ω then (1 : ℝ) else 0) - (1 - (F_meas n).real (Iio (q j)))|}
        have hsub : {ω | δ ≤ empSurvErr q (F_meas n) (V n) M k hM1 ω} ⊆
            ⋃ j ∈ Finset.Icc 1 (M - 1), (E_gt j ∪ E_ge j) := by
          intro ω hω
          rw [mem_ofPred_eq] at hω
          dsimp only [empSurvErr] at hω
          obtain ⟨j, hj, hle⟩ := (Finset.le_sup'_iff ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩⟩).mp hω
          exact mem_biUnion hj (le_max_iff.mp hle)
        have hle1 := measureReal_mono (μ := P) hsub (measure_ne_top P _)
        have hle2 := measureReal_biUnion_finset_le (μ := P) (Finset.Icc 1 (M - 1))
          (fun j ↦ E_gt j ∪ E_ge j)
        have hterm (j : ℕ) : P.real (E_gt j ∪ E_ge j) ≤ 4 * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
          refine (measureReal_union_le _ _).trans ?_
          have h1 := hoeffding_indicator_tail (hV_meas n) (hV_indep n) (hV_law n)
            (S := Ioi (q j)) measurableSet_Ioi hk hδ.le
          have h2 := hoeffding_indicator_tail (hV_meas n) (hV_indep n) (hV_law n)
            (S := Ici (q j)) measurableSet_Ici hk hδ.le
          have heq1 : (F_meas n).real (Ioi (q j)) = 1 - cdf (F_meas n) (q j) :=
            Measure.measureReal_Ioi_eq_one_sub_cdf (F_meas n) (q j)
          have heq2 : (F_meas n).real (Ici (q j)) = 1 - (F_meas n).real (Iio (q j)) := by
            rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
          simp only [indicator_apply, mem_Ioi, mem_Ici, heq1, heq2] at h1 h2
          change P.real (E_gt j) ≤ _ at h1; change P.real (E_ge j) ≤ _ at h2; linarith
        have hsum_le : ∑ j ∈ Finset.Icc 1 (M - 1), P.real (E_gt j ∪ E_ge j) ≤
            (M : ℝ) * (4 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) := by
          calc ∑ j ∈ Finset.Icc 1 (M - 1), P.real (E_gt j ∪ E_ge j)
              ≤ ∑ _j ∈ Finset.Icc 1 (M - 1), 4 * Real.exp (-2 * (k : ℝ) * δ ^ 2) :=
                Finset.sum_le_sum fun j _ ↦ hterm j
            _ = ((Finset.Icc 1 (M - 1)).card : ℝ) * (4 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) := by
                simp [nsmul_eq_mul]
            _ ≤ (M : ℝ) * (4 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [Nat.card_Icc]; exact_mod_cast (by omega : M - 1 + 1 - 1 ≤ M)
        exact hle1.trans (hle2.trans (hsum_le.trans_eq (by ring)))
      have hE_prob (n : ℕ) :
          P.real (E_ev n) ≤ (4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2) := by
        let G_ev (k : ℕ) : Set Ω :=
          {ω | K n ω = k} ∩ {ω | δ ≤ empSurvErr q (F_meas n) (V n) M k hM1 ω}
        have hE_eq : E_ev n = ⋃ k ∈ {k : ℕ | ρ * (n : ℝ) / 2 < (k : ℝ)}, G_ev k := by
          ext ω; simp [E_ev, H_ev, G_ev]
        have hdisj : Pairwise (Disjoint on G_ev) := fun a b hab ↦
          disjoint_left.mpr fun ω ha hb ↦ hab (ha.1.symm.trans hb.1)
        have hG_meas (k : ℕ) : MeasurableSet (G_ev k) :=
          (measurableSet_eq_fun (hK_meas n) measurable_const).inter
            (measurableSet_le measurable_const
              (measurable_empSurvErr q (F_meas n) (hV_meas n) M k hM1))
        have hP_union : P (E_ev n) =
            ∑' k : ℕ, if ρ * (n : ℝ) / 2 < (k : ℝ) then P (G_ev k) else 0 := by
          rw [hE_eq, measure_biUnion (Set.to_countable _) (fun a _ b _ hab ↦ hdisj hab)
            (fun k _ ↦ hG_meas k), tsum_subtype {k : ℕ | ρ * (n : ℝ) / 2 < (k : ℝ)}
              (fun k ↦ P (G_ev k))]
          simp only [Set.indicator_apply, mem_ofPred_eq]
        have hind (k : ℕ) : P (G_ev k) =
            P {ω | K n ω = k} * P {ω | δ ≤ empSurvErr q (F_meas n) (V n) M k hM1 ω} := by
          let φ : (ℕ → ℝ) → ℝ := empSurvErr q (F_meas n) (fun i f ↦ f i) M k hM1
          have hφ : Measurable φ := measurable_empSurvErr q (F_meas n) measurable_pi_apply M k hM1
          have hKV := (hKV_indep n).comp measurable_id hφ
          have hiff := indepFun_iff_measure_inter_preimage_eq_mul.mp hKV
          exact hiff {k} (Ici δ) (measurableSet_singleton k) measurableSet_Ici
        have hG_bound (k : ℕ) :
            (if ρ * (n : ℝ) / 2 < (k : ℝ) then P (G_ev k) else 0) ≤
              ENNReal.ofReal ((4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2)) *
                P {ω | K n ω = k} := by
          split_ifs with hk_gt
          · have hk1 : 1 ≤ k := by
              have h0 : (0 : ℝ) < k := (by positivity : (0 : ℝ) ≤ ρ * (n : ℝ) / 2).trans_lt hk_gt
              exact_mod_cast h0
            have hexp : Real.exp (-2 * (k : ℝ) * δ ^ 2) ≤ Real.exp (-ρ * (n : ℝ) * δ ^ 2) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
            have hPB : P {ω | δ ≤ empSurvErr q (F_meas n) (V n) M k hM1 ω} ≤
                ENNReal.ofReal ((4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2)) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
              exact ENNReal.ofReal_le_ofReal ((hB_prob n k hk1).trans
                (mul_le_mul_of_nonneg_left hexp (by positivity)))
            rw [hind k, mul_comm]
            exact mul_le_mul_of_nonneg_right hPB bot_le
          · exact bot_le
        have hsum_part : ∑' k : ℕ, P {ω | K n ω = k} = 1 := by
          have hdisjK : Pairwise (Disjoint on fun k ↦ {ω | K n ω = k}) :=
            fun a b hab ↦ disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
          rw [← measure_iUnion hdisjK (fun k ↦ measurableSet_eq_fun (hK_meas n) measurable_const),
            show (⋃ k : ℕ, {ω | K n ω = k}) = univ by ext ω; simp, measure_univ]
        have hP_le : P (E_ev n) ≤
            ENNReal.ofReal ((4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2)) := by
          calc P (E_ev n)
              = ∑' k : ℕ, if ρ * (n : ℝ) / 2 < (k : ℝ) then P (G_ev k) else 0 := hP_union
            _ ≤ ∑' k : ℕ, ENNReal.ofReal ((4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2)) *
                  P {ω | K n ω = k} := tsum_le_tsum hG_bound
            _ = ENNReal.ofReal ((4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2)) *
                  ∑' k : ℕ, P {ω | K n ω = k} := ENNReal.tsum_mul_left
            _ = ENNReal.ofReal ((4 * (M : ℝ)) * Real.exp (-ρ * (n : ℝ) * δ ^ 2)) := by
                rw [hsum_part, mul_one]
        rw [measureReal_def]
        exact ((ENNReal.toReal_le_toReal (measure_ne_top P _)
          ENNReal.ofReal_ne_top).mpr hP_le).trans (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
      have hsummable : Summable (fun n ↦ P.real (E_ev n)) := by
        let r_exp : ℝ := Real.exp (-ρ * δ ^ 2)
        have hr_lt : r_exp < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_iff.mpr hδ.ne'])
        have hgeom : Summable (fun n : ℕ ↦ (4 * (M : ℝ)) * r_exp ^ n) :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left (4 * (M : ℝ))
        have hs_tail : Summable fun n : ℕ ↦
            if n = 0 then P.real (E_ev 0) else (4 * (M : ℝ)) * r_exp ^ n := by
          rw [← summable_nat_add_iff 1]
          simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte] using hgeom.comp_injective Nat.succ_injective
        refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hs_tail
        cases n with
        | zero => simp
        | succ k =>
          have hpow_eq : r_exp ^ (k + 1) = Real.exp (-ρ * ((k + 1 : ℕ) : ℝ) * δ ^ 2) := by
            dsimp only [r_exp]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hpow_eq] using
            hE_prob (k + 1)
      have hae_zero : P {ω | ∃ᶠ n in atTop, ω ∈ E_ev n} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_)
          (measure_limsup_eq_zero_of_summable_measureReal hsummable)
        simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter,
          mem_iUnion]
        exact fun m ↦ let ⟨n, hn, hmem⟩ := frequently_atTop.mp hω m; ⟨n, hn, hmem⟩
      have hae_notE : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E_ev n := by
        have hnot : ∀ᵐ ω ∂P, ¬ ∃ᶠ n in atTop, ω ∈ E_ev n := by
          rw [ae_iff]; simpa only [mem_ofPred_eq, Classical.not_not] using hae_zero
        filter_upwards [hnot] with ω hω
        rwa [Filter.not_frequently] at hω
      have hF_ev := hF_unif δ hδ
      filter_upwards [hae_notE, hK_lim] with ω hωE hωK
      have hH_ev : ∀ᶠ n : ℕ in atTop, ω ∈ H_ev n := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hωK) (ρ / 2) (half_pos hρ_pos)
        filter_upwards [eventually_ge_atTop (max N 1)] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1).trans hn
        have hdist := (abs_lt.mp (hN n ((le_max_left N 1).trans hn))).1
        have hgt : ρ / 2 < (K n ω : ℝ) / (n : ℝ) := by linarith
        have hmul := mul_lt_mul_of_pos_right hgt hn_pos
        rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
        change ρ * (n : ℝ) / 2 < (K n ω : ℝ)
        linarith
      have hK_ev : ∀ᶠ n : ℕ in atTop, |(K n ω : ℝ) / (n : ℝ) - ρ| ≤ δ := by
        obtain ⟨Nk, hNk⟩ := (Metric.tendsto_atTop.mp hωK) δ hδ
        exact eventually_atTop.mpr ⟨Nk, fun n hn ↦ (hNk n hn).le⟩
      filter_upwards [hωE, hH_ev, hK_ev, hF_ev, eventually_ge_atTop 1] with
          n hnE hnH hnK hnF _hn1 t
      have hnB : empSurvErr q (F_meas n) (V n) M (K n ω) hM1 ω < δ := by
        by_contra hle; exact hnE ⟨hnH, not_lt.mp hle⟩
      have hk1 : 1 ≤ K n ω := by
        have h0 : (0 : ℝ) < K n ω := (by positivity : (0 : ℝ) ≤ ρ * (n : ℝ) / 2).trans_lt hnH
        exact_mod_cast h0
      let S_gt : ℝ → ℝ := fun x ↦ (1 / (K n ω : ℝ)) * ∑ i ∈ Finset.range (K n ω),
        (if x < V n i ω then (1 : ℝ) else 0)
      let S_ge : ℝ → ℝ := fun x ↦ (1 / (K n ω : ℝ)) * ∑ i ∈ Finset.range (K n ω),
        (if x ≤ V n i ω then (1 : ℝ) else 0)
      have hS_mono : ∀ ⦃x y : ℝ⦄, x < y → S_ge y ≤ S_gt x ∧ S_gt y ≤ S_gt x := fun x y hxy ↦ by
        constructor <;> refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (by positivity)
        · split_ifs with h1 h2 <;> first | exact le_rfl | exact False.elim (h2 (hxy.trans_le h1)) |
            exact zero_le_one
        · split_ifs with h1 h2 <;> first | exact le_rfl | exact False.elim (h2 (hxy.trans h1)) |
            exact zero_le_one
      have hS_range (x : ℝ) : 0 ≤ S_gt x ∧ S_gt x ≤ 1 := by
        constructor
        · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
          split_ifs <;> norm_num
        · calc S_gt x
              ≤ (1 / (K n ω : ℝ)) * ∑ _i ∈ Finset.range (K n ω), (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
                split_ifs <;> norm_num
            _ = 1 := by
                have hk0 : (K n ω : ℝ) ≠ 0 := by exact_mod_cast (by omega : K n ω ≠ 0)
                simp [hk0]
      have hqbd := quantile_bracket_sup_bound hM hnF hS_mono hS_range
        (fun j hj1 hjM ↦ empSurvErr_gt_le q (F_meas n) (V n) hM1 hj1 (Nat.le_sub_one_of_lt hjM) ω)
        (fun j hj1 hjM ↦ empSurvErr_ge_le q (F_meas n) (V n) hM1 hj1 (Nat.le_sub_one_of_lt hjM) ω) t
      have hsurv_eq : (1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω),
          (if t < V n i ω then (1 : ℝ) else 0) = ((K n ω : ℝ) / (n : ℝ)) * S_gt t := by
        dsimp only [S_gt]
        have hk0 : (K n ω : ℝ) ≠ 0 := by exact_mod_cast (by omega : K n ω ≠ 0)
        field_simp
      rw [hsurv_eq]
      have h1_cdf : |1 - cdf F_lim t| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (cdf_le_one F_lim t))]
        linarith [cdf_nonneg F_lim t]
      have hqbd' : |S_gt t - (1 - cdf F_lim t)| ≤ 3 * δ := by
        calc |S_gt t - (1 - cdf F_lim t)|
            ≤ δ + δ + empSurvErr q (F_meas n) (V n) M (K n ω) hM1 ω := hqbd
          _ ≤ δ + δ + δ := by linarith
          _ = 3 * δ := by ring
      calc |((K n ω : ℝ) / (n : ℝ)) * S_gt t - ρ * (1 - cdf F_lim t)|
          = |((K n ω : ℝ) / (n : ℝ) - ρ) * (1 - cdf F_lim t) +
              ((K n ω : ℝ) / (n : ℝ)) * (S_gt t - (1 - cdf F_lim t))| := by
            congr 1; ring
        _ ≤ |((K n ω : ℝ) / (n : ℝ) - ρ) * (1 - cdf F_lim t)| +
              |((K n ω : ℝ) / (n : ℝ)) * (S_gt t - (1 - cdf F_lim t))| := abs_add_le _ _
        _ = |(K n ω : ℝ) / (n : ℝ) - ρ| * |1 - cdf F_lim t| +
              ((K n ω : ℝ) / (n : ℝ)) * |S_gt t - (1 - cdf F_lim t)| := by
            rw [abs_mul, abs_mul, show |(K n ω : ℝ) / (n : ℝ)| = (K n ω : ℝ) / (n : ℝ) from
              abs_of_nonneg (by positivity)]
        _ ≤ δ * 1 + (ρ + δ) * (3 * δ) := by
            have hK_ub : (K n ω : ℝ) / (n : ℝ) ≤ ρ + δ := by
              have h2 := (abs_le.mp hnK).2
              linarith
            gcongr
        _ ≤ (4 + 3 * ρ) * δ := by
            have hδ_le_1 : δ ≤ 1 := by
              dsimp only [δ, M]
              exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ m + 2)) (by positivity)
            nlinarith
        _ = ((4 : ℝ) + 3 * ρ) / ((m : ℝ) + 2) := by dsimp only [δ, M]; push_cast; ring
    have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
        |(1 / (n : ℝ)) * ∑ i ∈ Finset.range (K n ω), (if t < V n i ω then (1 : ℝ) else 0) -
          ρ * (1 - cdf F_lim t)| ≤ ((4 : ℝ) + 3 * ρ) / ((m : ℝ) + 2) := by
      rw [ae_all_iff]
      exact hm_ae
    filter_upwards [hall] with ω hω ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt ((4 + 3 * ρ) / ε)
    have hlt : ((4 : ℝ) + 3 * ρ) / ((m : ℝ) + 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 4 + 3 * ρ < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      nlinarith
    exact (hω m).mono fun n hn t ↦ (hn t).trans hlt

end UniformEmpiricalSurvival

end Papers.arxiv_2511_07650
