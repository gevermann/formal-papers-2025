module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.AsymptoticNormality
public import Papers.arxiv_2505_08565.BootstrapTest
public import Papers.arxiv_2505_08565.EmpiricalLikelihoodFinite
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Jackknife and Adjusted Jackknife Empirical Likelihood Wilks Theorems

Asymptotic $\chi^2_1$ null limit distributions for the jackknife empirical log-likelihood ratio
statistic $-2 \log \mathcal{R}$ (Theorem 3, `\label{thm3}`) and the adjusted jackknife empirical
log-likelihood ratio statistic $-2 \log \mathcal{R}^{ad}$ (Theorem 4, `\label{thm4}`), together
with a concrete jackknife-studentized normal-approximation corollary, for Avhad, Lahiri, and
Kattumannil (`arXiv:2505.08565`), proved under standard Lean axioms.

## Main declarations

- `tendstoInDistribution_jelWilksStat_of_departureDelta_eq_zero`,
  `tendstoInDistribution_jelWilksStat_null`,
  `tendstoInDistribution_jelWilksStat_chiSquared_null`: $\chi^2_1$ convergence in distribution of
  `jelWilksStat (symmetryJackknifePseudoValue x)` under `departureDelta μ = 0` and under
  `IsSymmetricMeasure μ`, plus the standalone `TauCeti.Probability.chiSquaredMeasure 1` limit
  (Theorem 3, `\label{thm3}`).
- `tendstoInDistribution_ajelWilksStat_of_departureDelta_eq_zero`,
  `tendstoInDistribution_ajelWilksStat_null`,
  `tendstoInDistribution_ajelWilksStat_chiSquared_null`: $\chi^2_1$ convergence in distribution of
  `ajelWilksStat x` under `departureDelta μ = 0` and under `IsSymmetricMeasure μ`, plus the
  standalone `TauCeti.Probability.chiSquaredMeasure 1` limit (Theorem 4, `\label{thm4}`).
- `tendstoInDistribution_studentized_symmetryUStat_jackknife_null`: standard normal convergence in
  distribution of the jackknife-studentized statistic
  $\sqrt{n + 1}\,\widehat{\Delta}_{n+1} / \widehat{\sigma}_{\mathrm{jack}}$ under
  `IsSymmetricMeasure μ`.

## Source correspondence

- `tendstoInDistribution_jelWilksStat_of_departureDelta_eq_zero`,
  `tendstoInDistribution_jelWilksStat_null`,
  `tendstoInDistribution_jelWilksStat_chiSquared_null`: Section 3.1, Theorem 3 (`\label{thm3}`,
  lines 486–504).
- `tendstoInDistribution_ajelWilksStat_of_departureDelta_eq_zero`,
  `tendstoInDistribution_ajelWilksStat_null`,
  `tendstoInDistribution_ajelWilksStat_chiSquared_null`: Section 3.2, Theorem 4 (`\label{thm4}`,
  lines 546–569).
- `tendstoInDistribution_studentized_symmetryUStat_jackknife_null`: Section 3, studentized
  normal-approximation test (lines 419–422) instantiated with the jackknife variance estimator
  from Section 3.1 (`\label{vi}`, lines 450–454 and 490).

## Formalization notes

None for Theorems 3 and 4 (`\label{thm3}`, `\label{thm4}`); the finite-sample multiplier
criterion (`\label{LM}`) is discussed in `EmpiricalLikelihoodFinite.lean` and
`Papers/arxiv-2505.08565/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08565

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-- Local probability-measure instance for `TauCeti.Probability.chiSquaredMeasure 1`. -/
local instance instIsProbabilityMeasureChiSquaredOne :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one

section Helpers

private lemma measurable_symmetryJackknifePseudoValue (n : ℕ) (i : Fin (n + 1)) :
    Measurable (fun x : Fin (n + 1) → ℝ ↦ symmetryJackknifePseudoValue x i) := by
  simp_rw [symmetryJackknifePseudoValue_apply, jackknifePseudoValue_def,
    jackknifeReplicate_apply, smul_eq_mul]
  have hrem : Measurable (fun x : Fin (n + 1) → ℝ ↦ i.removeNth x) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)
  exact (measurable_const.mul measurable_symmetryUStat).sub
    (measurable_const.mul (measurable_symmetryUStat.comp hrem))

private lemma measurable_ajelPseudoValue (n : ℕ) (j : Fin (n + 2)) :
    Measurable (fun x : Fin (n + 1) → ℝ ↦ ajelPseudoValue x j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp_rw [ajelPseudoValue_last]
    exact measurable_const.mul measurable_symmetryUStat
  · simp_rw [ajelPseudoValue_castSucc]
    exact measurable_symmetryJackknifePseudoValue n i

private lemma tendstoInDistribution_shift_one {E Ω' : Type*} {Ω : ℕ → Type*}
    [MeasurableSpace E] [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [OpensMeasurableSpace E]
    {X : (n : ℕ) → Ω n → E} {Z : Ω' → E} (h : TendstoInDistribution X atTop Z P P') :
    TendstoInDistribution (fun n ↦ X (n + 1)) atTop Z (fun n ↦ P (n + 1)) P' :=
  ⟨fun n ↦ h.forall_aemeasurable (n + 1), h.aemeasurable_limit,
    h.tendsto.comp (tendsto_add_atTop_nat 1)⟩

private lemma tendstoInDistribution_of_eventually_eq {E Ω' : Type*} {Ω : ℕ → Type*}
    [MeasurableSpace E] [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E] [OpensMeasurableSpace E]
    {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z P P') (hY : ∀ n, AEMeasurable (Y n) (P n))
    (heq : ∀ᶠ n in atTop, Y n = X n) :
    TendstoInDistribution Y atTop Z P P' :=
  ⟨hY, hX.aemeasurable_limit,
    hX.tendsto.congr' (heq.mono fun n hn ↦ ProbabilityMeasure.toMeasure_injective (by simp [hn]))⟩

private lemma measureReal_ge_le_integral_div_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ f ω} ≤ (∫ ω, f ω ∂P) / ε :=
  (le_div_iff₀' hε).mpr (mul_meas_ge_le_integral_of_nonneg (ae_of_all P hf_nn) hf_int ε)

private lemma hasLaw_id_self {E : Type*} [MeasurableSpace E] (ν : Measure E) :
    HasLaw (id : E → E) ν ν :=
  ⟨aemeasurable_id, Measure.map_id⟩

private lemma uStatMean_symmetryKernel_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) (hΔ : departureDelta μ = 0) :
    uStatMean μ symmetryKernel = 0 := by
  rw [← departureDelta_eq_uStatMean (hμ2.integrable one_le_two), hΔ]

private lemma tendstoInDistribution_symmetryUStat_of_departureDelta_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ2 : MemLp id 2 μ)
    (hΔ : departureDelta μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) ↦ √(n : ℝ) * symmetryUStat x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0 (NNReal.mk (asympVariance μ) (asympVariance_nonneg μ))) := by
  simpa only [hΔ, sub_zero] using tendstoInDistribution_symmetryUStat hμ2

private lemma tendsto_measureReal_empLikSecondMoment_sub_ge {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ2 : MemLp id 2 μ)
    (hΔ : departureDelta μ = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → ℝ |
        ε ≤ |empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ|})
      atTop (𝓝 0) := by
  have hmean0 : uStatMean μ symmetryKernel = 0 := uStatMean_symmetryKernel_eq_zero hμ2 hΔ
  have hvar9 : ((2 + 1 : ℕ) : ℝ) ^ 2 * Var[uStatProj1 μ symmetryKernel; μ] = asympVariance μ := by
    rw [asympVariance_eq_nine_mul_variance_uStatProj1 hμ2]
    norm_num
  have hraw := tendsto_measureReal_abs_avg_jackknifePseudoValue_sub_sq_ge (r := 2) μ
    measurable_symmetryKernel isSymmetricKernel_symmetryKernel (memLp_two_symmetryKernel hμ2) hε
  simpa only [empLikSecondMoment_def, Fintype.card_fin, symmetryJackknifePseudoValue_apply,
    symmetryUStat_def, hmean0, sub_zero, hvar9] using hraw

private lemma tendsto_measureReal_exists_jackknifePseudoValue_ge_sqrt {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ2 : MemLp id 2 μ)
    (hΔ : departureDelta μ = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → ℝ |
        ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |symmetryJackknifePseudoValue x i|})
      atTop (𝓝 0) := by
  have hmean0 : uStatMean μ symmetryKernel = 0 := uStatMean_symmetryKernel_eq_zero hμ2 hΔ
  have hraw := tendsto_measureReal_exists_abs_jackknifePseudoValue_sub_ge_sqrt (r := 2) μ
    measurable_symmetryKernel isSymmetricKernel_symmetryKernel (memLp_two_symmetryKernel hμ2) hε
  simpa only [symmetryJackknifePseudoValue_apply, symmetryUStat_def, hmean0, sub_zero] using hraw

private lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |√a - √b| ≤ |a - b| / √b := by
  have hsb : 0 < √b := Real.sqrt_pos.mpr hb
  have hsum : 0 < √a + √b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) hsb
  have hdiff : √a - √b = (a - b) / (√a + √b) := by
    refine eq_div_of_mul_eq hsum.ne' ?_
    calc
      (√a - √b) * (√a + √b) = (√a) ^ 2 - (√b) ^ 2 := by ring
      _ = a - b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb.le]
  rw [hdiff, abs_div, abs_of_pos hsum]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hsb (le_add_of_nonneg_left (Real.sqrt_nonneg a))

private lemma tendsto_natCast_add_one_atTop :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_log_nat_div_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (2 : ℝ) / √((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_add_one_atTop)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hsqrt
  · have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact div_nonneg (Real.log_nonneg hm1) (by positivity)
  · have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hs_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_eq : Real.log ((n + 1 : ℕ) : ℝ) = 2 * Real.log (√((n + 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hm_pos.le]
      rw [Real.log_pow, Nat.cast_ofNat]
    have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * √((n + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hs_pos
      linarith
    calc Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
        ≤ (2 * √((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hm_pos.le
      _ = 2 / √((n + 1 : ℕ) : ℝ) := by
          field_simp [hm_pos.ne', hs_pos.ne']
          rw [Real.sq_sqrt hm_pos.le]

private lemma tendsto_ajelWeightFactor_div_nat :
    Tendsto (fun n : ℕ ↦ ajelWeightFactor n / (n : ℝ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) +
      (1 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_add_one_atTop
    simpa using h1.add (tendsto_log_nat_div_atTop.const_mul (1 / 2 : ℝ))
  have hshift : Tendsto (fun n : ℕ ↦ ajelWeightFactor (n + 1) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hbound
    · have hk := le_trans zero_le_one (ajelWeightFactor_ge_one (n + 1))
      positivity
    · have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hk_le : ajelWeightFactor (n + 1) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) / 2 := by
        rw [ajelWeightFactor_def]
        exact max_le (le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hm1) (by norm_num)))
          (le_add_of_nonneg_left zero_le_one)
      calc ajelWeightFactor (n + 1) / ((n + 1 : ℕ) : ℝ)
          ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ) / 2) / ((n + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hk_le (by positivity)
        _ = 1 / ((n + 1 : ℕ) : ℝ) +
              (1 / 2 : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private lemma tendsto_ajelWeightFactor_div_add_two :
    Tendsto (fun n : ℕ ↦ ajelWeightFactor (n + 1) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_ajelWeightFactor_div_nat.comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h1
  · have hk := le_trans zero_le_one (ajelWeightFactor_ge_one (n + 1))
    positivity
  · have hk_nn : 0 ≤ ajelWeightFactor (n + 1) := le_trans zero_le_one (ajelWeightFactor_ge_one _)
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
    exact div_le_div_of_nonneg_left hk_nn hm_pos hle

private lemma tendsto_ajelWeightFactor_sq_div :
    Tendsto (fun n : ℕ ↦ ajelWeightFactor (n + 1) ^ 2 /
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ajelWeightFactor (n + 1) ^ 2 /
        (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) =
      fun n ↦ (ajelWeightFactor (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (ajelWeightFactor (n + 1) / ((n + 2 : ℕ) : ℝ)) := by
    ext n; ring
  rw [heq]
  simpa using (tendsto_ajelWeightFactor_div_nat.comp (tendsto_add_atTop_nat 1)).mul
    tendsto_ajelWeightFactor_div_add_two

end Helpers

/-! ### 1. Theorem 3 (`\label{thm3}`): Jackknife Empirical Likelihood Wilks Theorem -/

section JelWilks

/-- **Generalized Theorem 3 (`\label{thm3}`, lines 486–504)**: under regularity conditions `A1`
(`MemLp id 2 μ`) and `A2` (`NullSingletonClass μ`) and vanishing departure `departureDelta μ = 0`,
the jackknife empirical log-likelihood ratio statistic
`-2 log R = jelWilksStat (symmetryJackknifePseudoValue x)` converges in distribution to the law of
`W` ($\chi^2_1$) as $n \to \infty$. -/
theorem tendstoInDistribution_jelWilksStat_of_departureDelta_eq_zero
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P'')
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) (hΔ : departureDelta μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦ jelWilksStat (symmetryJackknifePseudoValue x))
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  let P : (n : ℕ) → Measure (Fin (n + 1) → ℝ) := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ
  let v_σ : ℝ≥0 := ⟨asympVariance μ, asympVariance_nonneg μ⟩
  have hσ : 0 < asympVariance μ := asympVariance_pos hμ2
  have hV : ∀ n (i : Fin (n + 1)),
      AEMeasurable (fun x : Fin (n + 1) → ℝ ↦ symmetryJackknifePseudoValue x i) (P n) :=
    fun n i ↦ (measurable_symmetryJackknifePseudoValue n i).aemeasurable
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_σ) (gaussianReal 0 v_σ) :=
    hasLaw_id_self (gaussianReal 0 v_σ)
  have hclt_base :
      TendstoInDistribution (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦
          √((n + 1 : ℕ) : ℝ) * symmetryUStat x)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 v_σ) :=
    tendstoInDistribution_shift_one
      (tendstoInDistribution_symmetryUStat_of_departureDelta_eq_zero hμ2 hΔ)
  have hclt :
      TendstoInDistribution (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦
          √((n + 1 : ℕ) : ℝ) * empLikMean (symmetryJackknifePseudoValue x))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 v_σ) := by
    refine tendstoInDistribution_of_eventually_eq hclt_base (fun n ↦ ?_) ?_
    · refine (measurable_const.mul ?_).aemeasurable
      rw [show (fun x : Fin (n + 1) → ℝ ↦ empLikMean (symmetryJackknifePseudoValue x)) =
          fun x ↦ ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i from
          funext fun x ↦ empLikMean_def _]
      exact measurable_const.mul
        (Finset.measurable_fun_sum Finset.univ fun i _ ↦
          measurable_symmetryJackknifePseudoValue n i)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      ext x
      congr 1
      rw [empLikMean_def, Fintype.card_fin]
      simp_rw [symmetryJackknifePseudoValue_apply, symmetryUStat_def]
      exact avg_jackknifePseudoValue_orderedUStatistic (r := 2) hn symmetryKernel x
  have hwlln : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {x : Fin (n + 1) → ℝ |
      ε ≤ |empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ|})
      atTop (𝓝 0) := fun _ hε ↦ tendsto_measureReal_empLikSecondMoment_sub_ge hμ2 hΔ hε
  have hmax : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {x : Fin (n + 1) → ℝ |
      ∃ i : Fin (n + 1), ε * √((n + 1 : ℕ) : ℝ) ≤ |symmetryJackknifePseudoValue x i|})
      atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_exists_jackknifePseudoValue_ge_sqrt hμ2 hΔ hε
  simpa only [jelWilksStat_def] using
    tendstoInDistribution_empLikWilksStat hσ hV hZ hW hclt hwlln hmax

/-- **Theorem 3 (`\label{thm3}`, lines 486–504)**: under regularity conditions `A1` (`MemLp id 2 μ`)
and `A2` (`NullSingletonClass μ`) and the null hypothesis of distributional symmetry
`IsSymmetricMeasure μ`, the jackknife empirical log-likelihood ratio statistic
`-2 log R = jelWilksStat (symmetryJackknifePseudoValue x)` converges in distribution to $\chi^2_1$
as $n \to \infty$. -/
theorem tendstoInDistribution_jelWilksStat_null
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P'')
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) (hsym : IsSymmetricMeasure μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦ jelWilksStat (symmetryJackknifePseudoValue x))
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' :=
  tendstoInDistribution_jelWilksStat_of_departureDelta_eq_zero hW hμ2
    (departureDelta_eq_zero_of_isSymmetricMeasure hsym (hμ2.integrable one_le_two)).2

/-- Standalone $\chi^2_1$ null limit for Theorem 3 (`\label{thm3}`, lines 486–504),
specializing `tendstoInDistribution_jelWilksStat_null` directly to
`TauCeti.Probability.chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_jelWilksStat_chiSquared_null
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) (hsym : IsSymmetricMeasure μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦ jelWilksStat (symmetryJackknifePseudoValue x))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) :=
  tendstoInDistribution_jelWilksStat_null
    (hasLaw_id_self (TauCeti.Probability.chiSquaredMeasure 1)) hμ2 hsym

end JelWilks

/-! ### 2. Theorem 4 (`\label{thm4}`): Adjusted Jackknife Empirical Likelihood Wilks Theorem -/

section AjelWilks

private noncomputable def ajelArray : (m : ℕ) → (Fin m → ℝ) → (Fin (m + 1) → ℝ)
  | 0, _ => 0
  | n + 1, x => ajelPseudoValue (n := n) x

private lemma measurable_ajelArray (m : ℕ) (j : Fin (m + 1)) :
    Measurable (fun x : Fin m → ℝ ↦ ajelArray m x j) := by
  cases m with
  | zero => exact measurable_const
  | succ n => exact measurable_ajelPseudoValue n j

private lemma tendsto_measureReal_ajelTail_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ2 : MemLp id 2 μ) (hΔ : departureDelta μ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {x : Fin (n + 1) → ℝ |
        δ ≤ ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2})
      atTop (𝓝 0) := by
  let P : (n : ℕ) → Measure (Fin (n + 1) → ℝ) := fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ
  let V_h : ℝ := 3 * Var[symmetryKernel; Measure.pi fun _ : Fin 3 ↦ μ]
  have htop : Tendsto (fun n : ℕ ↦ V_h * (ajelWeightFactor (n + 1) ^ 2 /
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) / δ) atTop (𝓝 0) := by
    simpa using (tendsto_ajelWeightFactor_sq_div.const_mul V_h).div_const δ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htop
  filter_upwards [eventually_ge_atTop 2] with n hn
  let B : (Fin (n + 1) → ℝ) → ℝ :=
    fun x ↦ ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2
  have hB_nn : ∀ x : Fin (n + 1) → ℝ, 0 ≤ B x := fun x ↦ by dsimp only [B]; positivity
  have hh2 := memLp_two_symmetryKernel hμ2
  have hU2 : MemLp (symmetryUStat : (Fin (n + 1) → ℝ) → ℝ) 2 (P n) := by
    simpa only [symmetryUStat_def] using memLp_two_orderedUStatistic_pi μ hh2
  have hU_sq_int : Integrable (fun x : Fin (n + 1) → ℝ ↦ (symmetryUStat x) ^ 2) (P n) :=
    hU2.integrable_sq
  have hB_int : Integrable B (P n) := hU_sq_int.const_mul _
  have hmarkov := measureReal_ge_le_integral_div_aux hB_nn hB_int hδ
  have hne : Nonempty (Fin 3 ↪ Fin (n + 1)) :=
    ⟨⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩⟩
  have hU_mean : ∫ x : Fin (n + 1) → ℝ, symmetryUStat x ∂(P n) = 0 := by
    rw [symmetryUStat_def, integral_orderedUStatistic_pi hne μ (hh2.integrable one_le_two)]
    exact uStatMean_symmetryKernel_eq_zero hμ2 hΔ
  have hU_sq_eq_var : ∫ x : Fin (n + 1) → ℝ, (symmetryUStat x) ^ 2 ∂(P n) =
      Var[symmetryUStat; P n] := by
    rw [variance_eq_integral measurable_symmetryUStat.aemeasurable, hU_mean]
    simp
  have hvar_le : Var[symmetryUStat; P n] ≤
      V_h / ((n + 1 : ℕ) : ℝ) := by
    simpa only [symmetryUStat_def, V_h, Nat.cast_ofNat] using
      variance_orderedUStatistic_pi_le_mul_div (m := 3) (n := n + 1) (by decide) (by omega) μ
        measurable_symmetryKernel hh2
  have hint_le : ∫ x : Fin (n + 1) → ℝ, B x ∂(P n) ≤
      V_h * (ajelWeightFactor (n + 1) ^ 2 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by
    dsimp only [B]
    rw [integral_const_mul, hU_sq_eq_var]
    have hcoeff_nn : 0 ≤ ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) := by positivity
    calc ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * Var[symmetryUStat; P n]
        ≤ ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (V_h / ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hvar_le hcoeff_nn
      _ = V_h * (ajelWeightFactor (n + 1) ^ 2 / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))) := by
          ring
  exact hmarkov.trans (div_le_div_of_nonneg_right hint_le hδ.le)

private noncomputable def ajelCltScale : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (((n + 1 : ℕ) : ℝ) - ajelWeightFactor (n + 1)) / ((n + 2 : ℕ) : ℝ) *
      √(((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))

private lemma tendsto_ajelCltScale : Tendsto ajelCltScale atTop (𝓝 1) := by
  have hshift : Tendsto (fun n : ℕ ↦ ajelCltScale (n + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) - ajelWeightFactor (n + 1)) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub : (fun n : ℕ ↦
            (((n + 1 : ℕ) : ℝ) - ajelWeightFactor (n + 1)) / ((n + 2 : ℕ) : ℝ)) =
          fun n ↦ 1 - 1 / ((n + 2 : ℕ) : ℝ) - ajelWeightFactor (n + 1) / ((n + 2 : ℕ) : ℝ) := by
        ext n
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn2]
        push_cast
        ring
      rw [hsub]
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_add_one_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using ((tendsto_const_nhds.sub hinv).sub tendsto_ajelWeightFactor_div_add_two)
    have hratio : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          fun n ↦ 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
        ext n
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn1]
        push_cast
        ring
      rw [heq]
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_add_one_atTop
      simpa using tendsto_const_nhds.add hinv
    have h2 : Tendsto (fun n : ℕ ↦ √(((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 1) :=
      Real.sqrt_one ▸ ((Real.continuous_sqrt.tendsto 1).comp hratio)
    simpa [ajelCltScale] using h1.mul h2
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Generalized Theorem 4 (`\label{thm4}`, lines 546–569)**: under regularity conditions `A1`
(`MemLp id 2 μ`) and `A2` (`NullSingletonClass μ`) and vanishing departure `departureDelta μ = 0`,
the adjusted jackknife empirical log-likelihood ratio statistic `-2 log R^{ad} = ajelWilksStat x`
converges in distribution to the law of `W` ($\chi^2_1$) as $n \to \infty$. -/
theorem tendstoInDistribution_ajelWilksStat_of_departureDelta_eq_zero
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P'')
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) (hΔ : departureDelta μ = 0) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦ ajelWilksStat x)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' := by
  let P : (m : ℕ) → Measure (Fin m → ℝ) := fun m ↦ Measure.pi fun _ : Fin m ↦ μ
  let v_σ : ℝ≥0 := ⟨asympVariance μ, asympVariance_nonneg μ⟩
  have hσ : 0 < asympVariance μ := asympVariance_pos hμ2
  have hV : ∀ m (j : Fin (m + 1)),
      AEMeasurable (fun x : Fin m → ℝ ↦ ajelArray m x j) (P m) :=
    fun m j ↦ (measurable_ajelArray m j).aemeasurable
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_σ) (gaussianReal 0 v_σ) :=
    hasLaw_id_self (gaussianReal 0 v_σ)
  have hs_tendsto : Tendsto (fun m : ℕ ↦ (ajelCltScale m)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_ajelCltScale.inv₀ one_ne_zero
  have hclt_scaled :
      TendstoInDistribution (fun (m : ℕ) (x : Fin m → ℝ) ↦
          ((ajelCltScale m)⁻¹)⁻¹ • (√(m : ℝ) * symmetryUStat x))
        atTop (fun ω' : ℝ ↦ (1 : ℝ)⁻¹ • id ω') P (gaussianReal 0 v_σ) := by
    refine TendstoInDistribution.inv_smul_of_tendsto_measure_abs_sub_ge
      (one_ne_zero : (1 : ℝ) ≠ 0)
      (tendstoInDistribution_symmetryUStat_of_departureDelta_eq_zero hμ2 hΔ)
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tendsto ε hε
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
    have hlt : dist ((ajelCltScale m)⁻¹) 1 < ε := hN m hm
    have hemp : {x : Fin m → ℝ | ε ≤ |(ajelCltScale m)⁻¹ - 1|} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rwa [Real.dist_eq] at hlt
    rw [hemp, measureReal_empty]
  have hclt_id :
      TendstoInDistribution (fun (m : ℕ) (x : Fin m → ℝ) ↦
          ((ajelCltScale m)⁻¹)⁻¹ • (√(m : ℝ) * symmetryUStat x))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 v_σ) := by
    simpa only [inv_one, one_smul] using hclt_scaled
  have hclt :
      TendstoInDistribution (fun (m : ℕ) (x : Fin m → ℝ) ↦
          √((m + 1 : ℕ) : ℝ) * empLikMean (ajelArray m x))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 v_σ) := by
    refine tendstoInDistribution_of_eventually_eq hclt_id (fun m ↦ ?_) ?_
    · refine (measurable_const.mul ?_).aemeasurable
      rw [show (fun x : Fin m → ℝ ↦ empLikMean (ajelArray m x)) =
          fun x ↦ ((Fintype.card (Fin (m + 1)) : ℕ) : ℝ)⁻¹ *
            ∑ j : Fin (m + 1), ajelArray m x j from funext fun x ↦ empLikMean_def _]
      exact measurable_const.mul
        (Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_ajelArray m j)
    · have hne0 : ∀ᶠ m in atTop, ajelCltScale m ≠ 0 := by
        filter_upwards [tendsto_ajelCltScale.eventually (eventually_ne_nhds one_ne_zero)] with m hm
        exact hm
      filter_upwards [eventually_ge_atTop 4, hne0] with m hm hm_ne
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      have hn3 : 3 ≤ n := by omega
      ext x
      rw [smul_eq_mul, inv_inv]
      dsimp only [ajelArray, ajelCltScale]
      rw [empLikMean_def, Fintype.card_fin, Fin.sum_univ_castSucc]
      simp_rw [ajelPseudoValue_castSucc, ajelPseudoValue_last, symmetryJackknifePseudoValue_apply,
        symmetryUStat_def]
      have havg := avg_jackknifePseudoValue_orderedUStatistic (r := 2) hn3 symmetryKernel x
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsum : ∑ i : Fin (n + 1),
          jackknifePseudoValue (orderedUStatistic symmetryKernel)
            (orderedUStatistic symmetryKernel) x i =
          ((n + 1 : ℕ) : ℝ) * symmetryUStat x := by
        rw [symmetryUStat_apply, ← havg, ← mul_assoc, mul_inv_cancel₀ hn1_pos.ne', one_mul]
      rw [hsum, ← symmetryUStat_apply, Real.sqrt_div (by positivity)]
      have hsq_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
      have hnat : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hnat]
      field_simp [hsq_pos.ne']
      ring
  have hwlln : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ (P m).real
      {x : Fin m → ℝ | ε ≤ |empLikSecondMoment (ajelArray m x) - asympVariance μ|})
      atTop (𝓝 0) := by
    intro ε hε
    rw [← tendsto_add_atTop_iff_nat 1]
    have hε3 : 0 < ε / 3 := by linarith
    have h1 := tendsto_measureReal_empLikSecondMoment_sub_ge hμ2 hΔ hε3
    have h2 := tendsto_measureReal_ajelTail_ge hμ2 hΔ hε3
    have hev : ∀ᶠ n in atTop,
        asympVariance μ / ((n + 2 : ℕ) : ℝ) < ε / 3 := by
      have hlim : Tendsto (fun n : ℕ ↦ asympVariance μ / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_add_one_atTop.comp (tendsto_add_atTop_nat 1))
      exact hlim.eventually (gt_mem_nhds hε3)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using h1.add h2)
    filter_upwards [hev] with n hn_det
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro x hx
    rw [mem_ofPred_eq] at hx
    have hsm : empLikSecondMoment (ajelArray (n + 1) x) =
        (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
            empLikSecondMoment (symmetryJackknifePseudoValue x) +
          ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2 := by
      dsimp only [ajelArray]
      rw [empLikSecondMoment_def, empLikSecondMoment_def, Fintype.card_fin, Fintype.card_fin,
        Fin.sum_univ_castSucc]
      simp_rw [ajelPseudoValue_castSucc, ajelPseudoValue_last]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnat : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hnat]
      field_simp [hn1]
    have hdiff : |empLikSecondMoment (ajelArray (n + 1) x) - asympVariance μ| ≤
        |empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ| +
          asympVariance μ / ((n + 2 : ℕ) : ℝ) +
          ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2 := by
      have hid : empLikSecondMoment (ajelArray (n + 1) x) - asympVariance μ =
          (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
              (empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ) -
            asympVariance μ / ((n + 2 : ℕ) : ℝ) +
            ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2 := by
        rw [hsm]
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn2]
        push_cast
        ring
      have hfrac_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by positivity
      have hfrac_le : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.le_succ (n + 1)
      have ht1 : |(((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          (empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ)| ≤
          |empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ| := by
        rw [abs_mul, abs_of_nonneg hfrac_nn]
        exact mul_le_of_le_one_left (abs_nonneg _) hfrac_le
      have ht2 : |asympVariance μ / ((n + 2 : ℕ) : ℝ)| = asympVariance μ / ((n + 2 : ℕ) : ℝ) :=
        abs_of_nonneg (by positivity)
      have ht3 : |ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2| =
          ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2 :=
        abs_of_nonneg (by positivity)
      rw [hid]
      calc |(((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
              (empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ) -
              asympVariance μ / ((n + 2 : ℕ) : ℝ) +
              ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2|
          ≤ |(((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
              (empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ) -
              asympVariance μ / ((n + 2 : ℕ) : ℝ)| +
              |ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2| :=
            abs_add_le _ _
        _ ≤ |(((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
              (empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ)| +
              |asympVariance μ / ((n + 2 : ℕ) : ℝ)| +
              |ajelWeightFactor (n + 1) ^ 2 / ((n + 2 : ℕ) : ℝ) * (symmetryUStat x) ^ 2| := by
            gcongr
            exact abs_sub _ _
        _ ≤ _ := by rw [ht2, ht3]; gcongr
    by_cases hA : ε / 3 ≤ |empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ|
    · exact Or.inl hA
    · refine Or.inr ?_
      rw [mem_ofPred_eq]
      have hA_lt :
          |empLikSecondMoment (symmetryJackknifePseudoValue x) - asympVariance μ| < ε / 3 :=
        lt_of_not_ge hA
      linarith
  have hmax : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ (P m).real
      {x : Fin m → ℝ | ∃ j : Fin (m + 1), ε * √((m + 1 : ℕ) : ℝ) ≤ |ajelArray m x j|})
      atTop (𝓝 0) := by
    intro ε hε
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 := tendsto_measureReal_exists_jackknifePseudoValue_ge_sqrt hμ2 hΔ hε
    have h2 := tendsto_measureReal_ajelTail_ge hμ2 hΔ (sq_pos_of_pos hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using h1.add h2)
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro x ⟨j, hj⟩
    dsimp only [ajelArray] at hj
    refine Fin.lastCases (fun hj_last ↦ Or.inr ?_) (fun i hj_i ↦ Or.inl ⟨i, ?_⟩) j hj
    · rw [ajelPseudoValue_last, abs_mul, abs_neg,
        abs_of_nonneg (le_trans zero_le_one (ajelWeightFactor_ge_one (n + 1)))] at hj_last
      have hsq : (ε * √((n + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤
          (ajelWeightFactor (n + 1) * |symmetryUStat x|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hj_last 2
      have hnat : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [mul_pow, Real.sq_sqrt (by positivity), hnat, mul_pow, sq_abs] at hsq
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ hn2_pos]
      linarith
    · rw [ajelPseudoValue_castSucc] at hj_i
      have hle_sqrt : √((n + 1 : ℕ) : ℝ) ≤ √((n + 1 + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (n + 1))
      exact (mul_le_mul_of_nonneg_left hle_sqrt hε.le).trans hj_i
  have hmain := tendstoInDistribution_empLikWilksStat hσ hV hZ hW hclt hwlln hmax
  have hshift := tendstoInDistribution_shift_one hmain
  simpa only [ajelArray, ajelWilksStat_def] using hshift

/-- **Theorem 4 (`\label{thm4}`, lines 546–569)**: under regularity conditions `A1` (`MemLp id 2 μ`)
and `A2` (`NullSingletonClass μ`) and the null hypothesis of distributional symmetry
`IsSymmetricMeasure μ`, the adjusted jackknife empirical log-likelihood ratio statistic
`-2 log R^{ad} = ajelWilksStat x` converges in distribution to $\chi^2_1$ as $n \to \infty$. -/
theorem tendstoInDistribution_ajelWilksStat_null
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) P'')
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) (hsym : IsSymmetricMeasure μ) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦ ajelWilksStat x)
      atTop W (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) P'' :=
  tendstoInDistribution_ajelWilksStat_of_departureDelta_eq_zero hW hμ2
    (departureDelta_eq_zero_of_isSymmetricMeasure hsym (hμ2.integrable one_le_two)).2

/-- Standalone $\chi^2_1$ null limit for Theorem 4 (`\label{thm4}`, lines 546–569),
specializing `tendstoInDistribution_ajelWilksStat_null` directly to
`TauCeti.Probability.chiSquaredMeasure 1`. -/
theorem tendstoInDistribution_ajelWilksStat_chiSquared_null
    {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ2 : MemLp id 2 μ) (hsym : IsSymmetricMeasure μ) :
    TendstoInDistribution (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦ ajelWilksStat x)
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (TauCeti.Probability.chiSquaredMeasure 1) :=
  tendstoInDistribution_ajelWilksStat_null
    (hasLaw_id_self (TauCeti.Probability.chiSquaredMeasure 1)) hμ2 hsym

end AjelWilks

/-! ### 3. Jackknife-Studentized Normal Approximation -/

section StudentizedJackknife

/-- **Jackknife-studentized null CLT**: under regularity conditions `A1` (`MemLp id 2 μ`) and
`A2` (`NullSingletonClass μ`) and the symmetry null `IsSymmetricMeasure μ`, studentizing
`√(n + 1) * symmetryUStat x` by the jackknife standard error
`√(empLikSecondMoment (symmetryJackknifePseudoValue x))` yields convergence in distribution to
$\mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_studentized_symmetryUStat_jackknife_null {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ2 : MemLp id 2 μ)
    (hsym : IsSymmetricMeasure μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin (n + 1) → ℝ) ↦
        √((n + 1 : ℕ) : ℝ) * symmetryUStat x /
          √(empLikSecondMoment (symmetryJackknifePseudoValue x)))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ μ) (gaussianReal 0 1) := by
  let σhat : (m : ℕ) → (Fin m → ℝ) → ℝ := fun m ↦ match m with
    | 0 => fun _ ↦ 0
    | _ + 1 => fun x ↦ √(empLikSecondMoment (symmetryJackknifePseudoValue x))
  have hσhat_meas : ∀ m : ℕ, AEMeasurable (σhat m) (Measure.pi fun _ : Fin m ↦ μ) := by
    intro m
    cases m with
    | zero => exact aemeasurable_const
    | succ n =>
      have hm : Measurable fun x : Fin (n + 1) → ℝ ↦
          empLikSecondMoment (symmetryJackknifePseudoValue x) := by
        rw [show (fun x : Fin (n + 1) → ℝ ↦
              empLikSecondMoment (symmetryJackknifePseudoValue x)) =
            fun x ↦ ((Fintype.card (Fin (n + 1)) : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin (n + 1), (symmetryJackknifePseudoValue x i) ^ 2 from
          funext fun x ↦ empLikSecondMoment_def _]
        exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
          (measurable_symmetryJackknifePseudoValue n i).pow_const 2)
      exact (Real.continuous_sqrt.measurable.comp hm).aemeasurable
  have hΔ : departureDelta μ = 0 :=
    (departureDelta_eq_zero_of_isSymmetricMeasure hsym (hμ2.integrable one_le_two)).2
  have hσ_var_pos : 0 < asympVariance μ := asympVariance_pos hμ2
  have hσ_pos : 0 < √(asympVariance μ) := Real.sqrt_pos.mpr hσ_var_pos
  have hσhat_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m : ℕ ↦ (Measure.pi fun _ : Fin m ↦ μ).real
        {x : Fin m → ℝ | ε ≤ |σhat m x - √(asympVariance μ)|}) atTop (𝓝 0) := by
    intro ε hε
    rw [← tendsto_add_atTop_iff_nat 1]
    have hwlln := tendsto_measureReal_empLikSecondMoment_sub_ge hμ2 hΔ (mul_pos hε hσ_pos)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun x hx ↦ ?_)
      hwlln
    rw [mem_ofPred_eq] at hx ⊢
    have hle := abs_sqrt_sub_sqrt_le
      (empLikSecondMoment_nonneg (symmetryJackknifePseudoValue x)) hσ_var_pos
    exact (le_div_iff₀ hσ_pos).mp (hx.trans hle)
  exact tendstoInDistribution_shift_one
    (tendstoInDistribution_studentized_symmetryUStat_null hμ2 hsym σhat hσhat_meas hσhat_cons)

end StudentizedJackknife

end Papers.arxiv_2505_08565
