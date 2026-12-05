module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449, https://arxiv.org/abs/2506.10449.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10449.FixedLawAsymptotics

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# End-to-End Fixed-Law Sample-Splitting Theorem 1, Corollary 1, and Joint Witness

This module wires the sample-splitting weak law (`sampleSplit_psi_moments_tendstoInProb` from
`SampleSplitting.lean`) directly into the fixed-law asymptotic results of `FixedLawAsymptotics.lean`
so that **Theorem 1** (`\label{theo:main}`, lines 212–221) and **Corollary 1** (`\label{coro:main}`,
lines 230–237) of Ezequiel Smucler, Ludovico Lanni, and David Masip, *"A note on the properties of
the confidence set for the local average treatment effect obtained by inverting the score test"*
(`arXiv:2506.10449`) are stated solely in terms of the paper's fixed-law sample-splitting and
Hájek–Le Cam assumptions, without external empirical-moment or integrability side hypotheses:

* `theorem1_scoreConfSet_asymptotic_wald_equiv`: end-to-end **Theorem 1** under
  `\eqref{eq:sample_split}`–`\eqref{eq:rates2}`.
* `corollary1_diam_scoreConfSet_lt_wald`: end-to-end **Corollary 1** combining Theorem 1
  assumptions with `HasLAN`, `IsLocallyRegularEstimator`, and the Hájek–Le Cam convolution bound.
* `exists_fixedLaw_asymptotics_witness`: unconditional non-degenerate joint-hypothesis witness on
  `Obs Bool` and a 1D Gaussian shift submodel verifying simultaneous satisfiability of all
  hypotheses of both `theorem1_scoreConfSet_asymptotic_wald_equiv` and
  `corollary1_diam_scoreConfSet_lt_wald`.

## Main declarations

* `Papers.arxiv_2506_10449.theorem1_scoreConfSet_asymptotic_wald_equiv`
* `Papers.arxiv_2506_10449.corollary1_diam_scoreConfSet_lt_wald`
* `Papers.arxiv_2506_10449.exists_fixedLaw_asymptotics_witness`

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Theorem 1 (`\label{theo:main}`, lines 212–221) and `\eqref{eq:sample_split}`–`\eqref{eq:rates2}`
    (lines 173–194): `theorem1_scoreConfSet_asymptotic_wald_equiv`.
  * Corollary 1 (`\label{coro:main}`, lines 230–237): `corollary1_diam_scoreConfSet_lt_wald`.

## Formalization notes

None. See `Papers/arxiv_2506_10449/README.md`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2506_10449

/-! ### Integrability Consequences from True Nuisances and Bounded Outcome -/

section IntegrabilityHelpers

private lemma measurable_outcome_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (outcome (𝒳 := 𝒳)) :=
  measurable_fst

private lemma measurable_covariate_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (covariate (𝒳 := 𝒳)) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma measurable_instrument_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (instrument (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private lemma measurable_treatment_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (treatment (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

private lemma measurable_instrumentSign_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (instrumentSign (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private lemma measurable_arm_obs_main {𝒳 : Type*} [MeasurableSpace 𝒳] {f : Bool → 𝒳 → ℝ}
    (hf : ∀ z, Measurable (f z)) :
    Measurable (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) := by
  have heq : (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) =
      fun o ↦ if o.2.2.1 then f true (covariate o) else f false (covariate o) := by
    ext ⟨_, _, z, _⟩; cases z <;> rfl
  rw [heq]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true))
    ((hf true).comp measurable_covariate_obs_main)
    ((hf false).comp measurable_covariate_obs_main)

private lemma ae_arm_le_of_ae_inst_le_main {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m₀ f : Bool → 𝒳 → ℝ} {c_m C : ℝ}
    (hm_meas : ∀ z, Measurable (m₀ z)) (hm_sum : ∀ x, m₀ true x + m₀ false x = 1)
    (hm_ce : P₀[instrument | covarSigma 𝒳] =ᵐ[P₀] fun o ↦ m₀ true (covariate o))
    (hc_m : 0 < c_m) (hm₀_pos : ∀ z x, c_m ≤ m₀ z x) (hf_meas : ∀ z, Measurable (f z))
    (hf_ae : ∀ᵐ o ∂P₀, |f o.2.2.1 (covariate o)| ≤ C) (z : Bool) :
    ∀ᵐ o ∂P₀, |f z (covariate o)| ≤ C := by
  let S : Set (Obs 𝒳) := {o | C < |f z (covariate o)|}
  have hS_cov : MeasurableSet[covarSigma 𝒳] S :=
    ⟨{x : 𝒳 | C < |f z x|}, measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hf_meas z)), rfl⟩
  have hS_meas : MeasurableSet S := covarSigma_le _ hS_cov
  have hm_int : Integrable (fun o : Obs 𝒳 ↦ m₀ z (covariate o)) P₀ :=
    Integrable.of_bound ((hm_meas z).comp measurable_covariate_obs_main).aestronglyMeasurable 1
      (Eventually.of_forall fun o ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hc_m.trans_le (hm₀_pos z (covariate o)))]
        cases z <;> linarith [hm_sum (covariate o),
          hc_m.trans_le (hm₀_pos true (covariate o)), hc_m.trans_le (hm₀_pos false (covariate o))])
  have hinst_int : Integrable (instrument (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_instrument_obs_main.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, _, b, _⟩ ↦ by cases b <;> simp)
  have hset_zero : ∫ o in S, m₀ z (covariate o) ∂P₀ = 0 := by
    cases z
    · have hce_false :
          P₀[fun o : Obs 𝒳 ↦ 1 - instrument o | covarSigma 𝒳] =ᵐ[P₀]
            fun o ↦ m₀ false (covariate o) := by
        have hsub := condExp_sub (integrable_const (1 : ℝ)) hinst_int (covarSigma 𝒳)
        have hconst := condExp_const (μ := P₀) (m := covarSigma 𝒳) covarSigma_le (1 : ℝ)
        filter_upwards [hsub, hm_ce] with o ho1 ho2
        change P₀[(fun _ ↦ 1) - instrument | covarSigma 𝒳] o = _
        rw [ho1]; dsimp only [Pi.sub_apply]; rw [hconst, ho2]; linarith [hm_sum (covariate o)]
      calc ∫ o in S, m₀ false (covariate o) ∂P₀
        _ = ∫ o in S, P₀[fun o' : Obs 𝒳 ↦ 1 - instrument o' | covarSigma 𝒳] o ∂P₀ :=
            setIntegral_congr_ae hS_meas (hce_false.mono fun o ho _ ↦ ho.symm)
        _ = ∫ o in S, (1 - instrument o) ∂P₀ :=
            setIntegral_condExp covarSigma_le ((integrable_const 1).sub hinst_int) hS_cov
        _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (by
            filter_upwards [hf_ae] with o ho hoS
            rcases o with ⟨_, _, b, x⟩; cases b
            · exact absurd (by simpa [S] using hoS : C < |f false x|) (not_lt.mpr ho)
            · simp)
    · calc ∫ o in S, m₀ true (covariate o) ∂P₀
        _ = ∫ o in S, P₀[instrument | covarSigma 𝒳] o ∂P₀ :=
            setIntegral_congr_ae hS_meas (hm_ce.mono fun o ho _ ↦ ho.symm)
        _ = ∫ o in S, instrument o ∂P₀ := setIntegral_condExp covarSigma_le hinst_int hS_cov
        _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (by
            filter_upwards [hf_ae] with o ho hoS
            rcases o with ⟨_, _, b, x⟩; cases b
            · simp
            · exact absurd (by simpa [S] using hoS : C < |f true x|) (not_lt.mpr ho))
  have hcm_le : c_m * P₀.real S ≤ 0 := calc
    c_m * P₀.real S = ∫ _ in S, c_m ∂P₀ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ o in S, m₀ z (covariate o) ∂P₀ :=
        setIntegral_mono integrableOn_const hm_int.integrableOn fun o ↦ hm₀_pos z (covariate o)
    _ = 0 := hset_zero
  have hS_zero : P₀ S = 0 :=
    (measureReal_eq_zero_iff).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hcm_le hc_m) measureReal_nonneg)
  rw [ae_iff]; convert hS_zero using 2; ext o; simp [S]

private lemma ae_le_condExp_bound_main {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀] {g : Obs 𝒳 → ℝ} {f : Bool → 𝒳 → ℝ} {C : ℝ}
    (hg_int : Integrable g P₀) (hg_bdd : ∀ᵐ o ∂P₀, |g o| ≤ C)
    (hf_ce : P₀[g | covarInstSigma 𝒳] =ᵐ[P₀] fun o ↦ f o.2.2.1 (covariate o)) :
    ∀ᵐ o ∂P₀, |f o.2.2.1 (covariate o)| ≤ C := by
  have h1 := abs_condExp_ae_le_condExp_abs (μ := P₀) (m := covarInstSigma 𝒳) g
  have h2 := condExp_mono hg_int.abs (integrable_const C) hg_bdd (m := covarInstSigma 𝒳)
  have hconst := condExp_const (μ := P₀) (m := covarInstSigma 𝒳) covarInstSigma_le C
  filter_upwards [hf_ce, h1, h2] with o ho_ce ho1 ho2
  rw [← ho_ce]; exact ho1.trans (ho2.trans (by rw [hconst]))

private lemma psi_integrability_of_trueNuisance_bounded {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m) (hm₀_pos : ∀ z x, c_m ≤ m₀ z x)
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y) :
    Integrable outcome P₀ ∧
    (∀ z, Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀) ∧
    (∀ z, Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀) ∧
    Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀ ∧
    Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀ ∧
    Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀ := by
  rcases hnuis with ⟨hm_meas, hr_meas, hg_meas, hm_sum, hm_ce, hr_ce, hg_ce⟩
  have hA_int : Integrable (treatment (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_treatment_obs_main.aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, a, _, _⟩ ↦ by cases a <;> simp)
  have hY_int : Integrable (outcome (𝒳 := 𝒳)) P₀ :=
    Integrable.of_bound measurable_outcome_obs_main.aestronglyMeasurable C_Y hY_bdd
  have hr_inst := ae_le_condExp_bound_main (C := 1) hA_int
    (Eventually.of_forall fun ⟨_, a, _, _⟩ ↦ by cases a <;> simp) hr_ce
  have hg_inst := ae_le_condExp_bound_main (C := C_Y) hY_int hY_bdd hg_ce
  have hr_ae (z : Bool) : ∀ᵐ o ∂P₀, |r₀ z (covariate o)| ≤ 1 :=
    ae_arm_le_of_ae_inst_le_main hm_meas hm_sum hm_ce hc_m hm₀_pos hr_meas hr_inst z
  have hg_ae (z : Bool) : ∀ᵐ o ∂P₀, |g₀ z (covariate o)| ≤ C_Y :=
    ae_arm_le_of_ae_inst_le_main hm_meas hm_sum hm_ce hc_m hm₀_pos hg_meas hg_inst z
  have hr_int (z : Bool) : Integrable (fun o : Obs 𝒳 ↦ r₀ z (covariate o)) P₀ :=
    Integrable.of_bound ((hr_meas z).comp measurable_covariate_obs_main).aestronglyMeasurable 1
      (by filter_upwards [hr_ae z] with o ho; simpa [Real.norm_eq_abs] using ho)
  have hg_int (z : Bool) : Integrable (fun o : Obs 𝒳 ↦ g₀ z (covariate o)) P₀ :=
    Integrable.of_bound ((hg_meas z).comp measurable_covariate_obs_main).aestronglyMeasurable C_Y
      (by filter_upwards [hg_ae z] with o ho; simpa [Real.norm_eq_abs] using ho)
  have hpsiA_meas : Measurable (psiA m₀ r₀) := by
    have heq : psiA m₀ r₀ = fun o ↦
        instrumentSign o / m₀ o.2.2.1 (covariate o) * (treatment o - r₀ o.2.2.1 (covariate o)) +
          r₀ true (covariate o) - r₀ false (covariate o) := funext (psiA_def m₀ r₀)
    rw [heq]
    exact (((measurable_instrumentSign_obs_main.div (measurable_arm_obs_main hm_meas)).mul
      (measurable_treatment_obs_main.sub (measurable_arm_obs_main hr_meas))).add
      ((hr_meas true).comp measurable_covariate_obs_main)).sub
      ((hr_meas false).comp measurable_covariate_obs_main)
  have hpsiB_meas : Measurable (psiB m₀ g₀) := by
    have heq : psiB m₀ g₀ = fun o ↦
        instrumentSign o / m₀ o.2.2.1 (covariate o) * (outcome o - g₀ o.2.2.1 (covariate o)) +
          g₀ true (covariate o) - g₀ false (covariate o) := funext (psiB_def m₀ g₀)
    rw [heq]
    exact (((measurable_instrumentSign_obs_main.div (measurable_arm_obs_main hm_meas)).mul
      (measurable_outcome_obs_main.sub (measurable_arm_obs_main hg_meas))).add
      ((hg_meas true).comp measurable_covariate_obs_main)).sub
      ((hg_meas false).comp measurable_covariate_obs_main)
  have hpsiCore_bd {f : Bool → 𝒳 → ℝ} {C_f : ℝ} {y : ℝ} {o : Obs 𝒳}
      (hy : |y| ≤ C_f) (hf1 : |f true (covariate o)| ≤ C_f)
      (hf0 : |f false (covariate o)| ≤ C_f) :
      |instrumentSign o / m₀ o.2.2.1 (covariate o) * (y - f o.2.2.1 (covariate o)) +
        f true (covariate o) - f false (covariate o)| ≤ c_m⁻¹ * (2 * C_f) + 2 * C_f := by
    have hfz : |f o.2.2.1 (covariate o)| ≤ C_f := by cases o.2.2.1 <;> assumption
    have hsign : |instrumentSign o| = 1 := by rcases o with ⟨_, _, z, _⟩; cases z <;> simp
    have hm_ge : c_m ≤ |m₀ o.2.2.1 (covariate o)| := by
      rw [abs_of_pos (hc_m.trans_le (hm₀_pos _ _))]; exact hm₀_pos _ _
    have hdiv_le : |instrumentSign o / m₀ o.2.2.1 (covariate o)| ≤ c_m⁻¹ := by
      rw [abs_div, hsign, ← one_div]; exact div_le_div₀ zero_le_one le_rfl hc_m hm_ge
    have hprod_le : |instrumentSign o / m₀ o.2.2.1 (covariate o) *
        (y - f o.2.2.1 (covariate o))| ≤ c_m⁻¹ * (2 * C_f) := by
      rw [abs_mul]
      exact mul_le_mul hdiv_le (by linarith [abs_sub y (f o.2.2.1 (covariate o))])
        (abs_nonneg _) (inv_nonneg.mpr hc_m.le)
    linarith [abs_sub (instrumentSign o / m₀ o.2.2.1 (covariate o) *
        (y - f o.2.2.1 (covariate o)) + f true (covariate o)) (f false (covariate o)),
      abs_add_le (instrumentSign o / m₀ o.2.2.1 (covariate o) *
        (y - f o.2.2.1 (covariate o))) (f true (covariate o)), hf1, hf0]
  let B_A : ℝ := c_m⁻¹ * 2 + 2
  let B_B : ℝ := c_m⁻¹ * (2 * C_Y) + 2 * C_Y
  have hpsiA_ae : ∀ᵐ o ∂P₀, |psiA m₀ r₀ o| ≤ B_A := by
    filter_upwards [hr_ae true, hr_ae false] with o h1 h0
    have htr : |treatment o| ≤ 1 := by rcases o with ⟨_, a, _, _⟩; cases a <;> simp
    simpa only [psiA_def, B_A, mul_one] using hpsiCore_bd (f := r₀) htr h1 h0
  have hpsiB_ae : ∀ᵐ o ∂P₀, |psiB m₀ g₀ o| ≤ B_B := by
    filter_upwards [hY_bdd, hg_ae true, hg_ae false] with o hy h1 h0
    simpa only [psiB_def, B_B] using hpsiCore_bd (f := g₀) hy h1 h0
  have hpsiA2_int : Integrable (fun o ↦ (psiA m₀ r₀ o) ^ 2) P₀ := by
    refine Integrable.of_bound (hpsiA_meas.pow_const 2).aestronglyMeasurable (B_A ^ 2) ?_
    filter_upwards [hpsiA_ae] with o ho
    rw [Real.norm_eq_abs, abs_sq]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ho 2
  have hpsiB2_int : Integrable (fun o ↦ (psiB m₀ g₀ o) ^ 2) P₀ := by
    refine Integrable.of_bound (hpsiB_meas.pow_const 2).aestronglyMeasurable (B_B ^ 2) ?_
    filter_upwards [hpsiB_ae] with o ho
    rw [Real.norm_eq_abs, abs_sq]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ho 2
  have hpsiAB_int : Integrable (fun o ↦ psiA m₀ r₀ o * psiB m₀ g₀ o) P₀ := by
    refine Integrable.of_bound (hpsiA_meas.mul hpsiB_meas).aestronglyMeasurable (B_A * B_B) ?_
    filter_upwards [hpsiA_ae, hpsiB_ae] with o hA hB
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hA hB (abs_nonneg _) (by dsimp [B_A]; positivity)
  exact ⟨hY_int, hg_int, hr_int, hpsiA2_int, hpsiB2_int, hpsiAB_int⟩

end IntegrabilityHelpers

/-! ### End-to-End Theorem 1, Corollary 1, and Joint Non-Vacuity Witness -/

section FixedLawMainTheorems

/-- **Theorem 1 (End-to-End)** (`\label{theo:main}`, lines 212–221): under the fixed-law
sample-splitting assumptions `\eqref{eq:sample_split}`–`\eqref{eq:rates2}` alone (without external
moment-convergence or auxiliary integrability hypotheses), if $E_{P_0}\psi_{a,\eta_0} \ne 0$,
$\sigma^2_{P_0} > 0$, and $z > 0$, then there exist $E_{1,n}, E_{2,n}$ with
$n E_{1,n} = O_{P_n}(1)$ and $n E_{2,n} = O_{P_n}(1)$ such that
$$
P_n\Bigl\{C_n = \bigl[\widehat{\varphi}_n - z(\widehat{\sigma}_n/\sqrt{n}) + E_{1,n},\;
\widehat{\varphi}_n + z(\widehat{\sigma}_n/\sqrt{n}) + E_{2,n}\bigr]\Bigr\} \to 1
\quad \text{as } n \to \infty.
$$ -/
theorem theorem1_scoreConfSet_asymptotic_wald_equiv
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {mHat rHat gHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y z : ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z x, c_m ≤ m₀ z x) (hmHat_pos : ∀ n u z x, c_m ≤ mHat n u z x)
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hrHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ rHat n p.1 z p.2))
    (hgHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ gHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hrHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ rHat n u z (covariate o)) 2 P₀)
    (hgHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ gHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z) :
    ∃ E₁ E₂ : (n : ℕ) → Ω n → ℝ,
      IsBigOProb P (fun n ω ↦ (n : ℝ) * E₁ n ω) ∧
      IsBigOProb P (fun n ω ↦ (n : ℝ) * E₂ n ω) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z =
          Set.Icc
            (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) -
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
                (gHat n (ξ n ω))) / Real.sqrt n) + E₁ n ω)
            (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) +
              z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
                (gHat n (ξ n ω))) / Real.sqrt n) + E₂ n ω)}) atTop (𝓝 1) := by
  obtain ⟨hY_int, hg_int, hr_int, hpsiA2_int, hpsiB2_int, hpsiAB_int⟩ :=
    psi_integrability_of_trueNuisance_bounded hnuis hc_m hm₀_pos hY_bdd
  obtain ⟨hA_conv, hA2_conv, hB_conv, hB2_conv, hAB_conv⟩ :=
    sampleSplit_psi_moments_tendstoInProb hnuis hc_m hm₀_pos hmHat_pos hY_bdd
      hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hgHat_meas
      hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv
  exact scoreConfSet_asymptotic_wald_equiv
    (mHat := fun n ω ↦ mHat n (ξ n ω)) (rHat := fun n ω ↦ rHat n (ξ n ω))
    (gHat := fun n ω ↦ gHat n (ξ n ω))
    hnuis hc_m hm₀_pos hY_int hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int
    hμ_a_ne hσ₀_pos hz hA_conv hA2_conv hB_conv hB2_conv hAB_conv

/-- **Corollary 1 (End-to-End)** (`\label{coro:main}`, lines 230–237 & 473–495): combining the
sample-splitting assumptions of **Theorem 1** with a LAN submodel and any locally regular
estimator `T` whose limiting covariance `TauCeti.covMatrix M 0 0` differs from
`asympVar P₀ m₀ r₀ g₀`, the Hájek–Le Cam convolution theorem forces $\sigma_{P_0} < s_{P_0}$, and
hence the score confidence set diameter is asymptotically strictly smaller than the Wald interval
diameter with probability tending to one. -/
theorem corollary1_diam_scoreConfSet_lt_wald
    {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ : Measure (Obs 𝒳)} [IsProbabilityMeasure P₀]
    {Ω Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {O : (n : ℕ) → Ω n → Fin n → Obs 𝒳} {ξ : (n : ℕ) → Ω n → Ξ n}
    {mHat rHat gHat : (n : ℕ) → Ξ n → Bool → 𝒳 → ℝ}
    {m₀ r₀ g₀ : Bool → 𝒳 → ℝ} {c_m C_Y z : ℝ}
    {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω_lan : ℕ → Type*} [∀ n, MeasurableSpace (Ω_lan n)]
    {P_sub : (n : ℕ) → EuclideanSpace ℝ I₀ → Measure (Ω_lan n)}
    [∀ n θ, IsProbabilityMeasure (P_sub n θ)]
    {θ₀ : EuclideanSpace ℝ I₀} {r_lan : ℕ → ℝ}
    {Δ_lan : (n : ℕ) → Ω_lan n → EuclideanSpace ℝ I₀}
    {Λ_lan : (n : ℕ) → EuclideanSpace ℝ I₀ → Ω_lan n → ℝ}
    {I₀_mat : Matrix I₀ I₀ ℝ}
    {ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ (Fin 1)} {J : Matrix (Fin 1) I₀ ℝ}
    {T : (n : ℕ) → Ω_lan n → EuclideanSpace ℝ (Fin 1)}
    {M : Measure (EuclideanSpace ℝ (Fin 1))} [IsProbabilityMeasure M]
    {phiTilde sTilde : (n : ℕ) → Ω n → ℝ}
    (hnuis : IsTrueNuisance P₀ m₀ r₀ g₀) (hc_m : 0 < c_m)
    (hm₀_pos : ∀ z x, c_m ≤ m₀ z x) (hmHat_pos : ∀ n u z x, c_m ≤ mHat n u z x)
    (hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y)
    (hO_meas : ∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i))
    (hO_ident : ∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀)
    (hO_indep : ∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n))
    (hξ_meas : ∀ n, Measurable (ξ n))
    (hmHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ mHat n p.1 z p.2))
    (hrHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ rHat n p.1 z p.2))
    (hgHat_meas : ∀ n z, Measurable (fun p : Ξ n × 𝒳 ↦ gHat n p.1 z p.2))
    (hmHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ mHat n u z (covariate o)) 2 P₀)
    (hrHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ rHat n u z (covariate o)) 2 P₀)
    (hgHat_memLp : ∀ n u z, MemLp (fun o : Obs 𝒳 ↦ gHat n u z (covariate o)) 2 P₀)
    (hSplit : ∀ n, IndepFun (ξ n) (O n) (P n))
    (hm_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)))
    (hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0)
    (hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀)
    (hz : 0 < z)
    (hLAN : HasLAN atTop P_sub θ₀ r_lan Δ_lan Λ_lan I₀_mat) (hI₀ : I₀_mat.PosDef)
    (hψ_dir : ∀ h : EuclideanSpace ℝ I₀,
      Tendsto (fun n ↦ r_lan n • (ψ (θ₀ + (r_lan n)⁻¹ • h) - ψ θ₀)) atTop
        (𝓝 (J.toEuclideanLin h)))
    (hReg : IsLocallyRegularEstimator atTop P_sub θ₀ r_lan ψ T M)
    (hM_lp : MemLp id 2 M)
    (heff : (J * I₀_mat⁻¹ * J.transpose) 0 0 = asympVar P₀ m₀ r₀ g₀)
    (hne : asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0)
    (hsTilde_nonneg : ∀ n ω, 0 ≤ sTilde n ω)
    (hs_conv : TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      Metric.diam (scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z) <
        Metric.diam (Set.Icc
          (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
          (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}) atTop (𝓝 1) := by
  obtain ⟨hY_int, hg_int, hr_int, hpsiA2_int, hpsiB2_int, hpsiAB_int⟩ :=
    psi_integrability_of_trueNuisance_bounded hnuis hc_m hm₀_pos hY_bdd
  obtain ⟨hA_conv, hA2_conv, hB_conv, hB2_conv, hAB_conv⟩ :=
    sampleSplit_psi_moments_tendstoInProb hnuis hc_m hm₀_pos hmHat_pos hY_bdd
      hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hgHat_meas
      hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv
  obtain ⟨hvar_lt, hsqrt_lt⟩ :=
    asympVar_lt_of_hajek_inefficient hLAN hI₀ hψ_dir hReg hM_lp heff hne
  have hcov_nn : 0 ≤ TauCeti.covMatrix M 0 0 := (asympVar_nonneg P₀ m₀ r₀ g₀).trans hvar_lt.le
  have hs_conv' : TendstoInProb P
      (fun n ω ↦ (sTilde n ω) ^ 2 - (Real.sqrt (TauCeti.covMatrix M 0 0)) ^ 2) := by
    simpa only [Real.sq_sqrt hcov_nn] using hs_conv
  exact tendsto_measureReal_diam_scoreConfSet_lt_wald
    (mHat := fun n ω ↦ mHat n (ξ n ω)) (rHat := fun n ω ↦ rHat n (ξ n ω))
    (gHat := fun n ω ↦ gHat n (ξ n ω))
    hnuis hc_m hm₀_pos hY_int hg_int hr_int hpsiA2_int hpsiB2_int hpsiAB_int
    hμ_a_ne hσ₀_pos hz (Real.sqrt_nonneg _) hsTilde_nonneg hsqrt_lt hs_conv'
    hA_conv hA2_conv hB_conv hB2_conv hAB_conv

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

private lemma ennreal_four_inv_sum_main : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
  have h1 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [add_assoc (4⁻¹ + 4⁻¹), h1, ← two_mul,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma integrable_fourPointObs_main (p00 p11 p01 p10 : Obs Bool) (f : Obs Bool → ℝ) :
    Integrable f
      (((4⁻¹ : ℝ≥0∞) • Measure.dirac p00 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p11) +
       ((4⁻¹ : ℝ≥0∞) • Measure.dirac p01 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p10)) := by
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  exact (((integrable_dirac (by norm_num)).smul_measure h4).add_measure
    ((integrable_dirac (by norm_num)).smul_measure h4)).add_measure
    (((integrable_dirac (by norm_num)).smul_measure h4).add_measure
      ((integrable_dirac (by norm_num)).smul_measure h4))

private lemma integral_fourPointObs_main (p00 p11 p01 p10 : Obs Bool) (f : Obs Bool → ℝ) :
    ∫ o, f o ∂(((4⁻¹ : ℝ≥0∞) • Measure.dirac p00 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p11) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac p01 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p10)) =
      (f p00 + f p11 + f p01 + f p10) / 4 := by
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hd (p : Obs Bool) : Integrable f ((4⁻¹ : ℝ≥0∞) • Measure.dirac p) :=
    (integrable_dirac (by norm_num)).smul_measure h4
  rw [integral_add_measure ((hd p00).add_measure (hd p11)) ((hd p01).add_measure (hd p10)),
    integral_add_measure (hd p00) (hd p11), integral_add_measure (hd p01) (hd p10)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

private lemma isTrueNuisance_fourPoint_witness (P : Measure (Obs Bool)) [IsProbabilityMeasure P]
    (hP : P = ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, false) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (1, true, true, false)) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, true) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (-1, true, true, true))) :
    IsTrueNuisance P (fun _ _ ↦ 1 / 2) (fun z _ ↦ if z then 1 else 0)
      (fun z x ↦ if z then (if x then -1 else 1) else 0) := by
  classical
  let m : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g : Bool → Bool → ℝ := fun z x ↦ if z then (if x then -1 else 1) else 0
  have hint (f : Obs Bool → ℝ) : Integrable f P := hP ▸ integrable_fourPointObs_main _ _ _ _ f
  have hsm (f : Bool → Bool → ℝ) (hf : ∀ z, Measurable (f z)) :
      StronglyMeasurable[covarInstSigma Bool] (fun o : Obs Bool ↦ f o.2.2.1 (covariate o)) := by
    let h : Bool × Bool → ℝ := fun p ↦ if p.1 then f true p.2 else f false p.2
    have hh : Measurable h := Measurable.ite (measurable_fst (MeasurableSet.singleton true))
      ((hf true).comp measurable_snd) ((hf false).comp measurable_snd)
    have heq : (fun o : Obs Bool ↦ f o.2.2.1 (covariate o)) =
        h ∘ (fun o : Obs Bool ↦ (o.2.2.1, o.2.2.2)) := by
      ext ⟨_, _, z, _⟩; cases z <;> rfl
    rw [heq]
    exact (hh.comp (comap_measurable _)).stronglyMeasurable
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun z ↦ by cases z <;> simp only [↓reduceIte] <;> fun_prop,
    fun _ ↦ by norm_num [m], ?_, ?_, ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointObs_main, integral_fourPointObs_main]
    simp only [Set.indicator_apply, Set.mem_preimage, covariate_mk, instrument_false,
      instrument_true]
    by_cases hf : false ∈ t <;> by_cases ht : true ∈ t <;> simp [hf, ht] <;> norm_num
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (hsm r (fun _ ↦ measurable_const)).aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointObs_main, integral_fourPointObs_main]
    simp only [Set.indicator_apply, Set.mem_preimage, treatment_false, treatment_true, r,
      ↓reduceIte]
    by_cases h00 : (false, false) ∈ t <;> by_cases h10 : (true, false) ∈ t <;>
      by_cases h01 : (false, true) ∈ t <;> by_cases h11 : (true, true) ∈ t <;>
      simp [h00, h10, h01, h11]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (hsm g (fun _ ↦ by dsimp [g]; fun_prop)).aestronglyMeasurable).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointObs_main, integral_fourPointObs_main]
    simp only [Set.indicator_apply, Set.mem_preimage, outcome_mk, covariate_mk, g, ↓reduceIte]
    by_cases h00 : (false, false) ∈ t <;> by_cases h10 : (true, false) ∈ t <;>
      by_cases h01 : (false, true) ∈ t <;> by_cases h11 : (true, true) ∈ t <;>
      simp [h00, h10, h01, h11]

private lemma witness_lan_submodel :
    ∃ (P_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 2)))
      (hP_sub : ∀ n θ, IsProbabilityMeasure (P_sub n θ))
      (r_lan : ℕ → ℝ)
      (Δ_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (Λ_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (T_ineff : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (M : Measure (EuclideanSpace ℝ (Fin 1))) (hM : IsProbabilityMeasure M),
      let _ := hP_sub; let _ := hM
      let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
      let I₀_mat : Matrix (Fin 1) (Fin 1) ℝ := 1
      let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
      let J : Matrix (Fin 1) (Fin 1) ℝ := 1
      HasLAN atTop P_sub θ₀ r_lan Δ_sub Λ_sub I₀_mat ∧ I₀_mat.PosDef ∧
      (∀ h : EuclideanSpace ℝ (Fin 1),
        Tendsto (fun n ↦ r_lan n • (ψ (θ₀ + (r_lan n)⁻¹ • h) - ψ θ₀)) atTop
          (𝓝 (J.toEuclideanLin h))) ∧
      IsLocallyRegularEstimator atTop P_sub θ₀ r_lan ψ T_ineff M ∧ MemLp id 2 M ∧
      (J * I₀_mat⁻¹ * J.transpose) 0 0 = 1 ∧
      TauCeti.covMatrix M 0 0 = 2 := by
  obtain ⟨_, P_lan, hP_lan, θ_lan, r_lan, Δ_lan, Λ_lan, T_eff, -, hLAN_lan, -, -, -, hTeff_eq⟩ :=
    exists_gaussian_shift_lan_and_regular_estimator_witness
  let _ := hP_lan
  let emb : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun v ↦ toLp 2 ![v 0, 0]
  have hemb_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) : emb (c • v) = c • emb v := by
    ext i; fin_cases i <;> simp [emb]
  let P_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun n θ ↦ P_lan n (θ_lan + emb θ)
  have hP_sub (n : ℕ) (θ : EuclideanSpace ℝ (Fin 1)) : IsProbabilityMeasure (P_sub n θ) :=
    hP_lan n (θ_lan + emb θ)
  let _ := hP_sub
  let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
  let π₀ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let Δ_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ π₀.toEuclideanLin (Δ_lan n ω)
  let Λ_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n h ω ↦ Λ_lan n (emb h) ω
  let I₀_mat : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hI₀ : I₀_mat.PosDef := Matrix.PosDef.one
  have hP_sub0 (n : ℕ) : P_sub n θ₀ = P_lan n θ_lan := by
    have h0 : emb θ₀ = 0 := by ext i; fin_cases i <;> simp [emb, θ₀]
    dsimp only [P_sub]
    rw [h0, add_zero]
  have hP_sub_loc (n : ℕ) (h : EuclideanSpace ℝ (Fin 1)) :
      P_sub n (θ₀ + (r_lan n)⁻¹ • h) = P_lan n (θ_lan + (r_lan n)⁻¹ • emb h) := by
    dsimp [P_sub, θ₀]
    rw [zero_add, hemb_smul]
  have hLAN_sub : HasLAN atTop P_sub θ₀ r_lan Δ_sub Λ_sub I₀_mat := by
    have hπ₀_cont : Continuous π₀.toEuclideanLin :=
      π₀.toEuclideanLin.toContinuousLinearMap.continuous
    have hr_pos : ∀ᶠ n in atTop, 0 < r_lan n := hLAN_lan.2.1
    have hr_top : Tendsto r_lan atTop atTop := hLAN_lan.2.2.1
    have hscore_dist := hLAN_lan.2.2.2.1
    have hscore_loc := hLAN_lan.2.2.2.2.1
    have hllr_meas := hLAN_lan.2.2.2.2.2.1
    have hac_lan := hLAN_lan.2.2.2.2.2.2.1
    have hrn_lan := hLAN_lan.2.2.2.2.2.2.2.1
    have hrem_lan := hLAN_lan.2.2.2.2.2.2.2.2
    refine ⟨hI₀.posSemidef, hr_pos, hr_top, ?_,
      fun h n ↦ ?_, fun h n ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ε hε ↦ ?_⟩
    · have hdist := hscore_dist.continuous_comp hπ₀_cont
      have hmap : (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map π₀.toEuclideanLin =
          (multivariateGaussian 0 I₀_mat).map id := by
        have h1 := TauCeti.Probability.map_affine_multivariateGaussian
          0 Matrix.PosDef.one.posSemidef π₀ 0
        have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ π₀.toEuclideanLin x + 0) =
            π₀.toEuclideanLin := funext fun x ↦ add_zero _
        have hcov : π₀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * π₀.transpose = I₀_mat := by
          ext i j; fin_cases i; fin_cases j
          simp [π₀, I₀_mat, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hfun, map_zero, add_zero, hcov] at h1
        exact h1.trans Measure.map_id.symm
      have hpm : (⟨(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
          (fun x ↦ π₀.toEuclideanLin (id x)),
            inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) =
          ⟨(multivariateGaussian 0 I₀_mat).map id, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (by simpa using hmap)
      refine ⟨fun n ↦ ?_, aemeasurable_id, ?_⟩
      · rw [hP_sub0]
        exact hdist.forall_aemeasurable n
      · simpa only [Δ_sub, hP_sub0] using hpm ▸ hdist.tendsto
    · dsimp only [Δ_sub]
      rw [hP_sub_loc]
      exact hπ₀_cont.measurable.comp_aemeasurable (hscore_loc (emb h) n)
    · rw [hP_sub0]
      exact hllr_meas (emb h) n
    · filter_upwards [hac_lan (emb h)] with n hn
      rwa [hP_sub_loc, hP_sub0]
    · filter_upwards [hrn_lan (emb h)] with n hn
      rwa [hP_sub_loc, hP_sub0]
    · have hrem := hrem_lan (emb h) ε hε
      refine hrem.congr fun n ↦ ?_
      rw [hP_sub0]
      congr 2; ext ω
      simp only [Λ_sub, Δ_sub]
      have h1 : ⟪emb h, Δ_lan n ω⟫ = ⟪h, π₀.toEuclideanLin (Δ_lan n ω)⟫ := by
        have hL : ⟪emb h, Δ_lan n ω⟫ =
            ∑ i : Fin 2, (emb h : EuclideanSpace ℝ (Fin 2)) i * (Δ_lan n ω) i := by
          rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]; ring
        have hR : ⟪h, π₀.toEuclideanLin (Δ_lan n ω)⟫ =
            ∑ i : Fin 1, h i * (π₀.toEuclideanLin (Δ_lan n ω)) i := by
          rw [PiLp.inner_apply]; simp; ring
        rw [hL, hR]
        simp [Fin.sum_univ_two, emb, π₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      have h2 : ⟪emb h, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (emb h)⟫ =
          ⟪h, I₀_mat.toEuclideanLin h⟫ := by
        have hL : ⟪emb h, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (emb h)⟫ =
            ∑ i : Fin 2, (emb h : EuclideanSpace ℝ (Fin 2)) i *
              ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (emb h)) i := by
          rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]; ring
        have hR : ⟪h, I₀_mat.toEuclideanLin h⟫ =
            ∑ i : Fin 1, h i * (I₀_mat.toEuclideanLin h) i := by
          rw [PiLp.inner_apply]; simp; ring
        rw [hL, hR]
        simp [Fin.sum_univ_two, emb, I₀_mat, Matrix.toEuclideanLin]
      rw [h1, h2]
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let J : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hψ_dir (h : EuclideanSpace ℝ (Fin 1)) :
      Tendsto (fun n ↦ r_lan n • (ψ (θ₀ + (r_lan n)⁻¹ • h) - ψ θ₀)) atTop
        (𝓝 (J.toEuclideanLin h)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hLAN_lan.2.1] with n hn
    ext i
    simp [ψ, J, θ₀, smul_inv_smul₀ hn.ne', Matrix.toEuclideanLin]
  let L_sum : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
  let T_ineff : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ L_sum.toEuclideanLin (T_eff n ω - θ_lan)
  let S_ineff : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  have hS_ineff_psd : S_ineff.PosSemidef := by
    have heq : S_ineff = L_sum * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L_sum.transpose := by
      ext i j; fin_cases i; fin_cases j
      simp [S_ineff, L_sum, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [heq]
    exact posSemidef_mul_mul_transpose Matrix.PosDef.one.posSemidef L_sum
  let M : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S_ineff
  have hM : IsProbabilityMeasure M := inferInstance
  have hReg : IsLocallyRegularEstimator atTop P_sub θ₀ r_lan ψ T_ineff M := by
    intro h
    have hshift := (hLAN_lan.tendstoInDistribution_score_shift (emb h)).continuous_comp
      (g := fun x : EuclideanSpace ℝ (Fin 2) ↦ L_sum.toEuclideanLin x - h)
      ((L_sum.toEuclideanLin.toContinuousLinearMap.continuous).sub continuous_const)
    have hmean_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (emb h) = emb h := by
      ext i; fin_cases i <;>
        simp [Matrix.toEuclideanLin, emb]
    have hmap : (multivariateGaussian (emb h)
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ L_sum.toEuclideanLin x - h) = M.map id := by
      have h1 := TauCeti.Probability.map_affine_multivariateGaussian
        (emb h) Matrix.PosDef.one.posSemidef L_sum (-h)
      have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ L_sum.toEuclideanLin x + -h) =
          fun x ↦ L_sum.toEuclideanLin x - h := funext fun x ↦ sub_eq_add_neg _ _
      have hmean : L_sum.toEuclideanLin (emb h) + -h = 0 := by
        ext i; fin_cases i
        simp [L_sum, emb, Matrix.toEuclideanLin]
      have hcov : L_sum * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L_sum.transpose = S_ineff := by
        ext i j; fin_cases i; fin_cases j
        simp [S_ineff, L_sum, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      rw [hfun, hmean, hcov] at h1
      exact h1.trans Measure.map_id.symm
    have hev_eq : ∀ᶠ n in atTop,
        (fun ω ↦ r_lan n • (T_ineff n ω - ψ (θ₀ + (r_lan n)⁻¹ • h))) =
          fun ω ↦ L_sum.toEuclideanLin (Δ_lan n ω) - h := by
      filter_upwards [hLAN_lan.2.1] with n hn
      funext ω
      dsimp [T_ineff, ψ, θ₀]
      rw [zero_add, smul_sub, ← LinearMap.map_smul, hTeff_eq n ω, smul_smul,
        mul_inv_cancel₀ hn.ne', one_smul]
    have hpm : (⟨(multivariateGaussian (emb h)
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map ((fun x ↦ L_sum.toEuclideanLin x - h) ∘ id),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) =
        ⟨M.map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simpa [Function.comp_id] using hmap)
    have hmeas_lhs (n : ℕ) :
        AEMeasurable (fun ω ↦ r_lan n • (T_ineff n ω - ψ (θ₀ + (r_lan n)⁻¹ • h)))
          (P_sub n (θ₀ + (r_lan n)⁻¹ • h)) := by
      by_cases hrn0 : r_lan n = 0
      · simp only [hrn0, zero_smul]
        exact aemeasurable_const
      · have heq_n :
            (fun ω ↦ r_lan n • (T_ineff n ω - ψ (θ₀ + (r_lan n)⁻¹ • h))) =
              fun ω ↦ L_sum.toEuclideanLin (Δ_lan n ω) - h := by
          funext ω
          dsimp [T_ineff, ψ, θ₀]
          rw [zero_add, smul_sub, ← LinearMap.map_smul, hTeff_eq n ω, smul_smul,
            mul_inv_cancel₀ hrn0, one_smul]
        rw [heq_n, hP_sub_loc]
        exact ((L_sum.toEuclideanLin.toContinuousLinearMap.continuous.sub
          continuous_const).measurable.comp_aemeasurable
            (hLAN_lan.2.2.2.2.1 (emb h) n))
    refine ⟨hmeas_lhs, aemeasurable_id, ?_⟩
    have ht_comp := hshift.tendsto
    rw [hmean_eq] at ht_comp
    have ht_rhs := hpm ▸ ht_comp
    simp_rw [hP_sub_loc]
    refine ht_rhs.congr' ?_
    filter_upwards [hev_eq] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    rw [hn]; rfl
  have hM_lp : MemLp id 2 M := IsGaussian.memLp_two_id
  have heff : (J * I₀_mat⁻¹ * J.transpose) 0 0 = 1 := by
    simp [J, I₀_mat]
  have hcovM : TauCeti.covMatrix M 0 0 = 2 := by
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 hS_ineff_psd]
    simp [S_ineff]
  exact ⟨P_sub, hP_sub, r_lan, Δ_sub, Λ_sub, T_ineff, M, hM, hLAN_sub, hI₀, hψ_dir, hReg,
    hM_lp, heff, hcovM⟩

/-- Active unconditional non-degenerate joint-hypothesis witness simultaneously inhabiting every
hypothesis and conclusion of `theorem1_scoreConfSet_asymptotic_wald_equiv` (**Theorem 1**) and
`corollary1_diam_scoreConfSet_lt_wald` (**Corollary 1**) on `Obs Bool` (`asympVar = 1 > 0`,
`∫ psiA = 1 ≠ 0`) paired with a 1D Gaussian shift submodel (`I₀_mat = 1`, `M = N(0, 2)`). -/
theorem exists_fixedLaw_asymptotics_witness :
    Nontrivial (Obs Bool) ∧ Nontrivial (EuclideanSpace ℝ (Fin 1)) ∧
      ∃ (P₀ : Measure (Obs Bool)) (hP₀ : IsProbabilityMeasure P₀)
        (P : (n : ℕ) → Measure (Fin n → Obs Bool)) (hP : ∀ n, IsProbabilityMeasure (P n))
        (O : (n : ℕ) → (Fin n → Obs Bool) → Fin n → Obs Bool)
        (ξ : (n : ℕ) → (Fin n → Obs Bool) → Unit)
        (mHat rHat gHat : (n : ℕ) → Unit → Bool → Bool → ℝ)
        (m₀ r₀ g₀ : Bool → Bool → ℝ) (c_m C_Y z : ℝ)
        (P_sub : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 2)))
        (hP_sub : ∀ n θ, IsProbabilityMeasure (P_sub n θ))
        (θ₀ : EuclideanSpace ℝ (Fin 1)) (r_lan : ℕ → ℝ)
        (Δ_lan : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
        (Λ_lan : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (I₀_mat : Matrix (Fin 1) (Fin 1) ℝ)
        (ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (J : Matrix (Fin 1) (Fin 1) ℝ)
        (T : (n : ℕ) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
        (M : Measure (EuclideanSpace ℝ (Fin 1))) (hM : IsProbabilityMeasure M)
        (phiTilde sTilde : (n : ℕ) → (Fin n → Obs Bool) → ℝ),
        let _ := hP₀; let _ := hP; let _ := hP_sub; let _ := hM
        IsTrueNuisance P₀ m₀ r₀ g₀ ∧ 0 < c_m ∧
        (∀ z x, c_m ≤ m₀ z x) ∧ (∀ n u z x, c_m ≤ mHat n u z x) ∧
        (∀ᵐ o ∂P₀, |outcome o| ≤ C_Y) ∧
        (∀ n (i : Fin n), Measurable (fun ω ↦ O n ω i)) ∧
        (∀ n (i : Fin n), (P n).map (fun ω ↦ O n ω i) = P₀) ∧
        (∀ n, iIndepFun (fun i ω ↦ O n ω i) (P n)) ∧
        (∀ n, Measurable (ξ n)) ∧
        (∀ n z, Measurable (fun p : Unit × Bool ↦ mHat n p.1 z p.2)) ∧
        (∀ n z, Measurable (fun p : Unit × Bool ↦ rHat n p.1 z p.2)) ∧
        (∀ n z, Measurable (fun p : Unit × Bool ↦ gHat n p.1 z p.2)) ∧
        (∀ n u z, MemLp (fun o : Obs Bool ↦ mHat n u z (covariate o)) 2 P₀) ∧
        (∀ n u z, MemLp (fun o : Obs Bool ↦ rHat n u z (covariate o)) 2 P₀) ∧
        (∀ n u z, MemLp (fun o : Obs Bool ↦ gHat n u z (covariate o)) 2 P₀) ∧
        (∀ n, IndepFun (ξ n) (O n) (P n)) ∧
        TendstoInProb P (fun n ω ↦ Real.sqrt
          (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) ∧
        TendstoInProb P (fun n ω ↦ Real.sqrt
          (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) ∧
        TendstoInProb P (fun n ω ↦ Real.sqrt
          (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) ∧
        ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0 ∧ 0 < asympVar P₀ m₀ r₀ g₀ ∧ 0 < z ∧
        HasLAN atTop P_sub θ₀ r_lan Δ_lan Λ_lan I₀_mat ∧ I₀_mat.PosDef ∧
        (∀ h : EuclideanSpace ℝ (Fin 1),
          Tendsto (fun n ↦ r_lan n • (ψ (θ₀ + (r_lan n)⁻¹ • h) - ψ θ₀)) atTop
            (𝓝 (J.toEuclideanLin h))) ∧
        IsLocallyRegularEstimator atTop P_sub θ₀ r_lan ψ T M ∧ MemLp id 2 M ∧
        (J * I₀_mat⁻¹ * J.transpose) 0 0 = asympVar P₀ m₀ r₀ g₀ ∧
        asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0 ∧
        (∀ n ω, 0 ≤ sTilde n ω) ∧
        TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0) ∧
        (∃ E₁ E₂ : (n : ℕ) → (Fin n → Obs Bool) → ℝ,
          IsBigOProb P (fun n ω ↦ (n : ℝ) * E₁ n ω) ∧
          IsBigOProb P (fun n ω ↦ (n : ℝ) * E₂ n ω) ∧
          Tendsto (fun n ↦ (P n).real {ω |
            scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) z =
              Set.Icc
                (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) -
                  z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω))
                    (rHat n (ξ n ω)) (gHat n (ξ n ω))) / Real.sqrt n) + E₁ n ω)
                (drmlEst n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω)) (gHat n (ξ n ω)) +
                  z * (Real.sqrt (drmlVarEst n (O n ω) (mHat n (ξ n ω))
                    (rHat n (ξ n ω)) (gHat n (ξ n ω))) / Real.sqrt n) + E₂ n ω)})
            atTop (𝓝 1)) ∧
        Tendsto (fun n ↦ (P n).real {ω |
          Metric.diam (scoreConfSet n (O n ω) (mHat n (ξ n ω)) (rHat n (ξ n ω))
            (gHat n (ξ n ω)) z) <
          Metric.diam (Set.Icc
            (phiTilde n ω - z * (sTilde n ω / Real.sqrt n))
            (phiTilde n ω + z * (sTilde n ω / Real.sqrt n)))}) atTop (𝓝 1) := by
  have hnt_obs : Nontrivial (Obs Bool) :=
    ⟨(0, false, false, false), (1, false, false, false), by simp⟩
  have hnt_euc : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨0, toLp 2 ![1], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h)⟩
  let P₀ : Measure (Obs Bool) :=
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, false) +
     (4⁻¹ : ℝ≥0∞) • Measure.dirac (1, true, true, false)) +
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, true) +
     (4⁻¹ : ℝ≥0∞) • Measure.dirac (-1, true, true, true))
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by
    simp only [P₀, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← add_assoc]
    exact ennreal_four_inv_sum_main⟩
  let m₀ : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r₀ : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g₀ : Bool → Bool → ℝ := fun z x ↦ if z then (if x then -1 else 1) else 0
  have hnuis : IsTrueNuisance P₀ m₀ r₀ g₀ := isTrueNuisance_fourPoint_witness P₀ rfl
  let c_m : ℝ := 1 / 4
  let C_Y : ℝ := 1
  let z : ℝ := 1
  have hc_m : 0 < c_m := by norm_num
  have hm₀_pos : ∀ z' x, c_m ≤ m₀ z' x := fun _ _ ↦ by norm_num [c_m, m₀]
  have hY_bdd : ∀ᵐ o ∂P₀, |outcome o| ≤ C_Y := by
    rw [ae_iff]
    simp only [P₀, add_apply, smul_apply, C_Y]
    norm_num
  have hμ_a : ∫ o, psiA m₀ r₀ o ∂P₀ = 1 := by
    rw [integral_fourPointObs_main]
    norm_num [psiA_apply, m₀, r₀]
  have hμ_a_ne : ∫ o, psiA m₀ r₀ o ∂P₀ ≠ 0 := by rw [hμ_a]; exact one_ne_zero
  have hlate : lateFunctional P₀ r₀ g₀ = 0 := by
    rw [lateFunctional_def, integral_fourPointObs_main, integral_fourPointObs_main]
    norm_num [r₀, g₀]
  have hasymp : asympVar P₀ m₀ r₀ g₀ = 1 := by
    rw [asympVar_def]
    have hnf (o : Obs Bool) : nonparamInfluenceFn P₀ m₀ r₀ g₀ o = psiB m₀ g₀ o := by
      rw [nonparamInfluenceFn_def, hlate, zero_mul, sub_zero]
      have hden : ∫ o', (r₀ true (covariate o') - r₀ false (covariate o')) ∂P₀ = 1 := by
        rw [integral_fourPointObs_main]; norm_num [r₀]
      rw [hden, div_one]
    simp_rw [hnf]
    rw [integral_fourPointObs_main]
    norm_num [psiB_apply, m₀, g₀]
  have hσ₀_pos : 0 < asympVar P₀ m₀ r₀ g₀ := by rw [hasymp]; exact zero_lt_one
  let P : (n : ℕ) → Measure (Fin n → Obs Bool) := fun n ↦ Measure.pi (fun _ : Fin n ↦ P₀)
  have hP (n : ℕ) : IsProbabilityMeasure (P n) := inferInstance
  let O : (n : ℕ) → (Fin n → Obs Bool) → Fin n → Obs Bool := fun _ ω ↦ ω
  let ξ : (n : ℕ) → (Fin n → Obs Bool) → Unit := fun _ _ ↦ ()
  let mHat : (n : ℕ) → Unit → Bool → Bool → ℝ := fun _ _ ↦ m₀
  let rHat : (n : ℕ) → Unit → Bool → Bool → ℝ := fun _ _ ↦ r₀
  let gHat : (n : ℕ) → Unit → Bool → Bool → ℝ := fun _ _ ↦ g₀
  have hO_meas (n : ℕ) (i : Fin n) : Measurable (fun ω ↦ O n ω i) := measurable_pi_apply i
  have hO_ident (n : ℕ) (i : Fin n) : (P n).map (fun ω ↦ O n ω i) = P₀ :=
    (measurePreserving_eval (fun _ : Fin n ↦ P₀) i).map_eq
  have hO_indep (n : ℕ) : iIndepFun (fun i ω ↦ O n ω i) (P n) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hξ_meas (n : ℕ) : Measurable (ξ n) := measurable_const
  have hmHat_meas (n : ℕ) (z' : Bool) : Measurable (fun p : Unit × Bool ↦ mHat n p.1 z' p.2) :=
    measurable_of_finite _
  have hrHat_meas (n : ℕ) (z' : Bool) : Measurable (fun p : Unit × Bool ↦ rHat n p.1 z' p.2) :=
    measurable_of_finite _
  have hgHat_meas (n : ℕ) (z' : Bool) : Measurable (fun p : Unit × Bool ↦ gHat n p.1 z' p.2) :=
    measurable_of_finite _
  have hmHat_memLp (n : ℕ) (u : Unit) (z' : Bool) :
      MemLp (fun o : Obs Bool ↦ mHat n u z' (covariate o)) 2 P₀ :=
    MemLp.of_bound (measurable_const.aestronglyMeasurable) 1
      (Eventually.of_forall fun _ ↦ by norm_num [mHat, m₀])
  have hrHat_memLp (n : ℕ) (u : Unit) (z' : Bool) :
      MemLp (fun o : Obs Bool ↦ rHat n u z' (covariate o)) 2 P₀ :=
    MemLp.of_bound (measurable_const.aestronglyMeasurable) 1
      (Eventually.of_forall fun _ ↦ by cases z' <;> norm_num [rHat, r₀])
  have hgHat_memLp (n : ℕ) (u : Unit) (z' : Bool) :
      MemLp (fun o : Obs Bool ↦ gHat n u z' (covariate o)) 2 P₀ :=
    MemLp.of_bound ((measurable_of_finite (g₀ z')).comp
      measurable_covariate_obs_main).aestronglyMeasurable 1
      (Eventually.of_forall fun o ↦ by
        rcases o with ⟨_, _, _, x⟩; cases z' <;> cases x <;> norm_num [gHat, g₀])
  have hSplit (n : ℕ) : IndepFun (ξ n) (O n) (P n) := indepFun_const_left () (O n)
  have hzero_conv : TendstoInProb P (fun _ _ ↦ (0 : ℝ)) := by
    intro ε hε; simp [hε.not_gt]
  have hm_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (mHat n (ξ n ω) o.2.2.1 (covariate o) - m₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) := by
    simpa [mHat] using hzero_conv
  have hr_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (rHat n (ξ n ω) o.2.2.1 (covariate o) - r₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) := by
    simpa [rHat] using hzero_conv
  have hg_conv : TendstoInProb P (fun n ω ↦ Real.sqrt
      (∫ o, (gHat n (ξ n ω) o.2.2.1 (covariate o) - g₀ o.2.2.1 (covariate o)) ^ 2 ∂P₀)) := by
    simpa [gHat] using hzero_conv
  obtain ⟨P_sub, hP_sub, r_lan, Δ_lan, Λ_lan, T_ineff, M, hM,
    hLAN_sub, hI₀, hψ_dir, hReg, hM_lp, heff1, hcovM⟩ := witness_lan_submodel
  let _ := hP_sub; let _ := hM
  have heff : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
      (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose) 0 0 = asympVar P₀ m₀ r₀ g₀ := by
    rw [hasymp]; exact heff1
  have hne : asympVar P₀ m₀ r₀ g₀ ≠ TauCeti.covMatrix M 0 0 := by
    rw [hasymp, hcovM]; norm_num
  let phiTilde : (n : ℕ) → (Fin n → Obs Bool) → ℝ := fun _ _ ↦ 0
  let sTilde : (n : ℕ) → (Fin n → Obs Bool) → ℝ := fun _ _ ↦ Real.sqrt 2
  have hsTilde_nonneg (n : ℕ) (ω : Fin n → Obs Bool) : 0 ≤ sTilde n ω := Real.sqrt_nonneg 2
  have hs_conv : TendstoInProb P (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0) := by
    intro ε hε
    have heq : (fun n ω ↦ (sTilde n ω) ^ 2 - TauCeti.covMatrix M 0 0) = fun _ _ ↦ (0 : ℝ) := by
      ext n ω; dsimp [sTilde]; rw [hcovM, Real.sq_sqrt (by norm_num), sub_self]
    rw [heq]
    exact hzero_conv ε hε
  have hthm1 := theorem1_scoreConfSet_asymptotic_wald_equiv hnuis hc_m hm₀_pos (fun _ _ ↦ hm₀_pos)
    hY_bdd hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas hgHat_meas
    hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv hμ_a_ne hσ₀_pos
    (by norm_num : (0 : ℝ) < z)
  have hcor1 := corollary1_diam_scoreConfSet_lt_wald (phiTilde := phiTilde) hnuis hc_m hm₀_pos
    (fun _ _ ↦ hm₀_pos) hY_bdd hO_meas hO_ident hO_indep hξ_meas hmHat_meas hrHat_meas
    hgHat_meas hmHat_memLp hrHat_memLp hgHat_memLp hSplit hm_conv hr_conv hg_conv hμ_a_ne
    hσ₀_pos (by norm_num : (0 : ℝ) < z) hLAN_sub hI₀ hψ_dir hReg hM_lp heff hne
    hsTilde_nonneg hs_conv
  exact ⟨hnt_obs, hnt_euc, P₀, hP₀, P, hP, O, ξ, mHat, rHat, gHat, m₀, r₀, g₀, c_m, C_Y, z,
    P_sub, hP_sub, 0, r_lan, Δ_lan, Λ_lan, 1, id, 1, T_ineff, M, hM, phiTilde, sTilde,
    hnuis, hc_m, hm₀_pos, fun _ _ ↦ hm₀_pos, hY_bdd, hO_meas, hO_ident, hO_indep, hξ_meas,
    hmHat_meas, hrHat_meas, hgHat_meas, hmHat_memLp, hrHat_memLp, hgHat_memLp, hSplit,
    hm_conv, hr_conv, hg_conv, hμ_a_ne, hσ₀_pos, by norm_num, hLAN_sub, hI₀, hψ_dir, hReg,
    hM_lp, heff, hne, hsTilde_nonneg, hs_conv, hthm1, hcor1⟩

end FixedLawMainTheorems

end Papers.arxiv_2506_10449

end
