module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein,
   "Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution with Applications
   to Treatment of Nonresponse", arXiv:2511.15373 (v1), https://arxiv.org/abs/2511.15373v1.
   Original paper copyright (c) 2025 Eitan Greenshtein, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_15373.AsymptoticUniqueness
public import Papers.arxiv_2511_15373.SurveyChannels

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.StrongLaw

/-!
# Unconditional Non-Vacuity Witnesses and Finite-Support Boundary Counterexample

This module constructs explicit, unconditional, non-degenerate instances verifying every hypothesis
and conclusion of the main results in Eitan Greenshtein, *"Consistent Empirical Bayes Estimation
of the Mean of a Mixing Distribution with Applications to Treatment of Nonresponse"*
(`arXiv:2511.15373v1`), together with the compiling finite-support coverage counterexample when a
point of $A$ carries zero $\mu$-mass:

1. **Compact-interval Bernoulli family (`SubIcc = [1/4, 3/4]`)**: non-identifiable truncated
   Bernoulli model on a non-degenerate compact interval, providing concrete witnesses for
   response-covering uniqueness (`Papers.arxiv_2511_15373.mixtureMean_eq_of_isGMLE_truncated`),
   finite-support asymptotic uniqueness
   (`Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_of_finite`), general-support asymptotic
   uniqueness (`Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_sub_truncated`), and strong
   consistency
   (`Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE`)
   with two distinct GMLE sequences converging weakly to distinct mixing laws ($G$ vs.
   $\delta_{1/2}$).
2. **Uncountable continuous response space (`Y = ℝ`, `A = [0, 1]`, `μ = volume`)**: linear-tilt
   family on `[-1/2, 1/2]` witnessing uniform-over-all-GMLEs oscillation vanishing
   (`Papers.arxiv_2511_15373.ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt`).
3. **Nontrivial-censoring responder-subsample reduction (`κ = 1` stratified Binomial-Binomial)**:
   nontrivial nonresponse mass $Q(A^c) = 1/2 > 0$ with two distinct responder-subsample GMLE
   sequences converging to distinct mixing laws yet both estimating $\eta_G$ consistently via
   `Papers.arxiv_2511_15373.ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture`.
4. **Finite-support zero-atom coverage counterexample**: on `Y = ℝ` with finite measurable
   response set `A = {0, 1, 2}` and `μ = Measure.dirac 0 + Measure.dirac 1`,
   `IsConditionalMeanRegular` holds for a normalized density while `μ {2} = 0`, so
   `CoversResponseSet A` fails almost surely for every $n$, confirming the necessity of
   `∀ z ∈ A, 0 < μ {z}` in
   `Papers.arxiv_2511_15373.ae_eventually_coversResponseSet_of_finite`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Uniformity

namespace Papers.arxiv_2511_15373

/-! ### 1. Non-degenerate compact-interval Bernoulli witness -/

section BernoulliSubIccWitness

/-- Non-degenerate compact parameter interval `[1/4, 3/4]` for the truncated Bernoulli model. -/
abbrev SubIcc : Type :=
  ↥(Set.Icc (1 / 4 : ℝ) (3 / 4))

/-- Bernoulli observation kernel `b ↦ if b then θ else 1 - θ` on `SubIcc`. -/
def subBernoulliKernel (b : Bool) (θ : SubIcc) : ℝ :=
  if b then θ.1 else 1 - θ.1

/-- Unfolding lemma for `subBernoulliKernel`. -/
lemma subBernoulliKernel_def (b : Bool) (θ : SubIcc) :
    subBernoulliKernel b θ = if b then θ.1 else 1 - θ.1 := by rfl

@[simp, grind =]
lemma subBernoulliKernel_true (θ : SubIcc) :
    subBernoulliKernel true θ = θ.1 := by rfl

@[simp, grind =]
lemma subBernoulliKernel_false (θ : SubIcc) :
    subBernoulliKernel false θ = 1 - θ.1 := by rfl

/-- Target identity functional `θ ↦ θ` on `SubIcc`. -/
def subBernoulliEta (θ : SubIcc) : ℝ :=
  θ.1

/-- Unfolding lemma for `subBernoulliEta`. -/
lemma subBernoulliEta_def (θ : SubIcc) :
    subBernoulliEta θ = θ.1 := by rfl

@[simp, grind =]
lemma subBernoulliEta_apply (θ : SubIcc) :
    subBernoulliEta θ = θ.1 := by rfl

private lemma subBernoulliKernel_bounds (b : Bool) (θ : SubIcc) :
    1 / 4 ≤ subBernoulliKernel b θ ∧ subBernoulliKernel b θ ≤ 3 / 4 := by
  have h1 := θ.2.1
  have h2 := θ.2.2
  cases b <;> simp only [subBernoulliKernel_true, subBernoulliKernel_false] <;> constructor <;>
    linarith

private lemma responseProb_subBernoulli (θ : SubIcc) :
    responseProb Measure.count subBernoulliKernel Set.univ θ = 1 := by
  rw [responseProb_def, Measure.restrict_univ, integral_fintype Integrable.of_finite]
  simp

private lemma truncatedDensity_subBernoulli_eq :
    truncatedDensity Measure.count subBernoulliKernel Set.univ = subBernoulliKernel := by
  ext b θ
  rw [truncatedDensity_of_mem (mem_univ b), responseProb_subBernoulli, div_one]

private def bernoulliIndicatorScore (b : Bool) : ℝ :=
  if b then 1 else 0

private lemma condResponseMean_subBernoulli (θ : SubIcc) :
    condResponseMean Measure.count subBernoulliKernel Set.univ bernoulliIndicatorScore θ =
      subBernoulliEta θ := by
  rw [condResponseMean_def, truncatedDensity_subBernoulli_eq, Measure.restrict_univ,
    integral_fintype Integrable.of_finite]
  simp [bernoulliIndicatorScore]

private lemma continuous_subBernoulliKernel_uncurry :
    Continuous subBernoulliKernel.uncurry := by
  have heq : subBernoulliKernel.uncurry = fun p : Bool × SubIcc ↦
      (if p.1 then (1 : ℝ) else 0) * p.2.1 + (if p.1 then (0 : ℝ) else 1) * (1 - p.2.1) := by
    ext ⟨b, θ⟩
    cases b <;> simp [subBernoulliKernel]
  rw [heq]
  have h1 : Continuous fun p : Bool × SubIcc ↦ if p.1 then (1 : ℝ) else 0 :=
    Continuous.comp (g := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      continuous_of_discreteTopology continuous_fst
  have h2 : Continuous fun p : Bool × SubIcc ↦ if p.1 then (0 : ℝ) else 1 :=
    Continuous.comp (g := fun b : Bool ↦ if b then (0 : ℝ) else 1)
      continuous_of_discreteTopology continuous_fst
  have hval : Continuous fun p : Bool × SubIcc ↦ p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact (h1.mul hval).add (h2.mul (continuous_const.sub hval))

/-- Conditional-mean regularity of `subBernoulliEta` under `subBernoulliKernel` on `Set.univ` with
respect to `Measure.count`. -/
theorem isConditionalMeanRegular_subBernoulli :
    IsConditionalMeanRegular Measure.count subBernoulliKernel Set.univ subBernoulliEta := by
  have : CompactSpace SubIcc := isCompact_iff_compactSpace.mp isCompact_Icc
  refine IsConditionalMeanRegular.of_isCompact isCompact_univ MeasurableSet.univ (by simp)
    continuous_subBernoulliKernel_uncurry.continuousOn
    ⟨1 / 4, by norm_num, fun b _ θ ↦ (subBernoulliKernel_bounds b θ).1⟩
    continuous_of_discreteTopology (Set.Finite.isBounded (Set.finite_range _))
    fun θ ↦ (condResponseMean_subBernoulli θ).symm

private lemma mixingDensity_subBernoulli_eq (H : ProbabilityMeasure SubIcc) (b : Bool) :
    mixingDensity subBernoulliKernel H b =
      if b then ∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc)
      else 1 - ∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc) := by
  have hint : Integrable (fun θ : SubIcc ↦ θ.1) (H : Measure SubIcc) :=
    Integrable.of_bound (continuous_subtype_val.measurable.aestronglyMeasurable) 1
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [θ.2.1])]
        linarith [θ.2.2])
  cases b
  · rw [mixingDensity_apply]
    simp_rw [subBernoulliKernel_false]
    rw [integral_sub (integrable_const 1) hint, integral_const]
    simp
  · rw [mixingDensity_apply]
    simp_rw [subBernoulliKernel_true]
    rfl

private lemma integral_subIcc_mem_Icc (H : ProbabilityMeasure SubIcc) :
    (∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc)) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have hint : Integrable (fun θ : SubIcc ↦ θ.1) (H : Measure SubIcc) :=
    Integrable.of_bound (continuous_subtype_val.measurable.aestronglyMeasurable) 1
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [θ.2.1])]
        linarith [θ.2.2])
  constructor
  · have hle := integral_mono (integrable_const (1 / 4 : ℝ)) hint fun θ ↦ θ.2.1
    simpa using hle
  · have hle := integral_mono hint (integrable_const (3 / 4 : ℝ)) fun θ ↦ θ.2.2
    simpa using hle

private lemma mixtureLogLikelihood_subBernoulli_eq {ι : Type*} [Fintype ι] (y : ι → Bool)
    (H : ProbabilityMeasure SubIcc) :
    mixtureLogLikelihood subBernoulliKernel y H =
      (∑ j : ι, if y j then (1 : ℝ) else 0) *
          Real.log (∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc)) +
        ((Fintype.card ι : ℝ) - ∑ j : ι, if y j then (1 : ℝ) else 0) *
          Real.log (1 - ∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc)) := by
  set p := ∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc)
  rw [mixtureLogLikelihood_def]
  have hterm : ∀ j : ι, Real.log (mixingDensity subBernoulliKernel H (y j)) =
      (if y j then (1 : ℝ) else 0) * Real.log p +
        (1 - if y j then (1 : ℝ) else 0) * Real.log (1 - p) := fun j ↦ by
    rw [mixingDensity_subBernoulli_eq]
    cases y j <;> simp [p]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

private lemma bernoulli_kl_bound {n : ℕ} (hn : n ≠ 0) (k p : ℝ)
    (hk₀ : 0 ≤ k) (hkn : k ≤ (n : ℝ)) (hp : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    let m := (n : ℝ)⁻¹ * k
    let q : ℝ := Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) m
    k * Real.log p + ((n : ℝ) - k) * Real.log (1 - p) ≤
      k * Real.log q + ((n : ℝ) - k) * Real.log (1 - q) := by
  intro m q
  have hq : q ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := Subtype.coe_prop _
  have hp_pos : 0 < p := by linarith [hp.1]
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  have hq_pos : 0 < q := by linarith [hq.1]
  have h1q_pos : 0 < 1 - q := by linarith [hq.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlog₁ : Real.log p - Real.log q ≤ (p - q) / q := by
    rw [← Real.log_div hp_pos.ne' hq_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
    have h2 : p / q - 1 = (p - q) / q := by field_simp
    linarith
  have hlog₂ : Real.log (1 - p) - Real.log (1 - q) ≤ -(p - q) / (1 - q) := by
    rw [← Real.log_div h1p_pos.ne' h1q_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos h1p_pos h1q_pos)
    have h2 : (1 - p) / (1 - q) - 1 = -(p - q) / (1 - q) := by field_simp; ring
    linarith
  have hk_eq : k = (n : ℝ) * m := by
    dsimp [m]; field_simp
  have hdiff_le :
      (k * Real.log p + ((n : ℝ) - k) * Real.log (1 - p)) -
        (k * Real.log q + ((n : ℝ) - k) * Real.log (1 - q)) ≤
      (n : ℝ) * (p - q) * ((m - q) / (q * (1 - q))) := by
    have hlin :
        (k * Real.log p + ((n : ℝ) - k) * Real.log (1 - p)) -
          (k * Real.log q + ((n : ℝ) - k) * Real.log (1 - q)) =
        k * (Real.log p - Real.log q) +
          ((n : ℝ) - k) * (Real.log (1 - p) - Real.log (1 - q)) := by ring
    rw [hlin]
    have hstep := add_le_add
      (mul_le_mul_of_nonneg_left hlog₁ hk₀)
      (mul_le_mul_of_nonneg_left hlog₂ (sub_nonneg.mpr hkn))
    have halg : k * ((p - q) / q) + ((n : ℝ) - k) * (-(p - q) / (1 - q)) =
        (n : ℝ) * (p - q) * ((m - q) / (q * (1 - q))) := by
      rw [hk_eq]
      field_simp
      ring
    linarith
  have hprod_nonpos : (n : ℝ) * (p - q) * ((m - q) / (q * (1 - q))) ≤ 0 := by
    have hden_pos : 0 < q * (1 - q) := mul_pos hq_pos h1q_pos
    rcases lt_trichotomy m (1 / 4 : ℝ) with hm_lt | hm_eq | hm_gt
    · have hq_eq : q = 1 / 4 := by
        dsimp [q]; rw [Set.projIcc_of_le_left _ hm_lt.le]
      have h1 : 0 ≤ (n : ℝ) * (p - q) := mul_nonneg hn_pos.le (by linarith [hp.1, hq_eq])
      have h2 : (m - q) / (q * (1 - q)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    · have hq_eq : q = 1 / 4 := by
        dsimp [q]; rw [Set.projIcc_of_le_left _ hm_eq.le]
      simp [hm_eq, hq_eq]
    · by_cases hm_le : m ≤ 3 / 4
      · have hq_eq : q = m := by
          dsimp [q]; rw [Set.projIcc_of_mem _ ⟨hm_gt.le, hm_le⟩]
        simp [hq_eq]
      · push Not at hm_le
        have hq_eq : q = 3 / 4 := by
          dsimp [q]; rw [Set.projIcc_of_right_le _ hm_le.le]
        have h1 : (n : ℝ) * (p - q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hn_pos.le (by linarith [hp.2, hq_eq])
        have h2 : 0 ≤ (m - q) / (q * (1 - q)) := div_nonneg (by linarith) hden_pos.le
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
  linarith

/-- Any mixing probability measure `G` on `SubIcc` whose mean equals the `[1/4, 3/4]`-clamped
empirical sample proportion is a GMLE for the truncated Bernoulli kernel on `SubIcc`. -/
theorem isGMLE_subBernoulli_of_integral_eq_projIcc {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → Bool) {G : ProbabilityMeasure SubIcc}
    (hG : ∫ θ : SubIcc, θ.1 ∂(G : Measure SubIcc) =
      (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
        ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, if y j then (1 : ℝ) else 0) : ℝ)) :
    IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ) y G := by
  rw [truncatedDensity_subBernoulli_eq]
  have hpos_all : ∀ (H : ProbabilityMeasure SubIcc) (b : Bool),
      0 < mixingDensity subBernoulliKernel H b := fun H b ↦ by
    have hp := integral_subIcc_mem_Icc H
    rw [mixingDensity_subBernoulli_eq]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith [hp.1, hp.2]
  rw [isGMLE_iff_forall_mixtureLogLikelihood_le
    (fun j θ ↦ (by linarith [(subBernoulliKernel_bounds (y j) θ).1]))
    ⟨G, fun j ↦ hpos_all G (y j)⟩]
  refine ⟨fun j ↦ hpos_all G (y j), fun H _ ↦ ?_⟩
  rw [mixtureLogLikelihood_subBernoulli_eq y H, mixtureLogLikelihood_subBernoulli_eq y G, hG]
  set k : ℝ := ∑ j : ι, if y j then (1 : ℝ) else 0
  have hk₀ : 0 ≤ k := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
  have hkn : k ≤ (Fintype.card ι : ℝ) := by
    calc k ≤ ∑ _ : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = (Fintype.card ι : ℝ) := by simp
  exact bernoulli_kl_bound Fintype.card_ne_zero k
    (∫ θ : SubIcc, θ.1 ∂(H : Measure SubIcc)) hk₀ hkn (integral_subIcc_mem_Icc H)

private noncomputable def subIccQuarter : SubIcc := ⟨1 / 4, by norm_num, by norm_num⟩
private noncomputable def subIccHalf : SubIcc := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def subIccThreeQuarters : SubIcc := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Symmetric two-point mixing prior `(1/2) δ_{1/4} + (1/2) δ_{3/4}` on `SubIcc`. -/
noncomputable def subIccTwoPointPrior : ProbabilityMeasure SubIcc :=
  (diracProba subIccQuarter).convexComb (ENNReal.add_halves 1) (diracProba subIccThreeQuarters)

private lemma subIccTwoPointPrior_ne_dirac (θ : SubIcc) :
    subIccTwoPointPrior ≠ diracProba θ := by
  intro heq
  have hmeas := congr_arg (fun P : ProbabilityMeasure SubIcc ↦
    (P : Measure SubIcc) {subIccQuarter}) heq
  have hL : (subIccTwoPointPrior : Measure SubIcc) {subIccQuarter} = 1 / 2 := by
    have hq_ne : subIccThreeQuarters ≠ subIccQuarter := by
      intro h; have :=
        congr_arg Subtype.val h; norm_num [subIccThreeQuarters, subIccQuarter] at this
    rw [subIccTwoPointPrior, ProbabilityMeasure.toMeasure_convexComb]
    simp [hq_ne]
  rw [hL, diracProba_toMeasure_apply] at hmeas
  by_cases hθ : θ ∈ ({subIccQuarter} : Set SubIcc)
  · rw [Set.indicator_of_mem hθ] at hmeas
    norm_num at hmeas
  · rw [Set.indicator_of_notMem hθ] at hmeas
    norm_num at hmeas

private lemma mixtureMean_subIccTwoPointPrior :
    mixtureMean subBernoulliEta subIccTwoPointPrior = 1 / 2 := by
  have hint_q : Integrable subBernoulliEta (diracProba subIccQuarter : Measure SubIcc) :=
    integrable_dirac (by norm_num)
  have hint_t : Integrable subBernoulliEta (diracProba subIccThreeQuarters : Measure SubIcc) :=
    integrable_dirac (by norm_num)
  rw [subIccTwoPointPrior, mixtureMean_convexComb (ENNReal.add_halves 1) hint_q hint_t,
    mixtureMean_dirac, mixtureMean_dirac]
  have htoReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [htoReal]
  norm_num [subBernoulliEta, subIccQuarter, subIccThreeQuarters]

/-- Non-degenerate finite-support response-covering witness on `SubIcc = [1/4, 3/4]`: the sample
`y = ![false, true]` covers `Set.univ`, admits two distinct GMLEs `G₁ = δ_{1/2}` and
`G₂ = (1/2) δ_{1/4} + (1/2) δ_{3/4}`, and `mixtureMean_eq_of_isGMLE_truncated` yields
`mixtureMean subBernoulliEta G₁ = mixtureMean subBernoulliEta G₂`. -/
theorem witness_lemma2_truncated :
    ∃ (y : Fin 2 → Bool) (G₁ G₂ : ProbabilityMeasure SubIcc),
      IsConditionalMeanRegular Measure.count subBernoulliKernel Set.univ subBernoulliEta ∧
      Measurable subBernoulliKernel.uncurry ∧
      MeasurableSet (Set.univ : Set Bool) ∧
      (∀ j, y j ∈ (Set.univ : Set Bool)) ∧
      CoversResponseSet Set.univ y ∧
      IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ) y G₁ ∧
      IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ) y G₂ ∧
      G₁ ≠ G₂ ∧
      (∃ θ₁ θ₂ : SubIcc, θ₁ ≠ θ₂) ∧
      mixtureMean subBernoulliEta G₁ = mixtureMean subBernoulliEta G₂ := by
  let y : Fin 2 → Bool := fun i ↦ decide (1 ≤ i.1)
  have hcov : CoversResponseSet Set.univ y := by
    rw [coversResponseSet_iff]
    intro b _
    cases b
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  have hemp : (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j : Fin 2, (if y j then (1 : ℝ) else 0) = 1 / 2 := by
    rw [Fintype.card_fin, Fin.sum_univ_two]
    norm_num [y]
  have hproj : (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
      ((Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ j : Fin 2, if y j then (1 : ℝ) else 0) : ℝ) = 1 / 2 := by
    rw [hemp, Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  have hG₁ : IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ) y
      (diracProba subIccHalf) := by
    refine isGMLE_subBernoulli_of_integral_eq_projIcc y ?_
    rw [← mixtureMean_def, mixtureMean_dirac, hproj]
    rfl
  have hG₂ : IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ) y
      subIccTwoPointPrior := by
    refine isGMLE_subBernoulli_of_integral_eq_projIcc y ?_
    have hmean := mixtureMean_subIccTwoPointPrior
    rw [mixtureMean_def] at hmean
    exact hmean.trans hproj.symm
  have hne : diracProba subIccHalf ≠ subIccTwoPointPrior :=
    (subIccTwoPointPrior_ne_dirac subIccHalf).symm
  have hθ_ne : subIccQuarter ≠ subIccThreeQuarters := by
    intro h; have := congr_arg Subtype.val h; norm_num [subIccQuarter, subIccThreeQuarters] at this
  exact ⟨y, diracProba subIccHalf, subIccTwoPointPrior,
    isConditionalMeanRegular_subBernoulli, continuous_subBernoulliKernel_uncurry.measurable,
    MeasurableSet.univ, fun _ ↦ mem_univ _, hcov, hG₁, hG₂, hne,
    ⟨subIccQuarter, subIccThreeQuarters, hθ_ne⟩,
    mixtureMean_eq_of_isGMLE_truncated isConditionalMeanRegular_subBernoulli
      continuous_subBernoulliKernel_uncurry.measurable MeasurableSet.univ
      (fun _ ↦ mem_univ _) hcov hG₁ hG₂⟩

private noncomputable def bernoulliSampleMean (n : ℕ) (ω : ℕ → Bool) : SubIcc :=
  Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
    ((n : ℝ)⁻¹ * ∑ j : Fin n, if ω j then (1 : ℝ) else 0)

private noncomputable def bernoulliInterpolatingGMLE (n : ℕ) (ω : ℕ → Bool) :
    ProbabilityMeasure SubIcc := by
  classical
  exact if hn : n = 0 then subIccTwoPointPrior
  else
    let c := bernoulliSampleMean n ω
    if hc : c.1 ≤ 1 / 2 then
      let α : ℝ := 4 * (c.1 - 1 / 4)
      have hα₀ : 0 ≤ α := by dsimp [α]; linarith [c.2.1]
      have hα₁ : α ≤ 1 := by dsimp [α]; linarith
      have hsum : ENNReal.ofReal α + ENNReal.ofReal (1 - α) = 1 := by
        rw [← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁), add_sub_cancel, ENNReal.ofReal_one]
      subIccTwoPointPrior.convexComb hsum (diracProba subIccQuarter)
    else
      let β : ℝ := 4 * (3 / 4 - c.1)
      have hβ₀ : 0 ≤ β := by dsimp [β]; linarith [c.2.2]
      have hβ₁ : β ≤ 1 := by push Not at hc; dsimp [β]; linarith
      have hsum : ENNReal.ofReal β + ENNReal.ofReal (1 - β) = 1 := by
        rw [← ENNReal.ofReal_add hβ₀ (sub_nonneg.mpr hβ₁), add_sub_cancel, ENNReal.ofReal_one]
      subIccTwoPointPrior.convexComb hsum (diracProba subIccThreeQuarters)

private lemma isGMLE_bernoulliInterpolatingGMLE (n : ℕ) (ω : ℕ → Bool) :
    IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ)
      (fun j : Fin n ↦ ω j) (bernoulliInterpolatingGMLE n ω) := by
  classical
  by_cases hn : n = 0
  · subst hn
    exact isGMLE_of_isEmpty _ _ _
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    refine isGMLE_subBernoulli_of_integral_eq_projIcc (fun j : Fin n ↦ ω j) ?_
    rw [← mixtureMean_def, Fintype.card_fin]
    change mixtureMean subBernoulliEta (bernoulliInterpolatingGMLE n ω) =
      (bernoulliSampleMean n ω).1
    dsimp [bernoulliInterpolatingGMLE]
    split_ifs with hc
    · set c := bernoulliSampleMean n ω
      have hint_true : Integrable subBernoulliEta (subIccTwoPointPrior : Measure SubIcc) :=
        Integrable.of_bound (continuous_subtype_val.measurable.aestronglyMeasurable) 1
          (ae_of_all _ fun θ ↦ by
            rw [Real.norm_eq_abs, subBernoulliEta_apply, abs_of_nonneg (by linarith [θ.2.1])]
            linarith [θ.2.2])
      set α : ℝ := 4 * (c.1 - 1 / 4)
      have hα₀ : 0 ≤ α := by dsimp [α]; linarith [c.2.1]
      have hα₁ : α ≤ 1 := by dsimp [α]; linarith
      rw [mixtureMean_convexComb _ hint_true (integrable_dirac (by norm_num)),
        mixtureMean_subIccTwoPointPrior, mixtureMean_dirac,
        ENNReal.toReal_ofReal hα₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁)]
      dsimp [α, subBernoulliEta, subIccQuarter]
      ring
    · set c := bernoulliSampleMean n ω
      have hint_true : Integrable subBernoulliEta (subIccTwoPointPrior : Measure SubIcc) :=
        Integrable.of_bound (continuous_subtype_val.measurable.aestronglyMeasurable) 1
          (ae_of_all _ fun θ ↦ by
            rw [Real.norm_eq_abs, subBernoulliEta_apply, abs_of_nonneg (by linarith [θ.2.1])]
            linarith [θ.2.2])
      push Not at hc
      set β : ℝ := 4 * (3 / 4 - c.1)
      have hβ₀ : 0 ≤ β := by dsimp [β]; linarith [c.2.2]
      have hβ₁ : β ≤ 1 := by dsimp [β]; linarith
      rw [mixtureMean_convexComb _ hint_true (integrable_dirac (by norm_num)),
        mixtureMean_subIccTwoPointPrior, mixtureMean_dirac,
        ENNReal.toReal_ofReal hβ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ₁)]
      dsimp [β, subBernoulliEta, subIccThreeQuarters]
      ring

private lemma tendsto_bernoulliInterpolatingGMLE_of_tendsto_mean {ω : ℕ → Bool}
    (hc : Tendsto (fun n ↦ (bernoulliSampleMean n ω).1) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n ↦ bernoulliInterpolatingGMLE n ω) atTop (𝓝 subIccTwoPointPrior) := by
  classical
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  set I₀ := ∫ θ : SubIcc, φ θ ∂(subIccTwoPointPrior : Measure SubIcc)
  let B : ℝ := |I₀| + |φ subIccQuarter| + |φ subIccThreeQuarters| + 1
  have hB_pos : 0 < B := by positivity
  have hint_φ : Integrable φ (subIccTwoPointPrior : Measure SubIcc) :=
    φ.integrable (subIccTwoPointPrior : Measure SubIcc)
  have hbound : ∀ n ≥ 1,
      |∫ θ : SubIcc, φ θ ∂(bernoulliInterpolatingGMLE n ω : Measure SubIcc) - I₀| ≤
        4 * |(bernoulliSampleMean n ω).1 - 1 / 2| * B := fun n hn1 ↦ by
    have hn : n ≠ 0 := by omega
    dsimp [bernoulliInterpolatingGMLE]
    rw [ite_eq_right fun h ↦ absurd h hn]
    split_ifs with hle
    · set c := bernoulliSampleMean n ω
      set α : ℝ := 4 * (c.1 - 1 / 4)
      have hα₀ : 0 ≤ α := by dsimp [α]; linarith [c.2.1]
      have hα₁ : α ≤ 1 := by dsimp [α]; linarith
      have hdir_q : ∫ θ : SubIcc, φ θ ∂(diracProba subIccQuarter : Measure SubIcc) =
          φ subIccQuarter := integral_dirac φ subIccQuarter
      rw [ProbabilityMeasure.toMeasure_convexComb,
        integral_add_measure (hint_φ.smul_measure ENNReal.ofReal_ne_top)
          ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, hdir_q,
        ENNReal.toReal_ofReal hα₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁),
        smul_eq_mul, smul_eq_mul]
      have hdiff : α * I₀ + (1 - α) * φ subIccQuarter - I₀ =
          4 * (1 / 2 - c.1) * (φ subIccQuarter - I₀) := by dsimp [α]; ring
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_sub_comm]
      have hφ_le : |φ subIccQuarter - I₀| ≤ B := by
        calc |φ subIccQuarter - I₀| ≤ |φ subIccQuarter| + |I₀| := abs_sub _ _
          _ ≤ B := by dsimp [B]; linarith [abs_nonneg (φ subIccThreeQuarters)]
      exact mul_le_mul_of_nonneg_left hφ_le (by positivity)
    · set c := bernoulliSampleMean n ω
      push Not at hle
      set β : ℝ := 4 * (3 / 4 - c.1)
      have hβ₀ : 0 ≤ β := by dsimp [β]; linarith [c.2.2]
      have hβ₁ : β ≤ 1 := by dsimp [β]; linarith
      have hdir_tq : ∫ θ : SubIcc, φ θ ∂(diracProba subIccThreeQuarters : Measure SubIcc) =
          φ subIccThreeQuarters := integral_dirac φ subIccThreeQuarters
      rw [ProbabilityMeasure.toMeasure_convexComb,
        integral_add_measure (hint_φ.smul_measure ENNReal.ofReal_ne_top)
          ((φ.integrable _).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, hdir_tq,
        ENNReal.toReal_ofReal hβ₀, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ₁),
        smul_eq_mul, smul_eq_mul]
      have hdiff : β * I₀ + (1 - β) * φ subIccThreeQuarters - I₀ =
          4 * (c.1 - 1 / 2) * (φ subIccThreeQuarters - I₀) := by dsimp [β]; ring
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have hφ_le : |φ subIccThreeQuarters - I₀| ≤ B := by
        calc |φ subIccThreeQuarters - I₀| ≤ |φ subIccThreeQuarters| + |I₀| := abs_sub _ _
          _ ≤ B := by dsimp [B]; linarith [abs_nonneg (φ subIccQuarter)]
      exact mul_le_mul_of_nonneg_left hφ_le (by positivity)
  rw [Metric.tendsto_atTop] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / (4 * B)) (by positivity)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hlt := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq] at hlt
  calc |∫ θ : SubIcc, φ θ ∂(bernoulliInterpolatingGMLE n ω : Measure SubIcc) - I₀|
      ≤ 4 * |(bernoulliSampleMean n ω).1 - 1 / 2| * B := hbound n ((le_max_right N 1).trans hn)
    _ < 4 * (ε / (4 * B)) * B := by gcongr
    _ = ε := by field_simp

/-- Non-degenerate asymptotic uniqueness and strong consistency witness on `SubIcc = [1/4, 3/4]`:
exhibits a non-Dirac prior `G = (1/2) δ_{1/4} + (1/2) δ_{3/4}` and two distinct truncated GMLE
sequences `G₀(n), G₁(n)` with `G₀(n) ⇒ G` weakly a.s. (establishing
`ExistsWeaklyConsistentTruncatedGMLE`) and `G₁(n) = δ_{c_n} ⇒ δ_{1/2} ≠ G` weakly a.s., invoking
`ae_tendsto_mixtureMean_sub_of_finite` and
`ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE`. -/
theorem witness_theorems_1_2_3_truncated :
    ∃ (G : ProbabilityMeasure SubIcc) (G₀ G₁ : ℕ → (ℕ → Bool) → ProbabilityMeasure SubIcc),
      let P := Measure.infinitePi fun _ : ℕ ↦
        truncatedMixtureMeasure Measure.count subBernoulliKernel Set.univ G
      let Y_obs : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
      IsProbabilityMeasure P ∧
      IsConditionalMeanRegular Measure.count subBernoulliKernel Set.univ subBernoulliEta ∧
      Measurable subBernoulliKernel.uncurry ∧
      MeasurableSet (Set.univ : Set Bool) ∧
      (Set.univ : Set Bool).Finite ∧
      iIndepFun Y_obs P ∧
      (∀ i, HasLaw (Y_obs i)
        (truncatedMixtureMeasure Measure.count subBernoulliKernel Set.univ G) P) ∧
      (∀ θ : SubIcc, G ≠ diracProba θ) ∧
      (∀ᵐ ω ∂P, ∀ n,
        IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ)
          (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
      (∀ᵐ ω ∂P, ∀ n,
        IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ)
          (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G)) ∧
      (∀ᵐ ω ∂P, ∃ G_lim : ProbabilityMeasure SubIcc,
        G_lim ≠ G ∧ Tendsto (fun n ↦ G₁ n ω) atTop (𝓝 G_lim)) ∧
      ExistsWeaklyConsistentTruncatedGMLE P Measure.count subBernoulliKernel Set.univ Y_obs G ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦
        mixtureMean subBernoulliEta (G₀ n ω) - mixtureMean subBernoulliEta (G₁ n ω))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean subBernoulliEta (G₁ n ω))
        atTop (𝓝 (mixtureMean subBernoulliEta G))) := by
  let Q := truncatedMixtureMeasure Measure.count subBernoulliKernel Set.univ subIccTwoPointPrior
  let P := Measure.infinitePi fun _ : ℕ ↦ Q
  let Y_obs : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  let G₀ := bernoulliInterpolatingGMLE
  let G₁ : ℕ → (ℕ → Bool) → ProbabilityMeasure SubIcc :=
    fun n ω ↦ if n = 0 then diracProba subIccHalf else diracProba (bernoulliSampleMean n ω)
  have hCond := isConditionalMeanRegular_subBernoulli
  have hf := continuous_subBernoulliKernel_uncurry.measurable
  have hμA : 0 < Measure.count (Set.univ : Set Bool) :=
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = Measure.count ({true} : Set Bool) := by
          rw [Measure.count_singleton' (measurableSet_singleton true)]
      _ ≤ Measure.count Set.univ := measure_mono (subset_univ _)
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_truncatedMixtureMeasure hCond hf MeasurableSet.univ hμA _
  have hindep : iIndepFun Y_obs P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i, HasLaw (Y_obs i) Q P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hG₁_gmle : ∀ (ω : ℕ → Bool) (n : ℕ),
      IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ)
        (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω) := fun ω n ↦ by
    dsimp [G₁]
    split_ifs with hn
    · subst hn; exact isGMLE_of_isEmpty _ _ _
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      refine isGMLE_subBernoulli_of_integral_eq_projIcc (fun j : Fin n ↦ ω j) ?_
      rw [← mixtureMean_def, mixtureMean_dirac, Fintype.card_fin]
      rfl
  have hQ_mean : ∫ b : Bool, bernoulliIndicatorScore b ∂Q = 1 / 2 := by
    have hint_Q : Integrable bernoulliIndicatorScore Q := Integrable.of_finite
    rw [integral_fintype hint_Q]
    dsimp [Q]
    rw [truncatedMixtureMeasure_def]
    simp only [Finset.sum_pair (by decide : true ≠ false), bernoulliIndicatorScore, ↓reduceIte,
      Bool.false_eq_true, mul_one, mul_zero, add_zero]
    rw [Measure.real_def, withDensity_apply _ (measurableSet_singleton true),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      Measure.count_singleton' (measurableSet_singleton true), one_smul,
      ENNReal.toReal_ofReal (truncatedMixtureDensity_nonneg _ (fun z _ θ ↦
        by linarith [(subBernoulliKernel_bounds z θ).1]) true),
      truncatedMixtureDensity_def]
    simp_rw [truncatedDensity_subBernoulli_eq]
    rw [mixingDensity_subBernoulli_eq, ← mixtureMean_def]
    simp only [↓reduceIte]
    rw [show (Subtype.val : SubIcc → ℝ) = subBernoulliEta from
      funext fun θ ↦ (subBernoulliEta_apply θ).symm]
    exact mixtureMean_subIccTwoPointPrior
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi Q
    (f := bernoulliIndicatorScore) Integrable.of_finite
  have hae_mean : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (bernoulliSampleMean n ω).1) atTop (𝓝 (1 / 2)) := by
    filter_upwards [hslln] with ω hω
    rw [hQ_mean] at hω
    have hsum_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, if ω j then (1 : ℝ) else 0) =
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, bernoulliIndicatorScore (ω i)) := by
      ext n
      rw [smul_eq_mul, Fin.sum_univ_eq_sum_range (fun i ↦ if ω i then (1 : ℝ) else 0)]
      rfl
    have hproj_tendsto : Tendsto (fun n ↦ (bernoulliSampleMean n ω).1) atTop
        (𝓝 ((Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) (1 / 2) : SubIcc).1)) := by
      refine (continuous_subtype_val.comp continuous_projIcc).continuousAt.tendsto.comp ?_
      rw [hsum_eq]
      exact hω
    rwa [Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩] at hproj_tendsto
  have hae_G₀ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 subIccTwoPointPrior) := by
    filter_upwards [hae_mean] with ω hω
    exact tendsto_bernoulliInterpolatingGMLE_of_tendsto_mean hω
  have hae_G₁_lim : ∀ᵐ ω ∂P, ∃ G_lim : ProbabilityMeasure SubIcc,
      G_lim ≠ subIccTwoPointPrior ∧ Tendsto (fun n ↦ G₁ n ω) atTop (𝓝 G_lim) := by
    filter_upwards [hae_mean] with ω hω
    refine ⟨diracProba subIccHalf, (subIccTwoPointPrior_ne_dirac subIccHalf).symm, ?_⟩
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hdir_half : ∫ θ : SubIcc, φ θ ∂(diracProba subIccHalf : Measure SubIcc) = φ subIccHalf :=
      integral_dirac φ subIccHalf
    rw [hdir_half]
    have hcont_φ : Continuous fun x : ℝ ↦
        φ (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) x) :=
      φ.continuous.comp continuous_projIcc
    have ht : Tendsto (fun n : ℕ ↦
        φ (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
          ((n : ℝ)⁻¹ * ∑ j : Fin n, if ω j then (1 : ℝ) else 0))) atTop
        (𝓝 (φ subIccHalf)) := by
      have h1 : Tendsto (fun n : ℕ ↦
          φ (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) (bernoulliSampleMean n ω).1))
          atTop (𝓝 (φ (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) (1 / 2)))) :=
        hcont_φ.continuousAt.tendsto.comp hω
      have h2 : (fun n : ℕ ↦
          φ (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) (bernoulliSampleMean n ω).1)) =
          (fun n : ℕ ↦ φ (bernoulliSampleMean n ω)) := by
        ext n
        congr 1
        exact Set.projIcc_of_mem _ (bernoulliSampleMean n ω).2
      rw [h2, Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩] at h1
      exact h1
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    dsimp [G₁]
    rw [ite_eq_right fun h ↦ absurd h hn0]
    exact (integral_dirac φ (bernoulliSampleMean n ω)).symm
  have hAs2 : ExistsWeaklyConsistentTruncatedGMLE P Measure.count subBernoulliKernel Set.univ
      Y_obs subIccTwoPointPrior := by
    rw [existsWeaklyConsistentTruncatedGMLE_iff]
    refine ⟨G₀, ?_⟩
    filter_upwards [hae_G₀] with ω hω
    exact ⟨fun n ↦ isGMLE_bernoulliInterpolatingGMLE n ω, hω⟩
  exact ⟨subIccTwoPointPrior, G₀, G₁,
    inferInstance, hCond, hf, MeasurableSet.univ, Set.finite_univ,
    hindep, hlaw, subIccTwoPointPrior_ne_dirac,
    ae_of_all _ fun ω n ↦ isGMLE_bernoulliInterpolatingGMLE n ω,
    ae_of_all _ hG₁_gmle,
    hae_G₀, hae_G₁_lim, hAs2,
    ae_tendsto_mixtureMean_sub_of_finite hCond hf MeasurableSet.univ Set.finite_univ hindep hlaw
      (ae_of_all _ fun ω n ↦ isGMLE_bernoulliInterpolatingGMLE n ω) (ae_of_all _ hG₁_gmle),
    ae_tendsto_mixtureMean_of_existsWeaklyConsistentTruncatedGMLE hCond hf MeasurableSet.univ
      hindep hlaw hAs2 (ae_of_all _ hG₁_gmle)⟩

end BernoulliSubIccWitness

/-! ### 2. Continuous uncountable response-space witness (`Y = ℝ`, `A = [0, 1]`) -/

section ContinuousRealWitness

/-- Compact parameter interval `[-1/2, 1/2]` for the linear-tilt density family on `[0, 1]`. -/
abbrev ContLinearParam : Type :=
  ↥(Set.Icc (-1 / 2 : ℝ) (1 / 2))

/-- Linear-tilt density `1_[0,1](y) * (1 + θ (2 y - 1))` on `ℝ × [-1/2, 1/2]`. -/
noncomputable def contLinearKernel (y : ℝ) (θ : ContLinearParam) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ 1 + θ.1 * (2 * y - 1)) y

/-- Unfolding lemma for `contLinearKernel`. -/
lemma contLinearKernel_def (y : ℝ) (θ : ContLinearParam) :
    contLinearKernel y θ =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ 1 + θ.1 * (2 * y - 1)) y := by rfl

@[simp, grind =]
lemma contLinearKernel_apply (y : ℝ) (θ : ContLinearParam) :
    contLinearKernel y θ =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ 1 + θ.1 * (2 * y - 1)) y := by rfl

/-- Evaluation of `contLinearKernel` on `Set.Icc 0 1`. -/
lemma contLinearKernel_of_mem {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (θ : ContLinearParam) :
    contLinearKernel y θ = 1 + θ.1 * (2 * y - 1) := by
  simp [contLinearKernel, hy]

private lemma contLinearKernel_lower_bound {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (θ : ContLinearParam) : 1 / 2 ≤ contLinearKernel y θ := by
  have hθ₁ := θ.2.1
  have hθ₂ := θ.2.2
  have hy₁ := hy.1
  have hy₂ := hy.2
  have hmul : -(1 / 2 : ℝ) ≤ θ.1 * (2 * y - 1) := by
    nlinarith
  rw [contLinearKernel_of_mem hy]
  linarith

private lemma contLinearKernel_nonneg (y : ℝ) (θ : ContLinearParam) :
    0 ≤ contLinearKernel y θ := by
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · linarith [contLinearKernel_lower_bound hy θ]
  · simp [contLinearKernel, hy]

private lemma responseProb_contLinear (θ : ContLinearParam) :
    responseProb volume contLinearKernel (Set.Icc (0 : ℝ) 1) θ = 1 := by
  rw [responseProb_def,
    setIntegral_congr_fun measurableSet_Icc (fun y hy ↦ contLinearKernel_of_mem hy θ),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t + θ.1 * (t * t - t)) (1 + θ.1 * (2 * x - 1)) x := fun x _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hd := (hasDerivAt_id x).add ((hsq.sub (hasDerivAt_id x)).const_mul θ.1)
    refine hd.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x ↦ 1 + θ.1 * (2 * x - 1)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma integral_contLinearKernel (θ : ContLinearParam) :
    ∫ y, contLinearKernel y θ = 1 := by
  have heq : (fun y ↦ contLinearKernel y θ) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun y ↦ 1 + θ.1 * (2 * y - 1)) := rfl
  rw [heq, integral_indicator measurableSet_Icc]
  have hprob := responseProb_contLinear θ
  rw [responseProb_def,
    setIntegral_congr_fun measurableSet_Icc (fun y hy ↦ contLinearKernel_of_mem hy θ)] at hprob
  exact hprob

private noncomputable def contLinearScore (y : ℝ) : ℝ :=
  6 * ((Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) - 1 / 2)

private lemma continuous_contLinearScore : Continuous contLinearScore := by
  unfold contLinearScore
  fun_prop

private lemma isBounded_range_contLinearScore :
    Bornology.IsBounded (Set.range contLinearScore) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨3, ?_⟩
  rintro _ ⟨y, rfl⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, contLinearScore]
  have hp := (Set.projIcc (0 : ℝ) 1 zero_le_one y).2
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  have habs : |(Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2]
  linarith

private lemma condResponseMean_contLinear (θ : ContLinearParam) :
    condResponseMean volume contLinearKernel (Set.Icc (0 : ℝ) 1) contLinearScore θ = θ.1 := by
  rw [condResponseMean_eq_div measurableSet_Icc, responseProb_contLinear, div_one,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : Set.EqOn
      (fun y ↦ contLinearScore y * contLinearKernel y θ)
      (fun y ↦ 6 * (y - 1 / 2) * (1 + θ.1 * (2 * y - 1))) (Set.uIcc 0 1) := fun y hy ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hy
    dsimp only
    rw [contLinearKernel_of_mem hy]
    dsimp [contLinearScore]
    rw [Set.projIcc_of_mem _ hy]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 3 * (t * t - t) + θ.1 * (4 * (t * (t * t)) - 6 * (t * t) + 3 * t))
        (6 * (x - 1 / 2) * (1 + θ.1 * (2 * x - 1))) x := fun x _ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hcub : HasDerivAt (fun t : ℝ ↦ t * (t * t)) (1 * (x * x) + x * (1 * x + x * 1)) x :=
      (hasDerivAt_id x).mul hsq
    have hd1 : HasDerivAt (fun t : ℝ ↦ 3 * (t * t - t)) (3 * ((1 * x + x * 1) - 1)) x :=
      (hsq.sub (hasDerivAt_id x)).const_mul (3 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ θ.1 * (4 * (t * (t * t)) - 6 * (t * t) + 3 * t))
        (θ.1 * (4 * (1 * (x * x) + x * (1 * x + x * 1)) - 6 * (1 * x + x * 1) + 3 * 1)) x :=
      (((hcub.const_mul (4 : ℝ)).sub (hsq.const_mul (6 : ℝ))).add
        ((hasDerivAt_id x).const_mul (3 : ℝ))).const_mul θ.1
    refine (hd1.add hd2).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

private lemma continuousOn_contLinearKernel_uncurry :
    ContinuousOn contLinearKernel.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hcont : Continuous fun p : ℝ × ContLinearParam ↦ 1 + p.2.1 * (2 * p.1 - 1) := by fun_prop
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  exact contLinearKernel_of_mem hp.1 p.2

private lemma measurable_contLinearKernel_uncurry :
    Measurable contLinearKernel.uncurry := by
  have heq : contLinearKernel.uncurry =
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ContLinearParam)).indicator
        (fun p : ℝ × ContLinearParam ↦ 1 + p.2.1 * (2 * p.1 - 1)) := by
    ext ⟨y, θ⟩
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · simp [contLinearKernel, hy]
    · simp [contLinearKernel, hy]
  rw [heq]
  have hcont : Continuous fun p : ℝ × ContLinearParam ↦ 1 + p.2.1 * (2 * p.1 - 1) := by fun_prop
  exact hcont.measurable.indicator (measurableSet_Icc.prod MeasurableSet.univ)

/-- Conditional-mean regularity of `θ ↦ θ.1` for `contLinearKernel` on `Set.Icc (0 : ℝ) 1` with
respect to Lebesgue measure `volume`. -/
theorem isConditionalMeanRegular_contLinear :
    IsConditionalMeanRegular volume contLinearKernel (Set.Icc (0 : ℝ) 1)
      (fun θ : ContLinearParam ↦ θ.1) := by
  have : CompactSpace ContLinearParam := isCompact_iff_compactSpace.mp isCompact_Icc
  refine IsConditionalMeanRegular.of_isCompact isCompact_Icc measurableSet_Icc
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    continuousOn_contLinearKernel_uncurry
    ⟨1 / 2, by norm_num, fun y hy θ ↦ contLinearKernel_lower_bound hy θ⟩
    continuous_contLinearScore isBounded_range_contLinearScore
    fun θ ↦ (condResponseMean_contLinear θ).symm

/-- Non-degenerate continuous-response witness on `Y = ℝ`, `A = [0, 1]` (uncountable),
`μ = volume`, and `Θ = [-1/2, 1/2]` with non-Dirac mixing law `G = (1/2) δ_{-1/4} + (1/2) δ_{1/4}`:
verifies every hypothesis of `ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt` and
establishes uniform-over-all-GMLEs oscillation vanishing almost surely. -/
theorem witness_theorem2_continuous_real :
    ∃ (G : ProbabilityMeasure ContLinearParam),
      let P := Measure.infinitePi fun _ : ℕ ↦
        truncatedMixtureMeasure volume contLinearKernel (Set.Icc (0 : ℝ) 1) G
      let Y_obs : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
      IsProbabilityMeasure P ∧
      (∀ y θ, 0 ≤ contLinearKernel y θ) ∧
      (∀ θ : ContLinearParam, ∫ y, contLinearKernel y θ = 1) ∧
      ¬ (Set.Icc (0 : ℝ) 1).Countable ∧
      (∃ θ₁ θ₂ : ContLinearParam, θ₁ ≠ θ₂) ∧
      (∀ θ : ContLinearParam, G ≠ diracProba θ) ∧
      IsConditionalMeanRegular volume contLinearKernel (Set.Icc (0 : ℝ) 1)
        (fun θ : ContLinearParam ↦ θ.1) ∧
      Measurable contLinearKernel.uncurry ∧
      MeasurableSet (Set.Icc (0 : ℝ) 1) ∧
      iIndepFun Y_obs P ∧
      (∀ i, HasLaw (Y_obs i)
        (truncatedMixtureMeasure volume contLinearKernel (Set.Icc (0 : ℝ) 1) G) P) ∧
      (∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ G₁ G₂ : ProbabilityMeasure ContLinearParam,
        IsGMLE (truncatedDensity volume contLinearKernel (Set.Icc (0 : ℝ) 1))
          (fun j : Fin n ↦ Y_obs j ω) G₁ →
        IsGMLE (truncatedDensity volume contLinearKernel (Set.Icc (0 : ℝ) 1))
          (fun j : Fin n ↦ Y_obs j ω) G₂ →
        |mixtureMean (fun θ : ContLinearParam ↦ θ.1) G₁ -
          mixtureMean (fun θ : ContLinearParam ↦ θ.1) G₂| < ε) := by
  let θL : ContLinearParam := ⟨-1 / 4, by norm_num, by norm_num⟩
  let θR : ContLinearParam := ⟨1 / 4, by norm_num, by norm_num⟩
  let G : ProbabilityMeasure ContLinearParam :=
    (diracProba θL).convexComb (ENNReal.add_halves 1) (diracProba θR)
  let Q := truncatedMixtureMeasure volume contLinearKernel (Set.Icc (0 : ℝ) 1) G
  let P := Measure.infinitePi fun _ : ℕ ↦ Q
  let Y_obs : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hCond := isConditionalMeanRegular_contLinear
  have hf : Measurable contLinearKernel.uncurry := measurable_contLinearKernel_uncurry
  have hμA : 0 < volume (Set.Icc (0 : ℝ) 1) := by
    rw [Real.volume_Icc]; norm_num
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_truncatedMixtureMeasure hCond hf measurableSet_Icc hμA G
  have hθ_ne : θL ≠ θR := by
    intro h; have := congr_arg Subtype.val h; norm_num [θL, θR] at this
  have hG_not_dirac : ∀ θ : ContLinearParam, G ≠ diracProba θ := fun θ heq ↦ by
    have hmeas := congr_arg (fun M : ProbabilityMeasure ContLinearParam ↦
      (M : Measure ContLinearParam) {θL}) heq
    have hL : (G : Measure ContLinearParam) {θL} = 1 / 2 := by
      dsimp [G]
      rw [ProbabilityMeasure.toMeasure_convexComb]
      simp [hθ_ne.symm]
    rw [hL, diracProba_toMeasure_apply] at hmeas
    by_cases hθ : θ ∈ ({θL} : Set ContLinearParam)
    · rw [Set.indicator_of_mem hθ] at hmeas; norm_num at hmeas
    · rw [Set.indicator_of_notMem hθ] at hmeas; norm_num at hmeas
  have hindep : iIndepFun Y_obs P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i, HasLaw (Y_obs i) Q P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hunc : ¬ (Set.Icc (0 : ℝ) 1).Countable :=
    fun hc ↦ hμA.ne' (hc.measure_zero volume)
  exact ⟨G, inferInstance, contLinearKernel_nonneg, integral_contLinearKernel, hunc,
    ⟨θL, θR, hθ_ne⟩, hG_not_dirac, hCond, hf, measurableSet_Icc, hindep, hlaw,
    ae_forall_pos_exists_forall_isGMLE_abs_mixtureMean_sub_lt hCond hf measurableSet_Icc
      hindep hlaw⟩

end ContinuousRealWitness

/-! ### 3. Section 3.1 nontrivial-censoring responder-subsample witness (`κ = 1`) -/

section CensoredBinomStratumWitness

private def binomStratumProj₂ (θ : BinomStratumParam (1 / 4)) : SubIcc :=
  ⟨θ.1.2, ⟨θ.2.2.1, by linarith [θ.2.2.2]⟩⟩

private lemma measurable_binomStratumProj₂ : Measurable binomStratumProj₂ := by
  have hcont : Continuous binomStratumProj₂ := by
    unfold binomStratumProj₂; fun_prop
  exact hcont.measurable

private lemma truncatedDensity_binomStratum_one {y : ℕ × ℕ}
    (hy : y ∈ binomStratumResponseSet 1) (θ : BinomStratumParam (1 / 4)) :
    truncatedDensity Measure.count
      (fun z (ϑ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 z ϑ.1)
      (binomStratumResponseSet 1) y θ =
    subBernoulliKernel (decide (y.1 = 1)) (binomStratumProj₂ θ) := by
  have hresp : responseProb Measure.count
      (fun z (ϑ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 z ϑ.1)
      (binomStratumResponseSet 1) θ = 1 - (1 - θ.1.1) ^ 1 := by
    simpa only [responseProb_def] using responseProb_binomStratumPMF 1 θ.1.1 θ.1.2
  rw [truncatedDensity_of_mem hy, hresp]
  have hπ_pos : 0 < θ.1.1 := by linarith [θ.2.1.1]
  have h1 : 1 - (1 - θ.1.1) ^ 1 = θ.1.1 := by ring
  rw [h1]
  rw [mem_binomStratumResponseSet] at hy
  rcases hy with ⟨hy2_ge, hy2_le, hy1_le⟩
  have hy2 : y.2 = 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hy2 ▸ hy1_le) with hy1 | hy1
  · have hy_eq : y = (0, 1) := Prod.ext hy1 hy2
    rw [hy_eq, binomStratumPMF_of_le (by norm_num) (by norm_num)]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_one, tsub_self, tsub_zero, pow_zero,
      mul_one, Nat.choose_zero_right]
    dsimp [binomStratumProj₂, subBernoulliKernel]
    field_simp
  · have hy_eq : y = (1, 1) := Prod.ext hy1 hy2
    rw [hy_eq, binomStratumPMF_of_le (by norm_num) (by norm_num)]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_one, tsub_self, pow_zero, mul_one]
    dsimp [binomStratumProj₂, subBernoulliKernel]
    field_simp

private lemma isGMLE_binomStratum_one_of_proj₂ {κ : Type*} [Fintype κ] (hκ : Nonempty κ)
    {z : κ → ℕ × ℕ} (hz : ∀ j, z j ∈ binomStratumResponseSet 1)
    {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4)) :
    let p₀ : SubIcc := Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
      ((Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, if (z j).1 = 1 then (1 : ℝ) else 0)
    IsGMLE (truncatedDensity Measure.count
        (fun y (θ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 y θ.1)
        (binomStratumResponseSet 1)) z
      (diracProba ⟨(π₀, p₀.1), hπ₀, ⟨p₀.2.1, by linarith [p₀.2.2]⟩⟩) := by
  intro p₀
  let f := fun y (θ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 y θ.1
  let A := binomStratumResponseSet 1
  let yBool : κ → Bool := fun j ↦ decide ((z j).1 = 1)
  have hp₀_gmle : IsGMLE (truncatedDensity Measure.count subBernoulliKernel Set.univ)
      yBool (diracProba p₀) := by
    refine isGMLE_subBernoulli_of_integral_eq_projIcc yBool ?_
    rw [← mixtureMean_def, mixtureMean_dirac]
    dsimp [p₀, yBool]
    simp only [decide_eq_true_eq]
  rw [truncatedDensity_subBernoulli_eq, isGMLE_iff] at hp₀_gmle
  rw [isGMLE_iff]
  intro H
  have hmix_H : ∀ j : κ,
      mixingDensity (truncatedDensity Measure.count f A) H (z j) =
        mixingDensity subBernoulliKernel (H.map binomStratumProj₂) (yBool j) :=
    fun j ↦ by
      rw [mixingDensity_apply, mixingDensity_apply, ProbabilityMeasure.toMeasure_map,
        integral_map measurable_binomStratumProj₂.aemeasurable
          (show Continuous (subBernoulliKernel (yBool j)) from
            continuous_subBernoulliKernel_uncurry.comp
              (continuous_const.prodMk continuous_id)).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      exact truncatedDensity_binomStratum_one (hz j) θ
  have hmix_dirac : ∀ j : κ,
      mixingDensity (truncatedDensity Measure.count f A)
        (diracProba ⟨(π₀, p₀.1), hπ₀, ⟨p₀.2.1, by linarith [p₀.2.2]⟩⟩) (z j) =
      mixingDensity subBernoulliKernel (diracProba p₀) (yBool j) := fun j ↦ by
    rw [mixingDensity_dirac, mixingDensity_dirac, truncatedDensity_binomStratum_one (hz j)]
    rfl
  rw [mixtureLikelihood_def, mixtureLikelihood_def]
  have hprod_H :
      ∏ i : κ, mixingDensity (truncatedDensity Measure.count f A) H (z i) =
      ∏ i : κ, mixingDensity subBernoulliKernel (H.map binomStratumProj₂) (yBool i) :=
    Finset.prod_congr rfl fun j _ ↦ hmix_H j
  have hprod :
      ∏ i : κ, mixingDensity (truncatedDensity Measure.count f A)
        (diracProba ⟨(π₀, p₀.1), hπ₀, ⟨p₀.2.1, by linarith [p₀.2.2]⟩⟩) (z i) =
      ∏ i : κ, mixingDensity subBernoulliKernel (diracProba p₀) (yBool i) :=
    Finset.prod_congr rfl fun j _ ↦ hmix_dirac j
  change (∏ i : κ, mixingDensity (truncatedDensity Measure.count f A) H (z i)) ≤
    ∏ i : κ, mixingDensity (truncatedDensity Measure.count f A)
      (diracProba ⟨(π₀, p₀.1), hπ₀, ⟨p₀.2.1, by linarith [p₀.2.2]⟩⟩) (z i)
  rw [hprod_H, hprod]
  simpa only [mixtureLikelihood_def] using hp₀_gmle (H.map binomStratumProj₂)

private noncomputable def stratumHalfPrior : ProbabilityMeasure (BinomStratumParam (1 / 4)) :=
  diracProba ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

private noncomputable def stratumResponderPHat (n : ℕ) (ω : ℕ → ℕ × ℕ) : SubIcc := by
  classical
  let respCount : ℝ := ∑ i ∈ Finset.range n,
    if ω i ∈ binomStratumResponseSet 1 then (1 : ℝ) else 0
  let oneCount : ℝ := ∑ i ∈ Finset.range n, if ω i = (1, 1) then (1 : ℝ) else 0
  exact if respCount = 0 then subIccHalf
  else Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) (oneCount / respCount)

private noncomputable def stratumResponderGMLE
    (π₀ : ℝ) (hπ₀ : π₀ ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4))
    (n : ℕ) (ω : ℕ → ℕ × ℕ) : ProbabilityMeasure (BinomStratumParam (1 / 4)) :=
  diracProba ⟨(π₀, (stratumResponderPHat n ω).1), hπ₀,
    ⟨(stratumResponderPHat n ω).2.1, by linarith [(stratumResponderPHat n ω).2.2]⟩⟩

private lemma isResponderTruncatedGMLE_stratumResponderGMLE
    {π₀ : ℝ} (hπ₀ : π₀ ∈ Set.Icc (1 / 4 : ℝ) (1 - 1 / 4)) (n : ℕ) (ω : ℕ → ℕ × ℕ) :
    IsResponderTruncatedGMLE Measure.count
      (fun y (θ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 y θ.1)
      (binomStratumResponseSet 1) (fun j : Fin n ↦ ω j)
      (stratumResponderGMLE π₀ hπ₀ n ω) := by
  classical
  rw [isResponderTruncatedGMLE_def]
  by_cases hemp : Nonempty {j : Fin n // ω j ∈ binomStratumResponseSet 1}
  · have hcard_pos : 0 < Fintype.card {j : Fin n // ω j ∈ binomStratumResponseSet 1} :=
      Fintype.card_pos
    have hresp_eq :
        (∑ i ∈ Finset.range n, if ω i ∈ binomStratumResponseSet 1 then (1 : ℝ) else 0) =
          (Fintype.card {j : Fin n // ω j ∈ binomStratumResponseSet 1} : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range, Fintype.card_subtype]
      simp [Finset.sum_boole]
    have hone_eq :
        (∑ i ∈ Finset.range n, if ω i = (1, 1) then (1 : ℝ) else 0) =
          (∑ j : {j : Fin n // ω j ∈ binomStratumResponseSet 1},
            if (ω j.1).1 = 1 then (1 : ℝ) else 0) := by
      rw [← Fin.sum_univ_eq_sum_range,
        ← Finset.sum_subtype (Finset.univ.filter fun j : Fin n ↦ ω j ∈ binomStratumResponseSet 1)
          (fun _ ↦ by simp) (fun j : Fin n ↦ if (ω j).1 = 1 then (1 : ℝ) else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : ω j = (1, 1)
      · simp [h1]
      · by_cases h2 : ω j ∈ binomStratumResponseSet 1
        · rw [mem_binomStratumResponseSet] at h2
          have hfst : (ω j).1 ≠ 1 := fun hf ↦ h1 (Prod.ext hf (by omega))
          simp [h1, h2, hfst]
        · simp [h1, h2]
    have hphat : stratumResponderPHat n ω =
        Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
          ((Fintype.card {j : Fin n // ω j ∈ binomStratumResponseSet 1} : ℝ)⁻¹ *
            ∑ j : {j : Fin n // ω j ∈ binomStratumResponseSet 1},
              if (ω j.1).1 = 1 then (1 : ℝ) else 0) := by
      dsimp [stratumResponderPHat]
      rw [hresp_eq, hone_eq,
        ite_eq_right (fun h ↦ absurd h (Nat.cast_ne_zero.mpr hcard_pos.ne'))]
      congr 1
      rw [div_eq_inv_mul, mul_comm]
    have hgmle := isGMLE_binomStratum_one_of_proj₂ hemp
      (z := fun j : {j : Fin n // ω j ∈ binomStratumResponseSet 1} ↦ ω j.1)
      (fun j ↦ j.2) hπ₀
    have heq_gmle : stratumResponderGMLE π₀ hπ₀ n ω =
        diracProba ⟨(π₀, (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
          ((Fintype.card {j : Fin n // ω j ∈ binomStratumResponseSet 1} : ℝ)⁻¹ *
            ∑ j : {j : Fin n // ω j ∈ binomStratumResponseSet 1},
              if (ω j.1).1 = 1 then (1 : ℝ) else 0)).1), hπ₀,
          ⟨(Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
            ((Fintype.card {j : Fin n // ω j ∈ binomStratumResponseSet 1} : ℝ)⁻¹ *
              ∑ j : {j : Fin n // ω j ∈ binomStratumResponseSet 1},
                if (ω j.1).1 = 1 then (1 : ℝ) else 0)).2.1,
            by linarith [(Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)
              ((Fintype.card {j : Fin n // ω j ∈ binomStratumResponseSet 1} : ℝ)⁻¹ *
                ∑ j : {j : Fin n // ω j ∈ binomStratumResponseSet 1},
                  if (ω j.1).1 = 1 then (1 : ℝ) else 0)).2.2]⟩⟩ := by
      dsimp [stratumResponderGMLE]
      congr 1
      ext <;> simp [hphat]
    rw [heq_gmle]
    exact hgmle
  · have : IsEmpty {j : Fin n // ω j ∈ binomStratumResponseSet 1} := not_nonempty_iff.mp hemp
    exact isGMLE_of_isEmpty _ _ _

/-- Nontrivial-censoring responder-subsample reduction witness in the `κ = 1` stratified
Binomial-Binomial model on `BinomStratumParam (1/4)` with true mixing law `G = δ_{(1/2, 1/2)}`:
the untruncated observation law `Q = mixtureMeasure Measure.count f G` has strictly positive
nonresponse probability `Q Aᶜ ≥ Q {(0, 0)} = 1/2 > 0`, and two distinct responder-subsample GMLE
sequences `G₀(n) ⇒ G` and `G₁(n) ⇒ δ_{(1/4, 1/2)} ≠ G` both converge to the true functional mean
`η_G = 1/2` via `ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture`. -/
theorem witness_section3_1_censored_reduction :
    ∃ (G : ProbabilityMeasure (BinomStratumParam (1 / 4)))
      (G₀ G₁ : ℕ → (ℕ → ℕ × ℕ) → ProbabilityMeasure (BinomStratumParam (1 / 4))),
      let f := fun y (θ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 y θ.1
      let A := binomStratumResponseSet 1
      let η := fun θ : BinomStratumParam (1 / 4) ↦ θ.1.2
      let Q := mixtureMeasure Measure.count f G
      let P := Measure.infinitePi fun _ : ℕ ↦ Q
      let Y_obs : ℕ → (ℕ → ℕ × ℕ) → ℕ × ℕ := fun i ω ↦ ω i
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure P ∧
      0 < Q Aᶜ ∧
      IsConditionalMeanRegular Measure.count f A η ∧
      Measurable f.uncurry ∧
      MeasurableSet A ∧
      0 < Measure.count A ∧
      iIndepFun Y_obs P ∧
      (∀ i, HasLaw (Y_obs i) Q P) ∧
      (∀ᵐ ω ∂P, ∀ n,
        IsResponderTruncatedGMLE Measure.count f A (fun j : Fin n ↦ Y_obs j ω) (G₀ n ω)) ∧
      (∀ᵐ ω ∂P, ∀ n,
        IsResponderTruncatedGMLE Measure.count f A (fun j : Fin n ↦ Y_obs j ω) (G₁ n ω)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G)) ∧
      (∀ᵐ ω ∂P, ∃ G_lim : ProbabilityMeasure (BinomStratumParam (1 / 4)),
        G_lim ≠ G ∧ Tendsto (fun n ↦ G₁ n ω) atTop (𝓝 G_lim)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ mixtureMean η (G₁ n ω)) atTop (𝓝 (mixtureMean η G))) := by
  classical
  let f := fun y (θ : BinomStratumParam (1 / 4)) ↦ binomStratumPMF 1 y θ.1
  let A := binomStratumResponseSet 1
  let η := fun θ : BinomStratumParam (1 / 4) ↦ θ.1.2
  let G := stratumHalfPrior
  let Q := mixtureMeasure Measure.count f G
  let P := Measure.infinitePi fun _ : ℕ ↦ Q
  let Y_obs : ℕ → (ℕ → ℕ × ℕ) → ℕ × ℕ := fun i ω ↦ ω i
  let G₀ := stratumResponderGMLE (1 / 2) ⟨by norm_num, by norm_num⟩
  let G₁ := stratumResponderGMLE (1 / 4) ⟨by norm_num, by norm_num⟩
  have hCond : IsConditionalMeanRegular Measure.count f A η :=
    isConditionalMeanRegular_binomStratum (le_refl 1) (by norm_num) (by norm_num)
  have hf : Measurable f.uncurry := by
    have heq : f.uncurry = fun p : (ℕ × ℕ) × BinomStratumParam (1 / 4) ↦
        (if p.1 = (0, 0) then 1 - p.2.1.1 else 0) +
        (if p.1 = (0, 1) then p.2.1.1 * (1 - p.2.1.2) else 0) +
        (if p.1 = (1, 1) then p.2.1.1 * p.2.1.2 else 0) := by
      ext ⟨⟨x, k⟩, θ⟩
      dsimp [Function.uncurry, f]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rcases Nat.eq_zero_or_pos x with rfl | hx1
        · rw [binomStratumPMF_of_le (by norm_num) (by norm_num)]; norm_num
        · rw [binomStratumPMF_of_fst_gt_snd hx1]; simp [hx1.ne']
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with hk_eq | hk2
        · obtain rfl : k = 1 := hk_eq.symm
          by_cases hx0 : x = 0
          · subst hx0; rw [binomStratumPMF_of_le (by norm_num) (by norm_num)]; norm_num
          · by_cases hx1 : x = 1
            · subst hx1; rw [binomStratumPMF_of_le (by norm_num) (by norm_num)]; norm_num
            · rw [binomStratumPMF_of_fst_gt_snd (by omega)]; simp [hx0, hx1]
        · rw [binomStratumPMF_of_gt_cap hk2]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
    rw [heq]
    have h00 : MeasurableSet {p : (ℕ × ℕ) × BinomStratumParam (1 / 4) | p.1 = (0, 0)} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have h01 : MeasurableSet {p : (ℕ × ℕ) × BinomStratumParam (1 / 4) | p.1 = (0, 1)} :=
      measurableSet_eq_fun measurable_fst measurable_const
    have h11 : MeasurableSet {p : (ℕ × ℕ) × BinomStratumParam (1 / 4) | p.1 = (1, 1)} :=
      measurableSet_eq_fun measurable_fst measurable_const
    refine ((Measurable.ite h00 (by fun_prop) measurable_const).add
      (Measurable.ite h01 (by fun_prop) measurable_const)).add
      (Measurable.ite h11 (by fun_prop) measurable_const)
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hμA : 0 < Measure.count A := by
    refine lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < Measure.count ({(1, 1)} : Set (ℕ × ℕ))) ?_
    exact measure_mono (singleton_subset_iff.mpr (by simp [A]))
  have hmix_eval : ∀ y : ℕ × ℕ, mixingDensity f G y = binomStratumPMF 1 y (1 / 2, 1 / 2) := fun y ↦
    mixingDensity_dirac f _ y
  have hQ_single : ∀ y : ℕ × ℕ, Q {y} = ENNReal.ofReal (binomStratumPMF 1 y (1 / 2, 1 / 2)) :=
    fun y ↦ by
      simp [Q, mixtureMeasure_def, withDensity_apply, hmix_eval]
  have hQ_00 : Q {(0, 0)} = 1 / 2 := by
    rw [hQ_single, binomStratumPMF_of_le (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hQ_01 : Q {(0, 1)} = 1 / 4 := by
    rw [hQ_single, binomStratumPMF_of_le (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hQ_11 : Q {(1, 1)} = 1 / 4 := by
    rw [hQ_single, binomStratumPMF_of_le (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hQ_compl_pos : 0 < Q Aᶜ := by
    have hsub : ({(0, 0)} : Set (ℕ × ℕ)) ⊆ Aᶜ := by simp [A]
    exact lt_of_lt_of_le (by rw [hQ_00]; norm_num) (measure_mono hsub)
  have h4 : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
    have hq : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by norm_num [ENNReal.ofReal_div_of_pos]
    have hh : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by norm_num [ENNReal.ofReal_div_of_pos]
    rw [hq, hh, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hQ_univ : Q Set.univ = 1 := by
    let S : Finset (ℕ × ℕ) := {(0, 0), (0, 1), (1, 1)}
    have hdiff_zero : Q (Set.univ \ (S : Set (ℕ × ℕ))) = 0 := by
      dsimp [Q]
      rw [mixtureMeasure_def, withDensity_apply _ MeasurableSet.of_discrete]
      have hcongr : ∀ y ∈ (Set.univ \ (S : Set (ℕ × ℕ))),
          ENNReal.ofReal (mixingDensity f G y) = 0 := fun y hy ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, mem_univ,
          mem_insert_iff, mem_singleton_iff, not_or, true_and, S] at hy
        rw [hmix_eval]
        by_cases hk1 : y.2 ≤ 1
        · by_cases hy12 : y.1 ≤ y.2
          · obtain ⟨x, k⟩ := y
            simp only [Prod.mk.injEq] at hy
            dsimp only at hk1 hy12
            omega
          · push Not at hy12
            rw [binomStratumPMF_of_fst_gt_snd hy12, ENNReal.ofReal_zero]
        · push Not at hk1
          rw [binomStratumPMF_of_gt_cap hk1, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun MeasurableSet.of_discrete hcongr, lintegral_zero]
    have huniv_eq : (Set.univ : Set (ℕ × ℕ)) = (S : Set (ℕ × ℕ)) ∪ (Set.univ \ (S : Set (ℕ × ℕ))) :=
      (union_sdiff_cancel (subset_univ _)).symm
    rw [huniv_eq, measure_union disjoint_sdiff_self_right MeasurableSet.of_discrete, hdiff_zero,
      add_zero]
    have hS_sum : Q (S : Set (ℕ × ℕ)) = Q {(0, 0)} + Q {(0, 1)} + Q {(1, 1)} := by
      have h1 : (S : Set (ℕ × ℕ)) = {(0, 0)} ∪ ({(0, 1)} ∪ {(1, 1)}) := by
        ext y; simp [S]; tauto
      rw [h1, measure_union (by simp) MeasurableSet.of_discrete,
        measure_union (by simp) MeasurableSet.of_discrete, add_assoc]
    rw [hS_sum, hQ_00, hQ_01, hQ_11, add_assoc, h4, ENNReal.add_halves 1]
  have hQ_prob : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  have hindep : iIndepFun Y_obs P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i, HasLaw (Y_obs i) Q P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  let indA : ℕ × ℕ → ℝ := fun y ↦ if y ∈ A then 1 else 0
  let ind11 : ℕ × ℕ → ℝ := fun y ↦ if y = (1, 1) then 1 else 0
  have hint_indA : Integrable indA Q :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by dsimp [indA]; split_ifs <;> norm_num)
  have hint_ind11 : Integrable ind11 Q :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by dsimp [ind11]; split_ifs <;> norm_num)
  have hQ_indA : ∫ y, indA y ∂Q = 1 / 2 := by
    have hcongr : indA = A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; dsimp [indA]; split_ifs with hy <;> simp [hy]
    rw [hcongr, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
    have hA_eq : A = {(0, 1)} ∪ {(1, 1)} := by
      ext ⟨x, k⟩; simp only [A, mem_binomStratumResponseSet, mem_union, mem_singleton_iff,
        Prod.mk.injEq]; omega
    have hQA : Q A = 1 / 2 := by
      rw [hA_eq, measure_union (by simp) MeasurableSet.of_discrete, hQ_01, hQ_11, h4]
    simp [Measure.real, hQA]
  have hQ_ind11 : ∫ y, ind11 y ∂Q = 1 / 4 := by
    have hcongr : ind11 = ({(1, 1)} : Set (ℕ × ℕ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; dsimp [ind11]; split_ifs with hy <;> simp [hy]
    rw [hcongr, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
      mul_one]
    simp [Measure.real, hQ_11]
  have hslln_A := TauCeti.Probability.strong_law_ae_infinitePi Q hint_indA
  have hslln_11 := TauCeti.Probability.strong_law_ae_infinitePi Q hint_ind11
  have hae_phat : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stratumResponderPHat n ω) atTop (𝓝 subIccHalf) := by
    filter_upwards [hslln_A, hslln_11] with ω hωA hω11
    rw [hQ_indA] at hωA
    rw [hQ_ind11] at hω11
    have hratio : Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ind11 (ω i)) /
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, indA (ω i))) atTop (𝓝 ((1 / 4 : ℝ) / (1 / 2))) :=
      hω11.div hωA (by norm_num)
    have hhalf_div : ((1 / 4 : ℝ) / (1 / 2)) = 1 / 2 := by norm_num
    rw [hhalf_div] at hratio
    have hproj_tendsto : Tendsto (fun n ↦ stratumResponderPHat n ω) atTop
        (𝓝 (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num) (1 / 2))) := by
      have hcont_proj : Continuous (Set.projIcc (1 / 4 : ℝ) (3 / 4) (by norm_num)) :=
        continuous_projIcc
      refine (hcont_proj.continuousAt.tendsto.comp hratio).congr' ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hωA (1 / 4) (by norm_num)
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have havg_pos : 0 < (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, indA (ω i) := by
        have hlt := hN n ((le_max_left N 1).trans hn)
        rw [Real.dist_eq, abs_lt] at hlt
        linarith
      have hresp_ne : (∑ i ∈ Finset.range n, if ω i ∈ A then (1 : ℝ) else 0) ≠ 0 := by
        intro h0
        rw [smul_eq_mul] at havg_pos
        change (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, if ω i ∈ A then (1 : ℝ) else 0) > 0 at havg_pos
        rw [h0, mul_zero] at havg_pos
        exact lt_irrefl 0 havg_pos
      dsimp [stratumResponderPHat, A] at hresp_ne ⊢
      rw [ite_eq_right (fun h ↦ absurd h hresp_ne)]
      congr 1
      simp only [ind11, indA, A]
      field_simp
    rwa [Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩] at hproj_tendsto
  have hae_G₀ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ G₀ n ω) atTop (𝓝 G) := by
    filter_upwards [hae_phat] with ω hω
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have h_eq : (fun n ↦ ∫ θ, φ θ ∂(G₀ n ω : Measure (BinomStratumParam (1 / 4)))) =
        fun n ↦ φ ⟨(1 / 2, (stratumResponderPHat n ω).1),
          ⟨by norm_num, by norm_num⟩,
          ⟨(stratumResponderPHat n ω).2.1, by linarith [(stratumResponderPHat n ω).2.2]⟩⟩ :=
      funext fun n ↦ integral_dirac φ _
    have h_lim : (∫ θ, φ θ ∂(G : Measure (BinomStratumParam (1 / 4)))) =
        φ ⟨(1 / 2, subIccHalf.1), ⟨by norm_num, by norm_num⟩,
          ⟨subIccHalf.2.1, by linarith [subIccHalf.2.2]⟩⟩ :=
      integral_dirac φ _
    rw [h_eq, h_lim]
    have hcont_φ : Continuous fun p : SubIcc ↦
        φ ⟨(1 / 2, p.1), ⟨by norm_num, by norm_num⟩, ⟨p.2.1, by linarith [p.2.2]⟩⟩ := by
      refine φ.continuous.comp (Continuous.subtype_mk ?_ _)
      fun_prop
    exact hcont_φ.continuousAt.tendsto.comp hω
  let G_alt : ProbabilityMeasure (BinomStratumParam (1 / 4)) :=
    diracProba ⟨(1 / 4, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hG_alt_ne : G_alt ≠ G := by
    intro heq
    have hmeas := congr_arg (fun M : ProbabilityMeasure (BinomStratumParam (1 / 4)) ↦
      (M : Measure (BinomStratumParam (1 / 4)))
        {⟨(1 / 4, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩}) heq
    simp [G_alt, G, stratumHalfPrior] at hmeas
  have hae_G₁ : ∀ᵐ ω ∂P, ∃ G_lim : ProbabilityMeasure (BinomStratumParam (1 / 4)),
      G_lim ≠ G ∧ Tendsto (fun n ↦ G₁ n ω) atTop (𝓝 G_lim) := by
    filter_upwards [hae_phat] with ω hω
    refine ⟨G_alt, hG_alt_ne, ?_⟩
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have h_eq : (fun n ↦ ∫ θ, φ θ ∂(G₁ n ω : Measure (BinomStratumParam (1 / 4)))) =
        fun n ↦ φ ⟨(1 / 4, (stratumResponderPHat n ω).1),
          ⟨by norm_num, by norm_num⟩,
          ⟨(stratumResponderPHat n ω).2.1, by linarith [(stratumResponderPHat n ω).2.2]⟩⟩ :=
      funext fun n ↦ integral_dirac φ _
    have h_lim : (∫ θ, φ θ ∂(G_alt : Measure (BinomStratumParam (1 / 4)))) =
        φ ⟨(1 / 4, subIccHalf.1), ⟨by norm_num, by norm_num⟩,
          ⟨subIccHalf.2.1, by linarith [subIccHalf.2.2]⟩⟩ :=
      integral_dirac φ _
    rw [h_eq, h_lim]
    have hcont_φ : Continuous fun p : SubIcc ↦
        φ ⟨(1 / 4, p.1), ⟨by norm_num, by norm_num⟩, ⟨p.2.1, by linarith [p.2.2]⟩⟩ := by
      refine φ.continuous.comp (Continuous.subtype_mk ?_ _)
      fun_prop
    exact hcont_φ.continuousAt.tendsto.comp hω
  exact ⟨G, G₀, G₁,
    hQ_prob, inferInstance, hQ_compl_pos, hCond, hf, hA, hμA, hindep, hlaw,
    ae_of_all _ fun ω n ↦ isResponderTruncatedGMLE_stratumResponderGMLE _ n ω,
    ae_of_all _ fun ω n ↦ isResponderTruncatedGMLE_stratumResponderGMLE _ n ω,
    hae_G₀, hae_G₁,
    ae_tendsto_mixtureMean_of_isResponderTruncatedGMLE_mixture hCond hf hA hμA hindep hlaw
      ⟨G₀, (ae_of_all _ fun ω n ↦ isResponderTruncatedGMLE_stratumResponderGMLE _ n ω).and hae_G₀⟩
      (ae_of_all _ fun ω n ↦ isResponderTruncatedGMLE_stratumResponderGMLE _ n ω)⟩

end CensoredBinomStratumWitness

/-! ### 4. Finite-support zero-atom coverage counterexample -/

section ZeroAtomCoverageCounterexample

/-- Finite-support zero-atom coverage counterexample on `Y = ℝ` with finite measurable response
set `A = {0, 1, 2}` and dominating measure `μ = Measure.dirac 0 + Measure.dirac 1`: `f` is a
normalized probability density with respect to `μ`, `η = subBernoulliEta` is non-constant,
`G = subIccTwoPointPrior` is non-Dirac, and `IsConditionalMeanRegular` holds while `μ {2} = 0`,
so `2` is almost surely never sampled and `CoversResponseSet A` fails almost surely for every
sample size `n : ℕ`. -/
theorem exists_finite_not_ae_eventually_coversResponseSet :
    let A : Set ℝ := {(0 : ℝ), 1, 2}
    let μ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
    let f : ℝ → SubIcc → ℝ := fun y θ ↦
      (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)) * (1 - θ.1) +
        (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) * θ.1
    let η : SubIcc → ℝ := subBernoulliEta
    let G : ProbabilityMeasure SubIcc := subIccTwoPointPrior
    let P := Measure.infinitePi fun _ : ℕ ↦ truncatedMixtureMeasure μ f A G
    let Y_obs : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧
    (∀ y θ, 0 ≤ f y θ) ∧
    (∀ θ : SubIcc, ∫ y, f y θ ∂μ = 1) ∧
    (∀ θ : SubIcc, G ≠ diracProba θ) ∧
    IsConditionalMeanRegular μ f A η ∧
    Measurable f.uncurry ∧
    MeasurableSet A ∧
    A.Finite ∧
    0 < μ A ∧
    μ {2} = 0 ∧
    iIndepFun Y_obs P ∧
    (∀ i, HasLaw (Y_obs i) (truncatedMixtureMeasure μ f A G) P) ∧
    (∀ᵐ ω ∂P, ∀ n : ℕ, ¬ CoversResponseSet A (fun j : Fin n ↦ Y_obs j ω)) := by
  let A : Set ℝ := {(0 : ℝ), 1, 2}
  let μ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
  let f : ℝ → SubIcc → ℝ := fun y θ ↦
    (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)) * (1 - θ.1) +
      (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) * θ.1
  let η : SubIcc → ℝ := subBernoulliEta
  let G : ProbabilityMeasure SubIcc := subIccTwoPointPrior
  let Q := truncatedMixtureMeasure μ f A G
  let P := Measure.infinitePi fun _ : ℕ ↦ Q
  let Y_obs : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hA_fin : A.Finite := Set.toFinite A
  have hA_meas : MeasurableSet A := hA_fin.measurableSet
  have h0A : (0 : ℝ) ∈ A := by simp [A]
  have h1A : (1 : ℝ) ∈ A := by simp [A]
  have h2A : (2 : ℝ) ∈ A := by simp [A]
  have hμA : 0 < μ A :=
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = Measure.dirac (0 : ℝ) A := by simp [h0A]
      _ ≤ μ A := le_self_add
  have hμA_top : μ A < ∞ := by simp [μ, A]
  have hμ_two : μ {(2 : ℝ)} = 0 := by simp [μ]
  have hf_bounds : ∀ y (θ : SubIcc), 1 / 4 ≤ f y θ ∧ f y θ ≤ 3 / 4 := fun y θ ↦ by
    have ht := (Set.projIcc (0 : ℝ) 1 zero_le_one y).2
    have hθ := θ.2
    constructor <;> nlinarith [ht.1, ht.2, hθ.1, hθ.2]
  have hf_nonneg : ∀ y θ, 0 ≤ f y θ := fun y θ ↦ by linarith [(hf_bounds y θ).1]
  have hf_zero : ∀ θ : SubIcc, f 0 θ = 1 - θ.1 := fun θ ↦ by
    dsimp [f]; rw [Set.projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩]; ring
  have hf_one : ∀ θ : SubIcc, f 1 θ = θ.1 := fun θ ↦ by
    dsimp [f]; rw [Set.projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩]; ring
  have hf_cont : Continuous f.uncurry := by
    change Continuous fun p : ℝ × SubIcc ↦
      (1 - (Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)) * (1 - p.2.1) +
        (Set.projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) * p.2.1
    fun_prop
  have hf_meas : Measurable f.uncurry := hf_cont.measurable
  have hmf : ∀ θ : SubIcc, Measurable (fun y ↦ f y θ) := fun θ ↦
    (hf_cont.comp (continuous_id.prodMk continuous_const)).measurable
  have hbf : ∀ (θ : SubIcc) (y : ℝ), |f y θ| ≤ 1 := fun θ y ↦ by
    rw [abs_of_nonneg (hf_nonneg y θ)]; linarith [(hf_bounds y θ).2]
  have hint_add : ∀ (g : ℝ → ℝ), Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ y, g y ∂μ = g 0 + g 1 := fun g hg hb ↦ by
    have hi : ∀ x : ℝ, Integrable g (Measure.dirac x) := fun _ ↦
      Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hb y)
    dsimp [μ]
    rw [integral_add_measure (hi 0) (hi 1), integral_dirac _ 0, integral_dirac _ 1]
  have hint_A : ∀ (g : ℝ → ℝ), Measurable g → (∀ y, |g y| ≤ 1) →
      ∫ y in A, g y ∂μ = g 0 + g 1 := fun g hg hb ↦ by
    rw [← integral_indicator hA_meas]
    refine (hint_add (A.indicator g) (hg.indicator hA_meas) fun y ↦ ?_).trans ?_
    · by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]; exact hb y
      · rw [Set.indicator_of_notMem hy, abs_zero]; norm_num
    · rw [Set.indicator_of_mem h0A, Set.indicator_of_mem h1A]
  have hf_int : ∀ θ : SubIcc, ∫ y, f y θ ∂μ = 1 := fun θ ↦ by
    rw [hint_add _ (hmf θ) (hbf θ), hf_zero θ, hf_one θ]; ring
  have hresp : ∀ θ : SubIcc, responseProb μ f A θ = 1 := fun θ ↦ by
    rw [responseProb_def, hint_A _ (hmf θ) (hbf θ), hf_zero θ, hf_one θ]; ring
  let h : ℝ → ℝ := fun y ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  have hh_cont : Continuous h := continuous_subtype_val.comp continuous_projIcc
  have hh_bdd : Bornology.IsBounded (Set.range h) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := (Set.projIcc (0 : ℝ) 1 zero_le_one y).2
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, h]
    rw [abs_of_nonneg hy.1]; exact hy.2
  have hCond : IsConditionalMeanRegular μ f A η := by
    have : CompactSpace SubIcc := isCompact_iff_compactSpace.mp isCompact_Icc
    refine IsConditionalMeanRegular.of_isCompact hA_fin.isCompact hA_meas hμA_top
      hf_cont.continuousOn ⟨1 / 4, by norm_num, fun y _ θ ↦ (hf_bounds y θ).1⟩
      hh_cont hh_bdd fun θ ↦ ?_
    have hmh : Measurable (fun y ↦ h y * f y θ) := hh_cont.measurable.mul (hmf θ)
    have hbh : ∀ y, |h y * f y θ| ≤ 1 := fun y ↦ by
      have hpy := (Set.projIcc (0 : ℝ) 1 zero_le_one y).2
      rw [abs_of_nonneg (mul_nonneg hpy.1 (hf_nonneg y θ))]
      nlinarith [hpy.1, hpy.2, (hf_bounds y θ).1, (hf_bounds y θ).2]
    rw [condResponseMean_eq_div hA_meas, hresp θ, div_one, hint_A _ hmh hbh]
    have hh0 : h 0 = 0 := by dsimp [h]; rw [Set.projIcc_of_mem _ ⟨le_rfl, zero_le_one⟩]
    have hh1 : h 1 = 1 := by dsimp [h]; rw [Set.projIcc_of_mem _ ⟨zero_le_one, le_rfl⟩]
    rw [hh0, hh1, hf_one θ, zero_mul, one_mul, zero_add]
    rfl
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_truncatedMixtureMeasure hCond hf_meas hA_meas hμA G
  have hindep : iIndepFun Y_obs P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ i, HasLaw (Y_obs i) Q P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hQ_two : Q {(2 : ℝ)} = 0 := by
    dsimp [Q]
    rw [truncatedMixtureMeasure_def, withDensity_apply _ (measurableSet_singleton 2),
      Measure.restrict_eq_zero.mpr hμ_two, lintegral_zero_measure]
  have hae_not_two : ∀ᵐ ω ∂P, ∀ i : ℕ, ω i ≠ 2 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    have hset : {ω : ℕ → ℝ | ¬ ω i ≠ 2} = (fun ω : ℕ → ℝ ↦ ω i) ⁻¹' {2} := by
      ext ω; simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 2),
      Measure.infinitePi_map_eval _ i, hQ_two]
  have hae_not_cov : ∀ᵐ ω ∂P, ∀ n : ℕ, ¬ CoversResponseSet A (fun j : Fin n ↦ Y_obs j ω) := by
    filter_upwards [hae_not_two] with ω hω n hcov
    rw [coversResponseSet_iff] at hcov
    obtain ⟨j, hj⟩ := hcov 2 h2A
    exact hω j.1 hj
  exact ⟨inferInstance, hf_nonneg, hf_int, subIccTwoPointPrior_ne_dirac, hCond, hf_meas,
    hA_meas, hA_fin, hμA, hμ_two, hindep, hlaw, hae_not_cov⟩

end ZeroAtomCoverageCounterexample

end Papers.arxiv_2511_15373
