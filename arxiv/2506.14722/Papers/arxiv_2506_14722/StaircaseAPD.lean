module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "A stochastic noise
   model based excess noise factor expressions for staircase avalanche photodiodes",
   arXiv:2506.14722 (v1), https://arxiv.org/abs/2506.14722v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14722.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Excess Noise Factor Derivations for Multistep Staircase APDs

Formalizes the stochastic excess noise factor expressions and step-by-step derivations for
multistep staircase avalanche photodiodes (APDs) from `arXiv:2506.14722v1`, verified under
standard Lean axioms.

## Main declarations

- `isBernoulliStepLaw_iff_isLayerIonizationLaw`, `generalizedMeanLayerGain_one_eq_staircase`,
  `generalizedMeanSqLayerGain_one_eq_staircase`,
  `generalizedLayerExcessNoiseFactor_one_eq_staircase`,
  `generalizedTotalExcessNoiseFactor_one_eq_staircase`:
  specialization from $m = 1$ graded-bandgap layer laws to binary staircase step laws.
- `integral_bernoulliStepGain_eq`, `integral_bernoulliStepGain_sq_eq`,
  `variance_bernoulliStepGain_eq`, `excessNoiseFactor_bernoulliStepGain_eq`,
  `staircaseStepExcessNoiseFactor_eq_one_add_variance_form`,
  `excessNoiseFactor_bernoulliStepGain_eq_one_add_variance`: single-step moments, variance
  $\mathrm{var}(1 + Y) = p_x(1 - p_x)$, and stepwise excess noise factor
  $F_x = (1 + 3 p_x) / (1 + p_x)^2 = 1 + p_x(1 - p_x) / (1 + p_x)^2$
  (`\label{eqn_12}`, `\label{Appendix_A_eqn_2}`–`\label{Appendix_A_eqn_11}`).
- `staircase_joint_cylinder_prob`, `totalLayerGain_on_cylinder`, `totalLayerGain_sq_on_cylinder`:
  joint cylinder probabilities and gain values across $n$ independent Bernoulli steps
  (`\label{Appendix_A_eqn_22}`–`\label{Appendix_A_eqn_23}`).
- `sq_mean_staircaseGain_one`, `mean_sq_staircaseGain_one`, `excessNoiseFactor_staircaseGain_one`,
  `sq_mean_staircaseGain_two`, `mean_sq_staircaseGain_two`, `excessNoiseFactor_staircaseGain_two`,
  `sq_mean_staircaseGain_three`, `staircaseMeanSqGain_three_eq_esymm`,
  `mean_sq_staircaseGain_three`, `excessNoiseFactor_staircaseGain_three`: explicit 1-step, 2-step,
  and 3-step derivations (`\label{Appendix_A_eqn_4}`–`\label{Appendix_A_eqn_21}`).
- `staircaseMeanSqGain_eq_sum_powerset`, `staircaseMeanSqGain_eq_sum_powersetCard`: elementary
  symmetric polynomial expansion of $\langle m_{\mathrm{S}}^2 \rangle = \prod_{x=1}^n (1 + 3 p_x)$.
- `mean_staircaseGain_eq`, `sq_mean_staircaseGain_eq`, `mean_sq_staircaseGain_eq`,
  `excessNoiseFactor_staircaseGain_eq`, `mean_equalStepStaircaseGain_eq`,
  `excessNoiseFactor_equalStepStaircaseGain_eq`: general $n$-step staircase gain and excess noise
  factor formulas and their equal-probability specialization (`\label{eqn_10}`,
  `\label{Appendix_A_eqn_24}`–`\label{Appendix_A_eqn_28}`).

## Source correspondence

Formalizes Section 2.2 (`\label{subsec2_2}`, `\label{eqn_9}`–`\label{eqn_13}`), the equal-step
formula, and Appendix A (`\label{secA1}`,
`\label{Appendix_A_eqn_1}`–`\label{Appendix_A_eqn_28}`) of `arXiv:2506.14722v1`
(`Manuscript_ArXiv_Ankitha_Staircase_APD.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14722

open MeasureTheory ProbabilityTheory
open scoped BigOperators

section GeneralizedSpecialization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equivalence between a valid $m = 1$ layer probability vector and $0 \le p_x \le 1$. -/
theorem isValidLayerProbs_one_iff (px : ℝ) :
    IsValidLayerProbs 1 (fun _ : Fin 1 ↦ px) ↔ 0 ≤ px ∧ px ≤ 1 := by
  rw [isValidLayerProbs_iff, Fin.forall_fin_one, Fin.sum_univ_one]

/-- Equivalence between the binary Bernoulli step law and the $m = 1$ specialization of
`IsLayerIonizationLaw`. -/
theorem isBernoulliStepLaw_iff_isLayerIonizationLaw (μ : Measure Ω) (px : ℝ) (Y : Ω → ℕ) :
    IsBernoulliStepLaw μ px Y ↔ IsLayerIonizationLaw μ 1 (fun _ ↦ px) Y := by
  rw [isBernoulliStepLaw_iff, isLayerIonizationLaw_iff, Fin.forall_fin_one, Fin.sum_univ_one]
  rfl

/-- Specialization of `generalizedMeanLayerGain` at $m = 1$ to `staircaseMeanGain`. -/
theorem generalizedMeanLayerGain_one_eq_staircase {n : ℕ} (p : Fin n → ℝ) :
    generalizedMeanLayerGain (fun (x : Fin n) (_ : Fin 1) ↦ p x) = staircaseMeanGain p := by
  rw [generalizedMeanLayerGain_def, staircaseMeanGain_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp

/-- Specialization of `generalizedMeanSqLayerGain` at $m = 1$ to `staircaseMeanSqGain`. -/
theorem generalizedMeanSqLayerGain_one_eq_staircase {n : ℕ} (p : Fin n → ℝ) :
    generalizedMeanSqLayerGain (fun (x : Fin n) (_ : Fin 1) ↦ p x) = staircaseMeanSqGain p := by
  rw [generalizedMeanSqLayerGain_def, staircaseMeanSqGain_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [Fin.sum_univ_one, Fin.val_zero]
  norm_num

/-- Specialization of `generalizedLayerExcessNoiseFactor` at $m = 1$ to
`staircaseStepExcessNoiseFactor`. -/
theorem generalizedLayerExcessNoiseFactor_one_eq_staircase (px : ℝ) :
    generalizedLayerExcessNoiseFactor (fun _ : Fin 1 ↦ px) =
      staircaseStepExcessNoiseFactor px := by
  rw [generalizedLayerExcessNoiseFactor_def, staircaseStepExcessNoiseFactor_def]
  simp only [Fin.sum_univ_one, Fin.val_zero]
  norm_num

/-- Specialization of `generalizedTotalExcessNoiseFactor` at $m = 1$ to
`staircaseTotalExcessNoiseFactor`. -/
theorem generalizedTotalExcessNoiseFactor_one_eq_staircase {n : ℕ} (p : Fin n → ℝ) :
    generalizedTotalExcessNoiseFactor (fun (x : Fin n) (_ : Fin 1) ↦ p x) =
      staircaseTotalExcessNoiseFactor p := by
  rw [generalizedTotalExcessNoiseFactor_def, staircaseTotalExcessNoiseFactor_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact generalizedLayerExcessNoiseFactor_one_eq_staircase (p x)

end GeneralizedSpecialization

section StepwiseMoments

private lemma bernoulli_comp_eq_indicator_sum {Ω : Type*} {Y : Ω → ℕ} (g : ℕ → ℝ) {ω : Ω}
    (hω : Y ω ≤ 1) :
    g (Y ω) = {ω' | Y ω' = 0}.indicator (fun _ ↦ g 0) ω +
      {ω' | Y ω' = 1}.indicator (fun _ ↦ g 1) ω := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hω with h0 | h1
  · simp [h0]
  · simp [h1]

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_bernoulli_comp_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {px : ℝ} {Y : Ω → ℕ} (hlaw : IsBernoulliStepLaw μ px Y) (g : ℕ → ℝ) :
    ∫ ω, g (Y ω) ∂μ = (1 - px) * g 0 + px * g 1 := by
  obtain ⟨hmeas, hle, hp1, hp0⟩ := (isBernoulliStepLaw_iff μ px Y).mp hlaw
  have hs0 : MeasurableSet {ω | Y ω = 0} := hmeas (measurableSet_singleton 0)
  have hs1 : MeasurableSet {ω | Y ω = 1} := hmeas (measurableSet_singleton 1)
  have hint0 : Integrable ({ω | Y ω = 0}.indicator (fun _ ↦ g 0)) μ :=
    (integrable_const (g 0)).indicator hs0
  have hint1 : Integrable ({ω | Y ω = 1}.indicator (fun _ ↦ g 1)) μ :=
    (integrable_const (g 1)).indicator hs1
  have hae : (fun ω ↦ g (Y ω)) =ᵐ[μ] fun ω ↦
      {ω' | Y ω' = 0}.indicator (fun _ ↦ g 0) ω +
        {ω' | Y ω' = 1}.indicator (fun _ ↦ g 1) ω := by
    filter_upwards [hle] with ω hω
    exact bernoulli_comp_eq_indicator_sum g hω
  rw [integral_congr_ae hae, integral_add hint0 hint1,
    integral_indicator_const _ hs0, integral_indicator_const _ hs1,
    smul_eq_mul, smul_eq_mul, hp0, hp1]

/-- Stepwise gain takes value $1$ with probability $1 - p_x$ and $2$ with probability $p_x$. -/
theorem bernoulliStepGain_prob_values {μ : Measure Ω} {px : ℝ} {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    μ.real {ω | 1 + (Y ω : ℝ) = 1} = 1 - px ∧ μ.real {ω | 1 + (Y ω : ℝ) = 2} = px := by
  obtain ⟨_, _, hp1, hp0⟩ := (isBernoulliStepLaw_iff μ px Y).mp hlaw
  have hset0 : {ω | 1 + (Y ω : ℝ) = 1} = {ω | Y ω = 0} := by
    ext ω
    simp
  have hset1 : {ω | 1 + (Y ω : ℝ) = 2} = {ω | Y ω = 1} := by
    ext ω
    constructor
    · intro h
      have hcast : (Y ω : ℝ) = (1 : ℕ) := by
        simp only [Set.mem_ofPred_eq] at h
        push_cast
        linarith
      exact Nat.cast_injective hcast
    · intro h
      simp only [Set.mem_ofPred_eq] at h ⊢
      rw [h]
      norm_num
  rw [hset0, hset1]
  exact ⟨hp0, hp1⟩

/-- Squared stepwise gain takes value $1$ with probability $1 - p_x$ and $4$ with probability
$p_x$. -/
theorem bernoulliStepGain_sq_prob_values {μ : Measure Ω} {px : ℝ} {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    μ.real {ω | (1 + (Y ω : ℝ)) ^ 2 = 1} = 1 - px ∧
      μ.real {ω | (1 + (Y ω : ℝ)) ^ 2 = 4} = px := by
  obtain ⟨_, _, hp1, hp0⟩ := (isBernoulliStepLaw_iff μ px Y).mp hlaw
  have hset0 : {ω | (1 + (Y ω : ℝ)) ^ 2 = 1} = {ω | Y ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sq_eq_one_iff, add_eq_left, Nat.cast_eq_zero]
    constructor
    · rintro (h | h)
      · exact h
      · have hnonneg : (0 : ℝ) ≤ (Y ω : ℝ) := Nat.cast_nonneg _
        linarith
    · intro h
      exact Or.inl h
  have hset1 : {ω | (1 + (Y ω : ℝ)) ^ 2 = 4} = {ω | Y ω = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have hsq : (1 + (Y ω : ℝ)) ^ 2 = 2 ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · have hcast : (Y ω : ℝ) = (1 : ℕ) := by
          push_cast
          linarith
        exact Nat.cast_injective hcast
      · have hnonneg : (0 : ℝ) ≤ (Y ω : ℝ) := Nat.cast_nonneg _
        linarith
    · intro h
      rw [h]
      norm_num
  rw [hset0, hset1]
  exact ⟨hp0, hp1⟩

/-- Mean stepwise gain $\langle 1 + Y \rangle = 1 + p_x$. -/
theorem integral_bernoulliStepGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {px : ℝ} (_hpx0 : 0 ≤ px) (_hpx1 : px ≤ 1) {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    ∫ ω, (1 + (Y ω : ℝ)) ∂μ = 1 + px := by
  rw [integral_bernoulli_comp_eq hlaw (fun k ↦ 1 + (k : ℝ))]
  norm_num
  ring

/-- Mean-square stepwise gain $\langle (1 + Y)^2 \rangle = 1 + 3 p_x$. -/
theorem integral_bernoulliStepGain_sq_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {px : ℝ} (_hpx0 : 0 ≤ px) (_hpx1 : px ≤ 1) {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    ∫ ω, (1 + (Y ω : ℝ)) ^ 2 ∂μ = 1 + 3 * px := by
  rw [integral_bernoulli_comp_eq hlaw (fun k ↦ (1 + (k : ℝ)) ^ 2)]
  norm_num
  ring

private lemma memLp_bernoulliStepGain {μ : Measure Ω} [IsProbabilityMeasure μ]
    {px : ℝ} {Y : Ω → ℕ} (hlaw : IsBernoulliStepLaw μ px Y) :
    MemLp (fun ω ↦ 1 + (Y ω : ℝ)) 2 μ := by
  obtain ⟨hmeas, hle, _, _⟩ := (isBernoulliStepLaw_iff μ px Y).mp hlaw
  have hmeas_gain : Measurable (fun ω ↦ 1 + (Y ω : ℝ)) := by fun_prop
  refine MemLp.of_bound hmeas_gain.aestronglyMeasurable 2 ?_
  filter_upwards [hle] with ω hω
  rw [Real.norm_of_nonneg (by positivity)]
  have hY : (Y ω : ℝ) ≤ 1 := by exact_mod_cast hω
  linarith

/-- Variance of the stepwise gain $\mathrm{var}(1 + Y) = p_x (1 - p_x)$. -/
theorem variance_bernoulliStepGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {px : ℝ} (hpx0 : 0 ≤ px) (hpx1 : px ≤ 1) {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    ProbabilityTheory.variance (fun ω ↦ 1 + (Y ω : ℝ)) μ = px * (1 - px) := by
  rw [variance_eq_sub (memLp_bernoulliStepGain hlaw)]
  dsimp [Pi.pow_apply]
  rw [integral_bernoulliStepGain_sq_eq hpx0 hpx1 hlaw,
    integral_bernoulliStepGain_eq hpx0 hpx1 hlaw]
  ring

/-- Stepwise excess noise factor $F_x(M_{\mathrm{S}}, p_x) = (1 + 3 p_x) / (1 + p_x)^2$. -/
theorem excessNoiseFactor_bernoulliStepGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {px : ℝ} (hpx0 : 0 ≤ px) (hpx1 : px ≤ 1) {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    excessNoiseFactor μ (fun ω ↦ 1 + (Y ω : ℝ)) = staircaseStepExcessNoiseFactor px := by
  rw [excessNoiseFactor_def, staircaseStepExcessNoiseFactor_def,
    integral_bernoulliStepGain_sq_eq hpx0 hpx1 hlaw,
    integral_bernoulliStepGain_eq hpx0 hpx1 hlaw]

/-- Algebraic variance identity for the stepwise excess noise factor:
$F_x(M_{\mathrm{S}}, p_x) = 1 + p_x(1 - p_x) / (1 + p_x)^2$. -/
theorem staircaseStepExcessNoiseFactor_eq_one_add_variance_form {px : ℝ} (hpx0 : 0 ≤ px) :
    staircaseStepExcessNoiseFactor px = 1 + (px * (1 - px)) / (1 + px) ^ 2 := by
  rw [staircaseStepExcessNoiseFactor_def]
  have hpos : 0 < 1 + px := by linarith
  have hsq : (1 + px) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  field_simp
  ring

/-- Probabilistic variance identity for the stepwise excess noise factor:
$F(1 + Y) = 1 + \mathrm{var}(1 + Y) / \langle 1 + Y \rangle^2$. -/
theorem excessNoiseFactor_bernoulliStepGain_eq_one_add_variance {μ : Measure Ω}
    [IsProbabilityMeasure μ] {px : ℝ} (hpx0 : 0 ≤ px) (hpx1 : px ≤ 1) {Y : Ω → ℕ}
    (hlaw : IsBernoulliStepLaw μ px Y) :
    excessNoiseFactor μ (fun ω ↦ 1 + (Y ω : ℝ)) =
      1 + ProbabilityTheory.variance (fun ω ↦ 1 + (Y ω : ℝ)) μ /
        (∫ ω, (1 + (Y ω : ℝ)) ∂μ) ^ 2 := by
  rw [excessNoiseFactor_bernoulliStepGain_eq hpx0 hpx1 hlaw,
    staircaseStepExcessNoiseFactor_eq_one_add_variance_form hpx0,
    variance_bernoulliStepGain_eq hpx0 hpx1 hlaw,
    integral_bernoulliStepGain_eq hpx0 hpx1 hlaw]

/-- Equal-probability stepwise excess noise factor identity. -/
theorem staircaseTotalExcessNoiseFactor_one_eq (q : ℝ) :
    staircaseTotalExcessNoiseFactor (fun _ : Fin 1 ↦ q) = staircaseStepExcessNoiseFactor q := by
  rw [staircaseTotalExcessNoiseFactor_def, Fin.prod_univ_one]

end StepwiseMoments

section JointCylinderDistribution

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint cylinder probability for $n$ independent Bernoulli steps: the event where ionization
occurs precisely on the subset $S \subseteq \mathrm{Fin}\, n$ has probability
$(\prod_{x \in S} p_x)(\prod_{x \in S^c} (1 - p_x))$
(`\label{Appendix_A_eqn_22}`–`\label{Appendix_A_eqn_23}`). -/
theorem staircase_joint_cylinder_prob {μ : Measure Ω}
    {n : ℕ} {p : Fin n → ℝ} (_hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) (S : Finset (Fin n)) :
    μ.real {ω | ∀ x : Fin n, X x ω = if x ∈ S then 1 else 0} =
      (∏ x ∈ S, p x) * (∏ x ∈ Sᶜ, (1 - p x)) := by
  classical
  let E : Set Ω := {ω | ∀ x : Fin n, X x ω = if x ∈ S then 1 else 0}
  let f : Fin n → ℕ → ℝ := fun x k ↦ if k = (if x ∈ S then 1 else 0) then 1 else 0
  have hmeasX : ∀ x : Fin n, Measurable (X x) :=
    fun x ↦ ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hlaw x)).1
  have hE_eq : E = ⋂ x : Fin n, {ω | X x ω = if x ∈ S then 1 else 0} := by
    ext ω
    simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun x ↦ hmeasX x (measurableSet_singleton _)
  have hind_eq : E.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ ∏ x : Fin n, f x (X x ω) := by
    ext ω
    by_cases hω : ω ∈ E
    · have hall : ∀ x : Fin n, f x (X x ω) = 1 := by
        intro x
        simp [f, hω x]
      simp [hω, hall]
    · have hnot_all : ¬ ∀ x : Fin n, X x ω = if x ∈ S then 1 else 0 := hω
      push Not at hnot_all
      obtain ⟨x₀, hx₀⟩ := hnot_all
      have hzero : ∏ x : Fin n, f x (X x ω) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
        simp [f, hx₀]
      simp [hω, hzero]
  have hf : ∀ x : Fin n, AEStronglyMeasurable (f x) (μ.map (X x)) :=
    fun _ ↦ measurable_from_top.aestronglyMeasurable
  have hprod := hind.integral_fun_prod_comp (fun x ↦ (hmeasX x).aemeasurable) hf
  have hint_lhs : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real E := by
    rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
  have hint_factor : ∀ x : Fin n,
      ∫ ω, f x (X x ω) ∂μ = μ.real {ω | X x ω = if x ∈ S then 1 else 0} := by
    intro x
    let Ex : Set Ω := {ω | X x ω = if x ∈ S then 1 else 0}
    have hEx_meas : MeasurableSet Ex := hmeasX x (measurableSet_singleton _)
    have hfx_eq : (fun ω ↦ f x (X x ω)) = Ex.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ Ex
      · have hω' : X x ω = if x ∈ S then 1 else 0 := hω
        simp [f, hω, hω']
      · have hω' : ¬ X x ω = if x ∈ S then 1 else 0 := hω
        simp [f, hω, hω']
    rw [hfx_eq, integral_indicator_const _ hEx_meas, smul_eq_mul, mul_one]
  change μ.real E = _
  rw [← hint_lhs, hind_eq, hprod]
  simp_rw [hint_factor]
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hp1 := ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hlaw x)).2.2.1
    simpa [hx] using hp1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hx' : x ∉ S := Finset.mem_compl.mp hx
    have hp0 := ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hlaw x)).2.2.2
    simpa [hx'] using hp0

end JointCylinderDistribution

section CylinderGainValues

/-- On the cylinder event where ionization occurs on $S \subseteq \mathrm{Fin}\, n$, the total
layer-gain equals $2^{|S|}$. -/
theorem totalLayerGain_on_cylinder {Ω : Type*} {n : ℕ} {X : Fin n → Ω → ℕ}
    {S : Finset (Fin n)} {ω : Ω}
    (hω : ∀ x : Fin n, X x ω = if x ∈ S then 1 else 0) :
    totalLayerGain X ω = (2 : ℝ) ^ S.card := by
  rw [totalLayerGain_apply, ← Finset.prod_mul_prod_compl S]
  have hS : ∏ x ∈ S, (1 + (X x ω : ℝ)) = (2 : ℝ) ^ S.card := by
    calc ∏ x ∈ S, (1 + (X x ω : ℝ))
        = ∏ _x ∈ S, (2 : ℝ) := by
            refine Finset.prod_congr rfl fun x hx ↦ ?_
            simp only [hω x, hx, ↓reduceIte, Nat.cast_one]
            norm_num
      _ = (2 : ℝ) ^ S.card := by simp
  have hSc : ∏ x ∈ Sᶜ, (1 + (X x ω : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun x hx ↦ ?_
    have hx' : x ∉ S := Finset.mem_compl.mp hx
    simp [hω x, hx']
  rw [hS, hSc, mul_one]

/-- On the cylinder event where ionization occurs on $S \subseteq \mathrm{Fin}\, n$, the squared
total layer-gain equals $4^{|S|}$. -/
theorem totalLayerGain_sq_on_cylinder {Ω : Type*} {n : ℕ} {X : Fin n → Ω → ℕ}
    {S : Finset (Fin n)} {ω : Ω}
    (hω : ∀ x : Fin n, X x ω = if x ∈ S then 1 else 0) :
    totalLayerGain X ω ^ 2 = (4 : ℝ) ^ S.card := by
  rw [totalLayerGain_on_cylinder hω, ← pow_mul, mul_comm, pow_mul]
  norm_num

end CylinderGainValues

section GeneralStaircaseFormulas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Elementary symmetric expansion of the mean-square staircase gain over all subsets
$S \subseteq \mathrm{Fin}\, n$:
$\langle m_{\mathrm{S}}^2 \rangle = \sum_{S \subseteq \mathrm{Fin}\, n} 3^{|S|} \prod_{x \in S}
p_x$. -/
theorem staircaseMeanSqGain_eq_sum_powerset {n : ℕ} (p : Fin n → ℝ) :
    staircaseMeanSqGain p = ∑ S : Finset (Fin n), (3 : ℝ) ^ S.card * ∏ x ∈ S, p x := by
  rw [staircaseMeanSqGain_def, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- Grouped elementary symmetric polynomial expansion of $\langle m_{\mathrm{S}}^2 \rangle$ by
subset cardinality $k \in \{0, \dots, n\}$. -/
theorem staircaseMeanSqGain_eq_sum_powersetCard {n : ℕ} (p : Fin n → ℝ) :
    staircaseMeanSqGain p =
      ∑ k ∈ Finset.range (n + 1),
        (3 : ℝ) ^ k * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ x ∈ S, p x := by
  rw [staircaseMeanSqGain_eq_sum_powerset]
  have huniv : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by
    ext S
    simp
  rw [huniv, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

/-- Closed-form mean staircase gain $M_{\mathrm{S}} = \prod_{x=1}^n (1 + p_x)$ for an $n$-step
staircase APD. -/
theorem mean_staircaseGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ∂μ = staircaseMeanGain p := by
  have hmX : ∀ x : Fin n, AEMeasurable (X x) μ :=
    fun x ↦ ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hlaw x)).1.aemeasurable
  have hf : ∀ x : Fin n, AEStronglyMeasurable (fun k : ℕ ↦ 1 + (k : ℝ)) (μ.map (X x)) :=
    fun _ ↦ measurable_from_top.aestronglyMeasurable
  have hprod := hind.integral_fun_prod_comp hmX hf
  rw [staircaseMeanGain_def]
  have hgain : (fun ω ↦ totalLayerGain X ω) = fun ω ↦ ∏ x : Fin n, (1 + (X x ω : ℝ)) := by
    ext ω
    simp
  rw [hgain, hprod]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact integral_bernoulliStepGain_eq (hp x).1 (hp x).2 (hlaw x)

/-- Closed-form square of the mean staircase gain
$\langle m_{\mathrm{S}} \rangle^2 = \prod_{x=1}^n (1 + p_x)^2$. -/
theorem sq_mean_staircaseGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    (∫ ω, totalLayerGain X ω ∂μ) ^ 2 = ∏ x : Fin n, (1 + p x) ^ 2 := by
  rw [mean_staircaseGain_eq hp hind hlaw, staircaseMeanGain_def, Finset.prod_pow]

/-- Closed-form mean-square staircase gain
$\langle m_{\mathrm{S}}^2 \rangle = \prod_{x=1}^n (1 + 3 p_x)$. -/
theorem mean_sq_staircaseGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ^ 2 ∂μ = staircaseMeanSqGain p := by
  have hmX : ∀ x : Fin n, AEMeasurable (X x) μ :=
    fun x ↦ ((isBernoulliStepLaw_iff μ (p x) (X x)).mp (hlaw x)).1.aemeasurable
  have hf : ∀ x : Fin n, AEStronglyMeasurable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ 2) (μ.map (X x)) :=
    fun _ ↦ measurable_from_top.aestronglyMeasurable
  have hprod := hind.integral_fun_prod_comp hmX hf
  have hsq : (fun ω ↦ totalLayerGain X ω ^ 2) = fun ω ↦ ∏ x : Fin n, (1 + (X x ω : ℝ)) ^ 2 := by
    ext ω
    rw [totalLayerGain_apply, Finset.prod_pow]
  rw [hsq, hprod, staircaseMeanSqGain_def]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  exact integral_bernoulliStepGain_sq_eq (hp x).1 (hp x).2 (hlaw x)

/-- Closed-form total excess noise factor
$F(M_{\mathrm{S}}, p_x) = \prod_{x=1}^n (1 + 3 p_x) / (1 + p_x)^2$ for an $n$-step staircase APD. -/
theorem excessNoiseFactor_staircaseGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) = staircaseTotalExcessNoiseFactor p := by
  rw [excessNoiseFactor_def, mean_sq_staircaseGain_eq hp hind hlaw,
    sq_mean_staircaseGain_eq hp hind hlaw, staircaseMeanSqGain_def,
    staircaseTotalExcessNoiseFactor_def, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [staircaseStepExcessNoiseFactor_def]

/-- Algebraic specialization of `staircaseMeanGain` to equal stepwise ionization probability $q$:
$M_{\mathrm{S}} = (1 + q)^n$. -/
theorem staircaseMeanGain_const {n : ℕ} {p : Fin n → ℝ} {q : ℝ} (hpq : ∀ x : Fin n, p x = q) :
    staircaseMeanGain p = equalStepMeanGain n q := by
  rw [staircaseMeanGain_def, equalStepMeanGain_def]
  simp [hpq]

/-- Algebraic specialization of `staircaseTotalExcessNoiseFactor` to equal stepwise ionization
probability $q$: $F(M_{\mathrm{S}}, q) = [(1 + 3 q) / (1 + q)^2]^n$. -/
theorem staircaseTotalExcessNoiseFactor_const {n : ℕ} {p : Fin n → ℝ} {q : ℝ}
    (hpq : ∀ x : Fin n, p x = q) :
    staircaseTotalExcessNoiseFactor p = equalStepTotalExcessNoiseFactor n q := by
  rw [staircaseTotalExcessNoiseFactor_def, equalStepTotalExcessNoiseFactor_def]
  simp [hpq]

/-- Mean staircase gain for an $n$-step staircase APD with equal stepwise ionization probability
$q$: $\langle m_{\mathrm{S}} \rangle = (1 + q)^n$. -/
theorem mean_equalStepStaircaseGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : Fin n → ℝ} {q : ℝ} (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    (hpq : ∀ x : Fin n, p x = q) {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ∂μ = equalStepMeanGain n q := by
  rw [mean_staircaseGain_eq hp hind hlaw, staircaseMeanGain_const hpq]

/-- Total excess noise factor for an $n$-step staircase APD with equal stepwise ionization
probability $q$: $F(M_{\mathrm{S}}, q) = [(1 + 3 q) / (1 + q)^2]^n$. -/
theorem excessNoiseFactor_equalStepStaircaseGain_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {p : Fin n → ℝ} {q : ℝ} (hp : ∀ x : Fin n, 0 ≤ p x ∧ p x ≤ 1)
    (hpq : ∀ x : Fin n, p x = q) {X : Fin n → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin n, IsBernoulliStepLaw μ (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) = equalStepTotalExcessNoiseFactor n q := by
  rw [excessNoiseFactor_staircaseGain_eq hp hind hlaw, staircaseTotalExcessNoiseFactor_const hpq]

end GeneralStaircaseFormulas

section ExplicitSmallStepFormulas

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Explicit 1-step square of mean staircase gain:
$\langle m_{\mathrm{S}} \rangle^2 = (1 + p_0)^2$. -/
theorem sq_mean_staircaseGain_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 1 → ℝ} (hp : ∀ x : Fin 1, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 1 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 1, IsBernoulliStepLaw μ (p x) (X x)) :
    (∫ ω, totalLayerGain X ω ∂μ) ^ 2 = (1 + p 0) ^ 2 := by
  rw [sq_mean_staircaseGain_eq hp hind hlaw, Fin.prod_univ_one]

/-- Explicit 1-step mean-square staircase gain:
$\langle m_{\mathrm{S}}^2 \rangle = 1 + 3 p_0$. -/
theorem mean_sq_staircaseGain_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 1 → ℝ} (hp : ∀ x : Fin 1, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 1 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 1, IsBernoulliStepLaw μ (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ^ 2 ∂μ = 1 + 3 * p 0 := by
  rw [mean_sq_staircaseGain_eq hp hind hlaw, staircaseMeanSqGain_def, Fin.prod_univ_one]

/-- Explicit 1-step total excess noise factor:
$F(M_{\mathrm{S}}, p_0) = (1 + 3 p_0) / (1 + p_0)^2$. -/
theorem excessNoiseFactor_staircaseGain_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 1 → ℝ} (hp : ∀ x : Fin 1, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 1 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 1, IsBernoulliStepLaw μ (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) = staircaseStepExcessNoiseFactor (p 0) := by
  rw [excessNoiseFactor_staircaseGain_eq hp hind hlaw, staircaseTotalExcessNoiseFactor_def,
    Fin.prod_univ_one]

/-- Explicit 2-step square of mean staircase gain:
$\langle m_{\mathrm{S}} \rangle^2 = (1 + p_0)^2 (1 + p_1)^2$. -/
theorem sq_mean_staircaseGain_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 2 → ℝ} (hp : ∀ x : Fin 2, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 2 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 2, IsBernoulliStepLaw μ (p x) (X x)) :
    (∫ ω, totalLayerGain X ω ∂μ) ^ 2 = (1 + p 0) ^ 2 * (1 + p 1) ^ 2 := by
  rw [sq_mean_staircaseGain_eq hp hind hlaw, Fin.prod_univ_two]

/-- Explicit 2-step mean-square staircase gain:
$\langle m_{\mathrm{S}}^2 \rangle = 1 + 3 (p_0 + p_1) + 9 p_0 p_1 = (1 + 3 p_0)(1 + 3 p_1)$. -/
theorem mean_sq_staircaseGain_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 2 → ℝ} (hp : ∀ x : Fin 2, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 2 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 2, IsBernoulliStepLaw μ (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ^ 2 ∂μ = 1 + 3 * (p 0 + p 1) + 9 * (p 0 * p 1) ∧
      ∫ ω, totalLayerGain X ω ^ 2 ∂μ = (1 + 3 * p 0) * (1 + 3 * p 1) := by
  have hprod : ∫ ω, totalLayerGain X ω ^ 2 ∂μ = (1 + 3 * p 0) * (1 + 3 * p 1) := by
    rw [mean_sq_staircaseGain_eq hp hind hlaw, staircaseMeanSqGain_def, Fin.prod_univ_two]
  refine ⟨?_, hprod⟩
  rw [hprod]
  ring

/-- Explicit 2-step total excess noise factor. -/
theorem excessNoiseFactor_staircaseGain_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 2 → ℝ} (hp : ∀ x : Fin 2, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 2 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 2, IsBernoulliStepLaw μ (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) =
      staircaseStepExcessNoiseFactor (p 0) * staircaseStepExcessNoiseFactor (p 1) := by
  rw [excessNoiseFactor_staircaseGain_eq hp hind hlaw, staircaseTotalExcessNoiseFactor_def,
    Fin.prod_univ_two]

/-- Explicit 3-step square of mean staircase gain:
$\langle m_{\mathrm{S}} \rangle^2 = (1 + p_0)^2 (1 + p_1)^2 (1 + p_2)^2$. -/
theorem sq_mean_staircaseGain_three {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 3 → ℝ} (hp : ∀ x : Fin 3, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 3 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 3, IsBernoulliStepLaw μ (p x) (X x)) :
    (∫ ω, totalLayerGain X ω ∂μ) ^ 2 =
      (1 + p 0) ^ 2 * (1 + p 1) ^ 2 * (1 + p 2) ^ 2 := by
  rw [sq_mean_staircaseGain_eq hp hind hlaw, Fin.prod_univ_three, mul_assoc]

/-- Explicit 8-term elementary symmetric polynomial expansion for 3 steps:
$1 + 3(p_0 + p_1 + p_2) + 9(p_0 p_1 + p_0 p_2 + p_1 p_2) + 27 p_0 p_1 p_2 =
(1 + 3 p_0)(1 + 3 p_1)(1 + 3 p_2)$. -/
theorem staircaseMeanSqGain_three_eq_esymm (p : Fin 3 → ℝ) :
    staircaseMeanSqGain p =
      1 + 3 * (p 0 + p 1 + p 2) + 9 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) +
        27 * (p 0 * p 1 * p 2) ∧
      1 + 3 * (p 0 + p 1 + p 2) + 9 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) +
        27 * (p 0 * p 1 * p 2) = (1 + 3 * p 0) * (1 + 3 * p 1) * (1 + 3 * p 2) := by
  have hprod : staircaseMeanSqGain p = (1 + 3 * p 0) * (1 + 3 * p 1) * (1 + 3 * p 2) := by
    rw [staircaseMeanSqGain_def, Fin.prod_univ_three, mul_assoc]
  have halg : 1 + 3 * (p 0 + p 1 + p 2) + 9 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) +
      27 * (p 0 * p 1 * p 2) = (1 + 3 * p 0) * (1 + 3 * p 1) * (1 + 3 * p 2) := by
    ring
  exact ⟨hprod.trans halg.symm, halg⟩

/-- Explicit 3-step mean-square staircase gain. -/
theorem mean_sq_staircaseGain_three {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 3 → ℝ} (hp : ∀ x : Fin 3, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 3 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 3, IsBernoulliStepLaw μ (p x) (X x)) :
    ∫ ω, totalLayerGain X ω ^ 2 ∂μ =
      1 + 3 * (p 0 + p 1 + p 2) + 9 * (p 0 * p 1 + p 0 * p 2 + p 1 * p 2) +
        27 * (p 0 * p 1 * p 2) ∧
      ∫ ω, totalLayerGain X ω ^ 2 ∂μ = (1 + 3 * p 0) * (1 + 3 * p 1) * (1 + 3 * p 2) := by
  have hmean := mean_sq_staircaseGain_eq hp hind hlaw
  obtain ⟨h1, h2⟩ := staircaseMeanSqGain_three_eq_esymm p
  exact ⟨hmean.trans h1, hmean.trans (h1.trans h2)⟩

/-- Explicit 3-step total excess noise factor. -/
theorem excessNoiseFactor_staircaseGain_three {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : Fin 3 → ℝ} (hp : ∀ x : Fin 3, 0 ≤ p x ∧ p x ≤ 1)
    {X : Fin 3 → Ω → ℕ} (hind : iIndepFun X μ)
    (hlaw : ∀ x : Fin 3, IsBernoulliStepLaw μ (p x) (X x)) :
    excessNoiseFactor μ (totalLayerGain X) =
      staircaseStepExcessNoiseFactor (p 0) * staircaseStepExcessNoiseFactor (p 1) *
        staircaseStepExcessNoiseFactor (p 2) := by
  rw [excessNoiseFactor_staircaseGain_eq hp hind hlaw, staircaseTotalExcessNoiseFactor_def,
    Fin.prod_univ_three, mul_assoc]

end ExplicitSmallStepFormulas

end Papers.arxiv_2506_14722
